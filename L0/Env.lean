/- CEP:FILE: L0/Env.lean
CEP:WHAT: Static environment analyses of the L0 declaration environment: logical
  dependency graph construction, transitive logical reachability, circular proof
  dependency detection with witness paths, per-declaration well-formedness checks,
  unused declaration audit, unused-axiom diagnostics (L0-W003), the
  environment-wide validation pipeline that reports every failure as a Diagnostic,
  and duplicate-safe environment construction.
CEP:WHY: design.md 10 requires a strict module and dependency discipline: explicit declarations, explicit imports, an acyclic dependency graph, and distinguishable logical vs computational dependencies.
CEP:CLASS: CC
CEP:STATUS: complete
CEP:FAILURE: All failures surface as Diagnostic values; functions are total; no panics.
CEP:ASSUMES: Declaration names within one environment are unique (Env.insert enforces this).
CEP:COST: validate and findCycle are O(N*(N+E)) worst case for N declarations and E logical edges; reachable, duplicates, and unusedDeclarations are O(N*(N+E)); unusedAxiomDiags is O(A*(N+E)) for A axioms; the remaining checks are O(N*E). Breakdown in docs/Env.md.
CEP:EVIDENCE: design.md 10, 12; module examples.
-/

import L0.Basic
import L0.Axiom

/-! ## Dependency graph and reachability (design.md 10) -/

namespace L0

/-- The logical dependency edges of the environment: `(from, to)` pairs for deps
with `Dep.kind == .logical`, in declaration order, and in dependency order within
each declaration. Computational dependencies are excluded so that the two
dependency categories of design.md 10 remain distinguishable. -/
def Env.depGraph (e : Env) : List (String × String) :=
  e.flatMap (fun d =>
    (d.deps.filter (fun dep => dep.kind == DepKind.logical)).map
      (fun dep => (d.name, dep.id)))

/-- All names declared in `e`, in declaration order. -/
def Env.names (e : Env) : List String :=
  e.map (fun d => d.name)

/-- The logical dependency targets of the declaration named `x` that resolve in
`e`, in dependency order. Targets that do not resolve in `e` are skipped here;
they are reported separately by `Env.undeclaredDeps`. -/
def Env.logicalTargets (e : Env) (x : String) : List String :=
  match Env.lookup e x with
  | none => []
  | some d =>
      (d.deps.filter (fun dep => dep.kind == DepKind.logical)).filterMap
        (fun dep => if (Env.lookup e dep.id).isSome then some dep.id else none)

/-- Depth-first workhorse of `Env.reachable`: processes the pending `stack`,
accumulating first-discovery order in `visited`. Each step consumes one stack
entry and pushes at most the resolved logical targets of one declaration, so the
total number of pushes is at most `1 + E` where `E = (Env.depGraph e).length`.
The `fuel` therefore never runs out when `Env.reachable` passes `E + N + 2`. -/
def Env.reachableGo (e : Env) : Nat → List String → List String → List String
  | 0, _, _ => []
  | _fuel + 1, visited, [] => visited
  | fuel + 1, visited, x :: stack =>
      if visited.contains x then
        Env.reachableGo e fuel visited stack
      else
        Env.reachableGo e fuel (visited ++ [x]) (Env.logicalTargets e x ++ stack)

/-- Transitive logical closure from `root`: depth-first with a visited set;
cycle-safe; the result has no duplicates and is in first-discovery order. The
root is included when it resolves in `e`, and every included name resolves in
`e`. Only logical dependency edges are traversed. -/
def Env.reachable (e : Env) (root : String) : List String :=
  if (Env.lookup e root).isSome then
    Env.reachableGo e ((Env.depGraph e).length + e.length + 2) [] [root]
  else
    []

/-! ## Circular proof dependency detection (design.md 7.2 L0-E008) -/

/-- The successors of `x` in the logical dependency graph restricted to
`theoremD` and `definitionD` declarations. Edges whose source or target lies
outside these two kinds are excluded, as are computational edges and targets
that do not resolve in `e`. -/
def Env.restrictedSuccs (e : Env) (x : String) : List String :=
  match Env.lookup e x with
  | none => []
  | some d =>
      if d.kind == DeclKind.theoremD || d.kind == DeclKind.definitionD then
        (d.deps.filter (fun dep => dep.kind == DepKind.logical)).filterMap
          (fun dep =>
            match Env.lookup e dep.id with
            | some t =>
                if t.kind == DeclKind.theoremD || t.kind == DeclKind.definitionD then
                  some dep.id
                else none
            | none => none)
      else []

mutual
/-- One depth-first step of the cycle search. `path` is the current DFS path
(the nodes from the search root down to the predecessor of `x`, without `x`) and
`visited` holds the names already entered during this search. Reaching a name
that is already on `path` closes a cycle: the witness is the path suffix from
that name followed by the name again. `fuel` bounds the number of steps. -/
def Env.cycleDfs (e : Env) : Nat → List String → List String → String → Option (List String)
  | 0, _, _, _ => none
  | fuel + 1, visited, path, x =>
      if path.contains x then
        some (path.dropWhile (fun y => y != x) ++ [x])
      else if visited.contains x then
        none
      else
        Env.cycleSuccs e fuel (visited ++ [x]) (path ++ [x]) (Env.restrictedSuccs e x)

/-- Try the pending successors in order, extending the current path. The first
successor search that returns a witness determines the result. -/
def Env.cycleSuccs (e : Env) : Nat → List String → List String → List String → Option (List String)
  | 0, _, _, _ => none
  | _ + 1, _, _, [] => none
  | fuel + 1, visited, path, s :: rest =>
      match Env.cycleDfs e fuel visited path s with
      | some w => some w
      | none => Env.cycleSuccs e fuel visited path rest
end

/-- Root iteration of the cycle search: run one depth-first search per
declaration name, in declaration order, each with a fresh visited set. The first
search that finds a back edge determines the witness. `perRoot` must be at least
`2 * N + 2 * E + 4`, which exceeds the worst-case number of sequential steps of a
single depth-first search over `N` declarations and `E` logical edges. -/
def Env.findCycleGo (e : Env) : Nat → Nat → List String → Option (List String)
  | 0, _, _ => none
  | _ + 1, _, [] => none
  | fuel + 1, perRoot, x :: rest =>
      match Env.cycleDfs e perRoot [] [] x with
      | some w => some w
      | none => Env.findCycleGo e fuel perRoot rest

/-- Circular proof dependency detection (design.md 7.2 L0-E008): returns a
witness path when the logical dependency graph restricted to theorems and
definitions contains a cycle. Roots are iterated in declaration order and DFS
successors follow the declaration order of the dependency lists, so the result is
a deterministic function of `e`. The witness is the cycle root followed by the
path back to it, e.g. `["A", "B", "A"]` for the cycle `A -> B -> A`. -/
def Env.findCycle (e : Env) : Option (List String) :=
  Env.findCycleGo e (e.length + 1)
    (2 * e.length + 2 * (Env.depGraph e).length + 4)
    (e.map (fun d => d.name))

/-- Render a witness path as `A -> B -> A`. -/
def Env.renderPath (p : List String) : String :=
  String.intercalate " -> " p

/-! ## Section checks (design.md 12) -/

/-- Undeclared dependency targets (design.md 12 INV-01, diagnostic L0-E001):
every dep id of every declaration must resolve in `e`. One diagnostic per missing
target, in declaration and dependency order, subject `<declaring name>`, detail
`undeclared identifier <target>`. -/
def Env.undeclaredDeps (e : Env) : List Diagnostic :=
  e.flatMap (fun d =>
    d.deps.filterMap (fun dep =>
      if (Env.lookup e dep.id).isNone then
        some { code := .E001, subject := d.name,
               detail := "undeclared identifier " ++ dep.id }
      else none))

/-- Insertion loop of `Env.duplicates`: walks the declarations in order and emits
one diagnostic per name that has already been seen. -/
def Env.duplicatesGo : List String → List Decl → List Diagnostic
  | _, [] => []
  | seen, d :: rest =>
      (if seen.contains d.name then
        [{ code := .E004, subject := d.name, detail := "duplicate declaration" }]
      else [])
      ++ Env.duplicatesGo (seen ++ [d.name]) rest

/-- Duplicate name detection (defense in depth; `Env.insert` already prevents
duplicates): one L0-E004 per duplicated name beyond the first, subject `<name>`,
detail `duplicate declaration`. A name occurring k times yields k-1 diagnostics,
in declaration order. -/
def Env.duplicates (e : Env) : List Diagnostic :=
  Env.duplicatesGo [] e

/-- Axiom well-formedness in the environment (design.md 6.1, 12 INV-04): every
`axiomD` declaration must carry `axMeta` (L0-E005, detail `axiom without
metadata`) and every non-axiom declaration must not carry `axMeta` (L0-E004,
detail `metadata on non-axiom declaration`), in declaration order. -/
def Env.axiomChecks (e : Env) : List Diagnostic :=
  e.flatMap (fun d =>
    if d.kind == .axiomD then
      if d.axMeta.isNone then
        [{ code := .E005, subject := d.name, detail := "axiom without metadata" }]
      else []
    else
      if d.axMeta.isSome then
        [{ code := .E004, subject := d.name,
           detail := "metadata on non-axiom declaration" }]
      else [])

/-- Theorem well-formedness (design.md 12 INV-06): every `theoremD` declaration
must carry a certificate (L0-E004, detail `theorem without certificate`), in
declaration order. -/
def Env.theoremChecks (e : Env) : List Diagnostic :=
  e.flatMap (fun d =>
    if d.kind == .theoremD && d.cert.isNone then
      [{ code := .E004, subject := d.name, detail := "theorem without certificate" }]
    else [])

/-- Incomplete dependency detection (design.md 7.2 L0-W006, 12 INV-08): for each
declaration whose status is `.certified`, every logical dependency target that is
a `theoremD` must also have status `.certified`. One L0-W006 per violating edge,
in declaration and dependency order, subject `<dependent>`, detail
`incomplete dependency <target>`. -/
def Env.incompleteDeps (e : Env) : List Diagnostic :=
  e.flatMap (fun d =>
    if d.status == .certified then
      d.deps.filterMap (fun dep =>
        if dep.kind == .logical then
          match Env.lookup e dep.id with
          | some t =>
              if t.kind == .theoremD && t.status != .certified then
                some { code := .W006, subject := d.name,
                       detail := "incomplete dependency " ++ dep.id }
              else none
          | none => none
        else none)
    else [])

/-- The declaration kinds audited by `Env.unusedDeclarations`
(design.md 7.2 L0-W008): axioms, theorems, definitions, and functions. -/
def Env.isAuditableKind (k : DeclKind) : Bool :=
  k == .axiomD || k == .theoremD || k == .definitionD || k == .functionD

/-- Names referenced by dependency edges (logical or computational) of
declarations whose name differs from `self`. Self-references do not count: the
audit asks whether any other declaration uses the name. -/
def Env.referencedByOthers (e : Env) (self : String) : List String :=
  (e.filter (fun d => d.name != self)).flatMap (fun d => d.deps.map (fun dep => dep.id))

/-- Unused declarations (design.md 7.2 L0-W008, NOTICE severity): declarations of
kind `axiomD`, `theoremD`, `definitionD`, or `functionD` that no other
declaration references via any dependency edge (logical or computational). One
L0-W008 each, in declaration order, subject `<name>`, detail
`unused declaration`. -/
def Env.unusedDeclarations (e : Env) : List Diagnostic :=
  e.filterMap (fun d =>
    if Env.isAuditableKind d.kind then
      if !(Env.referencedByOthers e d.name).contains d.name then
        some { code := .W008, subject := d.name, detail := "unused declaration" }
      else none
    else none)

/-! ## Validation pipeline and construction -/

/-- Full environment validation: runs `Env.duplicates`, `Env.undeclaredDeps`,
`Env.axiomChecks`, `Env.theoremChecks`, `Env.findCycle`, `Env.incompleteDeps`,
`Env.unusedDeclarations`, and the `Axiom.unusedAxiomDiags` unused-axiom audit
(design.md 7.2 L0-W003, one diagnostic per axiom that no other declaration
references logically), in exactly that order, concatenating the results. A
found cycle is reported as one L0-E008 with subject equal to the first witness
name and detail `circular proof dependency <rendered path>`, e.g.
`circular proof dependency A -> B -> A`. -/
def Env.validate (e : Env) : List Diagnostic :=
  Env.duplicates e
    ++ Env.undeclaredDeps e
    ++ Env.axiomChecks e
    ++ Env.theoremChecks e
    ++ (match Env.findCycle e with
        | none => []
        | some p =>
            [{ code := .E008, subject := p.head?.getD "",
               detail := "circular proof dependency " ++ Env.renderPath p }])
    ++ Env.incompleteDeps e
    ++ Env.unusedDeclarations e
    ++ Axiom.unusedAxiomDiags e

/-- Insertion loop of `Env.build`: folds the declarations into `acc` in order
with `Env.insert` and stops at the first duplicate name. -/
def Env.buildGo (acc : Env) : List Decl → Option Env × List Diagnostic
  | [] => (some acc, [])
  | d :: rest =>
      match Env.insert acc d with
      | none => (none, [{ code := .E004, subject := d.name,
                          detail := "duplicate declaration " ++ d.name }])
      | some acc' => Env.buildGo acc' rest

/-- Build an environment from declarations in order using `Env.insert`; stops at
the first duplicate and returns `none` plus one L0-E004 with detail
`duplicate declaration <name>`. On success the built environment is returned with
an empty diagnostic list. -/
def Env.build (ds : List Decl) : Option Env × List Diagnostic :=
  Env.buildGo [] ds

/-! ## Compile-time examples -/

example : Env.depGraph
    [{ name := "T", kind := .theoremD, ty := none, logic := none,
       deps := [{ id := "A", kind := .logical }, { id := "S", kind := .computational }],
       axMeta := none, cert := none, status := .certified }]
  = [("T", "A")] := by rfl

example : (Env.validate
    [{ name := "T", kind := .theoremD, ty := none, logic := none,
       deps := [{ id := "X", kind := .logical }],
       axMeta := none, cert := none, status := .certified }]).length >= 1 := by decide

-- a two-theorem cycle is detected
example : (Env.findCycle
    [{ name := "A", kind := .theoremD, ty := none, logic := none,
       deps := [{ id := "B", kind := .logical }], axMeta := none, cert := none, status := .certified },
     { name := "B", kind := .theoremD, ty := none, logic := none,
       deps := [{ id := "A", kind := .logical }], axMeta := none, cert := none, status := .certified }]).isSome = true := by decide

example : Env.reachable
    [{ name := "A", kind := .theoremD, ty := none, logic := none, deps := [],
       axMeta := none, cert := none, status := .certified }]
    "A" = ["A"] := by rfl

example : Env.build [] = (some [], []) := by rfl

-- the second insert fails on the duplicate name and the build stops
example : (Env.build
    [{ name := "A", kind := .axiomD, ty := none, logic := none, deps := [],
       axMeta := none, cert := none, status := .certified },
     { name := "A", kind := .axiomD, ty := none, logic := none, deps := [],
       axMeta := none, cert := none, status := .certified }]).fst = none := by decide

-- the validation pipeline surfaces the unused-axiom audit (design.md 7.2
-- L0-W003) for an axiom that no other declaration references logically
private def exMetaW003 : AxiomMeta :=
  { category := .foundational, scope := .global, author := "a",
    description := "d", justification := "j", consistency := "c" }

example : ((Env.validate
    [{ name := "B", kind := .axiomD, ty := none, logic := none, deps := [],
       axMeta := some exMetaW003, cert := none, status := .certified }]).filter
    (fun d => d.code == DiagCode.W003)) =
    [{ code := .W003, subject := "B", detail := DiagCode.description .W003 }] := by
  decide

end L0
