/- CEP:FILE: L0/Axiom.lean
CEP:WHAT: Axiom governance functions over the shared L0 environment: mandatory
  metadata validation, category-based certification policy, the transitive axiom
  dependency set AxDep, experimental and certified dependency checks, unused-axiom
  and undocumented-assumption audits, and a deterministic per-theorem audit report.
CEP:WHY: design.md 6 requires strict axiom governance: mandatory metadata, category-based certification policy, and transitive axiom dependency auditing.
CEP:CLASS: CC
CEP:STATUS: complete
CEP:FAILURE: All failures surface as Diagnostic values or Bool results; functions are total; no panics.
CEP:ASSUMES: The environment is a well-formed declaration list; names are unique.
CEP:COST: axDep is O(V + E) with a visited set over the declaration graph.
CEP:EVIDENCE: design.md 6.1-6.4, 7.2; module examples.
-/

import L0.Basic

namespace L0

/-! ## Metadata validation (design.md 6.1) -/

/-- Build one L0-W002 diagnostic for a missing metadata field. `field` names the
missing field in the detail string; the subject is the generic `axiom` because
`validateMeta` receives no declaration name. -/
private def metaDiag (field : String) : Diagnostic :=
  { code := .W002, subject := "axiom", detail := "missing " ++ field }

/-- Mandatory metadata validation (design.md 6.1: an axiom without a description,
category, scope, and justification is rejected). One diagnostic per missing field.
Category and scope are total fields of `AxiomMeta` and always present, so the check
covers the four string fields; each diagnostic is L0-W002 "Undocumented assumption"
because an axiom without documentation is an undocumented premise. Emission order:
description, justification, author, consistency. A fully documented meta yields `[]`. -/
def Axiom.validateMeta (m : AxiomMeta) : List Diagnostic :=
  (if m.description.isEmpty then [metaDiag "description"] else []) ++
    (if m.justification.isEmpty then [metaDiag "justification"] else []) ++
    (if m.author.isEmpty then [metaDiag "author"] else []) ++
    (if m.consistency.isEmpty then [metaDiag "consistency"] else [])

/-! ## Certification policy (design.md 6.2) -/

/-- Registry name of an axiom category (design.md 6.2 table), used by the audit
report rendering. -/
private def categoryName : AxiomCategory → String
  | .foundational => "foundational"
  | .structural => "structural"
  | .local => "local"
  | .experimental => "experimental"

/-- Certification policy (design.md 6.2): a certified build cannot depend on
experimental axioms. True exactly when the metadata does not carry the
experimental category. -/
def Axiom.certifiedOk (m : AxiomMeta) : Bool :=
  m.category != .experimental

/-! ## Transitive axiom dependencies (design.md 6.4) -/

/-- Fuel budget for `axDepGo`: one unit per stack pop. Every pop is either the
initial root or a name pushed while visiting a declaration, and each declaration
is visited at most once, so the total number of pops is at most
`1 + sum of dependency-list lengths over the environment`. -/
private def axDepFuel (e : Env) : Nat :=
  e.foldl (fun n d => n + d.deps.length) 0 + 1

/-- Depth-first worklist step of `Axiom.axDep` (design.md 6.4). Arguments after
the environment: fuel budget, stack of pending names, visited names (most recent
first), accumulated result. Each step pops one name; a name already in `visited`
is discarded, otherwise it is visited: if it resolves to a declaration of kind
`DeclKind.axiomD` its name is appended unless already present, and its logical
dependency edges (`Dep.kind == .logical`) are pushed for further traversal in
declaration order. Structural recursion on the fuel argument terminates every
run, including cyclic environments. -/
private def axDepGo (e : Env) :
    Nat → List String → List String → List String → List String
  | 0, _, _, acc => acc
  | _ + 1, [], _, acc => acc
  | fuel + 1, n :: stack, visited, acc =>
      if visited.contains n then
        axDepGo e fuel stack visited acc
      else
        let visited' := n :: visited
        match e.lookup n with
        | none => axDepGo e fuel stack visited' acc
        | some d =>
            let acc' :=
              if d.kind == .axiomD && !(acc.contains n) then acc ++ [n] else acc
            let next :=
              (d.deps.filter (fun dep => dep.kind == .logical))
                |>.map (fun dep => dep.id)
            axDepGo e fuel (next ++ stack) visited' acc'

/-- The transitive axiom dependency set AxDep(T) (design.md 6.4): traverse the
logical dependency edges (`Dep.kind == .logical` only) from `root` through the
environment; collect the names of every declaration of kind `DeclKind.axiomD`
encountered, including indirect ones through imported theorems. Cycle-safe via a
visited set; the result contains no duplicates and is ordered by first discovery.
The root itself is visited even if it is an axiom (an axiom depending on nothing
yields `[root]`). Returns the empty list when `root` is not found. Pure
computation; no diagnostic emission. -/
def Axiom.axDep (e : Env) (root : String) : List String :=
  axDepGo e (axDepFuel e) [root] [] []

/-- True when AxDep(e, root) contains an axiom whose metadata is experimental
(design.md 6.4: "Does the theorem depend on an experimental assumption?").
An axiom with missing metadata is not classified as experimental. -/
def Axiom.hasExperimentalDep (e : Env) (root : String) : Bool :=
  (Axiom.axDep e root).any (fun n =>
    match e.lookup n with
    | some d =>
        match d.axMeta with
        | some m => m.category == .experimental
        | none => false
    | none => false)

/-- True when every axiom in AxDep(e, root) passes Axiom.certifiedOk. An axiom
with missing metadata cannot be classified and conservatively fails the check. -/
def Axiom.certifiedDepsOk (e : Env) (root : String) : Bool :=
  (Axiom.axDep e root).all (fun n =>
    match e.lookup n with
    | some d =>
        match d.axMeta with
        | some m => Axiom.certifiedOk m
        | none => false
    | none => false)

/-! ## Declaration-level audits (design.md 7.2) -/

/-- L0-W003 support (design.md 7.2): an axiom is unused when no declaration
other than itself has a logical dependency edge to it. Axiom names are returned
in environment order. -/
def Axiom.unusedAxioms (e : Env) : List String :=
  (e.filter (fun d => d.kind == .axiomD)).filterMap (fun a =>
    let used :=
      e.any (fun d =>
        d.name != a.name &&
          d.deps.any (fun dep => dep.kind == .logical && dep.id == a.name))
    if used then none else some a.name)

/-- L0-W003 emission (design.md 7.2 "Unused axiom"): one diagnostic per axiom
declaration that no other declaration references via a logical dependency edge,
in environment order. `subject` is the declaration name; the detail is the
registry description of L0-W003 ("Unused axiom"), taken from
`DiagCode.description` so the wording stays in sync with the design.md 7.2
catalog. Mirrors `Axiom.unusedAxioms`, which returns the same names as bare
strings. -/
def Axiom.unusedAxiomDiags (e : Env) : List Diagnostic :=
  (Axiom.unusedAxioms e).map (fun n =>
    { code := .W003, subject := n, detail := DiagCode.description .W003 })

/-- L0-W002 support (design.md 7.2 "Undocumented assumption"): list the names of
declarations of kind `DeclKind.assumptionD` that have empty justification
metadata. Assumptions carry their documentation in `axMeta` (the `AxiomMeta`
record is reused for the assumption); if `axMeta` is `none` or the justification
is empty, the assumption is undocumented. Names are returned in environment
order. -/
def Axiom.undocumentedAssumptions (e : Env) : List String :=
  (e.filter (fun d => d.kind == .assumptionD)).filterMap (fun a =>
    match a.axMeta with
    | none => some a.name
    | some m => if m.justification.isEmpty then some a.name else none)

/-! ## Audit report -/

/-- Audit report for one theorem root: the AxDep list plus whether each axiom is
certified-safe. Rendered deterministically as lines
"root depends on axiom <name> (<category>)" in discovery order, prefixed by a
single line "axdep <root> count=<n>". An axiom with missing metadata renders as
"unknown". The report contains no trailing newline. -/
def Axiom.auditReport (e : Env) (root : String) : String :=
  let axioms := Axiom.axDep e root
  let line (n : String) : String :=
    let cat :=
      match e.lookup n with
      | some d =>
          match d.axMeta with
          | some m => categoryName m.category
          | none => "unknown"
      | none => "unknown"
    "root depends on axiom " ++ n ++ " (" ++ cat ++ ")"
  String.intercalate "\n"
    (("axdep " ++ root ++ " count=" ++ toString axioms.length) :: axioms.map line)

/-! ## Behavioral properties (design.md 6.1, 6.2, 6.4; design.md 7.2) -/

-- A foundational axiom passes the certification policy:
example : Axiom.certifiedOk
    { category := .foundational, scope := .global, author := "project",
      description := "d", justification := "j", consistency := "unverified" } = true := by
  rfl

-- An experimental axiom fails the certification policy:
example : Axiom.certifiedOk
    { category := .experimental, scope := .isolated, author := "r",
      description := "d", justification := "j", consistency := "unverified" } = false := by
  rfl

-- Complete metadata validates to no diagnostics:
example : Axiom.validateMeta
    { category := .foundational, scope := .global, author := "p",
      description := "d", justification := "j", consistency := "c" } = [] := by
  rfl

-- Missing fields each yield one L0-W002 diagnostic, in the fixed emission order:
example : Axiom.validateMeta
    { category := .foundational, scope := .global, author := "",
      description := "", justification := "j", consistency := "" } =
    [{ code := .W002, subject := "axiom", detail := "missing description" },
     { code := .W002, subject := "axiom", detail := "missing author" },
     { code := .W002, subject := "axiom", detail := "missing consistency" }] := by
  decide

/-- Fixture metadata: foundational axiom documentation. -/
private def metaFoundational : AxiomMeta :=
  { category := .foundational, scope := .global, author := "p",
    description := "d", justification := "j", consistency := "u" }

/-- Fixture metadata: experimental axiom documentation. -/
private def metaExperimental : AxiomMeta :=
  { category := .experimental, scope := .isolated, author := "r",
    description := "d", justification := "j", consistency := "u" }

/-- Fixture metadata: documented local assumption. -/
private def metaLocal : AxiomMeta :=
  { category := .local, scope := .proofBound, author := "a",
    description := "d", justification := "j", consistency := "u" }

/-- Fixture: logical dependency edge. -/
private def depLog (id : String) : Dep := { id := id, kind := .logical }

/-- Fixture: computational dependency edge. -/
private def depComp (id : String) : Dep := { id := id, kind := .computational }

/-- Fixture: foundational axiom `A`. -/
private def fxA : Decl :=
  { name := "A", kind := .axiomD, ty := none, logic := none, deps := [],
    axMeta := some metaFoundational, cert := none, status := .certified }

/-- Fixture: bare axiom `A` without metadata. -/
private def fxBareA : Decl :=
  { name := "A", kind := .axiomD, ty := none, logic := none, deps := [],
    axMeta := none, cert := none, status := .certified }

/-- Fixture: unreferenced axiom `B`. -/
private def fxB : Decl :=
  { name := "B", kind := .axiomD, ty := none, logic := none, deps := [],
    axMeta := none, cert := none, status := .certified }

/-- Fixture: experimental axiom `X`. -/
private def fxX : Decl :=
  { name := "X", kind := .axiomD, ty := none, logic := none, deps := [],
    axMeta := some metaExperimental, cert := none, status := .incomplete }

/-- Fixture: theorem `T1` depending logically on `A`. -/
private def fxT1 : Decl :=
  { name := "T1", kind := .theoremD, ty := none, logic := none,
    deps := [depLog "A"], axMeta := none, cert := none, status := .certified }

/-- Fixture: theorem `T2` depending logically on `T1`. -/
private def fxT2 : Decl :=
  { name := "T2", kind := .theoremD, ty := none, logic := none,
    deps := [depLog "T1"], axMeta := none, cert := none, status := .certified }

/-- Fixture: theorem `TX` depending logically on `X`. -/
private def fxTX : Decl :=
  { name := "TX", kind := .theoremD, ty := none, logic := none,
    deps := [depLog "X"], axMeta := none, cert := none, status := .certified }

/-- Fixture: theorem depending computationally only on `A`. -/
private def fxComp : Decl :=
  { name := "Tcomp", kind := .theoremD, ty := none, logic := none,
    deps := [depComp "A"], axMeta := none, cert := none, status := .certified }

/-- Fixture: cycle member `T1c` depending on `A` and `T2c`. -/
private def fxT1c : Decl :=
  { name := "T1c", kind := .theoremD, ty := none, logic := none,
    deps := [depLog "A", depLog "T2c"], axMeta := none, cert := none,
    status := .certified }

/-- Fixture: cycle member `T2c` depending on `T1c`. -/
private def fxT2c : Decl :=
  { name := "T2c", kind := .theoremD, ty := none, logic := none,
    deps := [depLog "T1c"], axMeta := none, cert := none, status := .certified }

/-- Fixture: undocumented assumption `H`. -/
private def fxH : Decl :=
  { name := "H", kind := .assumptionD, ty := none, logic := none, deps := [],
    axMeta := none, cert := none, status := .certified }

/-- Fixture: documented assumption `K`. -/
private def fxK : Decl :=
  { name := "K", kind := .assumptionD, ty := none, logic := none, deps := [],
    axMeta := some metaLocal, cert := none, status := .certified }

/-- Fixture environment: chain A <- T1 <- T2. -/
private def fxEnvChain : Env := [fxA, fxT1, fxT2]

/-- Fixture environment: computational-only dependency. -/
private def fxEnvComp : Env := [fxA, fxComp]

/-- Fixture environment: cycle T1c -> A, T2c; T2c -> T1c. -/
private def fxEnvCycle : Env := [fxA, fxT1c, fxT2c]

/-- Fixture environment: experimental X <- TX. -/
private def fxEnvExp : Env := [fxX, fxTX]

/-- Fixture environment: A used by T1, B unreferenced. -/
private def fxEnvAudit : Env := [fxA, fxB, fxT1]

/-- Fixture environment: H undocumented, K documented. -/
private def fxEnvAssump : Env := [fxH, fxK]

-- axDep finds an indirect axiom through a theorem chain (A <- T1 <- T2):
example : Axiom.axDep fxEnvChain "T2" = ["A"] := by decide

-- Computational dependencies are not traversed:
example : Axiom.axDep fxEnvComp "Tcomp" = [] := by decide

-- Cyclic dependency graphs terminate and collect each axiom once:
example : Axiom.axDep fxEnvCycle "T1c" = ["A"] := by decide

-- An unknown root yields the empty dependency list:
example : Axiom.axDep [fxBareA] "Z" = [] := by decide

-- An axiom root contributes itself:
example : Axiom.axDep [fxA] "A" = ["A"] := by decide

-- The experimental dependency check flags an experimental axiom transitively:
example : Axiom.hasExperimentalDep fxEnvExp "TX" = true := by decide

-- The certified dependency check rejects the same environment:
example : Axiom.certifiedDepsOk fxEnvExp "TX" = false := by decide

-- Unused-axiom audit: A is referenced logically by T1, B by nobody:
example : Axiom.unusedAxioms fxEnvAudit = ["B"] := by decide

-- Unused-axiom diagnostics (design.md 7.2 L0-W003): the unreferenced axiom B
-- yields one diagnostic with the registry description as detail:
example : Axiom.unusedAxiomDiags fxEnvAudit =
    [{ code := .W003, subject := "B", detail := DiagCode.description .W003 }] := by
  decide

-- A fully used axiom set yields no L0-W003:
example : Axiom.unusedAxiomDiags fxEnvChain = [] := by decide

-- Undocumented-assumption audit: H has no metadata, K is fully documented:
example : Axiom.undocumentedAssumptions fxEnvAssump = ["H"] := by decide

-- The audit report renders the header line and one body line in discovery order:
example : Axiom.auditReport fxEnvChain "T2" =
    "axdep T2 count=1\nroot depends on axiom A (foundational)" := by decide

end L0
