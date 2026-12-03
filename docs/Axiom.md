# Axiom

## Abstract

`L0/Axiom.lean` implements the axiom governance layer of the L0 checker (design.md section 6) on top of the shared declaration environment of `L0/Basic.lean`. Its inputs are an `L0.Env` (a list of `L0.Decl`), an `L0.AxiomMeta` record, or a root declaration name; its outputs are diagnostic lists, boolean certification decisions, name lists (transitive axiom dependency set `AxDep`, unused axioms, undocumented assumptions), and a deterministic audit report string. The module contains no parser and no kernel: it computes governance facts from already-built declarations.

## Formal Definitions

All declarations live in namespace `L0` and are prefixed `Axiom.`. Types are imported from `L0/Basic.lean`; this module defines no new types.

```lean
def Axiom.validateMeta (m : AxiomMeta) : List Diagnostic
def Axiom.certifiedOk (m : AxiomMeta) : Bool
def Axiom.axDep (e : Env) (root : String) : List String
def Axiom.hasExperimentalDep (e : Env) (root : String) : Bool
def Axiom.certifiedDepsOk (e : Env) (root : String) : Bool
def Axiom.unusedAxioms (e : Env) : List String
def Axiom.unusedAxiomDiags (e : Env) : List Diagnostic
def Axiom.undocumentedAssumptions (e : Env) : List String
def Axiom.auditReport (e : Env) (root : String) : String
```

Domain and range:

* `validateMeta`: domain is an `AxiomMeta` with fields `category : AxiomCategory`, `scope : AxiomScope`, `author : String`, `description : String`, `justification : String`, `consistency : String`. Range is a list of `Diagnostic` with `code = .W002`, `subject = "axiom"`, and `detail = "missing " ++ field`. Category and scope are total fields, so only the four string fields are checked. A complete record yields `[]`; an incomplete record yields one diagnostic per missing field in the order description, justification, author, consistency.
* `certifiedOk`: `Bool` result of `m.category != .experimental`. Independent of `scope`, `author`, and the documentation fields.
* `axDep`: domain is `(e : Env, root : String)`; range is a list of names `n` such that `e.lookup n = some d` with `d.kind = .axiomD`. `root` contributes itself when it is an axiom. When `e.lookup root = none`, the result is `[]`.
* `hasExperimentalDep`, `certifiedDepsOk`: boolean reductions of `axDep e root` combined with the `axMeta` of each collected axiom. An axiom whose `axMeta` is `none` counts as non-experimental for `hasExperimentalDep` and as failing certification for `certifiedDepsOk`.
* `unusedAxioms`: names `a` of declarations with `kind = .axiomD` for which no declaration `d` with `d.name != a` has a dependency edge `dep` with `dep.kind = .logical` and `dep.id = a`. Environment order.
* `unusedAxiomDiags`: one `Diagnostic` with `code = .W003`, `subject =` the axiom name, and `detail = DiagCode.description .W003` ("Unused axiom") per `unusedAxioms` element, in environment order. Consumed by `L0.Env.validate` (design.md 7.2).
* `undocumentedAssumptions`: names of declarations with `kind = .assumptionD` whose `axMeta` is `none` or whose `axMeta.justification` is empty. Environment order.
* `auditReport`: a string of the form `"axdep " ++ root ++ " count=" ++ n` followed by one line `"root depends on axiom " ++ name ++ " (" ++ category ++ ")"` per `axDep` element, in discovery order; lines are joined with `"\n"` and there is no trailing newline. The category is rendered by a private map to `foundational`, `structural`, `local`, `experimental`, or `unknown` when `axMeta` is missing.

## Algorithm

`axDep` is a depth-first traversal of the logical dependency graph. Private helpers:

* `axDepFuel (e : Env) : Nat = e.foldl (fun n d => n + d.deps.length) 0 + 1`
* `axDepGo (e) : Nat -> List String -> List String -> List String -> List String` with arguments fuel, stack, visited, accumulator.

Pseudocode:

```
axDep(e, root):
    fuel := 1 + sum over d in e of length(d.deps)
    stack := [root]; visited := []; acc := []
    while stack is not empty and fuel > 0:
        pop n from stack; fuel -= 1
        if n in visited: continue
        visited := n :: visited
        match e.lookup n with
        | none   -> push nothing
        | some d -> if d.kind = axiomD and n not in acc: acc := acc ++ [n]
                    push [id of dep in d.deps if dep.kind = logical] ++ stack
    return acc
```

Discipline:

1. The visited list is consulted before every expansion; a name is expanded at most once, which yields the no-duplicates property and the first-discovery ordering of the accumulator.
2. Pushing children at the head of the stack with children kept in declaration order makes the traversal depth-first; the accumulator receives an axiom the moment it is first reached, so the output order equals the DFS discovery order.
3. Termination: every loop step consumes one fuel unit. The number of steps is at most `1 + (total pushes)`, and the total number of pushes is at most the sum of dependency-list lengths over the environment because each declaration is expanded at most once. `axDepFuel` is exactly that bound, so the traversal completes before fuel exhaustion, including on cyclic graphs. Fuel exhaustion would truncate the result, but by the bound above it is unreachable.
4. Complexity: the traversal performs O(V + E) graph operations (V visited nodes, E logical edges pushed), with a visited set consulted once per pop. Name resolution uses `Env.lookup`, an association-list scan over `e`; the Big-O statement counts graph operations, and the per-lookup cost is a property of `L0.Env.lookup`.

`unusedAxioms` is O(A * (V + E)) where A is the number of axioms: for each axiom it scans all declarations and their dependency edges. `undocumentedAssumptions`, `validateMeta`, and `certifiedOk` are linear in their input. `auditReport` is the cost of `axDep` plus linear rendering.

## Invariants

1. Every element of `axDep e root` is the name of a declaration `d` in `e` with `d.kind = .axiomD`; names that do not resolve in `e` are never collected.
2. `axDep e root` contains no duplicates, and its order is the depth-first first-discovery order from `root`.
3. Dependencies with `Dep.kind = .computational` never contribute to `axDep e root`, directly or indirectly; only `Dep.kind = .logical` edges are traversed.
4. `Axiom.certifiedOk m = false` if and only if `m.category = .experimental`; consequently `certifiedDepsOk e root = false` whenever any reachable axiom is experimental.
5. `validateMeta` emits exactly one diagnostic per missing string field, always with code `.W002`, in the fixed order description, justification, author, consistency, and emits `[]` for a complete record.
6. `axDep` terminates on every input, including environments with cyclic logical dependency edges, by the fuel bound of the Algorithm section.
7. `unusedAxioms` returns only names of declarations of kind `.axiomD`, and a self-referencing logical edge from an axiom to itself never makes that axiom used.
8. All functions are total; failures are reported as `Diagnostic` values or `Bool` results, never as panics.

## Integration Points

Depends on (exact items from `L0/Basic.lean`):

* Types: `AxiomMeta` (fields `category`, `scope`, `author`, `description`, `justification`, `consistency`), `AxiomCategory` (`.foundational`, `.structural`, `.local`, `.experimental`), `AxiomScope` (`.global`, `.module`, `.proofBound`, `.isolated`), `Decl` (fields `name`, `kind`, `ty`, `logic`, `deps`, `axMeta`, `cert`, `status`), `DeclKind` (`.axiomD`, `.assumptionD`, `.theoremD`), `Dep` (fields `id : String`, `kind : DepKind`), `DepKind` (`.logical`, `.computational`), `Env := List Decl`, `Diagnostic` (fields `code`, `subject`, `detail`).
* Functions and values: `Env.lookup : Env -> String -> Option Decl` (first match wins), `DiagCode.W002` with `DiagCode.description` = "Undocumented assumption" and severity `warning`, `DiagCode.W003` = "Unused axiom", `DiagCode.W007` = "Experimental axiom dependency".

Depended on by (consumers and the exact signatures they call):

* `L0.Kernel` certified-profile check (design.md 6.2 "a certified build cannot depend on experimental axioms"): `Axiom.certifiedDepsOk (e : Env) (root : String) : Bool` and `Axiom.hasExperimentalDep (e : Env) (root : String) : Bool` for the L0-W007 emission path.
* `L0.Env` declaration audits: the environment module carries its own `Env.axiomChecks` over the `AxiomMeta` fields defined here; the audits `Axiom.unusedAxioms` and `Axiom.undocumentedAssumptions` are exercised by `L0.Kernel` and `L0.Tests`.
* `L0.Axiom.validateMeta (m : AxiomMeta) : List Diagnostic` is the metadata gate called by any module that registers an axiom declaration (design.md 6.1).
* `L0.Axiom.auditReport (e : Env) (root : String) : String` is the reporting entry point for a per-theorem audit command.

## Known Limitations

* Name resolution inherits `Env.lookup` first-match semantics. In an environment with duplicate declaration names, `axDep` follows the first match only; uniqueness of names is assumed but not enforced here (`Env.insert` enforces it at construction time).
* `axDep` does not distinguish axiom scopes. The scope discipline of design.md 6.2 (module, proofBound, isolated) is carried in `AxiomMeta.scope` but the dependency audit treats all reachable axioms uniformly; scope-aware filtering is the caller's responsibility.
* The classical-versus-constructive question of design.md 6.4 ("Does a supposedly constructive theorem rely on classical reasoning?") is answerable from `Decl.logic` and axiom logic fields, but this module checks categories only; logic-based auditing belongs to the kernel module.
* `validateMeta` receives no declaration name, so its diagnostics carry the generic subject `"axiom"`; callers attach the declaration name to the `Diagnostic.subject` field.
* The undocumented-assumption check treats `axMeta` as the sole documentation carrier and inspects only `justification`; an assumption with an empty description or author is audited only via `validateMeta` on its metadata record.
* `certifiedDepsOk` treats an axiom with `axMeta = none` as failing certification, and `hasExperimentalDep` treats it as non-experimental; both are conservative readings of missing data.
* `auditReport` renders the category of an axiom with missing metadata as `unknown` rather than failing; the report is a rendering, not a diagnostic channel.
* The certification policy evaluates the category only; `AxiomMeta.consistency` is carried verbatim and no consistency prover is attached to this module.
