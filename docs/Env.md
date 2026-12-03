# Env

## Abstract

`L0/Env.lean` implements static analyses over the declaration environment `Env` of `L0/Basic.lean`. Inputs are `Env` values, i.e. ordered lists of `Decl`; outputs are derived views of the dependency structure (`Env.depGraph`, `Env.names`, `Env.reachable`, `Env.findCycle`), diagnostic lists (`Env.validate` and its section functions), and environments constructed without duplicates (`Env.build`). All functions are total, side-effect free, and deterministic; every failure is reported as a `Diagnostic` value, never as a panic.

## Formal Definitions

Fix an environment `e : Env` with `N = e.length` declarations and `E = (Env.depGraph e).length` logical dependency edges.

- The declaration dependency graph of design.md 10 is `G = (V, E)` where `V = Env.names e` and an edge `(u, v)` exists exactly when some declaration `d` with `d.name = u` carries a dependency `dep` with `dep.id = v` and `dep.kind = logical`. `Env.depGraph` enumerates these edges in declaration order, and in dependency order within each declaration. Computational dependencies never appear in `G`.
- The restricted graph `G_TD` used for cycle detection keeps only the nodes whose declaration kind is `theoremD` or `definitionD` and only the logical edges whose source and target are both in that node set.
- `Env.reachable e r` is the set of names reachable from `r` in `G`, including `r` itself when `Env.lookup e r` is `some`, as a duplicate-free list in first-discovery (DFS preorder) order. Every element of the result resolves in `e`.
- `Env.findCycle e` is `some w` when `G_TD` contains a cycle, where `w` is a witness path `[c, ..., c]` consisting of the cycle root `c` followed by the path from `c` back to `c`; it is `none` when `G_TD` is acyclic.

Public signatures:

```lean
def Env.depGraph (e : Env) : List (String × String)
def Env.names (e : Env) : List String
def Env.reachable (e : Env) (root : String) : List String
def Env.findCycle (e : Env) : Option (List String)
def Env.undeclaredDeps (e : Env) : List Diagnostic
def Env.duplicates (e : Env) : List Diagnostic
def Env.axiomChecks (e : Env) : List Diagnostic
def Env.theoremChecks (e : Env) : List Diagnostic
def Env.incompleteDeps (e : Env) : List Diagnostic
def Env.unusedDeclarations (e : Env) : List Diagnostic
def Axiom.unusedAxiomDiags (e : Env) : List Diagnostic
def Env.validate (e : Env) : List Diagnostic
def Env.build (ds : List Decl) : Option Env × List Diagnostic
```

Range constraints: every diagnostic emitted by this module has a code in `{E001, E004, E005, E008, W003, W006, W008}` and a detail drawn from the fixed catalog below; the subject is a declaration name of `e`, except for the cycle diagnostic where the subject is the first witness name. The W003 diagnostics are produced by `Axiom.unusedAxiomDiags` (one L0-W003 per axiom declaration unreferenced by any other declaration's logical dependencies) and appended by `Env.validate`. `Env.build ds = (some e, [])` requires that no name occurs twice in `ds`; `Env.build ds = (none, [diag])` reports the first duplicated name and the built prefix is discarded.

Diagnostic catalog emitted by this module:

| Code | Detail | Trigger |
| --- | --- | --- |
| L0-E001 | `undeclared identifier <target>` | dependency target does not resolve in `e` (design.md 12 INV-01) |
| L0-E004 | `duplicate declaration` | name occurs more than once beyond the first occurrence |
| L0-E004 | `duplicate declaration <name>` | `Env.build` stopped at the first duplicate |
| L0-E004 | `metadata on non-axiom declaration` | non-`axiomD` declaration carries `axMeta` |
| L0-E004 | `theorem without certificate` | `theoremD` declaration without `cert` (design.md 12 INV-06) |
| L0-E005 | `axiom without metadata` | `axiomD` declaration without `axMeta` (design.md 12 INV-04) |
| L0-E008 | `circular proof dependency <path>` | cycle in `G_TD`, path rendered as `A -> B -> A` (design.md 7.2) |
| L0-W006 | `incomplete dependency <target>` | certified declaration logically depends on a `theoremD` that is not certified (design.md 12 INV-08) |
| L0-W008 | `unused declaration` | auditable kind not referenced by any other declaration via any dependency edge |
| L0-W003 | `Unused axiom` | axiom declaration unreferenced by any other declaration's logical dependencies (`Axiom.unusedAxiomDiags`, appended by `Env.validate`; design.md 7.2) |

## Algorithm

1. Graph construction. `Env.depGraph` maps each declaration to the list of `(name, target)` pairs of its logical dependencies and flattens the result. Time `O(N + E)`, space `O(E)`.
2. DFS reachability (`Env.reachableGo`). An explicit work stack is seeded with the root. Each step pops a name; if unvisited, the name is appended to the visited list (the output order) and its resolved logical targets are pushed ahead of the remaining stack, preserving DFS preorder. The step count is bounded by the number of pushes, which is at most `1 + E` (the root plus one push per logical edge of an entered declaration); the fuel `E + N + 2` therefore never runs out. Time `O(N * (N + E))` worst case because name resolution and the visited append are linear scans; space `O(N + E)`.
3. Cycle witness (`Env.cycleDfs` / `Env.cycleSuccs` / `Env.findCycleGo`). For each name in declaration order, one depth-first search over `G_TD` is run with a fresh visited set and an explicit path. When a successor is already on the current path, the witness is `path.dropWhile (!= x) ++ [x]`. Roots are iterated in declaration order, successors follow the declaration order of the dependency lists, and the first search that finds a back edge determines the witness, so the result is a pure function of the input. The per-root fuel `2 * N + 2 * E + 4` exceeds the worst-case step count `N + 2 * E + 1` of one search. Time `O(N * (N + E))` worst case, space `O(N + E)`.
4. Validation order. `Env.validate` concatenates the sections in the fixed order: duplicates, undeclaredDeps, axiomChecks, theoremChecks, cycle (at most one L0-E008 with the rendered witness), incompleteDeps, unusedDeclarations, unusedAxiomDiags. Within each section, diagnostics follow declaration order, and dependency order within one declaration. Time `O(N * (N + E))` worst case, dominated by the cycle search and the per-declaration reference scans of `unusedDeclarations` and `unusedAxiomDiags`.
5. Construction (`Env.build`). Folds `Env.insert` over the declarations in order; `Env.insert` scans the accumulated environment for the name, so construction stops at the first duplicate. Time `O(N^2)`, space `O(N)`.

Assumptions: name resolution uses `Env.lookup`, i.e. first occurrence wins; analyses that resolve names consider only the first declaration with a given name.

## Invariants

1. `Env.validate` emits diagnostics in the fixed section order given above; every list returned by this module is ordered by declaration position of the offending declaration, and by dependency position within one declaration.
2. `Env.findCycle e = none` implies the restricted logical graph `G_TD` is acyclic: every cycle node is reachable from its own name, roots are iterated in declaration order, and a depth-first search from a root that reaches a cycle always finds a back edge.
3. `Env.reachable e r` contains no duplicates; every element resolves in `e`; when `Env.lookup e r` is `some`, the root itself is the first element.
4. `Env.build ds = (some e, [])` implies every declaration of `ds` occurs in `e`, in the original order, and no declaration is lost; `Env.build ds = (none, [diag])` implies a duplicate name was encountered and the returned diagnostic names it.
5. Computational dependency edges never appear in `Env.depGraph`, `Env.reachable`, or `Env.findCycle` results.
6. All functions are total and deterministic: the output is a pure function of the input; no panic, no partial behavior, and the fuel bounds computed from the input exceed the worst-case step counts, so truncation cannot occur.
7. Every emitted diagnostic has a code and detail from the catalog in Formal Definitions.

## Integration Points

Depends on: `L0.Basic` and `L0.Axiom`. Exact items used from `L0.Basic`: the types `Env`, `Decl`, `Dep`, `DepKind`, `DeclKind`, `ProofStatus`, `Diagnostic`, `DiagCode` (constructors `.E001`, `.E004`, `.E005`, `.E008`, `.W003`, `.W006`, `.W008`), and the functions `Env.lookup : Env → String → Option Decl` and `Env.insert : Env → Decl → Option Env`. From `L0.Axiom`: `Axiom.unusedAxiomDiags : List Decl → List Diagnostic` (appended by `Env.validate`).

Depended on by:

- `L0.Kernel`: declaration resolution and dependency closure; consumes `Env.names`, `Env.reachable`, and `Env.findCycle`, and resolves declarations through `Env.lookup`.
- `Main`: validation pipeline; consumes `Env.validate` and `Env.build`.

Cross-module signatures (all in `namespace L0`):

```lean
Env.depGraph            : Env → List (String × String)
Env.names               : Env → List String
Env.reachable           : Env → String → List String
Env.findCycle           : Env → Option (List String)
Env.validate            : Env → List Diagnostic
Env.build               : List Decl → Option Env × List Diagnostic
```

## Known Limitations

- First-name-wins shadowing: `Env.lookup` returns the first declaration with a matching name. `Env.duplicates` reports such collisions, but reachability, cycle search, and dependency checks resolve names to the first occurrence only.
- Cycle detection covers theorems and definitions only. A logical cycle that passes through an assumption, axiom, or other kind of declaration is outside `G_TD` and is not reported by `Env.findCycle`.
- `Env.reachable` silently omits unresolved dependency targets; those targets are reported by `Env.undeclaredDeps` instead.
- Imports are modeled as dependency edges only. The module-level constructs of design.md 10 (explicit import statements, export lists, module versions, and content identity) are outside the scope of this module and are future work.
- `Env.unusedDeclarations` excludes self-references: a declaration referenced only by itself is reported as unused. A recursive function that references only itself therefore surfaces as L0-W008.
- The cycle search runs a fresh depth-first search per root, giving `O(N * (N + E))` where an SCC computation (Tarjan-style) would achieve `O(N + E)`.
- The DFS procedures are fuel-bounded for termination; the fuels are computed from the input (`E + N + 2` for reachability, `2 * N + 2 * E + 4` per cycle search) and exceed the worst-case step counts, so the bounded traversal cannot truncate a result.
