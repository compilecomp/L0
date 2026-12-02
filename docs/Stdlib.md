# Stdlib

## Abstract

`L0/Stdlib.lean` formalizes the standard-library architecture of design.md 11 and the module-identity rules of design.md 10 as static data and total functions. Inputs are declaration environments (`Env` from `L0/Basic.lean`) and lists of `StdModule` records; outputs are the fixed trust classifications (`Trust`), the fixed module tree (`Stdlib.tree`), a per-declaration classification (`Stdlib.classify`), diagnostic lists (`Stdlib.audit`, `Stdlib.exportCheck`), and module content identity strings (`Stdlib.moduleIdentity`). All functions are total, side-effect free, and deterministic; audit failures surface as `Diagnostic` values, never as panics.

## Formal Definitions

- `Trust` is the enum of the five trust classifications of design.md 11: `kernelPrimitive`, `definition`, `provenTheorem`, `declaredAxiom`, `externalVerified`. There is deliberately no sixth class; an unclassified declaration is an audit finding, not a class.
- `StdArea` is the enum of the five top-level areas of the L0.STDLIB tree: `core`, `logic`, `mathematics`, `computation`, `verification`.
- `StdModule` is one module record: `area : StdArea`, `path : List Name` (dotted module path of design.md 10), `exports : List Name` (explicit export list of design.md 10), `trust : Trust`.

Public signatures (all in `namespace L0`):

```lean
inductive Trust          -- 5 constructors, DecidableEq, Repr
inductive StdArea        -- 5 constructors, DecidableEq, Repr
structure StdModule      -- area, path, exports, trust; DecidableEq, Repr
def Stdlib.tree : List StdModule
def Stdlib.classify (d : Decl) : Option Trust
def Stdlib.audit (e : Env) : List Diagnostic
def Stdlib.moduleIdentity (e : Env) (module : String) : String
def Stdlib.exportCheck (e : Env) (mods : List StdModule) : List Diagnostic
theorem Stdlib.classify_total (d : Decl) :
    Stdlib.classify d = none ∨
    Stdlib.classify d = some .kernelPrimitive ∨ Stdlib.classify d = some .definition ∨
    Stdlib.classify d = some .provenTheorem ∨ Stdlib.classify d = some .declaredAxiom ∨
    Stdlib.classify d = some .externalVerified
```

The five-class table (design.md 11):

| Trust class | Meaning | Produced by `Stdlib.classify` |
| --- | --- | --- |
| `kernelPrimitive` | Kernel primitive | never; reserved for kernel-level content |
| `definition` | Definition | `definitionD` and `functionD` declarations |
| `provenTheorem` | Proven theorem | `theoremD` declarations carrying a certificate |
| `declaredAxiom` | Declared axiom | `axiomD` declarations carrying metadata |
| `externalVerified` | External verified result | never; reserved for future external-result import |

`Stdlib.tree` is the fixed list of the 23 module records of design.md 11 at 0.1 granularity. At 0.1 every module is a structure module: `trust := .definition` and `exports := []`. Per-module status notes:

| Area | Module (`path`) | Status note at 0.1 |
| --- | --- | --- |
| core | `Core.Types` | Sorts and type formers are kernel-level in `L0/Basic.lean` (`Srt`, `Ty`); no environment declarations exported yet |
| core | `Core.Equality` | The equality term former `Term.eq` is kernel-level; equality inference rules are not registered in `ruleRegistry` yet |
| core | `Core.Functions` | Function types (`Ty.arrow`) are kernel-level; function library content is future work |
| core | `Core.Products` | Product types (`Ty.prod`) are kernel-level; content is future work |
| core | `Core.Sums` | Sum types are absent from the core grammar; module reserved |
| logic | `Logic.Constructive` | Constructive rules are registered in `Deriv` and `ruleRegistry`; theorem content is future work |
| logic | `Logic.Classical` | `excluded_middle` is registered (classical only); theorem content is future work |
| logic | `Logic.Linear` | Linear rules are registered (linear only); theorem content is future work |
| logic | `Logic.Quantifiers` | `forall_intro`, `forall_elim`, `exists_intro`, `exists_elim` are registered; content is future work |
| logic | `Logic.Relations` | Reserved; relation definitions and lemmas are future work |
| mathematics | `Mathematics.Natural` | Reserved; mathematical content is future work per design.md 11 |
| mathematics | `Mathematics.Integer` | Reserved; mathematical content is future work per design.md 11 |
| mathematics | `Mathematics.Rational` | Reserved; mathematical content is future work per design.md 11 |
| mathematics | `Mathematics.FiniteSets` | Reserved; mathematical content is future work per design.md 11 |
| mathematics | `Mathematics.Algebra` | Reserved; mathematical content is future work per design.md 11 |
| mathematics | `Mathematics.Combinatorics` | Reserved; mathematical content is future work per design.md 11 |
| computation | `Computation.FiniteStructures` | Reserved; `externalVerified` will apply where external results are imported |
| computation | `Computation.Encodings` | Reserved; `externalVerified` will apply where external results are imported |
| computation | `Computation.Algorithms` | Reserved; `externalVerified` will apply where external results are imported |
| computation | `Computation.Complexity` | Reserved; resource contracts interact with `L0-W010` |
| verification | `Verification.Certificates` | Certificate machinery lives in `L0/Cert.lean`; stdlib declarations are future work |
| verification | `Verification.DependencyAudit` | Dependency checks live in `L0/Env.lean` and this module; stdlib declarations are future work |
| verification | `Verification.ResourceContracts` | Catalog code `L0-W010` exists; contract content is future work |

Diagnostic catalog emitted by this module:

| Code | Severity | Detail | Trigger |
| --- | --- | --- | --- |
| L0-E001 | error | `undeclared identifier <target> (not exported)` | dependency target absent from every export list of `mods` (`Stdlib.exportCheck`) |
| L0-E004 | error | `theorem without certificate` | `theoremD` declaration without `cert` (`Stdlib.audit`) |
| L0-E005 | error | `axiom without metadata` | `axiomD` declaration without `axMeta` (`Stdlib.audit`) |
| L0-W008 | notice | `unclassified declaration` | `Stdlib.classify` returns `none` for the declaration (`Stdlib.audit`) |
| L0-W008 | notice | `trust audit complete` | final NOTICE of `Stdlib.audit`, subject `L0.STDLIB` |

## Algorithm

1. Classification (`Stdlib.classify`). One case analysis on `d.kind`: `axiomD` yields `declaredAxiom` when `d.axMeta` is `some`, else `none`; `theoremD` yields `provenTheorem` when `d.cert` is `some`, else `none`; `definitionD` and `functionD` yield `definition`; `sortD`, `typeD`, `logicD`, and `assumptionD` yield `none`. Time `O(1)`, space `O(1)`.
2. Audit traversal (`Stdlib.audit`). One pass over `e` in declaration order. Per declaration, at most three diagnostics are appended in the fixed order: metadata check (L0-E005), certificate check (L0-E004), classification check (L0-W008). One W008 NOTICE with detail `trust audit complete` is appended after the last declaration. Time `O(N)` for `N` declarations, space `O(N)` for the output.
3. Identity computation (`Stdlib.moduleIdentity`). First the slice: declarations of `e` whose name carries `module ++ "."` as a prefix (dotted-prefix membership; design.md 10 module paths are dotted). Then the names are sorted ascending under `String.compare` with merge sort, so the result is independent of declaration order. Finally the names are joined with `,`. Time `O(N * L + S log S * L + T)` where `N` is the environment size, `S` the slice size, `L` the name length bound, and `T` the total output length; space `O(T)`.
4. Export check (`Stdlib.exportCheck`). The export lists of `mods` are flattened into one list. For each declaration of `e` in declaration order and each of its dependency edges in edge order, an L0-E001 diagnostic is emitted when the edge target is not a member of the flattened export list. Time `O(E * X)` worst case for `E` dependency edges and `X` exported names (linear membership scan), space `O(E)`.

Assumptions: declaration names in an environment are unique (CEP:ASSUMES of the file header); the audit resolves no names, so it is unaffected by shadowing, while the export check compares raw dependency target strings against export names.

## Invariants

1. No sixth class: `Stdlib.classify_total` proves that for every `d : Decl`, `Stdlib.classify d` is `none` or one of the five `Trust` values. There is no sixth category called "probably correct" (design.md 11).
2. Determinism: every function is a pure function of its inputs; list traversals preserve declaration order, and dependency order within one declaration.
3. Audit completeness: every declaration of `e` contributes at most one L0-E005, one L0-E004, and one L0-W008 diagnostic; `Stdlib.audit e` always ends with exactly one diagnostic of detail `trust audit complete`.
4. Tree stability: `Stdlib.tree` is a fixed literal of 23 records; 5 in `core`, 5 in `logic`, 6 in `mathematics`, 4 in `computation`, 3 in `verification`; every record has empty exports at 0.1.
5. Export discipline: `Stdlib.exportCheck e mods = []` implies every dependency target of every declaration in `e` occurs in the union of the export lists of `mods` (design.md 10: an import cannot silently introduce unexported declarations).
6. Totality: no panics and no partial behavior; every audit failure is a `Diagnostic` value; all traversals are structural and terminate.

## Integration Points

Depends on: `L0.Basic` only. Exact items used: the types `Env`, `Decl`, `DeclKind`, `Dep`, `Name`, `Diagnostic`, `DiagCode` (constructors `.E001`, `.E004`, `.E005`, `.W008`), and the `Decl` field accessors `name`, `kind`, `deps`, `axMeta`, `cert` plus the `Dep` field accessor `id`.

Depended on by:

- `Main`: trust audit in check pipeline; consumes `Stdlib.audit : Env → List Diagnostic` over the environment of the check pipeline, and may consume `Stdlib.classify : Decl → Option Trust`, `Stdlib.exportCheck : Env → List StdModule → List Diagnostic`, and `Stdlib.moduleIdentity : Env → String → String` for per-module identity reporting.
- `L0.STDLIB` content modules (future): reclassify their `StdModule` records and populate `exports` as their declarations are formalized.

Cross-module signatures (all in `namespace L0`):

```lean
Stdlib.tree           : List StdModule
Stdlib.classify       : Decl → Option Trust
Stdlib.audit          : Env → List Diagnostic
Stdlib.moduleIdentity : Env → String → String
Stdlib.exportCheck    : Env → List StdModule → List Diagnostic
```

## Known Limitations

- The tree records 0.1 structure only: the mathematical content of the Mathematics and Computation modules is future work per design.md 11. Every module currently carries `trust := .definition` with empty exports, and the per-module status notes in Formal Definitions record what exists where.
- `externalVerified` is reserved for future external-result import; `kernelPrimitive` is reserved for kernel-level content. `Stdlib.classify` produces neither value today, which `Stdlib.classify_total` records; both classes become reachable only by extending the classification rules.
- Module versioning and content hashes are design.md 10 future work: `Stdlib.moduleIdentity` provides the content identity string only (sorted, comma-joined declaration names); versions, hashes, and per-import identity verification are outside the scope of this module.
- Membership rule: `Stdlib.moduleIdentity` treats a declaration as belonging to `module` exactly when its name carries the module path as a dotted prefix. Environments that do not encode module membership in declaration names yield an empty slice and therefore the empty identity string.
- Export check scope: `Stdlib.exportCheck` compares dependency targets against the union of all export lists. It does not verify that an exported name resolves to a declaration in the environment, does not distinguish which module a declaration belongs to, and does not model per-module import statements.
- W008 reuse: the audit reuses diagnostic code `L0-W008` (catalog description "Unused declaration") for the classification finding and the audit-complete NOTICE, per the audit contract; the `detail` field distinguishes the cases and the NOTICE subject is the constant `L0.STDLIB`.
- Build wiring: `L0.Stdlib` typechecks and builds as a module target (`lake build L0.Stdlib`, `lake env lean L0/Stdlib.lean`), but it is not yet listed in the imports of `L0.lean`; adding that import is left to the integrator of the root module.
