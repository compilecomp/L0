# Tests

## Abstract

`L0/Tests.lean` implements the deterministic self-test program of the L0 specification: the five regression suites of design.md 13 (type safety, proof integrity, axiom integrity, information integrity, logical isolation), the twelve invariant checks of design.md 12 (INV-01 to INV-12), and a suite of adversarial certificates. Inputs are the public APIs of the L0 modules applied to a private fixture environment (one documented foundational axiom `A`, one experimental axiom `X`, certified theorems `T1` and `T4`, the incomplete theorem `T2`, and auxiliary environments for dependency, cycle, and mutation cases). Outputs are a list of `TestResult` records, a summary triple, and an `IO` runner that prints failures and returns an exit code.

## Formal Definitions

One executed expectation is a `TestResult`:

```lean
structure TestResult where
  name : String    -- registry key, nonempty, unique within Tests.all
  passed : Bool    -- the executed expectation
  detail : String  -- single-line explanation, possibly empty
  deriving Repr
```

The expectation constructor and the suite signatures:

```lean
def Tests.check (name : String) (b : Bool) (detail : String := "") : TestResult
def Tests.suiteA : List TestResult            -- design.md 13, type safety, 6 entries
def Tests.suiteB : List TestResult            -- design.md 13, proof integrity, 8 entries
def Tests.suiteC : List TestResult            -- design.md 13, axiom integrity, 6 entries
def Tests.suiteD : List TestResult            -- design.md 13, information integrity, 4 entries
def Tests.suiteE : List TestResult            -- design.md 13, logical isolation, 6 entries
def Tests.suiteInvariants : List TestResult   -- design.md 12, INV-01..INV-12, 12 entries
def Tests.suiteAdversarial : List TestResult  -- mutated certificates, 8 entries
def Tests.all : List TestResult               -- suiteA ++ ... ++ suiteAdversarial, 50 entries
```

The summary is the triple `(total, passed, failed)` where `total = Tests.all.length`, `passed` counts the entries with `passed = true`, and `failed = total - passed`:

```lean
def Tests.summary : Nat × Nat × Nat
```

The runner contract:

```lean
def Tests.run : IO UInt32
```

`Tests.run` prints one line `"FAIL <name> <detail>"` per failing entry in the order of `Tests.all` (the detail is omitted when empty), then prints the summary line `"self-test total=<n> passed=<p> failed=<f>"`, and returns `0` when `failed = 0` and `1` otherwise.

Evaluation model: every Boolean is the result of plain function application of public API calls, compared with `==` over types with decidable equality. No `decide` and no `native_decide` occur in the test definitions; the Booleans are evaluated by compiled code when `Tests.all` is forced inside the `IO` runner. Three compile-time `example`s at the end of the file complement INV-12 by composing `Rules.apply_sound` with concrete `Deriv` derivations; the elaborator checks them at build time.

## Algorithm

1. Build the fixture declarations, environments, kernels, and mutation certificates as private definitions.
2. Evaluate the seven suites in order; each entry applies public API functions to the fixtures and compares the result against the expected verdict or diagnostic.
3. Concatenate the suites into `Tests.all`; compute `Tests.summary` by one pass over the list.
4. Print one line per failing entry and the summary line; map `failed = 0` to exit code `0`, anything else to `1`.

The total work is `O(sum of per-suite work)`; it is dominated by the `Kernel.Check` calls, each of cost `O(S * (R + P + V + T))` over steps, rules, premises, and typing (see docs/Kernel.md), plus the `O(V + E)` graph traversals of `Env` and `Axiom`. Memory is `O(size of fixtures + diagnostics produced)`. The program is deterministic: no locale, no time, no random sources; all orderings follow the fixed traversal orders of the called modules.

Per-suite mapping to design.md:

| Suite | design.md source | Entries | Modules and functions exercised |
| --- | --- | --- | --- |
| A | 13 Suite A (type safety) | 6 | `TypeCheck.eqWellTyped`, `TypeCheck.typeOfTerm`, `TypeCheck.typeOfProp`, `Kernel.Check`, `Kernel.checkDiagnostics` |
| B | 13 Suite B (proof integrity) | 8 | `Rules.apply`, `Cert.validateStructure`, `Cert.holeFree`, `Kernel.Check`, `Kernel.checkDiagnostics`, `Env.findCycle`, `Env.validate` |
| C | 13 Suite C (axiom integrity) | 6 | `Axiom.validateMeta`, `Axiom.axDep`, `Axiom.hasExperimentalDep`, `Axiom.certifiedDepsOk`, `Kernel.Check`, `Kernel.checkDiagnostics`, `Env.insert` |
| D | 13 Suite D (information integrity) | 4 | `Env.depGraph`, `Env.undeclaredDeps`, `Env.reachable`, `DepKind` |
| E | 13 Suite E (logical isolation) | 6 | `Rules.apply`, `Rules.systemOk`, `Kernel.Check`, `Kernel.checkDiagnostics` |
| Invariants | 12 (INV-01..INV-12) | 12 | `Env.undeclaredDeps`, `Env.axiomChecks`, `Env.incompleteDeps`, `Axiom.validateMeta`, `TypeCheck.eqWellTyped`, `Parser.parse`, `Kernel.holesOk`, `Kernel.Check`, `Rules.apply`, `Rules.systemOk`, `DepKind`, `Diag.sortDiagnostics`, `Diag.render`, compile-time `Rules.apply_sound` examples |
| Adversarial | 13 (mutation testing, adversarial certificates) | 8 | `Cert.validateStructure`, `Kernel.Check`, `Kernel.checkDiagnostics` |

The fixture certificate `fxT1Cert` is the minimal certificate that `Kernel.Check` accepts at 0.1: a well-typed target `P` under the explicit context `[("P", Prop.constructive)]`, an empty step list, and the resolvable dependency `A`. The adversarial suite derives eight single-field mutants from it; each mutant must be rejected by `Kernel.Check` and, where specified, must carry the corresponding diagnostic (`L0-E004`, `L0-E003`, `L0-E006`, `L0-W007`, `L0-W001`).

## Invariants

1. Every expectation calls a public API of the L0 modules. No expectation returns a hardcoded `true`; the single exception is INV-11, whose mechanically checkable part at 0.1 is parser acceptance and whose detail string states the limitation explicitly.
2. Failures print deterministically: exactly one line per failing entry, in the order of `Tests.all`, with the fixed prefix `FAIL` and no timestamps, locale data, or environment reads.
3. Exit code contract: `Tests.run` returns `0` if and only if `failed = 0`, and `1` otherwise. All called functions are total (returning `Option`, `Bool`, or `List Diagnostic`), so the runner cannot panic.

## Integration Points

* Depends on:
  * `L0.Basic`: `Term`, `Ty`, `Srt`, `Lit`, `Ctx`, `LCtx`, `Subst`, `Step`, `Cert`, `SorryInfo`, `RuleId`, `Deriv`, `Diagnostic`, `DiagCode`, `Severity`, `ProofStatus`, `Profile`, `AxiomMeta`, `DeclKind`, `Decl`, `Dep`, `DepKind`, `Env`, `Env.insert`, `LogicId`.
  * `L0.TypeCheck`: `TypeCheck.eqWellTyped`, `TypeCheck.typeOfTerm`, `TypeCheck.typeOfProp`.
  * `L0.Rules`: `Rules.apply`, `Rules.systemOk`, `Rules.apply_sound`, `Rules.PremDerived` (compile-time examples).
  * `L0.Cert`: `Cert.validateStructure`, `Cert.holeFree`.
  * `L0.Axiom`: `Axiom.validateMeta`, `Axiom.axDep`, `Axiom.hasExperimentalDep`, `Axiom.certifiedDepsOk`.
  * `L0.Diag`: `Diag.render`, `Diag.sortDiagnostics`.
  * `L0.Env`: `Env.depGraph`, `Env.reachable`, `Env.findCycle`, `Env.validate`, `Env.undeclaredDeps`, `Env.axiomChecks`, `Env.incompleteDeps`.
  * `L0.Parser`: `Parser.parse`, `Parser.Program`, `Parser.identityExample`.
  * `L0.Kernel`: `Kernel`, `Verdict`, `Kernel.Check`, `Kernel.checkDiagnostics`, `Kernel.holesOk`.
* Depended on by: `Main` (the `--self-test` mode consumes `Tests.run` and the exit code contract); verification harnesses of the form `import L0.Tests` plus `#eval Tests.summary`. The module is imported by `L0.lean`, so `lake build` elaborates it, and the `l0` executable links it; `Main` dispatches the `--self-test` flag to `Tests.run` and returns the standards.md 50.1 exit code.

## Known Limitations

1. INV-11 (resource transparency): resource contracts are specified by design.md 11 but not enforced at 0.1. The test asserts parser acceptance and states the limitation in its detail string.
2. INV-03 (explicit imports): the 0.1 surface grammar makes `depends_on` optional, so the acceptance condition "no hidden dependencies" is only partially checkable. The test asserts that parsing introduces no dependency edges and that unresolved targets are flagged by `Env.undeclaredDeps`.
3. INV-09 (information accountability): only the distinctness of `DepKind.logical` and `DepKind.computational` and the separation of the dependency graph are checkable. The information contracts of design.md 9 (`W009`) have no emission site at 0.1 and are not exercised.
4. INV-12 (kernel soundness): the test exercises the rule-local soundness composition (`Rules.apply_sound` applied to concrete derivations). The theorem that `Kernel.Check = valid` implies derivability (design.md 8.4) is future work and is not tested here.
5. Suite D: the design.md 13 items "reject unjustified constraint removal", "verify semantic preservation certificates", and "verify transformation contracts" have no 0.1 mechanism. The suite covers undeclared external assumptions and dependency-category separation only.
6. Linear resource duplication (design.md 13 Suite E) has no dedicated check: `LCtx.discharge` removes exactly one binding and the 0.1 rule set cannot express duplication. Only the resource-absent misuse is tested.
7. Step-level coverage at 0.1: no constructive certificate with a nonempty step list can validate under the current modules, because the first step of a constructive certificate cannot verify (every constructive rule requires verified premises, and the assumption rule's hypothesis reference is rejected by the structural premise check; see items 8 and 9). The valid fixture certificate is therefore minimal, and the adversarial suite mutates its certificate-level fields.
8. Assumption references: `Kernel.effectiveSubst` and `Parser.parse` resolve the assumption rule's premise reference against the step assumption context, while `Cert.validateStructure` check 3 flags any premise reference that does not name a strictly earlier step. Suite B records this inconsistency; certificates in the design.md 5.2 style are currently rejected.
9. Certificate identifiers: `Parser.parse` generates certificate identifiers with dots (`"<name>.proof"`, `"<name>.axiom"`), while `Cert.validateStructure` accepts only simple identifiers per `Name.isValid`. Suite B records this inconsistency; hand-built fixtures use dot-free identifiers.
10. Empty-step certificates: `Kernel.certValid` accepts certificates with no steps whose target is well-typed, and the logical-system registry gate fires only inside step checking, so such certificates bypass both proof obligations and system registration. Suite B records the acceptance; the diagnostic report still emits `L0-E006` for unregistered systems.
