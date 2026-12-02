# Expr

## Abstract

The symbolic expression and transformation layer: symbolic terms with arity checking, exact literal arithmetic with deterministic normalization, declared rewrite rules with fuel-bounded application, computation certificates with an independent replay verifier, equation systems with witness-based status, and the resource-cost records every executable operation returns. The module formalizes design.md L0-FOUNDATION-004 8, 10-16. Inputs are the declared data described below; outputs are the deterministic checkers, classifications, and theorems listed, all total functions over Lean 4 core types.

## Formal Definitions

- `SymTerm`
- `SymTerm.eq'`
- `SymTerm.size`
- `arityOk`
- `arityError`
- `addNorm`
- `RewriteRule`
- `RewriteStep`
- `applyRule`
- `rewriteLoop`
- `ComputationCert`
- `ReplayVerdict`
- `verifyCert`
- `EqSystem`
- `SatStatus`
- `evalNode`
- `checkEq`
- `checkSystem`
- `OpCost`
- `costOf`

## Algorithm

Arity checking is O(term); addNorm is O(1) at the root; applyRule is O(registry); rewriteLoop is fuel-bounded; verifyCert replays O(steps) steps; cost accounting follows the fuel bound.

## Invariants

1. Rewriting with fixed fuel and registry is deterministic (rewriteLoop_det).
2. The certificate verifier accepts a recorded sequence iff replay succeeds (verifyCert; acceptance and rejection both example-checked).
3. Fuel accounting: applications never exceed the given fuel (costOf_fuel_bound).
4. Normalization is idempotent on its redex (addNorm_lit_idem) and stable on unchanged terms (addNorm_stable).

## Integration Points

**Depends on:** see below.
**Depended on by:** see below.

Depends on: L0.Basic, L0.Diag, L0.Algebra. Depended on by: root module.

## Known Limitations

- Rewrite semantics is leftmost-outermost with a first-match registry; the rule bodies are function references, not pattern-matching over term syntax.
- The verifier replays recorded steps but does not itself prove the declared preserved-properties; those claims remain obligation data.
