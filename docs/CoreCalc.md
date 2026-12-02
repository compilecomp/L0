# CoreCalc

## Abstract

The algebraic core calculus and its verification kernel: calculus terms with typed binders, the deterministic typing judgment over explicit contexts, the declared reduction registry, fuel-bounded normalization, and the reduction-certificate kernel that re-executes recorded steps through the registry. The module formalizes design.md L0-FOUNDATION-005. Inputs are the declared data described below; outputs are the deterministic checkers, classifications, and theorems listed, all total functions over Lean 4 core types.

## Formal Definitions

- `CalcTy`
- `CalcTerm`
- `cTypeOf`
- `cRegistry`
- `CalcTerm.csubst`
- `cStep`
- `cNormalize`
- `CalcCert`
- `CalcVerdict`
- `kernelCheck`

## Algorithm

cTypeOf is O(term * context); cStep is O(registry); cNormalize is O(fuel); kernelCheck replays O(steps) steps and performs one typing pass.

## Invariants

1. Typing is deterministic (cTypeOf_unique).
2. Beta reduction of a redex is substitution through the registry (cStep_beta).
3. The kernel check is deterministic (kernelCheck_det).
4. The kernel accepts the canonical beta certificate (kernelCheck_accepts_beta) and rejects mismatched outputs (example-checked).
5. No unrestricted recursion enters the calculus: reduction only through the declared registry, bounded by fuel.

## Integration Points

**Depends on:** see below.
**Depended on by:** see below.

Depends on: L0.Basic, L0.Diag. Depended on by: root module.

## Known Limitations

- Only beta and let-substitution rules are registered at 0.1; the full rule set of the spec is additive.
- Typing preservation under substitution is stated at the representable level; the full preservation theorem needs the complete rule system.
