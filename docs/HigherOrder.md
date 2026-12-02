# HigherOrder

## Abstract

The higher-order layer: higher-order types (base, arrow, predicate), typed lambda terms with capture-avoiding substitution, function declarations, the four lifted judgments, higher-order quantifiers with instantiation and beta reduction, extensionality as declared data, the two semantics profiles with their mechanical claim rule, and the logical-isolation bridge gate. The module formalizes design.md L0-FOUNDATION-002 2.1-2.9. Inputs are the declared data described below; outputs are the deterministic checkers, classifications, and theorems listed, all total functions over Lean 4 core types.

## Formal Definitions

- `HoTy (hoBase`
- `arrow`
- `predTy)`
- `HoTerm (typed binders)`
- `FunDecl`
- `HoEnv`
- `ProofJudg`
- `Semantics (syntactic/henkin/full)`
- `HoProfile`
- `SemClaim`
- `FullClaimAssumption`
- `FunExt`
- `Bridge`
- `CrossRej`

## Algorithm

Substitution (HoTerm.subst) recurses structurally over terms; betaStep applies the leftmost-outermost redex; betaNorm is fuel-bounded; typeOf and isProp are mutually recursive deterministic functions over an explicit context. Substitution O(term), typing O(term * context).

## Invariants

1. Substitution under a binder of the same name is blocked (HoTerm.subst_blocked).
2. Typing is deterministic (Ho.type_unique).
3. Full-semantics claims are never mechanically accepted (Ho.claim_henkin_only).
4. No cross-system move without a declared bridge (Ho.unbridged_cross_false).
5. The no-capture contract: substitution never renames into scope.

## Integration Points

**Depends on:** see below.
**Depended on by:** see below.

Depends on: L0.Basic. Depended on by: root module L0.lean.

## Known Limitations

- Profiles are declarative data plus a claim rule; no Henkin model construction or completeness proof is attempted.
- Substitution uses conservative blocking (no alpha-renaming); blocked occurrences stay unsubstituted.
- Step-level proof checking stays with L0.Kernel (design.md 8.2); the proof judgment here is metadata-level.
