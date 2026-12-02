# SemModel

## Abstract

Semantic model architecture, model adequacy, target correspondence, and the multi-level verification architecture: the adequacy declaration tying models to their evidence, the correspondence record tying models to external targets, the verification-level lattice, the refinement-link structure between levels, and the cross-level composition contract. The module formalizes design.md L0-FOUNDATION-021/022. Inputs are the declared data described below; outputs are the deterministic checkers, classifications, and theorems listed, all total functions over Lean 4 core types.

## Formal Definitions

- `SemModel`
- `AdequacyDecl`
- `AdequacyDecl.ok`
- `ModelClaim`
- `ModelClaim.admissible`
- `Correspondence`
- `Correspondence.ok`
- `VerifyLevel`
- `VerifyLevel.rank`
- `RefinementLink`
- `RefinementLink.ok`
- `composeVerdict`

## Algorithm

Adequacy and correspondence checks are O(1); composition is O(links); the level rank is O(1).

## Invariants

1. A model claim is admissible only with a well-formed adequacy declaration naming the same model (ModelClaim.admissible, ModelClaim_no_adequacy_rejected).
2. A correspondence supports verification only when validated with nonempty evidence (Correspondence.ok).
3. Refinement links descend the lattice strictly and carry evidence (RefinementLink.ok).
4. Without a declared link, no verdict lifting is possible (composeVerdict_no_links); links without evidence are rejected by the composer (composeVerdict_rejects_no_evidence).

## Integration Points

**Depends on:** see below.
**Depended on by:** see below.

Depends on: L0.Basic, L0.Diag. Depended on by: root module.

## Known Limitations

- Adequacy is declared evidence, never proven here; the module records what must be discharged and by whom.
- The level lattice is fixed at five levels; additional levels are additive per spec.
