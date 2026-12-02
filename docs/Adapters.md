# Adapters

## Abstract

Semantic adapters, language frontends, and verified translation boundaries: the adapter registry, frontend declarations with representation kinds, the translation-step contract between representations, translation chains with provenance, and the boundary check that gates analysis by declared adapter support (chain reachability is the separate chainOk check). The module formalizes design.md L0-FOUNDATION-023. Inputs are the declared data described below; outputs are the deterministic checkers, classifications, and theorems listed, all total functions over Lean 4 core types.

## Formal Definitions

- `FrontendAdapter`
- `FrontendAdapter.usable`
- `TranslationStep`
- `TranslationStep.ok`
- `chainOk`
- `Provenance`
- `Provenance.ok`
- `boundaryOk`

## Algorithm

The boundary check is O(adapters); chain checking is O(chain length).

## Invariants

1. Only declared, named adapters are usable (FrontendAdapter.usable).
2. Translation steps connect distinct representations with evidence (TranslationStep.ok).
3. The boundary gate rejects undeclared representations (boundary_rejects_undeclared); it checks adapter support only, with chain reachability as the separate explicit chainOk check.
4. A chain must be nonempty, start at the declared source representation, and end at the declared target (chainOk; the empty chain fails by construction).
5. Every translation step records its provenance (Provenance.ok).

## Integration Points

Depends on: L0.Basic, L0.Diag. Depended on by: root module.

## Known Limitations

- Translation preservation is carried as evidence references; the verified-translation proofs themselves are the obligation of the multi-level layer (022).
- The registry is a flat list; adapter versioning is future work.
