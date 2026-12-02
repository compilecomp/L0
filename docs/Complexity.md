# Complexity

## Abstract

The computational model, resource semantics, and complexity space: cost bound expressions with a polynomial-shape checker and degree accounting, the primitive registry with declared cost contracts, the deterministic machine step charging exactly the declared cost to the work meter and the operand footprint to the space meter, faults, certified complexity claims, and the six-axis complexity profile (work, depth, width, space, communication, time-on-P) with regional classification. The module formalizes design.md L0-FOUNDATION-006 and the complexity-space continuation. Inputs are the declared data described below; outputs are the deterministic checkers, classifications, and theorems listed, all total functions over Lean 4 core types.

## Formal Definitions

- `CostBound`
- `CostBound.degree`
- `polyShape`
- `CostContract`
- `Primitive`
- `primitiveRegistry`
- `registryOk`
- `Meters`
- `MachineCfg`
- `Fault`
- `evalBound`
- `machineStep`
- `ComplexityClaim`
- `claimCheck`
- `ComplexityProfile`
- `ProfileRegion`
- `profileRegion`
- `profileOk`

## Algorithm

polyShape is O(bound); evalBound is O(bound); machineStep is O(registry) plus the charge; profileRegion is O(1); claim and profile checks are O(size).

## Invariants

1. The step function is deterministic (machineStep_det).
2. Meters never decrease under a successful step (machineStep_meters_mono).
3. Work and space are charged by distinct rules: work takes the declared contract bound, space takes the operand footprint.
4. Unknown-cost primitives fault instead of executing (machineStep; example-checked).
5. Claims without evidence are rejected (claimCheck_rejects_no_evidence).
6. Region classification is deterministic (profileRegion_det) and honest: profiles are classified by declared data, never by a single Big-O value.

## Integration Points

Depends on: L0.Basic, L0.Diag. Depended on by: root module.

## Known Limitations

- Declared cost contracts are data: the module enforces exact charging, not the truth of the bounds.
- The spec does not claim polynomial-time algorithms for NP-complete problems exist; this module formalizes accounting and claim certification, not such claims.
