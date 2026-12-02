# Coverage

## Abstract

Program completeness, specification coverage, and behavioral closure: the coverage matrix between specifications and program behaviors, the deterministic completeness classification, and the behavioral-closure claim structure with the honest reporting rule. The module formalizes design.md L0-FOUNDATION-025. Inputs are the declared data described below; outputs are the deterministic checkers, classifications, and theorems listed, all total functions over Lean 4 core types.

## Formal Definitions

- `Behavior`
- `SpecItem`
- `CoverageEntry`
- `CoverageEntry.ok`
- `CoverageMatrix`
- `behaviorsCovered`
- `specsExercised`
- `ProgramCompleteness`
- `programCompletenessOf`
- `BehaviorClosure`
- `BehaviorClosure.ok`

## Algorithm

The coverage checkers are O(specs * behaviors); the classification is O(matrix); closure acceptance is O(1).

## Invariants

1. Unverified entries never count as coverage (CoverageEntry.ok).
2. The classification is deterministic (programCompletenessOf_det).
3. A program is complete only when every behavior is covered by verified evidence and every specification is exercised (programCompletenessOf).
4. Closure claims without exhaustiveness evidence are rejected (BehaviorClosure_rejects_no_evidence).

## Integration Points

**Depends on:** see below.
**Depended on by:** see below.

Depends on: L0.Basic, L0.Diag. Depended on by: root module.

## Known Limitations

- Coverage is over declared behaviors only; inferring the behavior set from source is the frontend layer's task.
- The exhaustiveness evidence is a reference; proving behavioral closure remains the verifier's obligation.
