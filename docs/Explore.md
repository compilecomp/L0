# Explore

## Abstract

Formal reasoning, state-space exploration, and counterexample discovery: explicit transition systems with well-formedness, fuel-bounded breadth-first exploration with an explored-set ledger, the completeness statuses of an exploration, counterexample records with trace evidence, and the safety-reachability claim the explorer supports. The module formalizes design.md L0-FOUNDATION-017. Inputs are the declared data described below; outputs are the deterministic checkers, classifications, and theorems listed, all total functions over Lean 4 core types.

## Formal Definitions

- `TransitionSystem`
- `TransitionSystem.wf`
- `successors`
- `ExploredState`
- `SafetyPred`
- `exploreStep`
- `ExploreStatus`
- `exploreRun`
- `SafetyClaim`
- `SafetyClaim.ok`

## Algorithm

exploreStep is O(frontier + explored + edges); exploreRun is O(fuel * step) and always terminates with an explicit status.

## Invariants

1. Exploration is deterministic (exploreRun_det).
2. The explored set grows by the dequeued head per step (exploreStep_explored_mono_rep; general monotonicity is the runtime checker).
3. A found counterexample carries a nonempty trace (counterexample_nonempty_rep).
4. Fuel-limited runs cannot claim safety (SafetyClaim_fuel_limited_rejected).
5. Exhausted runs with no counterexample are the only basis for a safety claim (SafetyClaim.ok).

## Integration Points

**Depends on:** see below.
**Depended on by:** see below.

Depends on: L0.Basic, L0.Diag. Depended on by: root module.

## Known Limitations

- The explorer is a complete breadth-first search within its fuel bound; symbolic execution and interpolation are future work.
- Safety claims are certificate-shaped records; their adequacy is judged by the verification engine layer.
