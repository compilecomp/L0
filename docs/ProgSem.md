# ProgSem

## Abstract

Program semantics, operational semantics, and formal execution models: the small-step operational semantics of an imperative core over explicit stores, deterministic big-step evaluation of arithmetic and boolean expressions, fuel-bounded execution to a terminal configuration, and the store contract. The module formalizes design.md L0-FOUNDATION-024. Inputs are the declared data described below; outputs are the deterministic checkers, classifications, and theorems listed, all total functions over Lean 4 core types.

## Formal Definitions

- `Store`
- `AExp`
- `evalA`
- `BExp`
- `evalB`
- `Cmd`
- `Conf`
- `Cmd.size`
- `smallStep`
- `runToSkip`
- `storeWellTyped`

## Algorithm

evalA and evalB are O(expression); smallStep is O(store) per step under an explicit fuel bound; runToSkip is O(fuel).

## Invariants

1. Evaluation of expressions is deterministic (evalA_det).
2. The small-step semantics is deterministic (smallStep_det).
3. An assignment executes to skip in bounded steps with the store updated (assign_one_step, assign_terminates).
4. Every effect is recorded in the state transition; no effect is silent.
5. skip is the only terminal configuration; fuel exhaustion is reported as non-termination within the bound.

## Integration Points

**Depends on:** see below.
**Depended on by:** see below.

Depends on: L0.Basic, L0.Diag. Depended on by: root module.

## Known Limitations

- The core covers assignment, sequencing, conditional, and while; procedure calls, exceptions, and effects are future specifications.
- The store maps variables to natural numbers only; the value-type lattice is future work.
