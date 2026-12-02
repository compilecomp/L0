# Runtime

## Abstract

The execution runtime, ABI, and program lifecycle: lifecycle states with legal transitions, the deterministic round-robin scheduler of runnable units, the ABI contract for foreign boundaries with kind checking, foreign error conversion, and the runtime invariants. The module formalizes design.md L0-FOUNDATION-011. Inputs are the declared data described below; outputs are the deterministic checkers, classifications, and theorems listed, all total functions over Lean 4 core types.

## Formal Definitions

- `Lifecycle`
- `lifecycleStep`
- `RunUnit`
- `SchedOutcome`
- `scheduleStep`
- `AbiSignature`
- `AbiCheck`
- `abiCheck`
- `convertForeignError`
- `Runtime`

## Algorithm

lifecycleStep is O(1); scheduleStep is O(units); abiCheck is O(args); the error conversion is O(1).

## Invariants

1. Created cannot jump straight to running (lifecycle_created_running_illegal); termination is terminal (lifecycle_terminated_terminal).
2. Scheduling is deterministic (scheduleStep_det) and dispatches only declared units (dispatch_legal).
3. A matching call passes the ABI check and an arity mismatch is rejected (proven representative cases).
4. Unknown foreign codes convert to an explicit unknown fault, never silence (convertForeignError_unknown).

## Integration Points

**Depends on:** see below.
**Depended on by:** see below.

Depends on: L0.Basic, L0.Diag. Depended on by: root module.

## Known Limitations

- The scheduler is single-threaded round-robin; parallel execution and memory consistency are L0-FOUNDATION-012/013.
- ABI kinds are declared strings; a typed ABI grammar is future work.
