# Protocol

## Abstract

The protocol state-machine and temporal-contract layer (design.md L0-FOUNDATION-031): protocol machines with guarded transitions, well-formedness and determinism conditions, fuel-bounded execution with traces, reachability and invariant soundness, the temporal contract language (safety, liveness, bounded, response) evaluated over finite traces, conformance verdicts with counterexamples, refinement by trace inclusion, and a reference session-protocol instantiation with proofs. Inputs are explicit machines, traces, and contracts; outputs are deterministic step functions, checkers, verdicts, and counterexample records.

## Formal Definitions

- `PsmTransition`, `PsmMachine`, `psmTagsDistinct`, `PsmMachine.wf`, `PsmMachine.det`, `psmStepList`, `psmStep`, `PsmStepRel`, `psmStep_deterministic`, `psmIsEnabled`, `psmIsStuck`, `psmReplay`, `psmRun`, `psmTraceAccept`, `psmMachineAccepts`, `psmFindViolation`, `PsmCounterexample`, `PsmCounterexample.validate`
- `PsmReachable`, `psm_invariant_sound`, `PsmVerdict`, `psmCheckInvariant`
- `PtcTrace`, `PtcVerdict`, `PtcKind`, `PtcContract`, `ptcResponseOk`, `ptcEvalKind`, `ptcEval`, `ptcEval_det`, `ptc_safety_bad_prefix`
- Reference model: `PsmCtrl`, `psmMaxAttempts`, `PsmSessionState`, `psmSessionInitial`, `psmSessionInv`, event tags, `psmCtrlGuard`, `psmSessionRetryGuard`, `psmSessionTransitions`, `psmSessionMachine`, `psmSession_inv_preserved`, `psmSession_inv_reachable`, `psmIsFailed`, `ptcSessionClosed`, `psmAllTracesUpTo`, `psmAcceptedTracesUpTo`, `psmFirstNotAccepted`
- Conformance: `PsmConformanceVerdict`, `psmRefines`, `psmRefines_deterministic`, `psmTraceIncl_trans`, `psmSessionNoRetry`, `psmSessionAbstractMachine`

## Algorithm

The step function is deterministic under the `det` condition (`psmStep_deterministic`); `psmRun` is O(events * transitions); `psmReplay` validates a trace against the machine; reachability-based invariant checking is sound (`psm_invariant_sound`); temporal contracts evaluate over finite traces with O(trace) scans (`ptcEval_det`); refinement checks trace inclusion over fuel-bounded enumeration (`psmAllTracesUpTo`, `psmRefines`, transitivity `psmTraceIncl_trans`). The reference session protocol instantiates the machine, invariant, and contract layers with proofs by computation (`decide` under an explicit recursion-depth option).

## Invariants

1. Under the `det` well-formedness condition the transition relation has at most one target per state and event (`psmStep_deterministic`).
2. Invariants hold on every reachable state when they hold on initial states and are preserved by every transition (`psm_invariant_sound`; instantiated: `psmSession_inv_reachable`).
3. Every session transition preserves the retry-bound invariant (`psmSession_inv_preserved`).
4. Temporal evaluation is deterministic (`ptcEval_det`), and a safety violation decomposes into a finite bad prefix (`ptc_safety_bad_prefix`).
5. Refinement is deterministic (`psmRefines_deterministic`) and trace inclusion is transitive (`psmTraceIncl_trans`).
6. A confirmed conformance violation reports the offending trace (representative example).

## Integration Points

Depends on: L0.Basic. Depended on by: root module.

## Known Limitations

- Refinement and trace enumeration are fuel-bounded; a bounded `refinesBounded` verdict is never an unbounded conformance claim.
- Liveness and response contracts are evaluated on finite traces; they are violated only on completed traces and otherwise report `unknown`.
- The reference session protocol is one instantiation; the general layer is parameterized over state types.
- Messages are bare event tags; PO-031-005 message validity and the spec 6 message model are outside the modeled fragment (as recorded in the module's CEP:EVIDENCE field).
- Fairness kinds attached to transitions and actors (spec 9) are not modeled; `PtcContract.assumptions` is unchecked data.
- The verdict layers implement the core outcomes of the spec 22 status table (bounded proofs, confirmed violations with traces, unknown, invalid model); the remaining statuses (conditional proof, resource exhausted, unsupported, dependency invalid, and the per-property proven statuses) are future work.
