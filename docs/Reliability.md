# Reliability

## Abstract

The reliability model of L0-FOUNDATION-034: the fault taxonomy with duration and detection data, failure classes (crash, omission, byzantine), fault injection over a component-state model, watchdog and heartbeat detection, checkpoint records and recovery actions, recovery execution, redundancy configuration and failover, resilience accounting with exact MTTF/MTTR pairs, the degradation-mode lattice, and the resilience claim checker. The module formalizes design.md L0-FOUNDATION-034. Inputs are the declared data described below; outputs are the deterministic checkers, classifiers, and theorems listed, all total functions over Lean 4 core types. Reliability is treated as relative to a declared fault model and service contract, never as an absolute property.

## Formal Definitions

- `RelFaultOrigin`
- `RelFaultKind`
- `RelFailureClass`
- `RelFault`
- `relClassify`
- `RelComponentState`
- `RelComponentState.ok`
- `RelInjectResult`
- `relInjectFault`
- `RelWatchdog`
- `RelWatchdogState`
- `relBeat`
- `relHeartbeat`
- `relBeats`
- `CkptRecord`
- `relTakeCkpt`
- `RelRecoveryAction`
- `RelRecoveryResult`
- `relRollback`
- `relExecuteRecovery`
- `RelRedundancy`
- `RelRedundancy.ok`
- `relAlive`
- `relAliveCount`
- `RelFailoverResult`
- `relFailover`
- `RelAccounting`
- `relRecordFailure`
- `relRecordRepair`
- `RelMetricPair`
- `relMTTF`
- `relMTTR`
- `relAvailability`
- `RelDegradationMode`
- `relModeRank`
- `RelDegradationMode.le`
- `RelEvidence`
- `RelClaim`
- `RelVerdict`
- `relClaimSupported`
- `relCheckClaim`

Theorems: `relClassifyDeterministic`, `relRollbackRestores`, `ckptValidPreserved`, `relAccountingMonotone`, `relModeLeTrans`, `relCheckClaimSound`; examples cover watchdog detection within the window and failover under quorum.

## Algorithm

relInjectFault, relExecuteRecovery, relFailover, and relAliveCount are O(replicas); relBeat, relHeartbeat, relClassify, relTakeCkpt, relRollback, relRecordFailure, relRecordRepair, relMTTF, relMTTR, relAvailability, relClaimSupported, and relCheckClaim are O(1); relBeats is O(beats). relFailover filters the live replicas and elects the first, checking the quorum against the live count; relRollback restores the checkpoint snapshot in one step or faults explicitly; relCheckClaim compares exact integer thresholds, never dividing; a recorded recovery failure (recoveries attempted exceeding recoveries succeeded) is reported as `recoveryFailure`, never as a conditional proof.

## Invariants

1. Fault classification is deterministic in the declared fault data: the fault identity string plays no role (relClassifyDeterministic).
2. Rollback restores the checkpointed state exactly: a rollback to a checkpoint taken from a healthy component yields that component (relRollbackRestores).
3. Checkpoint validity is preserved: a valid checkpoint with a healthy snapshot yields a successful recovery into a healthy state; an invalid checkpoint is an explicit fault and changes nothing (ckptValidPreserved, relRollback).
4. Fault injection is total and explicit: a down component rejects injection; permanent faults stop the component; transient and intermittent faults corrupt it (relInjectFault).
5. Detection fires within the watchdog window of missed beats (relBeats example).
6. Failover elects a live leader exactly when the quorum of live replicas is met; an ill-formed configuration or empty live set faults explicitly (relFailover example).
7. Resilience accounting is monotone: recording failures or repairs never decreases any counter (relAccountingMonotone).
8. The degradation order is transitive, so degradation through intermediate modes cannot silently upgrade capability (relModeLeTrans).
9. The claim checker is sound: a provenResilient verdict implies the recorded evidence meets the claimed thresholds (relCheckClaimSound).

## Integration Points

Depends on: L0.Basic. Depended on by: root module.

## Known Limitations

- The model is deterministic and exact: integer counters and rational pairs, with no probabilistic or stochastic semantics (spec Section 14 is out of scope here); a zero denominator in a `RelMetricPair` denotes an undefined ratio, and no division is ever performed.
- MTTF (mean operating time per failure, spec 13.3; MTBF additionally averages repair time and is recovered as MTTF + MTTR under the same accounting), MTTR, and availability are recorded as exact pairs of measured counts; they are evidence, not proofs, and the steady-state availability formula is treated as an assumption, not a law.
- The watchdog window is measured in missed beats, not wall-clock time; no real-time or latency semantics are modeled; RTO/RPO (Section 13.6) and the disturbance-model-based resilience specification of Section 20 (affected capabilities, minimum service level, permitted degradation, recovery conditions, maximum recovery interval, required post-recovery state) are reduced to the two integer thresholds of `RelClaim`.
- The crash/omission/byzantine failure classes follow the taxonomy of L0-FOUNDATION-030 Section 6 (where those classes are defined); F-034's own fault-propagation graphs are future work.
- Fault propagation graphs, containment boundaries, crash-consistency and durability semantics, concurrency, and distributed behavior (Sections 6, 7, 12, 19) are not modeled here; FOUNDATION-029 and FOUNDATION-030 remain authoritative for those domains.
- The verdict set is a subset of the spec's Section 23 status table (it adds provenResilient, recoveryFailure, conditional, bounded, unknown); the spec's ReliabilityViolation, InvalidModel, ResourceExhausted, and Unsupported statuses and statistical evidence classes (StatisticallySupported) are not represented, and empirical evidence is never converted into a proof.
- Recovery is modeled for one local component at a time; no recovery-during-recovery, retry amplification, or resource-exhaustion interactions are modeled.
