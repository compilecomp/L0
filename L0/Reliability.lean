/- CEP:FILE: L0/Reliability.lean
CEP:WHAT: The L0 reliability model (L0-FOUNDATION-034): the fault taxonomy
  with duration and detection data, failure classes, fault injection over
  a component-state model, watchdog and heartbeat detection, checkpoint
  records and recovery actions, recovery execution, redundancy and
  failover, resilience accounting with exact MTBF/MTTR pairs, the
  degradation-mode lattice, and the resilience claim checker.
CEP:WHY: design.md L0-FOUNDATION-034 requires that reliability be relative
  to a declared fault model: faults, failures, detection, recovery, and
  evidence are explicit data, and no verdict is issued without recorded
  support.
CEP:CLASS: CC
CEP:STATUS: complete
CEP:FAILURE: Total functions; injection, recovery, failover, and claim
  checking return explicit success/fault results; no panics.
CEP:ASSUMES: Lean 4 core only; the model is deterministic and exact
  (integer counters, ratios carried as pairs); probabilistic and
  statistical reliability models are out of scope for this module.
CEP:COST: relInjectFault, relExecuteRecovery, and relFailover are
  O(replicas); relBeats is O(beats); relCheckClaim is O(1).
CEP:EVIDENCE: design.md L0-FOUNDATION-034 Sections 4, 5, 6, 7, 8, 9, 10,
  11, 13, 16, 20, 22, 23, 26, 30; module theorems and examples.
-/

import L0.Basic

namespace L0

/-! ## Fault taxonomy and failure classes (Sections 4, 5, 6) -/

/-- The origin of a modeled fault (Section 4): hardware, software,
environment, operational, or adversarial; security semantics remain with
FOUNDATION-032 (Section 4.5). -/
inductive RelFaultOrigin where
  | hardware
  | software
  | environment
  | operational
  | adversarial
deriving DecidableEq, Repr

/-- The temporal character of a fault (Section 4.6): transient carries a
duration, intermittent carries a recurrence count, permanent persists
until repair; duration is recorded data, not an assumption. -/
inductive RelFaultKind where
  | transient (duration : Nat)
  | intermittent (recurrences : Nat)
  | permanent
deriving DecidableEq, Repr

/-- The externally observable failure class caused by a fault (Section 6):
crash, omission, or byzantine. A fault is a cause; a failure is the
observable effect — the two are distinct (PO-034-002). -/
inductive RelFailureClass where
  | crash
  | omission
  | byzantine
deriving DecidableEq, Repr

/-- One modeled fault (Section 5): stable identity, origin, temporal kind,
whether it is detectable, and the affected components. -/
structure RelFault where
  ident : String
  origin : RelFaultOrigin
  kind : RelFaultKind
  detectable : Bool
  affects : List String
deriving DecidableEq, Repr

/-- Classification into a failure class (Section 6): permanent faults
crash; intermittent faults cause omissions; transient faults cause
omissions when detectable and otherwise deviate arbitrarily. -/
def relClassify (f : RelFault) : RelFailureClass :=
  match f.kind with
  | .permanent => .crash
  | .intermittent _ => .omission
  | .transient _ => if f.detectable then .omission else .byzantine

/-- Classification is deterministic in the declared fault data: the fault
identity string plays no role (Sections 5 and 6, PO-034-001). -/
theorem relClassifyDeterministic (f : RelFault) :
    relClassify { f with ident := "a" } = relClassify { f with ident := "b" } := by
  cases f.kind <;> simp [relClassify]

/-! ## Component model and fault injection (Sections 5, 21.7) -/

/-- The modeled state of one local component: running flag, corruption
flag, the number of injected faults, and the payload state. -/
structure RelComponentState where
  running : Bool
  corrupted : Bool
  faults : Nat
  data : List Nat
deriving DecidableEq, Repr

/-- A component state is healthy when it is running and uncorrupted. -/
def RelComponentState.ok (st : RelComponentState) : Bool :=
  st.running && !st.corrupted

/-- An injection result: the injected successor state or a rejection reason. -/
inductive RelInjectResult where
  | injected : RelComponentState → RelInjectResult
  | rejected : String → RelInjectResult
deriving DecidableEq, Repr

/-- Fault injection (Sections 5 and 21.7), a total function: a down
component rejects the injection; a permanent fault stops the component;
transient and intermittent faults corrupt state. Injection is evidence of
one modeled transition, never of universal fault tolerance (Section 29). -/
def relInjectFault (st : RelComponentState) (f : RelFault) : RelInjectResult :=
  if !st.running then .rejected "component-down"
  else
    match f.kind with
    | .permanent =>
        .injected { st with running := false, corrupted := true, faults := st.faults + 1 }
    | .intermittent _ =>
        .injected { st with corrupted := true, faults := st.faults + 1 }
    | .transient _ =>
        .injected { st with corrupted := true, faults := st.faults + 1 }

/-! ## Detection: watchdogs and heartbeats (Section 7) -/

/-- A watchdog schedule (Section 7): detection after `maxMissed` missed beats. -/
structure RelWatchdog where
  maxMissed : Nat
deriving DecidableEq, Repr

/-- Watchdog observation state: the missed-beat counter and detection flag. -/
structure RelWatchdogState where
  missed : Nat
  detected : Bool
deriving DecidableEq, Repr

/-- One missed beat: the counter increments; detection fires at `maxMissed`. -/
def relBeat (wd : RelWatchdog) (ws : RelWatchdogState) : RelWatchdogState :=
  if ws.missed + 1 >= wd.maxMissed then
    { missed := ws.missed + 1, detected := true }
  else
    { missed := ws.missed + 1, detected := false }

/-- One observed heartbeat: the counter resets and detection clears. -/
def relHeartbeat (ws : RelWatchdogState) : RelWatchdogState :=
  { missed := 0, detected := false }

/-- A schedule of `n` consecutive missed beats from an observation state. -/
def relBeats (wd : RelWatchdog) (ws : RelWatchdogState) : Nat → RelWatchdogState
  | 0 => ws
  | n + 1 => relBeats wd (relBeat wd ws) n

/-- Detection occurs within the watchdog window (Section 7): a watchdog
with `maxMissed := 3` detects after three consecutive missed beats. -/
example : (relBeats { maxMissed := 3 } { missed := 0, detected := false } 3).detected = true := rfl

/-! ## Checkpoints and recovery (Section 11) -/

/-- A checkpoint record (Section 11.1): identity, state snapshot, and
validity; a checkpoint of an unhealthy component can never be used. -/
structure CkptRecord where
  ident : Nat
  snapshot : RelComponentState
  valid : Bool
deriving DecidableEq, Repr

/-- Take a checkpoint: valid exactly when the component was healthy. -/
def relTakeCkpt (st : RelComponentState) (id : Nat) : CkptRecord :=
  { ident := id, snapshot := st, valid := st.ok }

/-- A recovery action as data: rollback to a checkpoint, restart, or compensate. -/
inductive RelRecoveryAction where
  | rollback (ck : CkptRecord)
  | restart
  | compensate (undoLog : List Nat)
deriving DecidableEq, Repr

/-- A recovery result: success, or an explicit fault with a reason. -/
inductive RelRecoveryResult where
  | success
  | fault : String → RelRecoveryResult
deriving DecidableEq, Repr

/-- Rollback: a valid checkpoint restores its snapshot exactly; an invalid
checkpoint is an explicit fault and leaves the state unchanged. -/
def relRollback (st : RelComponentState) (ck : CkptRecord) :
    RelRecoveryResult × RelComponentState :=
  if ck.valid then (.success, ck.snapshot) else (.fault "invalid-checkpoint", st)

/-- Recovery execution (Section 11), a total function: rollback delegates
to the checkpoint, restart installs a fresh state, and compensation
restores the undo log — or faults explicitly on a down component. -/
def relExecuteRecovery (st : RelComponentState) (act : RelRecoveryAction) :
    RelRecoveryResult × RelComponentState :=
  match act with
  | .rollback ck => relRollback st ck
  | .restart => (.success, { running := true, corrupted := false, faults := 0, data := [] })
  | .compensate undoLog =>
      if st.running then (.success, { st with data := undoLog, corrupted := false })
      else (.fault "compensation-target-down", st)

/-- Rollback restores the checkpointed state exactly: a rollback to a
checkpoint taken from a healthy component yields that component
(PO-034-008). -/
theorem relRollbackRestores (st : RelComponentState) (id : Nat)
    (h : st.running = true ∧ st.corrupted = false) :
    (relExecuteRecovery st (.rollback (relTakeCkpt st id))).2 = st := by
  have hok : st.ok = true := by simp [RelComponentState.ok, h.1, h.2]
  simp [relExecuteRecovery, relRollback, relTakeCkpt, hok]

/-- Checkpoint validity is preserved: a valid checkpoint with a healthy
snapshot yields a successful recovery into a healthy state (PO-034-008). -/
theorem ckptValidPreserved (st : RelComponentState) (ck : CkptRecord)
    (hvalid : ck.valid = true) (hsnap : ck.snapshot.ok = true) :
    (relExecuteRecovery st (.rollback ck)).1 = .success
      ∧ (relExecuteRecovery st (.rollback ck)).2.ok = true := by
  simp [relExecuteRecovery, relRollback, hvalid, hsnap]

/-! ## Redundancy and failover (Sections 9, 10) -/

/-- A redundancy configuration: replication factor and required quorum. -/
structure RelRedundancy where
  replicationFactor : Nat
  quorum : Nat
deriving DecidableEq, Repr

/-- Well formed when the quorum is between one and the replication factor. -/
def RelRedundancy.ok (r : RelRedundancy) : Bool :=
  decide (r.quorum >= 1) && decide (r.quorum <= r.replicationFactor)

/-- A replica is alive when it is running and uncorrupted. -/
def relAlive (st : RelComponentState) : Bool := st.running && !st.corrupted

/-- The number of live replicas among the given replica set. -/
def relAliveCount (reps : List RelComponentState) : Nat :=
  reps.countP (fun r => relAlive r)

/-- A failover result: an elected leader or an explicit fault reason. -/
inductive RelFailoverResult where
  | elected : RelComponentState → RelFailoverResult
  | fault : String → RelFailoverResult
deriving DecidableEq, Repr

/-- Failover (Sections 9, 10), a total function: an ill-formed
configuration or an empty live set faults; otherwise the first live
replica is elected, and service continues exactly when the quorum is met. -/
def relFailover (red : RelRedundancy) (reps : List RelComponentState) : RelFailoverResult :=
  if !(red.ok) then .fault "invalid-redundancy-config"
  else
    match reps.filter (fun r => relAlive r) with
    | [] => .fault "no-live-replica"
    | leader :: _ =>
        if relAliveCount reps >= red.quorum then .elected leader else .fault "quorum-lost"

/-- Failover with quorum (Section 10): with three replicas, one failed,
and a quorum of two, failover elects the first live replica — the failure
of one component is not a prohibited system-level failure. -/
example : relFailover { replicationFactor := 3, quorum := 2 }
    [{ running := true, corrupted := false, faults := 0, data := [1] },
     { running := false, corrupted := true, faults := 1, data := [2] },
     { running := true, corrupted := false, faults := 0, data := [3] }]
      = .elected { running := true, corrupted := false, faults := 0, data := [1] } := rfl

/-! ## Resilience accounting and exact metrics (Section 13) -/

/-- Exact resilience accounting: elapsed steps, observed failures,
downtime steps, and repair steps; measured evidence is never a proof
(Section 29). -/
structure RelAccounting where
  totalSteps : Nat
  failuresObserved : Nat
  downtimeSteps : Nat
  repairSteps : Nat
deriving DecidableEq, Repr

/-- Record one observed failure and its downtime extent. -/
def relRecordFailure (a : RelAccounting) (downtime : Nat) : RelAccounting :=
  { a with failuresObserved := a.failuresObserved + 1,
           downtimeSteps := a.downtimeSteps + downtime }

/-- Record one repair (recovery completion) step. -/
def relRecordRepair (a : RelAccounting) : RelAccounting :=
  { a with repairSteps := a.repairSteps + 1 }

/-- An exact rational as a pair; zero denominator denotes an undefined ratio. -/
structure RelMetricPair where
  numerator : Nat
  denominator : Nat
deriving DecidableEq, Repr

/-- MTTF as an exact pair: up-time steps over observed failures; the mean
operating time per failure (Section 13.3). MTBF, which additionally
averages repair time, is recovered as MTTF + MTTR under the same
accounting. -/
def relMTTF (a : RelAccounting) : RelMetricPair :=
  { numerator := a.totalSteps - a.downtimeSteps, denominator := a.failuresObserved }

/-- MTTR as an exact pair: downtime steps over repair steps (Section 13.4). -/
def relMTTR (a : RelAccounting) : RelMetricPair :=
  { numerator := a.downtimeSteps, denominator := a.repairSteps }

/-- Availability as an exact up-time fraction (Section 13.5); the
steady-state formula MTTF / (MTTF + MTTR) is an assumption, not a law, so
it is carried as an exact pair instead. -/
def relAvailability (a : RelAccounting) : RelMetricPair :=
  { numerator := a.totalSteps - a.downtimeSteps, denominator := a.totalSteps }

/-- Accounting is monotone: recording events never decreases a counter. -/
theorem relAccountingMonotone (a : RelAccounting) (d : Nat) :
    (relRecordFailure a d).failuresObserved = a.failuresObserved + 1
      ∧ (relRecordFailure a d).downtimeSteps = a.downtimeSteps + d
      ∧ (relRecordRepair a).repairSteps = a.repairSteps + 1 := by
  simp [relRecordFailure, relRecordRepair]

/-! ## Degradation-mode lattice (Section 16) -/

/-- The service levels of a degradation contract (Section 16): full,
reduced, read-only, emergency, isolated, recovery, unavailable. -/
inductive RelDegradationMode where
  | full
  | reduced
  | readOnly
  | emergency
  | isolated
  | recoveryMode
  | unavailable
deriving DecidableEq, Repr

/-- The capability rank of a mode; a higher rank means more capability. -/
def relModeRank : RelDegradationMode → Nat
  | .full => 6
  | .reduced => 5
  | .readOnly => 4
  | .emergency => 3
  | .isolated => 2
  | .recoveryMode => 1
  | .unavailable => 0

/-- The lattice order: `m1.le m2` holds when `m1` offers no more
capability than `m2`; it orders service levels, not properties. -/
def RelDegradationMode.le (m1 m2 : RelDegradationMode) : Bool :=
  decide (relModeRank m1 <= relModeRank m2)

/-- The degradation order is transitive: degradation through intermediate
modes cannot silently upgrade capability (PO-034-013). -/
theorem relModeLeTrans (a b c : RelDegradationMode)
    (h1 : a.le b = true) (h2 : b.le c = true) : a.le c = true := by
  simp only [RelDegradationMode.le, decide_eq_true_eq] at h1 h2 ⊢
  omega

/-! ## Resilience claims, evidence, and verdicts (Sections 20, 22, 23, 30) -/

/-- Recorded resilience evidence (Section 20): disturbances survived,
recoveries attempted and succeeded, and boundedness of the scope. -/
structure RelEvidence where
  disturbancesSurvived : Nat
  recoveriesAttempted : Nat
  recoveriesSucceeded : Nat
  boundedScope : Bool
deriving DecidableEq, Repr

/-- A resilience claim (Section 20): required survivals and recoveries. -/
structure RelClaim where
  requiredSurvivals : Nat
  requiredRecoveries : Nat
deriving DecidableEq, Repr

/-- The verdict of the claim checker (Section 23), a subset of the spec's
status table, kept distinct rather than collapsed into one value. -/
inductive RelVerdict where
  | provenResilient
  | recoveryFailure
  | conditional
  | bounded
  | unknown
deriving DecidableEq, Repr

/-- Whether evidence fully supports the claim: thresholds met, all recoveries succeeded. -/
def relClaimSupported (ev : RelEvidence) (cl : RelClaim) : Bool :=
  decide (cl.requiredSurvivals <= ev.disturbancesSurvived)
    && decide (cl.requiredRecoveries <= ev.recoveriesSucceeded)
    && decide (0 < ev.recoveriesAttempted)
    && decide (ev.recoveriesSucceeded = ev.recoveriesAttempted)

/-- The resilience claim checker (Sections 20, 22, 23, 30): a claim is
proven resilient only when the recorded evidence fully supports it;
bounded evidence yields at most a bounded verdict; incomplete evidence
yields conditional; no evidence yields unknown — a system is not proven
reliable merely because it has not failed. -/
def relCheckClaim (ev : RelEvidence) (cl : RelClaim) : RelVerdict :=
  if ev.recoveriesAttempted > ev.recoveriesSucceeded then .recoveryFailure
  else if relClaimSupported ev cl = true then
    if ev.boundedScope = true then .bounded else .provenResilient
  else
    if ev.disturbancesSurvived = 0 && ev.recoveriesAttempted = 0 then .unknown
    else .conditional

/-- The checker is sound (Sections 22, 30, PO-034-022): a provenResilient
verdict implies the recorded evidence meets the claimed thresholds. -/
theorem relCheckClaimSound (ev : RelEvidence) (cl : RelClaim)
    (h : relCheckClaim ev cl = .provenResilient) :
    cl.requiredSurvivals <= ev.disturbancesSurvived
      ∧ cl.requiredRecoveries <= ev.recoveriesSucceeded := by
  cases hs : relClaimSupported ev cl with
  | true =>
      unfold relClaimSupported at hs
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
      exact ⟨hs.1.1.1, hs.1.1.2⟩
  | false =>
      unfold relCheckClaim at h
      by_cases hr : ev.recoveriesAttempted > ev.recoveriesSucceeded
      · rw [if_pos hr] at h
        exact RelVerdict.noConfusion h
      · rw [if_neg hr, hs, if_neg (of_decide_eq_false (by decide))] at h
        split at h <;> exact absurd h (by simp)

end L0
