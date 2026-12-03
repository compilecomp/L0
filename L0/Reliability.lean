/- CEP:FILE: L0/Reliability.lean
CEP:WHAT: The L0 reliability model (L0-FOUNDATION-034): the fault taxonomy
  with origin, declared trigger, evaluable trigger predicate, duration kind
  and effects data, failure classes, fault injection over a component-state
  model, fault-model completeness, watchdog/heartbeat detection, checkpoint
  and recovery records, recovery execution, redundancy and failover,
  resilience accounting with exact MTBF/MTTR pairs, the degradation-mode
  lattice, and the resilience claim checker.
CEP:WHY: design.md L0-FOUNDATION-034 requires that reliability be relative
  to a declared fault model: faults with triggers and effects are explicit
  data (Section 5), activation is a checked transition (a listed fault is
  never an exercised one), independence needs justification (4.6), and
  verdicts require recorded support.
CEP:CLASS: CC
CEP:STATUS: complete
CEP:FAILURE: Total functions; injection, recovery, failover, and claim
  checking return explicit success/fault results; no panics.
CEP:ASSUMES: Lean 4 core only; the model is deterministic and exact
  (integer counters, ratios carried as pairs); probabilistic and
  statistical reliability models are out of scope for this module.
CEP:COST: relInjectFault, relExecuteRecovery, and relFailover are
  O(replicas); relBeats is O(beats); relCheckClaim and the fault-model
  completeness check are O(faults).
CEP:EVIDENCE: design.md L0-FOUNDATION-034 Sections 4 (taxonomy, 4.6
  duration/persistence with correlated independence), 5 (fault occurrence:
  trigger, effects; activation semantics), 6-11, 13, 16, 20, 22, 23, 26,
  8.3 (data integrity), 8.4 (durability),
  30; module theorems and examples.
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
until repair, latent exists but has not yet been detected or activated,
progressive worsens over time, and correlated occurs in conjunction with
other faults through a shared cause; duration is recorded data, not an
assumption. -/
inductive RelFaultKind where
  | transient (duration : Nat)
  | intermittent (recurrences : Nat)
  | permanent
  | latent
  | progressive
  | correlated
deriving DecidableEq, Repr

/-- The externally observable failure class caused by a fault (Section 6):
crash, omission, or byzantine. A fault is a cause; a failure is the
observable effect — the two are distinct (PO-034-002). -/
inductive RelFailureClass where
  | crash
  | omission
  | byzantine
deriving DecidableEq, Repr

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

/-- One modeled fault (Section 5): stable identity, origin, temporal kind,
whether it is detectable, the affected components, the declared
trigger-condition description, the trigger as an evaluable Boolean
predicate over component state (activation is a checked state transition —
a listed fault is not an exercised one), the declared effects, and — for
correlated faults — the declared independence justification (Section 4.6:
independence is never assumed without explicit justification). -/
structure RelFault where
  ident : String
  origin : RelFaultOrigin
  kind : RelFaultKind
  detectable : Bool
  affects : List String
  trigger : Option String
  triggerHolds : RelComponentState → Bool
  effects : List String
  independence : Option String

/-- Classification into a failure class (Section 6): permanent faults
crash; intermittent and latent faults cause omissions (latent faults
surface as missed behavior once activated); progressive faults deviate
arbitrarily as they worsen; correlated faults surface as omissions through
their shared cause; transient faults cause omissions when detectable and
otherwise deviate arbitrarily. -/
def relClassify (f : RelFault) : RelFailureClass :=
  match f.kind with
  | .permanent => .crash
  | .intermittent _ => .omission
  | .latent => .omission
  | .progressive => .byzantine
  | .correlated => .omission
  | .transient _ => if f.detectable then .omission else .byzantine

/-- Classification is deterministic in the declared fault data: the fault
identity string plays no role (Sections 5 and 6, PO-034-001). -/
theorem relClassifyDeterministic (f : RelFault) :
    relClassify { f with ident := "a" } = relClassify { f with ident := "b" } := by
  cases f.kind <;> simp [relClassify]

/-- An injection result: the injected successor state or a rejection reason. -/
inductive RelInjectResult where
  | injected : RelComponentState → RelInjectResult
  | rejected : String → RelInjectResult
deriving DecidableEq, Repr

/-- Fault injection (Sections 5 and 21.7), a total function: a down
component rejects the injection; a fault whose declared trigger condition
does not hold at the component state is not injected (`trigger-not-met`) —
injection is evidence of one modeled, triggered transition, never of
universal fault tolerance (Section 29); a permanent fault stops the
component; transient, intermittent, progressive, and correlated faults
corrupt state; a latent fault is planted but dormant — the component is
not yet corrupted. -/
def relInjectFault (st : RelComponentState) (f : RelFault) : RelInjectResult :=
  if !st.running then .rejected "component-down"
  else if !f.triggerHolds st then .rejected "trigger-not-met"
  else
    match f.kind with
    | .permanent =>
        .injected { st with running := false, corrupted := true, faults := st.faults + 1 }
    | .intermittent _ =>
        .injected { st with corrupted := true, faults := st.faults + 1 }
    | .transient _ =>
        .injected { st with corrupted := true, faults := st.faults + 1 }
    | .latent =>
        .injected { st with faults := st.faults + 1 }
    | .progressive =>
        .injected { st with corrupted := true, faults := st.faults + 1 }
    | .correlated =>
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
def relHeartbeat (_ws : RelWatchdogState) : RelWatchdogState :=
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

/-- The verdict of the claim checker (Section 23), aligned with the spec's
status table and kept distinct rather than collapsed into one value; the
proven statuses beyond provenResilient are produced only by dedicated
checks over declared evidence. -/
inductive RelVerdict where
  | provenResilient
  | provenReliable
  | provenFaultTolerant
  | provenFaultContained
  | provenRecoverable
  | provenDurable
  | provenAvailable
  | statisticallySupported
  | recoveryFailure
  | conditional
  | bounded
  | degraded
  | reliabilityViolation
  | faultModelIncomplete
  | unknown
  | unsupported
  | invalidModel
  | resourceExhausted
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
      · rw [ite_eq_left hr] at h
        exact RelVerdict.noConfusion h
      · rw [ite_eq_right hr, hs,
          ite_eq_right (of_decide_eq_false (by decide))] at h
        split at h <;> exact absurd h (by simp)

/-! ## Fault-model completeness and verdict lifting (Sections 4.6, 5, 23) -/

/-- Fault-model completeness (Section 4.6, 5): the model must not assume
independent failures unless independence is explicitly justified — a
correlated fault without an independence justification makes the fault
model incomplete. -/
def relFaultModelComplete (fs : List RelFault) : Bool :=
  fs.all (fun f =>
    match f.kind with
    | .correlated => f.independence.isSome
    | _ => true)

/-- Lift fault-model completeness into the verdict language (Section 23):
an incomplete fault model is reported as faultModelIncomplete, never
silently treated as complete; a complete model alone certifies nothing, so
it leaves the status unknown. -/
def relVerdictOfModel (fs : List RelFault) : RelVerdict :=
  if relFaultModelComplete fs then .unknown else .faultModelIncomplete

/-- A sample transient fault: hardware origin, declared trigger condition
and evaluable trigger over component state, and declared effects. -/
def relSampleTransient : RelFault :=
  { ident := "f-bitflip", origin := .hardware, kind := .transient 2,
    detectable := true, affects := ["mem0"],
    trigger := some "corruption when data nonempty",
    triggerHolds := fun st => !st.data.isEmpty,
    effects := ["memory-corruption"], independence := none }

/-- A sample correlated fault whose shared cause is a common power domain;
the independence justification is declared data. -/
def relSampleCorrelated : RelFault :=
  { ident := "f-power", origin := .environment, kind := .correlated,
    detectable := true, affects := ["nodeA", "nodeB"],
    trigger := some "power-domain disturbance",
    triggerHolds := fun _ => true,
    effects := ["simultaneous-restart"],
    independence := some "independence justified: nodes on separate power feeds" }

/-- A correlated fault without an independence justification: injection
still models the transition, but the fault model is incomplete (Section
4.6), and the completeness lift reports faultModelIncomplete rather than
silently passing; the justified correlated fault and the transient fault
leave the model complete. -/
def relSampleCorrelatedUnjustified : RelFault :=
  { relSampleCorrelated with ident := "f-power-bare", independence := none }

/-- The trigger consult (Sections 5, 21.7): the transient fault injects
only into a component whose state satisfies the declared trigger; the
same fault into an untriggered state is explicitly rejected, and a latent
fault is planted without corruption. -/
example :
    relInjectFault { running := true, corrupted := false, faults := 0, data := [] }
        relSampleTransient = .rejected "trigger-not-met"
      ∧ relInjectFault { running := true, corrupted := false, faults := 0, data := [1] }
          relSampleTransient
        = .injected { running := true, corrupted := true, faults := 1, data := [1] }
      ∧ relInjectFault { running := true, corrupted := false, faults := 0, data := [1] }
          { relSampleTransient with kind := .latent, ident := "f-dormant" }
        = .injected { running := true, corrupted := false, faults := 1, data := [1] } :=
  ⟨rfl, rfl, rfl⟩

/-- The honesty flag for correlated faults (Section 4.6, 23): a correlated
fault without an independence justification makes the fault model
incomplete; declaring the justification restores completeness without
upgrading any verdict. -/
example :
    relVerdictOfModel [relSampleCorrelatedUnjustified] = .faultModelIncomplete
      ∧ relVerdictOfModel [relSampleTransient, relSampleCorrelated] = .unknown :=
  ⟨rfl, rfl⟩

/-! ## Data integrity and durability (spec §8.3, §8.4) -/

/-- The data-integrity obligations that must hold despite faults and
recovery (spec §8.3): no unauthorized modification, no silent corruption,
no invalid state transitions, no inconsistent committed records, and no
loss of acknowledged durable data within the declared durability
contract. Memory, state, and distributed-consistency semantics remain
governed by FOUNDATION-010, FOUNDATION-026, and FOUNDATION-030. -/
inductive RelIntegrity where
  | unauthorizedModification
  | silentCorruption
  | invalidStateTransition
  | inconsistentCommittedRecords
  | acknowledgedDataLoss
deriving DecidableEq, Repr

/-- Recovered-run integrity evidence (spec §8.3): which integrity
violations the post-recovery validation observed. -/
structure RelIntegrityEvidence where
  unauthorizedModsObserved : Bool
  silentCorruptionObserved : Bool
  invalidTransitionsObserved : Bool
  inconsistentRecordsObserved : Bool
  acknowledgedDataLost : Bool
deriving DecidableEq, Repr

/-- The integrity verdict (spec §8.3): the explicit list of violated
obligations; an empty list is the integrity-established outcome, and
every obligation is reported rather than collapsed into one flag. -/
def relIntegrityViolations (e : RelIntegrityEvidence) : List RelIntegrity :=
  (if e.unauthorizedModsObserved then [.unauthorizedModification] else [])
    ++ (if e.silentCorruptionObserved then [.silentCorruption] else [])
    ++ (if e.invalidTransitionsObserved then [.invalidStateTransition] else [])
    ++ (if e.inconsistentRecordsObserved then [.inconsistentCommittedRecords]
      else [])
    ++ (if e.acknowledgedDataLost then [.acknowledgedDataLoss] else [])

/-- The durability contract (spec §8.4): what constitutes a committed
operation, the persistence boundary, the failure classes considered, and
the permitted recovery-point loss. A durability claim is supported only
when the contract names all three declared elements and the failure
classes; an unnamed element leaves the claim unsupported rather than
implicitly covered. -/
structure RelDurability where
  committedOperation : String
  persistenceBoundary : String
  failureClasses : List String
  permittedRecoveryPointLoss : Nat
deriving DecidableEq, Repr

/-- Whether a durability contract is complete enough to support a claim
(spec §8.4). -/
def relDurabilitySupported (d : RelDurability) : Bool :=
  !d.committedOperation.isEmpty
    && !d.persistenceBoundary.isEmpty
    && !d.failureClasses.isEmpty

/-- Representative cases (spec §8.3, §8.4): a clean recovery reports no
integrity violations, a corrupting recovery reports the corruption, and
a durability contract without failure classes supports no claim. -/
example :
    relIntegrityViolations
      { unauthorizedModsObserved := false, silentCorruptionObserved := false
        invalidTransitionsObserved := false, inconsistentRecordsObserved := false
        acknowledgedDataLost := false } = []
    ∧ relIntegrityViolations
      { unauthorizedModsObserved := false, silentCorruptionObserved := true
        invalidTransitionsObserved := false, inconsistentRecordsObserved := false
        acknowledgedDataLost := false } = [.silentCorruption]
    ∧ !relDurabilitySupported
      { committedOperation := "append", persistenceBoundary := "wal"
        failureClasses := [], permittedRecoveryPointLoss := 0 }
    ∧ relDurabilitySupported
      { committedOperation := "append", persistenceBoundary := "wal"
        failureClasses := ["crash"], permittedRecoveryPointLoss := 0 } :=
  ⟨rfl, rfl, rfl, rfl⟩

end L0
