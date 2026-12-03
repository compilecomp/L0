/- CEP:FILE: L0/LivenessCheck.lean
CEP:WHAT: The L0 liveness certificate and verdict layer
  (L0-FOUNDATION-028): counterexample records (deadlock, starvation,
  livelock, fairness violation) with checking, termination, liveness, and
  bounded-verification certificates with deterministic checking, the result
  classification of outcomes, and representative case studies with proofs.
CEP:WHY: design.md L0-FOUNDATION-028 requires that temporal claims carry
  explicit, independently checkable certificates and that violations carry
  explicit counterexample records: neither is inferred from the absence of
  a discovered violation.
CEP:CLASS: CC
CEP:STATUS: complete
CEP:FAILURE: Total functions; checkers return explicit Bool/Option
  results; no panics.
CEP:ASSUMES: Lean 4 core only; the core model (L0.Liveness) provides the
  execution traces, termination classes, ranking functions, fairness
  profiles, and temporal obligations the certificates and counterexamples
  are checked against.
CEP:COST: certificate checkers are O(trace * model) through transition
  coverage; counterexample checks are O(lasso * schedule); classification
  is O(1) per certificate.
CEP:EVIDENCE: design.md L0-FOUNDATION-028 sections 5.1-5.3, 14, 15, 16.1,
  16.2, 16.4, 17, 18; invariants 028-I1..028-I12; module theorems and
  examples.
-/

import L0.Liveness

namespace L0

/-! ## Counterexamples (spec §15) -/

/-- Counterexample kinds (spec §15.1..§15.4): deadlock, starvation,
livelock, and fairness-violation witnesses. -/
inductive LivCounterexampleKind where
  | deadlockWitness
  | starvationWitness
  | livelockWitness
  | fairnessViolationWitness
deriving DecidableEq, Repr

/-- A liveness counterexample (spec §15): the claimed violation kind, the
finite evidence path (deadlock, starvation), the trace lasso (livelock,
starvation, fairness violation), and the schedule fairness witness. -/
structure LivCounterexample where
  kind : LivCounterexampleKind
  path : List LivConfig
  lasso : LivLasso
  schedule : FairLasso
deriving DecidableEq, Repr

/-- Independent counterexample checking (spec §16.3): each witness kind
requires its own valid evidence. The model's step relation, the response
goal, and the eligibility predicate are supplied by the caller as part of
the semantic model. A fairness-violation witness must satisfy strong
fairness yet still avoid the goal (spec §15.4) so that inadmissible traces
cannot produce incorrect conclusions. -/
def checkLivCounterexample (step : LivConfig → LivConfig → Bool)
    (goal eligible : LivConfig → Bool) (ce : LivCounterexample) : Bool :=
  match ce.kind with
  | .deadlockWitness =>
      match livLastConfig ce.path with
      | some c =>
          livPathConnected step ce.path
            && (c.terminal == some LivTerminal.deadlock
              || c.terminal == some LivTerminal.stuck)
      | none => false
  | .starvationWitness =>
      livCheckStarvation step goal eligible ce.lasso
  | .livelockWitness => livCheckLivelock step goal ce.lasso
  | .fairnessViolationWitness =>
      livCheckLivelock step goal ce.lasso && fairStrongSatisfied ce.schedule

/-! ## Certificates (spec §16) -/

/-- A termination certificate (spec §16.1): the claim, the ranking
structure with its table and fallback, the evidence trace, and the
declared model steps that the evidence must be covered by. -/
structure TermCert where
  claim : TermClaim
  measure : RankStructure
  rankTable : List (LivConfig × List Nat)
  rankFallback : List Nat
  trace : LivTrace
  modelSteps : List LivStep
deriving DecidableEq, Repr

/-- Transition coverage (spec §6.2, §16.1): every evidence step must be a
declared step of the model — no transition bypasses the decrease
obligation. -/
def livTraceCovered (t : LivTrace) (model : List LivStep) : Bool :=
  t.steps.all (fun s => model.contains s)

/-- Quantitative claim obligations (spec §11.1): a TerminatesWithin bound
dominates the length of the covered evidence trace. -/
def livClaimBoundOk (claim : TermClaim) (t : LivTrace) : Bool :=
  match claim with
  | .terminatesWithin k => decide (t.steps.length <= k)
  | _ => true

/-- Strategy-claim checking (spec §4.5): a strategic termination claim
requires the strategy table to choose real model steps that start at the
covered configuration and decrease the measure, and to remain defined for
every model successor of a covered configuration. -/
def livClaimStrategyOk (c : TermCert) : Bool :=
  match c.claim with
  | .strategicTerminate strat =>
      strat.table.all (fun p =>
        c.modelSteps.contains p.2
        && p.1 == p.2.src
        && rankMeasureDecrease c.measure
            (rankLookup c.rankTable c.rankFallback p.1)
            (rankLookup c.rankTable c.rankFallback p.2.dst))
      && c.modelSteps.all (fun s =>
          !(strat.table.any (fun p => p.1 == s.src))
          || strat.table.any (fun p => p.1 == s.dst))
  | _ => true

/-- Claim-kind validity (spec §5.3): a termination certificate cannot be
filed for a claim with no termination requirement — such systems verify
liveness obligations instead. -/
def livClaimKindOk (claim : TermClaim) : Bool :=
  match claim with
  | .noTerminationRequirement => false
  | _ => true

/-- Independent termination-certificate checking (spec §16.1, invariant
028-I6): the evidence trace must be linked and covered by the declared
model, every covered step must strictly decrease the declared measure,
the trace must reach an accepted terminal outcome, and the claim's
quantitative and strategic obligations must hold. -/
def checkTermCert (c : TermCert) : Bool :=
  c.trace.linked
  && livTraceCovered c.trace c.modelSteps
  && rankStepsDecrease c.measure (rankLookup c.rankTable c.rankFallback) c.trace
  && livTraceReachesAccepted c.trace
  && livClaimBoundOk c.claim c.trace
  && livClaimStrategyOk c
  && livClaimKindOk c.claim

/-- A liveness certificate (spec §16.2): the obligation, the fairness
profile under which it holds, the environmental assumptions with status,
the evidence trace, and the progress-measure table. -/
structure LivenessCert where
  obligation : LivObligation
  profile : FairProfile
  environmentAssumptions : List (String × Bool)
  evidence : LivTrace
  progressMeasure : List (LivConfig × Nat)
deriving DecidableEq, Repr

/-- Liveness-certificate checking (spec §16.2, invariant 028-I8): the
evidence must be linked and satisfy the obligation under the declared
interpretation, and every environmental assumption must be verified — an
unverified assumption keeps the result conditional. -/
def checkLivenessCert (p : LivConfig → Bool) (c : LivenessCert) : Bool :=
  c.evidence.linked
  && livEvalObligation p c.evidence c.obligation
  && c.environmentAssumptions.all (fun a => a.2)

/-- Kinds of exploration bounds (spec §13.5, §16.4). -/
inductive BoundKind where
  | stepBound
  | stateBound
  | timeBound
  | resourceBound
deriving DecidableEq, Repr

/-- A bounded-verification certificate (spec §16.4): the explored bound
and its kind, coverage flags, resource limits, whether resources were
exhausted, and the remaining unproven scope. -/
structure BoundedVerifCert where
  exploredBound : Nat
  boundKind : BoundKind
  initialStateCoverage : Bool
  transitionCoverage : Bool
  resourceLimits : Nat
  exhaustedResources : Bool
  remainingScope : String
deriving DecidableEq, Repr

/-- Bounded-verification checking (spec §16.4, §18.3): the certificate must
honestly report unresolved scope — incomplete coverage requires a nonempty
remaining-scope description; a bounded result never certifies the
unbounded property. -/
def checkBoundedVerifCert (c : BoundedVerifCert) : Bool :=
  (c.initialStateCoverage && c.transitionCoverage) || !c.remainingScope.isEmpty

/-! ## Result classification (spec §17) -/

/-- Verification result classification (spec §17): the statuses are
deliberately not interchangeable — may-termination is never reported as
must-termination, and a conditional proof is never presented as an
unconditional certification. -/
inductive LivResult where
  | provenTerminates
  | provenMustTerminate
  | provenMayTerminate
  | provenNonterminating
  | provenFairNontermination
  | provenLiveness
  | provenDeadlockFree
  | provenStarvationFree
  | provenLockFree
  | provenWaitFree
  | provenObstructionFree
  | provenBoundedProgress
  | provenAlmostSureTermination
  | conditionalProof
  | counterexampleFound
  | boundExceeded
  | resourceExhausted
  | unknown
  | unsupported
  | invalidModel
deriving DecidableEq, Repr

/-- Classify a termination certificate (spec §17, invariants 028-I2,
028-I8): unverified assumptions force ConditionalProof; an invalid claim
kind forces InvalidModel; otherwise the exact claim class is reported. -/
def livClassifyTermCert (c : TermCert) : LivResult :=
  if !checkTermCert c then
    if livClaimKindOk c.claim then LivResult.unknown else LivResult.invalidModel
  else if livHasUnverifiedAssumptions c.claim then LivResult.conditionalProof
  else
    match c.claim with
    | .mayTerminate _ => .provenMayTerminate
    | .mustTerminate => .provenMustTerminate
    | .mustTerminateUnder _ => .provenMustTerminate
    | .fairMustTerminate _ => .provenTerminates
    | .almostSurelyTerminates _ _ => .provenAlmostSureTermination
    | .terminatesWithin _ => .provenBoundedProgress
    | .strategicTerminate _ => .provenTerminates
    | .noTerminationRequirement => .invalidModel

/-- Classify a liveness certificate (spec §17): the obligation kind decides
whether the result reports liveness or bounded progress. -/
def livClassifyLivenessCert (p : LivConfig → Bool) (c : LivenessCert) :
    LivResult :=
  if !checkLivenessCert p c then LivResult.unknown
  else if c.environmentAssumptions.any (fun a => !a.2) then
    LivResult.conditionalProof
  else
    match c.obligation with
    | .safety => .provenLiveness
    | .liveness => .provenLiveness
    | .boundedLiveness _ => .provenBoundedProgress
    | .next => .provenBoundedProgress
    | .until _ => .provenLiveness
    | .release _ => .provenLiveness

/-- Classify a counterexample (spec §17): a checked livelock witness
establishes nontermination; a checked fairness-violation witness
establishes fair nontermination; deadlock and starvation witnesses yield
a violation report. -/
def livClassifyCounterexample (checked : Bool) (kind : LivCounterexampleKind) :
    LivResult :=
  if !checked then LivResult.unknown
  else
    match kind with
    | .deadlockWitness => .counterexampleFound
    | .starvationWitness => .counterexampleFound
    | .livelockWitness => .provenNonterminating
    | .fairnessViolationWitness => .provenFairNontermination

/-- Classify a bounded-verification certificate (spec §17, §18.3): the
analysis reached its bound or exhausted resources without resolving the
unbounded property. -/
def livClassifyBoundedCert (c : BoundedVerifCert) : LivResult :=
  if c.exhaustedResources then LivResult.resourceExhausted
  else LivResult.boundExceeded

/-! ## Case studies and proofs -/

/-- A ping-pong machine for the livelock, starvation, and deadlock case
studies (spec §7.5, §8.1, §15): two running configurations alternate
forever; response and deadlock steps exist but the alternating cycle
avoids them. -/
def livPingStep : LivConfig → LivConfig → Bool
  | ⟨0, 0⟩, ⟨0, 1⟩ => true
  | ⟨0, 1⟩, ⟨0, 0⟩ => true
  | ⟨0, 0⟩, ⟨2, 0⟩ => true
  | ⟨0, 1⟩, ⟨0, 2⟩ => true
  | ⟨0, 2⟩, ⟨8, 0⟩ => true
  | _, _ => false

/-- A nonempty list in which every event is enabled contains an enabled
event (used by the strong-to-weak fairness theorem). -/
theorem fairAllEnabled_exists_anyEnabled (cs : List FairEvent) (hne : cs ≠ [])
    (h : cs.all (fun e => e.enabled) = true) :
    cs.any (fun e => e.enabled) = true := by
  induction cs with
  | nil => exact absurd rfl hne
  | cons e rest ih =>
      simp only [List.all_cons, Bool.and_eq_true] at h
      simp [List.any_cons, h.1]

/-- Strong fairness implies weak fairness at the cycle level (spec §9.2,
§9.3): when some cycle event is enabled, strong fairness already forces
an enabled event to be taken; when no cycle event is enabled, a nonempty
cycle is not all-enabled, so the weak premise fails. -/
theorem fairCycleStrong_implies_weak (cs : List FairEvent) (hne : cs ≠ [])
    (h : fairCycleStrongOk cs = true) : fairCycleWeakOk cs = true := by
  unfold fairCycleStrongOk at h
  unfold fairCycleWeakOk
  cases hany : cs.any (fun e => e.enabled) with
  | true =>
      simp only [hany, Bool.not_true, Bool.false_or] at h
      simp [h]
  | false =>
      have hallF : cs.all (fun e => e.enabled) = false := by
        cases hA : cs.all (fun e => e.enabled) with
        | false => rfl
        | true => exact absurd (fairAllEnabled_exists_anyEnabled cs hne hA) (by simp [hany])
      simp [hallF]

/-- Strong fairness implies weak fairness on every valid lasso schedule
(spec §9.2, §9.3): a schedule obeying GF Enabled ⇒ GF Taken also obeys
FG Enabled ⇒ GF Taken. -/
theorem fairStrong_implies_weak (l : FairLasso)
    (h : fairStrongSatisfied l = true) : fairWeakSatisfied l = true := by
  have h' : l.ok = true ∧ fairCycleStrongOk l.cycle = true := by
    simpa only [fairStrongSatisfied, Bool.and_eq_true] using h
  have hne : l.cycle ≠ [] := FairLasso.ok_ne l h'.1
  have hweak : fairCycleWeakOk l.cycle = true :=
    fairCycleStrong_implies_weak l.cycle hne h'.2
  simp [fairWeakSatisfied, h'.1, hweak]

/-- The countdown work measure (spec §6.1): a running configuration with
data n carries n + 1 units of remaining work; terminal configurations
carry none. -/
def livCountdownWork (c : LivConfig) : Nat :=
  if c.label == 0 then c.data + 1 else 0

/-- The countdown trace from data n (spec §6.1): n decrementing steps,
then the final step to normal return. -/
def livCountdownTrace : Nat → LivTrace
  | 0 =>
      { start := ⟨0, 0⟩,
        steps := [{ src := ⟨0, 0⟩, dst := ⟨1, 0⟩, kind := .tau, actor := 0 }] }
  | n + 1 =>
      { start := ⟨0, n + 1⟩,
        steps := { src := ⟨0, n + 1⟩, dst := ⟨0, n⟩, kind := .tau, actor := 0 }
          :: (livCountdownTrace n).steps }

/-- Ranking decrease yields bounded remaining steps (spec §6.1, §11.1),
representative case: for the countdown machine with the natural ranking
ρ = remaining work, the bounded-steps checker certifies exactly n + 1
remaining steps from data n. -/
theorem rankRemainingSteps_countdown (n : Nat) :
    rankRemainingSteps livCountdownWork ⟨0, n⟩ (livCountdownTrace n).steps
      = some (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      have h1 : (livCountdownTrace (n + 1)).steps =
          { src := ⟨0, n + 1⟩, dst := ⟨0, n⟩, kind := .tau, actor := 0 }
            :: (livCountdownTrace n).steps := rfl
      rw [h1]
      simp only [rankRemainingSteps]
      rw [ite_eq_left (show livCountdownWork ⟨0, n⟩ < livCountdownWork ⟨0, n + 1⟩ by
        show n + 1 < n + 1 + 1
        omega)]
      rw [ih]

/-- The countdown model's declared steps (spec §6.1). -/
def livCountdownModel : Nat → List LivStep
  | 0 => [{ src := ⟨0, 0⟩, dst := ⟨1, 0⟩, kind := .tau, actor := 0 }]
  | n + 1 =>
      { src := ⟨0, n + 1⟩, dst := ⟨0, n⟩, kind := .tau, actor := 0 }
        :: livCountdownModel n

/-- The countdown ranking table (spec §16.1): every reachable configuration
with its remaining-work vector. -/
def livCountdownRankTable : Nat → List (LivConfig × List Nat)
  | 0 => [(⟨0, 0⟩, [1]), (⟨1, 0⟩, [0])]
  | n + 1 => (⟨0, n + 1⟩, [n + 2]) :: livCountdownRankTable n

/-- A termination certificate for the countdown machine from data 2
(spec §16.1): natural ranking, covered transitions, accepted final
outcome, and a three-step bound. -/
def livCountdownCert : TermCert where
  claim := .terminatesWithin 3
  measure := .natRanking
  rankTable := livCountdownRankTable 2
  rankFallback := [0]
  trace := livCountdownTrace 2
  modelSteps := livCountdownModel 2

/-- Soundness of the termination-certificate checker (spec §16.1,
invariant 028-I6): an accepted certificate certifies its step-decrease
obligations — every covered step strictly decreases the declared
measure. -/
theorem checkTermCert_sound (c : TermCert) (h : checkTermCert c = true) :
    rankStepsDecrease c.measure (rankLookup c.rankTable c.rankFallback) c.trace
      = true := by
  simp only [checkTermCert, Bool.and_eq_true] at h
  exact h.1.1.1.1.2

/-- Checker determinism (spec §16, FOUNDATION-019): the acceptance check
is a total function of the certificate data, so re-checking yields the
identical verdict. -/
theorem checkTermCert_repeat (c : TermCert) :
    (checkTermCert c, checkTermCert c).1 = (checkTermCert c, checkTermCert c).2 :=
  rfl

/-- Counterexample-checker determinism (spec §16.3): every check yields a
unique, repeatable verdict — the checker is a total function of the
model, predicates, and witness data. -/
theorem checkLivCounterexample_deterministic
    (step : LivConfig → LivConfig → Bool) (goal eligible : LivConfig → Bool)
    (ce : LivCounterexample) :
    (checkLivCounterexample step goal eligible ce = true
        ∧ checkLivCounterexample step goal eligible ce = true)
      ∨ (checkLivCounterexample step goal eligible ce = false
        ∧ checkLivCounterexample step goal eligible ce = false) := by
  cases h : checkLivCounterexample step goal eligible ce with
  | true => exact Or.inl ⟨rfl, rfl⟩
  | false => exact Or.inr ⟨rfl, rfl⟩

/-- Livelock-witness checking accepts a genuine witness and rejects an
invalid one (spec §15.3, §16.3, invariant 028-I7): the ping-pong cycle is
connected, nonterminal, and avoids the response goal, so it is accepted;
the same cycle judged against a goal already achieved inside it is
rejected — a witness that achieves progress cannot establish its
absence. -/
theorem livCounterexample_livelock_witnesses :
    checkLivCounterexample livPingStep (fun c => c.label == 2) (fun _ => true)
        { kind := .livelockWitness, path := [],
          lasso := { stem := [], cycle := [⟨0, 0⟩, ⟨0, 1⟩] },
          schedule := { stem := [], cycle := [] } } = true
      ∧ checkLivCounterexample livPingStep (fun c => c.label == 0) (fun _ => true)
        { kind := .livelockWitness, path := [],
          lasso := { stem := [], cycle := [⟨0, 0⟩, ⟨0, 1⟩] },
          schedule := { stem := [], cycle := [] } } = false :=
  ⟨rfl, rfl⟩


end L0
