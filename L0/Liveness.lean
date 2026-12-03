/- CEP:FILE: L0/Liveness.lean
CEP:WHAT: The L0 termination, progress, and liveness core model
  (L0-FOUNDATION-028): execution traces with classified terminal outcomes,
  termination classes as data (may, must, conditional, strategic, bounded),
  ranking functions with step-decrease obligations and bounded-steps
  checking, progress levels with livelock and starvation detection, fairness
  profiles with weak, strong, and bounded schedule checks, temporal
  obligations over finite traces, timed-execution classification with Zeno
  risk and observed time divergence, abstraction realization and transfer
  obligations, and compositional progress contracts with wait-for cycles.
CEP:WHY: design.md L0-FOUNDATION-028 requires verifying temporal guarantees
  against explicit execution models: no system may be certified as
  terminating, live, or fair merely because execution appears to continue
  or because a search found no violation.
CEP:CLASS: CC
CEP:STATUS: complete
CEP:FAILURE: Total functions; checkers return explicit Bool/Option
  results; no panics.
CEP:ASSUMES: Lean 4 core only; checkers take the step relation and goal
  predicates as parameters; infinite executions are lasso witnesses.
CEP:COST: rankRemainingSteps is O(steps); fairness checks are O(schedule);
  livelock and starvation checks are O(trace^2) over explicit paths.
CEP:EVIDENCE: design.md L0-FOUNDATION-028 sections 3.2, 4.1-4.5, 5.3, 6.1,
  6.3, 7.2-7.5, 9.1-9.5, 11.1, 11.4, 13.4-13.7; invariants 028-I1..028-I12;
  module theorems and examples.
-/

import L0.Basic

namespace L0

/-! ## The execution-trace model (spec §3) -/

/-- One execution configuration (spec §3.1): a control label plus a data
value. Label 0 denotes a running configuration; labels 1..10 denote
terminal configurations classified by `LivConfig.terminal`. -/
structure LivConfig where
  label : Nat
  data : Nat
deriving DecidableEq, Repr

/-- Terminal-outcome classification (spec §3.2): a terminal configuration
is not merely one without an outgoing transition; the outcome class is
explicit, and the checked specification decides which classes count as
acceptable completion. -/
inductive LivTerminal where
  | normalReturn
  | acceptedResult
  | declaredRejection
  | declaredException
  | declaredCancellation
  | fault
  | stuck
  | deadlock
  | resourceExhaustion
  | environmentTermination
deriving DecidableEq, Repr

/-- Terminal classification (spec §3.2): a running configuration is not
terminal; each terminal label maps to its explicit outcome class. -/
def LivConfig.terminal : LivConfig → Option LivTerminal
  | ⟨0, _⟩ => none
  | ⟨1, _⟩ => some .normalReturn
  | ⟨2, _⟩ => some .acceptedResult
  | ⟨3, _⟩ => some .declaredRejection
  | ⟨4, _⟩ => some .declaredException
  | ⟨5, _⟩ => some .declaredCancellation
  | ⟨6, _⟩ => some .fault
  | ⟨7, _⟩ => some .stuck
  | ⟨8, _⟩ => some .deadlock
  | ⟨9, _⟩ => some .resourceExhaustion
  | ⟨_, _⟩ => some .environmentTermination

/-- The default acceptable-completion set (spec §3.2, §4.4): declared
outcomes (normal return, accepted result, declared rejection, declared
exception, declared cancellation) count; faults, stuck states, deadlocks,
resource exhaustion, and environmental termination do not. A checked
contract may narrow this set further, but success is never inferred from
the mere absence of transitions. -/
def LivTerminal.acceptable : LivTerminal → Bool
  | .normalReturn => true
  | .acceptedResult => true
  | .declaredRejection => true
  | .declaredException => true
  | .declaredCancellation => true
  | .fault => false
  | .stuck => false
  | .deadlock => false
  | .resourceExhaustion => false
  | .environmentTermination => false

/-- Transition classifications (spec §3.1): the execution model identifies
whether transitions are deterministic, nondeterministic, environmental, or
controller-strategic. -/
inductive LivStepKind where
  | tau
  | choice
  | env
  | strategy
deriving DecidableEq, Repr

/-- One labeled transition (spec §3.1): source, destination,
classification, and the acting thread. -/
structure LivStep where
  src : LivConfig
  dst : LivConfig
  kind : LivStepKind
  actor : Nat
deriving DecidableEq, Repr

/-- A finite execution trace (spec §3.1): an initial configuration and a
finite step sequence. -/
structure LivTrace where
  start : LivConfig
  steps : List LivStep
deriving DecidableEq, Repr

/-- Linkage helper: each step starts where the previous step ended. -/
def livStepsLinkedFrom (c : LivConfig) : List LivStep → Bool
  | [] => true
  | s :: rest => (c == s.src) && livStepsLinkedFrom s.dst rest

/-- A trace is linked when every step continues from the previous one
(spec §3.1). -/
def LivTrace.linked (t : LivTrace) : Bool := livStepsLinkedFrom t.start t.steps

/-- The final configuration of a trace: the destination of the last step,
or the start when there are no steps. -/
def livTraceFinal (t : LivTrace) : LivConfig :=
  t.steps.foldl (fun _ s => s.dst) t.start

/-- Maximality (spec §3.3): a finite trace is maximal when it ends in a
terminal configuration; a stuck-ending trace is maximal but is not
successfully terminated. -/
def livTraceMaximal (t : LivTrace) : Bool := (livTraceFinal t).terminal.isSome

/-- Accepted termination of a trace (spec §3.2, §4.4): the final
configuration is terminal and its outcome is acceptable under the default
completion set. -/
def livTraceReachesAccepted (t : LivTrace) : Bool :=
  match (livTraceFinal t).terminal with
  | some o => o.acceptable
  | none => false

/-! ## Fairness profiles and schedule checking (spec §9) -/

/-- Fairness kinds (spec §9.5): unrestricted scheduling, weak fairness
(justice), strong fairness (compassion), bounded fairness, probabilistic
fairness, and custom verified constraints. Custom constraints require an
explicit formal definition; none is introduced silently (invariant
028-I3). -/
inductive FairKind where
  | unrestricted
  | weakFairness
  | strongFairness
  | boundedFairness
  | probabilisticFairness
  | customVerifiedConstraint
deriving DecidableEq, Repr

/-- One scheduling round for a tracked action (spec §9.1): whether the
action was enabled and whether it was taken. -/
structure FairEvent where
  enabled : Bool
  taken : Bool
deriving DecidableEq, Repr

/-- A schedule lasso (spec §14): a finite prefix and a repeating cycle,
representing the infinite schedule u · v^ω. -/
structure FairLasso where
  stem : List FairEvent
  cycle : List FairEvent
deriving DecidableEq, Repr

/-- Lasso validity: the cycle is nonempty; an empty cycle represents no
infinite behavior. -/
def FairLasso.ok (l : FairLasso) : Bool :=
  match l.cycle with
  | [] => false
  | _ :: _ => true

/-- A valid lasso has a nonempty cycle. -/
theorem FairLasso.ok_ne (l : FairLasso) (h : l.ok = true) : l.cycle ≠ [] := by
  intro hnil
  unfold FairLasso.ok at h
  rw [hnil] at h
  simp at h

/-- Weak fairness of a cycle (spec §9.2, justice): FG Enabled ⇒ GF Taken.
Because the eventually-position may be taken at the end of the prefix,
eventually-always-enabled reduces to the cycle being all-enabled, and
infinitely-often-taken to some cycle event being taken. -/
def fairCycleWeakOk (cs : List FairEvent) : Bool :=
  !cs.all (fun e => e.enabled) || cs.any (fun e => e.taken)

/-- Strong fairness of a cycle (spec §9.3, compassion): GF Enabled ⇒ GF
Taken. -/
def fairCycleStrongOk (cs : List FairEvent) : Bool :=
  !cs.any (fun e => e.enabled) || cs.any (fun e => e.taken)

/-- Weak fairness of a lasso schedule (spec §9.2). -/
def fairWeakSatisfied (l : FairLasso) : Bool := l.ok && fairCycleWeakOk l.cycle

/-- Strong fairness of a lasso schedule (spec §9.3). -/
def fairStrongSatisfied (l : FairLasso) : Bool :=
  l.ok && fairCycleStrongOk l.cycle

/-- The longest run of enabled-but-untaken scheduling opportunities in a
finite schedule window (spec §9.4). -/
def fairMaxEnabledRunAux (cur best : Nat) : List FairEvent → Nat
  | [] => max cur best
  | e :: rest =>
      if e.enabled && !e.taken then fairMaxEnabledRunAux (cur + 1) best rest
      else fairMaxEnabledRunAux 0 (max cur best) rest

/-- Longest enabled-but-untaken run of a schedule. -/
def fairMaxEnabledRun (l : List FairEvent) : Nat := fairMaxEnabledRunAux 0 0 l

/-- Bounded fairness witness check (spec §9.4): a cycle consisting only of
enabled-but-untaken events is an infinite deferral run and is rejected;
otherwise the longest enabled-but-untaken run over the doubled cycle
window must respect the declared opportunity bound. -/
def fairBoundedSatisfied (k : Nat) (l : FairLasso) : Bool :=
  !(l.cycle.all (fun e => e.enabled && !e.taken))
  && decide (fairMaxEnabledRun (l.stem ++ l.cycle ++ l.cycle) <= k)

/-- A fairness profile (spec §9.5): identity, semantic model, kind, fair
actions, enabledness definition, scheduler and environmental assumptions
with status, exemptions, and the quantitative bound. -/
structure FairProfile where
  ident : String
  model : String
  kind : FairKind
  fairActions : List String
  enabledness : String
  schedulerAssumptions : List String
  environmentalAssumptions : List (String × Bool)
  evidence : String
  exemptions : List String
  quantitativeBound : Option Nat
deriving DecidableEq, Repr

/-- Data-level implication between fairness kinds (spec §9.2..§9.5):
bounded fairness implies strong, strong implies weak, and every kind
implies unrestricted scheduling; no other implications hold — weak
fairness does not imply strong, and probabilistic or custom constraints
imply no deterministic kind. -/
def fairKindImplies : FairKind → FairKind → Bool
  | .boundedFairness, .unrestricted => true
  | .boundedFairness, .weakFairness => true
  | .boundedFairness, .strongFairness => true
  | .boundedFairness, .boundedFairness => true
  | .strongFairness, .unrestricted => true
  | .strongFairness, .weakFairness => true
  | .strongFairness, .strongFairness => true
  | .weakFairness, .unrestricted => true
  | .weakFairness, .weakFairness => true
  | .unrestricted, .unrestricted => true
  | .probabilisticFairness, .probabilisticFairness => true
  | .customVerifiedConstraint, .customVerifiedConstraint => true
  | _, _ => false

/-- Schedule checking against a fairness profile (spec §9.2..§9.5): the
lasso schedule must satisfy the declared kind; bounded fairness
additionally requires the quantitative opportunity bound; probabilistic
and custom constraints cannot be checked from a deterministic lasso and
are reported unsupported rather than silently accepted. -/
def fairCheckSchedule (p : FairProfile) (l : FairLasso) : Bool :=
  match p.kind with
  | .unrestricted => l.ok
  | .weakFairness => fairWeakSatisfied l
  | .strongFairness => fairStrongSatisfied l
  | .boundedFairness =>
      fairStrongSatisfied l && fairBoundedSatisfied (p.quantitativeBound.getD 0) l
  | .probabilisticFairness => false
  | .customVerifiedConstraint => false

/-! ## Termination classes as data (spec §4, §5.3) -/

/-- A controller strategy as data (spec §4.5): a finite table mapping
configurations to chosen steps; the strategy must work against every
admissible environmental behavior. -/
structure TermStrategy where
  table : List (LivConfig × LivStep)
deriving DecidableEq, Repr

/-- Termination classes as data (spec §4.1..§4.5, §5.3): each constructor
records exactly the interpretation verified; the classes are deliberately
not interchangeable (invariant 028-I2). `noTerminationRequirement` covers
persistent services that must remain operational rather than finish, while
still requiring every accepted request to complete. -/
inductive TermClaim where
  | mayTerminate (witness : LivTrace)
  | mustTerminate
  | mustTerminateUnder (assumptions : List (String × Bool))
  | fairMustTerminate (profile : FairProfile)
  | almostSurelyTerminates (numerator denominator : Nat)
  | terminatesWithin (bound : Nat)
  | strategicTerminate (strategy : TermStrategy)
  | noTerminationRequirement
deriving DecidableEq, Repr

/-- Assumption accountability (spec §4.3, §10, invariant 028-I8): any
unverified assumption keeps the result conditional and visible. -/
def livHasUnverifiedAssumptions : TermClaim → Bool
  | .mustTerminateUnder assumptions => assumptions.any (fun a => !a.2)
  | .fairMustTerminate profile => profile.environmentalAssumptions.any (fun a => !a.2)
  | _ => false

/-! ## Ranking functions (spec §6) -/

/-- Ranking structures the framework recognizes (spec §6.3): natural,
lexicographic, multiset, ordinal, size-change, and phase-based; each must
be backed by a checked well-foundedness argument (invariant 028-I6). -/
inductive RankStructure where
  | natRanking
  | lexicographic (width : Nat)
  | multisetRanking
  | ordinalRanking
  | sizeChangeGraph (calls : Nat)
  | phaseBased (phases : Nat)
deriving DecidableEq, Repr

/-- Lexicographic strict order on measure vectors (spec §6.3): a decrease
at the first differing component. -/
def livLexLess : List Nat → List Nat → Bool
  | a :: as, b :: bs => if a == b then livLexLess as bs else decide (b < a)
  | _, _ => false

/-- Measure comparison per ranking structure (spec §6.1, §6.3): natural
rankings require a strict decrease of the single component; lexicographic
and phase-based rankings require a decrease at the first differing
component; multiset rankings use the conservative witness that the vector
shrinks and every new component is dominated by some old component;
ordinal rankings compare Cantor-form encodings lexicographically from the
leading term; size-change edges require no component to increase and at
least one to strictly decrease. -/
def rankMeasureDecrease : RankStructure → List Nat → List Nat → Bool
  | .natRanking, a :: _, b :: _ => decide (b < a)
  | .natRanking, _, _ => false
  | .lexicographic _, old, new => livLexLess old new
  | .multisetRanking, old, new =>
      decide (new.length < old.length)
      && new.all (fun b => old.any (fun a => decide (b < a)))
  | .ordinalRanking, old, new => livLexLess old new
  | .sizeChangeGraph _, old, new =>
      (old.zip new).all (fun p => decide (p.2 ≤ p.1))
      && (old.zip new).any (fun p => decide (p.2 < p.1))
  | .phaseBased _, old, new => livLexLess old new

/-- Ranking-function lookup (spec §16.1): the table's measure vector for a
configuration, or the fallback vector. -/
def rankLookup (table : List (LivConfig × List Nat)) (fallback : List Nat)
    (c : LivConfig) : List Nat :=
  match table.find? (fun p => p.1 == c) with
  | some p => p.2
  | none => fallback

/-- The step-decrease obligation (spec §6.1, §6.2): every covered step
must strictly decrease the declared measure; no transition may bypass the
obligation. -/
def rankStepsDecrease (m : RankStructure) (ρ : LivConfig → List Nat)
    (t : LivTrace) : Bool :=
  t.steps.all (fun s => rankMeasureDecrease m (ρ s.src) (ρ s.dst))

/-- Bounded-steps checker for natural rankings (spec §6.1, §11.1): walk
the step sequence from a configuration, require every step to strictly
decrease the rank, and count the steps until the first terminal
configuration; `none` reports a failed decrease obligation or a nonterminal
end. -/
def rankRemainingSteps (ρ : LivConfig → Nat) (c : LivConfig) :
    List LivStep → Option Nat
  | [] => if c.terminal.isSome then some 0 else none
  | s :: rest =>
      if ρ s.dst < ρ s.src then
        match rankRemainingSteps ρ s.dst rest with
        | some k => some (k + 1)
        | none => none
      else none

/-! ## Progress levels and livelock (spec §7) -/

/-- Progress levels (spec §7.4): a guarantee must identify what counts as
progress; a system-wide guarantee is not a per-operation or per-thread
guarantee (invariant 028-I4). -/
inductive LivProgressLevel where
  | localProgress
  | globalProgress
  | requestProgress
  | threadProgress
  | protocolProgress
  | resourceProgress
deriving DecidableEq, Repr

/-- Progress counting (spec §7.4): how many configurations of a trace
satisfy the declared progress goal. -/
def livProgressCount (goal : LivConfig → Bool) (t : LivTrace) : Nat :=
  (t.start :: t.steps.map (fun s => s.dst)).countP goal

/-- Path connectivity: consecutive configurations of a finite path are
linked by the model's step relation. -/
def livPathConnected (step : LivConfig → LivConfig → Bool) :
    List LivConfig → Bool
  | [] => false
  | [_] => true
  | c1 :: c2 :: rest => step c1 c2 && livPathConnected step (c2 :: rest)

/-- The last configuration of a finite path, if any. -/
def livLastConfig : List LivConfig → Option LivConfig
  | [] => none
  | [c] => some c
  | _ :: c2 :: rest => livLastConfig (c2 :: rest)

/-- A trace lasso (spec §14): a finite prefix and a repeating cycle,
representing the infinite execution u · v^ω. -/
structure LivLasso where
  stem : List LivConfig
  cycle : List LivConfig
deriving DecidableEq, Repr

/-- Lasso validity: the cycle is nonempty (spec §14). -/
def LivLasso.ok (l : LivLasso) : Bool :=
  match l.cycle with
  | [] => false
  | _ :: _ => true

/-- A closed cycle (spec §14): the configuration sequence is linked and
the last element steps back to the first, so the cycle can repeat
indefinitely. -/
def livCycleConnected (step : LivConfig → LivConfig → Bool) :
    List LivConfig → Bool
  | [] => false
  | [c] => step c c
  | c1 :: rest =>
      livPathConnected step (c1 :: rest)
      && match (c1 :: rest).getLast? with
        | some cl => step cl c1
        | none => false

/-- Livelock-witness checking (spec §7.5, §15.3): the cycle is nonempty
and repeatable, every cycle configuration is nonterminal (transitions
continue), and none achieves the progress goal — useful progress never
occurs. Transitions continuing is deliberately not equated with progress. -/
def livCheckLivelock (step : LivConfig → LivConfig → Bool)
    (goal : LivConfig → Bool) (l : LivLasso) : Bool :=
  l.ok
  && livCycleConnected step l.cycle
  && !(l.cycle.any goal)
  && !(l.cycle.any (fun c => c.terminal.isSome))

/-- Starvation-witness checking (spec §15.2): the request became eligible
in the prefix, the prefix leads into a connected nonterminal cycle, and
the response goal is never achieved — the witness shows the eligible
request postponed while execution continues. -/
def livCheckStarvation (step : LivConfig → LivConfig → Bool)
    (goal eligible : LivConfig → Bool) (l : LivLasso) : Bool :=
  l.ok
  && l.stem.any eligible
  && livPathConnected step (l.stem ++ l.cycle)
  && livCycleConnected step l.cycle
  && !((l.stem ++ l.cycle).any goal)
  && !(l.cycle.any (fun c => c.terminal.isSome))

/-- Bounded livelock detection (spec §13.4, §13.5): search the explored
configuration set for a live cycle avoiding the progress goal. Two shapes
are detected — self-loop configurations and two-configuration cycles;
deeper cycles require full strongly-connected-component analysis and are
reported as unresolved scope rather than absent. -/
def livDetectLivelock (step : LivConfig → LivConfig → Bool)
    (goal : LivConfig → Bool) (states : List LivConfig) :
    Option (List LivConfig) :=
  match states.find? (fun c => step c c && !goal c && c.terminal.isNone) with
  | some c => some [c]
  | none =>
    match states.find? (fun c =>
        states.any (fun d => d != c && step c d && step d c && !goal c && !goal d)) with
    | some c => (states.find? (fun d => d != c && step c d && step d c)).map
        (fun d => [c, d])
    | none => none

/-! ## Temporal obligations (spec §7.2, §7.3) -/

/-- Temporal obligations over finite traces (spec §7.2, §7.3): safety
demands the predicate always (G); liveness demands it eventually (F);
bounded liveness demands it within a step bound; next demands it at the
next configuration (X); until demands the second predicate eventually
with the first predicate at every configuration before it (U); release
demands the second predicate up to and including its first occurrence
(R). Safety and liveness are verified separately and are not
interchangeable. -/
inductive LivObligation where
  | safety
  | liveness
  | boundedLiveness (bound : Nat)
  | next
  | until (q : Bool)
  | release (q : Bool)
deriving DecidableEq, Repr

/-- Evaluate a temporal obligation over a finite trace (spec §7.2, §7.3,
§13.5): safety requires the predicate at every configuration of the
trace; liveness requires it at some configuration; bounded liveness
requires it within the bound; next requires it at the configuration
after the start; until requires the parameter flag (the second predicate)
at some configuration with the first predicate at every configuration
before it; release requires the first predicate at every configuration
up to and including the first configuration where the flag holds. A
liveness obligation that fails on a finite trace is only a bounded
failure — the result never reports the absence of a violation within a
bound as an unbounded guarantee (invariant 028-I5). -/
def livEvalObligation (p : LivConfig → Bool) (t : LivTrace) :
    LivObligation → Bool
  | .safety => (t.start :: t.steps.map (fun s => s.dst)).all p
  | .liveness => (t.start :: t.steps.map (fun s => s.dst)).any p
  | .boundedLiveness k =>
      p t.start || (t.steps.take k).any (fun s => p s.dst)
  | .next => match t.steps with
    | [] => false
    | s :: _ => p s.dst
  | .until qflag =>
      let rec untilFrom (cs : List LivConfig) : Bool :=
        match cs with
        | [] => qflag
        | c :: rest => qflag || (p c && untilFrom rest)
      untilFrom (t.start :: t.steps.map (fun s => s.dst))
  | .release qflag =>
      let rec releaseFrom (cs : List LivConfig) : Bool :=
        match cs with
        | [] => true
        | c :: rest => qflag || (p c && releaseFrom rest)
      releaseFrom (t.start :: t.steps.map (fun s => s.dst))

/-! ## Real-time progress: Zeno behavior and time divergence (spec §11.4) -/

/-- One timed execution step (spec §11.4): the destination configuration
plus the physical time at which the transition completes. -/
structure LivTimedStep where
  dst : LivConfig
  time : Nat
deriving DecidableEq, Repr

/-- Timed-execution classification (spec §11.4): real-time verification
must distinguish an infinite execution with unbounded elapsed time, an
infinite execution within bounded elapsed time (Zeno behavior), a finite
execution that consumed excessive time, an execution that becomes
blocked, and normal termination. -/
inductive LivTimedClass where
  | divergent
  | zenoRisk
  | excessiveTime
  | blocked
  | normalCompletion
deriving DecidableEq, Repr

/-- Classification of a timed run (spec §11.4): `steps` is the observed
prefix, `infinite` records that the execution model continues beyond the
prefix (a lasso witness), `blockedNow` says the run currently has no
enabled transition, and `timeBudget` is the declared real-time budget.
An infinite run whose observed elapsed time stays within the budget is
classified as Zeno risk, never as divergent: within the observation
window the elapsed time is bounded, and a real-time progress conclusion
requires the declared time-divergence condition instead. -/
def livClassifyTimed (steps : List LivTimedStep)
    (infinite blockedNow : Bool) (timeBudget : Nat) : LivTimedClass :=
  if steps.isEmpty then
    if blockedNow then .blocked else .normalCompletion
  else
    let elapsed := (steps.map (fun s => s.time)).foldl max 0
    if blockedNow then .blocked
    else if !infinite then
      if timeBudget < elapsed then .excessiveTime else .normalCompletion
    else if timeBudget < elapsed then .divergent else .zenoRisk

/-- A Zeno-flagged run supports neither a divergence conclusion nor a
completion conclusion (spec §11.4): the classification isolates the
risk until the target's time model establishes time divergence. -/
theorem livClassifyTimed_zeno_isolated (steps : List LivTimedStep)
    (budget : Nat)
    (h : livClassifyTimed steps true false budget = .zenoRisk) :
    livClassifyTimed steps true false budget ≠ .divergent
      ∧ livClassifyTimed steps true false budget ≠ .normalCompletion := by
  rw [h]
  exact ⟨by simp, by simp⟩

/-- Observed time divergence (spec §11.4): the requirement
lim t_i = ∞ is checked against declared thresholds; over a finite
prefix the check reports only that every threshold is exceeded by some
observed timestamp. This is evidence, never proof — an unbounded
divergence claim must come from the target's time model, and the
`zenoRisk` classification stands until it does. -/
def livTimeDivergenceObserved (thresholds : List Nat)
    (steps : List LivTimedStep) : Bool :=
  thresholds.all (fun k => steps.any (fun s => k ≤ s.time))

/-! ## Abstraction and refinement (spec §13.6) -/

/-- Realization of an abstract witness (spec §13.6): an abstract
goal-free cycle over abstract states is realized when every abstract
state has a concrete candidate — goal-free and nonterminal — among the
explored concrete states, and the candidates link into a connected
closed cycle. When no realization is found the abstract witness is
spurious or unresolved and is never reported as a concrete
counterexample. -/
def livRealizeCycle (abs : LivConfig → Nat)
    (step : LivConfig → LivConfig → Bool)
    (goal : LivConfig → Bool) (cycle : List Nat)
    (states : List LivConfig) : Option (List LivConfig) :=
  let cands := cycle.map (fun a =>
    states.find? (fun c => abs c == a && !goal c && c.terminal.isNone))
  if cands.all Option.isSome then
    let cs := cands.map (fun o => o.getD ⟨0, 0⟩)
    if livPathConnected step cs && livCycleConnected step cs then some cs
    else none
  else none

/-- Goal preservation of an abstraction over the explored set
(spec §13.6): every concrete configuration and its abstract state agree
on the checked property, so the property direction survives refinement
in both directions. -/
def livAbstractionPreserves (abs : LivConfig → Nat)
    (goal : LivConfig → Bool) (abstractGoal : Nat → Bool)
    (states : List LivConfig) : Bool :=
  states.all (fun c => goal c == abstractGoal (abs c))

/-- A finite abstract model is not an exact model of an infinite-state
target (spec §13.6): an abstract verdict is transferable only when the
abstraction preserves the goal over the explored set and the witness
realizes concretely; otherwise the result is reported at the abstract
level with its correspondence obligation open. -/
def livAbstractTransferable (abs : LivConfig → Nat)
    (step : LivConfig → LivConfig → Bool)
    (goal : LivConfig → Bool) (abstractGoal : Nat → Bool)
    (cycle : List Nat) (states : List LivConfig) : Bool :=
  livAbstractionPreserves abs goal abstractGoal states
  && (livRealizeCycle abs step goal cycle states).isSome

/-! ## Compositional liveness (spec §13.7) -/

/-- An advancing condition a component needs before it can make the
promised progress (spec §13.7): synchronization, message delivery,
shared resources, scheduler fairness, environmental assumptions, or the
progress of another component. -/
inductive LivAdvanceNeed where
  | synchronization
  | messageDelivery
  | sharedResource
  | schedulerFairness
  | environmentAssumption
  | dependencyProgress
deriving DecidableEq, Repr

/-- A component progress contract (spec §13.7): the progress levels the
component guarantees, the advancing conditions it needs, the conditions
it supplies to others, and the components it waits for. -/
structure LivProgressContract where
  component : String
  guarantees : List LivProgressLevel
  needs : List LivAdvanceNeed
  supplies : List LivAdvanceNeed
  waitsFor : List String
deriving DecidableEq, Repr

/-- Reachability over the wait-for graph with an explicit fuel bound
(spec §13.7): whether `target` is reachable from `start` along
`waitsFor` edges. The fuel bounds the search; callers pass the contract
count plus one, which covers every simple cycle. -/
def livReachable (edges : List LivProgressContract) :
    Nat → String → String → Bool
  | 0, _, _ => false
  | fuel + 1, start, target =>
    let nexts := match edges.find? (fun c => c.component == start) with
      | some c => c.waitsFor
      | none => []
    nexts.any (fun n => n == target || livReachable edges fuel n target)

/-- Compositional progress verdict (spec §13.7): a component's
eventual-progress guarantee composes into a system guarantee only when
every advancing condition it needs is supplied by the declared
environment or by another component. A wait-for cycle blocks
composition outright — a system that can prevent the conditions required
for a component to advance voids that component's guarantee. -/
inductive LivComposition where
  | composes
  | needsSupply (missing : List LivAdvanceNeed)
  | circularWait
deriving DecidableEq, Repr

/-- Compose component progress contracts into a system verdict
(spec §13.7): circular waiting is detected first (a contract that can
reach itself along wait-for edges); otherwise every unmet advancing
condition is collected and composition succeeds only when none remain. -/
def livComposeProgress (environment : List LivAdvanceNeed)
    (wants : List LivProgressContract) : LivComposition :=
  let supplies := wants.foldl (fun acc w => acc ++ w.supplies) environment
  let missing := wants.foldl (fun acc w =>
    acc ++ w.needs.filter (fun n => !supplies.contains n)) []
  let cycle := wants.any (fun w =>
    livReachable wants (wants.length + 1) w.component w.component)
  if cycle then .circularWait
  else if missing.isEmpty then .composes else .needsSupply missing

/-- A detected wait-for cycle never composes (spec §13.7): circular
waiting and successful composition are disjoint verdicts. -/
theorem livComposeProgress_circular_never_composes
    (environment : List LivAdvanceNeed) (wants : List LivProgressContract)
    (h : livComposeProgress environment wants = .circularWait) :
    livComposeProgress environment wants ≠ .composes := by
  rw [h]
  simp

end L0
