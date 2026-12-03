# LivenessCheck

## Abstract

The liveness certificate and verdict layer (design.md L0-FOUNDATION-028): counterexample records (deadlock, starvation, livelock, fairness violation) with checking, termination, liveness, and bounded-verification certificates with deterministic checking, the result classification of outcomes, and representative case studies with proofs. Inputs are explicit certificates, traces, and lassos over the core model of L0.Liveness; outputs are deterministic acceptance verdicts, counterexample validation, and result classifications.

## Formal Definitions

- `LivCounterexampleKind` — `inductive LivCounterexampleKind | deadlockWitness | starvationWitness | livelockWitness | fairnessViolationWitness`: the four witness kinds of spec 15.
- `LivCounterexample` — `structure LivCounterexample where kind : LivCounterexampleKind, path : List LivConfig, lasso : LivLasso, schedule : FairLasso`: the claimed violation kind with its finite evidence path, trace lasso, and schedule fairness witness.
- `checkLivCounterexample (step : LivConfig → LivConfig → Bool) (goal eligible : LivConfig → Bool) (ce : LivCounterexample) : Bool` — independent checking per witness kind; a fairness-violation witness must satisfy strong fairness yet still avoid the goal (spec 15.4).
- `TermCert` — `structure TermCert where claim : TermClaim, measure : RankStructure, rankTable : List (LivConfig × List Nat), rankFallback : List Nat, trace : LivTrace, modelSteps : List LivStep`: the termination certificate; `livTraceCovered (t : LivTrace) (model : List LivStep) : Bool` requires every evidence step to be a declared model step.
- `checkTermCert (c : TermCert) : Bool` — the evidence trace must be linked and covered by the declared model, every covered step must strictly decrease the declared measure, the trace must reach an accepted terminal outcome, and the claim's quantitative (`livClaimBoundOk`), strategic (`livClaimStrategyOk`), and kind (`livClaimKindOk`) obligations must hold.
- `LivenessCert` — `structure LivenessCert where obligation : LivObligation, profile : FairProfile, environmentAssumptions : List (String × Bool), evidence : LivTrace, progressMeasure : List (LivConfig × Nat)`: the liveness certificate.
- `checkLivenessCert (p : LivConfig → Bool) (c : LivenessCert) : Bool` — the evidence must be linked and satisfy the obligation under the declared interpretation, and every environmental assumption must be verified.
- `BoundedVerifCert` — `structure BoundedVerifCert where exploredBound : Nat, boundKind : BoundKind, initialStateCoverage transitionCoverage : Bool, resourceLimits : Nat, exhaustedResources : Bool, remainingScope : String`: the bounded-verification certificate with the kinds of `BoundKind` (stepBound, stateBound, timeBound, resourceBound).
- `checkBoundedVerifCert (c : BoundedVerifCert) : Bool` — incomplete coverage requires a nonempty remaining-scope description; a bounded result never certifies the unbounded property.
- `LivResult` — `inductive LivResult | provenTerminates | provenMustTerminate | provenMayTerminate | provenNonterminating | provenFairNontermination | provenLiveness | provenDeadlockFree | provenStarvationFree | provenLockFree | provenWaitFree | provenObstructionFree | provenBoundedProgress | provenAlmostSureTermination | conditionalProof | counterexampleFound | boundExceeded | resourceExhausted | unknown | unsupported | invalidModel`: result classification (spec 17); the statuses are deliberately not interchangeable, and may-termination is never reported as must-termination.
- `livClassifyTermCert (c : TermCert) : LivResult` — unverified assumptions force conditionalProof; an invalid claim kind forces invalidModel; otherwise the exact claim class is reported.
- `livClassifyLivenessCert (p : LivConfig → Bool) (c : LivenessCert) : LivResult` — the obligation kind decides between provenLiveness and provenBoundedProgress; unverified assumptions force conditionalProof.
- `livClassifyCounterexample (checked : Bool) (kind : LivCounterexampleKind) : LivResult` — a checked livelock witness establishes provenNonterminating; a checked fairness-violation witness provenFairNontermination; deadlock and starvation witnesses yield counterexampleFound.
- `livClassifyBoundedCert (c : BoundedVerifCert) : LivResult` — exhausted resources report resourceExhausted, otherwise boundExceeded.

## Algorithm

Certificate checkers are O(trace * model) through transition coverage: the covered-step table is validated against the declared model steps, every covered step is checked for measure decrease, and the bound, strategy, and kind claims are checked against the claim data. Counterexample checks are O(lasso * schedule); classification is O(1) per certificate. All functions are total.

## Invariants

1. A cycle in which some event is always enabled has an enabled event (`fairAllEnabled_exists_anyEnabled`), and strong cycle fairness implies weak cycle fairness (`fairCycleStrong_implies_weak`, `fairStrong_implies_weak`).
2. Ranking decrease yields bounded remaining steps on the countdown machine (`rankRemainingSteps_countdown`).
3. An accepted termination certificate certifies its step-decrease obligations (`checkTermCert_sound`).
4. Certificate checking is repeatable and deterministic (`checkTermCert_repeat`, `checkLivCounterexample_deterministic`).
5. The livelock counterexample is accepted for a livelock witness and rejected for a non-witness (`livCounterexample_livelock_witnesses`).

## Integration Points

Depends on: L0.Liveness (which imports L0.Basic). It consumes the execution traces, termination classes, ranking functions, fairness profiles, and temporal obligations through the signatures `livPathConnected (step : LivConfig → LivConfig → Bool) : List LivConfig → Bool`, `livLastConfig (cs : List LivConfig) : Option LivConfig`, `livCheckLivelock (step : LivConfig → LivConfig → Bool) (goal : LivConfig → Bool) (l : LivLasso) : Bool`, `livCheckStarvation (step : LivConfig → LivConfig → Bool) (goal eligible : LivConfig → Bool) (l : LivLasso) : Bool`, `fairStrongSatisfied (l : FairLasso) : Bool`, `rankMeasureDecrease (m : RankStructure) (old new : List Nat) : Bool`, `rankLookup (table : List (LivConfig × List Nat)) (fallback : List Nat) (c : LivConfig) : List Nat`, `rankStepsDecrease (m : RankStructure) (ρ : LivConfig → List Nat) (t : LivTrace) : Bool`, `livTraceReachesAccepted (t : LivTrace) : Bool`, `LivTrace.linked (t : LivTrace) : Bool`, `livEvalObligation (p : LivConfig → Bool) (t : LivTrace) : LivObligation → Bool`, `livHasUnverifiedAssumptions (claim : TermClaim) : Bool`. Depended on by: root module (L0.lean).

## Known Limitations

- Bound claims are checked against the finite covered trace; unbounded termination claims with unverified assumptions are classified accordingly rather than rejected.
- Certificates cover the declared model steps by explicit tables; the checker validates the tables, it does not synthesize them.
- The counterexample kinds model the three core witnesses (deadlock, starvation, livelock) and the fairness-violation witness of spec 15.4(b); the spec's fairness-violation kinds 15.4(a) and 15.4(c) (violating the fairness assumption itself, and existing only when the assumption is removed) are future work.
