# LivenessCheck

## Abstract

The liveness certificate and verdict layer (design.md L0-FOUNDATION-028): counterexample records (deadlock, starvation, livelock, fairness violation) with checking, termination, liveness, and bounded-verification certificates with deterministic checking, the result classification of outcomes, and representative case studies with proofs. Inputs are explicit certificates, traces, and lassos over the core model of L0.Liveness; outputs are deterministic acceptance verdicts, counterexample validation, and result classifications.

## Formal Definitions

- `LivCounterexampleKind`, `LivCounterexample`, `checkLivCounterexample`
- `TermCert`, `livTraceCovered`, `livClaimBoundOk`, `livClaimStrategyOk`, `livClaimKindOk`, `checkTermCert`
- `LivenessCert`, `checkLivenessCert`
- `BoundKind`, `BoundedVerifCert`, `checkBoundedVerifCert`
- `LivResult` (including `provenObstructionFree` for the spec 8.5 progress guarantee), `livClassifyTermCert`, `livClassifyLivenessCert`, `livClassifyCounterexample`, `livClassifyBoundedCert`
- Case studies: `livPingStep`, `fairAllEnabled_exists_anyEnabled`, `fairCycleStrong_implies_weak`, `fairStrong_implies_weak`, `livCountdownWork`, `livCountdownTrace`, `rankRemainingSteps_countdown`, `livCountdownModel`, `livCountdownRankTable`, `livCountdownCert`, `checkTermCert_sound`, `checkTermCert_repeat`, `checkLivCounterexample_deterministic`, `livCounterexample_livelock_witnesses`

## Algorithm

Certificate checkers are O(trace * model) through transition coverage: the covered-step table is validated against the declared model steps, every covered step is checked for measure decrease, and the bound, strategy, and kind claims are checked against the claim data. Counterexample checks are O(lasso * schedule); classification is O(1) per certificate. All functions are total.

## Invariants

1. A cycle in which some event is always enabled has an enabled event (`fairAllEnabled_exists_anyEnabled`), and strong cycle fairness implies weak cycle fairness (`fairCycleStrong_implies_weak`, `fairStrong_implies_weak`).
2. Ranking decrease yields bounded remaining steps on the countdown machine (`rankRemainingSteps_countdown`).
3. An accepted termination certificate certifies its step-decrease obligations (`checkTermCert_sound`).
4. Certificate checking is repeatable and deterministic (`checkTermCert_repeat`, `checkLivCounterexample_deterministic`).
5. The livelock counterexample is accepted for a livelock witness and rejected for a non-witness (`livCounterexample_livelock_witnesses`).

## Integration Points

Depends on: L0.Liveness (which imports L0.Basic): traces, termination classes, ranking functions, fairness profiles, temporal obligations. Depended on by: root module.

## Known Limitations

- Bound claims are checked against the finite covered trace; unbounded termination claims with unverified assumptions are classified accordingly rather than rejected.
- Certificates cover the declared model steps by explicit tables; the checker validates the tables, it does not synthesize them.
- The counterexample kinds model the three core witnesses (deadlock, starvation, livelock) and the fairness-violation witness of spec 15.4(b); the spec's fairness-violation kinds 15.4(a) and 15.4(c) (violating the fairness assumption itself, and existing only when the assumption is removed) are future work.
