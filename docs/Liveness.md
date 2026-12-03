# Liveness

## Abstract

The termination, progress, and liveness core model (design.md L0-FOUNDATION-028): execution traces with classified terminal outcomes, termination classes as data, ranking functions with step-decrease obligations and bounded-steps checking, progress levels with livelock and starvation detection, fairness profiles with weak, strong, and bounded schedule checks, and temporal obligations over finite traces. Inputs are the explicit step relations, traces, and lassos described below; outputs are the deterministic checkers, classifications, and theorems listed.

## Formal Definitions

- `LivConfig` — `structure LivConfig where label data : Nat`: one execution configuration; label 0 denotes a running configuration, labels 1..10 are terminal and classified by `LivConfig.terminal`.
- `LivTerminal` — `inductive LivTerminal | normalReturn | acceptedResult | declaredRejection | declaredException | declaredCancellation | fault | stuck | deadlock | resourceExhaustion | environmentTermination`: the explicit outcome class of a terminal configuration.
- `LivConfig.terminal (c : LivConfig) : Option LivTerminal` — `none` for the running configuration (label 0); each terminal label maps to its explicit outcome class.
- `LivTerminal.acceptable (o : LivTerminal) : Bool` — the default acceptable-completion set: declared outcomes count; faults, stuck states, deadlocks, resource exhaustion, and environmental termination do not.
- `LivTrace` — `structure LivTrace where start : LivConfig, steps : List LivStep`; `LivTrace.linked (t : LivTrace) : Bool` requires every step to continue from the previous configuration.
- `livTraceMaximal (t : LivTrace) : Bool` / `livTraceReachesAccepted (t : LivTrace) : Bool` — maximality ends in a terminal configuration; accepted termination ends in a terminal configuration whose outcome is acceptable.
- `FairKind` — `inductive FairKind | unrestricted | weakFairness | strongFairness | boundedFairness | probabilisticFairness | customVerifiedConstraint`: the fairness kinds; custom constraints require an explicit formal definition, none is introduced silently (028-I3).
- `FairLasso` — `structure FairLasso where stem cycle : List FairEvent`: a schedule lasso representing the infinite schedule u · v^ω; `FairLasso.ok` requires a nonempty cycle.
- `FairProfile` — `structure FairProfile where ident model : String, kind : FairKind, fairActions enabledness : List String, schedulerAssumptions : List String, environmentalAssumptions : List (String × Bool), evidence : String, exemptions : List String, quantitativeBound : Option Nat`: the fairness profile record with the evidence field of spec 9.5.
- `fairCheckSchedule (p : FairProfile) (l : FairLasso) : Bool` — the lasso schedule must satisfy the declared kind; bounded fairness additionally requires the quantitative opportunity bound; probabilistic and custom kinds are reported unsupported from a deterministic lasso.
- `TermClaim` — `inductive TermClaim | mayTerminate (witness : LivTrace) | mustTerminate | mustTerminateUnder (assumptions : List (String × Bool)) | fairMustTerminate (profile : FairProfile) | almostSurelyTerminates (numerator denominator : Nat) | terminatesWithin (bound : Nat) | strategicTerminate (strategy : TermStrategy) | noTerminationRequirement`: termination classes as data, deliberately not interchangeable (028-I2).
- `RankStructure` — `inductive RankStructure | natRanking | lexicographic (width : Nat) | multisetRanking | ordinalRanking | sizeChangeGraph (calls : Nat) | phaseBased (phases : Nat)`: the recognized ranking structures, each backed by a checked well-foundedness argument (028-I6).
- `rankMeasureDecrease (m : RankStructure) (old new : List Nat) : Bool` — measure comparison per declared structure; the step-decrease obligation is `rankStepsDecrease (m : RankStructure) (ρ : LivConfig → List Nat) (t : LivTrace) : Bool`.
- `rankRemainingSteps (ρ : LivConfig → Nat) (c : LivConfig) : List LivStep → Option Nat` — bounded-steps checker: every step must strictly decrease the rank and the walk must end terminal; `none` reports a failed obligation or nonterminal end.
- `LivLasso` — `structure LivLasso where stem cycle : List LivConfig`; `livCheckLivelock (step : LivConfig → LivConfig → Bool) (goal : LivConfig → Bool) (l : LivLasso) : Bool` and `livCheckStarvation (step) (goal eligible : LivConfig → Bool) (l : LivLasso) : Bool` check witness lassos.
- `LivObligation` — `inductive LivObligation | safety | liveness | boundedLiveness (bound : Nat) | next | until (q : Bool) | release (q : Bool)`: safety demands the predicate always (G), liveness eventually (F), bounded within the bound, next at the next configuration (X), until and release with the second predicate flag (U, R).
- `livEvalObligation (p : LivConfig → Bool) (t : LivTrace) : LivObligation → Bool` — deterministic finite-trace evaluation; a liveness failure on a finite trace is only a bounded failure (028-I5).

## Algorithm

Checkers take the step relation and goal predicates as parameters. `rankRemainingSteps` is O(steps); fairness checks are O(schedule); livelock and starvation checks are O(trace^2) over explicit paths; `livTraceFinal`/`livTraceMaximal` are O(steps); ranking decrease checks are O(steps * measures). All functions are total over finite traces; infinite executions are represented by lasso witnesses.

## Invariants

1. Traces link step-to-step from their start (`livStepsLinkedFrom`), and the final configuration is the last step destination.
2. A valid schedule lasso has a nonempty cycle (`FairLasso.ok_ne`).
3. Every fairness profile implies the checks it licenses (`fairKindImplies`); weak and strong cycle checks are computed from enabled/taken rounds.
4. Ranking measure vectors decrease per the declared structure on every covered step (`rankStepsDecrease`), and decrease bounds the remaining steps (`rankRemainingSteps`).
5. Livelock detection requires a nonterminal, connected, non-progressing cycle (`livCheckLivelock`); starvation detection requires progress for others while the goal is never reached (`livCheckStarvation`).
6. Temporal obligations (safety G, liveness F, bounded, next X, until U, release R) evaluate deterministically over finite traces (`livEvalObligation`).

## Integration Points

Depends on: L0.Basic. Depended on by: L0.LivenessCheck, root module (L0.lean).

Cross-module API consumed by L0.LivenessCheck: `LivTrace.linked (t : LivTrace) : Bool`, `livTraceReachesAccepted (t : LivTrace) : Bool`, `livPathConnected (step : LivConfig → LivConfig → Bool) : List LivConfig → Bool`, `livLastConfig (cs : List LivConfig) : Option LivConfig`, `livCheckLivelock (step : LivConfig → LivConfig → Bool) (goal : LivConfig → Bool) (l : LivLasso) : Bool`, `livCheckStarvation (step : LivConfig → LivConfig → Bool) (goal eligible : LivConfig → Bool) (l : LivLasso) : Bool`, `fairStrongSatisfied (l : FairLasso) : Bool`, `rankMeasureDecrease (m : RankStructure) (old new : List Nat) : Bool`, `rankLookup (table : List (LivConfig × List Nat)) (fallback : List Nat) (c : LivConfig) : List Nat`, `rankStepsDecrease (m : RankStructure) (ρ : LivConfig → List Nat) (t : LivTrace) : Bool`, `livEvalObligation (p : LivConfig → Bool) (t : LivTrace) : LivObligation → Bool`, `livHasUnverifiedAssumptions (claim : TermClaim) : Bool`.

## Known Limitations

- Infinite executions are represented by lasso witnesses (finite prefix plus repeating cycle); general infinite traces are not modeled at 0.1.
- Progress and livelock checks are witness-based over explicit finite paths; exhaustive unbounded search is the certificate layer's bounded work (see L0.LivenessCheck).
- Probabilistic and custom-verified fairness kinds are carried as data; `fairCheckSchedule` cannot decide them from a deterministic lasso and reports them unsupported rather than silently accepting them.
- The until and release operators carry the second predicate as a Bool flag evaluated alongside the primary predicate; nested temporal formulas are future work.
