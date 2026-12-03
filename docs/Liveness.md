# Liveness

## Abstract

The termination, progress, and liveness core model (design.md L0-FOUNDATION-028): execution traces with classified terminal outcomes, termination classes as data, ranking functions with step-decrease obligations and bounded-steps checking, progress levels with livelock and starvation detection, fairness profiles with weak, strong, and bounded schedule checks, and temporal obligations over finite traces. Inputs are the explicit step relations, traces, and lassos described below; outputs are the deterministic checkers, classifications, and theorems listed.

## Formal Definitions

- `LivConfig`, `LivTerminal`, `LivConfig.terminal`, `LivTerminal.acceptable`, `LivStepKind`, `LivStep`, `LivTrace`, `livStepsLinkedFrom`, `LivTrace.linked`, `livTraceFinal`, `livTraceMaximal`, `livTraceReachesAccepted`
- `FairKind`, `FairEvent`, `FairLasso`, `FairLasso.ok`, `FairLasso.ok_ne`, `fairCycleWeakOk`, `fairCycleStrongOk`, `fairWeakSatisfied`, `fairStrongSatisfied`, `fairMaxEnabledRunAux`, `fairMaxEnabledRun`, `fairBoundedSatisfied`, `FairProfile`, `fairKindImplies`, `fairCheckSchedule`
- `TermStrategy`, `TermClaim`, `livHasUnverifiedAssumptions`
- `RankStructure`, `livLexLess`, `rankMeasureDecrease`, `rankLookup`, `rankStepsDecrease`, `rankRemainingSteps`
- `LivProgressLevel`, `livProgressCount`, `livPathConnected`, `livLastConfig`, `LivLasso`, `LivLasso.ok`, `livCycleConnected`, `livCheckLivelock`, `livCheckStarvation`, `livDetectLivelock`
- `FairProfile` carries the evidence field of spec 9.5
- `LivObligation` (safety, liveness, bounded liveness, next, until, release), `livEvalObligation`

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

Depends on: L0.Basic. Depended on by: L0.LivenessCheck, root module.

## Known Limitations

- Infinite executions are represented by lasso witnesses (finite prefix plus repeating cycle); general infinite traces are not modeled at 0.1.
- Progress and livelock checks are witness-based over explicit finite paths; exhaustive unbounded search is the certificate layer's bounded work (see L0.LivenessCheck).
- Probabilistic and custom-verified fairness kinds are carried as data; their satisfaction checks reduce to the schedule checks above.
- The until and release operators carry the second predicate as a Bool flag evaluated alongside the primary predicate; nested temporal formulas are future work.
