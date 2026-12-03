# Concurrency

## Abstract

The concurrency semantics, memory-model profiles, and race verification model (design.md L0-FOUNDATION-029): execution agents over a shared event log, the ordering relations (program order, synchronizes-with, happens-before as a computed transitive closure, read-from), memory-order profiles as data, the data-race predicate and checker, deterministic interleaving scheduling, and counterexample records. Inputs are the modeled event logs and profile records; outputs are the deterministic ordering checks, race verdicts with witnesses, and counterexample records.

## Formal Definitions

- `ConcAgentId`
- `ConcEventKind`
- `ConcEvent`
- `ConcLog`
- `ConcProgram`
- `concGet`
- `concLogOk`
- `concEv`
- `concPo`
- `concSw`
- `concStep`
- `concGrow`
- `concClosureAux`
- `concHb`
- `concReadFrom`
- `ConcModelProfile`
- `concProfileSequential`
- `concProfileAcquireRelease`
- `concProfileRelaxed`
- `concStepP`
- `concHbP`
- `concOrdered`
- `concConflict`
- `concRaceAt`
- `ConcRaceWitness`
- `concRacePairs`
- `ConcRaceVerdict`
- `concCheckRaces`
- `ConcCounterexample`
- `concAnalyze`
- `SchedState`
- `schedPick`
- `schedStep`
- `concProgMsg`, `concLogMsg`, `concProgFlag`, `concLogFlag`

## Algorithm

Happens-before is the transitive closure of program order plus synchronizes-with edges, computed by bounded repeated relation composition over log positions (log-length rounds reach the fixpoint since paths over n positions have at most n - 1 edges); a full materialization is O(n^4) total, not memoized. `concRacePairs` is O(n^2) pair checks, each recomputing happens-before. `concReadFrom` is O(n) per call. `schedPick` and `schedStep` are O(ready).

## Invariants

1. Program order is contained in happens-before under every profile (`concPo_hb`).
2. Happens-before composes over the representative message-passing execution (example-checked: e0 to e2 and e3).
3. Under the sequential profile the ordering check preserves program order on every log (`concOrdered_sequential_po`).
4. A synchronized (message-passing) execution is race-free under every profile (`concLogMsg_raceFree`).
5. The memory model is material: the flag-publication log is race-free under acquire-release and carries its one data race under relaxed; two atomic accesses alone do not conflict, so the atomic pair is not a race (`concLogFlag_profiles`).
6. Race analysis is deterministic (`concAnalyze_det`) and the scheduler is deterministic (`schedStep_det`).
7. The scheduler picks the least ready agent and appends events with the next sequence number, keeping the log well-formed (example-checked).

## Integration Points

Depends on: L0.Basic. Depended on by: root module.

## Known Limitations

- Happens-before is computed by bounded repeated composition (log-length rounds) rather than a memoized fixpoint; the stated cost is the honest non-memoized bound.
- The model checks finite shared event logs; unbounded concurrent executions are represented by their finite logs.
- Atomicity is modeled at the event level (plain versus atomic kinds); intra-instruction reordering profiles beyond release/acquire synchronization are not modeled at 0.1.
- The verdict layer implements the two core verdicts of spec 19 (proven race-free, data race confirmed); the remaining status-table distinctions (potential versus definite races, memory-model consistency, atomicity, linearizability, and the other verification statuses) are not modeled, and modification order, coherence, and relation consistency (spec 4.5-4.7, invariant 029-I3) and lifetime races (spec 9, invariant 029-I7) are future work.
