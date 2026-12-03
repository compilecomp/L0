# Concurrency

## Abstract

The concurrency semantics, memory-model profiles, and race verification model (design.md L0-FOUNDATION-029): execution agents over a shared event log, the event record with the spec's event kinds (reads, writes, atomic and read-modify-write accesses, fences, lock acquire/release, thread start/terminate, memory allocate/free, fork/join, sync send/receive), the ordering relations (program order, synchronizes-with including lock handoffs, happens-before as a computed transitive closure, read-from), memory-order profiles as data, the data-race predicate and checker, the wait-for graph with fuel-bounded deadlock cycle detection, deterministic interleaving scheduling, and counterexample records. Inputs are the modeled event logs and profile records; outputs are the deterministic ordering checks, race verdicts with witnesses, wait-for analyses, and counterexample records.

## Formal Definitions

- `ConcAgentId` — `structure ConcAgentId where id : Nat`: an execution agent identity (thread, task, or process index).
- `ConcEventKind` — `inductive ConcEventKind | read | write | atomic | atomicRMW | fence | lockAcquire | lockRelease | threadStart | threadTerminate | memAllocate | memFree | fork | join | syncSend | syncRecv`: the spec's event-kind list.
- `ConcEvent` — `structure ConcEvent where kind : ConcEventKind, agent : ConcAgentId, loc value seq : Nat`: one event with its global sequence number in the shared log; `ConcLog` is `abbrev ConcLog := List ConcEvent` and `ConcProgram` — `structure ConcProgram where agents : List ConcAgentId, log : ConcLog`.
- `concLogOk (log : ConcLog) : Bool` — log well-formedness: every event's sequence number equals its log position.
- `concPo (log : ConcLog) (i j : Nat) : Bool` — program order: same agent, earlier position; `concSw (log : ConcLog) (i j : Nat) : Bool` — synchronizes-with: a sync send pairs with a later sync receive of the same location by a different agent, and a lock release pairs with a later lock acquire of the same lock by a different agent (mutex handoff).
- `concHb (log : ConcLog) (i j : Nat) : Bool` — happens-before: the transitive closure of program order plus sync pairs, computed by bounded repeated composition over log positions; `concReadFrom (log : ConcLog) (i : Nat) : Option Nat` — the latest earlier writing event (write, atomic, or atomicRMW) to the same location, `none` meaning the initial value.
- `ConcModelProfile` — `structure ConcModelProfile where name : String, version : Nat, logTotallyOrders : Bool, atomicRfSync : Bool`: the memory-model profile record consulted by the checks; `concProfileSequential`, `concProfileAcquireRelease`, and `concProfileRelaxed` are the registered profiles.
- `concHbP (log : ConcLog) (p : ConcModelProfile) (i j : Nat) : Bool` — profile-aware happens-before (when the profile syncs atomic observations, an atomic read-from edge adds a synchronizes-with edge); `concOrdered (log : ConcLog) (p : ConcModelProfile) (i j : Nat) : Bool` — whether the profile orders the positions in either direction.
- `concConflict (e1 e2 : ConcEvent) : Bool` — same location with at least one plain write; two atomic accesses alone do not conflict (spec 8.1). `concRaceAt (log : ConcLog) (p : ConcModelProfile) (i j : Nat) : Bool` — conflicting accesses of different agents, unordered in both directions under the profile.
- `ConcRaceWitness` — `structure ConcRaceWitness where posA posB : Nat, eventA eventB : ConcEvent`: the race witness with its conflicting positions and events.
- `ConcRaceVerdict` — `inductive ConcRaceVerdict | provenRaceFree | dataRaceConfirmed : List ConcRaceWitness → ConcRaceVerdict | potentialRace : List ConcRaceWitness → ConcRaceVerdict | mmViolation | atomicityViolation | linearizabilityViolation | mutualExclusionViolation | boundedConditional | resourceExhausted | unsupported | invalidModel`: the race-analysis verdict aligned with the spec's status table; the constructors the checker produces carry their evidence, and the remaining statuses are representable for downstream classification, produced only when a check justifies them.
- `concCheckRaces (log : ConcLog) (p : ConcModelProfile) : ConcRaceVerdict` — race-free when no unordered conflicting cross-agent pair exists under the profile; otherwise confirmed with witnesses.
- `ConcCounterexample` — `structure ConcCounterexample where profile : ConcModelProfile, trace : ConcLog, witnesses : List ConcRaceWitness`; `concAnalyze (log : ConcLog) (p : ConcModelProfile) : ConcRaceVerdict × Option ConcCounterexample` — the full race analysis.
- `ConcWaitFor` — `structure ConcWaitFor where waiter holder : Nat`: one wait-for edge; `waitForGraph (log : ConcLog) : List ConcWaitFor` — every lock-acquire event of a lock currently held by a different agent contributes one edge (via `concLockHolder (log : ConcLog) (loc i : Nat) : Option Nat`); a graph cycle indicates a potential deadlock and does not by itself prove reachability of the blocking state.
- `concHasWaitCycle (edges : List ConcWaitFor) (fuel : Nat) : Bool` — fuel-bounded deadlock-cycle detection over the wait-for graph; exhausting the fuel is not proof of acyclicity, and the bound is declared by the caller.
- `SchedState` — `structure SchedState where log : ConcLog, ready : List ConcAgentId`; `schedPick (ready : List ConcAgentId) : Option ConcAgentId` picks the least ready agent; `schedStep (st : SchedState) (next : ConcEvent) : SchedState × Option ConcAgentId` appends the event with the next sequence number.

## Algorithm

Happens-before (`concHb`/`concHbP`) is the transitive closure of program order plus synchronizes-with edges, computed by bounded repeated relation composition over log positions (log-length rounds reach the fixpoint since paths over n positions have at most n - 1 edges); a full materialization is O(n^4) total, not memoized. `concRacePairs` is O(n^2) pair checks, each recomputing happens-before. `concReadFrom` is O(n) per call. `waitForGraph` is O(n^2) over lock events. `concHasWaitCycle` is O(edges * fuel). `schedPick` and `schedStep` are O(ready).

## Invariants

1. Program order is contained in happens-before under every profile (`concPo_hb`).
2. Happens-before composes over the representative message-passing execution (example-checked: e0 to e2 and e3).
3. Under the sequential profile the ordering check preserves program order on every log (`concOrdered_sequential_po`).
4. A synchronized (message-passing) execution is race-free under every profile (`concLogMsg_raceFree`).
5. The memory model is material: the flag-publication log is race-free under acquire-release and carries its one data race under relaxed; two atomic accesses alone do not conflict, so the atomic pair is not a race (`concLogFlag_profiles`).
6. Race analysis is deterministic (`concAnalyze_det`) and the scheduler is deterministic (`schedStep_det`).
7. The scheduler picks the least ready agent and appends events with the next sequence number, keeping the log well-formed (example-checked).
8. A lock handoff orders the two agents: the release by one agent and the later acquire of the same lock by another add a synchronizes-with edge, so the handoff execution is race-free under every profile (`concLogHandoff_raceFree`).
9. Wait-for cycle detection is fuel-bounded and honest: the crossed wait builds the cycle 0 → 1 → 0 and is detected within the fuel bound, fuel 1 cannot see the two-edge cycle, and the acyclic chain passes (`concHasWaitCycle`, example-checked); a detected cycle is a potential-deadlock witness, not a reachability proof.

## Integration Points

Depends on: L0.Basic. Depended on by: root module (L0.lean).

Cross-module API: `concCheckRaces (log : ConcLog) (p : ConcModelProfile) : ConcRaceVerdict`, `concAnalyze (log : ConcLog) (p : ConcModelProfile) : ConcRaceVerdict × Option ConcCounterexample`, `concRacePairs (log : ConcLog) (p : ConcModelProfile) : List ConcRaceWitness`, `waitForGraph (log : ConcLog) : List ConcWaitFor`, `concHasWaitCycle (edges : List ConcWaitFor) (fuel : Nat) : Bool`, `concHbP (log : ConcLog) (p : ConcModelProfile) (i j : Nat) : Bool`, `concOrdered (log : ConcLog) (p : ConcModelProfile) (i j : Nat) : Bool`, `schedStep (st : SchedState) (next : ConcEvent) : SchedState × Option ConcAgentId`.

## Known Limitations

- Happens-before is computed by bounded repeated composition (log-length rounds) rather than a memoized fixpoint; the stated cost is the honest non-memoized bound.
- The model checks finite shared event logs; unbounded concurrent executions are represented by their finite logs.
- Atomicity is modeled at the event level (plain versus atomic kinds); intra-instruction reordering profiles beyond release/acquire synchronization are not modeled at 0.1.
- The checker produces the two core verdicts of spec 19 (proven race-free, data race confirmed); the remaining `ConcRaceVerdict` statuses (potential race, memory-model consistency, atomicity, linearizability, mutual exclusion, and the other verification statuses) are representable for downstream classification and are produced only when a check justifies them. Modification order, coherence, and relation consistency (spec 4.5-4.7, invariant 029-I3) and lifetime races (spec 9, invariant 029-I7) are future work.
- Wait-for cycle detection is a potential-deadlock witness over the wait-for relation; reachability of the blocking state is not proven, and deeper analyses (blocked-forever proofs) are future work.
