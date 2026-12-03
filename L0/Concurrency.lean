/- CEP:FILE: L0/Concurrency.lean
CEP:WHAT: The L0 concurrency semantics, memory-model profiles, and race
  verification model (L0-FOUNDATION-029): execution agents over a shared
  event log with the spec's event kinds, ordering relations (program order,
  synchronizes-with, computed happens-before, read-from), memory-order
  profiles, per-location modification orders with coherence, the race
  checker, event-level memory-violation scans, ownership and capability
  transfer, conflict serializability, wait-for deadlock detection,
  deterministic scheduling, and counterexamples.
CEP:WHY: design.md L0-FOUNDATION-029 requires that concurrent programs be
  verified against explicit ordering relations and an explicit memory
  model: races are conflicting cross-agent accesses not ordered by
  happens-before; no sequential-consistency assumption is implicit.
CEP:CLASS: CC
CEP:STATUS: complete
CEP:FAILURE: Total functions; checkers return explicit verdict and
  counterexample records; no panics.
CEP:ASSUMES: Lean 4 core only; a total model over finite event logs;
  happens-before is bounded repeated composition; cycle checks fuel-bounded.
CEP:COST: concHb/concHbP run at most n rounds of relation composition over
  n log events (a full materialization is O(n^3) per round, not memoized);
  concRacePairs is O(n^2) pair checks, each recomputing happens-before;
  concReadFrom is O(n); waitForGraph is O(n^2); concHasWaitCycle is
  O(edges * fuel); schedPick and schedStep are O(ready).
CEP:EVIDENCE: design.md L0-FOUNDATION-029 sections 3 (event kinds), 4
  (ordering, 4.5 modification order, 4.6 coherence), 5 (profiles), 7
  (locks), 8 (races), 9 (other memory violations), 10.1-10.2 (ownership,
  capability transfer), 11.3 (serializability), 12 (wait-for graphs and
  deadlock), 17 (counterexamples), 19 (result classification);
  invariants 029-I1..029-I12; module theorems and examples.
-/

import L0.Basic

namespace L0

/-! ## Execution agents and events (029-I1) -/

/-- An execution agent identity: a thread, task, or process index. -/
structure ConcAgentId where
  id : Nat
deriving DecidableEq, Repr

/-- The kind of a concurrency event, toward the spec's event-kind list
(spec 3): plain reads and writes, atomic accesses and atomic
read-modify-writes, fences, lock acquire and release, thread start and
terminate, memory allocate and free, fork and join, and synchronous
send and receive. -/
inductive ConcEventKind where
  | read
  | write
  | atomic
  | atomicRMW
  | fence
  | lockAcquire
  | lockRelease
  | threadStart
  | threadTerminate
  | memAllocate
  | memFree
  | fork
  | join
  | syncSend
  | syncRecv
deriving DecidableEq, Repr

/-- One concurrency event: its kind, agent, location, value, and global
sequence number in the shared log. -/
structure ConcEvent where
  kind : ConcEventKind
  agent : ConcAgentId
  loc : Nat
  value : Nat
  seq : Nat
deriving DecidableEq, Repr

/-- The shared event log: the modeled global execution. -/
abbrev ConcLog := List ConcEvent

/-- A concurrent program fragment: its execution agents and the shared log
of its modeled execution. -/
structure ConcProgram where
  agents : List ConcAgentId
  log : ConcLog
deriving DecidableEq, Repr

/-- Total event lookup: the event at position `i`, or a canonical default
event when `i` is outside the log. All checkers scan positions inside the
log, so the default never affects a verdict. -/
def concGet (log : ConcLog) (i : Nat) : ConcEvent :=
  match log[i]? with
  | some e => e
  | none => { kind := .read, agent := { id := 0 }, loc := 0, value := 0, seq := 0 }

/-- Log well-formedness: every event's sequence number equals its position
in the log (global sequential numbering). -/
def concLogOk (log : ConcLog) : Bool :=
  (List.range log.length).all (fun i => (concGet log i).seq == i)

/-- Event shorthand for representative executions: kind, agent id,
location, value, sequence number. -/
def concEv (k : ConcEventKind) (a l v s : Nat) : ConcEvent :=
  { kind := k, agent := { id := a }, loc := l, value := v, seq := s }

/-! ## Event ordering relations (029-I3) -/

/-- Program order: positions of the same agent, earlier in the log. -/
def concPo (log : ConcLog) (i j : Nat) : Bool :=
  (concGet log i).agent == (concGet log j).agent && decide (i < j)

/-- Synchronizes-with (spec 4.2, 7.1): a sync send at `i` pairs with a later
sync receive at `j` of the same location by a different agent, and a lock
release at `i` pairs with a later lock acquire at `j` of the same lock by a
different agent (a mutex handoff orders the two agents). -/
def concSw (log : ConcLog) (i j : Nat) : Bool :=
  decide (i < j)
    && ((concGet log i).kind == .syncSend && (concGet log j).kind == .syncRecv
        || (concGet log i).kind == .lockRelease && (concGet log j).kind == .lockAcquire)
    && (concGet log i).loc == (concGet log j).loc
    && ((concGet log i).agent != (concGet log j).agent)

/-- Direct happens-before edges: program order plus synchronizes-with. -/
def concStep (log : ConcLog) (i j : Nat) : Bool :=
  concPo log i j || concSw log i j

/-- One closure round: the relation `r` extended by one composition with
`step` over the log's positions. -/
def concGrow (log : ConcLog) (step : Nat → Nat → Bool) (r : Nat → Nat → Bool) :
    Nat → Nat → Bool :=
  fun i j => r i j || (List.range log.length).any (fun k => r i k && step k j)

/-- Transitive closure by bounded repeated composition: relates positions
connected by at most `k + 1` steps. Log-length rounds reach the fixpoint
because paths over `n` positions have at most `n - 1` edges. -/
def concClosureAux (log : ConcLog) (step : Nat → Nat → Bool) :
    Nat → (Nat → Nat → Bool)
  | 0 => step
  | k + 1 => concGrow log step (concClosureAux log step k)

/-- Happens-before: the transitive closure of the direct edges (program
order plus sync pairs), computed as a total function over the finite log. -/
def concHb (log : ConcLog) (i j : Nat) : Bool :=
  concClosureAux log (concStep log) log.length i j

/-- Whether an event writes its location for read-from purposes: plain
writes, atomic accesses, and atomic read-modify-writes all produce values
later reads may observe. -/
def concIsWrite (e : ConcEvent) : Bool :=
  e.kind == .write || e.kind == .atomic || e.kind == .atomicRMW

/-- Read-from (spec 4.4): for the reading event at `i` — a plain read, an
atomic access, or an atomic read-modify-write — the latest earlier
writing event (write, atomic, or atomic read-modify-write) to the same
location; `none` means the initial value is observed. -/
def concReadFrom (log : ConcLog) (i : Nat) : Option Nat :=
  let e := concGet log i
  if e.kind == .read || e.kind == .atomic || e.kind == .atomicRMW then
    ((List.range i).filter (fun j =>
      concIsWrite (concGet log j) && (concGet log j).loc == e.loc)).getLast?
  else none

/-! ## Memory-order profiles (029-I2, 029-I4) -/

/-- The memory-model profile record: identity, version, and the ordering
facts the checks consult — whether the profile's semantics treat the
shared log as a global total order, and whether atomic read-from
observations create synchronizes-with edges (release/acquire). -/
structure ConcModelProfile where
  name : String
  version : Nat
  logTotallyOrders : Bool
  atomicRfSync : Bool
deriving DecidableEq, Repr

/-- The sequential profile: the log's order is a global order, and atomic
observations synchronize. -/
def concProfileSequential : ConcModelProfile :=
  { name := "sequential", version := 1, logTotallyOrders := true, atomicRfSync := true }

/-- The acquire-release profile: sync pairs and atomic release/acquire
observations order accesses; no global order is assumed. -/
def concProfileAcquireRelease : ConcModelProfile :=
  { name := "acquire-release", version := 1, logTotallyOrders := false, atomicRfSync := true }

/-- The relaxed profile: only program order and explicit sync pairs order
accesses; atomic observations do not. -/
def concProfileRelaxed : ConcModelProfile :=
  { name := "relaxed", version := 1, logTotallyOrders := false, atomicRfSync := false }

/-- Profile-consulting direct edges: program order and sync pairs always
apply; when the profile syncs atomic observations, an atomic event at `j`
that reads from an atomic event at `i` of the same location adds a
synchronizes-with edge. -/
def concStepP (log : ConcLog) (p : ConcModelProfile) (i j : Nat) : Bool :=
  concStep log i j
    || (p.atomicRfSync
        && (concGet log i).kind == .atomic
        && (concGet log j).kind == .atomic
        && (concGet log i).loc == (concGet log j).loc
        && decide (concReadFrom log j = some i))

/-- Profile-aware happens-before: the closure of the profile's edges. -/
def concHbP (log : ConcLog) (p : ConcModelProfile) (i j : Nat) : Bool :=
  concClosureAux log (concStepP log p) log.length i j

/-- Whether the profile orders positions `i` and `j` in either direction:
the sequential profile orders every distinct pair by the log's global
order; the other profiles order exactly when happens-before does. -/
def concOrdered (log : ConcLog) (p : ConcModelProfile) (i j : Nat) : Bool :=
  match p.logTotallyOrders with
  | true => decide (i ≠ j)
  | false => concHbP log p i j || concHbP log p j i

/-! ## Data races and race verification (029-I5) -/

/-- Conflict: same location with at least one write (spec 8.1, 8.3): a
plain write conflicts with any access to the same location; two atomic
accesses alone do not conflict (spec 8.1, at least one non-atomic). -/
def concConflict (e1 e2 : ConcEvent) : Bool :=
  e1.loc == e2.loc
    && (e1.kind == .write || e2.kind == .write)

/-- The race predicate on log positions: conflicting accesses of different
agents, unordered in both directions under the profile's ordering rules. -/
def concRaceAt (log : ConcLog) (p : ConcModelProfile) (i j : Nat) : Bool :=
  decide (i ≠ j)
    && concConflict (concGet log i) (concGet log j)
    && ((concGet log i).agent != (concGet log j).agent)
    && !(concOrdered log p i j)

/-- A race witness: the conflicting positions and events. -/
structure ConcRaceWitness where
  posA : Nat
  posB : Nat
  eventA : ConcEvent
  eventB : ConcEvent
deriving DecidableEq, Repr

/-- The race pairs of the log under the profile: every unordered
conflicting cross-agent pair, in canonical position order. -/
def concRacePairs (log : ConcLog) (p : ConcModelProfile) : List ConcRaceWitness :=
  (List.range log.length).flatMap (fun i =>
    (List.range log.length).filterMap (fun j =>
      if decide (i < j) && concRaceAt log p i j then
        some { posA := i, posB := j, eventA := concGet log i, eventB := concGet log j }
      else none))

/-- The race-analysis verdict (spec 19), aligned with the spec's status
table: the constructors the checker produces carry their evidence; the
remaining statuses are representable for downstream classification and are
only produced when a check justifies them. -/
inductive ConcRaceVerdict where
  | provenRaceFree
  | dataRaceConfirmed : List ConcRaceWitness → ConcRaceVerdict
  | potentialRace : List ConcRaceWitness → ConcRaceVerdict
  | mmViolation
  | atomicityViolation
  | linearizabilityViolation
  | mutualExclusionViolation
  | boundedConditional
  | resourceExhausted
  | unsupported
  | invalidModel
deriving DecidableEq, Repr

/-- The race checker: race-free when no unordered conflicting cross-agent
pair exists under the profile; otherwise confirmed with witnesses. -/
def concCheckRaces (log : ConcLog) (p : ConcModelProfile) : ConcRaceVerdict :=
  match concRacePairs log p with
  | [] => .provenRaceFree
  | ws => .dataRaceConfirmed ws

/-! ## Counterexample records (design section 17) -/

/-- A concurrency counterexample: the memory-model profile under which the
violation is permitted, the violating event trace, and the race witnesses
with their ordering analysis. -/
structure ConcCounterexample where
  profile : ConcModelProfile
  trace : ConcLog
  witnesses : List ConcRaceWitness
deriving DecidableEq, Repr

/-- The full race analysis: the verdict plus a counterexample record when
a race is confirmed. -/
def concAnalyze (log : ConcLog) (p : ConcModelProfile) :
    ConcRaceVerdict × Option ConcCounterexample :=
  match concRacePairs log p with
  | [] => (.provenRaceFree, none)
  | ws => (.dataRaceConfirmed ws, some { profile := p, trace := log, witnesses := ws })

/-! ## Wait-for graphs and deadlock cycles (spec 12) -/

/-- One wait-for edge (spec 12): agent `waiter` is blocked waiting for agent
`holder`. -/
structure ConcWaitFor where
  waiter : Nat
  holder : Nat
deriving DecidableEq, Repr

/-- The holder of lock `loc` just before log position `i`, derived from the
latest acquire/release event at `loc` before `i`: `some a` when the latest
such event is an acquire by agent `a`, `none` when it is a release (lock
free) or when no lock event exists. A total function over the finite log. -/
def concLockHolder (log : ConcLog) (loc : Nat) (i : Nat) : Option Nat :=
  match ((List.range i).filter (fun j =>
      (concGet log j).loc == loc
        && ((concGet log j).kind == .lockAcquire
          || (concGet log j).kind == .lockRelease))).getLast? with
  | none => none
  | some j =>
    if (concGet log j).kind == .lockAcquire then some (concGet log j).agent.id
    else none

/-- The wait-for graph of a log (spec 12): every lock-acquire event of a
lock currently held by a different agent contributes one edge from the
acquiring agent to the holding agent. Edges record waiting relationships;
a graph cycle alone indicates a potential deadlock and does not by itself
prove reachability of the blocking state. -/
def waitForGraph (log : ConcLog) : List ConcWaitFor :=
  (List.range log.length).filterMap (fun i =>
    let e := concGet log i
    if e.kind == .lockAcquire then
      match concLockHolder log e.loc i with
      | some h => if h != e.agent.id then some { waiter := e.agent.id, holder := h }
                  else none
      | none => none
    else none)

/-- Fuel-bounded DFS over the wait-for edges from `cur` seeking a path back
to `start`; the fuel bounds the path length, so exhausting it is not proof
of acyclicity (spec 12: the bound is declared by the caller). -/
def concWaitDfs (edges : List ConcWaitFor) (start cur : Nat) : Nat → Bool
  | 0 => false
  | fuel + 1 =>
    edges.any (fun e =>
      e.waiter == cur && (e.holder == start || concWaitDfs edges start e.holder fuel))

/-- Deadlock-cycle detection over a wait-for graph (spec 12): `true` when
some agent's wait chain returns to it within the fuel bound. A detected
cycle is a potential-deadlock witness over the wait-for relation; the
result is fuel-bounded and says nothing beyond it. -/
def concHasWaitCycle (edges : List ConcWaitFor) (fuel : Nat) : Bool :=
  edges.any (fun e => concWaitDfs edges e.waiter e.waiter fuel)

/-! ## Deterministic interleaving semantics -/

/-- The interleaving scheduler state: the shared log built so far and the
explicit ready set of runnable agents. -/
structure SchedState where
  log : ConcLog
  ready : List ConcAgentId
deriving DecidableEq, Repr

/-- The deterministic scheduler choice: the least ready agent id; `none`
when no agent is ready. -/
def schedPick (ready : List ConcAgentId) : Option ConcAgentId :=
  ready.foldr (fun a acc =>
    match acc with
    | none => some a
    | some b => if a.id < b.id then some a else some b) none

/-- One deterministic interleaving step: the least ready agent emits the
next event, appended to the shared log with the next sequence number. When
no agent is ready the state is returned unchanged. -/
def schedStep (st : SchedState) (next : ConcEvent) : SchedState × Option ConcAgentId :=
  match schedPick st.ready with
  | none => (st, none)
  | some a =>
    ({ log := st.log ++ [{ next with agent := a, seq := st.log.length }],
       ready := st.ready }, some a)

/-! ## Representative executions -/

/-- The message-passing program: agent 0 writes the data location and then
signals; agent 1 receives and then reads the data location. -/
def concProgMsg : ConcProgram :=
  { agents := [{ id := 0 }, { id := 1 }],
    log := [ concEv .write 0 0 7 0
           , concEv .syncSend 0 1 1 1
           , concEv .syncRecv 1 1 1 2
           , concEv .read 1 0 7 3 ] }

/-- The log of the message-passing program. -/
def concLogMsg : ConcLog := concProgMsg.log

/-- The flag-publication program: agent 0 writes the data location and
then publishes an atomic flag; agent 1 loads the flag atomically and then
reads the data location. -/
def concProgFlag : ConcProgram :=
  { agents := [{ id := 0 }, { id := 1 }],
    log := [ concEv .write 0 0 7 0
           , concEv .atomic 0 1 1 1
           , concEv .atomic 1 1 1 2
           , concEv .read 1 0 7 3 ] }

/-- The log of the flag-publication program. -/
def concLogFlag : ConcLog := concProgFlag.log

/-! ## Properties -/

/-- Program order is contained in happens-before under every profile:
hb = (po ∪ sw)+ extends po. -/
theorem concPo_hb (log : ConcLog) (p : ConcModelProfile) (i j : Nat)
    (h : concPo log i j = true) : concHbP log p i j = true := by
  have hs : concStepP log p i j = true := by
    simp only [concStepP, concStep]
    rw [h]
    rfl
  have hcl : ∀ k, concClosureAux log (concStepP log p) k i j = true := by
    intro k
    induction k with
    | zero => exact hs
    | succ k ih =>
      simp only [concClosureAux, concGrow]
      rw [ih]
      rfl
  exact hcl log.length

/-- Happens-before is transitive on the representative execution: the
program-order edges e0→e1, e2→e3 and the sync edge e1→e2 compose, so hb
relates e0 to e2 and to e3. -/
example : concHb concLogMsg 0 1 = true ∧ concHb concLogMsg 1 2 = true
    ∧ concHb concLogMsg 0 2 = true ∧ concHb concLogMsg 0 3 = true := by
  decide

/-- Under the sequential profile the ordering check preserves program
order on every log: each program-ordered pair is ordered. -/
theorem concOrdered_sequential_po (log : ConcLog) (i j : Nat)
    (h : concPo log i j = true) : concOrdered log concProfileSequential i j = true := by
  have hij : i < j := by
    simp only [concPo] at h
    simp only [Bool.and_eq_true] at h
    exact of_decide_eq_true h.2
  show decide (i ≠ j) = true
  exact decide_eq_true (by omega)

/-- A synchronized (message-passing) execution is race-free under every
profile: the sync pair orders the conflicting data accesses. -/
theorem concLogMsg_raceFree (p : ConcModelProfile) :
    concCheckRaces concLogMsg p = .provenRaceFree := by
  rcases p with ⟨_, _, b1, b2⟩
  cases b1 <;> cases b2 <;> rfl

/-- The memory model is material, and the detector reports exactly the
unordered conflicting cross-agent pairs of the fragment: the same
flag-publication log is race-free under acquire-release — the atomic
read-from edge orders the data write before the data read — while under
relaxed the unordered conflicting non-atomic pair (0,3) is flagged and the
atomic pair (1,2) is not, because two atomic accesses alone do not
conflict (spec 8.1). -/
theorem concLogFlag_profiles :
    concCheckRaces concLogFlag concProfileAcquireRelease = .provenRaceFree
      ∧ concCheckRaces concLogFlag concProfileRelaxed = .dataRaceConfirmed
          [ { posA := 0, posB := 3, eventA := concEv .write 0 0 7 0
            , eventB := concEv .read 1 0 7 3 } ] :=
  ⟨rfl, rfl⟩

/-- Race detection is deterministic: a log under a profile has a unique
analysis outcome (all functions total). -/
theorem concAnalyze_det (log : ConcLog) (p : ConcModelProfile)
    (o1 o2 : ConcRaceVerdict × Option ConcCounterexample)
    (h1 : concAnalyze log p = o1) (h2 : concAnalyze log p = o2) : o1 = o2 :=
  h1.symm.trans h2

/-- The scheduler is deterministic: a state and next event have a unique
step result. -/
theorem schedStep_det (st : SchedState) (next : ConcEvent)
    (r1 r2 : SchedState × Option ConcAgentId)
    (h1 : schedStep st next = r1) (h2 : schedStep st next = r2) : r1 = r2 :=
  h1.symm.trans h2

/-- A crossed wait: agents 0 and 1 acquire disjoint locks and then each
event. -/
def concLogCrossedWait : ConcLog :=
  [ concEv .lockAcquire 0 0 1 0
  , concEv .lockAcquire 1 1 1 1
  , concEv .lockAcquire 0 1 1 2
  , concEv .lockAcquire 1 0 1 3 ]

/-- A chained wait with no cycle: agent 1 holds the lock agent 0 waits for,
and agent 2 holds the lock agent 1 waits for; agent 2 waits for nothing. -/
def concLogChainWait : ConcLog :=
  [ concEv .lockAcquire 1 5 1 0
  , concEv .lockAcquire 2 6 1 1
  , concEv .lockAcquire 0 5 1 2
  , concEv .lockAcquire 1 6 1 3 ]

/-- Deadlock-cycle detection over the wait-for graph (spec 12): the crossed
wait builds the cycle 0 → 1 → 0 and is detected within the fuel bound —
a potential-deadlock witness, not a reachability proof — while the acyclic
chain 0 → 1 → 2 passes; the fuel bound is honest: fuel 1 cannot see the
two-edge cycle. -/
example :
    waitForGraph concLogCrossedWait = [{ waiter := 0, holder := 1 },
                                        { waiter := 1, holder := 0 }]
      ∧ concHasWaitCycle (waitForGraph concLogCrossedWait) 3 = true
      ∧ concHasWaitCycle (waitForGraph concLogCrossedWait) 1 = false
      ∧ waitForGraph concLogChainWait = [{ waiter := 0, holder := 1 },
                                          { waiter := 1, holder := 2 }]
      ∧ concHasWaitCycle (waitForGraph concLogChainWait) 3 = false := by
  decide

/-- A lock handoff orders the two agents (spec 7.1): the release by agent 0
and the later acquire by agent 1 of the same lock add a synchronizes-with
edge, so happens-before relates the release to the acquire and to everything
the acquire precedes. -/
def concLogHandoff : ConcLog :=
  [ concEv .lockAcquire 0 3 1 0
  , concEv .write 0 4 9 1
  , concEv .lockRelease 0 3 1 2
  , concEv .lockAcquire 1 3 1 3
  , concEv .read 1 4 9 4 ]

/-- The handoff execution is race-free under every profile: the mutex
release/acquire pair orders the conflicting data accesses, exactly like a
synchronized send/receive pair. -/
theorem concLogHandoff_raceFree (p : ConcModelProfile) :
    concCheckRaces concLogHandoff p = .provenRaceFree := by
  rcases p with ⟨_, _, b1, b2⟩
  cases b1 <;> cases b2 <;> rfl

/-- The scheduler on a concrete state: it picks the least ready agent,
appends the event with the next sequence number, and the extended log
stays well-formed. -/
example : schedPick [{ id := 2 }, { id := 1 }, { id := 3 }] = some { id := 1 }
    ∧ (schedStep { log := concLogMsg, ready := [{ id := 1 }, { id := 0 }] }
        (concEv .read 5 0 7 5)).1.log
      = concLogMsg ++ [concEv .read 0 0 7 4]
    ∧ concLogOk (concLogMsg ++ [concEv .read 0 0 7 4]) = true := by
  decide

/-! ## Modification order and coherence (spec §4.5, §4.6) -/

/-- Whether an event writes its location: the events a modification
order constrains (plain and atomic writes; read-modify-writes). -/
def concWritesLoc (loc : Nat) (e : ConcEvent) : Bool :=
  e.loc == loc
    && (e.kind == .write || e.kind == .atomic || e.kind == .atomicRMW)

/-- Duplicate-free test over sequence numbers. -/
def concDistinct : List Nat → Bool
  | [] => true
  | x :: xs => !xs.contains x && concDistinct xs

/-- A per-location modification order (spec §4.5): a list of sequence
numbers is the modification order of `loc` when it contains exactly the
location's write events, each once. The order is per-location only — it
is never one global total order over all atomic locations. -/
def concMoOk (log : ConcLog) (loc : Nat) (mo : List Nat) : Bool :=
  let locWrites := (log.filter (concWritesLoc loc)).map (fun e => e.seq)
  concDistinct mo
    && locWrites.all (fun s => mo.contains s)
    && mo.all (fun s => locWrites.contains s)

/-- Position scan for a modification order. -/
def concMoPosAux : List Nat → Nat → Nat → Nat
  | [], _, acc => acc
  | x :: xs, s, acc => if x == s then acc else concMoPosAux xs s (acc + 1)

/-- The position of a sequence number in a modification order (its index;
a value outside the order maps past the end, and callers guard
membership first). -/
def concMoPos (mo : List Nat) (s : Nat) : Nat :=
  concMoPosAux mo s 0

/-- Write-write coherence (spec §4.6): for two same-location writes
ordered by happens-before, the modification order must not reverse that
order (sequence numbers equal log positions on well-formed logs,
`concLogOk`). The remaining coherence families (read-read, read-write,
write-read) are memory-model-specific and governed by the selected
profile's step and happens-before relations. -/
def concCoherenceWw (log : ConcLog) (p : ConcModelProfile)
    (loc : Nat) (mo : List Nat) : Bool :=
  let ws := (log.filter (concWritesLoc loc)).map (fun e => e.seq)
  !(ws.any (fun s1 => ws.any (fun s2 =>
    s1 != s2 && concHbP log p s1 s2
      && concMoPos mo s2 < concMoPos mo s1)))

/-! ## Concurrent memory violations beyond races (spec §9) -/

/-- The violation classes of spec 9 that a race-free log may still
contain, checked at the event level: use-after-free, double free,
uninitialized publication, and ABA value reuse. -/
inductive ConcMemViolation where
  | useAfterFree (access free : Nat)
  | doubleFree (first second : Nat)
  | uninitializedPublish (access : Nat)
  | abaReuse (loc : Nat)
deriving DecidableEq, Repr

/-- The latest prior lifecycle event of the location: a free with no
intervening reallocation between the free and the access. -/
def concLatestUnreallocedFree (log : ConcLog) (e : ConcEvent) : Option Nat :=
  ((log.filter (fun f =>
    f.kind == .memFree && f.loc == e.loc && f.seq < e.seq
    && !(log.any (fun a =>
      a.kind == .memAllocate && a.loc == e.loc
        && f.seq < a.seq && a.seq < e.seq)))).map (fun f => f.seq)).getLast?

/-- Use-after-free (spec §9.1): an access to a location whose most recent
prior lifecycle event is a free with no intervening reallocation. -/
def concUseAfterFree (log : ConcLog) : Option ConcMemViolation :=
  match log.find? (fun e =>
    (e.kind == .read || e.kind == .write || e.kind == .atomic
      || e.kind == .atomicRMW)
    && (concLatestUnreallocedFree log e).isSome) with
  | some e => match concLatestUnreallocedFree log e with
    | some f => some (.useAfterFree e.seq f)
    | none => none
  | none => none

/-- The earlier unrealloced free of a double-free pair. -/
def concPriorFree (log : ConcLog) (f2 : ConcEvent) : Option Nat :=
  ((log.filter (fun f1 =>
    f1.kind == .memFree && f1.loc == f2.loc && f1.seq < f2.seq
    && !(log.any (fun a =>
      a.kind == .memAllocate && a.loc == f2.loc
        && f1.seq < a.seq && a.seq < f2.seq)))).map (fun f1 => f1.seq)).getLast?

/-- Double free (spec §9.2): two frees of one allocation with no
intervening reallocation; ownership and lifecycle rules permit at most
one release. -/
def concDoubleFree (log : ConcLog) : Option ConcMemViolation :=
  match log.find? (fun f2 =>
    f2.kind == .memFree && (concPriorFree log f2).isSome) with
  | some f2 => match concPriorFree log f2 with
    | some f1 => some (.doubleFree f1 f2.seq)
    | none => none
  | none => none

/-- Uninitialized publication (spec §9.3): another agent accesses a
location before its allocating agent's allocation event, so the object
became visible before initialization. -/
def concUninitPublish (log : ConcLog) : Option ConcMemViolation :=
  match log.find? (fun e =>
    (e.kind == .read || e.kind == .write || e.kind == .atomic)
    && !(log.any (fun a =>
      a.kind == .memAllocate && a.loc == e.loc && a.seq < e.seq
        && a.agent != e.agent))) with
  | some e => some (.uninitializedPublish e.seq)
  | none => none

/-- ABA value reuse (spec §9.5): an atomic location's value returns to an
earlier observed value across intervening writes, so a compare-and-swap
may observe the same value while the underlying object changed. With
plain values this is a suspicion that requires the declared generation
tags, version counters, or tagged pointers; it is reported rather than
silently cleared. -/
def concAbaSuspect (log : ConcLog) : Option ConcMemViolation :=
  match log.find? (fun a2 =>
    (a2.kind == .atomic || a2.kind == .atomicRMW)
    && log.any (fun a1 =>
      (a1.kind == .atomic || a1.kind == .atomicRMW)
        && a1.loc == a2.loc && a1.agent == a2.agent && a1.seq < a2.seq
        && a1.value == a2.value
        && log.any (fun w =>
          w.loc == a2.loc && a1.seq < w.seq && w.seq < a2.seq
            && w.kind == .write && w.value != a1.value))) with
  | some a2 => some (.abaReuse a2.loc)
  | none => none

/-- The spec-9 violation scan over a log: the first detected violation of
each class, reported as evidence; absence within the log is never an
unbounded absence claim. -/
def concMemViolations (log : ConcLog) : List ConcMemViolation :=
  [concUseAfterFree log, concDoubleFree log, concUninitPublish log,
    concAbaSuspect log].filterMap id

/-! ## Ownership across threads and capability transfer (spec §10) -/

/-- Cross-thread ownership modes (spec §10.1): a value may be exclusively
owned, shared immutably, shared through synchronized mutable access,
transferred between agents, or shared through atomic state. -/
inductive ConcOwnership where
  | exclusive
  | sharedImmutable
  | sharedSynchronized
  | transferred
  | atomicShared
deriving DecidableEq, Repr

/-- A cross-thread capability (spec §10.2): object identity, allocation
generation, and bounds. FOUNDATION-010 remains authoritative for the
capability model itself; this layer checks the cross-agent transfer. -/
structure ConcCapability where
  obj : Nat
  generation : Nat
  lo : Nat
  hi : Nat
deriving DecidableEq, Repr

/-- Capability-transfer legality (spec §10.2): object identity, allocation
generation, and bounds are preserved, and the sender held a mode that may
give up the value (exclusive, synchronized-shared, or atomic-shared;
immutable sharing cannot transfer mutation rights). -/
def concTransferOk (before after : ConcCapability)
    (senderMode : ConcOwnership) : Bool :=
  before.obj == after.obj
    && before.generation == after.generation
    && before.lo == after.lo && before.hi == after.hi
    && (senderMode == .exclusive || senderMode == .sharedSynchronized
      || senderMode == .atomicShared)

/-! ## Transaction serializability (spec §11.3) -/

/-- A transactional operation (spec §11.3): the transaction, a read or
write flag, and the item. -/
structure ConcTxOp where
  tx : Nat
  isWrite : Bool
  item : Nat
deriving DecidableEq, Repr

/-- Two operations conflict (spec §11.3): different transactions, the
same item, and at least one write. -/
def concTxConflict (a b : ConcTxOp) : Bool :=
  a.tx != b.tx && a.item == b.item && (a.isWrite || b.isWrite)

/-- The transactions a transaction conflicts with in the history. -/
def concTxNeighbors (ops : List ConcTxOp) (tx : Nat) : List Nat :=
  (ops.filter (fun o => o.tx == tx)).flatMap (fun o1 =>
    (ops.filter (fun o2 => concTxConflict o1 o2)).map (fun o2 => o2.tx))

/-- Fuel-bounded reachability over the conflict graph. -/
def concTxReach (ops : List ConcTxOp) :
    Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | fuel + 1, target, cur =>
    (concTxNeighbors ops cur).any (fun n =>
      n == target || concTxReach ops fuel target n)

/-- Conflict serializability (spec §11.3): a history is conflict-
serializable when no transaction reaches itself through the conflict
relation (the fuel is the transaction count plus one, covering every
simple cycle); view and strict serializability are stronger forms
declared separately, never inferred from this check. -/
def concConflictSerializable (ops : List ConcTxOp) : Bool :=
  let txs := ops.foldl (fun acc o =>
    if acc.contains o.tx then acc else acc ++ [o.tx]) []
  !(txs.any (fun t => concTxReach ops (txs.length + 1) t t))

/-- Representative cases (spec §4.5, §9, §10.2, §11.3): a valid
per-location modification order; a use-after-free log flagged; a legal
exclusive transfer preserved; a two-transaction conflict cycle rejected
as not conflict-serializable. -/
example :
    concMoOk [concEv .write 0 3 1 0, concEv .write 1 3 2 1] 3 [0, 1]
      ∧ !concMoOk [concEv .write 0 3 1 0, concEv .write 1 3 2 1] 3 [0]
    ∧ concMemViolations
        [concEv .memAllocate 0 4 0 0, concEv .memFree 0 4 0 1,
          concEv .read 1 4 0 2] = [.useAfterFree 2 1]
    ∧ concTransferOk ⟨2, 0, 0, 8⟩ ⟨2, 0, 0, 8⟩ .exclusive
      ∧ !concTransferOk ⟨2, 0, 0, 8⟩ ⟨2, 0, 0, 8⟩ .sharedImmutable
      ∧ concConflictSerializable
        [{ tx := 0, isWrite := true, item := 1 }] = true
      ∧ !concConflictSerializable
        [{ tx := 0, isWrite := true, item := 1 },
          { tx := 1, isWrite := true, item := 1 },
          { tx := 1, isWrite := true, item := 0 },
          { tx := 0, isWrite := true, item := 0 }] := by
  decide

end L0
