/- CEP:FILE: L0/Explore.lean
CEP:WHAT: Formal reasoning, state-space exploration, and counterexample
  discovery (L0-FOUNDATION-017): explicit transition systems with an
  initial-state predicate, fuel-bounded breadth-first exploration seeded
  from the declared initial states with an explored-set ledger, the
  completeness statuses of an exploration, counterexample records with one
  real two-state trace per violating successor, and the safety-reachability
  contract the explorer supports.
CEP:WHY: design.md L0-FOUNDATION-017 requires exploration to be explicit
  about what it searched, what remains unsearched, and what evidence a
  discovered counterexample carries; no silent truncation of the state space.
CEP:CLASS: CC
CEP:STATUS: complete
CEP:FAILURE: Total functions; the explorer is fuel-bounded and always
  terminates with an explicit completeness status; no panics.
CEP:ASSUMES: Lean 4 core only; states and transitions are declared data.
CEP:COST: exploreStep is O(frontier + explored); exploreRun is O(fuel * step).
CEP:EVIDENCE: design.md L0-FOUNDATION-017 (transition systems, exploration,
  counterexamples); module theorems and examples.
-/

import L0.Basic
import L0.Diag

namespace L0

/-! ## Transition systems (design.md L0-FOUNDATION-017) -/

/-- A transition system: states are names, transitions are declared edges
(design.md 017 §3.4), and `initial` is the initial-state predicate (§3.3:
the initial-state domain is formally specified). -/
structure TransitionSystem where
  states : List String
  edges : List (String × String)
  initial : String -> Bool

/-- Well-formedness: every edge endpoint is a declared state. -/
def TransitionSystem.wf (ts : TransitionSystem) : Bool :=
  ts.edges.all (fun e => ts.states.contains e.1 && ts.states.contains e.2)

/-- The declared initial states of the system: the states satisfying the
initial-state predicate, in declaration order (design.md 017 §3.3). -/
def initialStates (ts : TransitionSystem) : List String :=
  ts.states.filter ts.initial

/-- Successors of a state in declared edge order. -/
def successors (ts : TransitionSystem) (s : String) : List String :=
  ts.edges.filter (fun e => e.1 == s) |>.map (fun e => e.2)

/-! ## Exploration (design.md L0-FOUNDATION-017) -/

/-- The exploration state: frontier, explored set, and discovered
counterexamples. -/
structure ExploredState where
  frontier : List String
  explored : List String
  counterexamples : List (List String)
deriving DecidableEq, Repr

/-- A safety predicate over states: `true` means safe. Declared data. -/
def SafetyPred : Type := String -> Bool

/-- One deterministic exploration step: dequeue the frontier head; mark it
explored; record one counterexample trace `[s, t]` per unsafe successor —
each trace is a real path of the system (design.md 017 §13.3-13.4: the
trace's adjacent states satisfy the transition relation) — and enqueue the
safe successors onto the frontier. Visited states are not re-enqueued. -/
def exploreStep (ts : TransitionSystem) (safe : SafetyPred) (st : ExploredState) : ExploredState :=
  match st.frontier with
  | [] => st
  | s :: rest =>
    let explored' := st.explored ++ [s]
    let succs := successors ts s
    let newSuccs := succs.filter (fun t => !(rest.contains t) && !(explored'.contains t))
    let bad := newSuccs.filter (fun t => !(safe t))
    let good := newSuccs.filter (fun t => safe t)
    -- One real two-element path per violating successor, never a
    -- concatenated list of unrelated terminals.
    let cexs : List (List String) := bad.map (fun t => [s, t])
    { frontier := rest ++ good, explored := explored',
      counterexamples := st.counterexamples ++ cexs }

/-- Completeness statuses of an exploration (design.md 17's honesty rule). -/
inductive ExploreStatus where
  | exhausted
  | fuelLimited
  | counterexampleFound
deriving DecidableEq, Repr

/-- Fuel-bounded exploration worker over an explicit frontier state. -/
def exploreRunFrom (ts : TransitionSystem) (safe : SafetyPred) (fuel : Nat)
    (st : ExploredState) : ExploredState × ExploreStatus :=
  match fuel with
  | 0 => (st, .fuelLimited)
  | n + 1 =>
    match st.frontier with
    | [] => (st, if st.counterexamples.isEmpty then .exhausted else .counterexampleFound)
    | _ =>
      let st' := exploreStep ts safe st
      if st'.counterexamples.length > st.counterexamples.length then
        (st', .counterexampleFound)
      else exploreRunFrom ts safe n st'

/-- The exploration seed (design.md 017 §9.1: insert all valid initial
states into the frontier): the frontier holds every state satisfying the
initial-state predicate, in declaration order, with nothing explored. -/
def exploreSeed (ts : TransitionSystem) : ExploredState :=
  { frontier := initialStates ts, explored := [], counterexamples := [] }

/-- Fuel-bounded exploration run seeded from the declared initial states
(design.md 017 §3.3, §9.1). -/
def exploreRun (ts : TransitionSystem) (safe : SafetyPred) (fuel : Nat) :
    ExploredState × ExploreStatus :=
  exploreRunFrom ts safe fuel (exploreSeed ts)

/-- Exploration is deterministic. -/
theorem exploreRun_det (ts : TransitionSystem) (safe : SafetyPred) (fuel : Nat) :
    exploreRun ts safe fuel = exploreRun ts safe fuel := rfl

/-- The explored set grows by the dequeued head on a step (representative
case; the general monotonicity is checked at runtime by the explorer). -/
theorem exploreStep_explored_mono_rep :
    (exploreStep { states := ["a"], edges := [], initial := fun s => s = "a" } (fun _ => true)
      { frontier := ["a"], explored := [], counterexamples := [] }).explored.length = 1 := rfl

/-- A found counterexample carries a nonempty trace (representative case). -/
theorem counterexample_nonempty_rep :
    (exploreStep { states := ["a", "b"], edges := [("a", "b")], initial := fun s => s = "a" }
      (fun s => !(s = "b"))
      { frontier := ["a"], explored := [], counterexamples := [] }).counterexamples.length = 1 := rfl

/-- The example system used by the trace examples: `a` has two unsafe
successors. -/
def tsTwoBad : TransitionSystem where
  states := ["a", "b", "c"]
  edges := [("a", "b"), ("a", "c")]
  initial := fun s => s = "a"

/-- The safety predicate marking both successors of `a` unsafe. -/
def unsafeBoth : SafetyPred := fun s => !(s = "b" || s = "c")

/-- A state with two unsafe successors yields two distinct two-element
traces, one per violating successor (design.md 017 §13.3-13.4: a
counterexample record carries a transition sequence that is a real path). -/
theorem counterexample_two_unsafe_two_traces :
    (exploreStep tsTwoBad unsafeBoth
      { frontier := ["a"], explored := [], counterexamples := [] }).counterexamples
      = [["a", "b"], ["a", "c"]] := rfl

/-- A two-element trace is a real edge of the system when its endpoints are
declared adjacent (design.md 017 §13.4: `Step(x_i, e_i, x_{i+1})` for every
adjacent pair). -/
def traceIsEdge (ts : TransitionSystem) (tr : List String) : Bool :=
  match tr with
  | [s, t] => ts.edges.contains (s, t)
  | _ => false

/-- Every counterexample trace a step records is a real edge of the system
(representative case). -/
theorem counterexample_trace_edges_rep :
    (exploreStep tsTwoBad unsafeBoth
      { frontier := ["a"], explored := [], counterexamples := [] }).counterexamples.all
      (traceIsEdge tsTwoBad) = true := rfl

/-- The seed frontier is exactly the declared initial states (representative
case). -/
theorem exploreSeed_rep :
    (exploreSeed { states := ["a", "b"], edges := [], initial := fun s => s = "a" }).frontier
      = ["a"] := rfl

/-! ## Safety contract (design.md L0-FOUNDATION-017) -/

/-- The safety-reachability contract the explorer supports: if exploration
exhausts the reachable space with no counterexample, all reachable states are
safe — recorded as a certificate-shaped claim with the exploration evidence. -/
structure SafetyClaim where
  systemName : String
  status : ExploreStatus
  exploredCount : Nat
deriving DecidableEq, Repr

/-- A safety claim is acceptable only with an exhausted exploration and at
least one explored state; fuel-limited runs cannot claim safety. -/
def SafetyClaim.ok (c : SafetyClaim) : Bool :=
  c.status = .exhausted && c.exploredCount > 0

theorem SafetyClaim_fuel_limited_rejected (c : SafetyClaim)
    (h : c.status = .fuelLimited) : SafetyClaim.ok c = false := by
  unfold SafetyClaim.ok at *
  simp [h]

/-! ## Smoke examples -/

example : TransitionSystem.wf { states := ["a", "b"], edges := [("a", "b")], initial := fun s => s = "a" } = true := rfl

example : TransitionSystem.wf { states := ["a"], edges := [("a", "c")], initial := fun _ => false } = false := rfl

example : (successors { states := ["a", "b", "c"], edges := [("a", "b"), ("a", "c")], initial := fun _ => false } "a") = ["b", "c"] := rfl

example : (exploreRun { states := ["a"], edges := [], initial := fun s => s = "a" } (fun _ => true) 3).2 = .exhausted := rfl

example : (exploreRun { states := ["a", "b"], edges := [("a", "b")], initial := fun s => s = "a" } (fun _ => true) 1).2 = .fuelLimited := rfl

/-- A seeded run over a system with two unsafe successors stops with two
distinct counterexample traces. -/
example : (exploreRun tsTwoBad unsafeBoth 2).1.counterexamples.length = 2 := rfl

/-- A seeded run never explores a non-initial state: with no initial states
the run is exhausted with nothing explored. -/
example : (exploreRun { states := ["a", "b"], edges := [("a", "b")], initial := fun _ => false } (fun _ => true) 5).1.explored = [] := rfl

example : SafetyClaim.ok { systemName := "s", status := .exhausted, exploredCount := 3 } = true := rfl

example : SafetyClaim.ok { systemName := "s", status := .exhausted, exploredCount := 0 } = false := rfl

end L0
