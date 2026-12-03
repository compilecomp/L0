# Explore

## Abstract

Formal reasoning, state-space exploration, and counterexample discovery: explicit transition systems with an initial-state predicate, fuel-bounded breadth-first exploration seeded from the declared initial states with an explored-set ledger, the completeness statuses of an exploration, counterexample records carrying one real two-state path `[s, t]` per violating successor, and the safety-reachability claim the explorer supports. The module formalizes design.md L0-FOUNDATION-017. Inputs are the declared data described below; outputs are the deterministic checkers, classifications, and theorems listed, all total functions over Lean 4 core types.

## Formal Definitions

```lean
structure TransitionSystem where
  states : List String
  edges : List (String × String)
  initial : String -> Bool

def TransitionSystem.wf (ts : TransitionSystem) : Bool

def initialStates (ts : TransitionSystem) : List String

def successors (ts : TransitionSystem) (s : String) : List String

structure ExploredState where
  frontier : List String
  explored : List String
  counterexamples : List (List String)

def SafetyPred : Type := String -> Bool

def exploreStep (ts : TransitionSystem) (safe : SafetyPred) (st : ExploredState) : ExploredState

inductive ExploreStatus where
  | exhausted
  | fuelLimited
  | counterexampleFound

def exploreRunFrom (ts : TransitionSystem) (safe : SafetyPred) (fuel : Nat)
    (st : ExploredState) : ExploredState × ExploreStatus

def exploreSeed (ts : TransitionSystem) : ExploredState

def exploreRun (ts : TransitionSystem) (safe : SafetyPred) (fuel : Nat) :
    ExploredState × ExploreStatus

def traceIsEdge (ts : TransitionSystem) (tr : List String) : Bool

structure SafetyClaim where
  systemName : String
  status : ExploreStatus
  exploredCount : Nat

def SafetyClaim.ok (c : SafetyClaim) : Bool
```

- `TransitionSystem`: states are names, transitions are declared edges (design.md 017 §3.4), and `initial` is the initial-state predicate (§3.3: the initial-state domain is formally specified).
- `TransitionSystem.wf`: every edge endpoint must be a declared state.
- `initialStates`: the states satisfying the initial-state predicate, in declaration order; this is the seed frontier.
- `successors`: the successors of a state in declared edge order.
- `ExploredState`: the exploration ledger: frontier, explored set, and discovered counterexample traces (`List (List String)`).
- `SafetyPred`: a safety predicate over states; `true` means safe. Declared data.
- `exploreStep`: one deterministic step: dequeue the frontier head, mark it explored, record one counterexample trace `[s, t]` per unsafe successor (each trace a real path of the system), and enqueue the safe successors; visited states are not re-enqueued.
- `ExploreStatus`: the completeness statuses of an exploration (design.md 17's honesty rule): exhausted, fuel-limited, or counterexample found.
- `exploreRunFrom`: the fuel-bounded worker over an explicit frontier state; fuel `0` returns `fuelLimited`, an empty frontier returns `exhausted` or `counterexampleFound`, and a step that discovers a counterexample stops with `counterexampleFound`.
- `exploreSeed`: the seed of design.md 017 §9.1: the frontier holds every state satisfying the initial-state predicate, in declaration order, with nothing explored.
- `exploreRun`: `exploreRunFrom` seeded from `exploreSeed ts`, so the run is driven by the declared initial states (017 §3.3, §9.1).
- `traceIsEdge`: a two-element trace is a real edge of the system when its endpoints are declared adjacent (017 §13.4: `Step(x_i, e_i, x_{i+1})` for every adjacent pair); any other shape is not an edge.
- `SafetyClaim` / `SafetyClaim.ok`: the safety-reachability contract; acceptable only with an exhausted exploration and at least one explored state.

## Algorithm

Breadth-first over the declared edges, fuel-bounded: `exploreRun` seeds the frontier with `initialStates ts`; each `exploreStep` dequeues the head, splits its new (not-yet-visited) successors into unsafe and safe by the declared `SafetyPred`, records `[s, t]` per unsafe successor into the counterexample list, and enqueues the safe ones onto the frontier. The run always terminates with an explicit `ExploreStatus`. `exploreStep` is O(frontier + explored + edges); `exploreRun` is O(fuel * step). Assumptions: states and transitions are declared data; the safety predicate is total.

## Invariants

1. Exploration is deterministic (exploreRun_det).
2. The explored set grows by the dequeued head per step (exploreStep_explored_mono_rep; general monotonicity is the runtime checker).
3. A found counterexample carries a nonempty trace (counterexample_nonempty_rep), and each trace is a real path of the system: a state with two unsafe successors yields two distinct two-element traces `[s, t]`, one per violating successor (counterexample_two_unsafe_two_traces), and every recorded trace is a declared edge (counterexample_trace_edges_rep, traceIsEdge).
4. Fuel-limited runs cannot claim safety (SafetyClaim_fuel_limited_rejected).
5. Exhausted runs with no counterexample are the only basis for a safety claim (SafetyClaim.ok).
6. The run is seeded exactly from the declared initial states: the seed frontier is `initialStates ts` (exploreSeed_rep), so a system with no initial states is exhausted with nothing explored.

## Integration Points

Depends on: L0.Basic, L0.Diag. Depended on by: root module L0.lean.

Exact boundary signatures:

- Exposes the exploration entry point: `def exploreRun (ts : TransitionSystem) (safe : SafetyPred) (fuel : Nat) : ExploredState × ExploreStatus`, together with the seed `def exploreSeed (ts : TransitionSystem) : ExploredState` and the edge check `def traceIsEdge (ts : TransitionSystem) (tr : List String) : Bool`.
- `TransitionSystem` and `SafetyPred` are declared data supplied by the caller; `SafetyClaim` is the certificate-shaped record the verification engine layer judges.

## Known Limitations

- The explorer is a complete breadth-first search within its fuel bound; symbolic execution and interpolation are future work.
- Safety claims are certificate-shaped records; their adequacy is judged by the verification engine layer.
