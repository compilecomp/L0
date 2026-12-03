/- CEP:FILE: L0/Invariants.lean
CEP:WHAT: L0-FOUNDATION-027 program invariants, contracts, and compositional
  correctness: transition systems with the fuel-bounded reachability
  relation and its list-closure checker, the inductive-invariant criterion
  with its soundness theorem, the general contract structure with outcome
  classes, scopes, and frame footprints, contract checking over observed
  runs, assume-guarantee composition with the well-founded circularity
  rule, verification-graph node obligations, the local-termination versus
  system-wide-liveness gate, and concurrent component contracts with
  shared-state permissions, synchronization behavior, and interference
  assumptions.
CEP:WHY: design.md places these requirements on FOUNDATION-027 across the
  chain (028 5.3, 19.3, milestone 8; 029 21; 030 22; 031 5.2, 11.4; 034
  12); no system-wide claim may rest on local contracts alone.
CEP:CLASS: CC
CEP:STATUS: complete
CEP:FAILURE: Total functions; checkers return explicit Bool, verdict, or
  violation lists; no panics.
CEP:ASSUMES: Lean 4 core only; states are natural numbers over explicit
  finite transition lists; the environment is an explicit assumption list.
CEP:COST: invReachable is O(fuel * (|frontier| * |step|)); contract checks
  are O(|run| * |footprint|); invAgReach is O(fuel * |edges|).
CEP:EVIDENCE: design.md 37462; 028 5.3, 19.3, milestone 8; 029 21; 030 22;
  031 5.2, 11.4; 034 12; module theorems and native_decide examples.
CEP:SECURITY: Trusted computing base (design.md 8.3): only the inductive
  criterion and the well-founded circularity rule accept candidates and
  discharges; generation and discovery remain untrusted (019, 028 19.5).
-/

import L0.Basic

namespace L0

/-! ## Transition systems and reachability (FOUNDATION-027 foundation) -/

/-- A transition system over natural-number states (FOUNDATION-027 works
over program states X with an explicit transition relation): the state
universe, the transition edges, and the initial states. -/
structure InvSystem where
  states : List Nat
  step : List (Nat × Nat)
  init : List Nat
deriving DecidableEq, Repr

/-- One-step successors of `s`: the targets of transitions whose source is
`s`. -/
def invSucc (sys : InvSystem) (s : Nat) : List Nat :=
  (sys.step.filter (fun e => e.1 == s)).map (fun e => e.2)

/-- The fuel-bounded reachable set: the initial states plus, for each
fuel level, every one-step successor of an already-reachable state. The
list may repeat states; every check over it is a conjunction, so repeats
are harmless. -/
def invReachable (sys : InvSystem) : Nat → List Nat
  | 0 => sys.init
  | fuel + 1 =>
    let prev := invReachable sys fuel
    prev ++ prev.flatMap (fun p => invSucc sys p)

/-- The fuel-bounded reachability relation, the reference semantics of the
checker: `s` is reachable in `fuel` from an initial state along system
transitions, with an explicit weakening step so reachability at a smaller
fuel is reachability at any larger fuel. -/
inductive InvReach : InvSystem → Nat → Nat → Prop
  | init (sys : InvSystem) (s : Nat) (h : s ∈ sys.init) : InvReach sys 0 s
  | step (sys : InvSystem) (fuel s t : Nat) (e : (s, t) ∈ sys.step)
      (h : InvReach sys fuel s) : InvReach sys (fuel + 1) t
  | weak (sys : InvSystem) (fuel s : Nat) (h : InvReach sys fuel s) :
      InvReach sys (fuel + 1) s

/-- Every edge of the successor map is a system transition. -/
theorem invSucc_mem (sys : InvSystem) (p s : Nat)
    (h : s ∈ invSucc sys p) : (p, s) ∈ sys.step := by
  rw [invSucc, List.mem_map] at h
  obtain ⟨e, he, hs⟩ := h
  rw [List.mem_filter] at he
  obtain ⟨hstep, hsrc⟩ := he
  rw [beq_iff_eq] at hsrc
  have h2 : e.2 = s := hs
  rw [← hsrc, ← h2]
  exact hstep

/-- The list closure over-approximates the reference relation: every
element of `invReachable sys fuel` is fuel-reachable. -/
theorem invReachable_subset_reach (sys : InvSystem) : ∀ (fuel s : Nat),
    s ∈ invReachable sys fuel → InvReach sys fuel s := by
  intro fuel
  induction fuel with
  | zero =>
      intro s h
      exact InvReach.init sys s h
  | succ fuel ih =>
      intro s h
      simp only [invReachable, List.mem_append, List.mem_flatMap] at h
      obtain happr | ⟨p, hp, hs⟩ := h
      · exact InvReach.weak sys fuel s (ih s happr)
      · exact InvReach.step sys fuel p s (invSucc_mem sys p s hs) (ih p hp)

/-! ## Invariants (FOUNDATION-027 supplies invariants) -/

/-- The inductive-invariant criterion: the predicate holds at every
initial state and is preserved by every transition. Both conjuncts are
data, checked against the explicit lists. -/
def invInductive (sys : InvSystem) (inv : Nat → Bool) : Bool :=
  sys.init.all inv && sys.step.all (fun e => !inv e.1 || inv e.2)

/-- Soundness of the inductive-invariant criterion over the reference
relation: an inductive invariant holds at every fuel-reachable state.
This is the classic init-plus-closure argument made explicit. -/
theorem invReach_inductive_inv (sys : InvSystem) (inv : Nat → Bool)
    (hinit : sys.init.all inv = true)
    (hpres : sys.step.all (fun e => !inv e.1 || inv e.2) = true)
    (fuel s : Nat) (hreach : InvReach sys fuel s) : inv s = true := by
  induction hreach with
  | init s hmem =>
      exact List.all_eq_true.mp hinit s hmem
  | step fuel s t e hrec ih =>
      have h2 : (!inv s || inv t) = true := List.all_eq_true.mp hpres (s, t) e
      rw [ih] at h2
      simpa using h2
  | weak fuel s hrec ih =>
      exact ih

/-- A discovered invariant candidate carries its origin and the predicate;
it carries no verdict. Generation remains untrusted: acceptance is only
the inductive criterion. -/
structure InvCandidate where
  origin : String
  pred : Nat → Bool

/-- Candidate acceptance gate: only the inductive criterion accepts a
candidate; the origin string is provenance, never evidence. -/
def invCandidateAccepted (sys : InvSystem) (c : InvCandidate) : Bool :=
  invInductive sys c.pred

/-! ## Outcome classes and scopes (028 5.3: the contract structure) -/

/-- Outcome classes (028 5.3): the exact outcome conditions must
distinguish normal, exceptional, and declared failure results. -/
inductive InvOutcomeClass where
  | normal
  | exceptional
  | declaredFailure
deriving DecidableEq, Repr

/-- Contract scope (028 5.3): the contract must identify which properties
apply to the entire process, individual operations, threads, sessions, or
transactions. -/
inductive InvScope where
  | process
  | operation
  | thread
  | session
  | transaction
deriving DecidableEq, Repr

/-- Claim classes (028 19.3): component contracts distinguish local
termination from system-wide liveness; the two are never interchangeable. -/
inductive InvClaim where
  | localTermination
  | systemLiveness
deriving DecidableEq, Repr

/-- The general contract structure (028 5.3): name and scope, the
precondition over entry states, per-outcome postconditions over exit
states, the frame footprint of state components the contract may modify,
and the claim classes the contract asserts. -/
structure InvContract where
  name : String
  scope : InvScope
  pre : Nat → Bool
  post : InvOutcomeClass → Nat → Bool
  footprint : List String
  claims : List InvClaim

/-! ## Frame conditions (031 5.2, integrating 026 and 027) -/

/-- One observed step of a run: source and destination states and the
state components the step actually wrote. -/
structure InvObservedStep where
  src : Nat
  dst : Nat
  writes : List String
deriving DecidableEq, Repr

/-- Frame check (031 5.2): a transition satisfies its frame condition
when every component it wrote lies in the permitted modification
footprint. -/
def invFrameOk (footprint writes : List String) : Bool :=
  writes.all (fun w => footprint.contains w)

/-- Frame preservation (031 5.2): a checked frame condition preserves
every component outside the footprint — no component outside the
permitted footprint is ever written. -/
theorem invFrame_excludes (footprint writes : List String)
    (h : invFrameOk footprint writes = true)
    (c : String) (hc : ¬ footprint.contains c) : ¬ writes.contains c := by
  have h' : writes.all (fun w => footprint.contains w) = true := h
  intro hmem
  have hmem' : c ∈ writes := by simpa using hmem
  exact hc (List.all_eq_true.mp h' c hmem')

/-- The frame violations of a run: every written component outside the
contract footprint, in observation order. -/
def invFrameViolations (c : InvContract) (steps : List InvObservedStep) :
    List String :=
  steps.flatMap (fun st => st.writes.filter (fun w => !c.footprint.contains w))

/-! ## Contract checking over observed runs (028 5.3, 031 5.2) -/

/-- One observed run: the entry state, the observed steps in order, the
declared outcome class, and the exit state. -/
structure InvRun where
  first : Nat
  steps : List InvObservedStep
  outcome : InvOutcomeClass
  last : Nat
deriving DecidableEq, Repr

/-- Contract verdicts: acceptance, precondition rejection, frame rejection
with the violating components, postcondition rejection for the declared
outcome class. -/
inductive InvContractVerdict where
  | accepted
  | rejectedPre
  | rejectedFrame (violations : List String)
  | rejectedPost
deriving DecidableEq, Repr

/-- Contract check (028 5.3, 031 5.2): the entry state must satisfy the
precondition; every observed step must respect the frame footprint; the
exit state must satisfy the postcondition of the declared outcome class.
Rejections are explicit and classified, never a single undifferentiated
defect. -/
def invContractCheck (c : InvContract) (r : InvRun) : InvContractVerdict :=
  if !c.pre r.first then .rejectedPre
  else
    let vs := invFrameViolations c r.steps
    if !vs.isEmpty then .rejectedFrame vs
    else if !c.post r.outcome r.last then .rejectedPost
    else .accepted

/-- A contract whose claim set asserts only local termination (028 19.3):
system-wide liveness is never a local claim. -/
def invClaimsLocalOnly (c : InvContract) : Bool :=
  !c.claims.contains .systemLiveness

/-! ## Assume-guarantee composition (030 22, 031 11.4, 028 milestone 8) -/

/-- An assume-guarantee component: its name, its rank for the
well-founded circularity rule, the assumptions it needs about its
environment, and the guarantees it supplies to peers. -/
structure InvAgComponent where
  name : String
  rank : Nat
  assumptions : List String
  guarantees : List String
deriving DecidableEq, Repr

/-- The status of one assumption of one component (031 11.4): satisfied by
the declared environment, discharged by a peer under the well-founded
rule, refused because the only guaranteeing peers lack a strictly smaller
rank, or unmet because no peer guarantees it. -/
inductive InvAssumptionStatus where
  | declared
  | discharged (byName : String)
  | nonDecreasing (byName : String)
  | unmet
deriving DecidableEq, Repr

/-- The accepted discharger of one assumption: a distinct peer that
guarantees the assumption and has strictly smaller rank (the well-founded
circularity rule of 031 11.4). Used by the status resolver and by the
dependency-edge builder. -/
def invAgDischarger (comps : List InvAgComponent) (c : InvAgComponent)
    (a : String) : Option InvAgComponent :=
  comps.find? (fun d => d.name != c.name && d.guarantees.contains a && d.rank < c.rank)

/-- The rank property of an accepted discharger: a discharger returned by
`invAgDischarger` has strictly smaller rank than the owner. -/
theorem invAgDischarger_rank_lt (comps : List InvAgComponent)
    (c : InvAgComponent) (a : String) (d : InvAgComponent)
    (h : invAgDischarger comps c a = some d) : d.rank < c.rank := by
  have hpred := List.find?_some h
  by_cases hdlt : d.rank < c.rank
  · exact hdlt
  · exfalso
    have hf : decide (d.rank < c.rank) = false := by
      simp [hdlt]
    rw [hf] at hpred
    simp at hpred

/-- Assumption status resolution (030 22, 031 11.4): a declared
environment assumption is satisfied outright; otherwise the assumption is
discharged only by a distinct peer that guarantees it and has a strictly
smaller rank (the well-founded dependency argument). Peers that guarantee
the assumption without the rank decrease are recorded as refused, never
accepted as proof: mutually dependent assumptions are not a valid
semantic basis. -/
def invAgStatus (env : List String) (comps : List InvAgComponent)
    (c : InvAgComponent) (a : String) : InvAssumptionStatus :=
  if env.contains a then .declared
  else
    match invAgDischarger comps c a with
    | some d => .discharged d.name
    | none =>
      match comps.find? (fun d => d.name != c.name && d.guarantees.contains a) with
      | some d => .nonDecreasing d.name
      | none => .unmet


/-- Per-component composition report: every assumption with its resolved
status. -/
structure InvAgReport where
  component : String
  statuses : List (String × InvAssumptionStatus)
deriving DecidableEq, Repr

/-- The composition reports for every component. -/
def invAgComposeReports (env : List String)
    (comps : List InvAgComponent) : List InvAgReport :=
  comps.map (fun c =>
    { component := c.name
      statuses := c.assumptions.map (fun a => (a, invAgStatus env comps c a)) })

/-- System composition verdict (030 22): composition succeeds only when
every assumption of every component is declared or discharged under the
well-founded circularity rule; any refused or unmet assumption blocks the
composition. -/
def invAgComposes (env : List String) (comps : List InvAgComponent) : Bool :=
  (invAgComposeReports env comps).all (fun r =>
    r.statuses.all (fun p =>
      match p.2 with
      | .declared => true
      | .discharged _ => true
      | .nonDecreasing _ => false
      | .unmet => false))

/-- The accepted dependency edges as rank pairs (owner rank, discharger
rank): each accepted discharge strictly decreases the rank. -/
def invAgDepEdges (env : List String) (comps : List InvAgComponent) :
    List (Nat × Nat) :=
  comps.flatMap (fun c =>
    c.assumptions.filterMap (fun a =>
      match invAgDischarger comps c a with
      | some d => some (c.rank, d.rank)
      | none => none))

/-- Every accepted dependency edge strictly decreases rank, as a theorem:
the edge builder accepts only dischargers with strictly smaller rank, so
its output always satisfies the decreasing hypothesis of
`invAgReach_decreasing` and `invAgReach_irrefl`. -/
theorem invAgDepEdges_decreasing (env : List String)
    (comps : List InvAgComponent) (e : Nat × Nat)
    (he : e ∈ invAgDepEdges env comps) : e.2 < e.1 := by
  rw [invAgDepEdges, List.mem_flatMap] at he
  obtain ⟨c, hc, ha⟩ := he
  rw [List.mem_filterMap] at ha
  obtain ⟨a, hasm, hres⟩ := ha
  split at hres
  · rename_i d hd
    have hlt : d.rank < c.rank := invAgDischarger_rank_lt comps c a d hd
    injection hres with hpair
    rw [← hpair]
    exact hlt
  · exfalso
    simp at hres

/-- Fuel-bounded reachability over dependency edges: whether `target` is
transitively depended on by `start`. Callers pass the edge count plus
one, which covers every simple path. -/
def invAgReach (edges : List (Nat × Nat)) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | fuel + 1, start, target =>
    let nexts := edges.filterMap (fun e => if e.1 == start then some e.2 else none)
    nexts.any (fun n => n == target || invAgReach edges fuel n target)

/-- The well-founded dependency argument (031 11.4): over edges that
strictly decrease rank, no rank at or above the start is reachable —
accepted dependency paths can only descend. -/
theorem invAgReach_decreasing (edges : List (Nat × Nat))
    (hdec : ∀ e ∈ edges, e.2 < e.1)
    (fuel x y : Nat) (hxy : x ≤ y) : invAgReach edges fuel x y = false := by
  induction fuel generalizing x with
  | zero => rfl
  | succ fuel ih =>
      show (edges.filterMap (fun e => if e.1 == x then some e.2 else none)).any
          (fun n => n == y || invAgReach edges fuel n y) = false
      have hany : ∀ n ∈ edges.filterMap (fun e => if e.1 == x then some e.2 else none),
          (n == y || invAgReach edges fuel n y) = false := by
        intro n hn
        rw [List.mem_filterMap] at hn
        obtain ⟨e, he, hres⟩ := hn
        have hdec' : e.2 < e.1 := hdec e he
        split at hres
        · rename_i hcond
          -- hcond : e.1 == x = true; hres : some e.2 = some n
          injection hres with hne2
          rw [beq_iff_eq] at hcond
          rw [hcond] at hdec'
          have hnx : n < x := by rw [← hne2]; exact hdec'
          have hny : n < y := Nat.lt_of_lt_of_le hnx hxy
          have hne : (n == y) = false := by
            simp [Nat.ne_of_lt hny]
          have hre : invAgReach edges fuel n y = false :=
            ih n (Nat.le_of_lt hny)
          rw [hne, hre]
          rfl
        · exfalso
          simp at hres
      apply List.any_eq_false.mpr
      intro n hn
      simp [hany n hn]

/-- Corollary (031 11.4): over strictly decreasing dependency edges no
component transitively depends on itself — accepted assume-guarantee
discharges contain no cycle, so mutual dependence is never silently
accepted as proof. -/
theorem invAgReach_irrefl (edges : List (Nat × Nat))
    (hdec : ∀ e ∈ edges, e.2 < e.1) (fuel x : Nat) :
    invAgReach edges fuel x x = false :=
  invAgReach_decreasing edges hdec fuel x x (Nat.le_refl x)

/-! ## Node obligations for the verification graph (028 milestone 8) -/

/-- One verification-graph node record (028 milestone 8): the component,
its contract, and whether its compositional statuses all pass. The record
travels to the 022 verification lattice as a node obligation. -/
structure InvNodeObligation where
  component : String
  contract : String
  verdict : Bool
deriving DecidableEq, Repr

/-- The node obligations of a component set: one record per component,
whose verdict is that component's own compositional status, independent of
the system verdict. -/
def invNodeObligations (env : List String)
    (comps : List InvAgComponent) : List InvNodeObligation :=
  (invAgComposeReports env comps).map (fun r =>
    { component := r.component
      contract := r.component
      verdict := r.statuses.all (fun p =>
        match p.2 with
        | .declared => true
        | .discharged _ => true
        | .nonDecreasing _ => false
        | .unmet => false) })

/-! ## Local termination versus system-wide liveness (028 19.3) -/

/-- The local-versus-system distinction as a gate (028 19.3): a
system-wide liveness conclusion is licensed only when the contract set
actually claims system liveness and the composition verdict is positive.
Local termination claims alone never yield a system-wide conclusion. -/
def invSystemLiveness (compositionOk : Bool) (claims : List InvClaim) : Bool :=
  claims.contains .systemLiveness && compositionOk

/-! ## Concurrent component contracts (029 21) -/

/-- Shared-state permissions (029 21): no access, read, or write per
shared variable. -/
inductive InvSharedPermission where
  | noAccess
  | readPerm
  | writePerm
deriving DecidableEq, Repr

/-- Synchronization behavior (029 21): the declared mechanisms a component
relies on to order its shared-state operations. -/
inductive InvSync where
  | lock
  | atomic
  | barrier
  | handoff
deriving DecidableEq, Repr

/-- A concurrent component contract (029 21): shared-state permissions per
variable, the declared synchronization behavior, and the explicit
interference assumptions about what other components may do to the shared
state. -/
structure InvConcurrentContract where
  component : String
  permissions : List (String × InvSharedPermission)
  sync : List InvSync
  interference : List String
deriving DecidableEq, Repr

/-- Order-preserving deduplication of component names. -/
def invDedupStr (l : List String) : List String :=
  l.foldl (fun acc s => if acc.contains s then acc else acc ++ [s]) []

/-- Conflicting duplicate grants: the same shared variable declared twice
with different permissions, reported once per variable. -/
def invConcurrentConflicts (c : InvConcurrentContract) : List String :=
  invDedupStr (c.permissions.filterMap (fun p =>
    if c.permissions.any (fun q =>
        q.1 == p.1 && q.2 != p.2) then some p.1 else none))

/-- Well-formedness of a concurrent component contract (029 21): no
conflicting duplicate grants; writes carry declared synchronization
behavior; shared state carries explicit interference assumptions. The
result is the violation list; the empty list is acceptance. -/
def invConcurrentCheck (c : InvConcurrentContract) : List String :=
  let conflicts := invConcurrentConflicts c
  let writeNoSync :=
    if c.permissions.any (fun p => p.2 == .writePerm) && c.sync.isEmpty then
      ["writes without declared synchronization"]
    else []
  let sharedNoInterference :=
    if c.permissions.any (fun p => p.2 != .noAccess) && c.interference.isEmpty then
      ["shared state without interference assumptions"]
    else []
  conflicts ++ writeNoSync ++ sharedNoInterference

/-! ## Crash-consistency and reliability integration (034 12) -/

/-- The contract-side hook for crash consistency (034 12): a contract
over crash-recovery runs declares which state components may survive a
crash; the recovery checker (030, 034) consumes the footprint and the
postconditions. This record carries that declaration. -/
structure InvCrashSurvival where
  contract : String
  survivors : List String
deriving DecidableEq, Repr

/-! ## Examples (compile-checked evidence) -/

section Examples

/-- A two-state system: 0 -> 1 -> 0, initial state 0. -/
def exSystem : InvSystem :=
  { states := [0, 1], step := [(0, 1), (1, 0)], init := [0] }

/-- The even-state predicate over the two-state cycle: holds at the
initial state, but not preserved by the flip transitions — the criterion
must reject it, and the example below verifies that it does. -/
def exEvenInv : Nat → Bool := fun s => s % 2 == 0

/-- The odd-state predicate: likewise not inductive over the cycle. -/
def exOddInv : Nat → Bool := fun s => s % 2 == 1

/-- The two-state system's honest invariants: every state is below 2
(init holds; every transition target is below 2), and the trivial
always-true predicate. The parity predicates of the two-state cycle are
not individually inductive because the cycle alternates parity — the
criterion rejects them, which is the intended behavior. -/
def exSmallInv : Nat → Bool := fun s => s < 2

/-- The trivial always-true predicate: inductive over every system, and
the weakest invariant the criterion accepts. -/
def exTrueInv : Nat → Bool := fun _ => true

example : invInductive exSystem exSmallInv = true := by native_decide

example : invInductive exSystem exTrueInv = true := by native_decide

/-- The criterion rejects a non-preserved predicate: even parity fails
the transition 0 -> 1. -/
example : invInductive exSystem exEvenInv = false := by native_decide

example : (invReachable exSystem 5).all exEvenInv = false &&
    (invReachable exSystem 5).all exOddInv = false := by native_decide

/-- The soundness theorem on the concrete system: every reachable state
satisfies the alternating invariant (states alternate parity, so the
reachable set at each fuel level is uniform). -/
example : ∀ fuel s, InvReach exSystem fuel s →
    exEvenInv s = true || exOddInv s = true := by
  intro fuel s hreach
  have := invReach_inductive_inv exSystem (fun s => exEvenInv s || exOddInv s)
    (by native_decide) (by native_decide) fuel s hreach
  simpa [exEvenInv, exOddInv] using this

/-- A candidate generated by an untrusted engine with provenance only;
accepted because the bounded-state predicate is inductive. -/
def exCandidate : InvCandidate :=
  { origin := "pattern:bounded-states", pred := exSmallInv }

example : invCandidateAccepted exSystem exCandidate = true := by native_decide

/-- A candidate that fails the criterion: the zero-only predicate holds at
the initial state but is not preserved by the transition 0 -> 1. -/
def exBadCandidate : InvCandidate :=
  { origin := "pattern:zero-only", pred := fun s => s == 0 }

example : invCandidateAccepted exSystem exBadCandidate = false := by native_decide

/-- A one-state system where the zero-only candidate is inductive. -/
def exStuckSystem : InvSystem :=
  { states := [0], step := [(0, 0)], init := [0] }

example : invCandidateAccepted exStuckSystem
    { origin := "pattern:zero-only", pred := fun s => s == 0 } = true := by
  native_decide

/-- Contract scope and outcome vocabulary in use. -/
def exContract : InvContract :=
  { name := "buffer/write"
    scope := .operation
    pre := fun s => s == 0
    post := fun o s => match o with
      | .normal => s == 1
      | .exceptional => s == 2
      | .declaredFailure => s == 3
    footprint := ["buffer"]
    claims := [.localTermination] }

/-- An accepted run: entry 0, a single write inside the footprint, exit 1
with the normal outcome. -/
def exRunOk : InvRun :=
  { first := 0
    steps := [{ src := 0, dst := 1, writes := ["buffer"] }]
    outcome := .normal
    last := 1 }

example : invContractCheck exContract exRunOk = .accepted := by native_decide

/-- A frame violation: the step writes outside the footprint; the
violating component is reported, not silently dropped. -/
def exRunFrame : InvRun :=
  { first := 0
    steps := [{ src := 0, dst := 1, writes := ["buffer", "adjacency"] }]
    outcome := .normal
    last := 1 }

example : invContractCheck exContract exRunFrame =
    .rejectedFrame ["adjacency"] := by native_decide

/-- A postcondition rejection for the declared failure outcome. -/
def exRunPost : InvRun :=
  { first := 0
    steps := [{ src := 0, dst := 1, writes := ["buffer"] }]
    outcome := .declaredFailure
    last := 1 }

example : invContractCheck exContract exRunPost = .rejectedPost := by native_decide

/-- A precondition rejection. -/
def exRunPre : InvRun :=
  { first := 5
    steps := []
    outcome := .normal
    last := 5 }

example : invContractCheck exContract exRunPre = .rejectedPre := by native_decide

/-- The frame theorem on the concrete data: buffer is in the footprint,
adjacency is not, and the checked run never writes adjacency. -/
example : ¬ invFrameOk ["buffer"] ["adjacency"] = true := by native_decide

example : invFrameOk ["buffer", "adjacency"] ["adjacency"] = true := by native_decide

/-- Claims: the example contract asserts only local termination. -/
example : invClaimsLocalOnly exContract = true := by native_decide

/-- Assume-guarantee components: B and C need assumptions; B's assumption
is discharged by A (rank 3 < 5); C's assumption is only guaranteed by a
peer of equal rank, so the circularity rule refuses it. -/
def exAgComponents : List InvAgComponent :=
  [ { name := "A", rank := 3, assumptions := [], guarantees := ["A-supplies-clock"] }
  , { name := "B", rank := 5, assumptions := ["A-supplies-clock"], guarantees := ["B-supplies-ack"] }
  , { name := "C", rank := 5, assumptions := ["B-supplies-ack"], guarantees := ["C-supplies-ack"] } ]

example : invAgComposes [] exAgComponents = false := by native_decide

/-- With the declared environment supplying C's assumption, everything
composes. -/
example : invAgComposes ["B-supplies-ack"] exAgComponents = true := by native_decide

/-- The refused discharge is visible as `nonDecreasing` in C's report. -/
example : (invAgComposeReports [] exAgComponents).any (fun r =>
    r.component == "C" && r.statuses.any (fun p =>
      match p.2 with | .nonDecreasing _ => true | _ => false)) = true := by
  native_decide

/-- The accepted dependency edges: exactly the rank-decreasing B -> A
discharge; C's equal-rank discharge is refused and produces no edge. -/
example : invAgDepEdges [] exAgComponents = [(5, 3)] := by native_decide

/-- The edges strictly decrease rank, so by the no-cycle corollary no
owner transitively depends on itself under the well-founded rule. -/
example : invAgReach (invAgDepEdges [] exAgComponents) 5 5 5 = false := by
  native_decide

/-- A rank-decreasing edge list where a cycle is impossible: the general
theorem at concrete data. -/
example : invAgReach [(9, 4), (4, 1)] 4 9 9 = false := by
  exact invAgReach_irrefl [(9, 4), (4, 1)]
    (fun e he => by
      simp [List.mem_cons] at he
      rcases he with rfl | rfl <;> decide) 4 9

/-- Without decreasing ranks the refusals appear as node obligations with
a false verdict. -/
example : (invNodeObligations [] exAgComponents).any (fun o =>
    o.component == "C" && o.verdict = false) = true := by native_decide

/-- The local-versus-system gate: system liveness is claimed but the
composition failed, so no system-wide conclusion is licensed. -/
example : invSystemLiveness false [.systemLiveness] = false := by native_decide

/-- With a positive composition verdict the same claim set licenses the
system-wide conclusion. -/
example : invSystemLiveness true [.localTermination, .systemLiveness] = true := by
  native_decide

/-- Local termination alone never licenses a system-wide conclusion. -/
example : invSystemLiveness true [.localTermination] = false := by native_decide

/-- A well-formed concurrent contract: permissions, synchronization, and
interference all declared. -/
def exConcurrentOk : InvConcurrentContract :=
  { component := "reader"
    permissions := [("shared", .readPerm)]
    sync := [.lock]
    interference := ["writer may replace shared between reads"] }

example : invConcurrentCheck exConcurrentOk = [] := by native_decide

/-- A concurrent contract whose writes carry no synchronization is
rejected. -/
example : invConcurrentCheck
    { component := "writer"
      permissions := [("shared", .writePerm)]
      sync := []
      interference := ["reader may read concurrently"] } =
    ["writes without declared synchronization"] := by native_decide

/-- A concurrent contract touching shared state without interference
assumptions is rejected. -/
example : invConcurrentCheck
    { component := "isolated"
      permissions := [("shared", .readPerm)]
      sync := [.lock]
      interference := [] } =
    ["shared state without interference assumptions"] := by native_decide

/-- Conflicting duplicate grants are rejected with the variable named. -/
example : invConcurrentCheck
    { component := "double"
      permissions := [("shared", .readPerm), ("shared", .writePerm)]
      sync := [.atomic]
      interference := ["others may write"] } =
    ["shared"] := by native_decide

/-- The crash-survival declaration for a persistence contract (034 12). -/
def exCrashSurvival : InvCrashSurvival :=
  { contract := "buffer/write", survivors := ["buffer"] }

end Examples

end L0
