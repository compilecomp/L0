/- CEP:FILE: L0/Protocol.lean
CEP:WHAT: The L0 protocol verification architecture (L0-FOUNDATION-031):
  state machines with data guards/updates and declared refusal classes, a
  deterministic step returning classified verdicts, trace replay and
  acceptance, fuel-bounded reachability with replay-validated counterexamples,
  inductive invariant checking, finite-trace temporal contracts with a
  four-valued fairness-dependent verdict, bounded refinement, participant
  role rules, action pre/postcondition contracts, and collect-discovery
  candidates carried as unverified data.
CEP:WHY: design.md L0-FOUNDATION-031 requires protocols to be treated as
  formally constrained interactions over time: explicit enabling conditions
  per transition, invalid transitions classified rather than collapsed (§5.3),
  liveness reported fairness-dependent, and every violation checkable.
CEP:CLASS: CEP-2
CEP:STATUS: complete
CEP:FAILURE: Total functions; every analysis returns an explicit verdict,
  option, or counterexample record; no panics, no partial functions.
CEP:ASSUMES: Lean 4 core only; state spaces are finite models supplied by the
  caller; reachability and refinement results are fuel-bounded and reported as
  bounded results, never as unbounded claims.
CEP:COST: psmStep, psmReplay, psmTraceAccept are O(transitions * trace length);
  psmFindViolation and psmCheckInvariant are O(events^fuel) worst case;
  psmAcceptedTracesUpTo and psmRefines are O(events^(fuel+1)); ptcEval is
  O(trace length).
CEP:EVIDENCE: design.md L0-FOUNDATION-031 sections 2, 4, 5, 7, 8, 9, 12, 15,
  16, 22 and obligations PO-031-001..PO-031-005, PO-031-014, and the
  requirement list items 3, 8, 14 (message validity beyond the modeled
  fragment remains a Known Limitation); module theorems and examples.
-/

import L0.Basic

namespace L0

set_option maxRecDepth 4000000

/-! ## Protocol state machines (design.md §2, §4, §5) -/

/-- The declared refusal class of a guard (design.md §5.3): `plain` guards
are ordinary enabling conditions; `expiry` guards encode deadline,
retry-bound, or session-expiry conditions; `authorization` guards encode
permission conditions. The classes are declared data, never inferred. -/
inductive PsmGuardKind where
  | plain
  | expiry
  | authorization
deriving DecidableEq, Repr

/-- A protocol transition: an event tag, a guard predicate carried as data,
the guard's declared refusal class, and a total state update. The guard is
the transition's explicit enabling condition (design.md §2.2, §5); the
refusal class says which category of condition the guard encodes, so a
refused transition can be classified (design.md §5.3); the update is the
declared effect. -/
structure PsmTransition (σ : Type) where
  tag : Nat
  guard : σ → Bool
  gkind : PsmGuardKind
  update : σ → σ

/-- A protocol state machine: initial, accepting, and error states plus the
guarded transition relation (design.md §2.1, §4.1). Accepting and error states
are kept distinct so terminal outcomes are not collapsed into one generic
terminal state. -/
structure PsmMachine (σ : Type) where
  initial : List σ
  accepting : List σ
  error : List σ
  transitions : List (PsmTransition σ)

/-- Distinct event tags: a syntactic sufficient condition for the machine to
have at most one transition per event label. -/
def psmTagsDistinct : List Nat → Bool
  | [] => true
  | t :: ts => !ts.contains t && psmTagsDistinct ts

/-- Structural well-formedness (PO-031-001): nonempty initial states,
distinct event tags, accepting and error states disjoint, and no initial
state in the error set. -/
def PsmMachine.wf [BEq σ] (m : PsmMachine σ) : Bool :=
  !m.initial.isEmpty
  && psmTagsDistinct (m.transitions.map (·.tag))
  && !m.accepting.any (fun a => m.error.contains a)
  && m.initial.all (fun s => !m.error.contains s)

/-- Semantic determinism of the transition relation: two transitions sharing
a tag that are both enabled at a state must agree on the update (design.md
§2.2: nondeterminism must be explicit, never accidental). -/
def PsmMachine.det (m : PsmMachine σ) : Prop :=
  ∀ t1 ∈ m.transitions, ∀ t2 ∈ m.transitions, t1.tag = t2.tag →
    ∀ s, t1.guard s = true → t2.guard s = true → t1.update s = t2.update s

/-! ## The classified deterministic step function (design.md §2.2, §2.3, §5.3) -/

/-- First-match step over a transition list: the first transition whose guard
holds and whose tag matches fires; otherwise `none`. -/
def psmStepList : List (PsmTransition σ) → σ → Nat → Option σ
  | [], _, _ => none
  | t :: ts, s, e =>
      if t.guard s && t.tag == e then some (t.update s) else psmStepList ts s e

/-- Why a step is refused (design.md §5.3): the invalid-transition categories
of the modeled fragment, kept distinct rather than collapsed into one failure
value. An event no transition carries is an illegal action for any state; a
carried transition whose guard fails is refused by its declared guard class —
a plain guard reports a disabled transition, an expiry guard an expired
condition, an authorization guard an unauthorized actor. -/
inductive InvalidKind where
  | illegalTransition
  | guardDisabled
  | guardExpired
  | unauthorized
deriving DecidableEq, Repr

/-- The classified result of one protocol step: the successor state, or the
explicit refusal class (design.md §5.3). -/
inductive PsmStepResult (σ : Type) where
  | step (s : σ)
  | invalid (kind : InvalidKind)
deriving DecidableEq, Repr

/-- The refusal kind a disabled guard reports, by its declared class. -/
def psmRefusalKind (gk : PsmGuardKind) : InvalidKind :=
  match gk with
  | .plain => .guardDisabled
  | .expiry => .guardExpired
  | .authorization => .unauthorized

/-- The classified machine step: deterministic by construction (first
matching transition); a refused step is classified instead of collapsed into
`none` (design.md §2.3, §5.3). -/
def psmStep (m : PsmMachine σ) (s : σ) (e : Nat) : PsmStepResult σ :=
  match m.transitions.find? (fun t => t.tag == e && t.guard s) with
  | some t => .step (t.update s)
  | none =>
    match m.transitions.find? (fun t => t.tag == e) with
    | none => .invalid .illegalTransition
    | some t => .invalid (psmRefusalKind t.gkind)

/-- The relational view of one step: some enabled transition with tag `e`
moves `s` to `s'`. -/
def PsmStepRel (m : PsmMachine σ) (s : σ) (e : Nat) (s' : σ) : Prop :=
  ∃ t, t ∈ m.transitions ∧ t.tag = e ∧ t.guard s = true ∧ t.update s = s'

/-- Step determinism: under the `det` well-formedness condition the
transition relation has at most one target for each state and event. -/
theorem psmStep_deterministic (m : PsmMachine σ) (hdet : m.det) (s : σ) (e : Nat)
    (s1 s2 : σ) (h1 : PsmStepRel m s e s1) (h2 : PsmStepRel m s e s2) : s1 = s2 := by
  obtain ⟨t1, hm1, ht1, hg1, hn1⟩ := h1
  obtain ⟨t2, hm2, ht2, hg2, hn2⟩ := h2
  have hagree := hdet t1 hm1 t2 hm2 (ht1.trans ht2.symm) s hg1 hg2
  rw [← hn1, ← hn2]
  exact hagree

/-- Enabled-event check (design.md §2.3): an event is enabled at `s` when
some transition with that tag passes its guard there. -/
def psmIsEnabled (m : PsmMachine σ) (s : σ) (e : Nat) : Bool :=
  m.transitions.any (fun t => t.tag == e && t.guard s)

/-- A state is stuck — a deadlock candidate (design.md §9) — when no
transition guard holds there; blocking is a defect only relative to the
declared contract. -/
def psmIsStuck (m : PsmMachine σ) (s : σ) : Bool :=
  !m.transitions.any (fun t => t.guard s)

/-! ## Traces, replay, and acceptance (design.md §2, §12.3, §16) -/

/-- Replay an event trace from a state: `none` marks the first refused
step; the result is the final state (replay checking, design.md §16.1). -/
def psmReplay (m : PsmMachine σ) (s : σ) : List Nat → Option σ
  | [] => some s
  | e :: es =>
      match psmStep m s e with
      | .step s' => psmReplay m s' es
      | .invalid _ => none

/-- The state sequence of a run: execution stops at the first refused
step. -/
def psmRun (m : PsmMachine σ) (s : σ) : List Nat → List σ
  | [] => [s]
  | e :: es =>
      match psmStep m s e with
      | .step s' => s :: psmRun m s' es
      | .invalid _ => [s]

/-- Trace acceptance (design.md §4.1): a trace is accepted when it replays
from `s` without a disabled event and ends in an accepting state. -/
def psmTraceAccept [BEq σ] (m : PsmMachine σ) (s : σ) (tr : List Nat) : Bool :=
  match psmReplay m s tr with
  | none => false
  | some fin => m.accepting.contains fin

/-- A machine accepts a trace when some initial state accepts it. -/
def psmMachineAccepts [BEq σ] (m : PsmMachine σ) (tr : List Nat) : Bool :=
  m.initial.any (fun s => psmTraceAccept m s tr)

/-! ## Fuel-bounded reachability and counterexamples (design.md §15, §16) -/

/-- Depth-first, fuel-bounded search for a state satisfying `bad`, trying the
event list in order; returns the witnessing event trace. The search is
bounded: absence of a result within `fuel` steps is not an unbounded claim
(design.md §15.5). -/
def psmFindViolation (m : PsmMachine σ) (events : List Nat) (bad : σ → Bool) :
    Nat → σ → Option (List Nat)
  | 0, s => if bad s then some [] else none
  | fuel + 1, s =>
      if bad s then some []
      else
        events.findSome? (fun e =>
          match psmStep m s e with
          | .invalid _ => none
          | .step s' => (psmFindViolation m events bad fuel s').map (fun tr => e :: tr))

/-- A protocol counterexample (design.md §16): the start state, the event
trace, and the identity of the violated property. -/
structure PsmCounterexample (σ : Type) where
  start : σ
  events : List Nat
  violated : String
deriving DecidableEq, Repr

/-- Counterexample validation by replay (design.md §16.1): the trace must be
executable from the start state and must actually reach a state that fails
the checked property; otherwise the record is not evidence. -/
def PsmCounterexample.validate (m : PsmMachine σ) (bad : σ → Bool)
    (c : PsmCounterexample σ) : Bool :=
  match psmReplay m c.start c.events with
  | none => false
  | some fin => bad fin

/-! ## Reachability and invariants (design.md §7, PO-031-004) -/

/-- Reachable states: an initial state, or the result of an enabled
transition from a reachable state. -/
inductive PsmReachable (m : PsmMachine σ) : σ → Prop
  | init (s : σ) (h : s ∈ m.initial) : PsmReachable m s
  | step (s : σ) (hr : PsmReachable m s) (t : PsmTransition σ)
      (ht : t ∈ m.transitions) (hg : t.guard s = true) (s' : σ)
      (hn : s' = t.update s) : PsmReachable m s'

/-- Inductive invariant soundness: if every initial state satisfies `inv` and
every enabled transition preserves it, then every reachable state satisfies
it (design.md §7, PO-031-004). -/
theorem psm_invariant_sound (m : PsmMachine σ) (inv : σ → Bool)
    (h0 : ∀ s ∈ m.initial, inv s = true)
    (hstep : ∀ t ∈ m.transitions, ∀ s, inv s = true → t.guard s = true →
      inv (t.update s) = true)
    {s : σ} (hr : PsmReachable m s) : inv s = true := by
  induction hr with
  | init s h => exact h0 s h
  | @step s hr t ht hg s' hn ih =>
      rw [hn]
      exact hstep t ht s ih hg

/-! ## Verification verdicts (design.md §22) -/

/-- Outcomes of bounded protocol analyses (design.md §22): a bounded proof, a
confirmed violation with its trace, an inconclusive result, or an invalid
model. A bounded proof is never an unbounded safety claim (PO-031-014). -/
inductive PsmVerdict where
  | boundedProof (bound : Nat)
  | confirmedViolation (trace : List Nat)
  | unknown
  | invalidModel
deriving DecidableEq, Repr

/-- Bounded invariant check: search from every initial state for a state
violating `inv`; the result is honestly bounded when nothing is found
(design.md §15.5, §22). -/
def psmCheckInvariant (m : PsmMachine σ) (events : List Nat)
    (inv : σ → Bool) (fuel : Nat) : PsmVerdict :=
  if m.initial.isEmpty then .invalidModel
  else
    match m.initial.findSome? (fun s =>
      psmFindViolation m events (fun x => !inv x) fuel s) with
    | none => .boundedProof fuel
    | some tr => .confirmedViolation tr

/-! ## Temporal protocol contracts (design.md §8) -/

/-- A finite protocol trace with an explicit completion flag: a completed
finite execution is distinguished from a truncated prefix (design.md §2,
§8.5). -/
structure PtcTrace (σ : Type) where
  states : List σ
  completed : Bool

/-- The three-valued verdict for finite traces, extended with the honest
limitation for liveness-shaped contracts without a declared fairness
profile (design.md §8.5, §9.1): satisfied, violated, fairness-dependent,
or unknown because the outcome depends on unobserved future events. -/
inductive PtcVerdict where
  | satisfied
  | violated
  | fairnessDependent
  | unknown
deriving DecidableEq, Repr

/-- Temporal contract kinds (design.md §8.2..§8.4): safety (always p),
liveness (eventually q), bounded (q within k steps), and response (every a is
followed by b at the same or a later state). -/
inductive PtcKind (σ : Type) where
  | safety : (σ → Bool) → PtcKind σ
  | liveness : (σ → Bool) → PtcKind σ
  | bounded : (σ → Bool) → Nat → PtcKind σ
  | response : (σ → Bool) → (σ → Bool) → PtcKind σ

/-- A temporal contract: identity, temporal kind, declared assumptions
(the TC structure of design.md §8.1), and the optional fairness attachment
(design.md §9.1): the name of the fairness profile under which a
liveness-shaped obligation is claimed. Fairness assumptions must be attached
to the specific transition or actor they govern; the name here references
that declared profile. A contract without an attachment leaves liveness
claims honest only when reported as fairness-dependent. -/
structure PtcContract (σ : Type) where
  ident : String
  kind : PtcKind σ
  assumptions : List String
  fairness : Option String := none

/-- Response scan: every state satisfying the trigger `a` has `b` at itself
or some later state of the trace. -/
def ptcResponseOk (a b : σ → Bool) : List σ → Bool
  | [] => true
  | s :: ss => ptcResponseOk a b ss && (!a s || b s || ss.any b)

/-- Finite-trace evaluation of a temporal kind. Safety is finitely refutable
and holds on a trace when no bad state occurs; liveness and response are
violated only on completed traces; bounded contracts are violated once enough
steps have been observed without the outcome (design.md §8.5). -/
def ptcEvalKind : PtcKind σ → PtcTrace σ → PtcVerdict
  | .safety p, t =>
      match t.states.any (fun s => !p s) with
      | true => .violated
      | false => .satisfied
  | .liveness q, t =>
      match t.states.any q with
      | true => .satisfied
      | false =>
          match t.completed with
          | true => .violated
          | false => .unknown
  | .bounded q k, t =>
      match (t.states.take (k + 1)).any q with
      | true => .satisfied
      | false =>
          match decide (t.states.length > k) with
          | true => .violated
          | false => .unknown
  | .response a b, t =>
      match ptcResponseOk a b t.states with
      | true => .satisfied
      | false =>
          match t.completed with
          | true => .violated
          | false => .unknown

/-- Whether a contract kind is liveness-shaped (design.md §8.3, §8.4):
satisfaction of liveness and response contracts on an incomplete trace
depends on unobserved future events; safety and bounded contracts are
finitely decidable on every trace. -/
def PtcKind.isLivenessShaped : PtcKind σ → Bool
  | .safety _ => false
  | .liveness _ => true
  | .bounded _ _ => false
  | .response _ _ => true

/-- Evaluate a temporal contract on a finite trace (design.md §8.5, §9.1).
A liveness-shaped contract whose outcome on an incomplete trace depends on
unobserved future events is reported as fairness-dependent when no fairness
profile is attached — the honest limitation that a proof depending on
eventual delivery cannot certify liveness under an unrestricted model. A
contract that declares its fairness profile reports the plain verdict. -/
def ptcEval (c : PtcContract σ) (t : PtcTrace σ) : PtcVerdict :=
  match ptcEvalKind c.kind t, c.kind.isLivenessShaped, c.fairness with
  | .unknown, true, none => .fairnessDependent
  | v, _, _ => v

/-- Temporal-evaluation determinism: the verdict is a function of the trace's
states and completion flag alone, not of how the trace was produced. -/
theorem ptcEval_det (c : PtcContract σ) (t1 t2 : PtcTrace σ)
    (h1 : t1.states = t2.states) (h2 : t1.completed = t2.completed) :
    ptcEval c t1 = ptcEval c t2 := by
  obtain ⟨st1, k1⟩ := t1
  obtain ⟨st2, k2⟩ := t2
  have e1 : st1 = st2 := h1
  have e2 : k1 = k2 := h2
  simp only [ptcEval]
  rw [e1, e2]

/-- A safety violation always has a finite bad prefix containing a state
that fails the property (design.md §8.2). -/
theorem ptc_safety_bad_prefix (p : σ → Bool) (sts : List σ) (fin : Bool)
    (h : ptcEvalKind (.safety p) { states := sts, completed := fin } = .violated) :
    ∃ pre suf s, sts = pre ++ [s] ++ suf ∧ p s = false := by
  induction sts with
  | nil => exact absurd h (by simp [ptcEvalKind])
  | cons s ss ih =>
      simp only [ptcEvalKind, List.any_cons] at h
      cases hps : p s with
      | false => exact ⟨[], ss, s, rfl, hps⟩
      | true =>
          rw [hps, Bool.not_true, Bool.false_or] at h
          obtain ⟨pre, suf, s', hsplit, hp⟩ := ih h
          exact ⟨s :: pre, suf, s', by rw [hsplit]; simp, hp⟩

/-! ## A reference session protocol (design.md §10.1, §4.2) -/

/-- Session control states (the lifecycle of design.md §10.1). -/
inductive PsmCtrl where
  | new | initialized | authenticating | active | closing
  | closed | rejected | expired | failed
deriving DecidableEq, BEq, Repr

/-- The declared retry bound for one authentication phase. -/
def psmMaxAttempts : Nat := 3

/-- An extended session state: control state, the retry counter, and the
actor's administrative clearance, as protocol variables (design.md §4.2).
The clearance is a permission condition consulted only by the
authorization-guarded administrative transition. -/
structure PsmSessionState where
  ctrl : PsmCtrl
  attempts : Nat
  cleared : Bool
deriving DecidableEq, BEq, Repr

/-- The initial session state. -/
def psmSessionInitial : PsmSessionState :=
  { ctrl := .new, attempts := 0, cleared := false }

/-- The retry invariant: the counter never exceeds the declared bound
(design.md §7). -/
def psmSessionInv (s : PsmSessionState) : Bool :=
  decide (s.attempts ≤ psmMaxAttempts)

/-- Session event tag: initialize the session. -/
def psmEvInit : Nat := 0
/-- Session event tag: start authentication. -/
def psmEvAuth : Nat := 1
/-- Session event tag: grant access. -/
def psmEvGrant : Nat := 2
/-- Session event tag: reject authentication. -/
def psmEvReject : Nat := 3
/-- Session event tag: retry authentication. -/
def psmEvRetry : Nat := 4
/-- Session event tag: begin closing. -/
def psmEvClose : Nat := 5
/-- Session event tag: complete closing. -/
def psmEvShut : Nat := 6
/-- Session event tag: expire the session. -/
def psmEvTimeout : Nat := 7
/-- Session event tag: fail the session. -/
def psmEvFail : Nat := 8
/-- Session event tag: administratively suspend an active session (guarded
by the actor's administrative clearance). -/
def psmEvAdminSuspend : Nat := 9

/-- The event alphabet of the session protocol. -/
def psmEventTags : List Nat :=
  [psmEvInit, psmEvAuth, psmEvGrant, psmEvReject, psmEvRetry, psmEvClose,
   psmEvShut, psmEvTimeout, psmEvFail, psmEvAdminSuspend]

/-- Guard: the control state must be `c`. -/
def psmCtrlGuard (c : PsmCtrl) (s : PsmSessionState) : Bool := s.ctrl == c

/-- Guard for one more authentication retry: still authenticating and the
retry bound has not been reached; a bound condition, so its refusal class is
expiry. -/
def psmSessionRetryGuard (s : PsmSessionState) : Bool :=
  s.ctrl == .authenticating && decide (s.attempts < psmMaxAttempts)

/-- Authorization guard for the administrative suspension: the session must
be active and the actor must hold the administrative clearance; a permission
condition, so its refusal class is unauthorized. -/
def psmSessionAdminGuard (s : PsmSessionState) : Bool :=
  s.ctrl == .active && s.cleared

/-- The session transitions. Every transition that leaves the authentication
phase resets the retry counter; only the retry transition increments it, and
only under its guard. Each transition declares its guard's refusal class
(design.md §5.3). -/
def psmSessionTransitions : List (PsmTransition PsmSessionState) :=
  [ { tag := psmEvInit, guard := psmCtrlGuard .new, gkind := .plain,
      update := fun s => { s with ctrl := .initialized, attempts := 0 } }
  , { tag := psmEvAuth, guard := psmCtrlGuard .initialized, gkind := .plain,
      update := fun s => { s with ctrl := .authenticating, attempts := 0 } }
  , { tag := psmEvGrant, guard := psmCtrlGuard .authenticating, gkind := .plain,
      update := fun s => { s with ctrl := .active, attempts := 0 } }
  , { tag := psmEvReject, guard := psmCtrlGuard .authenticating, gkind := .plain,
      update := fun s => { s with ctrl := .rejected, attempts := 0 } }
  , { tag := psmEvRetry, guard := psmSessionRetryGuard, gkind := .expiry,
      update := fun s => { s with ctrl := .authenticating, attempts := s.attempts + 1 } }
  , { tag := psmEvClose, guard := psmCtrlGuard .active, gkind := .plain,
      update := fun s => { s with ctrl := .closing, attempts := 0 } }
  , { tag := psmEvShut, guard := psmCtrlGuard .closing, gkind := .plain,
      update := fun s => { s with ctrl := .closed, attempts := 0 } }
  , { tag := psmEvTimeout, guard := psmCtrlGuard .active, gkind := .plain,
      update := fun s => { s with ctrl := .expired, attempts := 0 } }
  , { tag := psmEvFail, guard := psmCtrlGuard .active, gkind := .plain,
      update := fun s => { s with ctrl := .failed, attempts := 0 } }
  , { tag := psmEvAdminSuspend, guard := psmSessionAdminGuard, gkind := .authorization,
      update := fun s => { s with ctrl := .closing, attempts := 0 } } ]

/-- The session protocol machine: accepting states are the graceful outcomes
(closed, rejected); error states are expiry and failure; distinct terminal
outcomes are not collapsed (design.md §4.1). -/
def psmSessionMachine : PsmMachine PsmSessionState :=
  { initial := [psmSessionInitial]
    accepting := [{ ctrl := .closed, attempts := 0, cleared := false },
                  { ctrl := .rejected, attempts := 0, cleared := false }]
    error := [{ ctrl := .expired, attempts := 0, cleared := false },
              { ctrl := .failed, attempts := 0, cleared := false }]
    transitions := psmSessionTransitions }

example : psmSessionMachine.wf = true := by decide

example : psmStep psmSessionMachine psmSessionInitial psmEvInit
    = .step { ctrl := .initialized, attempts := 0, cleared := false } := by decide

example : psmStep psmSessionMachine { ctrl := .active, attempts := 2, cleared := false }
    psmEvGrant = .invalid .guardDisabled := by decide

example : psmIsStuck psmSessionMachine
    { ctrl := .closed, attempts := 0, cleared := false } = true := by
  decide

/-- A refused step is classified, not collapsed (design.md §5.3): an event
no transition carries is an illegal transition; a carried transition whose
plain guard fails reports a disabled transition; the retry-bound guard
reports an expired condition; the administrative authorization guard reports
an unauthorized actor. The authorized administrative actor steps through. -/
example :
    psmStep psmSessionMachine psmSessionInitial 99 = .invalid .illegalTransition
      ∧ psmStep psmSessionMachine { ctrl := .active, attempts := 2, cleared := false }
          psmEvInit = .invalid .guardDisabled
      ∧ psmStep psmSessionMachine
          { ctrl := .authenticating, attempts := psmMaxAttempts, cleared := false }
          psmEvRetry = .invalid .guardExpired
      ∧ psmStep psmSessionMachine { ctrl := .active, attempts := 0, cleared := false }
          psmEvAdminSuspend = .invalid .unauthorized
      ∧ psmStep psmSessionMachine { ctrl := .active, attempts := 0, cleared := true }
          psmEvAdminSuspend = .step { ctrl := .closing, attempts := 0, cleared := true } := by
  decide

/-- Every session transition preserves the retry bound invariant. -/
theorem psmSession_inv_preserved : ∀ t ∈ psmSessionTransitions,
    ∀ s, psmSessionInv s = true → t.guard s = true →
    psmSessionInv (t.update s) = true := by
  intro t ht s hinv hg
  simp [psmSessionTransitions] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp [psmSessionInv, psmMaxAttempts, psmCtrlGuard, psmSessionRetryGuard,
      psmSessionAdminGuard] at hinv hg ⊢
  all_goals
    try obtain ⟨_, hlt⟩ := hg
  all_goals
    try have hlt' : s.attempts < 3 := of_decide_eq_true hlt
  all_goals first
    | omega
    | rfl

/-- Every state reachable in the session protocol respects the retry bound
(PO-031-004 instantiated on the reference model). -/
theorem psmSession_inv_reachable (s : PsmSessionState)
    (hr : PsmReachable psmSessionMachine s) : s.attempts ≤ psmMaxAttempts := by
  have h0 : ∀ x ∈ psmSessionMachine.initial, psmSessionInv x = true := by
    intro x hx
    simp only [psmSessionMachine, List.mem_singleton] at hx
    subst hx
    simp [psmSessionInv, psmMaxAttempts, psmSessionInitial]
  have h :=
    psm_invariant_sound psmSessionMachine psmSessionInv h0 psmSession_inv_preserved hr
  exact of_decide_eq_true h

/-- The failure property used by the counterexample demonstration. -/
def psmIsFailed (s : PsmSessionState) : Bool := s.ctrl == .failed

/-- The counterexample discovered by bounded search, validated by replay:
the discovered trace is executable and actually reaches a failed state
(design.md §16.1). -/
example : PsmCounterexample.validate psmSessionMachine psmIsFailed
    { start := psmSessionInitial
      events := (psmFindViolation psmSessionMachine psmEventTags psmIsFailed 8
        psmSessionInitial).getD []
      violated := "failed-terminal-reached" } = true := by
  decide

/-- The bounded invariant check finds no violating state within the bound;
it reports a bounded proof, not an unbounded one (design.md §22). -/
example : psmCheckInvariant psmSessionMachine psmEventTags psmSessionInv 6
    = .boundedProof 6 := by
  decide

example : psmTraceAccept psmSessionMachine psmSessionInitial
    [psmEvInit, psmEvAuth, psmEvGrant, psmEvClose, psmEvShut] = true := by decide

example : psmTraceAccept psmSessionMachine psmSessionInitial
    [psmEvAuth, psmEvInit] = false := by decide

/-- The session contract: every completed session eventually reaches a
closed state (design.md §8.3). -/
def ptcSessionClosed : PtcContract PsmSessionState :=
  { ident := "eventually-closed"
    kind := .liveness (fun s => s.ctrl == .closed)
    assumptions := ["session completes"] }

example : ptcEval ptcSessionClosed
    { states := psmRun psmSessionMachine psmSessionInitial
        [psmEvInit, psmEvAuth, psmEvGrant, psmEvClose, psmEvShut], completed := true }
    = .satisfied := by decide

/-- A truncated run without a declared fairness profile is reported as
fairness-dependent, not as an unconditional guarantee (design.md §8.5,
§9.1): the outcome depends on future events and on the undeclared fairness
of the scheduler. -/
example : ptcEval ptcSessionClosed
    { states := psmRun psmSessionMachine psmSessionInitial [psmEvInit, psmEvAuth],
      completed := false }
    = .fairnessDependent := by decide

/-- The same liveness contract with an explicit fairness attachment
(design.md §9.1): the dependence is disclosed through the declared profile,
so the evaluation reports the plain unknown for the truncated run instead of
the fairness-dependent flag. -/
def ptcSessionClosedFair : PtcContract PsmSessionState :=
  { ident := "eventually-closed-under-fairness"
    kind := .liveness (fun s => s.ctrl == .closed)
    assumptions := ["session completes"]
    fairness := some "session-scheduler-fairness" }

example : ptcEval ptcSessionClosedFair
    { states := psmRun psmSessionMachine psmSessionInitial [psmEvInit, psmEvAuth],
      completed := false }
    = .unknown
    ∧ ptcEval ptcSessionClosedFair
        { states := psmRun psmSessionMachine psmSessionInitial
            [psmEvInit, psmEvAuth, psmEvGrant, psmEvClose, psmEvShut], completed := true }
      = .satisfied := by decide

/-- A bounded contract is violated once enough steps are observed without
the outcome (design.md §8.4). -/
example : ptcEval
    { ident := "closed-within-2", kind := .bounded (fun s => s.ctrl == .closed) 2,
      assumptions := [] }
    { states := psmRun psmSessionMachine psmSessionInitial
        [psmEvInit, psmEvAuth, psmEvGrant, psmEvClose, psmEvShut], completed := true }
    = .violated := by decide

/-- The retry bound as a safety contract holds on a run with maximum
retries (design.md §8.2). -/
example : ptcEval { ident := "attempts-bound", kind := .safety psmSessionInv,
                    assumptions := [] }
    { states := psmRun psmSessionMachine psmSessionInitial
        [psmEvInit, psmEvAuth, psmEvRetry, psmEvRetry, psmEvRetry, psmEvReject],
      completed := true }
    = .satisfied := by decide

/-- A response contract: every closing state is followed by a closed state
at the same or a later position (design.md §8.4). -/
example : ptcEval
    { ident := "close-response",
      kind := .response (fun s => s.ctrl == .closing) (fun s => s.ctrl == .closed),
      assumptions := [] }
    { states := psmRun psmSessionMachine psmSessionInitial
        [psmEvInit, psmEvAuth, psmEvGrant, psmEvClose, psmEvShut], completed := true }
    = .satisfied := by decide

/-! ## Refinement and conformance (design.md §12) -/

/-- All event traces of length at most `fuel` over the alphabet, in
length-lexicographic order. -/
def psmAllTracesUpTo (events : List Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | fuel + 1 =>
      psmAllTracesUpTo events fuel
        ++ (psmAllTracesUpTo events fuel).flatMap
            (fun tr => events.map (fun e => tr ++ [e]))

/-- The traces of length at most `fuel` accepted by the machine. -/
def psmAcceptedTracesUpTo [BEq σ] (m : PsmMachine σ) (events : List Nat)
    (fuel : Nat) : List (List Nat) :=
  (psmAllTracesUpTo events fuel).filter (psmMachineAccepts m)

/-- The first list element rejected by `accepts`, if any. -/
def psmFirstNotAccepted (accepts : List Nat → Bool) : List (List Nat) → Option (List Nat)
  | [] => none
  | tr :: trs =>
      match accepts tr with
      | true => psmFirstNotAccepted accepts trs
      | false => some tr

/-- Conformance verdicts (design.md §12.2, §22): bounded trace-inclusion
conformance, a confirmed violation with the offending trace, or an invalid
model. A weaker bounded result is never reported as exact equivalence. -/
inductive PsmConformanceVerdict where
  | refinesBounded (bound : Nat)
  | refineViolation (trace : List Nat)
  | invalidModel
deriving DecidableEq, Repr

/-- Bounded trace-inclusion refinement: every trace the concrete machine
`mc` accepts within `fuel` steps is also accepted by the abstract machine
`ma` (design.md §12). The result is bounded and says nothing about longer
traces. -/
def psmRefines [BEq σ] (mc ma : PsmMachine σ) (events : List Nat) (fuel : Nat) :
    PsmConformanceVerdict :=
  match mc.initial.isEmpty || ma.initial.isEmpty with
  | true => .invalidModel
  | false =>
      match psmFirstNotAccepted (psmMachineAccepts ma)
          (psmAcceptedTracesUpTo mc events fuel) with
      | none => .refinesBounded fuel
      | some tr => .refineViolation tr

/-- Refinement-checker determinism: the verdict depends only on the abstract
machine's acceptance behavior on traces, not on its internal representation
(design.md §12.3). -/
theorem psmRefines_deterministic [BEq σ] (mc ma ma' : PsmMachine σ)
    (events : List Nat) (fuel : Nat)
    (hne : ma.initial.isEmpty = ma'.initial.isEmpty)
    (hacc : ∀ tr, psmMachineAccepts ma tr = psmMachineAccepts ma' tr) :
    psmRefines mc ma events fuel = psmRefines mc ma' events fuel := by
  have hext : ∀ (f g : List Nat → Bool), (∀ tr, f tr = g tr) →
      ∀ l, psmFirstNotAccepted f l = psmFirstNotAccepted g l := by
    intro f g hf l
    induction l with
    | nil => rfl
    | cons tr l ih =>
        simp only [psmFirstNotAccepted]
        rw [hf tr]
        cases hg : g tr with
        | true => exact ih
        | false => rfl
  have h := hext (psmMachineAccepts ma) (psmMachineAccepts ma') hacc
    (psmAcceptedTracesUpTo mc events fuel)
  simp only [psmRefines, hne]
  rw [h]

/-- Trace inclusion is transitive: a preorder on bounded trace sets
(design.md §12). -/
theorem psmTraceIncl_trans {σ1 σ2 σ3 : Type} [BEq σ1] [BEq σ2] [BEq σ3]
    (m1 : PsmMachine σ1) (m2 : PsmMachine σ2) (m3 : PsmMachine σ3)
    (events : List Nat) (fuel : Nat)
    (h12 : ∀ tr ∈ psmAcceptedTracesUpTo m1 events fuel,
      tr ∈ psmAcceptedTracesUpTo m2 events fuel)
    (h23 : ∀ tr ∈ psmAcceptedTracesUpTo m2 events fuel,
      tr ∈ psmAcceptedTracesUpTo m3 events fuel) :
    ∀ tr ∈ psmAcceptedTracesUpTo m1 events fuel,
      tr ∈ psmAcceptedTracesUpTo m3 events fuel :=
  fun tr h => h23 tr (h12 tr h)

/-- A concrete session implementation without the retry action. -/
def psmSessionNoRetry : PsmMachine PsmSessionState :=
  { psmSessionMachine with
      transitions := psmSessionTransitions.filter (fun t => !(t.tag == psmEvRetry)) }

/-- The abstract session specification: every terminal outcome is accepting. -/
def psmSessionAbstractMachine : PsmMachine PsmSessionState :=
  { psmSessionMachine with
      accepting := [{ ctrl := .closed, attempts := 0, cleared := false },
        { ctrl := .rejected, attempts := 0, cleared := false },
        { ctrl := .expired, attempts := 0, cleared := false },
        { ctrl := .failed, attempts := 0, cleared := false }]
      error := [] }

example : psmRefines psmSessionNoRetry psmSessionMachine psmEventTags 4
    = .refinesBounded 4 := by decide

example : psmRefines psmSessionMachine psmSessionAbstractMachine psmEventTags 4
    = .refinesBounded 4 := by decide

/-- Trace inclusion is transitive on the reference machines: the no-retry
implementation refines the full protocol, which refines the abstract
specification, hence so does the no-retry implementation. -/
example : psmRefines psmSessionNoRetry psmSessionAbstractMachine psmEventTags 4
    = .refinesBounded 4 := by decide

/-- A confirmed conformance violation: the full protocol accepts a
retry-then-reject trace that the no-retry implementation forbids; the
offending trace is reported as evidence (design.md §12, §16). -/
example : psmRefines psmSessionMachine psmSessionNoRetry psmEventTags 4
    = .refineViolation [psmEvInit, psmEvAuth, psmEvRetry, psmEvReject] := by decide

/-! ## Participants and role rules (spec requirement 8) -/

/-- A protocol participant (spec §8): identity, role, declared
permissions, and responsibilities within the modeled scope. -/
structure PsmParticipant where
  ident : String
  role : String
  permissions : List String
deriving DecidableEq, Repr

/-- A role rule (spec §8): one participant's authority to emit one event
of the machine's event alphabet. -/
structure PsmRoleRule where
  participant : String
  event : Nat
deriving DecidableEq, Repr

/-- Role checking (spec requirement 8, invalid-sequence detection 6): every
emission of a traced run must come from a participant whose role rule
authorizes the event; unauthorized emissions are invalid interaction
sequences even when the machine step itself succeeds. -/
def psmRolesOk (rules : List PsmRoleRule) (emitted : List (String × Nat)) : Bool :=
  emitted.all (fun p => rules.any (fun r => r.participant == p.1 && r.event == p.2))

/-! ## Action preconditions and postconditions (spec requirement 3) -/

/-- An action contract (spec requirement 3): the precondition a state must
satisfy before the action fires and the postcondition the following state
must satisfy. Pairs whose precondition fails are outside the action's
scope and impose no obligation. -/
structure PsmActionContract (σ : Type) where
  pre : σ → Bool
  post : σ → Bool

/-- Action-contract scan (spec requirement 3): violations are consecutive
state pairs where the precondition holds and the postcondition fails on
the successor. -/
def psmActionViolations (c : PsmActionContract σ) : List σ → List (σ × σ)
  | [] => []
  | [_] => []
  | s1 :: s2 :: rest =>
    let tail := psmActionViolations c (s2 :: rest)
    if c.pre s1 && !c.post s2 then (s1, s2) :: tail else tail

/-! ## Protocol discovery through collect (spec requirement 14) -/

/-- A discovered protocol candidate (spec requirement 14): a transition
proposed by `collect` over a declared search domain, carried with the
source that proposed it and the evidence of the proposal. -/
structure PsmCandidate where
  event : Nat
  source : String
  evidence : String
deriving DecidableEq, Repr

/-- A discovery report (spec requirement 14): candidates are carried as
data alongside the verified machine, never merged into it. -/
inductive PsmDiscovery where
  | noCandidates
  | candidates (cs : List PsmCandidate)
deriving DecidableEq, Repr

/-- Verified status of a discovery report (spec requirement 14): only an
empty report is verified; discovered candidates are unverified conclusions
until independently checked through the machine's well-formedness,
determinism, and invariant machinery. -/
def psmDiscoveryVerified : PsmDiscovery → Bool
  | .noCandidates => true
  | .candidates _ => false

/-- Discovered candidates are never verified by the discovery itself
(spec requirement 14). -/
theorem psmDiscovery_candidates_unverified (cs : List PsmCandidate) :
    psmDiscoveryVerified (.candidates cs) = false := rfl

/-- Representative cases (spec requirements 3, 6, 8, 14): authorized and
unauthorized emissions, an in-scope postcondition violation, and the
unverified status of a nonempty discovery report. -/
example :
    psmRolesOk [{ participant := "client", event := psmEvAuth }]
        [("client", psmEvAuth)]
    ∧ !psmRolesOk [{ participant := "client", event := psmEvAuth }]
        [("client", psmEvGrant)]
    ∧ psmActionViolations { pre := fun s : Nat => s > 0, post := fun s => s > 1 }
        [1, 0] = [(1, 0)]
    ∧ psmActionViolations { pre := fun s : Nat => s > 0, post := fun s => s > 1 }
        [0, 2] = []
    ∧ !psmDiscoveryVerified (.candidates
        [{ event := psmEvRetry, source := "collect", evidence := "search" }]) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end L0
