# Protocol

## Abstract

The protocol state-machine and temporal-contract layer (design.md L0-FOUNDATION-031): protocol machines with guarded transitions carrying declared refusal classes, a deterministic step function that returns a classified result (successor state or explicit refusal: illegal transition, disabled guard, expired guard, unauthorized actor), trace replay and acceptance, fuel-bounded reachability with replay-validated counterexamples, inductive invariant checking, the temporal contract language (safety, liveness, bounded, response) evaluated over finite traces with a four-valued verdict including the fairness-dependent honest limitation, optional fairness-profile attachments on liveness contracts, conformance verdicts with counterexamples, refinement by trace inclusion, participant role rules over the event alphabet, action pre/postcondition contracts, collect-discovery candidates carried as unverified data, and a reference session-protocol instantiation with proofs. Inputs are explicit machines, traces, and contracts; outputs are deterministic step functions, checkers, verdicts, and counterexample records.

## Formal Definitions

- `PsmTransition (σ : Type)` — `structure PsmTransition where tag : Nat, guard : σ → Bool, gkind : PsmGuardKind, update : σ → σ`: one guarded transition; the guard is the explicit enabling condition and `gkind` declares its refusal class (plain, expiry, or authorization).
- `PsmMachine (σ : Type)` — `structure PsmMachine where initial, accepting, error : List σ, transitions : List (PsmTransition σ)`: accepting and error states are kept distinct.
- `InvalidKind` — `inductive InvalidKind | illegalTransition | guardDisabled | guardExpired | unauthorized`: the refusal categories of the modeled fragment (design.md §5.3), kept distinct rather than collapsed into one failure value.
- `PsmStepResult (σ : Type)` — `inductive PsmStepResult | step (s : σ) | invalid (kind : InvalidKind)`: the classified result of one protocol step.
- `psmStep : PsmMachine σ → σ → Nat → PsmStepResult σ` — the classified machine step; deterministic by construction (first matching transition), with refusals classified instead of collapsed into `none`.
- `psmRefusalKind : PsmGuardKind → InvalidKind` — maps a disabled guard to its declared refusal class: plain reports `guardDisabled`, expiry reports `guardExpired`, authorization reports `unauthorized`.
- `PsmVerdict` — `inductive PsmVerdict | boundedProof (bound : Nat) | confirmedViolation (trace : List Nat) | unknown | invalidModel`: bounded-invariant-check outcomes; a bounded proof is never an unbounded safety claim.
- `psmCheckInvariant : PsmMachine σ → List Nat → (σ → Bool) → Nat → PsmVerdict` — bounded search from every initial state for a state violating `inv`.
- `PtcTrace (σ : Type)` — `structure PtcTrace where states : List σ, completed : Bool`: a completed finite execution is distinguished from a truncated prefix.
- `PtcVerdict` — `inductive PtcVerdict | satisfied | violated | fairnessDependent | unknown`: the four-valued finite-trace verdict, including the honest limitation for liveness-shaped contracts without a declared fairness profile (design.md §8.5, §9.1).
- `PtcContract (σ : Type)` — `structure PtcContract where ident : String, kind : PtcKind σ, assumptions : List String, fairness : Option String := none`: a temporal contract with the optional name of the fairness profile under which a liveness-shaped obligation is claimed.
- `ptcEval : PtcContract σ → PtcTrace σ → PtcVerdict` — finite-trace evaluation; a liveness-shaped unknown on an incomplete trace is reported as `fairnessDependent` when no fairness profile is attached, and as plain `unknown` when the contract declares one.
- `PsmConformanceVerdict` — `inductive PsmConformanceVerdict | refinesBounded (bound : Nat) | refineViolation (trace : List Nat) | invalidModel`: bounded trace-inclusion conformance outcomes.
- `PsmParticipant` — `structure PsmParticipant where ident role : String, permissions : List String`: a protocol participant with role, permissions, and responsibilities (spec 8).
- `PsmRoleRule` — `structure PsmRoleRule where participant : String, event : Nat` with `psmRolesOk (rules) (emitted : List (String × Nat)) : Bool`: role rules over the event alphabet; every traced emission must come from an authorizing participant (requirement 8), unauthorized emissions are invalid interaction sequences (requirement 6).
- `PsmActionContract` — `structure PsmActionContract (σ) where pre post : σ → Bool` with `psmActionViolations (c) : List σ → List (σ × σ)`: action preconditions and postconditions (requirement 3); violations are consecutive pairs where the precondition holds and the postcondition fails; pairs outside the precondition's scope impose no obligation.
- `PsmCandidate` — `structure PsmCandidate where event : Nat, source evidence : String`: a transition proposed by `collect`, carried with its source and evidence (requirement 14).
- `PsmDiscovery` — `inductive PsmDiscovery | noCandidates | candidates (cs : List PsmCandidate)` with `psmDiscoveryVerified : PsmDiscovery → Bool`: discovery reports stay data beside the verified machine, never merged into it; only an empty report is verified (`psmDiscovery_candidates_unverified`).

## Algorithm

The step function is deterministic under the `det` condition (`psmStep_deterministic`); `psmRun` is O(events * transitions); `psmReplay` validates a trace against the machine; reachability-based invariant checking is sound (`psm_invariant_sound`); temporal contracts evaluate over finite traces with O(trace) scans (`ptcEval_det`); refinement checks trace inclusion over fuel-bounded enumeration (`psmAllTracesUpTo`, `psmRefines`, transitivity `psmTraceIncl_trans`). `psmStep`, `psmReplay`, and `psmTraceAccept` are O(transitions * trace length); `psmFindViolation` and `psmCheckInvariant` are O(events^fuel) worst case; `psmAcceptedTracesUpTo` and `psmRefines` are O(events^(fuel+1)). The reference session protocol instantiates the machine, invariant, and contract layers with proofs by computation (`decide` under an explicit recursion-depth option).

## Invariants

1. Under the `det` well-formedness condition the transition relation has at most one target per state and event (`psmStep_deterministic`).
2. Invariants hold on every reachable state when they hold on initial states and are preserved by every transition (`psm_invariant_sound`; instantiated: `psmSession_inv_reachable`).
3. Every session transition preserves the retry-bound invariant (`psmSession_inv_preserved`).
4. Temporal evaluation is deterministic (`ptcEval_det`), and a safety violation decomposes into a finite bad prefix (`ptc_safety_bad_prefix`).
5. Refinement is deterministic (`psmRefines_deterministic`) and trace inclusion is transitive (`psmTraceIncl_trans`).
6. A confirmed conformance violation reports the offending trace (representative example).
7. A refused step is classified by declared guard class, never collapsed: an event no transition carries is an illegal transition; a carried transition reports guardDisabled, guardExpired, or unauthorized according to its `gkind` via `psmRefusalKind` (example-checked on the reference machine, including the authorized actor stepping through).
8. A liveness-shaped contract evaluated on an incomplete trace without a declared fairness profile reports `fairnessDependent`; with a declared profile it reports the plain verdict (example-checked with `ptcSessionClosed` and `ptcSessionClosedFair`).
9. Role authorization is checked per emission (example-checked on the session event alphabet).
10. Action-contract violations are in-scope pairs only (example-checked on both directions).
11. Discovered candidates are unverified conclusions (`psmDiscovery_candidates_unverified`).

## Integration Points

Depends on: L0.Basic. Depended on by: root module (L0.lean).

Cross-module API: `psmStep (m : PsmMachine σ) (s : σ) (e : Nat) : PsmStepResult σ`, `psmCheckInvariant (m : PsmMachine σ) (events : List Nat) (inv : σ → Bool) (fuel : Nat) : PsmVerdict`, `psmTraceAccept [BEq σ] (m : PsmMachine σ) (s : σ) (tr : List Nat) : Bool`, `ptcEval (c : PtcContract σ) (t : PtcTrace σ) : PtcVerdict`, `psmRefines [BEq σ] (mc ma : PsmMachine σ) (events : List Nat) (fuel : Nat) : PsmConformanceVerdict`, `PsmCounterexample.validate (m : PsmMachine σ) (bad : σ → Bool) (c : PsmCounterexample σ) : Bool`.

## Known Limitations

- Refinement and trace enumeration are fuel-bounded; a bounded `refinesBounded` verdict is never an unbounded conformance claim.
- Liveness and response contracts are evaluated on finite traces; they are violated only on completed traces and otherwise report `unknown`.
- The reference session protocol is one instantiation; the general layer is parameterized over state types.
- Messages are bare event tags; message validity (PO-031-014) and the spec 6 message model are outside the modeled fragment.
- Fairness is attached as a declared profile name (`PtcContract.fairness`); the per-transition and per-actor contents of the referenced profile are outside the modeled fragment, and `PtcContract.assumptions` is unchecked data.
- Role rules, action contracts, and discovery candidates are checked over the data supplied by the caller; no synthesis of roles or contracts is performed, and discovery candidates require independent verification through the machine machinery.
- The verdict layers implement the core outcomes of the spec 22 status table (bounded proofs, confirmed violations with traces, unknown, invalid model); the remaining statuses (conditional proof, resource exhausted, unsupported, dependency invalid, and the per-property proven statuses) are future work.
