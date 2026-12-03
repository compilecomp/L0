# Invariants

## Abstract

The program invariants, contracts, and compositional correctness module (design.md L0-FOUNDATION-027, whose requirements design.md distributes across 028 5.3 and 19.3 and milestone 8, 029 21, 030 22, 031 5.2 and 11.4, and 034 12): transition systems with the fuel-bounded reachability relation and its list-closure checker, the inductive-invariant criterion with its soundness theorem, the general contract structure with outcome classes and scopes, frame footprints with preservation outside the footprint, contract checking over observed runs, assume-guarantee components with the declared environment and the well-founded circularity rule, verification-graph node obligations, the local-termination versus system-wide-liveness gate, and concurrent component contracts with shared-state permissions, synchronization behavior, and interference assumptions. Inputs are explicit transition lists, observed runs, and component records; outputs are the deterministic checkers, verdicts, and theorems listed.

## Formal Definitions

- `InvSystem` — `structure InvSystem where states : List Nat, step : List (Nat × Nat), init : List Nat`: a transition system over natural-number states with an explicit edge list and initial states.
- `invSucc (sys : InvSystem) (s : Nat) : List Nat` — one-step successors of `s`: the targets of edges whose source is `s`.
- `invReachable (sys : InvSystem) : Nat → List Nat` — the fuel-bounded reachable set: the initial states plus, per fuel level, every one-step successor of an already-reachable state. The list may repeat states; checks over it are conjunctions, so repeats are harmless.
- `InvReach` — `inductive InvReach : InvSystem → Nat → Nat → Prop` with constructors `init`, `step`, and `weak`: the reference reachability relation; `weak` makes reachability at a smaller fuel reachability at any larger fuel.
- `invSucc_mem` — theorem: every edge of the successor map is a system transition.
- `invReachable_subset_reach` — theorem: every element of the list closure is fuel-reachable in the reference relation; the checker over-approximates and never fabricates a state.
- `invInductive (sys : InvSystem) (inv : Nat → Bool) : Bool` — the inductive-invariant criterion: the predicate holds at every initial state and is preserved by every edge (`!inv e.1 || inv e.2` per edge).
- `invReach_inductive_inv` — theorem (soundness of the criterion): an inductive invariant holds at every fuel-reachable state; the classic init-plus-closure argument made explicit over the reference relation.
- `InvCandidate` — `structure InvCandidate where origin : String, pred : Nat → Bool`: a discovered invariant candidate with provenance and no verdict. `invCandidateAccepted (sys) (c) : Bool` accepts only through `invInductive`; the origin string is never evidence.
- `InvOutcomeClass` — `inductive InvOutcomeClass | normal | exceptional | declaredFailure`: outcome conditions distinguish normal, exceptional, and declared failure results (028 5.3).
- `InvScope` — `inductive InvScope | process | operation | thread | session | transaction`: the contract scope identifies which properties apply to the entire process, individual operations, threads, sessions, or transactions (028 5.3).
- `InvClaim` — `inductive InvClaim | localTermination | systemLiveness`: component contracts distinguish local termination from system-wide liveness; the two are never interchangeable (028 19.3).
- `InvContract` — `structure InvContract where name : String, scope : InvScope, pre : Nat → Bool, post : InvOutcomeClass → Nat → Bool, footprint : List String, claims : List InvClaim`: the general contract structure with per-outcome postconditions and the frame footprint.
- `InvObservedStep` — `structure InvObservedStep where src dst : Nat, writes : List String`: one observed step with the state components it wrote.
- `invFrameOk (footprint writes : List String) : Bool` — the frame check: every written component lies in the permitted modification footprint (031 5.2).
- `invFrame_excludes` — theorem: a checked frame condition preserves every component outside the footprint; no component outside the footprint is ever written.
- `invFrameViolations (c : InvContract) (steps : List InvObservedStep) : List String` — every written component outside the contract footprint, in observation order.
- `InvRun` — `structure InvRun where first : Nat, steps : List InvObservedStep, outcome : InvOutcomeClass, last : Nat`: one observed run with its declared outcome class.
- `InvContractVerdict` — `inductive InvContractVerdict | accepted | rejectedPre | rejectedFrame (violations : List String) | rejectedPost`: rejections are classified, never one undifferentiated defect (031 5.3 pattern).
- `invContractCheck (c : InvContract) (r : InvRun) : InvContractVerdict` — the entry state must satisfy the precondition, every step must respect the frame footprint, and the exit state must satisfy the postcondition of the declared outcome class.
- `invClaimsLocalOnly (c : InvContract) : Bool` — true when the claim set contains no `systemLiveness` entry (an empty claim set is vacuously local-only); system-wide liveness is never a local claim.
- `InvAgComponent` — `structure InvAgComponent where name : String, rank : Nat, assumptions : List String, guarantees : List String`: an assume-guarantee component with the rank used by the circularity rule.
- `InvAssumptionStatus` — `inductive InvAssumptionStatus | declared | discharged (byName : String) | nonDecreasing (byName : String) | unmet`: one assumption is satisfied by the declared environment, discharged by a peer with strictly smaller rank, refused because the only guaranteeing peers lack the rank decrease, or unmet.
- `invAgStatus (env : List String) (comps : List InvAgComponent) (c : InvAgComponent) (a : String) : InvAssumptionStatus` — resolution per 030 22 and 031 11.4: a peer discharge is accepted only when the peer is distinct, guarantees the assumption, and has a strictly smaller rank (the well-founded dependency argument); peers without the decrease are recorded as refused, never accepted as proof.
- `invAgDischarger (comps : List InvAgComponent) (c : InvAgComponent) (a : String) : Option InvAgComponent` — the accepted discharger of one assumption: a distinct peer that guarantees the assumption and has strictly smaller rank. `invAgDischarger_rank_lt` — theorem: a discharger returned by this function has strictly smaller rank than the owner.
- `InvAgReport` — `structure InvAgReport where component : String, statuses : List (String × InvAssumptionStatus)`; `invAgComposeReports (env) (comps) : List InvAgReport` reports every assumption of every component.
- `invAgComposes (env : List String) (comps : List InvAgComponent) : Bool` — the system composition verdict: true only when every assumption of every component is declared or discharged under the circularity rule.
- `invAgDepEdges (env) (comps) : List (Nat × Nat)` — the accepted dependency edges as (owner rank, discharger rank) pairs, built from `invAgDischarger`; `invAgDepEdges_decreasing` — theorem: every edge in the builder's output strictly decreases rank, so the output satisfies the decreasing hypothesis of the reachability theorems directly.
- `invAgReach (edges : List (Nat × Nat)) : Nat → Nat → Nat → Bool` — fuel-bounded reachability over dependency edges; callers pass the edge count plus one.
- `invAgReach_decreasing` — theorem (the well-founded dependency argument): over edges that strictly decrease rank, no rank at or above the start is reachable; accepted dependency paths only descend.
- `invAgReach_irrefl` — theorem (corollary): over strictly decreasing dependency edges no owner transitively depends on itself; accepted assume-guarantee discharges contain no cycle, so mutual dependence is never silently accepted (031 11.4).
- `InvNodeObligation` — `structure InvNodeObligation where component : String, contract : String, verdict : Bool`; `invNodeObligations (env) (comps) : List InvNodeObligation` — one verification-graph record per component whose verdict is that component's own compositional status (028 milestone 8).
- `invSystemLiveness (compositionOk : Bool) (claims : List InvClaim) : Bool` — the local-versus-system gate (028 19.3): a system-wide liveness conclusion is licensed only when the claim set asserts system liveness and the composition verdict is positive.
- `InvSharedPermission` — `inductive InvSharedPermission | noAccess | readPerm | writePerm`; `InvSync` — `inductive InvSync | lock | atomic | barrier | handoff`: shared-state permissions and declared synchronization behavior (029 21).
- `InvConcurrentContract` — `structure InvConcurrentContract where component : String, permissions : List (String × InvSharedPermission), sync : List InvSync, interference : List String`: a concurrent component contract.
- `invDedupStr (l : List String) : List String` — order-preserving deduplication.
- `invConcurrentConflicts (c : InvConcurrentContract) : List String` — variables declared twice with different permissions, once each.
- `invConcurrentCheck (c : InvConcurrentContract) : List String` — well-formedness: no conflicting duplicate grants, writes carry declared synchronization behavior, shared state carries explicit interference assumptions; the empty list is acceptance.
- `InvCrashSurvival` — `structure InvCrashSurvival where contract : String, survivors : List String`: the contract-side declaration of which state components may survive a crash, consumed by the recovery side (034 12).

## Algorithm

`invReachable` costs O(fuel · |frontier| · |step|); each level maps the accumulated frontier over the successor map. `invSucc` is O(|step|). `invContractCheck` is O(|run| · |footprint|) plus one precondition and one postcondition evaluation. `invAgStatus` is O(|comps| · |guarantees|) per assumption, so `invAgComposeReports` is O(Σ|assumptions| · |comps| · |guarantees|). `invAgReach` is O(fuel · |edges|). `invConcurrentCheck` is O(|permissions|^2) for conflict detection plus linear scans for the synchronization and interference rules. All functions are total; the invariant predicates are caller-supplied and their evaluation cost is charged to the caller. The soundness chain is `invReachable_subset_reach` followed by `invReach_inductive_inv`: acceptance by the runtime checker implies satisfaction of the invariant at the reference semantics.

## Invariants

1. Every element of the list closure is fuel-reachable (`invReachable_subset_reach`); the checker never fabricates a reachable state.
2. An inductive invariant holds at every fuel-reachable state (`invReach_inductive_inv`); acceptance is only the init-plus-closure criterion (`invInductive`).
3. Invariant candidates carry provenance only (`InvCandidate.origin`); generation is untrusted and acceptance is never inferred from the origin.
4. A checked frame condition preserves every component outside the footprint (`invFrame_excludes`); violations are reported component by component (`invFrameViolations`).
5. Contract rejections are classified: precondition, frame with the violating components, or per-outcome postcondition (`InvContractVerdict`); the outcome classes normal, exceptional, and declared failure are checked separately.
6. A peer discharge is accepted only with a strictly smaller rank (`invAgStatus`); an equal-or-greater-rank guarantor yields `nonDecreasing`, never acceptance.
7. Accepted dependency edges strictly decrease rank (`invAgDischarger_rank_lt`, `invAgDepEdges_decreasing`), so no accepted discharge path returns to its owner (`invAgReach_decreasing`, `invAgReach_irrefl`); circular assume-guarantee dependencies are never accepted as proof.
8. A system-wide liveness conclusion requires both the system-liveness claim and a positive composition verdict (`invSystemLiveness`); local termination alone never licenses it.
9. Concurrent contracts declare permissions, synchronization, and interference together: conflicting duplicate grants, unsynchronized writes, and interference-free shared state are each named violations (`invConcurrentCheck`).
10. Composition verdicts travel to the verification graph as per-component node obligations (`invNodeObligations`), independent of the system verdict.

## Integration Points

Depends on: L0.Basic. Depended on by: L0.Tests (the FOUNDATION-027 suite `Tests.suiteF027`), and the root module L0.lean.

Exact boundary signatures:

- Invariant checking: `def invInductive (sys : InvSystem) (inv : Nat → Bool) : Bool` with the soundness theorem `theorem invReach_inductive_inv (sys : InvSystem) (inv : Nat → Bool) (hinit : sys.init.all inv = true) (hpres : sys.step.all (fun e => !inv e.1 || inv e.2) = true) (fuel s : Nat) (hreach : InvReach sys fuel s) : inv s = true`.
- Contract checking: `def invContractCheck (c : InvContract) (r : InvRun) : InvContractVerdict` with `def invFrameViolations (c : InvContract) (steps : List InvObservedStep) : List String`.
- Composition: `def invAgComposes (env : List String) (comps : List InvAgComponent) : Bool`, `def invAgDepEdges (env : List String) (comps : List InvAgComponent) : List (Nat × Nat)` with `theorem invAgDepEdges_decreasing (env : List String) (comps : List InvAgComponent) (e : Nat × Nat) (he : e ∈ invAgDepEdges env comps) : e.2 < e.1`, and the no-cycle corollary `theorem invAgReach_irrefl (edges : List (Nat × Nat)) (hdec : ∀ e ∈ edges, e.2 < e.1) (fuel x : Nat) : invAgReach edges fuel x x = false`.
- Concurrent contracts: `def invConcurrentCheck (c : InvConcurrentContract) : List String`.

Spec-level integration targets at this version: the frame footprints and outcome classes are the record-level boundary for the 028 contract extensions (`L0/Liveness.lean`), the footprints name components of the 026 ownership state (`L0/StateMem.lean`), the circularity rules are the 031 assume-guarantee mechanism (`L0/Protocol.lean`), the crash-survival declarations are consumed by the recovery side (`L0/Distributed.lean`, `L0/Reliability.lean`), and the node obligations are the records the 022 verification lattice attaches (`L0/SemModel.lean`). No module besides `L0/Tests.lean` and the root module imports `L0.Invariants` at this commit, so these integrations are boundary-level, not import-level; cross-module composition theorems are not claimed at 0.1.

## Known Limitations

- States are natural numbers with explicit finite edge lists; the module does not interpret L0 surface-syntax terms as states.
- The list closure is proved sound (no fabricated states) but its completeness — every fuel-reachable state appears in the list at the matching fuel — is not claimed at 0.1; over-approximation is harmless for conjunction checks and the reference relation is the semantics of record.
- The reachability relation is fuel-bounded; genuinely infinite executions are out of scope here and are handled by the liveness layer with lasso witnesses.
- The circularity rule accepts the well-founded dependency argument (strict rank decrease); fixed-point semantics and coinductive circularity rules of 031 11.4 are not implemented at 0.1.
- Frame components are names, not typed projections of the 026 ownership state; the ownership-level frame integration is a record-level boundary.
- Crash consistency is carried by the `InvCrashSurvival` declaration; the recovery-side reconstruction checks live in the distributed and reliability modules.
