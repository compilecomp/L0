# Distributed

## Abstract

The distributed-systems model (design.md L0-FOUNDATION-030): nodes with roles and local vector clocks, directed channels with explicit ordering policies, messages with counter-minted unique identities, send/deliver/crash event logs linked by message identity, vector-clock tick and merge, FIFO and causal delivery checkers, consistency checking by candidate verification (linearizability, sequential, causal, eventual), event-level fault classification (crash, omission, Byzantine), R/W quorum intersection, decision-log consensus-safety checking (agreement, validity, integrity), and verdict records. Inputs are the explicit system, log, and history records; outputs are the deterministic transitions, checks, classifications, and verdicts.

## Formal Definitions

- `DistNode` — `structure DistNode where nodeId : Nat, role : DistRole, clock : List Nat, crashed : Bool`: a node is an independently executing state machine with a local vector clock and a crash flag.
- `DistMsg` — `structure DistMsg where msgId, src, dst, chan, payload, seq : Nat, vc : List Nat`: a message with a counter-minted unique identity and the sender's clock at send time.
- `DistEvent` — `structure DistEvent where evId, node, msg, chan, seq : Nat, kind : DistEventKind, clock : List Nat`: one logged send, deliver, or crash record; send and deliver of one message are linked by `msg`.
- `DistSystem` — `structure DistSystem where nodes : List DistNode, chans : List DistChan, inflight : List DistMsg, log : List DistEvent, nextMsgId nextEvId : Nat`: the global state composed of local states, with counters minting fresh identities.
- `DistStepResult` — `inductive DistStepResult | ok : DistSystem → DistEvent → DistStepResult | fault : String → DistStepResult`: a communication transition returns an updated system plus event, or an explicit fault string.
- `vcLe : List Nat → List Nat → Bool` — componentwise ≤ on vector clocks; missing left components count as zero.
- `vcMerge : List Nat → List Nat → List Nat` — pairwise-max merge; the result spans the dimensions of both inputs.
- `distSend : DistSystem → Nat → Nat → DistStepResult` — checked send on channel `chanId` with `payload`; ticks the sender clock and appends a send event.
- `distDeliver : DistSystem → Nat → DistStepResult` — checked delivery of message `msgId`; merges the send timestamp into the receiver clock; at-most-once.
- `fifoCheck : List DistEvent → Bool` — per-channel FIFO delivery over a finite event log.
- `causalDeliveryCheck : List DistEvent → Bool` — causal delivery over a finite event log via vector-clock causality.
- `linCheck : List DistOp → List Nat → Bool` / `seqCheck : List DistOp → List Nat → Bool` — linearizability and sequential consistency by candidate verification over a finite operation history and a supplied candidate order.
- `eventualCheck : List DistEvent → List Nat → List Nat → Bool` — convergence evidence over the log, node list, and replica version counters.
- `DistVerdict` — `inductive DistVerdict | provenLinearizable | provenSequentiallyConsistent | provenCausallyConsistent | provenEventualConvergence | provenAgreement | provenConsensusSafety | provenConsensusLiveness | provenSerializable | provenCrashSafe | provenPartitionBehavior | provenMessageIntegrity | consistencyViolation | consensusViolation | recoveryViolation | counterexampleFound | boundedVerified | conditionalProof | resourceExhausted | unknown | unsupported | invalidModel`: verdict records for distributed claims; safety and liveness evidence are reported independently (030-I7).
- `DistDecision` — `structure DistDecision where node, round, value : Nat`: one recorded node decision in a consensus round.
- `consensusLogSafe : List Nat → List DistDecision → Bool` — consensus safety over a decision log and declared proposal set: agreement (Section 10.2), validity (10.3), integrity (10.4), checked independently. No consensus protocol is implemented; logs are verified, not produced.

## Algorithm

`distSend` and `distDeliver` are O(log); `fifoCheck` is O(log^2); `causalDeliveryCheck` is O(log^3); `linCheck` and `seqCheck` are O(n^3) worst case plus O(n^2) replay over the supplied candidate order; `eventualCheck` is O(messages * nodes * log); quorum checks are O(quorum^2); the consensus-log checkers are O(n^2) over decision records. All checkers are Bool-valued total functions over finite data; linearizability and sequential consistency are decided by verifying a supplied candidate order (covers-each-operation-once, real-time or program-order respect, sequential register legality), not by enumerating all orders.

## Invariants

1. Vector-clock merge is commutative (`vcMerge_comm`).
2. The causality check deterministically decides strict vector order (`vcCausalBefore_deterministic`).
3. Message identities are minted from the system counter and distinct counters mint distinct identities (`msgId_unique`).
4. The FIFO checker rejects reordered per-channel delivery (`fifoCheck_rejectsReorder`); the ordered history passes FIFO and causal checks, the reordered history fails causal delivery (example-checked).
5. Majority quorums of a three-node system pairwise intersect (`quorum_majorities_intersect`).
6. The linearizability checker is deterministic (`linCheck_deterministic`); the candidate [0,1,2] linearizes the demonstration history while the real-time-violating candidate [1,0,2] is rejected (example-checked).
7. Delivery is at-most-once: re-delivering an already delivered identity returns an explicit fault.
8. Causal delivery forbids observing an effect before its observed cause at a node; a causally-preceding message sent to a different node is not observable at this node and does not block it.
9. Eventual-consistency evidence requires every sent message delivered to its destination before convergence is credited.
10. Consensus safety over a decision log is agreement, validity, and integrity, each checked independently; a log deciding two values in one round, deciding an unproposed value, or deciding twice per node per round is a consensus violation (example-checked).

## Integration Points

Depends on: L0.Basic. Depended on by: root module (L0.lean).

Cross-module API: `distSend (sys : DistSystem) (chanId payload : Nat) : DistStepResult`, `distDeliver (sys : DistSystem) (msgId : Nat) : DistStepResult`, `distCrash (sys : DistSystem) (nodeId : Nat) : DistStepResult`, `fifoCheck (log : List DistEvent) : Bool`, `causalDeliveryCheck (log : List DistEvent) : Bool`, `linCheck (ops : List DistOp) (cand : List Nat) : Bool`, `seqCheck (ops : List DistOp) (cand : List Nat) : Bool`, `eventualCheck (log : List DistEvent) (nodes : List Nat) (replicaVersions : List Nat) : Bool`, `distClassifyEvent (log : List DistEvent) (e : DistEvent) : Option DistFault`, `consistencyVerdict (m : ConsistencyModel) (check : Bool) : DistVerdict`, `consensusAgreementVerdict (ds : List DistDecision) : DistVerdict`, `consensusSafetyVerdict (proposed : List Nat) (ds : List DistDecision) : DistVerdict`.

## Known Limitations

- Consistency checking is by candidate verification: a linearization or sequential order must be supplied; the checkers do not enumerate all candidates.
- Real-time instants are abstract natural numbers; no physical clock or latency model is assumed (030-I3).
- A send without a logged delivery is classified as an omission unless an explicit in-flight bound distinguishes it; the classifier is event-level.
- Byzantine behavior is classified at the event level (deliveries without sends); arbitrary-state Byzantine models are not represented.
- The consensus, serializability, crash-safety, partition-behavior, and message-integrity verdicts are representable in `DistVerdict`; only the consistency verdicts and the decision-log consensus statuses (provenAgreement, provenConsensusSafety, consensusViolation) are produced by current checks. Liveness (provenConsensusLiveness) is never inferred from a safety result (030-I7).
- Crash-recovery with volatile and persistent state (spec 6.2) is not modeled; the crash transition is crash-stop. The profile registry carries the core fields of spec 7.8 (model, history model, requirement flags); version, operation semantics, and the detailed requirement sets are future work.
