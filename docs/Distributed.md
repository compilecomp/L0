# Distributed

## Abstract

The distributed-systems model (design.md L0-FOUNDATION-030): nodes with roles and local vector clocks, directed channels with explicit ordering policies, messages with counter-minted unique identities, send/deliver/crash event logs linked by message identity, vector-clock tick and merge, FIFO and causal delivery checkers, consistency checking by candidate verification (linearizability, sequential, causal, eventual), event-level fault classification (crash, omission, Byzantine), R/W quorum intersection, and verdict records. Inputs are the explicit system, log, and history records; outputs are the deterministic transitions, checks, classifications, and verdicts.

## Formal Definitions

- `DistRole`, `DistNode`, `ChanPolicy`, `DistChan`, `DistMsg`
- `DistEventKind`, `DistEvent`
- `vcLe`, `vcMerge`, `vcTick`, `vcOnDeliver`, `vcCausalBefore`, `vcConcurrent`
- `DistSystem`, `DistStepResult`, `DistStepResult.system?`, `DistStepResult.event?`
- `msgMint`, `distSend`, `distDeliver`, `distCrash`
- `fifoCheck`, `causalDeliveryCheck`, `demoLog`, `reorderLog`
- `ConsistencyModel`, `DistOp`, `defaultOp`, `opById`, `candPos`, `coversOnce`, `rtRespects`, `programOrderRespects`, `seqLegal`, `linCheck`, `seqCheck`
- `replicasConverged`, `eventualCheck`, `ConsistencyProfile`, `profileOf`
- `DistFault`, `distClassifyEvent`
- `QuorumConfig`, `QuorumConfig.rwIntersects`, `quorumOverlap`, `threeNodeMajorities`
- `DistVerdict`, `consistencyVerdict`

## Algorithm

`distSend` and `distDeliver` are O(log); `fifoCheck` is O(log^2); `causalDeliveryCheck` is O(log^3); `linCheck` and `seqCheck` are O(n^3) worst case plus O(n^2) replay over the supplied candidate order; `eventualCheck` is O(messages * nodes * log); quorum checks are O(quorum^2). All checkers are Bool-valued total functions over finite data; linearizability and sequential consistency are decided by verifying a supplied candidate order (covers-each-operation-once, real-time or program-order respect, sequential register legality), not by enumerating all orders.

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

## Integration Points

Depends on: L0.Basic. Depended on by: root module.

## Known Limitations

- Consistency checking is by candidate verification: a linearization or sequential order must be supplied; the checkers do not enumerate all candidates.
- Real-time instants are abstract natural numbers; no physical clock or latency model is assumed (030-I3).
- A send without a logged delivery is classified as an omission unless an explicit in-flight bound distinguishes it; the classifier is event-level.
- Byzantine behavior is classified at the event level (deliveries without sends); arbitrary-state Byzantine models are not represented.
- The verdict layer implements eight of the spec 20 status table entries; agreement, consensus safety and liveness, serializability, crash safety, partition behavior, message integrity, and the violation/recovery/conditional statuses are not modeled.
- Crash-recovery with volatile and persistent state (spec 6.2) is not modeled; the crash transition is crash-stop. The profile registry carries the core fields of spec 7.8 (model, history model, requirement flags); version, operation semantics, and the detailed requirement sets are future work.
