/- CEP:FILE: L0/Distributed.lean
CEP:WHAT: The L0 distributed-systems model (L0-FOUNDATION-030): nodes with
  roles and vector clocks, directed channels with ordering policies,
  uniquely identified messages, send/deliver/crash event logs linked by
  message identity, vector-clock tick/merge, FIFO and causal delivery
  checkers, consistency by candidate verification (linearizability,
  sequential, causal, eventual), fault classification (crash, omission,
  Byzantine), quorums, and decision-log consensus safety checking.
CEP:WHY: design.md L0-FOUNDATION-030 requires that distributed claims be
  verified against explicit communication, ordering, failure, and
  consistency semantics: no guarantee is inferred from connectivity and no
  local success is treated as proof of global success.
CEP:CLASS: CC
CEP:STATUS: complete
CEP:FAILURE: Total functions; communication steps return an updated system
  plus event or an explicit fault string; no panics.
CEP:ASSUMES: Lean 4 core only; the model is total over explicit records;
  network and failure assumptions remain visible and conditional (030-I10);
  no global physical clock (030-I3); decision logs are verified, not produced.
CEP:COST: distSend and distDeliver are O(log); fifoCheck is O(log^2);
  causalDeliveryCheck is O(log^3); linCheck and seqCheck are O(n^3) worst
  case plus O(n^2) replay; eventualCheck is O(messages * nodes * log);
  quorum checks are O(quorum^2); consensus-log checkers are O(n^2).
CEP:EVIDENCE: design.md L0-FOUNDATION-030 Sections 2-8, 10 (consensus
  agreement 10.2, validity 10.3, integrity 10.4), and 20; invariants
  030-I1..030-I12; module theorems and examples.
-/

import L0.Basic

namespace L0

/-! ## System model: nodes, channels, messages (030-I1, 030-I2) -/

/-- The role of a distributed participant (Section 2.1). -/
inductive DistRole where
  | client
  | server
  | replica
  | coordinator
  | participant
deriving DecidableEq, Repr

/-- A node: local identity, role, vector clock, and crash flag; each node is
an independently executing state machine (Sections 2.2, 2.3, 030-I1). -/
structure DistNode where
  nodeId : Nat
  role : DistRole
  clock : List Nat
  crashed : Bool
deriving DecidableEq, Repr

/-- The ordering policy of a channel; no ordering is inferred from
connectivity (Section 3.4, 030-I2). -/
inductive ChanPolicy where
  | fifo
  | causal
  | unordered
deriving DecidableEq, Repr

/-- A directed channel from a source node to a destination node with an
explicit policy (Section 3.4). -/
structure DistChan where
  chanId : Nat
  source : Nat
  dest : Nat
  policy : ChanPolicy
deriving DecidableEq, Repr

/-- A message: unique identity, sender, receiver, channel, payload,
per-channel sequence number, and the sender's vector clock at send time
(Sections 3.1, 5.6). -/
structure DistMsg where
  msgId : Nat
  src : Nat
  dst : Nat
  chan : Nat
  payload : Nat
  seq : Nat
  vc : List Nat
deriving DecidableEq, Repr

/-! ## The event log: send, deliver, and crash records (Sections 3, 6) -/

/-- The kind of a logged event. -/
inductive DistEventKind where
  | send
  | deliver
  | crash
deriving DecidableEq, Repr

/-- One logged event: log position, kind, the node at which it occurs, the
message identity it concerns (send and deliver of one message are linked by
this identity), the channel, the per-channel sequence number, and the
vector clock stamped on the event. A deliver event carries its message's
send timestamp; a crash event is a crash-stop marker. -/
structure DistEvent where
  evId : Nat
  kind : DistEventKind
  node : Nat
  msg : Nat
  chan : Nat
  seq : Nat
  clock : List Nat
deriving DecidableEq, Repr

/-! ## Vector clocks (Section 5.6, 030-I4) -/

/-- Componentwise ≤ on vector clocks; missing components of the left clock
count as zero. -/
def vcLe : List Nat → List Nat → Bool
  | [], _ => true
  | _, [] => false
  | x :: xs, y :: ys => (x <= y) && vcLe xs ys

/-- Pairwise-max merge of two vector clocks; missing components count as
zero, so the result spans the dimensions of both inputs. -/
def vcMerge : List Nat → List Nat → List Nat
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => max x y :: vcMerge xs ys

/-- Local tick at node i: the node's own component advances; a clock
shorter than the node index is zero-extended first. -/
def vcTick (i : Nat) : List Nat → List Nat
  | [] => List.replicate i 0 ++ [1]
  | x :: xs =>
    match i with
    | 0 => (x + 1) :: xs
    | i' + 1 => x :: vcTick i' xs

/-- On deliver, the receiver merges the incoming send timestamp into its
own clock and then ticks its own component (Section 5.6). -/
def vcOnDeliver (self : Nat) (own incoming : List Nat) : List Nat :=
  vcTick self (vcMerge own incoming)

/-- Causality via vector clocks: a strictly causally precedes b when a ≤ b
componentwise and b ≰ a (Section 5.6). -/
def vcCausalBefore (a b : List Nat) : Bool :=
  vcLe a b && !(vcLe b a)

/-- Concurrency via vector clocks: neither clock dominates the other
(Section 5.4). -/
def vcConcurrent (a b : List Nat) : Bool :=
  !(vcLe a b) && !(vcLe b a)

/-- Merge is commutative: pairwise max is symmetric, so the merge order of
two clocks does not matter. -/
theorem vcMerge_comm (xs ys : List Nat) : vcMerge xs ys = vcMerge ys xs := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [vcMerge]
  | cons x xs ih =>
    cases ys with
    | nil => simp [vcMerge]
    | cons y ys => simp [vcMerge, ih, Nat.max_comm]

/-- The causality check deterministically decides the strict vector order:
it holds exactly when the first clock is componentwise ≤ the second and
the converse fails. -/
theorem vcCausalBefore_deterministic (a b : List Nat) :
    (vcCausalBefore a b = true) = (vcLe a b = true ∧ vcLe b a = false) := by
  simp only [vcCausalBefore]
  cases h1 : vcLe a b <;> cases h2 : vcLe b a <;> simp

/-! ## The global system and communication transitions (Sections 2, 3, 6) -/

/-- The global system: nodes, channels, messages in flight, the event log,
and the counters that mint fresh event and message identities. The global
state is a composition of local states that no single node fully observes. -/
structure DistSystem where
  nodes : List DistNode
  chans : List DistChan
  inflight : List DistMsg
  log : List DistEvent
  nextMsgId : Nat
  nextEvId : Nat
deriving DecidableEq, Repr

/-- The result of a communication transition: an updated system plus the
produced event, or an explicit fault. -/
inductive DistStepResult where
  | ok : DistSystem → DistEvent → DistStepResult
  | fault : String → DistStepResult
deriving DecidableEq, Repr

/-- The updated system of a successful step, if any. -/
def DistStepResult.system? : DistStepResult → Option DistSystem
  | .ok s _ => some s
  | .fault _ => none

/-- The event produced by a successful step, if any. -/
def DistStepResult.event? : DistStepResult → Option DistEvent
  | .ok _ e => some e
  | .fault _ => none

/-- Mint a message on a channel: the identity is the system counter (fresh
by construction), and the sequence number is the count of prior sends on
the channel (Section 3.1). -/
def msgMint (sys : DistSystem) (ch : DistChan) (payload : Nat) (clock : List Nat) :
    DistMsg :=
  { msgId := sys.nextMsgId
    src := ch.source
    dst := ch.dest
    chan := ch.chanId
    payload := payload
    seq := (sys.log.filter (fun e => e.kind == .send && e.chan == ch.chanId)).length
    vc := clock }

/-- Checked send (Sections 3.1-3.3): the channel must exist and the sender
must be a live node; the message identity is freshly minted, the sender's
vector clock ticks, and a send event stamped with that clock is appended.
Total: unknown channels and crashed senders return explicit faults. -/
def distSend (sys : DistSystem) (chanId payload : Nat) : DistStepResult :=
  match sys.chans.find? (fun c => c.chanId == chanId) with
  | none => .fault "unknown-channel"
  | some ch =>
    match sys.nodes.find? (fun n => n.nodeId == ch.source && !n.crashed) with
    | none => .fault "crashed-or-unknown-sender"
    | some sender =>
      let clock := vcTick ch.source sender.clock
      let msg : DistMsg := msgMint sys ch payload clock
      let ev : DistEvent :=
        { evId := sys.nextEvId, kind := .send, node := ch.source, msg := msg.msgId,
          chan := ch.chanId, seq := msg.seq, clock := clock }
      .ok ({ sys with
             nodes := sys.nodes.map (fun n =>
               if n.nodeId == ch.source then { n with clock := clock } else n)
             inflight := sys.inflight ++ [msg]
             log := sys.log ++ [ev]
             nextMsgId := sys.nextMsgId + 1
             nextEvId := sys.nextEvId + 1 }) ev

/-- Checked deliver (Sections 3.1-3.3): the message must be in flight and
the receiver must be a live node; the receiver merges the message's send
timestamp into its own clock, and a deliver event carrying that send
timestamp is appended. Delivery is at-most-once: re-delivering an already
delivered identity faults explicitly (030-I8). -/
def distDeliver (sys : DistSystem) (msgId : Nat) : DistStepResult :=
  match sys.inflight.find? (fun m => m.msgId == msgId) with
  | none => .fault "unknown-or-already-delivered-message"
  | some msg =>
    match sys.nodes.find? (fun n => n.nodeId == msg.dst && !n.crashed) with
    | none => .fault "crashed-or-unknown-receiver"
    | some rcv =>
      let clock := vcOnDeliver msg.dst rcv.clock msg.vc
      let ev : DistEvent :=
        { evId := sys.nextEvId, kind := .deliver, node := msg.dst, msg := msg.msgId,
          chan := msg.chan, seq := msg.seq, clock := msg.vc }
      .ok ({ sys with
             nodes := sys.nodes.map (fun n =>
               if n.nodeId == msg.dst then { n with clock := clock } else n)
             inflight := sys.inflight.filter (fun m => m.msgId != msgId)
             log := sys.log ++ [ev]
             nextEvId := sys.nextEvId + 1 }) ev

/-- Crash-stop transition (Section 6.1): the node halts and never resumes;
messages already in flight remain deliverable. -/
def distCrash (sys : DistSystem) (nodeId : Nat) : DistStepResult :=
  match sys.nodes.find? (fun n => n.nodeId == nodeId) with
  | none => .fault "unknown-node"
  | some _ =>
    let ev : DistEvent :=
      { evId := sys.nextEvId, kind := .crash, node := nodeId, msg := 0, chan := 0,
        seq := 0, clock := [] }
    .ok ({ sys with
           nodes := sys.nodes.map (fun n =>
             if n.nodeId == nodeId then { n with crashed := true } else n)
           log := sys.log ++ [ev]
           nextEvId := sys.nextEvId + 1 }) ev

/-- Message identities are minted from the system counter: systems with
distinct counters mint distinct identities, so send and deliver events are
linked by a unique identity (Section 3.1); each successful send advances
the counter. -/
theorem msgId_unique (s₁ s₂ : DistSystem) (c₁ c₂ : DistChan) (p₁ p₂ : Nat)
    (k₁ k₂ : List Nat) (h : s₁.nextMsgId ≠ s₂.nextMsgId) :
    (msgMint s₁ c₁ p₁ k₁).msgId ≠ (msgMint s₂ c₂ p₂ k₂).msgId := by
  have e₁ : (msgMint s₁ c₁ p₁ k₁).msgId = s₁.nextMsgId := rfl
  have e₂ : (msgMint s₂ c₂ p₂ k₂).msgId = s₂.nextMsgId := rfl
  rw [e₁, e₂]
  exact h

/-! ## Delivery ordering checkers (Sections 4.3, 5) -/

/-- FIFO check per channel (Section 4.3): for any two deliver events on one
channel, the earlier-logged delivery concerns the earlier-sent message.
FIFO per sender-receiver pair is not global ordering across senders. -/
def fifoCheck (log : List DistEvent) : Bool :=
  log.all (fun a => log.all (fun b =>
    (a.kind != .deliver) || (b.kind != .deliver) || (a.chan != b.chan) ||
    (a.evId >= b.evId) || (a.seq < b.seq)))

/-- Causal delivery check (Sections 5.3, 5.6): every message whose send
strictly causally precedes this delivery's send and whose own delivery is
also observed at this node is delivered there first. Channels are
point-to-point, so a causally-preceding message sent to a different node is
not observable at this node and does not block it; what the check forbids
is observing the effect before its observed cause (spec 7.3). -/
def causalDeliveryCheck (log : List DistEvent) : Bool :=
  log.all (fun e =>
    (e.kind != .deliver) || log.all (fun s =>
      (s.kind != .send) || (s.msg == e.msg) || !(vcCausalBefore s.clock e.clock) ||
      log.all (fun d =>
        (d.kind != .deliver) || (d.msg != s.msg) || (d.node != e.node) ||
        (d.evId < e.evId))))

/-- A well-ordered two-message history on one channel: sends in sequence
order, deliveries in sequence order, clocks ticked per send. -/
def demoLog : List DistEvent :=
  [ { evId := 0, kind := .send, node := 0, msg := 0, chan := 7, seq := 0, clock := [1, 0] },
    { evId := 1, kind := .send, node := 0, msg := 1, chan := 7, seq := 1, clock := [2, 0] },
    { evId := 2, kind := .deliver, node := 1, msg := 0, chan := 7, seq := 0, clock := [1, 0] },
    { evId := 3, kind := .deliver, node := 1, msg := 1, chan := 7, seq := 1, clock := [2, 0] } ]

/-- A reordered history on the same channel: the second-sent message is
delivered first. -/
def reorderLog : List DistEvent :=
  [ { evId := 0, kind := .send, node := 0, msg := 0, chan := 7, seq := 0, clock := [1, 0] },
    { evId := 1, kind := .send, node := 0, msg := 1, chan := 7, seq := 1, clock := [2, 0] },
    { evId := 2, kind := .deliver, node := 1, msg := 1, chan := 7, seq := 1, clock := [2, 0] },
    { evId := 3, kind := .deliver, node := 1, msg := 0, chan := 7, seq := 0, clock := [1, 0] } ]

/-- The FIFO checker rejects out-of-order delivery on a channel: the
reordered two-message history fails the per-channel order check
(Section 4.3). -/
theorem fifoCheck_rejectsReorder : fifoCheck reorderLog = false := by
  decide

/-- The ordered history passes both the FIFO and the causal-delivery
check, and the reordered history fails causal delivery: message 0
causally precedes message 1 but is delivered after it (Section 5.6). -/
example : fifoCheck demoLog = true ∧ causalDeliveryCheck demoLog = true
    ∧ causalDeliveryCheck reorderLog = false := by
  decide

/-! ## Consistency models as data (Section 7, 030-I6) -/

/-- The consistency profiles of the model (Section 7). -/
inductive ConsistencyModel where
  | linearizable
  | sequential
  | causal
  | eventual
deriving DecidableEq, Repr

/-- One operation of a finite history: identity, executing node, kind,
argument (written value for writes, observed value for reads), and the
real-time invocation and response instants (Section 7.1). -/
structure DistOp where
  opId : Nat
  node : Nat
  isWrite : Bool
  arg : Nat
  tBegin : Nat
  tEnd : Nat
deriving DecidableEq, Repr

/-- A default operation used only to totalize the replay of invalid
candidates; valid candidates contain only history operations. -/
def defaultOp : DistOp :=
  { opId := 0, node := 0, isWrite := false, arg := 0, tBegin := 0, tEnd := 0 }

/-- Look up an operation by identity. -/
def opById (ops : List DistOp) (i : Nat) : Option DistOp :=
  ops.find? (fun o => o.opId == i)

/-- The position of an operation identity in a candidate order. -/
def candPos : List Nat → Nat → Nat
  | [], _ => 0
  | x :: xs, i => if x == i then 0 else (candPos xs i) + 1

/-- A candidate order covers the history exactly: same length, and every
operation appears exactly once. -/
def coversOnce (ops : List DistOp) (cand : List Nat) : Bool :=
  (cand.length == ops.length) && ops.all (fun o => cand.count o.opId == 1)

/-- Real-time order: if operation a completes before operation b begins, a
precedes b in the candidate order (Section 7.1). -/
def rtRespects (ops : List DistOp) (cand : List Nat) : Bool :=
  ops.all (fun a => ops.all (fun b =>
    (a.opId == b.opId) || (b.tBegin < a.tEnd) ||
    (candPos cand a.opId < candPos cand b.opId)))

/-- Program order: if operations a and b run on one node and a completes
before b begins, a precedes b in the candidate order (Section 7.2). -/
def programOrderRespects (ops : List DistOp) (cand : List Nat) : Bool :=
  ops.all (fun a => ops.all (fun b =>
    (a.node != b.node) || (a.opId == b.opId) || (b.tBegin < a.tEnd) ||
    (candPos cand a.opId < candPos cand b.opId)))

/-- Sequential legality of a register order: a read observes the value of
the last preceding write; the initial value is zero. -/
def seqLegal : List DistOp → Nat → Bool
  | [], _ => true
  | o :: rest, v =>
    if o.isWrite then seqLegal rest o.arg else (o.arg == v) && seqLegal rest v

/-- Linearizability by candidate verification (Section 7.1): the candidate
order must cover each operation exactly once, respect real-time order,
and be a legal sequential register execution. Checking a supplied
candidate is total and decidable on finite histories. -/
def linCheck (ops : List DistOp) (cand : List Nat) : Bool :=
  coversOnce ops cand && rtRespects ops cand &&
  seqLegal (cand.map (fun i => (opById ops i).getD defaultOp)) 0

/-- Sequential consistency by candidate verification (Section 7.2): the
candidate must cover each operation exactly once, preserve per-node
program order, and be a legal sequential register execution; real-time
order across nodes is not required. -/
def seqCheck (ops : List DistOp) (cand : List Nat) : Bool :=
  coversOnce ops cand && programOrderRespects ops cand &&
  seqLegal (cand.map (fun i => (opById ops i).getD defaultOp)) 0

/-- Whether all replica version counters agree (Section 7.4). -/
def replicasConverged (versions : List Nat) : Bool :=
  versions.all (fun v => v == versions.headD 0)

/-- Eventual consistency on a finite history (Section 7.4): if every sent
message has been delivered to its destination and no message remains in
flight (updates stopped and communication succeeded within the log), the
replica version counters must have converged. Delivery is to the message's
destination, not to every node. -/
def eventualCheck (log : List DistEvent) (nodes : List Nat)
    (replicaVersions : List Nat) : Bool :=
  let allDelivered :=
    log.all (fun e => (e.kind != .send) ||
      log.any (fun d => (d.kind == .deliver) && (d.msg == e.msg)))
  nodes.isEmpty || (!allDelivered || replicasConverged replicaVersions)

/-- The registry entry of a consistency profile (Section 7.8): a
consistency claim names its model, its history model, and its ordering,
visibility, and convergence requirements (030-I6). -/
structure ConsistencyProfile where
  model : ConsistencyModel
  historyModel : String
  requiresRealTime : Bool
  requiresProgramOrder : Bool
  requiresCausal : Bool
  requiresConvergence : Bool
deriving DecidableEq, Repr

/-- The registered profiles of the four supported models (Section 7.8). -/
def profileOf : ConsistencyModel → ConsistencyProfile
  | .linearizable =>
    { model := .linearizable, historyModel := "finite-op-history",
      requiresRealTime := true, requiresProgramOrder := true,
      requiresCausal := false, requiresConvergence := false }
  | .sequential =>
    { model := .sequential, historyModel := "finite-op-history",
      requiresRealTime := false, requiresProgramOrder := true,
      requiresCausal := false, requiresConvergence := false }
  | .causal =>
    { model := .causal, historyModel := "finite-event-log",
      requiresRealTime := false, requiresProgramOrder := false,
      requiresCausal := true, requiresConvergence := false }
  | .eventual =>
    { model := .eventual, historyModel := "finite-event-log",
      requiresRealTime := false, requiresProgramOrder := false,
      requiresCausal := false, requiresConvergence := true }

/-! ## Fault classes as data (Section 6, 030-I5) -/

/-- The fault taxonomy: crash, omission, and Byzantine behavior remain
distinct (Section 6, 030-I5). -/
inductive DistFault where
  | crash
  | omission
  | byzantine
deriving DecidableEq, Repr

/-- Event-level fault classification over a finite log (Section 6): a crash
marker is a crash fault; a send whose message is never delivered in the
log is an omission (or a message still in flight, distinguishable only
with an explicit bound); a delivery whose message was never sent is
Byzantine (forged or replayed); all other events are healthy. -/
def distClassifyEvent (log : List DistEvent) (e : DistEvent) : Option DistFault :=
  match e.kind with
  | .crash => some .crash
  | .send =>
    if log.any (fun d => (d.kind == .deliver) && (d.msg == e.msg)) then none
    else some .omission
  | .deliver =>
    if log.any (fun s => (s.kind == .send) && (s.msg == e.msg)) then none
    else some .byzantine

/-! ## Replication and quorums (Sections 8, 10.6) -/

/-- An R/W quorum configuration over replicated members. -/
structure QuorumConfig where
  members : List Nat
  readSize : Nat
  writeSize : Nat
deriving DecidableEq, Repr

/-- The R/W intersection condition: every read quorum meets every write
quorum when R + W > N (Section 10.6). -/
def QuorumConfig.rwIntersects (q : QuorumConfig) : Bool :=
  q.readSize + q.writeSize > q.members.length

/-- Whether two explicit quorums share a member. -/
def quorumOverlap (a b : List Nat) : Bool := a.any (fun x => b.contains x)

/-- The majority (two-member) quorums of a three-node system. -/
def threeNodeMajorities : List (List Nat) := [[0, 1], [0, 2], [1, 2]]

/-- Representative quorum intersection: in a three-node system, every pair
of majority quorums shares a member (Section 10.6). -/
theorem quorum_majorities_intersect :
    threeNodeMajorities.all (fun a =>
      threeNodeMajorities.all (fun b => quorumOverlap a b)) = true := by
  decide

/-- The linearizability checker is deterministic: equal histories checked
with equal candidates yield equal verdicts, because the checker is a
total Bool-valued function of its inputs. -/
theorem linCheck_deterministic (h₁ h₂ : List DistOp) (c₁ c₂ : List Nat)
    (eh : h₁ = h₂) (ec : c₁ = c₂) : linCheck h₁ c₁ = linCheck h₂ c₂ := by
  rw [eh, ec]

/-- A three-operation register history: write 5, read 5, write 7. -/
def demoOps : List DistOp :=
  [ { opId := 0, node := 0, isWrite := true, arg := 5, tBegin := 1, tEnd := 2 },
    { opId := 1, node := 1, isWrite := false, arg := 5, tBegin := 3, tEnd := 4 },
    { opId := 2, node := 1, isWrite := true, arg := 7, tBegin := 5, tEnd := 6 } ]

/-- The real-time-respecting order [0, 1, 2] linearizes the history; the
order [1, 0, 2] violates the real-time precedence of operation 0 over
operation 1 and is rejected (Section 7.1). -/
example : linCheck demoOps [0, 1, 2] = true ∧ linCheck demoOps [1, 0, 2] = false := by
  decide

/-! ## Verdict records (Section 20, 030-I7) -/

/-- Verdict records for distributed claims (Section 20); safety and
liveness evidence are reported independently (030-I7). The consensus and
recovery statuses are produced only when a check over declared evidence
justifies them. -/
inductive DistVerdict where
  | provenLinearizable
  | provenSequentiallyConsistent
  | provenCausallyConsistent
  | provenEventualConvergence
  | provenAgreement
  | provenConsensusSafety
  | provenConsensusLiveness
  | provenSerializable
  | provenCrashSafe
  | provenPartitionBehavior
  | provenMessageIntegrity
  | consistencyViolation
  | consensusViolation
  | recoveryViolation
  | counterexampleFound
  | boundedVerified
  | conditionalProof
  | resourceExhausted
  | unknown
  | unsupported
  | invalidModel
deriving DecidableEq, Repr

/-- Map a consistency check on a finite history to its verdict: pass
`linCheck` or `seqCheck` results (with a candidate order),
`causalDeliveryCheck` results for the causal model, or `eventualCheck`
results for the eventual model, according to the claimed profile
(Section 20). -/
def consistencyVerdict (m : ConsistencyModel) (check : Bool) : DistVerdict :=
  if check then
    match m with
    | .linearizable => .provenLinearizable
    | .sequential => .provenSequentiallyConsistent
    | .causal => .provenCausallyConsistent
    | .eventual => .provenEventualConvergence
  else .consistencyViolation

/-! ## Decision-log consensus safety checking (Sections 10.2-10.4, 20) -/

/-- One recorded node decision: the deciding node, the consensus round, and
the decided value. -/
structure DistDecision where
  node : Nat
  round : Nat
  value : Nat
deriving DecidableEq, Repr

/-- Agreement over a decision log (Section 10.2): no two nodes decide
different values in the same round. -/
def consensusAgreementOk (ds : List DistDecision) : Bool :=
  ds.all (fun a => ds.all (fun b =>
    a.node == b.node || a.round != b.round || a.value == b.value))

/-- Validity over a decision log (Section 10.3): every decided value was
proposed by someone, under the simple validity rule `Decided(v) ⇒
Proposed(v)`. -/
def consensusValidityOk (proposed : List Nat) (ds : List DistDecision) : Bool :=
  ds.all (fun d => proposed.contains d.value)

/-- Integrity over a decision log (Section 10.4): a node decides at most
once per round — every (node, round) pair occurs in exactly one record. -/
def consensusIntegrityOk (ds : List DistDecision) : Bool :=
  ds.all (fun d =>
    decide ((ds.filter (fun e => e.node == d.node && e.round == d.round)).length == 1))

/-- The consensus-safety checker over a decision log (Sections 10.2-10.4):
agreement, validity, and integrity, checked independently over the declared
records and the declared proposal set. No consensus protocol is implemented
here — this verifies logs only. -/
def consensusLogSafe (proposed : List Nat) (ds : List DistDecision) : Bool :=
  consensusAgreementOk ds && consensusValidityOk proposed ds
    && consensusIntegrityOk ds

/-- Agreement verdict over a decision log (Section 20): a passing log is
agreement evidence; a failing one is a consensus violation. -/
def consensusAgreementVerdict (ds : List DistDecision) : DistVerdict :=
  if consensusAgreementOk ds then .provenAgreement else .consensusViolation

/-- Consensus-safety verdict over a decision log (Section 20): agreement,
integrity, and validity together establish consensus safety for the logged
rounds; any failure is a consensus violation. Liveness is reported
separately and is never inferred from a safety result (030-I7). -/
def consensusSafetyVerdict (proposed : List Nat) (ds : List DistDecision) :
    DistVerdict :=
  if consensusLogSafe proposed ds then .provenConsensusSafety
  else .consensusViolation

/-- The agreement checker detects the violation: two nodes deciding
different values in round 1 is a consensus violation, while the agreeing
log lifts to agreement evidence. -/
example :
    consensusAgreementVerdict [{ node := 0, round := 1, value := 5 },
                                { node := 1, round := 1, value := 7 }]
      = .consensusViolation
      ∧ consensusAgreementVerdict [{ node := 0, round := 1, value := 5 },
                                    { node := 1, round := 1, value := 5 }]
        = .provenAgreement := ⟨rfl, rfl⟩

/-- The full safety checker: the clean log (agreement, values that were
proposed, one decision per node per round) is consensus-safety evidence;
a value nobody proposed breaks validity; a node deciding twice in one round
breaks integrity. -/
example :
    consensusSafetyVerdict [5, 7]
        [{ node := 0, round := 1, value := 5 }, { node := 1, round := 1, value := 5 },
         { node := 2, round := 2, value := 7 }]
      = .provenConsensusSafety
      ∧ consensusSafetyVerdict [5]
          [{ node := 0, round := 1, value := 9 }]
        = .consensusViolation
      ∧ consensusSafetyVerdict [5]
          [{ node := 0, round := 1, value := 5 }, { node := 0, round := 1, value := 5 }]
        = .consensusViolation := ⟨rfl, rfl, rfl⟩

/-! ## Two-phase commit (spec §9.2) -/

/-- Coordinator states of two-phase commit (spec §9.2): working, prepared
(prepare requests outstanding or sent), committing, aborting, and lost
(the coordinator failed before persisting a decision). -/
inductive TwoPcCoord where
  | working
  | prepared
  | committing
  | aborting
  | lost
deriving DecidableEq, Repr

/-- Participant states of two-phase commit (spec §9.2). -/
inductive TwoPcPart where
  | working
  | prepared
  | committed
  | aborted
deriving DecidableEq, Repr

/-- Messages of two-phase commit (spec §9.2): prepare requests, votes,
final decisions, and delivery acknowledgements. -/
inductive TwoPcMsg where
  | prepare
  | voteYes
  | voteNo
  | decisionCommit
  | decisionAbort
  | ack
deriving DecidableEq, Repr

/-- Whether a message is a final decision (spec §9.2). -/
def TwoPcMsg.isDecision : TwoPcMsg → Bool
  | .decisionCommit => true
  | .decisionAbort => true
  | _ => false

/-- One logged two-phase-commit event: the message, the coordinator state
at emission, decision persistence, and the participant's transition. -/
structure TwoPcEvent where
  msg : TwoPcMsg
  coordBefore : TwoPcCoord
  persisted : Bool
  partBefore : TwoPcPart
  partAfter : TwoPcPart
deriving DecidableEq, Repr

/-- Decision authority (spec §9.2): a commit decision requires the
committing stage; an abort decision requires the aborting stage. -/
def TwoPcMsg.hasDecisionAuthority (m : TwoPcMsg) (c : TwoPcCoord) : Bool :=
  match m with
  | .decisionCommit => c == .committing
  | .decisionAbort => c == .aborting
  | _ => true

/-- Participant transition legality (spec §9.2): a participant prepares
from working, commits only from prepared on a delivered commit decision,
aborts from working or prepared on a delivered abort decision, and never
commits after a valid abort decision. -/
def twoPcPartStepLegal (e : TwoPcEvent) : Bool :=
  match e.msg with
  | .prepare =>
      e.partAfter == .prepared
        && (e.partBefore == .working || e.partBefore == .prepared)
  | .decisionCommit => e.partBefore == .prepared && e.partAfter == .committed
  | .decisionAbort =>
      (e.partBefore == .working || e.partBefore == .prepared)
        && e.partAfter == .aborted
  | _ => e.partAfter == e.partBefore

/-- Sequential scan backing the no-commit-after-abort obligation
(spec §9.2): no commit transition may occur after an abort decision has
appeared anywhere earlier in the log. -/
def twoPcScan (abortSeen : Bool) : List TwoPcEvent → Bool
  | [] => true
  | e :: rest =>
      if e.msg == .decisionCommit && abortSeen then false
      else twoPcScan (abortSeen || e.msg == .decisionAbort) rest

/-- No commit after a valid abort decision (spec §9.2). -/
def twoPcNoCommitAfterAbort (log : List TwoPcEvent) : Bool :=
  twoPcScan false log

/-- No conflicting final decisions (spec §9.2): the log never contains
both a commit decision and an abort decision. -/
def twoPcNoConflictingDecisions (log : List TwoPcEvent) : Bool :=
  !((log.any (fun e => e.msg == .decisionCommit))
    && (log.any (fun e => e.msg == .decisionAbort)))

/-- Decision persistence (spec §9.2): every delivered decision was
persisted before delivery. -/
def twoPcDecisionsPersisted (log : List TwoPcEvent) : Bool :=
  log.all (fun e => !e.msg.isDecision || e.persisted)

/-- The two-phase-commit safety checker (spec §9.2): participant legality,
decision authority, decision persistence, no commit after abort, and no
conflicting decisions. Liveness is analyzed separately; a blocked run
never supports a nonblocking claim. -/
def twoPcSafetyCheck (log : List TwoPcEvent) : Bool :=
  log.all twoPcPartStepLegal
  && log.all (fun e => TwoPcMsg.hasDecisionAuthority e.msg e.coordBefore)
  && twoPcDecisionsPersisted log
  && twoPcNoCommitAfterAbort log
  && twoPcNoConflictingDecisions log

/-- The blocking honesty classification (spec §9.2): coordinator loss
before a persisted decision leaves prepared participants undecided; the
verdict reports blocking, never an uncertified nonblocking claim. -/
inductive TwoPcVerdict where
  | safetyEstablished
  | blockedOnCoordinatorLoss
  | safetyViolation
deriving DecidableEq, Repr

/-- Classify a run (spec §9.2): coordinator loss with undecided prepared
participants is blocking first; otherwise the safety checker decides. -/
def twoPcVerdict (coord : TwoPcCoord) (parts : List TwoPcPart)
    (log : List TwoPcEvent) : TwoPcVerdict :=
  if coord == .lost && parts.any (fun p => p == .prepared)
  then .blockedOnCoordinatorLoss
  else if twoPcSafetyCheck log then .safetyEstablished else .safetyViolation

/-- A blocked run never doubles as an established-safety verdict. -/
theorem twoPcVerdict_blocked_ne_established (coord : TwoPcCoord)
    (parts : List TwoPcPart) (log : List TwoPcEvent)
    (h : twoPcVerdict coord parts log = .blockedOnCoordinatorLoss) :
    twoPcVerdict coord parts log ≠ .safetyEstablished := by
  rw [h]
  simp

/-- Representative cases (spec §9.2): an authorized commit is safe; a
commit without authority violates; a lost coordinator is blocked. -/
example :
    twoPcVerdict .committing [.prepared]
      [{ msg := .decisionCommit, coordBefore := .committing, persisted := true
         partBefore := .prepared, partAfter := .committed }]
      = .safetyEstablished
    ∧ twoPcVerdict .working [.prepared]
      [{ msg := .decisionCommit, coordBefore := .working, persisted := true
         partBefore := .prepared, partAfter := .committed }]
      = .safetyViolation
    ∧ twoPcVerdict .lost [.prepared] [] = .blockedOnCoordinatorLoss :=
  ⟨rfl, rfl, rfl⟩

end L0
