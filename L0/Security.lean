/- CEP:FILE: L0/Security.lean
CEP:WHAT: The L0 security semantics (L0-FOUNDATION-032): the
  security label lattice over levels and compartments; protected
  assets, security domains, threat models, principals, authority;
  labeled data with explicit flow edges; no-read-up/no-write-down
  flow checking with the program-counter join for implicit flows;
  principled declassification; noninterference over a deterministic
  two-run experiment; taint with integrity dual; side-channel
  classification; memory/privilege authority; availability contracts;
  concurrent and distributed security checks; collect discovery;
  security verdicts.
CEP:WHY: design.md L0-FOUNDATION-032 requires claims to be formal
  properties over a declared threat and observation model: no
  read-up, no write-down, declassification only with reason and
  authority, low-equal runs and equal low observations, so a
  secret guard taints assignments in both branches.
CEP:CLASS: CEP-2
CEP:STATUS: complete
CEP:FAILURE: Total functions; explicit verdicts; unknown is never
  silently classified as secure; no panics.
CEP:ASSUMES: Lean 4 core only; compartments are membership bit
  vectors; two-run experiment deterministic, termination-insensitive.
CEP:COST: join/meet O(compartments); flowCheck O(edges); pcFlowCheck
  O(statements); niSearch O(fuel); remaining checks O(records).
CEP:EVIDENCE: design.md L0-FOUNDATION-032 secs. 2-10, 11, 13, 14, 18.4,
  19, 21 (PO-032-001..018, implicit-flow coverage PO-032-008), 24 inv.
  1-19; theorems SecLabel.join_comm/join_idem,
  flowCheck_deterministic/rejectsReadUp, flow_noUnauthorizedFlow,
  pcFlowCheck_deterministic, declassifyGate_requiresAuthority,
  NI_noninterference, niCheck_deterministic, secDiscovery_candidates_unverified.
-/

import L0.Basic

namespace L0

/-! ## Security labels: levels, compartments, and the lattice (spec 6.1-6.4) -/

/-- Classification levels ordered from least to most restrictive
(spec 6.1); declared names, not universal meanings. `pub` is the spec's
"public" level and `internalUse` its "internal" level, renamed to avoid
the Lean keywords `public` and `internal`. -/
inductive SecLevel where
  | pub
  | internalUse
  | confidential
  | restricted
  | secret
deriving DecidableEq, Repr

/-- Total rank making the level order explicit: pub < internalUse <
confidential < restricted < secret. -/
def SecLevel.rank : SecLevel → Nat
  | .pub => 0
  | .internalUse => 1
  | .confidential => 2
  | .restricted => 3
  | .secret => 4

/-- Compartment sets are membership bit vectors over the declared
compartment universe: bit i records membership in compartment i
(spec 6.4). Union of two vectors, pointwise or. -/
def SecComps.union : List Bool → List Bool → List Bool
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x || y) :: SecComps.union xs ys

/-- Pointwise intersection of two compartment vectors. -/
def SecComps.inter : List Bool → List Bool → List Bool
  | [], _ => []
  | _, [] => []
  | x :: xs, y :: ys => (x && y) :: SecComps.inter xs ys

/-- Pointwise implication: every compartment held by the left vector
is held by the right one; a held bit beyond the right vector is a
violation. -/
def SecComps.subset : List Bool → List Bool → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => (!x || y) && SecComps.subset xs ys

/-- The compartment set holding exactly compartment i: i false bits
followed by one true bit. -/
def SecComps.single (i : Nat) : List Bool :=
  List.replicate i false ++ [true]

/-- Union of compartment vectors is commutative (lattice law). -/
private theorem SecComps.union_comm (a b : List Bool) :
    SecComps.union a b = SecComps.union b a := by
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons x xs ih =>
    cases b with
    | nil => rfl
    | cons y ys =>
      simp only [SecComps.union]
      rw [ih ys]
      cases x <;> cases y <;> rfl

/-- Union of a compartment vector with itself is itself (lattice law). -/
private theorem SecComps.union_idem (a : List Bool) :
    SecComps.union a a = a := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    simp only [SecComps.union]
    rw [ih]
    cases x <;> rfl

/-- A security label: a confidentiality level plus a compartment set
(spec 6). -/
structure SecLabel where
  level : SecLevel
  comps : List Bool
deriving DecidableEq, Repr

/-- The flows-to order: information labeled `a` may flow into context
`b` when b's level is at least as restrictive and b holds every
compartment of a (no read-up and no write-down, spec 6.1, 7). -/
def SecLabel.leq (a b : SecLabel) : Bool :=
  a.level.rank <= b.level.rank && SecComps.subset a.comps b.comps

/-- Join: the least upper bound - the more restrictive level and the
union of compartments (conservative propagation, spec 6.5). -/
def SecLabel.join (a b : SecLabel) : SecLabel :=
  { level := if a.level.rank <= b.level.rank then b.level else a.level,
    comps := SecComps.union a.comps b.comps }

/-- Meet: the greatest lower bound - the less restrictive level and
the intersection of compartments. -/
def SecLabel.meet (a b : SecLabel) : SecLabel :=
  { level := if a.level.rank <= b.level.rank then a.level else b.level,
    comps := SecComps.inter a.comps b.comps }

/-- Join is commutative (lattice law). -/
theorem SecLabel.join_comm (a b : SecLabel) : a.join b = b.join a := by
  cases a with
  | mk la ca =>
    cases b with
    | mk lb cb =>
      cases la <;> cases lb <;>
        (simp [SecLabel.join, SecLevel.rank, SecComps.union_comm ca cb])

/-- Join is idempotent (lattice law). -/
theorem SecLabel.join_idem (a : SecLabel) : a.join a = a := by
  cases a with
  | mk la ca =>
    cases la <;>
      (simp only [SecLabel.join];
       rw [SecComps.union_idem ca];
       rfl)

/-! ## Integrity levels and taint (spec 6.2, 10) -/

/-- Integrity levels: trustworthiness, dual to confidentiality and
declared separately from it (spec 6.2). -/
inductive SecIntegrity where
  | untrusted
  | validated
  | trusted
  | systemCritical
deriving DecidableEq, Repr

/-- Total rank making the integrity order explicit:
untrusted < validated < trusted < systemCritical. -/
def SecIntegrity.rank : SecIntegrity → Nat
  | .untrusted => 0
  | .validated => 1
  | .trusted => 2
  | .systemCritical => 3

/-- Taint: origin, integrity classification, transformation trace,
and trust evidence (spec 10.2). -/
structure SecTaint where
  origin : String
  integrity : SecIntegrity
  transformations : List String
  trustEvidence : Bool
deriving DecidableEq, Repr

/-- Taint propagation: combining information takes the least integrity
of the two inputs - untrusted influence is never silently elevated
(spec 10.1, 10.3). -/
def SecTaint.combine (a b : SecTaint) : SecTaint :=
  { origin := a.origin ++ "+" ++ b.origin,
    integrity :=
      if a.integrity.rank <= b.integrity.rank then a.integrity else b.integrity,
    transformations := a.transformations ++ b.transformations,
    trustEvidence := a.trustEvidence && b.trustEvidence }

/-- Trust-elevation gate: taint rises to validated only through an
explicit validation contract backed by fresh evidence; already-evidenced
taint passes through unchanged; taint without evidence is denied - a
syntactically valid value is not automatically trusted (spec 10.3). -/
def SecTaint.elevate (t : SecTaint) (contract : String) (evidence : Bool) :
    Option SecTaint :=
  if evidence then
    some { origin := t.origin,
           integrity := if SecIntegrity.rank t.integrity < SecIntegrity.rank .validated
             then .validated else t.integrity,
           transformations := t.transformations ++ ["validated:" ++ contract],
           trustEvidence := true }
  else if t.trustEvidence then some t
  else none

/-- A sensitive sink demands at least validated integrity: unvalidated
input reaching a sensitive sink is rejected (spec 10.1, 10.4). -/
def SecTaint.sinkSafe (t : SecTaint) : Bool :=
  SecIntegrity.rank .validated <= t.integrity.rank

/-! ## Principals and authority (spec 5) -/

/-- A principal: an entity whose actions are subject to policy (spec 5).
Claimed identity is not authenticated identity (spec 5.1), so
authentication is explicit; clearance bounds reads and
integrityAuthority bounds writes; canDeclassify is separate authority. -/
structure SecPrincipal where
  ident : String
  authenticated : Bool
  clearance : SecLabel
  integrityAuthority : SecIntegrity
  canDeclassify : Bool
deriving DecidableEq, Repr

/-! ## Protected assets and security domains (spec 3) -/

/-- A protected asset: identity, kind, owner, confidentiality
classification, and integrity level (spec 3, 3.1). -/
structure SecAsset where
  ident : String
  kind : String
  owner : String
  classification : SecLabel
  integrity : SecIntegrity
deriving DecidableEq, Repr

/-- A security domain: assets and principals governed by one policy,
with a declared boundary of exported interface names (spec 3.2). -/
structure SecDomain where
  ident : String
  assets : List SecAsset
  principals : List SecPrincipal
  policy : String
  boundary : List String
deriving DecidableEq, Repr

/-- Domain isolation (spec 3.3): every principal of d1 reading every
asset of d2 must either fail the clearance check or hit an asset
explicitly exported through d2's boundary. -/
def SecDomain.isolatedFrom (d1 d2 : SecDomain) : Bool :=
  d1.principals.all (fun p =>
    d2.assets.all (fun a =>
      !(a.classification.leq p.clearance) || d2.boundary.contains a.ident))

/-! ## Threat models and adversaries (spec 4) -/

/-- Adversary classes (spec 4.1). -/
inductive SecAdversaryKind where
  | externalAdversary
  | authenticatedAdversary
  | maliciousInsider
  | compromisedComponent
  | byzantineParticipant
  | physicalAdversary
deriving DecidableEq, Repr

/-- The interference class of the adversary: independent actors, or a
colluding coalition (spec 4.2); guarantees against independent
adversaries do not transfer to colluding ones. -/
inductive SecInterference where
  | independent
  | colluding
deriving DecidableEq, Repr

/-- The threat-model record (spec 4): the adversary's action interface
(capabilities), knowledge, control, resources, goals, explicitly excluded
capabilities (limits), and the interference class. A security claim
without one is meaningless (spec 24, invariant 1). -/
structure SecThreatModel where
  adversary : SecAdversaryKind
  capabilities : List String
  knowledge : List String
  control : List String
  resources : List String
  goals : List String
  limits : List String
  interference : SecInterference
deriving DecidableEq, Repr

/-- Threat-model validity (spec 4.4): the adversary's action interface
and goals must be declared; an unnamed threat model is invalid. -/
def SecThreatModel.valid (t : SecThreatModel) : Bool :=
  !(t.capabilities.isEmpty) && !(t.goals.isEmpty)

/-! ## Labeled data and labeled operations (spec 6.5) -/

/-- Labeled data: a payload carrying its security label (spec 6). -/
structure LabeledData where
  payload : Nat
  label : SecLabel
deriving DecidableEq, Repr

/-- A labeled operation combines payloads and conservatively joins
labels: the result label is at least as protective as both inputs
(spec 6.5). -/
def LabeledData.combine (a b : LabeledData) : LabeledData :=
  { payload := a.payload + b.payload, label := a.label.join b.label }

/-! ## Principled declassification (spec 8.4) -/

/-- A justification for releasing protected information (spec 8.4): the
declared reason, the condition under which release is permitted, the
authorizing principal, the observer-facing target label, and the
policy-event provenance. An unexplained label reduction is not a
declassification. -/
structure SecDeclass where
  reason : String
  condition : Bool
  authority : SecPrincipal
  target : SecLabel
  provenance : String
deriving DecidableEq, Repr

/-- Declassification outcome: the released label, or an explicit denial. -/
inductive SecGateResult where
  | released (lab : SecLabel)
  | denied (why : String)
deriving DecidableEq, Repr

/-- The declared public label: pub level, no compartments. -/
def secPublic : SecLabel := { level := .pub, comps := [] }

/-- A secret label holding compartment 0. -/
def secSecret : SecLabel := { level := .secret, comps := [true] }

/-- The declassification gate: lowering information from `src` to `dst`
is permitted only with a justification whose reason is nonempty, whose
condition holds, whose authority is authenticated and holds
declassification authority, whose target label is exactly `dst`, and
only when `dst` is at or below `src` (a genuine release, spec 8.4). -/
def declassifyGate (j : Option SecDeclass) (src dst : SecLabel) : SecGateResult :=
  match j with
  | none => .denied "no-justification"
  | some j =>
    if j.reason.isEmpty then .denied "no-reason"
    else if !j.condition then .denied "condition-fails"
    else if !j.authority.authenticated then .denied "authority-unauthenticated"
    else if !j.authority.canDeclassify then .denied "no-declassification-authority"
    else if !(dst.leq src) then .denied "not-a-release"
    else if j.target = dst then .released dst else .denied "target-mismatch"

/-- Declassification requires authority (spec 8.4, invariant 9): a
conditioned, provenance-carrying release naming an authenticated
principal WITHOUT declassification authority is denied. -/
theorem declassifyGate_requiresAuthority :
    declassifyGate
      (some { reason := "release-summary", condition := true,
              authority := { ident := "auditor", authenticated := true,
                             clearance := secPublic, integrityAuthority := .trusted,
                             canDeclassify := false },
              target := secPublic, provenance := "pol-evt-1" })
      secSecret secPublic
      = .denied "no-declassification-authority" := rfl

/-! ## Explicit flow edges and the flow checker (spec 6.1, 7) -/

/-- The kind of an information-flow edge (spec 7.1, 7.2, 8.4). -/
inductive FlowKind where
  | read
  | write
  | declass
deriving DecidableEq, Repr

/-- The authorization decision (spec 5.3, 5.5): authentication is
necessary but never sufficient - a read requires no read-up, a write
requires the sink's integrity to be dominated by the principal's
integrity authority, and a declassification requires explicit
declassification authority. -/
def SecPrincipal.authorizes (p : SecPrincipal) (action : FlowKind)
    (asset : SecAsset) : Bool :=
  p.authenticated &&
  match action with
  | .read => asset.classification.leq p.clearance
  | .write => asset.integrity.rank <= p.integrityAuthority.rank
  | .declass => p.canDeclassify

/-- One explicit flow edge: source label, destination label, kind, and
the declassification justification when the edge is a release (spec 7). -/
structure FlowEdge where
  src : SecLabel
  dst : SecLabel
  kind : FlowKind
  sinkIntegrity : SecIntegrity
  justification : Option SecDeclass
deriving DecidableEq, Repr

/-- Per-edge verdicts: the checker's explicit failure modes. -/
inductive FlowVerdict where
  | ok
  | unauthenticated
  | readUp
  | writeDown
  | writeUnauthorized
  | badDeclass (why : String)
deriving DecidableEq, Repr

/-- Is the per-edge verdict a pass? -/
def FlowVerdict.isOk : FlowVerdict → Bool
  | .ok => true
  | .unauthenticated => false
  | .readUp => false
  | .writeDown => false
  | .writeUnauthorized => false
  | .badDeclass _ => false

/-- Check one flow edge for actor `p` (complete mediation, spec 5.3,
5.5): a read must not read up (the source must sit at or below the
actor's clearance); a write must not write down (the sink must sit at or
above the information's label) and the sink's integrity must be
dominated by the actor's integrity authority; a declassification may
only pass through the principled gate (spec 6.1, 8.4). -/
def FlowEdge.check (p : SecPrincipal) (e : FlowEdge) : FlowVerdict :=
  if !p.authenticated then .unauthenticated
  else match e.kind with
    | .read => if e.src.leq p.clearance then .ok else .readUp
    | .write =>
        if !e.src.leq e.dst then .writeDown
        else if e.sinkIntegrity.rank <= p.integrityAuthority.rank then .ok
        else .writeUnauthorized
    | .declass =>
      match declassifyGate e.justification e.src e.dst with
      | .released _ => .ok
      | .denied why => .badDeclass why

/-- A flow fragment: a named list of explicit edges executed by one
actor. -/
structure FlowGraph where
  name : String
  actor : SecPrincipal
  edges : List FlowEdge
deriving DecidableEq, Repr

/-- The flow checker: the fragment complies with the no-read-up /
no-write-down fragment of the label policy iff every edge checks ok;
otherwise the first violating verdict is reported. O(edges). -/
def flowCheck (g : FlowGraph) : FlowVerdict :=
  match (g.edges.map (fun e => e.check g.actor)).filter (fun v => !v.isOk) with
  | [] => .ok
  | v :: _ => v

/-- The flow checker is deterministic: identical models yield identical
verdicts (a total function, no hidden state). -/
theorem flowCheck_deterministic (g₁ g₂ : FlowGraph) (h : g₁ = g₂) :
    flowCheck g₁ = flowCheck g₂ := by rw [h]

/-- A read-up attempt is rejected: an authenticated principal with
public clearance cannot read a secret asset (no read-up, spec 6.1). -/
theorem flowCheck_rejectsReadUp :
    flowCheck
      { name := "leak-attempt",
        actor := { ident := "guest", authenticated := true,
                   clearance := secPublic, integrityAuthority := .untrusted,
                   canDeclassify := false },
        edges := [{ src := secSecret, dst := secPublic, kind := .read,
                    sinkIntegrity := .untrusted, justification := none }] }
      = .readUp := rfl

/-- A compliant flow fragment: a public write into a public sink
(no write-down), a public read, and one fully authorized
declassification of a secret to the public. -/
def compliantFragment : FlowGraph :=
  { name := "compliant",
    actor := { ident := "service", authenticated := true,
               clearance := secSecret, integrityAuthority := .trusted,
               canDeclassify := false },
    edges :=
      [ { src := secPublic, dst := secPublic, kind := .write,
          sinkIntegrity := .trusted, justification := none },
        { src := secPublic, dst := secPublic, kind := .read,
          sinkIntegrity := .untrusted, justification := none },
        { src := secSecret, dst := secPublic, kind := .declass,
          sinkIntegrity := .untrusted, justification := some
            { reason := "release-summary", condition := true,
              authority := { ident := "owner", authenticated := true,
                             clearance := secSecret, integrityAuthority := .trusted,
                             canDeclassify := true },
              target := secPublic, provenance := "pol-evt-2" } } ] }

/-- No-unauthorized-flow for the modeled fragment (spec 7): a fragment
whose every edge is lattice-compliant, including one justified
declassification through the gate, checks ok. -/
theorem flow_noUnauthorizedFlow :
    flowCheck compliantFragment = .ok := rfl

/-! ## Statement-level flow checking and implicit flows (spec 7.2-7.3, PO-032-008) -/

/-- A statement of the minimal statement-level flow language: skip, an
assignment of one variable to another, or a conditional over a Boolean
condition variable with two branch statements. -/
inductive SecStmt where
  | skipS
  | assign (var : String) (expr : String)
  | ifS (cond : String) (thenS elseS : SecStmt)
deriving DecidableEq, Repr

/-- The variable-label environment of a statement-level check: the declared
security label of each named variable over the module's lattice. -/
abbrev SecVarEnv := List (String × SecLabel)

/-- Variable-label lookup: `none` when the variable is untracked. Untracked
variables are rejected rather than silently assumed (module failure policy). -/
def secVarLabel (env : SecVarEnv) (v : String) : Option SecLabel :=
  (env.find? (fun p => p.1 == v)).map (fun p => p.2)

/-- Statement-level flow checking with the program-counter join (spec
7.2-7.3, PO-032-008): the checker walks the statement under the lattice's
join, joining every branch condition's label into the program counter for
BOTH branches, and an assignment `x := e` is accepted exactly when the join
of the current program counter and `e`'s label flows to `x`'s label — the
classic implicit-flow rule: `if secret then pub := ...` propagates the
secret's label to `pub`'s required label, so the assignment is rejected when
`pub`'s clearance is below that join. Untracked variables are rejected. -/
def pcFlowCheck (env : SecVarEnv) (pc : SecLabel) : SecStmt → Bool
  | .skipS => true
  | .assign var expr =>
      match secVarLabel env expr, secVarLabel env var with
      | some le, some lv => (pc.join le).leq lv
      | _, _ => false
  | .ifS cond st se =>
      match secVarLabel env cond with
      | none => false
      | some lc => pcFlowCheck env (pc.join lc) st && pcFlowCheck env (pc.join lc) se

/-- The statement-level checker is deterministic: identical environments,
program counters, and statements yield identical verdicts (a total function
of its inputs). -/
theorem pcFlowCheck_deterministic (env₁ env₂ : SecVarEnv) (pc₁ pc₂ : SecLabel)
    (s₁ s₂ : SecStmt) (he : env₁ = env₂) (hpc : pc₁ = pc₂) (hs : s₁ = s₂) :
    pcFlowCheck env₁ pc₁ s₁ = pcFlowCheck env₂ pc₂ s₂ := by
  rw [he, hpc, hs]

/-- The classic implicit flow is rejected (spec 7.2-7.3, PO-032-008): the
secret branch condition's label is joined into the program counter, so
assigning into a public variable under `if s then ...` requires `pub` to
carry at least `s`'s label — even when the assigned expression is public. -/
example : pcFlowCheck
    [("s", secSecret), ("d", secPublic), ("pub", secPublic)]
    secPublic
    (SecStmt.ifS "s" (SecStmt.assign "pub" "d") SecStmt.skipS) = false := rfl

/-- The same statement with a public condition passes: the program counter
stays public and the assignment's required label flows to `pub`'s label. -/
example : pcFlowCheck
    [("s", secPublic), ("d", secPublic), ("pub", secPublic)]
    secPublic
    (SecStmt.ifS "s" (SecStmt.assign "pub" "d") SecStmt.skipS) = true := rfl

/-- Untracked variables are rejected, never silently assumed public (module
failure policy): an assignment mentioning an untracked variable fails. -/
example : pcFlowCheck [("pub", secPublic)] secPublic
    (SecStmt.assign "pub" "u") = false := rfl

/-- Nested branch conditions join: under a secret outer condition and a
restricted inner condition, the program counter reaches the join of both
labels, so an assignment into a confidential sink under the inner branch is
rejected. -/
example : pcFlowCheck
    [("s", secSecret), ("t", { level := .restricted, comps := [] }),
      ("d", secPublic), ("x", { level := .confidential, comps := [] })]
    secPublic
    (SecStmt.ifS "s" (SecStmt.ifS "t" (SecStmt.assign "x" "d") SecStmt.skipS)
      SecStmt.skipS) = false := rfl

/-! ## Noninterference over the two-run experiment (spec 8) -/

/-- Observations of the two-run experiment: expressions over the high
(secret) and low (public) inputs, small enough to analyze exactly. -/
inductive NIExpr where
  | const (n : Nat)
  | highVar
  | lowVar
  | add (a b : NIExpr)
deriving DecidableEq, Repr

/-- Total deterministic evaluation: the observation under high input h
and low input l. -/
def NIExpr.eval (e : NIExpr) (h l : Nat) : Nat :=
  match e with
  | .const n => n
  | .highVar => h
  | .lowVar => l
  | .add a b => a.eval h l + b.eval h l

/-- Static independence check: does the observation mention the high
input? `false` is a guarantee of independence; `true` only triggers a
bounded witness search - the approximation direction is disclosed
(spec 20.2). -/
def NIExpr.usesHigh : NIExpr → Bool
  | .const _ => false
  | .highVar => true
  | .lowVar => false
  | .add a b => a.usesHigh || b.usesHigh

/-- Noninterference for the modeled fragment (spec 8.1): if the
observation is certified independent of the high input, then any two
runs that are low-equal (the same low input) produce equal low
observations - deterministic and termination-insensitive within the
declared execution model. -/
theorem NI_noninterference (e : NIExpr) (h₁ h₂ l : Nat)
    (hnu : e.usesHigh = false) : e.eval h₁ l = e.eval h₂ l := by
  induction e with
  | const n => rfl
  | highVar => exact Bool.noConfusion hnu
  | lowVar => rfl
  | add a b iha ihb =>
    simp only [NIExpr.usesHigh] at hnu
    cases ha : a.usesHigh with
    | false =>
      cases hb : b.usesHigh with
      | false =>
        simp only [NIExpr.eval]
        rw [iha ha, ihb hb]
      | true =>
        rw [ha, hb] at hnu
        exact Bool.noConfusion hnu
    | true =>
      rw [ha] at hnu
      exact Bool.noConfusion hnu

/-- Noninterference verdicts for the fragment, aligned with the spec's
status list (18.4): unknown is never silently treated as secure. -/
inductive NIVerdict where
  | noninterfering
  | interfering (h1 h2 l : Nat)
  | boundedInconclusive
deriving DecidableEq, Repr

/-- Bounded witness search: scan (h1, h2, l) triples over the declared
bound of three values per dimension, decoding the index; returns the
first triple whose low observations differ, or none when the bound is
exhausted. O(fuel). -/
def niSearch : NIExpr → Nat → Nat → Option (Nat × Nat × Nat)
  | _, 0, _ => none
  | e, fuel + 1, idx =>
    let h1 := idx / 9
    let h2 := (idx / 3) % 3
    let l := idx % 3
    if e.eval h1 l != e.eval h2 l then some (h1, h2, l)
    else niSearch e fuel (idx + 1)

/-- The noninterference checker over the deterministic two-run
experiment: certified-independent observations are noninterfering;
otherwise a bounded witness search runs, and exhausting the bound
yields a bounded-inconclusive verdict - never a silent pass (spec 8,
invariants 17, 18). -/
def niCheck (e : NIExpr) : NIVerdict :=
  if e.usesHigh then
    match niSearch e 27 0 with
    | some (h1, h2, l) => .interfering h1 h2 l
    | none => .boundedInconclusive
  else .noninterfering

/-- The noninterference checker is deterministic: identical
observations yield identical verdicts. -/
theorem niCheck_deterministic (e₁ e₂ : NIExpr) (h : e₁ = e₂) :
    niCheck e₁ = niCheck e₂ := by rw [h]

/-! ## Side channels (spec 9) -/

/-- Observable channels, named per spec 9.1; a channel is covered only
when it is explicitly included in the observation model. -/
inductive SecChannel where
  | value
  | termination
  | timing
  | branchBehavior
  | memoryAccess
  | resourceUse
  | networkTraffic
  | powerEM
  | faultMessage
deriving DecidableEq, Repr

/-- Side-channel classification as data (spec 9, invariant 10): which
channel an operation may disclose through, whether the channel is
inside the declared observation model, and whether the behavior on that
channel is constant. A guarantee not naming its channel is not a
side-channel guarantee. -/
structure SecSideChannel where
  channel : SecChannel
  inObservationModel : Bool
  constantBehavior : Bool
deriving DecidableEq, Repr

/-- A classified side channel is acceptable iff the channel is outside
the declared observation model or the behavior on it is constant. -/
def SecSideChannel.acceptable (sc : SecSideChannel) : Bool :=
  !(sc.inObservationModel) || sc.constantBehavior

/-! ## Security verdicts (spec 18.4) -/

/-- Top-level security verdicts, aligned with the spec's status list
(18.4); several may coexist, and unknown is never silently secure. -/
inductive SecVerdict where
  | provenFlowCompliant
  | provenNoninterfering
  | provenConfidential
  | provenIntegrity
  | provenAuthorized
  | provenIsolated
  | provenPolicyCompliant
  | provenSecureUnderThreatModel
  | confirmedViolation (why : String)
  | conditionalProof (condition : String)
  | boundedResult (bound : String)
  | potentialSecurityViolation
  | empiricalSecurityEvidence
  | unknown
  | unsupported
  | invalidThreatModel (why : String)
  | invalidSecurityPolicy
  | resourceExhausted
  | dependencyInvalid
deriving DecidableEq, Repr

/-- Lift a noninterference verdict into the top-level verdict language;
an inconclusive bounded result is never lifted to a proven status
(invariants 17, 18). -/
def secVerdictOfNI : NIVerdict → SecVerdict
  | .noninterfering => .provenNoninterfering
  | .interfering _ _ _ => .confirmedViolation "low-observations-diverge"
  | .boundedInconclusive => .boundedResult "witness-search-bound-exhausted"

/-- Lift the domain-isolation check into the verdict language (spec 18.4,
3.3): a checked isolation property is evidence for ProvenIsolated; a failed
check is a confirmed violation within the declared domain model. -/
def secVerdictOfIsolation (d1 d2 : SecDomain) : SecVerdict :=
  if d1.isolatedFrom d2 then .provenIsolated
  else .confirmedViolation "domain-isolation-violation"

/-- A threat model alone certifies nothing (spec 24, invariant 1): a valid
threat model leaves the security status unknown rather than silently
secure; an invalid one is reported as such. -/
def secVerdictOfThreatModel (t : SecThreatModel) : SecVerdict :=
  if t.valid then .unknown
  else .invalidThreatModel "undeclared-capabilities-or-goals"

/-- The sample protected asset used by the isolation verdict examples: a
secret-classified file. -/
def secSampleAsset : SecAsset :=
  { ident := "a", kind := "file", owner := "o",
    classification := secSecret, integrity := .trusted }

/-- The sample auditing domain: one authenticated principal with public
clearance. -/
def secSampleAuditor : SecDomain :=
  { ident := "d1", assets := [],
    principals := [{ ident := "p", authenticated := true, clearance := secPublic,
                     integrityAuthority := .untrusted, canDeclassify := false }],
    policy := "deny", boundary := [] }

/-- The sample holding domain: the protected asset is unexported. -/
def secSampleHolder : SecDomain :=
  { ident := "d2", assets := [secSampleAsset],
    principals := [], policy := "deny", boundary := [] }

/-- The elevated auditor: a principal cleared for the protected asset
itself. -/
def secSampleElevated : SecDomain :=
  { secSampleAuditor with
    principals := [{ ident := "p", authenticated := true, clearance := secSecret,
                     integrityAuthority := .untrusted, canDeclassify := false }] }

/-- Isolation evidence lifts to ProvenIsolated (spec 18.4): a domain whose
principals cannot read any unexported asset of another domain checks
isolated, while a cleared principal reading an unexported asset defeats
isolation and is reported as a confirmed violation. -/
example :
    secVerdictOfIsolation secSampleAuditor secSampleHolder = .provenIsolated
      ∧ secVerdictOfIsolation secSampleElevated secSampleHolder
        = .confirmedViolation "domain-isolation-violation" := ⟨rfl, rfl⟩

/-- An invalid threat model is reported, never silently accepted (spec 24,
invariant 1); a valid one certifies nothing by itself. -/
example :
    secVerdictOfThreatModel
      { adversary := .externalAdversary, capabilities := [], knowledge := [],
        control := [], resources := [], goals := [], limits := [],
        interference := .independent }
      = .invalidThreatModel "undeclared-capabilities-or-goals"
      ∧ secVerdictOfThreatModel
          { adversary := .externalAdversary, capabilities := ["read-network"],
            knowledge := [], control := [], resources := [], goals := ["exfiltrate"],
            limits := [], interference := .independent }
        = .unknown := ⟨rfl, rfl⟩

/-! ## Memory, capability, and privilege authority (spec §11) -/

/-- The memory-access authority obligations (spec §11.1): every protected
memory operation is justified by valid lifetime, correct bounds, required
permissions, correct ownership or borrowing, and the applicable security
policy. A numeric address alone establishes no authority; FOUNDATION-010
remains authoritative for the capability record itself. -/
structure SecMemAuthority where
  objId : Nat
  lifetimeValid : Bool
  boundsOk : Bool
  permsOk : Bool
  ownershipOk : Bool
  policyOk : Bool
deriving DecidableEq, Repr

/-- Whether every authority obligation holds (spec §11.1). -/
def SecMemAuthority.ok (a : SecMemAuthority) : Bool :=
  a.lifetimeValid && a.boundsOk && a.permsOk && a.ownershipOk
    && a.policyOk

/-- A privilege transition between domains (spec §11.2): entering a
privilege domain requires explicit authorization by the declared
authority; an unauthorized transition is a security violation, never an
implicit escalation. -/
structure SecPrivilegeStep where
  originDomain : Nat
  targetDomain : Nat
  authorized : Bool
deriving DecidableEq, Repr

/-- Privilege-transition legality (spec §11.2). -/
def secPrivilegeStepOk (s : SecPrivilegeStep) : Bool :=
  s.originDomain == s.targetDomain || s.authorized

/-! ## Availability and resource security (spec §13) -/

/-- An availability contract (spec §13.1): eventual or bounded response to
authorized requests, under declared failure and load conditions.
Availability is a security property, not ordinary performance. -/
structure SecAvailability where
  bounded : Bool
  bound : Nat
  failureAndLoadDeclared : Bool
deriving DecidableEq, Repr

/-- Whether an availability contract is checkable (spec §13.1): the
failure and load conditions must be declared, and a bounded contract
must carry a positive bound; an unbounded `eventually` claim stays a
liveness-shaped obligation, never a bounded guarantee. -/
def SecAvailability.checkable (a : SecAvailability) : Bool :=
  a.failureAndLoadDeclared && (!a.bounded || 0 < a.bound)

/-- Availability under resource exhaustion (spec §13): exhaustion inside
the declared failure and load conditions does not void the contract;
exhaustion outside them is a violation of the availability claim. -/
inductive SecResourceVerdict where
  | serviceMaintained
  | exhausted
deriving DecidableEq, Repr

def secAvailabilityUnderExhaustion (_a : SecAvailability)
    (exhaustionDeclared : Bool) : SecResourceVerdict :=
  if exhaustionDeclared then .serviceMaintained else .exhausted

/-! ## Security under concurrency and distribution (spec §14) -/

/-- Concurrent-security obligations (spec §14.1): race-free authorization,
atomic security-sensitive state changes, safe privilege transitions, a
consistent access-control state, and no authorization time-of-check/
time-of-use gap — a correct sequential authorization check may become
unsafe when the checked state changes before the protected operation. -/
structure SecConcurrentChecks where
  raceFreeAuthorization : Bool
  atomicSensitiveUpdates : Bool
  safePrivilegeTransitions : Bool
  consistentAccessControlState : Bool
  noToctou : Bool
deriving DecidableEq, Repr

/-- Whether every concurrent-security obligation holds (spec §14.1). -/
def SecConcurrentChecks.ok (c : SecConcurrentChecks) : Bool :=
  c.raceFreeAuthorization && c.atomicSensitiveUpdates
    && c.safePrivilegeTransitions && c.consistentAccessControlState
    && c.noToctou

/-- Distributed-security obligations (spec §14.2): identity across nodes,
declared trust boundaries, service authentication, and message
authenticity are declared per boundary; FOUNDATION-030 provides the
distributed semantics underneath. -/
structure SecDistributedChecks where
  identityAcrossNodes : Bool
  trustBoundariesDeclared : Bool
  serviceAuthentication : Bool
  messageAuthenticity : Bool
deriving DecidableEq, Repr

/-- Whether every distributed-security obligation holds (spec §14.2). -/
def SecDistributedChecks.ok (d : SecDistributedChecks) : Bool :=
  d.identityAcrossNodes && d.trustBoundariesDeclared
    && d.serviceAuthentication && d.messageAuthenticity

/-! ## Security discovery through collect (spec §19) -/

/-- A security discovery candidate (spec §19): an information flow, an
authorization path, an execution trace, or a privilege transition
surfaced by `collect`, carried with the query kind and the evidence of
the proposal. Candidates are unverified data, never conclusions. -/
structure SecCandidate where
  kind : String
  detail : String
  evidence : String
deriving DecidableEq, Repr

/-- A security discovery report (spec §19): candidates stay data beside
the verified model, never merged into it. -/
inductive SecDiscovery where
  | none
  | candidates (cs : List SecCandidate)
deriving DecidableEq, Repr

/-- Verified status of a security discovery report (spec §19): only an
empty report is verified; candidates are verified only by running them
through the flow checker, the authority gates, and the dedicated
checkers of this module. -/
def secDiscoveryVerified : SecDiscovery → Bool
  | .none => true
  | .candidates _ => false

/-- Discovered security candidates are never verified by the discovery
itself (spec §19). -/
theorem secDiscovery_candidates_unverified (cs : List SecCandidate) :
    secDiscoveryVerified (.candidates cs) = false := rfl

/-- Representative cases (spec §11, §13, §14, §19): a fully justified
memory authority holds while one missing obligation fails it; an
unauthorized privilege escalation is rejected; an undeclared exhaustion
is a violation; a TOCTOU gap voids the concurrent obligations; a
nonempty discovery report is unverified. -/
example :
    SecMemAuthority.ok ⟨1, true, true, true, true, true⟩
    ∧ !SecMemAuthority.ok ⟨1, true, true, true, false, true⟩
    ∧ !secPrivilegeStepOk ⟨0, 1, false⟩
    ∧ secPrivilegeStepOk ⟨0, 1, true⟩
    ∧ SecAvailability.checkable ⟨true, 5, true⟩
    ∧ !SecAvailability.checkable ⟨true, 0, true⟩
    ∧ secAvailabilityUnderExhaustion ⟨true, 5, true⟩ true
      = .serviceMaintained
    ∧ secAvailabilityUnderExhaustion ⟨true, 5, true⟩ false = .exhausted
    ∧ !SecConcurrentChecks.ok
      { raceFreeAuthorization := true, atomicSensitiveUpdates := true
        safePrivilegeTransitions := true
        consistentAccessControlState := true, noToctou := false }
    ∧ SecDistributedChecks.ok
      { identityAcrossNodes := true, trustBoundariesDeclared := true
        serviceAuthentication := true, messageAuthenticity := true }
    ∧ !secDiscoveryVerified (.candidates
      [{ kind := "information_flows", detail := "secret to public"
         evidence := "collect query" }]) := by
  decide

end L0
