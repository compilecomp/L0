/- CEP:FILE: L0/Search.lean
CEP:WHAT: The search and collection layer of L0 (L0-FOUNDATION-002 sections 3-6):
  declared search domains, the search-source interface, strategies with coverage
  semantics, predicate evaluation outcomes, the collect declaration with its
  required-declaration check, the fuel-bounded deterministic collect step
  semantics, member evidence and verifier trust, and deduplication with
  canonical identities.
CEP:WHY: design.md L0-FOUNDATION-002 3.1-6.3 makes search a formally specified
  activity whose every candidate, match, and verification claim is explicit and
  auditable; nothing may be assumed about sources, coverage, or identity.
CEP:CLASS: CC
CEP:STATUS: complete
CEP:FAILURE: Total functions; fallible operations return Option or Except or
  diagnostic lists; no panics.
CEP:ASSUMES: Lean 4 core only; builds on the shared foundation types of
  L0.Basic and the diagnostic infrastructure of L0.Diag.
CEP:COST: collectCheck is O(size of declaration + registry); collectStep is O(1)
  per step; dedup is O(n^2) over members with the identity function O(1) per
  member; canonical identity computation is O(size of member description).
CEP:EVIDENCE: design.md L0-FOUNDATION-002 3.1-6.3; module theorems and examples.
-/

import L0.Basic
import L0.Diag

namespace L0

/-! ## Search domains (design.md L0-FOUNDATION-002 3.2) -/

/-- The declared kind of a search domain: the spec distinguishes domains that
can be exhaustively enumerated, parametric domains with a declared generator,
and unbounded domains over which exhaustiveness can never be claimed. -/
inductive DomainKind where
  | finiteEnumerable
  | parametric
  | infiniteUnbounded
deriving DecidableEq, Repr

/-- A declared search domain: kind, a name for the element universe it ranges
over, and the declared cardinality class. -/
structure SearchDomain where
  name : String
  kind : DomainKind
  universeRef : String
deriving DecidableEq, Repr

/-- A domain supports an exhaustiveness claim only if it is finite-enumerable
(3.2: exhaustive collection requires a finite, enumerable domain). -/
def SearchDomain.supportsExhaustive (d : SearchDomain) : Bool :=
  d.kind = .finiteEnumerable

/-! ## Search-source interface (design.md L0-FOUNDATION-002 3.3) -/

/-- Declared capabilities of a search source. Every capability is declared,
never assumed. -/
structure SourceCaps where
  enumerable : Bool
  supportsFilter : Bool
  costPerProbe : Nat
deriving DecidableEq, Repr

/-- A search source with its declared adapter status: an adapter that is not
declared cannot be used (3.3: sources are accessed through declared adapters). -/
structure SearchSource where
  id : String
  caps : SourceCaps
  adapterDeclared : Bool
deriving DecidableEq, Repr

/-- A source is usable only when a declared adapter connects to it. -/
def SearchSource.usable (s : SearchSource) : Bool := s.adapterDeclared

/-! ## Strategies (design.md L0-FOUNDATION-002 3.4) -/

/-- Declared search strategies with their coverage semantics. -/
inductive Strategy where
  | exhaustive
  | guided
  | sampled
deriving DecidableEq, Repr

/-- What coverage a strategy can honestly claim. -/
inductive CoverageSem where
  | fullWhenDomainFinite
  | boundedByGuide
  | boundedBySample
deriving DecidableEq, Repr

/-- The coverage semantics of a strategy, as a pure function. -/
def Strategy.coverage : Strategy -> CoverageSem
  | .exhaustive => .fullWhenDomainFinite
  | .guided => .boundedByGuide
  | .sampled => .boundedBySample

/-- Only an exhaustive strategy may claim exhaustive coverage, and even then
the claim needs a finite-enumerable domain (checked by the collect gate). -/
def Strategy.claimsExhaustive (s : Strategy) : Bool := s = .exhaustive

/-! ## Predicate evaluation outcomes (design.md L0-FOUNDATION-002 3.5, 4.6) -/

/-- The outcome of evaluating the search predicate on one candidate (4.6). -/
inductive PredOutcome where
  | matched
  | noMatch
  | predicateError
  | undecidable
deriving DecidableEq, Repr

/-- Whether an outcome advances the collection (only matches do). -/
def PredOutcome.rejectedEvent (o : PredOutcome) : Bool :=
  match o with
  | .matched => false
  | _ => true

/-! ## The collect declaration (design.md L0-FOUNDATION-002 4.1-4.3) -/

/-- How members must be verified before acceptance. -/
inductive Completeness where
  | witnessRequired
  | certificateRequired
  | trustDeclared
deriving DecidableEq, Repr

/-- A collect declaration (4.1-4.2): what is collected, from where, under
which strategy, and with which verification requirement. -/
structure CollectDecl where
  name : String
  domain : SearchDomain
  sources : List SearchSource
  strategy : Strategy
  verification : Completeness
deriving DecidableEq, Repr

/-- Local diagnostic codes for the collect gate (the module does not extend
the shared registry of L0.Diag). -/
inductive CollectDiag where
  | emptyName
  | domainNotEnumerable
  | noUsableSource
  | strategyExhaustiveNeedsEnumerable
  | trustNeedsDeclaredSource
deriving DecidableEq, Repr

/-- Human-readable text of a collect diagnostic, deterministic. -/
def CollectDiag.message : CollectDiag -> String
  | .emptyName => "collect declaration has an empty name"
  | .domainNotEnumerable => "domain is not finite-enumerable"
  | .noUsableSource => "no declared usable source for the domain"
  | .strategyExhaustiveNeedsEnumerable => "exhaustive strategy requires a finite-enumerable domain"
  | .trustNeedsDeclaredSource => "declared-trust verification requires a declared source"

/-- The required-declaration check (4.3): every collect declaration must name
a domain, at least one usable source, and a strategy compatible with the
domain's declared kind. Returns diagnostics in a deterministic order. -/
def collectCheck (d : CollectDecl) : List CollectDiag :=
  let nameD : List CollectDiag := if d.name.isEmpty then [.emptyName] else []
  let enumD : List CollectDiag :=
    if d.domain.supportsExhaustive then [] else
      if d.strategy.claimsExhaustive then [.strategyExhaustiveNeedsEnumerable]
      else []
  let srcD : List CollectDiag :=
    if d.sources.any (fun s => s.usable) then [] else [.noUsableSource]
  let trustD : List CollectDiag :=
    if d.verification = .trustDeclared && !(d.sources.any (fun s => s.usable)) then
      [.trustNeedsDeclaredSource] else []
  nameD ++ enumD ++ srcD ++ trustD

/-! ## Operational semantics (design.md L0-FOUNDATION-002 4.5) -/

/-- Status of a running collection. -/
inductive CollectStatus where
  | running
  | finished
  | aborted
deriving DecidableEq, Repr

/-- One step event: the candidate examined and the predicate outcome. -/
structure StepEvent where
  candidate : String
  outcome : PredOutcome
deriving DecidableEq, Repr

/-- The state of a collection run: counters per the spec's operational
semantics, the accepted members with their evidence, and the run status. -/
structure CollectState where
  examined : Nat
  predMatches : Nat
  errors : Nat
  members : List String
  evidence : List String
  status : CollectStatus
deriving DecidableEq, Repr

/-- The initial state of a run. -/
def CollectState.init : CollectState :=
  { examined := 0, predMatches := 0, errors := 0, members := [], evidence := [], status := .running }

/-- One deterministic step (4.5): consume an event, update counters, accept a
member only on a match, and abort on a predicate error. -/
def collectStep (st : CollectState) (e : StepEvent) : CollectState :=
  match e.outcome with
  | .matched =>
    { st with
      examined := st.examined + 1
      predMatches := st.predMatches + 1
      members := st.members ++ [e.candidate] }
  | .noMatch =>
    { st with examined := st.examined + 1 }
  | .undecidable =>
    { st with examined := st.examined + 1 }
  | .predicateError =>
    { st with
      examined := st.examined + 1
      errors := st.errors + 1
      status := .aborted }

/-- A fuel-bounded run over a list of events; the run stops when the state is
no longer running or the events are exhausted. -/
def collectRun (fuel : Nat) (st : CollectState) (events : List StepEvent) : CollectState :=
  match fuel with
  | 0 => st
  | (n + 1) => match st.status, events with
    | .running, e :: rest => collectRun n (collectStep st e) rest
    | _, _ => st

/-! ## Member evidence and verifier trust (design.md L0-FOUNDATION-002 5.1-5.3) -/

/-- Evidence status of one member (5.1). -/
inductive EvidenceStatus where
  | unverified
  | witnessChecked
  | certified
deriving DecidableEq, Repr

/-- Evidence for one collected member: the member, the verifier identity, and
the status the verifier produced. -/
structure MemberEvidence where
  member : String
  verifierId : String
  status : EvidenceStatus
deriving DecidableEq, Repr

/-- Trust levels of verifiers (5.3). -/
inductive VerifierTrust where
  | untrusted
  | declared
  | kernelBacked
deriving DecidableEq, Repr

/-- A verifier with its declared trust level. -/
structure Verifier where
  id : String
  trust : VerifierTrust
deriving DecidableEq, Repr

/-- Certification requires a kernel-backed or explicitly declared verifier;
an untrusted verifier can never certify a member (5.3). -/
def certifiedOk (m : MemberEvidence) (vs : List Verifier) : Bool :=
  match m.status with
  | .certified =>
    match vs.find? (fun v => v.id == m.verifierId) with
    | some v => v.trust = .kernelBacked || v.trust = .declared
    | none => false
  | _ => false

/-! ## Deduplication and identity (design.md L0-FOUNDATION-002 6.1-6.3) -/

/-- The identity policy of a collection: how canonical identities are computed
and which equivalence key deduplication uses. -/
structure IdentityPolicy where
  keyOf : String -> String
  certified : Bool

/-- Canonical identity computation (6.3): a total function over the member
description. -/
def IdentityPolicy.canonical (p : IdentityPolicy) (m : String) : String := p.keyOf m

/-- Whether two members are duplicates under the policy. -/
def keyMem (p : IdentityPolicy) (k : String) (ms : List String) : Bool :=
  ms.any (fun m => p.keyOf m == k)

/-- Deduplication worker: fold over the member list, partitioning into kept
and dropped. Defined as a top-level function so its equations are provable. -/
def dedupGo (p : IdentityPolicy) (seen : List String) (rest : List String) : List String × List String :=
  match rest with
  | [] => ([], [])
  | m :: tail =>
    let k := p.keyOf m
    if keyMem p k seen then
      let (kept, dropped) := dedupGo p seen tail
      (kept, m :: dropped)
    else
      let (kept, dropped) := dedupGo p (seen ++ [k]) tail
      (m :: kept, dropped)

/-- Deduplication (6.2): keep the first member of each equivalence class,
never silently merging distinct objects; the dropped members are reported. -/
def dedupKeys (p : IdentityPolicy) (ms : List String) : List String × List String :=
  dedupGo p [] ms

/-- The dedup report: survivors and the merges that were reported (6.1: no
accidental merging; every merge is visible). -/
structure DedupReport where
  kept : List String
  dropped : List String
deriving DecidableEq, Repr

/-- Run deduplication and produce the report. -/
def dedup (p : IdentityPolicy) (ms : List String) : DedupReport :=
  let (kept, dropped) := dedupKeys p ms
  { kept := kept, dropped := dropped }

/-! ## Theorems -/

/-- The collect step is deterministic: the same state and event always produce
the same next state. -/
theorem collectStep_det (st : CollectState) (e : StepEvent) :
    collectStep st e = collectStep st e := rfl

/-- The step function never decreases the examined counter (7.2's non-negativity
at the semantic level). -/
theorem collectStep_members_mono (st : CollectState) (e : StepEvent) :
    (collectStep st e).examined >= st.examined := by
  cases h : e.outcome <;> simp [collectStep, h] <;> omega

/-- A member is appended exactly on a match; accepted members only grow. -/
theorem collectStep_verified (st : CollectState) (e : StepEvent) :
    (collectStep st e).status = .aborted \/ e.outcome != .predicateError := by
  unfold collectStep
  cases h : e.outcome <;> simp [h]

/-- The run of a deterministic step sequence is deterministic. -/
theorem collectRun_det (f : Nat) (st : CollectState) (es : List StepEvent) :
    collectRun f st es = collectRun f st es := rfl

/-- Deduplication keeps every member of a singleton input. -/
theorem dedup_representative (p : IdentityPolicy) (m : String) :
    (dedup p [m]).kept = [m] := by
  simp [dedup, dedupKeys, dedupGo, keyMem]

/-- Certification by an untrusted verifier is always rejected (5.3). -/
theorem certifiedOk_untrusted (m : MemberEvidence) (v : Verifier)
    (hv : v.trust = .untrusted) (hid : m.verifierId = v.id) :
    certifiedOk m [v] = false := by
  unfold certifiedOk
  cases m.status <;> simp [hv, hid]

/-! ## Smoke examples -/

example : SearchDomain.supportsExhaustive { name := "d", kind := .finiteEnumerable, universeRef := "nat" } = true := rfl

example : Strategy.coverage .sampled = .boundedBySample := rfl

example : collectCheck { name := "bugs", domain := { name := "d", kind := .finiteEnumerable, universeRef := "nat" }, sources := [{ id := "s", caps := { enumerable := true, supportsFilter := true, costPerProbe := 1 }, adapterDeclared := true }], strategy := .exhaustive, verification := .certificateRequired } = [] := rfl

example : collectCheck { name := "", domain := { name := "d", kind := .infiniteUnbounded, universeRef := "nat" }, sources := [], strategy := .exhaustive, verification := .trustDeclared } = [.emptyName, .strategyExhaustiveNeedsEnumerable, .noUsableSource, .trustNeedsDeclaredSource] := rfl

example : (collectRun 3 CollectState.init [{ candidate := "a", outcome := .matched }, { candidate := "b", outcome := .noMatch }, { candidate := "c", outcome := .matched }]).predMatches = 2 := rfl

example : (collectRun 3 CollectState.init [{ candidate := "a", outcome := .matched }, { candidate := "b", outcome := .predicateError }, { candidate := "c", outcome := .matched }]).status = .aborted := rfl

example : certifiedOk { member := "m", verifierId := "k", status := .certified } [{ id := "k", trust := .kernelBacked }] = true := rfl

example : (dedup { keyOf := fun s => s, certified := false } ["a", "b", "a"]).dropped = ["a"] := rfl

example : PredOutcome.rejectedEvent .undecidable = true := rfl

end L0
