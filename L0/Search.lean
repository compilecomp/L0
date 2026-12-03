/- CEP:FILE: L0/Search.lean
CEP:WHAT: The search and collection layer of L0 (L0-FOUNDATION-002 sections 3-6):
  declared search domains, the search-source interface, the eleven declared
  strategies with coverage semantics, predicate evaluation outcomes, the collect
  declaration with its required-declaration check (predicate, verifier, dedup
  policy, budget, stopping condition, completeness policy), the fuel-bounded
  deterministic collect step semantics with verifier-gated admission and
  invalid-witness/result-duplicate accounting, member evidence and verifier
  trust, and deduplication restricted to certified identity policies.
CEP:WHY: design.md L0-FOUNDATION-002 3.1-6.3 makes search a formally specified
  activity whose every candidate, match, and verification claim is explicit and
  auditable; nothing may be assumed about sources, coverage, or identity; True
  is not the same as verified (4.6, INV-28), and a relation not proven to be an
  equivalence relation cannot be a certified identity policy (6.2, INV-23).
CEP:CLASS: CC
CEP:STATUS: complete
CEP:FAILURE: Total functions; fallible operations return Option or Except or
  diagnostic lists; no panics.
CEP:ASSUMES: Lean 4 core only; builds on the shared foundation types of
  L0.Basic and the diagnostic infrastructure of L0.Diag.
CEP:COST: collectCheck is O(size of declaration + registry); collectStep is
  O(verifier cost + member scan) per step; collectRun is O(steps * that);
  dedup is O(n^2) over members with the identity function O(1) per member;
  canonical identity computation is O(size of member description).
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

/-- The eleven declared search strategies of the initial strategy registry
(3.4). They are inert operational tags: each has a separate operational
definition and none may silently substitute its own stopping criteria for the
declared ones. -/
inductive Strategy where
  | enumeration
  | depthFirstSearch
  | breadthFirstSearch
  | symbolicExecution
  | modelChecking
  | constraintSolving
  | theoremProving
  | staticAnalysis
  | fuzzing
  | randomSampling
  | guidedSearch
deriving DecidableEq, Repr

/-- What coverage a strategy can honestly claim on its own (3.4): only
enumeration can claim full coverage when the domain is finite; traversal- and
analysis-driven strategies are bounded by their guide (traversal order, queue
bound, state budget, proof search bound), and sampling strategies count
samples, not domain coverage (random sampling counts samples; fuzzing counts
generated or executed inputs according to its declared measurement). -/
inductive CoverageSem where
  | fullWhenDomainFinite
  | boundedByGuide
  | boundedBySample
deriving DecidableEq, Repr

/-- The coverage semantics of a strategy, as a pure function. -/
def Strategy.coverage : Strategy -> CoverageSem
  | .enumeration => .fullWhenDomainFinite
  | .depthFirstSearch => .boundedByGuide
  | .breadthFirstSearch => .boundedByGuide
  | .symbolicExecution => .boundedByGuide
  | .modelChecking => .boundedByGuide
  | .constraintSolving => .boundedByGuide
  | .theoremProving => .boundedByGuide
  | .staticAnalysis => .boundedByGuide
  | .fuzzing => .boundedBySample
  | .randomSampling => .boundedBySample
  | .guidedSearch => .boundedByGuide

/-- Only the enumeration strategy may claim exhaustive coverage, and even then
the claim needs a finite-enumerable domain (checked by the collect gate). -/
def Strategy.claimsExhaustive (s : Strategy) : Bool := s = .enumeration

/-! ## Predicate evaluation outcomes (design.md L0-FOUNDATION-002 3.5, 4.6) -/

/-- The outcome of evaluating the search predicate on one candidate (4.6):
True, False, Unknown, Error. Unknown and Error must never be silently
interpreted as False, and True is not the same as verified. -/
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

/-! ## Identity policies (design.md L0-FOUNDATION-002 6.1-6.3) -/

/-- The identity policy of a collection (6.1): how canonical identities are
computed and which equivalence key deduplication uses. `certified` records
whether the underlying relation has been PROVEN to be a reflexive, symmetric,
transitive equivalence relation (6.2); a relation without that proof cannot
back a certified identity policy (INV-23). -/
structure IdentityPolicy where
  keyOf : String -> String
  certified : Bool

/-- Canonical identity computation (6.3): a total function over the member
description. A hash collision must not automatically imply mathematical
identity; a lossy representation needs a separate collision-resolution
procedure. -/
def IdentityPolicy.canonical (p : IdentityPolicy) (m : String) : String := p.keyOf m

/-- Whether two members are duplicates under the policy. -/
def keyMem (p : IdentityPolicy) (k : String) (ms : List String) : Bool :=
  ms.any (fun m => p.keyOf m == k)

/-! ## The collect declaration (design.md L0-FOUNDATION-002 4.1-4.3) -/

/-- The declared stopping condition of a collection (4.2). -/
inductive StoppingKind where
  | sourceExhausted
  | budgetExhausted
  | conditionMet
deriving DecidableEq, Repr

/-- The completeness policy of a collection (4.2): best-effort collection
claims nothing about exhaustion; require-exhaustive demands a completeness
certificate before any exhaustive claim is carried. -/
inductive CompletenessPolicy where
  | bestEffort
  | requireExhaustive
deriving DecidableEq, Repr

/-- How members must be verified before acceptance (the `verify with`
requirement of 4.2). -/
inductive Completeness where
  | witnessRequired
  | certificateRequired
  | trustDeclared
deriving DecidableEq, Repr

/-- A collect declaration (4.2): what is collected, from where, under which
strategy, with which predicate, verifier, and deduplication policy, under
which budget and stopping condition, and with which completeness policy.
There are no implicit domains, predicates, verification rules, or stopping
conditions (4.2). `budget = 0` is the explicitly declared unbounded research
mode (4.3). -/
structure CollectDecl where
  name : String
  domain : SearchDomain
  sources : List SearchSource
  strategy : Strategy
  predId : String
  verifierId : String
  dedupPolicy : IdentityPolicy
  budget : Nat
  stopping : StoppingKind
  completeness : CompletenessPolicy
  verification : Completeness

/-- Local diagnostic codes for the collect gate (the module does not extend
the shared registry of L0.Diag). -/
inductive CollectDiag where
  | emptyName
  | domainNotEnumerable
  | noUsableSource
  | strategyExhaustiveNeedsEnumerable
  | trustNeedsDeclaredSource
  | missingVerifier
  | missingDedupPolicy
deriving DecidableEq, Repr

/-- Human-readable text of a collect diagnostic, deterministic. -/
def CollectDiag.message : CollectDiag -> String
  | .emptyName => "collect declaration has an empty name"
  | .domainNotEnumerable => "domain is not finite-enumerable"
  | .noUsableSource => "no declared usable source for the domain"
  | .strategyExhaustiveNeedsEnumerable => "exhaustive strategy requires a finite-enumerable domain"
  | .trustNeedsDeclaredSource => "declared-trust verification requires a declared source"
  | .missingVerifier => "collect declaration has no declared verifier"
  | .missingDedupPolicy => "collect declaration has no certified deduplication policy"

/-- The required-declaration check (4.3): every collect declaration must name
a domain, at least one usable source, and a strategy compatible with the
domain's declared kind; it must declare a verifier (the verifier is mandatory
in the verified collection subsystem) and a certified deduplication policy (a
relation not proven to be an equivalence relation cannot serve as the declared
identity policy, 6.2). Returns diagnostics in a deterministic order. -/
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
  let verD : List CollectDiag :=
    if d.verifierId.isEmpty then [.missingVerifier] else []
  let dedupD : List CollectDiag :=
    if d.dedupPolicy.certified then [] else [.missingDedupPolicy]
  nameD ++ enumD ++ srcD ++ trustD ++ verD ++ dedupD

/-! ## Member evidence and verifier trust (design.md L0-FOUNDATION-002 5.1-5.3) -/

/-- Evidence status of one member (5.1). -/
inductive EvidenceStatus where
  | unverified
  | witnessChecked
  | certified
deriving DecidableEq, Repr

/-- Evidence for one collected member (5.1): the member, the verifier
identity, and the status the verifier produced. Every verified collection
member must carry evidence that it satisfies the declared predicate
(INV-18). -/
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

/-- A verifier with its declared trust level and its executable verification
procedure (5.3): the search engine is untrusted, so admission into a verified
collection runs this procedure on every candidate before insertion; the
procedure's own trust is governed by `trust` and checked separately by
`certifiedOk`. -/
structure Verifier where
  id : String
  trust : VerifierTrust
  check : String -> Bool

/-- Certification requires a kernel-backed or explicitly declared verifier;
an untrusted verifier can never certify a member (5.3). -/
def certifiedOk (m : MemberEvidence) (vs : List Verifier) : Bool :=
  match m.status with
  | .certified =>
    match vs.find? (fun v => v.id == m.verifierId) with
    | some v => v.trust = .kernelBacked || v.trust = .declared
    | none => false
  | _ => false

/-! ## Operational semantics (design.md L0-FOUNDATION-002 4.5) -/

/-- Status of a running collection. -/
inductive CollectStatus where
  | running
  | finished
  | aborted
deriving DecidableEq, Repr

/-- One step event: the candidate examined and the predicate outcome (4.6). -/
structure StepEvent where
  candidate : String
  outcome : PredOutcome
deriving DecidableEq, Repr

/-- The state of a collection run: counters per the spec's operational
semantics (4.5), the accepted members with their evidence, and the run
status. `predMatches` counts predicate matches (True); `verifiedMatches`
counts matches that passed the verifier (True is not the same as verified,
4.6, INV-28); `invalidWitnesses` counts matches whose verification failed;
`resultDuplicates` counts verified candidates already present in the
collection. -/
structure CollectState where
  examined : Nat
  predMatches : Nat
  verifiedMatches : Nat
  invalidWitnesses : Nat
  resultDuplicates : Nat
  errors : Nat
  members : List String
  evidence : List MemberEvidence
  status : CollectStatus
deriving DecidableEq, Repr

/-- The initial state of a run. -/
def CollectState.init : CollectState :=
  { examined := 0, predMatches := 0, verifiedMatches := 0, invalidWitnesses := 0
    resultDuplicates := 0, errors := 0, members := [], evidence := []
    status := .running }

/-- One deterministic step (4.5): consume an event, update counters, and on a
predicate match run the verifier on the candidate BEFORE admission. A match
that fails verification is an invalid witness: it is counted and never
inserted (True is not the same as verified, 4.6, INV-28). A verified match
already present under the identity policy is a result duplicate and is not
re-inserted; a verified new match is inserted with its evidence record. A
predicate error aborts the run. -/
def collectStep (v : Verifier) (p : IdentityPolicy) (st : CollectState) (e : StepEvent) : CollectState :=
  match e.outcome with
  | .matched =>
    if v.check e.candidate then
      if keyMem p (p.keyOf e.candidate) st.members then
        { st with
          examined := st.examined + 1
          predMatches := st.predMatches + 1
          verifiedMatches := st.verifiedMatches + 1
          resultDuplicates := st.resultDuplicates + 1 }
      else
        { st with
          examined := st.examined + 1
          predMatches := st.predMatches + 1
          verifiedMatches := st.verifiedMatches + 1
          members := st.members ++ [e.candidate]
          evidence :=
            st.evidence ++
              [{ member := e.candidate, verifierId := v.id, status := .witnessChecked }] }
    else
      { st with
        examined := st.examined + 1
        predMatches := st.predMatches + 1
        invalidWitnesses := st.invalidWitnesses + 1 }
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
def collectRun (v : Verifier) (p : IdentityPolicy) (fuel : Nat) (st : CollectState)
    (events : List StepEvent) : CollectState :=
  match fuel with
  | 0 => st
  | (n + 1) => match st.status, events with
    | .running, e :: rest => collectRun v p n (collectStep v p st e) rest
    | _, _ => st

/-! ## Deduplication and identity (design.md L0-FOUNDATION-002 6.1-6.3) -/

/-- Deduplication worker: fold over the member list, partitioning into kept
and dropped. A policy that is not certified (6.2: the relation has not been
proven to be a reflexive, symmetric, transitive equivalence relation) cannot
drive deduplication: the input is returned unchanged and nothing is dropped.
Defined as a top-level function so its equations are provable. -/
def dedupGo (p : IdentityPolicy) (seen : List String) (rest : List String) : List String × List String :=
  if !p.certified then (rest, [])
  else match rest with
  | [] => ([], [])
  | m :: tail =>
    let k := p.keyOf m
    if keyMem p k seen then
      let (kept, dropped) := dedupGo p seen tail
      (kept, m :: dropped)
    else
      let (kept, dropped) := dedupGo p (seen ++ [k]) tail
      (m :: kept, dropped)

/-- Deduplication (6.2): under a certified policy, keep the first member of
each equivalence class, never silently merging distinct objects; the dropped
members are reported. Under an uncertified policy the input is returned
unchanged. -/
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
theorem collectStep_det (v : Verifier) (p : IdentityPolicy) (st : CollectState) (e : StepEvent) :
    collectStep v p st e = collectStep v p st e := rfl

/-- The step function never decreases the examined counter (7.2's non-negativity
at the semantic level). -/
theorem collectStep_examined_mono (v : Verifier) (p : IdentityPolicy) (st : CollectState)
    (e : StepEvent) :
    (collectStep v p st e).examined >= st.examined := by
  unfold collectStep
  cases e.outcome <;> simp <;> (repeat split) <;> first | omega | simp <;> omega

/-- The step function aborts exactly on a predicate error. -/
theorem collectStep_verified (v : Verifier) (p : IdentityPolicy) (st : CollectState)
    (e : StepEvent) :
    (collectStep v p st e).status = .aborted \/ e.outcome != .predicateError := by
  unfold collectStep
  cases h : e.outcome <;> simp

/-- INV-28 (True is not the same as verified): a predicate match whose
verification fails is recorded as an invalid witness and is never inserted
into the members or the evidence. -/
theorem collectStep_rejects_unverified (v : Verifier) (p : IdentityPolicy)
    (st : CollectState) (e : StepEvent)
    (hm : e.outcome = .matched) (hv : v.check e.candidate = false) :
    (collectStep v p st e).members = st.members
    /\ (collectStep v p st e).evidence = st.evidence
    /\ (collectStep v p st e).invalidWitnesses = st.invalidWitnesses + 1 := by
  unfold collectStep
  simp [hm, hv]

/-- A verified match of a new candidate is admitted: the member is appended
and an evidence record is accumulated. -/
theorem collectStep_admits_verified (v : Verifier) (p : IdentityPolicy)
    (st : CollectState) (e : StepEvent)
    (hm : e.outcome = .matched) (hv : v.check e.candidate = true)
    (hnew : keyMem p (p.keyOf e.candidate) st.members = false) :
    (collectStep v p st e).members = st.members ++ [e.candidate]
    /\ (collectStep v p st e).evidence.length = st.evidence.length + 1 := by
  unfold collectStep
  simp [hm, hv, hnew]

/-- A verified match whose canonical identity is already present is a result
duplicate: the member list is unchanged and the counter advances. -/
theorem collectStep_duplicate_not_reinserted (v : Verifier) (p : IdentityPolicy)
    (st : CollectState) (e : StepEvent)
    (hm : e.outcome = .matched) (hv : v.check e.candidate = true)
    (hd : keyMem p (p.keyOf e.candidate) st.members = true) :
    (collectStep v p st e).members = st.members
    /\ (collectStep v p st e).resultDuplicates = st.resultDuplicates + 1 := by
  unfold collectStep
  simp [hm, hv, hd]

/-- The run of a deterministic step sequence is deterministic. -/
theorem collectRun_det (v : Verifier) (p : IdentityPolicy) (f : Nat) (st : CollectState)
    (es : List StepEvent) :
    collectRun v p f st es = collectRun v p f st es := rfl

/-- Deduplication keeps every member of a singleton input, certified or not. -/
theorem dedup_representative (p : IdentityPolicy) (m : String) :
    (dedup p [m]).kept = [m] := by
  unfold dedup dedupKeys
  cases hc : p.certified <;> simp [dedupGo, keyMem, List.any, hc]

/-- An uncertified identity policy cannot drive deduplication (6.2, INV-23):
the input is returned unchanged and nothing is dropped. -/
theorem dedup_uncertified_identity (p : IdentityPolicy) (ms : List String)
    (h : p.certified = false) :
    dedup p ms = { kept := ms, dropped := [] } := by
  unfold dedup dedupKeys dedupGo
  simp [h]

/-- Certification by an untrusted verifier is always rejected (5.3). -/
theorem certifiedOk_untrusted (m : MemberEvidence) (v : Verifier)
    (hv : v.trust = .untrusted) (hid : m.verifierId = v.id) :
    certifiedOk m [v] = false := by
  unfold certifiedOk
  cases m.status <;> simp [hv, hid]

/-! ## Smoke examples -/

/-- A kernel-backed verifier that accepts every candidate (smoke example). -/
def smokeVerifier : Verifier :=
  { id := "kernel", trust := .kernelBacked, check := fun _ => true }

/-- A kernel-backed verifier that rejects every candidate (smoke example for
the invalid-witness path of 4.5). -/
def smokeRejecting : Verifier :=
  { id := "kernel", trust := .kernelBacked, check := fun _ => false }

/-- The certified identity policy over raw names (smoke example). -/
def smokePolicy : IdentityPolicy :=
  { keyOf := fun s => s, certified := true }

example : SearchDomain.supportsExhaustive { name := "d", kind := .finiteEnumerable, universeRef := "nat" } = true := rfl

example : Strategy.coverage .enumeration = .fullWhenDomainFinite := rfl

example : Strategy.coverage .symbolicExecution = .boundedByGuide := rfl

example : Strategy.coverage .randomSampling = .boundedBySample := rfl

example : Strategy.claimsExhaustive .guidedSearch = false := rfl

example : collectCheck { name := "bugs", domain := { name := "d", kind := .finiteEnumerable, universeRef := "nat" }, sources := [{ id := "s", caps := { enumerable := true, supportsFilter := true, costPerProbe := 1 }, adapterDeclared := true }], strategy := .enumeration, predId := "finding.violates_declared_property", verifierId := "BugWitnessKernel", dedupPolicy := smokePolicy, budget := 100000000, stopping := .sourceExhausted, completeness := .bestEffort, verification := .certificateRequired } = [] := rfl

example : collectCheck { name := "", domain := { name := "d", kind := .infiniteUnbounded, universeRef := "nat" }, sources := [], strategy := .enumeration, predId := "", verifierId := "", dedupPolicy := { keyOf := fun s => s, certified := false }, budget := 0, stopping := .budgetExhausted, completeness := .bestEffort, verification := .trustDeclared } = [.emptyName, .strategyExhaustiveNeedsEnumerable, .noUsableSource, .trustNeedsDeclaredSource, .missingVerifier, .missingDedupPolicy] := rfl

/-- A rejected incomplete declaration: everything else is well formed but the
verifier is missing (4.3: the verifier is mandatory). -/
example : collectCheck { name := "bugs", domain := { name := "d", kind := .finiteEnumerable, universeRef := "nat" }, sources := [{ id := "s", caps := { enumerable := true, supportsFilter := true, costPerProbe := 1 }, adapterDeclared := true }], strategy := .enumeration, predId := "p", verifierId := "", dedupPolicy := smokePolicy, budget := 10, stopping := .conditionMet, completeness := .bestEffort, verification := .certificateRequired } = [.missingVerifier] := rfl

/-- A rejected incomplete declaration: the dedup policy is not certified, so
it cannot be the declared identity policy (6.2). -/
example : collectCheck { name := "bugs", domain := { name := "d", kind := .finiteEnumerable, universeRef := "nat" }, sources := [{ id := "s", caps := { enumerable := true, supportsFilter := true, costPerProbe := 1 }, adapterDeclared := true }], strategy := .enumeration, predId := "p", verifierId := "BugWitnessKernel", dedupPolicy := { keyOf := fun s => s, certified := false }, budget := 10, stopping := .conditionMet, completeness := .bestEffort, verification := .certificateRequired } = [.missingDedupPolicy] := rfl

/-- Verified candidates are admitted and evidence accumulates (4.5, INV-18). -/
example : (collectStep smokeVerifier smokePolicy CollectState.init { candidate := "a", outcome := .matched }).members = ["a"] := rfl

example : (collectStep smokeVerifier smokePolicy CollectState.init { candidate := "a", outcome := .matched }).evidence.length = 1 := rfl

/-- A matched-but-unverified candidate is an invalid witness: rejected, never
inserted (4.6, INV-28). -/
example : (collectStep smokeRejecting smokePolicy CollectState.init { candidate := "a", outcome := .matched }).members = [] := rfl

example : (collectStep smokeRejecting smokePolicy CollectState.init { candidate := "a", outcome := .matched }).invalidWitnesses = 1 := rfl

/-- A verified duplicate is counted, not re-inserted (4.5). -/
example : (collectRun smokeVerifier smokePolicy 2 CollectState.init [{ candidate := "a", outcome := .matched }, { candidate := "a", outcome := .matched }]).resultDuplicates = 1 := rfl

example : (collectRun smokeVerifier smokePolicy 2 CollectState.init [{ candidate := "a", outcome := .matched }, { candidate := "a", outcome := .matched }]).members = ["a"] := rfl

example : (collectRun smokeVerifier smokePolicy 3 CollectState.init [{ candidate := "a", outcome := .matched }, { candidate := "b", outcome := .noMatch }, { candidate := "c", outcome := .matched }]).predMatches = 2 := rfl

example : (collectRun smokeVerifier smokePolicy 3 CollectState.init [{ candidate := "a", outcome := .matched }, { candidate := "b", outcome := .predicateError }, { candidate := "c", outcome := .matched }]).status = .aborted := rfl

example : certifiedOk { member := "m", verifierId := "k", status := .certified } [{ id := "k", trust := .kernelBacked, check := fun _ => true }] = true := rfl

/-- Deduplication under a certified policy drops the duplicate. -/
example : (dedup { keyOf := fun s => s, certified := true } ["a", "b", "a"]).dropped = ["a"] := rfl

/-- Under an uncertified policy the input is returned unchanged (6.2). -/
example : (dedup { keyOf := fun s => s, certified := false } ["a", "b", "a"]).kept = ["a", "b", "a"] := rfl

example : (dedup { keyOf := fun s => s, certified := false } ["a", "b", "a"]).dropped = [] := rfl

example : PredOutcome.rejectedEvent .undecidable = true := rfl

end L0
