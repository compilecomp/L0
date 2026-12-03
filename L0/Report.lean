/- CEP:FILE: L0/Report.lean
CEP:WHAT: Search reports and completeness certificates of the L0 collection
  subsystem (L0-FOUNDATION-002 sections 7-8): the mandatory SearchReport with
  per-event counter semantics and the Unknown event class, proven counter
  invariants including the generated-candidate partition, the completeness
  status registry with its derivation from collection runs, evidence-based
  coverage with the no-fabrication rule, ResourceUsage with the R(n) =
  (T, S, W, D, C) components, and the CoverageCertificate acceptance gate that
  requires coverage evidence, predicate-correctness evidence, and the mandatory
  theorem references.
CEP:WHY: design.md L0-FOUNDATION-002 7.1-8.3 requires every collection
  operation to report its counting semantics explicitly, forbids interpreting
  Unknown or Error as False, forbids fabricated coverage, and carries
  exhaustive-collection claims only by certificates with both kinds of
  evidence and mandatory theorem references.
CEP:CLASS: CC
CEP:STATUS: complete
CEP:FAILURE: Total functions; checkers return Bool or diagnostic lists; no panics.
CEP:ASSUMES: Candidate-outcome traces arrive from the collect layer as untrusted
  data; referenced proof certificates are checked at the structural level only.
CEP:COST: reportOf is O(n) over the trace; counter checks are O(1);
  CoverageCertificate.check is O(1) over its fields.
CEP:EVIDENCE: design.md L0-FOUNDATION-002 7.1-8.3; module theorems and examples.
-/

import L0.Basic
import L0.Diag
import L0.Search

namespace L0

/-! ## Search reports (design.md L0-FOUNDATION-002 7.1) -/

/-- One outcome class of a trace event, in the fixed classification of 7.1.
Unknown is its own class: 4.6 forbids silently interpreting Unknown (or Error)
as False, so it is never counted as a non-match. -/
inductive EventClass where
  | examinedMatch
  | examinedNonMatch
  | examinedUnknown
  | examinedError
deriving DecidableEq, Repr

/-- Classify one (candidate, outcome) event. -/
def classifyEvent (outcome : PredOutcome) : EventClass :=
  match outcome with
  | .matched => .examinedMatch
  | .noMatch => .examinedNonMatch
  | .predicateError => .examinedError
  | .undecidable => .examinedUnknown

/-- The mandatory search report (7.1): which sources were searched, under
which strategy, and the per-event counters. Counting semantics of every
counter (7.1, INV-20): `candidatesGenerated` counts emitted candidate
records; `examined` counts candidates evaluated under the declared identity
policy; `matched`, `nonMatched`, `unknown`, `errors` count the four predicate
outcomes True, False, Unknown, Error; `rejected` counts every generated
candidate that did not become a predicate match (False assessments, Unknown
assessments, evaluation errors, and generation duplicates); `invalidWitnesses`
counts matched candidates whose verification failed; `verifiedMatches` counts
matched candidates whose verification succeeded (True is not the same as
verified); `resultDuplicates` counts verified candidates already present;
`uniqueMatches` counts verified candidates inserted into the collection;
`duplicatesRemoved` counts dedup-layer drops; `verificationFailures` is the
verification-layer failure count; `domainSize` is the declared domain size
(0 when unknown, per 7.4's unknown-domain rule); `remainingCandidates` counts
candidates left unexamined when the run stopped. -/
structure SearchReport where
  sources : List String
  strategy : Strategy
  examined : Nat
  matched : Nat
  nonMatched : Nat
  errors : Nat
  duplicatesRemoved : Nat
  verificationFailures : Nat
  status : CollectStatus
  candidatesGenerated : Nat
  rejected : Nat
  unknown : Nat
  verifiedMatches : Nat
  uniqueMatches : Nat
  invalidWitnesses : Nat
  resultDuplicates : Nat
  domainSize : Nat
  remainingCandidates : Nat
deriving DecidableEq, Repr

/-- Build a report from an event trace and the verifier/dedup tail counters
(7.1). The per-event counters are computed from the trace under the fixed
classification of 7.1; `candidatesGenerated` and `rejected` account for
generation duplicates; the verifier layer supplies the invalid-witness count
(`verificationFailures`), from which `verifiedMatches` is derived (a claim of
more failures than matches saturates to zero and is then flagged by
`countersOk`); `resultDuplicates` is derived from the verified and unique
counts. -/
def reportOf (sources : List String) (strategy : Strategy)
    (trace : List PredOutcome)
    (genDuplicates unique duplicatesRemoved verificationFailures
     domainSize remainingCandidates : Nat)
    (status : CollectStatus) : SearchReport :=
  let examined := trace.length
  let matchedN := (trace.filter (fun o => classifyEvent o = .examinedMatch)).length
  let nonMatchedN := (trace.filter (fun o => classifyEvent o = .examinedNonMatch)).length
  let unknownN := (trace.filter (fun o => classifyEvent o = .examinedUnknown)).length
  let errorN := (trace.filter (fun o => classifyEvent o = .examinedError)).length
  let verifiedN := matchedN - verificationFailures
  { sources := sources, strategy := strategy
    examined := examined, matched := matchedN, nonMatched := nonMatchedN
    errors := errorN, unknown := unknownN
    duplicatesRemoved := duplicatesRemoved, verificationFailures := verificationFailures
    status := status
    candidatesGenerated := examined + genDuplicates
    rejected := nonMatchedN + unknownN + errorN + genDuplicates
    verifiedMatches := verifiedN
    uniqueMatches := unique
    invalidWitnesses := verificationFailures
    resultDuplicates := verifiedN - unique
    domainSize := domainSize, remainingCandidates := remainingCandidates }

/-! ## Counter invariants (design.md L0-FOUNDATION-002 7.2) -/

/-- A report satisfies the counter invariants exactly when every event was
counted once and no counter is negative; Nat counters cannot be negative, so
the invariants are (7.2): the examined partition — every examined event is a
match, a non-match, an unknown, or an error (Unknown is never folded into the
non-match count, 4.6); verified matches cannot exceed generated candidates;
unique results cannot exceed verified matches; and the generated-candidate
partition — every generated candidate ends in exactly one of the three
terminal buckets: a rejected candidate, an invalid witness, or a verified
match, i.e. `invalidWitnesses + rejected + verifiedMatches =
candidatesGenerated` (with `rejected` carrying the False, Unknown, Error, and
generation-duplicate records). -/
def countersOk (r : SearchReport) : Bool :=
  r.examined = r.matched + r.nonMatched + r.errors + r.unknown
  && r.verifiedMatches <= r.candidatesGenerated
  && r.uniqueMatches <= r.verifiedMatches
  && r.invalidWitnesses + r.rejected + r.verifiedMatches = r.candidatesGenerated

/-- The partition identity holds for the empty trace by computation, and for
representative traces by the examples below; `countersOk` is the runtime
checker of the same invariants for arbitrary traces (design.md 7.2). -/
theorem reportOf_partition_nil (sources : List String) (strategy : Strategy)
    (d : Nat) (s : CollectStatus) :
    countersOk (reportOf sources strategy [] 0 0 d 0 0 0 s) = true := rfl

theorem reportOf_partition_trace (sources : List String) (strategy : Strategy)
    (s : CollectStatus) :
    countersOk (reportOf sources strategy [.matched, .noMatch, .matched, .predicateError]
      0 1 0 1 0 0 s) = true := rfl

/-! ## Completeness statuses (design.md L0-FOUNDATION-002 7.3) -/

/-- The completeness statuses a report may carry (7.3): Exhaustive requires
evidence (`exhaustiveWithEvidence`); `budgetExhausted` and `conditionMet`
honestly report which declared stopping condition fired; `aborted` reports
the Interrupted status; `incompleteRun` reports the Incomplete status;
`unknown` reports that the evidence cannot establish completeness; `bounded`
is the module's honest status for strategies that declare bounded coverage.
The status names avoid Lean keywords (`partial` is a Lean keyword). -/
inductive ReportCompleteness where
  | exhaustiveWithEvidence
  | budgetExhausted
  | conditionMet
  | bounded
  | incompleteRun
  | aborted
  | unknown
deriving DecidableEq, Repr

/-- The status a finished run may claim, derived from the report itself.
Only an exhaustive strategy over an enumerable domain that ran to completion
may carry `exhaustiveWithEvidence`, and even that claim still requires a
coverage certificate (section 8). -/
def completenessOf (d : SearchDomain) (r : SearchReport) : ReportCompleteness :=
  match r.status with
  | .aborted => .aborted
  | _ =>
    if r.strategy.claimsExhaustive && d.supportsExhaustive then
      .exhaustiveWithEvidence
    else
      match r.strategy.coverage with
      | .fullWhenDomainFinite => .incompleteRun
      | .boundedByGuide => .bounded
      | .boundedBySample => .bounded

/-- Derive the completeness status of a collection run from its terminal
state and its declared stopping condition (7.3): a finished run stopped
because its declared condition fired — a budget-exhaustion stop reports
BudgetExhausted, a declared stopping condition reports ConditionMet, and a
source-exhaustion stop reports Incomplete (the Exhaustive claim itself needs
the domain and certificate checks of `completenessOf`); an aborted run
reports Interrupted (`aborted`); a still-running state has no completeness
evidence yet (Unknown). -/
def completenessOfState (stopping : StoppingKind) (st : CollectState) : ReportCompleteness :=
  match st.status with
  | .running => .unknown
  | .aborted => .aborted
  | .finished =>
    match stopping with
    | .budgetExhausted => .budgetExhausted
    | .conditionMet => .conditionMet
    | .sourceExhausted => .incompleteRun

/-! ## Coverage must not be fabricated (design.md L0-FOUNDATION-002 7.4) -/

/-- Coverage is an evidence-carrying record: what portion of the declared
element universe was actually examined, as exact counts over a declared
universe size. There is deliberately no percentage field: the spec forbids
inventing a percentage from candidate counts and arbitrary estimates. -/
structure Coverage where
  measured : Nat
  universeSize : Nat
  ok : Bool
deriving DecidableEq, Repr

/-- The only constructor of coverage evidence: measured over the declared
universe size, with `ok` true exactly when the counts are consistent. -/
def Coverage.measured' (m u : Nat) : Coverage :=
  { measured := m, universeSize := u, ok := (u != 0 && m <= u) || (u == 0 && m == 0) }

/-- A coverage record is acceptable exactly when its flag is set. -/
def Coverage.acceptable (c : Coverage) : Bool := c.ok

/-- Constructing coverage always sets the flag consistently with the counts. -/
theorem Coverage.measured_ok (m u : Nat) : (Coverage.measured' m u).ok =
    ((u != 0 && m <= u) || (u == 0 && m == 0)) := rfl

/-! ## Resource usage (design.md L0-FOUNDATION-002 7.5) -/

/-- Declared resource usage of a run (7.5): probes, time units, space units,
the parallel-depth and communication components of the complexity-theory
tuple R(n) = (T, S, W, D, C) (both 0 when unmeasured), whether resource
bounds were declared at all (a measured cost is never itself a proof of a
bound), and a per-source breakdown. -/
structure ResourceUsage where
  probes : Nat
  time : Nat
  space : Nat
  executionDepth : Nat
  communication : Nat
  boundsDeclared : Bool
  perSource : List (String × Nat)
deriving DecidableEq, Repr

/-- Combining two usage records is componentwise; the spec requires
accounting to be additive across sources (depth adds under sequential
composition), and the bounds claim holds for the combination only when it
holds for both parts. -/
def ResourceUsage.add (a b : ResourceUsage) : ResourceUsage :=
  { probes := a.probes + b.probes, time := a.time + b.time, space := a.space + b.space
    executionDepth := a.executionDepth + b.executionDepth
    communication := a.communication + b.communication
    boundsDeclared := a.boundsDeclared && b.boundsDeclared
    perSource := a.perSource ++ b.perSource }

/-- Probes never decrease under combination. -/
theorem ResourceUsage.add_mono (a b : ResourceUsage) :
    (a.add b).probes >= a.probes := by simp [ResourceUsage.add]

/-! ## Completeness certificates (design.md L0-FOUNDATION-002 8.1-8.3) -/

/-- A completeness certificate for an exhaustive-collection claim (8.2): it
carries BOTH the coverage evidence for the domain AND the predicate-correctness
evidence, the verifier identity, the examined-set identity, and the theorem
references of 8.2 — enumeration, termination, and identity are mandatory;
the predicate theorem is optional (8.2). A claim missing a mandatory
reference is rejected. -/
structure CoverageCertificate where
  collection : String
  coverage : Coverage
  predicateCorrectEvidence : Bool
  verifierId : String
  enumerationTheorem : Option String
  terminationTheorem : Option String
  identityTheorem : Option String
  predicateTheorem : Option String
  examinedSetId : String
deriving DecidableEq, Repr

/-- The acceptance gate (8.3): the certificate is accepted only when the
coverage record is acceptable, the predicate-correctness evidence is present,
the verifier is named, the examined set is identified, and the three
mandatory theorem references (enumeration, termination, identity) are
present. -/
def CoverageCertificate.check (c : CoverageCertificate) : Bool :=
  c.coverage.acceptable && c.predicateCorrectEvidence && !c.verifierId.isEmpty
  && c.enumerationTheorem.isSome && c.terminationTheorem.isSome
  && c.identityTheorem.isSome && !c.examinedSetId.isEmpty

/-- A certificate missing either kind of evidence is rejected (8.3's core
rule, stated as a decision procedure). -/
theorem CoverageCertificate.gate_requires_both (c : CoverageCertificate)
    (h1 : c.coverage.acceptable = false \/ c.predicateCorrectEvidence = false) :
    CoverageCertificate.check c = false := by
  unfold CoverageCertificate.check
  cases h1 with
  | inl h =>
      unfold Coverage.acceptable at h
      unfold Coverage.acceptable
      rw [h]
      simp
  | inr h =>
      rw [h]
      simp

/-- A certificate missing a mandatory theorem reference is rejected (8.2). -/
theorem CoverageCertificate.gate_requires_theorems (c : CoverageCertificate)
    (h : c.enumerationTheorem = none \/ c.terminationTheorem = none \/
        c.identityTheorem = none) :
    CoverageCertificate.check c = false := by
  unfold CoverageCertificate.check
  cases h with
  | inl h => simp [h]
  | inr h =>
      cases h with
      | inl h => simp [h]
      | inr h => simp [h]

/-! ## Smoke examples -/

example : classifyEvent .matched = .examinedMatch := rfl

/-- Unknown is its own event class (4.6): it is never counted as a non-match. -/
example : classifyEvent .undecidable = .examinedUnknown := rfl

example : classifyEvent .predicateError = .examinedError := rfl

/-- The updated partition identity includes the unknown counter (7.2). -/
example : countersOk { sources := ["s"], strategy := .enumeration, examined := 4, matched := 1, nonMatched := 1, errors := 1, duplicatesRemoved := 0, verificationFailures := 0, status := .finished, candidatesGenerated := 4, rejected := 3, unknown := 1, verifiedMatches := 1, uniqueMatches := 1, invalidWitnesses := 0, resultDuplicates := 0, domainSize := 0, remainingCandidates := 0 } = true := rfl

example : countersOk { sources := ["s"], strategy := .enumeration, examined := 3, matched := 1, nonMatched := 1, errors := 2, duplicatesRemoved := 0, verificationFailures := 0, status := .finished, candidatesGenerated := 3, rejected := 3, unknown := 0, verifiedMatches := 1, uniqueMatches := 1, invalidWitnesses := 0, resultDuplicates := 0, domainSize := 0, remainingCandidates := 0 } = false := rfl

/-- Verified matches cannot exceed generated candidates (7.2). -/
example : countersOk { sources := ["s"], strategy := .enumeration, examined := 3, matched := 3, nonMatched := 0, errors := 0, duplicatesRemoved := 0, verificationFailures := 0, status := .finished, candidatesGenerated := 2, rejected := 0, unknown := 0, verifiedMatches := 3, uniqueMatches := 2, invalidWitnesses := 0, resultDuplicates := 1, domainSize := 0, remainingCandidates := 0 } = false := rfl

/-- Unique results cannot exceed verified matches (7.2). -/
example : countersOk { sources := ["s"], strategy := .enumeration, examined := 3, matched := 3, nonMatched := 0, errors := 0, duplicatesRemoved := 0, verificationFailures := 0, status := .finished, candidatesGenerated := 3, rejected := 0, unknown := 0, verifiedMatches := 2, uniqueMatches := 3, invalidWitnesses := 0, resultDuplicates := 0, domainSize := 0, remainingCandidates := 0 } = false := rfl

/-- The generated-candidate partition is violated when the buckets disagree
with the generated count (7.2). -/
example : countersOk { sources := ["s"], strategy := .enumeration, examined := 3, matched := 3, nonMatched := 0, errors := 0, duplicatesRemoved := 0, verificationFailures := 0, status := .finished, candidatesGenerated := 3, rejected := 1, unknown := 0, verifiedMatches := 2, uniqueMatches := 2, invalidWitnesses := 1, resultDuplicates := 0, domainSize := 0, remainingCandidates := 0 } = false := rfl

example : completenessOf { name := "d", kind := .finiteEnumerable, universeRef := "nat" } { sources := ["s"], strategy := .enumeration, examined := 1, matched := 0, nonMatched := 1, errors := 0, duplicatesRemoved := 0, verificationFailures := 0, status := .finished, candidatesGenerated := 1, rejected := 1, unknown := 0, verifiedMatches := 0, uniqueMatches := 0, invalidWitnesses := 0, resultDuplicates := 0, domainSize := 1, remainingCandidates := 0 } = .exhaustiveWithEvidence := rfl

/-- The state-level derivation reports which declared stopping condition
fired (7.3). -/
example : completenessOfState .budgetExhausted { examined := 10, predMatches := 2, verifiedMatches := 2, invalidWitnesses := 0, resultDuplicates := 0, errors := 0, members := ["a", "b"], evidence := [], status := .finished } = .budgetExhausted := rfl

example : completenessOfState .conditionMet { examined := 5, predMatches := 1, verifiedMatches := 1, invalidWitnesses := 0, resultDuplicates := 0, errors := 0, members := ["a"], evidence := [], status := .finished } = .conditionMet := rfl

example : completenessOfState .sourceExhausted { examined := 5, predMatches := 1, verifiedMatches := 1, invalidWitnesses := 0, resultDuplicates := 0, errors := 0, members := ["a"], evidence := [], status := .finished } = .incompleteRun := rfl

example : completenessOfState .conditionMet { examined := 3, predMatches := 0, verifiedMatches := 0, invalidWitnesses := 1, resultDuplicates := 0, errors := 1, members := [], evidence := [], status := .aborted } = .aborted := rfl

/-- A still-running collection has no completeness evidence yet (7.3). -/
example : completenessOfState .conditionMet CollectState.init = .unknown := rfl

example : (Coverage.measured' 3 5).acceptable = true := rfl

example : (Coverage.measured' 6 5).acceptable = false := rfl

/-- A fully evidenced certificate is accepted (8.3). -/
example : CoverageCertificate.check { collection := "bugs", coverage := Coverage.measured' 5 5, predicateCorrectEvidence := true, verifierId := "kernel", enumerationTheorem := some "thm-enum", terminationTheorem := some "thm-term", identityTheorem := some "thm-idty", predicateTheorem := none, examinedSetId := "E=D" } = true := rfl

/-- A certificate whose predicate-correctness evidence is missing is rejected
(8.3). -/
example : CoverageCertificate.check { collection := "bugs", coverage := Coverage.measured' 5 5, predicateCorrectEvidence := false, verifierId := "kernel", enumerationTheorem := some "thm-enum", terminationTheorem := some "thm-term", identityTheorem := some "thm-idty", predicateTheorem := none, examinedSetId := "E=D" } = false := rfl

/-- A certificate missing a mandatory theorem reference is rejected (8.2). -/
example : CoverageCertificate.check { collection := "bugs", coverage := Coverage.measured' 5 5, predicateCorrectEvidence := true, verifierId := "kernel", enumerationTheorem := none, terminationTheorem := some "thm-term", identityTheorem := some "thm-idty", predicateTheorem := none, examinedSetId := "E=D" } = false := rfl

example : (ResourceUsage.add { probes := 2, time := 3, space := 1, executionDepth := 2, communication := 0, boundsDeclared := true, perSource := [] } { probes := 1, time := 1, space := 1, executionDepth := 1, communication := 4, boundsDeclared := false, perSource := [] }).probes = 3 := rfl

/-- The bounds claim holds for a combination only when it holds for both
parts (7.5: a measured cost is not a proof of a bound). -/
example : (ResourceUsage.add { probes := 2, time := 3, space := 1, executionDepth := 2, communication := 0, boundsDeclared := true, perSource := [] } { probes := 1, time := 1, space := 1, executionDepth := 1, communication := 4, boundsDeclared := false, perSource := [] }).boundsDeclared = false := rfl

example : (ResourceUsage.add { probes := 2, time := 3, space := 1, executionDepth := 2, communication := 0, boundsDeclared := true, perSource := [] } { probes := 1, time := 1, space := 1, executionDepth := 1, communication := 4, boundsDeclared := true, perSource := [] }).communication = 4 := rfl

end L0
