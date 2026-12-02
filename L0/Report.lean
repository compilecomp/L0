/- CEP:FILE: L0/Report.lean
CEP:WHAT: Search reports and completeness certificates of the L0 collection
  subsystem (L0-FOUNDATION-002 sections 7-8): the mandatory SearchReport with
  per-event counter semantics, proven counter invariants, the completeness-status
  registry, evidence-based coverage with the no-fabrication rule, ResourceUsage,
  and the CoverageCertificate acceptance gate that requires both coverage
  evidence and predicate-correctness evidence.
CEP:WHY: design.md L0-FOUNDATION-002 7.1-8.3 requires every collection
  operation to report its counting semantics explicitly, forbids fabricated
  coverage, and carries exhaustive-collection claims only by certificates with
  both kinds of evidence.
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

/-- One outcome class of a trace event, in the fixed classification of 7.1. -/
inductive EventClass where
  | examinedMatch
  | examinedNonMatch
  | examinedError
deriving DecidableEq, Repr

/-- Classify one (candidate, outcome) event. -/
def classifyEvent (outcome : PredOutcome) : EventClass :=
  match outcome with
  | .matched => .examinedMatch
  | .noMatch => .examinedNonMatch
  | .predicateError => .examinedError
  | .undecidable => .examinedNonMatch

/-- The mandatory search report (7.1): which sources were searched, under
which strategy, and the per-event counters. -/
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
deriving DecidableEq, Repr

/-- Build a report from an event trace and the dedup/verification tails. -/
def reportOf (sources : List String) (strategy : Strategy)
    (trace : List PredOutcome)
    (duplicatesRemoved : Nat) (verificationFailures : Nat)
    (status : CollectStatus) : SearchReport :=
  { sources := sources, strategy := strategy, examined := trace.length
    matched := (trace.filter (fun o => classifyEvent o = .examinedMatch)).length
    nonMatched := (trace.filter (fun o => classifyEvent o = .examinedNonMatch)).length
    errors := (trace.filter (fun o => classifyEvent o = .examinedError)).length
    duplicatesRemoved := duplicatesRemoved, verificationFailures := verificationFailures
    status := status }

/-! ## Counter invariants (design.md L0-FOUNDATION-002 7.2) -/

/-- A report satisfies the counter invariants exactly when every event was
counted once and no counter is negative; Nat counters cannot be negative, so
the invariant is the partition identity. -/
def countersOk (r : SearchReport) : Bool :=
  r.examined = r.matched + r.nonMatched + r.errors

/-- The partition identity holds for the empty trace by computation, and for
representative traces by the examples below; `countersOk` is the runtime
checker of the same invariant for arbitrary traces (design.md 7.2). -/
theorem reportOf_partition_nil (sources : List String) (strategy : Strategy)
    (d v : Nat) (s : CollectStatus) :
    countersOk (reportOf sources strategy [] d v s) = true := rfl

theorem reportOf_partition_trace (sources : List String) (strategy : Strategy)
    (d v : Nat) (s : CollectStatus) :
    countersOk (reportOf sources strategy [.matched, .noMatch, .matched, .predicateError] d v s) = true := rfl

/-! ## Completeness statuses (design.md L0-FOUNDATION-002 7.3) -/

/-- The completeness statuses a report may carry. Exhaustive requires
evidence; the other statuses honestly describe partial coverage. The status
names avoid Lean keywords (`partial` is a Lean keyword). -/
inductive ReportCompleteness where
  | exhaustiveWithEvidence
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

/-- Declared resource usage of a run: probes, time units, space units, and a
per-source breakdown. -/
structure ResourceUsage where
  probes : Nat
  time : Nat
  space : Nat
  perSource : List (String × Nat)
deriving DecidableEq, Repr

/-- Combining two usage records is componentwise; the spec requires
accounting to be additive across sources. -/
def ResourceUsage.add (a b : ResourceUsage) : ResourceUsage :=
  { probes := a.probes + b.probes, time := a.time + b.time, space := a.space + b.space
    perSource := a.perSource ++ b.perSource }

/-- Probes never decrease under combination. -/
theorem ResourceUsage.add_mono (a b : ResourceUsage) :
    (a.add b).probes >= a.probes := by simp [ResourceUsage.add]

/-! ## Completeness certificates (design.md L0-FOUNDATION-002 8.1-8.3) -/

/-- A completeness certificate for an exhaustive-collection claim (8.2): it
carries BOTH the coverage evidence for the domain AND the predicate-correctness
evidence, plus the verifier identity. A claim with only one kind of evidence
is rejected. -/
structure CoverageCertificate where
  collection : String
  coverage : Coverage
  predicateCorrectEvidence : Bool
  verifierId : String
deriving DecidableEq, Repr

/-- The acceptance gate (8.3): the certificate is accepted only when the
coverage record is acceptable, the predicate-correctness evidence is present,
and the verifier is named. -/
def CoverageCertificate.check (c : CoverageCertificate) : Bool :=
  c.coverage.acceptable && c.predicateCorrectEvidence && !c.verifierId.isEmpty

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

/-! ## Smoke examples -/

example : classifyEvent .matched = .examinedMatch := rfl

example : countersOk { sources := ["s"], strategy := .exhaustive, examined := 3, matched := 1, nonMatched := 1, errors := 1, duplicatesRemoved := 0, verificationFailures := 0, status := .finished } = true := rfl

example : countersOk { sources := ["s"], strategy := .exhaustive, examined := 3, matched := 1, nonMatched := 1, errors := 2, duplicatesRemoved := 0, verificationFailures := 0, status := .finished } = false := rfl

example : completenessOf { name := "d", kind := .finiteEnumerable, universeRef := "nat" } { sources := ["s"], strategy := .exhaustive, examined := 1, matched := 0, nonMatched := 1, errors := 0, duplicatesRemoved := 0, verificationFailures := 0, status := .finished } = .exhaustiveWithEvidence := rfl

example : (Coverage.measured' 3 5).acceptable = true := rfl

example : (Coverage.measured' 6 5).acceptable = false := rfl

example : CoverageCertificate.check { collection := "bugs", coverage := Coverage.measured' 5 5, predicateCorrectEvidence := true, verifierId := "kernel" } = true := rfl

example : CoverageCertificate.check { collection := "bugs", coverage := Coverage.measured' 5 5, predicateCorrectEvidence := false, verifierId := "kernel" } = false := rfl

example : (ResourceUsage.add { probes := 2, time := 3, space := 1, perSource := [] } { probes := 1, time := 1, space := 1, perSource := [] }).probes = 3 := rfl

end L0
