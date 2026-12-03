# Report

## Abstract

Search reports and completeness certificates: the mandatory SearchReport with per-event counter semantics and the Unknown event class, proven counter invariants including the generated-candidate partition, the completeness status registry with its derivation from collection runs, evidence-based coverage with the no-fabrication rule, ResourceUsage with the R(n) = (T, S, W, D, C) components, and the CoverageCertificate acceptance gate that requires coverage evidence, predicate-correctness evidence, and the mandatory theorem references. The module formalizes design.md L0-FOUNDATION-002 7.1-8.3. Inputs are the declared data described below; outputs are the deterministic checkers, classifications, and theorems listed, all total functions over Lean 4 core types.

## Formal Definitions

```lean
inductive EventClass where
  | examinedMatch
  | examinedNonMatch
  | examinedUnknown
  | examinedError

def classifyEvent (outcome : PredOutcome) : EventClass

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

def reportOf (sources : List String) (strategy : Strategy)
    (trace : List PredOutcome)
    (genDuplicates unique duplicatesRemoved verificationFailures
     domainSize remainingCandidates : Nat)
    (status : CollectStatus) : SearchReport

def countersOk (r : SearchReport) : Bool

inductive ReportCompleteness where
  | exhaustiveWithEvidence
  | budgetExhausted
  | conditionMet
  | bounded
  | incompleteRun
  | aborted
  | unknown

def completenessOf (d : SearchDomain) (r : SearchReport) : ReportCompleteness
def completenessOfState (stopping : StoppingKind) (st : CollectState) : ReportCompleteness

structure Coverage where
  measured : Nat
  universeSize : Nat
  ok : Bool

def Coverage.measured' (m u : Nat) : Coverage
def Coverage.acceptable (c : Coverage) : Bool

structure ResourceUsage where
  probes : Nat
  time : Nat
  space : Nat
  executionDepth : Nat
  communication : Nat
  boundsDeclared : Bool
  perSource : List (String × Nat)

def ResourceUsage.add (a b : ResourceUsage) : ResourceUsage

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

def CoverageCertificate.check (c : CoverageCertificate) : Bool
```

- `EventClass` is the fixed four-way classification; `classifyEvent : PredOutcome -> EventClass` maps `matched`/`noMatch`/`predicateError`/`undecidable` to `examinedMatch`/`examinedNonMatch`/`examinedError`/`examinedUnknown`. Unknown is its own class and is never counted as a non-match.
- `SearchReport` fields: `sources : List String`, `strategy : Strategy`, the examined partition counters `examined`/`matched`/`nonMatched`/`errors`/`unknown : Nat`, the generation counters `candidatesGenerated`/`rejected : Nat`, the verification counters `verifiedMatches`/`uniqueMatches`/`invalidWitnesses`/`resultDuplicates`/`verificationFailures`/`duplicatesRemoved : Nat`, and `domainSize`/`remainingCandidates : Nat` (0 when unknown, per 7.4), plus `status : CollectStatus`.
- `reportOf` builds the report from an outcome trace and the verifier/dedup tail counters; range `SearchReport`.
- `countersOk : SearchReport -> Bool` is the runtime checker of the counter invariants.
- `ReportCompleteness` is the seven-status registry: `exhaustiveWithEvidence`, `budgetExhausted`, `conditionMet`, `bounded`, `incompleteRun`, `aborted`, `unknown`.
- `completenessOf : SearchDomain -> SearchReport -> ReportCompleteness` derives the status a finished run may claim; `completenessOfState : StoppingKind -> CollectState -> ReportCompleteness` derives it from the terminal state and the declared stopping condition.
- `Coverage` is exact counts `measured : Nat` over `universeSize : Nat` with the consistency flag `ok : Bool`; there is no percentage field.
- `ResourceUsage` carries the R(n) = (T, S, W, D, C) tuple as `probes`/`time`/`space`/`executionDepth`/`communication : Nat` (depth and communication 0 when unmeasured), the `boundsDeclared : Bool` flag, and the per-source breakdown `perSource : List (String × Nat)`.
- `CoverageCertificate` carries the coverage evidence, the `predicateCorrectEvidence : Bool` flag, `verifierId : String`, the theorem references `enumerationTheorem`/`terminationTheorem`/`identityTheorem`/`predicateTheorem : Option String` (the first three mandatory, the predicate theorem optional), and `examinedSetId : String`.
- `CoverageCertificate.check : CoverageCertificate -> Bool` is the acceptance gate.

## Algorithm

1. `reportOf` tallies the trace under the fixed classification (one filter per event class), derives `verifiedMatches` from the failure count (a claim of more failures than matches saturates to zero and is flagged by `countersOk`), sets `candidatesGenerated = examined + genDuplicates`, `rejected = nonMatched + unknown + errors + genDuplicates`, and `resultDuplicates = verifiedMatches - uniqueMatches`. O(n) over the trace.
2. `countersOk` checks the examined partition `examined = matched + nonMatched + errors + unknown`, `verifiedMatches ≤ candidatesGenerated`, `uniqueMatches ≤ verifiedMatches`, and the generated-candidate partition `invalidWitnesses + rejected + verifiedMatches = candidatesGenerated`. O(1).
3. `completenessOf` maps an aborted run to `aborted`; otherwise an exhaustive strategy over a finite-enumerable domain claims `exhaustiveWithEvidence` (still requiring a coverage certificate), a bounded strategy claims `bounded`, and an enumeration without enumerable domain reports `incompleteRun`.
4. `completenessOfState` maps running to `unknown`, aborted to `aborted`, and a finished run to `budgetExhausted`, `conditionMet`, or `incompleteRun` according to the declared stopping condition.
5. `Coverage.measured'` constructs the record with `ok` true exactly when the counts are consistent; `ResourceUsage.add` combines records componentwise and intersects the bounds claims.
6. `CoverageCertificate.check` requires an acceptable coverage record, predicate-correctness evidence, a named verifier, an identified examined set, and the three mandatory theorem references. O(1) over its fields.

## Invariants

1. The examined partition identity holds: `examined = matched + nonMatched + errors + unknown`, with Unknown never folded into the non-match count (countersOk, 7.2; reportOf_partition_nil and reportOf_partition_trace prove it by computation for the empty and representative traces).
2. The generated-candidate partition holds: `invalidWitnesses + rejected + verifiedMatches = candidatesGenerated`, with `rejected` carrying the False, Unknown, Error, and generation-duplicate records (countersOk).
3. Verified matches cannot exceed generated candidates and unique results cannot exceed verified matches (countersOk).
4. Coverage is exact counts over a declared universe; there is no percentage field and no fabricated coverage (7.4).
5. The certificate gate requires both evidence kinds (CoverageCertificate.gate_requires_both) and the mandatory theorem references (CoverageCertificate.gate_requires_theorems).
6. The bounds claim holds for a combined ResourceUsage only when it holds for both parts (ResourceUsage.add, 7.5); a measured cost is never itself a proof of a bound.

## Integration Points

Depends on: L0.Basic, L0.Diag, L0.Search (imports `PredOutcome`, `CollectStatus`, `Strategy`, `SearchDomain`, `StoppingKind`, `CollectState` from L0.Search). Depended on by: L0.Generate, and the root module L0.lean.

Cross-module signatures:

- `L0.reportOf (sources : List String) (strategy : Strategy) (trace : List PredOutcome) (genDuplicates unique duplicatesRemoved verificationFailures domainSize remainingCandidates : Nat) (status : CollectStatus) : SearchReport` — the report constructor.
- `L0.countersOk (r : SearchReport) : Bool` — the counter-invariant checker.
- `L0.completenessOf (d : SearchDomain) (r : SearchReport) : ReportCompleteness` and `L0.completenessOfState (stopping : StoppingKind) (st : CollectState) : ReportCompleteness` — the status derivations.
- `L0.CoverageCertificate.check (c : CoverageCertificate) : Bool` — the acceptance gate.

## Known Limitations

- The general partition theorem is replaced by nil and representative-case proofs plus the runtime checker, per the repository's honest-obligation pattern.
- Referenced proof certificates (the theorem-reference fields of CoverageCertificate) are checked at the structural level only; their content is discharged at the kernel layer.
