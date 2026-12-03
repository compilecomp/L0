# Generate

## Abstract

Materialized and symbolic collections and verified code generation: the three separate quantities of section 9.3 (representation size, cardinality, construction cost), the collection-outcome split, symbolic collection descriptions, the generation gate that rejects unverified inputs and consumes the collection's coverage certificate (a missing or unchecked certificate means the collection is only symbolic, so generation of artifacts that need materialized members is rejected with `symbolicNeedsMaterialized`), generation reports, evidence-carrying correctness obligations, repair proposals with the three separate claims of section 10.6 (defect eliminated, valid behavior preserved, no new prohibited behavior, each with its own evidence reference), subsystem error codes, and the trust boundary. The module formalizes design.md L0-FOUNDATION-002 9.1-15. Inputs are the declared data described below; outputs are the deterministic checkers, classifications, and theorems listed, all total functions over Lean 4 core types.

## Formal Definitions

```lean
structure CollectionQuantities where
  materialized : Nat
  symbolic : Nat
  notCollected : Nat

def quantitiesOk (domainSize : Nat) (q : CollectionQuantities) : Bool

structure SymbolicCollection where
  name : String
  domainRef : String
  quantifierVar : String
  description : String

inductive ArtifactKind where
  | regressionTests
  | repairProposals
  | reportOnly

structure GenDecl where
  name : String
  collection : String
  kind : ArtifactKind

inductive GenDiag where
  | emptyName
  | unknownCollection
  | unverifiedCollection
  | symbolicNeedsMaterialized

def generateGate (d : GenDecl) (declared : List String)
    (coverage : Option CoverageCertificate) (verified : Bool) : List GenDiag

structure GenCorrectness where
  artifact : String
  claimed : Bool
  evidenceRef : String

def GenCorrectness.ok (g : GenCorrectness) : Bool

structure GenReport where
  produced : Nat
  skipped : Nat
  failures : Nat

def genReportOf (outcomes : List (Option Bool)) : GenReport

def genReportOk (r : GenReport) (n : Nat) : Bool

structure RepairProposal where
  target : String
  edit : String
  defectEliminated : Bool
  defectEvidence : String
  behaviorPreserved : Bool
  behaviorEvidence : String
  noNewProhibited : Bool
  prohibitedEvidence : String
  guaranteed : Bool
  evidenceRef : String

def RepairProposal.ok (r : RepairProposal) : Bool

def RepairProposal.verdict (r : RepairProposal) : Bool

inductive TrustZone where
  | insideCounters
  | insideGates
  | insideReports
  | outsideSearch
  | outsidePredicateEval
  | outsideCertificateSemantics

def trustPlacementOk (zs : List TrustZone) : Bool
```

- `CollectionQuantities`: the collection-outcome split of 9.1-9.3; each field is a Nat count and the three are distinct by construction.
- `quantitiesOk`: domain is a declared domain size plus a quantities record; range Bool; true iff `materialized + symbolic + notCollected == domainSize`.
- `SymbolicCollection`: a quantified description over a declared domain instead of materialized members; well formed when name, domain reference, quantifier variable, and description are nonempty (`SymbolicCollection.ok`).
- `ArtifactKind`: what a generation declaration produces (regression tests, repair proposals, or report only).
- `GenDecl`: the generation declaration of 10.2; it consumes the named collection and produces the declared artifact kind. Generation consumes collections; it never searches.
- `GenDiag`: subsystem error codes local to the module, additive, never silently swallowed; `GenDiag.message` gives a deterministic message per code.
- `generateGate`: domain is a declaration, the declared-collection registry, the collection's optional coverage certificate, and the run's verification status; range is a list of `GenDiag` where `[]` means admitted. The certificate leg consumes `CoverageCertificate.check` from L0.Report: `none`, or a certificate failing `check`, yields `symbolicNeedsMaterialized`.
- `GenCorrectness` / `GenCorrectness.ok`: the correctness obligation of a generated artifact (10.4); `ok` is true iff the claim is made and carries a nonempty evidence reference.
- `GenReport`: produced, skipped, and failure counts of a generation run (10.5).
- `genReportOf`: domain is per-member outcomes (`some true` produced, `none` skipped, `some false` failure); range is the tallying report.
- `genReportOk`: the partition identity `produced + skipped + failures == n` over `n` outcomes.
- `RepairProposal`: a repair proposal of 10.6 carrying the three separate claims, each paired with its own evidence reference (`defectEvidence`, `behaviorEvidence`, `prohibitedEvidence`); `guaranteed` is the claimed overall verdict.
- `RepairProposal.ok`: domain is a proposal; range Bool; true iff the target is nonempty and all three claims hold, each with its own nonempty evidence reference.
- `RepairProposal.verdict`: the honest overall verdict; true iff `RepairProposal.ok r && r.guaranteed`.
- `TrustZone` / `trustPlacementOk`: the trust boundary of section 15; `trustPlacementOk` is true exactly when generation gates are inside the boundary and search is outside it.

## Algorithm

`generateGate` is O(1) over the declaration, the registry, and the coverage certificate: it accumulates the name, registry, verification, and certificate diagnostics and returns them together. The certificate leg calls `CoverageCertificate.check` (L0.Report); `none` and a failing check both yield `symbolicNeedsMaterialized`. `genReportOf` tallies outcomes in O(n) over the member list; `genReportOk` is the partition identity `produced + skipped + failures == n`. The gate accepts exactly declarations whose collection is declared and verified and whose coverage certificate is present and checked; this is proven in both directions (`generateGate_accepts_iff_verified`, `generateGate_rejects_unverified`, `generateGate_rejects_none_coverage`). All checks are linear in their inputs.

## Invariants

1. The gate accepts exactly the verified, declared collections whose coverage certificate is present and checked (`generateGate_accepts_iff_verified`) and rejects unverified runs regardless of coverage evidence (`generateGate_rejects_unverified`).
2. The section 9.3 quantities (representation size, cardinality, construction cost) are independent fields, never derived from one another (`ThreeQuantities.separate`, INV-24).
3. The collection-outcome counts (materialized/symbolic/not collected) are distinct fields (`CollectionQuantities.separate`).
4. Correctness claims are evidence-carrying, never implicit (`GenCorrectness.ok`).
5. A repair proposal is accepted only when all three separate claims of 10.6 hold, each with its own nonempty evidence reference: `defectEliminated`, `behaviorPreserved`, `noNewProhibited` (`RepairProposal.ok`, `RepairProposal.ok_needs_all_claims`).
6. A collection with no coverage certificate, or with an unchecked one, is only symbolic: the gate rejects generation with `symbolicNeedsMaterialized` even when the run itself was verified (`generateGate_rejects_none_coverage`).
7. The overall verdict is honest: `RepairProposal.verdict` is true only when the proposal is accepted and the verdict flag is set, so `guaranteed = true` with a false claim carries no guarantee (`RepairProposal.verdict`).

## Integration Points

Depends on: L0.Basic, L0.Diag, L0.Search, L0.Report.

Exact boundary signatures:

- Consumes from L0.Report: `structure CoverageCertificate` and its acceptance gate `def CoverageCertificate.check (c : CoverageCertificate) : Bool`, consumed by `def generateGate (d : GenDecl) (declared : List String) (coverage : Option CoverageCertificate) (verified : Bool) : List GenDiag`.
- The run verification status enters the gate as `verified : Bool`, supplied by the caller from the collection run statuses of L0.Search and L0.Report.

Depended on by: root module L0.lean.

## Known Limitations

- Generation is represented at the declaration and report level; artifact text production is outside the formalized surface.
- Coverage certificates and repair evidence are referenced by identifier; their semantics are checked by the kernel and the report layer, not re-checked here.
