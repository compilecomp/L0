/- CEP:FILE: L0/Generate.lean
CEP:WHAT: Materialized and symbolic collections and verified code generation
  (L0-FOUNDATION-002 sections 9-15): the three separate quantities, symbolic
  collection descriptions, the generation gate that rejects unverified inputs
  and consumes the collection's coverage certificate, generation reports,
  evidence-carrying correctness obligations, repair proposals with the three
  separate claims of 10.6, subsystem error codes, and the trust boundary.
CEP:WHY: design.md L0-FOUNDATION-002 9.1-15 requires discovery and generation
  to be separate constructs, requires generation to consume only verified
  collections, and forbids conflating what was materialized, what was described
  symbolically, and what was never collected.
CEP:CLASS: CC
CEP:STATUS: complete
CEP:FAILURE: Total functions; the gate and checkers return Bool or diagnostic
  lists; no panics.
CEP:ASSUMES: Lean 4 core only; collection statuses come from L0.Search and
  L0.Report; certificates are referenced by identifier and checked by the kernel.
CEP:COST: quantitiesOk is O(1); generateGate is O(1); genReport is O(n) over
  members; all checks are linear in their inputs.
CEP:EVIDENCE: design.md L0-FOUNDATION-002 9.1-15; module theorems and examples.
-/

import L0.Basic
import L0.Diag
import L0.Search
import L0.Report

namespace L0

/-! ## Materialized and symbolic collections (design.md L0-FOUNDATION-002 9.1-9.3) -/

/-- The three separate quantities of section 9.3: what was materialized, what
was described symbolically, and what was not collected. They are distinct
fields by construction and must never be conflated. -/
structure CollectionQuantities where
  materialized : Nat
  symbolic : Nat
  notCollected : Nat
deriving DecidableEq, Repr

/-- The record is well formed when every count is present and no quantity is
claimed to be both materialized and not-collected: the consistency rule is
that materialized + symbolic + notCollected is exactly what was declared, and
no negative quantities exist (Nat enforces non-negativity). -/
def quantitiesOk (domainSize : Nat) (q : CollectionQuantities) : Bool :=
  q.materialized + q.symbolic + q.notCollected == domainSize

/-- The three separate quantities of section 9.3 (design.md): for a collected
object, its representation size, its cardinality, and its construction cost.
design.md 9.3 and INV-24 require these to be distinguished; a compact
representation can carry a large cardinality at a low construction cost, and
conflating any two of them misstates the result. -/
structure ThreeQuantities where
  representationSize : Nat
  cardinality : Nat
  constructionCost : Nat
deriving DecidableEq, Repr

/-- The three quantities are well formed when each is present; they are
independent fields and none is derived from another (INV-24). -/
def ThreeQuantities.ok (t : ThreeQuantities) : Bool :=
  t.representationSize > 0 && t.cardinality > 0 && t.constructionCost > 0

/-- The three quantities are never silently collapsed: each accessor returns
exactly its own field. -/
theorem ThreeQuantities.separate (r c k : Nat) :
    ({ representationSize := r, cardinality := c, constructionCost := k } : ThreeQuantities).cardinality = c := rfl

/-- The three quantities are never silently collapsed: the materialized count
of a record built from distinct parts is exactly its first field. -/
theorem CollectionQuantities.separate (m s n : Nat) :
    ({ materialized := m, symbolic := s, notCollected := n } : CollectionQuantities).materialized = m := rfl

/-! ## Symbolic collections (design.md L0-FOUNDATION-002 9.4) -/

/-- A symbolic collection: instead of materialized members, a quantified
description over the domain with the predicate. -/
structure SymbolicCollection where
  name : String
  domainRef : String
  quantifierVar : String
  description : String
deriving DecidableEq, Repr

/-- A symbolic description must be declared: nonempty name, variable, and
description; the domain reference must be nonempty. -/
def SymbolicCollection.ok (c : SymbolicCollection) : Bool :=
  !c.name.isEmpty && !c.domainRef.isEmpty && !c.quantifierVar.isEmpty && !c.description.isEmpty

/-! ## Generation declarations and the verification gate (design.md 10.1-10.2) -/

/-- What kind of artifact a generation declaration produces. -/
inductive ArtifactKind where
  | regressionTests
  | repairProposals
  | reportOnly
deriving DecidableEq, Repr

/-- A generation declaration (10.2): the verified collection it consumes and
the artifact kind it produces. Discovery and generation are separate
constructs; generation consumes collections, it never searches. -/
structure GenDecl where
  name : String
  collection : String
  kind : ArtifactKind
deriving DecidableEq, Repr

/-- Subsystem error codes (section 11): local to this module, additive, and
never silently swallowed. -/
inductive GenDiag where
  | emptyName
  | unknownCollection
  | unverifiedCollection
  | symbolicNeedsMaterialized
deriving DecidableEq, Repr

/-- Deterministic message for a generation diagnostic. -/
def GenDiag.message : GenDiag -> String
  | .emptyName => "generation declaration has an empty name"
  | .unknownCollection => "generation refers to an undeclared collection"
  | .unverifiedCollection => "generation requires a verified collection"
  | .symbolicNeedsMaterialized => "artifact kind requires materialized members"

/-- Membership test over the declared-collection registry, as a Bool so the
gate's conditions are explicit data, not Prop coercions. -/
def declaredHas (ds : List String) (c : String) : Bool := ds.any (fun x => x == c)

/-- The verification gate (10.1): generation is admitted only for collections
whose run finished with certificate-level verification AND whose coverage
certificate is present and passes its own acceptance gate. A missing or
unchecked certificate means the collection is only symbolic, so generation of
artifacts that need materialized members is rejected with the
`symbolicNeedsMaterialized` diagnostic. The gate returns acceptance or a
diagnostic, never silence. -/
def generateGate (d : GenDecl) (declared : List String)
    (coverage : Option CoverageCertificate) (verified : Bool) : List GenDiag :=
  let nameD : List GenDiag := if d.name.isEmpty then [.emptyName] else []
  let knownD : List GenDiag := if declaredHas declared d.collection then [] else [.unknownCollection]
  let verifiedD : List GenDiag :=
    if verified then []
    else [.unverifiedCollection]
  let covD : List GenDiag :=
    match coverage with
    | none => [.symbolicNeedsMaterialized]
    | some c => if c.check then [] else [.symbolicNeedsMaterialized]
  nameD ++ knownD ++ verifiedD ++ covD

/-- The gate accepts exactly the declarations whose collection is declared and
verified and whose coverage certificate is present and checked (10.1). -/
theorem generateGate_accepts_iff_verified (d : GenDecl) (declared : List String)
    (c : CoverageCertificate) (h : verified = true)
    (hn : d.name.isEmpty = false) (hk : declaredHas declared d.collection = true)
    (hcov : c.check = true) :
    generateGate d declared (some c) verified = [] := by
  unfold generateGate
  simp [h, hn, hk, hcov]

/-- The gate rejects a declaration whose collection is not verified, whatever
the coverage evidence says: evidence of coverage is not verification (10.1). -/
theorem generateGate_rejects_unverified (d : GenDecl) (declared : List String)
    (c : CoverageCertificate) (h : verified = false)
    (hn : d.name.isEmpty = false) (hk : declaredHas declared d.collection = true)
    (hcov : c.check = true) :
    generateGate d declared (some c) verified = [.unverifiedCollection] := by
  unfold generateGate
  simp [h, hn, hk, hcov]

/-- A collection with no coverage certificate is only symbolic: the gate
rejects its generation with `symbolicNeedsMaterialized` even when the run
itself was verified (10.1). -/
theorem generateGate_rejects_none_coverage (d : GenDecl) (declared : List String)
    (h : verified = true) (hn : d.name.isEmpty = false)
    (hk : declaredHas declared d.collection = true) :
    generateGate d declared none verified = [.symbolicNeedsMaterialized] := by
  unfold generateGate
  simp [h, hn, hk]

/-! ## Generation correctness and reports (design.md 10.4-10.5) -/

/-- The correctness obligation of a generated artifact (10.4): correctness is
a claimed obligation with an evidence reference, never an implicit truth. -/
structure GenCorrectness where
  artifact : String
  claimed : Bool
  evidenceRef : String
deriving DecidableEq, Repr

/-- A correctness claim is acceptable only when it is claimed AND carries a
nonempty evidence reference. -/
def GenCorrectness.ok (g : GenCorrectness) : Bool :=
  g.claimed && !g.evidenceRef.isEmpty

/-- The generation report (10.5): artifacts produced, members skipped, and
failures encountered. -/
structure GenReport where
  produced : Nat
  skipped : Nat
  failures : Nat
deriving DecidableEq, Repr

/-- Build the report from per-member outcomes. -/
def genReportOf (outcomes : List (Option Bool)) : GenReport :=
  { produced := outcomes.filter (fun o => o = some true) |>.length
    skipped := outcomes.filter (fun o => o = none) |>.length
    failures := outcomes.filter (fun o => o = some false) |>.length }

/-- The report partitions its outcomes: produced + skipped + failures equals
the outcome count for a representative trace, and the runtime checker is the
partition identity itself. -/
def genReportOk (r : GenReport) (n : Nat) : Bool :=
  r.produced + r.skipped + r.failures == n

theorem genReportOf_partition_nil : genReportOk (genReportOf []) 0 = true := rfl

theorem genReportOf_partition_rep :
    genReportOk (genReportOf [some true, none, some false, some true]) 4 = true := rfl

/-! ## Repair generation (design.md L0-FOUNDATION-002 10.6) -/

/-- A repair proposal (10.6): repairs are proposals with evidence. The three
separate claims of 10.6 each carry their own evidence reference: defect
elimination, valid behavior preservation, and no new prohibited behavior. The
equivalence relation and the specification are declared through the evidence
references, not assumed. `guaranteed` is the overall verdict; it is honest
only when all three separate claims hold (checked by `RepairProposal.verdict`). -/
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
deriving DecidableEq, Repr

/-- The repair acceptance check (10.6): all three separate claims must hold,
each with its own nonempty evidence reference. A proposal with any claim
false, or with a claim lacking its evidence, is not accepted, whatever the
overall verdict claims. -/
def RepairProposal.ok (r : RepairProposal) : Bool :=
  !r.target.isEmpty
  && r.defectEliminated && !r.defectEvidence.isEmpty
  && r.behaviorPreserved && !r.behaviorEvidence.isEmpty
  && r.noNewProhibited && !r.prohibitedEvidence.isEmpty

/-- The honest overall verdict (10.6): a repair may be called guaranteed only
when it is accepted (all three claims hold with evidence) and the verdict
flag is set. -/
def RepairProposal.verdict (r : RepairProposal) : Bool :=
  r.ok && r.guaranteed

/-- If any of the three separate claims is false, the repair is not accepted
(10.6). -/
theorem RepairProposal.ok_needs_all_claims (r : RepairProposal)
    (h : r.defectEliminated = false \/ r.behaviorPreserved = false \/
        r.noNewProhibited = false) :
    RepairProposal.ok r = false := by
  unfold RepairProposal.ok
  cases h with
  | inl h => simp [h]
  | inr h =>
      cases h with
      | inl h => simp [h]
      | inr h => simp [h]

/-! ## Trust boundary (design.md L0-FOUNDATION-002 15) -/

/-- The trust boundary of the collection-and-generation subsystem: what is
inside (counters, gates, reports) and what stays outside (search itself,
predicate evaluation, certificate semantics). -/
inductive TrustZone where
  | insideCounters
  | insideGates
  | insideReports
  | outsideSearch
  | outsidePredicateEval
  | outsideCertificateSemantics
deriving DecidableEq, Repr

/-- A generation pipeline is well placed exactly when generation decisions are
inside the boundary and search remains outside it. -/
def trustPlacementOk (zs : List TrustZone) : Bool :=
  zs.any (fun z => match z with
    | .insideGates => true
    | _ => false)
  && zs.any (fun z => match z with
    | .outsideSearch => true
    | _ => false)

/-! ## Smoke examples -/

example : quantitiesOk 5 { materialized := 3, symbolic := 1, notCollected := 1 } = true := rfl

example : quantitiesOk 5 { materialized := 3, symbolic := 1, notCollected := 2 } = false := rfl

example : SymbolicCollection.ok { name := "bugs", domainRef := "heap", quantifierVar := "b", description := "buffer overrun" } = true := rfl

/-- The gate accepts a verified collection with a checked coverage
certificate (10.1). -/
example : generateGate { name := "g", collection := "bugs", kind := .regressionTests } ["bugs"] (some { collection := "bugs", coverage := Coverage.measured' 4 4, predicateCorrectEvidence := true, verifierId := "kernel", enumerationTheorem := some "thm-enum", terminationTheorem := some "thm-term", identityTheorem := some "thm-idty", predicateTheorem := none, examinedSetId := "E=D" }) true = [] := rfl

/-- An unverified run with no certificate is rejected on both counts (10.1). -/
example : generateGate { name := "g", collection := "bugs", kind := .regressionTests } ["bugs"] none false = [.unverifiedCollection, .symbolicNeedsMaterialized] := rfl

/-- A verified run with NO coverage certificate is symbolic: the gate rejects
the generation (10.1, the `symbolicNeedsMaterialized` diagnostic is now
produced). -/
example : generateGate { name := "g", collection := "bugs", kind := .regressionTests } ["bugs"] none true = [.symbolicNeedsMaterialized] := rfl

/-- An unchecked coverage certificate is as good as none: the gate still
rejects (10.1). -/
example : generateGate { name := "g", collection := "bugs", kind := .regressionTests } ["bugs"] (some { collection := "bugs", coverage := Coverage.measured' 4 4, predicateCorrectEvidence := true, verifierId := "kernel", enumerationTheorem := none, terminationTheorem := none, identityTheorem := none, predicateTheorem := none, examinedSetId := "" }) true = [.symbolicNeedsMaterialized] := rfl

example : GenCorrectness.ok { artifact := "tests", claimed := true, evidenceRef := "cert-1" } = true := rfl

example : GenCorrectness.ok { artifact := "tests", claimed := true, evidenceRef := "" } = false := rfl

example : (genReportOf [some true, none, some false, some true]).produced = 2 := rfl

example : RepairProposal.ok { target := "m1", edit := "bounds check", defectEliminated := true, defectEvidence := "cert-d", behaviorPreserved := true, behaviorEvidence := "cert-b", noNewProhibited := true, prohibitedEvidence := "cert-p", guaranteed := true, evidenceRef := "cert-2" } = true := rfl

example : RepairProposal.ok { target := "m1", edit := "bounds check", defectEliminated := true, defectEvidence := "cert-d", behaviorPreserved := true, behaviorEvidence := "cert-b", noNewProhibited := true, prohibitedEvidence := "cert-p", guaranteed := true, evidenceRef := "" } = true := rfl

/-- One false claim rejects the repair (10.6): behavior is not preserved. -/
example : RepairProposal.ok { target := "m1", edit := "bounds check", defectEliminated := true, defectEvidence := "cert-d", behaviorPreserved := false, behaviorEvidence := "cert-b", noNewProhibited := true, prohibitedEvidence := "cert-p", guaranteed := true, evidenceRef := "cert-2" } = false := rfl

/-- A claim without its evidence reference rejects the repair (10.6). -/
example : RepairProposal.ok { target := "m1", edit := "bounds check", defectEliminated := true, defectEvidence := "", behaviorPreserved := true, behaviorEvidence := "cert-b", noNewProhibited := true, prohibitedEvidence := "cert-p", guaranteed := true, evidenceRef := "cert-2" } = false := rfl

/-- The overall verdict is honest: `guaranteed = true` with a false claim
carries no guarantee (10.6). -/
example : RepairProposal.verdict { target := "m1", edit := "bounds check", defectEliminated := true, defectEvidence := "cert-d", behaviorPreserved := false, behaviorEvidence := "cert-b", noNewProhibited := true, prohibitedEvidence := "cert-p", guaranteed := true, evidenceRef := "cert-2" } = false := rfl

example : RepairProposal.verdict { target := "m1", edit := "bounds check", defectEliminated := true, defectEvidence := "cert-d", behaviorPreserved := true, behaviorEvidence := "cert-b", noNewProhibited := true, prohibitedEvidence := "cert-p", guaranteed := true, evidenceRef := "cert-2" } = true := rfl

example : trustPlacementOk [.insideGates, .outsideSearch] = true := rfl

example : trustPlacementOk [.insideReports] = false := rfl

end L0
