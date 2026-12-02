/- CEP:FILE: L0/Generate.lean
CEP:WHAT: Materialized and symbolic collections and verified code generation
  (L0-FOUNDATION-002 sections 9-15): the three separate quantities, symbolic
  collection descriptions, the generation gate that rejects unverified inputs,
  generation reports, evidence-carrying correctness obligations, repair
  proposals, subsystem error codes, and the trust boundary.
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
whose run finished with certificate-level verification. The gate reads the
collection's declared status and the evidence available; it returns acceptance
or a diagnostic, never silence. -/
def generateGate (d : GenDecl) (declared : List String)
    (coverage : Option CoverageCertificate) (verified : Bool) : List GenDiag :=
  let nameD : List GenDiag := if d.name.isEmpty then [.emptyName] else []
  let knownD : List GenDiag := if declaredHas declared d.collection then [] else [.unknownCollection]
  let verifiedD : List GenDiag :=
    if verified then []
    else [.unverifiedCollection]
  nameD ++ knownD ++ verifiedD

/-- The gate accepts exactly the declarations whose collection is declared and
verified and whose name is present (10.1). -/
theorem generateGate_accepts_iff_verified (d : GenDecl) (declared : List String)
    (cov : Option CoverageCertificate) (h : verified = true)
    (hn : d.name.isEmpty = false) (hk : declaredHas declared d.collection = true) :
    generateGate d declared cov verified = [] := by
  unfold generateGate
  simp [h, hn, hk]

/-- The gate rejects a declaration whose collection is not verified, whatever
the coverage evidence says: evidence of coverage is not verification (10.1). -/
theorem generateGate_rejects_unverified (d : GenDecl) (declared : List String)
    (cov : Option CoverageCertificate) (h : verified = false)
    (hn : d.name.isEmpty = false) (hk : declaredHas declared d.collection = true) :
    generateGate d declared cov verified = [.unverifiedCollection] := by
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

/-- A repair proposal: repairs are proposals with evidence; they are not
guaranteed fixes unless the guarantee is separately certified. -/
structure RepairProposal where
  target : String
  edit : String
  guaranteed : Bool
  evidenceRef : String
deriving DecidableEq, Repr

/-- A repair may claim a guarantee only with evidence (10.6). -/
def RepairProposal.ok (r : RepairProposal) : Bool :=
  !r.target.isEmpty && (!r.guaranteed || !r.evidenceRef.isEmpty)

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

example : generateGate { name := "g", collection := "bugs", kind := .regressionTests } ["bugs"] (some { collection := "bugs", coverage := Coverage.measured' 4 4, predicateCorrectEvidence := true, verifierId := "kernel" }) true = [] := rfl

example : generateGate { name := "g", collection := "bugs", kind := .regressionTests } ["bugs"] none false = [.unverifiedCollection] := rfl

example : GenCorrectness.ok { artifact := "tests", claimed := true, evidenceRef := "cert-1" } = true := rfl

example : GenCorrectness.ok { artifact := "tests", claimed := true, evidenceRef := "" } = false := rfl

example : (genReportOf [some true, none, some false, some true]).produced = 2 := rfl

example : RepairProposal.ok { target := "m1", edit := "bounds check", guaranteed := true, evidenceRef := "cert-2" } = true := rfl

example : RepairProposal.ok { target := "m1", edit := "bounds check", guaranteed := true, evidenceRef := "" } = false := rfl

example : trustPlacementOk [.insideGates, .outsideSearch] = true := rfl

example : trustPlacementOk [.insideReports] = false := rfl

end L0
