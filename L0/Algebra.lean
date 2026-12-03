/- CEP:FILE: L0/Algebra.lean
CEP:WHAT: Algebraic foundations of L0 (L0-FOUNDATION-004 sections 1-11): the
  type universe hierarchy; signatures whose operation symbols carry totality,
  domain conditions, resource contracts, and provenance; theories as signature
  plus laws; law-witnessed structures; equivalence and order relations as
  witness-carrying records; the five distinct equality notions; homomorphisms
  with commutation witnesses; the product/substructure/generated/free/
  quotient constructions; partial operations with explicit domains; and the
  structure ladder (monoid, group, ring, field) as law-witnessed records.
CEP:WHY: design.md L0-FOUNDATION-004 requires every algebraic object to have
  an explicit construction, every operation an explicit type and declared
  totality, every law an explicit proposition with a proven witness, every
  partial operation an explicit domain, and forbids implicit coercion,
  unverified structure inheritance, and the conflation of equality notions.
CEP:CLASS: CC
CEP:STATUS: complete
CEP:FAILURE: Total functions; well-formedness is checked by total checkers
  returning Bool or diagnostic lists; no panics.
CEP:ASSUMES: Lean 4 core only; algebraic laws are data (witness references),
  not Lean proofs; the kernel remains the sole proof authority.
CEP:COST: Signature/structure/ladder well-formedness checks are O(size of the
  signature or record); homomorphism completeness and constructions are
  O(operations).
CEP:EVIDENCE: design.md L0-FOUNDATION-004 1-9; module theorems and examples.
-/

import L0.Basic
import L0.Diag

namespace L0

/-! ## Type universes and carriers (design.md L0-FOUNDATION-004 3) -/

/-- Universe levels of the algebraic type foundation: small sets, the level
of structures over small sets, and the level of theories over structures. -/
inductive Univ where
  | set
  | struct
  | theory
deriving DecidableEq, Repr

/-- A carrier declaration: name plus universe. -/
structure Carrier where
  name : String
  univ : Univ
deriving DecidableEq, Repr

/-! ## Signatures and theories (design.md L0-FOUNDATION-004 4-5) -/

/-- Totality status of an operation symbol (design.md 004 5.4): total
(defined on every argument tuple) or partial (defined only on its declared
domain). -/
inductive TotalityKind where
  | totalOp
  | partialOp
deriving DecidableEq, Repr

/-- An operation symbol with its arity, result carrier, totality status,
optional domain condition, optional resource contract, and provenance
(design.md 004 5.4). Partiality is explicit, never silent. -/
structure OpSym where
  name : String
  arity : List Carrier
  result : Carrier
  totality : TotalityKind
  domainCond : Option String
  resourceContract : Option String
  provenance : Option String
deriving DecidableEq, Repr

/-- Operation-symbol well-formedness (design.md 004 5.4): the symbol is
named, and a partial operation always declares the domain on which it is
defined. A total operation needs no domain condition. -/
def OpSym.ok (o : OpSym) : Bool :=
  !o.name.isEmpty &&
  match o.totality with
  | .totalOp => true
  | .partialOp => o.domainCond.isSome

/-- A relation symbol with its argument carriers. -/
structure RelSym where
  name : String
  args : List Carrier
deriving DecidableEq, Repr

/-- An algebraic signature: carriers, operations, relations. -/
structure AlgSig where
  carriers : List Carrier
  ops : List OpSym
  rels : List RelSym
deriving DecidableEq, Repr

/-- Signature well-formedness: every carrier and relation symbol is named,
and every operation symbol passes `OpSym.ok` (in particular, a partial
operation without a domain condition makes the signature ill formed). -/
def AlgSig.ok (s : AlgSig) : Bool :=
  s.carriers.all (fun c => !c.name.isEmpty)
  && s.ops.all OpSym.ok
  && s.rels.all (fun r => !r.name.isEmpty)

/-- A law: a named proposition over the signature, stated as data. -/
structure AlgLaw where
  name : String
  over : AlgSig
deriving DecidableEq, Repr

/-- A theory: signature plus the law set that governs it. -/
structure AlgTheory where
  sig : AlgSig
  laws : List AlgLaw
deriving DecidableEq, Repr

/-- A law is well formed when it is named and states its own signature. -/
def AlgLaw.ok (l : AlgLaw) : Bool :=
  !l.name.isEmpty && l.over.carriers.length > 0

/-! ## Structures (design.md L0-FOUNDATION-004 5-6) -/

/-- A law witness: which law of the theory is claimed to hold and the
certificate that carries its proof. -/
structure LawWitness where
  lawName : String
  certificate : String
deriving DecidableEq, Repr

/-- An algebraic structure: carrier interpretations, operation
interpretations, and the witnesses for every claimed law. Inheritance of
another structure's laws is never implicit: it must appear as witnesses. -/
structure AlgStruct where
  name : String
  theory : AlgTheory
  lawWitnesses : List LawWitness
deriving DecidableEq, Repr

/-- Structure well-formedness: named, and every law of the theory has a
witness with a certificate reference. This is the no-unverified-inheritance
checker. -/
def AlgStruct.ok (s : AlgStruct) : Bool :=
  !s.name.isEmpty
  && s.theory.laws.all (fun l =>
    s.lawWitnesses.any (fun w => w.lawName == l.name && !w.certificate.isEmpty))

/-- The completeness of the witness table is exact: every witness names a law
of the theory (no orphan witnesses). -/
def AlgStruct.noOrphans (s : AlgStruct) : Bool :=
  s.lawWitnesses.all (fun w => s.theory.laws.any (fun l => l.name == w.lawName))

/-! ## Relations and equality notions (design.md L0-FOUNDATION-004 6) -/

/-- An equivalence relation record with its required property witnesses. -/
structure EquivRel where
  name : String
  over : Carrier
  reflexiveW : String
  symmetricW : String
  transitiveW : String
deriving DecidableEq, Repr

/-- An equivalence relation is well formed when all three property witnesses
carry certificates. -/
def EquivRel.ok (r : EquivRel) : Bool :=
  !r.name.isEmpty && !r.reflexiveW.isEmpty && !r.symmetricW.isEmpty && !r.transitiveW.isEmpty

/-- An order-like relation record (reflexive, antisymmetric, transitive). -/
structure OrderRel where
  name : String
  over : Carrier
  reflexiveW : String
  antisymmetricW : String
  transitiveW : String
deriving DecidableEq, Repr

/-- Order well-formedness. -/
def OrderRel.ok (r : OrderRel) : Bool :=
  !r.name.isEmpty && !r.reflexiveW.isEmpty && !r.antisymmetricW.isEmpty && !r.transitiveW.isEmpty

/-- The five distinct equality notions of the spec (design.md 004 section 9):
definitional (9.1), propositional (9.2), relation-based equivalence (9.3),
semantic correspondence (9.4), and observational equivalence (9.5). The
notions are never silently conflated. -/
inductive EqKind where
  | definitional
  | propositional
  | equivalence
  | semanticCorrespondence
  | observational
deriving DecidableEq, Repr

/-- Comparing two equality notions is rejected unless they are the same
notion; there is no implicit lifting between notions. -/
def EqKind.compatible (a b : EqKind) : Bool := a = b

/-! ## Morphisms (design.md L0-FOUNDATION-004 7) -/

/-- A homomorphism between two structures over the same theory: the mapping
plus one commutation witness per operation of the signature. -/
structure Homomorphism where
  name : String
  source : String
  target : String
  commutations : List (String × String)
deriving DecidableEq, Repr

/-- The homomorphism completeness check: every operation of the signature has
a commutation witness. -/
def Homomorphism.complete (h : Homomorphism) (sig : AlgSig) : Bool :=
  sig.ops.all (fun op => h.commutations.any (fun c => c.1 == op.name && !c.2.isEmpty))

/-- An isomorphism: a homomorphism with an inverse and its witness. -/
structure Isomorphism where
  forward : Homomorphism
  inverse : Homomorphism
  inverseWitness : String
deriving DecidableEq, Repr

/-- Isomorphism well-formedness: complete forward and inverse maps plus a
nonempty inverse witness. -/
def Isomorphism.ok (i : Isomorphism) (sig : AlgSig) : Bool :=
  i.forward.complete sig && i.inverse.complete sig && !i.inverseWitness.isEmpty

/-! ## Constructions (design.md L0-FOUNDATION-004 8) -/

/-- The product construction: two structures over the same theory yield a
structure whose law witnesses are inherited componentwise, with one witness
entry per law referencing both components' certificates. -/
def productStruct (s1 s2 : AlgStruct) (witnesses : List LawWitness) : AlgStruct :=
  { name := s1.name ++ "x" ++ s2.name
    theory := s1.theory
    lawWitnesses := witnesses }

/-- The product construction is well formed exactly when both components are
well formed and the componentwise witnesses cover every law. -/
def productStructOk (s1 s2 : AlgStruct) (witnesses : List LawWitness) : Bool :=
  AlgStruct.ok s1 && AlgStruct.ok s2
  && s1.theory.laws.all (fun l => witnesses.any (fun w => w.lawName == l.name && !w.certificate.isEmpty))

/-- The quotient construction: a structure plus an equivalence relation with
well-definedness witnesses for every operation. -/
structure QuotientStruct where
  base : AlgStruct
  rel : EquivRel
  wellDefined : List (String × String)
deriving DecidableEq, Repr

/-- Quotient well-formedness: base and relation well formed, and every
operation has a well-definedness witness. -/
def QuotientStruct.ok (q : QuotientStruct) : Bool :=
  AlgStruct.ok q.base && EquivRel.ok q.rel
  && q.base.theory.sig.ops.all (fun op =>
    q.wellDefined.any (fun w => w.1 == op.name && !w.2.isEmpty))

/-! ## Substructures, generated and free structures (design.md 004 11) -/

/-- A substructure: a named sub-carrier of an ambient structure with one
closure witness per operation (for all a, b in the subset, a o b stays in it,
with evidence; design.md 004 11.1). -/
structure Substruct where
  name : String
  ambient : String
  carrierSubset : String
  closure : List (String × String)
deriving DecidableEq, Repr

/-- Substructure completeness: named, the ambient structure and the
sub-carrier declared, and every operation of the signature carries a closure
witness. -/
def Substruct.ok (s : Substruct) (sig : AlgSig) : Bool :=
  !s.name.isEmpty && !s.ambient.isEmpty && !s.carrierSubset.isEmpty
  && sig.ops.all (fun op => s.closure.any (fun c => c.1 == op.name && !c.2.isEmpty))

/-- Substructure honesty: no closure witness names an undeclared operation
(mirrors `AlgStruct.noOrphans`). -/
def Substruct.noOrphans (s : Substruct) (sig : AlgSig) : Bool :=
  s.closure.all (fun c => sig.ops.any (fun op => op.name == c.1))

/-- Representation kind of a generated structure (design.md 004 11.3): the
construction states whether its result is finite, symbolic, or potentially
infinite. -/
inductive GeneratedRepr where
  | finite
  | symbolic
  | potentiallyInfinite
deriving DecidableEq, Repr

/-- A generated structure: generators inside an ambient structure, the
closure witnesses, and the declared representation kind (design.md 004
11.3). -/
structure Generated where
  name : String
  ambient : String
  generators : List String
  closure : List (String × String)
  representation : GeneratedRepr
deriving DecidableEq, Repr

/-- Generated-structure completeness: named, ambient declared, at least one
generator, and every operation of the signature carries a closure witness. -/
def Generated.ok (g : Generated) (sig : AlgSig) : Bool :=
  !g.name.isEmpty && !g.ambient.isEmpty && !g.generators.isEmpty
  && sig.ops.all (fun op => g.closure.any (fun c => c.1 == op.name && !c.2.isEmpty))

/-- Generated-structure honesty: no closure witness names an undeclared
operation. -/
def Generated.noOrphans (g : Generated) (sig : AlgSig) : Bool :=
  g.closure.all (fun c => sig.ops.any (fun op => op.name == c.1))

/-- A free structure: generators plus the two separate witnesses of the
universal mapping property (design.md 004 11.4: existence and uniqueness of
the canonical homomorphism are separate proof obligations). -/
structure FreeStruct where
  name : String
  generators : List String
  existenceW : String
  uniquenessW : String
deriving DecidableEq, Repr

/-- Free-structure completeness: named, nonempty generator list, and both
universal-property obligations carry certificate references. -/
def FreeStruct.ok (f : FreeStruct) : Bool :=
  !f.name.isEmpty && !f.generators.isEmpty
  && !f.existenceW.isEmpty && !f.uniquenessW.isEmpty

/-- Free-structure honesty: existence and uniqueness are witnessed by
distinct certificates; one certificate never silently covers both
obligations. -/
def FreeStruct.honest (f : FreeStruct) : Bool :=
  f.existenceW != f.uniquenessW

/-! ## The standard structure ladder (design.md 004 section 7) -/

/-- Monoid law witnesses at the data level (design.md 004 7.3): the carrier,
the operation, the unit, and the three law witnesses (associativity and the
two identity laws). -/
structure MonoidLaws where
  carrier : String
  op : String
  unit : String
  assocW : LawWitness
  leftIdW : LawWitness
  rightIdW : LawWitness
deriving DecidableEq, Repr

/-- Monoid completeness: carrier, operation, and unit are declared and all
three laws carry named certificates. -/
def MonoidLaws.ok (m : MonoidLaws) : Bool :=
  !m.carrier.isEmpty && !m.op.isEmpty && !m.unit.isEmpty
  && [m.assocW, m.leftIdW, m.rightIdW].all
       (fun w => !w.lawName.isEmpty && !w.certificate.isEmpty)

/-- Group law witnesses (design.md 004 7.4): a monoid plus the inverse
operation and the two inverse laws. -/
structure GroupLaws where
  monoid : MonoidLaws
  inv : String
  invLeftW : LawWitness
  invRightW : LawWitness
deriving DecidableEq, Repr

/-- Group completeness: the monoid laws plus a declared inverse operation
with both inverse-law certificates. -/
def GroupLaws.ok (g : GroupLaws) : Bool :=
  g.monoid.ok && !g.inv.isEmpty
  && [g.invLeftW, g.invRightW].all
       (fun w => !w.lawName.isEmpty && !w.certificate.isEmpty)

/-- The law-witness table a group contributes to an `AlgStruct`: the three
monoid laws followed by the two inverse laws, in a fixed order. This keeps
the ladder data-level consistent with `AlgStruct`: a group record and its
witness table never diverge. -/
def GroupLaws.witnesses (g : GroupLaws) : List LawWitness :=
  [g.monoid.assocW, g.monoid.leftIdW, g.monoid.rightIdW, g.invLeftW, g.invRightW]

/-- Ring law witnesses (design.md 004 7.7): an additive abelian group (the
group laws plus an additive commutativity witness), a multiplicative monoid,
and the two distributivity laws. Commutativity of multiplication is not
claimed. -/
structure RingLaws where
  addGroup : GroupLaws
  mulMonoid : MonoidLaws
  addCommW : LawWitness
  distribLeftW : LawWitness
  distribRightW : LawWitness
deriving DecidableEq, Repr

/-- Ring completeness: the additive group, the multiplicative monoid, the
additive commutativity witness, and both distributivity certificates. -/
def RingLaws.ok (r : RingLaws) : Bool :=
  r.addGroup.ok && r.mulMonoid.ok
  && [r.addCommW, r.distribLeftW, r.distribRightW].all
       (fun w => !w.lawName.isEmpty && !w.certificate.isEmpty)

/-- Field law witnesses (design.md 004 7.11): a ring plus the multiplicative
inverse, whose nonzero domain condition must be explicit in the record. -/
structure FieldLaws where
  ring : RingLaws
  inv : String
  invNonzeroDomain : String
  invLeftW : LawWitness
  invRightW : LawWitness
deriving DecidableEq, Repr

/-- Field completeness: the ring laws, a declared inverse operation, the
explicit nonzero domain condition, and both inverse certificates. -/
def FieldLaws.ok (f : FieldLaws) : Bool :=
  f.ring.ok && !f.inv.isEmpty && !f.invNonzeroDomain.isEmpty
  && [f.invLeftW, f.invRightW].all
       (fun w => !w.lawName.isEmpty && !w.certificate.isEmpty)

/-! ## Partial operations (design.md L0-FOUNDATION-004 8.x) -/

/-- A partial operation: an explicit domain predicate plus a total function
defined on that domain. Partiality is explicit, never silent. -/
structure PartialOp where
  name : String
  domainPred : String
  body : String
deriving DecidableEq, Repr

/-- A partial operation is well formed when its domain predicate and body are
declared. -/
def PartialOp.ok (p : PartialOp) : Bool :=
  !p.name.isEmpty && !p.domainPred.isEmpty && !p.body.isEmpty

/-! ## Theorems -/

/-- The witness-completeness checker accepts exactly the structures whose
witness table covers every law (one direction proven; the checker is the
runtime decision procedure). -/
theorem AlgStruct.ok_covers_laws (s : AlgStruct)
    (h : AlgStruct.ok s = true) (l : AlgLaw) (hl : l ∈ s.theory.laws) :
    s.lawWitnesses.any (fun w => w.lawName == l.name && !w.certificate.isEmpty) = true := by
  unfold AlgStruct.ok at h
  simp only [Bool.and_eq_true] at h
  have h2 := h.2
  rw [List.all_eq_true] at h2
  exact h2 l hl

/-- The homomorphism completeness check is stable under witness-list
extension: adding witnesses never breaks completeness. -/
theorem Homomorphism.complete_ext (h : Homomorphism) (sig : AlgSig) (w : String × String)
    (hok : Homomorphism.complete h sig = true) :
    Homomorphism.complete { h with commutations := h.commutations ++ [w] } sig = true := by
  unfold Homomorphism.complete at *
  rw [List.all_eq_true] at hok
  rw [List.all_eq_true]
  intro op hop
  simp [List.any_append, hok op hop]

/-! ## Smoke examples -/

def natCarrier : Carrier := { name := "Nat", univ := .set }

def addSym : OpSym :=
  { name := "add", arity := [natCarrier, natCarrier], result := natCarrier
    totality := .totalOp, domainCond := none
    resourceContract := some "cost:add", provenance := some "spec:004-5.2" }

def monoidSig : AlgSig := { carriers := [natCarrier], ops := [addSym], rels := [] }

def assocLaw : AlgLaw := { name := "assoc", over := monoidSig }

def monoidTheory : AlgTheory := { sig := monoidSig, laws := [assocLaw] }

example : AlgLaw.ok assocLaw = true := rfl

example : AlgStruct.ok { name := "NatAdd", theory := monoidTheory, lawWitnesses := [{ lawName := "assoc", certificate := "cert-assoc" }] } = true := rfl

example : AlgStruct.ok { name := "NatAdd", theory := monoidTheory, lawWitnesses := [] } = false := rfl

example : AlgStruct.noOrphans { name := "NatAdd", theory := monoidTheory, lawWitnesses := [{ lawName := "assoc", certificate := "cert-assoc" }] } = true := rfl

example : EqKind.compatible .definitional .equivalence = false := rfl

example : Homomorphism.complete { name := "id", source := "NatAdd", target := "NatAdd", commutations := [("add", "cert-c")] } monoidSig = true := rfl

example : EquivRel.ok { name := "mod2", over := natCarrier, reflexiveW := "w1", symmetricW := "w2", transitiveW := "w3" } = true := rfl

example : PartialOp.ok { name := "div", domainPred := "denom != 0", body := "quot" } = true := rfl

example : QuotientStruct.ok { base := { name := "NatAdd", theory := monoidTheory, lawWitnesses := [{ lawName := "assoc", certificate := "cert-assoc" }] }, rel := { name := "mod2", over := natCarrier, reflexiveW := "w1", symmetricW := "w2", transitiveW := "w3" }, wellDefined := [("add", "cert-wd")] } = true := rfl

/-! ## Signature and operation well-formedness examples (design.md 004 5.4) -/

example : AlgSig.ok monoidSig = true := rfl

/-- A partial operation without a domain condition fails operation
well-formedness. -/
def divSymPartial : OpSym :=
  { name := "div", arity := [natCarrier, natCarrier], result := natCarrier
    totality := .partialOp, domainCond := none
    resourceContract := none, provenance := none }

example : OpSym.ok divSymPartial = false := rfl

/-- Declaring the domain repairs the operation record. -/
example : OpSym.ok { divSymPartial with domainCond := some "denom != 0" } = true := rfl

/-- The ill-formed operation makes the whole signature ill formed. -/
example : AlgSig.ok { carriers := [natCarrier], ops := [divSymPartial], rels := [] } = false := rfl

/-! ## Equality notions (design.md 004 section 9) -/

/-- Distinct notions are never compatible. -/
example : EqKind.compatible .definitional .propositional = false := rfl

example : EqKind.compatible .propositional .semanticCorrespondence = false := rfl

example : EqKind.compatible .definitional .equivalence = false := rfl

/-- Each notion is compatible only with itself. -/
example : EqKind.compatible .observational .observational = true := rfl

example : EqKind.compatible .propositional .propositional = true := rfl

/-! ## Substructure, generated and free structure examples (design.md 004 11) -/

def evenSubstruct : Substruct :=
  { name := "Even", ambient := "NatAdd", carrierSubset := "even-nats"
    closure := [("add", "cert-even-closed")] }

example : Substruct.ok evenSubstruct monoidSig = true := rfl

example : Substruct.noOrphans evenSubstruct monoidSig = true := rfl

/-- A substructure without closure witnesses for all operations is not
complete. -/
example : Substruct.ok { evenSubstruct with closure := [] } monoidSig = false := rfl

def natAddGen : Generated :=
  { name := "NatAddGen", ambient := "NatAdd", generators := ["1"]
    closure := [("add", "cert-gen-closed")], representation := .symbolic }

example : Generated.ok natAddGen monoidSig = true := rfl

example : Generated.noOrphans natAddGen monoidSig = true := rfl

def freeMonoidAB : FreeStruct :=
  { name := "FreeMonoid", generators := ["a", "b"]
    existenceW := "cert-free-exists", uniquenessW := "cert-free-unique" }

example : FreeStruct.ok freeMonoidAB = true := rfl

example : FreeStruct.honest freeMonoidAB = true := rfl

/-- A free structure missing the uniqueness witness is not complete. -/
example : FreeStruct.ok { freeMonoidAB with uniquenessW := "" } = false := rfl

/-! ## Worked example: the integers as an additive group (design.md 004 7.4,
16.2) -/

def intCarrier : Carrier := { name := "Int", univ := .set }

def intAddSym : OpSym :=
  { name := "add", arity := [intCarrier, intCarrier], result := intCarrier
    totality := .totalOp, domainCond := none
    resourceContract := none, provenance := some "spec:004-16.2" }

def intNegSym : OpSym :=
  { name := "neg", arity := [intCarrier], result := intCarrier
    totality := .totalOp, domainCond := none
    resourceContract := none, provenance := some "spec:004-7.4" }

def intAddSig : AlgSig :=
  { carriers := [intCarrier], ops := [intAddSym, intNegSym], rels := [] }

/-- (Z, add, 0, neg) as a `GroupLaws` record: the law witnesses are carried
as certificate references (design.md 004 16.2: Z is built as equivalence
classes of natural pairs, and its group laws are theorem certificates derived
from that construction). -/
def intAddGroup : GroupLaws :=
  { monoid :=
      { carrier := "Int", op := "add", unit := "0"
        assocW := { lawName := "assoc", certificate := "cert-int-assoc" }
        leftIdW := { lawName := "identity_left", certificate := "cert-int-leftid" }
        rightIdW := { lawName := "identity_right", certificate := "cert-int-rightid" } }
    inv := "neg"
    invLeftW := { lawName := "inverse_left", certificate := "cert-int-invleft" }
    invRightW := { lawName := "inverse_right", certificate := "cert-int-invright" } }

example : GroupLaws.ok intAddGroup = true := rfl

/-- Sample-level decision of the group laws of (Z, add, 0) on fixed integers
(the decidable fragment of the law obligations). -/
example : ((1 : Int) + 2) + 3 = (1 : Int) + (2 + 3) := by decide

example : ((0 : Int) + 5) = 5 := by decide

example : ((5 : Int) + 0) = 5 := by decide

example : ((5 : Int) + (-5)) = 0 := by decide

example : ((-5 : Int) + 5) = 0 := by decide

def intAddTheory : AlgTheory :=
  { sig := intAddSig
    laws := [ { name := "assoc", over := intAddSig }
            , { name := "identity_left", over := intAddSig }
            , { name := "identity_right", over := intAddSig }
            , { name := "inverse_left", over := intAddSig }
            , { name := "inverse_right", over := intAddSig } ] }

/-- The witness table of the group record, fed to `AlgStruct`: data-level
consistency of the ladder with the structure records. -/
def intAddStruct : AlgStruct :=
  { name := "IntAdd", theory := intAddTheory, lawWitnesses := intAddGroup.witnesses }

example : AlgStruct.ok intAddStruct = true := rfl

example : AlgStruct.noOrphans intAddStruct = true := rfl

/-- Worked data-level ring record: the integers with add and mul (design.md
004 7.7; multiplication is not claimed commutative). -/
def intRing : RingLaws :=
  { addGroup := intAddGroup
    mulMonoid :=
      { carrier := "Int", op := "mul", unit := "1"
        assocW := { lawName := "mul_assoc", certificate := "cert-int-mulassoc" }
        leftIdW := { lawName := "mul_identity_left", certificate := "cert-int-mullid" }
        rightIdW := { lawName := "mul_identity_right", certificate := "cert-int-mulrid" } }
    addCommW := { lawName := "add_comm", certificate := "cert-int-addcomm" }
    distribLeftW := { lawName := "distrib_left", certificate := "cert-int-distribl" }
    distribRightW := { lawName := "distrib_right", certificate := "cert-int-distribr" } }

example : RingLaws.ok intRing = true := rfl

/-- Worked data-level field record: the rationals, whose multiplicative
inverse is defined only away from zero, with the domain condition explicit
(design.md 004 7.11, 12.2). -/
def ratAddGroup : GroupLaws :=
  { monoid :=
      { carrier := "Rat", op := "add", unit := "0"
        assocW := { lawName := "assoc", certificate := "cert-rat-assoc" }
        leftIdW := { lawName := "identity_left", certificate := "cert-rat-leftid" }
        rightIdW := { lawName := "identity_right", certificate := "cert-rat-rightid" } }
    inv := "neg"
    invLeftW := { lawName := "inverse_left", certificate := "cert-rat-invleft" }
    invRightW := { lawName := "inverse_right", certificate := "cert-rat-invright" } }

def ratField : FieldLaws :=
  { ring :=
      { addGroup := ratAddGroup
        mulMonoid :=
          { carrier := "Rat", op := "mul", unit := "1"
            assocW := { lawName := "mul_assoc", certificate := "cert-rat-mulassoc" }
            leftIdW := { lawName := "mul_identity_left", certificate := "cert-rat-mullid" }
            rightIdW := { lawName := "mul_identity_right", certificate := "cert-rat-mulrid" } }
        addCommW := { lawName := "add_comm", certificate := "cert-rat-addcomm" }
        distribLeftW := { lawName := "distrib_left", certificate := "cert-rat-distribl" }
        distribRightW := { lawName := "distrib_right", certificate := "cert-rat-distribr" } }
    inv := "inv"
    invNonzeroDomain := "a != 0"
    invLeftW := { lawName := "inv_left", certificate := "cert-rat-minvleft" }
    invRightW := { lawName := "inv_right", certificate := "cert-rat-minvright" } }

example : FieldLaws.ok ratField = true := rfl

/-- A field record without the explicit nonzero domain condition is not well
formed (design.md 004 7.11: the language must represent the precondition). -/
example : FieldLaws.ok { ratField with invNonzeroDomain := "" } = false := rfl

end L0
