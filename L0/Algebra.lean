/- CEP:FILE: L0/Algebra.lean
CEP:WHAT: Algebraic foundations of L0 (L0-FOUNDATION-004 sections 1-9): the
  type universe hierarchy, algebraic signatures, theories as signature plus
  laws, structures with explicit law witnesses, equivalence and order relations
  as witness-carrying records, the distinct equality notions, homomorphisms
  with commutation witnesses, the product/substructure/quotient constructions,
  and partial operations with explicit domain predicates.
CEP:WHY: design.md L0-FOUNDATION-004 requires every algebraic object to have an
  explicit construction, every operation an explicit type, every law an explicit
  proposition with a proven witness, and forbids implicit coercion or
  unverified structure inheritance.
CEP:CLASS: CC
CEP:STATUS: complete
CEP:FAILURE: Total functions; well-formedness is checked by total checkers
  returning Bool or diagnostic lists; no panics.
CEP:ASSUMES: Lean 4 core only; algebraic laws are data (witness references),
  not Lean proofs; the kernel remains the sole proof authority.
CEP:COST: Signature/structure well-formedness checks are O(size of the
  signature); the homomorphism completeness check is O(operations);
  constructions are O(operations).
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

/-- An operation symbol with its arity and result carrier. -/
structure OpSym where
  name : String
  arity : List Carrier
  result : Carrier
deriving DecidableEq, Repr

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

/-- The distinct equality notions of the spec, never silently conflated. -/
inductive EqKind where
  | definitional
  | equivalence
  | semanticCorrespondence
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

def addSym : OpSym := { name := "add", arity := [natCarrier, natCarrier], result := natCarrier }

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

end L0
