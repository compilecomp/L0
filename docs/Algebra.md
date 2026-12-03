# Algebra

## Abstract

Algebraic foundations: the type universe hierarchy, algebraic signatures whose operation symbols carry totality status, domain conditions, resource contracts, and provenance, theories as signature plus laws, structures with explicit law witnesses, equivalence and order relations as witness-carrying records, the five distinct equality notions, homomorphisms with commutation witnesses, the product/quotient constructions, the substructure/generated/free constructions, partial operations with explicit domain predicates, and the standard structure ladder (monoid, group, ring, field) as law-witnessed data records with a worked (Z, add, 0) example. The module formalizes design.md L0-FOUNDATION-004 1-11. Inputs are the declared data described below; outputs are the deterministic checkers, classifications, and theorems listed, all total functions over Lean 4 core types.

## Formal Definitions

- `Univ` — `inductive Univ | set | struct | theory`: the universe levels; `Carrier` — `structure Carrier where name : String, univ : Univ`.
- `TotalityKind` — `inductive TotalityKind | totalOp | partialOp`: totality status of an operation symbol; partiality is explicit, never silent.
- `OpSym` — `structure OpSym where name : String, arity : List Carrier, result : Carrier, totality : TotalityKind, domainCond : Option String, resourceContract : Option String, provenance : Option String`: an operation symbol with its declared totality, domain condition, resource contract, and provenance. `OpSym.ok (o : OpSym) : Bool` requires a named symbol and, for a partial operation, a declared domain; a partial operation without a domain condition fails well-formedness.
- `AlgSig` — `structure AlgSig where carriers : List Carrier, ops : List OpSym, rels : List RelSym`; `AlgSig.ok (s : AlgSig) : Bool` requires named carriers and relations and every operation symbol to pass `OpSym.ok`, so an ill-formed operation makes the whole signature ill formed.
- `AlgLaw` — `structure AlgLaw where name : String, over : AlgSig`; `AlgTheory` — `structure AlgTheory where sig : AlgSig, laws : List AlgLaw`: a theory is signature plus the law set that governs it.
- `LawWitness` — `structure LawWitness where lawName certificate : String`; `AlgStruct` — `structure AlgStruct where name : String, theory : AlgTheory, lawWitnesses : List LawWitness`; `AlgStruct.ok (s : AlgStruct) : Bool` requires every law of the theory to have a witness with a certificate reference (the no-unverified-inheritance checker); `AlgStruct.noOrphans (s : AlgStruct) : Bool` requires every witness to name a law of the theory.
- `EquivRel` — `structure EquivRel where name : String, over : Carrier, reflexiveW symmetricW transitiveW : String` with `EquivRel.ok : EquivRel → Bool`; `OrderRel` — the reflexive/antisymmetric/transitive dual with `OrderRel.ok : OrderRel → Bool`.
- `EqKind` — `inductive EqKind | definitional | propositional | equivalence | semanticCorrespondence | observational`: the five distinct equality notions (definitional 9.1, propositional 9.2, relation-based equivalence 9.3, semantic correspondence 9.4, observational equivalence 9.5); `EqKind.compatible (a b : EqKind) : Bool` rejects comparison between distinct notions, with no implicit lifting.
- `Homomorphism` — `structure Homomorphism where name source target : String, commutations : List (String × String)` with `Homomorphism.complete (h : Homomorphism) (sig : AlgSig) : Bool` (one commutation witness per operation); `Isomorphism` — forward and inverse homomorphisms plus the inverse witness.
- `Substruct` — `structure Substruct where name ambient carrierSubset : String, closure : List (String × String)` with `Substruct.ok (s : Substruct) (sig : AlgSig) : Bool` (one closure witness per operation) and `Substruct.noOrphans`; the substructure construction of design.md 004 11.1.
- `Generated` — `structure Generated where name ambient : String, generators : List String, closure : List (String × String), representation : GeneratedRepr` with `GeneratedRepr` — `inductive GeneratedRepr | finite | symbolic | potentiallyInfinite` and `Generated.ok (g : Generated) (sig : AlgSig) : Bool`: the generated-structure construction of 11.3 with its declared representation kind.
- `FreeStruct` — `structure FreeStruct where name : String, generators : List String, existenceW uniquenessW : String` with `FreeStruct.ok : FreeStruct → Bool` and `FreeStruct.honest : FreeStruct → Bool` (existence and uniqueness witnessed by distinct certificates): the free structure of 11.4 with the two separate universal-property obligations.
- `MonoidLaws` — `structure MonoidLaws where carrier op unit : String, assocW leftIdW rightIdW : LawWitness` with `MonoidLaws.ok : MonoidLaws → Bool`; `GroupLaws` — a monoid plus the inverse operation and the two inverse-law witnesses, with `GroupLaws.witnesses (g : GroupLaws) : List LawWitness` feeding `AlgStruct`; `RingLaws` — additive abelian group plus multiplicative monoid plus the two distributivity witnesses; `FieldLaws` — a ring plus the multiplicative inverse with the explicit nonzero domain condition `invNonzeroDomain`.
- `PartialOp` — `structure PartialOp where name domainPred body : String` with `PartialOp.ok : PartialOp → Bool`: a partial operation is an explicit domain predicate plus a total function defined on that domain.
- `QuotientStruct` — `structure QuotientStruct where base : AlgStruct, rel : EquivRel, wellDefined : List (String × String)` with `QuotientStruct.ok (q : QuotientStruct) : Bool`; `productStruct (s1 s2 : AlgStruct) (witnesses : List LawWitness) : AlgStruct` with `productStructOk`.

## Algorithm

Signature, structure, and ladder well-formedness checks are O(size of the signature or record); structure well-formedness checks every law against the witness table (O(laws * witnesses)); the homomorphism completeness check is O(operations); the substructure, generated, free, product, and quotient checks are O(operations).

## Invariants

1. The witness-completeness checker accepts exactly the structures whose witnesses cover every law (AlgStruct.ok_covers_laws).
2. Witness completeness is monotone under witness extension (Homomorphism.complete_ext).
3. No unverified structure inheritance: claiming a law without a witness fails AlgStruct.ok.
4. The five distinct equality notions are never silently conflated (EqKind.compatible); distinct notions are incompatible, and each notion is compatible only with itself.
5. A partial operation without a declared domain condition fails operation well-formedness and makes the whole signature ill formed; declaring the domain repairs the record (OpSym.ok, AlgSig.ok, example-checked on `divSymPartial`).
6. Free-structure honesty: existence and uniqueness of the canonical homomorphism are witnessed by distinct certificates; one certificate never silently covers both obligations (FreeStruct.honest).
7. The ladder is data-level consistent: the group witness table feeds an `AlgStruct` that passes `AlgStruct.ok` and `noOrphans` (worked example: (Z, add, 0, neg) with certificate-referenced law witnesses), and a field record without the explicit nonzero domain condition of the multiplicative inverse is not well formed (FieldLaws.ok, example-checked on `ratField`).

## Integration Points

Depends on: L0.Basic, L0.Diag. Depended on by: L0.Expr, root module (L0.lean).

Cross-module API consumed by L0.Expr: `AlgSig` and `OpSym` as the arity-checking data — `SymTerm.arityOk (sig : AlgSig) : SymTerm → Bool` consults `sig.ops.any (fun o => o.name == sym && o.arity.length == args.length)` — together with the module's `EqKind` records. Root-module consumers use the well-formedness checkers `OpSym.ok (o : OpSym) : Bool`, `AlgSig.ok (s : AlgSig) : Bool`, `AlgStruct.ok (s : AlgStruct) : Bool`, `Homomorphism.complete (h : Homomorphism) (sig : AlgSig) : Bool`.

## Known Limitations

- Law witnesses are certificate references, not Lean proofs; the kernel remains the proof authority (design.md 8.3).
- The quotient construction is represented with well-definedness witnesses; the universal-property proof obligation is not discharged here.
