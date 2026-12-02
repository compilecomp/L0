# Algebra

## Abstract

Algebraic foundations: the type universe hierarchy, algebraic signatures, theories as signature plus laws, structures with explicit law witnesses, equivalence and order relations as witness-carrying records, the distinct equality notions, homomorphisms with commutation witnesses, the product/quotient constructions, and partial operations with explicit domain predicates. The module formalizes design.md L0-FOUNDATION-004 1-9. Inputs are the declared data described below; outputs are the deterministic checkers, classifications, and theorems listed, all total functions over Lean 4 core types.

## Formal Definitions

- `Univ`
- `Carrier`
- `OpSym`
- `RelSym`
- `AlgSig`
- `AlgLaw`
- `AlgTheory`
- `LawWitness`
- `AlgStruct`
- `EquivRel`
- `OrderRel`
- `EqKind`
- `Homomorphism`
- `Isomorphism`
- `QuotientStruct`
- `PartialOp`

## Algorithm

Structure well-formedness checks every law against the witness table (O(laws * witnesses)); the homomorphism completeness check is O(operations); constructions are O(operations).

## Invariants

1. The witness-completeness checker accepts exactly the structures whose witnesses cover every law (AlgStruct.ok_covers_laws).
2. Witness completeness is monotone under witness extension (Homomorphism.complete_ext).
3. No unverified structure inheritance: claiming a law without a witness fails AlgStruct.ok.
4. The distinct equality notions are never silently conflated (EqKind.compatible).

## Integration Points

**Depends on:** see below.
**Depended on by:** see below.

Depends on: L0.Basic, L0.Diag. Depended on by: L0.Expr, root module.

## Known Limitations

- Law witnesses are certificate references, not Lean proofs; the kernel remains the proof authority (design.md 8.3).
- The quotient construction is represented with well-definedness witnesses; the universal-property proof obligation is not discharged here.
