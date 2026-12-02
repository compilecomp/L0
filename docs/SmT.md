# SmT

## Abstract

Constraint solving, SAT/SMT integration, and decision procedures: literal formulas in conjunctive form, the complete DPLL-style decision procedure with declared unit propagation over finite propositional problems, witness production with independent witness checking, and the trust boundary between the local decision engine and external solvers. The module formalizes design.md L0-FOUNDATION-018. Inputs are the declared data described below; outputs are the deterministic checkers, classifications, and theorems listed, all total functions over Lean 4 core types.

## Formal Definitions

- `PVar`
- `Literal`
- `Literal.complement`
- `Clause`
- `Cnf`
- `litValue`
- `clauseSat`
- `cnfSat`
- `units`
- `SolverStatus`
- `dpll`
- `checkWitness`
- `ExternalAnswer`
- `ExternalAnswer.admissible`

## Algorithm

Propagation is O(clauses * literals) per unit; the search is fuel-bounded and exponential in the worst case over variables; witness checking is O(formula).

## Invariants

1. The solver is deterministic (dpll_det).
2. Returned witnesses are checked independently: an admissible claimed-sat answer requires a witness that satisfies the formula (checkWitness, ExternalAnswer_rejects_bad_witness).
3. The complement literal evaluates to the negation of the literal for assigned variables (litValue_complement_assigned).
4. The procedure decides the declared finite propositional fragment within its fuel bound (example-checked sat and unsat cases).

## Integration Points

**Depends on:** see below.
**Depended on by:** see below.

Depends on: L0.Basic, L0.Diag. Depended on by: root module.

## Known Limitations

- The implemented engine covers the finite propositional fragment; theory combination, quantifiers, and learned clauses are future work.
- External solvers are untrusted oracles: their answers require certificate checking at this boundary.
