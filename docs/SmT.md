# SmT

## Abstract

Constraint solving, SAT/SMT integration, and decision procedures: literal formulas in conjunctive form, the DPLL-style decision procedure with declared unit propagation over finite propositional problems, witness production with independent witness checking, and the trust boundary between the local decision engine and external solvers. The module formalizes design.md L0-FOUNDATION-018. Inputs are the declared data described below; outputs are the deterministic checkers, classifications, and theorems listed, all total functions over Lean 4 core types.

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
2. Fuel exhaustion propagates as unknown, never as unsat (CON-08); unsat verdicts require the search to have refuted the formula.
3. Returned witnesses are checked independently: an admissible claimed-sat answer requires a witness that satisfies the formula (checkWitness, ExternalAnswer_rejects_bad_witness).
4. Claimed-unsat external answers are never silently trusted at this boundary (ExternalAnswer_unsat_not_trusted); their certificates are the kernel layer's obligation.
5. The complement literal evaluates to the negation of the literal for assigned variables (litValue_complement_assigned).

## Integration Points

Depends on: L0.Basic, L0.Diag. Depended on by: root module.

## Known Limitations

- The implemented engine covers the finite propositional fragment; theory combination, quantifiers, learned clauses, and pure-literal elimination are future work.
- Unsat-certificate checking (resolution/LRAT) is not implemented: claimed-unsat answers are recorded as unverified evidence references for the kernel layer.
- External solvers are untrusted oracles: their answers require certificate checking at this boundary.
