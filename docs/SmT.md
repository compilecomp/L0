# SmT

## Abstract

Constraint solving, SAT/SMT integration, and decision procedures: literal formulas in conjunctive form, the DPLL-style decision procedure with declared unit propagation and a threaded partial assignment over finite propositional problems, witness production with independent witness checking, and the trust boundary between the local decision engine and external solvers. A `sat` verdict carries a witness that satisfies the formula under the evaluator; fuel exhaustion is reported as `unknown`, never as `unsat`. The module formalizes design.md L0-FOUNDATION-018. Inputs are the declared data described below; outputs are the deterministic checkers, classifications, and theorems listed, all total functions over Lean 4 core types.

## Formal Definitions

```lean
abbrev PVar : Type := Nat

structure Literal where
  vr : PVar
  positive : Bool

def Literal.complement (l : Literal) : Literal

def Clause : Type := List Literal
def Cnf : Type := List Clause

def litValue (l : Literal) (w : List (PVar × Bool)) : Bool
def clauseSat (c : Clause) (w : List (PVar × Bool)) : Bool
def cnfSat (f : Cnf) (w : List (PVar × Bool)) : Bool
def units (f : Cnf) : List (PVar × Bool)

inductive SolverStatus where
  | sat : List (PVar × Bool) -> SolverStatus
  | unsat
  | unknown

def dpllSearch (f : Cnf) (vars : List PVar) (w : List (PVar × Bool))
    (fuel : Nat) : SolverStatus

def dpll (f : Cnf) (vars : List PVar) (fuel : Nat) : SolverStatus

def checkWitness (f : Cnf) (w : List (PVar × Bool)) : Bool

structure ExternalAnswer where
  solverName : String
  claimedSat : Bool
  witness : List (PVar × Bool)

def ExternalAnswer.admissible (a : ExternalAnswer) (f : Cnf) : Bool
```

- `PVar` is a propositional variable index (`Nat`).
- `Literal` is a variable or its negation: `vr` ranges over declared variable indices, `positive` over `Bool`.
- `Clause` is a disjunction of literals; the empty clause evaluates to false. `Cnf` is a conjunction of clauses.
- `litValue` maps `Literal × List (PVar × Bool)` to `Bool`; a variable absent from the witness evaluates to `false`, which makes every partial assignment a total evaluator input.
- `clauseSat`/`cnfSat` map their formula and a witness to `Bool`: some literal true per clause; every clause true per formula.
- `units` extracts the `(PVar × Bool)` bindings contributed by unit clauses of `f`.
- `SolverStatus.sat` carries the witness `List (PVar × Bool)`; `unsat` and `unknown` carry no data.
- `dpllSearch` has domain `Cnf × List PVar × List (PVar × Bool) × Nat` and range `SolverStatus`; it threads the partial assignment through the recursion and does not re-branch variables already bound in `w`.
- `dpll` is `dpllSearch f vars (units f) fuel`.
- `checkWitness` is `cnfSat`: domain `Cnf × List (PVar × Bool)`, range `Bool`.
- `ExternalAnswer.admissible` maps `ExternalAnswer × Cnf` to `Bool`; it is true only for claimed-sat answers whose witness satisfies the formula.

## Algorithm

1. Seed the partial assignment with `units f` (unit propagation over the declared formula).
2. `dpllSearch` branches over the declared variable list with fuel: at each node the current assignment is checked by the evaluator (`cnfSat f w`); a satisfying node returns `.sat w` with the threaded assignment as witness.
3. A variable already bound in `w` is not re-branched; otherwise the search tries `v := true`, then `v := false`, propagating `unknown` from an exhausted subtree.
4. `unsat` is concluded only at the empty variable list, i.e. after every assignment over the declared variables consistent with the propagated unit bindings has been refuted by evaluation.
5. Fuel exhaustion (`fuel = 0`) returns `.unknown` at every level; an exhausted subtree never reports `unsat` (CON-08).
6. External answers pass through `ExternalAnswer.admissible`: claimed-sat is accepted only when `checkWitness` confirms the witness; claimed-unsat is recorded as an unverified claim.

`units` is O(clauses); the branching search is exponential in the worst case over variables and O(fuel * formula) along each path; witness checking is O(formula). The shipped examples pin the behavior classes: a unit-decided formula returns a checked witness; the formula `(x1 ∨ x2) ∧ (¬x1 ∨ x2) ∧ (¬x1 ∨ ¬x2)` is SATISFIABLE with witness `x1 := false, x2 := true`; the formula `(x1 ∨ x2) ∧ (¬x1) ∧ (¬x2)` is genuinely unsatisfiable (both variables pinned by unit clauses, evaluation false, no witness); fuel 0 and fuel 1 on a two-variable formula report `unknown`.

## Invariants

1. The solver is deterministic (dpll_det).
2. Fuel exhaustion propagates as unknown, never as unsat (CON-08); unsat verdicts require the search to have enumerated and refuted the assignments over the declared variables consistent with the propagated unit bindings, so an unsat verdict carries no witness.
3. A sat verdict is sound: the carried witness satisfies the formula under the evaluator (`cnfSat`), and the returned assignment checks independently (checkWitness).
4. Returned witnesses are checked independently: an admissible claimed-sat answer requires a witness that satisfies the formula (checkWitness, ExternalAnswer_rejects_bad_witness).
5. Claimed-unsat external answers are never silently trusted at this boundary (ExternalAnswer_unsat_not_trusted); their certificates are the kernel layer's obligation.
6. The complement literal evaluates to the negation of the literal for assigned variables (litValue_complement_assigned).

## Integration Points

Depends on: L0.Basic, L0.Diag. Depended on by: the root module L0.lean (re-exported; no other L0 module imports SmT directly).

Cross-module signatures:

- `L0.dpll (f : Cnf) (vars : List PVar) (fuel : Nat) : SolverStatus` — the decision procedure entry point.
- `L0.checkWitness (f : Cnf) (w : List (PVar × Bool)) : Bool` — the independent witness checker for the untrusted-oracle contract.
- `L0.ExternalAnswer.admissible (a : ExternalAnswer) (f : Cnf) : Bool` — the external-solver admissibility gate.
- `L0.cnfSat (f : Cnf) (w : List (PVar × Bool)) : Bool` — the evaluator consumed by witness checking.

## Known Limitations

- The implemented engine covers the finite propositional fragment; theory combination, quantifiers, learned clauses, and pure-literal elimination are future work.
- Completeness holds only within the declared fuel bound: exhausted fuel is reported as unknown, so a formula may be satisfiable yet reported `unknown` when the budget is too small.
- Unsat-certificate checking (resolution/LRAT) is not implemented: claimed-unsat answers are recorded as unverified evidence references for the kernel layer.
- External solvers are untrusted oracles: their answers require certificate checking at this boundary.
