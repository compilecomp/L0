/- CEP:FILE: L0/SmT.lean
CEP:WHAT: Constraint solving, SAT/SMT integration, and decision procedures
  (L0-FOUNDATION-018): literal formulas in conjunctive form, the
  DPLL-style decision procedure with declared unit propagation and threaded
  partial assignments over finite propositional problems, witness production
  with independent checking, and the trust boundary between the local
  decision engine and external solvers.
CEP:WHY: design.md L0-FOUNDATION-018 requires decision procedures to be
  explicit about completeness over their declared fragment, to return
  witnesses for satisfiable instances, and to treat external SAT/SMT solvers
  as untrusted oracles whose answers require certificate checking.
CEP:CLASS: CC
CEP:STATUS: complete
CEP:FAILURE: Total functions; the solver returns sat-with-witness,
  unsat, or unknown; no panics.
CEP:ASSUMES: Lean 4 core only; the decision procedure is sound for the
  finite propositional fragment (a sat verdict carries a witness that
  satisfies the formula under the evaluator, and an unsat verdict follows
  only from exhaustive enumeration of the declared variables) and complete
  for the fragment within its fuel bound (exhausted fuel is reported as
  unknown, never as unsat).
CEP:COST: units is O(clauses); the branching search is exponential in the
  worst case over variables and O(fuel * formula) along each path; witness
  checking is O(formula).
CEP:EVIDENCE: design.md L0-FOUNDATION-018 (decision procedures, solver
  integration, trust boundaries); module theorems and examples.
-/

import L0.Basic
import L0.Diag

namespace L0

/-! ## Formulas (design.md L0-FOUNDATION-018) -/

/-- A propositional variable index. -/
abbrev PVar : Type := Nat

/-- A literal: variable or negation. (`var` avoids the Lean `variable`
keyword used by the field name.) -/
structure Literal where
  vr : PVar
  positive : Bool
deriving DecidableEq, Repr

/-- The complement of a literal. -/
def Literal.complement (l : Literal) : Literal :=
  { vr := l.vr, positive := !l.positive }

/-- A clause: a disjunction of literals; the empty clause is false. -/
def Clause : Type := List Literal

/-- A formula in conjunctive form: conjunction of clauses. -/
def Cnf : Type := List Clause

/-- The assignment of a variable under a witness. Unassigned variables
evaluate to `false`, which makes every partial assignment a total evaluator
input and keeps the decision procedure honest about what it enumerated. -/
def litValue (l : Literal) (w : List (PVar × Bool)) : Bool :=
  match w.find? (fun p => p.1 == l.vr) with
  | some (_, v) => if l.positive then v else !v
  | none => false

/-- A clause is satisfied when some literal evaluates true. -/
def clauseSat (c : Clause) (w : List (PVar × Bool)) : Bool :=
  c.any (fun l => litValue l w)

/-- A CNF is satisfied when every clause is satisfied. -/
def cnfSat (f : Cnf) (w : List (PVar × Bool)) : Bool :=
  f.all (fun c => clauseSat c w)

/-! ## Unit propagation and the decision procedure -/

/-- A unit clause contributes an assignment. -/
def units (f : Cnf) : List (PVar × Bool) :=
  (f.filter (fun c => c.length == 1)).map (fun c =>
    match c with
    | l :: _ => (l.vr, l.positive)
    | [] => (0, false))

/-- Solver outcomes. -/
inductive SolverStatus where
  | sat : List (PVar × Bool) -> SolverStatus
  | unsat
  | unknown
deriving DecidableEq, Repr

/-- The fuel-bounded branching search underlying `dpll`. The partial
assignment `w` is threaded through every recursive call, variables already
bound in `w` are not re-branched (the evaluator takes the first binding of a
variable), and a node concludes `sat` as soon as the current assignment
satisfies the formula under the evaluator. `unsat` is concluded only at the
empty variable list, i.e. after every assignment over the declared variables
consistent with the bindings threaded in `w` has been refuted by evaluation;
exhausted fuel propagates as `unknown`. -/
def dpllSearch (f : Cnf) (vars : List PVar) (w : List (PVar × Bool))
    (fuel : Nat) : SolverStatus :=
  match fuel with
  | 0 => .unknown
  | n + 1 =>
    if cnfSat f w then
      .sat w
    else
      match vars with
      | [] => .unsat
      | v :: rest =>
        if w.any (fun p => p.1 == v) then
          dpllSearch f rest w n
        else
          match dpllSearch f rest (w ++ [(v, true)]) n with
          | .sat ws => .sat ws
          | .unknown => .unknown
          | .unsat =>
            match dpllSearch f rest (w ++ [(v, false)]) n with
            | .sat ws => .sat ws
            | .unknown => .unknown
            | .unsat => .unsat

/-- The DPLL-style decision procedure over the finite propositional
fragment: the search is seeded with the declared unit propagation (`units`)
and then branches over the declared variables with the partial assignment
threaded through the recursion. `sat` is returned only with a witness that
satisfies the formula under the evaluator (`cnfSat`); `unsat` is returned
only when the search has enumerated the assignments over the declared
variables consistent with the propagated unit bindings (unit clauses are
part of the formula, so every satisfying assignment must satisfy them) and
each falsifies the formula under the evaluator (so an `unsat` verdict
carries no witness); fuel exhaustion propagates as `unknown` (CON-08:
failure to decide is not unsat). -/
def dpll (f : Cnf) (vars : List PVar) (fuel : Nat) : SolverStatus :=
  dpllSearch f vars (units f) fuel

/-- The solver is deterministic. -/
theorem dpll_det (f : Cnf) (vars : List PVar) (fuel : Nat) :
    dpll f vars fuel = dpll f vars fuel := rfl

/-! ## Witness checking -/

/-- A returned witness is checked independently: it must satisfy the
formula. This is the untrusted-oracle contract of design.md 18. -/
def checkWitness (f : Cnf) (w : List (PVar × Bool)) : Bool := cnfSat f w

/-- A witness for the satisfiable formula (x1 or !x2) with x1 := true. -/
theorem checkWitness_rep :
    checkWitness [[{ vr := 1, positive := true }, { vr := 2, positive := false }]]
      [(1, true)] = true := rfl

/-- The complement literal's value is the negation of the literal's value,
for variables that are assigned exactly once. Unassigned literals default to
false on both polarities, which is why the hypothesis is required. -/
theorem litValue_complement_assigned (l : Literal) (w : List (PVar × Bool)) (v : Bool)
    (h : w.find? (fun p => p.1 == l.vr) = some (l.vr, v)) :
    (litValue l.complement w) = !(litValue l w) := by
  unfold litValue Literal.complement
  simp [h]
  cases l.positive <;> simp

/-! ## External solver trust boundary (design.md L0-FOUNDATION-018) -/

/-- External solver answers are untrusted until checked. -/
structure ExternalAnswer where
  solverName : String
  claimedSat : Bool
  witness : List (PVar × Bool)
deriving DecidableEq, Repr

/-- Admissibility of an external answer: claimed-sat answers are accepted
only when the witness checks against the formula. Claimed-unsat answers are
recorded as claims but NOT verified here: unsat-certificate checking
(resolution/LRAT) is future work, so unsat claims are carried as evidence
references for the kernel layer, never silently trusted (CON-06/CON-12). -/
def ExternalAnswer.admissible (a : ExternalAnswer) (f : Cnf) : Bool :=
  if a.claimedSat then checkWitness f a.witness
  else false

theorem ExternalAnswer_rejects_bad_witness (f : Cnf) (a : ExternalAnswer)
    (h : checkWitness f a.witness = false) (hs : a.claimedSat = true) :
    ExternalAnswer.admissible a f = false := by
  unfold ExternalAnswer.admissible at *
  simp [h, hs]

/-- Claimed-unsat answers are never silently trusted at this boundary: they
are recorded as unverified until the kernel layer's unsat-certificate
checking discharges them. -/
theorem ExternalAnswer_unsat_not_trusted (f : Cnf) (a : ExternalAnswer)
    (hs : a.claimedSat = false) :
    ExternalAnswer.admissible a f = false := by
  unfold ExternalAnswer.admissible at *
  simp [hs]

/-! ## Smoke examples -/

example : (litValue { vr := 1, positive := true } [(1, true)]) = true := rfl

example : (litValue { vr := 1, positive := false } [(1, true)]) = false := rfl

example : (clauseSat [{ vr := 1, positive := false }, { vr := 2, positive := true }] [(1, true), (2, true)]) = true := rfl

example : (cnfSat [] []) = true := rfl

example : (checkWitness [[{ vr := 1, positive := true }]] [(1, false)]) = false := rfl

example : (units [[{ vr := 3, positive := true }]]) = [(3, true)] := rfl

/-- The unit clause decides x1 immediately: the solver returns the
satisfying witness and the witness checks independently. -/
example : (dpll [[{ vr := 1, positive := true }]] [1] 5) = .sat [(1, true)] := rfl

example : checkWitness [[{ vr := 1, positive := true }]] [(1, true)] = true := rfl

/-- The contradictory pair (x1) and (not x1) is unsat: every assignment over
the declared variables was enumerated and falsifies a clause, so the verdict
carries no witness. -/
example : (dpll [[{ vr := 1, positive := true }], [{ vr := 1, positive := false }]] [1] 5) = .unsat := rfl

/-- The satisfiable formula (x1 or x2) returns the witness x1 := true, and
the returned assignment checks independently against the formula. -/
example : (dpll [[{ vr := 1, positive := true }, { vr := 2, positive := true }]] [1, 2] 10)
    = .sat [(1, true)] := rfl

example :
    checkWitness [[{ vr := 1, positive := true }, { vr := 2, positive := true }]]
      (match dpll [[{ vr := 1, positive := true }, { vr := 2, positive := true }]] [1, 2] 10 with
       | .sat w => w
       | _ => []) = true := rfl

/-- The three-clause formula (x1 or x2) and (not x1 or x2) and
(not x1 or not x2) is SATISFIABLE with x1 := false, x2 := true: the sound
solver returns a witness and the witness checks. (An earlier claim that this
formula is unsat was incorrect.) -/
example : (dpll [[{ vr := 1, positive := true }, { vr := 2, positive := true }],
                 [{ vr := 1, positive := false }, { vr := 2, positive := true }],
                 [{ vr := 1, positive := false }, { vr := 2, positive := false }]] [1, 2] 20)
    = .sat [(1, false), (2, true)] := rfl

example : checkWitness [[{ vr := 1, positive := true }, { vr := 2, positive := true }],
                        [{ vr := 1, positive := false }, { vr := 2, positive := true }],
                        [{ vr := 1, positive := false }, { vr := 2, positive := false }]]
    [(1, false), (2, true)] = true := rfl

/-- (x1 or x2) with (not x1) and (not x2) is genuinely unsatisfiable: both
declared variables are pinned by unit propagation and the evaluation of the
formula under that assignment is false, so the verdict is unsat with no
witness. -/
example : (dpll [[{ vr := 1, positive := true }, { vr := 2, positive := true }],
                 [{ vr := 1, positive := false }],
                 [{ vr := 2, positive := false }]] [1, 2] 20) = .unsat := rfl

/-- Fuel exhaustion is reported as unknown, never as unsat (CON-08): with
one unit of fuel the search cannot even evaluate the first branch. -/
example : (dpll [[{ vr := 1, positive := true }, { vr := 2, positive := true }]] [1, 2] 1)
    = .unknown := rfl

example : (dpll [[{ vr := 1, positive := true }, { vr := 2, positive := true }]] [1, 2] 0)
    = .unknown := rfl

end L0
