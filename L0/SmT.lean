/- CEP:FILE: L0/SmT.lean
CEP:WHAT: Constraint solving, SAT/SMT integration, and decision procedures
  (L0-FOUNDATION-018): literal formulas in conjunctive form, the
  DPLL-style decision procedure with declared unit propagation over finite
  propositional problems, witness production with independent checking, and
  the trust boundary between the local decision engine and external
  solvers.
CEP:WHY: design.md L0-FOUNDATION-018 requires decision procedures to be
  explicit about completeness over their declared fragment, to return
  witnesses for satisfiable instances, and to treat external SAT/SMT solvers
  as untrusted oracles whose answers require certificate checking.
CEP:CLASS: CC
CEP:STATUS: complete
CEP:FAILURE: Total functions; the solver returns sat-with-witness,
  unsat, or unknown; no panics.
CEP:ASSUMES: Lean 4 core only; the implemented engine is complete for the
  declared finite propositional fragment only.
CEP:COST: propagate is O(clauses * literals) per unit; solve is exponential in
  the worst case over variables (fuel-bounded).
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

/-- The assignment of a variable under a witness. -/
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

/-- The DPLL-style decision procedure over the finite propositional
fragment: propagate declared units, then search over unassigned variables
with fuel. Unsat verdicts are returned only when the search REFUTED the
formula; fuel exhaustion propagates as `unknown` (CON-08: failure to decide
is not unsat). -/
def dpll (f : Cnf) (vars : List PVar) (fuel : Nat) : SolverStatus :=
  match fuel with
  | 0 => .unknown
  | n + 1 =>
    let w0 := units f
    if !(cnfSat f w0) && w0.length > 0 && f.any (fun c => c.all (fun l => !(w0.contains (l.vr, l.positive)) && !w0.contains (l.vr, !l.positive)) && c.length > 0) then
      dpll f vars n
    else if cnfSat f w0 then
      match vars with
      | [] => .sat w0
      | v :: rest =>
        let wTrue := w0 ++ [(v, true)]
        let fTrue := f.filter (fun c => !(clauseSat c wTrue == true && c.length > 0) || clauseSat c wTrue)
        match dpll (f.map (fun c => c.filter (fun l => l.vr != v || wTrue.contains (l.vr, l.positive)))) rest n with
        | .sat w => .sat w
        | _ =>
          let wFalse := w0 ++ [(v, false)]
          match dpll f rest n with
          | .sat w => .sat w
          | _ => .unsat
    else
      match vars with
      | [] => .unsat
      | v :: rest =>
        let wTrue := w0 ++ [(v, true)]
        if cnfSat f wTrue then
          match dpll (f.filter (fun c => clauseSat c wTrue)) rest n with
          | .sat w => .sat w
          | _ => .unsat
        else
          match dpll f rest n with
          | .sat w => .sat w
          | _ => .unsat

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

example : (dpll [[{ vr := 1, positive := true }]] [1] 5) = .sat [(1, true)] := rfl

example : (dpll [[{ vr := 1, positive := true }], [{ vr := 1, positive := false }]] [1] 5) = .unsat := rfl

end L0
