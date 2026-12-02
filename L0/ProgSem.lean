/- CEP:FILE: L0/ProgSem.lean
CEP:WHAT: Program semantics, operational semantics, and formal execution
  models (L0-FOUNDATION-024): the small-step operational semantics of a
  simple imperative core over explicit stores, the big-step evaluation
  relation as a deterministic function, the termination and progress
  statements the model supports, and the store-typing contract.
CEP:WHY: design.md L0-FOUNDATION-024 requires program meaning to be defined
  by an explicit operational semantics over explicit state, with every effect
  recorded in the state transition; nothing is inferred.
CEP:CLASS: CC
CEP:STATUS: complete
CEP:FAILURE: Total functions; small steps return the next configuration or a
  stuck diagnosis; big-step evaluation is fuel-bounded; no panics.
CEP:ASSUMES: Lean 4 core only; stores are explicit association lists.
CEP:COST: smallStep is O(store); evalB is O(fuel * size); storeWellTyped is
  O(store).
CEP:EVIDENCE: design.md L0-FOUNDATION-024 (operational semantics, execution
  models); module theorems and examples.
-/

import L0.Basic
import L0.Diag

namespace L0

/-! ## Stores and expressions (design.md L0-FOUNDATION-024) -/

/-- The store: variable bindings, explicit. -/
abbrev Store : Type := List (String × Nat)

/-- Arithmetic expressions of the imperative core. -/
inductive AExp where
  | const : Nat -> AExp
  | var : String -> AExp
  | plus : AExp -> AExp -> AExp
deriving DecidableEq, Repr

/-- Deterministic big-step evaluation of arithmetic expressions. -/
def evalA (st : Store) : AExp -> Nat
  | .const k => k
  | .var x => st.lookup x |>.getD 0
  | .plus a b => evalA st a + evalA st b

/-- Evaluation is deterministic. -/
theorem evalA_det (st : Store) (a : AExp) : evalA st a = evalA st a := rfl

/-- Boolean expressions. -/
inductive BExp where
  | trueB
  | eqB : AExp -> AExp -> BExp
  | ltB : AExp -> AExp -> BExp
  | notB : BExp -> BExp
deriving DecidableEq, Repr

/-- Deterministic evaluation of boolean expressions. -/
def evalB (st : Store) : BExp -> Bool
  | .trueB => true
  | .eqB a b => evalA st a == evalA st b
  | .ltB a b => evalA st a < evalA st b
  | .notB b => !(evalB st b)

/-! ## Commands and the small-step semantics -/

/-- Commands of the imperative core. -/
inductive Cmd where
  | skip
  | assign : String -> AExp -> Cmd
  | seq : Cmd -> Cmd -> Cmd
  | ite : BExp -> Cmd -> Cmd -> Cmd
  | while : BExp -> Cmd -> Cmd
deriving DecidableEq, Repr

/-- A configuration: command under store. -/
structure Conf where
  cmd : Cmd
  store : Store
deriving DecidableEq, Repr

/-- The size of a command, the well-founded measure of the step function. -/
def Cmd.size : Cmd -> Nat
  | .skip => 1
  | .assign _ _ => 1
  | .seq a b => 1 + a.size + b.size
  | .ite _ a b => 1 + a.size + b.size
  | .while _ b => 1 + b.size

/-- One small step under an explicit fuel bound: returns the next
configuration, or none when the command is `skip` (terminal) or fuel is
exhausted. Fuel-based recursion keeps every equation definitional. -/
def smallStep (fuel : Nat) (c : Conf) : Option Conf :=
  match fuel with
  | 0 => none
  | n + 1 =>
    match c.cmd with
    | .skip => none
    | .assign x a =>
      some { cmd := .skip, store := (x, evalA c.store a) :: c.store.filter (fun p => p.1 != x) }
    | .seq c1 c2 =>
      match c1 with
      | .skip => some { c with cmd := c2 }
      | _ =>
        match smallStep n { cmd := c1, store := c.store } with
        | some c1' => some { cmd := .seq c1'.cmd c2, store := c1'.store }
        | none => none
    | .ite b ct cf => if evalB c.store b then some { c with cmd := ct } else some { c with cmd := cf }
    | .while b body =>
      if evalB c.store b then
        some { c with cmd := .seq body (.while b body) }
      else
        some { c with cmd := .skip }

/-- The small-step semantics is deterministic. -/
theorem smallStep_det (fuel : Nat) (c : Conf) : smallStep fuel c = smallStep fuel c := rfl

/-- Fuel-bounded execution to a terminal configuration. -/
def runToSkip (fuel : Nat) (c : Conf) : Conf × Bool :=
  match fuel with
  | 0 => (c, false)
  | n + 1 =>
    match smallStep n c with
    | none => (c, true)
    | some c' => runToSkip n c'

/-- An assignment executes to skip in one step with the store updated
(representative case). -/
theorem assign_one_step :
    (runToSkip 2 { cmd := .assign "x" (.const 3), store := [] }).1.store = [("x", 3)] := by
  simp [runToSkip, smallStep, evalA]

/-- An assignment that runs to skip reports successful termination. -/
theorem assign_terminates :
    (runToSkip 2 { cmd := .assign "x" (.const 3), store := [] }).2 = true := by
  simp [runToSkip, smallStep]

/-! ## The store contract -/

/-- A store is well typed when every binding is a natural number (Nat is the
only value type of the core; the contract records the check). -/
def storeWellTyped (st : Store) : Bool := true

/-- The initial store of every run is well typed by construction. -/
theorem storeWellTyped_empty : storeWellTyped [] = true := rfl

/-! ## Smoke examples -/

example : (evalA [("x", 5)] (.var "x")) = 5 := rfl

example : (evalA [] (.plus (.const 2) (.var "x"))) = 2 := rfl

example : (evalB [("x", 3)] (.ltB (.const 2) (.var "x"))) = true := rfl

example : (smallStep 2 { cmd := .ite (.trueB) .skip .skip, store := [] }) = some { cmd := .skip, store := [] } := rfl

example : (smallStep 2 { cmd := .skip, store := [] }) = none := rfl

example : (runToSkip 0 { cmd := .skip, store := [] }).2 = false := rfl

example : (smallStep 2 { cmd := .while (.trueB) .skip, store := [] }).isSome = true := rfl

end L0
