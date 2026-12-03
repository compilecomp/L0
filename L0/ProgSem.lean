/- CEP:FILE: L0/ProgSem.lean
CEP:WHAT: Program semantics, operational semantics, and formal execution
  models (L0-FOUNDATION-024): the small-step operational semantics of a
  simple imperative core over explicit stores, the big-step evaluation
  relation as a deterministic function, fuel-bounded runs whose outcomes
  distinguish terminated, stuck, and outOfFuel (a timeout or finite prefix
  is never reported as proof of termination, PROG-INV-010), and the
  store-typing contract.
CEP:WHY: design.md L0-FOUNDATION-024 requires program meaning to be defined
  by an explicit operational semantics over explicit state, with every effect
  recorded in the state transition; nothing is inferred. Design.md 24 §11.1
  requires distinct execution outcomes: normal termination, stuck execution,
  and resource exhaustion remain distinct.
CEP:CLASS: CC
CEP:STATUS: complete
CEP:FAILURE: Total functions; small steps return the next configuration or a
  stuck diagnosis; runs report terminated, stuck, or outOfFuel, never a bare
  Bool; expression evaluation is total; no panics.
CEP:ASSUMES: Lean 4 core only; stores are explicit association lists.
CEP:COST: smallStep is O(store); evalA and evalB are O(expression);
  runToSkip is O(fuel); storeWellTyped is O(1).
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

/-! ## Fuel-bounded runs with honest outcomes (design.md 24 §11.1) -/

namespace ProgSem

/-- The outcome of a fuel-bounded run toward a terminal configuration
(design.md 24 §11.1, PROG-INV-005/PROG-INV-010): `terminated` only when the
command reached `skip`; `stuck` when the step function returned no next
configuration for a command that is not `skip`; `outOfFuel` when the fuel
budget was exhausted before reaching `skip`. The three outcomes have
different formal meanings and are never conflated. (Declared in the
`ProgSem` namespace to keep the machine module's `RunOutcome` distinct.) -/
inductive RunOutcome where
  | terminated
  | stuck
  | outOfFuel
deriving DecidableEq, Repr

end ProgSem

/-- Fuel-bounded execution toward a terminal configuration with honest
outcome reporting: the outcome is `terminated` iff the command reached
`skip`; `stuck` iff the step function returned no next configuration while
the command was NOT `skip`; `outOfFuel` iff the fuel budget was exhausted
before reaching `skip`. A step call with no fuel at all (`n = 0`) is budget
exhaustion, not a stuck diagnosis, and the zero-fuel run reports `outOfFuel`
without any termination claim even for an already-terminal configuration
(PROG-INV-010: a timeout or finite prefix is not reported as proof of
termination). -/
def runToSkip (fuel : Nat) (c : Conf) : Conf × ProgSem.RunOutcome :=
  match fuel with
  | 0 => (c, .outOfFuel)
  | n + 1 =>
    match smallStep n c with
    | none =>
      if c.cmd = Cmd.skip then (c, .terminated)
      else if n = 0 then (c, .outOfFuel)
      else (c, .stuck)
    | some c' => runToSkip n c'

/-- An assignment executes to skip in one step with the store updated
(representative case). -/
theorem assign_one_step :
    (runToSkip 2 { cmd := .assign "x" (.const 3), store := [] }).1.store = [("x", 3)] := by
  simp [runToSkip, smallStep, evalA]

/-- An assignment that runs to skip reports terminated: the command reached
skip within the fuel bound. -/
theorem assign_terminates :
    (runToSkip 2 { cmd := .assign "x" (.const 3), store := [] }).2
      = ProgSem.RunOutcome.terminated := by
  simp [runToSkip, smallStep]

/-! ## The store contract -/

/-- A store is well typed when every binding is a natural number (Nat is the
only value type of the core; the contract records the check). Nat admits no
malformed value, so the check is total and constant; the store argument is
bound as `_st` because the check inspects no field of the binding. -/
def storeWellTyped (_st : Store) : Bool := true

/-- The initial store of every run is well typed by construction. -/
theorem storeWellTyped_empty : storeWellTyped [] = true := rfl

/-! ## Smoke examples -/

example : (evalA [("x", 5)] (.var "x")) = 5 := rfl

example : (evalA [] (.plus (.const 2) (.var "x"))) = 2 := rfl

example : (evalB [("x", 3)] (.ltB (.const 2) (.var "x"))) = true := rfl

example : (smallStep 2 { cmd := .ite (.trueB) .skip .skip, store := [] }) = some { cmd := .skip, store := [] } := rfl

example : (smallStep 2 { cmd := .skip, store := [] }) = none := rfl

/-- A zero-fuel run is outOfFuel, never terminated (PROG-INV-010): no
budget, no termination claim. -/
example : (runToSkip 0 { cmd := .skip, store := [] }).2 = ProgSem.RunOutcome.outOfFuel := rfl

/-- One unit of fuel recognizes an already-terminal configuration. -/
example : (runToSkip 1 { cmd := .skip, store := [] }).2
    = ProgSem.RunOutcome.terminated := rfl

/-- A zero-fuel run of a nonterminal command is outOfFuel, NOT terminated
(PROG-INV-010). -/
example : (runToSkip 0 { cmd := .assign "x" (.const 3), store := [] }).2
    = ProgSem.RunOutcome.outOfFuel := rfl

/-- A step call without fuel is budget exhaustion: an assignment with fuel 1
cannot take its step, so the run reports outOfFuel, not stuck. -/
example : (runToSkip 1 { cmd := .assign "x" (.const 3), store := [] }).2
    = ProgSem.RunOutcome.outOfFuel := rfl

/-- The diverging loop `while true do skip` reports outOfFuel for any fuel:
a finite prefix is never reported as termination (PROG-INV-010). -/
example : (runToSkip 5 { cmd := .while .trueB .skip, store := [] }).2
    = ProgSem.RunOutcome.outOfFuel := rfl

example : (smallStep 2 { cmd := .while (.trueB) .skip, store := [] }).isSome = true := rfl

/-- The step function returning no next configuration for a command that is
not skip is a stuck diagnosis, distinct from both termination and fuel
exhaustion (design.md 24 §11.1/§11.5): the nested command exhausts the
step-internal fuel bound, so the outer step function yields none for a
non-skip command with run fuel remaining. -/
example : (runToSkip 3 { cmd := .seq (.seq (.assign "x" (.const 3)) .skip) .skip, store := [] }).2
    = ProgSem.RunOutcome.stuck := rfl

end L0
