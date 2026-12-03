# ProgSem

## Abstract

Program semantics, operational semantics, and formal execution models: the small-step operational semantics of an imperative core over explicit stores, deterministic big-step evaluation of arithmetic and boolean expressions, fuel-bounded execution to a terminal configuration whose outcome distinguishes terminated, stuck, and outOfFuel, and the store contract. A timeout or finite prefix is never reported as proof of termination (PROG-INV-010). The module formalizes design.md L0-FOUNDATION-024. Inputs are the declared data described below; outputs are the deterministic checkers, classifications, and theorems listed, all total functions over Lean 4 core types.

## Formal Definitions

```lean
abbrev Store : Type := List (String × Nat)

inductive AExp where
  | const : Nat -> AExp
  | var : String -> AExp
  | plus : AExp -> AExp -> AExp

def evalA (st : Store) : AExp -> Nat

inductive BExp where
  | trueB
  | eqB : AExp -> AExp -> BExp
  | ltB : AExp -> AExp -> BExp
  | notB : BExp -> BExp

def evalB (st : Store) : BExp -> Bool

inductive Cmd where
  | skip
  | assign : String -> AExp -> Cmd
  | seq : Cmd -> Cmd -> Cmd
  | ite : BExp -> Cmd -> Cmd -> Cmd
  | while : BExp -> Cmd -> Cmd

structure Conf where
  cmd : Cmd
  store : Store

def Cmd.size : Cmd -> Nat

def smallStep (fuel : Nat) (c : Conf) : Option Conf

inductive ProgSem.RunOutcome where
  | terminated
  | stuck
  | outOfFuel

def runToSkip (fuel : Nat) (c : Conf) : Conf × ProgSem.RunOutcome

def storeWellTyped (_st : Store) : Bool
```

- `Store` is an association list `List (String × Nat)`: variable name to natural-number value.
- `AExp` ranges over constants (`Nat`), variables (`String`), and addition; `evalA : Store -> AExp -> Nat` is the deterministic big-step evaluator (unbound variables read as 0).
- `BExp` ranges over truth, equality, less-than, and negation; `evalB : Store -> BExp -> Bool`.
- `Cmd` covers skip, assign, seq, ite, while; `Conf` pairs a `Cmd` with its `Store`.
- `Cmd.size : Cmd -> Nat` is the well-founded measure of the step function.
- `smallStep : Nat -> Conf -> Option Conf` returns the next configuration, or `none` when the command is `skip` (terminal) or the step-internal fuel is exhausted.
- `ProgSem.RunOutcome` has exactly three constructors: `terminated`, `stuck`, `outOfFuel`; the three outcomes have different formal meanings and are never conflated.
- `runToSkip : Nat -> Conf -> Conf × ProgSem.RunOutcome` returns the final configuration together with the outcome; it is not a Bool and does not report termination on timeout.
- `storeWellTyped : Store -> Bool` records the store-typing contract (Nat is the only value type; the check is total and constant).

## Algorithm

1. `evalA`/`evalB` recursively evaluate expressions against the store; both are O(expression).
2. `smallStep` dispatches on the command: assignment updates the store (shadowing the previous binding), seq splices the second command after the first step of the first, ite selects a branch under `evalB`, while unrolls to `seq body (.while b body)` or exits to `skip`. Each step is O(store) under an explicit internal fuel bound.
3. `runToSkip` iterates `smallStep` under its fuel budget: the outcome is `terminated` iff the command reached `skip`; `stuck` iff the step function returned no next configuration while the command was NOT `skip`; `outOfFuel` iff the budget was exhausted before reaching `skip`. A zero-fuel run reports `outOfFuel` without any termination claim, even for an already-terminal configuration; a step call with no remaining fuel is budget exhaustion, not a stuck diagnosis.
4. `runToSkip` is O(fuel).

## Invariants

1. Evaluation of expressions is deterministic (evalA_det).
2. The small-step semantics is deterministic (smallStep_det).
3. An assignment executes to skip in bounded steps with the store updated (assign_one_step, assign_terminates).
4. Every effect is recorded in the state transition; no effect is silent.
5. skip is the only terminal configuration; the run outcome separates termination, stuck execution, and fuel exhaustion (design.md 24 §11.1, PROG-INV-005/PROG-INV-010): a zero-fuel run is outOfFuel, never terminated, and a diverging loop reports outOfFuel for any fuel.

## Integration Points

Depends on: L0.Basic, L0.Diag. Depended on by: the root module L0.lean (re-exported; no other L0 module imports ProgSem directly).

Cross-module signatures:

- `L0.smallStep (fuel : Nat) (c : Conf) : Option Conf` — one deterministic step.
- `L0.runToSkip (fuel : Nat) (c : Conf) : Conf × ProgSem.RunOutcome` — fuel-bounded run with honest outcome reporting.
- `L0.evalA (st : Store) : AExp -> Nat` and `L0.evalB (st : Store) : BExp -> Bool` — expression evaluators.
- `L0.storeWellTyped (_st : Store) : Bool` — the store contract check.

## Known Limitations

- The core covers assignment, sequencing, conditional, and while; procedure calls, exceptions, and effects are future specifications.
- The store maps variables to natural numbers only; the value-type lattice is future work.
- The `stuck` outcome is currently reachable only through nested step-internal fuel exhaustion (the outer run still has budget while the nested command cannot step); the core has no other stuck state.
