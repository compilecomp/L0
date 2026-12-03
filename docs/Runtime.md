# Runtime

## Abstract

The execution runtime, ABI, and program lifecycle: the 14-state program lifecycle with the permitted transition table and the deterministic lifecycleStep over lifecycle commands, the runtime's managed responsibilities, the ABI contract for foreign boundaries with kind checks and register-role validation, foreign error conversion, and the deterministic round-robin scheduler of runnable units whose steps return the updated unit list. The module formalizes design.md L0-FOUNDATION-011. Inputs are the declared data described below; outputs are the deterministic checkers, classifications, and theorems listed, all total functions over Lean 4 core types.

## Formal Definitions

```lean
inductive Lifecycle where
  | created | validated | loading | linking | initializing | ready | running
  | suspended | terminating | finalized | halted | faulted | cancelled
  | resourceExhausted

inductive LifecycleCmd where
  | advance | suspend | resume | cancel | fault | exhaust

def lifecycleStep (cmd : LifecycleCmd) (s : Lifecycle) : Option Lifecycle

structure RunUnit where
  name : String
  state : Lifecycle

def setUnitState (units : List RunUnit) (name : String) (s : Lifecycle) :
    List RunUnit

def drainState (s : Lifecycle) : Bool

inductive SchedOutcome where
  | dispatched : String -> List RunUnit -> SchedOutcome
  | stepped : String -> List RunUnit -> SchedOutcome
  | idle

def scheduleStep (units : List RunUnit) : SchedOutcome

structure AbiSignature where
  name : String
  argKinds : List String
  resultKind : String

inductive AbiRole where
  | argument | return | calleeSaved | stackPointer | scratch

def abiRoles (r : Nat) : AbiRole

inductive AbiCheck where
  | ok
  | arityMismatch
  | kindMismatch : String -> AbiCheck
  | roleMismatch : Nat -> AbiCheck

def abiCheck (sig : AbiSignature) (args : List String) : AbiCheck

def abiCheckLayout (argRegs : List Nat) (retReg : Nat) (clobbered : List Nat) : AbiCheck

def convertForeignError (code : Nat) : String

structure Runtime where
  units : List RunUnit
```

- `Lifecycle` enumerates the 14 states of design.md 011 §18.1: the normal chain `created, validated, loading, linking, initializing, ready, running, terminating, finalized, halted` plus the terminal states `faulted`, `cancelled`, `resourceExhausted` (and the reversible `suspended`).
- `LifecycleCmd` is the command alphabet: `advance`, `suspend`, `resume`, `cancel`, `fault`, `exhaust`.
- `lifecycleStep : LifecycleCmd -> Lifecycle -> Option Lifecycle` is one transition over the permitted-transition table; `none` marks a non-permitted transition, including any transition out of a terminal state.
- `RunUnit` pairs `name : String` with `state : Lifecycle`.
- `setUnitState : List RunUnit -> String -> Lifecycle -> List RunUnit` replaces the named unit's state and leaves every other unit unchanged.
- `SchedOutcome` carries the acted-on unit name together with the UPDATED unit list (`dispatched`/`stepped`), or `idle`.
- `AbiSignature` declares `argKinds : List String` and `resultKind : String`.
- `AbiRole` is the register-role classification (argument, return, calleeSaved, stackPointer, scratch); `abiRoles : Nat -> AbiRole` is the initial ABI's register-role assignment (R0-R7 argument, R8-R9 return, R16-R23 callee-saved, R26 stack pointer, the rest scratch).
- `AbiCheck` is `ok`, `arityMismatch`, `kindMismatch : String -> AbiCheck`, or `roleMismatch : Nat -> AbiCheck`.
- `abiCheck : AbiSignature -> List String -> AbiCheck` validates argument count and kinds; `abiCheckLayout : List Nat -> Nat -> List Nat -> AbiCheck` validates a call layout's register roles.
- `convertForeignError : Nat -> String` maps foreign error codes to named faults (0 = foreign-ok, 1 = foreign-oob, 2 = foreign-denied, otherwise foreign-unknown).

## Algorithm

1. `lifecycleStep` is a table lookup over the permitted transitions: `advance` follows the normal sequence created → validated → loading → linking → initializing → ready → running → terminating → finalized → halted; `suspend`/`resume` realize running ⇄ suspended; running may exit to cancelled, faulted, or resourceExhausted; loading, linking, initializing, and finalized may fault. Everything else returns none. O(1).
2. `scheduleStep` scans the unit list in declared order: the first ready unit is dispatched (ready → running); failing that, the first suspended unit re-enters execution; failing that, the first active unit (running, terminating, finalized) advances one termination stage through a permitted `advance` transition; when every unit is terminal the outcome is `idle`. Each outcome carries the updated unit list. O(units).
3. `abiCheck` compares the argument count with the declared arity and then checks each argument kind against the signature; violations return `arityMismatch` or `kindMismatch`, never a silent coercion. O(args).
4. `abiCheckLayout` requires every argument register to carry the argument role, the result register to carry the return role, and no clobbered register to be callee-saved; violations name the offending register. O(args).
5. `convertForeignError` is a total O(1) mapping; unknown codes map to the explicit unknown fault.

## Invariants

1. Created cannot run before the loader chain: the only step out of created is the validating step (lifecycle_created_step); the terminal states halted, faulted, cancelled, and resourceExhausted accept no command (lifecycle_terminal_none), and non-permitted transitions return none.
2. Scheduling is deterministic (scheduleStep_det) and dispatches only declared units (dispatch_legal); the outcome carries the updated unit list.
3. A matching call passes the ABI check and an arity mismatch is rejected (abiCheck_ok_rep, abiCheck_arity_rep); a call layout whose argument, return, or clobbered registers violate their roles is rejected with the offending register named (abiCheckLayout).
4. Unknown foreign codes convert to an explicit unknown fault, never silence (convertForeignError_unknown).

## Integration Points

Depends on: L0.Basic, L0.Diag. Depended on by: the root module L0.lean (re-exported; no other L0 module imports Runtime directly).

Cross-module signatures:

- `L0.lifecycleStep (cmd : LifecycleCmd) (s : Lifecycle) : Option Lifecycle` — the lifecycle transition table.
- `L0.scheduleStep (units : List RunUnit) : SchedOutcome` — one deterministic scheduling step returning the updated units.
- `L0.abiCheck (sig : AbiSignature) (args : List String) : AbiCheck` — the foreign-boundary kind/arity gate.
- `L0.abiCheckLayout (argRegs : List Nat) (retReg : Nat) (clobbered : List Nat) : AbiCheck` — the register-role gate.
- `L0.convertForeignError (code : Nat) : String` — foreign error conversion.

## Known Limitations

- The scheduler is single-threaded round-robin; parallel execution and memory consistency are L0-FOUNDATION-012/013.
- ABI kinds are declared strings; a typed ABI grammar is future work.
- The register-role model covers the initial ABI's assignment only; per-profile role tables are future work.
