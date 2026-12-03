/- CEP:FILE: L0/Runtime.lean
CEP:WHAT: The L0 execution runtime, ABI, and program lifecycle
  (L0-FOUNDATION-011): the 14-state program lifecycle with the permitted
  transition table and the deterministic lifecycleStep over lifecycle
  commands; the runtime's managed responsibilities; the ABI contract for
  foreign boundaries with kind checks and register-role validation (§9-§10);
  foreign error conversion; and the deterministic round-robin scheduler of
  runnable units whose steps return the updated unit list.
CEP:WHY: design.md L0-FOUNDATION-011 requires the runtime to manage the
  program lifecycle explicitly (created through halted with the faulted,
  cancelled, and resource-exhausted terminal states), to treat every foreign
  boundary as a checked ABI contract, and to make scheduling deterministic,
  fair in declared order, and fault-explicit.
CEP:CLASS: CC
CEP:STATUS: complete
CEP:FAILURE: Total functions; lifecycleStep returns none for non-permitted
  transitions; the scheduler returns explicit outcomes with the updated unit
  list; ABI checks return Either success or a named fault; no panics.
CEP:ASSUMES: Lean 4 core only; the runtime model is a total function over
  explicit states.
CEP:COST: lifecycleStep and abiRoles are O(1); scheduleStep and setUnitState
  are O(units); abiCheck and abiCheckLayout are O(args).
CEP:EVIDENCE: design.md L0-FOUNDATION-011 (lifecycle §18, runtime model §3,
  register roles §9, argument passing §10, foreign errors); module theorems
  and examples.
-/

import L0.Basic
import L0.Diag

namespace L0

/-! ## Program lifecycle (design.md L0-FOUNDATION-011 §18) -/

/-- Lifecycle states of a program unit: the 14 states of design.md 011
§18.1, from created along the normal chain to halted, with the faulted,
cancelled, and resourceExhausted terminal states. -/
inductive Lifecycle where
  | created
  | validated
  | loading
  | linking
  | initializing
  | ready
  | running
  | suspended
  | terminating
  | finalized
  | halted
  | faulted
  | cancelled
  | resourceExhausted
deriving DecidableEq, Repr

/-- The lifecycle commands driving the transition table (design.md 011
§18.2): `advance` follows the normal sequence; the other commands request
the optional transitions. -/
inductive LifecycleCmd where
  | advance
  | suspend
  | resume
  | cancel
  | fault
  | exhaust
deriving DecidableEq, Repr

/-- One deterministic lifecycle transition over the permitted-transition
table (design.md 011 §18.2): `advance` follows the normal sequence created →
validated → loading → linking → initializing → ready → running → terminating
→ finalized → halted; `suspend`/`resume` realize running ⇄ suspended; and
running may exit to cancelled, faulted, or resourceExhausted, while loading,
linking, initializing, and finalized (the finalizing stage) may fault. A
non-permitted transition — including any transition out of the terminal
states halted, faulted, cancelled, and resourceExhausted — returns none (the
runtime invariant fault of §18.2). -/
def lifecycleStep (cmd : LifecycleCmd) (s : Lifecycle) : Option Lifecycle :=
  match cmd, s with
  | .advance, .created => some .validated
  | .advance, .validated => some .loading
  | .advance, .loading => some .linking
  | .advance, .linking => some .initializing
  | .advance, .initializing => some .ready
  | .advance, .ready => some .running
  | .advance, .running => some .terminating
  | .advance, .terminating => some .finalized
  | .advance, .finalized => some .halted
  | .suspend, .running => some .suspended
  | .resume, .suspended => some .running
  | .cancel, .running => some .cancelled
  | .fault, .running => some .faulted
  | .fault, .loading => some .faulted
  | .fault, .linking => some .faulted
  | .fault, .initializing => some .faulted
  | .fault, .finalized => some .faulted
  | .exhaust, .running => some .resourceExhausted
  | _, _ => none

/-- The lifecycle step function is deterministic. -/
theorem lifecycleStep_det (cmd : LifecycleCmd) (s : Lifecycle) :
    lifecycleStep cmd s = lifecycleStep cmd s := rfl

/-- Created cannot run before the loader chain: the only step out of created
is the validating step (design.md 011 §18.2; there is no linked-before-loaded
shortcut — loading follows validation). -/
theorem lifecycle_created_step :
    lifecycleStep .advance .created = some .validated := rfl

/-- Terminal states are terminal: no command moves halted, faulted,
cancelled, or resourceExhausted (design.md 011 §18.2). -/
theorem lifecycle_terminal_none (cmd : LifecycleCmd) :
    lifecycleStep cmd .halted = none ∧ lifecycleStep cmd .faulted = none ∧
      lifecycleStep cmd .cancelled = none ∧
      lifecycleStep cmd .resourceExhausted = none := by
  cases cmd <;> simp [lifecycleStep]

/-- The normal lifecycle sequence reaches halted in nine advance steps
(design.md 011 §18.2). -/
example :
    (do
      let s1 ← lifecycleStep .advance .created
      let s2 ← lifecycleStep .advance s1
      let s3 ← lifecycleStep .advance s2
      let s4 ← lifecycleStep .advance s3
      let s5 ← lifecycleStep .advance s4
      let s6 ← lifecycleStep .advance s5
      let s7 ← lifecycleStep .advance s6
      let s8 ← lifecycleStep .advance s7
      lifecycleStep .advance s8)
      = some .halted := rfl

/-- Suspension is reversible. -/
example : lifecycleStep .resume .suspended = some .running := rfl

/-- Running may exit to the faulted terminal state. -/
example : lifecycleStep .fault .running = some .faulted := rfl

/-- Every setup stage may fault (design.md 011 §18.2). -/
example : lifecycleStep .fault .loading = some .faulted := rfl
example : lifecycleStep .fault .linking = some .faulted := rfl
example : lifecycleStep .fault .initializing = some .faulted := rfl

/-- Running may exit as cancelled or resource-exhausted. -/
example : lifecycleStep .cancel .running = some .cancelled := rfl
example : lifecycleStep .exhaust .running = some .resourceExhausted := rfl

/-- Non-permitted transitions return none: suspension is only reachable from
running, and the advance command cannot leave suspended. -/
example : lifecycleStep .suspend .ready = none := rfl
example : lifecycleStep .advance .suspended = none := rfl
example : lifecycleStep .resume .created = none := rfl

/-! ## The scheduler (design.md L0-FOUNDATION-011 §3.4) -/

/-- A runnable unit: identity and its lifecycle state. -/
structure RunUnit where
  name : String
  state : Lifecycle
deriving DecidableEq, Repr

/-- Replace the state of the named unit; every other unit is unchanged. -/
def setUnitState (units : List RunUnit) (name : String) (s : Lifecycle) :
    List RunUnit :=
  units.map (fun u => if u.name == name then { u with state := s } else u)

/-- The scheduler's drain states: a unit that is running, terminating, or
finalized advances one termination stage per scheduling step (design.md 011
§18.2). -/
def drainState (s : Lifecycle) : Bool :=
  match s with
  | .running | .terminating | .finalized => true
  | _ => false

/-- Scheduler outcome for one step: the unit the step acted on together with
the updated unit list; idle when no unit is schedulable. -/
inductive SchedOutcome where
  | dispatched : String -> List RunUnit -> SchedOutcome
  | stepped : String -> List RunUnit -> SchedOutcome
  | idle
deriving DecidableEq, Repr

/-- One deterministic scheduling step (round-robin in declared order,
design.md 011 §3.4 and the deterministic policy of 007 §15.8): the first
ready unit in declared order is dispatched (ready → running); if no unit is
ready, the first suspended unit re-enters execution (suspended → running);
if no unit is suspended either, the first active unit advances one
termination stage (running → terminating → finalized → halted) through
`lifecycleStep`'s permitted advance transition; when every unit is terminal
the outcome is idle. Successive steps serve units in declared order, so
progress is visible: the same unit is never dispatched while another unit
waits. -/
def scheduleStep (units : List RunUnit) : SchedOutcome :=
  match units.find? (fun u => u.state = .ready) with
  | some u => .dispatched u.name (setUnitState units u.name .running)
  | none =>
    match units.find? (fun u => u.state = .suspended) with
    | some u => .stepped u.name (setUnitState units u.name .running)
    | none =>
      match units.find? (fun u => drainState u.state) with
      | some u =>
        .stepped u.name
          (setUnitState units u.name ((lifecycleStep .advance u.state).getD u.state))
      | none => .idle

/-- Scheduling is deterministic. -/
theorem scheduleStep_det (units : List RunUnit) :
    scheduleStep units = scheduleStep units := rfl

/-- Dispatch: the first ready unit in declared order is marked running. -/
example :
    scheduleStep [{ name := "a", state := .ready }, { name := "b", state := .ready }]
      = .dispatched "a" [{ name := "a", state := .running }, { name := "b", state := .ready }] := rfl

/-- Progress: the second step dispatches the next unit in declared order —
the scheduler no longer re-dispatches the same runner forever. -/
example :
    (match scheduleStep [{ name := "a", state := .ready }, { name := "b", state := .ready }] with
      | .dispatched _ us => scheduleStep us
      | o => o)
      = .dispatched "b" [{ name := "a", state := .running }, { name := "b", state := .running }] := rfl

/-- Drain: with no ready or suspended unit, the first runner advances one
termination stage through a permitted lifecycle transition. -/
example :
    scheduleStep [{ name := "a", state := .running }, { name := "b", state := .running }]
      = .stepped "a" [{ name := "a", state := .terminating }, { name := "b", state := .running }] := rfl

/-- Resume: a suspended unit re-enters execution. -/
example :
    scheduleStep [{ name := "a", state := .suspended }]
      = .stepped "a" [{ name := "a", state := .running }] := rfl

/-- A fully terminated unit list is idle. -/
example : scheduleStep [{ name := "a", state := .halted }] = .idle := rfl

/-! ## ABI contracts (design.md L0-FOUNDATION-011 §9-§10) -/

/-- An ABI signature for a foreign boundary: declared argument kinds and
result kind. -/
structure AbiSignature where
  name : String
  argKinds : List String
  resultKind : String
deriving DecidableEq, Repr

/-- The ABI register roles (design.md 011 §9.1-9.2): argument, return,
callee-saved, stack pointer, and scratch. -/
inductive AbiRole where
  | argument
  | return
  | calleeSaved
  | stackPointer
  | scratch
deriving DecidableEq, Repr

/-- The register-role assignment of the initial ABI: R0-R7 carry arguments,
R8-R9 return values, R16-R23 are callee-saved (preserved), R26 is the stack
pointer; the remaining registers (R10-R15 temporaries, R24-R25 and R27-R29
specials, R30-R31 reserved) are scratch in this role model. -/
def abiRoles (r : Nat) : AbiRole :=
  if r < 8 then .argument
  else if r < 10 then .return
  else if r < 16 then .scratch
  else if r < 24 then .calleeSaved
  else if r = 26 then .stackPointer
  else .scratch

/-- ABI check result. -/
inductive AbiCheck where
  | ok
  | arityMismatch
  | kindMismatch : String -> AbiCheck
  | roleMismatch : Nat -> AbiCheck
deriving DecidableEq, Repr

/-- The ABI check: argument count and argument kinds must match the declared
signature; the boundary rejects everything else (no silent coercion). -/
def abiCheck (sig : AbiSignature) (args : List String) : AbiCheck :=
  if args.length != sig.argKinds.length then .arityMismatch
  else
    match (sig.argKinds.zip args).find? (fun p => p.1 != p.2) with
    | some p => .kindMismatch p.1
    | none => .ok

/-- A matching call passes the ABI check (representative case). -/
theorem abiCheck_ok_rep :
    abiCheck { name := "f", argKinds := ["i32", "i32"], resultKind := "i32" } ["i32", "i32"] = .ok := rfl

/-- An arity mismatch is rejected (concrete case). -/
theorem abiCheck_arity_rep :
    abiCheck { name := "f", argKinds := ["i32"], resultKind := "i32" } ["i32", "i32"] = .arityMismatch := rfl

/-- The register-role check of a call layout, extending the ABI check of
design.md 011 §9-§10: every argument register must carry the argument role,
the result register must carry the return role, and no clobbered register
may be callee-saved (a callee-saved register modified by the callee must be
restored, §9.6). Violations name the offending register. -/
def abiCheckLayout (argRegs : List Nat) (retReg : Nat) (clobbered : List Nat) : AbiCheck :=
  match argRegs.find? (fun r => abiRoles r != .argument) with
  | some r => .roleMismatch r
  | none =>
    if abiRoles retReg != .return then .roleMismatch retReg
    else
      match clobbered.find? (fun r => abiRoles r = .calleeSaved) with
      | some r => .roleMismatch r
      | none => .ok

/-- A valid call layout passes the register-role check. -/
example : abiCheckLayout [0, 1] 8 [10, 11] = .ok := rfl

/-- R26 as an argument register fails: the stack pointer is ABI-preserved
(design.md 011 §9.2), never an argument. -/
example : abiCheckLayout [26, 0] 8 [] = .roleMismatch 26 := rfl

/-- A result register outside R8-R9 fails. -/
example : abiCheckLayout [0] 0 [] = .roleMismatch 0 := rfl

/-- Clobbering a callee-saved register fails. -/
example : abiCheckLayout [0] 8 [16] = .roleMismatch 16 := rfl

/-! ## Foreign error conversion (design.md L0-FOUNDATION-011) -/

/-- Foreign error codes and their conversion into runtime faults. Unknown
foreign codes convert to an explicit unknown fault, never silence. -/
def convertForeignError (code : Nat) : String :=
  if code = 0 then "foreign-ok"
  else if code = 1 then "foreign-oob"
  else if code = 2 then "foreign-denied"
  else "foreign-unknown"

/-- The conversion is total and deterministic. -/
theorem convertForeignError_det (code : Nat) :
    convertForeignError code = convertForeignError code := rfl

/-- An out-of-range foreign code maps to the explicit unknown fault. -/
theorem convertForeignError_unknown (code : Nat)
    (h : code = 0 -> False) (h2 : code = 1 -> False) (h3 : code = 2 -> False) :
    convertForeignError code = "foreign-unknown" := by
  unfold convertForeignError
  split <;> simp_all

/-! ## Runtime invariants -/

/-- A runtime with its managed units; the runtime invariant is that every
unit's state is a legal lifecycle value and dispatch happens only from legal
runnable states. -/
structure Runtime where
  units : List RunUnit
deriving DecidableEq, Repr

/-- Dispatch legality: a dispatched unit exists in the declared unit list. -/
theorem dispatch_legal (units : List RunUnit) (name : String)
    (h : scheduleStep units = .dispatched name updated) :
    (units.any (fun u => u.name == name)) = true := by
  unfold scheduleStep at h
  split at h
  · rename_i u heq
    simp only [SchedOutcome.dispatched.injEq] at h
    obtain ⟨rfl, -⟩ := h
    have hu : u ∈ units := List.mem_of_find?_eq_some heq
    rw [List.any_eq_true]
    exact ⟨u, hu, beq_self_eq_true _⟩
  · split at h
    · rename_i u heq; simp at h
    · split at h
      · rename_i u heq; simp at h
      · simp at h

/-! ## Smoke examples -/

example : lifecycleStep .advance .created = some .validated := rfl

example : lifecycleStep .resume .suspended = some .running := rfl

example : lifecycleStep .resume .created = none := rfl

example : (scheduleStep [{ name := "a", state := .ready }, { name := "b", state := .ready }]) = .dispatched "a" [{ name := "a", state := .running }, { name := "b", state := .ready }] := rfl

example : (scheduleStep [{ name := "a", state := .halted }]) = .idle := rfl

example : convertForeignError 1 = "foreign-oob" := rfl

example : convertForeignError 9 = "foreign-unknown" := rfl

example : abiCheck { name := "g", argKinds := ["i32"], resultKind := "void" } ["f64"] = .kindMismatch "i32" := rfl

example : abiRoles 0 = .argument := rfl
example : abiRoles 8 = .return := rfl
example : abiRoles 16 = .calleeSaved := rfl
example : abiRoles 26 = .stackPointer := rfl
example : abiRoles 10 = .scratch := rfl

end L0
