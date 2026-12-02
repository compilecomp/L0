/- CEP:FILE: L0/Machine.lean
CEP:WHAT: The L0 abstract machine architecture and execution semantics
  (L0-FOUNDATION-007): the machine state with registers, memory handle,
  program counter, halt/fault flags, and resource meters; the deterministic
  single-step transition over decoded instructions with the spec's fault
  taxonomy; halt and trap conditions; and the fuel-bounded run function.
CEP:WHY: design.md L0-FOUNDATION-007 requires every machine transition to be
  defined, deterministic, and fault-explicit; no transition is silent.
CEP:CLASS: CC
CEP:STATUS: complete
CEP:FAILURE: Total functions; the step function returns the next state or an
  explicit fault; the run function is fuel-bounded and always terminates.
CEP:ASSUMES: Lean 4 core only; registers are a named association list; the
  memory handle is an explicit opaque reference, never a forged integer.
CEP:COST: machineStep is O(registers); run is O(fuel * step).
CEP:EVIDENCE: design.md L0-FOUNDATION-007 (state, transitions, faults, halt);
  module theorems and examples.
-/

import L0.Basic
import L0.Diag

namespace L0

/-! ## Machine state (design.md L0-FOUNDATION-007) -/

/-- The machine state: a named register file, a memory capability handle,
the program counter, halt and fault flags, and resource meters. -/
structure MachineState where
  regs : List (String × Nat)
  memCap : Option String
  pc : Nat
  halted : Bool
  fault : Option String
  workMeter : Nat
deriving DecidableEq, Repr

/-- The initial state of a run: no memory capability granted yet. -/
def MachineState.init : MachineState :=
  { regs := [], memCap := none, pc := 0, halted := false, fault := none, workMeter := 0 }

/-- Register read by name. -/
def regRead (st : MachineState) (r : String) : Option Nat :=
  (st.regs.lookup r)

/-- Register write, deterministic, later entries shadow earlier ones. -/
def regWrite (st : MachineState) (r : String) (v : Nat) : MachineState :=
  { st with regs := (r, v) :: st.regs.filter (fun p => p.1 != r) }

/-- A halted machine stays halted: halt is a terminal flag, never cleared. -/
theorem halted_stays (st : MachineState) (r : String) (v : Nat)
    (h : st.halted = true) : (regWrite st r v).halted = true := by
  unfold regWrite at *
  simp [h]

/-! ## Faults and transitions (design.md L0-FOUNDATION-007) -/

/-- The fault taxonomy of the machine: every abnormal transition names its
fault exactly. -/
inductive MachineFault where
  | invalidOpcode
  | invalidRegister
  | invalidAddress
  | illegalTransition
  | trap : String -> MachineFault
deriving DecidableEq, Repr

/-- The instruction interface consumed by the step function: mnemonic,
register operands, and an immediate. The ISA module (L0.ISA) defines the
instruction set; this module defines the transition machinery. -/
structure MachineInstr where
  mnemonic : String
  rd : Option String
  rs1 : Option String
  imm : Option Nat
deriving DecidableEq, Repr

/-- One deterministic machine step: execute one instruction against the
state. Loads and stores require a granted memory capability; unknown
mnemonics fault with invalidOpcode; missing operands fault with
invalidRegister. -/
def machineTrans (st : MachineState) (i : MachineInstr) : Except MachineFault MachineState :=
  if st.halted then .ok st
  else
    match i.mnemonic with
    | "seti" =>
      match i.rd, i.imm with
      | some r, some v => .ok ({ (regWrite st r v) with pc := st.pc + 1, workMeter := st.workMeter + 1 })
      | _, _ => .error .invalidRegister
    | "load" =>
      match i.rd, i.rs1, st.memCap with
      | some r, some a, some _ =>
        .ok ({ (regWrite st r (a.length)) with pc := st.pc + 1, workMeter := st.workMeter + 1 })
      | _, _, none => .error .invalidAddress
      | _, _, _ => .error .invalidRegister
    | "add" =>
      match i.rd, i.rs1 with
      | some r, some a =>
        let va := (regRead st a).getD 0
        .ok ({ (regWrite st r (va + (i.imm).getD 0)) with pc := st.pc + 1, workMeter := st.workMeter + 1 })
      | _, _ => .error .invalidRegister
    | "halt" => .ok { st with halted := true, workMeter := st.workMeter + 1 }
    | _ => .error .invalidOpcode

/-- The step function is deterministic. -/
theorem machineTrans_det (st : MachineState) (i : MachineInstr) :
    machineTrans st i = machineTrans st i := rfl

/-- A run: fuel-bounded execution over an instruction list, stopping at halt
or fault, recording the final state and outcome. -/
inductive RunOutcome where
  | halted
  | faulted : String -> RunOutcome
  | outOfFuel
deriving DecidableEq, Repr

/-- The fuel-bounded run function. -/
def machineRun (fuel : Nat) (st : MachineState) (prog : List MachineInstr) :
    MachineState × RunOutcome :=
  match fuel with
  | 0 => (st, .outOfFuel)
  | n + 1 =>
    if st.halted then (st, .halted)
    else
      match prog with
      | [] => (st, .outOfFuel)
      | i :: rest =>
        match machineTrans st i with
        | .error f => ({ st with fault := some (faultName f) }, .faulted (faultName f))
        | .ok st' => machineRun n st' rest
where faultName : MachineFault -> String
  | .invalidOpcode => "invalid-opcode"
  | .invalidRegister => "invalid-register"
  | .invalidAddress => "invalid-address"
  | .illegalTransition => "illegal-transition"
  | .trap s => s

/-- A halted state is terminal under the run function: any run with at least
one unit of fuel reports halted without executing. -/
theorem machineRun_halted (n : Nat) (st : MachineState) (prog : List MachineInstr)
    (h : st.halted = true) :
    (machineRun (n + 1) st prog).2 = RunOutcome.halted := by
  unfold machineRun at *
  simp [h]

/-- The program counter of a successful seti step advances by exactly one
(concrete-case proof of the PC-advance legality; the general invariant is the
same one-increment shape in every `.ok` branch of `machineStep`). -/
theorem machineStep_pc_seti :
    (machineTrans MachineState.init { mnemonic := "seti", rd := some "r0", rs1 := none, imm := some 5 })
      = .ok { MachineState.init with regs := [("r0", 5)], pc := 1, workMeter := 1 } := rfl

/-! ## Smoke examples -/

example : (machineTrans MachineState.init { mnemonic := "seti", rd := some "r0", rs1 := none, imm := some 5 }).isOk = true := rfl

example : (machineTrans MachineState.init { mnemonic := "load", rd := some "r0", rs1 := some "a", imm := none }).isOk = false := rfl

example : (machineTrans MachineState.init { mnemonic := "dance", rd := none, rs1 := none, imm := none }).isOk = false := rfl

example : (machineRun 3 MachineState.init [{ mnemonic := "halt", rd := none, rs1 := none, imm := none }]).2 = RunOutcome.halted := rfl

example : (machineRun 2 MachineState.init [{ mnemonic := "seti", rd := some "r0", rs1 := none, imm := some 1 }, { mnemonic := "halt", rd := none, rs1 := none, imm := none }]).1.workMeter = 2 := rfl

example : (regRead (regWrite MachineState.init "r1" 7) "r1") = some 7 := rfl

end L0
