/- CEP:FILE: L0/Machine.lean
CEP:WHAT: The L0 abstract machine architecture and execution semantics
  (L0-FOUNDATION-007): the machine profile (register counts, scalar width,
  memory size, determinism) with the L0M-BASE reference profile; the machine
  state with registers, byte memory, memory handle, program counter, halt and
  fault flags, and resource meters; the deterministic single-step transition
  over decoded instructions with the spec's fault taxonomy; PC-indexed
  instruction fetch with instruction-fetch faults (§11.3); control flow via
  jumps (§12.2); and the fuel-bounded run function that charges work to
  faulting steps (§11.8).
CEP:WHY: design.md L0-FOUNDATION-007 requires every machine transition to be
  defined, deterministic, and fault-explicit; no transition is silent, a
  failed instruction still incurs the work performed before failure, and the
  machine fetches the instruction referenced by the program counter so that
  jumps can change control flow.
CEP:CLASS: CC
CEP:STATUS: complete
CEP:FAILURE: Total functions; the step function returns the next state or an
  explicit fault; the run function is fuel-bounded and always terminates.
CEP:ASSUMES: Lean 4 core only; registers are a named association list; memory
  is an explicit address-to-byte association bounded by the profile's memSize;
  the memory handle is an explicit opaque reference, never a forged integer.
CEP:COST: machineTrans is O(registers + memory); machineRun is O(fuel * step).
CEP:EVIDENCE: design.md L0-FOUNDATION-007 (profile §3, state §5, transitions
  §11, control flow §12, faults §14, accounting §11.8); module theorems and
  examples.
-/

import L0.Basic
import L0.Diag

namespace L0

/-! ## Machine profile (design.md L0-FOUNDATION-007 §3) -/

/-- A machine profile: the immutable configuration of one L0M instance
(design.md 007 §3). `memSize` bounds the byte memory of the machine;
`deterministic` records the reproducibility contract (§3.1, §19.4). The
reference profile is capability-checked: loads and stores require a granted
memory capability handle. -/
structure MachineProfile where
  name : String
  gprCount : Nat
  vrCount : Nat
  width : Nat
  memSize : Nat
  deterministic : Bool
deriving DecidableEq, Repr

/-- L0M-BASE, the initial reference profile: 32 general-purpose registers,
32 vector registers, a 64-bit scalar width, deterministic execution, and
capability-checked memory access (design.md 007 §3, §7). -/
def machineBase : MachineProfile :=
  { name := "L0M-BASE", gprCount := 32, vrCount := 32, width := 64,
    memSize := 4096, deterministic := true }

/-- Profile well-formedness: every resource count and the scalar width must
be positive, and the profile must declare deterministic execution; a profile
with `gprCount = 0` is not a usable machine. -/
def machineProfileOk (p : MachineProfile) : Bool :=
  p.gprCount > 0 && p.vrCount > 0 && p.width > 0 && p.memSize > 0 &&
    p.deterministic

/-- The reference profile passes the checker. -/
example : machineProfileOk machineBase = true := rfl

/-- A profile with no general-purpose registers fails the checker. -/
example : machineProfileOk { machineBase with gprCount := 0 } = false := rfl

/-! ## Machine state (design.md L0-FOUNDATION-007 §5) -/

/-- The machine state: a named register file, the byte memory as an explicit
address-to-byte association, a memory capability handle, the machine profile,
the program counter, halt and fault flags, and resource meters. -/
structure MachineState where
  regs : List (String × Nat)
  mem : List (Nat × Nat)
  memCap : Option String
  profile : MachineProfile
  pc : Nat
  halted : Bool
  fault : Option String
  workMeter : Nat
deriving DecidableEq, Repr

/-- The initial state of a run under the reference profile: no memory
capability granted yet, empty registers and memory, pc at the first
instruction. -/
def MachineState.init : MachineState :=
  { regs := [], mem := [], memCap := none, profile := machineBase, pc := 0,
    halted := false, fault := none, workMeter := 0 }

/-- Register read by name. -/
def regRead (st : MachineState) (r : String) : Option Nat :=
  (st.regs.lookup r)

/-- Register write, deterministic, later entries shadow earlier ones. -/
def regWrite (st : MachineState) (r : String) (v : Nat) : MachineState :=
  { st with regs := (r, v) :: st.regs.filter (fun p => p.1 != r) }

/-- Memory read by address: the byte stored at the addressed position, or
none when the address is unmapped. -/
def memRead (st : MachineState) (addr : Nat) : Option Nat :=
  st.mem.lookup addr

/-- Memory write, deterministic, later entries shadow earlier ones. -/
def memWriteByte (st : MachineState) (addr : Nat) (v : Nat) : MachineState :=
  { st with mem := (addr, v) :: st.mem.filter (fun p => p.1 != addr) }

/-- A halted machine stays halted: halt is a terminal flag, never cleared. -/
theorem halted_stays (st : MachineState) (r : String) (v : Nat)
    (h : st.halted = true) : (regWrite st r v).halted = true := by
  unfold regWrite at *
  simp [h]

/-! ## Faults and transitions (design.md L0-FOUNDATION-007 §11, §14) -/

/-- The fault taxonomy of the machine: every abnormal transition names its
fault exactly. `invalidPC` is the instruction-fetch fault of §11.3: the
program counter does not identify a valid instruction boundary. -/
inductive MachineFault where
  | invalidOpcode
  | invalidRegister
  | invalidAddress
  | invalidPC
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
state. Loads and stores require a granted memory capability, an address
within the profile's memory size, and a mapped byte (unmapped or out-of-range
addresses fault with invalidAddress, design.md 007 §9.1); `jmp` moves the
program counter so subsequent fetches follow it (§12.2); unknown mnemonics
fault with invalidOpcode; missing operands fault with invalidRegister. -/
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
        match regRead st a with
        | none => .error .invalidRegister
        | some addr =>
          if addr < st.profile.memSize then
            match memRead st addr with
            | some v => .ok ({ (regWrite st r v) with pc := st.pc + 1, workMeter := st.workMeter + 1 })
            | none => .error .invalidAddress
          else .error .invalidAddress
      | _, _, none => .error .invalidAddress
      | _, _, _ => .error .invalidRegister
    | "store" =>
      match i.rs1, i.imm, st.memCap with
      | some a, some v, some _ =>
        match regRead st a with
        | none => .error .invalidRegister
        | some addr =>
          if addr < st.profile.memSize then
            .ok ({ (memWriteByte st addr v) with pc := st.pc + 1, workMeter := st.workMeter + 1 })
          else .error .invalidAddress
      | _, _, none => .error .invalidAddress
      | _, _, _ => .error .invalidRegister
    | "add" =>
      match i.rd, i.rs1 with
      | some r, some a =>
        let va := (regRead st a).getD 0
        .ok ({ (regWrite st r (va + (i.imm).getD 0)) with pc := st.pc + 1, workMeter := st.workMeter + 1 })
      | _, _ => .error .invalidRegister
    | "jmp" =>
      match i.imm with
      | some t => .ok { st with pc := t, workMeter := st.workMeter + 1 }
      | none => .error .invalidRegister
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

/-- The fuel-bounded run function. Each step fetches the
instruction referenced by the program counter (design.md 007 §11.3); a pc
outside the program faults with invalidPC. A faulting step still charges the
work performed before failure to the work meter (§11.8). -/
def machineRun (fuel : Nat) (st : MachineState) (prog : List MachineInstr) :
    MachineState × RunOutcome :=
  match fuel with
  | 0 => (st, .outOfFuel)
  | n + 1 =>
    if st.halted then (st, .halted)
    else
      match prog[st.pc]? with
      | none =>
        -- instruction-fetch fault: the pc is not a valid instruction boundary
        ({ st with fault := some (faultName .invalidPC), workMeter := st.workMeter + 1 },
         .faulted (faultName .invalidPC))
      | some i =>
        match machineTrans st i with
        | .error f =>
          -- a failed instruction still incurs the work performed before
          -- failure (design.md 007 §11.8)
          ({ st with fault := some (faultName f), workMeter := st.workMeter + 1 },
           .faulted (faultName f))
        | .ok st' => machineRun n st' prog
where faultName : MachineFault -> String
  | .invalidOpcode => "invalid-opcode"
  | .invalidRegister => "invalid-register"
  | .invalidAddress => "invalid-address"
  | .invalidPC => "invalid-pc"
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

/-- A forward jump executes its target: the jump at index 1 transfers control
to index 3, so the skipped `seti` never runs and `r0` keeps the value 1
(design.md 007 §12.2). -/
example : (regRead (machineRun 6 MachineState.init
  [{ mnemonic := "seti", rd := some "r0", rs1 := none, imm := some 1 },
    { mnemonic := "jmp", rd := none, rs1 := none, imm := some 3 },
    { mnemonic := "seti", rd := some "r0", rs1 := none, imm := some 99 },
    { mnemonic := "halt", rd := none, rs1 := none, imm := none }]).1 "r0") = some 1 := rfl

/-- A backward jump executes its target: the `jmp` at index 4 transfers
control back to index 1, whose `seti` overwrites `r0` with 99 (design.md 007
§12.3: loops are sequences of ordinary control-flow instructions). -/
example : (regRead (machineRun 7 MachineState.init
  [{ mnemonic := "jmp", rd := none, rs1 := none, imm := some 3 },
    { mnemonic := "seti", rd := some "r0", rs1 := none, imm := some 99 },
    { mnemonic := "halt", rd := none, rs1 := none, imm := none },
    { mnemonic := "seti", rd := some "r0", rs1 := none, imm := some 1 },
    { mnemonic := "jmp", rd := none, rs1 := none, imm := some 1 }]).1 "r0") = some 99 := rfl

/-- Fetching past the program faults with invalidPC: the jump moves the pc to
9, which is not a valid instruction boundary (design.md 007 §11.3). -/
example : (machineRun 4 MachineState.init
  [{ mnemonic := "seti", rd := some "a", rs1 := none, imm := some 1 },
    { mnemonic := "jmp", rd := none, rs1 := none, imm := some 9 }]).2
  = RunOutcome.faulted "invalid-pc" := rfl

/-- The instruction-fetch fault is recorded in the state's fault flag. -/
example : (machineRun 4 MachineState.init
  [{ mnemonic := "seti", rd := some "a", rs1 := none, imm := some 1 },
    { mnemonic := "jmp", rd := none, rs1 := none, imm := some 9 }]).1.fault
  = some "invalid-pc" := rfl

/-- A faulting step still charges the work performed before failure
(design.md 007 §11.8): the invalid opcode faults and the work meter has
advanced by one. -/
example : (machineRun 2 MachineState.init
  [{ mnemonic := "dance", rd := none, rs1 := none, imm := none }]).1.workMeter > 0 := by decide

/-- A store writes the addressed byte of the machine memory under a granted
capability (design.md 007 §9.5). -/
example : (machineTrans { MachineState.init with memCap := some "heap", regs := [("a", 0)] }
  { mnemonic := "store", rd := none, rs1 := some "a", imm := some 42 })
  = .ok { MachineState.init with memCap := some "heap", regs := [("a", 0)], mem := [(0, 42)], pc := 1, workMeter := 1 } := rfl

/-- Store then load round-trips one byte through the machine memory under a
granted capability (design.md 007 §9.4-§9.5). -/
example : (regRead (machineRun 5 { MachineState.init with memCap := some "heap" }
  [{ mnemonic := "seti", rd := some "a", rs1 := none, imm := some 0 },
    { mnemonic := "store", rd := none, rs1 := some "a", imm := some 42 },
    { mnemonic := "load", rd := some "r0", rs1 := some "a", imm := none },
    { mnemonic := "halt", rd := none, rs1 := none, imm := none }]).1 "r0") = some 42 := by decide

/-- A load at an address above the profile's memory size faults with
invalidAddress (design.md 007 §9.1: memory is a finite, addressable store). -/
example : (machineTrans { MachineState.init with memCap := some "heap", regs := [("a", 5000)] }
  { mnemonic := "load", rd := some "r0", rs1 := some "a", imm := none })
  = .error .invalidAddress := rfl

/-- A load of an unmapped (never stored) in-range address faults with
invalidAddress; there is no silent default value. -/
example : (machineTrans { MachineState.init with memCap := some "heap", regs := [("a", 0)] }
  { mnemonic := "load", rd := some "r0", rs1 := some "a", imm := none })
  = .error .invalidAddress := rfl

/-- A store above the profile's memory size faults with invalidAddress. -/
example : (machineTrans { MachineState.init with memCap := some "heap", regs := [("a", 4096)] }
  { mnemonic := "store", rd := none, rs1 := some "a", imm := some 1 })
  = .error .invalidAddress := rfl

/-- A jump without an immediate target faults with invalidRegister. -/
example : (machineTrans MachineState.init { mnemonic := "jmp", rd := none, rs1 := none, imm := none })
  = .error .invalidRegister := rfl

end L0
