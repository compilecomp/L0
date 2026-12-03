# Machine

## Abstract

The abstract machine architecture and execution semantics: the machine profile with the L0M-BASE reference profile, the machine state with registers, byte memory, memory capability handle, program counter, halt and fault flags, and the work meter; the deterministic single-step transition over decoded instructions with the fault taxonomy; PC-indexed instruction fetch with instruction-fetch faults; control flow via jumps; the store instruction; and the fuel-bounded run function that charges work to faulting steps. The module formalizes design.md L0-FOUNDATION-007. Inputs are the declared data described below; outputs are the deterministic checkers, classifications, and theorems listed, all total functions over Lean 4 core types.

## Formal Definitions

```lean
structure MachineProfile where
  name : String
  gprCount : Nat
  vrCount : Nat
  width : Nat
  memSize : Nat
  deterministic : Bool

def machineBase : MachineProfile
def machineProfileOk (p : MachineProfile) : Bool

structure MachineState where
  regs : List (String × Nat)
  mem : List (Nat × Nat)
  memCap : Option String
  profile : MachineProfile
  pc : Nat
  halted : Bool
  fault : Option String
  workMeter : Nat

def MachineState.init : MachineState

def regRead (st : MachineState) (r : String) : Option Nat
def regWrite (st : MachineState) (r : String) (v : Nat) : MachineState
def memRead (st : MachineState) (addr : Nat) : Option Nat
def memWriteByte (st : MachineState) (addr : Nat) (v : Nat) : MachineState

inductive MachineFault where
  | invalidOpcode
  | invalidRegister
  | invalidAddress
  | invalidPC
  | illegalTransition
  | trap : String -> MachineFault

structure MachineInstr where
  mnemonic : String
  rd : Option String
  rs1 : Option String
  imm : Option Nat

def machineTrans (st : MachineState) (i : MachineInstr) : Except MachineFault MachineState

inductive RunOutcome where
  | halted
  | faulted : String -> RunOutcome
  | outOfFuel

def machineRun (fuel : Nat) (st : MachineState) (prog : List MachineInstr) :
    MachineState × RunOutcome
```

- `MachineProfile` is the immutable configuration of one L0M instance: `name : String`, `gprCount : Nat`, `vrCount : Nat`, `width : Nat`, `memSize : Nat` (bounds the byte memory), `deterministic : Bool`.
- `machineBase : MachineProfile` is the L0M-BASE reference profile (32 GPRs, 32 vector registers, 64-bit width, 4096-byte memory, deterministic).
- `machineProfileOk : MachineProfile -> Bool` requires every resource count and the width to be positive and `deterministic` to be set.
- `MachineState.regs : List (String × Nat)` is the named register file; `mem : List (Nat × Nat)` is the byte memory as an explicit address-to-byte association bounded by `profile.memSize`; `memCap : Option String` is the opaque memory capability handle; `pc : Nat`; `halted : Bool`; `fault : Option String`; `workMeter : Nat`.
- `regRead : MachineState -> String -> Option Nat`; `regWrite : MachineState -> String -> Nat -> MachineState` (later entries shadow earlier ones); `memRead : MachineState -> Nat -> Option Nat`; `memWriteByte : MachineState -> Nat -> Nat -> MachineState`.
- `MachineFault` names every abnormal transition exactly; `invalidPC` is the instruction-fetch fault (the program counter does not identify a valid instruction boundary).
- `MachineInstr` carries the mnemonic (`String`), optional destination `rd`, optional source `rs1`, and optional immediate `imm : Option Nat`.
- `machineTrans : MachineState -> MachineInstr -> Except MachineFault MachineState` — one deterministic step.
- `RunOutcome` is `halted`, `faulted : String -> RunOutcome`, or `outOfFuel`.
- `machineRun : Nat -> MachineState -> List MachineInstr -> MachineState × RunOutcome` is the fuel-bounded run.

## Algorithm

1. Each `machineRun` step fetches the instruction referenced by the program counter (`prog[st.pc]?`); a pc outside the program faults with `invalidPC`, the fault flag is set, and the outcome is `faulted "invalid-pc"`.
2. `machineTrans` executes the fetched instruction: `seti` writes the immediate; `load` reads the byte addressed by the source register through the granted capability; `store` writes the addressed byte of the machine memory; `add` performs register arithmetic; `jmp` moves the pc so subsequent fetches follow it; `halt` sets the terminal flag. Unknown mnemonics fault with `invalidOpcode`; missing operands fault with `invalidRegister`.
3. Loads and stores require a granted memory capability, an address within `profile.memSize`, and (for loads) a mapped byte; unmapped or out-of-range addresses fault with `invalidAddress`. There is no silent default value.
4. Every successful step advances the pc by one and charges one unit to the work meter; a faulting step still charges the work performed before failure (design.md 007 §11.8).
5. `machineRun` stops at halt, fault, or fuel exhaustion; its outcome records which.

`machineTrans` is O(registers + memory); `machineRun` is O(fuel * step); register and byte writes are O(registers) and O(memory) respectively.

## Invariants

1. A halted machine stays halted under register writes (halted_stays) and under any run with fuel (machineRun_halted).
2. The transition function is deterministic (machineTrans_det).
3. A successful seti step advances the program counter by exactly one (machineStep_pc_seti).
4. Every abnormal transition names its fault; no transition is silent; a faulting step still charges the work performed before failure to the work meter.
5. Fetch is PC-indexed: the executed instruction is always `prog[st.pc]`, and a pc that is not a valid instruction boundary faults invalidPC (design.md 007 §11.3).
6. Memory access is capability-checked and bounded: loads and stores require a granted capability and an in-range address, and loads additionally require a mapped byte (invalidAddress otherwise).

## Integration Points

Depends on: L0.Basic, L0.Diag. Depended on by: the root module L0.lean (re-exported; no other L0 module imports Machine directly). The ISA module mirrors the register-file shape and fault taxonomy by convention (independent definitions, no import cycle).

Cross-module signatures:

- `L0.machineProfileOk (p : MachineProfile) : Bool` — profile well-formedness gate.
- `L0.machineTrans (st : MachineState) (i : MachineInstr) : Except MachineFault MachineState` — the single-step transition.
- `L0.machineRun (fuel : Nat) (st : MachineState) (prog : List MachineInstr) : MachineState × RunOutcome` — the fuel-bounded run.
- `L0.regRead (st : MachineState) (r : String) : Option Nat` / `L0.regWrite (st : MachineState) (r : String) (v : Nat) : MachineState` — register-file access.

## Known Limitations

- The memory capability handle is an opaque reference (`Option String`); the machine's `mem` is a flat address-to-byte association bounded by the profile's `memSize`, while the capability-based allocation model (generations, bounds, permissions) lives in L0.Memory.
- Register values are natural numbers; wide-integer and floating-point representation profiles are future work per the spec.
- The instruction interface is mnemonic-based (`MachineInstr`); the field-level encoding and the 16-opcode registry live in L0.ISA.
