# ISA

## Abstract

The formal ISA and instruction semantics: the instruction set as an inductive type over the spec's instruction families — data movement, fixed-width arithmetic with the explicit wrap/checked/saturate overflow modes, comparison that writes status flags, conditional branch on those flags, call/return through a link register, byte-addressed memory behind an explicit capability grant, and halt — plus the operand model, the field-level encoding and decoding functions with strict payload validation over the declared 16-entry opcode registry, and the deterministic step and fuel-bounded run functions. The module formalizes design.md L0-FOUNDATION-008/009. Inputs are the declared data described below; outputs are the deterministic checkers, classifications, and theorems listed, all total functions over Lean 4 core types.

## Formal Definitions

```lean
inductive IsaFault where
  | invalidInstruction
  | invalidPC
  | invalidAddress
  | divisionByZero
  | arithmeticOverflow
  | alignmentFault
  | stackOverflow
  | outOfMemory

inductive OverflowMode where
  | wrap | checked | saturate

structure IsaFlags where
  zero : Bool
  negative : Bool

inductive BranchCond where
  | eq | ne | lt

def BranchCond.code : BranchCond -> Nat
def BranchCond.ofCode : Nat -> Option BranchCond
def BranchCond.eval (c : BranchCond) (f : IsaFlags) : Bool

inductive IsaInstr where
  | setImm : Nat -> IsaInstr
  | mov
  | nop
  | add
  | sub
  | mul
  | div
  | rem
  | cmp
  | load
  | store
  | jump : Nat -> IsaInstr
  | branchCond : BranchCond -> Nat -> IsaInstr
  | call : Nat -> IsaInstr
  | ret
  | halt

def IsaInstr.mnemonicOf : IsaInstr -> String

inductive AddrMode where
  | direct | immediate | baseOffset

inductive Operand where
  | reg : String -> Operand
  | imm : Nat -> Operand
  | mem : AddrMode -> Nat -> Operand

def opcodeRegistry : List (String × Nat)
def encodeFields (i : IsaInstr) : Option (Nat × Option Nat × Option Nat)
def decodeFields (f : Nat × Option Nat × Option Nat) : Option IsaInstr

structure IsaState where
  r0 : Nat
  r1 : Nat
  mem : List (Nat × Nat)
  memSize : Nat
  capGranted : Bool
  pc : Nat
  halted : Bool
  width : Nat
  overflowMode : OverflowMode
  flags : IsaFlags
  link : Nat
  fault : Option IsaFault

def isaSemantics (i : IsaInstr) (st : IsaState) : Except IsaFault IsaState

inductive IsaRunOutcome where
  | halted
  | faulted : IsaFault -> IsaRunOutcome
  | outOfFuel

def isaRun (fuel : Nat) (st : IsaState) (prog : List IsaInstr) : IsaState × IsaRunOutcome
```

- `IsaFault` enumerates the ISA-level fault taxonomy (invalid instruction/encoding, fetch fault, address fault, division by zero, checked-mode overflow, alignment, stack, memory).
- `OverflowMode` is `wrap`, `checked`, or `saturate` (design.md 009 §8.3-§8.5); `IsaState.width : Nat` fixes the unsigned range `[0, 2^width)`.
- `IsaFlags` carries `zero : Bool` and `negative : Bool`, produced by CMP and consumed by conditional branches.
- `BranchCond` is `eq`, `ne`, `lt` with a declared condition code; `BranchCond.ofCode : Nat -> Option BranchCond` rejects reserved codes; `BranchCond.eval : BranchCond -> IsaFlags -> Bool` evaluates against the flags (LT requires negative set and zero clear).
- `IsaInstr` is the 16-constructor instruction set: setImm, mov, nop, add, sub, mul, div, rem, cmp, load, store, jump, branchCond, call, ret, halt.
- `opcodeRegistry : List (String × Nat)` maps the 16 mnemonics to stable numeric codes (1-16); codes outside the registry are reserved and never executable.
- `encodeFields : IsaInstr -> Option (Nat × Option Nat × Option Nat)` produces (opcode, operand-a, operand-b); `decodeFields : Nat × Option Nat × Option Nat -> Option IsaInstr` is strict: a reserved opcode or a payload not matching the declared operand shape returns none.
- `IsaState` fields: `r0`/`r1 : Nat` (two-register file), `mem : List (Nat × Nat)` (address-to-byte association), `memSize : Nat` (granted extent; 0 = none), `capGranted : Bool`, `pc : Nat`, `halted : Bool`, `width : Nat`, `overflowMode : OverflowMode`, `flags : IsaFlags`, `link : Nat`, `fault : Option IsaFault`.
- `isaSemantics : IsaInstr -> IsaState -> Except IsaFault IsaState` is the total, deterministic step.
- `isaRun : Nat -> IsaState -> List IsaInstr -> IsaState × IsaRunOutcome` is the fuel-bounded run.

## Algorithm

1. Encoding scans the fixed 16-entry `opcodeRegistry` for the instruction's mnemonic and emits the declared operand payload (immediates and targets into operand-a; branch condition codes and targets into operand-a/operand-b).
2. Decoding matches the (opcode, a, b) triple against the declared operand shape of each opcode: payloaded encodings of payload-free opcodes, stray payload fields, missing payloads, reserved opcodes, and unknown condition codes are all rejected with none (design.md 009 §5.3).
3. Arithmetic commits the result to r0 only on success: wrap reduces mod 2^width, checked faults `arithmeticOverflow` on out-of-range with nothing committed, saturate clamps to the range; sub interprets the mathematical result in the unsigned range (underflow wraps, faults, or clamps to 0).
4. `div`/`rem` fault `divisionByZero` on a zero divisor (009 §9.4/§9.5); CMP updates the flags and writes no register (§11.1); call saves the continuation in the link register and ret restores it (§16.3/§16.4); jump/branchCond set the pc from the target, with branchCond reading the flags.
5. Memory operations require `capGranted` and an in-extent address; store writes the low byte (`v % 256`) at the addressed byte, load faults on unmapped bytes; both fault `invalidAddress` otherwise (§13).
6. `isaRun` fetches `prog[st.pc]` (an out-of-range pc faults `invalidPC`), executes one deterministic step, and repeats until halt, fault, or fuel exhaustion.

`encodeFields` is a bounded scan of the fixed 16-entry registry and `decodeFields` is a constant-time field match; `isaSemantics` is O(|mem|) per step (store rewrites the byte association list); `isaRun` is O(fuel) steps.

## Invariants

1. Encode-then-decode round-trips for all sixteen registered instructions, universally over immediate/target payloads and all three branch conditions; strict decode accepts exactly the canonical encoding of each instruction (encode_decode_roundtrip, design.md 009 §5.4).
2. The semantics function is deterministic (isaSemantics_det, isaRun_det).
3. A halted ISA state is terminal: every successful step preserves the halt flag and no instruction clears it (isaSemantics_ok_halted, isa_halt_terminal).
4. Capability-less, out-of-extent, or unmapped memory access faults with an explicit invalidAddress diagnosis; store is an observed memory effect writing the low byte, never a silent state change.
5. Reserved encodings are never implicitly executable and malformed payloads never silently decode (decodeFields returns none); division by zero always faults divisionByZero; checked-mode overflow faults arithmeticOverflow and commits no destination.

## Integration Points

Depends on: L0.Basic, L0.Diag. Depended on by: the root module L0.lean (re-exported; no other L0 module imports ISA directly). The ISA state shape and fault taxonomy mirror L0.Machine by convention (independent definitions, no import cycle).

Cross-module signatures:

- `L0.isaSemantics (i : IsaInstr) (st : IsaState) : Except IsaFault IsaState` — the instruction step.
- `L0.isaRun (fuel : Nat) (st : IsaState) (prog : List IsaInstr) : IsaState × IsaRunOutcome` — the fuel-bounded run.
- `L0.encodeFields (i : IsaInstr) : Option (Nat × Option Nat × Option Nat)` and `L0.decodeFields (f : Nat × Option Nat × Option Nat) : Option IsaInstr` — the field-level codec.
- `L0.isaMemLoad (st : IsaState) (addr : Nat) : Except IsaFault Nat` and `L0.isaMemStore (st : IsaState) (addr v : Nat) : Except IsaFault (List (Nat × Nat))` — the checked byte-memory operations.

## Known Limitations

- Exact opcode byte assignments and container layout are the representation profile's business (design.md 10968 note); the encodings here are field-faithful with declared registry entries.
- The ISA state mirrors L0.Machine by convention; the two files are intentionally independent, so the equivalence of the two step functions is by construction, not by a proven theorem.
- The register file is the minimal two-register model r0/r1; the full GPR file of the profile is the machine layer's state.
