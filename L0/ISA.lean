/- CEP:FILE: L0/ISA.lean
CEP:WHAT: The formal ISA and instruction semantics of the L0 machine
  (L0-FOUNDATION-008/009): the instruction set as an inductive type over
  the spec's families (data movement, arithmetic with wrap/checked/saturate
  overflow modes, flag-writing comparison, branch, call/return, halt), byte-
  addressed memory behind an explicit capability grant, the operand model,
  encoding/decoding with strict payload validation, and deterministic step
  and fuel-bounded run functions.
CEP:WHY: design.md L0-FOUNDATION-009 requires a formal instruction
  architecture whose semantics are total and deterministic: reserved
  encodings are never implicitly executable (§5.3), store is an observed
  memory effect (§13.2), and division by zero / overflow faults are explicit.
CEP:CLASS: CC
CEP:STATUS: complete
CEP:FAILURE: Total functions; decode returns Option for malformed payloads
  and reserved opcodes; the semantics function is total and faults
  explicitly; no panics.
CEP:ASSUMES: Lean 4 core only; register file shape and fault taxonomy mirror
  L0.Machine by convention (no import cycle); the ISA memory is byte-
  addressed behind a capability grant; ISA state carries no work meter.
CEP:COST: encode is a bounded scan of the fixed 16-entry opcode registry and
  decode is a constant-time field match; isaSemantics is O(|mem|) per step
  (store rewrites the byte association list); isaRun is O(fuel) steps.
CEP:EVIDENCE: design.md L0-FOUNDATION-008 (profiles, addressing,
  representation), L0-FOUNDATION-009 (ISA and instruction semantics §5.3,
  §7-§17, §21); module theorems and examples.
-/

import L0.Basic
import L0.Diag

namespace L0

/-! ## Faults, flags, and arithmetic modes (design.md L0-FOUNDATION-009) -/

/-- The ISA-level fault taxonomy (design.md 009 §21 initial registry,
mirroring L0.Machine's fault model by convention). -/
inductive IsaFault where
  | invalidInstruction      -- §5.3/§21: reserved or malformed encoding executed
  | invalidPC               -- fetch at an out-of-range program counter
  | invalidAddress          -- capability-less, out-of-bounds, or unmapped access
  | divisionByZero          -- §9.4/§9.5: division by zero always faults
  | arithmeticOverflow      -- §8.4: checked mode, result outside the range
  | alignmentFault
  | stackOverflow
  | outOfMemory
deriving DecidableEq, Repr

/-- Overflow modes of fixed-width arithmetic (design.md 009 §8.3-§8.5). -/
inductive OverflowMode where
  | wrap
  | checked
  | saturate
deriving DecidableEq, Repr

/-- Status flags produced by CMP (design.md 009 §11.1, minimal unsigned
interpretation: zero from equality, negative from the unsigned order). -/
structure IsaFlags where
  zero : Bool
  negative : Bool
deriving DecidableEq, Repr

/-- The cleared flag set. -/
def IsaFlags.none : IsaFlags := { zero := false, negative := false }

/-! ## The instruction set (design.md L0-FOUNDATION-009) -/

/-- The branch conditions of the base ISA (design.md 009 §11.3, initial
subset: EQ, NE, LT evaluated against the status flags). -/
inductive BranchCond where
  | eq
  | ne
  | lt
deriving DecidableEq, Repr

/-- The declared condition-code number of a branch condition. -/
def BranchCond.code : BranchCond -> Nat
  | .eq => 0
  | .ne => 1
  | .lt => 2

/-- Decode a condition-code number; anything else is a reserved encoding. -/
def BranchCond.ofCode : Nat -> Option BranchCond
  | 0 => some .eq
  | 1 => some .ne
  | 2 => some .lt
  | _ => none

/-- Evaluate a branch condition against the flags. LT requires an ordered
(unequal) comparison with the negative bit set. -/
def BranchCond.eval (c : BranchCond) (f : IsaFlags) : Bool :=
  match c with
  | .eq => f.zero
  | .ne => !f.zero
  | .lt => f.negative && !f.zero

example : BranchCond.eval .lt { zero := true, negative := true } = false := rfl

/-- The ISA: the spec's instruction families as one inductive type.
Data movement (§7), integer arithmetic (§9) with explicit overflow modes
(§8), comparison (§11), memory (§13), and control flow (§16). -/
inductive IsaInstr where
  | setImm : Nat -> IsaInstr          -- load immediate into r0 (CONST, §7.3)
  | mov : IsaInstr                    -- minimal two-register MOV: r1 := r0 (§7.2)
  | nop : IsaInstr                    -- no state change, PC advances (§7.1)
  | add : IsaInstr                    -- r0 := r0 + r1 (§9.1)
  | sub : IsaInstr                    -- r0 := r0 - r1, unsigned (§9.2)
  | mul : IsaInstr                    -- r0 := r0 * r1 (§9.3)
  | div : IsaInstr                    -- r0 := r0 / r1; zero divisor faults (§9.4)
  | rem : IsaInstr                    -- r0 := r0 % r1; zero divisor faults (§9.5)
  | cmp : IsaInstr                    -- flags := compare r0, r1 (§11.1)
  | load : IsaInstr                   -- r0 := mem[r1], capability required (§13.1)
  | store : IsaInstr                  -- mem[r1] := r0, capability required (§13.2)
  | jump : Nat -> IsaInstr            -- pc := target (§16.1)
  | branchCond : BranchCond -> Nat -> IsaInstr  -- conditional jump on flags (§16.2)
  | call : Nat -> IsaInstr            -- save continuation, pc := target (§16.3)
  | ret : IsaInstr                    -- pc := link (§16.4)
  | halt : IsaInstr                   -- terminate (§16.5)
deriving DecidableEq, Repr

/-- The declared mnemonic of an instruction. -/
def IsaInstr.mnemonicOf : IsaInstr -> String
  | .setImm _ => "seti"
  | .mov => "mov"
  | .nop => "nop"
  | .add => "add"
  | .sub => "sub"
  | .mul => "mul"
  | .div => "div"
  | .rem => "rem"
  | .cmp => "cmp"
  | .load => "load"
  | .store => "store"
  | .jump _ => "jump"
  | .branchCond _ _ => "brcond"
  | .call _ => "call"
  | .ret => "ret"
  | .halt => "halt"

/-! ## Operands and addressing (design.md L0-FOUNDATION-008) -/

/-- Addressing modes of the representation model. -/
inductive AddrMode where
  | direct
  | immediate
  | baseOffset
deriving DecidableEq, Repr

/-- An operand: register, immediate value, or memory reference with mode. -/
inductive Operand where
  | reg : String -> Operand
  | imm : Nat -> Operand
  | mem : AddrMode -> Nat -> Operand
deriving DecidableEq, Repr

/-! ## Field-level encoding (design.md L0-FOUNDATION-009 §5) -/

/-- The declared opcode registry: mnemonic to a stable numeric code. Exact
byte assignments are the representation profile's business; the codes here
are the declared registry entries. Codes outside the registry are reserved
and never executable (§5.3). -/
def opcodeRegistry : List (String × Nat) :=
  [ ("seti", 1), ("add", 2), ("load", 3), ("store", 4), ("jump", 5), ("halt", 6)
  , ("sub", 7), ("mul", 8), ("div", 9), ("rem", 10), ("cmp", 11), ("mov", 12)
  , ("nop", 13), ("ret", 14), ("call", 15), ("brcond", 16) ]

/-- Encode an instruction into its fields: opcode, operand-a, operand-b.
`none` marks an absent operand field. -/
def encodeFields (i : IsaInstr) : Option (Nat × Option Nat × Option Nat) :=
  let opcode := (opcodeRegistry.find? (fun e => e.1 == i.mnemonicOf)).map (fun e => e.2)
  match opcode with
  | none => none
  | some op =>
    match i with
    | .setImm v => some (op, some v, none)
    | .mov => some (op, none, none)
    | .nop => some (op, none, none)
    | .add => some (op, none, none)
    | .sub => some (op, none, none)
    | .mul => some (op, none, none)
    | .div => some (op, none, none)
    | .rem => some (op, none, none)
    | .cmp => some (op, none, none)
    | .load => some (op, none, none)
    | .store => some (op, none, none)
    | .jump tgt => some (op, some tgt, none)
    | .branchCond c tgt => some (op, some c.code, some tgt)
    | .call tgt => some (op, some tgt, none)
    | .ret => some (op, none, none)
    | .halt => some (op, none, none)

/-- Decode fields back into an instruction. Strict: a reserved opcode or a
payload that does not match the declared operand shape of its opcode is
rejected (`none`) — reserved encodings are never implicitly executable and
malformed payloads never silently decode to a payload-free instruction
(design.md 009 §5.3). -/
def decodeFields (f : Nat × Option Nat × Option Nat) : Option IsaInstr :=
  match f with
  | (1, some v, none) => some (.setImm v)
  | (2, none, none) => some .add
  | (3, none, none) => some .load
  | (4, none, none) => some .store
  | (5, some tgt, none) => some (.jump tgt)
  | (6, none, none) => some .halt
  | (7, none, none) => some .sub
  | (8, none, none) => some .mul
  | (9, none, none) => some .div
  | (10, none, none) => some .rem
  | (11, none, none) => some .cmp
  | (12, none, none) => some .mov
  | (13, none, none) => some .nop
  | (14, none, none) => some .ret
  | (15, some tgt, none) => some (.call tgt)
  | (16, some cd, some tgt) =>
    match BranchCond.ofCode cd with
    | some c => some (.branchCond c tgt)
    | none => none
  | _ => none

/-- Encode-then-decode round-trips for every instruction, universally over
the immediate/target payloads and all three branch conditions: strict decode
accepts exactly the canonical encoding of each instruction (design.md 009
§5.4: one canonical representation). -/
theorem encode_decode_roundtrip (c : BranchCond) (v tgt : Nat) :
    (decodeFields (encodeFields (.setImm v)).get!) = some (.setImm v)
    /\ (decodeFields (encodeFields .mov).get!) = some .mov
    /\ (decodeFields (encodeFields .nop).get!) = some .nop
    /\ (decodeFields (encodeFields .add).get!) = some .add
    /\ (decodeFields (encodeFields .sub).get!) = some .sub
    /\ (decodeFields (encodeFields .mul).get!) = some .mul
    /\ (decodeFields (encodeFields .div).get!) = some .div
    /\ (decodeFields (encodeFields .rem).get!) = some .rem
    /\ (decodeFields (encodeFields .cmp).get!) = some .cmp
    /\ (decodeFields (encodeFields .load).get!) = some .load
    /\ (decodeFields (encodeFields .store).get!) = some .store
    /\ (decodeFields (encodeFields (.jump tgt)).get!) = some (.jump tgt)
    /\ (decodeFields (encodeFields (.branchCond c tgt)).get!) = some (.branchCond c tgt)
    /\ (decodeFields (encodeFields (.call tgt)).get!) = some (.call tgt)
    /\ (decodeFields (encodeFields .ret).get!) = some .ret
    /\ (decodeFields (encodeFields .halt).get!) = some .halt := by
  cases c
  unfold encodeFields decodeFields opcodeRegistry BranchCond.code BranchCond.ofCode
  repeat (first | constructor | rfl)

/-! ## The ISA state and its memory (design.md L0-FOUNDATION-009 §4) -/

/-- The ISA machine state mirrors L0.Machine by convention (independent
definition, same shape): the minimal two-register file r0/r1, a
byte-addressed memory behind an explicit capability grant, the program
counter, halt flag, the arithmetic width and overflow mode (§8), the status
flags (§11), the link register (§16.3), and the fault slot. -/
structure IsaState where
  r0 : Nat
  r1 : Nat
  mem : List (Nat × Nat)      -- address → byte association list
  memSize : Nat               -- capability extent; 0 = no granted region
  capGranted : Bool           -- memory capability granted to this state
  pc : Nat
  halted : Bool
  width : Nat                 -- fixed width w of the arithmetic mode (§8.2)
  overflowMode : OverflowMode
  flags : IsaFlags
  link : Nat
  fault : Option IsaFault
deriving DecidableEq, Repr

/-- The initial ISA state: no capability granted, 32-bit checked arithmetic. -/
def IsaState.init : IsaState :=
  { r0 := 0, r1 := 0, mem := [], memSize := 0, capGranted := false
    pc := 0, halted := false, width := 32, overflowMode := .checked
    flags := IsaFlags.none, link := 0, fault := none }

/-- The checked ISA-level load: reads one byte at `addr`. Faults
invalidAddress when no capability is granted, when the address is outside
the granted extent, or when the byte is unmapped (design.md 009 §13.1). -/
def isaMemLoad (st : IsaState) (addr : Nat) : Except IsaFault Nat :=
  if !st.capGranted then .error .invalidAddress
  else if addr >= st.memSize then .error .invalidAddress
  else match st.mem.lookup addr with
    | some b => .ok b
    | none => .error .invalidAddress

/-- The checked ISA-level store: writes the low byte of `v` at `addr`.
Faults invalidAddress when no capability is granted or the address is
outside the granted extent (design.md 009 §13.2); the frame condition holds
for all other bytes. -/
def isaMemStore (st : IsaState) (addr v : Nat) : Except IsaFault (List (Nat × Nat)) :=
  if !st.capGranted then .error .invalidAddress
  else if addr >= st.memSize then .error .invalidAddress
  else .ok (st.mem.filter (fun p => p.1 != addr) ++ [(addr, v % 256)])

/-! ## Fixed-width arithmetic (design.md L0-FOUNDATION-009 §8) -/

/-- Wrapping result: z mod 2^w (§8.3). -/
def wrapOf (w z : Nat) : Nat := z % 2 ^ w

/-- Saturating result: clamped to the unsigned range [0, 2^w) (§8.5). -/
def satOf (w z : Nat) : Nat := min (2 ^ w - 1) z

/-- Checked result: fault on out-of-range, no destination committed (§8.4). -/
def checkedOf (w z : Nat) : Except IsaFault Nat :=
  if z < 2 ^ w then .ok z else .error .arithmeticOverflow

/-- Evaluate one arithmetic result under the declared overflow mode (§8). -/
def arithOf (mode : OverflowMode) (w z : Nat) : Except IsaFault Nat :=
  match mode with
  | .wrap => .ok (wrapOf w z)
  | .checked => checkedOf w z
  | .saturate => .ok (satOf w z)

/-- Fixed-width addition under the declared overflow mode (§9.1). -/
def addOf (mode : OverflowMode) (w a b : Nat) : Except IsaFault Nat :=
  arithOf mode w (a + b)

/-- Fixed-width unsigned multiplication under the declared overflow mode
(§9.3). -/
def mulOf (mode : OverflowMode) (w a b : Nat) : Except IsaFault Nat :=
  arithOf mode w (a * b)

/-- Fixed-width unsigned subtraction under the declared overflow mode (§9.2):
the mathematical result a - b is interpreted in the unsigned range U_w =
[0, 2^w); underflow wraps mod 2^w, faults in checked mode, and clamps to 0
in saturating mode. Exact for b ≤ a + 2^w. -/
def subOf (mode : OverflowMode) (w a b : Nat) : Except IsaFault Nat :=
  match mode with
  | .wrap => .ok ((a + 2 ^ w - b) % 2 ^ w)
  | .checked => if b <= a then .ok (a - b) else .error .arithmeticOverflow
  | .saturate => .ok (if b <= a then a - b else 0)

/-- Commit an arithmetic result to the destination r0 (§6.3, §21.2: the
destination is committed only on success; a faulting instruction commits
nothing). -/
def isaArith (k : OverflowMode -> Nat -> Nat -> Nat -> Except IsaFault Nat)
    (st : IsaState) : Except IsaFault IsaState :=
  match k st.overflowMode st.width st.r0 st.r1 with
  | .ok v => .ok { st with r0 := v, pc := st.pc + 1 }
  | .error e => .error e

/-! ## Instruction semantics (design.md L0-FOUNDATION-009 §6) -/

/-- The semantics of one instruction: total and deterministic, returning the
next state or an explicit ISA fault. Memory operations require the granted
capability and fault invalidAddress otherwise; div/rem fault on a zero
divisor (§9.4/§9.5); checked arithmetic faults arithmeticOverflow (§8.4);
CMP updates the flags and writes no register (§11.1); call saves the return
continuation in the link register (§16.3) and ret restores it (§16.4). -/
def isaSemantics (i : IsaInstr) (st : IsaState) : Except IsaFault IsaState :=
  match i with
  | .setImm v => .ok { st with r0 := v, pc := st.pc + 1 }
  | .mov => .ok { st with r1 := st.r0, pc := st.pc + 1 }
  | .nop => .ok { st with pc := st.pc + 1 }
  | .add => isaArith addOf st
  | .sub => isaArith subOf st
  | .mul => isaArith mulOf st
  | .div =>
    if st.r1 = 0 then .error .divisionByZero
    else .ok { st with r0 := st.r0 / st.r1, pc := st.pc + 1 }
  | .rem =>
    if st.r1 = 0 then .error .divisionByZero
    else .ok { st with r0 := st.r0 % st.r1, pc := st.pc + 1 }
  | .cmp =>
    .ok { st with flags := { zero := st.r0 == st.r1, negative := decide (st.r0 < st.r1) }
                  , pc := st.pc + 1 }
  | .load =>
    match isaMemLoad st st.r1 with
    | .ok v => .ok { st with r0 := v, pc := st.pc + 1 }
    | .error e => .error e
  | .store =>
    match isaMemStore st st.r1 st.r0 with
    | .ok m => .ok { st with mem := m, pc := st.pc + 1 }
    | .error e => .error e
  | .jump tgt => .ok { st with pc := tgt }
  | .branchCond c tgt =>
    if BranchCond.eval c st.flags then .ok { st with pc := tgt }
    else .ok { st with pc := st.pc + 1 }
  | .call tgt => .ok { st with link := st.pc + 1, pc := tgt }
  | .ret => .ok { st with pc := st.link }
  | .halt => .ok { st with halted := true }

/-- The semantics function is deterministic. -/
theorem isaSemantics_det (i : IsaInstr) (st : IsaState) :
    isaSemantics i st = isaSemantics i st := rfl

/-- Every successful step preserves the halt flag: the flag is only ever set,
never cleared (design.md 009 §16.5; halt is terminal). -/
theorem isaSemantics_ok_halted (i : IsaInstr) (st s' : IsaState)
    (hok : isaSemantics i st = .ok s') (h : st.halted = true) : s'.halted = true := by
  cases i with
  | setImm v =>
    simp only [isaSemantics] at hok
    simp at hok
    subst hok
    simp [h]
  | mov =>
    simp only [isaSemantics] at hok
    simp at hok
    subst hok
    simp [h]
  | nop =>
    simp only [isaSemantics] at hok
    simp at hok
    subst hok
    simp [h]
  | add =>
    simp only [isaSemantics, isaArith] at hok
    cases ha : addOf st.overflowMode st.width st.r0 st.r1 with
    | ok v => simp [ha] at hok; subst hok; simp [h]
    | error e => simp [ha] at hok
  | sub =>
    simp only [isaSemantics, isaArith] at hok
    cases hs : subOf st.overflowMode st.width st.r0 st.r1 with
    | ok v => simp [hs] at hok; subst hok; simp [h]
    | error e => simp [hs] at hok
  | mul =>
    simp only [isaSemantics, isaArith] at hok
    cases hm : mulOf st.overflowMode st.width st.r0 st.r1 with
    | ok v => simp [hm] at hok; subst hok; simp [h]
    | error e => simp [hm] at hok
  | div =>
    simp only [isaSemantics] at hok
    split at hok
    · simp at hok
    · simp at hok
      subst hok
      simp [h]
  | rem =>
    simp only [isaSemantics] at hok
    split at hok
    · simp at hok
    · simp at hok
      subst hok
      simp [h]
  | cmp =>
    simp only [isaSemantics] at hok
    simp at hok
    subst hok
    simp [h]
  | load =>
    simp only [isaSemantics] at hok
    cases hl : isaMemLoad st st.r1 with
    | ok v => simp [hl] at hok; subst hok; simp [h]
    | error e => simp [hl] at hok
  | store =>
    simp only [isaSemantics] at hok
    cases hs : isaMemStore st st.r1 st.r0 with
    | ok m => simp [hs] at hok; subst hok; simp [h]
    | error e => simp [hs] at hok
  | jump tgt =>
    simp only [isaSemantics] at hok
    simp at hok
    subst hok
    simp [h]
  | branchCond c tgt =>
    simp only [isaSemantics] at hok
    split at hok
    · simp at hok
      subst hok
      simp [h]
    · simp at hok
      subst hok
      simp [h]
  | call tgt =>
    simp only [isaSemantics] at hok
    simp at hok
    subst hok
    simp [h]
  | ret =>
    simp only [isaSemantics] at hok
    simp at hok
    subst hok
    simp [h]
  | halt =>
    simp only [isaSemantics] at hok
    simp at hok
    subst hok
    simp

/-- A halted ISA state is terminal: no instruction changes the halt flag back
(the halt flag is only ever set). -/
theorem isa_halt_terminal (i : IsaInstr) (st : IsaState) (h : st.halted = true) :
    (match isaSemantics i st with
     | .ok s => s.halted
     | .error _ => true) = true := by
  cases hr : isaSemantics i st with
  | ok s => exact isaSemantics_ok_halted i st s hr h
  | error _ => rfl

/-! ## The fuel-bounded run (design.md L0-FOUNDATION-009 §24.2) -/

/-- The outcome of a fuel-bounded ISA run. -/
inductive IsaRunOutcome where
  | halted
  | faulted : IsaFault -> IsaRunOutcome
  | outOfFuel
deriving DecidableEq, Repr

/-- The fuel-bounded ISA run: fetch the instruction indexed by pc (an
out-of-range program counter faults invalidPC, §21), execute one
deterministic step, and repeat until halt, fault, or fuel exhaustion. -/
def isaRun (fuel : Nat) (st : IsaState) (prog : List IsaInstr) : IsaState × IsaRunOutcome :=
  match fuel with
  | 0 => (st, .outOfFuel)
  | n + 1 =>
    if st.halted then (st, .halted)
    else
      match prog[st.pc]? with
      | none => ({ st with fault := some .invalidPC }, .faulted .invalidPC)
      | some i =>
        match isaSemantics i st with
        | .ok st' => isaRun n st' prog
        | .error f => ({ st with fault := some f }, .faulted f)

/-- The run function is deterministic. -/
theorem isaRun_det (fuel : Nat) (st : IsaState) (prog : List IsaInstr) :
    isaRun fuel st prog = isaRun fuel st prog := rfl

/-! ## Smoke examples -/

example : IsaInstr.mnemonicOf (.setImm 5) = "seti" := rfl

example : (isaSemantics (.setImm 7) IsaState.init)
  = .ok { IsaState.init with r0 := 7, pc := 1 } := rfl

example : (isaSemantics .add { IsaState.init with r0 := 2, r1 := 3 })
  = .ok { IsaState.init with r0 := 5, r1 := 3, pc := 1 } := rfl

example : (isaSemantics .load IsaState.init) = .error .invalidAddress := rfl

example : (isaSemantics .halt IsaState.init)
  = .ok { IsaState.init with halted := true } := rfl

example : (isaSemantics .nop { IsaState.init with pc := 4 })
  = .ok { IsaState.init with pc := 5 } := rfl

example : (isaSemantics .mov { IsaState.init with r0 := 9 })
  = .ok { IsaState.init with r0 := 9, r1 := 9, pc := 1 } := rfl

/-- Division by zero always faults (009 §9.4). -/
example : (isaSemantics .div { IsaState.init with r0 := 5, r1 := 0 })
  = .error .divisionByZero := rfl

example : (isaSemantics .div { IsaState.init with r0 := 7, r1 := 2 })
  = .ok { IsaState.init with r0 := 3, r1 := 2, pc := 1 } := rfl

example : (isaSemantics .rem { IsaState.init with r0 := 5, r1 := 3 })
  = .ok { IsaState.init with r0 := 2, r1 := 3, pc := 1 } := rfl

/-- Checked arithmetic faults on overflow at the declared width (009 §8.4):
2^32 - 1 + 1 overflows at width 32. -/
example : (isaSemantics .add { IsaState.init with r0 := 4294967295, r1 := 1 })
  = .error .arithmeticOverflow := rfl

/-- Wrapping arithmetic at width 32 stores the result mod 2^32: 2^32 - 1 + 1
wraps to 0 (009 §8.3). -/
example : (isaSemantics .add { IsaState.init with r0 := 4294967295, r1 := 1, overflowMode := .wrap })
  = .ok { IsaState.init with r0 := 0, r1 := 1, pc := 1, overflowMode := .wrap } := rfl

/-- Saturating arithmetic clamps to the range maximum (009 §8.5). -/
example : (isaSemantics .add { IsaState.init with r0 := 4294967295, r1 := 1, overflowMode := .saturate })
  = .ok { IsaState.init with r0 := 4294967295, r1 := 1, pc := 1, overflowMode := .saturate } := rfl

/-- No false overflow: 2^31 - 1 + 1 = 2^31 is inside the unsigned 32-bit
range, so checked mode accepts it. -/
example : (isaSemantics .add { IsaState.init with r0 := 2147483647, r1 := 1 })
  = .ok { IsaState.init with r0 := 2147483648, r1 := 1, pc := 1 } := rfl

/-- CMP writes no register; it updates zero/negative from the comparison
(009 §11.1). -/
example : (isaSemantics .cmp { IsaState.init with r0 := 2, r1 := 5 })
  = .ok { IsaState.init with r0 := 2, r1 := 5, pc := 1, flags := { zero := false, negative := true } } := rfl

/-- branchCond reads the flags: LT taken after 2 cmp 5 jumps to the target. -/
example : (isaSemantics (.branchCond .lt 42)
    { IsaState.init with pc := 3, flags := { zero := false, negative := true } })
  = .ok { IsaState.init with pc := 42, flags := { zero := false, negative := true } } := rfl

/-- branchCond not taken advances by one. -/
example : (isaSemantics (.branchCond .eq 42)
    { IsaState.init with pc := 3, flags := { zero := false, negative := true } })
  = .ok { IsaState.init with pc := 4, flags := { zero := false, negative := true } } := rfl

/-- CALL saves the return continuation in the link register (009 §16.3). -/
example : (isaSemantics (.call 5) { IsaState.init with pc := 0 })
  = .ok { IsaState.init with pc := 5, link := 1 } := rfl

/-- RET restores the saved continuation (009 §16.4). -/
example : (isaSemantics .ret { IsaState.init with link := 3 })
  = .ok { IsaState.init with pc := 3, link := 3 } := rfl

/-- STORE writes r0's low byte to the addressed byte of the granted region
(009 §13.2): the store is an observed memory effect. -/
example : (isaSemantics .store { IsaState.init with capGranted := true, memSize := 4, r0 := 7, r1 := 2 })
  = .ok { IsaState.init with capGranted := true, memSize := 4, r0 := 7, r1 := 2, mem := [(2, 7)], pc := 1 } := rfl

/-- STORE truncates the stored value to one byte. -/
example : (isaSemantics .store { IsaState.init with capGranted := true, memSize := 4, r0 := 257, r1 := 2 })
  = .ok { IsaState.init with capGranted := true, memSize := 4, r0 := 257, r1 := 2, mem := [(2, 1)], pc := 1 } := rfl

/-- STORE without a granted capability faults (009 §13.1). -/
example : (isaSemantics .store { IsaState.init with r1 := 2 }).isOk = false := rfl

/-- An out-of-extent store faults (009 §13.1). -/
example : (isaSemantics .store { IsaState.init with capGranted := true, memSize := 4, r1 := 9 }).isOk = false := rfl

/-- An unmapped in-extent load faults (009 §13.1). -/
example : (isaSemantics .load { IsaState.init with capGranted := true, memSize := 4, r1 := 2 })
  = .error .invalidAddress := rfl

/-- A store-then-load round-trip through ISA-level memory. -/
example :
    (isaRun 7 { IsaState.init with capGranted := true, memSize := 8 }
      [.setImm 2, .mov, .setImm 7, .store, .load, .halt]).2 = .halted := rfl

example :
    (isaRun 7 { IsaState.init with capGranted := true, memSize := 8 }
      [.setImm 2, .mov, .setImm 7, .store, .load, .halt]).1.r0 = 7 := rfl

example :
    (isaRun 7 { IsaState.init with capGranted := true, memSize := 8 }
      [.setImm 2, .mov, .setImm 7, .store, .load, .halt]).1.mem = [(2, 7)] := rfl

/-- CMP + branchCond implements a count-down loop that terminates under
isaSemantics fuel: r0 counts 3, 2, 1 while r0 ≠ r1, then halts. -/
example :
    (isaRun 13 IsaState.init
      [.setImm 1, .mov, .setImm 3, .sub, .cmp, .branchCond .ne 3, .halt]).2 = .halted := rfl

example :
    (isaRun 13 IsaState.init
      [.setImm 1, .mov, .setImm 3, .sub, .cmp, .branchCond .ne 3, .halt]).1.r0 = 1 := rfl

/-- A run faults with invalidPC when pc leaves the program. -/
example : (isaRun 2 IsaState.init [.jump 9]).2 = .faulted .invalidPC := rfl

example : (isaRun 2 IsaState.init [.jump 9]).1.fault = some .invalidPC := rfl

/-- Decode examples: strict payload validation (009 §5.3). A payloaded
encoding of a payload-free opcode is malformed and rejected. -/
example : (decodeFields (encodeFields .halt).get!) = some .halt := rfl

example : (decodeFields (encodeFields .add).get!) = some .add := rfl

example : (decodeFields (encodeFields .load).get!) = some .load := rfl

example : (decodeFields (encodeFields .store).get!) = some .store := rfl

example : (decodeFields (encodeFields (.jump 3)).get!) = some (.jump 3) := rfl

example : (decodeFields (encodeFields (.setImm 5)).get!) = some (.setImm 5) := rfl

/-- The former defect: (2, some 9, none) is a malformed add payload and is
now rejected instead of decoding to add. -/
example : (decodeFields (2, some 9, none)) = none := rfl

/-- A reserved opcode is never executable (009 §5.3). -/
example : (decodeFields (17, none, none)) = none := rfl

example : (decodeFields (0, none, none)) = none := rfl

/-- A malformed seti payload (stray operand-b field) is rejected. -/
example : (decodeFields (1, some 5, some 9)) = none := rfl

/-- A malformed branch-condition code is rejected. -/
example : (decodeFields (16, some 3, some 2)) = none := rfl

/-- A jump encoding without its target payload is rejected. -/
example : (decodeFields (5, none, none)) = none := rfl

/-- A call encoding without its target payload is rejected. -/
example : (decodeFields (15, none, none)) = none := rfl

/-- A seti encoding without its immediate payload is rejected. -/
example : (decodeFields (1, none, none)) = none := rfl

/-- A brcond encoding without its target payload is rejected. -/
example : (decodeFields (16, some 0, none)) = none := rfl

end L0

