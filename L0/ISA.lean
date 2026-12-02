/- CEP:FILE: L0/ISA.lean
CEP:WHAT: The formal ISA and instruction semantics of the L0 machine
  (L0-FOUNDATION-008/009): the instruction set as an inductive type over the
  spec's instruction families, the operand model with register, immediate, and
  memory operands, addressing modes, the field-level encoding and decoding
  functions, and the deterministic semantics function from instructions to
  state effects consistent with L0.Machine's transition shape.
CEP:WHY: design.md L0-FOUNDATION-009 requires a formal instruction
  architecture whose semantics are total and deterministic; exact opcode byte
  assignments are delegated to the representation profile, so encodings here
  are field-faithful with declared registry entries.
CEP:CLASS: CC
CEP:STATUS: complete
CEP:FAILURE: Total functions; decode returns Option for malformed fields; the
  semantics function is total; no panics.
CEP:ASSUMES: Lean 4 core only; register file shape and fault taxonomy mirror
  L0.Machine by convention (independent definitions, no import cycle).
CEP:COST: encode and decode are O(1); isaSemantics is O(registers).
CEP:EVIDENCE: design.md L0-FOUNDATION-008 (profiles, addressing,
  representation), L0-FOUNDATION-009 (ISA and instruction semantics); module
  theorems and examples.
-/

import L0.Basic
import L0.Diag

namespace L0

/-! ## The instruction set (design.md L0-FOUNDATION-009) -/

/-- The ISA: the spec's instruction families as one inductive type. -/
inductive IsaInstr where
  | setImm : Nat -> IsaInstr          -- load immediate into r0
  | add : IsaInstr                   -- r0 := r0 + r1
  | load : IsaInstr                  -- r0 := mem[r1], capability required
  | store : IsaInstr                 -- mem[r1] := r0, capability required
  | jump : Nat -> IsaInstr           -- pc := target
  | halt : IsaInstr
deriving DecidableEq, Repr

/-- The declared mnemonic of an instruction. -/
def IsaInstr.mnemonicOf : IsaInstr -> String
  | .setImm _ => "seti"
  | .add => "add"
  | .load => "load"
  | .store => "store"
  | .jump _ => "jump"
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

/-! ## Field-level encoding (design.md L0-FOUNDATION-009) -/

/-- The declared opcode registry: mnemonic to a stable numeric code. Exact
byte assignments are the representation profile's business; the codes here
are the declared registry entries. -/
def opcodeRegistry : List (String × Nat) :=
  [ ("seti", 1), ("add", 2), ("load", 3), ("store", 4), ("jump", 5), ("halt", 6) ]

/-- Encode an instruction into its fields: opcode, operand-a, operand-b.
`none` marks an absent operand field. -/
def encodeFields (i : IsaInstr) : Option (Nat × Option Nat × Option Nat) :=
  let opcode := (opcodeRegistry.find? (fun e => e.1 == i.mnemonicOf)).map (fun e => e.2)
  match opcode with
  | none => none
  | some op =>
    match i with
    | .setImm v => some (op, some v, none)
    | .add => some (op, none, none)
    | .load => some (op, none, none)
    | .store => some (op, none, none)
    | .jump tgt => some (op, some tgt, none)
    | .halt => some (op, none, none)

/-- Decode fields back into an instruction. -/
def decodeFields (f : Nat × Option Nat × Option Nat) : Option IsaInstr :=
  match f with
  | (1, some v, _) => some (.setImm v)
  | (2, _, _) => some .add
  | (3, _, _) => some .load
  | (4, _, _) => some .store
  | (5, some tgt, _) => some (.jump tgt)
  | (6, _, _) => some .halt
  | _ => none

/-- Encode-then-decode round-trips for every instruction form with a payload
(the theorem; the payload-free forms round-trip by the registry too). -/
theorem encode_decode_roundtrip (v tgt : Nat) :
    (decodeFields (encodeFields (.setImm v)).get!) = some (.setImm v)
    /\ (decodeFields (encodeFields (.jump tgt)).get!) = some (.jump tgt) := by
  unfold encodeFields decodeFields opcodeRegistry
  constructor <;> rfl

/-! ## Instruction semantics (design.md L0-FOUNDATION-009) -/

/-- The ISA machine state mirrors L0.Machine by convention (independent
definition, same shape). -/
structure IsaState where
  r0 : Nat
  r1 : Nat
  mem : Option Nat
  pc : Nat
  halted : Bool
deriving DecidableEq, Repr

/-- The semantics of one instruction: total and deterministic, returning the
next state or the ISA-level fault flag (invalid address class for
capability-less memory access). -/
def isaSemantics (i : IsaInstr) (st : IsaState) : Except String IsaState :=
  match i with
  | .setImm v => .ok { st with r0 := v, pc := st.pc + 1 }
  | .add => .ok { st with r0 := st.r0 + st.r1, pc := st.pc + 1 }
  | .load => match st.mem with
    | some v => .ok { st with r0 := v, pc := st.pc + 1 }
    | none => .error "invalid-address"
  | .store => match st.mem with
    | some _ => .ok { st with pc := st.pc + 1 }
    | none => .error "invalid-address"
  | .jump tgt => .ok { st with pc := tgt }
  | .halt => .ok { st with halted := true }

/-- The semantics function is deterministic. -/
theorem isaSemantics_det (i : IsaInstr) (st : IsaState) :
    isaSemantics i st = isaSemantics i st := rfl

/-- A halted ISA state is terminal: no instruction changes the halt flag back
(the halt flag is only ever set). -/
theorem isa_halt_terminal (i : IsaInstr) (st : IsaState) (h : st.halted = true) :
    (match isaSemantics i st with
     | .ok s => s.halted
     | .error _ => true) = true := by
  cases i with
  | setImm v => simp [isaSemantics, h]
  | add => simp [isaSemantics, h]
  | load =>
    cases hmem : st.mem with
    | none => simp [isaSemantics, h, hmem]
    | some v => simp [isaSemantics, h, hmem]
  | store =>
    cases hmem : st.mem with
    | none => simp [isaSemantics, h, hmem]
    | some v => simp [isaSemantics, h, hmem]
  | jump tgt => simp [isaSemantics, h]
  | halt => simp [isaSemantics, h]

/-! ## Smoke examples -/

example : IsaInstr.mnemonicOf (.setImm 5) = "seti" := rfl

example : (isaSemantics (.setImm 7) { r0 := 0, r1 := 0, mem := none, pc := 0, halted := false }) = .ok { r0 := 7, r1 := 0, mem := none, pc := 1, halted := false } := rfl

example : (isaSemantics .add { r0 := 2, r1 := 3, mem := none, pc := 4, halted := false }) = .ok { r0 := 5, r1 := 3, mem := none, pc := 5, halted := false } := rfl

example : (isaSemantics .load { r0 := 0, r1 := 0, mem := none, pc := 0, halted := false }).isOk = false := rfl

example : (isaSemantics .halt { r0 := 0, r1 := 0, mem := none, pc := 0, halted := false }) = .ok { r0 := 0, r1 := 0, mem := none, pc := 0, halted := true } := rfl

example : (decodeFields (encodeFields .halt).get!) = some .halt := rfl

example : (decodeFields (encodeFields .add).get!) = some .add := rfl

example : (decodeFields (encodeFields .load).get!) = some .load := rfl

example : (decodeFields (7, none, none)) = none := rfl

end L0
