# ISA

## Abstract

The formal ISA and instruction semantics: the instruction set as an inductive type over the spec's families, the operand model with addressing modes, the field-level encoding and decoding functions over the declared opcode registry, and the deterministic semantics function from instructions to state effects. The module formalizes design.md L0-FOUNDATION-008/009. Inputs are the declared data described below; outputs are the deterministic checkers, classifications, and theorems listed, all total functions over Lean 4 core types.

## Formal Definitions

- `IsaInstr`
- `IsaInstr.mnemonicOf`
- `AddrMode`
- `Operand`
- `opcodeRegistry`
- `encodeFields`
- `decodeFields`
- `IsaState`
- `isaSemantics`

## Algorithm

encode and decode are O(1); isaSemantics is O(1) per instruction over the small state.

## Invariants

1. Encode-then-decode round-trips for payload-bearing instruction forms (encode_decode_roundtrip).
2. The semantics function is deterministic (isaSemantics_det).
3. A halted ISA state is terminal: no instruction clears the halt flag (isa_halt_terminal).
4. Capability-less memory access faults with an explicit invalid-address diagnosis.

## Integration Points

**Depends on:** see below.
**Depended on by:** see below.

Depends on: L0.Basic, L0.Diag. Depended on by: root module.

## Known Limitations

- Exact opcode byte assignments and container layout are the representation profile's business (design.md 10968 note); the encodings here are field-faithful with declared registry entries.
- The ISA state mirrors L0.Machine by convention; the two files are intentionally independent.
