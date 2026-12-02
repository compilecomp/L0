# Machine

## Abstract

The abstract machine architecture and execution semantics: the machine state with registers, memory capability handle, program counter, halt and fault flags, and resource meters; the deterministic single-step transition with the fault taxonomy; halt and trap conditions; and the fuel-bounded run function. The module formalizes design.md L0-FOUNDATION-007. Inputs are the declared data described below; outputs are the deterministic checkers, classifications, and theorems listed, all total functions over Lean 4 core types.

## Formal Definitions

- `MachineState`
- `MachineState.init`
- `regRead`
- `regWrite`
- `MachineFault`
- `MachineInstr`
- `machineTrans`
- `RunOutcome`
- `machineRun`

## Algorithm

machineTrans is O(registers); machineRun is O(fuel * step); register writes are O(registers).

## Invariants

1. A halted machine stays halted under register writes (halted_stays) and under any run with fuel (machineRun_halted).
2. The transition function is deterministic (machineTrans_det).
3. A successful seti step advances the program counter by exactly one (machineStep_pc_seti).
4. Every abnormal transition names its fault; no transition is silent.

## Integration Points

**Depends on:** see below.
**Depended on by:** see below.

Depends on: L0.Basic, L0.Diag. Depended on by: root module. The ISA module mirrors the state shape by convention (independent definitions).

## Known Limitations

- The memory capability handle is opaque; the byte-level memory model lives in L0.Memory.
- Register values are natural numbers; wide-integer and floating-point representation profiles are future work per the spec.
