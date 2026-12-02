# Memory

## Abstract

The memory architecture and memory-safety model: addresses versus references, allocation identity with generations, capability-based permissions, bounds checking, initialization tracking, the no-forged-capabilities rule, positional authorized mutation with the frame condition, release, and the memory-fault taxonomy. The module formalizes design.md L0-FOUNDATION-010. Inputs are the declared data described below; outputs are the deterministic checkers, classifications, and theorems listed, all total functions over Lean 4 core types.

## Formal Definitions

- `MemAddr`
- `AllocId`
- `MemPerm`
- `MemCap`
- `MemCap.ok`
- `MemAlloc`
- `MemStore`
- `memAlloc`
- `memAccess`
- `MemAccessResult`
- `memWrite`
- `memRelease`
- `MemFault`
- `MemAccessResult.faultKind`

## Algorithm

memAccess and memWrite are O(allocations); memWrite writes at the addressed position (addr minus base) and leaves all other positions unchanged (the frame condition); memAlloc is O(allocations) and mints unique identities; the fault mapping is O(1).

## Invariants

1. Every access is contained in the capability's authorized region (memAccess_oob for the out-of-bounds case).
2. A dead capability faults even for in-bounds addresses (memAccess_dead).
3. Uninitialized bytes are never readable as values (example-checked).
4. Integer arithmetic cannot create authority: only a capability record grants access (MEM-10).
5. Allocation mints unique identities (memAlloc_unique).

## Integration Points

Depends on: L0.Basic, L0.Diag. Depended on by: root module.

## Known Limitations

- The model is a total function over explicit capability records; runtime enforcement is the counterpart of proof-based safety claims.
- Content is a list of declared values; byte-level aliasing and concurrent consistency are future specifications (012/013).
