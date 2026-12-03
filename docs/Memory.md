# Memory

## Abstract

The memory architecture and memory-safety model: addresses versus references, allocation identity with generations and the free/active/released allocation lifecycle, capability-based permissions with positions and capability derivation, bounds checking, use-after-free and double-free detection, initialization tracking, the no-forged-capabilities rule, positional authorized mutation with the frame condition, release with generation invalidation, and the memory-fault taxonomy. The module formalizes design.md L0-FOUNDATION-010. Inputs are the declared data described below; outputs are the deterministic checkers, classifications, and theorems listed, all total functions over Lean 4 core types.

## Formal Definitions

```lean
structure MemAddr where
  value : Nat

structure AllocId where
  id : Nat
  generation : Nat

structure MemPerm where
  canRead : Bool
  canWrite : Bool

def MemPerm.subset (a b : MemPerm) : Prop

structure MemCap where
  alloc : AllocId
  base : Nat
  bound : Nat
  pos : Nat
  perm : MemPerm
  alive : Bool

def MemCap.ok (c : MemCap) : Bool

inductive AllocState where
  | free
  | active
  | released

structure MemAlloc where
  ident : AllocId
  start : Nat
  fin : Nat
  state : AllocState
  initialized : Bool
  content : List Nat

structure MemStore where
  allocs : List MemAlloc
  nextId : Nat
  nextGen : Nat

def memAlloc (st : MemStore) (size : Nat) (zeroFill : Bool) : MemStore × MemCap

def capDerive (c : MemCap) (lo hi pos : Nat) (perm : MemPerm) : Option MemCap

inductive MemAccessResult where
  | value : Nat -> MemAccessResult
  | fault : String -> MemAccessResult

def memAccess (st : MemStore) (c : MemCap) (addr : MemAddr) : MemAccessResult

def memWrite (st : MemStore) (c : MemCap) (addr : MemAddr) (v : Nat) :
    MemAccessResult × MemStore

def memRelease (st : MemStore) (c : MemCap) : Except MemFault MemStore

inductive MemFault where
  | outOfBounds
  | noPermission
  | uninitializedRead
  | lifetimeViolation
  | forgedCapability
  | useAfterFree
  | doubleFree

def MemAccessResult.faultKind : MemAccessResult -> Option MemFault
```

- `MemAddr.value : Nat` is a numerical address and never itself a memory authority (MEM-01).
- `AllocId` pairs a unique `id : Nat` with a `generation : Nat` (MEM-02).
- `MemPerm` carries `canRead`/`canWrite` flags; `MemPerm.subset : MemPerm -> MemPerm -> Prop` states that every permission of a derived capability is granted by its parent.
- `MemCap` authorizes the allocation `alloc : AllocId` over the byte bounds `[base, bound)` with current position `pos : Nat`, permissions `perm : MemPerm`, and the validity flag `alive : Bool`. The position `pos = bound` is the one-past-the-end position: representable for comparisons and iteration termination, never dereferenceable.
- `MemCap.ok : MemCap -> Bool` requires bounds ordered, the position within `[base, bound]` (one-past-the-end allowed), and the capability live.
- `AllocState` is the allocation lifecycle: `free` (reusable storage carrying no authority), `active`, `released`.
- `MemAlloc` records identity, extent `[start, fin)`, lifecycle `state : AllocState`, the `initialized` flag, and the byte `content : List Nat`.
- `MemStore` holds `allocs : List MemAlloc` plus the identity minting counters `nextId : Nat` and `nextGen : Nat`.
- `memAlloc : MemStore -> Nat -> Bool -> MemStore × MemCap` mints a fresh identity, marks the region active, and returns the initial capability.
- `capDerive : MemCap -> Nat -> Nat -> Nat -> MemPerm -> Option MemCap` returns a narrowed sub-capability `base ≤ lo ≤ pos ≤ hi ≤ bound` with permission subset, or `none` when the request would widen.
- `memAccess : MemStore -> MemCap -> MemAddr -> MemAccessResult` returns a value or an explicit fault string.
- `memWrite` returns `MemAccessResult × MemStore`: the result and the updated store (frame condition for all other positions).
- `memRelease : MemStore -> MemCap -> Except MemFault MemStore` ends the allocation's lifetime.
- `MemAccessResult.faultKind : MemAccessResult -> Option MemFault` maps access fault strings into the taxonomy (for example "use-after-free" to `useAfterFree`, "capability-dead" to `lifetimeViolation`).

## Algorithm

1. `memAccess` checks, in order: capability well-formedness (`capability-dead`), read permission (`no-read-permission`), containment (`out-of-bounds`), allocation lookup (`unknown-allocation`), lifecycle and generation match (`use-after-free` for a released allocation or a stale (id, generation) capability), initialization (`uninitialized`), then reads the addressed byte. O(allocations).
2. `memWrite` performs the same gate with write permission, then rewrites the byte at position `addr - base` within the allocation's content and sets `initialized`; all other positions are unchanged. O(allocations).
3. `memRelease` marks the record `released`, bumps its generation, and invalidates its bytes; a second release of the same allocation faults `doubleFree`, a release of a free slot, an unknown allocation, or through a stale-generation capability faults `lifetimeViolation`. O(allocations).
4. `capDerive` validates the narrowing condition and permission subset in O(1) and returns the derived record.
5. `MemAccessResult.faultKind` is an O(1) pattern match.

## Invariants

1. Every access is contained in the capability's authorized region (memAccess_oob for the out-of-bounds case).
2. A dead capability faults even for in-bounds addresses (memAccess_dead).
3. Uninitialized bytes are never readable as values (example-checked).
4. Integer arithmetic cannot create authority: only a capability record grants access (MEM-10).
5. Allocation mints unique identities (memAlloc_unique).
6. Release marks the allocation released and bumps its generation, so every capability still bearing the old (id, generation) fails validation with use-after-free; re-releasing faults doubleFree; repeated release is never silent (memRelease).
7. Capability derivation cannot widen: every successful derivation stays inside the parent's bounds and its permissions are a subset of the parent's (capDerive_narrows, design.md 010 §6.5).
8. The one-past-the-end position `pos = bound` is representable by MemCap.ok but is not dereferenceable: an access at the upper bound faults out-of-bounds.

## Integration Points

Depends on: L0.Basic, L0.Diag. Depended on by: the root module L0.lean (re-exported; no other L0 module imports Memory directly).

Cross-module signatures:

- `L0.memAlloc (st : MemStore) (size : Nat) (zeroFill : Bool) : MemStore × MemCap` — allocation entry point.
- `L0.memAccess (st : MemStore) (c : MemCap) (addr : MemAddr) : MemAccessResult` — the checked read.
- `L0.memWrite (st : MemStore) (c : MemCap) (addr : MemAddr) (v : Nat) : MemAccessResult × MemStore` — authorized mutation.
- `L0.memRelease (st : MemStore) (c : MemCap) : Except MemFault MemStore` — lifetime end with typed faults.
- `L0.capDerive (c : MemCap) (lo hi pos : Nat) (perm : MemPerm) : Option MemCap` — non-widening derivation.

## Known Limitations

- The model is a total function over explicit capability records; runtime enforcement is the counterpart of proof-based safety claims.
- Content is a list of declared values; byte-level aliasing and concurrent consistency are future specifications (012/013).
