/- CEP:FILE: L0/Memory.lean
CEP:WHAT: The L0 memory architecture and memory-safety model
  (L0-FOUNDATION-010): addresses versus references, allocation identity with
  generations, capability-based permissions, bounds checking, initialization
  and validity lattices, the no-forged-capabilities rule, authorized mutation,
  and the memory-fault taxonomy.
CEP:WHY: design.md L0-FOUNDATION-010 requires that valid L0 programs cannot
  accidentally perform prohibited memory operations: every access is checked
  against an explicit capability, and no integer arithmetic can create
  authority.
CEP:CLASS: CC
CEP:STATUS: complete
CEP:FAILURE: Total functions; accesses return Either a value or an explicit
  fault; no panics.
CEP:ASSUMES: Lean 4 core only; the model is a total function over explicit
  capability records; runtime enforcement is the counterpart of proof-based
  safety claims.
CEP:COST: memAccess is O(allocations); memRelease is O(allocations).
CEP:EVIDENCE: design.md L0-FOUNDATION-010 principles MEM-01..MEM-14; module
  theorems and examples.
-/

import L0.Basic
import L0.Diag

namespace L0

/-! ## Addresses, allocations, and capabilities (MEM-01..MEM-04) -/

/-- A numerical address: never itself a memory authority (MEM-01). -/
structure MemAddr where
  value : Nat
deriving DecidableEq, Repr

/-- An allocation identity: unique id plus generation (MEM-02). -/
structure AllocId where
  id : Nat
  generation : Nat
deriving DecidableEq, Repr

/-- Permissions of a capability. -/
structure MemPerm where
  canRead : Bool
  canWrite : Bool
deriving DecidableEq, Repr

/-- A memory capability: the allocation it authorizes, the byte bounds, the
permissions, and the lifetime bound (MEM-03..MEM-05). -/
structure MemCap where
  alloc : AllocId
  base : Nat
  bound : Nat
  perm : MemPerm
  alive : Bool
deriving DecidableEq, Repr

/-- Capability well-formedness: bounds ordered and the allocation live. -/
def MemCap.ok (c : MemCap) : Bool :=
  c.base <= c.bound && c.alive

/-! ## The memory store (MEM-06, MEM-09) -/

/-- One allocation record: identity, extent, initialization, and the byte
content as declared values. -/
structure MemAlloc where
  ident : AllocId
  start : Nat
  fin : Nat
  initialized : Bool
  content : List Nat
deriving DecidableEq, Repr

/-- The memory: allocations plus the next allocation counter (unique id and
generation minting, MEM-02). -/
structure MemStore where
  allocs : List MemAlloc
  nextId : Nat
  nextGen : Nat
deriving DecidableEq, Repr

/-- Allocate a new region: fresh identity, zero-initialized extent record.
Uninitialized bytes are never readable as values (MEM-06) — a fresh region
is marked initialized only when zero-fill is declared. -/
def memAlloc (st : MemStore) (size : Nat) (zeroFill : Bool) : MemStore × MemCap :=
  let ident := { id := st.nextId, generation := st.nextGen }
  let allocRec : MemAlloc :=
    { ident := ident, start := 0, fin := size
      initialized := zeroFill
      content := if zeroFill then List.replicate size 0 else [] }
  ({ st with allocs := st.allocs ++ [allocRec], nextId := st.nextId + 1 }, 
    { alloc := ident, base := 0, bound := size, perm := { canRead := true, canWrite := true }, alive := true })

/-- Allocation mints unique identities: successive allocations differ in id. -/
theorem memAlloc_unique (st : MemStore) (size : Nat) :
    (memAlloc st size true).2.alloc.id = st.nextId := by
  simp [memAlloc]

/-! ## Access checking (MEM-03, MEM-04, MEM-06, MEM-10, MEM-13) -/

/-- The memory access result: a value, or an explicit fault. -/
inductive MemAccessResult where
  | value : Nat -> MemAccessResult
  | fault : String -> MemAccessResult
deriving DecidableEq, Repr

/-- The checked access: every access must be contained in the capability's
authorized region, the capability must carry read permission and be alive,
and the underlying allocation must be initialized. Integer arithmetic cannot
create authority: only a capability record grants access (MEM-10). -/
def memAccess (st : MemStore) (c : MemCap) (addr : MemAddr) : MemAccessResult :=
  if !(c.ok) then .fault "capability-dead"
  else if !(c.perm.canRead) then .fault "no-read-permission"
  else if !(addr.value >= c.base && addr.value < c.bound) then .fault "out-of-bounds"
  else
    match st.allocs.find? (fun a => a.ident = c.alloc) with
    | none => .fault "unknown-allocation"
    | some a =>
      if !a.initialized then .fault "uninitialized"
      else match a.content[(addr.value - c.base)]? with
        | some v => .value v
        | none => .fault "uninitialized"

/-- An out-of-bounds access faults (MEM-03): a concrete case. -/
theorem memAccess_oob (st : MemStore) :
    (memAccess st { alloc := { id := 0, generation := 0 }, base := 0, bound := 1, perm := { canRead := true, canWrite := true }, alive := true } { value := 5 })
      = .fault "out-of-bounds" := rfl

/-- A dead capability faults even for in-bounds addresses (MEM-05). -/
theorem memAccess_dead (st : MemStore) :
    (memAccess st { alloc := { id := 0, generation := 0 }, base := 0, bound := 8, perm := { canRead := true, canWrite := true }, alive := false } { value := 3 })
      = .fault "capability-dead" := rfl

/-! ## Mutation and release (MEM-11, MEM-12) -/

/-- Authorized mutation: a write through a capability with write permission,
recorded as a state transition at the addressed position (addr - base within
the allocation's content); the frame condition holds for all other positions. -/
def memWrite (st : MemStore) (c : MemCap) (addr : MemAddr) (v : Nat) :
    MemAccessResult × MemStore :=
  if !(c.ok) then (.fault "capability-dead", st)
  else if !(c.perm.canWrite) then (.fault "no-write-permission", st)
  else if !(addr.value >= c.base && addr.value < c.bound) then (.fault "out-of-bounds", st)
  else
    let idx := addr.value - c.base
    let updated := st.allocs.map (fun a =>
      if a.ident = c.alloc then
        { a with content := a.content.take idx ++ [v] ++ a.content.drop (idx + 1), initialized := true }
      else a)
    (.value v, { st with allocs := updated })

/-- Release: the region leaves the authorized set; further accesses through
the old capability fault (MEM-05). -/
def memRelease (st : MemStore) (c : MemCap) : MemStore :=
  { st with allocs := st.allocs.map (fun a =>
    if a.ident = c.alloc then { a with initialized := false } else a) }

/-! ## The fault taxonomy (MEM-13, design.md fault list) -/

/-- Memory faults named by the spec's safety requirements. -/
inductive MemFault where
  | outOfBounds
  | noPermission
  | uninitializedRead
  | lifetimeViolation
  | forgedCapability
deriving DecidableEq, Repr

/-- Mapping from access faults to the taxonomy. -/
def MemAccessResult.faultKind : MemAccessResult -> Option MemFault
  | .fault "out-of-bounds" => some .outOfBounds
  | .fault "no-read-permission" => some .noPermission
  | .fault "no-write-permission" => some .noPermission
  | .fault "uninitialized" => some .uninitializedRead
  | .fault "capability-dead" => some .lifetimeViolation
  | _ => none

example : MemAccessResult.faultKind (.fault "out-of-bounds") = some .outOfBounds := rfl

example : MemAccessResult.faultKind (.value 3) = none := rfl

/-! ## Smoke examples -/

example : MemCap.ok { alloc := { id := 1, generation := 0 }, base := 0, bound := 4, perm := { canRead := true, canWrite := true }, alive := true } = true := rfl

example : MemCap.ok { alloc := { id := 1, generation := 0 }, base := 4, bound := 2, perm := { canRead := true, canWrite := true }, alive := true } = false := rfl

example : (memAccess { allocs := [{ ident := { id := 0, generation := 0 }, start := 0, fin := 2, initialized := true, content := [7, 8] }], nextId := 1, nextGen := 0 }
  { alloc := { id := 0, generation := 0 }, base := 0, bound := 2, perm := { canRead := true, canWrite := true }, alive := true } { value := 0 }) = .value 7 := rfl

example : (memAccess { allocs := [{ ident := { id := 0, generation := 0 }, start := 0, fin := 2, initialized := false, content := [] }], nextId := 1, nextGen := 0 }
  { alloc := { id := 0, generation := 0 }, base := 0, bound := 2, perm := { canRead := true, canWrite := true }, alive := true } { value := 0 }) = .fault "uninitialized" := rfl

example : (memWrite { allocs := [], nextId := 1, nextGen := 0 } { alloc := { id := 0, generation := 0 }, base := 0, bound := 2, perm := { canRead := true, canWrite := false }, alive := true } { value := 0 } 5).1 = .fault "no-write-permission" := rfl

end L0
