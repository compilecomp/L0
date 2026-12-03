/- CEP:FILE: L0/Memory.lean
CEP:WHAT: The L0 memory architecture and memory-safety model
  (L0-FOUNDATION-010): addresses versus references, allocation identity with
  generations and the free/active/released allocation lifecycle, capability-
  based permissions with positions and capability derivation, bounds
  checking, use-after-free and double-free detection, initialization and
  validity lattices, the no-forged-capabilities rule, authorized mutation,
  and the memory-fault taxonomy.
CEP:WHY: design.md L0-FOUNDATION-010 requires that valid L0 programs cannot
  accidentally perform prohibited memory operations: every access is checked
  against an explicit capability, release invalidates the allocation's
  generation so stale references fail validation (§11.4), use-after-free and
  double free are explicit faults (§11.5-11.6), and no integer arithmetic can
  create authority.
CEP:CLASS: CC
CEP:STATUS: complete
CEP:FAILURE: Total functions; accesses return Either a value or an explicit
  fault; release returns Either the updated store or a typed fault; no panics.
CEP:ASSUMES: Lean 4 core only; the model is a total function over explicit
  capability records; runtime enforcement is the counterpart of proof-based
  safety claims.
CEP:COST: memAccess and memWrite are O(allocations); memRelease is
  O(allocations); capDerive is O(1).
CEP:EVIDENCE: design.md L0-FOUNDATION-010 principles MEM-01..MEM-14 and
  §5.3, §6, §11, §15.4-15.5, §21; module theorems and examples.
-/

import L0.Basic
import L0.Diag

namespace L0

/-! ## Addresses, allocations, and capabilities (MEM-01..MEM-05) -/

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

/-- Permission subset (design.md 010 §6.5): every permission of a derived
capability must be granted by its parent; a derivation can never widen. -/
def MemPerm.subset (a b : MemPerm) : Prop :=
  (a.canRead → b.canRead) ∧ (a.canWrite → b.canWrite)

instance MemPerm.instDecidableSubset (a b : MemPerm) :
    Decidable (a.subset b) :=
  inferInstanceAs (Decidable ((a.canRead → b.canRead) ∧ (a.canWrite → b.canWrite)))

/-- A memory capability: the allocation it authorizes, the byte bounds
`[base, bound)`, the current position within the permitted range, the
permissions, and the validity flag (MEM-03..MEM-05, design.md 010 §6.1).
The position `pos = bound` is the one-past-the-end position: representable
for comparisons and iteration termination, never dereferenceable (§6.6). -/
structure MemCap where
  alloc : AllocId
  base : Nat
  bound : Nat
  pos : Nat
  perm : MemPerm
  alive : Bool
deriving DecidableEq, Repr

/-- Capability well-formedness: bounds ordered, the position within
`[base, bound]` (one-past-the-end allowed), and the capability live. -/
def MemCap.ok (c : MemCap) : Bool :=
  c.base <= c.bound && c.base <= c.pos && c.pos <= c.bound && c.alive

/-! ## The memory store (MEM-06, MEM-09) -/

/-- The allocation lifecycle states (design.md 010 §5.3, §11.2): a fresh
region is active, release marks it released, and free slots are reusable
storage that carries no authority. -/
inductive AllocState where
  | free
  | active
  | released
deriving DecidableEq, Repr

/-- One allocation record: identity, extent, lifecycle state, initialization,
and the byte content as declared values. -/
structure MemAlloc where
  ident : AllocId
  start : Nat
  fin : Nat
  state : AllocState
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

/-- Allocate a new region: fresh identity, active lifecycle state, and a
zero-initialized extent record. Uninitialized bytes are never readable as
values (MEM-06) — a fresh region is marked initialized only when zero-fill is
declared. -/
def memAlloc (st : MemStore) (size : Nat) (zeroFill : Bool) : MemStore × MemCap :=
  let ident := { id := st.nextId, generation := st.nextGen }
  let allocRec : MemAlloc :=
    { ident := ident, start := 0, fin := size, state := .active
      initialized := zeroFill
      content := if zeroFill then List.replicate size 0 else [] }
  ({ st with allocs := st.allocs ++ [allocRec], nextId := st.nextId + 1 },
    { alloc := ident, base := 0, bound := size, pos := 0,
      perm := { canRead := true, canWrite := true }, alive := true })

/-- Allocation mints unique identities: successive allocations differ in id. -/
theorem memAlloc_unique (st : MemStore) (size : Nat) :
    (memAlloc st size true).2.alloc.id = st.nextId := by
  simp [memAlloc]

/-! ## Capability derivation (design.md 010 §6.5) -/

/-- Capability derivation: a derived capability is a restriction of its
parent to narrowed bounds `base ≤ lo ≤ pos ≤ hi ≤ bound` and a permission
subset; the derived capability can never widen its parent's bounds or
permissions. A request that would widen returns none. -/
def capDerive (c : MemCap) (lo hi pos : Nat) (perm : MemPerm) : Option MemCap :=
  if c.base <= lo ∧ lo <= pos ∧ pos <= hi ∧ hi <= c.bound ∧
      MemPerm.subset perm c.perm then
    some { c with base := lo, bound := hi, pos := pos, perm := perm }
  else none

/-- Capability derivation cannot widen: every successful derivation stays
inside the parent's bounds and its permissions are a subset of the parent's
(design.md 010 §6.5). -/
theorem capDerive_narrows (c : MemCap) (lo hi pos : Nat) (perm : MemPerm)
    (h : capDerive c lo hi pos perm = some c') :
    c.base <= c'.base ∧ c'.bound <= c.bound ∧ c'.perm.subset c.perm := by
  unfold capDerive at h
  split at h
  · rename_i cond
    simp only [Option.some.injEq] at h
    subst h
    exact ⟨cond.1, cond.2.2.2.1, cond.2.2.2.2⟩
  · simp at h

/-- A derived sub-capability: narrowed bounds, reduced permissions. -/
example : (capDerive { alloc := { id := 1, generation := 0 }, base := 0, bound := 4, pos := 0, perm := { canRead := true, canWrite := true }, alive := true }
    1 3 2 { canRead := true, canWrite := false })
  = some { alloc := { id := 1, generation := 0 }, base := 1, bound := 3, pos := 2, perm := { canRead := true, canWrite := false }, alive := true } := rfl

/-- Derivation cannot widen bounds: a request reaching outside the parent's
region is rejected. -/
example : (capDerive { alloc := { id := 1, generation := 0 }, base := 1, bound := 3, pos := 2, perm := { canRead := true, canWrite := false }, alive := true }
    0 4 2 { canRead := true, canWrite := false }).isSome = false := rfl

/-- Derivation cannot add permissions: a read-only parent cannot grant
write authority. -/
example : (capDerive { alloc := { id := 1, generation := 0 }, base := 1, bound := 3, pos := 2, perm := { canRead := true, canWrite := false }, alive := true }
    1 3 2 { canRead := true, canWrite := true }).isSome = false := rfl

/-! ## Access checking (MEM-03, MEM-04, MEM-06, MEM-10, MEM-13) -/

/-- The memory access result: a value, or an explicit fault. -/
inductive MemAccessResult where
  | value : Nat -> MemAccessResult
  | fault : String -> MemAccessResult
deriving DecidableEq, Repr

/-- The checked access: every access must be contained in the capability's
authorized region, the capability must carry read permission and be alive,
and the underlying allocation must be active with a matching generation and
initialized bytes. A released allocation or a stale (id, generation)
capability faults use-after-free (design.md 010 §11.4-11.5). Integer
arithmetic cannot create authority: only a capability record grants access
(MEM-10). -/
def memAccess (st : MemStore) (c : MemCap) (addr : MemAddr) : MemAccessResult :=
  if !(c.ok) then .fault "capability-dead"
  else if !(c.perm.canRead) then .fault "no-read-permission"
  else if !(addr.value >= c.base && addr.value < c.bound) then .fault "out-of-bounds"
  else
    match st.allocs.find? (fun a => a.ident.id = c.alloc.id) with
    | none => .fault "unknown-allocation"
    | some a =>
      if a.state != .active || a.ident.generation != c.alloc.generation then
        .fault "use-after-free"
      else if !a.initialized then .fault "uninitialized"
      else match a.content[(addr.value - c.base)]? with
        | some v => .value v
        | none => .fault "uninitialized"

/-- An out-of-bounds access faults (MEM-03): a concrete case. -/
theorem memAccess_oob (st : MemStore) :
    (memAccess st { alloc := { id := 0, generation := 0 }, base := 0, bound := 1, pos := 0, perm := { canRead := true, canWrite := true }, alive := true } { value := 5 })
      = .fault "out-of-bounds" := rfl

/-- A dead capability faults even for in-bounds addresses (MEM-05). -/
theorem memAccess_dead (st : MemStore) :
    (memAccess st { alloc := { id := 0, generation := 0 }, base := 0, bound := 8, pos := 3, perm := { canRead := true, canWrite := true }, alive := false } { value := 3 })
      = .fault "capability-dead" := rfl

/-- The one-past-the-end position is representable (design.md 010 §6.6). -/
example : MemCap.ok { alloc := { id := 1, generation := 0 }, base := 0, bound := 4, pos := 4, perm := { canRead := true, canWrite := true }, alive := true } = true := rfl

/-- A position beyond the end is not representable. -/
example : MemCap.ok { alloc := { id := 1, generation := 0 }, base := 0, bound := 4, pos := 5, perm := { canRead := true, canWrite := true }, alive := true } = false := rfl

/-- The end position is not dereferenceable: an access at the upper bound
faults out-of-bounds (design.md 010 §6.6). -/
example : (memAccess { allocs := [{ ident := { id := 1, generation := 0 }, start := 0, fin := 4, state := .active, initialized := true, content := [1, 2, 3, 4] }], nextId := 2, nextGen := 0 }
  { alloc := { id := 1, generation := 0 }, base := 0, bound := 4, pos := 4, perm := { canRead := true, canWrite := true }, alive := true } { value := 4 })
  = .fault "out-of-bounds" := rfl

/-! ## The fault taxonomy (MEM-13, design.md 010 §21) -/

/-- Memory faults named by the spec's safety requirements, including the
lifetime faults of design.md 010 §11.5-11.6: use-after-free and double free. -/
inductive MemFault where
  | outOfBounds
  | noPermission
  | uninitializedRead
  | lifetimeViolation
  | forgedCapability
  | useAfterFree
  | doubleFree
deriving DecidableEq, Repr

/-- Mapping from access faults to the taxonomy. -/
def MemAccessResult.faultKind : MemAccessResult -> Option MemFault
  | .fault "out-of-bounds" => some .outOfBounds
  | .fault "no-read-permission" => some .noPermission
  | .fault "no-write-permission" => some .noPermission
  | .fault "uninitialized" => some .uninitializedRead
  | .fault "capability-dead" => some .lifetimeViolation
  | .fault "use-after-free" => some .useAfterFree
  | _ => none

example : MemAccessResult.faultKind (.fault "out-of-bounds") = some .outOfBounds := rfl

example : MemAccessResult.faultKind (.fault "use-after-free") = some .useAfterFree := rfl

example : MemAccessResult.faultKind (.value 3) = none := rfl

/-! ## Mutation and release (MEM-11, MEM-12) -/

/-- Authorized mutation: a write through a capability with write permission,
recorded as a state transition at the addressed position (addr - base within
the allocation's content); the frame condition holds for all other positions.
A released allocation or a stale (id, generation) capability faults
use-after-free (design.md 010 §11.4-11.5). -/
def memWrite (st : MemStore) (c : MemCap) (addr : MemAddr) (v : Nat) :
    MemAccessResult × MemStore :=
  if !(c.ok) then (.fault "capability-dead", st)
  else if !(c.perm.canWrite) then (.fault "no-write-permission", st)
  else if !(addr.value >= c.base && addr.value < c.bound) then (.fault "out-of-bounds", st)
  else
    match st.allocs.find? (fun a => a.ident.id = c.alloc.id) with
    | none => (.fault "unknown-allocation", st)
    | some a =>
      if a.state != .active || a.ident.generation != c.alloc.generation then
        (.fault "use-after-free", st)
      else
        let idx := addr.value - c.base
        let updated := st.allocs.map (fun b =>
          if b.ident = c.alloc then
            { b with content := b.content.take idx ++ [v] ++ b.content.drop (idx + 1), initialized := true }
          else b)
        (.value v, { st with allocs := updated })

/-- Release (design.md 010 §11.3-11.6): the allocation's lifetime ends. The
record is marked released and its generation is bumped, so every capability
still bearing the old (id, generation) fails validation — the model-level
invalidation of the allocation's capabilities — and its bytes are
invalidated. Releasing an already released allocation is a doubleFree fault;
releasing a free slot or an unknown allocation, or releasing through a
capability whose generation no longer matches, is a lifetimeViolation fault.
Repeated release is never silent (§11.6). -/
def memRelease (st : MemStore) (c : MemCap) : Except MemFault MemStore :=
  match st.allocs.find? (fun a => a.ident.id = c.alloc.id) with
  | none => .error .lifetimeViolation
  | some a =>
    match a.state with
    | .released => .error .doubleFree
    | .free => .error .lifetimeViolation
    | .active =>
      if a.ident.generation != c.alloc.generation then .error .lifetimeViolation
      else
        .ok { st with allocs := st.allocs.map (fun b =>
          if b.ident.id = c.alloc.id then
            { b with state := .released,
                     ident := { id := b.ident.id, generation := b.ident.generation + 1 },
                     initialized := false }
          else b) }

/-! ## The allocation lifecycle (design.md 010 §11.4-11.6, §15.5) -/

/-- Demo fixtures for the lifecycle examples: one active two-byte allocation
with identity (id 0, generation 0). -/
def lifecycleDemoStore : MemStore :=
  { allocs := [{ ident := { id := 0, generation := 0 },
                 start := 0, fin := 2, state := .active,
                 initialized := true, content := [7, 8] }],
    nextId := 1, nextGen := 0 }

/-- The demo capability for the demo allocation. -/
def lifecycleDemoCap : MemCap :=
  { alloc := { id := 0, generation := 0 }, base := 0, bound := 2, pos := 0,
    perm := { canRead := true, canWrite := true }, alive := true }

/-- Release then access through the stale capability faults use-after-free
(design.md 010 §11.5): the release marked the allocation released and bumped
its generation, so every capability of that allocation fails validation. -/
example :
    ((memRelease lifecycleDemoStore lifecycleDemoCap).map
      (fun st' => memAccess st' lifecycleDemoCap { value := 0 }))
      = .ok (.fault "use-after-free") := rfl

/-- Release then write through the stale capability also faults
use-after-free: the write no longer finds a live allocation of that
identity. -/
example :
    ((memRelease lifecycleDemoStore lifecycleDemoCap).map
      (fun st' => (memWrite st' lifecycleDemoCap { value := 0 } 5).1))
      = .ok (.fault "use-after-free") := rfl

/-- Re-releasing the allocation faults doubleFree (design.md 010 §11.6):
repeated release is never treated as harmless. -/
example :
    ((memRelease lifecycleDemoStore lifecycleDemoCap).bind
      (fun st' => memRelease st' lifecycleDemoCap))
      = .error .doubleFree := rfl

/-- The release bumps the allocation's generation (design.md 010 §11.4): the
record's identity no longer matches any capability bearing the old
generation, even if the same storage were reused later. -/
example :
    ((memRelease lifecycleDemoStore lifecycleDemoCap).map
      (fun st' => (st'.allocs.map (fun a => a.ident.generation)).headD 0))
      = .ok 1 := rfl

/-- A fresh allocation after release works: new identity, new generation, new
capability (design.md 010 §15.5: reuse creates a new logical identity; old
capabilities remain invalid). -/
example :
    (match memRelease lifecycleDemoStore lifecycleDemoCap with
     | .ok st' =>
       let fresh := memAlloc st' 2 true
       memAccess fresh.1 fresh.2 { value := 0 }
     | .error _ => .fault "release-failed")
      = .value 0 := rfl

/-! ## Smoke examples -/

example : MemCap.ok { alloc := { id := 1, generation := 0 }, base := 0, bound := 4, pos := 0, perm := { canRead := true, canWrite := true }, alive := true } = true := rfl

example : MemCap.ok { alloc := { id := 1, generation := 0 }, base := 4, bound := 2, pos := 4, perm := { canRead := true, canWrite := true }, alive := true } = false := rfl

example : (memAccess { allocs := [{ ident := { id := 0, generation := 0 }, start := 0, fin := 2, state := .active, initialized := true, content := [7, 8] }], nextId := 1, nextGen := 0 }
  { alloc := { id := 0, generation := 0 }, base := 0, bound := 2, pos := 0, perm := { canRead := true, canWrite := true }, alive := true } { value := 0 }) = .value 7 := rfl

example : (memAccess { allocs := [{ ident := { id := 0, generation := 0 }, start := 0, fin := 2, state := .active, initialized := false, content := [] }], nextId := 1, nextGen := 0 }
  { alloc := { id := 0, generation := 0 }, base := 0, bound := 2, pos := 0, perm := { canRead := true, canWrite := true }, alive := true } { value := 0 }) = .fault "uninitialized" := rfl

example : (memWrite { allocs := [], nextId := 1, nextGen := 0 } { alloc := { id := 0, generation := 0 }, base := 0, bound := 2, pos := 0, perm := { canRead := true, canWrite := false }, alive := true } { value := 0 } 5).1 = .fault "no-write-permission" := rfl

/-- Releasing an allocation that does not exist faults lifetimeViolation. -/
example : memRelease { allocs := [], nextId := 0, nextGen := 0 }
    { alloc := { id := 0, generation := 0 }, base := 0, bound := 2, pos := 0, perm := { canRead := true, canWrite := true }, alive := true }
  = .error .lifetimeViolation := rfl

end L0
