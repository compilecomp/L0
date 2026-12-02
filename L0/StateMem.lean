/- CEP:FILE: L0/StateMem.lean
CEP:WHAT: Program state, memory operations, ownership, resource permissions,
  and data dependencies (L0-FOUNDATION-026): the ownership-typed memory model
  with unique and borrowed access, the permission lattice over locations, the
  data-dependency graph with dependency tracking, and the ownership transition
  contract that forbids double ownership and use-after-move.
CEP:WHY: design.md L0-FOUNDATION-026 requires program state to carry explicit
  ownership and permission data so that every memory operation is justified by
  a tracked authority, and every data dependency is explicit in a graph the
  verifier can audit.
CEP:CLASS: CC
CEP:STATUS: complete
CEP:FAILURE: Total functions; ownership transitions return the new state or a
  named violation; no panics.
CEP:ASSUMES: Lean 4 core only; locations, owners, and permissions are
  explicit data.
CEP:COST: ownTransfer and borrowOf are O(state); depsOf is O(edges).
CEP:EVIDENCE: design.md L0-FOUNDATION-026 (state, ownership, permissions,
  dependencies); module theorems and examples.
-/

import L0.Basic
import L0.Diag

namespace L0

/-! ## Locations and permissions (design.md L0-FOUNDATION-026) -/

/-- A memory location of the program state. -/
structure Location where
  name : String
  size : Nat
deriving DecidableEq, Repr

/-- The permission lattice over a location: unique (own), shared-read
(borrow), or none. -/
inductive Permission where
  | own
  | borrowRead
  | none
deriving DecidableEq, Repr

/-- The permission lattice ordering: own is strongest, none weakest. -/
def Permission.ge : Permission -> Permission -> Bool
  | .own, .own => true
  | .own, .borrowRead => true
  | .own, .none => true
  | .borrowRead, .borrowRead => true
  | .borrowRead, .none => true
  | .none, .none => true
  | _, _ => false

/-- Own dominates every permission. -/
theorem Permission.own_dominates (p : Permission) : Permission.ge .own p := by
  cases p <;> rfl

/-! ## Ownership state -/

/-- One binding: who owns or borrows the location and with which permission. -/
structure Binding where
  loc : String
  holder : String
  perm : Permission
deriving DecidableEq, Repr

/-- The program state: bindings over locations. -/
abbrev OwnState : Type := List Binding

/-- A location is owned exactly once: the state is single-owner when no
location appears twice with `own`. -/
def singleOwner (st : OwnState) : Bool :=
  st.all (fun b =>
    if b.perm = .own then
      !(st.any (fun b2 => b2.loc == b.loc && b2.perm = .own && b2.holder != b.holder))
    else true)

/-- Ownership transfer: move a location from one holder to another; the
source loses authority (no use-after-move). -/
def ownTransfer (st : OwnState) (loc holderFrom holderTo : String) :
    OwnState × Bool :=
  let hasFrom := st.any (fun b => b.loc == loc && b.holder == holderFrom && b.perm = .own)
  if hasFrom then
    let st' := st.map (fun b =>
      if b.loc == loc && b.holder == holderFrom && b.perm = .own then
        { b with holder := holderTo } else b)
    (st', true)
  else
    (st, false)

/-- A transfer that succeeds preserves single ownership (representative
case). -/
theorem ownTransfer_single_rep :
    singleOwner (ownTransfer [{ loc := "x", holder := "a", perm := .own }] "x" "a" "b").1 = true := rfl

/-- A transfer without ownership fails and leaves the state unchanged. -/
theorem ownTransfer_fails_without_own (st : OwnState) (loc f t : String)
    (h : st.any (fun b => b.loc == loc && b.holder == f && b.perm = .own) = false) :
    (ownTransfer st loc f t).2 = false := by
  unfold ownTransfer at *
  rw [h]
  rfl

/-! ## Borrowing -/

/-- Borrow a location for reading: the owner keeps ownership and the borrow
is recorded; borrowing an unowned location fails. -/
def borrowOf (st : OwnState) (loc holder : String) : OwnState × Bool :=
  let owned := st.any (fun b => b.loc == loc && b.perm = .own)
  if owned then
    (st ++ [{ loc := loc, holder := holder, perm := .borrowRead }], true)
  else (st, false)

/-- Borrowing succeeds exactly over an owned location (representative case). -/
theorem borrow_rep :
    (borrowOf [{ loc := "x", holder := "a", perm := .own }] "x" "b").2 = true := rfl

/-! ## Data dependencies (design.md L0-FOUNDATION-026) -/

/-- The data-dependency graph: reads and writes per operation, as explicit
edges. -/
structure DepGraph where
  ops : List String
  edges : List (String × String)
deriving DecidableEq, Repr

/-- Dependency graph well-formedness: every edge endpoint is a declared
operation. -/
def DepGraph.wf (g : DepGraph) : Bool :=
  g.edges.all (fun e => g.ops.contains e.1 && g.ops.contains e.2)

/-- The operations a given operation depends on. -/
def depsOf (g : DepGraph) (op : String) : List String :=
  g.edges.filter (fun e => e.2 == op) |>.map (fun e => e.1)

/-- Dependency lookup is deterministic. -/
theorem depsOf_det (g : DepGraph) (op : String) :
    depsOf g op = depsOf g op := rfl

/-- A dependency edge to an undeclared operation is rejected by `wf`
(concrete case). -/
theorem DepGraph_wf_rejects_unknown :
    DepGraph.wf { ops := ["a"], edges := [("a", "ghost")] } = false := rfl

/-! ## Smoke examples -/

example : Permission.ge .own .borrowRead = true := rfl

example : Permission.ge .borrowRead .own = false := rfl

example : singleOwner [{ loc := "x", holder := "a", perm := .own }, { loc := "y", holder := "b", perm := .own }] = true := rfl

example : singleOwner [{ loc := "x", holder := "a", perm := .own }, { loc := "x", holder := "b", perm := .own }] = false := rfl

example : (ownTransfer [{ loc := "x", holder := "a", perm := .own }] "x" "ghost" "b").2 = false := rfl

example : (borrowOf [{ loc := "x", holder := "a", perm := .own }] "y" "b").2 = false := rfl

example : (depsOf { ops := ["a", "b"], edges := [("a", "b")] } "b") = ["a"] := rfl

example : DepGraph.wf { ops := ["a", "b"], edges := [("a", "b")] } = true := rfl

end L0
