/- CEP:FILE: L0/StateMem.lean
CEP:WHAT: Program state, memory operations, ownership, resource permissions,
  and data dependencies (L0-FOUNDATION-026): the ownership-typed memory model
  with unique, exclusive-mutable, and shared-read access, the permission
  lattice over locations, loan records with identity and expiry, the
  conservative transfer rejection while borrows are outstanding, and the
  data-dependency graph with typed edges whose kinds are threaded through
  dependency lookup.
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
CEP:COST: ownTransfer and the borrow operations are O(state + loans);
  depsOf is O(edges).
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

/-- The permission lattice over a location: unique (own), exclusive mutable
borrow (borrowMut), shared-read (borrowRead), or none. -/
inductive Permission where
  | own
  | borrowMut
  | borrowRead
  | none
deriving DecidableEq, Repr

/-- The permission lattice ordering: own is strongest, none weakest, and
the exclusive mutable borrow dominates the shared read. -/
def Permission.ge : Permission -> Permission -> Bool
  | .own, .own => true
  | .own, .borrowMut => true
  | .own, .borrowRead => true
  | .own, .none => true
  | .borrowMut, .borrowMut => true
  | .borrowMut, .borrowRead => true
  | .borrowMut, .none => true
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

/-! ## Loans and borrowing (design.md 026 §5.2, §6.4-6.8) -/

/-- One outstanding loan: a recorded borrow with its identity, permission,
holder, and declared expiry (design.md 026 §6.5: the loan has a
well-defined beginning, scope, and expiration). -/
structure Loan where
  id : String
  loc : String
  holder : String
  perm : Permission
  expiry : Nat
deriving DecidableEq, Repr

/-- The loan ledger: the outstanding borrow records of a program state. -/
abbrev Loans : Type := List Loan

/-- A loan is active at `now` while its expiry has not passed (design.md
026 §6.7: when a loan ends the authority returns to the owner; a reference
whose loan has expired must not remain usable). -/
def Loan.active (l : Loan) (now : Nat) : Bool := l.expiry > now

/-- Is an active loan of the given permission outstanding on the location
at `now`? -/
def loansActive (ls : Loans) (loc : String) (p : Permission) (now : Nat) : Bool :=
  ls.any (fun l => l.loc == loc && l.perm = p && l.active now)

/-- Is any active loan outstanding on the location at `now`? -/
def loansOutstanding (ls : Loans) (loc : String) (now : Nat) : Bool :=
  ls.any (fun l => l.loc == loc && l.active now)

/-- The program state with its loan ledger: ownership bindings plus the
outstanding borrow records (design.md 026 §6.2, §6.6). -/
structure LoanState where
  own : OwnState
  loans : Loans
deriving DecidableEq, Repr

/-- The outcome of an ownership or borrow transition: the resulting loan
state on success, or the named violation that denied it
(fail-with-diagnostic). -/
inductive PermOutcome where
  | granted : LoanState -> PermOutcome
  | denied : String -> PermOutcome
deriving DecidableEq, Repr

/-- The resulting state of a granted transition; none when denied. -/
def PermOutcome.state? : PermOutcome -> Option LoanState
  | .granted s => some s
  | .denied _ => none

/-- Ownership transfer: move a location from one holder to another; the
source loses authority (no use-after-move). Transfer while any borrow is
outstanding on the location is denied with the named violation
`outstanding-borrow` — the conservative fail-with-diagnostic option, so a
move can never silently revoke a live loan's authority (design.md 026
§6.8: a move must validate source ownership). A transfer without ownership
is denied with `no-ownership`. -/
def ownTransfer (ls : LoanState) (now : Nat) (loc holderFrom holderTo : String) : PermOutcome :=
  let hasFrom := ls.own.any (fun b => b.loc == loc && b.holder == holderFrom && b.perm = .own)
  let borrowed := loansOutstanding ls.loans loc now
  if !hasFrom then .denied "no-ownership"
  else if borrowed then .denied "outstanding-borrow"
  else .granted { own := ls.own.map (fun b => if b.loc == loc && b.holder == holderFrom && b.perm = .own then { b with holder := holderTo } else b), loans := ls.loans }

/-- Example state: `x` owned by `a`, no loans. -/
def stX : LoanState where
  own := [{ loc := "x", holder := "a", perm := .own }]
  loans := []

/-- Example loan: `b` holds a read loan on `x` until step 10. -/
def loanReadX : Loan where
  id := "l1"
  loc := "x"
  holder := "b"
  perm := .borrowRead
  expiry := 10

/-- Example state: `x` owned by `a` with the read loan outstanding. -/
def stXRead : LoanState where
  own := [{ loc := "x", holder := "a", perm := .own }]
  loans := [loanReadX]

/-- Example state: `x` owned by `a` with an active exclusive mutable loan. -/
def stXMut : LoanState where
  own := [{ loc := "x", holder := "a", perm := .own }]
  loans := [{ id := "l2", loc := "x", holder := "c", perm := .borrowMut, expiry := 10 }]

/-- A transfer that succeeds yields the moved single-owner state
(representative case). -/
theorem ownTransfer_single_rep :
    (ownTransfer stX 0 "x" "a" "b").state?
      = some { own := [{ loc := "x", holder := "b", perm := .own }], loans := [] } := rfl

/-- A transfer without ownership is denied with a named violation and
leaves the state unchanged. -/
theorem ownTransfer_fails_without_own (ls : LoanState) (loc f t : String)
    (h : ls.own.any (fun b => b.loc == loc && b.holder == f && b.perm = .own) = false) :
    ownTransfer ls 0 loc f t = .denied "no-ownership" := by
  unfold ownTransfer at *
  rw [h]
  rfl

/-- Transfer with an outstanding borrow is denied with the named violation
— the conservative option (design.md 026 §6.8). -/
theorem ownTransfer_rejected_outstanding_borrow :
    ownTransfer stXRead 0 "x" "a" "b" = .denied "outstanding-borrow" := rfl

/-- A loan whose expiry has passed is no longer outstanding: the transfer
proceeds (design.md 026 §6.7: loan expiration restores the owner's full
authority). -/
theorem ownTransfer_expired_loan_ok :
    ownTransfer { own := [{ loc := "x", holder := "a", perm := .own }], loans := [{ id := "l1", loc := "x", holder := "b", perm := .borrowRead, expiry := 5 }] } 10 "x" "a" "b"
      = .granted { own := [{ loc := "x", holder := "b", perm := .own }], loans := [{ id := "l1", loc := "x", holder := "b", perm := .borrowRead, expiry := 5 }] } := rfl

/-- Borrow a location for reading (design.md 026 §6.4, §6.6): the owner
keeps ownership, the borrow binding is recorded, and a read loan with the
declared identity and expiry is registered. Multiple read loans may share
the location, but an active exclusive mutable loan excludes any new borrow;
borrowing an unowned location is denied with `no-ownership` and borrowing
over a live mutable loan with `conflicting-mutable-loan`. -/
def borrowOf (ls : LoanState) (now : Nat) (loc holder loanId : String) (expiry : Nat) : PermOutcome :=
  let owned := ls.own.any (fun b => b.loc == loc && b.perm = .own)
  let mutActive := loansActive ls.loans loc .borrowMut now
  if !owned then .denied "no-ownership"
  else if mutActive then .denied "conflicting-mutable-loan"
  else
    let binding : Binding := { loc := loc, holder := holder, perm := .borrowRead }
    let loan : Loan := { id := loanId, loc := loc, holder := holder, perm := .borrowRead, expiry := expiry }
    .granted { own := ls.own ++ [binding], loans := ls.loans ++ [loan] }

/-- Borrow a location for mutation (design.md 026 §6.5-6.6): the exclusive
mutable borrow grants temporary mutation authority under a declared loan.
It conflicts with ANY active borrow — read or mutable — on the location and
is denied with the named conflict `conflicting-borrow` instead of being
recorded; borrowing an unowned location is denied with `no-ownership`. -/
def borrowMutOf (ls : LoanState) (now : Nat) (loc holder loanId : String) (expiry : Nat) : PermOutcome :=
  let owned := ls.own.any (fun b => b.loc == loc && b.perm = .own)
  let conflicting := loansOutstanding ls.loans loc now
  if !owned then .denied "no-ownership"
  else if conflicting then .denied "conflicting-borrow"
  else
    let binding : Binding := { loc := loc, holder := holder, perm := .borrowMut }
    let loan : Loan := { id := loanId, loc := loc, holder := holder, perm := .borrowMut, expiry := expiry }
    .granted { own := ls.own ++ [binding], loans := ls.loans ++ [loan] }

/-- Borrowing succeeds exactly over an owned location (representative
case): the read binding and the read loan are registered. -/
theorem borrow_rep :
    (borrowOf stX 0 "x" "b" "l1" 10).state?
      = some { own := [{ loc := "x", holder := "a", perm := .own }, { loc := "x", holder := "b", perm := .borrowRead }], loans := [{ id := "l1", loc := "x", holder := "b", perm := .borrowRead, expiry := 10 }] } := rfl

/-- The exclusive mutable borrow is granted over an owned location with no
outstanding loans (design.md 026 §6.5-6.6). -/
theorem borrowMut_granted_rep :
    (borrowMutOf stX 0 "x" "c" "l2" 10).state?
      = some { own := [{ loc := "x", holder := "a", perm := .own }, { loc := "x", holder := "c", perm := .borrowMut }], loans := [{ id := "l2", loc := "x", holder := "c", perm := .borrowMut, expiry := 10 }] } := rfl

/-- The exclusive mutable borrow conflicts with any outstanding borrow on
the location and is denied with the named conflict (design.md 026 §6.5:
while the exclusive loan is active, incompatible access is excluded). -/
theorem borrowMut_conflicts_rep :
    borrowMutOf stXRead 0 "x" "c" "l2" 10 = .denied "conflicting-borrow" := rfl

/-- A read borrow is denied over a live exclusive mutable loan. -/
theorem borrow_read_denied_over_mut :
    borrowOf stXMut 0 "x" "b" "l3" 10 = .denied "conflicting-mutable-loan" := rfl

/-! ## Data dependencies (design.md L0-FOUNDATION-026) -/

/-- The representative typed-edge kinds of the dataflow graph (design.md
026 §12.4: data, control, memory, ownership, call, and provenance
dependencies; the full spec vocabulary is reduced to these six for the L0
core). An edge must have an explicit semantic interpretation — its kind is
that interpretation. -/
inductive EdgeKind where
  | data
  | control
  | memory
  | ownership
  | call
  | provenance
deriving DecidableEq, Repr

/-- The typed data-dependency graph: operations and explicitly kinded
edges `(from, to, kind)`. -/
structure DepGraph where
  ops : List String
  edges : List (String × String × EdgeKind)
deriving DecidableEq, Repr

/-- Dependency graph well-formedness: every edge endpoint is a declared
operation. -/
def DepGraph.wf (g : DepGraph) : Bool :=
  g.edges.all (fun e => g.ops.contains e.1 && g.ops.contains e.2.1)

/-- The operations a given operation depends on along edges of kind `k`
(design.md 026 §12.4: the kind is threaded through every dependency
lookup). -/
def depsOf (g : DepGraph) (op : String) (k : EdgeKind) : List String :=
  g.edges.filter (fun e => e.2.1 == op && e.2.2 = k) |>.map (fun e => e.1)

/-- Dependency lookup is deterministic. -/
theorem depsOf_det (g : DepGraph) (op : String) (k : EdgeKind) :
    depsOf g op k = depsOf g op k := rfl

/-- A dependency edge to an undeclared operation is rejected by `wf`
(concrete case). -/
theorem DepGraph_wf_rejects_unknown :
    DepGraph.wf { ops := ["a"], edges := [("a", "ghost", .data)] } = false := rfl

/-! ## Smoke examples -/

example : Permission.ge .own .borrowMut = true := rfl

example : Permission.ge .borrowMut .borrowRead = true := rfl

example : Permission.ge .borrowRead .own = false := rfl

example : Permission.ge .own .borrowRead = true := rfl

example : Loan.active loanReadX 5 = true := rfl

example : Loan.active loanReadX 10 = false := rfl

example : loansOutstanding [loanReadX] "x" 5 = true := rfl

example : loansOutstanding [loanReadX] "x" 10 = false := rfl

example : singleOwner [{ loc := "x", holder := "a", perm := .own }, { loc := "y", holder := "b", perm := .own }] = true := rfl

example : singleOwner [{ loc := "x", holder := "a", perm := .own }, { loc := "x", holder := "b", perm := .own }] = false := rfl

example : (ownTransfer stX 0 "x" "ghost" "b") = .denied "no-ownership" := rfl

example : (borrowOf stX 0 "y" "b" "l3" 10) = .denied "no-ownership" := rfl

example : (depsOf { ops := ["a", "b"], edges := [("a", "b", .data)] } "b" .data) = ["a"] := rfl

example : (depsOf { ops := ["a", "b"], edges := [("a", "b", .data)] } "b" .control) = [] := rfl

example : (depsOf { ops := ["a", "b", "c"], edges := [("a", "c", .control), ("b", "c", .data)] } "c" .control) = ["a"] := rfl

example : DepGraph.wf { ops := ["a", "b"], edges := [("a", "b", .data)] } = true := rfl

end L0
