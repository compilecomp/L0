# StateMem

## Abstract

Program state, memory operations, ownership, resource permissions, and data dependencies: the ownership-typed memory model with unique ownership, exclusive mutable borrows (`borrowMut`), and shared-read borrows, the permission lattice over locations, loan records with identity and expiry that are tracked while outstanding, conservative transfer rejection while borrows are outstanding (a transfer with outstanding borrows is denied, never silently revoking a live loan), and the data-dependency graph with explicitly kinded edges. The module formalizes design.md L0-FOUNDATION-026. Inputs are the declared data described below; outputs are the deterministic checkers, classifications, and theorems listed, all total functions over Lean 4 core types.

## Formal Definitions

```lean
structure Location where
  name : String
  size : Nat

inductive Permission where
  | own
  | borrowMut
  | borrowRead
  | none

def Permission.ge : Permission -> Permission -> Bool

structure Binding where
  loc : String
  holder : String
  perm : Permission

def singleOwner (st : OwnState) : Bool

structure Loan where
  id : String
  loc : String
  holder : String
  perm : Permission
  expiry : Nat

def loansActive (ls : Loans) (loc : String) (p : Permission) (now : Nat) : Bool

def loansOutstanding (ls : Loans) (loc : String) (now : Nat) : Bool

structure LoanState where
  own : OwnState
  loans : Loans

inductive PermOutcome where
  | granted : LoanState -> PermOutcome
  | denied : String -> PermOutcome

def ownTransfer (ls : LoanState) (now : Nat) (loc holderFrom holderTo : String) : PermOutcome

def borrowOf (ls : LoanState) (now : Nat) (loc holder loanId : String) (expiry : Nat) : PermOutcome

def borrowMutOf (ls : LoanState) (now : Nat) (loc holder loanId : String) (expiry : Nat) : PermOutcome

inductive EdgeKind where
  | data
  | control
  | memory
  | ownership
  | call
  | provenance

structure DepGraph where
  ops : List String
  edges : List (String × String × EdgeKind)

def DepGraph.wf (g : DepGraph) : Bool

def depsOf (g : DepGraph) (op : String) (k : EdgeKind) : List String
```

- `Location`: a memory location of the program state (name and size).
- `Permission`: the lattice values: unique (`own`), exclusive mutable borrow (`borrowMut`), shared read (`borrowRead`), or none.
- `Permission.ge`: the lattice ordering; `own` is strongest, `none` weakest, and the exclusive mutable borrow dominates the shared read.
- `Binding` / `singleOwner`: one binding of a location to a holder with a permission; `OwnState := List Binding`, and the state is single-owner when no location appears twice with `own`.
- `Loan`: one outstanding borrow record with identity, permission, holder, and declared expiry (026 §6.5: a loan has a well-defined beginning, scope, and expiration); `Loans := List Loan`, and `Loan.active (l : Loan) (now : Nat) : Bool` holds while the expiry has not passed.
- `loansActive` / `loansOutstanding`: whether an active loan of a given permission, or any active loan, is outstanding on the location at `now`.
- `LoanState`: the program state with its loan ledger: ownership bindings plus the outstanding borrow records (026 §6.2, §6.6).
- `PermOutcome`: the outcome of an ownership or borrow transition: the resulting `LoanState` on success, or the named violation that denied it (fail-with-diagnostic). `PermOutcome.state?` extracts the resulting state.
- `ownTransfer`: move a location between holders; the source loses authority (no use-after-move). Transfer without ownership is denied with `no-ownership`; transfer while any borrow is outstanding on the location is denied with `outstanding-borrow` (the conservative option, 026 §6.8), so a move can never silently revoke a live loan's authority. A transfer of a location whose only loans have expired is granted.
- `borrowOf`: borrow for reading (026 §6.4, §6.6): the owner keeps ownership, the read binding is recorded, and a read loan with the declared identity and expiry is registered; multiple read loans may share the location. Denied with `no-ownership` over an unowned location and with `conflicting-mutable-loan` over a live exclusive mutable loan.
- `borrowMutOf`: the exclusive mutable borrow (026 §6.5-6.6): temporary mutation authority under a declared loan; conflicts with ANY active borrow, read or mutable, and is denied with `conflicting-borrow` instead of being recorded; `no-ownership` over an unowned location.
- `EdgeKind`: the representative typed-edge kinds of the dataflow graph (026 §12.4): data, control, memory, ownership, call, and provenance; the full spec vocabulary is reduced to these six for the L0 core. An edge must have an explicit semantic interpretation; its kind is that interpretation.
- `DepGraph` / `DepGraph.wf`: the typed data-dependency graph with edges `(from, to, kind)`; well formed when every edge endpoint is a declared operation.
- `depsOf`: the operations a given operation depends on along edges of kind `k`; the kind is threaded through every dependency lookup (026 §12.4).

## Algorithm

Ownership transfer and the borrow operations are O(state + loans): they test ownership, scan the loan ledger for conflicts or outstanding loans, then append the binding and the loan record. Loan activity is a comparison of expiry against `now` per record. Dependency lookup (`depsOf`) is O(edges) over the filtered, kinded edge list; lattice comparison (`Permission.ge`) is O(1). All transitions are total and return `PermOutcome` with a named violation on denial.

## Invariants

1. Own dominates every permission (Permission.own_dominates).
2. Successful transfers preserve single ownership (ownTransfer_single_rep); transfers without ownership fail with `no-ownership` (ownTransfer_fails_without_own); transfers with an outstanding borrow are denied with `outstanding-borrow` (ownTransfer_rejected_outstanding_borrow), while a loan whose expiry has passed is no longer outstanding and the transfer proceeds (ownTransfer_expired_loan_ok).
3. Borrowing succeeds exactly over an owned location (borrow_rep); the exclusive mutable borrow is granted only with no outstanding loans (borrowMut_granted_rep), conflicts with any outstanding borrow (borrowMut_conflicts_rep), and a read borrow is denied over a live exclusive mutable loan (borrow_read_denied_over_mut).
4. Dependency edges to undeclared operations are rejected (DepGraph_wf_rejects_unknown); dependency lookup is deterministic (depsOf_det).
5. Loan records carry identity and expiry; expired loans no longer count as outstanding (Loan.active, loansOutstanding), restoring the owner's full authority (026 §6.7).
6. Every dependency edge is explicitly kinded, and the kind is threaded through dependency lookup (EdgeKind, depsOf).

## Integration Points

Depends on: L0.Basic, L0.Diag. Depended on by: root module L0.lean.

Exact boundary signatures:

- Ownership and borrow transitions: `def ownTransfer (ls : LoanState) (now : Nat) (loc holderFrom holderTo : String) : PermOutcome`, `def borrowOf (ls : LoanState) (now : Nat) (loc holder loanId : String) (expiry : Nat) : PermOutcome`, and `def borrowMutOf (ls : LoanState) (now : Nat) (loc holder loanId : String) (expiry : Nat) : PermOutcome`.
- Dependency lookup over typed edges: `def depsOf (g : DepGraph) (op : String) (k : EdgeKind) : List String` with `def DepGraph.wf (g : DepGraph) : Bool`.
- The loan ledger `LoanState.loans : Loans` and its activity predicates (`Loan.active`, `loansOutstanding`) are the shared state every transition consumes and extends.

## Known Limitations

- The dependency graph is a flat edge list; SCC computation and cycle diagnostics are future work.
- Loan expiry is a declared `Nat` compared against `now`; there is no scheduler that advances `now` or garbage-collects expired loan records.
