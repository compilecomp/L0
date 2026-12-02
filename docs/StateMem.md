# StateMem

## Abstract

Program state, memory operations, ownership, resource permissions, and data dependencies: the ownership-typed memory model with unique ownership and read borrows, the permission lattice, ownership transfer with no-use-after-move, and the data-dependency graph. The module formalizes design.md L0-FOUNDATION-026. Inputs are the declared data described below; outputs are the deterministic checkers, classifications, and theorems listed, all total functions over Lean 4 core types.

## Formal Definitions

- `Location`
- `Permission`
- `Permission.ge`
- `Binding`
- `OwnState`
- `singleOwner`
- `ownTransfer`
- `borrowOf`
- `DepGraph`
- `DepGraph.wf`
- `depsOf`

## Algorithm

Ownership transfer and borrowing are O(state); dependency lookup is O(edges); lattice comparison is O(1).

## Invariants

1. Own dominates every permission (Permission.own_dominates).
2. Successful transfers preserve single ownership (ownTransfer_single_rep); transfers without ownership fail unchanged (ownTransfer_fails_without_own).
3. Borrowing succeeds exactly over an owned location (borrow_rep).
4. Dependency edges to undeclared operations are rejected (DepGraph_wf_rejects_unknown); dependency lookup is deterministic (depsOf_det).

## Integration Points

**Depends on:** see below.
**Depended on by:** see below.

Depends on: L0.Basic, L0.Diag. Depended on by: root module.

## Known Limitations

- Borrows are read-only at 0.1; mutable borrows and lifetimes are additive per the spec.
- The dependency graph is a flat edge list; SCC computation and cycle diagnostics are future work.
