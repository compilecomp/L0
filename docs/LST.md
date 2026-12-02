# LST

## Abstract

The lossless semantic tree core: document and revision identity, source snapshots, spans with containment and adjacency, the token tape with trivia, exact reconstruction, the syntax tree with error-recovery nodes, fuel-bounded partial parsing, and the full-fidelity tree invariant. The module formalizes design.md L0-FOUNDATION-003 1-5.5. Inputs are the declared data described below; outputs are the deterministic checkers, classifications, and theorems listed, all total functions over Lean 4 core types.

## Formal Definitions

- `DocId`
- `RevId`
- `SourceSnapshot`
- `LstSpan`
- `Trivia`
- `TokenKind`
- `Token`
- `renderTape`
- `SyntaxNode`
- `NodeKind`
- `LstDiag`
- `parseStep`
- `partialParse`
- `treeCovered`
- `listCovered`
- `fullFidelityCheck`

## Algorithm

Span predicates are O(1); renderTape is O(total characters); partialParse is O(fuel) with explicit fuel and always returns a tree; treeCovered is mutually recursive over nodes and child lists.

## Invariants

1. An inner span of a bounded outer span stays within the outer bounds (spanContains_valid).
2. Adjacent spans are ordered (spanAdjacent_le).
3. A two-token tape renders back to its source (renderTape_roundTrip); losslessness for arbitrary tapes is the defining property of renderTape.
4. The span of a partial parse starts at the requested position (partialParse_spanStart).
5. The full-fidelity check requires tree coverage AND a tape-to-source round-trip (fullFidelityCheck takes the explicit tape argument so the check is never vacuous).

## Integration Points

Depends on: L0.Basic, L0.Diag. Depended on by: L0.LSTSem (by convention), root module.

## Known Limitations

- Span units are String positions (character units), not byte offsets; the structural model is identical.
- Token and trivia taxonomies are the initial subsets of 4.4/4.5 (additive by spec).
- The parser recognizes the single-token model of 5.4; the full L0 grammar belongs to the implementation layer.
