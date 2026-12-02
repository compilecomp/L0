# LSTSem

## Abstract

The semantic layer over the LST: the annotation system with categories and statuses, type attribution, the separate semantic graphs with endpoint validity, independent identity for documents, revisions, nodes, and analyses, incremental updates with preserved-annotation reports, the abstract source storage interface, and canonical serialization with hashing over canonical form only. The module formalizes design.md L0-FOUNDATION-003 6.1-acceptance. Inputs are the declared data described below; outputs are the deterministic checkers, classifications, and theorems listed, all total functions over Lean 4 core types.

## Formal Definitions

- `SemNodeId`
- `AnalysisId`
- `AnnCategory`
- `AnnStatus`
- `TyRef`
- `AnnPayload`
- `Annotation`
- `AnnTable`
- `annInsert`
- `annLookup`
- `GraphKind`
- `SemGraph`
- `endpointsValid`
- `SemSpan`
- `UpdateReport`
- `updateReport`
- `StorageInterface`
- `canonicalSerialize`
- `insertionSortId`
- `polyHash`
- `tableHash`

## Algorithm

Annotation lookup and insert are O(n) over the table; graph endpoint checking is O(edges * nodes); canonical serialization sorts by id (insertion sort) and hashes with a pure polynomial rolling hash (constant 31, a declared algorithm constant).

## Invariants

1. Lookup after insertion returns the annotation (annLookup_after_insert_empty; the general case is the runtime checker).
2. Graph construction preserves endpoint validity by filtering edges to known endpoints (endpointsValid_nil, ofEdges_valid_rep).
3. Canonical serialization and the table hash are deterministic (canonicalSerialize_det, tableHash_det).
4. Hashes are computed only over canonical form: tableHash composes polyHash with canonicalSerialize.

## Integration Points

Depends on: L0.Basic, L0.Diag. Depended on by: root module. The tree layer L0.LST provides the core tree; identities align by convention (independent definitions).

## Known Limitations

- Incremental update preservation is proven on a representative case and checked at runtime; the general preservation theorem needs the full annotation model.
- Canonical serialization includes the payload content, so a digest identifies exactly what was hashed (design.md 13.3).
