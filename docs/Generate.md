# Generate

## Abstract

Materialized and symbolic collections and verified code generation: the three separate quantities of section 9.3 (representation size, cardinality, construction cost), the collection-outcome split, symbolic collection descriptions, the generation gate that rejects unverified inputs, generation reports, evidence-carrying correctness obligations, repair proposals, subsystem error codes, and the trust boundary. The module formalizes design.md L0-FOUNDATION-002 9.1-15. Inputs are the declared data described below; outputs are the deterministic checkers, classifications, and theorems listed, all total functions over Lean 4 core types.

## Formal Definitions

- `CollectionQuantities`
- `quantitiesOk`
- `ThreeQuantities (representationSize/cardinality/constructionCost`
- `INV-24)`
- `SymbolicCollection`
- `ArtifactKind`
- `GenDecl`
- `GenDiag`
- `declaredHas`
- `generateGate`
- `GenCorrectness`
- `GenReport`
- `genReportOf`
- `genReportOk`
- `RepairProposal`
- `TrustZone`
- `trustPlacementOk`

## Algorithm

generateGate is O(1) over the declaration and registry; genReportOf tallies outcomes in O(n); the gate accepts exactly declared-and-verified collections (proven both directions).

## Invariants

1. The gate accepts exactly the verified, declared collections (generateGate_accepts_iff_verified) and rejects unverified ones regardless of coverage evidence (generateGate_rejects_unverified).
2. The section 9.3 quantities (representation size, cardinality, construction cost) are independent fields, never derived from one another (ThreeQuantities.separate, INV-24).
3. The collection-outcome counts (materialized/symbolic/not collected) are distinct fields (CollectionQuantities.separate).
4. Correctness claims are evidence-carrying, never implicit (GenCorrectness.ok).
5. Repair guarantees require evidence (RepairProposal.ok).

## Integration Points

Depends on: L0.Basic, L0.Diag, L0.Search, L0.Report. Depended on by: root module.

## Known Limitations

- Generation is represented at the declaration and report level; artifact text production is outside the formalized surface.
