# Report

## Abstract

Search reports and completeness certificates: the mandatory SearchReport with per-event counter semantics, proven counter invariants, the completeness-status registry, evidence-based coverage with the no-fabrication rule, ResourceUsage, and the CoverageCertificate acceptance gate requiring both coverage and predicate-correctness evidence. The module formalizes design.md L0-FOUNDATION-002 7.1-8.3. Inputs are the declared data described below; outputs are the deterministic checkers, classifications, and theorems listed, all total functions over Lean 4 core types.

## Formal Definitions

- `EventClass`
- `SearchReport`
- `countersOk`
- `ReportCompleteness`
- `completenessOf`
- `Coverage`
- `ResourceUsage`
- `CoverageCertificate`

## Algorithm

reportOf tallies an outcome trace with three filters (O(n)); countersOk is the partition identity; completenessOf derives the honest status from strategy and domain kind; the certificate gate is O(1) over its fields.

## Invariants

1. The partition identity holds by construction for the empty and representative traces (reportOf_partition_nil/trace); countersOk is the runtime checker for arbitrary traces.
2. Coverage is exact counts over a declared universe; there is no percentage field (7.4).
3. The certificate gate requires both evidence kinds (CoverageCertificate.gate_requires_both).

## Integration Points

**Depends on:** see below.
**Depended on by:** see below.

Depends on: L0.Basic, L0.Diag, L0.Search. Depended on by: L0.Generate, root module.

## Known Limitations

- The general partition theorem is replaced by nil and representative-case proofs plus the runtime checker, per the repository's honest-obligation pattern.
