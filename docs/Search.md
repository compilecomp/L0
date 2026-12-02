# Search

## Abstract

The search and collection layer: declared search domains, the search-source interface with declared adapters, strategies with coverage semantics, predicate evaluation outcomes, the collect declaration with its required-declaration check, the fuel-bounded deterministic collect step semantics, member evidence with verifier trust, and deduplication with canonical identities. The module formalizes design.md L0-FOUNDATION-002 3.1-6.3. Inputs are the declared data described below; outputs are the deterministic checkers, classifications, and theorems listed, all total functions over Lean 4 core types.

## Formal Definitions

- `DomainKind`
- `SearchDomain`
- `SourceCaps`
- `SearchSource`
- `Strategy`
- `CoverageSem`
- `PredOutcome`
- `Completeness`
- `CollectDecl`
- `CollectDiag`
- `CollectState`
- `StepEvent`
- `MemberEvidence`
- `EvidenceStatus`
- `VerifierTrust`
- `Verifier`
- `IdentityPolicy`
- `DedupReport`

## Algorithm

collectCheck validates a declaration in O(declaration); collectStep consumes one StepEvent in O(1) and updates counters, members, and status; collectRun folds events under fuel; dedupGo partitions members in O(n^2) under the identity policy.

## Invariants

1. The collect step is deterministic (collectStep_det) and its examined counter is monotone (collectStep_members_mono).
2. Certification requires a declared, trusted verifier (certifiedOk, certifiedOk_untrusted).
3. Deduplication keeps at least one representative per equivalence class (dedup_representative).
4. Exhaustive strategies require finite-enumerable domains (collectCheck).

## Integration Points

**Depends on:** see below.
**Depended on by:** see below.

Depends on: L0.Basic, L0.Diag, L0.Env. Depended on by: L0.Report, L0.Generate, root module.

## Known Limitations

- Key injectivity and certificate re-verification are out of scope; evidence references are checked structurally only.
- The predicate itself is external to the module: outcomes arrive as events.
