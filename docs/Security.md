# Security

## Abstract

The security semantics layer (design.md L0-FOUNDATION-032): the security-label lattice, protected assets and domains, threat models and adversaries as data, principals and authority, labeled data with explicit flows, the flow checker enforcing no read-up/write-down, the principled declassification gate, taint propagation with the integrity dual and the trust-elevation gate, noninterference by a two-run experiment model, side-channel classification, and verdicts. Inputs are the explicit labels, principals, assets, flows, and experiment records; outputs are deterministic lattice operations, checkers, gates, and verdicts.

## Formal Definitions

- `SecLevel`, `SecLevel.rank`, `SecComps.union`, `SecComps.inter`, `SecComps.subset`, `SecComps.single`, `SecLabel`, `SecLabel.leq`, `SecLabel.join`, `SecLabel.meet`, `SecLabel.join_comm`, `SecLabel.join_idem`
- `SecIntegrity`, `SecIntegrity.rank`, `SecTaint`, `SecTaint.combine`, `SecTaint.elevate`, `SecTaint.sinkSafe`
- `SecPrincipal`, `SecAsset`, `SecDomain`, `SecDomain.isolatedFrom`, `SecAdversaryKind`, `SecInterference`, `SecThreatModel`, `SecThreatModel.valid`
- `LabeledData`, `LabeledData.combine`, `SecDeclass`, `SecGateResult`, `secPublic`, `secSecret`, `declassifyGate`, `declassifyGate_requiresAuthority`
- `FlowKind`, `SecPrincipal.authorizes`, `FlowEdge`, `FlowVerdict`, `FlowVerdict.isOk`, `FlowEdge.check`, `FlowGraph`, `flowCheck`, `flowCheck_deterministic`, `flowCheck_rejectsReadUp`, `compliantFragment`, `flow_noUnauthorizedFlow`
- `NIExpr`, `NIExpr.eval`, `NIExpr.usesHigh`, `NI_noninterference`, `NIVerdict`, `niSearch`, `niCheck`, `niCheck_deterministic`
- `SecChannel`, `SecSideChannel`, `SecSideChannel.acceptable`, `SecVerdict`, `secVerdictOfNI`

## Algorithm

Lattice operations are O(compartments) with explicit level ranks and bit-list compartments; join is commutative (`SecLabel.join_comm`) and idempotent (`SecLabel.join_idem`). The flow checker scans O(edges) and consults the actor's clearance and the declassification gate; the declassification gate demands an authenticated principal with declassification authority and a stated reason, condition, target, and provenance. The noninterference checker is a deterministic two-run experiment: low-equal inputs must yield low-equal observations (`NI_noninterference`), with search bounded by the given input valuations (`niSearch`).

## Invariants

1. Join is commutative and idempotent on the label lattice (theorems above).
2. A read-up attempt by a public-clearance actor is rejected (`flowCheck_rejectsReadUp`); a compliant fragment with one fully authorized declassification checks ok (`flow_noUnauthorizedFlow`); a write whose sink integrity exceeds the actor's integrity authority is rejected with `writeUnauthorized` (complete mediation, spec 5.3, 5.5).
3. Declassification without authority is denied (`declassifyGate_requiresAuthority`).
4. Taint combination takes the least integrity and the join of transformation traces; elevation requires fresh evidence, never lowers a higher integrity class, and unevidenced taint is denied at the sink.
5. Flow checking is deterministic (`flowCheck_deterministic`) and so is the noninterference check (`niCheck_deterministic`).
6. Noninterference holds when every permitted flow obeys the lattice or passes the gate (`NI_noninterference` instantiated on the reference program).

## Integration Points

Depends on: L0.Basic. Depended on by: root module.

## Known Limitations

- The two-run experiment is bounded by the supplied input valuations; the checker does not quantify over all inputs symbolically.
- Side channels are classified as data with an acceptability predicate; no quantitative leakage measurement is modeled at 0.1.
- Authority is modeled by principal records with clearance and flags; no cryptographic authentication is performed.
- Only explicit flow edges are modeled; implicit flow, program-counter labels, and dependency relations (spec 7.2-7.4, PO-032-008), privilege and capability safety (spec 11), security under concurrency and distribution (spec 14), and security composition and refinement (spec 16) are not modeled at 0.1.
- The verdict layer implements seven statuses aligned with the core outcomes of spec 18.4; the full nineteen-entry status table is future work.
- Trust elevation is relative to a contract name carried as data; the validation predicate itself is not modeled (spec 10.3).
