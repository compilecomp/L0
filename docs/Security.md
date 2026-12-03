# Security

## Abstract

The security semantics layer (design.md L0-FOUNDATION-032): the security-label lattice, protected assets and domains, threat models and adversaries as data, principals and authority, labeled data with explicit flows, the flow checker enforcing no read-up/write-down, statement-level flow checking with the program-counter label join for implicit flows (PO-032-008), the principled declassification gate, taint propagation with the integrity dual and the trust-elevation gate, noninterference by a two-run experiment model, side-channel classification, and verdicts. Inputs are the explicit labels, principals, assets, flows, statements, and experiment records; outputs are deterministic lattice operations, checkers, gates, and verdicts.

## Formal Definitions

- `SecLabel` — `structure SecLabel where level : SecLevel, comps : List Bool`: a confidentiality level plus a compartment bit vector over the declared compartment universe.
- `SecLabel.leq (a b : SecLabel) : Bool` — the flows-to order: `b`'s level is at least as restrictive and `b` holds every compartment of `a` (no read-up, no write-down).
- `SecLabel.join (a b : SecLabel) : SecLabel` / `SecLabel.meet (a b : SecLabel) : SecLabel` — the least upper bound (more restrictive level, compartment union) and greatest lower bound.
- `SecPrincipal` — `structure SecPrincipal where ident : String, authenticated : Bool, clearance : SecLabel, integrityAuthority : SecIntegrity, canDeclassify : Bool`: clearance bounds reads, integrity authority bounds writes, declassification is separate authority.
- `SecThreatModel` — `structure SecThreatModel where adversary : SecAdversaryKind, capabilities, knowledge, control, resources, goals, limits : List String, interference : SecInterference`; `SecThreatModel.valid (t : SecThreatModel) : Bool` requires a declared action interface and goals.
- `SecDeclass` — `structure SecDeclass where reason : String, condition : Bool, authority : SecPrincipal, target : SecLabel, provenance : String`: a declassification justification; an unexplained label reduction is not a declassification.
- `declassifyGate (j : Option SecDeclass) (src dst : SecLabel) : SecGateResult` — the principled declassification gate; permits the release only with nonempty reason, holding condition, authenticated authority with declassification authority, target exactly `dst`, and `dst.leq src`.
- `FlowEdge` — `structure FlowEdge where src dst : SecLabel, kind : FlowKind, sinkIntegrity : SecIntegrity, justification : Option SecDeclass`: one explicit flow edge.
- `FlowEdge.check (p : SecPrincipal) (e : FlowEdge) : FlowVerdict` — complete mediation per edge (reads, writes, and gated declassifications).
- `flowCheck (g : FlowGraph) : FlowVerdict` — the fragment complies with the no-read-up/no-write-down policy iff every edge checks ok; otherwise the first violating verdict.
- `SecStmt` — `inductive SecStmt | skipS | assign (var expr : String) | ifS (cond : String) (thenS elseS : SecStmt)`: the minimal statement-level flow language.
- `SecVarEnv` — `abbrev SecVarEnv := List (String × SecLabel)`: the declared label of each tracked variable; untracked variables are rejected, never silently assumed.
- `pcFlowCheck (env : SecVarEnv) (pc : SecLabel) (s : SecStmt) : Bool` — statement-level flow checking with the program-counter join: every branch condition's label is joined into the program counter for both branches, and `x := e` is accepted exactly when `pc.join le` flows to `x`'s label — the classic implicit-flow rule (PO-032-008).
- `SecVerdict` — `inductive SecVerdict | provenFlowCompliant | provenNoninterfering | provenConfidential | provenIntegrity | provenAuthorized | provenIsolated | provenPolicyCompliant | provenSecureUnderThreatModel | confirmedViolation (why : String) | conditionalProof (condition : String) | boundedResult (bound : String) | potentialSecurityViolation | empiricalSecurityEvidence | unknown | unsupported | invalidThreatModel (why : String) | invalidSecurityPolicy | resourceExhausted | dependencyInvalid`: top-level verdicts aligned with spec 18.4; unknown is never silently secure.

## Algorithm

Lattice operations are O(compartments) with explicit level ranks and bit-list compartments; join is commutative (`SecLabel.join_comm`) and idempotent (`SecLabel.join_idem`). `flowCheck` scans O(edges) and consults the actor's clearance and the declassification gate; `pcFlowCheck` walks O(statements) under the lattice join. The declassification gate demands an authenticated principal with declassification authority and a stated reason, condition, target, and provenance. The noninterference checker is a deterministic two-run experiment: low-equal inputs must yield low-equal observations (`NI_noninterference`), with search bounded by the given input valuations (`niSearch`, O(fuel)).

## Invariants

1. Join is commutative and idempotent on the label lattice (theorems above).
2. A read-up attempt by a public-clearance actor is rejected (`flowCheck_rejectsReadUp`); a compliant fragment with one fully authorized declassification checks ok (`flow_noUnauthorizedFlow`); a write whose sink integrity exceeds the actor's integrity authority is rejected with `writeUnauthorized` (complete mediation, spec 5.3, 5.5).
3. Declassification without authority is denied (`declassifyGate_requiresAuthority`).
4. Taint combination takes the least integrity and the join of transformation traces; elevation requires fresh evidence, never lowers a higher integrity class, and unevidenced taint is denied at the sink.
5. Flow checking is deterministic (`flowCheck_deterministic`) and so are the statement-level and noninterference checks (`pcFlowCheck_deterministic`, `niCheck_deterministic`).
6. Noninterference holds when every permitted flow obeys the lattice or passes the gate (`NI_noninterference` instantiated on the reference program).
7. Implicit flows are accounted for: the branch condition's label joins into the program counter for both branches, so `if s then pub := d` is rejected when `s` is secret and `pub` is public, even when `d` is public; nested conditions accumulate (`pc.join lc`); untracked variables are rejected, never silently assumed public (example-checked, PO-032-008).

## Integration Points

Depends on: L0.Basic. Depended on by: root module (L0.lean).

Cross-module API: `flowCheck (g : FlowGraph) : FlowVerdict`, `pcFlowCheck (env : SecVarEnv) (pc : SecLabel) (s : SecStmt) : Bool`, `declassifyGate (j : Option SecDeclass) (src dst : SecLabel) : SecGateResult`, `niCheck (e : NIExpr) : NIVerdict`, `secVerdictOfNI (v : NIVerdict) : SecVerdict`, `secVerdictOfIsolation (d1 d2 : SecDomain) : SecVerdict`, `secVerdictOfThreatModel (t : SecThreatModel) : SecVerdict`, `SecPrincipal.authorizes (p : SecPrincipal) (action : FlowKind) (asset : SecAsset) : Bool`.

## Known Limitations

- The two-run experiment is bounded by the supplied input valuations; the checker does not quantify over all inputs symbolically.
- Side channels are classified as data with an acceptability predicate; no quantitative leakage measurement is modeled at 0.1.
- Authority is modeled by principal records with clearance and flags; no cryptographic authentication is performed.
- Statement-level flow checking covers skip, copy assignments, and conditionals over Boolean condition variables; general dependency relations (spec 7.4), privilege and capability safety (spec 11), security under concurrency and distribution (spec 14), and security composition and refinement (spec 16) are not modeled at 0.1.
- The `SecVerdict` type carries the full nineteen-entry status table of spec 18.4; current checkers produce the flow-compliance, noninterference, isolation, and threat-model statuses, and the remaining Proven* statuses are produced only when a corresponding check justifies them.
- Trust elevation is relative to a contract name carried as data; the validation predicate itself is not modeled (spec 10.3).
