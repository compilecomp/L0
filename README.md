# L0 in Lean

A Lean 4 formalization of the [L0 formal language specification](design.md): a formally typed, multi-sorted, explicitly elaborated logical language with a certificate-checking kernel (design.md Specification 0.1), extended across the L0-FOUNDATION specification chain in `design.md` from higher-order logic and verified collection through the machine, algebra, verification engine, and program semantics.

Central principle (design.md): every accepted mathematical claim must have an explicit, auditable, independently verifiable justification, and every claimed computational advantage must have an explicit resource bound.

## Scope

The repository formalizes, in dependency order:

1. L0-FOUNDATION-001 (Specification 0.1): the grammar and abstract syntax, the type universe and formation rules, the semantics of the three initial logical subsystems, the inference-rule registry, the certificate calculus, the axiom governance, the diagnostic registry, the kernel checking procedure, and the soundness obligations.
2. L0-FOUNDATION-002: the higher-order layer (typed lambda terms, quantifiers, extensionality as data, semantics profiles, logical isolation) and the search, collection, report, and verified-generation subsystem.
3. L0-FOUNDATION-003: the Lossless Semantic Tree — source snapshots, spans, the token tape with trivia, exact reconstruction, error-recovery trees, partial parsing, annotations, semantic graphs, incremental updates, and canonical serialization with hashing.
4. L0-FOUNDATION-004/005: algebraic foundations (universes, signatures, theories, structures with law witnesses, relations, morphisms, constructions, partial operations), the symbolic expression and transformation layer, and the algebraic core calculus with its verification kernel.
5. L0-FOUNDATION-006 (and the complexity-space continuation): the computational model with declared primitive cost contracts, exact charging, certified complexity claims, and the six-axis complexity profile with regional classification.
6. L0-FOUNDATION-007/008/009: the abstract machine, its transition semantics and fault taxonomy, and the formal ISA with field-level encoding and instruction semantics.
7. L0-FOUNDATION-010/011: the capability-based memory-safety model and the runtime, ABI, and program lifecycle.
8. L0-FOUNDATION-016 through 020: the verification engine's obligation ledger and verdicts, state-space exploration with counterexamples, the SAT decision procedure with the external-solver trust boundary, and the certificate envelope with its checking pipeline, kernel TCB inventory, soundness levels, exclusions, and proof-obligation registry.
9. L0-FOUNDATION-021 through 026: model adequacy and target correspondence, the multi-level verification lattice, adapter and translation boundaries, the operational semantics of an imperative core, specification coverage with behavioral closure, and the ownership-typed state and dependency model.
10. L0-FOUNDATION-028 through 034: termination, progress, liveness, and fairness with certificates and counterexamples; concurrency semantics, memory-model profiles, and race verification; distributed systems semantics, message passing, vector clocks, consistency checking, fault classification, and quorums; protocol state machines with temporal contracts, refinement, and a reference session protocol; security labels, information flow, declassification, taint, and noninterference; privacy governance with consent, purpose limitation, retention, subject requests, and privacy contracts; and reliability with fault models, checkpoints, recovery, redundancy, and resilience claims. Between these, the contract, invariant, and compositional-reasoning requirements that design.md states for L0-FOUNDATION-027 — the general contract structure with outcome classes and scopes, frame footprints, assume-guarantee composition under the well-founded circularity rule, and concurrent component contracts — are formalized in `L0/Invariants.lean`. (L0-FOUNDATION-012, 013, 014, and 015 are referenced by other specifications but have no specification bodies in design.md at this version.)

## Build

Requirements: Lean 4 (toolchain pinned in `lean-toolchain`), Lake. No external dependencies beyond the Lean core.

```text
lake build                    # compile every module
lake exe l0 --self-test       # run the 62-test regression program (design.md 13)
lake exe l0 --check <file>    # parse, audit, and verify a file's certificates
lake exe l0 --check --profile strict <file>
lake exe l0 --check --profile certified <file>
```

Exit codes follow standards.md 50.1: 0 success, 1 failed expectations or rejected certificates, 2 file errors, 3 usage errors.

## Components

### Foundation (L0-FOUNDATION-001)

| Module | Content | design.md |
| --- | --- | --- |
| `L0/Basic.lean` | Shared foundation: identifiers, sorts, types, terms, contexts, logical systems, certificates, rule registry, derivability calculus, diagnostics, statuses, axiom metadata, declarations, environments | 2-10 |
| `L0/Smoke.lean` | The scaffold smoke-test module: closed examples over the shared surface, compile-checked on every build | 13 |
| `L0/TypeCheck.lean` | Deterministic type formation and term/proposition typing; typed equality | 3.3, 3.4 |
| `L0/Rules.lean` | Registered inference-rule application, premise-derivability predicate, and the proven local soundness theorem `Rules.apply_sound` | 4, 8.4 |
| `L0/Cert.lean` | Certificate structural validation and the sorry mechanism | 5, 7.3 |
| `L0/Axiom.lean` | Axiom metadata governance, certified-build policy, transitive axiom dependency audit (AxDep) | 6 |
| `L0/Diag.lean` | Diagnostic registry (L0-E001..L0-W010), rendering, proof-status propagation, build profiles | 7 |
| `L0/Env.lean` | Declaration environment, dependency graph, cycle detection, environment validation | 10, 12 |
| `L0/Parser.lean` | Tokenizer and recursive-descent parser for the design.md 3 surface grammar | 3, 5.2, 6.1, 7.3 |
| `L0/Kernel.lean` | The trusted eleven-step certificate-checking procedure with diagnostics and proof-status propagation | 8 |
| `L0/Soundness.lean` | Environment-relative derivability, rule-level soundness lifting, kernel determinism | 4, 8.4, 8.5 |
| `L0/Stdlib.lean` | Standard-library trust classification (five classes, no sixth) and module identity | 11 |
| `L0/Tests.lean` | The five regression suites of design.md 13 plus adversarial certificates, the INV-01..INV-12 checks, and the FOUNDATION-027 invariants-and-contracts suite | 12, 13 |

### Specification chain (L0-FOUNDATION-002..034)

| Module | Content | design.md |
| --- | --- | --- |
| `L0/HigherOrder.lean` | Higher-order types and terms, substitution, quantifiers, extensionality as data, semantics profiles, logical-isolation bridges | FOUNDATION-002 2.1-2.9 |
| `L0/Search.lean` | Search domains, sources, strategies, the collect construct, its step semantics, member evidence, verifier trust, deduplication | FOUNDATION-002 3.1-6.3 |
| `L0/Report.lean` | Search reports with counter invariants, evidence-based coverage, ResourceUsage, completeness certificates | FOUNDATION-002 7.1-8.3 |
| `L0/Generate.lean` | Materialized vs symbolic collections, the generation gate, generation reports, repair proposals, trust boundary | FOUNDATION-002 9.1-15 |
| `L0/LST.lean` | The Lossless Semantic Tree core: spans, token tape, trivia, error-recovery trees, partial parsing, full-fidelity invariant | FOUNDATION-003 1-5.5 |
| `L0/LSTSem.lean` | Annotations, semantic graphs, identity rules, incremental updates, storage interface, canonical serialization and hashing | FOUNDATION-003 6.x |
| `L0/Algebra.lean` | Universes, signatures, theories, structures with law witnesses, relations, equality notions, morphisms, constructions, partial operations | FOUNDATION-004 1-9 |
| `L0/Expr.lean` | Symbolic terms, exact arithmetic, rewrite rules, computation certificates with replay verification, equation systems, cost records | FOUNDATION-004 8, 10-16 |
| `L0/CoreCalc.lean` | The algebraic core calculus: typing, the reduction registry, normalization, and the reduction-certificate kernel | FOUNDATION-005 |
| `L0/Complexity.lean` | Cost bounds, primitive cost contracts, exact charging, resource meters, complexity claims, the six-axis profile and regions | FOUNDATION-006 + continuation |
| `L0/Machine.lean` | The abstract machine: state, deterministic transitions, fault taxonomy, halt/trap, fuel-bounded runs | FOUNDATION-007 |
| `L0/ISA.lean` | The formal ISA: instructions, operands, addressing, field encoding/decoding, instruction semantics | FOUNDATION-008/009 |
| `L0/Memory.lean` | Capability-based memory safety: allocation identity, bounds, permissions, initialization, faults | FOUNDATION-010 |
| `L0/Runtime.lean` | Program lifecycle, deterministic scheduling, ABI contracts, foreign error conversion | FOUNDATION-011 |
| `L0/Verify.lean` | Verification engine: targets, adapters, the obligation ledger, verdicts, engine-kernel trust separation | FOUNDATION-016 |
| `L0/Explore.lean` | Transition systems, fuel-bounded exploration, counterexample traces, safety claims | FOUNDATION-017 |
| `L0/SmT.lean` | CNF formulas, the DPLL-style decision procedure, witness checking, the external-solver trust boundary | FOUNDATION-018 |
| `L0/CertKernel.lean` | Certificate envelopes, the checking pipeline, strict outcomes, the TCB inventory and trust classes, kernel exclusions, soundness levels, the kernel proof-obligation registry, role separation | FOUNDATION-019/020 |
| `L0/SemModel.lean` | Model adequacy, target correspondence, the verification-level lattice, refinement links, composition | FOUNDATION-021/022 |
| `L0/Adapters.lean` | Frontend adapters, translation steps and chains, provenance, the representation boundary | FOUNDATION-023 |
| `L0/ProgSem.lean` | Small-step operational semantics of an imperative core, big-step expression evaluation, the store contract | FOUNDATION-024 |
| `L0/Coverage.lean` | The coverage matrix, honest completeness classification, behavioral-closure claims | FOUNDATION-025 |
| `L0/StateMem.lean` | Ownership-typed state, the permission lattice, ownership transfer, borrowing, dependency graphs | FOUNDATION-026 |
| `L0/Invariants.lean` | Program invariants with the inductive criterion and its soundness theorem, the general contract structure with outcome classes, scopes, and frame footprints, assume-guarantee composition with the well-founded circularity rule and the no-cycle theorem, verification-graph node obligations, and concurrent component contracts | FOUNDATION-027 |
| `L0/Liveness.lean` | The termination, progress, and liveness core: traces, terminal outcomes, termination classes, ranking functions, progress levels, fairness profiles, temporal obligations, timed execution with Zeno risk, abstraction realization, compositional progress contracts | FOUNDATION-028 |
| `L0/LivenessCheck.lean` | The liveness certificate and verdict layer: counterexamples, termination/liveness/bounded certificates, result classification, case studies | FOUNDATION-028 |
| `L0/Concurrency.lean` | Execution agents, event ordering (program order, synchronizes-with, happens-before), memory-model profiles, per-location modification orders and coherence, race detection, memory-violation scans, ownership and capability transfer, conflict serializability, counterexamples, deterministic scheduling | FOUNDATION-029 |
| `L0/Distributed.lean` | Nodes, channels, messages, vector clocks, FIFO and causal delivery, consistency by candidate verification, fault classification, quorums, two-phase commit with blocking honesty | FOUNDATION-030 |
| `L0/Protocol.lean` | Protocol state machines, step determinism, reachability and invariants, temporal contracts, refinement, participant roles, action contracts, collect-discovery candidates, and the reference session protocol | FOUNDATION-031 |
| `L0/Security.lean` | Security labels and the lattice, threats, principals, flow checking, declassification, taint, noninterference, side channels, memory/privilege authority, availability contracts, concurrent and distributed obligations, collect discovery | FOUNDATION-032 |
| `L0/Privacy.lean` | Personal-data classification, provenance, purposes, consent, retention, the authorization decision, subject requests, risk classes, privacy contracts | FOUNDATION-033 |
| `L0/Reliability.lean` | Fault taxonomy, injection, watchdogs, checkpoints, recovery, redundancy and failover, accounting, degradation, data integrity, durability contracts, resilience claims | FOUNDATION-034 |

Every module carries a CEP&CC file header (see `docs/standards-adaptation.md`) and a component document under `docs/` following `doc standard.md`.

## Proofs

The derivability calculus `Deriv` (design.md 4) is the reference semantics of kernel acceptance. Across the specification chain the proven theorems additionally include: happens-before and profile materiality for races, message-identity uniqueness, merge commutativity, quorum intersection and candidate-based consistency decisions, protocol step determinism and invariant soundness, label join laws, flow rejection, authority-gated declassification, consent-window rejection, authorization determinism, no-processing-without-purpose, rollback restoration, accounting monotonicity, and resilience-claim soundness. The proven theorems include:

- `Rules.apply_sound`: a successful registered rule application over derivable premises yields a derivable conclusion (design.md 8.4 at rule level).
- `Soundness.check_deterministic` and `Soundness.checkStep_deterministic`: the kernel decision is a pure function of its inputs (design.md 8.5).
- `Stdlib.classify_total`: the trust classifier produces exactly the five classes of design.md 11.
- Across the specification chain: typing determinism (higher-order and calculus layers), counter monotonicity and partition identities (collection, reports, generation), span ordering and parse invariants (LST), witness-completeness of algebraic structures, verifier determinism and exact charging (expressions, complexity, machine, ISA), memory-safety rejection cases, lifecycle and scheduler legality, solver determinism and the external-witness check, TCB honesty (blocked while obligations are open), adequacy-gated model claims, no-link-no-lifting composition, and the ownership single-owner invariant.
- From the 028-034 fidelity additions: `livClassifyTimed_zeno_isolated` (a Zeno-flagged run supports neither a divergence nor a completion conclusion), `livComposeProgress_circular_never_composes` (a wait-for cycle never composes), `twoPcVerdict_blocked_ne_established` (a blocked two-phase-commit run is never an established-safety verdict), and `secDiscovery_candidates_unverified` (discovered security candidates verify nothing by themselves).
- From the FOUNDATION-027 module: `invReach_inductive_inv` (an inductive invariant holds at every fuel-reachable state), `invReachable_subset_reach` (the runtime closure never fabricates a reachable state), `invFrame_excludes` (a checked frame preserves every component outside the footprint), and `invAgReach_decreasing`/`invAgReach_irrefl` (accepted assume-guarantee discharges strictly decrease rank and therefore contain no cycle, so mutual dependence is never accepted as proof).

Where a general theorem needs machinery beyond Lean core at 0.1, the module states the invariant as a runtime checker plus representative-case proofs, following the honest-obligation pattern; each such case is listed in the module's Known Limitations.

## Verification identity

The same kernel configuration, contexts, certificate, and target always produce the same verdict (`Soundness.check_deterministic`), and the CLI pipeline is deterministic in its output order. The cryptographic verification-identity hash of design.md 8.5 is represented by the determinism theorem at 0.1.

## Repository layout

```text
design.md            the L0 specification (input document)
standards.md         CEP&CC 0.4 coding standard (input document)
doc standard.md      documentation style guide (input document)
lean-toolchain       pinned Lean toolchain
lakefile.lean        package definition (library L0, executable l0)
L0/                  Lean modules (one component each)
L0.lean              root module: imports every component
Main.lean            the l0 executable entry
docs/                component documents per doc standard.md
.github/workflows/   CI: build, self-test, documentation-sync, lint greps
```
