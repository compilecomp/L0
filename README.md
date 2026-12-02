# L0 in Lean

A Lean 4 formalization of the [L0 formal language specification](design.md): a formally typed, multi-sorted, explicitly elaborated logical language with a certificate-checking kernel (design.md Specification 0.1).

Central principle (design.md): every accepted mathematical claim must have an explicit, auditable, independently verifiable justification, and every claimed computational advantage must have an explicit resource bound.

## Scope

This repository formalizes the foundational layer that design.md section 16 identifies as the first specification to build (L0-FOUNDATION-001, Formal Foundations and Meta-Theory): the grammar and abstract syntax, the type universe and formation rules, the semantics of the three initial logical subsystems, the inference-rule registry, the certificate calculus, the axiom governance, the diagnostic registry, the kernel checking procedure, and the soundness obligations. Later specification phases (the complexity-space machine, collect, multi-level verification, frontends, program semantics, completeness) are not formalized here.

## Build

Requirements: Lean 4 (toolchain pinned in `lean-toolchain`), Lake. No external dependencies beyond the Lean core.

```text
lake build                    # compile every module
lake exe l0 --self-test       # run the 50-test regression program (design.md 13)
lake exe l0 --check <file>    # parse, audit, and verify a file's certificates
lake exe l0 --check --profile strict <file>
lake exe l0 --check --profile certified <file>
```

Exit codes follow standards.md 50.1: 0 success, 1 failed expectations or rejected certificates, 2 file errors, 3 usage errors.

## Components

| Module | Content | design.md |
| --- | --- | --- |
| `L0/Basic.lean` | Shared foundation: identifiers, sorts, types, terms, contexts, logical systems, certificates, rule registry, derivability calculus, diagnostics, statuses, axiom metadata, declarations, environments | 2-10 |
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
| `L0/Tests.lean` | The five regression suites of design.md 13 plus adversarial certificates and the INV-01..INV-12 checks | 12, 13 |

Every module carries a CEP&CC file header (see `docs/standards-adaptation.md`) and a component document under `docs/` following `doc standard.md`.

## Proofs

The derivability calculus `Deriv` (design.md 4) is the reference semantics of kernel acceptance. The proven theorems include:

- `Rules.apply_sound`: a successful registered rule application over derivable premises yields a derivable conclusion (design.md 8.4 at rule level).
- `Soundness.check_deterministic` and `Soundness.checkStep_deterministic`: the kernel decision is a pure function of its inputs (design.md 8.5).
- `Stdlib.classify_total`: the trust classifier produces exactly the five classes of design.md 11.

The certificate-level soundness composition and the model-level reading of design.md 8.4 are tracked obligations; see `docs/Soundness.md` (Known Limitations) and ticket CEP-0002. The design.md 14 status table marks the kernel semantics as pending formalization; this repository is the formalization work in progress.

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
docs/                component documents per doc standard.md
.github/workflows/   CI: build, self-test, documentation-sync, lint greps
```

## License and provenance

Specification documents originate from the compilecomp/L0 repository. The Lean formalization in this repository was produced against design.md Specification 0.1 with the foundational decisions locked (custom multi-sorted logic, no implicitness, explicit proof certificates, strict axiom governance).
