# CEP&CC 0.4 Adaptation for the Lean Tree

## 1. Scope

The coding standard `standards.md` (CEP&CC 0.4) targets the dialect C++26, and its 0.3 applicability note states that the mechanical comment-discipline rules apply to the first-party source dialects declared by a repository configuration's `file_globs`; in the standard's own repository that set is the Rust tree. This repository's first-party tree is the Lean module set under `L0/`: the thirteen foundation modules (`L0/Axiom.lean`, `L0/Basic.lean`, `L0/Cert.lean`, `L0/Diag.lean`, `L0/Env.lean`, `L0/Kernel.lean`, `L0/Parser.lean`, `L0/Rules.lean`, `L0/Smoke.lean`, `L0/Soundness.lean`, `L0/Stdlib.lean`, `L0/TypeCheck.lean`, `L0/Tests.lean`) and the thirty-one specification-chain modules (`L0/Adapters.lean`, `L0/Algebra.lean`, `L0/CertKernel.lean`, `L0/Complexity.lean`, `L0/Concurrency.lean`, `L0/CoreCalc.lean`, `L0/Coverage.lean`, `L0/Distributed.lean`, `L0/Expr.lean`, `L0/Explore.lean`, `L0/Generate.lean`, `L0/HigherOrder.lean`, `L0/ISA.lean`, `L0/LST.lean`, `L0/LSTSem.lean`, `L0/Liveness.lean`, `L0/LivenessCheck.lean`, `L0/Machine.lean`, `L0/Memory.lean`, `L0/Privacy.lean`, `L0/ProgSem.lean`, `L0/Protocol.lean`, `L0/Reliability.lean`, `L0/Report.lean`, `L0/Runtime.lean`, `L0/Search.lean`, `L0/Security.lean`, `L0/SemModel.lean`, `L0/SmT.lean`, `L0/StateMem.lean`, `L0/Verify.lean`), together with the root module `L0.lean` and the executable entry `Main.lean`. This document records how the standard's rules, laws, and enforcement model map onto that Lean tree. It exists so that the mapping itself is documented rather than assumed; per Law 8 (no stale documentation), it must be updated in the same commit as any change that invalidates it.

Repository state at this commit: every first-party source file (the forty-four modules under `L0/`, the root module `L0.lean`, and the executable entry `Main.lean`) carries a CEP file header with the nine required fields within its first twenty-five lines; the component documents under `docs/` cover every module under `L0/`; the CI workflow `.github/workflows/ci.yml` runs the build, the self-test, the documentation-sync check, and the lint checks on every push and pull request; no `.cep` directory and no mechanical lint tool exist in the repository.

## 2. File header mapping

The CEP file header is a Lean block comment `/- ... -/` placed as the first block of the file, with one `CEP:<FIELD>:` line per field. The required fields follow section 35 of the standard: `CEP:FILE`, `CEP:WHAT`, `CEP:WHY`, `CEP:CLASS`, `CEP:STATUS`, `CEP:FAILURE`, `CEP:ASSUMES`, `CEP:COST`, and `CEP:EVIDENCE`. The optional field `CEP:SECURITY` is used by the trusted-computing-base modules where applicable, naming the design.md 8.3 trust role of the file. All fields appear within the first twenty-five lines of each file, which is the window the CI header check reads.

The classes used in this repository are two of the conformance classes of section 5:

- `CC` for the proof and clean-code modules (the foundation set `Axiom`, `Basic`, `Cert`, `Diag`, `Env`, `Kernel`, `Rules`, `TypeCheck`, and the specification-chain set including `Liveness`, `LivenessCheck`, `Concurrency`, `Distributed`, `Protocol`, `Security`, `Privacy`, `Reliability`, and their siblings).
- `CEP-2` for the three offline tooling modules (`Parser`, `Tests`, `Main`).
- `CEP-1` is reserved for future runtime modules; no library file currently declares it.

The function-block analog of `CEP-LINT-FUNC-BLOCK` is realized through Lean doc comments: every public `def` in the tree carries a section banner comment or a `/-- ... -/` doc comment stating WHAT and WHY-equivalent content for the definition. The `FAILURE` and `COST` content lives once in the file header per module instead of per function, which keeps the per-definition comments free of duplicated bounds. Noted exception: four definitions in `L0/Basic.lean` (`reservedKeywords`, `Name.isReserved`, `Term.fv`, `Term.subst`) are documented by section banner comments rather than individual `/-- ... -/` doc comments.

## 3. Rule mapping table

The table maps the cep_lint rule catalog of chapter 50 onto the Lean tree. The CI workflow `.github/workflows/ci.yml` provides the mechanical checks: the build (`lake build`), the self-test (`lake exe l0 --self-test`), the documentation-sync check (a component document must exist for every `L0/*.lean` module and carry the six doc-standard sections), and the lint checks (file headers, work markers, placeholder vocabulary, secret scan, and atomic file limits). Rules the workflow cannot decide mechanically remain enforced by review.

| CEP&CC rule | Lean-tree enforcement | Status |
| --- | --- | --- |
| CEP-LINT-FILE-HEADER | Every first-party source file (`L0/*.lean`, `L0.lean`, `Main.lean`) begins with the `/- CEP ... -/` block carrying the nine required fields within the first twenty-five lines. Enforcement: CI workflow (lint job, header check). | Satisfied for all files |
| CEP-LINT-FUNC-BLOCK | Public `def`s carry `/-- ... -/` doc comments with WHAT/WHY content; per-function FAILURE/COST fields are replaced by the module header (section 2 above). Six `L0/Basic.lean` definitions use banner comments instead. Enforcement: review. | Satisfied with the noted exceptions |
| CEP-LINT-NAMING-TYPE | Types are PascalCase, which is the Lean convention for inductives and structures; every type in the tree (`Term`, `RuleId`, `DiagCode`, `Parser.Program`, and the rest) follows it. Enforcement: review. | Satisfied |
| CEP-LINT-NAMING-FUNC | The C++ snake_case pattern is not applied to the Lean tree; `def` names follow the Lean lowerCamelCase convention (`Term.fv`, `Rules.apply`, `Env.lookup`), while `theorem` names follow the repository's mixed convention: lowerCamelCase in the foundation modules and snake_case across the specification-chain modules (`Soundness.check_deterministic`, `vcMerge_comm`, `fairCycleStrong_implies_weak`), mirroring standard Lean mathematical naming. Enforcement: review. | Satisfied under the recorded Lean mapping |
| CEP-LINT-TODO-OWNER | No occurrence of `TODO`, `FIXME`, `XXX`, or `HACK` exists in the Lean tree. Enforcement: CI workflow (lint job) and review. | Satisfied |
| CEP-LINT-PLACEHOLDER-COMMENT and -TEXT | Marker words in comments and string literals are banned. The tree contains no occurrence of the marker vocabulary; review treats Lean doc comments as prose, not as status markers. Enforcement: CI workflow (lint job) and review. | Satisfied |
| CEP-LINT-COMMENTED-CODE | No commented-out code exists; all Lean comments are documentation or prose. Enforcement: review. | Satisfied |
| CEP-LINT-STUB-DECL | Of the forty-six headers, forty-five declare `complete`; `L0/Soundness.lean` declares `partial` and carries the required `CEP:OWNER`/`CEP:TICKET` pair, so the rule's owner/ticket requirement is met. Enforcement: review. | Satisfied |
| CEP-LINT-SECRET-SCAN | No secret-shaped strings exist in comments or string literals. Enforcement: CI workflow (lint job) and review. | Satisfied |
| CEP-LINT-ATOMIC-FILE | Line limits per declared class: 800 for `CC`, 1200 for `CEP-2`. Current largest modules: `L0/Parser.lean` at 1041 lines (`CEP-2`), `L0/Tests.lean` at 832 lines (`CEP-2`), `L0/CertKernel.lean` at 780 lines (`CC`). Enforcement: CI workflow (lint job, class-based limit check). | Satisfied at this commit |
| CEP-LINT-DOC-SYNC | A `docs/` component document with the doc-standard headings must exist for every `L0/*.lean` module. All forty-four modules are covered, including `Kernel`, `Smoke`, and the specification-chain additions. Enforcement: CI workflow (docs-sync job: existence and section checks). | Satisfied for all modules |
| CEP-LINT-MAGIC-NUMBER | Numeric literals occur only in sanctioned positions: fuel bounds derived from input sizes (`4 * src.length + 8`, `8 * tokens.length + 16`), the fixed keyword and registry tables, and literals inside example proofs. No target-dependent constants exist. Enforcement: review. | Satisfied |
| CEP-LINT-HOT-BANNED | Not applicable: no file declares `CEP-0`, and the tree contains no hot code class. | Not applicable at 0.1 |
| CEP-LINT-EMPTY-BRANCH, CEP-LINT-EMPTY-CATCH, CEP-LINT-CONSTANT-RETURN | Not applicable: Lean definitions match exhaustively, there are no exception handlers, and no definition body is a bare constant return. | Not applicable |
| CEP-LINT-MACRO-PREFIX | No macros are defined in the Lean tree at 0.1; the rule has no object of application. | Not applicable at 0.1 |
| CEP-LINT-STATUS-VALUE | `CEP:STATUS` values are restricted to `complete`, `partial`, `stub`, `placeholder`; forty-five of the forty-six headers declare `complete` and `L0/Soundness.lean` declares `partial` (with owner and ticket). Enforcement: review. | Satisfied |
| CEP-LINT-DOC-ID, CEP-LINT-DOC-FILE, CEP-LINT-DOC-TIERS, CEP-LINT-DOC-INQUISITION, CEP-LINT-UNSAFE-DOC | Reserved rules of standards.md 50.3 (implementation ticket CEP-1072): documented design, not configured in this repository, and unable to fire while no `.cep/cep_lint.json` exists. The registry-and-per-function-documentation model they define is not adopted by this Lean tree at 0.1. | Reserved |

## 4. Law mapping

The eight core laws of section 4 mapped to the Lean tree:

1. Law 1 (no hidden cost). Every module header carries `CEP:COST` with concrete bounds, for example `L0/Kernel.lean` ("checkSteps is O(S * (R + P + V + T)) over steps, rules, premises, and typing; dependency checks are O(D * E)"), `L0/Cert.lean` (per-check bounds for `validateStructure`, lookup, and `substOk`), and `L0/Parser.lean` ("Single-pass tokenizer O(n); recursive descent O(tokens)"). All functions are pure; the cost that can be hidden in Lean's runtime (string and list allocation) is covered by the stated bounds rather than by a claim of zero cost.
2. Law 2 (no silent assumptions). Every module header carries `CEP:ASSUMES`, and the language design itself removes hidden assumptions: the reusable context `Ctx` and the assumption context `LCtx` are explicit certificate fields (design.md 5.1), every binder carries its type, and no inference is performed.
3. Law 3 (no comment-only invariants). Invariants of the tree are either theorems (`Rules.lookupAssum_mem`, `Rules.apply_sound`) or compile-checked `example` proofs that `lake build` elaborates on every build. No invariant of the Lean tree rests on a comment alone.
4. Law 4 (no unmeasured hot code). No hot code exists at 0.1: no file declares `CEP-0`, and no performance claim without evidence is made anywhere in the tree. The rule is vacuously satisfied and any future hot module must arrive with benchmark evidence per section 5.1.
5. Law 5 (no unreadable hot code). Vacuously satisfied for the same reason as Law 4; the code that exists is structured for auditability (one equation per rule in `L0/Rules.lean`, one parser function per grammar production in `L0/Parser.lean`).
6. Law 6 (no unbounded failure). Every function is total and declares its failure mode in `CEP:FAILURE`: `Option` for absent results (`Env.insert`, `ruleOf`, `LCtx.discharge`), `Except Diagnostic` for parse failures (`Parser.parse`), `Bool` verdicts for checks (`TypeCheck`, `Kernel`), and `Diagnostic` lists for validators. No function panics; the six partial list accessors used in the tree (`Option.get!` inside `Name.isValid` and five field-decoding helpers in `L0/ISA.lean`) are each guarded by a preceding length or shape test and short-circuiting conjunction.
7. Law 7 (no hard-coded assumptions). Each table that could become a silent assumption lives in exactly one module: the 30 reserved keywords in `L0/Basic.lean` (`reservedKeywords`), the rule registry in `L0/Basic.lean` (`ruleRegistry`), the sort table in `L0/Parser.lean` (the private `sortOf`), and the sort-formation authority in `L0/TypeCheck.lean` (`checkSort`). No target-dependent numeric constant exists in the tree.
8. Law 8 (no stale documentation). Component documents live in `docs/`, follow the structure of `doc standard.md`, and are updated in the same commit as the code they describe. The mechanical heading check and the cep_lint `DOC-SYNC` gate are reserved pending CI.

## 5. Enforcement

What is declared today, in `lakefile.lean`:

- The package `L0` declares the library `L0` (roots `L0`) and the executable `l0` (root `Main`). One Lean linter option is configured: `linter.unusedVariables` is set to `false`.
- `lake build` elaborates every module of the tree: the root module `L0.lean` imports all forty-four modules, including the scaffold smoke-test module `L0/Smoke.lean`. The module-level `example` proofs are checked during this build, so the build is simultaneously the compile gate and the test surface of 0.1.
- `lake exe l0 --self-test` runs the fifty-test regression program of design.md 13 and reports `self-test total=50 passed=50 failed=0`; `lake exe l0 --check <file>` runs the independent certificate-verification pipeline with the research, strict, or certified profile. Exit codes follow standards.md 50.1.

What exists: the CI workflow `.github/workflows/ci.yml` (build, self-test, docs-sync, lint jobs). What is reserved: the Lean-native cep_lint port per chapter 50, driven by a `.cep/cep_lint.json` configuration containing the rule catalog of section 3, with the `DOC-SYNC` gate comparing the catalog against this document (no `.cep` directory exists at this commit). The chapter 50 self-verification gates that reference the standard's own Rust implementation of the tool apply to the standard's repository and not to this Lean tree.

## 6. Waivers

No waiver is in force; the directory `.cep/waivers/` does not exist. Waivers, when introduced, follow standards.md 34.7: they are written, temporary, and expiring, they name a rule, a component, an owner, and the required reviews, and an expired waiver triggers the extermination process of section 34. A waiver must not be used to convert a permanent deviation into a standing exception.
