# Cert

## Abstract

Cert validates the structural well-formedness of parsed proof certificates (design.md 5.1) and enforces the proof-hole documentation rules of design.md 7.3. The input is a `Cert` value whose field contents are untrusted; the outputs are a deterministically ordered list of `Diagnostic` values, step-lookup and hole-selection queries, a substitution-list well-formedness predicate, and a one-line summary string. An empty diagnostic list is the precondition for the kernel to proceed to step checking, which is step 1 of the `CHECK_CERTIFICATE` procedure (design.md 8.2).

## Formal Definitions

All declarations live in `namespace L0` and are defined in `L0/Cert.lean`.

| Declaration | Signature |
| --- | --- |
| `Cert.validateStructure` | `Cert -> List Diagnostic` |
| `Cert.stepsById` | `Cert -> List (String x Step)` |
| `Cert.findStep` | `Cert -> String -> Option Step` |
| `Cert.conclOf` | `Cert -> String -> Option Term` |
| `Cert.unresolvedHoles` | `Cert -> List SorryInfo` |
| `Cert.holeFree` | `Cert -> Bool` |
| `Cert.substOk` | `List Subst -> Bool` |
| `Cert.summary` | `Cert -> String` |

Diagnostic emission contract of `Cert.validateStructure`. Each failing instance yields exactly one `Diagnostic`. Certificate-level findings use the certificate id as subject; step-level findings use the subject `"<certId>/<stepId>"`.

| Check | Code | Detail | Subject | Multiplicity |
| --- | --- | --- | --- | --- |
| 1 | `L0-E004` | `invalid certificate identifier` | certificate id | at most one |
| 2 | `L0-E004` | `duplicate step identifier` | `<certId>/<stepId>` | one per empty step id; one per duplicated id beyond its first occurrence |
| 3 | `L0-E004` | `unresolved premise reference` | `<certId>/<stepId>` | one per premise reference that does not name a strictly earlier step |
| 4 | `L0-E003` | `unregistered rule` | `<certId>/<stepId>` | one per step whose rule fails `ruleOf` |
| 5 | `L0-E004` | `duplicate dependency` | certificate id | one per dependency beyond its first occurrence |
| 6 | `L0-E004` | `invalid dependency identifier` | certificate id | one per invalid dependency entry |
| 7 | `L0-W001` | `undocumented proof hole` | certificate id | one per hole with an empty `reason` or `owner` |
| 7 | `L0-W001` | `explicit sorry` | certificate id | one per unresolved hole |
| 8 | `L0-E004` | `conclusion differs from target` | certificate id | at most one |

Constraints:

1. An identifier check accepts a string `s` if and only if `s` is nonempty, `Name.isValid s = true`, and `Name.isReserved s = false` (design.md 3.1).
2. A premise reference `p` of the step at index `i` resolves if and only if `p` equals the id of the step at some index `j < i`. Forward and self references are rejected.
3. An unresolved, undocumented hole yields two `L0-W001` diagnostics, in the order listed above (design.md 7.3).
4. `Cert.findStep` returns the first step with a matching id in declaration order; `Cert.stepsById` pairs each step with its own id field and preserves declaration order.
5. `Cert.unresolvedHoles` selects the holes with `unresolved = true` in declaration order; `Cert.holeFree` is the emptiness test on that list.
6. `Cert.substOk` holds if and only if every substitution variable passes the identifier check and no variable name occurs twice in the list. Value typing is outside this predicate.
7. `Cert.summary` renders `"<id> steps=<n> holes=<k> deps=<m>"`, where `n`, `k`, `m` are the numbers of steps, unresolved holes, and dependencies.
8. Conclusion/target agreement is structural equality (`==` on the derived `DecidableEq` of `Term`).

## Algorithm

`Cert.validateStructure` performs eight checks in a fixed order and concatenates their diagnostics without sorting:

1. Check the certificate identifier; at most one diagnostic.
2. Scan the steps in declaration order, carrying the ids of previously seen nonempty ids; report each empty id once and each id beyond its first occurrence once.
3. Scan the steps in declaration order, carrying the ids of all earlier steps; report each premise reference that is not found among them.
4. Scan the steps in declaration order; report each step whose rule string fails `ruleOf` (the empty string fails resolution).
5. Scan the dependencies in list order, carrying seen ids; report each id beyond its first occurrence.
6. Scan the dependencies in list order; report each invalid identifier entry.
7. Scan the holes in list order; per hole, first the documentation check, then the unresolved check.
8. Compare `conclusion` and `target` as terms; report a mismatch once.

With `S` steps, `P` total premise references, `D` dependencies, and `H` holes, premise resolution performs one linear scan of at most `S` earlier ids per reference, giving `O(S*P)` for check 3. Checks 1, 2, 4, 5, 6, 7 are `O(S + D + H)` plus constant-factor scans of the 29-entry keyword table and the 13-entry rule registry of `L0.Basic`. Check 8 compares two terms and is `O(|t|)` in term size. Total time is `O(S*P + |target|)`; space is `O(S + D + H)` for the emitted diagnostics and the id accumulators.

Assumptions: the certificate is already parsed; `reservedKeywords` and `ruleRegistry` are constants of `L0.Basic`; all functions are total and allocate only the returned lists.

## Invariants

1. If `Cert.validateStructure pi = []`, then every premise reference of every step names a strictly earlier step; the step reference graph is acyclic and topologically ordered by declaration.
2. Every emitted diagnostic code is `L0-E003`, `L0-E004`, or `L0-W001`; all three exist in the design.md 7.2 registry.
3. The diagnostic list is a pure function of the certificate value: checks in the documented order, steps in declaration order, premises, dependencies, and holes in list order (design.md 8.5). The module performs no sorting.
4. Every unresolved hole contributes at least one `L0-W001`; every hole with an empty `reason` or `owner` contributes at least one `L0-W001`; documentation never resolves a hole (design.md 7.3).
5. `Cert.holeFree pi = true` holds if and only if `Cert.unresolvedHoles pi = []`.
6. `Cert.findStep` returns the first step with the requested id in declaration order, and `Cert.stepsById` preserves declaration order.
7. If `Cert.validateStructure pi = []`, then `pi.id` is a valid non-reserved identifier, all step ids are nonempty and pairwise unique, all step rules resolve in the registry, all dependency entries are valid non-reserved identifiers without duplicates, and `pi.conclusion` equals `pi.target` as terms.
8. All functions are total: every input, including malformed field contents, produces a defined result; no function panics.

## Integration Points

Depends on: `L0.Basic`
- Types: `Cert`, `Step`, `Subst`, `SorryInfo`, `Term` (with derived `DecidableEq`), `Diagnostic`, `DiagCode`, and `RuleId` (result type of `ruleOf`).
- Functions: `Name.isValid : String -> Bool`, `Name.isReserved : String -> Bool`, `ruleOf : String -> Option RuleId`.

Depended on by:
- `L0.Kernel`: calls `Cert.validateStructure : Cert -> List Diagnostic` as step 1 of `CHECK_CERTIFICATE` (design.md 8.2) and uses `Cert.findStep : Cert -> String -> Option Step` and `Cert.conclOf : Cert -> String -> Option Term` during step checking (design.md 8.2 step 7).
- `L0.Parser`: parses the `Cert` values (the `Cert` and `Step` types themselves are declared in `L0.Basic` and validated here); `Cert.stepsById : Cert -> List (String x Step)` is the canonical step enumeration for downstream passes.
- The CLI and the declaration validator: use `Cert.summary : Cert -> String`, `Cert.holeFree : Cert -> Bool`, and `Cert.unresolvedHoles : Cert -> List SorryInfo` for reporting and proof-status propagation (design.md 7.4).

## Known Limitations

- Conclusion/target agreement is structural equality, not definitional equality. Alpha-equivalent but syntactically different terms are reported as differing. The kernel re-verifies the final conclusion against the theorem statement (design.md 8.2 step 9).
- Premise resolution is a linear scan per reference; no index over step ids is built, so validation is `O(S*P)`.
- The `deps` field is checked for shape only (identifier validity and uniqueness). Dependency existence, authorization, and circularity are kernel and environment checks (design.md 8.2 steps 2, 3, and 10); `L0-E008` is not emitted here.
- Empty step identifiers are reported under the same code and detail as duplicate step identifiers, per the single code/detail pair assigned to that check; the subject of such a diagnostic is `"<certId>/"`.
- `Cert.substOk` checks substitution names only: validity, non-reservation, and uniqueness. Substitution typing and the rejection of trivial self-substitutions are kernel checks (design.md 8.2 step 7c).
- A certificate that passes structural validation is not a proven theorem. Rule side conditions, substitution typing, premise conclusions, and the final conclusion are verified exclusively by the kernel (design.md 5.3, 8.2).
- `ruleOf` and `Name.isReserved` are linear scans of constant-size tables; their cost grows with the registry and keyword tables, not with the certificate.
- Identifiers are compared as raw strings; no normalization or trimming is applied.
