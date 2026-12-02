# Diag

## Abstract

Diag is the diagnostic presentation and acceptance-policy layer of the L0 compiler (design.md section 7). It renders a diagnostic to a single-line string, sorts diagnostic lists into a canonical stable order, aggregates the highest severity of a diagnostic list, propagates proof statuses from local proof facts and dependency statuses, decides profile admission for single declaration statuses and for whole builds, emits diagnostics for sorry holes (design.md 7.3) and unresolved proof obligations, produces the status report block for a theorem with an unresolved hole, and renders terms for display. Inputs are the foundation types of L0.Basic (`Diagnostic`, `DiagCode`, `Severity`, `ProofStatus`, `Profile`, `SorryInfo`, `Term`, `TermList`, `Lit`); outputs are strings, lists of strings, lists of diagnostics, proof statuses, and booleans. The module performs no parsing and no certificate verification.

## Formal Definitions

All declarations live in the namespace `L0.Diag`. All functions are pure and total.

- `Diag.render (d : Diagnostic) : String` maps `d` to `d.code.code ++ " " ++ d.subject ++ ": " ++ d.detail`.
- `Diag.sortDiagnostics (ds : List Diagnostic) : List Diagnostic` is a stable merge sort under the composite key `(d.code.code, d.subject, d.detail)` with code-point lexicographic string order.
- `Diag.maxSeverity (ds : List Diagnostic) : Option Severity` is the rank-maximum of `d.code.severity` over `ds`; it is `none` if and only if `ds = []`.
- `Diag.severityRank (s : Severity) : Nat` maps `fatal` to 3, `error` to 2, `warning` to 1, `notice` to 0.
- `Diag.propagate (ownHole : Bool) (ownValid : Bool) (depStatuses : List ProofStatus) : ProofStatus` computes the declaration status per design.md 7.4.
- `Diag.profileAllows (p : Profile) (st : ProofStatus) : Bool` decides single-declaration admission per design.md 7.5.
- `Diag.buildAdmits (p : Profile) (statuses : List ProofStatus) : Bool` is the conjunction of `profileAllows p` over `statuses`.
- `Diag.sorryDiagnostics (subject : String) (holes : List SorryInfo) : List Diagnostic` emits L0-W001 diagnostics per design.md 7.3.
- `Diag.obligationDiagnostics (subject : String) (holes : List SorryInfo) : List Diagnostic` emits one L0-W005 diagnostic per unresolved hole.
- `Diag.statusReport (subject : String) (expected : Term) (st : ProofStatus) (holes : List SorryInfo) (valid : Bool) : List String` produces the report lines of design.md 7.3.
- `Diag.termRender (t : Term) : String` is the display renderer for terms.

Domain and range: all fields of the input structures are total data; `String` fields may be empty. design.md 7.3 requires `SorryInfo.reason` and `SorryInfo.owner` to be nonempty for a documented hole; emptiness is detected and reported by `sorryDiagnostics` and `statusReport`, not assumed away.

## Algorithm

1. Rendering (`render`): a fixed number of string concatenations. Cost O(|output|).
2. Ordering (`sortDiagnostics`): stable merge sort. The list is split at `n/2` with `List.take` and `List.drop`, both halves are sorted recursively, and the halves are merged under the strict composite-key order (code-point comparison of the key component strings). The merge prefers the left element on equal keys, so equal-key diagnostics keep their input order. Recursion is fuel-bounded (top-level fuel equals the list length; the merge receives fuel `l.length + r.length`), which makes every recursive call structurally decreasing while the fuel remains provably sufficient. Time O(n log n) comparisons; O(n) auxiliary space.
3. Severity aggregation (`maxSeverity`): single pass; each element replaces the accumulator when its rank is strictly greater. Cost O(n).
4. Proof-status propagation (`propagate`); conditions are checked in order and the first match wins:

   | # | Condition | Result |
   |---|-----------|--------|
   | 1 | some dependency status is in {incomplete, invalid, blocked} | blocked |
   | 2 | `ownValid = false` | invalid |
   | 3 | `ownHole = true` | incomplete |
   | 4 | otherwise | certified |

   Condition 1 dominates because design.md 7.4 defines Blocked as "a dependency is incomplete or invalid". Condition 2 precedes condition 3 because a failed certificate verdict is the stronger report when both a hole and a failed certificate exist. Cost O(|deps|).
5. Profile admission (`profileAllows`): research admits every status, since design.md 7.5 allows unfinished proofs in research builds with diagnostics; strict and certified admit only certified. `buildAdmits` is the conjunction over all declaration statuses and is vacuously true for the empty build. Cost O(n).
6. Sorry diagnostics (`sorryDiagnostics`): per hole in input order, one L0-W001 "explicit sorry" when `unresolved` holds, and one L0-W001 "undocumented proof hole" when `reason` or `owner` is empty; a single hole can yield both diagnostics. Cost O(number of holes).
7. Obligation diagnostics (`obligationDiagnostics`): one L0-W005 with detail "unresolved proof obligation " followed by the hole id, per unresolved hole, in input order. Cost O(number of holes).
8. Status report (`statusReport`): five fixed lines (subject; proof status label as Certified, Incomplete, Invalid, or Blocked; rendered expected proposition; documentation Missing or Present; certificate verdict) plus a sixth action line exactly when the status is not certified. Cost O(|termRender output|).
9. Term rendering (`termRender`): structural recursion over `Term`. Specified shapes: `var x` renders as `x`; `app f args` renders as `f(a1,a2)`; `imp P Q` renders as `(P -> Q)`; `all x A P` renders as `forall (x : _) . P` with the binder type rendered as `_`; `lit (nat n)` renders `n` in decimal. Every other constructor renders a fixed head shape with filler tokens `...` for elided subterms: `qual` renders its dotted path; `lam` renders `lambda (x : _) => ...`; `ex` renders `exists (x : _) . ...`; `eq` renders `(... = ...)`; `and` renders `(... && ...)`; `or` renders `(... || ...)`; `not` renders `(! ...)`; `int`, `rat`, and `bool` literals render their values. Cost O(size of the term reached before elision).

## Invariants

1. `Diag.sortDiagnostics ds` is a permutation of `ds`.
2. The output of `Diag.sortDiagnostics` is non-decreasing under the composite key order and stable: diagnostics with equal keys appear in their input relative order.
3. `Diag.maxSeverity ds = none` if and only if `ds = []`; otherwise the result is `some s` where `s` is the input severity with the highest rank. Ranks are pairwise distinct, so `s` is unique.
4. `Diag.propagate` never returns `certified` when any dependency status is not `certified`, when `ownValid = false`, or when `ownHole = true`.
5. `Diag.profileAllows .strict st = Diag.profileAllows .certified st = (st = .certified)` for every status `st`, and `Diag.profileAllows .research st = true` for every status.
6. `Diag.buildAdmits p statuses = true` if and only if every status in `statuses` satisfies `Diag.profileAllows p`; the empty list is admitted for every profile.
7. `render`, `termRender`, and `statusReport` are pure functions of their arguments: equal inputs produce equal outputs.
8. Each `SorryInfo` contributes at most one "explicit sorry" and at most one "undocumented proof hole" diagnostic, and `sorryDiagnostics` preserves the hole input order.
9. `statusReport` produces exactly 5 lines when `st = certified` and exactly 6 lines otherwise.

## Integration Points

Depends on: `L0.Basic` with the exact items
`Diagnostic {code : DiagCode, subject : String, detail : String}`;
`DiagCode.code : DiagCode → String`;
`DiagCode.severity : DiagCode → Severity`;
`Severity` with constructors `fatal`, `error`, `warning`, `notice`;
`ProofStatus` with constructors `certified`, `incomplete`, `invalid`, `blocked`;
`Profile` with constructors `research`, `strict`, `certified`;
`SorryInfo {id : String, expected : Term, reason : String, owner : String, unresolved : Bool}`;
`Term` with constructors `var`, `qual`, `app`, `lam`, `all`, `ex`, `eq`, `and`, `or`, `imp`, `not`, `lit`;
`TermList` with constructors `nil`, `cons`;
`Lit` with constructors `nat`, `int`, `rat`, `bool`;
`TermList.toList : TermList → List Term`.

Depended on by: `L0.Kernel` (status propagation after certificate checking), which consumes
`Diag.propagate : Bool → Bool → List ProofStatus → ProofStatus` and the emission functions
`Diag.sorryDiagnostics : String → List SorryInfo → List Diagnostic` and
`Diag.obligationDiagnostics : String → List SorryInfo → List Diagnostic`.
`Main` (build acceptance and reporting), which consumes
`Diag.buildAdmits : Profile → List ProofStatus → Bool`,
`Diag.profileAllows : Profile → ProofStatus → Bool`,
`Diag.maxSeverity : List Diagnostic → Option Severity`,
`Diag.sortDiagnostics : List Diagnostic → List Diagnostic`,
`Diag.render : Diagnostic → String`,
`Diag.statusReport : String → Term → ProofStatus → List SorryInfo → Bool → List String`, and
`Diag.termRender : Term → String`.

## Known Limitations

1. Registry severities are informational only. `DiagCode.severity` (including the ERROR entries for W004, W006, and W009 in the design.md 7.2 catalog) does not influence build acceptance; acceptance is status/profile driven through `propagate`, `profileAllows`, and `buildAdmits` per design.md 7.4-7.5. The severity policy for acceptance is expressed by proof statuses, not by W-code severities.
2. `termRender` is display-only and lossy: constructors outside the specified set render with fixed head shapes and filler tokens, binder types render as `_`, and the output is not parsable back to a `Term`. A quantified implication renders with parentheses (for example `(P -> P)`), which differs from the design.md 7.3 sample line `Expected proposition: P -> P` in bracket shape only.
3. `statusReport` reports "Documentation: Present" for an empty hole list, because the documentation condition is a conjunction over holes and is vacuously true.
4. `sorryDiagnostics` can emit two diagnostics for a single hole when that hole is both unresolved and undocumented; consumers that require one diagnostic per hole must aggregate.
5. `sortDiagnostics` is not an in-place sort; it allocates intermediate lists. The comparison count is O(n log n) for every input.
6. String order is Unicode code-point lexicographic. It matches ASCII identifier order but is not locale-aware collation.
