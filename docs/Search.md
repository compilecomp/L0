# Search

## Abstract

The search and collection layer: declared search domains, the search-source interface with declared adapters, the eleven declared strategies with coverage semantics, predicate evaluation outcomes, the collect declaration with its required-declaration check (predicate, verifier, dedup policy, budget, stopping condition, completeness policy), the fuel-bounded deterministic collect step semantics with verifier-gated admission, member evidence with verifier trust, and deduplication restricted to certified identity policies. The module formalizes design.md L0-FOUNDATION-002 3.1-6.3. Inputs are the declared data described below; outputs are the deterministic checkers, classifications, and theorems listed, all total functions over Lean 4 core types.

## Formal Definitions

```lean
inductive DomainKind where
  | finiteEnumerable | parametric | infiniteUnbounded

structure SearchDomain where
  name : String
  kind : DomainKind
  universeRef : String

def SearchDomain.supportsExhaustive (d : SearchDomain) : Bool

structure SearchSource where
  id : String
  caps : SourceCaps
  adapterDeclared : Bool

inductive Strategy where
  | enumeration | depthFirstSearch | breadthFirstSearch | symbolicExecution
  | modelChecking | constraintSolving | theoremProving | staticAnalysis
  | fuzzing | randomSampling | guidedSearch

def Strategy.coverage : Strategy -> CoverageSem

inductive PredOutcome where
  | matched | noMatch | predicateError | undecidable

structure IdentityPolicy where
  keyOf : String -> String
  certified : Bool

inductive StoppingKind where
  | sourceExhausted | budgetExhausted | conditionMet

inductive CompletenessPolicy where
  | bestEffort | requireExhaustive

inductive Completeness where
  | witnessRequired | certificateRequired | trustDeclared

structure CollectDecl where
  name : String
  domain : SearchDomain
  sources : List SearchSource
  strategy : Strategy
  predId : String
  verifierId : String
  dedupPolicy : IdentityPolicy
  budget : Nat
  stopping : StoppingKind
  completeness : CompletenessPolicy
  verification : Completeness

inductive CollectDiag where
  | emptyName
  | domainNotEnumerable
  | noUsableSource
  | strategyExhaustiveNeedsEnumerable
  | trustNeedsDeclaredSource
  | missingVerifier
  | missingDedupPolicy

def collectCheck (d : CollectDecl) : List CollectDiag

structure MemberEvidence where
  member : String
  verifierId : String
  status : EvidenceStatus

structure Verifier where
  id : String
  trust : VerifierTrust
  check : String -> Bool

structure CollectState where
  examined : Nat
  predMatches : Nat
  verifiedMatches : Nat
  invalidWitnesses : Nat
  resultDuplicates : Nat
  errors : Nat
  members : List String
  evidence : List MemberEvidence
  status : CollectStatus

def collectStep (v : Verifier) (p : IdentityPolicy) (st : CollectState)
    (e : StepEvent) : CollectState

def collectRun (v : Verifier) (p : IdentityPolicy) (fuel : Nat)
    (st : CollectState) (events : List StepEvent) : CollectState

def dedup (p : IdentityPolicy) (ms : List String) : DedupReport
```

- `DomainKind` classifies domains: `finiteEnumerable` (exhaustiveness claimable), `parametric` (declared generator), `infiniteUnbounded` (exhaustiveness never claimable). `SearchDomain.supportsExhaustive : SearchDomain -> Bool` is true exactly for `finiteEnumerable`.
- `SearchSource` carries `caps : SourceCaps` (declared `enumerable`, `supportsFilter`, `costPerProbe : Nat`) and the `adapterDeclared : Bool` flag; a source is usable only with a declared adapter.
- `Strategy` is the 11-name registry: enumeration, depthFirstSearch, breadthFirstSearch, symbolicExecution, modelChecking, constraintSolving, theoremProving, staticAnalysis, fuzzing, randomSampling, guidedSearch. `Strategy.coverage : Strategy -> CoverageSem` maps each to `fullWhenDomainFinite`, `boundedByGuide`, or `boundedBySample`; only enumeration claims exhaustive coverage (`Strategy.claimsExhaustive`).
- `PredOutcome` is the four-outcome classification of one candidate evaluation: `matched`, `noMatch`, `predicateError`, `undecidable`; Unknown and Error are never silently interpreted as False.
- `IdentityPolicy` carries the canonical key function `keyOf : String -> String` and the `certified : Bool` flag recording that the underlying relation is PROVEN to be an equivalence relation.
- `CollectDecl` declares the whole collection: domain, sources, strategy, `predId`, `verifierId`, `dedupPolicy : IdentityPolicy`, `budget : Nat` (0 = declared unbounded research mode), `stopping : StoppingKind`, `completeness : CompletenessPolicy`, `verification : Completeness`. There are no implicit defaults.
- `collectCheck : CollectDecl -> List CollectDiag` returns the declaration diagnostics in a deterministic order; the verifier is mandatory and the dedup policy must be certified.
- `MemberEvidence` records `member : String`, `verifierId : String`, and `status : EvidenceStatus` (`unverified`, `witnessChecked`, `certified`); every admitted member carries its evidence.
- `Verifier` carries `trust : VerifierTrust` (`untrusted`, `declared`, `kernelBacked`) and the executable `check : String -> Bool` run on every candidate before admission.
- `CollectState` counters: `examined`, `predMatches` (True), `verifiedMatches` (True AND verified), `invalidWitnesses` (matches whose verification failed), `resultDuplicates` (verified candidates already present), `errors`; plus `members : List String`, `evidence : List MemberEvidence`, `status : CollectStatus`.
- `collectStep : Verifier -> IdentityPolicy -> CollectState -> StepEvent -> CollectState` is one deterministic step with verifier-gated admission.
- `collectRun` folds events under fuel until the state is no longer running or the events are exhausted.
- `dedup : IdentityPolicy -> List String -> DedupReport` partitions members into kept and dropped; an uncertified policy returns the input unchanged and drops nothing.

## Algorithm

1. `collectCheck` validates a declaration: nonempty name, usable source, exhaustive strategies only on finite-enumerable domains, declared-trust only with a declared source, nonempty `verifierId`, and a certified `dedupPolicy`. O(declaration).
2. `collectStep` consumes one `StepEvent`: on a predicate match it runs the verifier on the candidate BEFORE admission. A match that fails verification is an invalid witness: counted in `invalidWitnesses` and never inserted. A verified match whose canonical identity is already present is a result duplicate: counted in `resultDuplicates` and not re-inserted. A verified new match is appended to `members` with a `witnessChecked` evidence record. `undecidable` and `noMatch` only advance `examined`; `predicateError` increments `errors` and aborts the run.
3. `collectRun` iterates `collectStep` under fuel, stopping when the status leaves `running`.
4. `dedupGo` folds over the member list, keeping the first member of each equivalence class under the certified policy and reporting the dropped members; with `certified = false` it returns the input unchanged (INV-23).
5. `certifiedOk` accepts a `certified` evidence record only when the named verifier exists and is kernel-backed or declared.

`collectCheck` is O(size of declaration + registry); `collectStep` is O(verifier cost + member scan) per step; `collectRun` is O(steps * that); `dedup` is O(n^2) over members.

## Invariants

1. The collect step is deterministic (collectStep_det) and its examined counter is monotone (collectStep_examined_mono).
2. Every match is verified before admission: a failed verification is recorded as an invalid witness and never inserted into members or evidence (collectStep_rejects_unverified); a verified new match is admitted with an evidence record (collectStep_admits_verified); a verified duplicate is counted, not re-inserted (collectStep_duplicate_not_reinserted).
3. Certification requires a declared, trusted verifier (certifiedOk, certifiedOk_untrusted).
4. Deduplication keeps at least one representative per equivalence class (dedup_representative); an uncertified identity policy cannot drive deduplication — the input is returned unchanged and nothing is dropped (dedup_uncertified_identity, INV-23).
5. Exhaustive strategies require finite-enumerable domains (collectCheck); a collect declaration without a verifier or without a certified dedup policy is rejected (missingVerifier, missingDedupPolicy).
6. The step function aborts exactly on a predicate error (collectStep_verified); True is not the same as verified (INV-28).

## Integration Points

Depends on: L0.Basic, L0.Diag. Depended on by: L0.Report (consumes `PredOutcome`, `CollectStatus`, `Strategy`, `SearchDomain`, `StoppingKind`, `CollectState`), L0.Generate, and the root module L0.lean.

Cross-module signatures:

- `L0.collectCheck (d : CollectDecl) : List CollectDiag` — the declaration gate.
- `L0.collectStep (v : Verifier) (p : IdentityPolicy) (st : CollectState) (e : StepEvent) : CollectState` — the admission semantics consumed by the collect layer.
- `L0.collectRun (v : Verifier) (p : IdentityPolicy) (fuel : Nat) (st : CollectState) (events : List StepEvent) : CollectState` — the fuel-bounded run.
- `L0.dedup (p : IdentityPolicy) (ms : List String) : DedupReport` — the dedup worker.
- `L0.certifiedOk (m : MemberEvidence) (vs : List Verifier) : Bool` — the verifier-trust check.

## Known Limitations

- Key injectivity and certificate re-verification are out of scope; evidence references are checked structurally only.
- The predicate itself is external to the module: outcomes arrive as events; only `matched` events trigger the in-module verifier gate.
