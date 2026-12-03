# Verify

## Abstract

The formal verification engine architecture: verification targets with stable identity (`targetId`) and a specific revision, specification and adapter declarations with the five-rung assurance ladder and use allowances, the obligation ledger with per-obligation target revisions and staleness handling on revalidation, engine verdicts with completeness statuses, and the trust separation between the engine and the kernel. The module formalizes design.md L0-FOUNDATION-016. Inputs are the declared data described below; outputs are the deterministic checkers, classifications, and theorems listed, all total functions over Lean 4 core types.

## Formal Definitions

```lean
structure VerifyTarget where
  name : String
  targetId : String
  revision : Nat
  reprKind : String

def VerifyTarget.wf (t : VerifyTarget) : Bool

inductive AdapterStatus where
  | unspecified
  | experimental
  | tested
  | partiallyVerified
  | verified

inductive AdapterAllowance where
  | verifiedUse
  | exploration

structure SemanticAdapter where
  targetRepr : String
  modelKind : String
  status : AdapterStatus

def SemanticAdapter.usable (a : SemanticAdapter) : Bool

def SemanticAdapter.usableUnder (a : SemanticAdapter) (allowance : AdapterAllowance) : Bool

structure VerificationSpec where
  name : String
  target : String
  specKind : String

structure Obligation where
  id : Nat
  target : String
  targetRevision : Nat
  specName : String
  settled : Bool
  evidence : String
  stale : Bool := false

def registerObligation (l : Ledger) (o : Obligation) : Ledger

def settleObligation (l : Ledger) (id : Nat) (evidence : String) : Ledger × Bool

def revalidate (l : Ledger) (currentRevision : Nat) : Ledger

inductive EngineVerdict where
  | verified : String -> EngineVerdict
  | unverifiedObligations : Nat -> EngineVerdict
  | rejectedSpec : String -> EngineVerdict

def engineVerdict (l : Ledger) : EngineVerdict

structure EngineResult where
  verdict : EngineVerdict
  kernelCertificate : Option String

def EngineResult.admissible (r : EngineResult) : Bool
```

- `VerifyTarget` / `VerifyTarget.wf`: the artifact under verification, identified by its stable identity `targetId` and representation kind (016 §4.2: identity must be stable within the relevant source and analysis revisions), at a specific `revision` (§4.3: a verification run operates against a specific target revision). Well formed when name, targetId, and reprKind are nonempty.
- `AdapterStatus`: the five-rung assurance ladder of 016 §6.3: unspecified, experimental, tested, partiallyVerified, verified. A verified adapter establishes that the constructed model faithfully represents the applicable source-language semantics under its declared assumptions; each lower rung establishes progressively less, and `unspecified` declares no assurance at all.
- `AdapterAllowance`: the use allowance declared for an adapter run (016 §6.3): `verifiedUse` admits only verified adapters and may back verdicts; `exploration` admits every declared rung for exploratory work whose outputs remain evidence, never verdicts.
- `SemanticAdapter` / `SemanticAdapter.usable`: connects a target representation to a semantic model; feeds the engine only at the `verified` rung.
- `SemanticAdapter.usableUnder`: use under an allowance; verified use requires the top rung, exploration admits every declared rung except `unspecified`, whose assurance was never declared at all.
- `VerificationSpec`: a specification attached to a target.
- `Obligation`: one ledger entry; `targetRevision` records the revision of the target the obligation was registered against (016 §4.3), and `stale` marks results registered against an older revision, which must be reevaluated before use. `Ledger` is the append-only list of obligations (`abbrev Ledger : Type := List Obligation`).
- `registerObligation`: appends; never silently drops.
- `settleObligation`: settles the first entry matching the id with the given evidence; unknown ids leave the ledger unchanged and report failure. Settling does not clear staleness; revalidation does.
- `revalidate`: marks `stale` on every obligation whose `targetRevision` differs from the current revision (016 §4.3: dependent results are reevaluated or explicitly marked stale when the source, semantic model, dependencies, or relevant environment change).
- `EngineVerdict` / `engineVerdict`: verified only when every obligation is settled with nonempty evidence and none is stale; otherwise the count of open obligations (unsettled, evidence-free, or stale).
- `EngineResult` / `EngineResult.admissible`: a verdict plus optional kernel certificate; admissible for downstream use only when a verified verdict carries a kernel certificate reference, or it honestly reports open obligations. `Authority` (`engineReduces`, `engineReports`, `kernelAccepts`, `kernelRejects`) records the trust boundary.

## Algorithm

Registration is O(ledger) append; settlement is O(ledger) map plus membership; revalidation is O(ledger) map over target revisions; the verdict is O(ledger) filter; admissibility is O(1). No panics: unknown ids report failure, and stale results are never accepted as settled.

## Invariants

1. Settling a registered obligation succeeds (settle_registered).
2. The verdict is deterministic (engineVerdict_det); an empty ledger verifies (engineVerdict_empty).
3. An engine verified verdict is admissible for downstream use only with a kernel certificate reference (EngineResult.admissible, example-checked).
4. Only validated adapters feed the engine (SemanticAdapter.usable).
5. Revalidation marks obligations registered against an older revision stale (revalidate_marks_old_revision_stale); a stale obligation counts as open, so a stale verdict is never verified (engineVerdict_stale_not_verified); revalidating against the current revision clears staleness and the verdict verifies again (engineVerdict_after_revalidate_current).
6. The engine gate is exactly verified-use admission (usable_iff_verified_use): verified use requires the verified rung, exploration admits every declared rung except unspecified (experimental_exploration_only, unspecified_never_usable), whose outputs remain evidence, never verdicts.

## Integration Points

Depends on: L0.Basic, L0.Diag. Depended on by: root module L0.lean.

Exact boundary signatures:

- Exposes the obligation ledger: `def registerObligation (l : Ledger) (o : Obligation) : Ledger`, `def settleObligation (l : Ledger) (id : Nat) (evidence : String) : Ledger × Bool`, and `def revalidate (l : Ledger) (currentRevision : Nat) : Ledger` with per-obligation `targetRevision : Nat` staleness.
- Exposes the verdict: `def engineVerdict (l : Ledger) : EngineVerdict`.
- Adapter admission: `def SemanticAdapter.usable (a : SemanticAdapter) : Bool` and `def SemanticAdapter.usableUnder (a : SemanticAdapter) (allowance : AdapterAllowance) : Bool` over the five-rung `AdapterStatus`.
- The logical kernel L0.Kernel and the certificate kernel L0.CertKernel remain the acceptance authorities; an engine verdict reaches downstream use only through `EngineResult.kernelCertificate : Option String`.

## Known Limitations

- The engine model is the obligation ledger and verdict layer; the reducer, abstract interpreters, and solver integrations are future specifications (017/018).
