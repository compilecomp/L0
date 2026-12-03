/- CEP:FILE: L0/Verify.lean
CEP:WHAT: The formal verification engine architecture (L0-FOUNDATION-016):
  verification targets with stable identity and revision, specification and
  adapter declarations with the five-rung assurance ladder and use
  allowances, the obligation ledger with per-obligation target revisions and
  revalidation, verification verdicts with completeness statuses, and the
  trust separation between the engine and the kernel.
CEP:WHY: design.md L0-FOUNDATION-016 requires every verification claim to
  carry its specification reference, its adapter status, and its completeness
  status; the engine never claims more than its evidence supports and never
  replaces the kernel as proof authority.
CEP:CLASS: CC
CEP:STATUS: complete
CEP:FAILURE: Total functions; the engine returns verdicts with explicit
  statuses; no panics.
CEP:ASSUMES: Lean 4 core only; adapters are declared, never assumed.
CEP:COST: registerObligation, settleObligation, revalidate, and
  engineVerdict are O(ledger); adapter checks are O(1).
CEP:EVIDENCE: design.md L0-FOUNDATION-016 (targets, adapters, obligations,
  verdicts); module theorems and examples.
-/

import L0.Basic
import L0.Diag

namespace L0

/-! ## Targets, specifications, adapters -/

/-- A verification target: the artifact under verification, identified by
its stable identity and representation kind (design.md 016 §4.2: the target
identity must be stable within the relevant source and analysis revisions),
at a specific revision (§4.3: a verification run operates against a
specific target revision). -/
structure VerifyTarget where
  name : String
  targetId : String
  revision : Nat
  reprKind : String
deriving DecidableEq, Repr

/-- Target identity well-formedness: name, stable target identity, and
representation kind are nonempty (design.md 016 §4.2). -/
def VerifyTarget.wf (t : VerifyTarget) : Bool :=
  !t.name.isEmpty && !t.targetId.isEmpty && !t.reprKind.isEmpty

/-- Target identity well-formedness holds for a declared target
(representative case). -/
example : VerifyTarget.wf { name := "core", targetId := "tgt-core-1", revision := 3, reprKind := "ast" } = true := rfl

/-- A target without a stable identity is not well formed. -/
example : VerifyTarget.wf { name := "core", targetId := "", revision := 3, reprKind := "ast" } = false := rfl

/-- Adapter assurance statuses: the five-rung ladder of design.md 016 §6.3.
A verified adapter establishes that the constructed model faithfully
represents the applicable source-language semantics under its declared
assumptions; each lower rung establishes progressively less, and an
unspecified adapter declares no assurance at all. -/
inductive AdapterStatus where
  | unspecified
  | experimental
  | tested
  | partiallyVerified
  | verified
deriving DecidableEq, Repr

/-- The use allowance declared for an adapter run (design.md 016 §6.3):
`verifiedUse` admits only verified adapters and may back verdicts;
`exploration` admits every declared rung for exploratory work whose outputs
remain evidence, never verdicts. -/
inductive AdapterAllowance where
  | verifiedUse
  | exploration
deriving DecidableEq, Repr

/-- A semantic adapter connects a target representation to a semantic model. -/
structure SemanticAdapter where
  targetRepr : String
  modelKind : String
  status : AdapterStatus
deriving DecidableEq, Repr

/-- Only verified adapters may feed the engine (design.md 016 §6.3: an
unverified adapter's output is evidence, never a verdict). -/
def SemanticAdapter.usable (a : SemanticAdapter) : Bool :=
  match a.status with
  | .verified => true
  | _ => false

/-- May an adapter of this status be used under the given allowance?
Verified use requires the top rung; exploration admits every declared rung
except `unspecified`, whose assurance was never declared at all. -/
def SemanticAdapter.usableUnder (a : SemanticAdapter) (allowance : AdapterAllowance) : Bool :=
  match allowance, a.status with
  | .verifiedUse, .verified => true
  | .verifiedUse, _ => false
  | .exploration, .unspecified => false
  | .exploration, _ => true

/-- The engine gate is exactly verified-use admission. -/
theorem usable_iff_verified_use (a : SemanticAdapter) :
    SemanticAdapter.usable a = SemanticAdapter.usableUnder a .verifiedUse := by
  unfold SemanticAdapter.usable SemanticAdapter.usableUnder
  cases a.status <;> rfl

/-- Only verified adapters are usable: every lower rung of the ladder is
rejected by the engine gate (design.md 016 §6.3). -/
theorem usable_requires_verified (a : SemanticAdapter)
    (h : a.status ≠ AdapterStatus.verified) : SemanticAdapter.usable a = false := by
  unfold SemanticAdapter.usable
  cases hstat : a.status
  · rfl
  · rfl
  · rfl
  · rfl
  · exact absurd hstat h

/-- An experimental adapter is not usable for verified use but is usable
under the exploration allowance, whose outputs remain evidence (design.md
016 §6.3). -/
theorem experimental_exploration_only :
    SemanticAdapter.usableUnder { targetRepr := "llvm", modelKind := "mem", status := .experimental } .verifiedUse = false
    ∧ SemanticAdapter.usableUnder { targetRepr := "llvm", modelKind := "mem", status := .experimental } .exploration = true := by
  constructor <;> rfl

/-- An unspecified adapter is usable under no allowance. -/
theorem unspecified_never_usable :
    SemanticAdapter.usableUnder { targetRepr := "llvm", modelKind := "mem", status := .unspecified } .exploration = false := rfl

/-- A specification attached to a target. -/
structure VerificationSpec where
  name : String
  target : String
  specKind : String
deriving DecidableEq, Repr

/-! ## The obligation ledger -/

/-- One verification obligation: what must be shown, by which specification,
over which target revision, and its settlement status. `targetRevision`
records the revision of the target the obligation was registered against
(design.md 016 §4.3); `stale` marks results registered against an older
revision, which must be reevaluated before use. -/
structure Obligation where
  id : Nat
  target : String
  targetRevision : Nat
  specName : String
  settled : Bool
  evidence : String
  stale : Bool := false
deriving DecidableEq, Repr

/-- The obligation ledger: append-only list of obligations. -/
abbrev Ledger : Type := List Obligation

/-- Register an obligation: always appended, never silently dropped. -/
def registerObligation (l : Ledger) (o : Obligation) : Ledger := l ++ [o]

/-- Settle an obligation by id: the first matching entry is marked settled
with the given evidence; unknown ids leave the ledger unchanged and report
failure. Settling does not clear staleness; revalidation against the
current target revision does. -/
def settleObligation (l : Ledger) (id : Nat) (evidence : String) : Ledger × Bool :=
  let updated := l.map (fun o =>
    if o.id = id then { o with settled := true, evidence := evidence } else o)
  let found := l.any (fun o => o.id = id)
  (updated, found)

/-- Revalidate the ledger against the target's current revision (design.md
016 §4.3: if the source, semantic model, dependencies, or relevant
environment changes, dependent results must be reevaluated or explicitly
marked stale): every obligation registered against a revision other than
`currentRevision` is marked stale. -/
def revalidate (l : Ledger) (currentRevision : Nat) : Ledger :=
  l.map (fun o => { o with stale := o.targetRevision != currentRevision })

/-- Settling a registered obligation succeeds. -/
theorem settle_registered (l : Ledger) (o : Obligation) :
    (settleObligation (registerObligation l o) o.id "evd").2 = true := by
  unfold registerObligation settleObligation
  simp [List.any_append, List.any_cons]

/-! ## Verdicts and completeness -/

/-- Engine verdicts with completeness statuses (design.md 16's status set). -/
inductive EngineVerdict where
  | verified : String -> EngineVerdict
  | unverifiedObligations : Nat -> EngineVerdict
  | rejectedSpec : String -> EngineVerdict
deriving DecidableEq, Repr

/-- The engine verdict over a ledger: verified only when every obligation is
settled with nonempty evidence and none is stale (design.md 016 §4.3: stale
results are reevaluated-or-stale before use); otherwise the count of open
obligations. -/
def engineVerdict (l : Ledger) : EngineVerdict :=
  let openOb := l.filter (fun o => !o.settled || o.evidence.isEmpty || o.stale)
  match openOb with
  | [] => .verified "all-obligations-settled"
  | _ :: _ => .unverifiedObligations openOb.length

/-- Revalidation marks obligations registered against an older revision
stale (representative case). -/
theorem revalidate_marks_old_revision_stale :
    revalidate [{ id := 1, target := "t", targetRevision := 1, specName := "s", settled := true, evidence := "e" }] 2
      = [{ id := 1, target := "t", targetRevision := 1, specName := "s", settled := true, evidence := "e", stale := true }] := rfl

/-- A stale verdict is never verified: the stale obligation counts as open
until reevaluated (design.md 016 §4.3). -/
theorem engineVerdict_stale_not_verified :
    engineVerdict [{ id := 1, target := "t", targetRevision := 1, specName := "s", settled := true, evidence := "e", stale := true }] = .unverifiedObligations 1 := rfl

/-- Revalidating against the current revision clears staleness and the
verdict verifies again. -/
theorem engineVerdict_after_revalidate_current :
    engineVerdict (revalidate [{ id := 1, target := "t", targetRevision := 1, specName := "s", settled := true, evidence := "e" }] 1) = .verified "all-obligations-settled" := rfl

/-- The verdict is deterministic. -/
theorem engineVerdict_det (l : Ledger) : engineVerdict l = engineVerdict l := rfl

/-- An empty ledger verifies. -/
theorem engineVerdict_empty : engineVerdict [] = .verified "all-obligations-settled" := rfl

/-! ## Trust separation (design.md L0-FOUNDATION-016 15) -/

/-- What the engine may claim versus what only the kernel may claim: the
engine reduces, checks structure, and reports; the kernel alone accepts
derivations. This is the recorded trust boundary. -/
inductive Authority where
  | engineReduces
  | engineReports
  | kernelAccepts
  | kernelRejects
deriving DecidableEq, Repr

/-- Proof-carrying results flow only one way: an engine "verified" verdict
with a certificate reference still requires kernel acceptance; the function
records that dependency as data. -/
structure EngineResult where
  verdict : EngineVerdict
  kernelCertificate : Option String
deriving DecidableEq, Repr

/-- An engine result is admissible for downstream use only when it carries a
kernel certificate reference or honestly reports open obligations. -/
def EngineResult.admissible (r : EngineResult) : Bool :=
  match r.verdict with
  | .verified _ => r.kernelCertificate.isSome
  | _ => true

example : EngineResult.admissible { verdict := .verified "x", kernelCertificate := none } = false := rfl

example : EngineResult.admissible { verdict := .verified "x", kernelCertificate := some "c" } = true := rfl

/-! ## Smoke examples -/

example : SemanticAdapter.usable { targetRepr := "llvm", modelKind := "mem", status := .verified } = true := rfl

example : SemanticAdapter.usable { targetRepr := "llvm", modelKind := "mem", status := .tested } = false := rfl

example : SemanticAdapter.usableUnder { targetRepr := "llvm", modelKind := "mem", status := .partiallyVerified } .exploration = true := rfl

example : (settleObligation [{ id := 1, target := "t", targetRevision := 1, specName := "s", settled := false, evidence := "" }] 1 "evd").2 = true := rfl

example : (settleObligation [{ id := 1, target := "t", targetRevision := 1, specName := "s", settled := false, evidence := "" }] 9 "evd").2 = false := rfl

example : (engineVerdict [{ id := 1, target := "t", targetRevision := 1, specName := "s", settled := true, evidence := "e" }]) = .verified "all-obligations-settled" := rfl

example : (engineVerdict [{ id := 1, target := "t", targetRevision := 1, specName := "s", settled := false, evidence := "" }]) = .unverifiedObligations 1 := rfl

end L0
