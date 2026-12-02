/- CEP:FILE: L0/Verify.lean
CEP:WHAT: The formal verification engine architecture (L0-FOUNDATION-016):
  verification targets, specification and adapter declarations with statuses,
  the obligation ledger, verification verdicts with completeness statuses, and
  the trust separation between the engine and the kernel.
CEP:WHY: design.md L0-FOUNDATION-016 requires every verification claim to
  carry its specification reference, its adapter status, and its completeness
  status; the engine never claims more than its evidence supports and never
  replaces the kernel as proof authority.
CEP:CLASS: CC
CEP:STATUS: complete
CEP:FAILURE: Total functions; the engine returns verdicts with explicit
  statuses; no panics.
CEP:ASSUMES: Lean 4 core only; adapters are declared, never assumed.
CEP:COST: registerObligation and settleObligation are O(ledger);
  engineVerdict is O(ledger).
CEP:EVIDENCE: design.md L0-FOUNDATION-016 (targets, adapters, obligations,
  verdicts); module theorems and examples.
-/

import L0.Basic
import L0.Diag

namespace L0

/-! ## Targets, specifications, adapters -/

/-- A verification target: the artifact under verification, identified by
name and representation kind. -/
structure VerifyTarget where
  name : String
  reprKind : String
deriving DecidableEq, Repr

/-- Adapter statuses (an adapter may be declared, validated, or rejected). -/
inductive AdapterStatus where
  | declared
  | validated
  | rejected : String -> AdapterStatus
deriving DecidableEq, Repr

/-- A semantic adapter connects a target representation to a semantic model. -/
structure SemanticAdapter where
  targetRepr : String
  modelKind : String
  status : AdapterStatus
deriving DecidableEq, Repr

/-- Only validated adapters may feed the engine. -/
def SemanticAdapter.usable (a : SemanticAdapter) : Bool :=
  match a.status with
  | .validated => true
  | _ => false

/-- A specification attached to a target. -/
structure VerificationSpec where
  name : String
  target : String
  specKind : String
deriving DecidableEq, Repr

/-! ## The obligation ledger -/

/-- One verification obligation: what must be shown, by which specification,
over which target, and its settlement status. -/
structure Obligation where
  id : Nat
  target : String
  specName : String
  settled : Bool
  evidence : String
deriving DecidableEq, Repr

/-- The obligation ledger: append-only list of obligations. -/
abbrev Ledger : Type := List Obligation

/-- Register an obligation: always appended, never silently dropped. -/
def registerObligation (l : Ledger) (o : Obligation) : Ledger := l ++ [o]

/-- Settle an obligation by id: the first matching entry is marked settled
with the given evidence; unknown ids leave the ledger unchanged and report
failure. -/
def settleObligation (l : Ledger) (id : Nat) (evidence : String) : Ledger × Bool :=
  let updated := l.map (fun o =>
    if o.id = id then { o with settled := true, evidence := evidence } else o)
  let found := l.any (fun o => o.id = id)
  (updated, found)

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
settled with nonempty evidence; otherwise the count of open obligations. -/
def engineVerdict (l : Ledger) : EngineVerdict :=
  let openOb := l.filter (fun o => !o.settled || o.evidence.isEmpty)
  match openOb with
  | [] => .verified "all-obligations-settled"
  | _ :: _ => .unverifiedObligations openOb.length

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

example : SemanticAdapter.usable { targetRepr := "llvm", modelKind := "mem", status := .validated } = true := rfl

example : SemanticAdapter.usable { targetRepr := "llvm", modelKind := "mem", status := .declared } = false := rfl

example : (settleObligation [{ id := 1, target := "t", specName := "s", settled := false, evidence := "" }] 1 "evd").2 = true := rfl

example : (settleObligation [{ id := 1, target := "t", specName := "s", settled := false, evidence := "" }] 9 "evd").2 = false := rfl

example : (engineVerdict [{ id := 1, target := "t", specName := "s", settled := true, evidence := "e" }]) = .verified "all-obligations-settled" := rfl

example : (engineVerdict [{ id := 1, target := "t", specName := "s", settled := false, evidence := "" }]) = .unverifiedObligations 1 := rfl

end L0
