/- CEP:FILE: L0/SemModel.lean
CEP:WHAT: Semantic model architecture, model adequacy, target correspondence,
  and the multi-level verification architecture (L0-FOUNDATION-021/022): the
  model registry with adequacy declarations, the correspondence records that
  tie models to external targets with a declared approximation direction
  (SEM-INV-009), the verification-level lattice with justified refinement
  links, and the cross-level composition contract.
CEP:WHY: design.md L0-FOUNDATION-021 requires L0 to never confuse a valid
  proof with a claim about an external target: every model carries an adequacy
  declaration and every correspondence carries evidence. design.md
  L0-FOUNDATION-022 requires conclusions at one verification level to be
  related to other levels only through explicit, justified refinement links.
CEP:CLASS: CC
CEP:STATUS: complete
CEP:FAILURE: Total functions; adequacy and correspondence checks return Bool
  or named rejections; no panics.
CEP:ASSUMES: Lean 4 core only; adequacy is declared evidence, never proven
  here; the module records what must be discharged and by whom.
CEP:COST: AdequacyDecl.ok, Correspondence.ok, and validatesTargetClaim are
  O(1); refinementOk is O(levels); composeVerdict is O(links).
CEP:EVIDENCE: design.md L0-FOUNDATION-021 (adequacy, correspondence),
  L0-FOUNDATION-022 (levels, refinement, composition); module theorems and
  examples.
-/

import L0.Basic
import L0.Diag

namespace L0

/-! ## Models and adequacy (design.md L0-FOUNDATION-021) -/

/-- A semantic model: what it represents and how its states are described. -/
structure SemModel where
  name : String
  kind : String
  stateDesc : String
deriving DecidableEq, Repr

/-- An adequacy declaration: the evidence that the model captures the
properties the verification claims depend on, plus who discharged it. -/
structure AdequacyDecl where
  modelName : String
  properties : List String
  evidence : String
  dischargedBy : String
deriving DecidableEq, Repr

/-- An adequacy declaration is well formed when it names a model, declares
at least one property, and carries nonempty evidence and an accountable
discharger. -/
def AdequacyDecl.ok (a : AdequacyDecl) : Bool :=
  !a.modelName.isEmpty && a.properties.length > 0
  && !a.evidence.isEmpty && !a.dischargedBy.isEmpty

/-- A model without an adequacy declaration cannot support claims about its
target (design.md 21's central rule). -/
structure ModelClaim where
  modelName : String
  claim : String
  adequacy : Option AdequacyDecl
deriving DecidableEq, Repr

/-- A model claim is admissible only when the adequacy declaration is present
and well formed. -/
def ModelClaim.admissible (c : ModelClaim) : Bool :=
  match c.adequacy with
  | some a => AdequacyDecl.ok a && a.modelName == c.modelName
  | none => false

theorem ModelClaim_no_adequacy_rejected (c : ModelClaim)
    (h : c.adequacy = none) : ModelClaim.admissible c = false := by
  unfold ModelClaim.admissible at *
  rw [h]

/-! ## Target correspondence (design.md L0-FOUNDATION-021) -/

/-- The declared direction of a model-to-target correspondence (design.md
021 §8.7; SEM-INV-009): sound over-approximation, sound
under-approximation, partial correspondence, or equivalence. The direction
bounds what any target-level claim built on the correspondence can assert,
so it must be declared explicitly; `none` records that it was never
declared, and a correspondence without a direction cannot validate a
target-level claim. -/
inductive CorrDirection where
  | overApprox
  | underApprox
  | equivalent
  -- the spec's "partial" correspondence; escaped because `partial` is a
  -- Lean command keyword
  | «partial»
deriving DecidableEq, Repr

/-- Does this direction declare a non-exact approximation (SEM-INV-009:
approximation forms are identified explicitly, never silently exact)? -/
def CorrDirection.approximate : CorrDirection -> Bool
  | .overApprox => true
  | .underApprox => true
  | .«partial» => true
  | .equivalent => false

/-- A correspondence record: the relationship between a model and an
external target, with its declared direction, evidence, and validation
status. -/
structure Correspondence where
  modelName : String
  targetName : String
  direction : Option CorrDirection
  evidence : String
  validated : Bool
deriving DecidableEq, Repr

/-- A correspondence supports verification only when validated with nonempty
evidence. -/
def Correspondence.ok (c : Correspondence) : Bool :=
  c.validated && !c.evidence.isEmpty && !c.modelName.isEmpty && !c.targetName.isEmpty

/-- Gate for target-level claims (design.md 021 §8.7, SEM-INV-009): a
correspondence validates a target-level claim only when its approximation
direction is declared and the correspondence itself is validated with
evidence. A correspondence without a direction cannot validate a
target-level claim. -/
def validatesTargetClaim (c : Correspondence) : Bool :=
  match c.direction with
  | none => false
  | some _ => Correspondence.ok c

/-- A correspondence without a declared direction cannot validate a
target-level claim (SEM-INV-009). -/
theorem target_claim_needs_direction (c : Correspondence)
    (h : c.direction = none) : validatesTargetClaim c = false := by
  unfold validatesTargetClaim
  rw [h]

/-! ## Verification levels and refinement (design.md L0-FOUNDATION-022) -/

/-- The verification-level lattice: specification, source, intermediate
representation, executable, and deployment. -/
inductive VerifyLevel where
  | spec
  | source
  | ir
  | executable
  | deployment
deriving DecidableEq, Repr

/-- The rank of a level in the lattice order (source refines spec, and so on). -/
def VerifyLevel.rank : VerifyLevel -> Nat
  | .spec => 0
  | .source => 1
  | .ir => 2
  | .executable => 3
  | .deployment => 4

/-- A refinement link between two levels: what is preserved, with which
evidence, and its direction. -/
structure RefinementLink where
  fromLevel : VerifyLevel
  toLevel : VerifyLevel
  preserves : List String
  evidence : String
deriving DecidableEq, Repr

/-- A refinement link is well formed when it descends the lattice (strictly)
and carries evidence plus at least one preserved property. -/
def RefinementLink.ok (r : RefinementLink) : Bool :=
  r.fromLevel.rank < r.toLevel.rank && r.preserves.length > 0 && !r.evidence.isEmpty

/-- Cross-level composition: a verdict about level `to` may be lifted to
level `from` only along a well-formed refinement link in the declared link
set (the composition contract of design.md 22). -/
def composeVerdict (links : List RefinementLink) (fromL toL : VerifyLevel) : Bool :=
  links.any (fun r => r.ok && r.fromLevel == fromL && r.toLevel == toL)

/-- Without a declared link, no verdict lifting is possible (22's honesty
rule, proven for the empty link set). -/
theorem composeVerdict_no_links (fromL toL : VerifyLevel) :
    composeVerdict [] fromL toL = false := rfl

/-- A refinement link with empty evidence is rejected by the composer
(representative case). -/
theorem composeVerdict_rejects_no_evidence :
    composeVerdict [{ fromLevel := .spec, toLevel := .source, preserves := ["safety"], evidence := "" }] .spec .source = false := rfl

/-! ## Smoke examples -/

example : AdequacyDecl.ok { modelName := "m", properties := ["safety"], evidence := "evd-1", dischargedBy := "kernel" } = true := rfl

example : ModelClaim.admissible { modelName := "m", claim := "safe", adequacy := none } = false := rfl

example : ModelClaim.admissible { modelName := "m", claim := "safe", adequacy := some { modelName := "m", properties := ["safety"], evidence := "evd-1", dischargedBy := "kernel" } } = true := rfl

example : Correspondence.ok { modelName := "m", targetName := "t", direction := some .equivalent, evidence := "evd-2", validated := true } = true := rfl

example : Correspondence.ok { modelName := "m", targetName := "t", direction := some .underApprox, evidence := "evd-2", validated := false } = false := rfl

/-- A declared direction with validated evidence gates the target-level
claim open. -/
example : validatesTargetClaim { modelName := "m", targetName := "t", direction := some .equivalent, evidence := "evd-2", validated := true } = true := rfl

/-- An undeclared direction cannot validate a target-level claim
(SEM-INV-009). -/
example : validatesTargetClaim { modelName := "m", targetName := "t", direction := none, evidence := "evd-2", validated := true } = false := rfl

/-- Approximation is disclosed, never silently exact (SEM-INV-009). -/
example : CorrDirection.approximate .overApprox = true := rfl

example : CorrDirection.approximate .equivalent = false := rfl

example : RefinementLink.ok { fromLevel := .source, toLevel := .ir, preserves := ["semantics"], evidence := "evd-3" } = true := rfl

example : RefinementLink.ok { fromLevel := .ir, toLevel := .source, preserves := ["semantics"], evidence := "evd-3" } = false := rfl

example : (composeVerdict [{ fromLevel := .source, toLevel := .ir, preserves := ["semantics"], evidence := "evd-3" }] .source .ir) = true := rfl

end L0
