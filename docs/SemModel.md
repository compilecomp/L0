# SemModel

## Abstract

Semantic model architecture, model adequacy, target correspondence, and the multi-level verification architecture: the adequacy declaration tying models to their evidence, the correspondence record tying models to external targets with a declared approximation direction (a correspondence without a direction cannot validate a target-level claim, SEM-INV-009), the verification-level lattice, the refinement-link structure between levels, and the cross-level composition contract. The module formalizes design.md L0-FOUNDATION-021/022. Inputs are the declared data described below; outputs are the deterministic checkers, classifications, and theorems listed, all total functions over Lean 4 core types.

## Formal Definitions

```lean
structure SemModel where
  name : String
  kind : String
  stateDesc : String

structure AdequacyDecl where
  modelName : String
  properties : List String
  evidence : String
  dischargedBy : String

def AdequacyDecl.ok (a : AdequacyDecl) : Bool

structure ModelClaim where
  modelName : String
  claim : String
  adequacy : Option AdequacyDecl

def ModelClaim.admissible (c : ModelClaim) : Bool

inductive CorrDirection where
  | overApprox
  | underApprox
  | equivalent
  | «partial»

def CorrDirection.approximate : CorrDirection -> Bool

structure Correspondence where
  modelName : String
  targetName : String
  direction : Option CorrDirection
  evidence : String
  validated : Bool

def Correspondence.ok (c : Correspondence) : Bool

def validatesTargetClaim (c : Correspondence) : Bool

inductive VerifyLevel where
  | spec
  | source
  | ir
  | executable
  | deployment

def VerifyLevel.rank : VerifyLevel -> Nat

structure RefinementLink where
  fromLevel : VerifyLevel
  toLevel : VerifyLevel
  preserves : List String
  evidence : String

def RefinementLink.ok (r : RefinementLink) : Bool

def composeVerdict (links : List RefinementLink) (fromL toL : VerifyLevel) : Bool
```

- `SemModel`: what a model represents and how its states are described.
- `AdequacyDecl` / `AdequacyDecl.ok`: the evidence that the model captures the properties the verification claims depend on, plus who discharged it; well formed when it names a model, declares at least one property, and carries nonempty evidence and an accountable discharger.
- `ModelClaim` / `ModelClaim.admissible`: a claim about a model; admissible only when the adequacy declaration is present, well formed, and names the same model.
- `CorrDirection`: the declared direction of a model-to-target correspondence (design.md 021 §8.7, SEM-INV-009): sound over-approximation, sound under-approximation, equivalence, or the spec's partial correspondence (`«partial»`, escaped because `partial` is a Lean command keyword).
- `CorrDirection.approximate`: whether the direction declares a non-exact approximation; approximation forms are identified explicitly, never silently exact.
- `Correspondence`: the model-to-target relationship with its declared direction (`Option CorrDirection`; `none` records that the direction was never declared), evidence, and validation status.
- `Correspondence.ok`: the correspondence supports verification only when validated with nonempty evidence and nonempty model and target names.
- `validatesTargetClaim`: gate for target-level claims (021 §8.7, SEM-INV-009); true only when the approximation direction is declared AND the correspondence is validated with evidence.
- `VerifyLevel` / `VerifyLevel.rank`: the five-level lattice (spec, source, ir, executable, deployment) with ranks 0 through 4 (source refines spec, and so on).
- `RefinementLink` / `RefinementLink.ok`: what a link between two levels preserves, with evidence; well formed when it descends the lattice strictly and carries evidence plus at least one preserved property.
- `composeVerdict`: the cross-level composition contract of design.md 22; a verdict about level `toL` may be lifted to `fromL` only along a well-formed refinement link in the declared link set.

## Algorithm

Adequacy and correspondence checks are O(1); `validatesTargetClaim` is O(1) (direction match plus `Correspondence.ok`); `VerifyLevel.rank` is O(1); `RefinementLink.ok` is O(1) over the preserved-property list length; composition is O(links). No panics: inadmissible inputs are rejected by returning `false`.

## Invariants

1. A model claim is admissible only with a well-formed adequacy declaration naming the same model (ModelClaim.admissible, ModelClaim_no_adequacy_rejected).
2. A correspondence supports verification only when validated with nonempty evidence (Correspondence.ok).
3. Refinement links descend the lattice strictly and carry evidence (RefinementLink.ok).
4. Without a declared link, no verdict lifting is possible (composeVerdict_no_links); links without evidence are rejected by the composer (composeVerdict_rejects_no_evidence).
5. A correspondence without a declared direction cannot validate a target-level claim (validatesTargetClaim, target_claim_needs_direction, SEM-INV-009); approximation directions are disclosed through CorrDirection.approximate, never silently exact.

## Integration Points

Depends on: L0.Basic, L0.Diag. Depended on by: root module L0.lean.

Exact boundary signatures:

- Exposes the target-claim gate: `def validatesTargetClaim (c : Correspondence) : Bool`, requiring `direction : Option CorrDirection` to be `some` before any target-level claim.
- Exposes the cross-level composition contract: `def composeVerdict (links : List RefinementLink) (fromL toL : VerifyLevel) : Bool`.
- `CertifiedResult`/`completeForTargetClaim` of L0.CertKernel consume correspondence evidence separately; this module supplies the `Correspondence` records and the direction discipline they must satisfy.

## Known Limitations

- Adequacy is declared evidence, never proven here; the module records what must be discharged and by whom.
- The level lattice is fixed at five levels; additional levels are additive per spec.
