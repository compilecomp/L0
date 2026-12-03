# Coverage

## Abstract

Program completeness, specification coverage, and behavioral closure: the coverage matrix between specifications and program behaviors, the deterministic completeness classification with per-spec verified-evidence requirements, and the behavioral-closure claim structure with the honest reporting rule. A program is classified `complete` only when every behavior is covered by an established entry and every specification is exercised by an established (verified) entry; unverified entries never count as coverage. The module formalizes design.md L0-FOUNDATION-025. Inputs are the declared data described below; outputs are the deterministic checkers, classifications, and theorems listed, all total functions over Lean 4 core types.

## Formal Definitions

```lean
structure Behavior where
  name : String
  kind : String

structure SpecItem where
  name : String
  target : String

structure CoverageEntry where
  spec : String
  behavior : String
  evidence : String
  verified : Bool

def CoverageEntry.ok (e : CoverageEntry) : Bool

structure CoverageMatrix where
  specs : List SpecItem
  behaviors : List Behavior
  entries : List CoverageEntry

def behaviorsCovered (m : CoverageMatrix) : Bool
def specsExercised (m : CoverageMatrix) : Bool
def specsVerified (m : CoverageMatrix) : Bool

inductive ProgramCompleteness where
  | complete
  | coveredUnverified : Nat -> ProgramCompleteness
  | uncoveredBehaviors : Nat -> ProgramCompleteness

def programCompletenessOf (m : CoverageMatrix) : ProgramCompleteness

structure BehaviorClosure where
  program : String
  behaviorCount : Nat
  exhaustivenessEvidence : String

def BehaviorClosure.ok (c : BehaviorClosure) : Bool
```

- `Behavior` names a declared observable behavior (`name : String`, `kind : String`); `SpecItem` names a declared requirement (`name : String`, `target : String`).
- `CoverageEntry` links `spec : String` to `behavior : String` with `evidence : String` and the flag `verified : Bool`.
- `CoverageEntry.ok : CoverageEntry -> Bool` is true exactly when the entry carries nonempty evidence AND is verified; unverified entries exist but never count as coverage.
- `CoverageMatrix` has fields `specs : List SpecItem`, `behaviors : List Behavior`, `entries : List CoverageEntry`.
- `behaviorsCovered : CoverageMatrix -> Bool`: every declared behavior is covered by at least one established entry (the completeness precondition).
- `specsExercised : CoverageMatrix -> Bool`: every declared specification is exercised by at least one entry of any status.
- `specsVerified : CoverageMatrix -> Bool`: every declared specification is exercised by at least one established (verified) entry — the per-requirement accepted-evidence check (design.md 25 §17.4, PC-INV-005/PC-INV-020).
- `ProgramCompleteness` is `complete`, `coveredUnverified n` (n specifications have entries but no established evidence), or `uncoveredBehaviors n` (n = uncovered behaviors plus specifications without any entry).
- `programCompletenessOf : CoverageMatrix -> ProgramCompleteness` is the deterministic classification.
- `BehaviorClosure.ok : BehaviorClosure -> Bool` requires a nonempty program name, a positive behavior count, and nonempty exhaustiveness evidence.

## Algorithm

1. `programCompletenessOf` computes the uncovered behaviors (behaviors without an established entry), the unexercised specifications (specifications without any entry), and the unverified specifications (specifications with entries but no established entry).
2. If any uncovered behavior or unexercised specification exists, the result is `uncoveredBehaviors (uncovered + unexercised)`.
3. Otherwise, if `specsVerified m` fails — entries exist but none verified for some specification — the result is `coveredUnverified unverifiedSpecs.length`. Empty evidence is as good as no verification.
4. Otherwise the result is `complete`.
5. `BehaviorClosure.ok` is an O(1) field check; no exhaustiveness claim is accepted without its evidence reference.

The coverage checkers are O(specs * behaviors); the classification is O(matrix); closure acceptance is O(1).

## Invariants

1. Unverified entries never count as coverage (CoverageEntry.ok).
2. The classification is deterministic (programCompletenessOf_det).
3. A program is complete only when every behavior is covered by an established entry AND every specification is exercised by an established (verified) entry (specsVerified, programCompletenessOf); a specification with entries but no established entry classifies as coveredUnverified, never complete.
4. Closure claims without exhaustiveness evidence are rejected (BehaviorClosure_rejects_no_evidence).

## Integration Points

Depends on: L0.Basic, L0.Diag. Depended on by: the root module L0.lean (re-exported; no other L0 module imports Coverage directly).

Cross-module signatures:

- `L0.programCompletenessOf (m : CoverageMatrix) : ProgramCompleteness` — the completeness classification.
- `L0.specsVerified (m : CoverageMatrix) : Bool` — the per-spec verified-evidence gate.
- `L0.behaviorsCovered (m : CoverageMatrix) : Bool` and `L0.specsExercised (m : CoverageMatrix) : Bool` — the matrix preconditions.
- `L0.BehaviorClosure.ok (c : BehaviorClosure) : Bool` — the closure-claim acceptance check.

## Known Limitations

- Coverage is over declared behaviors only; inferring the behavior set from source is the frontend layer's task.
- The exhaustiveness evidence is a reference; proving behavioral closure remains the verifier's obligation.
