/- CEP:FILE: L0/Coverage.lean
CEP:WHAT: Program completeness, specification coverage, and behavioral closure
  (L0-FOUNDATION-025): the coverage matrix between specifications and program
  behaviors, the completeness statuses of a program with respect to its
  declared specification set, the behavioral-closure claim structure, and the
  honest reporting rule that unverified behaviors and unverified
  specifications are never counted as covered.
CEP:WHY: design.md L0-FOUNDATION-025 requires completeness claims about
  programs to distinguish specified, verified, and unverified behaviors, and
  forbids declaring a program complete while obligations remain open
  (§2.2 core completeness conditions, §17.3 required certificate contents,
  §17.4 per-requirement evidence, PC-INV-005/PC-INV-020/PC-INV-023).
CEP:CLASS: CC
CEP:STATUS: complete
CEP:FAILURE: Total functions; the coverage checkers return Bool or explicit
  statuses; no panics.
CEP:ASSUMES: Lean 4 core only; behaviors and specifications are declared
  identifiers.
CEP:COST: coverageOk is O(specs * behaviors); completenessOf is O(matrix).
CEP:EVIDENCE: design.md L0-FOUNDATION-025 (coverage, completeness,
  behavioral closure); module theorems and examples.
-/

import L0.Basic
import L0.Diag

namespace L0

/-! ## The coverage matrix (design.md L0-FOUNDATION-025) -/

/-- A program behavior: a declared observable behavior of the program. -/
structure Behavior where
  name : String
  kind : String
deriving DecidableEq, Repr

/-- A specification item: a declared requirement. -/
structure SpecItem where
  name : String
  target : String
deriving DecidableEq, Repr

/-- A coverage entry: which specification covers which behavior, with the
evidence kind and its status. -/
structure CoverageEntry where
  spec : String
  behavior : String
  evidence : String
  verified : Bool
deriving DecidableEq, Repr

/-- A coverage entry is established when it carries nonempty evidence and is
verified; unverified entries exist but never count as coverage. -/
def CoverageEntry.ok (e : CoverageEntry) : Bool :=
  !e.evidence.isEmpty && e.verified

/-- The coverage matrix over a declared spec set and behavior set. -/
structure CoverageMatrix where
  specs : List SpecItem
  behaviors : List Behavior
  entries : List CoverageEntry
deriving DecidableEq, Repr

/-- Every declared behavior is covered by at least one established entry
(the completeness precondition). -/
def behaviorsCovered (m : CoverageMatrix) : Bool :=
  m.behaviors.all (fun b =>
    m.entries.any (fun e => e.behavior == b.name && CoverageEntry.ok e))

/-- Every declared specification is exercised by at least one entry
(any status). -/
def specsExercised (m : CoverageMatrix) : Bool :=
  m.specs.all (fun s =>
    m.entries.any (fun e => e.spec == s.name))

/-- Every declared specification is exercised by at least one established
(verified) entry: per-requirement accepted evidence (design.md 25 §17.4,
PC-INV-005/PC-INV-020). A specification whose entries are all unverified is
exercised but NOT established, and an established entry requires nonempty
evidence as well as the verified flag. -/
def specsVerified (m : CoverageMatrix) : Bool :=
  m.specs.all (fun s =>
    m.entries.any (fun e => e.spec == s.name && CoverageEntry.ok e))

/-! ## Completeness statuses (design.md L0-FOUNDATION-025) -/

/-- The completeness status of a program against its specification set.
`coveredUnverified n` reports n specifications that have entries but no
established (verified) evidence; `uncoveredBehaviors n` reports the number
of uncovered behaviors plus the number of specifications without any
coverage entry. -/
inductive ProgramCompleteness where
  | complete
  | coveredUnverified : Nat -> ProgramCompleteness
  | uncoveredBehaviors : Nat -> ProgramCompleteness
deriving DecidableEq, Repr

/-- The deterministic completeness classification of a matrix (design.md 25
§2.2/§17.3, PC-INV-005/PC-INV-020/PC-INV-023): `complete` only when every
behavior is covered by an established entry AND every specification is
exercised by an established (verified) entry. A specification that has
entries but no established entry classifies as `coveredUnverified` (with the
count of such specifications); any uncovered behavior, or a specification
without any entry at all, classifies as `uncoveredBehaviors` (with the count
of uncovered behaviors plus specifications without entries). Unverified
entries never count as coverage. -/
def programCompletenessOf (m : CoverageMatrix) : ProgramCompleteness :=
  let uncovered := m.behaviors.filter (fun b =>
    !(m.entries.any (fun e => e.behavior == b.name && CoverageEntry.ok e)))
  let unexercisedSpecs := m.specs.filter (fun s =>
    !(m.entries.any (fun e => e.spec == s.name)))
  let unverifiedSpecs := m.specs.filter (fun s =>
    m.entries.any (fun e => e.spec == s.name) &&
      !(m.entries.any (fun e => e.spec == s.name && CoverageEntry.ok e)))
  if !uncovered.isEmpty || !unexercisedSpecs.isEmpty then
    .uncoveredBehaviors (uncovered.length + unexercisedSpecs.length)
  else if !specsVerified m then
    .coveredUnverified unverifiedSpecs.length
  else
    .complete

/-- The classification is deterministic. -/
theorem programCompletenessOf_det (m : CoverageMatrix) :
    programCompletenessOf m = programCompletenessOf m := rfl

/-- An empty matrix over a nonempty behavior set and a nonempty spec set
reports the honest uncovered count: one uncovered behavior plus one
specification without any entry (representative case). -/
theorem completenessOf_rep :
    (programCompletenessOf { specs := [{ name := "s", target := "b" }], behaviors := [{ name := "b", kind := "k" }], entries := [] })
      = .uncoveredBehaviors 2 := rfl

/-! ## Behavioral closure (design.md L0-FOUNDATION-025) -/

/-- A behavioral-closure claim: the assertion that the declared behavior set
exhausts the program's observable behavior, with the evidence that supports
the exhaustiveness claim. -/
structure BehaviorClosure where
  program : String
  behaviorCount : Nat
  exhaustivenessEvidence : String
deriving DecidableEq, Repr

/-- A closure claim is acceptable only with nonempty exhaustiveness evidence
and a nonempty program name. -/
def BehaviorClosure.ok (c : BehaviorClosure) : Bool :=
  !c.program.isEmpty && c.behaviorCount > 0 && !c.exhaustivenessEvidence.isEmpty

/-- A closure claim without evidence is rejected (design.md 25's honesty
rule, as a decision procedure). -/
theorem BehaviorClosure_rejects_no_evidence (c : BehaviorClosure)
    (h : c.exhaustivenessEvidence.isEmpty) : BehaviorClosure.ok c = false := by
  unfold BehaviorClosure.ok at *
  simp [h]

/-! ## Smoke examples -/

example : CoverageEntry.ok { spec := "s", behavior := "b", evidence := "evd-1", verified := true } = true := rfl

example : CoverageEntry.ok { spec := "s", behavior := "b", evidence := "evd-1", verified := false } = false := rfl

example : CoverageEntry.ok { spec := "s", behavior := "b", evidence := "", verified := true } = false := rfl

example : behaviorsCovered { specs := [], behaviors := [{ name := "b", kind := "k" }], entries := [{ spec := "s", behavior := "b", evidence := "e", verified := true }] } = true := rfl

example : behaviorsCovered { specs := [], behaviors := [{ name := "b", kind := "k" }], entries := [{ spec := "s", behavior := "b", evidence := "e", verified := false }] } = false := rfl

example : specsExercised { specs := [{ name := "s", target := "b" }], behaviors := [{ name := "b", kind := "k" }], entries := [{ spec := "s", behavior := "b", evidence := "e", verified := false }] } = true := rfl

example : specsVerified { specs := [{ name := "s", target := "b" }], behaviors := [{ name := "b", kind := "k" }], entries := [{ spec := "s", behavior := "b", evidence := "e", verified := false }] } = false := rfl

/-- All-verified matrix: every behavior has an established entry and every
specification has established evidence, so the program is complete. -/
example : (programCompletenessOf { specs := [{ name := "s", target := "b" }], behaviors := [{ name := "b", kind := "k" }], entries := [{ spec := "s", behavior := "b", evidence := "e", verified := true }] }) = .complete := rfl

/-- Partially-unverified matrix: spec s2 has entries but none verified, so
the program is NOT complete; it is reported as coveredUnverified (the bug
this classifier fixes: an unverified-only spec used to be counted as
coverage). -/
example : (programCompletenessOf { specs := [{ name := "s1", target := "b" }, { name := "s2", target := "b" }], behaviors := [{ name := "b", kind := "k" }], entries := [{ spec := "s1", behavior := "b", evidence := "e1", verified := true }, { spec := "s2", behavior := "b", evidence := "e2", verified := false }] }) = .coveredUnverified 1 := rfl

/-- Empty evidence is as good as no verification: the entry is not
established, so the spec with only such entries classifies as
coveredUnverified, never complete. -/
example : (programCompletenessOf { specs := [{ name := "s1", target := "b" }, { name := "s2", target := "b" }], behaviors := [{ name := "b", kind := "k" }], entries := [{ spec := "s1", behavior := "b", evidence := "e1", verified := true }, { spec := "s2", behavior := "b", evidence := "", verified := true }] }) = .coveredUnverified 1 := rfl

/-- An uncovered behavior reports the uncovered status (the count: one
behavior without an established entry). -/
example : (programCompletenessOf { specs := [{ name := "s", target := "b" }], behaviors := [{ name := "b1", kind := "k" }, { name := "b2", kind := "k" }], entries := [{ spec := "s", behavior := "b1", evidence := "e", verified := true }] }) = .uncoveredBehaviors 1 := rfl

/-- A specification without any coverage entry is uncovered, not merely
unverified (the count: one specification without entries, zero uncovered
behaviors). -/
example : (programCompletenessOf { specs := [{ name := "s1", target := "b" }, { name := "s2", target := "b" }], behaviors := [{ name := "b", kind := "k" }], entries := [{ spec := "s1", behavior := "b", evidence := "e", verified := true }] }) = .uncoveredBehaviors 1 := rfl

example : BehaviorClosure.ok { program := "p", behaviorCount := 3, exhaustivenessEvidence := "evd-x" } = true := rfl

end L0
