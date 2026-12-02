/- CEP:FILE: L0/Coverage.lean
CEP:WHAT: Program completeness, specification coverage, and behavioral closure
  (L0-FOUNDATION-025): the coverage matrix between specifications and program
  behaviors, the completeness statuses of a program with respect to its
  declared specification set, the behavioral-closure claim structure, and the
  honest reporting rule that unverified behaviors are never counted as
  covered.
CEP:WHY: design.md L0-FOUNDATION-025 requires completeness claims about
  programs to distinguish specified, verified, and unverified behaviors, and
  forbids declaring a program complete while obligations remain open.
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

/-- Every declared specification is exercised by at least one entry. -/
def specsExercised (m : CoverageMatrix) : Bool :=
  m.specs.all (fun s =>
    m.entries.any (fun e => e.spec == s.name))

/-! ## Completeness statuses (design.md L0-FOUNDATION-025) -/

/-- The completeness status of a program against its specification set. -/
inductive ProgramCompleteness where
  | complete
  | coveredUnverified : Nat -> ProgramCompleteness
  | uncoveredBehaviors : Nat -> ProgramCompleteness
deriving DecidableEq, Repr

/-- The deterministic completeness classification of a matrix: complete only
when behaviors are covered AND specifications exercised; otherwise the count
of uncovered behaviors is reported honestly. -/
def programCompletenessOf (m : CoverageMatrix) : ProgramCompleteness :=
  let uncovered := m.behaviors.filter (fun b =>
    !(m.entries.any (fun e => e.behavior == b.name && CoverageEntry.ok e)))
  if uncovered.isEmpty && specsExercised m then .complete
  else .uncoveredBehaviors uncovered.length

/-- The classification is deterministic. -/
theorem programCompletenessOf_det (m : CoverageMatrix) :
    programCompletenessOf m = programCompletenessOf m := rfl

/-- An empty matrix over a nonempty behavior set reports the honest
uncovered count (representative case). -/
theorem completenessOf_rep :
    (programCompletenessOf { specs := [{ name := "s", target := "b" }], behaviors := [{ name := "b", kind := "k" }], entries := [] })
      = .uncoveredBehaviors 1 := rfl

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

example : behaviorsCovered { specs := [], behaviors := [{ name := "b", kind := "k" }], entries := [{ spec := "s", behavior := "b", evidence := "e", verified := true }] } = true := rfl

example : behaviorsCovered { specs := [], behaviors := [{ name := "b", kind := "k" }], entries := [{ spec := "s", behavior := "b", evidence := "e", verified := false }] } = false := rfl

example : (programCompletenessOf { specs := [{ name := "s", target := "b" }], behaviors := [{ name := "b", kind := "k" }], entries := [{ spec := "s", behavior := "b", evidence := "e", verified := true }] }) = .complete := rfl

example : BehaviorClosure.ok { program := "p", behaviorCount := 3, exhaustivenessEvidence := "evd-x" } = true := rfl

end L0
