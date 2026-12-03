/- CEP:FILE: L0/Adapters.lean
CEP:WHAT: Semantic adapters, language frontends, and verified translation
  boundaries (L0-FOUNDATION-023): the adapter registry, frontend declarations
  with representation kinds, the translation boundary contract between
  representations with the declared semantic relationship (rel) and the
  declared translation-assurance strategy, and the provenance-preserving
  translation chain.
CEP:WHY: design.md L0-FOUNDATION-023 requires external targets to pass through
  declared adapters with verified translation boundaries; meaning must not be
  silently changed between representations.
CEP:CLASS: CC
CEP:STATUS: complete
CEP:FAILURE: Total functions; the boundary check returns acceptance or a named
  rejection; no panics.
CEP:ASSUMES: Lean 4 core only; adapters are declared data.
CEP:COST: boundaryOk is O(adapters); TranslationStep.ok, chainOk, and
  boundaryAdmits are O(chain length).
CEP:EVIDENCE: design.md L0-FOUNDATION-023 (adapters, frontends, translation
  boundaries); module theorems and examples.
-/

import L0.Basic
import L0.Diag

namespace L0

/-! ## Adapter registry (design.md L0-FOUNDATION-023) -/

/-- A frontend adapter: which source language it reads and which
representation kind it produces. -/
structure FrontendAdapter where
  language : String
  reprKind : String
  declared : Bool
deriving DecidableEq, Repr

/-- A declared adapter is usable; an undeclared one never is. -/
def FrontendAdapter.usable (a : FrontendAdapter) : Bool :=
  a.declared && !a.language.isEmpty && !a.reprKind.isEmpty

/-! ## Translation boundaries -/

/-- The declared semantic relationship of a translation boundary (design.md
023 §10.2: the relationships are not interchangeable — exact equivalence,
refinement, equi-satisfiability, and bounded correspondence each support
different conclusions). -/
inductive TranslationRel where
  | equivalence
  | refinement
  | equisatisfiability
  | bounded
deriving DecidableEq, Repr

/-- The translation-assurance strategy that justifies a boundary (design.md
023 §11: a verified translator with a general correctness theorem,
per-artifact translation validation, or proof-producing translation). -/
inductive AssuranceStrategy where
  | verifiedTranslator
  | translationValidation
  | proofProducing
deriving DecidableEq, Repr

/-- One translation step between two representation kinds. `rel` is the
declared semantic relationship (design.md 023 §10.1: the boundary records
the required relationship `Rel`) and `assurance` is the strategy that
establishes it; `none` records that the field was never declared, and every
boundary check rejects an undeclared relationship or assurance (design.md
023 §10.8: a boundary must not be accepted when its required semantic
relationship has not been established). -/
structure TranslationStep where
  fromRepr : String
  toRepr : String
  rel : Option TranslationRel
  assurance : Option AssuranceStrategy
  evidence : String
deriving DecidableEq, Repr

/-- A translation boundary is well formed when it connects two distinct
representations, declares its semantic relationship and its assurance
strategy (not defaulted to any silent choice), and carries nonempty
evidence. -/
def TranslationStep.ok (t : TranslationStep) : Bool :=
  t.fromRepr != t.toRepr && !t.evidence.isEmpty
  && !t.fromRepr.isEmpty && !t.toRepr.isEmpty
  && t.rel.isSome && t.assurance.isSome

/-- A translation chain: declared steps from the source representation to the
analysis representation. The chain must be nonempty, start at `start`, and
end at `endR`, with every step declaring its relationship and assurance and
otherwise well formed. -/
def chainOk (start endR : String) (steps : List TranslationStep) : Bool :=
  steps.all TranslationStep.ok
  && (match steps.head? with | some s => s.fromRepr == start | none => false)
  && (match steps.getLast? with | some s => s.toRepr == endR | none => false)

/-- Provenance: every translation step records its origin. -/
structure Provenance where
  step : TranslationStep
  sourceRef : String
deriving DecidableEq, Repr

/-- A provenance record is complete when the source reference is nonempty. -/
def Provenance.ok (p : Provenance) : Bool :=
  TranslationStep.ok p.step && !p.sourceRef.isEmpty

/-! ## The boundary contract -/

/-- The boundary check: a target in representation `repr` may be analyzed
only when a declared adapter produces that representation. Chain reachability
is a separate, explicit check over `chainOk`; this function gates adapter
support only. -/
def boundaryOk (adapters : List FrontendAdapter) (repr : String) : Bool :=
  adapters.any (fun a => a.usable && a.reprKind == repr)

/-- The full boundary admission check (design.md 023 §10.1): a target may
cross a translation boundary only when a declared adapter produces the
analysis representation AND the declared chain from the source
representation declares, for every step, its semantic relationship and
assurance strategy. An undeclared `rel` anywhere fails the check. -/
def boundaryAdmits (adapters : List FrontendAdapter) (start endR : String)
    (steps : List TranslationStep) : Bool :=
  boundaryOk adapters endR && chainOk start endR steps

/-- The boundary rejects undeclared representations (concrete case). -/
theorem boundary_rejects_undeclared (adapters : List FrontendAdapter) (repr : String)
    (h : adapters = []) : boundaryOk adapters repr = false := by
  unfold boundaryOk at *
  simp [h]

/-- The chain composition contract: a chain reaching an unsupported
representation from an unsupported start is rejected (representative case
with an empty chain). -/
theorem chain_empty_fails (start endR : String) :
    chainOk start endR [] = false := rfl

/-! ## Smoke examples -/

example : FrontendAdapter.usable { language := "c", reprKind := "ast", declared := true } = true := rfl

example : FrontendAdapter.usable { language := "c", reprKind := "ast", declared := false } = false := rfl

example : TranslationStep.ok { fromRepr := "ast", toRepr := "ir", rel := some .equivalence, assurance := some .verifiedTranslator, evidence := "evd-t1" } = true := rfl

example : TranslationStep.ok { fromRepr := "ir", toRepr := "ir", rel := some .refinement, assurance := some .translationValidation, evidence := "evd-t1" } = false := rfl

/-- Undeclared relationship: the boundary check fails (design.md 023
§10.8). -/
theorem TranslationStep_undeclared_rel_rejected :
    TranslationStep.ok { fromRepr := "ast", toRepr := "ir", rel := none, assurance := some .translationValidation, evidence := "evd-t1" } = false := rfl

/-- Undeclared assurance strategy: the boundary check fails. -/
theorem TranslationStep_undeclared_assurance_rejected :
    TranslationStep.ok { fromRepr := "ast", toRepr := "ir", rel := some .refinement, assurance := none, evidence := "evd-t1" } = false := rfl

example : (boundaryOk [{ language := "c", reprKind := "ast", declared := true }] "ast") = true := rfl

example : (boundaryOk [{ language := "c", reprKind := "ast", declared := true }] "llvm") = false := rfl

/-- The boundary admits a chain whose single step declares a refinement
relationship with translation-validation assurance. -/
theorem boundaryAdmits_accepts_rep :
    boundaryAdmits [{ language := "c", reprKind := "ir", declared := true }] "ast" "ir"
      [{ fromRepr := "ast", toRepr := "ir", rel := some .refinement, assurance := some .translationValidation, evidence := "evd-t1" }] = true := rfl

/-- An undeclared `rel` anywhere in the chain fails the boundary admission
check, even when the adapter support and the representations line up. -/
theorem boundaryAdmits_rejects_undeclared_rel :
    boundaryAdmits [{ language := "c", reprKind := "ir", declared := true }] "ast" "ir"
      [{ fromRepr := "ast", toRepr := "ir", rel := none, assurance := some .translationValidation, evidence := "evd-t1" }] = false := rfl

example : Provenance.ok { step := { fromRepr := "ast", toRepr := "ir", rel := some .equivalence, assurance := some .proofProducing, evidence := "evd-t1" }, sourceRef := "src/main.c" } = true := rfl

end L0
