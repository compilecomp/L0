# Adapters

## Abstract

Semantic adapters, language frontends, and verified translation boundaries: the adapter registry, frontend declarations with representation kinds, the translation-step contract between representations with a declared semantic relationship (`rel : Option TranslationRel`: equivalence, refinement, equi-satisfiability, or bounded correspondence) and a declared translation-assurance strategy (`assurance : Option AssuranceStrategy`: verified translator, translation validation, or proof-producing), translation chains with provenance, and the boundary check that gates analysis by declared adapter support plus a chain whose every step declares its relationship and assurance (an undeclared `rel` or `assurance` anywhere fails the check). The module formalizes design.md L0-FOUNDATION-023. Inputs are the declared data described below; outputs are the deterministic checkers, classifications, and theorems listed, all total functions over Lean 4 core types.

## Formal Definitions

```lean
structure FrontendAdapter where
  language : String
  reprKind : String
  declared : Bool

def FrontendAdapter.usable (a : FrontendAdapter) : Bool

inductive TranslationRel where
  | equivalence
  | refinement
  | equisatisfiability
  | bounded

inductive AssuranceStrategy where
  | verifiedTranslator
  | translationValidation
  | proofProducing

structure TranslationStep where
  fromRepr : String
  toRepr : String
  rel : Option TranslationRel
  assurance : Option AssuranceStrategy
  evidence : String

def TranslationStep.ok (t : TranslationStep) : Bool

def chainOk (start endR : String) (steps : List TranslationStep) : Bool

structure Provenance where
  step : TranslationStep
  sourceRef : String

def Provenance.ok (p : Provenance) : Bool

def boundaryOk (adapters : List FrontendAdapter) (repr : String) : Bool

def boundaryAdmits (adapters : List FrontendAdapter) (start endR : String)
    (steps : List TranslationStep) : Bool
```

- `FrontendAdapter` / `FrontendAdapter.usable`: which source language a frontend reads and which representation kind it produces; usable only when declared with nonempty language and representation kind. An undeclared adapter never is.
- `TranslationRel`: the declared semantic relationship of a boundary (design.md 023 §10.2): exact equivalence, refinement, equi-satisfiability, or bounded correspondence; the relationships are not interchangeable and each supports different conclusions.
- `AssuranceStrategy`: the strategy that justifies a boundary (023 §11): a verified translator with a general correctness theorem, per-artifact translation validation, or proof-producing translation.
- `TranslationStep`: one translation step between two representation kinds; `rel` is the declared relationship (023 §10.1) and `assurance` is the strategy that establishes it. `none` records that the field was never declared, and every boundary check rejects an undeclared relationship or assurance (023 §10.8).
- `TranslationStep.ok`: the step connects distinct nonempty representations with nonempty evidence AND declares both its relationship and its assurance; no silent default exists.
- `chainOk`: the chain is well formed when every step is `TranslationStep.ok`, the first step starts at `start`, and the last step ends at `endR`; the empty chain fails.
- `Provenance` / `Provenance.ok`: every translation step records its origin (`sourceRef` nonempty and the step itself well formed).
- `boundaryOk`: a target in representation `repr` may be analyzed only when a declared adapter produces that representation; adapter support only.
- `boundaryAdmits`: the full boundary admission check (023 §10.1): adapter support for the target representation AND a declared chain from the source representation whose every step declares its semantic relationship and assurance strategy.

## Algorithm

`boundaryOk` is O(adapters); `TranslationStep.ok`, `chainOk`, and `boundaryAdmits` are O(chain length). No panics: an undeclared adapter, an unsupported representation, an empty chain, or an undeclared `rel`/`assurance` anywhere in the chain is rejected by returning `false`.

## Invariants

1. Only declared, named adapters are usable (FrontendAdapter.usable).
2. Translation steps connect distinct representations with evidence and must declare both their semantic relationship and their assurance strategy; neither field has a silent default (TranslationStep.ok).
3. The boundary gate rejects undeclared representations (boundary_rejects_undeclared); it checks adapter support only, with chain reachability as the separate explicit chainOk check.
4. A chain must be nonempty, start at the declared source representation, and end at the declared target (chainOk; the empty chain fails by construction).
5. Every translation step records its provenance (Provenance.ok).
6. A step with an undeclared relationship (`rel = none`) or an undeclared assurance strategy is rejected (TranslationStep_undeclared_rel_rejected, TranslationStep_undeclared_assurance_rejected), and an undeclared `rel` anywhere in the chain fails boundary admission even when adapter support and the representations line up (boundaryAdmits_rejects_undeclared_rel, boundaryAdmits_accepts_rep for the accepting case).

## Integration Points

Depends on: L0.Basic, L0.Diag. Depended on by: root module L0.lean.

Exact boundary signatures:

- Exposes the full admission check: `def boundaryAdmits (adapters : List FrontendAdapter) (start endR : String) (steps : List TranslationStep) : Bool`, composed from `def boundaryOk (adapters : List FrontendAdapter) (repr : String) : Bool` and `def chainOk (start endR : String) (steps : List TranslationStep) : Bool`.
- `TranslationStep.rel : Option TranslationRel` and `TranslationStep.assurance : Option AssuranceStrategy` are the declared-boundary fields every consumer of a translated target must require to be `some`.

## Known Limitations

- Translation preservation is carried as evidence references; the verified-translation proofs themselves are the obligation of the multi-level layer (022).
- The registry is a flat list; adapter versioning is future work.
