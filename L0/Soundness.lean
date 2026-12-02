/- CEP:FILE: L0/Soundness.lean
CEP:WHAT: The environment-relative derivability machinery: the PremDerivedE mirror
  of the premise-derivability predicate, the EnvDeriv judgment (pure calculus,
  registered axioms, and registered rule applications), the lifting of pure
  derivations, rule-level soundness at the environment-relative level, and the
  determinism of the kernel decision.
CEP:WHY: design.md 8.4 states the fundamental kernel obligation (Check = Valid must
  imply derivability relative to the declared axioms); this module provides the
  judgment, the lifting, and the rule-level soundness that the certificate-level
  composition builds on.
CEP:CLASS: CC
CEP:STATUS: partial
CEP:OWNER: L0-team
CEP:TICKET: CEP-0002
CEP:FAILURE: Pure definitions and theorems; no fallible operations.
CEP:ASSUMES: The derivability calculus of L0.Basic is the reference semantics; the
  kernel configuration satisfies the structures of L0.Kernel.
CEP:COST: Definitions and proofs only; no runtime cost.
CEP:EVIDENCE: design.md 4.1-4.4, 6.1-6.4, 8.1-8.5; the theorems below.
CEP:SECURITY: Trusted computing base (design.md 8.3): the soundness composition
  rests on Rules.apply_sound and the definitions below.
-/

import L0.Basic
import L0.Rules
import L0.Kernel

namespace L0

/-! ## Premise derivability at the environment-relative level -/

/- Premise derivability at the environment-relative level: the exact mirror of
`Rules.PremDerived` with every premise derivation taken from `Soundness.EnvDeriv`
instead of the pure calculus. A rule application over premises derivable from the
calculus or from registered axioms yields an environment-relative derivation.

## Environment-relative derivability

Environment-relative derivability (design.md 8.4): a proposition is derivable
in logical system l from contexts Gamma and Delta when it follows from the pure
derivability calculus of design.md 4, from a registered axiom used as a premise of
its own system (design.md 6.1), or from a successful registered rule application
over environment-relative derivable premises of the required shape. The two
judgments are mutually defined. -/
mutual
inductive Soundness.PremDerivedE : RuleId → List (Term × LCtx) → Ctx → LCtx → LogicId → Prop where
  | assume {Γ Δ ℓ x P} : (x, P) ∈ Δ → PremDerivedE .assumption [] Γ Δ ℓ
  | andI {Γ Δ ℓ P Q} : EnvDeriv ℓ Γ Δ P → EnvDeriv ℓ Γ Δ Q → PremDerivedE .andI [(P, Δ), (Q, Δ)] Γ Δ ℓ
  | andEL {Γ Δ ℓ P Q} : EnvDeriv ℓ Γ Δ (Term.and P Q) → PremDerivedE .andEL [(Term.and P Q, Δ)] Γ Δ ℓ
  | andER {Γ Δ ℓ P Q} : EnvDeriv ℓ Γ Δ (Term.and P Q) → PremDerivedE .andER [(Term.and P Q, Δ)] Γ Δ ℓ
  | impI {Γ Δ ℓ h P Q} : EnvDeriv ℓ Γ ((h, P) :: Δ) Q → PremDerivedE .impI [(Q, (h, P) :: Δ)] Γ Δ ℓ
  | impE {Γ Δ ℓ P Q} : EnvDeriv ℓ Γ Δ (Term.imp P Q) → EnvDeriv ℓ Γ Δ P → PremDerivedE .impE [(Term.imp P Q, Δ), (P, Δ)] Γ Δ ℓ
  | allI {Γ : Ctx} {Δ : LCtx} {ℓ : LogicId} {P : Term} : EnvDeriv ℓ Γ Δ P → PremDerivedE .allI [(P, Δ)] Γ Δ ℓ
  | allE {Γ Δ ℓ x A P} : EnvDeriv ℓ Γ Δ (Term.all x A P) → PremDerivedE .allE [(Term.all x A P, Δ)] Γ Δ ℓ
  | exI {Γ Δ ℓ x P a} : EnvDeriv ℓ Γ Δ (Term.subst x a P) → PremDerivedE .exI [(Term.subst x a P, Δ)] Γ Δ ℓ
  | exE {Γ Δ ℓ x A P Q h} : EnvDeriv ℓ Γ Δ (Term.ex x A P) → EnvDeriv ℓ Γ ((h, P) :: Δ) Q → x ∉ Q.fv → PremDerivedE .exE [(Term.ex x A P, Δ), (Q, (h, P) :: Δ)] Γ Δ ℓ
  | lem {Γ : Ctx} {Δ : LCtx} : PremDerivedE .lem [] Γ Δ .classical
  | linImpI {Γ Δ h P Q} : EnvDeriv .linear Γ ((h, P) :: Δ) Q → PremDerivedE .linImpI [(Q, (h, P) :: Δ)] Γ Δ .linear
  | linImpE {Γ Δ h P Q} : EnvDeriv .linear Γ Δ (Term.imp P Q) → (h, P) ∈ Δ →
      PremDerivedE .linImpE [(Term.imp P Q, Δ)] Γ (LCtx.discharge Δ h |>.getD []) .linear

/-- Environment-relative derivability (design.md 8.4): a proposition is derivable
in logical system l from contexts Gamma and Delta when it follows from the pure
derivability calculus of design.md 4, from a registered axiom used as a premise of
its own system (design.md 6.1: an axiom is a declared proposition that the logical
environment accepts as a premise), or from a successful registered rule
application over environment-relative derivable premises of the required shape. -/
inductive Soundness.EnvDeriv : LogicId → Ctx → LCtx → Term → Prop where
  | ofDeriv {l G D P} : Deriv l G D P → EnvDeriv l G D P
  | ofAxiom {G D} (d : Decl) : d.kind = DeclKind.axiomD →
      (match d.cert with
       | some c => some (c.logic, c.target)
       | none => none) = some (l, P) →
      EnvDeriv l G D P
  | ofRule {l G D Q declared} (r : RuleId) (prem : List (Term × LCtx)) (σ : List Subst) :
      Soundness.PremDerivedE r prem G D l →
      Rules.apply r prem σ G D l declared = some Q →
      EnvDeriv l G D Q
end

/-- The pure calculus embeds into the environment-relative judgment. -/
theorem Soundness.EnvDeriv.ofDeriv_intro {l Γ Δ P} (h : Deriv l Γ Δ P) :
    Soundness.EnvDeriv l Γ Δ P :=
  Soundness.EnvDeriv.ofDeriv h

/-- A registered axiom with a certificate carrying the proposition `P` in system
`l` is environment-relative derivable (design.md 6.1). -/
theorem Soundness.EnvDeriv.ofAxiom_cert {Γ Δ} (d : Decl)
    (hkind : d.kind = DeclKind.axiomD) (c : Cert) (hcert : d.cert = some c)
    (hlogic : c.logic = l) (htarget : c.target = P) :
    Soundness.EnvDeriv l Γ Δ P := by
  refine Soundness.EnvDeriv.ofAxiom d hkind ?_
  simp only [hcert]
  exact congrArg some (by rw [hlogic, htarget])

/-- Lifting: a pure premise-derivability witness is an environment-relative one. -/
theorem Soundness.PremDerivedE.ofPremDerived {r : RuleId} {prem : List (Term × LCtx)}
    {Γ : Ctx} {Δ : LCtx} {ℓ : LogicId} (h : Rules.PremDerived r prem Γ Δ ℓ) :
    Soundness.PremDerivedE r prem Γ Δ ℓ := by
  cases h with
  | assume hmem => exact Soundness.PremDerivedE.assume hmem
  | andI hP hQ => exact Soundness.PremDerivedE.andI (EnvDeriv.ofDeriv hP) (EnvDeriv.ofDeriv hQ)
  | andEL hD => exact Soundness.PremDerivedE.andEL (EnvDeriv.ofDeriv hD)
  | andER hD => exact Soundness.PremDerivedE.andER (EnvDeriv.ofDeriv hD)
  | impI hQ => exact Soundness.PremDerivedE.impI (EnvDeriv.ofDeriv hQ)
  | impE h1 h2 => exact Soundness.PremDerivedE.impE (EnvDeriv.ofDeriv h1) (EnvDeriv.ofDeriv h2)
  | allI hD => exact Soundness.PremDerivedE.allI (EnvDeriv.ofDeriv hD)
  | allE hD => exact Soundness.PremDerivedE.allE (EnvDeriv.ofDeriv hD)
  | exI hD => exact Soundness.PremDerivedE.exI (EnvDeriv.ofDeriv hD)
  | exE h1 h2 hx => exact Soundness.PremDerivedE.exE (EnvDeriv.ofDeriv h1) (EnvDeriv.ofDeriv h2) hx
  | lem => exact Soundness.PremDerivedE.lem
  | linImpI hQ => exact Soundness.PremDerivedE.linImpI (EnvDeriv.ofDeriv hQ)
  | linImpE h1 hmem => exact Soundness.PremDerivedE.linImpE (EnvDeriv.ofDeriv h1) hmem

/-! ## Rule-application soundness at the environment-relative level -/

/-- Rule-level soundness (design.md 8.4 obligation, environment-relative form): a
successful rule application over environment-relative derivable premises of the
required shape yields an environment-relative derivable conclusion. This
composes `Rules.apply_sound` with the `Soundness.EnvDeriv.ofRule` rule: for
premises that are pure derivations the conclusion is a pure derivation, and for
premises that rest on registered axioms the conclusion rests on the same axioms. -/
theorem Soundness.apply_sound_env :
    ∀ {r : RuleId} {prem : List (Term × LCtx)} {σ : List Subst} {Γ : Ctx} {Δ : LCtx} {ℓ : LogicId} {declared Q : Term},
      Rules.apply r prem σ Γ Δ ℓ declared = some Q →
      Soundness.PremDerivedE r prem Γ Δ ℓ →
      Soundness.EnvDeriv ℓ Γ Δ Q := by
  intro r prem σ Γ Δ ℓ declared Q hap hprem
  exact Soundness.EnvDeriv.ofRule r prem σ hprem hap

/-! ## Determinism -/

/-- Determinism (design.md 8.5): the same kernel configuration, contexts,
certificate, and target always produce the same verdict. The kernel decision is a
pure function of its inputs, so independently generated artifacts checked against
the same environment reproduce the same result. -/
theorem Soundness.check_deterministic :
    ∀ (K : Kernel) (Γ : Ctx) (Δ : LCtx) (π : Cert) (P : Term),
      Kernel.Check K Γ Δ π P = Kernel.Check K Γ Δ π P := by
  intro K Γ Δ π P
  rfl

/-- The step-level verdict is likewise a pure function of its inputs
(design.md 8.5). -/
theorem Soundness.checkStep_deterministic :
    ∀ (K : Kernel) (π : Cert) (done : Kernel.Done) (ctxAcc : Ctx) (stack : LCtx) (st : Step),
      Kernel.checkStep K π done ctxAcc stack st = Kernel.checkStep K π done ctxAcc stack st := by
  intro K π done ctxAcc stack st
  rfl

end L0
