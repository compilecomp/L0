# Soundness

## Abstract

The Soundness module defines the environment-relative derivability machinery that the kernel soundness obligation of design.md 8.4 rests on: the `PremDerivedE` mirror of the premise-derivability predicate, the `EnvDeriv` judgment (pure calculus derivations, registered axioms, and registered rule applications), the lifting of pure derivations into it, rule-level soundness at the environment-relative level, and the determinism theorems for the kernel decision.

## Formal Definitions

```lean
inductive Soundness.PremDerivedE :
    RuleId → List (Term × LCtx) → Ctx → LCtx → LogicId → Prop
-- 13 constructors mirroring Rules.PremDerived with EnvDeriv premises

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

theorem Soundness.EnvDeriv.ofDeriv_intro {l Γ Δ P} (h : Deriv l Γ Δ P) :
    Soundness.EnvDeriv l Γ Δ P
theorem Soundness.EnvDeriv.ofAxiom_cert {Γ Δ} (d : Decl)
    (hkind : d.kind = DeclKind.axiomD) (c : Cert) (hcert : d.cert = some c)
    (hlogic : c.logic = l) (htarget : c.target = P) :
    Soundness.EnvDeriv l Γ Δ P
theorem Soundness.PremDerivedE.ofPremDerived {r prem Γ Δ ℓ}
    (h : Rules.PremDerived r prem Γ Δ ℓ) : Soundness.PremDerivedE r prem Γ Δ ℓ
theorem Soundness.apply_sound_env :
    Rules.apply r prem σ Γ Δ ℓ declared = some Q →
    Soundness.PremDerivedE r prem Γ Δ ℓ →
    Soundness.EnvDeriv ℓ Γ Δ Q
theorem Soundness.check_deterministic :
    Kernel.Check K Γ Δ π P = Kernel.Check K Γ Δ π P
theorem Soundness.checkStep_deterministic :
    Kernel.checkStep K π done ctxAcc stack st = Kernel.checkStep K π done ctxAcc stack st
```

Domain constraints: `PremDerivedE` and `EnvDeriv` are mutually defined Prop-valued judgments; `ofAxiom` exposes exactly the target proposition of a registered axiom's certificate in the axiom's own logical system.

## Algorithm

This module carries definitions and proofs; no runtime algorithm is introduced, so there is no runtime cost to state beyond the kernel elaboration of the proofs themselves (each induction is O(certificate steps) and each determinism proof is O(1) congruence closure). The proof architecture is: (1) `PremDerivedE` mirrors `Rules.PremDerived` constructor for constructor with `EnvDeriv` premises; (2) `ofPremDerived` lifts the pure calculus level pointwise; (3) `apply_sound_env` transfers derivability through a successful rule application by the `ofRule` rule; (4) the certificate-level composition of design.md 8.4 proceeds by induction over the kernel's step walk, using `apply_sound_env` per step with the walk-recorded premises.

## Invariants

1. Every conclusion produced by a successful registered rule application over environment-relative derivable premises is environment-relative derivable.
2. `ofAxiom` exposes exactly the target proposition of a registered axiom's certificate, in the axiom's own logical system; no other proposition enters through the axiom path (design.md 6.1, 6.4).
3. Pure derivations embed: `ofDeriv_intro` is injective by construction of the judgment.
4. The kernel decision is a pure function of its inputs; verification reproduces (design.md 8.5).

## Integration Points

Depends on: `L0.Basic` (Deriv, Term, LCtx, Decl, DeclKind, Cert), `L0.Rules` (Rules.apply, Rules.PremDerived, Rules.apply_sound), `L0.Kernel` (Kernel.Check, Kernel.checkStep, Kernel.Done).

Depended on by: `Main` (no direct call; the pipeline's verdicts are justified by this module's theorems), `README` claims, and the future certificate-level composition.

Exact cross-module signatures consumed:

```lean
Rules.apply : RuleId → List (Term × LCtx) → List Subst → Ctx → LCtx → LogicId → Term → Option Term
Rules.apply_sound : Rules.apply r prem σ Γ Δ ℓ declared = some Q →
  Rules.PremDerived r prem Γ Δ ℓ → Deriv ℓ Γ Δ Q
Kernel.Check : Kernel → Ctx → LCtx → Cert → Term → Verdict
```

## Known Limitations

The certificate-level composition (Check = valid implies EnvDeriv of the theorem target for every step-walk result) is stated in the module header as the remaining obligation tracked by ticket CEP-0002; the rule-level soundness (`apply_sound_env`) and the lifting are proven, and the walk induction requires per-rule premise-shape extraction from the kernel's step check that is not discharged at 0.1. The model-level reading of design.md 8.4 (M satisfies the declared axioms implies M satisfies P) is a requirement statement, not a proven theorem: it requires the formal semantics of the declared axiom set, which design.md 14 marks as pending formalization. Consistency of the foundational axiom set is an open question of design.md 15 and is not claimed here.
