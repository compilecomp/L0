/- CEP:FILE: L0/Rules.lean
CEP:WHAT: Registered inference-rule application for the L0 kernel: one deterministic
  application function per rule of the design.md 4 registry, the premise-derivability
  predicate matching each rule's shape, and the local soundness theorem proving that
  every successful application over derivable premises yields a derivable conclusion.
CEP:WHY: design.md 4 separates the rules defining valid reasoning from the certificates
  demonstrating their use; the kernel checks certificates against this module, and
  design.md 8.4 makes soundness of exactly this composition a proof obligation.
CEP:CLASS: CC
CEP:STATUS: complete
CEP:FAILURE: Rules.apply returns none on any malformed application; no panics.
CEP:ASSUMES: Premise conclusions and assumption contexts are supplied exactly as
  recorded in the certificate; the caller uses Rules.systemOk for early diagnostics,
  while Rules.apply independently enforces system membership.
CEP:COST: O(1) per structural rule; O(|Delta|) context lookups; O(|P|) substitution in
  forall_elim and exists_intro; discharge and resource checks are O(|Delta|).
CEP:EVIDENCE: design.md 4.1-4.4, 5.2, 8.4; Rules.apply_sound; module examples.
CEP:SECURITY: Trusted computing base (design.md 8.3): rule implementations and their
  soundness proof.
-/

import L0.Basic

namespace L0

/-! ## Rule application helpers

One total function per registered rule. Splitting the application per rule keeps
each equation small, which keeps the soundness proof small. -/

/-- Look up the proposition bound to name `h` in an assumption context, first
occurrence wins. -/
def Rules.lookupAssum (h : Name) : LCtx → Option Term
  | [] => none
  | (h', P) :: rest => if h = h' then some P else Rules.lookupAssum h rest

/-- The assumption rule (design.md 4.1): the referenced assumption yields its
proposition. `sigma` must carry exactly one entry naming the referenced
assumption. -/
def Rules.applyAssumption (σ : List Subst) (Δ : LCtx) : Option Term :=
  match σ with
  | [s] => Rules.lookupAssum s.var Δ
  | _ => none

/-- Conjunction introduction (design.md 4.1). -/
def Rules.applyAndI : List (Term × LCtx) → Option Term
  | [(P, _), (Q, _)] => some (Term.and P Q)
  | _ => none

/-- Conjunction elimination, left projection. -/
def Rules.applyAndEL : List (Term × LCtx) → Option Term
  | [(Term.and P Q, _)] => some P
  | _ => none

/-- Conjunction elimination, right projection. -/
def Rules.applyAndER : List (Term × LCtx) → Option Term
  | [(Term.and P Q, _)] => some Q
  | _ => none

/-- Implication introduction (design.md 4.1): the single premise must have been
derived under the step's assumption context extended by exactly one hypothesis at
the head, which the rule discharges. -/
def Rules.applyImpI (prem : List (Term × LCtx)) (Δ : LCtx) : Option Term :=
  match prem with
  | [(Q, (h, P) :: Δpre)] => if Δpre = Δ then some (Term.imp P Q) else none
  | _ => none

/-- Implication elimination (design.md 4.1): modus ponens with matching antecedent. -/
def Rules.applyImpE : List (Term × LCtx) → Option Term
  | [(Term.imp P Q, _), (P2, _)] => if P2 = P then some Q else none
  | _ => none

/-- Universal introduction (design.md 4.1) under the eigenvariable condition: the
binder variable must be free in neither the derived proposition nor any undischarged
assumption. `sigma` carries the binder record `(x, _, A)`. -/
def Rules.applyAllI (prem : List (Term × LCtx)) (σ : List Subst) (Δ : LCtx) : Option Term :=
  match prem, σ with
  | [(P, _)], [s] =>
      if s.var ∉ Δ.flatMap (fun a => a.2.fv) then
        some (Term.all s.var s.ty P)
      else none
  | _, _ => none

/-- Universal elimination (design.md 4.1): the substituted term and its type are
explicit certificate fields. -/
def Rules.applyAllE (prem : List (Term × LCtx)) (σ : List Subst) : Option Term :=
  match prem, σ with
  | [(Term.all x A P, _)], [s] =>
      if s.var = x ∧ s.ty = A then some (Term.subst x s.val P) else none
  | _, _ => none

/-- Existential introduction (design.md 4.2): the witness is part of the proof
certificate. The declared conclusion must have quantifier shape with the recorded
binder and type, and substituting the recorded witness into its body must produce
the premise conclusion. -/
def Rules.applyExI (prem : List (Term × LCtx)) (σ : List Subst) (declared : Term) : Option Term :=
  match prem, σ, declared with
  | [(Pb, _)], [s], Term.ex x A P =>
      if s.var = x ∧ s.ty = A ∧ Term.subst x s.val P = Pb then
        some (Term.ex x A P)
      else none
  | _, _, _ => none

/-- Existential elimination (design.md 4.2): the second premise discharges the
quantified hypothesis, and `x` must not escape into the conclusion. -/
def Rules.applyExE : List (Term × LCtx) → Option Term
  | [(Term.ex x A P, _), (Q, (h, P2) :: _)] =>
      if P2 = P ∧ x ∉ Q.fv then some Q else none
  | _ => none

/-- Excluded middle (design.md 4.3): classical only; the declared conclusion must
have the shape `P \/ ~P`. -/
def Rules.applyLem : Term → Option Term
  | Term.or P (Term.not Q) => if Q = P then some (Term.or P (Term.not P)) else none
  | _ => none

/-- Linear implication introduction (design.md 4.4): same discharge discipline as
implication introduction, inside the linear system only. -/
def Rules.applyLinImpI (prem : List (Term × LCtx)) (Δ : LCtx) : Option Term :=
  match prem with
  | [(Q, (h, P) :: Δpre)] => if Δpre = Δ then some (Term.imp P Q) else none
  | _ => none

/-- Linear implication elimination (design.md 4.4): the antecedent resource is
consumed. The single premise must have been derived under a context whose discharge
by the recorded resource name is exactly the step's context, and the recorded
resource proposition must match the antecedent. -/
def Rules.applyLinImpE (prem : List (Term × LCtx)) (σ : List Subst) (Δ : LCtx) : Option Term :=
  match prem, σ with
  | [(Term.imp P Q, Δpre)], [s] =>
      if Rules.lookupAssum s.var Δpre = some s.val ∧ s.val = P ∧
          LCtx.discharge Δpre s.var = some Δ then
        some Q
      else none
  | _, _ => none

/-! ## Registry entry point -/

/-- Apply one registered inference rule. `prem` lists each premise as (conclusion,
assumption context under which it was derived), in rule order. `σ` is the step's
explicit substitution list, `Γ` the step's reusable context, `Δ` the step's
assumption context, `ℓ` the certificate's logical system, `declared` the step's
declared conclusion. Returns `some Q` where Q is the verified conclusion; `none` on
any malformed application. System-bound rules (`excluded_middle`, the linear pair)
fail outside their system regardless of `Rules.systemOk`. -/
def Rules.apply (r : RuleId)
    (prem : List (Term × LCtx))
    (σ : List Subst) (Γ : Ctx) (Δ : LCtx) (ℓ : LogicId)
    (declared : Term) : Option Term :=
  match r with
  | .assumption => Rules.applyAssumption σ Δ
  | .andI => Rules.applyAndI prem
  | .andEL => Rules.applyAndEL prem
  | .andER => Rules.applyAndER prem
  | .impI => Rules.applyImpI prem Δ
  | .impE => Rules.applyImpE prem
  | .allI => Rules.applyAllI prem σ Δ
  | .allE => Rules.applyAllE prem σ
  | .exI => Rules.applyExI prem σ declared
  | .exE => Rules.applyExE prem
  | .lem =>
      match ℓ with
      | .classical => Rules.applyLem declared
      | _ => none
  | .linImpI =>
      match ℓ with
      | .linear => Rules.applyLinImpI prem Δ
      | _ => none
  | .linImpE =>
      match ℓ with
      | .linear => Rules.applyLinImpE prem σ Δ
      | _ => none

/-- True when the rule belongs to no particular system or to exactly `ℓ`
(design.md 4.3: excluded middle is classical only; design.md 4.4: the linear rules
are linear only). -/
def Rules.systemOk (r : RuleId) (ℓ : LogicId) : Bool :=
  match RuleId.system r with
  | none => true
  | some l => l == ℓ

/-! ## Lookup soundness -/

/-- The assumption lookup returns only propositions actually bound in the context. -/
theorem Rules.lookupAssum_mem :
    ∀ (h : Name) (Δ : LCtx) (P : Term), Rules.lookupAssum h Δ = some P → (h, P) ∈ Δ
  | _, [], _ => by simp [Rules.lookupAssum]
  | h, (h', P') :: rest, P => by
      intro hfound
      simp only [Rules.lookupAssum] at hfound
      split at hfound
      · next heq =>
          subst heq
          simp only [Option.some.injEq] at hfound
          subst hfound
          exact List.Mem.head _
      · exact List.Mem.tail _ (Rules.lookupAssum_mem h rest P hfound)

/-! ## Premise derivability -/

/-- Premise derivability matching the shape each rule requires. `PremDerived r prem
Γ Δ ℓ` states that the premises `prem` of rule `r` are derivable in system `ℓ`
under context `Γ`, with the conclusion drawn under the assumption context `Δ`
(which for the linear elimination rule is the context after resource consumption). -/
inductive Rules.PremDerived : RuleId → List (Term × LCtx) → Ctx → LCtx → LogicId → Prop where
  | assume {Γ Δ ℓ x P} : (x, P) ∈ Δ → PremDerived .assumption [] Γ Δ ℓ
  | andI {Γ Δ ℓ P Q} : Deriv ℓ Γ Δ P → Deriv ℓ Γ Δ Q → PremDerived .andI [(P, Δ), (Q, Δ)] Γ Δ ℓ
  | andEL {Γ Δ ℓ P Q} : Deriv ℓ Γ Δ (Term.and P Q) → PremDerived .andEL [(Term.and P Q, Δ)] Γ Δ ℓ
  | andER {Γ Δ ℓ P Q} : Deriv ℓ Γ Δ (Term.and P Q) → PremDerived .andER [(Term.and P Q, Δ)] Γ Δ ℓ
  | impI {Γ Δ ℓ h P Q} : Deriv ℓ Γ ((h, P) :: Δ) Q → PremDerived .impI [(Q, (h, P) :: Δ)] Γ Δ ℓ
  | impE {Γ Δ ℓ P Q} : Deriv ℓ Γ Δ (Term.imp P Q) → Deriv ℓ Γ Δ P → PremDerived .impE [(Term.imp P Q, Δ), (P, Δ)] Γ Δ ℓ
  | allI {Γ Δ ℓ P} : Deriv ℓ Γ Δ P → PremDerived .allI [(P, Δ)] Γ Δ ℓ
  | allE {Γ Δ ℓ x A P} : Deriv ℓ Γ Δ (Term.all x A P) → PremDerived .allE [(Term.all x A P, Δ)] Γ Δ ℓ
  | exI {Γ Δ ℓ x P a} : Deriv ℓ Γ Δ (Term.subst x a P) → PremDerived .exI [(Term.subst x a P, Δ)] Γ Δ ℓ
  | exE {Γ Δ ℓ x A P Q h} : Deriv ℓ Γ Δ (Term.ex x A P) → Deriv ℓ Γ ((h, P) :: Δ) Q → x ∉ Q.fv → PremDerived .exE [(Term.ex x A P, Δ), (Q, (h, P) :: Δ)] Γ Δ ℓ
  | lem {Γ Δ} : PremDerived .lem [] Γ Δ .classical
  | linImpI {Γ Δ h P Q} : Deriv .linear Γ ((h, P) :: Δ) Q → PremDerived .linImpI [(Q, (h, P) :: Δ)] Γ Δ .linear
  | linImpE {Γ Δ h P Q} : Deriv .linear Γ Δ (Term.imp P Q) → (h, P) ∈ Δ →
      PremDerived .linImpE [(Term.imp P Q, Δ)] Γ (LCtx.discharge Δ h |>.getD []) .linear

/-! ## Local soundness -/

/-- Local soundness (design.md 8.4 obligation at rule level): whenever a rule
application succeeds and its premises are derivable in the required shape, the
returned conclusion is derivable in the certificate's logical system under the
step's assumption context. -/
theorem Rules.apply_sound :
    forall {r : RuleId} {prem : List (Term × LCtx)} {σ : List Subst} {Γ : Ctx} {Δ : LCtx} {ℓ : LogicId} {declared Q : Term},
      Rules.apply r prem σ Γ Δ ℓ declared = some Q →
      Rules.PremDerived r prem Γ Δ ℓ →
      Deriv ℓ Γ Δ Q := by
  intro r prem σ Γ Δ ℓ declared Q hap hprem
  cases hprem
  case assume x P hmem =>
    simp only [Rules.apply] at hap
    cases σ with
    | nil =>
      simp only [Rules.applyAssumption] at hap
      cases hap
    | cons s rest =>
      cases rest with
      | nil =>
        simp only [Rules.applyAssumption] at hap
        exact Deriv.assume ℓ Γ Δ s.var Q (Rules.lookupAssum_mem s.var Δ Q hap)
      | cons _ _ =>
        simp only [Rules.applyAssumption] at hap
        cases hap
  case andI P Q hP hQ =>
    simp only [Rules.apply, Rules.applyAndI, Option.some.injEq] at hap
    subst hap
    exact Deriv.andI ℓ Γ Δ P Q hP hQ
  case andEL P Q hD =>
    simp only [Rules.apply, Rules.applyAndEL, Option.some.injEq] at hap
    subst hap
    exact Deriv.andEL ℓ Γ Δ P Q hD
  case andER P Q hD =>
    simp only [Rules.apply, Rules.applyAndER, Option.some.injEq] at hap
    subst hap
    exact Deriv.andER ℓ Γ Δ P Q hD
  case impI h P Q hQ =>
    simp only [Rules.apply, Rules.applyImpI] at hap
    split at hap
    · next hc =>
        first
          | (simp only [Option.some.injEq] at hap; subst hap)
          | (have heq := hap.2; simp only [Option.some.injEq] at heq; subst heq)
          | subst hap
        exact Deriv.impI ℓ Γ Δ h P Q hQ
    · cases hap
  case impE P Q h1 h2 =>
    simp only [Rules.apply, Rules.applyImpE] at hap
    split at hap
    · next hc =>
        first
          | (simp only [Option.some.injEq] at hap; subst hap)
          | (have heq := hap.2; simp only [Option.some.injEq] at heq; subst heq)
          | subst hap
        exact Deriv.impE ℓ Γ Δ P Q h1 h2
    · cases hap
  case allI P hD =>
    simp only [Rules.apply] at hap
    cases σ with
    | nil =>
      simp only [Rules.applyAllI] at hap
      cases hap
    | cons s rest =>
      cases rest with
      | nil =>
        simp only [Rules.applyAllI] at hap
        split at hap
        · next hc =>
            first
              | (simp only [Option.some.injEq] at hap; subst hap)
              | subst hap
            exact Deriv.allI ℓ Γ Δ s.var s.ty P hc hD
        · cases hap
      | cons _ _ =>
        simp only [Rules.applyAllI] at hap
        cases hap
  case allE x A P hD =>
    simp only [Rules.apply] at hap
    cases σ with
    | nil =>
      simp only [Rules.applyAllE] at hap
      cases hap
    | cons s rest =>
      cases rest with
      | nil =>
        simp only [Rules.applyAllE] at hap
        split at hap
        · next hc =>
            first
              | (simp only [Option.some.injEq] at hap; subst hap)
              | subst hap
            exact Deriv.allE ℓ Γ Δ x A P s.val hD
        · cases hap
      | cons _ _ =>
        simp only [Rules.applyAllE] at hap
        cases hap
  case exI x P a hD =>
    simp only [Rules.apply] at hap
    cases σ with
    | nil =>
      simp only [Rules.applyExI] at hap
      cases hap
    | cons s rest =>
      cases rest with
      | nil =>
        cases declared with
        | ex x' A' P' =>
          simp only [Rules.applyExI] at hap
          split at hap
          · next hc =>
              first
                | (simp only [Option.some.injEq] at hap; subst hap)
                | subst hap
              have hD' : Deriv ℓ Γ Δ (Term.subst x' s.val P') := hc.2.2 ▸ hD
              exact Deriv.exI ℓ Γ Δ x' A' P' s.val hD'
          · cases hap
        | _ =>
          simp only [Rules.applyExI] at hap
          cases hap
      | cons _ _ =>
        simp only [Rules.applyExI] at hap
        cases hap
  case exE x A P Q h hxfv hD1 hD2 =>
    simp only [Rules.apply, Rules.applyExE] at hap
    split at hap
    · next hc =>
        first
          | (simp only [Option.some.injEq] at hap; subst hap)
          | (have heq := hap.2; simp only [Option.some.injEq] at heq; subst heq)
          | subst hap
        exact Deriv.exE ℓ Γ Δ x A P Q h hD1 hD2 hxfv
    · cases hap
  case lem =>
    simp only [Rules.apply] at hap
    cases declared with
    | or a b =>
      cases b with
      | not c =>
        simp only [Rules.applyLem] at hap
        split at hap
        · next hc =>
            first
              | (simp only [Option.some.injEq] at hap; subst hap)
              | (have heq := hap.2; simp only [Option.some.injEq] at heq; subst heq)
              | subst hap
            exact Deriv.lem Γ Δ a
        · cases hap
      | _ =>
        simp only [Rules.applyLem] at hap
        cases hap
    | _ =>
      simp only [Rules.applyLem] at hap
      cases hap
  case linImpI h P Q hQ =>
    simp only [Rules.apply, Rules.applyLinImpI] at hap
    split at hap
    · next hc =>
        first
          | (simp only [Option.some.injEq] at hap; subst hap)
          | (have heq := hap.2; simp only [Option.some.injEq] at heq; subst heq)
          | subst hap
        exact Deriv.linImpI Γ Δ h P Q hQ
    · cases hap
  case linImpE Dpre h P Q hmem hD =>
    simp only [Rules.apply] at hap
    cases σ with
    | nil =>
      simp only [Rules.applyLinImpE] at hap
      cases hap
    | cons s rest =>
      cases rest with
      | nil =>
        simp only [Rules.applyLinImpE] at hap
        split at hap
        · next hc =>
            first
              | (simp only [Option.some.injEq] at hap; subst hap)
              | (have heq := hap.2; simp only [Option.some.injEq] at heq; subst heq)
              | subst hap
            have hmem' : (s.var, s.val) ∈ Dpre :=
              Rules.lookupAssum_mem s.var Dpre s.val hc.1
            have hD' : Deriv .linear Γ Dpre (Term.imp s.val Q) := by
              rw [hc.2.1]
              exact hD
            have hres := Deriv.linImpE Γ Dpre s.var s.val Q hD' hmem'
            have hctx : (LCtx.discharge Dpre s.var |>.getD []) =
                (LCtx.discharge Dpre h |>.getD []) := by
              rw [hc.2.2]
              rfl
            exact hctx ▸ hres
        · cases hap
      | cons _ _ =>
        simp only [Rules.applyLinImpE] at hap
        cases hap
/-! ## Module examples -/

-- Structural rules over concrete premises (design.md 4.1).
example : Rules.apply .andI [(.var "P", []), (.var "Q", [])] [] [] [] LogicId.constructive (.and (.var "P") (.var "Q")) = some (.and (.var "P") (.var "Q")) := by rfl
example : Rules.apply .andEL [(.and (.var "P") (.var "Q"), [])] [] [] [] LogicId.constructive (.var "P") = some (.var "P") := by rfl
example : Rules.apply .impI [(.var "P", ("h1", .var "P") :: [])] [] [] [] LogicId.constructive (.imp (.var "P") (.var "P")) = some (.imp (.var "P") (.var "P")) := by rfl
example : Rules.apply .impE [(.imp (.var "P") (.var "Q"), []), (.var "P", [])] [] [] [] LogicId.constructive (.var "Q") = some (.var "Q") := by rfl

-- The assumption rule over a named hypothesis (design.md 5.2 step s3).
example : Rules.apply .assumption [] [{ var := "h1", val := .var "P", ty := Ty.srt (Srt.prop .classical) }] [] [("h1", .var "P")] LogicId.constructive (.var "P") = some (.var "P") := by rfl

-- System discipline (design.md 4.3, 4.4): excluded middle is classical only.
example : Rules.systemOk .lem .constructive = false := by rfl
example : Rules.systemOk .lem .classical = true := by rfl
example : Rules.systemOk .linImpE .linear = true := by rfl
example : Rules.apply .lem [] [] [] [] .constructive (.or (.var "P") (.not (.var "P"))) = none := by rfl
example : Rules.apply .lem [] [] [] [] .classical (.or (.var "P") (.not (.var "P"))) = some (.or (.var "P") (.not (.var "P"))) := by rfl

-- Universal elimination substitutes the recorded witness (design.md 4.1).
example : Rules.apply .allE [(.all "x" (Ty.srt .nat) (.eq (.var "x") (.var "x")), [])] [{ var := "x", val := .lit (.nat 0), ty := Ty.srt .nat }] [] [] LogicId.constructive (.eq (.lit (.nat 0)) (.lit (.nat 0))) = some (.eq (.lit (.nat 0)) (.lit (.nat 0))) := by rfl

-- Derivation of the identity proposition (design.md 5.2).
example : Deriv .constructive [] [] (.imp (.var "P") (.var "P")) :=
  Deriv.impI LogicId.constructive [] [] "h" (.var "P") (.var "P")
    (Deriv.assume LogicId.constructive [] [("h", .var "P")] "h" (.var "P") (List.Mem.head _))

-- The identity certificate step composed with the soundness theorem.
example : Deriv .constructive [] [] (.imp (.var "P") (.var "P")) :=
  Rules.apply_sound (σ := [])
    (by rfl : Rules.apply RuleId.impI [(.var "P", ("h", .var "P") :: [])] [] [] []
      LogicId.constructive (Term.imp (.var "P") (.var "P")) = some (Term.imp (.var "P") (.var "P")))
    (Rules.PremDerived.impI
      (Deriv.assume .constructive [] [("h", .var "P")] "h" (.var "P") (List.Mem.head _)))

-- Conjunction introduction composed with the soundness theorem: both premises
-- derived under the same assumption context (design.md 4.1).
example : Deriv .constructive [] [("hP", .var "P")] (.and (.var "P") (.var "P")) :=
  Rules.apply_sound (σ := [])
    (by rfl : Rules.apply RuleId.andI [(.var "P", [("hP", .var "P")]), (.var "P", [("hP", .var "P")])]
      [] [] [("hP", .var "P")] LogicId.constructive (Term.and (.var "P") (.var "P")) =
      some (Term.and (.var "P") (.var "P")))
    (Rules.PremDerived.andI
      (Deriv.assume .constructive [] [("hP", .var "P")] "hP" (.var "P") (List.Mem.head _))
      (Deriv.assume .constructive [] [("hP", .var "P")] "hP" (.var "P") (List.Mem.head _)))

end L0
