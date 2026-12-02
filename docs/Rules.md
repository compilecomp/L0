# Rules

## Abstract

`L0/Rules.lean` implements the registered inference-rule application function of the L0 kernel, the premise-derivability predicate that matches each rule's required shape, and the local soundness theorem for the composition. Inputs are a rule identifier, one premise record per rule premise (each a conclusion term together with the assumption context under which it was derived), the step's explicit substitution list, the step's reusable and assumption contexts, the certificate's logical system, and the step's declared conclusion. Outputs are the verified conclusion term on success and `none` on any malformed application, plus the `Prop`-level statements `Rules.PremDerived` and `Rules.apply_sound`. The module contains one total function per rule of the design.md 4 registry and no parser and no certificate traversal.

## Formal Definitions

Signatures as defined in `L0/Rules.lean`. All items live in `namespace L0`.

Lookup and the assumption rule:

```lean
def Rules.lookupAssum (h : Name) : LCtx → Option Term
def Rules.applyAssumption (σ : List Subst) (Δ : LCtx) : Option Term
```

- `Rules.lookupAssum`. Domain: an assumption name and an assumption context. Range: `Option Term`; the proposition bound to the first occurrence of `h` in the context, `none` when the name is unbound. Theorem `Rules.lookupAssum_mem` proves the soundness direction of this lookup.
- `Rules.applyAssumption`. Domain: a substitution list `σ` and the step's assumption context `Δ`. Range: `Option Term`. Constraint: `σ` must carry exactly one entry; its `var` field names the referenced assumption, and the result is `Rules.lookupAssum s.var Δ`.

Structural and first-order application helpers. Premises are given as a list of `(conclusion, assumption context)` pairs in rule order:

```lean
def Rules.applyAndI    : List (Term × LCtx) → Option Term
def Rules.applyAndEL   : List (Term × LCtx) → Option Term
def Rules.applyAndER   : List (Term × LCtx) → Option Term
def Rules.applyImpI    (prem : List (Term × LCtx)) (Δ : LCtx) : Option Term
def Rules.applyImpE    : List (Term × LCtx) → Option Term
def Rules.applyAllI    (prem : List (Term × LCtx)) (σ : List Subst) (Δ : LCtx) : Option Term
def Rules.applyAllE    (prem : List (Term × LCtx)) (σ : List Subst) : Option Term
def Rules.applyExI     (prem : List (Term × LCtx)) (σ : List Subst) (declared : Term) : Option Term
def Rules.applyExE     : List (Term × LCtx) → Option Term
def Rules.applyLem     : Term → Option Term
def Rules.applyLinImpI (prem : List (Term × LCtx)) (Δ : LCtx) : Option Term
def Rules.applyLinImpE (prem : List (Term × LCtx)) (σ : List Subst) (Δ : LCtx) : Option Term
```

Side conditions enforced by each helper are listed in the Algorithm section.

Registry entry point and system discipline:

```lean
def Rules.apply (r : RuleId)
    (prem : List (Term × LCtx))
    (σ : List Subst) (Γ : Ctx) (Δ : LCtx) (ℓ : LogicId)
    (declared : Term) : Option Term

def Rules.systemOk (r : RuleId) (ℓ : LogicId) : Bool
```

- `Rules.apply`. Domain: a registered rule, the premise list, the explicit substitutions, the reusable context `Γ` (accepted for signature uniformity and not inspected by any rule), the assumption context `Δ`, the certificate's logical system `ℓ`, and the declared conclusion. Range: `some Q` where `Q` is the verified conclusion, `none` on any malformed application. Dispatch is by constructor: `lem` delegates to `Rules.applyLem` only when `ℓ` is `classical`, and the linear pair delegates only when `ℓ` is `linear`, independently of `Rules.systemOk`.
- `Rules.systemOk`. Domain: a rule and a logical system. Range: `Bool`; `true` when `RuleId.system r` is `none` or equals `ℓ`.

Lookup soundness:

```lean
theorem Rules.lookupAssum_mem :
    ∀ (h : Name) (Δ : LCtx) (P : Term), Rules.lookupAssum h Δ = some P → (h, P) ∈ Δ
```

Premise derivability. `Rules.PremDerived r prem Γ Δ ℓ` states that the premises `prem` of rule `r` are derivable in system `ℓ` under context `Γ`, with the conclusion drawn under the assumption context `Δ` (for the linear elimination rule, the context after resource consumption):

```lean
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
```

The 13 constructors mirror the 13 registered rules one-to-one, and each constructor's premise shape is exactly the shape the corresponding application helper destructures.

Local soundness:

```lean
theorem Rules.apply_sound :
    forall {r : RuleId} {prem : List (Term × LCtx)} {σ : List Subst} {Γ : Ctx} {Δ : LCtx} {ℓ : LogicId} {declared Q : Term},
      Rules.apply r prem σ Γ Δ ℓ declared = some Q →
      Rules.PremDerived r prem Γ Δ ℓ →
      Deriv ℓ Γ Δ Q
```

Domain: any successful application together with derivable premises in the required shape. Range: the returned conclusion is derivable in the certificate's logical system under the step's assumption context.

## Algorithm

`Rules.apply` dispatches on the rule constructor and delegates to the per-rule helper; the helpers destructure the premise list and the substitution list and enforce the side conditions below. Every helper is total and returns `none` on arity mismatch, shape mismatch, or failed side condition.

| Rule | Registry name | Premises | Side conditions enforced | Result | Cost |
| --- | --- | --- | --- | --- | --- |
| `assumption` | `assumption` | 0 (the σ entry names the assumption) | σ carries exactly one entry; its `var` resolves in `Δ` | the proposition bound to that name | `O(|Δ|)` |
| `andI` | `and_intro` | 2 | premise count is exactly 2 | `Term.and P Q` | `O(1)` |
| `andEL` | `and_elim_left` | 1 | premise conclusion has shape `Term.and P Q` | `P` | `O(1)` |
| `andER` | `and_elim_right` | 1 | premise conclusion has shape `Term.and P Q` | `Q` | `O(1)` |
| `impI` | `implication_intro` | 1 | premise was derived under `(h, P) :: Δpre` with `Δpre = Δ`; head discharge | `Term.imp P Q` | `O(|Δ|)` |
| `impE` | `implication_elim` | 2 | first premise has shape `Term.imp P Q`; second conclusion equals `P` | `Q` | `O(|P|)` |
| `allI` | `forall_intro` | 1 | binder record `s` in σ; `s.var ∉ P.fv` and `s.var` free in no proposition of `Δ` (eigenvariable condition via `Term.fv`) | `Term.all s.var s.ty P` | `O(|P.fv| + |Δ|)` |
| `allE` | `forall_elim` | 1 | premise has shape `Term.all x A P`; σ entry satisfies `s.var = x` and `s.ty = A` | `Term.subst x s.val P` | `O(|P|)` |
| `exI` | `exists_intro` | 1 | declared conclusion has shape `Term.ex x A P`; σ entry satisfies `s.var = x`, `s.ty = A`, and `Term.subst x s.val P` equals the premise conclusion | `Term.ex x A P` | `O(|P|)` |
| `exE` | `exists_elim` | 2 | first premise has shape `Term.ex x A P`; second premise was derived under a context headed by `(h, P2)` with `P2 = P`; `x ∉ Q.fv` (no-escape condition) | `Q` | `O(|Q|)` |
| `lem` | `excluded_middle` | 0 | `ℓ = classical`; declared conclusion has shape `Term.or P (Term.not Q)` with `Q = P` | `Term.or P (Term.not P)` | `O(|P|)` |
| `linImpI` | `linear_implication_intro` | 1 | same head discharge as `impI` | `Term.imp P Q` | `O(|Δ|)` |
| `linImpE` | `linear_implication_elim` | 1 | premise `(Term.imp P Q, Δpre)`; σ entry satisfies `Rules.lookupAssum s.var Δpre = some s.val`, `s.val = P`, and `LCtx.discharge Δpre s.var = some Δ` | `Q` | `O(|Δpre|)` |

Cost entries are the costs of the checks themselves. Structural equalities over terms cost the size of the compared propositions; context equalities and lookups cost the context length; the eigenvariable and no-escape checks cost the free-variable enumeration of the relevant terms. The dispatch in `Rules.apply` is `O(1)` over the fixed 13-rule registry.

For the `assumption` rule, the σ entry is not read from the certificate's substitution clauses: the kernel reconstructs it with `Kernel.effectiveSubst` from the step's premise reference and the step's assumption context, so the rule application reads the context that the certificate itself declares. For `allI`, the kernel likewise reconstructs the binder record from the declared conclusion.

## Invariants

1. System-bound rules apply only inside their system: `Rules.apply` matches on `ℓ` for `lem`, `linImpI`, and `linImpE` and returns `none` outside the bound system, independently of the result of `Rules.systemOk`. `Rules.systemOk` is the early diagnostic channel; `Rules.apply` is the enforcement point.
2. `Rules.apply_sound` holds: whenever an application succeeds and the premises are derivable in the shape `Rules.PremDerived` requires, the returned conclusion is derivable in the certificate's logical system under the step's assumption context. This is the design.md 8.4 soundness obligation at rule level.
3. `Γ` is never mutated or inspected by any rule: no helper receives the reusable context, and the reusable context of a certificate is unchanged by rule application.
4. Discharge is head-only: `impI`, `linImpI`, and `exE` remove exactly the innermost open assumption through the `(h, P) :: Δ` pattern, and `linImpE` consumes exactly the last binding of the premise context through `LCtx.discharge`. No rule removes an assumption from the middle of a context.
5. `Rules.lookupAssum` returns only propositions actually bound in the context, as proved by `Rules.lookupAssum_mem`; a successful assumption application therefore always yields a proposition declared by the certificate.
6. Every helper is total: malformed arity, malformed shape, and failed side conditions produce `none`; no helper panics and no helper uses partial accessors on its inputs.

## Integration Points

Depends on: `L0.Basic`. Exact items used: `RuleId`, `Term` with its constructors and with `Term.fv`, `Term.hasFree`, and `Term.subst`, `Name`, `Ctx`, `LCtx`, `LCtx.discharge`, `Subst`, `Deriv`, and `LogicId`.

Depended on by:

- `L0.Kernel`: `L0/Kernel.lean` imports `L0.Rules` and calls the registry from `Kernel.checkStep`. The three call sites, in execution order:

  ```lean
  Kernel.effectiveSubst    (r : RuleId) (π : Cert) (st : Step)  : List Subst
  Kernel.premisesAvailable (r : RuleId) (done : Kernel.Done) (st : Step) : Bool
  Rules.apply r premPairs sigma st.ctx st.assums π.logic st.concl : Option Term
  ```

  `Kernel.effectiveSubst` produces the `σ` argument: the certificate's substitution clauses for most rules, the assumption reference record for `assumption`, and the binder record recovered from the declared conclusion for `allI`. `Kernel.premisesAvailable` resolves premise identifiers before `premPairs` is built: for `assumption` the identifiers reference the step's own assumption context; otherwise they reference earlier validated steps. `Kernel.checkStep` also evaluates `Rules.systemOk r π.logic` before the application and accepts the step only when the reconstructed conclusion equals the declared conclusion.
- `L0.Soundness` (designated consumer; no module file exists at 0.1): `Rules.apply_sound` and `Rules.PremDerived` are the lifting targets for the kernel-level soundness theorem cited as `Kernel.Check_sound` in the evidence header of `L0/Kernel.lean`.
- `L0.Tests` (designated consumer; no module file exists at 0.1): every rule is exercised by the compile-checked `example` proofs at the end of `L0/Rules.lean` and by `L0/Smoke.lean`; a dedicated test module would consume the same surface.

## Known Limitations

- Discharge is head-only by design. The stack discipline of design.md 5.2 requires that a discharged hypothesis be the innermost open assumption; a derivation that must discharge an outer hypothesis while inner ones remain open must reorder its steps instead. The checker cannot accept out-of-order discharge.
- The substitution discipline is first-entry: `applyAssumption`, `applyAllI`, `applyAllE`, `applyExI`, and `applyLinImpE` require the substitution list to carry exactly one entry and reject longer lists rather than consuming entries in order. A step therefore carries at most one effective substitution; reasoning that needs several successive substitutions must be split across steps.
- The linear elimination rule realizes resource consumption through `LCtx.discharge` on the derivability side and through the context equality `LCtx.discharge Δpre s.var = some Δ` on the application side. Consumption is not tracked beyond this single-antecedent rule; there is no multiplicity accounting for resources used more than once inside one step.
- All side-condition checks are decidable equality and membership decisions over propositions and contexts. There are no undecidable checks, and consequently no check that depends on semantic properties beyond structure and free-variable sets.
- `lem` and the linear rules are unreachable from constructive certificates by construction: `Rules.apply` fixes their systems, so a constructive certificate that names `excluded_middle` or a linear rule fails the application regardless of the declared premises.
- Equality is typed (design.md 3.4) but has no registered introduction or elimination rule at 0.1: the registry contains no `eqI` or `eqElim` entry, so equality can appear inside propositions but cannot be reasoned with through the registry.
- `Rules.apply` accepts the reusable context `Γ` for signature uniformity with the kernel but never inspects it; rule side conditions that would depend on `Γ` are out of scope at 0.1.
