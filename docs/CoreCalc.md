# CoreCalc

## Abstract

The algebraic core calculus and its verification kernel: calculus terms with typed binders, the deterministic typing judgment over explicit contexts, the declared reduction registry, fuel-bounded normalization, fuel-bounded definitional equality over normal forms (the kernel's conversion check, design.md 005 §6.1), the reduction-certificate kernel with the declared certificate metadata of the certificate calculus §17 (identity, target proposition, logic profile, context, dependencies), and the executable single-step type-preservation checker of §18. The module formalizes design.md L0-FOUNDATION-005. Inputs are the declared data described below; outputs are the deterministic checkers, classifications, and theorems listed, all total functions over Lean 4 core types.

## Formal Definitions

- `CalcTy` — `inductive CalcTy | cbase : Srt → CalcTy | cfun : CalcTy → CalcTy → CalcTy | cunit`: calculus types (base sorts shared with the foundation, function types, unit).
- `CalcTerm` — `inductive CalcTerm | cvar : String → CalcTerm | cunit | clit : Nat → CalcTerm | capp : CalcTerm → CalcTerm → CalcTerm | clam : String → CalcTy → CalcTerm → CalcTerm | clet : String → CalcTerm → CalcTerm → CalcTerm`: terms in which every binder carries its type; no inference.
- `cTypeOf (ctx : List (String × CalcTy)) : CalcTerm → Option CalcTy` — the deterministic typing judgment over an explicit context; a function, not an inferred relation.
- `CalcTerm.csubst (x : String) (v : CalcTerm) : CalcTerm → CalcTerm` — capture-avoiding substitution with conservative blocking under shadowing binders.
- `cRegistry : List (String × (CalcTerm → Option CalcTerm))` — the declared reduction registry (beta and letS at 0.1); the kernel trusts only steps that re-execute through it.
- `cStep (t : CalcTerm) : Option CalcTerm` — one reduction step through the registry: the first rule in declared order that applies determines the step.
- `cNormalize (fuel : Nat) (t : CalcTerm) : CalcTerm` — fuel-bounded normalization by repeated single steps.
- `cDefEq (fuel : Nat) (t u : CalcTerm) : Bool` — fuel-bounded definitional equality (§6.1): both terms normalize to the same normal form under the declared computation rules. This is the conversion relation the kernel uses for its final comparison; it is decided by the core computation rules, never by proof search. Under ALG-INV-08 (design.md 25), definitional and propositional equality remain distinct: a definitional-equality success proves no proposition, and a propositional proof never extends the conversion relation.
- `cDefEqFuel : Nat` — the kernel's declared definitional-equality fuel budget (64).
- `CalcCert` — `structure CalcCert where certId targetProp logicProfile contextId : String, dependencies : List String, input output : CalcTerm, steps : List String`: a reduction certificate with the declared metadata of the certificate calculus (§17) plus the claimed input, output, and recorded steps.
- `CalcVerdict` — `inductive CalcVerdict | valid | invalid`: the kernel verdict over a certificate.
- `kernelCheck (c : CalcCert) : CalcVerdict` — validates the declared metadata (§17: a certificate without an identity or a target proposition is rejected), validates every recorded step's rule name against the registry, re-executes each named rule, requires the input to typecheck, and compares the replayed result with the claimed output under fuel-bounded definitional equality.
- `cStepPreservesTy (ctx : List (String × CalcTy)) (t t' : CalcTerm) : Bool` — the executable single-step type-preservation checker of §18: a step from `t` to `t'` preserves typing exactly when both carry the same type under the context.

## Algorithm

`cTypeOf` is O(term * context); `cStep` is O(1) per step through the registry; `cNormalize` is O(fuel); `cDefEq` is O(fuel); `kernelCheck` replays O(steps) steps at O(1) each plus one typing pass and one fuel-bounded conversion. Determinism is proven for typing (`cTypeOf_unique`), for the step function (`cStep_det`), and for the kernel decision (`kernelCheck_det`).

## Invariants

1. Typing is deterministic: at most one type per term and context (`cTypeOf_unique`).
2. Beta reduction of a redex is substitution through the registry (`cStep_beta`).
3. The kernel check is deterministic (`kernelCheck_det`), accepts the canonical beta certificate (`kernelCheck_accepts_beta`), and rejects mismatched outputs (example-checked).
4. A certificate without an identity or a target proposition is rejected (§17 certificate-identity validation), even when the reduction checks out (example-checked on `certNoId`/`certNoProp`).
5. Beta-equivalent but syntactically distinct claimed input and output are kernel-accepted through the §6.1 definitional-equality conversion over normal forms (example-checked on `certBetaEq`); a definitional-equality success proves no proposition, and a propositional proof never extends the conversion relation (ALG-INV-08).
6. Single-step reduction preserves typing in the implemented fragment: the beta and letS cases are example-checked (`cStepPreservesTy`), and a step to a term of a different type does not preserve typing.
7. No unrestricted recursion enters the calculus: reduction only through the declared registry, bounded by fuel.

## Integration Points

Depends on: L0.Basic, L0.Diag. Depended on by: root module (L0.lean).

Cross-module API: `cTypeOf (ctx : List (String × CalcTy)) : CalcTerm → Option CalcTy`, `cStep (t : CalcTerm) : Option CalcTerm`, `cNormalize (fuel : Nat) (t : CalcTerm) : CalcTerm`, `cDefEq (fuel : Nat) (t u : CalcTerm) : Bool`, `kernelCheck (c : CalcCert) : CalcVerdict`, `cStepPreservesTy (ctx : List (String × CalcTy)) (t t' : CalcTerm) : Bool`, `cRuleOf (name : String) : Option (CalcTerm → Option CalcTerm)`.

## Known Limitations

- Only beta and let-substitution rules are registered at 0.1; the full rule set of the spec is additive.
- The general inductive subject-reduction proof requires the substitution lemma with capture-avoiding freshness side conditions (the conservative `csubst` blocks under shadowing binders precisely where naive substitution captures) and is deferred to the mechanized-metatheory milestone; the implemented fragment provides the executable single-step checker `cStepPreservesTy` with the beta and letS cases decided.
