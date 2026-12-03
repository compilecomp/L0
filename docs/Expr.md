# Expr

## Abstract

The symbolic expression and transformation layer: symbolic terms with arity checking, exact literal arithmetic with deterministic normalization, exact rational arithmetic on normalized fractions, declared rewrite rules with fuel-bounded application, computation certificates with an independent replay verifier that checks every recorded step, equation systems with witness-based status, and the resource-cost records every executable operation returns. The module formalizes design.md L0-FOUNDATION-004 10-17. Inputs are the declared data described below; outputs are the deterministic checkers, classifications, and theorems listed, all total functions over Lean 4 core types.

## Formal Definitions

- `SymTerm` — `inductive SymTerm | slit : Int → SymTerm | svar : String → SymTerm | sapp : String → List SymTerm → SymTerm`: symbolic terms; `SymTerm.eq' : SymTerm → SymTerm → Bool` is the structural equality (the BEq instance), and `SymTerm.size : SymTerm → Nat` counts nodes.
- `SymTerm.arityOk (sig : AlgSig) : SymTerm → Bool` — every application's symbol must be declared in the signature with exactly the given argument count; literals and variables are always well formed. `SymTerm.arityError (sig : AlgSig) : SymTerm → Option String` names the first offending symbol.
- `Rat` — `structure Rat where num : Int, den : Nat`: an exact rational as an integer numerator over a natural denominator (design.md 004 16.3); `Rat.normalized (r : Rat) : Bool` requires a positive denominator and gcd(|num|, den) = 1.
- `Rat.norm (num : Int) (den : Nat) : Rat` — normalization by dividing out the gcd; an ill-formed request (zero denominator) normalizes to zero over one (total-function policy: no panics, no partiality). `Rat.of (num : Int) (den : Nat) : Rat` is the smart constructor that keeps every produced value normalized.
- `Rat.add (a b : Rat) : Rat` / `Rat.mul (a b : Rat) : Rat` / `Rat.sub (a b : Rat) : Rat` — arithmetic on representatives with renormalization of the result.
- `addNorm : SymTerm → SymTerm` — exact computation of `add` over two integer literals; all other terms unchanged.
- `RewriteRule` — `structure RewriteRule where name patternDesc replacementDesc : String, preserves : List String, costClass : Nat`: a rule declares what it changes and what it preserves; nothing is inferred.
- `RewriteStep` — `structure RewriteStep where ruleName position : String, before after : SymTerm`: one recorded rule application with its position description and the term before/after.
- `applyRule (registry : List (RewriteRule × (SymTerm → SymTerm))) (ruleName : String) (t : SymTerm) : Option SymTerm` — a registered rule's root behavior; an unknown rule does nothing.
- `rewriteLoop (registry : List (RewriteRule × (SymTerm → SymTerm))) (fuel : Nat) (t : SymTerm) : SymTerm × Nat` — fuel-bounded leftmost-outermost rewriting with a first-match registry; never loops.
- `ComputationCert` — `structure ComputationCert where input output : SymTerm, steps : List RewriteStep, claimedProperties : List String`: the computation certificate; verification replays the sequence.
- `ReplayVerdict` — `inductive ReplayVerdict | accepted | rejectedStep | rejectedOutput`: the replay verdict of the independent verifier.
- `verifyCert (registry : List (RewriteRule × (SymTerm → SymTerm))) (c : ComputationCert) : ReplayVerdict` — the independent verifier (design.md 004 15.6): every recorded step must check completely before the current term advances — the step's `before` equals the current term, the position is in range for the module's model, the rule is registered, the step's `after` equals the actual rule result, and the certificate's claimed properties are covered by the rule's declared `preserves` list — and the final term must equal the declared output. A forged or inconsistent step is never accepted.
- `EqSystem` — `structure EqSystem where name : String, equations : List (SymTerm × SymTerm)`; `SatStatus` — `inductive SatStatus | satisfiedByWitness | refutedByWitness | undecidableByThisEngine`; `checkSystem (s : EqSystem) : SatStatus` decides ground literal equations exactly and reports the witness-based status.
- `OpCost` — `structure OpCost where nodes ruleApps fuelUsed : Nat`: the cost record every executable operation returns; `costOf (t : SymTerm) (res : SymTerm × Nat) (fuel : Nat) : OpCost` accounts the run.

## Algorithm

Arity checking is O(size of term); `addNorm` is O(1); `applyRule` is O(registry); `rewriteLoop` is fuel-bounded and deterministic for fixed fuel and registry; `verifyCert` replays O(steps * term size); `Rat.norm` is O(gcd); `evalNode` is O(size of subterm); cost accounting follows the fuel bound.

## Invariants

1. Rewriting with fixed fuel and registry is deterministic (rewriteLoop_det).
2. The certificate verifier accepts a recorded sequence iff the full replay succeeds — before-term consistency, in-range position, registered rule, after-term equal to the actual rule result, and claimed properties covered by the rule's preserves list — and the final term equals the declared output (verifyCert; acceptance and all rejection modes example-checked, including forged after-terms, mismatched before-terms, out-of-range positions, uncovered claimed properties, unknown rule names, and output mismatches).
3. Fuel accounting: applications never exceed the given fuel (costOf_fuel_bound).
4. Normalization is idempotent on its redex (addNorm_lit_idem) and stable on unchanged terms (addNorm_stable).
5. Rational results stay normalized: denominator positive and coprime to the numerator magnitude after every operation (Rat.normalized, example-checked on sums, products, and differences; Rat.norm_den_pos).
6. Ill-formed rational requests normalize to zero over one instead of failing (Rat.of 1 0 = Rat.of 0 1, example-checked); negative numerators keep the sign on the numerator.

## Integration Points

Depends on: L0.Basic, L0.Diag, L0.Algebra. It consumes `AlgSig` (with `OpSym` records) from L0.Algebra as the arity-checking data: `SymTerm.arityOk (sig : AlgSig) : SymTerm → Bool` and `SymTerm.arityError (sig : AlgSig) : SymTerm → Option String`. Depended on by: root module (L0.lean).

## Known Limitations

- Rewrite semantics is leftmost-outermost with a first-match registry; the rule bodies are function references, not pattern-matching over term syntax.
- The verifier replays recorded steps and checks each one against the registry, but does not itself prove the declared preserved-properties; those claims remain obligation data.
