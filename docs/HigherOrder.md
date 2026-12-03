# HigherOrder

## Abstract

The higher-order layer: higher-order types (base, arrow, predicate), typed lambda terms with capture-avoiding substitution, function declarations, the four lifted judgments, higher-order quantifiers with instantiation and beta reduction, extensionality as declared data, definitional equality with an explicit eta rule (with `eta = true` the comparison uses eta-normalized beta-normal forms; genuine eta reduction, not a no-op flag), the two semantics profiles with their mechanical claim rule and explicit principle governance over classical reasoning, function extensionality, and choice, and the logical-isolation bridge gate. The module formalizes design.md L0-FOUNDATION-002 2.1-2.9. Inputs are the declared data described below; outputs are the deterministic checkers, classifications, and theorems listed, all total functions over Lean 4 core types.

## Formal Definitions

```lean
inductive HoTy where
  | hoBase : Srt -> HoTy
  | arrow  : HoTy -> HoTy -> HoTy
  | predTy : Srt -> HoTy

inductive HoTerm where
  | hvar : String -> HoTy -> HoTerm
  | hlit : Lit -> HoTerm
  | hcon : String -> HoTy -> HoTerm
  | happ : HoTerm -> HoTerm -> HoTerm
  | hlam : String -> HoTy -> HoTerm -> HoTerm
  | heq  : HoTerm -> HoTerm -> HoTerm
  | hall : String -> HoTy -> HoTerm -> HoTerm
  | hex  : String -> HoTy -> HoTerm -> HoTerm

def HoTerm.subst (x : String) (v : HoTerm) : HoTerm -> HoTerm

def HoTerm.betaStep : HoTerm -> Option HoTerm

def HoTerm.etaStep : HoTerm -> Option HoTerm

def HoTerm.betaNorm (fuel : Nat) (t : HoTerm) : HoTerm

def HoTerm.etaNorm (fuel : Nat) (t : HoTerm) : HoTerm

structure FunDecl where
  name : String
  ty : HoTy
  params : List (String × HoTy)
  body : Option HoTerm

def Ho.typeOf (env : HoEnv) (ctx : List (String × HoTy)) : HoTerm -> Option HoTy

def Ho.isProp (env : HoEnv) (ctx : List (String × HoTy)) : HoTerm -> Bool

structure ProofJudg where
  system : LogicId
  ctx : List (String × HoTy)
  target : HoTerm

structure HoProfile where
  name : String
  semantics : Semantics
  classical : Bool
  extensionality : Bool
  choice : Bool

def Ho.henkinProfile : HoProfile

def Ho.fullProfile : HoProfile

def HoProfile.profileAllows (p : HoProfile) (pr : ProfilePrinciple) : Bool

def Ho.defEq (eta : Bool) (t t' : HoTerm) : Bool

structure Bridge where
  name : String
  fromSys : LogicId
  toSys : LogicId
  certificate : String

def Ho.crossGate (bridges : List Bridge) (fromSys toSys : LogicId) : Except CrossRej Unit
```

- `HoTy`: base sorts, function arrows, or predicate types over a base sort; predicate types are first-class so predicates may be quantified over. `HoTy.formOk` is total (types are well formed by construction).
- `HoTerm`: typed terms; every binder carries its type, nothing is inferred. Free variables are `HoTerm.fv : HoTerm -> List (String × HoTy)`.
- `HoTerm.subst`: capture-avoiding substitution with conservative blocking; occurrences of `x` under a binder of the same name stay untouched, and nothing is renamed into scope.
- `HoTerm.betaStep`: one beta step at the leftmost-outermost redex; `none` when the term is in beta normal form under this strategy.
- `HoTerm.etaStep`: one eta step at the leftmost-outermost redex (2.7); `fun x => f x` with `x` not free in `f` reduces to `f`, and the step descends into applications, equalities, and quantifier bodies; `none` when in eta normal form.
- `HoTerm.betaNorm` / `HoTerm.etaNorm`: fuel-bounded normalization; fuel `0` returns the term unchanged.
- `FunDecl`: a declared function with type, typed parameter list, and optional body; defined exactly when `body` is `some` (`FunDecl.defined`), and a defined body mentions only declared parameters (`FunDecl.paramsMatch`).
- `Ho.typeOf` / `Ho.isProp`: judgments two and three of 2.5, mutually recursive and deterministic over an explicit variable context (later entries shadow earlier ones); range `Option HoTy` and `Bool` respectively. The logical system of a proposition is carried explicitly by its proof judgment, never inferred.
- `ProofJudg`: judgment four of 2.5, metadata level: system, typed context, and target proposition; step checking stays with the L0 kernel (design.md 8.2).
- `HoProfile`: a declared profile; the `classical`, `extensionality`, and `choice` fields are explicit data for the three governed principles (2.8, INV-15). `Semantics` is `syntactic`, `henkin`, or `full`.
- `Ho.henkinProfile`: the exact profile declaration of design.md 2.8: classical reasoning and extensionality explicitly enabled, choice explicitly disabled.
- `Ho.fullProfile`: the full-semantics profile; every principle default-off, and full-semantics claims are never mechanically accepted.
- `HoProfile.profileAllows`: principle admission per profile; nothing is implicitly available and no source declaration silently activates a principle (2.7-2.8, INV-15).
- `Ho.defEq`: definitional equality of 2.7; domain is the eta flag plus two terms, range Bool. With `eta = true` the beta-normal forms are additionally eta-normalized before comparison, so `fun x => f x` (`x` not free in `f`) and `f` are definitionally equal; with `eta = false` the comparison is plain beta-normal equality and the eta redex is left alone.
- `Bridge` / `Ho.crossGate`: a named, declared translation between two distinct systems whose proof obligation is carried by a certificate reference; the gate returns acceptance or a named `CrossRej` rejection (`noBridge`, `malformedBridge`), never silent allowance.

## Algorithm

`HoTerm.subst` recurses structurally over terms; `betaStep` applies the leftmost-outermost beta redex; `etaStep` reduces `fun x => f x` to `f` when `x` does not occur free in `f`; `betaNorm` and `etaNorm` apply their step until `none` or fuel exhaustion (`Ho.defEq` uses fuel 8: `betaNorm 8` on both sides, then `etaNorm 8` on the beta-normal forms iff `eta` is true). `Ho.typeOf` and `Ho.isProp` are mutually recursive deterministic functions over an explicit context. `Instantiation` (`HoTerm.instantiate`) substitutes a closed witness into a quantifier body and rejects witnesses with free variables. Substitution and `fv` are O(size of term); typing is O(term * context); beta and eta normalization are O(fuel * size of term); `defEq` is two normalizations plus a comparison; profile and bridge checks are O(number of declared entries).

## Invariants

1. Substitution under a binder of the same name is blocked (`HoTerm.subst_blocked`).
2. Typing is deterministic (`Ho.type_unique`).
3. Full-semantics claims are never mechanically accepted (`Ho.claim_henkin_only`).
4. No cross-system move without a declared bridge (`Ho.unbridged_cross_false`).
5. The no-capture contract: substitution never renames into scope.
6. The eta flag is a genuine rule: with `eta = true`, `fun x => f x` and `f` are definitionally equal when `x` is not free in `f`; with `eta = false` the same pair is not equal, and distinct applications stay distinct under either setting (module examples).
7. Principle governance (INV-15): every principle must be explicitly enabled by the selected profile; the Henkin profile enables classical reasoning and extensionality and disables choice; the full-semantics profile enables no principle (`Ho.fullProfile_allows_nothing`); choice is disabled unless explicitly enabled.

## Integration Points

Depends on: L0.Basic (shared foundation types `Srt`, `Lit`, `LogicId`; `litSort : Lit -> Srt` is defined here over L0.Basic literals). Depended on by: root module L0.lean.

Exact boundary signatures:

- `def Ho.defEq (eta : Bool) (t t' : HoTerm) : Bool` — definitional equality with the declared eta rule.
- `def Ho.claimOf (c : SemClaim) : Option Semantics` — the mechanical claim rule of 2.8; `none` for full-semantics claims.
- `def HoProfile.profileAllows (p : HoProfile) (pr : ProfilePrinciple) : Bool` — principle admission gate (INV-15).
- `def Ho.crossGate (bridges : List Bridge) (fromSys toSys : LogicId) : Except CrossRej Unit` — the logical-isolation crossing gate (2.9).

## Known Limitations

- Profiles are declarative data plus a claim rule; no Henkin model construction or completeness proof is attempted.
- Substitution uses conservative blocking (no alpha-renaming); blocked occurrences stay unsubstituted.
- Step-level proof checking stays with L0.Kernel (design.md 8.2); the proof judgment here is metadata-level.
- Normalization is fuel-bounded (`defEq` compares at fuel 8); terms needing deeper normalization compare unequal.
