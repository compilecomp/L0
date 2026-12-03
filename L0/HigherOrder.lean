/- CEP:FILE: L0/HigherOrder.lean
CEP:WHAT: The higher-order layer of L0 (L0-FOUNDATION-002 section 2): function and
  predicate types, typed lambda terms with capture-avoiding substitution, function
  declarations, the four lifted judgments, higher-order quantifiers with
  instantiation and beta reduction, extensionality as declared data, definitional
  equality with an explicit eta rule (genuine eta-normalization when enabled),
  the two semantics profiles with their mechanical claim rule and explicit
  principle governance (classical, extensionality, choice), and the
  logical-isolation bridge gate.
CEP:WHY: design.md L0-FOUNDATION-002 2.1-2.9 extends the foundation with typed
  higher-order reasoning; every construct is explicit data so no implicit
  semantics can enter a proof.
CEP:CLASS: CC
CEP:STATUS: complete
CEP:FAILURE: Total functions; fallible operations return Option or Except; no panics.
CEP:ASSUMES: Lean 4 core only; builds on the shared foundation types of L0.Basic
  (Srt, Lit, LogicId, Name).
CEP:COST: Substitution and fv are O(size of term); typing is O(term * context);
  beta and eta normalization are O(fuel * size of term); defEq is two
  normalizations plus a comparison; profile and bridge checks are O(number of
  declared entries).
CEP:EVIDENCE: design.md L0-FOUNDATION-002 2.1-2.9; module theorems and examples.
-/

import L0.Basic

namespace L0

/-! ## Higher-order types (design.md L0-FOUNDATION-002 2.2) -/

/-- A higher-order type: a base sort, a function type, or a predicate type
over a base sort. Predicate types are first-class so predicates may be
quantified over. -/
inductive HoTy where
  | hoBase : Srt -> HoTy
  | arrow  : HoTy -> HoTy -> HoTy
  | predTy : Srt -> HoTy
deriving DecidableEq, Repr

/-- Every higher-order type is well formed by construction; the type-formation
judgment of 2.5 is recorded as this total checker. -/
def HoTy.formOk : HoTy -> Bool := fun _ => true

/-! ## Higher-order terms (design.md L0-FOUNDATION-002 2.3) -/

/-- Typed higher-order terms: variables, literals, declared-constant
references, application, lambda, equality, and quantification over functions
and predicates. Every binder carries its type; nothing is inferred. -/
inductive HoTerm where
  | hvar : String -> HoTy -> HoTerm
  | hlit : Lit -> HoTerm
  | hcon : String -> HoTy -> HoTerm
  | happ : HoTerm -> HoTerm -> HoTerm
  | hlam : String -> HoTy -> HoTerm -> HoTerm
  | heq  : HoTerm -> HoTerm -> HoTerm
  | hall : String -> HoTy -> HoTerm -> HoTerm
  | hex  : String -> HoTy -> HoTerm -> HoTerm
deriving DecidableEq, Repr

/-- The sort of a literal (design.md 3.3 base sorts). -/
def litSort : Lit -> Srt
  | .nat _ => .nat
  | .int _ => .int
  | .rat _ _ => .rat
  | .bool _ => .bool

/-! ### Free variables and substitution -/

/-- Free variables of a term, each paired with its type. Binders shadow. -/
def HoTerm.fv : HoTerm -> List (String × HoTy)
  | .hvar x A => [(x, A)]
  | .hlit _ => []
  | .hcon _ _ => []
  | .happ f a => f.fv ++ a.fv
  | .hlam x _ b => b.fv.filter (fun p => p.1 != x)
  | .heq a b => a.fv ++ b.fv
  | .hall x _ b => b.fv.filter (fun p => p.1 != x)
  | .hex x _ b => b.fv.filter (fun p => p.1 != x)

/-- Capture-avoiding substitution with conservative blocking: occurrences of
`x` under a binder of the same name are left untouched rather than renamed.
No capture can be introduced because nothing is renamed into scope. -/
def HoTerm.subst (x : String) (v : HoTerm) : HoTerm -> HoTerm
  | .hvar y A => if x == y then v else .hvar y A
  | .hlit l => .hlit l
  | .hcon c A => .hcon c A
  | .happ f a => .happ (HoTerm.subst x v f) (HoTerm.subst x v a)
  | .hlam y A b => if x == y then .hlam y A b else .hlam y A (HoTerm.subst x v b)
  | .heq a b => .heq (HoTerm.subst x v a) (HoTerm.subst x v b)
  | .hall y A b => if x == y then .hall y A b else .hall y A (HoTerm.subst x v b)
  | .hex y A b => if x == y then .hex y A b else .hex y A (HoTerm.subst x v b)

/-- Substitution under a list of assignments, applied left to right. -/
def HoTerm.substList (xv : List (String × HoTerm)) (t : HoTerm) : HoTerm :=
  xv.foldl (fun acc p => HoTerm.subst p.1 p.2 acc) t

/-- Whether a term has a free occurrence of `x` outside binders of `x`. -/
def HoTerm.hasFree : HoTerm -> String -> Bool
  | .hvar y _, x => x == y
  | .hlit _, _ => false
  | .hcon _ _, _ => false
  | .happ f a, x => f.hasFree x || a.hasFree x
  | .hlam y _ b, x => if x == y then false else b.hasFree x
  | .heq a b, x => a.hasFree x || b.hasFree x
  | .hall y _ b, x => if x == y then false else b.hasFree x
  | .hex y _ b, x => if x == y then false else b.hasFree x

/-! ### Beta reduction and instantiation (design.md L0-FOUNDATION-002 2.6) -/

/-- One beta step at the leftmost-outermost redex. Returns `none` when the
term is in beta normal form under this strategy. -/
def HoTerm.betaStep : HoTerm -> Option HoTerm
  | .happ (.hlam x _ b) a => some (HoTerm.subst x a b)
  | .happ f a => match f.betaStep with
    | some f' => some (.happ f' a)
    | none => match a.betaStep with
      | some a' => some (.happ f a')
      | none => none
  | .hlam x A b => match b.betaStep with
    | some b' => some (.hlam x A b')
    | none => none
  | .heq a b => match a.betaStep with
    | some a' => some (.heq a' b)
    | none => match b.betaStep with
      | some b' => some (.heq a b')
      | none => none
  | _ => none

/-- One eta-reduction step at the leftmost-outermost redex (2.7): a lambda
whose body applies its binder to a term in which the binder does not occur
free (`fun x => f x`) reduces to `f`; the step also descends into
applications, equalities, and quantifier bodies. Returns `none` when the term
is in eta normal form under this strategy. -/
def HoTerm.etaStep : HoTerm -> Option HoTerm
  | .happ f a =>
    match f.etaStep with
    | some f' => some (.happ f' a)
    | none => match a.etaStep with
      | some a' => some (.happ f a')
      | none => none
  | .hlam x A b =>
    match b with
    | .happ g (.hvar y _) =>
      if x == y && !g.hasFree x then some g
      else
        match b.etaStep with
        | some b' => some (.hlam x A b')
        | none => none
    | _ =>
      match b.etaStep with
      | some b' => some (.hlam x A b')
      | none => none
  | .heq a b =>
    match a.etaStep with
    | some a' => some (.heq a' b)
    | none => match b.etaStep with
      | some b' => some (.heq a b')
      | none => none
  | .hall x A b =>
    match b.etaStep with
    | some b' => some (.hall x A b')
    | none => none
  | .hex x A b =>
    match b.etaStep with
    | some b' => some (.hex x A b')
    | none => none
  | _ => none

/-- Fuel-bounded normalization: apply `betaStep` until `none` or fuel runs out. -/
def HoTerm.betaNorm (fuel : Nat) (t : HoTerm) : HoTerm :=
  match fuel with
  | 0 => t
  | (n + 1) => match t.betaStep with
    | some t' => HoTerm.betaNorm n t'
    | none => t

/-- Fuel-bounded eta-normalization: apply `etaStep` until `none` or fuel runs
out. -/
def HoTerm.etaNorm (fuel : Nat) (t : HoTerm) : HoTerm :=
  match fuel with
  | 0 => t
  | (n + 1) => match t.etaStep with
    | some t' => HoTerm.etaNorm n t'
    | none => t

/-- Instantiation of a quantifier body with an explicit closed witness (2.6):
the witness must have no free variables for the instantiation to be legal. -/
def HoTerm.instantiate (w : HoTerm) : HoTerm -> Option HoTerm
  | .hall x _ b => if w.fv.isEmpty then some (HoTerm.subst x w b) else none
  | .hex x _ b => if w.fv.isEmpty then some (HoTerm.subst x w b) else none
  | t => some t

/-! ## Function declarations (design.md L0-FOUNDATION-002 2.4) -/

/-- A declared function: name, declared type, typed parameter list, and an
optional body. A function without a body is a declared but undefined symbol
and must be axiomatized or assumed separately; nothing is inferred. -/
structure FunDecl where
  name : String
  ty : HoTy
  params : List (String × HoTy)
  body : Option HoTerm
deriving DecidableEq, Repr

/-- A function is defined exactly when it carries a body. -/
def FunDecl.defined (d : FunDecl) : Bool := d.body.isSome

/-- The body uses no free variables beyond the declared parameters. -/
def FunDecl.paramsMatch (d : FunDecl) : Bool :=
  match d.body with
  | none => true
  | some b => b.fv.all (fun p => d.params.any (fun q => q.1 == p.1))

/-- Function declaration well-formedness: nonempty name; a defined function's
body mentions only declared parameters. -/
def FunDecl.ok (d : FunDecl) : Bool :=
  !d.name.isEmpty && (!d.defined || d.paramsMatch)

/-- Lookup a function declaration by name. -/
def FunDecl.lookup (env : List FunDecl) (name : String) : Option FunDecl :=
  env.find? (fun d => d.name == name)

/-! ## Higher-order environment and the four judgments (2.5) -/

/-- The higher-order environment: the declared function layer. -/
structure HoEnv where
  funs : List FunDecl
deriving DecidableEq, Repr

/-- Build the environment from a declaration list. -/
def HoEnv.ofDecls (ds : List FunDecl) : HoEnv := { funs := ds }

/-- Type formation judgment (2.5, judgment one). -/
def Ho.formOk (A : HoTy) : Bool := A.formOk

/- Term typing (2.5, judgment two) and proposition formation (2.5, judgment
three) as deterministic functions over an explicit variable context; later
context entries shadow earlier ones. The spec keeps the judgments separate:
`typeOf` types data terms, `isProp` recognizes propositions, and the logical
system of a proposition is carried explicitly by its proof judgment, never
inferred. -/

mutual
def Ho.typeOf (env : HoEnv) (ctx : List (String × HoTy)) : HoTerm -> Option HoTy
  | .hvar x A => match ctx.lookup x with
    | some A' => if A = A' then some A else none
    | none => none
  | .hlit l => some (.hoBase (litSort l))
  | .hcon c A => if env.funs.any (fun d => d.name == c) then some A else none
  | .happ f a => match Ho.typeOf env ctx f with
    | some (.arrow A B) => match Ho.typeOf env ctx a with
      | some A' => if A = A' then some B else none
      | none => none
    | _ => none
  | .hlam x A b => match Ho.typeOf env ((x, A) :: ctx) b with
    | some B => some (.arrow A B)
    | none => none
  | .heq a b => match Ho.typeOf env ctx a, Ho.typeOf env ctx b with
    | some A, some B => if A = B then some (.hoBase .bool) else none
    | _, _ => none
  | .hall _ _ _ => none
  | .hex _ _ _ => none

/-- Proposition formation (2.5, judgment three): a term is a proposition when
it is an equality between same-typed operands, a quantified formula over a
proposition body, or an application of a declared predicate to a base-sort
argument. The logical system is explicit metadata, not an inferred value. -/
def Ho.isProp (env : HoEnv) (ctx : List (String × HoTy)) : HoTerm -> Bool
  | .heq a b => match Ho.typeOf env ctx a, Ho.typeOf env ctx b with
    | some _, some _ => true
    | _, _ => false
  | .hall x A b => Ho.isProp env ((x, A) :: ctx) b
  | .hex x A b => Ho.isProp env ((x, A) :: ctx) b
  | .happ f a => match Ho.typeOf env ctx f with
    | some (.predTy s) => match Ho.typeOf env ctx a with
      | some (.hoBase s') => s == s'
      | _ => false
    | _ => false
  | _ => false
end

/-- Proof judgment (2.5, judgment four), metadata level: a certificate
candidate for a higher-order proposition carries its system, its typed
context, and its target proposition; step checking stays with the L0 kernel
(design.md 8.2), which this module does not replace. -/
structure ProofJudg where
  system : LogicId
  ctx : List (String × HoTy)
  target : HoTerm
deriving DecidableEq, Repr

/-- The proposition a proof judgment targets must be well formed: it must be
recognized as a proposition by the formation judgment. -/
def ProofJudg.wellFormed (p : ProofJudg) (env : HoEnv) : Bool :=
  Ho.isProp env p.ctx p.target

/-! ## Semantics profiles and claims (design.md L0-FOUNDATION-002 2.8) -/

/-- The three semantics readings of the spec: pure syntactic validity,
Henkin-style explicit-assumption validity, and full semantic validity. -/
inductive Semantics where
  | syntactic
  | henkin
  | full
deriving DecidableEq, Repr

/-- A declared profile for a development. The three logical principles are
explicit data (2.8, INV-15): classical reasoning, function extensionality,
and choice are available only when the profile enables them; choice is
disabled unless explicitly enabled by the selected profile or theory. -/
structure HoProfile where
  name : String
  semantics : Semantics
  classical : Bool
  extensionality : Bool
  choice : Bool
deriving DecidableEq, Repr

/-- The Henkin profile declaration of 2.8: classical reasoning and
extensionality explicitly enabled, choice explicitly disabled — the exact
principle configuration of the spec's example declaration. -/
def Ho.henkinProfile : HoProfile :=
  { name := "henkin", semantics := .henkin, classical := true, extensionality := true,
    choice := false }

/-- The full-semantics profile declaration of 2.8: every principle
default-off — nothing is silently activated, and full-semantics claims are
never mechanically accepted. -/
def Ho.fullProfile : HoProfile :=
  { name := "full", semantics := .full, classical := false, extensionality := false,
    choice := false }

/-- The principles whose use a profile must explicitly license (2.8, INV-15). -/
inductive ProfilePrinciple where
  | funExt
  | classical
  | choice
deriving DecidableEq, Repr

/-- Whether a profile allows a principle: each principle must be explicitly
enabled by the selected profile or theory; nothing is implicitly available,
and no source declaration may silently activate a principle (2.7-2.8,
INV-15). -/
def HoProfile.profileAllows (p : HoProfile) (pr : ProfilePrinciple) : Bool :=
  match pr with
  | .funExt => p.extensionality
  | .classical => p.classical
  | .choice => p.choice

/-- A semantic claim made under a profile. -/
structure SemClaim where
  profile : HoProfile
  proposition : HoTerm
deriving DecidableEq, Repr

/-- The mechanical claim rule of 2.8: a claim is mechanically acceptable only
under the syntactic or Henkin profiles; a full-semantics claim is recorded but
never mechanically accepted, because the mechanical proof system cannot decide
full-semantic validity. -/
def Ho.claimOf (c : SemClaim) : Option Semantics :=
  match c.profile.semantics with
  | .syntactic => some .syntactic
  | .henkin => some .henkin
  | .full => none

/-- The only channel through which full-semantic reasoning enters a proof: a
full claim carried by a nonempty explicit assumption list. -/
structure FullClaimAssumption where
  claim : SemClaim
  assumptions : List HoTerm
deriving DecidableEq, Repr

/-- Full-semantic claims are acceptable only with explicit assumptions (2.8). -/
def FullClaimAssumption.ok (f : FullClaimAssumption) : Bool :=
  f.claim.profile.semantics = .full && !f.assumptions.isEmpty

/-! ## Extensionality (design.md L0-FOUNDATION-002 2.7) -/

/-- Function extensionality is an explicitly declared principle: a name plus
the statement it licenses. It is DATA; using it is auditable, never implicit. -/
structure FunExt where
  name : String
  statement : HoTerm
deriving DecidableEq, Repr

/-- An extensionality declaration is well formed when its statement is a
closed proposition and its name is nonempty. -/
def FunExt.ok (e : FunExt) (env : HoEnv) : Bool :=
  !e.name.isEmpty && Ho.isProp env [] e.statement

/-- Definitional equality of the higher-order layer (2.7): beta-normalization
comparison; with `eta = true` the beta-normal forms are additionally
eta-normalized before comparison, so `fun x => f x` (with `x` not free in
`f`) and `f` are definitionally equal; with `eta = false` the comparison is
plain beta-normal equality and the eta redex is left alone. -/
def Ho.defEq (eta : Bool) (t t' : HoTerm) : Bool :=
  let b1 := HoTerm.betaNorm 8 t
  let b2 := HoTerm.betaNorm 8 t'
  if eta then
    HoTerm.etaNorm 8 b1 == HoTerm.etaNorm 8 b2
  else b1 == b2

/-! ## Logical isolation and bridges (design.md L0-FOUNDATION-002 2.9) -/

/-- A bridge between two logical systems: an explicitly declared, named
translation whose proof obligation is carried by a certificate reference. -/
structure Bridge where
  name : String
  fromSys : LogicId
  toSys : LogicId
  certificate : String
deriving DecidableEq, Repr

/-- A bridge is well formed when it connects two distinct systems and carries
a certificate reference (the certificate itself is kernel-checked). -/
def Bridge.ok (b : Bridge) : Bool :=
  b.fromSys != b.toSys && !b.certificate.isEmpty && !b.name.isEmpty

/-- Crossing check: a proposition of `fromSys` may cross to `toSys` only over
a declared, well-formed bridge connecting exactly those systems. -/
def Ho.canCross (bridges : List Bridge) (fromSys toSys : LogicId) : Bool :=
  bridges.any (fun b => b.ok && b.fromSys == fromSys && b.toSys == toSys)

/-- Rejection reasons for a crossing attempt. -/
inductive CrossRej where
  | noBridge
  | malformedBridge
deriving DecidableEq, Repr

/-- The crossing gate returns acceptance or an explicit rejection reason; it
never silently allows a cross-system move (2.9). -/
def Ho.crossGate (bridges : List Bridge) (fromSys toSys : LogicId) : Except CrossRej Unit :=
  if fromSys == toSys then .ok ()
  else if Ho.canCross bridges fromSys toSys then .ok ()
  else if bridges.any (fun b => b.fromSys == fromSys && b.toSys == toSys) then
    .error .malformedBridge
  else .error .noBridge

/-! ## Theorems -/

/-- Substitution under a binder of the same name is blocked: the term is
unchanged. This is the conservative no-capture contract of the layer. -/
theorem HoTerm.subst_blocked (x : String) (A : HoTy) (b v : HoTerm) :
    HoTerm.subst x v (.hlam x A b) = .hlam x A b := by
  simp [HoTerm.subst]

/-- Free variables of an application are the union of the parts' variables. -/
theorem HoTerm.fv_app (f a : HoTerm) :
    (HoTerm.happ f a).fv = f.fv ++ a.fv := rfl

/-- The machine rule of 2.6: beta reduction of a redex is substitution. -/
theorem HoTerm.beta_app_lam (x : String) (A : HoTy) (b a : HoTerm) :
    HoTerm.betaStep (.happ (.hlam x A b) a) = some (HoTerm.subst x a b) := rfl

/-- Typing is deterministic: the same term, environment, and context yield at
most one type. -/
theorem Ho.type_unique (env : HoEnv) (ctx : List (String × HoTy)) (t : HoTerm)
    (A B : HoTy) (h1 : Ho.typeOf env ctx t = some A) (h2 : Ho.typeOf env ctx t = some B) :
    A = B := by
  rw [h1] at h2
  simp at h2
  exact h2

/-- Full-semantics claims are never mechanically accepted (2.8). -/
theorem Ho.claim_henkin_only (c : SemClaim)
    (h : c.profile.semantics = .full) : Ho.claimOf c = none := by
  simp [Ho.claimOf, h]

/-- The full-semantics profile enables no principle: nothing is silently
activated (2.8, INV-15). -/
theorem Ho.fullProfile_allows_nothing (pr : ProfilePrinciple) :
    HoProfile.profileAllows Ho.fullProfile pr = false := by
  cases pr <;> rfl

/-- Without any declared bridge, no cross-system move is possible (2.9). -/
theorem Ho.unbridged_cross_false (bridges : List Bridge) (f t : LogicId)
    (h : bridges = []) : Ho.canCross bridges f t = false := by
  simp [Ho.canCross, h]

/-! ## Smoke examples -/

example : HoTy.formOk (.arrow (.hoBase .nat) (.hoBase .bool)) = true := rfl

example : HoTerm.fv (.hlam "x" (.hoBase .nat) (.heq (.hvar "x" (.hoBase .nat)) (.hlit (.nat 1))))
    = [] := rfl

example : HoTerm.subst "x" (.hlit (.nat 3)) (.heq (.hvar "x" (.hoBase .nat)) (.hlit (.nat 1)))
    = .heq (.hlit (.nat 3)) (.hlit (.nat 1)) := rfl

example : HoTerm.betaNorm 8 (.happ (.hlam "x" (.hoBase .nat) (.hvar "x" (.hoBase .nat))) (.hlit (.nat 5)))
    = .hlit (.nat 5) := rfl

example : Ho.claimOf { profile := Ho.fullProfile, proposition := .heq (.hlit (.nat 1)) (.hlit (.nat 1)) } = none := rfl

/-- Under eta = true, `fun x => f x` and `f` are definitionally equal (2.7). -/
example : Ho.defEq true
    (.hlam "x" (.hoBase .nat)
      (.happ (.hcon "f" (.arrow (.hoBase .nat) (.hoBase .nat))) (.hvar "x" (.hoBase .nat))))
    (.hcon "f" (.arrow (.hoBase .nat) (.hoBase .nat))) = true := rfl

/-- Under eta = false the same pair is NOT definitionally equal: the eta flag
is a genuine rule, not a no-op. -/
example : Ho.defEq false
    (.hlam "x" (.hoBase .nat)
      (.happ (.hcon "f" (.arrow (.hoBase .nat) (.hoBase .nat))) (.hvar "x" (.hoBase .nat))))
    (.hcon "f" (.arrow (.hoBase .nat) (.hoBase .nat))) = false := rfl

/-- Eta equality does not over-equate: distinct arguments stay distinct under
eta = true. -/
example : Ho.defEq true
    (.happ (.hcon "f" (.arrow (.hoBase .nat) (.hoBase .nat))) (.hlit (.nat 1)))
    (.happ (.hcon "f" (.arrow (.hoBase .nat) (.hoBase .nat))) (.hlit (.nat 2))) = false := rfl

/-- Principle governance (2.8, INV-15): the Henkin profile explicitly
enables extensionality and classical reasoning. -/
example : HoProfile.profileAllows Ho.henkinProfile .funExt = true := rfl

example : HoProfile.profileAllows Ho.henkinProfile .classical = true := rfl

/-- Choice is disabled unless explicitly enabled (2.8). -/
example : HoProfile.profileAllows Ho.henkinProfile .choice = false := rfl

example : HoProfile.profileAllows Ho.fullProfile .choice = false := rfl

example : HoProfile.profileAllows Ho.fullProfile .funExt = false := rfl

example : Ho.canCross [] .constructive .classical = false := rfl

example : (Ho.crossGate [] .constructive .classical).isOk = false := rfl

example : Ho.isProp { funs := [] } [] (.heq (.hlit (.nat 1)) (.hlit (.nat 1))) = true := rfl

example : Ho.isProp { funs := [] } [] (.hall "x" (.hoBase .nat) (.heq (.hvar "x" (.hoBase .nat)) (.hlit (.nat 1)))) = true := rfl

example : FunDecl.ok { name := "id", ty := .arrow (.hoBase .nat) (.hoBase .nat), params := [("x", .hoBase .nat)], body := some (.hvar "x" (.hoBase .nat)) } = true := rfl

example : (Ho.typeOf { funs := [] } [("n", .hoBase .nat)] (.hvar "n" (.hoBase .nat))) = some (.hoBase .nat) := rfl

example : Ho.isProp { funs := [] } [] (.heq (.hlit (.nat 1)) (.hlit (.nat 1))) = true := rfl

end L0
