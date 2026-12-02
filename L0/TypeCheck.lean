/- CEP:FILE: L0/TypeCheck.lean
CEP:WHAT: Deterministic type checker for the L0 core language. Provides type
  formation checking (TypeCheck.checkTy, TypeCheck.checkSort), proposition
  system extraction (TypeCheck.propLogic), general term typing
  (TypeCheck.typeOfTerm), system-sensitive proposition typing
  (TypeCheck.typeOfProp), and typed equality (TypeCheck.eqWellTyped). Inputs
  are a declaration environment Env, a binder context Ctx, a logical system
  LogicId, and Ty/Term syntax from L0.Basic; outputs are Bool formation
  verdicts and Option Ty typing results.
CEP:WHY: design.md 3.3-3.4 requires explicit typing with no inference; this
  module is the deterministic type checker.
CEP:CLASS: CC
CEP:STATUS: complete
CEP:FAILURE: All fallible operations return none (typing) or false (formation)
  on rejected input; no panics, no exceptions, no partial results.
CEP:ASSUMES: Declaration names and declared types in the environment are
  well-formed; context binder types are well-formed; term and type syntax comes
  from L0.Basic and is otherwise treated as untrusted input.
CEP:COST: typeOfTerm and typeOfProp are O(|t| * (|e| + |Γ|)) worst case: each
  variable node costs O(|Γ|) context search, each qualified or applied name
  O(|e|) environment search, each binder O(|Γ|) context extension, and type
  comparisons are structural in O(|A|). checkTy, checkSort, and propLogic are
  linear in the size of their input.
CEP:EVIDENCE: design.md 2.1 (judgments), 3.3 (T-Sort, T-Arrow, T-Product,
  T-Forall), 3.4 (typed equality). The compile-time examples at the end of this
  module exercise lambda typing, T-Forall formation in classical logic, typed
  equality with rejection of 3 = true, qualified-name and application typing,
  and rejection of propositions across logical systems.
-/

import L0.Basic

namespace L0

/-! ## Type and sort formation (design.md 3.3)

`T-Sort`, `T-Arrow`, and `T-Product`: a type is well formed when its sorts are.
Sort expressions are closed, so formation checks run under the empty context;
the context parameter of `checkSort` is the hook for future constraints. -/

/-- Sort well-formedness under a context; `Fin(n)` requires `n` to be a
syntactically nonnegative `Nat` literal value, which is always true for `Nat`;
this predicate is the hook for future universe constraints. -/
def TypeCheck.checkSort (Γ : Ctx) (S : Srt) : Bool :=
  match S with
  | .bool => true
  | .nat => true
  | .int => true
  | .rat => true
  | .fin _ => true
  | .set A => TypeCheck.checkSort Γ A
  | .prop _ => true

/-- Type formation well-formedness (T-Sort base, T-Arrow, T-Product): every `Ty`
is well formed iff its sorts are. -/
def TypeCheck.checkTy (A : Ty) : Bool :=
  match A with
  | .srt S => TypeCheck.checkSort [] S
  | .arrow A1 A2 => TypeCheck.checkTy A1 && TypeCheck.checkTy A2
  | .prod A1 A2 => TypeCheck.checkTy A1 && TypeCheck.checkTy A2

/-- The logic system of a proposition type: `Ty.srt (Srt.prop l)` yields `some l`;
otherwise `none`. -/
def TypeCheck.propLogic (A : Ty) : Option LogicId :=
  match A with
  | .srt (.prop l) => some l
  | _ => none

/-! ## Resolution and joining helpers

These auxiliary definitions are internal to the module. -/

/-- Context lookup with name shadowing: the search runs from the end of the
list, so the rightmost (most recently appended) binding named `x` wins and
later bindings shadow earlier ones. Contexts grow by appending at the end
(`Γ ++ [(x, A)]`), which makes the innermost binder the innermost list entry. -/
private def TypeCheck.lookupCtx (Γ : Ctx) (x : Name) : Option Ty :=
  (Γ.reverse.filter (fun p => p.1 == x)).head?.map (fun p => p.2)

/-- Render a qualified name in its dotted string form (design.md 3.1). -/
private def TypeCheck.qualToString : Qual → String
  | [] => ""
  | [x] => x
  | x :: rest => x ++ "." ++ TypeCheck.qualToString rest

/-- Resolve a qualified name (design.md 3.1): join the segments with `.`, look
the result up in the environment with `Env.lookup`, and require the declaration
to carry a type. A single-segment name with no environment entry falls back to
context lookup. -/
private def TypeCheck.resolveQual (e : Env) (Γ : Ctx) (q : Qual) : Option Ty :=
  match e.lookup (TypeCheck.qualToString q) with
  | some d => d.ty
  | none =>
    match q with
    | [x] => TypeCheck.lookupCtx Γ x
    | _ => none

/-- Narrow a computed type against the typing mode. General typing (`lo = none`)
accepts any type; proposition typing in system `l` (`lo = some l`) accepts
exactly `Ty.srt (Srt.prop l)` (design.md 2.1, proposition formation). -/
private def TypeCheck.narrowTy (lo : Option LogicId) (A : Option Ty) : Option Ty :=
  match lo with
  | none => A
  | some l =>
    match A with
    | some (Ty.srt (Srt.prop l')) => if l = l' then A else none
    | _ => none

/-- Typed-equality join (design.md 3.4): `some A` when both sides carry the same
type `A`, `none` otherwise. Mixed-type operands such as `3 = true` are rejected. -/
private def TypeCheck.joinEq (ta tb : Option Ty) : Option Ty :=
  match ta, tb with
  | some A, some B => if A = B then some A else none
  | _, _ => none

/-- Proposition join for the binary connectives (design.md 4.1): both operands
must be propositions of one common logical system; the join yields that system. -/
private def TypeCheck.joinProp (ta tb : Option Ty) : Option Ty :=
  match ta, tb with
  | some (Ty.srt (Srt.prop l1)), some (Ty.srt (Srt.prop l2)) =>
    if l1 = l2 then some (Ty.srt (Srt.prop l1)) else none
  | _, _ => none

/-! ## The typing algorithm

`typeCore` implements both typing judgments of design.md 2.1. Mode `lo = none`
is term typing `Γ ⊢ t : A`; mode `lo = some l` is proposition formation
`Γ ⊢ P : Prop_l`, in which every atomic result must be exactly `Srt.prop l` and
equality yields `Srt.prop l` instead of the constructive default. The arrow
spine walk is a separate mutually recursive function over the `TermList` of
arguments, which keeps the recursion structural. -/

mutual

/-- Typing core: `lo = none` types an arbitrary term (design.md 3.3);
`lo = some l` types a proposition of logical system `l` (design.md 3.4 and
T-Forall). Every binder type is explicit; no type is inferred. -/
private def TypeCheck.typeCore (lo : Option LogicId) (e : Env) (Γ : Ctx) (t : Term) : Option Ty :=
  match t with
  | .var x => TypeCheck.narrowTy lo (TypeCheck.lookupCtx Γ x)
  | .qual q => TypeCheck.narrowTy lo (TypeCheck.resolveQual e Γ q)
  | .app f args =>
    match e.lookup f with
    | none => none
    | some d =>
      match d.kind, d.ty with
      | .functionD, some A => TypeCheck.narrowTy lo (TypeCheck.walkSpine e Γ A args)
      | .definitionD, some A => TypeCheck.narrowTy lo (TypeCheck.walkSpine e Γ A args)
      | _, _ => none
  | .lam x A b =>
    if TypeCheck.checkTy A then
      TypeCheck.narrowTy lo
        ((TypeCheck.typeCore none e (Γ ++ [(x, A)]) b).map (fun B => Ty.arrow A B))
    else none
  | .all x A b =>
    if TypeCheck.checkTy A then
      match TypeCheck.typeCore lo e (Γ ++ [(x, A)]) b with
      | some (Ty.srt (Srt.prop l)) => some (Ty.srt (Srt.prop l))
      | _ => none
    else none
  | .ex x A b =>
    if TypeCheck.checkTy A then
      match TypeCheck.typeCore lo e (Γ ++ [(x, A)]) b with
      | some (Ty.srt (Srt.prop l)) => some (Ty.srt (Srt.prop l))
      | _ => none
    else none
  | .eq a b =>
    match TypeCheck.joinEq (TypeCheck.typeCore none e Γ a) (TypeCheck.typeCore none e Γ b) with
    | some _ =>
      match lo with
      | none => some (Ty.srt (Srt.prop .constructive))
      | some l => some (Ty.srt (Srt.prop l))
    | none => none
  | .and a b => TypeCheck.joinProp (TypeCheck.typeCore lo e Γ a) (TypeCheck.typeCore lo e Γ b)
  | .or a b => TypeCheck.joinProp (TypeCheck.typeCore lo e Γ a) (TypeCheck.typeCore lo e Γ b)
  | .imp a b => TypeCheck.joinProp (TypeCheck.typeCore lo e Γ a) (TypeCheck.typeCore lo e Γ b)
  | .not a =>
    match TypeCheck.typeCore lo e Γ a with
    | some (Ty.srt (Srt.prop l)) => some (Ty.srt (Srt.prop l))
    | _ => none
  | .lit v =>
    match v with
    | .nat _ => TypeCheck.narrowTy lo (some (Ty.srt Srt.nat))
    | .int _ => TypeCheck.narrowTy lo (some (Ty.srt Srt.int))
    | .rat _ _ => TypeCheck.narrowTy lo (some (Ty.srt Srt.rat))
    | .bool _ => TypeCheck.narrowTy lo (some (Ty.srt Srt.bool))

/-- Arrow-spine walk for applications (design.md 3.3): each argument must type
under general typing to exactly the current arrow domain; the walk returns the
final codomain. More arguments than the spine allows, a non-arrow type with
remaining arguments, or any argument mismatch yields `none`. -/
private def TypeCheck.walkSpine (e : Env) (Γ : Ctx) (A : Ty) (args : TermList) : Option Ty :=
  match args with
  | .nil => some A
  | .cons a rest =>
    match A with
    | .arrow A1 A2 =>
      match TypeCheck.typeCore none e Γ a with
      | some Aa => if Aa = A1 then TypeCheck.walkSpine e Γ A2 rest else none
      | none => none
    | _ => none

end

/-! ## Public typing entries -/

/-- General term typing (design.md 3.3). Deterministic; every binder type is
explicit; no inference. Variables resolve in `Γ` with later bindings shadowing
earlier ones; qualified names resolve in `e` through `Env.lookup`; applications
are restricted to `DeclKind.functionD` and `DeclKind.definitionD` declarations.
Equality nodes carry the neutral default system `LogicId.constructive`;
`TypeCheck.typeOfProp` is the system-sensitive entry point for propositions. -/
def TypeCheck.typeOfTerm (e : Env) (Γ : Ctx) (t : Term) : Option Ty :=
  TypeCheck.typeCore none e Γ t

/-- Typed equality (design.md 3.4): returns the common type `A` when both sides
type to the same `A`, `none` otherwise (rejects `3 = true`). -/
def TypeCheck.eqWellTyped (e : Env) (Γ : Ctx) (a b : Term) : Option Ty :=
  TypeCheck.joinEq (TypeCheck.typeOfTerm e Γ a) (TypeCheck.typeOfTerm e Γ b)

/-- Proposition typing in logical system `l` (design.md 3.4 and T-Forall).
Returns `some (Ty.srt (Srt.prop l))` exactly when `P` is a well-formed
proposition of system `l`; `none` otherwise. All connectives and binders inside
`P` must use system `l` consistently; T-Forall preserves `l`. -/
def TypeCheck.typeOfProp (e : Env) (Γ : Ctx) (l : LogicId) (P : Term) : Option Ty :=
  TypeCheck.typeCore (some l) e Γ P

/-! ## Compile-time evidence

These examples are the module's unit evidence; each closes by `rfl` or `decide`
at elaboration time. -/

-- Typed equality rejects mixed-sort operands (design.md 3.4: 3 = true).
example : TypeCheck.eqWellTyped default [] (.lit (.nat 3)) (.lit (.bool true)) = none := by
  rfl

-- Typed equality yields the common type of same-sort operands.
example : TypeCheck.eqWellTyped default [] (.lit (.nat 3)) (.lit (.nat 4)) =
    some (Ty.srt .nat) := by
  rfl

-- Typing of a lambda: lambda (x : Nat) => x : Nat -> Nat
example : TypeCheck.typeOfTerm default [] (.lam "x" (Ty.srt .nat) (.var "x")) =
    some (Ty.arrow (Ty.srt .nat) (Ty.srt .nat)) := by
  rfl

-- Forall formation (T-Forall): P must be a proposition of the same system l.
example : TypeCheck.typeOfProp default [] .classical
    (.all "x" (Ty.srt .nat) (.eq (.var "x") (.var "x"))) ≠ none := by
  decide

-- An assumption used as a proposition of the wrong system is rejected.
example : TypeCheck.typeOfProp default [("P", Ty.srt (Srt.prop .constructive))] .classical
    (.var "P") = none := by
  rfl

/-- Example fixture: a function declaration `double : Nat -> Nat`. -/
private def appDeclFixture : Decl :=
  { name := "double", kind := .functionD, ty := some (Ty.arrow (Ty.srt .nat) (Ty.srt .nat)),
    logic := none, deps := [], axMeta := none, cert := none, status := .certified }

/-- Example fixture: a definition declaration `Nat.zero : Nat`. -/
private def qualDeclFixture : Decl :=
  { name := "Nat.zero", kind := .definitionD, ty := some (Ty.srt .nat),
    logic := none, deps := [], axMeta := none, cert := none, status := .certified }

-- Application typing: a declared function applied within its arrow spine.
example : TypeCheck.typeOfTerm [appDeclFixture] []
    (.app "double" (TermList.ofList [.lit (.nat 3)])) = some (Ty.srt .nat) := by
  rfl

-- Qualified-name typing: segments join with '.' and resolve via Env.lookup.
example : TypeCheck.typeOfTerm [qualDeclFixture] []
    (.qual ["Nat", "zero"]) = some (Ty.srt .nat) := by
  rfl

-- Conjunction formation keeps one common system (here classical on both sides).
example : TypeCheck.typeOfProp
    default [("P", Ty.srt (Srt.prop .classical)), ("Q", Ty.srt (Srt.prop .classical))]
    .classical (.and (.var "P") (.var "Q")) = some (Ty.srt (Srt.prop .classical)) := by
  rfl

end L0
