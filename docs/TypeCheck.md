# TypeCheck

## Abstract

TypeCheck implements the deterministic typing judgments of the L0 core language (design.md sections 2.1, 3.3, and 3.4). Inputs are a declaration environment (`Env`), a reusable binder context (`Ctx`), a logical system identifier (`LogicId`), and syntax from `L0.Basic` (`Ty`, `Srt`, `Lit`, `Term`, `TermList`). Outputs are Boolean formation verdicts for sorts and types and `Option Ty` results for term typing, proposition typing, and typed equality. Rejected input is signaled by `none` or `false`; the module contains no panics and no exceptions.

## Formal Definitions

Signatures as defined in `L0/TypeCheck.lean`:

```lean
def TypeCheck.checkTy (A : Ty) : Bool
def TypeCheck.checkSort (Γ : Ctx) (S : Srt) : Bool
def TypeCheck.propLogic (A : Ty) : Option LogicId
def TypeCheck.typeOfTerm (e : Env) (Γ : Ctx) (t : Term) : Option Ty
def TypeCheck.typeOfProp (e : Env) (Γ : Ctx) (l : LogicId) (P : Term) : Option Ty
def TypeCheck.eqWellTyped (e : Env) (Γ : Ctx) (a b : Term) : Option Ty
```

- `checkTy`. Domain: any `Ty`. Range: `Bool`. Constraint: `checkTy A = true` iff every sort occurring in `A` is well formed per `checkSort`; base sorts recurse under T-Sort, `Ty.arrow` under T-Arrow, and `Ty.prod` under T-Product.
- `checkSort`. Domain: any context and any sort. Range: `Bool`. Constraint: `true` for every sort of the current grammar; `Srt.fin n` is well formed for every `n : Nat` because `Nat` values are nonnegative; `Srt.set A` recurses into `A`. The context parameter is currently used only for the `Srt.set` recursion and is the hook for future universe constraints.
- `propLogic`. Domain: any `Ty`. Range: `Option LogicId`. Constraint: `some l` iff `A = Ty.srt (Srt.prop l)`, otherwise `none`.
- `typeOfTerm`. Domain: environment `e`, context `Γ`, term `t`. Range: `Option Ty`; `some A` is the principal type of `t`, `none` on ill-typed input. Constraints: every binder type must satisfy `checkTy`; `Term.var` resolves with rightmost-wins shadowing in `Γ`; `Term.qual` resolves through `Env.lookup` with a single-segment fallback to `Γ`; `Term.app` requires a `DeclKind.functionD` or `DeclKind.definitionD` declaration and an exact arrow-spine match.
- `typeOfProp`. Domain: environment `e`, context `Γ`, logical system `l`, term `P`. Range: `Option Ty`; the result is `some (Ty.srt (Srt.prop l))` exactly when `P` is a well-formed proposition of system `l`, `none` otherwise. Constraint: every connective, quantifier, equality, and atomic proposition inside `P` must belong to `l`; T-Forall preserves `l`.
- `eqWellTyped`. Domain: environment `e`, context `Γ`, terms `a` and `b`. Range: `Option Ty`; `some A` iff both sides type to the same `A`, otherwise `none`. Mixed-type operands such as `3 = true` are rejected.

## Algorithm

Both typing judgments share one recursive core over the syntax of `Term`, parameterized by a mode: `none` (general term typing) or `some l` (proposition typing in system `l`).

1. `var x`: search `Γ` from the end of the list; the rightmost binding named `x` wins, so later bindings shadow earlier ones. Narrow the found type to the mode; mode `some l` accepts exactly `Srt.prop l`.
2. `qual q`: join the segments with `.`, apply `Env.lookup`, and require `Decl.ty = some A`; if the environment has no such declaration and `q` is a single segment, fall back to context lookup. Narrow to the mode.
3. `app f args`: apply `Env.lookup f`; require kind `functionD` or `definitionD` and `ty = some A`. Walk the spine from `A`: the current type must be `Ty.arrow A1 A2`; the next argument must type under general typing to exactly `A1`; continue with the codomain `A2`; an exhausted spine returns the final codomain. A non-arrow type with remaining arguments, a missing declaration, a disallowed kind, or any argument mismatch returns `none`. Narrow the codomain to the mode.
4. `lam x A b`: require `checkTy A`; type `b` under `Γ ++ [(x, A)]` with general typing; return `Ty.arrow A B`. Mode `some l` rejects the node because a function type is never a proposition.
5. `all x A P` and `ex x A P`: require `checkTy A`; type the body under `Γ ++ [(x, A)]` in the current mode; require the body result to be `Srt.prop l'` for some `l'`; return `Srt.prop l'`. In mode `some l` the body is typed in the same mode, so `l' = l` and T-Forall preserves the system.
6. `eq a b`: type both sides with general typing; require identical types `A`; return `Srt.prop LogicId.constructive` in general mode and `Srt.prop l` in proposition mode.
7. `and`, `or`, `imp`: type both operands in the current mode; require both results to be propositions of one common system `l`; return `Srt.prop l`. `not` applies the same rule to its single operand.
8. `lit`: map `Lit.nat`, `Lit.int`, `Lit.rat`, and `Lit.bool` to `Srt.nat`, `Srt.int`, `Srt.rat`, and `Srt.bool`; proposition mode rejects literals.

`checkTy` and `checkSort` recurse structurally over `Ty` and `Srt`; `propLogic` is a single pattern match.

Complexity: each variable node costs O(|Γ|) for the reverse-and-filter context search; each qualified or applied name costs O(|e|) for `Env.lookup` (a filter over the environment with string comparison); each binder costs O(|Γ|) for the context append; type comparisons in the spine and in the equality join are structural and cost O(|A|). The worst case for one typing judgment is O(|t| · (|e| + |Γ|)). `checkTy`, `checkSort`, and `propLogic` are linear in the size of their input.

Assumptions: declared types (`Decl.ty`) and context binder types are assumed well formed; the checker runs no `checkTy` re-validation on them. Names are arbitrary strings; term syntax is otherwise untrusted, and every malformed case resolves to `none`.

## Invariants

1. All six public functions are total, pure, and deterministic; they never panic and never raise; rejection is expressed only by `false` or `none`.
2. A failing subjudgment forces the enclosing judgment to `none`; no default types and no recovery paths exist.
3. `typeOfTerm e Γ t = some A` implies every binder type in `t` satisfies `checkTy`, every `var` resolves in `Γ` to the rightmost binding of its name, and every `app` resolves in `e` to a `functionD` or `definitionD` declaration whose arrow spine matches all argument types.
4. `typeOfProp e Γ l P = some A` implies `A = Ty.srt (Srt.prop l)`. Every successful intermediate result of proposition typing is exactly `Srt.prop l`, so the invariant holds compositionally at every node of `P`.
5. `eqWellTyped e Γ a b = some A` iff `typeOfTerm e Γ a = some A` and `typeOfTerm e Γ b = some A` with identical `A`; mixed-type operands yield `none`.
6. `propLogic A = some l` iff `A = Ty.srt (Srt.prop l)`.
7. `checkTy A = true` iff every sort occurring in `A` passes `checkSort`; under the current grammar every sort passes because no universe constraints are enforced.
8. Context extension `Γ ++ [(x, A)]` preserves all typings of `Γ` except bindings of `x`, which the extension shadows.

## Integration Points

Depends on:

- `L0.Basic`. Items used: `Name`, `Qual`, `LogicId`, `Srt`, `Ty`, `Lit`, `Term`, `TermList`, `Ctx`, `Env`, `Decl`, `DeclKind` (`.functionD`, `.definitionD`), and `Env.lookup : Env → String → Option Decl` with the field accessors `Decl.kind : DeclKind` and `Decl.ty : Option Ty`. The spine walk consumes `TermList` constructors directly.

Depended on by:

- `L0.Kernel`: certificate checking verifies each step conclusion with `TypeCheck.typeOfTerm : Env → Ctx → Term → Option Ty` and each proposition judgment with `TypeCheck.typeOfProp : Env → Ctx → LogicId → Term → Option Ty`.
- `L0.Rules` consumers: rule side conditions check well-typedness of premises and conclusions with `TypeCheck.eqWellTyped : Env → Ctx → Term → Term → Option Ty` and extract the system of a proposition type with `TypeCheck.propLogic : Ty → Option LogicId`.
- The declaration pipeline: environment construction validates declared types with `TypeCheck.checkTy : Ty → Bool` and `TypeCheck.checkSort : Ctx → Srt → Bool` before `Env.insert`.

## Known Limitations

- Shadowing is rightmost-wins. When `Γ` contains several bindings of one name, only the last one is reachable; earlier bindings are shadowed.
- Application is restricted to `DeclKind.functionD` and `DeclKind.definitionD`. Declarations of other kinds cannot be applied even when their type is an arrow; reference them with `Term.qual` instead.
- `Term.qual` resolution uses the dotted join of the segments. If the environment contains a declaration with that name but the declaration has `ty = none`, resolution fails without falling back to the context; the context fallback applies only to single-segment names with no environment entry.
- No universe constraints are enforced: `Srt.fin n` is well formed for every `n : Nat`, and `checkSort` accepts every sort of the current grammar. The context parameter of `checkSort` is reserved for future constraints.
- General term typing assigns `Srt.prop LogicId.constructive` to every equality node. A proposition that combines equality with another system must be typed through `TypeCheck.typeOfProp`.
- Application arguments are typed with general typing even inside proposition typing. A bare equality passed to a function expecting a proposition of another system is rejected; reference a declaration of that proposition type instead.
- Declared types and context binder types are assumed well formed; term typing performs no `checkTy` re-validation on them.
- Type equality is syntactic (`DecidableEq`): there is no definitional unfolding, no conversion, and no subtyping.
- `Ty.prod` passes `checkTy`, but the current term grammar has no constructor that forms a product-typed term.
