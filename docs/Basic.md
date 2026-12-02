# Basic

## Abstract

`L0/Basic.lean` defines the shared foundation types of the L0 formal language as Lean 4 definitions in `namespace L0` (design.md sections 2 through 10). It fixes the vocabulary that every other module consumes: identifiers and reserved keywords, logical system identifiers, sorts and type expressions, terms and term lists with free-variable and substitution operations, the reusable context `Ctx` and the assumption context `LCtx`, explicit substitutions, proof steps and certificates, the inference-rule registry, the derivability calculus `Deriv`, the diagnostic catalog, proof statuses and build profiles, axiom metadata, declaration kinds, dependency edges, declarations, and the declaration environment. The module consists of pure definitions and total functions; it defines no parser, no checker, and no I/O.

## Formal Definitions

Signatures as defined in `L0/Basic.lean`. All items live in `namespace L0`.

Identifiers and reserved keywords (design.md 3.1):

```lean
abbrev Name : Type := String
abbrev Qual : Type := List Name
def Name.isValid (s : String) : Bool
def reservedKeywords : List String
def Name.isReserved (s : String) : Bool
```

- `Name`. Domain: identifier surface text. Constraint: `Name.isValid s = true` iff `s` is nonempty, its first character is a letter, and every character is a letter, a digit, or `_`. `Name` is an `abbrev`, so `Name` and `String` are definitionally equal.
- `Qual`. Domain: dotted qualified names. Range: the list of segments; one segment per dot-separated part.
- `reservedKeywords`. The 30 reserved keywords of design.md 3.1: `module`, `import`, `export`, `sort`, `type`, `prop`, `logic`, `definition`, `function`, `constructor`, `axiom`, `assumption`, `theorem`, `proof`, `certificate`, `rule`, `forall`, `exists`, `lambda`, `let`, `if`, `then`, `else`, `using`, `depends_on`, `sorry`, `admit`, `external`, `true`, `false`.
- `Name.isReserved`. Domain: any string. Range: `Bool`; `true` iff `s` occurs in `reservedKeywords`.

Logical systems (design.md 2, 4.3, 4.4):

```lean
inductive LogicId where
  | constructive | classical | linear
  | custom : Name → LogicId
  deriving DecidableEq, Repr
```

Domain: logical system identifiers. `constructive`, `classical`, and `linear` are the three initial subsystems; `custom n` is a declared system with name `n`.

Sorts (design.md 3.3):

```lean
inductive Srt where
  | bool | nat | int | rat
  | fin : Nat → Srt
  | set : Srt → Srt
  | prop : LogicId → Srt
  deriving DecidableEq, Repr
```

Domain: sort expressions. `Srt.prop l` carries the logical system `l` of a proposition; `Srt.fin n` records the bound `n` as an unconstrained `Nat` parameter; `Srt.set A` nests over any sort.

Type expressions (design.md 3.3):

```lean
inductive Ty where
  | srt : Srt → Ty
  | arrow : Ty → Ty → Ty
  | prod : Ty → Ty → Ty
  deriving DecidableEq, Repr
```

Domain: type expressions. `Ty.srt` lifts a sort, `Ty.arrow` is function formation (T-Arrow), `Ty.prod` is product formation (T-Product). Every binder in the language specifies its type explicitly; no type is inferred.

Literals, terms, and term lists (design.md 3.2, 4.1):

```lean
inductive Lit where
  | nat : Nat → Lit
  | int : Int → Lit
  | rat : Int → Nat → Lit
  | bool : Bool → Lit
  deriving DecidableEq, Repr

mutual
inductive Term where
  | var : Name → Term
  | qual : Qual → Term
  | app : Name → TermList → Term
  | lam : Name → Ty → Term → Term
  | all : Name → Ty → Term → Term
  | ex : Name → Ty → Term → Term
  | eq : Term → Term → Term
  | and : Term → Term → Term
  | or : Term → Term → Term
  | imp : Term → Term → Term
  | not : Term → Term
  | lit : Lit → Term

inductive TermList where
  | nil
  | cons : Term → TermList → TermList
end
deriving instance DecidableEq for Term
deriving instance DecidableEq for TermList
```

`Term` is the common logical vocabulary of design.md 4.1 plus the core grammar of 3.2; propositions are terms of sort `Srt.prop l`. `Term` and `TermList` are a mutual inductive so that `Term` is not a nested inductive; this keeps the derived equality simple and axiom-free. `Lit.rat` carries numerator `Int` and denominator `Nat` with no normalization constraint. String literals do not exist as terms.

Term-list helpers and term operations:

```lean
def TermList.toList : TermList → List Term
def TermList.ofList : List Term → TermList
def TermList.map (f : Term → Term) : TermList → TermList
def Term.fv : Term → List Name
def Term.fvList : TermList → List Name
def Term.hasFree (t : Term) (y : Name) : Bool
def Term.subst (x : Name) (v : Term) : Term → Term
def Term.substList (x : Name) (v : Term) : TermList → TermList
```

- `Term.fv`. Domain: any term. Range: the free variable names in order of occurrence, without deduplication; binder names are removed from their own bodies.
- `Term.hasFree`. Domain: any term and name. Range: `Bool`; `true` iff `y` occurs free in `t`.
- `Term.subst`. Domain: a name `x`, a replacement term `v`, and a target term. Range: the target with free occurrences of `var x` replaced by `v`. Constraint (conservative capture policy): substitution does not descend under a binder whose name equals `x` (shadowing) or whose name occurs free in `v` (capture guard); under such a binder the term is returned unchanged. No alpha-renaming is performed. The policy can reject derivations that a renaming-based policy would accept and never accepts an unsound one.

Contexts (design.md 2.1, 4.4):

```lean
abbrev Ctx : Type := List (Name × Ty)
abbrev LCtx : Type := List (Name × Term)
def splitLastList : List α → Option (List α × α)
def LCtx.discharge (Δ : LCtx) (h : Name) : Option LCtx
```

- `Ctx`. Domain: the reusable context `Γ`; an ordered list of term binders `x : A`.
- `LCtx`. Domain: the assumption context `Δ`; an ordered list of named propositions `h : P`. Used by constructive discharge, classical discharge, and linear consumption.
- `splitLastList`. Domain: any list. Range: `none` for the empty list, `some (init, last)` otherwise.
- `LCtx.discharge`. Domain: an assumption context and a name. Range: `some Δ'` iff the last binding of `Δ` is named `h`, where `Δ'` is `Δ` without that binding; `none` otherwise. Discharge removes exactly the innermost open assumption, matching the stack discipline of design.md 5.2.

Explicit substitutions and certificates (design.md 5.1, 5.2):

```lean
structure Subst where
  var : Name
  val : Term
  ty : Ty
  deriving DecidableEq

structure Step where
  id : String
  rule : String
  premises : List String
  subst : List Subst
  ctx : Ctx
  assums : LCtx
  concl : Term
  deriving DecidableEq

structure SorryInfo where
  id : String
  expected : Term
  reason : String
  owner : String
  unresolved : Bool
  deriving DecidableEq

structure Cert where
  id : String
  target : Term
  logic : LogicId
  ctx : Ctx
  assums : LCtx
  deps : List String
  steps : List Step
  conclusion : Term
  holes : List SorryInfo
  deriving DecidableEq
```

- `Subst`. One explicit substitution: replace `var` by `val`, which must have type `ty`. The substituted term and its type are explicit certificate fields (design.md 4.1).
- `Step`. One proof step: identifier, registry rule name, premise step identifiers, explicit substitutions, the reusable context, the assumption context, and the concluded proposition.
- `SorryInfo`. One explicit proof hole (design.md 7.3). `reason` and `owner` are mandatory fields; `unresolved` records the hole state.
- `Cert`. The proof certificate: identifier, target proposition, logical system, explicit contexts, dependency declaration identifiers, step sequence, final conclusion, and hole list.

Inference-rule registry (design.md 4, 5.1):

```lean
inductive RuleId where
  | assumption
  | andI | andEL | andER
  | impI | impE
  | allI | allE
  | exI | exE
  | lem
  | linImpI | linImpE
  deriving DecidableEq, Repr

def RuleId.all : List RuleId
def RuleId.name : RuleId → String
def ruleRegistry : List (String × RuleId)
def ruleOf (s : String) : Option RuleId
def RuleId.system : RuleId → Option LogicId
```

- `RuleId`. The 13 registered inference rules of the kernel.
- `RuleId.all`. The complete rule list in registry order: `assumption`, `andI`, `andEL`, `andER`, `impI`, `impE`, `allI`, `allE`, `exI`, `exE`, `lem`, `linImpI`, `linImpE`.
- `RuleId.name`. Registry strings used inside certificates:

  | Constructor | Registry name |
  | --- | --- |
  | `assumption` | `assumption` |
  | `andI` | `and_intro` |
  | `andEL` | `and_elim_left` |
  | `andER` | `and_elim_right` |
  | `impI` | `implication_intro` |
  | `impE` | `implication_elim` |
  | `allI` | `forall_intro` |
  | `allE` | `forall_elim` |
  | `exI` | `exists_intro` |
  | `exE` | `exists_elim` |
  | `lem` | `excluded_middle` |
  | `linImpI` | `linear_implication_intro` |
  | `linImpE` | `linear_implication_elim` |

- `ruleOf`. Domain: a rule name string. Range: `Option RuleId`; the first registry match, `none` for unregistered names.
- `RuleId.system`. Domain: a rule. Range: `none` for system-neutral rules, `some .classical` for `lem` (design.md 4.3), `some .linear` for `linImpI` and `linImpE` (design.md 4.4).

Derivability calculus (design.md 4.1-4.4, 8.4):

```lean
inductive Deriv : LogicId → Ctx → LCtx → Term → Prop where
  | assume : ∀ l G Δ x P, (x, P) ∈ Δ → Deriv l G Δ P
  | andI : ∀ l G Δ P Q, Deriv l G Δ P → Deriv l G Δ Q → Deriv l G Δ (.and P Q)
  | andEL : ∀ l G Δ P Q, Deriv l G Δ (.and P Q) → Deriv l G Δ P
  | andER : ∀ l G Δ P Q, Deriv l G Δ (.and P Q) → Deriv l G Δ Q
  | impI : ∀ l G Δ h P Q,
      Deriv l G ((h, P) :: Δ) Q → Deriv l G Δ (.imp P Q)
  | impE : ∀ l G Δ P Q, Deriv l G Δ (.imp P Q) → Deriv l G Δ P → Deriv l G Δ Q
  | allI : ∀ l G Δ x A P,
      x ∉ P.fv → x ∉ Δ.flatMap (fun a => a.2.fv) →
      Deriv l G Δ P → Deriv l G Δ (.all x A P)
  | allE : ∀ l G Δ x A P a, Deriv l G Δ (.all x A P) → Deriv l G Δ (Term.subst x a P)
  | exI : ∀ l G Δ x A P a, Deriv l G Δ (Term.subst x a P) → Deriv l G Δ (.ex x A P)
  | exE : ∀ l G Δ x A P Q h,
      Deriv l G Δ (.ex x A P) →
      Deriv l G ((h, P) :: Δ) Q →
      x ∉ Q.fv →
      Deriv l G Δ Q
  | lem : ∀ G Δ P, Deriv .classical G Δ (.or P (.not P))
  | linImpI : ∀ G Δ h P Q, Deriv .linear G ((h, P) :: Δ) Q → Deriv .linear G Δ (.imp P Q)
  | linImpE : ∀ G Δ h P Q, Deriv .linear G Δ (.imp P Q) → (h, P) ∈ Δ →
      Deriv .linear G (LCtx.discharge Δ h |>.getD []) Q
```

`Deriv l G Δ P` is the judgment `Γ;Δ |-_l P` of design.md 2.1: proposition `P` is derivable in logical system `l` under reusable context `G` and assumption context `Δ`. It is a `Prop`-valued inductive predicate: it defines derivability and computes nothing. The eigenvariable condition of `allI` excludes `x` from the derived proposition and from every undischarged assumption; `lem` is fixed to the classical system; the linear pair is fixed to the linear system, and `linImpE` consumes the antecedent resource through `LCtx.discharge`.

Diagnostics (design.md 7.1, 7.2):

```lean
inductive Severity where
  | fatal | error | warning | notice
  deriving DecidableEq, Repr

inductive DiagCode where
  | E001 | E002 | E003 | E004 | E005 | E006 | E007 | E008
  | W001 | W002 | W003 | W004 | W005 | W006 | W007 | W008 | W009 | W010
  deriving DecidableEq, Repr

def DiagCode.code : DiagCode → String
def DiagCode.description : DiagCode → String
def DiagCode.severity : DiagCode → Severity

structure Diagnostic where
  code : DiagCode
  subject : String
  detail : String
  deriving DecidableEq, Repr
```

`DiagCode.code` produces the registry strings `L0-E001` through `L0-E008` and `L0-W001` through `L0-W010`. `DiagCode.description` and `DiagCode.severity` reproduce the design.md 7.2 catalog:

| Constructor | Description | Severity |
| --- | --- | --- |
| `E001` | Undeclared identifier | error |
| `E002` | Type mismatch | error |
| `E003` | Invalid inference rule | error |
| `E004` | Invalid certificate | error |
| `E005` | Undeclared axiom | error |
| `E006` | Unauthorized logical-system conversion | error |
| `E007` | Invalid assumption discharge | error |
| `E008` | Circular proof dependency | error |
| `W001` | Explicit sorry | warning |
| `W002` | Undocumented assumption | warning |
| `W003` | Unused axiom | warning |
| `W004` | External result without certificate | error |
| `W005` | Unresolved proof obligation | warning |
| `W006` | Incomplete dependency | error |
| `W007` | Experimental axiom dependency | warning |
| `W008` | Unused declaration | notice |
| `W009` | Unjustified information discard | error |
| `W010` | Unspecified resource cost | warning |

The catalog assigns ERROR to the W-prefix codes W004, W006, and W009, and this registry reproduces those assignments. The catalog value for W007 is "ERROR in certified builds"; the registry value is `warning`, and certified-build rejection of experimental axioms is enforced through the dependency policy of the kernel instead.

Proof statuses and build profiles (design.md 7.4, 7.5):

```lean
inductive ProofStatus where
  | certified | incomplete | invalid | blocked
  deriving DecidableEq, Repr

inductive Profile where
  | research | strict | certified
  deriving DecidableEq, Repr
```

Domain of `ProofStatus`: the transitive proof state of a declaration; `certified` means all proof obligations and dependencies are verified, `incomplete` means unresolved proof obligations exist, `invalid` means the certificate failed verification, `blocked` means a dependency is incomplete or invalid. Domain of `Profile`: the three build profiles; `research` admits documented and undocumented holes, `strict` and `certified` reject them.

Axiom governance (design.md 6.1, 6.2):

```lean
inductive AxiomCategory where
  | foundational | structural | local | experimental
  deriving DecidableEq, Repr

inductive AxiomScope where
  | global | module | proofBound | isolated
  deriving DecidableEq, Repr

structure AxiomMeta where
  category : AxiomCategory
  scope : AxiomScope
  author : String
  description : String
  justification : String
  consistency : String
  deriving DecidableEq, Repr
```

`AxiomMeta` is the mandatory axiom metadata (design.md 6.1); an axiom without all six fields is rejected by the governance layer.

Declarations and environments (design.md 3.2, 10):

```lean
inductive DeclKind where
  | sortD | typeD | logicD | definitionD | functionD | axiomD | assumptionD | theoremD
  deriving DecidableEq, Repr

inductive DepKind where
  | logical | computational
  deriving DecidableEq, Repr

structure Dep where
  id : String
  kind : DepKind
  deriving DecidableEq, Repr

structure Decl where
  name : String
  kind : DeclKind
  ty : Option Ty
  logic : Option LogicId
  deps : List Dep
  axMeta : Option AxiomMeta
  cert : Option Cert
  status : ProofStatus
  deriving DecidableEq

abbrev Env : Type := List Decl

def Env.lookup (e : Env) (n : String) : Option Decl
def Env.insert (e : Env) (d : Decl) : Option Env
```

- `DepKind`. The two dependency categories of design.md 10: a theorem may depend on an external computation for certificate generation without logically depending on the solver's correctness.
- `Decl`. One declaration. `ty` carries the declared type or proposition; `axMeta` the mandatory axiom metadata; `cert` the theorem certificate; `status` the proof status used for transitive propagation. The field is named `axMeta` because `axiom` is a reserved Lean keyword and cannot be a field name.
- `Env`. The declaration environment; the association list `Γ` of design.md 8.1.
- `Env.lookup`. Domain: an environment and a name. Range: `Option Decl`; the first declaration with a matching name, `none` when absent.
- `Env.insert`. Domain: an environment and a declaration. Range: `some (e ++ [d])` when no declaration of `e` is named `d.name`; `none` otherwise. Duplicate names are rejected (design.md 6.1 prohibits duplicate axiom identifiers; design.md 12 INV-01 prohibits undeclared symbols).

## Algorithm

This module defines data. The only algorithms are the recursive term functions and the environment operations.

1. `Term.fv` (mutual with `Term.fvList`). `var x` yields `[x]`; `qual`, `app` heads, and `lit` yield `[]`; `app f args` yields the free variables of the argument list; `lam`, `all`, and `ex` yield the body's free variables with the binder name removed by a filter; the binary connectives concatenate the operand results in left-to-right order. Every constructor is visited once. The output preserves occurrence order and duplicates.
2. `Term.subst` (mutual with `Term.substList`). For `var y`: return `v` when `x == y`, otherwise the variable unchanged. For `qual` and `lit`: unchanged. For `lam`, `all`, and `ex` with binder `y`: return the binder unchanged when `x == y` (the binder shadows `x`), return it unchanged when `Term.hasFree v y` (the capture guard), otherwise recurse into the body. For the binary connectives and `not`: recurse into the operands. No renaming is performed at any step.
3. `LCtx.discharge`. `splitLastList` walks the list to its last element; when the last binding is named `h`, the initial segment is returned; when the names differ, or the list is empty, the result is `none`. The operation is head-only: no binding except the innermost one can be removed.
4. `Env.lookup` filters the environment by name equality and returns the first match. `Env.insert` filters the environment for occurrences of the candidate name; when the filter is empty the declaration is appended at the end, otherwise insertion fails with `none`.

Complexity. `Term.fv` visits each node once; the concatenations at binary nodes cost the length of their left operand's result, so the total is linear in `|t|` for the right-leaning terms the grammar produces and quadratic in the worst case over term shapes. `Term.subst` performs one node visit per node of the target plus one `Term.hasFree` computation of the fixed replacement `v` per binder encountered; the no-descend policy means whole subtrees are returned without traversal once a capture guard or shadowing binder is met. `LCtx.discharge` and `splitLastList` are `O(|Δ|)`. `Env.lookup` and `Env.insert` are `O(N)` in the number of declarations `N` (name comparisons plus, for `insert`, one append). `ruleOf` scans the fixed 13-entry registry.

The substitution policy is conservative by construction: because substitution never descends under a captured or shadowing binder and never renames, it can leave occurrences unsubstituted, which surfaces downstream as a conclusion mismatch and a rejected derivation; it cannot introduce capture, so it never turns an invalid derivation into an accepted one.

## Invariants

1. Propositions are parameterized by their logical system through `Srt.prop : LogicId → Srt`; a well-formed proposition is not automatically a proven proposition (design.md 2.1).
2. Term and type equality is structural and derived (`DecidableEq` instances), so it is axiom-free; there is no definitional equality, conversion, or subtyping at 0.1.
3. `DiagCode.description` strings are verbatim from the design.md 7.2 catalog, and `DiagCode.severity` follows the catalog including its W-prefix ERROR rows (W004, W006, W009). The catalog value "ERROR in certified builds" for W007 is represented as `warning` in the registry; certified-build enforcement happens through the dependency policy, not through the severity value.
4. `Env.insert` rejects duplicates: after `Env.insert e d = some e'`, no name occurs twice in `e'`, and `Env.lookup` resolves names to their first occurrence.
5. Reserved keywords cannot be identifiers: `reservedKeywords` fixes the 30 keywords of design.md 3.1, and `Name.isReserved` is the single predicate every consumer uses to enforce the restriction.
6. `LCtx.discharge` removes exactly the innermost (last) binding and only when its name matches the request; all other removal requests fail with `none`.
7. `Deriv` is a `Prop`-valued inductive predicate: it is the reference semantics of the kernel (design.md 8.4), it performs no computation, and its 13 constructors mirror the registry of design.md 4 one-to-one.
8. All functions are total: the first-character access inside `Name.isValid` is guarded by the length test and short-circuiting conjunction, and no definition in the module panics on any input.

## Integration Points

Depends on: Lean 4 core only. The module has no `import` statements; it uses `List`, `String`, `Char`, `Nat`, `Int`, `Bool`, and `Option` from the Lean prelude.

Depended on by: every other module of the tree. Exact items consumed:

- `L0.TypeCheck`: `Name`, `Qual`, `LogicId`, `Srt`, `Ty`, `Lit`, `Term`, `TermList`, `Ctx`, `Env`, `Decl`, `DeclKind`, and `Env.lookup`.
- `L0.Rules`: `RuleId`, `Term` (constructors, `Term.fv`, `Term.subst`), `Ctx`, `LCtx`, `Subst`, `Deriv`, `LogicId`, `Name`.
- `L0.Cert`: `Cert`, `Step`, `Subst`, `SorryInfo`, `Term`, `Diagnostic`, `DiagCode`, `RuleId` with `ruleOf`, `Name.isValid`, `Name.isReserved`.
- `L0.Axiom`: `AxiomMeta`, `AxiomCategory`, `AxiomScope`, `Decl`, `DeclKind`, `Dep`, `DepKind`, `Env`, `Diagnostic`, `DiagCode`, and `Env.lookup`.
- `L0.Diag`: `Diagnostic`, `DiagCode`, `Severity`, `ProofStatus`, `Profile`, `SorryInfo`, `Term`, `TermList`, `Lit`, and `TermList.toList`.
- `L0.Env`: `Env`, `Decl`, `Dep`, `DepKind`, `DeclKind`, `ProofStatus`, `Diagnostic`, `DiagCode`, `Env.lookup`, `Env.insert`.
- `L0.Parser`: `Term`, `TermList`, `Ty`, `Srt`, `Lit`, `LogicId`, `Cert`, `Step`, `SorryInfo`, `Subst`, `Decl`, `Dep`, `DeclKind`, `AxiomMeta`, `ProofStatus`, `Diagnostic`, and `Name.isReserved`.
- `L0.Kernel`: the certificate and declaration types (`Cert`, `Step`, `Subst`, `Env`, `Ctx`, `LCtx`, `Term`, `Ty`, `LogicId`, `Profile`, `ProofStatus`, `DeclKind`, `DepKind`, `DiagCode`, `Diagnostic`, `RuleId`, `ruleOf`).
- `L0.Soundness` (designated consumer; no module file exists at 0.1): `Deriv` is the semantics that the soundness theorem must establish; the evidence header of `L0/Kernel.lean` cites `Kernel.Check_sound` in `L0.Soundness`.
- `L0.Tests` (designated consumer; no module file exists at 0.1): test coverage at 0.1 consists of the module-level `example` proofs of each module and the scaffold `L0/Smoke.lean`.
- The root module `L0.lean` imports the whole tree; `Main.lean` imports the root.

Cross-module signatures for the three most load-bearing items:

```lean
Term.subst     (x : Name) (v : Term)   : Term → Term
LCtx.discharge (Δ : LCtx) (h : Name)   : Option LCtx
Env.lookup     (e : Env)  (n : String) : Option Decl
```

## Known Limitations

- The substitution policy is conservative: `Term.subst` does not rename binders, so a substitution under a binder whose name occurs free in the replacement leaves the subtree unchanged. Derivations that require such a substitution are rejected rather than alpha-renamed.
- `Repr` is not derived for `Term`, `TermList`, or the structures that contain them (`Step`, `Cert`, `Subst`, `Decl` derive `DecidableEq` only). Display of terms uses `Diag.termRender`, which is a lossy renderer, not a `Repr` instance.
- User-declared sorts are parsed and registered as `sortD` declarations with `ty = none`, but they are not usable as `Ty` constructors at 0.1: the sort table of the parser and the sort constructors of `Srt` are fixed.
- `Srt.fin` and `Srt.set` are well-formed sorts, and no term constructor or literal produces elements of these sorts; the sort table of the parser does not accept `Fin(n)` or `Set(A)` surface syntax either.
- String literals exist only in surface metadata (axiom metadata values, sorry fields) and never as terms: `Lit` has no string constructor.
- No universe constraints are recorded: `Srt.fin n` is formed for every `Nat` argument with no bound check attached to the type. The context parameter of the sort checker is the reserved hook for future constraints.
- `Env.lookup` resolves by exact string equality with first-occurrence-wins semantics; there is no namespace resolution, shadowing analysis, or normalization.
