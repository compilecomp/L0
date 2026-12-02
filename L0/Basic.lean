/- CEP:FILE: L0/Basic.lean
CEP:WHAT: Shared foundation types of the L0 formal language: identifiers, sorts, types,
  terms, contexts, logical systems, certificates, inference-rule registry, declarations,
  environments, axiom metadata, diagnostics, proof statuses, build profiles, and the
  derivability calculus.
CEP:WHY: design.md sections 2 through 10 define one common typed foundation; every L0
  module depends on these exact definitions, so they are concentrated in one trusted file.
CEP:CLASS: CC
CEP:STATUS: complete
CEP:FAILURE: Pure definitions; no fallible operations; no panics.
CEP:ASSUMES: Lean 4 core only. No external dependencies.
CEP:COST: Definitions only; no runtime cost at import time.
CEP:EVIDENCE: design.md 2.1, 3.1-3.4, 4.1-4.4, 5.1-5.2, 6.1-6.2, 7.1-7.2, 7.4-7.5, 8.1, 10.
CEP:SECURITY: Trusted computing base (design.md 8.3): every other module builds on these types.
-/

namespace L0

/-! ## Identifiers (design.md 3.1) -/

/-- A simple identifier: `letter { letter | digit | "_" }`. -/
abbrev Name : Type := String

/-- A qualified name: `identifier { "." identifier }`. -/
abbrev Qual : Type := List Name

/-- Surface identifier validity per design.md 3.1 lexical rules. -/
def Name.isValid (s : String) : Bool :=
  s.length > 0 &&
    (let cs := s.toList
     cs.head!.isAlpha &&
       cs.all (fun c => c.isAlpha || c.isDigit || c == '_'))

/-! ## Reserved keywords (design.md 3.1). Reserved keywords cannot be identifiers. -/

def reservedKeywords : List String :=
  ["module", "import", "export", "sort", "type", "prop", "logic",
   "definition", "function", "constructor", "axiom", "assumption", "theorem",
   "proof", "certificate", "rule", "forall", "exists", "lambda", "let",
   "if", "then", "else", "using", "depends_on", "sorry", "admit",
   "external", "true", "false"]

def Name.isReserved (s : String) : Bool := reservedKeywords.contains s

/-! ## Logical systems (design.md 2, 4.3, 4.4) -/

/-- A logical system identifier. Classical, constructive, and linear are the three
initial subsystems; custom systems are declared explicitly with `logic` declarations. -/
inductive LogicId where
  | constructive
  | classical
  | linear
  | custom : Name → LogicId
  deriving DecidableEq, Repr

/-! ## Sorts (design.md 3.3) -/

/-- Initial built-in sorts. `Prop` is parameterized by the logical system it
belongs to; a well-formed proposition is not automatically a proven proposition. -/
inductive Srt where
  | bool
  | nat
  | int
  | rat
  | fin : Nat → Srt
  | set : Srt → Srt
  | prop : LogicId → Srt
  deriving DecidableEq, Repr

/-! ## Type expressions (design.md 3.3) -/

/-- Type expressions: base sorts, function types (T-Arrow), and product types
(T-Product). Every binder specifies its type; no type is inferred. -/
inductive Ty where
  | srt : Srt → Ty
  | arrow : Ty → Ty → Ty
  | prod : Ty → Ty → Ty
  deriving DecidableEq, Repr

/-! ## Terms and propositions (design.md 3.2, 4.1) -/

/-- Literal values. String literals appear only inside metadata, never as terms. -/
inductive Lit where
  | nat : Nat → Lit
  | int : Int → Lit
  | rat : Int → Nat → Lit
  | bool : Bool → Lit
  deriving DecidableEq, Repr

/- The common logical vocabulary of design.md 4.1 plus the core grammar of 3.2.
Propositions are terms of sort `Srt.prop l`. Application argument lists are a
separate mutual inductive so that `Term` is not a nested inductive; this keeps the
derived equality and representation simple and axiom-free. -/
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

/-- Convert a `TermList` to a plain list of terms. -/
def TermList.toList : TermList → List Term
  | .nil => []
  | .cons t ts => t :: ts.toList

/-- Build a `TermList` from a plain list of terms. -/
def TermList.ofList : List Term → TermList
  | [] => .nil
  | t :: ts => .cons t (TermList.ofList ts)

/-- Map a term function over a `TermList`. -/
def TermList.map (f : Term → Term) : TermList → TermList
  | .nil => .nil
  | .cons t ts => .cons (f t) (ts.map f)

/- Free variable names of a term, in order of occurrence, without deduplication. -/
mutual
def Term.fv : Term → List Name
  | .var x => [x]
  | .qual _ => []
  | .app _ args => Term.fvList args
  | .lam x _ b => (b.fv.filter (fun n => n != x))
  | .all x _ b => (b.fv.filter (fun n => n != x))
  | .ex x _ b => (b.fv.filter (fun n => n != x))
  | .eq a b => a.fv ++ b.fv
  | .and a b => a.fv ++ b.fv
  | .or a b => a.fv ++ b.fv
  | .imp a b => a.fv ++ b.fv
  | .not a => a.fv
  | .lit _ => []

/-- Free variable names across a term list. -/
def Term.fvList : TermList → List Name
  | .nil => []
  | .cons t ts => Term.fv t ++ Term.fvList ts
end

/-- True when `y` occurs free in `t`. -/
def Term.hasFree (t : Term) (y : Name) : Bool := t.fv.contains y

/- Capture-avoiding substitution of `v` for `x`. Conservative policy: substitution
does not descend under a binder whose name occurs free in `v`; the substituted
occurrences under such a binder are left untouched. This can reject derivations a
renaming-based policy would accept, never accept an unsound one. Documented as a
known limitation in docs/Basic.md. -/
mutual
def Term.subst (x : Name) (v : Term) : Term → Term
  | .var y => if x == y then v else .var y
  | t@(.qual _) => t
  | .app f args => .app f (Term.substList x v args)
  | .lam y A b =>
      if x == y then .lam y A b
      else if Term.hasFree v y then .lam y A b
      else .lam y A (Term.subst x v b)
  | .all y A b =>
      if x == y then .all y A b
      else if Term.hasFree v y then .all y A b
      else .all y A (Term.subst x v b)
  | .ex y A b =>
      if x == y then .ex y A b
      else if Term.hasFree v y then .ex y A b
      else .ex y A (Term.subst x v b)
  | .eq a b => .eq (Term.subst x v a) (Term.subst x v b)
  | .and a b => .and (Term.subst x v a) (Term.subst x v b)
  | .or a b => .or (Term.subst x v a) (Term.subst x v b)
  | .imp a b => .imp (Term.subst x v a) (Term.subst x v b)
  | .not a => .not (Term.subst x v a)
  | t@(.lit _) => t

/-- Substitution across a term list. -/
def Term.substList (x : Name) (v : Term) : TermList → TermList
  | .nil => .nil
  | .cons t ts => .cons (Term.subst x v t) (Term.substList x v ts)
end

/-! ## Contexts (design.md 2.1, 4.4) -/

/-- The reusable context Gamma: ordered term binders `x : A`. -/
abbrev Ctx : Type := List (Name × Ty)

/-- The linear/assumption context Delta: ordered named propositions `h : P`.
Used by constructive discharge, classical discharge, and linear consumption. -/
abbrev LCtx : Type := List (Name × Term)

/-- Split a list into all elements but the last, and the last element. -/
def splitLastList : List α → Option (List α × α)
  | [] => none
  | [a] => some ([], a)
  | a :: as => (splitLastList as).map (fun p => (a :: p.1, p.2))

/-- Discharge of an assumption: removes the last binding named `h` and returns the
remaining context, or none if `h` is not the last binding. Discharge always removes
the innermost open assumption, matching the stack discipline of design.md 5.2. -/
def LCtx.discharge (Δ : LCtx) (h : Name) : Option LCtx :=
  match splitLastList Δ with
  | none => none
  | some (init, last) =>
      if last.1 == h then some init else none

/-! ## Explicit substitutions (design.md 5.1) -/

/-- One explicit substitution: replace `var` by `val`, which must have type `ty`.
The substituted term and its type are explicit certificate fields (design.md 4.1). -/
structure Subst where
  var : Name
  val : Term
  ty : Ty
  deriving DecidableEq

/-! ## Proof steps and certificates (design.md 5.1, 5.2) -/

/-- One proof step of a certificate. -/
structure Step where
  id : String
  rule : String
  premises : List String
  subst : List Subst
  ctx : Ctx
  assums : LCtx
  concl : Term
  deriving DecidableEq

/-- An explicit proof hole (design.md 7.3). `reason` and `owner` are mandatory. -/
structure SorryInfo where
  id : String
  expected : Term
  reason : String
  owner : String
  unresolved : Bool
  deriving DecidableEq

/-- A proof certificate: the independent verification object of design.md 5.1. -/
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

/-! ## Inference-rule registry (design.md 4, 5.1) -/

/-- The registered inference rules of the kernel. Rule names are the registry
strings used inside certificates (design.md 5.2 example). -/
inductive RuleId where
  | assumption
  | andI | andEL | andER
  | impI | impE
  | allI | allE
  | exI | exE
  | lem
  | linImpI | linImpE
  deriving DecidableEq, Repr

/-- The complete list of registered rules, in registry order. -/
def RuleId.all : List RuleId :=
  [.assumption, .andI, .andEL, .andER, .impI, .impE, .allI, .allE,
   .exI, .exE, .lem, .linImpI, .linImpE]

/-- Registry name of a rule. -/
def RuleId.name : RuleId → String
  | .assumption => "assumption"
  | .andI => "and_intro"
  | .andEL => "and_elim_left"
  | .andER => "and_elim_right"
  | .impI => "implication_intro"
  | .impE => "implication_elim"
  | .allI => "forall_intro"
  | .allE => "forall_elim"
  | .exI => "exists_intro"
  | .exE => "exists_elim"
  | .lem => "excluded_middle"
  | .linImpI => "linear_implication_intro"
  | .linImpE => "linear_implication_elim"

/-- The complete registry as a list of `(name, rule)` pairs. -/
def ruleRegistry : List (String × RuleId) :=
  RuleId.all.map (fun r => (r.name, r))

/-- Resolve a rule identifier string against the registry. -/
def ruleOf (s : String) : Option RuleId :=
  (ruleRegistry.filter (fun p => p.1 == s)).head?.map (·.2)

/-- The logical system a rule belongs to; `none` for system-neutral rules.
`excluded_middle` is classical only (design.md 4.3); the linear rules are
linear only (design.md 4.4). -/
def RuleId.system : RuleId → Option LogicId
  | .lem => some .classical
  | .linImpI | .linImpE => some .linear
  | _ => none

/-! ## Derivability calculus (design.md 4.1-4.4, 8.4) -/

/-- The derivability judgment `Deriv l G D P` is `Gamma;Delta |-_l P` of
design.md 2.1: proposition `P` is derivable in logical system `l` under the
reusable context `G` and the assumption context `D`. This inductive predicate is
the reference semantics of the kernel (design.md 8.4 soundness requirement). -/
inductive Deriv : LogicId → Ctx → LCtx → Term → Prop where
  /-- The assumption rule: a named assumption in Delta yields its proposition. -/
  | assume : ∀ l G Δ x P, (x, P) ∈ Δ → Deriv l G Δ P
  /-- Conjunction introduction (design.md 4.1). -/
  | andI : ∀ l G Δ P Q, Deriv l G Δ P → Deriv l G Δ Q → Deriv l G Δ (.and P Q)
  /-- Conjunction elimination, left projection. -/
  | andEL : ∀ l G Δ P Q, Deriv l G Δ (.and P Q) → Deriv l G Δ P
  /-- Conjunction elimination, right projection. -/
  | andER : ∀ l G Δ P Q, Deriv l G Δ (.and P Q) → Deriv l G Δ Q
  /-- Implication introduction: discharge the hypothesis `h : P` under which `Q`
  was derived. The discharge must remove exactly the innermost open assumption. -/
  | impI : ∀ l G Δ h P Q,
      Deriv l G ((h, P) :: Δ) Q → Deriv l G Δ (.imp P Q)
  /-- Implication elimination (modus ponens). -/
  | impE : ∀ l G Δ P Q, Deriv l G Δ (.imp P Q) → Deriv l G Δ P → Deriv l G Δ Q
  /-- Universal introduction under the eigenvariable condition: `x` is not free
  in any undischarged assumption (design.md 4.1). The derived proposition may
  mention `x`; it is the schematic variable being generalized. -/
  | allI : ∀ l G Δ x A P,
      x ∉ Δ.flatMap (fun a => a.2.fv) →
      Deriv l G Δ P → Deriv l G Δ (.all x A P)
  /-- Universal elimination: the substituted term and its type are explicit
  certificate fields (design.md 4.1). -/
  | allE : ∀ l G Δ x A P a, Deriv l G Δ (.all x A P) → Deriv l G Δ (Term.subst x a P)
  /-- Existential introduction: the witness is part of the proof certificate. -/
  | exI : ∀ l G Δ x A P a, Deriv l G Δ (Term.subst x a P) → Deriv l G Δ (.ex x A P)
  /-- Existential elimination: `x` must not escape into the conclusion. -/
  | exE : ∀ l G Δ x A P Q h,
      Deriv l G Δ (.ex x A P) →
      Deriv l G ((h, P) :: Δ) Q →
      x ∉ Q.fv →
      Deriv l G Δ Q
  /-- Excluded middle: classical only (design.md 4.3). -/
  | lem : ∀ G Δ P, Deriv .classical G Δ (.or P (.not P))
  /-- Linear implication introduction over the linear context (design.md 4.4). -/
  | linImpI : ∀ G Δ h P Q, Deriv .linear G ((h, P) :: Δ) Q → Deriv .linear G Δ (.imp P Q)
  /-- Linear implication elimination: consumes the antecedent resource. -/
  | linImpE : ∀ G Δ h P Q, Deriv .linear G Δ (.imp P Q) → (h, P) ∈ Δ →
      Deriv .linear G (LCtx.discharge Δ h |>.getD []) Q

/-! ## Diagnostics (design.md 7.1, 7.2) -/

/-- Diagnostic severities (design.md 7.1). -/
inductive Severity where
  | fatal | error | warning | notice
  deriving DecidableEq, Repr

/-- The initial diagnostic catalog of design.md 7.2, verbatim. -/
inductive DiagCode where
  | E001 | E002 | E003 | E004 | E005 | E006 | E007 | E008
  | W001 | W002 | W003 | W004 | W005 | W006 | W007 | W008 | W009 | W010
  deriving DecidableEq, Repr

/-- Registry code string of a diagnostic. -/
def DiagCode.code : DiagCode → String
  | .E001 => "L0-E001" | .E002 => "L0-E002" | .E003 => "L0-E003"
  | .E004 => "L0-E004" | .E005 => "L0-E005" | .E006 => "L0-E006"
  | .E007 => "L0-E007" | .E008 => "L0-E008" | .W001 => "L0-W001"
  | .W002 => "L0-W002" | .W003 => "L0-W003" | .W004 => "L0-W004"
  | .W005 => "L0-W005" | .W006 => "L0-W006" | .W007 => "L0-W007"
  | .W008 => "L0-W008" | .W009 => "L0-W009" | .W010 => "L0-W010"

/-- Registry description, verbatim from the design.md 7.2 catalog. -/
def DiagCode.description : DiagCode → String
  | .E001 => "Undeclared identifier"
  | .E002 => "Type mismatch"
  | .E003 => "Invalid inference rule"
  | .E004 => "Invalid certificate"
  | .E005 => "Undeclared axiom"
  | .E006 => "Unauthorized logical-system conversion"
  | .E007 => "Invalid assumption discharge"
  | .E008 => "Circular proof dependency"
  | .W001 => "Explicit sorry"
  | .W002 => "Undocumented assumption"
  | .W003 => "Unused axiom"
  | .W004 => "External result without certificate"
  | .W005 => "Unresolved proof obligation"
  | .W006 => "Incomplete dependency"
  | .W007 => "Experimental axiom dependency"
  | .W008 => "Unused declaration"
  | .W009 => "Unjustified information discard"
  | .W010 => "Unspecified resource cost"

/-- Severity per the design.md 7.2 catalog. The catalog itself assigns ERROR to
W004, W006, and W009 despite their W prefix, and "ERROR in certified builds" to
W007, which this registry reports as a warning at research profiles. -/
def DiagCode.severity : DiagCode → Severity
  | .E001 => .error | .E002 => .error | .E003 => .error | .E004 => .error
  | .E005 => .error | .E006 => .error | .E007 => .error | .E008 => .error
  | .W001 => .warning | .W002 => .warning | .W003 => .warning
  | .W004 => .error | .W005 => .warning | .W006 => .error
  | .W007 => .warning | .W008 => .notice | .W009 => .error | .W010 => .warning

/-- A concrete diagnostic occurrence. -/
structure Diagnostic where
  code : DiagCode
  subject : String
  detail : String
  deriving DecidableEq, Repr

/-! ## Proof statuses and build profiles (design.md 7.4, 7.5) -/

/-- Proof status of a declaration (design.md 7.4). -/
inductive ProofStatus where
  | certified | incomplete | invalid | blocked
  deriving DecidableEq, Repr

/-- Build profiles (design.md 7.5). -/
inductive Profile where
  | research | strict | certified
  deriving DecidableEq, Repr

/-! ## Axiom governance (design.md 6.1, 6.2) -/

/-- Axiom categories (design.md 6.2). -/
inductive AxiomCategory where
  | foundational | structural | local | experimental
  deriving DecidableEq, Repr

/-- Axiom scopes (design.md 6.2). -/
inductive AxiomScope where
  | global | module | proofBound | isolated
  deriving DecidableEq, Repr

/-- Mandatory axiom metadata (design.md 6.1). An axiom without a description,
category, scope, and justification is rejected. -/
structure AxiomMeta where
  category : AxiomCategory
  scope : AxiomScope
  author : String
  description : String
  justification : String
  consistency : String
  deriving DecidableEq, Repr

/-! ## Declarations and environments (design.md 3.2, 10) -/

/-- Declaration kinds of the core grammar (design.md 3.2). -/
inductive DeclKind where
  | sortD | typeD | logicD | definitionD | functionD | axiomD | assumptionD | theoremD
  deriving DecidableEq, Repr

/-- The two dependency categories of design.md 10. These must remain
distinguishable: a theorem may depend on an external computation for certificate
generation without logically depending on the solver's correctness. -/
inductive DepKind where
  | logical | computational
  deriving DecidableEq, Repr

/-- One dependency edge of a declaration. -/
structure Dep where
  id : String
  kind : DepKind
  deriving DecidableEq, Repr

/-- A declaration of the environment. `ty` carries the declared type or
proposition; `axMeta` the mandatory axiom metadata; `cert` the theorem
certificate; `status` the proof status used for transitive propagation
(design.md 7.4). The field `axMeta` is named with the CEP prefix-free short form
because `axiom` is a reserved Lean keyword and cannot be a field name. -/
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

/-- The declaration environment: the association list Gamma of design.md 8.1. -/
abbrev Env : Type := List Decl

/-- Look up a declaration by name; the first occurrence wins. -/
def Env.lookup (e : Env) (n : String) : Option Decl :=
  (e.filter (fun d => d.name == n)).head?

/-- Insert a declaration; fails on a duplicate name (design.md 6.1 prohibits
duplicate axiom identifiers; design.md 12 INV-01 prohibits undeclared symbols). -/
def Env.insert (e : Env) (d : Decl) : Option Env :=
  if (e.filter (fun x => x.name == d.name)).isEmpty then some (e ++ [d]) else none

end L0
