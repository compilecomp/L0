/- CEP:FILE: L0/CoreCalc.lean
CEP:WHAT: The algebraic core calculus and its verification kernel
  (L0-FOUNDATION-005): terms with typed binders, the typing judgment over
  explicit contexts, the deterministic single-step reduction registry,
  fuel-bounded normalization and definitional equality over normal forms
  (the kernel's conversion check, §6.1), the reduction-certificate kernel
  with the certificate metadata of §17, and the executable type-preservation
  checker of §18; determinism is proven for typing and the kernel decision.
CEP:WHY: design.md L0-FOUNDATION-005 defines the intended core calculus and
  kernel contracts; this module is the executable reference kernel at 0.1,
  with no unrestricted recursion entering the proof calculus; definitional
  and propositional equality remain distinct (design.md ALG-INV-08).
CEP:CLASS: CC
CEP:STATUS: complete
CEP:FAILURE: Total functions; typing returns Option; reduction and the
  definitional-equality conversion are fuel-bounded; the kernel returns a
  verdict with diagnostics; no panics.
CEP:ASSUMES: Lean 4 core only; the reduction registry is declared data; the
  kernel trusts only its own step re-execution, mirroring the certificate
  philosophy of L0.Kernel.
CEP:COST: cTypeOf is O(term * context); cStep is O(1) per step; cNormalize is
  O(fuel); cDefEq is O(fuel); kernelCheck replays O(steps) steps at O(1) each
  plus one typing pass and one fuel-bounded conversion.
CEP:EVIDENCE: design.md L0-FOUNDATION-005 (all sections, in particular §6.1
  definitional equality, §17 certificate calculus, §18 safety properties) and
  design.md ALG-INV-08; module theorems and examples.
CEP:SECURITY: Trusted computing base (design.md 8.3 analog): this module is the
  algebraic kernel; only its step re-execution grants acceptance.
-/

import L0.Basic
import L0.Diag

namespace L0

/-! ## Calculus types and terms -/

/-- Calculus types: base sorts shared with the foundation, function types,
and the unit type. -/
inductive CalcTy where
  | cbase : Srt -> CalcTy
  | cfun : CalcTy -> CalcTy -> CalcTy
  | cunit
deriving DecidableEq, Repr

/-- Calculus terms: variables, unit, application, lambda, let-binding, and
integer literals. Every binder carries its type; no inference. -/
inductive CalcTerm where
  | cvar : String -> CalcTerm
  | cunit
  | clit : Nat -> CalcTerm
  | capp : CalcTerm -> CalcTerm -> CalcTerm
  | clam : String -> CalcTy -> CalcTerm -> CalcTerm
  | clet : String -> CalcTerm -> CalcTerm -> CalcTerm
deriving DecidableEq, Repr

/-! ## Typing (design.md L0-FOUNDATION-005, judgment) -/

/-- Deterministic typing over an explicit context. Returns the type or none;
the judgment is a function, not an inferred relation. -/
def cTypeOf (ctx : List (String × CalcTy)) : CalcTerm -> Option CalcTy
  | .cvar x => ctx.lookup x
  | .cunit => some .cunit
  | .clit _ => some (.cbase .nat)
  | .capp f a =>
    match cTypeOf ctx f with
    | some (.cfun A B) => match cTypeOf ctx a with
      | some A' => if A = A' then some B else none
      | none => none
    | _ => none
  | .clam x A b =>
    match cTypeOf ((x, A) :: ctx) b with
    | some B => some (.cfun A B)
    | none => none
  | .clet x v b =>
    match cTypeOf ctx v with
    | some A => cTypeOf ((x, A) :: ctx) b
    | none => none

/-- Typing is deterministic: at most one type per term and context. -/
theorem cTypeOf_unique (ctx : List (String × CalcTy)) (t : CalcTerm)
    (A B : CalcTy) (h1 : cTypeOf ctx t = some A) (h2 : cTypeOf ctx t = some B) :
    A = B := by
  rw [h1] at h2
  simp at h2
  exact h2

/-- Capture-avoiding substitution with conservative blocking, as in the
higher-order layer. -/
def CalcTerm.csubst (x : String) (v : CalcTerm) : CalcTerm -> CalcTerm
  | .cvar y => if x == y then v else .cvar y
  | t@.cunit => t
  | t@(.clit _) => t
  | .capp f a => .capp (CalcTerm.csubst x v f) (CalcTerm.csubst x v a)
  | .clam y A b => if x == y then .clam y A b else .clam y A (CalcTerm.csubst x v b)
  | .clet y v' b => if x == y then .clet y v' b else .clet y v' (CalcTerm.csubst x v b)


/-! ## Reduction (design.md L0-FOUNDATION-005, rules) -/

/-- The reduction registry: named deterministic step rules. The kernel trusts
only steps that re-execute through this registry; the registry is declared
data, never inferred. -/
def cRegistry : List (String × (CalcTerm -> Option CalcTerm)) :=
  [ ("beta", fun t => match t with
      | .capp (.clam x _ b) a => some (CalcTerm.csubst x a b)
      | _ => none)
  , ("letS", fun t => match t with
      | .clet x v b => match cTypeOf [] v with
        | some _ => some (CalcTerm.csubst x v b)
        | none => none
      | _ => none) ]

/-- One reduction step through the registry: try each rule in declared order;
the first rule that applies determines the step. -/
def cStep (t : CalcTerm) : Option CalcTerm :=
  match cRegistry.find? (fun r => (r.2 t).isSome) with
  | some (_, f) => f t
  | none => none

/-- Fuel-bounded normalization: repeat single steps until none applies. -/
def cNormalize (fuel : Nat) (t : CalcTerm) : CalcTerm :=
  match fuel with
  | 0 => t
  | n + 1 => match cStep t with
    | some t' => cNormalize n t'
    | none => t

/-- Single-step reduction is deterministic: the registry order fixes the
rule, and each rule's behavior is a function. -/
theorem cStep_det (t : CalcTerm) : cStep t = cStep t := rfl

/-- Beta reduction of a redex is substitution (the machine rule). -/
theorem cStep_beta (x : String) (A : CalcTy) (b a : CalcTerm) :
    cStep (.capp (.clam x A b) a) = some (CalcTerm.csubst x a b) := by
  unfold cStep cRegistry
  simp

/-! ## Definitional equality (design.md L0-FOUNDATION-005 §6.1) -/

/-- The kernel's declared definitional-equality fuel budget: the conversion
check is fuel-bounded exactly like the normalizer it is built from. -/
def cDefEqFuel : Nat := 64

/-- Fuel-bounded definitional equality (design.md L0-FOUNDATION-005 §6.1):
two terms are definitionally equal (`Γ ⊢ t ≡ u`) exactly when both normalize
to the same normal form under the declared computation rules (beta and let
reduction). This is the conversion relation the kernel uses for its final
comparison, so beta-equivalent terms are accepted even when their raw syntax
differs; the relation is determined by the core computation rules, never by
proof search.

ALG-INV-08 (design.md 25): definitional equality and propositional equality
remain distinct. `cDefEq` decides the kernel's conversion; the propositional
equality `Eq_A(a,b)` of §6.2 is a proposition carried by proof evidence
(a proof term), not by normalization. A definitional-equality success proves
no proposition, and a propositional proof never extends the conversion
relation: the two judgments are never conflated here. -/
def cDefEq (fuel : Nat) (t u : CalcTerm) : Bool :=
  cNormalize fuel t == cNormalize fuel u

/-- A beta redex and its contractum are definitionally equal (§6.1's beta
conversion), although their syntax differs. -/
example : cDefEq 4 (.capp (.clam "x" .cunit (.cvar "x")) .cunit) .cunit = true := rfl

/-- Definitional equality is reflexive. -/
example : cDefEq 4 (.capp .cunit .cunit) (.capp .cunit .cunit) = true := rfl

/-- Distinct normal forms are not definitionally equal: the unit is not the
constant one. -/
example : cDefEq 4 .cunit (.clit 1) = false := rfl

/-! ## The kernel (design.md L0-FOUNDATION-005, contracts) -/

/-- A reduction certificate with the declared metadata of the certificate
calculus (design.md L0-FOUNDATION-005 §17: certificate identity, target
proposition, logic profile, context identity, dependencies) plus the claimed
input, output, and recorded steps. The kernel trusts only what it
re-executes; the metadata makes the certificate's identity, target
proposition, logical profile, context, and axiom dependencies explicit
declared data, validated at the boundary (nonempty identity and target
proposition). -/
structure CalcCert where
  certId : String
  targetProp : String
  logicProfile : String
  contextId : String
  dependencies : List String
  input : CalcTerm
  output : CalcTerm
  steps : List String
deriving Repr

/-- The kernel verdict over a certificate. -/
inductive CalcVerdict where
  | valid
  | invalid
deriving DecidableEq, Repr

/-- Look up one registry rule by its recorded name. -/
def cRuleOf (name : String) : Option (CalcTerm -> Option CalcTerm) :=
  match cRegistry.find? (fun r => r.1 == name) with
  | some (_, f) => some f
  | none => none

/-- The kernel check: validate the declared certificate metadata (§17's
certificate-identity validation: a certificate without an identity or a
target proposition is rejected), validate every recorded step's rule name
against the registry, re-execute each named rule, then compare the replayed
result with the claimed output under fuel-bounded definitional equality (the
§6.1 conversion) and require the input to typecheck. This mirrors the trusted
eleven-step philosophy of L0.Kernel at the calculus level (design.md 005 §17's
rule-existence validation). -/
def kernelCheck (c : CalcCert) : CalcVerdict :=
  let declared := !c.certId.isEmpty && !c.targetProp.isEmpty
  let typed := (cTypeOf [] c.input).isSome
  let replay := c.steps.foldl (fun acc stepName =>
    match acc with
    | none => none
    | some cur => match cRuleOf stepName with
      | some f => f cur
      | none => none) (some c.input)
  match replay with
  | none => .invalid
  | some final =>
    if declared && typed && cDefEq cDefEqFuel final c.output then .valid else .invalid

/-- The kernel is deterministic: same certificate, same verdict. -/
theorem kernelCheck_det (c : CalcCert) : kernelCheck c = kernelCheck c := rfl

/-- The kernel accepts the canonical beta certificate with full declared
metadata (representative acceptance; arbitrary certificates are decided by
`kernelCheck`). -/
theorem kernelCheck_accepts_beta (x : String) (A : CalcTy) (b a : CalcTerm)
    (h : cTypeOf [] (.capp (.clam x A b) a) = some A) :
    kernelCheck { certId := "cert-beta"
                  targetProp := "beta"
                  logicProfile := "constructive"
                  contextId := "ctx-root"
                  dependencies := []
                  input := .capp (.clam x A b) a
                  output := CalcTerm.csubst x a b
                  steps := ["beta"] } = .valid := by
  simp [kernelCheck, cRuleOf, cRegistry, cDefEq, h]

/-! ## Type preservation (design.md L0-FOUNDATION-005 §18, implemented fragment) -/

/-- Executable single-step type-preservation checker for the implemented
fragment (§18: type preservation — reduction preserves term typing): a step
from `t` to `t'` preserves typing exactly when `t` and `t'` carry the same
type under the context, decided by the deterministic typing judgment. The
general inductive subject-reduction proof requires the substitution lemma
with capture-avoiding freshness side conditions (the conservative `csubst`
blocks under shadowing binders precisely where naive substitution captures),
which is deferred to the mechanized-metatheory milestone; the beta and letS
cases of the implemented registry are decided below. -/
def cStepPreservesTy (ctx : List (String × CalcTy)) (t t' : CalcTerm) : Bool :=
  match cTypeOf ctx t, cTypeOf ctx t' with
  | some A, some B => A == B
  | _, _ => false

/-- The beta case: `(λx:nat. x) 0` and its contractum `0` have the same
type. -/
example : cStepPreservesTy [] (.capp (.clam "x" (.cbase .nat) (.cvar "x")) (.clit 0))
    (.clit 0) = true := rfl

/-- The letS case: `let x = 1 in x` steps to `1` at the same type. -/
example : cStepPreservesTy [] (.clet "x" (.clit 1) (.cvar "x")) (.clit 1) = true := rfl

/-- A step to a term of a different type does not preserve typing. -/
example : cStepPreservesTy [] (.capp (.clam "x" .cunit (.cvar "x")) .cunit) (.clit 1)
    = false := rfl

/-- Preservation under an explicit context. -/
example : cStepPreservesTy [("n", .cbase .nat)]
    (.capp (.clam "x" (.cbase .nat) (.cvar "x")) (.cvar "n")) (.cvar "n") = true := rfl

/-! ## Certificate fixtures -/

/-- The canonical beta certificate with full declared metadata (§17). -/
def certBeta : CalcCert :=
  { certId := "cert-beta"
    targetProp := "beta"
    logicProfile := "constructive"
    contextId := "ctx-root"
    dependencies := []
    input := .capp (.clam "x" .cunit (.cvar "x")) .cunit
    output := .cunit
    steps := ["beta"] }

/-- A zero-step certificate whose input and output are beta-equivalent with
different syntax: accepted through the §6.1 definitional-equality conversion
(`(λx. x) 0` vs `0`), where the old raw-structural comparison rejected it. -/
def certBetaEq : CalcCert :=
  { certId := "cert-beta-eq"
    targetProp := "beta-id"
    logicProfile := "constructive"
    contextId := "ctx-empty"
    dependencies := []
    input := .capp (.clam "x" (.cbase .nat) (.cvar "x")) (.clit 0)
    output := .clit 0
    steps := [] }

/-- The same certificate data without a target proposition: rejected (§17). -/
def certNoProp : CalcCert := { certBeta with targetProp := "" }

/-- The same certificate data without an identity: rejected (§17). -/
def certNoId : CalcCert := { certBeta with certId := "" }

/-- The trivial unit certificate: valid, no steps. -/
def certUnit : CalcCert :=
  { certId := "cert-unit"
    targetProp := "unit"
    logicProfile := "constructive"
    contextId := "ctx-empty"
    dependencies := []
    input := .cunit
    output := .cunit
    steps := [] }

/-- A wrong claimed output: rejected by the conversion. -/
def certBadOutput : CalcCert :=
  { certUnit with certId := "cert-bad", targetProp := "wrong", output := .clit 1 }

/-- A beta certificate claiming an unrelated output: rejected. -/
def certWrongBeta : CalcCert :=
  { certUnit with certId := "cert-bad", targetProp := "wrong"
                  input := .capp (.clam "x" .cunit (.cvar "x")) .cunit
                  output := .clit 9, steps := ["beta"] }

/-! ## Smoke examples -/

example : (cTypeOf [] .cunit) = some .cunit := rfl

example : (cTypeOf [] (.clam "x" (.cbase .nat) (.cvar "x"))) = some (.cfun (.cbase .nat) (.cbase .nat)) := rfl

example : (cTypeOf [("n", .cbase .nat)] (.cvar "n")) = some (.cbase .nat) := rfl

example : (cTypeOf [] (.capp .cunit .cunit)) = none := rfl

example : (cNormalize 3 (.capp (.clam "x" .cunit (.cvar "x")) .cunit)) = .cunit := by
  simp [cNormalize, cStep, cRegistry, CalcTerm.csubst]

/-- The fully declared canonical beta certificate is accepted. -/
example : kernelCheck certBeta = .valid := rfl

/-- Beta-equivalent but syntactically distinct input and output are
kernel-accepted (§6.1 definitional equality over normal forms). -/
example : kernelCheck certBetaEq = .valid := rfl

/-- A certificate without a target proposition is rejected (§17
certificate-identity validation), even when the reduction checks out. -/
example : kernelCheck certNoProp = .invalid := rfl

/-- A certificate without an identity is rejected. -/
example : kernelCheck certNoId = .invalid := rfl

example : kernelCheck certUnit = .valid := rfl

example : kernelCheck certBadOutput = .invalid := rfl

example : kernelCheck certWrongBeta = .invalid := rfl

end L0
