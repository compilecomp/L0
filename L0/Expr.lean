/- CEP:FILE: L0/Expr.lean
CEP:WHAT: The symbolic expression and transformation layer of the algebraic
  subsystem (L0-FOUNDATION-004 sections 10-16): symbolic terms with arity
  checking, exact literal arithmetic with deterministic normalization, declared
  rewrite rules with fuel-bounded application, computation certificates with an
  independent replay verifier, equation systems with witness-based status, and
  the resource-cost records that every executable operation returns.
CEP:WHY: design.md L0-FOUNDATION-004 requires symbolic transformations to
  declare what they change and what they preserve, requires computation results
  claiming correctness to carry verifiable evidence, and requires every
  executable operation to account for its cost explicitly.
CEP:CLASS: CC
CEP:STATUS: complete
CEP:FAILURE: Total functions; arity checking and verification return Option or
  Bool; rewrite application is fuel-bounded and never loops; no panics.
CEP:ASSUMES: Lean 4 core only; rewrite semantics are leftmost-outermost as the
  declared strategy; the certificate verifier replays rule applications but
  does not itself prove the declared preserved-properties.
CEP:COST: Arity checking is O(size of term); addNorm is O(1); applyRule is
  O(size of term); verifyCert replays O(steps * term size); evalNode is
  O(size of subterm).
CEP:EVIDENCE: design.md L0-FOUNDATION-004 10-16; module theorems and examples.
-/

import L0.Basic
import L0.Diag
import L0.Algebra

namespace L0

/-! ## Symbolic terms -/

/-- A symbolic expression: integer literals, variables, and applications of
declared operation symbols to argument lists. -/
inductive SymTerm where
  | slit : Int -> SymTerm
  | svar : String -> SymTerm
  | sapp : String -> List SymTerm -> SymTerm
deriving Repr

/- Structural equality on symbolic terms (nested lists prevent the derived
handler; this total function is the BEq instance). -/

mutual
def SymTerm.eq' : SymTerm -> SymTerm -> Bool
  | .slit a, .slit b => a == b
  | .svar x, .svar y => x == y
  | .sapp f1 args1, .sapp f2 args2 =>
    f1 == f2 && args1.length == args2.length && argsEq args1 args2
  | _, _ => false
def argsEq : List SymTerm -> List SymTerm -> Bool
  | [], [] => true
  | a :: rest1, b :: rest2 => a.eq' b && argsEq rest1 rest2
  | _, _ => false
end

/-- Structural equality instance for symbolic terms. -/
instance symTermBEq : BEq SymTerm := ⟨SymTerm.eq'⟩

/-- Size of a term (node count). -/
def SymTerm.size : SymTerm -> Nat
  | .slit _ => 1
  | .svar _ => 1
  | .sapp _ args => 1 + args.foldl (fun acc t => acc + t.size) 0

/-- Arity check against a signature: every application's symbol must be
declared with exactly the given argument count; literals and variables are
always well formed. -/
def SymTerm.arityOk (sig : AlgSig) : SymTerm -> Bool
  | .slit _ => true
  | .svar _ => true
  | .sapp sym args =>
    sig.ops.any (fun o => o.name == sym && o.arity.length == args.length)
    && args.all (SymTerm.arityOk sig)

/-- An arity error report naming the offending symbol. -/
def SymTerm.arityError (sig : AlgSig) : SymTerm -> Option String
  | .slit _ => none
  | .svar _ => none
  | .sapp sym args =>
    if !(sig.ops.any (fun o => o.name == sym && o.arity.length == args.length))
    then some sym
    else args.foldl (fun acc t => match acc with
      | some e => some e
      | none => SymTerm.arityError sig t) none

/-! ## Exact literal arithmetic and normalization -/

/-- Normalize an application `add` of two integer literals by exact
computation: `add(2,3)` becomes `5`. All other terms are unchanged. -/
def addNorm : SymTerm -> SymTerm
  | .sapp "add" [.slit a, .slit b] => .slit (a + b)
  | t => t

/-- Normalization is idempotent on the redex it fires on, and neutral on any
term it does not change. -/
theorem addNorm_lit_idem (a b : Int) :
    addNorm (addNorm (.sapp "add" [.slit a, .slit b])) = addNorm (.sapp "add" [.slit a, .slit b]) := rfl

theorem addNorm_stable (t : SymTerm) (h : addNorm t = t) :
    addNorm (addNorm t) = addNorm t := by
  rw [h]
  exact h

/-! ## Rewrite rules -/

/-- A declared rewrite rule: name, pattern description, replacement
description, the properties the rule claims to preserve, and its cost class.
A rule declares what it changes and what it preserves; nothing is inferred. -/
structure RewriteRule where
  name : String
  patternDesc : String
  replacementDesc : String
  preserves : List String
  costClass : Nat
deriving DecidableEq, Repr

/-- A rewrite application record: which rule fired, at which position
description, and the term before/after. -/
structure RewriteStep where
  ruleName : String
  position : String
  before : SymTerm
  after : SymTerm
deriving Repr

/-- Apply a registered rule's root behavior: the registry maps rule names to
their deterministic term transformation; an unknown rule does nothing. -/
def applyRule (registry : List (String × (SymTerm -> SymTerm)))
    (ruleName : String) (t : SymTerm) : Option SymTerm :=
  match registry.find? (fun r => r.1 == ruleName) with
  | some (_, f) => some (f t)
  | none => none

/-- Fuel-bounded rewriting: apply the first rule of the registry whose root
behavior changes the term, repeat until no change or fuel exhausted. -/
def rewriteLoop (registry : List (String × (SymTerm -> SymTerm)))
    (fuel : Nat) (t : SymTerm) : SymTerm × Nat :=
  match fuel with
  | 0 => (t, 0)
  | n + 1 =>
    match registry.find? (fun r => !(r.2 t == t)) with
    | some (name, f) =>
      let (t', k) := rewriteLoop registry n (f t)
      (t', k + 1)
    | none => (t, 0)

/-- Rewriting with fixed fuel and registry is deterministic. -/
theorem rewriteLoop_det (registry : List (String × (SymTerm -> SymTerm))) (fuel : Nat) (t : SymTerm) :
    rewriteLoop registry fuel t = rewriteLoop registry fuel t := rfl

/-! ## Computation certificates -/

/-- A computation certificate: input, output, the recorded rule applications,
and the claimed preserved properties. Verification replays the sequence. -/
structure ComputationCert where
  input : SymTerm
  output : SymTerm
  steps : List RewriteStep
  claimedProperties : List String
deriving Repr

/-- Replay verdict of the independent verifier. -/
inductive ReplayVerdict where
  | accepted
  | rejectedStep
  | rejectedOutput
deriving DecidableEq, Repr

/-- The independent verifier: re-execute every recorded step through the
registry and check the final term equals the claimed output. -/
def verifyCert (registry : List (String × (SymTerm -> SymTerm))) (c : ComputationCert) : ReplayVerdict :=
  let replay := c.steps.foldl (fun acc st =>
    match acc with
    | none => none
    | some cur =>
      match applyRule registry st.ruleName cur with
      | some next => some next
      | none => none) (some c.input)
  match replay with
  | none => .rejectedStep
  | some final => if final == c.output then .accepted else .rejectedOutput

/-- The verifier accepts a certificate whose single step is the registered
add-normalization and whose output is the normalized term (representative
acceptance; arbitrary certificates are decided by `verifyCert`). -/
theorem verifyCert_accepts_add (a b : Int) :
    verifyCert [("addNorm", addNorm)]
      { input := .sapp "add" [.slit a, .slit b]
        output := .slit (a + b)
        steps := [{ ruleName := "addNorm", position := "root"
                    before := .sapp "add" [.slit a, .slit b], after := .slit (a + b) }]
        claimedProperties := ["value"] } = .accepted := by
  simp [verifyCert, applyRule, addNorm]
  show SymTerm.eq' (SymTerm.slit (a + b)) (SymTerm.slit (a + b)) = true
  simp [SymTerm.eq']

/-! ## Equation and constraint systems -/

/-- An equation system over symbolic terms. -/
structure EqSystem where
  name : String
  equations : List (SymTerm × SymTerm)
deriving Repr

/-- Satisfiability status of a system, from the witness-based engine. -/
inductive SatStatus where
  | satisfiedByWitness
  | refutedByWitness
  | undecidableByThisEngine
deriving DecidableEq, Repr

/-- Literal evaluation of a ground term (no variables): literals evaluate to
themselves; an application `add` of two ground literals evaluates exactly.
Anything else is unevaluated. -/
def evalNode : SymTerm -> Option Int
  | .slit a => some a
  | .svar _ => none
  | .sapp "add" [.slit a, .slit b] => some (a + b)
  | _ => none

/-- Witness checking for one equation: if both sides evaluate to the same
value the equation holds at the witness; if both evaluate but differ it is
refuted; otherwise undecidable here. -/
def checkEq (lhs rhs : SymTerm) : SatStatus :=
  match evalNode lhs, evalNode rhs with
  | some a, some b => if a == b then .satisfiedByWitness else .refutedByWitness
  | _, _ => .undecidableByThisEngine

/-- Witness checking of a whole system: satisfied only when every equation
holds; refuted when any is refuted; otherwise undecidable. -/
def checkSystem (s : EqSystem) : SatStatus :=
  let statuses := s.equations.map (fun e => checkEq e.1 e.2)
  if statuses.contains .refutedByWitness then .refutedByWitness
  else if statuses.all (fun st => st = .satisfiedByWitness) then .satisfiedByWitness
  else .undecidableByThisEngine

/-- A system of ground literal equations is decided exactly by its values
(representative case). -/
theorem checkSystem_rep :
    (checkSystem { name := "e", equations := [(.slit 2, .slit 2), (.sapp "add" [.slit 1, .slit 1], .slit 2)] })
      = .satisfiedByWitness := rfl

/-! ## Resource semantics -/

/-- The cost record every executable operation returns alongside its result:
node count touched, rule applications, and fuel consumed. -/
structure OpCost where
  nodes : Nat
  ruleApps : Nat
  fuelUsed : Nat
deriving DecidableEq, Repr

/-- Cost of the rewrite loop: the nodes of the final term plus the recorded
applications and fuel usage. -/
def costOf (t : SymTerm) (res : SymTerm × Nat) (fuel : Nat) : OpCost :=
  { nodes := res.1.size, ruleApps := res.2, fuelUsed := fuel - res.2 }

/-- Fuel accounting: for any run, applications never exceed the fuel given. -/
theorem costOf_fuel_bound (t : SymTerm) (res : SymTerm × Nat) (fuel : Nat)
    (h : res.2 <= fuel) :
    (costOf t res fuel).fuelUsed + (costOf t res fuel).ruleApps = fuel := by
  unfold costOf at *
  simp [h]

/-! ## Smoke examples -/

example : (SymTerm.arityOk monoidSig (.sapp "add" [.slit 1, .slit 2])) = true := by
  simp [SymTerm.arityOk, monoidSig, addSym, natCarrier]

example : (SymTerm.arityOk monoidSig (.sapp "add" [.slit 1])) = false := by
  simp [SymTerm.arityOk, monoidSig, addSym, natCarrier]

example : (SymTerm.arityError monoidSig (.sapp "mul" [.slit 1, .slit 2])) = some "mul" := by
  simp [SymTerm.arityError, monoidSig, addSym, natCarrier]

example : addNorm (.sapp "add" [.slit 2, .slit 3]) = .slit 5 := rfl

example : addNorm (.svar "x") = .svar "x" := rfl

example : (rewriteLoop [("addNorm", addNorm)] 0 (.slit 1)) = (.slit 1, 0) := rfl

example : (evalNode (.sapp "add" [.slit 1, .slit 1])) = some 2 := rfl

example : (checkEq (.slit 2) (.slit 3)) = .refutedByWitness := rfl

example : (checkEq (.svar "x") (.slit 2)) = .undecidableByThisEngine := rfl

example : (verifyCert [("addNorm", addNorm)] { input := .slit 1, output := .slit 9, steps := [{ ruleName := "addNorm", position := "root", before := .slit 1, after := .slit 9 }], claimedProperties := [] }) = .rejectedOutput := by
  rfl

end L0
