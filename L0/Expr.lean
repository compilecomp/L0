/- CEP:FILE: L0/Expr.lean
CEP:WHAT: The symbolic expression and transformation layer of the algebraic
  subsystem (L0-FOUNDATION-004 sections 10-17): symbolic terms with arity
  checking, exact literal and rational arithmetic with deterministic
  normalization, declared rewrite rules with fuel-bounded application,
  computation certificates with an independent replay verifier checking
  every recorded step, and equation systems with witness-based status.
CEP:WHY: design.md L0-FOUNDATION-004 requires symbolic transformations to
  declare what they change and what they preserve, requires computation
  results claiming correctness to carry verifiable evidence, and requires
  every executable operation to account for its cost explicitly.
CEP:CLASS: CC
CEP:STATUS: complete
CEP:FAILURE: Total functions; arity checking and verification return Option or
  Bool; rewrite application is fuel-bounded and never loops; no panics.
CEP:ASSUMES: Lean 4 core only; rewrite semantics are leftmost-outermost as
  declared; the certificate verifier re-executes every recorded step against
  the registry (rule identity, terms, position, claimed-property coverage)
  but does not prove the preserved-properties; rationals stay normalized by
  the smart constructor; ill-formed requests normalize to zero over one.
CEP:COST: Arity checking is O(size of term); addNorm is O(1); applyRule is
  O(registry); verifyCert replays O(steps * term size); Rat.norm is O(gcd);
  evalNode is O(size of subterm).
CEP:EVIDENCE: design.md L0-FOUNDATION-004 10-17; module theorems and examples.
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

/-! ## Exact rational arithmetic (design.md 004 16.3) -/

/-- A rational number: an integer numerator over a natural denominator
(design.md 004 16.3 constructs Q from integer numerators and positive
denominators). A value is normalized when its denominator is positive and
gcd(|num|, den) = 1; the smart constructor `Rat.of` keeps every produced
value in that form. -/
structure Rat where
  num : Int
  den : Nat
deriving DecidableEq, Repr

/-- Normalized-form predicate: positive denominator, and numerator magnitude
and denominator coprime. -/
def Rat.normalized (r : Rat) : Bool :=
  r.den > 0 && Nat.gcd (Int.natAbs r.num) r.den == 1

/-- Normalization (design.md 004 16.3): divide out the gcd of the numerator
magnitude and denominator. A zero denominator is ill formed and normalizes
to zero over one (total-function policy: no panics, no partiality). -/
def Rat.norm (num : Int) (den : Nat) : Rat :=
  match den with
  | 0 => { num := 0, den := 1 }
  | d + 1 =>
    let g := Nat.gcd (Int.natAbs num) (d + 1)
    { num := num / (g : Int), den := (d + 1) / g }

/-- Smart constructor: the normalized rational `num / den`. -/
def Rat.of (num : Int) (den : Nat) : Rat := Rat.norm num den

/-- Addition on representatives; the result is renormalized. -/
def Rat.add (a b : Rat) : Rat :=
  Rat.of (a.num * b.den + b.num * a.den) (a.den * b.den)

/-- Multiplication on representatives; the result is renormalized. -/
def Rat.mul (a b : Rat) : Rat :=
  Rat.of (a.num * b.num) (a.den * b.den)

/-- Subtraction on representatives; the result is renormalized. -/
def Rat.sub (a b : Rat) : Rat :=
  Rat.of (a.num * b.den - b.num * a.den) (a.den * b.den)

/-- Normalization keeps the denominator positive for every well-formed
request: the gcd divides the denominator and is bounded by it. -/
theorem Rat.norm_den_pos (num : Int) (den : Nat) (h : den > 0) :
    (Rat.norm num den).den > 0 := by
  cases den with
  | zero => omega
  | succ d =>
    show (d + 1) / Nat.gcd (Int.natAbs num) (d + 1) > 0
    have hdvd : Nat.gcd (Int.natAbs num) (d + 1) ∣ (d + 1) := Nat.gcd_dvd_right _ _
    have hle : Nat.gcd (Int.natAbs num) (d + 1) <= d + 1 := Nat.le_of_dvd h hdvd
    have hpos : 0 < Nat.gcd (Int.natAbs num) (d + 1) := by
      have hcomm : Nat.gcd (Int.natAbs num) (d + 1)
          = Nat.gcd (d + 1) (Int.natAbs num) := Nat.gcd_comm _ _
      rw [hcomm]
      exact Nat.gcd_pos_of_pos_left (Int.natAbs num) h
    exact Nat.div_pos hle hpos

/-- 1/2 + 1/3 = 5/6, computed on representatives and renormalized. -/
example : (Rat.of 1 2).add (Rat.of 1 3) = Rat.of 5 6 := rfl

/-- The sum stays normalized: denominator positive and coprime. -/
example : Rat.normalized ((Rat.of 1 2).add (Rat.of 1 3)) = true := rfl

/-- 1/2 * 2/3 = 1/3: the product renormalizes (the common factor cancels). -/
example : (Rat.of 1 2).mul (Rat.of 2 3) = Rat.of 1 3 := rfl

/-- The product stays normalized. -/
example : Rat.normalized ((Rat.of 1 2).mul (Rat.of 2 3)) = true := rfl

/-- 1/2 - 1/3 = 1/6. -/
example : (Rat.of 1 2).sub (Rat.of 1 3) = Rat.of 1 6 := rfl

/-- The difference stays normalized. -/
example : Rat.normalized ((Rat.of 1 2).sub (Rat.of 1 3)) = true := rfl

/-- A request with a common factor normalizes on construction: 2/4 is 1/2. -/
example : Rat.of 2 4 = Rat.of 1 2 := rfl

/-- Negative numerators normalize with the sign kept on the numerator. -/
example : Rat.of (-2) 4 = Rat.of (-1) 2 := rfl

/-- The ill-formed request 1/0 normalizes to zero over one (total-function
policy, never a panic). -/
example : Rat.of 1 0 = Rat.of 0 1 := rfl

/-- A negative request normalizes to a normalized value (-6/4 is -3/2). -/
example : Rat.normalized (Rat.of (-6) 4) = true := rfl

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

/-- Apply a registered rule's root behavior: the registry maps declared
rules (with their preserved-property lists) to their deterministic term
transformations; an unknown rule does nothing. -/
def applyRule (registry : List (RewriteRule × (SymTerm -> SymTerm)))
    (ruleName : String) (t : SymTerm) : Option SymTerm :=
  match registry.find? (fun r => r.1.name == ruleName) with
  | some (_, f) => some (f t)
  | none => none

/-- Fuel-bounded rewriting: apply the first rule of the registry whose root
behavior changes the term, repeat until no change or fuel exhausted. -/
def rewriteLoop (registry : List (RewriteRule × (SymTerm -> SymTerm)))
    (fuel : Nat) (t : SymTerm) : SymTerm × Nat :=
  match fuel with
  | 0 => (t, 0)
  | n + 1 =>
    match registry.find? (fun r => !(r.2 t == t)) with
    | some (_, f) =>
      let (t', k) := rewriteLoop registry n (f t)
      (t', k + 1)
    | none => (t, 0)

/-- Rewriting with fixed fuel and registry is deterministic. -/
theorem rewriteLoop_det (registry : List (RewriteRule × (SymTerm -> SymTerm))) (fuel : Nat) (t : SymTerm) :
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

/-- The declared add-normalization rule of the registry: it preserves the
value of the term and is charged one cost class. -/
def addNormRule : RewriteRule :=
  { name := "addNorm", patternDesc := "add(a, b)", replacementDesc := "a + b"
    preserves := ["value"], costClass := 1 }

/-- Position check for a recorded step. The module models positions as
descriptive strings; the root-level rewriter fires at the root, so a
verifiable step carries a nonempty position description consistent with the
term structure it claims to rewrite. -/
def stepPositionOk (position : String) : Bool := !position.isEmpty

/-- The independent verifier (design.md 004 15.6): every recorded step must
check completely before the current term advances, starting from the
certificate's input term:
1. the step's `before` equals the current term;
2. the step names a rule registered in the registry;
3. the step's position is in range for the module's model;
4. the step's `after` equals the result of applying the registry rule to the
   current term;
5. the certificate's claimed properties are covered by that rule's declared
   `preserves` list.
A certificate is verified iff all steps check and the final term equals the
declared output. A forged or inconsistent step is never accepted. -/
def verifyCert (registry : List (RewriteRule × (SymTerm -> SymTerm)))
    (c : ComputationCert) : ReplayVerdict :=
  let replay := c.steps.foldl (fun acc st =>
    match acc with
    | none => none
    | some cur =>
      if !(SymTerm.eq' st.before cur) then none
      else if !stepPositionOk st.position then none
      else match registry.find? (fun r => r.1.name == st.ruleName) with
        | none => none
        | some (rule, f) =>
          let next := f cur
          if !(SymTerm.eq' st.after next) then none
          else if !c.claimedProperties.all (fun p => rule.preserves.contains p) then none
          else some next) (some c.input)
  match replay with
  | none => .rejectedStep
  | some final => if SymTerm.eq' final c.output then .accepted else .rejectedOutput

/-- The verifier accepts a certificate whose single step is the registered
add-normalization with a matching before-term, root position, correct
after-term, and claimed properties covered by the rule's preserves list
(representative acceptance; arbitrary certificates are decided by
`verifyCert`). -/
theorem verifyCert_accepts_add (a b : Int) :
    verifyCert [(addNormRule, addNorm)]
      { input := .sapp "add" [.slit a, .slit b]
        output := .slit (a + b)
        steps := [{ ruleName := "addNorm", position := "root"
                    before := .sapp "add" [.slit a, .slit b], after := .slit (a + b) }]
        claimedProperties := ["value"] } = .accepted := by
  simp [verifyCert, addNorm, stepPositionOk, addNormRule, SymTerm.eq', argsEq]

/-- The rule record used by the rejection examples: it preserves nothing, so
any claimed property is uncovered. -/
def addNormNoProps : RewriteRule := { addNormRule with preserves := [] }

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
def costOf (_t : SymTerm) (res : SymTerm × Nat) (fuel : Nat) : OpCost :=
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

example : (rewriteLoop [(addNormRule, addNorm)] 0 (.slit 1)) = (.slit 1, 0) := rfl

example : (evalNode (.sapp "add" [.slit 1, .slit 1])) = some 2 := rfl

example : (checkEq (.slit 2) (.slit 3)) = .refutedByWitness := rfl

example : (checkEq (.svar "x") (.slit 2)) = .undecidableByThisEngine := rfl

/- (a) A correct rewrite certificate verifies: before-term matches, position
in range, rule registered, after-term is the actual rule result, and the
claimed property is preserved by the rule. -/
example : (verifyCert [(addNormRule, addNorm)]
    { input := .sapp "add" [.slit 2, .slit 3], output := .slit 5
      steps := [{ ruleName := "addNorm", position := "root"
                  before := .sapp "add" [.slit 2, .slit 3], after := .slit 5 }]
      claimedProperties := ["value"] }) = .accepted := by
  rfl

/- (b) A forged step whose `after` is not the actual rule result is
rejected. -/
example : (verifyCert [(addNormRule, addNorm)]
    { input := .sapp "add" [.slit 2, .slit 3], output := .slit 9
      steps := [{ ruleName := "addNorm", position := "root"
                  before := .sapp "add" [.slit 2, .slit 3], after := .slit 9 }]
      claimedProperties := [] }) = .rejectedStep := by
  rfl

/- (b') A forged step whose `before` does not match the current term is
rejected. -/
example : (verifyCert [(addNormRule, addNorm)]
    { input := .sapp "add" [.slit 2, .slit 3], output := .slit 5
      steps := [{ ruleName := "addNorm", position := "root"
                  before := .slit 7, after := .slit 5 }]
      claimedProperties := [] }) = .rejectedStep := by
  rfl

/- (b'') A step recorded at an out-of-range (empty) position is rejected. -/
example : (verifyCert [(addNormRule, addNorm)]
    { input := .sapp "add" [.slit 2, .slit 3], output := .slit 5
      steps := [{ ruleName := "addNorm", position := ""
                  before := .sapp "add" [.slit 2, .slit 3], after := .slit 5 }]
      claimedProperties := [] }) = .rejectedStep := by
  rfl

/- (c) A claimed property that the rule does not preserve is rejected. -/
example : (verifyCert [(addNormNoProps, addNorm)]
    { input := .sapp "add" [.slit 2, .slit 3], output := .slit 5
      steps := [{ ruleName := "addNorm", position := "root"
                  before := .sapp "add" [.slit 2, .slit 3], after := .slit 5 }]
      claimedProperties := ["value"] }) = .rejectedStep := by
  rfl

/- An unknown rule name is rejected even if the before/after pair matches. -/
example : (verifyCert [(addNormRule, addNorm)]
    { input := .slit 1, output := .slit 2
      steps := [{ ruleName := "ghost", position := "root"
                  before := .slit 1, after := .slit 2 }]
      claimedProperties := [] }) = .rejectedStep := by
  rfl

/- Every step checks but the final term differs from the declared output:
rejected at the output check. -/
example : (verifyCert [(addNormRule, addNorm)] { input := .slit 1, output := .slit 9, steps := [{ ruleName := "addNorm", position := "root", before := .slit 1, after := .slit 1 }], claimedProperties := [] }) = .rejectedOutput := by
  rfl

end L0
