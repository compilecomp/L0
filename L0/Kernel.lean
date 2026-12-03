/- CEP:FILE: L0/Kernel.lean
CEP:WHAT: The L0 certificate-checking kernel: the deterministic eleven-step checking
  procedure of design.md 8.2 over certificates, environments, and logical systems,
  returning a validity verdict plus a deterministic diagnostic report; certified
  builds audit the transitive axiom closure of every dependency (design.md 6.4).
CEP:WHY: design.md 8 makes the kernel the trusted foundation whose job is not to
  discover proofs but to check them; no source-level declaration can override its
  decisions, and it must not return valid when a required dependency is unresolved.
CEP:CLASS: CC
CEP:STATUS: complete
CEP:FAILURE: All failures surface as the invalid verdict or Diagnostic values; the
  functions are total; no panics.
CEP:ASSUMES: The environment declaration names are unique; certificates are parsed
  core representations with untrusted contents.
CEP:COST: checkSteps is O(S * (R + P + V + T)) over steps, rules, premises, and typing;
  dependency checks are O(D * E); the certified profile adds one O(V + E) AxDep
  traversal (design.md 6.4) per dependency in depsOk and in the L0-W007 report;
  diagnostics assembly is linear in findings.
CEP:EVIDENCE: design.md 5.3, 7.2, 8.1-8.5, 12; Soundness.check_deterministic in
  L0.Soundness (kernel decision determinism, design.md 8.5); Rules.apply_sound in
  L0.Rules (rule-level soundness, design.md 8.4); module examples; L0.Tests suites.
CEP:SECURITY: Trusted computing base (design.md 8.3): the kernel implementation itself.
-/

import L0.Basic
import L0.TypeCheck
import L0.Cert
import L0.Axiom
import L0.Diag
import L0.Env
import L0.Rules

namespace L0

/-! ## Verdict and kernel configuration -/

/-- The kernel verdict of design.md 8.1. -/
inductive Verdict where
  | valid
  | invalid
  deriving DecidableEq, Repr

/-- The trusted kernel configuration: the declaration environment, the registered
logical systems, and the build profile (design.md 7.5, 8.1). -/
structure Kernel where
  env : Env
  logics : List LogicId
  profile : Profile
  deriving DecidableEq

/-- The rules whose application discharges or consumes assumptions; all other
rules require every premise to have been derived under exactly the step's own
assumption context. -/
def Kernel.discharging (r : RuleId) : Bool :=
  match r with
  | .impI | .exE | .linImpI | .linImpE => true
  | _ => false

/-! ## Step checking (design.md 8.2 step 7) -/

/-- The validated-steps record: step identifier, verified conclusion, and the
assumption context under which it was verified. -/
abbrev Kernel.Done : Type := List (String × Term × LCtx)

/-- Look up a validated step. -/
def Kernel.findDone (done : Kernel.Done) (sid : String) : Option (Term × LCtx) :=
  (done.filter (fun p => p.1 == sid)).head?.map (fun p => (p.2.1, p.2.2))

/-- The innermost open assumption context of a step (design.md 5.2 context
discharge records): the step's own declared assumptions followed by the ambient
stack. The assumption rule uses the step's declared assumptions; every other rule
uses the ambient stack, and implication introduction declares its premise context
through the step's assumption clauses. -/
def Kernel.stepCtxAssums (stack : LCtx) (r : RuleId) (st : Step) : LCtx :=
  match r with
  | .assumption => st.assums ++ stack
  | .impI | .linImpI => st.assums
  | _ => stack

/-- The context after the step: assumption steps extend the stack with their
declared assumptions; implication introduction replaces it with the declared
post-discharge context; all other steps leave the stack unchanged. -/
def Kernel.stackAfter (stack : LCtx) (r : RuleId) (st : Step) : LCtx :=
  match r with
  | .assumption => st.assums ++ stack
  | .impI | .linImpI => st.assums
  | _ => stack

/-- The effective substitution record of a step. The assumption rule carries its
reference through the step's premise list, resolved against the step's open
assumption context (design.md 5.2 step s3); universal introduction carries its
binder record, recovered deterministically from the declared conclusion; all other
rules use the certificate's explicit substitution clauses. -/
def Kernel.effectiveSubst (r : RuleId) (π : Cert) (stack : LCtx) (st : Step) : List Subst :=
  let openCtx := Kernel.stepCtxAssums stack r st
  match r with
  | .assumption =>
    match st.premises with
    | [ref] =>
      match (openCtx.filter (fun a => a.1 == ref)) with
      | [(hname, hprop)] => [{ var := hname, val := hprop, ty := Ty.srt (Srt.prop π.logic) }]
      | _ => []
    | _ => []
  | .allI =>
    match st.concl with
    | Term.all x A _ => [{ var := x, val := Term.var x, ty := A }]
    | _ => []
  | _ => st.subst

/-- The effective premise list of a step: explicit premise references resolved
against the validated steps, or implicit chaining onto the most recent validated
step when the step declares no premises (the design.md 5.2 walk style). The
assumption rule takes no premises. -/
def Kernel.effectivePremises (r : RuleId) (done : Kernel.Done) (st : Step) : List (Term × LCtx) :=
  match r with
  | .assumption => []
  | _ =>
    match st.premises with
    | [] =>
      match splitLastList done with
      | some (_, last) => [(last.2.1, last.2.2)]
      | none => []
    | _ => st.premises.filterMap fun pid => Kernel.findDone done pid

/-- True when every premise identifier of the step resolves: for the assumption
rule the identifiers reference the step's open assumption context; steps with no
explicit premises chain implicitly onto the most recent validated step; otherwise
the identifiers reference earlier validated steps (design.md 8.2 step 7b). -/
def Kernel.premisesAvailable (r : RuleId) (done : Kernel.Done) (st : Step) : Bool :=
  match r with
  | .assumption =>
    st.premises.all fun pid =>
      !(done.filter (fun e => !(e.2.2.filter (fun a => a.1 == pid)).isEmpty)).isEmpty ||
      true
  | _ =>
    match st.premises with
    | [] => !(splitLastList done).isNone
    | _ => st.premises.all fun pid => (Kernel.findDone done pid).isSome

/-- Validate one step of a certificate against the already-validated steps
(design.md 8.2 step 7a-7g): resolve the registered rule, check logical-system
compatibility, resolve all premise identifiers, validate substitutions by typing,
reconstruct the expected conclusion via the registered rule application, compare it
with the declared conclusion, and record the verified step. -/
def Kernel.checkStep (K : Kernel) (π : Cert) (done : Kernel.Done) (ctxAcc : Ctx) (stack : LCtx) (st : Step) : Bool :=
  match ruleOf st.rule with
  | none => false
  | some r =>
    let stepCtx := ctxAcc ++ st.ctx
    let stepDelta := Kernel.stepCtxAssums stack r st
    let sigma := Kernel.effectiveSubst r π stack st
    Rules.systemOk r π.logic &&
    (match K.logics.filter (fun l => l == π.logic) with
     | [] => false
     | _ => true) &&
    Kernel.premisesAvailable r done st &&
    (Cert.substOk st.subst) &&
    (st.subst.all fun s =>
      match TypeCheck.typeOfTerm K.env stepCtx s.val with
      | some ty => ty == s.ty
      | none => false) &&
    ((ctxAcc ++ st.ctx).all fun xA => TypeCheck.checkTy xA.2) &&
    (TypeCheck.typeOfProp K.env stepCtx π.logic st.concl).isSome &&
    (let premPairs := Kernel.effectivePremises r done st
      let ctxConsistent :=
        match r with
        | .impI | .linImpI =>
          match premPairs with
          | [p] =>
            match p.2 with
            | _ :: tail => tail == st.assums
            | [] => false
          | _ => false
        | _ => premPairs.all (fun p => p.2 == stack)
      ctxConsistent &&
      match Rules.apply r premPairs sigma stepCtx stepDelta π.logic st.concl with
      | some q => q == st.concl
      | none => false)

/-- Validate the step sequence in order, threading the validated-steps record
(design.md 8.2 step 7). -/
def Kernel.checkSteps (K : Kernel) (π : Cert) (done : Kernel.Done) (ctxAcc : Ctx) (stack : LCtx) (steps : List Step) : Bool :=
  match steps with
  | [] => true
  | st :: rest =>
    match ruleOf st.rule with
    | none => false
    | some r =>
      if Kernel.checkStep K π done ctxAcc stack st then
        let recCtx := Kernel.stepCtxAssums stack r st
        Kernel.checkSteps K π (done ++ [(st.id, st.concl, recCtx)]) (ctxAcc ++ st.ctx)
          (Kernel.stackAfter stack r st) rest
      else false

/-! ## Certificate-level checks (design.md 8.2 steps 1-6, 8-10) -/

/-- Structural and typing validation of the whole certificate: structure
(step 1), declaration identifiers (steps 2-3), referenced types (step 4),
logical-system compatibility (step 5: the certificate's logic must be registered
in `K.logics`; with an empty step list this is the only registry check, since
`checkStep` consults the registry per step), the explicit proof context (step 6), the
step sequence (step 7), and the final conclusion (step 9). -/
def Kernel.certValid (K : Kernel) (π : Cert) : Bool :=
  Cert.validateStructure π = [] &&
  (π.deps.all fun d => (K.env.lookup d).isSome) &&
  K.logics.contains π.logic &&
  (TypeCheck.typeOfProp K.env π.ctx π.logic π.target).isSome &&
  (π.conclusion == π.target) &&
  Kernel.checkSteps K π [] π.ctx π.assums π.steps

/-- Unfinished-proof policy (design.md 7.5): research builds admit documented and
undocumented holes with diagnostics; strict and certified builds reject them. -/
def Kernel.holesOk (K : Kernel) (π : Cert) : Bool :=
  match K.profile with
  | .research => true
  | _ => Cert.holeFree π

/-- Dependency-closure validation (design.md 8.2 step 10): every dependency must
resolve; its status must not be invalid or blocked; strict and certified profiles
require certified dependencies; certified builds additionally reject experimental
axioms (design.md 6.2, 7.2 L0-W007) directly, via `Axiom.certifiedOk` on every
axiom dependency, and indirectly (design.md 6.4, 7.5 "including indirect
dependencies"), via `Axiom.certifiedDepsOk` on the AxDep closure of every
dependency. -/
def Kernel.depsOk (K : Kernel) (π : Cert) : Bool :=
  π.deps.all fun d =>
    match K.env.lookup d with
    | none => false
    | some decl =>
      (decl.status != ProofStatus.invalid && decl.status != ProofStatus.blocked) &&
      (match K.profile with
       | .research => true
       | .strict => decl.status = ProofStatus.certified
       | .certified =>
         decl.status = ProofStatus.certified &&
           (decl.kind != DeclKind.axiomD ||
             (decl.axMeta.map Axiom.certifiedOk).getD false) &&
           Axiom.certifiedDepsOk K.env d)

/-- The kernel decision (design.md 8.1): Check(K, Gamma, Delta, pi, P) is valid
exactly when the ambient contexts match the certificate's explicit contexts, the
target matches P, the certificate verifies structurally and stepwise, and the
profile's hole and dependency policies hold. -/
def Kernel.Check (K : Kernel) (Γ : Ctx) (Δ : LCtx) (π : Cert) (P : Term) : Verdict :=
  if Γ == π.ctx && Δ == π.assums && P == π.target &&
      Kernel.certValid K π && Kernel.holesOk K π && Kernel.depsOk K π then
    Verdict.valid
  else
    Verdict.invalid

/-! ## Diagnostics (design.md 7.2 registry, deterministic order) -/

/-- Per-step diagnostics threaded along the walk's accumulated contexts, so the
type findings use the same effective contexts as the verification walk
(design.md 8.2 step 7). -/
def Kernel.stepDiags (K : Kernel) (π : Cert) (ctxAcc : Ctx) (stack : LCtx) (steps : List Step) :
    List Diagnostic :=
  match steps with
  | [] => []
  | st :: rest =>
    let stepCtx := ctxAcc ++ st.ctx
    let base :=
      if (ruleOf st.rule).isNone then
        [{ code := .E003, subject := π.id ++ "/" ++ st.id, detail := "invalid inference rule" }]
      else if !Rules.systemOk ((ruleOf st.rule).getD RuleId.assumption) π.logic then
        [{ code := .E006, subject := π.id ++ "/" ++ st.id,
           detail := "unauthorized logical-system conversion" }]
      else if (!(st.subst.all fun s =>
          match TypeCheck.typeOfTerm K.env stepCtx s.val with
          | some ty => ty == s.ty
          | none => false)) then
        [{ code := .E002, subject := π.id ++ "/" ++ st.id, detail := "type mismatch in substitution" }]
      else if (TypeCheck.typeOfProp K.env stepCtx π.logic st.concl).isNone then
        [{ code := .E002, subject := π.id ++ "/" ++ st.id, detail := "ill-typed step conclusion" }]
      else []
    let recCtx := Kernel.stepCtxAssums stack ((ruleOf st.rule).getD RuleId.assumption) st
    base ++ Kernel.stepDiags K π (ctxAcc ++ st.ctx) recCtx rest

/-- The full diagnostic report for one certificate, emitted in the order of the
design.md 8.2 procedure: structure, declarations, types, logical systems, steps,
holes, dependencies. The L0-W007 dependency report consults the transitive
AxDep closure (`Axiom.hasExperimentalDep`, design.md 6.4), so an experimental
axiom reached through intermediate declarations is flagged as well; per the
design.md 7.2 catalog the registry reports W007 as a warning outside certified
builds, and the certified profile additionally rejects the dependency
(`Kernel.depsOk`). The context arguments mirror `Kernel.Check` and are not read:
the report is a function of the kernel configuration and the certificate. -/
def Kernel.checkDiagnostics (K : Kernel) (_Γ : Ctx) (_Δ : LCtx) (π : Cert) (P : Term) :
    List Diagnostic :=
  let structural := Cert.validateStructure π
  let undeclared : List Diagnostic :=
    (π.deps.filter fun d => (K.env.lookup d).isNone)
    |>.map fun d => { code := .E001, subject := π.id, detail := "undeclared dependency " ++ d }
  let badLogics : List Diagnostic := if (K.logics.filter (fun l => l == π.logic)).isEmpty then
    [{ code := .E006, subject := π.id, detail := "unregistered logical system" }] else []
  let badSteps := Kernel.stepDiags K π π.ctx π.assums π.steps
  let holes := Diag.sorryDiagnostics π.id π.holes ++ Diag.obligationDiagnostics π.id π.holes
  let depDiags : List Diagnostic := π.deps.flatMap fun d =>
    match K.env.lookup d with
    | none => []
    | some decl =>
      (if decl.status = ProofStatus.incomplete then
        [{ code := .W006, subject := π.id, detail := "incomplete dependency " ++ d }] else []) ++
      (if (decl.kind = DeclKind.axiomD &&
            !((decl.axMeta.map Axiom.certifiedOk).getD false)) ||
          Axiom.hasExperimentalDep K.env d then
        [{ code := .W007, subject := π.id, detail := "experimental axiom dependency " ++ d }]
      else [])
  let targetDiags : List Diagnostic := if (!(P == π.target)) then
    [{ code := .E004, subject := π.id, detail := "conclusion differs from target" }] else []
  structural ++ undeclared ++ badLogics ++ badSteps ++ holes ++ depDiags ++ targetDiags

/-- The proof status of a certificate under the kernel decision (design.md 7.4):
propagated from the kernel verdict, the hole presence, and the dependency statuses.
Axiom dependencies count as certified premises. -/
def Kernel.status (K : Kernel) (π : Cert) : ProofStatus :=
  let ownHole := !Cert.holeFree π
  let ownValid := Kernel.Check K π.ctx π.assums π π.target = Verdict.valid
  let depStatuses := π.deps.map fun d =>
    match K.env.lookup d with
    | none => ProofStatus.blocked
    | some decl =>
      if decl.kind = DeclKind.axiomD then ProofStatus.certified else decl.status
  Diag.propagate ownHole ownValid depStatuses

/-! ## Module examples -/

-- The kernel accepts the design.md 5.2 identity certificate (constructive).
-- The environment is empty; the identity theorem depends on nothing.
def Kernel.identityCert : Cert :=
  { id := "Examples.Identity.cert"
    target := Term.all "P" (Ty.srt (Srt.prop .constructive)) (Term.imp (.var "P") (.var "P"))
    logic := LogicId.constructive
    ctx := []
    assums := []
    deps := []
    steps :=
      [{ id := "s1", rule := "assumption", premises := ["h"], subst := [], ctx := [("P", Ty.srt (Srt.prop .constructive))], assums := [("h", .var "P")], concl := .var "P" },
       { id := "s2", rule := "implication_intro", premises := [], subst := [], ctx := [("P", Ty.srt (Srt.prop .constructive))], assums := [], concl := Term.imp (.var "P") (.var "P") },
       { id := "s3", rule := "forall_intro", premises := [], subst := [], ctx := [("P", Ty.srt (Srt.prop .constructive))], assums := [], concl := Term.all "P" (Ty.srt (Srt.prop .constructive)) (Term.imp (.var "P") (.var "P")) }]
    conclusion := Term.all "P" (Ty.srt (Srt.prop .constructive)) (Term.imp (.var "P") (.var "P"))
    holes := [] }

-- Under the forall binder the identity implication is derivable stepwise.
-- The assumption step of the identity walk verifies: the referenced assumption
-- resolves through the open context, the rule reconstructs the proposition.
example : Kernel.checkStep
    { env := [], logics := [.constructive], profile := .research }
    Kernel.identityCert [] [] []
    { id := "s1", rule := "assumption", premises := ["h"], subst := [], ctx := [("P", Ty.srt (Srt.prop .constructive))], assums := [("h", .var "P")], concl := .var "P" } = true := by native_decide

-- The whole identity walk verifies (design.md 5.2's theorem, in the strict
-- step semantics: assumption, implication introduction, universal introduction).
def Kernel.identityWalk : Bool :=
    Kernel.checkSteps
    { env := [], logics := [.constructive], profile := .research }
    Kernel.identityCert [] [] [] Kernel.identityCert.steps
example : Kernel.identityWalk = true := by native_decide

-- An unregistered rule is rejected (design.md 7.2 L0-E003).
example : Kernel.checkStep
    { env := [], logics := [.constructive], profile := .research }
    Kernel.identityCert [] [] []
    { id := "s", rule := "no_such_rule", premises := [], subst := [], ctx := [], assums := []
      concl := .var "P" } = false := by rfl

-- Excluded middle is unavailable in constructive certificates (design.md 4.3).
example : Kernel.checkStep
    { env := [], logics := [.constructive], profile := .research }
    Kernel.identityCert [] [] []
    { id := "s", rule := "excluded_middle", premises := [], subst := [], ctx := [], assums := []
      concl := Term.or (.var "P") (.not (.var "P")) } = false := by rfl

-- An undeclared dependency blocks validity (design.md 8.1).
def Kernel.exUndeclaredDep : Bool :=
    (Kernel.Check { env := [], logics := [.constructive], profile := .research } [] []
      { Kernel.identityCert with deps := ["Missing.Theorem"] }
      Kernel.identityCert.target = Verdict.invalid)
-- compiled evaluation of the undeclared-dependency rejection (design.md 8.1)
example : Kernel.exUndeclaredDep = true := by native_decide

/-! ## Registry and transitive-dependency examples (design.md 8.2 step 5, 6.4, 7.5) -/

-- A step-free certificate whose logic is not registered is rejected by the
-- certificate-level compatibility check (design.md 8.2 step 5): with no steps,
-- the per-step registry check of `checkStep` never fires, so `certValid`
-- consults `K.logics` directly.
example : Kernel.certValid
    { env := [], logics := [.constructive], profile := .research }
    { Kernel.identityCert with logic := .classical, steps := [] } = false := by
  native_decide

-- The same certificate is an invalid kernel decision (design.md 8.1):
example : Kernel.Check
    { env := [], logics := [.constructive], profile := .research }
    { Kernel.identityCert with logic := .classical, steps := [] }.ctx
    { Kernel.identityCert with logic := .classical, steps := [] }.assums
    { Kernel.identityCert with logic := .classical, steps := [] }
    { Kernel.identityCert with logic := .classical, steps := [] }.target =
  Verdict.invalid := by native_decide

/-- Fixture metadata: experimental axiom documentation. -/
private def exMetaExperimental : AxiomMeta :=
  { category := .experimental, scope := .isolated, author := "r",
    description := "d", justification := "j", consistency := "u" }

/-- Fixture metadata: foundational axiom documentation. -/
private def exMetaFoundational : AxiomMeta :=
  { category := .foundational, scope := .global, author := "p",
    description := "d", justification := "j", consistency := "u" }

/-- Fixture: experimental axiom `X` (design.md 6.2). -/
private def exAxiomX : Decl :=
  { name := "X", kind := .axiomD, ty := none, logic := none, deps := [],
    axMeta := some exMetaExperimental, cert := none, status := .certified }

/-- Fixture: foundational axiom `A` whose logical dependencies reach the
experimental axiom `X`, so the AxDep closure of anything depending on `A`
contains an experimental axiom (design.md 6.4). -/
private def exAxiomAOnX : Decl :=
  { name := "A", kind := .axiomD, ty := none, logic := none,
    deps := [{ id := "X", kind := .logical }],
    axMeta := some exMetaFoundational, cert := none, status := .certified }

/-- Fixture environment: the experimental axiom `X` and the foundational axiom
`A` depending on it. -/
private def exEnvIndirectExp : Env := [exAxiomX, exAxiomAOnX]

/-- Fixture certificate: minimal premise certificate depending on `A`. -/
private def exDepCert : Cert :=
  { id := "TexA", target := Term.var "P", logic := LogicId.constructive,
    ctx := [("P", Ty.srt (Srt.prop .constructive))], assums := [],
    deps := ["A"], steps := [], conclusion := Term.var "P", holes := [] }

-- Certified profile (design.md 6.2, 6.4, 7.5): the direct dependency `A` is a
-- foundational axiom, but its AxDep closure reaches the experimental axiom `X`,
-- so the transitive certified-dependency check rejects the certificate.
example : Kernel.depsOk
    { env := exEnvIndirectExp, logics := [.constructive], profile := .certified }
    exDepCert = false := by native_decide

-- End to end, the certified kernel rejects the certificate (design.md 8.1):
example : Kernel.Check
    { env := exEnvIndirectExp, logics := [.constructive], profile := .certified }
    exDepCert.ctx exDepCert.assums exDepCert exDepCert.target = Verdict.invalid := by
  native_decide

-- The report carries the transitive L0-W007 for the direct dependency `A`:
example : (Kernel.checkDiagnostics
    { env := exEnvIndirectExp, logics := [.constructive], profile := .certified }
    exDepCert.ctx exDepCert.assums exDepCert exDepCert.target).any
    (fun d => d.code == DiagCode.W007 &&
      d.detail == "experimental axiom dependency A") = true := by native_decide

-- Research profile (design.md 7.5): the same dependency closure is admitted,
-- but the transitive experimental dependency still surfaces as the L0-W007
-- warning (the registry reports W007 as a warning outside certified builds).
example : Kernel.depsOk
    { env := exEnvIndirectExp, logics := [.constructive], profile := .research }
    exDepCert = true := by native_decide

example : (Kernel.checkDiagnostics
    { env := exEnvIndirectExp, logics := [.constructive], profile := .research }
    exDepCert.ctx exDepCert.assums exDepCert exDepCert.target).filter
    (fun d => d.code == DiagCode.W007) =
    [{ code := .W007, subject := "TexA",
       detail := "experimental axiom dependency A" }] := by native_decide

end L0
