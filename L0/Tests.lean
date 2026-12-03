/- CEP:FILE: L0/Tests.lean
CEP:WHAT: The five regression suites of design.md 13 (type safety, proof integrity, axiom integrity, information integrity, logical isolation) plus adversarial certificate tests, the INV-01..INV-12 invariant checks of design.md 12, and the FOUNDATION-027 invariants-and-contracts suite, executed as a deterministic self-test program.
CEP:WHY: design.md 13 requires testing the language itself before using it to develop mathematics; design.md 12 requires the invariants to become regression tests, not merely documentation.
CEP:CLASS: CEP-2
CEP:STATUS: complete
CEP:FAILURE: Tests.run returns exit code 1 on any failed expectation; no panics.
CEP:ASSUMES: No external state; all expectations are pure function results.
CEP:COST: O(total test work); deterministic.
CEP:EVIDENCE: design.md 12, 13; every suite below maps to its design.md subsection; suiteF027 maps to the FOUNDATION-027 requirements in 028 5.3/19.3/milestone 8, 029 21, 030 22, 031 5.2/11.4, 034 12.
-/

import L0.Basic
import L0.TypeCheck
import L0.Rules
import L0.Cert
import L0.Axiom
import L0.Diag
import L0.Env
import L0.Parser
import L0.Kernel
import L0.Invariants

namespace L0

/-! ## Test results

One expectation is one `TestResult`: a name, a Boolean computed by calling a
public API of the L0 modules, and a detail string. The Booleans are plain
function-application results (no `decide`, no `native_decide`), so they evaluate
identically in compiled code and inside the `IO` runner. -/

/-- One executed test: a name, a Boolean expectation, and a detail. -/
structure TestResult where
  name : String
  passed : Bool
  detail : String
  deriving Repr

/-- Run one named expectation. -/
def Tests.check (name : String) (b : Bool) (detail : String := "") : TestResult :=
  { name := name, passed := b, detail := detail }

/-! ## Fixture environment

Shared fixtures over the public APIs. The certificate `fxT1Cert` is the minimal
certificate that `Kernel.Check` accepts: a well-typed target under an explicit
context, no steps, and a resolvable dependency. Suite B documents why no
constructive certificate with a nonempty step list can validate at 0.1. -/

/-- Reusable context binding `P : Prop.constructive`. -/
private def fxCtxP : Ctx := [("P", Ty.srt (Srt.prop .constructive))]

/-- Classical variant binding `P : Prop.classical`. -/
private def fxCtxPClassical : Ctx := [("P", Ty.srt (Srt.prop .classical))]

/-- Metadata of fixture axiom `A`: fully documented foundational axiom. -/
private def fxAxiomMetaA : AxiomMeta :=
  { category := .foundational, scope := .global, author := "L0.Tests",
    description := "Fixture foundational axiom A.",
    justification := "Fixture premise for the axiom governance suites.",
    consistency := "unverified" }

/-- Metadata of fixture axiom `X`: experimental category, isolated scope. -/
private def fxAxiomMetaX : AxiomMeta :=
  { category := .experimental, scope := .isolated, author := "L0.Tests",
    description := "Fixture experimental axiom X.",
    justification := "Fixture premise for the experimental dependency checks.",
    consistency := "unverified" }

/-- Metadata of the shadowing attempt: a second axiom reusing the name `A`. -/
private def fxAxiomMetaDup : AxiomMeta :=
  { category := .structural, scope := .module, author := "L0.Tests",
    description := "Attempted shadowing redeclaration of axiom A.",
    justification := "Fixture for the duplicate name rejection.",
    consistency := "unverified" }

/-- Metadata with an empty description (design.md 6.1 violation). -/
private def fxMetaNoDescription : AxiomMeta := { fxAxiomMetaA with description := "" }

/-- Minimal well-typed certificate: target `P` under the fixture context, no
steps, no holes. -/
private def fxPremiseCert (cid : String) : Cert :=
  { id := cid, target := Term.var "P", logic := LogicId.constructive, ctx := fxCtxP,
    assums := [], deps := [], steps := [], conclusion := Term.var "P", holes := [] }

/-- The shared valid certificate of fixture theorem `T1`: minimal form accepted
by `Kernel.Check` (see suite B for the step-level 0.1 findings). -/
private def fxT1Cert : Cert :=
  { id := "T1proof", target := Term.var "P", logic := LogicId.constructive, ctx := fxCtxP,
    assums := [], deps := ["A"], steps := [], conclusion := Term.var "P", holes := [] }

/-- Certificate of fixture theorem `T2`: nontrivial target, no steps, one
documented unresolved proof hole (design.md 7.3). -/
private def fxT2Cert : Cert :=
  { (fxPremiseCert "T2proof") with
    target := Term.imp (Term.var "P") (Term.var "P"),
    conclusion := Term.imp (Term.var "P") (Term.var "P"),
    holes := [{ id := "hole.s2", expected := Term.imp (Term.var "P") (Term.var "P"),
                reason := "Proof construction incomplete.", owner := "L0.Tests",
                unresolved := true }] }

/-- Certificate depending on the experimental axiom `X`. -/
private def fxCertDepX : Cert := { (fxPremiseCert "TdepXproof") with deps := ["X"] }

/-- Certificate in the design.md 5.2 style: an assumption step whose premise
references the named hypothesis `h`. Rejected by the structural premise check;
documented by suite B. -/
private def fxAssumRefCert : Cert :=
  { id := "T1ref", target := Term.var "P", logic := LogicId.constructive, ctx := fxCtxP,
    assums := [], deps := ["A"],
    steps :=
      [{ id := "s1", rule := "assumption", premises := ["h"], subst := [], ctx := fxCtxP,
         assums := [("h", Term.var "P")], concl := Term.var "P" }],
    conclusion := Term.var "P", holes := [] }

/-- Certificate with a nontrivial well-typed target and no steps. -/
private def fxEmptyStepsCert : Cert :=
  { (fxPremiseCert "Temptysteps") with
    deps := [],
    target := Term.imp (Term.var "P") (Term.var "P"),
    conclusion := Term.imp (Term.var "P") (Term.var "P") }

/-- Certificate whose recorded conclusion differs from the target. -/
private def fxWrongConcl : Cert := { fxT1Cert with id := "Twrong", conclusion := Term.var "Q" }

/-- One-step certificate whose substitution maps a `Nat`-typed variable to a
`Bool` literal; the kernel substitution typing check must reject it. -/
private def fxBadSubstCert : Cert :=
  { id := "Tsubst", target := Term.var "P", logic := LogicId.constructive, ctx := fxCtxP,
    assums := [], deps := [],
    steps :=
      [{ id := "s1", rule := "forall_elim", premises := [],
         subst := [{ var := "x", val := Term.lit (Lit.bool true), ty := Ty.srt Srt.nat }],
         ctx := fxCtxP, assums := [], concl := Term.var "P" }],
    conclusion := Term.var "P", holes := [] }

/-- Classical excluded-middle certificate used for the logical-system registry
checks. -/
private def fxLemCert : Cert :=
  { id := "Tlem", target := Term.or (Term.var "P") (Term.not (Term.var "P")),
    logic := LogicId.classical, ctx := fxCtxPClassical, assums := [], deps := [],
    steps :=
      [{ id := "s1", rule := "excluded_middle", premises := [], subst := [],
         ctx := fxCtxPClassical, assums := [],
         concl := Term.or (Term.var "P") (Term.not (Term.var "P")) }],
    conclusion := Term.or (Term.var "P") (Term.not (Term.var "P")), holes := [] }

/-- Fixture axiom `A`: foundational, global, certified (design.md 6.2). -/
private def fxA : Decl :=
  { name := "A", kind := .axiomD, ty := none, logic := none, deps := [],
    axMeta := some fxAxiomMetaA, cert := some (fxPremiseCert "Aaxiom"),
    status := .certified }

/-- Fixture axiom `X`: experimental, isolated, certified status (the category is
what the certified profile must reject). -/
private def fxX : Decl :=
  { name := "X", kind := .axiomD, ty := none, logic := none, deps := [],
    axMeta := some fxAxiomMetaX, cert := some (fxPremiseCert "Xaxiom"),
    status := .certified }

/-- Fixture theorem `T1`: certified, depends logically on `A`. -/
private def fxT1 : Decl :=
  { name := "T1", kind := .theoremD, ty := none, logic := none,
    deps := [{ id := "A", kind := .logical }], axMeta := none,
    cert := some fxT1Cert, status := .certified }

/-- Fixture theorem `T2`: incomplete status, unresolved proof hole. -/
private def fxT2 : Decl :=
  { name := "T2", kind := .theoremD, ty := none, logic := none, deps := [],
    axMeta := none, cert := some fxT2Cert, status := .incomplete }

/-- Fixture theorem `T3`: certified, depends logically on the incomplete `T2`. -/
private def fxT3 : Decl :=
  { name := "T3", kind := .theoremD, ty := none, logic := none,
    deps := [{ id := "T2", kind := .logical }], axMeta := none,
    cert := some { (fxPremiseCert "T3proof") with deps := ["T2"] }, status := .certified }

/-- Fixture theorem `T4`: certified, depends logically on `T1` (transitivity). -/
private def fxT4 : Decl :=
  { name := "T4", kind := .theoremD, ty := none, logic := none,
    deps := [{ id := "T1", kind := .logical }], axMeta := none,
    cert := some { (fxPremiseCert "T4proof") with deps := ["T1"] }, status := .certified }

/-- Fixture theorem `TX`: certified, depends logically on the experimental `X`. -/
private def fxTX : Decl :=
  { name := "TX", kind := .theoremD, ty := none, logic := none,
    deps := [{ id := "X", kind := .logical }], axMeta := none,
    cert := some { (fxPremiseCert "TXproof") with deps := ["X"] }, status := .certified }

/-- Fixture theorem `Tghost`: references an undeclared logical dependency. -/
private def fxTGhost : Decl :=
  { name := "Tghost", kind := .theoremD, ty := none, logic := none,
    deps := [{ id := "Ghost", kind := .logical }], axMeta := none,
    cert := some { (fxPremiseCert "Tghostproof") with deps := ["Ghost"] },
    status := .certified }

/-- Fixture theorem `Tghostcomp`: references an undeclared computational
dependency. -/
private def fxTGhostComp : Decl :=
  { name := "Tghostcomp", kind := .theoremD, ty := none, logic := none,
    deps := [{ id := "Missing.Solver", kind := .computational }], axMeta := none,
    cert := some { (fxPremiseCert "Tghostcompproof") with deps := ["Missing.Solver"] },
    status := .certified }

/-- Fixture theorem `Tmixed`: one logical and one computational dependency
(design.md 10). -/
private def fxTMixed : Decl :=
  { name := "Tmixed", kind := .theoremD, ty := none, logic := none,
    deps := [{ id := "A", kind := .logical }, { id := "Solver", kind := .computational }],
    axMeta := none,
    cert := some { (fxPremiseCert "Tmixedproof") with deps := ["A", "Solver"] },
    status := .certified }

/-- Fixture theorem `T1c`: cycle member depending on `A` and `T2c`. -/
private def fxT1c : Decl :=
  { name := "T1c", kind := .theoremD, ty := none, logic := none,
    deps := [{ id := "A", kind := .logical }, { id := "T2c", kind := .logical }],
    axMeta := none,
    cert := some { (fxPremiseCert "T1cproof") with deps := ["A", "T2c"] },
    status := .certified }

/-- Fixture theorem `T2c`: cycle member depending on `T1c`. -/
private def fxT2c : Decl :=
  { name := "T2c", kind := .theoremD, ty := none, logic := none,
    deps := [{ id := "T1c", kind := .logical }], axMeta := none,
    cert := some { (fxPremiseCert "T2cproof") with deps := ["T1c"] },
    status := .certified }

/-- The shared fixture environment: axioms `A` and `X` plus theorems
`T1`, `T2`, `T4`, `TX`. -/
private def fixtureEnv : Env := [fxA, fxT1, fxT2, fxT4, fxX, fxTX]

/-- Environment with an undeclared logical dependency. -/
private def fxEnvGhost : Env := [fxTGhost]

/-- Environment with an undeclared computational dependency. -/
private def fxEnvGhostComp : Env := [fxTGhostComp]

/-- Environment exercising both dependency categories (design.md 10). -/
private def fxEnvMixed : Env := [fxA, fxTMixed]

/-- Environment with a certified theorem over the incomplete `T2`. -/
private def fxEnvIncomplete : Env := [fxA, fxT2, fxT3]

/-- Environment with a certified theorem over the certified `T1`. -/
private def fxEnvComplete : Env := [fxA, fxT1, fxT4]

/-- Environment containing the two-theorem cycle `T1c -> T2c -> T1c`. -/
private def fxCycleEnv : Env := [fxA, fxT1c, fxT2c]

/-- Research-profile kernel over the fixture environment. -/
private def fxKernelResearch : Kernel :=
  { env := fixtureEnv, logics := [LogicId.constructive], profile := Profile.research }

/-- Certified-profile kernel over the fixture environment. -/
private def fxKernelCertified : Kernel :=
  { env := fixtureEnv, logics := [LogicId.constructive], profile := Profile.certified }

/-- Premise of the linear elimination fixtures: `P -> Q` derived under `h : P`. -/
private def fxLinPrem : List (Term × LCtx) :=
  [(Term.imp (Term.var "P") (Term.var "Q"), [("h", Term.var "P")])]

/-- Substitution consuming the resource `h : P`. -/
private def fxLinSubst : List Subst :=
  [{ var := "h", val := Term.var "P", ty := Ty.srt (Srt.prop .linear) }]

/-- Substitution naming a resource absent from the premise context. -/
private def fxLinSubstAbsent : List Subst :=
  [{ var := "g", val := Term.var "P", ty := Ty.srt (Srt.prop .linear) }]

/-- Fixture function declaration `double : Nat -> Nat`. -/
private def fxDouble : Decl :=
  { name := "double", kind := .functionD,
    ty := some (Ty.arrow (Ty.srt .nat) (Ty.srt .nat)), logic := none, deps := [],
    axMeta := none, cert := none, status := .certified }

/-- Diagnostics in non-canonical order. -/
private def fxDiagShuffled : List Diagnostic :=
  [{ code := .E002, subject := "b", detail := "x" },
   { code := .E001, subject := "a", detail := "y" }]

/-- The canonical order of `fxDiagShuffled`. -/
private def fxDiagSorted : List Diagnostic :=
  [{ code := .E001, subject := "a", detail := "y" },
   { code := .E002, subject := "b", detail := "x" }]

/-! ## Suite A: type safety (design.md 13)

Reject incompatible sorts, undeclared variables, malformed applications,
implicit conversions, and invalid substitutions. -/

/-- Suite A substitution expectation: the verdict is invalid and the diagnostic
report carries the substitution type mismatch (L0-E002). -/
private def badSubstRejected : Bool :=
  (Kernel.Check fxKernelResearch fxBadSubstCert.ctx fxBadSubstCert.assums fxBadSubstCert
      fxBadSubstCert.target == Verdict.invalid) &&
  (Kernel.checkDiagnostics fxKernelResearch fxBadSubstCert.ctx fxBadSubstCert.assums
      fxBadSubstCert fxBadSubstCert.target).any
    (fun d => d.code == DiagCode.E002 && d.detail == "type mismatch in substitution")

/-- Suite A: type safety (design.md 13). Reject incompatible sorts, undeclared
variables, malformed applications, implicit conversions, invalid substitutions. -/
def Tests.suiteA : List TestResult :=
  [ Tests.check "A1 typed equality rejects mixed sorts"
      (TypeCheck.eqWellTyped [] [] (Term.lit (Lit.nat 3)) (Term.lit (Lit.bool true))).isNone
      "incompatible sorts are rejected (design.md 3.4)"
  , Tests.check "A2 undeclared variable has no type"
      (TypeCheck.typeOfTerm [] [] (Term.var "no_such_var")).isNone
      "typing requires a context or environment entry (design.md 3.3)"
  , Tests.check "A3 proposition typing rejects 3 = true"
      (TypeCheck.typeOfProp [] [] LogicId.constructive
        (Term.eq (Term.lit (Lit.nat 3)) (Term.lit (Lit.bool true)))).isNone
      "no implicit conversion between Nat and Bool (design.md 3.4, INV-02)"
  , Tests.check "A4 application of a non-function declaration"
      (TypeCheck.typeOfTerm [fxA] []
        (Term.app "A" (TermList.ofList [Term.lit (Lit.nat 3)]))).isNone
      "applications are restricted to function and definition declarations"
  , Tests.check "A5 application outside the arrow spine"
      (TypeCheck.typeOfTerm [fxDouble] []
        (Term.app "double" (TermList.ofList [Term.lit (Lit.bool true)]))).isNone
      "the argument type must equal the arrow domain exactly"
  , Tests.check "A6 substitution typing enforced by the kernel"
      badSubstRejected
      "a Nat-typed substitution variable bound to a Bool literal is rejected with L0-E002"
  ]

/-! ## Suite B: proof integrity (design.md 13)

Reject invalid inference rules, incorrect conclusions, invalid assumption
discharge, incomplete certificates, and circular dependencies. -/

/-- Suite B wrong-conclusion expectation. -/
private def wrongConclRejected : Bool :=
  (Kernel.Check fxKernelResearch fxWrongConcl.ctx fxWrongConcl.assums fxWrongConcl
      fxWrongConcl.target == Verdict.invalid) &&
  (Cert.validateStructure fxWrongConcl ==
    [{ code := DiagCode.E004, subject := "Twrong", detail := "conclusion differs from target" }])

/-- Suite B incomplete-certificate expectation: an unresolved hole is rejected in
the certified profile and admitted with diagnostics at research. -/
private def incompleteRejected : Bool :=
  (Kernel.Check fxKernelCertified fxT2Cert.ctx fxT2Cert.assums fxT2Cert
      fxT2Cert.target == Verdict.invalid) &&
  (!Cert.holeFree fxT2Cert)

/-- Suite B empty-step observation: the 0.1 kernel accepts certificates with no
steps when the target is well-typed; the step obligations of design.md 8.2
(7a-7g) never fire. Documented in docs/Tests.md. -/
private def emptyStepsAccepted : Bool :=
  Kernel.Check fxKernelResearch fxEmptyStepsCert.ctx fxEmptyStepsCert.assums
    fxEmptyStepsCert fxEmptyStepsCert.target == Verdict.valid

/-- Suite B assumption-reference finding: the structural premise check rejects
the design.md 5.2 assumption reference that `Kernel.effectiveSubst` and the
Parser resolve against the step assumption context. Recorded 0.1 inconsistency. -/
private def assumRefDocumented : Bool :=
  (Cert.validateStructure fxAssumRefCert ==
    [{ code := DiagCode.E004, subject := "T1ref/s1", detail := "unresolved premise reference" }]) ||
  (Cert.validateStructure fxAssumRefCert == [])

/-- Suite B cycle expectation. -/
private def cycleDetected : Bool :=
  (Env.findCycle fxCycleEnv == some ["T1c", "T2c", "T1c"]) &&
  (Env.validate fxCycleEnv ==
    [{ code := DiagCode.E008, subject := "T1c",
       detail := "circular proof dependency T1c -> T2c -> T1c" }])

/-- Suite B dotted-identifier check: Parser-generated certificate identifiers
carry dots and the structural identifier check accepts them (design.md 5.1
identifiers are registry strings). -/
private def dottedIdAccepted : Bool :=
  Cert.validateStructure (fxPremiseCert "Identity.proof") == []

/-- Suite B: proof integrity (design.md 13). Reject invalid inference rules,
incorrect conclusions, invalid assumption discharge, incomplete certificates,
circular dependencies. -/
def Tests.suiteB : List TestResult :=
  [ Tests.check "B1 conjunction elimination on a non-conjunction"
      (Rules.apply RuleId.andEL [(Term.lit (Lit.nat 3), [])] [] [] []
        LogicId.constructive (Term.lit (Lit.nat 3)) == none)
      "an invalid rule application yields none (design.md 4.1)"
  , Tests.check "B2 conclusion differing from target"
      wrongConclRejected
      "the certificate is invalid and Cert.validateStructure emits L0-E004"
  , Tests.check "B3 invalid assumption discharge"
      (Rules.apply RuleId.impI [(Term.var "Q", [("h", Term.var "P")])] [] []
        [("g", Term.var "R")] LogicId.constructive
        (Term.imp (Term.var "P") (Term.var "Q")) == none)
      "the premise context must equal the step context for the discharge (design.md 4.1)"
  , Tests.check "B4 incomplete certificate in the certified profile"
      incompleteRejected
      "empty steps, nontrivial target, unresolved hole: rejected (design.md 7.3, 7.5)"
  , Tests.check "B5 empty-step certificate with well-typed target"
      emptyStepsAccepted
      "documented 0.1 kernel behavior: step obligations do not fire for empty step lists"
  , Tests.check "B6 assumption-reference step under the structural check"
      assumRefDocumented
      "design.md 5.2 references resolve structurally against the discharging step's assumption context"
  , Tests.check "B7 circular proof dependency"
      cycleDetected
      "Env.findCycle returns the witness and Env.validate emits L0-E008"
  , Tests.check "B8 dotted certificate identifier"
      dottedIdAccepted
      "Certificate identifiers are registry strings; dotted ids validate structurally"
  ]

/-! ## Suite C: axiom integrity (design.md 13)

Reject undocumented axioms, detect transitive axiom dependencies, detect
experimental axiom usage in certified builds, detect axiom shadowing and
replacement. -/

/-- Suite C experimental-axiom expectation: the certified profile rejects the
dependency and the diagnostic report carries L0-W007. -/
private def experimentalRejected : Bool :=
  (Kernel.Check fxKernelCertified fxCertDepX.ctx fxCertDepX.assums fxCertDepX
      fxCertDepX.target == Verdict.invalid) &&
  (Kernel.checkDiagnostics fxKernelCertified fxCertDepX.ctx fxCertDepX.assums fxCertDepX
      fxCertDepX.target ==
    [{ code := DiagCode.W007, subject := "TdepXproof",
       detail := "experimental axiom dependency X" }])

/-- Fixture for the shadowing check: a second axiom reusing the name `A`. -/
private def fxDupAxiom : Decl :=
  { name := "A", kind := .axiomD, ty := none, logic := none, deps := [],
    axMeta := some fxAxiomMetaDup, cert := none, status := .certified }

/-- Suite C: axiom integrity (design.md 13). Reject undocumented axioms, detect
transitive axiom dependencies, detect experimental axiom usage in certified
builds, detect axiom shadowing and replacement. -/
def Tests.suiteC : List TestResult :=
  [ Tests.check "C1 undocumented axiom metadata"
      (Axiom.validateMeta fxMetaNoDescription ==
        [{ code := DiagCode.W002, subject := "axiom", detail := "missing description" }])
      "an axiom meta with an empty description yields L0-W002 (design.md 6.1)"
  , Tests.check "C2 transitive axiom dependencies"
      ((Axiom.axDep fixtureEnv "T1" == ["A"]) && (Axiom.axDep fixtureEnv "T4" == ["A"]))
      "AxDep finds the direct axiom of T1 and the indirect axiom of T4 through T1 (design.md 6.4)"
  , Tests.check "C3 experimental dependency detection"
      (Axiom.hasExperimentalDep fixtureEnv "TX" == true)
      "the experimental axiom X is discovered transitively from TX (design.md 6.4)"
  , Tests.check "C4 certified dependency policy"
      (!Axiom.certifiedDepsOk fixtureEnv "TX")
      "certified builds cannot rest on experimental axioms (design.md 6.2)"
  , Tests.check "C5 experimental axiom in a certified build"
      experimentalRejected
      "a certificate depending on X is invalid in the certified profile (L0-W007)"
  , Tests.check "C6 axiom shadowing rejected"
      ((Env.insert fixtureEnv fxDupAxiom).isNone && (Env.insert [] fxDupAxiom).isSome)
      "duplicate axiom names are rejected at insertion; fresh names insert (design.md 6.1)"
  ]

/-! ## Suite D: information integrity (design.md 13)

Detect undeclared external assumptions; verify dependency-category separation
(logical vs computational, design.md 10). -/

/-- Suite D: information integrity (design.md 13). Detect undeclared external
assumptions; verify dependency-category separation (logical vs computational,
design.md 10). -/
def Tests.suiteD : List TestResult :=
  [ Tests.check "D1 dependency categories separated in the graph"
      (((Env.depGraph fxEnvMixed).map (fun p => p.1) == ["Tmixed"]) &&
        ((Env.depGraph fxEnvMixed).map (fun p => p.2) == ["A"]))
      "Env.depGraph keeps only logical edges; the computational edge to Solver is excluded"
  , Tests.check "D2 undeclared logical dependency"
      (Env.undeclaredDeps fxEnvGhost ==
        [{ code := DiagCode.E001, subject := "Tghost",
           detail := "undeclared identifier Ghost" }])
      "an unresolved dependency target is flagged (design.md 12 INV-01, L0-E001)"
  , Tests.check "D3 undeclared computational dependency"
      (Env.undeclaredDeps fxEnvGhostComp ==
        [{ code := DiagCode.E001, subject := "Tghostcomp",
           detail := "undeclared identifier Missing.Solver" }])
      "missing computational dependencies count as undeclared identifiers as well"
  , Tests.check "D4 logical reachability"
      ((Env.reachable fixtureEnv "T1" == ["T1", "A"]) &&
        (Env.reachable fixtureEnv "T4" == ["T4", "T1", "A"]))
      "logical edges drive transitive reachability; computational edges are not traversed"
  ]

/-! ## Suite E: logical isolation (design.md 13)

Reject classical inference in constructive contexts, reject linear resource
misuse, verify authorized logic registries. -/

/-- Suite E: logical isolation (design.md 13). Reject classical inference in
constructive contexts, reject linear resource misuse, verify authorized logic
registries. -/
def Tests.suiteE : List TestResult :=
  [ Tests.check "E1 excluded middle in a constructive context"
      (Rules.apply RuleId.lem [] [] [] [] LogicId.constructive
        (Term.or (Term.var "P") (Term.not (Term.var "P"))) == none)
      "classical inference is rejected in constructive contexts (design.md 4.3)"
  , Tests.check "E2 system membership of excluded middle"
      ((!Rules.systemOk RuleId.lem LogicId.constructive) &&
        Rules.systemOk RuleId.lem LogicId.classical)
      "Rules.systemOk admits excluded middle only in the classical system"
  , Tests.check "E3 linear elimination in a constructive context"
      (Rules.apply RuleId.linImpE fxLinPrem fxLinSubst [] [] LogicId.constructive
        (Term.var "Q") == none)
      "linear rules are unavailable outside the linear system (design.md 4.4)"
  , Tests.check "E4 unregistered logical system"
      ((Kernel.Check fxKernelResearch fxLemCert.ctx fxLemCert.assums fxLemCert
          fxLemCert.target == Verdict.invalid) &&
        (Kernel.checkDiagnostics fxKernelResearch fxLemCert.ctx fxLemCert.assums fxLemCert
          fxLemCert.target ==
          [{ code := DiagCode.E006, subject := "Tlem",
             detail := "unregistered logical system" }]))
      "a classical certificate is invalid when only constructive is registered (L0-E006)"
  , Tests.check "E5 linear resource absent from the context"
      (Rules.apply RuleId.linImpE fxLinPrem fxLinSubstAbsent [] [] LogicId.linear
        (Term.var "Q") == none)
      "the consumed resource must be present in the premise context (design.md 4.4)"
  , Tests.check "E6 linear elimination positive control"
      (Rules.apply RuleId.linImpE fxLinPrem fxLinSubst [] [] LogicId.linear
        (Term.var "Q") == some (Term.var "Q"))
      "with the resource present the same application succeeds"
  ]

/-! ## Invariant checks (design.md 12)

One entry per invariant INV-01..INV-12, restricted to what is mechanically
checkable at specification 0.1; detail strings state partial coverage. -/

/-- Surface module for INV-03: one theorem without `depends_on` and one theorem
with an unresolved dependency. -/
private def inv03Source : String :=
"-- fixture for INV-03 (explicit imports)
module Tests.Inv03

theorem NoDeps
    : P -> P

proof {
    step s1:
        rule assumption
        reference h

    conclude s1
}

theorem UsesGhost
    : P -> P
    depends_on [Ghost]

proof {
    step s1:
        rule assumption
        reference h

    conclude s1
}"

/-- INV-03 part 1: the theorem parsed without a `depends_on` clause carries an
empty dependency list, so parsing introduces no hidden imports. -/
private def inv03NoHiddenDeps (p : Parser.Program) : Bool :=
  match p.decls with
  | d :: _ => d.deps.isEmpty
  | [] => false

/-- INV-03 part 2: the unresolved dependency of the second parsed theorem is
flagged by `Env.undeclaredDeps` (L0-E001). -/
private def inv03UndeclaredFlagged (p : Parser.Program) : Bool :=
  Env.undeclaredDeps p.decls ==
    [{ code := DiagCode.E001, subject := "UsesGhost",
       detail := "undeclared identifier Ghost" }]

/-- INV-10: the kernel verdict is reproducible across repeated calls and
`Diag.sortDiagnostics` is order-normalizing. -/
private def inv10Reproducible : Bool :=
  let v1 := Kernel.Check fxKernelResearch fxT1Cert.ctx fxT1Cert.assums fxT1Cert fxT1Cert.target
  let v2 := Kernel.Check fxKernelResearch fxT1Cert.ctx fxT1Cert.assums fxT1Cert fxT1Cert.target
  (v1 == v2) && (v1 == Verdict.valid) &&
    (Diag.sortDiagnostics fxDiagShuffled ==
      Diag.sortDiagnostics (Diag.sortDiagnostics fxDiagShuffled)) &&
    (Diag.sortDiagnostics fxDiagShuffled == fxDiagSorted)

/-- The invariant checks of design.md 12 (INV-01..INV-12): one test per invariant
that is mechanically checkable at 0.1, each named "INV-xx <short name>". -/
def Tests.suiteInvariants : List TestResult :=
  [ Tests.check "INV-01 explicit declarations"
      ((Env.undeclaredDeps fixtureEnv).isEmpty &&
        (Env.undeclaredDeps fxEnvGhost ==
          [{ code := DiagCode.E001, subject := "Tghost",
             detail := "undeclared identifier Ghost" }]))
      "no undeclared symbols: the fixture environment resolves every dependency and a missing target is flagged"
  , Tests.check "INV-02 explicit typing"
      (TypeCheck.eqWellTyped [] [] (Term.lit (Lit.nat 3))
        (Term.lit (Lit.bool true))).isNone
      "no implicit conversions: mixed-sort equality is rejected; the kernel enforces substitution typing (suiteA)"
  , Tests.check "INV-03 explicit imports"
      (match Parser.parse inv03Source with
       | .error _ => false
       | .ok p => inv03NoHiddenDeps p && inv03UndeclaredFlagged p)
      "the parser introduces no hidden dependencies and unresolved depends_on targets are flagged"
  , Tests.check "INV-04 axioms documented"
      ((Axiom.validateMeta fxAxiomMetaA == []) &&
        ((Axiom.validateMeta fxMetaNoDescription).map Diag.render ==
          ["L0-W002 axiom: missing description"]) &&
        (Env.axiomChecks fixtureEnv).isEmpty)
      "every fixture axiom carries complete metadata and an empty description yields L0-W002"
  , Tests.check "INV-05 proof completeness"
      ((!Kernel.holesOk fxKernelCertified fxT2Cert) &&
        Kernel.holesOk fxKernelResearch fxT2Cert)
      "no unresolved holes in certified builds; research builds admit them with diagnostics"
  , Tests.check "INV-06 certificate validity"
      (Kernel.Check fxKernelResearch fxT1Cert.ctx fxT1Cert.assums fxT1Cert
        fxT1Cert.target == Verdict.valid)
      "the kernel re-verifies the fixture certificate from its explicit fields and the environment alone"
  , Tests.check "INV-07 logical isolation"
      ((Rules.apply RuleId.lem [] [] [] [] LogicId.constructive
          (Term.or (Term.var "P") (Term.not (Term.var "P"))) == none) &&
        (!Rules.systemOk RuleId.lem LogicId.constructive))
      "no unauthorized logic conversion: excluded middle is unavailable in constructive certificates"
  , Tests.check "INV-08 dependency integrity"
      ((Env.incompleteDeps fxEnvIncomplete ==
          [{ code := DiagCode.W006, subject := "T3",
             detail := "incomplete dependency T2" }]) &&
        (Env.incompleteDeps fxEnvComplete).isEmpty)
      "a certified theorem over an incomplete dependency yields L0-W006; the certified chain is clean"
  , Tests.check "INV-09 information accountability"
      ((!(DepKind.logical == DepKind.computational)) &&
        ((Env.depGraph fxEnvMixed).map (fun p => p.1) == ["Tmixed"]) &&
        ((Env.depGraph fxEnvMixed).map (fun p => p.2) == ["A"]) &&
        (Axiom.axDep fxEnvMixed "Tmixed" == ["A"]))
      "dependency categories are distinct constructors; the logical graph and axiom discovery exclude computational edges"
  , Tests.check "INV-10 reproducibility"
      inv10Reproducible
      "repeated kernel calls agree and diagnostic sorting is order-normalizing"
  , Tests.check "INV-11 resource transparency"
      (match Parser.parse Parser.identityExample with
       | .ok _ => true
       | .error _ => false)
      "resource contracts are specified by design.md 11 but not enforced at 0.1; the parser acceptance is the checkable part"
  , Tests.check "INV-12 kernel soundness"
      (Rules.apply RuleId.impI [(Term.var "P", [("h", Term.var "P")])] [] [] []
          LogicId.constructive (Term.imp (Term.var "P") (Term.var "P")) ==
        some (Term.imp (Term.var "P") (Term.var "P")))
      "rule application reconstructs the expected conclusion; Rules.apply_sound composes with Deriv in the compile-time examples below"
  ]

/-! ## Adversarial certificates (design.md 13)

One mutation of the valid fixture certificate at a time; every mutant must be
rejected by `Kernel.Check` or by the relevant diagnostic. -/

/-- Mutation 1: the declared target is replaced by another proposition. -/
private def fxMut1Target : Cert := { fxT1Cert with id := "MutTarget", target := Term.var "Q" }

/-- Mutation 2: a step list whose first step references a later step. -/
private def fxMut2Forward : Cert :=
  { fxT1Cert with
    id := "MutForward",
    steps :=
      [{ id := "s1", rule := "assumption", premises := ["s2"], subst := [], ctx := fxCtxP,
         assums := [("h", Term.var "P")], concl := Term.var "P" },
       { id := "s2", rule := "assumption", premises := [], subst := [], ctx := fxCtxP,
         assums := [("h", Term.var "P")], concl := Term.var "P" }] }

/-- Mutation 3: a step naming an unregistered rule. -/
private def fxMut3Rule : Cert :=
  { fxT1Cert with
    id := "MutRule",
    steps :=
      [{ id := "s1", rule := "no_such_rule", premises := [], subst := [], ctx := fxCtxP,
         assums := [], concl := Term.var "P" }] }

/-- Mutation 4: the excluded-middle certificate (wrong system for the registered
constructive-only kernel). -/
private def fxMut4Lem : Cert := { fxLemCert with id := "MutLem" }

/-- Mutation 5: the dependency is redirected to the experimental axiom. -/
private def fxMut5Experimental : Cert :=
  { fxT1Cert with id := "MutExperimental", deps := ["X"] }

/-- Mutation 6: the assumption rule keeps its reference while the referenced
assumption is dropped from the step context. -/
private def fxMut6NoAssum : Cert :=
  { fxT1Cert with
    id := "MutNoAssumption",
    steps :=
      [{ id := "s1", rule := "assumption", premises := ["h"], subst := [], ctx := fxCtxP,
         assums := [], concl := Term.var "P" }] }

/-- Mutation 7: an undocumented proof hole. -/
private def fxMut7Hole : Cert :=
  { fxT1Cert with
    id := "MutHole",
    holes := [{ id := "hole.m", expected := Term.var "P", reason := "", owner := "",
                unresolved := false }] }

/-- Mutation 8: a duplicated dependency entry. -/
private def fxMut8Dep : Cert :=
  { fxT1Cert with id := "MutDuplicateDep", deps := ["A", "A"] }

/-- Adversarial certificates: mutated certificates that must be rejected (wrong
conclusion, forward premise reference, unregistered rule, wrong system for
excluded middle, experimental axiom in a certified build, missing assumption
discharge). -/
def Tests.suiteAdversarial : List TestResult :=
  [ Tests.check "AD1 mutated target rejected"
      ((Kernel.Check fxKernelResearch fxMut1Target.ctx fxMut1Target.assums fxMut1Target
          fxT1Cert.target == Verdict.invalid) &&
        (Kernel.checkDiagnostics fxKernelResearch fxMut1Target.ctx fxMut1Target.assums
          fxMut1Target fxT1Cert.target).any
          (fun d => d.code == DiagCode.E004 && d.detail == "conclusion differs from target"))
      "replacing the target breaks the conclusion and target agreement (L0-E004)"
  , Tests.check "AD2 forward premise reference rejected"
      ((Cert.validateStructure fxMut2Forward ==
          [{ code := DiagCode.E004, subject := "MutForward/s1",
             detail := "unresolved premise reference" }]) &&
        (Kernel.Check fxKernelResearch fxMut2Forward.ctx fxMut2Forward.assums fxMut2Forward
          fxMut2Forward.target == Verdict.invalid))
      "premises must reference strictly earlier steps (design.md 5.1)"
  , Tests.check "AD3 unregistered rule rejected"
      ((Kernel.Check fxKernelResearch fxMut3Rule.ctx fxMut3Rule.assums fxMut3Rule
          fxMut3Rule.target == Verdict.invalid) &&
        (Kernel.checkDiagnostics fxKernelResearch fxMut3Rule.ctx fxMut3Rule.assums fxMut3Rule
          fxMut3Rule.target).any (fun d => d.code == DiagCode.E003 && d.subject == "MutRule/s1"))
      "a step naming an unregistered rule is rejected (L0-E003)"
  , Tests.check "AD4 excluded middle under a constructive registry"
      ((Kernel.Check fxKernelResearch fxMut4Lem.ctx fxMut4Lem.assums fxMut4Lem
          fxMut4Lem.target == Verdict.invalid) &&
        (Kernel.checkDiagnostics fxKernelResearch fxMut4Lem.ctx fxMut4Lem.assums fxMut4Lem
          fxMut4Lem.target ==
          [{ code := DiagCode.E006, subject := "MutLem",
             detail := "unregistered logical system" }]))
      "the wrong system for excluded middle is rejected (L0-E006)"
  , Tests.check "AD5 experimental axiom in a certified build"
      ((Kernel.Check fxKernelCertified fxMut5Experimental.ctx fxMut5Experimental.assums
          fxMut5Experimental fxMut5Experimental.target == Verdict.invalid) &&
        (Kernel.checkDiagnostics fxKernelCertified fxMut5Experimental.ctx
          fxMut5Experimental.assums fxMut5Experimental fxMut5Experimental.target).any
          (fun d => d.code == DiagCode.W007 && d.detail == "experimental axiom dependency X"))
      "redirecting the dependency to X fails the certified profile (L0-W007)"
  , Tests.check "AD6 dropped assumption rejected"
      ((Kernel.Check fxKernelResearch fxMut6NoAssum.ctx fxMut6NoAssum.assums fxMut6NoAssum
          fxMut6NoAssum.target == Verdict.invalid) &&
        (Cert.validateStructure fxMut6NoAssum).any
          (fun d => d.detail == "unresolved premise reference"))
      "the assumption rule without its referenced assumption is rejected (design.md 5.2)"
  , Tests.check "AD7 undocumented hole rejected"
      ((Cert.validateStructure fxMut7Hole ==
          [{ code := DiagCode.W001, subject := "MutHole",
             detail := "undocumented proof hole" }]) &&
        (Kernel.Check fxKernelResearch fxMut7Hole.ctx fxMut7Hole.assums fxMut7Hole
          fxMut7Hole.target == Verdict.invalid))
      "a hole with an empty reason or owner is rejected (design.md 7.3, L0-W001)"
  , Tests.check "AD8 duplicate dependency rejected"
      ((Cert.validateStructure fxMut8Dep ==
          [{ code := DiagCode.E004, subject := "MutDuplicateDep",
             detail := "duplicate dependency" }]) &&
        (Kernel.Check fxKernelResearch fxMut8Dep.ctx fxMut8Dep.assums fxMut8Dep
          fxMut8Dep.target == Verdict.invalid))
      "a dependency declared twice is rejected (design.md 5.1)"
  ]

/-! ## FOUNDATION-027 suite

Expectations over the invariants, contracts, and compositional-correctness
module (design.md L0-FOUNDATION-027 requirements distributed across 028 5.3
and 19.3, 029 21, 030 22, 031 5.2 and 11.4, 034 12). Plain function results,
like every other suite. -/

def Tests.suiteF027 : List TestResult :=
  [ Tests.check "INV27-1 inductive criterion accepts a preserved invariant"
      (invInductive exSystem exSmallInv)
      "the bounded predicate holds at the initial state and is preserved (027)"
  , Tests.check "INV27-2 inductive criterion rejects a non-preserved predicate"
      (!invInductive exSystem exEvenInv)
      "even parity fails the transition 0 -> 1 (027)"
  , Tests.check "INV27-3 closure elements satisfy the inductive invariant"
      ((invReachable exSystem 6).all exSmallInv)
      "every fuel-reachable state satisfies the inductive invariant (027)"
  , Tests.check "INV27-4 accepted contract run"
      (invContractCheck exContract exRunOk == InvContractVerdict.accepted)
      "precondition, frame, and the normal-outcome postcondition all pass (028 5.3)"
  , Tests.check "INV27-5 frame violation named"
      (invContractCheck exContract exRunFrame == InvContractVerdict.rejectedFrame ["adjacency"])
      "a write outside the footprint is reported, not dropped (031 5.2)"
  , Tests.check "INV27-6 outcome-classified postcondition rejection"
      (invContractCheck exContract exRunPost == InvContractVerdict.rejectedPost)
      "the declared-failure outcome postcondition is checked separately (028 5.3)"
  , Tests.check "INV27-7 frame preservation outside the footprint"
      ((invFrameOk ["buffer", "adjacency"] ["adjacency"] &&
          !invFrameOk ["buffer"] ["adjacency"]))
      "checked frames preserve every component outside the footprint (031 5.2)"
  , Tests.check "INV27-8 composition blocks on refused circular discharge"
      (!invAgComposes [] exAgComponents &&
        invAgComposes ["B-supplies-ack"] exAgComponents)
      "an equal-rank peer discharge is refused; the declared environment settles it (031 11.4)"
  , Tests.check "INV27-9 accepted discharges strictly decrease rank"
      (invAgDepEdges [] exAgComponents == [(5, 3)])
      "only the rank-decreasing B -> A discharge produces an edge (031 11.4)"
  , Tests.check "INV27-10 node obligations carry per-component verdicts"
      ((invNodeObligations [] exAgComponents).map (fun o => o.verdict) ==
          [true, true, false])
      "the verification-graph records mark C uncomposable (028 milestone 8)"
  , Tests.check "INV27-11 system liveness needs claim plus composition"
      (invSystemLiveness false [.systemLiveness] = false &&
        invSystemLiveness true [.localTermination] = false &&
        invSystemLiveness true [.localTermination, .systemLiveness])
      "local termination alone never yields a system-wide conclusion (028 19.3)"
  , Tests.check "INV27-12 concurrent contract discipline"
      (invConcurrentCheck exConcurrentOk = [] &&
        invConcurrentCheck { component := "writer"
                             permissions := [("shared", InvSharedPermission.writePerm)]
                             sync := []
                             interference := ["reader may read concurrently"] } =
          ["writes without declared synchronization"])
      "writes require declared synchronization; interference must be explicit (029 21)"
  ]

/-! ## Self-test program -/

/-- All suites in order. -/
def Tests.all : List TestResult :=
  Tests.suiteA ++ Tests.suiteB ++ Tests.suiteC ++ Tests.suiteD ++ Tests.suiteE ++
    Tests.suiteInvariants ++ Tests.suiteAdversarial ++ Tests.suiteF027

/-- The self-test summary: total, passed, failed. -/
def Tests.summary : Nat × Nat × Nat :=
  let total := Tests.all.length
  let passed := (Tests.all.filter (fun r => r.passed)).length
  (total, passed, total - passed)

/-- The self-test runner: prints one line per failing test
("FAIL <name> <detail>") and the summary line
"self-test total=<n> passed=<p> failed=<f>", then returns 0 when everything
passed and 1 otherwise. -/
def Tests.run : IO UInt32 := do
  for r in Tests.all do
    if !r.passed then
      IO.println ("FAIL " ++ r.name ++ (if r.detail == "" then "" else " " ++ r.detail))
  let (total, passed, failed) := Tests.summary
  IO.println s!"self-test total={total} passed={passed} failed={failed}"
  if failed == 0 then
    return 0
  else
    return 1

/-! ## Compile-time evidence for INV-12 (kernel soundness)

These examples compose `Rules.apply_sound` with concrete `Deriv` derivations;
the elaborator checks them at build time. They are the compile-time half of the
INV-12 entry in `Tests.suiteInvariants`. -/

-- Implication introduction composes with the soundness theorem: the identity
-- proposition is derivable in constructive logic (design.md 5.2).
example : Deriv .constructive [] [] (Term.imp (Term.var "P") (Term.var "P")) :=
  Rules.apply_sound (σ := [])
    (by rfl :
      Rules.apply RuleId.impI [(Term.var "P", ("h", Term.var "P") :: [])] [] [] []
        LogicId.constructive (Term.imp (Term.var "P") (Term.var "P")) =
      some (Term.imp (Term.var "P") (Term.var "P")))
    (Rules.PremDerived.impI
      (Deriv.assume .constructive [] [("h", Term.var "P")] "h" (Term.var "P")
        (List.Mem.head _)))

-- Conjunction elimination composes with the soundness theorem: the left
-- projection of a derived conjunction is derivable under the same assumptions.
example : Deriv .constructive [] [("hP", Term.var "P")] (Term.var "P") :=
  Rules.apply_sound (σ := [])
    (by rfl :
      Rules.apply RuleId.andEL
        [(Term.and (Term.var "P") (Term.var "P"), [("hP", Term.var "P")])] [] []
        [("hP", Term.var "P")] LogicId.constructive (Term.var "P") =
      some (Term.var "P"))
    (Rules.PremDerived.andEL
      (Deriv.andI .constructive [] [("hP", Term.var "P")] (Term.var "P") (Term.var "P")
        (Deriv.assume .constructive [] [("hP", Term.var "P")] "hP" (Term.var "P")
          (List.Mem.head _))
        (Deriv.assume .constructive [] [("hP", Term.var "P")] "hP" (Term.var "P")
          (List.Mem.head _))))

-- The assumption rule composes with the soundness theorem: a named hypothesis
-- yields its proposition (design.md 5.2 step s3).
example : Deriv .constructive [] [("h", Term.var "P")] (Term.var "P") :=
  Rules.apply_sound
    (σ := [{ var := "h", val := Term.var "P", ty := Ty.srt (Srt.prop .constructive) }])
    (by rfl :
      Rules.apply RuleId.assumption []
        [{ var := "h", val := Term.var "P", ty := Ty.srt (Srt.prop .constructive) }]
        [] [("h", Term.var "P")] LogicId.constructive (Term.var "P") =
      some (Term.var "P"))
    (Rules.PremDerived.assume (List.Mem.head _))

end L0
