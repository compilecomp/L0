# Kernel

## Abstract

The Kernel module implements the trusted certificate-checking procedure of design.md section 8. It receives a kernel configuration (declaration environment, registered logical systems, build profile), a certificate, and the ambient contexts, and returns a validity verdict plus a deterministic diagnostic report. Its job is to check proofs, not to discover them.

## Formal Definitions

```lean
inductive Verdict where
  | valid | invalid
structure Kernel where
  env : Env
  logics : List LogicId
  profile : Profile
def Kernel.checkStep (K : Kernel) (π : Cert) (done : Kernel.Done) (ctxAcc : Ctx)
    (stack : LCtx) (st : Step) : Bool
def Kernel.checkSteps (K : Kernel) (π : Cert) (done : Kernel.Done) (ctxAcc : Ctx)
    (stack : LCtx) (steps : List Step) : Bool
def Kernel.certValid (K : Kernel) (π : Cert) : Bool
def Kernel.holesOk (K : Kernel) (π : Cert) : Bool
def Kernel.depsOk (K : Kernel) (π : Cert) : Bool
def Kernel.Check (K : Kernel) (Γ : Ctx) (Δ : LCtx) (π : Cert) (P : Term) : Verdict
def Kernel.checkDiagnostics (K : Kernel) (Γ : Ctx) (Δ : LCtx) (π : Cert) (P : Term) :
    List Diagnostic
def Kernel.status (K : Kernel) (π : Cert) : ProofStatus
```

`Kernel.Done` is the list of validated-step records `(id, conclusion, assumption context)`. Domain constraints: declaration names in `K.env` are unique; `π` is a parsed core representation with untrusted contents.

## Algorithm

`Check` follows the eleven-step procedure of design.md 8.2:

1. `Cert.validateStructure` validates the certificate structure.
2. and 3. Every dependency identifier must resolve in the environment.
4. The target proposition must type as a proposition of the certificate's system (`TypeCheck.typeOfProp`) under the accumulated declaration context.
5. The certificate's logical system must be registered in `K.logics`; every step's rule must satisfy `Rules.systemOk`.
6. The explicit proof context is the certificate's own `ctx` and `assums`; the walk threads the accumulated variable-clause context `ctxAcc` and the open assumption stack `stack`.
7. Each step is validated by `checkStep`: the rule resolves through `ruleOf`; premise identifiers resolve through `premisesAvailable` (explicit references resolve against earlier validated steps; the assumption rule's references resolve against the open assumption context; steps without explicit premises chain implicitly onto the most recent validated step); substitutions must be well-formed (`Cert.substOk`) and each substituted value must type at its declared type; the reconstructed conclusion produced by `Rules.apply` must equal the declared conclusion.
8. Discharged assumptions are validated by the rule shapes themselves: implication introduction requires the premise context to extend the step's post-discharge context by exactly one hypothesis (the context discharge record of design.md 5.2); assumption steps extend the stack with their declared assumptions.
9. The final conclusion is validated by the last-step linkage in `certValid`: the last recorded step's conclusion must equal the certificate conclusion, which must equal the target.
10. The dependency closure is validated by `depsOk` under the build profile: dependencies must resolve, must not be invalid or blocked, strict and certified profiles require certified dependencies, and certified builds reject experimental axioms directly (`Axiom.certifiedOk` on axiom dependencies) and indirectly (`Axiom.certifiedDepsOk` over the AxDep closure of every dependency; design.md 6.4, 7.5).
11. The verdict is valid only when every check holds.

`checkDiagnostics` mirrors the walk with the same accumulated contexts and emits the registry diagnostics of design.md 7.2 in procedure order: structure, undeclared dependencies, unregistered logical systems, per-step rule and typing findings, sorry findings, dependency findings, and target mismatch.

Complexity: `checkSteps` is O(S * (R + P + V + T)) over steps, registry lookup, premises, and typing; dependency checks are O(D * E); diagnostics assembly is linear in findings.

## Invariants

1. The kernel never returns valid when a required dependency is unresolved or blocked (design.md 8.1).
2. A step is accepted only when the registered rule application reconstructs exactly the declared conclusion (design.md 8.2 step 7e and 7f).
3. No rule application can cross logical systems: `Rules.systemOk` and `Rules.apply` enforce system membership independently.
4. The walk threads one accumulated declaration context and one assumption stack, so every typing and discharge decision uses the same contexts as the verification walk.
5. Research builds admit unresolved holes with diagnostics; strict and certified builds reject them (design.md 7.5).
6. `Kernel.status` propagates dependency statuses through `Diag.propagate` (design.md 7.4).
7. The decision is a pure function of its inputs (design.md 8.5); `Soundness.check_deterministic` discharges it.

## Integration Points

Depends on: `L0.Basic` (Cert, Step, Subst, RuleId, ruleOf, Env, Decl, DeclKind, ProofStatus, Profile, LogicId, Term, splitLastList), `L0.TypeCheck` (typeOfTerm, typeOfProp, checkTy), `L0.Cert` (validateStructure, substOk, holeFree), `L0.Axiom` (certifiedOk), `L0.Diag` (sorryDiagnostics, obligationDiagnostics, propagate, statusLabelOf), `L0.Env` (lookup via `Env.lookup` on `List Decl`), `L0.Rules` (apply, systemOk).

Exact cross-module signatures consumed:

```lean
TypeCheck.typeOfProp : Env → Ctx → LogicId → Term → Option Ty
Cert.validateStructure : Cert → List Diagnostic
Rules.apply : RuleId → List (Term × LCtx) → List Subst → Ctx → LCtx → LogicId → Term → Option Term
Diag.propagate : Bool → Bool → List ProofStatus → ProofStatus
```

Depended on by: `L0.Soundness` (Check, checkStep, checkSteps for the soundness composition), `L0.Tests` (all suites exercise Check, checkStep, holesOk), `Main` (the check pipeline).

## Known Limitations

The parsed form of the design.md 5.2 example certificate is rejected by the walk: its binder-opening and hypothesis-opening steps carry no premises, and the strict step semantics requires every rule application to carry premises. The strict walk is the precise form of the context discharge records that design.md 5.2 marks as production work; the hand-built `Kernel.identityCert` shows the accepted strict form. Steps with zero premises chain implicitly onto the most recent validated step, which covers one-premise rules only; multi-premise rules require explicit premise references. Certificates for axioms are premise containers and are not verified through `Check`. The verification identity hash of design.md 8.5 is represented by the determinism theorem rather than a cryptographic hash at 0.1.
