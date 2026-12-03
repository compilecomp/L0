# CertKernel

## Abstract

Proof certificates, proof checking, independent verification, and the proof-kernel trusted computing base: the certificate envelope with claim subject fields, evidence, dependency references, and checker reference; the declared checker registry; the three registered checkers implemented as real payload validators (structural evidence format, semantic claim-subject consistency, dependency closure) dispatched by the checking pipeline, so a mismatched checker/payload pair or a failed check is blocked, never accepted; the strict seven-outcome fail-closed verification gate; the TCB component inventory with the eight trust classes, kernel trust-boundary exclusions, and determining-component growth budget; the three soundness levels with mandatory trust disclosure and target-claim completion; the KRN-PO kernel proof obligation registry; soundness obligations as typed data; and the authority separation between untrusted production and the trusted checker. The module formalizes design.md L0-FOUNDATION-019/020. Inputs are the declared data described below; outputs are the deterministic checkers, classifications, and theorems listed, all total functions over Lean 4 core types.

## Formal Definitions

```lean
inductive EvidenceKind where
  | derivationRef : String -> EvidenceKind
  | modelWitness : String -> EvidenceKind
  | computationTrace : String -> EvidenceKind

structure CertEnvelope where
  claim : String
  producer : String
  evidenceKind : EvidenceKind
  checkerName : String
  claimTerm : String
  claimProp : String
  deps : List String

def CertEnvelope.wf (e : CertEnvelope) : Bool

def checkerRegistry : List String

def checkerMatchesPayload (e : CertEnvelope) : Bool

def checkDependencies (e : CertEnvelope) : StepResult

def checkerKernelDerivation (e : CertEnvelope) : StepResult

def checkerModelCheck (e : CertEnvelope) : StepResult

def checkerTraceReplay (e : CertEnvelope) : StepResult

def checkPayload (e : CertEnvelope) : StepResult

def checkPipeline (e : CertEnvelope) : StepResult

structure VerifyEnvelopeState where
  env : CertEnvelope
  envValid : Bool
  axiomOk : Bool
  internalOk : Bool
  resourceOk : Bool

inductive VerificationResult where
  | accepted
  | rejected
  | unsupported
  | invalidEnvironment
  | axiomPolicyViolation
  | resourceExhausted
  | internalFailure

def verifyEnvelopeAccepts (e : CertEnvelope) : Bool

def verifyEnvelope (s : VerifyEnvelopeState) : VerificationResult

inductive TcbClass where
  | tcbCore
  | tcbPolicy
  | tcbEnvironment
  | tcbPlatform
  | verified
  | validated
  | untrusted
  | experimental

def TcbClass.mayDetermine : TcbClass -> Bool

def TcbClass.evidenceRequired : TcbClass -> Bool

structure TcbComponent where
  id : String
  version : String
  purpose : String
  cls : TcbClass
  spec : String
  assumptions : String
  modules : List String

structure KernelProofObligation where
  id : String
  statement : String
  status : ObligationStatus
  evidence : String

def kernelProofObligations : List KernelProofObligation
```

- `EvidenceKind`: the three evidence kinds; each belongs to exactly one family (`EvidenceKind.family : EvidenceKind -> EvidenceFamily` over `EvidenceFamily := derivation | model | trace`), so each certificate kind has its own checker (design.md 019 §4.1).
- `CertEnvelope`: the certificate envelope; the claim names exactly one subject (`claimTerm` or `claimProp`) and `deps` lists the dependency references the certificate rests on (019 §2.3). Production is untrusted; the envelope is data any party can produce.
- `CertEnvelope.wf`: nonempty claim and producer, and the checker must be declared in `checkerRegistry`; the real payload validation happens in the pipeline.
- `checkerRegistry`: the declared checkers `["kernel-derivation", "model-check", "trace-replay"]`; production outside the registry is rejected.
- `checkerMatchesPayload`: true iff the declared checker implements the checker for the envelope's evidence family (`checkerFamily : String -> Option EvidenceFamily`); a mismatched checker/payload pair is blocked, never accepted.
- `checkDependencies`: the dependency closure (CERT-INV-006); dependencies must be nonempty and each reference well formed (`depRefWf : String -> Bool`, nonempty without whitespace). Every registered checker enforces this closure.
- `checkerKernelDerivation`: the structural checker `kernel-derivation`; validates presence and the declared `drv/` evidence format (`derivationRefWf`), then the dependency closure.
- `checkerModelCheck`: the semantic checker `model-check`; validates the `mdl/` witness format (`modelWitnessWf`) and the claim-subject consistency (a model witness establishes a propositional claim, so `claimProp` populated and `claimTerm` empty, never both), then the dependency closure.
- `checkerTraceReplay`: the dependency checker `trace-replay`; validates the `trc/` trace format (`computationTraceWf`) and the dependency closure.
- `checkPayload`: dispatches to the registered checker matching the envelope's evidence family; a checker/payload mismatch is the named failure `checker-payload-mismatch` and can never yield acceptance.
- `checkPipeline`: runs `CheckStep` `[.structural, .registration, .evidence]` in declared order over `StepResult := pass | fail String`; the first failure names the reason.
- `VerifyEnvelopeState` / `VerificationResult` / `verifyEnvelopeAccepts` / `verifyEnvelope`: the gate state of one verification request (envelope, environment validity, axiom policy, checker health, resources); the seven named outcomes of design.md 020 §13 (only `accepted` establishes a derivation); the acceptance condition `e.wf && checkPipeline e = StepResult.pass` once every gate guard holds; and the fail-closed gate (020 §13, §15.4) that checks every failure mode before acceptance and additionally requires the envelope check to have passed.
- `TcbClass`: the eight trust classes (020 §16.2): four trusted TCB classes and four verification-status classes; `mayDetermine` is true only for the trusted TCB classes, and `evidenceRequired` is true for everything outside the trusted path.
- `TcbComponent`: one TCB inventory record (identifier, version, purpose, trust class, specification reference, declared assumptions, covered modules); `tcbInventory` covers all 44 repository modules (`repoModules`) and the verdict-determining set stays within `determiningBudget := 8`.
- `KernelProofObligation` / `kernelProofObligations`: the KRN-PO registry of 020 §14.1-14.2, thirty obligations (KRN-PO-001 through KRN-PO-030); discharged entries cite evidence, the rest remain honestly open.

## Algorithm

The pipeline is O(steps + evidence + dependencies): structural check, registration check, then real payload validation dispatched to the matching registered checker (format validation over the payload string, claim-subject consistency for model witnesses, and the dependency closure over `depRefWf`). The verification gate is O(pipeline) (`verifyEnvelope` re-runs the guards and the acceptance condition); TCB release checking is O(obligations) (`tcbOk`); inventory and obligation audits are O(inventory) or O(registry) (`tcbInventoryClassified`, `tcb_inventory_complete`, `kernelObligations_honest`); envelope well-formedness is O(1). No step panics; every rejection is a named failure reason.

## Invariants

1. The pipeline is deterministic (checkPipeline_det).
2. An envelope with an empty claim fails at the structural step (checkPipeline_empty_claim); a well-formed envelope passes, including the real payload check by the matching registered checker (checkPipeline_accepts_rep).
3. Envelopes with undeclared checkers are rejected (CertEnvelope_wf_rejects_undeclared).
4. The TCB honestly reports not-releasable while any soundness obligation is open (tcb_blocked_while_open).
5. No producer can be its own checker (RoleSeparation.ok, RoleSeparation_self_rejected).
6. The gate is fail-closed: resource exhaustion, invalid environments, axiom-policy violations, and internal checker failures each return their own non-accepting outcome and are never acceptance (verifyEnvelope_exhausted, verifyEnvelope_exhausted_not_accepted, verifyEnvelope_invalidEnv, verifyEnvelope_invalidEnv_not_accepted, verifyEnvelope_axiomPolicy, verifyEnvelope_internalFailure).
7. An undeclared checker yields unsupported, never silent acceptance or rejection (verifyEnvelope_undeclared_checker_unsupported).
8. Acceptance is always backed by a passed check (verifyEnvelope_accepted_backs_pipeline).
9. Untrusted and experimental classes never determine verdicts, and classes requiring evidence never determine (TcbClass.untrusted_not_determining, TcbClass.experimental_not_determining, TcbClass.evidence_required_never_determines, tcb_inventory_untrusted_never_determines, tcb_inventory_experimental_never_determines).
10. The TCB inventory is classified and complete over all repository modules, and the determining set stays within its growth budget (tcb_inventory_classified, tcb_inventory_complete, tcb_inventory_size, tcb_determining_within_budget).
11. All seven excluded discovery operations are inadmissible at the kernel boundary; exactly the kernel's three checking steps are admissible (kernelExclusions_seven, kernelExclusions_inadmissible, kernelOps_exactly_checking_admissible).
12. The three soundness levels are pairwise distinct, and kernel acceptance alone is not implementation-correctness or application-adequacy evidence (SoundnessLevel.levels_distinct, SoundnessLevel.kernel_not_sufficient_implementation, SoundnessLevel.kernel_not_sufficient_adequacy).
13. A kernel-only proof does not complete a target claim without model-to-target correspondence evidence; with it, a certified acceptance completes the claim (target_claim_needs_correspondence, target_claim_with_correspondence).
14. The KRN-PO registry tracks all thirty obligations and marks exactly the evidence-cited ones discharged: five discharged, twenty-five honestly open (kernelObligations_complete, kernelObligations_honest, kernelObligations_discharged_count).
15. A mismatched checker/payload pair is blocked with a named failure and never accepted (checkPipeline_mismatch_blocked); at the gate it is `unsupported` (verifyEnvelope_mismatch_unsupported).
16. The dependency closure is enforced by every registered checker: empty or malformed dependencies fail (checkDependencies, checkPipeline_empty_deps_blocked, CERT-INV-006), and a model witness cannot establish a term claim (checkPipeline_claim_subject_inconsistent).

## Integration Points

Depends on: L0.Basic, L0.Diag, L0.Cert. Depended on by: root module L0.lean.

Exact boundary signatures:

- Exposes the envelope-level acceptance authority: `def checkPipeline (e : CertEnvelope) : StepResult` and `def verifyEnvelope (s : VerifyEnvelopeState) : VerificationResult` with `def verifyEnvelopeAccepts (e : CertEnvelope) : Bool`.
- Dependency references in `CertEnvelope.deps : List String` are identifiers; certificates are referenced by identifier, and the logical derivation kernel L0.Kernel remains the authority for derivations (design.md 20 separation). The `tcbRegistry : List SoundnessObligation` records the checker's own soundness obligations.

## Known Limitations

- The pipeline checks the envelope level; the logical derivation kernel L0.Kernel remains the authority for derivations (design.md 20 separation).
- One soundness obligation (rule-soundness lifting) is honestly open at 0.1.
- Twenty-five of the thirty KRN-PO kernel proof obligations remain honestly open; the registry cites evidence only for the five discharged ones (KRN-PO-001, 016, 021, 022, 030).
- The TCB inventory is declared data: it records and audits classifications, not formal refinement arguments for every component.
