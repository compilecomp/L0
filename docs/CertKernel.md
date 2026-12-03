# CertKernel

## Abstract

Proof certificates, proof checking, independent verification, and the proof-kernel trusted computing base: the certificate envelope with claim, producer, evidence kind, and checker reference; the declared checker registry; the three-step checking pipeline; the strict seven-outcome fail-closed verification gate; the TCB component inventory with the eight trust classes, kernel trust-boundary exclusions, and determining-component growth budget; the three soundness levels with mandatory trust disclosure and target-claim completion; the KRN-PO kernel proof obligation registry; soundness obligations as typed data; and the authority separation between untrusted production and the trusted checker. The module formalizes design.md L0-FOUNDATION-019/020. Inputs are the declared data described below; outputs are the deterministic checkers, classifications, and theorems listed, all total functions over Lean 4 core types.

## Formal Definitions

- `EvidenceKind`
- `CertEnvelope`
- `CertEnvelope.wf`
- `checkerRegistry`
- `CheckStep`
- `StepResult`
- `runStep`
- `checkPipeline`
- `SoundnessObligation`
- `ObligationStatus`
- `tcbRegistry`
- `tcbOk`
- `RoleSeparation`
- `RoleSeparation.ok`
- `VerificationResult` (the seven named outcomes of design.md 020 §13)
- `VerifyEnvelopeState`
- `verifyEnvelopeAccepts`
- `verifyEnvelope`
- `TcbClass` (the eight trust classes of design.md 020 §16.2)
- `TcbClass.mayDetermine`
- `TcbClass.evidenceRequired`
- `TcbComponent`
- `repoModules`
- `tcbInventory`
- `tcbInventoryClassified`
- `determiningBudget`
- `determiningCount`
- `KernelOp`
- `kernelExclusions`
- `kernelOps`
- `kernelOpAdmissible`
- `SoundnessLevel`
- `SoundnessLevel.kernelSufficient`
- `TrustDisclosure`
- `TrustDisclosure.complete`
- `CertifiedResult`
- `completeForTargetClaim`
- `disclosureExample`
- `KernelProofObligation`
- `kernelProofObligations`

## Algorithm

The pipeline is O(steps); the verification gate is O(pipeline); TCB release checking is O(obligations); inventory and obligation audits are O(inventory) or O(registry); envelope well-formedness is O(1).

## Invariants

1. The pipeline is deterministic (checkPipeline_det).
2. An envelope with an empty claim fails at the structural step (checkPipeline_empty_claim); a well-formed envelope passes (checkPipeline_accepts_rep).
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

## Integration Points

Depends on: L0.Basic, L0.Diag, L0.Cert. Depended on by: root module.

## Known Limitations

- The pipeline checks the envelope level; the logical derivation kernel L0.Kernel remains the authority for derivations (design.md 20 separation).
- One soundness obligation (rule-soundness lifting) is honestly open at 0.1.
- Twenty-five of the thirty KRN-PO kernel proof obligations remain honestly open; the registry cites evidence only for the five discharged ones (KRN-PO-001, 016, 021, 022, 030).
- The TCB inventory is declared data: it records and audits classifications, not formal refinement arguments for every component.
