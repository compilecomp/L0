# CertKernel

## Abstract

Proof certificates, proof checking, independent verification, and the proof-kernel trusted computing base: the certificate envelope with claim, producer, evidence kind, and checker reference; the declared checker registry; the three-step checking pipeline; soundness obligations as typed data; and the authority separation between untrusted production and the trusted checker. The module formalizes design.md L0-FOUNDATION-019/020. Inputs are the declared data described below; outputs are the deterministic checkers, classifications, and theorems listed, all total functions over Lean 4 core types.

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

## Algorithm

The pipeline is O(steps); TCB release checking is O(obligations); envelope well-formedness is O(1).

## Invariants

1. The pipeline is deterministic (checkPipeline_det).
2. An envelope with an empty claim fails at the structural step (checkPipeline_empty_claim); a well-formed envelope passes (checkPipeline_accepts_rep).
3. Envelopes with undeclared checkers are rejected (CertEnvelope_wf_rejects_undeclared).
4. The TCB honestly reports not-releasable while any soundness obligation is open (tcb_blocked_while_open).
5. No producer can be its own checker (RoleSeparation.ok, RoleSeparation_self_rejected).

## Integration Points

**Depends on:** see below.
**Depended on by:** see below.

Depends on: L0.Basic, L0.Diag, L0.Cert. Depended on by: root module.

## Known Limitations

- The pipeline checks the envelope level; the logical derivation kernel L0.Kernel remains the authority for derivations (design.md 20 separation).
- One soundness obligation (rule-soundness lifting) is honestly open at 0.1.
