# Privacy

## Abstract

The privacy governance layer (design.md L0-FOUNDATION-033): data subjects and personal-data classification, provenance and lineage, the purpose taxonomy with compatibility checks and per-purpose necessary-fields sets, consent records with scope, granularity, state, and validity windows, per-basis legal-basis validity for all six grounds, data minimization, recipients and authorized purposes, governed operations, the authorization decision function enforcing purpose limitation, basis validity, minimization, retention, and recipient authorization, data-subject request verification and handling with erasure, pseudonymization and re-identification risk, obligations, privacy contracts with a sample governed store, and the top-level privacy result statuses. Inputs are the explicit store, consent, retention, and operation records; outputs are deterministic authorization verdicts, request statuses, contract checks, and lifted privacy verdicts.

## Formal Definitions

- `PrivDataObject` — `structure PrivDataObject where ident : String, classOf : PrivDataClass, subject : String, collectedFor : String, provenance : PrivProvenance`: a governed personal-data object with the purpose of original collection.
- `PrivPurpose` — `structure PrivPurpose where ident : String, kind : PrivPurposeKind, compatibleWith operations : List _, dataClasses : List PrivDataClass, recipients necessaryFields : List String`: a declared purpose; `necessaryFields` is the `RequiredData(p)` set the minimization criterion consults.
- `PrivConsent` — `structure PrivConsent where ident subject purposeId : String, dataScope : List PrivDataClass, recipients : List String, granularity : PrivConsentGranularity, specific, informed, freelyGiven, unambiguous : Bool, state : PrivConsentState, effectiveAt, expiry : Nat`; `PrivConsent.validAt (c) (now : Nat) : Bool` requires all four quality flags, the granted state, and the window; `PrivConsent.covers (c) (purposeId : String) (dc : PrivDataClass) (recipient : String) : Bool` checks scope coverage.
- `PrivLegalBasis` — `inductive PrivLegalBasis | consent | contractNecessity | legalObligation | vitalInterests | publicTask | legitimateInterests`: the six grounds; the bases remain distinct and an operation must declare which one authorizes it.
- `PrivBasisEvidence` — `structure PrivBasisEvidence where contractRef obligationRef taskRef : Option String, vitalEvidence balancingEvidence : Bool`: the per-basis declared support; evidence for one ground never substitutes for another.
- `privBasisValid (st : PrivStore) (basis : PrivLegalBasis) (p : PrivPurpose) (ev : PrivBasisEvidence) (consentOk : Bool) : Bool` — each ground is valid under its own declared support: consent requires covering valid consent, contract necessity a declared contract covering the purpose, legal obligation a declared unfulfilled obligation reference, vital interests vital-interest evidence, public task a declared task authorization, legitimate interests balancing-test evidence.
- `privMinimized (p : PrivPurpose) (fields : List String) : Bool` — data minimization (design.md 6.1): the operation's field footprint must lie within the purpose's necessary-fields set (`CollectedData(p) ⊆ RequiredData(p)`).
- `PrivOperation` — `structure PrivOperation where ident actor dataId recipient : String, action : PrivOpKind, basis : PrivLegalBasis, purpose : Option PrivPurpose, fields : List String, basisEvidence : PrivBasisEvidence`: the governed operation record.
- `PrivAuthVerdict` — `inductive PrivAuthVerdict | allowed | deniedUnspecifiedPurpose | deniedUnknownData | deniedPurposeIncompatible | deniedOvercollection | deniedConsent | deniedNoContract | deniedNoObligation | deniedNoVitalEvidence | deniedNoTaskAuthorization | deniedNoBalancingEvidence | deniedRetentionExpired | deniedRecipient`: an explicit reason for every denial; each basis carries its own denial reason.
- `privAuthorize (st : PrivStore) (op : PrivOperation) : PrivAuthVerdict` — the authorization decision function: purpose declared and compatible, field footprint minimized, declared basis valid under its own support, object within retention, recipient authorized; consent-based processing additionally requires a valid covering consent.
- `PrivVerdict` — `inductive PrivVerdict | provenPurposeLimited | provenDataMinimized | provenConsentValid | provenConsentWithdrawn | provenRetentionCompliant | provenDeletionComplete | provenLineageComplete | provenRecipientCompliant | provenPrivacyPreserving | provenDifferentialPrivacy | provenPrivacyRefinement | conditionalPrivacyProof | boundedPrivacyProof | confirmedPrivacyViolation | potentialPrivacyViolation | partialPrivacyVerification | unknown | unsupported | invalidPrivacyModel | invalidPolicy | resourceExhausted | dependencyInvalid`: the top-level certificate-facing status language of design.md 20.4.
- `privVerdictOfAuth (v : PrivAuthVerdict) : PrivVerdict` — lifts an authorization verdict: allowed is purpose-limited evidence, every check-confirmed denial is a confirmed privacy violation, and unknown-governance data stays unknown; no denial is ever lifted to a proven status.
- `privCheckContract (k : PrivContract) (st : PrivStore) (ops : List PrivOperation) : PrivContractVerdict` — a component satisfies its privacy contract only when every governed operation stays within the permitted scope.

## Algorithm

`privAuthorize` is O(objects + consents + contracts + obligations + retentions + recipients): the purpose must be declared and compatible, the field footprint must be within the purpose's necessary-fields set, the declared legal basis must be valid under that basis's own support (consulting the store's contracts, obligations, and task authorizations for the non-consent grounds), the object must be within retention, and the recipient must be authorized. Consent validity checks the quality flags, state, and effective-at/expiry window. Request verification checks identity, deadline, and subject registry membership; erasure filters the governed store. Contract checking scans O(operations) membership against the declared contract purpose, action set, data classes, and recipients.

## Invariants

1. Expired consent is always rejected at the window level (`privConsentWindow_expired`) and at the record level (`privConsent_expired_rejected`); withdrawn consent is always rejected (`privConsent_withdrawn_rejected`) and never returns to granted.
2. An operation carrying no purpose reference is denied (`privAuthorize_noPurpose`); a consent-basis operation without a valid covering consent is denied.
3. The authorization decision is a deterministic total function of the store and operation (`privAuthorize_deterministic`); request verification is deterministic (`privRequestVerified_deterministic`).
4. Erasure removes the object from the governed store (example-checked on the sample store).
5. The governing rule: information is not collected, processed, retained, derived, disclosed, or reused outside its authorized scope - enforced as the conjunction checked by `privAuthorize` and the contract check `privCheckContract` (example-checked on the sample store: the compatible service purpose passes and the incompatible marketing purpose is denied).
6. Each legal basis is validated under its own declared support and no other: contract necessity requires a covering contract, legal obligation a declared unfulfilled obligation, vital interests vital-interest evidence, public task a declared task authorization, legitimate interests balancing-test evidence; each ground's denial names its own missing support, and its presence authorizes even without consent (example-checked, PO-033-008).
7. Data minimization: an operation referencing a field outside the purpose's necessary-fields set is denied as overcollection with the explicit reason (`deniedOvercollection`); the same request restricted to the necessary fields is authorized (example-checked, PO-033-006).

## Integration Points

Depends on: L0.Basic. Depended on by: root module (L0.lean).

Cross-module API: `privAuthorize (st : PrivStore) (op : PrivOperation) : PrivAuthVerdict`, `privBasisValid (st : PrivStore) (basis : PrivLegalBasis) (p : PrivPurpose) (ev : PrivBasisEvidence) (consentOk : Bool) : Bool`, `privMinimized (p : PrivPurpose) (fields : List String) : Bool`, `privCheckContract (k : PrivContract) (st : PrivStore) (ops : List PrivOperation) : PrivContractVerdict`, `privHandleRequest (st : PrivStore) (req : PrivSubjectRequest) : PrivRequestStatus × PrivStore`, `privErase (st : PrivStore) (dataId : String) : PrivStore`, `privVerdictOfAuth (v : PrivAuthVerdict) : PrivVerdict`, `privReidRisk (p : PrivPseudonymization) : PrivReidRisk`.

## Known Limitations

- Retention is enforced against the store clock; no asynchronous deletion jobs or downstream-copy propagation are executed, they are tracked as obligations.
- Re-identification risk is classified relative to the declared threat model; no statistical quantification is performed.
- Legal frameworks are referenced as string fields; jurisdiction-specific rule sets are not encoded.
- Per-basis support is declared evidence data (contract references, obligation references, task authorizations, evidence flags), not an assessment of real-world lawfulness (spec 7.6).
- Differential and statistical privacy (spec 12, PO-033-015), automated decision-making and profiling (spec 13, PO-033-016), distributed privacy preservation (spec 16, PO-033-017), and privacy refinement (spec 18.3) are not modeled at 0.1. The `PrivVerdict` language carries the spec 20.4 statuses; current checks produce the purpose-limitation and confirmed-violation statuses through `privVerdictOfAuth`, and the remaining statuses are produced only when a corresponding check justifies them.
