# Privacy

## Abstract

The privacy governance layer (design.md L0-FOUNDATION-033): data subjects and personal-data classification, provenance and lineage, the purpose taxonomy with compatibility checks, consent records with scope, granularity, state, and validity windows, recipients and authorized purposes, governed operations, retention windows, the authorization decision function enforcing purpose limitation, valid consent, retention, and recipient authorization, data-subject request verification and handling with erasure, pseudonymization and re-identification risk, obligations, and privacy contracts with a sample governed store. Inputs are the explicit store, consent, retention, and operation records; outputs are deterministic authorization verdicts, request statuses, and contract checks.

## Formal Definitions

- `PrivSubject`, `PrivDataClass`, `PrivLineage`, `PrivProvenance`, `privLineageReaches`, `PrivDataObject`
- `PrivOpKind`, `PrivPurposeKind`, `PrivPurpose`, `privPurposeCompatible`
- `PrivConsentState`, `PrivConsentGranularity`, `PrivConsent`, `PrivConsent.inWindow`, `PrivConsent.validAt`, `PrivConsent.covers`, `PrivConsent.withdraw`, `privConsentWindow_expired`, `privConsent_expired_rejected`, `privConsent_withdrawn_rejected`
- `PrivRecipientRole`, `PrivRecipient`, `privRecipientAuthorized`, `PrivOperation`
- `PrivExpiryAction`, `PrivRetention`, `PrivRetention.expiredAt`, `privWithinRetention`
- `PrivStore`, `PrivAuthVerdict`, `PrivAuthVerdict.isAllowed`, `privAuthorize`, `privAuthorize_deterministic`, `privAuthorize_noPurpose`
- `PrivRequestKind`, `PrivRequestStatus`, `PrivSubjectRequest`, `privRequestVerified`, `privRequestVerified_deterministic`, `privEraseSubject`, `privHandleRequest`, `privErase`
- `PrivReidRisk`, `PrivPseudonymization`, `privReidRisk`, `PrivReidRisk.isHigh`
- `PrivObligationKind`, `PrivObligation`, `PrivObligation.overdueAt`, `PrivObligation.fulfill`, `privOverdueObligations`
- `PrivContract`, `PrivContractVerdict`, `privOpInContract`, `privCheckContract`, `privSampleStore`, `privSamplePurpose`, `privSampleMarketingPurpose`, `privSampleOp`

## Algorithm

`privAuthorize` is O(objects + consents + retentions + recipients): the purpose must be declared and compatible, a consent of the object's subject must cover the purpose, data class, and recipient and be valid at the store clock, the object must be within retention, and the recipient must be authorized. Consent validity checks the state and the effective-at/expiry window. Request verification checks identity, deadline, and subject registry membership; erasure filters the governed store. Contract checking scans O(operations) membership against the declared contract purpose, action set, data classes, and recipients.

## Invariants

1. Expired consent is always rejected at the window level (`privConsentWindow_expired`) and at the record level (`privConsent_expired_rejected`); withdrawn consent is always rejected (`privConsent_withdrawn_rejected`).
2. An operation carrying no purpose reference is denied (`privAuthorize_noPurpose`).
3. The authorization decision is a deterministic total function of the store and operation (`privAuthorize_deterministic`); request verification is deterministic (`privRequestVerified_deterministic`).
4. Erasure removes the object from the governed store (example-checked on the sample store).
5. The governing rule: information is not collected, processed, retained, derived, disclosed, or reused outside its authorized scope - enforced as the conjunction checked by `privAuthorize` and the contract check `privCheckContract` (example-checked on the sample store: the compatible service purpose passes and the incompatible marketing purpose is denied).

## Integration Points

Depends on: L0.Basic. Depended on by: root module.

## Known Limitations

- Retention is enforced against the store clock; no asynchronous deletion jobs or downstream-copy propagation are executed, they are tracked as obligations.
- Re-identification risk is classified relative to the declared threat model; no statistical quantification is performed.
- Legal frameworks are referenced as string fields; jurisdiction-specific rule sets are not encoded.
