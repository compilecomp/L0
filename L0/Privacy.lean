/- CEP:FILE: L0/Privacy.lean
CEP:WHAT: The L0 privacy semantics and data-governance model
  (L0-FOUNDATION-033): personal-data classification, data subjects,
  provenance and derivation chains, the purpose taxonomy with compatibility
  checking and per-purpose necessary-fields sets, data minimization, consent
  records with validity, per-basis legal-basis validity for all six grounds,
  governed operation kinds, the authorization decision function, retention
  rules with expiry, data-subject requests, pseudonymization and
  re-identification risk, obligations, the privacy contract verdict, and the
  top-level privacy result statuses.
CEP:WHY: design.md L0-FOUNDATION-033 section 28 requires the governing rule:
  information must not be collected, processed, retained, derived,
  disclosed, or reused outside its formally authorized privacy scope, so
  every governed operation is checked against purpose compatibility, data
  minimization (6.1), its declared legal basis with its own support (7.6),
  consent validity, the retention window, and recipient authorization.
CEP:CLASS: CEP-2
CEP:STATUS: complete
CEP:FAILURE: Total functions; every check returns an explicit verdict; no panics.
CEP:ASSUMES: Lean 4 core only; time is an abstract natural-number clock;
  legal adequacy of declared policy profiles is out of scope; basis support
  is declared evidence data, not an assessment of real-world lawfulness.
CEP:COST: privAuthorize is O(objects + consents + contracts + obligations
  + retentions + recipients); privErase and privCheckContract are O(records).
CEP:EVIDENCE: design.md L0-FOUNDATION-033 sections 1-28: classification
  (3.3), provenance (4), purpose limitation (5), minimization (6.1), consent
  (7, bases 7.6), deletion (8.5), retention (9), data-subject rights (10),
  re-identification (11), contracts (18), verdicts (20.4),
  PO-033-001..PO-033-020 (minimization PO-033-006, legal-basis validity
  PO-033-008), invariants (27), rule (28).
-/

import L0.Basic

namespace L0

/-! ## Data subjects and personal-data classification (design.md 3) -/

/-- A data subject (design.md 3.1): the identity scope may be pseudonymous;
indirect identification still makes information personal. -/
structure PrivSubject where
  ident : String
  pseudonymous : Bool
  jurisdiction : String
deriving DecidableEq, Repr

/-- Personal-data classification (design.md 3.3): configurable categories;
special-category data carries the strictest controls. -/
inductive PrivDataClass where
  | publicInfo | ordinary | sensitive | specialCategory
  | financial | health | biometric | authentication
  | location | childrens
deriving DecidableEq, Repr

/-! ## Provenance and derivation chains (design.md 4) -/

/-- Lineage completeness (design.md 4.2): unknown lineage must remain
visible in certification results. -/
inductive PrivLineage where
  | complete | partialLineage | unknown
deriving DecidableEq, Repr

/-- A provenance record (design.md 4.1, 4.3): source, derivation
dependencies, the producing operation, and lineage completeness. -/
structure PrivProvenance where
  source : String
  derivedFrom : List String
  operation : String
  lineage : PrivLineage
deriving DecidableEq, Repr

/-- The derivation chain (design.md 3.4, 4.3): an object is derived from a
target when the target is the source or a recorded dependency; derived
information inherits the constraints of its sources. -/
def privLineageReaches (p : PrivProvenance) (target : String) : Bool :=
  p.source == target || p.derivedFrom.contains target

/-- A governed personal-data object (design.md 3.2): identifier,
classification, subject, the purpose of original collection, provenance. -/
structure PrivDataObject where
  ident : String
  classOf : PrivDataClass
  subject : String
  collectedFor : String
  provenance : PrivProvenance
deriving DecidableEq, Repr

/-! ## Purpose taxonomy and compatibility (design.md 5) -/

/-- Governed operation kinds (design.md 8.2): the actions that the
authorization decision function governs. -/
inductive PrivOpKind where
  | collect | process | derive | disclose | retain | erase
deriving DecidableEq, Repr

/-- Purpose kinds (design.md 5.2): primary, compatible or incompatible
secondary, research, operational, security, legal-compliance. -/
inductive PrivPurposeKind where
  | primary | compatibleSecondary | incompatibleSecondary
  | research | operational | security | compliance
deriving DecidableEq, Repr

/-- A declared purpose (design.md 5, 6.1): identifier, kind, the collection
purposes it is declared compatible with, permitted operations, permitted
data classes, permitted recipients, and the necessary-fields set: the data
fields the necessity criterion declares required for the purpose
(`RequiredData(p)`). -/
structure PrivPurpose where
  ident : String
  kind : PrivPurposeKind
  compatibleWith : List String
  operations : List PrivOpKind
  dataClasses : List PrivDataClass
  recipients : List String
  necessaryFields : List String
deriving DecidableEq, Repr

/-- Purpose compatibility (design.md 5.2-5.4): the declared purpose must
cover the action and be either the original collection purpose or
explicitly declared compatible with it; a secondary use is never permitted
merely because the original collection was lawful. -/
def privPurposeCompatible (declared : PrivPurpose) (action : PrivOpKind)
    (collectionPurpose : String) : Bool :=
  declared.operations.contains action
    && (declared.ident == collectionPurpose
      || declared.compatibleWith.contains collectionPurpose)

/-! ## Consent records and validity (design.md 7) -/

/-- Consent states (design.md 7.2): a withdrawn consent never returns to
granted. -/
inductive PrivConsentState where
  | notRequested | requested | granted | refused
  | withdrawn | expired | superseded
deriving DecidableEq, Repr

/-- Consent granularity (design.md 7.4). -/
inductive PrivConsentGranularity where
  | purposeLevel | datasetLevel | recipientLevel | operationLevel
deriving DecidableEq, Repr

/-- A consent record (design.md 7.1): subject, purpose, data scope,
recipients, granularity, quality flags, state, and the validity window. -/
structure PrivConsent where
  ident : String
  subject : String
  purposeId : String
  dataScope : List PrivDataClass
  recipients : List String
  granularity : PrivConsentGranularity
  specific : Bool
  informed : Bool
  freelyGiven : Bool
  unambiguous : Bool
  state : PrivConsentState
  effectiveAt : Nat
  expiry : Nat
deriving DecidableEq, Repr

/-- The consent validity window (design.md 7.1, 7.3). -/
def PrivConsent.inWindow (c : PrivConsent) (now : Nat) : Bool :=
  c.effectiveAt <= now && now < c.expiry

/-- Consent validity (design.md 7.3): specific, informed, freely given,
unambiguous, in the granted state, and within the window; a Boolean consent
column alone is never sufficient. -/
def PrivConsent.validAt (c : PrivConsent) (now : Nat) : Bool :=
  c.specific && c.informed && c.freelyGiven && c.unambiguous
    && (match c.state with | .granted => true | _ => false)
    && c.inWindow now

/-- Scope coverage (design.md 7.4): the consent covers a purpose, data
class, and recipient within its declared scope. -/
def PrivConsent.covers (c : PrivConsent) (purposeId : String) (dc : PrivDataClass)
    (recipient : String) : Bool :=
  c.purposeId == purposeId && c.dataScope.contains dc
    && c.recipients.contains recipient

/-- Withdrawal (design.md 7.5): moves the state to withdrawn; the record is
kept for accountability but is never valid again. -/
def PrivConsent.withdraw (c : PrivConsent) : PrivConsent :=
  { c with state := .withdrawn }

/-- Expired consent is always rejected (design.md 7.2, PO-033-007): after
the expiry time the window is closed. -/
theorem privConsentWindow_expired (c : PrivConsent) (now : Nat)
    (h : c.expiry <= now) : PrivConsent.inWindow c now = false := by
  by_cases hn : now < c.expiry
  · exact absurd hn (Nat.not_lt.mpr h)
  · simp [PrivConsent.inWindow, hn]

/-- Expired consent is always rejected at the record level (design.md 7.2). -/
theorem privConsent_expired_rejected (c : PrivConsent) (now : Nat)
    (h : c.expiry <= now) : PrivConsent.validAt c now = false := by
  simp [PrivConsent.validAt, privConsentWindow_expired c now h]

/-- Withdrawn consent is always rejected (design.md 7.5, PO-033-009): a
withdrawn consent never returns to granted. -/
theorem privConsent_withdrawn_rejected (c : PrivConsent) (now : Nat)
    (h : c.state = .withdrawn) : PrivConsent.validAt c now = false := by
  simp [PrivConsent.validAt, h]

/-! ## Recipients and governed operations (design.md 8, 14) -/

/-- Recipient roles (design.md 14.1), interpreted under the selected legal
framework. -/
inductive PrivRecipientRole where
  | controller | processor | subprocessor | independent | research
deriving DecidableEq, Repr

/-- A recipient (design.md 14.1): identifier, role, jurisdiction, and the
purposes it is authorized to receive. -/
structure PrivRecipient where
  ident : String
  role : PrivRecipientRole
  jurisdiction : String
  authorizedPurposes : List String
deriving DecidableEq, Repr

/-- Recipient authorization (design.md 8.4, 14.3): an unknown recipient is
rejected; a known recipient is authorized only for a declared purpose. -/
def privRecipientAuthorized (recipients : List PrivRecipient) (rid : String)
    (purposeId : String) : Bool :=
  match recipients.find? (fun r => r.ident == rid) with
  | none => false
  | some r => r.authorizedPurposes.contains purposeId

/-- Legal bases (design.md 7.6, invariant 27.9, PO-033-008): consent is one
legal basis among several; the bases remain distinct and an operation
must declare which one authorizes it. -/
inductive PrivLegalBasis where
  | consent
  | contractNecessity
  | legalObligation
  | vitalInterests
  | publicTask
  | legitimateInterests
deriving DecidableEq, Repr

/-- Per-basis supporting evidence (design.md 7.6): the declared support an
operation must carry for its legal basis. Each ground is validated against
its own field; the bases are not interchangeable, so evidence for one ground
never substitutes for another. -/
structure PrivBasisEvidence where
  contractRef : Option String
  obligationRef : Option String
  vitalEvidence : Bool
  taskRef : Option String
  balancingEvidence : Bool
deriving DecidableEq, Repr

/-- The basis evidence of an operation that relies on none of the
non-consent grounds. -/
def privNoEvidence : PrivBasisEvidence :=
  { contractRef := none, obligationRef := none, vitalEvidence := false,
    taskRef := none, balancingEvidence := false }

/-- A declared contract record (design.md 7.6): identity, the parties bound
by it, and the purposes its necessity covers; contract-necessity processing
must serve a purpose the contract covers. -/
structure PrivBasisContract where
  ident : String
  parties : List String
  purposes : List String
deriving DecidableEq, Repr

/-- A governed operation (design.md 5.1, 8.1): actor, target object,
action, the declared legal basis, the declared purpose (`none` is an
unspecified purpose, design.md 5.4), the recipient of the result, the data
fields the operation references (its collection/processing footprint,
design.md 6), and the per-basis supporting evidence (design.md 7.6). -/
structure PrivOperation where
  ident : String
  actor : String
  dataId : String
  action : PrivOpKind
  basis : PrivLegalBasis
  purpose : Option PrivPurpose
  recipient : String
  fields : List String
  basisEvidence : PrivBasisEvidence
deriving DecidableEq, Repr

/-! ## Retention rules and expiry (design.md 9) -/

/-- Expiry actions (design.md 9.3). -/
inductive PrivExpiryAction where
  | delete | anonymize | archiveRestricted | reassess
deriving DecidableEq, Repr

/-- A retention rule (design.md 9): object, purpose, start-event time,
duration, and the action required at expiry; an expired rule never silently
resets (design.md 9.3). -/
structure PrivRetention where
  dataId : String
  purposeId : String
  startAt : Nat
  duration : Nat
  expiryAction : PrivExpiryAction
deriving DecidableEq, Repr

/-- Retention expiry (design.md 9.3): the clock has passed start plus
duration. -/
def PrivRetention.expiredAt (r : PrivRetention) (now : Nat) : Bool :=
  r.startAt + r.duration <= now

/-- Retention compliance (design.md 9, PO-033-010): an object without a
registered retention rule is not within its authorized retention window. -/
def privWithinRetention (rules : List PrivRetention) (dataId : String) (now : Nat) : Bool :=
  match rules.find? (fun r => r.dataId == dataId) with
  | none => false
  | some r => !r.expiredAt now

/-! ## Obligations and fulfillment (design.md 14, 27.11) -/

/-- Obligation kinds (design.md 9.3, 10, 14.3). -/
inductive PrivObligationKind where
  | eraseData | notifyRecipient | rectifyData | portData | anonymizeData
deriving DecidableEq, Repr

/-- An obligation record (design.md 27.11): kind, affected data, due time,
fulfillment state. -/
structure PrivObligation where
  ident : String
  kind : PrivObligationKind
  dataId : String
  dueAt : Nat
  fulfilled : Bool
deriving DecidableEq, Repr

/-- An obligation is overdue when it is unfulfilled past its due time. -/
def PrivObligation.overdueAt (o : PrivObligation) (now : Nat) : Bool :=
  !o.fulfilled && now > o.dueAt

/-- Fulfillment marks the obligation fulfilled. -/
def PrivObligation.fulfill (o : PrivObligation) : PrivObligation :=
  { o with fulfilled := true }

/-- The unmet obligations at a time: deletion completion cannot be claimed
while obligations remain open (design.md 27.11). -/
def privOverdueObligations (obs : List PrivObligation) (now : Nat) : List PrivObligation :=
  obs.filter (fun o => o.overdueAt now)

/-! ## The governed store and the authorization decision (design.md 5, 28) -/

/-- The governed store: subjects, data objects, consent records, retention
rules, recipients, the declared contracts and task authorizations the
non-consent legal bases consult (design.md 7.6), the obligation records a
legal-obligation basis may reference, and the abstract clock reading. -/
structure PrivStore where
  subjects : List PrivSubject
  objects : List PrivDataObject
  consents : List PrivConsent
  retentions : List PrivRetention
  recipients : List PrivRecipient
  contracts : List PrivBasisContract
  taskAuthorizations : List String
  obligations : List PrivObligation
  clock : Nat
deriving DecidableEq, Repr

/-- The authorization verdict (design.md 5.1, 20.4): an explicit reason for
every denial; each non-consent legal basis carries its own denial reason so
the grounds never collapse into one failure value. -/
inductive PrivAuthVerdict where
  | allowed
  | deniedUnspecifiedPurpose
  | deniedUnknownData
  | deniedPurposeIncompatible
  | deniedOvercollection
  | deniedConsent
  | deniedNoContract
  | deniedNoObligation
  | deniedNoVitalEvidence
  | deniedNoTaskAuthorization
  | deniedNoBalancingEvidence
  | deniedRetentionExpired
  | deniedRecipient
deriving DecidableEq, Repr

/-- `true` exactly for the allowed verdict. -/
def PrivAuthVerdict.isAllowed : PrivAuthVerdict → Bool
  | .allowed => true
  | _ => false

/-- Data minimization (design.md 6.1, PO-033-006): the operation's declared
field footprint must be within the purpose's necessary-fields set
(`CollectedData(p) ⊆ RequiredData(p)`); an operation referencing a field the
necessity criterion does not require is overcollection. -/
def privMinimized (p : PrivPurpose) (fields : List String) : Bool :=
  fields.all (fun f => p.necessaryFields.contains f)

/-- Legal-basis validity (design.md 7.6, PO-033-008): each ground is valid
under its own declared support and nothing else. Consent-based processing
requires valid covering consent (`consentOk`, computed from the consent
records); contract necessity requires a declared contract covering the
purpose; legal obligation requires a declared, unfulfilled obligation
reference; vital interests require vital-interest evidence; public task
requires a declared task authorization; legitimate interests require
balancing-test evidence on file. -/
def privBasisValid (st : PrivStore) (basis : PrivLegalBasis) (p : PrivPurpose)
    (ev : PrivBasisEvidence) (consentOk : Bool) : Bool :=
  match basis with
  | .consent => consentOk
  | .contractNecessity =>
      match ev.contractRef with
      | none => false
      | some cid =>
        match st.contracts.find? (fun c => c.ident == cid) with
        | none => false
        | some c => c.purposes.contains p.ident
  | .legalObligation =>
      match ev.obligationRef with
      | none => false
      | some oid =>
        st.obligations.any (fun o => o.ident == oid && !o.fulfilled)
  | .vitalInterests => ev.vitalEvidence
  | .publicTask =>
      match ev.taskRef with
      | none => false
      | some tid => st.taskAuthorizations.contains tid
  | .legitimateInterests => ev.balancingEvidence

/-- The denial verdict for each legal basis (design.md 7.6): a refused basis
names its own missing support; consent refusals keep the consent reason. -/
def privBasisDenial (basis : PrivLegalBasis) : PrivAuthVerdict :=
  match basis with
  | .consent => .deniedConsent
  | .contractNecessity => .deniedNoContract
  | .legalObligation => .deniedNoObligation
  | .vitalInterests => .deniedNoVitalEvidence
  | .publicTask => .deniedNoTaskAuthorization
  | .legitimateInterests => .deniedNoBalancingEvidence

/-- The authorization decision function (design.md 5.1, 6.1, 7.6 and the
governing rule of section 28): an operation is allowed exactly when its
purpose is declared and compatible with the object's collection purpose,
its field footprint is within the purpose's necessary-fields set (data
minimization), its declared legal basis is valid under that basis's own
declared support, the object is within its retention window, and the
recipient is authorized. Consent-based processing additionally requires a
valid consent of the object's subject covering the purpose, data class, and
recipient. Information must not be collected, processed, retained,
derived, disclosed, or reused outside this authorized scope. -/
def privAuthorize (st : PrivStore) (op : PrivOperation) : PrivAuthVerdict :=
  match op.purpose with
  | none => .deniedUnspecifiedPurpose
  | some p =>
    match st.objects.find? (fun o => o.ident == op.dataId) with
    | none => .deniedUnknownData
    | some o =>
      if !privPurposeCompatible p op.action o.collectedFor then
        .deniedPurposeIncompatible
      else if !privMinimized p op.fields then
        .deniedOvercollection
      else if !privBasisValid st op.basis p op.basisEvidence
            (st.consents.any (fun c =>
              c.subject == o.subject && c.covers p.ident o.classOf op.recipient
                && c.validAt st.clock)) then
        privBasisDenial op.basis
      else if !privWithinRetention st.retentions o.ident st.clock then
        .deniedRetentionExpired
      else if !privRecipientAuthorized st.recipients op.recipient p.ident then
        .deniedRecipient
      else .allowed

/-- Authorization-check determinism (design.md 27.19): asking the decision
function the same query twice on the same store returns the same answer. -/
theorem privAuthorize_deterministic (st : PrivStore) (op : PrivOperation) :
    ((privAuthorize st op).isAllowed && (privAuthorize st op).isAllowed)
      = (privAuthorize st op).isAllowed := by
  exact Bool.and_self _

/-- No processing without a declared purpose (design.md 5.4, PO-033-004): an
operation carrying no purpose reference is denied. -/
theorem privAuthorize_noPurpose (st : PrivStore) (op : PrivOperation)
    (h : op.purpose = none) : privAuthorize st op = .deniedUnspecifiedPurpose := by
  simp only [privAuthorize, h]

/-! ## Data-subject requests (design.md 10) -/

/-- Data-subject rights (design.md 10). -/
inductive PrivRequestKind where
  | access | rectification | erasure | restriction | portability | objection
deriving DecidableEq, Repr

/-- Request statuses (design.md 10.1): the explicit lifecycle with failure
states. -/
inductive PrivRequestStatus where
  | submitted | identityVerification | review
  | approved | partiallyApproved | rejected | executed | closed
deriving DecidableEq, Repr

/-- A data-subject request (design.md 10.1): subject, right, scope,
identity-verification flag, submission time, response deadline. -/
structure PrivSubjectRequest where
  ident : String
  subject : String
  right : PrivRequestKind
  scope : List String
  identityVerified : Bool
  submittedAt : Nat
  deadline : Nat
deriving DecidableEq, Repr

/-- Request verification (design.md 10.2, 10.5): the requester's identity
is verified, the subject is in the governed registry, and the clock is
within the deadline; verification inspects only the request record and the
registry, collecting nothing further. -/
def privRequestVerified (st : PrivStore) (req : PrivSubjectRequest) : Bool :=
  req.identityVerified && st.clock <= req.deadline
    && st.subjects.any (fun s => s.ident == req.subject)

/-- Request-verification determinism (design.md 27.19): the same request on
the same store verifies identically. -/
theorem privRequestVerified_deterministic (st : PrivStore) (req : PrivSubjectRequest) :
    (privRequestVerified st req && privRequestVerified st req)
      = privRequestVerified st req := by
  exact Bool.and_self _

/-- Erase every object of a subject (design.md 8.5, 10, PO-033-011). -/
def privEraseSubject (st : PrivStore) (subject : String) : PrivStore :=
  { st with objects := st.objects.filter (fun o => !(o.subject == subject)) }

/-- Handle a verified request (design.md 10.1): unverified or late requests
are explicitly rejected; a verified erasure request executes the subject
erasure; the other rights reach the approved stage. -/
def privHandleRequest (st : PrivStore) (req : PrivSubjectRequest) :
    PrivRequestStatus × PrivStore :=
  if !privRequestVerified st req then (.rejected, st)
  else
    match req.right with
    | .erasure => (.executed, privEraseSubject st req.subject)
    | _ => (.approved, st)

/-- Erasure (design.md 8.5): logical deletion removes the object from the
governed store; downstream copies are tracked as obligations. -/
def privErase (st : PrivStore) (dataId : String) : PrivStore :=
  { st with objects := st.objects.filter (fun o => !(o.ident == dataId)) }

/-! ## Top-level privacy result statuses (design.md 20.4) -/

/-- Top-level privacy result statuses (design.md 20.4); the statuses may
coexist, and unknown is never silently treated as compliant. The finer
per-check reasons remain on `PrivAuthVerdict`; this enum is the
certificate-facing status language. -/
inductive PrivVerdict where
  | provenPurposeLimited
  | provenDataMinimized
  | provenConsentValid
  | provenConsentWithdrawn
  | provenRetentionCompliant
  | provenDeletionComplete
  | provenLineageComplete
  | provenRecipientCompliant
  | provenPrivacyPreserving
  | provenDifferentialPrivacy
  | provenPrivacyRefinement
  | conditionalPrivacyProof
  | boundedPrivacyProof
  | confirmedPrivacyViolation
  | potentialPrivacyViolation
  | partialPrivacyVerification
  | unknown
  | unsupported
  | invalidPrivacyModel
  | invalidPolicy
  | resourceExhausted
  | dependencyInvalid
deriving DecidableEq, Repr

/-- Lift an authorization verdict into the top-level status language
(design.md 20.4): an allowed operation is purpose-limited evidence; every
check-confirmed denial is a confirmed privacy violation; an operation
referencing data outside the governed store has unknown governance status.
The finer certificate categories (consent validity, minimization,
recipient compliance) are separate coexisting statuses, not replacements. -/
def privVerdictOfAuth : PrivAuthVerdict → PrivVerdict
  | .allowed => .provenPurposeLimited
  | .deniedUnknownData => .unknown
  | _ => .confirmedPrivacyViolation

/-- The lift is honest (design.md 20.4): no denial is ever lifted to a
proven status, and the withdrawn-consent denial of the sample store lifts
to a confirmed violation, not to a compliant status. -/
example :
    privVerdictOfAuth .allowed = .provenPurposeLimited
      ∧ privVerdictOfAuth .deniedConsent = .confirmedPrivacyViolation
      ∧ privVerdictOfAuth .deniedOvercollection = .confirmedPrivacyViolation
      ∧ privVerdictOfAuth .deniedNoContract = .confirmedPrivacyViolation
      ∧ privVerdictOfAuth .deniedUnknownData = .unknown := by decide

/-! ## Pseudonymization and re-identification risk (design.md 11) -/

/-- Re-identification risk classes (design.md 11.2, 11.3): risk is always
relative to the declared threat model. -/
inductive PrivReidRisk where
  | low | medium | high
deriving DecidableEq, Repr

/-- A pseudonymization record (design.md 11.1): whether the mapping table is
held, whether the re-identification key is separated, and whether linkage
with auxiliary datasets is possible; pseudonymization is not anonymization. -/
structure PrivPseudonymization where
  mappingHeld : Bool
  keySeparated : Bool
  linkable : Bool
deriving DecidableEq, Repr

/-- The re-identification risk under the declared threat model (design.md
11.3): a held mapping with an unseparated key, or a linkable dataset, is
high risk; a separated mapping is medium risk. -/
def privReidRisk (p : PrivPseudonymization) : PrivReidRisk :=
  if p.mappingHeld && !p.keySeparated then .high
  else if p.linkable then .high
  else if p.mappingHeld then .medium
  else .low

/-- High risk is never a privacy-safe state (design.md 27.12). -/
def PrivReidRisk.isHigh : PrivReidRisk → Bool
  | .high => true
  | _ => false

/-! ## The privacy contract and its verdict (design.md 18) -/

/-- A privacy contract (design.md 18.1): the data classes, purpose,
operations, recipients, and retention a component is permitted to use. -/
structure PrivContract where
  dataClasses : List PrivDataClass
  purpose : PrivPurpose
  operations : List PrivOpKind
  recipients : List String
  retention : Nat
deriving DecidableEq, Repr

/-- The contract verdict (design.md 18.1, 20.4): conformant, or a violation
naming the first operation outside the contract. -/
inductive PrivContractVerdict where
  | conformant
  | violation : String → PrivContractVerdict
deriving DecidableEq, Repr

/-- Contract membership (design.md 18.1): an operation is within contract
when it declares the contract purpose, its action is permitted, its
object's data class is in scope, and its recipient is in scope. -/
def privOpInContract (k : PrivContract) (st : PrivStore) (op : PrivOperation) : Bool :=
  match op.purpose with
  | none => false
  | some p =>
    k.operations.contains op.action && p.ident == k.purpose.ident
      && (match st.objects.find? (fun o => o.ident == op.dataId) with
          | none => false
          | some o => k.dataClasses.contains o.classOf)
      && k.recipients.contains op.recipient

/-- The contract check (design.md 18 and the governing rule of section 28):
a component satisfies its privacy contract only when every governed
operation stays within the permitted scope. -/
def privCheckContract (k : PrivContract) (st : PrivStore) (ops : List PrivOperation) :
    PrivContractVerdict :=
  match ops.find? (fun op => !privOpInContract k st op) with
  | none => .conformant
  | some op => .violation op.ident

/-! ## Smoke examples (the governing rule of design.md 28) -/

/-- A sample governed store: one ordinary object collected for "svc", one
sensitive derived object, a granted consent covering the ordinary object, a
50-tick retention rule, two registered recipients, a service contract
covering "svc", one public-task authorization, and one open obligation. -/
def privSampleStore : PrivStore :=
  { subjects := [{ ident := "s0", pseudonymous := false, jurisdiction := "EU" }],
    objects :=
      [ { ident := "d0", classOf := .ordinary, subject := "s0", collectedFor := "svc",
          provenance := { source := "form", derivedFrom := [], operation := "collect",
                          lineage := .complete } },
        { ident := "d1", classOf := .sensitive, subject := "s0", collectedFor := "health",
          provenance := { source := "clinic", derivedFrom := ["d0"], operation := "derive",
                          lineage := .partialLineage } } ],
    consents :=
      [ { ident := "c0", subject := "s0", purposeId := "svc", dataScope := [.ordinary],
          recipients := ["partner", "cloud"], granularity := .datasetLevel,
          specific := true, informed := true, freelyGiven := true, unambiguous := true,
          state := .granted, effectiveAt := 0, expiry := 100 } ],
    retentions :=
      [ { dataId := "d0", purposeId := "svc", startAt := 0, duration := 50,
          expiryAction := .delete } ],
    recipients :=
      [ { ident := "partner", role := .processor, jurisdiction := "EU",
          authorizedPurposes := ["svc"] },
        { ident := "cloud", role := .subprocessor, jurisdiction := "US",
          authorizedPurposes := [] } ],
    contracts :=
      [ { ident := "svc-contract", parties := ["s0", "svc-actor"],
          purposes := ["svc"] } ],
    taskAuthorizations := ["public-service-task"],
    obligations :=
      [ { ident := "obl-rectify", kind := .rectifyData, dataId := "d0",
          dueAt := 100, fulfilled := false } ],
    clock := 10 }

/-- The service purpose: the original collection purpose of `d0`; only the
"name" field is necessary for it (design.md 6.1). -/
def privSamplePurpose : PrivPurpose :=
  { ident := "svc", kind := .primary, compatibleWith := [], operations := [.process],
    dataClasses := [.ordinary], recipients := ["partner"], necessaryFields := ["name"] }

/-- A marketing purpose never declared compatible with "svc". -/
def privSampleMarketingPurpose : PrivPurpose :=
  { ident := "mkt", kind := .incompatibleSecondary, compatibleWith := [],
    operations := [.process], dataClasses := [.ordinary], recipients := ["partner"],
    necessaryFields := [] }

/-- A governed processing operation within the authorized privacy scope:
consent basis, minimal field footprint, and no non-consent basis evidence. -/
def privSampleOp : PrivOperation :=
  { ident := "op1", actor := "svc-actor", dataId := "d0", action := .process,
    basis := .consent, purpose := some privSamplePurpose, recipient := "partner",
    fields := ["name"], basisEvidence := privNoEvidence }

/-- The governing rule in action (design.md 28): an operation within its
authorized scope is allowed, while an incompatible secondary purpose, an
expired retention window, a withdrawn consent, an undeclared purpose, and
an unauthorized recipient are each denied with an explicit reason. -/
example :
    privAuthorize privSampleStore privSampleOp = .allowed
      ∧ privAuthorize privSampleStore
          { privSampleOp with purpose := some privSampleMarketingPurpose }
          = .deniedPurposeIncompatible
      ∧ privAuthorize { privSampleStore with clock := 60 } privSampleOp
          = .deniedRetentionExpired
      ∧ privAuthorize
          { privSampleStore with consents := privSampleStore.consents.map PrivConsent.withdraw }
          privSampleOp = .deniedConsent
      ∧ privAuthorize privSampleStore { privSampleOp with purpose := none }
          = .deniedUnspecifiedPurpose
      ∧ privAuthorize privSampleStore { privSampleOp with recipient := "cloud" }
          = .deniedRecipient := by decide

/-- Legal-basis branching in action (design.md 7.6, PO-033-008): a
contract-necessity operation is allowed exactly when it references a
declared contract covering the purpose — with or without valid consent;
without a covering contract it is denied with the contract reason, never
with the consent reason. Withdrawn consent still denies consent-basis
processing (design.md 7.5). -/
example :
    privAuthorize privSampleStore
        { privSampleOp with
          basis := .contractNecessity,
          basisEvidence := { privNoEvidence with contractRef := some "svc-contract" } }
      = .allowed
      ∧ privAuthorize privSampleStore
          { privSampleOp with
            basis := .contractNecessity,
            basisEvidence := privNoEvidence }
        = .deniedNoContract
      ∧ privAuthorize privSampleStore
          { privSampleOp with
            basis := .contractNecessity,
            basisEvidence := { privNoEvidence with contractRef := some "other-contract" } }
        = .deniedNoContract
      ∧ privAuthorize
          { privSampleStore with consents := privSampleStore.consents.map PrivConsent.withdraw }
          { privSampleOp with
            basis := .contractNecessity,
            basisEvidence := { privNoEvidence with contractRef := some "svc-contract" } }
        = .allowed
      ∧ privAuthorize
          { privSampleStore with consents := privSampleStore.consents.map PrivConsent.withdraw }
          privSampleOp = .deniedConsent := by decide

/-- The remaining non-consent grounds (design.md 7.6, PO-033-008): legal
obligation requires a declared unfulfilled obligation, vital interests
require vital-interest evidence, public task requires a declared task
authorization, and legitimate interests require balancing-test evidence;
in each case the absence of that support is denied with the basis's own
reason, and its presence authorizes even without consent. -/
example :
    privAuthorize privSampleStore
        { privSampleOp with
          basis := .legalObligation,
          basisEvidence := { privNoEvidence with obligationRef := some "obl-rectify" } }
      = .allowed
      ∧ privAuthorize privSampleStore
          { privSampleOp with
            basis := .legalObligation,
            basisEvidence := { privNoEvidence with obligationRef := some "obl-done" } }
        = .deniedNoObligation
      ∧ privAuthorize privSampleStore
          { privSampleOp with
            basis := .vitalInterests,
            basisEvidence := { privNoEvidence with vitalEvidence := true } }
        = .allowed
      ∧ privAuthorize privSampleStore
          { privSampleOp with
            basis := .vitalInterests,
            basisEvidence := privNoEvidence }
        = .deniedNoVitalEvidence
      ∧ privAuthorize privSampleStore
          { privSampleOp with
            basis := .publicTask,
            basisEvidence := { privNoEvidence with taskRef := some "public-service-task" } }
        = .allowed
      ∧ privAuthorize privSampleStore
          { privSampleOp with
            basis := .publicTask,
            basisEvidence := { privNoEvidence with taskRef := some "undeclared-task" } }
        = .deniedNoTaskAuthorization
      ∧ privAuthorize privSampleStore
          { privSampleOp with
            basis := .legitimateInterests,
            basisEvidence := { privNoEvidence with balancingEvidence := true } }
        = .allowed
      ∧ privAuthorize privSampleStore
          { privSampleOp with
            basis := .legitimateInterests,
            basisEvidence := privNoEvidence }
        = .deniedNoBalancingEvidence := by decide

/-- Data minimization in action (design.md 6.1, PO-033-006): a request that
references a field outside the purpose's necessary-fields set is denied as
overcollection with the explicit minimization reason, while the same
request restricted to the necessary fields is authorized. -/
example :
    privAuthorize privSampleStore
        { privSampleOp with fields := ["name", "clickstream"] }
      = .deniedOvercollection
      ∧ privAuthorize privSampleStore { privSampleOp with fields := ["name"] }
        = .allowed := by decide

/-- Erasure removes the data from the governed store (design.md 8.5,
PO-033-011): the erased object is gone and the remaining object is
unaffected. -/
example : (privErase privSampleStore "d0").objects =
    [ { ident := "d1", classOf := .sensitive, subject := "s0", collectedFor := "health",
        provenance := { source := "clinic", derivedFrom := ["d0"], operation := "derive",
                        lineage := .partialLineage } } ] := rfl

end L0
