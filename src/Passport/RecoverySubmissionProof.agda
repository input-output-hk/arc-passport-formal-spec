{-# OPTIONS --safe --without-K #-}

open import Conformance.FullAccountTypes using (Primitives; Value)
import Conformance.FullAccountSignatureBinding as SignatureBinding
open import Midnight.ContractDSL.SymbolicSigning using (Ownership)

module Passport.RecoverySubmissionProof (P : Primitives) (address : Value)
  (ownership : SignatureBinding.Key P → Ownership) where

open import Data.List.Base using (List; []; _∷_; map)
import Data.List.Relation.Unary.All as All
import Data.List.Relation.Unary.All.Properties as AllFacts
open import Data.Maybe.Base using (just; maybe′)
open import Data.Nat.Base using (_+_; _≤_)
open import Data.Nat.Properties using (+-monoˡ-≤; ≤-trans)
open import Data.Product.Base using (Σ; _,_; uncurry′)
open import Function.Base using (id)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (ε; _◅_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; subst; sym; trans)

open import Conformance.FullAccountExecution using (Run)
open import Conformance.FullAccountLayouts using (module SubmitArguments)
import Conformance.FullAccountRecoverySecurityProperties P as RecoveryFacts
import Conformance.FullAccountSignatureBindingProperties P as BindingFacts
open import Conformance.FullAccountTypes using (blockTime; jubjub; nat; number; tuple)
import Passport.AccountDispatchProof P as Dispatch
open import Passport.AccountOccurrence P address
open import Passport.AccountSecurity P address ownership hiding (occurrence)
import Passport.AccountSecurity P address ownership as Security
import Passport.AccountSecurityProof P address ownership as SecurityProof
open import Passport.RecoverySubmission P address ownership
open Symbolic.Signatures using (Available)

private
  submission-dispatch : ∀ {s t} (event : CommittedOccurrence s t) →
    Resolved event Runtime.submitRecovery →
    let open CommittedOccurrence event in Dispatched Runtime.submitRecovery environment call s answer t effects
  submission-dispatch event resolved = dispatched resolved
    (Dispatch.execution-at address environment call executed resolved)
    where open CommittedOccurrence event

  checks-from : ∀ {s t} (event : CommittedOccurrence s t) →
    (let open CommittedOccurrence event in Dispatched Runtime.submitRecovery environment call s answer t effects) →
    Recovery.Submission.Evidence (occurrenceContext event) (occurrenceArguments event) s t → CheckedSubmission event
  checks-from event selected guards = record
    { resolved = Dispatched.resolved selected
    ; guards = guards
    ; actualRequests = trans (SecurityProof.dispatched-requests Runtime.submitRecovery environment call selected)
        (SecurityProof.submission-request-computation ctx xs guards)
    ; encodesDigest = encodes G.recoveryKey All.∷ encodes A.successorKey All.∷ All.[] }
    where
    open CommittedOccurrence event
    ctx = occurrenceContext event
    xs = occurrenceArguments event
    module A = SubmitArguments xs
    module G = Submitted guards
    challenge = submission ctx xs G.recoveryKey G.storedEpoch G.storedNonce
    encodes : ∀ pk → Binding.encode (Binding.signingKey jubjub pk) (Binding.recoveryRequest challenge) ≡ just G.digest
    encodes pk = BindingFacts.recovery-message challenge pk (Run.execution G.domainHash) (Run.execution G.challengeHash)

committed-submission : ∀ {s t} (event : CommittedOccurrence s t) →
  Resolved event Runtime.submitRecovery → CheckedSubmission event
committed-submission event resolved = checks-from event selected (RecoveryFacts.submit-evidence
  (occurrenceContext event) (occurrenceArguments event) (Dispatched.executed selected))
  where selected = submission-dispatch event resolved

private
  signer-origins : ∀ {s knowledge} (h : Histories.History (s , knowledge))
    {requests : List SignedRequest} {digest : Value} →
    All.All (λ r → Encodes r digest) requests →
    All.All (λ r → Available knowledge (uncurry′ Symbolic.token r)) requests →
    All.All (λ r → AgreesIn id h r → RequestProvenance id h r) requests
  signer-origins h All.[] All.[] = All.[]
  signer-origins h {requests = (_ , _) ∷ _} {digest} (encoded All.∷ encodings) (available All.∷ availables) =
    (λ agreed → BindingFacts.request-provenance ownership id encoded (Histories.signingHistory h)
      (agreed digest encoded) available) All.∷ signer-origins h encodings availables

  exact-requests : ∀ {s t knowledge} (h : Histories.History (s , knowledge))
    (event : CommittedOccurrence s t) (checked : CheckedSubmission event) →
    All.All (Available knowledge) (requiredTokens s (CommittedOccurrence.environment event)
      (CommittedOccurrence.call event)) → ExactRequests h checked
  exact-requests {knowledge = knowledge} h event checked available =
    signer-origins h C.encodesDigest
      (AllFacts.map⁻ (subst (All.All (Available knowledge))
        (cong (map (uncurry′ Symbolic.token)) C.actualRequests) available))
    where module C = CheckedSubmission checked

joint-submission : ∀ {s t knowledge} (h : Histories.History (s , knowledge))
  (event : CommittedOccurrence s t) → Resolved event Runtime.submitRecovery →
  All.All (Available knowledge) (requiredTokens s (CommittedOccurrence.environment event)
    (CommittedOccurrence.call event)) → JointSubmission h event
joint-submission h event resolved available = record
  { checked = checked ; exactRequests = exact-requests h event checked available }
  where checked = committed-submission event resolved

private
  origin-shape : ∀ {start end} {trace : Histories.Trace start end} → PendingSubmissionIn trace → Security.Occurrence
  origin-shape origin = record
    { submissionContext = occurrenceContext event
    ; submissionArguments = occurrenceArguments event
    ; submittedFrom = before
    ; installedAt = installed
    ; installation = CheckedSubmission.guards checked }
    where open PendingSubmissionIn origin

  prepend : ∀ {start middle end} (step : Histories.Step start middle) {rest : Histories.Trace middle end} →
    PendingSubmissionIn rest → PendingSubmissionIn (step ◅ rest)
  prepend step origin = record
    { before = before ; installed = installed ; knowledge = knowledge
    ; prefix = step ◅ prefix ; event = event ; suffix = suffix
    ; checked = checked ; available = available ; retained = retained
    ; splits = cong (step ◅_) splits }
    where open PendingSubmissionIn origin

  -- This follows the selected occurrence through the projection, taking the
  -- token witness from the original invocation rather than looking it up later.
  lift-origin : ∀ {start end} (trace : Histories.Trace start end)
    (origin : SubmittedIn (Histories.contractTrace trace)) →
    Σ (PendingSubmissionIn trace) λ joint → origin-shape joint ≡ Security.occurrence origin
  lift-origin ε ()
  lift-origin (step@(Histories.signing _) ◅ rest) origin with lift-origin rest origin
  ... | joint , same = prepend step joint , same
  lift-origin (Histories.invocation env call _ available executed ◅ rest)
    (submitted .env .call answer effects .executed resolved guards retained) = record
      { before = _ ; installed = _ ; knowledge = _ ; prefix = ε ; event = event ; suffix = rest
      ; checked = checks-from event (submission-dispatch event resolved) guards
      ; available = available ; splits = refl ; retained = retained } , refl
    where event = occurrence env call answer effects executed
  lift-origin (step@(Histories.invocation _ _ _ _ _) ◅ rest) (later _ origin) with lift-origin rest origin
  ... | joint , same = prepend step joint , same

  successor-of : Security.Occurrence → Value
  successor-of o = Submitted.successor (Occurrence.installation o)

  next-key-of : Security.Occurrence → Value
  next-key-of o = SubmitArguments.nextRecoveryKey (Occurrence.submissionArguments o)

  deadline-of : Security.Occurrence → Value
  deadline-of o = nat (number (SubmitArguments.nowBound (Occurrence.submissionArguments o)) +
    number (Submitted.vetoWindow (Occurrence.installation o)))

finalisation-enacts-joint-submission : ∀ {s t knowledge} (h : Histories.History (s , knowledge))
  (event : CommittedOccurrence s t) → Resolved event Runtime.finaliseRecovery → FinalisesJointSubmission h event
finalisation-enacts-joint-submission {s} h event resolved = link (lift-origin (Histories.History.execution h) E.origin)
  where
  open CommittedOccurrence event
  ctx = occurrenceContext event
  certificate = SecurityProof.finalisation-enacts-occurrence environment call (Histories.contractHistory h)
    resolved executed
  module E = EnactsOccurrence certificate
  module F = Recovery.Finalisation.Evidence E.finalisation

  link : (Σ (PendingSubmissionIn (Histories.History.execution h)) λ joint →
    origin-shape joint ≡ Security.occurrence E.origin) → FinalisesJointSubmission h event
  link (origin , same) = record
    { origin = origin
    ; replacesDevices = subst (λ entry → Recovery.Stores _ "devices" (tuple (entry ∷ [])))
        (trans E.sameSuccessor (sym (cong successor-of same))) F.replacesDevices
    ; installsRecoveryKey = subst (Recovery.Stores _ "recovery_pk")
        (trans E.sameRecoveryKey (sym (cong next-key-of same))) F.installsRecoveryKey
    ; windowElapsed = elapsed
    ; submissionWindowElapsed = ≤-trans (+-monoˡ-≤ (number G.vetoWindow) G.notPast) elapsed
    ; noFreshTokens = cong (λ selected → map (uncurry′ Symbolic.token)
        (maybe′ (λ e → entrypointRequests e ctx (occurrenceArguments event) s) [] selected)) resolved
    ; exactOrigin = exact-requests (preSubmission h origin) O.event O.checked O.available }
    where
    module O = PendingSubmissionIn origin
    module G = Submitted (CheckedSubmission.guards O.checked)
    elapsed : number (SubmitArguments.nowBound (occurrenceArguments O.event)) +
      number G.vetoWindow ≤ blockTime ctx
    elapsed = subst (_≤ blockTime ctx)
      (cong number (trans E.sameDeadline (sym (cong deadline-of same)))) F.windowElapsed
