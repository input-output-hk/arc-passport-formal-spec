{-# OPTIONS --safe --without-K #-}

open import Conformance.FullAccountTypes using (Primitives; Value)
import Conformance.FullAccountSignatureBinding as SignatureBinding
open import Midnight.ContractDSL.SymbolicSigning using (Ownership)

module Passport.RecoverySubmission (P : Primitives) (address : Value)
  (ownership : SignatureBinding.Key P → Ownership) where

open import Data.List.Base using ([]; _∷_)
open import Data.List.Relation.Unary.All using (All)
open import Data.Nat.Base using (_+_; _≤_)
open import Data.Product.Base using (_,_)
open import Function.Base using (id)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (_◅_; _◅◅_)
open import Relation.Binary.PropositionalEquality using (_≡_)

open import Conformance.FullAccountLayouts using (module SubmitArguments)
open import Conformance.FullAccountTypes using (State; blockTime; nat; number; tuple)
import Passport.Account as Account
open import Passport.AccountOccurrence P address
open import Passport.AccountRecoveryOccurrence P address using (Retained)
open import Passport.AccountSecurity P address ownership
  using (module Histories; module Recovery; module Submitted; module Symbolic;
    AgreesIn; Encodes; RequestProvenance; requiredTokens; signedRequests; submittedRequests)
open Symbolic.Signatures using (Available)

record CheckedSubmission {before after} (event : CommittedOccurrence before after) : Set where
  open CommittedOccurrence event
  field resolved : Resolved event Runtime.submitRecovery
        guards : Recovery.Submission.Evidence (occurrenceContext event) (occurrenceArguments event) before after
        actualRequests : signedRequests before environment call ≡ submittedRequests guards
        encodesDigest : All (λ r → Encodes r (Submitted.digest guards)) (submittedRequests guards)

-- Agreement is needed only for requests actually issued in this prefix, not
-- for all possible messages. Control is tested at submission, not finalisation.
ExactRequests : ∀ {before knowledge after} {event : CommittedOccurrence before after} →
  Histories.History (before , knowledge) → CheckedSubmission event → Set
ExactRequests prefix checked =
  All (λ r → AgreesIn id prefix r → RequestProvenance id prefix r) requests
  where requests = submittedRequests (CheckedSubmission.guards checked)

record JointSubmission {before knowledge after} (prefix : Histories.History (before , knowledge))
    (event : CommittedOccurrence before after) : Set where
  field checked : CheckedSubmission event
        exactRequests : ExactRequests prefix checked

-- The joint split identifies the invocation beyond its contract projection:
-- signing steps may precede or follow it, but only the former count as origin.
record PendingSubmissionIn {start end} (trace : Histories.Trace start end) : Set where
  field before installed : State
        knowledge : Symbolic.Signatures.State
        prefix : Histories.Trace start (before , knowledge)
        event : CommittedOccurrence before installed
        suffix : Histories.Trace (installed , knowledge) end
  open CommittedOccurrence event
  field checked : CheckedSubmission event
        available : All (Available knowledge) (requiredTokens before environment call)
        splits : trace ≡ prefix ◅◅
          (Histories.invocation environment call (Account.committed answer effects) available executed ◅ suffix)
        retained : Retained (Histories.contractTrace suffix)

preSubmission : ∀ {end} (h : Histories.History end) →
  (origin : PendingSubmissionIn (Histories.History.execution h)) →
  Histories.History (PendingSubmissionIn.before origin , PendingSubmissionIn.knowledge origin)
preSubmission h origin = let open Histories.History h in
  Histories.rooted deploymentEnvironment deployment deploymentOutcome initial initialized
    (PendingSubmissionIn.prefix origin)

record FinalisesJointSubmission {before knowledge after} (h : Histories.History (before , knowledge))
    (event : CommittedOccurrence before after) : Set where
  field origin : PendingSubmissionIn (Histories.History.execution h)
  open PendingSubmissionIn origin using (checked)
  open CheckedSubmission checked using (guards)
  open Submitted guards using (successor; vetoWindow)
  open SubmitArguments (occurrenceArguments (PendingSubmissionIn.event origin)) using (nextRecoveryKey; nowBound)
  field replacesDevices : Recovery.Stores after "devices" (tuple (successor ∷ []))
        installsRecoveryKey : Recovery.Stores after "recovery_pk" nextRecoveryKey
        windowElapsed : number nowBound + number vetoWindow ≤ blockTime (occurrenceContext event)
        submissionWindowElapsed : blockTime (occurrenceContext (PendingSubmissionIn.event origin)) +
          number vetoWindow ≤ blockTime (occurrenceContext event)
        noFreshTokens : requiredTokens before (CommittedOccurrence.environment event) (CommittedOccurrence.call event) ≡ []
        exactOrigin : ExactRequests (preSubmission h origin) checked
