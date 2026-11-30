{-# OPTIONS --safe --without-K #-}

open import Conformance.FullAccountTypes
open import Midnight.ContractDSL.SymbolicSigning using (Ownership)
import Conformance.FullAccountSignatureBinding as SignatureBinding

-- Withdrawal safety predicates; theorem: TransactionSafetyProperties.
module Passport.TransactionSafety (P : Primitives) (address : Value)
  (ownership : SignatureBinding.Key P → Ownership) where

open import Conformance.FullAccountBody P
open import Conformance.FullAccountCrypto P using (Auth)
import Conformance.FullAccountDeviceSecurity P as Device
open import Conformance.FullAccountGrant P
import Conformance.FullAccountGrantScope P as Scope
open import Conformance.FullAccountGrantSecurity P
open import Data.Bool.Base using (false)
open import Data.Empty using (⊥)
open import Data.List.Base using ([]; _∷_)
open import Data.Maybe.Base using (Maybe; just)
open import Data.Nat.Base using (_+_; _≤_)
open import Data.Product.Base using (Σ; _×_)
import Passport.AccountSecurity P address ownership as Security
open import Passport.AccountLifecycle P
open import Passport.AccountOccurrence P address
open import Passport.GrantEffects P using (issuanceOf)
import Passport.GrantReplay P address as Replay
open import Passport.GrantSpending P
open Histories address
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Nullary using (¬_)

module Binding = SignatureBinding P

withdrawalEntry : Maybe Runtime.Entrypoint → Set
withdrawalEntry (just (Runtime.device _ op)) = Withdrawal op
withdrawalEntry (just (Runtime.grant _ op)) = Withdrawal op
withdrawalEntry _ = ⊥

WithdrawalCall : ∀ {s t} → CommittedOccurrence s t → Set
WithdrawalCall event = withdrawalEntry (Runtime.resolve (RuntimeCall.request (CommittedOccurrence.call event)))

-- HistoricalCap adds this withdrawal to the matching issuance's historical
-- total without using the call's presented spentPrev as the prior total.
HistoricalCap : ∀ {s c op ctx ga xs} → Runs.History s → GrantCallEvidence c op ctx ga xs s → Set
HistoricalCap {op = op} {xs = xs} h evidence = Σ Episode λ ep →
  findEpisode (GrantCallEvidence.identifier evidence) (Book.current (historyBook h)) ≡ just ep ×
  issuanceOf (GrantCallEvidence.identifier evidence) (GrantCallEvidence.grantRecord evidence) ≡
    Episode.issuanceIdentity ep ×
  total ep + amountOf op xs ≤ Episode.capValue ep

ConsumedCredentials : ∀ {c op ctx xs s v t} → Device.DeviceCall c op ctx xs s v t → Set
ConsumedCredentials {c} {op} {ctx} {xs} {t = t} evidence =
  equal (Device.Authorisation.current (Device.DeviceCall.authorised evidence))
    (Device.DeviceCall.rolledEntry evidence) ≡ false →
  ∀ {ctx′ a digest next after} → self ctx′ ≡ self ctx → a ≡ Runtime.deviceAuth c op xs →
  ¬ Device.Authorisation c ctx′ a digest t next after

module _ {s t} (h : Runs.History s) (event : CommittedOccurrence s t)
  (policy : Scope.IntendedPolicy) where
  private
    ctx = occurrenceContext event
    xs = occurrenceArguments event
    env = CommittedOccurrence.environment event
    call = CommittedOccurrence.call event
    answer = CommittedOccurrence.answer event

  -- The opening premises apply only to the actual resolved grant call.
  IntendedOpening : Set
  IntendedOpening = ∀ c op → Resolved event (Runtime.grant c op) →
    Scope.IntendedGrant c ctx (Runtime.parseGrantAuth c op xs) s policy

  ScopeAgreement : Set
  ScopeAgreement = ∀ c op → Resolved event (Runtime.grant c op) →
    Scope.RelevantOpeningsAgree op ctx (Runtime.parseGrantAuth c op xs) (Runtime.grantArguments xs) policy

  SpendAgreement : Set
  SpendAgreement = ∀ c op → Resolved event (Runtime.grant c op) →
    CallAgreement (Runtime.grant c op) ctx xs s (historyBook h)

  data SafeWithdrawal : Security.SignedRequest → Set where
    deviceWithdrawal : ∀ c op → Withdrawal op → Resolved event (Runtime.device c op) →
      (evidence : Device.DeviceCall c op ctx xs s answer t) →
      (checked : Binding.Verified c (Runtime.deviceAuth c op xs) (Device.DeviceCall.challengeValue evidence)) →
      Security.Encodes (Security.calledRequest evidence) (Binding.signedDigest checked) →
      ConsumedCredentials evidence → SafeWithdrawal (Security.calledRequest evidence)
    grantWithdrawal : ∀ c op → (withdrawal : Withdrawal op) → (resolved : Resolved event (Runtime.grant c op)) →
      (final : GrantFinalState c op ctx (Runtime.parseGrantAuth c op xs) (Runtime.grantArguments xs) s t) →
      (checked : Binding.Verified c (authorisation (Runtime.parseGrantAuth c op xs))
        (GrantCallEvidence.challengeValue (GrantFinalState.callEvidence final))) →
      Security.Encodes (Security.grantedRequest (GrantFinalState.callEvidence final)) (Binding.signedDigest checked) →
      Scope.SemanticScope op ctx (Runtime.parseGrantAuth c op xs) (Runtime.grantArguments xs) policy →
      HistoricalCap h (GrantFinalState.callEvidence final) →
      Replay.HistoricalTokenExclusion ownership
        (record { curve = c ; operation = op ; event = event ; resolved = resolved ; finalState = final }) →
      SafeWithdrawal (Security.grantedRequest (GrantFinalState.callEvidence final))

  record TransactionSafety : Set where
    field request : Security.SignedRequest
          classified : SafeWithdrawal request
          actualRequest : Security.signedRequests s env call ≡ request ∷ []
