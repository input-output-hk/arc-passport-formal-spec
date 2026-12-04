{-# OPTIONS --safe --without-K #-}

open import Conformance.FullAccountTypes using (Primitives; Value)
import Conformance.FullAccountSignatureBinding as SignatureBinding
open import Midnight.ContractDSL.SymbolicSigning using (Ownership; honest)

-- Consent covers the account, all three keys, next epoch, current nonce and upper
-- time bound. Completing that intent adds only two commitments and a grind nonce.
-- A role's consent is a trusted ceremony input, not a consequence of verification.
-- Native use still needs an honest signer that enforces this policy and evidence
-- that an accepted Schnorr signature under an uncompromised key came from such
-- an issuance on the same request, accounting for effective-challenge equivalence.
module Passport.RecoveryIntentProperties (P : Primitives) (address : Value)
  (ownership : SignatureBinding.Key P → Ownership) where

open import Data.List.Base using ([]; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Product.Base using (_×_)
open import Relation.Binary.PropositionalEquality using (_≡_)

open import Passport.AccountOccurrence P address using (CommittedOccurrence)
open import Passport.AccountSecurity P address ownership using (signedRequests)
open import Passport.RecoveryIntent P address ownership
import Passport.RecoveryIntentProof P address ownership as Proof
open import Passport.RecoverySubmission P address ownership using (CheckedSubmission)

accepted-requests : ∀ {s t} (event : CommittedOccurrence s t) (checked : CheckedSubmission event) →
  let open CommittedOccurrence event; c = acceptedChallenge event checked in
  signedRequests s environment call ≡ signedRequest recoveryAuthority c ∷ signedRequest successorDevice c ∷ []
accepted-requests = Proof.accepted-requests

accepted-intent-permits-signing : ∀ {s t entries knowledge} (event : CommittedOccurrence s t)
  (checked : CheckedSubmission event) (role : Role) → let c = acceptedChallenge event checked; i = intentOf c in
  Ceremony entries knowledge → consent role i ∈ entries → ownership (roleKey role i) ≡ honest →
  Ceremony (signed role c ∷ entries) (Exact.afterSigning role c knowledge) × Exact.Issuance role c knowledge
accepted-intent-permits-signing = Proof.accepted-intent-permits-signing

-- Inspect the past of this particular signing, not the ceremony's final list of approvals.
prior-intent-at-signing : ∀ {entries knowledge role c} → Ceremony entries knowledge →
  (at : signed role c ∈ entries) → consent role (intentOf c) ∈ priorEntries at
prior-intent-at-signing = Proof.prior-intent-at-signing

signing-trace : ∀ {entries knowledge} → Ceremony entries knowledge → Signing.Trace Signing.initial knowledge
signing-trace = Proof.signing-trace
