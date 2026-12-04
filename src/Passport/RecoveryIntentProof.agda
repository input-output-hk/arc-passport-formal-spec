{-# OPTIONS --safe --without-K #-}

open import Conformance.FullAccountTypes using (Primitives; Value)
import Conformance.FullAccountSignatureBinding as SignatureBinding
open import Midnight.ContractDSL.SymbolicSigning using (Ownership; honest)

module Passport.RecoveryIntentProof (P : Primitives) (address : Value)
  (ownership : SignatureBinding.Key P → Ownership) where

open import Data.List.Base using ([]; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (ε; _◅_; _◅◅_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Passport.AccountOccurrence P address using (CommittedOccurrence)
open import Passport.AccountSecurity P address ownership using (module Binding; signedRequests)
open import Passport.RecoveryIntent P address ownership
open import Passport.RecoverySubmission P address ownership using (CheckedSubmission)

accepted-requests : ∀ {s t} (event : CommittedOccurrence s t) (checked : CheckedSubmission event) →
  let open CommittedOccurrence event; c = acceptedChallenge event checked in
  signedRequests s environment call ≡ signedRequest recoveryAuthority c ∷ signedRequest successorDevice c ∷ []
accepted-requests event checked = CheckedSubmission.actualRequests checked

private
  issue : ∀ (role : Role) (c : Binding.RecoveryChallenge) (s : Signing.State) →
    ownership (roleKey role (intentOf c)) ≡ honest → Exact.Issuance role c s
  issue role c s honestKey = record
    { steps = approval ◅ Signing.transition X.sign permitted refl ◅ ε
    ; exactSign = Signing.later approval (Signing.now permitted refl ε) }
    where
    module X = Exact role c
    approval : Signing.Transition s (X.afterApproval s)
    approval = Signing.transition X.approve (Signing.honestApproval honestKey) refl
    permitted : Signing.Permitted (X.afterApproval s) X.sign
    permitted = Signing.approvedSigning honestKey (here refl)

accepted-intent-permits-signing : ∀ {s t entries knowledge} (event : CommittedOccurrence s t)
  (checked : CheckedSubmission event) (role : Role) → let c = acceptedChallenge event checked; i = intentOf c in
  Ceremony entries knowledge → consent role i ∈ entries → ownership (roleKey role i) ≡ honest →
  Ceremony (signed role c ∷ entries) (Exact.afterSigning role c knowledge) × Exact.Issuance role c knowledge
accepted-intent-permits-signing event checked role prefix prior honestKey =
  signCompletion prefix role (intentOf c) (inputsOf c) prior honestKey , issue role c _ honestKey
  where c = acceptedChallenge event checked

prior-intent-at-signing : ∀ {entries knowledge role c} → Ceremony entries knowledge →
  (at : signed role c ∈ entries) → consent role (intentOf c) ∈ priorEntries at
prior-intent-at-signing begin ()
prior-intent-at-signing (approveIntent prefix role i) (here ())
prior-intent-at-signing (approveIntent prefix role i) (there at) = prior-intent-at-signing prefix at
prior-intent-at-signing (signCompletion prefix role i a prior h) (here refl) = prior
prior-intent-at-signing (signCompletion prefix role i a prior h) (there at) = prior-intent-at-signing prefix at

signing-trace : ∀ {entries knowledge} → Ceremony entries knowledge → Signing.Trace Signing.initial knowledge
signing-trace begin = ε
signing-trace (approveIntent prefix role i) = signing-trace prefix
signing-trace (signCompletion {s = s} prefix role i a prior h) =
  signing-trace prefix ◅◅ X.Issuance.steps (issue role (complete i a) s h)
  where module X = Exact role (complete i a)
