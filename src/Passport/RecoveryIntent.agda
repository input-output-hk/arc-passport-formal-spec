{-# OPTIONS --safe --without-K #-}

open import Conformance.FullAccountTypes using (Primitives; Value)
import Conformance.FullAccountSignatureBinding as SignatureBinding
open import Midnight.ContractDSL.SymbolicSigning using (Ownership; honest)

module Passport.RecoveryIntent (P : Primitives) (address : Value)
  (ownership : SignatureBinding.Key P → Ownership) where

open import Data.List.Base using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_)

open import Conformance.FullAccountTypes using (jubjub)
open import Passport.AccountOccurrence P address using (CommittedOccurrence; occurrenceContext; occurrenceArguments)
open import Passport.AccountSecurity P address ownership using (module Binding; module Submitted; module Symbolic;
  SignedRequest; submission)
open import Passport.RecoverySubmission P address ownership using (CheckedSubmission)

module Signing = Symbolic.Signatures

record Intent : Set where
  constructor recover
  field account currentRecoveryKey successorDeviceKey replacementRecoveryKey : Value
        postEpoch authorizationNonce : ℕ
        upperTimeBound : Value

record SignerInputs : Set where
  constructor inputs
  field recoveryCommitment successorCommitment grindNonce : Value

complete : Intent → SignerInputs → Binding.RecoveryChallenge
complete i a = Binding.recoveryChallenge account currentRecoveryKey recoveryCommitment successorDeviceKey
  successorCommitment replacementRecoveryKey postEpoch authorizationNonce upperTimeBound grindNonce
  where open Intent i; open SignerInputs a

intentOf : Binding.RecoveryChallenge → Intent
intentOf c = recover account recoveryKey successorKey nextRecoveryKey epoch nonce nowBound
  where open Binding.RecoveryChallenge c

inputsOf : Binding.RecoveryChallenge → SignerInputs
inputsOf c = inputs recoveryCommitment successorCommitment grindNonce
  where open Binding.RecoveryChallenge c

data Role : Set where
  recoveryAuthority successorDevice : Role

roleKey : Role → Intent → Binding.Key
roleKey recoveryAuthority i = Binding.signingKey jubjub (Intent.currentRecoveryKey i)
roleKey successorDevice i = Binding.signingKey jubjub (Intent.successorDeviceKey i)

signedRequest : Role → Binding.RecoveryChallenge → SignedRequest
signedRequest role c = roleKey role (intentOf c) , Binding.recoveryRequest c

acceptedChallenge : ∀ {s t} (event : CommittedOccurrence s t) → CheckedSubmission event → Binding.RecoveryChallenge
acceptedChallenge event checked = submission (occurrenceContext event) (occurrenceArguments event)
  recoveryKey storedEpoch storedNonce
  where open Submitted (CheckedSubmission.guards checked)

-- Newest entry first. Permission is tagged with a role even when the two public keys coincide.
data Entry : Set where
  consent : Role → Intent → Entry
  signed : Role → Binding.RecoveryChallenge → Entry

priorEntries : ∀ {entry : Entry} {entries} → entry ∈ entries → List Entry
priorEntries {entries = _ ∷ rest} (here _) = rest
priorEntries (there position) = priorEntries position

module Exact (role : Role) (c : Binding.RecoveryChallenge) where
  private
    k = roleKey role (intentOf c)
    r = Binding.recoveryRequest c
  approve = Signing.approve k r
  sign = Signing.honestSign k r
  afterApproval = Signing.apply approve
  afterSigning : Signing.State → Signing.State
  afterSigning s = Signing.apply sign (afterApproval s)

  record Issuance (s : Signing.State) : Set where
    field steps : Signing.Trace s (afterSigning s)
          exactSign : Signing.Occurs sign (afterApproval s) steps

data Ceremony : List Entry → Signing.State → Set where
  begin : Ceremony [] Signing.initial
  approveIntent : ∀ {entries s} → Ceremony entries s → (role : Role) (i : Intent) →
    Ceremony (consent role i ∷ entries) s
  signCompletion : ∀ {entries s} → Ceremony entries s → (role : Role) (i : Intent) (a : SignerInputs) →
    consent role i ∈ entries → ownership (roleKey role i) ≡ honest →
    Ceremony (signed role (complete i a) ∷ entries) (Exact.afterSigning role (complete i a) s)
