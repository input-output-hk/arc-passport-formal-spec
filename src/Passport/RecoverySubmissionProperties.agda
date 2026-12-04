{-# OPTIONS --safe --without-K #-}

open import Conformance.FullAccountTypes using (Primitives; Value)
import Conformance.FullAccountSignatureBinding as SignatureBinding
open import Midnight.ContractDSL.SymbolicSigning using (Ownership)

-- Local runtime success, not ledger adoption. The two signers cover one
-- recovery request, including the account, keys, signed state and time bound.
-- Exact-request provenance is conditional on symbolic token availability and
-- agreement with requests honestly signed before submission. Neither is a
-- fact about the concrete signature scheme or guardian consent.
module Passport.RecoverySubmissionProperties (P : Primitives) (address : Value)
  (ownership : SignatureBinding.Key P → Ownership) where

open import Data.List.Relation.Unary.All using (All)
open import Data.Product.Base using (_,_)

open import Passport.AccountOccurrence P address using (CommittedOccurrence; Resolved; module Runtime)
open import Passport.AccountSecurity P address ownership using (module Histories; module Symbolic; requiredTokens)
open import Passport.RecoverySubmission P address ownership
  using (CheckedSubmission; JointSubmission; FinalisesJointSubmission)
import Passport.RecoverySubmissionProof P address ownership as Proof
open Symbolic.Signatures using (Available)

committed-submission : ∀ {s t} (event : CommittedOccurrence s t) →
  Resolved event Runtime.submitRecovery → CheckedSubmission event
committed-submission = Proof.committed-submission

-- The invocation supplies availability; the proof needs no later steps.
joint-submission : ∀ {s t knowledge} (h : Histories.History (s , knowledge))
  (event : CommittedOccurrence s t) → Resolved event Runtime.submitRecovery →
  All (Available knowledge) (requiredTokens s (CommittedOccurrence.environment event)
    (CommittedOccurrence.call event)) → JointSubmission h event
joint-submission = Proof.joint-submission

-- The occurrence that installed the enacted record belongs to this same
-- joint trace. Its request provenance uses the prefix strictly before it;
-- neither signatures nor compromise after submission can supply that proof.
finalisation-enacts-joint-submission : ∀ {s t knowledge} (h : Histories.History (s , knowledge))
  (event : CommittedOccurrence s t) → Resolved event Runtime.finaliseRecovery → FinalisesJointSubmission h event
finalisation-enacts-joint-submission = Proof.finalisation-enacts-joint-submission
