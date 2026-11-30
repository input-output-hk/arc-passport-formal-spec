{-# OPTIONS --safe --without-K #-}

open import Conformance.FullAccountTypes
open import Midnight.ContractDSL.SymbolicSigning using (Ownership)
import Conformance.FullAccountSignatureBinding as SignatureBinding

module Passport.TransactionSafetyProperties (P : Primitives) (address : Value)
  (ownership : SignatureBinding.Key P → Ownership) where

open import Conformance.FullAccountGrantScope P
open import Data.List.Relation.Unary.All using (All)
open import Data.Product.Base using (_,_)
import Passport.AccountSecurity P address ownership as Security
open import Passport.GrantSpending P
open Histories address
open import Passport.AccountOccurrence P address
open import Passport.TransactionSafety P address ownership
import Passport.TransactionSafetyProof P address ownership as Proof

-- The theorem identifies the committed local call's sole signed request. It
-- does not address ledger adoption. If the old and rolled device entries differ,
-- the same credentials cannot authorise another call at that account address
-- from the resulting state.
-- For a grant, IntendedOpening provides the stored policy's opening, and
-- ScopeAgreement relates it to the presented object and, for a pinned caller,
-- the caller opening. HistoryAgreement covers prior spends in the history;
-- SpendAgreement covers this call. The cap bounds their combined total for this
-- issuance. Under pair-specific request binding, a later spend of the same
-- issuance uses a different symbolic token, even for a zero-amount withdrawal.
transaction-safety : ∀ {s t} (h : Runs.History s) (event : CommittedOccurrence s t)
  (policy : IntendedPolicy) → WithdrawalCall event → HistoryAgreement h →
  IntendedOpening h event policy → ScopeAgreement h event policy → SpendAgreement h event policy →
  TransactionSafety h event policy
transaction-safety = Proof.transaction-safety

-- Use the contract and signing projections of the same pre-call joint history.
-- Commitment alone does not establish token availability, which is a premise here.
-- Every honest signing in that history with the same key and digest must agree on
-- the whole request. Under those premises, an approved honest signing issued the
-- request or the key was attacker-controlled in the pre-call state.
safe-request-provenance : ∀ {s t knowledge} {event : CommittedOccurrence s t} {policy}
  (joint : Security.Histories.History (s , knowledge))
  (safe : TransactionSafety (Security.Histories.contractHistory joint) event policy) →
  All (Security.Symbolic.Signatures.Available knowledge)
    (Security.requiredTokens s (CommittedOccurrence.environment event) (CommittedOccurrence.call event)) →
  Security.AgreesIn (λ r → r) joint (TransactionSafety.request safe) →
  Security.RequestProvenance (λ r → r) joint (TransactionSafety.request safe)
safe-request-provenance = Proof.safe-request-provenance
