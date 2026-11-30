{-# OPTIONS --safe --without-K #-}

open import Conformance.FullAccountTypes
open import Midnight.ContractDSL.SymbolicSigning using (Ownership)
import Conformance.FullAccountSignatureBinding as SignatureBinding

-- Local committed withdrawals only, not ledger adoption. For devices, distinct
-- old and rolled entries exclude immediate reuse, not reuse after intervening calls.
-- Grant scope requires an intended policy opening and agreement with the presented
-- object and caller openings. The cap includes this withdrawal if spent openings agree
-- for both the prior history and this call. Under relevant request binding, later spends
-- in the same issuance use different symbolic tokens, even when the amount is zero.
-- Provenance requires token availability and exact-request agreement in the same joint history.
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

transaction-safety : ∀ {s t} (h : Runs.History s) (event : CommittedOccurrence s t)
  (policy : IntendedPolicy) → WithdrawalCall event → HistoryAgreement h →
  IntendedOpening h event policy → ScopeAgreement h event policy → SpendAgreement h event policy →
  TransactionSafety h event policy
transaction-safety = Proof.transaction-safety

safe-request-provenance : ∀ {s t knowledge} {event : CommittedOccurrence s t} {policy}
  (joint : Security.Histories.History (s , knowledge))
  (safe : TransactionSafety (Security.Histories.contractHistory joint) event policy) →
  All (Security.Symbolic.Signatures.Available knowledge)
    (Security.requiredTokens s (CommittedOccurrence.environment event) (CommittedOccurrence.call event)) →
  Security.AgreesIn (λ r → r) joint (TransactionSafety.request safe) →
  Security.RequestProvenance (λ r → r) joint (TransactionSafety.request safe)
safe-request-provenance = Proof.safe-request-provenance
