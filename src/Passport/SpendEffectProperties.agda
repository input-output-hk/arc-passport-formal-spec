{-# OPTIONS --safe --without-K #-}

open import Conformance.FullAccountLayouts using (module CoinFields)
open import Conformance.FullAccountTypes
import Conformance.FullAccountSignatureBinding as SignatureBinding
open import Midnight.ContractDSL.SymbolicSigning using (Ownership)

-- Local committed effects, not finalized ledger settlement. Fees have no
-- source Effect constructor, and native fees are outside this theorem.
module Passport.SpendEffectProperties (P : Primitives) (address : Value)
  (ownership : SignatureBinding.Key P → Ownership) where

open import Data.Bool.Base using (false)
open import Data.List.Base using ([]; _∷_)
open import Data.List.Relation.Unary.Any using (Any)
open import Data.Nat.Base using (_+_)
open import Data.Product.Base using (Σ; _×_)
open import Data.Sum.Base using (_⊎_)
open import Passport.AccountOccurrence P address
open import Passport.SpendEffect
open import Passport.SpendEffectEvidence P address ownership public
import Passport.SpendEffectProof P address ownership as Proof
open import Passport.TransactionSafety P address ownership using (WithdrawalCall)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Relation.Nullary using (¬_)

-- Retains the complete ordered movement journal, including deposits, the
-- shielded payment, optional receipt by this contract, and optional change.
local-journal : ∀ {s t} (event : CommittedOccurrence s t) → LocalJournal event
local-journal = Proof.local-journal

-- The consumed coin supplies the input value; the signed selector is not the coin.
shielded-value-conserved : ∀ {ctx isUser recipient amount input es}
  (payment : ShieldedPayment ctx isUser recipient amount input es) →
  number (CoinFields.value (ShieldedPayment.paymentCoin payment)) +
    declaredChangeValue (ShieldedPayment.change payment) ≡ number (CoinFields.value input)
shielded-value-conserved = Proof.shielded-value-conserved

-- Outgoing is gross movement: a shielded call can consume an input and pay this
-- contract itself. A separate receipt in the same journal records that case.
receipt-or-outgoing : ∀ {s t} (event : CommittedOccurrence s t) →
  Outgoing event ⊎ ReceiptJournal (occurrenceContext event) (journal event)
receipt-or-outgoing = Proof.receipt-or-outgoing

-- A creation addressed outside this contract cannot be deposit or change.
foreign-creation-implies-outgoing : ∀ {s t} {event : CommittedOccurrence s t} →
  Any (ForeignCreation (occurrenceContext event)) (journal event) → Outgoing event
foreign-creation-implies-outgoing {event = event} = Proof.foreign-creation-implies-outgoing {event = event}

-- The premise inspects only effects. The conclusion recovers WithdrawalCall
-- and identifies the verified request whose operands account for the movement.
outgoing-coverage : ∀ {s t} {event : CommittedOccurrence s t} → Outgoing event → OutgoingCoverage event
outgoing-coverage = Proof.outgoing-coverage

foreign-creation-coverage : ∀ {s t} {event : CommittedOccurrence s t} →
  Any (ForeignCreation (occurrenceContext event)) (journal event) → OutgoingCoverage event
foreign-creation-coverage = Proof.foreign-creation-coverage

-- An accepted shielded deposit is a creation, but has no withdrawal authority.
shielded-deposit-not-withdrawal : ∀ {s t} {event : CommittedOccurrence s t} →
  Resolved event Runtime.depositPrivate →
  (Σ Value λ cm → journal event ≡
    shieldedCreation (get 0 (occurrenceArguments event)) (destination false (self (occurrenceContext event))) cm ∷
    shieldedReceipt (get 0 (occurrenceArguments event)) ∷ []) × ¬ WithdrawalCall event
shielded-deposit-not-withdrawal {event = event} = Proof.shielded-deposit-not-withdrawal {event = event}
