{-# OPTIONS --safe --without-K #-}

open import Conformance.FullAccountTypes
import Conformance.FullAccountSignatureBinding as SignatureBinding
open import Midnight.ContractDSL.SymbolicSigning using (Ownership)

module Passport.SpendEffectEvidence (P : Primitives) (address : Value)
  (ownership : SignatureBinding.Key P → Ownership) where

open import Conformance.FullAccountBody P
open import Conformance.FullAccountCrypto P using (b32; zswap; contract)
import Conformance.FullAccountDeviceSecurity P as Device
open import Conformance.FullAccountGrant P
open import Conformance.FullAccountGrantSecurity P using (GrantFinalState; module GrantCallEvidence)
open import Data.Bool.Base using (false)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.Any using (Any)
open import Data.Product.Base using (Σ; _×_; _,_)
import Passport.AccountSecurity P address ownership as Security
open import Passport.AccountOccurrence P address
open import Passport.SpendEffect
open import Passport.TransactionSafety P address ownership using (WithdrawalCall)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

open JournalShape P

module Binding = SignatureBinding P

journal : ∀ {s t} → CommittedOccurrence s t → List Movement
journal event = movements (CommittedOccurrence.effects event)

Outgoing : ∀ {s t} → CommittedOccurrence s t → Set
Outgoing event = OutgoingEffects (CommittedOccurrence.effects event)

data ForeignCreation (ctx : Context) : Movement → Set where
  foreign : ∀ {coin recipient commitment} → recipient ≢ destination false (self ctx) →
    ForeignCreation ctx (shieldedCreation coin recipient commitment)

-- All no-debit journals retain their receipts. In particular a deposit-only
-- shielded creation is to this contract and is followed by its receipt.
data ReceiptJournal (ctx : Context) : List Movement → Set where
  noMovement : ReceiptJournal ctx []
  publicDeposit : ∀ {color amount} → ReceiptJournal ctx (publicReceipt color amount ∷ [])
  privateDeposit : ∀ {coin commitment} → ReceiptJournal ctx
    (shieldedCreation coin (destination false (self ctx)) commitment ∷ shieldedReceipt coin ∷ [])

LocalJournal : ∀ {s t} → CommittedOccurrence s t → Set
LocalJournal event = Σ Runtime.Entrypoint λ e → Resolved event e ×
  entryJournal e (occurrenceContext event) (occurrenceArguments event) (journal event)

-- Shielded requests sign both the requested selector color (in xs) and the
-- qualified input coin. held_coin records the selector but returns the context
-- witness without testing its color. The paid asset is the signed coin's color,
-- not necessarily the signed selector's color. Nonces and change are derived.
deviceSpendAtoms : ∀ {op} → Withdrawal op → List Value → Value → List Atom
deviceSpendAtoms unshieldedWithdrawal xs coin = withdrawUnshieldedAtoms xs
deviceSpendAtoms shieldedWithdrawal xs coin = withdrawShieldedAtoms zswap xs (qualifiedAtom coin ∷ [])
deviceSpendAtoms contractWithdrawal xs coin = withdrawShieldedAtoms contract xs (qualifiedAtom coin ∷ [])

grantSpendAtoms : ∀ {op} → Withdrawal op → List Value → Value → GrantAuth → List Atom
grantSpendAtoms unshieldedWithdrawal xs coin ga = withdrawUnshieldedAtoms xs
grantSpendAtoms shieldedWithdrawal xs coin ga = withdrawShieldedAtoms zswap xs
  (("Bytes<192>" , changeEntry ga) ∷ b32 (encryptionKey ga) ∷ qualifiedAtom coin ∷ [])
grantSpendAtoms contractWithdrawal xs coin ga = withdrawShieldedAtoms contract xs
  (("Bytes<192>" , changeEntry ga) ∷ b32 (encryptionKey ga) ∷ qualifiedAtom coin ∷ [])

module _ {s t} (event : CommittedOccurrence s t) where
  private
    ctx = occurrenceContext event
    xs = occurrenceArguments event
    ys = Runtime.grantArguments xs

  data SignedMovement : Security.SignedRequest → Set where
    deviceMovement : ∀ {c op} (w : Withdrawal op) → Resolved event (Runtime.device c op) →
      (d : Device.DeviceCall c op ctx xs s (CommittedOccurrence.answer event) t) →
      (checked : Binding.Verified c (Runtime.deviceAuth c op xs) (Device.DeviceCall.challengeValue d)) →
      Security.Encodes (Security.calledRequest d) (Binding.signedDigest checked) →
      Device.DeviceCall.atoms d ≡ deviceSpendAtoms w (Runtime.deviceArguments op xs) (grantCoin op ctx) →
      operationJournal op ctx (Runtime.deviceArguments op xs) (grantCoin op ctx) (journal event) →
      SignedMovement (Security.calledRequest d)
    grantMovement : ∀ {c op} (w : Withdrawal op) → Resolved event (Runtime.grant c op) →
      let ga = Runtime.parseGrantAuth c op xs; coin = grantCoin op ctx in
      (g : GrantFinalState c op ctx ga ys s t) →
      let evidence = GrantFinalState.callEvidence g in
      (checked : Binding.Verified c (authorisation ga) (GrantCallEvidence.challengeValue evidence)) →
      Security.Encodes (Security.grantedRequest evidence) (Binding.signedDigest checked) →
      grantChallengeArgs op ys coin ga ≡ grantSpendAtoms w ys coin ga →
      operationJournal op ctx ys coin (journal event) →
      SignedMovement (Security.grantedRequest evidence)

  record OutgoingCoverage : Set where
    field withdrawal : WithdrawalCall event
          request : Security.SignedRequest
          actualRequest : Security.signedRequests s (CommittedOccurrence.environment event)
            (CommittedOccurrence.call event) ≡ request ∷ []
          signedMovement : SignedMovement request
