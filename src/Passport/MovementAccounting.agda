{-# OPTIONS --safe --without-K #-}

open import Relation.Binary.Definitions using (DecidableEquality)

-- Movement IDs are relative to one trace root. Attempt positions include
-- rejections; transfer positions distinguish equal entries in a transaction.
module Passport.MovementAccounting
  (Account Asset TxId : Set)
  (_≟Account_ : DecidableEquality Account)
  (_≟Asset_ : DecidableEquality Asset)
  (_≟Id_ : DecidableEquality TxId) where

open import Data.Bool.Base using (Bool; false; if_then_else_)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Nat.Base using (ℕ; suc; _+_)
open import Data.Product using (_,_)
open import Relation.Nullary.Decidable using (Dec; ⌊_⌋)

import Passport.FinalizedLedger as Ledger

module L = Ledger Account Asset TxId _≟Account_ _≟Asset_ _≟Id_
open L hiding (module Execution)

------------------------------------------------------------------------
-- Entries and per-account, per-asset totals
------------------------------------------------------------------------

data Leg : Set where
  outgoing incoming : ℕ → Leg
  feeDebit : Leg

record MovementId : Set where
  constructor movement-id
  field attemptIndex : ℕ
        transactionId : TxId
        leg : Leg
open MovementId public

record Movement : Set where
  constructor movement
  field movementId : MovementId
        account : Account
        movementAsset : Asset
        quantity : ℕ
open Movement public

matchesKey : Movement → Account → Asset → Bool
matchesKey m a x = ⌊ (a , x) ≟Key (account m , movementAsset m) ⌋

debitMatches creditMatches feeMatches : Movement → Account → Asset → Bool
debitMatches m a x with leg (movementId m)
... | incoming _ = false
... | outgoing _ = matchesKey m a x
... | feeDebit = matchesKey m a x
creditMatches m a x with leg (movementId m)
... | incoming _ = matchesKey m a x
... | outgoing _ = false
... | feeDebit = false
feeMatches m a x with leg (movementId m)
... | incoming _ = false
... | outgoing _ = false
... | feeDebit = matchesKey m a x

debitContribution creditContribution feeContribution : Movement → Account → Asset → ℕ
debitContribution m a x = if debitMatches m a x then quantity m else 0
creditContribution m a x = if creditMatches m a x then quantity m else 0
feeContribution m a x = if feeMatches m a x then quantity m else 0

movementSum : (Movement → ℕ) → List Movement → ℕ
movementSum f [] = 0
movementSum f (m ∷ ms) = f m + movementSum f ms

movementDebits movementCredits movementFees : List Movement → Account → Asset → ℕ
movementDebits ms a x = movementSum (λ m → debitContribution m a x) ms
movementCredits ms a x = movementSum (λ m → creditContribution m a x) ms
movementFees ms a x = movementSum (λ m → feeContribution m a x) ms

feeAssetContribution : Movement → Asset → ℕ
feeAssetContribution m x with leg (movementId m)
... | incoming _ = 0
... | outgoing _ = 0
... | feeDebit = if ⌊ x ≟Asset movementAsset m ⌋ then quantity m else 0

movementFeesForAsset : List Movement → Asset → ℕ
movementFeesForAsset ms x = movementSum (λ m → feeAssetContribution m x) ms

------------------------------------------------------------------------
-- Posting finalized attempts
------------------------------------------------------------------------

sent received : ℕ → TxId → ℕ → Transfer → Movement
sent n i j p = movement (movement-id n i (outgoing j)) (sender p) (asset p) (amount p)
received n i j p = movement (movement-id n i (incoming j)) (recipient p) (asset p) (amount p)

charged : ℕ → TxId → Fee → Movement
charged n i f = movement (movement-id n i feeDebit) (payer f) (feeAsset f) (feeAmount f)

transferMovements : ℕ → TxId → ℕ → List Transfer → List Movement
transferMovements n i j [] = []
transferMovements n i j (p ∷ ps) = sent n i j p ∷ received n i j p ∷ transferMovements n i (suc j) ps

postedMovements : ℕ → Transaction → Result → List Movement
postedMovements n t (accepted _) = charged n (txId t) (feeCharge t) ∷ transferMovements n (txId t) 0 (transfers t)
postedMovements n t (rejected _) = []

-- The first number is the position of the head of the given list.
data TransferAt : ℕ → List Transfer → ℕ → Transfer → Set where
  first : ∀ {j p ps} → TransferAt j (p ∷ ps) j p
  next : ∀ {j k p q ps} → TransferAt (suc j) ps k p → TransferAt j (q ∷ ps) k p

module Execution
  (Authorized : State → Transaction → Set)
  (authorized? : ∀ s t → Dec (Authorized s t)) where

  open L.Execution Authorized authorized?

  accountingFrom : ∀ {opening checkpoint} → ℕ → Finalized opening checkpoint → List Movement
  accountingFrom n done = []
  accountingFrom n (step {s = s} t tail) =
    postedMovements n t (finalize s t) ++ accountingFrom (suc n) tail

  accounting : ∀ {opening checkpoint} → Finalized opening checkpoint → List Movement
  accounting = accountingFrom 0

  -- A source witness names a valid ledger attempt and, for a transfer, one
  -- position in its input list. It does not refer to emitted entries.
  data LedgerMovementFrom : ∀ {opening checkpoint} → ℕ → Finalized opening checkpoint → Movement → Set where
    fee-of : ∀ {s s′ n t} {tail : Finalized (resultState (finalize s t)) s′} → Valid s t →
      LedgerMovementFrom n (step {s = s} t tail) (charged n (txId t) (feeCharge t))
    outgoing-of : ∀ {s s′ n t j p} {tail : Finalized (resultState (finalize s t)) s′} →
      Valid s t → TransferAt 0 (transfers t) j p →
      LedgerMovementFrom n (step {s = s} t tail) (sent n (txId t) j p)
    incoming-of : ∀ {s s′ n t j p} {tail : Finalized (resultState (finalize s t)) s′} →
      Valid s t → TransferAt 0 (transfers t) j p →
      LedgerMovementFrom n (step {s = s} t tail) (received n (txId t) j p)
    later : ∀ {s s′ n t m} {tail : Finalized (resultState (finalize s t)) s′} →
      LedgerMovementFrom (suc n) tail m → LedgerMovementFrom n (step {s = s} t tail) m

  LedgerMovement : ∀ {opening checkpoint} → Finalized opening checkpoint → Movement → Set
  LedgerMovement = LedgerMovementFrom 0
