{-# OPTIONS --safe --without-K #-}

open import Relation.Binary.Definitions using (DecidableEquality)

-- I-12.4: correspondence for the abstract finalized ledger. This proves
-- accounting for the supplied history, not authentication of a native history.
module Passport.MovementAccountingProperties
  (Account Asset TxId : Set)
  (_≟Account_ : DecidableEquality Account)
  (_≟Asset_ : DecidableEquality Asset)
  (_≟Id_ : DecidableEquality TxId) where

open import Data.List.Base using ([]; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.Nat.Base using (_+_)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Relation.Nullary.Decidable using (Dec)

import Passport.MovementAccounting as Accounting
import Passport.MovementAccountingProof as Proof

module M = Accounting Account Asset TxId _≟Account_ _≟Asset_ _≟Id_
module MP = Proof Account Asset TxId _≟Account_ _≟Asset_ _≟Id_
open M hiding (module Execution)
open L hiding (module Execution)

private
  variable
    opening checkpoint s s′ : State
    t : Transaction
    m : Movement

module Execution
  (Authorized : State → Transaction → Set)
  (authorized? : ∀ s t → Dec (Authorized s t)) where

  open L.Execution Authorized authorized?
  open M.Execution Authorized authorized?
  module P = MP.Execution Authorized authorized?

  -- A match covers the whole entry: attempt and transfer position, leg, account,
  -- asset and quantity. The fee leg names the payer as its account.
  movement-sound : ∀ (trace : Finalized opening checkpoint) → m ∈ accounting trace → LedgerMovement trace m
  movement-sound = P.movement-sound

  movement-complete : ∀ {trace : Finalized opening checkpoint} → LedgerMovement trace m → m ∈ accounting trace
  movement-complete = P.movement-complete

  movement-ids-unique : ∀ (trace : Finalized opening checkpoint) → Unique (map movementId (accounting trace))
  movement-ids-unique = P.movement-ids-unique

  rejected-attempt-posts-nothing : finalize s t ≡ rejected s′ → ∀ n → postedMovements n t (finalize s t) ≡ []
  rejected-attempt-posts-nothing = P.rejected-attempt-posts-nothing

  -- Credits and debits are gross amounts, so both legs of a self-transfer count.
  checkpoint-reconciles : ∀ (trace : Finalized opening checkpoint) a x →
    balance opening a x + movementCredits (accounting trace) a x ≡
    balance checkpoint a x + movementDebits (accounting trace) a x
  checkpoint-reconciles = P.checkpoint-reconciles

  checkpoint-fees-reconcile : ∀ (trace : Finalized opening checkpoint) x →
    fees checkpoint x ≡ fees opening x + movementFeesForAsset (accounting trace) x
  checkpoint-fees-reconcile = P.checkpoint-fees-reconcile
