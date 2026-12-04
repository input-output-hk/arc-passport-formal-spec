{-# OPTIONS --safe --without-K #-}

module Passport.MovementAccountingExamples where

open import Data.List.Base using ([]; _∷_)
open import Data.Nat using (ℕ; _≟_; _+_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

import Passport.FinalizedLedgerExamples as E
import Passport.MovementAccounting as Accounting
import Passport.MovementAccountingProperties as Properties

module M = Accounting ℕ ℕ ℕ _≟_ _≟_ _≟_
module P = Properties ℕ ℕ ℕ _≟_ _≟_ _≟_
open M hiding (module Execution)
open L hiding (module Execution)
open L.Execution E.Authorized E.authorized?
open M.Execution E.Authorized E.authorized?
open P.Execution E.Authorized E.authorized?

selfPayment : Transaction
selfPayment = transaction 12 (transfer 0 0 0 2 ∷ transfer 0 0 0 2 ∷ []) (fee 2 1 1)

checkpoint : State
checkpoint = resultState (finalize E.initial selfPayment)

-- A denied attempt precedes the payment, and a replay follows it.
trace : Finalized E.initial checkpoint
trace = step E.unauthorized (step selfPayment (step selfPayment done))

posted-occurrences : accounting trace ≡
  movement (movement-id 1 12 feeDebit) 2 1 1 ∷
  movement (movement-id 1 12 (outgoing 0)) 0 0 2 ∷
  movement (movement-id 1 12 (incoming 0)) 0 0 2 ∷
  movement (movement-id 1 12 (outgoing 1)) 0 0 2 ∷
  movement (movement-id 1 12 (incoming 1)) 0 0 2 ∷ []
posted-occurrences = refl

fee-payer : movementFees (accounting trace) 2 1 ≡ 1
fee-payer = refl

other-payer : movementFees (accounting trace) 0 1 ≡ 0
other-payer = refl

other-asset : movementFees (accounting trace) 2 0 ≡ 0
other-asset = refl

nonzero-opening : 10 + 4 ≡ balance checkpoint 0 0 + 4
nonzero-opening = checkpoint-reconciles trace 0 0

fee-pool-base : fees checkpoint 1 ≡ 6
fee-pool-base = refl
