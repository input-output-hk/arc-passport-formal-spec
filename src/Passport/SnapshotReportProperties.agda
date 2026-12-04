{-# OPTIONS --safe --without-K #-}

open import Relation.Binary.Definitions using (DecidableEquality)

-- I-12.1 for the abstract finalized-ledger reporter. The comparison is to the
-- reported position, even if the same history continues past it. Neither the
-- availability of certificates nor the behavior of deployed clients is claimed.
module Passport.SnapshotReportProperties
  (Account Asset TxId : Set)
  (_≟Account_ : DecidableEquality Account)
  (_≟Asset_ : DecidableEquality Asset)
  (_≟Id_ : DecidableEquality TxId) where

open import Data.Nat.Base using (ℕ; _≤_)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Relation.Nullary.Decidable using (Dec)
open import Relation.Nullary.Negation using (¬_)

import Passport.SnapshotReport as SnapshotReport
import Passport.SnapshotReportProof as Proof

module S = SnapshotReport Account Asset TxId _≟Account_ _≟Asset_ _≟Id_
module SnapshotProof = Proof Account Asset TxId _≟Account_ _≟Asset_ _≟Id_
open S.L using (State; Transaction; balance)

module Execution
  (Authorized : State → Transaction → Set)
  (authorized? : ∀ s t → Dec (Authorized s t)) where

  open S.L.Execution Authorized authorized? using (Finalized)
  open S.Execution Authorized authorized?
  module P = SnapshotProof.Execution Authorized authorized?

  private
    variable
      opening tip : State
      history : Finalized opening tip
      n : ℕ

  complete-exact : (r : Report history) → disclosure r ≡ complete n →
    n ≡ balance (snapshotState (snapshot r)) (account r) (asset r)
  complete-exact = P.complete-exact

  partial-lower-bound : (r : Report history) → disclosure r ≡ lower-bound n →
    n ≤ balance (snapshotState (snapshot r)) (account r) (asset r)
  partial-lower-bound = P.partial-lower-bound

  uncovered-debits-unknown : (r : Report history) → ¬ DebitCoverage (view r) (account r) (asset r) →
    disclosure r ≡ unknown
  uncovered-debits-unknown = P.uncovered-debits-unknown
