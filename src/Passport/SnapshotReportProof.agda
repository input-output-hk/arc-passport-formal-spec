{-# OPTIONS --safe --without-K #-}

open import Relation.Binary.Definitions using (DecidableEquality)

module Passport.SnapshotReportProof
  (Account Asset TxId : Set)
  (_≟Account_ : DecidableEquality Account)
  (_≟Asset_ : DecidableEquality Asset)
  (_≟Id_ : DecidableEquality TxId) where

open import Data.Bool.Base using (Bool; T; true; false; not; if_then_else_)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Nat.Base using (ℕ; _+_; _∸_; _≤_; z≤n)
open import Data.Nat.Properties using (+-monoʳ-≤; ≤-trans; m+n∸n≡m; m≤n+m; ∸-monoˡ-≤)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; subst; trans)
open import Relation.Nullary.Decidable using (Dec)
open import Relation.Nullary.Negation using (¬_)

import Passport.MovementAccountingProperties as AccountingProperties
import Passport.SnapshotReport as SnapshotReport

module S = SnapshotReport Account Asset TxId _≟Account_ _≟Asset_ _≟Id_
module P = AccountingProperties Account Asset TxId _≟Account_ _≟Asset_ _≟Id_
open S.L using (State; Transaction; balance)
open S.M using (Movement; quantity; debitMatches; creditMatches;
  creditContribution; movementSum; movementDebits; movementCredits)

module Execution
  (Authorized : State → Transaction → Set)
  (authorized? : ∀ s t → Dec (Authorized s t)) where

  open S.L.Execution Authorized authorized? using (Finalized)
  open S.Execution Authorized authorized?
  open P.Execution Authorized authorized? using (checkpoint-reconciles)

  private
    variable
      opening tip : State
      history : Finalized opening tip
      ms : List Movement
      n : ℕ

  private
    zero-if-not : ∀ {b} n → T (not b) → (if b then n else 0) ≡ 0
    zero-if-not {false} n _ = refl
    zero-if-not {true} n ()

    observed-total : (matches : Movement → Bool) (v : Observation ms) →
      All (λ m → T (not (matches m))) (missing v) →
      let contribution m = if matches m then quantity m else 0
      in movementSum contribution (observed v) ≡ movementSum contribution ms
    observed-total matches end [] = refl
    observed-total matches (seen {m} v) covered =
      cong ((if matches m then quantity m else 0) +_) (observed-total matches v covered)
    observed-total matches (unseen {m} v) (irrelevant ∷ covered)
      rewrite zero-if-not {matches m} (quantity m) irrelevant =
      observed-total matches v covered

    observed-total≤ : (count : Movement → ℕ) (v : Observation ms) →
      movementSum count (observed v) ≤ movementSum count ms
    observed-total≤ count end = z≤n
    observed-total≤ count (seen {m} v) = +-monoʳ-≤ (count m) (observed-total≤ count v)
    observed-total≤ count (unseen {m} v) =
      ≤-trans (observed-total≤ count v) (m≤n+m _ (count m))

    reconciled-amount : ∀ {history : Finalized opening tip} →
      (at : Snapshot history) (a : Account) (x : Asset) →
      (balance opening a x + movementCredits (snapshotMovements at) a x) ∸
        movementDebits (snapshotMovements at) a x ≡ balance (snapshotState at) a x
    reconciled-amount at a x =
      let debits = movementDebits (snapshotMovements at) a x
      in trans (cong (_∸ debits) (checkpoint-reconciles (snapshotPrefix at) a x))
           (m+n∸n≡m (balance (snapshotState at) a x) debits)

    covered-exact : ∀ {history : Finalized opening tip} →
      (at : Snapshot history) (a : Account) (x : Asset) →
      (v : Observation (snapshotMovements at)) → DebitCoverage v a x → CreditCoverage v a x →
      observedBalance opening v a x ≡ balance (snapshotState at) a x
    covered-exact at a x v debits credits
      rewrite observed-total (λ m → debitMatches m a x) v debits
            | observed-total (λ m → creditMatches m a x) v credits =
      reconciled-amount at a x

    covered-lower : ∀ {history : Finalized opening tip} →
      (at : Snapshot history) (a : Account) (x : Asset) →
      (v : Observation (snapshotMovements at)) → DebitCoverage v a x →
      observedBalance opening v a x ≤ balance (snapshotState at) a x
    covered-lower {opening = opening} at a x v debits
      rewrite observed-total (λ m → debitMatches m a x) v debits =
      subst ((balance opening a x + movementCredits (observed v) a x) ∸
          movementDebits (snapshotMovements at) a x ≤_)
        (reconciled-amount at a x)
        (∸-monoˡ-≤ (movementDebits (snapshotMovements at) a x)
          (+-monoʳ-≤ (balance opening a x) (observed-total≤ (λ m → creditContribution m a x) v)))

  complete-exact : (r : Report history) → disclosure r ≡ complete n →
    n ≡ balance (snapshotState (snapshot r)) (account r) (asset r)
  complete-exact (report at a x v uncertified) ()
  complete-exact (report at a x v (debits-certified _)) ()
  complete-exact (report at a x v (fully-certified debits credits)) refl =
    covered-exact at a x v debits credits

  partial-lower-bound : (r : Report history) → disclosure r ≡ lower-bound n →
    n ≤ balance (snapshotState (snapshot r)) (account r) (asset r)
  partial-lower-bound (report at a x v uncertified) ()
  partial-lower-bound (report at a x v (debits-certified debits)) refl =
    covered-lower at a x v debits
  partial-lower-bound (report at a x v (fully-certified _ _)) ()

  uncovered-debits-unknown : (r : Report history) → ¬ DebitCoverage (view r) (account r) (asset r) →
    disclosure r ≡ unknown
  uncovered-debits-unknown (report at a x v uncertified) missing-debits = refl
  uncovered-debits-unknown (report at a x v (debits-certified debits)) missing-debits =
    ⊥-elim (missing-debits debits)
  uncovered-debits-unknown (report at a x v (fully-certified debits _)) missing-debits =
    ⊥-elim (missing-debits debits)
