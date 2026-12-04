{-# OPTIONS --safe --without-K #-}

open import Relation.Binary.Definitions using (DecidableEquality)

-- I-12.2: a serviced scanner follows the abstract finalized ledger. Inclusion
-- persists in later publications, and the final prefix is published even when
-- nothing new needs scanning. These claims do not authenticate a native feed.
module Passport.SnapshotSyncProperties
  (Account Asset TxId : Set)
  (_≟Account_ : DecidableEquality Account)
  (_≟Asset_ : DecidableEquality Asset)
  (_≟Id_ : DecidableEquality TxId) where

open import Data.Maybe.Base using (just)
open import Data.Nat.Base using (ℕ; _≤_; _≤′_)
open import Data.Product using (_×_)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Relation.Nullary.Decidable using (Dec)

import Passport.SnapshotSync as SnapshotSync
import Passport.SnapshotSyncProof as Proof

module Sync = SnapshotSync Account Asset TxId _≟Account_ _≟Asset_ _≟Id_
module P = Proof Account Asset TxId _≟Account_ _≟Asset_ _≟Id_
open Sync.S.L using (State; Transaction)
open Sync.S.M using (Movement)

module Execution
  (Authorized : State → Transaction → Set)
  (authorized? : ∀ s t → Dec (Authorized s t)) where

  open Sync.Execution Authorized authorized?
  open Sync.S.M.Execution Authorized authorized? using (LedgerMovement; accounting)
  open Sync.S.Execution Authorized authorized? using (observed; view)
  module Checks = P.Execution Authorized authorized?

  private
    variable
      opening : State
      i j : ℕ
      m : Movement

  scanned-prefix : (r : Run opening) (n : ℕ) → scanned (scannerAt r n) ⊑ ledgerAt r n
  scanned-prefix = Checks.scanned-prefix

  resumed-agrees : (r : Run opening) (saved : Checkpoint r i) (time : i ≤′ j) → resume r saved time ≡ scannerAt r j
  resumed-agrees = Checks.resumed-agrees

  emitted-prefix : (r : Run opening) (at : ℕ) {p : Publication opening (queryAccount r) (queryAsset r)} →
    emitted r at ≡ just p → prefix p ⊑ ledgerAt r at
  emitted-prefix = Checks.emitted-prefix

  emitted-accounting : (r : Run opening) (at : ℕ) {p : Publication opening (queryAccount r) (queryAsset r)} →
    emitted r at ≡ just p → observed (view (payload p)) ≡ accounting (trace (prefix p))
  emitted-accounting = Checks.emitted-accounting

  eventually-included : (r : Run opening) → DataAccessible r → ContinuedCompute r → FairScheduling r →
    ∀ finalizedAt from → finalizedAt ≤ from → Relevant r m → LedgerMovement (trace (ledgerAt r finalizedAt)) m →
    EventuallyFrom from λ at → Emits r at (Includes m) ×
      (∀ later → at ≤ later → (p : Publication opening (queryAccount r) (queryAsset r)) →
        emitted r later ≡ just p → Includes m p)
  eventually-included = Checks.eventually-included

  quiescent-complete : (r : Run opening) → DataAccessible r → ContinuedCompute r → FairScheduling r →
    ∀ quietAt from → quietAt ≤ from → QuiescentAfter r quietAt →
    EventuallyFrom from λ at → Emits r at (λ p → prefix p ≡ ledgerAt r quietAt)
  quiescent-complete = Checks.quiescent-complete

  -- The tracked movements can stop growing without the ledger stopping.
  -- The emitted prefix covers the cutoff; it need not be the latest tip.
  relevant-quiescent-complete : (r : Run opening) → DataAccessible r → ContinuedCompute r → FairScheduling r →
    ∀ cutoff from → cutoff ≤ from → RelevantQuiescentAfter r cutoff →
    EventuallyFrom from λ at → Emits r at λ p → ledgerAt r cutoff ⊑ prefix p ×
      (∀ finalizedAt m → Relevant r m → LedgerMovement (trace (ledgerAt r finalizedAt)) m → Includes m p)
  relevant-quiescent-complete = Checks.relevant-quiescent-complete
