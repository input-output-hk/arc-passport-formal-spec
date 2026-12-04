{-# OPTIONS --safe --without-K #-}

open import Relation.Binary.Definitions using (DecidableEquality)

-- A report refers to a position in one supplied finalized history, not to the
-- latest balance or to a state that might occur at more than one position.
module Passport.SnapshotReport
  (Account Asset TxId : Set)
  (_≟Account_ : DecidableEquality Account)
  (_≟Asset_ : DecidableEquality Asset)
  (_≟Id_ : DecidableEquality TxId) where

open import Data.Bool.Base using (T; not)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; all?)
open import Data.Nat.Base using (ℕ; _+_; _∸_)
open import Relation.Nullary.Decidable using (Dec; yes; no; T?)

import Passport.FinalizedLedger as Ledger
import Passport.MovementAccounting as Movement

module L = Ledger Account Asset TxId _≟Account_ _≟Asset_ _≟Id_
module M = Movement Account Asset TxId _≟Account_ _≟Asset_ _≟Id_
open L using (State; Transaction; balance; resultState)
open M using (Movement; movementDebits; movementCredits; debitMatches; creditMatches)

module Execution
  (Authorized : State → Transaction → Set)
  (authorized? : ∀ s t → Dec (Authorized s t)) where

  open L.Execution Authorized authorized?
  open M.Execution Authorized authorized? using (accounting)

  data Snapshot : ∀ {opening tip} → Finalized opening tip → Set where
    at-opening : ∀ {opening tip} {history : Finalized opening tip} → Snapshot history
    after-step : ∀ {opening tip t} {rest : Finalized (resultState (finalize opening t)) tip} →
      Snapshot rest → Snapshot (step {s = opening} t rest)

  snapshotState : ∀ {opening tip} {history : Finalized opening tip} → Snapshot history → State
  snapshotState {opening} at-opening = opening
  snapshotState (after-step at) = snapshotState at

  snapshotPrefix : ∀ {opening tip} {history : Finalized opening tip} (at : Snapshot history) →
    Finalized opening (snapshotState at)
  snapshotPrefix at-opening = done
  snapshotPrefix (after-step {t = t} at) = step t (snapshotPrefix at)

  snapshotMovements : ∀ {opening tip} {history : Finalized opening tip} →
    Snapshot history → List Movement
  snapshotMovements at = accounting (snapshotPrefix at)

  -- A choice per occurrence, not per amount: two equal transfers can both be
  -- observed, but one position cannot supply two credits.
  data Observation : List Movement → Set where
    end : Observation []
    seen unseen : ∀ {m ms} → Observation ms → Observation (m ∷ ms)

  observed missing : ∀ {ms} → Observation ms → List Movement
  observed end = []
  observed (seen {m} v) = m ∷ observed v
  observed (unseen v) = observed v
  missing end = []
  missing (seen v) = missing v
  missing (unseen {m} v) = m ∷ missing v

  DebitCoverage CreditCoverage : ∀ {ms} → Observation ms → Account → Asset → Set
  DebitCoverage v a x = All (λ m → T (not (debitMatches m a x))) (missing v)
  CreditCoverage v a x = All (λ m → T (not (creditMatches m a x))) (missing v)

  -- The reporter consumes certificates; it does not acquire them from a
  -- partial view. Uncertified does not assert that a debit actually is missing.
  data Coverage {ms} (v : Observation ms) (a : Account) (x : Asset) : Set where
    uncertified : Coverage v a x
    debits-certified : DebitCoverage v a x → Coverage v a x
    fully-certified : DebitCoverage v a x → CreditCoverage v a x → Coverage v a x

  data Disclosure : Set where
    complete lower-bound : ℕ → Disclosure
    unknown : Disclosure

  -- Subtract gross debits from the prefix total, not by replaying a history
  -- with credits removed: that could change which debits were funded.
  observedBalance : ∀ {ms} → State → Observation ms → Account → Asset → ℕ
  observedBalance opening v a x =
    (balance opening a x + movementCredits (observed v) a x) ∸ movementDebits (observed v) a x

  disclose : ∀ {ms} → State → (v : Observation ms) → ∀ a x → Coverage v a x → Disclosure
  disclose opening v a x uncertified = unknown
  disclose opening v a x (debits-certified _) = lower-bound (observedBalance opening v a x)
  disclose opening v a x (fully-certified _ _) = complete (observedBalance opening v a x)

  record Report {opening tip} (history : Finalized opening tip) : Set where
    constructor report
    field snapshot : Snapshot history
          account : Account
          asset : Asset
          view : Observation (snapshotMovements snapshot)
          coverage : Coverage view account asset

    disclosure : Disclosure
    disclosure = disclose opening view account asset coverage
  open Report public

  debitCoverage? : ∀ {ms} (v : Observation ms) a x → Dec (DebitCoverage v a x)
  debitCoverage? v a x = all? (λ m → T? (not (debitMatches m a x))) (missing v)

  creditCoverage? : ∀ {ms} (v : Observation ms) a x → Dec (CreditCoverage v a x)
  creditCoverage? v a x = all? (λ m → T? (not (creditMatches m a x))) (missing v)

  -- With the complete occurrence list available, the reference classifier can
  -- decide coverage rather than taking certificates from the caller.
  referenceReport : ∀ {opening tip} {history : Finalized opening tip} (at : Snapshot history) →
    Account → Asset → Observation (snapshotMovements at) → Report history
  referenceReport at a x v with debitCoverage? v a x
  ... | no _ = report at a x v uncertified
  ... | yes debits with creditCoverage? v a x
  ...   | no _ = report at a x v (debits-certified debits)
  ...   | yes credits = report at a x v (fully-certified debits credits)
