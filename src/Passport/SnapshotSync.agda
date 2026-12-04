{-# OPTIONS --safe --without-K #-}

open import Relation.Binary.Definitions using (DecidableEquality)

-- One run follows a fixed account and asset. A poll reads at most one finalized
-- attempt; a publication can repeat a prefix, even when the ledger has stopped.
module Passport.SnapshotSync
  (Account Asset TxId : Set)
  (_≟Account_ : DecidableEquality Account)
  (_≟Asset_ : DecidableEquality Asset)
  (_≟Id_ : DecidableEquality TxId) where

open import Data.Bool.Base using (Bool; true; false)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All as All using ()
open import Data.Maybe.Base using (Maybe; nothing; just)
open import Data.Nat.Base using (ℕ; zero; suc; _<_; _≤_; _≤′_; ≤′-refl; ≤′-step)
open import Data.Product using (∃; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst; sym)
open import Relation.Nullary.Decidable using (Dec)

import Passport.SnapshotReport as SnapshotReport

module S = SnapshotReport Account Asset TxId _≟Account_ _≟Asset_ _≟Id_
open S.L using (State; Transaction; resultState)
open S.M using (Movement)

module Execution
  (Authorized : State → Transaction → Set)
  (authorized? : ∀ s t → Dec (Authorized s t)) where

  open S.L.Execution Authorized authorized?
  open S.M.Execution Authorized authorized? using (LedgerMovement)
  open S.Execution Authorized authorized? hiding (account; asset)

  private
    variable opening : State

  record History (opening : State) : Set where
    constructor history
    field tip : State
          trace : Finalized opening tip
  open History public

  emptyHistory : (s : State) → History s
  emptyHistory s = history s done

  prepend : ∀ {s} t → History (resultState (finalize s t)) → History s
  prepend t h = history (tip h) (step t (trace h))

  private
    concatenate : ∀ {s s′ s″} → Finalized s s′ → Finalized s′ s″ → Finalized s s″
    concatenate done right = right
    concatenate (step t left) right = step t (concatenate left right)

  join : (left : History opening) → History (tip left) → History opening
  join left right = history (tip right) (concatenate (trace left) (trace right))

  append : History opening → Transaction → History opening
  append h t = join h (prepend t (emptyHistory _))

  grow : Maybe Transaction → History opening → History opening
  grow nothing h = h
  grow (just t) h = append h t

  depth : History opening → ℕ
  depth (history _ done) = 0
  depth (history _ (step _ rest)) = suc (depth (history _ rest))

  -- A prefix compares attempt positions, not states (a rejection may leave the
  -- state unchanged).
  data _⊑_ {s : State} : History s → History s → Set where
    root : ∀ {h} → emptyHistory s ⊑ h
    under : ∀ {t p q} → p ⊑ q → prepend t p ⊑ prepend t q
  infix 4 _⊑_

  tipSnapshot : (h : History opening) → Snapshot (trace h)
  tipSnapshot (history _ done) = at-opening
  tipSnapshot (history _ (step _ rest)) = after-step (tipSnapshot (history _ rest))

  observeAll : (ms : List Movement) → Observation ms
  observeAll [] = end
  observeAll (_ ∷ ms) = seen (observeAll ms)

  private
    all-seen : ∀ ms → missing (observeAll ms) ≡ []
    all-seen [] = refl
    all-seen (_ ∷ ms) = all-seen ms

  record Publication (opening : State) (a : Account) (x : Asset) : Set where
    constructor publication
    field prefix : History opening
          observations : Observation (snapshotMovements (tipSnapshot prefix))
          debits : DebitCoverage observations a x
          credits : CreditCoverage observations a x

    payload : Report (trace prefix)
    payload = report (tipSnapshot prefix) a x observations (fully-certified debits credits)
  open Publication public

  publishPrefix : (a : Account) (x : Asset) → History opening → Publication opening a x
  publishPrefix a x h = publication h (observeAll ms)
    (subst (All.All _) (sym (all-seen ms)) All.[])
    (subst (All.All _) (sym (all-seen ms)) All.[])
    where ms = snapshotMovements (tipSnapshot h)

  -- The pending suffix is authoritative input, not already observed data.
  record Scanner (opening : State) : Set where
    constructor scanner
    field scanned : History opening
          pending : History (tip scanned)
  open Scanner public

  pollNext : (ℕ → Bool) → Scanner opening → Scanner opening
  pollNext available st@(scanner p (history _ done)) = st
  pollNext available st@(scanner p (history _ (step t tail))) with available (depth p)
  ... | true = scanner (append p t) (history _ tail)
  ... | false = st

  data Job : Set where
    poll publish : Job

  record Run (opening : State) : Set where
    field initialLedger : History opening
          arrival : ℕ → Maybe Transaction
          readable : ℕ → ℕ → Bool
          service : ℕ → Maybe Job
          queryAccount : Account
          queryAsset : Asset
  open Run public

  -- At clock n, the scanner services work on the ledger already finalized at n.
  -- The next authoritative attempt (if any) enters the ledger at n + 1.
  ledgerAt : Run opening → ℕ → History opening
  ledgerAt r zero = initialLedger r
  ledgerAt r (suc n) = grow (arrival r n) (ledgerAt r n)

  work : (a : Account) (x : Asset) → Maybe Job → (ℕ → Bool) → Scanner opening →
    Scanner opening × Maybe (Publication opening a x)
  work a x nothing available st = st , nothing
  work a x (just poll) available st = pollNext available st , nothing
  work a x (just publish) available st = st , just (publishPrefix a x (scanned st))

  admit : Maybe Transaction → Scanner opening → Scanner opening
  admit input (scanner p rest) = scanner p (grow input rest)

  runStep : (r : Run opening) → ℕ → Scanner opening →
    Scanner opening × Maybe (Publication opening (queryAccount r) (queryAsset r))
  runStep r n st =
    let result = work (queryAccount r) (queryAsset r) (service r n) (readable r n) st
    in admit (arrival r n) (proj₁ result) , proj₂ result

  scannerAt : Run opening → ℕ → Scanner opening
  scannerAt {opening} r zero = scanner (emptyHistory opening) (initialLedger r)
  scannerAt r (suc n) = proj₁ (runStep r n (scannerAt r n))

  record Checkpoint {opening : State} (r : Run opening) (at : ℕ) : Set where
    constructor checkpoint
    field savedScanner : Scanner opening
          reached : savedScanner ≡ scannerAt r at
  open Checkpoint public

  checkpointAt : (r : Run opening) (at : ℕ) → Checkpoint r at
  checkpointAt r at = checkpoint (scannerAt r at) refl

  resume : (r : Run opening) {from at : ℕ} → Checkpoint r from → from ≤′ at → Scanner opening
  resume r saved ≤′-refl = savedScanner saved
  resume r saved (≤′-step {n = n} later) = proj₁ (runStep r n (resume r saved later))

  emitted : (r : Run opening) → ℕ → Maybe (Publication opening (queryAccount r) (queryAsset r))
  emitted r n = proj₂ (runStep r n (scannerAt r n))

  EventuallyFrom : ℕ → (ℕ → Set) → Set
  EventuallyFrom from P = ∃ λ at → from ≤ at × P at

  DataAccessible : Run opening → Set
  DataAccessible r = ∀ at position → position < depth (ledgerAt r at) →
    ∃ λ ready → ∀ time → ready ≤ time → readable r time position ≡ true

  ContinuedCompute : Run opening → Set
  ContinuedCompute r = ∀ from → EventuallyFrom from (λ at → ∃ λ job → service r at ≡ just job)

  -- Both jobs can be offered even without a new readable attempt. Fairness is
  -- about which job is serviced, not what the job does.
  FairScheduling : Run opening → Set
  FairScheduling r = ContinuedCompute r →
    ∀ job from → EventuallyFrom from (λ at → service r at ≡ just job)

  Relevant : Run opening → Movement → Set
  Relevant r m = S.M.account m ≡ queryAccount r × S.M.movementAsset m ≡ queryAsset r

  Includes : ∀ {a x} → Movement → Publication opening a x → Set
  Includes m p = m ∈ observed (view (payload p))

  Emits : (r : Run opening) → ℕ → (Publication opening (queryAccount r) (queryAsset r) → Set) → Set
  Emits r at P = ∃ λ p → emitted r at ≡ just p × P p

  QuiescentAfter : Run opening → ℕ → Set
  QuiescentAfter r from = ∀ at → from ≤ at → ledgerAt r at ≡ ledgerAt r from

  RelevantQuiescentAfter : Run opening → ℕ → Set
  RelevantQuiescentAfter r cutoff = ∀ at m → cutoff ≤ at → Relevant r m →
    LedgerMovement (trace (ledgerAt r at)) m → LedgerMovement (trace (ledgerAt r cutoff)) m
