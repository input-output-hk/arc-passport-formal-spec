{-# OPTIONS --safe --without-K #-}

module Passport.SnapshotSyncExamples where

open import Data.Bool.Base using (true; false)
open import Data.List.Relation.Unary.Any using (here)
open import Data.Maybe.Base using (Maybe; nothing; just)
open import Data.Nat.Base using (ℕ; zero; suc; z≤n; s≤s; ≤′-refl; ≤′-step)
open import Data.Nat.Properties using (_≟_; ≤-refl; n≤1+n)
open import Data.Product using (_,_; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)

open import Passport.FinalizedLedgerExamples using (initial; Authorized; authorized?; payment; unauthorized)
import Passport.SnapshotSync as SnapshotSync
import Passport.SnapshotSyncProperties as Properties

module Sync = SnapshotSync ℕ ℕ ℕ _≟_ _≟_ _≟_
module P = Properties ℕ ℕ ℕ _≟_ _≟_ _≟_
open Sync.S.L using (Transaction; txId; feeCharge)
open Sync.S.M using (charged)
open Sync.Execution Authorized authorized?
open Sync.S.Execution Authorized authorized? using (disclosure; complete)
open P.Execution Authorized authorized? using (quiescent-complete)

private
  other : Job → Job
  other poll = publish
  other publish = poll

  alternating : ℕ → Job
  alternating zero = publish
  alternating (suc n) = other (alternating n)

referenceRun : History initial → (ℕ → Maybe Transaction) → Run initial
referenceRun ledger input = record
  { initialLedger = ledger
  ; arrival = input
  ; readable = λ _ _ → true
  ; service = λ n → just (alternating n)
  ; queryAccount = 0
  ; queryAsset = 0
  }

reference-access : ∀ ledger input → DataAccessible (referenceRun ledger input)
reference-access ledger input _ _ _ = 0 , λ _ _ → refl

reference-compute : ∀ ledger input → ContinuedCompute (referenceRun ledger input)
reference-compute ledger input n = n , ≤-refl , alternating n , refl

reference-fair : ∀ ledger input → FairScheduling (referenceRun ledger input)
reference-fair ledger input _ job n with alternating n in selected
... | poll with job
...   | poll = n , ≤-refl , cong just selected
...   | publish = suc n , n≤1+n n , cong (λ j → just (other j)) selected
reference-fair ledger input _ job n | publish with job
...   | poll = suc n , n≤1+n n , cong (λ j → just (other j)) selected
...   | publish = n , ≤-refl , cong just selected

private
  initialHistory : History initial
  initialHistory = emptyHistory initial

  singleInput : Transaction → ℕ → Maybe Transaction
  singleInput t zero = just t
  singleInput t (suc _) = nothing

  single : Transaction → Run initial
  single t = referenceRun initialHistory (singleInput t)

  single-quiescent : ∀ t → QuiescentAfter (single t) 1
  single-quiescent t (suc zero) _ = refl
  single-quiescent t (suc (suc n)) (s≤s time) = single-quiescent t (suc n) (s≤s z≤n)

  emptyRun : Run initial
  emptyRun = referenceRun initialHistory (λ _ → nothing)

  empty-quiescent : QuiescentAfter emptyRun 0
  empty-quiescent zero _ = refl
  empty-quiescent (suc n) _ = empty-quiescent n z≤n

opening-published-before-payment : emitted (single payment) 0 ≡ just (publishPrefix 0 0 initialHistory)
opening-published-before-payment = refl

paid-prefix-published : emitted (single payment) 2 ≡ just (publishPrefix 0 0 (ledgerAt (single payment) 1))
paid-prefix-published = refl

payment-fee-is-included : Emits (single payment) 2 (Includes (charged 0 (txId payment) (feeCharge payment)))
payment-fee-is-included = _ , refl , here refl

-- At clock 1 the payment is pending. Restoring the exact checkpoint on the
-- same run replays the poll at 1; the publish at 2 must include that payment.
checkpoint-publishes :
  proj₂ (runStep (single payment) 2 (resume (single payment) (checkpointAt (single payment) 1) (≤′-step ≤′-refl))) ≡
    just (publishPrefix 0 0 (ledgerAt (single payment) 1))
checkpoint-publishes = refl

payment-report-exact : disclosure (payload (publishPrefix 0 0 (ledgerAt (single payment) 1))) ≡ complete 5
payment-report-exact = refl

-- A report from before the requested clock does not witness the guarantee.
paid-prefix-published-again : EventuallyFrom 3 λ at →
  Emits (single payment) at (λ p → prefix p ≡ ledgerAt (single payment) 1)
paid-prefix-published-again = quiescent-complete (single payment)
  (reference-access initialHistory (singleInput payment))
  (reference-compute initialHistory (singleInput payment))
  (reference-fair initialHistory (singleInput payment)) 1 3 (s≤s z≤n) (single-quiescent payment)

rejection-with-no-movements-published :
  emitted (single unauthorized) 2 ≡ just (publishPrefix 0 0 (ledgerAt (single unauthorized) 1))
rejection-with-no-movements-published = refl

rejected-prefix-complete : disclosure (payload (publishPrefix 0 0 (ledgerAt (single unauthorized) 1))) ≡ complete 10
rejected-prefix-complete = refl

private
  delayed : Run initial
  delayed = record (single payment)
    { readable = λ { zero _ → false ; (suc zero) _ → false ; (suc (suc _)) _ → true } }

delayed-access : DataAccessible delayed
delayed-access _ _ _ = 2 , λ { _ (s≤s (s≤s _)) → refl }

publishes-old-prefix-before-next-poll : emitted delayed 2 ≡ just (publishPrefix 0 0 initialHistory)
publishes-old-prefix-before-next-poll = refl

publishes-after-reading : emitted delayed 4 ≡ just (publishPrefix 0 0 (ledgerAt delayed 1))
publishes-after-reading = refl

empty-still-publishes : EventuallyFrom 1 λ at → Emits emptyRun at (λ p → prefix p ≡ initialHistory)
empty-still-publishes = quiescent-complete emptyRun
  (reference-access initialHistory (λ _ → nothing)) (reference-compute initialHistory (λ _ → nothing))
  (reference-fair initialHistory (λ _ → nothing)) 0 1 z≤n empty-quiescent
