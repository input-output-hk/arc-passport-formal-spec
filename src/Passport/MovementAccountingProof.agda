{-# OPTIONS --safe --without-K #-}

open import Relation.Binary.Definitions using (DecidableEquality)

module Passport.MovementAccountingProof
  (Account Asset TxId : Set)
  (_≟Account_ : DecidableEquality Account)
  (_≟Asset_ : DecidableEquality Asset)
  (_≟Id_ : DecidableEquality TxId) where

open import Data.List.Base using (List; []; _∷_; _++_; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-++⁻)
open import Data.List.Relation.Unary.All as All using (All; []; _∷_)
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
import Data.List.Relation.Unary.AllPairs.Properties as Pairs
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.Nat.Base using (ℕ; suc; _+_; _≤_; _<_)
import Data.Nat.Properties as ℕ
open import Data.Product using (_,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Function.Base using (case_of_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst; module ≡-Reasoning)
open import Relation.Nullary.Decidable using (Dec; yes; no)

import Passport.FinalizedLedgerProof as LedgerProof
import Passport.MovementAccounting as Accounting

module M = Accounting Account Asset TxId _≟Account_ _≟Asset_ _≟Id_
module LP = LedgerProof Account Asset TxId _≟Account_ _≟Asset_ _≟Id_
open M hiding (module Execution)
open L hiding (module Execution)

private
  variable
    s s′ : State
    t : Transaction
    n j k : ℕ
    i : TxId
    p : Transfer
    ps : List Transfer
    m : Movement

------------------------------------------------------------------------
-- Posting and source witnesses
------------------------------------------------------------------------

transfer-sound : ∀ {P : Movement → Set} →
  (∀ {k p} → TransferAt j ps k p → P (sent n i k p)) →
  (∀ {k p} → TransferAt j ps k p → P (received n i k p)) →
  m ∈ transferMovements n i j ps → P m
transfer-sound {ps = []} onSent onReceived ()
transfer-sound {ps = _ ∷ _} onSent onReceived (here refl) = onSent first
transfer-sound {ps = _ ∷ _} onSent onReceived (there (here refl)) = onReceived first
transfer-sound {ps = _ ∷ _} {P = P} onSent onReceived (there (there hit)) =
  transfer-sound {P = P} (λ point → onSent (next point)) (λ point → onReceived (next point)) hit

sent-complete : TransferAt j ps k p → sent n i k p ∈ transferMovements n i j ps
sent-complete first = here refl
sent-complete (next point) = there (there (sent-complete point))

received-complete : TransferAt j ps k p → received n i k p ∈ transferMovements n i j ps
received-complete first = there (here refl)
received-complete (next point) = there (there (received-complete point))

------------------------------------------------------------------------
-- Distinct entry identities
------------------------------------------------------------------------

legNumber : Leg → ℕ
legNumber feeDebit = 0
legNumber (incoming j) = suc j
legNumber (outgoing j) = suc j

transfer-number-bound : ∀ n i j ps →
  All (λ m → suc j ≤ legNumber (leg (movementId m))) (transferMovements n i j ps)
transfer-number-bound n i j [] = []
transfer-number-bound n i j (p ∷ ps) = ℕ.≤-refl ∷ ℕ.≤-refl ∷
  All.map (ℕ.≤-trans (ℕ.n≤1+n (suc j))) (transfer-number-bound n i (suc j) ps)

transfer-attempt : ∀ n i j ps → All (λ m → attemptIndex (movementId m) ≡ n) (transferMovements n i j ps)
transfer-attempt n i j [] = []
transfer-attempt n i j (p ∷ ps) = refl ∷ refl ∷ transfer-attempt n i (suc j) ps

posted-attempt : ∀ n t r → All (λ m → attemptIndex (movementId m) ≡ n) (postedMovements n t r)
posted-attempt n t (accepted _) = refl ∷ transfer-attempt n (txId t) 0 (transfers t)
posted-attempt n t (rejected _) = []

DifferentId : Movement → Movement → Set
DifferentId m u = movementId m ≢ movementId u

later-legs-different : ∀ m {ms} → All (λ u → legNumber (leg (movementId m)) < legNumber (leg (movementId u))) ms →
  All (DifferentId m) ms
later-legs-different m = All.map λ later eq → ℕ.<⇒≢ later (cong (λ id → legNumber (leg id)) eq)

transfer-ids-distinct : ∀ n i j ps → AllPairs DifferentId (transferMovements n i j ps)
transfer-ids-distinct n i j [] = []
transfer-ids-distinct n i j (p ∷ ps) =
  ((λ ()) ∷ later-legs-different (sent n i j p) bound) ∷
  later-legs-different (received n i j p) bound ∷ transfer-ids-distinct n i (suc j) ps
  where bound = transfer-number-bound n i (suc j) ps

posted-ids-distinct : ∀ n t r → AllPairs DifferentId (postedMovements n t r)
posted-ids-distinct n t (accepted _) =
  later-legs-different (charged n (txId t) (feeCharge t)) (transfer-number-bound n (txId t) 0 (transfers t)) ∷
  transfer-ids-distinct n (txId t) 0 (transfers t)
posted-ids-distinct n t (rejected _) = []

------------------------------------------------------------------------
-- Sums of posted entries
------------------------------------------------------------------------

movement-sum-++ : ∀ f ms us → movementSum f (ms ++ us) ≡ movementSum f ms + movementSum f us
movement-sum-++ f [] us = refl
movement-sum-++ f (m ∷ ms) us = trans (cong (f m +_) (movement-sum-++ f ms us))
  (sym (ℕ.+-assoc (f m) (movementSum f ms) (movementSum f us)))

transfer-debits : ∀ n i j ps a x → movementDebits (transferMovements n i j ps) a x ≡
  total (map (λ p → (sender p , asset p) , amount p) ps) (a , x)
transfer-debits n i j [] a x = refl
transfer-debits n i j (p ∷ ps) a x with (a , x) ≟Key (sender p , asset p)
... | yes _ = cong (amount p +_) (transfer-debits n i (suc j) ps a x)
... | no _ = transfer-debits n i (suc j) ps a x

transfer-credits : ∀ n i j ps a x → movementCredits (transferMovements n i j ps) a x ≡
  total (map (λ p → (recipient p , asset p) , amount p) ps) (a , x)
transfer-credits n i j [] a x = refl
transfer-credits n i j (p ∷ ps) a x with (a , x) ≟Key (recipient p , asset p)
... | yes _ = cong (amount p +_) (transfer-credits n i (suc j) ps a x)
... | no _ = transfer-credits n i (suc j) ps a x

accepted-debits : ∀ n t s′ a x → movementDebits (postedMovements n t (accepted s′)) a x ≡ debit t a x
accepted-debits n t s′ a x with (a , x) ≟Key (payer (feeCharge t) , feeAsset (feeCharge t))
... | yes _ = cong (feeAmount (feeCharge t) +_) (transfer-debits n (txId t) 0 (transfers t) a x)
... | no _ = transfer-debits n (txId t) 0 (transfers t) a x

accepted-credits : ∀ n t s′ a x → movementCredits (postedMovements n t (accepted s′)) a x ≡ credit t a x
accepted-credits n t s′ = transfer-credits n (txId t) 0 (transfers t)

transfers-fee-free : ∀ n i j ps x → movementFeesForAsset (transferMovements n i j ps) x ≡ 0
transfers-fee-free n i j [] x = refl
transfers-fee-free n i j (_ ∷ ps) x = transfers-fee-free n i (suc j) ps x

accepted-asset-fees : ∀ n t s′ x → movementFeesForAsset (postedMovements n t (accepted s′)) x ≡ feeFor t x
accepted-asset-fees n t s′ x with x ≟Asset feeAsset (feeCharge t)
... | yes _ = trans (cong (feeAmount (feeCharge t) +_) (transfers-fee-free n (txId t) 0 (transfers t) x))
  (ℕ.+-identityʳ (feeAmount (feeCharge t)))
... | no _ = transfers-fee-free n (txId t) 0 (transfers t) x

merge-accounting : ∀ {b b′ b″ c c′ d d′} → b + c ≡ b′ + d → b′ + c′ ≡ b″ + d′ →
  b + (c + c′) ≡ b″ + (d + d′)
merge-accounting {b} {b′} {b″} {c} {c′} {d} {d′} p q = begin
  b + (c + c′) ≡⟨ sym (ℕ.+-assoc b c c′) ⟩
  (b + c) + c′ ≡⟨ cong (_+ c′) p ⟩
  (b′ + d) + c′ ≡⟨ ℕ.+-assoc b′ d c′ ⟩
  b′ + (d + c′) ≡⟨ cong (b′ +_) (ℕ.+-comm d c′) ⟩
  b′ + (c′ + d) ≡⟨ sym (ℕ.+-assoc b′ c′ d) ⟩
  (b′ + c′) + d ≡⟨ cong (_+ d) q ⟩
  (b″ + d′) + d ≡⟨ ℕ.+-assoc b″ d′ d ⟩
  b″ + (d′ + d) ≡⟨ cong (b″ +_) (ℕ.+-comm d′ d) ⟩
  b″ + (d + d′) ∎
  where open ≡-Reasoning

module Execution
  (Authorized : State → Transaction → Set)
  (authorized? : ∀ s t → Dec (Authorized s t)) where

  open L.Execution Authorized authorized?
  open M.Execution Authorized authorized?
  module P = LP.Execution Authorized authorized?

  rejected-attempt-posts-nothing : finalize s t ≡ rejected s′ → ∀ n → postedMovements n t (finalize s t) ≡ []
  rejected-attempt-posts-nothing {t = t} eq n = cong (postedMovements n t) eq

  head-sound : ∀ {s s′ t m n} {tail : Finalized (resultState (finalize s t)) s′} →
    m ∈ postedMovements n t (finalize s t) → LedgerMovementFrom n (step {s = s} t tail) m
  head-sound {s = s} {t = t} {m = m} {n = n} {tail = tail} hit = case decideValid s t of (λ where
    (yes valid) → accepted-head valid (subst (m ∈_) (cong (postedMovements n t) (P.valid-accepted valid)) hit)
    (no invalid) → impossible (subst (m ∈_) (rejected-attempt-posts-nothing (P.invalid-rejected invalid) n) hit))
    where
    accepted-head : Valid s t → m ∈ postedMovements n t (accepted (apply s t)) →
      LedgerMovementFrom n (step {s = s} t tail) m
    accepted-head valid (here refl) = fee-of valid
    accepted-head valid (there entry) =
      transfer-sound {P = LedgerMovementFrom n (step {s = s} t tail)} (outgoing-of valid) (incoming-of valid) entry

    impossible : m ∈ [] → LedgerMovementFrom n (step {s = s} t tail) m
    impossible ()

  movement-sound-from : ∀ n (trace : Finalized s s′) → m ∈ accountingFrom n trace → LedgerMovementFrom n trace m
  movement-sound-from n done ()
  movement-sound-from n (step {s = s} t tail) hit = case ∈-++⁻ (postedMovements n t (finalize s t)) hit of λ where
    (inj₁ head-hit) → head-sound {s = s} {t = t} head-hit
    (inj₂ tail-hit) → later (movement-sound-from (suc n) tail tail-hit)

  movement-sound : ∀ (trace : Finalized s s′) → m ∈ accounting trace → LedgerMovement trace m
  movement-sound = movement-sound-from 0

  accepted-head-hit : ∀ {s s′ t m n} {tail : Finalized (resultState (finalize s t)) s′} →
    Valid s t → m ∈ postedMovements n t (accepted (apply s t)) → m ∈ accountingFrom n (step {s = s} t tail)
  accepted-head-hit {s = s} {t = t} {m = m} {n = n} valid hit =
    ∈-++⁺ˡ (subst (m ∈_) (sym (cong (postedMovements n t) (P.valid-accepted valid))) hit)

  movement-complete-from : ∀ {trace : Finalized s s′} → LedgerMovementFrom n trace m → m ∈ accountingFrom n trace
  movement-complete-from (fee-of {s = s} {t = t} {tail = tail} valid) =
    accepted-head-hit {s = s} {t = t} {tail = tail} valid (here refl)
  movement-complete-from (outgoing-of {s = s} {t = t} {tail = tail} valid point) =
    accepted-head-hit {s = s} {t = t} {tail = tail} valid (there (sent-complete point))
  movement-complete-from (incoming-of {s = s} {t = t} {tail = tail} valid point) =
    accepted-head-hit {s = s} {t = t} {tail = tail} valid (there (received-complete point))
  movement-complete-from (later {s = s} {n = n} {t = t} point) =
    ∈-++⁺ʳ (postedMovements n t (finalize s t)) (movement-complete-from point)

  movement-complete : ∀ {trace : Finalized s s′} → LedgerMovement trace m → m ∈ accounting trace
  movement-complete = movement-complete-from

  source-attempt-bound : ∀ {trace : Finalized s s′} → LedgerMovementFrom n trace m → n ≤ attemptIndex (movementId m)
  source-attempt-bound (fee-of _) = ℕ.≤-refl
  source-attempt-bound (outgoing-of _ _) = ℕ.≤-refl
  source-attempt-bound (incoming-of _ _) = ℕ.≤-refl
  source-attempt-bound (later {n = n} point) = ℕ.≤-trans (ℕ.n≤1+n n) (source-attempt-bound point)

  ids-distinct-from : ∀ n (trace : Finalized s s′) → AllPairs DifferentId (accountingFrom n trace)
  ids-distinct-from n done = []
  ids-distinct-from n (step {s = s} t tail) = Pairs.++⁺
    (posted-ids-distinct n t (finalize s t)) (ids-distinct-from (suc n) tail)
    (All.map (λ {m} → separate-attempts {m = m}) (posted-attempt n t (finalize s t)))
    where
    separate-attempts : ∀ {m} → attemptIndex (movementId m) ≡ n →
      All (DifferentId m) (accountingFrom (suc n) tail)
    separate-attempts at = All.tabulate λ hit eq →
      ℕ.<⇒≢ (source-attempt-bound (movement-sound-from (suc n) tail hit))
        (trans (sym at) (cong attemptIndex eq))

  movement-ids-unique : ∀ (trace : Finalized s s′) → Unique (map movementId (accounting trace))
  movement-ids-unique trace = Pairs.map⁺ (ids-distinct-from 0 trace)

  attempt-reconciles : ∀ n s t a x →
    balance s a x + movementCredits (postedMovements n t (finalize s t)) a x ≡
    balance (resultState (finalize s t)) a x + movementDebits (postedMovements n t (finalize s t)) a x
  attempt-reconciles n s t a x = case decideValid s t of (λ where
    (yes valid) →
      let eq = P.valid-accepted {s = s} {t = t} valid in
      subst equation (sym eq) (trans (cong (balance s a x +_) (accepted-credits n t (apply s t) a x))
        (trans (sym (P.accepted-accounting eq a x))
          (cong (balance (apply s t) a x +_) (sym (accepted-debits n t (apply s t) a x)))))
    (no invalid) → subst equation (sym (P.invalid-rejected {s = s} {t = t} invalid)) refl)
    where
    equation : Result → Set
    equation r = balance s a x + movementCredits (postedMovements n t r) a x ≡
      balance (resultState r) a x + movementDebits (postedMovements n t r) a x

  checkpoint-reconciles-from : ∀ n (trace : Finalized s s′) a x →
    balance s a x + movementCredits (accountingFrom n trace) a x ≡
    balance s′ a x + movementDebits (accountingFrom n trace) a x
  checkpoint-reconciles-from n done a x = refl
  checkpoint-reconciles-from n (step {s = s} {s′ = s′} t tail) a x
    rewrite movement-sum-++ (λ m → creditContribution m a x) (postedMovements n t (finalize s t)) (accountingFrom (suc n) tail)
          | movement-sum-++ (λ m → debitContribution m a x) (postedMovements n t (finalize s t)) (accountingFrom (suc n) tail) =
    merge-accounting {b = balance s a x} {b′ = balance (resultState (finalize s t)) a x} {b″ = balance s′ a x}
      {c = movementCredits current a x} {c′ = movementCredits future a x}
      {d = movementDebits current a x} {d′ = movementDebits future a x}
      (attempt-reconciles n s t a x) (checkpoint-reconciles-from (suc n) tail a x)
    where
    current = postedMovements n t (finalize s t)
    future = accountingFrom (suc n) tail

  checkpoint-reconciles : ∀ (trace : Finalized s s′) a x →
    balance s a x + movementCredits (accounting trace) a x ≡ balance s′ a x + movementDebits (accounting trace) a x
  checkpoint-reconciles = checkpoint-reconciles-from 0

  attempt-fees-reconcile : ∀ n s t x → fees (resultState (finalize s t)) x ≡
    fees s x + movementFeesForAsset (postedMovements n t (finalize s t)) x
  attempt-fees-reconcile n s t x = case decideValid s t of (λ where
    (yes valid) → subst equation (sym (P.valid-accepted {s = s} {t = t} valid))
      (cong (fees s x +_) (sym (accepted-asset-fees n t (apply s t) x)))
    (no invalid) → subst equation (sym (P.invalid-rejected {s = s} {t = t} invalid)) (sym (ℕ.+-identityʳ (fees s x))))
    where
    equation : Result → Set
    equation r = fees (resultState r) x ≡ fees s x + movementFeesForAsset (postedMovements n t r) x

  checkpoint-fees-reconcile-from : ∀ n (trace : Finalized s s′) x →
    fees s′ x ≡ fees s x + movementFeesForAsset (accountingFrom n trace) x
  checkpoint-fees-reconcile-from {s = s} n done x = sym (ℕ.+-identityʳ (fees s x))
  checkpoint-fees-reconcile-from n (step {s = s} t tail) x
    rewrite movement-sum-++ (λ m → feeAssetContribution m x) (postedMovements n t (finalize s t)) (accountingFrom (suc n) tail) =
    trans (checkpoint-fees-reconcile-from (suc n) tail x)
      (trans (cong (_+ movementFeesForAsset (accountingFrom (suc n) tail) x) (attempt-fees-reconcile n s t x))
        (ℕ.+-assoc (fees s x) (movementFeesForAsset (postedMovements n t (finalize s t)) x)
          (movementFeesForAsset (accountingFrom (suc n) tail) x)))

  checkpoint-fees-reconcile : ∀ (trace : Finalized s s′) x →
    fees s′ x ≡ fees s x + movementFeesForAsset (accounting trace) x
  checkpoint-fees-reconcile = checkpoint-fees-reconcile-from 0
