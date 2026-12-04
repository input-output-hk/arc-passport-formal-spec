{-# OPTIONS --safe --without-K #-}

open import Relation.Binary.Definitions using (DecidableEquality)

module Passport.SnapshotSyncProof
  (Account Asset TxId : Set)
  (_≟Account_ : DecidableEquality Account)
  (_≟Asset_ : DecidableEquality Asset)
  (_≟Id_ : DecidableEquality TxId) where

open import Data.Bool.Base using (true; false)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using ([]; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe.Base using (Maybe; nothing; just)
open import Data.Nat.Base using (ℕ; zero; suc; _<_; _≤_; z≤n; s≤s; _≤′_; ≤′-refl; ≤′-step; _⊔_)
import Data.Nat.Properties as Nat
open import Data.Product using (_×_; _,_; proj₁)
open import Data.Sum.Base using (inj₁; inj₂)
open import Function.Base using (case_of_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; subst; sym; trans)
open import Relation.Nullary.Decidable using (Dec; yes; no)

import Passport.MovementAccountingProperties as AccountingProperties
import Passport.SnapshotSync as SnapshotSync

module Sync = SnapshotSync Account Asset TxId _≟Account_ _≟Asset_ _≟Id_
module MP = AccountingProperties Account Asset TxId _≟Account_ _≟Asset_ _≟Id_
open Sync.S.L using (State; Transaction; resultState)
open Sync.S.M using (Movement)

module Execution
  (Authorized : State → Transaction → Set)
  (authorized? : ∀ s t → Dec (Authorized s t)) where

  open Sync.Execution Authorized authorized?
  open Sync.S.L.Execution Authorized authorized?
  open Sync.S.M.Execution Authorized authorized? using (accounting; LedgerMovement; LedgerMovementFrom;
    fee-of; outgoing-of; incoming-of)
  module M = Sync.S.M.Execution Authorized authorized?
  open Sync.S.Execution Authorized authorized?
  open MP.Execution Authorized authorized? using (movement-complete)
  open Nat using (≤-refl; ≤-trans; ≤-antisym; ≤-pred; n≤1+n)

  private
    variable
      opening : State
      p q u : History opening
      r : Run opening
      m : Movement
      i j n : ℕ

  private
    prefix-refl : (p : History opening) → p ⊑ p
    prefix-refl (history _ done) = root
    prefix-refl (history _ (step t tail)) = under (prefix-refl (history _ tail))

    prefix-trans : p ⊑ q → q ⊑ u → p ⊑ u
    prefix-trans root _ = root
    prefix-trans (under smaller) (under larger) = under (prefix-trans smaller larger)

    prefix-depth : p ⊑ q → depth p ≤ depth q
    prefix-depth root = z≤n
    prefix-depth (under includes) = s≤s (prefix-depth includes)

    prefix-same-depth : p ⊑ q → depth q ≤ depth p → p ≡ q
    prefix-same-depth {q = history _ done} root _ = refl
    prefix-same-depth {q = history _ (step _ _)} root ()
    prefix-same-depth (under includes) (s≤s bound) = cong (prepend _) (prefix-same-depth includes bound)

    prefix-compare : p ⊑ u → q ⊑ u → depth p ≤ depth q → p ⊑ q
    prefix-compare root _ _ = root
    prefix-compare (under _) root ()
    prefix-compare (under p⊑u) (under q⊑u) (s≤s bound) = under (prefix-compare p⊑u q⊑u bound)

    prefix-join : (p : History opening) (q : History (tip p)) → p ⊑ join p q
    prefix-join (history _ done) q = root
    prefix-join (history _ (step t tail)) q = under (prefix-join (history _ tail) q)

    join-end : (p : History opening) → join p (emptyHistory (tip p)) ≡ p
    join-end (history _ done) = refl
    join-end (history _ (step t tail)) = cong (prepend t) (join-end (history _ tail))

    join-next : (p : History opening) (t : Transaction) (q : History (resultState (finalize (tip p) t))) →
      join (append p t) q ≡ join p (prepend t q)
    join-next (history _ done) t q = refl
    join-next (history _ (step t tail)) next q = cong (prepend t) (join-next (history _ tail) next q)

    join-grow : (input : Maybe Transaction) (p : History opening) (q : History (tip p)) →
      join p (grow input q) ≡ grow input (join p q)
    join-grow nothing p q = refl
    join-grow (just next) (history _ done) q = refl
    join-grow (just next) (history _ (step t tail)) q =
      cong (prepend t) (join-grow (just next) (history _ tail) q)

    grow-prefix : ∀ input (p : History opening) → p ⊑ grow input p
    grow-prefix nothing p = prefix-refl p
    grow-prefix (just t) p = prefix-join p (prepend t (emptyHistory _))

    append-depth : ∀ (p : History opening) t → depth (append p t) ≡ suc (depth p)
    append-depth (history _ done) t = refl
    append-depth (history _ (step t tail)) next = cong suc (append-depth (history _ tail) next)

    elapsed : ∀ {P : ℕ → Set} → (∀ t → P t → P (suc t)) → i ≤′ j → P i → P j
    elapsed advance ≤′-refl start = start
    elapsed advance (≤′-step {n = n} time) start = advance n (elapsed advance time start)

  ledger-grows : (r : Run opening) → i ≤ j → ledgerAt r i ⊑ ledgerAt r j
  ledger-grows {i = i} r later = elapsed
    (λ t earlier → prefix-trans earlier (grow-prefix (arrival r t) (ledgerAt r t)))
    (Nat.≤⇒≤′ later) (prefix-refl (ledgerAt r i))

  private
    assembled : Scanner opening → History opening
    assembled st = join (scanned st) (pending st)

    poll-preserves : ∀ available (st : Scanner opening) → assembled (pollNext available st) ≡ assembled st
    poll-preserves available (scanner p (history _ done)) = refl
    poll-preserves available (scanner p (history _ (step t tail))) with available (depth p)
    ... | true = join-next p t (history _ tail)
    ... | false = refl

    poll-extends : ∀ available (st : Scanner opening) → scanned st ⊑ scanned (pollNext available st)
    poll-extends available (scanner p (history _ done)) = prefix-refl p
    poll-extends available (scanner p (history _ (step t tail))) with available (depth p)
    ... | true = grow-prefix (just t) p
    ... | false = prefix-refl p

    poll-advances : ∀ available (st : Scanner opening) →
      depth (scanned st) < depth (assembled st) → available (depth (scanned st)) ≡ true →
      suc (depth (scanned st)) ≤ depth (scanned (pollNext available st))
    poll-advances available (scanner p (history _ done)) more _ =
      ⊥-elim (Nat.<-irrefl (sym (cong depth (join-end p))) more)
    poll-advances available (scanner p (history _ (step t tail))) more ready
      with available (depth p) | ready
    ... | true | _ = Nat.≤-reflexive (sym (append-depth p t))
    ... | false | ()

    work-preserves : ∀ a x job available (st : Scanner opening) →
      assembled (proj₁ (work a x job available st)) ≡ assembled st
    work-preserves a x (just poll) = poll-preserves
    work-preserves a x (just publish) available st = refl
    work-preserves a x nothing available st = refl

    work-extends : ∀ a x job available (st : Scanner opening) →
      scanned st ⊑ scanned (proj₁ (work a x job available st))
    work-extends a x (just poll) = poll-extends
    work-extends a x (just publish) available st = prefix-refl (scanned st)
    work-extends a x nothing available st = prefix-refl (scanned st)

    serviced : (r : Run opening) → ℕ → Scanner opening
    serviced r n = proj₁ (work (queryAccount r) (queryAsset r) (service r n) (readable r n) (scannerAt r n))

    reconstructs : (r : Run opening) (n : ℕ) → assembled (scannerAt r n) ≡ ledgerAt r n
    reconstructs r zero = refl
    reconstructs r (suc n) = trans
      (join-grow (arrival r n) (scanned (serviced r n)) (pending (serviced r n)))
      (cong (grow (arrival r n)) (trans
        (work-preserves (queryAccount r) (queryAsset r) (service r n) (readable r n) (scannerAt r n))
        (reconstructs r n)))

  scanned-prefix : (r : Run opening) (n : ℕ) → scanned (scannerAt r n) ⊑ ledgerAt r n
  scanned-prefix r n = subst (scanned (scannerAt r n) ⊑_) (reconstructs r n)
    (prefix-join (scanned (scannerAt r n)) (pending (scannerAt r n)))

  scanned-grows : (r : Run opening) → i ≤ j → scanned (scannerAt r i) ⊑ scanned (scannerAt r j)
  scanned-grows {i = i} r later = elapsed
    (λ t earlier → prefix-trans earlier
      (work-extends (queryAccount r) (queryAsset r) (service r t) (readable r t) (scannerAt r t)))
    (Nat.≤⇒≤′ later) (prefix-refl (scanned (scannerAt r i)))

  resumed-agrees : (r : Run opening) (saved : Checkpoint r i) (time : i ≤′ j) → resume r saved time ≡ scannerAt r j
  resumed-agrees r saved ≤′-refl = reached saved
  resumed-agrees r saved (≤′-step {n = n} time) =
    cong (λ st → proj₁ (runStep r n st)) (resumed-agrees r saved time)

  private
    run-advances : (r : Run opening) (n : ℕ) →
      depth (scanned (scannerAt r n)) < depth (ledgerAt r n) →
      readable r n (depth (scanned (scannerAt r n))) ≡ true → service r n ≡ just poll →
      suc (depth (scanned (scannerAt r n))) ≤ depth (scanned (scannerAt r (suc n)))
    run-advances r n more ready poll-served rewrite poll-served = poll-advances
      (readable r n) (scannerAt r n)
      (subst (depth (scanned (scannerAt r n)) <_) (sym (cong depth (reconstructs r n))) more) ready

    catches-depth : (r : Run opening) → DataAccessible r → ContinuedCompute r → FairScheduling r →
      ∀ target from → target ≤ depth (ledgerAt r from) →
      EventuallyFrom from (λ at → target ≤ depth (scanned (scannerAt r at)))
    catches-depth r access compute fair zero from _ = from , ≤-refl , z≤n
    catches-depth r access compute fair (suc position) from finalized
      with catches-depth r access compute fair position from (≤-trans (n≤1+n position) finalized)
         | access from position finalized
    ... | caught , from≤caught , known | ready , readable-from =
      let at , wait≤at , poll-served = fair compute poll (caught ⊔ ready)
          caught≤at = ≤-trans (Nat.m≤m⊔n caught ready) wait≤at
          ready≤at = ≤-trans (Nat.m≤n⊔m caught ready) wait≤at
          from≤at = ≤-trans from≤caught caught≤at
          lower = ≤-trans known (prefix-depth (scanned-grows r caught≤at))
      in case suc position Nat.≤? depth (scanned (scannerAt r at)) of λ where
        (yes enough) → at , from≤at , enough
        (no short) →
          let same = ≤-antisym (≤-pred (Nat.≰⇒> short)) lower
              more = ≤-trans finalized (prefix-depth (ledger-grows r from≤at))
          in suc at , ≤-trans from≤at (n≤1+n at) ,
            subst (λ k → suc k ≤ depth (scanned (scannerAt r (suc at)))) same
              (run-advances r at (subst (_< depth (ledgerAt r at)) (sym same) more)
                (subst (λ k → readable r at k ≡ true) (sym same) (readable-from at ready≤at)) poll-served)

    persists : p ⊑ q → LedgerMovementFrom n (trace p) m → LedgerMovementFrom n (trace q) m
    persists root ()
    persists (under includes) (fee-of valid) = fee-of valid
    persists (under includes) (outgoing-of valid whereAt) = outgoing-of valid whereAt
    persists (under includes) (incoming-of valid whereAt) = incoming-of valid whereAt
    persists (under includes) (M.later movement) = M.later (persists includes movement)

    tip-prefix : (p : History opening) →
      history (snapshotState (tipSnapshot p)) (snapshotPrefix (tipSnapshot p)) ≡ p
    tip-prefix (history _ done) = refl
    tip-prefix (history _ (step t tail)) = cong (prepend t) (tip-prefix (history _ tail))

    fully-observed : ∀ ms → observed (observeAll ms) ≡ ms
    fully-observed [] = refl
    fully-observed (m ∷ ms) = cong (m ∷_) (fully-observed ms)

    publish-accounting : ∀ a x (p : History opening) →
      observed (view (payload (publishPrefix a x p))) ≡ accounting (trace p)
    publish-accounting a x p =
      trans (fully-observed (snapshotMovements (tipSnapshot p))) (cong (λ h → accounting (trace h)) (tip-prefix p))

    publish-includes : ∀ a x (p : History opening) → LedgerMovement (trace p) m → Includes m (publishPrefix a x p)
    publish-includes {m = m} a x p entry =
      subst (m ∈_) (sym (publish-accounting a x p)) (movement-complete entry)

    emit-publication : (r : Run opening) (at : ℕ) → service r at ≡ just publish →
      emitted r at ≡ just (publishPrefix (queryAccount r) (queryAsset r) (scanned (scannerAt r at)))
    emit-publication r at scheduled rewrite scheduled = refl

    emitted-form : (r : Run opening) (at : ℕ) {p : Publication opening (queryAccount r) (queryAsset r)} →
      emitted r at ≡ just p →
      publishPrefix (queryAccount r) (queryAsset r) (scanned (scannerAt r at)) ≡ p
    emitted-form r at emitted-this with service r at
    ... | nothing = case emitted-this of λ ()
    ... | just poll = case emitted-this of λ ()
    ... | just publish = case emitted-this of λ where refl → refl

  emitted-prefix : (r : Run opening) (at : ℕ) {p : Publication opening (queryAccount r) (queryAsset r)} →
    emitted r at ≡ just p → prefix p ⊑ ledgerAt r at
  emitted-prefix r at output = subst (_⊑ ledgerAt r at) (cong prefix (emitted-form r at output)) (scanned-prefix r at)

  emitted-accounting : (r : Run opening) (at : ℕ) {p : Publication opening (queryAccount r) (queryAsset r)} →
    emitted r at ≡ just p → observed (view (payload p)) ≡ accounting (trace (prefix p))
  emitted-accounting r at output = subst (λ p → observed (view (payload p)) ≡ accounting (trace (prefix p)))
    (emitted-form r at output) (publish-accounting (queryAccount r) (queryAsset r) (scanned (scannerAt r at)))

  private
    published-cover : (r : Run opening) → DataAccessible r → ContinuedCompute r → FairScheduling r →
      ∀ finalizedAt from → finalizedAt ≤ from →
      EventuallyFrom from (λ at → Emits r at (λ p → ledgerAt r finalizedAt ⊑ prefix p))
    published-cover r access compute fair finalizedAt from finalized≤from =
      let caught , from≤caught , known = catches-depth r access compute fair (depth (ledgerAt r finalizedAt)) from
            (prefix-depth (ledger-grows r finalized≤from))
          at , caught≤at , scheduled = fair compute publish caught
          from≤at = ≤-trans from≤caught caught≤at
          covered = prefix-compare (ledger-grows r (≤-trans finalized≤from from≤at)) (scanned-prefix r at)
            (≤-trans known (prefix-depth (scanned-grows r caught≤at)))
      in at , from≤at , _ , emit-publication r at scheduled , covered

  eventually-included : (r : Run opening) → DataAccessible r → ContinuedCompute r → FairScheduling r →
    ∀ finalizedAt from → finalizedAt ≤ from → Relevant r m → LedgerMovement (trace (ledgerAt r finalizedAt)) m →
    EventuallyFrom from λ at → Emits r at (Includes m) ×
      (∀ later → at ≤ later → (p : Publication opening (queryAccount r) (queryAsset r)) →
        emitted r later ≡ just p → Includes m p)
  eventually-included {m = m} r access compute fair finalizedAt from finalized≤from relevant entry
    with published-cover r access compute fair finalizedAt from finalized≤from
  ... | at , from≤at , p , output , covered = at , from≤at ,
    (p , output , after at ≤-refl p output) , after
    where
    source-covered : ledgerAt r finalizedAt ⊑ scanned (scannerAt r at)
    source-covered = subst (ledgerAt r finalizedAt ⊑_) (sym (cong prefix (emitted-form r at output))) covered

    after : ∀ later → at ≤ later → (q : Publication _ (queryAccount r) (queryAsset r)) →
      emitted r later ≡ just q → Includes m q
    after later at≤later q output = subst (Includes m) (emitted-form r later output)
      (publish-includes (queryAccount r) (queryAsset r) (scanned (scannerAt r later))
        (persists (prefix-trans source-covered (scanned-grows r at≤later)) entry))

  quiescent-complete : (r : Run opening) → DataAccessible r → ContinuedCompute r → FairScheduling r →
    ∀ quietAt from → quietAt ≤ from → QuiescentAfter r quietAt →
    EventuallyFrom from λ at → Emits r at (λ p → prefix p ≡ ledgerAt r quietAt)
  quiescent-complete r access compute fair quietAt from quiet≤from stable
    with published-cover r access compute fair quietAt from quiet≤from
  ... | at , from≤at , p , output , covered = at , from≤at , p , output , sym
    (prefix-same-depth covered (prefix-depth (subst (prefix p ⊑_) (stable at (≤-trans quiet≤from from≤at))
      (emitted-prefix r at output))))

  relevant-quiescent-complete : (r : Run opening) → DataAccessible r → ContinuedCompute r → FairScheduling r →
    ∀ cutoff from → cutoff ≤ from → RelevantQuiescentAfter r cutoff →
    EventuallyFrom from λ at → Emits r at λ p → ledgerAt r cutoff ⊑ prefix p ×
      (∀ finalizedAt m → Relevant r m → LedgerMovement (trace (ledgerAt r finalizedAt)) m → Includes m p)
  relevant-quiescent-complete r access compute fair cutoff from cutoff≤from stable
    with published-cover r access compute fair cutoff from cutoff≤from
  ... | at , from≤at , p , output , covered = at , from≤at , p , output , covered , includes-all
    where
    form = emitted-form r at output

    includes-all : ∀ finalizedAt m → Relevant r m → LedgerMovement (trace (ledgerAt r finalizedAt)) m → Includes m p
    includes-all finalizedAt m relevant entry = subst (Includes m) form
      (publish-includes (queryAccount r) (queryAsset r) (scanned (scannerAt r at))
        (persists (subst (ledgerAt r cutoff ⊑_) (sym (cong prefix form)) covered) at-cutoff))
      where
      at-cutoff : LedgerMovement (trace (ledgerAt r cutoff)) m
      at-cutoff = case Nat.≤-total finalizedAt cutoff of λ where
        (inj₁ earlier) → persists (ledger-grows r earlier) entry
        (inj₂ later) → stable finalizedAt m later relevant entry
