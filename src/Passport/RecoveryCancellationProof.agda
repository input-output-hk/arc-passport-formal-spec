{-# OPTIONS --safe --without-K #-}

open import Conformance.FullAccountTypes

module Passport.RecoveryCancellationProof (P : Primitives) where

open import Data.Bool.Base using (false; true; if_then_else_)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Maybe.Base using (just)
open import Data.Nat.Base using (ℕ; suc; _<ᵇ_; _^_)
open import Data.Product.Base using (∃; _×_; _,_)
open import Data.Unit.Base using (⊤; tt)
open import Function.Base using (_$_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; trans)

import Conformance.FullAccount as Model
open import Conformance.FullAccountBody P using (cancel; cancelRecovery; operationName)
open import Conformance.FullAccountCrypto P
open import Conformance.FullAccountDeviceSecurity P using (verificationMessage)
import Conformance.FullAccountDeviceSecurityProof P as D
open import Conformance.FullAccountExecution using (Run; run)
open import Conformance.FullAccountRecoverySecurity P using (Stores; stored)
open import Conformance.FullAccountRecoverySecurityHelpers P using (after; frames-insert; frames-then; stores-frames; written; absent)
open import Conformance.FullAccountSignatureBinding P using (evaluate; outcome)
import Conformance.FullAccountSignatureBindingProof P as B
import Passport.Account as Account
open import Passport.RecoveryCancellation P

open Model.AccountSemantics P using (device; deviceCall; dispatch; parseAuth; resolve)

private
  link : ∀ {A B : Set} (m : M A) (f : A → M B) {s x t y u} →
    Run m s x t → Run (f x) t y u → Run (m >>= f) s y u
  link m f {s} {x} {t} {y} {u} (run es first) (run fs second) = run (es ++ fs) joined
    where
    joined : (m >>= f) s ≡ accepted y u (es ++ fs)
    joined rewrite first | second = refl

  computed : ∀ {A : Set} {m : M A} {x} → B.Pure m → evaluate m ≡ just x → ∀ u → Run m u x u
  computed {A} {m} {x} p ok u = run [] (trans (B.Pure.runs p u) (result-ok (B.Pure.result p)
    (trans (sym (cong outcome (B.Pure.runs p (state [])))) ok)))
    where
    result-ok : (r : Result A) → outcome (lift r (state [])) ≡ just x → lift r u ≡ accepted x u []
    result-ok (failure _) ()
    result-ok (success _) refl = refl

  read-ok : ∀ k {s v} → Stores s k v → Run (read k) s v s
  read-ok k {s} {v} (stored saw) = run (readCell k v ∷ []) ok
    where
    ok : read k s ≡ accepted v s (readCell k v ∷ [])
    ok rewrite saw = refl

  count-ok : ∀ k {s n} → Stores s k (nat n) → Run (readCount k) s n s
  count-ok k cell′ = link (read k) (λ v → return (number v)) (read-ok k cell′) (run [] refl)

  cast-ok : ∀ k n {s} → (n <ᵇ 2 ^ 64) ≡ true → Run (cast k 64 n) s n s
  cast-ok k n {s} fits = run [] (cong (λ b → (if b then return n else abort (bounds k 64)) s) fits)

  bump-ok : ∀ k {s n} → Stores s k (nat n) → (suc n <ᵇ 2 ^ 64) ≡ true →
    Run (bump k 64) s tt (after k (nat (suc n)) s)
  bump-ok k {n = n} cell′ fits = link (readCount k) (λ i → writeCount k 64 (suc i)) (count-ok k cell′) $
    link (cast k 64 (suc n)) (λ i → write k (nat i)) (cast-ok k (suc n) fits) (run _ refl)

  source-order : ∀ c ctx a h {s x t} →
    Run (D.LiveEntrySteps.program c ctx a (λ old → D.rollThenVerify c ctx a h old >>= D.advance)) s x t →
    Run (D.LiveEntrySteps.program c ctx a (λ old → D.verifyThenRoll c ctx a h old >>= D.advance)) s x t →
    Run (authorise c ctx a h) s x t
  source-order jubjub _ _ _ first _ = first
  source-order k256 _ _ _ first _ = first
  source-order p256 _ _ _ _ second = second

  named : ∀ c xs → resolve (request c xs) ≡ just (device c cancelRecovery)
  named jubjub xs = refl
  named k256 xs = refl
  named p256 xs = refl

module Construction (c : Curve) (ctx : Context) (xs : List Value) (s : State)
    (r : Ready c ctx xs s) (signed : Signed c xs (Ready.digest r)) where
  open Ready r
  private
    a = parseAuth c xs
    addr = self ctx
    removed = D.removedState s current
    rolled = D.rolledState s current next
    nonced = after "auth_nonce" (nat (suc nonce)) rolled
    authorised = D.advancedState rolled (nat nonce) (nat round)
    flagOff = after "pending_recovery" (bool false) authorised
    entryOff = after "pending_entry" zero32 flagOff
    keyOff = after "pending_recovery_pk" clearedKey entryOff

  final : State
  final = after "pending_not_before" (nat 0) keyOff

  private
    module Roll = D.RollSteps c ctx a current
    module Call = D.DeviceCallSteps c cancelRecovery ctx xs

    advance-ok : Run (D.advance next) rolled next authorised
    advance-ok = link (bump "auth_nonce" 64) (λ _ → bump "round" 64 >> return next)
      (bump-ok "auth_nonce" (stored (trans (D.rolled-other "auth_nonce" s current next refl)
        (Stores.observed nonceCell))) nonceFits) $
      link (bump "round" 64) (λ _ → return next)
        (bump-ok "round" (stored (trans (D.lookup-insert-other "round" "auth_nonce" (nat (suc nonce)) (ledger rolled) refl)
          (trans (D.rolled-other "round" s current next refl) (Stores.observed roundCell)))) roundFits) (run [] refl)

    abstract
      roll-ok : Run (roll c ctx a current) s next rolled
      roll-ok = link (exclude "devices" current) (λ _ → Roll.afterExclude) (run _ refl) $
        link (readSelf ctx) Roll.afterSelf (run _ refl) $
        link (readCount "device_epoch") (Roll.afterEpoch addr)
          (count-ok "device_epoch" (stored (trans (D.removed-other "device_epoch" s current refl) (Stores.observed epochCell)))) $
        link (cast "use_counter" 64 (suc (counter a))) (Roll.afterCounter addr epoch)
          (cast-ok "use_counter" (suc (counter a)) counterFits) $
        link (entryAt c addr a epoch (suc (counter a))) Roll.afterEntry
          (computed (D.entryAt-pure c addr a epoch (suc (counter a))) nextHash removed) $
        link (include "devices" next) (λ _ → return next) (run _ refl) (run [] refl)

      prefix-ok : ∀ k {t} → Run (k current) s next t → Run (D.LiveEntrySteps.program c ctx a k) s next t
      prefix-ok k rest = link (keyGuard c (key a) "device key has small order") (λ _ → L.afterGuard)
        (computed (D.keyGuard-pure c (key a) "device key has small order") usableKey s) $
        link (readSelf ctx) L.afterSelf (run _ refl) $
        link (readCount "device_epoch") (L.afterEpoch addr) (count-ok "device_epoch" epochCell) $
        link (entryAt c addr a epoch (counter a)) L.afterEntry
          (computed (D.entryAt-pure c addr a epoch (counter a)) currentHash s) $
        link (has "devices" current) (L.afterMember current) (run _ refl) $
        link (assert (member current (fields (cell "devices" s))) "unknown device entry") (λ _ → k current)
          (run [] (B.assert-runs "unknown device entry" currentLive s)) rest
        where module L = D.LiveEntrySteps c ctx a k

      authorised-ok : Run (authorise c ctx a digest) s next authorised
      authorised-ok = source-order c ctx a digest
        (prefix-ok (λ old → D.rollThenVerify c ctx a digest old >>= D.advance)
          (link (D.rollThenVerify c ctx a digest current) D.advance
            (link (roll c ctx a current) (λ v → check >> return v) roll-ok
              (link check (λ _ → return next) (sig rolled) (run [] refl))) advance-ok))
        (prefix-ok (λ old → D.verifyThenRoll c ctx a digest old >>= D.advance)
          (link (D.verifyThenRoll c ctx a digest current) D.advance
            (link check (λ _ → roll c ctx a current) (sig s) roll-ok) advance-ok))
        where
        check : M ⊤
        check = verify c a digest (verificationMessage c)
        sig : ∀ t → Run check t tt t
        sig = computed (B.verify-pure c a digest (verificationMessage c)) signed

    kept : ∀ k {v} → stringEqual k "devices" ≡ false → stringEqual k "auth_nonce" ≡ false →
      stringEqual k "round" ≡ false → Stores s k v → Stores authorised k v
    kept k d n b (stored found) = stored (trans (D.advanced-other k rolled (nat nonce) (nat round) n b)
      (trans (D.rolled-other k s current next d) found))

    flagFrame = frames-insert "pending_recovery" (bool false) authorised
    entryFrame = frames-insert "pending_entry" zero32 flagOff
    keyFrame = frames-insert "pending_recovery_pk" clearedKey entryOff
    deadlineFrame = frames-insert "pending_not_before" (nat 0) keyOff

    abstract
      cancel-ok : Run cancel authorised tt final
      cancel-ok = link (read "pending_recovery") (λ p → assert (flag p) "no recovery pending" >> resetRecord)
        (read-ok "pending_recovery" (kept "pending_recovery" refl refl refl pending)) $
        link (assert true "no recovery pending") (λ _ → resetRecord) (run [] refl) $
        link (write "pending_recovery" (bool false)) (λ _ → write "pending_entry" zero32 >> resetKey) (run _ refl) $
        link (write "pending_entry" zero32) (λ _ → resetKey) (run _ refl) $
        link (read "pending_recovery_pk") zeroKey (read-ok "pending_recovery_pk" hasKey) $
        link (lift (ecMul P jubjub pendingKey 0)) storeKey (run [] (cong (λ v → lift v entryOff) zeroMultiple)) $
        link (write "pending_recovery_pk" clearedKey) (λ _ → write "pending_not_before" (nat 0)) (run _ refl) (run _ refl)
        where
        storeKey : Value → M ⊤
        storeKey o = write "pending_recovery_pk" o >> write "pending_not_before" (nat 0)
        zeroKey : Value → M ⊤
        zeroKey pk = lift (ecMul P jubjub pk 0) >>= storeKey
        resetKey resetRecord : M ⊤
        resetKey = read "pending_recovery_pk" >>= zeroKey
        resetRecord = write "pending_recovery" (bool false) >> (write "pending_entry" zero32 >> resetKey)
        hasKey : Stores entryOff "pending_recovery_pk" pendingKey
        hasKey = stores-frames (frames-then flagFrame entryFrame) (kept "pending_recovery_pk" refl refl refl keyCell) (absent _)

      device-ok : Run (deviceCall c cancelRecovery ctx xs) s unit final
      device-ok = link (return none) Call.afterCoin (run [] refl) $
        link (return []) (Call.afterAtoms none) (run [] refl) $
        link (readSelf ctx) (Call.afterSelf none []) (run _ refl) $
        link (readCount "auth_nonce") (Call.afterNonce none [] addr) (count-ok "auth_nonce" nonceCell) $
        link (challengeAt c false (operationName cancelRecovery) addr a [] nonce) (Call.afterChallenge none)
          (computed (B.challengeAt-pure c false (operationName cancelRecovery) addr a [] nonce) challengeHash s) $
        link (authorise c ctx a digest) (Call.afterAuthorise none) authorised-ok $
        link (return next) (λ _ → cancel >> return unit) (run [] refl) $
        link cancel (λ _ → return unit) cancel-ok (run [] refl)

    admitted : dispatch ctx (request c xs) s ≡ deviceCall c cancelRecovery ctx xs s
    admitted rewrite named c xs | validInput | validEnvironment | validLedger = refl

  effects : List Effect
  effects = Run.journal device-ok

  committed : Account.Transition P ctx (request c xs) s (Account.committed unit effects) final
  committed = Account.transition (cong (Account.transaction s) (trans admitted (Run.execution device-ok)))

  cleared : Cleared final clearedKey
  cleared = record
    { flagCleared = stores-frames (frames-then entryFrame (frames-then keyFrame deadlineFrame))
        (written "pending_recovery" (bool false) authorised) (absent _)
    ; entryCleared = stores-frames (frames-then keyFrame deadlineFrame) (written "pending_entry" zero32 flagOff) (absent _)
    ; keyCleared = stores-frames deadlineFrame (written "pending_recovery_pk" clearedKey entryOff) (absent _)
    ; deadlineCleared = written "pending_not_before" (nat 0) keyOff }

ready-device-cancels : ∀ c ctx xs {s} (r : Ready c ctx xs s) → Signed c xs (Ready.digest r) →
  ∃ λ t → ∃ λ es → Account.Transition P ctx (request c xs) s (Account.committed unit es) t × Cleared t (Ready.clearedKey r)
ready-device-cancels c ctx xs {s} r signed = final , effects , committed , cleared
  where open Construction c ctx xs s r signed
