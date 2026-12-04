{-# OPTIONS --safe --without-K #-}

open import Conformance.FullAccountTypes

module Passport.SpendEffectQuiet (P : Primitives) where

open import Conformance.FullAccountBody P
open import Conformance.FullAccountCrypto P
import Conformance.FullAccountDeviceSecurityProof P as Device
open import Conformance.FullAccountGrant P
open import Conformance.FullAccountLayouts
import Conformance.FullAccountSignatureBindingProof P as Binding
open import Data.Bool.Base using (Bool; true; false; not; _∧_; _∨_; if_then_else_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_; take; drop)
open import Data.List.Properties using (++-identityʳ)
open import Data.Maybe.Base using (nothing; just)
open import Data.Nat.Base hiding (equal)
open import Data.Product.Base using (_×_; _,_)
open import Data.Unit.Base using (⊤; tt)
open import Passport.SpendEffect
open import Relation.Binary.PropositionalEquality hiding (inspect)

record Tracks {A : Set} (m : M A) (Q : A → List Movement → Set) : Set where
  field inspect : ∀ {s x t es} → m s ≡ accepted x t es → Q x (movements es)
open Tracks public

Quiet : ∀ {A} → M A → Set
Quiet m = Tracks m λ _ journal → journal ≡ []

rejected≢accepted : ∀ {A : Set} {error x t es} → rejected {A} error ≡ accepted x t es → ⊥
rejected≢accepted ()

track-bind : ∀ {A B : Set} {m : M A} {f : A → M B}
  {Q : A → List Movement → Set} {R : A → B → List Movement → Set} {S : B → List Movement → Set} →
  Tracks m Q → (∀ x → Tracks (f x) (R x)) →
  (∀ {x y es fs} → Q x es → R x y fs → S y (es ++ fs)) → Tracks (m >>= f) S
inspect (track-bind {m = m} {f} {S = S} first rest combine) {s} execution with m s in prefix
... | rejected _ = ⊥-elim (rejected≢accepted execution)
... | accepted x t es with f x t in suffix
... | rejected _ = ⊥-elim (rejected≢accepted execution)
... | accepted y u fs with execution
...   | refl = subst (S y) (sym (movements-++ es fs)) (combine (inspect first prefix) (inspect (rest x) suffix))

before : ∀ {A B : Set} {m : M A} {f : A → M B} {Q} →
  Quiet m → (∀ x → Tracks (f x) Q) → Tracks (m >>= f) Q
before first rest = track-bind first rest λ where refl next → next

after : ∀ {A B : Set} {m : M A} {f : A → M B} {Q : List Movement → Set} →
  Tracks m (λ _ → Q) → (∀ x → Quiet (f x)) → Tracks (m >>= f) (λ _ → Q)
after {Q = Q} first rest = track-bind first rest λ where
  {es = es} previous refl → subst Q (sym (++-identityʳ es)) previous

bind : ∀ {A B : Set} {m : M A} {f : A → M B} → Quiet m → (∀ x → Quiet (f x)) → Quiet (m >>= f)
bind = before

choice : ∀ {A : Set} b {m n : M A} {Q} → Tracks m Q → Tracks n Q → Tracks (if b then m else n) Q
choice true yes no = yes
choice false yes no = no

branch : ∀ {A : Set} b {m n : M A} → Quiet m → Quiet n → Quiet (if b then m else n)
branch b yes no = choice b yes no

pure : ∀ {A : Set} {m : M A} → Binding.Pure m → Quiet m
inspect (pure (Binding.pure (failure _) runs)) {s} execution with trans (sym (runs s)) execution
... | ()
inspect (pure (Binding.pure (success _) runs)) {s} execution with trans (sym (runs s)) execution
... | refl = refl

ret : ∀ {A : Set} (x : A) → Quiet (return x)
inspect (ret x) refl = refl

lifted : ∀ {A : Set} r → Quiet {A} (lift r)
lifted r = pure (Binding.lift-pure r)

guard : ∀ b message → Quiet (assert b message)
guard b message = pure (Binding.assert-pure b message)

bounded : ∀ label bits n → Quiet (cast label bits n)
inspect (bounded label bits n) execution with n <ᵇ 2 ^ bits
inspect (bounded label bits n) refl | true = refl
inspect (bounded label bits n) () | false

observed : ∀ k → Quiet (read k)
inspect (observed k) {s} execution with lookupCell k (ledger s)
inspect (observed k) () | nothing
inspect (observed k) refl | just _ = refl

counted : ∀ k → Quiet (readCount k)
counted k = bind (observed k) λ v → ret (number v)

membered : ∀ label k → Quiet (memberMap label k)
inspect (membered label k) refl = refl

looked : ∀ label k → Quiet (lookup label k)
inspect (looked label k) {s} execution with lookupMap k (fields (cell label s))
inspect (looked label k) () | nothing
inspect (looked label k) refl | just _ = refl

setMembered : ∀ label k → Quiet (has label k)
inspect (setMembered label k) refl = refl

written : ∀ label v → Quiet (write label v)
inspect (written label v) refl = refl

inserted : ∀ label k v → Quiet (insert label k v)
inspect (inserted label k v) refl = refl

included : ∀ label k → Quiet (include label k)
inspect (included label k) refl = refl

excluded : ∀ label k → Quiet (exclude label k)
inspect (excluded label k) refl = refl

cleared : ∀ label → Quiet (clear label)
inspect (cleared label) refl = refl

write-count : ∀ label bits n → Quiet (writeCount label bits n)
write-count label bits n = bind (bounded label bits n) λ v → written label (nat v)

bumped : ∀ label bits → Quiet (bump label bits)
bumped label bits = bind (counted label) λ n → write-count label bits (suc n)

emitted : ∀ e → Tracks (emit e) (λ _ journal → journal ≡ movement e)
inspect (emitted e) refl = ++-identityʳ (movement e)

selected : ∀ ctx color → Tracks (held ctx color) (λ coin journal → coin ≡ heldCoin ctx × journal ≡ [])
inspect (selected ctx color) refl = refl , refl

self-read : ∀ ctx → Quiet (readSelf ctx)
inspect (self-read ctx) refl = refl

caller-read : ∀ ctx → Quiet (readCaller ctx)
inspect (caller-read ctx) refl = refl

less-read : ∀ ctx deadline → Quiet (readTimeLess ctx deadline)
inspect (less-read ctx deadline) refl = refl

greater-read : ∀ ctx deadline → Quiet (readTimeGreater ctx deadline)
inspect (greater-read ctx deadline) refl = refl

credit-quiet : ∀ color amount → Quiet (credit color amount)
credit-quiet color amount = bind (membered "unshielded_balances" color) λ present → branch present
  (bind (looked "unshielded_balances" color) λ old →
    bind (bounded "unshielded_balances" 128 (number old + amount)) λ n →
    inserted "unshielded_balances" color (nat n))
  (inserted "unshielded_balances" color (nat amount))

debit-quiet : ∀ color amount → Quiet (debit color amount)
debit-quiet color amount = bind (membered "unshielded_balances" color) λ present →
  bind (guard present "no balance for color") λ _ →
  bind (looked "unshielded_balances" color) λ old →
  bind (guard (amount ≤ᵇ number old) "insufficient balance") λ _ →
  bind (bounded "unshielded_balances" 128 (number old ∸ amount)) λ n →
  inserted "unshielded_balances" color (nat n)

inbox : ∀ entry → Quiet (inboxAppend entry)
inbox entry = bind (counted "inbox_count") λ count →
  bind (inserted "inbox" (nat count) entry) λ _ → bumped "inbox_count" 64

entry-quiet : ∀ c ctx a epoch count → Quiet (entry c ctx a epoch count)
entry-quiet c ctx a epoch count = bind (self-read ctx) λ addr → pure (Device.entryAt-pure c addr a epoch count)

challenge-quiet : ∀ c grant operation ctx a args nonce → Quiet (challenge c grant operation ctx a args nonce)
challenge-quiet c grant operation ctx a args nonce = bind (self-read ctx) λ addr →
  pure (Binding.challengeAt-pure c grant operation addr a args nonce)

roll-quiet : ∀ c ctx a old → Quiet (roll c ctx a old)
roll-quiet c ctx a old = bind (excluded "devices" old) λ _ →
  bind (self-read ctx) λ addr →
  bind (counted "device_epoch") λ epoch →
  bind (bounded "use_counter" 64 (suc (counter a))) λ count →
  bind (pure (Device.entryAt-pure c addr a epoch count)) λ next →
  bind (included "devices" next) λ _ → ret next

ordered-program : Curve → Context → Auth → Value → Value → M Value
ordered-program p256 ctx a h old = verify p256 a h "invalid WebAuthn signature" >> roll p256 ctx a old
ordered-program c ctx a h old = roll c ctx a old >>= λ next → verify c a h "invalid signature" >> return next

ordered-quiet : ∀ c ctx a h old → Quiet (ordered-program c ctx a h old)
ordered-quiet p256 ctx a h old = bind (pure (Binding.verify-pure p256 a h "invalid WebAuthn signature")) λ _ →
  roll-quiet p256 ctx a old
ordered-quiet jubjub ctx a h old = bind (roll-quiet jubjub ctx a old) λ next →
  bind (pure (Binding.verify-pure jubjub a h "invalid signature")) λ _ → ret next
ordered-quiet k256 ctx a h old = bind (roll-quiet k256 ctx a old) λ next →
  bind (pure (Binding.verify-pure k256 a h "invalid signature")) λ _ → ret next

authorise-program : Curve → Context → Auth → Value → M Value
authorise-program c ctx a h = do
  keyGuard c (key a) "device key has small order"
  addr ← readSelf ctx
  epoch ← readCount "device_epoch"
  old ← entryAt c addr a epoch (counter a)
  known ← has "devices" old
  assert known "unknown device entry"
  next ← ordered-program c ctx a h old
  bump "auth_nonce" 64
  bump "round" 64
  return next

authorise-program-equal : ∀ c ctx a h → authorise-program c ctx a h ≡ authorise c ctx a h
authorise-program-equal jubjub ctx a h = refl
authorise-program-equal k256 ctx a h = refl
authorise-program-equal p256 ctx a h = refl

authorise-program-quiet : ∀ c ctx a h → Quiet (authorise-program c ctx a h)
authorise-program-quiet c ctx a h = bind (pure (Device.keyGuard-pure c (key a) "device key has small order")) λ _ →
  bind (self-read ctx) λ addr →
  bind (counted "device_epoch") λ epoch →
  bind (pure (Device.entryAt-pure c addr a epoch (counter a))) λ old →
  bind (setMembered "devices" old) λ known →
  bind (guard known "unknown device entry") λ _ →
  bind (ordered-quiet c ctx a h old) λ next →
  bind (bumped "auth_nonce" 64) λ _ →
  bind (bumped "round" 64) λ _ → ret next

authorise-quiet : ∀ c ctx a h → Quiet (authorise c ctx a h)
authorise-quiet c ctx a h = subst Quiet (authorise-program-equal c ctx a h) (authorise-program-quiet c ctx a h)

nonce-quiet : ∀ change nonce → Quiet (evolveNonce change nonce)
nonce-quiet change nonce = bind (lifted (degradeToTransient P nonce)) λ degraded →
  bind (lifted (transientHash P _)) λ evolved → lifted (upgradeFromTransient P evolved)

revoke-quiet : ∀ id → Quiet (revoke id)
revoke-quiet id = bind (membered "grants" id) λ present →
  bind (guard present "unknown grant") λ _ →
  bind (looked "grants" id) λ old →
  bind (guard (flag (grantActive old)) "grant not live") λ _ →
  inserted "grants" id (tuple (take 7 (fields old) ++ (bool false ∷ grantScope old ∷ [])))

cancel-quiet : Quiet cancel
cancel-quiet = bind (observed "pending_recovery") λ pending →
  bind (guard (flag pending) "no recovery pending") λ _ →
  bind (written "pending_recovery" (bool false)) λ _ →
  bind (written "pending_entry" zero32) λ _ →
  bind (observed "pending_recovery_pk") λ pk →
  bind (lifted (ecMul P jubjub pk 0)) λ o →
  bind (written "pending_recovery_pk" o) λ _ → written "pending_not_before" (nat 0)

publish-quiet : ∀ xs → Quiet (publish xs)
publish-quiet xs = bind (observed "pending_recovery") λ pending →
  bind (guard (not (flag pending)) "recovery pending; cancel first") λ _ →
  bind (guard (1 ≤ᵇ number (x 6)) "phi must not be empty") λ _ →
  bind (guard (number (x 6) ≤ᵇ 4) "phi length out of range") λ _ →
  bind (branch (number (x 6) <ᵇ 2) (guard (number (x 3) ≡ᵇ 0) "unused phi slot 2 not zero") (ret tt)) λ _ →
  bind (branch (number (x 6) <ᵇ 3) (guard (number (x 4) ≡ᵇ 0) "unused phi slot 3 not zero") (ret tt)) λ _ →
  bind (branch (number (x 6) <ᵇ 4) (guard (number (x 5) ≡ᵇ 0) "unused phi slot 4 not zero") (ret tt)) λ _ →
  bind (guard (not (equal (x 1) zero32)) "session nonce is zero") λ _ →
  bind (observed "recovery_session") λ session →
  bind (guard (not (equal (x 1) session)) "session nonce reused") λ _ →
  bind (observed "recovery_pk") λ pk →
  bind (guard (not (equal (x 0) pk)) "recovery commitment reused") λ _ →
  bind (pure (Device.requireRecoveryKey-pure (x 0))) λ _ →
  bind (written "recovery_pk" (x 0)) λ _ →
  bind (written "recovery_session" (x 1)) λ _ →
  bind (inserted "recovery_phi" (nat 1) (x 2)) λ _ →
  bind (inserted "recovery_phi" (nat 2) (x 3)) λ _ →
  bind (inserted "recovery_phi" (nat 3) (x 4)) λ _ →
  bind (inserted "recovery_phi" (nat 4) (x 5)) λ _ →
  bind (written "recovery_phi_len" (x 6)) λ _ →
  bind (written "recovery_wrap" (x 7)) λ _ → written "recovery_version" (nat 1)
  where x = λ n → get n xs

issueWith-quiet : ∀ xs caller′ → Quiet (Device.issueWith xs caller′)
issueWith-quiet xs caller′ = bind (membered "grants" A.id) λ present →
  bind (branch present
    (bind (looked "grants" A.id) λ old →
      branch (flag (grantActive old))
        (bind (observed "device_epoch") λ epoch →
          branch (equal (grantEpoch old) epoch)
            (bind (observed "grant_generation") λ generation →
              guard (not (equal (grantGeneration old) generation)) "grant already active")
            (ret tt))
        (ret tt))
    (ret tt)) λ _ →
  bind (guard (spend ∨ readFlag) "empty scope") λ _ →
  bind (guard (spend ∨ not (Device.isSome′ caller′)) "read-only grant cannot restrict caller") λ _ →
  bind (guard (not (flag A.withdrawShielded ∨ flag A.withdrawToContract) ∨ readFlag) "shielded spend requires read") λ _ →
  bind (guard (number A.perCallCap ≤ᵇ number A.cap) "per-call cap above cap") λ _ →
  bind (guard (not spend ∨ (0 <ᵇ number A.cap)) "spend without cap") λ _ →
  bind (guard (not spend ∨ (number A.perCallCap ≤ᵇ number A.maxCoinValue)) "coin bound below per-call cap") λ _ →
  bind (guard (not readFlag ∨ not (equal A.readKeyHash zero32)) "read without delegate key") λ _ →
  bind (guard ((number A.windowLength ≡ᵇ 0) ∧ (number A.windowCap ≡ᵇ 0)) "window bounds reserved") λ _ →
  bind (guard (spend ∨ (equal A.color zero32 ∧ (number A.recipientKind ≡ᵇ 0) ∧ equal A.recipient zero32 ∧
    (number A.maxCoinValue ≡ᵇ 0) ∧ (number A.perCallCap ≡ᵇ 0) ∧ (number A.cap ≡ᵇ 0))) "read-only grant carries object fields") λ _ →
  bind (observed "device_epoch") λ epoch →
  bind (observed "grant_generation") λ generation →
  bind (observed "auth_nonce") λ issued →
  bind (pure (Device.spentCommit-pure A.salt 0)) λ spent →
  bind (pure (Device.objectCommit-pure A.salt A.color A.recipientKind A.recipient A.maxCoinValue)) λ object →
  bind (pure (Device.rpCommit-pure A.salt A.rpIdHash)) λ rp →
  bind (pure (Device.callerCommit-pure A.salt caller′)) λ caller →
  inserted "grants" A.id (tuple (epoch ∷ generation ∷ issued ∷ nat 0 ∷ spent ∷ nat 0 ∷ nat 0 ∷ bool true ∷
    tuple (A.withdrawUnshielded ∷ A.withdrawShielded ∷ A.withdrawToContract ∷ A.readFlag ∷ object ∷
      A.perCallCap ∷ A.cap ∷ A.expiresAt ∷ rp ∷ A.readKeyHash ∷ nat 0 ∷ nat 0 ∷ caller ∷ []) ∷ []))
  where
  module A = IssueArguments xs
  spend = flag A.withdrawUnshielded ∨ flag A.withdrawShielded ∨ flag A.withdrawToContract
  readFlag = flag A.readFlag

issue-quiet : ∀ xs → Quiet (issue xs)
issue-quiet xs with get 16 xs
... | none = issueWith-quiet xs none
... | some v = issueWith-quiet xs (some v)
... | tuple (bool b ∷ v ∷ []) = issueWith-quiet xs (tuple (bool b ∷ v ∷ []))
... | nat n = issueWith-quiet xs (nat n)
... | bool b = issueWith-quiet xs (bool b)
... | bytes bs = issueWith-quiet xs (bytes bs)
... | tuple [] = issueWith-quiet xs (tuple [])
... | tuple (nat n ∷ vs) = issueWith-quiet xs (tuple (nat n ∷ vs))
... | tuple (bool b ∷ []) = issueWith-quiet xs (tuple (bool b ∷ []))
... | tuple (bool b ∷ v ∷ w ∷ vs) = issueWith-quiet xs (tuple (bool b ∷ v ∷ w ∷ vs))
... | tuple (bytes bs ∷ vs) = issueWith-quiet xs (tuple (bytes bs ∷ vs))
... | tuple (tuple ws ∷ vs) = issueWith-quiet xs (tuple (tuple ws ∷ vs))
... | tuple (none ∷ vs) = issueWith-quiet xs (tuple (none ∷ vs))
... | tuple (some w ∷ vs) = issueWith-quiet xs (tuple (some w ∷ vs))

activate-quiet : ∀ c ctx a salt → Quiet (activate c ctx a salt)
activate-quiet c ctx a salt = bind (observed "booted") λ booted →
  bind (guard (not (flag booted)) "already activated") λ _ →
  bind (pure (Device.keyGuard-pure c (key a) "device key has small order")) λ _ →
  bind (pure (Device.bootCommit-pure c a salt)) λ commitment →
  bind (observed "boot") λ boot →
  bind (guard (equal commitment boot) "boot commitment mismatch") λ _ →
  bind (self-read ctx) λ addr →
  bind (counted "device_epoch") λ epoch →
  bind (pure (Device.entryAt-pure c addr a epoch 0)) λ initial →
  bind (included "devices" initial) λ _ →
  bind (written "device_count" (nat 1)) λ _ →
  bind (written "booted" (bool true)) λ _ →
  bind (written "boot" zero32) λ _ →
  bind (bumped "round" 64) λ _ → ret unit

submit-quiet : ∀ ctx xs → Quiet (submit ctx xs)
submit-quiet ctx xs = bind (observed "pending_recovery") λ pending →
  bind (guard (not (flag pending)) "recovery already pending") λ _ →
  bind (counted "device_epoch") λ epoch →
  bind (guard (number A.epoch ≡ᵇ epoch) "stale epoch") λ _ →
  bind (counted "auth_nonce") λ nonce →
  bind (guard (number A.authNonce ≡ᵇ nonce) "stale authorisation nonce") λ _ →
  bind (observed "recovery_pk") λ pk →
  bind (pure (Device.requireRecoveryKey-pure pk)) λ _ →
  bind (pure (Device.requireRecoveryKey-pure A.successorKey)) λ _ →
  bind (pure (Device.requireRecoveryKey-pure A.nextRecoveryKey)) λ _ →
  bind (observed "recovery_pk") λ currentPk →
  bind (guard (not (equal A.nextRecoveryKey currentPk)) "recovery commitment reused") λ _ →
  bind (counted "device_epoch") λ currentEpoch →
  bind (bounded "device_epoch" 32 (suc currentEpoch)) λ postEpoch →
  bind (self-read ctx) λ addr →
  bind (observed "recovery_pk") λ signingPk →
  bind (counted "auth_nonce") λ signingNonce →
  bind (pure (Binding.hashTag-pure "midnight:account:recovery:submit:v1")) λ dst →
  bind (pure (Binding.hash-pure (b32 dst ∷ contract addr ∷ jub signingPk ∷ jub A.recoveryR ∷
    jub A.successorKey ∷ jub A.successorR ∷ jub A.nextRecoveryKey ∷ u32 (nat postEpoch) ∷
    u64 (nat signingNonce) ∷ u64 A.nowBound ∷ u64 A.grindNonce ∷ []))) λ h →
  bind (observed "recovery_pk") λ verifyingPk →
  bind (pure (Binding.SchnorrRun.state-free verifyingPk A.recoveryR A.recoveryS h "invalid recovery signature")) λ _ →
  bind (pure (Binding.SchnorrRun.state-free A.successorKey A.successorR A.successorS h "invalid successor co-signature")) λ _ →
  bind (greater-read ctx (number A.nowBound)) λ past →
  bind (guard (not past) "now bound is in the past") λ _ →
  bind (written "pending_recovery" (bool true)) λ _ →
  bind (entry-quiet jubjub ctx (auth A.successorKey 0 none none 0 0 none none none) postEpoch 0) λ successor →
  bind (written "pending_entry" successor) λ _ →
  bind (written "pending_recovery_pk" A.nextRecoveryKey) λ _ →
  bind (counted "veto_window") λ window →
  bind (write-count "pending_not_before" 64 (number A.nowBound + window)) λ _ →
  bind (bumped "round" 64) λ _ → ret unit
  where module A = SubmitArguments xs

finalise-quiet : ∀ ctx → Quiet (finalise ctx)
finalise-quiet ctx = bind (observed "pending_recovery") λ pending →
  bind (guard (flag pending) "no recovery pending") λ _ →
  bind (counted "pending_not_before") λ deadline →
  bind (less-read ctx deadline) λ early →
  bind (guard (not early) "veto window still open") λ _ →
  bind (observed "pending_recovery_pk") λ pk →
  bind (pure (Device.requireRecoveryKey-pure pk)) λ _ →
  bind (bumped "device_epoch" 32) λ _ →
  bind (cleared "devices") λ _ →
  bind (observed "pending_entry") λ successor →
  bind (included "devices" successor) λ _ →
  bind (written "device_count" (nat 1)) λ _ →
  bind (observed "pending_recovery_pk") λ installingPk →
  bind (written "recovery_pk" installingPk) λ _ →
  bind (written "recovery_phi_len" (nat 0)) λ _ →
  bind (written "pending_recovery" (bool false)) λ _ →
  bind (written "pending_entry" zero32) λ _ →
  bind (observed "pending_recovery_pk") λ clearingPk →
  bind (lifted (ecMul P jubjub clearingPk 0)) λ o →
  bind (written "pending_recovery_pk" o) λ _ →
  bind (written "pending_not_before" (nat 0)) λ _ →
  bind (bumped "auth_nonce" 64) λ _ →
  bind (bumped "round" 64) λ _ → ret unit

record-quiet : ∀ g → Quiet (validateGrantRecord g)
record-quiet g = bind (guard (flag (grantActive g)) "grant revoked") λ _ →
  bind (observed "device_epoch") λ epoch →
  bind (guard (equal (grantEpoch g) epoch) "grant epoch stale") λ _ →
  bind (observed "grant_generation") λ generation →
  guard (equal (grantGeneration g) generation) "grant generation stale"

id-quiet : ∀ c ctx ga → Quiet (grantId c ctx ga)
id-quiet jubjub ctx ga = bind (self-read ctx) λ addr →
  bind (pure (Binding.keyAtoms-pure jubjub (key (authorisation ga)))) λ ks →
  pure (Binding.hash-pure (b32 (pad 32 "midnight:account:grant:id:v1") ∷ contract addr ∷
    (ks ++ (b32 (origin ga) ∷ u8 (nat (slot ga)) ∷ []))))
id-quiet k256 ctx ga = bind (self-read ctx) λ addr →
  bind (pure (Binding.keyAtoms-pure k256 (key (authorisation ga)))) λ ks →
  pure (Binding.hash-pure (b32 (pad 32 "midnight:account:grant:id:k1:v1") ∷ contract addr ∷
    (ks ++ (u8 (nat (envelope (authorisation ga))) ∷ b32 (origin ga) ∷ u8 (nat (slot ga)) ∷ []))))
id-quiet p256 ctx ga = bind (self-read ctx) λ addr →
  bind (pure (Binding.keyAtoms-pure p256 (key (authorisation ga)))) λ ks →
  pure (Binding.hash-pure (b32 (pad 32 "midnight:account:grant:id:r1:v1") ∷ contract addr ∷
    (ks ++ (b32 (origin ga) ∷ u8 (nat (slot ga)) ∷ []))))

grant-guard : Curve → GrantAuth → M ⊤
grant-guard jubjub ga = requireSmallOrderFree (key (authorisation ga)) "grantee key has small order"
grant-guard k256 ga = assert (envelope (authorisation ga) ≡ᵇ 0) "envelope not admitted for a spend grant" >>
  requireK256Key (key (authorisation ga))
grant-guard p256 ga = hash (b32 (pad 32 "midnight:account:grant:origin:v1") ∷
  ("Bytes<21>" , at 1 (policy (authorisation ga))) ∷ []) >>= λ originHash →
  assert (equal originHash (origin ga)) "grant origin mismatch"

grant-guard-quiet : ∀ c ga → Quiet (grant-guard c ga)
grant-guard-quiet jubjub ga = pure (Device.keyGuard-pure jubjub (key (authorisation ga)) "grantee key has small order")
grant-guard-quiet k256 ga = bind (guard (envelope (authorisation ga) ≡ᵇ 0) "envelope not admitted for a spend grant") λ _ →
  pure (Device.keyGuard-pure k256 (key (authorisation ga)) "device key is the point at infinity")
grant-guard-quiet p256 ga = bind (pure (Binding.hash-pure _)) λ originHash →
  guard (equal originHash (origin ga)) "grant origin mismatch"

grant-rp : Curve → GrantAuth → Value → M ⊤
grant-rp p256 ga scope = rpCommit (salt ga) (at 0 (policy (authorisation ga))) >>= λ commitment →
  assert (equal commitment (scopeRPCommitment scope)) "grant RP mismatch"
grant-rp _ ga scope = return tt

grant-rp-quiet : ∀ c ga scope → Quiet (grant-rp c ga scope)
grant-rp-quiet jubjub ga scope = ret tt
grant-rp-quiet k256 ga scope = ret tt
grant-rp-quiet p256 ga scope = bind (pure (Device.rpCommit-pure (salt ga) (at 0 (policy (authorisation ga))))) λ commitment →
  guard (equal commitment (scopeRPCommitment scope)) "grant RP mismatch"

authenticate-program : Curve → Context → GrantAuth → M (Value × Value)
authenticate-program c ctx ga = do
  grant-guard c ga
  id ← grantId c ctx ga
  present ← memberMap "grants" id
  assert present "unknown grant"
  g ← lookup "grants" id
  validateGrantRecord g
  (if number (scopeExpiresAt (grantScope g)) ≡ᵇ 0 then return tt else
    (readTimeLess ctx (number (scopeExpiresAt (grantScope g))) >>= λ beforeExpiry → assert beforeExpiry "grant expired"))
  grant-rp c ga (grantScope g)
  return (id , g)

authenticate-program-equal : ∀ c ctx ga → authenticate-program c ctx ga ≡ authenticateGrant c ctx ga
authenticate-program-equal jubjub ctx ga = refl
authenticate-program-equal k256 ctx ga = refl
authenticate-program-equal p256 ctx ga = refl

authenticate-program-quiet : ∀ c ctx ga → Quiet (authenticate-program c ctx ga)
authenticate-program-quiet c ctx ga = bind (grant-guard-quiet c ga) λ _ →
  bind (id-quiet c ctx ga) λ id →
  bind (membered "grants" id) λ present →
  bind (guard present "unknown grant") λ _ →
  bind (looked "grants" id) λ g →
  bind (record-quiet g) λ _ →
  bind (branch (number (scopeExpiresAt (grantScope g)) ≡ᵇ 0) (ret tt)
    (bind (less-read ctx (number (scopeExpiresAt (grantScope g)))) λ beforeExpiry →
      guard beforeExpiry "grant expired")) λ _ →
  bind (grant-rp-quiet c ga (grantScope g)) λ _ → ret (id , g)

authenticate-quiet : ∀ c ctx ga → Quiet (authenticateGrant c ctx ga)
authenticate-quiet c ctx ga = subst Quiet (authenticate-program-equal c ctx ga) (authenticate-program-quiet c ctx ga)

caller-program : GrantAuth → Value → Value → M ⊤
caller-program ga scope none = assert false "grant requires a contract caller"
caller-program ga scope (some (tuple (bool isContract ∷ address ∷ []))) =
  assert isContract "grant requires a contract caller" >>
  (callerCommit (salt ga) (some address) >>= λ commitment →
    assert (equal commitment (scopeCallerCommitment scope)) "grant caller mismatch")
caller-program ga scope _ = abort (decoding "kernel.caller")

caller-program-quiet : ∀ ga scope caller → Quiet (caller-program ga scope caller)
caller-program-quiet ga scope none = guard false "grant requires a contract caller"
caller-program-quiet ga scope (some (tuple (bool isContract ∷ address ∷ []))) =
  bind (guard isContract "grant requires a contract caller") λ _ →
  bind (pure (Device.callerCommit-pure (salt ga) (some address))) λ commitment →
  guard (equal commitment (scopeCallerCommitment scope)) "grant caller mismatch"
inspect (caller-program-quiet ga scope (nat _)) ()
inspect (caller-program-quiet ga scope (bool _)) ()
inspect (caller-program-quiet ga scope (bytes _)) ()
inspect (caller-program-quiet ga scope (tuple _)) ()
inspect (caller-program-quiet ga scope (some (nat _))) ()
inspect (caller-program-quiet ga scope (some (bool _))) ()
inspect (caller-program-quiet ga scope (some (bytes _))) ()
inspect (caller-program-quiet ga scope (some none)) ()
inspect (caller-program-quiet ga scope (some (some _))) ()
inspect (caller-program-quiet ga scope (some (tuple []))) ()
inspect (caller-program-quiet ga scope (some (tuple (nat _ ∷ _)))) ()
inspect (caller-program-quiet ga scope (some (tuple (bytes _ ∷ _)))) ()
inspect (caller-program-quiet ga scope (some (tuple (tuple _ ∷ _)))) ()
inspect (caller-program-quiet ga scope (some (tuple (none ∷ _)))) ()
inspect (caller-program-quiet ga scope (some (tuple (some _ ∷ _)))) ()
inspect (caller-program-quiet ga scope (some (tuple (bool _ ∷ [])))) ()
inspect (caller-program-quiet ga scope (some (tuple (bool _ ∷ _ ∷ _ ∷ _)))) ()

caller-quiet : ∀ ctx ga scope → Quiet (checkCaller ctx ga scope)
inspect (caller-quiet ctx ga scope) execution with not (equal (scopeCallerCommitment scope) zero32)
inspect (caller-quiet ctx ga scope) execution | false = inspect (ret tt) execution
inspect (caller-quiet ctx ga scope) execution | true with caller ctx
... | some (tuple (bool isContract ∷ address ∷ [])) = inspect
  (bind (emitted (contextRead "caller" (some (tuple (bool isContract ∷ address ∷ []))))) λ _ →
    caller-program-quiet ga scope (some (tuple (bool isContract ∷ address ∷ [])))) execution
... | none = ⊥-elim (rejected≢accepted execution)
... | nat _ = ⊥-elim (rejected≢accepted execution)
... | bool _ = ⊥-elim (rejected≢accepted execution)
... | bytes _ = ⊥-elim (rejected≢accepted execution)
... | tuple _ = ⊥-elim (rejected≢accepted execution)
... | some (nat _) = ⊥-elim (rejected≢accepted execution)
... | some (bool _) = ⊥-elim (rejected≢accepted execution)
... | some (bytes _) = ⊥-elim (rejected≢accepted execution)
... | some none = ⊥-elim (rejected≢accepted execution)
... | some (some _) = ⊥-elim (rejected≢accepted execution)
... | some (tuple []) = ⊥-elim (rejected≢accepted execution)
... | some (tuple (nat _ ∷ _)) = ⊥-elim (rejected≢accepted execution)
... | some (tuple (bytes _ ∷ _)) = ⊥-elim (rejected≢accepted execution)
... | some (tuple (tuple _ ∷ _)) = ⊥-elim (rejected≢accepted execution)
... | some (tuple (none ∷ _)) = ⊥-elim (rejected≢accepted execution)
... | some (tuple (some _ ∷ _)) = ⊥-elim (rejected≢accepted execution)
... | some (tuple (bool _ ∷ [])) = ⊥-elim (rejected≢accepted execution)
... | some (tuple (bool _ ∷ _ ∷ _ ∷ _)) = ⊥-elim (rejected≢accepted execution)

scope-quiet : ∀ op ctx ga xs coin g → Quiet (scopeCheck op ctx ga xs coin g)
scope-quiet op ctx ga xs coin g =
  bind (guard (flag (scopeAllows op scope)) "operation not in scope") λ _ →
  bind (caller-quiet ctx ga scope) λ _ →
  bind (pure (Device.objectCommit-pure (salt ga) (if shielded op then at 1 coin else get 0 xs)
    (recipientKind ga) (pinnedRecipient ga) (nat (maxCoinValue ga)))) λ object →
  bind (guard (equal object (scopeObjectCommitment scope)) "scope object mismatch") λ _ →
  bind (guard (amountOf op xs ≤ᵇ number (scopePerCallCap scope)) "amount above per-call cap") λ _ →
  bind (pure (Device.spentCommit-pure (salt ga) (spentPrev ga))) λ opening →
  bind (guard (equal opening (grantSpentCommitment g)) "spent opening mismatch") λ _ →
  bind (guard (spentPrev ga + amountOf op xs ≤ᵇ number (scopeCap scope)) "cumulative cap exceeded") λ _ →
  bind (bounded "new_spent" 128 (spentPrev ga + amountOf op xs)) λ spent →
  bind (guard ((number (recipientKind ga) ≡ᵇ 0) ∨
    ((number (recipientKind ga) ≡ᵇ thisKind op) ∧ equal (pinnedRecipient ga) (recipientOf op xs))) "recipient not admitted by pin") λ _ →
  ret spent
  where scope = grantScope g

settle-quiet : ∀ c ga id g h spent → Quiet (settle c ga id g h spent)
settle-quiet c ga id g h spent = bind (pure (Binding.verify-pure c (authorisation ga) h "invalid grant signature")) λ _ →
  bind (bounded "grant nonce" 64 (suc (number (grantNonce g)))) λ nonce →
  bind (pure (Device.spentCommit-pure (salt ga) spent)) λ commitment →
  bind (inserted "grants" id (tuple (take 3 (fields g) ++
    (nat nonce ∷ commitment ∷ drop 5 (fields g))))) λ _ → bumped "round" 64
body-quiet : ∀ op ctx xs coin callerEntry → (op ≡ withdrawUnshielded → ⊥) →
  (op ≡ withdrawShielded → ⊥) → (op ≡ withdrawToContract → ⊥) → Quiet (body op ctx xs coin callerEntry)
body-quiet withdrawUnshielded _ _ _ _ no _ _ = ⊥-elim (no refl)
body-quiet withdrawShielded _ _ _ _ _ no _ = ⊥-elim (no refl)
body-quiet withdrawToContract _ _ _ _ _ _ no = ⊥-elim (no refl)
body-quiet appendInbox ctx xs coin e _ _ _ = bind (inbox (get 0 xs)) λ _ → ret unit
body-quiet rotateEncKey ctx xs coin e _ _ _ = bind (written "enc_key" (get 0 xs)) λ _ → ret unit
body-quiet addDevice ctx xs coin e _ _ _ = bind (setMembered "devices" (get 0 xs)) λ present →
  bind (guard (not present) "device entry already present") λ _ →
  bind (included "devices" (get 0 xs)) λ _ →
  bind (bumped "device_count" 8) λ _ → ret unit
body-quiet removeDevice ctx xs coin e _ _ _ = bind (counted "device_count") λ count →
  bind (guard (1 <ᵇ count) "cannot remove last device") λ _ →
  bind (guard (not (equal (get 0 xs) e)) "cannot remove the authorising device") λ _ →
  bind (setMembered "devices" (get 0 xs)) λ present →
  bind (guard present "unknown device entry") λ _ →
  bind (excluded "devices" (get 0 xs)) λ _ →
  bind (counted "device_count") λ current →
  bind (write-count "device_count" 8 (current ∸ 1)) λ _ → ret unit
body-quiet issueGrant ctx xs coin e _ _ _ = bind (issue-quiet xs) λ _ → ret unit
body-quiet revokeGrant ctx xs coin e _ _ _ = bind (revoke-quiet (get 0 xs)) λ _ → ret unit
body-quiet revokeAllGrants ctx xs coin e _ _ _ = bind (bind (bumped "grant_generation" 32) λ _ → cleared "grants") λ _ → ret unit
body-quiet publishRecovery ctx xs coin e _ _ _ = bind (publish-quiet xs) λ _ → ret unit
body-quiet cancelRecovery ctx xs coin e _ _ _ = bind cancel-quiet λ _ → ret unit
