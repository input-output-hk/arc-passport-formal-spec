{-# OPTIONS --safe --without-K #-}

open import Conformance.FullAccountTypes

module Passport.SpendEffectDispatch (P : Primitives) where

import Conformance.FullAccount as Model
open import Conformance.FullAccountBody P
open import Conformance.FullAccountCrypto P
import Conformance.FullAccountDeviceSecurityProof P as Device
open import Conformance.FullAccountGrant P
open import Conformance.FullAccountLayouts
open import Conformance.FullAccountRecoverySecurityHelpers P using (module GrantPrefix)
import Conformance.FullAccountSignatureBindingProof P as Binding
open import Data.Bool.Base using (true; false; if_then_else_)
open import Data.List.Base using ([]; _∷_; map)
open import Data.Nat.Base using (suc; _≤ᵇ_)
open import Data.Product.Base using (_×_; _,_)
open import Data.Unit.Base using (tt)
open import Passport.SpendEffect
open import Passport.SpendEffectJournal P
open import Passport.SpendEffectQuiet P
open import Relation.Binary.PropositionalEquality hiding (inspect)

open Model.AccountSemantics P
open JournalShape P

private
  read-coin : ∀ op ctx xs → Tracks (readWithdrawalCoin op ctx xs)
    (λ coin journal → coin ≡ grantCoin op ctx × journal ≡ [])
  read-coin op ctx xs = choose (shielded op)
    where
    choose : ∀ b → Tracks (if b then held ctx (WithdrawShieldedArguments.color xs) else return none)
      (λ coin journal → coin ≡ (if b then heldCoin ctx else none) × journal ≡ [])
    choose true = selected ctx (WithdrawShieldedArguments.color xs)
    inspect (choose false) refl = refl , refl

  caller-entry : ∀ c op ctx a cached → Quiet (callerEntryAfter c op ctx a cached)
  caller-entry c removeDevice ctx a cached = bind (self-read ctx) λ addr →
    bind (counted "device_epoch") λ epoch →
    bind (bounded "use_counter" 64 (suc (counter a))) λ count → pure (Device.entryAt-pure c addr a epoch count)
  caller-entry c withdrawUnshielded ctx a cached = ret cached
  caller-entry c withdrawShielded ctx a cached = ret cached
  caller-entry c withdrawToContract ctx a cached = ret cached
  caller-entry c appendInbox ctx a cached = ret cached
  caller-entry c rotateEncKey ctx a cached = ret cached
  caller-entry c addDevice ctx a cached = ret cached
  caller-entry c issueGrant ctx a cached = ret cached
  caller-entry c revokeGrant ctx a cached = ret cached
  caller-entry c revokeAllGrants ctx a cached = ret cached
  caller-entry c publishRecovery ctx a cached = ret cached
  caller-entry c cancelRecovery ctx a cached = ret cached

device-journal : ∀ c op ctx xs → Tracks (deviceCall c op ctx xs)
  (λ _ → operationJournal op ctx (deviceArguments op xs) (grantCoin op ctx))
device-journal c op ctx xs = known-before (read-coin op ctx ys)
  (before (pure (Device.operationAtoms-pure op ys coin)) λ atoms →
   before (self-read ctx) λ addr →
   before (counted "auth_nonce") λ nonce →
   before (pure (Binding.challengeAt-pure c false (operationName op) addr a atoms nonce)) λ h →
   before (authorise-quiet c ctx a h) λ postEntry →
   before (caller-entry c op ctx a postEntry) λ callerEntry → body-journal op ctx ys coin callerEntry)
  where
  ys = deviceArguments op xs
  a = deviceAuth c op xs
  coin = grantCoin op ctx

private
  append-change-quiet : ∀ op ga result → Quiet (GrantPrefix.grant-change op ga result)
  append-change-quiet withdrawShielded ga result = branch (flag (at 0 result)) (inbox (changeEntry ga)) (ret tt)
  append-change-quiet withdrawToContract ga result = branch (flag (at 0 (at 1 result))) (inbox (changeEntry ga)) (ret tt)
  append-change-quiet withdrawUnshielded ga result = ret tt
  append-change-quiet appendInbox ga result = ret tt
  append-change-quiet rotateEncKey ga result = ret tt
  append-change-quiet addDevice ga result = ret tt
  append-change-quiet removeDevice ga result = ret tt
  append-change-quiet issueGrant ga result = ret tt
  append-change-quiet revokeGrant ga result = ret tt
  append-change-quiet revokeAllGrants ga result = ret tt
  append-change-quiet publishRecovery ga result = ret tt
  append-change-quiet cancelRecovery ga result = ret tt

grant-journal : ∀ c op ctx ga xs → Tracks (grantCall c op ctx ga xs)
  (λ _ → operationJournal op ctx xs (grantCoin op ctx))
grant-journal c op ctx ga xs = subst (λ m → Tracks m (λ _ → operationJournal op ctx xs coin))
  (sym (GrantPrefix.grant-program-equal c op ctx ga xs)) (known-before (read-coin op ctx xs) (
    before (authenticate-quiet c ctx ga) λ { (id , g) →
      before (scope-quiet op ctx ga xs coin g) λ spent →
      before (branch (shielded op)
        (bind (guard (number (CoinFields.value coin) ≤ᵇ maxCoinValue ga) "coin above max_coin_value") λ _ →
          bind (observed "enc_key") λ encryption → guard (equal (encryptionKey ga) encryption) "stale encryption key")
        (ret tt)) λ _ →
      before (challenge-quiet c true (operationName op) ctx (authorisation ga)
        (grantChallengeAtoms op xs coin ga id g) (number (grantNonce g))) λ h →
      before (settle-quiet c ga id g h spent) λ _ →
      after (body-journal op ctx xs coin none) λ result → bind (append-change-quiet op ga result) λ _ → ret result }))
  where coin = grantCoin op ctx

execute-journal : ∀ e ctx xs → Tracks (execute e ctx xs) (λ _ → entryJournal e ctx xs)
inspect (execute-journal construct ctx xs) refl = writes constructorAssignments
  where
  initial = initialState (get 0 xs) (get 1 xs) (get 2 xs) (get 3 xs) (number (get 4 xs))
  writes : ∀ labels → movements (map (λ k → writeCell k (cell k initial)) labels) ≡ []
  writes [] = refl
  writes (_ ∷ labels) = writes labels
execute-journal (activation c) ctx xs = activate-quiet c ctx (parseActivation c xs) (get 1 xs)
execute-journal (device c op) ctx xs = device-journal c op ctx xs
execute-journal (grant c op) ctx xs = grant-journal c op ctx (parseGrantAuth c op xs) (grantArguments xs)
execute-journal depositPublic ctx xs = public-deposit (get 0 xs) (number (get 1 xs))
execute-journal depositPrivate ctx xs = private-deposit ctx (get 0 xs) (get 1 xs)
execute-journal submitRecovery ctx xs = submit-quiet ctx xs
execute-journal finaliseRecovery ctx xs = finalise-quiet ctx
