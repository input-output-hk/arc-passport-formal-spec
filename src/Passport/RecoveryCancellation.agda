{-# OPTIONS --safe --without-K #-}

open import Conformance.FullAccountTypes

module Passport.RecoveryCancellation (P : Primitives) where

open import Data.Bool.Base using (false; true)
open import Data.List.Base using (List; [])
open import Data.Maybe.Base using (just)
open import Data.Nat.Base using (ℕ; suc; _<ᵇ_; _^_)
open import Data.String.Base using () renaming (_++_ to _++ˢ_)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_)

import Conformance.FullAccount as Model
open import Conformance.FullAccountBody P using (cancelRecovery; operationName)
open import Conformance.FullAccountCrypto P
open import Conformance.FullAccountDeviceSecurity P using (verificationMessage)
open import Conformance.FullAccountRecoverySecurity P using (Stores)
open import Conformance.FullAccountSignatureBinding P using (evaluate)

open Model.AccountSemantics P using (authSchema; parseAuth)

request : Curve → List Value → RawCall
request c = rawCall ("recover_cancel_with_" ++ˢ curveName c)

-- evaluate runs only a state-free computation here: it needs no ledger witness.
record Ready (c : Curve) (ctx : Context) (xs : List Value) (s : State) : Set where
  private a = parseAuth c xs
  field validInput : Model.validArguments (authSchema c) xs ≡ true
        validEnvironment : Model.validContext ctx ≡ true
        validLedger : Model.validState s ≡ true
        epoch nonce round : ℕ
        epochCell : Stores s "device_epoch" (nat epoch)
        nonceCell : Stores s "auth_nonce" (nat nonce)
        roundCell : Stores s "round" (nat round)
        counterFits : (suc (counter a) <ᵇ 2 ^ 64) ≡ true
        nonceFits : (suc nonce <ᵇ 2 ^ 64) ≡ true
        roundFits : (suc round <ᵇ 2 ^ 64) ≡ true
        current next digest : Value
        usableKey : evaluate (keyGuard c (key a) "device key has small order") ≡ just tt
        currentHash : evaluate (entryAt c (self ctx) a epoch (counter a)) ≡ just current
        currentLive : member current (fields (cell "devices" s)) ≡ true
        nextHash : evaluate (entryAt c (self ctx) a epoch (suc (counter a))) ≡ just next
        challengeHash : evaluate (challengeAt c false (operationName cancelRecovery) (self ctx) a [] nonce)
          ≡ just digest
        pending : Stores s "pending_recovery" (bool true)
        pendingKey clearedKey : Value
        keyCell : Stores s "pending_recovery_pk" pendingKey
        zeroMultiple : ecMul P jubjub pendingKey 0 ≡ success clearedKey

-- Tests the supplied signature (and, for P256, WebAuthn assertion) against
-- the cancellation digest. It does not identify a signer or generate inputs.
Signed : Curve → List Value → Value → Set
Signed c xs digest = evaluate (verify c (parseAuth c xs) digest (verificationMessage c)) ≡ just tt

record Cleared (s : State) (clearedKey : Value) : Set where
  field flagCleared : Stores s "pending_recovery" (bool false)
        entryCleared : Stores s "pending_entry" zero32
        keyCleared : Stores s "pending_recovery_pk" clearedKey
        deadlineCleared : Stores s "pending_not_before" (nat 0)
