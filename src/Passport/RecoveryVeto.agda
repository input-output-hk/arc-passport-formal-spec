{-# OPTIONS --safe --without-K #-}

open import Conformance.FullAccountTypes

module Passport.RecoveryVeto (P : Primitives) where

open import Data.Bool.Base
open import Data.List.Base using (List; []; take)
open import Data.Maybe.Base using (just)
open import Data.Nat.Base using (ℕ; suc; _<ᵇ_; _≡ᵇ_; _^_)
open import Data.Product.Base
open import Data.Unit.Base
open import Relation.Binary.PropositionalEquality using (_≡_)

import Conformance.FullAccount as Model
open import Conformance.FullAccountBody P using (cancelRecovery; operationName)
open import Conformance.FullAccountCrypto P hiding (challenge)
open import Conformance.FullAccountRecoverySecurity P using (Stores)
open import Conformance.FullAccountSignatureBinding P
  using (evaluate; SchnorrAccepts; EnvelopeDigest; AuthenticatorFlags; WebAuthnDigest)
import Passport.Account as Account
open import Passport.RecoveryCancellation P using (request; Cleared)

open Model.AccountSemantics P using (parseAuth)

Configuration : Curve → Set
Configuration jubjub = ⊤
Configuration k256 = ∃ λ code → Model.valid Model.u8T (nat code) ≡ true
Configuration p256 = ∃ λ rules → Model.valid Model.policyT rules ≡ true

record Credential (c : Curve) : Set where
  field publicKey : Value
        useCounter : ℕ
        configuration : Configuration c
        keyFits : Model.valid (Model.pointT c) publicKey ≡ true
open Credential public

credentialEnvelope : Credential k256 → ℕ
credentialEnvelope d = proj₁ (configuration d)

credentialPolicy : Credential p256 → Value
credentialPolicy d = proj₁ (configuration d)

-- Neither the stored entry nor its replacement depends on a signature.
private
  entryEnvelope : ∀ {c} → Credential c → ℕ
  entryEnvelope {k256} = credentialEnvelope
  entryEnvelope {jubjub} _ = 0
  entryEnvelope {p256} _ = 0

  entryPolicy : ∀ {c} → Credential c → Value
  entryPolicy {p256} = credentialPolicy
  entryPolicy {jubjub} _ = none
  entryPolicy {k256} _ = none

entryAuth : ∀ {c} → Credential c → Auth
entryAuth d = auth (publicKey d) (useCounter d) none none 0 (entryEnvelope d) (entryPolicy d) none none

record Pending (s : State) : Set where
  field flagSet : Stores s "pending_recovery" (bool true)
        pendingKey clearedKey : Value
        keyCell : Stores s "pending_recovery_pk" pendingKey
        zeroMultiple : ecMul P jubjub pendingKey 0 ≡ success clearedKey

record LedgerReady (ctx : Context) (s : State) : Set where
  field validContext : Model.validContext ctx ≡ true
        validState : Model.validState s ≡ true
        epoch nonce round : ℕ
        epochCell : Stores s "device_epoch" (nat epoch)
        nonceCell : Stores s "auth_nonce" (nat nonce)
        roundCell : Stores s "round" (nat round)
        nonceRoom : (suc nonce <ᵇ 2 ^ 64) ≡ true
        roundRoom : (suc round <ᵇ 2 ^ 64) ≡ true

record LiveCredential {c} (d : Credential c) (ctx : Context) (s : State) (epoch : ℕ) : Set where
  field counterRoom : (suc (useCounter d) <ᵇ 2 ^ 64) ≡ true
        keyAccepted : evaluate (keyGuard c (publicKey d) "device key has small order") ≡ just tt
        current next : Value
        currentHash : evaluate (entryAt c (self ctx) (entryAuth d) epoch (useCounter d)) ≡ just current
        currentLive : member current (fields (cell "devices" s)) ≡ true
        nextHash : evaluate (entryAt c (self ctx) (entryAuth d) epoch (suc (useCounter d))) ≡ just next

vetoChallenge : Curve → Context → Auth → ℕ → M Value
vetoChallenge c ctx a nonce = challengeAt c false (operationName cancelRecovery) (self ctx) a [] nonce

record ChallengeReady (m : M Value) : Set where
  field digest : Value
        computed : evaluate m ≡ just digest
        digestFits : Model.valid Model.b32T digest ≡ true

record JubjubGrind (ctx : Context) (d : Credential jubjub) (nonce : ℕ) (commitment : Value) : Set where
  field grindNonce : ℕ
        grindFits : Model.valid Model.u64T (nat grindNonce) ≡ true
        challenge : ChallengeReady (vetoChallenge jubjub ctx
          (record (entryAuth d) { sigR = commitment ; grind = grindNonce }) nonce)
        challengeInField : (le (rawBytes (ChallengeReady.digest challenge)) <ᵇ fieldOrder) ≡ true

record K256Challenge (ctx : Context) (d : Credential k256) (nonce : ℕ) : Set where
  field challenge : ChallengeReady (vetoChallenge k256 ctx (entryAuth d) nonce)
        signingDigest : Value
        envelopeHashes : EnvelopeDigest (credentialEnvelope d) (ChallengeReady.digest challenge) signingDigest
        digestFits : Model.valid Model.b32T signingDigest ≡ true

-- The signing interfaces do not depend on the account, operation or ledger.
record JubjubSession (pk commitment h : Value) : Set where
  field commitmentFits : Model.valid (Model.pointT jubjub) commitment ≡ true
        respond : Model.valid Model.b32T h ≡ true → (le (rawBytes h) <ᵇ fieldOrder) ≡ true →
          ∃ λ response → Model.valid Model.fieldT response ≡ true × SchnorrAccepts pk commitment response h

record ECDSASigner (c : Curve) (pk : Value) : Set where
  field sign : ∀ digest → Model.valid Model.b32T digest ≡ true →
          ∃ λ sig → Model.valid (Model.signatureT c) sig ≡ true × ecdsaVerify P c digest sig pk ≡ success true

record WebAuthnAssertion (pk rules challenge : Value) : Set where
  field authenticatorData assertionSignature : Value
        dataFits : Model.valid (Model.byteString 37) authenticatorData ≡ true
        signatureFits : Model.valid (Model.signatureT p256) assertionSignature ≡ true
        relyingPartyMatches : equal (bytes (take 32 (rawBytes authenticatorData))) (at 0 rules) ≡ true
        flags : AuthenticatorFlags authenticatorData
        originAccepted : evaluate (checkOrigin (rawBytes (at 1 rules))) ≡ just tt
        assertionDigest : Value
        hashes : WebAuthnDigest authenticatorData (at 1 rules) challenge assertionDigest
        rNonzero : not (number (at 0 assertionSignature) ≡ᵇ 0) ≡ true
        sNonzero : not (number (at 1 assertionSignature) ≡ᵇ 0) ≡ true
        checked : ecdsaVerify P p256 assertionDigest assertionSignature pk ≡ success true

-- Availability belongs to the authenticator, not to the verifier or ledger.
record P256Authenticator (pk rules : Value) : Set₁ where
  field Available : Value → Set
        assertFor : ∀ challenge → Model.valid Model.b32T challenge ≡ true → Available challenge →
          WebAuthnAssertion pk rules challenge

DecodesConfiguration : ∀ {c} → Credential c → Auth → Set
DecodesConfiguration {jubjub} _ _ = ⊤
DecodesConfiguration {k256} d a = envelope a ≡ credentialEnvelope d
DecodesConfiguration {p256} d a = policy a ≡ credentialPolicy d

record DecodesCredential {c} (d : Credential c) (xs : List Value) : Set where
  private a = parseAuth c xs
  field decodedKey : key a ≡ publicKey d
        decodedCounter : counter a ≡ useCounter d
        decodedConfiguration : DecodesConfiguration d a

Vetoes : ∀ {c} → Credential c → Context → State → Value → Set
Vetoes {c} d ctx s clearedKey = ∃ λ xs → DecodesCredential d xs ×
  (∃ λ t → ∃ λ es → Account.Transition P ctx (request c xs) s (Account.committed unit es) t × Cleared t clearedKey)
