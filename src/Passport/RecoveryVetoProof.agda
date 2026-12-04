{-# OPTIONS --safe --without-K #-}

open import Conformance.FullAccountTypes

module Passport.RecoveryVetoProof (P : Primitives) where

open import Data.Bool.Base
open import Data.List.Base using (List; []; _∷_)
open import Data.Maybe.Base using (just)
open import Data.Nat.Base using (ℕ; suc; _<ᵇ_; _^_)
open import Data.Nat.Properties using (<ᵇ⇒<; <⇒<ᵇ; ≤-<-trans; n≤1+n)
open import Data.Product.Base
open import Data.Unit.Base
open import Function.Base using (id; _∘_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; subst; sym; trans)

import Conformance.FullAccount as Model
open import Conformance.FullAccountCrypto P hiding (challenge)
open import Conformance.FullAccountDeviceSecurity P using (verificationMessage)
open import Conformance.FullAccountSignatureBinding P
import Conformance.FullAccountSignatureBindingProof P as B
open import Passport.RecoveryCancellation P using (Ready; Signed)
import Passport.RecoveryCancellationProof P as Cancellation
open import Passport.RecoveryVeto P

open Model.AccountSemantics P using (authSchema; parseAuth)

private
  ∧-true : ∀ {a b} → a ≡ true → b ≡ true → (a ∧ b) ≡ true
  ∧-true refl refl = refl

  true-test : ∀ {b} → T b → b ≡ true
  true-test {true} _ = refl
  true-test {false} ()

  counter-valid : ∀ n → (suc n <ᵇ 2 ^ 64) ≡ true → Model.valid Model.u64T (nat n) ≡ true
  counter-valid n room = true-test (<⇒<ᵇ (≤-<-trans (n≤1+n n) (<ᵇ⇒< (suc n) (2 ^ 64) (subst T (sym room) tt))))

  unsigned : Auth → Auth
  unsigned a = auth (key a) (counter a) none none 0 (envelope a) (policy a) none none

  entry-unsigned : ∀ c addr a epoch count →
    entryAt c addr a epoch count ≡ entryAt c addr (unsigned a) epoch count
  entry-unsigned jubjub _ _ _ _ = refl
  entry-unsigned k256 _ _ _ _ = refl
  entry-unsigned p256 _ _ _ _ = refl

  configuration-from-shape : ∀ {c} (d : Credential c) (a : Auth) →
    unsigned a ≡ entryAuth d → DecodesConfiguration d a
  configuration-from-shape {jubjub} _ _ _ = tt
  configuration-from-shape {k256} _ _ = cong envelope
  configuration-from-shape {p256} _ _ = cong policy

  materialise : ∀ {c s} ctx (d : Credential c) (ledger : LedgerReady ctx s) (pending : Pending s) →
    LiveCredential d ctx s (LedgerReady.epoch ledger) → (xs : List Value) →
    Model.validArguments (authSchema c) xs ≡ true → unsigned (parseAuth c xs) ≡ entryAuth d →
    (digest : Value) → evaluate (vetoChallenge c ctx (parseAuth c xs) (LedgerReady.nonce ledger)) ≡ just digest →
    Signed c xs digest → Vetoes d ctx s (Pending.clearedKey pending)
  materialise {c} {s} ctx d ledger pending live xs wellTyped shape digest hashed signatureOK =
    xs , decoded , Cancellation.ready-device-cancels c ctx xs ready signatureOK
    where
    module L = LedgerReady ledger
    module C = LiveCredential live
    module R = Pending pending
    a = parseAuth c xs
    entry-same : ∀ count → entryAt c (self ctx) a L.epoch count ≡ entryAt c (self ctx) (entryAuth d) L.epoch count
    entry-same count = trans (entry-unsigned c (self ctx) a L.epoch count)
      (cong (λ b → entryAt c (self ctx) b L.epoch count) shape)
    sameKey : key a ≡ publicKey d
    sameKey = cong key shape
    sameCounter : counter a ≡ useCounter d
    sameCounter = cong counter shape
    decoded : DecodesCredential d xs
    decoded = record
      { decodedKey = sameKey ; decodedCounter = sameCounter ; decodedConfiguration = configuration-from-shape d a shape }
    hash-same : ∀ f → entryAt c (self ctx) a L.epoch (f (counter a)) ≡
      entryAt c (self ctx) (entryAuth d) L.epoch (f (useCounter d))
    hash-same f = trans (entry-same (f (counter a))) (cong (entryAt c (self ctx) (entryAuth d) L.epoch ∘ f) sameCounter)
    ready : Ready c ctx xs s
    ready = record
      { validInput = wellTyped ; validEnvironment = L.validContext ; validLedger = L.validState
      ; epoch = L.epoch ; nonce = L.nonce ; round = L.round
      ; epochCell = L.epochCell ; nonceCell = L.nonceCell ; roundCell = L.roundCell
      ; counterFits = subst (λ n → (suc n <ᵇ 2 ^ 64) ≡ true) (sym sameCounter) C.counterRoom
      ; nonceFits = L.nonceRoom ; roundFits = L.roundRoom
      ; current = C.current ; next = C.next ; digest = digest
      ; usableKey = subst (λ k → evaluate (keyGuard c k "device key has small order") ≡ just tt) (sym sameKey) C.keyAccepted
      ; currentHash = trans (cong evaluate (hash-same id)) C.currentHash
      ; currentLive = C.currentLive
      ; nextHash = trans (cong evaluate (hash-same suc)) C.nextHash
      ; challengeHash = hashed
      ; pending = R.flagSet ; pendingKey = R.pendingKey ; clearedKey = R.clearedKey
      ; keyCell = R.keyCell ; zeroMultiple = R.zeroMultiple }

  schnorr-ok : ∀ pk r response h → SchnorrAccepts pk r response h →
    evaluate (schnorr pk r response h (verificationMessage jubjub)) ≡ just tt
  schnorr-ok pk r response h (schnorrAccepts fits _ _ _ lhs scaled sum balanced)
    rewrite fits | lhs | scaled | sum | balanced = refl

  k256-ok : ∀ a h digest → EnvelopeDigest (envelope a) h digest →
    ecdsaVerify P k256 digest (signature a) (key a) ≡ success true →
    evaluate (verify k256 a h (verificationMessage k256)) ≡ just tt
  k256-ok a h digest hashed checked =
    B.bind-evaluates (envelopeDigest (envelope a) h) W.ecdsaStep (B.EnvelopeRun.state-free (envelope a) h)
      (B.EnvelopeRun.runs (envelope a) h hashed (state [])) runs
    where
    module W = B.K256Run a h (verificationMessage k256)
    runs : ∀ u → W.ecdsaStep digest u ≡ accepted tt u []
    runs u rewrite checked = refl

  origin-ok : ∀ bs → evaluate (checkOrigin bs) ≡ just tt → ∀ u → checkOrigin bs u ≡ accepted tt u []
  origin-ok bs checked u with B.checkOrigin-pure bs
  ... | B.pure (success tt) runs = runs u
  ... | B.pure (failure _) runs with trans (sym (cong outcome (runs (state [])))) checked
  ...   | ()

  p256-ok : ∀ pk count rules h (response : WebAuthnAssertion pk rules h) →
    let open WebAuthnAssertion response in
    evaluate (verify p256 (auth pk count none none 0 0 rules authenticatorData assertionSignature) h
      (verificationMessage p256)) ≡ just tt
  p256-ok pk count rules h response = cong outcome (runs R.flags)
    where
    module R = WebAuthnAssertion response
    a = auth pk count none none 0 0 rules R.authenticatorData R.assertionSignature
    message = verificationMessage p256
    module W = B.WebAuthnRun a h message
    module H = WebAuthnDigest R.hashes
    empty = state []
    afterOrigin : W.afterOrigin empty ≡ accepted tt empty []
    afterOrigin rewrite H.clientDataHash | H.assertionHash | R.rNonzero | R.sNonzero | R.checked = refl
    runs : AuthenticatorFlags R.authenticatorData → webAuthn a h message empty ≡ accepted tt empty []
    runs (flagged f _ byte acceptedFlags) rewrite byte =
      B.bind-step (assert W.relyingParty "WebAuthn RP mismatch") (λ _ → W.flagsThen f) empty (success tt)
        (B.assert-runs "WebAuthn RP mismatch" R.relyingPartyMatches empty)
        (B.bind-step (assert (W.flagsAccepted f) "WebAuthn flags require UP and UV") (λ _ → W.afterFlags) empty (success tt)
          (B.assert-runs "WebAuthn flags require UP and UV" acceptedFlags empty)
          (B.bind-step (checkOrigin (rawBytes W.origin)) (λ _ → W.afterOrigin) empty (success tt)
            (origin-ok (rawBytes W.origin) R.originAccepted empty) afterOrigin))

jubjub-veto : ∀ {ctx s} (d : Credential jubjub) (ledger : LedgerReady ctx s) (pending : Pending s) →
  LiveCredential d ctx s (LedgerReady.epoch ledger) → (commitment : Value) →
  (grind : JubjubGrind ctx d (LedgerReady.nonce ledger) commitment) →
  JubjubSession (publicKey d) commitment (ChallengeReady.digest (JubjubGrind.challenge grind)) →
  Vetoes d ctx s (Pending.clearedKey pending)
jubjub-veto {ctx} d ledger pending live commitment grindCase session = build (S.respond H.digestFits G.challengeInField)
  where
  module S = JubjubSession session
  module G = JubjubGrind grindCase
  module H = ChallengeReady G.challenge
  build : (∃ λ response → Model.valid Model.fieldT response ≡ true ×
    SchnorrAccepts (publicKey d) commitment response H.digest) → Vetoes d ctx _ (Pending.clearedKey pending)
  build (response , responseFits , verified) = materialise ctx d ledger pending live xs abi refl H.digest H.computed
    (schnorr-ok (publicKey d) commitment response H.digest verified)
    where
    xs = publicKey d ∷ nat (useCounter d) ∷ commitment ∷ response ∷ nat G.grindNonce ∷ []
    abi : Model.validArguments (authSchema jubjub) xs ≡ true
    abi = ∧-true (keyFits d) (∧-true (counter-valid (useCounter d) (LiveCredential.counterRoom live))
      (∧-true S.commitmentFits (∧-true responseFits (∧-true G.grindFits refl))))

k256-veto : ∀ {ctx s} (d : Credential k256) (ledger : LedgerReady ctx s) (pending : Pending s) →
  LiveCredential d ctx s (LedgerReady.epoch ledger) → K256Challenge ctx d (LedgerReady.nonce ledger) →
  ECDSASigner k256 (publicKey d) → Vetoes d ctx s (Pending.clearedKey pending)
k256-veto {ctx} d ledger pending live hashes signer = build (ECDSASigner.sign signer H.signingDigest H.digestFits)
  where
  module H = K256Challenge hashes
  module C = ChallengeReady H.challenge
  build : (∃ λ sig → Model.valid (Model.signatureT k256) sig ≡ true ×
    ecdsaVerify P k256 H.signingDigest sig (publicKey d) ≡ success true) → Vetoes d ctx _ (Pending.clearedKey pending)
  build (sig , sigFits , verified) = materialise ctx d ledger pending live xs abi refl C.digest C.computed
    (k256-ok (parseAuth k256 xs) C.digest H.signingDigest H.envelopeHashes verified)
    where
    xs = publicKey d ∷ nat (useCounter d) ∷ sig ∷ nat (credentialEnvelope d) ∷ []
    abi : Model.validArguments (authSchema k256) xs ≡ true
    abi = ∧-true (keyFits d) (∧-true (counter-valid (useCounter d) (LiveCredential.counterRoom live))
      (∧-true sigFits (∧-true (proj₂ (configuration d)) refl)))

p256-veto : ∀ {ctx s} (d : Credential p256) (ledger : LedgerReady ctx s) (pending : Pending s) →
  LiveCredential d ctx s (LedgerReady.epoch ledger) →
  (challenge : ChallengeReady (vetoChallenge p256 ctx (entryAuth d) (LedgerReady.nonce ledger))) →
  (authenticator : P256Authenticator (publicKey d) (credentialPolicy d)) →
  P256Authenticator.Available authenticator (ChallengeReady.digest challenge) → Vetoes d ctx s (Pending.clearedKey pending)
p256-veto {ctx} d ledger pending live challenge authenticator available =
  materialise ctx d ledger pending live xs abi refl H.digest H.computed
    (p256-ok (publicKey d) (useCounter d) (credentialPolicy d) H.digest response)
  where
  module H = ChallengeReady challenge
  response = P256Authenticator.assertFor authenticator H.digest H.digestFits available
  module R = WebAuthnAssertion response
  xs = tuple (publicKey d ∷ nat (useCounter d) ∷ credentialPolicy d ∷ R.authenticatorData ∷ R.assertionSignature ∷ []) ∷ []
  abi : Model.validArguments (authSchema p256) xs ≡ true
  abi = ∧-true (∧-true (keyFits d) (∧-true (counter-valid (useCounter d) (LiveCredential.counterRoom live))
    (∧-true (proj₂ (configuration d)) (∧-true R.dataFits (∧-true R.signatureFits refl))))) refl
