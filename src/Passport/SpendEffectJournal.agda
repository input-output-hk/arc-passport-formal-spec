{-# OPTIONS --safe --without-K #-}

open import Conformance.FullAccountTypes

module Passport.SpendEffectJournal (P : Primitives) where

open import Conformance.FullAccountBody P
open import Conformance.FullAccountGrant P
open import Conformance.FullAccountLayouts
open import Data.Bool.Base using (Bool; true; false; not; _∧_; if_then_else_)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Properties using (++-identityʳ)
open import Data.Nat.Base using (ℕ; _≡ᵇ_; _≤ᵇ_)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Unit.Base using (⊤; tt)
open import Passport.SpendEffect
open import Passport.SpendEffectQuiet P
open import Relation.Binary.PropositionalEquality hiding (inspect)

open JournalShape P using (operationJournal)

weaken : ∀ {A : Set} {m : M A} {Q R : A → List Movement → Set} →
  Tracks m Q → (∀ {x es} → Q x es → R x es) → Tracks m R
inspect (weaken first f) execution = f (inspect first execution)

known-before : ∀ {A B : Set} {m : M A} {f : A → M B} {x Q} →
  Tracks m (λ y es → y ≡ x × es ≡ []) → Tracks (f x) Q → Tracks (m >>= f) Q
known-before {m = m} {f = f} {x} {Q} first rest = track-bind first family combine
  where
  family : ∀ y → Tracks (f y) (λ z es → y ≡ x → Q z es)
  inspect (family y) execution refl = inspect rest execution
  combine : ∀ {y z es fs} → y ≡ x × es ≡ [] → (y ≡ x → Q z fs) → Q z (es ++ fs)
  combine (same , refl) next = next same

private
  self-before : ∀ {A : Set} ctx {m : M A} {Q} →
    Tracks m Q → Tracks (emit (contextRead "self" (self ctx)) >> m) Q
  self-before ctx proof = before (emitted (contextRead "self" (self ctx))) λ _ → proof

  guard-observed : ∀ b message → Tracks (assert b message) (λ _ journal → b ≡ true × journal ≡ [])
  inspect (guard-observed true message) refl = refl , refl
  inspect (guard-observed false message) ()

  creation : ∀ coin recipient → Tracks (createCoin coin recipient)
    (λ _ j → Σ Value λ cm → j ≡ shieldedCreation coin recipient cm ∷ [])
  creation coin recipient = before (lifted (coinCommitment P coin recipient)) λ cm →
    weaken (emitted (createShielded coin recipient cm)) λ same → cm , same

  receipt : ∀ b coin → Tracks (if b then emit (receiveShielded coin) else return tt)
    (λ _ j → j ≡ (if b then shieldedReceipt coin ∷ [] else []))
  receipt true coin = emitted (receiveShielded coin)
  receipt false coin = ret tt

  no-change-result : Value → Value × Value
  no-change-result sent = sent , tuple (bool false ∷ tuple (zero32 ∷ zero32 ∷ nat 0 ∷ []) ∷ [])

  change-program : Context → Value → ℕ → Value → M (Value × Value)
  change-program ctx input amount sent = do
    nonce ← evolveNonce true (CoinFields.nonce input)
    let coin = outputCoin nonce (CoinFields.color input) (changeAmount input amount)
    createCoin coin (destination false (self ctx))
    emit (receiveShielded coin)
    return (sent , tuple (bool true ∷ coin ∷ []))

  change-tail : ∀ ctx input amount sent → Tracks
    (if changeAmount input amount ≡ᵇ 0 then return (no-change-result sent) else change-program ctx input amount sent)
    (λ _ → Change ctx input amount)
  change-tail ctx input amount sent = choose (changeAmount input amount ≡ᵇ 0) refl
    where
    emptyResult = no-change-result sent
    withChange = change-program ctx input amount sent
    choose : ∀ b → (changeAmount input amount ≡ᵇ 0) ≡ b →
      Tracks (if b then return emptyResult else withChange) (λ _ → Change ctx input amount)
    choose true same = weaken (ret emptyResult) λ where refl → noChange same
    choose false same = before (nonce-quiet true (CoinFields.nonce input)) λ nonce →
      let coin = outputCoin nonce (CoinFields.color input) (changeAmount input amount) in
      track-bind (creation coin (destination false (self ctx)))
        (λ _ → after (emitted (receiveShielded coin)) λ _ → ret (sent , tuple (bool true ∷ coin ∷ [])))
        λ where (cm , refl) refl → createdChange same nonce cm

send-journal : ∀ ctx isUser recipient amount input → Tracks (sendCoin ctx isUser recipient amount input)
  (λ _ → ShieldedPayment ctx isUser recipient amount input)
send-journal ctx isUser recipient amount input = self-before ctx (
  before (lifted (coinNullifier P (coinInfo input) (self ctx))) λ nf →
  track-bind (emitted (consumeShielded input nf)) (λ _ → payment) λ where
    refl (funded , nonce , cm , changeJournal , change , refl) → record
      { nullifier = nf ; outputNonce = nonce ; commitment = cm ; funded = funded
      ; changeJournal = changeJournal ; change = change ; ordered = refl })
  where
  local = not isUser ∧ equal recipient (self ctx)
  enough = amount ≤ᵇ number (CoinFields.value input)
  payment-tail : Value → M (Value × Value)
  payment-tail nonce = do
    let sent = outputCoin nonce (CoinFields.color input) amount
    createCoin sent (destination isUser recipient)
    (if local then emit (receiveShielded sent) else return tt)
    if changeAmount input amount ≡ᵇ 0 then return (no-change-result sent) else change-program ctx input amount sent

  PaymentJournal : List Movement → Set
  PaymentJournal journal = Σ Value λ nonce → Σ Value λ cm → Σ (List Movement) λ rest →
    Change ctx input amount rest ×
    journal ≡ shieldedCreation (outputCoin nonce (CoinFields.color input) amount) (destination isUser recipient) cm ∷
      (selfReceipt ctx isUser recipient (outputCoin nonce (CoinFields.color input) amount) ++ rest)

  tail-journal : Tracks (evolveNonce false (CoinFields.nonce input) >>= payment-tail) (λ _ → PaymentJournal)
  tail-journal = before (nonce-quiet false (CoinFields.nonce input)) λ nonce →
    let sent = outputCoin nonce (CoinFields.color input) amount in
    track-bind (creation sent (destination isUser recipient))
      (λ _ → track-bind
        {S = λ _ es → Σ (List Movement) λ rest → Change ctx input amount rest ×
          es ≡ selfReceipt ctx isUser recipient sent ++ rest}
        (receipt local sent) (λ _ → change-tail ctx input amount sent)
        λ where {fs = rest} refl change → rest , change , refl)
      λ where (cm , refl) (rest , change , refl) → nonce , cm , rest , change , refl

  payment : Tracks (assert enough "result of subtraction would be negative" >>
    (evolveNonce false (CoinFields.nonce input) >>= payment-tail))
    (λ _ journal → enough ≡ true × PaymentJournal journal)
  payment = track-bind (guard-observed enough "result of subtraction would be negative") (λ _ → tail-journal)
    λ { (funded , refl) exact → funded , exact }

body-journal : ∀ op ctx xs input callerEntry →
  Tracks (body op ctx xs input callerEntry) (λ _ → operationJournal op ctx xs input)
body-journal withdrawUnshielded ctx xs input callerEntry =
  before (debit-quiet color amount) λ _ → after (emitted (sendUnshielded color amount recipient)) λ _ → ret unit
  where
  color = WithdrawUnshieldedArguments.color xs
  amount = amountOf withdrawUnshielded xs
  recipient = destination false (recipientOf withdrawUnshielded xs)
body-journal withdrawShielded ctx xs input callerEntry =
  after (send-journal ctx true (recipientOf withdrawShielded xs) (amountOf withdrawShielded xs) input)
    λ { (sent , change) → ret change }
body-journal withdrawToContract ctx xs input callerEntry =
  after (send-journal ctx false (recipientOf withdrawToContract xs) (amountOf withdrawToContract xs) input)
    λ { (sent , change) → ret (tuple (sent ∷ change ∷ [])) }
body-journal appendInbox ctx xs input e = body-quiet appendInbox ctx xs input e (λ ()) (λ ()) (λ ())
body-journal rotateEncKey ctx xs input e = body-quiet rotateEncKey ctx xs input e (λ ()) (λ ()) (λ ())
body-journal addDevice ctx xs input e = body-quiet addDevice ctx xs input e (λ ()) (λ ()) (λ ())
body-journal removeDevice ctx xs input e = body-quiet removeDevice ctx xs input e (λ ()) (λ ()) (λ ())
body-journal issueGrant ctx xs input e = body-quiet issueGrant ctx xs input e (λ ()) (λ ()) (λ ())
body-journal revokeGrant ctx xs input e = body-quiet revokeGrant ctx xs input e (λ ()) (λ ()) (λ ())
body-journal revokeAllGrants ctx xs input e = body-quiet revokeAllGrants ctx xs input e (λ ()) (λ ()) (λ ())
body-journal publishRecovery ctx xs input e = body-quiet publishRecovery ctx xs input e (λ ()) (λ ()) (λ ())
body-journal cancelRecovery ctx xs input e = body-quiet cancelRecovery ctx xs input e (λ ()) (λ ()) (λ ())

public-deposit : ∀ color amount → Tracks
  (emit (receiveUnshielded color amount) >>= λ _ → credit color amount >>= λ _ → bump "round" 64 >> return unit)
  (λ _ es → es ≡ publicReceipt color amount ∷ [])
public-deposit color amount = track-bind (emitted (receiveUnshielded color amount))
  (λ _ → bind (credit-quiet color amount) λ _ → bind (bumped "round" 64) λ _ → ret unit)
  λ where refl refl → refl

private-deposit : ∀ ctx coin entry → Tracks
  (receiveCoin ctx coin >>= λ _ → inboxAppend entry >>= λ _ → bump "round" 64 >> return unit)
  (λ _ es → Σ Value λ cm →
    es ≡ shieldedCreation coin (destination false (self ctx)) cm ∷ shieldedReceipt coin ∷ [])
private-deposit ctx coin entry = after received λ _ →
  bind (inbox entry) λ _ → bind (bumped "round" 64) λ _ → ret unit
  where
  received : Tracks (receiveCoin ctx coin) (λ _ j → Σ Value λ cm →
    j ≡ shieldedCreation coin (destination false (self ctx)) cm ∷ shieldedReceipt coin ∷ [])
  received = self-before ctx (track-bind (creation coin (destination false (self ctx)))
    (λ _ → emitted (receiveShielded coin)) λ where (cm , refl) refl → cm , refl)
