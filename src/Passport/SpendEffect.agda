{-# OPTIONS --safe --without-K #-}

-- Local declarations, not finalized ledger movements or external visibility.
-- The source journal includes private coin values; it has no fee declaration.
module Passport.SpendEffect where

import Conformance.FullAccount as Model
import Conformance.FullAccountBody as Body
import Conformance.FullAccountGrant as Grant
open import Conformance.FullAccountLayouts
open import Conformance.FullAccountTypes
open import Data.Bool.Base using (Bool; true; false; not; _∧_; if_then_else_)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Properties using (++-assoc)
open import Data.List.Relation.Unary.Any using (Any)
open import Data.Nat.Base using (ℕ; _∸_; _≡ᵇ_; _≤ᵇ_)
open import Data.Product.Base using (Σ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; trans)

-- Creation itself is not a debit: a shielded deposit, a returned input's
-- change, and a withdrawal payment can all create coins.
data Movement : Set where
  publicReceipt : Value → ℕ → Movement
  publicSend : Value → ℕ → Value → Movement
  shieldedReceipt : Value → Movement
  shieldedConsumption : (coin nullifier : Value) → Movement
  shieldedCreation : (coin destination commitment : Value) → Movement

movement : Effect → List Movement
movement (readCell _ _) = []
movement (writeCell _ _) = []
movement (mapMember _ _ _) = []
movement (mapLookup _ _ _) = []
movement (mapInsert _ _ _) = []
movement (setMember _ _ _) = []
movement (setInsert _ _) = []
movement (setRemove _ _) = []
movement (reset _) = []
movement (contextRead _ _) = []
movement (witness _ _ _) = []
movement (receiveUnshielded color amount) = publicReceipt color amount ∷ []
movement (sendUnshielded color amount destination) = publicSend color amount destination ∷ []
movement (receiveShielded coin) = shieldedReceipt coin ∷ []
movement (consumeShielded coin nullifier) = shieldedConsumption coin nullifier ∷ []
movement (createShielded coin destination commitment) = shieldedCreation coin destination commitment ∷ []

movements : List Effect → List Movement
movements [] = []
movements (e ∷ es) = movement e ++ movements es

movements-++ : ∀ es fs → movements (es ++ fs) ≡ movements es ++ movements fs
movements-++ [] fs = refl
movements-++ (e ∷ es) fs =
  trans (cong (movement e ++_) (movements-++ es fs))
    (sym (++-assoc (movement e) (movements es) (movements fs)))

data Debit : Movement → Set where
  sentPublic : ∀ {color amount destination} → Debit (publicSend color amount destination)
  consumedShielded : ∀ {coin nullifier} → Debit (shieldedConsumption coin nullifier)

OutgoingEffects : List Effect → Set
OutgoingEffects es = Any Debit (movements es)

destination : Bool → Value → Value
destination tag recipient = tuple (bool tag ∷ recipient ∷ [])

outputCoin : Value → Value → ℕ → Value
outputCoin nonce color amount = tuple (nonce ∷ color ∷ nat amount ∷ [])

selfReceipt : Context → Bool → Value → Value → List Movement
selfReceipt ctx isUser recipient coin =
  if not isUser ∧ equal recipient (self ctx) then shieldedReceipt coin ∷ [] else []

changeAmount : Value → ℕ → ℕ
changeAmount coin amount = number (CoinFields.value coin) ∸ amount

data Change (ctx : Context) (input : Value) (amount : ℕ) : List Movement → Set where
  noChange : (changeAmount input amount ≡ᵇ 0) ≡ true → Change ctx input amount []
  createdChange : (changeAmount input amount ≡ᵇ 0) ≡ false → ∀ nonce commitment →
    let coin = outputCoin nonce (CoinFields.color input) (changeAmount input amount)
    in Change ctx input amount
      (shieldedCreation coin (destination false (self ctx)) commitment ∷ shieldedReceipt coin ∷ [])

declaredChangeValue : ∀ {ctx input amount journal} → Change ctx input amount journal → ℕ
declaredChangeValue (noChange _) = 0
declaredChangeValue {input = input} {amount} (createdChange _ _ _) = changeAmount input amount

-- The input amount is not the payment amount. The first creation pays the
-- signed destination (which can be this contract); later creation is change.
record ShieldedPayment (ctx : Context) (isUser : Bool) (recipient : Value) (amount : ℕ)
    (input : Value) (journal : List Movement) : Set where
  field nullifier outputNonce commitment : Value
        funded : (amount ≤ᵇ number (CoinFields.value input)) ≡ true
        changeJournal : List Movement
        change : Change ctx input amount changeJournal

  paymentCoin : Value
  paymentCoin = outputCoin outputNonce (CoinFields.color input) amount

  field ordered : journal ≡ shieldedConsumption input nullifier ∷
          shieldedCreation paymentCoin (destination isUser recipient) commitment ∷
          (selfReceipt ctx isUser recipient paymentCoin ++ changeJournal)

module JournalShape (P : Primitives) where
  open Body P using (Operation; withdrawUnshielded; withdrawShielded; withdrawToContract)
  open Grant P using (amountOf; recipientOf; grantCoin)
  open Model.AccountSemantics P using
    (Entrypoint; device; grant; depositPublic; depositPrivate; deviceArguments; grantArguments)

  operationJournal : Operation → Context → List Value → Value → List Movement → Set
  operationJournal withdrawUnshielded ctx xs input es =
    es ≡ publicSend (WithdrawUnshieldedArguments.color xs) (amountOf withdrawUnshielded xs)
      (destination false (recipientOf withdrawUnshielded xs)) ∷ []
  operationJournal withdrawShielded ctx xs input =
    ShieldedPayment ctx true (recipientOf withdrawShielded xs) (amountOf withdrawShielded xs) input
  operationJournal withdrawToContract ctx xs input =
    ShieldedPayment ctx false (recipientOf withdrawToContract xs) (amountOf withdrawToContract xs) input
  operationJournal _ _ _ _ = _≡ []

  entryJournal : Entrypoint → Context → List Value → List Movement → Set
  entryJournal (device _ op) ctx xs = operationJournal op ctx (deviceArguments op xs) (grantCoin op ctx)
  entryJournal (grant _ op) ctx xs = operationJournal op ctx (grantArguments xs) (grantCoin op ctx)
  entryJournal depositPublic ctx xs es = es ≡ publicReceipt (get 0 xs) (number (get 1 xs)) ∷ []
  entryJournal depositPrivate ctx xs es = Σ Value λ cm →
    es ≡ shieldedCreation (get 0 xs) (destination false (self ctx)) cm ∷ shieldedReceipt (get 0 xs) ∷ []
  entryJournal _ _ _ es = es ≡ []
