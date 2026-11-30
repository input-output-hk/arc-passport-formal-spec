# Local account execution

`dispatch` selects the named circuit and checks its arguments, context, held coin
when required, and ledger schema except at construction. `deploy` starts from an
empty ledger; activation installs the first device. `Primitives` supplies the cryptography.

For a Jubjub unshielded withdrawal, the device entry must match the key, epoch
and use counter. The signature binds the account, operation, device, colour,
amount, recipient and nonce. The circuit rolls the entry, verifies the signature,
advances the nonce and round, then debits the balance and records `sendUnshielded`.
If the debit fails, `step` restores even the old device entry and returns no effects.
Success returns the new state, result and ordered effects. It does not establish native ledger adoption.

Next: [Recovery rules and admission](Passport.AccountRecovery.html).

```agda
{-# OPTIONS --safe --without-K #-}

module Passport.Account where

open import Conformance.FullAccount using (dispatch)
open import Conformance.FullAccountTypes
open import Data.List.Base using (List; []; _∷_)
open import Data.Nat.Base hiding (equal)
open import Data.Product.Base
open import Relation.Binary.PropositionalEquality

record Deployment : Set where
  constructor deployment
  field initialDeviceBoot encryptionKey initialRecoveryKey initialRecoveryWrap : Value
        vetoWindowSeconds : ℕ
open Deployment public

deploy : Primitives → Context → Deployment → Execution Value
deploy P ctx d = dispatch P ctx
  (rawCall "constructor" (initialDeviceBoot d ∷ encryptionKey d ∷ initialRecoveryKey d ∷
    initialRecoveryWrap d ∷ nat (vetoWindowSeconds d) ∷ [])) (state [])

data Observation : Set where
  committed : Value → List Effect → Observation
  reverted : Error → Observation

transaction : State → Execution Value → Observation × State
transaction old (rejected e) = reverted e , old
transaction old (accepted answer next effects) = committed answer effects , next

step : Primitives → Context → RawCall → State → Observation × State
step P ctx call s = transaction s (dispatch P ctx call s)

record Transition (P : Primitives) (ctx : Context) (call : RawCall) (before : State)
    (observation : Observation) (after : State) : Set where
  constructor transition
  field execution : step P ctx call before ≡ (observation , after)
open Transition public
```
