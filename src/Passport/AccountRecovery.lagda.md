# Recovery rules and admission

A live device publishes session data; the wallet reconstructs the secret with
[off-chain guardian contributions](Midnight.Passport.Semantics.html#pinned-recovery-architecture).
The contract verifies signatures. Its supplied opening state may already contain
a pending recovery. The [deployment-rooted occurrence theorem](Passport.AccountRecoveryOccurrenceProperties.html)
identifies an actual prior submission for a full-account finalisation.

* **Submit.** Nothing may be pending. Epoch and nonce must match. The current recovery,
  successor device and next recovery keys must be live (neither identity nor small-order);
  the recovery keys must differ. Signatures under the current recovery and successor
  device keys must verify the same field-sized challenge binding the account, proposed
  keys, next epoch, nonce and upper time bound `u`. At `now ≤ u`, record the successor
  at counter zero and the next recovery key, set `notBefore = u + vetoWindow`, and
  advance the round. Active authority stays unchanged.
* **Cancel.** A device authorised at the current epoch and use counter can clear a
  pending recovery even after `notBefore`. Authorisation rolls the counter and
  advances the nonce and round.
* **Finalise.** At `now ≥ notBefore`, anyone can enact a pending recovery whose
  recovery key is still live. `corrected` advances the epoch, leaves the successor
  as the sole device, installs the new recovery key, clears the live payload length
  and pending fields, and advances the nonce and round.

`Chain.admit` checks time and recorded results at submission. An intervening deposit
advances the round, invalidating a recovery journal that read the old round.
The slice checks the 32-bit epoch bound at finalisation; the full account checks it
at submission. Only the historical `sourceShaped` comparator retains old device entries.

Next: [Checking custody outcomes](Passport.AccountCustody.html).

The parameter `self` is the account's byte-string domain for signing; the
logical target for `Chain` is `Contract.self = 0`.

```agda
{-# OPTIONS --safe --without-K #-}

open import Conformance.Primitives

module Passport.AccountRecovery (P : Primitives)
  (self : Primitives.Bytes32 P) where

open import Data.Nat.Base
open import Data.Product.Base
open import Data.Unit.Base

import Conformance.AccountLedger
module Ledger = Conformance.AccountLedger P
open Ledger
open import Conformance.Custody P self
open import Conformance.Recovery P self
open import Midnight.ContractDSL.Program accountLedger Assertion
open import Midnight.ContractDSL.Contract accountLedger Assertion

open Primitives P

data Gated : Set where
  withdrawUnshielded addDevice removeDevice rotateEncKey publishRecoverySession recoverCancel : Gated

Payload : Gated → Set
Payload withdrawUnshielded = Bytes32 × ℕ × Bytes32
Payload addDevice = Bytes32
Payload removeDevice = Bytes32
Payload rotateEncKey = Bytes32
Payload publishRecoverySession = PublishArgs
Payload recoverCancel = ⊤

challengeOf : (g : Gated) → Payload g → Challenge
challengeOf withdrawUnshielded (c , a , r) R pk = challengeWithdraw self R pk c a r
challengeOf addDevice e R pk = challengeAddDevice self R pk e
challengeOf removeDevice e R pk = challengeRemoveDevice self R pk e
challengeOf rotateEncKey k R pk = challengeRotateEncKey self R pk k
challengeOf publishRecoverySession (publishArgs pk′ n (φ₁ , φ₂ , φ₃ , φ₄) len w) R pk =
  challengePublish self R pk pk′ n φ₁ φ₂ φ₃ φ₄ len w
challengeOf recoverCancel _ R pk = challengeCancel self R pk

gated : (g : Gated) → Payload g → Authorisation → Program ⊤
gated g p a = do
  authorise a (challengeOf g p)
  chip g p
  where
  chip : (g : Gated) → Payload g → Program ⊤
  chip withdrawUnshielded (c , x , _) = doWithdraw c x
  chip addDevice e = doAddDevice e
  chip removeDevice e = doRemoveDevice e (pk a) (useCounter a)
  chip rotateEncKey k = doRotateEncKey k
  chip publishRecoverySession args = doPublish args
  chip recoverCancel _ = doCancel

data Name : Set where
  depositUnshielded recoverSubmit recoverFinalise : Name
  jubjub : Gated → Name

Input : Name → Set
Input depositUnshielded = Bytes32 × ℕ
Input recoverSubmit = SubmitArgs
Input recoverFinalise = ⊤
Input (jubjub g) = Payload g × Authorisation

circuit : Finalisation → (n : Name) → Input n → Program ⊤
circuit variant depositUnshielded (c , a) = deposit c a
circuit variant recoverSubmit = submitRecovery
circuit variant recoverFinalise _ = finaliseRecovery variant
circuit variant (jubjub g) (p , a) = gated g p a

assemble : Finalisation → Contract
assemble variant = record
  { self = 0 ; EntryPoint = Name ; Input = Input ; Result = λ _ → ⊤
  ; body = λ _ n a → circuit variant n a }

contract : Contract
contract = assemble corrected

module Chain = Contract contract
```
