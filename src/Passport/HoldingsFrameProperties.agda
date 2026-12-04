{-# OPTIONS --safe --without-K #-}

-- I-12.3. Local execution and abstract ledger finalization make different claims.
module Passport.HoldingsFrameProperties where

import Conformance.FullAccountTypes as Native
open import Data.List.Base using ([])
open import Data.Nat.Base using (_+_)
open import Data.Product.Base using (Σ; _×_)
import Passport.Account as Account
import Passport.AccountLifecycle as Lifecycle
import Passport.HoldingsFrame as Frame
import Passport.HoldingsFrameProof as Proof
open import Passport.UnshieldedAccounting using (balanceMap)
open import Relation.Binary.Definitions using (DecidableEquality)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Nullary.Decidable using (Dec)

module Local (P : Native.Primitives) where
  open Frame.Local P hiding (module Traces)
  open Lifecycle P using (RuntimeCall)
  module LocalProof = Proof.Local P

  -- Classification follows dispatch: device activation; inbox append and
  -- encryption-key rotation; device add/remove; grant issue/revoke/revoke-all;
  -- recovery publish/cancel/submit/finalise. It covers every device curve.
  -- Deposits and withdrawals are not administrative; deployment is not a
  -- runtime call. A grant-authorized withdrawal is still a withdrawal.
  --
  -- The shielded input comes from the call environment, not a balance map in
  -- account state. The empty journal rules out shielded receipts, consumption
  -- and creation as well as unshielded receipts and sends. It does not assert
  -- equality of any off-model shielded inventory, or rule out a ledger fee.
  administrative-step : ∀ ctx (call : RuntimeCall) {s t o} → AdministrativeCall call →
    Account.Transition P ctx (RuntimeCall.request call) s o t →
    observationMovements o ≡ [] × balanceMap t ≡ balanceMap s
  administrative-step = LocalProof.administrative-step

  refused-frame : ∀ ctx call {s t error} →
    Account.Transition P ctx call s (Account.reverted error) t →
    observationMovements (Account.reverted error) ≡ [] × balanceMap t ≡ balanceMap s
  refused-frame = LocalProof.refused-frame

  module Traces (address : Native.Value) where
    open Frame.Local.Traces P address

    -- From any start state, at one account address. Every committed call must
    -- be administrative; refusals of any runtime call may occur in the trace.
    administrative-trace : ∀ {s t} (trace : Runs.Trace s t) → AdministrativeRun trace →
      traceMovements trace ≡ [] × balanceMap t ≡ balanceMap s
    administrative-trace = LocalProof.Traces.administrative-trace address

module Ledger
  (AccountId Asset TxId : Set)
  (_≟Account_ : DecidableEquality AccountId)
  (_≟Asset_ : DecidableEquality Asset)
  (_≟Id_ : DecidableEquality TxId) where

  open Frame.Ledger AccountId Asset TxId _≟Account_ _≟Asset_ _≟Id_ hiding (module Execution)
  open M hiding (module Execution)
  open L hiding (module Execution)
  module LedgerProof = Proof.Ledger AccountId Asset TxId _≟Account_ _≟Asset_ _≟Id_

  module Execution
    (Authorized : State → Transaction → Set)
    (authorized? : ∀ s t → Dec (Authorized s t)) where

    open L.Execution Authorized authorized?
    open M.Execution Authorized authorized?
    open Frame.Ledger.Execution AccountId Asset TxId _≟Account_ _≟Asset_ _≟Id_ Authorized authorized?
    module P = LedgerProof.Execution Authorized authorized?

    -- An actual balance change needs a positive posting for the same account
    -- and asset, attributed to a valid attempt. Rejections post nothing. A
    -- posting is not sufficient for change: gross legs can cancel.
    changed-has-movement : ∀ {s t} (history : Finalized s t) a x →
      balance t a x ≢ balance s a x → Σ Movement λ m → LedgerMovement history m × Relevant a x m
    changed-has-movement = P.changed-has-movement

    -- With equal gross transfer debits and credits at the key, the decrease
    -- equals the total charged fees at that key. Any change then gives a
    -- positive fee leg attributed to its accepted transaction and payer.
    fee-only : ∀ {s t} (history : Finalized s t) a x →
      TransferNeutral (accounting history) a x → FeeOnlyDebit history a x
    fee-only = P.fee-only

    fees-explain-balance-only-if-neutral : ∀ {s t} (history : Finalized s t) a x →
      balance t a x + movementFees (accounting history) a x ≡ balance s a x →
      TransferNeutral (accounting history) a x
    fees-explain-balance-only-if-neutral = P.fees-explain-balance-only-if-neutral

    -- Two gross legs still post for each accepted self-transfer; they cancel
    -- at the balance, not in the ledger's funding test.
    self-transfer-fee-only : ∀ {s t} (history : Finalized s t) a x →
      SelfTransferRun history → FeeOnlyDebit history a x
    self-transfer-fee-only = P.self-transfer-fee-only
