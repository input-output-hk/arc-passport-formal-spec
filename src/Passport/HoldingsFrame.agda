{-# OPTIONS --safe --without-K #-}

module Passport.HoldingsFrame where

import Conformance.FullAccount as Model
import Conformance.FullAccountBody as Body
import Conformance.FullAccountTypes as Native
open import Data.List.Base using (List; []; _++_)
open import Data.List.Relation.Unary.All using (All)
open import Data.Maybe.Base using (just)
open import Data.Nat.Base using (ℕ; _+_; _<_)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Unit.Base using (⊤)
import Midnight.ContractDSL.Lifecycle as Generic
import Passport.Account as Account
import Passport.AccountLifecycle as Lifecycle
import Passport.MovementAccounting as MovementAccounting
import Passport.SpendEffect as Spend
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (ε; _◅_)
open import Relation.Binary.Definitions using (DecidableEquality)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Nullary.Decidable using (Dec)

module Local (P : Native.Primitives) where
  open Model.AccountSemantics P
  open Body P using (Operation; appendInbox; rotateEncKey; addDevice; removeDevice;
    issueGrant; revokeGrant; revokeAllGrants; publishRecovery; cancelRecovery)
  open Lifecycle P

  data AdministrativeDevice : Operation → Set where
    append-inbox : AdministrativeDevice appendInbox
    rotate-encryption-key : AdministrativeDevice rotateEncKey
    add-device : AdministrativeDevice addDevice
    remove-device : AdministrativeDevice removeDevice
    issue-grant : AdministrativeDevice issueGrant
    revoke-grant : AdministrativeDevice revokeGrant
    revoke-all-grants : AdministrativeDevice revokeAllGrants
    publish-recovery : AdministrativeDevice publishRecovery
    cancel-recovery : AdministrativeDevice cancelRecovery

  data AdministrativeEntry : Entrypoint → Set where
    activate : ∀ {c} → AdministrativeEntry (activation c)
    device-admin : ∀ {c op} → AdministrativeDevice op → AdministrativeEntry (device c op)
    submit-recovery : AdministrativeEntry submitRecovery
    finalise-recovery : AdministrativeEntry finaliseRecovery

  AdministrativeCall : RuntimeCall → Set
  AdministrativeCall call = Σ Entrypoint λ e →
    resolve (RuntimeCall.request call) ≡ just e × AdministrativeEntry e

  observationMovements : Account.Observation → List Spend.Movement
  observationMovements (Account.committed _ effects) = Spend.movements effects
  observationMovements (Account.reverted _) = []

  module Traces (address : Native.Value) where
    module Runs = Generic.Runs lifecycle address

    AdministrativeRun : ∀ {s t} → Runs.Trace s t → Set
    AdministrativeRun ε = ⊤
    AdministrativeRun (invocation ◅ rest) = allowed (Runs.Step.outcome invocation) × AdministrativeRun rest
      where
      allowed : Account.Observation → Set
      allowed (Account.committed _ _) = AdministrativeCall (Runs.Step.call invocation)
      allowed (Account.reverted _) = ⊤

    traceMovements : ∀ {s t} → Runs.Trace s t → List Spend.Movement
    traceMovements ε = []
    traceMovements (invocation ◅ rest) = observationMovements (Runs.Step.outcome invocation) ++ traceMovements rest

module Ledger
  (AccountId Asset TxId : Set)
  (_≟Account_ : DecidableEquality AccountId)
  (_≟Asset_ : DecidableEquality Asset)
  (_≟Id_ : DecidableEquality TxId) where

  module M = MovementAccounting AccountId Asset TxId _≟Account_ _≟Asset_ _≟Id_
  open M hiding (module Execution)
  open L hiding (module Execution)

  Relevant : AccountId → Asset → Movement → Set
  Relevant a x m = (a , x) ≡ (account m , movementAsset m) × 0 < quantity m

  transferDebitContribution : Movement → AccountId → Asset → ℕ
  transferDebitContribution m a x with leg (movementId m)
  ... | outgoing _ = debitContribution m a x
  ... | incoming _ = 0
  ... | feeDebit = 0

  transferDebits : List Movement → AccountId → Asset → ℕ
  transferDebits ms a x = movementSum (λ m → transferDebitContribution m a x) ms

  TransferNeutral : List Movement → AccountId → Asset → Set
  TransferNeutral ms a x = transferDebits ms a x ≡ movementCredits ms a x

  SelfTransfers : Transaction → Result → Set
  SelfTransfers tx (accepted _) = All (λ p → sender p ≡ recipient p) (transfers tx)
  SelfTransfers _ (rejected _) = ⊤

  module Execution
    (Authorized : State → Transaction → Set)
    (authorized? : ∀ s t → Dec (Authorized s t)) where

    open L.Execution Authorized authorized?
    open M.Execution Authorized authorized?

    SelfTransferRun : ∀ {s t} → Finalized s t → Set
    SelfTransferRun done = ⊤
    SelfTransferRun (step {s = s} tx rest) = SelfTransfers tx (finalize s tx) × SelfTransferRun rest

    FeeSource : ∀ {s t} → Finalized s t → AccountId → Asset → Set
    FeeSource history a x = Σ Movement λ m →
      LedgerMovement history m × Relevant a x m × leg (movementId m) ≡ feeDebit

    record FeeOnlyDebit {s t} (history : Finalized s t) (a : AccountId) (x : Asset) : Set where
      field debited : balance t a x + movementFees (accounting history) a x ≡ balance s a x
            attributed : balance t a x ≢ balance s a x →
              balance t a x < balance s a x × FeeSource history a x
