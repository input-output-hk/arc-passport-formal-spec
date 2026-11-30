{-# OPTIONS --safe #-}

open import Relation.Binary.Definitions using (DecidableEquality)

-- See AccountCustodyProperties for the local guarantees. Interpreting the result
-- as a chain balance requires a complete initial ledger and finalized event stream.
module Passport.AccountCustodyArchitectureProperties
  (Account Asset TxId : Set)
  (_≟Account_ : DecidableEquality Account)
  (_≟Asset_ : DecidableEquality Asset)
  (_≟Id_ : DecidableEquality TxId) where

open import Data.Product using (_×_)
open import Relation.Nullary.Decidable using (Dec)

open import CategoricalCrypto.Channel.Core
open import CategoricalCrypto.Machine.Core
open import CategoricalCrypto.Machine.Relay
open import Midnight.Passport.Semantics using (MachineModel)
import Passport.AccountCustodyArchitecture
import Passport.AccountCustodyArchitectureProof

module A = Passport.AccountCustodyArchitecture
  Account Asset TxId _≟Account_ _≟Asset_ _≟Id_
module Proof = Passport.AccountCustodyArchitectureProof
  Account Asset TxId _≟Account_ _≟Asset_ _≟Id_
open A.C.Ledger using (State; Transaction; Key)

module Execution
  (Authorized : State → Transaction → Set)
  (authorized? : ∀ s t → Dec (Authorized s t)) where

  module Deployment
    (TBDᶜ SYNCᶜ : Channel)
    (SignRequest Signature : Set)
    (WitnessRequest WitnessResponse LedgerWrite WalletState : Set)
    (UserRequest ChainResult : Set) where

    module D = A.Execution.Deployment Authorized authorized? TBDᶜ SYNCᶜ
      SignRequest Signature
      WitnessRequest WitnessResponse LedgerWrite WalletState UserRequest ChainResult
    module P = Proof.Execution.Deployment Authorized authorized? TBDᶜ SYNCᶜ
      SignRequest Signature
      WitnessRequest WitnessResponse LedgerWrite WalletState UserRequest ChainResult
    open D using (Components; machineModel)

    module Theorem (components : Components)
      (s₀ : Machine.State (MachineModel.⟦architecture⟧ (machineModel components)))
      (key : Key) where

      module O = D.Observation components s₀ key
      open O.Theorem using (module G; pkRelay)

      -- For this key, every query step must forward the query, and every reply
      -- step must forward the reply. Both kinds of forwarding step exist in
      -- every relay state. A user answer requires the matching custody reply
      -- on that same step.
      -- After any trace, Sound bounds each enabled answer by the initial custody
      -- balance plus adopted receipts, less sends and fees. EventuallyAccurate
      -- says there is a continuation with zero net flow (possibly empty) after
      -- which an exact answer is enabled. It does not guarantee delivery.
      preservation-of-value
        : ForwardsQuery pkRelay → ForwardsAnswer pkRelay
        → NoInvention pkRelay → Responsive pkRelay
        → G.Sound × G.EventuallyAccurate
      preservation-of-value = P.Theorem.preservation-of-value components s₀ key
