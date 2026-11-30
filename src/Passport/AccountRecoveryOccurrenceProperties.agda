{-# OPTIONS --safe --without-K #-}

open import Conformance.FullAccountTypes using (Primitives; Value)

-- In a deployment-rooted history, a pending recovery comes from an accepted
-- submission with no intervening accepted submit, cancel or finalise.
-- A committed finalisation occurs at or after that submission's deadline.
-- It installs the successor as the sole device entry and installs the submitted
-- recovery key. Passport.AccountSecurityProof.finalisation-enacts-occurrence
-- gives the guard evidence for both calls in that history.
module Passport.AccountRecoveryOccurrenceProperties (P : Primitives) (address : Value) where

open import Data.Bool.Base using (true)
open import Data.List.Base using (List)
open import Data.Maybe.Base using (just)
open import Data.Product using (_,_)
open import Level using (0ℓ)
open import Relation.Binary.PropositionalEquality using (_≡_)

open import Conformance.FullAccountTypes
import Midnight.ContractDSL.AdversarialLifecycle as Adversarial
import Midnight.ContractDSL.SymbolicSigning as Signing
import Passport.Account as Account
open import Passport.AccountLifecycle P
open import Passport.AccountRecoveryOccurrence P address
import Passport.AccountRecoveryOccurrenceProof P address as Proof

pending-origin : ∀ {s p} (h : Runs.History s) → Recovery.Stores s "pending_recovery" p →
  flag p ≡ true → PendingOrigin (Runs.History.execution h)
pending-origin = Proof.pending-origin

finalisation-enacts-occurrence : ∀ env (call : RuntimeCall) {before answer effects after} →
  (h : Runs.History before) →
  Semantics.resolve (RuntimeCall.request call)
    ≡ just Semantics.finaliseRecovery →
  Account.Transition P (executionContext address env) (RuntimeCall.request call) before
    (Account.committed answer effects) after →
  EnactsOccurrence (executionContext address env) (Runs.History.execution h) after
finalisation-enacts-occurrence = Proof.finalisation-enacts-occurrence

-- The joint result projects the contract trace and omits signing steps.
-- For AccountSecurity.Histories, instantiate S with AccountSecurity.Symbolic.interface
-- and required with AccountSecurity.requiredTokens (at the same P/address/ownership).
module Joint (S : Signing.Interface 0ℓ)
  (required : State → Environment → RuntimeCall → List (Signing.Model.Token S)) where
  module Histories = Adversarial.Joint lifecycle address S required
  private module JointProof = Proof.Joint S required

  joint-pending-origin : ∀ {s knowledge p} (h : Histories.History (s , knowledge)) →
    Recovery.Stores s "pending_recovery" p → flag p ≡ true →
    PendingOrigin (Histories.contractTrace (Histories.History.execution h))
  joint-pending-origin = JointProof.joint-pending-origin
