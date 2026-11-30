{-# OPTIONS --safe --without-K #-}

open import Conformance.FullAccountTypes using (Primitives; Value)
open import Midnight.ContractDSL.SymbolicSigning using (Ownership)
import Conformance.FullAccountSignatureBinding as SignatureBinding

-- Dispatched identifies the resolved entrypoint and accepted execution of a
-- committed local transition. The signed requests and required tokens are exactly
-- those that arm computes from the state before the call. dispatched-available
-- transfers an existing token-availability premise to those requests. Commitment
-- alone does not supply it; a joint invocation supplies it to AccountSecurityProperties.
module Passport.AccountRequestDispatchProperties (P : Primitives) (address : Value) where

open import Data.List.Base using (map)
open import Data.List.Relation.Unary.All using (All)
open import Data.Maybe.Base using (just)
open import Data.Product using (Σ; uncurry′)
open import Relation.Binary.PropositionalEquality using (_≡_)

import Conformance.FullAccount as Model
open import Conformance.FullAccountTypes using (arguments)
import Passport.Account as Account
import Passport.AccountDispatchProof P as Dispatch
open import Passport.AccountLifecycle P using (RuntimeCall; executionContext)
open import Passport.AccountOccurrence P address using (Dispatched)
open Model.AccountSemantics P using (Entrypoint; RuntimeEntrypoint; resolve)

runtime-entrypoint : (call : RuntimeCall) {e : Entrypoint} →
  resolve (RuntimeCall.request call) ≡ just e → RuntimeEntrypoint e
runtime-entrypoint = Dispatch.runtime-entrypoint

dispatches : ∀ env (call : RuntimeCall) {before answer effects after} →
  Account.Transition P (executionContext address env) (RuntimeCall.request call) before
    (Account.committed answer effects) after →
  Σ Entrypoint λ e → Dispatched e env call before answer after effects
dispatches = Dispatch.dispatches address

module _ (ownership : SignatureBinding.Key P → Ownership) where
  open import Passport.AccountSecurity P address ownership
  import Passport.AccountSecurityProof P address ownership as Proof
  open Symbolic using (module Signatures)

  dispatched-requests : ∀ e env call {before answer effects after} →
    Dispatched e env call before answer after effects →
    signedRequests before env call ≡
      entrypointRequests e (executionContext address env) (arguments (RuntimeCall.request call)) before
  dispatched-requests = Proof.dispatched-requests

  dispatched-tokens : ∀ e env call {before answer effects after} →
    Dispatched e env call before answer after effects →
    requiredTokens before env call ≡ map (uncurry′ Symbolic.token)
      (entrypointRequests e (executionContext address env) (arguments (RuntimeCall.request call)) before)
  dispatched-tokens = Proof.dispatched-tokens

  dispatched-available : ∀ e env call {before answer effects after knowledge} →
    Dispatched e env call before answer after effects →
    All (Signatures.Available knowledge) (requiredTokens before env call) →
    All (λ request → Signatures.Available knowledge (uncurry′ Symbolic.token request))
      (entrypointRequests e (executionContext address env) (arguments (RuntimeCall.request call)) before)
  dispatched-available = Proof.dispatched-available
