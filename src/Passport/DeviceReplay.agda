{-# OPTIONS --safe --without-K #-}

open import Conformance.FullAccountTypes

-- The exact request comes from the executed challenge, not from a guessed
-- preimage or by reusing the call's raw arguments. See DeviceReplayProperties.
module Passport.DeviceReplay (P : Primitives) (address : Value) where

open import Conformance.FullAccountBody P
open import Conformance.FullAccountDeviceSecurity P
open import Data.Product.Base using (proj₁; proj₂)
import Midnight.ContractDSL.SymbolicSigning as Signing
open import Passport.AccountOccurrence P address
import Passport.AccountSecurity as Security

private
  -- calledRequest computes the source request independently of ownership.
  module Source = Security P address (λ _ → Signing.attacker)

record DeviceUse (before after : State) : Set where
  field curve : Curve
        operation : Operation
        event : CommittedOccurrence before after
        resolved : Resolved event (Runtime.device curve operation)
        evidence : DeviceCall curve operation (occurrenceContext event) (occurrenceArguments event)
          before (CommittedOccurrence.answer event) after

  nonce = number (DeviceCall.nonce evidence)
  signingKey = proj₁ (Source.calledRequest evidence)
  request = proj₂ (Source.calledRequest evidence)
