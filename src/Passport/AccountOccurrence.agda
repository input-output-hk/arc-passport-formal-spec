{-# OPTIONS --safe --without-K #-}

open import Conformance.FullAccountTypes using (Primitives; Value)

-- Committed local runtime calls, with their actual dispatcher witnesses.
-- Deployment-rooted histories are defined in AccountLifecycle; an occurrence
-- alone assumes neither such a history nor a signing/ownership interpretation.
module Passport.AccountOccurrence (P : Primitives) (address : Value) where

import Conformance.FullAccount as Model
open import Conformance.FullAccountBody P using (Operation)
open import Conformance.FullAccountCrypto P using (Auth; counter)
open import Conformance.FullAccountDeviceSecurity P using (deviceArguments; deviceAuth)
open import Conformance.FullAccountTypes
open import Data.List.Base using (List)
open import Data.Maybe.Base using (Maybe; just)
open import Data.Nat.Base using (ℕ; suc)
open import Data.String.Base using (String)
import Passport.Account as Account
open import Passport.AccountLifecycle P hiding (environment)
open import Relation.Binary.PropositionalEquality using (_≡_)

module Runtime = Model.AccountSemantics P

-- Resolution uses the actual dispatcher's source entrypoint table.
resolve : RawCall → Maybe Runtime.Entrypoint
resolve request = Runtime.lookupEntrypoint (name request) Runtime.entrypoints

callArguments : RuntimeCall → List Value
callArguments call = arguments (RuntimeCall.request call)

callAuth : Curve → Operation → RuntimeCall → Auth
callAuth c op call = deviceAuth c op (callArguments call)

nextAuthCounter : Curve → Operation → RuntimeCall → ℕ
nextAuthCounter c op call = suc (counter (callAuth c op call))

callIdentifier : Operation → RuntimeCall → Value
callIdentifier op call = get 0 (deviceArguments op (callArguments call))

counterValue : String → State → ℕ
counterValue label s = number (cell label s)

record CommittedOccurrence (s t : State) : Set where
  constructor occurrence
  field environment : Environment
        call : RuntimeCall
        answer : Value
        effects : List Effect
        executed : Account.Transition P (executionContext address environment)
          (RuntimeCall.request call) s (Account.committed answer effects) t

occurrenceContext : ∀ {s t} → CommittedOccurrence s t → Context
occurrenceContext event = executionContext address (CommittedOccurrence.environment event)

occurrenceArguments : ∀ {s t} → CommittedOccurrence s t → List Value
occurrenceArguments event = callArguments (CommittedOccurrence.call event)

occurrenceAuth : ∀ {s t} → Curve → Operation → CommittedOccurrence s t → Auth
occurrenceAuth c op event = callAuth c op (CommittedOccurrence.call event)

Resolved : ∀ {s t} → CommittedOccurrence s t → Runtime.Entrypoint → Set
Resolved event entrypoint = resolve (RuntimeCall.request (CommittedOccurrence.call event)) ≡ just entrypoint
