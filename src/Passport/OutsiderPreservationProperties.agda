{-# OPTIONS --safe --without-K #-}

open import Conformance.FullAccountTypes using (Primitives; Value)

-- An outsider trace contains only accepted shielded or unshielded deposits and
-- refused runtime attempts, so it excludes successful bootstrap and recovery
-- finalisation. The classification depends on the calls and their outcomes,
-- not on who called.
module Passport.OutsiderPreservationProperties (P : Primitives) (address : Value) where

open import Conformance.FullAccountTypes
open import Data.Empty using (⊥)
open import Data.Maybe.Base using (just)
open import Data.Nat.Base using (_+_; _<ᵇ_; _^_)
open import Data.Bool.Base using (true)
open import Data.Product.Base using (_×_)
open import Relation.Binary.PropositionalEquality using (_≡_)
import Passport.Account as Account
open import Passport.AccountLifecycle P using (RuntimeCall)
open import Passport.OutsiderPreservation P address
import Passport.OutsiderPreservationProof as Proof

-- The state still has a deployment-rooted history, and enrolled entries stay in
-- the device set. The trace preserves stored authority and recovery data. Only
-- the unshielded balance map, round and inbox (including its counter) may change.
rooted-outsider-preservation : ∀ {s t} → Runs.History s → (trace : OutsiderTrace s t) →
  Runs.History t × Frame s t × ResourcesPreserved s t ×
  (∀ entry → Enrolled entry s → Enrolled entry t)
rooted-outsider-preservation = Proof.history-preserved P address

-- Each accepted deposit costs one round; refusals cost none. Shielded deposits
-- also use inbox capacity. The round budget assumes the initial round fits Uint64.
exact-round-cost : ∀ {s t} (trace : OutsiderTrace s t) → RoundCost trace
exact-round-cost = Proof.round-cost P address

finite-round-budget : ∀ {s t} (trace : OutsiderTrace s t) → RoundFits s →
  ((successfulDeposits trace + roundValue s) <ᵇ 2 ^ 64) ≡ true
finite-round-budget = Proof.round-budget P address

successful-bootstrap-excluded : ∀ call c {v es} →
  Semantics.resolve (RuntimeCall.request call) ≡ just (Semantics.activation c) →
  OutsiderAction call (Account.committed v es) → ⊥
successful-bootstrap-excluded = Proof.activation-excluded P address

successful-finalisation-excluded : ∀ call {v es} →
  Semantics.resolve (RuntimeCall.request call) ≡ just Semantics.finaliseRecovery →
  OutsiderAction call (Account.committed v es) → ⊥
successful-finalisation-excluded = Proof.finalisation-excluded P address
