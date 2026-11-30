{-# OPTIONS --safe --without-K #-}

open import Conformance.FullAccountTypes

-- The proof covers each of the three withdrawal operations on each of the three
-- curves. A withdrawal leaves everything outside its five writable cells unchanged.
-- In its own grant record it increments the nonce and updates the spent commitment.
-- The other fields stay the same.
-- A GrantTrace may include any refused runtime attempt. Its only committed calls
-- are grant withdrawals. Only history-confinement requires a deployment-rooted prefix.
-- These restrictions concern source-runtime writes. They do not establish
-- cryptographic binding, change recoverability or availability.
module Passport.GrantConfinementProperties (P : Primitives) (address : Value) where

open import Conformance.FullAccountExecution using (Run)
open import Conformance.FullAccountGrant P
open import Data.Maybe.Base using (just)
open import Data.Product.Base using (_×_)
import Passport.Account as Account
open import Passport.AccountLifecycle P using (RuntimeCall)
open import Passport.GrantConfinement P address
import Passport.GrantConfinementProof P address as Proof
open import Relation.Binary.PropositionalEquality using (_≡_)

source-confinement : ∀ c op ctx ga xs → Withdrawal op → ∀ {s v t} →
  Run (grantCall c op ctx ga xs) s v t → Confinement c op ctx ga xs s t
source-confinement = Proof.source-confinement

runtime-confinement : ∀ {s t} (step : Runs.Step s t) c op → Withdrawal op → ∀ {v es} →
  Runs.Step.outcome step ≡ Account.committed v es →
  Semantics.resolve (RuntimeCall.request (Runs.Step.call step)) ≡ just (Semantics.grant c op) → RuntimeConfinement step c op
runtime-confinement = Proof.runtime-confinement

trace-frame : ∀ {s t} → GrantTrace s t → Frame s t
trace-frame = Proof.trace-frame

trace-authority : ∀ {s t} → GrantTrace s t → AuthorityPreserved s t
trace-authority = Proof.trace-authority

trace-enrolled : ∀ {s t} → GrantTrace s t → ∀ entry → Enrolled entry s → Enrolled entry t
trace-enrolled = Proof.trace-enrolled

history-confinement : ∀ {s t} → Runs.History s → GrantTrace s t →
  Runs.History t × Frame s t × AuthorityPreserved s t × (∀ entry → Enrolled entry s → Enrolled entry t)
history-confinement = Proof.history-confinement
