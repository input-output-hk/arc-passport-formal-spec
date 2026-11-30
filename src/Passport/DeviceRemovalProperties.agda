{-# OPTIONS --safe --without-K #-}

open import Conformance.FullAccountTypes using (Primitives; Value)

-- Source-history exclusion for ordinary remove_device, at the literal-entry
-- boundary. Start with DeviceRemoval.Removal (guards and effect), then
-- AccountOccurrence (committed calls) and RevocationExclusion.IntroducedIn.
-- Proofs: DeviceRemovalProof; source: FullAccountBody.body removeDevice and
-- FullAccount.AccountSemantics.callerEntryAfter / deviceCall.
-- No digest injectivity, signature security, or absence conclusion is assumed.
-- The entry stays absent if no later operation introduces the same literal value.
-- Other openings of the same key can remain live. Authorisation consumes the
-- caller's current opening before running the removal body.
-- This is neither a permanent-key ban nor ledger adoption.
module Passport.DeviceRemovalProperties (P : Primitives) (address : Value) where

open import Conformance.FullAccountTypes
open import Conformance.FullAccountBody P using (removeDevice)
open import Conformance.FullAccountCrypto P using (entryAt; counter)
open import Conformance.FullAccountExecution using (Run)
open import Data.Bool.Base using (true; false)
open import Data.Empty using (⊥)
open import Passport.AccountOccurrence P address
open import Passport.DeviceRemoval P address
import Passport.DeviceRemovalProof as Implementation
open import Passport.RevocationExclusion P address
open import Relation.Binary.PropositionalEquality using (_≡_)

module Proof = Implementation P address

-- In the post-authorisation state, the body checks that the target is present and
-- differs from the rolled caller entry. It also checks that the stored count is > 1.
-- The stored count drops by one from the original state. This is not a set-size claim.
removal-evidence : ∀ {c s t} → Runs.History s →
  (event : CommittedOccurrence s t) → Resolved event (Runtime.device c removeDevice) → Removal c event
removal-evidence = Proof.removal-evidence

-- If the entry appears again, a committed operation in the intervening trace
-- installed that literal value. The operation may have used a different key.
removed-device-origin : ∀ {c s removed later} → Runs.History s →
  (event : CommittedOccurrence s removed) → Resolved event (Runtime.device c removeDevice) →
  (trace : Runs.Trace removed later) → member (removedEntry event) (fields (cell "devices" later)) ≡ true →
  IntroducedIn (removedEntry event) trace
removed-device-origin = Proof.removed-device-origin

removed-device-absent : ∀ {c s removed later} → Runs.History s →
  (event : CommittedOccurrence s removed) → Resolved event (Runtime.device c removeDevice) →
  (trace : Runs.Trace removed later) → (IntroducedIn (removedEntry event) trace → ⊥) →
  member (removedEntry event) (fields (cell "devices" later)) ≡ false
removed-device-absent = Proof.removed-device-absent

-- Only this opening is excluded: the proposed caller's source entryAt at the
-- later epoch/presented counter must compute the removed entry. No assumption
-- forbids another pre-enrolled counter or a different opening of the same key.
removed-device-call-excluded : ∀ {ownerCurve s removed later c op after} → Runs.History s →
  (removal : CommittedOccurrence s removed) → Resolved removal (Runtime.device ownerCurve removeDevice) →
  (trace : Runs.Trace removed later) → (IntroducedIn (removedEntry removal) trace → ⊥) →
  (device : CommittedOccurrence later after) → Resolved device (Runtime.device c op) →
  Run (entryAt c address (occurrenceAuth c op device) (counterValue "device_epoch" later)
    (counter (occurrenceAuth c op device))) later (removedEntry removal) later → ⊥
removed-device-call-excluded = Proof.removed-device-call-excluded
