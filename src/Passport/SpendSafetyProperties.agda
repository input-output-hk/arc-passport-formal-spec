{-# OPTIONS --safe --without-K #-}

open import Conformance.FullAccountTypes
import Conformance.FullAccountSignatureBinding as SignatureBinding
open import Midnight.ContractDSL.SymbolicSigning using (Ownership)

-- Local declared effects, not ledger adoption. A signing step after the
-- observed transfer cannot supply its token or witness its authorization.
-- Certificates and invocation selection: SpendSafety. Proofs: SpendSafetyProof.
module Passport.SpendSafetyProperties (P : Primitives) (address : Value)
  (ownership : SignatureBinding.Key P → Ownership) where

open import Conformance.FullAccountBody P
open import Conformance.FullAccountLayouts
open import Data.Empty using (⊥)
open import Data.Nat.Base using (_<_; _≤_)
open import Data.Sum.Base using (_⊎_)
open import Passport.AccountOccurrence P address
import Passport.AccountSecurity P address ownership as Security
import Passport.DeviceRemoval P address as Removal
open import Passport.GrantReplay P address using (SameIssuance; RelevantRequestBinding)
open import Passport.RevocationExclusion P address
import Passport.SpendEffectEvidence P address ownership as Outgoing
open import Passport.SpendSafety P address ownership
import Passport.SpendSafetyProof P address ownership as Proof
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

open Security using (module Histories; module Symbolic)
open Symbolic using (token)

private variable
  end : Histories.JointState
  s t : State
  knowledge : Symbolic.Signatures.State
  event : CommittedOccurrence s t

-- Movement, live entry/record classification and message-level origin need no
-- opening or request agreement beyond the invocation itself. Exact request
-- provenance requires agreement with earlier honest issuances. Only the grant
-- branch asks for policy openings (scope) or historical/current spent agreement (cap).
symbolic-spend-safety : (history : Histories.History end)
  (found : InvocationIn {knowledge = knowledge} event (Histories.History.execution history)) →
  Outgoing.Outgoing event → SpendSafety (beforeInvocation history found) event
symbolic-spend-safety = Proof.symbolic-spend-safety

-- Expiry is evaluated at the spend, not at a prior state of the trace.
expired-grant-excluded : ∀ {s t} {event : CommittedOccurrence s t} {before : Runs.History s}
  (source : GrantAuthority before event) →
  let expires = number (scopeExpiresAt (grantScope (GrantAuthority.recordValue source)))
  in expires ≢ 0 → expires ≤ blockTime (occurrenceContext event) → ⊥
expired-grant-excluded = Proof.expired-grant-excluded

-- Structural request separation, even when nonces coincide. These results do
-- not separate encoded tokens or derive the stamps of particular issuances.
device-grant-requests-distinct : ∀ {s t u v} {d : CommittedOccurrence s t}
  {g : CommittedOccurrence u v} {before} (device : DeviceAuthority d) (grant : GrantAuthority before g) →
  DeviceAuthority.request device ≢ GrantAuthority.request grant
device-grant-requests-distinct = Proof.device-grant-requests-distinct

module _ {s t u v} {e : CommittedOccurrence s t} {e′ : CommittedOccurrence u v} {before before′}
    (a : GrantAuthority before e) (b : GrantAuthority before′ e′) where

  distinct-grant-identifiers : GrantAuthority.identifier a ≢ GrantAuthority.identifier b →
    GrantAuthority.request a ≢ GrantAuthority.request b
  distinct-grant-identifiers = Proof.distinct-grant-identifiers a b

  distinct-grant-stamps : grantIssuedAt (GrantAuthority.recordValue a) ≢ grantIssuedAt (GrantAuthority.recordValue b) →
    GrantAuthority.request a ≢ GrantAuthority.request b
  distinct-grant-stamps = Proof.distinct-grant-stamps a b

------------------------------------------------------------------------
-- Authority across invocations
------------------------------------------------------------------------

-- The earlier occurrence is selected in the spend's strict prefix. Projection
-- drops signing steps but retains every account attempt between the calls.
-- Token exclusion needs pair-specific request binding and concerns symbolic
-- tokens, not the reuse of signature bytes.
module _ {s t end knowledge} {event : CommittedOccurrence s t} (history : Histories.History end)
    (found : InvocationIn {knowledge = knowledge} event (Histories.History.execution history)) where
  private
    prefix = beforeInvocation history found
    rooted = Histories.contractHistory prefix

  module _ {u v earlierKnowledge} {earlier : CommittedOccurrence u v}
      (prior : InvocationIn {knowledge = earlierKnowledge} earlier (Histories.History.execution prefix)) where
    private before = Histories.contractHistory (beforeInvocation prefix prior)

    interveningCalls : Runs.Trace v s
    interveningCalls = Histories.contractTrace (strictSuffix prior)

    device-request-not-replayed : (old : DeviceAuthority earlier) (next : DeviceAuthority event) →
      DeviceAuthority.request old ≢ DeviceAuthority.request next
    device-request-not-replayed = Proof.device-request-not-replayed history found prior

    device-token-not-replayed : (old : DeviceAuthority earlier) (next : DeviceAuthority event) →
      let module O = DeviceAuthority old
          module N = DeviceAuthority next
      in RelevantRequestBinding O.signingKey O.request N.signingKey N.request →
        token O.signingKey O.request ≢ token N.signingKey N.request
    device-token-not-replayed = Proof.device-token-not-replayed history found prior

    grant-request-not-replayed : (old : GrantAuthority before earlier) (next : GrantAuthority rooted event) →
      SameIssuance (GrantAuthority.use old) interveningCalls (GrantAuthority.use next) →
      GrantAuthority.request old ≢ GrantAuthority.request next
    grant-request-not-replayed = Proof.grant-request-not-replayed history found prior

    grant-token-not-replayed : (old : GrantAuthority before earlier) (next : GrantAuthority rooted event) →
      let module O = GrantAuthority old
          module N = GrantAuthority next
      in SameIssuance O.use interveningCalls N.use → RelevantRequestBinding O.signingKey O.request N.signingKey N.request →
        token O.signingKey O.request ≢ token N.signingKey N.request
    grant-token-not-replayed = Proof.grant-token-not-replayed history found prior

    -- These are exclusions of an old entry or issuance, not permanent key bans.
    removed-device-reintroduced : ∀ {ownerCurve} → Resolved earlier (Runtime.device ownerCurve removeDevice) →
      (next : DeviceAuthority event) → DeviceAuthority.currentEntry next ≡ Removal.removedEntry earlier →
      IntroducedIn (Removal.removedEntry earlier) interveningCalls
    removed-device-reintroduced = Proof.removed-device-reintroduced history found prior

    post-recovery-device-origin : Resolved earlier Runtime.finaliseRecovery → (next : DeviceAuthority event) →
      let entry = DeviceAuthority.currentEntry next in
      (entry ≡ recoverySuccessor earlier) ⊎ IntroducedIn entry interveningCalls
    post-recovery-device-origin = Proof.post-recovery-device-origin history found prior

    revoked-grant-reissued : ∀ {ownerCurve} → Resolved earlier (Runtime.device ownerCurve revokeGrant) →
      (next : GrantAuthority rooted event) → GrantAuthority.identifier next ≡ revocationIdentifier earlier →
      ReissuedIn (revocationIdentifier earlier) interveningCalls
    revoked-grant-reissued = Proof.revoked-grant-reissued history found prior

    post-recovery-grant-epoch : Resolved earlier Runtime.finaliseRecovery →
      (next : GrantAuthority rooted event) →
      counterValue "device_epoch" u < number (grantEpoch (GrantAuthority.recordValue next))
    post-recovery-grant-epoch = Proof.post-recovery-grant-epoch history found prior

    post-revoke-all-grant-generation : ∀ {ownerCurve} →
      Resolved earlier (Runtime.device ownerCurve revokeAllGrants) → (next : GrantAuthority rooted event) →
      counterValue "grant_generation" u < number (grantGeneration (GrantAuthority.recordValue next))
    post-revoke-all-grant-generation = Proof.post-revoke-all-grant-generation history found prior
