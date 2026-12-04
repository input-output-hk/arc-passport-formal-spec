{-# OPTIONS --safe --without-K #-}

open import Conformance.FullAccountTypes
import Conformance.FullAccountSignatureBinding as SignatureBinding
open import Midnight.ContractDSL.SymbolicSigning using (Ownership)

module Passport.SpendSafetyProof (P : Primitives) (address : Value)
  (ownership : SignatureBinding.Key P → Ownership) where

open import Conformance.FullAccountBody P
import Conformance.FullAccountDeviceSecurityProperties P as Devices
import Conformance.FullAccountGrantScopeProof P as Scope
open import Conformance.FullAccountGrantSecurity P
open import Conformance.FullAccountLayouts
import Conformance.FullAccountSignatureBindingProperties P as BindingFacts
open import Data.Bool.Base using (true)
open import Data.Empty using (⊥)
open import Data.List.Base using ([]; _∷_; map)
open import Data.List.Properties using (∷-injectiveˡ; ∷-injectiveʳ)
import Data.List.Relation.Unary.All as All
open import Data.Maybe.Base using (just)
open import Data.Nat.Base using (_<_; _≤_)
open import Data.Nat.Properties using (<⇒≱)
open import Data.Product.Base using (Σ; _,_; proj₂; uncurry′)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
import Midnight.ContractDSL.SymbolicSigningProperties as SigningFacts
open import Passport.AccountOccurrence P address
import Passport.AccountSecurity P address ownership as Security
import Passport.DeviceReplayProperties P address as DeviceReplay
import Passport.DeviceRemoval P address as Removal
import Passport.DeviceRemovalProperties P address as RemovalFacts
import Passport.GrantEffectsProof P as GrantEffects
open import Passport.GrantReplay P address using (SameIssuance; RelevantRequestBinding; nonceView)
import Passport.GrantReplayProperties P address as GrantReplay
open import Passport.RevocationExclusion P address
import Passport.RevocationExclusionProof P address as RevocationProof
import Passport.RevocationExclusionProperties P address as Revocation
import Passport.SpendEffectEvidence P address ownership as Outgoing
import Passport.SpendEffectProperties P address ownership as OutgoingFacts
open import Passport.SpendSafety P address ownership
import Passport.TransactionSafetyProof P address ownership as Transaction
open import Relation.Binary.PropositionalEquality

open Security using (module Histories; module Symbolic)
open Symbolic using (token)

private variable
  end : Histories.JointState
  s t : State
  knowledge : Symbolic.Signatures.State
  event : CommittedOccurrence s t

private
  classify : ∀ {s t} (before : Runs.History s) {event : CommittedOccurrence s t} {request} →
    Outgoing.SignedMovement event request → SpendAuthority before event request
  classify before (Outgoing.deviceMovement {c} {op} w resolved d _ _ _ _) = byDevice record
    { curve = c ; operation = op ; resolved = resolved ; evidence = d
    ; consumedCredentials = Devices.consumed-credentials-refused c op d (Transaction.withdrawal-frame w) }
  classify before {event} (Outgoing.grantMovement {c} {op} _ resolved g _ _ _ _) = byGrant record
    { curve = c ; operation = op ; resolved = resolved ; finalState = g
    ; scope = Scope.evidence-scope E
    ; cap = λ agreed current → Transaction.historical-cap {c = c} {op = op} {xs = occurrenceArguments event}
        before agreed current E }
    where E = GrantFinalState.callEvidence g

  encoding : ∀ {s t} {event : CommittedOccurrence s t} {request} →
    Outgoing.SignedMovement event request → Σ Value (Security.Encodes request)
  encoding (Outgoing.deviceMovement _ _ _ checked encoded _ _) = Security.Binding.signedDigest checked , encoded
  encoding (Outgoing.grantMovement _ _ _ checked encoded _ _) = Security.Binding.signedDigest checked , encoded

symbolic-spend-safety : (history : Histories.History end)
  (found : InvocationIn {knowledge = knowledge} event (Histories.History.execution history)) →
  Outgoing.Outgoing event → SpendSafety (beforeInvocation history found) event
symbolic-spend-safety {knowledge = knowledge} {event = event} history found observed = record
  { movement = movement ; authority = classify before M.signedMovement
  ; tokenOrigin = SigningFacts.Properties.signature-provenance Symbolic.interface trace available
  ; provenance = λ agreed → BindingFacts.request-provenance ownership (λ r → r) encoded trace
      (agreed digest encoded) available }
  where
  prefix = beforeInvocation history found
  before = Histories.contractHistory prefix
  trace = Histories.signingHistory prefix
  movement = OutgoingFacts.outgoing-coverage observed
  module M = Outgoing.OutgoingCoverage movement
  open Σ (encoding M.signedMovement) renaming (proj₁ to digest; proj₂ to encoded)
  singleton : ∀ {τ} → All.All (Symbolic.Signatures.Available knowledge) (τ ∷ []) →
    Symbolic.Signatures.Available knowledge τ
  singleton (a All.∷ _) = a
  available = singleton (subst (All.All (Symbolic.Signatures.Available knowledge))
    (cong (map (uncurry′ token)) M.actualRequest) (invocationTokens found))

expired-grant-excluded : ∀ {s t} {event : CommittedOccurrence s t} {before : Runs.History s}
  (source : GrantAuthority before event) →
  let expires = number (scopeExpiresAt (grantScope (GrantAuthority.recordValue source)))
  in expires ≢ 0 → expires ≤ blockTime (occurrenceContext event) → ⊥
expired-grant-excluded source nonzero elapsed with LiveGrant.unexpired (GrantAuthority.live source)
... | inj₁ noExpiry = nonzero noExpiry
... | inj₂ beforeExpiry = <⇒≱ beforeExpiry elapsed

-- The domain flag and the first two grant challenge atoms are part of the
-- raw source request, irrespective of how a primitive encodes that request.
device-grant-requests-distinct : ∀ {s t u v} {d : CommittedOccurrence s t}
  {g : CommittedOccurrence u v} {before} (device : DeviceAuthority d) (grant : GrantAuthority before g) →
  DeviceAuthority.request device ≢ GrantAuthority.request grant
device-grant-requests-distinct device grant ()

private
  same-atoms : ∀ {ch ch′ scheme scheme′} →
    Security.Binding.operationRequest ch scheme ≡ Security.Binding.operationRequest ch′ scheme′ →
    Security.Binding.Challenge.atoms ch ≡ Security.Binding.Challenge.atoms ch′
  same-atoms refl = refl

module _ {s t u v} {e : CommittedOccurrence s t} {e′ : CommittedOccurrence u v} {before before′}
    (a : GrantAuthority before e) (b : GrantAuthority before′ e′) where

  distinct-grant-identifiers : GrantAuthority.identifier a ≢ GrantAuthority.identifier b →
    GrantAuthority.request a ≢ GrantAuthority.request b
  distinct-grant-identifiers different same = different (cong proj₂ (∷-injectiveˡ (same-atoms same)))

  distinct-grant-stamps : grantIssuedAt (GrantAuthority.recordValue a) ≢ grantIssuedAt (GrantAuthority.recordValue b) →
    GrantAuthority.request a ≢ GrantAuthority.request b
  distinct-grant-stamps different same = different (cong proj₂ (∷-injectiveˡ (∷-injectiveʳ (same-atoms same))))

module _ {s t end knowledge} {event : CommittedOccurrence s t} (history : Histories.History end)
    (found : InvocationIn {knowledge = knowledge} event (Histories.History.execution history)) where
  private
    prefix = beforeInvocation history found
    rooted = Histories.contractHistory prefix

  module _ {u v earlierKnowledge} {earlier : CommittedOccurrence u v}
      (prior : InvocationIn {knowledge = earlierKnowledge} earlier (Histories.History.execution prefix)) where
    private
      before = Histories.contractHistory (beforeInvocation prefix prior)
      between = Histories.contractTrace (strictSuffix prior)

    device-request-not-replayed : (old : DeviceAuthority earlier) (next : DeviceAuthority event) →
      DeviceAuthority.request old ≢ DeviceAuthority.request next
    device-request-not-replayed old next = DeviceReplay.historical-request-separated before
      (DeviceAuthority.use old) between (DeviceAuthority.use next)

    device-token-not-replayed : (old : DeviceAuthority earlier) (next : DeviceAuthority event) →
      let module O = DeviceAuthority old
          module N = DeviceAuthority next
      in RelevantRequestBinding O.signingKey O.request N.signingKey N.request →
        token O.signingKey O.request ≢ token N.signingKey N.request
    device-token-not-replayed old next = DeviceReplay.SymbolicReplay.historical-token-replay-excluded ownership before
      (DeviceAuthority.use old) between (DeviceAuthority.use next)

    grant-request-not-replayed : (old : GrantAuthority before earlier) (next : GrantAuthority rooted event) →
      SameIssuance (GrantAuthority.use old) between (GrantAuthority.use next) →
      GrantAuthority.request old ≢ GrantAuthority.request next
    grant-request-not-replayed old next same eq = GrantReplay.historical-request-separated
      (GrantAuthority.use old) between (GrantAuthority.use next) same (cong nonceView eq)

    grant-token-not-replayed : (old : GrantAuthority before earlier) (next : GrantAuthority rooted event) →
      let module O = GrantAuthority old
          module N = GrantAuthority next
      in SameIssuance O.use between N.use → RelevantRequestBinding O.signingKey O.request N.signingKey N.request →
        token O.signingKey O.request ≢ token N.signingKey N.request
    grant-token-not-replayed old next = GrantReplay.SymbolicReplay.historical-token-replay-excluded ownership
      (GrantAuthority.use old) between (GrantAuthority.use next)

    removed-device-reintroduced : ∀ {ownerCurve} → Resolved earlier (Runtime.device ownerCurve removeDevice) →
      (next : DeviceAuthority event) → DeviceAuthority.currentEntry next ≡ Removal.removedEntry earlier →
      IntroducedIn (Removal.removedEntry earlier) between
    removed-device-reintroduced removed next same = RemovalFacts.removed-device-origin before earlier removed between
      (subst (λ entry → member entry (fields (cell "devices" s)) ≡ true) same (DeviceAuthority.currentLive next))

    post-recovery-device-origin : Resolved earlier Runtime.finaliseRecovery → (next : DeviceAuthority event) →
      let entry = DeviceAuthority.currentEntry next in
      (entry ≡ recoverySuccessor earlier) ⊎ IntroducedIn entry between
    post-recovery-device-origin recovered next = Revocation.post-recovery-device-origin before earlier recovered between
      (DeviceAuthority.currentLive next)

    revoked-grant-reissued : ∀ {ownerCurve} → Resolved earlier (Runtime.device ownerCurve revokeGrant) →
      (next : GrantAuthority rooted event) → GrantAuthority.identifier next ≡ revocationIdentifier earlier →
      ReissuedIn (revocationIdentifier earlier) between
    revoked-grant-reissued revoked next same = RevocationProof.revoked-grant-reactivation-origin
      (RevocationProof.device-boundary before earlier revoked) between
      (subst (λ id → lookupMap id (fields (cell "grants" s)) ≡ just G.recordValue) same
        (GrantEffects.lookup-found "grants" G.identifier (GrantCallEvidence.recorded G.evidence)))
      (LiveGrant.active G.live)
      where module G = GrantAuthority next

    post-recovery-grant-epoch : Resolved earlier Runtime.finaliseRecovery →
      (next : GrantAuthority rooted event) →
      counterValue "device_epoch" u < number (grantEpoch (GrantAuthority.recordValue next))
    post-recovery-grant-epoch recovered next = subst (counterValue "device_epoch" u <_)
      (RevocationProof.cell-number "device_epoch" s (LiveGrant.currentEpoch (GrantAuthority.live next)))
      (Revocation.post-recovery-epoch before earlier recovered between)

    post-revoke-all-grant-generation : ∀ {ownerCurve} →
      Resolved earlier (Runtime.device ownerCurve revokeAllGrants) → (next : GrantAuthority rooted event) →
      counterValue "grant_generation" u < number (grantGeneration (GrantAuthority.recordValue next))
    post-revoke-all-grant-generation revoked next = subst (counterValue "grant_generation" u <_)
      (RevocationProof.cell-number "grant_generation" s (LiveGrant.currentGeneration (GrantAuthority.live next)))
      (Revocation.post-revoke-all-generation before earlier revoked between)
