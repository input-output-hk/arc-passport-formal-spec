{-# OPTIONS --safe --without-K #-}

open import Conformance.FullAccountTypes

module Passport.DeviceReplayProof (P : Primitives) (address : Value) where

open import Conformance.FullAccountCrypto P using (verify)
open import Conformance.FullAccountDeviceSecurity P
import Conformance.FullAccountDeviceSecurityProperties P as Device
open import Conformance.FullAccountExecution using (Run; run; Succeeded; succeeded)
open import Conformance.FullAccountSignatureBinding P
import Conformance.FullAccountSignatureBindingProperties P as Binding
open import Data.Bool.Base using (false)
open import Data.Maybe.Base using (just)
open import Data.Maybe.Properties using (just-injective)
open import Data.Nat.Base using (_<_)
open import Data.Nat.Properties using (<-irrefl)
open import Data.Product.Base using (Σ; _,_)
open import Data.Unit.Base using (tt)
import Midnight.ContractDSL.SymbolicSigning as Signing
import Passport.AccountDispatchProof P as Dispatch
open import Passport.AccountOccurrence P address
open import Passport.DeviceReplay P address
open import Passport.GrantReplay P address using (nonceView; RelevantRequestBinding)
open import Passport.RevocationExclusion P address using (module Runs)
import Passport.RevocationExclusionProof P address as History
import Passport.RevocationExclusionProperties P address as Counters
open import Relation.Binary.PropositionalEquality

certify-device : ∀ {c op s t} (event : CommittedOccurrence s t) →
  Resolved event (Runtime.device c op) → DeviceUse s t
certify-device {c} {op} event resolved = record
  { curve = c ; operation = op ; event = event ; resolved = resolved
  ; evidence = Device.device-call-evidence c op (occurrenceContext event) (occurrenceArguments event)
      (run (CommittedOccurrence.effects event) executed) }
  where
  open CommittedOccurrence event using (environment; call)
  executed = Dispatch.execution-at address environment call (CommittedOccurrence.executed event) resolved

certify-device-event : ∀ {c op s t} (event : CommittedOccurrence s t)
  (resolved : Resolved event (Runtime.device c op)) →
  DeviceUse.event (certify-device event resolved) ≡ event
certify-device-event event resolved = refl

device-message : ∀ {s t} (use : DeviceUse s t) →
  Σ Value λ d → encode (DeviceUse.signingKey use) (DeviceUse.request use) ≡ just d
device-message {s} use = signedDigest checked ,
  Binding.authorisation-message c false op (self ctx) a E.atoms (number E.nonce)
    (Run.execution E.challengeComputed) checked
  where
  open DeviceUse use renaming (curve to c; operation to op)
  module E = DeviceCall evidence
  ctx = occurrenceContext event
  a = occurrenceAuth c op event
  verified = Authorisation.verified E.authorised
  verification : Succeeded (verify c a E.challengeValue (verificationMessage c)) s
  verification = succeeded tt s (Run.journal verified) (Run.execution verified)
  checked = Binding.verification-evidence c a E.challengeValue (verificationMessage c) verification

private
  device-nonce : ∀ {s t} (use : DeviceUse s t) → counterValue "auth_nonce" s ≡ DeviceUse.nonce use
  device-nonce {s} use = History.cell-number "auth_nonce" s
    (Advanced.previousCell (DeviceCall.nonceAdvanced (DeviceUse.evidence use)))

device-request-nonce : ∀ {s t} (use : DeviceUse s t) →
  nonceView (DeviceUse.request use) ≡ just (counterValue "auth_nonce" s)
device-request-nonce use = cong just (sym (device-nonce use))

historical-device-nonce : ∀ {s first later final} → Runs.History s →
  (old : DeviceUse s first) → Runs.Trace first later → (next : DeviceUse later final) →
  DeviceUse.nonce old < DeviceUse.nonce next
historical-device-nonce history old trace next = subst₂ _<_ (device-nonce old) (device-nonce next)
  (Counters.post-device-nonce history (DeviceUse.event old) (DeviceUse.resolved old) trace)

private
  historical-nonce-separated : ∀ {s first later final} → Runs.History s →
    (old : DeviceUse s first) → Runs.Trace first later → (next : DeviceUse later final) →
    nonceView (DeviceUse.request old) ≢ nonceView (DeviceUse.request next)
  historical-nonce-separated history old trace next equal =
    <-irrefl (just-injective equal) (historical-device-nonce history old trace next)

historical-request-separated : ∀ {s first later final} → Runs.History s →
  (old : DeviceUse s first) → Runs.Trace first later → (next : DeviceUse later final) →
  DeviceUse.request old ≢ DeviceUse.request next
historical-request-separated history old trace next equal =
  historical-nonce-separated history old trace next (cong nonceView equal)

module SymbolicReplay (ownership : Key → Signing.Ownership) where
  open Symbolic ownership

  historical-token-replay-excluded : ∀ {s first later final} → Runs.History s →
    (old : DeviceUse s first) → Runs.Trace first later → (next : DeviceUse later final) →
    RelevantRequestBinding (DeviceUse.signingKey old) (DeviceUse.request old)
      (DeviceUse.signingKey next) (DeviceUse.request next) →
    token (DeviceUse.signingKey old) (DeviceUse.request old) ≢ token (DeviceUse.signingKey next) (DeviceUse.request next)
  historical-token-replay-excluded history old trace next binding equal =
    historical-nonce-separated history old trace next
      (binding (cong Signatures.Token.key equal) (cong Signatures.Token.message equal))
