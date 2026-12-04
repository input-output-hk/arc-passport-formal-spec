{-# OPTIONS --safe --without-K #-}

open import Conformance.FullAccountTypes

-- Two committed device calls at one deployment can be separated by any runtime
-- trace, including refusals and recovery. Their exact source requests differ
-- without cryptographic assumptions. Excluding reuse of a symbolic token needs
-- RelevantRequestBinding only for the pair compared: equal keys and final
-- encodings must imply equal request nonces. The same key can still authorize a
-- fresh request; no token is consumed. Nothing here rules out reuse of concrete
-- signature bytes or establishes ledger adoption.
-- Definitions: DeviceReplay; proof: DeviceReplayProof.
module Passport.DeviceReplayProperties (P : Primitives) (address : Value) where

open import Conformance.FullAccountSignatureBinding P
open import Data.Maybe.Base using (just)
open import Data.Nat.Base using (_<_)
open import Data.Product.Base using (Σ)
import Midnight.ContractDSL.SymbolicSigning as Signing
open import Passport.AccountOccurrence P address
open import Passport.DeviceReplay P address
import Passport.DeviceReplayProof P address as Proof
open import Passport.GrantReplay P address using (nonceView; RelevantRequestBinding)
open import Passport.RevocationExclusion P address using (module Runs)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

certify-device : ∀ {c op s t} (event : CommittedOccurrence s t) →
  Resolved event (Runtime.device c op) → DeviceUse s t
certify-device = Proof.certify-device

certify-device-event : ∀ {c op s t} (event : CommittedOccurrence s t)
  (resolved : Resolved event (Runtime.device c op)) →
  DeviceUse.event (certify-device event resolved) ≡ event
certify-device-event = Proof.certify-device-event

device-message : ∀ {s t} (use : DeviceUse s t) →
  Σ Value λ d → encode (DeviceUse.signingKey use) (DeviceUse.request use) ≡ just d
device-message = Proof.device-message

device-request-nonce : ∀ {s t} (use : DeviceUse s t) →
  nonceView (DeviceUse.request use) ≡ just (counterValue "auth_nonce" s)
device-request-nonce = Proof.device-request-nonce

historical-device-nonce : ∀ {s first later final} → Runs.History s →
  (old : DeviceUse s first) → Runs.Trace first later → (next : DeviceUse later final) →
  DeviceUse.nonce old < DeviceUse.nonce next
historical-device-nonce = Proof.historical-device-nonce

historical-request-separated : ∀ {s first later final} → Runs.History s →
  (old : DeviceUse s first) → Runs.Trace first later → (next : DeviceUse later final) →
  DeviceUse.request old ≢ DeviceUse.request next
historical-request-separated = Proof.historical-request-separated

module SymbolicReplay (ownership : Key → Signing.Ownership) where
  open Symbolic ownership
  private module Q = Proof.SymbolicReplay ownership

  historical-token-replay-excluded : ∀ {s first later final} → Runs.History s →
    (old : DeviceUse s first) → Runs.Trace first later → (next : DeviceUse later final) →
    RelevantRequestBinding (DeviceUse.signingKey old) (DeviceUse.request old)
      (DeviceUse.signingKey next) (DeviceUse.request next) →
    token (DeviceUse.signingKey old) (DeviceUse.request old) ≢ token (DeviceUse.signingKey next) (DeviceUse.request next)
  historical-token-replay-excluded = Q.historical-token-replay-excluded
