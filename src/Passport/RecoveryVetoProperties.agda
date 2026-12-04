{-# OPTIONS --safe --without-K #-}

open import Conformance.FullAccountTypes

-- These are local dispatcher transitions. There is no deadline test, nor a
-- claim that a veto will be included before a competing finalisation.
module Passport.RecoveryVetoProperties (P : Primitives) where

open import Passport.RecoveryVeto P
import Passport.RecoveryVetoProof P as Proof

-- The public grind selects a challenge for one commitment; the signing
-- session needs to answer only that challenge. The hash need not admit a grind.
jubjub-veto : ∀ {ctx s} (d : Credential jubjub) (ledger : LedgerReady ctx s) (pending : Pending s) →
  LiveCredential d ctx s (LedgerReady.epoch ledger) → (commitment : Value) →
  (grind : JubjubGrind ctx d (LedgerReady.nonce ledger) commitment) →
  JubjubSession (publicKey d) commitment (ChallengeReady.digest (JubjubGrind.challenge grind)) →
  Vetoes d ctx s (Pending.clearedKey pending)
jubjub-veto = Proof.jubjub-veto

k256-veto : ∀ {ctx s} (d : Credential k256) (ledger : LedgerReady ctx s) (pending : Pending s) →
  LiveCredential d ctx s (LedgerReady.epoch ledger) → K256Challenge ctx d (LedgerReady.nonce ledger) →
  ECDSASigner k256 (publicKey d) → Vetoes d ctx s (Pending.clearedKey pending)
k256-veto = Proof.k256-veto

-- A registered P256 key does not imply the authenticator will supply an
-- assertion for the challenge under its registered relying party and origin.
p256-veto : ∀ {ctx s} (d : Credential p256) (ledger : LedgerReady ctx s) (pending : Pending s) →
  LiveCredential d ctx s (LedgerReady.epoch ledger) →
  (challenge : ChallengeReady (vetoChallenge p256 ctx (entryAuth d) (LedgerReady.nonce ledger))) →
  (authenticator : P256Authenticator (publicKey d) (credentialPolicy d)) →
  P256Authenticator.Available authenticator (ChallengeReady.digest challenge) → Vetoes d ctx s (Pending.clearedKey pending)
p256-veto = Proof.p256-veto
