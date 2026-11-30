{-# OPTIONS --safe --without-K #-}

open import Conformance.FullAccountTypes using (Primitives; Value)
open import Midnight.ContractDSL.SymbolicSigning using (Ownership)
import Conformance.FullAccountSignatureBinding as SignatureBinding

-- The call guards are recorded by FullAccountDeviceSecurityProperties.device-call-evidence,
-- FullAccountGrantSecurityProperties.grant-call-evidence and
-- FullAccountRecoverySecurityProperties.submit-evidence. For the matching Encodes
-- witnesses, see authorisation-message or recovery-message in FullAccountSignatureBindingProperties.
-- AccountRequestDispatchProperties relates those requests to a committed call.
module Passport.AccountSecurityProperties (P : Primitives) (address : Value)
  (ownership : SignatureBinding.Key P → Ownership) where

open import Data.List.Base using ([]; _∷_)
open import Data.List.Relation.Unary.All using (All)
open import Data.Product using (Σ; uncurry′)
open import Relation.Binary.PropositionalEquality using (_≡_)

open import Passport.AccountSecurity P address ownership
open Symbolic using (module Signatures)
import Passport.AccountSecurityProof P address ownership as Proof

-- These equalities identify the exact source-computed requests; they neither
-- assume authorization from acceptance nor combine unrelated entrypoint guards.
device-request-computation : ∀ c op ctx xs {s v t} (evidence : Device.DeviceCall c op ctx xs s v t) →
  deviceRequests c op ctx xs s ≡ calledRequest evidence ∷ []
device-request-computation = Proof.device-request-computation

grant-request-computation : ∀ c op ctx ga ys {s} (evidence : Grant.GrantCallEvidence c op ctx ga ys s) →
  grantRequests c op ctx ga ys s ≡ grantedRequest evidence ∷ []
grant-request-computation = Proof.grant-request-computation

submission-request-computation : ∀ ctx xs {s t} (evidence : Recovery.Submission.Evidence ctx xs s t) →
  recoveryRequests ctx xs s ≡ submittedRequests evidence
submission-request-computation = Proof.submission-request-computation

-- For each request, assume a digest-producing encoding and an available token.
-- Every honest signing in this trace with the same key and digest must agree on
-- view. The identity view compares whole requests, without requiring digest
-- injectivity. Either the key is attacker-owned or compromised by the end of
-- the trace, or an approved honest signing issued a request with that view.
-- This needs no source guard evidence. Approval does not establish human consent.
request-views : ∀ {X : Set} (view : Binding.Request → X) {knowledge}
  (trace : Signatures.Trace Signatures.initial knowledge) {requests} →
  All (λ request → Σ Value (Encodes request)) requests →
  All (TraceAgreement view trace) requests →
  All (λ request → Signatures.Available knowledge (uncurry′ Symbolic.token request)) requests →
  All (TraceRequestProvenance view trace) requests
request-views = Proof.request-views
