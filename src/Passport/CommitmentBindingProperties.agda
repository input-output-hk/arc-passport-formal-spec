{-# OPTIONS --safe --without-K #-}

-- Commitment binding as a reduction to a byte-level hash collision.
-- Suppose two canonical openings of the same fixed layout give the same
-- digest. Then they are equal, or their encodings are two distinct octet
-- strings that `H` maps to the same digest. The comparison is decidable, so the
-- disjunction is constructive and the collision is an explicit witness.
--
-- Assumptions, stated in Conformance.CommitmentBinding:
-- * EncodesThenHashes: on canonical openings of the layout, a successful
--   persistentHash result equals `H` of the fixed-layout encoding. The native
--   correspondence is not proved here.
-- * Canonical fields (Bytes32, CanonicalObject, numeric bounds). The call's
--   previous spend is bounded by the source guard; salts, addresses and
--   claimed openings remain premises.
-- The `…-agree` corollaries exclude a collision for the single compared pair
-- only. That is a logical premise about one pair, not a computational bound
-- on SHA-256 collisions, and it does not cover an adaptive history of openings.
module Passport.CommitmentBindingProperties where

open import Data.List.Base using (List)
open import Data.Nat.Base using (ℕ; _<_; _≤_; _+_; _^_)
open import Data.Product.Base using (_×_)
open import Data.Sum.Base using (_⊎_)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Relation.Nullary using (¬_)

open import Conformance.CommitmentBinding
open import Conformance.CommitmentEncoding using (Layout; CanonicalAtoms; encodeAtoms)
open import Conformance.CommitmentLayouts using (spent; object; presentCaller; commitmentLayout)
open import Conformance.FullAccountExecution using (Run)
open import Conformance.FullAccountTypes
import Conformance.CommitmentBindingProof as Proof

private variable
  layout : Layout
  left right : List Atom

-- The reduction for one layout, before any source computation.
opening-or-collision : ∀ {H} → CanonicalAtoms layout left → CanonicalAtoms layout right →
  H (encodeAtoms layout left) ≡ H (encodeAtoms layout right) →
  left ≡ right ⊎ Collision H (encodeAtoms layout left) (encodeAtoms layout right)
opening-or-collision = Proof.opening-or-collision

-- The same, from two successful primitive results with one digest.
primitive-opening-or-collision : ∀ {P H digest} → EncodesThenHashes P H layout →
  CanonicalAtoms layout left → CanonicalAtoms layout right →
  persistentHash P left ≡ success digest → persistentHash P right ≡ success digest →
  left ≡ right ⊎ Collision H (encodeAtoms layout left) (encodeAtoms layout right)
primitive-opening-or-collision = Proof.primitive-opening-or-collision

-- The grant commitments of the source model. Each `…-agree` result proves the
-- corresponding opening premise of FullAccountGrantSecurity or FullAccountGrantScope.
module Grants (P : Primitives) where
  open Openings P
  open import Conformance.FullAccountBody P using (spentCommit; objectCommit; callerCommit)
  open import Conformance.FullAccountGrant P using (salt; spentPrev; amountOf; recipientKind; pinnedRecipient; maxCoinValue)
  open import Conformance.FullAccountGrantScope P using (ObjectOpeningsAgree; CallerOpeningsAgree;
    RelevantOpeningsAgree; policySalt; asset; recipientTag; recipientAddress; coinMaximum; callAsset)
  open import Conformance.FullAccountGrantSecurity P using (SpentOpeningsAgree; GrantCallEvidence; grantRecord)
  open import Conformance.FullAccountLayouts using (grantSpentCommitment; grantScope; scopeCap)
  module G = Proof.Source P

  -- Spent commitments: the salt and the numeric total.
  spent-openings-or-collision : ∀ {H callSalt callSpent storedSalt storedTotal v s₁ s₂} →
    EncodesThenHashes P H (commitmentLayout spent) →
    Bytes32 callSalt → callSpent < 256 ^ 16 → Bytes32 storedSalt → storedTotal < 256 ^ 16 →
    Run (spentCommit callSalt callSpent) s₁ v s₁ → Run (spentCommit storedSalt storedTotal) s₂ v s₂ →
    (callSalt ≡ storedSalt × callSpent ≡ storedTotal) ⊎
    Collision H (spentBytes callSalt callSpent) (spentBytes storedSalt storedTotal)
  spent-openings-or-collision = G.spent-openings-or-collision

  spent-openings-agree : ∀ {H callSalt callSpent storedSalt storedTotal} →
    EncodesThenHashes P H (commitmentLayout spent) →
    Bytes32 callSalt → callSpent < 256 ^ 16 → Bytes32 storedSalt → storedTotal < 256 ^ 16 →
    ¬ Collision H (spentBytes callSalt callSpent) (spentBytes storedSalt storedTotal) →
    SpentOpeningsAgree callSalt callSpent storedSalt storedTotal
  spent-openings-agree = G.spent-openings-agree

  -- Object commitments: salt, asset, numeric recipient kind, recipient and maximum.
  object-openings-agree : ∀ {H callSalt color kind recipient maximum} p →
    EncodesThenHashes P H (commitmentLayout object) →
    CanonicalObject callSalt color kind recipient maximum →
    CanonicalObject (policySalt p) (asset p) (nat (recipientTag p)) (recipientAddress p) (coinMaximum p) →
    ¬ Collision H (objectBytes callSalt color kind recipient maximum)
      (objectBytes (policySalt p) (asset p) (nat (recipientTag p)) (recipientAddress p) (coinMaximum p)) →
    ObjectOpeningsAgree callSalt color kind recipient maximum p
  object-openings-agree = G.object-openings-agree

  -- Present-caller commitments only; the unrestricted sentinel is not hashed.
  caller-openings-or-collision : ∀ {H callSalt address intendedSalt intended v s₁ s₂} →
    EncodesThenHashes P H (commitmentLayout presentCaller) →
    Bytes32 callSalt → Bytes32 address → Bytes32 intendedSalt → Bytes32 intended →
    Run (callerCommit callSalt (some address)) s₁ v s₁ → Run (callerCommit intendedSalt (some intended)) s₂ v s₂ →
    (callSalt ≡ intendedSalt × address ≡ intended) ⊎
    Collision H (callerBytes callSalt address) (callerBytes intendedSalt intended)
  caller-openings-or-collision = G.caller-openings-or-collision

  caller-openings-agree : ∀ {H callSalt address intendedSalt intended} →
    EncodesThenHashes P H (commitmentLayout presentCaller) →
    CallerPairBound H callSalt address intendedSalt intended →
    CallerOpeningsAgree callSalt address intendedSalt intended
  caller-openings-agree = G.caller-openings-agree

  -- The opening premise of FullAccountGrantScopeProperties.scope-enforced.
  relevant-openings-agree : ∀ {H op ctx ga xs} p →
    EncodesThenHashes P H (commitmentLayout object) → EncodesThenHashes P H (commitmentLayout presentCaller) →
    CanonicalObject (salt ga) (callAsset op ctx xs) (recipientKind ga) (pinnedRecipient ga) (maxCoinValue ga) →
    CanonicalObject (policySalt p) (asset p) (nat (recipientTag p)) (recipientAddress p) (coinMaximum p) →
    ¬ Collision H (objectBytes (salt ga) (callAsset op ctx xs) (recipientKind ga) (pinnedRecipient ga) (maxCoinValue ga))
      (objectBytes (policySalt p) (asset p) (nat (recipientTag p)) (recipientAddress p) (coinMaximum p)) →
    CallerBound H ctx ga p →
    RelevantOpeningsAgree op ctx ga xs p
  relevant-openings-agree = G.relevant-openings-agree

  -- FullAccountGrantSecurityProperties.cumulative-spend without its opening
  -- premise: for an accepted withdrawal and a claimed opening (salt′, total) of
  -- the record's spent commitment, either the cumulative accounting holds or
  -- the two spent encodings collide. The call's previous spend needs no bound
  -- premise: the source guard bounds the new spend.
  cumulative-spend-or-collision : ∀ {H c op ctx ga xs s} (E : GrantCallEvidence c op ctx ga xs s) {salt′ total} →
    EncodesThenHashes P H (commitmentLayout spent) →
    Bytes32 (salt ga) → Bytes32 salt′ → total < 256 ^ 16 →
    Run (spentCommit salt′ total) s (grantSpentCommitment (grantRecord E)) s →
    (salt ga ≡ salt′ × spentPrev ga ≡ total × GrantCallEvidence.spent E ≡ total + amountOf op xs ×
      total + amountOf op xs ≤ number (scopeCap (grantScope (grantRecord E)))) ⊎
    Collision H (spentBytes (salt ga) (spentPrev ga)) (spentBytes salt′ total)
  cumulative-spend-or-collision = G.cumulative-spend-or-collision
