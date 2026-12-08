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

-- The grant commitments of the source model. Each `…-agree` result proves an
-- opening premise used by the grant theorems: SpentOpeningsAgree and
-- GrantCallEvidence are defined in Conformance.FullAccountGrantSecurity;
-- ObjectOpeningsAgree, CallerOpeningsAgree, CallerAgreement and
-- RelevantOpeningsAgree in Conformance.FullAccountGrantScope. The openings,
-- their canonicality conditions and CallerBound are in Conformance.CommitmentBinding.
module Grants (P : Primitives) where
  open Openings P
  open import Conformance.FullAccountBody P using (spentCommit; objectCommit; callerCommit)
  open import Conformance.FullAccountGrant P using (salt; spentPrev; amountOf; grantCoin; Withdrawal; recipientKind; pinnedRecipient; maxCoinValue)
  open import Conformance.FullAccountGrantScope P using (ObjectOpeningsAgree; CallerOpeningsAgree;
    RelevantOpeningsAgree; SemanticScope; PolicyCommitted; IntendedGrant; policySalt; asset; recipientTag; recipientAddress; coinMaximum; callAsset)
  open import Conformance.FullAccountGrantSecurity P using (SpentOpeningsAgree; GrantCallEvidence; grantRecord; ScopeAdmitted; CoinAdmitted)
  open import Conformance.FullAccountLayouts using (grantSpentCommitment; grantScope; scopeCap)
  module G = Proof.Source P
  import Conformance.FullAccountGrantScopeProof P as ScopeProof

  -- Spent commitments. Two successful runs of spentCommit with the same
  -- digest: the salts and the numeric totals agree, or their encodings collide.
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

  -- Object commitments. A call's object opening and the intended policy's
  -- with the same digest agree on salt, asset, numeric recipient kind,
  -- recipient and maximum, unless their encodings collide.
  object-openings-or-collision : ∀ {H callSalt color kind recipient maximum v s₁ s₂} p →
    EncodesThenHashes P H (commitmentLayout object) →
    CanonicalObject callSalt color kind recipient maximum → PolicyObjectCanonical p →
    Run (objectCommit callSalt color kind recipient (nat maximum)) s₁ v s₁ →
    Run (objectCommit (policySalt p) (asset p) (nat (recipientTag p))
      (recipientAddress p) (nat (coinMaximum p))) s₂ v s₂ →
    (callSalt ≡ policySalt p × color ≡ asset p × number kind ≡ recipientTag p ×
      recipient ≡ recipientAddress p × maximum ≡ coinMaximum p) ⊎
    Collision H (objectBytes callSalt color kind recipient maximum) (policyObjectBytes p)
  object-openings-or-collision = G.object-openings-or-collision

  object-openings-agree : ∀ {H callSalt color kind recipient maximum} p →
    EncodesThenHashes P H (commitmentLayout object) →
    CanonicalObject callSalt color kind recipient maximum →
    PolicyObjectCanonical p →
    ¬ Collision H (objectBytes callSalt color kind recipient maximum) (policyObjectBytes p) →
    ObjectOpeningsAgree callSalt color kind recipient maximum p
  object-openings-agree = G.object-openings-agree

  -- Present-caller commitments: the salts and contract addresses agree, or
  -- their encodings collide. The unrestricted sentinel is not hashed.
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

  -- The opening premise of FullAccountGrantScopeProperties.scope-enforced and
  -- runtime-grant-scope: the object premise above for the call's and the
  -- policy's openings, and the caller premise for every observed contract
  -- caller when the policy pins one.
  relevant-openings-agree : ∀ {H op ctx ga xs} p →
    EncodesThenHashes P H (commitmentLayout object) → EncodesThenHashes P H (commitmentLayout presentCaller) →
    CallObjectCanonical op ctx xs ga →
    PolicyObjectCanonical p →
    ¬ Collision H (callObjectBytes op ctx xs ga) (policyObjectBytes p) →
    CallerBound H ctx ga p →
    RelevantOpeningsAgree op ctx ga xs p
  relevant-openings-agree = G.relevant-openings-agree

  -- FullAccountGrantSecurityProperties.cumulative-spend, with its
  -- SpentOpeningsAgree premise replaced by a collision alternative. E is the
  -- evidence of an accepted withdrawal; the statement uses its grant record
  -- and, through ScopeAdmitted, the call's spent opening and spend guards.
  -- For a claimed opening (salt′, total) of the record's spent commitment,
  -- either the call opens it (same salt, spentPrev = total), the new spend is
  -- total + amount and within the scope cap; or the two spent encodings
  -- collide. The call's previous spend needs no bound premise: the source
  -- guard bounds the new spend.
  cumulative-spend-or-collision : ∀ {H c op ctx ga xs s} (E : GrantCallEvidence c op ctx ga xs s) {salt′ total} →
    EncodesThenHashes P H (commitmentLayout spent) →
    Bytes32 (salt ga) → Bytes32 salt′ → total < 256 ^ 16 →
    Run (spentCommit salt′ total) s (grantSpentCommitment (grantRecord E)) s →
    (salt ga ≡ salt′ × spentPrev ga ≡ total × GrantCallEvidence.spent E ≡ total + amountOf op xs ×
      total + amountOf op xs ≤ number (scopeCap (grantScope (grantRecord E)))) ⊎
    Collision H (spentBytes (salt ga) (spentPrev ga)) (spentBytes salt′ total)
  cumulative-spend-or-collision = G.cumulative-spend-or-collision


  -- For the admitted and intended openings, either the scope is enforced or
  -- the actual object pair or observed caller pair supplies a hash collision.
  -- The caller condition assumes canonicality only, not collision absence.
  scope-enforced-or-collision : ∀ {H op ctx ga xs s g total} p →
    ScopeAdmitted op ctx ga xs (grantCoin op ctx) s g total →
    CoinAdmitted op ga (grantCoin op ctx) s → PolicyCommitted p s g →
    EncodesThenHashes P H (commitmentLayout object) →
    EncodesThenHashes P H (commitmentLayout presentCaller) →
    CallObjectCanonical op ctx xs ga → PolicyObjectCanonical p → CallerCanonical ctx ga p →
    SemanticScope op ctx ga xs p ⊎
    (Collision H (callObjectBytes op ctx xs ga) (policyObjectBytes p) ⊎ CallerCollision H ctx ga p)
  scope-enforced-or-collision = G.scope-enforced-or-collision

  -- The intended policy opens the grant record actually read by the call.
  evidence-scope-or-collision : ∀ {H c op ctx ga xs s} (E : GrantCallEvidence c op ctx ga xs s) p →
    IntendedGrant c ctx ga s p →
    EncodesThenHashes P H (commitmentLayout object) →
    EncodesThenHashes P H (commitmentLayout presentCaller) →
    CallObjectCanonical op ctx xs ga → PolicyObjectCanonical p → CallerCanonical ctx ga p →
    SemanticScope op ctx ga xs p ⊎
    (Collision H (callObjectBytes op ctx xs ga) (policyObjectBytes p) ⊎ CallerCollision H ctx ga p)
  evidence-scope-or-collision = G.evidence-scope-or-collision


  -- Runtime validation and an intended grant witness identify the actual
  -- record before the same pair-specific collision reduction is applied.
  runtime-grant-scope-or-collision : ∀ {H} c op ctx xs → Withdrawal op → ∀ {s v t es p} →
    ScopeProof.Runtime.checked (ScopeProof.Runtime.grant c op) ctx xs s ≡ accepted v t es →
    IntendedGrant c ctx (ScopeProof.Runtime.parseGrantAuth c op xs) s p →
    EncodesThenHashes P H (commitmentLayout object) →
    EncodesThenHashes P H (commitmentLayout presentCaller) →
    CallObjectCanonical op ctx (ScopeProof.Runtime.grantArguments xs) (ScopeProof.Runtime.parseGrantAuth c op xs) →
    PolicyObjectCanonical p → CallerCanonical ctx (ScopeProof.Runtime.parseGrantAuth c op xs) p →
    GrantCallEvidence c op ctx (ScopeProof.Runtime.parseGrantAuth c op xs) (ScopeProof.Runtime.grantArguments xs) s ×
    (SemanticScope op ctx (ScopeProof.Runtime.parseGrantAuth c op xs) (ScopeProof.Runtime.grantArguments xs) p ⊎
      (Collision H (callObjectBytes op ctx (ScopeProof.Runtime.grantArguments xs) (ScopeProof.Runtime.parseGrantAuth c op xs))
        (policyObjectBytes p) ⊎ CallerCollision H ctx (ScopeProof.Runtime.parseGrantAuth c op xs) p))
  runtime-grant-scope-or-collision = G.runtime-grant-scope-or-collision
