{-# OPTIONS --safe --without-K #-}

-- Executable instances of Passport.CommitmentBindingProperties. The test hash
-- `byteCount` returns the length of its input, so every two spent openings
-- collide. It shows the shape of the reduction and is not a claim about SHA-256.
module Passport.CommitmentBindingExamples where

open import Data.Bool.Base using (Bool; true; false; T)
open import Data.List.Base using ([]; _∷_; length; replicate)
open import Data.List.Relation.Unary.All using (all?)
open import Data.Nat.Base using (ℕ; _<_; _<ᵇ_; _^_; z≤n; s≤s)
import Data.Nat.Properties as ℕ
open import Data.Product.Base using (_,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary.Decidable using (toWitness)

open import Conformance.CommitmentBinding
open import Conformance.CommitmentEncoding
open import Conformance.CommitmentLayouts using (spent; commitmentLayout)
open import Conformance.FullAccountExecution using (Run; run)
open import Conformance.FullAccountTypes
import Passport.CommitmentBindingProperties as Properties
import Conformance.FullAccountBody as Body

byteCount : Bytes → Value
byteCount bs = nat (length bs)

-- persistentHash applies byteCount to the spent layout's encoding; every
-- other primitive fails.
primitives : Primitives
primitives = record
  { persistentHash = λ atoms → success (byteCount (encodeAtoms (commitmentLayout spent) atoms))
  ; transientHash = λ _ → failure unused
  ; degradeToTransient = λ _ → failure unused
  ; upgradeFromTransient = λ _ → failure unused
  ; pointCoordinates = λ _ _ → failure unused
  ; ecMulGenerator = λ _ _ → failure unused
  ; ecMul = λ _ _ _ → failure unused
  ; ecAdd = λ _ _ _ → failure unused
  ; ecdsaVerify = λ _ _ _ _ → failure unused
  ; coinCommitment = λ _ _ → failure unused
  ; coinNullifier = λ _ _ → failure unused
  }
  where unused = primitiveFailure "unused"

-- Correspondence holds by construction for this backend.
hashes : EncodesThenHashes primitives byteCount (commitmentLayout spent)
hashes = record { hashed = λ _ → λ { refl → refl } }

open Openings primitives
open Properties.Grants primitives
open import Conformance.FullAccountBody primitives using (spentCommit)

salt : Value
salt = bytes (replicate 32 7)

saltShape : Bytes32 salt
saltShape = octetValue refl (toWitness {a? = all? (ℕ._<? 256) (replicate 32 7)} _)

empty : State
empty = state []

-- Each spent opening has 32 + 32 + 16 bytes, so its digest is 80.
committed : ∀ total → Run (spentCommit salt total) empty (nat 80) empty
committed total = run [] refl

-- true for agreement, false for a collision.
verdict : ∀ {A B : Set} → A ⊎ B → Bool
verdict (inj₁ _) = true
verdict (inj₂ _) = false

bounded : ∀ n → {_ : T (n <ᵇ 256 ^ 16)} → n < 256 ^ 16
bounded n {fits} = ℕ.<ᵇ⇒< n (256 ^ 16) fits

-- Equal canonical openings: the reduction returns agreement.
same-opening : verdict (spent-openings-or-collision hashes saltShape (bounded 5) saltShape (bounded 5)
  (committed 5) (committed 5)) ≡ true
same-opening = refl

-- Distinct canonical totals with equal digests: the reduction returns the
-- two encodings as a collision of byteCount.
distinct-openings : verdict (spent-openings-or-collision hashes saltShape (bounded 5) saltShape (bounded 6)
  (committed 5) (committed 6)) ≡ false
distinct-openings = refl

-- The 16-byte total is canonical only below 256^16. Without the bound,
-- 256^16 and 0 have the same encoding, so equal bytes would not give equal totals.
total-wraps : encodeValue (uint 16) (nat (256 ^ 16)) ≡ encodeValue (uint 16) (nat 0)
total-wraps = refl

-- Different layouts can give the same bytes. This is not a collision of H;
-- the reduction compares openings of one layout only.
cross-layout : encodeAtoms (("Bytes<1>" , octets 1) ∷ ("Bytes<1>" , octets 1) ∷ [])
    (("Bytes<1>" , bytes (1 ∷ [])) ∷ ("Bytes<1>" , bytes (2 ∷ [])) ∷ [])
  ≡ encodeAtoms (("Bytes<2>" , octets 2) ∷ []) (("Bytes<2>" , bytes (1 ∷ 2 ∷ [])) ∷ [])
cross-layout = refl

-- A second artificial backend hashes present-caller encodings by length.
module CallerExamples where
  open import Conformance.CommitmentLayouts using (presentCaller)

  callerPrimitives : Primitives
  callerPrimitives = record primitives
    { persistentHash = λ atoms → success (byteCount (encodeAtoms (commitmentLayout presentCaller) atoms)) }

  callerHashes : EncodesThenHashes callerPrimitives byteCount (commitmentLayout presentCaller)
  callerHashes = record { hashed = λ _ → λ { refl → refl } }

  open Openings callerPrimitives
  module CallerProof = Properties.Grants callerPrimitives
  open import Conformance.FullAccountBody callerPrimitives using (callerCommit)

  address address′ : Value
  address = bytes (replicate 32 8)
  address′ = bytes (replicate 32 9)

  addressShape : Bytes32 address
  addressShape = octetValue refl (toWitness {a? = all? (ℕ._<? 256) (replicate 32 8)} _)

  address′Shape : Bytes32 address′
  address′Shape = octetValue refl (toWitness {a? = all? (ℕ._<? 256) (replicate 32 9)} _)

  callerCommitted : Run (callerCommit salt (some address)) empty (nat 96) empty
  callerCommitted = run [] refl

  callerCommitted′ : Run (callerCommit salt (some address′)) empty (nat 96) empty
  callerCommitted′ = run [] refl

  caller-same : verdict (CallerProof.caller-openings-or-collision callerHashes saltShape addressShape saltShape addressShape
    callerCommitted callerCommitted) ≡ true
  caller-same = refl

  caller-distinct : verdict (CallerProof.caller-openings-or-collision callerHashes saltShape addressShape saltShape address′Shape
    callerCommitted callerCommitted′) ≡ false
  caller-distinct = refl

  -- A successful hash of zero is rejected by the present-caller guard.
  zeroPrimitives : Primitives
  zeroPrimitives = record primitives { persistentHash = λ _ → success zero32 }

  module Zero = Body zeroPrimitives

  reserved-zero-rejected : Zero.callerCommit salt (some address) empty ≡
    rejected (assertion "reserved caller commitment")
  reserved-zero-rejected = refl

module ObjectExamples where
  open import Conformance.CommitmentLayouts using (object)
  objectPrimitives : Primitives
  objectPrimitives = record primitives
    { persistentHash = λ atoms → success (byteCount (encodeAtoms (commitmentLayout object) atoms)) }

  objectHashes : EncodesThenHashes objectPrimitives byteCount (commitmentLayout object)
  objectHashes = record { hashed = λ _ → λ { refl → refl } }

  module ObjectProof = Properties.Grants objectPrimitives
  module O = Openings objectPrimitives
  open import Conformance.FullAccountBody objectPrimitives using (objectCommit)
  open import Conformance.FullAccountGrantScope objectPrimitives using (IntendedPolicy; intendedPolicy; unrestricted)

  policy : IntendedPolicy
  policy = intendedPolicy salt salt 0 salt 5 unrestricted

  canonical : O.CanonicalObject salt salt (nat 0) salt 5
  canonical = record { saltShape = saltShape ; colorShape = saltShape ; kindShape = uintValue (s≤s z≤n)
    ; recipientShape = saltShape ; maximumBound = bounded 5 }

  intendedCanonical : O.PolicyObjectCanonical policy
  intendedCanonical = canonical

  call : Run (objectCommit salt salt (nat 0) salt (nat 5)) empty (nat 145) empty
  call = run [] refl

  other : Run (objectCommit salt salt (nat 0) salt (nat 6)) empty (nat 145) empty
  other = run [] refl

  canonicalOther : O.CanonicalObject salt salt (nat 0) salt 6
  canonicalOther = record { saltShape = saltShape ; colorShape = saltShape ; kindShape = uintValue (s≤s z≤n)
    ; recipientShape = saltShape ; maximumBound = bounded 6 }

  object-same : verdict (ObjectProof.object-openings-or-collision policy objectHashes canonical intendedCanonical call call) ≡ true
  object-same = refl

  object-distinct : verdict (ObjectProof.object-openings-or-collision policy objectHashes canonicalOther intendedCanonical other call) ≡ false
  object-distinct = refl

  -- An unrestricted policy has no present-caller canonicality obligation.
  unrestricted-canonical : ∀ ctx ga → O.CallerCanonical ctx ga policy
  unrestricted-canonical ctx ga = Data.Unit.Base.tt
    where import Data.Unit.Base
