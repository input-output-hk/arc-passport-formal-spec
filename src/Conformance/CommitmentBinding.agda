{-# OPTIONS --safe --without-K #-}

-- Vocabulary for reducing commitment binding to a byte-level hash collision.
-- `H` is a function from byte strings to digests, such as SHA-256. The model
-- does not prove that the native primitive hashes the bytes of this encoder.
-- EncodesThenHashes states that correspondence as an assumption, for canonical
-- openings of a single layout only. No collision resistance is assumed.
-- Background and remaining obligations: docs/commitment-binding-audit.md.
module Conformance.CommitmentBinding where

open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All)
open import Data.Nat.Base using (ℕ; _<_; _^_)
open import Data.Bool.Base using (true)
open import Data.Unit.Base using (⊤)
open import Data.Empty using (⊥)
open import Data.Product.Base using (Σ; _×_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Nullary using (¬_)

open import Conformance.CommitmentEncoding using (Layout; Canonical; octets; uint; CanonicalAtoms; encodeAtoms)
open import Conformance.CommitmentLayouts using (Commitment; spent; object; presentCaller; commitmentLayout)
open import Conformance.FullAccountTypes using (Value; nat; bool; tuple; some; Bytes; Atom; Primitives;
  persistentHash; success; pad; Context; caller)
import Conformance.FullAccountBody
import Conformance.FullAccountCrypto
import Conformance.FullAccountGrant
import Conformance.FullAccountGrantScope

-- On every canonical opening of `layout`, a successful primitive result is
-- the digest `H` assigns to the opening's fixed-layout bytes. A failed result
-- carries no obligation. Openings of other layouts are not constrained.
record EncodesThenHashes (P : Primitives) (H : Bytes → Value) (layout : Layout) : Set where
  field hashed : ∀ {opening digest} → CanonicalAtoms layout opening →
          persistentHash P opening ≡ success digest → H (encodeAtoms layout opening) ≡ digest

-- Two distinct octet strings with the same digest under `H`.
record Collision (H : Bytes → Value) (left right : Bytes) : Set where
  field distinct : left ≢ right
        sameDigest : H left ≡ H right
        leftOctets : All (_< 256) left
        rightOctets : All (_< 256) right

-- 32 raw bytes, the ABI shape of salts, asset colours and addresses.
Bytes32 : Value → Set
Bytes32 = Canonical (octets 32)

-- The atoms hashed by the grant commitments of FullAccountBody, in source order.
module Openings (P : Primitives) where
  open Conformance.FullAccountCrypto P using (b32; u8; u128; contract)
  open Conformance.FullAccountBody P using (Operation)
  open Conformance.FullAccountGrant P using (GrantAuth; salt; recipientKind; pinnedRecipient; maxCoinValue)
  open Conformance.FullAccountGrantScope P using (IntendedPolicy; policySalt; asset; recipientTag; recipientAddress;
    coinMaximum; callerPolicy; unrestricted; pinned; callAsset)

  -- spentCommit salt total
  spentOpening : Value → ℕ → List Atom
  spentOpening salt total = b32 (pad 32 "midnight:account:grant:spent:v1") ∷ b32 salt ∷ u128 (nat total) ∷ []

  spentBytes : Value → ℕ → Bytes
  spentBytes salt total = encodeAtoms (commitmentLayout spent) (spentOpening salt total)

  -- objectCommit salt color kind recipient (nat maximum)
  objectOpening : Value → Value → Value → Value → ℕ → List Atom
  objectOpening salt color kind recipient maximum = b32 (pad 32 "midnight:account:grant:obj:v1") ∷
    b32 salt ∷ b32 color ∷ u8 kind ∷ b32 recipient ∷ u128 (nat maximum) ∷ []

  objectBytes : Value → Value → Value → Value → ℕ → Bytes
  objectBytes salt color kind recipient maximum =
    encodeAtoms (commitmentLayout object) (objectOpening salt color kind recipient maximum)

  -- The fields of an object opening have their ABI shapes. The kind is a
  -- one-byte number; agreement on it is numeric, as in ObjectOpeningsAgree.
  record CanonicalObject (salt color kind recipient : Value) (maximum : ℕ) : Set where
    field saltShape : Bytes32 salt
          colorShape : Bytes32 color
          kindShape : Canonical (uint 1) kind
          recipientShape : Bytes32 recipient
          maximumBound : maximum < 256 ^ 16

  -- The two object openings compared by ObjectOpeningsAgree within
  -- RelevantOpeningsAgree: the call's, from its grant arguments, and the
  -- intended policy's.
  CallObjectCanonical : Operation → Context → List Value → GrantAuth → Set
  CallObjectCanonical op ctx xs ga =
    CanonicalObject (salt ga) (callAsset op ctx xs) (recipientKind ga) (pinnedRecipient ga) (maxCoinValue ga)

  callObjectBytes : Operation → Context → List Value → GrantAuth → Bytes
  callObjectBytes op ctx xs ga =
    objectBytes (salt ga) (callAsset op ctx xs) (recipientKind ga) (pinnedRecipient ga) (maxCoinValue ga)

  PolicyObjectCanonical : IntendedPolicy → Set
  PolicyObjectCanonical p =
    CanonicalObject (policySalt p) (asset p) (nat (recipientTag p)) (recipientAddress p) (coinMaximum p)

  policyObjectBytes : IntendedPolicy → Bytes
  policyObjectBytes p = objectBytes (policySalt p) (asset p) (nat (recipientTag p)) (recipientAddress p) (coinMaximum p)

  -- The hash inside callerCommit salt (some address).
  callerOpening : Value → Value → List Atom
  callerOpening salt address = b32 (pad 32 "midnight:account:grant:caller:v1") ∷ b32 salt ∷ contract address ∷ []

  callerBytes : Value → Value → Bytes
  callerBytes salt address = encodeAtoms (commitmentLayout presentCaller) (callerOpening salt address)

  -- Conditions under which one present-caller pair agrees: canonical fields
  -- on both sides and no collision between their encodings.
  record CallerPairBound (H : Bytes → Value) (salt address intendedSalt intended : Value) : Set where
    field saltShape : Bytes32 salt
          addressShape : Bytes32 address
          intendedSaltShape : Bytes32 intendedSalt
          intendedShape : Bytes32 intended
          noCollision : ¬ Collision H (callerBytes salt address) (callerBytes intendedSalt intended)

  -- CallerPairBound for every observed contract caller of a pinned policy,
  -- mirroring CallerAgreement. An unrestricted policy needs nothing.
  CallerBound : (Bytes → Value) → Context → GrantAuth → IntendedPolicy → Set
  CallerBound H ctx ga p with callerPolicy p
  ... | unrestricted = ⊤
  ... | pinned intended = ∀ address → caller ctx ≡ some (tuple (bool true ∷ address ∷ [])) →
    CallerPairBound H (salt ga) address (policySalt p) intended

  -- Canonicality alone, without excluding a collision for the observed pair.
  CallerCanonical : Context → GrantAuth → IntendedPolicy → Set
  CallerCanonical ctx ga p with callerPolicy p
  ... | unrestricted = ⊤
  ... | pinned intended = ∀ address → caller ctx ≡ some (tuple (bool true ∷ address ∷ [])) →
    Bytes32 (salt ga) × Bytes32 address × Bytes32 (policySalt p) × Bytes32 intended

  -- A caller collision is tied to the address observed in this context.
  CallerCollision : (Bytes → Value) → Context → GrantAuth → IntendedPolicy → Set
  CallerCollision H ctx ga p with callerPolicy p
  ... | unrestricted = ⊥
  ... | pinned intended = Σ Value λ address →
    (caller ctx ≡ some (tuple (bool true ∷ address ∷ []))) ×
    Collision H (callerBytes (salt ga) address) (callerBytes (policySalt p) intended)
