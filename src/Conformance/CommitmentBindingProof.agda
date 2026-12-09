{-# OPTIONS --safe --without-K #-}

-- Proofs for Passport.CommitmentBindingProperties. Equal digests of two
-- canonical openings of one layout: compare their encodings. Equal encodings
-- give equal openings (fixed-layout injectivity); distinct encodings are a
-- collision of H. Each source commitment then reduces to this case.
module Conformance.CommitmentBindingProof where

open import Data.Bool.Base using (true; false; not)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; []; _∷_; length)
import Data.List.Properties as List
open import Data.List.Relation.Unary.All using ([]; _∷_; all?)
open import Data.Nat.Base using (ℕ; zero; suc; _<_; _≤_; _+_; _^_)
import Data.Nat.Properties as ℕ
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; map₁; fromInj₁)
open import Data.Unit.Base using (tt)
open import Relation.Nullary using (¬_; yes; no)
open import Relation.Nullary.Decidable using (True; toWitness)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)

open import Conformance.CommitmentBinding
open import Conformance.CommitmentEncoding
open import Conformance.CommitmentEncodingProof using (atoms-injective; atoms-octets)
open import Conformance.CommitmentLayouts using (spent; object; presentCaller; commitmentLayout)
open import Conformance.FullAccountExecution using (Run; run; then)
open import Conformance.FullAccountTypes

private variable
  layout : Layout
  left right : List Atom

------------------------------------------------------------------------
-- One layout

opening-or-collision : ∀ {H} → CanonicalAtoms layout left → CanonicalAtoms layout right →
  H (encodeAtoms layout left) ≡ H (encodeAtoms layout right) →
  left ≡ right ⊎ Collision H (encodeAtoms layout left) (encodeAtoms layout right)
opening-or-collision {layout} {left} {right} l r same
  with List.≡-dec ℕ._≟_ (encodeAtoms layout left) (encodeAtoms layout right)
... | yes encoded = inj₁ (atoms-injective l r encoded)
... | no different = inj₂ record
  { distinct = different ; sameDigest = same ; leftOctets = atoms-octets l ; rightOctets = atoms-octets r }

primitive-opening-or-collision : ∀ {P H digest} → EncodesThenHashes P H layout →
  CanonicalAtoms layout left → CanonicalAtoms layout right →
  persistentHash P left ≡ success digest → persistentHash P right ≡ success digest →
  left ≡ right ⊎ Collision H (encodeAtoms layout left) (encodeAtoms layout right)
primitive-opening-or-collision hashes l r hl hr = opening-or-collision l r (trans (hashed l hl) (sym (hashed r hr)))
  where open EncodesThenHashes hashes

------------------------------------------------------------------------
-- Source executions and openings

private
  result-run : ∀ {A : Set} (r : Result A) {s v t} → Run (lift r) s v t → r ≡ success v
  result-run (failure e) (run _ ())
  result-run (success x) (run _ refl) = refl

  return-run : ∀ {A : Set} {x : A} {s v t} → Run (return x) s v t → x ≡ v
  return-run (run _ refl) = refl

  -- A byte-string literal whose length and octet bounds are checked by evaluation.
  literal : ∀ {n} bs → length bs ≡ n → {True (all? (ℕ._<? 256) bs)} → Canonical (octets n) (bytes bs)
  literal bs len {bounded} = octetValue len (toWitness bounded)

  -- The value of the atom at a position; the default is never reached for
  -- the fixed openings below.
  atomValue : ℕ → List Atom → Value
  atomValue zero ((_ , v) ∷ _) = v
  atomValue (suc i) (_ ∷ rest) = atomValue i rest
  atomValue _ [] = nat 0

  atomNumber : ℕ → List Atom → ℕ
  atomNumber i opening = number (atomValue i opening)

  absurd-collision : ∀ {H left right} {A : Set} → ¬ Collision H left right → A ⊎ Collision H left right → A
  absurd-collision noCollision = fromInj₁ (λ collision → ⊥-elim (noCollision collision))

module Source (P : Primitives) where
  open Openings P
  open import Conformance.FullAccountBody P using (spentCommit; objectCommit; callerCommit)
  open import Conformance.FullAccountCrypto P using (hash)
  open import Conformance.FullAccountGrantSecurity P using (SpentOpeningsAgree)
  open import Conformance.FullAccountGrantScope P using (ObjectOpeningsAgree; CallerOpeningsAgree; CallerAgreement; CallerCommitted;
    RelevantOpeningsAgree; SemanticScope; PolicyCommitted; IntendedGrant; IntendedPolicy; policySalt; asset; recipientTag; recipientAddress; coinMaximum;
    callerPolicy; unrestricted; pinned; callAsset)
  open import Conformance.FullAccountGrant P using (GrantAuth; salt; recipientKind; pinnedRecipient; maxCoinValue;
    spentPrev; amountOf; grantCoin; Withdrawal)
  open import Conformance.FullAccountGrantSecurity P using (GrantCallEvidence; grantRecord; scoped; identified; recorded; coinAdmitted; ScopeAdmitted; CoinAdmitted; CallerAdmitted)
  open import Conformance.FullAccountLayouts using (grantSpentCommitment; grantScope; scopeCap)
  import Conformance.FullAccountGrantSecurityProof P as GrantProof
  import Conformance.FullAccountGrantScopeProof P as ScopeProof

  hash-result : ∀ xs {s v t} → Run (hash xs) s v t → persistentHash P xs ≡ success v
  hash-result xs = result-run (persistentHash P xs)

  -- callerCommit's nonzero guard does not change the digest.
  caller-result : ∀ salt address {s v t} → Run (callerCommit salt (some address)) s v t →
    persistentHash P (callerOpening salt address) ≡ success v
  caller-result salt address r with then (hash (callerOpening salt address)) r
  ... | c , _ , hashed , rest with then (assert (not (equal c zero32)) "reserved caller commitment") rest
  ...   | _ , _ , _ , returned with return-run returned
  ...     | refl = hash-result (callerOpening salt address) hashed

  -- Spent commitments

  spent-canonical : ∀ {salt total} → Bytes32 salt → total < 256 ^ 16 →
    CanonicalAtoms (commitmentLayout spent) (spentOpening salt total)
  spent-canonical salt total = literal _ refl ∷ salt ∷ uintValue total ∷ []

  spent-fields : ∀ {salt salt′ total total′} → spentOpening salt total ≡ spentOpening salt′ total′ →
    salt ≡ salt′ × total ≡ total′
  spent-fields same = cong (atomValue 1) same , cong (atomNumber 2) same

  spent-openings-or-collision : ∀ {H callSalt callSpent storedSalt storedTotal v s₁ s₂} →
    EncodesThenHashes P H (commitmentLayout spent) →
    Bytes32 callSalt → callSpent < 256 ^ 16 → Bytes32 storedSalt → storedTotal < 256 ^ 16 →
    Run (spentCommit callSalt callSpent) s₁ v s₁ → Run (spentCommit storedSalt storedTotal) s₂ v s₂ →
    (callSalt ≡ storedSalt × callSpent ≡ storedTotal) ⊎
    Collision H (spentBytes callSalt callSpent) (spentBytes storedSalt storedTotal)
  spent-openings-or-collision {callSalt = callSalt} {callSpent} {storedSalt} {storedTotal} hashes cs cn ss sn call stored =
    map₁ spent-fields (primitive-opening-or-collision hashes (spent-canonical cs cn) (spent-canonical ss sn)
      (hash-result (spentOpening callSalt callSpent) call) (hash-result (spentOpening storedSalt storedTotal) stored))

  spent-openings-agree : ∀ {H callSalt callSpent storedSalt storedTotal} →
    EncodesThenHashes P H (commitmentLayout spent) →
    Bytes32 callSalt → callSpent < 256 ^ 16 → Bytes32 storedSalt → storedTotal < 256 ^ 16 →
    ¬ Collision H (spentBytes callSalt callSpent) (spentBytes storedSalt storedTotal) →
    SpentOpeningsAgree callSalt callSpent storedSalt storedTotal
  spent-openings-agree hashes cs cn ss sn noCollision call stored =
    absurd-collision noCollision (spent-openings-or-collision hashes cs cn ss sn call stored)

  -- Object commitments

  object-canonical : ∀ {salt color kind recipient maximum} → CanonicalObject salt color kind recipient maximum →
    CanonicalAtoms (commitmentLayout object) (objectOpening salt color kind recipient maximum)
  object-canonical o = literal _ refl ∷ saltShape ∷ colorShape ∷ kindShape ∷ recipientShape ∷ uintValue maximumBound ∷ []
    where open CanonicalObject o

  ObjectAgreement : Value → Value → Value → Value → ℕ → IntendedPolicy → Set
  ObjectAgreement callSalt color kind recipient maximum p =
    callSalt ≡ policySalt p × color ≡ asset p × number kind ≡ recipientTag p ×
    recipient ≡ recipientAddress p × maximum ≡ coinMaximum p

  object-fields : ∀ {callSalt color kind recipient maximum} p →
    objectOpening callSalt color kind recipient maximum ≡
      objectOpening (policySalt p) (asset p) (nat (recipientTag p)) (recipientAddress p) (coinMaximum p) →
    ObjectAgreement callSalt color kind recipient maximum p
  object-fields p same = cong (atomValue 1) same , cong (atomValue 2) same , cong (atomNumber 3) same ,
    cong (atomValue 4) same , cong (atomNumber 5) same

  object-openings-or-collision : ∀ {H callSalt color kind recipient maximum v s₁ s₂} p →
    EncodesThenHashes P H (commitmentLayout object) →
    CanonicalObject callSalt color kind recipient maximum →
    PolicyObjectCanonical p →
    Run (objectCommit callSalt color kind recipient (nat maximum)) s₁ v s₁ →
    Run (objectCommit (policySalt p) (asset p) (nat (recipientTag p)) (recipientAddress p) (nat (coinMaximum p))) s₂ v s₂ →
    ObjectAgreement callSalt color kind recipient maximum p ⊎
    Collision H (objectBytes callSalt color kind recipient maximum) (policyObjectBytes p)
  object-openings-or-collision {callSalt = callSalt} {color} {kind} {recipient} {maximum} p hashes call intended callRun intendedRun =
    map₁ (object-fields p) (primitive-opening-or-collision hashes (object-canonical call) (object-canonical intended)
      (hash-result (objectOpening callSalt color kind recipient maximum) callRun)
      (hash-result (objectOpening (policySalt p) (asset p) (nat (recipientTag p)) (recipientAddress p) (coinMaximum p)) intendedRun))

  object-openings-agree : ∀ {H callSalt color kind recipient maximum} p →
    EncodesThenHashes P H (commitmentLayout object) →
    CanonicalObject callSalt color kind recipient maximum →
    PolicyObjectCanonical p →
    ¬ Collision H (objectBytes callSalt color kind recipient maximum) (policyObjectBytes p) →
    ObjectOpeningsAgree callSalt color kind recipient maximum p
  object-openings-agree p hashes call intended noCollision callRun intendedRun =
    absurd-collision noCollision (object-openings-or-collision p hashes call intended callRun intendedRun)

  -- Present-caller commitments

  caller-canonical : ∀ {salt address} → Bytes32 salt → Bytes32 address →
    CanonicalAtoms (commitmentLayout presentCaller) (callerOpening salt address)
  caller-canonical salt address = literal _ refl ∷ salt ∷ address ∷ []

  caller-fields : ∀ {salt address salt′ address′} → callerOpening salt address ≡ callerOpening salt′ address′ →
    salt ≡ salt′ × address ≡ address′
  caller-fields same = cong (atomValue 1) same , cong (atomValue 2) same

  caller-openings-or-collision : ∀ {H callSalt address intendedSalt intended v s₁ s₂} →
    EncodesThenHashes P H (commitmentLayout presentCaller) →
    Bytes32 callSalt → Bytes32 address → Bytes32 intendedSalt → Bytes32 intended →
    Run (callerCommit callSalt (some address)) s₁ v s₁ → Run (callerCommit intendedSalt (some intended)) s₂ v s₂ →
    (callSalt ≡ intendedSalt × address ≡ intended) ⊎
    Collision H (callerBytes callSalt address) (callerBytes intendedSalt intended)
  caller-openings-or-collision {callSalt = callSalt} {address} {intendedSalt} {intended} hashes cs ca is ia call intendedRun =
    map₁ caller-fields (primitive-opening-or-collision hashes (caller-canonical cs ca) (caller-canonical is ia)
      (caller-result callSalt address call) (caller-result intendedSalt intended intendedRun))

  caller-openings-agree : ∀ {H callSalt address intendedSalt intended} →
    EncodesThenHashes P H (commitmentLayout presentCaller) →
    CallerPairBound H callSalt address intendedSalt intended →
    CallerOpeningsAgree callSalt address intendedSalt intended
  caller-openings-agree hashes bound call intendedRun =
    absurd-collision noCollision (caller-openings-or-collision hashes saltShape addressShape intendedSaltShape intendedShape call intendedRun)
    where open CallerPairBound bound

  -- Both scope premises

  caller-agreement : ∀ {H ctx ga} p → EncodesThenHashes P H (commitmentLayout presentCaller) →
    CallerBound H ctx ga p → CallerAgreement ctx ga p
  caller-agreement p hashes bound with callerPolicy p
  ... | unrestricted = tt
  ... | pinned intended = λ address observed → caller-openings-agree hashes (bound address observed)

  relevant-openings-agree : ∀ {H op ctx ga xs} p →
    EncodesThenHashes P H (commitmentLayout object) → EncodesThenHashes P H (commitmentLayout presentCaller) →
    CallObjectCanonical op ctx xs ga →
    PolicyObjectCanonical p →
    ¬ Collision H (callObjectBytes op ctx xs ga) (policyObjectBytes p) →
    CallerBound H ctx ga p →
    RelevantOpeningsAgree op ctx ga xs p
  relevant-openings-agree p objectHashes callerHashes call intended noCollision callerBound = record
    { objectAgreement = object-openings-agree p objectHashes call intended noCollision
    ; callerAgreement = caller-agreement p callerHashes callerBound }

  -- One accepted withdrawal

  -- The call's previous spend is below 2^128 because the new spend is.
  call-spent-bounded : ∀ {c op ctx ga xs s} (E : GrantCallEvidence c op ctx ga xs s) → spentPrev ga < 256 ^ 16
  call-spent-bounded {op = op} {ga = ga} {xs} E =
    ℕ.≤-<-trans (ℕ.≤-trans (ℕ.m≤m+n (spentPrev ga) (amountOf op xs)) (ℕ.≤-reflexive (sym spentTotal))) spentBound
    where open ScopeAdmitted (scoped E) using (spentTotal; spentBound)

  cumulative-spend-or-collision : ∀ {H c op ctx ga xs s} (E : GrantCallEvidence c op ctx ga xs s) {salt′ total} →
    EncodesThenHashes P H (commitmentLayout spent) →
    Bytes32 (salt ga) → Bytes32 salt′ → total < 256 ^ 16 →
    Run (spentCommit salt′ total) s (grantSpentCommitment (grantRecord E)) s →
    (salt ga ≡ salt′ × spentPrev ga ≡ total × GrantCallEvidence.spent E ≡ total + amountOf op xs ×
      total + amountOf op xs ≤ number (scopeCap (grantScope (grantRecord E)))) ⊎
    Collision H (spentBytes (salt ga) (spentPrev ga)) (spentBytes salt′ total)
  cumulative-spend-or-collision E hashes callSalt storedSalt storedTotal stored =
    map₁ (λ agree → GrantProof.cumulative-spend E (λ _ _ → agree) stored)
      (spent-openings-or-collision hashes callSalt (call-spent-bounded E) storedSalt storedTotal
        (ScopeAdmitted.spentOpened (scoped E)) stored)


  -- Agreement is needed only for the address actually observed by the call.
  caller-address-injective : ∀ {a b} →
    some (tuple (bool true ∷ a ∷ [])) ≡ some (tuple (bool true ∷ b ∷ [])) → a ≡ b
  caller-address-injective refl = refl

  caller-agreement-or-collision : ∀ {H ctx ga s g} p →
    EncodesThenHashes P H (commitmentLayout presentCaller) → CallerCanonical ctx ga p →
    CallerAdmitted ctx ga s (grantScope g) → CallerCommitted p s (grantScope g) →
    CallerAgreement ctx ga p ⊎ CallerCollision H ctx ga p
  caller-agreement-or-collision {ctx = ctx} {ga} p hashes canonical admitted committed with callerPolicy p
  ... | unrestricted = inj₁ tt
  ... | pinned intended with admitted
  ...   | inj₁ isZero = ⊥-elim (ScopeProof.caller-commit-nonzero (policySalt p) intended committed isZero)
  ...   | inj₂ (address , observed , opened) with canonical address observed
  ...     | cs , ca , ps , pa with caller-openings-or-collision hashes cs ca ps pa opened committed
  ...       | inj₂ collision = inj₂ (address , observed , collision)
  ...       | inj₁ agreement = inj₁ λ other otherObserved call intendedRun →
    subst (λ a → (salt ga ≡ policySalt p) × (a ≡ intended))
      (caller-address-injective (trans (sym observed) otherObserved)) agreement

  -- Both collision alternatives contain the bytes of the actual compared pair.
  scope-enforced-or-collision : ∀ {H op ctx ga xs s g total} p →
    ScopeAdmitted op ctx ga xs (grantCoin op ctx) s g total →
    CoinAdmitted op ga (grantCoin op ctx) s → PolicyCommitted p s g →
    EncodesThenHashes P H (commitmentLayout object) →
    EncodesThenHashes P H (commitmentLayout presentCaller) →
    CallObjectCanonical op ctx xs ga → PolicyObjectCanonical p → CallerCanonical ctx ga p →
    SemanticScope op ctx ga xs p ⊎
    (Collision H (callObjectBytes op ctx xs ga) (policyObjectBytes p) ⊎ CallerCollision H ctx ga p)
  scope-enforced-or-collision {op = op} {ctx} {ga} {xs} {g = g} p scoped coin committed objectHashes callerHashes call policy callerCanonical
    with object-openings-or-collision p objectHashes call policy
      (ScopeAdmitted.objectCommitted scoped) (PolicyCommitted.objectOpening committed)
  ... | inj₂ collision = inj₂ (inj₁ collision)
  ... | inj₁ agreement with caller-agreement-or-collision {g = g} p callerHashes callerCanonical
      (ScopeAdmitted.callerAdmitted scoped) (PolicyCommitted.callerOpening committed)
  ...   | inj₂ collision = inj₂ (inj₂ collision)
  ...   | inj₁ callerAgreement = inj₁ (ScopeProof.scope-enforced scoped coin committed record
      { objectAgreement = λ _ _ → agreement ; callerAgreement = callerAgreement })


  -- Determinism identifies the policy witness with the grant record read by E.
  evidence-scope-or-collision : ∀ {H c op ctx ga xs s} (E : GrantCallEvidence c op ctx ga xs s) p →
    IntendedGrant c ctx ga s p →
    EncodesThenHashes P H (commitmentLayout object) →
    EncodesThenHashes P H (commitmentLayout presentCaller) →
    CallObjectCanonical op ctx xs ga → PolicyObjectCanonical p → CallerCanonical ctx ga p →
    SemanticScope op ctx ga xs p ⊎
    (Collision H (callObjectBytes op ctx xs ga) (policyObjectBytes p) ⊎ CallerCollision H ctx ga p)
  evidence-scope-or-collision E p intended objectHashes callerHashes call policy callerCanonical
    with ScopeProof.same-run-result (identified E) (IntendedGrant.identifierRun intended)
  ... | refl with ScopeProof.same-run-result (recorded E) (IntendedGrant.recordRun intended)
  ... | refl = scope-enforced-or-collision p (scoped E) (coinAdmitted E)
      (IntendedGrant.committedPolicy intended) objectHashes callerHashes call policy callerCanonical


  -- Runtime validation supplies the accepted grant call without repeating its
  -- ABI and state-validation proof.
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
  runtime-grant-scope-or-collision c op ctx xs withdrawal execution intended objectHashes callerHashes call policy callerCanonical =
    E , evidence-scope-or-collision E _ intended objectHashes callerHashes call policy callerCanonical
    where
    E = GrantProof.grant-call-evidence c op ctx (ScopeProof.Runtime.parseGrantAuth c op xs)
      (ScopeProof.Runtime.grantArguments xs) (ScopeProof.checked-grant-execution c op ctx xs execution)
