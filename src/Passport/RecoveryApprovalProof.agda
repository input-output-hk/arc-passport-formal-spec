{-# OPTIONS --safe --without-K #-}

open import Conformance.FullAccountTypes using (Primitives; Value)
import Conformance.FullAccountSignatureBinding as SignatureBinding
open import Midnight.ContractDSL.SymbolicSigning using (Ownership)

module Passport.RecoveryApprovalProof (P : Primitives) (address : Value)
  (ownership : SignatureBinding.Key P → Ownership) where

open import Data.Empty using (⊥-elim)
open import Data.List.Base using ([]; _∷_; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ʳ)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.Any using (here)
open import Data.Maybe.Base using (just)
open import Data.Product.Base using (Σ; _×_; _,_; uncurry′)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; map₂)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; cong; subst; sym; trans)

import Conformance.FullAccountSignatureBindingProperties P as BindingFacts
open import Passport.AccountOccurrence P address using (CommittedOccurrence; Resolved; module Runtime)
open import Passport.AccountSecurity P address ownership using (module Binding; module Histories; module Submitted;
  module Symbolic; Encodes)
open import Passport.RecoveryApproval P address ownership
open import Passport.RecoveryIntent P address ownership using
  (Role; recoveryAuthority; successorDevice; intentOf; roleKey; signedRequest; acceptedChallenge; module Signing)
import Passport.RecoveryIntentProof P address ownership as IntentProof
open import Passport.RecoverySubmission P address ownership
import Passport.RecoverySubmissionProof P address ownership as SubmissionProof

private
  locate-signing : ∀ {policy prior s t k c before} {trace : Histories.Trace s t}
    (governed : Governed policy prior trace) →
    Signing.Occurs (Signing.honestSign k (Binding.recoveryRequest c)) before (Histories.signingTrace trace) →
    Σ (RecoverySigning policy) λ signing → signing ∈ recoverySignings governed ×
      RecoverySigning.key signing ≡ k × RecoverySigning.challenge signing ≡ c
  locate-signing end ()
  locate-signing (approveIntent _ _ rest) at = locate-signing rest at
  locate-signing (advance {step = Histories.invocation _ _ _ _ _} _ rest) at = locate-signing rest at
  locate-signing (advance {step = Histories.signing _} permission rest) (Signing.now _ _ _) =
    signed _ _ _ permission , here refl , refl , refl
  locate-signing {policy} {prior} (advance {step = step@(Histories.signing _)} permission rest) (Signing.later _ at)
    with locate-signing rest at
  ... | signing , inRest , matchesKey , matchesChallenge =
    signing , ∈-++⁺ʳ (signingAt policy prior step permission) inRest , matchesKey , matchesChallenge

  issued-approval : ∀ {policy prior s t i role request before digest} {trace : Histories.Trace s t}
    (prefix : Governed policy prior trace) →
    Signing.Occurs (Signing.honestSign (roleKey role i) request) before (Histories.signingTrace trace) →
    Encodes (roleKey role i , request) digest →
    intentView request ≡ just i → EarlierApproval (recoverySignings prefix) role i digest
  issued-approval {request = Binding.operationRequest _ _} prefix at encoded ()
  issued-approval {request = Binding.recoveryRequest _} prefix at encoded refl with locate-signing prefix at
  ... | signing , inPrefix , keyMatches , refl = record
    { signing = signing ; inPrefix = inPrefix ; matchingIntent = refl ; matchingKey = keyMatches
    ; matchingDigest = trans (cong (λ k → Binding.encode k (Binding.recoveryRequest (RecoverySigning.challenge signing)))
        keyMatches) encoded }

  encoding : ∀ {s t} {event : CommittedOccurrence s t} (checked : CheckedSubmission event) (role : Role) →
    Encodes (signedRequest role (acceptedChallenge event checked)) (Submitted.digest (CheckedSubmission.guards checked))
  encoding checked recoveryAuthority with CheckedSubmission.encodesDigest checked
  ... | encoded All.∷ _ = encoded
  encoding checked successorDevice with CheckedSubmission.encodesDigest checked
  ... | _ All.∷ encoded All.∷ _ = encoded

  role-token : ∀ {s t knowledge} {event : CommittedOccurrence s t} (checked : CheckedSubmission event) →
    InvocationTokens knowledge event → ∀ role →
    Signing.Available knowledge (uncurry′ Symbolic.token (signedRequest role (acceptedChallenge event checked)))
  role-token {knowledge = knowledge} {event = event} checked available role = pick role
    (subst (All.All (Signing.Available knowledge))
      (cong (map (uncurry′ Symbolic.token)) (IntentProof.accepted-requests event checked)) available)
    where
    c = acceptedChallenge event checked
    pick : ∀ role → All.All (Signing.Available knowledge)
      (map (uncurry′ Symbolic.token) (signedRequest recoveryAuthority c ∷ signedRequest successorDevice c ∷ [])) →
      Signing.Available knowledge (uncurry′ Symbolic.token (signedRequest role c))
    pick recoveryAuthority (token All.∷ _) = token
    pick successorDevice (_ All.∷ token All.∷ _) = token

  submission-provenance : ∀ {policy s t knowledge} (prefix : Histories.History (s , knowledge))
    {event : CommittedOccurrence s t} (checked : CheckedSubmission event)
    (strictPrefix : Governed policy [] (Histories.History.execution prefix)) →
    InvocationTokens knowledge event → GovernedSubmission prefix checked strictPrefix
  submission-provenance {knowledge = knowledge} prefix checked strictPrefix available = record { approval = role-approval }
    where
    open SubmissionSigning prefix checked
    role-approval : ∀ role → Agreement role → Controlled role ⊎
      EarlierApproval (recoverySignings strictPrefix) role intent checkedDigest
    role-approval role agreed with BindingFacts.request-provenance ownership intentView
      encoded (Histories.signingHistory prefix) (agreed _ encoded) (role-token {knowledge = knowledge} checked available role)
      where encoded = encoding checked role
    ... | inj₁ controlled = inj₁ controlled
    ... | inj₂ (issuance , matching) = inj₂
      (issued-approval strictPrefix (Signing.HonestlyIssued.occurs issuance)
        (trans (Signing.HonestlyIssued.encodes issuance) (encoding checked role)) matching)

committed-submission-approval : ∀ {policy end} (history : Histories.History end) →
  (governed : Governed policy [] (Histories.History.execution history)) →
  (invocation : CommittedInvocationIn (Histories.History.execution history)) →
  let module At = AtInvocation history invocation in
  Resolved At.event Runtime.submitRecovery → Σ (CheckedSubmission At.event) λ checked →
    GovernedSubmission At.prefixHistory checked (At.strictPrefix governed)
committed-submission-approval history governed invocation resolved =
  checked , submission-provenance At.prefixHistory checked (At.strictPrefix governed) At.available
  where
  module At = AtInvocation history invocation
  checked = SubmissionProof.committed-submission At.event resolved

finalisation-enacts-governed-submission : ∀ {policy s t knowledge} (history : Histories.History (s , knowledge)) →
  (governed : Governed policy [] (Histories.History.execution history)) →
  (event : CommittedOccurrence s t) → Resolved event Runtime.finaliseRecovery →
  FinalisesGovernedSubmission history governed event
finalisation-enacts-governed-submission history governed event resolved = record
  { submission = submission
  ; provenance = submission-provenance At.prefixHistory Origin.checked (At.strictPrefix governed) Origin.available }
  where
  submission = SubmissionProof.finalisation-enacts-joint-submission history event resolved
  module Origin = PendingSubmissionIn (FinalisesJointSubmission.origin submission)
  module At = AtInvocation history (installingInvocation (FinalisesJointSubmission.origin submission))

private
  move-consent : ∀ {prior r r′ i i′} → r ≡ r′ → i ≡ i′ → consent r i ∈ prior → consent r′ i′ ∈ prior
  move-consent refl refl c = c

  same-role : ∀ {i} → roleKey recoveryAuthority i ≢ roleKey successorDevice i → ∀ r r′ →
    roleKey r i ≡ roleKey r′ i → r ≡ r′
  same-role _ recoveryAuthority recoveryAuthority _ = refl
  same-role _ successorDevice successorDevice _ = refl
  same-role distinct recoveryAuthority successorDevice same = ⊥-elim (distinct same)
  same-role distinct successorDevice recoveryAuthority same = ⊥-elim (distinct (sym same))

  distinct-consent : ∀ {policy signings role i digest} → roleKey recoveryAuthority i ≢ roleKey successorDevice i →
    EarlierApproval {policy} signings role i digest → EarlierRoleConsent signings role i digest
  distinct-consent {role = role} distinct approval = record
    { approval = approval
    ; roleConsent = move-consent (same-role distinct signingRole role matches) matchingIntent ownConsent }
    where
    open EarlierApproval approval
    open RecoveryPermission (RecoverySigning.permission signing)
    matches = trans (cong (roleKey signingRole) (sym matchingIntent)) (trans usesRoleKey matchingKey)

consent-for-distinct-keys : ∀ {policy s knowledge t} {prefix : Histories.History (s , knowledge)}
  {event : CommittedOccurrence s t} {checked : CheckedSubmission event}
  {strictPrefix : Governed policy [] (Histories.History.execution prefix)}
  (result : GovernedSubmission prefix checked strictPrefix) →
  let open GovernedSubmission result in
  roleKey recoveryAuthority intent ≢ roleKey successorDevice intent → ∀ role → Agreement role →
  Controlled role ⊎ EarlierRoleConsent (recoverySignings strictPrefix) role intent checkedDigest
consent-for-distinct-keys result distinct role agreed =
  map₂ (distinct-consent distinct) (GovernedSubmission.approval result role agreed)

private
  role-choice : ∀ r signedAs → r ≡ signedAs ⊎ r ≡ otherRole signedAs
  role-choice recoveryAuthority recoveryAuthority = inj₁ refl
  role-choice recoveryAuthority successorDevice = inj₂ refl
  role-choice successorDevice recoveryAuthority = inj₂ refl
  role-choice successorDevice successorDevice = inj₁ refl

both-role-policy-consent : ∀ {signings role i digest} (approval : EarlierApproval {bothRoles} signings role i digest) →
  ∀ governedRole → roleKey governedRole i ≡ roleKey role i →
  consent governedRole i ∈ RecoverySigning.priorConsents (EarlierApproval.signing approval)
both-role-policy-consent {i = i} approval governedRole sameKey = choose (role-choice governedRole signingRole)
  where
  open EarlierApproval approval
  open RecoveryPermission (RecoverySigning.permission signing)
  choose : governedRole ≡ signingRole ⊎ governedRole ≡ otherRole signingRole →
    consent governedRole i ∈ RecoverySigning.priorConsents signing
  choose (inj₁ same) = move-consent (sym same) matchingIntent ownConsent
  choose (inj₂ other) = move-consent (sym other) matchingIntent (sharedConsent sharedKey)
    where
    sharedKey = trans (cong (roleKey (otherRole signingRole)) matchingIntent)
      (trans (cong (λ r → roleKey r i) (sym other)) (trans sameKey (trans (sym matchingKey) (sym usesRoleKey))))

consent-under-both-role-policy : ∀ {s knowledge t} {prefix : Histories.History (s , knowledge)}
  {event : CommittedOccurrence s t} {checked : CheckedSubmission event}
  {strictPrefix : Governed bothRoles [] (Histories.History.execution prefix)}
  (result : GovernedSubmission prefix checked strictPrefix) →
  let open GovernedSubmission result in
  ∀ role → Agreement role → Controlled role ⊎ EarlierRoleConsent (recoverySignings strictPrefix) role intent checkedDigest
consent-under-both-role-policy result role agreed = map₂
  (λ approval → record { approval = approval ; roleConsent = both-role-policy-consent approval role refl })
  (GovernedSubmission.approval result role agreed)

both-consents-for-a-shared-key : ∀ {s knowledge t} {prefix : Histories.History (s , knowledge)}
  {event : CommittedOccurrence s t} {checked : CheckedSubmission event}
  {strictPrefix : Governed bothRoles [] (Histories.History.execution prefix)}
  (result : GovernedSubmission prefix checked strictPrefix) →
  let open GovernedSubmission result in
  roleKey recoveryAuthority intent ≡ roleKey successorDevice intent → Agreement recoveryAuthority →
  Controlled recoveryAuthority ⊎
    (Σ (EarlierApproval (recoverySignings strictPrefix) recoveryAuthority intent checkedDigest) λ earlier →
      let prior = RecoverySigning.priorConsents (EarlierApproval.signing earlier) in
      consent recoveryAuthority intent ∈ prior × consent successorDevice intent ∈ prior)
both-consents-for-a-shared-key result sameKey agreed = map₂
  (λ earlier → earlier , both-role-policy-consent earlier recoveryAuthority refl ,
    both-role-policy-consent earlier successorDevice (sym sameKey))
  (GovernedSubmission.approval result recoveryAuthority agreed)
