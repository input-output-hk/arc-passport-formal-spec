{-# OPTIONS --safe --without-K #-}

open import Conformance.FullAccountTypes using (Primitives; Value)
import Conformance.FullAccountSignatureBinding as SignatureBinding
open import Midnight.ContractDSL.SymbolicSigning using (Ownership)

-- Local commits, not native ledger adoption. A governed history augments
-- a joint history with trusted role consents. Every honest recovery signing
-- in it follows the policy; operation signing and other steps keep their rules.
module Passport.RecoveryApprovalProperties (P : Primitives) (address : Value)
  (ownership : SignatureBinding.Key P → Ownership) where

open import Data.List.Base using ([])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Sum.Base using (_⊎_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

open import Passport.AccountOccurrence P address using (CommittedOccurrence; Resolved; module Runtime)
open import Passport.AccountSecurity P address ownership using (module Histories)
open import Passport.RecoveryApproval P address ownership
import Passport.RecoveryApprovalProof P address ownership as Proof
open import Passport.RecoveryIntent P address ownership using (recoveryAuthority; successorDevice; roleKey)
open import Passport.RecoverySubmission P address ownership using (CheckedSubmission)

-- At a committed recovery submission, each role's agreement on the strict
-- prefix gives either control at submission or an earlier signing that matches
-- the key and checked digest and carries prior consent to the same intent.
-- Availability comes from the invocation, even if it is never finalised.
committed-submission-approval : ∀ {policy end} (history : Histories.History end) →
  (governed : Governed policy [] (Histories.History.execution history)) →
  (invocation : CommittedInvocationIn (Histories.History.execution history)) →
  let module At = AtInvocation history invocation in
  Resolved At.event Runtime.submitRecovery → Σ (CheckedSubmission At.event) λ checked →
    GovernedSubmission At.prefixHistory checked (At.strictPrefix governed)
committed-submission-approval = Proof.committed-submission-approval

-- Finalisation selects the submission that actually installed its record.
-- Its approval result uses the same strict prefix as for any other submission.
finalisation-enacts-governed-submission : ∀ {policy s t knowledge} (history : Histories.History (s , knowledge)) →
  (governed : Governed policy [] (Histories.History.execution history)) →
  (event : CommittedOccurrence s t) → Resolved event Runtime.finaliseRecovery →
  FinalisesGovernedSubmission history governed event
finalisation-enacts-governed-submission = Proof.finalisation-enacts-governed-submission

-- A distinct key identifies its role. A shared key alone does not.
consent-for-distinct-keys : ∀ {policy s knowledge t} {prefix : Histories.History (s , knowledge)}
  {event : CommittedOccurrence s t} {checked : CheckedSubmission event}
  {strictPrefix : Governed policy [] (Histories.History.execution prefix)}
  (result : GovernedSubmission prefix checked strictPrefix) →
  let open GovernedSubmission result in
  roleKey recoveryAuthority intent ≢ roleKey successorDevice intent → ∀ role → Agreement role →
  Controlled role ⊎ EarlierRoleConsent (recoverySignings strictPrefix) role intent checkedDigest
consent-for-distinct-keys = Proof.consent-for-distinct-keys

consent-under-both-role-policy : ∀ {s knowledge t} {prefix : Histories.History (s , knowledge)}
  {event : CommittedOccurrence s t} {checked : CheckedSubmission event}
  {strictPrefix : Governed bothRoles [] (Histories.History.execution prefix)}
  (result : GovernedSubmission prefix checked strictPrefix) →
  let open GovernedSubmission result in
  ∀ role → Agreement role → Controlled role ⊎ EarlierRoleConsent (recoverySignings strictPrefix) role intent checkedDigest
consent-under-both-role-policy = Proof.consent-under-both-role-policy

-- A shared uncontrolled key needs only one agreement premise. Both consents
-- come before the same signing; this does not assert two signatures or actors.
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
both-consents-for-a-shared-key = Proof.both-consents-for-a-shared-key