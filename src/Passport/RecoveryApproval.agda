{-# OPTIONS --safe --without-K #-}

open import Conformance.FullAccountTypes using (Primitives; Value)
import Conformance.FullAccountSignatureBinding as SignatureBinding
open import Midnight.ContractDSL.SymbolicSigning using (Ownership)

module Passport.RecoveryApproval (P : Primitives) (address : Value)
  (ownership : SignatureBinding.Key P → Ownership) where

open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Membership.Propositional using (_∈_)
import Data.List.Relation.Unary.All as All
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (_,_)
open import Data.Sum.Base using (_⊎_)
open import Data.Unit.Base using (⊤)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (ε; _◅_; _◅◅_)
open import Relation.Binary.PropositionalEquality using (_≡_; subst)

open import Conformance.FullAccountTypes using (State)
import Passport.Account as Account
open import Passport.AccountOccurrence P address using (CommittedOccurrence)
open import Passport.AccountSecurity P address ownership using
  (module Binding; module Histories; module Submitted; AgreesIn; Encodes; requiredTokens)
open import Passport.RecoveryIntent P address ownership using
  (Intent; Role; recoveryAuthority; successorDevice; intentOf; roleKey; signedRequest; acceptedChallenge; module Signing)
open import Passport.RecoverySubmission P address ownership

------------------------------------------------------------------------
-- Joint history policy

-- A recovery signing has a role even if its projected signature token does not.
data SharedKeyPolicy : Set where
  oneRole bothRoles : SharedKeyPolicy

otherRole : Role → Role
otherRole recoveryAuthority = successorDevice
otherRole successorDevice = recoveryAuthority

record Consent : Set where
  constructor consent
  field role : Role
        intent : Intent

SharedConsent : SharedKeyPolicy → List Consent → Role → Intent → Set
SharedConsent oneRole _ _ _ = ⊤
SharedConsent bothRoles prior role i =
  roleKey (otherRole role) i ≡ roleKey role i → consent (otherRole role) i ∈ prior

record RecoveryPermission (policy : SharedKeyPolicy) (prior : List Consent)
    (key : Binding.Key) (challenge : Binding.RecoveryChallenge) : Set where
  field signingRole : Role
  intent = intentOf challenge
  field usesRoleKey : roleKey signingRole intent ≡ key
        ownConsent : consent signingRole intent ∈ prior
        sharedConsent : SharedConsent policy prior signingRole intent

-- Generic approvals, operation signatures, compromises and attacker signatures
-- retain their original rules. Only honest signing of a recovery request adds a rule.
SigningPolicy : SharedKeyPolicy → List Consent → Signing.Event → Set
SigningPolicy policy prior (Signing.honestSign k (Binding.recoveryRequest c)) = RecoveryPermission policy prior k c
SigningPolicy _ _ _ = ⊤

StepPolicy : SharedKeyPolicy → List Consent → ∀ {s t} → Histories.Step s t → Set
StepPolicy policy prior (Histories.signing step) = SigningPolicy policy prior (Signing.Transition.event step)
StepPolicy _ _ (Histories.invocation _ _ _ _ _) = ⊤

-- Consent entries are trusted ceremony inputs. Erasing only those entries and
-- policy evidence leaves the indexed trace, with all signing and call steps intact.
data Governed (policy : SharedKeyPolicy) (prior : List Consent) : ∀ {s t} → Histories.Trace s t → Set where
  end : ∀ {s} → Governed policy prior {s} ε
  approveIntent : ∀ {s t} {trace : Histories.Trace s t} (role : Role) (i : Intent) →
    Governed policy (consent role i ∷ prior) trace → Governed policy prior trace
  advance : ∀ {s m t} {step : Histories.Step s m} {rest : Histories.Trace m t} →
    StepPolicy policy prior step → Governed policy prior rest → Governed policy prior (step ◅ rest)

take-prefix : ∀ {policy prior s m t} (prefix : Histories.Trace s m) {suffix : Histories.Trace m t} →
  Governed policy prior (prefix ◅◅ suffix) → Governed policy prior prefix
take-prefix ε end = end
take-prefix prefix (approveIntent role i rest) = approveIntent role i (take-prefix prefix rest)
take-prefix ε (advance _ _) = end
take-prefix (_ ◅ prefix) (advance permission rest) = advance permission (take-prefix prefix rest)

------------------------------------------------------------------------
-- Approvals in a submission's strict prefix

record RecoverySigning (policy : SharedKeyPolicy) : Set where
  constructor signed
  field key : Binding.Key
        challenge : Binding.RecoveryChallenge
        priorConsents : List Consent
        permission : RecoveryPermission policy priorConsents key challenge

signingAt : ∀ policy prior {s t} (step : Histories.Step s t) →
  StepPolicy policy prior step → List (RecoverySigning policy)
signingAt policy prior
  (Histories.signing (Signing.transition (Signing.honestSign k (Binding.recoveryRequest c)) _ _)) permission =
  signed k c prior permission ∷ []
signingAt _ _ _ _ = []

recoverySignings : ∀ {policy prior s t} {trace : Histories.Trace s t} →
  Governed policy prior trace → List (RecoverySigning policy)
recoverySignings end = []
recoverySignings (approveIntent _ _ rest) = recoverySignings rest
recoverySignings (advance {step = step} permission rest) = signingAt _ _ step permission ++ recoverySignings rest

record EarlierApproval {policy : SharedKeyPolicy} (signings : List (RecoverySigning policy))
    (role : Role) (i : Intent) (checkedDigest : Value) : Set where
  field signing : RecoverySigning policy
        inPrefix : signing ∈ signings
        matchingIntent : intentOf (RecoverySigning.challenge signing) ≡ i
        matchingKey : RecoverySigning.key signing ≡ roleKey role i
        matchingDigest : Encodes (RecoverySigning.key signing , Binding.recoveryRequest (RecoverySigning.challenge signing))
          checkedDigest

record EarlierRoleConsent {policy : SharedKeyPolicy} (signings : List (RecoverySigning policy))
    (role : Role) (i : Intent) (checkedDigest : Value) : Set where
  field approval : EarlierApproval signings role i checkedDigest
        roleConsent : consent role i ∈ RecoverySigning.priorConsents (EarlierApproval.signing approval)

-- Intent agreement allows signing inputs to vary but distinguishes recovery
-- from operation signing, which need not have gone through this ceremony.
intentView : Binding.Request → Maybe Intent
intentView (Binding.recoveryRequest c) = just (intentOf c)
intentView (Binding.operationRequest _ _) = nothing

InvocationTokens : ∀ {s t} → Signing.State → CommittedOccurrence s t → Set
InvocationTokens {s} knowledge event = All.All (Signing.Available knowledge) (requiredTokens s environment call)
  where open CommittedOccurrence event

record CommittedInvocationIn {start end} (trace : Histories.Trace start end) : Set where
  field before after : State
        knowledge : Signing.State
        prefix : Histories.Trace start (before , knowledge)
        event : CommittedOccurrence before after
        suffix : Histories.Trace (after , knowledge) end
        available : InvocationTokens knowledge event
  open CommittedOccurrence event
  field splits : trace ≡ prefix ◅◅
          (Histories.invocation environment call (Account.committed answer effects) available executed ◅ suffix)

installingInvocation : ∀ {start end} {trace : Histories.Trace start end} →
  PendingSubmissionIn trace → CommittedInvocationIn trace
installingInvocation origin = record
  { before = before ; after = installed ; knowledge = knowledge ; prefix = prefix
  ; event = event ; suffix = suffix ; available = available ; splits = splits }
  where open PendingSubmissionIn origin

module AtInvocation {end} (history : Histories.History end)
    (invocation : CommittedInvocationIn (Histories.History.execution history)) where
  open CommittedInvocationIn invocation public

  prefixHistory : Histories.History (before , knowledge)
  prefixHistory = let open Histories.History history in
    Histories.rooted deploymentEnvironment deployment deploymentOutcome initial initialized prefix

  strictPrefix : ∀ {policy} → Governed policy [] (Histories.History.execution history) → Governed policy [] prefix
  strictPrefix governed = take-prefix prefix (subst (Governed _ []) splits governed)

module SubmissionSigning {s t knowledge} (prefix : Histories.History (s , knowledge))
    {event : CommittedOccurrence s t} (checked : CheckedSubmission event) where

  challenge : Binding.RecoveryChallenge
  challenge = acceptedChallenge event checked

  intent : Intent
  intent = intentOf challenge

  checkedDigest : Value
  checkedDigest = Submitted.digest (CheckedSubmission.guards checked)

  -- The relevant key and digest must select this intent among honest signings
  -- in the strict prefix, even if the signer inputs differ.
  Agreement : Role → Set
  Agreement role = AgreesIn intentView prefix (signedRequest role challenge)

  Controlled : Role → Set
  Controlled role = Signing.Controlled knowledge (roleKey role intent)

record GovernedSubmission {policy s t knowledge} (prefix : Histories.History (s , knowledge))
    {event : CommittedOccurrence s t} (checked : CheckedSubmission event)
    (strictPrefix : Governed policy [] (Histories.History.execution prefix)) : Set where
  open SubmissionSigning prefix checked public
  field approval : ∀ role → Agreement role →
          Controlled role ⊎ EarlierApproval (recoverySignings strictPrefix) role intent checkedDigest

record FinalisesGovernedSubmission {policy : SharedKeyPolicy} {s knowledge t}
    (history : Histories.History (s , knowledge))
    (governed : Governed policy [] (Histories.History.execution history)) (event : CommittedOccurrence s t) : Set where
  field submission : FinalisesJointSubmission history event
  module Origin = PendingSubmissionIn (FinalisesJointSubmission.origin submission)
  module At = AtInvocation history (installingInvocation (FinalisesJointSubmission.origin submission))
  field provenance : GovernedSubmission At.prefixHistory Origin.checked (At.strictPrefix governed)
  open GovernedSubmission provenance public
