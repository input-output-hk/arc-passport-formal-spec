{-# OPTIONS --safe --without-K #-}

open import Conformance.FullAccountTypes
import Conformance.FullAccountSignatureBinding as SignatureBinding
open import Midnight.ContractDSL.SymbolicSigning using (Ownership)

module Passport.SpendSafety (P : Primitives) (address : Value)
  (ownership : SignatureBinding.Key P → Ownership) where

open import Conformance.FullAccountBody P using (Operation)
import Conformance.FullAccountDeviceSecurity P as Device
open import Conformance.FullAccountGrantScope P
open import Conformance.FullAccountGrantSecurity P hiding (live)
open import Data.Bool.Base using (true)
open import Data.List.Relation.Unary.All using (All)
open import Data.Product.Base using (_,_; uncurry′)
import Passport.Account as Account
open import Passport.AccountOccurrence P address
import Passport.AccountSecurity P address ownership as Security
open import Passport.DeviceReplay P address
import Passport.GrantReplay P address as GrantReplay
import Passport.GrantSpending P as Spending
import Passport.SpendEffectEvidence P address ownership as Outgoing
import Passport.TransactionSafety P address ownership as Transaction
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (ε; _◅_)
open import Relation.Binary.PropositionalEquality using (_≡_)

open Security using (module Histories; module Symbolic; SignedRequest; requiredTokens; AgreesIn; RequestProvenance)
open Spending.Histories address using (HistoryAgreement; historyBook; module Runs)

-- The head constructor selects an invocation already in the trace. Its token
-- witnesses come from that step, not from an extra premise about the spender.
module _ {s t knowledge} (event : CommittedOccurrence s t) where
  open CommittedOccurrence event

  data InvocationIn : ∀ {start end} → Histories.Trace start end → Set where
    here : ∀ {end available} {rest : Histories.Trace (t , knowledge) end} →
      InvocationIn (Histories.invocation environment call (Account.committed answer effects) available executed ◅ rest)
    later : ∀ {start middle end} {step : Histories.Step start middle} {rest : Histories.Trace middle end} →
      InvocationIn rest → InvocationIn (step ◅ rest)

module _ {s t : State} {knowledge : Symbolic.Signatures.State} {event : CommittedOccurrence s t} where
  private variable start end : Histories.JointState

  strictPrefix : ∀ {trace : Histories.Trace start end} → InvocationIn {knowledge = knowledge} event trace →
    Histories.Trace start (s , knowledge)
  strictPrefix here = ε
  strictPrefix (later {step = step} found) = step ◅ strictPrefix found

  strictSuffix : ∀ {trace : Histories.Trace start end} → InvocationIn {knowledge = knowledge} event trace →
    Histories.Trace (t , knowledge) end
  strictSuffix (here {rest = rest}) = rest
  strictSuffix (later found) = strictSuffix found

  invocationTokens : ∀ {trace : Histories.Trace start end} → InvocationIn {knowledge = knowledge} event trace →
    All (Symbolic.Signatures.Available knowledge)
      (requiredTokens s (CommittedOccurrence.environment event) (CommittedOccurrence.call event))
  invocationTokens (here {available = available}) = available
  invocationTokens (later found) = invocationTokens found

  beforeInvocation : (history : Histories.History end) →
    InvocationIn {knowledge = knowledge} event (Histories.History.execution history) → Histories.History (s , knowledge)
  beforeInvocation history found = let open Histories.History history in
    Histories.rooted deploymentEnvironment deployment deploymentOutcome initial initialized (strictPrefix found)

record DeviceAuthority {s t} (event : CommittedOccurrence s t) : Set where
  private
    ctx = occurrenceContext event
    xs = occurrenceArguments event

  field curve : Curve
        operation : Operation
        resolved : Resolved event (Runtime.device curve operation)
        evidence : Device.DeviceCall curve operation ctx xs s (CommittedOccurrence.answer event) t
        consumedCredentials : Transaction.ConsumedCredentials evidence

  use : DeviceUse s t
  use = record { curve = curve ; operation = operation ; event = event ; resolved = resolved ; evidence = evidence }

  open DeviceUse use public using (signingKey; request)

  signedRequest : SignedRequest
  signedRequest = signingKey , request

  private authorised = Device.DeviceCall.authorised evidence

  currentEntry : Value
  currentEntry = Device.Authorisation.current authorised

  currentLive : member currentEntry (fields (cell "devices" s)) ≡ true
  currentLive = Device.Authorisation.currentLive authorised

record GrantAuthority {s t} (before : Runs.History s) (event : CommittedOccurrence s t) : Set where
  private
    ctx = occurrenceContext event
    xs = occurrenceArguments event
    operands = Runtime.grantArguments xs

  field curve : Curve
        operation : Operation
        resolved : Resolved event (Runtime.grant curve operation)
        finalState : GrantFinalState curve operation ctx (Runtime.parseGrantAuth curve operation xs) operands s t

  evidence = GrantFinalState.callEvidence finalState
  private ga = Runtime.parseGrantAuth curve operation xs

  field scope : ∀ {policy} → IntendedGrant curve ctx ga s policy →
          RelevantOpeningsAgree operation ctx ga operands policy → SemanticScope operation ctx ga operands policy
        cap : HistoryAgreement before →
          Spending.CallAgreement (Runtime.grant curve operation) ctx xs s (historyBook before) →
          Transaction.HistoricalCap before evidence

  use : GrantReplay.Spend s t
  use = record { curve = curve ; operation = operation ; event = event ; resolved = resolved ; finalState = finalState }

  open GrantReplay.Spend use public using (signingKey; request; identifier; recordValue)

  signedRequest : SignedRequest
  signedRequest = signingKey , request

  live : LiveGrant curve ctx (Runtime.parseGrantAuth curve operation xs) s recordValue
  live = GrantCallEvidence.live evidence

data SpendAuthority {s t} (before : Runs.History s) (event : CommittedOccurrence s t) : SignedRequest → Set where
  byDevice : (source : DeviceAuthority event) → SpendAuthority before event (DeviceAuthority.signedRequest source)
  byGrant : (source : GrantAuthority before event) → SpendAuthority before event (GrantAuthority.signedRequest source)

record SpendSafety {s t knowledge} (before : Histories.History (s , knowledge))
    (event : CommittedOccurrence s t) : Set where
  field movement : Outgoing.OutgoingCoverage event
  request = Outgoing.OutgoingCoverage.request movement
  field authority : SpendAuthority (Histories.contractHistory before) event request
        tokenOrigin : Security.Provenance before (uncurry′ Symbolic.token request)
        provenance : AgreesIn (λ r → r) before request → RequestProvenance (λ r → r) before request
