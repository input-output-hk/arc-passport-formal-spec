# Joint histories of calls and signing

`required before environment call` lists the tokens needed for an attempted
call. A signed request may bind a nonce or key from the contract state.

```agda
{-# OPTIONS --safe --without-K #-}

module Midnight.ContractDSL.AdversarialLifecycle where

open import Data.List.Base using (List)
open import Data.List.Relation.Unary.All using (All)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive

open import Midnight.ContractDSL.Lifecycle
import Midnight.ContractDSL.SymbolicSigning as Signing

module Joint {ℓ} (L : Lifecycle ℓ) (identity : Lifecycle.Identity L)
  (S : Signing.Interface ℓ)
  (required : Lifecycle.State L → Lifecycle.Environment L → Lifecycle.Call L →
    List (Signing.Model.Token S)) where
  open Lifecycle L
  module Contract = Runs L identity
  module Signatures = Signing.Model S

  JointState : Set ℓ
  JointState = State × Signatures.State
```

## Interleaving calls and signing

Steps interleave without clock or fairness constraints. Each required token
must already be available and is not consumed. The instance justifies its
list: availability neither parses bytes nor proves authorization. A call
with invalid signatures may require no tokens and still be refused by `Invoke`.

```agda
  data Step : JointState → JointState → Set ℓ where
    signing : ∀ {contract before after} →
      Signatures.Transition before after →
      Step (contract , before) (contract , after)
    invocation : ∀ {before after knowledge} environment call outcome →
      All (Signatures.Available knowledge) (required before environment call) →
      Invoke identity environment call before outcome after →
      Step (before , knowledge) (after , knowledge)

  Trace : JointState → JointState → Set ℓ
  Trace = Star Step
```

## Roots and projections

The deployment witness and empty signing state root the history; deployment
is not a step. Each projection keeps its component's steps in order, and the
contract projection also keeps the deployment witness.

```agda
  record History (final : JointState) : Set ℓ where
    constructor rooted
    field deploymentEnvironment : DeploymentEnvironment
          deployment : Deployment
          deploymentOutcome : Outcome
          initial : State
          initialized : Deploy identity deploymentEnvironment deployment deploymentOutcome initial
          execution : Trace (initial , Signatures.initial) final

  extend : ∀ {s t} → History s → Trace s t → History t
  extend h trace = let open History h in
    rooted deploymentEnvironment deployment deploymentOutcome initial initialized (execution ◅◅ trace)

  contractTrace : ∀ {s t} → Trace s t → Contract.Trace (proj₁ s) (proj₁ t)
  contractTrace ε = ε
  contractTrace (signing _ ◅ rest) = contractTrace rest
  contractTrace (invocation environment call outcome _ executed ◅ rest) =
    Contract.event environment call outcome executed ◅ contractTrace rest

  signingTrace : ∀ {s t} → Trace s t → Signatures.Trace (proj₂ s) (proj₂ t)
  signingTrace ε = ε
  signingTrace (signing x ◅ rest) = x ◅ signingTrace rest
  signingTrace (invocation _ _ _ _ _ ◅ rest) = signingTrace rest

  contractHistory : ∀ {final} → History final → Contract.History (proj₁ final)
  contractHistory h = let open History h in
    Contract.rooted deploymentEnvironment deployment deploymentOutcome initial initialized
      (contractTrace execution)

  signingHistory : ∀ {final} → History final →
    Signatures.Trace Signatures.initial (proj₂ final)
  signingHistory h = signingTrace (History.execution h)
```

[`required-provenance`](https://github.com/input-output-hk/arc-passport-formal-spec/blob/main/src/Midnight/ContractDSL/AdversarialLifecycleProperties.agda#L52)
shows that each required token available at the end of a rooted history has a
currently attacker-controlled key or was honestly issued in the signing trace.

Continue with [channels and machines in the architecture](https://github.com/input-output-hk/arc-passport-formal-spec/blob/main/src/Midnight/Passport/Semantics.lagda.md#channels-and-machines).
