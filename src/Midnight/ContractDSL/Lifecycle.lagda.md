# From a call to a history

The [recovery slice](https://github.com/input-output-hk/arc-passport-formal-spec/blob/main/docs/recovery-specification.md)
uses build and admission; the [full account](Passport.Account.html) runs calls
locally and reports commitment or refusal. `Lifecycle` abstracts from the
contract language and VM. The instance chooses deployment roots, including
whether failed deployments count. `Deploy` and `Invoke` may be nondeterministic.

```agda
{-# OPTIONS --safe --without-K #-}

module Midnight.ContractDSL.Lifecycle where

open import Level
open import Relation.Binary.Construct.Closure.ReflexiveTransitive

record Lifecycle (ℓ : Level) : Set (suc ℓ) where
  field Identity DeploymentEnvironment Environment Deployment Call State Outcome : Set ℓ
        Deploy : Identity → DeploymentEnvironment → Deployment → Outcome → State → Set ℓ
        Invoke : Identity → Environment → Call → State → Outcome → State → Set ℓ
```

## Invocation traces

For one identity, `Star` joins full invocation labels, including refusals if
`Invoke` records them. The trace does not select what an observer can see.

```agda
module Runs {ℓ} (L : Lifecycle ℓ) (identity : Lifecycle.Identity L) where
  open Lifecycle L

  record Step (before after : State) : Set ℓ where
    constructor event
    field environment : Environment
          call : Call
          outcome : Outcome
          executed : Invoke identity environment call before outcome after

  Trace : State → State → Set ℓ
  Trace = Star Step
```

## Deployment-rooted histories

A history keeps its deployment witness as calls are appended.

```agda
  record History (final : State) : Set ℓ where
    constructor rooted
    field deploymentEnvironment : DeploymentEnvironment
          deployment : Deployment
          deploymentOutcome : Outcome
          initial : State
          initialized : Deploy identity deploymentEnvironment deployment deploymentOutcome initial
          execution : Trace initial final

  extend : ∀ {s t} → History s → Trace s t → History t
  extend h trace = let open History h in
    rooted deploymentEnvironment deployment deploymentOutcome initial initialized (execution ◅◅ trace)
```

A predicate established at every deployment root and preserved by each
labelled invocation holds at every reachable state
([`history-invariant`](https://github.com/input-output-hk/arc-passport-formal-spec/blob/main/src/Midnight/ContractDSL/LifecycleProperties.agda#L25-L30)).

Finite local histories exclude ledger admission and adoption, infinite runs, and leakage.

Next: [channels and machines](Midnight.Passport.Semantics.html#channels-and-machines).
The [symbolic signing model](Midnight.ContractDSL.SymbolicSigning.html) adds tokens for
the authorization theorems.
