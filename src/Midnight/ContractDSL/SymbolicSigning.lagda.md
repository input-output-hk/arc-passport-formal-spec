# Symbolic signing

A token records knowledge of a signature for a key and message without the
signature bytes. Signing starts empty; initial key control (`Ownership`) is
independent of live contract authority.

```agda
{-# OPTIONS --safe --without-K #-}

module Midnight.ContractDSL.SymbolicSigning where

open import Data.List.Base using (List; _∷_; [])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Product.Base using (_×_; _,_)
open import Data.Sum.Base using (_⊎_)
open import Level
open import Relation.Binary.Construct.Closure.ReflexiveTransitive
open import Relation.Binary.PropositionalEquality

data Ownership : Set where
  honest attacker : Ownership

record Interface (ℓ : Level) : Set (suc ℓ) where
  field Key Request Message : Set ℓ
        ownership : Key → Ownership
        encode : Key → Request → Message

module Model {ℓ} (S : Interface ℓ) where
  open Interface S

  record Token : Set ℓ where
    constructor signature
    field key : Key
          message : Message

  record State : Set ℓ where
    constructor state
    field compromised : List Key
          approvals : List (Key × Request)
          signatures : List Token

  open State

  initial : State
  initial = state [] [] []
```

## Signing events

`Available` requires membership in the signature list; constructing a token
does not make it available. Honest approvals are trusted inputs, with no check
of the actor, wallet UI, consent or authenticator ceremony. Honest keys can
sign approved requests even after compromise; attacker-owned or compromised
keys can sign any message. Compromise is permanent and tokens persist,
allowing replay, reordering and delay.

```agda
  data Event : Set ℓ where
    approve honestSign : Key → Request → Event
    attackerSign : Key → Message → Event
    compromise : Key → Event

  Controlled : State → Key → Set ℓ
  Controlled s k = ownership k ≡ attacker ⊎ k ∈ compromised s

  Approved : State → Key → Request → Set ℓ
  Approved s k r = (k , r) ∈ approvals s

  Available : State → Token → Set ℓ
  Available s τ = τ ∈ signatures s

  data Permitted (s : State) : Event → Set ℓ where
    honestApproval : ∀ {k r} → ownership k ≡ honest → Permitted s (approve k r)
    approvedSigning : ∀ {k r} → ownership k ≡ honest → Approved s k r → Permitted s (honestSign k r)
    controlledSigning : ∀ {k m} → Controlled s k → Permitted s (attackerSign k m)
    anyCompromise : ∀ {k} → Permitted s (compromise k)

  apply : Event → State → State
  apply (approve k r) s = record s { approvals = (k , r) ∷ approvals s }
  apply (honestSign k r) s = record s { signatures = signature k (encode k r) ∷ signatures s }
  apply (attackerSign k m) s = record s { signatures = signature k m ∷ signatures s }
  apply (compromise k) s = record s { compromised = k ∷ compromised s }
```

## Tracing a token to a request

`HonestlyIssued` identifies an approved request actually signed in the trace.
`encode` can map different requests to the same message, so a later caller
may mean a different request.

```agda
  record Transition (before after : State) : Set ℓ where
    constructor transition
    field event : Event
          permitted : Permitted before event
          executed : apply event before ≡ after

  Trace : State → State → Set ℓ
  Trace = Star Transition

  data Occurs (e : Event) (before : State) : ∀ {s t} → Trace s t → Set ℓ where
    now : ∀ {m t} (permitted : Permitted before e) (executed : apply e before ≡ m)
      (rest : Trace m t) → Occurs e before (transition e permitted executed ◅ rest)
    later : ∀ {s m t} (x : Transition s m) {rest : Trace m t} →
      Occurs e before rest → Occurs e before (x ◅ rest)

  record HonestlyIssued {s t} (trace : Trace s t) (τ : Token) : Set ℓ where
    constructor issued
    field request : Request
          before : State
          honestKey : ownership (Token.key τ) ≡ honest
          approved : Approved before (Token.key τ) request
          encodes : encode (Token.key τ) request ≡ Token.message τ
          occurs : Occurs (honestSign (Token.key τ) request) before trace
```

From an empty start, the
[provenance theorem](https://github.com/input-output-hk/arc-passport-formal-spec/blob/main/src/Midnight/ContractDSL/SymbolicSigningProperties.agda#L46)
shows that each available token has a currently attacker-controlled key or
was honestly issued. It does not concern key material, curves or cryptographic
unforgeability.

Continue with [joint histories](https://github.com/input-output-hk/arc-passport-formal-spec/blob/main/src/Midnight/ContractDSL/AdversarialLifecycle.lagda.md)
to interleave signing with calls.
