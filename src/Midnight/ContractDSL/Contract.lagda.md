<a name="building-and-admitting-a-transaction"></a>

# Building and admitting a transaction

A transaction certifies that running the given entrypoint and input at
its target on the build view produced the recorded execution. `build`
targets the contract's own address; the slot is supplied at submission.

```agda
{-# OPTIONS --safe --without-K #-}

open import Midnight.ContractDSL.Ledger

module Midnight.ContractDSL.Contract (L : Semantics) (Assertion : Set) where

open import Data.Maybe
open import Data.Nat
open import Data.Product
open import Data.Sum
open import Relation.Binary.PropositionalEquality
open import Relation.Nullary
open import Function

open Semantics L
open import Midnight.ContractDSL.Program L Assertion

record Contract : Set₁ where
  field self : ℕ
        EntryPoint : Set
        Input Result : EntryPoint → Set
        body : (self : ℕ) (n : EntryPoint) → Input n → Program (Result n)

  record Transaction : Set where
    field target : ℕ
          entry : EntryPoint
          input : Input entry
          view : State
          execution : Finished (Result entry)
          certified : eval (body target entry input) view ≡ inj₂ execution
  open Transaction

  record Submission : Set where
    constructor submit
    field now         : ℕ
          transaction : Transaction

  build : (n : EntryPoint) → Input n → State → Error ⊎ Transaction
  build n a s with eval (body self n a) s in evaluated
  ... | inj₁ err = inj₁ err
  ... | inj₂ run = inj₂ record
    { target = self ; entry = n ; input = a ; view = s ; execution = run ; certified = evaluated }
```

<a name="admitting-a-submission"></a>

## Admitting a submission

`admit` rejects a wrong target or a failed replay at the submission
slot, leaving the state unchanged. `Admissions` allows any submission
order, slots and build views at a single contract instance.

```agda
  data Verdict : Set where
    accepted rejected : Verdict

  admit : State → Submission → State × Verdict
  admit s q = let open Submission q in
    case target transaction ≟ self of λ where
      (no _)  → s , rejected
      (yes _) → case replay now (journal (execution transaction)) s of λ where
        nothing  → s , rejected
        (just t) → t , accepted

  data Admissions : State → State → Set where
    done : ∀ {s} → Admissions s s
    next : ∀ {s u t} (q : Submission) (v : Verdict) →
      admit s q ≡ (u , v) → Admissions u t → Admissions s t
```

Next: [deployment and call histories](Midnight.ContractDSL.Lifecycle.html).
For a worked example of replay, see [Alice's transfer](Midnight.ContractDSL.Balance.html#worked-evaluation).
