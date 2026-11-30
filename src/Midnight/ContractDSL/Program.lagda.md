# Writing and running programs

```agda
{-# OPTIONS --safe --without-K #-}

open import Midnight.ContractDSL.Ledger

module Midnight.ContractDSL.Program (L : Semantics) (Assertion : Set) where

open import Data.Bool
open import Data.List
open import Data.Maybe hiding (_>>=_)
open import Data.Nat
open import Data.Product
open import Data.Sum
open import Data.Unit
open import Relation.Binary.PropositionalEquality
open import Function

open Semantics L
open Execution L

private variable A B : Set
                 k : Kind

data Error : Set where
  operationError : Failure k → Error
  assertionError : Assertion → Error

data Condition : Set where
  timeAtLeast timeAtMost : ℕ → Condition

holds : Condition → ℕ → Bool
holds (timeAtLeast t) now = t ≤ᵇ now
holds (timeAtMost t)  now = now ≤ᵇ t
```

<a name="program-effects"></a>

## Effects and their results

Use `>>=` when the next program needs the previous result, and `>>`
when it doesn't.

```agda
data ResultCode : Set where
  ledgerResult : Kind → ResultCode
  unitResult   : ResultCode

private variable c : ResultCode

ResultValue : ResultCode → Set
ResultValue (ledgerResult k) = Res k
ResultValue unitResult       = ⊤

data Effect : ResultCode → Set where
  ledger  : Op k → Effect (ledgerResult k)
  require : Bool → Assertion → Effect unitResult
  publish : ℕ → Effect unitResult
  atChain : Condition → Effect unitResult

data Program (A : Set) : Set where
  pure : A → Program A
  step : Effect c → (ResultValue c → Program A) → Program A

infixl 1 _>>=_ _>>_
_>>=_ : Program A → (A → Program B) → Program B
pure a >>= f = f a
step e k >>= f = step e (λ x → k x >>= f)

_>>_ : Program A → Program B → Program B
p >> q = p >>= λ _ → q

perform : Effect c → Program (ResultValue c)
perform e = step e pure

assert : Bool → Assertion → Program ⊤
assert b err = perform (require b err)
```

<a name="evaluating-programs"></a>

## Evaluating a program

`eval` runs on a working state, so later reads see earlier writes.
Only successful runs keep a journal. Assertions are checked during
evaluation; time conditions are recorded for replay.

```agda
data Event : Set where
  operated  : Op k → Res k → Event
  published : ℕ → Event
  required  : Condition → Event

Journal = List Event

record Finished (A : Set) : Set where
  constructor finished
  field result  : A
        working : State
        journal : Journal
open Finished public

Outcome : Set → Set
Outcome A = Error ⊎ Finished A

prefix : Event → Outcome A → Outcome A
prefix e (inj₁ err) = inj₁ err
prefix e (inj₂ (finished a s j)) = inj₂ (finished a s (e ∷ j))

eval : Program A → State → Outcome A
eval (pure a) s = inj₂ (finished a s [])
eval (step (ledger o) k) s with prepare o s
... | inj₁ err = inj₁ (operationError err)
... | inj₂ (x , t) = prefix (operated o x) (eval (k x) t)
eval (step (require false err) k) s = inj₁ (assertionError err)
eval (step (require true err) k) s = eval (k tt) s
eval (step (publish v) k) s = prefix (published v) (eval (k tt) s)
eval (step (atChain c) k) s = prefix (required c) (eval (k tt) s)
```

<a name="replaying-journals"></a>

## Replaying a journal

`replay` uses only the journal. It checks recorded operations against
the current state and time conditions against the submission slot.
Publications do not change the state.

```agda
replay : ℕ → Journal → State → Maybe State
replay slot [] s = just s
replay slot (operated o x ∷ j) s with apply o x s
... | nothing = nothing
... | just t  = replay slot j t
replay slot (published v ∷ j) s = replay slot j s
replay slot (required  c ∷ j) s with holds c slot
... | false = nothing
... | true  = replay slot j s

Eligible : ℕ → Journal → Set
Eligible now [] = ⊤
Eligible now (operated o x ∷ j) = Eligible now j
Eligible now (published  v ∷ j) = Eligible now j
Eligible now (required   c ∷ j) = holds c now ≡ true × Eligible now j
```

Next: [Building and admitting a transaction](Midnight.ContractDSL.Contract.html).

## Sequencing lemma

When both parts of a bind succeed, `eval-bind` joins their journals in execution order.

```agda
prefixJournal : Journal → Outcome A → Outcome A
prefixJournal js (inj₁ err) = inj₁ err
prefixJournal js (inj₂ (finished a s es)) = inj₂ (finished a s (js ++ es))

finishBind : Outcome A → (A → State → Outcome B) → Outcome B
finishBind (inj₁ e) f = inj₁ e
finishBind (inj₂ (finished a s j)) f = prefixJournal j (f a s)

prefix-bind : (e : Event) (r : Outcome A) (f : A → State → Outcome B) →
  finishBind (prefix e r) f ≡ prefix e (finishBind r f)
prefix-bind e (inj₁ err) f = refl
prefix-bind e (inj₂ (finished a s j)) f with f a s
... | inj₁ err = refl
... | inj₂ r = refl

eval-bind : (p : Program A) (f : A → Program B) (s : State) →
  eval (p >>= f) s ≡ finishBind (eval p s) (eval ∘ f)
eval-bind (pure a) f s with eval (f a) s
... | inj₁ err = refl
... | inj₂ r = refl
eval-bind (step (ledger o) k) f s with prepare o s
... | inj₁ err = refl
... | inj₂ (x , t) = trans (cong (prefix (operated o x)) (eval-bind (k x) f t))
  (sym (prefix-bind (operated o x) (eval (k x) t) (λ a → eval (f a))))
eval-bind (step (require false err) k) f s = refl
eval-bind (step (require true err) k) f s = eval-bind (k tt) f s
eval-bind (step (publish v) k) f s = trans (cong (prefix (published v)) (eval-bind (k tt) f s))
  (sym (prefix-bind (published v) (eval (k tt) s) (λ a → eval (f a))))
eval-bind (step (atChain c) k) f s = trans (cong (prefix (required c)) (eval-bind (k tt) f s))
  (sym (prefix-bind (required c) (eval (k tt) s) (λ a → eval (f a))))
```
