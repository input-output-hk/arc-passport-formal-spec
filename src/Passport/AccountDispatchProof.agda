{-# OPTIONS --safe --without-K #-}

open import Conformance.FullAccountTypes

-- The finite runtime name table determines which typed arms resolution can return.
-- A separate successful dispatch premise shows that validation passed and execute ran.
module Passport.AccountDispatchProof (P : Primitives) where

import Conformance.FullAccount as Model
open import Conformance.FullAccountBody P
open import Conformance.FullAccountGrant P using (unshieldedWithdrawal; shieldedWithdrawal; contractWithdrawal)
open import Data.Bool.Base using (Bool; true; false; not; _∧_; if_then_else_)
open import Data.Bool.ListAction using (all)
open import Data.Bool.Properties using (∧-conicalˡ; ∧-conicalʳ)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using ([]; _∷_)
import Data.List.Membership.DecPropositional as Membership
open import Data.List.Membership.Propositional using (_∈_; _∉_)
open import Data.Maybe.Base using (Maybe; just; nothing; is-just)
open import Data.Maybe.Properties using (just-injective)
open import Data.Product.Base using (Σ; _,_; proj₂)
import Data.String as String
import Passport.Account as Account
open import Passport.AccountLifecycle P using (RuntimeCall; executionContext)
import Passport.AccountOccurrence as Occurrence
open import Relation.Binary.PropositionalEquality
open import Relation.Nullary using (Dec; does; yes; no)
open import Relation.Nullary.Decidable using (toWitnessFalse)

open Model.AccountSemantics P

private
  lookup-all : ∀ (p : Entrypoint → Bool) n es {e} → all (λ entry → p (proj₂ entry)) es ≡ true →
    lookupEntrypoint n es ≡ just e → p e ≡ true
  lookup-all p n [] _ ()
  lookup-all p n ((k , e′) ∷ es) {e} holds found = choose (stringEqual n k) found
    where
    choose : ∀ b → (if b then just e′ else lookupEntrypoint n es) ≡ just e → p e ≡ true
    choose true same = subst (λ x → p x ≡ true) (just-injective same) (∧-conicalˡ (p e′) _ holds)
    choose false rest = lookup-all p n es (∧-conicalʳ (p e′) _ holds) rest

  runtimeArm : (e : Entrypoint) → Maybe (RuntimeEntrypoint e)
  runtimeArm (activation c) = just (activationEntry c)
  runtimeArm (device c op) = just (deviceEntry c op)
  runtimeArm (grant c withdrawUnshielded) = just (grantEntry c withdrawUnshielded unshieldedWithdrawal)
  runtimeArm (grant c withdrawShielded) = just (grantEntry c withdrawShielded shieldedWithdrawal)
  runtimeArm (grant c withdrawToContract) = just (grantEntry c withdrawToContract contractWithdrawal)
  runtimeArm depositPublic = just publicDepositEntry
  runtimeArm depositPrivate = just privateDepositEntry
  runtimeArm submitRecovery = just submissionEntry
  runtimeArm finaliseRecovery = just finalisationEntry
  runtimeArm _ = nothing

  get-arm : ∀ {A : Set} (m : Maybe A) → is-just m ≡ true → A
  get-arm (just x) _ = x
  get-arm nothing ()

  constructor-not-runtime : "constructor" ∉ Model.runtimeNames P
  constructor-not-runtime = toWitnessFalse {a? = Membership._∈?_ String._≟_ "constructor" (Model.runtimeNames P)} _

runtime-entrypoint : (call : RuntimeCall) {e : Entrypoint} →
  resolve (RuntimeCall.request call) ≡ just e → RuntimeEntrypoint e
runtime-entrypoint call {e} = decide (n String.≟ "constructor")
  where
  n = name (RuntimeCall.request call)
  decide : (d : Dec (n ≡ "constructor")) →
    (if does d then just construct else lookupEntrypoint n runtimeEntrypoints) ≡ just e → RuntimeEntrypoint e
  decide (yes same) _ = ⊥-elim
    (constructor-not-runtime (subst (_∈ Model.runtimeNames P) same (RuntimeCall.runtime call)))
  decide (no _) found = get-arm (runtimeArm e)
    (lookup-all (λ arm → is-just (runtimeArm arm)) n runtimeEntrypoints refl found)

private
  then-branch : ∀ b {A : Set} {err x y t es} →
    (if b then x else rejected err) ≡ accepted {A} y t es → x ≡ accepted y t es
  then-branch true execution = execution
  then-branch false ()

  else-branch : ∀ b {A : Set} {err x y t es} →
    (if b then rejected err else x) ≡ accepted {A} y t es → x ≡ accepted y t es
  else-branch false execution = execution
  else-branch true ()

checked-execute : ∀ e ctx xs s {x t es} →
  checked e ctx xs s ≡ accepted x t es → execute e ctx xs s ≡ accepted x t es
checked-execute construct ctx xs s execution = then-branch (Model.validContext ctx)
  (then-branch (Model.validArguments (schema construct) xs) execution)
checked-execute (activation c) ctx xs s execution = then-branch (Model.validState s)
  (then-branch (Model.validContext ctx) (then-branch (Model.validArguments (schema (activation c)) xs) execution))
checked-execute (device c op) ctx xs s execution = then-branch (Model.validState s)
  (else-branch (needsCoin (device c op) ∧ not (Model.valid Model.qualifiedCoinT (heldCoin ctx)))
    (then-branch (Model.validContext ctx) (then-branch (Model.validArguments (schema (device c op)) xs) execution)))
checked-execute (grant c op) ctx xs s execution = then-branch (Model.validState s)
  (else-branch (needsCoin (grant c op) ∧ not (Model.valid Model.qualifiedCoinT (heldCoin ctx)))
    (then-branch (Model.validContext ctx) (then-branch (Model.validArguments (schema (grant c op)) xs) execution)))
checked-execute depositPublic ctx xs s execution = then-branch (Model.validState s)
  (then-branch (Model.validContext ctx) (then-branch (Model.validArguments (schema depositPublic) xs) execution))
checked-execute depositPrivate ctx xs s execution = then-branch (Model.validState s)
  (then-branch (Model.validContext ctx) (then-branch (Model.validArguments (schema depositPrivate) xs) execution))
checked-execute submitRecovery ctx xs s execution = then-branch (Model.validState s)
  (then-branch (Model.validContext ctx) (then-branch (Model.validArguments (schema submitRecovery) xs) execution))
checked-execute finaliseRecovery ctx xs s execution = then-branch (Model.validState s)
  (then-branch (Model.validContext ctx) (then-branch (Model.validArguments (schema finaliseRecovery) xs) execution))

transaction-committed : ∀ s result {x es t} →
  Account.transaction s result ≡ (Account.committed x es , t) → result ≡ accepted x t es
transaction-committed s (rejected _) ()
transaction-committed s (accepted _ _ _) refl = refl

module _ (address : Value) where
  open Occurrence P address using (Dispatched; dispatched)

  dispatches : ∀ env (call : RuntimeCall) {before answer effects after} →
    Account.Transition P (executionContext address env) (RuntimeCall.request call) before
      (Account.committed answer effects) after →
    Σ Entrypoint λ e → Dispatched e env call before answer after effects
  dispatches env call {before} committed = select (transaction-committed before
    (Model.dispatch P (executionContext address env) (RuntimeCall.request call) before) (Account.execution committed))
    where
    select : ∀ {v t es} → Model.dispatch P (executionContext address env) (RuntimeCall.request call) before ≡
      accepted v t es → Σ Entrypoint λ e → Dispatched e env call before v t es
    select ok with resolve (RuntimeCall.request call) in found
    select () | nothing
    select ok | just e = e , dispatched found
      (checked-execute e (executionContext address env) (arguments (RuntimeCall.request call)) before ok)

  execution-at : ∀ env (call : RuntimeCall) {e before v es after} →
    Account.Transition P (executionContext address env) (RuntimeCall.request call) before (Account.committed v es) after →
    resolve (RuntimeCall.request call) ≡ just e →
    execute e (executionContext address env) (arguments (RuntimeCall.request call)) before ≡ accepted v after es
  execution-at env call committed named with dispatches env call committed
  ... | e , dispatched found ok with just-injective (trans (sym found) named)
  ...   | refl = ok
