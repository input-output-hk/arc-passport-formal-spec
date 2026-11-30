{-# OPTIONS --safe --without-K #-}

open import Conformance.FullAccountTypes

-- The result records in GrantEffects describe the full grants-map update for
-- a successful evaluator run. They establish neither raw-call validation nor
-- history invariants. execute-effect covers the public runtime entrypoints;
-- construction and internal grant bodies are outside its scope. Recovery
-- finalisation leaves the map in place and advances the epoch, making grants
-- from the old epoch no longer live.
module Passport.GrantEffectsProperties (P : Primitives) where

import Conformance.FullAccount as Model
open Model.AccountSemantics P using (RuntimeEntrypoint)
open import Conformance.FullAccountBody P
open import Conformance.FullAccountExecution
open import Conformance.FullAccountGrant P
open import Conformance.FullAccountGrantSecurity P
open import Passport.GrantEffects P
import Passport.GrantEffectsProof P as Proof

issue-result : ∀ xs {s v t} → Run (issue xs) s v t → IssueResult xs s t
issue-result = Proof.issue-result

revoke-result : ∀ id {s v t} → Run (revoke id) s v t → RevokeResult id s t
revoke-result = Proof.revoke-result

spend-mutation : ∀ c op ctx ga xs → Withdrawal op → ∀ {s v t} →
  Run (grantCall c op ctx ga xs) s v t → SpendMutation c op ctx ga xs s t
spend-mutation = Proof.spend-mutation

execute-effect : ∀ {e} → RuntimeEntrypoint e → ∀ ctx xs {s v t} →
  Run (Model.AccountSemantics.execute P e ctx xs) s v t → GrantEffect s t
execute-effect = Proof.execute-effect
