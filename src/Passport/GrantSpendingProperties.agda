{-# OPTIONS --safe --without-K #-}

open import Conformance.FullAccountTypes

-- In a deployment-rooted local history, HistoryAgreement compares each accepted
-- grant spend's (salt, spentPrev) with its matching issuance's (salt, historical total).
-- If those openings give the same commitment, both components must agree. The
-- premise concerns only those pairs and assumes neither global SHA-256 binding
-- nor the historical invariant. This accounting does not cover ledger adoption.
--
-- historyBook records every accepted grant amount under the most recent
-- actual issuance at that id. Reissue archives the old episode, revoke-all
-- archives the current map, and refusals do not change the book. Revocation
-- and recovery preserve its accounting. Issuance retains stored id, epoch,
-- generation and issuedAt.
module Passport.GrantSpendingProperties (P : Primitives) (address : Value) where

open import Data.List.Base using (_++_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Nat.Base using (_≤_)
open import Passport.GrantSpending P
open Histories address
import Passport.GrantSpendingProof P as Proof

whole-history-spend-cap : ∀ {s} (history : Runs.History s) → HistoryAgreement history →
  ∀ ep → ep ∈ (Book.current (historyBook history) ++ Book.completed (historyBook history)) →
  total ep ≤ Episode.capValue ep
whole-history-spend-cap = Proof.Rooted.rooted-episode-cap address

-- At every retained map entry, the stored commitment opens to the sum of
-- accepted amounts for that issuance and the nonce counts those spends.
whole-history-stored-openings : ∀ {s} (history : Runs.History s) → HistoryAgreement history →
  Accounted (historyBook history) s
whole-history-stored-openings = Proof.Rooted.rooted-accounted address
