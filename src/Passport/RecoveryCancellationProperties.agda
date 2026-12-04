{-# OPTIONS --safe --without-K #-}

open import Conformance.FullAccountTypes

-- A ready device can veto a pending recovery locally, with no deadline test:
-- the named Jubjub, K256 or P256 call commits and clears all four pending cells.
-- Ready lists the ledger, counter and primitive checks. Signed says the supplied
-- signature or assertion verifies. Producing it and securing inclusion are outside this result.
module Passport.RecoveryCancellationProperties (P : Primitives) where

open import Data.Product.Base using (∃; _×_)

import Passport.Account as Account
open import Passport.RecoveryCancellation P
import Passport.RecoveryCancellationProof P as Proof

ready-device-cancels : ∀ c ctx xs {s} (r : Ready c ctx xs s) → Signed c xs (Ready.digest r) →
  ∃ λ t → ∃ λ es → Account.Transition P ctx (request c xs) s (Account.committed unit es) t × Cleared t (Ready.clearedKey r)
ready-device-cancels = Proof.ready-device-cancels
