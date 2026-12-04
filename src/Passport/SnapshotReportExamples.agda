{-# OPTIONS --safe --without-K #-}

module Passport.SnapshotReportExamples where

open import Data.List.Base using ([]; _∷_)
open import Data.List.Relation.Unary.All using ([]; _∷_)
open import Data.Nat using (ℕ; _≟_; _<_; _≤_; _<?_)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary.Decidable using (toWitness)

open import Passport.FinalizedLedgerExamples using (initial; Authorized; authorized?; payment)
import Passport.SnapshotReport as SnapshotReport
import Passport.SnapshotReportProperties as Properties

module S = SnapshotReport ℕ ℕ ℕ _≟_ _≟_ _≟_
module P = Properties ℕ ℕ ℕ _≟_ _≟_ _≟_
open S.L
open S.L.Execution Authorized authorized?
open S.Execution Authorized authorized?
open P.Execution Authorized authorized?

mixed : Transaction
mixed = transaction 12
  (transfer 0 1 0 3 ∷ transfer 1 0 0 1 ∷ transfer 1 0 0 1 ∷ []) (fee 0 0 1)

thenState nowState : State
thenState = resultState (finalize initial mixed)
nowState = resultState (finalize thenState payment)

history : Finalized initial nowState
history = step mixed (step payment done)

older : Snapshot history
older = after-step at-opening

completeView partialView : Observation (snapshotMovements older)
completeView = seen (seen (unseen (unseen (seen (unseen (seen end))))))
partialView = seen (seen (unseen (unseen (seen (unseen (unseen end))))))

oldComplete oldPartial missingFee noCertificate : Report history
oldComplete = referenceReport older 0 0 completeView
oldPartial = report older 0 0 partialView (debits-certified (tt ∷ tt ∷ tt ∷ tt ∷ []))
missingFee = referenceReport older 0 0 (unseen (seen (unseen (unseen (seen (unseen (seen end)))))))
noCertificate = report older 0 0 completeView uncertified

-- The two equal incoming occurrences each add one to the nonzero opening.
complete-counts-both : disclosure oldComplete ≡ complete 8
complete-counts-both = refl

partial-counts-one : disclosure oldPartial ≡ lower-bound 7
partial-counts-one = refl

partial-reference-agrees : disclosure (referenceReport older 0 0 partialView) ≡ lower-bound 7
partial-reference-agrees = refl

fee-required-even-with-both-credits : disclosure missingFee ≡ unknown
fee-required-even-with-both-credits = refl

no-certificate-even-with-every-relevant-movement : disclosure noCertificate ≡ unknown
no-certificate-even-with-every-relevant-movement = refl

historical-report-still-exact : 8 ≡ balance (snapshotState older) 0 0
historical-report-still-exact = complete-exact oldComplete complete-counts-both

historical-report-can-exceed-tip : balance nowState 0 0 < 8
historical-report-can-exceed-tip = toWitness {a? = balance nowState 0 0 <? 8} tt

positive-partial-is-a-bound : 7 ≤ balance (snapshotState older) 0 0
positive-partial-is-a-bound = partial-lower-bound oldPartial partial-counts-one
