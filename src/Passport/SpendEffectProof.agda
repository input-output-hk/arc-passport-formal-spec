{-# OPTIONS --safe --without-K #-}

open import Conformance.FullAccountTypes
import Conformance.FullAccountSignatureBinding as SignatureBinding
open import Midnight.ContractDSL.SymbolicSigning using (Ownership)

module Passport.SpendEffectProof (P : Primitives) (address : Value)
  (ownership : SignatureBinding.Key P → Ownership) where

open import Conformance.FullAccountBody P
import Conformance.FullAccountDeviceSecurity P as Device
open import Conformance.FullAccountExecution using (module Run)
open import Conformance.FullAccountGrant P
open import Conformance.FullAccountLayouts using (module CoinFields)
open import Data.Bool.Base using (T)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using ([]; _∷_)
open import Data.List.Relation.Unary.Any using (Any; here; there)
open import Data.Maybe.Base using (just)
open import Data.Nat.Base using (_+_)
open import Data.Nat.Properties using (+-comm; ≡ᵇ⇒≡; ≤ᵇ⇒≤; m∸n+n≡m)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (tt)
import Passport.AccountDispatchProof P as Dispatch
import Passport.AccountSecurity P address ownership as Security
import Passport.AccountSecurityProof P address ownership as SecurityProof
open import Passport.AccountOccurrence P address
open import Passport.SpendEffect
open import Passport.SpendEffectDispatch P
open import Passport.SpendEffectEvidence P address ownership
open import Passport.SpendEffectQuiet P using (inspect)
open import Passport.TransactionSafety P address ownership using (WithdrawalCall; withdrawalEntry)
open import Relation.Binary.PropositionalEquality hiding (inspect)
open import Relation.Nullary using (¬_)

open JournalShape P

shielded-value-conserved : ∀ {ctx isUser recipient amount input es}
  (payment : ShieldedPayment ctx isUser recipient amount input es) →
  number (CoinFields.value (ShieldedPayment.paymentCoin payment)) +
    declaredChangeValue (ShieldedPayment.change payment) ≡ number (CoinFields.value input)
shielded-value-conserved {amount = amount} {input} payment =
  trans (cong (amount +_) (declared-change-amount change))
    (trans (+-comm amount (changeAmount input amount))
      (m∸n+n≡m (≤ᵇ⇒≤ amount (number (CoinFields.value input)) (subst T (sym funded) tt))))
  where
  open ShieldedPayment payment

  declared-change-amount : ∀ {ctx input amount es} (declared : Change ctx input amount es) →
    declaredChangeValue declared ≡ changeAmount input amount
  declared-change-amount {input = input} {amount} (noChange zero) =
    sym (≡ᵇ⇒≡ (changeAmount input amount) 0 (subst T (sym zero) tt))
  declared-change-amount (createdChange _ _ _) = refl

local-journal : ∀ {s t} (event : CommittedOccurrence s t) → LocalJournal event
local-journal event with Dispatch.dispatches address (CommittedOccurrence.environment event)
  (CommittedOccurrence.call event) (CommittedOccurrence.executed event)
... | e , d = e , Dispatched.resolved d , inspect (execute-journal e ctx xs) (Dispatched.executed d)
  where
  open CommittedOccurrence event
  ctx = occurrenceContext event
  xs = occurrenceArguments event

private
  quiet-debit : ∀ {ctx es} → ReceiptJournal ctx es → Any Debit es → ⊥
  quiet-debit noMovement ()
  quiet-debit publicDeposit (here ())
  quiet-debit publicDeposit (there ())
  quiet-debit privateDeposit (here ())
  quiet-debit privateDeposit (there (here ()))
  quiet-debit privateDeposit (there (there ()))

  quiet-foreign : ∀ {ctx es} → ReceiptJournal ctx es → Any (ForeignCreation ctx) es → ⊥
  quiet-foreign noMovement ()
  quiet-foreign publicDeposit (here ())
  quiet-foreign publicDeposit (there ())
  quiet-foreign privateDeposit (here (foreign different)) = different refl
  quiet-foreign privateDeposit (there (here ()))
  quiet-foreign privateDeposit (there (there ()))

  operation-case : ∀ op {ctx xs coin es} → operationJournal op ctx xs coin es →
    (Withdrawal op × Any Debit es) ⊎ ReceiptJournal ctx es
  operation-case withdrawUnshielded refl = inj₁ (unshieldedWithdrawal , here sentPublic)
  operation-case withdrawShielded proof rewrite ShieldedPayment.ordered proof = inj₁ (shieldedWithdrawal , here consumedShielded)
  operation-case withdrawToContract proof rewrite ShieldedPayment.ordered proof = inj₁ (contractWithdrawal , here consumedShielded)
  operation-case appendInbox refl = inj₂ noMovement
  operation-case rotateEncKey refl = inj₂ noMovement
  operation-case addDevice refl = inj₂ noMovement
  operation-case removeDevice refl = inj₂ noMovement
  operation-case issueGrant refl = inj₂ noMovement
  operation-case revokeGrant refl = inj₂ noMovement
  operation-case revokeAllGrants refl = inj₂ noMovement
  operation-case publishRecovery refl = inj₂ noMovement
  operation-case cancelRecovery refl = inj₂ noMovement

  entry-case : ∀ e {ctx xs es} → entryJournal e ctx xs es →
    (withdrawalEntry (just e) × Any Debit es) ⊎ ReceiptJournal ctx es
  entry-case Runtime.construct refl = inj₂ noMovement
  entry-case (Runtime.activation _) refl = inj₂ noMovement
  entry-case (Runtime.device _ op) {ctx} {xs} {es} =
    operation-case op {ctx} {Runtime.deviceArguments op xs} {grantCoin op ctx} {es}
  entry-case (Runtime.grant _ op) {ctx} {xs} {es} =
    operation-case op {ctx} {Runtime.grantArguments xs} {grantCoin op ctx} {es}
  entry-case Runtime.depositPublic refl = inj₂ publicDeposit
  entry-case Runtime.depositPrivate (_ , refl) = inj₂ privateDeposit
  entry-case Runtime.submitRecovery refl = inj₂ noMovement
  entry-case Runtime.finaliseRecovery refl = inj₂ noMovement

  accepted-answer : ∀ {A x y s t es fs} → accepted {A} x s es ≡ accepted y t fs → x ≡ y
  accepted-answer refl = refl

  device-operands : ∀ {c op ctx xs s v t} (w : Withdrawal op) (d : Device.DeviceCall c op ctx xs s v t) →
    Device.DeviceCall.atoms d ≡ deviceSpendAtoms w (Runtime.deviceArguments op xs) (grantCoin op ctx)
  device-operands unshieldedWithdrawal d = sym (accepted-answer (Run.execution (Device.DeviceCall.encoded d)))
  device-operands shieldedWithdrawal d = sym (accepted-answer (Run.execution (Device.DeviceCall.encoded d)))
  device-operands contractWithdrawal d = sym (accepted-answer (Run.execution (Device.DeviceCall.encoded d)))

  grant-operands : ∀ {op} (w : Withdrawal op) xs coin ga →
    grantChallengeArgs op xs coin ga ≡ grantSpendAtoms w xs coin ga
  grant-operands unshieldedWithdrawal xs coin ga = refl
  grant-operands shieldedWithdrawal xs coin ga = refl
  grant-operands contractWithdrawal xs coin ga = refl

receipt-or-outgoing : ∀ {s t} (event : CommittedOccurrence s t) →
  Outgoing event ⊎ ReceiptJournal (occurrenceContext event) (journal event)
receipt-or-outgoing event with local-journal event
... | e , _ , exact with entry-case e {occurrenceContext event} {occurrenceArguments event} {journal event} exact
...   | inj₁ (_ , debit) = inj₁ debit
...   | inj₂ receipt = inj₂ receipt

foreign-creation-implies-outgoing : ∀ {s t} {event : CommittedOccurrence s t} →
  Any (ForeignCreation (occurrenceContext event)) (journal event) → Outgoing event
foreign-creation-implies-outgoing {event = event} foreignCreation with receipt-or-outgoing event
... | inj₁ outgoing = outgoing
... | inj₂ receipt = ⊥-elim (quiet-foreign receipt foreignCreation)

outgoing-withdrawal : ∀ {s t} {event : CommittedOccurrence s t} → Outgoing event → WithdrawalCall event
outgoing-withdrawal {event = event} outgoing with local-journal event
... | e , resolved , exact
  with entry-case e {occurrenceContext event} {occurrenceArguments event} {journal event} exact
...   | inj₁ (withdrawal , _) = subst withdrawalEntry (sym resolved) withdrawal
...   | inj₂ receipt = ⊥-elim (quiet-debit receipt outgoing)

outgoing-coverage : ∀ {s t} {event : CommittedOccurrence s t} → Outgoing event → OutgoingCoverage event
outgoing-coverage {s} {t} {event} outgoing with SecurityProof.accepted-call (CommittedOccurrence.environment event)
  (CommittedOccurrence.call event) (CommittedOccurrence.executed event)
... | requests , acceptedCall , signed = classify acceptedCall signed
  where
  open CommittedOccurrence event
  ctx = occurrenceContext event
  xs = occurrenceArguments event

  exact : ∀ {e} → Dispatched e environment call s answer t effects → entryJournal e ctx xs (journal event)
  exact {e} d = inspect (execute-journal e ctx xs) (Dispatched.executed d)

  withdrawal = outgoing-withdrawal {event = event} outgoing

  selected : ∀ {e} → Dispatched e environment call s answer t effects → withdrawalEntry (just e)
  selected d = subst withdrawalEntry (Dispatched.resolved d) withdrawal

  classify : ∀ {rs} → Security.AcceptedCall environment call s answer t effects rs →
    Security.signedRequests s environment call ≡ rs → OutgoingCoverage event
  classify (Security.activated c d _) _ = ⊥-elim (selected d)
  classify (Security.deviceAuthorised c op d dev checked encodes) signed = record
    { withdrawal = withdrawal
    ; request = Security.calledRequest dev
    ; actualRequest = signed
    ; signedMovement = deviceMovement w (Dispatched.resolved d) dev checked encodes (device-operands w dev) (exact d) }
    where w = selected d
  classify (Security.grantAuthorised c op d w final checked encodes) signed = record
    { withdrawal = withdrawal
    ; request = _
    ; actualRequest = signed
    ; signedMovement = grantMovement w (Dispatched.resolved d) final checked encodes
        (grant-operands w (Runtime.grantArguments xs) (grantCoin op ctx) (Runtime.parseGrantAuth c op xs)) (exact d) }
  classify (Security.depositedUnshielded d) _ = ⊥-elim (selected d)
  classify (Security.depositedShielded d) _ = ⊥-elim (selected d)
  classify (Security.recoverySubmitted d _ _ _ _) _ = ⊥-elim (selected d)
  classify (Security.recoveryFinalised d _) _ = ⊥-elim (selected d)

foreign-creation-coverage : ∀ {s t} {event : CommittedOccurrence s t} →
  Any (ForeignCreation (occurrenceContext event)) (journal event) → OutgoingCoverage event
foreign-creation-coverage {event = event} observed =
  outgoing-coverage {event = event} (foreign-creation-implies-outgoing {event = event} observed)

shielded-deposit-not-withdrawal : ∀ {s t} {event : CommittedOccurrence s t} →
  Resolved event Runtime.depositPrivate →
  entryJournal Runtime.depositPrivate (occurrenceContext event) (occurrenceArguments event) (journal event) ×
  ¬ WithdrawalCall event
shielded-deposit-not-withdrawal {event = event} resolved =
  inspect (execute-journal Runtime.depositPrivate (occurrenceContext event) (occurrenceArguments event))
    (Dispatch.execution-at address environment call executed resolved) ,
  subst withdrawalEntry resolved
  where open CommittedOccurrence event
