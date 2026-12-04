{-# OPTIONS --safe --without-K #-}

module Passport.HoldingsFrameProof where

import Conformance.FullAccount as Model
import Conformance.FullAccountTypes as Native
open import Data.Bool.Base using (if_then_else_)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe.Base using (just)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _<_; z≤n; s≤s)
import Data.Nat.Properties as ℕ
open import Data.Product.Base using (Σ; _×_; _,_)
import Passport.Account as Account
import Passport.AccountDispatchProof as DispatchProof
import Passport.AccountLifecycle as Lifecycle
import Passport.HoldingsFrame as Frame
import Passport.MovementAccountingProof as MovementProof
import Passport.SpendEffect as Spend
import Passport.SpendEffectDispatch as SpendDispatch
import Passport.SpendEffectQuiet as SpendQuiet
import Passport.UnshieldedAccounting as Public
import Passport.UnshieldedAccountingProof as PublicProof
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (ε; _◅_)
open import Relation.Binary.Definitions using (DecidableEquality)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; cong; cong₂; sym; subst; trans; module ≡-Reasoning)
open import Relation.Nullary.Decidable using (Dec; yes; no)

module Local (P : Native.Primitives) where
  open Native
  open Frame.Local P hiding (module Traces)
  open Lifecycle P
  open Model.AccountSemantics P using (resolve; checked)
  open Public using (balanceMap; idle)
  open Public.Semantics P using (action; dispatchedAction)
  open Spend.JournalShape P using (entryJournal)
  module D = DispatchProof P
  module U = PublicProof P
  module S = SpendQuiet P

  private
    idle-entry : ∀ {e} → AdministrativeEntry e → ∀ xs → action e xs ≡ idle
    idle-entry activate xs = refl
    idle-entry (device-admin append-inbox) xs = refl
    idle-entry (device-admin rotate-encryption-key) xs = refl
    idle-entry (device-admin add-device) xs = refl
    idle-entry (device-admin remove-device) xs = refl
    idle-entry (device-admin issue-grant) xs = refl
    idle-entry (device-admin revoke-grant) xs = refl
    idle-entry (device-admin revoke-all-grants) xs = refl
    idle-entry (device-admin publish-recovery) xs = refl
    idle-entry (device-admin cancel-recovery) xs = refl
    idle-entry submit-recovery xs = refl
    idle-entry finalise-recovery xs = refl

    empty-journal : ∀ {e ctx xs journal} → AdministrativeEntry e → entryJournal e ctx xs journal → journal ≡ []
    empty-journal activate exact = exact
    empty-journal (device-admin append-inbox) exact = exact
    empty-journal (device-admin rotate-encryption-key) exact = exact
    empty-journal (device-admin add-device) exact = exact
    empty-journal (device-admin remove-device) exact = exact
    empty-journal (device-admin issue-grant) exact = exact
    empty-journal (device-admin revoke-grant) exact = exact
    empty-journal (device-admin revoke-all-grants) exact = exact
    empty-journal (device-admin publish-recovery) exact = exact
    empty-journal (device-admin cancel-recovery) exact = exact
    empty-journal submit-recovery exact = exact
    empty-journal finalise-recovery exact = exact

    dispatch-at : ∀ ctx call s {e} → resolve call ≡ just e →
      Model.dispatch P ctx call s ≡ checked e ctx (arguments call) s
    dispatch-at ctx call s found rewrite found = refl

    idle-at : ∀ call {e} → resolve call ≡ just e → AdministrativeEntry e → dispatchedAction call ≡ idle
    idle-at call found admin rewrite found = idle-entry admin (arguments call)

  refused-frame : ∀ ctx call {s t error} →
    Account.Transition P ctx call s (Account.reverted error) t →
    observationMovements (Account.reverted error) ≡ [] × balanceMap t ≡ balanceMap s
  refused-frame ctx call {s} execution = refl , cong balanceMap (U.refused-preserves ctx call s execution)

  administrative-step : ∀ ctx (call : RuntimeCall) {s t o} → AdministrativeCall call →
    Account.Transition P ctx (RuntimeCall.request call) s o t →
    observationMovements o ≡ [] × balanceMap t ≡ balanceMap s
  administrative-step ctx call {o = Account.reverted _} _ = refused-frame ctx (RuntimeCall.request call)
  administrative-step ctx call {s} {o = Account.committed answer effects} (e , resolved , admin) execution =
    empty-journal {ctx = ctx} {xs = arguments raw} admin exact ,
    Public.Accounting.updated (subst (λ act → Public.Accounting act s effects _) (idle-at raw resolved admin)
      (U.dispatch-accounting ctx call dispatched))
    where
    raw = RuntimeCall.request call
    dispatched = D.transaction-committed s (Model.dispatch P ctx raw s) (Account.execution execution)
    exact = S.Tracks.inspect (SpendDispatch.execute-journal P e ctx (arguments raw))
      (D.checked-execute e ctx (arguments raw) s (trans (sym (dispatch-at ctx raw s resolved)) dispatched))

  module Traces (address : Value) where
    open Frame.Local.Traces P address

    administrative-trace : ∀ {s t} (trace : Runs.Trace s t) → AdministrativeRun trace →
      traceMovements trace ≡ [] × balanceMap t ≡ balanceMap s
    administrative-trace ε _ = refl , refl
    administrative-trace (Runs.event env call (Account.committed answer effects) execution ◅ rest) (admin , allowed)
      with administrative-step (executionContext address env) call admin execution | administrative-trace rest allowed
    ... | head , first | tail , last = cong₂ _++_ head tail , trans last first
    administrative-trace (Runs.event env call (Account.reverted err) execution ◅ rest) (_ , allowed)
      with refused-frame (executionContext address env) (RuntimeCall.request call) execution | administrative-trace rest allowed
    ... | _ , first | tail , last = tail , trans last first

module Ledger
  (AccountId Asset TxId : Set)
  (_≟Account_ : DecidableEquality AccountId)
  (_≟Asset_ : DecidableEquality Asset)
  (_≟Id_ : DecidableEquality TxId) where

  open Frame.Ledger AccountId Asset TxId _≟Account_ _≟Asset_ _≟Id_ hiding (module Execution)
  open M hiding (module Execution)
  open L hiding (module Execution)
  module AccountingProof = MovementProof AccountId Asset TxId _≟Account_ _≟Asset_ _≟Id_

  private
    find-positive : ∀ f ms → movementSum f ms ≢ 0 → Σ Movement λ m → m ∈ ms × 0 < f m
    find-positive f [] nonzero = ⊥-elim (nonzero refl)
    find-positive f (m ∷ ms) nonzero with f m in amount
    ... | suc n = m , here refl , subst (0 <_) (sym amount) (s≤s z≤n)
    ... | zero with find-positive f ms nonzero
    ...   | hit , member , positive = hit , there member , positive

    matched-positive : ∀ m a x → 0 < (if matchesKey m a x then quantity m else 0) → Relevant a x m
    matched-positive m a x positive with (a , x) ≟Key (account m , movementAsset m)
    ... | yes same = same , positive
    matched-positive m a x () | no _

    debit-relevant : ∀ a x m → 0 < debitContribution m a x → Relevant a x m
    debit-relevant a x (movement (movement-id _ _ (incoming _)) _ _ _) ()
    debit-relevant a x m@(movement (movement-id _ _ (outgoing _)) _ _ _) = matched-positive m a x
    debit-relevant a x m@(movement (movement-id _ _ feeDebit) _ _ _) = matched-positive m a x

    credit-relevant : ∀ a x m → 0 < creditContribution m a x → Relevant a x m
    credit-relevant a x m@(movement (movement-id _ _ (incoming _)) _ _ _) = matched-positive m a x
    credit-relevant a x (movement (movement-id _ _ (outgoing _)) _ _ _) ()
    credit-relevant a x (movement (movement-id _ _ feeDebit) _ _ _) ()

    fee-relevant : ∀ a x m → 0 < feeContribution m a x → Relevant a x m × leg (movementId m) ≡ feeDebit
    fee-relevant a x (movement (movement-id _ _ (incoming _)) _ _ _) ()
    fee-relevant a x (movement (movement-id _ _ (outgoing _)) _ _ _) ()
    fee-relevant a x m@(movement (movement-id _ _ feeDebit) _ _ _) positive = matched-positive m a x positive , refl

    split-debits : ∀ ms a x → movementDebits ms a x ≡ transferDebits ms a x + movementFees ms a x
    split-debits [] a x = refl
    split-debits (movement (movement-id _ _ (incoming _)) _ _ _ ∷ ms) a x = split-debits ms a x
    split-debits (m@(movement (movement-id _ _ (outgoing _)) _ _ _) ∷ ms) a x rewrite split-debits ms a x =
      sym (ℕ.+-assoc (debitContribution m a x) (transferDebits ms a x) (movementFees ms a x))
    split-debits (m@(movement (movement-id _ _ feeDebit) _ _ _) ∷ ms) a x rewrite split-debits ms a x = begin
      f + (d + fs) ≡⟨ sym (ℕ.+-assoc f d fs) ⟩
      (f + d) + fs ≡⟨ cong (_+ fs) (ℕ.+-comm f d) ⟩
      (d + f) + fs ≡⟨ ℕ.+-assoc d f fs ⟩
      d + (f + fs) ∎
      where
      open ≡-Reasoning
      f = feeContribution m a x
      d = transferDebits ms a x
      fs = movementFees ms a x

    neutral-++ : ∀ ms ns a x → TransferNeutral ms a x → TransferNeutral ns a x → TransferNeutral (ms ++ ns) a x
    neutral-++ ms ns a x left right = trans (AccountingProof.movement-sum-++ _ ms ns)
      (trans (cong₂ _+_ left right) (sym (AccountingProof.movement-sum-++ _ ms ns)))

    self-transfers-neutral : ∀ n i j ps a x →
      All (λ p → sender p ≡ recipient p) ps →
      TransferNeutral (transferMovements n i j ps) a x
    self-transfers-neutral n i j [] a x [] = refl
    self-transfers-neutral n i j (p@(transfer owner .owner color value) ∷ ps) a x (refl ∷ rest) =
      cong (debitContribution (sent n i j p) a x +_) (self-transfers-neutral n i (suc j) ps a x rest)

    posted-self : ∀ n tx result a x → SelfTransfers tx result → TransferNeutral (postedMovements n tx result) a x
    posted-self n tx (rejected _) a x _ = refl
    posted-self n tx (accepted _) a x same = self-transfers-neutral n (txId tx) 0 (transfers tx) a x same

    positive-debit : ∀ {b d f} → d + f ≡ b → d ≢ b → (d < b) × f ≢ 0
    positive-debit {d = d} {f = zero} exact changed = ⊥-elim (changed (trans (sym (ℕ.+-identityʳ d)) exact))
    positive-debit {d = d} {f = suc f} exact _ =
      subst (d <_) (trans (sym (ℕ.+-suc d f)) exact) (s≤s (ℕ.m≤m+n d f)) , λ ()

  module Execution
    (Authorized : State → Transaction → Set)
    (authorized? : ∀ s t → Dec (Authorized s t)) where

    open L.Execution Authorized authorized?
    open M.Execution Authorized authorized?
    open Frame.Ledger.Execution AccountId Asset TxId _≟Account_ _≟Asset_ _≟Id_ Authorized authorized?
    module MP = MovementProof.Execution AccountId Asset TxId _≟Account_ _≟Asset_ _≟Id_ Authorized authorized?

    private
      attribute : ∀ {s t} {Q : Movement → Set} (history : Finalized s t) f →
        (∀ m → 0 < f m → Q m) → movementSum f (accounting history) ≢ 0 →
        Σ Movement λ m → LedgerMovement history m × Q m
      attribute history f relevant positive with find-positive f (accounting history) positive
      ... | m , member , nonzero = m , MP.movement-sound history member , relevant m nonzero

    changed-has-movement : ∀ {s t} (history : Finalized s t) a x →
      balance t a x ≢ balance s a x → Σ Movement λ m → LedgerMovement history m × Relevant a x m
    changed-has-movement {s} {t} history a x changed
      with movementDebits (accounting history) a x ℕ.≟ 0 | movementCredits (accounting history) a x ℕ.≟ 0
    ... | no debits | _ = attribute history (λ m → debitContribution m a x) (debit-relevant a x) debits
    ... | yes _ | no credits = attribute history (λ m → creditContribution m a x) (credit-relevant a x) credits
    ... | yes debits | yes credits = ⊥-elim (changed (begin
      balance t a x ≡⟨ sym (ℕ.+-identityʳ _) ⟩
      balance t a x + 0 ≡⟨ cong (balance t a x +_) (sym debits) ⟩
      balance t a x + movementDebits (accounting history) a x ≡⟨ sym (MP.checkpoint-reconciles history a x) ⟩
      balance s a x + movementCredits (accounting history) a x ≡⟨ cong (balance s a x +_) credits ⟩
      balance s a x + 0 ≡⟨ ℕ.+-identityʳ _ ⟩
      balance s a x ∎))
      where open ≡-Reasoning

    private
      reconciles-net-of-fees : ∀ {s t} (history : Finalized s t) a x →
        balance s a x + movementCredits (accounting history) a x ≡
        (balance t a x + movementFees (accounting history) a x) + transferDebits (accounting history) a x
      reconciles-net-of-fees {s} {t} history a x = begin
        balance s a x + movementCredits ms a x ≡⟨ MP.checkpoint-reconciles history a x ⟩
        b + movementDebits ms a x ≡⟨ cong (b +_) (split-debits ms a x) ⟩
        b + (d + f) ≡⟨ cong (b +_) (ℕ.+-comm d f) ⟩
        b + (f + d) ≡⟨ sym (ℕ.+-assoc b f d) ⟩
        (b + f) + d ∎
        where
        open ≡-Reasoning
        ms = accounting history
        b = balance t a x
        d = transferDebits ms a x
        f = movementFees ms a x

    fees-explain-balance-only-if-neutral : ∀ {s t} (history : Finalized s t) a x →
      balance t a x + movementFees (accounting history) a x ≡ balance s a x →
      TransferNeutral (accounting history) a x
    fees-explain-balance-only-if-neutral {s} history a x exact =
      ℕ.+-cancelˡ-≡ (balance s a x) _ _
        (trans (cong (_+ transferDebits (accounting history) a x) (sym exact))
          (sym (reconciles-net-of-fees history a x)))

    fee-only : ∀ {s t} (history : Finalized s t) a x →
      TransferNeutral (accounting history) a x → FeeOnlyDebit history a x
    FeeOnlyDebit.debited (fee-only {t = t} history a x neutral) =
      ℕ.+-cancelʳ-≡ (movementCredits (accounting history) a x) _ _
        (trans (cong ((balance t a x + movementFees (accounting history) a x) +_) (sym neutral))
          (sym (reconciles-net-of-fees history a x)))
    FeeOnlyDebit.attributed (fee-only history a x neutral) changed
      with positive-debit (FeeOnlyDebit.debited (fee-only history a x neutral)) changed
    ... | decrease , positive = decrease , attribute history (λ m → feeContribution m a x) (fee-relevant a x) positive

    private
      self-transfer-neutral-from : ∀ {s t} n (history : Finalized s t) a x →
        SelfTransferRun history → TransferNeutral (accountingFrom n history) a x
      self-transfer-neutral-from n done a x _ = refl
      self-transfer-neutral-from n (step {s = s} tx tail) a x (head , rest) =
        neutral-++ (postedMovements n tx (finalize s tx)) (accountingFrom (suc n) tail) a x
          (posted-self n tx (finalize s tx) a x head) (self-transfer-neutral-from (suc n) tail a x rest)

    self-transfer-fee-only : ∀ {s t} (history : Finalized s t) a x →
      SelfTransferRun history → FeeOnlyDebit history a x
    self-transfer-fee-only history a x self-only = fee-only history a x (self-transfer-neutral-from 0 history a x self-only)
