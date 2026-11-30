# Additional security properties

Formalisation notes for P5′ and P11–P16 in
[PROMISES.md](https://github.com/midnightntwrk/passport/blob/security-promises/docs/plans/PROMISES.md#security-properties).
That document gives the user-facing requirements and invariants; this one records
proposed formal statements and their assumptions. The
[proof status report](proof-status-report.md) lists the claims already checked.

## Assurance and modelling status

The Agda-like blocks below are **schematic**, not compiled definitions or proofs.
Unless noted otherwise, these properties remain proposed obligations.

The [status report](proof-status-report.md#custody-and-architecture-preservation-of-value)
separates the abstract finalized-ledger/custody architecture theorem from
[local source authorization](proof-status-report.md#composed-local-transaction-safety)
and [earlier recovery admission](proof-status-report.md#earlier-corrected-recovery-admission).
Their conditional results do not establish the proposed implementation promises.

In the proposed UC statements, `≤UC` means simulator existence against an ideal
functionality with an explicit permitted-leakage port.

## 1. Properties

### P5' · Recovery-driven authority replacement

*Recovery follows the rules you set.* Recovery must use the authority you
configured and respect the cancellation window. This trusts your recovery
quorum: the chain checks cryptographic authority, not your personal consent.
This is P5's safety counterpart, not a requirement to invoke recovery for
ordinary live-device-authorised encryption-key rotation.

Submission must verify the **current recovery authority** and proof of
successor-key possession, bound to the account, successor device key, successor
recovery authority, current epoch/authorisation nonce, and signed time bound.
Finalisation is permissionless enactment of that pending record after the veto
window, provided it has not been cancelled. It requires no fresh signature.

The full obligation below is schematic; the narrower checked subset is listed
separately.

```agda
RecoverySafety = ∀ {s} (t : Trace M s₀ s) {r} →
  FinalisesRecovery r t →
    AuthorisedSubmission r t
  × BoundToAccountSuccessorRecoveryStateTime r t
  × VetoWindowElapsed r t × UncancelledPending r t
```

These are the two obligations corresponding to **I-5′.1** (submission) and
**I-5′.2** (finalisation). The chain cannot certify an off-chain guardian
exchange or the human owner's consent. With `n` guardians and threshold
parameter `t`, reconstruction requires **t+1** shares; a colluding quorum can
recover legitimately under the cryptographic gate. Human-consent safety
therefore assumes the quorum is trusted and recovery authority is uncompromised.
A live device can cancel; in total loss the veto window is only a delay/alarm.

**Evidence:** [ordinary rotation](https://github.com/midnightntwrk/passport/blob/5d12798321d3daba37b1da90162ee1468daf38a6/contract/contracts/account.compact#L1220-L1247),
[submission, cancellation, and finalisation](https://github.com/midnightntwrk/passport/blob/5d12798321d3daba37b1da90162ee1468daf38a6/contract/contracts/account.compact#L2754-L2878).
The status report covers [earlier corrected recovery admission](proof-status-report.md#earlier-corrected-recovery-admission),
[pinned-main submission/finalisation occurrence](proof-status-report.md#recovery-submission-and-finalisation),
and [post-recovery device exclusion](proof-status-report.md#post-recovery-device-exclusion).
Neither the earlier admission proofs nor the pinned-main results establish the
full promise. Concrete cryptographic realization, guardian consent, trustworthy
chain time, ledger adoption, and timely cancellation remain separate obligations.
See the [recovery conformance record](conformance-recovery.md) for historical
comparisons and the scope of the stamped-map repair.

### P11 · Transaction safety

```agda
TransactionSafety = ∀ {s} (t : Trace M s₀ s) {tx} →
  adopts tx ∈ᵗ t → SpendsFrom account tx →
    (LiveDeviceAuthorisation account tx t ⊎ LiveInScopeGrant account tx t)
  × AccountOperationStateBound tx t × WithinCaps tx t × NotReplayed tx t
```

The top-level obligation requires authority to be live at adoption, including
device/grant revocation, grant expiry, and applicable epochs, generations and nonces.
Unforgeability concerns fresh unauthorised operations under the scheme's
cryptographic and compromise assumptions, not exclusive production of signature
bytes: the [ECDSA policy](https://github.com/midnightntwrk/passport/blob/5d12798321d3daba37b1da90162ee1468daf38a6/docs/mps-mip/mips/mip-xxxx-signature-schemes.md#L238-L246)
accepts both `(r, s)` and `(r, n−s)` for the same single execution.

The [status report](proof-status-report.md#composed-local-transaction-safety)
describes the local withdrawal theorem: it identifies the authorization and,
under the opening agreements, establishes grant scope, spending and conditional
replay guarantees. Exact-request provenance also requires symbolic token
availability and agreement on the request in the same history.
"Committed" means successful local execution here, not ledger adoption.

The [ledger-adoption boundary](ledger-adoption-boundary.md) specifies the missing
source-call/segment correspondence. A deployment-rooted projection must cover
every relevant committed account mutation, including any state-changing partial
prefix; selecting only fully successful calls cannot erase such predecessors.
Its compiler, proof-system, context, asset, ordering and finality obligations are
candidates for justification or explicit trust, not approved assumptions.
The [comparison plan](conformance-testing-plan.md#pinned-main-full-account-execution)
records finite partial-execution diagnostics and their disabled-validation limits;
they do not discharge this obligation.

P7's cumulative allowance applies across an issuance (I-7.8); it is neither a
per-operation cap nor a rate limit. Fresh issuance requires account authorization
and starts a separate bounded episode. It must preserve the accounting of
earlier spending. The authorization rules permit explicit device re-enrolment and
same-id grant reissue, so they do not impose an unconditional permanent ban.

### P12 · Snapshot-aware value integrity

Reports carry `(account, asset, snapshot, amount, completeness)`.

```agda
SnapshotSound = ∀ r → Reports r →
  Finalised (snapshot r) ×
  (Complete r → amount r ≡ LedgerBalance (account r) (asset r) (snapshot r)) ×
  (LowerBound r → amount r ≤ LedgerBalance (account r) (asset r) (snapshot r))

SnapshotProgress = ∀ ρ → LedgerAndViewingDataAccessible ρ →
  ContinuedSyncResources ρ → FairSyncScheduling ρ →
    (∀ m → RelevantFinalisedMovement m ρ →
      Eventually (IncludedInCompleteReport m) ρ)
  × (∀ H → QuiescentAfter H ρ →
      Eventually (ReportsCompleteAtOrAfter H) ρ)
```

Soundness compares against the reported snapshot, not the latest balance.
Partial views must reconcile relevant debits before claiming a lower bound.
A historical balance is not a current spendability assertion (P11/P13).

`ρ` ranges over executions. Fair scheduling gives continuing service to enabled
fetch, scan, debit reconciliation, and reporting work; it does not assume success.
Inclusion means accounting for a movement, not merely fetching its event.
After quiescence at `H`, a complete report must cover all movements through `H`.
Fees are attributed to their payer and asset; custody-asset compensation is a
separately authorised spend.

The [checked accounting inventory](proof-status-report.md#custody-and-architecture-preservation-of-value)
distinguishes abstract finalized-ledger/custody reporting from the
[local unshielded precursor](proof-status-report.md#unshielded-accounting).
Neither result models snapshots, report completeness, or synchronization. The
implementation still needs authenticated correspondence for ledger effects and
fees. An enabled exact answer or a single favourable continuation does not
establish `SnapshotProgress` on every fair execution.

### P13 · Funds availability

A recoverable holding has coin descriptions/openings, viewing material, and
membership/witness data reconstructible from valid private credentials or
recovery authority and authenticated chain data—not an assumed surviving
client-side coin store.

```agda
RecoverabilityPreserved = ∀ {s s' h}
  (t : Trace M s₀ s) (u : Trace M s s') →
  HonestlyAcquiredRecoverableHolding h t → SupportedEvolution u →
  ValidPrivateCredentialOrRecoveryAuthority t u →
  RecoverableFromRecoveryInputs (RemainingHoldings h u) (t ++ u)

Liveness = ∀ {s h} (t : Trace M s₀ s) →
  HonestlyAcquiredRecoverableHolding h t →
  ValidPrivateCredentialOrRecoveryAuthority t →
  ∃[ U ∈ Machine ⟦ Var User ⟧₀ I ] ∀ ρ →
    ExecutionFrom (U ∘ M) s ρ →
    RecoveryDataAndProvingAccess ρ → FeeResourcesAvailable ρ →
    FairChainAndClientProgress ρ →
    Eventually (ExecutesAuthorisedRequestedMove h) ρ
```

`SupportedEvolution` includes spends, key changes, crashes, and total device
loss. `RemainingHoldings` includes change, excluding authorised transfers and
fees charged to this account in the fee asset. Liveness requires a strategy that
succeeds on every execution satisfying the data, proving, fee, and fair-progress
assumptions, not just one favourable continuation. P11's authorisation limits
and P8's operator independence still apply.

I-13.5–I-13.7 distinguish three obligations within `RecoverabilityPreserved`:
durable recovery information must already be available when a spend takes
effect, it must correctly describe the actual remaining holdings and support
recovery with the applicable key material, and an authorized but malicious
scoped grantee must not destroy recoverability of value outside its spending
authority. `SupportedEvolution` must therefore include adversarial choices by
such grantees, not only honest-client executions. Neither a later backfill
transaction nor an assumed surviving private coin store establishes crash safety;
atomic append alone does not establish description or encryption-key binding.
These are outcome requirements, not a mandate for a particular inbox or circuit.

The [custody baseline](https://github.com/midnightntwrk/passport/blob/5d12798321d3daba37b1da90162ee1468daf38a6/docs/mps-mip/mips/mip-xxxx-native-asset-custody.md#L723-L759)
has two distinct gaps. Poisoned outsider deposits fall outside honestly acquired
recoverable holdings; covering them needs description/encryption binding.
Losing the sole change description before inbox append can strand previously
recoverable value, violating P13. That mandatory durability obligation remains
open: recovery must survive a crash or total device loss in that window without
an extra client copy. Neither gap is fixed or proved here.

The pinned implementation's
[wrong-change/wrong-key ciphertext and device-recording-gap findings](proof-status-report.md#other-findings)
leave durability and binding unproved. See the
[comparison plan](conformance-testing-plan.md#native-execution-evidence)
for the native probe coverage. The implementation must enforce description and
encryption binding even for malicious authorized delegates and provide a
crash-safe device protocol. An append-only theorem or an honest-client
encryption law cannot meet those requirements.

### P14 · Private proving

```agda
F-prove leak_P : Machine I (⟦ Var WITNESS-IPC ⟧₀ ⊗₀ AdvP)
RestrictedProverKnowledge = proofServerᴬ ≤UC F-prove leak_P

F-passport leak_modelled :
  Machine ⟦ Var CHAIN ⟧₀ (⟦ Var User ⟧₀ ⊗₀ ModelledAdv)
BoundedLeakage = ⟦architecture⟧ᴬ ≤UC F-passport leak_modelled
```

`leak_P` must be fixed per circuit/proving profile: an exhaustive budget of public
inputs, necessary witness fields, and request/transport metadata, justified by
the protocol. Missing budgets remain open obligations, not provider discretion.
The simulator receives that budget, **not just the statement**. Ordinary
proving exposes witnesses; statement-only delegation needs another mechanism.
Signing/recovery secrets must stay out of witnesses; see the
[recovery signature-gate rationale](https://github.com/midnightntwrk/passport/blob/5d12798321d3daba37b1da90162ee1468daf38a6/docs/mps-mip/mips/mip-xxxx-account-recovery.md#L843-L858).

`leak_modelled` covers joint observations at the claimed architecture boundary:
prover, chain, guardians, transport endpoints/timing, and logs, with explicit
corruption assumptions. Component budgets constrain the combined budget.
Omitting an observer narrows the claim; it cannot establish an everything-off-device
bound. Inherent public linkage is permitted, unrelated tracking is not.

### P15 · Guardian privacy

```agda
ThirdPartyDeniable = ∀ g g' →
  SamePublicContextAndAcceptedChainLeakage g g' →
  (recovery [ guardians g ]) ∣^ᶜ ≈ℰ (recovery [ guardians g' ]) ∣^ᶜ

GuardianBounded = guardianᴬ ≤UC F-guardian leak_G corruptionBound
```

`∣^ᶜ` keeps only the chain projection. Comparisons fix account/public context
and accepted leakage: recovery-configuration existence, public-share count,
session timing/frequency, and routine-versus-churn activity—not guardian
identities, roster, messages, or graph. This gives no network-anonymity claim.

`leak_G` needs an exhaustive protocol/transport-specific budget for account/session
identifiers, evaluation index, own share/reply/liveness information, necessary
requester-authentication fields, and endpoint/timing observations. Prior knowledge,
coordination, and traffic observations belong in the corruption model; removing
another guardian is not unconditionally indistinguishable.

Fewer than `k` shares are sub-quorum; `k` reconstruct recovery authority and viewing
capability. Bounds assume the share scheme, fresh sessions, and uncompromised
client secrets. Historical quorums can retain historical viewing, potentially
including current holdings if viewing material stays stable. P6's honest-handling
rules do not prevent malicious reconstruction. See the recovery protocol's
[messages](https://github.com/midnightntwrk/passport/blob/5d12798321d3daba37b1da90162ee1468daf38a6/docs/mps-mip/mips/mip-xxxx-account-recovery.md#L611-L645)
and [trust limits](https://github.com/midnightntwrk/passport/blob/5d12798321d3daba37b1da90162ee1468daf38a6/docs/mps-mip/mips/mip-xxxx-account-recovery.md#L1044-L1073).
Concrete leakage budgets and proofs remain open.

### P16 · Upgrade safety

```agda
UpgradeSafety = ∀ {s} (t : Trace M s₀ s) → upgrades ∈ᵗ t →
    AuthorizedUpgrade t
  × EnrolledDeviceAuthorisationCapabilityPreserved t
  × HoldingsPreservedWithPayerAndFeeAssetAccounting t
  × IdentityAnswersPreservedInSameLedgerCredentialContext t
```

Preservation concerns actual device authorisation capability for corresponding
operations, not just membership in a device set. Holdings exclude authorised
movements and fees attributed to the correct payer/asset. Identity answers are
compared in the same ledger and credential context. Account-gating alone proves
none of these preservation obligations.

## 2. Unpromised hazards

The [open questions in PROMISES.md](https://github.com/midnightntwrk/passport/blob/security-promises/docs/plans/PROMISES.md#open-questions)
include these candidate properties, not committed guarantees:

```agda
NonGriefability = ∀ {s s' d op} (t : Trace M s₀ s) (u : Trace M s s') →
  Outsider u → Authorized d s → AvailableVia d op s → AvailableVia d op s'

DeploymentAuthenticity = ∀ {s c} (t : Trace M s₀ s) →
  attaches c ∈ᵗ t → codeOf c ≡ canonicalCode
```

The [restricted preservation result](proof-status-report.md#restricted-outsider-preservation)
does not establish `AvailableVia`: intact authority bytes do not guarantee
usable or decryptable recovery information or the ability to execute an
operation. Deposits consume finite round capacity. Inbox and nonce exhaustion,
fees and proving resources, time-dependent expiry, and native asset admission
remain separate concerns.

The sketches assume adopted ledger state is final. Reorg semantics remain open.
