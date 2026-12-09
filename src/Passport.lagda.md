# Passport formal specification

Start at Properties for the checked guarantees, or at Specification for the
models they describe.

```agda
{-# OPTIONS --safe #-}
module Passport where
```

## General theory

`Ledger` defines what an operation returns. `Program` evaluates operations on a working state and records a journal. `Contract` replays that journal when a transaction is submitted.

```agda
import Midnight.ContractDSL.Ledger
import Midnight.ContractDSL.Program
import Midnight.ContractDSL.Contract
```

`Lifecycle` describes histories of calls from deployment. `Semantics`
interprets the custody architecture's channels and machines.

```agda
import Midnight.ContractDSL.Lifecycle
import Midnight.Passport.Semantics
```

## Specification

`Account.step` runs the local Agda model of the pinned contract. Success returns the result and effects; refusal restores the original state. A local commit does not establish native ledger adoption.

```agda
import Passport.Account
```

`SpendEffect.JournalShape` describes the ordered receipts, payments and change for each operation. `SpendEffectEvidence` connects that journal to signed operands. `SpendSafety` locates the call in a history of signing and contract execution.

```agda
import Passport.SpendEffect
import Passport.SpendEffectEvidence
import Passport.SpendSafety
```

`AccountRecovery.Chain.admit` checks a certified recovery journal after bootstrap. Replay uses the ledger state at submission, which may differ from the build view.

```agda
import Passport.AccountRecovery
```

`RecoveryIntent` separates approved recovery fields from signer-supplied commitments and a grind nonce. `RecoveryApproval` tracks that consent alongside contract calls. `RecoveryVeto` specifies the signing capabilities a live device needs to construct a cancellation. These are signer policies and capabilities, not extra contract checks.

```agda
import Passport.RecoveryIntent
import Passport.RecoveryApproval
import Passport.RecoveryVeto
```

`AccountCustody.receive` checks each reported outcome against the abstract finalized ledger. `AccountCustodyArchitecture` uses the ledger state to answer balance queries.

```agda
import Passport.AccountCustody
import Passport.AccountCustodyArchitecture
```

`MovementAccounting` records individual transfers and fees from a finalized ledger history. `SnapshotReport` uses those records to answer for an account and asset at a particular point in that history.
`SnapshotSync` models a client scanning that history; `HoldingsFrame` separates
account administration from value transfers and fees.

```agda
import Passport.MovementAccounting
import Passport.SnapshotReport
import Passport.SnapshotSync
import Passport.HoldingsFrame
```

<a name="properties"></a>

## Properties

### Transaction safety

Start with a declared debit in a committed call’s journal. The dispatcher checks the transfer against a live device entry or an active grant identifier. This identifies the credential presented, not the person the owner intended to enroll. Interpreting grant scope requires an intended policy opening and agreement on the relevant openings; the cumulative issuance cap also requires agreement on historical and current spent openings.

Two committed device calls in the same deployment-rooted history have different signed nonces, even with other calls or refusals between them. Separating their symbolic tokens additionally requires binding of the two relevant requests.

```agda
import Passport.TransactionSafetyProperties
import Passport.SpendEffectProperties
import Passport.DeviceReplayProperties
import Passport.SpendSafetyProperties
```

### Who authorized a call?

Suppose the token is available and every honest signing with its key and digest in the same trace matches the whole verified request. Then either an approved honest signing produced that request or the attacker controls its key. Distinct canonical inputs have different encodings for a fixed layout, even if their hashes coincide.

```agda
import Passport.AccountRequestDispatchProperties
import Passport.AccountSecurityProperties
import Passport.CommitmentEncodingProperties
```

### Grant commitment binding

The grant scope and spending theorems assume that equal commitment digests come from equal openings (`SpentOpeningsAgree`, `ObjectOpeningsAgree`, `CallerOpeningsAgree`, `RelevantOpeningsAgree`). Assume that successful primitive hash results equal the byte-level hash `H` of their fixed-layout encodings. For two canonical openings of one layout with the same digest, the openings agree or their encodings are distinct byte strings with the same `H` digest. Excluding a collision for the compared pair gives the corresponding opening-agreement premise. The cumulative-spend reduction likewise concludes the spending bound or an explicit collision. For an accepted grant call with an intended grant witness opening its policy, the scope reduction concludes the intended semantic scope or a collision for the object pair or the caller actually observed. It retains explicit canonicality and hash-correspondence assumptions.

```agda
import Passport.CommitmentBindingProperties
```

### Grants, devices and recovery over time

Grant withdrawals preserve account authority, and a revoked grant or removed device entry stays excluded until reissue or reintroduction. Recovery finalisation enacts a submission that occurred in the account history.

```agda
import Passport.GrantEffectsProperties
import Passport.GrantConfinementProperties
import Passport.DeviceRemovalProperties
import Passport.RevocationExclusionProperties
import Passport.AccountRecoveryOccurrenceProperties
import Passport.RecoverySubmissionProperties
import Passport.RecoveryIntentProperties
import Passport.RecoveryCancellationProperties
import Passport.RecoveryApprovalProperties
import Passport.RecoveryVetoProperties
```

For [P5′ recovery authorization](../docs/security-properties.md#p5--recovery-driven-authority-replacement)
([proof inventory](../docs/proof-status-report.md#recovery-submission-and-finalisation)),
one request is checked in two roles: current recovery key and successor device
key. They need not be distinct. In a governed history with matching signed
intents, either the key was attacker-controlled at submission or an earlier
honest signing had the consent its role policy requires. A shared key alone
does not establish two consents. A ready live device with the required signing
capability can construct a cancellation. The local dispatcher clears the pending record
without a deadline test; this does not give a veto priority over finalisation.

### Balances and permissionless calls

The unshielded balance tracks the receipts and sends the contract declares, without assuming the ledger adopted them. Permissionless deposits preserve authority but use some of the account's finite capacity.

```agda
import Passport.UnshieldedAccountingProperties
import Passport.OutsiderPreservationProperties
```

### Ledger and custody

The abstract finalized ledger accounts for transfers and fees and rejects previously accepted transaction identifiers. Given a complete finalized view and the four passport-key relay laws, reported balances are sound and an exact answer can be enabled; delivery is not guaranteed.

```agda
import Passport.FinalizedLedgerProperties
import Passport.AccountCustodyArchitectureProperties
```

### Snapshot reports and movement integrity

A complete report is exact at its named snapshot; a lower bound requires coverage of relevant debits, including fees. Given persistent data access and recurring poll and publish service, the scanner eventually publishes a report including each finalized movement for the queried account and asset. It need not keep up with a growing tip.

Local administrative calls preserve the stored unshielded balances and declare no asset movements. Separately, a balance change in the abstract ledger requires a positive posting for the same account and asset, which may be a fee.

```agda
import Passport.MovementAccountingProperties
import Passport.SnapshotReportProperties
import Passport.SnapshotSyncProperties
import Passport.HoldingsFrameProperties
```

### Execution and representation

Local account execution is deterministic, and a refused call leaves the state unchanged. The VM interpreter agrees with its bounded execution rules; the proof does not cover the compiler.

```agda
import Conformance.FullAccountProperties
import Conformance.VMProperties
```

### Recovery admission

Admission checks the deadlines for certified recovery submissions and finalisations. After corrected finalisation, compromised device keys stay excluded if key entries are separated, the successor is safe and the subsequent trace satisfies the policy against reintroduction.

```agda
import Conformance.RecoveryExecution
import Conformance.RecoveryAuthority
```

## Conformance testing

The [full-account comparison](https://github.com/input-output-hk/arc-passport-formal-spec/blob/main/docs/conformance-testing-plan.md)
runs the implementation and model on the same cases. Agreement on those cases
does not prove that the deployed contract refines the specification.
The recovery comparisons replay observed transitions. The custody examples
exercise the abstract finalized ledger. Supporting modules define executable
signing and submission interfaces, storage laws and wire formats.

```agda
import Midnight.ContractDSL.SymbolicSigningExecution
import Midnight.ContractDSL.Protocol
import Midnight.ContractDSL.Storage.Properties
import Conformance.Wire
import Conformance.VMWire
import Passport.AccountCustodyExamples
import Passport.CommitmentBindingExamples
import Passport.MovementAccountingExamples
import Passport.SnapshotReportExamples
import Passport.SnapshotSyncExamples
```
