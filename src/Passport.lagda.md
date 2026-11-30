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

`AccountRecovery.Chain.admit` checks a certified recovery journal after bootstrap. Replay uses the ledger state at submission, which may differ from the build view.

```agda
import Passport.AccountRecovery
```

`AccountCustody.receive` checks each reported outcome against the abstract finalized ledger. `AccountCustodyArchitecture` uses the ledger state to answer balance queries.

```agda
import Passport.AccountCustody
import Passport.AccountCustodyArchitecture
```

<a name="properties"></a>

## Properties

### Transaction safety

For each withdrawal committed in a local history from deployment, the theorem identifies the device or grant authorization and the signed request. With the required opening agreements, grant spending stays within the issuance cap; native ledger adoption remains unproved.

```agda
import Passport.TransactionSafetyProperties
```

### Who authorized a call?

Suppose the token is available and every honest signing with its key and digest in the same trace matches the whole verified request. Then either an approved honest signing produced that request or the attacker controls its key. Distinct canonical inputs have different encodings for a fixed layout, even if their hashes coincide.

```agda
import Passport.AccountRequestDispatchProperties
import Passport.AccountSecurityProperties
import Passport.CommitmentEncodingProperties
```

### Grants, devices and recovery over time

Grant withdrawals preserve account authority, and a revoked grant or removed device entry stays excluded until reissue or reintroduction. Recovery finalisation enacts a submission that occurred in the account history.

```agda
import Passport.GrantEffectsProperties
import Passport.GrantConfinementProperties
import Passport.DeviceRemovalProperties
import Passport.RevocationExclusionProperties
import Passport.AccountRecoveryOccurrenceProperties
```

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
```
