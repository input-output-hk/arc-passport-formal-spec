# Passport formal specification

For checked guarantees, start at **Properties**. The preceding sections distinguish
the reusable theory from the particular system each theorem describes.

```agda
{-# OPTIONS --safe #-}
module Passport where
```

## General theory

A history records calls and their outcomes. Induction over a history lets us
prove that a fact survives later calls, provided it holds initially and each
call preserves it. Symbolic signing distinguishes approved honest issuance from
attacker control of a key, whether owned from the start or later compromised.

```agda
import Midnight.ContractDSL.LifecycleProperties
import Midnight.ContractDSL.SymbolicSigningProperties
```

## Specification

`Passport.Account` defines local execution of the pinned account contract.
Two other models answer different questions. `AccountCustodyArchitecture`
puts a reporting component over an abstract finalized ledger.
`AccountRecovery` models certified recovery admission after bootstrap: it
rechecks a transaction's journal against the state at submission.
Neither model identifies a successful local call with native ledger adoption.

```agda
import Passport.Account
import Passport.AccountCustodyArchitecture
import Passport.AccountRecovery
```

## Properties

### Transaction safety

For each committed withdrawal in a deployment-rooted local history, the theorem identifies the device or grant authorization and signed request. Under the opening agreements, grant spending stays within the issuance cap; the theorem does not establish native ledger adoption.

```agda
import Passport.TransactionSafetyProperties
```

### Who authorized a call?

Given token availability and exact-request agreement in the same history, a signed request traces back to approved honest signing or attacker control. Distinct canonical inputs have distinct fixed-layout encodings, not necessarily distinct hashes.

```agda
import Passport.AccountRequestDispatchProperties
import Passport.AccountSecurityProperties
import Passport.CommitmentEncodingProperties
```

### Grants, devices and recovery over time

Grant withdrawals preserve account authority; a revoked grant or removed device entry stays excluded until reissued or reintroduced. Recovery finalisation enacts an actual submission from the account history.

```agda
import Passport.GrantEffectsProperties
import Passport.GrantConfinementProperties
import Passport.DeviceRemovalProperties
import Passport.RevocationExclusionProperties
import Passport.AccountRecoveryOccurrenceProperties
```

### Balances and permissionless calls

Unshielded balances account for declared receipts and sends, not adopted ledger movements. Permissionless deposits preserve authority but consume finite capacity.

```agda
import Passport.UnshieldedAccountingProperties
import Passport.OutsiderPreservationProperties
```

### Ledger and custody

The abstract finalized ledger accounts for transfers and fees and rejects reused transaction identifiers. With a complete finalized view and the four passport-key relay laws, balance reports are sound and an exact answer is enabled, not necessarily delivered.

```agda
import Passport.FinalizedLedgerProperties
import Passport.AccountCustodyArchitectureProperties
```

### Execution and representation

Local account execution is deterministic and refusal leaves state unchanged. The VM interpreter agrees with its bounded execution rules; this is not compiler refinement.

```agda
import Conformance.FullAccountProperties
import Conformance.VMProperties
```

### Recovery admission

Certified recovery admission enforces submission and finalisation deadlines. After corrected finalisation, compromised device keys remain excluded under key-entry separation, a safe successor and a policy ruling out their reintroduction.

```agda
import Conformance.RecoveryExecution
import Conformance.RecoveryAuthority
```

## Conformance testing

The [full-account comparison](https://github.com/input-output-hk/arc-passport-formal-spec/blob/main/docs/conformance-testing-plan.md)
runs the implementation and model on the same cases. Agreement is finite
evidence, not proof that the deployed contract refines the specification.
Separate recovery comparisons replay observed transitions; custody examples
exercise the abstract finalized-ledger interface.

The supporting modules below cover the executable signing and submission
interfaces, storage laws, wire formats and examples used alongside the models.

```agda
import Midnight.ContractDSL.SymbolicSigningExecution
import Midnight.ContractDSL.Protocol
import Midnight.ContractDSL.Storage.Properties
import Conformance.Wire
import Conformance.VMWire
import Passport.AccountCustodyExamples
```
