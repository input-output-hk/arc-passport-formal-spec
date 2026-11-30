# Midnight Passport — formal specification

An Agda formal specification of [Midnight Passport](https://github.com/midnightntwrk/passport).

## Start here

The entry point is [`Passport`](https://input-output-hk.github.io/arc-passport-formal-spec/).
This contains sections on the specification, properties, general theory and
conformance testing.

The [proof status report](docs/proof-status-report.md) lists the checked claims
and their limits. The [security properties](docs/security-properties.md) describe
the proposed guarantees.

Supporting material: [cryptographic assumptions](docs/cryptographic-assumptions-audit.md),
[commitment binding](docs/commitment-binding-audit.md),
[ledger-adoption boundary](docs/ledger-adoption-boundary.md), and the
[runtime transition monitor](docs/conformance-recovery.md#runtime-transition-monitor).

## Before reading the models

If you know these interfaces, go straight to `Passport`.

- In the local account, [`Execution` and `_>>=_`](src/Conformance/FullAccountTypes.agda) define what survives a failed step. The `Primitives` record supplies operations without assuming their cryptographic security.
- In custody, channels define message types and machines define possible steps. [`Answers`](src/CategoricalCrypto/Machine/Relay.agda) says the machine can give a particular reply to a particular query in one step from its current state. It gives no guarantee of scheduling or delivery.
- For recovery, the [preparation and replay rules](src/Midnight/ContractDSL/Contract.lagda.md) explain which state the DSL reads at build time and which state and time it checks at submission. The [protocol adapter](docs/recovery-specification.md#protocol-and-observation-boundary) handles transport separately.
