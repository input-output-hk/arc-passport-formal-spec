# Account custody and preservation of value

This model connects the [structured finalized ledger](finalized-ledger.md) to
account-and-asset-qualified balance queries and the Passport architecture's
preservation-of-value argument. It models an authoritative, complete view of
finalized ledger events, not a wallet that can miss events or serve a stale cache.

## Reading route

Start at [`Passport`](../src/Passport.lagda.md), then read:

1. [`AccountCustody`](../src/Passport/AccountCustody.lagda.md) for the event and
   query interfaces, checked event receipt, and custody machine.
2. [`AccountCustodyProperties`](../src/Passport/AccountCustodyProperties.agda)
   for the local accounting and query guarantees.
3. [`AccountCustodyArchitecture`](../src/Passport/AccountCustodyArchitecture.lagda.md)
   for the full architecture model with concrete custody and parameterized
   surrounding components.
4. [`AccountCustodyArchitectureProperties`](../src/Passport/AccountCustodyArchitectureProperties.agda)
   for the whole-architecture theorem and its remaining relay assumptions.

The [`custody examples`](../src/Passport/AccountCustodyExamples.agda) exercise
the reporting interface independently of the whole-architecture theorem.

## Accounting boundary

An account/asset pair selects both the queried balance and the transaction effect
being measured. Effects are derived from structured transfer and fee fields;
rejected transactions contribute zero. Custody finalizes the transaction in its
current state and admits the event only if the claimed outcome matches the
ledger's result. A correctly reported rejection is a step that leaves the state
unchanged. An outcome mismatch in either direction produces no step.

The initial balance comes from the initial ledger state. Balance-query steps do
not move funds. Accepted transaction steps include the fee in the payer's debit,
and rejected transaction steps preserve balances, fee pools, and accepted-ID
history.

## Meaning of accuracy

Local soundness bounds an enabled balance answer by the initial balance plus the
net effect of admitted events. Prompt accuracy provides an exactly accurate
answer at every reachable custody state, without a synchronization continuation.
Both concern one explicitly selected account and asset.

For the whole architecture, an exact answer is enabled after some continuation
with zero net flow. This does not guarantee delivery on every execution.

## Assumptions and exclusions

The ledger is finalized-only: no consensus, reorganization, rollback, or native
Midnight adoption theorem is established. Authorization remains a supplied
decidable policy over the complete transaction and prestate; its cryptographic
realization and adequacy for device/grant permissions are separate obligations.

The other components are parameters; the passport-key must satisfy the four
relay laws. A client that can miss events or serve a stale cache needs a
different model. P12's snapshot-aware reporting and synchronization progress
are not established here.

## Agda safety profile

The custody/architecture package and combined `Passport` entry point use
`--safe`, matching the existing machine library. The standalone finalized-ledger
modules retain `--safe --without-K`. No postulates, unchecked termination, or
unsolved goals are introduced.

An isolated `--without-K` check of the pinned `categorical-crypto` dependency
(`f280e04f`) failed in `CategoricalCrypto.Channel.Core` at
`⇒-double-transpose-left`: its equality rewrite eliminates a reflexive channel
equality in a way Agda rejects without K. Thus this package does not claim
K-free checking of the whole architecture; achieving that requires migration of
the machine dependency, not merely adding a flag to the new theorem modules.

## Executable evidence

The custody examples include an actual machine trace containing an adopted
payment, an account/asset-qualified query, and a replay rejection. A compiled
Agda runner also exercised ten receiver/reporting checks: payer balance after
fees, recipient balance, separation of accounts/assets, replay rejection, refusal
of forged outcome claims, unauthorized/underfunded adoption refusal, and admission
of an honest rejected event. All ten passed, together with the fifteen structured
ledger checks; the temporary IO runner and build outputs are not part of the
specification.
