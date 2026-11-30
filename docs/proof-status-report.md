# Passport proof status report

The full-account proofs target Passport
[`fc19e471536febb2133f20e817847251622dcdf5`](https://github.com/midnightntwrk/passport/tree/fc19e471536febb2133f20e817847251622dcdf5).
The abstract finalized-ledger and custody model and the earlier corrected
recovery slice have separate scopes. Start at [`Passport.lagda.md`](../src/Passport.lagda.md)
for the Agda source. See [security properties](security-properties.md) for the
proposed promises and [conformance testing](conformance-testing-plan.md) for
comparison coverage and reproduction steps.

## Current state

The integrated Agda entrypoint checks the abstract finalized-ledger and custody
architecture results, the pinned full-account local execution results, and the
earlier recovery-admission results. None establishes the top-level promises for
a deployed Passport implementation. Change-description durability and encryption
binding remain unproved, and the pinned implementation admits concrete
counterexamples.

## Proof inventory

### Finalized-ledger accounting and replay

The [finalized-ledger statements](../src/Passport/FinalizedLedgerProperties.agda) prove exact per-account/asset transfer and fee accounting, prefunding of aggregated gross debits, whole-state rejection preservation, and accepted-identifier replay exclusion through intervening finalized steps. Finality and indivisible acceptance are model boundaries; authorization is a supplied decidable policy over the whole transaction and prestate. This is neither native Midnight adoption/refinement nor a cryptographic device/grant authorization theorem; identifier freshness does not exclude a differently identified transaction with similar contents. See the [ledger scope](finalized-ledger.md).

### Custody and architecture preservation of value

The [custody statements](../src/Passport/AccountCustodyProperties.agda) check
claimed event outcomes against the finalized ledger and derive exact reports for
the requested account and asset, discharging `Sound`, `PromptlyAccurate`,
`AnswersOnly`, and `CanAnswer`. The
[architecture theorem](../src/Passport/AccountCustodyArchitectureProperties.agda)
derives preservation of value under the four passport-key relay premises
`ForwardsQuery`, `ForwardsAnswer`, `NoInvention`, and `Responsive`. It assumes a
complete, authoritative view of the finalized ledger, which a stale or partial
wallet cache cannot supply. `EventuallyAccurate` gives a value-neutral
continuation, possibly empty, after which an exact answer is enabled. This
may-liveness result does not guarantee progress on every fair execution or
establish P12 snapshot/completeness reporting or synchronization. See the
[custody scope](account-custody.md).

### Local execution and history framework

The [full-account wrapper properties](../src/Conformance/FullAccountProperties.agda)
derive determinism and rejection atomicity from the evaluator's structure and
give conditional results for stale-record guards. The generic
[lifecycle induction rules](../src/Midnight/ContractDSL/LifecycleProperties.agda)
do not establish Passport invariants without discharging their premises.
[`AccountLifecycle`](../src/Passport/AccountLifecycle.agda) models finite local
histories of known runtime calls from deployment, including refusals. It fixes
the account identity and takes time, caller, and coin witnesses as inputs. It
imposes no policy for monotone time, honest witnesses, cryptography, fairness,
or native admission. Its `Transition` differs from the earlier slice's delayed
certified-transaction admission relation.

### Composed local transaction safety

The [transaction-safety theorem](../src/Passport/TransactionSafetyProperties.agda)
shows that each committed local runtime withdrawal uses device or grant
authorization, across all schemes and destinations, and retains the exact source
dispatcher request. The grant branch enforces the intended policy and the
issuance cap, counting the current spend. It has separate premises for policy
openings, relevant object/caller opening agreement, historical spent-opening
agreement, and current-spend opening agreement. The theorem combines immediate
refusal of consumed device credentials under actual entry separation with
historical exclusion of symbolic grant replay within an issuance under relevant
request binding. Exact-request provenance also requires the same joint history's
contract projection, required-token availability, and identity-view trace
agreement. "Committed" means successful local execution here. Concrete
cryptographic realization, authenticated value/effect correspondence,
arbitrary-history device replay, and full adoption-level P11 remain open.

### Canonical commitment serialization

The [encoding proofs](../src/Passport/CommitmentEncodingProperties.agda) establish bounded little-endian and fixed-layout roundtrip, octet validity and injectivity under explicit canonical-value conditions, with layouts covering audited commitments and source challenges. A compiled instance of the new encoder matched 36 native/independent digest vectors; universal source canonicality, native refinement and hash binding are not established.

### Symbolic signature provenance

The generic [symbolic signing](../src/Midnight/ContractDSL/SymbolicSigningProperties.agda) and [adversarial-history](../src/Midnight/ContractDSL/AdversarialLifecycleProperties.agda) proofs establish persistence and trace available/required tokens to attacker-controlled keys or approved honest issuance. Approval is a trusted abstract input, compromise is permanent, and issued tokens remain available for replay; constructing a token does not prove its availability. The encoder need not be injective, so request-level provenance additionally requires trace-scoped relevant issuance agreement (`IssuedAgreement`). The [source binding](../src/Conformance/FullAccountSignatureBindingProperties.agda), [account dispatcher bridge](../src/Passport/AccountRequestDispatchProperties.agda) and [account provenance statements](../src/Passport/AccountSecurityProperties.agda) connect this ideal interpretation to actual source requests and verification gates, including refused calls containing valid signatures. They do not prove native cryptographic security, live authority by themselves, or human/UI consent.

### Device authorization and bootstrap

[Device proofs](../src/Conformance/FullAccountDeviceSecurityProperties.agda) derive live entry membership, signature verification, entry rolling and bounded nonce/round advancement from successful source executions. Bootstrap instead requires the unconsumed boot commitment, and the immediate replay result identifies a necessary challenge collision rather than proving universal signature non-replay.

### Immediate device replay refusal

The [device replay proofs](../src/Conformance/FullAccountDeviceSecurityProperties.agda) show that a successful device call whose body preserves the device set cannot be repeated verbatim from its final state, provided its current and rolled entries differ. At that state the same account identity and decoded authentication arguments cannot authorize even a different challenge; this does not cover intervening histories or establish hash separation or ledger-adoption safety.

### Ordinary device removal

The [removal proofs](../src/Passport/DeviceRemovalProperties.agda) extract the source guards and exact removal/count effects, then show that the removed literal entry stays absent until an actual subsequent introduction and cannot authorize a call through that opening before then. Reintroduction includes activation, rolling, enrolment and recovery successors; other openings for the same key may remain live, so this is not a permanent-key ban or ledger-adoption theorem.

### Grant authorization and settlement

[Grant proofs](../src/Conformance/FullAccountGrantSecurityProperties.agda) derive current/active/unexpired record checks, scope and recipient restrictions, numerical caps, verification, and the nonce/spent commitment stored after execution. Commitment equality is not automatically equality of intended keys, assets or recipients; those interpretations require relevant-opening agreement.

### Semantic grant scope

The [semantic scope proofs](../src/Conformance/FullAccountGrantScopeProperties.agda) connect accepted typed runtime withdrawals to an explicitly witnessed intended asset, caller policy, recipient policy and whole-held-coin maximum under relevant-pair object/caller opening agreement. Unrestricted sentinels and pinned policies are distinguished; the result does not establish native hash binding, authenticated coin ownership or ledger adoption.

### Grant authority confinement

The [confinement proofs](../src/Passport/GrantConfinementProperties.agda) show that grant withdrawals preserve account authority, including devices, recovery records and encryption keys, through finite withdrawal/refusal histories. Each accepted withdrawal also preserves other grants under identifier separation and its own issuance/scope while settling nonce/spending; structural preservation does not establish change recoverability or availability.

### Historical grant replay exclusion

The [grant replay proofs](../src/Passport/GrantReplayProperties.agda) derive strictly increasing nonces between accepted spends without intervening reissuance, including zero-value spends, and exclude reuse of the old symbolic token under relevant request-binding agreement. Exclusion of repeated concrete signature material additionally requires an external signature-token interpretation law; concrete cryptographic realization and ledger adoption remain open.

### Grants-map mutation effects

[Source mutation proofs](../src/Passport/GrantEffectsProperties.agda) extract issuance, revocation and settlement updates, together with a classification of grants-map effects for runtime entrypoints. These local execution facts support spending and exclusion histories; they are distinct from the accumulated-spend invariant itself.

### Recovery submission and finalisation

[Recovery guard proofs](../src/Conformance/FullAccountRecoverySecurityProperties.agda) establish source facts about public session publication, recovery and successor signature checks, pending installation, device cancellation and deadline-based replacement. [Occurrence proofs](../src/Passport/AccountRecoveryOccurrenceProperties.agda) connect finalisation to an actual accepted submission in the deployment-rooted history, with no intervening accepted submission, cancellation or finalisation. The [pinned recovery architecture](conformance-recovery.md#pinned-recovery-architecture) distinguishes this signature gate from off-chain reconstruction; the reconstructed secret is not a prover input.

### Accumulated spending per grant issuance

[Whole-history spending proofs](../src/Passport/GrantSpendingProperties.agda) bound every current or archived issuance episode by its original cap and relate stored commitments/nonces to accumulated accepted spends. The sole additional cryptographic premise is agreement of the relevant spent-opening pairs; reissue, revocation/reset, recovery and refused calls are handled by the source-derived history accounting.

### Grant revocation and stale-record exclusion

[Revocation proofs](../src/Passport/RevocationExclusionProperties.agda) keep a revoked identifier absent or inactive until an actual matching device-authorized issuance, and exclude the corresponding source grant call before that boundary. They also show that old-epoch and old-generation records remain excluded after recovery or revoke-all.

### Post-recovery device exclusion

[Device-origin proofs](../src/Passport/RevocationExclusionProperties.agda) identify every later live entry as the installed recovery successor or an actual subsequent insertion occurrence. Excluding a queried device opening requires separation from that successor and those insertions, explicitly allowing re-enrolment and rejecting an unconditional permanent-key-ban interpretation.

### Counters and issuance ordering

[Counter proofs](../src/Passport/RevocationExclusionProperties.agda) derive nondecreasing authorization nonce, device epoch and grant generation from actual source executions rather than assuming monotonicity. Ordered issuance occurrences have strictly increasing issuance stamps, including across revocation, resets and recovery.

### Unshielded accounting

[Accounting proofs](../src/Passport/UnshieldedAccountingProperties.agda) establish, for every color and deployment-rooted history, that stored balance plus cumulative declared sends equals cumulative declared receives. They derive funding, arithmetic bounds and preservation from actual executions, but do not identify those declared effects with authenticated or adopted ledger assets.

### Restricted outsider preservation

[Outsider-history proofs](../src/Passport/OutsiderPreservationProperties.agda) show that accepted permissionless deposits and refused attempts preserve stored authority/recovery resources and enrolled device membership. They account exactly for deposit round consumption and explicitly exclude successful bootstrap and finalisation, so they are not availability or liveness proofs.

### Local VM and representation results

The [VM statements](../src/Conformance/VMProperties.agda) establish interpreter/DSL journal and program admission/soundness, opcode codec roundtrips, and typed map/set correspondence under equality-preserving encoding within the declared key type. These are local primitive results, not whole-circuit lowering, native WASM/compiler refinement, gas/cache correctness or authentication of external asset effects.

### Earlier corrected recovery admission

The [recovery authority statements](../src/Conformance/RecoveryAuthority.agda) exclude a fixed set of compromised device keys after an actual accepted corrected finalisation through finite subsequent admission traces, including rejection and stale-build-view replay. They require key-entry separation across epochs/counters, a safe pending successor and a separate `TracePolicy`: even rejected transactions must exclude compromised-key enrolments and use uncompromised recovery successors. This policy is a theorem hypothesis, not a restriction enforced by admission; the old device set may be unsafe before finalisation. The [execution statements](../src/Conformance/RecoveryExecution.agda) add guard-premised positive recovery/rotation, local submission provenance, deadline, cancellation, replay and rejection results. The initial ledger is post-bootstrap; deployment reachability, whole-history cancelled-submission provenance, grant-authority exclusion, cryptographic realization and native refinement are not established. See [historical scope and pins](conformance-recovery.md#checked-formal-scope); these results do not transfer to the pinned full-account `Transition`.

## Remaining assurance obligations

### Concrete cryptographic realization

The [assumption audit](cryptographic-assumptions-audit.md) inventories symbolic availability, trace-view agreement, relevant-opening binding and signature-token interpretation without establishing a joint native realization. Native verifier digest ambiguities must be addressed by a source-request-aware realization argument; composing conditional proofs does not discharge these premises.

### Commitment serialization and binding

The [commitment audit](commitment-binding-audit.md) connects the checked fixed-layout encoder to source recipes and finite native evidence, including all 61 application domain prefixes. Universal source/ABI canonicality, native serializer correspondence, cross-layout separation and collision/second-preimage reductions remain unproved; omitted fields, wildcard semantics and context authenticity need separate arguments.

### Ledger adoption and transaction safety

The [ledger-adoption boundary](ledger-adoption-boundary.md) retains six unapproved platform obligations and a complete-history projection requirement; diagnostic application does not establish authenticated adoption or full P11. Full-validation execution is blocked by denied access to official SRS/proving resources, with access explicitly left blocked.

### Snapshot-aware reporting

The local unshielded accounting invariant and abstract finalized-ledger/custody theorem are P12 precursors, not `SnapshotSound` or `SnapshotProgress`. Those require snapshot/completeness-aware report semantics, authenticated movement and fee correspondence for the implementation, and a synchronization model with explicit progress assumptions.

### Crash-safe recoverability

P13 needs an enforced relation between change descriptions, ciphertext recipients and actual remaining holdings, plus atomic recording or a durable restart/reconciliation protocol. Recovery after viewing-key rotation also needs access to the appropriate historical viewing material, without assuming a surviving private coin store.

### Availability and liveness

Resource preservation does not establish that authorized operations can eventually execute. Chain/client scheduling, data and proving access, fees, trustworthy time and finite contract counters need an explicit model and sufficient assumptions.

### Privacy and outsourced proving

No confidentiality or leakage theorem is established by these execution and authorization proofs. The adversary's observations, secret-bearing witness flows and proving-service boundary still need to be specified and related to the implementation.

### Guardian protocol security

The contract checks recovery authority, not the off-chain guardian exchange or the owner's consent. Quorum trust, share handling and recovery-protocol correctness remain separate obligations.

### Upgrade safety

The checked source target is fixed; these proofs do not cover code upgrades or preservation of their assumptions across versions. Upgrade authority, allowed changes and migration/refinement obligations still need a model.

## Other findings

### Signed ciphertext need not describe the change

Native execution demonstrates that authorized grant withdrawals accept supplied ciphertext describing the wrong change or encrypted to another real key, despite a matching separately supplied `enc_pk`. Signature coverage and atomic append therefore do not establish description/encryption binding against an authorized delegate.

### Device change recording has a transaction gap

The examined device path returns change before a separate inbox-backfill submission. Crash-safe recording is not established for that path at the pinned source; this is not an impossibility claim about a different recovery protocol.

### Structural preservation has a finite cost

Permissionless deposits preserve authority records but consume the finite round budget. This makes the distinction between non-corruption and non-griefability concrete: the former result cannot simply be relabeled as availability.

### Reauthorization is an explicit exception

The checked results permit explicit old-key re-enrolment and same-id grant reissue. An unconditional permanent-ban formulation would exclude supported authorization paths, so the theorems track those actual occurrences.

### Signature material does not identify one raw digest

The [native cryptographic audit](cryptographic-assumptions-audit.md#executed-evidence) demonstrates identical key/signature material verifying multiple raw digests in all three schemes, including distinct reduced ECDSA digests. These primitive-boundary witnesses refute universal exact-digest uniqueness, not source-request binding or Passport replay security: no matching source-request preimages or accepted replay were constructed.

### Typed preimages need a canonical layout

The [commitment probes](commitment-binding-audit.md#executed-native-evidence) show that different generic typed-atom lists can encode the same bytes and that low-level byte descriptors accept padding which the public circuit ABI rejects. These are encoding-boundary observations, not SHA-256 collisions or Passport exploits; binding arguments must restrict inputs to the validated layout.

### Partial transactions can preserve complete calls

The [ledger diagnostics](ledger-adoption-boundary.md#partition-and-application-diagnostics) sampled 141 checkpoint-free, unsplit source calls and observed complete calls surviving another segment's failure, while a shared failed segment rolled back its calls. Balancing and both proof checks were disabled with synthetic funding/state, so this is finite evidence for whole-call behavior, not authenticated serialization or a proof excluding partial source states.

### Source acceptance is not native asset acceptance

The [native application diagnostics](ledger-adoption-boundary.md) reject a source-accepted zero-value grant withdrawal at UTXO validation and exercise missing-offer, native-balance and duplicate-nullifier refusals. These observations reinforce the separate asset/adoption obligation; independently seeded later scenarios are not continuations of an applied history containing the rejected call.

### Execution evidence is broader than a proof of refinement

The [full-account comparison](conformance-testing-plan.md#exercised-evidence)
covers all 53 entrypoints with 243 observations and no mismatches. It includes
all 18 withdrawal branches and checks boundary cases: refusal of zero-spend
replay, refusal of a spend beyond the cumulative cap, and a fresh spend after reissuing the
same grant ID. These comparisons do not prove compiler refinement for every
execution, provide a ZK proof, or establish on-chain inclusion.
