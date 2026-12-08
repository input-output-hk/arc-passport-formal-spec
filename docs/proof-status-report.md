# Passport proof status report

The full-account proofs target Passport
[`fc19e471536febb2133f20e817847251622dcdf5`](https://github.com/midnightntwrk/passport/tree/fc19e471536febb2133f20e817847251622dcdf5).
The abstract finalized-ledger and custody model and the earlier corrected
recovery slice have separate scopes. Start at [`Passport.lagda.md`](../src/Passport.lagda.md)
for the Agda source. See [security properties](security-properties.md) for the
proposed promises and [conformance testing](conformance-testing-plan.md) for
comparison coverage and reproduction steps.

## Current state

| Promise | Checked result | Boundary that matters |
|---|---|---|
| [P5′ · Recovery authorization](#recovery-submission-and-finalisation) | Finalisation enacts the actual still-pending submission once its deadline is reached. A ready live device with signing capability can construct a cancellation. | Prior consent is proved in a governed signing history under agreement on the recovery **intent**, with attacker control as the alternative. Two roles need not mean two keys. |
| [P11 · Transaction safety](#composed-local-transaction-safety) | A declared debit identifies a transfer checked against a live device entry or active grant identifier. In one deployment-rooted history, ordered, committed device-authorized calls have distinct signed nonces, as do committed grant spends within one issuance. | Membership does not identify an intended signer. Token origin follows from the joint invocation; exact-request provenance, semantic grant scope and caps need additional agreements. **I‑11.4**, computational unforgeability, is not proved. |
| [P12 · Value integrity](#snapshot-reports-and-movement-accounting) | The finalized-ledger model accounts for individual movements. Complete reports are exact at their snapshot; a fairly serviced scanner eventually publishes each relevant movement. Modeled administrative calls preserve local holdings in the sense detailed below. | Catch-up assumes persistent access. Local holdings means the stored unshielded map and declared asset movements, not an external shielded inventory. Naming and upgrades are not modeled. |

These are results for the stated Agda models, not a proof that a deployed
implementation refines them. The full-account dispatcher, the abstract
finalized ledger, and the earlier recovery-admission model are distinct.

## Proof inventory

### Finalized-ledger accounting and replay

The [finalized-ledger statements](../src/Passport/FinalizedLedgerProperties.agda) prove exact per-account/asset transfer and fee accounting, prefunding of aggregated gross debits, whole-state rejection preservation, and accepted-identifier replay exclusion through intervening finalized steps. Finality and indivisible acceptance are model boundaries; authorization is a supplied decidable policy over the whole transaction and prestate. This is neither native Midnight adoption/refinement nor a cryptographic device/grant authorization theorem; identifier freshness does not exclude a differently identified transaction with similar contents. See the [ledger scope](finalized-ledger.md).

### Snapshot reports and movement accounting

[Movement accounting](../src/Passport/MovementAccountingProperties.agda)
concerns individual ledger occurrences, not only net changes. A transfer has
a sender debit and a recipient credit identified by the transfer's position
in the accepted transaction. Equal transfers and the two legs of a self-transfer
remain distinguishable. A fee is a separate debit of its payer in its own
asset. Rejected attempts contribute no entries.

[Snapshot reporting](../src/Passport/SnapshotReportProperties.agda) answers for
one account and asset at a position in a supplied finalized history, starting
from the balance at that history's opening. Exactness concerns the endpoint
of the selected prefix, not the latest state. An incomplete view can omit
credits and still yield a lower bound **if all relevant debits are covered**.
A missing debit, including a fee, can make even an honestly observed sum too
large. An unknown report makes no numerical claim. These are properties of
the modeled accounting and reporting procedures, not a proof of eventual
synchronization or a theorem about an arbitrary wallet cache.

The [worked report](../src/Passport/SnapshotReportExamples.agda) starts at 10,
pays 3 and a fee of 1, and receives two equal credits of 1. Seeing both credits
and all debits gives 8 at that snapshot; seeing just one credit with certified
debits gives a lower bound of 7. Missing the fee gives no numeric report.
The partial reporter takes coverage evidence as input; the separate reference
classifier can determine it by inspecting the whole model prefix. This does
not assume a partial client can see its missing movements.

**I‑12.2 — Catch-up.** The [sequential scanner](../src/Passport/SnapshotSyncProperties.agda)
has separate jobs to read the next finalized attempt and to publish its scanned
prefix. Every finalized position must eventually remain readable, including
unrelated or rejected attempts: the scanner cannot skip an unreadable position.
It observes all movements in the prefix, although the balance is for one
account and asset. Continued computation and fair scheduling supply poll
and publish opportunities; this is not a selective-view wallet protocol.
These premises do not say that the cursor advances or that a report contains a
movement. The scanner derives coverage from its scanned prefix and emits the
report. A later arrival does not move an earlier target farther from the cursor.
There is no bound on latency, nor a requirement to keep pace with a growing tip.
Every finalized movement for the queried account and asset eventually appears
in an emitted report and remains included in later publications. Once no more
matching postings occur (even a zero fee at the queried key counts), the
scanner publishes a complete prefix covering them all, even if unrelated
transactions continue. The [examples](../src/Passport/SnapshotSyncExamples.agda)
exhibit fair service and actual publication after delayed reads, a rejection,
and an empty history.

**I‑12.3 — Holdings change only through movements.** The [holdings proofs](../src/Passport/HoldingsFrameProperties.agda)
distinguish two models. In local account execution, administrative calls
(including device changes, grant management, encryption-key rotation and
recovery) and refusals preserve the entire unshielded balance map and
declare no asset movements, including shielded movements. The local state
does not contain a complete shielded coin inventory. Separately, a balance
change in the abstract finalized ledger requires a positive posting for the
same account and asset. If transfer debits and credits net to zero there,
the **net** decrease is exactly the fees charged to that payer in that asset;
offsetting payments may still have occurred.
The local result does not imply transfer neutrality for an independently
supplied ledger history. Naming and upgrade transitions are not modeled.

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

The [effect-first theorem](../src/Passport/SpendSafetyProperties.agda) starts
with a particular committed invocation in a joint history and a debit in its
journal. A debit is a declared unshielded send or consumption of a shielded
input, not an entrypoint name. The [movement classifier](../src/Passport/SpendEffectProperties.agda)
recovers the withdrawal and relates its transfer to the singleton signed
request. Creating a shielded coin for another recipient implies an outgoing
withdrawal; creating a coin for this account can instead be part of a deposit
or change. The source funding guard ensures that the shielded payment plus
declared change equals the consumed input value. The payment output uses
the signed qualified coin's color, and any change goes to the account.
The model does not require the witness to return the color named by the
selector. This is gross movement, including payments to self, not net loss.
There is no fee event in this journal.

The [withdrawal theorem](../src/Passport/TransactionSafetyProperties.agda)
distinguishes a live device entry from an active grant identifier computed
from the presented credentials. Neither opaque enrollment identifies an
intended signer. The grant's semantic scope and cumulative cap, including
this spend, require an intended policy opening, agreement for the scope
check, and agreement on spent openings across the prior grant history.
The joint invocation supplies its required tokens. Under agreement on the exact request among
honest signings with the checked key and digest, the key was attacker-controlled
at the spend or an approved honest signing occurred **before** the spend.
Later consent or compromise cannot account for earlier authorization.

Revocation and expiry are checked against the authority actually used. A
later use of a removed device entry needs a subsequent introduction; a later
use of the revoked grant identifier needs a new issuance. A grant with
nonzero expiry cannot authorize a spend at or after expiry in that call's
model context. The grant nonce theorem covers spends of the same issuance.
Device and grant requests are distinct before hashing, as are grant requests
with different identifiers or different issuance stamps. The stamp comparison
takes inequality as input; it is not a replay theorem across every reissuance.
The [device replay theorem](../src/Passport/DeviceReplayProperties.agda)
separates exact requests across arbitrary intervening calls without a hash
assumption: the signed account nonce strictly increases. For either kind of
authority, separating encoded symbolic tokens additionally requires binding
for the pair being compared. This is symbolic authorization, not a probability
bound for generating a fresh unauthorized signature (I-11.4).

### Canonical commitment serialization

The [encoding proofs](../src/Passport/CommitmentEncodingProperties.agda) establish bounded little-endian and fixed-layout roundtrip, octet validity and injectivity under explicit canonical-value conditions, with layouts covering audited commitments and source challenges. A compiled instance of the new encoder matched 36 native/independent digest vectors; universal source canonicality, native refinement and hash binding are not established. The [collision reductions](commitment-binding-audit.md#checked-collision-reductions) derive the spent, object and caller opening premises from an assumed native correspondence, canonical fields and the absence of a collision for the compared pair.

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

[Joint-history recovery](../src/Passport/RecoverySubmissionProperties.agda)
identifies one request checked for two signing roles on every successful local
submission, even one that never finalises. For an enacted submission, the theorem locates the
installing call in the same contract-and-signing history. For each role, under
exact-request agreement in the prefix before that call, its key was controlled
or an approved honest signing issued that request. Finalisation needs no fresh
token and occurs at least the configured window after submission in model time.

The [intent ceremony](../src/Passport/RecoveryIntentProperties.agda) separates
what a role approves (account, three keys, next epoch, current nonce and upper
time bound) from what the signer adds (two commitments and a grind nonce).
Every signing in this ceremony has earlier consent for that role and intent.
For a role whose key is honestly owned in the model, prior consent permits
symbolic signing of the exact request of a checked submission. This does **not** infer consent from an accepted signature
or show that the native wallet followed the ceremony; see the
[wallet signing boundary](cryptographic-assumptions-audit.md#native-scheme-analysis).

The [governed approval proofs](../src/Passport/RecoveryApprovalProperties.agda)
apply to every committed submission in the governed history, even if it is
never finalised. For a finalisation they apply to the particular submission
that installed the enacted record. In either case only the history before
submission counts. Assume that earlier honest issuances with the checked key
and digest agree on the semantic intent. For each distinct role key, either
the key was attacker-controlled at submission or that role consented to the
matching intent before signing. With a shared key, the same control-at-submission
alternative applies. On the honest-signing branch, the ordinary policy yields
consent by the signing role; the stronger shared-key policy yields both role
consents before the same signing. Neither identifies two independent people.

[Ready-device cancellation](../src/Passport/RecoveryCancellationProperties.agda)
is a positive local execution result for all three device schemes. Given
well-formed inputs and state, live entry membership, sufficient counter
capacity, successful primitive computations and a signature that verifies
for this cancellation, the dispatcher commits and clears the pending record.
The [constructive veto proofs](../src/Passport/RecoveryVetoProperties.agda)
build the call arguments rather than assuming someone supplies a signed
cancellation. Each produces a committed dispatcher transition setting the
pending flag to false, the entry and deadline to zero, and the pending key
to the primitive's result for multiplication by zero (not a separate group
identity theorem). Besides a live credential and the ledger prerequisites,
Jubjub needs a signing capability and a usable grind nonce for its commitment;
K256 needs an ECDSA signer and a computed envelope digest; P256 needs an
available WebAuthn authenticator for the challenge and registered policy.
The model does not derive these capabilities from possession of a public key.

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

The [P12 report and scanner](#snapshot-reports-and-movement-accounting) operate
on the abstract finalized history. They do not model how a wallet authenticates
a data provider’s history, obtains viewing material, or decodes native fees.
An exact answer being enabled in the earlier custody model does not by itself
guarantee that a client publishes it.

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
