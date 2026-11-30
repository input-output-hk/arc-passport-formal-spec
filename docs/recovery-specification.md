# Recovery authority-replacement specification

## Status and objective

[`Passport.AccountRecovery.contract`](../src/Passport/AccountRecovery.lagda.md)
is the intended authority-replacement contract for the recovery slice. Its
`Chain` instantiates [`Contract.Admissions`](../src/Midnight/ContractDSL/Contract.lagda.md)
from the [contract specification DSL](contract-specification-dsl.md). These traces
allow arbitrary submission times, ordering, and certificate build views. They
include accepted and rejected steps and make no wallet assumption.
The theorems are checked under `--safe --without-K`; start at
[`Passport.lagda.md`](../src/Passport.lagda.md).

The same assembly exposes the historical comparator `assemble sourceShaped`,
which increments the epoch and retains device entries. `contract` selects
corrected finalisation and replaces the set. Epoch increment alone does not
revoke a planted future-epoch entry. The corrected contract covers the device-authority
subset of [P5′](security-properties.md#p5--recovery-driven-authority-replacement).
Authentication intent, concrete-model refinement, grant authority, resource
replacement and deployment remain outside its scope. The [recovery assurance page](conformance-recovery.md)
distinguishes checked proofs, simulator evidence, and the separate pinned
full-account model.

### Reference versions and evidence

The manual source-review pin is Passport
`d3152081c35bb151d8fbf4fdfced0e23afa256a2`:

- [Device authentication](https://github.com/midnightntwrk/passport/blob/d3152081c35bb151d8fbf4fdfced0e23afa256a2/contract/contracts/account.compact#L839-L915).
- [Device enrolment and future-epoch commentary](https://github.com/midnightntwrk/passport/blob/d3152081c35bb151d8fbf4fdfced0e23afa256a2/contract/contracts/account.compact#L1273-L1353).
- [Recovery-session publication](https://github.com/midnightntwrk/passport/blob/d3152081c35bb151d8fbf4fdfced0e23afa256a2/contract/contracts/account.compact#L2689-L2780).
- [Recovery submission, cancellation, and finalisation](https://github.com/midnightntwrk/passport/blob/d3152081c35bb151d8fbf4fdfced0e23afa256a2/contract/contracts/account.compact#L2796-L2920).

These circuit bodies and their authentication/challenge helpers match the
earlier execution pin `5d12798321d3daba37b1da90162ee1468daf38a6`. The review did
not execute `d3152081` or extend the slice to P-256/WebAuthn or caller-bound
grants. See the
[simulator setup](conformance-recovery.md#reproduce-simulator-comparisons) for
the distinct execution and repair inputs.

## Scope and architecture boundary

The model covers one account after bootstrap, at the account custody contract's
authority boundary. The signature challenge domain is explicit; it is separate
from the logical account identity used in admission.

The supplied initial ledger is an arbitrary represented `AccountLedger.State`.
The model does not construct bootstrap or impose a global state-validity or
reachability predicate. This retains initially pending recovery and unsafe old
device sets. Readiness guards determine positive execution; `Safe` is the
initial premise for authority preservation, while accepted resetting finalisation
needs only its existing safe-pending-successor premise. These conditional claims
must not be read as a bootstrap invariant or a deployment theorem.

Readiness is a model-level condition, not a complete concrete-input criterion:
the submission `post_epoch` cast, ABI widths, curve interpretation and
build-error/time-refusal distinction have explicit
[correspondence limits](conformance-recovery.md#ledger-primitive-boundary).
These are not hidden global state assumptions.

This is the recovery-relevant slice of the account, not a separate deployed
contract. It includes recovery submission, cancellation, finalisation,
recovery-session publication, device enrolment/removal, and representative
ordinary device-authorised operations that interfere with nonce or credential
state. Ordinary encryption-key rotation does not require recovery.

Guardian reconstruction, contact discovery, human consent, prover privacy,
native asset settlement, fee availability, and wallet synchronisation are
outside this slice. The device-authority claim does not exclude scoped grants
or every other account-spending authority.

Program evaluation proposes effects. Admission validates and commits those
account effects in one atomic segment with no checkpoint between them. This
atomicity does not establish rollback for fees or other guaranteed/successful
segments on Midnight. Adversaries can construct and schedule transactions
without using an honest wallet.

## Threat model and assumptions

The adversary may:

- Know a currently enrolled device's secret key.
- Invoke operations that this device currently authorises, including enrolment of
  arbitrary opaque entries.
- Construct its own transactions, replay requests, and use fresh signatures.
- Choose transaction ordering and submit permissionless finalisation.

For authority exclusion, the legitimate recovery authority and successor device
key remain uncompromised even if the old device is compromised. The theorems fix a
`Compromised` key set and assume key-entry separation: equal `deviceEntry`
encodings in the challenge domain imply equal keys, even across different epochs
and counters. The theorems do not prove collision freedom.

[`TracePolicy`](../src/Conformance/RecoveryAuthorityDefinitions.agda) requires
`TransactionPolicy` at every step of the subsequent trace, including rejected
steps. At each step, the certified input must satisfy `InputPolicy`. Every opaque
enrolment entry must exclude compromised-key encodings at every epoch and counter,
regardless of who authorised it. Every recovery submission must select an
uncompromised successor device. Admission does not enforce this hypothesis.

The model exposes signature equations and the stated key-validity guards, not
an authentication-intent or human-consent theorem. Interpreting these checks
as authentication requires a concrete cryptographic interpretation, including
the key-validity and ownership assumptions.

The chain supplies authenticated account identity and time, atomic finalised
account-effects segments, and the stated operation-specific admission/conflict
rules. Rejected segments leave the modelled committed account state unchanged;
fees and effects outside that segment are excluded. Scheduling occurs between
atomic account transitions, with no adversarial interleaving inside one.

No fairness or eventual inclusion is assumed for safety. Positive recovery
behaviour is conditional on submission/admission of the eligible operations, not
a guarantee that every adversarial run eventually recovers.

A recovery quorum capable of reconstructing the recovery authority can pass its
cryptographic gate. Human-consent claims require additional trust assumptions;
the on-chain model cannot certify an off-chain guardian conversation.

## State and representations

| Component | Role |
|---|---|
| Challenge domain | Bind credentials and authorisations to the account address |
| Device epoch | Select the active credential generation |
| Device-entry set | Membership, including dormant entries in the source-shaped variant; replaced by a successor singleton in the corrected variant |
| Device count | Represent lifecycle guards, not a proof of usable authority |
| Authorisation nonce | Bind fresh operations and recovery submissions |
| Recovery public key | Identify the current submission authority |
| Optional pending record | Store successor entry, successor recovery key, and earliest finalisation time |
| Recovery-publication status | Represent invalidation of the published recovery material |
| Veto-window parameter | Determine the delay from the signed upper time bound |

Chain time is a parameter of admission, not an account-state field.
Round counters are retained because the operations read and update them.

The slice's jubjub entry primitive derives a commitment from the challenge
domain, key, epoch, and use counter. As in the circuit, enrolment treats the entry
as opaque and neither inspects nor constrains its preimage.

Submission provenance belongs to a history relation or ghost instrumentation,
not fictitious public storage. In particular, the pending record need not acquire
an implementation-visible identifier merely to make cancellation proofs easy.
Use an execution occurrence to distinguish a cancelled submission from a later
accepted submission with similar contents.

The model uses natural arithmetic and enforces selected Compact field limits on
bounded writes. The
[primitive boundary](conformance-recovery.md#ledger-primitive-boundary)
identifies the casts and ABI bounds that remain correspondence premises.

## Operations and concrete transition requirements

### Submit recovery

Check that no recovery is pending, the supplied expected epoch and nonce match
current state, and the relevant keys are valid. Verify the current recovery
key's signature and the successor device's co-signature over the same bound
challenge. Bind account, successor device, successor recovery key, post-recovery
epoch, current nonce, and signed upper time bound. The successor recovery key must
differ from the current recovery key.

Require chain admission time to be at most the signed upper bound. Record the
successor entry at the next epoch and initial use counter, successor recovery
key, and deadline equal to the signed upper bound plus the veto window.

Submission advances the round and leaves device authority and `auth_nonce`
unchanged. The pending record prevents another submission until cancellation or
finalisation.

### Cancel recovery

Require a live device authorisation and an existing pending record. Device
authorisation rolls the caller's entry and advances the nonce. Clear the pending
record without rotating the recovery key or removing the published recovery
material. If any check fails, all proposed effects roll back.

Cancellation has no deadline check. A cancellation after the deadline can still
be admitted if it precedes finalisation in chain order.

### Finalise recovery

Require a pending record and chain time greater than or equal to its deadline.
Finalisation is permissionless and requires no fresh recovery or device signature.
It rechecks the pending recovery key's validity, increments the epoch, installs
the pending successor entry, sets the device count to one, replaces the recovery
key, invalidates the published recovery vector, clears pending state, and advances
the authorisation nonce and round.

The source-shaped variant uses `devices.insert(pending_entry)` without clearing
existing entries. Setting `device_count` to one does not change membership.
The corrected variant resets the set before inserting the successor.

Finalisation does not require the current nonce to equal the nonce at submission.
Its authority comes from the accepted pending record. Ordinary device activity
can advance the nonce while recovery remains pending.

### Publish a recovery session

This device-authorised operation rotates the recovery key and published recovery
material. A pending recovery blocks publication, so its record cannot survive
an unrelated replacement of its authorising recovery key. The model carries the
session, `phi`, and wrap payload and retains the publication guards. It does not
model guardian reconstruction.

### Device and ordinary operations

Enrolment accepts an opaque derived entry and requires live device
authorisation. The circuit does not enforce the client's current-epoch
derivation obligation, so the slice permits future-epoch entries.

[`doAddDevice`](../src/Conformance/Recovery.agda) checks that the entry is
absent, inserts it, reads the device count, then writes its checked `Uint<8>`
increment. The journal records these four operations separately. If the count
write overflows, the insertion does not commit. The model omits Compact's
[`disclose` annotation](contract-specification-dsl.md#disclosure);
it makes no information-flow claim for that annotation.

Removal acts on a literal set entry, with the source's count and
surviving-authorising-device checks. Do not turn removal of one entry into
revocation of every entry associated with a key.
Removal and successor installation also use primitive ledger operations, with
explicit device-count writes. Application combinations are ordinary `Program`
helpers; the remaining representation and correspondence limits are listed at
the [ledger primitive boundary](conformance-recovery.md#ledger-primitive-boundary).

Ordinary authorised operations roll a credential and advance the nonce without
automatically cancelling pending recovery. The slice models representative
interfering operations; omitted operations are not proved non-interfering.

## Intended properties

### Submission provenance and binding

**Intended property:** every recovery finalisation enacts a pending record created by an accepted
submission authorised under the recovery authority current at that submission,
with successor possession and the required account/key/state/time bindings.
The record has not been cancelled or replaced in between.

**Status in this slice: local evaluation and admission only.**
`submission-provenance` states the signature equations, bindings, readiness
guards, and exact state and journal for successful local evaluation.
`submission-commits` establishes admission under its readiness and time premises.
`finalisation-provenance` gives the exact state and journal for enacting the
pending record. Because the slice starts with a supplied post-bootstrap state,
it does not establish whole-history submission provenance. The separate
[full-account occurrence theorem](../src/Passport/AccountRecoveryOccurrenceProperties.agda)
uses deployment-rooted source histories instead.

### Timing and cancellation safety

No finalisation commits before the recorded deadline. Equality is sufficient.
Given a submission at chain time `t`, accepted upper bound `u`, and window `v`,
`t <= u` and `deadline = u + v` imply the required minimum delay under the stated
non-overflow assumption.

Cancellation prevents that submission occurrence from being enacted. A subsequent
valid submission creates a separate obligation. After the deadline, cancel-first
and finalise-first executions must both be accounted for, with later operations
checked against the resulting state.

**Status in this slice: local deadlines, cancellation and immediate replay
checked.** [`RecoveryExecution`](../src/Conformance/RecoveryExecution.agda)
checks deadlines for both explicit journals (`submission-deadline`,
`finalisation-deadline`) and actual accepted transactions, including those built
against stale views. `cancellation-clears` and `cancelled-finalisation-rejected`
show that gated cancellation clears pending state and that an immediate
finalisation is rejected. The rejection results also cover pending or stale
submissions (epoch or nonce) and immediate replays. The scenario suite exercises
both cancellation/finalisation orderings.

### Authority replacement

Immediately after finalisation, the successor is the sole device authority.
Until a subsequent authorised enrolment, another key cannot gain device authority
from a retained, duplicated, or future-epoch entry installed before finalisation.

This is stronger than stale-signature rejection. An old adversarial device may
know its key and sign a fresh request at the current nonce. The property must
exclude that request through authority state, not through a no-forgery assumption.

**Status: corrected-model trace exclusion checked in
[`RecoveryAuthority`](../src/Conformance/RecoveryAuthority.agda) under the
[threat-model premises](#threat-model-and-assumptions).**
`accepted-recovery-trace-exclusion` starts with an actual accepted resetting
finalisation and a safe pending successor, even if the old set is unsafe. It
excludes compromised device authority at every counter after any finite
subsequent admission trace satisfying `TracePolicy`.
`trace-compromised-call-impossible` starts from `Safe` and rules out successful
gated evaluation under a compromised presented key after such a trace.

### Rejection preservation

Rejected submission, cancellation, finalisation, and device operations preserve
committed account state. This includes tentative credential consumption or nonce
increments performed before a later assertion fails. Reuse the DSL's atomicity
result rather than assuming separate ad hoc rollback rules.

**Status: checked at actual admission.** `rejection-is-atomic` in
[`RecoveryExecution`](../src/Conformance/RecoveryExecution.agda) binds the
existing DSL atomicity theorem. The harness also executes late-abort rollback
cases; it does not replace the theorem with a simulator-only rollback rule.

### Positive execution

An authorised, uncancelled pending recovery can finalise at or after its
deadline when admitted. Finalisation requires no device or recovery signer.
The successor can then authorise a representative operation.

This prevents vacuous safety by universal rejection. It does not imply eventual
recovery on every run, immediate spendability of assets, recovery of private coin
data, or fairness of transaction inclusion.

**Status: checked under explicit readiness premises.** `positive-recovery`,
`submission-commits`, `finalisation-commits`, and `successor-authority` in
[`RecoveryExecution`](../src/Conformance/RecoveryExecution.agda) give successful
recovery and successor membership. `positive-rotation` and `rotation-commits`
cover representative encryption-key rotation and its admission. Readiness
specifies the signature equations, key validity, finite-width bounds, and chain
conditions used to derive successful evaluation. Rotation retains a concrete
counter-width premise that the natural-counter model does not enforce.

## Reachable future-epoch counterexample

In the source-shaped variant, a device key `A` enrolled at epoch `e` can use
ordinary enrolment to plant an opaque commitment for `A` at `e + 1`. The entry
stays dormant until a legitimate recovery advances the epoch. Finalisation
installs the distinct successor `S` and retains the planted entry. `A` can then
present a fresh authorisation at the current nonce without re-enrolling.
The corrected model keeps only `S`, removing the planted entry while leaving
the successor's ordinary operations available. See the [executed case](conformance-recovery.md#earlier-source-counterexample)
and the distinct [stamped-map repair](conformance-recovery.md#concrete-repair-boundary).

## Protocol and observation boundary

The DSL exposes the account through `Contract` and `Protocol.toProtocol`.
Certified transactions do not supply the authentication, ZK, or blockchain
resources needed by a recovery resource-replacement theorem.

Internal proofs may track submission occurrences and authority in state. An
interface observer instead sees only the requests it supplies, public chain
observations, and outcomes. An observer can test the future-epoch strategy by
planting an entry, observing finalisation, trying a fresh request with the old key,
and reporting its outcome. A history-dependent observer needs state;
`monitorᴹ` by itself accumulates a predicate on request/response pairs.

The upstream `PrHit` measures completed-run hits at activation boundaries;
it does not count a hit followed by divergence the way a prefix-reachability
predicate would. Finite trace invariants do not rely on observing termination
and give no progress guarantee. Observable claims may transfer under suitable
resource emulation; transporting internal state safety additionally requires
an observation-adequacy argument. No recovery UC replacement or such transfer
is established here.

## Acceptance scenarios

| Scenario | Required observation or obligation |
|---|---|
| Valid submission, eligible finalisation, successor use | Successful non-vacuous recovery with no finalising signer required |
| Finalise before, at, and after deadline | Reject before; permit equality and later eligible calls |
| Cancel before finalise | Clear that pending submission and prevent its enactment |
| Cancel after deadline but before finalise | Permit cancellation under the pinned semantics |
| Finalise before old-device cancellation | Recheck cancellation against post-recovery authority; the corrected model excludes old authority |
| Cancel then replay old submission | Reject the stale authorisation; separately allow a freshly authorised submission |
| Ordinary device use while pending | Advance nonce without silently invalidating the pending record |
| Publish session while pending | Reject and roll back the complete operation |
| Wrong account, key, epoch, nonce, or time bound | Reject under the relevant binding and chain assumptions |
| Failed operation after tentative credential roll | Preserve committed account state |
| Future-epoch enrolment followed by recovery | Source-shaped counterexample; corrected-model exclusion |
| Ordinary encryption-key rotation | Remain available without invoking recovery |

Use the [reproduction instructions](conformance-recovery.md#reproduce-simulator-comparisons)
to run this finite comparison.
The [original implementation plan](https://github.com/input-output-hk/arc-passport-formal-spec/blob/ee3f03062c8a455bc321c4a3518380b642152237/docs/recovery-specification.md#implementation-order-and-completion-criteria)
is archived.
