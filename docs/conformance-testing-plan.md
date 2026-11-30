# Conformance testing

Status: full-account local execution comparison against pinned Passport `main`,
plus the earlier custody/recovery DSL and monitor work. These have distinct
targets and proof boundaries. The [spike report](conformance-spike.md) and
[recovery assurance](conformance-recovery.md) retain the historical evidence;
they are not evidence about the newer target.

## Pinned-main full-account execution

Target: [`fc19e471536febb2133f20e817847251622dcdf5`](https://github.com/midnightntwrk/passport/tree/fc19e471536febb2133f20e817847251622dcdf5),
the latest fetched `main` when this work began.
[`passport-main-pins.json`](../conformance/harness/passport-main-pins.json)
records the source, generated artefacts, loaded dependency trees and Compact
0.35.0 identities. The runner checks the constructor plus the exact exported
impure-circuit surface and fails on pin or surface drift.

### Reading route and scope

Use [`Passport.agda`](../src/Passport.agda) for source navigation and the
[proof status report](proof-status-report.md) for checked claims and assumptions.
This document records implementation pins, exercised comparisons and reproduction,
not a second theorem inventory.

[`full-main.ts`](../conformance/harness/full-main.ts) independently runs the
generated constructor/circuits with production witnesses, the compiled Agda
account evaluator and the concrete formal VM, then compares their observations.

The full-account evaluator describes local source execution, including immediate
time/context reads and native asset descriptions. It is not an extension of
the recovery slice's certified-transaction admission API: `Account.Transition`
does not certify a delayed on-chain replay. The earlier `Program`/`Contract`
admission theorems therefore do not automatically apply to this new relation.
The wrapper's structural determinism and rejection atomicity must not be read
as circuit-specific invariants or native transaction-semantics evidence.

The [ledger-adoption boundary](ledger-adoption-boundary.md) specifies a complete
source-call/segment projection and unverified context, asset, ordering,
partial-application and finality obligations. The
[VM-only scenario](../conformance/harness/ledger-adoption-smoke.mjs) and
[its evidence](../conformance/ledger-adoption-evidence.json) cover sequential
constructor/deposit transcript replay, stale-order rejection and host-supplied
context. Both deposit transcripts are guaranteed-only; that scenario does not
exercise ledger application.

The separate [partial-execution runner](../conformance/harness/ledger-partial-execution.mjs)
and [diagnostic evidence](../conformance/ledger-partial-execution-evidence.json)
record 141 unsplit, checkpoint-free source partitions across all 52 runtime
entrypoints and 513 transaction attempts: 417 reached real `LedgerState.apply`,
with 192 successes, 105 partial successes and 120 failures; 96 were refused
before application. The 87 schedules include reordered/stale inbox and grant
calls, segment rollback, native balance/nullifier failures and 12 actual
sender/receiver compositions. Complete calls survived failure in another
segment; calls in a shared failed segment rolled back together.

These are **disabled-validation diagnostics**: balancing, native-proof and
contract-proof checks were false; transaction-signature and limit checks stayed
enabled. Proof-erased transactions, undeployed operations and synthetic
funding/state are not authenticated adoption. The result's `successfulSegments`
Boolean name is not trusted: raw maps, native Ok/Err text and state/effect deltas
are retained, including observed true-for-failure values. Full validation
remains blocked by denied official SRS/proving-resource access; the isolated
platform probe is not rerun while that access remains blocked.

### Deployment-rooted local histories

[`AccountLifecycle`](../src/Passport/AccountLifecycle.agda) instantiates the generic
[`Lifecycle`](../src/Midnight/ContractDSL/Lifecycle.agda) interface for finite
deployment-rooted local histories. Known runtime calls retain accepted and refused
outcomes; constructors and unknown names are not runtime trace steps. A trace
from an arbitrary state alone is not deployment-rooted.

The fixed identity supplies `Context.self`; each environment supplies time,
caller and coin witness without honesty, monotone-time, security or fairness
assumptions. These are not ledger-adoption traces. See the
[framework claim and limits](proof-status-report.md#local-execution-and-history-framework)
and the source definitions for the deployment/input/observation boundary.

### Symbolic signing and adversarial histories

[`SymbolicSigning`](../src/Midnight/ContractDSL/SymbolicSigning.agda) models trusted
abstract approvals, permanent compromise and reusable key/message tokens.
[`AdversarialLifecycle`](../src/Midnight/ContractDSL/AdversarialLifecycle.agda)
interleaves signing and contract calls;
[`AccountSecurity.Histories`](../src/Passport/AccountSecurity.agda) derives required
tokens from actual source verification gates, including valid signatures in
refused calls. Invocation requires availability, not acceptance or live authority.

The [provenance inventory](proof-status-report.md#symbolic-signature-provenance)
states the checked results and request-agreement premises. This is an ideal signing
interpretation, not native cryptographic realization, human consent or a
distributional comparison.

### Contract-level authorization evidence

#### Authorization statement map

The [authorization inventory](proof-status-report.md#composed-local-transaction-safety)
and following device, grant and recovery entries give the checked claims and
their source statement links. [`Passport.agda`](../src/Passport.agda) gives the
import order; this comparison plan does not maintain a parallel statement map.

The [composed claim](proof-status-report.md#composed-local-transaction-safety)
concerns committed **local** withdrawals, not adoption-level P11.
The status report records its distinct replay boundaries and opening,
token-availability and trace-agreement premises. The
[cryptographic audit](cryptographic-assumptions-audit.md) records native digest
ambiguities and realization obligations; finite comparison discharges neither.

#### Native execution evidence

A compiled native authorization audit exercised **231 calls**: a 225-fixture
conformance corpus plus six represented-state cumulative-cap boundaries
(equality and one above, for each curve). All **147 extracted signature tokens**
matched successful native verification equations or ECDSA checks over their
source-computed digests; complete outcomes, states and effects matched the fixtures.
The six added cap cases are synthetic represented states, not claimed reachable
grant histories. The audit made 3,437 primitive calls. The current full
correspondence corpus separately covers all 53 entrypoints with 243 observations
and zero mismatches; its totals are recorded below.

These results do not authenticate environment time, callers or coin witnesses,
establish guardian consent, model human approval, prove fairness, or bridge local
execution to ledger adoption. No such assumptions are silently added.

Focused replay smoke exercised 57 expected production-runtime outcomes, including
nine accepted-first/refused-repeat pairs: append-inbox, encryption-key rotation
and unshielded withdrawal on each of jubjub, k256 and P256. The
immediate-refusal claim and entry-separation premise are in the
[status report](proof-status-report.md#immediate-device-replay-refusal).

Focused ordinary-removal smoke exercised 21 circuit calls plus three constructors
across the same schemes. Each sequence removed an enrolled target (stored count
2 to 1, rolled caller retained), accepted an unrelated rotation, refused use of
the removed opening, explicitly re-enrolled that entry, then accepted its use.
The source-removal claim and reintroduction boundary are in the
[status report](proof-status-report.md#ordinary-device-removal).
Both smokes used the pinned implementation and production signing/witness
fixtures; neither is an Agda/native comparison, ZK proof or ledger-adoption proof.

Semantic grant-scope smoke exercised 120 production-runtime calls (75 accepted,
45 refused) across all three schemes and withdrawals, with no native/model
outcome mismatches or primitive failures. Cases covered intended recipient
pins, wrong assets/recipients, altered kind/maximum openings, oversized shielded
coins, unrestricted policies and refusal of an absent external caller under
a pinned-caller policy. Accepted transcripts and formal VM stacks matched.
The runtime context API did not supply a present contract caller: successful
pinned-caller and wrong-present-address transactions were not exercised.

Grant-confinement smoke exercised nine accepted withdrawals and nine replay
refusals across all schemes and withdrawal classes. Each account had two
devices, published and pending recovery, and two grants; all 19 authority cells,
the other grant and the executing grant's authority fields were preserved.
Nonce/spent and round advanced, public balance debits or shielded input/output
effects occurred, and shielded change appended to the inbox. All nine accepted
withdrawal transcripts matched the formal VM; refusal states rolled back.
These finite pinned-runtime checks support the
[`scope`](../src/Conformance/FullAccountGrantScopeProperties.agda) and
[`confinement`](../src/Passport/GrantConfinementProperties.agda) statements,
not universal refinement, ZK verification or ledger adoption.

Historical grant-replay smoke exercised 54 calls (42 accepted, 12 refused)
using production runtime/signers, the model harness and independent formal VM.
For each scheme, positive and zero-value unshielded grant withdrawals were
accepted, followed by a deposit and a freshly signed spend, then refused
replays of the original request and of its signature with the current spent
opening. Zero-value spends advanced nonce from 0 to 1 to 2. Outcomes, accepted
ledgers, checked assertion messages and VM stacks had no recorded divergence.
Positive identical replay failed the spent-opening check; with a current
opening the old signature failed verification. Zero-value k256/P256 replay
failed signature verification; jubjub hit the challenge Field-range guard
before the signature equation. These are refusal observations, not evidence
that every replay reaches the signature assertion or that the
[`replay theorem`](../src/Passport/GrantReplayProperties.agda)'s concrete
signature-token realization premise has been established.

The cryptographic audit exercised eight positive native primitive/equation
observations, valid k256 and WebAuthn wrapper controls, a changed-WebAuthn-
challenge rejection, and an actual signed device call followed by refused
verbatim replay. The same key/signature verified distinct raw digests,
including distinct reduced ECDSA digests; no corresponding source-request
preimages or Passport replay were demonstrated. Full constructions and
boundaries are in the [audit's executed evidence](cryptographic-assumptions-audit.md#executed-evidence).

The [commitment-binding audit](commitment-binding-audit.md#executed-native-evidence)
records 66 native boundary observations: 36 digest agreements, 25 expected
rejections and five normalization/ambiguity/domain observations. A source-literal
inventory checks all 61 application prefixes for distinctness and independently
recomputes all 46 hashed prefixes. These probes exercise canonical widths,
endianness/ranges, caller absence, nested commitments and generic encoding
ambiguity, not universal serializer correctness or ledger admission.
The exact executable and output are retained externally; the audit states
the reproduction limits.

A compiled Agda executable calling `CommitmentEncoding.encodeAtoms` emitted 36
canonical byte vectors; SHA-256 of those actual bytes matched freshly exercised
native and independent-TS digest vectors. The native boundary probe also passed
all 66 rows. See the audit's
[changed-path smoke](commitment-binding-audit.md#serialization-verification-and-changed-path-smoke)
for retained source, inputs and comparison artifacts, and the
[status report](proof-status-report.md#canonical-commitment-serialization)
for the checked encoder claim. The digest-vector comparison does not inspect
native internal SHA input bytes or establish universal correspondence.

The durability/binding probe exercised 123 native observations across both
shielded destination paths and all three schemes, with production signatures
and X25519/HKDF/AES-GCM. Controls included correct encryption, exact spends,
stale-key refusal and replay preservation. Authorized grant withdrawals accepted
wrong-change ciphertext and ciphertext for another real key; device withdrawals
returned change before separate client inbox backfill. These are
[counterexample findings](proof-status-report.md#other-findings), not on-chain
attack or impossibility results.

### Local history invariants

The [status report](proof-status-report.md#grants-map-mutation-effects) owns the
source/history claim inventory, including spending, revocation, accounting and
restricted outsider preservation. Focused native/model evidence remains separate:

| Focused comparison | Recorded coverage |
|---|---|
| Issuance-scoped spending | 36 observations, six issuance episodes, all three schemes; exact caps, above-cap refusals and reissue |
| Revocation/recovery exclusion | 22 observations, 63 counter comparisons and five rollback refusals; positive reissue/re-enrolment controls |
| Unshielded accounting | 42 scenarios across all three schemes |
| Restricted outsider preservation | 15 reachable observations, including the excluded bootstrap/finalisation boundaries |

These finite comparisons do not establish native ledger adoption, snapshot
reporting, availability or fair progress.

### Concrete execution comparison

The harness checks complete ledger state and outputs, exact refusal classes
and assertion messages, ordered ledger/context observations decoded from
implementation-produced VM operations, declared assets, recipients, shielded
commitments/nullifiers, Zswap descriptions and observed `held_coin` witnesses.
Original native VM transcripts are replayed with their caches and gas checks;
the separate one-op observation pass clears caches only to expose reads.
Constructor queries are captured from actual execution, with default-field
allocations distinguished from circuit assignments. No model-generated journal
is substituted for a concrete transcript.

[`VMConcrete`](../src/Conformance/VMConcrete.agda) supplies canonical
little-endian atom semantics; the compiled `VMMain` executes the original
concrete instruction sequence without calling the native opcode interpreter.
Every resulting VM root and strength flag is compared with native VM replay.
Map entry order alone is normalized.

The runtime's `createZswapOutput` also registers commitment/output-index pairs
**outside** VM execution. These are captured separately: all other context
fields must remain unchanged, and the complete before/after index maps must
equal the registrations derived from the model's independently computed
output commitments. They are neither discarded from comparison nor credited
to VM replay. This checks local descriptions, not Merkle qualification or
asset ownership.

### Exercised evidence

The integrated run of the working tree reported:

| Measure | Result |
|---|---:|
| Constructor and impure circuits | 53 |
| Concrete/model observations | 243 |
| Entrypoints missing successful or refused cases | 0 |
| Divergent observations | 0 |
| Fine-grained primitive calls | 1845 |

Cases cover bootstrap, all three authentication arms, device lifecycle, inbox,
unshielded custody, shielded exact/change sends to keys and contracts, grant
issuance/revocation/generation/expiry, recovery and post-recovery old authority.
All 18 scheme × authorization × withdrawal-destination branches have accepted
and refused cases. The 129 accepted and 114 refused observations include, for
each scheme, a zero grant spend advancing nonce without changing spent total,
wrong-asset refusal, intervening device activity before zero-spend replay
refusal, cumulative-cap refusal after exactly 31 units of historical spending,
and a fresh spend after same-id tombstone reissuance.
Maximum-epoch/use-counter cases are explicitly synthetic represented states,
not claimed to have been reached by executing billions of transitions.
The JSON report records actual calls, signatures, witnesses, states, effects
and transcripts; signatures are not made deterministic by replacing production
signers. This is finite execution evidence, not universal equivalence.

Persistent SHA-256 and typed fixed-width preimage encoding are implemented
independently in [`independent-hash.ts`](../conformance/harness/independent-hash.ts),
including coin commitment/nullifier recipes used by the model backend.
The k256 published device-entry vector and integer/field/byte-width boundaries
have separate regression checks. Elliptic-curve arithmetic, signature
verification and Poseidon remain explicit runtime primitive dependencies.
The executable transport is non-`--safe`; the model and property modules
retain `--safe --without-K`.

### Reproduce and remaining boundary

Use a checkout of the exact target, its lockfile-installed dependencies, and
Compact 0.35.0 generated artefacts. Set `FULL_IMPL_DIR` to that checkout's
`contract` directory and `FULL_COMPACT_DIR` to the compiler directory. Then,
from the specification checkout:

```sh
env LC_ALL=C.UTF-8 pagda --useUntracked false check \
  src/Conformance/FullAccountMain.agda -- \
  --compile --compile-dir=_build/full-account +RTS -M3G -H1G -RTS
env LC_ALL=C.UTF-8 pagda --useUntracked false check \
  src/Conformance/VMMain.agda -- \
  --compile --compile-dir=_build/formal-vm +RTS -M3G -H1G -RTS
export FULL_MODEL_BIN="$PWD/_build/full-account/FullAccountMain"
export FORMAL_VM_BIN="$PWD/_build/formal-vm/VMMain"
export FULL_REPORT="$PWD/_build/full-account/report.json"
"$FULL_IMPL_DIR/node_modules/.bin/tsx" conformance/harness/full-main.ts
"$FULL_IMPL_DIR/node_modules/.bin/tsx" --test \
  conformance/harness/independent-hash.test.ts conformance/harness/vm-formal.test.ts
```

`FULL_CAPTURE_ONLY=1` is implementation capture **without** model conformance;
it must not be reported as agreement. The full-account wire is `full-v1`,
not the recovery monitor's `monitor-v1` or its Haskell/C ABI.

Compilation with `--skip-zk --feature-zkir-v3` and local runtime execution
succeeded. Full key generation and the local proof server could not fetch
`https://srs.midnight.network/bls_midnight_2p10`: sandbox policy returned
“Approval required for srs.midnight.network:443.” The cache was empty.
The local node became healthy, but that is not proof generation, asset
authentication or transaction admission evidence.

Still outside this evidence: universal Compact-to-Agda refinement, a proof
that the pinned WASM implements the formal VM semantics, authenticated native
effects and ZK/on-chain execution. The npm WASM package supplies no source
`gitHead`; its binary identity is pinned, not its source correspondence.
Historical recovery pins and the enrolled gate lock remain unchanged.

## Recovery-slice comparison

The earlier custody/recovery slice has a separate
[assurance and reproduction route](conformance-recovery.md), including the
source/repaired pins, repair boundary, enrolled repeatable gate and recorded
results. Its corrected-contract recovery-admission theorem and assumptions are
described in [checked formal scope](conformance-recovery.md#checked-formal-scope);
they do not transfer to the full-account local `Transition` relation.

The slice uses two complementary oracles:

- **Execute and compare:** run the implementation and compiled model with the
  same calls and signer bits; compare verdict, abort code, signature material,
  post-state up to collection order and the unread bit stream.
- **Check an observation:** the
  [runtime monitor](conformance-recovery.md#runtime-transition-monitor) decides
  whether the supplied initial state, raw invocation or frozen candidate,
  observed outcome and final state match the model. This needs no control over
  wallet randomness. Raw-candidate validation re-executes the claimed journal
  against its build state before certified admission; it is not ZK verification.

`Conformance.Coins` supplies external bits to the protocol coin calls. Injectable
signer draws make the implementation deterministic under the same stream; the
original spike consumed about 145 k bits per 40-step run, bit-exactly on both
sides. Uncapturable randomness can instead remain an opaque implementation
witness verified by the model. Distributional/privacy claims remain theorems,
not consequences of finite execution agreement; exact `evalC` masses permit
statistical checks only for small-support coins.

The safe model is parameterized by cryptographic primitives; the executable
transport supplies their concrete interpretation. The historical runner shares
implementation hashes and curves. The full-account runner independently
implements SHA-256 and fixed-width encoding, but still shares runtime curve
arithmetic, signature verification and Poseidon. Shared-primitive bugs can remain
invisible.

### Backend and comparison limits

- MAlonzo/GHC is the working backend. The historical JS backend attempt was
  blocked by generated stdlib `Relation.Nullary.Decidable.Core.map′` recursion:
  its copattern proof forces `does (map′ …)` under strict evaluation, affecting
  natural equality/order and `Contract.admit`. This is a historical diagnostic,
  not a claim of a fresh check against current toolchains.
- Recovery signer loops are bounded at 512 draws per nonce and 512 grinds.
  At nonce acceptance probability about 0.057, the stated draw-exhaustion
  probability is below `10⁻¹²`. Exhaustion is reported as `stuck`, never agreement;
  comparisons claim only executions within those bounds.
- Historical abort matching uses implementation message substrings and is
  sensitive to source edits. The pinned gate rejects input drift; the
  full-account runner also rejects entrypoint-surface drift rather than skipping
  changed circuits.
- Implementation VM transcript replay does not translate those transcripts into
  recovery-model journals or authenticate declared coin effects. The
  [monitor boundary](conformance-recovery.md#implementation-fixtures-and-replay-boundary)
  and [primitive limits](conformance-recovery.md#ledger-primitive-boundary)
  remain explicit, including omitted casts and coin movements in that slice.
- No hosted-CI provisioning or deployment pass is established. RC-compiler
  simulator runs and `--skip-zk` builds do not exercise proving; the newer
  target's blocked SRS access is recorded above.

Finite comparison does not establish universal Compact-to-Agda equivalence, a
verified compiler or installed WASM, proof-system or distributional/privacy
conformance, authenticated assets, or correctness on unexercised inputs.
The formal VM and local representation proofs must not be presented as those
stronger results.

The superseded technical plan, status tables and work-package roadmap are
retained in the [immutable earlier plan](https://github.com/input-output-hk/arc-passport-formal-spec/blob/ee3f03062c8a455bc321c4a3518380b642152237/docs/conformance-testing-plan.md#1-goal),
not as the current specification or implementation plan.
