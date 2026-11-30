# Conformance testing

This comparison covers local execution of the pinned Passport account. The
[recovery monitor](conformance-recovery.md#runtime-transition-monitor) checks a
different model, in which a certified transaction is replayed at admission.

## Pinned-main full-account execution

Target: [`fc19e471536febb2133f20e817847251622dcdf5`](https://github.com/midnightntwrk/passport/tree/fc19e471536febb2133f20e817847251622dcdf5),
the latest fetched `main` when this work began.
[`passport-main-pins.json`](../conformance/harness/passport-main-pins.json)
records the source, generated artefacts, loaded dependency trees and Compact
0.35.0 identities. The runner checks the constructor plus the exact exported
impure-circuit surface and fails on pin or surface drift.

### Reading route and scope

Use [`Passport.lagda.md`](../src/Passport.lagda.md) for source navigation and the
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

The [ledger-adoption boundary](ledger-adoption-boundary.md) specifies what
local execution lacks for authenticated adoption. Its [executed evidence](ledger-adoption-boundary.md#executed-evidence-and-precise-limits)
distinguishes VM-only transcript replay from disabled-validation native
`LedgerState.apply` on separately seeded diagnostic schedules. Neither is
full-validation adoption; see the [proving-resource blocker](ledger-adoption-boundary.md#current-platform-and-full-validation-blocker).

### Deployment-rooted local histories

See the [framework claim and limits](proof-status-report.md#local-execution-and-history-framework)
and the deployment, input and observation definitions in
[`AccountLifecycle`](../src/Passport/AccountLifecycle.agda).

### Symbolic signing and adversarial histories

See the [symbolic provenance claims and premises](proof-status-report.md#symbolic-signature-provenance)
and the invocation/token definitions in
[`AccountSecurity`](../src/Passport/AccountSecurity.agda).

### Contract-level authorization evidence

The [status report](proof-status-report.md#composed-local-transaction-safety)
gives the checked local authorization claims and premises; this comparison
does not establish adoption-level P11 or discharge [native cryptographic obligations](cryptographic-assumptions-audit.md).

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

Separate audits record the [native signature and digest probes](cryptographic-assumptions-audit.md#executed-evidence),
the [native commitment probes](commitment-binding-audit.md#executed-native-evidence)
and the [compiled Agda digest-vector comparison](commitment-binding-audit.md#serialization-verification-and-changed-path-smoke).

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

## Recovery-slice comparison

The earlier custody/recovery slice has a separate
[assurance and reproduction route](conformance-recovery.md), including the
source/repaired pins, repair boundary, enrolled repeatable gate and recorded
results. Its corrected-contract recovery-admission theorem and assumptions are
described in [checked formal scope](conformance-recovery.md#checked-formal-scope);
they do not transfer to the full-account local `Transition` relation.
The [archived custody spike](conformance-spike.md) used Passport `68bbde28`,
not the full-account target.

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

`Conformance.Coins` and injectable signer draws supply both sides with the same
bit stream. Finite agreement under those draws is not a distributional or
privacy theorem.

The safe model is parameterized by cryptographic primitives; the executable
transport supplies their concrete interpretation. The historical runner shares
implementation hashes and curves. The full-account runner independently
implements SHA-256 and fixed-width encoding, but still shares runtime curve
arithmetic, signature verification and Poseidon. Shared-primitive bugs can remain
invisible.

### Backend and comparison limits

- The compiled recovery model runs through MAlonzo/GHC.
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
