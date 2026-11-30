# Recovery assurance and conformance

The [recovery slice](recovery-specification.md) includes a checked contract with
corrected finalisation and a [runtime transition monitor](#runtime-transition-monitor)
for the model. The earlier Compact implementation tested against the slice
combines Passport `5d12798321d3daba37b1da90162ee1468daf38a6` with signer-randomness
injection ending at `7d21a277be9f92e7bc36a1a296599b9420194c44`. The
`source` comparator retains device entries at finalisation; the `corrected`
model replaces the device set with the recorded successor.

The separate [pinned full-account execution](conformance-testing-plan.md#pinned-main-full-account-execution)
targets Passport `fc19e471536febb2133f20e817847251622dcdf5`, whose source already
resets devices at finalisation and invalidates retained grants by epoch.
It does not use the stamped-map repair below, and the slice's corrected-model
theorems are not theorems about the full-account transition relation.

## Pinned recovery architecture

See the [pinned architecture and source reading route](../src/Midnight/Passport/Semantics.lagda.md#pinned-recovery-architecture)
for ledger publication, off-chain reconstruction, and the local signature gate.
The local source results do not prove the off-chain protocol, ledger adoption,
or refinement from the diagram. To render the component diagram, run
`pagda --useUntracked false doc` and open the `Midnight.Passport.Semantics`
page in the generated HTML. Its `architecture.svg` is a build asset, not a
file in the source tree.

## Earlier source counterexample

In the earlier Compact simulator, an enrolled device `A` at epoch 0 used
ordinary jubjub enrolment to plant an entry for `A` at epoch 1, counter 0.
A legitimate recovery installed a distinct successor after the deadline. Finalisation
retained the planted entry, so `A` could then sign a fresh withdrawal at
the current nonce and spend the full balance. No forgery, signature replay or
commitment collision was needed. The source-shaped model also allowed the
withdrawal; the corrected model rejected it with `unknownDevice`. Both comparison
oracles detected the divergence. This is [executed counterexample evidence](https://github.com/input-output-hk/arc-passport-formal-spec/blob/ee3f03062c8a455bc321c4a3518380b642152237/docs/conformance-recovery.md#original-result),
not a source-model reachability theorem or a result about the pinned
full-account target.

## Concrete repair boundary

The simulator repair was an uncommitted change to `7d21a277`, identified
by the account and signing-source digests in [`recovery-pins.json`](../conformance/harness/recovery-pins.json),
not by a separate commit. Its `devices` ledger is `Map<Bytes<32>, Uint<32>>`:
the value records the epoch the **contract observed
at insertion**, not a client-chosen epoch hidden in the opaque entry preimage.
Activation, enrolment, credential rolling, and recovery successor installation
stamp entries; both jubjub and k256 authentication require the stamp to equal
the current epoch. Removal and duplicate checks also use current-generation
membership. A current authority may explicitly re-enrol a stale entry.

Finalisation increments a checked, non-wrapping epoch and stamps the successor.
It need not enumerate or clear retained entries: their old stamps make them
ineligible, including opaque future-epoch commitments planted before recovery.
Submission/finalisation explicitly reject epoch exhaustion rather than cycling
back to old authority generations. This is a ledger-schema change: old-schema
generated artefacts or deployments are not compatible and must not be reused.
No deployment or state-migration evidence is claimed.

The intended corrected model replaces the set with a singleton. The repaired
comparison projects the map to entries whose stamp equals the current epoch.
Simulator tests covered entries planted for future epochs in both authentication
branches, with varying counters and successive recoveries. The repair does not
physically delete entries, and there is no proved simulation relation.
Scoped-grant authority exclusion is outside this slice.

## Checked formal scope

The [recovery specification](recovery-specification.md#intended-properties)
gives the checked claims and [their prerequisites](recovery-specification.md#threat-model-and-assumptions).
The proofs concern the recovery slice's corrected contract, not the pinned
full-account transition relation. They do not establish deployment reachability,
whole-history submission occurrence provenance, cryptographic challenge binding
or unforgeability, deployed-chain emulation, UC replacement, or grant-authority
exclusion.

The formal closure command is:
`pagda --useUntracked false check src/Passport.lagda.md -- +RTS -M3G -H1G -RTS`.

### Ledger primitive boundary

[`AccountLedger.Op`](../src/Conformance/AccountLedger.agda) models cell access,
map membership/lookup/insertion, and set insertion/removal/reset. Application
combinations are ordinary `Program` functions in
[`Custody`](../src/Conformance/Custody.agda) and
[`Recovery`](../src/Conformance/Recovery.agda), not opaque ledger operations.
For example, `bumpRound` reads the scalar before its bounded replacement write;
`credit` records membership and, on the present branch, the balance value.
Manual inspection of the generated Compact code found corresponding `popeq`
reads followed by `ins` writes. This correspondence was not verified by a
compilation proof.

The representation still has explicit limits:

- Bounded writes model the selected `Uint` field limits; arbitrary represented
  initial states and natural-valued inputs are not automatically concrete ABI
  values. `SubmissionReady` describes model execution; matching the omitted
  submission `post_epoch` cast additionally requires
  `suc (deviceEpoch s) < 2^32`. This is a correspondence caveat, not an admission
  guard or a proved refinement. Rotation's existing statements retain the
  explicit `RotationReady.counterFits` premise for the likewise unmodelled
  `use_counter + 1` cast. Neither omitted cast is enforced by the model.
- `phi` projects the recovery map to four slots. Intermediate insertions into an
  empty map fill unrepresented slots with zero. No circuit reads these slots;
  successful publication writes all four, and aborts discard the working state.
  This does not model arbitrary map shapes.
- Pending-key clearing retains the source's key read but writes `ecMulG 0`.
  Equality with the source expression `ecMul(pending_recovery_pk, 0)` belongs to
  the concrete curve interpretation, not to the unconstrained `Primitives` record.
- Corrected `install` uses reset/insert/count-write to specify a singleton set.
  It is not the literal transcript of the stamped-map repair described above.

## Runtime transition monitor

Integration entry points: [Haskell facade](../conformance/monitor/Passport/Monitor.hs),
[C header](../conformance/monitor/passport_monitor.h),
[native build](../conformance/monitor/build.py),
[Haskell example](../conformance/monitor/tests/HaskellSmoke.hs),
[C example](../conformance/monitor/tests/c_smoke.c) and
[fixture consumer](../conformance/harness/monitor.ts).

[`Conformance.Monitor`](../src/Conformance/Monitor.agda) exposes
`acceptable : State → Transition → State → Bool`, parameterized by the crypto
primitives, the `Bytes32` challenge domain, and the finalisation variant.
It does not generate signatures or consume wallet randomness.

`Transition` distinguishes two observations:

- **Invocation:** a raw, already-signed call, account/time context and observed
  outcome. The checker evaluates the body, builds its model certificate and
  runs same-view admission.
- **Admission:** a frozen `Candidate`, account/time context and observed outcome.
  A candidate contains its transaction account, original build state, raw call
  and claimed journal. The checker validates that journal against the **build
  state**, then submits the certified transaction through `Contract.admit` at the observation's
  **initial state**. It never rebuilds the journal at admission time.

`true` means the observed outcome **and final state** match the model. It can
therefore confirm an accurately observed rejection or abort, not just an
accepted transaction. Rejection must preserve state; an invocation abort must
also match the normalized error code. Admission itself has no build-abort
outcome. State comparison retains the model's unordered set/map equality.
Agda's `Observed` is the Haskell/TypeScript `Outcome` and wire `OUTCOME`;
the DSL's internal evaluation `Outcome` is a different type. Transition
constructors place context before call/candidate and observed outcome.

Candidates are ordinary serialized evidence, not trusted Agda proofs. Validation
constructs an evaluation-certified transaction only after deciding the execution
relation. Invalid evidence is rejected at this external validation boundary;
it cannot inhabit the core `Contract.Transaction` type. The account result is
unit. This is neither a Compact transaction decoder nor a ZK-proof verifier.
The identity boundary is defined in [`Conformance.Monitor`](../src/Conformance/Monitor.agda):
the natural-valued **logical account identity** selects `Contract.self`, while
the candidate supplies its claimed target. The `Bytes32` module parameter `self`
is the separate **challenge domain**. Core admission checks the target identity
and replays at the submitted `now`.

### Serialization and executable adapter

[`Wire`](../src/Conformance/Wire.agda) supplies bidirectional codecs and command
dispatch; [`Main`](../src/Conformance/Main.agda) supplies transport and its
interactive crypto backend. The versioned token grammar is:

```text
monitor-v1 VARIANT SELF INITIAL call ACCOUNT TIME CALL OUTCOME FINAL
monitor-v1 VARIANT SELF INITIAL admit ACCOUNT TIME CANDIDATE OUTCOME FINAL
CANDIDATE = TX_ACCOUNT BUILD_STATE CALL J EVENT_COUNT EVENTS...
OUTCOME = ok | refused | fail CODE
```

`VARIANT` is `source` or `corrected`. `ACCOUNT` and `TX_ACCOUNT` are natural-valued
logical account identities; `SELF` is the separate 32-byte challenge domain.
The one-account simulator adapter uses logical account identity zero.
These are not interchangeable address encodings.
The concrete simulator adapter interprets `TIME` as Unix time in seconds.

[`Conformance.Wire`](../src/Conformance/Wire.agda) is the authoritative executable
codec. [Haskell `Codec`](../conformance/monitor/Passport/Monitor/Codec.hs) and
[TypeScript `wire.ts`](../conformance/harness/wire.ts) mirror that format.
In the grammar below, `name:TYPE` labels a value, and `{n}` means exactly `n`
repetitions; labels, braces and parentheses are not wire tokens. `INITIAL`,
`FINAL` and `BUILD_STATE` are `STATE`; account identities, times and counts are
`N`, `SELF` is `B32`, and `CODE` is one nonempty whitespace-free token.

```text
N = [0-9]+
B32 = [0-9a-f]{64}
B64 = [0-9a-f]{128}
FLAG = 0 | 1
POINT = x:N y:N
PHI = 0 | 4 phi1:N phi2:N phi3:N phi4:N
STATE =
  round:N nonce:N epoch:N deviceCount:N
  nDevices:N device:B32{nDevices}
  nBalances:N (color:B32 amount:N){nBalances}
  encKey:B32 recoveryPk:POINT phi:PHI phiLen:N session:B32 wrap:B64
  pending:FLAG pendingEntry:B32 pendingRecoveryPk:POINT notBefore:N vetoWindow:N

CALL = D color:B32 amount:N
     | F
     | U successor:POINT nextRecoveryPk:POINT expectedEpoch:N expectedNonce:N
         nowUpper:N recoveryR:POINT recoveryS:N successorR:POINT successorS:N grind:N
     | J GATED AUTH
AUTH = pk:POINT useCounter:N R:POINT s:N grind:N
GATED = W color:B32 amount:N recipient:B32
      | A entry:B32 | R entry:B32 | K encKey:B32
      | P recoveryPk:POINT session:B32 phi1:N phi2:N phi3:N phi4:N phiLen:N wrap:B64
      | C

EVENT = op OPERATION ARGUMENTS RESULT
      | publish N
      | require min N
      | require max N
EVENTS... = EVENT{EVENT_COUNT}
```

`D` deposits, `F` finalises recovery, `U` submits recovery, and `J` authorises a
gated call. Gated tags mean withdraw, add device, remove device, rotate key,
publish recovery session and cancel recovery, respectively. Journal operations
use the exact case-sensitive ledger constructor names:

| `OPERATION` | `ARGUMENTS` | `RESULT` |
|---|---|---|
| `readNonce`, `readRound`, `readEpoch`, `readDeviceCount`, `readVetoWindow`, `readNotBefore` | none | `count N` |
| `readBalance` | `B32` | `count N` |
| `readPending` | none | `flag FLAG` |
| `deviceMember`, `balanceMember` | `B32` | `flag FLAG` |
| `readRecoveryPk`, `readPendingRecoveryPk` | none | `point POINT` |
| `readSession`, `readPendingEntry` | none | `bytes B32` |
| `writeBalance` | `B32 N` | `unit -` |
| `insertDevice`, `removeDevice`, `setEncKey`, `writeSession`, `writePendingEntry` | `B32` | `unit -` |
| `resetDevices` | none | `unit -` |
| `writeNonce`, `writeRound`, `writeEpoch`, `writeDeviceCount`, `writeNotBefore`, `writePhiLen`, `insertPhi1`, `insertPhi2`, `insertPhi3`, `insertPhi4` | `N` | `unit -` |
| `writeRecoveryPk`, `writePendingRecoveryPk` | `POINT` | `unit -` |
| `writePending` | `FLAG` | `unit -` |
| `writeWrap` | `B64` | `unit -` |

Parsing requires decimal naturals, exact lowercase byte-string widths, Boolean
flags `0|1`, distinct set/map keys and complete input consumption. Normalization
canonicalizes tokens and numbers, not collection order. Structural validity
does not establish reachability, concrete ABI widths or curve-point validity.

| Command | Result |
|---|---|
| `check OBSERVATION` | `= true` or `= false`; malformed input is `= error ...` |
| `normalize OBSERVATION` | `= OBSERVATION` in canonical token form |
| `prepare VARIANT SELF TX_ACCOUNT STATE CALL` | `= candidate CANDIDATE` or `= fail CODE` |
| `step ...` | Existing wallet-generation oracle; separate from monitoring |

There is no `decide` compatibility command. A crypto request from the executable
is prefixed `? `; the host must supply the actual digest or affine-point reply.
Malformed backend replies fail explicitly, never become conformance `false`.
The in-process APIs below avoid this interactive transport.

### Haskell and C integration

[`Passport.Monitor`](../conformance/monitor/Passport/Monitor.hs) is the stable
handwritten Haskell facade:

```haskell
checkObservation :: CryptoBackend -> Observation -> IO (Either MonitorError Bool)
```

Named domain types cover states, calls, outcomes, candidates, journal events and
both transition kinds. `encodeObservation`/`decodeObservation` provide the wire
roundtrip; `checkSerialized`, normalization and `prepareCandidate` are also
exposed. The checker delegates to compiled Agda, not a second Haskell semantics.
Generated MAlonzo symbol names remain private build glue.

The explicit backend must implement the real entry/challenge hashes and curve
operations. Malformed input, backend failure and internal failure are distinct
from `Right False`; candidate preparation additionally reports `BuildAborted`.
The pure Agda primitive record requires a narrow deterministic IO bridge in
Haskell. It captures the backend per invocation, uses no global backend or
stdin, and forces results before returning. Backends must be referentially
transparent: pure evaluation may share results, so callback counts or mutable
crypto state must not affect answers.

#### Crypto request/reply protocol

[`Conformance.Oracle`](../src/Conformance/Oracle.agda) defines the primitive
interpretation. Requests are single whitespace-delimited lines using the same
`N`, `B32`, `B64` and `POINT` encodings as above. Names label arguments here,
not extra wire tokens:

| Request | Reply |
|---|---|
| `entry self:B32 pk:POINT epoch:N counter:N` | `B32` |
| `chal-w self:B32 R:POINT pk:POINT color:B32 amount:N recipient:B32 nonce:N grind:N` | `B32` |
| `chal-add self:B32 R:POINT pk:POINT entry:B32 nonce:N grind:N` | `B32` |
| `chal-rm self:B32 R:POINT pk:POINT entry:B32 nonce:N grind:N` | `B32` |
| `chal-rot self:B32 R:POINT pk:POINT encKey:B32 nonce:N grind:N` | `B32` |
| `chal-pub self:B32 R:POINT pk:POINT newRecoveryPk:POINT session:B32 phi1:N phi2:N phi3:N phi4:N phiLen:N wrap:B64 nonce:N grind:N` | `B32` |
| `chal-cancel self:B32 R:POINT pk:POINT nonce:N grind:N` | `B32` |
| `chal-submit self:B32 recoveryPk:POINT recoveryR:POINT successor:POINT successorR:POINT nextRecoveryPk:POINT postEpoch:N nonce:N nowUpper:N grind:N` | `B32` |
| `mulg scalar:N` | `POINT` |
| `mul point:POINT scalar:N` | `POINT` |
| `add left:POINT right:POINT` | `POINT` |

Digest byte order is the implementation's byte order; challenge numeric
interpretation is little-endian. Replies are raw tokens, without the executable's
`? ` or `= ` prefixes. Backend failures use the Haskell `Left`/C callback error
channel, not a substitute digest or point.

The reference [backend command](../conformance/harness/oracle.ts) uses
[`answerPrimitive`](../conformance/harness/model.ts) and the selected real Compact
implementation. It reads bare requests from stdin and writes bare replies.
`haskell-smoke --real OBSERVATION_FILE BACKEND_EXECUTABLE [ARG...]` connects this
backend through explicitly owned pipes; the fixture commands below include a
runnable example.

#### C ownership and native build

[`passport_monitor.h`](../conformance/monitor/passport_monitor.h) exposes
`passport_monitor_check`, `passport_monitor_normalize`,
`passport_monitor_prepare` and `passport_monitor_free`. C callers initialize the
GHC RTS, supply length-delimited UTF-8 and an explicit callback/userdata pair,
and free every library-owned output with `passport_monitor_free`. The header
specifies status codes, borrowed callback-buffer lifetimes and concurrency
requirements; no Haskell exception crosses this boundary.

Build from the repository/worktree root:

```sh
python3 conformance/monitor/build.py
```

The script discovers the project GHC environment, generates private bindings,
and builds static/shared libraries plus Haskell and C consumers under
`_build/monitor`. [`HaskellSmoke.hs`](../conformance/monitor/tests/HaskellSmoke.hs)
and [`c_smoke.c`](../conformance/monitor/tests/c_smoke.c) are executable usage
examples, including failure handling and C output ownership.

### Implementation fixtures and replay boundary

The harness's [`fixtures.ts`](../conformance/harness/fixtures.ts) couples a
serialized model observation with a full concrete simulator snapshot and its
execution context. The consumer checks the snapshot's model projection against
the supplied initial state and derives implementation arguments from the raw
call; it does not substitute a fresh state or re-sign the call.

The snapshot preserves address, logical account identity, time, coin public key
and the complete account `StateValue`, including fields omitted by the model.
Its `default-simulator-v1` environment explicitly fixes external balances,
remaining block fields and commitment indices to the pinned simulator defaults,
private state to empty, the `held_coin` witness to zero and the cost model to
the initial one. This is not arbitrary `ContractState`/Zswap reconstruction.

Build the [native consumers](#c-ownership-and-native-build) and follow the
[simulator setup](#reproduce-simulator-comparisons) to export `IMPL_DIR` and
`MODEL_BIN`. From the repository root, using the earlier source checkout:

```sh
export RECOVERY_IMPLEMENTATION=source
"$IMPL_DIR/node_modules/.bin/tsx" conformance/harness/monitor.ts checks \
  --fixtures _build/monitor/example-fixtures
"$IMPL_DIR/node_modules/.bin/tsx" conformance/harness/monitor.ts consume \
  _build/monitor/example-fixtures/model-signed-rotate.json
_build/monitor/haskell-smoke --real \
  _build/monitor/example-fixtures/model-signed-rotate.observation \
  "$IMPL_DIR/node_modules/.bin/tsx" conformance/harness/oracle.ts
```

Choose a fresh fixture directory: emission refuses to overwrite existing cases.
For the stamped-map implementation, use its contract directory and export
`RECOVERY_IMPLEMENTATION=repaired`; the monitor variant becomes `corrected`.

Frozen model candidates and frozen concrete VM transcripts remain separate
evidence. The replay runner does not rebuild either at admission, and does not
resynchronize after discrepancies. Reachable intervening calls are distinguished
from synthetic field mutations. VM replay checks the recorded state operations
and applicable time conditions, but is **not full transaction admission**:
changing declared unshielded-input effects can still pass `runTranscript`.
Neither coin-effect validity nor a VM-transcript-to-Agda-journal refinement is
established by this monitor.

## Reproduce simulator comparisons

Use an implementation `contract/` checkout that matches a slice pin in
[`recovery-pins.json`](../conformance/harness/recovery-pins.json). The full-account
source is a separate target. The two signer commits make draws injectable for
ordinary authorisation and recovery submission. For recovery submission, the
recovery nonce is drawn before the successor nonce. The stamped-map checkout
requires the pinned changes to the account and signing sources in addition to
the base commit.

Install the implementation's dependencies in its `contract/` directory (`npm
ci --ignore-scripts` for the stamped-map checkout). The pinned dependency
trees are distinct even though they share a package lock. With the Compact
compiler identified in the pins, generate `account`, `control` and `faucet`
using `compactc --skip-zk --feature-zkir-v3 contracts/X.compact contracts/managed/X`
for each circuit `X`. The repaired implementation's full TypeScript build also
needs `probe-block-time` generated with those flags.

From the formal repository root, build the model and run both comparators
against the earlier source. Substitute your checkout path if it differs:

```sh
env LC_ALL=C.UTF-8 pagda --useUntracked false check src/Conformance/Main.agda -- \
  --compile --compile-dir=_build/conformance --ghc-flag=-O0 +RTS -M3G -H1G -RTS
export MODEL_BIN="$PWD/_build/conformance/Main"
export IMPL_DIR="$(cd ../arc-passport-recovery-conformance/contract && pwd)"
export RECOVERY_IMPLEMENTATION=source
"$IMPL_DIR/node_modules/.bin/tsx" conformance/harness/recovery.ts \
  --implementation source --variant both --only all --seeds 1,2,3,4,5 --steps 60
```

For the stamped-map repair, use its implementation directory and compare only
against the corrected model:

```sh
export IMPL_DIR="$PWD/.worktrees/recovery-authority-stamp/contract"
export RECOVERY_IMPLEMENTATION=repaired
"$IMPL_DIR/node_modules/.bin/tsx" conformance/harness/recovery.ts \
  --implementation repaired --variant corrected --only all --seeds 1,2,3,4,5 --steps 60
```

These manual runs do not validate pins. They cover the specification's
[acceptance scenarios](recovery-specification.md#acceptance-scenarios), generated
requests using planted entries after finalisation in sequences of one to three
recoveries, and seeded interleavings with fresh requests signed by the planted keys.
The source must agree with `source` and exhibit the annotated divergences against
`corrected`; the repair must reject the planted key and agree with `corrected`.

### Pinned repeatable gate

Before enrollment or replay, run `unset IMPL_DIR MODEL_BIN RECOVERY_IMPLEMENTATION`
if you used the manual commands above. The gate rejects these environment
overrides even when its paths are supplied explicitly.

[`gate.mjs`](../conformance/harness/gate.mjs) takes explicit source, repaired,
model, compiler and `pagda` paths. `run --pins LOCK.json` validates enrolled
inputs, recompiles the implementation circuits in isolation, and runs the
comparisons, monitors and mutation checks. Review changed inputs before enrolling
a new snapshot with `pin --repair-sha256 SHA256 --output NEW_LOCK.json`.
The command refuses to overwrite a lock.

The enrolled [`recovery-gate-lock.json`](../conformance/recovery-gate-lock.json)
applies to its exact pre-port model binary, sources, tools, harness and
implementation artefacts. It does not certify the current checkout or the
current categorical-crypto pin. The archive records the [original gate setup and commands](https://github.com/input-output-hk/arc-passport-formal-spec/blob/ee3f03062c8a455bc321c4a3518380b642152237/docs/conformance-recovery.md#pinned-repeatable-gate)
and the [completed run](https://github.com/input-output-hk/arc-passport-formal-spec/blob/ee3f03062c8a455bc321c4a3518380b642152237/docs/conformance-recovery.md#historical-exercised-package-results).

The archived [pre-port monitor checks](https://github.com/input-output-hk/arc-passport-formal-spec/blob/ee3f03062c8a455bc321c4a3518380b642152237/docs/conformance-recovery.md#historical-runtime-monitor-verification)
and [certified-transaction port checks](https://github.com/input-output-hk/arc-passport-formal-spec/blob/ee3f03062c8a455bc321c4a3518380b642152237/docs/conformance-recovery.md#certified-transaction-port-verification)
are separate from the complete gate; neither reran or reenrolled it.

## Caveats

- **Bounded signer loops.** The bounds are 512 draws per nonce (two nonces for `recover_submit`) and 512 grinds.
- **Build errors versus time refusal.** The model checks time at admission,
  after evaluating the body. A later body error therefore wins over a failed
  time condition, whereas the source may stop at that earlier condition.
  Examples include submission deadline/round overflow, finalisation counter
  overflow, and an initially pending recovery with a future deadline and an
  identity pending key. The last case fails the model's key check before
  admission, but the source checks time first. These examples are not an
  exhaustive classification over arbitrary represented states.
- **Representation limits.** The slice omits coin movements. The harness asserts
  `recovery_version = 1` and the restricted `recovery_phi` map shape.
  See the [ledger primitive boundary](#ledger-primitive-boundary) for omitted
  casts, curve interpretation, and ABI-width limits. `Custody.asField` checks
  the little-endian hash bound at the source's `challenge as Field` cast,
  so a changed binding can yield `challengeRange` before signature verification.
- **Separate journals.** The Agda certificate uses a model journal. On success
  the harness separately verifies the actual Compact VM transcript, compares
  the full replayed VM state, and tests rejection of an altered recorded read.
  Aborted calls provide no completed proof-data trace, so only verdict and
  unchanged state are compared. Neither route authenticates native effects or
  verifies a transcript-to-journal refinement.
- **Simulator, not chain.** Simulator agreement does not establish proof
  generation, ZK verification, fee behaviour, node admission or deployment.
  Both sides use the implementation's hashing and curve arithmetic.
- **Observation boundaries.** The earlier source-versus-corrected comparison
  masks retained pre-recovery entries at finalisation, but the rolled planted
  entry still distinguishes the post-recovery states. The repair comparison
  observes current-stamp entries. Neither projection is a verified refinement.

