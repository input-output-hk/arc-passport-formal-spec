# Contract specification DSL

## Status and purpose

This document describes the implemented executable Agda language for specifying
Passport contract programs, its safety results, and separate ideal-resource
history-privacy and conditional resource-replacement results. It is not a proof
about deployed circuits or an end-to-end generic ZK tool. Its Passport application
is the [recovery specification](recovery-specification.md).

The goal is a language expressive enough to describe the programs implemented by
circuits, and convenient for proving properties and auditing source
correspondence. It is **not** a model of Compact, ZKIR, or their compilation
pipelines. The connection between a specification program and its actual circuit
will rely on manual review for the foreseeable future.

The current dependency is pinned in `pagda.nix` to categorical-crypto
`f280e04f34a6d893fcf48b0f9b2845bc045122ea`, inherited from `main`.
The original prototype used `437dca12c85f096715fc06d9155146b3afc5f46e`;
its recorded executable results below are historical, not verification of the
rebased snapshot. Relevant upstream modules are:

- `CategoricalCrypto.Protocol`: stateful programs with `St`, `init`, and `step`,
  using `Calls` for finite interactions, probabilistic choice, and divergence.
- `CategoricalCrypto.Protocol.Observe`: execution, observations, and event bounds.
- `CategoricalCrypto.UC.Model.Setup`: the existing concrete `UCSetup` instance.
- `CategoricalCrypto.Examples.ChimericLedger.Property` and `Transfer`: examples
  separating observable properties, internal-state properties, and their transfer.

### Certified-transaction port verification

The 2026-11-02 working-tree port on `feat/recovery-dsl`, rebased onto local
`main` at `42636b9`, checked `Smoke`, `PublicBoundaryMain`, `PrivacySmokeMain`
and `PrivacyReplacementExample` together against the current pin. The check
used `LC_ALL=C.UTF-8`, `pagda --useUntracked false check` and
`+RTS -M8G -H1G -RTS`; the privacy closure exhausted a 3 GiB heap but passed
with 8 GiB. There were no warning-gate diagnostics.

`SmokeMain`, `PublicBoundaryMain` and `PrivacySmokeMain` were then compiled
with `--compile --compile-dir=_build/rebase-examples --ghc-flag=-O0` and run.
Every lock, balance, Merkle and public-boundary Boolean check returned `true`.
Both secure and insecure privacy fixtures completed two accepted calls with
mass `1/1`; the secure observer's true mass was `0/1` in both worlds, while
the insecure observer distinguished them with masses `0/1` and `1/1`.
These are working-tree checks of the port, not new evidence for the historical
snapshot or deployed circuits. Recovery-specific checks are recorded
[separately](conformance-recovery.md#certified-transaction-port-verification).

### Current core

The implementation lives in [`src/Midnight/ContractDSL`](../src/Midnight/ContractDSL/).
Recovery uses this core directly; the experimental privacy client is a separate
observation and transport boundary.

| Module | Definitions and results |
|---|---|
| [`Ledger.agda`](../src/Midnight/ContractDSL/Ledger.agda) | Typed `Op`, `Res`, and `Failure`; result equality; `prepare` and recorded-result validation through `Execution.apply` |
| [`Program.agda`](../src/Midnight/ContractDSL/Program.agda) | Monadic programs, operation/assertion errors, publications, deferred chain-time conditions, evaluation and ordered replay |
| [`Properties.agda`](../src/Midnight/ContractDSL/Properties.agda) | Replay refinement, same-view replay and accepted-journal time eligibility; proofs in `ReplayProof` |
| [`Hoare.agda`](../src/Midnight/ContractDSL/Hoare.agda) | Outcome predicates covering failure and success, compositional rules, successful-bind decomposition and replay lifting |
| [`Contract.agda`](../src/Midnight/ContractDSL/Contract.agda) | Account instance, typed entrypoints, evaluation-certified `Transaction`, timed `Submission`, atomic `admit` and generic `Admissions` |
| [`AdmissionProperties.agda`](../src/Midnight/ContractDSL/AdmissionProperties.agda) | Same-view admission, accepted execution/time conditions, rejection atomicity and invariant preservation |
| [`Protocol.agda`](../src/Midnight/ContractDSL/Protocol.agda) | Core submission protocol, publication receipts, reachability and invariant preservation |
| [`ObservedExecution.agda`](../src/Midnight/ContractDSL/ObservedExecution.agda) | Instrumented evaluation with pre-abort traces, proved equal to core evaluation |
| [`Experiment.agda`](../src/Midnight/ContractDSL/Experiment.agda) | Off-chain transport client used by safety fixtures and privacy experiments; delegates admission to the native core protocol |
| [`Experiment/Properties.agda`](../src/Midnight/ContractDSL/Experiment/Properties.agda) | Composed-client admission histories and public-admission correspondence; statements use `Runtime.ledgerState` |
| [`MidnightLedger.agda`](../src/Midnight/ContractDSL/MidnightLedger.agda) | Concrete shared lock/Merkle example operations, bounded counters, mutable root and flag contents |
| [`SymbolicDigest.agda`](../src/Midnight/ContractDSL/SymbolicDigest.agda), [`FixtureLedger.agda`](../src/Midnight/ContractDSL/FixtureLedger.agda) | Concrete symbolic hash algebra, separate four-member fixture root and fixture state initialization |
| [`BalanceLedger.agda`](../src/Midnight/ContractDSL/BalanceLedger.agda), [`Balance.agda`](../src/Midnight/ContractDSL/Balance.agda) | Independent two-account balance map, transfer/error/replay behavior and conservation lifted through the same generic admission/reachability proofs |
| [`MerkleState.agda`](../src/Midnight/ContractDSL/MerkleState.agda) | General matching-root success, root updates, stale membership rejection, fresh membership acceptance and mutable-flag regressions |
| [`Lock.agda`](../src/Midnight/ContractDSL/Lock.agda) | The [official lock example](https://docs.midnight.network/compact/reference/writing.md), `clear-safety`, `accepted-clear`, and the bounded-round invariant lifted to reachable system states |
| [`Smoke.agda`](../src/Midnight/ContractDSL/Smoke.agda) | Actual assembled lock, balance and mutable-root Merkle strategies: success, distinct operation/assertion failures, valid replay and current-state conflicts |

The central safety lift relates accepted replay to evaluation at the actual
admission state, not just the client's old view. `admissions-preserve` lifts
entrypoint preservation over every finite admission trace, including rejection.
`Protocol` connects this result to native protocol reachability.
`Experiment.Properties.system-admissions` also connects the composed transport client's
reachable states to core admission traces: Lock and Balance retain invariants
for both interfaces. Smoke exercises that experimental client. Rejection
preserves the chain state.

The proof-composition interface follows the program's binds. `bind-success`
recovers the intermediate `Finished` result, the continuation's successful
evaluation, and the concatenation of their journals. `hoare-pure`,
`hoare-assert`, `hoare-ledger` and `hoare-bind` compose the outcome-based `Hoare`
judgment. Assertion and ledger rules cover both failure and success; `onSuccess`
restricts a preservation claim to successful outcomes. They impose no account policy.
Concrete applications are recovery's authority/execution proofs,
[`Balance.send-details`](../src/Midnight/ContractDSL/Balance.agda) (positive,
funded transfers and conservation), and
[`PublicBoundary.query-input-details`](../src/Midnight/ContractDSL/PublicBoundary.agda)
(a read-only membership query with its observed result and journal).

For admission, `Eligible⇒admit` packages same-view replay under explicit target
identity and `Eligible now j` premises. `Eligible` means every `required`
condition in journal `j` holds at `now`; it does not assert freedom from ledger
conflicts. `accepted-eligible` establishes it for every accepted journal.
Recovery-specific readiness and authority facts remain local; exact journal
specifications remain independent of evaluation.

The core's boundaries are explicit:

- `Op : Kind → Set` returns `Res k`; failures are indexed by the same `Kind`.
- `apply` recomputes `prepare` and checks the recorded result.
- A `Transaction` carries its input, build view, finished execution and a proof
  of evaluation. It is not zero knowledge. Malformed raw evidence cannot inhabit
  this type; conformance adapters reject it before calling core admission.
- `Submission` supplies `now`. The receiving contract fixes `self`, checks the
  transaction target and atomically replays the journal.
- Communication tokens, private proof services and pre-abort observation traces
  belong to the experimental safety/privacy clients, not recovery or core admission.

### Historical prototype execution evidence

The prototype's core modules checked with `--safe --without-K`, without added
postulates or termination escapes; `SmokeMain.agda` supplied the IO wrapper.
Its three executable scenarios returned `true`. These are historical results
against categorical-crypto `437dca12c85f096715fc06d9155146b3afc5f46e`, not
verification of the current snapshot. The recorded solver dependency was
`agda-stdlib-meta` `97e2f65f5c8a1cc07aacec32b4974668ef32979b`.
Commands and output remain in the [archived document][dsl-history].

### Ideal-resource Merkle history experiment

The executable [correlation experiment](#history-privacy-and-correlation-leak)
uses the core contract API through an explicit experimental observation boundary:

| Module | Definitions and results |
|---|---|
| [`Merkle.agda`](../src/Midnight/ContractDSL/Merkle.agda) | Source-shaped `checkSecure` and `checkInsecure`, arbitrary natural-valued `FieldValue` input and arbitrary untrusted `Path`, computed symbolic root; insecure modification parameterized by a public pure classification function |
| [`MerkleFixture.agda`](../src/Midnight/ContractDSL/MerkleFixture.agda) | Four-known-member fixture and chosen `classify`, depth-10 paths, compatibility-premised `successful`/`admitted`, `fixture-successful`, `paired-tags`, wrong-leaf and wrong-root rejection |
| [`Privacy.agda`](../src/Midnight/ContractDSL/Privacy.agda) | Fixed honest Merkle session over `Experiment.Runtime.client` and `bridge`; projected claims/traces and core admission verdicts, private mask/draft, `ProgramHistoryPrivacy`, `Coupling.step-public`, `lift-privacy`, `secure-history-private` |
| [`PrivacySmoke.agda`](../src/Midnight/ContractDSL/PrivacySmoke.agda) | Actual upstream composition and five separate session/prepare/submit activations, `single-tag-uniform`, `secure-joint-observable-equality`, four probability-one successful histories, `insecure-gap-one`, `insecure-not-private`, `fresh-pair-quarter` |
| [`PrivacyReplacement.agda`](../src/Midnight/ContractDSL/PrivacyReplacement.agda) | Parameterized resource replacement, `system-emulates`, generic robust-property `transfer`, shared resource `simulator`, `context-simulation`, relational `TwoWorld.transfer-private`/`transfer-closed`, and actual `ForProgram`/`ForProtocol` compiler adapters; exact and canonical negligible `UCSetup` instances |
| [`PrivacyReplacementExample.agda`](../src/Midnight/ContractDSL/PrivacyReplacementExample.agda) | Nonidentity negation simulator, different honest contexts, simulator-stable ideal relation, concrete correlation observer, and a counterexample when the ideal invariant is broken |
| [`PrivacySmokeMain.agda`](../src/Midnight/ContractDSL/PrivacySmokeMain.agda) | Executable exhaustive rational-distribution smoke |
| [`Observation.agda`](../src/Midnight/ContractDSL/Observation.agda) | Generic hidden-state call-tree coupling, `coupled-read` and `Relational.observations`, lifted with upstream `runWith⊥-bisim` |
| [`PublicBoundary.agda`](../src/Midnight/ContractDSL/PublicBoundary.agda) | Actual generic public-wrapper regressions: private Boolean inputs/results, explicit result declassification, publication/query leaks, failure traces, rejection and wrong-account checks |
| [`PublicBoundaryMain.agda`](../src/Midnight/ContractDSL/PublicBoundaryMain.agda) | Consumer-visible runtime readers of the changed assembled boundary |

`HistoryPrivacy` uses the **existing** `UC.Model.Setup` evaluation setoid on
machine runs. The theorem compares both verdict masses at every positive slack;
`Protocol.Machine.Agree.prAgree` connects those machine approximants to actual
`Protocol.Observe.runObs` distributions. `lift-privacy` quantifies over every
finite upstream strategy on the public session interface, including repeated
session starts and malformed scheduling. Its program/client premise is a
mask-preserving agreement of the selected entry identities and program bodies
for both fixed calls. The generic execution reports, statements and admission
verdicts then correspond, even though the private draft certificates differ.
This is sufficient, not completeness for every possible relational coupling.

`Experiment.Runtime.client` builds a certified core transaction together with
an experimental artifact. Its `bridge now initial` delegates accepted transport
envelopes to `Protocol.toProtocol initial`; the core checks target identity and
replays the actual journal. Invalid transport envelopes are rejected before
core admission. `ObservedExecution.execute-correct` relates the instrumented
evaluation, including pre-abort traces, to `Program.eval`.

Each preparation samples a Boolean communication artifact; the ideal private
proving resource separately samples a fresh proof token.
`PrivacyResources.seal-law` is literal pointwise equality with `idealStep`,
not a real-resource UC simulation premise. Resource requests carry a private
`CertifiedDraft` containing the certified transaction and artifact.
`Runtime.Claim` exposes only the projected public input, target, entry, artifact
and journal. The simulator commitment relation is deliberately non-binding;
`PublicBoundary.simulator-not-binding` records this limitation. Tokens do not
implement binding commitments, public proof verification, issuance or
malicious-submission security. They are not a ZK implementation.

The observer sees the selected fixed code identity, account, unit public
arguments, all ledger operation arguments/results and publications, public
proof/communication tokens, acceptance/rejection and unit return values. It
does **not** see private resource requests, certificate evidence, selected caller
items, witness/path acquisition traffic, or the session mask. There is no claim
against the prover, private transport observers, timing observers, arbitrary
witness providers, or an adversarial writable tree. Every known fixture leaf
has a computed valid path. `flags.member` is a real read-only public query of
the immutable two-element Boolean set; the insecure query exposes the XOR tag,
not the item. Membership and replay are computed, not universal-success
fallbacks. Both variants preserve the same ledger state and return unit.

`Item = a | b | c | d` belongs only to the experiment fixture. It is not the
circuit's private input type, and total fixture `findItem` is not an assumption
about arbitrary witnesses. The modeled circuit takes `FieldValue = ℕ` (a named
symbolic abstraction, not Compact Field arithmetic) and an arbitrary `Path`,
and checks both private leaf equality and public root membership. Its core
contract input includes the value, path and mask; the experimental public-input
projection hides them. The selected client supplies known values/paths.
Public journals and traces derive from actual evaluation, not a canned distribution.
The insecure modification takes a pure `(FieldValue → Bool)` classification
parameter. The fixture predicate compares with values 3 and 4; that predicate
is an experiment choice, not a classification claimed from Midnight's source.

The fixture models a depth-10 current-root tree with four occupied leaves and
empty padding, and collision-free symbolic node constructors. It does not
model historic roots, a private Set lookup, real Field encodings, or the
Midnight hash. Correspondence is manual source review against the
[official membership circuit](https://docs.midnight.network/concepts/how-midnight-works/keeping-data-private.md#making-use-of-merkle-trees),
[randomness-reuse warning](https://docs.midnight.network/concepts/how-midnight-works/keeping-data-private.md#randomness-and-rounds-in-commitments),
[ledger ADTs](https://docs.midnight.network/compact/data-types/ledger-adt.md),
and [disclosure semantics](https://docs.midnight.network/compact/reference/explicit-disclosure.md).
The cited private-data page is unversioned (reviewed 2026-10-07); the ADT
language/compiler versions and release caveats below still apply. No Compact
compiler correspondence or deployed circuit theorem is claimed.

### Generic resource replacement

`PrivacyReplacement.agda` proves replacement rather than only naming its
premise. `Transfer` is parameterized by the existing upstream `UCSetup`.
`Transfer.Replacement` takes real and ideal resource morphisms and a proof
`real ≤UC ideal`. The resources may have different adversary interfaces, but
must share their input and honest service interface.

For any honest context `context`, `InContext` defines:

```agda
realSystem  = context ∙ real
idealSystem = context ∙ ideal

system-emulates : realSystem ≤UC idealSystem
system-emulates = UC-compose emulates (≤UC-refl context)
```

The emulation assumption is on the **resource**, not on the assembled program.
`transfer` then uses upstream `UC.Robust.uc-preserves`:

```agda
transfer :
  (P : Predℰ A p) (Adm : Admissible C d) →
  ((s : (Y ⊗₀ Z) ⇒ (X ⊗₀ Z)) → ClosedUnder Adm s) →
  Robust P Adm idealSystem →
  Robust P Adm realSystem
```

Here `P` respects the setup's observational setoid, and the admissible
environments must remain admissible when composed with a simulator.
`transfer-unrestricted` supplies that closure proof when every environment is
allowed. These are the upstream property definitions, not a second security
notion or an assumption that the real system already satisfies the property.

The concrete entry points are:

- `ForProgram L Assertion program self initial`: builds a singleton core
  `Contract` and compiles its native protocol using `Protocol.Machine.morphism`.
- `ForContract L Assertion contract initial`: compiles the supplied core contract;
  inputs contain any private witness data. There is no communication-scheme argument.
- `ForProtocol context`: also supports a client/session wrapper such as the
  Merkle experiment's stateful two-call client.
- Each supplies `WithResources real ideal emulates` for compiled resource
  morphisms, and `WithProtocols real ideal emulates` for actual protocols whose
  output interface explicitly separates adversary and honest service ports.
  The resulting module exports `realSystem`, `idealSystem`, `system-emulates`,
  `transfer`, and `transfer-unrestricted`.

The application context has a unit adversary interface; the resource's adversary
interface is retained by graded composition. `compiled-assembly` proves that,
for an ungraded backend, this construction is the compiled native
`context ∘ᵖ backend`, up to unit-grade coherence. The proof uses upstream
`morphismCompose`; it does not assume compiler compositionality.

`ExactTransfer` instantiates the theorem at `UC.Model.Setup.StdSetup`.
`ComputationalTransfer` instantiates the same theorem at
`UC.Model.Family.Canonicalᴺ.StdSetup`, retaining negligible rather than merely
vanishing error. The latter requires a certified family context and predicates
stable under its negligible observation equivalence; an exact probability-zero
claim is not automatically such a predicate. There is no automatic polynomial
compilation claim for arbitrary DSL programs.

This completes the conditional resource-replacement step. One still proves the
desired property in the **ideal** assembled model. A local state invariant needs
its observation/adequacy argument before applying `transfer`; UC alone does not
transport hidden state. Likewise, the Merkle two-world theorem must be formulated
as a simulator-closed observable experiment before this robust-property theorem
applies: the generic theorem does not silently turn its honest ideal-resource
premise into security against every simulator.

A concrete resource can remain a module parameter. No proof-system construction
or cryptographic assumption is postulated inside the implementation. To instantiate
the computational theorem with actual ZK/communication resources, supply their
emulation proofs, matching code/account and public/private boundaries, certified
polynomial interaction allowances and a separate computational-time/PPT
admissibility argument. Interaction allowances alone do not prove PPT security.

#### Historical replacement verification (pre-port)

The pre-port runs recorded at local prototype commit `26ab5df` used the old API
and categorical-crypto `437dca12c85f096715fc06d9155146b3afc5f46e`.
They do not verify the current certified-transaction snapshot.

- On 2026-10-07, `PrivacySmoke`, `PrivacyReplacement` and `Smoke` checked.
  The compiled privacy experiment gave mass `1/1` for two accepted calls in all
  four histories, secure observer masses `0/1` versus `0/1`, and insecure masses
  `0/1` versus `1/1`.
- On 2026-10-08, a throwaway concrete `ForProgram (clear key) 7` instantiation
  checked `transfer-unrestricted` and `compiled-assembly` with reflexive resource
  emulation. Its proved-equivalent native composition accepted the correct key
  and rejected the wrong key with mass `1/1`. Direct generic graded-machine
  approximants at bounds 12 and 16 had not settled; bounds 24 and 100 timed out
  at 60 seconds. This was not evidence for a real cryptographic scheme.
- The shared-simulator example was also checked and executed. For either Boolean
  resource input, raw ideal left/right observations were `true/true`, real and
  shared-simulated ideal observations `false/false`, and broken-payload
  observations `true/false`. The wrapper evaluated the actual example definitions,
  rather than printing theorem values.
- Later parameterization and observation-boundary regressions exercised balance
  replay/exhaustion, mutable roots, distinct operation/assertion errors, private
  recipient results, explicit result declassification, query/publication leaks
  surviving abort, and admission-time guards. All seven safety Booleans and
  eight public-boundary Booleans returned `true`; the privacy masses above
  remained unchanged.

Successful historical checks had no `ModuleDoesntExport`, `UselessPublic`,
`UselessPrivate` or `DuplicateUsing` diagnostics; recorded escape-hatch scans
were empty. Some upstream compilation/check closures exhausted 3 GiB and used
8 GiB or, for the unified observation experiment, 16 GiB. Interrupted generated
Haskell was removed before regeneration; no theorem or library source was
weakened. Temporary wrappers and generated artifacts were removed.
These are historical model regressions, not current resource guidance,
deployed-chain checks or real-cryptosystem verification. The
[archived document][dsl-history] retains commands, outputs and package-specific
measurements.

## Scope and non-goals

Use ordinary Agda for computation and a small explicit language for effects:

- Values, records, functions, pattern matching, and recursion remain ordinary
  Agda. Data-dependent iteration is permitted.
- Caller and witness inputs remain ordinary private records unless designated
  public; effects expose ledger operations, assertions, actual publication, and
  authenticated chain-context requirements.
- Programs have executable semantics and can be embedded into `Protocol`s that
  interact with ZK and blockchain resources.
- Local invariants and adversarial protocol properties concern the same program.

There is no requirement that every expressible program be realisable as a fixed
circuit. Static circuit bounds, constraint counts, code generation, verified
compilation, and a general-purpose automated verification framework are out of
scope. Producing executable model code does not mean generating executable
Compact or establishing correspondence with its compiler output.

### Coverage profile and Midnight correspondence references

The first application is a **post-bootstrap, single-account authority model**
with public ledger observations and one selected atomic segment. It is not yet
a specification of every Passport custody/grant/client feature or every Compact
program. Extend operation families and protocol resources only for features
needed by the claimed property; do not turn this into a compiler or VM project.

| Feature | Representation or required boundary |
|---|---|
| Values, records, generics, branches, local calls, loops | Ordinary Agda; circuit bounds and syntax parity are not requirements |
| Scalars and point map/set operations | Concrete cells or typed operations with source-matching dependencies |
| Counters, predicate queries, reset, nested/overlapping storage | Operation-specific preparation/admission; no fictitious non-overlap or exact-snapshot rule |
| Merkle paths, trees and history | Ordinary data/pure crypto plus root/history operations; historic membership is not current-root equality |
| Witness values and evolving private state | Private evidence; honest acquisition/response order and private-state persistence in the client protocol |
| Private circuit arguments and returned data | Separate caller inputs/public projection, communication binding, and recipient observations |
| Compact `disclose` and events | Annotation is not publication; model actual ledger/output/log sinks |
| Self and asserted time bounds | Bound account and authenticated admission conditions |
| Caller, submitter and token balances | Typed authenticated queries/conditions when needed; balance reads use the documented execution-start snapshot |
| Assets and coin operations | Coin data/crypto can be pure; global offers, ownership, nullifiers, mint authority, exact-once claims and qualification need transaction semantics |
| Cross-contract and multiple calls | Linked, ordered invocations in an atomic segment; not separate interleavable submissions |
| Constructors, defaults, sealed storage, bootstrap | Explicit initialization/lifecycle constraints; deployment registration/address allocation in the chain protocol if included |
| Hashes, signatures, curves, numeric types | Pure parameters or constrained relational witnesses; preserve encodings, weak-key checks, checked casts and modular versus bounded arithmetic |
| Program identity and upgrades | Fixed definitions initially; registries/composition must bind definition/version or verifier-key identity |
| Fees, checkpoints and multiple segments | Excluded from account rollback theorem unless modelled explicitly; no claim of whole-transaction rollback |

Primary correspondence references:

- [Compact language reference](https://docs.midnight.network/compact/reference/compact-reference.md),
  including [witness/private-state management](https://docs.midnight.network/compact/reference/compact-reference.md#declaring-witnesses-for-private-state-management)
  and [generated client state threading](https://docs.midnight.network/compact/reference/compact-reference.md#exports-of-the-generated-typescript-code).
- [Ledger ADTs](https://docs.midnight.network/compact/data-types/ledger-adt.md)
  for counters, collection operations, kernel queries and coin qualification.
- [Explicit disclosure](https://docs.midnight.network/compact/reference/explicit-disclosure.md)
  and [private-data patterns](https://docs.midnight.network/concepts/how-midnight-works/keeping-data-private.md)
  for actual public ledger observations and Merkle membership privacy.
- [Standard-library API](https://docs.midnight.network/compact/standard-library/exports.md)
  for crypto, numeric/curve domains, time and shielded/unshielded assets.
- [Transaction building blocks](https://docs.midnight.network/concepts/how-midnight-works/building-blocks.md)
  and [transaction semantics](https://docs.midnight.network/concepts/how-midnight-works/semantics.md)
  for communication commitments, call linking, global asset validation and
  atomicity/partial success.

Pin the application toolchain, runtime, ledger and source revision. At review,
the ADT page labels itself language **0.26.0/compiler 0.34.0**.
[Toolchain 0.34.0](https://docs.midnight.network/relnotes/compact/toolchain-0.34.0.md)
adds shielded operations in cross-contract callees;
[0.35.0/language 0.27.0](https://docs.midnight.network/relnotes/compact/toolchain-0.35.0.md)
adds `caller`, more curves/signatures, and runtime callee resolution, and changes
key validation. Its notes say ledger 9 is not yet on public networks and direct
public-network developers to 0.31.x. Some live reference descriptions lag those
release notes; do not merge different versions into an unsupported semantic
claim. These are correspondence caveats, not circuit-realisation restrictions.

## Implemented semantics

Pure computation uses ordinary Agda. Effects use typed ledger operations,
assertions, publication and deferred chain-time requirements; caller inputs
and witness acquisition are not automatically public effects.

### 2. The small effect language

[`Program.agda`](../src/Midnight/ContractDSL/Program.agda) defines the effect
language, evaluator and ordered journal. Compact's `disclose` annotation is not
a DSL operation: the model omits the annotation itself rather than treating it
as publication. Actual ledger queries, publications and explicitly declassified
results determine observations. This does not model Compact's disclosure checker
or establish an information-flow guarantee.

Evaluation uses a private working ledger view: reads see earlier writes.
Success records the result, working state and ordered journal; failure discards
the proposed journal. [`ObservedExecution.agda`](../src/Midnight/ContractDSL/ObservedExecution.agda)
also records observations before an abort and proves that its outcome equals
core evaluation. Already-emitted client I/O is not rolled back.

Admission replays the certified journal against the actual chain state.
`Ledger.Execution.apply` recomputes `prepare` and checks the recorded result;
there is no arbitrary state-transformer submission route or whole-state
snapshot-equality requirement. Exact reads, blind counter deltas and predicate
queries therefore have different dependencies. Two eligible blind increments
can both commit; an exact stale read rejects. A predicate can remain valid after
its underlying value changes. An unconditional write can overwrite a concurrent
change. Account field read/write increments must not be replaced with blind
counter deltas: see the
[account primitive boundary](conformance-recovery.md#ledger-primitive-boundary).

Replay commits its resulting state, not the stale preparation working copy.
If any operation, time condition or target check fails, none of the selected
account segment's changes commit. This does not establish rollback of fees,
other successful segments or external witness/prover traffic. `Submission.now`
is the admission context used for deferred time conditions, not a check of the
client's clock during preparation.

The certified transaction proves evaluation of the fixed entrypoint and input;
it is not a public ZK proof. Core admission does not implement proof issuance,
public proof verification or communication commitment binding. The experimental
client's ideal tokens must not be mistaken for those facilities.

### Source correspondence examples

[`Lock.agda`](../src/Midnight/ContractDSL/Lock.agda) models the official
[`clear` example](https://docs.midnight.network/compact/reference/writing.md#local-state-and-computations).
It checks the set flag and derived authority, clears the flag and increments
the round. The source derives authority by hashing the round and secret with
`persistentHash` and the `"midnight:examples:lock:pk"` domain; it is not a
digital-signature scheme. The documentation's complete program pins language
**0.16**. Exact encoding and implicit counter reads need manual review for a
newer toolchain; no compilation or execution of that Compact source is asserted.
Accepted-transition safety is a witness-relation result, not witness extraction,
preimage resistance, unlinkability or privacy against a prover.

The frozen compiler
[counter example](https://github.com/LFDT-Minokawa/compact/blob/66d355efffe9e77b3814cebc0d50a28c95494420/examples/adt/exports/counter.compact)
instead performs `c.increment(disclose(amount))` without an exact read.
It distinguishes delta semantics from read/replace semantics. This source pin
is a development snapshot, not a claim about every released toolchain.

### History privacy and correlation leak

The official [Merkle membership circuit](https://docs.midnight.network/concepts/how-midnight-works/keeping-data-private.md#making-use-of-merkle-trees)
checks that the supplied path's leaf is the private item and that its computed
root matches the ledger root. The insecure variant is this experiment's
modification, not Midnight source: it additionally queries the public Boolean
set with `classify(item) xor mask`. The leak is the query argument, not the
`disclose` annotation. Both flags are present in the fixed fixture, so both
variants succeed, return unit and leave the ledger unchanged; they do not have
the same journal or necessarily the same cost or proof bytes.

The client samples one private uniform mask per session and reuses it for two
separate preparation/submission pairs. Proof and communication tokens are fresh
per invocation. The fixture has four known members: `classify` is false for
`a,b` and true for `c,d`. Compare histories `(a,b)` and `(a,c)` **within each
fixed code identity**, with the same public fixture and metadata. A single tag
is uniform, but the XOR of the two tags equals the XOR of the classifications.
The correlation observer therefore has probability gap **1**, guessing success
**1** and advantage over random guessing **1/2** for the insecure variant.
The attack needs no hardness assumption and does not break a ZK primitive.

[`Privacy.agda`](../src/Midnight/ContractDSL/Privacy.agda) proves the secure
ideal-resource history theorem from its program/client agreement premise.
[`PrivacySmoke.agda`](../src/Midnight/ContractDSL/PrivacySmoke.agda) proves equal
secure joint observations, the insecure gap-one refutation and successful
admissions in all four histories. Thus privacy is not obtained by universal
rejection. `fresh-pair-quarter` separately shows that fresh independent masks
make all four tag pairs equiprobable; that diagnostic alone is not a privacy
proof of the entire application. The observer, ideal resources and exclusions
are those in the [experiment boundary](#ideal-resource-merkle-history-experiment),
not arbitrary witness providers or real cryptographic services.

## Proof interface and resource assumptions

The current outcome-based Hoare rules, replay refinement and admission lifts
are linked in [Current core](#current-core). Safety of accepted transactions,
eligible positive execution and relational privacy are separate conclusions.
Invariants must cover every entrypoint that can modify their relevant state,
not only honest calls or a stale preparation view.

For a real-resource interpretation, distinguish proof soundness (existence of
satisfying evidence), knowledge soundness (extraction), completeness (positive
execution), communication binding (authentication), hiding and zero knowledge
(privacy), and signature security (authorization). None follows merely from
the certified core transaction type. A local hidden-state invariant also needs
an observation-adequacy argument before UC property transfer; historical
properties may need a stateful observer.

## Manual correspondence review

For each implementation-shaped specification, record the implementation revision
and review the following against the actual circuit:

- Caller inputs, their public projection, witness trace, authentication gates,
  challenge bindings, and key validation.
- Assertion order, operation-specific dependencies/updates, and segment rollback.
- Public ledger observations, events, actual publication sinks, private material,
  and caller-result communication binding.
- Chain-time/context conditions and operation-specific validation at admission.
- Numeric widths, overflow/partial operations, storage representation, and
  cryptographic encodings abstracted by the model.
- Any omitted operation and why it cannot invalidate the claimed property.

Mathematical numbers, maps, and structured credentials are acceptable modelling
aids. If a representation detail affects a theorem, retain it or make the
corresponding restriction explicit. In particular, unbounded-natural arithmetic
does not establish correctness at bounded-integer exhaustion.

Manual review is the link to implementation, not a mechanised compiler theorem.
Keep separate labels for design obligations, checked model theorems, resource
assumptions, manual correspondence evidence, and executed implementation checks.

## Shared-simulator replacement and remaining limits

[`PrivacyReplacement.agda`](../src/Midnight/ContractDSL/PrivacyReplacement.agda)
extracts a simulator once from resource emulation using upstream `≤UC⇒dummy`.
`context-simulation` uses that same simulator for every honest context,
challenge world, prefix, observer and schedule. It does not extract unrelated
simulators from the two assembled worlds.

`Replacement.TwoWorld.transfer-observation` transfers ideal equality under that
shared simulated observer to real equality. `transfer-private` requires ideal
privacy for every resource-grade simulator and admissible real-interface
observer after regrading. `transfer-closed` instead requires privacy for
admissible ideal-interface observers plus closure under simulator composition.
A narrower simulator class needs a separate proof that the extracted simulator
belongs to it; emulation alone does not provide that membership.

At the exact setup the readout compares both true and false verdict
subprobabilities at every positive rational slack, including prefixes.
Always rejecting is not divergence; missing termination mass is preserved.
There is no promised finite settling budget for arbitrary machines.

[`PrivacyReplacementExample.agda`](../src/Midnight/ContractDSL/PrivacyReplacementExample.agda)
is a finite deterministic demonstration using upstream `StdUC`, Cartesian sets
and Boolean tests, not a cryptographic implementation. On resource input `b`,
the ideal adversary sees `b`, the real adversary sees `not b`, and both honest
ports supply `(b, not b)`. The negation simulator proves emulation. The contexts
read the first component or complement the second; the ideal payload invariant
makes them agree for every simulator and prefix observer. `real-private` and
`shared-observer-transfer` exercise relational transfer. The correlation
observer differs between the unsimulated ideal and real systems but agrees
after simulation, showing why honest-only ideal privacy is insufficient.
`contexts-sensitive` breaks the payload invariant with `(b,b)` and distinguishes
the contexts. `rejection-not-divergence` distinguishes finite rejection
observations; actual machine divergence is handled by the exact setup, not by
this finite alphabet.

The DSL is not an end-to-end generic ZK specification tool. Current limitations
include:

- No issued public proof/communication-artifact lifecycle, binding commitment
  construction, recipient-authorization theorem or malicious-artifact security.
  The ideal session's `seal-law` is equality with `idealStep`, not UC emulation.
- No generic adaptive, variable-length application privacy theorem with evolving
  private/public state and arbitrary failures. The Merkle application theorem
  concerns its fixed honest two-call policy; generic abort/leak regressions do
  not establish that broader theorem.
- No end-to-end Merkle theorem connecting its local ideal-resource proof to
  simulator-closed real-resource privacy through the generic replacement result.
- No general evolving scheduling/progress, probabilistic safety or fairness
  theorem. Time eligibility does not imply eventual acceptance.
- No instantiated negligible-stable application privacy or PPT theorem.
  Certified interaction allowances alone do not bound computation or message size;
  arbitrary Agda programs need not have polynomial execution.

## Historical design record

The [immutable pre-cleanup document][dsl-history] retains the uncompiled API
pseudocode, proposed theorem signatures, example-first proof targets, and
package-by-package generic ZK remediation roadmap, including the local
`26ab5df` prototype record and its detailed execution evidence. `Interpreter`,
`CommunicationScheme`, `ExactCommunication`, `El` and the old certificate API
in that record are not current exports. Use the source links above for the
implemented API. Historical checks do not verify this working tree.

[dsl-history]: https://github.com/input-output-hk/arc-passport-formal-spec/blob/ee3f03062c8a455bc321c4a3518380b642152237/docs/contract-specification-dsl.md
