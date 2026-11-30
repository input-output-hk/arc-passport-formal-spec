# Contract specification DSL

## Status and purpose

This document describes the implemented executable Agda language for specifying
Passport contract programs, its safety results, and separate ideal-resource
history-privacy and conditional resource-replacement results. It is not a proof
about deployed circuits or an end-to-end generic ZK tool. Its Passport application
is the [recovery specification](recovery-specification.md).

Compact, ZKIR and their compilation pipelines are outside the model.
Relating a specification program to a circuit requires manual source review.

[`pagda.nix`](../pagda.nix) pins categorical-crypto to
`f280e04f34a6d893fcf48b0f9b2845bc045122ea`. Relevant upstream modules are:

- `CategoricalCrypto.Protocol`: stateful programs with `St`, `init`, and `step`,
  using `Calls` for finite interactions, probabilistic choice, and divergence.
- `CategoricalCrypto.Protocol.Observe`: execution, observations, and event bounds.
- `CategoricalCrypto.UC.Model.Setup`: the existing concrete `UCSetup` instance.
- `CategoricalCrypto.Examples.ChimericLedger.Property` and `Transfer`: examples
  separating observable properties, internal-state properties, and their transfer.

### Current core

The implementation lives in [`src/Midnight/ContractDSL`](../src/Midnight/ContractDSL/).
Recovery uses this core directly; the experimental privacy client is a separate
observation and transport boundary.

Start with [`Program`](../src/Midnight/ContractDSL/Program.agda) and
[`Contract`](../src/Midnight/ContractDSL/Contract.agda); read the generic
statements in [`Properties`](../src/Midnight/ContractDSL/Properties.agda)
(proved in `ReplayProof`) and
[`AdmissionProperties`](../src/Midnight/ContractDSL/AdmissionProperties.agda).

The central safety lift relates accepted replay to evaluation at the actual
admission state, not just the client's old view. `admissions-preserve` lifts
entrypoint preservation over every finite admission trace, including rejection.
[`Protocol`](../src/Midnight/ContractDSL/Protocol.agda) connects this result to
native protocol reachability. In
[`Experiment.Properties`](../src/Midnight/ContractDSL/Experiment/Properties.agda),
`system-admissions` relates reachable `Runtime.ledgerState` values in the
composed transport client to core admission traces. The module also proves
public-admission correspondence. Rejection preserves chain state.

The [Hoare rules](../src/Midnight/ContractDSL/Hoare.agda) follow the program's
binds. `bind-success` recovers the intermediate `Finished` result, the
continuation's successful evaluation, and the concatenation of their journals.
`hoare-pure`, `hoare-assert`, `hoare-ledger` and `hoare-bind` compose the
outcome-based `Hoare` judgment. Ledger and assertion rules cover failure and
success; `onSuccess` restricts preservation to successful outcomes. These rules
impose no account policy.
Concrete applications are recovery's authority/execution proofs,
[`Balance.send-details`](../src/Midnight/ContractDSL/Balance.agda) (positive,
funded transfers and conservation), and
[`PublicBoundary.query-input-details`](../src/Midnight/ContractDSL/PublicBoundary.agda)
(a read-only membership query with its observed result and journal).

For admission, `Eligible⇒admit` packages same-view replay under explicit target
identity and `Eligible now j` premises. `Eligible` means every `required`
condition in journal `j` holds at `now`; it does not assert freedom from ledger
conflicts. `accepted-eligible` establishes it for every accepted journal.
Time eligibility does not imply eventual acceptance; these results do not
cover general evolving scheduling, probabilistic safety or fairness.
Recovery-specific readiness, authority and exact journal specifications remain
local; the journal specifications are independent of evaluation.

### Ideal-resource Merkle history experiment

The executable [correlation experiment](#history-privacy-and-correlation-leak)
uses the core contract API through the experimental observation boundary below.

`HistoryPrivacy` uses the `UC.Model.Setup` evaluation setoid on
machine runs. The theorem compares both verdict masses at every positive slack;
`Protocol.Machine.Agree.prAgree` connects those machine approximants to actual
`Protocol.Observe.runObs` distributions. `lift-privacy` quantifies over every
finite upstream strategy on the public session interface, including repeated
session starts and malformed scheduling. Its program/client premise is a
mask-preserving agreement of the selected entry identities and program bodies
for both fixed calls. The generic execution reports, statements and admission
verdicts then correspond, even though the private draft certificates differ.
This is a sufficient premise for the fixed honest two-call policy, not a
completeness result for arbitrary couplings or a theorem for adaptive,
variable-length applications with evolving state and arbitrary failures.

[`Experiment.Runtime.client`](../src/Midnight/ContractDSL/Experiment.agda)
builds a certified core transaction and a separate experimental artifact.
`bridge now initial` rejects invalid transport envelopes before core admission
and delegates valid ones to `Protocol.toProtocol initial`.

Each preparation samples a fresh Boolean communication artifact; the ideal
private proving resource separately samples a fresh proof token.
`PrivacyResources.seal-law` is pointwise equality with `idealStep`, not UC
emulation. Resource requests carry a private `CertifiedDraft` (transaction and
artifact); `Runtime.Claim` exposes only the projected public input, target,
entry, artifact and journal. The simulator commitment relation is deliberately
non-binding (`PublicBoundary.simulator-not-binding`). The tokens do not
implement issuance, binding commitments, public proof verification, recipient
authorization or malicious-submission security.

The observer sees fixed code identity, account, unit public arguments, ledger
operation arguments/results and publications, public proof/communication
tokens, verdicts and return values. It does not see private resource requests,
certificates, selected items, witness/path acquisition traffic or the session
mask. The result does not cover the prover, private transport or timing
observers, arbitrary witness providers or an adversarial writable tree.
[`Observation`](../src/Midnight/ContractDSL/Observation.agda) lifts hidden-state
call-tree couplings (`coupled-read`, `Relational.observations`) using upstream
`runWith⊥-bisim`. [`PublicBoundary`](../src/Midnight/ContractDSL/PublicBoundary.agda)
tests private Boolean inputs/results, explicit result declassification,
publication/query leaks, failure traces, rejection and wrong accounts.

In [`Merkle`](../src/Midnight/ContractDSL/Merkle.agda), `checkSecure` and
`checkInsecure` take `FieldValue = ℕ` (symbolic, not Compact Field arithmetic)
and an arbitrary untrusted `Path`, checking private leaf equality and public
root membership. The core input includes value, path and mask; the public
projection hides all three. Only the fixture uses `Item = a | b | c | d` and a
total `findItem`: its client supplies known values with computed valid paths,
not a witness finder for arbitrary inputs. Journals and traces come from actual
evaluation. The insecure modification adds a read-only `flags.member` query,
parameterized by a public pure classification function.

The [fixture](../src/Midnight/ContractDSL/MerkleFixture.agda) uses a depth-10
current-root tree with four occupied leaves, empty padding and collision-free
[symbolic node constructors](../src/Midnight/ContractDSL/SymbolicDigest.agda).
It does not model historic roots, a private Set lookup, real Field encodings
or the Midnight hash. Review correspondence manually against the
[official membership circuit](https://docs.midnight.network/concepts/how-midnight-works/keeping-data-private.md#making-use-of-merkle-trees),
[randomness-reuse warning](https://docs.midnight.network/concepts/how-midnight-works/keeping-data-private.md#randomness-and-rounds-in-commitments),
[ledger ADTs](https://docs.midnight.network/compact/data-types/ledger-adt.md),
and [disclosure semantics](https://docs.midnight.network/compact/reference/explicit-disclosure.md).
Use the [version-specific correspondence guidance](#coverage-profile-and-midnight-correspondence-references).

### Generic resource replacement

[`PrivacyReplacement.agda`](../src/Midnight/ContractDSL/PrivacyReplacement.agda)
defines `Transfer` over the upstream `UCSetup`. `Transfer.Replacement` takes
real and ideal resource morphisms and a proof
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

The property must hold in the **ideal** assembled model. UC does not transport
hidden state: a local invariant needs observation adequacy, and a historical
property may need a stateful observer. Using robust transfer for the Merkle
result would require an observable formulation with simulator-closed
admissibility, not supplied by the honest ideal-resource proof.

No cryptographic construction or assumption is postulated, and no
negligible-stable application privacy or PPT theorem is instantiated. Actual
ZK/communication resources require emulation proofs, matching code/account
and public/private boundaries, certified polynomial interaction allowances,
and separate PPT admissibility: interaction allowances do not bound
computation or message size.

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

The Passport application is a **post-bootstrap, single-account authority
model** with public ledger observations and one selected atomic segment. It
does not specify all Passport custody, grant or client features.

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

Pin the application toolchain, runtime, ledger and source revision. The cited
ADT reference describes language **0.26.0/compiler 0.34.0**.
[Toolchain 0.34.0](https://docs.midnight.network/relnotes/compact/toolchain-0.34.0.md)
adds shielded operations in cross-contract callees;
[0.35.0/language 0.27.0](https://docs.midnight.network/relnotes/compact/toolchain-0.35.0.md)
adds `caller`, more curves/signatures, and runtime callee resolution, and changes
key validation. The latter notes distinguish ledger 9 from the public-network
toolchain for that release. Check the references against the pinned release
rather than combining semantics from different versions.

## Implemented semantics

### 2. The small effect language

[`Program.agda`](../src/Midnight/ContractDSL/Program.agda) defines assertions,
publication, deferred chain-time requirements and typed ledger effects.
[`Ledger.agda`](../src/Midnight/ContractDSL/Ledger.agda) indexes operations,
results and failures by `Kind`. The model omits Compact's `disclose` annotation
rather than treating it as an operation or publication. Actual ledger queries,
publications and explicitly declassified results determine observations.
This does not model Compact's disclosure checker or establish an
information-flow guarantee.

Evaluation uses a private working ledger view: reads see earlier writes.
Success records the result, working state and ordered journal; failure discards
the proposed journal. [`ObservedExecution.agda`](../src/Midnight/ContractDSL/ObservedExecution.agda)
also records pre-abort observations; `execute-correct` equates its outcome
with `Program.eval`. Already-emitted client I/O is not rolled back.

A `Transaction` carries its input, build view and finished execution with a
proof of evaluation for the fixed entrypoint. This is not a public ZK proof.
Malformed raw evidence cannot inhabit this type; conformance adapters reject
it before core admission. The receiving contract fixes `self`, checks the
target and replays the certified journal against the actual chain state.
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

### Source correspondence examples

[`Lock.agda`](../src/Midnight/ContractDSL/Lock.agda) models the [`clear`
entrypoint](https://docs.midnight.network/compact/reference/writing.md#local-state-and-computations)
from the official [lock example](https://docs.midnight.network/compact/reference/writing.md).
It checks the set flag and derived authority, clears the flag and increments
the round. The source derives authority by hashing the round and secret with
`persistentHash` and the `"midnight:examples:lock:pk"` domain; it is not a
digital-signature scheme. The documentation's complete program pins language
**0.16**. Exact encoding and implicit counter reads need manual review for a
newer toolchain; no compilation or execution of that Compact source is asserted.
Accepted-transition safety is a witness-relation result, not witness extraction,
preimage resistance, unlinkability or privacy against a prover.
`clear-safety` and `accepted-clear` cover the accepted transition; the bounded
round invariant holds at reachable states through both the native protocol
and the experimental client.

[`Balance`](../src/Midnight/ContractDSL/Balance.agda) checks transfer,
failure and replay on an independent
[two-account ledger](../src/Midnight/ContractDSL/BalanceLedger.agda), lifting
conservation through both interfaces. [`MerkleState`](../src/Midnight/ContractDSL/MerkleState.agda)
checks matching-root success, updates, stale rejection and fresh acceptance,
and mutable flags over the shared lock/Merkle
[ledger operations](../src/Midnight/ContractDSL/MidnightLedger.agda).

The frozen compiler
[counter example](https://github.com/LFDT-Minokawa/compact/blob/66d355efffe9e77b3814cebc0d50a28c95494420/examples/adt/exports/counter.compact)
instead performs `c.increment(disclose(amount))` without an exact read.
It distinguishes delta semantics from read/replace semantics. This source pin
is a development snapshot, not a claim about every released toolchain.

### History privacy and correlation leak

The insecure query exposes `classify(item) xor mask`, not the item or a
`disclose` annotation. Both flags are present in the fixed fixture: both
variants return unit and leave the ledger unchanged, without claiming the
same journal, cost or proof bytes.

The client samples one private uniform mask per session and reuses it for two
preparation/submission pairs. Compare `(a,b)` and `(a,c)` **within each fixed
code identity**, with the same public fixture and metadata. The fixture's
classification tests values 3 and 4 (true for `c,d`, false for `a,b`); it is
not taken from Midnight's source. One tag is uniform, but `paired-tags` shows
that XORing both tags cancels the mask. The insecure observer's probability
gap and guessing success are both **1**, with advantage **1/2** over random
guessing. This needs no hardness assumption and does not break a ZK primitive.

[`Privacy.agda`](../src/Midnight/ContractDSL/Privacy.agda) discharges
`ProgramHistoryPrivacy` for the secure histories and applies `lift-privacy`
in `secure-history-private`.
[`PrivacySmoke.agda`](../src/Midnight/ContractDSL/PrivacySmoke.agda) separately
checks the upstream composition over five activations (a session start and two
preparation/submission pairs): secure joint-observation equality, two accepted
calls with probability one in all four histories, and insecure observer true
masses of zero and one, refuting the same `HistoryPrivacy`.
`fresh-pair-quarter` shows that fresh independent masks make all four tag pairs
equiprobable, not that the whole application is private.

The fixture's `successful` and `admitted` results require a matching root and
both flags present; `fixture-successful` uses the
[initialized fixture state](../src/Midnight/ContractDSL/FixtureLedger.agda).
Wrong-leaf and wrong-root rejection are checked separately. The privacy results
are limited to the [experiment boundary](#ideal-resource-merkle-history-experiment).

## Proof interface and resource assumptions

Safety of accepted transactions, eligible positive execution and relational
privacy are separate conclusions. Invariants must cover every entrypoint
that can modify the relevant state.

A real-resource interpretation must distinguish proof soundness (existence of
satisfying evidence), knowledge soundness (extraction), completeness (positive
execution), communication binding (authentication), hiding and zero knowledge
(privacy), and signature security (authorization). Evaluation certification
does not establish these resource properties.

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

Exact replacement compares both verdict subprobabilities at every positive
rational slack, including prefixes. Always rejecting is not divergence:
missing termination mass is preserved, without a finite settling bound for
arbitrary machines.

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

No end-to-end Merkle theorem connects the honest ideal-resource proof to
simulator-closed real-resource privacy.

## Running the DSL fixtures

From the repository root, type-check the shared-simulator demonstration and
run the following fixtures: [`Smoke`](../src/Midnight/ContractDSL/Smoke.agda)
exercises assembled lock, balance and mutable-root Merkle strategies through
the experimental client (success, operation/assertion failures, valid replay
and current-state conflicts); `PublicBoundaryMain` runs the public-boundary
regressions, and `PrivacySmokeMain` exhausts the rational privacy distributions.

```sh
LC_ALL=C.UTF-8 pagda --useUntracked false check \
  src/Midnight/ContractDSL/PrivacyReplacementExample.agda -- +RTS -M8G -H1G -RTS

for fixture in SmokeMain PublicBoundaryMain PrivacySmokeMain; do
  LC_ALL=C.UTF-8 pagda --useUntracked false check \
    "src/Midnight/ContractDSL/$fixture.agda" -- \
    --compile --compile-dir=_build/dsl-fixtures --ghc-flag=-O0 +RTS -M8G -H1G -RTS &&
    "_build/dsl-fixtures/$fixture"
done
```

The [archived DSL guide](https://github.com/input-output-hk/arc-passport-formal-spec/blob/ee3f03062c8a455bc321c4a3518380b642152237/docs/contract-specification-dsl.md)
preserves the original prototype and certified-transaction port records,
including their reproduction commands, results and superseded design notes.
