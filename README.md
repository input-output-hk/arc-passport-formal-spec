# Midnight Passport — formal specification

An [Agda](https://agda.readthedocs.io/) formal specification of the Midnight
Passport project.

## Start here

[`src/Passport.agda`](src/Passport.agda) is the formal entry point, in this order:

1. **Full pinned-account local execution and history/security results.**
   The [conformance plan](docs/conformance-testing-plan.md) owns the pinned
   comparison, coverage and reproduction evidence.
2. **Independent finalized-ledger and custody architecture.**
   See the [ledger model](docs/finalized-ledger.md) and
   [custody architecture](docs/account-custody.md).
3. **Local VM support**, within the
   [conformance scope](docs/conformance-testing-plan.md).
4. **Earlier recovery-admission model.**
   See the [recovery specification](docs/recovery-specification.md) and
   [recovery assurance](docs/conformance-recovery.md).

Local execution does not establish native ledger adoption, P11 transaction
safety or compiler refinement. The custody architecture retains explicit relay
premises. The earlier recovery model is distinct from pinned-account execution.

The [proof status report](docs/proof-status-report.md) is the inventory of checked
claims and their limits; [security properties](docs/security-properties.md)
records the proposed promises, not a list of established guarantees.

Supporting material: [cryptographic assumptions](docs/cryptographic-assumptions-audit.md),
[commitment binding](docs/commitment-binding-audit.md),
[ledger-adoption boundary](docs/ledger-adoption-boundary.md), and the
[runtime transition monitor](docs/conformance-recovery.md#runtime-transition-monitor).

## Contract DSL

See the [DSL guide](docs/contract-specification-dsl.md) for the language and its
supporting interfaces.

### Protocol adapter

See the [protocol boundary](docs/recovery-specification.md#protocol-and-observation-boundary)
for the recovery model's admission and observation interface.

## Project standards

[Project guidelines](docs/project-guidelines.md) define readability and navigation
requirements; the [agent workflow](docs/agents/workflow.md) and
[reviewer instructions](docs/agents/readability-reviewer.md) define mandatory review.

## References

- **Main repository:** [midnightntwrk/passport](https://github.com/midnightntwrk/passport)
  ([upstream promises](https://github.com/midnightntwrk/passport/blob/main/docs/plans/PROMISES.md))
- **Rendered documentation:** <https://input-output-hk.github.io/arc-passport-formal-spec/>
