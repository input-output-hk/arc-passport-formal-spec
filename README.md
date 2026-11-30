# Midnight Passport — formal specification

An [Agda](https://agda.readthedocs.io/) formal specification of the Midnight
Passport project.

## Start here

[`Passport`](src/Passport.lagda.md) is the formal reading guide. **Specification**
introduces the models; **Properties** starts with transaction safety and states
which guarantees belong to which model. **General theory** is optional background;
**Conformance testing** distinguishes implementation comparisons from proofs.

The [proof status report](docs/proof-status-report.md) is the inventory of checked
claims and their limits; [security properties](docs/security-properties.md)
records the proposed promises.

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
