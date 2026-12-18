# Verification policy

This policy defines **the meaning of each claimed scope**, not a blanket
certificate for the AxiomGP library or an entire method family. Current
status is read from `verification/current.json`,
`verification/theorems.json` and `research/roadmap.json`. The generated
[progress](progress.md) and [closure register](l2-closure.md) describe
committed manifests; actual verification requires fresh matching evidence.

## Meaning and acceptance of levels

| Level | Requirement | Insufficient evidence |
| --- | --- | --- |
| L0 | Formal mathematical specification: input/output types, hypotheses, model, intended quantity and exceptional cases. | An informal README or literature citation alone. |
| L1 | Terminating, executable reference for the scoped operation and domain, with explicit rejection/unsupported behavior. A rational reference is appropriate for finite algebra. | Noncomputable real definitions, untested pseudocode or sample outputs alone. |
| L2 | Named, kernel-checked structural claims of the reference (e.g. accepted residual, admissible outputs, PSD, mass conservation, exact constraint preservation), with exact scope, reproducible regression and axiom receipts. | A checked example, a related theorem, or just a larger theorem count. |
| L3 | Mathematical correspondence to the specified target probability law or optimization/operator problem (e.g. conditional distribution, solver equivalence/completeness, correctness of integration, applicable convergence or approximation bounds). State precise assumptions, norm, error notion, limits and supported algorithm variant. | Moment equality alone as distributional proof, an algebraic residual as totality or a single numerical experiment as convergence. |
| L4 | L3 obligations applicable to the operation **plus** native-source/refinement and machine-level correctness: rounding/finite-precision and error bounds, valid machine sizes/layout/ownership, RNG law/replay as applicable, numerical failure and stopping behavior, and evidence bound to native versions and execution path. | Compiling Rust, passing differential tests, or matching a provider's level metadata. |

The levels are scoped; a purely law-level result can be proved before an
executable reference, but must not be assigned a fictitious L1 computation.
Pair noncomputable real definitions with executable relations where
meaningful. Distinguish proof of accepted-output soundness from
acceptance/termination under stated hypotheses and completeness. Correct
model specification does not imply a verified numerical implementation.

**Current tooling accepts only L0–L2 scope entries.** Upgrade
`scripts/audit.py`, manifest rules, generated views and tests in a separate
reviewed task before recording L3 or L4 scope entries; the current audit
explicitly rejects other levels. Do not disable that check or simply permit
new labels. Introduce level-specific required evidence and fail-closed
checks before promotion. Roadmap subject statuses currently use
`planned`, `partial_L2`, `reference_L2`; a scope's L2 label is not sufficient
to mark a subject complete. Retain specific completion boundaries and
all open law/native obligations in the relevant manifest/roadmap notes.

## Examples of what checked properties mean

- A checked solve satisfies its documented residual on success; singular
  support and exact constraints must be explicit. A sound accepted factor
  or pseudoinverse witness does not on its own establish a total factorizer.
- A Gaussian covariance congruence, Joseph PSD or supported residual
  theorem is a finite moment statement, not automatically a regular
  conditional probability law/disintegration theorem. Some current scopes
  contain real finite Gaussian law bridges; use their exact statements.
- A PSD precision stencil, element assembly or law of a finite model
  does not establish convergence to a continuum SPDE.
- A certified entrywise kernel value interval is not a PSD theorem.
  Gram validity and evaluator error have different proof obligations.
- Finite Vecchia exact factor/model reconstruction is not an approximation
  guarantee relative to an arbitrary dense GP; Krylov residual is not
  automatically a norm-error bound. A pathwise Brownian subdivision
  identity is not a stochastic bridge independence law. Local adaptive
  tolerance is not a global strong/weak convergence bound.
- A deterministic RNG tape and disjoint addresses are not proof of
  statistical independence. A matching provider evidence record is not
  authenticated proof inheritance. No silent numerical regularization.

Review actual hypotheses/theorems instead of relying on the examples to
infer that a particular open claim has or has not been solved.

## Audit and trust boundary

Use pinned Lean 4.36.0 and Mathlib at
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Reuse Mathlib probability/measure
and Gaussian results where applicable. FloatSpec and native-refinement tools
such as Aeneas/Charon are future candidates, not current requirements;
evaluate theorem/toolchain compatibility and trusted boundaries before use.

`lake build` builds the library and reference-guard root.
`python3 scripts/audit.py` enumerates committed theorem declarations,
invokes Lean `#print axioms`, requires the exact receipt set and checks
the committed standard axiom allow-list (`propext`, `Classical.choice`,
`Quot.sound`). It compiles each reference fixture and rejects certain
placeholders and trust escapes. The inventory recognizes a deliberately
narrow syntax; it is not a general Lean parser or a proof of absence of
all possible trust boundaries. Review new declaration syntax and upstream
dependencies. A compiling fixture does not establish a general theorem.
Do not add another axiom, use unapproved trust escapes, suppress errors
or modify existing fixtures/theorems to obtain a pass.

CI packages available audit logs, manifests, report, timing and commit evidence
into one `zip-axiomgp-audit-...` archive even after failed steps, subject to
runner availability/packaging/upload. The existing job supports manual dispatch
with no inputs. Do not invoke remotely without authorization. The actual
report and logs are authoritative for verification, not the existence of an
archive or a rendered dashboard. Check exact receipt/guard counts, source and
manifest hashes, the Git revision, toolchain, build status and unexpected axioms.
An old report is not proof evidence for a newer source revision.

A targeted proof/fixture run is useful while developing. It must remain labeled
targeted, identify exactly what was checked, and preserve failed or skipped
obligations. A full pass requires the entire registered theorem inventory and
fixture suite plus successful build and generated checks at the intended
revision. See [local agent workflow](agent-workflow.md).

## Native and scientific evidence

Record the computation's model, approximation category, numerical/error
assumptions, tolerance/norm, provenance, source revision and supported backend.
Statistical variance, discretization, model approximation, iteration,
floating-point and Monte Carlo errors are distinct. A deterministic exact
reference and a floating-point implementation may intentionally differ only
according to an explicit numerical contract.

Tests must include accepted and rejected cases, edge/degenerate domains,
independent oracles where feasible, and targeted failure/mutation cases
appropriate to claimed guarantees. Cross-library comparisons and benchmarks
complement, but never replace, formal proofs. Use source-matched evidence,
separate law from performance evidence, and retain unsupported and failed
outcomes. Native algorithm claims also require correspondences and error/safety
evidence at the corresponding machine execution boundary.
