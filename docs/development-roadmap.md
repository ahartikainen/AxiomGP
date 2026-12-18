# Development roadmap and gates

## Baseline and intent

Planning baseline: Round 0030 source snapshot
`ec974e5efe862873441f5fc2400ed9814a08c6e7`. Its manifests report 146 research
subjects (20 scoped reference complete, 124 partial, 2 planned), 199 L2
scopes, 867 registered theorems and 36 planned external benchmark adapters.
Round 0030's targeted evidence checked 71 new theorems and 116 new guards
(921 guards in the full inventory); the complete combined audit at that
revision was deferred. These are historical snapshot facts, not numbers to
maintain by hand or evidence for a newer revision. Consult manifests and
replayed audits for current status.

**The goal is not to reach a theorem count or a round number.** It is to close
meaningful reference and law obligations for every agreed research subject,
then produce verified and efficient native algorithms with useful interfaces.

## Stages

| Stage | Work | Gate to advance |
| --- | --- | --- |
| 0. Shared mathematical contracts | Typed algebra, observations, Gaussian law/moments, support, constraints, kernels, operator/error/RNG interfaces | Exact type/assumption conventions and dependency boundaries; examples reproduce accepted and rejected cases |
| 1. L0–L2 finite reference closure (current) | Finish finite executable operations, reference coverage and algorithmic structural invariants, not just related utility lemmas | Every finite-reference subject reviewed against its completion boundary; scoped manifests, guards and axiom audits pass; purely law/native obligations explicitly separated, not declared complete |
| 2. L3 mathematical correspondence | Finite and process probability laws, integration semantics, solver totality, convergence and approximation bounds, support and likelihood derivatives | Named law/algorithm theorems for applicable supported operations with stated assumptions, norms, limits and counterexamples; explicit remaining gaps; audit supports L3 before any status promotion |
| 3. Rust exact/native baseline | Small checked reference counterparts, CPU dense and rank-aware implementations, common model/operator ABI and fixture exchange | Versioned shape/status semantics, differential tests against Lean, output/residual guarantees, overflow/allocation/ownership tests; no L4 claim from tests alone |
| 4. Native L4 and scale | IEEE refinement, error bounds and stopping conditions, RNG correspondence, safe parallel/sparse/matrix-free/backends; performance measurement | Proof receipts for each supported native path, reproducible benchmark reports, error/failure profiles and versioned fallback policies |
| 5. Bindings and product release | Python/R/Julia adapters, examples, documentation, installation/release workflow, optional Axiom integrations | Common cross-language fixtures, reproducible builds, documented capabilities/limitations, license/platform approval, user-facing diagnostics and release evidence |

Work in smaller vertical slices within a stage. Architecture/fixtures and
interface specifications for later stages are allowed during Lean work; a
native experiment cannot substitute for an unresolved mathematical obligation.
A later-stage obligation may be solved early if it directly unblocks a current
reference (e.g. PSD theorem over all finite sets). Do not prematurely certify
the entire subject. Keep computationally non-executable measure/limit
statements as law work rather than inventing a meaningless rational L1.

### L2 subject closure decision

For each `partial_L2` subject, identify the missing finite algorithms and
structural invariants separately from its probability, convergence, native
and delivery gaps. If a subject legitimately has no meaningful finite
reference, document the exact law-only boundary and leave it open pending
a reviewed roadmap policy; do not create a vacuous completion. For each
promotion to `reference_L2`, record a `completion_note` with supported
variant/domain, exact outputs, latent remaining assumptions and limitations,
and where the L3/L4 requirements will be tracked. As with current complete
subjects, this is reference-level coverage only.

## Suggested work sequence

Use [research/work-packages.json](../research/work-packages.json) to select
tasks. It assigns each existing roadmap subject to one primary work package
for scheduling; subjects and scopes can overlap mathematically. Each package
has a concrete implementation agenda, acceptance and rejection examples and
later-level boundary. The helper resolves the latest modules and open
obligations directly from the manifests:

```sh
python3 scripts/agent_tasks.py --open
python3 scripts/agent_tasks.py --task WP-D01
python3 scripts/agent_tasks.py --check
```

Priority is a scheduling suggestion, not a hard dependency or guarantee. Review
actual module imports before parallelizing. Suggested next round (031):

1. **Processes (WP-P01–P04):** exact finite transitions/time-series/event
   recursion, HMM paths and finite-state transport. Prove conservation,
   positivity, moment recurrences and algorithm-vs-enumeration identities.
2. **SDE (WP-D01–D03):** deterministic path reconstruction, adaptive
   acceptance/tolerance/termination, multidimensional noise transformations,
   stable implicit cases and conservative flux/tangents. Keep Brownian-law
   and convergence claims separate.
3. **SPDE (WP-E01–E02):** completed local/global finite assembly, boundary
   conditions, multigrid and resolvent references. Distinguish a finite
   precision certificate from a continuum field law.
4. **Probabilistic numerics (WP-N01–N02):** quadrature/collocation and
   design, finite polynomial basis and multilevel estimators, including
   degenerate/noiseless and empty cases.

Target an independently testable sub-batch per work package, not completion of
all 32 subjects in one pass. Some existing scopes already solve a subproblem:
extend or reuse them rather than re-proving the same statement with a
different name. After those packages, work through Gaussian/kernel and
solver foundations, reference gaps in filters, splines, fields,
approximations and non-Gaussian inference, and the interop contracts. Then
reclassify all remaining gaps into L3 and native work and build a reviewed L3
campaign. The exact law priority (conditional Gaussian law, process
consistency, kernel validity, sampler/solver laws, error theorems) may be
reordered by dependencies.

## Long-term acceptance examples

The final product must support representative end-to-end tasks, not merely
isolated primitives:

- **Dense GP:** exact one-observation reference with prior variance 1,
  observation noise variance 1 and observed value 4 has mean 2 and variance
  1/2. Reproduce in native and each binding; distinguish this from a
  noise-free observation and inconsistent duplicate hard observations.
- **Structured inference:** construct a valid small semiseparable, sparse or
  inducing example and compare the same mathematical model against the dense
  oracle; report approximation error for genuinely different models. Scale
  case sizes until memory and time constraints are visible.
- **Filtering/smoothing:** irregular-time linear Gaussian fixture, missing and
  hard observations, compare batch conditioning and supported backward
  trajectories; test singular innovation and rejected observations.
- **Geostatistics:** nontrivial point and block conditioning, trend constraints,
  zero-noise duplicates, anisotropy and conditional draws; compare finite
  exact BLUP and Gaussian-model paths where both apply. Include an intentionally
  underdetermined inverse problem with the null space remaining uncertain.
- **Stochastic dynamics:** additive affine SDE with known moments, bridge
  split and rejected-step replay, stiff deterministic limit and refinement
  study. Where distributional or convergence theorems remain open, do not
  advertise a certified rate.
- **SPDE:** small finite element or graph assembly with boundary constraints,
  PSD/null-space proofs and exact residual checks; convergence study to a
  declared continuum target only with a specified problem and norm.
- **Probabilistic numerics:** a finite linear functional with known exact
  integral, duplicate/noiseless colocation, polynomial projection and
  coupled multilevel increments; separate posterior uncertainty from actual
  discretization/numerical errors.

## Benchmarks and delivery

The 36 names in `benchmarks/registry.json` are planned comparison adapters.
Add only adapters with pinned version and actual execution fixtures. Begin
with exact rational and independently assembled dense cases, then add a small
cross-library comparator per supported family. Record unsupported cases,
timeouts and failures. Compare identical model/noise/observation conventions
before comparing performance. Measure construction, factorization, solve,
prediction/simulation time and peak memory separately; identify cold/warm runs,
hardware, thread count, BLAS/backend, precision, seeds, dataset sizes,
error/tolerance and approximation class. Never cherry-pick only successful cases.

After stage 2, introduce one narrow native vertical slice (dense finite GP,
rank-aware condition/predict) as the oracle for array/ABI and bindings
conformance. Next add structured solves and streaming, then fields/state-space,
SDE/SPDE and selected advanced methods in dependency order. Native
fast paths must expose their own correspondence and error evidence. Keep
CPU correctness as baseline even if GPU/parallel providers are later added.
Owner approves final API, license, platform support, release and performance
budgets. No public release or remote actions as part of this planning patch.
