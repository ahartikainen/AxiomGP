# AxiomGP product definition

## Purpose

AxiomGP should become a general scientific computing engine for
**Gaussian processes, stochastic processes, random fields, structured Gaussian
inference and probabilistic numerical methods**. It should let a scientist
specify a spatial, temporal or spatiotemporal model, condition it on imperfect
observations, estimate unknown quantities, quantify uncertainty and generate
conditional realizations. It should be useful for small exact problems and
large structured problems, with explicit trade-offs in computation and accuracy.

The differentiator is not the number of named algorithms. It is the path from
a precise mathematical specification to a tested executable reference, proven
probability/error guarantees where applicable, and independently checked native
implementations. Users must be able to tell exactly which guarantees apply
to the algorithm and execution path they used.

This document defines the intended product, **not an announcement that these
features already exist**. Current source and evidence are authoritative for
implemented capabilities.

## What users should be able to do

| Use case | Input | Intended result |
| --- | --- | --- |
| GP regression, interpolation, multi-output and multi-fidelity models | Locations/features, mean and kernel, data, observation operators and noise | Posterior mean, variances, optional cross-covariance, likelihood/objective and posterior draws |
| Time series, dynamical systems and sensor assimilation | Ordered times (possibly irregular), transition/dynamics, initial law, observation masks and uncertainties | Filtered/predicted/smoothed estimates, innovations, likelihood, conditional trajectories and online updates |
| Spatial and spatiotemporal fields, kriging and simulation | Coordinates, domain/mesh, trend, covariance/variogram or precision, point/line/block and categorical observations | Predictions, prediction error, conditional field ensembles, constraint diagnostics and spatial summaries |
| Stochastic splines and multiscale approximations | Knots, basis, penalty/state representation, noisy function or derivative observations | Fitted function, derivative predictions where defined, uncertainty and smoothing/regularization diagnostics |
| Stochastic process, SDE and SPDE simulation | Initial state/law, time domain, drift/diffusion or operators, boundary/mesh information, RNG stream and solver tolerance | Paths or field realizations, step/rejection records, moment or weak/strong error evidence where available |
| Probabilistic numerics and inverse problems | Linear/nonlinear functional, collocation or integration nodes, prior, data and noise, numerical budget | Distribution or estimate of the target, uncertainty, residuals, numerical and approximation error records |
| Model calibration and comparison | Data, parameter constraints, objectives and optional external inference/AD provider | Objective, derivatives where supported, fitted parameters or posterior over parameters and reproducible diagnostics |

All should work with explicit missing-data policy and constraints. A null result
or unsupported status is a legitimate outcome: an ill-posed model, inconsistent
hard constraints or non-identifiable inverse problem must not be hidden by
automatic regularization. Hard constraints and singular Gaussian measures are
first-class cases, not exceptions to be eliminated. Every method should state
whether it supports noiseless, degenerate, correlated, non-Gaussian and
multi-output observations. Unsupported combinations fail explicitly.

## Mathematical and algorithmic scope

The canonical research list is [research/roadmap.json](../research/roadmap.json).
Its twelve families define the current programme:

- Gaussian foundations: Gaussian measures and conditional laws, singular
  support and pseudoinverses, exact moments, density and likelihood.
- Kernels: PSD covariance constructions, spectral and local models, operator
  and derivative observations, anisotropy, nonstationarity and block support.
- Filtering/smoothing: dense, factorized, information and square-root Kalman
  references, backward sampling, nonlinear, robust, ensemble and constrained
  methods; continuous-discrete dynamics and structured scans.
- Splines and multiresolution: classical and stochastic splines, integrated
  Wiener priors, shape constraints, tensor, wavelet and basis models.
- Random fields/geostatistics: kriging and co-kriging, variograms, intrinsic
  fields, graph/mesh and SPDE precision, transformed, categorical and
  non-Gaussian fields, conditional and sequential simulation.
- Structured GP computation: dense/rank-aware references, sparse factors,
  semiseparable, Kronecker/Toeplitz, iterative matrix-free methods, inducing,
  Vecchia/NNGP, HSGP, SKI and multiresolution methods.
- Stochastic processes: Gaussian and point processes, ARMA-family, renewal,
  jump, Markov and switching processes, stochastic volatility.
- SDE and SPDE: deterministic path references with supplied noise, diffusion
  semantics, numerical integration, adaptive Brownian trees, conservative
  discretizations, spatial/temporal assembly and continuum/error analysis.
- Non-Gaussian likelihoods and approximations: local Gaussian calculations,
  Laplace, EP, VI, latent/intrinsic models and inference provider interfaces.
- Probabilistic numerics: Bayesian quadrature, probabilistic ODE/PDE, inverse
  problems, data assimilation, experimental design, polynomial chaos and MLMC.
- Interoperability: typed operators, differentiation, latent inference, model
  IR/ABI, geometry, error composition, provenance and deterministic randomness.

These are method families with finite/reference, mathematical-law and
optimized-native obligations. Listing a family or benchmarking another
library is not a claim of full parity. New research methods may extend this
registry after existing contracts are reviewed; prioritize shared primitives.

## Layered implementation

| Layer | Responsibility |
| --- | --- |
| Lean formal model | Types, domains, exact assumptions, references, structural proofs, measure/convergence/approximation laws. Rational references are executable; real mathematical definitions may be noncomputable. |
| Rust engine | Same contract with validated inputs, reliable dense CPU baseline, then structured/sparse/matrix-free and streaming computation, optional parallel/accelerator backends. Numerics explicitly refined against the formal reference. |
| Native interfaces | Versioned ABI, ownership/lifecycle, safe layouts, capabilities, reproducible RNG and diagnostics. |
| Python, R, Julia | Idiomatic data access to the same Rust engine, no independent reimplementation of numerical methods. |
| Scientific evidence | Exact small fixtures, adversarial and law-level tests, cross-language/provider checks, reproducible external benchmarks, proof receipts and reproducible releases. |

See [architecture](architecture.md) and [interoperability](interoperability.md).
Keep AxiomGP independently buildable. AxiomAD should provide general numerical
operators and derivatives; AxiomInfer general Bayesian inference, samplers and
optimization; AxiomGeo geometry, mesh and geophysical forward/inverse problems.
AxiomGP provides Gaussian/stochastic model semantics, specialized inference and
operator orchestration. Adapters are optional and versioned; do not assume any
other repository's existing API matches these contracts. No circular dependencies.

## Intended API and data contracts

The public interface should have a small consistent model lifecycle:
construct an immutable model, validate it, prepare/factor/fit it, predict,
condition/update, sample/simulate, and query diagnostics. A prepared state
may cache reusable factors; an update must make invalidation explicit.
This is conceptual, not a frozen language API. The following are logical
shapes compatible with current Lean finite contracts.

| Quantity | Logical shape / meaning |
| --- | --- |
| Coordinates/features | `(n, d)`: observation sites by feature; frame, axis order and units explicit |
| Observations | `(n, p)`: sites by output; mask and mapping from observations to latent state, not NaN imputation |
| Flattened finite Gaussian | mean `(k,)`, covariance/precision `(k,k)`; state which, with explicit site/output indexing |
| Linear observation | H `(m,k)`, offset `(m,)`, noise covariance `(m,m)`; H maps latent state to observed quantity |
| Cross covariance | target-by-observed `(target_dimension,m)` |
| State space | state `(s,)`, transition `(s,s)`, process covariance `(s,s)`; time-indexed states `(T,s)`, covariance `(T,s,s)` when requested |
| Prediction | mean/variance `(m,p)`; optional full covariance with documented flattening; samples `(draw,m,p)` |
| Time and randomness | monotonic times unless documented duplicate-time semantics; explicit RNG key/counter or supplied increments, not an implicit global state |

Default native precision should be f64. Finite reference `ℚ` is an exact
oracle, not a mandate for native representation. Validate observation
units, axes, finite numbers, missing masks, domain restrictions,
matrix dimensions/symmetry/support, positive lengths/scales and noise
semantics. A variance carries squared units; standard deviation is a
different input. Coordinate systems are never converted merely by matching
labels. No silent jitter; any requested regularization is a model change
reported in results.

A result includes status, the requested quantities, assumptions/algorithm,
representation and approximation type, an error record or an explicit
unknown bound, and sufficient provenance to reproduce it. Report statistical
uncertainty independently of model approximation, discretization error,
iteration residual/error, floating-point error and Monte Carlo uncertainty.
Do not routinely materialize full covariance: offer marginal-only and
operator queries, batch/chunked outputs, and optional full covariance
when requested and feasible. Never promise matrix-free memory usage for
a dense path. Let callers bound working memory, iterations and sample counts.

Example intended workflow (illustrative, no current Python implementation):

1. Build a model from a Matérn covariance and a set of irregular locations.
2. Supply observation values, measurement covariance and any exact linear
   constraints; prepare a solver selected by representation and capabilities.
3. Predict on target locations with marginal variance; optionally request a
   small joint posterior covariance or conditional sample batch.
4. Inspect the selected method, declared approximation, solver residual,
   error bound/unknown and diagnostics. Reuse the prepared state for new queries.

## Product completion and releases

A complete library is one in which the core supported public operations
meet a declared, auditable guarantee profile and documented unsupported
cases fail safely. For a production release:

- The mathematical model for every supported operation is precise. Executable
  references and scoped L2 theorems are tested; applicable L3 law, totality or
  approximation requirements are proved or clearly identified as open.
- Each native implementation has a correspondence and numerical safety/error
  contract. Only paths with the required evidence carry an L4 label. It is
  acceptable to ship a clearly distinguished experimental method without L4,
  never to label it verified.
- A CPU baseline and selected scalable paths are reproducible, tested against
  exact and independent external references; time, memory, precision and
  approximation differences are disclosed.
- The Python, R and Julia APIs share a Rust implementation and have documented
  ownership, array semantics, errors, compatibility and tests. Optional
  accelerators and integrations have separate capability/evidence profiles.
- CI, offline evidence packages, a status dashboard and documented examples let
  a third party reproduce claims on supported configurations.

The progression and release gates are in [development-roadmap.md](development-roadmap.md).
License selection, release names, initial platform matrix, performance
budgets and final external API compatibility are owner decisions before a
public release. Do not claim performance or ecosystem compatibility before
measured results.
