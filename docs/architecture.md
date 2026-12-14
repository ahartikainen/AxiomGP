# Design and extension boundaries

## Dependency graph

`Foundations/Linear` -> `Solve`, `Factorization`, `Kernels/Core` -> `Moments`, `Probability` -> model and algorithm modules -> `Interop`. `Foundations/Probability` describes valid real parameters; `FiniteGaussian` supplies rational factor references and `GaussianLaw` bridges them to Mathlib finite Gaussian laws. Kernel validity is a property of all finite Gram matrices. Keep law-level proofs separate from rational execution. Kriging has the same linear prediction primitives as GP inference but does not assume Gaussianity. The validated gain solves `G S = C`; posterior moments use the shared joint model, regardless of spatial or temporal origin.

## Shapes and contracts

The logical shape is `Vec R n = Fin n -> R`, `Mat R n m = Fin n -> Fin m -> R`, with rows then columns. `JointMoments R n m` has target dimension n, observation dimension m and target-to-observed cross covariance n x m. `Transition R n` specifies offset, state transition and process noise; `LinearObservation R n m` contains H, offset and observation covariance. Means and covariance are distinct. Covariance values, precision, and noise are in squared data units, not standard deviation. Input validity is not automatic: raw `Moments` and `JointMoments` are finite algebraic data, `GaussianSpec` carries PSD evidence, and reference routines document required assumptions. Checked solve success means exact residual, not an invertibility or existence proof. Rank-aware solves permit checked singular systems; the shared KKT solver handles equality-constrained BLUP and intrinsic precision. Supported degenerate conditioning verifies innovations and gain residuals, but is not yet a conditional-law theorem. Singular and invalid full-rank cases are not silently regularized. No jitter is added.

Representations: covariance, precision, state space, basis, spectral, differential, graphical, tensor. Transformation exactness categories: exact model, discretization, deterministic bound, stochastic bound, convergence, heuristic. A strict model-exactness flag does not imply zero numerical error or native verification. Keep statistical variance, model approximation, discretization, numerical iteration, floating point and posterior approximation separate.

## Extension recipe

1. Register a planned subject in `research/roadmap.json` with assumptions, intended outputs, literature and competing reference libraries.
2. Add a small Lean module importing only needed foundations. State L0 as formal definitions, not an informal checklist. Implement a terminating rational reference at L1 where meaningful; noncomputable real expressions remain L0 until an executable relation is established.
3. Add named L2 obligations (shape, residual, covariance PSD, mass, algebraic invariants). Add expected positive and negative fixtures. Keep separate laws, approximation theorems, and all later native obligations. Update `verification/current.json`, `verification/theorems.json`, root imports and fixtures.
4. Extend the external adapter registry without changing existing model semantics. Tests and benchmark adapters are not proof certificates.
5. Only after the Lean reference campaign, add a Rust module and optional provider; add native correspondence, floating-point error analysis, mutation tests and verified ABI boundaries before claiming L4.

## AxiomAD / AxiomInfer / AxiomGeo

`Interop.NumericalProvider` accepts dimension-indexed matrix solves; `checkedSolve` checks exact output residuals regardless of provider. `Objective` provides value/gradient and optional Hessian shapes; `LatentGaussianProvider` provides a parameterized objective and conditional canonical latent Gaussian reconstruction. This is a dependency-inversion boundary, **not an implementation of either project's current API**. Native adapters will negotiate capabilities and pin source revisions. AxiomAD provides differentiable numerical primitives; AxiomInfer consumes marginal objective/gradient and latent conditional interfaces, handling general sampling, SMC and VI. Neither is required to build AxiomGP. AxiomGeo owns geometry, mesh and coordinate algorithms; AxiomGP validates finite exchange data and observation operators. See [interoperability](interoperability.md) for precise contracts and boundaries. Do not create a circular dependency. Non-Gaussian latent inference may use either provider through separately specified interfaces.

## Binding and native design

All native APIs share a Rust implementation; C ABI for Julia/R/Python or idiomatic wrappers as needed. Plan opaque handles with explicit lifecycle, versioned schema, dtype/shape/stride validation, status enum (invalid input, singular, unsupported, accuracy limit, allocation, interrupted), caller-owned buffers or library-owned buffers with explicit free. No callbacks from Rust worker threads into foreign runtimes without a safe bridge. Use batch and streaming state APIs; output mean/variance by default and lazy or optional full covariance. Coordinates logically `(n,d)`, observations `(n,p)`, state `(s,)`, covariance `(n,s,s)`, posterior samples `(draw,m,p)`; physical row-major/column-major conversion must not alter logical shapes. Python PyO3; R extendr; Julia `ccall`. Float64 default, f32/mixed precision only with declared error contracts. License/distribution decisions are left for the owner.
