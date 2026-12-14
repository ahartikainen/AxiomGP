# Round 0005: composable covariance kernels

This Lean-only round builds on the PSD, rational-reference and Gaussian law
foundations. It does not introduce Rust algorithms or native verification.

## Kernel mixture foundations

`Kernels.Mixture` proves PSD of integrals of almost-everywhere valid real
kernels when each entry is integrable. The proof exchanges finite sums with
integration and uses nonnegativity of the integrated quadratic form. The
integrability hypothesis is essential: a totalized integral must not hide an
invalid or undefined covariance. The rational quadratic kernel
`(1 + rate * ||x-y||^2)^(-shape)` is a normalized Gamma mixture of Gaussian
rate kernels, with `shape > 0`, `rate >= 0` and any finite coordinate dimension.
Zero rate is the constant kernel. Standard RQ scale is `rate = 1/(2*shape*l^2)`.
The exact rational positive-integer shape evaluator rejects invalid parameters;
`ReferenceBridge` proves correspondence with the real specification. Arbitrary
noninteger evaluation, interval matrix assembly and native numerical error
remain separate obligations.

## Half-integer Matern and compact support

`Kernels.Matern` proves validity of the existing **one-dimensional** Matern
3/2 and 5/2 specifications by integrating rank-one kernels built from causal
features `1_{t>x} (t-x)^p exp(-(t-x))`, for p=1 and p=2. The shifted Gamma
moments have exact integral `n! / 2^(n+1)`. The overlap normalizations are 4
and 4/3 respectively. Pullback by the length-scale rescaling and multiplication
by the nonnegative variance give the existing kernels. This is not a proof of
radial Matern validity in arbitrary dimensions or of the exact state-space SDE.
The previous rational entry bounds still apply.

`Kernels.Compact` constructs the moving-window overlap kernel from real interval
indicator features. The closed form is `max(width - abs(x-y), 0)`; dividing by
positive width gives a normalized triangular covariance with zero covariance
at and beyond the support boundary. The support and diagonal theorems also
apply to the exact rational evaluator. Width zero is not a valid normalization.
Do not use the 1D theorem as a proof of radial compact support in higher
dimensions. Separable products are a different, valid multivariate model.

## Other composition rules

`Parametric` proves polynomial covariance for nonnegative offset and weight,
and nugget covariance indexed by input identity. Replicate observations at
the same input have the same nugget latent value; independent measurement
noise must instead be specified in the observation covariance. A gated sum
combines independent latent kernels by `g(x)g(y)` and `(1-g(x))(1-g(y))`.
The gates need not be stationary or continuous; a [0,1] gate yields the usual
change-point model. `FiniteCombinations` adds finite nonnegative weighted sums,
products and separable coordinate models, reusing earlier PSD closure results.

## Verification and CI policy

Every current push, PR and manual dispatch runs the full library and test
build, full theorem inventory/axiom audit, regression guard file, scope and
roadmap validation, and consolidated evidence packaging. No selective newest
proof-group mode is currently implemented. Lake can reuse valid compiled
products; a cached dependency is not a new proof search. Keep this full audit
as a release/regression gate even if later development campaigns use targeted
checks. The GitHub workflow and pinned toolchain are unchanged.

Still open: arbitrary-smoothness and radial multidimensional Matern kernels,
Wendland families and smooth compact-support kernels, derivative/continuous
integral kernels, general spectral measures, full conditional probability
kernels and state-space solver equivalence. No L4 or full-family claims.
