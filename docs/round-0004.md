# Round 0004: continuous kernels, Gaussian transformations and nonlinear references

This round continues the Lean-only campaign. It deliberately separates exact real
mathematical definitions, rational executable reference algorithms and future
native computations. The pinned Lean and Mathlib revisions are unchanged.

## Shared kernel foundations

`Kernels.Positive` proves closure under rank-one envelopes, convergent series and
entrywise exponential. The RBF proof uses a power series of PSD kernels with
nonnegative coefficients, then a diagonal congruence. It holds in every finite
coordinate dimension, including duplicate inputs and zero variance. Anisotropy
can be represented by a coordinate pullback. The nonnegative-time Brownian
covariance is obtained from the upstream Mathlib finite-set covariance theorem;
a submatrix handles arbitrary input order and repeats. A positive exponential
change of time with a diagonal envelope yields the exponential covariance on
R. These are proofs about the ideal real kernels, not arbitrary independently
rounded matrices. The existing rational entry enclosures remain separate.

`Kernels.Periodic` uses a circle embedding and the same RBF proof, and derives
cosine and Gaussian-damped cosine kernels for spectral mixture components. A
nonzero positive period is needed for the usual periodic interpretation. The
algebraic formula extends to period zero under Lean's totalized division; that
case is not a valid user-facing period parameter.

`Kernels.Observation` implements H K H^T and H K J^T. The same code supports
finite weighted block averages, selection, finite difference stencils and
multi-resolution data. PSD, composition and cross-covariance orientation are
proved. No continuous integration or derivative approximation error is claimed.

## Gaussian measure and pathwise representation

`Foundations.AffineLaw` relates rectangular linear maps to actual Mathlib
Gaussian measures, including degenerate covariances. Coordinate marginalization
is a special case and gives consistency of the finite Gaussian laws, including
repeated indices. This is not yet a full Kolmogorov extension construction on
an arbitrary index space.

`Foundations.Pathwise` represents target and observations as two linear maps of
one latent source. Independent observation noise can be represented by adding
coordinates to that source. A supported observation and a checked gain yield a
Matheron update; the residual map has zero cross covariance with observations
and PSD covariance equal to the subtractive covariance formula. The reference
uses supplied draws; it does not generate randomness or certify the caller's
source distribution.

`Foundations.ConditionalDrawLaw` proves the Gaussian law of the affine pathwise
update and independence of the residual from the observation vector when the
gain equation holds. This includes degenerate source covariances. The result
is not a construction of a regular conditional probability kernel at every
observation, in particular on null observations.

## State-space references

`StateSpace.Masked` selects measurement rows, offsets and **both axes** of the
noise covariance, preserving correlations. Successful filtered covariances are
PSD when the prior and noise are PSD. An empty selection makes a no-measurement
update. Repeated selections may make the covariance singular; the current
selected filter uses the full-rank conditioning path and rejects singular inputs.

`StateSpace.SigmaPoints` constructs symmetric weighted pairs and a center from a
weighted covariance factor. Given scale s != 0, pair i has weights d_i/(2*s^2)
for each of the two points m +/- s*L_i. The center receives the remaining weight.
The checked reference rejects negative weights and zero scale. All accepted
rules reproduce the supplied prior mean and covariance exactly, even for
singular covariances; nonlinear propagation preserves covariance PSD. This is
not a claim of canonical UKF parameterization, higher-order Gaussian cubature
accuracy, or nonlinear posterior exactness.

## Open obligations

Matern 3/2 and 5/2 full Gram PSD proofs, rational quadratic and compact-support
kernels, process existence and measurable path regularity, conditional-kernel
construction, continuous observation operators, full UKF/cubature algorithms,
parallel measurement updates, native numerical correspondence and actual
cross-repository providers remain open. No Rust algorithms or native L4 claims
are introduced here.
