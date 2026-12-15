# L2 closure register

Round 0030. 146 research subjects: 20 complete scoped reference claims, 124 partial, 2 planned.

This is a work register, not a proof audit. L2 means an executable reference and structural invariants under stated assumptions; L3 probability-law/convergence claims and L4 native/IEEE correspondence remain separate. The linked scope descriptions and `next` fields are recorded verbatim as evidence and follow-up obligations. Some follow-up obligations belong to later levels. A partial subject must not be promoted merely because a linked scope is L2. Review the subject-specific remaining algorithm coverage and explicitly justify promotion in the roadmap.

Native extraction/IEEE correspondence and language bindings/benchmarks remain planned delivery obligations. The versioned handle lifecycle now has a pure Lean reference; native ABI execution and serialization correspondence remain open. These subjects stay visible alongside mathematical subjects.

## Gaussian foundations

### R01-01 — multivariateGaussian measure bridge and covariance theorem

**Status:** `reference_L2`. **Scopes:** GA-001.

The roadmap records a complete reference-level claim. Preserve its regression checks; this does not certify the full native or probability-law implementation.

- **GA-001** — checked finite Gaussian covariance factors, rational-real bridge, Gaussian measure mean and covariance. Next: Disintegration, probability-law marginal consistency and process law, RNG correctness.

### R01-02 — Gaussian disintegration and conditional law

**Status:** `partial_L2`. **Scopes:** GA-003, GA-004, GA-006, GP-004, GP-005, GA-008, GA-009, GA-010, KE-024, GE-029.

- **GA-003** — conditioning gain residual, Joseph PSD and subtractive covariance identity. Next: Conditional probability law and native correspondence.
- **GA-004** — supported degenerate moment conditioning and gain-choice invariance. Next: Conditional law on support and rank-solver totality; canonical pseudoinverse support and minimum-norm witness now covered by GA-010, joint PSD and covariance reduction by GA-008/009.
- **GA-006** — rectangular linear and affine Gaussian law pushforward and cross covariance. Next: Extend to joint conditional probability kernels and path-space laws.
- **GP-004** — checked pathwise conditioning, residual covariance, PSD and orthogonality. Next: Conditional law and efficient conditional sampling with certified RNG.
- **GP-005** — Gaussian law of pathwise update and residual independence. Next: Disintegration, observation support and native sampling.
- **GA-008** — Rank-aware linear conditioning with covariance reduction and exact observation preservation. Next: Conditional probability kernel and rank-solver completeness; pseudoinverse construction and conditional support equivalence now covered by GA-010.
- **GA-009** — Joint covariance certification and supported conditional residual PSD. Next: Conditional probability law and native correspondence.
- **GA-010** — Canonical supported degenerate conditioning with Moore-Penrose inverse. Next: Conditional measure and support/disintegration law; rank-solver totality and floating-point stability.
- **KE-024** — Posterior kernel valid on arbitrary finite query sets. Next: Rank-aware global posterior kernel, conditional probability law, numerical evaluation.
- **GE-029** — Supported pathwise hard-observation simulation preserving prior affine constraints. Next: Conditional law for supplied random Gaussian draws, noisy observations and structured sampling performance.

### R01-03 — Kolmogorov projective consistency

**Status:** `partial_L2`. **Scopes:** GA-005, GA-007, KE-024.

- **GA-005** — finite moment marginal selection, PSD and composition. Next: Consistency of measure pushforwards and process existence.
- **GA-007** — actual finite Gaussian marginal law consistency under arbitrary index selection. Next: Construct projective measure families and prove process existence.
- **KE-024** — Posterior kernel valid on arbitrary finite query sets. Next: Rank-aware global posterior kernel, conditional probability law, numerical evaluation.

### R01-04 — degenerate/pseudoinverse Gaussian conditioning

**Status:** `reference_L2`. **Scopes:** GA-004, LA-004, GA-006, GP-004, GA-008, GA-009, LA-028, LA-030, GA-010.

The roadmap records a complete reference-level claim. Preserve its regression checks; this does not certify the full native or probability-law implementation.

**Completion boundary:** Finite exact reference only: checked rectangular Moore-Penrose inverse and minimum-norm solution, equivalent compatibility tests given a certified inverse, canonical supported Gaussian moment update, agreement with rank-aware conditioning and joint-PSD preservation. Total rank-solver acceptance, conditional probability laws and native numerical stability remain separate.

- **GA-004** — supported degenerate moment conditioning and gain-choice invariance. Next: Conditional law on support and rank-solver totality; canonical pseudoinverse support and minimum-norm witness now covered by GA-010, joint PSD and covariance reduction by GA-008/009.
- **LA-004** — rank-aware rational solve: returned solution satisfies possibly singular system. Next: Completeness of rank solve and null-space characterization; LA-030 now supplies the checked Moore-Penrose reference and minimum-norm proofs.
- **GA-006** — rectangular linear and affine Gaussian law pushforward and cross covariance. Next: Extend to joint conditional probability kernels and path-space laws.
- **GP-004** — checked pathwise conditioning, residual covariance, PSD and orthogonality. Next: Conditional law and efficient conditional sampling with certified RNG.
- **GA-008** — Rank-aware linear conditioning with covariance reduction and exact observation preservation. Next: Conditional probability kernel and rank-solver completeness; pseudoinverse construction and conditional support equivalence now covered by GA-010.
- **GA-009** — Joint covariance certification and supported conditional residual PSD. Next: Conditional probability law and native correspondence.
- **LA-028** — Checked semidefinite LDL with zero pivots and weighted covariance factors. Next: Factorization completeness and native stability.
- **LA-030** — Checked rectangular Moore-Penrose inverse and minimum-norm least squares. Next: Prove rank-solver totality for consistent systems; stable rank-revealing numerical factorization.
- **GA-010** — Canonical supported degenerate conditioning with Moore-Penrose inverse. Next: Conditional measure and support/disintegration law; rank-solver totality and floating-point stability.

### R01-05 — intrinsic generalized covariance and improper priors

**Status:** `partial_L2`. **Scopes:** PR-002, GE-026.

- **PR-002** — intrinsic precision constraint specification and checked constrained quadratic mode. Next: Null-space rank/propriety conditions, intrinsic laws and generalized covariance.
- **GE-026** — Finite ordinary intrinsic kriging directly on CND semivariograms. Next: Higher-order intrinsic random functions/generalized drift, CND certification, totality and continuum law.

### R01-06 — real density/log determinant and gradients

**Status:** `partial_L2`. **Scopes:** GP-002, GP-033.

- **GP-002** — likelihood sufficient statistics and exact positive LDL determinant. Next: Real Gaussian log density, log determinant, gradients and numerical bounds.
- **GP-033** — Finite Gaussian mean and covariance objective optimum via trace-logdet gap. Next: Derive probability-law ELBO integration and connect existing ELBO statistics, prove certificate completeness and gradients; certified log evaluation.

### R01-07 — conditional simulation law and RNG

**Status:** `partial_L2`. **Scopes:** GP-003, IO-012, GP-004, GP-005, GE-018, SS-030, GE-025, GE-029, GE-030.

- **GP-003** — pathwise conditional simulation update. Next: Correct joint prior draws, RNG semantics, conditional law theorem.
- **IO-012** — deterministic random tape and disjoint counter ranges. Next: RNG law and statistical independence; finite counter width and native replay.
- **GP-004** — checked pathwise conditioning, residual covariance, PSD and orthogonality. Next: Conditional law and efficient conditional sampling with certified RNG.
- **GP-005** — Gaussian law of pathwise update and residual independence. Next: Disintegration, observation support and native sampling.
- **GE-018** — Sequential Gaussian site simulation with supplied innovations and checked rational square roots. Next: Joint simulation distribution, RNG law and approximate local neighborhoods; preservation of accepted constraints in GE-025.
- **SS-030** — Rank-aware filter and backward smoother trace, missing and hard observations, supported FFBS paths. Next: Batch Gaussian probability-law equivalence, distributional FFBS theorem, native RNG and streaming memory optimization.
- **GE-025** — Sequential Gaussian site simulation retains every accepted exact site constraint. Next: Joint simulation distribution, approximate neighborhoods and external RNG law.
- **GE-029** — Supported pathwise hard-observation simulation preserving prior affine constraints. Next: Conditional law for supplied random Gaussian draws, noisy observations and structured sampling performance.
- **GE-030** — Exact finite categorical field-bank conditioning and inverse-CDF draws. Next: Field-bank construction, training-image generalization, sequential neighborhoods and stochastic RNG law.

## Kernels

### R02-01 — kernel product and scale

**Status:** `reference_L2`. **Scopes:** KE-001.

The roadmap records a complete reference-level claim. Preserve its regression checks; this does not certify the full native or probability-law implementation.

- **KE-001** — valid feature kernels, sums, scaling, pullback and real products. Next: Validity of specific stationary and spectral kernel families.

### R02-02 — Brownian motion PSD on nonnegative time

**Status:** `reference_L2`. **Scopes:** PS-004, KE-006.

The roadmap records a complete reference-level claim. Preserve its regression checks; this does not certify the full native or probability-law implementation.

- **PS-004** — independent-increment grid covariance PSD and stationary scalar AR moments. Next: Continuous path laws, full time-series and exact OU transitions.
- **KE-006** — Brownian covariance on nonnegative times and real exponential PSD. Next: Process-level Brownian path and OU state-space equivalence.

### R02-03 — RBF and Matern PSD

**Status:** `partial_L2`. **Scopes:** KE-002, KE-005, KE-006, KE-011.

- **KE-002** — real RBF, exponential, Matern 3/2 and 5/2 formulas with certified entrywise rational intervals. Next: Prove universal PSD for continuous kernels; joint matrix approximation/error bounds and efficient evaluation.
- **KE-005** — rank-one envelopes, convergent kernel series, entrywise exponential and RBF PSD. Next: Native kernel matrix rounding, Matern PSD, other kernel families.
- **KE-006** — Brownian covariance on nonnegative times and real exponential PSD. Next: Process-level Brownian path and OU state-space equivalence.
- **KE-011** — One-dimensional Matern 3/2 and 5/2 PSD via normalized exponential-polynomial feature overlaps. Next: Radial multidimensional and arbitrary smoothness Matern, SDE/state-space equivalence and certified matrix assembly.

### R02-04 — periodic and rational quadratic kernels

**Status:** `partial_L2`. **Scopes:** KE-007, KE-009, KE-010.

- **KE-007** — cosine, periodic RBF and spectral component PSD. Next: Certified trigonometric reference evaluation, spectral fitting and rational quadratic kernels.
- **KE-009** — Positive integral mixtures and nonnegative-rate squared-exponential covariance. Next: Extend to signed operator-valued spectral measures and numerical integration error.
- **KE-010** — Rational quadratic covariance for arbitrary positive real shape and exact integer-shape executable evaluation. Next: Certified rational interval evaluations for noninteger shapes and native correspondence.

### R02-05 — Wendland and compact support

**Status:** `partial_L2`. **Scopes:** KE-012, KE-015.

- **KE-012** — Moving-window compact support from interval overlap, normalized diagonal and support boundary. Next: Wendland radial kernels in their admissible dimensions, smooth compact support and sparse construction.
- **KE-015** — Finite nonnegative spectral/additive mixtures, coordinate-wise products and separable kernels. Next: Structured solver detection, general anisotropic spectral mixtures and native assembly.

### R02-06 — spectral mixture and nonstationary kernels

**Status:** `partial_L2`. **Scopes:** KE-007, KE-005, KE-009, KE-013, KE-014, KE-015, KE-016, KE-022.

- **KE-007** — cosine, periodic RBF and spectral component PSD. Next: Certified trigonometric reference evaluation, spectral fitting and rational quadratic kernels.
- **KE-005** — rank-one envelopes, convergent kernel series, entrywise exponential and RBF PSD. Next: Native kernel matrix rounding, Matern PSD, other kernel families.
- **KE-009** — Positive integral mixtures and nonnegative-rate squared-exponential covariance. Next: Extend to signed operator-valued spectral measures and numerical integration error.
- **KE-013** — Polynomial covariance and input-indexed nugget PSD. Next: Typed user-facing parameter validators and native matrix assembly.
- **KE-014** — Nonstationary change-point covariance from gated independent kernels. Next: Specific smooth gating functions, fitting and differentiation.
- **KE-015** — Finite nonnegative spectral/additive mixtures, coordinate-wise products and separable kernels. Next: Structured solver detection, general anisotropic spectral mixtures and native assembly.
- **KE-016** — Supplied paired spectral features, exact real cosine mode, finite nonnegative spectral mixture. Next: Certified trigonometric evaluation and approximation bounds for spectral quadrature/RFF.
- **KE-022** — Input-dependent multi-output covariance with independent latent kernels. Next: General cross-latent covariance and operator-valued/differentiated kernels; native evaluations.

### R02-07 — anisotropic and operator-valued kernels

**Status:** `partial_L2`. **Scopes:** KE-001, KE-004, KE-005, KE-015, KE-022.

- **KE-001** — valid feature kernels, sums, scaling, pullback and real products. Next: Validity of specific stationary and spectral kernel families.
- **KE-004** — finite-feature multi-output kernel validity. Next: General operator-valued kernels and multi-output likelihood.
- **KE-005** — rank-one envelopes, convergent kernel series, entrywise exponential and RBF PSD. Next: Native kernel matrix rounding, Matern PSD, other kernel families.
- **KE-015** — Finite nonnegative spectral/additive mixtures, coordinate-wise products and separable kernels. Next: Structured solver detection, general anisotropic spectral mixtures and native assembly.
- **KE-022** — Input-dependent multi-output covariance with independent latent kernels. Next: General cross-latent covariance and operator-valued/differentiated kernels; native evaluations.

### R02-08 — derivative and integrated observation kernels

**Status:** `partial_L2`. **Scopes:** KE-008, GE-017, KE-023.

- **KE-008** — finite linear observation Gram PSD, composition and cross covariance symmetry. Next: Continuous derivatives and integrals with approximation error.
- **GE-017** — Finite Hermite feature interpolation and generalized kernel side constraints. Next: Analytic derivative kernels including radial RBF mixed derivatives, conditional positive definiteness.
- **KE-023** — Normalized finite block quadrature and entrywise covariance error bounds. Next: Continuous quadrature and geometry discretization error; native integration.

## State-space/filtering

### R03-01 — Kalman batch equivalence and RTS law

**Status:** `partial_L2`. **Scopes:** SS-001, GA-003, SS-005, GP-004, GP-005, SS-019, SS-029, SS-030.

- **SS-001** — linear prediction, missing data and RTS gain/correction identities. Next: Sequential/batch Gaussian law equivalence and parallel scans; rank-aware complete finite trace in SS-030.
- **GA-003** — conditioning gain residual, Joseph PSD and subtractive covariance identity. Next: Conditional probability law and native correspondence.
- **SS-005** — partial measurement selection, covariance consistency and successful update PSD. Next: Rank-aware masked updates and dynamic array API.
- **GP-004** — checked pathwise conditioning, residual covariance, PSD and orthogonality. Next: Conditional law and efficient conditional sampling with certified RNG.
- **GP-005** — Gaussian law of pathwise update and residual independence. Next: Disintegration, observation support and native sampling.
- **SS-019** — Backward affine conditional moment kernel with Joseph covariance and supplied residual draw. Next: FFBS joint probability law, RNG and streaming; complete supplied-tape support trace in SS-030 and finite queries in SS-034.
- **SS-029** — Fixed-lag smoothing via exact backward window. Next: Incremental window storage and law equivalence; finite fixed-lag and fixed-point query agreement in SS-034.
- **SS-030** — Rank-aware filter and backward smoother trace, missing and hard observations, supported FFBS paths. Next: Batch Gaussian probability-law equivalence, distributional FFBS theorem, native RNG and streaming memory optimization.

### R03-02 — direct QR square-root filter and smoother

**Status:** `partial_L2`. **Scopes:** SS-002, SS-021, LA-028, SS-033.

- **SS-002** — factorized Joseph reference update with reconstructed moments and PSD. Next: Direct QR prediction and smoothing, direct factor backward pass and floating-point stability; direct weighted UD reference in SS-033.
- **SS-021** — Rectangular weighted covariance-factor prediction and Joseph update. Next: Direct QR and numerical stability; direct weighted UD compression in SS-033.
- **LA-028** — Checked semidefinite LDL with zero pivots and weighted covariance factors. Next: Factorization completeness and native stability.
- **SS-033** — Direct weighted row orthogonalization for rectangular covariance factors and Kalman update. Next: Householder QR reference, direct backward-factor smoothing, completeness and floating-point stability.

### R03-03 — UD/information filter equivalence

**Status:** `partial_L2`. **Scopes:** PR-001, SS-002, SS-018, SS-032, SS-033.

- **PR-001** — canonical update and mean recovery residual. Next: Law equivalence, sparse elimination, determinant, site conditional theorem and constraints.
- **SS-002** — factorized Joseph reference update with reconstructed moments and PSD. Next: Direct QR prediction and smoothing, direct factor backward pass and floating-point stability; direct weighted UD reference in SS-033.
- **SS-018** — Checked covariance/precision conversion and information-form measurement update. Next: Sparse information factorization, degenerate information and path-law equivalence; full-rank exact update bridge in SS-032.
- **SS-032** — Exact agreement of accepted covariance-form and information-form measurement updates. Next: Sparse canonical propagation, rank-deficient information representation and path law.
- **SS-033** — Direct weighted row orthogonalization for rectangular covariance factors and Kalman update. Next: Householder QR reference, direct backward-factor smoothing, completeness and floating-point stability.

### R03-04 — parallel associative scan

**Status:** `partial_L2`. **Scopes:** SS-004, SS-020, SS-024.

- **SS-004** — affine transition composition, associative prediction and PSD noise. Next: Associative measurement filtering and smoothing scan.
- **SS-020** — Scalar observed-segment elimination and semantic associativity. Next: Multivariate elimination, full filtering correspondence, parallel native execution and log normalizer.
- **SS-024** — Vector quadratic segment elimination, optimality and semantic associativity. Next: Compressed canonical block coefficients, log normalizers, parallel filter/smoother execution and probability-law equivalence.

### R03-05 — continuous-discrete and Kalman-Bucy

**Status:** `partial_L2`. **Scopes:** SS-027.

- **SS-027** — Euler Kalman-Bucy moment step with covariance certificate. Next: Continuous-discrete propagation, Riccati flow, measurement update and error bounds.

### R03-06 — fixed-lag/fixed-point smoothing

**Status:** `reference_L2`. **Scopes:** SS-019, SS-029, SS-030, SS-034.

The roadmap records a complete reference-level claim. Preserve its regression checks; this does not certify the full native or probability-law implementation.

**Completion boundary:** Finite exact reference: fixed-point and fixed-lag suffix queries agree with full checked backward smoothing, with length and PSD properties. Bounded-memory streaming and probability-law/native proofs remain separate.

- **SS-019** — Backward affine conditional moment kernel with Joseph covariance and supplied residual draw. Next: FFBS joint probability law, RNG and streaming; complete supplied-tape support trace in SS-030 and finite queries in SS-034.
- **SS-029** — Fixed-lag smoothing via exact backward window. Next: Incremental window storage and law equivalence; finite fixed-lag and fixed-point query agreement in SS-034.
- **SS-030** — Rank-aware filter and backward smoother trace, missing and hard observations, supported FFBS paths. Next: Batch Gaussian probability-law equivalence, distributional FFBS theorem, native RNG and streaming memory optimization.
- **SS-034** — Finite fixed-point and fixed-lag queries equal full backward smoothing. Next: Incremental bounded-memory implementation, stochastic law and native correspondence.

### R03-07 — sigma-point selection and UKF

**Status:** `reference_L2`. **Scopes:** SS-006, SS-016, SS-026, SS-031, SS-035.

The roadmap records a complete reference-level claim. Preserve its regression checks; this does not certify the full native or probability-law implementation.

**Completion boundary:** Complete finite checked canonical scaled UKF predict-measure reference, including signed weights, rank-deficient covariance and joint PSD validation. Supplied rational roots are checked; irrational root evaluation, integration accuracy and native correspondence are separate obligations.

- **SS-006** — checked symmetric rational sigma-point moment matching and nonlinear propagation PSD. Next: Higher-order quadrature, approximation accuracy and nonlinear smoothing; canonical scaled UKF in SS-035.
- **SS-016** — Paired weighted point prediction and update with rank-aware gain and Joseph residual covariance. Next: Nonlinear approximation accuracy and ensemble-specific sampling laws; signed-weight joint checks in SS-031.
- **SS-026** — Signed-weight point moments with independent covariance factor check. Next: Higher-order cubature exactness and nonlinear accuracy; signed/canonical UKF in SS-031/035.
- **SS-031** — Signed-weight sigma-point predict and update with independent joint PSD certification. Next: Quadrature accuracy, nonlinear approximation and native evaluation.
- **SS-035** — Canonical scaled UKF rule and complete checked predict-measure step. Next: Quadrature accuracy, certified irrational root evaluation, native correspondence.

### R03-08 — cubature/Gauss-Hermite filters

**Status:** `partial_L2`. **Scopes:** SS-006, SS-016, SS-026, SS-031.

- **SS-006** — checked symmetric rational sigma-point moment matching and nonlinear propagation PSD. Next: Higher-order quadrature, approximation accuracy and nonlinear smoothing; canonical scaled UKF in SS-035.
- **SS-016** — Paired weighted point prediction and update with rank-aware gain and Joseph residual covariance. Next: Nonlinear approximation accuracy and ensemble-specific sampling laws; signed-weight joint checks in SS-031.
- **SS-026** — Signed-weight point moments with independent covariance factor check. Next: Higher-order cubature exactness and nonlinear accuracy; signed/canonical UKF in SS-031/035.
- **SS-031** — Signed-weight sigma-point predict and update with independent joint PSD certification. Next: Quadrature accuracy, nonlinear approximation and native evaluation.

### R03-09 — iterated EKF

**Status:** `partial_L2`. **Scopes:** SS-017.

- **SS-017** — Bounded iterated extended Kalman update from an unchanged prior. Next: Verified derivatives, line search and convergence.

### R03-10 — ensemble filter/smoother

**Status:** `partial_L2`. **Scopes:** SS-006, SS-016, SS-028.

- **SS-006** — checked symmetric rational sigma-point moment matching and nonlinear propagation PSD. Next: Higher-order quadrature, approximation accuracy and nonlinear smoothing; canonical scaled UKF in SS-035.
- **SS-016** — Paired weighted point prediction and update with rank-aware gain and Joseph residual covariance. Next: Nonlinear approximation accuracy and ensemble-specific sampling laws; signed-weight joint checks in SS-031.
- **SS-028** — Checked deterministic ensemble transform with specified target moments. Next: Construct ensemble transforms, localized ensemble filtering and smoothing.

### R03-11 — robust Student-t/adaptive noise

**Status:** `partial_L2`. **Scopes:** SS-025.

- **SS-025** — Student-t local precision and one checked robust measurement update. Next: Iterated reweighting, adaptive noise recursion and Student-t probability-law correspondence.

### R03-12 — forward-filter backward-sampling

**Status:** `reference_L2`. **Scopes:** GP-004, GP-005, SS-019, SS-030.

The roadmap records a complete reference-level claim. Preserve its regression checks; this does not certify the full native or probability-law implementation.

**Completion boundary:** Complete finite linear forward-filter/backward-sampling reference on supplied terminal state and residual tape, with exact support checking and path-length/validity proofs. The joint sampling law and actual RNG are later-level obligations.

- **GP-004** — checked pathwise conditioning, residual covariance, PSD and orthogonality. Next: Conditional law and efficient conditional sampling with certified RNG.
- **GP-005** — Gaussian law of pathwise update and residual independence. Next: Disintegration, observation support and native sampling.
- **SS-019** — Backward affine conditional moment kernel with Joseph covariance and supplied residual draw. Next: FFBS joint probability law, RNG and streaming; complete supplied-tape support trace in SS-030 and finite queries in SS-034.
- **SS-030** — Rank-aware filter and backward smoother trace, missing and hard observations, supported FFBS paths. Next: Batch Gaussian probability-law equivalence, distributional FFBS theorem, native RNG and streaming memory optimization.

### R03-13 — ensemble transform Kalman methods

**Status:** `partial_L2`. **Scopes:** SS-028.

- **SS-028** — Checked deterministic ensemble transform with specified target moments. Next: Construct ensemble transforms, localized ensemble filtering and smoothing.

### R03-14 — moving horizon and constrained dynamic estimation

**Status:** `partial_L2`. **Scopes:** GE-016, SS-024.

- **GE-016** — Inequality-constrained finite field mode with checked KKT certificate. Next: Active-set solver completeness, truncated Gaussian conditioning and nonlinear constraints.
- **SS-024** — Vector quadratic segment elimination, optimality and semantic associativity. Next: Compressed canonical block coefficients, log normalizers, parallel filter/smoother execution and probability-law equivalence.

## Splines

### R04-01 — B-spline basis recursion

**Status:** `reference_L2`. **Scopes:** SP-003.

The roadmap records a complete reference-level claim. Preserve its regression checks; this does not certify the full native or probability-law implementation.

- **SP-003** — rational Cox-de Boor basis recursion, support and nonnegativity. Next: Partition of unity, endpoint handling and spline equivalence.

### R04-02 — natural/cubic/Hermite splines

**Status:** `partial_L2`. **Scopes:** SP-016, SP-017.

- **SP-016** — Cubic Hermite endpoint formulas and third-order integrated Wiener moment transitions. Next: Actual analytic derivative bridge, general arbitrary-order IWP and smoothing spline priors.
- **SP-017** — Second-order integrated Wiener bridge conditional moments and cubic Hermite mean identity. Next: Full bridge conditional probability law, natural spline and penalized objective equivalence.

### R04-03 — IWP arbitrary order and stochastic spline equivalence

**Status:** `partial_L2`. **Scopes:** SP-002, SP-016, SP-017.

- **SP-002** — integrated Wiener order 2 covariance composition and PSD. Next: Derive from continuous Wiener SDE and prove smoothing-spline equivalence.
- **SP-016** — Cubic Hermite endpoint formulas and third-order integrated Wiener moment transitions. Next: Actual analytic derivative bridge, general arbitrary-order IWP and smoothing spline priors.
- **SP-017** — Second-order integrated Wiener bridge conditional moments and cubic Hermite mean identity. Next: Full bridge conditional probability law, natural spline and penalized objective equivalence.

### R04-04 — thin-plate and tensor-product splines

**Status:** `partial_L2`. **Scopes:** SP-018, SP-020.

- **SP-018** — Tensor-product partition and additive design action. Next: Tensor spline evaluation on grids, penalized additive fitting and random-effects GAMM.
- **SP-020** — Finite thin-plate derivative penalty and checked penalized optimum. Next: Thin-plate radial basis, affine null space, constraints and adaptive knot placement.

### R04-05 — P-spline null-space and penalized objective

**Status:** `partial_L2`. **Scopes:** SP-001, SP-020.

- **SP-001** — difference penalty PSD and optimal penalized normal-equation fit. Next: Null-space theory, function-space smoothing spline equivalence.
- **SP-020** — Finite thin-plate derivative penalty and checked penalized optimum. Next: Thin-plate radial basis, affine null space, constraints and adaptive knot placement.

### R04-06 — GAM/GAMM

**Status:** `partial_L2`. **Scopes:** SP-018.

- **SP-018** — Tensor-product partition and additive design action. Next: Tensor spline evaluation on grids, penalized additive fitting and random-effects GAMM.

### R04-07 — shape constrained and adaptive splines

**Status:** `partial_L2`. **Scopes:** GE-016, SP-020.

- **GE-016** — Inequality-constrained finite field mode with checked KKT certificate. Next: Active-set solver completeness, truncated Gaussian conditioning and nonlinear constraints.
- **SP-020** — Finite thin-plate derivative penalty and checked penalized optimum. Next: Thin-plate radial basis, affine null space, constraints and adaptive knot placement.

### R04-08 — wavelets and multiscale bases

**Status:** `partial_L2`. **Scopes:** SP-019, SP-021.

- **SP-019** — Exact Haar pair transform and one-level inverse. Next: Recursive multilevel transform, boundary extension and wavelet regression.
- **SP-021** — Arbitrary finite dyadic Haar decomposition and exact reconstruction. Next: General finite wavelet families, boundary extension and coefficient-thresholding approximation guarantees.

## Fields/geostatistics

### R05-01 — Gaussian random field law

**Status:** `partial_L2`. **Scopes:** GA-001, GA-005, GA-007.

- **GA-001** — checked finite Gaussian covariance factors, rational-real bridge, Gaussian measure mean and covariance. Next: Disintegration, probability-law marginal consistency and process law, RNG correctness.
- **GA-005** — finite moment marginal selection, PSD and composition. Next: Consistency of measure pushforwards and process existence.
- **GA-007** — actual finite Gaussian marginal law consistency under arbitrary index selection. Next: Construct projective measure families and prove process existence.

### R05-02 — ordinary/universal constrained BLUP variance

**Status:** `reference_L2`. **Scopes:** KR-002, KR-003, LA-030, GA-010, GE-027.

The roadmap records a complete reference-level claim. Preserve its regression checks; this does not certify the full native or probability-law implementation.

- **KR-002** — ordinary/universal drift constraints and constrained BLUP optimality for successful KKT solves. Next: Full-rank and singular acceptance, variance formula, law equivalence and intrinsic kriging.
- **KR-003** — Rank-aware ordinary/universal constrained BLUP and kriging variance. Next: Solver completeness and native numeric tolerance/error; intrinsic generalized covariance and statistical estimation assumptions.
- **LA-030** — Checked rectangular Moore-Penrose inverse and minimum-norm least squares. Next: Prove rank-solver totality for consistent systems; stable rank-revealing numerical factorization.
- **GA-010** — Canonical supported degenerate conditioning with Moore-Penrose inverse. Next: Conditional measure and support/disintegration law; rank-solver totality and floating-point stability.
- **GE-027** — Finite multi-target co-kriging with general drift and Loewner-optimal error covariance. Next: Acceptance for compatible systems, uncertain drift design, continuous support integration and native accuracy.

### R05-03 — co-kriging and block kriging

**Status:** `reference_L2`. **Scopes:** KE-004, PN-001, IO-010, KE-008, GE-027, KE-023, KE-022.

The roadmap records a complete reference-level claim. Preserve its regression checks; this does not certify the full native or probability-law implementation.

**Completion boundary:** Finite exact reference only: multi-output latent covariance, normalized finite block operators with entrywise error propagation, joint multi-target kriging with arbitrary supplied drift and Loewner-optimal error covariance for successful checked solves. Continuous block integration, solver totality, joint field laws and native numerical accuracy remain separate.

- **KE-004** — finite-feature multi-output kernel validity. Next: General operator-valued kernels and multi-output likelihood.
- **PN-001** — quadrature with supplied kernel integrals and finite block observations. Next: Integral existence, derivation and approximation bounds; inverse problems and probabilistic ODE/PDE.
- **IO-010** — finite normalized observation weights, composition and covariance. Next: Continuous change-of-support integration and quadrature error.
- **KE-008** — finite linear observation Gram PSD, composition and cross covariance symmetry. Next: Continuous derivatives and integrals with approximation error.
- **GE-027** — Finite multi-target co-kriging with general drift and Loewner-optimal error covariance. Next: Acceptance for compatible systems, uncertain drift design, continuous support integration and native accuracy.
- **KE-023** — Normalized finite block quadrature and entrywise covariance error bounds. Next: Continuous quadrature and geometry discretization error; native integration.
- **KE-022** — Input-dependent multi-output covariance with independent latent kernels. Next: General cross-latent covariance and operator-valued/differentiated kernels; native evaluations.

### R05-04 — variogram validity and fitting

**Status:** `partial_L2`. **Scopes:** KE-003, GE-028, GE-026.

- **KE-003** — semivariogram identities and conditional negative definiteness for covariance-derived variograms. Next: General intrinsic variograms and estimation.
- **GE-028** — Finite empirical semivariogram bins and globally optimal nonnegative sill for a supplied shape. Next: Joint range/shape and anisotropy optimization, robust fitting, statistical accuracy.
- **GE-026** — Finite ordinary intrinsic kriging directly on CND semivariograms. Next: Higher-order intrinsic random functions/generalized drift, CND certification, totality and continuum law.

### R05-05 — intrinsic kriging

**Status:** `reference_L2`. **Scopes:** KR-002, PR-002, KR-003, GE-026.

The roadmap records a complete reference-level claim. Preserve its regression checks; this does not certify the full native or probability-law implementation.

**Completion boundary:** Finite ordinary intrinsic kriging reference: direct CND semivariogram KKT solve with sum-one constraint, optimality on zero-sum contrasts and joint-CND nonnegative error. Higher-order generalized intrinsic drift, intrinsic process construction, totality and native stability remain open.

- **KR-002** — ordinary/universal drift constraints and constrained BLUP optimality for successful KKT solves. Next: Full-rank and singular acceptance, variance formula, law equivalence and intrinsic kriging.
- **PR-002** — intrinsic precision constraint specification and checked constrained quadratic mode. Next: Null-space rank/propriety conditions, intrinsic laws and generalized covariance.
- **KR-003** — Rank-aware ordinary/universal constrained BLUP and kriging variance. Next: Solver completeness and native numeric tolerance/error; intrinsic generalized covariance and statistical estimation assumptions.
- **GE-026** — Finite ordinary intrinsic kriging directly on CND semivariograms. Next: Higher-order intrinsic random functions/generalized drift, CND certification, totality and continuum law.

### R05-06 — CAR/ICAR/SAR/BYM2

**Status:** `partial_L2`. **Scopes:** PD-002, PR-002, GF-018.

- **PD-002** — weighted local assembly and graph Laplacian PSD, constant nullspace. Next: Mesh geometry, boundary conditions, continuum convergence.
- **PR-002** — intrinsic precision constraint specification and checked constrained quadratic mode. Next: Null-space rank/propriety conditions, intrinsic laws and generalized covariance.
- **GF-018** — Graph ridge, SAR and mass-weighted SPDE precision assembly. Next: CAR/BYM2 and boundary laws; fractional continuum SPDE and convergence.

### R05-07 — anisotropic and nonstationary fields

**Status:** `partial_L2`. **Scopes:** KE-005, KE-007, KE-022.

- **KE-005** — rank-one envelopes, convergent kernel series, entrywise exponential and RBF PSD. Next: Native kernel matrix rounding, Matern PSD, other kernel families.
- **KE-007** — cosine, periodic RBF and spectral component PSD. Next: Certified trigonometric reference evaluation, spectral fitting and rational quadratic kernels.
- **KE-022** — Input-dependent multi-output covariance with independent latent kernels. Next: General cross-latent covariance and operator-valued/differentiated kernels; native evaluations.

### R05-08 — conditional field simulation

**Status:** `partial_L2`. **Scopes:** GP-003, GP-004, GP-005, GE-018, GE-025, GE-029, GE-030.

- **GP-003** — pathwise conditional simulation update. Next: Correct joint prior draws, RNG semantics, conditional law theorem.
- **GP-004** — checked pathwise conditioning, residual covariance, PSD and orthogonality. Next: Conditional law and efficient conditional sampling with certified RNG.
- **GP-005** — Gaussian law of pathwise update and residual independence. Next: Disintegration, observation support and native sampling.
- **GE-018** — Sequential Gaussian site simulation with supplied innovations and checked rational square roots. Next: Joint simulation distribution, RNG law and approximate local neighborhoods; preservation of accepted constraints in GE-025.
- **GE-025** — Sequential Gaussian site simulation retains every accepted exact site constraint. Next: Joint simulation distribution, approximate neighborhoods and external RNG law.
- **GE-029** — Supported pathwise hard-observation simulation preserving prior affine constraints. Next: Conditional law for supplied random Gaussian draws, noisy observations and structured sampling performance.
- **GE-030** — Exact finite categorical field-bank conditioning and inverse-CDF draws. Next: Field-bank construction, training-image generalization, sequential neighborhoods and stochastic RNG law.

### R05-09 — multivariate, compositional and transformed fields

**Status:** `partial_L2`. **Scopes:** GF-020, KE-022, GE-027.

- **GF-020** — Finite categorical threshold counts and compositional normalization. Next: Plurigaussian, indicator simulation, log-ratio and posterior laws.
- **KE-022** — Input-dependent multi-output covariance with independent latent kernels. Next: General cross-latent covariance and operator-valued/differentiated kernels; native evaluations.
- **GE-027** — Finite multi-target co-kriging with general drift and Loewner-optimal error covariance. Next: Acceptance for compatible systems, uncertain drift design, continuous support integration and native accuracy.

### R05-10 — manifold and graph fields

**Status:** `partial_L2`. **Scopes:** KE-018.

- **KE-018** — Finite projected latent covariance and checked graph inverse covariance. Next: Manifold geometry, intrinsic precision and metric graph differential covariance.

### R05-11 — spatiotemporal covariance

**Status:** `partial_L2`. **Scopes:** KE-005, PD-005.

- **KE-005** — rank-one envelopes, convergent kernel series, entrywise exponential and RBF PSD. Next: Native kernel matrix rounding, Matern PSD, other kernel families.
- **PD-005** — Finite separable space-time stencil precision PSD. Next: Coupled nonseparable spacetime evolution and continuum SPDE law.

### R05-12 — Student-t and copula fields

**Status:** `partial_L2`. **Scopes:** GF-024.

- **GF-024** — Finite positive scale-mixture covariance. Next: Inverse-gamma mixing, Student-t process law and copula dependence.

### R05-13 — Matheron pathwise conditioning and efficient conditional draws

**Status:** `partial_L2`. **Scopes:** GP-004, GP-005, GA-008, GA-009, GA-010, GE-029.

- **GP-004** — checked pathwise conditioning, residual covariance, PSD and orthogonality. Next: Conditional law and efficient conditional sampling with certified RNG.
- **GP-005** — Gaussian law of pathwise update and residual independence. Next: Disintegration, observation support and native sampling.
- **GA-008** — Rank-aware linear conditioning with covariance reduction and exact observation preservation. Next: Conditional probability kernel and rank-solver completeness; pseudoinverse construction and conditional support equivalence now covered by GA-010.
- **GA-009** — Joint covariance certification and supported conditional residual PSD. Next: Conditional probability law and native correspondence.
- **GA-010** — Canonical supported degenerate conditioning with Moore-Penrose inverse. Next: Conditional measure and support/disintegration law; rank-solver totality and floating-point stability.
- **GE-029** — Supported pathwise hard-observation simulation preserving prior affine constraints. Next: Conditional law for supplied random Gaussian draws, noisy observations and structured sampling performance.

### R05-14 — sequential Gaussian and direct sequential simulation

**Status:** `partial_L2`. **Scopes:** GE-018, GE-025, GE-029.

- **GE-018** — Sequential Gaussian site simulation with supplied innovations and checked rational square roots. Next: Joint simulation distribution, RNG law and approximate local neighborhoods; preservation of accepted constraints in GE-025.
- **GE-025** — Sequential Gaussian site simulation retains every accepted exact site constraint. Next: Joint simulation distribution, approximate neighborhoods and external RNG law.
- **GE-029** — Supported pathwise hard-observation simulation preserving prior affine constraints. Next: Conditional law for supplied random Gaussian draws, noisy observations and structured sampling performance.

### R05-15 — turning bands simulation

**Status:** `partial_L2`. **Scopes:** KE-017.

- **KE-017** — Directional kernel mixture and covariance Schur taper validity. Next: Turning bands sampling law, taper sparsity, cutoff and approximation error.

### R05-16 — truncated and plurigaussian categorical fields

**Status:** `partial_L2`. **Scopes:** GF-020, GE-019, GE-022, GE-030.

- **GF-020** — Finite categorical threshold counts and compositional normalization. Next: Plurigaussian, indicator simulation, log-ratio and posterior laws.
- **GE-019** — Finite categorical inverse-CDF selection, plurigaussian threshold map and sequential conditional simulation. Next: Normalized finite CDF totality supplied by GE-022; sampling distribution, indicator kriging provider and Gaussian latent field law remain.
- **GE-022** — Total normalized finite inverse-CDF selection. Next: Uniform RNG correspondence and conditional categorical field law.
- **GE-030** — Exact finite categorical field-bank conditioning and inverse-CDF draws. Next: Field-bank construction, training-image generalization, sequential neighborhoods and stochastic RNG law.

### R05-17 — sequential indicator simulation

**Status:** `partial_L2`. **Scopes:** GF-020, GE-019, GE-020, GE-022, GE-030.

- **GF-020** — Finite categorical threshold counts and compositional normalization. Next: Plurigaussian, indicator simulation, log-ratio and posterior laws.
- **GE-019** — Finite categorical inverse-CDF selection, plurigaussian threshold map and sequential conditional simulation. Next: Normalized finite CDF totality supplied by GE-022; sampling distribution, indicator kriging provider and Gaussian latent field law remain.
- **GE-020** — Finite training-pattern conditional masses and supported categorical draws. Next: Neighborhood extraction, training-image traversal, pattern backoff and full simulation law.
- **GE-022** — Total normalized finite inverse-CDF selection. Next: Uniform RNG correspondence and conditional categorical field law.
- **GE-030** — Exact finite categorical field-bank conditioning and inverse-CDF draws. Next: Field-bank construction, training-image generalization, sequential neighborhoods and stochastic RNG law.

### R05-18 — Gaussian anamorphosis and normal-score transform

**Status:** `partial_L2`. **Scopes:** GE-023.

- **GE-023** — Finite empirical midrank and ordered score lookup. Next: Certified inverse-normal score evaluation, back-transform and copula law.

### R05-19 — change-of-support and block integration error

**Status:** `partial_L2`. **Scopes:** KE-008, KE-023.

- **KE-008** — finite linear observation Gram PSD, composition and cross covariance symmetry. Next: Continuous derivatives and integrals with approximation error.
- **KE-023** — Normalized finite block quadrature and entrywise covariance error bounds. Next: Continuous quadrature and geometry discretization error; native integration.

### R05-20 — barrier and discontinuous spatial covariance

**Status:** `partial_L2`. **Scopes:** GF-021.

- **GF-021** — Independent-region discontinuous covariance. Next: Partially permeable barriers, metric-graph and manifold fields.

### R05-21 — disjunctive kriging

**Status:** `partial_L2`. **Scopes:** GE-024.

- **GE-024** — Finite orthonormal-score disjunctive kriging, rank-aware per-mode normal equations and target reconstruction. Next: Continuous Hermite score construction, covariance estimation, truncation error and full nonlinear conditional probability law.

### R05-22 — multiple-point statistics

**Status:** `partial_L2`. **Scopes:** GE-020, GE-022, GE-030.

- **GE-020** — Finite training-pattern conditional masses and supported categorical draws. Next: Neighborhood extraction, training-image traversal, pattern backoff and full simulation law.
- **GE-022** — Total normalized finite inverse-CDF selection. Next: Uniform RNG correspondence and conditional categorical field law.
- **GE-030** — Exact finite categorical field-bank conditioning and inverse-CDF draws. Next: Field-bank construction, training-image generalization, sequential neighborhoods and stochastic RNG law.

### R05-23 — extreme-value random fields

**Status:** `partial_L2`. **Scopes:** GE-021.

- **GE-021** — Finite excursion sets, maximum CDF and bounded categorical expectations. Next: Max-stable and random-closed-set constructions, field laws and disjunctive kriging predictor.

### R05-24 — random closed sets and excursion sets

**Status:** `partial_L2`. **Scopes:** GE-021.

- **GE-021** — Finite excursion sets, maximum CDF and bounded categorical expectations. Next: Max-stable and random-closed-set constructions, field laws and disjunctive kriging predictor.

### R05-25 — dual co-kriging and Hermite radial basis interpolation

**Status:** `partial_L2`. **Scopes:** GE-017, GE-027.

- **GE-017** — Finite Hermite feature interpolation and generalized kernel side constraints. Next: Analytic derivative kernels including radial RBF mixed derivatives, conditional positive definiteness.
- **GE-027** — Finite multi-target co-kriging with general drift and Loewner-optimal error covariance. Next: Acceptance for compatible systems, uncertain drift design, continuous support integration and native accuracy.

### R05-26 — metric-graph Matern and manifold domains

**Status:** `partial_L2`. **Scopes:** KE-018, GF-023.

- **KE-018** — Finite projected latent covariance and checked graph inverse covariance. Next: Manifold geometry, intrinsic precision and metric graph differential covariance.
- **GF-023** — Squared finite graph precision PSD. Next: Metric-graph and manifold Matérn law, discretization and boundary conditions.

## GP solvers/approximation

### R06-01 — Cholesky and sparse Cholesky

**Status:** `partial_L2`. **Scopes:** LA-003, ST-003, ST-004, LA-028, ST-008.

- **LA-003** — positive LDL factor reconstruction and determinant identity. Next: Prove acceptance on all SPD inputs; native square-root implementation.
- **ST-003** — Rank-space semiseparable LDL recurrence with verified factor reconstruction. Next: Prove recurrence acceptance for all SPD inputs and generator triangular recurrence equivalence (ST-004 supplies a residual-checked solve); native complexity and floating-point guarantees.
- **ST-004** — Semiseparable generator forward/backward substitutions and residual-checked solve. Next: Triangular recurrence correctness for all admissible factors, SPD totality and native performance.
- **LA-028** — Checked semidefinite LDL with zero pivots and weighted covariance factors. Next: Factorization completeness and native stability.
- **ST-008** — Symbolic elimination fill and checked masked LDL factorization. Next: Prove symbolic closure and factorization acceptance for all admissible SPD inputs; sparse compressed storage, ordering and numerical complexity.

### R06-02 — celerite semiseparable solve

**Status:** `partial_L2`. **Scopes:** ST-001, ST-002, ST-003, ST-004.

- **ST-001** — Toeplitz, Kronecker and symmetric semiseparable entries. Next: PSD conditions, fast structured factorizations, FFT and missing-grid operators.
- **ST-002** — Semiseparable prefix/suffix operator action and residual-checked solve. Next: Native prefix scans, generator solve completeness and complexity guarantees; see ST-004 for residual-checked substitution.
- **ST-003** — Rank-space semiseparable LDL recurrence with verified factor reconstruction. Next: Prove recurrence acceptance for all SPD inputs and generator triangular recurrence equivalence (ST-004 supplies a residual-checked solve); native complexity and floating-point guarantees.
- **ST-004** — Semiseparable generator forward/backward substitutions and residual-checked solve. Next: Triangular recurrence correctness for all admissible factors, SPD totality and native performance.

### R06-03 — exact half-integer Matern state-space

**Status:** `partial_L2`. **Scopes:** SS-022, SS-023.

- **SS-022** — Exact real OU and dimensionless Matérn 3/2 and 5/2 transitions with certified rational entrywise enclosures. Next: General physical-time conversion, tighter interval error tolerance and PSD-preserving native transition evaluation.
- **SS-023** — Real half-integer Matern process-noise PSD via dissipative energy. Next: Executable transition enclosures, floating-point correspondence and full conditional laws.

### R06-04 — rational Matern spectral approximation

**Status:** `partial_L2`. **Scopes:** KE-021.

- **KE-021** — Positive rational half-integer Matern spectral weights and finite quadrature covariance. Next: Normalization and Fourier transform correspondence; certified phase/quadrature error, non-half-integer rational spectral approximants and multidimensional extension.

### R06-05 — Toeplitz FFT/circulant

**Status:** `partial_L2`. **Scopes:** ST-001, ST-006.

- **ST-001** — Toeplitz, Kronecker and symmetric semiseparable entries. Next: PSD conditions, fast structured factorizations, FFT and missing-grid operators.
- **ST-006** — Exact finite circular convolution and circulant action. Next: FFT transform, Toeplitz embedding, spectral positivity and native fast execution.

### R06-06 — Kronecker/missing-grid projection

**Status:** `partial_L2`. **Scopes:** ST-001, GP-023.

- **ST-001** — Toeplitz, Kronecker and symmetric semiseparable entries. Next: PSD conditions, fast structured factorizations, FFT and missing-grid operators.
- **GP-023** — Structured interpolation covariance and matrix-free action. Next: Sparse interpolation construction, native complexity, approximation error.

### R06-07 — PCG/Lanczos/logdet

**Status:** `partial_L2`. **Scopes:** LA-007, LA-027, LA-029, LA-031, LA-032, LA-033.

- **LA-007** — matrix-free bounded-iteration rational CG with checked exact residual. Next: Convergence for SPD linear operators, PCG, tolerances and numerical bounds.
- **LA-027** — Guarded PCG and checked Jacobi application. Next: SPD and linearity contracts, block CG and convergence; LA-031/032 supply residual-error and finite GMRES/Galerkin optimality references.
- **LA-029** — Exact rational finite Euclidean and energy identities. Next: Connect exact identities to verified floating-point bounds.
- **LA-031** — Exact line minimization and coercive residual-error certificates. Next: Certified coercivity estimators and iterative convergence, native residual evaluation.
- **LA-032** — Finite Krylov GMRES minimum residual and Galerkin energy-optimal reference. Next: Arnoldi and short-recurrence MINRES, block methods, convergence and stable native implementation.
- **LA-033** — Rational unnormalized Lanczos recurrence with adjacent orthogonality. Next: Full Krylov orthogonality, Ritz and quadrature error/convergence, numerical reorthogonalization.

### R06-08 — inducing FITC/VFE/SVGP

**Status:** `partial_L2`. **Scopes:** AP-001, GP-024, GP-026, GP-027, GP-032, GP-033, GP-034.

- **AP-001** — finite basis covariance and inducing decomposition identity. Next: Residual PSD, approximation bounds, HSGP, FITC/VFE/SVGP objectives and gradients.
- **GP-024** — FITC residual diagonal and Gaussian VFE trace component. Next: Full VFE/SVGP objective, residual PSD from inducing law, variational gradients.
- **GP-026** — Gaussian sparse variational residual and complete finite objective statistics. Next: Prove probability-law ELBO integration, connect the natural-parameter objective of GP-032/033 to the ELBO statistics, certified log evaluation and gradients.
- **GP-027** — Checked Gaussian variational mean normal equations. Next: GP-032/033 supply finite canonical posterior mean/covariance optimum and additive statistics; link objectives, general likelihood and stochastic online updates.
- **GP-032** — Additive Gaussian linear-site sufficient statistics and exact posterior mean optimization. Next: Probabilistic inducing-site bridge, stochastic minibatch and general-likelihood objectives, native precision evaluation.
- **GP-033** — Finite Gaussian mean and covariance objective optimum via trace-logdet gap. Next: Derive probability-law ELBO integration and connect existing ELBO statistics, prove certificate completeness and gradients; certified log evaluation.
- **GP-034** — Rank-aware inducing decomposition with singular inducing blocks and FITC. Next: Global acceptance of rank solve, VFE/ELBO probability law and approximation/conditioning bounds.

### R06-09 — HSGP/KL and random Fourier features

**Status:** `partial_L2`. **Scopes:** AP-001, KE-016.

- **AP-001** — finite basis covariance and inducing decomposition identity. Next: Residual PSD, approximation bounds, HSGP, FITC/VFE/SVGP objectives and gradients.
- **KE-016** — Supplied paired spectral features, exact real cosine mode, finite nonnegative spectral mixture. Next: Certified trigonometric evaluation and approximation bounds for spectral quadrature/RFF.

### R06-10 — SKI/KISS-GP

**Status:** `partial_L2`. **Scopes:** GP-023.

- **GP-023** — Structured interpolation covariance and matrix-free action. Next: Sparse interpolation construction, native complexity, approximation error.

### R06-11 — Vecchia/NNGP complete factors

**Status:** `reference_L2`. **Scopes:** AP-003, GP-035.

The roadmap records a complete reference-level claim. Preserve its regression checks; this does not certify the full native or probability-law implementation.

- **AP-003** — complete ordered Vecchia factor with masked predecessors and PSD precision. Next: GP-035 now proves full-predecessor diagonalization and exact reconstruction for accepted factors; prove acceptance/totality, truncation error and native sparse complexity.
- **GP-035** — Full predecessor factor diagonalizes original covariance and reconstructs it exactly. Next: Prove factor/inverse acceptance for all admissible SPD inputs, truncation errors, sparse native implementation.

### R06-12 — hybrid Vecchia inducing

**Status:** `partial_L2`. **Scopes:** GP-029, GP-034, GP-035.

- **GP-029** — Low-rank inducing covariance plus Vecchia residual. Next: Hybrid training and posterior factorized solve.
- **GP-034** — Rank-aware inducing decomposition with singular inducing blocks and FITC. Next: Global acceptance of rank solve, VFE/ELBO probability law and approximation/conditioning bounds.
- **GP-035** — Full predecessor factor diagonalizes original covariance and reconstructs it exactly. Next: Prove factor/inverse acceptance for all admissible SPD inputs, truncation errors, sparse native implementation.

### R06-13 — tapering

**Status:** `reference_L2`. **Scopes:** KE-017.

The roadmap records a complete reference-level claim. Preserve its regression checks; this does not certify the full native or probability-law implementation.

- **KE-017** — Directional kernel mixture and covariance Schur taper validity. Next: Turning bands sampling law, taper sparsity, cutoff and approximation error.

### R06-14 — HODLR/hierarchical and multiresolution

**Status:** `partial_L2`. **Scopes:** ST-005, GP-031.

- **ST-005** — Two-block low-rank off-diagonal operator action. Next: Recursive hierarchy, low-rank compression, H2 transfers, multipole approximation and error bounds.
- **GP-031** — Finite independent latent multiresolution covariance and sum. Next: LatticeKrig basis generation, multilevel solver and continuum error.

### R06-15 — GPU/parallel planning

**Status:** `partial_L2`. **Scopes:** IO-023.

- **IO-023** — Unique task ownership and checked worker memory capacity. Next: Generate feasible balanced plans, execution correspondence and real allocation overhead.

### R06-16 — selected sparse inversion and marginal variances

**Status:** `reference_L2`. **Scopes:** GF-019, GF-022, ST-008, GF-025.

The roadmap records a complete reference-level claim. Preserve its regression checks; this does not certify the full native or probability-law implementation.

**Completion boundary:** Finite exact reference only: symbolic masked LDL, descending selected recurrence, checked dependency closure and proof of correspondence on selected inverse entries. The reference returns failure for invalid certificates. Automatic mask completeness, unconditional acceptance and native sparse complexity remain open.

- **GF-019** — Selected inverse-column solve and covariance extraction. Next: Selected inversion recurrence (Takahashi), sparse diagonal and selected-inverse bounds.
- **GF-022** — Descending Takahashi-style LDL inverse recurrence and checked marginal variances. Next: GF-025 supplies selected recurrence correspondence and checked dependency closure; prove automatic symbolic closure/totality and native selected inversion.
- **ST-008** — Symbolic elimination fill and checked masked LDL factorization. Next: Prove symbolic closure and factorization acceptance for all admissible SPD inputs; sparse compressed storage, ordering and numerical complexity.
- **GF-025** — Dependency-closed selected Takahashi inverse recurrence. Next: Prove automatic mask closure/acceptance for all SPD inputs; native sparse storage and complexity.

### R06-17 — incremental rank updates and downdates

**Status:** `partial_L2`. **Scopes:** GP-025, GP-030.

- **GP-025** — Checked low-rank inverse update (Woodbury for A+UUᵀ). Next: Downdates, efficient native rank updates, numerical error.
- **GP-030** — Checked rank downdate inverse and covariance pivot deflation. Next: Completeness of safe downdate, pivot selection and full low-rank factor reconstruction.

### R06-18 — pivoted Cholesky and structured preconditioning

**Status:** `partial_L2`. **Scopes:** LA-027, GP-030, ST-010, LA-031.

- **LA-027** — Guarded PCG and checked Jacobi application. Next: SPD and linearity contracts, block CG and convergence; LA-031/032 supply residual-error and finite GMRES/Galerkin optimality references.
- **GP-030** — Checked rank downdate inverse and covariance pivot deflation. Next: Completeness of safe downdate, pivot selection and full low-rank factor reconstruction.
- **ST-010** — Greedy positive-diagonal covariance deflation and trace-residual factor certificate. Next: Prove full-rank completion and spectral/trace convergence; structured preconditioner construction and native complexity.
- **LA-031** — Exact line minimization and coercive residual-error certificates. Next: Certified coercivity estimators and iterative convergence, native residual evaluation.

### R06-19 — block CG, MINRES and GMRES provider contracts

**Status:** `partial_L2`. **Scopes:** LA-027, LA-030, LA-031, LA-032.

- **LA-027** — Guarded PCG and checked Jacobi application. Next: SPD and linearity contracts, block CG and convergence; LA-031/032 supply residual-error and finite GMRES/Galerkin optimality references.
- **LA-030** — Checked rectangular Moore-Penrose inverse and minimum-norm least squares. Next: Prove rank-solver totality for consistent systems; stable rank-revealing numerical factorization.
- **LA-031** — Exact line minimization and coercive residual-error certificates. Next: Certified coercivity estimators and iterative convergence, native residual evaluation.
- **LA-032** — Finite Krylov GMRES minimum residual and Galerkin energy-optimal reference. Next: Arnoldi and short-recurrence MINRES, block methods, convergence and stable native implementation.

### R06-20 — Hutchinson/Hutch++ trace estimators and stochastic Lanczos quadrature

**Status:** `partial_L2`. **Scopes:** LA-026, LA-033, ST-009.

- **LA-026** — Exact weighted trace probing with identity second moment. Next: Random probing law, Hutch++ variance, concentration, Lanczos quadrature.
- **LA-033** — Rational unnormalized Lanczos recurrence with adjacent orthogonality. Next: Full Krylov orthogonality, Ritz and quadrature error/convergence, numerical reorthogonalization.
- **ST-009** — Orthogonal projector trace decomposition and supplied-probe Hutch++ reference. Next: Random-probe law, unbiasedness/variance, stochastic Lanczos quadrature and native matrix-free execution.

### R06-21 — BBMM matrix-free GP inference and LOVE predictive variance

**Status:** `partial_L2`. **Scopes:** LA-027, LA-031, LA-032, ST-010.

- **LA-027** — Guarded PCG and checked Jacobi application. Next: SPD and linearity contracts, block CG and convergence; LA-031/032 supply residual-error and finite GMRES/Galerkin optimality references.
- **LA-031** — Exact line minimization and coercive residual-error certificates. Next: Certified coercivity estimators and iterative convergence, native residual evaluation.
- **LA-032** — Finite Krylov GMRES minimum residual and Galerkin energy-optimal reference. Next: Arnoldi and short-recurrence MINRES, block methods, convergence and stable native implementation.
- **ST-010** — Greedy positive-diagonal covariance deflation and trace-residual factor certificate. Next: Prove full-rank completion and spectral/trace convergence; structured preconditioner construction and native complexity.

### R06-22 — contour-integral quadrature for matrix functions and sampling

**Status:** `partial_L2`. **Scopes:** ST-007.

- **ST-007** — Complex-shift real-block exact solve and residual. Next: Contour nodes, weights, matrix-function approximation and sampling law.

### R06-23 — fast multipole, H2 and recursive skeletonization

**Status:** `partial_L2`. **Scopes:** ST-005.

- **ST-005** — Two-block low-rank off-diagonal operator action. Next: Recursive hierarchy, low-rank compression, H2 transfers, multipole approximation and error bounds.

### R06-24 — online variational conditioning

**Status:** `partial_L2`. **Scopes:** GP-028, GP-032, GP-033, GP-034, KE-024.

- **GP-028** — Fixed-feature canonical Gaussian batch assimilation. Next: Online feature adaptation, forgetting, variational objective and non-Gaussian updates.
- **GP-032** — Additive Gaussian linear-site sufficient statistics and exact posterior mean optimization. Next: Probabilistic inducing-site bridge, stochastic minibatch and general-likelihood objectives, native precision evaluation.
- **GP-033** — Finite Gaussian mean and covariance objective optimum via trace-logdet gap. Next: Derive probability-law ELBO integration and connect existing ELBO statistics, prove certificate completeness and gradients; certified log evaluation.
- **GP-034** — Rank-aware inducing decomposition with singular inducing blocks and FITC. Next: Global acceptance of rank solve, VFE/ELBO probability law and approximation/conditioning bounds.
- **KE-024** — Posterior kernel valid on arbitrary finite query sets. Next: Rank-aware global posterior kernel, conditional probability law, numerical evaluation.

### R06-25 — LatticeKrig and fixed-rank multiresolution models

**Status:** `partial_L2`. **Scopes:** GP-031.

- **GP-031** — Finite independent latent multiresolution covariance and sum. Next: LatticeKrig basis generation, multilevel solver and continuum error.

### R06-26 — constrained Gaussian processes and truncated conditioning

**Status:** `partial_L2`. **Scopes:** GE-016, KE-020, GE-029, KE-024.

- **GE-016** — Inequality-constrained finite field mode with checked KKT certificate. Next: Active-set solver completeness, truncated Gaussian conditioning and nonlinear constraints.
- **KE-020** — Finite null-space physics-constrained covariance. Next: Construct basis for differential operators and prove continuum constraint/approximation.
- **GE-029** — Supported pathwise hard-observation simulation preserving prior affine constraints. Next: Conditional law for supplied random Gaussian draws, noisy observations and structured sampling performance.
- **KE-024** — Posterior kernel valid on arbitrary finite query sets. Next: Rank-aware global posterior kernel, conditional probability law, numerical evaluation.

### R06-27 — changepoint GP kernels

**Status:** `reference_L2`. **Scopes:** KE-014.

The roadmap records a complete reference-level claim. Preserve its regression checks; this does not certify the full native or probability-law implementation.

- **KE-014** — Nonstationary change-point covariance from gated independent kernels. Next: Specific smooth gating functions, fitting and differentiation.

### R06-28 — multi-fidelity and uncertain-input GP models

**Status:** `partial_L2`. **Scopes:** KE-019, KE-022.

- **KE-019** — Two-fidelity independent discrepancy covariance kernel. Next: Multiple fidelities, uncertain-input integration and inference.
- **KE-022** — Input-dependent multi-output covariance with independent latent kernels. Next: General cross-latent covariance and operator-valued/differentiated kernels; native evaluations.

## Stochastic processes

### R07-01 — Brownian path measure

**Status:** `partial_L2`. **Scopes:** PS-004, KE-006, GA-007, PS-008.

- **PS-004** — independent-increment grid covariance PSD and stationary scalar AR moments. Next: Continuous path laws, full time-series and exact OU transitions.
- **KE-006** — Brownian covariance on nonnegative times and real exponential PSD. Next: Process-level Brownian path and OU state-space equivalence.
- **GA-007** — actual finite Gaussian marginal law consistency under arbitrary index selection. Next: Construct projective measure families and prove process existence.
- **PS-008** — Brownian bridge moments and checked finite-state forward step. Next: Bridge law, continuous Fokker-Planck discretization and sensitivity; generator exponential.

### R07-02 — OU and exact linear SDE

**Status:** `partial_L2`. **Scopes:** KE-006, SS-022, SS-023.

- **KE-006** — Brownian covariance on nonnegative times and real exponential PSD. Next: Process-level Brownian path and OU state-space equivalence.
- **SS-022** — Exact real OU and dimensionless Matérn 3/2 and 5/2 transitions with certified rational entrywise enclosures. Next: General physical-time conversion, tighter interval error tolerance and PSD-preserving native transition evaluation.
- **SS-023** — Real half-integer Matern process-noise PSD via dissipative energy. Next: Executable transition enclosures, floating-point correspondence and full conditional laws.

### R07-03 — ARMA/ARIMA/VAR

**Status:** `partial_L2`. **Scopes:** PS-002, PS-004, PS-006.

- **PS-002** — AR(1), random-walk dynamics and Brownian bridge endpoints. Next: Stationarity conditions, OU, Brownian construction and long memory.
- **PS-004** — independent-increment grid covariance PSD and stationary scalar AR moments. Next: Continuous path laws, full time-series and exact OU transitions.
- **PS-006** — ARMA single-step and finite fractional differencing coefficients. Next: Recursive ARIMA/VAR and fractional Brownian kernel, stationarity and infinite series convergence.

### R07-04 — fractional Brownian and ARFIMA

**Status:** `partial_L2`. **Scopes:** PS-006.

- **PS-006** — ARMA single-step and finite fractional differencing coefficients. Next: Recursive ARIMA/VAR and fractional Brownian kernel, stationarity and infinite series convergence.

### R07-05 — Poisson/Lévy and renewal

**Status:** `partial_L2`. **Scopes:** PR-020, PS-007.

- **PR-020** — Checked finite-generator Euler stochastic transition. Next: Exact continuous-time semigroup, birth-death and jump path laws.
- **PS-007** — Renewal event times from positive supplied waiting times. Next: Poisson/Lévy and renewal waiting-time laws and increments.

### R07-06 — Hawkes and Cox

**Status:** `partial_L2`. **Scopes:** PR-022.

- **PR-022** — Hawkes supplied-decay event intensity recurrence. Next: Exponential evaluator, counting law and simulation.

### R07-07 — HMM backward and switching state space

**Status:** `partial_L2`. **Scopes:** PS-003, PS-005, PS-009.

- **PS-003** — HMM normalization and forward mass. Next: Viterbi, switching state-space and path laws; normalized backward smoothing and pair posteriors in PS-009.
- **PS-005** — HMM backward recursion and normalized smoothing mass. Next: Forward-backward law correspondence; switching state-space.
- **PS-009** — Finite-state normalized forward/backward trace and pair posterior balance. Next: Switching state-space reference, path law and Viterbi.

### R07-08 — birth-death and branching

**Status:** `partial_L2`. **Scopes:** PR-020.

- **PR-020** — Checked finite-generator Euler stochastic transition. Next: Exact continuous-time semigroup, birth-death and jump path laws.

### R07-09 — stochastic volatility and GARCH

**Status:** `partial_L2`. **Scopes:** PR-021.

- **PR-021** — GARCH variance recursion and stationary moment balance. Next: Full stochastic volatility and stationarity laws.

## SDE

### R08-01 — Ito and Stratonovich semantics

**Status:** `partial_L2`. **Scopes:** SD-024.

- **SD-024** — Local scalar Ito-Stratonovich conversion and additive jump accumulation. Next: Integral-law correspondence, multidimensional correction and jump diffusion law.

### R08-02 — strong/weak Euler-Maruyama convergence

**Status:** `partial_L2`. **Scopes:** SD-001.

- **SD-001** — Euler-Maruyama and scalar Milstein pathwise identities. Next: Brownian driver, exact linear SDE, strong/weak convergence, adaptive noise tree.

### R08-03 — Milstein convergence

**Status:** `partial_L2`. **Scopes:** SD-001.

- **SD-001** — Euler-Maruyama and scalar Milstein pathwise identities. Next: Brownian driver, exact linear SDE, strong/weak convergence, adaptive noise tree.

### R08-04 — stochastic Runge-Kutta

**Status:** `partial_L2`. **Scopes:** SD-021.

- **SD-021** — Additive-noise Heun step and limiting identities. Next: General stochastic RK order conditions and convergence.

### R08-05 — adaptive Brownian tree and rejection

**Status:** `partial_L2`. **Scopes:** SD-002, SD-022, SD-023.

- **SD-002** — Brownian bridge increment split algebra and nonnegative conditional variance. Next: Gaussian bridge law, RNG, adaptive rejection and stochastic convergence.
- **SD-022** — Path-preserving step-doubling trial with retained Brownian subincrements. Next: Recursive reference supplied by SD-023; stochastic bridge law and strong/weak convergence/error control remain.
- **SD-023** — Recursive Brownian tree integration with checked path reconstruction. Next: Global error controller, bridge distribution and stochastic convergence.

### R08-06 — implicit/stiff solvers

**Status:** `partial_L2`. **Scopes:** SD-020.

- **SD-020** — Pathwise implicit linear Euler reference. Next: Stiff stability, strong/weak convergence and Brownian path semantics.

### R08-07 — jump diffusion and diffusion bridges

**Status:** `partial_L2`. **Scopes:** PS-008, SD-024.

- **PS-008** — Brownian bridge moments and checked finite-state forward step. Next: Bridge law, continuous Fokker-Planck discretization and sensitivity; generator exponential.
- **SD-024** — Local scalar Ito-Stratonovich conversion and additive jump accumulation. Next: Integral-law correspondence, multidimensional correction and jump diffusion law.

### R08-08 — Fokker-Planck and sensitivities

**Status:** `partial_L2`. **Scopes:** SD-025.

- **SD-025** — Conservative finite Fokker-Planck evolution and exact discrete parameter tangent. Next: Construct fluxes from drift/diffusion and mesh geometry, boundary conditions, convergence and continuous sensitivity/adjoint law.

## SPDE

### R09-01 — Matern differential operator law

**Status:** `partial_L2`. **Scopes:** GF-018, GF-023.

- **GF-018** — Graph ridge, SAR and mass-weighted SPDE precision assembly. Next: CAR/BYM2 and boundary laws; fractional continuum SPDE and convergence.
- **GF-023** — Squared finite graph precision PSD. Next: Metric-graph and manifold Matérn law, discretization and boundary conditions.

### R09-02 — finite element mesh/boundaries

**Status:** `partial_L2`. **Scopes:** IO-009, PD-006.

- **IO-009** — geometry exchange and barycentric validation. Next: AxiomGeo adapters, valid geometry, actual CRS transforms and mesh quality.
- **PD-006** — Linear one-dimensional finite-element local stiffness PSD. Next: Mass PSD, global assembly, boundary constraints and mesh discretization.

### R09-03 — mass and stiffness assembly

**Status:** `partial_L2`. **Scopes:** PD-002, GF-018, PD-006.

- **PD-002** — weighted local assembly and graph Laplacian PSD, constant nullspace. Next: Mesh geometry, boundary conditions, continuum convergence.
- **GF-018** — Graph ridge, SAR and mass-weighted SPDE precision assembly. Next: CAR/BYM2 and boundary laws; fractional continuum SPDE and convergence.
- **PD-006** — Linear one-dimensional finite-element local stiffness PSD. Next: Mass PSD, global assembly, boundary constraints and mesh discretization.

### R09-04 — anisotropic and nonstationary SPDE

**Status:** `partial_L2`. **Scopes:** GF-018.

- **GF-018** — Graph ridge, SAR and mass-weighted SPDE precision assembly. Next: CAR/BYM2 and boundary laws; fractional continuum SPDE and convergence.

### R09-05 — fractional/rational operator approximation

**Status:** `partial_L2`. **Scopes:** PD-003.

- **PD-003** — Positive shifted-resolvent mixture for finite fractional operator approximations. Next: Fractional-power quadrature error and continuum SPDE discretization convergence.

### R09-06 — spatiotemporal SPDE

**Status:** `partial_L2`. **Scopes:** PD-005.

- **PD-005** — Finite separable space-time stencil precision PSD. Next: Coupled nonseparable spacetime evolution and continuum SPDE law.

### R09-07 — multigrid and discretization error

**Status:** `partial_L2`. **Scopes:** PD-004.

- **PD-004** — Galerkin coarse-grid matrix PSD and checked coarse residual/optimality. Next: Smoother and multigrid cycles, convergence and mesh approximation errors.

## Non-Gaussian

### R10-01 — Bernoulli/Poisson/Student-t likelihoods

**Status:** `partial_L2`. **Scopes:** NG-020, NG-022, SS-025, NG-023.

- **NG-020** — Finite Bayes and bounded Bernoulli probability. Next: Real log likelihoods, Poisson/Student-t, posterior integration.
- **NG-022** — Finite scalar EP cavity, tilted-moment projection and positive-precision damping. Next: Automatic likelihood quadrature, evidence, convergence and multivariate EP; bounded multi-site sweeps in NG-024.
- **SS-025** — Student-t local precision and one checked robust measurement update. Next: Iterated reweighting, adaptive noise recursion and Student-t probability-law correspondence.
- **NG-023** — Finite truncated Poisson recurrence and censored event mass. Next: Untruncated count law, ordinal likelihood parameterization and inference.

### R10-02 — censored, ordinal and compositional likelihoods

**Status:** `partial_L2`. **Scopes:** NG-020, NG-023.

- **NG-020** — Finite Bayes and bounded Bernoulli probability. Next: Real log likelihoods, Poisson/Student-t, posterior integration.
- **NG-023** — Finite truncated Poisson recurrence and censored event mass. Next: Untruncated count law, ordinal likelihood parameterization and inference.

### R10-03 — Laplace, EP, VI and INLA

**Status:** `partial_L2`. **Scopes:** NG-001, NG-021, NG-022, NG-024, GP-032, GP-033.

- **NG-001** — local quadratic Newton direction residual. Next: Concrete likelihoods, derivatives, Laplace normalization, EP, VI, INLA, non-Gaussian inference.
- **NG-021** — Checked local Laplace quadratic covariance and mean. Next: Mode convergence, normalized Laplace law, EP, VI, INLA.
- **NG-022** — Finite scalar EP cavity, tilted-moment projection and positive-precision damping. Next: Automatic likelihood quadrature, evidence, convergence and multivariate EP; bounded multi-site sweeps in NG-024.
- **NG-024** — Bounded multi-site scalar EP sweeps with exact cavity accounting and positive posterior precision. Next: Automatic tilted likelihood quadrature, evidence, convergence and multivariate EP.
- **GP-032** — Additive Gaussian linear-site sufficient statistics and exact posterior mean optimization. Next: Probabilistic inducing-site bridge, stochastic minibatch and general-likelihood objectives, native precision evaluation.
- **GP-033** — Finite Gaussian mean and covariance objective optimum via trace-logdet gap. Next: Derive probability-law ELBO integration and connect existing ELBO statistics, prove certificate completeness and gradients; certified log evaluation.

### R10-04 — multi-output/warped/deep GP

**Status:** `partial_L2`. **Scopes:** KE-004, KE-022.

- **KE-004** — finite-feature multi-output kernel validity. Next: General operator-valued kernels and multi-output likelihood.
- **KE-022** — Input-dependent multi-output covariance with independent latent kernels. Next: General cross-latent covariance and operator-valued/differentiated kernels; native evaluations.

### R10-05 — structured model provider to AxiomInfer

**Status:** `partial_L2`. **Scopes:** IO-001, IO-007, IO-008, IO-015.

- **IO-001** — checked external solve and strict model-exactness gate. Next: Actual AxiomAD/AxiomInfer adapters, ABI, automatic solver planner and verified error budgets.
- **IO-007** — objective composition, missing derivatives and real Frechet derivative addition. Next: Connect exact and native oracles; log-zero and nonsmooth domains; Hessian correspondence.
- **IO-008** — checked canonical latent Gaussian reconstruction. Next: Law-level reconstruction and RNG; native AxiomInfer adapter.
- **IO-015** — parameterized latent oracle checked canonical reconstruction. Next: Correct marginal and conditional probability laws; actual AxiomInfer integration.

## Probabilistic numerics

### R11-01 — kernel integrals and Bayesian quadrature guarantees

**Status:** `partial_L2`. **Scopes:** PN-001, KE-008.

- **PN-001** — quadrature with supplied kernel integrals and finite block observations. Next: Integral existence, derivation and approximation bounds; inverse problems and probabilistic ODE/PDE.
- **KE-008** — finite linear observation Gram PSD, composition and cross covariance symmetry. Next: Continuous derivatives and integrals with approximation error.

### R11-02 — probabilistic ODE/PDE and linear solves

**Status:** `partial_L2`. **Scopes:** PN-022, LA-031, LA-032.

- **PN-022** — Noise-free finite Gaussian collocation with supported observations and observed-direction zero variance. Next: ODE/PDE-specific bases/operators, probability-law semantics and continuum error.
- **LA-031** — Exact line minimization and coercive residual-error certificates. Next: Certified coercivity estimators and iterative convergence, native residual evaluation.
- **LA-032** — Finite Krylov GMRES minimum residual and Galerkin energy-optimal reference. Next: Arnoldi and short-recurrence MINRES, block methods, convergence and stable native implementation.

### R11-03 — Bayesian inverse problems

**Status:** `partial_L2`. **Scopes:** PN-020, PN-022.

- **PN-020** — Scalar observation variance reduction. Next: Design across batches, continuous functionals, Bayesian optimization.
- **PN-022** — Noise-free finite Gaussian collocation with supported observations and observed-direction zero variance. Next: ODE/PDE-specific bases/operators, probability-law semantics and continuum error.

### R11-04 — data assimilation

**Status:** `partial_L2`. **Scopes:** PN-020.

- **PN-020** — Scalar observation variance reduction. Next: Design across batches, continuous functionals, Bayesian optimization.

### R11-05 — physics-informed kernels

**Status:** `partial_L2`. **Scopes:** KE-020.

- **KE-020** — Finite null-space physics-constrained covariance. Next: Construct basis for differential operators and prove continuum constraint/approximation.

### R11-06 — experimental design and Bayesian optimization

**Status:** `partial_L2`. **Scopes:** PN-020.

- **PN-020** — Scalar observation variance reduction. Next: Design across batches, continuous functionals, Bayesian optimization.

### R11-07 — polynomial chaos and uncertainty propagation

**Status:** `partial_L2`. **Scopes:** PN-023.

- **PN-023** — Finite orthonormal polynomial-chaos coefficient projection and energy. Next: Build polynomial basis and quadrature for specific measures; nonlinear propagation and approximation error.

### R11-08 — multilevel Monte Carlo

**Status:** `partial_L2`. **Scopes:** PN-021.

- **PN-021** — Finite averages and pathwise two-level correction. Next: Sampling-law unbiasedness, variance reduction, MLMC convergence.

## Interoperability

### R12-01 — AxiomAD differentiation provider

**Status:** `partial_L2`. **Scopes:** IO-001, IO-005, IO-006, IO-007, IO-021.

- **IO-001** — checked external solve and strict model-exactness gate. Next: Actual AxiomAD/AxiomInfer adapters, ABI, automatic solver planner and verified error budgets.
- **IO-005** — linear solve tangent equation and uniqueness. Next: Real differentiability of solve map and implementation of implicit derivative.
- **IO-006** — quadratic oracle directional expansion. Next: AxiomAD native adapter and real derivative correspondence.
- **IO-007** — objective composition, missing derivatives and real Frechet derivative addition. Next: Connect exact and native oracles; log-zero and nonsmooth domains; Hessian correspondence.
- **IO-021** — Validated provider dispatch and fallback with residual check. Next: External backend identity, authentic receipts, native adapter integration.

### R12-02 — AxiomInfer marginal/conditional oracle

**Status:** `partial_L2`. **Scopes:** IO-001, IO-008, IO-015.

- **IO-001** — checked external solve and strict model-exactness gate. Next: Actual AxiomAD/AxiomInfer adapters, ABI, automatic solver planner and verified error budgets.
- **IO-008** — checked canonical latent Gaussian reconstruction. Next: Law-level reconstruction and RNG; native AxiomInfer adapter.
- **IO-015** — parameterized latent oracle checked canonical reconstruction. Next: Correct marginal and conditional probability laws; actual AxiomInfer integration.

### R12-03 — cross-language model IR and C ABI

**Status:** `partial_L2`. **Scopes:** IO-011, IO-014, IO-024.

- **IO-011** — logical array layout and read-only bounds. Next: Native size overflow, alignment, mutable aliasing, ownership, serialization and ABI.
- **IO-014** — version, capability, evidence metadata and qualified provider selection. Next: Authenticating and replaying evidence, cross-repository conformance, native ABI and measured memory.
- **IO-024** — Versioned generational single-slot model lifecycle and ownership checks. Next: Multi-slot table, authenticated caller, wire encoding/decoding, concurrent ownership, finite counter overflow and native ABI correspondence.

### R12-04 — exactness/error certificates and planner

**Status:** `partial_L2`. **Scopes:** IO-002, IO-013, IO-014, IO-021, IO-022, IO-023, LA-031.

- **IO-002** — planner checks declared exactness, error and memory eligibility. Next: Verify provider bounds, actual memory and optimal scheduling.
- **IO-013** — checked deterministic componentwise error and composition. Next: Actual model/numerical errors and probabilistic bounds, physical units and native correspondence.
- **IO-014** — version, capability, evidence metadata and qualified provider selection. Next: Authenticating and replaying evidence, cross-repository conformance, native ABI and measured memory.
- **IO-021** — Validated provider dispatch and fallback with residual check. Next: External backend identity, authentic receipts, native adapter integration.
- **IO-022** — Minimum declared-cost compatible provider selection. Next: Measured costs, actual memory proof, model exactness and ABI contracts.
- **IO-023** — Unique task ownership and checked worker memory capacity. Next: Generate feasible balanced plans, execution correspondence and real allocation overhead.
- **LA-031** — Exact line minimization and coercive residual-error certificates. Next: Certified coercivity estimators and iterative convergence, native residual evaluation.

### R12-05 — native extraction/IEEE correspondence

**Status:** `planned`. No registered reference scope.

Native extraction/IEEE correspondence is a native delivery and L4 obligation. Preserve a typed executable specification and an explicit numerical error contract; do not claim native correspondence from Lean-only proofs.

### R12-06 — Python/R/Julia and external benchmarks

**Status:** `planned`. No registered reference scope.

Language bindings and external benchmarks are delivery obligations. Specify interface and finite conformance fixtures at L2; actual adapters and benchmark execution require later implementation.

### R12-07 — typed operator and adjoint exchange

**Status:** `reference_L2`. **Scopes:** IO-003.

The roadmap records a complete reference-level claim. Preserve its regression checks; this does not certify the full native or probability-law implementation.

- **IO-003** — typed operator application, adjoint, linearity and composition. Next: Native matrix-free provider, derivative and roundoff correspondence.

### R12-08 — provider-independent supported moment conditioning

**Status:** `reference_L2`. **Scopes:** IO-004, GA-008, GA-009, GA-010.

The roadmap records a complete reference-level claim. Preserve its regression checks; this does not certify the full native or probability-law implementation.

- **IO-004** — checked linear solves and supported conditioning independent of provider. Next: Probability-law conditioning, numerical tolerances and native adapters.
- **GA-008** — Rank-aware linear conditioning with covariance reduction and exact observation preservation. Next: Conditional probability kernel and rank-solver completeness; pseudoinverse construction and conditional support equivalence now covered by GA-010.
- **GA-009** — Joint covariance certification and supported conditional residual PSD. Next: Conditional probability law and native correspondence.
- **GA-010** — Canonical supported degenerate conditioning with Moore-Penrose inverse. Next: Conditional measure and support/disintegration law; rank-solver totality and floating-point stability.

### R12-09 — implicit differentiation through numerical solves

**Status:** `partial_L2`. **Scopes:** IO-005, IO-006.

- **IO-005** — linear solve tangent equation and uniqueness. Next: Real differentiability of solve map and implementation of implicit derivative.
- **IO-006** — quadratic oracle directional expansion. Next: AxiomAD native adapter and real derivative correspondence.

### R12-10 — log-density composition and derivative contracts

**Status:** `partial_L2`. **Scopes:** IO-007.

- **IO-007** — objective composition, missing derivatives and real Frechet derivative addition. Next: Connect exact and native oracles; log-zero and nonsmooth domains; Hessian correspondence.

### R12-11 — canonical latent reconstruction reference

**Status:** `reference_L2`. **Scopes:** IO-008, IO-015, LA-030.

The roadmap records a complete reference-level claim. Preserve its regression checks; this does not certify the full native or probability-law implementation.

- **IO-008** — checked canonical latent Gaussian reconstruction. Next: Law-level reconstruction and RNG; native AxiomInfer adapter.
- **IO-015** — parameterized latent oracle checked canonical reconstruction. Next: Correct marginal and conditional probability laws; actual AxiomInfer integration.
- **LA-030** — Checked rectangular Moore-Penrose inverse and minimum-norm least squares. Next: Prove rank-solver totality for consistent systems; stable rank-revealing numerical factorization.

### R12-12 — geometry provider mesh and barycentric exchange

**Status:** `partial_L2`. **Scopes:** IO-009.

- **IO-009** — geometry exchange and barycentric validation. Next: AxiomGeo adapters, valid geometry, actual CRS transforms and mesh quality.

### R12-13 — finite change of support and normalized aggregation

**Status:** `reference_L2`. **Scopes:** IO-010.

The roadmap records a complete reference-level claim. Preserve its regression checks; this does not certify the full native or probability-law implementation.

- **IO-010** — finite normalized observation weights, composition and covariance. Next: Continuous change-of-support integration and quadrature error.

### R12-14 — random tape replay and stream allocation

**Status:** `partial_L2`. **Scopes:** IO-012.

- **IO-012** — deterministic random tape and disjoint counter ranges. Next: RNG law and statistical independence; finite counter width and native replay.

### R12-15 — error composition and provenance verification

**Status:** `partial_L2`. **Scopes:** IO-013, IO-014.

- **IO-013** — checked deterministic componentwise error and composition. Next: Actual model/numerical errors and probabilistic bounds, physical units and native correspondence.
- **IO-014** — version, capability, evidence metadata and qualified provider selection. Next: Authenticating and replaying evidence, cross-repository conformance, native ABI and measured memory.

### R12-16 — cross-language read-only array layout reference

**Status:** `reference_L2`. **Scopes:** IO-011.

The roadmap records a complete reference-level claim. Preserve its regression checks; this does not certify the full native or probability-law implementation.

- **IO-011** — logical array layout and read-only bounds. Next: Native size overflow, alignment, mutable aliasing, ownership, serialization and ABI.

### R12-17 — cross-repository conformance fixtures and semantic version negotiation

**Status:** `partial_L2`. **Scopes:** IO-014, IO-021.

- **IO-014** — version, capability, evidence metadata and qualified provider selection. Next: Authenticating and replaying evidence, cross-repository conformance, native ABI and measured memory.
- **IO-021** — Validated provider dispatch and fallback with residual check. Next: External backend identity, authentic receipts, native adapter integration.

### R12-18 — native ABI lifecycle, status, ownership and serialized model versioning

**Status:** `partial_L2`. **Scopes:** IO-024.

- **IO-024** — Versioned generational single-slot model lifecycle and ownership checks. Next: Multi-slot table, authenticated caller, wire encoding/decoding, concurrent ownership, finite counter overflow and native ABI correspondence.
