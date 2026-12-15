# Round 0028 - rank-aware filtering and finite reference closure

Baseline: Round 0027. This campaign is a local patch; no remote workflow is required to apply it. The last confirmed full remote audit was Round 0025. Round 0026 and 0027 had separate local campaign audits.

## Additions

- Supported linear conditioning: exact rational covariance reduction, posterior PSD, and preservation of previously exact observations. Joint covariance certificates allow singular observation covariance and check gain compatibility.
- Semidefinite LDL: checked zero pivots, independent exact reconstruction, nonnegative diagonal and weighted factors. Acceptance is sound; total factorization completeness is not claimed.
- Rank-aware filter/smoother history: missing observations, supported hard constraints, whole history length/PSD, backward draws with checked terminal and residual support. FFBS consumes supplied states and residuals, not an RNG.
- Signed-weight UKF: exact prior moment matching, checked nonlinear propagation and joint covariance, canonical scaled alpha/beta/kappa weights, complete predict-measure reference with supplied checked rational roots. Indefinite or unsupported results are rejected.
- Information-form bridge: successful full-rank canonical and covariance-form updates agree exactly; prediction through checked conversion. Sparse and singular canonical algorithms remain open.
- Direct UD: weighted row orthogonalization for rectangular covariance factors, including zero pivots; checked factor identity, prediction and Joseph update. This is not a Householder QR algorithm, and floating-point stability is not claimed.
- Fixed-point and fixed-lag queries: exact correspondence to the full finite smoothing trace; no incremental storage optimization claim.
- Sequential Gaussian simulation: proof that previously accepted exact sites remain fixed as more sites are sampled.
- Finite HMM trace: normalized forward/backward smoothing with pair posterior balance and impossible evidence rejection. Switching Gaussian models and Viterbi remain open.
- Multi-site scalar EP: finite sweeps with exact cavity accounting, positive posterior precision, signed site terms and checked damping. Tilted quadrature weights are supplied; full likelihood integration and convergence remain open.

## Roadmap promotions

R03-06 (fixed-point/fixed-lag smoothing), R03-07 (sigma-point selection/UKF), and R03-12 (FFBS) now have complete finite reference claims within the explicit completion boundaries in research/roadmap.json. These do not imply probability-law equivalence, arbitrary-real executable evaluation, native implementation, or optimal memory use. Other partially covered subjects retain their previous status.

The 12 new modules and 110 regression fixtures were compiled against the pinned Lean/Mathlib environment. The 78 new theorem declarations were individually audited. This is targeted campaign evidence, not a new complete-library audit. Regenerate progress and closure views on every manifest change.
