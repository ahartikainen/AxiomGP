# Round 0027 — remaining planned mathematical references

Round 0026 is the source baseline. The latest remote result observed before this campaign was the successful Round 0025 audit (run 49525758741, commit 31b8e306e10032f7a1ec67733864f5b4bf0ed600). Round 0026 has not yet been confirmed on the remote. Apply the Round 0026 patch before this patch if starting from the Round 0025 tree.

## New references

- Finite disjunctive kriging: normalized finite orthonormal score basis, target expansion, checked rank-aware per-score normal equations, optimum per-mode prediction and target reconstruction. Constant modes with consistent zero covariance are supported. Continuous score construction and distributional/truncation error remain open.
- Rank-aware ordinary and universal kriging: singular compatible KKT solves with checked residual and drift constraints, exact multiplier variance identity, nonnegative error under joint PSD, and constrained optimum. This closes the finite reference claim R05-02. It does not assert completeness of pivot search, minimum norm, or floating-point accuracy.
- Rational Matern spectrum: positive even rational density shape for 1D half-integer smoothness, positive quadrature weights and PSD covariance for supplied paired phase features. Continuous Fourier normalization, approximation rates and general fractional spectral approximations remain open.
- Finite Fokker-Planck: checked conservative generator, CFL-checked nonnegative evolution, exact discrete tangent and second-order perturbation identity. This is a conservative cell-mass reference for supplied flux rates, not a drift/diffusion mesh discretization or continuous PDE convergence theorem.
- Handle lifecycle: sequential model envelope allocation, version and owner checks, release and rejection of stale handles even after reallocation. No native pointers, concurrency, authentication, fixed-width generation overflow or wire codec claims.
- Multilevel Haar: dyadic signal and detail trees with exact two-way decomposition/reconstruction and approximation mean at every finite level.

All six mathematical modules and the new fixtures are Lean-only. Two roadmap subjects (native IEEE/extraction and language bindings/external benchmarks) remain planned. Four formerly planned subjects are now partial L2; ordinary/universal constrained BLUP variance is promoted to finite reference L2. The broader partial subjects are not complete. See the closure register for each remaining obligation.

Regenerate both progress views and the closure register after changing manifests. All existing audit stages remain enabled.
