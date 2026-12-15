import AxiomGP.Approximation.StructuredUpdates
import AxiomGP.Foundations.Determinant
import AxiomGP.GaussianProcesses.Likelihood
import AxiomGP.Geostatistics.BLUP

/-! Round 016. Gaussian sparse variational objective in finite moment form.
For f | u = N(A u, C), q(u) = N(m,S), K is the prior inducing covariance.
The executable statistics are exact rationals; logs are specified over reals.
The probabilistic ELBO integration theorem and optimizer convergence are separate.
-/
namespace AxiomGP.Approximation.Variational
open Linear BigOperators
variable {n r : Nat}

structure Model (n r : Nat) where
  projection : QMat n r
  residual : QMat n n
  inducing : QMat r r
  noise : ℚ
  observed : QVec n

def predicted (s : Model n r) (q : Moments ℚ r) : Moments ℚ n :=
  Moments.transform q s.projection vzero s.residual

def expectedResidual (s : Model n r) (q : Moments ℚ r) : ℚ :=
  let p := predicted s q
  dot (vsub s.observed p.mean) (vsub s.observed p.mean) + StructuredUpdates.trace p.covariance

theorem predicted_psd (s : Model n r) (q : Moments ℚ r)
    (hq : IsPSD q.covariance) (hr : IsPSD s.residual) : IsPSD (predicted s q).covariance :=
  Moments.transform_psd q s.projection vzero s.residual hq hr

theorem expectedResidual_decomposition (s : Model n r) (q : Moments ℚ r) :
    expectedResidual s q = dot (vsub s.observed (mv s.projection q.mean))
      (vsub s.observed (mv s.projection q.mean)) +
      StructuredUpdates.trace (mm (mm s.projection q.covariance) (transpose s.projection)) +
      StructuredUpdates.trace s.residual := by
  simp [expectedResidual, predicted, Moments.transform, Linear.vadd_zero, StructuredUpdates.trace,
    madd, Finset.sum_add_distrib]
  ring

theorem expectedResidual_nonnegative (s : Model n r) (q : Moments ℚ r)
    (hq : IsPSD q.covariance) (hr : IsPSD s.residual) : 0 ≤ expectedResidual s q := by
  have hp := predicted_psd s q hq hr
  unfold expectedResidual StructuredUpdates.trace dot
  apply add_nonneg
  · exact Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)
  · apply Finset.sum_nonneg
    intro i _
    have he := hp.2 (fun j => if j = i then 1 else 0)
    simpa [quadratic, mv, dot, ite_mul] using he

structure Stats where
  squaredResidual : ℚ
  priorDet : ℚ
  variationalDet : ℚ
  priorTrace : ℚ
  priorMeanQuadratic : ℚ
  deriving Repr

def statistics (s : Model n r) (q : Moments ℚ r) : Option Stats := do
  if s.noise ≤ 0 then none else
    let fk ← ldl s.inducing
    let fq ← ldl q.covariance
    let ki ← checkedInverse s.inducing
    pure ⟨expectedResidual s q, ∏ i, fk.diagonal i, ∏ i, fq.diagonal i,
      StructuredUpdates.trace (mm ki q.covariance), quadratic ki q.mean⟩

/-- E_q log p(y|f) - KL(q(u)||p(u)), including both normalizing terms.
The real expression is intentionally not an unchecked floating-point evaluator. -/
noncomputable def elbo (n r : Nat) (noise : ℚ) (s : Stats) : ℝ :=
  -((n : ℝ) * Real.log (2 * Real.pi * (noise : ℝ)) + (s.squaredResidual : ℝ)/(noise : ℝ))/2 -
  ((s.priorTrace : ℝ) + (s.priorMeanQuadratic : ℝ) - (r : ℝ) +
    Real.log (s.priorDet : ℝ) - Real.log (s.variationalDet : ℝ))/2

theorem statistics_positive (s : Model n r) (q : Moments ℚ r) (v : Stats)
    (h : statistics s q = some v) : 0 < s.noise ∧ 0 < v.priorDet ∧ 0 < v.variationalDet := by
  unfold statistics at h
  split at h
  next _ => contradiction
  next hn =>
    cases hk : ldl s.inducing with
    | none => simp [hk] at h
    | some fk =>
      simp only [hk] at h
      cases hq : ldl q.covariance with
      | none => simp [hq] at h
      | some fq =>
        simp only [hq] at h
        cases hi : checkedInverse s.inducing with
        | none => simp [hi] at h
        | some ki =>
          simp only [hi] at h
          injection h with hv; subst v
          exact ⟨lt_of_not_ge hn, GaussianProcesses.factor_determinant_positive _ _ hk,
            GaussianProcesses.factor_determinant_positive _ _ hq⟩

/-- Canonical optimum of the Gaussian variational quadratic in the inducing
mean, conditional on a supplied prior precision and observation variance. -/
def meanPrecision (s : Model n r) (ki : QMat r r) : QMat r r :=
  madd ki (mscale (1/s.noise) (mm (transpose s.projection) s.projection))

def meanRhs (s : Model n r) : QVec r := vscale (1/s.noise) (mv (transpose s.projection) s.observed)

def optimumMean (s : Model n r) : Option (QVec r) := do
  if s.noise ≤ 0 then none else
    let ki ← checkedInverse s.inducing
    solveVec (meanPrecision s ki) (meanRhs s)

theorem meanPrecision_psd (s : Model n r) (ki : QMat r r) (hn : 0 < s.noise) (hk : IsPSD ki) :
    IsPSD (meanPrecision s ki) := by
  apply psd_add hk
  apply psd_scale _ (div_nonneg (by norm_num) hn.le)
  simpa only [transpose_transpose] using gram_psd (transpose s.projection)

theorem optimumMean_normal (s : Model n r) (m : QVec r) (h : optimumMean s = some m) :
    ∃ ki, mm s.inducing ki = eye ∧ mm ki s.inducing = eye ∧
      mv (meanPrecision s ki) m = meanRhs s := by
  unfold optimumMean at h
  split at h
  next _ => contradiction
  next _ =>
    cases hi : checkedInverse s.inducing with
    | none => simp [hi] at h
    | some ki =>
      simp only [hi] at h
      exact ⟨ki, (checkedInverse_sound _ _ hi).1, (checkedInverse_sound _ _ hi).2,
        solveVec_residual _ _ _ h⟩

end AxiomGP.Approximation.Variational
