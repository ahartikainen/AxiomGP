import AxiomGP.Kernels.Positive
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Spectral and periodic kernels. Frequencies are expressed in radians per
input unit; the period parameter in `periodic` is expressed in input units. -/
namespace AxiomGP.Kernels
open Linear BigOperators

noncomputable def circleFeatures (w : ℝ) (x : ℝ) : Vec ℝ 2 := ![Real.cos (w*x), Real.sin (w*x)]

noncomputable def cosineKernel (w : ℝ) : Kernel ℝ ℝ := fun x y => Real.cos (w*(x-y))

theorem cosine_valid (w : ℝ) : Valid (cosineKernel w) := by
  have h := feature_valid (circleFeatures w)
  have he : feature (circleFeatures w) = cosineKernel w := by
    funext x y
    simp [feature, dot, circleFeatures, cosineKernel, Fin.sum_univ_two, mul_sub, Real.cos_sub]
  rwa [he] at h

/-- RBF on a circular embedding. This formulation proves validity without
requiring a separate trigonometric positive-definiteness theorem. -/
noncomputable def periodic (p : StationaryParameters) (period : ℝ) : Kernel ℝ ℝ :=
  pullback (circleFeatures (2*Real.pi/period)) (rbfCoordinates p)

theorem periodic_valid (p : StationaryParameters) (period : ℝ) : Valid (periodic p period) :=
  pullback_valid _ _ (rbfCoordinates_valid p)

theorem periodic_closed_form (p : StationaryParameters) (period x y : ℝ) :
    periodic p period x y = p.variance * Real.exp (-(2 * (Real.sin (Real.pi*(x-y)/period))^2) / p.lengthScale^2) := by
  let w := 2*Real.pi/period
  have h : dot (vsub (circleFeatures w x) (circleFeatures w y)) (vsub (circleFeatures w x) (circleFeatures w y)) =
      4 * (Real.sin (Real.pi*(x-y)/period))^2 := by
    have he : w*x-w*y = 2*(Real.pi*(x-y)/period) := by dsimp [w]; ring
    have hcos := Real.cos_sub (w*x) (w*y)
    have hdouble := Real.cos_two_mul (Real.pi*(x-y)/period)
    rw [← he] at hdouble
    simp only [dot, vsub, circleFeatures, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    nlinarith [Real.sin_sq_add_cos_sq (w*x), Real.sin_sq_add_cos_sq (w*y),
      Real.sin_sq_add_cos_sq (Real.pi*(x-y)/period)]
  unfold periodic pullback rbfCoordinates
  change p.variance * Real.exp (-(dot (vsub (circleFeatures w x) (circleFeatures w y))
    (vsub (circleFeatures w x) (circleFeatures w y))) / (2 * p.lengthScale^2)) = _
  rw [h]
  congr 2
  ring

/-- One spectral mixture component. Weighted sums are covered by `sum_valid`
and `series_valid`; this is the ideal kernel, not frequency fitting. -/
noncomputable def spectralComponent (p : StationaryParameters) (w : ℝ) : Kernel ℝ ℝ :=
  product (squaredExponential p) (cosineKernel w)

theorem spectralComponent_valid (p : StationaryParameters) (w : ℝ) : Valid (spectralComponent p w) :=
  product_valid _ _ (squaredExponential_valid p) (cosine_valid w)

end AxiomGP.Kernels
