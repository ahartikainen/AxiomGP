import AxiomGP.Kernels.Mixture
import AxiomGP.Kernels.Parametric

/-! Link the executable rational reference to the ideal real kernel.
Integer shapes have exact arithmetic; arbitrary real shapes do not. -/
namespace AxiomGP.Kernels
open Linear BigOperators

theorem checkedRationalQuadratic_sound {d : Nat} (shape : Nat) (rate : ℚ) (x y : Vec ℚ d) (v : ℚ)
    (h : checkedRationalQuadratic shape rate x y = some v) :
    (v : ℝ) = rationalQuadratic (shape : ℝ) (rate : ℝ) (fun i => (x i : ℝ)) (fun i => (y i : ℝ)) := by
  obtain ⟨hs,hr⟩ := checkedRationalQuadratic_parameters shape rate x y v h
  simp [checkedRationalQuadratic,hs,hr] at h
  rw [← h]
  have hr' : 0 ≤ (rate : ℝ) := by exact_mod_cast hr
  have hd := distanceSquared_nonneg (fun i => (x i : ℝ)) (fun i => (y i : ℝ))
  have hp : 0 ≤ 1 + (rate : ℝ) * distanceSquared (fun i => (x i : ℝ)) (fun i => (y i : ℝ)) := by
    linarith [mul_nonneg hr' hd]
  unfold rationalQuadratic
  rw [Real.rpow_neg hp, Real.rpow_natCast]
  simp only [distanceSquared, dot, vsub]
  push_cast
  rfl

end AxiomGP.Kernels
