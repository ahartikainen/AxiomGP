import AxiomGP.Kernels.Core
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Exact real specifications of selected continuous kernels. No executable rational
approximation or positive-definiteness theorem is asserted for these definitions. -/
namespace AxiomGP.Kernels

structure StationaryParameters where
  variance : ℝ
  lengthScale : ℝ
  variance_nonnegative : 0 ≤ variance
  lengthScale_positive : 0 < lengthScale

noncomputable def squaredExponential (p : StationaryParameters) : Kernel ℝ ℝ :=
  fun x y => p.variance * Real.exp (-(x - y)^2 / (2 * p.lengthScale^2))

noncomputable def exponential (p : StationaryParameters) : Kernel ℝ ℝ :=
  fun x y => p.variance * Real.exp (-|x - y| / p.lengthScale)

noncomputable def matern32 (p : StationaryParameters) : Kernel ℝ ℝ := fun x y =>
  let d := Real.sqrt 3 * |x - y| / p.lengthScale
  p.variance * (1 + d) * Real.exp (-d)

noncomputable def matern52 (p : StationaryParameters) : Kernel ℝ ℝ := fun x y =>
  let d := Real.sqrt 5 * |x - y| / p.lengthScale
  p.variance * (1 + d + d^2 / 3) * Real.exp (-d)

theorem squaredExponential_diagonal (p : StationaryParameters) (x : ℝ) :
    squaredExponential p x x = p.variance := by simp [squaredExponential]

theorem exponential_diagonal (p : StationaryParameters) (x : ℝ) :
    exponential p x x = p.variance := by simp [exponential]

theorem matern32_diagonal (p : StationaryParameters) (x : ℝ) :
    matern32 p x x = p.variance := by simp [matern32]

theorem matern52_diagonal (p : StationaryParameters) (x : ℝ) :
    matern52 p x x = p.variance := by simp [matern52]

theorem squaredExponential_symm (p : StationaryParameters) (x y : ℝ) :
    squaredExponential p x y = squaredExponential p y x := by
  unfold squaredExponential
  congr 2
  ring

end AxiomGP.Kernels
