import AxiomGP.Kernels.Core
import AxiomGP.Foundations.Algebra

/-! Conditional negative definiteness of semivariograms from covariance. -/
namespace AxiomGP.Kernels
open Linear BigOperators

theorem quadratic_outer {R : Type} [CommSemiring R] {n : Nat} (a b w : Vec R n) :
    quadratic (outer a b) w = dot w a * dot b w := by
  have h : mv (outer a b) w = fun i => a i * dot b w := by
    funext i
    simp only [mv, dot, outer, Finset.mul_sum, mul_assoc]
  rw [quadratic, h]
  simp only [dot, Finset.sum_mul, mul_assoc]

theorem quadratic_sub_matrix {R : Type} [CommRing R] {n : Nat} (a b : Mat R n n) (w : Vec R n) :
    quadratic (msub a b) w = quadratic a w - quadratic b w := by
  have h : mv (msub a b) w = vsub (mv a w) (mv b w) := by
    funext i
    exact dot_sub_left (a i) (b i) w
  simp only [quadratic, h, dot_sub_right]

/-- Every stationary or nonstationary covariance gives a conditionally negative
semivariogram on zero-sum contrasts, without a Gaussianity assumption. -/
theorem semivariogram_cnd {X R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {n : Nat} (k : Kernel X R) (xs : Vec X n) (hk : IsPSD (gram k xs))
    (w : Vec R n) (hz : ∑ i, w i = 0) :
    quadratic (gram (semivariogram k) xs) w ≤ 0 := by
  let d : Vec R n := fun i => k (xs i) (xs i)
  let ones : Vec R n := fun _ => 1
  have hs : gram (semivariogram k) xs =
      mscale (1 / 2) (msub (madd (outer d ones) (outer ones d)) (mscale 2 (gram k xs))) := by
    funext i j
    have he := hk.1 i j
    change k (xs i) (xs j) = k (xs j) (xs i) at he
    simp [gram, semivariogram, mscale, msub, madd, outer, d, ones, ← he]
    ring
  have h1 : dot w ones = 0 := by simpa [dot, ones] using hz
  have h2 : dot ones w = 0 := by rw [dot_comm, h1]
  rw [hs, quadratic_scale, quadratic_sub_matrix, quadratic_add_matrix,
    quadratic_outer, quadratic_outer, h1, h2, quadratic_scale]
  have hp := hk.2 w
  linarith

end AxiomGP.Kernels
