import AxiomGP.Foundations.Algebra
import AxiomGP.Foundations.Solve

/-! Finite exact Euclidean identities used by rank-deficient least squares,
Krylov references and variational objective certificates. -/
namespace AxiomGP.Linear
open BigOperators
variable {n m : Nat}

theorem dot_scale_right (a b : QVec n) (c : ℚ) : dot a (vscale c b) = c * dot a b := by
  simp only [dot, vscale, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _; ring

theorem dot_scale_left (a b : QVec n) (c : ℚ) : dot (vscale c a) b = c * dot a b := by
  rw [dot_comm, dot_scale_right, dot_comm b a]

theorem mv_scale (a : QMat m n) (c : ℚ) (x : QVec n) :
    mv a (vscale c x) = vscale c (mv a x) := by
  funext i; exact dot_scale_right (a i) x c

theorem norm2_nonnegative (x : QVec n) : 0 ≤ dot x x :=
  Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)

theorem norm2_zero (x : QVec n) (h : dot x x = 0) : x = vzero := by
  funext i
  have hz : x i * x i ≤ dot x x := by
    exact Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
  change x i = 0
  rw [h] at hz
  nlinarith [mul_self_nonneg (x i)]

theorem norm2_positive (x : QVec n) (h : x ≠ vzero) : 0 < dot x x := by
  exact lt_of_le_of_ne (norm2_nonnegative x) (fun hz => h (norm2_zero x hz.symm))

theorem dot_zero_right (x : QVec n) : dot x vzero = 0 := by simp [dot,vzero]

theorem dot_zero_left (x : QVec n) : dot vzero x = 0 := by simp [dot,vzero]

theorem add_difference (x y : QVec n) : vadd x (vsub y x) = y := by
  funext i; simp [vadd,vsub]

theorem quadratic_shift (a : QMat n n) (ha : IsSymmetric a) (b x e : QVec n) :
    quadratic a (vadd x e) - 2*dot b (vadd x e) =
      quadratic a x - 2*dot b x + quadratic a e - 2*dot (vsub b (mv a x)) e := by
  rw [quadratic_add ha, dot_add, dot_sub_left, dot_mv_symmetric ha x e, dot_comm e (mv a x)]
  ring

theorem squaredNorm_shift (x e : QVec n) :
    dot (vadd x e) (vadd x e) = dot x x + 2*dot x e + dot e e := by
  rw [dot_add_left, dot_add, dot_add, dot_comm e x]; ring

theorem norm2_cauchy (x y : QVec n) : dot x y ^ 2 ≤ dot x x * dot y y := by
  by_cases hy : y = vzero
  · subst y; simp [dot_zero_right]
  · have hp := norm2_positive y hy
    have h := norm2_nonnegative (vsub (vscale (dot y y) x) (vscale (dot x y) y))
    simp only [dot_sub_left,dot_sub_right,dot_scale_left,dot_scale_right] at h
    rw [dot_comm y x] at h
    have h' : 0 ≤ dot y y * (dot x x * dot y y - dot x y ^ 2) := by nlinarith only [h]
    exact le_of_sub_nonneg (nonneg_of_mul_nonneg_right h' hp)

end AxiomGP.Linear
