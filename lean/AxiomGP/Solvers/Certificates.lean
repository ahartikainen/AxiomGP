import AxiomGP.Foundations.Euclidean
import AxiomGP.Solvers.Preconditioned

/-! Residual-based rational certificates and exact line minimization. A
coercivity constant is a mathematical assumption, not inferred from a solver's
reported residual. The bound is valid for any approximate solution. -/
namespace AxiomGP.Solvers
open Linear
variable {n : Nat}

def energy (a : QMat n n) (b x : QVec n) : ℚ := quadratic a x - 2*dot b x

def residual (a : QMat n n) (b x : QVec n) : QVec n := vsub b (mv a x)

def Coercive (a : QMat n n) (mu : ℚ) : Prop :=
  0 < mu ∧ IsSymmetric a ∧ ∀ x, mu * dot x x ≤ quadratic a x

theorem solution_energy_gap (a : QMat n n) (b x y : QVec n) (ha : IsSymmetric a)
    (hx : mv a x = b) : energy a b y - energy a b x = quadratic a (vsub y x) := by
  have hy : y = vadd x (vsub y x) := (add_difference x y).symm
  unfold energy
  conv_lhs => rw [hy]
  rw [quadratic_shift a ha b x (vsub y x),hx,vsub_self,dot_zero_left]
  ring

theorem coercive_unique (a : QMat n n) (mu : ℚ) (b x y : QVec n)
    (ha : Coercive a mu) (hx : mv a x = b) (hy : mv a y = b) : x = y := by
  have hr : mv a (vsub x y) = vzero := by rw [mv_sub,hx,hy,vsub_self]
  have he := ha.2.2 (vsub x y)
  unfold quadratic at he
  rw [hr,dot_zero_right] at he
  have hz : dot (vsub x y) (vsub x y) = 0 := by
    have hle := nonpos_of_mul_nonpos_right he ha.1
    exact le_antisymm hle (norm2_nonnegative _)
  have hh := norm2_zero _ hz
  funext i
  have hi := congrFun hh i
  simpa [vsub,vzero,sub_eq_zero] using hi

theorem residual_error_squared (a : QMat n n) (mu : ℚ) (b x y : QVec n)
    (ha : Coercive a mu) (hy : mv a y = b) :
    mu^2 * dot (vsub y x) (vsub y x) ≤ dot (residual a b x) (residual a b x) := by
  let e := vsub y x
  let r := residual a b x
  have he : mv a e = r := by simp [e,r,residual,mv_sub,hy]
  change mu^2 * dot e e ≤ dot r r
  by_cases hz : e = vzero
  · simp [hz,dot_zero_left,norm2_nonnegative]
  · have hp := norm2_positive e hz
    have hc := ha.2.2 e
    unfold quadratic at hc
    rw [he] at hc
    have hmu : 0 ≤ mu * dot e e := mul_nonneg ha.1.le hp.le
    have hsq : (mu*dot e e)^2 ≤ dot e r ^ 2 := by
      exact (sq_le_sq₀ hmu (hmu.trans hc)).2 hc
    have hcs := norm2_cauchy e r
    have ht : (mu^2 * dot e e)*dot e e ≤ dot r r * dot e e := by nlinarith only [hsq,hcs]
    exact le_of_mul_le_mul_right ht hp

/-- The returned step minimizes the exact quadratic energy on its line. -/
def lineStep (a : QMat n n) (b x p : QVec n) : Option (QVec n) :=
  let curvature := quadratic a p
  if 0 < curvature then some (vadd x (vscale (dot (residual a b x) p / curvature) p)) else none

theorem line_energy (a : QMat n n) (b x p : QVec n) (t : ℚ) (ha : IsSymmetric a) :
    energy a b (vadd x (vscale t p)) = energy a b x + t^2*quadratic a p - 2*t*dot (residual a b x) p := by
  unfold energy residual
  rw [quadratic_shift a ha, dot_scale_right]
  simp only [quadratic,mv_scale,dot_scale_left,dot_scale_right]
  ring

theorem lineStep_optimal (a : QMat n n) (b x p z : QVec n) (ha : IsSymmetric a)
    (h : lineStep a b x p = some z) (t : ℚ) : energy a b z ≤ energy a b (vadd x (vscale t p)) := by
  unfold lineStep at h
  dsimp only at h
  split at h
  next hc =>
    injection h with hz; subst z
    rw [line_energy a b x p _ ha,line_energy a b x p t ha]
    let c := quadratic a p
    let r := dot (residual a b x) p
    change 0 < c at hc
    change energy a b x + (r/c)^2*c - 2*(r/c)*r ≤ energy a b x + t^2*c - 2*t*r
    have he : t^2*c - 2*t*r - ((r/c)^2*c - 2*(r/c)*r) = c*(t-r/c)^2 := by
      field_simp [ne_of_gt hc]; ring
    have hn := mul_nonneg hc.le (sq_nonneg (t-r/c))
    linarith
  next _ => contradiction

theorem lineStep_descent (a : QMat n n) (b x p z : QVec n) (ha : IsSymmetric a)
    (h : lineStep a b x p = some z) : energy a b z ≤ energy a b x := by
  have ho := lineStep_optimal a b x p z ha h 0
  have he : vadd x (vscale 0 p) = x := by funext i; simp [vadd,vscale]
  rwa [he] at ho

def boundedResidual (a : QMat n n) (b x : QVec n) (tol2 : ℚ) : Option (QVec n) :=
  if dot (residual a b x) (residual a b x) ≤ tol2 then some x else none

theorem boundedResidual_error (a : QMat n n) (mu tol2 : ℚ) (b x z exact : QVec n)
    (ha : Coercive a mu) (he : mv a exact = b) (h : boundedResidual a b x tol2 = some z) :
    mu^2 * dot (vsub exact z) (vsub exact z) ≤ tol2 := by
  unfold boundedResidual at h
  split at h
  next hr => injection h with hz; subst z; exact (residual_error_squared a mu b x exact ha he).trans hr
  next _ => contradiction

end AxiomGP.Solvers
