import AxiomGP.Splines.IntegratedWiener
import Mathlib.Tactic.FinCases

/-! Cubic Hermite segments and the exact IWP3 moment transition. Endpoint slopes
are in physical coordinate units; t is the normalized position within a segment. -/
namespace AxiomGP.Splines
open Linear StateSpace

def hermite (h a b da db t : ℚ) : ℚ :=
  (2*t^3-3*t^2+1)*a + (t^3-2*t^2+t)*h*da + (-2*t^3+3*t^2)*b + (t^3-t^2)*h*db

def hermiteDt (h a b da db t : ℚ) : ℚ :=
  (6*t^2-6*t)*a + (3*t^2-4*t+1)*h*da + (-6*t^2+6*t)*b + (3*t^2-2*t)*h*db

theorem hermite_left (h a b da db : ℚ) : hermite h a b da db 0 = a := by norm_num [hermite]
theorem hermite_right (h a b da db : ℚ) : hermite h a b da db 1 = b := by norm_num [hermite]
theorem hermite_slope_left (h a b da db : ℚ) : hermiteDt h a b da db 0 = h*da := by norm_num [hermiteDt]
theorem hermite_slope_right (h a b da db : ℚ) : hermiteDt h a b da db 1 = h*db := by norm_num [hermiteDt]

def iwp3Matrix (h : ℚ) : QMat 3 3 := fun i j =>
  if i=j then 1 else if j.val=i.val+1 then h else if i.val=0 ∧ j.val=2 then h^2/2 else 0

def iwp3Cov (h q : ℚ) : QMat 3 3 := fun i j =>
  q * (if i.val=0 then (if j.val=0 then h^5/20 else if j.val=1 then h^4/8 else h^3/6)
  else if i.val=1 then (if j.val=0 then h^4/8 else if j.val=1 then h^3/3 else h^2/2)
  else (if j.val=0 then h^3/6 else if j.val=1 then h^2/2 else h))

def iwp3 (h q : ℚ) : Transition ℚ 3 := ⟨iwp3Matrix h,vzero,iwp3Cov h q⟩

theorem iwp3_matrix_comp (h k : ℚ) : mm (iwp3Matrix k) (iwp3Matrix h) = iwp3Matrix (h+k) := by
  funext i j
  fin_cases i <;> fin_cases j <;> norm_num [mm, iwp3Matrix, Fin.sum_univ_succ] <;> ring

theorem iwp3_cov_symm (h q : ℚ) : IsSymmetric (iwp3Cov h q) := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [iwp3Cov]

theorem iwp3_cov_comp (h k q : ℚ) :
    madd (mm (mm (iwp3Matrix k) (iwp3Cov h q)) (transpose (iwp3Matrix k))) (iwp3Cov k q) = iwp3Cov (h+k) q := by
  funext i j
  fin_cases i <;> fin_cases j <;> norm_num [madd,mm,transpose,iwp3Matrix,iwp3Cov,Fin.sum_univ_succ] <;> ring

theorem iwp3_cov_psd (h q : ℚ) (hh : 0 ≤ h) (hq : 0 ≤ q) : IsPSD (iwp3Cov h q) := by
  refine ⟨iwp3_cov_symm h q, fun x => ?_⟩
  have he : quadratic (iwp3Cov h q) x = q*h*((x 2+h*x 1/2+h^2*x 0/6)^2 +
      (h*x 1+h^2*x 0/2)^2/12 + (h^2*x 0)^2/720) := by
    simp [quadratic,mv,dot,iwp3Cov,Fin.sum_univ_succ]
    ring
  rw [he]
  exact mul_nonneg (mul_nonneg hq hh) (add_nonneg (add_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) (by norm_num))) (div_nonneg (sq_nonneg _) (by norm_num)))

end AxiomGP.Splines
