import AxiomGP.StateSpace.Linear
import Mathlib.Tactic.FinCases

/-! Integrated Wiener dynamics with rational time increments and diffusion intensity.
The continuous SDE interpretation is a separate probability-theoretic obligation. -/
namespace AxiomGP.Splines
open Linear StateSpace

def iwp1 (h q : ℚ) : Transition ℚ 1 := ⟨eye, vzero, fun _ _ => q * h⟩
def iwp2Matrix (h : ℚ) : Mat ℚ 2 2 := fun i j =>
  if i = j then 1 else if i.val = 0 then h else 0

def iwp2Cov (h q : ℚ) : Mat ℚ 2 2 := fun i j =>
  q * (if i.val = 0 ∧ j.val = 0 then h^3 / 3 else if i.val = 1 ∧ j.val = 1 then h else h^2 / 2)

def iwp2 (h q : ℚ) : Transition ℚ 2 := ⟨iwp2Matrix h, vzero, iwp2Cov h q⟩

theorem iwp2_transition_comp (h k : ℚ) : mm (iwp2Matrix k) (iwp2Matrix h) = iwp2Matrix (h + k) := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [mm, iwp2Matrix, Fin.sum_univ_succ]

theorem iwp2_cov_symm (h q : ℚ) : IsSymmetric (iwp2Cov h q) := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [iwp2Cov]

theorem iwp2_cov_comp (h k q : ℚ) :
    madd (mm (mm (iwp2Matrix k) (iwp2Cov h q)) (transpose (iwp2Matrix k))) (iwp2Cov k q) =
      iwp2Cov (h + k) q := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [madd, mm, transpose, iwp2Cov, iwp2Matrix, Fin.sum_univ_succ] <;> ring

theorem iwp2_cov_psd (h q : ℚ) (hh : 0 ≤ h) (hq : 0 ≤ q) : IsPSD (iwp2Cov h q) := by
  refine ⟨iwp2_cov_symm h q, ?_⟩
  intro x
  have he : quadratic (iwp2Cov h q) x =
      q * h * ((x 1 + h * x 0 / 2)^2 + (h * x 0)^2 / 12) := by
    simp [quadratic, mv, dot, iwp2Cov, Fin.sum_univ_succ]
    ring
  rw [he]
  exact mul_nonneg (mul_nonneg hq hh) (add_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) (by norm_num)))

end AxiomGP.Splines
