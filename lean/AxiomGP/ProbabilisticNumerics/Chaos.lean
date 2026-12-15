import AxiomGP.Foundations.Algebra
import AxiomGP.Foundations.Solve

/-! Polynomial-chaos finite quadrature reference. Orthogonality is checked
against supplied nodes and weights, rather than assumed for a truncated rule. -/
namespace AxiomGP.ProbabilisticNumerics.Chaos
open Linear BigOperators
variable {n p : Nat}

def expansion (basis : QMat n p) (coef : QVec p) : QVec n := mv basis coef

def gram (basis : QMat n p) (weights : QVec n) : QMat p p := mm (mm (transpose basis) (diag weights)) basis

def coefficients (basis : QMat n p) (weights values : QVec n) : QVec p :=
  mv (transpose basis) (mv (diag weights) values)

theorem gram_psd (basis : QMat n p) (weights : QVec n) (hw : ∀ i, 0 ≤ weights i) : IsPSD (gram basis weights) := by
  simpa only [gram,transpose_transpose] using congruence_psd (diag_psd weights hw) (transpose basis)

theorem coefficients_exact (basis : QMat n p) (weights : QVec n) (coef : QVec p)
    (h : gram basis weights = eye) : coefficients basis weights (expansion basis coef) = coef := by
  unfold coefficients expansion
  rw [← mv_mm,← mv_mm,← gram,h]
  funext i; simp [mv,dot,eye,diag,ite_mul]

def secondMoment (weights values : QVec n) : ℚ := quadratic (diag weights) values

theorem expansion_secondMoment (basis : QMat n p) (weights : QVec n) (coef : QVec p) :
    secondMoment weights (expansion basis coef) = quadratic (gram basis weights) coef := by
  unfold secondMoment expansion gram quadratic
  rw [mv_mm,mv_mm,dot_mv_transpose]
  rw [← transpose_transpose basis,dot_mv_transpose,transpose_transpose]
  simp only [transpose_of_symmetric (diag_symmetric weights),transpose_transpose]
  exact dot_comm _ _

theorem orthonormal_energy (basis : QMat n p) (weights : QVec n) (coef : QVec p)
    (h : gram basis weights = eye) : secondMoment weights (expansion basis coef) = dot coef coef := by
  rw [expansion_secondMoment,h,quadratic]
  have he : mv eye coef = coef := by funext i; simp [mv,dot,eye,diag,ite_mul]
  rw [he]

def project (basis : QMat n p) (weights values : QVec n) : Option (QVec p) :=
  if (∀ i, 0 ≤ weights i) ∧ (∑ i, weights i)=1 ∧ (∀ i j, gram basis weights i j = eye i j) then
    some (coefficients basis weights values) else none

theorem project_sound (basis : QMat n p) (weights values : QVec n) (coef : QVec p)
    (h : project basis weights values = some coef) : gram basis weights = eye ∧ coef = coefficients basis weights values := by
  unfold project at h
  split at h
  next hv => injection h with he; subst coef; exact ⟨funext (fun i => funext (hv.2.2 i)),rfl⟩
  next _ => contradiction
end AxiomGP.ProbabilisticNumerics.Chaos
