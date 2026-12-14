import AxiomGP.StateSpace.Nonlinear
import AxiomGP.Foundations.FiniteGaussian
import AxiomGP.Foundations.Algebra
import Mathlib.Tactic.FieldSimp

/-! Symmetric, nonnegative-weight sigma-point rule from a weighted covariance
factor. A rational reference avoids square roots; this is a moment-matching
rule, not an assertion of higher-order Gaussian cubature accuracy. -/
namespace AxiomGP.StateSpace.Nonlinear
open Linear BigOperators

def pairWeight {n r : Nat} (f : FiniteGaussian.Factor ℚ n r) (s : ℚ) (j : Fin r) : ℚ :=
  f.variance j / (2*s^2)

def centerWeight {n r : Nat} (f : FiniteGaussian.Factor ℚ n r) (s : ℚ) : ℚ :=
  1 - 2 * ∑ j, pairWeight f s j

def sigmaWeights {n r : Nat} (f : FiniteGaussian.Factor ℚ n r) (s : ℚ) : QVec (r+r+1) :=
  Fin.cases (centerWeight f s) (Fin.addCases (pairWeight f s) (pairWeight f s))

def sigmaCoordinates {n r : Nat} (f : FiniteGaussian.Factor ℚ n r) (s : ℚ) : QMat n (r+r+1) :=
  fun i => Fin.cases (f.mean i) (Fin.addCases
    (fun j => f.mean i + s*f.loading i j) (fun j => f.mean i - s*f.loading i j))

def symmetricSigma {n r : Nat} (f : FiniteGaussian.Factor ℚ n r) (s : ℚ) : WeightedPoints n (r+r+1) :=
  ⟨sigmaCoordinates f s, sigmaWeights f s, sigmaWeights f s⟩

theorem sigmaWeights_sum {n r : Nat} (f : FiniteGaussian.Factor ℚ n r) (s : ℚ) :
    ∑ i, sigmaWeights f s i = 1 := by
  simp only [sigmaWeights, centerWeight, Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ,
    Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right]
  ring

theorem sigma_mean {n r : Nat} (f : FiniteGaussian.Factor ℚ n r) (s : ℚ) :
    mean (symmetricSigma f s) = f.mean := by
  funext i
  simp only [mean, symmetricSigma, mv, dot, sigmaWeights, sigmaCoordinates, Fin.sum_univ_succ,
    Fin.cases_zero, Fin.cases_succ, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right]
  rw [← Finset.sum_add_distrib]
  have he : (∑ j, ((f.mean i + s * f.loading i j) * pairWeight f s j +
      (f.mean i - s * f.loading i j) * pairWeight f s j)) =
      2 * f.mean i * ∑ j, pairWeight f s j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he]
  unfold centerWeight
  ring

theorem sigma_covariance {n r : Nat} (f : FiniteGaussian.Factor ℚ n r) (s : ℚ) (hs : s ≠ 0) :
    covariance (symmetricSigma f s) = f.moments.covariance := by
  funext i j
  simp only [covariance, symmetricSigma]
  change mm (mm (centered (symmetricSigma f s)) (diag (sigmaWeights f s)))
      (transpose (centered (symmetricSigma f s))) i j = _
  simp only [mm, transpose] at ⊢
  -- collapse the diagonal of the target factor and of the sigma weights
  have hleft : (∑ t, (∑ t_1, centered (symmetricSigma f s) i t_1 * diag (sigmaWeights f s) t_1 t) *
      centered (symmetricSigma f s) j t) =
      ∑ t, centered (symmetricSigma f s) i t * sigmaWeights f s t * centered (symmetricSigma f s) j t := by
    apply Finset.sum_congr rfl
    intro t _
    simp [diag, mul_ite]
  change (∑ t, (∑ t_1, centered (symmetricSigma f s) i t_1 * diag (sigmaWeights f s) t_1 t) *
      centered (symmetricSigma f s) j t) = _
  rw [hleft]
  simp only [centered, sigma_mean]
  simp only [symmetricSigma, sigmaCoordinates, sigmaWeights, Fin.sum_univ_succ,
    Fin.cases_zero, Fin.cases_succ, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right,
    sub_self, zero_mul, zero_add]
  rw [← Finset.sum_add_distrib]
  simp only [FiniteGaussian.Factor.moments, mm, transpose]
  apply Finset.sum_congr rfl
  intro t _
  simp only [diag, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  unfold pairWeight
  field_simp
  ring

/-- Checked, moment-matching sigma rule. The scale may be chosen by the caller;
we reject negative weights and a zero scale rather than clipping. -/
def checkedSigma {n r : Nat} (f : FiniteGaussian.Factor ℚ n r) (s : ℚ) :
    Option (WeightedPoints n (r+r+1)) :=
  if s ≠ 0 ∧ ∀ j, 0 ≤ sigmaWeights f s j then some (symmetricSigma f s) else none

theorem checkedSigma_sound {n r : Nat} (f : FiniteGaussian.Factor ℚ n r) (s : ℚ)
    (z : WeightedPoints n (r+r+1)) (h : checkedSigma f s = some z) :
    mean z = f.mean ∧ covariance z = f.moments.covariance ∧
      (∀ j, 0 ≤ z.covarianceWeights j) ∧ IsPSD (covariance z) := by
  unfold checkedSigma at h
  split at h
  next hs =>
    injection h with hz
    subst z
    exact ⟨sigma_mean f s, sigma_covariance f s hs.1, hs.2, covariance_psd _ hs.2⟩
  next _ => contradiction

/-- Propagate every sigma point through a nonlinear map, preserving the
weights. Its covariance is PSD under nonnegative covariance weights. -/
def mapPoints {n m p : Nat} (z : WeightedPoints n p) (h : QVec n → QVec m) : WeightedPoints m p :=
  ⟨fun i j => h (fun k => z.points k j) i, z.meanWeights, z.covarianceWeights⟩

theorem mapPoints_psd {n m p : Nat} (z : WeightedPoints n p) (h : QVec n → QVec m)
    (hw : ∀ j, 0 ≤ z.covarianceWeights j) : IsPSD (covariance (mapPoints z h)) := covariance_psd _ hw

end AxiomGP.StateSpace.Nonlinear
