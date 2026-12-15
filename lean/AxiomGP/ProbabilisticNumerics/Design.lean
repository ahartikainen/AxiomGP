import AxiomGP.Foundations.ConditioningIdentities
import AxiomGP.Foundations.Algebra

/-! Round 012: finite Bayesian design and multilevel estimators. Scalar sensor
variance reduction is exact in moment space. This is not a continuous
quadrature or a stochastic convergence theorem. -/
namespace AxiomGP.ProbabilisticNumerics.Design
open Linear BigOperators
variable {n : Nat}

/-- Reduction in a target's marginal variance from a scalar observation. -/
def reduction (cross innovationVariance : ℚ) : Option ℚ :=
  if 0 < innovationVariance then some (cross^2/innovationVariance) else none

theorem reduction_nonnegative (cross s r : ℚ) (h : reduction cross s = some r) : 0 ≤ r := by
  unfold reduction at h
  split at h
  next hs => injection h with hr; subst r; exact div_nonneg (sq_nonneg _) hs.le
  next _ => contradiction

def updatedVariance (variance cross s : ℚ) : Option ℚ := do
  let r ← reduction cross s
  if r ≤ variance then some (variance-r) else none

theorem updatedVariance_bounds (variance cross s v : ℚ) (h : updatedVariance variance cross s = some v) :
    0 ≤ v ∧ v ≤ variance := by
  unfold updatedVariance at h
  cases hr : reduction cross s with
  | none => simp [hr] at h
  | some r =>
    simp only [hr] at h
    change (if r ≤ variance then some (variance-r) else none) = some v at h
    split at h
    next hv =>
      injection h with he; subst v
      exact ⟨sub_nonneg.mpr hv, sub_le_self _ (reduction_nonnegative _ _ _ hr)⟩
    next _ => contradiction

def average (samples : QVec n) : Option ℚ := if 0 < n then some ((∑ i, samples i)/(n : ℚ)) else none

theorem average_nonnegative (samples : QVec n) (v : ℚ) (hs : ∀ i, 0 ≤ samples i)
    (h : average samples = some v) : 0 ≤ v := by
  unfold average at h
  split at h
  next hn =>
    injection h with hv; subst v
    exact div_nonneg (Finset.sum_nonneg (fun i _ => hs i)) (by positivity)
  next _ => contradiction

/-- Coupled two-level estimator. The proof is pathwise; a sampling-law proof
is needed before claiming MLMC unbiasedness or variance reduction. -/
def correction (coarse fine : QVec n) : QVec n := vsub fine coarse

theorem correction_telescopes (coarse fine : QVec n) :
    (∑ i, coarse i) + (∑ i, correction coarse fine i) = ∑ i, fine i := by
  simp [correction, vsub, Finset.sum_sub_distrib]

end AxiomGP.ProbabilisticNumerics.Design
