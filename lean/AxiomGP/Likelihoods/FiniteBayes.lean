import AxiomGP.Processes.HMM
import AxiomGP.Likelihoods.LocalGaussian
import AxiomGP.Foundations.Inverse
import AxiomGP.Foundations.Factorization
import Mathlib.Tactic.FieldSimp

/-! Round 012: discrete Bayes, likelihood validation and local Laplace moments.
Finite evidence is exact rational. Laplace is a local quadratic approximation;
not a posterior convergence or normalization guarantee. -/
namespace AxiomGP.Likelihoods.FiniteBayes
open Linear BigOperators
variable {n : Nat}

def bernoulli (p : ℚ) (y : Bool) : Option ℚ :=
  if 0 ≤ p ∧ p ≤ 1 then some (if y then p else 1-p) else none

theorem bernoulli_nonnegative (p v : ℚ) (y : Bool) (h : bernoulli p y = some v) : 0 ≤ v ∧ v ≤ 1 := by
  unfold bernoulli at h
  split at h
  next hp =>
    injection h with hv
    subst v
    cases y <;> simp <;> constructor <;> linarith [hp.1,hp.2]
  next _ => contradiction

def evidence (prior likelihood : QVec n) : ℚ := dot prior likelihood

def update (prior likelihood : QVec n) : Option (QVec n) :=
  if (∀ i, 0 ≤ prior i) ∧ (∀ i, 0 ≤ likelihood i) ∧ (∑ i, prior i) = 1 then
    Processes.HMM.normalize (fun i => prior i * likelihood i)
  else none

theorem update_simplex (prior likelihood p : QVec n) (h : update prior likelihood = some p) :
    (∑ i, p i) = 1 ∧ ∀ i, 0 ≤ p i := by
  unfold update at h
  split at h
  next _ => exact Processes.HMM.normalize_mass _ _ h
  next _ => contradiction

theorem update_balance (prior likelihood p : QVec n) (h : update prior likelihood = some p) (i : Fin n) :
    evidence prior likelihood * p i = prior i * likelihood i := by
  unfold update at h
  split at h
  next _ =>
    unfold Processes.HMM.normalize at h
    dsimp only at h
    split at h
    next hs =>
      injection h with hp; subst p
      unfold evidence dot
      field_simp [ne_of_gt hs.1]
    next _ => contradiction
  next _ => contradiction

/-- Local covariance and Newton mean from a checked inverse Hessian. -/
def laplace (q : LocalQuadratic n) : Option (Moments ℚ n) := do
  let _ ← ldl q.negativeHessian
  let p ← checkedInverse q.negativeHessian
  pure ⟨vadd q.center (mv p q.score),p⟩

theorem laplace_covariance (q : LocalQuadratic n) (z : Moments ℚ n)
    (h : laplace q = some z) : IsPSD z.covariance := by
  unfold laplace at h
  cases hl : ldl q.negativeHessian with
  | none => simp [hl] at h
  | some l =>
    simp only [hl] at h
    change (do
      let p ← checkedInverse q.negativeHessian
      pure ⟨vadd q.center (mv p q.score),p⟩) = some z at h
    cases hp : checkedInverse q.negativeHessian with
    | none => simp [hp] at h
    | some p =>
      simp only [hp] at h
      injection h with hz; subst z
      exact checkedInverse_psd _ _ (ldl_psd _ _ hl) hp

end AxiomGP.Likelihoods.FiniteBayes
