import AxiomGP.Foundations.FiniteGaussian
import AxiomGP.Foundations.MatrixBridge
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! Bridge to the pinned Mathlib Gaussian measure. The executable reference is
finite Gaussian parameters, not exact sampling of arbitrary real random values. -/
namespace AxiomGP.GaussianLaw
open Linear MeasureTheory ProbabilityTheory Matrix

noncomputable def measure {n : Nat} (s : GaussianSpec n) : Measure (EuclideanSpace ℝ (Fin n)) :=
  multivariateGaussian (WithLp.toLp 2 s.moments.mean) (Matrix.of s.moments.covariance)

theorem gaussian {n : Nat} (s : GaussianSpec n) : IsGaussian (measure s) := by
  exact isGaussian_multivariateGaussian

theorem probability {n : Nat} (s : GaussianSpec n) : IsProbabilityMeasure (measure s) := by
  let : IsGaussian (measure s) := gaussian s
  infer_instance

theorem law_mean {n : Nat} (s : GaussianSpec n) : ∫ x, x ∂(measure s) = WithLp.toLp 2 s.moments.mean := by
  exact integral_id_multivariateGaussian

theorem law_covariance {n : Nat} (s : GaussianSpec n) (i j : Fin n) :
    cov[fun x => x i, fun x => x j; measure s] = s.moments.covariance i j := by
  exact covariance_eval_multivariateGaussian (psd_to_mathlib s.valid) i j

end AxiomGP.GaussianLaw
