import AxiomGP.Splines.Penalties
import AxiomGP.Foundations.Algebra
import AxiomGP.Geostatistics.BLUP

/-! Penalized fitting with a shared PSD normal matrix and optimality certificate. -/
namespace AxiomGP.Splines
open Linear

theorem normal_psd {n p q : Nat} (s : FitSpec n p q) (hw : IsPSD s.weight) (hs : 0 ≤ s.smoothing) :
    IsPSD (normalMatrix s) := by
  apply psd_add
  · simpa only [transpose_transpose] using congruence_psd hw (transpose s.design)
  · exact psd_scale _ hs (penalty_psd s.difference)

def normalObjective {n p q : Nat} (s : FitSpec n p q) (b : QVec p) : ℚ :=
  Geostatistics.predictionError (normalMatrix s) (normalRhs s) (quadratic s.weight s.data) b

theorem fit_optimal {n p q : Nat} (s : FitSpec n p q) (b z : QVec p)
    (hw : IsPSD s.weight) (h : fit s = some b) : normalObjective s b ≤ normalObjective s z := by
  have hs : 0 ≤ s.smoothing := by
    unfold fit at h
    split at h
    next _ => contradiction
    next hn => exact le_of_not_gt hn
  exact Geostatistics.blup_optimal _ _ _ _ _ (normal_psd s hw hs) (fit_residual s b h)

end AxiomGP.Splines
