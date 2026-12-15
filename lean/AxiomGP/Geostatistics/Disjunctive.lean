import AxiomGP.ProbabilisticNumerics.Chaos
import AxiomGP.Geostatistics.BLUP
import AxiomGP.Foundations.RankSolve

/-! Finite-score disjunctive kriging. Fit an orthonormal score expansion of
an arbitrary target transform under a finite reference distribution, then
solve one simple-kriging system per score. The supplied score covariances
need not be Gaussian. Continuous Hermite limits and covariance estimation
are deliberately outside this reference. -/
namespace AxiomGP.Geostatistics.Disjunctive
open Linear BigOperators
variable {n p s : Nat}

abbrev ScoreBank (n p : Nat) := QMat p n

/-- Coefficients of the target function in an orthonormal score basis. -/
def fit (basis : QMat s p) (mass target : QVec s) : Option (QVec p) :=
  ProbabilisticNumerics.Chaos.project basis mass target

theorem fit_exact (basis : QMat s p) (mass : QVec s) (coef z : QVec p)
    (h : fit basis mass (mv basis coef) = some z) : z = coef := by
  obtain ⟨hg,hz⟩ := ProbabilisticNumerics.Chaos.project_sound basis mass (mv basis coef) z h
  rw [hz]
  exact ProbabilisticNumerics.Chaos.coefficients_exact basis mass coef hg

/-- Each row contains the covariance weights for one score. Reject the whole
prediction if any required normal equation cannot be solved. -/
def weights (cov : Fin p → QMat n n) (cross : ScoreBank n p) : Option (ScoreBank n p) :=
  if ∀ k, (solveConsistentVec (cov k) (cross k)).isSome then
    some (fun k => (solveConsistentVec (cov k) (cross k)).getD vzero)
  else none

theorem weights_normal (cov : Fin p → QMat n n) (cross w : ScoreBank n p)
    (h : weights cov cross = some w) : ∀ k, mv (cov k) (w k) = cross k := by
  unfold weights at h
  split at h
  next hv =>
    injection h with he
    subst w
    intro k
    cases hs : solveConsistentVec (cov k) (cross k) with
    | none => have hn := hv k; simp [hs] at hn
    | some z => simpa [hs] using solveConsistentVec_residual (cov k) (cross k) z hs
  next _ => contradiction

theorem weights_optimal (cov : Fin p → QMat n n) (cross w : ScoreBank n p) (var : QVec p)
    (hc : ∀ k, IsPSD (cov k)) (h : weights cov cross = some w) (k : Fin p) (alternative : QVec n) :
    Geostatistics.predictionError (cov k) (cross k) (var k) (w k) ≤
      Geostatistics.predictionError (cov k) (cross k) (var k) alternative :=
  Geostatistics.blup_optimal _ _ _ _ _ (hc k) (weights_normal cov cross w h k)

def scorePrediction (w obs : ScoreBank n p) : QVec p := fun k => dot (w k) (obs k)

def reconstruct (coef scores : QVec p) : ℚ := dot coef scores

theorem reconstruct_at_node (basis : QMat s p) (coef : QVec p) (i : Fin s) :
    reconstruct coef (basis i) = mv basis coef i := dot_comm _ _

/-- Complete finite predictor: fit target coefficients, predict each score,
and reconstruct the target. For a known score mean, supply centered scores
and add the score mean to each prediction before reconstructing. -/
def predict (basis : QMat s p) (mass target : QVec s) (cov : Fin p → QMat n n)
    (cross obs : ScoreBank n p) (mean : QVec p) : Option ℚ := do
  let coef ← fit basis mass target
  let w ← weights cov cross
  pure (reconstruct coef (vadd mean (scorePrediction w obs)))

theorem predict_sound (basis : QMat s p) (mass target : QVec s) (cov : Fin p → QMat n n)
    (cross obs : ScoreBank n p) (mean : QVec p) (z : ℚ)
    (h : predict basis mass target cov cross obs mean = some z) :
    ∃ coef w, fit basis mass target = some coef ∧ (∀ k, mv (cov k) (w k) = cross k) ∧
      z = reconstruct coef (vadd mean (scorePrediction w obs)) := by
  unfold predict at h
  cases hf : fit basis mass target with
  | none => simp [hf] at h
  | some coef =>
    simp only [hf] at h
    cases hw : weights cov cross with
    | none => simp [hw] at h
    | some w =>
      simp only [hw] at h
      injection h with hz
      exact ⟨coef,w,rfl,weights_normal cov cross w hw,hz.symm⟩

end AxiomGP.Geostatistics.Disjunctive
