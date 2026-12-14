import AxiomGP.Geostatistics.BLUP
import AxiomGP.Foundations.Constrained

/-! One certified KKT reference for ordinary/universal kriging. It works with
singular covariance matrices whenever the KKT solver succeeds. -/
namespace AxiomGP.Geostatistics
open Linear
variable {n p : Nat}

def krigingProblem (s : QMat n n) (c : QVec n) (f : QMat n p) (target : QVec p) : Constrained.Problem ℚ n p :=
  ⟨s, c, transpose f, target⟩

def universalOptimal (s : QMat n n) (c : QVec n) (f : QMat n p) (target : QVec p) :
    Option (Constrained.Solution ℚ n p) := Constrained.solve (krigingProblem s c f target)

theorem universalOptimal_drift (s : QMat n n) (c : QVec n) (f : QMat n p) (target : QVec p)
    (z : Constrained.Solution ℚ n p) (h : universalOptimal s c f target = some z) :
    mv (transpose f) z.primal = target := (Constrained.solve_valid _ _ h).1

theorem universalOptimal_blup (s : QMat n n) (c : QVec n) (f : QMat n p) (target : QVec p)
    (v : ℚ) (z : Constrained.Solution ℚ n p) (w : QVec n) (hs : IsPSD s)
    (hz : universalOptimal s c f target = some z) (hw : mv (transpose f) w = target) :
    predictionError s c v z.primal ≤ predictionError s c v w := by
  have he := Constrained.solve_optimal (krigingProblem s c f target) z w hs hz hw
  change quadratic s z.primal - 2 * dot z.primal c ≤ quadratic s w - 2 * dot w c at he
  unfold predictionError
  linarith

end AxiomGP.Geostatistics
