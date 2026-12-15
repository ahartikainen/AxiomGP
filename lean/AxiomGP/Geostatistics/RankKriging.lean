import AxiomGP.Geostatistics.ConstrainedBLUP
import AxiomGP.Foundations.RankSolve

/-! Checked rank-aware ordinary and universal kriging with variance
identities. Singular compatible KKT systems are supported by elimination
with free variables set to zero; no minimum-norm claim is made. -/
namespace AxiomGP.Geostatistics
open Linear BigOperators
variable {n p : Nat}

def solveRankKKT (s : Constrained.Problem ℚ n p) : Option (Constrained.Solution ℚ n p) := do
  let w ← solveConsistentVec (Constrained.kktMatrix s) (Constrained.kktRhs s)
  Constrained.check s ⟨fun i => w (Fin.castAdd p i),fun j => w (Fin.natAdd n j)⟩

theorem solveRankKKT_valid (s : Constrained.Problem ℚ n p) (z : Constrained.Solution ℚ n p)
    (h : solveRankKKT s = some z) : Constrained.Valid s z := by
  unfold solveRankKKT at h
  cases hs : solveConsistentVec (Constrained.kktMatrix s) (Constrained.kktRhs s) with
  | none => simp [hs] at h
  | some w =>
    simp only [hs] at h
    exact Constrained.check_sound _ _ _ h

def universalRankAware (s : QMat n n) (c : QVec n) (f : QMat n p) (target : QVec p) :
    Option (Constrained.Solution ℚ n p) := solveRankKKT (krigingProblem s c f target)

theorem rankAware_optimal (s : QMat n n) (c : QVec n) (f : QMat n p) (target : QVec p)
    (v : ℚ) (z : Constrained.Solution ℚ n p) (w : QVec n) (hs : IsPSD s)
    (hz : universalRankAware s c f target = some z) (hw : mv (transpose f) w = target) :
    predictionError s c v z.primal ≤ predictionError s c v w := by
  have he := Constrained.optimal (krigingProblem s c f target) z w hs (solveRankKKT_valid _ _ hz) hw
  change quadratic s z.primal - 2*dot z.primal c ≤ quadratic s w - 2*dot w c at he
  unfold predictionError; linarith

/-- The kriging variance including the drift multiplier, with the sign
convention S w + F lambda = c. -/
theorem rankAware_variance (s : QMat n n) (c : QVec n) (f : QMat n p) (target : QVec p)
    (v : ℚ) (z : Constrained.Solution ℚ n p) (hz : universalRankAware s c f target = some z) :
    predictionError s c v z.primal = v - dot z.primal c - dot target z.multiplier := by
  obtain ⟨hf,hs⟩ := solveRankKKT_valid (krigingProblem s c f target) z hz
  change mv (transpose f) z.primal = target at hf
  change vadd (mv s z.primal) (mv (transpose (transpose f)) z.multiplier) = c at hs
  have he := congrArg (dot z.primal) hs
  rw [dot_add,transpose_transpose,dot_mv_transpose f z.primal z.multiplier,hf] at he
  unfold predictionError quadratic
  linarith

/-- Joint covariance of n observations and one target. -/
def targetCovariance (s : QMat n n) (c : QVec n) (v : ℚ) : QMat (n+1) (n+1) :=
  Fin.addCases (fun i => Fin.addCases (s i) (fun _ => c i))
    (fun _ => Fin.addCases c (fun _ => v))

theorem predictionError_quadratic (s : QMat n n) (c : QVec n) (v : ℚ) (w : QVec n) :
    predictionError s c v w = quadratic (targetCovariance s c v) (Fin.addCases w (fun _ : Fin 1 => -1)) := by
  simp [predictionError,quadratic,dot,mv,targetCovariance,Fin.sum_univ_add, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_neg_distrib]
  have he : (∑ i, c i * w i) = ∑ i, w i * c i := by
    apply Finset.sum_congr rfl
    intro i _; ring
  rw [he, ← Finset.mul_sum]
  ring

theorem predictionError_nonnegative (s : QMat n n) (c : QVec n) (v : ℚ) (w : QVec n)
    (h : IsPSD (targetCovariance s c v)) : 0 ≤ predictionError s c v w := by
  rw [predictionError_quadratic]
  exact h.2 _

def ordinaryRankAware (s : QMat n n) (c : QVec n) : Option (Constrained.Solution ℚ n 1) :=
  universalRankAware s c (fun _ _ => 1) (fun _ => 1)

theorem ordinaryRankAware_sum (s : QMat n n) (c : QVec n) (z : Constrained.Solution ℚ n 1)
    (h : ordinaryRankAware s c = some z) : (∑ i, z.primal i) = 1 := by
  have hf := (solveRankKKT_valid (krigingProblem s c (fun _ (_ : Fin 1) => 1) (fun _ => 1)) z h).1
  change mv (transpose (fun _ (_ : Fin 1) => (1 : ℚ))) z.primal = fun _ => 1 at hf
  simpa [mv,dot,transpose] using congrFun hf 0

end AxiomGP.Geostatistics
