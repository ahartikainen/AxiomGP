import AxiomGP.StateSpace.Composition
import AxiomGP.Foundations.ConditioningIdentities

/-! Backward affine kernels for RTS smoothing and supplied-noise FFBS.
A consistent gain is enough for the covariance identity (singular predictions
allowed); the probability-law and support conditions for actual FFBS are separate. -/
namespace AxiomGP.StateSpace
open Linear
variable {n : Nat}

def reverseWithGain (x : Moments ℚ n) (t : Transition ℚ n) (g : QMat n n) : Transition ℚ n :=
  ⟨g, vsub x.mean (mv g (predict t x).mean), Conditioning.joseph x.covariance t.matrix t.noise g⟩

def reverseKernel (x : Moments ℚ n) (t : Transition ℚ n) : Option (Transition ℚ n) := do
  let g ← Conditioning.consistentGain (predict t x).covariance (mm x.covariance (transpose t.matrix))
  pure (reverseWithGain x t g)

theorem reverse_noise_psd (x : Moments ℚ n) (t : Transition ℚ n) (g : QMat n n)
    (hp : IsPSD x.covariance) (hq : IsPSD t.noise) : IsPSD (reverseWithGain x t g).noise :=
  Conditioning.joseph_psd _ _ _ _ hp hq

theorem reverseKernel_sound (x : Moments ℚ n) (t u : Transition ℚ n) (h : reverseKernel x t = some u) :
    mm u.matrix (predict t x).covariance = mm x.covariance (transpose t.matrix) ∧
      u = reverseWithGain x t u.matrix := by
  unfold reverseKernel at h
  cases hg : Conditioning.consistentGain (predict t x).covariance (mm x.covariance (transpose t.matrix)) with
  | none => simp [hg] at h
  | some g =>
    simp [hg] at h
    subst u
    exact ⟨Conditioning.consistentGain_residual _ _ _ hg,rfl⟩

theorem reverse_smooth (x next : Moments ℚ n) (t : Transition ℚ n) (g : QMat n n)
    (hp : IsSymmetric x.covariance) (hq : IsSymmetric t.noise)
    (hg : mm g (predict t x).covariance = mm x.covariance (transpose t.matrix)) :
    predict (reverseWithGain x t g) next = smoothWithGain x (predict t x) next g := by
  let pred := predict t x
  have hc : Conditioning.joseph x.covariance t.matrix t.noise g =
      msub x.covariance (mm (mm g pred.covariance) (transpose g)) := by
    rw [Conditioning.joseph_subtractive _ _ _ _ hp hg]
    have ht : transpose (mm x.covariance (transpose t.matrix)) = mm pred.covariance (transpose g) := by
      rw [← hg, transpose_mm]
      have hs : IsSymmetric pred.covariance :=
        symmetric_add (congruence_symmetric hp t.matrix) hq
      rw [transpose_of_symmetric hs]
    rw [ht, mm_assoc]
  have hm : (predict (reverseWithGain x t g) next).mean = (smoothWithGain x pred next g).mean := by
    simp only [predict, Moments.transform, reverseWithGain, smoothWithGain, mv_sub]
    funext i; simp [vadd,vsub,pred,predict,Moments.transform]; ring
  have hv : (predict (reverseWithGain x t g) next).covariance = (smoothWithGain x pred next g).covariance := by
    simp only [predict, Moments.transform, reverseWithGain, smoothWithGain, hc, mm_sub_left, mm_sub_right]
    funext i j; simp [madd,msub]; ring
  cases h1 : predict (reverseWithGain x t g) next
  cases h2 : smoothWithGain x pred next g
  simp_all

/-- Deterministic reference for one backward draw. Caller supplies a centered
residual drawn independently from the backward kernel's covariance. -/
def backwardDraw (t : Transition ℚ n) (next residual : QVec n) : QVec n :=
  vadd (vadd (mv t.matrix next) t.offset) residual

theorem backwardDraw_zero (t : Transition ℚ n) (next : QVec n) :
    backwardDraw t next vzero = vadd (mv t.matrix next) t.offset := vadd_zero _

end AxiomGP.StateSpace
