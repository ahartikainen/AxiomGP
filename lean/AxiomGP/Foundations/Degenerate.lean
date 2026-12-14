import AxiomGP.Foundations.RankSolve
import AxiomGP.Foundations.Moments

/-! Degenerate joint Gaussian moment conditioning. An accepted innovation must be
in the range of its covariance, and each cross-covariance row must solve the gain
equations. The probability-law disintegration theorem is separate. -/
namespace AxiomGP.Conditioning
open Linear
variable {n m : Nat}

def consistentGain (s : QMat m m) (c : QMat n m) : Option (QMat n m) := do
  let z ← solveConsistent (transpose s) (transpose c)
  pure (transpose z)

theorem consistentGain_residual (s : QMat m m) (c : QMat n m) (g : QMat n m)
    (h : consistentGain s c = some g) : mm g s = c := by
  unfold consistentGain at h
  cases hs : solveConsistent (transpose s) (transpose c) with
  | none => simp [hs] at h
  | some z =>
    simp only [hs] at h
    change some (transpose z) = some g at h
    injection h with hz
    subst g
    have he := congrArg transpose (solveConsistent_residual _ _ _ hs)
    simpa only [transpose_mm, transpose_transpose] using he

structure SupportedResult (n m : Nat) where
  result : ConditioningResult n m
  supportWitness : QVec m

def conditionSupported (x : JointMoments ℚ n m) (y : QVec m) : Option (SupportedResult n m) := do
  let s := x.observed.covariance
  let d := vsub y x.observed.mean
  let w ← solveConsistentVec s d
  let g ← consistentGain s x.cross
  pure ⟨⟨⟨vadd x.target.mean (mv g d), msub x.target.covariance (mm g (transpose x.cross))⟩,
    g, d, s⟩, w⟩

theorem conditionSupported_sound (x : JointMoments ℚ n m) (y : QVec m) (z : SupportedResult n m)
    (h : conditionSupported x y = some z) :
    mv x.observed.covariance z.supportWitness = vsub y x.observed.mean ∧
    mm z.result.gain x.observed.covariance = x.cross := by
  unfold conditionSupported at h
  cases hw : solveConsistentVec x.observed.covariance (vsub y x.observed.mean) with
  | none => simp [hw] at h
  | some w =>
    simp [hw] at h
    cases hg : consistentGain x.observed.covariance x.cross with
    | none => simp [hg] at h
    | some g =>
      simp [hg] at h
      subst z
      exact ⟨solveConsistentVec_residual _ _ _ hw, consistentGain_residual _ _ _ hg⟩

/-- The mean correction is independent of the chosen gain solution when the
innovation is supported, even without an inverse. -/
theorem supported_mean_invariant (s : QMat m m) (c : QMat n m) (g1 g2 : QMat n m)
    (d w : QVec m) (h1 : mm g1 s = c) (h2 : mm g2 s = c) (hw : mv s w = d) :
    mv g1 d = mv g2 d := by
  rw [← hw, ← mv_mm, ← mv_mm, h1, h2]

/-- For symmetric innovation covariance the subtractive covariance correction
is independent of the gain solution. -/
theorem supported_covariance_invariant (s : QMat m m) (c : QMat n m) (g1 g2 : QMat n m)
    (hs : IsSymmetric s) (h1 : mm g1 s = c) (h2 : mm g2 s = c) :
    mm g1 (transpose c) = mm g2 (transpose c) := by
  have ht1 : mm s (transpose g1) = transpose c := by
    simpa only [transpose_mm, transpose_of_symmetric hs] using congrArg transpose h1
  have ht2 : mm s (transpose g2) = transpose c := by
    simpa only [transpose_mm, transpose_of_symmetric hs] using congrArg transpose h2
  calc
    mm g1 (transpose c) = mm g1 (mm s (transpose g2)) := by rw [ht2]
    _ = mm c (transpose g2) := by rw [← mm_assoc, h1]
    _ = mm (mm g2 s) (transpose g2) := by rw [h2]
    _ = mm g2 (transpose c) := by rw [mm_assoc, ht2]

end AxiomGP.Conditioning
