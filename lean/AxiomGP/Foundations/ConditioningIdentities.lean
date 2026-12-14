import AxiomGP.Foundations.Degenerate

/-! Covariance identities shared by Kalman, GP, inducing-point and information
representations. These are exact rational/algebraic statements. -/
namespace AxiomGP.Conditioning
open Linear
variable {n m : Nat}

theorem joseph_subtractive (p : QMat n n) (h : QMat m n) (r : QMat m m) (g : QMat n m)
    (hp : IsSymmetric p) (hg : mm g (madd (mm (mm h p) (transpose h)) r) = mm p (transpose h)) :
    joseph p h r g = msub p (mm g (transpose (mm p (transpose h)))) := by
  have hc : transpose (mm p (transpose h)) = mm h p := by
    rw [transpose_mm, transpose_transpose, transpose_of_symmetric hp]
  have hbal : madd (mm (mm g (mm (mm h p) (transpose h))) (transpose g))
      (mm (mm g r) (transpose g)) = mm (mm p (transpose h)) (transpose g) := by
    rw [← mm_add_left, ← mm_add_right, hg]
  unfold joseph
  dsimp only
  simp only [transpose_sub, transpose_eye, transpose_mm, mm_sub_left, eye_mm,
    mm_sub_right, mm_eye, transpose_transpose, transpose_of_symmetric hp, mm_assoc]
  simp only [mm_assoc] at hbal
  funext i j
  have hb := congrFun (congrFun hbal i) j
  simp only [madd, msub] at hb ⊢
  linarith

theorem subtractive_psd (p : QMat n n) (h : QMat m n) (r : QMat m m) (g : QMat n m)
    (hp : IsPSD p) (hr : IsPSD r) (hg : mm g (madd (mm (mm h p) (transpose h)) r) = mm p (transpose h)) :
    IsPSD (msub p (mm g (transpose (mm p (transpose h))))) := by
  rw [← joseph_subtractive p h r g hp.1 hg]
  exact joseph_psd p h r g hp hr

end AxiomGP.Conditioning

namespace AxiomGP.Conditioning
open Linear
variable {n m : Nat}

theorem condition_psd (x : Moments ℚ n) (o : LinearObservation ℚ n m) (y : QVec m)
    (z : ConditioningResult n m) (hp : IsPSD x.covariance) (hr : IsPSD o.noise)
    (h : condition x o y = some z) : IsPSD z.posterior.covariance := by
  unfold condition conditionJoint at h
  cases hg : gain (JointMoments.linear x o).observed.covariance (JointMoments.linear x o).cross with
  | none => simp [hg] at h
  | some g =>
    simp only [hg] at h
    injection h with hz
    subst z
    exact subtractive_psd x.covariance o.operator o.noise g hp hr (gain_residual _ _ _ hg)

end AxiomGP.Conditioning
