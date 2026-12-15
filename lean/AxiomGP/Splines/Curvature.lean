import AxiomGP.Splines.Optimal

/-! Discrete thin-plate bending penalty with supplied second and mixed
derivative stencils: Dxx^T Dxx + 2 Dxy^T Dxy + Dyy^T Dyy.
This is a finite curvature fit, not the radial thin-plate spline law. -/
namespace AxiomGP.Splines.Curvature
open Linear
variable {n p q r s : Nat}

def bending (dxx : QMat p n) (dxy : QMat q n) (dyy : QMat r n) : QMat n n :=
  madd (madd (penalty dxx) (mscale 2 (penalty dxy))) (penalty dyy)

theorem bending_psd (dxx : QMat p n) (dxy : QMat q n) (dyy : QMat r n) : IsPSD (bending dxx dxy dyy) :=
  psd_add (psd_add (penalty_psd _) (psd_scale _ (by norm_num) (penalty_psd _))) (penalty_psd _)

def system (a : QMat s n) (weight : QMat s s) (dxx : QMat p n) (dxy : QMat q n) (dyy : QMat r n) (lam : ℚ) : QMat n n :=
  madd (mm (mm (transpose a) weight) a) (mscale lam (bending dxx dxy dyy))

theorem system_psd (a : QMat s n) (w : QMat s s) (dxx : QMat p n) (dxy : QMat q n) (dyy : QMat r n) (lam : ℚ)
    (hw : IsPSD w) (hl : 0 ≤ lam) : IsPSD (system a w dxx dxy dyy lam) := by
  apply psd_add
  · simpa only [transpose_transpose] using congruence_psd hw (transpose a)
  · exact psd_scale _ hl (bending_psd _ _ _)

def fit (a : QMat s n) (w : QMat s s) (dxx : QMat p n) (dxy : QMat q n) (dyy : QMat r n) (lam : ℚ) (y : QVec s) : Option (QVec n) :=
  if lam < 0 then none else solveVec (system a w dxx dxy dyy lam) (mv (transpose a) (mv w y))

theorem fit_optimal (a : QMat s n) (w : QMat s s) (dxx : QMat p n) (dxy : QMat q n) (dyy : QMat r n)
    (lam : ℚ) (y : QVec s) (x z : QVec n) (hw : IsPSD w) (h : fit a w dxx dxy dyy lam y = some x) :
    Geostatistics.predictionError (system a w dxx dxy dyy lam) (mv (transpose a) (mv w y)) (quadratic w y) x ≤
    Geostatistics.predictionError (system a w dxx dxy dyy lam) (mv (transpose a) (mv w y)) (quadratic w y) z := by
  unfold fit at h
  split at h
  next _ => contradiction
  next hl => exact Geostatistics.blup_optimal _ _ _ _ _ (system_psd _ _ _ _ _ _ hw (le_of_not_gt hl)) (solveVec_residual _ _ _ h)
end AxiomGP.Splines.Curvature
