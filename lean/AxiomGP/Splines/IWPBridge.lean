import AxiomGP.Splines.Hermite
import AxiomGP.Foundations.ConditioningIdentities
import Mathlib.Tactic.FieldSimp

/-! Integrated Wiener order-two bridge, conditioned on both endpoint values and
slopes. Time is normalized to t in [0,1]; segment length h>0 and diffusion q>0.
The conditional moment mean is exactly the cubic Hermite polynomial. This is
not a claim that every cubic smoothing spline has these boundary conditions. -/
namespace AxiomGP.Splines
open Linear StateSpace

def bridgeGain (h t : ℚ) : QMat 2 2 := fun i j =>
  if i.val=0 then (if j.val=0 then 3*t^2-2*t^3 else h*(t^3-t^2))
  else (if j.val=0 then (6*t-6*t^2)/h else 3*t^2-2*t)

theorem bridgeGain_residual (h q t : ℚ) (hh : h ≠ 0) :
    mm (bridgeGain h t) (iwp2Cov h q) =
      mm (iwp2Cov (t*h) q) (transpose (iwp2Matrix (h-t*h))) := by
  funext i j
  fin_cases i <;> fin_cases j <;> norm_num [bridgeGain,iwp2Cov,iwp2Matrix,mm,transpose,Fin.sum_univ_succ] <;> field_simp <;> ring

def bridgeMean (h t : ℚ) (start finish : QVec 2) : QVec 2 :=
  vadd (mv (iwp2Matrix (t*h)) start) (mv (bridgeGain h t) (vsub finish (mv (iwp2Matrix h) start)))

theorem bridgeMean_value (h t : ℚ) (start finish : QVec 2) :
    bridgeMean h t start finish 0 = hermite h (start 0) (finish 0) (start 1) (finish 1) t := by
  simp [bridgeMean,hermite,bridgeGain,iwp2Matrix,vadd,vsub,mv,dot,Fin.sum_univ_succ]
  ring

theorem bridgeMean_slope (h t : ℚ) (start finish : QVec 2) (hh : h ≠ 0) :
    h * bridgeMean h t start finish 1 = hermiteDt h (start 0) (finish 0) (start 1) (finish 1) t := by
  simp [bridgeMean,hermiteDt,bridgeGain,iwp2Matrix,vadd,vsub,mv,dot,Fin.sum_univ_succ]
  field_simp
  ring

def bridgeCovariance (h q t : ℚ) : QMat 2 2 :=
  Conditioning.joseph (iwp2Cov (t*h) q) (iwp2Matrix (h-t*h)) (iwp2Cov (h-t*h) q) (bridgeGain h t)

theorem bridgeCovariance_psd (h q t : ℚ) (hh : 0 ≤ h) (hq : 0 ≤ q) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    IsPSD (bridgeCovariance h q t) := by
  apply Conditioning.joseph_psd
  · exact iwp2_cov_psd _ _ (mul_nonneg ht hh) hq
  · exact iwp2_cov_psd _ _ (by nlinarith [mul_nonneg (sub_nonneg.mpr ht1) hh]) hq

theorem bridgeCovariance_subtractive (h q t : ℚ) (hh : h ≠ 0) :
    bridgeCovariance h q t = msub (iwp2Cov (t*h) q)
      (mm (bridgeGain h t) (transpose (mm (iwp2Cov (t*h) q) (transpose (iwp2Matrix (h-t*h)))))) := by
  unfold bridgeCovariance
  apply Conditioning.joseph_subtractive _ _ _ _ (iwp2_cov_symm _ _)
  rw [iwp2_cov_comp, show t*h+(h-t*h)=h by ring]
  exact bridgeGain_residual h q t hh

def bridge (h q t : ℚ) (start finish : QVec 2) : Option (Moments ℚ 2) :=
  if 0 < h ∧ 0 < q ∧ 0 ≤ t ∧ t ≤ 1 then some ⟨bridgeMean h t start finish,bridgeCovariance h q t⟩ else none

theorem bridge_psd (h q t : ℚ) (start finish : QVec 2) (z : Moments ℚ 2)
    (hz : bridge h q t start finish = some z) : IsPSD z.covariance := by
  unfold bridge at hz
  split at hz
  next hv =>
    injection hz with he
    subst z
    exact bridgeCovariance_psd _ _ _ hv.1.le hv.2.1.le hv.2.2.1 hv.2.2.2
  next _ => contradiction

end AxiomGP.Splines
