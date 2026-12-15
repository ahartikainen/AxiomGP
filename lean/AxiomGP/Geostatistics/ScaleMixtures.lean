import AxiomGP.Foundations.Moments
import AxiomGP.Foundations.Algebra

/-! Finite positive scale mixtures of a common centered field. A Student-t
field can use discrete approximations to its positive mixing distribution;
no inverse-Gamma integration or t-copula law is claimed. -/
namespace AxiomGP.Geostatistics.ScaleMixtures
open Linear BigOperators
variable {n p : Nat}

def scaleMean (mass scales : QVec p) : ℚ := dot mass scales

def covariance (mass scales : QVec p) (base : QMat n n) : QMat n n := mscale (scaleMean mass scales) base

theorem covariance_psd (mass scales : QVec p) (base : QMat n n) (hm : ∀ i, 0 ≤ mass i)
    (hs : ∀ i, 0 ≤ scales i) (hp : IsPSD base) : IsPSD (covariance mass scales base) := by
  apply psd_scale _ _ hp
  unfold scaleMean dot
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (hm i) (hs i))

def checked (mass scales : QVec p) (base : QMat n n) : Option (QMat n n) :=
  if (∑ i, mass i)=1 ∧ (∀ i, 0 ≤ mass i) ∧ (∀ i, 0 < scales i) then
    some (covariance mass scales base) else none

theorem checked_psd (mass scales : QVec p) (base c : QMat n n) (hp : IsPSD base)
    (h : checked mass scales base = some c) : IsPSD c := by
  unfold checked at h
  split at h
  next hv =>
    injection h with hz; subst c
    exact covariance_psd _ _ _ hv.2.1 (fun i => (hv.2.2 i).le) hp
  next _ => contradiction
end AxiomGP.Geostatistics.ScaleMixtures
