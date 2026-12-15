import AxiomGP.Foundations.Algebra
import AxiomGP.Foundations.Solve

/-! Positive rational spectral density shape for a one-dimensional half-
integer Matern kernel, and finite positive quadrature on supplied frequencies.
The amplitude is supplied explicitly (normalization is not inferred). The
finite feature matrices are supplied cosine/sine approximations. The PSD
result is exact for those matrices; Fourier quadrature and phase evaluation
error relative to the continuous Matern law remain separate obligations. -/
namespace AxiomGP.Kernels.RationalSpectrum
open Linear BigOperators
variable {n m : Nat}

def denominator (lambda omega : ℚ) (order : Nat) : ℚ := (lambda^2 + omega^2)^(order+1)

theorem denominator_positive (lambda omega : ℚ) (order : Nat) (hl : 0 < lambda) :
    0 < denominator lambda omega order := by
  unfold denominator
  exact pow_pos (add_pos_of_pos_of_nonneg (pow_pos hl 2) (sq_nonneg omega)) _

def density (lambda amplitude omega : ℚ) (order : Nat) : ℚ :=
  amplitude / denominator lambda omega order

theorem density_nonnegative (lambda amplitude omega : ℚ) (order : Nat) (hl : 0 < lambda)
    (ha : 0 ≤ amplitude) : 0 ≤ density lambda amplitude omega order :=
  div_nonneg ha (denominator_positive lambda omega order hl).le

theorem density_even (lambda amplitude omega : ℚ) (order : Nat) :
    density lambda amplitude (-omega) order = density lambda amplitude omega order := by
  unfold density denominator
  rw [neg_sq]

/-- Reject inadmissible length-rate, amplitude or negative quadrature weights. -/
def weights (lambda amplitude : ℚ) (order : Nat) (omega mass : QVec m) : Option (QVec m) :=
  if 0 < lambda ∧ 0 ≤ amplitude ∧ (∀ i, 0 ≤ mass i) then
    some (fun i => mass i * density lambda amplitude (omega i) order)
  else none

theorem weights_nonnegative (lambda amplitude : ℚ) (order : Nat) (omega mass w : QVec m)
    (h : weights lambda amplitude order omega mass = some w) : ∀ i, 0 ≤ w i := by
  unfold weights at h
  split at h
  next hv =>
    injection h with he; subst w
    intro i
    exact mul_nonneg (hv.2.2 i) (density_nonnegative lambda amplitude (omega i) order hv.1 hv.2.1)
  next _ => contradiction

/-- Positive spectral quadrature covariance from paired finite features. -/
def covariance (cosine sine : QMat n m) (w : QVec m) : QMat n n :=
  madd (mm (mm cosine (diag w)) (transpose cosine)) (mm (mm sine (diag w)) (transpose sine))

theorem covariance_psd (cosine sine : QMat n m) (w : QVec m) (hw : ∀ i, 0 ≤ w i) :
    IsPSD (covariance cosine sine w) :=
  psd_add (congruence_psd (diag_psd w hw) cosine) (congruence_psd (diag_psd w hw) sine)

def build (lambda amplitude : ℚ) (order : Nat) (omega mass : QVec m)
    (cosine sine : QMat n m) : Option (QMat n n) := do
  let w ← weights lambda amplitude order omega mass
  pure (covariance cosine sine w)

theorem build_psd (lambda amplitude : ℚ) (order : Nat) (omega mass : QVec m)
    (cosine sine : QMat n m) (z : QMat n n)
    (h : build lambda amplitude order omega mass cosine sine = some z) : IsPSD z := by
  unfold build at h
  cases hw : weights lambda amplitude order omega mass with
  | none => simp [hw] at h
  | some w =>
    simp only [hw] at h
    injection h with hz; subst z
    exact covariance_psd cosine sine w (weights_nonnegative lambda amplitude order omega mass w hw)

end AxiomGP.Kernels.RationalSpectrum
