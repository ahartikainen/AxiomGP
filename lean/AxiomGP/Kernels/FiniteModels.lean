import AxiomGP.Kernels.Core
import AxiomGP.Foundations.Algebra
import AxiomGP.Foundations.Inverse
import AxiomGP.Foundations.WeightedFactors

/-! Finite graph covariance, autoregressive two-fidelity covariance and
uncertain-input integration via supplied finite quadrature. -/
namespace AxiomGP.Kernels.FiniteModels
open Linear BigOperators
variable {n p m : Nat}

/-- Every query is a linear functional of a shared finite latent vector.
This covers finite uncertain-input averages and graph vertex selections. -/
def projected {X : Type} (a : X → QVec n) (p : QMat n n) : Kernel X ℚ :=
  fun x y => dot (a x) (mv p (a y))

theorem projected_valid {X : Type} (a : X → QVec n) (p : QMat n n) (hp : IsPSD p) : Valid (projected a p) := by
  intro k xs
  have he : gram (projected a p) xs = mm (mm (fun i => a (xs i)) p) (transpose (fun i => a (xs i))) := by
    funext i j
    unfold gram projected
    rw [dot_mv_transpose]
    simp only [mm,mv,dot,transpose]
    apply Finset.sum_congr rfl
    intro t _
    congr 1
    apply Finset.sum_congr rfl
    intro u _
    ring
  rw [he]
  exact congruence_psd hp _

def graphCovariance (precision : QMat n n) : Option (QMat n n) := checkedInverse precision

theorem graphCovariance_psd (a z : QMat n n) (ha : IsPSD a) (h : graphCovariance a = some z) : IsPSD z :=
  checkedInverse_psd _ _ ha h

/-- Two-level autoregressive covariance: f_low=u, f_high=rho*u+delta.
A common finite low and discrepancy vector is shared across all observations. -/
def fidelityLoading (rho : ℚ) (high : Bool) (x : QVec n) : QVec (n+n) :=
  Fin.addCases (if high then vscale rho x else x) (if high then x else vzero)

def blockCovariance (a b : QMat n n) : QMat (n+n) (n+n) :=
  madd (mm (mm (fun i j => Fin.addCases (fun k => eye k j) (fun (_ : Fin n) => 0) i) a)
      (transpose (fun i j => Fin.addCases (fun k => eye k j) (fun (_ : Fin n) => 0) i)))
    (mm (mm (fun i j => Fin.addCases (fun (_ : Fin n) => 0) (fun k => eye k j) i) b)
      (transpose (fun i j => Fin.addCases (fun (_ : Fin n) => 0) (fun k => eye k j) i)))

theorem blockCovariance_psd (a b : QMat n n) (ha : IsPSD a) (hb : IsPSD b) : IsPSD (blockCovariance a b) :=
  psd_add (congruence_psd ha _) (congruence_psd hb _)

def fidelityKernel (rho : ℚ) (a b : QMat n n) : Kernel (Bool × QVec n) ℚ :=
  projected (fun x => fidelityLoading rho x.1 x.2) (blockCovariance a b)

theorem fidelityKernel_valid (rho : ℚ) (a b : QMat n n) (ha : IsPSD a) (hb : IsPSD b) :
    Valid (fidelityKernel rho a b) := projected_valid _ _ (blockCovariance_psd _ _ ha hb)

/-- Physics-informed finite prior by null-space loading. The supplied basis
must satisfy the linear physical constraints; no continuum PDE claim. -/
def physicsCovariance (basis : QMat n p) (latent : QMat p p) : QMat n n :=
  mm (mm basis latent) (transpose basis)

theorem physicsCovariance_psd (basis : QMat n p) (latent : QMat p p) (h : IsPSD latent) :
    IsPSD (physicsCovariance basis latent) := congruence_psd h basis

theorem physicsCovariance_null (h : QMat m n) (basis : QMat n p) (latent : QMat p p)
    (hb : mm h basis = mzero) : mm h (physicsCovariance basis latent) = mzero := by
  unfold physicsCovariance
  rw [← mm_assoc,← mm_assoc,hb,mm_zero_left,mm_zero_left]
end AxiomGP.Kernels.FiniteModels
