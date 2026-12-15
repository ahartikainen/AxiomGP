import AxiomGP.Approximation.StructuredUpdates
import AxiomGP.Foundations.Factorization
import AxiomGP.GMRF.SpatialPrecision

/-! Independent finite latent levels with sparse-precision contracts. A level
may be a lattice, graph or compact basis; the reference does not assert a
continuum LatticeKrig approximation rate. -/
namespace AxiomGP.Approximation.Multiresolution
open Linear
variable {n : Nat}
structure Level (n : Nat) where
  rank : Nat
  basis : QMat n rank
  precision : QMat rank rank

def covariance (l : Level n) : Option (QMat n n) := do
  let _ ← ldl l.precision
  let c ← checkedInverse l.precision
  pure (StructuredUpdates.ski l.basis c)

theorem covariance_psd (l : Level n) (c : QMat n n) (h : covariance l = some c) : IsPSD c := by
  unfold covariance at h
  cases hl : ldl l.precision with
  | none => simp [hl] at h
  | some f =>
    simp only [hl] at h
    cases hi : checkedInverse l.precision with
    | none => simp [hi] at h
    | some v =>
      simp only [hi] at h
      injection h with hz; subst c
      exact StructuredUpdates.ski_psd _ _ (checkedInverse_psd _ _ (ldl_psd _ _ hl) hi)

def combine : List (Level n) → Option (QMat n n)
  | [] => some mzero
  | l::ls => do
    let a ← covariance l
    let b ← combine ls
    pure (madd a b)

theorem combine_psd (ls : List (Level n)) (c : QMat n n) (h : combine ls = some c) : IsPSD c := by
  induction ls generalizing c with
  | nil => simp [combine] at h; subst c; exact psd_zero
  | cons l ls ih =>
    simp only [combine] at h
    cases ha : covariance l with
    | none => simp [ha] at h
    | some a =>
      simp only [ha] at h
      cases hb : combine ls with
      | none => simp [hb] at h
      | some b =>
        simp only [hb] at h
        injection h with hz; subst c
        exact psd_add (covariance_psd _ _ ha) (ih _ hb)

/-- Integer-order squared graph precision, corresponding to a discrete
operator (kappa^2 I + L)^2. Metric-graph continuum laws are not asserted. -/
def squaredGraph {e : Nat} (edges : Vec (SPDE.Edge n) e) (weights : QVec e) (ridge : ℚ) : QMat n n :=
  let a := GMRF.Spatial.properGraph edges weights (fun _ => ridge)
  mm a (transpose a)

theorem squaredGraph_psd {e : Nat} (edges : Vec (SPDE.Edge n) e) (weights : QVec e) (ridge : ℚ) :
    IsPSD (squaredGraph edges weights ridge) := gram_psd _
end AxiomGP.Approximation.Multiresolution
