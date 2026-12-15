import AxiomGP.StateSpace.Information
import AxiomGP.Approximation.VecchiaGlobal
import AxiomGP.Approximation.StructuredUpdates

/-! Fixed-feature online Gaussian variational conditioning in canonical form,
and a low-rank-plus-Vecchia-residual covariance. No site forgetting or
non-Gaussian online approximation is implied. -/
namespace AxiomGP.Approximation.Online
open Linear
variable {n m r : Nat}
structure Batch (n m : Nat) where
  observation : LinearObservation ℚ n m
  observed : QVec m

def assimilate (c : GMRF.Canonical n) : List (Batch n m) → Option (GMRF.Canonical n)
  | [] => some c
  | b::bs => do
    let z ← StateSpace.Information.observe c b.observation b.observed
    assimilate z bs

theorem assimilate_psd (c z : GMRF.Canonical n) (bs : List (Batch n m))
    (hc : IsPSD c.precision) (hb : ∀ b ∈ bs, IsPSD b.observation.noise)
    (h : assimilate c bs = some z) : IsPSD z.precision := by
  induction bs generalizing c with
  | nil => simp [assimilate] at h; subst z; exact hc
  | cons b bs ih =>
    simp only [assimilate] at h
    cases ho : StateSpace.Information.observe c b.observation b.observed with
    | none => simp [ho] at h
    | some d =>
      simp only [ho] at h
      exact ih d (StateSpace.Information.observe_psd _ _ _ _ hc (hb b (by simp)) ho)
        (fun a ha => hb a (by simp [ha])) h

def hybridCovariance (basis : QMat n r) (inducing : QMat r r) (residual : Vecchia.OrderedFactor n) : Option (QMat n n) := do
  let c ← checkedInverse (Vecchia.factorPrecision residual)
  pure (madd (StructuredUpdates.ski basis inducing) c)

theorem hybridCovariance_psd (basis : QMat n r) (k : QMat r r) (residual : Vecchia.OrderedFactor n) (c : QMat n n)
    (hk : IsPSD k) (hr : Vecchia.ValidFactor residual) (h : hybridCovariance basis k residual = some c) : IsPSD c := by
  unfold hybridCovariance at h
  cases hi : checkedInverse (Vecchia.factorPrecision residual) with
  | none => simp [hi] at h
  | some z =>
    simp only [hi] at h
    injection h with hz; subst c
    exact psd_add (StructuredUpdates.ski_psd _ _ hk) (checkedInverse_psd _ _
      (Vecchia.precision_psd _ _ (fun i => div_nonneg zero_le_one (hr.1 i).2.le)) hi)
end AxiomGP.Approximation.Online
