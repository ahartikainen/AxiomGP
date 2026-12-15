import AxiomGP.Approximation.LowRank
import AxiomGP.Foundations.ConditioningIdentities
import AxiomGP.Foundations.Inverse
import AxiomGP.Foundations.Algebra

/-! Round 009: inducing residual correction, interpolation and low rank updates.
The checked inverse is dense in the reference; the candidate uses a rank-r
innovation system, not a second full inverse. No complexity claim for Lean. -/
namespace AxiomGP.Approximation.StructuredUpdates
open Linear
variable {n r m : Nat}

def ski (w : QMat n r) (k : QMat r r) : QMat n n :=
  mm (mm w k) (transpose w)

theorem ski_psd (w : QMat n r) (k : QMat r r) (h : IsPSD k) : IsPSD (ski w k) :=
  congruence_psd h w

theorem ski_apply (w : QMat n r) (k : QMat r r) (x : QVec n) :
    mv (ski w k) x = mv w (mv k (mv (transpose w) x)) := by
  simp [ski, mv_mm]

/-- FITC diagonal residual correction, plus optional observation noise. -/
def fitc (q : QMat n n) (residual noise : QVec n) : QMat n n :=
  madd q (diag (vadd residual noise))

theorem fitc_psd (q : QMat n n) (residual noise : QVec n) (hq : IsPSD q)
    (hr : ∀ i, 0 ≤ residual i) (hn : ∀ i, 0 ≤ noise i) : IsPSD (fitc q residual noise) :=
  psd_add hq (diag_psd _ (fun i => add_nonneg (hr i) (hn i)))

theorem fitc_diagonal (q : QMat n n) (residual noise : QVec n) (i : Fin n) :
    fitc q residual noise i i = q i i + residual i + noise i := by
  simp [fitc, madd, diag, vadd]; ring

theorem fitc_offDiagonal (q : QMat n n) (residual noise : QVec n) (i j : Fin n) (h : i ≠ j) :
    fitc q residual noise i j = q i j := by simp [fitc, madd, diag, h]

/-- Woodbury for A + U Uᵀ. A supplied inverse is checked before use, then
  the candidate is checked against the updated matrix on both sides. -/
def rankUpdate (a ainv : QMat n n) (u : QMat n r) : Option (QMat n n) := do
  let p ← checkInverse a ainv
  let z := mm p u
  let small := madd eye (mm (transpose u) z)
  let g ← Conditioning.gain small z
  checkInverse (madd a (mm u (transpose u))) (msub p (mm (mm g (transpose u)) p))

theorem rankUpdate_inverse (a ainv : QMat n n) (u : QMat n r) (b : QMat n n)
    (h : rankUpdate a ainv u = some b) :
    mm (madd a (mm u (transpose u))) b = eye ∧ mm b (madd a (mm u (transpose u))) = eye := by
  unfold rankUpdate at h
  cases hp : checkInverse a ainv with
  | none => simp [hp] at h
  | some p =>
    simp only [hp] at h
    change (do
      let g ← Conditioning.gain (madd eye (mm (transpose u) (mm p u))) (mm p u)
      checkInverse (madd a (mm u (transpose u))) (msub p (mm (mm g (transpose u)) p))) = some b at h
    cases hg : Conditioning.gain (madd eye (mm (transpose u) (mm p u))) (mm p u) with
    | none => simp [hg] at h
    | some g =>
      simp only [hg] at h
      exact checkInverse_sound _ _ _ h

/-- Trace penalty used by the Gaussian VFE objective (log-density term is separate). -/
def trace (q : QMat n n) : ℚ := ∑ i, q i i

def tracePenalty (residual : QMat n n) (noise : ℚ) : Option ℚ :=
  if 0 < noise then some (trace residual / (2 * noise)) else none

theorem tracePenalty_nonnegative (residual : QMat n n) (noise value : ℚ)
    (hr : ∀ i, 0 ≤ residual i i) (h : tracePenalty residual noise = some value) : 0 ≤ value := by
  unfold tracePenalty at h
  split at h
  next hn =>
    injection h with hv
    subst value
    exact div_nonneg (Finset.sum_nonneg (fun i _ => hr i)) (mul_nonneg (by norm_num) hn.le)
  next _ => contradiction

end AxiomGP.Approximation.StructuredUpdates
