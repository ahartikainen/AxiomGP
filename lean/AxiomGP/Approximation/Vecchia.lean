import AxiomGP.Foundations.Solve

/-! Explicit ordered predecessor sets and local conditionals. Global approximation
error, sparse scheduling and the law of the resulting factorization remain open. -/
namespace AxiomGP.Approximation.Vecchia
open Linear

structure Neighborhood (n p : Nat) where
  target : Fin n
  neighbors : Vec (Fin n) p

def Neighborhood.Valid {n p : Nat} (s : Neighborhood n p) : Prop :=
  (∀ i, s.neighbors i < s.target) ∧ (∀ i j, s.neighbors i = s.neighbors j → i = j)

instance {n p : Nat} (s : Neighborhood n p) : Decidable s.Valid := by
  unfold Neighborhood.Valid
  infer_instance

def localCov {n p : Nat} (k : Mat ℚ n n) (s : Neighborhood n p) : Mat ℚ p p :=
  fun i j => k (s.neighbors i) (s.neighbors j)

def localCross {n p : Nat} (k : Mat ℚ n n) (s : Neighborhood n p) : Vec ℚ p :=
  fun i => k (s.neighbors i) s.target

structure LocalConditional (p : Nat) where
  weights : Vec ℚ p
  variance : ℚ

def condition {n p : Nat} (k : Mat ℚ n n) (s : Neighborhood n p) : Option (LocalConditional p) :=
  if s.Valid then do
    let w ← solveVec (localCov k s) (localCross k s)
    let variance := k s.target s.target - dot w (localCross k s)
    if 0 < variance then pure ⟨w, variance⟩ else none
  else none

theorem condition_valid {n p : Nat} (k : Mat ℚ n n) (s : Neighborhood n p) (z : LocalConditional p)
    (h : condition k s = some z) : s.Valid ∧ 0 < z.variance ∧ mv (localCov k s) z.weights = localCross k s := by
  unfold condition at h
  split at h
  next hs =>
    refine ⟨hs, ?_⟩
    cases hw : solveVec (localCov k s) (localCross k s) with
    | none => simp [hw] at h
    | some w =>
      simp only [hw] at h
      change (if 0 < k s.target s.target - dot w (localCross k s) then some _ else none) = some z at h
      split at h
      next hv =>
        injection h with hz
        subst z
        exact ⟨hv, solveVec_residual _ _ _ hw⟩
      next _ => contradiction
  next _ => contradiction

/-- Assemble a precision matrix from ordered residual rows and positive inverse variances. -/
def precision {R : Type} [CommSemiring R] {n : Nat} (residual : Mat R n n) (inverseVariance : Vec R n) : Mat R n n :=
  mm (mm (transpose residual) (diag inverseVariance)) residual

theorem precision_psd {R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {n : Nat} (residual : Mat R n n) (inverseVariance : Vec R n) (h : ∀ i, 0 ≤ inverseVariance i) :
    IsPSD (precision residual inverseVariance) := by
  simpa only [precision, transpose_transpose] using congruence_psd (diag_psd inverseVariance h) (transpose residual)

end AxiomGP.Approximation.Vecchia
