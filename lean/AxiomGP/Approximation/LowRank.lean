import AxiomGP.Foundations.Moments

namespace AxiomGP.Approximation
open Linear

/-- A factor representation can be dense, low rank, a Fourier basis, or a spline basis. -/
def basisCovariance {R : Type} [CommSemiring R] {n p : Nat} (basis : Mat R n p) : Mat R n n :=
  mm basis (transpose basis)

theorem basis_psd {R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {n p : Nat} (basis : Mat R n p) : IsPSD (basisCovariance basis) := gram_psd basis

structure InducingResult (n p : Nat) where
  gain : Mat ℚ n p
  lowRank : Mat ℚ n n
  residual : Mat ℚ n n

/-- Nyström/inducing-point covariance decomposition. Not a variational objective. -/
def inducing {n p : Nat} (knn : Mat ℚ n n) (knm : Mat ℚ n p) (kmm : Mat ℚ p p) :
    Option (InducingResult n p) := do
  let gain ← Conditioning.gain kmm knm
  let lowRank := mm gain (transpose knm)
  pure ⟨gain, lowRank, msub knn lowRank⟩

theorem inducing_reconstruct {n p : Nat} (knn : Mat ℚ n n) (knm : Mat ℚ n p) (kmm : Mat ℚ p p)
    (z : InducingResult n p) (h : inducing knn knm kmm = some z) : madd z.lowRank z.residual = knn := by
  unfold inducing at h
  cases hg : Conditioning.gain kmm knm with
  | none => simp [hg] at h
  | some g =>
    simp only [hg] at h
    injection h with hz
    subst z
    funext i j
    simp only [madd, msub]
    ring

end AxiomGP.Approximation
