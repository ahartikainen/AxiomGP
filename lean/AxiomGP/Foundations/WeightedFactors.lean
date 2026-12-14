import AxiomGP.Foundations.FiniteGaussian

/-! Weighted rectangular covariance factors. All operations are exact; a unit
weight factor is a square-root factor, while rational nonunit weights avoid
irrational roots. Concatenation is not a triangular QR compression. -/
namespace AxiomGP.FiniteGaussian
open Linear BigOperators
variable {n m r s : Nat}

def factorCov (l : QMat n r) (d : QVec r) : QMat n n := mm (mm l (diag d)) (transpose l)

def appendLoading (a : QMat n r) (b : QMat n s) : QMat n (r+s) := fun i => Fin.addCases (a i) (b i)

def appendWeights (a : QVec r) (b : QVec s) : QVec (r+s) := Fin.addCases a b

theorem factorCov_entry (a : QMat n r) (d : QVec r) (i j : Fin n) :
    factorCov a d i j = ∑ k, a i k * d k * a j k := by
  simp only [factorCov, mm, transpose]
  apply Finset.sum_congr rfl
  intro k _
  simp [diag, mul_ite]

theorem appendCov (a : QMat n r) (b : QMat n s) (d : QVec r) (e : QVec s) :
    factorCov (appendLoading a b) (appendWeights d e) = madd (factorCov a d) (factorCov b e) := by
  funext i j
  simp only [madd, factorCov_entry, Fin.sum_univ_add, appendLoading, appendWeights, Fin.addCases_left, Fin.addCases_right]

theorem transformCov (a : QMat m n) (l : QMat n r) (d : QVec r) :
    factorCov (mm a l) d = mm (mm a (factorCov l d)) (transpose a) := by
  simp [factorCov, transpose_mm, mm_assoc]

def transformFactor (x : Factor ℚ n r) (a : QMat m n) (offset : QVec m) (noise : Factor ℚ m s) :
    Factor ℚ m (r+s) :=
  ⟨vadd (mv a x.mean) offset, appendLoading (mm a x.loading) noise.loading,
    appendWeights x.variance noise.variance⟩

theorem transformFactor_cov (x : Factor ℚ n r) (a : QMat m n) (offset : QVec m) (noise : Factor ℚ m s) :
    (transformFactor x a offset noise).moments.covariance = (Moments.transform x.moments a offset noise.moments.covariance).covariance := by
  change factorCov (appendLoading (mm a x.loading) noise.loading) (appendWeights x.variance noise.variance) =
    madd (mm (mm a (factorCov x.loading x.variance)) (transpose a)) (factorCov noise.loading noise.variance)
  rw [appendCov, transformCov]

/-- Factor-only Joseph update, using an externally checked gain if available.
The output factor need not be square or triangular. The noise factor's mean is
not used (the observation offset is specified separately). -/
def josephFactor (x : Factor ℚ n r) (h : QMat m n) (noise : Factor ℚ m s) (g : QMat n m)
    (y : QVec m) (offset : QVec m) : Factor ℚ n (r+s) :=
  ⟨vadd x.mean (mv g (vsub y (vadd (mv h x.mean) offset))),
    appendLoading (mm (msub eye (mm g h)) x.loading) (mm g noise.loading), appendWeights x.variance noise.variance⟩

theorem josephFactor_cov (x : Factor ℚ n r) (h : QMat m n) (noise : Factor ℚ m s) (g : QMat n m)
    (y offset : QVec m) : (josephFactor x h noise g y offset).moments.covariance =
      Conditioning.joseph x.moments.covariance h noise.moments.covariance g := by
  change factorCov (appendLoading (mm (msub eye (mm g h)) x.loading) (mm g noise.loading))
    (appendWeights x.variance noise.variance) = _
  rw [appendCov, transformCov, transformCov]
  rfl

theorem josephFactor_psd (x : Factor ℚ n r) (h : QMat m n) (noise : Factor ℚ m s) (g : QMat n m)
    (y offset : QVec m) (hx : ∀ i, 0 ≤ x.variance i) (hn : ∀ i, 0 ≤ noise.variance i) :
    IsPSD (josephFactor x h noise g y offset).moments.covariance := by
  rw [josephFactor_cov]
  exact Conditioning.joseph_psd _ _ _ _ (factor_psd x hx) (factor_psd noise hn)

end AxiomGP.FiniteGaussian
