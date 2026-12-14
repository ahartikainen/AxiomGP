import AxiomGP.Foundations.Factorization
import Mathlib.LinearAlgebra.Matrix.Block

/-! Tie the checked LDL pivot product to the determinant, rather than merely
naming the product a determinant in likelihood diagnostics. -/
namespace AxiomGP.Linear
open BigOperators Matrix

/-- The factor certificate implies the exact determinant identity. -/
theorem ldl_det {n : Nat} (a : QMat n n) (f : LDL n) (h : f.Valid a) :
    (Matrix.of a).det = ∏ i, f.diagonal i := by
  have he : Matrix.of a = Matrix.of f.lower * Matrix.diagonal f.diagonal * (Matrix.of f.lower).transpose := by
    ext i j
    have hv := h.1 i j
    exact hv.symm
  have hl : (Matrix.of f.lower).IsLowerTriangular := by
    intro i j hij
    exact h.2.2 i j hij
  have hdet : (Matrix.of f.lower).det = 1 := by
    rw [Matrix.det_of_isLowerTriangular _ hl]
    simp [fun i => (h.2.1 i).1]
  rw [he, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_transpose, hdet, one_mul, mul_one]

end AxiomGP.Linear
