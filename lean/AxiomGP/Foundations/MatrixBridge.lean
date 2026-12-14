import AxiomGP.Foundations.Algebra
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! Representation bridge shared by kernels, Gaussian laws and sparse operators. -/
namespace AxiomGP.Linear
open Matrix

/-- Our matrix is definitionally a Mathlib matrix; ensure the predicates agree. -/
theorem psd_to_mathlib {n : Nat} {a : Mat ℝ n n} (h : IsPSD a) : Matrix.PosSemidef (Matrix.of a) := by
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  refine ⟨?_, ?_⟩
  · change (Matrix.of a).conjTranspose = Matrix.of a
    ext i j
    simpa [Matrix.conjTranspose_apply] using h.1 j i
  · intro x
    simpa [Linear.quadratic, Linear.dot, Linear.mv, Matrix.mulVec, dotProduct] using h.2 x

theorem psd_from_mathlib {n : Nat} {a : Mat ℝ n n} (h : Matrix.PosSemidef (Matrix.of a)) : IsPSD a := by
  obtain ⟨hs, hp⟩ := Matrix.posSemidef_iff_dotProduct_mulVec.mp h
  refine ⟨?_, ?_⟩
  · intro i j
    have he := congrFun (congrFun hs j) i
    simpa [Matrix.conjTranspose_apply] using he
  · intro x
    simpa [Linear.quadratic, Linear.dot, Linear.mv, Matrix.mulVec, dotProduct] using hp x

end AxiomGP.Linear
