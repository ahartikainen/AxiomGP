import AxiomGP.Foundations.Algebra
import AxiomGP.Foundations.Solve

/-! Hierarchical off-diagonal low-rank block application. This single split
is a reusable HODLR/FMM-style operator primitive with exact dense equivalence.
No claim is made about rank compression or expansion error. -/
namespace AxiomGP.Structured.Blocks
open Linear BigOperators
variable {n m r : Nat}

def blockMatrix (a : QMat n n) (b : QMat m m) (u : QMat n r) (v : QMat m r) : QMat (n+m) (n+m) :=
  Fin.addCases (fun i => Fin.addCases (a i) (mm u (transpose v) i))
    (fun i => Fin.addCases (mm v (transpose u) i) (b i))

def blockApply (a : QMat n n) (b : QMat m m) (u : QMat n r) (v : QMat m r) (x : QVec n) (y : QVec m) : QVec (n+m) :=
  Fin.addCases (vadd (mv a x) (mv u (mv (transpose v) y)))
    (vadd (mv v (mv (transpose u) x)) (mv b y))

theorem blockApply_dense (a : QMat n n) (b : QMat m m) (u : QMat n r) (v : QMat m r) (x : QVec n) (y : QVec m) :
    blockApply a b u v x y = mv (blockMatrix a b u v) (Fin.addCases x y) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp only [blockApply,blockMatrix,Fin.addCases_left,mv,dot,Fin.sum_univ_add,Fin.addCases_right,vadd]
    change mv a x i + mv u (mv (transpose v) y) i = mv a x i + mv (mm u (transpose v)) y i
    rw [mv_mm]
  · simp only [blockApply,blockMatrix,Fin.addCases_right,mv,dot,Fin.sum_univ_add,Fin.addCases_left,vadd]
    change mv v (mv (transpose u) x) i + mv b y i = mv (mm v (transpose u)) x i + mv b y i
    rw [mv_mm]

/-- Circulant convolution (quadratic reference, not an FFT). -/
def circulant (c : QVec n) : QMat n n := fun i j => c (i-j)
def circularConvolution (c x : QVec n) : QVec n := fun i => ∑ j, c (i-j)*x j

theorem circularConvolution_dense (c x : QVec n) : circularConvolution c x = mv (circulant c) x := rfl

/-- Real block form of a complex shift (A - (a+ib) I)(x+iy). -/
def shiftedReal (a b : ℚ) (k : QMat n n) (x y : QVec n) : QVec (n+n) :=
  let d := msub k (mscale a eye)
  Fin.addCases (vadd (mv d x) (vscale b y)) (vsub (mv d y) (vscale b x))

def shiftMatrix (a b : ℚ) (k : QMat n n) : QMat (n+n) (n+n) :=
  let d := msub k (mscale a eye)
  Fin.addCases (fun i => Fin.addCases (d i) (mscale b eye i))
    (fun i => Fin.addCases (mscale (-b) eye i) (d i))

def shiftedSolve (a b : ℚ) (k : QMat n n) (real imag : QVec n) : Option (QVec (n+n)) :=
  solveVec (shiftMatrix a b k) (Fin.addCases real imag)

theorem shiftedSolve_residual (a b : ℚ) (k : QMat n n) (re im : QVec n) (z : QVec (n+n))
    (h : shiftedSolve a b k re im = some z) : mv (shiftMatrix a b k) z = Fin.addCases re im := solveVec_residual _ _ _ h
end AxiomGP.Structured.Blocks
