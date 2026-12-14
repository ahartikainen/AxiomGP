import AxiomGP.Foundations.Moments

/-! A precision representation, including a separate graph sparsity predicate.
Gaussian-law semantics and intrinsic-model normalization are independent obligations. -/
namespace AxiomGP.GMRF
open Linear
structure Canonical (n : Nat) where
  precision : Mat ℚ n n
  information : Vec ℚ n

def graphCompatible {n : Nat} (q : Mat ℚ n n) (edge : Fin n → Fin n → Prop) : Prop :=
  ∀ i j, i ≠ j → ¬ edge i j → q i j = 0

def mean {n : Nat} (g : Canonical n) : Option (Vec ℚ n) := solveVec g.precision g.information

theorem mean_residual {n : Nat} (g : Canonical n) (x : Vec ℚ n) (h : mean g = some x) :
    mv g.precision x = g.information := solveVec_residual _ _ _ h

def covariance {n : Nat} (g : Canonical n) : Option (Mat ℚ n n) := inverse g.precision

def observe {n m : Nat} (g : Canonical n) (o : LinearObservation ℚ n m) (y : Vec ℚ m) : Option (Canonical n) := do
  let wh ← solve o.noise o.operator
  let wy ← solveVec o.noise (vsub y o.offset)
  pure ⟨madd g.precision (mm (transpose o.operator) wh),
    vadd g.information (mv (transpose o.operator) wy)⟩

/-- A single-site conditional moment formula for positive diagonal precision. -/
def siteConditional {n : Nat} (g : Canonical n) (i : Fin n) (others : Vec ℚ n) : Option (ℚ × ℚ) :=
  let q := g.precision i i
  if q ≤ 0 then none else
    let remainder := dot (fun j => if i = j then 0 else g.precision i j) others
    some ((g.information i - remainder) / q, 1 / q)

/-- A finite intrinsic specification explicitly exposes the null-space constraints. -/
structure IntrinsicSpec (n p : Nat) where
  precision : Mat ℝ n n
  constraint : Mat ℝ p n
  rhs : Vec ℝ p
  psd : IsPSD precision

def feasible {n p : Nat} (s : IntrinsicSpec n p) (x : Vec ℝ n) : Prop := mv s.constraint x = s.rhs

end AxiomGP.GMRF
