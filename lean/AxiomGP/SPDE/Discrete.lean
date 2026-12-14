import AxiomGP.Splines.Penalties

/-! Finite discrete operator construction only. Continuous SPDE and mesh convergence
are not established by a finite-dimensional PSD proof. -/
namespace AxiomGP.SPDE
open Linear

def precisionFromFactor {R : Type} [CommSemiring R] {n p : Nat} (a : Mat R p n) : Mat R n n :=
  mm (transpose a) a

theorem precision_psd {R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {n p : Nat}
    (a : Mat R p n) : IsPSD (precisionFromFactor a) := Splines.penalty_psd a

/-- A 1D Dirichlet second-difference stencil on interior points, zero outside. -/
def negativeLaplacian (n : Nat) (invSpacingSquared : ℚ) : Mat ℚ n n := fun i j =>
  if i = j then 2 * invSpacingSquared
  else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -invSpacingSquared else 0

theorem laplacian_symm (n : Nat) (s : ℚ) : IsSymmetric (negativeLaplacian n s) := by
  intro i j
  simp [negativeLaplacian, eq_comm (a := i) (b := j), or_comm]

def shiftedOperator (n : Nat) (kappaSquared invSpacingSquared : ℚ) : Mat ℚ n n :=
  madd (diag (fun _ => kappaSquared)) (negativeLaplacian n invSpacingSquared)

def discretePrecision (n : Nat) (kappaSquared invSpacingSquared : ℚ) : Mat ℚ n n :=
  precisionFromFactor (shiftedOperator n kappaSquared invSpacingSquared)

theorem discrete_precision_psd (n : Nat) (k h : ℚ) : IsPSD (discretePrecision n k h) :=
  precision_psd (shiftedOperator n k h)

end AxiomGP.SPDE
