import AxiomGP.Foundations.Linear
import AxiomGP.Kernels.Core

/-! Structure-preserving entry formulas; dense expansion is the initial reference.
Fast Toeplitz, Kronecker and semiseparable factorizations remain independent tasks. -/
namespace AxiomGP.Structured
open Linear

def toeplitz {R : Type} {n : Nat} (lags : Nat → R) : Mat R n n :=
  fun i j => lags (max i.val j.val - min i.val j.val)

theorem toeplitz_symm {R : Type} {n : Nat} (lags : Nat → R) : IsSymmetric (toeplitz (n := n) lags) := by
  intro i j
  simp [toeplitz, max_comm i.val j.val, min_comm i.val j.val]

def kronEntry {R : Type} [Mul R] {n m p q : Nat} (a : Mat R n m) (b : Mat R p q)
    (i : Fin n × Fin p) (j : Fin m × Fin q) : R := a i.1 j.1 * b i.2 j.2

theorem kron_transpose_entry {R : Type} [Mul R] {n m p q : Nat} (a : Mat R n m) (b : Mat R p q)
    (i : Fin n × Fin p) (j : Fin m × Fin q) :
    kronEntry a b i j = kronEntry (transpose a) (transpose b) j i := rfl

/-- Symmetric semiseparable entry representation. PSD is not implied by symmetry. -/
def semiseparable {R : Type} [CommSemiring R] {n p : Nat}
    (d : Vec R n) (u v : Mat R n p) : Mat R n n := fun i j =>
  if i = j then d i else if i < j then dot (u i) (v j) else dot (u j) (v i)

theorem semiseparable_symm {R : Type} [CommSemiring R] {n p : Nat}
    (d : Vec R n) (u v : Mat R n p) : IsSymmetric (semiseparable d u v) := by
  intro i j
  rcases lt_trichotomy i j with hij | hij | hij
  · simp [semiseparable, hij, ne_of_lt hij, ne_of_gt hij, not_lt_of_ge (le_of_lt hij)]
  · subst j; rfl
  · simp [semiseparable, hij, ne_of_lt hij, ne_of_gt hij, not_lt_of_ge (le_of_lt hij)]

end AxiomGP.Structured
