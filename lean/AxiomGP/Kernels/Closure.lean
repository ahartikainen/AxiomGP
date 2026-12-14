import AxiomGP.Kernels.Core
import AxiomGP.Foundations.MatrixBridge
import Mathlib.Analysis.Matrix.Order

/-! Kernel composition rules. PSD products use Mathlib's Schur product theorem.
Feature and pullback constructions cover multi-output, anisotropic and basis models. -/
namespace AxiomGP.Kernels
open Linear Matrix BigOperators

def scale {X R : Type} [Mul R] (a : R) (k : Kernel X R) : Kernel X R := fun x y => a * k x y

theorem scale_valid {X R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (a : R) (k : Kernel X R) (ha : 0 ≤ a) (hk : Valid k) : Valid (scale a k) := by
  intro n xs
  exact psd_scale a ha (hk n xs)

def pullback {X Y R : Type} (f : X → Y) (k : Kernel Y R) : Kernel X R := fun x y => k (f x) (f y)

theorem pullback_valid {X Y R : Type} [CommRing R] [LE R]
    (f : X → Y) (k : Kernel Y R) (hk : Valid k) : Valid (pullback f k) := by
  intro n xs
  exact hk n (fun i => f (xs i))

def product {X R : Type} [Mul R] (k l : Kernel X R) : Kernel X R := fun x y => k x y * l x y

theorem product_valid {X : Type} (k l : Kernel X ℝ) (hk : Valid k) (hl : Valid l) : Valid (product k l) := by
  intro n xs
  apply psd_from_mathlib
  exact (psd_to_mathlib (hk n xs)).hadamard (psd_to_mathlib (hl n xs))

/-- Independent latent outputs mixed by explicit loading vectors; handles any
finite set of output labels without separate scalar-GP implementations. -/
def multiOutput {X R : Type} [CommSemiring R] {p : Nat} (phi : X → Vec R p)
    (loading : Nat → Vec R p) : Kernel (X × Nat) R :=
  feature (fun x i => phi x.1 i * loading x.2 i)

theorem multiOutput_valid {X R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {p : Nat} (phi : X → Vec R p) (loading : Nat → Vec R p) : Valid (multiOutput phi loading) :=
  feature_valid _

end AxiomGP.Kernels
