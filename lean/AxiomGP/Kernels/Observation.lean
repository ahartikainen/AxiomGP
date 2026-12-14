import AxiomGP.Kernels.Core
import AxiomGP.Foundations.Algebra

/-! Finite linear observation functionals of a common latent kernel. Point,
weighted block, derivative-stencil and multi-resolution observations share
this code; a finite difference is not an exact differential observation. -/
namespace AxiomGP.Kernels
open Linear

def observationGram {X R : Type} [CommSemiring R] {n m : Nat} (k : Kernel X R) (xs : Vec X n)
    (a : Mat R m n) : Mat R m m := mm (mm a (gram k xs)) (transpose a)

def observationCross {X R : Type} [CommSemiring R] {n m p : Nat} (k : Kernel X R) (xs : Vec X n)
    (a : Mat R m n) (b : Mat R p n) : Mat R m p := mm (mm a (gram k xs)) (transpose b)

theorem observationGram_psd {X R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {n m : Nat} (k : Kernel X R) (xs : Vec X n) (a : Mat R m n) (hk : Valid k) :
    IsPSD (observationGram k xs a) := congruence_psd (hk n xs) a

theorem observationGram_compose {X R : Type} [CommSemiring R] {n m p : Nat} (k : Kernel X R) (xs : Vec X n)
    (a : Mat R m n) (b : Mat R p m) :
    observationGram k xs (mm b a) = mm (mm b (observationGram k xs a)) (transpose b) := by
  simp [observationGram, transpose_mm, mm_assoc]

theorem observationGram_selection {X R : Type} [CommSemiring R] {n m : Nat} (k : Kernel X R) (xs : Vec X n)
    (indices : Vec (Fin n) m) : observationGram k xs (select indices) = gram k (fun i => xs (indices i)) :=
  select_congruence indices (gram k xs)

theorem observationCross_transpose {X R : Type} [CommSemiring R] {n m p : Nat}
    (k : Kernel X R) (xs : Vec X n) (a : Mat R m n) (b : Mat R p n) (hk : IsSymmetric (gram k xs)) :
    transpose (observationCross k xs a b) = observationCross k xs b a := by
  simp [observationCross, transpose_mm, transpose_transpose, transpose_of_symmetric hk, mm_assoc]

end AxiomGP.Kernels
