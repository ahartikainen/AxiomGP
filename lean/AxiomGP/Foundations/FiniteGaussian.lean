import AxiomGP.Foundations.Probability
import AxiomGP.Foundations.Algebra
import Mathlib.Data.Rat.BigOperators

/-! Constructive finite Gaussian parameters using a weighted Gram factor. Supports
singular covariances and exact rational execution, independently of measure theory.
The real Gaussian measure, random generator and conditional-law bridge remain separate. -/
namespace AxiomGP.FiniteGaussian
open Linear

structure Factor (R : Type) (n r : Nat) where
  mean : Vec R n
  loading : Mat R n r
  variance : Vec R r

def Factor.moments {R : Type} [CommSemiring R] {n r : Nat} (f : Factor R n r) : Moments R n :=
  ⟨f.mean, mm (mm f.loading (diag f.variance)) (transpose f.loading)⟩

theorem factor_psd {R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {n r : Nat} (f : Factor R n r) (h : ∀ i, 0 ≤ f.variance i) :
    IsPSD f.moments.covariance := congruence_psd (diag_psd f.variance h) f.loading

def checked {n r : Nat} (f : Factor ℚ n r) : Option (Moments ℚ n) :=
  if ∀ i, 0 ≤ f.variance i then some f.moments else none

theorem checked_psd {n r : Nat} (f : Factor ℚ n r) (z : Moments ℚ n)
    (h : checked f = some z) : IsPSD z.covariance := by
  unfold checked at h
  split at h
  next hv =>
    injection h with hz
    subst z
    exact factor_psd f hv
  next _ => contradiction

noncomputable def realSpec {n r : Nat} (f : Factor ℝ n r) (h : ∀ i, 0 ≤ f.variance i) : GaussianSpec n :=
  ⟨f.moments, factor_psd f h⟩

def marginal {R : Type} {n m : Nat} (x : Moments R n) (indices : Vec (Fin n) m) : Moments R m :=
  ⟨fun i => x.mean (indices i), fun i j => x.covariance (indices i) (indices j)⟩

theorem marginal_psd {R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {n m : Nat} (x : Moments R n) (indices : Vec (Fin n) m) (h : IsPSD x.covariance) :
    IsPSD (marginal x indices).covariance := principal_psd indices h

theorem marginal_compose {R : Type} {n m k : Nat} (x : Moments R n)
    (i : Vec (Fin n) m) (j : Vec (Fin m) k) :
    marginal (marginal x i) j = marginal x (fun a => i (j a)) := rfl

theorem gp_finite_consistency {X : Type} {n m : Nat} (g : GaussianProcessSpec X)
    (xs : Vec X n) (i : Vec (Fin n) m) :
    marginal (g.finiteMarginal xs).moments i = (g.finiteMarginal (fun j => xs (i j))).moments := rfl

end AxiomGP.FiniteGaussian

namespace AxiomGP.FiniteGaussian
open Linear

/-- Embed exact rational factor data in the real specification, without changing
any represented mean or covariance entries. -/
def castFactor {n r : Nat} (f : Factor ℚ n r) : Factor ℝ n r :=
  ⟨fun i => (f.mean i : ℝ), fun i j => (f.loading i j : ℝ), fun i => (f.variance i : ℝ)⟩

theorem cast_mean {n r : Nat} (f : Factor ℚ n r) (i : Fin n) :
    (castFactor f).moments.mean i = (f.moments.mean i : ℝ) := rfl

theorem cast_covariance {n r : Nat} (f : Factor ℚ n r) (i j : Fin n) :
    (castFactor f).moments.covariance i j = (f.moments.covariance i j : ℝ) := by
  simp [castFactor, Factor.moments, mm, diag, transpose, Rat.cast_sum]

noncomputable def toRealSpec {n r : Nat} (f : Factor ℚ n r) (h : ∀ i, 0 ≤ f.variance i) : GaussianSpec n :=
  realSpec (castFactor f) (fun i => by change 0 ≤ (f.variance i : ℝ); exact_mod_cast h i)

end AxiomGP.FiniteGaussian
