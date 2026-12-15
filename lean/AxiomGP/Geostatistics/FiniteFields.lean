import AxiomGP.Kernels.Core
import AxiomGP.Processes.HMM

/-! Round 010: categorical threshold maps and disconnected-domain kernels.
The finite transformations deliberately do not assert a categorical posterior
sampler or the Gaussian law of a transformed non-Gaussian field. -/
namespace AxiomGP.Geostatistics.Fields
open Linear BigOperators

def barrier {X C R : Type} [DecidableEq C] [Zero R] (region : X → C)
    (k : Kernels.Kernel X R) : Kernels.Kernel X R := fun x y => if region x = region y then k x y else 0

theorem barrier_symm {X C R : Type} [DecidableEq C] [Zero R] (region : X → C)
    (k : Kernels.Kernel X R) (h : ∀ x y, k x y = k y x) :
    ∀ x y, barrier region k x y = barrier region k y x := by
  intro x y
  by_cases hxy : region x = region y
  · simp [barrier, hxy, h x y]
  · simp [barrier, hxy, Ne.symm hxy]

def category (thresholds : List ℚ) (x : ℚ) : Nat := (thresholds.filter (fun t => decide (t ≤ x))).length

theorem category_bound (thresholds : List ℚ) (x : ℚ) : category thresholds x ≤ thresholds.length :=
  List.length_filter_le _ _

def composition {n : Nat} (positiveScores : QVec n) : Option (QVec n) :=
  Processes.HMM.normalize positiveScores

theorem composition_simplex {n : Nat} (scores result : QVec n) (h : composition scores = some result) :
    (∑ i, result i) = 1 ∧ ∀ i, 0 ≤ result i := Processes.HMM.normalize_mass _ _ h

end AxiomGP.Geostatistics.Fields
