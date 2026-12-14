import AxiomGP.Processes.Discrete
import Mathlib.Algebra.BigOperators.Field

namespace AxiomGP.Processes.HMM
open Linear BigOperators

def normalize {n : Nat} (mass : Vec ℚ n) : Option (Vec ℚ n) :=
  let s := ∑ i, mass i
  if 0 < s ∧ (∀ i, 0 ≤ mass i) then some (fun i => mass i / s) else none

theorem normalize_mass {n : Nat} (mass p : Vec ℚ n) (h : normalize mass = some p) :
    (∑ i, p i) = 1 ∧ ∀ i, 0 ≤ p i := by
  unfold normalize at h
  dsimp only at h
  split at h
  next hs =>
    injection h with hp
    subst p
    constructor
    · rw [← Finset.sum_div]
      exact div_self (ne_of_gt hs.1)
    · intro i
      exact div_nonneg (hs.2 i) (le_of_lt hs.1)
  next _ => contradiction

def forwardStep {n : Nat} (k : MarkovKernel n) (previous likelihood : Vec ℚ n) : Option (Vec ℚ n) :=
  normalize (fun i => propagate k previous i * likelihood i)

theorem forward_mass {n : Nat} (k : MarkovKernel n) (previous likelihood p : Vec ℚ n)
    (h : forwardStep k previous likelihood = some p) : (∑ i, p i) = 1 ∧ ∀ i, 0 ≤ p i :=
  normalize_mass _ _ h

end AxiomGP.Processes.HMM
