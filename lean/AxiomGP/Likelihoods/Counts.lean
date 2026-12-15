import AxiomGP.Likelihoods.FiniteBayes
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp

/-! Exact finite-support Poisson probabilities and ordinal/censor events.
Poisson weights omit the common exponential factor; normalization explicitly
conditions on a finite support, so this is not the infinite-support mass. -/
namespace AxiomGP.Likelihoods.Counts
open Linear BigOperators
variable {n : Nat}

def poissonWeight (rate : ℚ) (k : Nat) : ℚ := rate^k/(k.factorial:ℚ)

theorem poissonWeight_nonnegative (rate : ℚ) (k : Nat) (h : 0 ≤ rate) : 0 ≤ poissonWeight rate k := by
  exact div_nonneg (pow_nonneg h _) (by positivity)

theorem poissonWeight_ratio (rate : ℚ) (k : Nat) :
    poissonWeight rate (k+1) * ((k:ℚ)+1) = rate*poissonWeight rate k := by
  unfold poissonWeight
  rw [Nat.factorial_succ,pow_succ]
  push_cast
  have h : (k.factorial:ℚ) ≠ 0 := by positivity
  have hk : (k:ℚ)+1 ≠ 0 := by positivity
  field_simp

def truncatedPoisson (n : Nat) (rate : ℚ) : Option (QVec n) :=
  if rate < 0 then none else Processes.HMM.normalize (fun i => poissonWeight rate i.val)

theorem truncatedPoisson_simplex (rate : ℚ) (p : QVec n) (h : truncatedPoisson n rate = some p) :
    (∑ i, p i) = 1 ∧ ∀ i, 0 ≤ p i := by
  unfold truncatedPoisson at h
  split at h
  next _ => contradiction
  next _ => exact Processes.HMM.normalize_mass _ _ h

def censoredMass (p : QVec n) (lo hi : Nat) : ℚ := ∑ i, if lo ≤ i.val ∧ i.val < hi then p i else 0

theorem censoredMass_bounds (p : QVec n) (lo hi : Nat) (hp : ∀ i, 0 ≤ p i) (hs : (∑ i, p i)=1) :
    0 ≤ censoredMass p lo hi ∧ censoredMass p lo hi ≤ 1 := by
  unfold censoredMass
  constructor
  · apply Finset.sum_nonneg; intro i _; split <;> simp [hp i]
  · rw [← hs]; apply Finset.sum_le_sum; intro i _; split <;> simp [hp i]
end AxiomGP.Likelihoods.Counts
