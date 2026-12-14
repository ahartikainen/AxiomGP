import AxiomGP.StateSpace.Linear

namespace AxiomGP.Processes
open Linear StateSpace BigOperators

def ar1 (a drift variance : ℚ) : Transition ℚ 1 :=
  ⟨fun _ _ => a, fun _ => drift, fun _ _ => variance⟩

def randomWalk (variance : ℚ) : Transition ℚ 1 := ar1 1 0 variance

def brownianBridge (t s horizon : ℚ) : ℚ := min t s - t * s / horizon

theorem bridge_left (s horizon : ℚ) (hs : 0 ≤ s) : brownianBridge 0 s horizon = 0 := by
  simp [brownianBridge, min_eq_left hs]

theorem bridge_right (s horizon : ℚ) (hs : s ≤ horizon) (ht : horizon ≠ 0) :
    brownianBridge horizon s horizon = 0 := by
  simp [brownianBridge, min_eq_right hs, mul_comm horizon s, ht]

/-- A finite-state Markov transition is row stochastic. -/
structure MarkovKernel (n : Nat) where
  transition : Mat ℚ n n
  nonnegative : ∀ i j, 0 ≤ transition i j
  rowMass : ∀ i, (∑ j, transition i j) = 1

def propagate {n : Nat} (k : MarkovKernel n) (mass : Vec ℚ n) : Vec ℚ n := mv (transpose k.transition) mass

theorem propagate_mass {n : Nat} (k : MarkovKernel n) (mass : Vec ℚ n) :
    (∑ j, propagate k mass j) = ∑ i, mass i := by
  simp only [propagate, mv, dot, transpose]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_mul, k.rowMass, one_mul]

theorem propagate_nonnegative {n : Nat} (k : MarkovKernel n) (mass : Vec ℚ n) (h : ∀ i, 0 ≤ mass i) :
    ∀ i, 0 ≤ propagate k mass i := by
  intro i
  unfold propagate mv dot transpose
  exact Finset.sum_nonneg (fun j _ => mul_nonneg (k.nonnegative j i) (h j))

end AxiomGP.Processes
