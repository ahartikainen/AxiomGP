import AxiomGP.Geostatistics.CategoricalSimulation

/-! Finite empirical conditional fields. Absent training patterns are rejected
rather than silently replacing the conditional law with a marginal. -/
namespace AxiomGP.Geostatistics.Empirical
open Linear BigOperators
variable {p c n : Nat}
structure Sample (p c : Nat) where
  pattern : Vec (Fin c) p
  target : Fin c

def patternMatches (query : Vec (Fin c) p) (s : Sample p c) : Bool :=
  decide (∀ i, query i = s.pattern i)
def count (bank : List (Sample p c)) (query : Vec (Fin c) p) (k : Fin c) : ℚ :=
  ((bank.filter (fun s => patternMatches query s && s.target == k)).length : ℚ)
def conditional (bank : List (Sample p c)) (query : Vec (Fin c) p) : Option (QVec c) :=
  Processes.HMM.normalize (count bank query)
theorem conditional_simplex (bank : List (Sample p c)) (query : Vec (Fin c) p) (z : QVec c)
    (h : conditional bank query = some z) : (∑ i, z i) = 1 ∧ ∀ i, 0 ≤ z i :=
  Processes.HMM.normalize_mass _ _ h

def sample (bank : List (Sample p c)) (query : Vec (Fin c) p) (u : ℚ) : Option (Fin c) := do
  let masses ← conditional bank query
  Categorical.choose masses u
theorem sample_supported (bank : List (Sample p c)) (query : Vec (Fin c) p) (u : ℚ) (i : Fin c)
    (h : sample bank query u = some i) : ∃ z, conditional bank query = some z ∧
    Categorical.cdf z i.val ≤ u ∧ u < Categorical.cdf z (i.val+1) := by
  unfold sample at h
  cases hz : conditional bank query with
  | none => simp [hz] at h
  | some z =>
    simp only [hz] at h
    exact ⟨z,rfl,Categorical.choose_sound _ _ _ h⟩

/-- Finite excursion set and block maximum distribution under finite masses. -/
def excursion (x : QVec n) (threshold : ℚ) : Finset (Fin n) :=
  Finset.univ.filter (fun i => threshold ≤ x i)
theorem excursion_membership (x : QVec n) (t : ℚ) (i : Fin n) :
    i ∈ excursion x t ↔ t ≤ x i := by simp [excursion]
theorem excursion_antitone (x : QVec n) (s t : ℚ) (h : s ≤ t) :
    excursion x t <= excursion x s := by
  intro i hi
  exact (excursion_membership x s i).2 (le_trans h ((excursion_membership x t i).1 hi))

def eventMass (p : QVec n) (event : Fin n → Bool) : ℚ := ∑ i, if event i then p i else 0
theorem eventMass_bounds (p : QVec n) (event : Fin n → Bool) (hp : ∀ i, 0 ≤ p i)
    (hs : (∑ i, p i) = 1) : 0 ≤ eventMass p event ∧ eventMass p event ≤ 1 := by
  unfold eventMass
  constructor
  · apply Finset.sum_nonneg
    intro i _; split <;> simp [hp i]
  · rw [← hs]
    apply Finset.sum_le_sum
    intro i _; split <;> simp [hp i]
def maximumCDF (p : QVec n) (values : QMat n c) (threshold : ℚ) : ℚ :=
  eventMass p (fun i => decide (∀ j, values i j ≤ threshold))
theorem maximumCDF_bounds (p : QVec n) (values : QMat n c) (t : ℚ)
    (hp : ∀ i, 0 ≤ p i) (hs : (∑ i, p i) = 1) :
    0 ≤ maximumCDF p values t ∧ maximumCDF p values t ≤ 1 := eventMass_bounds _ _ hp hs

def categoricalExpectation (p values : QVec c) : ℚ := dot p values
theorem categoricalExpectation_bounds (p values : QVec c) (lo hi : ℚ)
    (hp : ∀ i, 0 ≤ p i) (hs : (∑ i, p i) = 1) (hv : ∀ i, lo ≤ values i ∧ values i ≤ hi) :
    lo ≤ categoricalExpectation p values ∧ categoricalExpectation p values ≤ hi := by
  have hleft : lo = ∑ i, p i * lo := by rw [← Finset.sum_mul,hs,one_mul]
  have hright : hi = ∑ i, p i * hi := by rw [← Finset.sum_mul,hs,one_mul]
  constructor
  · rw [hleft]; unfold categoricalExpectation dot
    exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hv i).1 (hp i))
  · rw [hright]; unfold categoricalExpectation dot
    exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hv i).2 (hp i))
end AxiomGP.Geostatistics.Empirical
