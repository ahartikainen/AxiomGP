import AxiomGP.Geostatistics.FiniteFields
import AxiomGP.Likelihoods.FiniteBayes

/-! Round 021. Categorical pathwise transforms and sequential conditional
simulation from supplied, normalized finite masses and unit uniforms. The
conditional probability provider is external. No RNG distribution or MPS
training-image consistency is assumed. -/
namespace AxiomGP.Geostatistics.Categorical
open Linear BigOperators
variable {n c : Nat}

def cdf (p : QVec c) (k : Nat) : ℚ := ∑ i : Fin c, if i.val < k then p i else 0

theorem cdf_zero (p : QVec c) : cdf p 0 = 0 := by simp [cdf]

theorem cdf_total (p : QVec c) : cdf p c = ∑ i, p i := by
  simp [cdf,Fin.is_lt]

theorem cdf_mono (p : QVec c) (hp : ∀ i, 0 ≤ p i) {a b : Nat} (h : a ≤ b) : cdf p a ≤ cdf p b := by
  unfold cdf
  apply Finset.sum_le_sum
  intro i _
  by_cases ha : i.val < a
  · have hb := lt_of_lt_of_le ha h; simp [ha,hb]
  · by_cases hb : i.val < b <;> simp [ha,hb,hp i]

def choose (p : QVec c) (u : ℚ) : Option (Fin c) :=
  if 0 ≤ u ∧ u < 1 ∧ (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 then
    (List.finRange c).find? (fun i => decide (cdf p i.val ≤ u ∧ u < cdf p (i.val+1)))
  else none

theorem choose_sound (p : QVec c) (u : ℚ) (i : Fin c) (h : choose p u = some i) :
    cdf p i.val ≤ u ∧ u < cdf p (i.val+1) := by
  unfold choose at h
  split at h
  next _ =>
    have hp := List.find?_some h
    simpa using hp
  next _ => contradiction

/-- Two latent Gaussian coordinates may be thresholded and mapped through a
user-specified lithology table. The table can combine categories arbitrarily. -/
def pluri (thresholdsA thresholdsB : List ℚ) (table : Nat → Nat → Nat) (a b : ℚ) : Nat :=
  table (Fields.category thresholdsA a) (Fields.category thresholdsB b)

theorem pluri_range (a b : List ℚ) (table : Nat → Nat → Nat) (x y : ℚ) :
    ∃ i ≤ a.length, ∃ j ≤ b.length, pluri a b table x y = table i j :=
  ⟨Fields.category a x,Fields.category_bound a x,Fields.category b y,Fields.category_bound b y,rfl⟩

def simulate (provider : List (Fin c) → QVec c) : List (Fin c) → List ℚ → Option (List (Fin c))
  | history, [] => some history
  | history, u::us => do
    let i ← choose (provider history) u
    simulate provider (history ++ [i]) us

theorem simulate_length (provider : List (Fin c) → QVec c) (history out : List (Fin c)) (us : List ℚ)
    (h : simulate provider history us = some out) : out.length = history.length+us.length := by
  induction us generalizing history with
  | nil => simp [simulate] at h; subst out; simp
  | cons u us ih =>
    simp only [simulate] at h
    cases hc : choose (provider history) u with
    | none => simp [hc] at h
    | some i =>
      simp only [hc] at h
      rw [ih (history ++ [i]) h]
      simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

end AxiomGP.Geostatistics.Categorical
