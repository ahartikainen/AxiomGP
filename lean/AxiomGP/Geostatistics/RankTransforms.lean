import AxiomGP.Geostatistics.Empirical

/-! Totality of normalized finite inverse-CDF sampling, and finite empirical
probability-score transforms. Inverse-normal quantile evaluation and the
continuous copula law remain distinct mathematical obligations. -/
namespace AxiomGP.Geostatistics.RankTransforms
open Linear BigOperators
variable {c n : Nat}

theorem bin_exists (p : QVec c) (u : ℚ) (hu : 0 ≤ u) (hv : u < 1)
    (hs : (∑ i, p i)=1) : ∃ i : Fin c, Categorical.cdf p i.val ≤ u ∧ u < Categorical.cdf p (i.val+1) := by
  by_contra hn
  have hstep (k : Nat) (hk : k ≤ c) : Categorical.cdf p k ≤ u := by
    induction k with
    | zero => rw [Categorical.cdf_zero]; exact hu
    | succ k ih =>
      have hlt : k < c := by omega
      have hl := ih (by omega)
      by_contra h
      exact hn ⟨⟨k,hlt⟩,hl,lt_of_not_ge h⟩
  have h := hstep c le_rfl
  rw [Categorical.cdf_total,hs] at h
  exact (not_le_of_gt hv) h

theorem choose_complete (p : QVec c) (u : ℚ) (hu : 0 ≤ u) (hv : u < 1)
    (hp : ∀ i, 0 ≤ p i) (hs : (∑ i, p i)=1) : ∃ i, Categorical.choose p u = some i := by
  unfold Categorical.choose
  rw [if_pos ⟨hu,hv,hp,hs⟩]
  obtain ⟨i,hi⟩ := bin_exists p u hu hv hs
  cases hz : (List.finRange c).find? (fun i => decide (Categorical.cdf p i.val ≤ u ∧ u < Categorical.cdf p (i.val+1))) with
  | none =>
    have hf := List.find?_eq_none.mp hz i (by simp)
    simp [hi] at hf
  | some j => exact ⟨j,rfl⟩

def midrank (bank : List ℚ) (x : ℚ) : Option ℚ :=
  if bank.length = 0 then none else
    some ((((bank.filter (fun y => y < x)).length : ℚ) +
      ((bank.filter (fun y => y ≤ x)).length : ℚ))/(2*(bank.length:ℚ)))

theorem midrank_bounds (bank : List ℚ) (x z : ℚ) (h : midrank bank x = some z) : 0 ≤ z ∧ z ≤ 1 := by
  unfold midrank at h
  split at h
  next _ => contradiction
  next hn =>
    injection h with hz; subst z
    have hl : ((bank.filter (fun y => y < x)).length : ℚ) ≤ (bank.length:ℚ) := by exact_mod_cast List.length_filter_le _ bank
    have hr : ((bank.filter (fun y => y ≤ x)).length : ℚ) ≤ (bank.length:ℚ) := by exact_mod_cast List.length_filter_le _ bank
    have hd : 0 < 2*(bank.length:ℚ) := by positivity
    refine ⟨div_nonneg (by positivity) hd.le,?_⟩
    apply (div_le_iff₀ hd).2
    linarith

/-- Finite normal-score / copula lookup: the supplied quantile table is ordered
and each index is explicit. No claim about inverse normal approximation. -/
def orderedTransform (table : QVec n) (i : Fin n) : ℚ := table i

theorem orderedTransform_mono (table : QVec n) (h : Monotone table) {i j : Fin n} (hij : i ≤ j) :
    orderedTransform table i ≤ orderedTransform table j := h hij
end AxiomGP.Geostatistics.RankTransforms
