import AxiomGP.Foundations.Linear

/-! Cox-de Boor B-spline reference on a nondecreasing knot sequence. Half-open
support; callers may extend a finite knot sequence with repeated terminal knots.
The endpoint convention at the final knot is deliberately not changed implicitly. -/
namespace AxiomGP.Splines

def bspline (knots : Nat → ℚ) : Nat → Nat → ℚ → ℚ
  | 0, i, x => if knots i ≤ x ∧ x < knots (i+1) then 1 else 0
  | d+1, i, x =>
    let left := if knots (i+d+1) = knots i then 0 else
      (x - knots i) / (knots (i+d+1) - knots i) * bspline knots d i x
    let right := if knots (i+d+2) = knots (i+1) then 0 else
      (knots (i+d+2) - x) / (knots (i+d+2) - knots (i+1)) * bspline knots d (i+1) x
    left + right

theorem bspline_support (knots : Nat → ℚ) (hk : Monotone knots) (d i : Nat) (x : ℚ)
    (h : x < knots i ∨ knots (i+d+1) ≤ x) : bspline knots d i x = 0 := by
  induction d generalizing i with
  | zero =>
    simp only [bspline]
    split
    next hh => rcases h with h | h <;> linarith [hh.1, hh.2]
    next _ => rfl
  | succ d ih =>
    have h1 : x < knots i ∨ knots (i+d+1) ≤ x := by
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (le_trans (hk (by omega)) h)
    have h2 : x < knots (i+1) ∨ knots (i+1+d+1) ≤ x := by
      rcases h with h | h
      · exact Or.inl (lt_of_lt_of_le h (hk (by omega)))
      · exact Or.inr (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h)
    simp only [bspline, ih i h1, ih (i+1) h2, mul_zero, ite_self, add_zero]

theorem bspline_nonnegative (knots : Nat → ℚ) (hk : Monotone knots) (d i : Nat) (x : ℚ) :
    0 ≤ bspline knots d i x := by
  induction d generalizing i with
  | zero =>
    simp only [bspline]
    split <;> norm_num
  | succ d ih =>
    simp only [bspline]
    apply add_nonneg
    · split
      next _ => exact le_rfl
      next hne =>
        by_cases hx : x < knots i
        · rw [bspline_support knots hk d i x (Or.inl hx), mul_zero]
        · exact mul_nonneg (div_nonneg (sub_nonneg.mpr (le_of_not_gt hx))
            (sub_nonneg.mpr (hk (by omega)))) (ih i)
    · split
      next _ => exact le_rfl
      next hne =>
        by_cases hx : knots (i+d+2) ≤ x
        · have hs : knots (i+1+d+1) ≤ x := by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hx
          rw [bspline_support knots hk d (i+1) x (Or.inr hs), mul_zero]
        · exact mul_nonneg (div_nonneg (sub_nonneg.mpr (le_of_lt (lt_of_not_ge hx)))
            (sub_nonneg.mpr (hk (by omega)))) (ih (i+1))

end AxiomGP.Splines
