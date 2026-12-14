import AxiomGP.SDE.Reference
import AxiomGP.Foundations.Algebra

/-! Brownian bridge split *reference*: the caller supplies the bridge innovation.
The conditional Gaussian bridge variance and pathwise sum are explicit. This is
not a random tree, a Brownian path measure, or an adaptive solver proof. -/
namespace AxiomGP.SDE
open Linear

structure Split (q : Nat) where
  left : Vec ℚ q
  right : Vec ℚ q
  bridgeVariance : ℚ

def splitIncrement {q : Nat} (leftDt rightDt : ℚ) (total bridge : Vec ℚ q) : Option (Split q) :=
  if 0 ≤ leftDt ∧ 0 ≤ rightDt ∧ 0 < leftDt + rightDt then
    let left := vadd (vscale (leftDt / (leftDt + rightDt)) total) bridge
    some ⟨left, vsub total left, leftDt * rightDt / (leftDt + rightDt)⟩
  else none

theorem split_sound {q : Nat} (leftDt rightDt : ℚ) (total bridge : Vec ℚ q) (s : Split q)
    (h : splitIncrement leftDt rightDt total bridge = some s) :
    vadd s.left s.right = total ∧ 0 ≤ s.bridgeVariance := by
  unfold splitIncrement at h
  split at h
  next hv =>
    injection h with hs
    subst s
    constructor
    · funext i
      simp only [vadd, vsub, vscale]
      ring
    · exact div_nonneg (mul_nonneg hv.1 hv.2.1) hv.2.2.le
  next _ => contradiction

end AxiomGP.SDE
