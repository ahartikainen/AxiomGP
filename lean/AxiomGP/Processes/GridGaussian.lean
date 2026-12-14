import AxiomGP.Processes.Discrete
import AxiomGP.Foundations.Algebra

/-! Ordered-grid independent increment covariance and stationary AR(1) parameters.
Brownian path measure, exact OU coefficient evaluation and arbitrary-grid
reordering are separate obligations. -/
namespace AxiomGP.Processes
open Linear BigOperators

def prefixLoading (n : Nat) : QMat n n := fun i j => if j ≤ i then 1 else 0

def incrementCovariance {n : Nat} (incrementVariance : QVec n) : QMat n n :=
  mm (mm (prefixLoading n) (diag incrementVariance)) (transpose (prefixLoading n))

theorem incrementCovariance_psd {n : Nat} (q : QVec n) (h : ∀ i, 0 ≤ q i) : IsPSD (incrementCovariance q) :=
  congruence_psd (diag_psd q h) (prefixLoading n)

/-- A stationary AR(1) transition specified by desired stationary moments. -/
def stationaryAR (a m v : ℚ) : Option (StateSpace.Transition ℚ 1) :=
  if |a| ≤ 1 ∧ 0 ≤ v then some (ar1 a ((1-a)*m) ((1-a^2)*v)) else none

theorem stationaryAR_preserves (a m v : ℚ) (t : StateSpace.Transition ℚ 1)
    (h : stationaryAR a m v = some t) :
    StateSpace.predict t (⟨fun _ => m, fun _ _ => v⟩ : Moments ℚ 1) = ⟨fun _ => m, fun _ _ => v⟩ := by
  unfold stationaryAR at h
  split at h
  next hv =>
    injection h with ht
    subst t
    have hm : (StateSpace.predict (ar1 a ((1-a)*m) ((1-a^2)*v)) (⟨fun _ => m, fun _ _ => v⟩ : Moments ℚ 1)).mean = fun _ => m := by
      funext i
      simp [StateSpace.predict, Moments.transform, ar1, vadd, mv, dot]
      ring
    have hp : (StateSpace.predict (ar1 a ((1-a)*m) ((1-a^2)*v)) (⟨fun _ => m, fun _ _ => v⟩ : Moments ℚ 1)).covariance = fun _ _ => v := by
      funext i j
      simp [StateSpace.predict, Moments.transform, ar1, madd, mm, transpose]
      ring
    cases he : StateSpace.predict (ar1 a ((1-a)*m) ((1-a^2)*v)) (⟨fun _ => m, fun _ _ => v⟩ : Moments ℚ 1)
    simp_all
  next _ => contradiction

end AxiomGP.Processes
