import AxiomGP.StateSpace.Linear
import AxiomGP.Foundations.ConditioningIdentities
import AxiomGP.Foundations.FiniteGaussian

/-! Partial observation updates without changing the state dimension or treating
missing entries as zeros. The observation covariance is selected on both axes,
so correlated measurement noise is preserved. -/
namespace AxiomGP.StateSpace
open Linear

def selectObservation {R : Type} {n m k : Nat} (o : LinearObservation R n m) (indices : Vec (Fin m) k) :
    LinearObservation R n k :=
  ⟨fun i j => o.operator (indices i) j, fun i => o.offset (indices i), fun i j => o.noise (indices i) (indices j)⟩

theorem selectObservation_psd {R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {n m k : Nat} (o : LinearObservation R n m) (indices : Vec (Fin m) k) (h : IsPSD o.noise) :
    IsPSD (selectObservation o indices).noise := principal_psd indices h

theorem selectObservation_compose {R : Type} {n m k l : Nat} (o : LinearObservation R n m)
    (i : Vec (Fin m) k) (j : Vec (Fin k) l) :
    selectObservation (selectObservation o i) j = selectObservation o (fun a => i (j a)) := rfl

def filterSelected {n m k : Nat} (x : Moments ℚ n) (t : Transition ℚ n) (o : LinearObservation ℚ n m)
    (indices : Vec (Fin m) k) (y : QVec k) : Option (Filtered n) :=
  filterOne x ⟨t, selectObservation o indices, some y⟩

theorem filterSelected_psd {n m k : Nat} (x : Moments ℚ n) (t : Transition ℚ n)
    (o : LinearObservation ℚ n m) (indices : Vec (Fin m) k) (y : QVec k) (f : Filtered n)
    (hx : IsPSD x.covariance) (ht : IsPSD t.noise) (ho : IsPSD o.noise)
    (h : filterSelected x t o indices y = some f) : IsPSD f.predicted.covariance ∧ IsPSD f.filtered.covariance := by
  unfold filterSelected filterOne at h
  simp only at h
  cases hc : Conditioning.condition (predict t x) (selectObservation o indices) y with
  | none => simp [hc] at h
  | some z =>
    simp [hc] at h
    subst f
    exact ⟨predict_psd t x hx ht, Conditioning.condition_psd _ _ _ _ (predict_psd t x hx ht)
      (selectObservation_psd o indices ho) hc⟩

end AxiomGP.StateSpace
