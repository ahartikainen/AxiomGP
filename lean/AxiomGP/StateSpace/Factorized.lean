import AxiomGP.StateSpace.Linear
import AxiomGP.Foundations.Factorization

/-! A checked factorized reference update using Joseph covariance and refactorization.
This is not a direct QR square-root filter and is deliberately named accordingly. -/
namespace AxiomGP.StateSpace.Factorized
open Linear
structure FilteredFactor (n : Nat) where
  mean : Vec ℚ n
  covariance : LDL n

def moments {n : Nat} (x : FilteredFactor n) : Moments ℚ n := ⟨x.mean, x.covariance.reconstruct⟩

def update {n m : Nat} (x : Moments ℚ n) (o : LinearObservation ℚ n m) (y : Vec ℚ m) :
    Option (FilteredFactor n) := do
  let z ← Conditioning.condition x o y
  let cov := Conditioning.joseph x.covariance o.operator o.noise z.gain
  let factor ← ldl cov
  pure ⟨z.posterior.mean, factor⟩

end AxiomGP.StateSpace.Factorized

namespace AxiomGP.StateSpace.Factorized
open Linear

/-- A successful update certifies the factor of the actual Joseph covariance,
not just the existence of an unrelated positive factor. -/
theorem update_sound {n m : Nat} (x : Moments ℚ n) (o : LinearObservation ℚ n m)
    (y : Vec ℚ m) (f : FilteredFactor n) (h : update x o y = some f) :
    ∃ z, Conditioning.condition x o y = some z ∧ f.mean = z.posterior.mean ∧
      f.covariance.Valid (Conditioning.joseph x.covariance o.operator o.noise z.gain) := by
  unfold update at h
  cases hz : Conditioning.condition x o y with
  | none => simp [hz] at h
  | some z =>
    rw [hz] at h
    change (ldl (Conditioning.joseph x.covariance o.operator o.noise z.gain) >>=
      fun factor => some (⟨z.posterior.mean, factor⟩ : FilteredFactor n)) = some f at h
    cases hf : ldl (Conditioning.joseph x.covariance o.operator o.noise z.gain) with
    | none => simp [hf] at h
    | some l =>
      rw [hf] at h
      change some (⟨z.posterior.mean, l⟩ : FilteredFactor n) = some f at h
      injection h with he
      subst f
      exact ⟨z, rfl, rfl, ldl_sound _ _ hf⟩

theorem update_psd {n m : Nat} (x : Moments ℚ n) (o : LinearObservation ℚ n m)
    (y : Vec ℚ m) (f : FilteredFactor n) (h : update x o y = some f) :
    IsPSD (moments f).covariance := by
  obtain ⟨z, _, _, hv⟩ := update_sound x o y f h
  exact congruence_psd (diag_psd f.covariance.diagonal (fun i => le_of_lt (hv.2.1 i).2)) f.covariance.lower

end AxiomGP.StateSpace.Factorized
