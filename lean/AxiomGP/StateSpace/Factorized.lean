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
