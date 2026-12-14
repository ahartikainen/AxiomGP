import AxiomGP.Foundations.Linear

/-! Pathwise reference integrators with externally supplied increments. They do not
sample Brownian paths, assert strong/weak convergence, or implement adaptive noise. -/
namespace AxiomGP.SDE
open Linear

structure Dynamics (R : Type) (n q : Nat) where
  drift : R → Vec R n → Vec R n
  diffusion : R → Vec R n → Mat R n q

structure Increment (R : Type) (q : Nat) where
  time : R
  dt : R
  dw : Vec R q

def eulerMaruyama {R : Type} [CommRing R] {n q : Nat} (f : Dynamics R n q)
    (x : Vec R n) (s : Increment R q) : Vec R n :=
  vadd (vadd x (vscale s.dt (f.drift s.time x))) (mv (f.diffusion s.time x) s.dw)

theorem euler_zero {R : Type} [CommRing R] {n q : Nat} (f : Dynamics R n q)
    (x : Vec R n) (t : R) : eulerMaruyama f x ⟨t, 0, vzero⟩ = x := by
  simp only [eulerMaruyama, mv_zero, Linear.vadd_zero]
  funext i
  simp [vadd, vscale]

def eulerPath {n q : Nat} (f : Dynamics ℚ n q) (x : Vec ℚ n) (steps : List (Increment ℚ q)) : Vec ℚ n :=
  steps.foldl (eulerMaruyama f) x

/-- Scalar commutative-noise Milstein step. Derivative of diffusion is supplied. -/
def milstein (x drift diffusion diffusionDerivative dt dw : ℚ) : ℚ :=
  x + drift * dt + diffusion * dw + diffusion * diffusionDerivative * (dw^2 - dt) / 2

theorem milstein_constant_diffusion (x f g dt dw : ℚ) : milstein x f g 0 dt dw = x + f * dt + g * dw := by
  simp [milstein]

end AxiomGP.SDE
