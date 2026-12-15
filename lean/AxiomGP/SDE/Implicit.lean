import AxiomGP.SDE.Reference
import AxiomGP.Foundations.Algebra
import AxiomGP.Foundations.Solve

/-! Round 011: pathwise linear implicit Euler and additive-noise Heun.
Supplied noise increments are not a Brownian path distribution theorem. -/
namespace AxiomGP.SDE
open Linear
variable {n q : Nat}

def implicitMatrix (a : QMat n n) (dt : ℚ) : QMat n n := msub eye (mscale dt a)

def implicitEuler (a : QMat n n) (drift : QVec n) (diffusion : QMat n q)
    (x : QVec n) (dt : ℚ) (dw : QVec q) : Option (QVec n) :=
  solveVec (implicitMatrix a dt) (vadd (vadd x (vscale dt drift)) (mv diffusion dw))

theorem implicitEuler_residual (a : QMat n n) (drift : QVec n) (diffusion : QMat n q)
    (x : QVec n) (dt : ℚ) (dw : QVec q) (y : QVec n)
    (h : implicitEuler a drift diffusion x dt dw = some y) :
    mv (implicitMatrix a dt) y = vadd (vadd x (vscale dt drift)) (mv diffusion dw) :=
  solveVec_residual _ _ _ h

def additiveHeun (drift : ℚ → QVec n → QVec n) (g : QMat n q)
    (x : QVec n) (s : Increment ℚ q) : QVec n :=
  let k := drift s.time x
  let y := vadd (vadd x (vscale s.dt k)) (mv g s.dw)
  vadd (vadd x (vscale (s.dt/2) (vadd k (drift (s.time+s.dt) y)))) (mv g s.dw)

theorem additiveHeun_constant (f : QVec n) (g : QMat n q) (x : QVec n) (s : Increment ℚ q) :
    additiveHeun (fun _ _ => f) g x s = eulerMaruyama ⟨fun _ _ => f, fun _ _ => g⟩ x s := by
  funext i
  simp [additiveHeun, eulerMaruyama, vadd, vscale]
  ring

theorem additiveHeun_zero (f : ℚ → QVec n → QVec n) (g : QMat n q) (x : QVec n) (t : ℚ) :
    additiveHeun f g x ⟨t,0,vzero⟩ = x := by
  funext i
  simp [additiveHeun, mv_zero, vadd, vscale, vzero]

end AxiomGP.SDE
