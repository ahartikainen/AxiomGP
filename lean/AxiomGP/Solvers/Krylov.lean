import AxiomGP.Foundations.Pseudoinverse
import AxiomGP.Solvers.Certificates

/-! Exact finite Krylov subspace references. The GMRES reference constructs a
power basis and minimizes residual by a rank-aware pseudoinverse. It does not
assert numerical stability of a power basis or native Arnoldi complexity.
The Galerkin reference minimizes the quadratic on a supplied trial subspace. -/
namespace AxiomGP.Solvers.Krylov
open Linear
variable {n k : Nat}

def powerApply (a : QMat n n) : Nat → QVec n → QVec n
  | 0, x => x
  | j+1, x => mv a (powerApply a j x)

def basis (a : QMat n n) (r : QVec n) (k : Nat) : QMat n k := fun i j => powerApply a j.val r i

theorem basis_first (a : QMat n n) (r : QVec n) (j : Fin k) (h : j.val = 0) :
    (fun i => basis a r k i j) = r := by funext i; simp [basis,h,powerApply]

def leastResidual (a : QMat n n) (u : QMat n k) (b x : QVec n) : Option (QVec n) := do
  let c ← Pseudoinverse.leastSquares (mm a u) (residual a b x)
  pure (vadd x (mv u c))

theorem residual_trial (a : QMat n n) (u : QMat n k) (b x : QVec n) (c : QVec k) :
    vsub (mv a (vadd x (mv u c))) b = vsub (mv (mm a u) c) (residual a b x) := by
  rw [mv_add,mv_mm]
  funext i; simp [residual,vsub,vadd]; ring

theorem leastResidual_optimal (a : QMat n n) (u : QMat n k) (b x z : QVec n)
    (h : leastResidual a u b x = some z) :
    ∃ c : QVec k, z = vadd x (mv u c) ∧ ∀ d : QVec k,
      dot (vsub (mv a z) b) (vsub (mv a z) b) ≤
      dot (vsub (mv a (vadd x (mv u d))) b) (vsub (mv a (vadd x (mv u d))) b) := by
  unfold leastResidual at h
  cases hc : Pseudoinverse.leastSquares (mm a u) (residual a b x) with
  | none => simp [hc] at h
  | some c =>
    simp only [hc] at h; injection h with hz; subst z
    refine ⟨c,rfl,fun d => ?_⟩
    rw [residual_trial,residual_trial]
    exact Pseudoinverse.leastSquares_sound _ _ _ hc d

def gmres (a : QMat n n) (b x : QVec n) (steps : Nat) : Option (QVec n) :=
  leastResidual a (basis a (residual a b x) steps) b x

theorem gmres_nonincreasing (a : QMat n n) (b x z : QVec n) (steps : Nat)
    (h : gmres a b x steps = some z) :
    dot (vsub (mv a z) b) (vsub (mv a z) b) ≤ dot (vsub (mv a x) b) (vsub (mv a x) b) := by
  obtain ⟨_,_,ho⟩ := leastResidual_optimal a (basis a (residual a b x) steps) b x z h
  simpa [mv_zero,Linear.vadd_zero] using ho vzero

def galerkin (a : QMat n n) (u : QMat n k) (b x : QVec n) : Option (QVec n) := do
  let c ← solveConsistentVec (mm (mm (transpose u) a) u) (mv (transpose u) (residual a b x))
  pure (vadd x (mv u c))

theorem galerkin_orthogonal (a : QMat n n) (u : QMat n k) (b x z : QVec n)
    (h : galerkin a u b x = some z) : mv (transpose u) (residual a b z) = vzero := by
  unfold galerkin at h
  cases hc : solveConsistentVec (mm (mm (transpose u) a) u) (mv (transpose u) (residual a b x)) with
  | none => simp [hc] at h
  | some c =>
    simp only [hc] at h; injection h with hz; subst z
    have hn := solveConsistentVec_residual _ _ _ hc
    have hr : residual a b (vadd x (mv u c)) = vsub (residual a b x) (mv a (mv u c)) := by
      unfold residual; rw [mv_add]; funext i; simp [vsub,vadd]; ring
    rw [hr,mv_sub,← mv_mm,← mv_mm,hn,vsub_self]

theorem galerkin_trial_optimal (a : QMat n n) (u : QMat n k) (b x z : QVec n)
    (ha : IsPSD a) (h : galerkin a u b x = some z) (d : QVec k) :
    energy a b z ≤ energy a b (vadd z (mv u d)) := by
  have ho := galerkin_orthogonal a u b x z h
  have he : dot (residual a b z) (mv u d) = 0 := by rw [dot_mv_transpose,ho,dot_zero_left]
  unfold energy
  rw [quadratic_shift a ha.1]
  change quadratic a z - 2*dot b z ≤ quadratic a z - 2*dot b z + quadratic a (mv u d) - 2*dot (residual a b z) (mv u d)
  rw [he]; linarith [ha.2 (mv u d)]

end AxiomGP.Solvers.Krylov
