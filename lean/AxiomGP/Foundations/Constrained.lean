import AxiomGP.Foundations.Algebra
import AxiomGP.Foundations.Solve

/-! Equality-constrained quadratic problems, shared by intrinsic models,
universal kriging, constrained splines and precision solvers. -/
namespace AxiomGP.Constrained
open Linear
variable {n p : Nat}

structure Problem (R : Type) (n p : Nat) where
  quadraticMatrix : Mat R n n
  linearTerm : Vec R n
  constraint : Mat R p n
  rhs : Vec R p

structure Solution (R : Type) (n p : Nat) where
  primal : Vec R n
  multiplier : Vec R p

def objective {R : Type} [CommRing R] (s : Problem R n p) (x : Vec R n) : R :=
  quadratic s.quadraticMatrix x - 2 * dot x s.linearTerm

def Feasible {R : Type} [CommSemiring R] (s : Problem R n p) (x : Vec R n) : Prop :=
  mv s.constraint x = s.rhs

def Stationary {R : Type} [CommRing R] (s : Problem R n p) (z : Solution R n p) : Prop :=
  vadd (mv s.quadraticMatrix z.primal) (mv (transpose s.constraint) z.multiplier) = s.linearTerm

def Valid {R : Type} [CommRing R] (s : Problem R n p) (z : Solution R n p) : Prop :=
  Feasible s z.primal ∧ Stationary s z

/-- KKT residual is a sufficient certificate of global optimality for a PSD
quadratic objective, including a singular quadratic matrix. -/
theorem optimum_difference {R : Type} [CommRing R] (s : Problem R n p) (z : Solution R n p)
    (x : Vec R n) (hs : IsSymmetric s.quadraticMatrix) (hz : Valid s z) (hx : Feasible s x) :
    objective s x - objective s z.primal = quadratic s.quadraticMatrix (vsub x z.primal) := by
  let d := vsub x z.primal
  have he : vadd z.primal d = x := by
    funext i; simp only [vadd, vsub, d]; ring
  have hzero : mv s.constraint d = vzero := by
    unfold d
    rw [mv_sub, hx, hz.1, vsub_self]
  have hd : dot d (mv (transpose s.constraint) z.multiplier) = 0 := by
    rw [dot_mv_transpose, transpose_transpose, hzero]
    simp [dot, vzero]
  have hstat : dot d (mv s.quadraticMatrix z.primal) = dot d s.linearTerm := by
    have h := congrArg (dot d) hz.2
    rw [dot_add, hd, add_zero] at h
    exact h
  calc
    objective s x - objective s z.primal = objective s (vadd z.primal d) - objective s z.primal := by rw [he]
    _ = quadratic s.quadraticMatrix d := by
      unfold objective
      rw [quadratic_add hs, dot_mv_symmetric hs z.primal d, hstat, dot_add_left]
      ring

theorem optimal {R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (s : Problem R n p) (z : Solution R n p) (x : Vec R n)
    (hs : IsPSD s.quadraticMatrix) (hz : Valid s z) (hx : Feasible s x) :
    objective s z.primal ≤ objective s x := by
  apply sub_nonneg.mp
  rw [optimum_difference s z x hs.1 hz hx]
  exact hs.2 _

def check (s : Problem ℚ n p) (z : Solution ℚ n p) : Option (Solution ℚ n p) :=
  if (∀ i, mv s.constraint z.primal i = s.rhs i) ∧
      (∀ i, vadd (mv s.quadraticMatrix z.primal) (mv (transpose s.constraint) z.multiplier) i = s.linearTerm i)
  then some z else none

theorem check_sound (s : Problem ℚ n p) (z w : Solution ℚ n p) (h : check s z = some w) : Valid s w := by
  unfold check at h
  split at h
  next hc =>
    injection h with hw
    subst w
    exact ⟨funext hc.1, funext hc.2⟩
  next _ => contradiction

def kktMatrix (s : Problem ℚ n p) : Mat ℚ (n+p) (n+p) :=
  Fin.addCases (fun i => Fin.addCases (s.quadraticMatrix i) (fun j => s.constraint j i))
    (fun i => Fin.addCases (s.constraint i) (fun _ => 0))

def kktRhs (s : Problem ℚ n p) : Vec ℚ (n+p) := Fin.addCases s.linearTerm s.rhs

def solve (s : Problem ℚ n p) : Option (Solution ℚ n p) := do
  let z ← solveVec (kktMatrix s) (kktRhs s)
  check s ⟨fun i => z (Fin.castAdd p i), fun i => z (Fin.natAdd n i)⟩

theorem solve_valid (s : Problem ℚ n p) (z : Solution ℚ n p) (h : solve s = some z) : Valid s z := by
  unfold solve at h
  cases hs : solveVec (kktMatrix s) (kktRhs s) with
  | none => simp [hs] at h
  | some w =>
    simp only [hs] at h
    exact check_sound _ _ _ h

theorem solve_optimal (s : Problem ℚ n p) (z : Solution ℚ n p) (x : Vec ℚ n)
    (hs : IsPSD s.quadraticMatrix) (hz : solve s = some z) (hx : Feasible s x) :
    objective s z.primal ≤ objective s x := optimal s z x hs (solve_valid s z hz) hx

end AxiomGP.Constrained
