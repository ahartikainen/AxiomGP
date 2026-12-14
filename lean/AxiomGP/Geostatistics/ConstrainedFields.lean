import AxiomGP.Foundations.Constrained

/-! Convex quadratic field estimation under finite linear inequalities A x ≤ b.
The certificate checker accepts candidate solutions from any solver (including
AxiomAD). This is a MAP/optimization reference, not a truncated Gaussian sampler. -/
namespace AxiomGP.ConstrainedFields
open Linear BigOperators
variable {n p : Nat}

def Feasible (s : Constrained.Problem ℚ n p) (x : QVec n) : Prop := ∀ i, mv s.constraint x i ≤ s.rhs i

def Valid (s : Constrained.Problem ℚ n p) (z : Constrained.Solution ℚ n p) : Prop :=
  Feasible s z.primal ∧ (∀ i, 0 ≤ z.multiplier i) ∧
  (∀ i, z.multiplier i * (mv s.constraint z.primal i - s.rhs i) = 0) ∧ Constrained.Stationary s z

def check (s : Constrained.Problem ℚ n p) (z : Constrained.Solution ℚ n p) : Option (Constrained.Solution ℚ n p) :=
  if (∀ i, mv s.constraint z.primal i ≤ s.rhs i) ∧ (∀ i, 0 ≤ z.multiplier i) ∧
    (∀ i, z.multiplier i * (mv s.constraint z.primal i - s.rhs i) = 0) ∧
    (∀ i, vadd (mv s.quadraticMatrix z.primal) (mv (transpose s.constraint) z.multiplier) i = s.linearTerm i)
  then some z else none

theorem check_sound (s : Constrained.Problem ℚ n p) (z w : Constrained.Solution ℚ n p)
    (h : check s z = some w) : Valid s w := by
  unfold check at h
  split at h
  next hv =>
    injection h with hz
    subst w
    exact ⟨hv.1,hv.2.1,hv.2.2.1,funext hv.2.2.2⟩
  next _ => contradiction

theorem optimal (s : Constrained.Problem ℚ n p) (z : Constrained.Solution ℚ n p) (x : QVec n)
    (hs : IsPSD s.quadraticMatrix) (hz : Valid s z) (hx : Feasible s x) :
    Constrained.objective s z.primal ≤ Constrained.objective s x := by
  let d := vsub x z.primal
  have he : vadd z.primal d = x := by funext i; simp [vadd,vsub,d]
  have hd : dot d (mv (transpose s.constraint) z.multiplier) ≤ 0 := by
    rw [dot_mv_transpose, transpose_transpose]
    change dot (mv s.constraint (vsub x z.primal)) z.multiplier ≤ 0
    rw [mv_sub]
    unfold dot
    apply Finset.sum_nonpos
    intro i _
    have hp := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hx i)) (hz.2.1 i)
    have hcomp := hz.2.2.1 i
    simp only [vsub]
    nlinarith [hp,hcomp]
  have hstat := congrArg (dot d) hz.2.2.2
  rw [dot_add] at hstat
  have hdiff : Constrained.objective s x - Constrained.objective s z.primal =
      quadratic s.quadraticMatrix d - 2 * dot d (mv (transpose s.constraint) z.multiplier) := by
    rw [← he]
    unfold Constrained.objective
    rw [quadratic_add hs.1, dot_mv_symmetric hs.1 z.primal d, dot_add_left]
    linarith
  apply sub_nonneg.mp
  rw [hdiff]
  linarith [hs.2 d]

theorem checked_optimal (s : Constrained.Problem ℚ n p) (z w : Constrained.Solution ℚ n p) (x : QVec n)
    (hs : IsPSD s.quadraticMatrix) (h : check s z = some w) (hx : Feasible s x) :
    Constrained.objective s w.primal ≤ Constrained.objective s x := optimal s w x hs (check_sound s z w h) hx

end AxiomGP.ConstrainedFields
