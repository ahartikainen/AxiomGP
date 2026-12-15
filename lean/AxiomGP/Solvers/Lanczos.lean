import AxiomGP.Foundations.Euclidean

/-! Rational, unnormalized two-vector Lanczos recurrence. Exact inner products
avoid irrational normalization. Breakdown is explicit. The orthogonality
and three-term coefficient identities are algebraic; Ritz convergence and
floating-point loss of orthogonality remain separate. -/
namespace AxiomGP.Solvers.Lanczos
open Linear
variable {n : Nat}

structure Step (n : Nat) where
  next : QVec n
  alpha : ℚ
  beta : ℚ

def orthogonalize (a : QMat n n) (prev q : QVec n) : Option (Step n) :=
  if dot q q ≤ 0 ∨ dot prev q ≠ 0 then none else
    let aq := mv a q
    let alpha := dot q aq / dot q q
    let beta := if dot prev prev = 0 then 0 else dot prev aq / dot prev prev
    some ⟨vsub (vsub aq (vscale alpha q)) (vscale beta prev),alpha,beta⟩

theorem orthogonalize_valid (a : QMat n n) (prev q : QVec n) (s : Step n)
    (h : orthogonalize a prev q = some s) :
    0 < dot q q ∧ dot prev q = 0 ∧
      mv a q = vadd (vadd s.next (vscale s.beta prev)) (vscale s.alpha q) ∧
      dot q s.next = 0 ∧ dot prev s.next = 0 := by
  unfold orthogonalize at h
  split at h
  next _ => contradiction
  next hv =>
    simp only [not_or,not_le,ne_eq,not_not] at hv
    dsimp only at h
    injection h with hz; subst s
    refine ⟨hv.1,hv.2,?_,?_,?_⟩
    · funext i; simp [vsub,vadd,vscale]
    · simp only [dot_sub_right,dot_scale_right]
      rw [dot_comm q prev,hv.2,mul_zero,sub_zero,div_mul_cancel₀ _ (ne_of_gt hv.1),sub_self]
    · simp only [dot_sub_right,dot_scale_right,hv.2,mul_zero,sub_zero]
      split
      next hp =>
        have hz := norm2_zero prev hp
        subst prev; simp [dot_zero_left]
      next hp => rw [div_mul_cancel₀ _ hp,sub_self]

theorem beta_coefficient (a : QMat n n) (prev q older : QVec n) (s : Step n) (c d : ℚ)
    (ha : IsSymmetric a) (hp : prev ≠ vzero) (hq : dot q prev = 0) (ho : dot q older = 0)
    (hr : mv a prev = vadd (vadd q (vscale c prev)) (vscale d older))
    (h : orthogonalize a prev q = some s) : s.beta = dot q q / dot prev prev := by
  unfold orthogonalize at h
  split at h
  next _ => contradiction
  next _ =>
    dsimp only at h; injection h with hz; subst s
    dsimp only
    rw [ite_eq_right (ne_of_gt (norm2_positive prev hp)),dot_mv_symmetric ha prev q,hr,dot_add,dot_add,dot_scale_right,dot_scale_right,hq,ho]
    simp

structure State (n : Nat) where
  previous : QVec n
  current : QVec n
  steps : List (Step n)

def advance (a : QMat n n) (s : State n) : Option (State n) := do
  let t ← orthogonalize a s.previous s.current
  pure ⟨s.current,t.next,s.steps ++ [t]⟩

def run (a : QMat n n) : Nat → State n → Option (State n)
  | 0,s => some s
  | k+1,s =>
    if dot s.current s.current = 0 then some s else do
      let t ← advance a s
      run a k t

theorem advance_orthogonal (a : QMat n n) (s t : State n) (h : advance a s = some t) :
    dot t.previous t.current = 0 := by
  unfold advance at h
  cases hz : orthogonalize a s.previous s.current with
  | none => simp [hz] at h
  | some z =>
    simp only [hz] at h; injection h with ht; subst t
    exact (orthogonalize_valid _ _ _ _ hz).2.2.2.1

theorem run_orthogonal (a : QMat n n) (k : Nat) (s t : State n)
    (hs : dot s.previous s.current = 0) (h : run a k s = some t) : dot t.previous t.current = 0 := by
  induction k generalizing s with
  | zero => simp [run] at h; subst t; exact hs
  | succ k ih =>
    simp only [run] at h
    split at h
    next _ => injection h with ht; subst t; exact hs
    next _ =>
      cases hz : advance a s with
      | none => simp [hz] at h
      | some z => simp only [hz] at h; exact ih z (advance_orthogonal _ _ _ hz) h

end AxiomGP.Solvers.Lanczos
