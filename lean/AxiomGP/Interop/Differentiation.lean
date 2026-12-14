import AxiomGP.Interop.Conditioning

/-! AxiomAD-facing exact directional sensitivities. The linearized equation is
an obligation on a differential, not a proof of differentiability of an
arbitrary foreign objective or of floating point accuracy. -/
namespace AxiomGP.Interop
open Linear

def solveTangent (p : NumericalProvider) {n : Nat} (a da : QMat n n)
    (x db : QVec n) : Option (QVec n) := checkedSolveVec p a (vsub db (mv da x))

theorem solveTangent_sound (p : NumericalProvider) {n : Nat} (a da : QMat n n)
    (x db dx : QVec n) (h : solveTangent p a da x db = some dx) :
    vadd (mv a dx) (mv da x) = db := by
  have he := checkedSolveVec_sound p a _ dx h
  rw [he]
  funext i
  simp [vadd, vsub]

/-- Two-sided inverse gives a unique directional solution, even if different
providers choose different elimination strategies. -/
theorem solveTangent_unique {n : Nat} (a ai : QMat n n) (dx dy : QVec n)
    (h : mm ai a = eye) (he : mv a dx = mv a dy) : dx = dy := by
  have hc := congrArg (mv ai) he
  rw [← mv_mm, ← mv_mm, h] at hc
  have hi (z : QVec n) : mv eye z = z := by
    rw [eye, mv_diag]; funext i; simp
  simpa only [hi] using hc

/-- Exact polynomial expansion for a quadratic objective, useful for an AD
provider fixture. No finite differences or approximate derivative assertions. -/
def quadraticObjective {n : Nat} (a : QMat n n) (b x : QVec n) : ℚ :=
  quadratic a x / 2 + dot b x

def quadraticGradient {n : Nat} (a : QMat n n) (b x : QVec n) : QVec n := vadd (mv a x) b

theorem quadratic_expansion {n : Nat} (a : QMat n n) (b x d : QVec n) (ha : IsSymmetric a) :
    quadraticObjective a b (vadd x d) = quadraticObjective a b x +
      dot (quadraticGradient a b x) d + quadratic a d / 2 := by
  unfold quadraticObjective quadraticGradient
  rw [quadratic_add ha, dot_add, dot_add_left, dot_comm (mv a x) d, dot_mv_symmetric ha x d]
  ring

/-- A canonical exact quadratic provider. The expansion above justifies its
algebraic directional formula; real smoothness is a separate theorem. -/
def quadraticProvider {n : Nat} (a : QMat n n) (b : QVec n) : Objective n :=
  ⟨fun x => some (quadraticObjective a b x),
   fun x => if ∀ i j, a i j = a j i then some (quadraticGradient a b x) else none,
   some (fun _ => if ∀ i j, a i j = a j i then some a else none)⟩

theorem quadraticProvider_gradient {n : Nat} (a : QMat n n) (b x g : QVec n)
    (h : (quadraticProvider a b).gradient x = some g) :
    ∀ d, quadraticObjective a b (vadd x d) = quadraticObjective a b x + dot g d + quadratic a d / 2 := by
  unfold quadraticProvider at h
  dsimp only at h
  split at h
  next hv =>
    injection h with hz
    subst g
    intro d
    exact quadratic_expansion a b x d hv
  next _ => contradiction

end AxiomGP.Interop
