import AxiomGP.Geostatistics.Intrinsic
import AxiomGP.Foundations.Euclidean

/-! Finite pair-bin empirical variograms and globally optimal nonnegative sill
fit for a specified shape. Fitting a shape/range or a continuum model is a
separate task; no assumption of independent pairs is made. -/
namespace AxiomGP.Geostatistics.VariogramFit
open Linear BigOperators
variable {n m : Nat}

def pairValue (x : QVec n) (i j : Fin n) : ℚ := (x i - x j)^2 / 2

theorem pairValue_nonnegative (x : QVec n) (i j : Fin n) : 0 ≤ pairValue x i j := by
  unfold pairValue; positivity

theorem pairValue_symm (x : QVec n) (i j : Fin n) : pairValue x i j = pairValue x j i := by
  unfold pairValue; ring

def bin (x : QVec n) (pairs : List (Fin n × Fin n)) : Option ℚ :=
  if pairs.isEmpty then none else some ((pairs.map (fun p => pairValue x p.1 p.2)).sum / (pairs.length : ℚ))

theorem bin_nonnegative (x : QVec n) (pairs : List (Fin n × Fin n)) (v : ℚ)
    (h : bin x pairs = some v) : 0 ≤ v := by
  unfold bin at h
  split at h
  next _ => contradiction
  next _ =>
    injection h with hz; subst v
    apply div_nonneg _ (by positivity)
    apply List.sum_nonneg
    intro a ha
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp ha
    exact pairValue_nonnegative _ _ _

def norm (w x : QVec m) : ℚ := ∑ i,w i*(x i)^2
def cross (w x y : QVec m) : ℚ := ∑ i,w i*x i*y i
def loss (w shape y : QVec m) (a : ℚ) : ℚ := ∑ i,w i*(a*shape i-y i)^2

theorem loss_expansion (w shape y : QVec m) (a : ℚ) :
    loss w shape y a = norm w shape*a^2 - 2*cross w shape y*a + norm w y := by
  calc
    loss w shape y a = ∑ i, (w i*(shape i)^2*a^2 - 2*(w i*shape i*y i)*a + w i*(y i)^2) := by
      apply Finset.sum_congr rfl
      intro i _; ring
    _ = _ := by simp [norm,cross,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_mul,Finset.mul_sum]

def fit (w shape y : QVec m) : Option ℚ :=
  if (∀ i, 0 ≤ w i) ∧ 0 < norm w shape then some (max 0 (cross w shape y / norm w shape)) else none

theorem fit_sound (w shape y : QVec m) (a : ℚ) (h : fit w shape y = some a) :
    0 ≤ a ∧ 0 < norm w shape ∧ (∀ i, 0 ≤ w i) ∧
      (0 ≤ norm w shape*a-cross w shape y) ∧ a*(norm w shape*a-cross w shape y)=0 := by
  unfold fit at h
  split at h
  next hv =>
    injection h with hz; subst a
    by_cases hc : 0 ≤ cross w shape y
    · rw [max_eq_right (div_nonneg hc hv.2.le)]
      have he : norm w shape*(cross w shape y/norm w shape) = cross w shape y := by
        rw [mul_comm,div_mul_cancel₀ _ (ne_of_gt hv.2)]
      exact ⟨div_nonneg hc hv.2.le,hv.2,hv.1,by rw [he]; simp,by rw [he]; simp⟩
    · have hc' : cross w shape y ≤ 0 := le_of_lt (lt_of_not_ge hc)
      rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg hc' hv.2.le)]
      exact ⟨le_rfl,hv.2,hv.1,by simp; linarith,by simp⟩
  next _ => contradiction

theorem fit_optimal (w shape y : QVec m) (a b : ℚ) (h : fit w shape y = some a) (hb : 0 ≤ b) :
    loss w shape y a ≤ loss w shape y b := by
  obtain ⟨ha,hn,_,hk,hc⟩ := fit_sound w shape y a h
  have h1 : 0 ≤ norm w shape*(b-a)^2 := mul_nonneg hn.le (sq_nonneg _)
  have h2 : 0 ≤ b*(norm w shape*a-cross w shape y) := mul_nonneg hb hk
  rw [loss_expansion,loss_expansion]
  nlinarith only [h1,h2,hc]

theorem scaled_cnd (g : QMat n n) (a : ℚ) (hg : Intrinsic.CND g) (ha : 0 ≤ a) : Intrinsic.CND (mscale a g) := by
  refine ⟨?_,?_⟩
  · intro i j; simp [mscale,hg.1 i j]
  · intro x hx
    rw [quadratic_scale]
    exact mul_nonpos_of_nonneg_of_nonpos ha (hg.2 x hx)

end AxiomGP.Geostatistics.VariogramFit
