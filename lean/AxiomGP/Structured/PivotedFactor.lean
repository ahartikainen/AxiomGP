import AxiomGP.Foundations.ConditioningIdentities
import AxiomGP.Structured.TraceSplit
import Mathlib.Tactic.FieldSimp

/-! Greedy exact rational pivoted covariance factorization. The output is a
weighted rank-one factor list plus a PSD residual. A checked trace tolerance
bounds every residual diagonal; it is not a floating-point norm estimate. -/
namespace AxiomGP.Structured.PivotedFactor
open Linear BigOperators
variable {n : Nat}

def column (p : QMat n n) (i : Fin n) : QVec n := fun j => p j i

def contribution (p : QMat n n) (i : Fin n) : QMat n n :=
  mscale (1/p i i) (outer (column p i) (column p i))

def deflate (p : QMat n n) (i : Fin n) : QMat n n := msub p (contribution p i)

theorem contribution_psd (p : QMat n n) (i : Fin n) (h : 0 < p i i) : IsPSD (contribution p i) := by
  apply psd_scale _ (div_nonneg zero_le_one h.le)
  let a : QMat n 1 := fun j _ => p j i
  have he : outer (column p i) (column p i) = mm a (transpose a) := by
    funext j k; simp [a,outer,column,mm,transpose]
  rw [he]; exact gram_psd a

theorem deflate_psd (p : QMat n n) (i : Fin n) (hp : IsPSD p) (h : 0 < p i i) : IsPSD (deflate p i) := by
  let sel : QMat 1 n := select (fun _ => i)
  let g : QMat n 1 := fun j _ => p j i / p i i
  have hs : madd (mm (mm sel p) (transpose sel)) (mzero : QMat 1 1) = fun _ _ => p i i := by
    rw [madd_zero]
    change mm (mm (select (fun (_ : Fin 1) => i)) p) (transpose (select (fun (_ : Fin 1) => i))) = _
    rw [select_congruence]
  have hc : mm p (transpose sel) = fun j _ => p j i := by
    funext j k; simp [sel,mm,select,transpose,mul_ite]
  have hg : mm g (madd (mm (mm sel p) (transpose sel)) mzero) = mm p (transpose sel) := by
    rw [hs,hc]
    funext j k; simp [g,mm,ne_of_gt h]
  have hz := Conditioning.subtractive_psd p sel (mzero : QMat 1 1) g hp psd_zero hg
  rw [hc] at hz
  have he : mm g (transpose (fun j (_ : Fin 1) => p j i)) = contribution p i := by
    funext j k; simp [mm,transpose,g,contribution,mscale,outer,column]
    ring
  rwa [he] at hz

theorem deflate_column (p : QMat n n) (i j : Fin n) (h : p i i ≠ 0) : deflate p i j i = 0 := by
  simp [deflate,contribution,msub,mscale,outer,column]
  field_simp [h]
  ring

theorem deflate_reconstruct (p : QMat n n) (i : Fin n) : madd (contribution p i) (deflate p i) = p := by
  funext j k; simp [madd,deflate,msub]

structure State (n : Nat) where
  factors : List (QVec n × ℚ)
  residual : QMat n n

def approximate (s : State n) : QMat n n :=
  s.factors.foldr (fun q acc => madd (mscale q.2 (outer q.1 q.1)) acc) mzero

def start (p : QMat n n) : State n := ⟨[],p⟩

def choose (p : QMat n n) : Option (Fin n) :=
  (List.finRange n).find? (fun i => decide (0 < p i i ∧ ∀ j, p j j ≤ p i i))

theorem choose_maximum (p : QMat n n) (i : Fin n) (h : choose p = some i) :
    0 < p i i ∧ ∀ j, p j j ≤ p i i := by
  unfold choose at h
  have he := List.find?_some (p := fun j : Fin n => decide (0 < p j j ∧ ∀ k, p k k ≤ p j j)) h
  exact of_decide_eq_true he

def step (s : State n) (i : Fin n) : Option (State n) :=
  if 0 < s.residual i i then some ⟨(column s.residual i,1/s.residual i i)::s.factors,deflate s.residual i⟩ else none

theorem step_invariant (s t : State n) (i : Fin n) (h : step s i = some t) (hp : IsPSD s.residual) :
    IsPSD t.residual ∧ madd (approximate t) t.residual = madd (approximate s) s.residual := by
  unfold step at h
  split at h
  next hd =>
    injection h with hz; subst t
    refine ⟨deflate_psd s.residual i hp hd,?_⟩
    unfold approximate
    simp only [List.foldr_cons]
    funext j k; simp [madd,deflate,msub,contribution]; ring
  next _ => contradiction

def run (tol : ℚ) : Nat → State n → Option (State n)
  | 0,s => if TraceSplit.trace s.residual ≤ tol then some s else none
  | k+1,s =>
    if TraceSplit.trace s.residual ≤ tol then some s else do
      let i ← choose s.residual
      let t ← step s i
      run tol k t

theorem run_invariant (tol : ℚ) (k : Nat) (s t : State n) (hp : IsPSD s.residual) (h : run tol k s = some t) :
    IsPSD t.residual ∧ TraceSplit.trace t.residual ≤ tol ∧
      madd (approximate t) t.residual = madd (approximate s) s.residual := by
  induction k generalizing s with
  | zero =>
    simp only [run] at h; split at h
    next ht => injection h with hz; subst t; exact ⟨hp,ht,rfl⟩
    next _ => contradiction
  | succ k ih =>
    simp only [run] at h; split at h
    next ht => injection h with hz; subst t; exact ⟨hp,ht,rfl⟩
    next _ =>
      cases hi : choose s.residual with
      | none => simp [hi] at h
      | some i =>
        simp only [hi] at h
        change (step s i >>= run tol k) = some t at h
        cases hs : step s i with
        | none => simp [hs] at h
        | some z =>
          simp only [hs] at h
          obtain ⟨hz,he⟩ := step_invariant s z i hs hp
          obtain ⟨hr,ht,he'⟩ := ih z hz h
          exact ⟨hr,ht,he'.trans he⟩

def factor (p : QMat n n) (tol : ℚ) (steps : Nat) : Option (State n) := run tol steps (start p)

theorem factor_sound (p : QMat n n) (tol : ℚ) (steps : Nat) (s : State n) (hp : IsPSD p)
    (h : factor p tol steps = some s) : IsPSD s.residual ∧ madd (approximate s) s.residual = p ∧
      ∀ i, 0 ≤ s.residual i i ∧ s.residual i i ≤ tol := by
  obtain ⟨hr,ht,he⟩ := run_invariant tol steps (start p) s hp h
  have hd : ∀ i, 0 ≤ s.residual i i := by
    intro i
    have hv := hr.2 (fun j => if j=i then 1 else 0)
    simpa [quadratic,mv,dot,ite_mul,mul_ite] using hv
  refine ⟨hr,?_,fun i => ⟨hd i,?_⟩⟩
  · rw [he]; funext i j; simp [start,approximate,madd,mzero]
  · exact (Finset.single_le_sum (f := fun j => s.residual j j) (fun j _ => hd j) (Finset.mem_univ i)).trans ht

end AxiomGP.Structured.PivotedFactor
