import AxiomGP.Foundations.SemidefiniteLDL
import AxiomGP.Foundations.Euclidean

/-! Symbolic elimination and masked numerical LDL. In the exact reference
only active lower entries are updated and previous products are summed over
structural intersections. Storage remains finite functions, not a compressed
native sparse array. Reconstruction and the symbolic support are checked. -/
namespace AxiomGP.Structured.SparseLDL
open Linear BigOperators
variable {n : Nat}
abbrev Pattern (n : Nat) := Fin n → Fin n → Bool

def original (a : QMat n n) : Pattern n := fun i j => decide (i = j ∨ a i j ≠ 0 ∨ a j i ≠ 0)

def fillStep (p : Pattern n) (k : Fin n) : Pattern n := fun i j =>
  p i j || (decide (k < i ∧ k < j) && p i k && p k j)

def symbolic (a : QMat n n) : Pattern n := (List.finRange n).foldl fillStep (original a)

theorem original_symm (a : QMat n n) (i j : Fin n) : original a i j = original a j i := by
  simp [original,or_comm,eq_comm]

theorem fillStep_contains (p : Pattern n) (k i j : Fin n) (h : p i j = true) : fillStep p k i j = true := by
  simp [fillStep,h]

theorem fillStep_symm (p : Pattern n) (k : Fin n) (h : ∀ i j, p i j = p j i) :
    ∀ i j, fillStep p k i j = fillStep p k j i := by
  intro i j
  simp only [fillStep]
  rw [h i j,h i k,h k j]
  by_cases hi : k < i <;> by_cases hj : k < j <;> simp [hi,hj,Bool.and_comm]

theorem fold_contains (p : Pattern n) (xs : List (Fin n)) (i j : Fin n) (h : p i j = true) :
    xs.foldl fillStep p i j = true := by
  induction xs generalizing p with
  | nil => exact h
  | cons k ks ih => exact ih _ (fillStep_contains p k i j h)

theorem fold_symm (p : Pattern n) (xs : List (Fin n)) (h : ∀ i j, p i j = p j i) :
    ∀ i j, xs.foldl fillStep p i j = xs.foldl fillStep p j i := by
  induction xs generalizing p with
  | nil => exact h
  | cons k ks ih => exact ih _ (fillStep_symm p k h)

theorem symbolic_contains (a : QMat n n) (i j : Fin n) (h : a i j ≠ 0) : symbolic a i j = true :=
  fold_contains _ _ _ _ (by simp [original,h])

theorem symbolic_symm (a : QMat n n) : ∀ i j, symbolic a i j = symbolic a j i :=
  fold_symm _ _ (original_symm a)

def intersection (p : Pattern n) (i k : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun j => j < k ∧ p i j = true ∧ p k j = true)

def supported (p : Pattern n) (f : LDL n) : Prop := ∀ i j, p i j = false → f.lower i j = 0

instance (p : Pattern n) (f : LDL n) : Decidable (supported p f) := by unfold supported; infer_instance

def correction (p : Pattern n) (f : LDL n) (i k : Fin n) : ℚ :=
  ∑ j ∈ intersection p i k, f.lower i j * f.lower k j * f.diagonal j

theorem correction_dense (p : Pattern n) (f : LDL n) (i k : Fin n) (h : supported p f) :
    correction p f i k = ∑ j : Fin n, if j<k then f.lower i j*f.lower k j*f.diagonal j else 0 := by
  unfold correction intersection
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j < k
  · cases h1 : p i j
    · simp [hj,h i j h1]
    · cases h2 : p k j
      · simp [hj,h k j h2]
      · simp [hj]
  · simp [hj]

def step (a : QMat n n) (p : Pattern n) (f : LDL n) (k : Fin n) : Option (LDL n) :=
  let d := a k k - correction p f k k
  if d ≤ 0 then none else
    some ⟨fun i j => if j = k ∧ k < i then
      if p i k then (a i k - correction p f i k)/d else 0 else f.lower i j,
      fun i => if i = k then d else f.diagonal i⟩

def raw (a : QMat n n) (p : Pattern n) : Option (LDL n) :=
  (List.finRange n).foldlM (step a p) ⟨eye,vzero⟩

def factor (a : QMat n n) (p : Pattern n) : Option (LDL n) := do
  let f ← raw a p
  if supported p f then checkLDL a f else none

theorem factor_sound (a : QMat n n) (p : Pattern n) (f : LDL n) (h : factor a p = some f) :
    f.Valid a ∧ supported p f := by
  unfold factor at h
  cases hr : raw a p with
  | none => simp [hr] at h
  | some z =>
    simp only [hr] at h
    change (if supported p z then checkLDL a z else none) = some f at h
    split at h
    next hs =>
      have hv := checkLDL_sound _ _ _ h
      unfold checkLDL at h
      split at h
      next _ => injection h with hz; subst f; exact ⟨hv,hs⟩
      next _ => contradiction
    next _ => contradiction

def automatic (a : QMat n n) : Option (LDL n) := factor a (symbolic a)

theorem automatic_sound (a : QMat n n) (f : LDL n) (h : automatic a = some f) : f.Valid a :=
  (factor_sound a (symbolic a) f h).1

end AxiomGP.Structured.SparseLDL
