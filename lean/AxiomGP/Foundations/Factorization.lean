import AxiomGP.Foundations.Solve

/-! Rational LDL^T reference. Unlike Cholesky this need not represent irrational roots.
An exact reconstruction and structural check guard every successful result. -/
namespace AxiomGP.Linear
open BigOperators
structure LDL (n : Nat) where
  lower : QMat n n
  diagonal : QVec n

def LDL.reconstruct {n : Nat} (f : LDL n) : QMat n n :=
  mm (mm f.lower (diag f.diagonal)) (transpose f.lower)

def LDL.Valid {n : Nat} (f : LDL n) (a : QMat n n) : Prop :=
  (∀ i j, f.reconstruct i j = a i j) ∧
  (∀ i, f.lower i i = 1 ∧ 0 < f.diagonal i) ∧
  (∀ i j, i.val < j.val → f.lower i j = 0)

instance {n : Nat} (a : QMat n n) (f : LDL n) : Decidable (f.Valid a) := by
  unfold LDL.Valid
  infer_instance

def checkLDL {n : Nat} (a : QMat n n) (f : LDL n) : Option (LDL n) :=
  if f.Valid a then some f else none

theorem checkLDL_sound {n : Nat} (a : QMat n n) (f z : LDL n)
    (h : checkLDL a f = some z) : z.Valid a := by
  unfold checkLDL at h
  split at h
  next hv =>
    injection h with hz
    subst z
    exact hv
  next _ => contradiction

def ldlStep {n : Nat} (a : QMat n n) (f : LDL n) (k : Fin n) : Option (LDL n) :=
  let d := a k k - ∑ j : Fin n, if j.val < k.val then f.lower k j ^ 2 * f.diagonal j else 0
  if d ≤ 0 then none else
    let entry (i : Fin n) := (a i k - ∑ j : Fin n,
      if j.val < k.val then f.lower i j * f.lower k j * f.diagonal j else 0) / d
    some ⟨fun i j => if j = k ∧ k.val < i.val then entry i else f.lower i j,
      fun i => if i = k then d else f.diagonal i⟩

def ldlRaw {n : Nat} (a : QMat n n) : Option (LDL n) :=
  (List.finRange n).foldlM (ldlStep a) ⟨eye, vzero⟩

def ldl {n : Nat} (a : QMat n n) : Option (LDL n) := do
  let f ← ldlRaw a
  checkLDL a f

theorem ldl_sound {n : Nat} (a : QMat n n) (f : LDL n) (h : ldl a = some f) : f.Valid a := by
  unfold ldl at h
  cases hr : ldlRaw a with
  | none => simp [hr] at h
  | some z =>
    simp only [hr] at h
    exact checkLDL_sound a z f h

theorem ldl_psd {n : Nat} (a : QMat n n) (f : LDL n) (h : ldl a = some f) : IsPSD a := by
  have hv := ldl_sound a f h
  have he : f.reconstruct = a := by funext i j; exact hv.1 i j
  rw [← he]
  exact congruence_psd (diag_psd f.diagonal (fun i => le_of_lt (hv.2.1 i).2)) f.lower

end AxiomGP.Linear
