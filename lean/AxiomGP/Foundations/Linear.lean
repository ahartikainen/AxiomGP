import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Dimension-indexed, backend-independent finite linear algebra.
The same operations specialize to real specifications and exact rational references. -/
namespace AxiomGP
open BigOperators
abbrev Vec (R : Type) (n : Nat) := Fin n → R
abbrev Mat (R : Type) (n m : Nat) := Fin n → Fin m → R

namespace Linear
variable {R : Type} {n m k l : Nat}

def vadd [Add R] (a b : Vec R n) : Vec R n := fun i => a i + b i
def vsub [Sub R] (a b : Vec R n) : Vec R n := fun i => a i - b i
def vscale [Mul R] (s : R) (a : Vec R n) : Vec R n := fun i => s * a i
def vzero [Zero R] : Vec R n := fun _ => 0
def madd [Add R] (a b : Mat R n m) : Mat R n m := fun i j => a i j + b i j
def msub [Sub R] (a b : Mat R n m) : Mat R n m := fun i j => a i j - b i j
def mscale [Mul R] (s : R) (a : Mat R n m) : Mat R n m := fun i j => s * a i j
def mzero [Zero R] : Mat R n m := fun _ _ => 0
def transpose (a : Mat R n m) : Mat R m n := fun i j => a j i
def diag [Zero R] (a : Vec R n) : Mat R n n := fun i j => if i = j then a i else 0
def eye [Zero R] [One R] : Mat R n n := diag (fun _ => 1)
def dot [CommSemiring R] (a b : Vec R n) : R := ∑ i, a i * b i
def mv [CommSemiring R] (a : Mat R n m) (x : Vec R m) : Vec R n := fun i => dot (a i) x
def mm [CommSemiring R] (a : Mat R n m) (b : Mat R m k) : Mat R n k := fun i j => ∑ t, a i t * b t j
def outer [Mul R] (a : Vec R n) (b : Vec R m) : Mat R n m := fun i j => a i * b j
def quadratic [CommSemiring R] (a : Mat R n n) (x : Vec R n) : R := dot x (mv a x)
def IsSymmetric (a : Mat R n n) : Prop := ∀ i j, a i j = a j i
def IsPSD [CommRing R] [LE R] (a : Mat R n n) : Prop := IsSymmetric a ∧ ∀ x, 0 ≤ quadratic a x

theorem transpose_transpose (a : Mat R n m) : transpose (transpose a) = a := rfl

theorem transpose_mm [CommSemiring R] (a : Mat R n m) (b : Mat R m k) :
    transpose (mm a b) = mm (transpose b) (transpose a) := by
  funext i j
  simp only [transpose, mm]
  apply Finset.sum_congr rfl
  intro t _
  exact mul_comm _ _

theorem dot_comm [CommSemiring R] (a b : Vec R n) : dot a b = dot b a := by
  simp only [dot]
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

theorem dot_add [CommSemiring R] (a b c : Vec R n) :
    dot a (vadd b c) = dot a b + dot a c := by
  simp only [dot, vadd, mul_add, Finset.sum_add_distrib]

theorem mv_add [CommSemiring R] (a : Mat R n m) (x y : Vec R m) :
    mv a (vadd x y) = vadd (mv a x) (mv a y) := by
  funext i
  exact dot_add (a i) x y

theorem mm_assoc [CommSemiring R] (a : Mat R n m) (b : Mat R m k) (c : Mat R k l) :
    mm (mm a b) c = mm a (mm b c) := by
  funext i j
  simp only [mm, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro u _
  exact mul_assoc _ _ _

theorem gram_symmetric [CommSemiring R] (a : Mat R n m) : IsSymmetric (mm a (transpose a)) := by
  intro i j
  simp only [mm, transpose]
  apply Finset.sum_congr rfl
  intro t _
  exact mul_comm _ _

theorem symmetric_add [Add R] {a b : Mat R n n} (ha : IsSymmetric a) (hb : IsSymmetric b) :
    IsSymmetric (madd a b) := by
  intro i j
  simp only [madd, ha i j, hb i j]


theorem mv_mm [CommSemiring R] (a : Mat R n m) (b : Mat R m k) (x : Vec R k) :
    mv (mm a b) x = mv a (mv b x) := by
  funext i
  simp only [mv, dot, mm, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro t _
  exact mul_assoc _ _ _

theorem dot_mv_transpose [CommSemiring R] (a : Mat R n m) (x : Vec R n) (y : Vec R m) :
    dot x (mv a y) = dot (mv (transpose a) x) y := by
  simp only [dot, mv, transpose, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem gram_quadratic [CommRing R] (a : Mat R n m) (x : Vec R n) :
    quadratic (mm a (transpose a)) x = dot (mv (transpose a) x) (mv (transpose a) x) := by
  unfold quadratic
  rw [mv_mm, dot_mv_transpose]

theorem gram_psd [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] (a : Mat R n m) :
    IsPSD (mm a (transpose a)) := by
  refine ⟨gram_symmetric a, ?_⟩
  intro x
  rw [gram_quadratic]
  exact Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)

theorem dot_add_left [CommSemiring R] (a b c : Vec R n) :
    dot (vadd a b) c = dot a c + dot b c := by
  simp only [dot, vadd, add_mul, Finset.sum_add_distrib]

theorem dot_sub_left [CommRing R] (a b c : Vec R n) :
    dot (vsub a b) c = dot a c - dot b c := by
  simp only [dot, vsub, sub_mul, Finset.sum_sub_distrib]

theorem transpose_of_symmetric {a : Mat R n n} (ha : IsSymmetric a) : transpose a = a := by
  funext i j
  exact ha j i

theorem dot_mv_symmetric [CommSemiring R] {a : Mat R n n} (ha : IsSymmetric a) (x y : Vec R n) :
    dot x (mv a y) = dot y (mv a x) := by
  rw [dot_mv_transpose, transpose_of_symmetric ha, dot_comm]

theorem quadratic_add [CommRing R] {a : Mat R n n} (ha : IsSymmetric a) (x y : Vec R n) :
    quadratic a (vadd x y) = quadratic a x + 2 * dot x (mv a y) + quadratic a y := by
  simp only [quadratic, mv_add, dot_add_left, dot_add]
  rw [dot_mv_symmetric ha y x]
  ring

theorem congruence_symmetric [CommSemiring R] {p : Mat R n n} (hp : IsSymmetric p)
    (a : Mat R m n) : IsSymmetric (mm (mm a p) (transpose a)) := by
  have h : transpose (mm (mm a p) (transpose a)) = mm (mm a p) (transpose a) := by
    rw [transpose_mm, transpose_mm, transpose_transpose, transpose_of_symmetric hp, mm_assoc]
  intro i j
  exact congrFun (congrFun h j) i

theorem congruence_psd [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {p : Mat R n n} (hp : IsPSD p) (a : Mat R m n) : IsPSD (mm (mm a p) (transpose a)) := by
  refine ⟨congruence_symmetric hp.1 a, ?_⟩
  intro x
  unfold quadratic
  rw [mv_mm, mv_mm, dot_mv_transpose]
  exact hp.2 (mv (transpose a) x)

theorem quadratic_add_matrix [CommRing R] (a b : Mat R n n) (x : Vec R n) :
    quadratic (madd a b) x = quadratic a x + quadratic b x := by
  have h : mv (madd a b) x = vadd (mv a x) (mv b x) := by
    funext i
    exact dot_add_left (a i) (b i) x
  simp only [quadratic, h, dot_add]

theorem psd_add [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {a b : Mat R n n}
    (ha : IsPSD a) (hb : IsPSD b) : IsPSD (madd a b) := by
  refine ⟨symmetric_add ha.1 hb.1, ?_⟩
  intro x
  rw [quadratic_add_matrix]
  exact add_nonneg (ha.2 x) (hb.2 x)


theorem vsub_self [AddGroup R] (a : Vec R n) : vsub a a = vzero := by
  funext i; exact sub_self _
theorem vadd_zero [AddZeroClass R] (a : Vec R n) : vadd a vzero = a := by
  funext i; exact add_zero _
theorem msub_self [AddGroup R] (a : Mat R n m) : msub a a = mzero := by
  funext i j; exact sub_self _
theorem madd_zero [AddZeroClass R] (a : Mat R n m) : madd a mzero = a := by
  funext i j; exact add_zero _
theorem mv_zero [CommSemiring R] (a : Mat R n m) : mv a vzero = vzero := by
  funext i; simp [mv, dot, vzero]
theorem mm_zero_left [CommSemiring R] (b : Mat R m k) : mm (mzero : Mat R n m) b = mzero := by
  funext i j; simp [mm, mzero]
theorem mm_zero_right [CommSemiring R] (a : Mat R n m) : mm a (mzero : Mat R m k) = mzero := by
  funext i j; simp [mm, mzero]
theorem diag_symmetric [Zero R] (d : Vec R n) : IsSymmetric (diag d) := by
  intro i j
  by_cases h : i = j
  · subst j; rfl
  · simp [diag, h, Ne.symm h]
theorem mv_diag [CommSemiring R] (d x : Vec R n) : mv (diag d) x = fun i => d i * x i := by
  funext i
  simp [mv, dot, diag, ite_mul]
theorem diag_psd [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] (d : Vec R n)
    (hd : ∀ i, 0 ≤ d i) : IsPSD (diag d) := by
  refine ⟨diag_symmetric d, ?_⟩
  intro x
  rw [quadratic, mv_diag]
  unfold dot
  apply Finset.sum_nonneg
  intro i _
  have he : x i * (d i * x i) = d i * (x i * x i) := by ring
  rw [he]
  exact mul_nonneg (hd i) (mul_self_nonneg _)

end Linear
end AxiomGP
