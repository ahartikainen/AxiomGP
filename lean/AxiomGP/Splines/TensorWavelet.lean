import AxiomGP.Splines.Optimal

/-! Tensor-product basis functions, block-additive penalized designs, and an
exact unnormalized Haar lifting transform. -/
namespace AxiomGP.Splines.TensorWavelet
open Linear BigOperators
variable {n m p q : Nat}

def tensor (a : QVec p) (b : QVec q) (i : Fin p × Fin q) : ℚ := a i.1 * b i.2
theorem tensor_mass (a : QVec p) (b : QVec q) :
    (∑ i : Fin p × Fin q, tensor a b i) = (∑ i, a i) * (∑ j, b j) := by
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  rfl
theorem tensor_partition (a : QVec p) (b : QVec q) (ha : (∑ i, a i) = 1) (hb : (∑ j, b j) = 1) :
    (∑ i : Fin p × Fin q, tensor a b i) = 1 := by rw [tensor_mass,ha,hb,one_mul]
theorem tensor_nonnegative (a : QVec p) (b : QVec q) (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (i : Fin p × Fin q) : 0 ≤ tensor a b i := mul_nonneg (ha i.1) (hb i.2)

def additiveDesign (a : QMat n p) (b : QMat n q) : QMat n (p+q) := fun i => Fin.addCases (a i) (b i)
theorem additiveDesign_apply (a : QMat n p) (b : QMat n q) (x : QVec p) (y : QVec q) :
    mv (additiveDesign a b) (Fin.addCases x y) = vadd (mv a x) (mv b y) := by
  funext i
  simp [mv,dot,additiveDesign,vadd,Fin.sum_univ_add]

def haar (x y : ℚ) : ℚ × ℚ := ((x+y)/2,(x-y)/2)
def unhaar (a d : ℚ) : ℚ × ℚ := (a+d,a-d)
theorem haar_inverse (x y : ℚ) : unhaar (haar x y).1 (haar x y).2 = (x,y) := by
  apply Prod.ext <;> simp [haar,unhaar] <;> ring
theorem unhaar_inverse (a d : ℚ) : haar (unhaar a d).1 (unhaar a d).2 = (a,d) := by
  apply Prod.ext <;> simp [haar,unhaar] <;> ring
theorem haar_energy (x y : ℚ) : x^2+y^2 = 2*((haar x y).1^2+(haar x y).2^2) := by
  simp [haar]; ring

def haarLevel (x : List (ℚ × ℚ)) : List (ℚ × ℚ) := x.map (fun v => haar v.1 v.2)
def unhaarLevel (x : List (ℚ × ℚ)) : List (ℚ × ℚ) := x.map (fun v => unhaar v.1 v.2)
theorem haarLevel_inverse (xs : List (ℚ × ℚ)) : unhaarLevel (haarLevel xs) = xs := by
  unfold haarLevel unhaarLevel
  rw [List.map_map]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | mk x y => simp [Function.comp_def,haar_inverse,ih]
end AxiomGP.Splines.TensorWavelet
