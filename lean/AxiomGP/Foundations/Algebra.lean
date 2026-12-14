import AxiomGP.Foundations.Linear

/-! Reusable identities for covariance, precision and constrained prediction. -/
namespace AxiomGP.Linear
open BigOperators
variable {R : Type} {n m k : Nat}

theorem mv_sub [CommRing R] (a : Mat R n m) (x y : Vec R m) :
    mv a (vsub x y) = vsub (mv a x) (mv a y) := by
  funext i
  simp [mv, dot, vsub, mul_sub, Finset.sum_sub_distrib]

theorem dot_sub_right [CommRing R] (x y z : Vec R n) :
    dot x (vsub y z) = dot x y - dot x z := by
  rw [dot_comm, dot_sub_left, dot_comm y x, dot_comm z x]

theorem mm_add_left [CommSemiring R] (a b : Mat R n m) (c : Mat R m k) :
    mm (madd a b) c = madd (mm a c) (mm b c) := by
  funext i j
  simp [mm, madd, add_mul, Finset.sum_add_distrib]

theorem mm_sub_left [CommRing R] (a b : Mat R n m) (c : Mat R m k) :
    mm (msub a b) c = msub (mm a c) (mm b c) := by
  funext i j
  simp [mm, msub, sub_mul, Finset.sum_sub_distrib]

theorem mm_sub_right [CommRing R] (a : Mat R n m) (b c : Mat R m k) :
    mm a (msub b c) = msub (mm a b) (mm a c) := by
  funext i j
  simp [mm, msub, mul_sub, Finset.sum_sub_distrib]

theorem mm_add_right [CommSemiring R] (a : Mat R n m) (b c : Mat R m k) :
    mm a (madd b c) = madd (mm a b) (mm a c) := by
  funext i j
  simp [mm, madd, mul_add, Finset.sum_add_distrib]

theorem transpose_sub [Sub R] (a b : Mat R n m) :
    transpose (msub a b) = msub (transpose a) (transpose b) := rfl

theorem transpose_eye [Zero R] [One R] : transpose (eye : Mat R n n) = eye :=
  transpose_of_symmetric (diag_symmetric _)

theorem eye_mm [CommSemiring R] (a : Mat R n m) : mm eye a = a := by
  funext i j
  simp [mm, eye, diag, ite_mul]

theorem mm_eye [CommSemiring R] (a : Mat R n m) : mm a eye = a := by
  funext i j
  simp [mm, eye, diag, mul_ite, eq_comm]

theorem quadratic_scale [CommRing R] (c : R) (a : Mat R n n) (x : Vec R n) :
    quadratic (mscale c a) x = c * quadratic a x := by
  have h : mv (mscale c a) x = vscale c (mv a x) := by
    funext i
    simp only [mv, dot, mscale, vscale, Finset.mul_sum, mul_assoc]
  rw [quadratic, h, quadratic]
  simp only [dot, vscale, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem psd_scale [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (c : R) {a : Mat R n n} (hc : 0 ≤ c) (ha : IsPSD a) : IsPSD (mscale c a) := by
  refine ⟨?_, ?_⟩
  · intro i j
    simp only [mscale, ha.1 i j]
  · intro x
    rw [quadratic_scale]
    exact mul_nonneg hc (ha.2 x)

theorem psd_zero [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] :
    IsPSD (mzero : Mat R n n) := by
  refine ⟨fun _ _ => rfl, fun x => ?_⟩
  simp [quadratic, mv, dot, mzero]

/-- Principal selections, including repeated coordinates. -/
def select [Zero R] [One R] (indices : Vec (Fin n) m) : Mat R m n :=
  fun i j => if j = indices i then 1 else 0

theorem select_mv [CommSemiring R] (indices : Vec (Fin n) m) (x : Vec R n) :
    mv (select indices) x = fun i => x (indices i) := by
  funext i
  simp [mv, dot, select, ite_mul]

theorem select_congruence [CommSemiring R] (indices : Vec (Fin n) m) (a : Mat R n n) :
    mm (mm (select indices) a) (transpose (select indices)) =
      fun i j => a (indices i) (indices j) := by
  funext i j
  simp [mm, select, transpose, ite_mul, mul_ite]

theorem principal_psd [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (indices : Vec (Fin n) m) {a : Mat R n n} (ha : IsPSD a) :
    IsPSD (fun i j => a (indices i) (indices j)) := by
  rw [← select_congruence indices a]
  exact congruence_psd ha (select indices)

end AxiomGP.Linear
