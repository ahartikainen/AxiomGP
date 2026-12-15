import AxiomGP.Approximation.VecchiaGlobal
import AxiomGP.Foundations.Inverse

/-! Full predecessor Vecchia factorization reproduces the input covariance
exactly whenever the checked fit succeeds. Truncated predecessor sets define
an executable PSD covariance via the triangular residual transform. -/
namespace AxiomGP.Approximation.Vecchia
open Linear BigOperators
variable {n : Nat}

def fullMask : Mask n := fun _ _ => true

theorem fitRow_variance (k : QMat n n) (mask : Mask n) (i : Fin n) (z : Row n)
    (h : fitRow k mask i = some z) : z.variance = k i i - dot z.weights (rowCross k mask i) := by
  unfold fitRow at h
  cases hw : solveVec (rowMatrix k mask i) (rowCross k mask i) with
  | none => simp [hw] at h
  | some w =>
    simp only [hw] at h
    change (if 0 < k i i - dot w (rowCross k mask i) ∧ (∀ j, active mask i j = false → w j = 0)
      then some (⟨w, k i i - dot w (rowCross k mask i)⟩ : Row n) else none) = some z at h
    split at h
    next _ => injection h with hz; subst z; rfl
    next _ => contradiction

theorem fit_representation (k : QMat n n) (mask : Mask n) (f : OrderedFactor n)
    (h : fit k mask = some f) : ∃ rows : Vec (Row n) n, f = factorFromRows rows ∧ ∀ i, fitRow k mask i = some (rows i) := by
  unfold fit at h
  dsimp only at h
  split at h
  next hs =>
    injection h with hf; subst f
    exact ⟨_,rfl,fun i => (Option.some_get (hs i)).symm⟩
  next _ => contradiction

theorem full_inactive (k : QMat n n) (i : Fin n) (z : Row n) (h : fitRow k fullMask i = some z)
    (j : Fin n) (hj : ¬ j < i) : z.weights j = 0 := by
  apply (fitRow_valid _ _ _ _ h).2.2
  simp [active,fullMask,hj]

theorem full_row_equation (k : QMat n n) (i : Fin n) (z : Row n) (h : fitRow k fullMask i = some z)
    (j : Fin n) (hj : j < i) : mv k z.weights j = k j i := by
  have he := congrFun (fitRow_valid _ _ _ _ h).1 j
  simp only [rowCross,active,fullMask,Bool.true_and,decide_eq_true hj,ite_true] at he
  rw [← he]
  unfold mv dot
  apply Finset.sum_congr rfl
  intro t _
  by_cases ht : t < i
  · simp [rowMatrix,active,fullMask,hj,ht]
  · simp [full_inactive _ _ _ h t ht]

theorem full_row_cross (k : QMat n n) (i : Fin n) (z : Row n) (h : fitRow k fullMask i = some z) :
    dot z.weights (rowCross k fullMask i) = dot z.weights (fun j => k j i) := by
  unfold dot
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j < i
  · simp [rowCross,active,fullMask,hj]
  · simp [full_inactive _ _ _ h j hj]

theorem full_residual (k : QMat n n) (rows : Vec (Row n) n)
    (h : ∀ i, fitRow k fullMask i = some (rows i)) : (factorFromRows rows).residual = msub eye (fun i => (rows i).weights) := by
  funext i j
  by_cases hij : i = j
  · subst j; simp [factorFromRows,msub,eye,diag,full_inactive _ _ _ (h i) i (lt_irrefl _)]
  · by_cases hj : j < i
    · simp [factorFromRows,msub,eye,diag,hij,hj]
    · simp [factorFromRows,msub,eye,diag,hij,hj,full_inactive _ _ _ (h i) j hj]

theorem full_lower_zero (k : QMat n n) (rows : Vec (Row n) n) (hs : IsSymmetric k)
    (h : ∀ i, fitRow k fullMask i = some (rows i)) (i j : Fin n) (hj : j < i) :
    mm (factorFromRows rows).residual k i j = 0 := by
  rw [full_residual k rows h,mm_sub_left,eye_mm]
  have he : mm (fun i => (rows i).weights) k i j = mv k (rows i).weights j := by
    simp only [mm,mv,dot]
    apply Finset.sum_congr rfl
    intro t _; rw [hs t j,mul_comm]
  rw [show msub k (mm (fun i => (rows i).weights) k) i j = k i j - mm (fun i => (rows i).weights) k i j from rfl,he,full_row_equation _ _ _ (h i) _ hj,hs i j,sub_self]

theorem full_diagonal (k : QMat n n) (rows : Vec (Row n) n)
    (h : ∀ i, fitRow k fullMask i = some (rows i)) (i : Fin n) :
    mm (factorFromRows rows).residual k i i = (rows i).variance := by
  rw [full_residual k rows h,mm_sub_left,eye_mm,fitRow_variance _ _ _ _ (h i),full_row_cross _ _ _ (h i)]
  rfl

theorem full_factor_diagonalizes (k : QMat n n) (f : OrderedFactor n) (hs : IsSymmetric k)
    (h : fit k fullMask = some f) : mm (mm f.residual k) (transpose f.residual) = diag f.variance := by
  obtain ⟨rows,rfl,hr⟩ := fit_representation k fullMask f h
  let r := (factorFromRows rows).residual
  have hv := fit_valid _ _ _ h
  have sym : IsSymmetric (mm (mm r k) (transpose r)) := congruence_symmetric hs r
  have below (i j : Fin n) (hj : j < i) : mm (mm r k) (transpose r) i j = 0 := by
    change (∑ t, mm r k i t * r j t) = 0
    apply Finset.sum_eq_zero
    intro t _
    by_cases ht : t < i
    · rw [show mm r k i t = 0 from full_lower_zero _ _ hs hr _ _ ht,zero_mul]
    · have hlt : j < t := lt_of_lt_of_le hj (le_of_not_gt ht)
      have hz := hv.2 j t hlt
      change r j t = 0 at hz
      simp [hz]
  funext i j
  by_cases he : i = j
  · subst j
    have he : mm (mm r k) (transpose r) i i = mm r k i i * r i i := by
      change (∑ t, mm r k i t * r i t) = _
      rw [Finset.sum_eq_single i]
      · intro t _ ht
        rcases lt_or_gt_of_ne ht with hlt | hgt
        · rw [show mm r k i t = 0 from full_lower_zero _ _ hs hr _ _ hlt,zero_mul]
        · have hz := hv.2 i t hgt
          change r i t = 0 at hz
          simp [hz]
      · simp
    change mm (mm r k) (transpose r) i i = diag (factorFromRows rows).variance i i
    rw [he,show r i i = 1 from (hv.1 i).1,mul_one,show mm r k i i = (rows i).variance from full_diagonal _ _ hr i]
    simp [diag,factorFromRows]
  · change mm (mm r k) (transpose r) i j = diag (factorFromRows rows).variance i j
    rw [show diag (factorFromRows rows).variance i j = 0 by simp [diag,he]]
    rcases lt_or_gt_of_ne he with hlt | hgt
    · rw [sym i j]; exact below j i hlt
    · exact below i j hgt

def covariance (f : OrderedFactor n) : Option (QMat n n) := do
  let ri ← checkedInverse f.residual
  pure (mm (mm ri (diag f.variance)) (transpose ri))

theorem covariance_sound (f : OrderedFactor n) (k : QMat n n) (hv : ValidFactor f)
    (h : covariance f = some k) : IsPSD k ∧ mm (mm f.residual k) (transpose f.residual) = diag f.variance := by
  unfold covariance at h
  cases hi : checkedInverse f.residual with
  | none => simp [hi] at h
  | some ri =>
    simp only [hi] at h
    injection h with hk; subst k
    refine ⟨congruence_psd (diag_psd _ (fun i => (hv.1 i).2.le)) _,?_⟩
    have he := (checkedInverse_sound _ _ hi).1
    have ht := congrArg transpose he
    simp only [transpose_mm,transpose_eye] at ht
    rw [← mm_assoc f.residual (mm ri (diag f.variance)) (transpose ri),← mm_assoc f.residual ri (diag f.variance),he,eye_mm,mm_assoc,ht,mm_eye]

theorem covariance_full_exact (k z : QMat n n) (f : OrderedFactor n) (hs : IsSymmetric k)
    (hf : fit k fullMask = some f) (hz : covariance f = some z) : z = k := by
  unfold covariance at hz
  cases hi : checkedInverse f.residual with
  | none => simp [hi] at hz
  | some ri =>
    simp only [hi] at hz
    injection hz with he; subst z
    have hd := full_factor_diagonalizes k f hs hf
    have hr := (checkedInverse_sound _ _ hi).2
    have ht := congrArg transpose hr
    simp only [transpose_mm,transpose_eye] at ht
    rw [← hd,← mm_assoc ri (mm f.residual k) (transpose f.residual),← mm_assoc ri f.residual k,hr,eye_mm,mm_assoc,ht,mm_eye]

end AxiomGP.Approximation.Vecchia
