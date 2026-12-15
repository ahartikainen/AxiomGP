import AxiomGP.Structured.SparseLDL
import AxiomGP.GMRF.SelectedInverse

/-! Selected Takahashi recurrence with a dependency-closed mask. Successful
results are proved equal to the inverse on selected entries, using the
recurrence itself (not a dense inverse in the executable verifier). -/
namespace AxiomGP.GMRF.SparseMarginals
open Linear BigOperators Structured.SparseLDL
variable {n : Nat}

def Closed (l : QMat n n) (p : Pattern n) : Prop :=
  (∀ i, p i i = true) ∧ (∀ i j, p i j = p j i) ∧
  (∀ i k, i < k → l k i ≠ 0 → p i k = true) ∧
  (∀ i j k, i < j → i < k → p i j = true → l k i ≠ 0 → p k j = true)

instance (l : QMat n n) (p : Pattern n) : Decidable (Closed l p) := by unfold Closed; infer_instance

def tail (l z : QMat n n) (i j : Fin n) : ℚ :=
  ∑ k ∈ Finset.univ.filter (fun k => i < k ∧ l k i ≠ 0), l k i * z k j

theorem tail_dense (l z : QMat n n) (i j : Fin n) : tail l z i j = SelectedInverse.tailTerm l z i j := by
  unfold tail SelectedInverse.tailTerm
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : i < k
  · by_cases hl : l k i = 0 <;> simp [hk,hl]
  · simp [hk]

def Recurrence (f : LDL n) (p : Pattern n) (z : QMat n n) : Prop :=
  IsSymmetric z ∧ ∀ i j, i ≤ j → p i j = true →
    z i j = (if i = j then 1/f.diagonal i else 0) - tail f.lower z i j

instance (f : LDL n) (p : Pattern n) (z : QMat n n) : Decidable (Recurrence f p z) := by
  unfold Recurrence IsSymmetric; infer_instance

def step (f : LDL n) (p : Pattern n) (z : QMat n n) (i : Fin n) : QMat n n :=
  let w : QMat n n := fun a b =>
    if a = i ∧ i < b ∧ p i b = true then -tail f.lower z i b
    else if b = i ∧ i < a ∧ p i a = true then -tail f.lower z i a else z a b
  fun a b => if a = i ∧ b = i then 1/f.diagonal i - tail f.lower w i i else w a b

def raw (f : LDL n) (p : Pattern n) : QMat n n := (List.finRange n).reverse.foldl (step f p) mzero

def check (f : LDL n) (p : Pattern n) (z : QMat n n) : Option (QMat n n) :=
  if Closed f.lower p ∧ Recurrence f p z then some z else none

theorem check_sound (f : LDL n) (p : Pattern n) (z w : QMat n n) (h : check f p z = some w) :
    Closed f.lower p ∧ Recurrence f p w := by
  unfold check at h
  split at h
  next hc => injection h with hz; subst w; exact hc
  next _ => contradiction

def selected (f : LDL n) (p : Pattern n) : Option (QMat n n) := check f p (raw f p)

/-- A left inverse of a unit lower triangular matrix is unit lower triangular
on and above the diagonal. The proof uses forward substitution, not an inverse
axiom or invertibility assumption. -/
theorem triangular_inverse (l w : QMat n n) (hd : ∀ i, l i i = 1)
    (hl : ∀ i j, i < j → l i j = 0) (hw : mm l w = eye) :
    ∀ i j, i ≤ j → w i j = eye i j := by
  have aux : ∀ t : Nat, ∀ i j : Fin n, i.val = t → i ≤ j → w i j = eye i j := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro i j ht hij
      have he := congrFun (congrFun hw i) j
      unfold mm at he
      rw [Finset.sum_eq_single i] at he
      · simpa [hd i] using he
      · intro k _ hki
        rcases lt_or_gt_of_ne hki with hk | hk
        · rw [ih k.val (by change k.val < i.val at hk; omega) k j rfl (hk.le.trans hij)]
          simp [eye,diag,ne_of_lt (hk.trans_le hij)]
        · simp [hl i k hk]
      · simp
  intro i j hij; exact aux i.val i j rfl hij

theorem transpose_product_tail (l z : QMat n n) (i j : Fin n)
    (hd : ∀ i, l i i = 1) (hl : ∀ i j, i < j → l i j = 0) :
    mm (transpose l) z i j = z i j + tail l z i j := by
  rw [tail_dense]
  have he : z i j = ∑ k : Fin n, if k = i then z i j else 0 := by simp
  conv_rhs => rw [he]
  unfold SelectedInverse.tailTerm
  rw [← Finset.sum_add_distrib]
  unfold mm transpose
  apply Finset.sum_congr rfl
  intro k _
  rcases lt_trichotomy k i with hk | hk | hk
  · simp [hl k i hk,ne_of_lt hk,not_lt_of_ge hk.le]
  · subst k; simp [hd]
  · simp [ne_of_gt hk,hk]

theorem inverse_recurrence (a z : QMat n n) (f : LDL n) (p : Pattern n)
    (hf : f.Valid a) (hz : mm a z = eye) (hza : mm z a = eye) : Recurrence f p z := by
  have ha : f.reconstruct = a := funext (fun i => funext (hf.1 i))
  have hpsd : IsPSD a := by
    rw [← ha]
    exact congruence_psd (diag_psd f.diagonal (fun i => (hf.2.1 i).2.le)) f.lower
  have hs := two_sided_inverse_symmetric a z hpsd.1 hz hza
  refine ⟨fun i j => congrFun (congrFun hs j) i,?_⟩
  let w := mm (diag f.diagonal) (mm (transpose f.lower) z)
  have hw : mm f.lower w = eye := by
    dsimp [w]; rw [← mm_assoc,← mm_assoc]; change mm f.reconstruct z = eye; rw [ha,hz]
  intro i j hij _
  have he := triangular_inverse f.lower w (fun k => (hf.2.1 k).1) hf.2.2 hw i j hij
  have hentry : w i j = f.diagonal i * mm (transpose f.lower) z i j := by simp [w,mm,diag,ite_mul]
  rw [hentry,transpose_product_tail f.lower z i j (fun k => (hf.2.1 k).1) hf.2.2] at he
  have hd : f.diagonal i ≠ 0 := ne_of_gt (hf.2.1 i).2
  by_cases hij' : i = j
  · subst j; simp [eye,diag] at he ⊢
    have he' : z i i + tail f.lower z i i = 1 / f.diagonal i := by
      apply (eq_div_iff hd).2
      simpa [mul_comm] using he
    rw [one_div] at he'
    linarith
  · simp [eye,diag,hij'] at he ⊢
    have he' : z i j + tail f.lower z i j = 0 := he.resolve_left hd
    linarith

/-- A closed selected pattern has a unique solution to the triangular
recurrence. This uses descending induction, with off-diagonal entries before
the diagonal at each row. Omitted entries do not participate. -/
theorem recurrence_unique (f : LDL n) (p : Pattern n) (z w : QMat n n)
    (hc : Closed f.lower p) (hz : Recurrence f p z) (hw : Recurrence f p w) :
    ∀ i j, p i j = true → z i j = w i j := by
  have aux : ∀ t : Nat, ∀ i : Fin n, n - i.val = t → ∀ j, i ≤ j → p i j = true → z i j = w i j := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro i hi
      have hoff : ∀ j, i < j → p i j = true → z i j = w i j := by
        intro j hij hp
        have ht : tail f.lower z i j = tail f.lower w i j := by
          unfold tail
          apply Finset.sum_congr rfl
          intro k hk
          have hk' : i < k ∧ f.lower k i ≠ 0 := (Finset.mem_filter.mp hk).2
          have hkj := hc.2.2.2 i j k hij hk'.1 hp hk'.2
          by_cases h : k ≤ j
          · have hkval : k.val > i.val := hk'.1
            have hklt : n - k.val < t := by omega
            rw [ih (n-k.val) hklt k rfl j h hkj]
          · have hjval : j.val > i.val := hij
            have hjlt : n - j.val < t := by omega
            rw [hz.1 k j,hw.1 k j,ih (n-j.val) hjlt j rfl k (le_of_not_ge h) (hc.2.1 k j ▸ hkj)]
        rw [hz.2 i j hij.le hp,hw.2 i j hij.le hp,ht]
      intro j hij hp
      rcases lt_or_eq_of_le hij with hlt | heq
      · exact hoff j hlt hp
      · subst j
        have ht : tail f.lower z i i = tail f.lower w i i := by
          unfold tail
          apply Finset.sum_congr rfl
          intro k hk
          have hk' : i < k ∧ f.lower k i ≠ 0 := (Finset.mem_filter.mp hk).2
          rw [hz.1 k i,hw.1 k i,hoff k hk'.1 (hc.2.2.1 i k hk'.1 hk'.2)]
        rw [hz.2 i i le_rfl hp,hw.2 i i le_rfl hp,ht]
  intro i j hp
  by_cases h : i ≤ j
  · exact aux (n-i.val) i rfl j h hp
  · rw [hz.1 i j,hw.1 i j]
    exact aux (n-j.val) j rfl i (le_of_not_ge h) (hc.2.1 i j ▸ hp)

theorem selected_sound (a inverse z : QMat n n) (f : LDL n) (p : Pattern n)
    (hf : f.Valid a) (hi : mm a inverse = eye) (hj : mm inverse a = eye)
    (h : selected f p = some z) : ∀ i j, p i j = true → z i j = inverse i j := by
  obtain ⟨hc,hz⟩ := check_sound _ _ _ _ h
  exact recurrence_unique f p z inverse hc hz (inverse_recurrence a inverse f p hf hi hj)

/-- Use a symbolic sparse factor and the same pattern for selected inversion.
The recurrence certificate does not invoke dense inversion. -/
def marginalEntries (a : QMat n n) : Option (QMat n n) := do
  let p := symbolic a
  let f ← factor a p
  selected f p

theorem marginalEntries_sound (a inverse z : QMat n n)
    (hi : mm a inverse = eye) (hj : mm inverse a = eye) (h : marginalEntries a = some z) :
    ∀ i j, symbolic a i j = true → z i j = inverse i j := by
  unfold marginalEntries at h
  dsimp only at h
  cases hf : factor a (symbolic a) with
  | none => simp [hf] at h
  | some f =>
    simp only [hf] at h
    exact selected_sound a inverse z f (symbolic a) (factor_sound _ _ _ hf).1 hi hj h

end AxiomGP.GMRF.SparseMarginals
