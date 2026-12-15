import AxiomGP.Geostatistics.RankTransforms
import AxiomGP.Likelihoods.FiniteBayes

/-! A finite weighted bank of complete categorical fields. Conditioning is
exact on the discrete empirical distribution, including simultaneous hard
constraints, not a surrogate model for an arbitrary continuous random field. -/
namespace AxiomGP.Geostatistics.FieldBank
open Linear BigOperators
variable {n c b : Nat}

def indicator (event : Fin b → Bool) : QVec b := fun i => if event i then 1 else 0

def condition (p : QVec b) (event : Fin b → Bool) : Option (QVec b) :=
  Likelihoods.FiniteBayes.update p (indicator event)

def evidence (p : QVec b) (event : Fin b → Bool) : ℚ := dot p (indicator event)

theorem condition_positive (p : QVec b) (event : Fin b → Bool) (z : QVec b)
    (h : condition p event = some z) : 0 < evidence p event ∧ (∑ i, p i) = 1 ∧ ∀ i, 0 ≤ p i := by
  unfold condition Likelihoods.FiniteBayes.update at h
  split at h
  next hv =>
    unfold Processes.HMM.normalize at h
    dsimp only at h
    split at h
    next hs => exact ⟨hs.1,hv.2.2,hv.1⟩
    next _ => contradiction
  next _ => contradiction

theorem condition_mass (p : QVec b) (event : Fin b → Bool) (z : QVec b)
    (h : condition p event = some z) : (∑ i, z i)=1 ∧ ∀ i,0 ≤ z i :=
  Likelihoods.FiniteBayes.update_simplex _ _ _ h

theorem condition_formula (p : QVec b) (event : Fin b → Bool) (z : QVec b)
    (h : condition p event = some z) (i : Fin b) : z i = p i * indicator event i / evidence p event := by
  have he := Likelihoods.FiniteBayes.update_balance _ _ _ h i
  have hp := (condition_positive _ _ _ h).1
  apply (eq_div_iff (ne_of_gt hp)).2
  simpa [evidence,Likelihoods.FiniteBayes.evidence,mul_comm] using he

theorem condition_support (p : QVec b) (event : Fin b → Bool) (z : QVec b)
    (h : condition p event = some z) (i : Fin b) (hz : 0 < z i) : event i = true := by
  by_contra hn
  have hf : event i = false := Bool.eq_false_of_not_eq_true hn
  have he := condition_formula p event z h i
  simp [indicator,hf] at he
  linarith

theorem indicator_intersection (e f : Fin b → Bool) (i : Fin b) :
    indicator (fun i => e i && f i) i = indicator e i * indicator f i := by
  cases he : e i <;> cases hf : f i <;> simp [indicator,he,hf]

theorem evidence_intersection (p q : QVec b) (e f : Fin b → Bool) (h : condition p e = some q) :
    evidence p (fun i => e i && f i) = evidence p e * evidence q f := by
  unfold evidence dot
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [indicator_intersection,condition_formula p e q h]
  have he := (condition_positive p e q h).1
  change p i * (indicator e i * indicator f i) = evidence p e * (p i * indicator e i / evidence p e * indicator f i)
  field_simp [ne_of_gt he]

theorem condition_compose (p q z : QVec b) (e f : Fin b → Bool)
    (h : condition p e = some q) (hz : condition q f = some z) :
    condition p (fun i => e i && f i) = some z := by
  obtain ⟨hp,hs,hn⟩ := condition_positive p e q h
  have hq := (condition_positive q f z hz).1
  have he := evidence_intersection p q e f h
  have hpos : 0 < evidence p (fun i => e i && f i) := by rw [he]; exact mul_pos hp hq
  unfold condition Likelihoods.FiniteBayes.update
  rw [ite_eq_left ⟨hn,fun i => by unfold indicator; split <;> norm_num,hs⟩]
  unfold Processes.HMM.normalize
  change (if 0 < evidence p (fun i => e i && f i) ∧ (∀ i, 0 ≤ p i * indicator (fun i => e i && f i) i)
    then some (fun i => p i * indicator (fun i => e i && f i) i / evidence p (fun i => e i && f i)) else none) = some z
  rw [ite_eq_left ⟨hpos,fun i => mul_nonneg (hn i) (by unfold indicator; split <;> norm_num)⟩]
  congr 1
  funext i
  rw [condition_formula q f z hz,condition_formula p e q h,indicator_intersection,he]
  field_simp [ne_of_gt hp,ne_of_gt hq]

theorem cdf_increment (p : QVec b) (i : Fin b) : Categorical.cdf p (i.val+1) = Categorical.cdf p i.val + p i := by
  have he : (∑ j : Fin b, if j = i then p j else 0) = p i := by simp
  rw [← he]
  unfold Categorical.cdf
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j = i
  · subst j; simp
  · have hn : j.val ≠ i.val := fun hv => h (Fin.ext hv)
    by_cases hj : j.val < i.val
    · have hlt : j.val < i.val+1 := by omega
      simp [h,hj,hlt]
    · have hlt : ¬ j.val < i.val+1 := by omega
      simp [h,hj,hlt]

theorem choose_positive (p : QVec b) (u : ℚ) (i : Fin b) (h : Categorical.choose p u = some i) : 0 < p i := by
  have hv := Categorical.choose_sound p u i h
  rw [cdf_increment] at hv
  linarith

def matchesField (fields : Fin b → Vec (Fin c) n) (obs : List (Fin n × Fin c)) (i : Fin b) : Bool :=
  obs.all (fun o => fields i o.1 == o.2)

def draw (fields : Fin b → Vec (Fin c) n) (p : QVec b) (obs : List (Fin n × Fin c)) (u : ℚ) : Option (Fin b) := do
  let q ← condition p (matchesField fields obs)
  Categorical.choose q u

theorem draw_hard (fields : Fin b → Vec (Fin c) n) (p : QVec b) (obs : List (Fin n × Fin c))
    (u : ℚ) (i : Fin b) (h : draw fields p obs u = some i) : ∀ o ∈ obs, fields i o.1 = o.2 := by
  unfold draw at h
  cases hq : condition p (matchesField fields obs) with
  | none => simp [hq] at h
  | some q =>
    simp only [hq] at h
    have hs := condition_support _ _ _ hq i (choose_positive q u i h)
    intro o ho
    exact of_decide_eq_true (by simpa [matchesField,List.all_eq_true] using (List.all_eq_true.mp hs o ho))

theorem draw_total (fields : Fin b → Vec (Fin c) n) (p q : QVec b) (obs : List (Fin n × Fin c)) (u : ℚ)
    (hq : condition p (matchesField fields obs) = some q) (hu : 0 ≤ u) (hv : u < 1) : ∃ i, draw fields p obs u = some i := by
  obtain ⟨hs,hn⟩ := condition_mass _ _ _ hq
  obtain ⟨i,hi⟩ := RankTransforms.choose_complete q u hu hv hn hs
  exact ⟨i,by simp [draw,hq,hi]⟩

end AxiomGP.Geostatistics.FieldBank
