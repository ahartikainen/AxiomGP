import AxiomGP.Processes.Backward
import Mathlib.Tactic.FieldSimp

/-! Complete finite-state forward/backward trace with pairwise smoothing
masses for expected transition counts. Each accepted mass is normalized;
likelihoods must be nonnegative and impossible evidence is rejected. -/
namespace AxiomGP.Processes.HMM
open Linear BigOperators
variable {n : Nat}

def Distribution (p : QVec n) : Prop := (∑ i, p i) = 1 ∧ ∀ i, 0 ≤ p i

theorem normalize_distribution (p : QVec n) (h : Distribution p) : normalize p = some p := by
  have hp := h.1
  have hn := h.2
  simp [normalize,hp,hn]

theorem smooth_terminal (p : QVec n) (hp : Distribution p) : smoothMass p (fun _ => 1) = some p := by
  unfold smoothMass
  rw [ite_eq_left ⟨hp.2,fun _ => zero_le_one⟩]
  simpa only [mul_one] using normalize_distribution p hp

structure Smoothed (n : Nat) where
  forwardMass : QVec n
  backwardMass : QVec n
  posterior : QVec n

structure Trace (n : Nat) where
  head : Smoothed n
  tail : List (Smoothed n)

def scanFrom (k : MarkovKernel n) (p : QVec n) : List (QVec n) → Option (Trace n)
  | [] => some ⟨⟨p,fun _ => 1,p⟩,[]⟩
  | likelihood::rest => do
    if ¬(∀ i, 0 ≤ likelihood i) then none else
      let q ← forwardStep k p likelihood
      let next ← scanFrom k q rest
      let beta := backwardStep k likelihood next.head.backwardMass
      let s ← smoothMass p beta
      pure ⟨⟨p,beta,s⟩,next.head::next.tail⟩

def scan (k : MarkovKernel n) (initial : QVec n) (likelihoods : List (QVec n)) : Option (Trace n) := do
  let p ← normalize initial
  scanFrom k p likelihoods

def EntryValid (e : Smoothed n) : Prop := Distribution e.forwardMass ∧
  (∀ i, 0 ≤ e.backwardMass i) ∧ Distribution e.posterior ∧
  smoothMass e.forwardMass e.backwardMass = some e.posterior

theorem scanFrom_sound (k : MarkovKernel n) (p : QVec n) (likelihoods : List (QVec n)) (z : Trace n)
    (hp : Distribution p) (h : scanFrom k p likelihoods = some z) :
    z.head.forwardMass = p ∧ z.head.backwardMass = backward k likelihoods ∧
    z.tail.length = likelihoods.length ∧ (∀ e ∈ z.head::z.tail, EntryValid e) := by
  induction likelihoods generalizing p z with
  | nil =>
    simp [scanFrom] at h; subst z
    refine ⟨rfl,rfl,rfl,?_⟩
    intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    subst e
    exact ⟨hp,fun _ => zero_le_one,hp,smooth_terminal p hp⟩
  | cons l ls ih =>
    simp only [scanFrom] at h
    split at h
    next _ => contradiction
    next hl =>
      have hn : ∀ i, 0 ≤ l i := not_not.mp hl
      cases hf : forwardStep k p l with
      | none => simp [hf] at h
      | some q =>
        simp only [hf] at h
        change (do
          let next ← scanFrom k q ls
          let s ← smoothMass p (backwardStep k l next.head.backwardMass)
          pure (⟨⟨p,backwardStep k l next.head.backwardMass,s⟩,next.head::next.tail⟩ : Trace n)) = some z at h
        cases ht : scanFrom k q ls with
        | none => simp [ht] at h
        | some next =>
          simp only [ht] at h
          change (smoothMass p (backwardStep k l next.head.backwardMass) >>= fun s =>
            some (⟨⟨p,backwardStep k l next.head.backwardMass,s⟩,next.head::next.tail⟩ : Trace n)) = some z at h
          cases hs : smoothMass p (backwardStep k l next.head.backwardMass) with
          | none => simp [hs] at h
          | some s =>
            simp only [hs] at h
            injection h with hz; subst z
            obtain ⟨_,hb,hlen,hall⟩ := ih q next (forward_mass _ _ _ _ hf) ht
            refine ⟨rfl,?_,by simp [hlen],?_⟩
            · change backwardStep k l next.head.backwardMass = backward k (l::ls)
              rw [hb]; rfl
            · intro e he
              simp only [List.mem_cons] at he
              rcases he with he | he | he
              · subst e
                have hv := hall next.head (by simp)
                exact ⟨hp,backward_nonnegative _ _ _ hn hv.2.1,smoothMass_valid _ _ _ hs,hs⟩
              · subst e; exact hall next.head (by simp)
              · exact hall e (by simp [he])

theorem scan_sound (k : MarkovKernel n) (initial : QVec n) (likelihoods : List (QVec n)) (z : Trace n)
    (h : scan k initial likelihoods = some z) :
    z.tail.length = likelihoods.length ∧ (∀ e ∈ z.head::z.tail, EntryValid e) := by
  unfold scan at h
  cases hp : normalize initial with
  | none => simp [hp] at h
  | some p =>
    simp only [hp] at h
    exact (scanFrom_sound _ _ _ _ (normalize_mass _ _ hp) h).2.2

/-- The unnormalized probability of a state pair, including all future data. -/
def pairWeight (k : MarkovKernel n) (alpha likelihood beta : QVec n) : QMat n n :=
  fun i j => alpha i * k.transition i j * likelihood j * beta j

def pairTotal (w : QMat n n) : ℚ := ∑ i, ∑ j, w i j

theorem pair_row (k : MarkovKernel n) (alpha likelihood beta : QVec n) (i : Fin n) :
    (∑ j, pairWeight k alpha likelihood beta i j) = alpha i * backwardStep k likelihood beta i := by
  simp only [pairWeight,backwardStep,mv,dot,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _; ring

theorem pair_column (k : MarkovKernel n) (alpha likelihood beta : QVec n) (j : Fin n) :
    (∑ i, pairWeight k alpha likelihood beta i j) = propagate k alpha j * likelihood j * beta j := by
  simp only [pairWeight,propagate,mv,dot,transpose,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _; ring

def pairPosterior (k : MarkovKernel n) (alpha likelihood beta : QVec n) : Option (QMat n n) :=
  let w := pairWeight k alpha likelihood beta
  let s := pairTotal w
  if 0 < s ∧ (∀ i, 0 ≤ alpha i) ∧ (∀ i, 0 ≤ likelihood i) ∧ (∀ i, 0 ≤ beta i) then
    some (fun i j => w i j / s)
  else none

theorem pairPosterior_sound (k : MarkovKernel n) (alpha likelihood beta : QVec n) (p : QMat n n)
    (h : pairPosterior k alpha likelihood beta = some p) :
    pairTotal p = 1 ∧ (∀ i j, 0 ≤ p i j) ∧
    (∀ i j, pairTotal (pairWeight k alpha likelihood beta) * p i j = pairWeight k alpha likelihood beta i j) := by
  unfold pairPosterior at h
  dsimp only at h
  split at h
  next hs =>
    injection h with hp; subst p
    refine ⟨?_,?_,?_⟩
    · unfold pairTotal
      simp only [← Finset.sum_div]
      exact div_self (ne_of_gt hs.1)
    · intro i j
      unfold pairWeight
      exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hs.2.1 i) (k.nonnegative i j)) (hs.2.2.1 j)) (hs.2.2.2 j)) hs.1.le
    · intro i j
      field_simp [ne_of_gt hs.1]
  next _ => contradiction

theorem pairPosterior_row (k : MarkovKernel n) (alpha likelihood beta : QVec n) (p : QMat n n)
    (h : pairPosterior k alpha likelihood beta = some p) (i : Fin n) :
    pairTotal (pairWeight k alpha likelihood beta) * (∑ j, p i j) = alpha i * backwardStep k likelihood beta i := by
  rw [Finset.mul_sum,← pair_row]
  exact Finset.sum_congr rfl (fun j _ => (pairPosterior_sound _ _ _ _ _ h).2.2 i j)

theorem pairPosterior_column (k : MarkovKernel n) (alpha likelihood beta : QVec n) (p : QMat n n)
    (h : pairPosterior k alpha likelihood beta = some p) (j : Fin n) :
    pairTotal (pairWeight k alpha likelihood beta) * (∑ i, p i j) = propagate k alpha j * likelihood j * beta j := by
  rw [Finset.mul_sum,← pair_column]
  exact Finset.sum_congr rfl (fun i _ => (pairPosterior_sound _ _ _ _ _ h).2.2 i j)

end AxiomGP.Processes.HMM
