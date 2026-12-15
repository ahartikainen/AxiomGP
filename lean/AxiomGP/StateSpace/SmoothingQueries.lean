import AxiomGP.StateSpace.Trace

/-! Fixed-point and fixed-lag queries over the rank-aware reference trace.
Recompute the required suffix; no online storage or complexity guarantee.
An accepted full smoother implies identical suffix results. -/
namespace AxiomGP.StateSpace.Trace
open Linear
variable {n : Nat}

theorem smooth_drop (last : Moments ℚ n) (edges : List (Edge n)) (k : Nat)
    (head : Moments ℚ n) (tail : List (Moments ℚ n)) (hk : k ≤ edges.length)
    (h : smooth last edges = some (head,tail)) :
    ∃ z zs, smooth last (edges.drop k) = some (z,zs) ∧ (head::tail).drop k = z::zs := by
  induction edges generalizing k head tail with
  | nil =>
    have he : k = 0 := by simpa using hk
    subst k
    exact ⟨head,tail,h,rfl⟩
  | cons e es ih =>
    cases k with
    | zero => exact ⟨head,tail,h,rfl⟩
    | succ k =>
      simp only [smooth] at h
      cases ht : smooth last es with
      | none => simp [ht] at h
      | some pair =>
        obtain ⟨next,xs⟩ := pair
        simp only [ht] at h
        change (reverseKernel e.filtered e.transition >>= fun b => some (predict b next,next::xs)) = some (head,tail) at h
        cases hb : reverseKernel e.filtered e.transition with
        | none => simp [hb] at h
        | some b =>
          simp [hb] at h
          obtain ⟨rfl,rfl⟩ := h
          have hk' : k ≤ es.length := by simpa using hk
          obtain ⟨z,zs,hs,hd⟩ := ih k next xs hk' ht
          exact ⟨z,zs,hs,hd⟩

def fixedPoint (h : History n) (index : Nat) : Option (Moments ℚ n) :=
  if index ≤ h.edges.length then (smooth h.terminal (h.edges.drop index)).map Prod.fst else none

theorem fixedPoint_agrees (h : History n) (i : Nat) (head : Moments ℚ n) (tail : List (Moments ℚ n))
    (hi : i ≤ h.edges.length) (hs : smooth h.terminal h.edges = some (head,tail)) :
    ∃ z zs, fixedPoint h i = some z ∧ (head::tail).drop i = z::zs := by
  obtain ⟨z,zs,hz,hd⟩ := smooth_drop _ _ i _ _ hi hs
  exact ⟨z,zs,by simp [fixedPoint,hi,hz],hd⟩

theorem fixedPoint_outside (h : History n) (i : Nat) (hi : h.edges.length < i) : fixedPoint h i = none := by
  simp [fixedPoint,not_le_of_gt hi]

def fixedLag (h : History n) (lag : Nat) : Option (Moments ℚ n × List (Moments ℚ n)) :=
  smooth h.terminal (h.edges.drop (h.edges.length-lag))

theorem fixedLag_agrees (h : History n) (lag : Nat) (head : Moments ℚ n) (tail : List (Moments ℚ n))
    (hs : smooth h.terminal h.edges = some (head,tail)) :
    ∃ z zs, fixedLag h lag = some (z,zs) ∧
      (head::tail).drop (h.edges.length-lag) = z::zs :=
  smooth_drop _ _ _ _ _ (Nat.sub_le _ _) hs

theorem fixedLag_full (h : History n) (lag : Nat) (hl : h.edges.length ≤ lag) :
    fixedLag h lag = smooth h.terminal h.edges := by
  simp [fixedLag,Nat.sub_eq_zero_of_le hl]

theorem fixedLag_sound (h : History n) (lag : Nat) (z : Moments ℚ n) (zs : List (Moments ℚ n))
    (hv : Valid h) (hs : fixedLag h lag = some (z,zs)) : zs.length ≤ lag ∧
      (∀ x ∈ z::zs, IsPSD x.covariance) := by
  have he : ∀ e ∈ h.edges.drop (h.edges.length-lag), IsPSD e.filtered.covariance ∧ IsPSD e.transition.noise :=
    fun e he => hv.2 e (List.mem_of_mem_drop he)
  obtain ⟨hl,hpsd⟩ := smooth_sound _ _ _ _ hv.1 he hs
  refine ⟨?_,hpsd⟩
  rw [hl,List.length_drop]
  omega

end AxiomGP.StateSpace.Trace
