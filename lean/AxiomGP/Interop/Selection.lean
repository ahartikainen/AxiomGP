import AxiomGP.Interop.Compatibility

/-! Round 015: select the lowest declared cost among compatible providers.
Cost is a declared score, not a proof of runtime or globally optimal execution. -/
namespace AxiomGP.Interop.Selection

structure Scored where
  candidate : ProviderCandidate
  cost : Nat
  deriving Repr

def best (r : ProviderRequest) : List Scored → Option Scored
  | [] => none
  | c::cs =>
    let tail := best r cs
    if providerEligible r c.candidate then
      match tail with
      | none => some c
      | some d => if c.cost ≤ d.cost then some c else some d
    else tail

theorem best_eligible (r : ProviderRequest) (cs : List Scored) (z : Scored)
    (h : best r cs = some z) : providerEligible r z.candidate = true := by
  induction cs with
  | nil => simp [best] at h
  | cons c cs ih =>
    simp only [best] at h
    split at h
    next hc =>
      cases ht : best r cs with
      | none => simp [ht] at h; subst z; exact hc
      | some d =>
        simp only [ht] at h
        split at h
        next _ => injection h with hz; subst z; exact hc
        next _ => exact ih (ht.trans h)
    next _ => exact ih h

theorem best_none (r : ProviderRequest) (cs : List Scored) (h : best r cs = none) :
    ∀ c ∈ cs, providerEligible r c.candidate = false := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [best] at h
    split at h
    next hc =>
      cases ht : best r cs with
      | none => simp [ht] at h
      | some d => simp only [ht] at h; split at h <;> contradiction
    next hc =>
      intro d hd
      rcases List.mem_cons.mp hd with hd | hd
      · subst d; simpa using hc
      · exact ih h d hd

/-- The selected candidate has minimal declared cost among eligible candidates. -/
theorem best_minimum (r : ProviderRequest) (cs : List Scored) (z : Scored)
    (h : best r cs = some z) : ∀ c ∈ cs, providerEligible r c.candidate = true → z.cost ≤ c.cost := by
  induction cs generalizing z with
  | nil => simp
  | cons c cs ih =>
    intro d hd he
    simp only [best] at h
    split at h
    next hc =>
      cases ht : best r cs with
      | none =>
        simp [ht] at h
        subst z
        rcases List.mem_cons.mp hd with hd | hd
        · subst d; exact le_refl _
        · rw [best_none r cs ht d hd] at he; contradiction
      | some b =>
        simp only [ht] at h
        split at h
        next hcb =>
          injection h with hz; subst z
          rcases List.mem_cons.mp hd with hd | hd
          · subst d; exact le_refl _
          · exact le_trans hcb (ih b ht d hd he)
        next hcb =>
          injection h with hz; subst z
          rcases List.mem_cons.mp hd with hd | hd
          · subst d; exact le_of_lt (lt_of_not_ge hcb)
          · exact ih b ht d hd he
    next hc =>
      rcases List.mem_cons.mp hd with hd | hd
      · subst d; contradiction
      · exact ih z h d hd he

end AxiomGP.Interop.Selection
