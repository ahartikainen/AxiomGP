import AxiomGP.Foundations.Inverse
import AxiomGP.Geostatistics.BLUP

/-! Round 023. Finite rational resolvent mixtures and Galerkin coarse
corrections. Nonnegative shifted inverse mixtures preserve PSD. This is a
building block for fractional SPDEs, not an approximation-rate theorem for
fractional powers or a continuous PDE discretization theorem. -/
namespace AxiomGP.SPDE.Shifted
open Linear BigOperators
variable {n p : Nat}

def shifted (a : QMat n n) (shift : ℚ) : QMat n n := madd a (mscale shift eye)

theorem shifted_psd (a : QMat n n) (s : ℚ) (ha : IsPSD a) (hs : 0 ≤ s) : IsPSD (shifted a s) :=
  psd_add ha (psd_scale _ hs (diag_psd (fun _ => 1) (fun _ => by norm_num)))

def term (a : QMat n n) (shift weight : ℚ) : Option (QMat n n) := do
  if shift ≤ 0 ∨ weight < 0 then none else
    let b ← checkedInverse (shifted a shift)
    pure (mscale weight b)

theorem term_psd (a z : QMat n n) (s w : ℚ) (ha : IsPSD a) (h : term a s w = some z) : IsPSD z := by
  unfold term at h
  split at h
  next _ => contradiction
  next hv =>
    cases hi : checkedInverse (shifted a s) with
    | none => simp [hi] at h
    | some b =>
      simp only [hi] at h
      injection h with hz; subst z
      have hs : 0 ≤ s := le_of_lt (lt_of_not_ge (fun h => hv (Or.inl h)))
      have hw : 0 ≤ w := le_of_not_gt (fun h => hv (Or.inr h))
      exact psd_scale _ hw (checkedInverse_psd _ _ (shifted_psd a s ha hs) hi)

def mixture (a : QMat n n) : List (ℚ × ℚ) → Option (QMat n n)
  | [] => some mzero
  | (s,w)::xs => do
    let b ← term a s w
    let c ← mixture a xs
    pure (madd b c)

theorem mixture_psd (a z : QMat n n) (xs : List (ℚ × ℚ)) (ha : IsPSD a) (h : mixture a xs = some z) : IsPSD z := by
  induction xs generalizing z with
  | nil => simp [mixture] at h; subst z; exact psd_zero
  | cons sw xs ih =>
    obtain ⟨s,w⟩ := sw
    simp only [mixture] at h
    cases ht : term a s w with
    | none => simp [ht] at h
    | some b =>
      simp only [ht] at h
      cases hm : mixture a xs with
      | none => simp [hm] at h
      | some c =>
        simp only [hm] at h
        injection h with hz; subst z
        exact psd_add (term_psd a b s w ha ht) (ih c hm)

def coarse (a : QMat n n) (basis : QMat n p) : QMat p p := mm (mm (transpose basis) a) basis

theorem coarse_psd (a : QMat n n) (basis : QMat n p) (ha : IsPSD a) : IsPSD (coarse a basis) := by
  simpa only [coarse,transpose_transpose] using congruence_psd ha (transpose basis)

def coarseSolve (a : QMat n n) (basis : QMat n p) (r : QVec n) : Option (QVec p) :=
  solveVec (coarse a basis) (mv (transpose basis) r)

theorem coarse_residual (a : QMat n n) (basis : QMat n p) (r : QVec n) (z : QVec p)
    (h : coarseSolve a basis r = some z) : mv (transpose basis) (vsub r (mv a (mv basis z))) = vzero := by
  have he := solveVec_residual (coarse a basis) (mv (transpose basis) r) z h
  rw [mv_sub,← mv_mm,← mv_mm,← coarse,he,vsub_self]

theorem coarse_minimum (a : QMat n n) (basis : QMat n p) (r : QVec n) (z w : QVec p)
    (ha : IsPSD a) (h : coarseSolve a basis r = some z) :
    Geostatistics.predictionError (coarse a basis) (mv (transpose basis) r) 0 z ≤
    Geostatistics.predictionError (coarse a basis) (mv (transpose basis) r) 0 w :=
  Geostatistics.blup_optimal _ _ _ _ _ (coarse_psd a basis ha) (solveVec_residual _ _ _ h)

end AxiomGP.SPDE.Shifted
