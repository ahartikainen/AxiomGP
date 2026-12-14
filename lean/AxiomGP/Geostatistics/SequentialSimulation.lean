import AxiomGP.Foundations.Pathwise
import AxiomGP.Foundations.ConditioningIdentities

/-! Sequential Gaussian simulation reference using supplied standard-normal
innovations and rational square-root certificates. Exact hard observations are
represented by a zero-noise linear observation. The reference does not generate
random numbers or prove the full sequential conditional law in this module. -/
namespace AxiomGP.Geostatistics.Simulation
open Linear
variable {n : Nat}

def siteObservation (i : Fin n) : LinearObservation ℚ n 1 :=
  ⟨select (fun _ => i), vzero, mzero⟩

/-- Check the square root instead of rounding a negative or irrational variance.
A zero variance gives a deterministic observation and a rank-aware update. -/
def siteValue (x : Moments ℚ n) (i : Fin n) (root innovation : ℚ) : Option ℚ :=
  if 0 ≤ root ∧ root^2 = x.covariance i i then some (x.mean i + root*innovation) else none

theorem siteValue_sound (x : Moments ℚ n) (i : Fin n) (root innovation value : ℚ)
    (h : siteValue x i root innovation = some value) :
    0 ≤ root ∧ root^2 = x.covariance i i ∧ value = x.mean i + root*innovation := by
  unfold siteValue at h
  split at h
  next hv =>
    injection h with hz
    subst value
    exact ⟨hv.1,hv.2,rfl⟩
  next _ => contradiction

structure Site (n : Nat) where
  coordinate : Fin n
  root : ℚ
  innovation : ℚ

def siteStep (x : Moments ℚ n) (s : Site n) : Option (ℚ × Moments ℚ n) := do
  let v ← siteValue x s.coordinate s.root s.innovation
  let z ← Conditioning.conditionSupported (JointMoments.linear x (siteObservation s.coordinate)) (fun _ => v)
  pure (v,z.result.posterior)

def sequential (x : Moments ℚ n) : List (Site n) → Option (List ℚ × Moments ℚ n)
  | [] => some ([],x)
  | s::ss => do
    let (v,p) ← siteStep x s
    let (vs,z) ← sequential p ss
    pure (v::vs,z)

/-- A supplied supported innovation is interpolated exactly by the identity
observation, independently of the gain chosen for a singular covariance. -/
theorem identity_draw (p : QMat n n) (g : QMat n n) (z y w : QVec n)
    (hg : mm g p = p) (hw : mv p w = vsub y z) :
    vadd z (mv g (vsub y z)) = y := by
  rw [← hw, ← mv_mm, hg, hw]
  funext i; simp [vadd,vsub]

/-- A sequential realization has exactly one value for every accepted site. -/
theorem sequential_length (x : Moments ℚ n) (sites : List (Site n)) (vs : List ℚ) (z : Moments ℚ n)
    (h : sequential x sites = some (vs,z)) : vs.length = sites.length := by
  induction sites generalizing x vs z with
  | nil => simp [sequential] at h; simp [h.1.symm]
  | cons s ss ih =>
    simp only [sequential] at h
    cases hs : siteStep x s with
    | none => simp [hs] at h
    | some a =>
      obtain ⟨v,p⟩ := a
      simp only [hs] at h
      change (sequential p ss >>= fun a => some (v::a.1,a.2)) = some (vs,z) at h
      cases ht : sequential p ss with
      | none => simp [ht] at h
      | some a =>
        obtain ⟨ws,q⟩ := a
        simp [ht] at h
        have hl := ih p ws q ht
        simp [← h.1,hl]

end AxiomGP.Geostatistics.Simulation
