import AxiomGP.Likelihoods.FiniteBayes

/-! Round 024. Scalar Gaussian natural-parameter EP updates from finite
quadrature. Signed site precision is allowed; cavity and posterior precisions
must be positive. The quadrature and convergence errors are not certified. -/
namespace AxiomGP.Likelihoods.EP
open Linear BigOperators

structure Natural where
  precision : ℚ
  information : ℚ
  deriving Repr

def multiply (a b : Natural) : Natural := ⟨a.precision+b.precision,a.information+b.information⟩
def divide (a b : Natural) : Natural := ⟨a.precision-b.precision,a.information-b.information⟩

theorem multiply_divide (a b : Natural) : multiply (divide a b) b = a := by
  cases a; cases b; simp [multiply,divide]

def cavity (posterior site : Natural) : Option Natural :=
  let c := divide posterior site
  if 0 < c.precision then some c else none

theorem cavity_sound (p s c : Natural) (h : cavity p s = some c) : 0 < c.precision ∧ multiply c s = p := by
  unfold cavity at h
  dsimp only at h
  split at h
  next hc => injection h with he; subst c; exact ⟨hc,multiply_divide _ _⟩
  next _ => contradiction

def meanVariance {n : Nat} (nodes mass : QVec n) : Option (ℚ × ℚ) := do
  let p ← Processes.HMM.normalize mass
  let m := dot p nodes
  pure (m,∑ i, p i * (nodes i-m)^2)

theorem meanVariance_nonnegative {n : Nat} (x w : QVec n) (m v : ℚ)
    (h : meanVariance x w = some (m,v)) : 0 ≤ v := by
  unfold meanVariance at h
  cases hp : Processes.HMM.normalize w with
  | none => simp [hp] at h
  | some p =>
    simp only [hp] at h
    have hh := (Processes.HMM.normalize_mass w p hp).2
    injection h with he
    have hv := congrArg Prod.snd he
    dsimp only at hv
    rw [← hv]
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (hh i) (sq_nonneg _))

def project (m v : ℚ) : Option Natural := if 0 < v then some ⟨1/v,m/v⟩ else none

theorem project_sound (m v : ℚ) (a : Natural) (h : project m v = some a) :
    0 < a.precision ∧ a.information = m*a.precision ∧ a.precision*v = 1 := by
  unfold project at h
  split at h
  next hv =>
    injection h with he; subst a
    refine ⟨div_pos (by norm_num) hv,?_,?_⟩
    · dsimp only; ring
    · dsimp only; field_simp
  next _ => contradiction

def newSite {n : Nat} (posterior site : Natural) (nodes quadratureLikelihoodMass : QVec n) : Option Natural := do
  let c ← cavity posterior site
  let (m,v) ← meanVariance nodes quadratureLikelihoodMass
  let projected ← project m v
  pure (divide projected c)

/-- A convex combination of the old and new Gaussian natural parameters. -/
def damp (a b : Natural) (rate : ℚ) : Natural :=
  ⟨(1-rate)*a.precision+rate*b.precision,(1-rate)*a.information+rate*b.information⟩

theorem damp_positive (a b : Natural) (r : ℚ) (ha : 0 < a.precision) (hb : 0 < b.precision)
    (hr : 0 ≤ r) (hr1 : r ≤ 1) : 0 < (damp a b r).precision := by
  unfold damp
  dsimp only
  by_cases h : r = 0
  · subst r; simpa using ha
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hr1) ha.le) (mul_pos (lt_of_le_of_ne hr (Ne.symm h)) hb)

end AxiomGP.Likelihoods.EP
