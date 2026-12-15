import AxiomGP.Geostatistics.BLUP
import AxiomGP.Foundations.Algebra
import AxiomGP.Foundations.Inverse

/-! Round 019. Measurement-inclusive vector Gaussian energy elimination.
Elimination has an affine minimizing middle state. The proof below establishes
endpoint energy minimization and semantic associativity for successful blocks,
not a canonical compressed representation, Gaussian normalizers, or parallel
native execution. -/
namespace AxiomGP.StateSpace.BlockScan
open Linear
variable {n : Nat}

structure Segment (n : Nat) where
  a : QMat n n
  b : QMat n n
  c : QMat n n
  d : QVec n
  e : QVec n
  k : ℚ

def energy (s : Segment n) (x y : QVec n) : ℚ :=
  quadratic s.a x + 2*dot x (mv s.b y) + quadratic s.c y - 2*dot x s.d - 2*dot y s.e + s.k

def pivot (s t : Segment n) : QMat n n := madd s.c t.a

def rhs (s t : Segment n) (x z : QVec n) : QVec n :=
  vsub (vadd s.e t.d) (vadd (mv (transpose s.b) x) (mv t.b z))

def base (s t : Segment n) (x z : QVec n) : ℚ :=
  quadratic s.a x - 2*dot x s.d + quadratic t.c z - 2*dot z t.e + s.k + t.k

theorem pair_energy (s t : Segment n) (x y z : QVec n) :
    energy s x y + energy t y z = Geostatistics.predictionError (pivot s t) (rhs s t x z) (base s t x z) y := by
  unfold energy Geostatistics.predictionError pivot rhs base
  rw [quadratic_add_matrix, dot_sub_right, dot_add, dot_add, dot_mv_transpose s.b x y,
    dot_comm (mv (transpose s.b) x) y]
  ring

def middle (s t : Segment n) (x z : QVec n) : Option (QVec n) := solveVec (pivot s t) (rhs s t x z)

theorem middle_minimum (s t : Segment n) (x z y0 y : QVec n)
    (hp : IsPSD (pivot s t)) (h : middle s t x z = some y0) :
    energy s x y0 + energy t y0 z ≤ energy s x y + energy t y z := by
  rw [pair_energy, pair_energy]
  exact Geostatistics.blup_optimal _ _ _ _ _ hp (solveVec_residual _ _ _ h)

/-- Compile a pair to a reusable affine middle map using a checked pivot inverse.
This avoids solving a separate dense system for every endpoint query. -/
structure Reduced (n : Nat) where
  first : Segment n
  second : Segment n
  invPivot : QMat n n

def reduce (s t : Segment n) : Option (Reduced n) := do
  let pi ← checkedInverse (pivot s t)
  pure ⟨s,t,pi⟩

def minimizer (r : Reduced n) (x z : QVec n) : QVec n := mv r.invPivot (rhs r.first r.second x z)

def value (r : Reduced n) (x z : QVec n) : ℚ :=
  energy r.first x (minimizer r x z) + energy r.second (minimizer r x z) z

theorem reduce_sound (s t : Segment n) (r : Reduced n) (h : reduce s t = some r) :
    r.first = s ∧ r.second = t ∧ mm (pivot s t) r.invPivot = eye := by
  unfold reduce at h
  cases hi : checkedInverse (pivot s t) with
  | none => simp [hi] at h
  | some pi =>
    simp only [hi] at h
    injection h with he; subst r
    exact ⟨rfl,rfl,(checkedInverse_sound _ _ hi).1⟩

theorem reduced_minimum (s t : Segment n) (r : Reduced n) (x z y : QVec n)
    (hp : IsPSD (pivot s t)) (h : reduce s t = some r) :
    value r x z ≤ energy s x y + energy t y z := by
  obtain ⟨hs,ht,hi⟩ := reduce_sound s t r h
  have hm : mv (pivot s t) (minimizer r x z) = rhs s t x z := by
    unfold minimizer
    rw [← mv_mm,hi,hs,ht]
    funext i; simp [mv, dot, eye, diag, ite_mul]
  unfold value
  rw [hs,ht,pair_energy,pair_energy]
  exact Geostatistics.blup_optimal _ _ _ _ _ hp hm

/-- Semantic composition for any endpoint energy with an attained minimum.
No differentiability or dimensional restrictions enter this associativity law. -/
def Reduction {X : Type} (s t u : X → X → ℚ) : Prop :=
  (∀ x z y, u x z ≤ s x y + t y z) ∧ (∀ x z, ∃ y, u x z = s x y + t y z)

theorem reduction_assoc {X : Type} (s t u st tu lhs rhs : X → X → ℚ)
    (h1 : Reduction s t st) (h2 : Reduction t u tu)
    (h3 : Reduction st u lhs) (h4 : Reduction s tu rhs) : lhs = rhs := by
  funext x w
  obtain ⟨y,hy⟩ := h4.2 x w
  obtain ⟨z,hz⟩ := h2.2 y w
  obtain ⟨z',hz'⟩ := h3.2 x w
  obtain ⟨y',hy'⟩ := h1.2 x z'
  apply le_antisymm
  · have h5 := h3.1 x w z
    have h6 := h1.1 x z y
    linarith
  · have h5 := h4.1 x w y'
    have h6 := h2.1 y' w z'
    linarith

theorem reduce_isReduction (s t : Segment n) (r : Reduced n)
    (hp : IsPSD (pivot s t)) (h : reduce s t = some r) : Reduction (energy s) (energy t) (value r) := by
  refine ⟨fun x z y => reduced_minimum s t r x z y hp h, ?_⟩
  intro x z
  obtain ⟨hs,ht,_⟩ := reduce_sound s t r h
  exact ⟨minimizer r x z, by simp only [value,hs,ht]⟩

end AxiomGP.StateSpace.BlockScan
