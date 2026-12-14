import AxiomGP.Foundations.Degenerate
import AxiomGP.Foundations.Algebra

/-! A common linear latent representation of target and observation. Independent
measurement noise can be included as extra source coordinates. This provides a
reference for GP pathwise conditioning, conditional simulation and smoothing. -/
namespace AxiomGP.Pathwise
open Linear
variable {R : Type} {d n m : Nat}

structure JointOperator (R : Type) (d n m : Nat) where
  target : Mat R n d
  observation : Mat R m d

def cross [CommSemiring R] (p : Mat R d d) (a : Mat R n d) (b : Mat R m d) : Mat R n m :=
  mm (mm a p) (transpose b)

def joint [CommRing R] (x : Moments R d) (o : JointOperator R d n m) : JointMoments R n m :=
  ⟨⟨mv o.target x.mean, cross x.covariance o.target o.target⟩,
   ⟨mv o.observation x.mean, cross x.covariance o.observation o.observation⟩,
   cross x.covariance o.target o.observation⟩

def residual [CommRing R] (o : JointOperator R d n m) (g : Mat R n m) : Mat R n d :=
  msub o.target (mm g o.observation)

theorem residual_cross_zero [CommRing R] (p : Mat R d d) (o : JointOperator R d n m)
    (g : Mat R n m) (hg : mm g (cross p o.observation o.observation) = cross p o.target o.observation) :
    cross p (residual o g) o.observation = mzero := by
  unfold cross residual at *
  rw [mm_sub_left, mm_sub_left, mm_assoc g o.observation p, mm_assoc g (mm o.observation p), hg]
  exact msub_self _

theorem cross_transpose [CommRing R] (p : Mat R d d) (a : Mat R n d) (b : Mat R m d)
    (hp : IsSymmetric p) : transpose (cross p a b) = cross p b a := by
  simp [cross, transpose_mm, transpose_transpose, transpose_of_symmetric hp, mm_assoc]

theorem residual_covariance [CommRing R] (p : Mat R d d) (o : JointOperator R d n m)
    (g : Mat R n m) (hp : IsSymmetric p)
    (hg : mm g (cross p o.observation o.observation) = cross p o.target o.observation) :
    cross p (residual o g) (residual o g) =
      msub (cross p o.target o.target) (mm g (transpose (cross p o.target o.observation))) := by
  have hz := residual_cross_zero p o g hg
  have hstep : cross p (residual o g) (residual o g) =
      msub (cross p (residual o g) o.target) (mm (cross p (residual o g) o.observation) (transpose g)) := by
    simp [cross, residual, transpose_sub, transpose_mm, mm_sub_right, mm_assoc]
  rw [hstep, hz, mm_zero_left]
  simp only [cross, residual, mm_sub_left, mm_assoc]
  simp only [transpose_mm, transpose_transpose, transpose_of_symmetric hp, mm_assoc]
  funext i j
  simp [msub, mzero]

theorem residual_covariance_psd [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (p : Mat R d d) (o : JointOperator R d n m) (g : Mat R n m) (hp : IsPSD p) :
    IsPSD (cross p (residual o g) (residual o g)) := congruence_psd hp _

/-- Apply the Matheron update to a supplied latent draw. -/
def draw [CommRing R] (o : JointOperator R d n m) (g : Mat R n m) (z : Vec R d) (y : Vec R m) : Vec R n :=
  vadd (mv o.target z) (mv g (vsub y (mv o.observation z)))

theorem draw_affine [CommRing R] (o : JointOperator R d n m) (g : Mat R n m) (z : Vec R d) (y : Vec R m) :
    draw o g z y = vadd (mv (residual o g) z) (mv g y) := by
  simp only [draw, residual, mv_sub]
  have he : mv (msub o.target (mm g o.observation)) z = vsub (mv o.target z) (mv (mm g o.observation) z) := by
    funext i
    simp [mv, dot, msub, vsub, sub_mul, Finset.sum_sub_distrib]
  rw [he, mv_mm]
  funext i
  simp [vadd, vsub]
  ring

/-- Checked gain and supported observation. No RNG is invoked: caller supplies
one draw from the full joint source law. -/
def checkedDraw (x : Moments ℚ d) (o : JointOperator ℚ d n m) (z : QVec d) (y : QVec m) : Option (QVec n) := do
  let r ← Conditioning.conditionSupported (joint x o) y
  pure (draw o r.result.gain z y)

theorem checkedDraw_affine (x : Moments ℚ d) (o : JointOperator ℚ d n m) (z : QVec d) (y : QVec m)
    (v : QVec n) (h : checkedDraw x o z y = some v) :
    ∃ g, mm g (cross x.covariance o.observation o.observation) = cross x.covariance o.target o.observation ∧
      v = vadd (mv (residual o g) z) (mv g y) := by
  unfold checkedDraw at h
  cases hr : Conditioning.conditionSupported (joint x o) y with
  | none => simp [hr] at h
  | some r =>
    simp [hr] at h
    subst v
    exact ⟨r.result.gain, (Conditioning.conditionSupported_sound _ _ _ hr).2, draw_affine _ _ _ _⟩

end AxiomGP.Pathwise
