import AxiomGP.Foundations.Solve

/-! Finite first/second-moment specifications. These are not assertions of Gaussianity.
A separate probability-law layer must connect these formulas to actual distributions. -/
namespace AxiomGP
open Linear
structure Moments (R : Type) (n : Nat) where
  mean : Vec R n
  covariance : Mat R n n

structure LinearObservation (R : Type) (n m : Nat) where
  operator : Mat R m n
  offset : Vec R m
  noise : Mat R m m

namespace Moments
variable {R : Type} {n m : Nat}
def transform [CommRing R] (x : Moments R n) (a : Mat R m n) (b : Vec R m)
    (q : Mat R m m) : Moments R m :=
  ⟨vadd (mv a x.mean) b, madd (mm (mm a x.covariance) (transpose a)) q⟩

def observe [CommRing R] (x : Moments R n) (o : LinearObservation R n m) : Moments R m :=
  transform x o.operator o.offset o.noise

def cross [CommSemiring R] (x : Moments R n) (o : LinearObservation R n m) : Mat R n m :=
  mm x.covariance (transpose o.operator)

theorem transform_mean [CommRing R] (x : Moments R n) (a : Mat R m n) (b : Vec R m)
    (q : Mat R m m) : (transform x a b q).mean = vadd (mv a x.mean) b := rfl

theorem transform_covariance [CommRing R] (x : Moments R n) (a : Mat R m n) (b : Vec R m)
    (q : Mat R m m) : (transform x a b q).covariance = madd (mm (mm a x.covariance) (transpose a)) q := rfl


theorem transform_psd [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (x : Moments R n) (a : Mat R m n) (b : Vec R m) (q : Mat R m m)
    (hp : IsPSD x.covariance) (hq : IsPSD q) : IsPSD (transform x a b q).covariance :=
  psd_add (congruence_psd hp a) hq

end Moments

/-- First/second moments of a target and observation pair, in that orientation. -/
structure JointMoments (R : Type) (n m : Nat) where
  target : Moments R n
  observed : Moments R m
  cross : Mat R n m

namespace JointMoments

def linear {R : Type} [CommRing R] {n m : Nat} (x : Moments R n)
    (o : LinearObservation R n m) : JointMoments R n m :=
  ⟨x, Moments.observe x o, Moments.cross x o⟩

end JointMoments

structure ConditioningResult (n m : Nat) where
  posterior : Moments ℚ n
  gain : Mat ℚ n m
  innovation : Vec ℚ m
  innovationCovariance : Mat ℚ m m

namespace Conditioning
variable {n m : Nat}

/-- Computes the right-side solution G S = C through a checked left-side solve. -/
def gain (s : Mat ℚ m m) (c : Mat ℚ n m) : Option (Mat ℚ n m) := do
  let z ← solve (transpose s) (transpose c)
  pure (transpose z)

theorem gain_residual (s : Mat ℚ m m) (c : Mat ℚ n m) (g : Mat ℚ n m)
    (h : gain s c = some g) : mm g s = c := by
  unfold gain at h
  cases hs : solve (transpose s) (transpose c) with
  | none => simp [hs] at h
  | some z =>
    simp only [hs] at h
    change some (transpose z) = some g at h
    injection h with hz
    subst g
    have he := congrArg transpose (solve_residual (transpose s) (transpose c) z hs)
    simpa only [transpose_mm, transpose_transpose] using he

/-- Linear prediction moment update. For Gaussian posterior semantics, the
probability-law conditioning theorem is a separate obligation. -/
def conditionJoint (x : JointMoments ℚ n m) (y : Vec ℚ m) : Option (ConditioningResult n m) := do
  let g ← gain x.observed.covariance x.cross
  let innovation := vsub y x.observed.mean
  pure ⟨⟨vadd x.target.mean (mv g innovation),
    msub x.target.covariance (mm g (transpose x.cross))⟩, g, innovation, x.observed.covariance⟩

def condition (x : Moments ℚ n) (o : LinearObservation ℚ n m) (y : Vec ℚ m) :
    Option (ConditioningResult n m) := conditionJoint (JointMoments.linear x o) y

theorem conditionJoint_gain (x : JointMoments ℚ n m) (y : Vec ℚ m) (z : ConditioningResult n m)
    (h : conditionJoint x y = some z) : mm z.gain z.innovationCovariance = x.cross := by
  unfold conditionJoint at h
  cases hg : gain x.observed.covariance x.cross with
  | none => simp [hg] at h
  | some g =>
    simp only [hg] at h
    injection h with hz
    subst z
    exact gain_residual x.observed.covariance x.cross g hg

/-- Joseph update is an alternative algebraic expression, not a floating-point certificate. -/
def joseph (p : Mat ℚ n n) (h : Mat ℚ m n) (r : Mat ℚ m m) (g : Mat ℚ n m) : Mat ℚ n n :=
  let a := msub eye (mm g h)
  madd (mm (mm a p) (transpose a)) (mm (mm g r) (transpose g))


theorem joseph_psd (p : Mat ℚ n n) (h : Mat ℚ m n) (r : Mat ℚ m m) (g : Mat ℚ n m)
    (hp : IsPSD p) (hr : IsPSD r) : IsPSD (joseph p h r g) :=
  psd_add (congruence_psd hp (msub eye (mm g h))) (congruence_psd hr g)

end Conditioning
end AxiomGP
