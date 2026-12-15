import AxiomGP.Geostatistics.RankKriging
import AxiomGP.Foundations.JointCovariance

/-! Simultaneous universal/co-kriging for finitely many target linear
functionals. A single shared observation covariance and drift design is used.
The output retains the entire prediction-error covariance, not only its diagonal. -/
namespace AxiomGP.Geostatistics.JointKriging
open Linear BigOperators Conditioning
variable {n m p : Nat}

structure Fit (m n p : Nat) where
  weights : QMat m n
  multiplier : QMat m p

def fit (s : QMat n n) (c : QMat m n) (f : QMat n p) (target : QMat m p) : Option (Fit m n p) :=
  let rows := fun i => universalRankAware s (c i) f (target i)
  if h : ∀ i, (rows i).isSome then
    some ⟨fun i => ((rows i).get (h i)).primal,fun i => ((rows i).get (h i)).multiplier⟩
  else none

theorem fit_rows (s : QMat n n) (c : QMat m n) (f : QMat n p) (target : QMat m p)
    (z : Fit m n p) (h : fit s c f target = some z) (i : Fin m) :
    universalRankAware s (c i) f (target i) = some ⟨z.weights i,z.multiplier i⟩ := by
  unfold fit at h
  dsimp only at h
  split at h
  next hs =>
    injection h with hz; subst z
    have he := (Option.some_get (hs i)).symm
    exact he
  next _ => contradiction

theorem fit_drift (s : QMat n n) (c : QMat m n) (f : QMat n p) (target : QMat m p)
    (z : Fit m n p) (h : fit s c f target = some z) : mm z.weights f = target := by
  funext i j
  have he := (solveRankKKT_valid (krigingProblem s (c i) f (target i)) ⟨z.weights i,z.multiplier i⟩ (fit_rows _ _ _ _ z h i)).1
  change mv (transpose f) (z.weights i) = target i at he
  have hh := congrFun he j
  simp only [mv,dot,transpose,mm] at hh ⊢
  rw [← hh]
  apply Finset.sum_congr rfl; intro k _; ring

theorem fit_normal (s : QMat n n) (c : QMat m n) (f : QMat n p) (target : QMat m p)
    (z : Fit m n p) (hs : IsSymmetric s) (h : fit s c f target = some z) :
    madd (mm z.weights s) (mm z.multiplier (transpose f)) = c := by
  funext i j
  have he := (solveRankKKT_valid (krigingProblem s (c i) f (target i)) ⟨z.weights i,z.multiplier i⟩ (fit_rows _ _ _ _ z h i)).2
  change vadd (mv s (z.weights i)) (mv (transpose (transpose f)) (z.multiplier i)) = c i at he
  rw [transpose_transpose] at he
  have hh := congrFun he j
  simp only [mv,dot,vadd,mm,madd,transpose] at hh ⊢
  rw [← hh]
  congr 1
  · apply Finset.sum_congr rfl; intro k _; rw [hs k j,mul_comm]
  · apply Finset.sum_congr rfl; intro k _; ring

def predict (z : Fit m n p) (y : QVec n) : QVec m := mv z.weights y

theorem reproduce_drift (s : QMat n n) (c : QMat m n) (f : QMat n p) (target : QMat m p)
    (z : Fit m n p) (beta : QVec p) (h : fit s c f target = some z) : predict z (mv f beta) = mv target beta := by
  rw [predict,← mv_mm,fit_drift _ _ _ _ z h]

def errorCov (x : JointMoments ℚ m n) (w : QMat m n) : QMat m m :=
  madd (msub (msub x.target.covariance (mm w (transpose x.cross))) (mm x.cross (transpose w)))
    (mm (mm w x.observed.covariance) (transpose w))

theorem errorCov_residual (x : JointMoments ℚ m n) (w : QMat m n)
    (hp : IsPSD (jointCovariance x)) : errorCov x w =
      Pathwise.cross (jointCovariance x) (msub targetSelect (mm w observedSelect)) (msub targetSelect (mm w observedSelect)) := by
  let t : QMat m (m+n) := targetSelect
  let o : QMat n (m+n) := observedSelect
  let b := jointCovariance x
  have h1 : Pathwise.cross b t t = x.target.covariance := joint_target x
  have h2 : Pathwise.cross b t o = x.cross := joint_cross x
  have h3 : Pathwise.cross b o o = x.observed.covariance := joint_observed x
  have h4 : Pathwise.cross b o t = transpose x.cross := by rw [← h2,Pathwise.cross_transpose _ _ _ hp.1]
  change errorCov x w = Pathwise.cross b (msub t (mm w o)) (msub t (mm w o))
  have he : Pathwise.cross b (msub t (mm w o)) (msub t (mm w o)) =
      msub (msub (Pathwise.cross b t t) (mm w (Pathwise.cross b o t)))
        (msub (mm (Pathwise.cross b t o) (transpose w)) (mm (mm w (Pathwise.cross b o o)) (transpose w))) := by
    simp only [Pathwise.cross,transpose_sub,transpose_mm,mm_sub_left,mm_sub_right,mm_assoc]
  rw [he,h1,h2,h3,h4]
  funext i j; simp [errorCov,madd,msub]; ring

theorem errorCov_psd (x : JointMoments ℚ m n) (w : QMat m n) (hp : IsPSD (jointCovariance x)) :
    IsPSD (errorCov x w) := by
  rw [errorCov_residual _ _ hp]
  exact congruence_psd hp _

theorem errorCov_minimum (x : JointMoments ℚ m n) (f : QMat n p) (target : QMat m p)
    (z : Fit m n p) (v : QMat m n) (hs : IsPSD x.observed.covariance)
    (h : fit x.observed.covariance x.cross f target = some z) (hv : mm v f = target) :
    IsPSD (msub (errorCov x v) (errorCov x z.weights)) := by
  let s := x.observed.covariance
  let c := x.cross
  let w := z.weights
  let d := msub v w
  have hd : mm d f = mzero := by
    change mm (msub v w) f = mzero
    rw [mm_sub_left,hv,show mm w f = target from fit_drift _ _ _ _ z h,msub_self]
  have hn : madd (mm w s) (mm z.multiplier (transpose f)) = c := fit_normal _ _ _ _ z hs.1 h
  have he : transpose c = madd (mm s (transpose w)) (mm f (transpose z.multiplier)) := by
    rw [← hn]
    change madd (transpose (mm w s)) (transpose (mm z.multiplier (transpose f))) = _
    rw [transpose_mm,transpose_mm,transpose_of_symmetric hs.1,transpose_transpose]
  have hz : mm d (transpose c) = mm (mm d s) (transpose w) := by
    rw [he,mm_add_right,mm_assoc d s (transpose w),← mm_assoc d f (transpose z.multiplier),hd,mm_zero_left,madd_zero]
  have ht := congrArg transpose hz
  simp only [transpose_mm,transpose_transpose,mm_assoc] at ht
  have hsym : transpose s = s := transpose_of_symmetric hs.1
  rw [hsym] at ht
  have h1 : v = madd w d := by funext i j; simp [d,madd,msub]
  have h2 : transpose (madd w d) = madd (transpose w) (transpose d) := rfl
  have eq : msub (errorCov x v) (errorCov x w) = mm (mm d s) (transpose d) := by
    rw [h1]
    change msub (madd (msub (msub x.target.covariance (mm (madd w d) (transpose c)))
      (mm c (transpose (madd w d)))) (mm (mm (madd w d) s) (transpose (madd w d)))) (errorCov x w) = _
    rw [h2]
    simp only [mm_add_left,mm_add_right,mm_assoc] at hz ⊢
    rw [hz,ht]
    funext i j; simp [errorCov,w,s,c,madd,msub,mm_assoc]; ring
  rw [eq]; exact congruence_psd hs d

end AxiomGP.Geostatistics.JointKriging
