import AxiomGP.Foundations.Pseudoinverse
import AxiomGP.Foundations.SupportedUpdate
import AxiomGP.Foundations.JointCovariance

/-! Canonical supported conditioning using the Moore--Penrose inverse. The
range test is equivalent to existence of a support witness, and the gain
compatibility test is equivalent to existence of a gain solving the normal
system, whenever the pseudoinverse has been certified. -/
namespace AxiomGP.Conditioning.Pseudo
open Linear
variable {n m : Nat}

theorem support_iff (s g : QMat m m) (d : QVec m) (h : Pseudoinverse.Valid s g) :
    mv s (mv g d) = d ↔ ∃ w, mv s w = d := by
  constructor
  · intro he; exact ⟨mv g d,he⟩
  · rintro ⟨w,hw⟩
    rw [← hw,← mv_mm,← mv_mm,h.1]

theorem gain_iff (s g : QMat m m) (c : QMat n m) (h : Pseudoinverse.Valid s g) :
    mm (mm c g) s = c ↔ ∃ k, mm k s = c := by
  constructor
  · intro he; exact ⟨mm c g,he⟩
  · rintro ⟨k,hk⟩
    rw [← hk,mm_assoc k s g,mm_assoc k (mm s g) s,h.1]

def check (x : JointMoments ℚ n m) (y : QVec m) (g : QMat m m) : Option (SupportedResult n m) :=
  let s := x.observed.covariance
  let d := vsub y x.observed.mean
  let w := mv g d
  let k := mm x.cross g
  if (∀ i, mv s w i = d i) ∧ (∀ i j, mm k s i j = x.cross i j) then
    some ⟨⟨⟨vadd x.target.mean (mv k d),msub x.target.covariance (mm k (transpose x.cross))⟩,k,d,s⟩,w⟩
  else none

theorem check_sound (x : JointMoments ℚ n m) (y : QVec m) (g : QMat m m) (z : SupportedResult n m)
    (h : check x y g = some z) :
    mv x.observed.covariance z.supportWitness = vsub y x.observed.mean ∧
    mm z.result.gain x.observed.covariance = x.cross ∧
    z.supportWitness = mv g (vsub y x.observed.mean) ∧ z.result.gain = mm x.cross g ∧
    z.result.posterior.mean = vadd x.target.mean (mv z.result.gain (vsub y x.observed.mean)) ∧
    z.result.posterior.covariance = msub x.target.covariance (mm z.result.gain (transpose x.cross)) := by
  unfold check at h
  dsimp only at h
  split at h
  next hv =>
    injection h with hz; subst z
    exact ⟨funext hv.1,funext (fun i => funext (hv.2 i)),rfl,rfl,rfl,rfl⟩
  next _ => contradiction

def condition (x : JointMoments ℚ n m) (y : QVec m) : Option (SupportedResult n m) := do
  let g ← Pseudoinverse.compute x.observed.covariance
  check x y g

theorem condition_sound (x : JointMoments ℚ n m) (y : QVec m) (z : SupportedResult n m)
    (h : condition x y = some z) :
    mv x.observed.covariance z.supportWitness = vsub y x.observed.mean ∧
    mm z.result.gain x.observed.covariance = x.cross ∧
    z.result.posterior.mean = vadd x.target.mean (mv z.result.gain (vsub y x.observed.mean)) ∧
    z.result.posterior.covariance = msub x.target.covariance (mm z.result.gain (transpose x.cross)) ∧
    (∀ w, mv x.observed.covariance w = vsub y x.observed.mean →
      dot z.supportWitness z.supportWitness ≤ dot w w) := by
  unfold condition at h
  cases hg : Pseudoinverse.compute x.observed.covariance with
  | none => simp [hg] at h
  | some g =>
    simp only [hg] at h
    obtain ⟨hw,hk,hwg,_,hm,hc⟩ := check_sound x y g z h
    refine ⟨hw,hk,hm,hc,fun w he => ?_⟩
    rw [hwg] at hw ⊢
    rw [Pseudoinverse.minimumNorm_gap _ _ _ w (Pseudoinverse.compute_sound _ _ hg) (he.trans hw.symm)]
    exact le_add_of_nonneg_right (norm2_nonnegative _)

theorem condition_accepts (x : JointMoments ℚ n m) (y : QVec m) (g : QMat m m)
    (hg : Pseudoinverse.compute x.observed.covariance = some g)
    (hw : ∃ w, mv x.observed.covariance w = vsub y x.observed.mean)
    (hk : ∃ k, mm k x.observed.covariance = x.cross) : (condition x y).isSome = true := by
  have hv := Pseudoinverse.compute_sound _ _ hg
  have hs := (support_iff _ _ _ hv).2 hw
  have hc := (gain_iff _ _ _ hv).2 hk
  unfold condition
  rw [hg]
  change (check x y g).isSome = true
  unfold check
  dsimp only
  rw [ite_eq_left (show (∀ i, mv x.observed.covariance (mv g (vsub y x.observed.mean)) i = vsub y x.observed.mean i) ∧
    (∀ i j, mm (mm x.cross g) x.observed.covariance i j = x.cross i j) from
      ⟨fun i => congrFun hs i,fun i j => congrFun (congrFun hc i) j⟩)]
  rfl

theorem condition_agrees (x : JointMoments ℚ n m) (y : QVec m) (z w : SupportedResult n m)
    (hs : IsSymmetric x.observed.covariance) (hz : condition x y = some z) (hw : conditionSupported x y = some w) :
    z.result.posterior = w.result.posterior := by
  obtain ⟨hsup,hgain,hm,hc,_⟩ := condition_sound x y z hz
  obtain ⟨_,hg⟩ := conditionSupported_sound x y w hw
  obtain ⟨hwm,hwc⟩ := supported_posterior x y w hw
  rw [supported_mean_invariant _ _ _ _ _ _ hgain hg hsup,hwm.symm] at hm
  rw [supported_covariance_invariant _ _ _ _ hs hgain hg,hwc.symm] at hc
  cases h1 : z.result.posterior; cases h2 : w.result.posterior; simp_all

theorem condition_joint_psd (x : JointMoments ℚ n m) (y : QVec m) (z : SupportedResult n m)
    (hp : IsPSD (jointCovariance x)) (h : condition x y = some z) : IsPSD z.result.posterior.covariance := by
  let o : Pathwise.JointOperator ℚ (n+m) n m := ⟨targetSelect,observedSelect⟩
  have ha : Pathwise.cross (jointCovariance x) o.target o.target = x.target.covariance := joint_target x
  have hb : Pathwise.cross (jointCovariance x) o.observation o.observation = x.observed.covariance := joint_observed x
  have hc : Pathwise.cross (jointCovariance x) o.target o.observation = x.cross := joint_cross x
  obtain ⟨_,hg,_,hz,_⟩ := condition_sound x y z h
  rw [← hb,← hc] at hg
  have hr := Pathwise.residual_covariance (jointCovariance x) o z.result.gain hp.1 hg
  rw [ha,hc] at hr
  rw [hz,← hr]
  exact Pathwise.residual_covariance_psd _ _ _ hp

end AxiomGP.Conditioning.Pseudo
