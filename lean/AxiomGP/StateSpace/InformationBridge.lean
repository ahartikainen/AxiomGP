import AxiomGP.StateSpace.Linear
import AxiomGP.StateSpace.Information
import AxiomGP.Foundations.SupportedUpdate

/-! Full information/covariance measurement equivalence when both checked
references succeed. The identity is independent of the chosen supported gain;
no inverse is formed in the covariance-side result. The information side needs
invertible prior, measurement noise and posterior precision. -/
namespace AxiomGP.StateSpace.Information
open Linear
variable {n m k : Nat}

def informationGain (b : QMat n n) (h : QMat m n) (w : QMat m m) : QMat n m :=
  mm (mm b (transpose h)) w

theorem informationGain_residual (p q b : QMat n n) (h : QMat m n) (w r : QMat m m)
    (hqp : mm q p = eye) (hwr : mm w r = eye)
    (hb : mm b (madd q (mm (mm (transpose h) w) h)) = eye) :
    mm (informationGain b h w) (madd (mm (mm h p) (transpose h)) r) = mm p (transpose h) := by
  have hc := covariance_identity p q b h w hqp hb
  have hg : mm (informationGain b h w) r = mm b (transpose h) := by
    simp [informationGain,mm_assoc,hwr,mm_eye]
  have he := congrArg (fun a => mm a (transpose h)) hc
  simp only [mm_sub_left,mm_assoc] at he
  rw [mm_add_right,hg]
  simp only [informationGain,mm_assoc]
  funext i j
  have hj := congrFun (congrFun he i) j
  simp only [msub] at hj
  simp only [madd]
  linarith

theorem mv_madd (a b : QMat n k) (v : QVec k) : mv (madd a b) v = vadd (mv a v) (mv b v) := by
  funext i
  simp [mv,dot,madd,vadd,add_mul,Finset.sum_add_distrib]

theorem mv_identity (v : QVec n) : mv eye v = v := by
  funext i; simp [mv,dot,eye,diag,ite_mul]

theorem informationMean_identity (q b : QMat n n) (h : QMat m n) (w : QMat m m) (x : QVec n) (d : QVec m)
    (hb : mm b (madd q (mm (mm (transpose h) w) h)) = eye) :
    mv b (vadd (mv q x) (mv (transpose h) (mv w d))) =
      vadd x (mv (informationGain b h w) (vsub d (mv h x))) := by
  have he : madd (mm b q) (mm (informationGain b h w) h) = eye := by
    simpa only [informationGain,mm_add_right,mm_assoc] using hb
  have hv := congrArg (fun a => mv a x) he
  simp only [mv_madd,mv_identity,informationGain,mv_mm] at hv
  simp only [informationGain,mv_add,mv_sub,mv_mm]
  funext i
  have hi := congrFun hv i
  simp only [vadd] at hi
  simp only [vadd,vsub]
  linarith

/-- The information prediction is an exact reference using a checked decode,
ordinary affine prediction and checked re-encoding. Sparse information
prediction avoids this dense covariance materialization in later backends. -/
def predictCanonical (c : GMRF.Canonical n) (t : Transition ℚ n) : Option (GMRF.Canonical n) := do
  let x ← decode c
  encode (predict t x)

theorem predictCanonical_sound (c z : GMRF.Canonical n) (t : Transition ℚ n)
    (h : predictCanonical c t = some z) :
    ∃ x, decode c = some x ∧ encode (predict t x) = some z := by
  unfold predictCanonical at h
  cases hx : decode c with
  | none => simp [hx] at h
  | some x => simp only [hx] at h; exact ⟨x,rfl,h⟩

theorem predictCanonical_decode (c z : GMRF.Canonical n) (t : Transition ℚ n) (x y : Moments ℚ n)
    (hc : decode c = some x) (hz : predictCanonical c t = some z) (hy : decode z = some y) :
    y = predict t x := by
  obtain ⟨u,hu,he⟩ := predictCanonical_sound c z t hz
  rw [hc] at hu
  injection hu with hx; subst u
  exact encode_decode _ _ _ he hy

theorem update_agrees (x z : Moments ℚ n) (o : LinearObservation ℚ n m) (y : QVec m)
    (s : Conditioning.SupportedResult n m) (hp : IsPSD x.covariance) (hr : IsPSD o.noise)
    (hi : update x o y = some z) (hs : Conditioning.linearSupported x o y = some s) :
    z = s.result.posterior := by
  unfold update at hi
  cases hc : encode x with
  | none => simp [hc] at hi
  | some c =>
    simp only [hc] at hi
    change (observe c o y >>= decode) = some z at hi
    obtain ⟨_,hqp,hinfo⟩ := encode_sound x c hc
    unfold observe at hi
    cases hw : checkedInverse o.noise with
    | none => simp [hw] at hi
    | some w =>
      simp only [hw] at hi
      change decode (observeWithPrecision c o.operator w (vsub y o.offset)) = some z at hi
      let d := observeWithPrecision c o.operator w (vsub y o.offset)
      obtain ⟨_,hB,hmu⟩ := decode_sound d z hi
      have hwr := (checkedInverse_sound _ _ hw).2
      let g := informationGain z.covariance o.operator w
      let j := JointMoments.linear x o
      have hBg : mm z.covariance (madd c.precision (mm (mm (transpose o.operator) w) o.operator)) = eye := hB
      have hg : mm g j.observed.covariance = j.cross := informationGain_residual _ _ _ _ _ _ hqp hwr hBg
      have hcross : transpose j.cross = mm o.operator x.covariance := by
        change transpose (mm x.covariance (transpose o.operator)) = _
        rw [transpose_mm,transpose_transpose,transpose_of_symmetric hp.1]
      have hcov : z.covariance = msub x.covariance (mm g (transpose j.cross)) := by
        rw [hcross]
        exact covariance_identity _ _ _ _ _ hqp hBg
      have hm := congrArg (mv z.covariance) hmu
      rw [← mv_mm,hB,mv_identity] at hm
      have hmean : z.mean = vadd x.mean (mv g (vsub y j.observed.mean)) := by
        rw [hm]
        change mv z.covariance (vadd c.information (mv (transpose o.operator) (mv w (vsub y o.offset)))) = _
        rw [hinfo, informationMean_identity _ _ _ _ _ _ hBg]
        have he : vsub (vsub y o.offset) (mv o.operator x.mean) = vsub y j.observed.mean := by
          funext i; simp [j,JointMoments.linear,Moments.observe,Moments.transform,vadd,vsub]; ring
        rw [he]
      obtain ⟨hsupport,hsg⟩ := Conditioning.conditionSupported_sound j y s hs
      obtain ⟨hsm,hsc⟩ := Conditioning.supported_posterior j y s hs
      have hsym : IsSymmetric j.observed.covariance := (Moments.transform_psd _ _ _ _ hp hr).1
      have hmeanEq := Conditioning.supported_mean_invariant _ _ _ _ _ _ hg hsg hsupport
      have hcovEq := Conditioning.supported_covariance_invariant _ _ _ _ hsym hg hsg
      rw [hmeanEq] at hmean
      rw [hcovEq] at hcov
      have hmean' : z.mean = s.result.posterior.mean := hmean.trans hsm.symm
      have hcov' : z.covariance = s.result.posterior.covariance := hcov.trans hsc.symm
      cases z; cases hpost : s.result.posterior; simp_all

end AxiomGP.StateSpace.Information
