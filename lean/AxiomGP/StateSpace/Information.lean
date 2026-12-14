import AxiomGP.GMRF.Information
import AxiomGP.Foundations.Inverse
import AxiomGP.Foundations.ConditioningIdentities

/-! Information-form measurement updates with checked inverse providers. The
full-rank covariance/precision conversion is intentionally separate from the
singular conditioning interface. No matrix inversion is needed by future sparse
native providers beyond what the selected contract requires. -/
namespace AxiomGP.StateSpace.Information
open Linear
variable {n m : Nat}

def encode (x : Moments ℚ n) : Option (GMRF.Canonical n) := do
  let q ← checkedInverse x.covariance
  pure ⟨q, mv q x.mean⟩

def decode (x : GMRF.Canonical n) : Option (Moments ℚ n) := do
  let p ← checkedInverse x.precision
  pure ⟨mv p x.information, p⟩

theorem encode_sound (x : Moments ℚ n) (c : GMRF.Canonical n) (h : encode x = some c) :
    mm x.covariance c.precision = eye ∧ mm c.precision x.covariance = eye ∧
      c.information = mv c.precision x.mean := by
  unfold encode at h
  cases hs : checkedInverse x.covariance with
  | none => simp [hs] at h
  | some q =>
    simp [hs] at h
    subst c
    exact ⟨(checkedInverse_sound _ _ hs).1, (checkedInverse_sound _ _ hs).2, rfl⟩

theorem decode_sound (c : GMRF.Canonical n) (x : Moments ℚ n) (h : decode c = some x) :
    mm c.precision x.covariance = eye ∧ mm x.covariance c.precision = eye ∧
      mv c.precision x.mean = c.information := by
  unfold decode at h
  cases hs : checkedInverse c.precision with
  | none => simp [hs] at h
  | some p =>
    simp [hs] at h
    subst x
    obtain ⟨hp,hq⟩ := checkedInverse_sound _ _ hs
    refine ⟨hp,hq,?_⟩
    change mv c.precision (mv p c.information) = c.information
    rw [← mv_mm, hp]
    funext i; simp [mv, dot, eye, diag, ite_mul]

theorem decode_psd (c : GMRF.Canonical n) (x : Moments ℚ n) (hc : IsPSD c.precision) (h : decode c = some x) :
    IsPSD x.covariance := by
  unfold decode at h
  cases hs : checkedInverse c.precision with
  | none => simp [hs] at h
  | some p =>
    simp [hs] at h
    subst x
    exact checkedInverse_psd _ _ hc hs

theorem encode_decode (x z : Moments ℚ n) (c : GMRF.Canonical n) (he : encode x = some c)
    (hd : decode c = some z) : z = x := by
  obtain ⟨hp,hq,hi⟩ := encode_sound x c he
  obtain ⟨hr,hs,hm⟩ := decode_sound c z hd
  have hcov : z.covariance = x.covariance := by
    calc
      z.covariance = mm z.covariance eye := (mm_eye _).symm
      _ = mm z.covariance (mm c.precision x.covariance) := by rw [hq]
      _ = mm (mm z.covariance c.precision) x.covariance := (mm_assoc _ _ _).symm
      _ = x.covariance := by rw [hs, eye_mm]
  have hmean : z.mean = x.mean := by
    rw [hi] at hm
    have hv := congrArg (mv z.covariance) hm
    rw [← mv_mm, ← mv_mm, hs] at hv
    have heye (v : QVec n) : mv eye v = v := by funext i; simp [mv,dot,eye,diag,ite_mul]
    simpa only [heye] using hv
  cases x; cases z; simp_all

def observeWithPrecision (c : GMRF.Canonical n) (h : QMat m n) (w : QMat m m) (d : QVec m) : GMRF.Canonical n :=
  ⟨madd c.precision (mm (mm (transpose h) w) h), vadd c.information (mv (transpose h) (mv w d))⟩

theorem observe_precision_psd (c : GMRF.Canonical n) (h : QMat m n) (w : QMat m m) (d : QVec m)
    (hc : IsPSD c.precision) (hw : IsPSD w) : IsPSD (observeWithPrecision c h w d).precision := by
  apply psd_add hc
  simpa only [transpose_transpose] using congruence_psd hw (transpose h)

def observe (c : GMRF.Canonical n) (o : LinearObservation ℚ n m) (y : QVec m) : Option (GMRF.Canonical n) := do
  let w ← checkedInverse o.noise
  pure (observeWithPrecision c o.operator w (vsub y o.offset))

theorem observe_psd (c z : GMRF.Canonical n) (o : LinearObservation ℚ n m) (y : QVec m)
    (hc : IsPSD c.precision) (hr : IsPSD o.noise) (h : observe c o y = some z) : IsPSD z.precision := by
  unfold observe at h
  cases hs : checkedInverse o.noise with
  | none => simp [hs] at h
  | some w =>
    simp [hs] at h
    subst z
    exact observe_precision_psd _ _ _ _ hc (checkedInverse_psd _ _ hr hs)

def update (x : Moments ℚ n) (o : LinearObservation ℚ n m) (y : QVec m) : Option (Moments ℚ n) := do
  let c ← encode x
  let d ← observe c o y
  decode d

theorem update_psd (x z : Moments ℚ n) (o : LinearObservation ℚ n m) (y : QVec m)
    (hp : IsPSD x.covariance) (hr : IsPSD o.noise) (h : update x o y = some z) : IsPSD z.covariance := by
  unfold update at h
  cases he : encode x with
  | none => simp [he] at h
  | some c =>
    simp only [he] at h
    change (observe c o y >>= decode) = some z at h
    have hc : IsPSD c.precision := by
      unfold encode at he
      cases hi : checkedInverse x.covariance with
      | none => simp [hi] at he
      | some q => simp [hi] at he; subst c; exact checkedInverse_psd _ _ hp hi
    cases ho : observe c o y with
    | none => simp [ho] at h
    | some d =>
      simp [ho] at h
      exact decode_psd _ _ (observe_psd _ _ _ _ hc hr ho) h

/-- The covariance-form identity behind a full-rank information update.
The posterior satisfies B(Q+HᵀWH)=I; the two-sided prior inverse is supplied.
This derives the equivalent covariance subtraction and gain, without expanding
an inverse symbol or relying on a particular implementation of a solver. -/
theorem covariance_identity (p q b : QMat n n) (h : QMat m n) (w : QMat m m)
    (hqp : mm q p = eye) (hb : mm b (madd q (mm (mm (transpose h) w) h)) = eye) :
    b = msub p (mm (mm (mm b (transpose h)) w) (mm h p)) := by
  have he := congrArg (fun a => mm a p) hb
  simp only [mm_add_right, mm_add_left, mm_assoc, hqp, mm_eye, eye_mm] at he
  funext i j
  have hx := congrFun (congrFun he i) j
  simp only [madd] at hx
  simp only [mm_assoc, msub]
  linarith

end AxiomGP.StateSpace.Information
