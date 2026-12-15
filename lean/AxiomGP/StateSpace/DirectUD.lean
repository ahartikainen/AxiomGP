import AxiomGP.Foundations.WeightedFactors
import AxiomGP.Foundations.SupportedUpdate
import AxiomGP.StateSpace.Linear

/-! Weighted row orthogonalization of a rectangular covariance loading.
Unlike dense refactorization, the candidate never constructs the original
covariance. Independent exact reconstruction and orthogonality checks certify
its output. Zero-weight and zero-norm directions are supported. This is a
rational direct UD/LDL reference, not a floating-point Householder QR. -/
namespace AxiomGP.StateSpace.DirectUD
open Linear BigOperators FiniteGaussian
variable {n m r s : Nat}

structure RowState (n r : Nat) where
  lower : QMat n n
  rows : QMat n r

def inner (w a b : QVec r) : ℚ := ∑ k, a k*w k*b k

def rowStep (w : QVec r) (z : RowState n r) (k : Fin n) : RowState n r :=
  let d := inner w (z.rows k) (z.rows k)
  let c (i : Fin n) := if d = 0 then 0 else inner w (z.rows i) (z.rows k)/d
  ⟨fun i j => if j=k ∧ k.val<i.val then c i else z.lower i j,
    fun i j => if k.val<i.val then z.rows i j - c i*z.rows k j else z.rows i j⟩

structure Certificate (n r : Nat) where
  lower : QMat n n
  orthogonal : QMat n r
  diagonal : QVec n

def candidate (a : QMat n r) (w : QVec r) : Certificate n r :=
  let z := (List.finRange n).foldl (rowStep w) ⟨ eye,a⟩
  ⟨z.lower,z.rows,fun i => inner w (z.rows i) (z.rows i)⟩

def Certificate.Valid (z : Certificate n r) (a : QMat n r) (w : QVec r) : Prop :=
  (∀ i, 0 ≤ w i) ∧
  (∀ i j, mm z.lower z.orthogonal i j = a i j) ∧
  (∀ i j, factorCov z.orthogonal w i j = diag z.diagonal i j) ∧
  (∀ i, z.lower i i = 1 ∧ 0 ≤ z.diagonal i) ∧
  (∀ i j, i.val<j.val → z.lower i j = 0)

instance (z : Certificate n r) (a : QMat n r) (w : QVec r) : Decidable (z.Valid a w) := by
  unfold Certificate.Valid; infer_instance

def compress (a : QMat n r) (w : QVec r) : Option (Certificate n r) :=
  let z := candidate a w
  if z.Valid a w then some z else none

theorem compress_valid (a : QMat n r) (w : QVec r) (z : Certificate n r)
    (h : compress a w = some z) : z.Valid a w := by
  unfold compress at h
  dsimp only at h
  split at h
  next hv => injection h with hz; subst z; exact hv
  next _ => contradiction

theorem valid_covariance (a : QMat n r) (w : QVec r) (z : Certificate n r) (h : z.Valid a w) :
    factorCov a w = factorCov z.lower z.diagonal := by
  have ha : mm z.lower z.orthogonal = a := by funext i j; exact h.2.1 i j
  have hd : factorCov z.orthogonal w = diag z.diagonal := by funext i j; exact h.2.2.1 i j
  rw [← ha,transformCov,hd]
  rfl

theorem compress_covariance (a : QMat n r) (w : QVec r) (z : Certificate n r)
    (h : compress a w = some z) : factorCov a w = factorCov z.lower z.diagonal ∧
      (∀ i, 0 ≤ z.diagonal i) := by
  have hv := compress_valid a w z h
  exact ⟨valid_covariance _ _ _ hv,fun i => (hv.2.2.2.1 i).2⟩

def compressFactor (f : Factor ℚ n r) : Option (Factor ℚ n n) := do
  let z ← compress f.loading f.variance
  pure ⟨f.mean,z.lower,z.diagonal⟩

theorem compressFactor_sound (f : Factor ℚ n r) (z : Factor ℚ n n) (h : compressFactor f = some z) :
    z.moments = f.moments ∧ (∀ i, 0 ≤ z.variance i) := by
  unfold compressFactor at h
  cases hz : compress f.loading f.variance with
  | none => simp [hz] at h
  | some c =>
    simp only [hz] at h
    injection h with he; subst z
    obtain ⟨hc,hp⟩ := compress_covariance _ _ _ hz
    constructor
    · change (⟨f.mean,factorCov c.lower c.diagonal⟩ : Moments ℚ n) = ⟨f.mean,factorCov f.loading f.variance⟩
      rw [hc]
    · exact hp

def predictCompressed (f : Factor ℚ n r) (a : QMat m n) (offset : QVec m) (q : Factor ℚ m s) :
    Option (Factor ℚ m m) := compressFactor (transformFactor f a offset q)

theorem predictCompressed_sound (f : Factor ℚ n r) (a : QMat m n) (offset : QVec m) (q : Factor ℚ m s)
    (z : Factor ℚ m m) (h : predictCompressed f a offset q = some z) :
    z.moments = Moments.transform f.moments a offset q.moments.covariance ∧ IsPSD z.moments.covariance := by
  obtain ⟨hm,hv⟩ := compressFactor_sound _ _ h
  refine ⟨?_,factor_psd z hv⟩
  rw [hm]
  change (⟨vadd (mv a f.mean) offset,(transformFactor f a offset q).moments.covariance⟩ : Moments ℚ m) = _
  rw [transformFactor_cov]
  rfl

def updateCompressed (f : Factor ℚ n r) (a : QMat m n) (noise : Factor ℚ m s) (offset y : QVec m) :
    Option (Factor ℚ n n) := do
  let c ← Conditioning.linearSupported f.moments ⟨a,offset,noise.moments.covariance⟩ y
  compressFactor (josephFactor f a noise c.result.gain y offset)

theorem updateCompressed_sound (f : Factor ℚ n r) (a : QMat m n) (noise : Factor ℚ m s)
    (offset y : QVec m) (z : Factor ℚ n n) (hf : ∀ i, 0 ≤ f.variance i)
    (h : updateCompressed f a noise offset y = some z) :
    ∃ c, Conditioning.linearSupported f.moments ⟨a,offset,noise.moments.covariance⟩ y = some c ∧
      z.moments = c.result.posterior ∧ IsPSD z.moments.covariance := by
  unfold updateCompressed at h
  let o : LinearObservation ℚ n m := ⟨a,offset,noise.moments.covariance⟩
  cases hc : Conditioning.linearSupported f.moments o y with
  | none => simp [o,hc] at h
  | some c =>
    change (Conditioning.linearSupported f.moments o y >>= fun c =>
      compressFactor (josephFactor f a noise c.result.gain y offset)) = some z at h
    rw [hc] at h
    obtain ⟨hm,hp⟩ := compressFactor_sound _ _ h
    have hj := Conditioning.linearSupported_joseph f.moments o y c (factor_psd f hf).1 hc
    have hmean := (Conditioning.supported_posterior _ _ _ hc).1
    have hcov : z.moments.covariance = c.result.posterior.covariance := by
      rw [hm,josephFactor_cov,hj]
    have hmu : z.moments.mean = c.result.posterior.mean := by
      rw [hm,hmean]; rfl
    refine ⟨c,rfl,?_,factor_psd z hp⟩
    generalize h1 : z.moments = zm at hmu hcov ⊢
    generalize h2 : c.result.posterior = cm at hmu hcov ⊢
    cases zm; cases cm
    simp only [Moments.mk.injEq]; exact And.intro hmu hcov

end AxiomGP.StateSpace.DirectUD
