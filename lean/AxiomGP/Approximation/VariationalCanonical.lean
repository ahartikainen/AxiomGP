import AxiomGP.StateSpace.InformationBridge
import AxiomGP.Solvers.Certificates
import AxiomGP.Foundations.Factorization

/-! Full finite Gaussian inducing-distribution update in natural parameters.
Each weighted linear observation contributes additive sufficient statistics.
For Gaussian variational inference, the conditional residual variance is
constant in the inducing mean and covariance, so it does not affect this
optimizer. The log-determinant covariance objective is treated separately. -/
namespace AxiomGP.Approximation.VariationalCanonical
open Linear Solvers BigOperators
variable {n : Nat}

structure Site (n : Nat) where
  feature : QVec n
  weight : ℚ
  observed : ℚ

structure Stats (n : Nat) where
  precision : QMat n n
  information : QVec n
  constant : ℚ

def zero : Stats n := ⟨mzero,vzero,0⟩

def combine (a b : Stats n) : Stats n :=
  ⟨madd a.precision b.precision,vadd a.information b.information,a.constant+b.constant⟩

def site (s : Site n) : Stats n :=
  ⟨mscale s.weight (outer s.feature s.feature),vscale (s.weight*s.observed) s.feature,s.weight*s.observed^2⟩

def summarize (xs : List (Site n)) : Stats n := xs.foldr (fun s a => combine (site s) a) zero

theorem combine_assoc (a b c : Stats n) : combine (combine a b) c = combine a (combine b c) := by
  cases a; cases b; cases c
  simp only [combine, Stats.mk.injEq,add_assoc,and_true]
  constructor
  · funext i j; simp [madd,add_assoc]
  · funext i; simp [vadd,add_assoc]

theorem combine_zero (a : Stats n) : combine zero a = a := by
  cases a; simp only [combine,zero,Stats.mk.injEq,zero_add,and_true]
  constructor
  · funext i j; simp [madd,mzero]
  · funext i; simp [vadd,vzero]

theorem combine_comm (a b : Stats n) : combine a b = combine b a := by
  cases a; cases b; simp only [combine,Stats.mk.injEq,add_comm,and_true]
  constructor
  · funext i j; simp [madd,add_comm]
  · funext i; simp [vadd,add_comm]

theorem summarize_append (xs ys : List (Site n)) : summarize (xs++ys) = combine (summarize xs) (summarize ys) := by
  induction xs with
  | nil => simp [summarize,combine_zero]
  | cons s ss ih =>
    simp only [List.cons_append,summarize,List.foldr_cons] at ih ⊢
    rw [ih,combine_assoc]

theorem site_psd (s : Site n) (h : 0 ≤ s.weight) : IsPSD (site s).precision := by
  apply psd_scale _ h
  let a : QMat n 1 := fun i _ => s.feature i
  have he : outer s.feature s.feature = mm a (transpose a) := by
    funext i j; simp [a,outer,mm,transpose]
  rw [he]; exact gram_psd a

theorem summarize_psd (xs : List (Site n)) (h : ∀ s ∈ xs, 0 ≤ s.weight) : IsPSD (summarize xs).precision := by
  induction xs with
  | nil => exact psd_zero
  | cons s ss ih =>
    change IsPSD (madd (site s).precision (summarize ss).precision)
    exact psd_add (site_psd s (h s (by simp))) (ih (fun t ht => h t (by simp [ht])))

def loss (s : Stats n) (x : QVec n) : ℚ := energy s.precision s.information x + s.constant

theorem loss_combine (a b : Stats n) (x : QVec n) : loss (combine a b) x = loss a x + loss b x := by
  unfold loss combine energy
  simp only [quadratic_add_matrix,dot_add_left]
  ring

theorem site_loss (s : Site n) (x : QVec n) : loss (site s) x = s.weight*(s.observed-dot s.feature x)^2 := by
  have he : mv (outer s.feature s.feature) x = vscale (dot s.feature x) s.feature := by
    funext i; simp only [mv,dot,outer,vscale,Finset.sum_mul];
    apply Finset.sum_congr rfl; intro j _; ring
  unfold loss site energy
  rw [quadratic_scale,quadratic,he,dot_scale_right,dot_scale_left,dot_comm x s.feature]
  ring

theorem summarize_loss (xs : List (Site n)) (x : QVec n) :
    loss (summarize xs) x = (xs.map (fun s => s.weight*(s.observed-dot s.feature x)^2)).sum := by
  induction xs with
  | nil => simp [summarize,zero,loss,energy,quadratic,mv,dot,mzero,vzero]
  | cons s ss ih =>
    change loss (combine (site s) (summarize ss)) x = _
    rw [loss_combine,site_loss,ih]; rfl

def posterior (q : QMat n n) (s : Stats n) : Option (Moments ℚ n) :=
  StateSpace.Information.decode ⟨madd q s.precision,s.information⟩

theorem posterior_normal (q : QMat n n) (s : Stats n) (z : Moments ℚ n)
    (h : posterior q s = some z) :
    mm (madd q s.precision) z.covariance = eye ∧ mm z.covariance (madd q s.precision) = eye ∧
      mv (madd q s.precision) z.mean = s.information := StateSpace.Information.decode_sound _ _ h

theorem posterior_psd (q : QMat n n) (s : Stats n) (z : Moments ℚ n)
    (hq : IsPSD q) (hs : IsPSD s.precision) (h : posterior q s = some z) : IsPSD z.covariance :=
  StateSpace.Information.decode_psd _ _ (psd_add hq hs) h

def meanObjective (q : QMat n n) (s : Stats n) (x : QVec n) : ℚ := quadratic q x + loss s x

theorem posterior_mean_gap (q : QMat n n) (s : Stats n) (z : Moments ℚ n) (x : QVec n)
    (hq : IsSymmetric q) (hs : IsSymmetric s.precision) (h : posterior q s = some z) :
    meanObjective q s x - meanObjective q s z.mean = quadratic (madd q s.precision) (vsub x z.mean) := by
  have he := solution_energy_gap (madd q s.precision) s.information z.mean x (symmetric_add hq hs) (posterior_normal _ _ _ h).2.2
  simp only [energy,quadratic_add_matrix] at he
  unfold meanObjective loss energy
  rw [quadratic_add_matrix]
  linarith

theorem posterior_mean_optimal (q : QMat n n) (s : Stats n) (z : Moments ℚ n) (x : QVec n)
    (hq : IsPSD q) (hs : IsPSD s.precision) (h : posterior q s = some z) :
    meanObjective q s z.mean ≤ meanObjective q s x := by
  have hg := posterior_mean_gap q s z x hq.1 hs.1 h
  linarith [(psd_add hq hs).2 (vsub x z.mean)]

structure Fit (n : Nat) where
  priorPrecision : QMat n n
  posteriorPrecision : QMat n n
  moments : Moments ℚ n

def fit (prior : QMat n n) (xs : List (Site n)) : Option (Fit n) := do
  if xs.any (fun s => s.weight < 0) then none else
    let _ ← ldl prior
    let q ← checkedInverse prior
    let s := summarize xs
    let z ← posterior q s
    pure ⟨q,madd q s.precision,z⟩

theorem fit_sound (prior : QMat n n) (xs : List (Site n)) (z : Fit n) (h : fit prior xs = some z) :
    mm prior z.priorPrecision = eye ∧ mm z.priorPrecision prior = eye ∧
    z.posteriorPrecision = madd z.priorPrecision (summarize xs).precision ∧
    IsPSD z.moments.covariance ∧
    mm z.posteriorPrecision z.moments.covariance = eye ∧ mm z.moments.covariance z.posteriorPrecision = eye ∧
    (∀ x, meanObjective z.priorPrecision (summarize xs) z.moments.mean ≤ meanObjective z.priorPrecision (summarize xs) x) := by
  unfold fit at h
  split at h
  next _ => contradiction
  next hw =>
    have hw' : ∀ s ∈ xs, 0 ≤ s.weight := by
      intro s hs
      by_contra hn
      apply hw
      exact List.any_eq_true.mpr ⟨s,hs,by simpa using lt_of_not_ge hn⟩
    cases hf : ldl prior with
    | none => simp [hf] at h
    | some f =>
      simp only [hf] at h
      cases hq : checkedInverse prior with
      | none => simp [hq] at h
      | some q =>
        simp only [hq] at h
        change (do
          let p ← posterior q (summarize xs)
          pure (⟨q,madd q (summarize xs).precision,p⟩ : Fit n)) = some z at h
        cases hp : posterior q (summarize xs) with
        | none => simp [hp] at h
        | some p =>
          simp only [hp] at h; injection h with hz; subst z
          have hpsd := checkedInverse_psd prior q (ldl_psd _ _ hf) hq
          have hs := summarize_psd xs hw'
          obtain ⟨h1,h2⟩ := checkedInverse_sound _ _ hq
          obtain ⟨h3,h4,_⟩ := posterior_normal _ _ _ hp
          exact ⟨h1,h2,rfl,posterior_psd _ _ _ hpsd hs hp,h3,h4,fun x => posterior_mean_optimal _ _ _ x hpsd hs hp⟩

end AxiomGP.Approximation.VariationalCanonical
