import AxiomGP.Geostatistics.SequentialSimulation
import AxiomGP.ProbabilisticNumerics.Collocation
import AxiomGP.Foundations.SupportedUpdate

/-! Sequential Gaussian simulation retains all hard observations, even at
repeated coordinates and after singular updates. Roots and innovations are
supplied; their distribution-law correctness is not asserted here. -/
namespace AxiomGP.Geostatistics.Simulation
open Linear
variable {n : Nat}

def selector (i : Fin n) : QMat 1 n := select (fun _ => i)

def Fixed (x : Moments ℚ n) (i : Fin n) (v : ℚ) : Prop :=
  mv (selector i) x.mean = (fun _ => v) ∧ mm (selector i) x.covariance = mzero

theorem fixed_coordinate (x : Moments ℚ n) (i : Fin n) (v : ℚ) (h : Fixed x i v) :
    x.mean i = v ∧ ∀ j, x.covariance i j = 0 := by
  constructor
  · have hm := congrFun h.1 (0 : Fin 1)
    simpa [selector,select_mv] using hm
  · intro j
    have hc := congrFun (congrFun h.2 (0 : Fin 1)) j
    simpa [selector,mm,select,ite_mul,mzero] using hc

theorem siteStep_fixed (x : Moments ℚ n) (s : Site n) (v : ℚ) (z : Moments ℚ n)
    (hp : IsPSD x.covariance) (h : siteStep x s = some (v,z)) :
    IsPSD z.covariance ∧ Fixed z s.coordinate v := by
  unfold siteStep at h
  cases hv : siteValue x s.coordinate s.root s.innovation with
  | none => simp [hv] at h
  | some value =>
    simp only [hv] at h
    change (Conditioning.conditionSupported (JointMoments.linear x (siteObservation s.coordinate))
      (fun _ => value) >>= fun a => some (value,a.result.posterior)) = some (v,z) at h
    cases hz : Conditioning.conditionSupported (JointMoments.linear x (siteObservation s.coordinate)) (fun _ => value) with
    | none => simp [hz] at h
    | some a =>
      simp [hz] at h
      obtain ⟨_,_⟩ := h
      subst v; subst z
      have hc : ProbabilisticNumerics.Collocation.solve x (selector s.coordinate) (fun _ => value) = some a := hz
      exact ⟨Conditioning.linearSupported_psd _ _ _ _ hp psd_zero hz,
        ProbabilisticNumerics.Collocation.solve_constraints _ _ _ _ hc hp⟩

theorem siteStep_preserves (x : Moments ℚ n) (s : Site n) (v : ℚ) (z : Moments ℚ n)
    (i : Fin n) (u : ℚ) (hp : IsPSD x.covariance) (hf : Fixed x i u)
    (h : siteStep x s = some (v,z)) : Fixed z i u := by
  unfold siteStep at h
  cases hv : siteValue x s.coordinate s.root s.innovation with
  | none => simp [hv] at h
  | some value =>
    simp only [hv] at h
    change (Conditioning.conditionSupported (JointMoments.linear x (siteObservation s.coordinate))
      (fun _ => value) >>= fun a => some (value,a.result.posterior)) = some (v,z) at h
    cases hz : Conditioning.conditionSupported (JointMoments.linear x (siteObservation s.coordinate)) (fun _ => value) with
    | none => simp [hz] at h
    | some a =>
      simp [hz] at h
      obtain ⟨_,_⟩ := h
      subst v; subst z
      obtain ⟨hm,hc⟩ := Conditioning.linearSupported_preserves x (siteObservation s.coordinate)
        (fun _ => value) a (selector i) hp psd_zero hf.2 hz
      exact ⟨hm.trans hf.1,hc⟩

theorem sequential_preserves (x : Moments ℚ n) (sites : List (Site n)) (values : List ℚ)
    (z : Moments ℚ n) (i : Fin n) (v : ℚ) (hp : IsPSD x.covariance) (hf : Fixed x i v)
    (h : sequential x sites = some (values,z)) : Fixed z i v := by
  induction sites generalizing x values z with
  | nil => simp [sequential] at h; obtain ⟨_,rfl⟩ := h; exact hf
  | cons s ss ih =>
    simp only [sequential] at h
    cases hs : siteStep x s with
    | none => simp [hs] at h
    | some pair =>
      obtain ⟨u,p⟩ := pair
      simp only [hs] at h
      change (sequential p ss >>= fun a => some (u::a.1,a.2)) = some (values,z) at h
      cases ht : sequential p ss with
      | none => simp [ht] at h
      | some pair =>
        obtain ⟨vs,q⟩ := pair
        simp [ht] at h
        obtain ⟨_,rfl⟩ := h
        exact ih p vs q (siteStep_fixed _ _ _ _ hp hs).1 (siteStep_preserves _ _ _ _ _ _ hp hf hs) ht

theorem sequential_all_fixed (x : Moments ℚ n) (sites : List (Site n)) (values : List ℚ)
    (z : Moments ℚ n) (hp : IsPSD x.covariance) (h : sequential x sites = some (values,z)) :
    IsPSD z.covariance ∧ (∀ a ∈ sites.zip values, Fixed z a.1.coordinate a.2) := by
  induction sites generalizing x values z with
  | nil => simp [sequential] at h; obtain ⟨rfl,rfl⟩ := h; simp [hp]
  | cons s ss ih =>
    simp only [sequential] at h
    cases hs : siteStep x s with
    | none => simp [hs] at h
    | some pair =>
      obtain ⟨u,p⟩ := pair
      simp only [hs] at h
      change (sequential p ss >>= fun a => some (u::a.1,a.2)) = some (values,z) at h
      cases ht : sequential p ss with
      | none => simp [ht] at h
      | some pair =>
        obtain ⟨vs,q⟩ := pair
        simp [ht] at h
        obtain ⟨rfl,rfl⟩ := h
        obtain ⟨hpp,hfix⟩ := siteStep_fixed _ _ _ _ hp hs
        obtain ⟨hq,hall⟩ := ih p vs q hpp ht
        refine ⟨hq,?_⟩
        intro a ha
        simp only [List.zip_cons_cons,List.mem_cons] at ha
        rcases ha with ha | ha
        · subst a; exact sequential_preserves p ss vs q s.coordinate u hpp hfix ht
        · exact hall a ha

end AxiomGP.Geostatistics.Simulation
