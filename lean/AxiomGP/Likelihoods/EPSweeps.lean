import AxiomGP.Likelihoods.ExpectationPropagation

/-! Multiple-site scalar expectation propagation with sequential cavity
updates and bounded repeated sweeps. Site-specific tilted quadrature mass is
supplied as a function of the actual cavity. Signed site precision is allowed;
cavity and accepted posterior precision must remain positive. -/
namespace AxiomGP.Likelihoods.EP
open Linear
variable {q : Nat}

structure Factor (q : Nat) where
  nodes : QVec q
  tiltedMass : Natural → QVec q
  site : Natural

def neutral : Natural := ⟨0,0⟩

theorem multiply_assoc (a b c : Natural) : multiply (multiply a b) c = multiply a (multiply b c) := by
  cases a; cases b; cases c; simp [multiply,add_assoc]

theorem multiply_comm (a b : Natural) : multiply a b = multiply b a := by
  cases a; cases b; simp [multiply,add_comm]

theorem multiply_neutral (a : Natural) : multiply a neutral = a := by
  cases a; simp [multiply,neutral]

def siteSum (sites : List (Factor q)) : Natural := sites.foldr (fun a z => multiply a.site z) neutral

def posterior (base : Natural) (sites : List (Factor q)) : Natural := multiply base (siteSum sites)

theorem posterior_cons (base : Natural) (site : Factor q) (sites : List (Factor q)) :
    posterior base (site::sites) = posterior (multiply base site.site) sites := by
  simp only [posterior,siteSum,List.foldr_cons,multiply_assoc]

theorem cavity_cons (base : Natural) (site : Factor q) (sites : List (Factor q)) :
    multiply (posterior base sites) site.site = posterior base (site::sites) := by
  rw [posterior_cons]
  unfold posterior
  rw [multiply_assoc,multiply_assoc,multiply_comm (siteSum sites) site.site]

def replaceSite (c : Natural) (f : Factor q) (rate : ℚ) : Option (Factor q) := do
  if ¬(0 < c.precision ∧ 0 ≤ rate ∧ rate ≤ 1) then none else
    let (m,v) ← meanVariance f.nodes (f.tiltedMass c)
    let proj ← project m v
    let site := damp f.site (divide proj c) rate
    if 0 < (multiply c site).precision then some {f with site := site} else none

theorem replaceSite_sound (c : Natural) (f z : Factor q) (rate : ℚ) (h : replaceSite c f rate = some z) :
    0 < c.precision ∧ 0 ≤ rate ∧ rate ≤ 1 ∧ 0 < (multiply c z.site).precision ∧
    z.nodes = f.nodes ∧ z.tiltedMass = f.tiltedMass := by
  unfold replaceSite at h
  split at h
  next _ => contradiction
  next hc =>
    have hp : 0 < c.precision ∧ 0 ≤ rate ∧ rate ≤ 1 := not_not.mp hc
    cases hm : meanVariance f.nodes (f.tiltedMass c) with
    | none => simp [hm] at h
    | some pair =>
      obtain ⟨m,v⟩ := pair
      simp only [hm] at h
      change (do
        let proj ← project m v
        let site := damp f.site (divide proj c) rate
        if 0 < (multiply c site).precision then some {f with site := site} else none) = some z at h
      cases hh : project m v with
      | none => simp [hh] at h
      | some proj =>
        simp only [hh] at h
        change (if 0 < (multiply c (damp f.site (divide proj c) rate)).precision then
          some {f with site := damp f.site (divide proj c) rate} else none) = some z at h
        split at h
        next hv =>
          injection h with hz; subst z
          exact ⟨hp.1,hp.2.1,hp.2.2,hv,rfl,rfl⟩
        next _ => contradiction

def sweep (base : Natural) (rate : ℚ) : List (Factor q) → Option (List (Factor q))
  | [] => if 0 < base.precision then some [] else none
  | f::fs => do
    let z ← replaceSite (posterior base fs) f rate
    let zs ← sweep (multiply base z.site) rate fs
    pure (z::zs)

def signature (sites : List (Factor q)) : List (QVec q × (Natural → QVec q)) :=
  sites.map (fun f => (f.nodes,f.tiltedMass))

theorem sweep_sound (base : Natural) (rate : ℚ) (sites out : List (Factor q))
    (h : sweep base rate sites = some out) : 0 < (posterior base out).precision ∧ signature out = signature sites := by
  induction sites generalizing base out with
  | nil =>
    simp only [sweep] at h
    split at h
    next hp => injection h with hz; subst out; simpa [posterior,siteSum,multiply_neutral,signature] using hp
    next _ => contradiction
  | cons f fs ih =>
    simp only [sweep] at h
    cases hf : replaceSite (posterior base fs) f rate with
    | none => simp [hf] at h
    | some z =>
      simp only [hf] at h
      change (sweep (multiply base z.site) rate fs >>= fun zs => some (z::zs)) = some out at h
      cases ht : sweep (multiply base z.site) rate fs with
      | none => simp [ht] at h
      | some zs =>
        simp only [ht] at h
        injection h with hz; subst out
        obtain ⟨hp,hs⟩ := ih (multiply base z.site) zs ht
        obtain ⟨_,_,_,_,hn,hm⟩ := replaceSite_sound _ _ _ _ hf
        refine ⟨?_,?_⟩
        · rw [posterior_cons]; exact hp
        · change (z.nodes,z.tiltedMass)::signature zs = (f.nodes,f.tiltedMass)::signature fs
          rw [hn,hm,hs]

theorem sweep_length (base : Natural) (rate : ℚ) (sites out : List (Factor q))
    (h : sweep base rate sites = some out) : out.length = sites.length := by
  have hs := congrArg List.length (sweep_sound _ _ _ _ h).2
  simpa [signature] using hs

def run (base : Natural) (rate : ℚ) : Nat → List (Factor q) → Option (List (Factor q))
  | 0,sites => if 0 < (posterior base sites).precision then some sites else none
  | k+1,sites => do
    let next ← sweep base rate sites
    run base rate k next

theorem run_sound (base : Natural) (rate : ℚ) (k : Nat) (sites out : List (Factor q))
    (h : run base rate k sites = some out) : 0 < (posterior base out).precision ∧ signature out = signature sites := by
  induction k generalizing sites out with
  | zero =>
    simp only [run] at h
    split at h
    next hp => injection h with hz; subst out; exact ⟨hp,rfl⟩
    next _ => contradiction
  | succ k ih =>
    simp only [run] at h
    cases hs : sweep base rate sites with
    | none => simp [hs] at h
    | some next =>
      simp only [hs] at h
      obtain ⟨hp,hf⟩ := ih next out h
      exact ⟨hp,hf.trans (sweep_sound _ _ _ _ hs).2⟩

end AxiomGP.Likelihoods.EP
