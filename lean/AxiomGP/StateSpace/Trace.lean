import AxiomGP.StateSpace.BackwardKernel
import AxiomGP.Foundations.SupportedUpdate

/-! End-to-end rank-aware filtering, backward smoothing and supplied-residual
FFBS. The trace is constructed from one ordered stream, so callers cannot
accidentally pair predictions from a different model. No RNG is invoked. -/
namespace AxiomGP.StateSpace.Trace
open Linear
variable {n m : Nat}

structure Edge (n : Nat) where
  filtered : Moments ℚ n
  transition : Transition ℚ n

structure History (n : Nat) where
  edges : List (Edge n)
  terminal : Moments ℚ n

def step (x : Moments ℚ n) (s : Input n m) : Option (Moments ℚ n) := do
  let p := predict s.transition x
  match s.measurement with
  | none => pure p
  | some y =>
    let z ← Conditioning.linearSupported p s.observation y
    pure z.result.posterior

theorem step_missing (x : Moments ℚ n) (t : Transition ℚ n) (o : LinearObservation ℚ n m) :
    step x ⟨t,o,none⟩ = some (predict t x) := rfl

theorem step_psd (x : Moments ℚ n) (s : Input n m) (y : Moments ℚ n)
    (hp : IsPSD x.covariance) (hq : IsPSD s.transition.noise) (hr : IsPSD s.observation.noise)
    (h : step x s = some y) : IsPSD y.covariance := by
  have hpred := predict_psd s.transition x hp hq
  unfold step at h
  dsimp only at h
  cases hy : s.measurement with
  | none => simp [hy] at h; subst y; exact hpred
  | some obs =>
    simp only [hy] at h
    cases hz : Conditioning.linearSupported (predict s.transition x) s.observation obs with
    | none => simp [hz] at h
    | some z =>
      simp only [hz] at h
      injection h with he; subst y
      exact Conditioning.linearSupported_psd _ _ _ _ hpred hr hz

def filter (x : Moments ℚ n) : List (Input n m) → Option (History n)
  | [] => some ⟨[],x⟩
  | s::ss => do
    let y ← step x s
    let tail ← filter y ss
    pure ⟨⟨x,s.transition⟩::tail.edges,tail.terminal⟩

def Valid (h : History n) : Prop := IsPSD h.terminal.covariance ∧
  ∀ e ∈ h.edges, IsPSD e.filtered.covariance ∧ IsPSD e.transition.noise

theorem filter_length (x : Moments ℚ n) (inputs : List (Input n m)) (out : History n)
    (h : filter x inputs = some out) : out.edges.length = inputs.length := by
  induction inputs generalizing x out with
  | nil => simp [filter] at h; subst out; rfl
  | cons s ss ih =>
    simp only [filter] at h
    cases hs : step x s with
    | none => simp [hs] at h
    | some y =>
      simp only [hs] at h
      change (filter y ss >>= fun tail => some (⟨⟨x,s.transition⟩::tail.edges,tail.terminal⟩ : History n)) = some out at h
      cases ht : filter y ss with
      | none => simp [ht] at h
      | some tail =>
        simp only [ht] at h
        injection h with he; subst out
        simp [ih y tail ht]

theorem filter_valid (x : Moments ℚ n) (inputs : List (Input n m)) (out : History n)
    (hp : IsPSD x.covariance)
    (hn : ∀ s ∈ inputs, IsPSD s.transition.noise ∧ IsPSD s.observation.noise)
    (h : filter x inputs = some out) : Valid out := by
  induction inputs generalizing x out with
  | nil => simp [filter] at h; subst out; simp [Valid,hp]
  | cons s ss ih =>
    simp only [filter] at h
    cases hs : step x s with
    | none => simp [hs] at h
    | some y =>
      simp only [hs] at h
      change (filter y ss >>= fun tail => some (⟨⟨x,s.transition⟩::tail.edges,tail.terminal⟩ : History n)) = some out at h
      cases ht : filter y ss with
      | none => simp [ht] at h
      | some tail =>
        simp only [ht] at h
        injection h with he; subst out
        have hsnoise := hn s (by simp)
        have hy := step_psd x s y hp hsnoise.1 hsnoise.2 hs
        have hv := ih y tail hy (fun t ht => hn t (by simp [ht])) ht
        refine ⟨hv.1,?_⟩
        intro e he
        simp only [List.mem_cons] at he
        rcases he with he | he
        · subst e; exact ⟨hp,hsnoise.1⟩
        · exact hv.2 e he

/-- Return a nonempty smoothing sequence as a head and tail. The terminal state
is never discarded, including for a zero-length stream. -/
def smooth (last : Moments ℚ n) : List (Edge n) → Option (Moments ℚ n × List (Moments ℚ n))
  | [] => some (last,[])
  | e::es => do
    let (next,tail) ← smooth last es
    let b ← reverseKernel e.filtered e.transition
    pure (predict b next,next::tail)

theorem smooth_sound (last : Moments ℚ n) (edges : List (Edge n)) (head : Moments ℚ n)
    (tail : List (Moments ℚ n)) (hp : IsPSD last.covariance)
    (he : ∀ e ∈ edges, IsPSD e.filtered.covariance ∧ IsPSD e.transition.noise)
    (h : smooth last edges = some (head,tail)) : tail.length = edges.length ∧
      (∀ x ∈ head::tail, IsPSD x.covariance) := by
  induction edges generalizing head tail with
  | nil =>
    simp [smooth] at h
    obtain ⟨rfl,rfl⟩ := h
    simp [hp]
  | cons e es ih =>
    simp only [smooth] at h
    cases ht : smooth last es with
    | none => simp [ht] at h
    | some pair =>
      obtain ⟨next,xs⟩ := pair
      simp only [ht] at h
      change (reverseKernel e.filtered e.transition >>= fun b => some (predict b next,next::xs)) = some (head,tail) at h
      cases hb : reverseKernel e.filtered e.transition with
      | none => simp [hb] at h
      | some b =>
        simp [hb] at h
        obtain ⟨hh,hxs⟩ := h
        subst head; subst tail
        obtain ⟨hl,hvalid⟩ := ih next xs (fun a ha => he a (by simp [ha])) ht
        have hnoise := he e (by simp)
        have hq : IsPSD b.noise := by
          rw [(reverseKernel_sound _ _ _ hb).2]
          exact reverse_noise_psd _ _ _ hnoise.1 hnoise.2
        refine ⟨by simp [hl],?_⟩
        intro z hz
        simp only [List.mem_cons] at hz
        rcases hz with hz | hz | hz
        · subst z; exact predict_psd b next (hvalid next (by simp)) hq
        · subst z; exact hvalid next (by simp)
        · exact hvalid z (by simp [hz])

/-- The caller supplies a residual in the covariance range, not a standardized
normal. In singular cases an impossible backward residual is rejected. -/
def supportedDraw (b : Transition ℚ n) (next residual : QVec n) : Option (QVec n) := do
  let _ ← solveConsistentVec b.noise residual
  pure (backwardDraw b next residual)

theorem supportedDraw_sound (b : Transition ℚ n) (next residual x : QVec n)
    (h : supportedDraw b next residual = some x) :
    (∃ w, mv b.noise w = residual) ∧ x = backwardDraw b next residual := by
  unfold supportedDraw at h
  cases hs : solveConsistentVec b.noise residual with
  | none => simp [hs] at h
  | some w =>
    simp only [hs] at h
    injection h with hx; subst x
    exact ⟨⟨w,solveConsistentVec_residual _ _ _ hs⟩,rfl⟩

/-- Reject unsupported future states and reconstructed predecessor states as
well as residuals. These checks are useful when a trace or residual tape is
provided by an external component. -/
def drawEdge (e : Edge n) (next residual : QVec n) : Option (QVec n) := do
  let p := predict e.transition e.filtered
  let _ ← solveConsistentVec p.covariance (vsub next p.mean)
  let b ← reverseKernel e.filtered e.transition
  let x ← supportedDraw b next residual
  let _ ← solveConsistentVec e.filtered.covariance (vsub x e.filtered.mean)
  pure x

theorem drawEdge_sound (e : Edge n) (next residual x : QVec n) (h : drawEdge e next residual = some x) :
    (∃ w, mv (predict e.transition e.filtered).covariance w = vsub next (predict e.transition e.filtered).mean) ∧
    (∃ w, mv e.filtered.covariance w = vsub x e.filtered.mean) ∧
    (∃ b, reverseKernel e.filtered e.transition = some b ∧
      (∃ w, mv b.noise w = residual) ∧ x = backwardDraw b next residual) := by
  unfold drawEdge at h
  dsimp only at h
  cases hp : solveConsistentVec (predict e.transition e.filtered).covariance (vsub next (predict e.transition e.filtered).mean) with
  | none => simp [hp] at h
  | some w =>
    simp only [hp] at h
    change (do
      let b ← reverseKernel e.filtered e.transition
      let z ← supportedDraw b next residual
      let _ ← solveConsistentVec e.filtered.covariance (vsub z e.filtered.mean)
      pure z) = some x at h
    cases hb : reverseKernel e.filtered e.transition with
    | none => simp [hb] at h
    | some b =>
      simp only [hb] at h
      change (do
        let z ← supportedDraw b next residual
        let _ ← solveConsistentVec e.filtered.covariance (vsub z e.filtered.mean)
        pure z) = some x at h
      cases hz : supportedDraw b next residual with
      | none => simp [hz] at h
      | some z =>
        simp only [hz] at h
        change (solveConsistentVec e.filtered.covariance (vsub z e.filtered.mean) >>= fun _ => some z) = some x at h
        cases hx : solveConsistentVec e.filtered.covariance (vsub z e.filtered.mean) with
        | none => simp [hx] at h
        | some u =>
          simp only [hx] at h
          injection h with he; subst x
          exact ⟨⟨w,solveConsistentVec_residual _ _ _ hp⟩,
            ⟨u,solveConsistentVec_residual _ _ _ hx⟩,⟨b,rfl,supportedDraw_sound _ _ _ _ hz⟩⟩

def sample (last : QVec n) : List (Edge n) → List (QVec n) → Option (QVec n × List (QVec n))
  | [],[] => some (last,[])
  | e::es,r::rs => do
    let (next,tail) ← sample last es rs
    let x ← drawEdge e next r
    pure (x,next::tail)
  | _,_ => none

theorem sample_length (last : QVec n) (edges : List (Edge n)) (residuals : List (QVec n))
    (head : QVec n) (tail : List (QVec n)) (h : sample last edges residuals = some (head,tail)) :
    tail.length = edges.length ∧ residuals.length = edges.length := by
  induction edges generalizing residuals head tail with
  | nil =>
    cases residuals with
    | nil => simp [sample] at h; obtain ⟨rfl,rfl⟩ := h; simp
    | cons r rs => simp [sample] at h
  | cons e es ih =>
    cases residuals with
    | nil => simp [sample] at h
    | cons r rs =>
      simp only [sample] at h
      cases ht : sample last es rs with
      | none => simp [ht] at h
      | some pair =>
        obtain ⟨next,xs⟩ := pair
        simp only [ht] at h
        change (drawEdge e next r >>= fun x => some (x,next::xs)) = some (head,tail) at h
        cases hx : drawEdge e next r with
        | none => simp [hx] at h
        | some x =>
          simp [hx] at h
          obtain ⟨_,rfl⟩ := h
          obtain ⟨hl,hr⟩ := ih rs next xs ht
          simp [hl,hr]

/-- A successful tape replay records the checked local equations at every edge. -/
def PathValid : List (Edge n) → List (QVec n) → List (QVec n) → Prop
  | [],[],[_] => True
  | e::es,r::rs,x::next::tail => drawEdge e next r = some x ∧ PathValid es rs (next::tail)
  | _,_,_ => False

theorem sample_path (last : QVec n) (edges : List (Edge n)) (residuals : List (QVec n))
    (head : QVec n) (tail : List (QVec n)) (h : sample last edges residuals = some (head,tail)) :
    PathValid edges residuals (head::tail) := by
  induction edges generalizing residuals head tail with
  | nil =>
    cases residuals with
    | nil => simp [sample] at h; obtain ⟨rfl,rfl⟩ := h; trivial
    | cons r rs => simp [sample] at h
  | cons e es ih =>
    cases residuals with
    | nil => simp [sample] at h
    | cons r rs =>
      simp only [sample] at h
      cases ht : sample last es rs with
      | none => simp [ht] at h
      | some pair =>
        obtain ⟨next,xs⟩ := pair
        simp only [ht] at h
        change (drawEdge e next r >>= fun x => some (x,next::xs)) = some (head,tail) at h
        cases hx : drawEdge e next r with
        | none => simp [hx] at h
        | some x =>
          simp [hx] at h
          obtain ⟨rfl,rfl⟩ := h
          exact ⟨hx,ih rs next xs ht⟩

def sampleHistory (h : History n) (last : QVec n) (residuals : List (QVec n)) :
    Option (QVec n × List (QVec n)) := do
  let _ ← solveConsistentVec h.terminal.covariance (vsub last h.terminal.mean)
  sample last h.edges residuals

theorem sampleHistory_sound (h : History n) (last : QVec n) (residuals : List (QVec n))
    (head : QVec n) (tail : List (QVec n)) (hs : sampleHistory h last residuals = some (head,tail)) :
    (∃ w, mv h.terminal.covariance w = vsub last h.terminal.mean) ∧
    tail.length = h.edges.length ∧ residuals.length = h.edges.length := by
  unfold sampleHistory at hs
  cases hw : solveConsistentVec h.terminal.covariance (vsub last h.terminal.mean) with
  | none => simp [hw] at hs
  | some w =>
    simp only [hw] at hs
    exact ⟨⟨w,solveConsistentVec_residual _ _ _ hw⟩,sample_length _ _ _ _ _ hs⟩

end AxiomGP.StateSpace.Trace
