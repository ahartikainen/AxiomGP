import AxiomGP.StateSpace.MaternTransitions
import AxiomGP.Kernels.Bounds

/-! Round 020. Certified entrywise rational intervals for dimensionless
half-integer Matérn state transitions and process noise. The noise is evaluated
as P - exp(-2h) N(h) P N(h)^T, avoiding interval multiplication through
matrix products. No PSD guarantee is claimed for arbitrary interval midpoints.
The caller supplies h >= 0 in scaled time, not an unchecked physical time.
-/
namespace AxiomGP.StateSpace.Stationary.Bounds
open Linear Kernels.Bounds
variable {n m k : Nat}

def castMat (a : QMat n m) : Mat ℝ n m := fun i j => a i j

theorem cast_mm (a : QMat n m) (b : QMat m k) : castMat (mm a b) = mm (castMat a) (castMat b) := by
  funext i j; simp [castMat,mm]

theorem cast_transpose (a : QMat n m) : castMat (transpose a) = transpose (castMat a) := rfl

def affine (b c : ℚ) (s : Interval) : Interval :=
  if 0 ≤ c then ⟨b+c*s.lower,b+c*s.upper⟩ else ⟨b+c*s.upper,b+c*s.lower⟩

theorem affine_sound (b c : ℚ) (s : Interval) (x : ℝ) (hx : Contains s x) :
    Contains (affine b c s) ((b : ℝ)+(c : ℝ)*x) := by
  unfold affine
  split
  next hc =>
    have hcr : (0 : ℝ) ≤ c := by exact_mod_cast hc
    unfold Contains at *
    dsimp only
    push_cast
    exact ⟨add_le_add_right (mul_le_mul_of_nonneg_left hx.1 hcr) _,
      add_le_add_right (mul_le_mul_of_nonneg_left hx.2 hcr) _⟩
  next hc =>
    have hcr : (c : ℝ) ≤ 0 := by exact_mod_cast (le_of_lt (lt_of_not_ge hc))
    unfold Contains at *
    dsimp only
    push_cast
    exact ⟨add_le_add_right (mul_le_mul_of_nonpos_left hx.2 hcr) _,
      add_le_add_right (mul_le_mul_of_nonpos_left hx.1 hcr) _⟩

def expInterval (steps : Nat) (h : ℚ) : Interval := ⟨expLower steps h,expUpper steps h⟩

structure TransitionIntervals (n : Nat) where
  matrix : Mat Interval n n
  noise : Mat Interval n n

def evaluate (steps : Nat) (h : ℚ) (p poly : QMat n n) : Option (TransitionIntervals n) :=
  if 0 < steps ∧ 0 ≤ h ∧ 2*h ≤ (steps : ℚ) then
    let propagated := mm (mm poly p) (transpose poly)
    some ⟨fun i j => affine 0 (poly i j) (expInterval steps h),
      fun i j => affine (p i j) (-propagated i j) (expInterval steps (2*h))⟩
  else none

theorem evaluate_sound (steps : Nat) (h : ℚ) (p poly : QMat n n) (z : TransitionIntervals n)
    (hz : evaluate steps h p poly = some z) :
    (∀ i j, Contains (z.matrix i j) (mscale (Real.exp (-(h : ℝ))) (castMat poly) i j)) ∧
    (∀ i j, Contains (z.noise i j) (noiseFor (castMat p) (mscale (Real.exp (-(h : ℝ))) (castMat poly)) i j)) := by
  unfold evaluate at hz
  split at hz
  next hv =>
    injection hz with he; subst z
    have h1 := exp_neg_enclosure steps h hv.1 hv.2.1 (by linarith [hv.2.2])
    have h2 := exp_neg_enclosure steps (2*h) hv.1 (by linarith [hv.2.1]) hv.2.2
    constructor
    · intro i j
      simpa [mscale,castMat,expInterval,mul_comm] using affine_sound 0 (poly i j) (expInterval steps h) _ h1
    · intro i j
      have hb := affine_sound (p i j) (-(mm (mm poly p) (transpose poly) i j)) (expInterval steps (2*h)) _ h2
      have hexp : Real.exp (-(↑(2*h : ℚ) : ℝ)) = Real.exp (-(h : ℝ)) * Real.exp (-(h : ℝ)) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      rw [hexp] at hb
      have hprop : mm (mm (mscale (Real.exp (-(h : ℝ))) (castMat poly)) (castMat p))
          (transpose (mscale (Real.exp (-(h : ℝ))) (castMat poly))) =
          mscale (Real.exp (-(h : ℝ)) * Real.exp (-(h : ℝ))) (castMat (mm (mm poly p) (transpose poly))) := by
        rw [cast_mm,cast_mm,cast_transpose]
        funext a b
        simp [mm,mscale,transpose,Finset.mul_sum,Finset.sum_mul]
        ring_nf
      unfold noiseFor
      rw [hprop]
      convert hb using 1 <;> simp [mscale,msub,castMat] <;> ring
  next _ => contradiction

def poly32 (h : ℚ) : QMat 2 2 := fun i j =>
  if i.val=0 then (if j.val=0 then 1+h else h) else (if j.val=0 then -h else 1-h)

def cov32 (v : ℚ) : QMat 2 2 := mscale v eye

def poly52 (h : ℚ) : QMat 3 3 := fun i j =>
  if i.val=0 then (if j.val=0 then 1+h+h^2/2 else if j.val=1 then h+h^2 else h^2/2)
   else if i.val=1 then (if j.val=0 then -h^2/2 else if j.val=1 then 1+h-h^2 else h-h^2/2)
   else (if j.val=0 then -h+h^2/2 else if j.val=1 then -3*h+h^2 else 1-2*h+h^2/2)

def cov52 (v : ℚ) : QMat 3 3 := fun i j => v *
  (if i=j then (if i.val=1 then 1/3 else 1) else if i.val+j.val=2 then -1/3 else 0)

theorem poly32_bridge (h : ℚ) : mscale (Real.exp (-(h : ℝ))) (castMat (poly32 h)) = m32Matrix h := by
  funext i j; fin_cases i <;> fin_cases j <;> norm_num [mscale,castMat,poly32,m32Matrix]

theorem cov32_bridge (v : ℚ) : castMat (cov32 v) = m32Cov v := by
  funext i j; fin_cases i <;> fin_cases j <;> norm_num [castMat,cov32,m32Cov,mscale,eye,diag]

theorem poly52_bridge (h : ℚ) : mscale (Real.exp (-(h : ℝ))) (castMat (poly52 h)) = m52Matrix h := by
  funext i j; fin_cases i <;> fin_cases j <;> norm_num [mscale,castMat,poly52,m52Matrix]

theorem cov52_bridge (v : ℚ) : castMat (cov52 v) = m52Cov v := by
  funext i j; fin_cases i <;> fin_cases j <;> norm_num [castMat,cov52,m52Cov]

def evaluate32 (steps : Nat) (v h : ℚ) : Option (TransitionIntervals 2) :=
  if 0 ≤ v then evaluate steps h (cov32 v) (poly32 h) else none

def evaluate52 (steps : Nat) (v h : ℚ) : Option (TransitionIntervals 3) :=
  if 0 ≤ v then evaluate steps h (cov52 v) (poly52 h) else none

theorem evaluate32_sound (steps : Nat) (v h : ℚ) (z : TransitionIntervals 2)
    (hz : evaluate32 steps v h = some z) :
    (∀ i j, Contains (z.matrix i j) ((m32 v h).matrix i j)) ∧
    (∀ i j, Contains (z.noise i j) ((m32 v h).noise i j)) := by
  unfold evaluate32 at hz
  split at hz
  next _ =>
    have he := evaluate_sound _ _ _ _ _ hz
    rw [poly32_bridge,cov32_bridge] at he
    exact he
  next _ => contradiction

theorem evaluate52_sound (steps : Nat) (v h : ℚ) (z : TransitionIntervals 3)
    (hz : evaluate52 steps v h = some z) :
    (∀ i j, Contains (z.matrix i j) ((m52 v h).matrix i j)) ∧
    (∀ i j, Contains (z.noise i j) ((m52 v h).noise i j)) := by
  unfold evaluate52 at hz
  split at hz
  next _ =>
    have he := evaluate_sound _ _ _ _ _ hz
    rw [poly52_bridge,cov52_bridge] at he
    exact he
  next _ => contradiction

def evaluateOU (steps : Nat) (v h : ℚ) : Option (TransitionIntervals 1) :=
  if 0 ≤ v then evaluate steps h (fun _ _ => v) (fun _ _ => 1) else none

theorem evaluateOU_sound (steps : Nat) (v h : ℚ) (z : TransitionIntervals 1)
    (hz : evaluateOU steps v h = some z) :
    (∀ i j, Contains (z.matrix i j) ((ou v h).matrix i j)) ∧
    (∀ i j, Contains (z.noise i j) ((ou v h).noise i j)) := by
  unfold evaluateOU at hz
  split at hz
  next _ =>
    have he := evaluate_sound _ _ _ _ _ hz
    have hm : mscale (Real.exp (-(h : ℝ))) (castMat (fun (_ _ : Fin 1) => 1)) = ouMatrix h := by
      funext i j; simp [mscale,castMat,ouMatrix]
    rw [hm] at he
    exact he
  next _ => contradiction

end AxiomGP.StateSpace.Stationary.Bounds
