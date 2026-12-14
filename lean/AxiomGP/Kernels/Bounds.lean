import AxiomGP.Kernels.Continuous
import Mathlib.Tactic.Positivity

/-! Rational, outward enclosures for continuous kernel *entries*. Each successful
result contains the specified real value. Entrywise enclosures are not a proof
that an arbitrary matrix assembled from interval midpoints is PSD. The step
count is explicit; out-of-range arguments are rejected, not silently clamped. -/
namespace AxiomGP.Kernels.Bounds

structure Interval where
  lower : ℚ
  upper : ℚ
  deriving Repr

def Contains (b : Interval) (x : ℝ) : Prop := (b.lower : ℝ) ≤ x ∧ x ≤ (b.upper : ℝ)

def expLower (steps : Nat) (t : ℚ) : ℚ := (1 - t / (steps : ℚ)) ^ steps

def expUpper (steps : Nat) (t : ℚ) : ℚ := (1 / (1 + t / (steps : ℚ))) ^ steps

theorem exp_neg_enclosure (steps : Nat) (t : ℚ) (hn : 0 < steps) (ht : 0 ≤ t)
    (hr : t ≤ (steps : ℚ)) : Contains ⟨expLower steps t, expUpper steps t⟩ (Real.exp (-(t : ℝ))) := by
  have hnR : 0 < (steps : ℝ) := by exact_mod_cast hn
  have htR : 0 ≤ (t : ℝ) := by exact_mod_cast ht
  have hrR : (t : ℝ) ≤ (steps : ℝ) := by exact_mod_cast hr
  let u : ℝ := (t : ℝ) / (steps : ℝ)
  have hu : 0 ≤ u := div_nonneg htR hnR.le
  have hu1 : u ≤ 1 := (div_le_iff₀ hnR).2 (by simpa using hrR)
  have he : Real.exp (-(t : ℝ)) = Real.exp (-u) ^ steps := by
    rw [← Real.exp_nat_mul]
    congr 1
    dsimp [u]
    field_simp
  have hlo : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
  have hhi : Real.exp (-u) ≤ 1 / (1 + u) := by
    rw [Real.exp_neg, ← one_div]
    apply one_div_le_one_div_of_le (by linarith)
    linarith [Real.add_one_le_exp u]
  unfold Contains expLower expUpper
  push_cast
  rw [he]
  exact ⟨pow_le_pow_left₀ (sub_nonneg.mpr hu1) hlo steps,
    pow_le_pow_left₀ (Real.exp_pos _).le hhi steps⟩

/-- Bound polynomial-times-exponential at any distance in [lo, hi]. This covers
exponential, RBF (squared distance), and the half-integer Matern cases below. -/
def polynomial {R : Type} [Semiring R] (b c t : R) : R := 1 + b*t + c*t*t

def scaledBounds (steps : Nat) (variance b c lo hi : ℚ) : Option Interval :=
  if 0 < steps ∧ 0 ≤ variance ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ (steps : ℚ) then
    some ⟨variance * polynomial b c lo * expLower steps hi,
      variance * polynomial b c hi * expUpper steps lo⟩
  else none

theorem polynomial_mono (b c x y : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hx : 0 ≤ x) (hxy : x ≤ y) : polynomial b c x ≤ polynomial b c y := by
  unfold polynomial
  have hy : 0 ≤ y := le_trans hx hxy
  gcongr

theorem polynomial_nonneg (b c x : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c) (hx : 0 ≤ x) :
    0 ≤ polynomial b c x := by
  unfold polynomial
  positivity

theorem scaledBounds_sound (steps : Nat) (variance b c lo hi : ℚ) (iv : Interval) (d : ℝ)
    (h : scaledBounds steps variance b c lo hi = some iv)
    (hl : (lo : ℝ) ≤ d) (hu : d ≤ (hi : ℝ)) :
    Contains iv ((variance : ℝ) * polynomial (b : ℝ) (c : ℝ) d * Real.exp (-d)) := by
  unfold scaledBounds at h
  split at h
  next hv =>
    injection h with he
    subst iv
    obtain ⟨hn, hv, hb, hc, hlo, horder, hhi⟩ := hv
    have hbR : 0 ≤ (b : ℝ) := by exact_mod_cast hb
    have hcR : 0 ≤ (c : ℝ) := by exact_mod_cast hc
    have hvR : 0 ≤ (variance : ℝ) := by exact_mod_cast hv
    have hloR : 0 ≤ (lo : ℝ) := by exact_mod_cast hlo
    have hd : 0 ≤ d := le_trans hloR hl
    have hL := exp_neg_enclosure steps hi hn (le_trans hlo horder) hhi
    have hU := exp_neg_enclosure steps lo hn hlo (le_trans horder hhi)
    have hpL := polynomial_mono (b : ℝ) (c : ℝ) (lo : ℝ) d hbR hcR hloR hl
    have hpU := polynomial_mono (b : ℝ) (c : ℝ) d (hi : ℝ) hbR hcR hd hu
    have hEL : (expLower steps hi : ℝ) ≤ Real.exp (-d) :=
      le_trans hL.1 (Real.exp_le_exp.mpr (neg_le_neg hu))
    have hEU : Real.exp (-d) ≤ (expUpper steps lo : ℝ) :=
      le_trans (Real.exp_le_exp.mpr (neg_le_neg hl)) hU.2
    have hnn : 0 ≤ expLower steps hi := by
      unfold expLower
      apply pow_nonneg
      apply sub_nonneg.mpr
      exact (div_le_iff₀ (by exact_mod_cast hn : 0 < (steps : ℚ))).2 (by simpa using hhi)
    have hnnR : 0 ≤ (expLower steps hi : ℝ) := by exact_mod_cast hnn
    have hpnn := polynomial_nonneg (b : ℝ) (c : ℝ) (lo : ℝ) hbR hcR hloR
    have hpdnn := polynomial_nonneg (b : ℝ) (c : ℝ) d hbR hcR hd
    unfold Contains
    dsimp only
    push_cast [polynomial]
    change (variance : ℝ) * polynomial (b : ℝ) (c : ℝ) (lo : ℝ) * (expLower steps hi : ℝ) ≤ _ ∧
      _ ≤ (variance : ℝ) * polynomial (b : ℝ) (c : ℝ) (hi : ℝ) * (expUpper steps lo : ℝ)
    have hphnn := polynomial_nonneg (b : ℝ) (c : ℝ) (hi : ℝ) hbR hcR (le_trans hd hu)
    constructor
    · exact mul_le_mul (mul_le_mul_of_nonneg_left hpL hvR) hEL hnnR (mul_nonneg hvR hpdnn)
    · exact mul_le_mul (mul_le_mul_of_nonneg_left hpU hvR) hEU (Real.exp_pos _).le (mul_nonneg hvR hphnn)
  next _ => contradiction

inductive Family where
  | rbf | exponential | matern32 | matern52
  deriving Repr, DecidableEq

def coefficients : Family → ℚ × ℚ
  | .rbf | .exponential => (0,0)
  | .matern32 => (1,0)
  | .matern52 => (1,1/3)

/-- Fixed outward rational square-root constants. Precision of this enclosure
is part of the reference contract, not an implicit floating-point tolerance. -/
def sqrt3Lo : ℚ := 1732050807 / 1000000000
def sqrt3Hi : ℚ := 1732050808 / 1000000000
def sqrt5Lo : ℚ := 2236067977 / 1000000000
def sqrt5Hi : ℚ := 2236067978 / 1000000000

theorem sqrt3_bounds : (sqrt3Lo : ℝ) ≤ Real.sqrt 3 ∧ Real.sqrt 3 ≤ (sqrt3Hi : ℝ) := by
  constructor
  · apply (Real.le_sqrt (by norm_num [sqrt3Lo]) (by norm_num)).2
    norm_num [sqrt3Lo]
  · apply Real.sqrt_le_iff.mpr
    norm_num [sqrt3Hi]

theorem sqrt5_bounds : (sqrt5Lo : ℝ) ≤ Real.sqrt 5 ∧ Real.sqrt 5 ≤ (sqrt5Hi : ℝ) := by
  constructor
  · apply (Real.le_sqrt (by norm_num [sqrt5Lo]) (by norm_num)).2
    norm_num [sqrt5Lo]
  · apply Real.sqrt_le_iff.mpr
    norm_num [sqrt5Hi]

def distances (kind : Family) (lengthScale x y : ℚ) : ℚ × ℚ :=
  let d := |x-y| / lengthScale
  match kind with
  | .rbf => let t := (x-y)^2 / (2*lengthScale^2); (t,t)
  | .exponential => (d,d)
  | .matern32 => (sqrt3Lo * |x-y| / lengthScale, sqrt3Hi * |x-y| / lengthScale)
  | .matern52 => (sqrt5Lo * |x-y| / lengthScale, sqrt5Hi * |x-y| / lengthScale)

noncomputable def realDistance (kind : Family) (l x y : ℝ) : ℝ :=
  match kind with
  | .rbf => (x-y)^2 / (2*l^2)
  | .exponential => |x-y| / l
  | .matern32 => Real.sqrt 3 * |x-y| / l
  | .matern52 => Real.sqrt 5 * |x-y| / l

theorem distance_bounds (kind : Family) (l x y : ℚ) (hl : 0 < l) :
    ((distances kind l x y).1 : ℝ) ≤ realDistance kind (l : ℝ) (x : ℝ) (y : ℝ) ∧
    realDistance kind (l : ℝ) (x : ℝ) (y : ℝ) ≤ ((distances kind l x y).2 : ℝ) := by
  have hlR : 0 < (l : ℝ) := by exact_mod_cast hl
  cases kind <;> simp only [distances, realDistance] <;> push_cast
  · exact ⟨le_rfl, le_rfl⟩
  · exact ⟨le_rfl, le_rfl⟩
  · constructor
    · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right sqrt3_bounds.1 (abs_nonneg _)) hlR.le
    · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right sqrt3_bounds.2 (abs_nonneg _)) hlR.le
  · constructor
    · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right sqrt5_bounds.1 (abs_nonneg _)) hlR.le
    · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right sqrt5_bounds.2 (abs_nonneg _)) hlR.le

def evaluate (kind : Family) (steps : Nat) (variance lengthScale x y : ℚ) : Option Interval :=
  if 0 < lengthScale then
    let (b,c) := coefficients kind
    let (lo,hi) := distances kind lengthScale x y
    scaledBounds steps variance b c lo hi
  else none

noncomputable def realKernel (kind : Family) (p : StationaryParameters) : Kernel ℝ ℝ :=
  match kind with
  | .rbf => squaredExponential p
  | .exponential => exponential p
  | .matern32 => matern32 p
  | .matern52 => matern52 p

theorem realKernel_formula (kind : Family) (p : StationaryParameters) (x y : ℝ) :
    realKernel kind p x y = p.variance * polynomial ((coefficients kind).1 : ℝ) ((coefficients kind).2 : ℝ)
      (realDistance kind p.lengthScale x y) * Real.exp (-realDistance kind p.lengthScale x y) := by
  cases kind <;> simp [realKernel, coefficients, realDistance, polynomial, squaredExponential,
    exponential, matern32, matern52] <;> ring_nf <;> simp

theorem evaluate_sound (kind : Family) (steps : Nat) (variance lengthScale x y : ℚ) (iv : Interval)
    (hv : 0 ≤ variance) (hl : 0 < lengthScale)
    (h : evaluate kind steps variance lengthScale x y = some iv) :
    Contains iv (realKernel kind ⟨(variance : ℝ), (lengthScale : ℝ), by exact_mod_cast hv, by exact_mod_cast hl⟩ (x : ℝ) (y : ℝ)) := by
  have hdist := distance_bounds kind lengthScale x y hl
  unfold evaluate at h
  rw [ite_eq_left hl] at h
  rw [realKernel_formula]
  exact scaledBounds_sound steps variance (coefficients kind).1 (coefficients kind).2
    (distances kind lengthScale x y).1 (distances kind lengthScale x y).2 iv _ h hdist.1 hdist.2

end AxiomGP.Kernels.Bounds
