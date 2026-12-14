import AxiomGP.Kernels.Closure

/-! Exact rational references and reusable algebraic covariance constructions.
Parameter validation is explicit at the checked entry points. -/
namespace AxiomGP.Kernels
open Linear BigOperators

def polynomialKernel {R : Type} [CommSemiring R] {d : Nat} (offset weight : R) (degree : Nat) :
    Kernel (Vec R d) R := fun x y => (offset + weight * dot x y)^degree

theorem polynomialKernel_valid {d : Nat} (offset weight : ℝ) (degree : Nat)
    (ho : 0 ≤ offset) (hw : 0 ≤ weight) : Valid (polynomialKernel (d := d) offset weight degree) := by
  have hc : Valid (constant (X := Vec ℝ d) offset) := by
    let f : Vec ℝ d → Vec ℝ 1 := fun _ _ => 1
    have h := scale_valid offset (feature f) ho (feature_valid f)
    have he : scale offset (feature f) = constant offset := by
      funext x y; simp [scale, feature, f, constant, dot]
    rwa [he] at h
  have hbase := sum_valid hc (scale_valid weight (feature id) hw (feature_valid id))
  have he : sum (constant (X := Vec ℝ d) offset) (scale weight (feature id)) =
      polynomialKernel offset weight 1 := by funext x y; simp [sum, constant, scale, feature, polynomialKernel]
  rw [he] at hbase
  induction degree with
  | zero =>
    have h := feature_valid (fun (_ : Vec ℝ d) (_ : Fin 1) => (1 : ℝ))
    have hh : feature (fun (_ : Vec ℝ d) (_ : Fin 1) => (1 : ℝ)) = polynomialKernel offset weight 0 := by
      funext x y; simp [feature, dot, polynomialKernel]
    rwa [hh] at h
  | succ n ih =>
    have h := product_valid _ _ ih hbase
    have hh : product (polynomialKernel (d := d) offset weight n) (polynomialKernel offset weight 1) =
        polynomialKernel offset weight (n+1) := by
      funext x y; simp [product, polynomialKernel, pow_succ]
    rwa [hh] at h

/-- White noise indexed by the input value (not by observation number). For
replicate independent measurement noise, use the observation covariance. -/
def nugget {X R : Type} [DecidableEq X] [Zero R] (variance : R) : Kernel X R :=
  fun x y => if x = y then variance else 0

theorem nugget_valid {X : Type} [DecidableEq X] (variance : ℝ) (hv : 0 ≤ variance) : Valid (nugget (X := X) variance) := by
  intro n xs
  classical
  let s := Finset.univ.image xs
  let f : X → Vec ℝ s.card := fun x i => if x = ((s.equivFin.symm i : s) : X) then 1 else 0
  have h := scale_valid variance (feature f) hv (feature_valid f) n xs
  have he : gram (scale variance (feature f)) xs = gram (nugget variance) xs := by
    funext i j
    have hx : xs i ∈ s := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    let a : Fin s.card := s.equivFin ⟨xs i,hx⟩
    have ha : ((s.equivFin.symm a : s) : X) = xs i := by simp [a]
    have hh : ∀ b : Fin s.card, xs i = ((s.equivFin.symm b : s) : X) ↔ b = a := by
      intro b
      constructor
      · intro hb
        apply s.equivFin.symm.injective
        apply Subtype.ext
        exact hb.symm.trans ha.symm
      · intro hb; simpa [hb] using ha.symm
    simp only [gram, scale, feature, dot, nugget, f, hh]
    rw [Finset.sum_eq_single a]
    · simp [ha, eq_comm]
    · intro b _ hb; simp [hb]
    · simp
  rwa [he] at h

/-- Two independent latent processes mixed with user-supplied gates. Gates may
be continuous or discontinuous; no assumption of stationarity is needed. -/
def gatedSum {X R : Type} [Ring R] (gate : X → R) (k l : Kernel X R) : Kernel X R :=
  fun x y => gate x * k x y * gate y + (1-gate x) * l x y * (1-gate y)

theorem gatedSum_valid {X : Type} (gate : X → ℝ) (k l : Kernel X ℝ) (hk : Valid k) (hl : Valid l) :
    Valid (gatedSum gate k l) := by
  intro n xs
  have ha := congruence_psd (hk n xs) (diag (fun i => gate (xs i)))
  have hb := congruence_psd (hl n xs) (diag (fun i => 1-gate (xs i)))
  have h := psd_add ha hb
  have he : madd (mm (mm (diag (fun i => gate (xs i))) (gram k xs)) (transpose (diag (fun i => gate (xs i)))))
      (mm (mm (diag (fun i => 1-gate (xs i))) (gram l xs)) (transpose (diag (fun i => 1-gate (xs i))))) = gram (gatedSum gate k l) xs := by
    funext i j
    simp [madd, mm, diag, transpose, gram, gatedSum, ite_mul, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq']
  rwa [he] at h

/-- Rational quadratic at a positive integer shape; this uses exact rational
arithmetic, not a rounded transcendental evaluation. -/
def checkedRationalQuadratic {d : Nat} (shape : Nat) (rate : ℚ) (x y : Vec ℚ d) : Option ℚ :=
  if 0 < shape ∧ 0 ≤ rate then some ((1 + rate * dot (vsub x y) (vsub x y))^shape)⁻¹ else none

theorem checkedRationalQuadratic_parameters {d : Nat} (shape : Nat) (rate : ℚ) (x y : Vec ℚ d) (v : ℚ)
    (h : checkedRationalQuadratic shape rate x y = some v) : 0 < shape ∧ 0 ≤ rate := by
  unfold checkedRationalQuadratic at h
  split at h <;> simp_all

theorem checkedRationalQuadratic_positive {d : Nat} (shape : Nat) (rate : ℚ) (x y : Vec ℚ d) (v : ℚ)
    (h : checkedRationalQuadratic shape rate x y = some v) : 0 < v := by
  obtain ⟨hs,hr⟩ := checkedRationalQuadratic_parameters shape rate x y v h
  have hd : 0 ≤ dot (vsub x y) (vsub x y) := Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)
  simp [checkedRationalQuadratic,hs,hr] at h
  rw [← h]
  exact inv_pos.mpr (pow_pos (by linarith [mul_nonneg hr hd]) _)

end AxiomGP.Kernels
