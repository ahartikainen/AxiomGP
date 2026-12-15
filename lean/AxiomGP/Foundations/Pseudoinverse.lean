import AxiomGP.Foundations.Euclidean
import AxiomGP.Foundations.RankSolve

/-! Rectangular rational Moore--Penrose candidate via a rank-aware Gram solve.
The four defining equations are checked. Successful results yield minimum
residual and minimum Euclidean norm without assuming full rank. -/
namespace AxiomGP.Linear.Pseudoinverse
open Linear
variable {m n : Nat}

def Valid (a : QMat m n) (g : QMat n m) : Prop :=
  mm (mm a g) a = a ∧ mm (mm g a) g = g ∧
  transpose (mm a g) = mm a g ∧ transpose (mm g a) = mm g a

instance (a : QMat m n) (g : QMat n m) : Decidable (Valid a g) := by
  unfold Valid; infer_instance

def check (a : QMat m n) (g : QMat n m) : Option (QMat n m) :=
  if Valid a g then some g else none

theorem check_sound (a : QMat m n) (g h : QMat n m) (he : check a g = some h) : Valid a h := by
  unfold check at he
  split at he
  next hv => injection he with hh; subst h; exact hv
  next _ => contradiction

def compute (a : QMat m n) : Option (QMat n m) := do
  let b := mm a (transpose a)
  let y ← solveConsistent (mm b b) a
  check a (transpose (mm b y))

theorem compute_sound (a : QMat m n) (g : QMat n m) (h : compute a = some g) : Valid a g := by
  unfold compute at h
  dsimp only at h
  cases hy : solveConsistent (mm (mm a (transpose a)) (mm a (transpose a))) a with
  | none => simp [hy] at h
  | some y => simp only [hy] at h; exact check_sound _ _ _ h

/-- The squared-Gram construction has the Penrose properties whenever its
rank-aware solve succeeds. The final independent checker is retained. -/
theorem gramCandidate_valid (a : QMat m n) (y : QMat m n)
    (hy : mm (mm (mm a (transpose a)) (mm a (transpose a))) y = a) :
    Valid a (transpose (mm (mm a (transpose a)) y)) := by
  let b := mm a (transpose a)
  let x := mm b y
  let g := transpose x
  have hb : transpose b = b := transpose_of_symmetric (gram_symmetric a)
  have hbx : mm b x = a := by rw [← mm_assoc]; exact hy
  have hgb : mm g b = transpose a := by
    change mm (transpose x) b = transpose a
    rw [← hb,← transpose_mm,hbx]
  have hga : mm g a = mm (mm (transpose x) b) x := by
    rw [mm_assoc,hbx]
  have hgaSym : transpose (mm g a) = mm g a := by
    calc
      transpose (mm g a) = transpose (mm (mm (transpose x) b) x) := congrArg transpose hga
      _ = mm (mm (transpose x) b) x := by
        rw [transpose_mm (mm (transpose x) b) x,transpose_mm (transpose x) b,transpose_transpose x,hb]
        exact (mm_assoc _ _ _).symm
      _ = mm g a := hga.symm
  have hagb : mm (mm a g) b = b := by rw [mm_assoc,hgb]
  have haxa : mm (mm a g) a = a := by
    calc
      mm (mm a g) a = mm (mm a g) (mm b x) := by rw [hbx]
      _ = mm (mm (mm a g) b) x := (mm_assoc _ _ _).symm
      _ = a := by rw [hagb,hbx]
  have hagt : transpose (mm a g) = mm b (mm y (transpose a)) := by
    rw [transpose_mm]; change mm (transpose (transpose x)) (transpose a) = _
    rw [transpose_transpose]; exact mm_assoc b y (transpose a)
  have hprod : mm (mm a g) (transpose (mm a g)) = transpose (mm a g) := by
    rw [hagt,← mm_assoc,hagb]
  have hprodSym := transpose_of_symmetric (gram_symmetric (mm a g))
  have hagSym : transpose (mm a g) = mm a g := by
    calc
      transpose (mm a g) = mm (mm a g) (transpose (mm a g)) := hprod.symm
      _ = transpose (mm (mm a g) (transpose (mm a g))) := hprodSym.symm
      _ = mm a g := by rw [hprod,transpose_transpose]
  have hbAg : mm b (mm a g) = b := by
    have he := congrArg transpose hagb
    rwa [transpose_mm,hb,hagSym] at he
  have hgform : g = mm (transpose y) b := by
    change transpose (mm b y) = _; rw [transpose_mm,hb]
  have hgg : mm (mm g a) g = g := by
    calc
      mm (mm g a) g = mm g (mm a g) := mm_assoc _ _ _
      _ = mm (mm (transpose y) b) (mm a g) := congrArg (fun z => mm z (mm a g)) hgform
      _ = g := by rw [mm_assoc,hbAg,← hgform]
  exact ⟨haxa,hgg,hagSym,hgaSym⟩

theorem compute_accepts_gram (a : QMat m n) (y : QMat m n)
    (h : solveConsistent (mm (mm a (transpose a)) (mm a (transpose a))) a = some y) :
    compute a = some (transpose (mm (mm a (transpose a)) y)) := by
  unfold compute
  dsimp only
  rw [h]
  change check a (transpose (mm (mm a (transpose a)) y)) = _
  unfold check
  rw [ite_eq_left (gramCandidate_valid a y (solveConsistent_residual _ _ _ h))]

theorem projection_idempotent (a : QMat m n) (g : QMat n m) (h : Valid a g) :
    mm (mm a g) (mm a g) = mm a g ∧ mm (mm g a) (mm g a) = mm g a := by
  exact ⟨by rw [← mm_assoc, h.1], by rw [← mm_assoc, h.2.1]⟩

theorem normal_matrix (a : QMat m n) (g : QMat n m) (h : Valid a g) :
    mm (transpose a) (mm a g) = transpose a := by
  have ht := congrArg transpose h.1
  rwa [transpose_mm, h.2.2.1] at ht

theorem normal_residual (a : QMat m n) (g : QMat n m) (b : QVec m) (h : Valid a g) :
    mv (transpose a) (vsub b (mv a (mv g b))) = vzero := by
  rw [mv_sub, ← mv_mm a g, ← mv_mm, normal_matrix a g h, vsub_self]

theorem leastSquares_gap (a : QMat m n) (g : QMat n m) (b : QVec m) (y : QVec n)
    (h : Valid a g) :
    dot (vsub (mv a y) b) (vsub (mv a y) b) =
    dot (vsub (mv a (mv g b)) b) (vsub (mv a (mv g b)) b) +
    dot (mv a (vsub y (mv g b))) (mv a (vsub y (mv g b))) := by
  let x := mv g b
  let e := vsub y x
  have hy : y = vadd x e := (add_difference x y).symm
  have hn : mv (transpose a) (vsub b (mv a x)) = vzero := normal_residual a g b h
  have ho : dot (vsub (mv a x) b) (mv a e) = 0 := by
    rw [dot_mv_transpose, mv_sub]
    rw [mv_sub] at hn
    have hh : mv (transpose a) (mv a x) = mv (transpose a) b := by
      funext i
      have he := congrFun hn i
      simp [vsub,vzero] at he
      linarith
    rw [hh, vsub_self, dot_zero_left]
  have he : vsub (mv a y) b = vadd (vsub (mv a x) b) (mv a e) := by
    rw [hy,mv_add]; funext i; simp [vsub,vadd]; ring
  change dot (vsub (mv a y) b) (vsub (mv a y) b) =
    dot (vsub (mv a x) b) (vsub (mv a x) b) + dot (mv a e) (mv a e)
  rw [he,squaredNorm_shift,ho]; ring

theorem leastSquares_minimal (a : QMat m n) (g : QMat n m) (b : QVec m) (y : QVec n)
    (h : Valid a g) :
    dot (vsub (mv a (mv g b)) b) (vsub (mv a (mv g b)) b) ≤
      dot (vsub (mv a y) b) (vsub (mv a y) b) := by
  rw [leastSquares_gap a g b y h]
  exact le_add_of_nonneg_right (norm2_nonnegative _)

theorem range_orthogonal (a : QMat m n) (g : QMat n m) (b : QVec m) (e : QVec n)
    (h : Valid a g) (he : mv a e = vzero) : dot (mv g b) e = 0 := by
  have hp : mv (mm g a) (mv g b) = mv g b := by rw [← mv_mm,h.2.1]
  have ht := h.2.2.2
  calc
    dot (mv g b) e = dot (mv (transpose (mm g a)) (mv g b)) e := by rw [ht,hp]
    _ = dot (mv g b) (mv (mm g a) e) := (dot_mv_transpose (mm g a) (mv g b) e).symm
    _ = 0 := by rw [mv_mm,he,mv_zero,dot_zero_right]

theorem minimumNorm_gap (a : QMat m n) (g : QMat n m) (b : QVec m) (y : QVec n)
    (h : Valid a g) (hy : mv a y = mv a (mv g b)) :
    dot y y = dot (mv g b) (mv g b) + dot (vsub y (mv g b)) (vsub y (mv g b)) := by
  let x := mv g b
  let e := vsub y x
  have he : mv a e = vzero := by change mv a (vsub y x) = vzero; rw [mv_sub,hy,vsub_self]
  calc
    dot y y = dot (vadd x e) (vadd x e) := by rw [add_difference]
    _ = dot x x + dot e e := by rw [squaredNorm_shift,range_orthogonal a g b e h he]; ring

theorem minimumNorm_unique (a : QMat m n) (g : QMat n m) (b : QVec m) (y : QVec n)
    (h : Valid a g) (hy : mv a y = mv a (mv g b)) (hn : dot y y ≤ dot (mv g b) (mv g b)) :
    y = mv g b := by
  have hg := minimumNorm_gap a g b y h hy
  have hz : dot (vsub y (mv g b)) (vsub y (mv g b)) = 0 := by
    linarith [norm2_nonnegative (vsub y (mv g b))]
  have he := norm2_zero _ hz
  funext i
  have hi := congrFun he i
  simp [vsub,vzero] at hi
  linarith

theorem leastSquares_minimumNorm (a : QMat m n) (g : QMat n m) (b : QVec m) (y : QVec n)
    (h : Valid a g)
    (hy : dot (vsub (mv a y) b) (vsub (mv a y) b) ≤
      dot (vsub (mv a (mv g b)) b) (vsub (mv a (mv g b)) b)) :
    dot (mv g b) (mv g b) ≤ dot y y := by
  have hg := leastSquares_gap a g b y h
  have hz : dot (mv a (vsub y (mv g b))) (mv a (vsub y (mv g b))) = 0 := by
    linarith [norm2_nonnegative (mv a (vsub y (mv g b)))]
  have he := norm2_zero _ hz
  rw [mv_sub] at he
  have ha : mv a y = mv a (mv g b) := by
    funext i; have hi := congrFun he i; simpa [vsub,vzero,sub_eq_zero] using hi
  rw [minimumNorm_gap a g b y h ha]
  exact le_add_of_nonneg_right (norm2_nonnegative _)

def leastSquares (a : QMat m n) (b : QVec m) : Option (QVec n) := do
  let g ← compute a
  pure (mv g b)

theorem leastSquares_sound (a : QMat m n) (b : QVec m) (x : QVec n)
    (h : leastSquares a b = some x) :
    ∀ y, dot (vsub (mv a x) b) (vsub (mv a x) b) ≤ dot (vsub (mv a y) b) (vsub (mv a y) b) := by
  unfold leastSquares at h
  cases hg : compute a with
  | none => simp [hg] at h
  | some g => simp only [hg] at h; injection h with hx; subst x
              exact fun y => leastSquares_minimal a g b y (compute_sound _ _ hg)

end AxiomGP.Linear.Pseudoinverse
