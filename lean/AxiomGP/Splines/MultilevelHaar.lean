import AxiomGP.Splines.TensorWavelet

/-! Exact dyadic Haar decomposition and reconstruction at arbitrary finite
level. The typed tree prevents odd sample counts and missing detail levels.
This is the unnormalized lifting convention used in TensorWavelet. -/
namespace AxiomGP.Splines.MultilevelHaar
open TensorWavelet

def Signal : Nat → Type
  | 0 => ℚ
  | k+1 => Signal k × Signal k

def Detail : Nat → Type
  | 0 => Unit
  | k+1 => ℚ × Detail k × Detail k

abbrev Coefficients (k : Nat) : Type := ℚ × Detail k

def analyze : (k : Nat) → Signal k → Coefficients k
  | 0,x => (x,())
  | k+1,x =>
    let l := analyze k x.1
    let r := analyze k x.2
    let ad := haar l.1 r.1
    (ad.1,ad.2,l.2,r.2)

def synthesize : (k : Nat) → Coefficients k → Signal k
  | 0,c => c.1
  | k+1,c =>
    let lr := unhaar c.1 c.2.1
    (synthesize k (lr.1,c.2.2.1),synthesize k (lr.2,c.2.2.2))

theorem synthesize_analyze (k : Nat) (x : Signal k) : synthesize k (analyze k x) = x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change Signal k × Signal k at x
    obtain ⟨l,r⟩ := x
    simp only [analyze,synthesize,haar_inverse]
    change (synthesize k ((analyze k l).1,(analyze k l).2),
      synthesize k ((analyze k r).1,(analyze k r).2)) = (l,r)
    rw [Prod.eta,Prod.eta,ih l,ih r]

theorem analyze_synthesize (k : Nat) (c : Coefficients k) : analyze k (synthesize k c) = c := by
  induction k with
  | zero =>
    obtain ⟨a,d⟩ := c
    cases d
    rfl
  | succ k ih =>
    change ℚ × ℚ × Detail k × Detail k at c
    obtain ⟨a,d,l,r⟩ := c
    simp only [analyze,synthesize,ih,unhaar_inverse]
    rfl

def mean : (k : Nat) → Signal k → ℚ
  | 0,x => x
  | k+1,x => (mean k x.1 + mean k x.2)/2

theorem approximation_mean (k : Nat) (x : Signal k) : (analyze k x).1 = mean k x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change Signal k × Signal k at x
    obtain ⟨l,r⟩ := x
    simp [analyze,mean,haar,ih]

end AxiomGP.Splines.MultilevelHaar
