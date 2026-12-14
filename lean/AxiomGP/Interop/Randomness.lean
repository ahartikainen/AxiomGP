import AxiomGP.Foundations.Linear

/-! Reproducible consumption of externally supplied random words. The contract
establishes replay and disjoint counter addresses, not independence, uniformity,
cryptographic security or correctness of any particular RNG implementation. -/
namespace AxiomGP.Interop

abbrev RandomWord := Fin (2 ^ 64)

structure RandomTape where
  words : List RandomWord

structure DrawBatch where
  drawn : List RandomWord
  rest : RandomTape

def drawBatch (tape : RandomTape) (count : Nat) : Option DrawBatch :=
  if count ≤ tape.words.length then some ⟨tape.words.take count, ⟨tape.words.drop count⟩⟩ else none

theorem drawBatch_sound (tape : RandomTape) (count : Nat) (out : DrawBatch)
    (h : drawBatch tape count = some out) :
    out.drawn.length = count ∧ out.drawn ++ out.rest.words = tape.words := by
  unfold drawBatch at h
  split at h
  next hv =>
    injection h with hz
    subst out
    exact ⟨by simp [List.length_take, Nat.min_eq_left hv], List.take_append_drop _ _⟩
  next _ => contradiction

structure StreamKey where
  algorithm : String
  seed : Nat
  stream : Nat
  deriving Repr, DecidableEq

structure CounterRange where
  key : StreamKey
  start : Nat
  count : Nat
  deriving Repr, DecidableEq

def CounterRange.stop (r : CounterRange) : Nat := r.start + r.count

def CounterRange.contains (r : CounterRange) (i : Nat) : Prop := r.start ≤ i ∧ i < r.stop

def splitRange (r : CounterRange) (leftCount : Nat) : Option (CounterRange × CounterRange) :=
  if leftCount ≤ r.count then some (⟨r.key, r.start, leftCount⟩, ⟨r.key, r.start + leftCount, r.count-leftCount⟩)
  else none

theorem splitRange_sound (r : CounterRange) (leftCount : Nat) (a b : CounterRange)
    (h : splitRange r leftCount = some (a,b)) :
    a.key = r.key ∧ b.key = r.key ∧ a.start = r.start ∧ a.count = leftCount ∧
    a.stop = b.start ∧ b.stop = r.stop := by
  unfold splitRange at h
  split at h
  next hv =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨ha,hb⟩
    subst a; subst b
    simp only [CounterRange.stop, true_and]
    omega
  next _ => contradiction

theorem splitRange_disjoint (r : CounterRange) (leftCount : Nat) (a b : CounterRange)
    (h : splitRange r leftCount = some (a,b)) (i : Nat) : ¬ (a.contains i ∧ b.contains i) := by
  have he := (splitRange_sound r leftCount a b h).2.2.2.2.1
  intro ⟨ha,hb⟩
  unfold CounterRange.contains at ha hb
  omega

theorem splitRange_covers (r : CounterRange) (leftCount : Nat) (a b : CounterRange)
    (h : splitRange r leftCount = some (a,b)) (i : Nat) :
    r.contains i ↔ a.contains i ∨ b.contains i := by
  obtain ⟨_,_,hs,_,hm,he⟩ := splitRange_sound r leftCount a b h
  unfold CounterRange.contains
  have hp : a.start ≤ a.stop := Nat.le_add_right _ _
  have hq : b.start ≤ b.stop := Nat.le_add_right _ _
  omega

end AxiomGP.Interop
