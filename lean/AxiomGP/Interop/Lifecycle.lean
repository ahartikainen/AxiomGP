import Mathlib.Tactic.NormNum

/-! Pure generational handle protocol. A slot can be vacant or hold one
versioned model envelope. A successful release increases its generation;
old tokens remain stale after reallocation. Naturals are unbounded here.
Native pointer safety, authentication, synchronization, integer wraparound,
wire encoding and language-binding execution are explicitly not proved. -/
namespace AxiomGP.Interop.Lifecycle

structure Envelope where
  schema : Nat
  payload : List Nat
  deriving Repr, DecidableEq

structure Model where
  owner : Nat
  envelope : Envelope
  deriving Repr, DecidableEq

structure Handle where
  slot : Nat
  generation : Nat
  owner : Nat
  deriving Repr, DecidableEq

structure Slot where
  id : Nat
  generation : Nat
  model : Option Model
  deriving Repr, DecidableEq

inductive Status where
  | busy | vacant | stale | wrongOwner | wrongSchema
  deriving Repr, DecidableEq

def emptySlot (id : Nat) : Slot := ⟨id,0,none⟩

def allocate (s : Slot) (owner schema : Nat) (data : Envelope) : Except Status (Slot × Handle) :=
  if s.model.isSome then .error .busy else
  if data.schema ≠ schema then .error .wrongSchema else
  .ok (⟨s.id,s.generation,some ⟨owner,data⟩⟩,⟨s.id,s.generation,owner⟩)

def inspect (s : Slot) (h : Handle) (caller schema : Nat) : Except Status Envelope :=
  if h.slot ≠ s.id ∨ h.generation ≠ s.generation then .error .stale else
  match s.model with
  | none => .error .vacant
  | some m =>
    if h.owner ≠ caller ∨ m.owner ≠ caller then .error .wrongOwner else
    if m.envelope.schema ≠ schema then .error .wrongSchema else .ok m.envelope

def release (s : Slot) (h : Handle) (caller schema : Nat) : Except Status Slot :=
  match inspect s h caller schema with
  | .error e => .error e
  | .ok _ => .ok ⟨s.id,s.generation+1,none⟩

theorem allocate_sound (s z : Slot) (owner schema : Nat) (data : Envelope) (h : Handle)
    (ha : allocate s owner schema data = .ok (z,h)) :
    s.model = none ∧ data.schema = schema ∧ z.id = s.id ∧ z.generation = s.generation ∧
      z.model = some ⟨owner,data⟩ ∧ h = ⟨s.id,s.generation,owner⟩ := by
  unfold allocate at ha
  split at ha
  next _ => contradiction
  next hm =>
    split at ha
    next _ => contradiction
    next hv =>
      injection ha with he
      have hz := congrArg Prod.fst he
      have hh := congrArg Prod.snd he
      dsimp at hz hh
      subst z; subst h
      have heq : s.model = none := by cases hs : s.model <;> simp [hs] at hm ⊢
      exact ⟨heq,not_not.mp hv,rfl,rfl,rfl,rfl⟩

theorem allocate_inspect (s z : Slot) (owner schema : Nat) (data : Envelope) (h : Handle)
    (ha : allocate s owner schema data = .ok (z,h)) : inspect z h owner schema = .ok data := by
  obtain ⟨_,hs,hi,hg,hm,hh⟩ := allocate_sound s z owner schema data h ha
  simp [inspect,hh,hi,hg,hm,hs]

theorem inspect_sound (s : Slot) (h : Handle) (caller schema : Nat) (data : Envelope)
    (hi : inspect s h caller schema = .ok data) :
    h.slot = s.id ∧ h.generation = s.generation ∧ h.owner = caller ∧
      s.model = some ⟨caller,data⟩ ∧ data.schema = schema := by
  unfold inspect at hi
  split at hi
  next _ => contradiction
  next hs =>
    have hp : h.slot = s.id := by by_contra hn; exact hs (Or.inl hn)
    have hg : h.generation = s.generation := by by_contra hn; exact hs (Or.inr hn)
    cases hm : s.model with
    | none => simp [hm] at hi
    | some m =>
      simp only [hm] at hi
      split at hi
      next _ => contradiction
      next ho =>
        have hc : h.owner = caller := by by_contra hn; exact ho (Or.inl hn)
        have hmc : m.owner = caller := by by_contra hn; exact ho (Or.inr hn)
        split at hi
        next _ => contradiction
        next hv =>
          injection hi with he
          subst data
          refine ⟨hp,hg,hc,?_,not_not.mp hv⟩
          cases m
          simp_all

theorem release_sound (s z : Slot) (h : Handle) (caller schema : Nat)
    (hr : release s h caller schema = .ok z) :
    z.id = s.id ∧ z.generation = s.generation+1 ∧ z.model = none ∧ h.generation = s.generation := by
  unfold release at hr
  cases hi : inspect s h caller schema with
  | error e => simp [hi] at hr
  | ok data =>
    simp only [hi] at hr
    injection hr with he; subst z
    exact ⟨rfl,rfl,rfl,(inspect_sound s h caller schema data hi).2.1⟩

theorem release_stale (s z : Slot) (h : Handle) (caller schema caller2 schema2 : Nat)
    (hr : release s h caller schema = .ok z) : inspect z h caller2 schema2 = .error .stale := by
  obtain ⟨hi,hg,hm,hh⟩ := release_sound s z h caller schema hr
  simp [inspect,hg,hh]

theorem reallocate_stale (s released z : Slot) (old fresh : Handle) (caller schema owner2 schema2 : Nat)
    (data : Envelope) (hr : release s old caller schema = .ok released)
    (ha : allocate released owner2 schema2 data = .ok (z,fresh)) :
    inspect z old caller schema = .error .stale := by
  obtain ⟨_,hg,_,hh⟩ := release_sound s released old caller schema hr
  obtain ⟨_,_,_,hz,_,_⟩ := allocate_sound released z owner2 schema2 data fresh ha
  simp [inspect,hz,hg,hh]

end AxiomGP.Interop.Lifecycle
