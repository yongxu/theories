import NewPartners

/-! Count one event in the new trace on every beat, including the
corrections before the visitor arrives. There is no visit label. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback

def whole (h : H) (j : Nat) (d : H) :=
  repairs h j ++ reports (drain h j) d

theorem repair_length (h : H) (j : Nat) : (repairs h j).length = j := by
  induction j generalizing h with
  | zero => rfl
  | succ i ih => simp [repairs,ih]

theorem whole_length (h : H) (j : Nat) (le : j ≤ size h) (d : H) :
    (whole h j d).length = 2 + size h := by
  simp only [whole,reports,List.length_append,List.length_cons,repair_length]
  rw [size,twice_outside]
  have e := drain_size h j
  unfold size at *
  omega

/-- The original wire-only readout is impossible with a fixed event
count even if content can depend on the whole record. -/
theorem fixed_length (h : H) (j : Nat) (le : j ≤ size h)
    (learn : List (Option Bool) → H) (clock : ∀ xs, (learn xs).length = xs.length) :
    ¬ ∀ d, wire (learn (whole h j d)) = wire d := by
  intro yes
  have e (d : H) : decide ((2+size h)%2 = 1) = wire d := by
    rw [← whole_length h j le d,← clock]; exact yes d
  exact (by decide : wire [] ≠ wire [quiet]) ((e []).symm.trans (e [quiet]))

/-- When active, spend on a match and turn otherwise. At zero the
three possible reports start three different motions. -/
def ink (self : Option Bool) (o : Option Bool) : Event :=
  match self with
  | none => match o with
    | none => single false
    | some true => single true
    | some false => quiet
  | some b => if o = some b then single (!b) else quiet

def inscribe (m : H) (o : Option Bool) := inject m (ink (port m) o)

theorem one_per_beat (xs : List (Option Bool)) (m : H) :
    (xs.foldl inscribe m).length = m.length + xs.length := by
  induction xs generalizing m with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons,ih,List.length_cons]
    have e : (inscribe m x).length = m.length + 1 := rfl
    omega

def poised (h m : H) :=
  outside m = 0 ∨ (outside m = -1 ∧ outside h ≤ 0)

theorem follow {h m : H} (e : poised h m) (live : 0 < size h) :
    poised (spend h) (inscribe m (port h)) := by
  have nz : outside h ≠ 0 := by unfold size at live; omega
  simp only [poised,inscribe,spend,inject_outside,read_outside]
  by_cases pos : 0 < outside h
  · have z : outside m = 0 := by unfold poised at e; omega
    rw [z,show sign (outside h) = some true by simp [sign,pos]]
    right
    exact ⟨rfl,show -(outside h + -1) ≤ 0 by omega⟩
  · rw [show sign (outside h) = some false by simp [sign,pos,show outside h < 0 by omega]]
    left
    rcases e with z|⟨z,_⟩ <;> rw [z] <;> rfl

theorem drain_succ (h : H) (j : Nat) : drain h (j+1) = drain (spend h) j := by
  induction j with
  | zero => rfl
  | succ i ih => rw [drain,ih,drain]

theorem earlier (h m : H) (e : poised h m) (j : Nat) (le : j ≤ size h) :
    poised (drain h j) ((repairs h j).foldl inscribe m) := by
  induction j generalizing h m with
  | zero => exact e
  | succ i ih =>
    rw [repairs,List.foldl_cons,drain_succ]
    exact ih _ _ (follow e (by omega)) (by rw [spend_size]; omega)

def trace (xs : List (Option Bool)) := xs.foldl inscribe []

theorem low_read {h m : H} (low : size h ≤ 1) (e : poised h m) (d : H) :
    outside ((reports h d).foldl inscribe m) = if wire d then 0 else -1 := by
  unfold size at low
  unfold poised at e
  rw [short_report _ _ low]
  rcases show outside h = 0 ∨ outside h = -1 ∨ outside h = 1 by omega with x|x|x <;>
    rcases e with y|⟨y,t⟩ <;> try omega
  all_goals
    rw [x]
    cases wire d <;>
      simp only [smallLog,show ¬ (1:Int) = 0 by decide,show ¬ (-1:Int) = 0 by decide,
        show ¬ (1:Int) < 0 by decide,show (-1:Int) < 0 by decide,if_true,if_false,
        List.foldl_cons,List.foldl_nil,inscribe,inject_outside,read_outside,y] <;> rfl

theorem stored (h : H) (j : Nat) (le : j ≤ size h) (low : size h ≤ j+1) (d : H) :
    outside (trace (whole h j d)) = if wire d then 0 else -1 := by
  rw [trace,whole,List.foldl_append]
  exact low_read (by rw [drain_size]; omega) (earlier h [] (.inl rfl) j le) d

theorem identical (h : H) (j : Nat) (high : j+1 < size h) (d e : H) :
    whole h j d = whole h j e := by
  unfold whole
  rw [blind _ (by rw [drain_size]; omega) d e]

end Organizing.Ports.Drafts.Feedback
