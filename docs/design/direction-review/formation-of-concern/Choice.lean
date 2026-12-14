import Init

set_option autoImplicit false

/-!
What can observations rule out about an unchanged comparison on a proposed
description of the alternatives? A pick need not exhaust the best set.
A known rejection is stronger than failure to observe a pick.
-/
namespace Concern

universe u v
variable {X : Type u} {Z : Type v}

structure Record (X : Type u) where
  offered : X → Prop
  picked : X → Prop
  rejected : X → Prop
  somePick : ∃ x, picked x
  pickOffered : ∀ {x}, picked x → offered x
  rejectOffered : ∀ {x}, rejected x → offered x

abbrev History (X : Type u) := Record X → Prop

structure OrderLaw (r : Z → Z → Prop) : Prop where
  refl : ∀ a, r a a
  chain : ∀ {a b c}, r a b → r b c → r a c

/-- All recorded successes are greatest. Only explicit exclusions have to fail.
    This requires a pick to compare to each available option, stronger than
    being undominated. No global totality or tie-breaking rule is assumed. -/
def Agrees (p : X → Z) (r : Z → Z → Prop) (o : Record X) (menu : X → Prop) :=
  (∀ x, o.picked x → ∀ y, menu y → r (p x) (p y)) ∧
  (∀ y, o.rejected y → ¬ ∀ z, menu z → r (p y) (p z))

def Fits (p : X → Z) (H : History X) :=
  ∃ r, OrderLaw r ∧ ∀ o, H o → Agrees p r o o.offered

variable {p : X → Z} {H : History X}

/-- Can arbitrary unobserved opportunities rescue a fixed rule? The same rule
    already works on the verified lower bounds, including the rejected options. -/
theorem hidden_options_iff (p : X → Z) (H : History X) :
    (∃ (r : Z → Z → Prop) (actual : Record X → X → Prop), OrderLaw r ∧
      ∀ o, H o → (∀ x, o.offered x → actual o x) ∧ Agrees p r o (actual o)) ↔ Fits p H := by
  constructor
  · rintro ⟨r, actual, law, data⟩
    refine ⟨r, law, fun o ho => ?_⟩
    obtain ⟨incl, win, lose⟩ := data o ho
    refine ⟨fun x hx y hy => win x hx y (incl y hy), ?_⟩
    intro y hy best
    obtain ⟨x, hx⟩ := o.somePick
    exact lose y hy fun z hz => law.chain (best x (o.pickOffered hx)) (win x hx z hz)
  · rintro ⟨r, law, data⟩
    exact ⟨r, Record.offered, law, fun o ho => ⟨fun _ h => h, data o ho⟩⟩

/-- A sequence of picks alone never refutes even complete indifference. -/
theorem picks_alone (p : X → Z) (none : ∀ o, H o → ∀ y, ¬ o.rejected y) :
    Fits p H :=
  ⟨fun _ _ => True, ⟨fun _ => trivial, fun _ _ => trivial⟩,
    fun o ho => ⟨fun _ _ _ _ => trivial, fun y hy => (none o ho y hy).elim⟩⟩

/-- The least reflexive and transitive relation forced by the positive data. -/
inductive Path (p : X → Z) (H : History X) : Z → Z → Prop where
  | here (a) : Path p H a a
  | step {a x y} {o : Record X} :
      Path p H a (p x) → H o → o.picked x → o.offered y → Path p H a (p y)

theorem Path.join {a b c : Z} (ab : Path p H a b) (bc : Path p H b c) :
    Path p H a c := by
  induction bc with
  | here => exact ab
  | step _ ho hx hy ih => exact .step ih ho hx hy

theorem Path.weaken {K : History X} (inc : ∀ o, H o → K o) {a b : Z}
    (ab : Path p H a b) : Path p K a b := by
  induction ab with
  | here => exact .here _
  | step _ ho hx hy ih => exact .step ih (inc _ ho) hx hy

def Conflict (p : X → Z) (H : History X) :=
  ∃ o, H o ∧ ∃ x y, o.picked x ∧ o.rejected y ∧ Path p H (p y) (p x)

/-- Exact even with incomplete negative data and infinite histories.
    Every obstruction uses only finitely many comparisons. -/
theorem fits_iff (p : X → Z) (H : History X) : Fits p H ↔ ¬ Conflict p H := by
  constructor
  · rintro ⟨r, law, data⟩ ⟨o, ho, x, y, hx, hy, path⟩
    have sound : ∀ {a b}, Path p H a b → r a b := by
      intro a b h
      induction h with
      | here => exact law.refl _
      | step _ he hu hv ih => exact law.chain ih ((data _ he).1 _ hu _ hv)
    exact (data o ho).2 y hy fun z hz => law.chain (sound path) ((data o ho).1 x hx z hz)
  · intro ok
    refine ⟨Path p H, ⟨Path.here, Path.join⟩, fun o ho => ⟨?_, ?_⟩⟩
    · exact fun _ hx _ hy => .step (.here _) ho hx hy
    · intro y hy best
      obtain ⟨x, hx⟩ := o.somePick
      exact ok ⟨o, ho, x, y, hx, hy, best x (o.pickOffered hx)⟩

def add (H : History X) (o : Record X) : History X := fun e => H e ∨ e = o

/-- Only the first entry into and the last exit from the new record matter.
    Every pick in it was compared with every verified option in it. -/
theorem path_add (p : X → Z) (H : History X) (o : Record X) (a b : Z) :
    Path p (add H o) a b ↔ Path p H a b ∨
      ((∃ w, o.picked w ∧ Path p H a (p w)) ∧
       (∃ m, o.offered m ∧ Path p H (p m) b)) := by
  constructor
  · intro path
    induction path with
    | here => exact .inl (.here _)
    | @step x y e _ he hx hy ih =>
      rcases he with old | rfl
      · rcases ih with before | ⟨entry, m, hm, after⟩
        · exact .inl (.step before old hx hy)
        · exact .inr ⟨entry, m, hm, .step after old hx hy⟩
      · refine .inr ⟨?_, y, hy, .here _⟩
        rcases ih with before | ⟨entry, _⟩
        · exact ⟨x, hx, before⟩
        · exact entry
  · have inc : ∀ e, H e → add H o e := fun _ he => .inl he
    rintro (old | ⟨⟨w, hw, first⟩, m, hm, last⟩)
    · exact old.weaken inc
    · exact (Path.step (first.weaken inc) (.inr rfl : add H o o) hw hm).join (last.weaken inc)

/-- The fresh exclusion contradicts old comparisons, or a new comparison
    completes a path contradicting an older exclusion. -/
def Breaks (p : X → Z) (H : History X) (o : Record X) :=
  (∃ y w, o.rejected y ∧ o.picked w ∧ Path p H (p y) (p w)) ∨
  (∃ e, H e ∧ ∃ x y, e.picked x ∧ e.rejected y ∧
      (∃ w, o.picked w ∧ Path p H (p y) (p w)) ∧
      (∃ m, o.offered m ∧ Path p H (p m) (p x)))

theorem next_iff (old : Fits p H) (o : Record X) :
    Fits p (add H o) ↔ ¬ Breaks p H o := by
  refine (fits_iff p (add H o)).trans ?_
  have inc : ∀ e, H e → add H o e := fun _ he => .inl he
  constructor
  · intro ok bad
    rcases bad with ⟨y, w, hy, hw, path⟩ | ⟨e, he, x, y, hx, hy, via⟩
    · exact ok ⟨o, .inr rfl, w, y, hw, hy, path.weaken inc⟩
    · exact ok ⟨e, .inl he, x, y, hx, hy, (path_add ..).2 (.inr via)⟩
  · rintro ok ⟨e, he, x, y, hx, hy, path⟩
    rcases he with earlier | rfl
    · rcases (path_add ..).1 path with before | via
      · exact (fits_iff ..).1 old ⟨e, earlier, x, y, hx, hy, before⟩
      · exact ok (.inr ⟨e, earlier, x, y, hx, hy, via⟩)
    · rcases (path_add ..).1 path with before | ⟨⟨w, hw, before⟩, _⟩
      · exact ok (.inl ⟨y, x, hy, hx, before⟩)
      · exact ok (.inl ⟨y, w, hy, hw, before⟩)

end Concern
