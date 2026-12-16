import Encounter

set_option autoImplicit false

namespace Concern.Contact

universe u v
variable {S : Type u} {Z : Type v} {H : Memory S} {e f : S → Prop} {s x y : S}

def bridge (H : Memory S) (e f : S → Prop) := ∃ i, e i ∧ touches H f i

theorem touches_meet (H : Memory S) (e f : S → Prop) (s : S) :
    touches (meet H e) f s ↔ touches H f s ∨ (touches H e s ∧ bridge H e f) := by
  constructor
  · rintro ⟨j, hj, path⟩
    rcases (link_meet ..).1 path with old | ⟨hs, i, hi, ji⟩
    · exact .inl ⟨j, hj, old⟩
    · exact .inr ⟨hs, i, hi, j, hj, ji.back⟩
  · rintro (⟨j, hj, sj⟩ | ⟨hs, i, hi, j, hj, ij⟩)
    · exact ⟨j, hj, (link_meet ..).2 (.inl sj)⟩
    · exact ⟨j, hj, (link_meet ..).2 (.inr ⟨hs, i, hi, ij.back⟩)⟩

/-- A chain of three old associations, the two meetings in either order.
    The intervening association can be a single shared site. -/
def spans (H : Memory S) (e f : S → Prop) (s x : S) :=
  bridge H e f ∧
    ((touches H e s ∧ touches H f x) ∨ (touches H f s ∧ touches H e x))

theorem joint_iff (a : ¬ Link (meet H e) s x) (b : ¬ Link (meet H f) s x) :
    Link (meet (meet H e) f) s x ↔ spans H e f s x := by
  refine (link_meet (meet H e) f s x).trans ?_
  constructor
  · intro h
    obtain ⟨left, right⟩ := h.resolve_left a
    rcases (touches_meet ..).1 left with fs | ⟨es, ef⟩ <;>
      rcases (touches_meet ..).1 right with fx | ⟨ex, mid⟩
    · exact (b ((link_meet ..).2 (.inr ⟨fs, fx⟩))).elim
    · exact ⟨mid, .inr ⟨fs, ex⟩⟩
    · exact ⟨ef, .inl ⟨es, fx⟩⟩
    · exact (a ((link_meet ..).2 (.inr ⟨es, ex⟩))).elim
  · rintro ⟨mid, (⟨es, fx⟩ | ⟨fs, ex⟩)⟩
    · exact .inr ⟨(touches_meet ..).2 (.inr ⟨es, mid⟩), (touches_meet ..).2 (.inl fx)⟩
    · exact .inr ⟨(touches_meet ..).2 (.inl fs), (touches_meet ..).2 (.inr ⟨ex, mid⟩)⟩

/-- Compare the same pair before and after both meetings. Neither meeting
    alone activates x. The control y stays silent. Require only a yes/no
    reading of x afterwards, not the direction of that reading. -/
theorem joint_change_iff (p : S → Z)
    (a : ¬ Link (meet H e) s x) (b : ¬ Link (meet H f) s x)
    (control : ¬ Link (meet (meet H e) f) s y)
    (reading : Link (meet (meet H e) f) s x ∨ ¬ Link (meet (meet H e) f) s x) :
    (¬ Fits p (add
      (only (fullTrial (Link H s) x y (.inr (fun h => a (h.keep fun _ h => .inl h)))))
      (fullTrial (Link (meet (meet H e) f) s) x y reading))) ↔ spans H e f s x := by
  have nx : ¬ Link H s x := fun h => a (h.keep fun _ h => .inl h)
  have ny : ¬ Link H s y := fun h => control (h.keep fun _ h => .inl (.inl h))
  refine Iff.trans ?_ (joint_iff a b)
  constructor
  · intro no
    rcases reading with hit | miss
    · exact hit
    · exfalso
      apply no
      apply picks_alone
      intro o ho z hz
      rcases ho with old | rfl
      · cases (show o = fullTrial (Link H s) x y (.inr nx) from old)
        apply hz.2
        rintro w (rfl | rfl) hw
        · exact (nx hw).elim
        · exact (ny hw).elim
      · apply hz.2
        rintro w (rfl | rfl) hw
        · exact (miss hw).elim
        · exact (control hw).elim
  · intro hit
    exact changed nx ny hit control p

/-- Fresh sites witness that the joint case is attainable, with neither
    direct s-x contact nor a change in the feasible set. -/
def blank (S : Type u) : Memory S := fun _ => False

theorem isolated {K : Memory S} {i j : S} (ne : i ≠ j)
    (out : ∀ g, K g → ¬ g j) : ¬ Link K i j := by
  intro h
  cases h with
  | here => exact ne rfl
  | hop _ hg _ hj => exact out _ hg hj

theorem indirect {i : S} (sx : s ≠ x) (si : s ≠ i) (ix : i ≠ x)
    (sy : s ≠ y) (iy : i ≠ y) (xy : x ≠ y) (p : S → Z) :
    let K := meet (meet (blank S) (pair s i)) (pair i x)
    ∃ d, ¬ Fits p (add (only (fullTrial (Link (blank S) s) x y
      (.inr (isolated sx (fun _ h => h.elim))))) (fullTrial (Link K s) x y d)) := by
  intro K
  have a : ¬ Link (meet (blank S) (pair s i)) s x := by
    apply isolated sx
    rintro g (h | rfl)
    · exact h.elim
    · rintro (h | h)
      · exact sx h.symm
      · exact ix h.symm
  have b : ¬ Link (meet (blank S) (pair i x)) s x := by
    intro path
    apply isolated (K := meet (blank S) (pair i x)) (Ne.symm sx) _ path.back
    rintro g (h | rfl)
    · exact h.elim
    · rintro (h | h)
      · exact si h
      · exact sx h
  have c : ¬ Link K s y := by
    apply isolated sy
    rintro g ((h | rfl) | rfl)
    · exact h.elim
    · rintro (h | h)
      · exact sy h.symm
      · exact iy h.symm
    · rintro (h | h)
      · exact iy h.symm
      · exact xy h.symm
  have mid : spans (blank S) (pair s i) (pair i x) s x :=
    ⟨⟨i, .inr rfl, i, .inl rfl, .here i⟩,
      .inl ⟨⟨s, .inl rfl, .here s⟩, x, .inr rfl, .here x⟩⟩
  have hit := (joint_iff a b).2 mid
  exact ⟨.inl hit, (joint_change_iff p a b c (.inl hit)).2 mid⟩

end Concern.Contact
