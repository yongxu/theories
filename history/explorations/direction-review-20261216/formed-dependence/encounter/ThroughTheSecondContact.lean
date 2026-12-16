import AcrossAnInterval

/-! A sharp horizon for a two-snapshot test. Up to two contacts
the recipient can check for a current birth of its own. No clock,
timestamp or identity tag is supplied to that test. -/
namespace Composite.Ties.Return.Interval
open Finset
variable {H : Type*} [Group H] [DecidableEq H]

def Unique (s : Scene H) :=
  ∀ f ∈ s.parents, ∀ g ∈ s.parents, child f = child g → f = g

def Unattached (s : Scene H) (c : H) :=
  ∀ f ∈ s.parents, child f ≠ c

variable {s t : Scene H} {e f g : Call H} {k c : H} {l : Script H}

theorem Unique.next (u : Unique s) (b : Sound s) (e : Call H) : Unique (act s e) := by
  intro f a g d y
  unfold act at *
  split at a
  next h =>
    rw [if_pos h] at d
    split at a
    next h₁ =>
      rw [if_pos h₁] at d
      exact u _ (mem_filter.mp a).1 _ (mem_filter.mp d).1 y
    next h₁ =>
      rw [if_neg h₁] at d
      rcases mem_insert.mp a with rfl|m <;> rcases mem_insert.mp d with rfl|n
      · rfl
      · exact (h₁ (y.symm ▸ (b.1 _ n).2)).elim
      · exact (h₁ (y ▸ (b.1 _ m).2)).elim
      · exact u _ m _ n y
  next h =>
    rw [if_neg h] at d; exact u _ a _ d y

theorem Unique.path (u : Unique s) (b : Sound s) (l : Script H) : Unique (sceneAfter s l) := by
  induction l generalizing s with
  | nil => exact u
  | cons e l ih => exact ih (u.next b e) (live_act b e)

theorem one_origin (m : State H) (l : Script H) :
    Unique (sceneAfter (Ties.start m) l) :=
  Unique.path (fun _ b => (notMem_empty _ b).elim) (empty_links _) l

theorem at_both_ends (u : Unbroken c s l)
    (a : f ∈ (sceneAfter s l).parents) (m : child f = c) : f ∈ s.parents := by
  induction l generalizing s with
  | nil => exact a
  | cons e l ih =>
    have d := ih u.2 a
    rw [act] at d
    split at d
    · split at d
      · exact (mem_filter.mp d).1
      next n =>
        rcases mem_insert.mp d with rfl|b
        · exact (n (m.symm ▸ u.1)).elim
        · exact b
    · exact d

theorem after_a_loss (a : Lost s (sceneAfter s l) k c f)
    (u : Unbroken c s l) (n : Unique s) : Unattached (sceneAfter s l) c := by
  obtain ⟨g,p,v,_,z⟩ := a
  have h : child g = c := congrArg Prod.fst z
  intro y b d
  have e := n g p y (at_both_ends u b d) (h.trans d.symm)
  exact v (e.symm ▸ b)

theorem previously_present (h : c ∈ (act s e).here)
    (n : Unattached (act s e) c) : c ∈ s.here := by
  rw [act] at n h
  split at h
  next k =>
    rw [if_pos k] at n
    split at h
    · exact (mem_erase.mp h).2
    next m =>
      rw [if_neg m] at n
      exact (mem_insert.mp h).resolve_left (Ne.symm (n e (mem_insert_self ..)))
  · exact h

theorem was_at_start (b : Sound s) (v : Idle k l)
    (m : Occurred k c f s l) : c ∈ s.here := by
  suffices ∃ g ∈ s.parents, touches k g ∧ child g = c by
    obtain ⟨_,h,_,rfl⟩ := this; exact (b.1 _ h).2
  clear b
  induction l generalizing s with
  | nil => exact False.elim m
  | cons e l ih =>
    rcases m with a|a
    · obtain ⟨_,_,_,g,p,_,t,y⟩ := (sends_iff _).mp a.1
      exact ⟨_,p,t,congrArg Prod.fst y⟩
    · obtain ⟨_,d,u,t⟩ := ih v.cons.2 a
      exact ⟨_,supported_before v.cons.1 u d,u,t⟩

theorem two_contacts (b : Sound s) (a : Unique s) (v : Idle k l)
    (m : Supported (sceneAfter s l) k) (p : c ∈ (sceneAfter s l).here) (d : l.length ≤ 2) :
    Matched s (sceneAfter s l) k c f ∧ Unattached (sceneAfter s l) c ↔
      Occurred k c f s l := by
  have y : Matched s (sceneAfter s l) k c f ↔ Lost s (sceneAfter s l) k c f :=
    report_as_loss (live_path b _) m p rfl
  rw [y]
  constructor
  · rintro ⟨w,u⟩
    have r : c ∈ s.here := by
      obtain ⟨g,t,_,_,q⟩ := w
      exact (show child g = c from congrArg Prod.fst q) ▸ (b.1 _ t).2
    have z : Unbroken c s l := by
      match l with
      | [] => exact r
      | [_] => exact ⟨r,p⟩
      | [e,g] => exact ⟨r,previously_present (e := g) (s := act s e) p u,p⟩
      | _::_::_::_ => simp at d
    exact (occurred_as_loss b v m z).mpr w
  · intro t
    have r := was_at_start b v t
    have z : Unbroken c s l := by
      match l with
      | [] => exact r
      | [_] => exact ⟨r,p⟩
      | [e,g] =>
        refine ⟨r,?_,p⟩
        rcases t with t|t
        · exact (gets_iff.mp t.2).1
        · exact was_at_start (live_act b e) v.cons.2 t
      | _::_::_::_ => simp at d
    have x := (occurred_as_loss b v m z).mp t
    exact ⟨x,after_a_loss x z a⟩

end Composite.Ties.Return.Interval
