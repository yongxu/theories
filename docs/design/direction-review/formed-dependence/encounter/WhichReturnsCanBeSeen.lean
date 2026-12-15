import HowFarOneCanSee

/-! A complete one-event test. Allow either a pause or a single
attempt while the original response remains physically possible.
The decision procedure may use the entire old world. -/
namespace Composite.Ties.Return.Interval
open Finset
variable {H : Type*} [Group H] [DecidableEq H]
  {s t : Scene H} {f g : Call H} {p : H} {n : Nat}

def Covered (s : Scene H) (f : Call H) (n : Nat) :=
  ∀ g : Call H, enabled s.here g.1 g.2 → child g = child f → among g (reach s f n)

def nextOrNow (s t : Scene H) := t = s ∨ ∃ g, t = act s g

def AccurateHere (s : Scene H) (f : Call H) (n : Nat) (yes : Scene H → Bool) :=
  ∀ t, nextOrNow s t → enabled t.here f.1 f.2 →
    (yes (atRange t f n) = true ↔ child f ∈ (act t f).here)

def tryIfMissing (f : Call H) (v : Scene H) := decide (child f ∉ names v)

theorem switched (h : enabled s.here f.1 f.2) :
    child f ∈ (act s f).here ↔ child f ∉ s.here := by
  rw [matter,step,if_pos h];exact target ..

theorem newly_seen (v : p ∉ s.here) (b : p ∈ (act s g).here) :
    enabled s.here g.1 g.2 ∧ child g = p := by
  rw [matter,step] at b
  split at b
  next h =>
    refine ⟨h,?_⟩
    by_contra q
    exact v ((other _ (Ne.symm q)).mp b)
  · exact (v b).elim

theorem Covered.suffices (a : Made s) (h : enabled s.here f.1 f.2)
    (v : child f ∉ s.here) (r : Covered s f n) :
    AccurateHere s f n (tryIfMissing f) := by
  intro t m y
  have b : Made t := by
    rcases m with rfl|⟨g,rfl⟩
    · exact a
    · exact a.after g
  rw [tryIfMissing,decide_eq_true_iff,switched y,← reach_more]
  apply not_congr
  refine ⟨fun z => inside_reach b y _ z,?_⟩
  intro z
  rcases m with rfl|⟨g,rfl⟩
  · exact (v z).elim
  · obtain ⟨e,t⟩ := newly_seen v z
    rw [← t]; exact (first_seen a h e (t.symm ▸ v) n).mpr (r g e t)

theorem Covered.necessary (a : Made s) (h : enabled s.here f.1 f.2)
    (v : child f ∉ s.here) {yes : Scene H → Bool} (ok : AccurateHere s f n yes) :
    Covered s f n := by
  intro g e t
  by_contra z
  have b : child g ∉ s.here := by rw [t];exact v
  have k : act s g = born s g := by rw [act,if_pos e,if_neg b]
  have y : enabled (act s g).here f.1 f.2 := by
    rw [k]; exact ⟨mem_insert_of_mem h.1,mem_insert_of_mem h.2.1,h.2.2⟩
  have x : child f ∈ (act s g).here := by
    rw [k,← t];exact mem_insert_self (child g) s.here
  have m := ok (act s g) (.inr ⟨g,rfl⟩) y
  have u : atRange (act s g) f n = atRange s f n := by
    rw [k];exact (same_below a h b z).2
  rw [u,switched y] at m
  exact (m.mp ((ok s (.inl rfl) h).mpr ((switched h).mpr v))) x

theorem exact_range (a : Made s) (h : enabled s.here f.1 f.2) (v : child f ∉ s.here) :
    (∃ yes, AccurateHere s f n yes) ↔ Covered s f n :=
  ⟨fun ⟨_,w⟩ => Covered.necessary a h v w,
    fun t => ⟨tryIfMissing f,Covered.suffices a h v t⟩⟩

end Composite.Ties.Return.Interval
