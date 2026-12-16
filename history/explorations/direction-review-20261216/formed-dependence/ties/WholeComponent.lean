import WhoStillKnows

/-! In a closed region even the current state of every reachable
neighbor may be insufficient for the global membership test. A
separate archive or a message sent before separation would be a
different information channel. -/
namespace Composite.Ties
open Finset
variable {H : Type*} [Group H] [DecidableEq H]
  {s t : Scene H} {m u : State H} {e : Call H}

theorem restrict_twice (s : Scene H) (a : u ⊆ m) : view (view s m) u = view s u := by
  have k (x : H) (z : x ∈ u) := a z
  rw [scene_eq]
  simp only [view]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> ext i <;> simp only [mem_inter,mem_filter] <;> grind

theorem closed_region (agree : view s m = view t m) (closed : Sound (view s m))
    (startHere : pair e ⊆ m) (n : Nat) :
    heard s e n = heard t e n ∧ names (heard s e n) ⊆ m := by
  have k (u : State H) (b : u ⊆ m) :
      view s u = view t u ∧ names (view s u) ⊆ m := by
    rw [← restrict_twice s b,← restrict_twice t b,← agree]
    exact ⟨rfl,(inside closed u).trans inter_subset_left⟩
  induction n with
  | zero => exact k _ startHere
  | succ n ih =>
    rw [heard,heard,← ih.1]
    exact k _ ih.2

end Composite.Ties

namespace Composite.Possibility.Four.Echo.Linked.Crossing
open Composite.Ties Finset

def connected : State G := {J,M,K,A,P,W}

def seenTogether : Site :=
  ⟨connected,{(K,A)},{(W,P)},pulse,{(J,true,K),(M,true,A),(M,true,P)}⟩

theorem whole_region (i : Bool) :
    view (isolated i) connected = seenTogether ∧ Sound seenTogether ∧
    names (Ties.heard (isolated i) (J,M) 1) = connected ∧
    U ∉ connected ∧ X ∉ connected ∧ D ∉ connected := by
  cases i <;> simp only [scene_eq,Sound,Has] <;> decide

theorem at_every_depth (n : Nat) :
    Ties.heard (isolated true) (J,M) n = Ties.heard (isolated false) (J,M) n ∧
    U ∉ names (Ties.heard (isolated true) (J,M) n) ∧
    U ∉ names (Ties.heard (isolated false) (J,M) n) := by
  obtain ⟨a,h,_,k,_⟩ := whole_region true
  have b := (whole_region false).1
  have sub : pair (J,M) ⊆ connected := by decide
  obtain ⟨u,m⟩ := closed_region (a.trans b.symm) (by rw [a]; exact h) sub n
  rw [← u]
  exact ⟨rfl,fun p => k (m p),fun p => k (m p)⟩

theorem after_separation (i : Bool) :
    (U ∈ (isolated i).here ↔ i = false) ∧
    (U ∈ (Ties.act (isolated i) (J,M)).here ↔ i = true) ∧
    U ∈ (incident (isolated i) (J,M)).here ∧
    (Visible (isolated i) (J,M) ↔ i = true) := by
  cases i <;> decide

/-- A rule reading the whole region and any deterministic transform of
its present records cannot realize the global toggle on both inputs.
The global operation treats a remote occurrence as the very same one. -/
theorem impossible_here :
    ¬ ∃ outcome : Site → Marks G → Bool, ∀ i,
      outcome (view (isolated i) connected) pulse = true ↔
        U ∈ (Ties.act (isolated i) (J,M)).here := by
  rintro ⟨r,w⟩
  have a := w true
  have b := w false
  rw [(whole_region true).1,(after_separation true).2.1] at a
  rw [(whole_region false).1,(after_separation false).2.1] at b
  exact Bool.false_ne_true (b.mp (a.mpr rfl))

end Composite.Possibility.Four.Echo.Linked.Crossing
