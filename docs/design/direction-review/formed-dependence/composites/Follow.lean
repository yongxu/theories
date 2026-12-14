import Relay

/-! Remove the stored cursor. Only r is held fixed after the first contact.
Restrict attention to steps with r on the left that grow the active set.
There is exactly one such partner at every stage of this experiment. -/
namespace Composite.Two
open Finset
variable {G : Type*} [Group G] [DecidableEq G] (d : Two G)

def grows (s : State G) (x : G) := enabled s d.r x ∧ d.r*x ∉ s

def follow (s : State G) : Nat → State G → Prop
  | 0, t => enabled s d.b d.a ∧ t = step s d.b d.a
  | n+1, t => ∃ u x, follow s n u ∧ d.grows u x ∧ t = step u d.r x

def can_cut (s : State G) (i : Nat) :=
  ∃ t x y, d.follow s i t ∧ d.grows t x ∧ d.relay t x y

/-- Growth can also be expressed solely as the possibility of two
successive contacts, with the newly produced item in the second. -/
theorem grows_iff (s : State G) (x : G) :
    d.grows s x ↔ Live s [(d.r,x),(d.r,d.r*x)] := by
  constructor
  · rintro ⟨on,miss⟩
    exact ⟨on,(starts on miss).2.1,trivial⟩
  · intro h
    have m := h.2.1.2.1
    rw [step,if_pos h.1,target] at m
    exact ⟨h.1,m⟩

variable {d} (fr : d.Free)
include fr

theorem Free.only (P : Finset Nat) (k : Nat) (x : G) :
    d.grows (d.stage P k) x ↔ x = d.f (k+1) := by
  have b := fr.ready P k
  have mem := b.2.2.1
  constructor
  · rintro ⟨on,miss⟩
    rcases d.support P k x on.2.1 with ⟨m,rfl⟩|⟨j,rfl⟩
    · exact False.elim (on.2.2 (by rw [← pow_succ',← pow_succ]))
    · have lo := (mem j).mp on.2.1
      rw [forward] at miss
      have hi := mt (mem (j+1)).mpr miss
      rw [show j = k+1 by omega]
  · rintro rfl
    refine ⟨⟨b.2.1,(mem _).mpr le_rfl,fr.clash _⟩,?_⟩
    rw [forward]; exact mt (mem _).mp (by omega)

theorem Free.route (P : Finset Nat) (i : Nat) (t : State G) :
    d.follow (d.home P) i t ↔ t = d.stage P i := by
  induction i generalizing t with
  | zero =>
    rw [follow,and_iff_right (fr.ready P 0).1.1]; rfl
  | succ i ih =>
    have eq : d.stage P (i+1) = step (d.stage P i) d.r (d.f (i+1)) := by
      rw [stage,build,append,run,run]; rfl
    rw [follow,eq]
    constructor
    · rintro ⟨u,x,h,g,e⟩
      rw [(ih u).mp h] at g e
      rwa [(fr.only P i x).mp g] at e
    · intro h
      exact ⟨_,_,(ih _).mpr rfl,(fr.only P i _).mpr rfl,h⟩

/-- No partner labels or output value supplied to the last two calls.
The permitted branch is characterized by a loss of the old contact. -/
theorem Free.intrinsic (P : Finset Nat) (i : Nat) :
    d.can_cut (d.home P) i ↔ i ∈ P := by
  constructor
  · rintro ⟨t,x,y,h,g,e⟩
    rw [(fr.route P i t).mp h] at g e
    rw [(fr.only P i x).mp g] at e
    exact ((fr.transmit P i).mp e).2
  · intro h
    exact ⟨_,_,_,(fr.route P i _).mpr rfl,(fr.only P i _).mpr rfl,
      (fr.transmit P i).mpr ⟨rfl,h⟩⟩

theorem Free.same (P : Finset Nat) (i : Nat) :
    d.can_cut (d.home P) i ↔ d.reading (d.home P) i :=
  (fr.intrinsic P i).trans (fr.scan P i).symm

theorem Free.carries_cut (n : Nat) : d.Carries d.can_cut n :=
  fr.store fr.intrinsic n

end Composite.Two
