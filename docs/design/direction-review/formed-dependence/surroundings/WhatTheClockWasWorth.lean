import WhenTimingHelps

/-! A sharp horizon for the small instance. With time it is two
genuine contacts, without a clock or notice of others' actions it
is only one, even with the entire direct book of U. -/
namespace Composite.Ties.Return.Gap
open Finset Composite.Possibility.Four Interval Composite.Invitation

abbrev RecordAtU := List (Scene G) × List Bool × Book G

def timed (d : Nat) :=
  ∃ read : RecordAtU → Bool, ∀ l, realOutside separated l → l.length ≤ d →
    (read (logAt U separated l) = true ↔ T ∈ (sceneAfter separated l).here)

theorem with_clock (d : Nat) : timed d ↔ d ≤ 2 := by
  constructor
  · rintro ⟨read,w⟩
    by_contra n
    have m : 3 ≤ d := by omega
    have a := w _ both_ordinary.1 m
    have b := w _ both_ordinary.2 m
    rw [the_two_ends.1,indistinguishable_to_U.1] at a
    rw [the_two_ends.2] at b
    exact (show T ∉ lostT.here by decide) (b.mp (a.mpr (by decide)))
  · intro n
    exact ⟨fun r => usingTime r.2.1 r.2.2,fun _ v y => answer_early v (le_trans y n)⟩

def ownData (l : Script G) :=
  (view (sceneAfter separated l) {U},readAt U [] (events separated.here l))

def ordinary (d : Nat) :=
  ∃ read : Scene G × Book G → Bool, ∀ l, realOutside separated l → l.length ≤ d →
    (read (ownData l) = true ↔ T ∈ (sceneAfter separated l).here)

def backInSecret : Scene G :=
  ⟨insert T turned.here,{loseT,aside},{extra,other},∅,∅⟩

theorem later_change :
    realOutside separated [aside,loseT] ∧ record turned loseT backInSecret ∧
    T ∈ backInSecret.here ∧ ownData [aside] = ownData [aside,loseT] := by
  have z : record turned loseT backInSecret := by
    simp only [record,scene_eq]
    repeat' first | apply And.intro | decide
  refine ⟨?_,z,by decide,?_⟩
  · simp only [realOutside,actual_break.2.2.2.2]
    exact ⟨by decide,by decide,trivial⟩
  · simp only [ownData,sceneAfter,actual_break.2.2.2.2,z.2.2,Prod.mk.injEq,scene_eq]
    repeat' first | apply And.intro | decide

theorem private_only (d : Nat) : ordinary d ↔ d ≤ 1 := by
  constructor
  · rintro ⟨read,w⟩
    by_contra n
    have m : 2 ≤ d := by omega
    obtain ⟨p,r,y,z⟩ := later_change
    have a := w [aside] ⟨p.1,trivial⟩ (show 1 ≤ d by omega)
    have b := w _ p m
    simp only [sceneAfter,actual_break.2.2.2.2,r.2.2,z] at a b
    exact effects.2.1 (a.mp (b.mpr y))
  · intro n
    refine ⟨fun r => readLast T r.2,?_⟩
    intro l v y
    have k := le_trans y n
    have w := answer_early v (le_trans k (by decide))
    have t : roles U l ≠ [true,false] := by
      intro e
      have r := congrArg List.length e
      simp only [roles,List.length_map,List.length_cons,List.length_nil] at r
      omega
    rw [predicted,usingTime,if_neg t] at w
    exact w

end Composite.Ties.Return.Gap
