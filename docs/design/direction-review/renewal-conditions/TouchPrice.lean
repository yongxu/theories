import OneTouch
import Access

/-!
# Joint time and contact budget for the old detector

At a delay of one, the earliest possible strike destroys the
distinction. The right schedule waits one tick first.
-/
namespace ReturnFuel.Rebuild.Fault.Front.Touch

open Dao.Core.LocalRegeneration
open ReturnPass (Piece)

theorem lost (a : Action) (hit : a.strike = true) :
    go (openAt false 1) a = go (openAt true 1) a := by
  have same : contact (openAt false 1).field 10 a = contact (openAt true 1).field 10 a := by
    rw [contact,contact,if_pos hit,if_pos hit]
    funext i
    by_cases l : i = 11
    · simp [remove,l]
    have e : (path false false (15+1)).field i = (path false true (15+1)).field i :=
      Classical.byContradiction fun h => l ((onlySite 1 i).mp h)
    dsimp only [openAt,remove]
    rw [e]
  change Plot.mk (step (switchAt (contact (openAt false 1).field 10 a))) _ =
    Plot.mk (step (switchAt (contact (openAt true 1).field 10 a))) _
  rw [same]
  rfl

theorem noContact (d : Nat) (l : 0 < d) (w : List Action) (none : attempts w = 0) :
    ¬ splits d w := by
  have passiveOnly (q : List Action) (r : Reader) (a : attempts q = 0) :
      q.foldl actual r = (q.map Action.byOne).foldl (walk false 1) r := by
    induction q generalizing r with
    | nil => rfl
    | cons i q ih =>
      rw [attempts] at a
      have e : i.strike = false := by
        cases z : i.strike
        · rfl
        rw [z] at a
        change 1+attempts q = 0 at a
        omega
      rw [List.map_cons,List.foldl_cons,List.foldl_cons,ih _ (by omega)]
      rcases i with ⟨u,v⟩
      dsimp at e
      subst u
      rfl
  have past := (sameIff .a .a 1 d).mpr ⟨l,Nat.le_refl _⟩ (w.map Action.byOne,())
  have eq : Dao.Core.Continuation.after actual ask (w,()) (arrive .a .a false false (15+d) 10) ↔
      Dao.Core.Continuation.after actual ask (w,()) (arrive .a .a false true (15+d) 10) := by
    dsimp only [Dao.Core.Continuation.after]
    rw [passiveOnly _ _ none,passiveOnly _ _ none]
    exact past
  rw [question,question,← Bool.eq_iff_iff] at eq
  exact fun h => h eq

theorem firstStep (w : List Action) (hit : splits 1 w) : 2 ≤ w.length := by
  cases w with
  | nil => exact False.elim (noContact 1 (by decide) [] rfl hit)
  | cons a w =>
    cases w with
    | cons => simp
    | nil =>
      cases e : a.strike
      · exact False.elim (noContact 1 (by decide) [a] (by rw [attempts,e]; rfl) hit)
      · rw [splits,List.foldl_cons,List.foldl_cons,lost a e] at hit
        exact False.elim (hit rfl)

def Able (d ticks budget : Nat) :=
  ∃ w, w.length ≤ ticks ∧ attempts w ≤ budget ∧ splits d w

theorem price (d ticks budget : Nat) :
    Able d ticks budget ↔ d ≤ 4 ∧ (probe d).length ≤ ticks ∧ attempts (probe d) ≤ budget := by
  refine ⟨?_,fun ⟨early,l,c⟩ => ⟨probe d,l,c,by rw [splits,found _ early,found _ early]; decide⟩⟩
  rintro ⟨w,l,c,hit⟩
  have early := (touchIff d).mp ⟨w,hit⟩
  have counted : attempts w ≤ w.length := by
    clear l c hit
    induction w with
    | nil => exact Nat.le_refl _
    | cons a w ih =>
      rw [attempts,List.length_cons]
      cases a.strike <;> simp [Bool.toNat] <;> omega
  refine ⟨early,?_⟩
  by_cases zero : d = 0
  · subst d; exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  have atLeast : 1 ≤ attempts w := by
    by_cases e : attempts w = 0
    · exact False.elim (noContact d (by omega) w e hit)
    omega
  rcases (show d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 by omega) with rfl|rfl|rfl|rfl
  · exact ⟨Nat.le_trans (firstStep _ hit) l,Nat.le_trans atLeast c⟩
  · exact ⟨by change 1 ≤ ticks; omega,Nat.le_trans atLeast c⟩
  all_goals
    have more : 2 ≤ attempts w := by
      apply Classical.byContradiction
      intro no
      rw [splits,fromFlat,fromFlat] at hit
      exact hit (oneCannot w _ _ (by decide) (by decide) (by decide) (by omega))
    exact ⟨by change 2 ≤ ticks; omega,Nat.le_trans more c⟩

#print axioms lost
#print axioms noContact
#print axioms firstStep
#print axioms price

end ReturnFuel.Rebuild.Fault.Front.Touch
