import VisitLive

/-!
# Exact location of a remembered encounter, for all future times

The fixed register remains informative after the delay. Without the
delay the difference travels to the right. Moving the entire line
by fiat would give the wrong intervention and the wrong accounting.
-/
namespace ReturnFuel.Rebuild.Fault.Front

open Dao.Core.LocalRegeneration
open TripleGrowth (Solid Supported growsExactly)

private theorem repeats (here p : Bool) : step (paired here p) = paired here (!p) := by
  apply funext
  cases here <;> cases p <;> refine checked rfl ?_ <;>
    intro j <;> match j with | 0 | 1 | _+2 => rfl

theorem heldPhase (here : Bool) (d : Nat) :
    (path true here (7+d)).field = paired here (clock true d) := by
  induction d with
  | zero => rw [(waitThenTake here).2.2]; rfl
  | succ d ih =>
    have no : (order true (7+d) (path true here (7+d)).field).turn = false := by
      rw [ih,order,if_neg (by omega)]
      cases here <;> cases clock true d <;> rfl
    rw [← Nat.add_assoc,justVote (show launchAt true ≤ 7+d from Nat.le_add_right _ _) (.inl no),
      ih,clock,repeats]

theorem holds (here : Bool) (n : Nat) :
    register (path true here n).field 10 = here := by
  by_cases l : 7 ≤ n
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
    rw [heldPhase]
    cases here <;> cases clock true d <;> rfl
  rcases (show n ≤ 4 ∨ n = 5 ∨ n = 6 by omega) with h|rfl|rfl
  · rw [opened _ _ _ h]
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 by omega) with rfl|rfl|rfl|rfl|rfl <;>
      cases here <;> rfl
  · rw [(waitThenTake here).1]; cases here <;> rfl
  · rw [(waitThenTake here).2.1]; cases here <;> rfl

private theorem growing (here : Bool) (d : Nat) (i : Int) :
    evolve (sites (strip (-16) (tip here))) d i = true ↔
      -16-(d:Int) ≤ i ∧ i ≤ tip here + (d:Int) :=
  growsExactly _ _ _ (by cases here <;> decide)
    (fun j l r => (inside j _ _).mpr ⟨l,r⟩) (fun j => (inside j _ _).mp) d i

theorem rapidTail (here : Bool) (d : Nat) :
    (path false here (15+d)).field = evolve (sites (strip (-16) (tip here))) d := by
  induction d with
  | zero => rw [fast here _ (by decide)]; rfl
  | succ d ih =>
    have lit (j : Int) (l : -10 ≤ j) (r : j ≤ -8) :
        (path false here (15+d)).field j = true := by
      rw [ih,growing]
      unfold tip
      split <;> omega
    have eq := (lit (-10) (by decide) (by decide)).trans (lit (-8) (by decide) (by decide)).symm
    rw [← Nat.add_assoc,justVote (by change 6 ≤ 15+d; omega) (.inr eq),ih,evolve]

theorem front (here : Bool) (d : Nat) (i : Int) :
    (path false here (15+d)).field i = true ↔ -16-(d:Int) ≤ i ∧ i ≤ tip here + (d:Int) := by
  rw [rapidTail,growing]

theorem onlySite (d : Nat) (i : Int) :
    (path false false (15+d)).field i ≠ (path false true (15+d)).field i ↔ i = 10+(d:Int) := by
  rw [Ne,Bool.eq_iff_iff,front,front]
  simp only [tip,Bool.false_eq_true,↓reduceIte]
  omega

/-- The same old register at 10,11, translated by the reader.
It reports whether *neither* site is lit. -/
theorem onlyRegister (d : Nat) (i : Int) :
    register (path false false (15+d)).field i ≠ register (path false true (15+d)).field i
      ↔ i = 10+(d:Int) := by
  have on (here : Bool) : register (path false here (15+d)).field i = false ↔
      -17-(d:Int) ≤ i ∧ i ≤ tip here + (d:Int) := by
    simp only [register,Bool.not_eq_false',Bool.or_eq_true,front]
    unfold tip
    split <;> omega
  have test (u v : Bool) : u = v ↔ (u = false ↔ v = false) := by cases u <;> cases v <;> decide
  rw [Ne,test,on,on]
  simp only [tip,Bool.false_eq_true,↓reduceIte]
  omega

theorem lastReading (n : Nat) :
    (∀ here : Bool, register (path false here n).field 10 = here) ↔ n ≤ 15 := by
  refine ⟨fun a => ?_,fun h here => localUntil here n h⟩
  by_cases early : n ≤ 15
  · exact early
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 15 ≤ n)
  have eq := (onlyRegister d 10).mp (by rw [a,a]; decide)
  omega

#print axioms heldPhase
#print axioms holds
#print axioms rapidTail
#print axioms front
#print axioms onlySite
#print axioms onlyRegister
#print axioms lastReading

end ReturnFuel.Rebuild.Fault.Front
