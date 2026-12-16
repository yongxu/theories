import WordScales
import EncounterRenewal

/-!
Use actual reachable histories rather than an arbitrary line as starting states.
There are no repairs. A word records waits (false) and hits (true).
-/

namespace EncounterWords

open EncounterTrace EncounterRenewal WordScales

abbrev History := List Bool × Bool

/-- Start with the given phase, play the whole past on the integer line,
and read only whether both sites on the central right are dark. -/
def now (h : History) := register (h.1.foldl move (fresh h.2))
def stage (h : History) := h.1.foldl update Level.new

theorem readStage (h : History) : now h = isSpent (stage h) :=
  count (k := .new) (p := h.2) (s := fresh h.2) (fun _ => rfl) h.1

def hits : List Bool → Nat
  | [] => 0
  | false :: w => hits w
  | true :: w => hits w + 1

private theorem classify (w : List Bool) (k : Level) :
    w.foldl update k =
      if hits w = 0 then k else if hits w = 1 then bump k else .spent := by
  induction w generalizing k with
  | nil => rfl
  | cons a w ih =>
    cases a
    · exact ih k
    · change w.foldl update (bump k) = _
      rw [ih, hits]
      cases k <;> cases hits w with
      | zero => rfl
      | succ n => cases n <;> rfl

private theorem afterWord (h : History) (w : List Bool) :
    now (h.1 ++ w,h.2) =
      isSpent (if hits w = 0 then stage h else if hits w = 1 then bump (stage h)
        else .spent) := by
  rw [readStage]
  unfold stage
  rw [← classify]
  exact congrArg isSpent (List.foldl_append (l := h.1) (l' := w))

private theorem byAppend {O : Type} (q : History → O) (w : List Bool) :
    Exact (recorder Bool) q w ↔ ∀ s t : History, q s = q t →
      q (s.1 ++ w,s.2) = q (t.1 ++ w,t.2) := by
  constructor
  · intro h s t eq
    obtain ⟨v,tr,e⟩ := h s t eq _ ((recorderTrace t (t.1 ++ w,t.2) w).mpr rfl)
    rwa [(recorderTrace _ _ _).mp tr] at e
  · intro h s t eq v tr
    rw [(recorderTrace _ _ _).mp tr]
    exact ⟨_, (recorderTrace _ _ _).mpr rfl, h s t eq⟩

/-- Zero hits preserve the bit, two or more force it, one exposes the hidden stage. -/
theorem exactIff (w : List Bool) : Exact (recorder Bool) now w ↔ hits w ≠ 1 := by
  rw [byAppend]
  constructor
  · intro h one
    have e := h ([],false) ([true],false) (by rw [readStage,readStage]; rfl)
    rw [afterWord,afterWord,one] at e
    exact Bool.noConfusion (show false = true from e)
  · intro ne s t eq
    rw [afterWord,afterWord,if_neg ne,if_neg ne]
    rw [readStage,readStage] at eq
    split
    · exact eq
    · rfl

theorem stageExact (w : List Bool) : Exact (recorder Bool) stage w := by
  rw [byAppend]
  intro s t eq
  change (s.1 ++ w).foldl update Level.new = (t.1 ++ w).foldl update Level.new
  rw [List.foldl_append,List.foldl_append,show s.1.foldl update Level.new =
    t.1.foldl update Level.new from eq]

/-- Requiring even one one-hit word forces every adequate refinement to
retain all three stages. No assumption that every future word is allowed. -/
theorem minimal {O : Type} (q : History → O) (reads : ∀ s t, q s = q t → now s = now t)
    {w : List Bool} (one : hits w = 1) (ok : Exact (recorder Bool) q w)
    (s t : History) (same : q s = q t) : stage s = stage t := by
  have a := reads _ _ same
  have b := reads _ _ ((byAppend q w).mp ok s t same)
  rw [readStage,readStage] at a
  rw [afterWord,afterWord,one] at b
  cases hs : stage s <;> cases ht : stage t <;> rw [hs,ht] at a b <;>
    first | rfl | exact Bool.noConfusion a | exact Bool.noConfusion b

#print axioms readStage
#print axioms exactIff
#print axioms stageExact
#print axioms minimal

end EncounterWords
