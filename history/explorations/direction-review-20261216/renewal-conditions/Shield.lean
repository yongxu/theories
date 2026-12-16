import TouchRun

/-!
# A moving edge that contacts cannot reach

The two scenes agree up to a solid triple. The reader cannot break
that triple before its expansion by one more site. Use the same
argument facing either direction, without reflecting the actual
switch or changing the location of the two-site detector.
-/
namespace ReturnFuel.Rebuild.Fault.Front.Touch

open Dao.Core.LocalRegeneration
open TripleGrowth (Solid stepSolid)

def coord (west : Bool) (i : Int) := if west then -i else i

theorem vote (west : Bool) (s : State) (i : Int) :
    step s (coord west i) = step (s ∘ coord west) i := by
  cases west
  · rfl
  change fire (s (-i-2)) (s (-i-1)) (s (-i+1)) (s (-i+2)) =
    fire (s (-(i-2))) (s (-(i-1))) (s (-(i+1))) (s (-(i+2)))
  rw [show -(i-2) = -i+2 by omega,show -(i-1) = -i+1 by omega,
    show -(i+1) = -i-1 by omega,show -(i+2) = -i-2 by omega]
  unfold fire
  congr 1 <;> first | omega | apply propext; omega

def prepareAt (p : Plot) (a : Action) := switchAt (contact p.field p.pos a)

structure Shield (west : Bool) (k : Int) (p q : Plot) : Prop where
  place : p.pos = q.pos
  far : 13 ≤ k
  room : coord west p.pos + (if west then 3 else 4) ≤ k
  same : ∀ i, coord west i ≤ k → p.field i = q.field i
  rim : Solid (p.field ∘ coord west) (k-2) k

variable {west : Bool} {k : Int} {p q : Plot}

theorem Shield.reads (h : Shield west k p q) : read p = read q := by
  have room := h.room
  rw [read,read,← h.place,register,register,h.same,h.same]
  all_goals cases west <;> simp [coord] at room ⊢ <;> omega

theorem Shield.prepared (h : Shield west k p q) (a : Action) (i : Int)
    (l : coord west i ≤ k) : prepareAt p a i = prepareAt q a i := by
  have same (j : Int) (lt : coord west j ≤ k) :
      contact p.field p.pos a j = contact q.field q.pos a j := by
    rw [contact,contact,← h.place]
    split
    · rw [remove,remove,h.same j lt]
    · exact h.same j lt
  have far := h.far
  unfold prepareAt switchAt
  rw [same (-7) (by cases west <;> simp [coord] <;> omega),
    same (-6) (by cases west <;> simp [coord] <;> omega)]
  split
  · apply same
    unfold flipAt
    split
    · cases west <;> simp [coord] <;> omega
    split
    · cases west <;> simp [coord] <;> omega
    exact l
  · exact same i l

theorem Shield.front (h : Shield west k p q) (a : Action) :
    Solid (prepareAt p a ∘ coord west) (k-2) k ∧
    Solid (prepareAt q a ∘ coord west) (k-2) k := by
  have first : Solid (prepareAt p a ∘ coord west) (k-2) k := by
    intro i lo hi
    have room := h.room
    have far := h.far
    have avoid : coord west i ≠ -10 ∧ coord west i ≠ -8 ∧
        coord west i ≠ p.pos ∧ coord west i ≠ p.pos+1 := by
      cases west <;> simp [coord] at room ⊢ <;> omega
    have value : p.field (coord west i) = true := h.rim i lo hi
    simp only [Function.comp_apply,prepareAt,switchAt]
    have raw : contact p.field p.pos a (coord west i) = true := by
      unfold contact
      split
      · simp [remove,avoid.2.2.1,avoid.2.2.2,value]
      · exact value
    split
    · rw [swing,flipAt,if_neg avoid.1,if_neg avoid.2.1,raw]
    · exact raw
  exact ⟨first,fun i lo hi => (h.prepared a (coord west i) (by
    cases west <;> simp [coord] <;> omega)).symm.trans (first i lo hi)⟩

theorem Shield.next (h : Shield west k p q) (a : Action) :
    Shield west (k+1) (go p a) (go q a) := by
  obtain ⟨s,t⟩ := h.front a
  have u := stepSolid _ _ _ (by omega : k-2+2 ≤ k) s
  have v := stepSolid _ _ _ (by omega : k-2+2 ≤ k) t
  have advance (j : Int) (l : j ≤ k+1) :
      step (prepareAt p a) (coord west j) = step (prepareAt q a) (coord west j) := by
    rw [vote,vote]
    by_cases near : k-2 ≤ j
    · exact (u j (by omega) l).trans (v j (by omega) l).symm
    have matchAt (z : Int) (hz : z ≤ k) :
        (prepareAt p a ∘ coord west) z = (prepareAt q a ∘ coord west) z :=
      h.prepared a (coord west z) (by cases west <;> simp [coord] <;> omega)
    unfold step
    rw [matchAt _ (by omega),matchAt _ (by omega),matchAt _ (by omega),matchAt _ (by omega)]
  refine ⟨congrArg (· + a.byOne.val) h.place,Int.le_trans h.far (by omega),?_,?_,?_⟩
  · have m := a.byOne.property
    have r := h.room
    dsimp only [go]
    cases west <;> simp [coord] at r ⊢ <;> omega
  · intro i l
    have eq := advance _ l
    rw [show coord west (coord west i) = i by cases west <;> simp [coord]] at eq
    exact eq
  · intro i lo hi
    exact (vote west (prepareAt p a) i).trans (u _ (by omega) hi)

theorem Shield.never (h : Shield west k p q) (word : List Action) :
    read (word.foldl go p) = read (word.foldl go q) := by
  induction word generalizing k p q with
  | nil => exact h.reads
  | cons a w ih => exact ih (h.next a)

#print axioms vote
#print axioms Shield.next
#print axioms Shield.never

end ReturnFuel.Rebuild.Fault.Front.Touch
