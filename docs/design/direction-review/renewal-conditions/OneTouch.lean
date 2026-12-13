import TouchLimit

/-!
# Why one touch is not enough after three ticks of delay

Before touching, the observer is in the expanding interval. If
touching near its right edge, after one vote the observer is again
inside a solid block in both histories. With no further touches,
the observer cannot outrun it.
-/
namespace ReturnFuel.Rebuild.Fault.Front.Touch

open Dao.Core.LocalRegeneration
open TripleGrowth (Solid stepSolid)

def attempts : List Action → Nat
  | [] => 0
  | a::w => a.strike.toNat + attempts w

def Covered (p : Plot) := ∃ l r : Int,
  l ≤ -10 ∧ -8 ≤ r ∧ l ≤ p.pos ∧ p.pos ≤ r ∧ Solid p.field l r

private theorem still {s : State} {l r : Int} (lit : Solid s l r)
    (a : l ≤ -10) (b : -8 ≤ r) : switchAt s = s := by
  unfold switchAt
  split
  · funext i
    unfold swing flipAt
    split
    · subst i; rw [lit (-8) (by omega) b,lit (-10) a (by omega)]
    split
    · subst i; rw [lit (-8) (by omega) b,lit (-10) a (by omega)]
    rfl
  rfl

theorem insideAlways {p : Plot} (h : Covered p) (w : List Action) (none : attempts w = 0) :
    read (w.foldl go p) = false := by
  induction w generalizing p with
  | nil =>
    obtain ⟨_,_,_,_,a,b,lit⟩ := h
    rw [List.foldl_nil,read,register,lit _ a b]
    rfl
  | cons a w ih =>
    rw [attempts] at none
    have off : a.strike = false := by
      cases e : a.strike
      · rfl
      · rw [e] at none
        change 1+attempts w = 0 at none
        omega
    apply ih _ (by omega)
    obtain ⟨l,r,lo,hi,x,y,lit⟩ := h
    have m := a.byOne.property
    simp only [go,contact,off,Bool.false_eq_true,↓reduceIte,still lit lo hi]
    exact ⟨l-1,r+1,by omega,by omega,by dsimp only; omega,by dsimp only; omega,stepSolid _ _ _ (by omega) lit⟩

theorem beforeTouch (here : Bool) (d : Nat) (i : Int) (a : Action)
    (off : a.strike = false) :
    go (flat here d i) a = flat here (d+1) (i+a.byOne.val) := by
  have lit : Solid (flat here d i).field (-10) (-8) := by
    intro j l r
    rw [flat,inside]
    unfold tip; split <;> omega
  have vote : step (flat here d i).field = (flat here (d+1) (i+a.byOne.val)).field := by
    have e (n : Nat) (j : Int) :
        (flat here n j).field = evolve (sites (strip (-16) (tip here))) n := by
      have p := congrArg Plot.field (fromFlat here n)
      exact p.symm.trans (rapidTail here n)
    rw [e d i,e (d+1) _,evolve]
  simp only [go,contact,off,Bool.false_eq_true,↓reduceIte,still lit (by decide) (by decide)]
  exact congrArg (fun s => Plot.mk s (i+a.byOne.val)) vote

theorem afterTouch (here : Bool) (d : Nat) (i : Int) (a : Action) (on : a.strike = true)
    (left : -7 ≤ i) (gap : i+3 ≤ 10+(d:Int)) : Covered (go (flat here d i) a) := by
  let s := contact (flat here d i).field i a
  have base (j : Int) (l : -16-(d:Int) ≤ j) (r : j ≤ i+2) (x : j ≠ i) (y : j ≠ i+1) :
      s j = true := by
    have p : (flat here d i).field j = true := by
      rw [flat,inside]; unfold tip; split <;> omega
    simp [s,contact,on,remove,x,y,p]
  have lit : Solid s (-16-(d:Int)) (i-1) :=
    fun j u v => base j u (by omega) (by omega) (by omega)
  have more : Solid (step s) (-16-(d:Int)-1) (i+1) := by
    intro j l r
    by_cases edge : j = i+1
    · rw [step,base (j-2) (by omega) (by omega) (by omega) (by omega),
        base (j+1) (by omega) (by omega) (by omega) (by omega)]
      cases s (j-1) <;> cases s (j+2) <;> rfl
    exact stepSolid _ _ _ (by omega) lit _ l (by omega)
  have m := a.byOne.property
  change Covered ⟨step (switchAt s),i+a.byOne.val⟩
  rw [still lit (by omega) (by omega)]
  refine ⟨_,_,?_,?_,?_,?_,more⟩ <;> dsimp only <;> omega

theorem oneCannot (w : List Action) (d : Nat) (i : Int) (late : 3 ≤ d)
    (left : 13 ≤ i+(d:Int)) (right : i+3 ≤ 10+(d:Int)) (one : attempts w ≤ 1) :
    read (w.foldl go (flat false d i)) = read (w.foldl go (flat true d i)) := by
  induction w generalizing d i with
  | nil =>
    have seen (here : Bool) : read (flat here d i) = false := by
      have localOn : (flat here d i).field i = true := by
        rw [flat,inside]; unfold tip; split <;> omega
      unfold read register
      change (!( (flat here d i).field i || _)) = false
      rw [localOn]; rfl
    exact (seen _).trans (seen _).symm
  | cons a w ih =>
    by_cases far : i < -7
    · exact (eastWall d i (by omega) (by omega)).never (a::w)
    rw [attempts] at one
    rw [List.foldl_cons,List.foldl_cons]
    cases e : a.strike with
    | false =>
      have m := a.byOne.property
      rw [beforeTouch _ _ _ _ e,beforeTouch _ _ _ _ e]
      apply ih <;> omega
    | true =>
      rw [e] at one
      have none : attempts w = 0 := by change 1 + attempts w ≤ 1 at one; omega
      rw [insideAlways (afterTouch _ d i a e (by omega) right) w none,
        insideAlways (afterTouch _ d i a e (by omega) right) w none]

#print axioms insideAlways
#print axioms beforeTouch
#print axioms afterTouch
#print axioms oneCannot

end ReturnFuel.Rebuild.Fault.Front.Touch
