import FixedContact
import TripleGrowth

/-!
# The least supply for these sites and this deadline

Both facing sites must be present in each phase. With no cut, or either
single cut, the entire other phase has to be reached in one tick. There
is no restriction on the rest of the line, not even finite support. No
condition is imposed on two simultaneous cuts. Least is by inclusion.
-/

namespace LeastSupply

open Dao.Core.LocalRegeneration FixedContact JointTrace WorkReserve TripleGrowth

structure Supplies (s : Bool → State) : Prop where
  haveL (b : Bool) : s b (left b) = true
  haveR (b : Bool) : s b (right b) = true
  idle (b : Bool) : Same (step (s b)) (s (!b))
  giveL (b : Bool) : Same (step (remove [left b] (s b))) (s (!b))
  giveR (b : Bool) : Same (step (remove [right b] (s b))) (s (!b))

theorem enough : Supplies (fun b => small b true) := by
  constructor
  · intro b; cases b <;> rfl
  · intro b; cases b <;> rfl
  all_goals intro b; cases b <;> refine checked rfl ?_ <;> intro n <;>
    match n with | 0 | _+1 => rfl

variable {s : Bool → State}

private theorem dense (h : Supplies s) (b : Bool) (a : Int)
    (x : s b a = true) (y : s b (a+1) = true) (z : s b (a+2) = true) :
    ∀ p i, s p i = true := by
  have solid : Solid (s b) a (a+2) := by
    intro i lo hi
    have e : i = a ∨ i = a+1 ∨ i = a+2 := by omega
    rcases e with rfl | rfl | rfl <;> assumption
  have two : Same (step (step (s b))) (s b) := by
    apply (h.idle b).step.trans
    cases b <;> exact h.idle _
  have period (n : Nat) : Same (evolve (s b) (n+n)) (s b) := by
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih =>
      rw [show n+1+(n+1) = n+n+1+1 by omega]
      exact ih.step.step.trans two
  have all (i : Int) : s b i = true := by
    let n := (a-i).natAbs
    apply (period n i).symm.trans
    exact grows _ _ solid _ i (by unfold n; omega) (by unfold n; omega)
  have other (i : Int) : s (!b) i = true := by
    apply (h.idle b i).symm.trans
    unfold step
    rw [all,all,all,all]
    rfl
  intro p
  cases p <;> cases b <;> first | exact all | exact other

private theorem parts (h : Supplies s) :
    (s false (-11) = true ∧ s false (-8) = true ∧ s false (-7) = true ∧
      s false (-4) = true ∧ s false (-3) = true ∧ s false 0 = true) ∧
    (s true (-10) = true ∧ s true (-9) = true ∧ s true (-6) = true ∧
      s true (-5) = true ∧ s true (-2) = true ∧ s true (-1) = true) := by
  by_cases all : ∀ b i, s b i = true
  · exact ⟨⟨all _ _,all _ _,all _ _,all _ _,all _ _,all _ _⟩,
      ⟨all _ _,all _ _,all _ _,all _ _,all _ _,all _ _⟩⟩
  have a : s false (-7) = true := h.haveL false
  have b : s false (-4) = true := h.haveR false
  have c : s true (-6) = true := h.haveL true
  have d : s true (-5) = true := h.haveR true
  have l : fire (s false (-8)) false (s false (-5)) (s false (-4)) = true := by
    have e := (h.giveL false (-6)).trans c
    change fire (s false (-8) && true) (s false (-7) && false)
      (s false (-5) && true) (s false (-4) && true) = true at e
    rwa [Bool.and_false,Bool.and_true,Bool.and_true,Bool.and_true] at e
  have r : fire (s false (-7)) (s false (-6)) false (s false (-3)) = true := by
    have e := (h.giveR false (-5)).trans d
    change fire (s false (-7) && true) (s false (-6) && true)
      (s false (-4) && false) (s false (-3) && true) = true at e
    rwa [Bool.and_false,Bool.and_true,Bool.and_true,Bool.and_true] at e
  rw [b] at l
  rw [a] at r
  have off : s false (-6) = false := by
    cases e : s false (-6)
    · rfl
    cases u : s false (-8)
    · cases v : s false (-5)
      · rw [u,v] at l
        exact False.elim (Bool.noConfusion l)
      · exact False.elim (all (dense h false (-7) a e v))
    · exact False.elim (all (dense h false (-8) u a e))
  rw [off] at r
  have j : s false (-3) = true := by
    cases v : s false (-3)
    · rw [v] at r
      exact False.elim (Bool.noConfusion r)
    · rfl
  have k : s false (-8) = true := by
    cases u : s false (-8)
    · cases v : s false (-5)
      · rw [u,v] at l
        exact False.elim (Bool.noConfusion l)
      · exact False.elim (all (dense h false (-5) v b j))
    · rfl
  have leftDark : s true (-7) = false := by
    cases t : s true (-7)
    · rfl
    · exact False.elim (all (dense h true (-7) t c d))
  have rightDark : s true (-4) = false := by
    cases t : s true (-4)
    · rfl
    · exact False.elim (all (dense h true (-6) c d t))
  have l' := (h.giveL true (-8)).trans k
  change fire (s true (-10) && true) (s true (-9) && true)
    (s true (-7) && true) (s true (-6) && false) = true at l'
  rw [leftDark,c] at l'
  have r' := (h.giveR true (-3)).trans j
  change fire (s true (-5) && false) (s true (-4) && true)
    (s true (-2) && true) (s true (-1) && true) = true at r'
  rw [rightDark,d] at r'
  have x : s true (-10) = true ∧ s true (-9) = true := by
    revert l'
    cases s true (-10) <;> cases s true (-9) <;> decide
  have y : s true (-2) = true ∧ s true (-1) = true := by
    revert r'
    cases s true (-2) <;> cases s true (-1) <;> decide
  refine ⟨⟨?_,k,a,b,j,?_⟩,x.1,x.2,c,d,y.1,y.2⟩
  · apply (h.idle true (-11)).symm.trans
    change fire (s true (-13)) (s true (-12)) (s true (-10)) (s true (-9)) = true
    rw [x.1,x.2]
    cases s true (-13) <;> cases s true (-12) <;> rfl
  · apply (h.idle true 0).symm.trans
    change fire (s true (-2)) (s true (-1)) (s true 1) (s true 2) = true
    rw [y.1,y.2]
    cases s true 1 <;> cases s true 2 <;> rfl

theorem least (h : Supplies s) (b : Bool) : Below (small b true) (s b) := by
  obtain ⟨⟨a,c,d,e,f,g⟩,u,v,w,x,y,z⟩ := parts h
  intro i lit
  cases i with
  | ofNat n =>
    cases n <;> cases b <;> first | exact g | exact False.elim (Bool.noConfusion lit)
  | negSucc n =>
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | _+11 =>
      cases b <;> first | assumption | exact False.elim (Bool.noConfusion lit)

#print axioms enough
#print axioms least

end LeastSupply
