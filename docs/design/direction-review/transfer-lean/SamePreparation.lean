import LiveRecord
import LongPreparation

/-!
# From the very same unassisted preparation to all three budgets
-/
set_option autoImplicit false
namespace SamePreparation

open Concern.Reaction Concern.Reaction.OldUse Concern.Reaction.Window
open FlightUse AssaySize ProbeCount ReadAssay MovingAssay
universe u
variable {S : Type u} [DecidableEq S] {edge : S → S → Prop}
  {o x y : S} {life w N lag j : Nat} {h : Memory S} {s : State S}
  {r t q : Round edge x y} {f g : Split x y} {R : Round edge x y → Prop}


open AssayScale SpareFlight RemainingTests TestHorizon StableSplit LongPreparation

theorem withSkip (hi : FirstOnly o life r) (lo : SecondOnly o life t)
    (both : timely o life q.first ∧ timely o life q.second)
    (pos : 0 < w) (lead : (w : Int) ≤ gap x y s.book)
    (no : ¬ easy x y w s.book (free N lag s.busy)) :
    ∀ P : Round edge x y → Prop, P r → P t → P q → spare P o life →
      (within P N lag o life w s j ↔ 2 ≤ j) := by
  intro P a b c skip
  rw [RemainingTests.exact hi lo both a b c pos lead]
  cases j with
  | zero => simp [ready]
  | succ k =>
    cases k with
    | zero => simp [ready,no]
    | succ i => simp [ready,skip]

theorem sameStart (ne : x ≠ y) (hi : FirstOnly o life r) (lo : SecondOnly o life t)
    (both : timely o life q.first ∧ timely o life q.second)
    (a : R r) (b : R t) (c : R q) (closed : ¬ spare R o life) {m : Nat} (pos : 0 < m) (j : Nat) :
    let N := 2*m+3
    let lag := 3*m+5
    let s := play N lag o life 3 ⟨[],[]⟩ (preparation q r m)
    (within R N lag o life 3 s j ↔ m+1 ≤ j) ∧
    (limited (fun f => stable f s.book) R N lag o life 3 s j ↔ 2 ≤ j) ∧
    (∀ P : Round edge x y → Prop, P r → P t → P q → spare P o life →
      (within P N lag o life 3 s j ↔ 2 ≤ j)) ∧
    (budget edge o x y 3 s.book j ↔ 2 ≤ j) := by
  refine ⟨unbounded ne hi lo both a b c closed m j,?_⟩
  rw [generated ne hi both]
  have n : gap x y (stage x m 0).book = (2*m+5 : Nat) := by
    simp [gap,stage,Concern.Reaction.Window.amount ne,diff]
  have lead : (3:Int) ≤ gap x y (stage x m 0).book := by omega
  have no : ¬ easy x y 3 (stage x m 0).book (free (2*m+3) (3*m+5) (stage x m 0).busy) := by
    have u := (time ne closed m 0 (Nat.zero_le _) 1)
    rw [ready] at u
    exact fun yes => by have := u.mp yes; omega
  rw [StableSplit.minimum ne hi lo both a b c (by decide) lead,
    ProbeCount.exact hi lo (by decide : 0 < 3)]
  have num : count 3 (diff (read x y (stage x m 0).book)) = 2 := by
    unfold gap at n
    rw [n]
    simp [count]
    omega
  rw [num]
  exact ⟨by simp [no],withSkip hi lo both (by decide) lead no,Iff.rfl⟩

theorem noTime (hi : FirstOnly o life r) (lo : SecondOnly o life t)
    (both : timely o life q.first ∧ timely o life q.second)
    (a : R r) (b : R t) (c : R q) (closed : ¬ spare R o life) (pos : 0 < w)
    (lead : (w : Int) ≤ gap x y s.book) (wide : ¬ Narrow w (gap x y s.book))
    (short : (N : Int) < low x y w s.book) :
    ¬ EventualTest.eventually R N lag o life w s := by
  rw [EventualTest.uniform hi lo both a b c pos,RemainingTests.exact hi lo both a b c pos lead,
    strategy]
  rintro ⟨i,_,u⟩
  have e : low x y w s.book ≤ cut x y w s.book := by unfold low; split <;> omega
  simp only [finish,after,easy,free,wide,closed,false_or] at u
  omega

/-- Every fixed site budget admits a preparation for which no
stopping time suffices. No zero-capacity assumption. -/
theorem unreachable (ne : x ≠ y) (hi : FirstOnly o life r) (lo : SecondOnly o life t)
    (both : timely o life q.first ∧ timely o life q.second)
    (a : R r) (b : R t) (c : R q) (closed : ¬ spare R o life) (N lag : Nat) :
    let s := play N lag o life 3 ⟨[],[]⟩ (List.replicate (2*N+5) r)
    ¬ EventualTest.eventually R N lag o life 3 s ∧
    (∀ j, limited (fun f => stable f s.book) R N lag o life 3 s j ↔ 2 ≤ j) ∧
    (∀ j, ∀ P : Round edge x y → Prop, P r → P t → P q → spare P o life →
      (within P N lag o life 3 s j ↔ 2 ≤ j)) ∧
    (∀ j, budget edge o x y 3 s.book j ↔ 2 ≤ j) := by
  intro s
  have shape : read x y s.book = ⟨2*N+5,0⟩ := by
    unfold s
    rw [series ne hi (by decide)]
    exact Concern.Reaction.Window.amount ne _
  have lead : (3:Int) ≤ gap x y s.book := by simp only [gap,shape,diff]; omega
  have wide : ¬ Narrow 3 (gap x y s.book) := by simp [Narrow]
  have short : (N : Int) < low x y 3 s.book := by
    simp only [low,cut,level,gap,shape,diff]
    split <;> omega
  have no : ¬ easy x y 3 s.book (free N lag s.busy) := by
    have e : low x y 3 s.book ≤ cut x y 3 s.book := by unfold low; split <;> omega
    simp only [easy,wide,free,false_or]
    omega
  refine ⟨noTime hi lo both a b c closed (by decide) lead wide short,?_,
    fun _ => withSkip hi lo both (by decide) lead no,?_⟩
  · intro j
    rw [StableSplit.minimum ne hi lo both a b c (by decide) lead]
    simp [no]
  · intro j
    rw [ProbeCount.exact hi lo (by decide : 0 < 3),shape]
    simp [count,diff]
    split <;> omega

#print axioms withSkip
#print axioms sameStart
#print axioms noTime
#print axioms unreachable

end SamePreparation
