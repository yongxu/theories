import ThreeDates
import BranchSupply

/- A test with *any* hidden state and *any* other items. The first two
    actual menus contain x but not y. We query three actual counterfactual
    plans. There is no assumption about all the remaining paths. -/
set_option autoImplicit false
namespace OrbitAudit.Stock.Dates.Timing
open Inquiry

variable {W X : Type} [DecidableEq X] {t : Test W X} {s : W} {x y : X}

abbrev target (x y : X) : Plan X := [none,some x,some y]
abbrev bothEarly (x y : X) : Plan X := [some x,some y,none]
abbrev moved (x y : X) : Plan X := [some x,none,some y]
abbrev skipped (y : X) : Plan X := [none,none,some y]

structure Observation (t : Test W X) (s : W) (x y : X) : Prop where
  actual : legal t s [] (target x y)
  firstX : x ∈ t.offer s
  firstNotY : y ∉ t.offer s
  secondNotY : y ∉ t.offer (t.advance s none)

abbrev can (t : Test W X) (s : W) := legal t s []

theorem alternatives (h : Observation t s x y) {q : Plan X}
    (len : q.length = 3) (ok : can t s q) (inside : drawsFrom q (target x y)) :
    q = target x y ∨ q = [none,none,none] ∨ q = [some x,none,none] ∨
    q = [none,some x,none] ∨ q = bothEarly x y ∨ q = moved x y ∨
    q = skipped y ∨ q = [none,none,some x] := by
  match q with
  | [a,b,c] =>
    have cases' (z : Option X) (hz : z ∈ [a,b,c]) : z = none ∨ z = some x ∨ z = some y := by
      cases z with
      | none => exact Or.inl rfl
      | some z =>
        have := inside z hz
        simp [target] at this
        simp [this]
    have ha := cases' a (by simp)
    have hb := cases' b (by simp)
    have hc := cases' c (by simp)
    have first : a ≠ some y := fun e =>
      h.firstNotY (List.mem_filter.mp ((legal_cons.mp ok).1 _ e)).1
    have second : a = none → b ≠ some y := by
      rintro rfl e
      exact h.secondNotY (List.mem_filter.mp ((legal_cons.mp (legal_cons.mp ok).2).1 _ e)).1
    have fresh := lawful ok
    unfold target bothEarly moved skipped
    grind [clean]
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at len

private theorem smaller (h : Observation t s x y) :
    can t s [none,none,none] ∧ can t s [some x,none,none] ∧
    can t s [none,some x,none] := by
  obtain ⟨w,rest⟩ := legal_cons.mp h.actual
  refine ⟨idle _ _ _ 3,legal_cons.mpr ⟨?_,idle _ _ _ 2⟩,
    legal_cons.mpr ⟨w,legal_cons.mpr ⟨(legal_cons.mp rest).1,idle _ _ _ 1⟩⟩⟩
  intro z e
  obtain rfl := Option.some.inj e
  exact List.mem_filter.mpr ⟨h.firstX,by simp⟩

variable {d : Nat → Nat}

def question (t : Test W X) (s : W) (x y : X) (d : Nat → Nat) :=
  boundary (d 3) (d 2) (d 1)
    (can t s (bothEarly x y)) (can t s (moved x y)) (can t s (skipped y))

private theorem necessary (h : Observation t s x y) (u : Option X → Nat)
    (top : wins d u t s (target x y)) :
    ahead (d 3) (d 2) (d 1)
      (can t s (bothEarly x y)) (can t s (moved x y)) (can t s (skipped y))
      (can t s [none,none,some x]) (u none) (u (some x)) (u (some y)) := by
  obtain ⟨a,b,c⟩ := smaller h
  have better {q} (ok : can t s q) (len : q.length = 3) (diff : q ≠ target x y) :=
    top q len ok diff
  dsimp only [ahead]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [total,Nat.add_zero,Nat.add_assoc] using better a rfl (by simp [target])
  · simpa only [total,Nat.add_zero,Nat.add_assoc] using better b rfl (by simp [target])
  · simpa only [total,Nat.add_zero,Nat.add_assoc] using better c rfl (by simp [target])
  all_goals
    intro e
    simpa only [total,Nat.add_zero,Nat.add_assoc] using better e rfl (by intro eq; cases eq)

def award (x : X) (w a b : Nat) : Option X → Nat
  | none => w
  | some z => if z = x then a else b

theorem insideWins (h : Observation t s x y) {w a b : Nat}
    (bounds : ahead (d 3) (d 2) (d 1)
      (can t s (bothEarly x y)) (can t s (moved x y)) (can t s (skipped y))
      (can t s [none,none,some x]) w a b)
    (q : Plan X) (len : q.length = (target x y).length) (ok : can t s q)
    (diff : q ≠ target x y) (inside : drawsFrom q (target x y)) :
    total d (award x w a b) q < total d (award x w a b) (target x y) := by
  have ne : y ≠ x := fun eq => h.firstNotY (eq.symm ▸ h.firstX)
  obtain ⟨n1,n2,n3,n4,n5,n6,n7⟩ := bounds
  rcases alternatives h len ok inside with e | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · contradiction
  · simpa [total,award,ne,Nat.add_assoc,target] using n1
  · simpa [total,award,ne,Nat.add_assoc,target] using n2
  · simpa [total,award,ne,Nat.add_assoc,target] using n3
  · simpa [total,award,ne,Nat.add_assoc,target,bothEarly] using n4 ok
  · simpa [total,award,ne,Nat.add_assoc,target,moved] using n5 ok
  · simpa [total,award,ne,Nat.add_assoc,target,skipped] using n6 ok
  · simpa [total,award,ne,Nat.add_assoc,target] using n7 ok

theorem exact (early : earlierBetter d) (h : Observation t s x y) :
    (∃ u, wins d u t s (target x y)) ↔ question t s x y d := by
  constructor
  · rintro ⟨u,top⟩
    exact restriction (early 2) (early 1) (necessary h u top)
  · intro ok
    have pos : 0 < d 1 := Nat.lt_of_le_of_lt (Nat.zero_le _) (early 0)
    obtain ⟨w,a,b,bounds⟩ := (threeDates (L := can t s [none,none,some x])
      (early 2) (early 1) pos).mpr ok
    have bound (i : Option X) : award x w a b i ≤ w+a+b := by
      cases i <;> simp only [award]
      · omega
      split <;> omega
    exact restrictToTaken early bound _ (can t s) (insideWins h bounds)

#print axioms alternatives
#print axioms exact
end OrbitAudit.Stock.Dates.Timing
