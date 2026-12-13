import SeedDelay
import SeedInfluence

/-! A matching lower bound for every N ≥ 3 in the forward-only model. -/
namespace Seed

theorem Session.beforeEnd {A O R : Type} {x : List A → O} {s p : List A}
    {c : Session A O R} (m : p ∈ c.asked x s) : p.length ≤ (c.run x s).1.length := by
  induction c generalizing s with
  | finish _ => cases m
  | probe w next ih =>
    rw [run]
    rcases memCons.mp m with rfl | later
    · obtain ⟨v,e⟩ := Session.extendsStart x (s ++ w) (next (x (s ++ w)))
      rw [e,len (s ++ w) v]
      exact Nat.le_add_right _ _
    · exact ih _ later

namespace Interval
open Counter Coupling

/-- One extra initial position before entering a bounded source. -/
def prepend (f : Signal) : Signal
  | [] => true
  | _ :: w => f w

theorem prependBound {k : Nat} {g : Signal} (cap : Cap (fromWord g [()]) (k+1)) :
    Cap g (k+2) := by
  let f := fromWord g [()]
  let names := basis unary k f
  let pool := [] :: names.map (() :: ·)
  let code : List Unit → List Unit
    | [] => []
    | _ :: x => () :: representative unary k f x
  have small : pool.length ≤ k+2 := by
    change (names.map (() :: ·)).length + 1 ≤ k+2
    rw [mapSize]
    exact Nat.succ_le_succ (sizeBound unary cap)
  apply Cap.larger _ small
  apply capBy g code
  · intro x
    cases x with
    | nil => exact .head _
    | cons _ x => exact .tail _ (memMap.mpr ⟨_,(represents unary cap x).1,rfl⟩)
  · intro x y e u
    cases x with
    | nil => cases y with
      | nil => rfl
      | cons _ _ => cases e
    | cons a x => cases y with
      | nil => cases e
      | cons b y =>
        cases a; cases b
        have key : representative unary k f x = representative unary k f y :=
          (List.cons.inj e).2
        have p := (represents unary cap x).2
        rw [key] at p
        exact (p.trans (represents unary cap y).2.symm) u

/-- Period k+1 from the start versus an initial interval of k+1
followed by intervals of k. The capacity allowance is k+2 for both. -/
theorem lateSwitch (k : Nat) (pos : 0 < k) :
    ∃ g : Signal, Cap g (k+2) ∧ g [] = true ∧ first (fromWord g [()]) k = true ∧
      ¬ Marked g ∧
      (∀ w, w.length < (k+1)+k → pulse 0 k w = g w) := by
  cases k with
  | zero => cases pos
  | succ m =>
    let g := prepend (pulse (m+1) m)
    have two : first (fromWord g [()]) (m+1) = true := firstPulse m (m+1)
    refine ⟨g,prependBound (g := g) (limited (r := m) (Nat.le_succ m)),rfl,two,?_,?_⟩
    · intro mark
      have eq := identify mark rfl two (() :: wait (m+1+(m+1)))
      exact late m _ (waitLength _) eq.symm
    · intro w b
      cases w with
      | nil => rfl
      | cons _ w =>
        rw [Nat.succ_add (m+1) (m+1)] at b
        exact early m w (Nat.lt_of_succ_lt_succ b)

/-- Even an adaptive check, allowed to skip arbitrary numbers of steps,
has to wait this long on the good periodic source. Its answers on the
entire past up to the second light are identical in the two worlds. -/
theorem necessary (k : Nat) (pos : 0 < k) (c : Session Unit Bool Bool)
    (decides : ∀ f : Signal, Cap f (k+2) → f [] = true →
      first (fromWord f [()]) k = true →
      ((c.run f (wait (k+1))).2 = true ↔ Marked f)) :
    k+1+k ≤ (c.run (pulse 0 k) (wait (k+1))).1.length := by
  obtain ⟨g,cap,on,gap,no,e⟩ := lateSwitch k pos
  have q : Pattern (pulse 0 k) k := fun _ => rfl
  have yes := (decides _ (q.cyclic.exact.1.larger (Nat.le_succ _)) q.next.1 q.next.2).mpr q.marked
  apply Nat.le_of_not_lt
  intro b
  have eq : c.run (pulse 0 k) (wait (k+1)) = c.run g (wait (k+1)) :=
    Session.replay (fun w m => e w (Nat.lt_of_le_of_lt (Session.beforeEnd m) b))
  rw [eq] at yes
  exact no ((decides _ cap on gap).mp yes)

private theorem finiteTail {n : Nat} {f : Signal} (quiet : ∀ w, n ≤ w.length → f w = true) :
    Cap f (n+1) := by
  induction n generalizing f with
  | zero =>
    apply capBy f (fun _ => ()) [()] (fun _ => .head _)
    intro x y _ u
    exact (quiet _ (Nat.zero_le _)).trans (quiet _ (Nat.zero_le _)).symm
  | succ n ih => exact prependBound (ih (f := fromWord f [()])
      (fun w b => quiet (() :: w) (Nat.succ_le_succ b)))

private theorem observeFirst {k : Nat} {p f : Signal}
    (same : ∀ w, w.length ≤ k → f w = p w) (h : first p k = true) : first f k = true := by
  induction k generalizing p f with
  | zero => exact (same [] (Nat.le_refl _)).trans h
  | succ k ih =>
    rw [first] at h ⊢
    rw [same [] (Nat.zero_le _)]
    cases e : p [] <;> rw [e] at h
    · exact ih (p := fromWord p [()]) (f := fromWord f [()])
        (fun w b => same (() :: w) (Nat.succ_le_succ b)) h
    · cases h

/-- Knowing only that the source is finite is too weak. On any proposed
finite examination of a periodic light one can keep the same first gap
and the entire transcript but lose the landmark property. -/
theorem withoutBound {R : Type} (k : Nat) (pos : 0 < k) (c : Session Unit Bool R) :
    ∃ g : Signal, FiniteBehaviour g ∧ g [] = true ∧ first (fromWord g [()]) k = true ∧
      ¬ Marked g ∧ c.run (pulse 0 k) [] = c.run g [] := by
  let t := (c.run (pulse 0 k) []).1.length
  let n := k+1+t
  let g : Signal := fun w => if w.length ≤ n then pulse 0 k w else true
  have before (w : List Unit) (b : w.length ≤ n) : g w = pulse 0 k w := if_pos b
  have past (w : List Unit) (b : n+1 ≤ w.length) : g w = true :=
    if_neg (Nat.not_le_of_lt b)
  have q : Pattern (pulse 0 k) k := fun _ => rfl
  have now : g [] = true := before [] (Nat.zero_le _)
  have early : k+1 ≤ n := Nat.le_add_right _ _
  have again : first (fromWord g [()]) k = true :=
    observeFirst (fun w b => before (() :: w) (Nat.le_trans (Nat.succ_le_succ b) early)) q.next.2
  refine ⟨g,⟨_,finiteTail past⟩,now,again,?_,?_⟩
  · intro mark
    let w := wait (n+1)
    have enough : n+1 ≤ w.length := by unfold w; rw [waitLength]; exact Nat.le_refl _
    have same := mark [] w now (past w enough) [()]
    have lit := past (w ++ [()]) (by rw [len]; exact Nat.le_trans enough (Nat.le_add_right _ _))
    have dark : g [()] = false := precedes (i := 0) again pos
    exact Bool.false_ne_true (dark.symm.trans (same.trans lit))
  · apply Session.replay
    intro w m
    exact (before w (Nat.le_trans (Session.beforeEnd m) (Nat.le_add_left t (k+1)))).symm

end Interval
end Seed
