import FaultBranches
import OneLeft
import FaultRush

/-!
# Exact survival on each pair of histories

In the five unprotected rules, one staggered order can exhaust
the reserve. Here we retain all later widths rather than bounding
how long a drought can be. Improving just one landing can injure
the other machine permanently.
-/
namespace ReturnFuel.Rebuild.Fault

open Relay (Stage)

def Stagger (x y : Stream) (n : Nat) :=
  x (n+2) = false ∧ y (n+2) = true ∧ y (n+4) = false

variable {j : Int} {b : Bool} {x y : Stream} {n : Nat}

private theorem after (g : Gate) (i : Nat) (l : n+4 ≤ i) :
    missOnce g n i = g := funext fun _ => if_neg (by omega)

theorem entersLast (h : extra j) (bad : ¬ hardened j b)
    (draw : Double (missOnce (gate j b) n) x y n) (order : Stagger x y n) :
    history (missOnce (gate j b) n) x y (n+6) = ⟨remnant false,.launch,.ready⟩ := by
  obtain ⟨a,c,d⟩ := order
  have ref := paidBeforeLoss h bad
  have goal := ref.2.2.2.2.2.2
  change (((story (gate j b) 4).go (gate j b) true false).go (gate j b) true true) = _ at goal
  rw [ref.1] at goal
  rw [history,history,after _ _ (by omega),after _ _ (by omega),
    enters (calibrated h b) draw,a,c,d]
  exact goal

theorem exceptStagger (h : extra j) (bad : ¬ hardened j b)
    (draw : Double (missOnce (gate j b) n) x y n) (other : ¬ Stagger x y n)
    (hx : Lasting x) (hy : Lasting y) : Works (missOnce (gate j b) n) x y := by
  have d : b = false := Bool.eq_false_iff.mpr (fun e => bad (.inr e))
  subst b
  have tested := weakTest h (fun e => bad (.inl e))
  let s := missOnce (gate j false) n
  have tail : ∀ i, n+4 ≤ i → s i = gate j false := after _
  have e := enters (calibrated h _) draw
  cases a : x (n+2) with
  | true =>
    have p : test (gate j false) 5 (history s x y (n+4)) = true := by
      unfold s
      rw [e,a]; exact tested.1 _
    obtain ⟨_,_,_,q⟩ := checkedEast 5 tail p
    exact eastWorks q hx hy
  | false =>
    cases c : y (n+2) with
    | false => exact (unavoidable (calibrated h _) draw a c).2.2.2 hx hy
    | true =>
      have pass : y (n+4) = true := by
        cases d : y (n+4)
        · exact False.elim (other ⟨a,c,d⟩)
        · rfl
      have p : test (gate j false) 4 (history s x y (n+5)) = true := by
        rw [history,tail _ (by omega)]
        unfold s
        rw [e,a,c,pass]
        exact tested.2 _
      obtain ⟨_,_,_,q⟩ := checkedEast 4 (fun i l => tail i (by omega)) p
      exact eastWorks q hx hy

theorem exactHistory (h : extra j) (draw : Double (missOnce (gate j b) n) x y n)
    (hx : Lasting x) (hy : Lasting y) :
    Works (missOnce (gate j b) n) x y ↔
      (¬ hardened j b → Stagger x y n → AllLong x (n+6) ∧ OneRetry y (n+7)) := by
  constructor
  · intro win weak order
    have p := entersLast h weak draw order
    exact ⟨(leftIff p).mp win.1,(rightIff p).mp win.2⟩
  intro pay
  by_cases ok : hardened j b
  · exact survives h ok x y hx hy n draw
  by_cases order : Stagger x y n
  · have p := entersLast h ok draw order
    exact ⟨(leftIff p).mpr (pay ok order).1,(rightIff p).mpr (pay ok order).2⟩
  · exact exceptStagger h ok draw order hx hy

theorem threeNecessary (h : extra j) (draw : Double (missOnce (gate j b) n) x y n)
    (hx : Lasting x) (hy : Lasting y) (fail : ¬ Works (missOnce (gate j b) n) x y) :
    Stagger x y n ∧ ∃ k, n+6 ≤ k ∧ (x k = false ∨ y k = false) := by
  have weak : ¬ hardened j b := fun ok => fail (survives h ok x y hx hy n draw)
  have order : Stagger x y n := by
    apply Classical.byContradiction
    exact fun other => fail (exceptStagger h weak draw other hx hy)
  refine ⟨order,?_⟩
  rcases firstOrNone x (n+6) with a|⟨i,l,_⟩
  · rcases firstOrNone y (n+7) with c|⟨i,l,_⟩
    · exact False.elim (fail ((exactHistory h draw hx hy).mpr fun _ _ => ⟨a,.inl c⟩))
    · exact ⟨n+7+2*i,by omega,.inr l⟩
  · exact ⟨_,Nat.le_add_right _ (2*i),.inl l⟩

def worseB : Stream := fun i => if i = 2 then false else shortB i

theorem reversal (h : extra j) (weak : ¬ hardened j b) :
    let sw := missOnce (gate j b) 0
    (∀ i, (shortA i = false ∨ shortB i = false) ↔ i = 2 ∨ i = 4 ∨ i = 6) ∧
    (worseB 2 = false ∧ shortB 2 = true ∧ ∀ i, i ≠ 2 → worseB i = shortB i) ∧
    Works sw shortA worseB ∧
    (∀ i, 8 ≤ i → (history sw shortA shortB i).a = .rest) ∧
    Kept (fun i => (history sw shortA shortB i).b) := by
  intro sw
  have draw : Double sw shortA worseB 0 := ⟨rfl,rfl⟩
  have long : Lasting worseB := ⟨5,fun i l => by
    rw [worseB,if_neg (by omega)]
    exact decide_eq_true (by omega)⟩
  have start := (paidBeforeLoss h weak).2.2.2.2.2.2
  refine ⟨?_,⟨rfl,rfl,fun i l => if_neg l⟩,
    (unavoidable (calibrated h b) draw rfl rfl).2.2.2 lengths.1 long,
    (shut h weak).2,(rightIff start).mpr (.inl fun i => decide_eq_true (by omega))⟩
  intro i
  simp only [shortA,shortB,decide_eq_false_iff_not]
  omega

#print axioms entersLast
#print axioms exceptStagger
#print axioms exactHistory
#print axioms threeNecessary
#print axioms reversal

end ReturnFuel.Rebuild.Fault
