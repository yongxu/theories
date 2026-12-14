import FeedbackBudget

/-!
# The final sign when every earlier answer may be read in full
-/
set_option autoImplicit false
namespace LastRead

open Concern.Reaction Concern.Reaction.OldUse Concern.Reaction.Window
open FlightUse AssaySize MovingAssay
open ReadAssay (sign signs)
universe u
variable {S : Type u} [DecidableEq S] {edge : S → S → Prop}
  {o x y : S} {life w N lag j b : Nat} {h : Memory S} {s : State S}
  {r t q : Round edge x y} {f g : Split x y} {R : Round edge x y → Prop}

open AssayScale ThinReply AssayMarks SpareFlight RemainingTests LocalRivals

/-- Keep the full replies through round j-1 and every sign. If a
strategy has finished before round j there is no loss at all. -/
def through (j : Nat) : Comparison S := fun u v =>
  u.take (j-1) = v.take (j-1) ∧ u.map Prod.fst = v.map Prod.fst

def possible (R : Round edge x y → Prop) (N lag : Nat) (o : S) (life w : Nat)
    (s : State S) (j : Nat) :=
  ∃ T : Test R j, ∀ f g : Split x y,
    through j (log N lag o life w f T s) (log N lag o life w g T s) →
      AgreesOn edge o w s.book f g

def readyBefore (R : Round edge x y → Prop) (N lag : Nat) (o : S) (life w : Nat) :
    Nat → State S → Prop
  | 0,_ => False
  | 1,s => Narrow w (gap x y s.book)
  | j+2,s =>
    let k := free N lag s.busy
    easy x y w s.book k ∨ spare R o life ∨ low x y w s.book ≤ (k : Int) ∨
      ((read x y s.book).r < k ∧ readyBefore R N lag o life w (j+1) (Occupied.delay s))

omit [DecidableEq S] in
theorem common (e : Reply S) (u v : List (Reply S)) (h : through (j+1) u v) :
    through (j+2) (e::u) (e::v) := by
  exact ⟨congrArg (List.cons e) h.1,congrArg (List.cons e.1) h.2⟩

/-- Sites affect the update but not the sign. So the last sign
admits the same collision as a full read in a zero-site comparison. -/
theorem last (pos : 0 < w) (lead : (w : Int) ≤ gap x y s.book)
    (hard : ¬ Narrow w (gap x y s.book)) (T : Test R 1) :
    collide (through 1) N lag o life w s T := by
  cases T with
  | stop => exact ⟨_,_,bottom pos lead hard,rfl,rfl⟩
  | ask v k =>
    have z : ¬ easy x y w s.book (free 0 lag s.busy) := by
      simp only [easy,free,Nat.zero_sub,hard,false_or,cut,level]
      omega
    obtain ⟨a,b,p,e⟩ := BlindTrial.collision (o := o) (life := life) pos lead z v.1.val v.2
    have same : (shot N lag o life w s (rival x y s.book a) v.1.val v.2).1 =
        (shot N lag o life w s (rival x y s.book b) v.1.val v.2).1 := by
      have m := congrArg Prod.fst e
      exact m
    have done (f : Split x y) (t : Test R 0) (u : State S) :
        log N lag o life w f t u = [] := by cases t; rfl
    exact ⟨a,b,p,rfl,by simp only [log,done,List.map_cons,same]⟩

theorem cannot (pos : 0 < w) (lead : (w : Int) ≤ gap x y s.book)
    (no : ¬ readyBefore R N lag o life w (j+1) s) (T : Test R (j+1)) :
    collide (through (j+1)) N lag o life w s T := by
  induction j generalizing s with
  | zero => exact last pos lead no T
  | succ j ih =>
    rw [readyBefore] at no
    exact before pos lead (fun x => no (.inl x))
      (Int.lt_of_not_ge (fun m => no (.inr (.inr (.inl m)))))
      (fun x => no (.inr (.inl x))) (fun _ => ⟨rfl,rfl⟩) common
      (fun good k => ih (s := Occupied.delay s) lead
        (fun yes => no (.inr (.inr (.inr ⟨good,yes⟩)))) k)

theorem necessary (hi : FirstOnly o life r) (lo : SecondOnly o life t)
    (pos : 0 < w) (lead : (w : Int) ≤ gap x y s.book)
    (yes : possible R N lag o life w s j) :
    readyBefore R N lag o life w j s := by
  obtain ⟨T,ok⟩ := yes
  cases j with
  | zero =>
    have clash := (noQuery hi lo pos s.book).mp fun f g => ok f g (by cases T; exact ⟨rfl,rfl⟩)
    unfold gap at lead
    omega
  | succ j =>
    apply Classical.byContradiction
    intro no
    obtain ⟨_,_,p,e⟩ := cannot pos lead no T
    exact different hi lo pos lead p (ok _ _ e)

#print axioms common
#print axioms last
#print axioms cannot
#print axioms necessary

end LastRead
