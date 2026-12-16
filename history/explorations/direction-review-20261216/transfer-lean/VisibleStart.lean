import PlanAssay

/-!
# Which initial observations suffice to select the exact same script?
-/
set_option autoImplicit false
namespace VisibleStart

open Concern.Reaction Concern.Reaction.OldUse Concern.Reaction.Window
open FlightUse AssaySize MovingAssay
open ReadAssay (sign signs)
universe u
variable {S : Type u} [DecidableEq S] {edge : S → S → Prop}
  {o x y : S} {life w N lag j b : Nat} {h : Memory S} {s : State S}
  {r t q : Round edge x y} {f g : Split x y} {R : Round edge x y → Prop}

open AssayScale ThinReply ShortScript PlanAssay TestHorizon

variable {t₀ : State S}

/-- Only the two trace counts and the projected free space through
the expiry of old holds. These are public preparation data. -/
def matchesStart (x y : S) (N lag : Nat) (s t : State S) :=
  read x y s.book = read x y t.book ∧ ∀ i, i ≤ lag →
    free N lag (after s i).busy = free N lag (after t i).busy

theorem sufficient (eq : read x y s.book = read x y t₀.book)
    (same : s.busy.take lag = t₀.busy.take lag) : matchesStart x y N lag s t₀ := by
  refine ⟨eq,fun i _ => ?_⟩
  have u := congrArg (List.take (lag-i)) same
  simp only [List.take_take,Nat.min_eq_left (Nat.sub_le lag i)] at u
  simp only [free,load,after,List.take_append,List.length_replicate,u]

theorem reverse (h : matchesStart x y N lag s t₀) : matchesStart y x N lag s t₀ := by
  refine ⟨?_,h.2⟩
  exact (reroute () x y s.book).trans
    ((congrArg swap h.1).trans (reroute () x y t₀.book).symm)

theorem delay (h : matchesStart x y N lag s t₀) :
    matchesStart x y N lag (Occupied.delay s) (Occupied.delay t₀) := by
  refine ⟨h.1,fun i _ => ?_⟩
  rw [← shift,← shift]
  by_cases le : i+1 ≤ lag
  · exact h.2 _ le
  · rw [settled _ _ _ _ (by omega),settled _ _ _ _ (by omega)]

theorem now (h : matchesStart x y N lag s t₀) : free N lag s.busy = free N lag t₀.busy :=
  h.2 0 (Nat.zero_le _)

theorem available (h : matchesStart x y N lag s t₀) (w : Nat) (miss : Bool) (j : Nat) :
    TrialBudget.possible x y N lag w miss j s = TrialBudget.possible x y N lag w miss j t₀ := by
  induction j generalizing s t₀ with
  | zero => rfl
  | succ j ih =>
    cases j with
    | zero => simp only [TrialBudget.possible,TrialBudget.direct,cut,level,gap,h.1,now h] <;> congr <;> apply Subsingleton.elim
    | succ k =>
      simp only [TrialBudget.possible,TrialBudget.direct,low,cut,level,gap,h.1,now h,ih (delay h)] <;> congr <;> apply Subsingleton.elim

theorem computed (h : matchesStart x y N lag s t₀) (o : S) (life w : Nat)
    (qs : List (Round edge x y)) :
    TrialBudget.compute N lag o life w s qs = TrialBudget.compute N lag o life w t₀ qs := by
  have e : TrialBudget.check x y N lag w (TrialBudget.canSkip o life qs) s =
      TrialBudget.check x y N lag w (TrialBudget.canSkip o life qs) t₀ := by
    funext k
    simp only [TrialBudget.check,gap,h.1,available h,available (reverse h)] <;> congr <;> apply Subsingleton.elim
  rw [TrialBudget.compute,TrialBudget.compute,TrialBudget.cost,TrialBudget.cost,e]

theorem script (h : matchesStart x y N lag s t₀) (p : Menu R) (o : S) (w j : Nat) :
    ShortScript.build p N lag o w j s = ShortScript.build p N lag o w j t₀ := by
  induction j generalizing s t₀ with
  | zero => rfl
  | succ j ih =>
    cases j with
    | zero => simp only [ShortScript.build,quick,cut,level,gap,h.1,now h] <;> congr <;> apply Subsingleton.elim
    | succ k =>
      simp only [ShortScript.build,quick,TrialBudget.direct,cut,level,gap,h.1,now h,ih (delay h)] <;> congr <;> apply Subsingleton.elim

theorem samePlan (h : matchesStart x y N lag s t₀) (o : S) (life w : Nat)
    (qs : List (Round edge x y)) :
    prepare N lag o life w s qs = prepare N lag o life w t₀ qs := by
  simp only [prepare,computed h,FeedbackBudget.reader,gap,h.1,script h,script (reverse h)] <;> congr <;> apply Subsingleton.elim

#print axioms sufficient
#print axioms reverse
#print axioms delay
#print axioms now
#print axioms available
#print axioms computed
#print axioms script
#print axioms samePlan

end VisibleStart
