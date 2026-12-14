import TestHorizon

/-!
# Unbounded optimal budgets, reached by the original live process from an empty book
-/
set_option autoImplicit false
namespace LongPreparation

open Concern.Reaction Concern.Reaction.OldUse Concern.Reaction.Window
open FlightUse AssaySize ProbeCount ReadAssay MovingAssay
universe u
variable {S : Type u} [DecidableEq S] {edge : S → S → Prop}
  {o x y : S} {life w N lag j : Nat} {h : Memory S} {s : State S}
  {r t q : Round edge x y} {f g : Split x y} {R : Round edge x y → Prop}


open AssayScale SpareFlight RemainingTests TestHorizon

theorem pairs (both : timely o life q.first ∧ timely o life q.second) (lag m : Nat)
    (space : 2*m+w ≤ N) :
    play N lag o life w ⟨[],[]⟩ (List.replicate m q) =
      ⟨[],List.replicate m 2⟩ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [play_repeat,ih (by omega)]
    have ok : w+2 ≤ free N lag (List.replicate m 2) := by
      simp only [free,load,List.take_replicate,List.sum_replicate_nat]
      omega
    have p : contest w o q [] true = ⟨w+2,w+2⟩ := by
      simp [contest,assay,quiet,route,pass,mix,zero,supply,both.1.1,both.2.1,
        show read x y [] = ⟨0,0⟩ from rfl]
      omega
    simp [tick,p,demand,Nat.min_eq_right ok,post,frame,hold,save,capture,
      unbound,both.1,both.2,leftOver,List.replicate_succ]

/-- The preparation also works when earlier encounters are still
occupying every site. Only one side can leave a trace on this route. -/
theorem series (ne : x ≠ y) (hi : FirstOnly o life r) (pos : 0 < w)
    (N lag : Nat) (busy : List Nat) (j : Nat) :
    play N lag o life w ⟨[],busy⟩ (List.replicate j r) =
      ⟨stock x j,List.replicate j 0 ++ busy⟩ := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [play_repeat,ih]
    have p : contest w o r (stock x j) true = ⟨j+w+2,2⟩ := by
      simp [contest,assay,quiet,route,pass,zero,mix,supply,hi.1.1,hi.2,Concern.Reaction.Window.amount ne]
      omega
    have gain (k : Nat) : 0 < j+w+2-min k (demand ⟨j+w+2,2⟩) := by simp only [demand]; omega
    have miss : ¬ timely o life r.second := fun t => hi.2 t.1
    have here : stock x (j+1) = ((),x)::stock x j := List.replicate_succ
    simp only [tick,p,post,capture,leftOver,save,hi.1,miss,gain,and_self,if_true,
      and_false,if_false,frame,hold,unbound,here,List.replicate_succ,List.cons_append]
    simp [Nat.ne_of_gt (gain _)]

def stage (x : S) (m i : Nat) : State S :=
  ⟨stock x (2*m+5), List.replicate i 1 ++ (List.replicate (2*m+5) 0 ++ List.replicate m 2)⟩

def preparation (q r : Round edge x y) (m : Nat) :=
  List.replicate m q ++ List.replicate (2*m+5) r

theorem generated (ne : x ≠ y) (hi : FirstOnly o life r)
    (both : timely o life q.first ∧ timely o life q.second) (m : Nat) :
    play (2*m+3) (3*m+5) o life 3 ⟨[],[]⟩ (preparation q r m) = stage x m 0 := by
  rw [preparation,play_append,pairs both _ _ (Nat.le_refl _),series ne hi (by decide)]
  rfl

omit [DecidableEq S] in
theorem freeAt (x : S) (m i : Nat) (before : i ≤ m) :
    free (2*m+3) (3*m+5) (stage x m i).busy = i+3 := by
  simp only [stage,free,load,List.take_append,List.length_replicate,
    List.take_replicate,List.sum_append,List.sum_replicate_nat]
  omega

theorem time (ne : x ≠ y) (closed : ¬ spare R o life)
    (m i : Nat) (before : i ≤ m) (j : Nat) :
    ready R (2*m+3) (3*m+5) o life 3 j (stage x m i) ↔ m+1 ≤ i+j := by
  induction j generalizing i with
  | zero => rw [ready,false_iff]; omega
  | succ j ih =>
    have a : gap x y (stage x m i).book = (2*m+5 : Nat) := by
      simp [gap,stage,Concern.Reaction.Window.amount ne,diff]
    have b : level x y 3 (stage x m i).book = (m : Int)+1 := by rw [level,a]; omega
    have c : (read x y (stage x m i).book).r = 0 := by simp [stage,Concern.Reaction.Window.amount ne]
    have d : cut x y 3 (stage x m i).book = (m : Int) + 3 := by rw [cut,b,c]; omega
    have l : low x y 3 (stage x m i).book = (m : Int) + 3 := by
      rw [low,d,if_neg (by omega)]
    have e : easy x y 3 (stage x m i).book (i+3) ↔ i = m := by
      unfold easy Narrow
      rw [d]
      omega
    cases j with
    | zero => rw [ready,freeAt _ _ _ before,e]; omega
    | succ k =>
      rw [ready]
      rw [freeAt _ _ _ before,e,l,c]
      by_cases z : i = m
      · exact ⟨fun _ => by omega,fun _ => .inl z⟩
      have eq : Occupied.delay (stage x m i) = stage x m (i+1) := by
        simp [Occupied.delay,stage,List.replicate_succ]
      rw [eq,ih _ (by omega)]
      simp only [closed,false_or]
      omega

/-- Reproducible for every m. No new form of intervention is assumed.
All constraints on the state at test time are discharged by play. -/
theorem unbounded (ne : x ≠ y) (hi : FirstOnly o life r) (lo : SecondOnly o life t)
    (both : timely o life q.first ∧ timely o life q.second)
    (a : R r) (b : R t) (c : R q) (closed : ¬ spare R o life) (m j : Nat) :
    within R (2*m+3) (3*m+5) o life 3
      (play (2*m+3) (3*m+5) o life 3 ⟨[],[]⟩ (preparation q r m)) j ↔ m+1 ≤ j := by
  have lead : (3 : Int) ≤ gap x y (stage x m 0).book := by
    simp only [gap,stage,Concern.Reaction.Window.amount ne,diff]
    omega
  rw [generated ne hi both,RemainingTests.exact hi lo both a b c (by decide) lead,
    time ne closed _ _ (Nat.zero_le _),Nat.zero_add]

#print axioms pairs
#print axioms series
#print axioms generated
#print axioms freeAt
#print axioms time
#print axioms unbounded

end LongPreparation
