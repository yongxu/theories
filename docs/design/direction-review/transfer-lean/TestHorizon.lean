import RemainingTests

/-!
# Every useful wait has a finite bound determined by the actual occupancy window
-/
set_option autoImplicit false
namespace TestHorizon

open Concern.Reaction Concern.Reaction.OldUse Concern.Reaction.Window
open FlightUse AssaySize ProbeCount ReadAssay MovingAssay
universe u
variable {S : Type u} [DecidableEq S] {edge : S → S → Prop}
  {o x y : S} {life w N lag j : Nat} {h : Memory S} {s : State S}
  {r t q : Round edge x y} {f g : Split x y} {R : Round edge x y → Prop}


open AssayScale SpareFlight RemainingTests

def after (s : State S) (i : Nat) : State S :=
  ⟨s.book, List.replicate i 1 ++ s.busy⟩

omit [DecidableEq S] in
theorem shift (s : State S) (i : Nat) :
    after s (i+1) = after (Occupied.delay s) i := by
  simp [after,Occupied.delay,List.replicate_succ' (n := i)]

def clear (x y : S) (N lag : Nat) (s : State S) (i : Nat) :=
  ∀ k, k < i → (read x y s.book).r < free N lag (after s k).busy

def finish (R : Round edge x y → Prop) (N lag : Nat) (o : S) (life w : Nat)
    (s : State S) (k : Nat) :=
  let p := free N lag s.busy
  (1 ≤ k ∧ easy x y w s.book p) ∨
    (2 ≤ k ∧ (spare R o life ∨ low x y w s.book ≤ (p : Int)))

theorem strategy (R : Round edge x y → Prop) (N lag : Nat) (o : S) (life w : Nat)
    (s : State S) (j : Nat) :
    ready R N lag o life w j s ↔ ∃ i, clear x y N lag s i ∧
      finish R N lag o life w (after s i) (j-i) := by
  induction j generalizing s with
  | zero => simp [ready,finish]
  | succ j ih =>
    have init : clear x y N lag s 0 := fun _ a => by omega
    have next (i : Nat) : clear x y N lag s (i+1) ↔
        (read x y s.book).r < free N lag s.busy ∧ clear x y N lag (Occupied.delay s) i := by
      constructor
      · intro all
        exact ⟨all 0 (by omega),fun k lt => by
          have u := all (k+1) (by omega)
          rw [shift] at u
          exact u⟩
      · rintro ⟨a,b⟩ (_|k) l
        · exact a
        · rw [shift]
          exact b k (by omega)
    cases j with
    | zero =>
      rw [ready]
      constructor
      · exact fun a => ⟨0,init,.inl ⟨Nat.le_refl _,a⟩⟩
      · rintro ⟨i,_,f⟩
        rcases f with ⟨le,g⟩|⟨le,_⟩
        · have : i = 0 := by omega
          subst i
          exact g
        · omega
    | succ k =>
      rw [ready]
      constructor
      · rintro (one|any|some|⟨u,later⟩)
        · exact ⟨0,init,.inl ⟨by omega,one⟩⟩
        · exact ⟨0,init,.inr ⟨by omega,.inl any⟩⟩
        · exact ⟨0,init,.inr ⟨by omega,.inr some⟩⟩
        · obtain ⟨i,b,f⟩ := (ih _).mp later
          exact ⟨i+1,(next i).mpr ⟨u,b⟩,by rw [shift,Nat.succ_sub_succ_eq_sub]; exact f⟩
      · rintro ⟨_|i,b,f⟩
        · rcases f with ⟨_,g⟩|⟨_,g|g⟩
          · exact .inl g
          · exact .inr (.inl g)
          · exact .inr (.inr (.inl g))
        · rw [shift,Nat.succ_sub_succ_eq_sub] at f
          obtain ⟨u,v⟩ := (next i).mp b
          exact .inr (.inr (.inr ⟨u,(ih _).mpr ⟨i,v,f⟩⟩))

omit [DecidableEq S] in
theorem settled (s : State S) (N lag i : Nat) (passed : lag ≤ i) :
    free N lag (after s i).busy = N - lag := by
  simp [after,free,load,List.take_append,List.take_replicate,List.sum_replicate_nat,
    Nat.min_eq_left passed,Nat.sub_eq_zero_of_le passed]

theorem enoughTime (R : Round edge x y → Prop) (N lag : Nat) (o : S) (life w : Nat)
    (s : State S) (j : Nat) :
    ready R N lag o life w j s ↔
      ready R N lag o life w (min j (lag+2)) s := by
  rw [strategy,strategy]
  constructor
  · rintro ⟨i,ok,f⟩
    refine ⟨min i lag,fun k h => ok k (by omega),?_⟩
    have eq : free N lag (after s (min i lag)).busy = free N lag (after s i).busy := by
      by_cases a : i ≤ lag
      · rw [Nat.min_eq_left a]
      · rw [Nat.min_eq_right (by omega : lag ≤ i),settled _ _ _ _ (by omega),
          settled _ _ _ _ (by omega)]
    unfold finish at *
    rw [eq]
    rcases f with ⟨m,g⟩|⟨m,g⟩
    · exact .inl ⟨by omega,g⟩
    · exact .inr ⟨by omega,g⟩
  · rintro ⟨i,ok,f⟩
    refine ⟨i,ok,?_⟩
    rcases f with ⟨m,g⟩|⟨m,g⟩
    · exact .inl ⟨by omega,g⟩
    · exact .inr ⟨by omega,g⟩

theorem finite (hi : FirstOnly o life r) (lo : SecondOnly o life t)
    (both : timely o life q.first ∧ timely o life q.second)
    (a : R r) (b : R t) (c : R q) (pos : 0 < w) (lead : (w : Int) ≤ gap x y s.book) :
    (∃ j, within R N lag o life w s j) ↔ within R N lag o life w s (lag+2) := by
  refine ⟨?_,fun e => ⟨_,e⟩⟩
  rintro ⟨j,e⟩
  rw [RemainingTests.exact hi lo both a b c pos lead,enoughTime,strategy] at e
  rw [RemainingTests.exact hi lo both a b c pos lead,strategy]
  obtain ⟨i,ok,f⟩ := e
  refine ⟨i,ok,?_⟩
  rcases f with ⟨m,g⟩|⟨m,g⟩
  · exact .inl ⟨by omega,g⟩
  · exact .inr ⟨by omega,g⟩

#print axioms shift
#print axioms strategy
#print axioms settled
#print axioms enoughTime
#print axioms finite

end TestHorizon
