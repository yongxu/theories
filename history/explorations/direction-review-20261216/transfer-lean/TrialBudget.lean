import FlipRecord

/-!
# Executable schedule feasibility for either orientation and any initial load
-/
set_option autoImplicit false
namespace TrialBudget

open Concern.Reaction Concern.Reaction.OldUse Concern.Reaction.Window
open FlightUse AssaySize ProbeCount ReadAssay MovingAssay
universe u
variable {S : Type u} [DecidableEq S] {edge : S → S → Prop}
  {o x y : S} {life w N lag j : Nat} {h : Memory S} {s : State S}
  {r t q : Round edge x y} {f g : Split x y} {R : Round edge x y → Prop}


open AssayScale SpareFlight RemainingTests TestHorizon FlipRecord

def direct (x y : S) (N lag w : Nat) (s : State S) :=
  let v := (free N lag s.busy : Int)
  let z := cut x y w s.book
  decide (w = 1 ∨ w = 2 ∧ gap x y s.book % 2 = 0 ∨ v = z ∨ v = z+w)

def possible (x y : S) (N lag w : Nat) (miss : Bool) : Nat → State S → Bool
  | 0,_ => false
  | 1,s => direct x y N lag w s
  | k+2,s =>
    let p := free N lag s.busy
    direct x y N lag w s || miss || decide (low x y w s.book ≤ (p : Int)) ||
      (decide ((read x y s.book).r < p) &&
        possible x y N lag w miss (k+1) (Occupied.delay s))

def check (x y : S) (N lag w : Nat) (miss : Bool) (s : State S) (k : Nat) :=
  let n := gap x y s.book
  if n.natAbs < w then true
  else if 0 ≤ n then possible x y N lag w miss (min k (lag+2)) s
  else possible y x N lag w miss (min k (lag+2)) s

theorem valid {miss : Bool} (allows : miss = true ↔ spare R o life)
    (N lag w : Nat) (s : State S) (j : Nat) :
    possible x y N lag w miss j s = true ↔ ready R N lag o life w j s := by
  induction j generalizing s with
  | zero => simp [possible,ready]
  | succ j ih =>
    cases j with
    | zero => simp [possible,direct,ready,easy,Narrow,or_assoc]
    | succ i =>
      simp only [possible,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,allows,ih,
        ready,direct,easy,Narrow,or_assoc]

omit [DecidableEq S] in
theorem mirrorSpare : spare (rev R) o life ↔ spare R o life := by
  constructor
  · rintro ⟨a,p,d⟩
    exact ⟨flipRound a,p,fun h => d (Or.symm h)⟩
  · rintro ⟨a,p,d⟩
    exact ⟨flipRound a,p,fun h => d (Or.symm h)⟩

theorem directIff (hi : FirstOnly o life r) (lo : SecondOnly o life t)
    (both : timely o life q.first ∧ timely o life q.second)
    (a : R r) (b : R t) (c : R q) (pos : 0 < w) (lead : (w : Int) ≤ gap x y s.book)
    {miss : Bool} (allows : miss = true ↔ spare R o life) :
    possible x y N lag w miss (min j (lag+2)) s = true ↔ within R N lag o life w s j := by
  rw [valid allows,← enoughTime,RemainingTests.exact hi lo both a b c pos lead]

theorem verified (hi : FirstOnly o life r) (lo : SecondOnly o life t)
    (both : timely o life q.first ∧ timely o life q.second)
    (a : R r) (b : R t) (c : R q) (pos : 0 < w)
    {miss : Bool} (allows : miss = true ↔ spare R o life) :
    check x y N lag w miss s j = true ↔ within R N lag o life w s j := by
  unfold check
  dsimp only
  split
  · rename_i small
    exact ⟨fun _ => ⟨.stop,fun f g _ => (noQuery hi lo pos s.book).mpr small f g⟩,fun _ => rfl⟩
  · split
    · exact directIff hi lo both a b c pos (by omega) allows
    · rw [symmetry hi lo]
      have lead : (w : Int) ≤ gap y x s.book := by
        rw [gap,flip_read]
        unfold gap at *
        omega
      exact directIff (r := flipRound t) (t := flipRound r) (q := flipRound q)
        lo hi ⟨both.2,both.1⟩ b a c pos lead (allows.trans mirrorSpare.symm)

def least (p : Nat → Bool) : Nat → Option Nat
  | 0 => if p 0 then some 0 else none
  | n+1 => match least p n with
    | some j => some j
    | none => if p (n+1) then some (n+1) else none

theorem range (p : Nat → Bool) (m : Nat) :
    (least p m = none ↔ ∀ j, j ≤ m → ¬ p j = true) ∧
    ∀ k, least p m = some k ↔ k ≤ m ∧ p k = true ∧ ∀ i, i < k → ¬ p i = true := by
  induction m with
  | zero =>
    by_cases z : p 0 = true
    · simp [least,z]
      intro k
      cases k <;> simp [z]
    · simp [least,z]
  | succ m ih =>
    rw [least]
    cases h : least p m with
    | none =>
      have no := ih.1.mp h
      dsimp only
      split
      · rename_i yes
        refine ⟨⟨fun v => by contradiction,fun a => (a _ (Nat.le_refl _) yes).elim⟩,?_⟩
        intro k
        constructor
        · rintro e
          cases e
          exact ⟨Nat.le_refl _,yes,fun i l => no i (by omega)⟩
        · rintro ⟨le,ok,_⟩
          by_cases low : k ≤ m
          · exact (no k low ok).elim
          · rw [show k = m+1 by omega]
      · rename_i neg
        have bad (k : Nat) (l : k ≤ m+1) : ¬ p k = true := by
          by_cases less : k ≤ m
          · exact no k less
          · rwa [show k = m+1 by omega]
        exact ⟨⟨fun _ => bad,fun _ => rfl⟩,fun k =>
          ⟨fun v => by contradiction,fun a => (bad k a.1 a.2.1).elim⟩⟩
    | some n =>
      obtain ⟨le,yes,none⟩ := (ih.2 n).mp h
      refine ⟨⟨fun u => by contradiction,fun b => (b n (by omega) yes).elim⟩,?_⟩
      intro k
      constructor
      · intro e
        cases e
        exact ⟨by omega,yes,none⟩
      · rintro ⟨_,ok,no⟩
        by_cases early : k < n
        · exact (none _ early ok).elim
        by_cases late : n < k
        · exact (no _ late yes).elim
        rw [show k = n by omega]

def cost (x y : S) (N lag w : Nat) (miss : Bool) (s : State S) :=
  least (check x y N lag w miss s) (lag+2)

theorem result (hi : FirstOnly o life r) (lo : SecondOnly o life t)
    (both : timely o life q.first ∧ timely o life q.second)
    (a : R r) (b : R t) (c : R q) (pos : 0 < w)
    {miss : Bool} (allows : miss = true ↔ spare R o life) :
    (cost x y N lag w miss s = none ↔ ¬ ∃ j, within R N lag o life w s j) ∧
    ∀ k, cost x y N lag w miss s = some k ↔ within R N lag o life w s k ∧
      ∀ i, i < k → ¬ within R N lag o life w s i := by
  have law := range (check x y N lag w miss s) (lag+2)
  simp only [verified hi lo both a b c pos allows] at law
  have trim (j : Nat) :
      within R N lag o life w s j → within R N lag o life w s (min j (lag+2)) := by
    simp only [← verified hi lo both a b c pos allows,check,Nat.min_assoc,Nat.min_self,
      imp_self]
  refine ⟨law.1.trans ⟨fun no e => ?_,fun no i _ v => no ⟨i,v⟩⟩,?_⟩
  · obtain ⟨i,v⟩ := e
    exact no _ (Nat.min_le_right _ _) (trim i v)
  · intro k
    refine (law.2 k).trans ⟨And.right,fun e => ⟨?_,e⟩⟩
    apply Nat.le_of_not_lt
    intro late
    exact e.2 _ (Nat.lt_of_le_of_lt (Nat.min_le_right _ _) late) (trim k e.1)

def canSkip (o : S) (life : Nat) (qs : List (Round edge x y)) :=
  qs.any fun t => !(decide (timely o life t.first) || decide (timely o life t.second))

theorem listed (o : S) (life : Nat) (qs : List (Round edge x y)) :
    canSkip o life qs = true ↔ spare (· ∈ qs) o life := by
  simp [canSkip,List.any_eq_true,spare,AssayMarks.touch,not_or]

def compute (N lag : Nat) (o : S) (life w : Nat) (s : State S) (qs : List (Round edge x y)) :=
  cost x y N lag w (canSkip o life qs) s

theorem minimum (hi : FirstOnly o life r) (lo : SecondOnly o life t)
    (both : timely o life q.first ∧ timely o life q.second)
    {qs : List (Round edge x y)} (a : r ∈ qs) (b : t ∈ qs) (c : q ∈ qs) (pos : 0 < w) :
    (compute N lag o life w s qs = none ↔ ¬ ∃ j, within (· ∈ qs) N lag o life w s j) ∧
    ∀ k, compute N lag o life w s qs = some k ↔ within (· ∈ qs) N lag o life w s k ∧
      ∀ i, i < k → ¬ within (· ∈ qs) N lag o life w s i :=
  result hi lo both a b c pos (listed o life qs)

#print axioms valid
#print axioms mirrorSpare
#print axioms directIff
#print axioms verified
#print axioms range
#print axioms result
#print axioms listed
#print axioms minimum

end TrialBudget
