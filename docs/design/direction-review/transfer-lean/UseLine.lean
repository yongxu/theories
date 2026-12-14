import RenewalLaw

/-!
# What can a downstream operation demand?

A shared input, one arbitrary first activity, then repeated use. The
infinite diagram is well founded in the prerequisite direction. Its
feasibility requires simultaneous success, not a last instant.
-/
set_option autoImplicit false
namespace UseLine

open Intrinsic.Formation RenewalLaw

def move (first : Move) : Nat → Move
  | 0 => first
  | _+1 => .use

def line (first : Move) : Graph Nat where
  root := 0
  op
    | 0 => none
    | n+1 => some (some (move first n))
  src
    | 0, i => PEmpty.elim i
    | n+1, _ => n

theorem wf (a : Move) : WellFounded (line a).Earlier := by
  refine ⟨fun n => ?_⟩
  induction n with
  | zero => exact .intro 0 (by rintro _ ⟨i,_⟩; exact PEmpty.elim i)
  | succ n ih =>
    apply Acc.intro
    rintro _ ⟨i,rfl⟩
    exact ih

def state (a : Move) (s : State) : Nat → State
  | 0 => s
  | n+1 => next (move a n) (state a s n)

def Holds (a : Move) (s : State) (k : Nat) :=
  ∀ n, n < k → enabled (move a n) (state a s n)

theorem validAt (a : Move) (s : State) (k : Nat) :
    (∃ f, (line a).RunsOn (pin law s) (fun n => n ≤ k) f) ↔ Holds a s k := by
  constructor
  · rintro ⟨f,run⟩
    have agree : ∀ n, n ≤ k → f n = state a s n := by
      intro n
      induction n with
      | zero => exact fun le => run 0 le
      | succ n ih =>
        intro le
        have eq : f (n+1) = next (move a n) (f n) := (run (n+1) le).2
        rw [eq,ih (by omega),state]
    intro n lt
    rw [← agree n (by omega)]
    exact (run (n+1) lt).1
  · intro ready
    refine ⟨state a s,?_⟩
    rintro (_ | n) h
    · exact rfl
    · exact ⟨ready _ h,rfl⟩

theorem unbounded (a : Move) (s : State) :
    (line a).Feasible (pin law s) ↔ ∀ k, Holds a s k := by
  constructor
  · rintro ⟨f,run⟩ k
    exact (validAt _ _ _).mp ⟨f,fun n _ => run n⟩
  · intro good
    refine ⟨state a s,?_⟩
    rintro (_ | n)
    · exact rfl
    · exact ⟨good (n+1) n (Nat.lt_succ_self n),rfl⟩

theorem closedAt (a : Move) (k : Nat) :
    (line a).Closed (fun n => n ≤ k) := by
  rintro (_ | n) le i
  · exact PEmpty.elim i
  · exact Nat.le_of_succ_le le

def test (a : Move) (k : Nat) : FiniteExperiment ports :=
  let h := closedAt a k
  let root : {n // n ≤ k} := ⟨k,Nat.le_refl _⟩
  ⟨_,(line a).restrict h root,(line a).restrict_wf h root (wf a),
    covered_subtype ⟨List.range (k+1),fun _ m => List.mem_range.mpr (Nat.lt_succ_of_le m)⟩ root⟩

theorem runIff (a : Move) (s : State) (k : Nat) :
    (test a k).diag.Feasible (pin law s) ↔ Holds a s k := by
  unfold test
  exact ((line a).restrict_feasible_iff (closedAt a k) ⟨k,Nat.le_refl _⟩ _).trans
    (validAt a s k)

theorem afterFirst (a : Move) (s : State) (n : Nat) :
    state a s (n+1) = state .use (next a s) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change next .use (state a s (n+1)) = next (move .use n) (state .use (next a s) n)
    rw [ih]
    cases n <;> rfl

theorem first (a : Move) (s : State) (k : Nat) :
    Holds a s (k+1) ↔ enabled a s ∧ Holds .use (next a s) k := by
  have use (i : Nat) : move .use i = .use := by cases i <;> rfl
  constructor
  · intro h
    refine ⟨h 0 (Nat.zero_lt_succ _),fun i m => ?_⟩
    rw [use,← afterFirst]
    exact h (i+1) (Nat.succ_lt_succ m)
  · rintro ⟨ok,h⟩ (_ | i) m
    · exact ok
    · rw [afterFirst,move]
      have z := h i (Nat.lt_of_succ_lt_succ m)
      rw [use] at z
      exact z

theorem amount (s : State) (k : Nat) :
    Holds .use s k ↔ k ≤ s.1 ∨ (0 < s.1 ∧ 0 < s.2) := by
  induction k generalizing s with
  | zero => exact ⟨fun _ => .inl (Nat.zero_le _),fun _ _ m => (Nat.not_lt_zero _ m).elim⟩
  | succ k ih =>
    rw [first,ih]
    cases s
    simp [enabled,next]
    omega

theorem continues (s : State) :
    (line .use).Feasible (pin law s) ↔ 0 < s.1 ∧ 0 < s.2 := by
  rw [unbounded]
  exact ⟨fun h => ((amount s (s.1+1)).mp (h _)).resolve_left (by omega),
    fun h k => (amount s k).mpr (.inr h)⟩

theorem recovery (s : State) (k : Nat) :
    Holds .store s (k+1) ↔ k ≤ s.1+1 ∨ 0 < s.2 := by
  rw [first,amount]
  cases s
  simp [enabled,next]

/-- Enough finite tests to refute every false substitution.
There is no upper bound on k independent of s and t. -/
theorem twoKinds (s t : State) :
    ((∀ k, Holds .use s k → Holds .use t k) ∧
      (∀ k, Holds .store s k → Holds .store t k)) → Better s t := by
  rintro ⟨uses,stores⟩
  refine ⟨fun h => ?_,fun flow => ?_,fun zero => ?_⟩
  · have one := (amount t 1).mp (uses 1 ((amount s 1).mpr (.inl h)))
    omega
  · have h := (recovery t (t.1+2)).mp
      (stores _ ((recovery s (t.1+2)).mpr (.inr flow)))
    omega
  · have h := (amount t s.1).mp (uses _ ((amount s _).mpr (.inl (Nat.le_refl _))))
    omega

theorem exact (s t : State) : Relabels law s t ↔ Better s t := by
  refine ⟨fun sub => twoKinds s t ?_,relabel⟩
  have keep (a : Move) (k : Nat) (ok : Holds a s k) : Holds a t k :=
    (runIff a t k).mp ((relabels_iff _ _ _).mp sub _ _ (test a k).wf ((runIff a s k).mpr ok))
  exact ⟨keep .use,keep .store⟩

#print axioms wf
#print axioms validAt
#print axioms unbounded
#print axioms closedAt
#print axioms runIff
#print axioms afterFirst
#print axioms first
#print axioms amount
#print axioms continues
#print axioms recovery
#print axioms twoKinds
#print axioms exact

end UseLine
