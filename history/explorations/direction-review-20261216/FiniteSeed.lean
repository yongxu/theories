import ThresholdDescent
import TripleGrowth
import Mathlib.Data.Int.Interval

/-!
# Exhaustion from a finite seed on the whole integer line

A three-site interval propagates. Without one, every pair of successive
updates stays inside the old hull. The finite descent argument can thus
be applied without putting a boundary condition on the dynamics.
-/

namespace FiniteSeed

open Dao.Core.LocalRegeneration TripleGrowth

def Triple (s : State) : Prop := ∃ a, Solid s a (a+2)
def EmptyLine (s : State) : Prop := ∀ i, s i = false

private theorem three {s : State} (i : Int)
    (h : s i = true) (j : s (i+1) = true) (k : s (i+2) = true) : Triple s := by
  refine ⟨i, ?_⟩
  intro x a b
  have : x = i ∨ x = i+1 ∨ x = i+2 := by omega
  rcases this with rfl | rfl | rfl <;> assumption

private theorem atLeft (a b c d : Bool)
    (h : fire (fire false false false false) (fire false false false a)
      (fire false false b c) (fire false a c d) = true) :
    (a = true ∧ b = true ∧ c = true) ∨ (b = true ∧ c = true ∧ d = true) := by
  revert h
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem atRight (a b c d : Bool)
    (h : fire (fire a b d false) (fire b c false false)
      (fire d false false false) (fire false false false false) = true) :
    (a = true ∧ b = true ∧ c = true) ∨ (b = true ∧ c = true ∧ d = true) := by
  revert h
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- No assumption that either end of the proposed enclosing interval is active. -/
theorem twoStep {s : State} {l r : Int} (h : Supported s l r) (quiet : ¬ Triple s) :
    Supported (step (step s)) l r := by
  have dark (j : Int) (u : j < l ∨ r < j) : s j = false := by
    cases eq : s j
    · rfl
    · have := h j eq
      omega
  intro i hi
  unfold step at hi
  rw [show i-2-2=i-4 by omega, show i-2-1=i-3 by omega,
      show i-2+1=i-1 by omega, show i-2+2=i by omega,
      show i-1-2=i-3 by omega, show i-1-1=i-2 by omega,
      show i-1+1=i by omega, show i-1+2=i+1 by omega,
      show i+1-2=i-1 by omega, show i+1-1=i by omega,
      show i+1+1=i+2 by omega, show i+1+2=i+3 by omega,
      show i+2-2=i by omega, show i+2-1=i+1 by omega,
      show i+2+1=i+3 by omega, show i+2+2=i+4 by omega] at hi
  constructor
  · by_contra miss
    rw [dark (i-4) (by omega), dark (i-3) (by omega), dark (i-2) (by omega),
        dark (i-1) (by omega), dark i (by omega)] at hi
    apply quiet
    rcases atLeft _ _ _ _ hi with ⟨a,b,c⟩ | ⟨b,c,d⟩
    · exact three (i+1) a (by rwa [show i+1+1=i+2 by omega]) (by rwa [show i+1+2=i+3 by omega])
    · exact three (i+2) b (by rwa [show i+2+1=i+3 by omega]) (by rwa [show i+2+2=i+4 by omega])
  · by_contra miss
    rw [dark (i+4) (by omega), dark (i+3) (by omega), dark (i+2) (by omega),
        dark (i+1) (by omega), dark i (by omega)] at hi
    apply quiet
    rcases atRight _ _ _ _ hi with ⟨a,b,c⟩ | ⟨b,c,d⟩
    · exact three (i-4) a (by rwa [show i-4+1=i-3 by omega]) (by rwa [show i-4+2=i-2 by omega])
    · exact three (i-3) b (by rwa [show i-3+1=i-2 by omega]) (by rwa [show i-3+2=i-1 by omega])

theorem confined {s : State} {l r : Int} (h : Supported s l r)
    (t : Nat) (quiet : ∀ k, k < t → ¬ Triple (evolve s k)) :
    Supported (evolve s t) (l-1) (r+1) := by
  have even (n : Nat) (hn : 2*n ≤ t) : Supported (evolve s (2*n)) l r := by
    induction n with
    | zero => exact h
    | succ n ih =>
      rw [show 2*(n+1) = 2*n+2 by omega]
      exact twoStep (ih (by omega)) (quiet _ (by omega))
  rcases (show t = 2*(t/2) ∨ t = 2*(t/2)+1 by omega) with e | e
  · intro i hi
    have b := even (t/2) (by omega) i (by rwa [← e])
    omega
  · have b := stepSupported _ _ _ (even (t/2) (by omega))
    rw [e]
    exact b

theorem evolveAdd (s : State) (t n : Nat) :
    evolve s (t+n) = evolve (evolve s t) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg step ih

def limit (l r : Int) : Nat := 8 * (r - l + 3).toNat + 2

/-- By this time either an expanding interval has nucleated or
a literal equality two ticks apart has occurred. -/
theorem deadline {s : State} {l r : Int} (h : Supported s l r) :
    (∃ t ≤ limit l r, Triple (evolve s t)) ∨
    (∃ t, t+2 ≤ limit l r ∧ Same (evolve s (t+2)) (evolve s t)) := by
  by_cases boom : ∃ t ≤ limit l r, Triple (evolve s t)
  · exact .inl boom
  right
  let w := Finset.Icc (l-1) (r+1)
  have len : limit l r = 8 * w.card + 2 := by
    unfold limit w
    rw [Int.card_Icc, show r+1+1-(l-1) = r-l+3 by omega]
  have bound (t : Nat) (ht : t ≤ 8 * w.card + 2) (i : Int) (hi : evolve s t i = true) :
      i ∈ w :=
    Finset.mem_Icc.mpr (confined h t (fun k hk tr => boom ⟨k, by omega, tr⟩) i hi)
  obtain ⟨t, le, rep⟩ := ThresholdDescent.boundedRepeat s w bound
  exact ⟨t, by omega, rep⟩

/-- A period observed on the entire line persists at the same lag. -/
theorem repeats {s : State} {t : Nat} (h : Same (evolve s (t+2)) (evolve s t))
    (n : Nat) (hn : t ≤ n) : Same (evolve s (n+2)) (evolve s n) := by
  induction n, hn using Nat.le_induction with
  | base => exact h
  | succ n _ ih => exact ih.step

private theorem emptyLater {s : State} {t : Nat} (h : EmptyLine (evolve s t))
    (n : Nat) (hn : t ≤ n) : EmptyLine (evolve s n) := by
  induction n, hn using Nat.le_induction with
  | base => exact h
  | succ n _ ih =>
    intro i
    change step _ i = false
    unfold step
    rw [ih, ih, ih, ih]
    rfl

private theorem fixedIsEmpty {s : State} {l r : Int} (h : Supported s l r)
    (quiet : ¬ Triple s) (fixed : Same (step s) s) : EmptyLine s := by
  by_contra nonempty
  let w := (Finset.Icc l r).filter (fun i => s i = true)
  have mem (i : Int) : i ∈ w ↔ s i = true :=
    ⟨fun hi => (Finset.mem_filter.mp hi).2, fun hi =>
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (h i hi),hi⟩⟩
  obtain ⟨x, hx⟩ := not_forall.mp nonempty
  have someLit : w.Nonempty := ⟨x, (mem x).mpr (by cases e : s x <;> simp_all)⟩
  let m := w.min' someLit
  have below (i : Int) (le : i < m) : s i = false := by
    cases e : s i with
    | false => rfl
    | true => exact False.elim (le.not_ge (Finset.min'_le w _ ((mem _).mpr e)))
  have on := (mem m).mp (w.min'_mem someLit)
  have yes := (fixed m).trans on
  unfold step at yes
  rw [below (m-2) (by omega), below (m-1) (by omega)] at yes
  have pair : ∀ a b, fire false false a b = true → a = true ∧ b = true := by decide
  exact quiet (three m on (pair _ _ yes).1 (pair _ _ yes).2)

def Expands (s : State) := ∃ t, Triple (evolve s t)
def Dies (s : State) := ∃ t, EmptyLine (evolve s t)
def Alternates (s : State) :=
  ∃ t, ∀ n ≥ t, Same (evolve s (n+2)) (evolve s n) ∧
    ¬ Same (evolve s (n+1)) (evolve s n)

/-- A finite seed cannot enter a two-tick orbit and grow an interval,
in either temporal order. -/
theorem repeatExcludes {s : State} {l r : Int} (h : Supported s l r)
    {t : Nat} (rep : Same (evolve s (t+2)) (evolve s t)) : ¬ Expands s := by
  have trapped (n : Nat) :
      Supported (evolve s n) (l-((t : Int)+1)) (r+((t : Int)+1)) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n ≤ t+1
      · intro i hi
        have e := supportGrowsAtMost _ _ _ h n i hi
        omega
      · intro i hi
        apply ih (n-2) (by omega) i
        have eq := repeats rep (n-2) (by omega) i
        rw [show n-2+2 = n by omega] at eq
        exact eq.symm.trans hi
  rintro ⟨m, a, tr⟩
  let k := (a - l + (t : Int) + 2).toNat
  have on : evolve s (m+k) (a-k) = true := by
    rw [evolveAdd]
    exact grows _ _ tr k _ (by omega) (by omega)
  have := trapped (m+k) _ on
  unfold k at this
  omega

private theorem notFixedLater {s : State} {t : Nat}
    (rep : Same (evolve s (t+2)) (evolve s t))
    (ne : ¬ Same (evolve s (t+1)) (evolve s t)) (n : Nat) (hn : t ≤ n) :
    ¬ Same (evolve s (n+1)) (evolve s n) := by
  induction n, hn using Nat.le_induction with
  | base => exact ne
  | succ n le ih => exact fun eq => ih (eq.symm.trans (repeats rep n le))

/-- The outcomes can be distinguished on a bounded prefix. Here 'expand'
means a triple has appeared, without any claim of a fully solid line at
that date. -/
theorem classify {s : State} {l r : Int} (h : Supported s l r) :
    (∃ t ≤ limit l r, EmptyLine (evolve s t)) ∨
    (∃ t, t+2 ≤ limit l r ∧ Same (evolve s (t+2)) (evolve s t) ∧
      ¬ Same (evolve s (t+1)) (evolve s t)) ∨
    (∃ t ≤ limit l r, Triple (evolve s t)) := by
  rcases deadline h with boom | ⟨t, le, rep⟩
  · exact .inr (.inr boom)
  by_cases fixed : Same (evolve s (t+1)) (evolve s t)
  · exact .inl ⟨t, by omega, fixedIsEmpty (supportGrowsAtMost _ _ _ h t)
      (fun tr => repeatExcludes h rep ⟨t, tr⟩) fixed⟩
  · exact .inr (.inl ⟨t,le,rep,fixed⟩)

/-- Exactly one of eventual darkness, genuine period two, unbounded growth. -/
theorem trichotomy {s : State} {l r : Int} (h : Supported s l r) :
    (Dies s ∨ Alternates s ∨ Expands s) ∧
    ¬ (Dies s ∧ Alternates s) ∧ ¬ (Dies s ∧ Expands s) ∧ ¬ (Alternates s ∧ Expands s) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases classify h with ⟨t,_,dead⟩ | ⟨t,_,rep,ne⟩ | ⟨t,_,tr⟩
    · exact .inl ⟨t,dead⟩
    · exact .inr (.inl ⟨t, fun n hn => ⟨repeats rep n hn,notFixedLater rep ne n hn⟩⟩)
    · exact .inr (.inr ⟨t,tr⟩)
  · rintro ⟨⟨m,d⟩,⟨t,p⟩⟩
    apply (p (m+t) (by omega)).2
    intro j
    rw [emptyLater d (m+t+1) (by omega),emptyLater d (m+t) (by omega)]
  · rintro ⟨⟨m,d⟩,boom⟩
    exact repeatExcludes h (t := m) (fun i =>
      (emptyLater d (m+2) (by omega) i).trans (d i).symm) boom
  · rintro ⟨⟨t,p⟩,boom⟩
    exact repeatExcludes h (p t (Nat.le_refl _)).1 boom

#print axioms twoStep
#print axioms confined
#print axioms deadline
#print axioms classify
#print axioms trichotomy

/-- In the growing branch even the two outer fringes eventually lose
all their holes. The time here is absolute time on the original orbit. -/
theorem solidTail {s : State} {l r : Int} (h : Supported s l r) (boom : Expands s) :
    ∃ L R : Int, ∃ T : Nat, ∀ t, T ≤ t → ∀ i : Int,
      evolve s t i = true ↔ L - (t : Int) ≤ i ∧ i ≤ R + (t : Int) := by
  obtain ⟨m,a,hit⟩ := boom
  obtain ⟨lo,hi,T,after⟩ :=
    eventuallyExact _ _ _ a (supportGrowsAtMost s l r h m) hit
  refine ⟨lo+m,hi-m,m+T,?_⟩
  intro t ht i
  have eq := evolveAdd s m (t-m)
  rw [show m+(t-m)=t by omega] at eq
  rw [eq,after _ (by omega)]
  omega

#print axioms solidTail

end FiniteSeed
