import LocalChoice

/-!
# Actual prefixes of an ongoing sequence of choices

All physical alternatives are exposed. Exclusions are separately
specified evidence. Only the theorems which explicitly ask for Full
assume that *every* unchosen alternative was confirmed not best.
-/
set_option autoImplicit false
namespace Ongoing

open Intrinsic Intrinsic.System Possibility RouteRecord RouteOpportunity
open RouteExtension LastingReasons CommonOrigin FutureRegions

universe u
variable {S : Type u} {D : System S}

structure Sequence (D : System S) where
  atTime : Nat → S
  step : ∀ n, D.step (atTime n) (atTime (n+1))
  reject : Nat → S → Prop
  available : ∀ n x, reject n x → D.step (atTime n) x

variable (s : Sequence D)

def Full := ∀ n x, D.step (s.atTime n) x → x ≠ s.atTime (n+1) → s.reject n x

def move (n : Nat) : Move S :=
  ⟨s.atTime n,s.atTime (n+1),D.step (s.atTime n),s.reject n⟩

def log : Nat → List (Move S)
  | 0 => []
  | n+1 => move s n :: log n

theorem path (n : Nat) : Along D (s.atTime 0) (log s n) (s.atTime n) := by
  induction n with
  | zero => exact .start
  | succ n ih =>
    exact Along.next (c := move s n) ih ⟨s.step n,fun _ h => h,s.available n⟩

theorem visible (n : Nat) : Seen D (log s n) := by
  induction n with
  | zero => exact fun _ m => nomatch m
  | succ n ih =>
    intro c mem
    cases mem with
    | head => exact full (s.step n)
    | tail _ k => exact ih c k

def visit (n : Nat) : Visit D (s.atTime 0) := ⟨_,s.atTime n,path s n,visible s n⟩

theorem denied (n : Nat) (x : S) :
    excluded (log s n) x ↔ ∃ i, i < n ∧ s.reject i x := by
  induction n with
  | zero =>
    constructor
    · rintro ⟨_,_,m,_⟩
      cases m
    · rintro ⟨_,lt,_⟩
      exact (Nat.not_lt_zero _ lt).elim
  | succ n ih =>
    constructor
    · rintro ⟨y,c,m,e,h⟩
      cases m with
      | head => exact ⟨n,Nat.lt_succ_self _,h⟩
      | tail _ k =>
        obtain ⟨i,r,u⟩ := ih.mp ⟨y,c,k,e,h⟩
        exact ⟨i,Nat.lt_succ_of_lt r,u⟩
    · rintro ⟨i,r,u⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ r) with same | lt
      · subst i
        exact ⟨_,_,.head _,rfl,u⟩
      · obtain ⟨y,c,m,e,h⟩ := ih.mpr ⟨i,lt,u⟩
        exact ⟨y,c,.tail _ m,e,h⟩

theorem unionIff (x : S) : Union (visit s) x ↔ ∃ i, s.reject i x := by
  constructor
  · rintro ⟨n,m⟩
    obtain ⟨i,_,h⟩ := (denied s n x).mp m
    exact ⟨i,h⟩
  · exact fun ⟨i,h⟩ => ⟨i+1,(denied s _ _).mpr ⟨i,Nat.lt_succ_self _,h⟩⟩

theorem later {i j : Nat} (le : i ≤ j) : D.Reach (s.atTime i) (s.atTime j) := by
  induction le with
  | refl => exact .refl _
  | @step j _ ih => exact ih.tail (s.step j)

theorem follows {i j : Nat} (le : i ≤ j) : Follows (visit s i) (visit s j) := by
  refine ⟨later s le,?_⟩
  intro x m
  obtain ⟨n,lt,h⟩ := (denied s i x).mp m
  exact (denied s j x).mpr ⟨n,Nat.lt_of_lt_of_le lt le,h⟩

theorem directed : Directed (visit s) :=
  fun i j => ⟨max i j,follows s (Nat.le_max_left ..),follows s (Nat.le_max_right ..)⟩

theorem oneFamily : Together (visit s) ↔ ∀ n, Consistent D (log s n) :=
  prefixes (directed s)

/-- Every point reachable from time n either occurs later along
the recorded route or lies below an actual rejection. This implication
would be false if we silently interpreted a missing pick as a denial. -/
theorem alternatives (all : Full s) {n : Nat} {t : S} (r : D.Reach (s.atTime n) t) :
    (∃ i, n ≤ i ∧ s.atTime i = t) ∨ ∃ x, Union (visit s) x ∧ D.Reach x t := by
  induction r with
  | refl => exact .inl ⟨n,Nat.le_refl _,rfl⟩
  | @tail u t _ e ih =>
    rcases ih with ⟨i,le,rfl⟩ | ⟨x,m,r⟩
    · by_cases eq : t = s.atTime (i+1)
      · exact .inl ⟨_,Nat.le_succ_of_le le,eq.symm⟩
      · exact .inr ⟨t,(unionIff s _).mpr ⟨i,all i t e eq⟩,.refl _⟩
    · exact .inr ⟨x,m,r.tail e⟩

def QuietFrom (n : Nat) := ∀ i, n ≤ i → ∀ x, ¬ s.reject i x

theorem afterQuiet (all : Full s) {n : Nat} (h : QuietFrom s n) {t : S}
    (r : D.Reach (s.atTime n) t) : ∃ i, n ≤ i ∧ s.atTime i = t := by
  induction r with
  | refl => exact ⟨n,Nat.le_refl _,rfl⟩
  | @tail u t _ e ih =>
    obtain ⟨i,le,rfl⟩ := ih
    have eq : t = s.atTime (i+1) := Classical.byContradiction fun no =>
      h i le t (all i _ e no)
    exact ⟨_,Nat.le_succ_of_le le,eq.symm⟩

theorem converges (all : Full s) {n : Nat} (h : QuietFrom s n) : DirectedAt D (s.atTime n) := by
  intro x y rx ry
  obtain ⟨i,_,rfl⟩ := afterQuiet s all h rx
  obtain ⟨j,_,rfl⟩ := afterQuiet s all h ry
  exact ⟨s.atTime (max i j),later s (Nat.le_max_left ..),later s (Nat.le_max_right ..)⟩

/-- A point avoiding *all* exclusions must lie on the route, and
every later rejection would be reachable from it. -/
theorem escape (all : Full s) {t : S} (r : D.Reach (s.atTime 0) t)
    (sep : Apart D (Union (visit s)) t) :
    ∃ n, s.atTime n = t ∧ QuietFrom s n := by
  rcases alternatives s all r with ⟨n,_,rfl⟩ | ⟨x,m,xt⟩
  · exact ⟨n,rfl,fun i le x h => sep x ((unionIff s x).mpr ⟨i,h⟩)
      ⟨x,.refl _,(later s le).tail (s.available i x h)⟩⟩
  · exact (sep x m ⟨t,xt,.refl _⟩).elim

/-- One fixed persistent goal can explain every prefix iff a common
family can do so and the verified exclusions eventually stop.
Here we require that each unchosen successor was explicitly rejected. -/
theorem singleIff (all : Full s) :
    JointGoal (visit s) ↔ Together (visit s) ∧ ∃ n, QuietFrom s n := by
  constructor
  · intro one
    obtain ⟨t,r,sep⟩ := jointGoalIff.mp one 0
    obtain ⟨n,_,quiet⟩ := escape s all r sep
    obtain ⟨_,each⟩ := one
    exact ⟨⟨_,each⟩,n,quiet⟩
  · rintro ⟨fit,n,quiet⟩
    have dir := converges s all quiet
    have sep : Apart D (Union (visit s)) (s.atTime n) := by
      intro x m hit
      apply jointIff.mp fit n x m
      exact fun t r => cross dir hit ⟨t,.refl _,r⟩
    apply jointGoalIff.mpr
    intro i
    exact ⟨s.atTime (max i n),later s (Nat.le_max_left ..),
      apartLater sep (later s (Nat.le_max_right ..))⟩

theorem excludesChosen (fit : Together (visit s)) (n : Nat) :
    ¬ s.reject n (s.atTime (n+1)) :=
  fun h => jointIff.mp fit (n+1) _ ((unionIff s _).mpr ⟨n,h⟩)
    fun t r => ⟨t,r,.refl _⟩

/-- Eliminate the reported comparisons entirely from the extra
condition, retaining consistency as an explicit premise. -/
theorem noMoreForks (all : Full s) (fit : Together (visit s)) :
    JointGoal (visit s) ↔
      ∃ n, ∀ i, n ≤ i → ∀ x, D.step (s.atTime i) x → x = s.atTime (i+1) := by
  rw [singleIff s all]
  constructor
  · rintro ⟨_,n,h⟩
    exact ⟨n,fun i le x step => Classical.byContradiction fun ne => h i le x (all i x step ne)⟩
  · rintro ⟨n,one⟩
    refine ⟨fit,n,?_⟩
    intro i le x h
    have eq := one i le x (s.available i x h)
    exact excludesChosen s fit i (eq ▸ h)

#print axioms path
#print axioms visible
#print axioms denied
#print axioms unionIff
#print axioms later
#print axioms follows
#print axioms directed
#print axioms oneFamily
#print axioms alternatives
#print axioms afterQuiet
#print axioms converges
#print axioms escape
#print axioms singleIff
#print axioms excludesChosen
#print axioms noMoreForks

end Ongoing
