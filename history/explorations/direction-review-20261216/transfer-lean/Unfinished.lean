import Fulfillment

/-!
# The same comparisons can support opposite claims about achievement

When the chosen and the explicitly rejected futures at each step
cannot meet, every rejection can be witnessed by a persistent fact
already true in the chosen successor. If rejections recur, a second
explanation uses only two ends, neither of which is ever attained.
The construction uses no enumeration of the states.
-/
set_option autoImplicit false
namespace Unfinished

open Intrinsic Intrinsic.System Possibility RouteRecord RouteOpportunity
open LastingReasons CommonOrigin Ongoing Fulfillment DisclosedEnds EvidenceClosure

universe u
variable {S : Type u} {D : System S} (s : Sequence D)

def Separated := ∀ i x, s.reject i x → ¬ D.Bounded x (s.atTime (i+1))

theorem separatedIff :
    Separated s ↔ ∀ n, Secure D (log s n) (s.atTime n) := by
  constructor
  · intro sep n
    apply (secureIff (path s n) (visible s n)).mpr
    intro x h
    obtain ⟨i,r,m⟩ := (denied s n x).mp h
    exact persists D x (later s r) (sep i x m)
  · intro all i x h
    exact (secureIff (path s _) (visible s _)).mp (all (i+1)) x
      ((denied s _ _).mpr ⟨i,Nat.lt_succ_self _,h⟩)

/-- A sufficient condition used for both explanations. All member
goals stay possible. Each actual exclusion has its own witness. -/
theorem reconstruct {f : (S → Prop) → Prop}
    (v : ∀ p, f p → Persistent D p)
    (live : ∀ p, f p → ∀ n, May D (s.atTime n) p)
    (miss : ∀ i x, s.reject i x → ∃ p, f p ∧ ¬ May D x p) :
    ExplainsAll s f := by
  intro n
  apply readIff.mpr
  refine ⟨v,fun p m _ => live p m n,?_⟩
  intro x ex keep
  obtain ⟨i,_,bad⟩ := (denied s n x).mp ex
  obtain ⟨p,m,no⟩ := miss i x bad
  exact no (keep p m (live p m n))

theorem everyTime (sep : Separated s) {i : Nat} {x : S} (h : s.reject i x) (n : Nat) :
    May D (s.atTime n) (Away D x) :=
  ⟨s.atTime (max n (i+1)),later s (Nat.le_max_left ..),
    persists D x (later s (Nat.le_max_right ..)) (sep i x h)⟩

theorem achieved (sep : Separated s) :
    ExplainsAll s (Reasons D (Union (visit s))) ∧
    ∀ p, Reasons D (Union (visit s)) p → ∃ n, p (s.atTime n) := by
  constructor
  · apply reconstruct
    · rintro _ ⟨x,_,rfl⟩
      exact persists D x
    · rintro _ ⟨x,m,rfl⟩
      obtain ⟨i,h⟩ := (unionIff s x).mp m
      exact everyTime s sep h
    · exact fun i x h => ⟨_,⟨x,(unionIff s x).mpr ⟨i,h⟩,rfl⟩,absent D x⟩
  · rintro _ ⟨x,m,rfl⟩
    obtain ⟨i,h⟩ := (unionIff s x).mp m
    exact ⟨i+1,sep i x h⟩

/-- The attainable goal "one of these declined branches was taken". -/
def Exit (c : Nat → Prop) (t : S) := ∃ i x, c i ∧ s.reject i x ∧ D.Reach x t

theorem exitStable (c : Nat → Prop) : Persistent D (Exit s c) :=
  fun _ _ r ⟨i,x,m,h,u⟩ => ⟨i,x,m,h,u.trans r⟩

theorem apartTimes (sep : Separated s) {i j : Nat} {x y : S}
    (hx : s.reject i x) (hy : s.reject j y) (lt : i < j) : ¬ D.Bounded x y := by
  rintro ⟨u,xu,yu⟩
  exact sep i x hx ⟨u,xu,((later s lt).tail (s.available j y hy)).trans yu⟩

theorem exitAt (sep : Separated s) {i : Nat} {x : S} (h : s.reject i x)
    (c : Nat → Prop) : May D x (Exit s c) ↔ c i := by
  constructor
  · rintro ⟨u,xu,j,y,m,k,yu⟩
    rcases Nat.lt_trichotomy i j with lt | eq | gt
    · exact (apartTimes s sep h k lt ⟨u,xu,yu⟩).elim
    · exact eq.symm ▸ m
    · exact (apartTimes s sep k h gt ⟨u,yu,xu⟩).elim
  · exact fun m => ⟨x,.refl _,i,x,m,h,.refl _⟩

theorem never (sep : Separated s) (c : Nat → Prop) (n : Nat) :
    ¬ Exit s c (s.atTime n) := by
  rintro ⟨i,x,_,h,r⟩
  exact sep i x h ⟨s.atTime (max n (i+1)),r.trans (later s (Nat.le_max_left ..)),
    later s (Nat.le_max_right ..)⟩

def Often (c : Nat → Prop) := ∀ n, ∃ i, n ≤ i ∧ c i ∧ ∃ x, s.reject i x

theorem possible {c : Nat → Prop} (frequent : Often s c) (n : Nat) :
    May D (s.atTime n) (Exit s c) := by
  obtain ⟨i,r,m,x,h⟩ := frequent n
  exact ⟨x,(later s r).tail (s.available i x h),i,x,m,h,.refl _⟩

/-- Select two disjoint cofinal sets of actual rejection times,
even if arbitrarily many moves in between carry no rejection. -/
theorem split (many : Repeated s) : ∃ c, Often s c ∧ Often s (fun i => ¬ c i) := by
  let next := fun n => Classical.choose (many n)
  have spec (n : Nat) : n ≤ next n ∧ ∃ x, s.reject (next n) x :=
    Classical.choose_spec (many n)
  let b := Nat.rec (motive := fun _ => Nat) (next 0) (fun _ v => next (v+1))
  have inc (n : Nat) : b n < b (n+1) := (spec (b n+1)).1
  have lt (i j : Nat) (h : i < j) : b i < b j := by
    induction h with
    | refl => exact inc i
    | @step k _ ih => exact Nat.lt_trans ih (inc k)
  have lower (i : Nat) : i ≤ b i := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ n ih => exact Nat.lt_of_le_of_lt ih (inc n)
  have hit (n : Nat) : ∃ x, s.reject (b n) x := by
    cases n with
    | zero => exact (spec 0).2
    | succ j => exact (spec (b j+1)).2
  refine ⟨(fun i => ∃ j, i = b (2*j)),?_,?_⟩
  · intro n
    exact ⟨_,Nat.le_trans (by omega : n ≤ 2*n) (lower _),⟨n,rfl⟩,hit _⟩
  · intro n
    refine ⟨_,Nat.le_trans (by omega : n ≤ 2*n+1) (lower (2*n+1)),?_,hit (2*n+1)⟩
    rintro ⟨j,eq⟩
    by_cases small : 2*j < 2*n+1
    · exact Nat.ne_of_lt (lt _ _ small) eq.symm
    · exact Nat.ne_of_lt (lt (2*n+1) (2*j) (by omega)) eq

/-- No approximation of the original behavior is involved. These
two predicates explain every recorded pick and every actual exclusion. -/
theorem two (sep : Separated s) (many : Repeated s) :
    ∃ c, Often s c ∧ Often s (fun i => ¬ c i) ∧
      let p := Exit s c
      let q := Exit s (fun i => ¬ c i)
      p ≠ q ∧ ExplainsAll s (fun r => r = p ∨ r = q) ∧
      ∀ n, May D (s.atTime n) p ∧ May D (s.atTime n) q ∧
        ¬ p (s.atTime n) ∧ ¬ q (s.atTime n) := by
  obtain ⟨c,first,second⟩ := split s many
  let other := fun n => ¬ c n
  refine ⟨c,first,second,?_,?_,fun n => ⟨possible s first n,possible s second n,
    never s sep c n,never s sep other n⟩⟩
  · intro eq
    obtain ⟨i,_,m,x,h⟩ := first 0
    have got := (exitAt s sep h c).mpr m
    rw [eq] at got
    exact (exitAt s sep h other).mp got m
  · apply reconstruct
    · rintro p (rfl | rfl)
      all_goals exact exitStable s _
    · rintro p (rfl | rfl)
      · exact possible s first
      · exact possible s second
    · intro i x h
      by_cases hit : c i
      · exact ⟨_,.inr rfl,fun yes => (exitAt s sep h other).mp yes hit⟩
      · exact ⟨_,.inl rfl,fun yes => hit ((exitAt s sep h c).mp yes)⟩

/-- The accomplishing family really needs infinitely many different
predicates. This uses the finite-family postponement theorem. -/
theorem infinite (sep : Separated s) (many : Repeated s) :
    ¬ FinitePred (Reasons D (Union (visit s))) := by
  intro finite
  obtain ⟨fit,all⟩ := achieved s sep
  obtain ⟨p,m,_,none⟩ := postponed s many fit finite
  obtain ⟨n,h⟩ := all p m
  exact none n h

/-- Even individually secure prefixes, each explained by one goal,
can fail to share one goal. -/
theorem strict (all : Full s) (sep : Separated s) (many : Repeated s) :
    (∀ n, Single D (log s n)) ∧ ¬ JointGoal (visit s) := by
  refine ⟨?_,fun h => (repeatedIff s).mp many ((Ongoing.singleIff s all).mp h).2⟩
  intro n
  exact (LastingReasons.singleIff (path s n) (visible s n)).mpr
    ⟨_,.refl _,(secureIff (path s n) (visible s n)).mp ((separatedIff s).mp sep n)⟩

#print axioms separatedIff
#print axioms reconstruct
#print axioms everyTime
#print axioms achieved
#print axioms exitStable
#print axioms apartTimes
#print axioms exitAt
#print axioms never
#print axioms possible
#print axioms split
#print axioms two
#print axioms infinite
#print axioms strict

end Unfinished
