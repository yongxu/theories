import Decision

/-! Generate guarantees from the possible outcomes of contingent plans.
There is no argument for a preference, criterion, target set or reward
in Front. Sets are closed forward only because the questions studied
here are persistent. -/
set_option autoImplicit false

namespace Change
open Dao.Core.Unfolding Dao.Core.Composition
universe u v
variable {S A : Type u} (P : Process S A)

/-- A plan may stop now, or make a legal move and branch on its outcome.
Record the union of the future cones of its leaves. -/
def Front : Nat → S → (S → Prop) → Prop
  | 0, s, X => X = Reach P s
  | n+1, s, X => X = Reach P s ∨ ∃ a, Enabled P s a ∧ ∃ F : S → S → Prop,
      (∀ t, P.step s a t → Front n t (F t)) ∧
      X = fun z => ∃ t, P.step s a t ∧ F t z

variable {P} {n : Nat} {s : S} {X p : S → Prop}
theorem frontStable (h : Front P n s X) : Invariant P X := by
  have cone (s : S) : Invariant P (Reach P s) :=
    fun _ _ _ e path => path.trans (.ofStep e)
  induction n generalizing s X with
  | zero => exact (show X = Reach P s from h).symm ▸ cone s
  | succ n ih =>
    rw [Front] at h
    rcases h with rfl | ⟨a,_,F,live,rfl⟩
    · exact cone s
    · rintro x b y e ⟨t,st,hx⟩
      exact ⟨t,st,ih (live t st) x b y e hx⟩

theorem stopHere (P : Process S A) (n : Nat) (s : S) :
    Front P n s (Reach P s) := by
  cases n with
  | zero => rfl
  | succ n => exact Or.inl rfl

/-- Same tests, obtained from plans without specifying a test in advance. -/
theorem frontIff (hp : Invariant P p) :
    Win P p n s ↔ ∃ X, Front P n s X ∧ ∀ z, X z → p z := by
  induction n generalizing s with
  | zero =>
    constructor
    · exact fun h => ⟨_,rfl,fun _ path => hp.reach path h⟩
    · rintro ⟨X,h,incl⟩
      change X = Reach P s at h
      exact incl s (h.symm ▸ Reach.refl _ _)
  | succ n ih =>
    rw [next]
    constructor
    · rintro (h | ⟨a,on,w⟩)
      · exact ⟨_,stopHere _ _ _,fun _ path => hp.reach path h⟩
      have pick (t : S) : ∃ X, P.step s a t → Front P n t X ∧ ∀ z, X z → p z := by
        by_cases e : P.step s a t
        · obtain ⟨X,h⟩ := (ih (s := t)).mp (w t e)
          exact ⟨X, fun _ => h⟩
        · exact ⟨p, fun h => (e h).elim⟩
      obtain ⟨F,cert⟩ := Classical.axiomOfChoice pick
      refine ⟨_,Or.inr ⟨a,on,F,fun t e => (cert t e).1,rfl⟩,?_⟩
      rintro z ⟨t,e,h⟩
      exact (cert t e).2 z h
    · rintro ⟨X,h,incl⟩
      rw [Front] at h
      rcases h with rfl | ⟨a,on,F,live,rfl⟩
      · exact Or.inl (incl s (.refl _ _))
      · exact Or.inr ⟨a,on,fun t e => (ih (s := t)).mpr
          ⟨F t,live t e, fun z hz => incl z ⟨t,e,hz⟩⟩⟩

theorem attainable (h : Front P n s X) : Win P X n s :=
  (frontIff (frontStable h)).mpr ⟨X,h,fun _ hz => hz⟩

variable (P n s)
def RefinesPairs :=
  ∀ X Y, Front P n s X → Front P n s Y →
    ∃ Z, Front P n s Z ∧ ∀ t, Z t → X t ∧ Y t

/-- Only structure on one side, all persistent questions on the other. -/
theorem pairsIff : RefinesPairs P n s ↔
    ∀ p q, Invariant P p → Invariant P q → Win P p n s → Win P q n s →
      Win P (fun z => p z ∧ q z) n s := by
  constructor
  · intro pairs p q hp hq wp wq
    obtain ⟨X,x,xi⟩ := (frontIff hp).mp wp
    obtain ⟨Y,y,yi⟩ := (frontIff hq).mp wq
    obtain ⟨Z,z,zi⟩ := pairs X Y x y
    have inv : Invariant P (fun z => p z ∧ q z) :=
      fun i a j e h => ⟨hp i a j e h.1,hq i a j e h.2⟩
    exact (frontIff inv).mpr ⟨Z,z,fun t h => ⟨xi t (zi t h).1,yi t (zi t h).2⟩⟩
  · intro pair X Y x y
    have inv : Invariant P (fun z => X z ∧ Y z) :=
      fun i a j e h => ⟨frontStable x i a j e h.1,frontStable y i a j e h.2⟩
    exact (frontIff inv).mp (pair X Y (frontStable x) (frontStable y)
      (attainable x) (attainable y))

theorem finiteTogether (pairs : RefinesPairs P n s)
    {I : Type v} (g : I → S → Prop) (inv : ∀ i, Invariant P (g i))
    (finite : ∃ xs : List I, ∀ i, i ∈ xs) (each : ∀ i, Win P (g i) n s) :
    Win P (Together g) n s := by
  have collect (xs : List I) : ∃ X, Front P n s X ∧ ∀ i ∈ xs, ∀ t, X t → g i t := by
    induction xs with
    | nil => exact ⟨_,stopHere _ _ _,fun _ m => nomatch m⟩
    | cons i xs ih =>
      obtain ⟨X,x,all⟩ := ih
      obtain ⟨Y,y,new⟩ := (frontIff (inv i)).mp (each i)
      obtain ⟨Z,z,both⟩ := pairs X Y x y
      refine ⟨Z,z,?_⟩
      intro j m t h
      rcases List.mem_cons.mp m with rfl | old
      · exact new t (both t h).2
      · exact all j old t (both t h).1
  obtain ⟨xs,all⟩ := finite
  obtain ⟨X,x,ok⟩ := collect xs
  have stable : Invariant P (Together g) := fun u a v e h i => inv i u a v e (h i)
  exact (frontIff stable).mpr ⟨X,x,fun t h i => ok i (all i) t h⟩

abbrev Plans := {X // Front P n s X}
abbrev Tests := {p // Invariant P p}
def passes (q : Tests P) (f : Plans P n s) := ∀ t, f.val t → q.val t

/-- An order preserving every guarantee exists iff the closures form
a chain. This is stronger than the existence of common refinements. -/
theorem orderIff :
    (∃ R : TotalPreorder (Plans P n s), SafeOrder (passes P n s) R.le) ↔
    ∀ f g : Plans P n s, (∀ t, g.val t → f.val t) ∨ (∀ t, f.val t → g.val t) := by
  rw [totalSafeIffNested]
  constructor
  · intro h f g
    rcases h f g with le | ge
    · exact .inl (le ⟨_,frontStable f.property⟩ (fun _ h => h))
    · exact .inr (ge ⟨_,frontStable g.property⟩ (fun _ h => h))
  · intro h f g
    rcases h f g with le | ge
    · exact .inl (fun _ ok t ht => ok t (le t ht))
    · exact .inr (fun _ ok t ht => ok t (ge t ht))

/-- Allow arbitrarily many questions, even one for each plan. -/
theorem leastIff :
    (∃ F, Front P n s F ∧ ∀ X, Front P n s X → ∀ t, F t → X t) ↔
    Win P (fun t => ∀ q : Tests P, Win P q.val n s → q.val t) n s := by
  have stable : Invariant P (fun t => ∀ q : Tests P, Win P q.val n s → q.val t) :=
    fun x a y e h q w => q.property x a y e (h q w)
  rw [frontIff stable]
  constructor
  · rintro ⟨F,h,least⟩
    refine ⟨F,h,?_⟩
    intro t ft q w
    obtain ⟨X,x,sub⟩ := (frontIff q.property).mp w
    exact sub t (least X x t ft)
  · rintro ⟨F,h,all⟩
    exact ⟨F,h,fun _ x t ft => all t ft ⟨_,frontStable x⟩ (attainable x)⟩

end Change
