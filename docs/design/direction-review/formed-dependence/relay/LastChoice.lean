import Durations

/-! Two systems with the same finite lists of observed endpoints on
the designated relay. A hidden outcome of the second interaction
commits to a finite budget, or optionally to an unbounded path.
A countermodel, not a mechanism for the origin of the sites. -/
namespace FreshRelay.Budget

inductive State
  | start
  | choose
  | finite (pos left : Nat)
  | free (pos : Nat)

def atSite : State → Nat
  | .start => 0
  | .choose => 1
  | .finite i _ | .free i => i

inductive Move (allow : Bool) : State → State → Prop
  | beginRun : Move allow .start .choose
  | commit (n) : Move allow .choose (.finite 2 n)
  | spend (i n) : Move allow (.finite i (n+1)) (.finite (i+1) n)
  | leave : allow = true → Move allow .choose (.free 2)
  | next (i) : Move allow (.free i) (.free (i+1))

variable {b : Bool}

def model (b : Bool) : System State Nat where
  act s i j t := i = atSite s ∧ j = atSite s + 1 ∧ Move b s t
  off s i j := i ≠ j ∧ i ≠ atSite s ∧ j ≠ atSite s
  symm h := ⟨h.1.symm,h.2.2,h.2.1⟩
  live h o := o.2.1 h.1

def use {s t : State} (m : Move b s t) : Event (model b) :=
  ⟨s,atSite s,atSite s + 1,t,rfl,rfl,m⟩

def first (b : Bool) : Event (model b) := use .beginRun

theorem adjacent {s t u : State} (m : Move b s t) (n : Move b t u) :
    Follows (use m) (use n) := by
  have p : atSite t = atSite s + 1 := by cases m <;> rfl
  change t = t ∧ atSite t = atSite s + 1 ∧ atSite s + 1 ≠ atSite t + 1 ∧
    atSite s + 1 ≠ atSite s ∧ atSite t + 1 ≠ atSite s
  exact ⟨rfl,p,by omega,by omega,by omega⟩

theorem finite_run (n : Nat) {s : State} {i : Nat} (m : Move b s (.finite i n)) :
    lengthAtLeast (use m) n := by
  induction n generalizing s i with
  | zero => trivial
  | succ n ih => exact ⟨_,adjacent m (.spend i n),ih _⟩

theorem every_length (b : Bool) : long (first b) := by
  intro n
  cases n with
  | zero => trivial
  | succ n =>
    have m : Move b .choose (.finite 2 n) := .commit n
    exact ⟨_,adjacent .beginRun m,finite_run n m⟩

theorem uniform_view {e : Event (model b)} :
    e.src = atSite e.before ∧ e.dst = e.src + 1 ∧ atSite e.after = e.dst := by
  have r := e.real
  have inc {s t : State} (m : Move b s t) : atSite t = atSite s + 1 := by cases m <;> rfl
  exact ⟨r.1,r.2.1.trans (congrArg (· + 1) r.1.symm),(inc r.2.2).trans r.2.1.symm⟩

def record (i : Nat) : Nat → List (Nat × Nat)
  | 0 => []
  | n+1 => (i,i+1) :: record (i+1) n

/-- The given event has happened. Observe the next n pairs. -/
def displays (e : Event (model b)) : List (Nat × Nat) → Prop
  | [] => True
  | p :: ps => ∃ f, Follows e f ∧ p = (f.src,f.dst) ∧ displays f ps

theorem displays_iff {e : Event (model b)} (l : List (Nat × Nat)) :
    displays e l ↔ l = record e.dst l.length ∧ lengthAtLeast e l.length := by
  induction l generalizing e with
  | nil => exact ⟨fun _ => ⟨rfl,trivial⟩,fun _ => trivial⟩
  | cons p ps ih =>
    have same {f} (w : Follows e f) : f.dst = e.dst + 1 :=
      (uniform_view (e := f)).2.1.trans (congrArg (· + 1) w.2.1)
    simp only [record,List.cons.injEq,lengthAtLeast,displays]
    constructor
    · rintro ⟨f,w,rfl,r⟩
      obtain ⟨t,k⟩ := ih.mp r
      rw [same w] at t
      exact ⟨⟨by rw [same w,w.2.1],t⟩,f,w,k⟩
    · rintro ⟨⟨rfl,t⟩,f,w,k⟩
      exact ⟨f,w,by rw [same w,w.2.1],ih.mpr ⟨by rw [same w]; exact t,k⟩⟩

theorem same_finite_reports (l : List (Nat × Nat)) :
    displays (first false) l ↔ displays (first true) l := by
  rw [displays_iff,displays_iff,and_iff_left (every_length false _),
    and_iff_left (every_length true _)]
  rfl

theorem finite_commit {t : State} (w : Move false .choose t) : ∃ n, t = .finite 2 n := by
  cases w with
  | commit n => exact ⟨n,rfl⟩
  | leave eq => contradiction

theorem runs_out (n : Nat) {e : Event (model false)} {i : Nat}
    (h : e.after = .finite i n) : ¬lengthAtLeast e (n+1) := by
  induction n generalizing e i with
  | zero =>
    rintro ⟨f,w,_⟩
    have m : Move false f.before f.after := f.real.2.2
    rw [w.1,h] at m
    cases m
  | succ n ih =>
    rintro ⟨f,w,d⟩
    have m : Move false f.before f.after := f.real.2.2
    rw [w.1,h] at m
    have q : f.after = .finite (i+1) n := by
      generalize f.after = t at *
      cases m
      rfl
    exact ih q d

theorem stopped : ¬Endless (first false) := by
  rintro ⟨p,r,h⟩
  have k : (p 1).before = .choose := (h 0).1.trans (congrArg Event.after r)
  have m : Move false (p 1).before (p 1).after := (p 1).real.2.2
  rw [k] at m
  obtain ⟨n,eq⟩ := finite_commit m
  have tail : Endless (p 1) := ⟨fun j => p (j+1),rfl,fun j => h (j+1)⟩
  exact runs_out n eq (tail.long (n+1))

theorem infinite_outcomes : ¬finiteNext (first false) := by
  intro fin
  obtain ⟨f,w,d⟩ := long_child (every_length false) fin
  have m : Move false f.before f.after := f.real.2.2
  rw [w.1] at m
  change Move false .choose f.after at m
  obtain ⟨n,h⟩ := finite_commit m
  exact runs_out n h (d _)

def unbounded : Nat → Event (model true)
  | 0 => first true
  | 1 => use (.leave rfl)
  | n+2 => use (.next (n+2))

theorem continues : Endless (first true) := by
  refine ⟨unbounded,rfl,?_⟩
  rintro (_|(_|n))
  · exact adjacent .beginRun (.leave rfl)
  · exact adjacent (.leave rfl) (.next 2)
  · exact adjacent (.next (n+2)) (.next (n+3))

theorem no_fork (b : Bool) : ¬Fork (first b) := by
  rintro ⟨a,o,t,r⟩
  exact o.1 r.2.1.symm

end FreshRelay.Budget
