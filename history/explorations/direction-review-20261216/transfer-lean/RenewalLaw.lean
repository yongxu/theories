import IsolatingRun

/-!
# Storage and renewal under the same local law

Start at (0,0). A store adds one unit of stock, an installation adds
one unit of return per use. A use needs a unit of stock and returns
what is generated. Neither a perpetual outcome nor a test is a value.
-/
set_option autoImplicit false
namespace RenewalLaw

open Intrinsic.Formation
inductive Move where
  | store
  | install
  | use
  deriving DecidableEq, Repr

abbrev State := Nat × Nat
def ports : Option Move → Type
  | none => Empty
  | some _ => Unit

def next : Move → State → State
  | .store, (n,r) => (n+1,r)
  | .install, (n,r) => (n,r+1)
  | .use, (n,r) => (n-1+r,r)

def enabled (a : Move) (s : State) := a = .use → 0 < s.1

def law : Law ports State
  | none, _, w => w = (0,0)
  | some a, f, w => enabled a (f ()) ∧ w = next a (f ())

theorem finitePorts : FinitePorts ports := by
  rintro (_ | a)
  · exact ⟨[],fun i => Empty.elim i⟩
  · exact ⟨[()],fun i => by cases i; exact .head _⟩

theorem finiteOutputs : FiniteOutputs law := by
  rintro (_ | a) f
  · exact ⟨[(0,0)],fun _ p => List.mem_singleton.mpr p⟩
  · exact ⟨[next a (f ())],fun _ p => List.mem_singleton.mpr p.2⟩

theorem deterministic : Determinate law := by
  rintro (_ | a) f v w m n
  · exact (show v = (0,0) from m).trans (Eq.symm n)
  · exact m.2.trans n.2.symm

def blank : Tree ports := .node none fun i => nomatch i
def push (a : Move) (t : Tree ports) : Tree ports := .node (some a) fun _ => t
def store : Nat → Tree ports
  | 0 => blank
  | n+1 => push .store (store n)

def install : Nat → Tree ports → Tree ports
  | 0, t => t
  | n+1, t => push .install (install n t)

def prepare (s : State) := install s.2 (store s.1)

def supply (s : State) := Builds law (prepare s)

theorem stored (n : Nat) : Builds law (store n) (n,0) := by
  induction n with
  | zero => exact ⟨fun _ => (0,0),rfl,fun i => nomatch i⟩
  | succ n ih => exact ⟨fun _ => (n,0),⟨(by intro h; cases h),rfl⟩,fun _ => ih⟩

theorem produced (s : State) : supply s s := by
  obtain ⟨n,r⟩ := s
  change Builds law (install r (store n)) (n,r)
  induction r with
  | zero => exact stored n
  | succ r ih => exact ⟨fun _ => (n,r),⟨(by intro h; cases h),rfl⟩,fun _ => ih⟩

theorem unique : IsolatingRun.Single supply :=
  fun _ _ _ h m => builds_unique deterministic h m

theorem finite (i : State) : Covered (supply i) :=
  builds_covered finitePorts finiteOutputs (prepare i)

abbrev Open := Tree (OpenPorts ports)
abbrev Graph (N : Type) := Diagram (OpenPorts ports) N

theorem openStep (s : State) (a : Move) (f : OpenPorts ports (some (some a)) → Open)
    (w : State) :
    Builds (pin law s) (.node (some (some a)) f) w ↔
      ∃ z, Builds (pin law s) (f ()) z ∧ enabled a z ∧ w = next a z := by
  constructor
  · rintro ⟨g,⟨ok,p⟩,h⟩
    exact ⟨g (),h (),ok,p⟩
  · rintro ⟨z,h,ok,rfl⟩
    exact ⟨fun _ => z,⟨ok,rfl⟩,fun i => by cases i; exact h⟩

/-- Only positive stock, positive return, and (when the substitute
cannot replenish) the quantity of stock can be demanded by future work. -/
def Better (s t : State) :=
  (0 < s.1 → 0 < t.1) ∧ (0 < s.2 → 0 < t.2) ∧ (t.2 = 0 → s.1 ≤ t.1)

theorem self (s : State) : Better s s :=
  ⟨id,id,fun _ => Nat.le_refl _⟩

theorem preserves (a : Move) {s t : State} (h : Better s t) (ok : enabled a s) :
    enabled a t ∧ Better (next a s) (next a t) := by
  cases s
  cases t
  cases a <;> simp [enabled,Better,next] at * <;> omega

def charge : Move → Nat
  | .use => 1
  | _ => 0

/-- Upper bound on the stock needed for this particular continuation. -/
def uses : Open → Nat
  | .node none _ => 0
  | .node (some none) _ => 0
  | .node (some (some a)) f => uses (f ()) + charge a

theorem budget (a : Move) {s t : State} {k : Nat}
    (start : Better s t ∨ charge a + k ≤ t.1) (ok : enabled a s) :
    enabled a t ∧ (Better (next a s) (next a t) ∨ k ≤ (next a t).1) := by
  rcases start with h | h
  · exact ⟨(preserves a h ok).1,.inl (preserves a h ok).2⟩
  · cases t
    cases a <;> simp [next,charge,enabled] at h ⊢ <;> omega

theorem simulate {u : Open} {s t v : State} {k : Nat}
    (h : Better s t ∨ uses u + k ≤ t.1) (made : Builds (pin law s) u v) :
    ∃ w, Builds (pin law t) u w ∧ (Better v w ∨ k ≤ w.1) := by
  induction u generalizing v k with
  | node o f ih =>
    rcases o with _ | (_ | a)
    · obtain ⟨_,p,_⟩ := made
      change v = s at p
      subst v
      exact ⟨t,⟨fun _ => t,rfl,fun i => PEmpty.elim i⟩,h.imp_right (by simp [uses])⟩
    · obtain ⟨_,p,_⟩ := made
      change v = (0,0) at p
      subst v
      exact ⟨(0,0),⟨fun _ => t,rfl,fun i => Empty.elim i⟩,.inl (self _)⟩
    · obtain ⟨z,old,ok,rfl⟩ := (openStep _ _ _ _).mp made
      rw [uses,Nat.add_assoc] at h
      obtain ⟨w,new,c⟩ := ih () h old
      obtain ⟨ready,remaining⟩ := budget a c ok
      exact ⟨_,(openStep t a f _).mpr ⟨w,new,ready,rfl⟩,remaining⟩

theorem enough {u : Open} {s t : State}
    (h : Better s t ∨ uses u ≤ t.1) (pos : Possible (pin law s) u) :
    Possible (pin law t) u := by
  obtain ⟨v,p⟩ := pos
  obtain ⟨w,ok,_⟩ := simulate (t := t) (k := 0) h p
  exact ⟨w,ok⟩

theorem relabel {s t : State} (h : Better s t) : Relabels law s t := by
  apply (relabels_iff _ _ _).mpr
  intro N D hw ok
  obtain ⟨tree,unfolds⟩ := D.unfolds_iff.mpr hw
  exact (feasible_iff_all_possible D unfolds (pin_determinate deterministic t)).mpr
    fun n => enough (.inl h)
      ((feasible_iff_all_possible D unfolds (pin_determinate deterministic s)).mp ok n)

private theorem upper {N : Type _} (f : N → Nat) (xs : List N) :
    ∃ k, ∀ n ∈ xs, f n ≤ k := by
  induction xs with
  | nil => exact ⟨0,fun _ m => (List.not_mem_nil m).elim⟩
  | cons a l ih =>
    obtain ⟨k,h⟩ := ih
    refine ⟨max (f a) k,?_⟩
    intro b m
    rcases List.mem_cons.mp m with rfl | u
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (h _ u) (Nat.le_max_right _ _)

/-- The substitute needs no return at all if it starts with enough
stock. The bound is uniform over the source, and applies to arbitrary
finite well-founded diagrams, including shared nodes and many sinks. -/
theorem finiteBound (D : FiniteExperiment ports) :
    ∃ k, ∀ s t : State, k ≤ t.1 → D.diag.Feasible (pin law s) →
      D.diag.Feasible (pin law t) := by
  obtain ⟨tree,u⟩ := D.diag.unfolds_iff.mpr D.wf
  obtain ⟨xs,nodes⟩ := D.covered
  obtain ⟨k,bound⟩ := upper (fun n => uses (tree n)) xs
  refine ⟨k,fun s t le h => ?_⟩
  rw [feasible_iff_all_possible _ u (pin_determinate deterministic s)] at h
  rw [feasible_iff_all_possible _ u (pin_determinate deterministic t)]
  exact fun n => enough (.inr (Nat.le_trans (bound n (nodes n trivial)) le)) (h n)

theorem batch (ts : List (FiniteExperiment ports)) :
    ∃ k, ∀ D ∈ ts, ∀ s t : State, k ≤ t.1 →
      D.diag.Feasible (pin law s) → D.diag.Feasible (pin law t) := by
  obtain ⟨k,bnd⟩ := upper (fun t => Classical.choose (finiteBound t)) ts
  exact ⟨k,fun t m s v le => Classical.choose_spec (finiteBound t) _ _
    (Nat.le_trans (bnd _ m) le)⟩

#print axioms finitePorts
#print axioms finiteOutputs
#print axioms deterministic
#print axioms stored
#print axioms produced
#print axioms unique
#print axioms finite
#print axioms openStep
#print axioms self
#print axioms preserves
#print axioms budget
#print axioms simulate
#print axioms enough
#print axioms relabel
#print axioms finiteBound
#print axioms batch

end RenewalLaw
