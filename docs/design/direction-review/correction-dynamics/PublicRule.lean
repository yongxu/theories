import Passing
import CorrectionMenu
import Mathlib.Order.WellFounded
import Mathlib.Data.Finset.Lattice.Fold

/-!
One public rule, all its possible courses. A certificate may inspect the
hidden state to *prove* something. Its action may inspect only the public
reading. The certificate need not be finite, and its ranks need not be
uniformly bounded. No rank or phase is supplied to the controller.
-/
namespace Correction
open Becoming

/-- `gives` is an independently specified obligation at a change, such
as actual delivery of a usable resource. `can` must preclude dead ends. -/
structure Course (U Z A : Type) where
  read : U → Z
  can : U → A → Prop
  move : U → A → U → Prop
  next : ∀ u a, can u a → ∃ v, move u a v
  same : U → U → Prop
  gives : U → A → U → Prop

namespace Course
variable {U Z A : Type} (s : Course U Z A)

def Branches := ∀ u a, ∃ S : Finset U, ∀ v, s.move u a v → v ∈ S

def step (π : Z → A) (u v : U) := s.move u (π (s.read u)) v

inductive Reached (I : U → Prop) (π : Z → A) : U → Prop
  | start {u} : I u → Reached I π u
  | after {u v} : Reached I π u → s.step π u v → Reached I π v

def Safe (I : U → Prop) (π : Z → A) :=
  ∀ u, s.Reached I π u → s.can u (π (s.read u))

def Path (π : Z → A) (p : Nat → U) := ∀ n, s.step π (p n) (p (n+1))

def grain (p : Nat → U) : «际» Nat := fun i j => s.same (p i) (p j)

/-- Universal over outcomes, even if only one outcome is needed to
witness `生生` in an unrolled relation. An empty initial set is vacuous. -/
def Produces (I : U → Prop) (π : Z → A) :=
  s.Safe I π ∧
  (∀ u v, s.Reached I π u → s.step π u v → ¬ s.same u v → s.gives u (π (s.read u)) v) ∧
  ∀ p, I (p 0) → s.Path π p → Passing.Passes (s.grain p)

variable {s} {I : U → Prop} {π : Z → A} {u v : U}

theorem Path.reached {p : Nat → U} (hp : s.Path π p) (init : I (p 0)) (n : Nat) :
    s.Reached I π (p n) := by
  induction n with
  | zero => exact .start init
  | succ n ih => exact .after ih (hp n)

theorem Safe.extendsPath (h : s.Safe I π) (hu : s.Reached I π u) :
    ∃ p, p 0 = u ∧ s.Path π p := by
  let V := {u // s.Reached I π u}
  have cont (x : V) : ∃ y : V, s.step π x y := by
    obtain ⟨y, step⟩ := s.next x _ (h _ x.property)
    exact ⟨⟨y, .after x.property step⟩, step⟩
  choose f hf using cont
  let p : Nat → V := Nat.rec ⟨u, hu⟩ (fun _ x => f x)
  exact ⟨fun n => (p n).val, rfl, fun n => hf (p n)⟩

private def put (u : U) (p : Nat → U) : Nat → U
  | 0 => u
  | n+1 => p n

private theorem prepend {p : Nat → U} (step : s.step π u (p 0)) (hp : s.Path π p) :
    s.Path π (put u p) := by
  intro n
  cases n with
  | zero => exact step
  | succ n => exact hp n

theorem Produces.onward (h : s.Produces I π) (hu : s.Reached I π u)
    (p : Nat → U) (eq : p 0 = u) (hp : s.Path π p) : Passing.Passes (s.grain p) := by
  classical
  induction hu generalizing p with
  | start hx => exact h.2.2 p (eq.symm ▸ hx) hp
  | @after x y _ step ih =>
    have past := ih (put x p) rfl (prepend (eq.symm ▸ step) hp)
    apply (Passing.exact (fun _ => Classical.propDecidable _)).mpr
    refine ⟨fun i => ?_, fun n => Passing.separates past (n := n+1)⟩
    obtain ⟨m, le, change⟩ := Passing.recurs past (i+1)
    cases m with
    | zero => exact False.elim (Nat.not_succ_le_zero _ le)
    | succ n => exact ⟨n, Nat.le_of_succ_le_succ le, change⟩

/-- One step of continuation for the beneficiary is unavoidable on
every branch, including a branch that would later be inconvenient. -/
theorem Produces.keeps (h : s.Produces I π) (hu : s.Reached I π u)
    (uv : s.step π u v) (change : ¬ s.same u v) {w : U} (vw : s.step π v w) :
    s.same v w := by
  obtain ⟨p, rfl, hp⟩ := h.1.extendsPath (.after (.after hu uv) vw)
  have two := h.onward hu (put u (put v p)) rfl (prepend uv (prepend vw hp))
  exact Passing.separates two (n := 0) change

structure Certificate (U : Type) where
  domain : U → Prop
  fresh : U → Prop
  rank : U → Nat

variable (s)

/-- At a change, deliver the specified result, and mark the recipient
as owed a continuation. On the same line, strictly reduce the time
left before a change. `fresh` is a proof mark, not a new observation. -/
def valid (c : Certificate U) (u : U) (a : A) :=
  s.can u a ∧ ∀ v, s.move u a v → c.domain v ∧
    (¬ s.same u v → s.gives u a v ∧ ¬ c.fresh u ∧ c.fresh v) ∧
    (s.same u v → c.rank v < c.rank u)

def Covers (I : U → Prop) (π : Z → A) (c : Certificate U) :=
  (∀ u, I u → c.domain u) ∧ ∀ u, c.domain u → s.valid c u (π (s.read u))

variable {s} {c : Certificate U}

theorem Covers.atPoint (h : s.Covers I π c) (hu : s.Reached I π u) :
    s.valid c u (π (s.read u)) := by
  apply h.2
  induction hu with
  | start hx => exact h.1 _ hx
  | after _ step ih => exact ((h.2 _ ih).2 _ step).1

/-- The old rank theorem supplies a bound on actual steps. It applies
again from each later state with that state's own bound. -/
theorem Covers.due (h : s.Covers I π c) {p : Nat → U} (init : I (p 0))
    (hp : s.Path π p) (i : Nat) :
    ∃ n, i ≤ n ∧ n ≤ i + c.rank (p i) ∧ ¬ s.same (p n) (p (n+1)) := by
  classical
  apply RenewalBound.renewal_within_rank_plus_one_steps (fun n => c.rank (p n))
    (fun n => ¬ s.same (p n) (p (n+1))) (fun _ => Classical.propDecidable _)
    _ i
  intro n nn
  exact ((h.atPoint (hp.reached init n)).2 _ (hp n)).2.2 (not_not.mp nn)

theorem Covers.sound (h : s.Covers I π c) : s.Produces I π := by
  classical
  refine ⟨fun _ hu => (h.atPoint hu).1,
    fun _ _ hu step change => (((h.atPoint hu).2 _ step).2.1 change).1, ?_⟩
  intro p init hp
  apply (Passing.exact (fun _ => Classical.propDecidable _)).mpr
  constructor
  · intro i
    obtain ⟨n, le, _, change⟩ := h.due init hp i
    exact ⟨n, le, change⟩
  · intro n change
    have reach := hp.reached init
    have fresh := (((h.atPoint (reach n)).2 _ (hp n)).2.1 change).2.2
    by_contra another
    exact (((h.atPoint (reach (n+1))).2 _ (hp (n+1))).2.1 another).2.1 fresh

/-- Finite branching is used only for the converse, to take the maximum
over the immediate successors. No finiteness of states is assumed. -/
private theorem rankOf (r : U → U → Prop)
    (cover : ∀ u, ∃ S : Finset U, ∀ v, r v u → v ∈ S)
    (stop : ∀ p : Nat → U, (∀ n, r (p (n+1)) (p n)) → False) :
    ∃ rank : U → Nat, ∀ u v, r v u → rank v < rank u := by
  classical
  choose S inside using cover
  have wf : WellFounded r := wellFounded_iff_isEmpty_descending_chain.mpr
    ⟨fun f => stop f.val f.property⟩
  let F (u : U) (k : ∀ v, r v u → Nat) :=
    (S u).sup fun v => if h : r v u then k v h + 1 else 0
  refine ⟨wf.fix F, ?_⟩
  intro u v edge
  rw [wf.fix_eq F u]
  let k (w : U) (_ : r w u) := wf.fix F w
  have bound := Finset.le_sup
    (f := fun w => if e : r w u then k w e + 1 else 0) (inside u v edge)
  dsimp only at bound
  rw [dif_pos edge] at bound
  exact bound

/-- Converse. The actual reachable points suffice. The marker is
forced only by actual arrivals on changed lines. -/
theorem Produces.complete (h : s.Produces I π) (finite : s.Branches) :
    ∃ c, s.Covers I π c := by
  let r (v u : U) := s.Reached I π u ∧ s.step π u v ∧ s.same u v
  have cover (u : U) : ∃ S : Finset U, ∀ v, r v u → v ∈ S := by
    obtain ⟨S, hs⟩ := finite u (π (s.read u))
    exact ⟨S, fun v edge => hs v edge.2.1⟩
  have stop (p : Nat → U) (all : ∀ n, r (p (n+1)) (p n)) : False :=
    Passing.constantTail (E := s.grain p) 0 (fun n _ => (all n).2.2)
      (h.onward (all 0).1 p rfl (fun n => (all n).2.1))
  obtain ⟨ρ, drop⟩ := rankOf r cover stop
  let arrived (v : U) := ∃ u, s.Reached I π u ∧ s.step π u v ∧ ¬ s.same u v
  refine ⟨⟨s.Reached I π, arrived, ρ⟩, fun _ hu => .start hu, ?_⟩
  intro u hu
  refine ⟨h.1 _ hu, fun v step => ⟨.after hu step, ?_, fun eq => drop _ _ ⟨hu, step, eq⟩⟩⟩
  intro change
  refine ⟨h.2.1 _ _ hu step change, ?_, u, hu, step, change⟩
  rintro ⟨_, prev, back, different⟩
  exact change (h.keeps prev back different step)

theorem certificateIff (finite : s.Branches) :
    s.Produces I π ↔ ∃ c, s.Covers I π c :=
  ⟨fun h => h.complete finite, fun ⟨_, h⟩ => h.sound⟩

/-- Only the chosen action is shared, not the evidence in the proof. -/
theorem sharedIff (finite : s.Branches) (I : U → Prop) :
    (∃ π, s.Produces I π) ↔
    ∃ c : Certificate U, (∀ u, I u → c.domain u) ∧
      ∀ z, ∃ a, ∀ u, c.domain u → s.read u = z → s.valid c u a := by
  constructor
  · rintro ⟨π, h⟩
    obtain ⟨c, start, valid⟩ := h.complete finite
    exact ⟨c, start, (GeneralInquiry.sharedIff ..).mp ⟨π, valid⟩⟩
  · rintro ⟨c, start, existsAction⟩
    obtain ⟨π, action⟩ := (GeneralInquiry.sharedIff ..).mpr existsAction
    exact ⟨π, Covers.sound (c := c) ⟨start, action⟩⟩

/-- A finite obstruction for each proposed certificate. The obstructing
reading or histories may depend on the certificate. -/
theorem impossibleIff [Fintype A] (finite : s.Branches) (I : U → Prop) :
    (¬ ∃ π, s.Produces I π) ↔
    ∀ c : Certificate U, (∀ u, I u → c.domain u) →
      ∃ (z : Z) (S : Finset U), (∀ u ∈ S, c.domain u ∧ s.read u = z) ∧
        Minimal (s.valid c) S ∧ S.card ≤ Fintype.card A := by
  classical
  rw [sharedIff finite]
  constructor
  · intro none c init
    have miss : ¬∀ z, ∃ a, ∀ u, c.domain u → s.read u = z → s.valid c u a :=
      fun works => none ⟨c, init, works⟩
    obtain ⟨z, bad⟩ := not_forall.mp miss
    have one (a : A) : ∃ u, c.domain u ∧ s.read u = z ∧ ¬ s.valid c u a := by
      by_contra! h
      exact bad ⟨a, h⟩
    choose f inside read fails using one
    let S := Finset.univ.image f
    have conflict : Conflict (s.valid c) S := by
      rintro ⟨a, ok⟩
      exact fails a (ok _ (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩))
    obtain ⟨T, sub, minimal⟩ := (containsMinimal ..).mp conflict
    refine ⟨z, T, ?_, minimal, size minimal⟩
    intro u hu
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (sub hu)
    exact ⟨inside a, read a⟩
  · rintro block ⟨c, init, choose⟩
    obtain ⟨z, S, same, minimal, _⟩ := block c init
    obtain ⟨a, works⟩ := choose z
    exact minimal.1 ⟨a, fun u hu => works u (same u hu).1 (same u hu).2⟩

/-- The controls remain the same when evaluating just one actual
starting point. In particular, the reading is not changed to a singleton. -/
def succeeds (s : Course U Z A) (π : Z → A) (x : U) := s.Produces (· = x) π

theorem Reached.lift {J : U → Prop} (h : s.Reached I π u) (inc : ∀ x, I x → J x) :
    s.Reached J π u := by
  induction h with
  | start hx => exact .start (inc _ hx)
  | after _ step ih => exact .after ih step

theorem Reached.origin (h : s.Reached I π u) :
    ∃ x, I x ∧ s.Reached (· = x) π u := by
  induction h with
  | start hx => exact ⟨_, hx, .start rfl⟩
  | after _ step ih =>
    obtain ⟨x, hx, path⟩ := ih
    exact ⟨x, hx, .after path step⟩

theorem pointwise : s.Produces I π ↔ ∀ x, I x → s.succeeds π x := by
  constructor
  · intro h x hx
    have inc : ∀ u, u = x → I u := by rintro _ rfl; exact hx
    exact ⟨fun u r => h.1 u (r.lift inc),
      fun u v r => h.2.1 u v (r.lift inc), fun p eq => h.2.2 p (inc _ eq)⟩
  · intro h
    refine ⟨?_, ?_, fun p hi => (h _ hi).2.2 p rfl⟩
    · intro u hu
      obtain ⟨x, hx, r⟩ := hu.origin
      exact (h x hx).1 _ r
    · intro u v hu
      obtain ⟨x, hx, r⟩ := hu.origin
      exact (h x hx).2.1 u v r

/-- One certificate for exactly the places from which this fixed
controller works. It does not choose a fresh rule at each handoff. -/
theorem domain (finite : s.Branches) (π : Z → A) :
    ∃ c : Certificate U, (∀ u, c.domain u → s.valid c u (π (s.read u))) ∧
      ∀ u, s.succeeds π u ↔ c.domain u := by
  have h : s.Produces (s.succeeds π) π := pointwise.mpr (fun _ h => h)
  obtain ⟨c, init, action⟩ := h.complete finite
  refine ⟨c, action, fun u => ⟨init u, fun hu => ?_⟩⟩
  exact Covers.sound (c := c) (I := (· = u)) ⟨by rintro _ rfl; exact hu, action⟩

/-- The old fine line actually ends. Its final occurrence delivers
something and does not cease in the archived generative sense. -/
theorem Produces.handoff (h : s.Produces I π) {p : Nat → U}
    (init : I (p 0)) (hp : s.Path π p) (i : Nat) :
    ∃ n, i ≤ n ∧ «所及» Steps.next (s.grain p) i n ∧ «亡» Steps.next (s.grain p) n ∧
      «生» Steps.next (s.grain p) (n+1) ∧
      s.gives (p n) (π (s.read (p n))) (p (n+1)) ∧
      «生生» Steps.next (s.grain p) n ∧ ¬ «息» Steps.next (s.grain p) n := by
  have lives := h.2.2 _ init hp
  obtain ⟨n, line, generative⟩ := lives i
  obtain ⟨y, step, begins, _⟩ := «生生则复生» generative
  cases step
  have change : ¬ s.grain p n (n+1) := fun eq => begins (Steps.hasPred_iff.mpr eq)
  exact ⟨n, Passing.later line, line, (Passing.ends change).1, begins,
    h.2.1 _ _ (hp.reached init n) (hp n) change, generative, «生生不息» generative⟩

#print axioms pointwise
#print axioms domain
#print axioms Produces.handoff
#print axioms Safe.extendsPath
#print axioms Produces.keeps
#print axioms Covers.due
#print axioms Covers.sound
#print axioms Produces.complete
#print axioms certificateIff
#print axioms sharedIff
#print axioms impossibleIff
end Course
end Correction
