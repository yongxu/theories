import SeparateRequests

/-! Least closure under the offers left by the past. The order of
reactions disappears from the final inventory, not necessarily from
the registers. The closure is used to prove the result, never to act. -/
namespace Composite.Invitation
open Finset
variable {G : Type*} [Group G] [DecidableEq G] {s : World G} {i j a : G}

omit [DecidableEq G] in
def Covers (s : World G) (P : G → Prop) :=
  (∀ x ∈ s.here, P x) ∧ (∀ j ∈ s.pending, P (s.partner j) → P (s.out j))

def Due (s : World G) (a : G) := ∀ P, Covers s P → P a

omit [DecidableEq G] in
theorem already (m : a ∈ s.here) : Due s a := fun _ c => c.1 a m

omit [DecidableEq G] in
theorem propagate (p : i ∈ s.pending) (m : Due s (s.partner i)) : Due s (s.out i) :=
  fun P c => c.2 i p (m P c)

theorem remains (h : Open s i) : s.partner i ∈ (advance s i).here := by
  have m := stay (live_pair h)
  change s.partner i ∈ step s.here (s.pair i).1 (s.pair i).2
  cases e : side (s.note i) <;> simp only [World.pair,put,e,if_true,if_false,
    Bool.false_eq_true] at m ⊢
  · exact m.1
  · exact m.2.1

theorem cover_step (f : Free s) (h : Open s i) (P : G → Prop) :
    Covers s P ↔ Covers (advance s i) P := by
  constructor
  · intro c
    constructor
    · intro a m
      by_cases e : a = s.out i
      · rw [e]; exact c.2 i h.1 (c.1 _ h.2.1)
      rw [matter h,other _ e] at m
      exact c.1 _ m
    · intro j p
      rw [(same_request f h p).1,(same_request f h p).2]
      exact c.2 _ (pending_decreases h p)
  · intro c
    have out : P (s.out i) := by
      by_cases old : s.out i ∈ s.here
      · have p := (self_pending h).mpr old
        have e := c.2 i p
        rw [(same_request f h p).1,(same_request f h p).2] at e
        exact e (c.1 _ (remains h))
      apply c.1
      rwa [matter h,target]
    constructor
    · intro a m
      by_cases e : a = s.out i
      · exact e.symm ▸ out
      apply c.1
      rwa [matter h,other _ e]
    · intro j p
      by_cases e : j = i
      · subst j; exact fun _ => out
      have r := (survives f h p e).1
      have t := c.2 j r
      rwa [(same_request f h r).1,(same_request f h r).2] at t

theorem due_step (f : Free s) (h : Open s i) :
    Due (advance s i) a ↔ Due s a :=
  ⟨fun k p c => k p ((cover_step f h p).mp c),
   fun k p c => k p ((cover_step f h p).mpr c)⟩

def Blocked (s : World G) (j : G) := j ∈ s.pending ∧ ¬Due s (s.partner j)

theorem blocked_step (f : Free s) (h : Open s i) :
    Blocked (advance s i) j ↔ Blocked s j := by
  constructor
  · rintro ⟨p,n⟩
    rw [(same_request f h p).1,due_step f h] at n
    exact ⟨pending_decreases h p,n⟩
  · rintro ⟨p,n⟩
    have e : j ≠ i := by
      rintro rfl
      exact n (already h.2.1)
    have r := (survives f h p e).1
    refine ⟨r,?_⟩
    rwa [(same_request f h r).1,due_step f h]

omit [DecidableEq G] in
theorem at_rest (f : Free s) (t : Stopped s) :
    (∀ a, a ∈ s.here ↔ Due s a) ∧ (∀ j, j ∈ s.pending ↔ Blocked s j) := by
  have d (a : G) : Due s a → a ∈ s.here := fun k =>
    k (· ∈ s.here) ⟨fun _ h => h,fun j p m => (t j ⟨p,m,(f j p).1⟩).elim⟩
  exact ⟨fun a => ⟨already,d a⟩,
    fun j => ⟨fun p => ⟨p,fun k => t j ⟨p,d _ k,(f j p).1⟩⟩,And.left⟩⟩

/-- Any maximal autonomous run has exactly the least closed set as
inventory. Unmet requests are exactly those outside its reach. -/
theorem endpoint {l : List G} (f : Free s) (h : Follows s l) (t : Stopped (follow s l)) :
    (∀ a, a ∈ (follow s l).here ↔ Due s a) ∧
    (∀ j, j ∈ (follow s l).pending ↔ Blocked s j) := by
  induction l generalizing s with
  | nil => exact at_rest f t
  | cons i l ih =>
    obtain ⟨a,b⟩ := ih (free_next f h.1) h.2 t
    exact ⟨fun _ => (a _).trans (due_step f h.1), fun _ => (b _).trans (blocked_step f h.1)⟩

theorem fixed {l r : List G} (f : Free s)
    (a : Follows s l) (b : Stopped (follow s l))
    (c : Follows s r) (d : Stopped (follow s r)) :
    (follow s l).here = (follow s r).here ∧
    (follow s l).pending = (follow s r).pending ∧ l.length = r.length := by
  have h := endpoint f a b
  have k := endpoint f c d
  have e := Finset.ext fun x => (h.1 x).trans (k.1 x).symm
  have u := Finset.ext fun x => (h.2 x).trans (k.2 x).symm
  have eq := (exact_length f a).trans (exact_length f c).symm
  unfold weight at eq
  rw [e,u] at eq
  exact ⟨e,u,Nat.add_left_cancel eq⟩

end Composite.Invitation
