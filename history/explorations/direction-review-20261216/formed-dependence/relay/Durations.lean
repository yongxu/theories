import FreshRelay

/-! Finite branching is about the actual successor events, including
their outcomes, and only at reachable prefixes. No handover law. -/
namespace FreshRelay

variable {S I : Type} {C : System S I} {e f : Event C}

/-- Count additional events after the one already given. -/
def lengthAtLeast (e : Event C) : Nat → Prop
  | 0 => True
  | n+1 => ∃ f, Follows e f ∧ lengthAtLeast f n

def long (e : Event C) := ∀ n, lengthAtLeast e n

def finiteNext (e : Event C) :=
  ∃ l : List (Event C), ∀ f, Follows e f → f ∈ l

theorem shorter {m n : Nat} (le : m ≤ n) (h : lengthAtLeast e n) :
    lengthAtLeast e m := by
  induction m generalizing e n with
  | zero => trivial
  | succ m ih =>
    cases n with
    | zero => exact False.elim (Nat.not_succ_le_zero _ le)
    | succ n =>
      obtain ⟨f,w,r⟩ := h
      exact ⟨f,w,ih (Nat.le_of_succ_le_succ le) r⟩

theorem Endless.long (h : Endless e) : FreshRelay.long e := by
  obtain ⟨p,rfl,d⟩ := h
  have a (n k : Nat) : lengthAtLeast (p k) n := by
    induction n generalizing k with
    | zero => trivial
    | succ n ih => exact ⟨_,d k,ih _⟩
  exact fun n => a n 0

/-- If none of a finite list can carry arbitrary lengths, the
individual obstructions give one common bound. -/
theorem common_bound (l : List (Event C))
    (h : ∀ f, Follows e f → ¬long f) :
    ∃ n, ∀ f ∈ l, Follows e f → ¬lengthAtLeast f n := by
  classical
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons a l ih =>
    obtain ⟨n,k⟩ := ih
    have bound : ∃ m, Follows e a → ¬lengthAtLeast a m := by
      by_cases w : Follows e a
      · obtain ⟨m,b⟩ := Classical.not_forall.mp (h a w)
        exact ⟨m,fun _ => b⟩
      exact ⟨0,fun d => False.elim (w d)⟩
    obtain ⟨m,b⟩ := bound
    refine ⟨max m n,?_⟩
    intro f member d r
    rcases List.mem_cons.mp member with p|p
    · subst f; exact b d (shorter (Nat.le_max_left _ _) r)
    exact k f p d (shorter (Nat.le_max_right _ _) r)

theorem long_child (h : long e) (fin : finiteNext e) :
    ∃ f, Follows e f ∧ long f := by
  apply Classical.byContradiction
  intro neg
  obtain ⟨l,b⟩ := fin
  obtain ⟨n,k⟩ := common_bound (e := e) l (fun f w r => neg ⟨f,w,r⟩)
  obtain ⟨f,w,r⟩ := h (n+1)
  exact k f (b f w) w r

/-- A local form of the infinite path lemma. There need be no common
branch bound, finite population, reversibility or conservation. -/
theorem all_lengths (fin : ∀ f, Prefix e f → finiteNext f) :
    Endless e ↔ long e := by
  refine ⟨Endless.long,?_⟩
  intro h
  let A := {z : Event C // Prefix e z ∧ long z}
  have advance (x : A) : ∃ y : A, Follows x.val y.val := by
    obtain ⟨y,w,r⟩ := long_child x.property.2 (fin _ x.property.1)
    exact ⟨⟨y,x.property.1.more w,r⟩,w⟩
  let pick (x : A) := Classical.choose (advance x)
  let p : Nat → A := Nat.rec ⟨e,.start,h⟩ (fun _ x => pick x)
  exact ⟨fun n => (p n).val,rfl,fun n => Classical.choose_spec (advance (p n))⟩

end FreshRelay
