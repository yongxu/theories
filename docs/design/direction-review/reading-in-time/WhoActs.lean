import LastCall
import ReturnAttempts

/-! One shared attempt; neither site is told its role. A local rule
can stay silent or initiate one plan. The sites may have different rules.
The quantifiers include both directions of the preceding encounter. -/
set_option autoImplicit false
namespace InTime.WhoActs

variable {X V W : Type*}

/-- One initiation, with a plan that succeeds. No coordinator resolves
a double submission and silence does not count as restoration. -/
def alone (ok : X → Prop) (u v : Option X) :=
  (u = none ∧ ∃ a, v = some a ∧ ok a) ∨ (v = none ∧ ∃ a, u = some a ∧ ok a)

/-- In either direction, the sender sees s and the other site sees r.
The variable w can include any unobserved background. -/
def handles (ok : X → Prop) (s r : W → V) (f g : V → Option X) :=
  ∀ w, alone ok (f (s w)) (g (r w)) ∧ alone ok (g (s w)) (f (r w))

def covers (P Q : X → Prop) (s p q : W → V) (f g : V → Option X) :=
  handles P s p f g ∧ handles Q s q f g

/-- Separate actual local views, not names of the two sites. -/
def separate (s p q : W → V) :=
  (∀ i j, s i ≠ p j) ∧ (∀ i j, s i ≠ q j) ∧ (∀ i j, p i ≠ q j)

variable {P Q : X → Prop} {s p q : W → V} {f g : V → Option X}

theorem mustWait {x a b : Option X} (diff : ∀ t, P t → Q t → False)
    (one : alone P x a) (two : alone Q x b) : x = none := by
  rcases one with h | ⟨_, u, rfl, hu⟩
  · exact h.1
  rcases two with ⟨e, _⟩ | ⟨_, v, eq, hv⟩
  · contradiction
  · exact (diff _ hu ((Option.some.inj eq).symm ▸ hv)).elim

theorem mustAct {x a : Option X} (one : alone P x a) (silent : x = none) :
    ∃ u, a = some u ∧ P u := by
  rcases one with h | ⟨_, _, e, _⟩
  · exact h.2
  · rw [silent] at e
    contradiction

theorem forced (diff : ∀ t, P t → Q t → False) (win : covers P Q s p q f g) :
    (∀ w, f (s w) = none ∧ g (s w) = none) ∧
    (∀ w, ∃ t, f (p w) = some t ∧ P t) ∧ (∀ w, ∃ t, f (q w) = some t ∧ Q t) := by
  have wait (w : W) := mustWait diff (win.1 w).2 (win.2 w).2
  exact ⟨fun w => ⟨mustWait diff (win.1 w).1 (win.2 w).1, wait w⟩,
    fun w => mustAct (win.1 w).2 (wait w), fun w => mustAct (win.2 w).2 (wait w)⟩

theorem necessary (diff : ∀ t, P t → Q t → False) (win : covers P Q s p q f g) :
    separate s p q := by
  obtain ⟨wait, left, right⟩ := forced diff win
  refine ⟨?_, ?_, ?_⟩
  · intro i j e
    obtain ⟨_, a, _⟩ := left j
    rw [← e, (wait i).1] at a
    contradiction
  · intro i j e
    obtain ⟨_, a, _⟩ := right j
    rw [← e, (wait i).1] at a
    contradiction
  · intro i j e
    obtain ⟨t, a, ht⟩ := left i
    obtain ⟨u, b, hu⟩ := right j
    rw [e, b] at a
    exact diff t ht (Option.some.inj a ▸ hu)

/-- The converse requires no site identifiers. -/
theorem common (one : ∃ t, P t) (two : ∃ t, Q t) (sep : separate s p q) :
    ∃ f, covers P Q s p q f f := by
  classical
  obtain ⟨a, ha⟩ := one
  obtain ⟨b, hb⟩ := two
  let act := fun z => if ∃ i, z = p i then some a else if ∃ i, z = q i then some b else none
  have wait (w : W) : act (s w) = none := by simp [act, sep.1 w, sep.2.1 w]
  have left (w : W) : act (p w) = some a := if_pos ⟨w, rfl⟩
  have right (w : W) : act (q w) = some b := by
    unfold act
    rw [if_neg (show ¬∃ i, q w = p i from
      fun ⟨i, e⟩ => sep.2.2 i w e.symm), if_pos (show ∃ i, q w = q i from ⟨w, rfl⟩)]
  refine ⟨act, ?_, ?_⟩
  · intro w
    exact And.intro (.inl ⟨wait w, a, left w, ha⟩) (.inl ⟨wait w, a, left w, ha⟩)
  · intro w
    exact And.intro (.inl ⟨wait w, b, right w, hb⟩) (.inl ⟨wait w, b, right w, hb⟩)

open JointDecision.Attempts JointDecision.Hidden Composite Finset
variable {G : Type*} [Group G] [DecidableEq G] {d : Two G} {h j : Past}

def restore (d : Two G) (h : Past) (t : Plan G) := returns d powers 1 h t

theorem incompatible (fr : d.Free) (ne : h ≠ j) (t : Plan G) :
    restore d h t → restore d j t → False := by
  classical
  intro a b
  have bound := returnBound fr (mt (blocks fr) spaced) 1 t
  unfold width at bound
  exact ne (card_le_one.mp bound h (mem_filter.mpr ⟨mem_univ _, a⟩)
    j (mem_filter.mpr ⟨mem_univ _, b⟩))

theorem doable (fr : d.Free) (h : Past) : ∃ t, restore d h t := by
  classical
  obtain ⟨t, ok⟩ := (returnExactly fr (mt (blocks fr) spaced) (fun i => i = h) 1).mpr
    ((smallWidth _ _).mp ⟨[h], le_rfl, fun i eq => by simp [eq]⟩)
  exact ⟨t, (ok h).mpr rfl⟩

theorem restoration (fr : d.Free) (ne : h ≠ j) (s p q : W → V) :
    (∃ f g, covers (restore d h) (restore d j) s p q f g) ↔ separate s p q := by
  constructor
  · rintro ⟨_, _, ok⟩
    exact necessary (incompatible fr ne) ok
  · intro sep
    obtain ⟨a, ok⟩ := common (doable fr h) (doable fr j) sep
    exact ⟨a, a, ok⟩

end InTime.WhoActs
