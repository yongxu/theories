import ProjectTheNewborn

/-! Read at radius n by repeatedly asking the ends on the previous list. If a product is already present, other settling steps cannot bring it closer to its active sources. -/
set_option autoImplicit false
namespace Composite.Ties.Returns
open Finset
variable {H : Type*} [Group H] [DecidableEq H] {s : Scene H} {e : Call H}
    {w : State H} {x : H} {l : Script H} {r : List H}

/-- Radius zero starts with the two partners. Radius one and two
coincide with the existing incident-link tests. -/
def layer (s : Scene H) (f : Call H) : ℕ → State H
  | 0 => pair f
  | n+1 => near s (layer s f n)

theorem insideLayer (sound : Sound s) (m : Ready s e) (n : ℕ) : layer s e n ⊆ s.here := by
  cases n with
  | zero =>
    intro z b
    have k : e.1 ∈ s.here := m.2.1
    have u : e.2 ∈ s.here := m.2.2.1
    simp only [layer,pair,mem_insert,mem_singleton] at b
    grind
  | succ n => exact inside sound _

theorem projectLayer {f : Call H} (sound : Sound s) (a : Settling s)
    (h : Ready s e) (b : f ∈ s.calls) (n : ℕ) {z : H}
    (now : z ∈ layer (act s e) f n) : project e z ∈ layer s f n := by
  induction n generalizing z with
  | zero =>
    have ne : z ≠ child e := by
      intro eq
      subst z
      simp only [layer,pair,mem_insert,mem_singleton] at now
      apply a.2.1 _ h.1 _ b
      unfold touches;grind
    simpa only [project,if_neg ne] using now
  | succ n ih =>
    obtain ⟨p,k,v⟩ := (fromNearby (a.remains h).1).mp now
    exact (fromNearby a.1).mpr ⟨_,ih k,edgeBefore sound a h v⟩

/-- The new product is the sole exception. -/
theorem noCloser {f : Call H} (sound : Sound s) (a : Settling s)
    (h : Ready s e) (b : f ∈ s.calls) (n : ℕ) (ne : child e ≠ x)
    (now : x ∈ layer (act s e) f n) : x ∈ layer s f n := by
  simpa only [project,if_neg ne.symm] using projectLayer sound a h b n now

def seesAt (s : Scene H) (n : ℕ) (e : Call H) :=
  child e ∈ s.here → child e ∈ layer s e n

instance (s : Scene H) (n : ℕ) (e : Call H) : Decidable (seesAt s n e) := by
  unfold seesAt;infer_instance

def usesAt (s : Scene H) (n : ℕ) : Script H → Prop
  | [] => True
  | f::l => seesAt s n f ∧ usesAt (act s f) n l

theorem directOnly (h : Local s l) : usesAt s 1 l ↔ VisiblePath s l := by
  induction l generalizing s with
  | nil => exact Iff.rfl
  | cons f l ih =>
    rw [usesAt,VisiblePath,ih h.2,Visible,imp_iff_right h.1.2]
    rfl

def blocked (s : Scene H) (n : ℕ) (x : H) :=
  x ∈ s.here ∧ (serving s x).Nonempty ∧ ∀ f ∈ serving s x, x ∉ layer s f n

instance (s : Scene H) (n : ℕ) (x : H) : Decidable (blocked s n x) := by
  unfold blocked;infer_instance

end Composite.Ties.Returns
