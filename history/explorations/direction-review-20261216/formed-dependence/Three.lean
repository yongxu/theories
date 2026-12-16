import Contact
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Fin

namespace Contact

variable {G I : Type*} [Group G] [DecidableEq I]

/-- A uniform change of coordinates transports every subsequent encounter,
including encounters in the reverse direction. -/
theorem covariance (r g x : G) :
    carry r (carry g x) = carry (carry r g) (carry r x) := by
  unfold carry
  group

theorem relabel_step (s : I → G) (i : I) (r g : G) :
    carry r ∘ update s i g = update (carry r ∘ s) i (carry r g) := by
  funext k
  by_cases e : k = i
  · subst k; simp [update, covariance r g]
  · simp [update, e]

theorem relabel {s t : I → G} (h : Reach s t) (r : G) :
    Reach (carry r ∘ s) (carry r ∘ t) := by
  induction h with
  | start => exact .start
  | @step u _ i j g dir ih =>
    rw [relabel_step]
    apply Reach.step ih i j
    rcases dir with e | e
    · exact .inl (congrArg (carry r) e)
    · right
      simp only [e, Function.comp_apply, carry]
      group

theorem relabel_iff (s t : I → G) (r : G) :
    Reach (carry r ∘ s) (carry r ∘ t) ↔ Reach s t := by
  refine ⟨fun h => ?_, fun h => relabel h r⟩
  have norm (u : I → G) : carry r⁻¹ ∘ carry r ∘ u = u := funext fun k => undo r (u k)
  simpa only [norm] using relabel h r⁻¹

theorem same_edge (r a b : G) :
    Commute (carry r a) (carry r b) ↔ Commute a b := by
  rw [move_test, undo]

namespace Three
open Equiv
abbrev M := Fin 6
abbrev Op := Perm M

def a : Op := swap 0 1
def c : Op := swap 2 3
def together : Op := swap 1 2 * swap 4 5
def apart : Op := swap 1 4 * swap 2 5

inductive Site | left | middle | right deriving DecidableEq
open Site

def setup (b : Op) : Site → Op
  | left => a
  | middle => b
  | right => c

/-- Delete any one site. On the two that remain the initial operations agree up
to one simultaneous permutation. The permutation can depend on which site is gone. -/
theorem pairwise (absent : Site) :
    ∃ r : Op, ∀ k, k ≠ absent → carry r (setup together k) = setup apart k := by
  cases absent
  · refine ⟨swap 1 5, ?_⟩
    intro k ne
    cases k
    · exact (ne rfl).elim
    all_goals apply Equiv.ext; intro i; fin_cases i <;> rfl
  · refine ⟨1, ?_⟩
    intro k ne
    cases k
    · rfl
    · exact (ne rfl).elim
    · rfl
  · refine ⟨swap 2 4, ?_⟩
    intro k ne
    cases k
    · apply Equiv.ext; intro i; fin_cases i <;> rfl
    · apply Equiv.ext; intro i; fin_cases i <;> rfl
    · exact (ne rfl).elim

theorem two_site_experiments (absent : Site) :
    ∃ r : Op, ∀ t : {k : Site // k ≠ absent} → Op,
      Reach (fun k => setup together k.val) t ↔
      Reach (fun k => setup apart k.val) (carry r ∘ t) := by
  obtain ⟨r, hr⟩ := pairwise absent
  refine ⟨r, fun t => ?_⟩
  have h : (fun k : {k : Site // k ≠ absent} => setup apart k.val) =
      carry r ∘ (fun k => setup together k.val) := funext fun k => (hr _ k.property).symm
  rw [h, relabel_iff]

theorem initial : Commute a c ∧ ¬Commute a together ∧ ¬Commute together c := by
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · change a * c = c * a
    apply Equiv.ext; intro i; fin_cases i <;> rfl
  · exact (by decide : (1 : M) ≠ 2) (congrArg (fun p : Op => p 0) h.eq)
  · exact (by decide : (2 : M) ≠ 3) (congrArg (fun p : Op => p 1) h.eq)

theorem changed : carry together a = (swap 0 2 : Op) ∧
    carry (carry together a) c = (swap 0 3 : Op) := by
  have h : carry together a = (swap 0 2 : Op) := (swap_apply_apply together 0 1).symm
  exact ⟨h, (swap_apply_apply (carry together a) 2 3).symm⟩

theorem born : ¬Commute (carry together a) c := by
  intro h
  exact (by decide : (2 : M) ≠ 3) (congrArg (fun p : Op => p 0) h.eq)

theorem one_encounter :
    ∃ t, Reach (setup together) t ∧ ¬Commute (t left) (t right) := by
  refine ⟨_, Reach.step .start left middle (.inl rfl), ?_⟩
  simpa [update, setup] using born

/-- In the other setup, every operation preserves the block {0,1,4}.
Every descendant of c fixes that entire block, and every descendant of a
commutes with every operation fixing the block. -/
def fixes (p : Op) := p 0 = 0 ∧ p 1 = 1 ∧ p 4 = 4

theorem fixes_iff (g v : Op) (k : M) :
    carry g v k = k ↔ v (g⁻¹ k) = g⁻¹ k := by
  change g (v (g⁻¹ k)) = k ↔ _
  exact g.apply_eq_iff_eq_symm_apply

theorem stable (k : Site) : Stable fixes (setup apart k) := by
  intro v
  unfold fixes
  simp only [fixes_iff]
  cases k
  · exact ⟨fun h => ⟨h.2.1, h.1, h.2.2⟩, fun h => ⟨h.2.1, h.1, h.2.2⟩⟩
  · exact ⟨fun h => ⟨h.1, h.2.2, h.2.1⟩, fun h => ⟨h.1, h.2.2, h.2.1⟩⟩
  · exact Iff.rfl

theorem separated (t : Site → Op) (h : Reach (setup apart) t) : Commute (t left) (t right) := by
  refine blocked h stable ?_ ⟨rfl, rfl, rfl⟩
  intro v hv
  change swap (0 : M) 1 * v = v * swap 0 1
  rw [mul_swap_eq_swap_mul, hv.1, hv.2.1]

end Three
end Contact
