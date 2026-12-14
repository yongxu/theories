import MissingEvidence
import Spread

/-! When the terminal evidence may be absent at arbitrary f places,
the effect of a difference must first spread beyond those places. -/
set_option autoImplicit false
namespace InTime.Spread
open Missing
variable {I V : Type} [Fintype I] [DecidableEq V] {W A : Type*}

def upTo (f : ℕ) (lost : I → Prop) := ∃ s : Finset I, s.card ≤ f ∧ lost = fun i => i ∈ s

omit [Fintype I] in
theorem mayHide (z : Finset I) {f : ℕ} (size : z.card ≤ f) : upTo f (fun i => i ∈ z) :=
  ⟨z,size,rfl⟩

theorem cannotHide {see : W → I → V} {ok : W → A → Prop} {f : ℕ}
    (can : possible see (upTo f) ok) {w u : W}
    (conflict : ∀ a, ok w a → ok u a → False) : f < (changed (see w) (see u)).card := by
  obtain ⟨act, works⟩ := can
  by_contra! small
  have allowed := mayHide _ small
  have sameData : erase (fun i => i ∈ changed (see w) (see u)) (see w) =
      erase (fun i => i ∈ changed (see w) (see u)) (see u) :=
    same.mpr ⟨rfl, fun i visible => by
      by_contra bad
      exact visible (mem_changed.mpr bad)⟩
  have yes := works w _ allowed
  rw [sameData] at yes
  exact conflict _ yes (works u _ allowed)

/-- No fixed number of sites, values, histories or required results.
The joint reader gets exactly the reports not lost, with their positions. -/
theorem distance [Nonempty A] (see : W → I → V) (result : W → A) (f : ℕ) :
    possible see (upTo f) (fun w a => a = result w) ↔
    ∀ w u, result w ≠ result u → f < (changed (see w) (see u)).card := by
  classical
  constructor
  · exact fun can w u ne => cannotHide can (fun _ h k => ne (h.symm.trans k))
  · intro h
    rw [recovery]
    rintro w u ne _ ⟨z, size, rfl⟩
    by_contra! miss
    have sub : changed (see w) (see u) ⊆ z := by
      intro i hi
      by_contra absent
      exact (mem_changed.mp hi) (miss i absent)
    exact (h w u ne).not_ge ((Finset.card_le_card sub).trans size)

variable [DecidableEq I]

/-- A single new difference, arbitrary previously correlated background,
one common serial contact schedule. Each site can carry its whole memory. -/
theorem atLeast (L : List (Contact I V)) (initial : W → I → V)
    {ok : W → A → Prop} {f : ℕ} {w u : W}
    (one : (changed (initial w) (initial u)).card ≤ 1)
    (conflict : ∀ a, ok w a → ok u a → False)
    (can : possible (fun p => run L (initial p)) (upTo f) ok) : f ≤ L.length := by
  have needed := cannotHide can conflict
  have cap := spreadBound L (initial w) (initial u)
  exact Nat.le_of_lt_succ (by omega)

end InTime.Spread
