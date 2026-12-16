import SharedChoice
import FeedbackExecution
import FiniteFeedback

/-!
# WorkingRule: Operational Finite-Signal Execution on a Causal Basis

Connects the mathematical existence of an anonymous local-feedback controller over `shared H`
with step-by-step operational execution using only finitely many signal values, even in an
infinite event world:
- `Realized` packages a finite-carrier signal machine whose operational step relation `Action`
  and reachable states under `running` match `gated H b` paired with the exact past record
  `record H v`.
- `Basis` collects the full causal histories (including the endpoints themselves) of the two
  mutually exclusive candidate actions `a`, `b` and the two evidence events `q`, `s`.
- `basis_exists` constructs a finite list witnessing `Basis` from `seen_list`.
- `Basis.covers` shows that under `SharedInputs H a b q s`, any `Basis` list satisfies
  `Covers I (shared H) (fun d => ¬EitherAct a b d)`.
- `realize_on_basis` compiles any `Feedback` controller on `shared H` into an operational
  `Realized` execution with at most `ys.length + 1` signal values.
- Scope limit: this connects existence of a dynamic local-feedback controller to step-by-step
  finite-signal execution; it does not claim that an agent has learned the update or decision
  table.
-/

set_option autoImplicit false

namespace Intrinsic.Repair

open Intrinsic.System

universe u

variable {S E : Type u} {D : System S} {H : Presentation D E}

/-- Operational realization of a local-feedback gate `b` using at most `n` distinct signal
values, with exact one-step and reachability correspondence between `running` and `gated H b`. -/
def Realized (I : Feed H) (C : E → E → Prop) (free : E → Prop)
    (b : S → E → Prop) (n : Nat) : Prop :=
  ∃ (V : Type u) (up : (V → Prop) → V) (test : V → (V → Prop) → Prop) (v : E → V),
    Signals I up v ∧ (∃ xs : List V, xs.length ≤ n ∧ ∀ m, m ∈ xs) ∧
    (∀ x e y r, Action I C up test free x (record H v x) e y r ↔
      AddsOne H e x y ∧ b x e ∧ r = record H v y) ∧
    (∀ y r, (running I C up test free).Reach (running I C up test free).root (y, r) ↔
      (gated H b).Reach D.root y ∧ r = record H v y)

/-- Finite causal basis collecting the full past histories (including endpoints) of the two
mutually exclusive actions `a`, `b` and the two evidence events `q`, `s`. -/
def Basis (H : Presentation D E) (a b q s : E) (ys : List E) : Prop :=
  ∀ d, d ∈ ys ↔ H.seen (H.origin a) d ∨ H.seen (H.origin b) d ∨
    H.seen (H.origin q) d ∨ H.seen (H.origin s) d

/-- Every quadruple `(a, b, q, s)` admits a finite causal basis list. -/
theorem basis_exists (H : Presentation D E) (a b q s : E) :
    ∃ ys, Basis H a b q s ys := by
  rcases seen_list H (H.origin a) with ⟨la, hla⟩
  rcases seen_list H (H.origin b) with ⟨lb, hlb⟩
  rcases seen_list H (H.origin q) with ⟨lq, hlq⟩
  rcases seen_list H (H.origin s) with ⟨ls, hls⟩
  refine ⟨la ++ (lb ++ (lq ++ ls)), fun d => ?_⟩
  rw [List.mem_append, List.mem_append, List.mem_append, hla d, hlb d, hlq d, hls d]

variable {I : Feed H} {a b q s : E} {ys : List E}

/-- Under `SharedInputs H a b q s`, any causal basis for `(a, b, q, s)` covers all feed inputs,
both controlled sites `a` and `b`, and all `shared H` visibility sources into them. -/
theorem Basis.covers (h : Basis H a b q s ys) (I : Feed H) (board : SharedInputs H a b q s) :
    Covers I (shared H) (fun d => ¬EitherAct a b d) ys where
  down := by
    intro e he d hde
    have hprec : H.net.prec d e := I.earlier hde
    refine (h d).mpr ?_
    rcases (h e).mp he with ha | hb | hq | hs
    · exact Or.inl (H.down (H.origin a) hprec ha)
    · exact Or.inr (Or.inl (H.down (H.origin b) hprec hb))
    · exact Or.inr (Or.inr (Or.inl (H.down (H.origin q) hprec hq)))
    · exact Or.inr (Or.inr (Or.inr (H.down (H.origin s) hprec hs)))
  site := by
    intro e hne
    refine (h e).mpr ?_
    rcases Classical.byContradiction hne with rfl | rfl
    · exact Or.inl (H.seen_origin_self _)
    · exact Or.inr (Or.inl (H.seen_origin_self _))
  sources := by
    intro e hne d hde
    have he : EitherAct a b e := Classical.byContradiction hne
    refine (h d).mpr ?_
    by_cases hd : EitherAct a b d
    · rcases hd with rfl | rfl
      · exact Or.inl (H.seen_origin_self _)
      · exact Or.inr (Or.inl (H.seen_origin_self _))
    · rcases (board e he d hd).mp hde with rfl | rfl
      · exact Or.inr (Or.inr (Or.inl (H.seen_origin_self _)))
      · exact Or.inr (Or.inr (Or.inr (H.seen_origin_self _)))

/-- Any local-feedback controller over `shared H` admits an operational finite-signal execution
using at most `ys.length + 1` signal values over a causal basis `ys`. -/
theorem realize_on_basis (h : Basis H a b q s ys) (board : SharedInputs H a b q s)
    {gate : S → E → Prop} (fb : Feedback I (shared H) (fun d => ¬EitherAct a b d) gate) :
    Realized I (shared H) (fun d => ¬EitherAct a b d) gate (ys.length + 1) := by
  rcases (finite_feedback_iff (Basis.covers h I board)).mp fb with
    ⟨V, up, test, v, hsig, hgate, hsize⟩
  exact ⟨V, up, test, v, hsig, hsize, action_iff hsig hgate, running_root_iff hsig hgate⟩

end Intrinsic.Repair
