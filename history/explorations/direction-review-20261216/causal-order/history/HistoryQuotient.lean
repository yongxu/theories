import HistoryMerges
import Multiplicity
import Rigidity

set_option autoImplicit false

namespace Intrinsic.System

universe u v

variable {S : Type u}

/-!
Readout-level theorems on the reachable history tree `D.history` for endpoint-reading exact
quotients `D.history.Exact D.EndQuery q` (which constrain quotients of `D.history` itself rather
than commuting squares of `D`). Under `D.Laws`, a coarsest exact quotient exists iff `D.AtMostTwo`,
and `endpoint` is exact iff it is injective. Without assuming `D.Laws`, any root- and
step-preserving, endpoint-respecting map `q : D.History → X` into a `Laws` target with `SquareLift`
is injective, so `D.history.image q` satisfies `Laws` iff `q` is injective.
-/

/-- Under `law : D.Laws`, there exists a coarsest exact quotient readout
`(X : Type u, q : D.History → X)` for `(D.history, D.EndQuery)`—meaning `q` is exact and every
exact quotient `p : D.History → Y` (`Y : Type u`) admits a unique factor map `r : Y → X` with
`∀ h, r (p h) = q h`—if and only if `D.AtMostTwo` holds. General `Exact` here does not require
`D.history.image q` to satisfy `Laws`, and constrains quotients of the tree `D.history` rather
than commuting-square-preserving quotients of `D`. -/
theorem history_coarsest_exact_iff (D : System S) (law : D.Laws) :
    (∃ (X : Type u) (q : D.History → X),
      D.history.Exact D.EndQuery q ∧
      ∀ (Y : Type u) (p : D.History → Y), D.history.Exact D.EndQuery p →
        ∃ r : Y → X, (∀ h, r (p h) = q h) ∧
          ∀ r' : Y → X, (∀ h, r' (p h) = q h) → r' = r) ↔ D.AtMostTwo := by
  rw [D.history.exists_coarsest_exact_iff D.EndQuery,
      ← D.history.coarsest_iff (D.history.observe D.EndQuery) D.history.Detour,
      D.history_coarsest_iff_transitive law,
      D.compatible_transitive_iff law]

/-- Under `law : D.Laws`, the endpoint readout `endpoint : D.History → S` is an exact quotient for
`(D.history, D.EndQuery)` if and only if `endpoint` is injective on all pairs `p, q : D.History`. -/
theorem endpoint_exact_iff (D : System S) (law : D.Laws) :
    D.history.Exact D.EndQuery (endpoint (D := D)) ↔
      (∀ ⦃p q : D.History⦄, endpoint p = endpoint q → p = q) := by
  have honto : ∀ s : S, ∃ h : D.History, endpoint h = s := fun s =>
    let ⟨h, _, hh⟩ := (D.history_reach_iff D.history.root s).mp (law.rooted s)
    ⟨h, hh⟩
  rw [D.history.exact_iff_valid D.EndQuery (endpoint (D := D)) honto,
      D.history_valid_iff law,
      D.endpoint_compatible_iff law]
  have he : Equivalence (fun p q : D.History => endpoint p = endpoint q) :=
    ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
  have hmatch : Matches D.history.step (fun p q : D.History => endpoint p = endpoint q) := by
    intro p q hpq z hpz
    rcases history_step_lift_unique q (hpq ▸ history_step_proj hpz) with ⟨w, hqw, hendw, _⟩
    exact ⟨w, hqw, hendw.symm⟩
  exact ⟨fun h => h.2.2, fun h => ⟨he, hmatch, h⟩⟩

/-- Without assuming `D.Laws`, surjectivity, forward step lifting, or `Exact`: for an arbitrary
transition system `D : System S`, target `T : System X` (`X : Type v`) satisfying `T.Laws`, and
root- and step-preserving map `q : D.History → X` with `D.history.SquareLift T q`, if `q`
determines `endpoint` (`∀ ⦃h k⦄, q h = q k → endpoint h = endpoint k`), then `q` is injective on
all `h, k : D.History`. -/
theorem history_injective_of_squareLift (D : System S) {X : Type v} {T : System X}
    {q : D.History → X} (law : T.Laws) (root : q D.history.root = T.root)
    (send : D.history.Sends T q) (lift : D.history.SquareLift T q)
    (hend : ∀ ⦃h k⦄, q h = q k → endpoint h = endpoint k) :
    ∀ ⦃h k⦄, q h = q k → h = k := by
  intro h
  induction D.history_laws.rooted h with
  | refl =>
    intro k hqk
    rcases history_root_or_step k with rfl | ⟨b, hbk⟩
    · rfl
    · have hstep : T.step (q b) T.root :=
        (hqk.symm.trans root) ▸ send hbk
      exact False.elim (law.no_return hstep (law.rooted (q b)))
  | @tail a h _ hah ih =>
    intro k hqk
    rcases history_root_or_step k with rfl | ⟨b, hbk⟩
    · have hstep : T.step (q a) T.root :=
        (hqk.trans root) ▸ send hah
      exact False.elim (law.no_return hstep (law.rooted (q a)))
    · have hstep : T.step (q b) (q h) := hqk.symm ▸ send hbk
      rcases backward_step_lift D.history_laws.rooted law root send lift h (q b) hstep with
        ⟨b', hb'h, hqb'⟩
      rcases history_step_pred_unique hah hb'h with rfl
      rcases ih hqb' with rfl
      exact history_eq_of_past_eq (hend hqk) (hah.2.trans hbk.2.symm)

/-- Boundary theorem without assuming `D.Laws`: for an arbitrary transition system `D : System S`,
an arbitrary target universe `X : Type v`, and any exact quotient readout `q : D.History → X`
satisfying `hq : D.history.Exact D.EndQuery q`, the image transition system `D.history.image q`
satisfies `Laws` (equivalently, admits a finite-event accumulation presentation) if and only if
`q` is injective on all `h, k : D.History`. In contrast with `history_coarsest_exact_iff`, where
general `Exact` does not impose `Laws` on the quotient, demanding `Laws` on the quotient forbids
every nontrivial merge of histories. -/
theorem history_exact_image_laws_iff (D : System S) {X : Type v} {q : D.History → X}
    (hq : D.history.Exact D.EndQuery q) :
    (D.history.image q).Laws ↔ ∀ ⦃h k : D.History⦄, q h = q k → h = k := by
  constructor
  · intro hL
    rcases hq.read with ⟨G, hG⟩
    have hend : ∀ ⦃h k : D.History⦄, q h = q k → endpoint h = endpoint k := by
      intro h k hqk
      have h1 := hG.1 (endpoint k) h
      rw [hqk] at h1
      exact h1.mp ((hG.1 (endpoint k) k).mpr rfl)
    exact D.history_injective_of_squareLift hL rfl (D.history.sends_image q) hq.restore hend
  · intro hinj
    let rep : X → D.History := fun x => Classical.choose (hq.onto x)
    have hrep : ∀ h : D.History, rep (q h) = h := fun h =>
      hinj (Classical.choose_spec (hq.onto (q h)))
    refine laws_of_rank_unique_pred (D.history.image q) ?_ (fun x => (rep x).val.2.length) ?_ ?_
    · intro x
      rcases hq.onto x with ⟨h, rfl⟩
      exact (D.history.sends_image q).reach (D.history_laws.rooted h)
    · rintro _ _ ⟨a, b, rfl, hab, rfl⟩
      dsimp only
      rw [hrep a, hrep b, hab.2, List.length_cons]
    · rintro _ _ _ ⟨a₁, b₁, rfl, h₁, hb₁⟩ ⟨a₂, b₂, rfl, h₂, hb₂⟩
      rcases hinj (hb₁.trans hb₂.symm) with rfl
      exact congrArg q (history_step_pred_unique h₁ h₂)

end Intrinsic.System
