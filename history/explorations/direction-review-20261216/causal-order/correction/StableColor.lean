import ReplayOrbit

set_option autoImplicit false

namespace Intrinsic.Repair.Receipt

universe u

variable {M V C : Type u} {B : Type}

/-- A state `v` has a stable color under finite replay of `ls` if every state reachable from `v`
can still reach some state with the same color as `v`. -/
def StableAt (step : M → V → V) (ls : List M) (color : V → C) (v : V) : Prop :=
  ∀ w, Echoes step ls v w → ∃ t, Echoes step ls w t ∧ color t = color v

private theorem stable_exists_of_cover (step : M → V → V) (ls : List M) (color : V → C)
    (xs : List C) (v : V) (hcov : ∀ w, Echoes step ls v w → color w ∈ xs) :
    ∃ w, Echoes step ls v w ∧ StableAt step ls color w := by
  induction xs generalizing v with
  | nil =>
    cases hcov v (Echoes.same v)
  | cons a xs ih =>
    by_cases ha : ∀ w, Echoes step ls v w → ∃ t, Echoes step ls w t ∧ color t = a
    · rcases ha v (Echoes.same v) with ⟨t, hvt, hct⟩
      refine ⟨t, hvt, fun w htw => ?_⟩
      rcases ha w (hvt.trans htw) with ⟨u, hwu, hcu⟩
      exact ⟨u, hwu, hcu.trans hct.symm⟩
    · have hnot : ∃ w, Echoes step ls v w ∧ ∀ t, Echoes step ls w t → color t ≠ a := by
        apply Classical.byContradiction
        intro h
        apply ha
        intro w hvw
        apply Classical.byContradiction
        intro hno
        exact h ⟨w, hvw, fun t hwt hct => hno ⟨t, hwt, hct⟩⟩
      rcases hnot with ⟨w, hvw, hnoa⟩
      have hcov' : ∀ u, Echoes step ls w u → color u ∈ xs := by
        intro u hwu
        rcases List.mem_cons.mp (hcov u (hvw.trans hwu)) with hEq | hmem
        · exact absurd hEq (hnoa u hwu)
        · exact hmem
      rcases ih w hcov' with ⟨u, hwu, hst⟩
      exact ⟨u, hvw.trans hwu, hst⟩

/-- Over any state space (possibly infinite and without returning states), finite replay of `ls`
from any state can reach a state with a stable color whenever the color space is finite. -/
theorem stable_exists (step : M → V → V) (ls : List M) (color : V → C)
    (fin : FinitePred (fun _ : C => True)) (v : V) :
    ∃ w, Echoes step ls v w ∧ StableAt step ls color w := by
  rcases fin with ⟨xs, hxs⟩
  exact stable_exists_of_cover step ls color xs v (fun w _ => hxs (color w) trivial)

/-- A chosen color-stable state reachable from `v` under finite replay of `ls`. -/
noncomputable def normalize (step : M → V → V) (ls : List M) (color : V → C)
    (fin : FinitePred (fun _ : C => True)) (v : V) : V :=
  Classical.choose (stable_exists step ls color fin v)

/-- Specification of `normalize`: it is reachable from `v` and has a stable color under `ls`. -/
theorem normalize_spec (step : M → V → V) (ls : List M) (color : V → C)
    (fin : FinitePred (fun _ : C => True)) (v : V) :
    Echoes step ls v (normalize step ls color fin v) ∧
    StableAt step ls color (normalize step ls color fin v) :=
  Classical.choose_spec (stable_exists step ls color fin v)

/-- After stepping from a color-stable state `v` by a recorded message `m ∈ ls`, finite replay can
restore both the color of `v` and color-stability. -/
theorem StableAt.again {step : M → V → V} {ls : List M} {color : V → C} {v : V}
    (stable : StableAt step ls color v) (m : M) (hm : m ∈ ls) :
    ∃ w, Echoes step ls (step m v) w ∧ color w = color v ∧ StableAt step ls color w := by
  have hx : Echoes step ls v (step m v) := Echoes.add (Echoes.same v) hm
  rcases stable (step m v) hx with ⟨w, hmw, hcw⟩
  refine ⟨w, hmw, hcw, fun t hwt => ?_⟩
  rcases stable t ((hx.trans hmw).trans hwt) with ⟨u, htu, hcu⟩
  exact ⟨u, htu, hcu.trans hcw.symm⟩

private theorem echoes_nil_eq {step : M → V → V} {v w : V}
    (h : Echoes step [] v w) : w = v := by
  cases h with
  | same => rfl
  | add _ hm => cases hm

/-- Normalizing under an empty recorded message list leaves the state unchanged. -/
theorem normalized_empty {color : V → C} (step : M → V → V)
    (fin : FinitePred (fun _ : C => True)) (v : V) :
    normalize step [] color fin v = v :=
  echoes_nil_eq (normalize_spec step [] color fin v).1

end Intrinsic.Repair.Receipt
