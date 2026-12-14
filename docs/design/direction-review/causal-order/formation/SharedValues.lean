import InputWidth

/-!
# SharedValues: Local Value-Based Input Merging for a Fixed Run

Given a formation diagram `D : Diagram P M` and a fixed assignment `x : M → V`, `D.byValue x`
merges ports of each occurrence `m` that read the same value under `x` onto a single chosen
existing prerequisite of `m` carrying that value.

- **Local per-step preservation for fixed `x`:** every port of `m` still reads the same value
  under `x` (`Diagram.byValue_inputs`), two ports of `m` share a source node in `D.byValue x`
  if and only if their original sources carry the same `x`-value (`Diagram.byValue_eq_iff`), no
  new prerequisite edges are added (`Diagram.byValue_earlier`, hence `Diagram.byValue_wf`), and
  `x` is an `R`-run of `D.byValue x` if and only if `x` is an `R`-run of `D`
  (`Diagram.byValue_runs_iff`).
- **Width collapse at arbitrary `k : Nat`:** without assuming finiteness of `P (D.op m)`, the
  number of distinct source nodes wired into `m` in `D.byValue x` is at most `k` if and only if
  the number of distinct input values supplied to `m` in `D` under `x` is at most `k`
  (`Diagram.byValue_width_iff`).
- **Scope:** merging is performed locally within each step according to the fixed valuation `x`.
  This preserves the diagram condition for that fixed `x`, and does *not* claim preservation of
  other runs, suitability for future uses or extensions, or actual authority to rewire `D`.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

variable {S V M : Type u} {P : S → Type u} {R : Law P V} {D : Diagram P M} {x : M → V}

private noncomputable def pick (D : Diagram P M) (x : M → V) (m : M) (v : V) : M :=
  open Classical in
  if h : ∃ i : P (D.op m), x (D.src m i) = v then
    D.src m (Classical.choose h)
  else
    D.root

private theorem pick_spec (D : Diagram P M) (x : M → V) (m : M) (v : V)
    (h : ∃ i : P (D.op m), x (D.src m i) = v) :
    ∃ j : P (D.op m), pick D x m v = D.src m j ∧ x (pick D x m v) = v := by
  have hpick : pick D x m v = D.src m (Classical.choose h) := by
    unfold pick
    rw [dif_pos h]
  refine ⟨Classical.choose h, hpick, ?_⟩
  rw [hpick]
  exact Classical.choose_spec h

/-- Locally rewire each node `m` of `D` so that ports reading the same value under the fixed
assignment `x` share a single existing prerequisite of `m` carrying that value. -/
noncomputable def Diagram.byValue (D : Diagram P M) (x : M → V) : Diagram P M :=
  { D with src := fun m i => pick D x m (x (D.src m i)) }

/-- Merging equal-valued inputs at `m` preserves the `x`-value read at every port of `m`. -/
theorem Diagram.byValue_inputs (D : Diagram P M) (x : M → V) (m : M) (i : P (D.op m)) :
    x ((D.byValue x).src m i) = x (D.src m i) := by
  rcases pick_spec D x m (x (D.src m i)) ⟨i, rfl⟩ with ⟨_, _, hv⟩
  exact hv

/-- Two ports of `m` read the same source node in `D.byValue x` if and only if their original
sources in `D` carry the same value under `x`. -/
theorem Diagram.byValue_eq_iff (D : Diagram P M) (x : M → V) (m : M) (i j : P (D.op m)) :
    (D.byValue x).src m i = (D.byValue x).src m j ↔ x (D.src m i) = x (D.src m j) :=
  ⟨fun h => ((D.byValue_inputs x m i).symm.trans (congrArg x h)).trans (D.byValue_inputs x m j),
   fun h => congrArg (pick D x m) h⟩

/-- Every immediate prerequisite edge of `D.byValue x` was already an immediate prerequisite edge
of `D`. -/
theorem Diagram.byValue_earlier (D : Diagram P M) (x : M → V) {m n : M} :
    (D.byValue x).Earlier m n → D.Earlier m n := by
  rintro ⟨i, rfl⟩
  rcases pick_spec D x n (x (D.src n i)) ⟨i, rfl⟩ with ⟨j, hj, _⟩
  exact ⟨j, hj.symm⟩

/-- Well-foundedness of `D.Earlier` is preserved by `D.byValue x`. -/
theorem Diagram.byValue_wf (D : Diagram P M) (x : M → V) (hw : WellFounded D.Earlier) :
    WellFounded (D.byValue x).Earlier :=
  Subrelation.wf (by intro _ _ h; exact D.byValue_earlier x h) hw

/-- The fixed assignment `x` is a valid `R`-run of `D.byValue x` if and only if it is a valid
`R`-run of `D`. -/
theorem Diagram.byValue_runs_iff (D : Diagram P M) (x : M → V) (R : Law P V) :
    (D.byValue x).Runs R x ↔ D.Runs R x := by
  have hstep : ∀ m,
      R (D.op m) (fun i => x ((D.byValue x).src m i)) (x m) =
        R (D.op m) (fun i => x (D.src m i)) (x m) := fun m =>
    congrArg (fun f => R (D.op m) f (x m)) (funext (D.byValue_inputs x m))
  exact ⟨fun h m => (hstep m).mp (h m), fun h m => (hstep m).mpr (h m)⟩

/-- For any `k : Nat` (without finiteness on `P (D.op m)`), node `m` has at most `k` distinct
source nodes in `D.byValue x` if and only if it receives at most `k` distinct input values
under `x` in `D`. -/
theorem Diagram.byValue_width_iff (D : Diagram P M) (x : M → V) (m : M) (k : Nat) :
    AtMostInputs k ((D.byValue x).src m) ↔ AtMostInputs k (fun i => x (D.src m i)) :=
  ⟨fun h =>
      (congrArg (fun g : P (D.op m) → V => AtMostInputs k g)
        (funext (D.byValue_inputs x m))).mp (h.map x),
   fun h => h.map (pick D x m)⟩

end Intrinsic.Formation
