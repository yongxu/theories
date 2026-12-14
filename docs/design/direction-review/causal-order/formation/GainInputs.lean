import GainEnds
import AvailableInputs

/-!
# GainInputs: Finite-Hull Bases and Mandatory Reading of First-Gain Endpoints

This module links finite value-use (`HasFiniteUse R a`) on the law side to
finite-basis first gains (`HasFiniteBasis` / `FirstGain`) on a well-founded
diagram `D`:

- Whenever `a` only needs a finite (`Covered`) subset of reachable input values
  (`HasFiniteUse R a`), any downward-closed region `C` supporting `a` admits a
  finite list `L ⊆ C` whose downward-closed hull `Hull D A L` already supports
  `a` along the same run (`HasFiniteUse.basis_in_run`). This yields
  `HasFiniteBasis` both for existential runs (`HasFiniteUse.basis`) and for a
  fixed actual run `x` (`HasFiniteUse.fixed_basis`).
- At any `FirstGain`, every newly added maximal node (`Last D C n ∧ ¬ A n`)
  must actually be read by every successful wiring `s : P a → M` of `a`
  (`FirstGain.all_wirings_read_last`, and `FirstGain.fixed_wirings_read_last`
  for a fixed run `x`). No fixed input port is pre-assigned to any endpoint,
  and no external query or clock is presupposed.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

variable {S M V : Type u} {P : S → Type u} {R : Law P V} {D : Diagram P M} {a : S}
  {A B C : M → Prop} {x : M → V}

private theorem choose_present_list {Y : V → Prop}
    (hsub : ∀ v, Y v → Present x C v) (l : List V) :
    ∃ L : List M, (∀ m, m ∈ L → C m) ∧ ∀ v, v ∈ l → Y v → ∃ m, m ∈ L ∧ x m = v := by
  induction l with
  | nil =>
    exact ⟨[], (fun _ h => by cases h), (fun _ h _ => by cases h)⟩
  | cons v tl ih =>
    rcases ih with ⟨L, hLC, hLtl⟩
    by_cases hv : Y v
    · rcases hsub v hv with ⟨m₀, hm₀C, hm₀x⟩
      refine ⟨m₀ :: L, ?_, ?_⟩
      · intro m hm
        cases hm with
        | head => exact hm₀C
        | tail _ hmtl => exact hLC m hmtl
      · intro w hw hwY
        cases hw with
        | head => exact ⟨m₀, List.Mem.head L, hm₀x⟩
        | tail _ hwtl =>
          rcases hLtl w hwtl hwY with ⟨m, hmL, hmx⟩
          exact ⟨m, List.Mem.tail m₀ hmL, hmx⟩
    · refine ⟨L, hLC, ?_⟩
      intro w hw hwY
      cases hw with
      | head => exact absurd hwY hv
      | tail _ hwtl => exact hLtl w hwtl hwY

/-- Under `HasFiniteUse R a`, any run `x` on a downward-closed subset `C` of a
well-founded diagram that enables `a` already enables `a` on the hull `Hull D A L`
of some finite list `L ⊆ C`. -/
theorem HasFiniteUse.basis_in_run (hf : HasFiniteUse R a) (hw : WellFounded D.Earlier)
    (hC : D.Closed C) (hx : D.RunsOn R C x) (h : CanUseValues R a (Present x C)) (A : M → Prop) :
    ∃ L : List M, (∀ m, m ∈ L → C m) ∧ CanUseValues R a (Present x (Hull D A L)) := by
  rcases hf (Present x C) (fun _ hv => present_reachable hw hC hx hv) h with
    ⟨Y, hsub, ⟨l, hl⟩, hY⟩
  rcases choose_present_list hsub l with ⟨L, hLC, hL⟩
  refine ⟨L, hLC, CanUseValues.mono hY fun v hv => ?_⟩
  rcases hL v (hl v hv) hv with ⟨m, hmL, hmx⟩
  exact ⟨m, hull_mem D A hmL, hmx⟩

/-- Finite value-use `HasFiniteUse R a` induces a finite-hull basis for
`CanUseOn D R a` between any `A` and `B` on a well-founded diagram `D`. -/
theorem HasFiniteUse.basis (hf : HasFiniteUse R a) (hw : WellFounded D.Earlier) (A B : M → Prop) :
    HasFiniteBasis D A B (CanUseOn D R a) := by
  intro C hC hAC _ hCan
  rcases hCan with ⟨x, hx, huse⟩
  rcases hf.basis_in_run hw hC hx huse A with ⟨L, hLC, hHull⟩
  refine ⟨L, hLC, x, ?_, hHull⟩
  intro m hm
  exact hx m (hull_subset hC hAC hLC m hm)

/-- Along a fixed actual run `x` on `B`, `HasFiniteUse R a` induces a
finite-hull basis for enabling `a` from values present under `x`. -/
theorem HasFiniteUse.fixed_basis (hf : HasFiniteUse R a) (hw : WellFounded D.Earlier)
    (hx : D.RunsOn R B x) (A : M → Prop) :
    HasFiniteBasis D A B (fun C => CanUseValues R a (Present x C)) := by
  intro C hC _ hCB huse
  exact hf.basis_in_run hw hC (fun m hm => hx m (hCB m hm)) huse A

private theorem wiring_reads_of_not_canUse_without {n : M} {s : P a → M}
    (hno : ¬ CanUseValues R a (Present x (fun m => C m ∧ m ≠ n)))
    (hs : ∀ i, C (s i)) (hok : ∃ w, R a (fun i => x (s i)) w) :
    ∃ i, s i = n := by
  refine Classical.byContradiction fun hmiss => hno ?_
  exact (canUseValues_present_iff R a x (fun m => C m ∧ m ≠ n)).mpr
    ⟨s, fun i => ⟨hs i, fun heq => hmiss ⟨i, heq⟩⟩, hok⟩

/-- At a first gain for `CanUseOn D R a`, every newly added maximal node `n`
(`Last D C n` and `¬ A n`) is actually read by every successful wiring `s` of `a`
on any run `x` over `C` — without assigning fixed input ports to distinct
endpoints and without any external query or clock. -/
theorem FirstGain.all_wirings_read_last (h : FirstGain D A (CanUseOn D R a) C)
    {n : M} (hn : Last D C n) (hna : ¬ A n)
    (hx : D.RunsOn R C x) {s : P a → M} (hs : ∀ i, C (s i))
    (hok : ∃ w, R a (fun i => x (s i)) w) : ∃ i, s i = n := by
  have hnot := (h.without_last hn hna).2.2
  exact wiring_reads_of_not_canUse_without
    (fun hcan => hnot ⟨x, fun m hm => hx m hm.1, hcan⟩) hs hok

/-- Fixed-run counterpart of `FirstGain.all_wirings_read_last`: at a first gain
for enabling `a` along a fixed actual assignment `x`, every newly added maximal
node `n` is necessarily read by every successful wiring `s` of `a` in `C`,
without pre-assigning input ports or presupposing an external query or clock. -/
theorem FirstGain.fixed_wirings_read_last
    (h : FirstGain D A (fun E => CanUseValues R a (Present x E)) C)
    {n : M} (hn : Last D C n) (hna : ¬ A n)
    {s : P a → M} (hs : ∀ i, C (s i))
    (hok : ∃ w, R a (fun i => x (s i)) w) : ∃ i, s i = n := by
  have hnot : ¬ CanUseValues R a (Present x (fun m => C m ∧ m ≠ n)) :=
    (h.without_last hn hna).2.2
  exact wiring_reads_of_not_canUse_without hnot hs hok

end Intrinsic.Formation
