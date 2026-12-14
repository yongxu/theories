import GainInputs

/-!
# NestedGains: Comparing Fixed-Run and Re-Selected First Gains on the Same Diagram

On a well-founded diagram `D`, this module compares inclusion-minimal closed sets above a
closed base `A` enabling `a : S` along a fixed actual run `x` (`CanUseValues R a (Present x ·)`)
versus across arbitrary valid `R`-runs (`CanUseOn D R a`):

- `exists_nested_gains`: given `HasFiniteUse R a` and a run `x` on `B` enabling `a`, there
  exists a nested pair `A ⊆ C ⊆ F ⊆ B` where `F` is a fixed-run `FirstGain` for `x` and `C` is
  a re-selected `FirstGain` for `CanUseOn D R a`. This quantifies only the existence of such a
  nested pair (not that every minimal `C` is contained in an arbitrary `F`), and does not assume
  failure at `A` (if `A` already succeeds under re-selection, `C` may be `A` itself).
- `nested_gains_eq_iff`: for any nested pair `C ⊆ F`, equality `C = F` holds if and only if
  the original run `x` already supplies usable inputs for `a` on `C`.
- `absent_input_of_strict_gain`: whenever `C ⊆ F` is strict (`C ≠ F`), the difference is not
  merely a different choice of source nodes: for every successful input tuple `fun i => y (s i)`
  of `a`, there exists at least one port `i` whose value `y (s i)` is absent from `Present x C`
  (quantified as `∀` successful wiring `∃` port `i`, without claiming a single uniform missing
  value across all wirings; neither `D.RunsOn R C y` nor `∀ i, C (s i)` is needed, so the
  conclusion applies in particular to every actual run `y` and wiring `s` on `C`).
- `nested_gains_eq_of_determinate`: under `Determinate R` with `WellFounded D.Earlier` and
  `D.RunsOn R F x`, any nested pair `C ⊆ F` collapses to `C = F`.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

variable {S V M : Type u} {P : S → Type u} {R : Law P V} {D : Diagram P M}
  {A B C F : M → Prop} {a : S} {x : M → V}

/-- Under `HasFiniteUse R a` and a local run `x` on `B` enabling `a`, there exists a nested
pair `C ⊆ F ⊆ B` with `F` a fixed-run `FirstGain` for `x` over `A` and `C` a `FirstGain` for
`CanUseOn D R a` over `A`. This asserts existence of one nested pair (not containment of every
minimal `C` in every `F`) and allows `C = A` when `CanUseOn D R a A` already holds. -/
theorem exists_nested_gains (hw : WellFounded D.Earlier) (hA : D.Closed A)
    (hB : D.Closed B) (hAB : ∀ m, A m → B m) (hf : HasFiniteUse R a)
    (hx : D.RunsOn R B x) (hyes : CanUseValues R a (Present x B)) :
    ∃ F C, (∀ m, F m → B m) ∧ FirstGain D A (fun E => CanUseValues R a (Present x E)) F ∧
      (∀ m, C m → F m) ∧ FirstGain D A (CanUseOn D R a) C := by
  rcases exists_firstGain hw hA hB hAB (hf.fixed_basis hw hx A) hyes with
    ⟨F, hFB, hF, _⟩
  have hCanF : CanUseOn D R a F := ⟨x, fun m hm => hx m (hFB m hm), hF.holds⟩
  rcases exists_firstGain hw hA hF.closed hF.above (hf.basis hw A F) hCanF with
    ⟨C, hCF, hC, _⟩
  exact ⟨F, C, hFB, hF, hCF, hC⟩

/-- For a nested pair `C ⊆ F` of a re-selected `FirstGain` `C` inside a fixed-run `FirstGain`
`F` for `x`, `C = F` holds if and only if `x` already enables `a` on `C`. -/
theorem nested_gains_eq_iff
    (hf : FirstGain D A (fun E => CanUseValues R a (Present x E)) F)
    (hc : FirstGain D A (CanUseOn D R a) C) (hcf : ∀ m, C m → F m) :
    C = F ↔ CanUseValues R a (Present x C) := by
  constructor
  · intro hEq
    rw [hEq]
    exact hf.holds
  · intro huse
    have hfc : ∀ m, F m → C m := hf.minimal C hc.closed hc.above hcf huse
    exact funext fun m => propext ⟨hcf m, hfc m⟩

/-- When a nested re-selected `FirstGain` `C ⊆ F` is strictly smaller than the fixed-run
`FirstGain` `F` (`C ≠ F`), every successful wiring `(y, s)` of `a` uses at least one port `i`
whose value `y (s i)` does not appear anywhere on `C` under `x` (`∀` successful wiring
`∃` port `i`, without claiming a single uniform value is required across all wirings). -/
theorem absent_input_of_strict_gain
    (hf : FirstGain D A (fun E => CanUseValues R a (Present x E)) F)
    (hc : FirstGain D A (CanUseOn D R a) C) (hcf : ∀ m, C m → F m) (hne : C ≠ F)
    {y : M → V} {s : P a → M} (hok : ∃ w, R a (fun i => y (s i)) w) :
    ∃ i, ¬ Present x C (y (s i)) := by
  refine Classical.byContradiction fun hmiss => ?_
  have hall : ∀ i, Present x C (y (s i)) := fun i =>
    Classical.byContradiction fun hn => hmiss ⟨i, hn⟩
  rcases hok with ⟨w, hw⟩
  have huse : CanUseValues R a (Present x C) := ⟨w, ⟨fun i => y (s i), hw, hall⟩⟩
  exact hne ((nested_gains_eq_iff hf hc hcf).mpr huse)

/-- Under a determinate law on a well-founded diagram, any nested pair `C ⊆ F` where `x`
is a valid local `R`-run on `F` collapses to `C = F`. -/
theorem nested_gains_eq_of_determinate (hw : WellFounded D.Earlier) (hd : Determinate R)
    (hx : D.RunsOn R F x)
    (hf : FirstGain D A (fun E => CanUseValues R a (Present x E)) F)
    (hc : FirstGain D A (CanUseOn D R a) C) (hcf : ∀ m, C m → F m) :
    C = F := by
  rcases hc.holds with ⟨y, hy, hyuse⟩
  have hxC : D.RunsOn R C x := fun m hm => hx m (hcf m hm)
  have heq : ∀ m, C m → y m = x m :=
    runsOn_unique_of_determinate hw hd hc.closed hy hxC
  have hxuse : CanUseValues R a (Present x C) :=
    CanUseValues.mono hyuse fun v hv => by
      rcases hv with ⟨m, hm, hmv⟩
      exact ⟨m, hm, (heq m hm).symm.trans hmv⟩
  exact (nested_gains_eq_iff hf hc hcf).mpr hxuse

end Intrinsic.Formation
