import Essential

/-!
# Barrier: Greatest-Fixed-Point Sub-Catalogue Closed Against Target Acceptance

Given a local formation law `R : Law P V`, an arbitrary root witness `o : Certificate R`
merely inhabiting `Diagram.root`, a target constructor `a : S`, a port predicate
`W : P a → Prop` marking the uniformly redirected ports, and a background wiring
`b : P a → Certificate R` into `catalogue o`, this module constructs the greatest
post-fixed point `Barrier o a W b : Certificate R → Prop` of the monotone operator
`BarrierStep o a W b`:

- `BarrierStep o a W b Y c` holds when every background source `b i` and every
  immediate prerequisite `(catalogue o).src c j` lies in `Y`, and every local `R`-run
  `z` on `Y` that also satisfies `R` at `c` itself prevents `Accepts R a W (z ∘ b) (z c)`.
- `Barrier o a W b` is defined as the union of all post-fixed points `Y ⊆ BarrierStep ... Y`.
  Because `BarrierStep` is monotone in `Y` (enlarging `Y` restricts admissible local runs),
  `Barrier o a W b` satisfies the fixed-point equation (`barrier_iff`) and is downward-closed
  in `catalogue o` (`barrier_closed`).
- `ProperBarrier R` asserts the existence of `(o, a, W, b)` with nonempty `W` such that
  `Barrier o a W b` is neither empty nor all of `Certificate R`.
- `barrier_boundary` uses well-foundedness of `(catalogue o).Earlier` (`catalogue_wf o`)
  to extract from any nonempty, non-full `Barrier o a W b` a boundary certificate `c`
  outside `Barrier o a W b` whose immediate prerequisites all lie in `Barrier o a W b`,
  together with a local `R`-run `z` on `Barrier o a W b ∪ {c}` (obeying `R` at `c` itself
  as well as on `Barrier o a W b`) that realizes `Accepts R a W (z ∘ b) (z c)`.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

variable {S V : Type u} {P : S → Type u}

/-- One step of the monotone barrier operator on `catalogue o`: every background source
`b i` and every immediate prerequisite of `c` lies in `Y`, and no assignment `z` obeying
`R` on `Y` together with the local generation step at `c` allows `a` to accept `z c`
across the redirected ports `W` with background `z ∘ b`. -/
def BarrierStep {R : Law P V} (o : Certificate R) (a : S) (W : P a → Prop) (b : P a → Certificate R)
    (Y : Certificate R → Prop) (c : Certificate R) : Prop :=
  (∀ i, Y (b i)) ∧ (∀ j, Y ((catalogue o).src c j)) ∧
    ∀ z : Certificate R → V, (catalogue o).RunsOn R Y z →
      R ((catalogue o).op c) (fun j => z ((catalogue o).src c j)) (z c) →
      ¬ Accepts R a W (fun i => z (b i)) (z c)

private theorem barrierStep_mono {R : Law P V} {o : Certificate R} {a : S} {W : P a → Prop}
    {b : P a → Certificate R} {Y₁ Y₂ : Certificate R → Prop}
    (hsub : ∀ d, Y₁ d → Y₂ d) {c : Certificate R}
    (h : BarrierStep o a W b Y₁ c) :
    BarrierStep o a W b Y₂ c :=
  ⟨fun i => hsub (b i) (h.1 i),
   fun j => hsub ((catalogue o).src c j) (h.2.1 j),
   fun z hz hRc => h.2.2 z (fun d hd => hz d (hsub d hd)) hRc⟩

/-- Greatest post-fixed point of `BarrierStep o a W b`, defined as the union of all
certificate sets `Y` satisfying `Y ⊆ BarrierStep o a W b Y`. -/
def Barrier {R : Law P V} (o : Certificate R) (a : S) (W : P a → Prop) (b : P a → Certificate R)
    (c : Certificate R) : Prop :=
  ∃ Y : Certificate R → Prop, (∀ d, Y d → BarrierStep o a W b Y d) ∧ Y c

/-- Fixed-point characterization: `Barrier o a W b` satisfies `BarrierStep o a W b`. -/
theorem barrier_iff {R : Law P V} (o : Certificate R) (a : S) (W : P a → Prop) (b : P a → Certificate R)
    (c : Certificate R) : Barrier o a W b c ↔ BarrierStep o a W b (Barrier o a W b) c := by
  have hpost : ∀ d, Barrier o a W b d → BarrierStep o a W b (Barrier o a W b) d := by
    rintro d ⟨Y, hY, hYd⟩
    exact barrierStep_mono (fun e he => ⟨Y, hY, he⟩) (hY d hYd)
  exact ⟨hpost c, fun hc =>
    ⟨BarrierStep o a W b (Barrier o a W b), fun d hd => barrierStep_mono hpost hd, hc⟩⟩

/-- `Barrier o a W b` is downward-closed along every prerequisite port of `catalogue o`. -/
theorem barrier_closed {R : Law P V} (o : Certificate R) (a : S) (W : P a → Prop) (b : P a → Certificate R) :
    (catalogue o).Closed (Barrier o a W b) :=
  fun c hc => ((barrier_iff o a W b c).mp hc).2.1

/-- `R` admits a proper barrier: for some root witness `o`, target constructor `a`,
nonempty redirected port set `W`, and background wiring `b`, `Barrier o a W b` is neither
empty nor all of `Certificate R`. -/
def ProperBarrier (R : Law P V) : Prop :=
  ∃ (o : Certificate R) (a : S) (W : P a → Prop) (b : P a → Certificate R),
    (∃ i, W i) ∧ (∃ c, Barrier o a W b c) ∧ ∃ c, ¬ Barrier o a W b c

/-- Boundary extraction for a nonempty, non-full barrier: every background source `b i`
lies inside `Barrier o a W b`, and well-foundedness of `(catalogue o).Earlier` yields a
certificate `c` outside `Barrier o a W b` whose immediate prerequisites all lie inside
`Barrier o a W b`, together with a local `R`-run `z` on `Barrier o a W b ∪ {c}` (obeying
`R` at `c` itself as well as on `Barrier o a W b`) under which `a` accepts `z c`. -/
theorem barrier_boundary {R : Law P V} {o : Certificate R} {a : S} {W : P a → Prop} {b : P a → Certificate R}
    (hin : ∃ c, Barrier o a W b c) (hout : ∃ c, ¬ Barrier o a W b c) :
    (∀ i, Barrier o a W b (b i)) ∧
    ∃ c, ¬ Barrier o a W b c ∧ (∀ j, Barrier o a W b ((catalogue o).src c j)) ∧
       ∃ z : Certificate R → V, (catalogue o).RunsOn R (fun d => Barrier o a W b d ∨ d = c) z ∧
         Accepts R a W (fun i => z (b i)) (z c) := by
  rcases hin with ⟨c₀, hc₀⟩
  have hb : ∀ i, Barrier o a W b (b i) := ((barrier_iff o a W b c₀).mp hc₀).1
  rcases hout with ⟨d₀, hd₀⟩
  have hmin :
      ∃ c, ¬ Barrier o a W b c ∧ ∀ j, Barrier o a W b ((catalogue o).src c j) := by
    refine (catalogue_wf o).induction
      (C := fun d => ¬ Barrier o a W b d →
        ∃ c, ¬ Barrier o a W b c ∧ ∀ j, Barrier o a W b ((catalogue o).src c j))
      d₀ (fun d ih hd => ?_) hd₀
    by_cases hsrc : ∀ j, Barrier o a W b ((catalogue o).src d j)
    · exact ⟨d, hd, hsrc⟩
    · have hmiss : ∃ j, ¬ Barrier o a W b ((catalogue o).src d j) :=
        Classical.byContradiction fun hno =>
          hsrc fun j => Classical.byContradiction fun hj => hno ⟨j, hj⟩
      rcases hmiss with ⟨j, hj⟩
      exact ih ((catalogue o).src d j) ⟨j, rfl⟩ hj
  rcases hmin with ⟨c, hc, hsrc⟩
  have hex :
      ∃ z : Certificate R → V,
        (catalogue o).RunsOn R (Barrier o a W b) z ∧
        R ((catalogue o).op c) (fun j => z ((catalogue o).src c j)) (z c) ∧
        Accepts R a W (fun i => z (b i)) (z c) :=
    Classical.byContradiction fun hno =>
      hc ((barrier_iff o a W b c).mpr
        ⟨hb, hsrc, fun z hz hRc hacc => hno ⟨z, hz, hRc, hacc⟩⟩)
  rcases hex with ⟨z, hz, hRc, hacc⟩
  refine ⟨hb, c, hc, hsrc, z, ?_, hacc⟩
  rintro d (hd | rfl)
  · exact hz d hd
  · exact hRc

end Intrinsic.Formation
