import GainInputs

/-!
# NewActivities: First Emergence of Any Newly Enabled Activity

This module lifts finite-basis first gains and mandatory endpoint reading from a single
pre-selected activity to the emergence of *any* newly enabled activity across cuts:

- Neither a target activity `a` nor an external readout/observer is pre-selected; we compare
  the activities enabled at `A` and `C` by asking for `HasNew F A C` (some `a` enabled at `C`
  that was not enabled at `A`), rather than arbitrary set inequality (since re-selection can
  drop previously available options).
- The ambient activity kinds `S` (with port families `P`) and local formation law `R` are
  still taken as given.
- At a minimal new cut `C` (`FirstGain D A (HasNew (CanUseOn D R) A) C`), the shared
  mandatory-reading conclusion in `exists_first_new_activities` quantifies only over all
  newly enabled activities, all local `R`-runs `y`, and all successful wirings `s` within
  that same minimal cut `C`; it does not apply to arbitrary other branches inside `B`.
- Neither global uniqueness of `C` or its new endpoints `n`, nor monotonicity/persistence of
  `HasNew` or `CanUseOn` beyond `C`, nor any fixed or shared port assignment across different
  activities or wirings is assumed or implied.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

variable {S V M : Type u} {P : S → Type u} {R : Law P V} {D : Diagram P M} {A B C : M → Prop}
  {x : M → V}

/-- Cut `C` enables at least one activity `a` that is not enabled on `A`.
This asks specifically for a newly enabled activity rather than arbitrary set inequality
(since re-selection can drop old options without enabling any new one), without pre-selecting
which `a` becomes newly available. -/
def HasNew (F : S → (M → Prop) → Prop) (A C : M → Prop) : Prop :=
  ∃ a, ¬ F a A ∧ F a C

/-- If every activity not yet enabled on `A` has a finite-hull basis between `A` and `B`,
then having *some* newly enabled activity (`HasNew F A`) also has a finite-hull basis
between `A` and `B`. -/
theorem hasFiniteBasis_hasNew {F : S → (M → Prop) → Prop}
    (h : ∀ a, ¬ F a A → HasFiniteBasis D A B (F a)) :
    HasFiniteBasis D A B (HasNew F A) := by
  intro C hC hAC hCB hnew
  rcases hnew with ⟨a, haA, haC⟩
  rcases h a haA C hC hAC hCB haC with ⟨L, hLC, haL⟩
  exact ⟨L, hLC, ⟨a, haA, haL⟩⟩

/-- Forward specialization without monotonicity: at any inclusion-minimal cut `C` with a
newly enabled activity (`FirstGain D A (HasNew F A) C`), every activity `a` that is newly
enabled at `C` itself achieves `FirstGain D A (F a) C` on that same cut `C`. -/
theorem FirstGain.of_hasNew {F : S → (M → Prop) → Prop}
    (h : FirstGain D A (HasNew F A) C) {a : S} (ha : ¬ F a A) (hc : F a C) :
    FirstGain D A (F a) C :=
  { closed := h.closed
    above := h.above
    holds := hc
    minimal := fun E hE hAE hEC hFE => h.minimal E hE hAE hEC ⟨a, ha, hFE⟩ }

/-- Finite value-use for all activities not yet enabled on `A` induces a finite-hull basis
for `HasNew (CanUseOn D R) A` between `A` and `B` on a well-founded diagram `D`. -/
theorem new_activities_basis (hw : WellFounded D.Earlier)
    (h : ∀ a, ¬ CanUseOn D R a A → HasFiniteUse R a) :
    HasFiniteBasis D A B (HasNew (CanUseOn D R) A) :=
  hasFiniteBasis_hasNew (F := CanUseOn D R) fun a ha => (h a ha).basis hw A B

/-- Fixed-run counterpart of `new_activities_basis`: along an actual run `x` on `B`,
finite value-use for activities not enabled on `Present x A` induces a finite-hull basis
for having a newly enabled activity under `x`. -/
theorem new_activities_fixed_basis (hw : WellFounded D.Earlier) (hx : D.RunsOn R B x)
    (h : ∀ a, ¬ CanUseValues R a (Present x A) → HasFiniteUse R a) :
    HasFiniteBasis D A B (HasNew (fun a E => CanUseValues R a (Present x E)) A) :=
  hasFiniteBasis_hasNew (F := fun a E => CanUseValues R a (Present x E))
    fun a ha => (h a ha).fixed_basis hw hx A

/-- Whenever `B ⊇ A` enables at least one activity under `R` that `A` does not, and every
such activity has finite value-use, there exists a minimal new closed cut `C ⊆ B` with at
least one new maximal node `n` (`Last D C n ∧ ¬ A n`) such that within this same cut `C`,
every newly enabled activity `a`, every local `R`-run `y` on `C`, and every successful wiring
`s` of `a` in `C` must read every new endpoint `n` of `C`.
This does not specify `a` or an external readout in advance (though `S`, `P`, and `R` remain
given), does not apply to arbitrary other branches inside `B`, and implies no uniqueness of
`C` or `n`, no persistence beyond `C`, and no fixed or shared port across activities. -/
theorem exists_first_new_activities (hw : WellFounded D.Earlier) (hA : D.Closed A)
    (hB : D.Closed B) (hAB : ∀ m, A m → B m)
    (hf : ∀ a, ¬ CanUseOn D R a A → HasFiniteUse R a) (hb : HasNew (CanUseOn D R) A B) :
    ∃ C, (∀ m, C m → B m) ∧ FirstGain D A (HasNew (CanUseOn D R) A) C ∧
      (∃ n, Last D C n ∧ ¬ A n) ∧
      ∀ a, ¬ CanUseOn D R a A → ∀ y, D.RunsOn R C y →
        ∀ s : P a → M, (∀ i, C (s i)) → (∃ w, R a (fun i => y (s i)) w) →
        ∀ n, Last D C n → ¬ A n → ∃ i, s i = n := by
  have hno : ¬ HasNew (CanUseOn D R) A A := by
    rintro ⟨_, hna, ha⟩
    exact hna ha
  rcases exists_first_rise hw hA hB hAB (new_activities_basis hw hf) hno hb with
    ⟨C, n₀, hCB, hfg, hn₀, hn₀A⟩
  refine ⟨C, hCB, hfg, ⟨n₀, hn₀, hn₀A⟩, ?_⟩
  intro a haA y hy s hs hok n hn hnA
  have hc : CanUseOn D R a C :=
    ⟨y, hy, (canUseValues_present_iff R a y C).mpr ⟨s, hs, hok⟩⟩
  exact (hfg.of_hasNew haA hc).all_wirings_read_last hn hnA hy hs hok

end Intrinsic.Formation
