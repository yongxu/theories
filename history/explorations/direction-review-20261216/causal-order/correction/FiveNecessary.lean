import TrimBackground
import MessageSeparation
import FourNecessary

/-!
# FiveNecessary: Lower Bound of Five Distinct Signals Across Anchored Expansion Backgrounds

Shows that if a single anonymous update rule `up : (M → Prop) → M` covers every anchored
background `B : Background T` in the `Expansion` template family (even when the local readout
`read` may vary with `B`), then any `Backup` realization over `B.grow.model` emits five pairwise
distinct signal values at `first`, `second`, `report`, `review`, and `fixup T`:
- `Distinguishes up` isolates the two signal inequalities on each anchored `B.grow.model`
  (`first ≠ second` and `report ≠ review`) sufficient to feed `four_necessary` via
  `Distinguishes.works`.
- `CoversFamily up` states that `up` admits a `Backup` controller over `outputs B.grow.model` on
  every `Anchored` background `B`, and `CoversFamily.distinguishes` derives `Distinguishes up`.
- `five_necessary` combines `Background.needs_values`, `Background.trim_preserves`, and
  `four_necessary` to prove `Adequate v`, `v (fixup T) ≠ v (.inr report)`, and
  `v (fixup T) ≠ v (.inr review)`.

Scope limit: this lower bound applies specifically to a single fixed anonymous set-message update
rule `up` acting uniformly across the `Expansion` template family; it does not make claims outside
this template structure.
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Expansion

open Intrinsic.System EndPoint

universe u

variable {M : Type u}

/-- A fixed anonymous update rule `up` covers the anchored `Expansion` family when every anchored
background `B` admits a causal signal assignment `v` and a (possibly background-dependent) readout
`read` realizing `Backup` over `outputs B.grow.model`. -/
def CoversFamily (up : (M → Prop) → M) : Prop :=
  ∀ {T : Type u} (B : Background T), Anchored B →
    ∃ (v : Node (Plus T) → M) (read : M → (M → Prop) → Prop),
      Signals (immediate B.grow.model) up v ∧
        Backup B (immediate B.grow.model) (outputs B.grow.model)
          (runOn B.grow.model (outputs B.grow.model) (.inr first) (.inr second) (fixup T) v read)

/-- A fixed anonymous update rule `up` distinguishes `first` from `second` and `report` from
`review` on every anchored `B.grow.model`. -/
def Distinguishes (up : (M → Prop) → M) : Prop :=
  ∀ {T : Type u} (B : Background T), Anchored B →
    ∃ v : Node (Plus T) → M, Signals (immediate B.grow.model) up v ∧
      v (.inr first) ≠ v (.inr second) ∧ v (.inr report) ≠ v (.inr review)

/-- Separating `first` from `second` and `report` from `review` on every anchored `B.grow.model`
yields a working readout on every background `B`. -/
theorem Distinguishes.works {up : (M → Prop) → M} (h : Distinguishes up)
    {T : Type u} (B : Background T) :
    ∃ read, Works up read B := by
  rcases signals_exist (immediate B.model) up with ⟨v, hv⟩
  rcases h B.trimmed B.trim_anchored with ⟨w, hwsig, hw12, hwqs⟩
  have hv12 : v (.inr first) ≠ v (.inr second) := by
    rw [B.trim_preserves hv hwsig first, B.trim_preserves hv hwsig second]
    exact hw12
  have hvqs : v (.inr report) ≠ v (.inr review) := by
    rw [B.trim_preserves hv hwsig report, B.trim_preserves hv hwsig review]
    exact hwqs
  refine ⟨chooseBy (v (.inr first)) (v (.inr second)) (v (.inr report)) (v (.inr review)),
    v, hv, ?_⟩
  exact values_suffice hv B.exclusive B.shared hv12 hvqs

/-- Any update rule covering the anchored `Expansion` family distinguishes `first` from `second`
and `report` from `review` on every anchored `B.grow.model`. -/
theorem CoversFamily.distinguishes {up : (M → Prop) → M} (h : CoversFamily up) :
    Distinguishes up := by
  intro _ B hA
  rcases h B hA with ⟨v, _, hv, run⟩
  have hfour : DistinctFour v := B.four_values run
  exact ⟨v, hv, hfour.1, hfour.2.2.2.2.2⟩

/-- Any fixed anonymous update rule `up` covering all anchored `Expansion` backgrounds (even with
background-dependent readouts) forces every `Backup` realization over `B.grow.model` to separate
`first`, `second`, `report`, `review`, and `fixup T` pairwise. -/
theorem five_necessary {up : (M → Prop) → M} (h : CoversFamily up) {T : Type u} (B : Background T)
    {v : Node (Plus T) → M} {read : M → (M → Prop) → Prop}
    (hv : Signals (immediate B.grow.model) up v)
    (run : Backup B (immediate B.grow.model) (outputs B.grow.model)
      (runOn B.grow.model (outputs B.grow.model) (.inr first) (.inr second) (fixup T) v read)) :
    Adequate v ∧ v (fixup T) ≠ v (.inr report) ∧ v (fixup T) ≠ v (.inr review) := by
  have hfour := four_necessary up (fun B => Distinguishes.works (CoversFamily.distinguishes h) B) B.grow hv
  have hfix0 : height B.grow.model (fixup T) = 0 := by
    rcases height_cases B.grow.model (fixup T) with h0 | ⟨d, hd, _⟩
    · exact h0
    · exact False.elim (B.fixup_source d hd)
  have hfixEq : v (fixup T) = v (.inl B.grow.p) :=
    (at_zero hv hfix0).trans (at_zero hv B.grow.levels.1).symm
  refine ⟨B.needs_values run, ?_, ?_⟩
  · rw [hfixEq]
    exact hfour.2.1
  · rw [hfixEq]
    exact hfour.2.2.1

end Intrinsic.Repair.Expansion
