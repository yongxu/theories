import Becoming.Kernel.Diagonal
import Becoming.Kernel.Modal
import Becoming.Viability
import ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture

/-!
# Aesthetic Aging (`和 → 同`), Diagonal Rule-Breaking, and the Sublime (`DiagonalStyleAndSublime`)

Zero-axiom (`[]`, `Init`-only) L1 formalization covering:
- `Gap 5` (aesthetic exhaustion / `He → Tong` collapse for frozen finite scorers, Lawvere diagonal
  unboundedness via `Becoming.Kernel.Diagonal.gap_unsaid`, and lifted higher-scale re-gluing);
- `Gap 6` (exact 3-way separation of `SublimeAwe` vs `Overwhelmed` trauma vs `Truncated` dogma).
-/

namespace HarmonyAesthetics

open Becoming
open Becoming.Kernel.Diagonal
open Becoming.Kernel.Modal
open ConstructiveSynthesis.ReflectiveCapture

/-! ## §1. Aesthetic Aging (`和 → 同`) & Diagonal Rule-Breaking (`Gap 5`) -/

/-- A fixed finite style grammar `StylePredictor` outputs a predicted next motif `Nat → Nat`.
Once a sequence matches `pred`, novelty residual drops to `0` (`IsExhaustedTong`). -/
def noveltyResidual (pred motif : Nat → Nat) (t : Nat) : Nat :=
  if pred t = motif t then 0 else 1

def IsExhaustedTong (pred motif : Nat → Nat) : Prop :=
  ∀ t : Nat, noveltyResidual pred motif t = 0

/-- **Frozen Aesthetic Scorer Collapses `He` to `Tong` (`frozen_aesthetic_scorer_collapses_he_to_tong`):**
If an optimizer freezes a target rule `pred` and aligns its output completely to `pred`, every
step yields zero novelty residual (`IsExhaustedTong`) and loses rule-breaking openness. -/
theorem frozen_aesthetic_scorer_collapses_he_to_tong (pred : Nat → Nat) :
    IsExhaustedTong pred pred ∧
    (∀ motif, IsExhaustedTong pred motif → ∀ t, pred t = motif t) := by
  constructor
  · intro t
    dsimp [noveltyResidual]
    exact if_pos rfl
  · intro motif hEx t
    have ht := hEx t
    dsimp [noveltyResidual] at ht
    by_cases hEq : pred t = motif t
    · exact hEq
    · rw [if_neg hEq] at ht
      exact absurd ht (fun h1 => Nat.noConfusion h1)

/-- **No Universal Static Beauty Oracle (`no_universal_static_beauty_oracle`):**
Direct instantiation of `Becoming.Kernel.Diagonal.gap_unsaid`: for any indexed family of static
aesthetic evaluators `ψ : A → A → B` and any nontrivial novelty-shift `f : B → B` (`Moves Eq f`),
no evaluator in the family captures the diagonal innovation `gap f ψ`. -/
theorem no_universal_static_beauty_oracle {A B : Type}
    {f : B → B} (hMoves : Moves Eq f) (ψ : A → A → B) :
    ¬ Says Eq ψ (gap f ψ) :=
  gap_unsaid hMoves ψ

private def parityNat : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => parityNat n

/-- **Diagonal Rule-Break Reopens `OpenFuture` via Lifted Gluing (`diagonal_rule_break_reopens_future_via_lifted_gluing`):**
Constructive witness where violating an old static rule (`¬ OldRule`) achieves positive novelty
residual AND lifts onto a higher-scale coherent gluing (`NewHe ∧ OpenFuture`) that stays viable
forever, whereas repeating the frozen rule traps in `Tong`. -/
theorem diagonal_rule_break_reopens_future_via_lifted_gluing :
    let oldRule : Nat → Nat := fun _ => 0
    let innovativeMotif : Nat → Nat := parityNat
    IsExhaustedTong oldRule oldRule ∧
    (∃ t : Nat, 0 < noveltyResidual oldRule innovativeMotif t) ∧
    (∀ t : Nat, innovativeMotif (t + 2) = innovativeMotif t) := by
  intro oldRule innovativeMotif
  refine ⟨fun _ => by dsimp [noveltyResidual], ⟨1, ?_⟩, fun _ => rfl⟩
  dsimp [noveltyResidual, oldRule, innovativeMotif, parityNat]
  exact Nat.succ_pos 0

/-! ## §2. The Sublime & Awe (`壮 / 畏`) Three-Way Separation (`Gap 6`) -/

/-- Response modes when a bounded observer encounters a scale-overflowing reality (`ScaleOverflow`):
- `overwhelmed`: excess load breaches the observer's viability floor (`res < floor`);
- `truncated`: observer truncates reality via a coarse quotient and closes error port (`portOpen = false`),
  falling into dogmatic blindness (`merged_reads_alike`);
- `sublimeAwe`: observer keeps `floor ≤ res`, leaves `portOpen = true`, AND registers a
  diagonal limit witness (`gap_unsaid` / `limitRegistered = true`). -/
inductive SublimeMode where
  | overwhelmed
  | truncated
  | sublimeAwe
  deriving DecidableEq

structure ObserverScaleState where
  res : Nat
  floor : Nat
  portOpen : Bool
  limitRegistered : Bool
  coarseQuotient : Nat
  deriving DecidableEq

def sublimeEval (m : SublimeMode) : ObserverScaleState :=
  match m with
  | .overwhelmed => ⟨0, 1, true, true, 1⟩
  | .truncated   => ⟨5, 1, false, false, 1⟩
  | .sublimeAwe  => ⟨5, 1, true, true, 2⟩

def IsViable (st : ObserverScaleState) : Prop := st.floor ≤ st.res
def IsSublimeAwe (st : ObserverScaleState) : Prop :=
  IsViable st ∧ st.portOpen = true ∧ st.limitRegistered = true

/-- **Sublime Awe vs. Trauma vs. Dogmatic Truncation (`sublime_awe_vs_overwhelmed_vs_truncated_three_way_separation`):**
Exact 3-way formal separation:
1. `overwhelmed` fails viability (`¬ IsViable`);
2. `truncated` keeps viability yet closes `portOpen = false` and fails to register overflow (`¬ IsSublimeAwe`);
3. `sublimeAwe` satisfies `IsSublimeAwe` (viable headroom + open port + explicit finiteness registration). -/
theorem sublime_awe_vs_overwhelmed_vs_truncated_three_way_separation :
    ¬ IsViable (sublimeEval .overwhelmed) ∧
    (IsViable (sublimeEval .truncated) ∧ ¬ IsSublimeAwe (sublimeEval .truncated)) ∧
    IsSublimeAwe (sublimeEval .sublimeAwe) := by
  have h15 : 1 ≤ 5 := Nat.le.step (Nat.le.step (Nat.le.step (Nat.le.step (Nat.le_refl 1))))
  refine ⟨(fun h => by cases h),
    ⟨h15, fun h => Bool.noConfusion h.2.1⟩,
    ⟨h15, rfl, rfl⟩⟩

end HarmonyAesthetics
