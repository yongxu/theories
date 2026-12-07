import Becoming.Prelude
import Becoming.CoreHelpers
import Becoming.Kernel.Modal
import Becoming.Kernel.Enriched
import Becoming.Lexical
import Becoming.EvaluativeIndependence
import Becoming.FinitePrefixFirewall
import OpenCarrierIdentity.OpenCarrierWidening

/-!
# Mixed-Part Tradeoff Scale, Anti-Scalarity Wall, & Explicit Premises (`OpenCarrierIdentity.MixedTradeoffScale`)

Pure `0`-axiom (`[]`), `Init`-only `L1` module (`0` `propext`, `0` `Classical.choice`,
`0` `Quot.sound`, `0` `sorry`, `0` warnings; zero `Mathlib`, zero `UniversalKernel`).

Closes the remaining open clause of `08-METHOD.md` Item 5 (*"a measure for mixed parts, a
premise beyond the condition stated without hiding it in inclusion; comparing renewal capacity
and richness of relations"*) on top of `OpenCarrierIdentity.OpenCarrierWidening`,
`Becoming.Lexical`, `Becoming.Kernel.Enriched`, `Becoming.FinitePrefixFirewall`, and
`Becoming.EvaluativeIndependence`:

1. **3-Axis Non-Scalar Partial Order (`MixedTradeoffProfile`, `ThreeAxisLe`, `ThreeAxisStrict`):**
   - **Axis 1 (`J1` basic-floor priority):** `FloorSafe` paired with explicit basic claims
     `basicHeld : B → Prop`, ordered by `Becoming.Lexical.Included` / `StrictIncluded`
     (`threeAxis_j1_anchor`, `threeAxis_j1_no_trade`, and `Becoming.Lexical.BasicPriority` bridge).
   - **Axis 2 (Carrier-independent renewal capacity):** `SurplusAtLeast`, `renewingCount`, and
     `coupledPairCount` from `OpenCarrierWidening` (`faithfulCapacityEmbedding_gives_renewalCapacityLe`,
     `strictRelationalCapacityWidens_gives_renewalCapacityStrict`).
   - **Axis 3 (Structural relational richness):** `Distinct` non-isomorphic active relation classes
     `relClasses : List R` together with crossed-context survival `ctxSurvives : K → Prop`.
2. **Sharp Mixed-Part Incomparability Zone (`mixed_parts_incomparable_without_explicit_premise`):**
   - Explicit inhabited `Type 0` witnesses separating renewal capacity from relational richness
     (`mixCapRichA` vs `mixCapRichB`, plus equal-capacity `mixOrderTrajA` vs `mixOrderTrajB`): both
     are `FloorSafe`, yet mutually incomparable under `ThreeAxisLe`, `ThreeAxisStrict`, and
     `RelationalCapacityWidens` when no extra tradeoff premise is supplied.
3. **Anti-Scalarity Wall (`anti_scalarity_wall_holds`):**
   - Directly invokes `Becoming.Kernel.Enriched.total_refutes_crossed_relations` and
     `total_safe_iff_nested`: no scalar flattening into any `TotalPreorder V` preserves crossed
     capacity-vs-richness or crossed-context survival.
4. **Explicit Declared Tradeoff Premise (`TradeoffBetter`, `every_positive_tradeoff_strict_iff_pareto`):**
   - Subtraction-free `Nat` tradeoff order `TradeoffBetter` parameterized by an explicit positive
     `TradeoffWeightPremise` `(wCap, wRich)` under `J1` basic-floor priority.
   - Exact constructive iff characterization of universal agreement across all positive tradeoff
     premises (`every_positive_tradeoff_le_iff_axis_dominated`,
     `every_positive_tradeoff_strict_iff_pareto`), explicit premise-driven comparison and reversal
     on mixed parts, and strict separation from `SubsetIncludes`
     (`tradeoffBetter_separated_from_subset_inclusion`).
5. **Model–World (`验 ⊭`) & Evaluative (`独 ⊭`) Boundaries:**
   - `mixed_tradeoff_model_world_boundary` via `Becoming.FinitePrefixFirewall`.
   - `mixed_tradeoff_evaluative_boundary` via `Becoming.EvaluativeIndependence.Independent.cannot_entail`
     and `Becoming.Kernel.Modal.ParamIndep.cannot_entail`, proving that mechanistic turnover and
     `FloorSafe` never entail which tradeoff premise (`wCap` vs `wRich`) must be adopted.

## Scope & Limitations (Rule 2)
- Proved inside explicit `Init`-only `MixedTradeoffProfile` and `TradeoffWeightPremise` models only.
- Empirical correspondence with biological, ecological, or multi-agent systems is outside the proof;
  finite prefixes never certify eternal persistence (`验 ⊭`); mechanistic laws never entail
  normative tradeoff weights (`独 ⊭`).
-/

namespace OpenCarrierIdentity

open Becoming
open Becoming.Kernel.Modal
open Becoming.Kernel.Enriched
open Becoming.Lexical
open Becoming.EvaluativeIndependence
open Becoming.FinitePrefixFirewall

/-! ## 1. 3-Axis Non-Scalar Partial Order (`MixedTradeoffProfile`, `ThreeAxisLe`, `ThreeAxisStrict`) -/

set_option genInjectivity false in
/-- Heterogeneous mixed-tradeoff profile over carrier type `C`, combining a subtraction-free
`RelationalTurnoverProfile C`, explicit `J1` basic claims `B → Prop`, a `Distinct` listing of
non-isomorphic active relation classes `relClasses : List R`, and crossed-context survival
`ctxSurvives : K → Prop`. -/
structure MixedTradeoffProfile (B R K C : Type) : Type where
  turnover : RelationalTurnoverProfile C
  basicHeld : B → Prop
  relClasses : List R
  relClassesDistinct : Distinct relClasses
  ctxSurvives : K → Prop

namespace MixedTradeoffProfile

variable {B R K C : Type}

/-- Combined `J1` basic-floor claim profile: `FloorSafe` on the left, `basicHeld` on the right. -/
def effectiveBasic (P : MixedTradeoffProfile B R K C) : Sum Unit B → Prop
  | .inl () => P.turnover.FloorSafe
  | .inr b => P.basicHeld b

/-- Active relation-class membership predicate backed by `P.relClasses`. -/
def hasRelClass (P : MixedTradeoffProfile B R K C) (r : R) : Prop :=
  r ∈ P.relClasses

/-- Number of distinct non-isomorphic active relation classes realized by `P`. -/
def relClassCount (P : MixedTradeoffProfile B R K C) : Nat :=
  P.relClasses.length

/-- Combined renewal-capacity positive term `totalGives + renewingCount + coupledPairCount`
used for subtraction-free heterogeneous comparisons. -/
def capacityGainSum (P : MixedTradeoffProfile B R K C) : Nat :=
  P.turnover.totalGives + P.turnover.renewingCount + P.turnover.coupledPairCount

end MixedTradeoffProfile

/-! ### Axis 1: `J1` Basic-Floor Priority (`BasicFloorLe`, `BasicFloorStrict`, `BasicFloorEqual`) -/

/-- Weak `J1` basic-floor inclusion from `P₁` into `P₂` across distinct carriers `C₁`, `C₂`. -/
def BasicFloorLe {B R K C₁ C₂ : Type}
    (P₁ : MixedTradeoffProfile B R K C₁) (P₂ : MixedTradeoffProfile B R K C₂) : Prop :=
  Included P₁.effectiveBasic P₂.effectiveBasic

/-- Strict `J1` basic-floor improvement from `P₁` to `P₂`. -/
def BasicFloorStrict {B R K C₁ C₂ : Type}
    (P₁ : MixedTradeoffProfile B R K C₁) (P₂ : MixedTradeoffProfile B R K C₂) : Prop :=
  StrictIncluded P₁.effectiveBasic P₂.effectiveBasic

/-- Pointwise equivalence on the `J1` basic-floor tier. -/
def BasicFloorEqual {B R K C₁ C₂ : Type}
    (P₁ : MixedTradeoffProfile B R K C₁) (P₂ : MixedTradeoffProfile B R K C₂) : Prop :=
  BasicFloorLe P₁ P₂ ∧ BasicFloorLe P₂ P₁

theorem basicFloorLe_refl {B R K C : Type} (P : MixedTradeoffProfile B R K C) :
    BasicFloorLe P P :=
  Included.refl P.effectiveBasic

theorem basicFloorLe_trans {B R K C₁ C₂ C₃ : Type}
    {P₁ : MixedTradeoffProfile B R K C₁} {P₂ : MixedTradeoffProfile B R K C₂}
    {P₃ : MixedTradeoffProfile B R K C₃}
    (h₁₂ : BasicFloorLe P₁ P₂) (h₂₃ : BasicFloorLe P₂ P₃) :
    BasicFloorLe P₁ P₃ :=
  Included.trans h₁₂ h₂₃

theorem basicFloorStrict_irrefl {B R K C : Type} (P : MixedTradeoffProfile B R K C) :
    ¬ BasicFloorStrict P P :=
  StrictIncluded.irrefl P.effectiveBasic

theorem basicFloorStrict_trans {B R K C₁ C₂ C₃ : Type}
    {P₁ : MixedTradeoffProfile B R K C₁} {P₂ : MixedTradeoffProfile B R K C₂}
    {P₃ : MixedTradeoffProfile B R K C₃}
    (h₁₂ : BasicFloorStrict P₁ P₂) (h₂₃ : BasicFloorStrict P₂ P₃) :
    BasicFloorStrict P₁ P₃ :=
  StrictIncluded.trans h₁₂ h₂₃

theorem basicFloorEqual_refl {B R K C : Type} (P : MixedTradeoffProfile B R K C) :
    BasicFloorEqual P P :=
  ⟨basicFloorLe_refl P, basicFloorLe_refl P⟩

theorem basicFloorEqual_symm {B R K C₁ C₂ : Type}
    {P₁ : MixedTradeoffProfile B R K C₁} {P₂ : MixedTradeoffProfile B R K C₂}
    (hEq : BasicFloorEqual P₁ P₂) : BasicFloorEqual P₂ P₁ :=
  ⟨hEq.2, hEq.1⟩

theorem basicFloorEqual_trans {B R K C₁ C₂ C₃ : Type}
    {P₁ : MixedTradeoffProfile B R K C₁} {P₂ : MixedTradeoffProfile B R K C₂}
    {P₃ : MixedTradeoffProfile B R K C₃}
    (h₁₂ : BasicFloorEqual P₁ P₂) (h₂₃ : BasicFloorEqual P₂ P₃) :
    BasicFloorEqual P₁ P₃ :=
  ⟨basicFloorLe_trans h₁₂.1 h₂₃.1, basicFloorLe_trans h₂₃.2 h₁₂.2⟩

/-! ### Axis 2: Carrier-Independent Renewal Capacity (`RenewalCapacityLe`, `RenewalCapacityStrict`) -/

/-- Weak carrier-independent renewal-capacity order across distinct carrier types `C₁` and `C₂`. -/
def RenewalCapacityLe {B R K C₁ C₂ : Type}
    (P₁ : MixedTradeoffProfile B R K C₁) (P₂ : MixedTradeoffProfile B R K C₂) : Prop :=
  SurplusAtLeast P₂.turnover P₁.turnover ∧
  P₁.turnover.renewingCount ≤ P₂.turnover.renewingCount ∧
  P₁.turnover.coupledPairCount ≤ P₂.turnover.coupledPairCount

/-- Strict carrier-independent renewal-capacity superiority across distinct carrier types. -/
def RenewalCapacityStrict {B R K C₁ C₂ : Type}
    (P₁ : MixedTradeoffProfile B R K C₁) (P₂ : MixedTradeoffProfile B R K C₂) : Prop :=
  RenewalCapacityLe P₁ P₂ ∧
  (StrictSurplusAbove P₂.turnover P₁.turnover ∨
   P₁.turnover.renewingCount < P₂.turnover.renewingCount ∨
   P₁.turnover.coupledPairCount < P₂.turnover.coupledPairCount)

theorem renewalCapacityLe_refl {B R K C : Type} (P : MixedTradeoffProfile B R K C) :
    RenewalCapacityLe P P :=
  ⟨surplusAtLeast_refl P.turnover, Nat.le_refl _, Nat.le_refl _⟩

theorem renewalCapacityLe_trans {B R K C₁ C₂ C₃ : Type}
    {P₁ : MixedTradeoffProfile B R K C₁} {P₂ : MixedTradeoffProfile B R K C₂}
    {P₃ : MixedTradeoffProfile B R K C₃}
    (h₁₂ : RenewalCapacityLe P₁ P₂) (h₂₃ : RenewalCapacityLe P₂ P₃) :
    RenewalCapacityLe P₁ P₃ :=
  ⟨surplusAtLeast_trans h₁₂.1 h₂₃.1,
   Nat.le_trans h₁₂.2.1 h₂₃.2.1,
   Nat.le_trans h₁₂.2.2 h₂₃.2.2⟩

theorem strictSurplusAbove_trans_left {C₁ C₂ C₃ : Type}
    {T₁ : RelationalTurnoverProfile C₁} {T₂ : RelationalTurnoverProfile C₂}
    {T₃ : RelationalTurnoverProfile C₃}
    (h₂₁ : StrictSurplusAbove T₂ T₁) (h₃₂ : SurplusAtLeast T₃ T₂) :
    StrictSurplusAbove T₃ T₁ := by
  have hAdd :
      (T₂.totalTakes + T₁.totalGives) + (T₃.totalTakes + T₂.totalGives) <
      (T₁.totalTakes + T₂.totalGives) + (T₂.totalTakes + T₃.totalGives) :=
    Nat.add_lt_add_of_lt_of_le h₂₁ h₃₂
  have hL :
      (T₂.totalTakes + T₁.totalGives) + (T₃.totalTakes + T₂.totalGives) =
      (T₃.totalTakes + T₁.totalGives) + (T₂.totalTakes + T₂.totalGives) := by
    calc (T₂.totalTakes + T₁.totalGives) + (T₃.totalTakes + T₂.totalGives)
        = (T₂.totalTakes + T₃.totalTakes) + (T₁.totalGives + T₂.totalGives) :=
            Nat.add_add_add_comm _ _ _ _
      _ = (T₃.totalTakes + T₂.totalTakes) + (T₁.totalGives + T₂.totalGives) :=
            congrArg (· + _) (Nat.add_comm _ _)
      _ = (T₃.totalTakes + T₁.totalGives) + (T₂.totalTakes + T₂.totalGives) :=
            Nat.add_add_add_comm _ _ _ _
  have hR :
      (T₁.totalTakes + T₂.totalGives) + (T₂.totalTakes + T₃.totalGives) =
      (T₁.totalTakes + T₃.totalGives) + (T₂.totalTakes + T₂.totalGives) := by
    calc (T₁.totalTakes + T₂.totalGives) + (T₂.totalTakes + T₃.totalGives)
        = (T₁.totalTakes + T₂.totalTakes) + (T₂.totalGives + T₃.totalGives) :=
            Nat.add_add_add_comm _ _ _ _
      _ = (T₁.totalTakes + T₂.totalTakes) + (T₃.totalGives + T₂.totalGives) :=
            congrArg (_ + ·) (Nat.add_comm _ _)
      _ = (T₁.totalTakes + T₃.totalGives) + (T₂.totalTakes + T₂.totalGives) :=
            Nat.add_add_add_comm _ _ _ _
  rw [hL, hR] at hAdd
  exact Nat.lt_of_add_lt_add_right hAdd

theorem strictSurplusAbove_trans_right {C₁ C₂ C₃ : Type}
    {T₁ : RelationalTurnoverProfile C₁} {T₂ : RelationalTurnoverProfile C₂}
    {T₃ : RelationalTurnoverProfile C₃}
    (h₂₁ : SurplusAtLeast T₂ T₁) (h₃₂ : StrictSurplusAbove T₃ T₂) :
    StrictSurplusAbove T₃ T₁ := by
  have hAdd :
      (T₂.totalTakes + T₁.totalGives) + (T₃.totalTakes + T₂.totalGives) <
      (T₁.totalTakes + T₂.totalGives) + (T₂.totalTakes + T₃.totalGives) :=
    Nat.add_lt_add_of_le_of_lt h₂₁ h₃₂
  have hL :
      (T₂.totalTakes + T₁.totalGives) + (T₃.totalTakes + T₂.totalGives) =
      (T₃.totalTakes + T₁.totalGives) + (T₂.totalTakes + T₂.totalGives) := by
    calc (T₂.totalTakes + T₁.totalGives) + (T₃.totalTakes + T₂.totalGives)
        = (T₂.totalTakes + T₃.totalTakes) + (T₁.totalGives + T₂.totalGives) :=
            Nat.add_add_add_comm _ _ _ _
      _ = (T₃.totalTakes + T₂.totalTakes) + (T₁.totalGives + T₂.totalGives) :=
            congrArg (· + _) (Nat.add_comm _ _)
      _ = (T₃.totalTakes + T₁.totalGives) + (T₂.totalTakes + T₂.totalGives) :=
            Nat.add_add_add_comm _ _ _ _
  have hR :
      (T₁.totalTakes + T₂.totalGives) + (T₂.totalTakes + T₃.totalGives) =
      (T₁.totalTakes + T₃.totalGives) + (T₂.totalTakes + T₂.totalGives) := by
    calc (T₁.totalTakes + T₂.totalGives) + (T₂.totalTakes + T₃.totalGives)
        = (T₁.totalTakes + T₂.totalTakes) + (T₂.totalGives + T₃.totalGives) :=
            Nat.add_add_add_comm _ _ _ _
      _ = (T₁.totalTakes + T₂.totalTakes) + (T₃.totalGives + T₂.totalGives) :=
            congrArg (_ + ·) (Nat.add_comm _ _)
      _ = (T₁.totalTakes + T₃.totalGives) + (T₂.totalTakes + T₂.totalGives) :=
            Nat.add_add_add_comm _ _ _ _
  rw [hL, hR] at hAdd
  exact Nat.lt_of_add_lt_add_right hAdd

theorem renewalCapacityStrict_irrefl {B R K C : Type} (P : MixedTradeoffProfile B R K C) :
    ¬ RenewalCapacityStrict P P := by
  intro ⟨_, hStrict⟩
  match hStrict with
  | .inl hS => exact Nat.lt_irrefl _ hS
  | .inr (.inl hR) => exact Nat.lt_irrefl _ hR
  | .inr (.inr hC) => exact Nat.lt_irrefl _ hC

theorem renewalCapacityStrict_trans_left {B R K C₁ C₂ C₃ : Type}
    {P₁ : MixedTradeoffProfile B R K C₁} {P₂ : MixedTradeoffProfile B R K C₂}
    {P₃ : MixedTradeoffProfile B R K C₃}
    (h₁₂ : RenewalCapacityStrict P₁ P₂) (h₂₃ : RenewalCapacityLe P₂ P₃) :
    RenewalCapacityStrict P₁ P₃ :=
  ⟨renewalCapacityLe_trans h₁₂.1 h₂₃,
   match h₁₂.2 with
   | .inl hS => .inl (strictSurplusAbove_trans_left hS h₂₃.1)
   | .inr (.inl hR) => .inr (.inl (Nat.lt_of_lt_of_le hR h₂₃.2.1))
   | .inr (.inr hC) => .inr (.inr (Nat.lt_of_lt_of_le hC h₂₃.2.2))⟩

theorem renewalCapacityStrict_trans_right {B R K C₁ C₂ C₃ : Type}
    {P₁ : MixedTradeoffProfile B R K C₁} {P₂ : MixedTradeoffProfile B R K C₂}
    {P₃ : MixedTradeoffProfile B R K C₃}
    (h₁₂ : RenewalCapacityLe P₁ P₂) (h₂₃ : RenewalCapacityStrict P₂ P₃) :
    RenewalCapacityStrict P₁ P₃ :=
  ⟨renewalCapacityLe_trans h₁₂ h₂₃.1,
   match h₂₃.2 with
   | .inl hS => .inl (strictSurplusAbove_trans_right h₁₂.1 hS)
   | .inr (.inl hR) => .inr (.inl (Nat.lt_of_le_of_lt h₁₂.2.1 hR))
   | .inr (.inr hC) => .inr (.inr (Nat.lt_of_le_of_lt h₁₂.2.2 hC))⟩

theorem renewalCapacityStrict_trans {B R K C₁ C₂ C₃ : Type}
    {P₁ : MixedTradeoffProfile B R K C₁} {P₂ : MixedTradeoffProfile B R K C₂}
    {P₃ : MixedTradeoffProfile B R K C₃}
    (h₁₂ : RenewalCapacityStrict P₁ P₂) (h₂₃ : RenewalCapacityStrict P₂ P₃) :
    RenewalCapacityStrict P₁ P₃ :=
  renewalCapacityStrict_trans_left h₁₂ h₂₃.1

/-- Bridge from `OpenCarrierWidening`: any `FaithfulCapacityEmbedding` yields `RenewalCapacityLe`. -/
theorem faithfulCapacityEmbedding_gives_renewalCapacityLe {B R K C₁ C₂ : Type}
    {P₁ : MixedTradeoffProfile B R K C₁} {P₂ : MixedTradeoffProfile B R K C₂}
    {rel : C₁ → C₂ → Prop}
    (hEmb : FaithfulCapacityEmbedding P₁.turnover P₂.turnover rel) :
    RenewalCapacityLe P₁ P₂ :=
  let hMono := faithfulCapacityEmbedding_mono hEmb
  ⟨hMono.surplusAtLeast, hMono.renewingLe, hMono.coupledLe⟩

/-- Bridge from `OpenCarrierWidening`: any `StrictRelationalCapacityWidens` yields
`RenewalCapacityStrict`. -/
theorem strictRelationalCapacityWidens_gives_renewalCapacityStrict {B R K C₁ C₂ : Type}
    {P₁ : MixedTradeoffProfile B R K C₁} {P₂ : MixedTradeoffProfile B R K C₂}
    (hWide : StrictRelationalCapacityWidens P₁.turnover P₂.turnover) :
    RenewalCapacityStrict P₁ P₂ :=
  match hWide with
  | ⟨_, hEmb, hStrict⟩ => ⟨faithfulCapacityEmbedding_gives_renewalCapacityLe hEmb, hStrict⟩

/-! ### Axis 3: Structural Relational Richness (`RelationalRichnessLe`, `RelationalRichnessStrict`) -/

/-- Weak structural relational-richness order: `P₂` keeps every active non-isomorphic relation class
and every context survival of `P₁`. -/
def RelationalRichnessLe {B R K C₁ C₂ : Type}
    (P₁ : MixedTradeoffProfile B R K C₁) (P₂ : MixedTradeoffProfile B R K C₂) : Prop :=
  Included P₁.hasRelClass P₂.hasRelClass ∧ Included P₁.ctxSurvives P₂.ctxSurvives

/-- Strict structural relational-richness order: `RelationalRichnessLe` with strict inclusion in
either active relation classes or context survival. -/
def RelationalRichnessStrict {B R K C₁ C₂ : Type}
    (P₁ : MixedTradeoffProfile B R K C₁) (P₂ : MixedTradeoffProfile B R K C₂) : Prop :=
  RelationalRichnessLe P₁ P₂ ∧
  (StrictIncluded P₁.hasRelClass P₂.hasRelClass ∨ StrictIncluded P₁.ctxSurvives P₂.ctxSurvives)

theorem relationalRichnessLe_refl {B R K C : Type} (P : MixedTradeoffProfile B R K C) :
    RelationalRichnessLe P P :=
  ⟨Included.refl P.hasRelClass, Included.refl P.ctxSurvives⟩

theorem relationalRichnessLe_trans {B R K C₁ C₂ C₃ : Type}
    {P₁ : MixedTradeoffProfile B R K C₁} {P₂ : MixedTradeoffProfile B R K C₂}
    {P₃ : MixedTradeoffProfile B R K C₃}
    (h₁₂ : RelationalRichnessLe P₁ P₂) (h₂₃ : RelationalRichnessLe P₂ P₃) :
    RelationalRichnessLe P₁ P₃ :=
  ⟨Included.trans h₁₂.1 h₂₃.1, Included.trans h₁₂.2 h₂₃.2⟩

theorem relationalRichnessStrict_irrefl {B R K C : Type} (P : MixedTradeoffProfile B R K C) :
    ¬ RelationalRichnessStrict P P := by
  intro ⟨_, hStrict⟩
  match hStrict with
  | .inl hR => exact StrictIncluded.irrefl _ hR
  | .inr hK => exact StrictIncluded.irrefl _ hK

theorem relationalRichnessStrict_trans_left {B R K C₁ C₂ C₃ : Type}
    {P₁ : MixedTradeoffProfile B R K C₁} {P₂ : MixedTradeoffProfile B R K C₂}
    {P₃ : MixedTradeoffProfile B R K C₃}
    (h₁₂ : RelationalRichnessStrict P₁ P₂) (h₂₃ : RelationalRichnessLe P₂ P₃) :
    RelationalRichnessStrict P₁ P₃ :=
  ⟨relationalRichnessLe_trans h₁₂.1 h₂₃,
   match h₁₂.2 with
   | .inl hR => .inl ⟨Included.trans h₁₂.1.1 h₂₃.1, fun back => hR.2 (Included.trans h₂₃.1 back)⟩
   | .inr hK => .inr ⟨Included.trans h₁₂.1.2 h₂₃.2, fun back => hK.2 (Included.trans h₂₃.2 back)⟩⟩

theorem relationalRichnessStrict_trans_right {B R K C₁ C₂ C₃ : Type}
    {P₁ : MixedTradeoffProfile B R K C₁} {P₂ : MixedTradeoffProfile B R K C₂}
    {P₃ : MixedTradeoffProfile B R K C₃}
    (h₁₂ : RelationalRichnessLe P₁ P₂) (h₂₃ : RelationalRichnessStrict P₂ P₃) :
    RelationalRichnessStrict P₁ P₃ :=
  ⟨relationalRichnessLe_trans h₁₂ h₂₃.1,
   match h₂₃.2 with
   | .inl hR => .inl ⟨Included.trans h₁₂.1 h₂₃.1.1, fun back => hR.2 (Included.trans back h₁₂.1)⟩
   | .inr hK => .inr ⟨Included.trans h₁₂.2 h₂₃.1.2, fun back => hK.2 (Included.trans back h₁₂.2)⟩⟩

theorem relationalRichnessStrict_trans {B R K C₁ C₂ C₃ : Type}
    {P₁ : MixedTradeoffProfile B R K C₁} {P₂ : MixedTradeoffProfile B R K C₂}
    {P₃ : MixedTradeoffProfile B R K C₃}
    (h₁₂ : RelationalRichnessStrict P₁ P₂) (h₂₃ : RelationalRichnessStrict P₂ P₃) :
    RelationalRichnessStrict P₁ P₃ :=
  relationalRichnessStrict_trans_left h₁₂ h₂₃.1

/-- `RelationalRichnessLe` is monotone in `relClassCount` (using `OpenCarrierWidening.list_length_le_of_rel`). -/
theorem relationalRichnessLe_count_le {B R K C₁ C₂ : Type}
    {P₁ : MixedTradeoffProfile B R K C₁} {P₂ : MixedTradeoffProfile B R K C₂}
    (hRich : RelationalRichnessLe P₁ P₂) :
    P₁.relClassCount ≤ P₂.relClassCount :=
  list_length_le_of_rel P₁.relClassesDistinct Eq
    (fun r hr => ⟨r, hRich.1 r hr, rfl⟩)
    (fun _ _ _ _ _ _ h1 h2 => h1.trans h2.symm)

/-- An extra active relation class `rStar ∈ P₂.relClasses` absent from `P₁.relClasses` makes
`relClassCount` strictly larger (`P₁.relClassCount < P₂.relClassCount`). -/
theorem relClassCount_lt_of_extra_class {B R K C₁ C₂ : Type}
    {P₁ : MixedTradeoffProfile B R K C₁} {P₂ : MixedTradeoffProfile B R K C₂}
    (hSub : Included P₁.hasRelClass P₂.hasRelClass)
    {rStar : R} (hrMem : rStar ∈ P₂.relClasses) (hrFresh : rStar ∉ P₁.relClasses) :
    P₁.relClassCount < P₂.relClassCount := by
  match List.append_of_mem hrMem with
  | ⟨p, q, hSplit⟩ =>
    have hLe : P₁.relClasses.length ≤ (p ++ q).length :=
      list_length_le_of_rel P₁.relClassesDistinct Eq
        (fun r hr =>
          have hNe : r ≠ rStar := fun hEq => hrFresh (Eq.subst (motive := (· ∈ P₁.relClasses)) hEq hr)
          have hm : r ∈ p ++ rStar :: q := Eq.subst (motive := fun l => r ∈ l) hSplit (hSub r hr)
          ⟨r, mem_remove hNe hm, rfl⟩)
        (fun _ _ _ _ _ _ h1 h2 => h1.trans h2.symm)
    have hLen : P₂.relClasses.length = (p ++ q).length + 1 :=
      (congrArg List.length hSplit).trans
        ((ListTests.length_append p (rStar :: q)).trans
          ((Nat.add_succ _ _).trans (congrArg Nat.succ (ListTests.length_append p q).symm)))
    exact Eq.subst (motive := fun k => P₁.relClassCount < k) hLen.symm (Nat.lt_succ_of_le hLe)

/-! ### Combined 3-Axis Non-Scalar Partial Order (`ThreeAxisLe`, `ThreeAxisStrict`) -/

/-- **3-axis non-scalar partial order (`ThreeAxisLe`):**
`P₂` is weakly above `P₁` iff either `P₂` strictly improves the `J1` basic-floor tier
(`BasicFloorStrict`), or `P₁` and `P₂` match on the `J1` basic-floor tier (`BasicFloorEqual`)
and `P₂` dominates `P₁` on BOTH renewal capacity (`RenewalCapacityLe`) and structural relational
richness (`RelationalRichnessLe`). -/
def ThreeAxisLe {B R K C₁ C₂ : Type}
    (P₁ : MixedTradeoffProfile B R K C₁) (P₂ : MixedTradeoffProfile B R K C₂) : Prop :=
  BasicFloorStrict P₁ P₂ ∨
    (BasicFloorEqual P₁ P₂ ∧ RenewalCapacityLe P₁ P₂ ∧ RelationalRichnessLe P₁ P₂)

/-- **Strict 3-axis non-scalar partial order (`ThreeAxisStrict`):**
either `BasicFloorStrict`, or tied `J1` basic floor with `RenewalCapacityLe`, `RelationalRichnessLe`,
and strict gain on at least one of the two optional axes (`RenewalCapacityStrict ∨
RelationalRichnessStrict`). -/
def ThreeAxisStrict {B R K C₁ C₂ : Type}
    (P₁ : MixedTradeoffProfile B R K C₁) (P₂ : MixedTradeoffProfile B R K C₂) : Prop :=
  BasicFloorStrict P₁ P₂ ∨
    (BasicFloorEqual P₁ P₂ ∧ RenewalCapacityLe P₁ P₂ ∧ RelationalRichnessLe P₁ P₂ ∧
      (RenewalCapacityStrict P₁ P₂ ∨ RelationalRichnessStrict P₁ P₂))

theorem threeAxisLe_refl {B R K C : Type} (P : MixedTradeoffProfile B R K C) :
    ThreeAxisLe P P :=
  .inr ⟨basicFloorEqual_refl P, renewalCapacityLe_refl P, relationalRichnessLe_refl P⟩

theorem threeAxisLe_trans {B R K C₁ C₂ C₃ : Type}
    {P₁ : MixedTradeoffProfile B R K C₁} {P₂ : MixedTradeoffProfile B R K C₂}
    {P₃ : MixedTradeoffProfile B R K C₃}
    (h₁₂ : ThreeAxisLe P₁ P₂) (h₂₃ : ThreeAxisLe P₂ P₃) :
    ThreeAxisLe P₁ P₃ :=
  match h₁₂, h₂₃ with
  | .inl hB₁₂, .inl hB₂₃ => .inl (basicFloorStrict_trans hB₁₂ hB₂₃)
  | .inl hB₁₂, .inr ⟨hEq₂₃, _, _⟩ =>
    .inl ⟨basicFloorLe_trans hB₁₂.1 hEq₂₃.1, fun back => hB₁₂.2 (basicFloorLe_trans hEq₂₃.1 back)⟩
  | .inr ⟨hEq₁₂, _, _⟩, .inl hB₂₃ =>
    .inl ⟨basicFloorLe_trans hEq₁₂.1 hB₂₃.1, fun back => hB₂₃.2 (basicFloorLe_trans back hEq₁₂.1)⟩
  | .inr ⟨hEq₁₂, hCap₁₂, hRich₁₂⟩, .inr ⟨hEq₂₃, hCap₂₃, hRich₂₃⟩ =>
    .inr ⟨basicFloorEqual_trans hEq₁₂ hEq₂₃,
          renewalCapacityLe_trans hCap₁₂ hCap₂₃,
          relationalRichnessLe_trans hRich₁₂ hRich₂₃⟩

theorem threeAxisStrict_irrefl {B R K C : Type} (P : MixedTradeoffProfile B R K C) :
    ¬ ThreeAxisStrict P P := by
  intro hStrict
  match hStrict with
  | .inl hB => exact basicFloorStrict_irrefl P hB
  | .inr ⟨_, _, _, .inl hCap⟩ => exact renewalCapacityStrict_irrefl P hCap
  | .inr ⟨_, _, _, .inr hRich⟩ => exact relationalRichnessStrict_irrefl P hRich

theorem threeAxisStrict_implies_le {B R K C₁ C₂ : Type}
    {P₁ : MixedTradeoffProfile B R K C₁} {P₂ : MixedTradeoffProfile B R K C₂}
    (hStrict : ThreeAxisStrict P₁ P₂) : ThreeAxisLe P₁ P₂ :=
  match hStrict with
  | .inl hB => .inl hB
  | .inr ⟨hEq, hCap, hRich, _⟩ => .inr ⟨hEq, hCap, hRich⟩

theorem threeAxisStrict_trans_left {B R K C₁ C₂ C₃ : Type}
    {P₁ : MixedTradeoffProfile B R K C₁} {P₂ : MixedTradeoffProfile B R K C₂}
    {P₃ : MixedTradeoffProfile B R K C₃}
    (h₁₂ : ThreeAxisStrict P₁ P₂) (h₂₃ : ThreeAxisLe P₂ P₃) :
    ThreeAxisStrict P₁ P₃ :=
  match h₁₂, h₂₃ with
  | .inl hB₁₂, .inl hB₂₃ => .inl (basicFloorStrict_trans hB₁₂ hB₂₃)
  | .inl hB₁₂, .inr ⟨hEq₂₃, _, _⟩ =>
    .inl ⟨basicFloorLe_trans hB₁₂.1 hEq₂₃.1, fun back => hB₁₂.2 (basicFloorLe_trans hEq₂₃.1 back)⟩
  | .inr ⟨hEq₁₂, _, _, _⟩, .inl hB₂₃ =>
    .inl ⟨basicFloorLe_trans hEq₁₂.1 hB₂₃.1, fun back => hB₂₃.2 (basicFloorLe_trans back hEq₁₂.1)⟩
  | .inr ⟨hEq₁₂, hCap₁₂, hRich₁₂, hOr⟩, .inr ⟨hEq₂₃, hCap₂₃, hRich₂₃⟩ =>
    .inr ⟨basicFloorEqual_trans hEq₁₂ hEq₂₃,
          renewalCapacityLe_trans hCap₁₂ hCap₂₃,
          relationalRichnessLe_trans hRich₁₂ hRich₂₃,
          match hOr with
          | .inl hCS => .inl (renewalCapacityStrict_trans_left hCS hCap₂₃)
          | .inr hRS => .inr (relationalRichnessStrict_trans_left hRS hRich₂₃)⟩

theorem threeAxisStrict_trans_right {B R K C₁ C₂ C₃ : Type}
    {P₁ : MixedTradeoffProfile B R K C₁} {P₂ : MixedTradeoffProfile B R K C₂}
    {P₃ : MixedTradeoffProfile B R K C₃}
    (h₁₂ : ThreeAxisLe P₁ P₂) (h₂₃ : ThreeAxisStrict P₂ P₃) :
    ThreeAxisStrict P₁ P₃ :=
  match h₁₂, h₂₃ with
  | .inl hB₁₂, .inl hB₂₃ => .inl (basicFloorStrict_trans hB₁₂ hB₂₃)
  | .inl hB₁₂, .inr ⟨hEq₂₃, _, _, _⟩ =>
    .inl ⟨basicFloorLe_trans hB₁₂.1 hEq₂₃.1, fun back => hB₁₂.2 (basicFloorLe_trans hEq₂₃.1 back)⟩
  | .inr ⟨hEq₁₂, _, _⟩, .inl hB₂₃ =>
    .inl ⟨basicFloorLe_trans hEq₁₂.1 hB₂₃.1, fun back => hB₂₃.2 (basicFloorLe_trans back hEq₁₂.1)⟩
  | .inr ⟨hEq₁₂, hCap₁₂, hRich₁₂⟩, .inr ⟨hEq₂₃, hCap₂₃, hRich₂₃, hOr⟩ =>
    .inr ⟨basicFloorEqual_trans hEq₁₂ hEq₂₃,
          renewalCapacityLe_trans hCap₁₂ hCap₂₃,
          relationalRichnessLe_trans hRich₁₂ hRich₂₃,
          match hOr with
          | .inl hCS => .inl (renewalCapacityStrict_trans_right hCap₁₂ hCS)
          | .inr hRS => .inr (relationalRichnessStrict_trans_right hRich₁₂ hRS)⟩

theorem threeAxisStrict_trans {B R K C₁ C₂ C₃ : Type}
    {P₁ : MixedTradeoffProfile B R K C₁} {P₂ : MixedTradeoffProfile B R K C₂}
    {P₃ : MixedTradeoffProfile B R K C₃}
    (h₁₂ : ThreeAxisStrict P₁ P₂) (h₂₃ : ThreeAxisStrict P₂ P₃) :
    ThreeAxisStrict P₁ P₃ :=
  threeAxisStrict_trans_left h₁₂ (threeAxisStrict_implies_le h₂₃)

/-- **J1 Basic-Floor Anchor (`threeAxis_j1_anchor`):**
Retaining every basic floor/claim of `P₁` and holding one `P₁` lacks puts `P₂` strictly above `P₁`
in `ThreeAxisStrict` regardless of optional capacity or relational richness. -/
theorem threeAxis_j1_anchor {B R K C₁ C₂ : Type}
    {P₁ : MixedTradeoffProfile B R K C₁} {P₂ : MixedTradeoffProfile B R K C₂}
    (hRetain : BasicFloorLe P₁ P₂) (c : Sum Unit B)
    (hHeld : P₂.effectiveBasic c) (hLacks : ¬ P₁.effectiveBasic c) :
    ThreeAxisStrict P₁ P₂ :=
  .inl (StrictIncluded.of_witness hRetain c hHeld hLacks)

/-- **J1 No-Trade Rule (`threeAxis_j1_no_trade`):**
Losing `FloorSafe` or any basic claim `c` keeps `P₂` from rising above `P₁` in `ThreeAxisLe` (and
`ThreeAxisStrict`), whatever renewal capacity or relational richness `P₂` adds. -/
theorem threeAxis_j1_no_trade {B R K C₁ C₂ : Type}
    {P₁ : MixedTradeoffProfile B R K C₁} {P₂ : MixedTradeoffProfile B R K C₂}
    (c : Sum Unit B) (hHeld : P₁.effectiveBasic c) (hLost : ¬ P₂.effectiveBasic c) :
    ¬ ThreeAxisLe P₁ P₂ ∧ ¬ ThreeAxisStrict P₁ P₂ :=
  have hNotLe : ¬ ThreeAxisLe P₁ P₂ := fun hLe => match hLe with
    | .inl hB => hLost (hB.1 c hHeld)
    | .inr ⟨hEq, _, _⟩ => hLost (hEq.1 c hHeld)
  ⟨hNotLe, fun hSt => hNotLe (threeAxisStrict_implies_le hSt)⟩

/-- **Bridge to `Becoming.Lexical.BasicPriority`:**
When `better` satisfies `Lexical.BasicPriority` on `effectiveBasic` and an optional gain tier
`gain` on a fixed profile family `H → MixedTradeoffProfile B R K C`, `ThreeAxisStrict` on the
basic tier (`BasicFloorStrict`) forces `better` (`J1` anchor) and any basic loss refutes both
`ThreeAxisLe` and `better` (`BasicPriority.no_trade`). -/
theorem threeAxis_lexical_basicPriority_bridge {H B R K C G : Type}
    (toProf : H → MixedTradeoffProfile B R K C)
    (gain : H → G → Prop) (better : H → H → Prop)
    (hPrio : BasicPriority (fun h => (toProf h).effectiveBasic) gain better) :
    (∀ a b, BasicFloorStrict (toProf b) (toProf a) → ThreeAxisStrict (toProf b) (toProf a) ∧ better a b) ∧
    (∀ a b c, (toProf b).effectiveBasic c → ¬ (toProf a).effectiveBasic c →
      ¬ ThreeAxisLe (toProf b) (toProf a) ∧ ¬ better a b) :=
  ⟨fun a b hB => ⟨.inl hB, (hPrio.iff a b).mpr (.inl hB)⟩,
   fun a b c hHeld hLost =>
     ⟨(threeAxis_j1_no_trade (P₁ := toProf b) (P₂ := toProf a) c hHeld hLost).1,
      hPrio.no_trade (a := a) (b := b) c hHeld hLost⟩⟩

/-! ## 2. Sharp Incomparability Zone for Mixed Parts (`mixed_parts_incomparable_without_explicit_premise`) -/

set_option genInjectivity false in
/-- Structural basic-floor marker shared across mixed tradeoff examples. -/
inductive StructuralBasic : Type where
  | coreViable

set_option genInjectivity false in
/-- Distinct non-isomorphic active relation classes. -/
inductive StructuralRelClass : Type where
  | selfLoop
  | twoCycle
  | threeCycle
  | coupledBridge

set_option genInjectivity false in
/-- Crossed evaluation contexts distinguishing capacity-rich vs relationally-rich profiles. -/
inductive StructuralCtx : Type where
  | highCapacity
  | highRichness
  | fixedLoopSurvival
  | threeCycleSurvival

set_option genInjectivity false in
/-- Carrier type for mixed profile A (higher renewal capacity, narrower relation-class repertoire). -/
inductive CapRichAChan : Type where
  | hub
  | leafA
  | leafB

set_option genInjectivity false in
/-- Carrier type for mixed profile B (lower renewal capacity, richer non-isomorphic relation classes). -/
inductive CapRichBChan : Type where
  | node0
  | node1
  | node2

theorem distinct_capRichA : Distinct ([CapRichAChan.hub, CapRichAChan.leafA, CapRichAChan.leafB]) :=
  ⟨(fun hm => match mem_cons_cases hm with
    | .inl h => nomatch h
    | .inr hm' => match mem_cons_cases hm' with
      | .inl h => nomatch h
      | .inr h => nomatch h),
   ⟨(fun hm => match mem_cons_cases hm with
     | .inl h => nomatch h
     | .inr h => nomatch h),
    ⟨ListTests.not_mem_nil, trivial⟩⟩⟩

theorem distinct_capRichB : Distinct ([CapRichBChan.node0, CapRichBChan.node1, CapRichBChan.node2]) :=
  ⟨(fun hm => match mem_cons_cases hm with
    | .inl h => nomatch h
    | .inr hm' => match mem_cons_cases hm' with
      | .inl h => nomatch h
      | .inr h => nomatch h),
   ⟨(fun hm => match mem_cons_cases hm with
     | .inl h => nomatch h
     | .inr h => nomatch h),
    ⟨ListTests.not_mem_nil, trivial⟩⟩⟩

theorem distinct_relClass_two :
    Distinct ([StructuralRelClass.selfLoop, StructuralRelClass.twoCycle]) :=
  ⟨(fun hm => match mem_cons_cases hm with
    | .inl h => nomatch h
    | .inr h => nomatch h),
   ⟨ListTests.not_mem_nil, trivial⟩⟩

theorem distinct_relClass_four :
    Distinct ([StructuralRelClass.selfLoop, StructuralRelClass.twoCycle,
      StructuralRelClass.threeCycle, StructuralRelClass.coupledBridge]) :=
  ⟨(fun hm => match mem_cons_cases hm with
    | .inl h => nomatch h
    | .inr hm' => match mem_cons_cases hm' with
      | .inl h => nomatch h
      | .inr hm'' => match mem_cons_cases hm'' with
        | .inl h => nomatch h
        | .inr h => nomatch h),
   ⟨(fun hm => match mem_cons_cases hm with
     | .inl h => nomatch h
     | .inr hm' => match mem_cons_cases hm' with
       | .inl h => nomatch h
       | .inr h => nomatch h),
    ⟨(fun hm => match mem_cons_cases hm with
      | .inl h => nomatch h
      | .inr h => nomatch h),
     ⟨ListTests.not_mem_nil, trivial⟩⟩⟩⟩

theorem distinct_relClass_three : Distinct ([StructuralRelClass.threeCycle]) :=
  ⟨ListTests.not_mem_nil, trivial⟩

def capRichACoupled (a b : CapRichAChan) : Bool :=
  match a with
  | .hub => match b with | .hub => false | .leafA => true | .leafB => true
  | .leafA => match b with | .hub => true | .leafA => false | .leafB => true
  | .leafB => match b with | .hub => true | .leafA => true | .leafB => false

theorem capRichACoupled_symm (a b : CapRichAChan) :
    capRichACoupled a b = capRichACoupled b a := by
  cases a <;> cases b <;> rfl

def capRichBCoupled (a b : CapRichBChan) : Bool :=
  match a with
  | .node0 => match b with | .node0 => false | .node1 => true | .node2 => false
  | .node1 => match b with | .node0 => true | .node1 => false | .node2 => false
  | .node2 => false

theorem capRichBCoupled_symm (a b : CapRichBChan) :
    capRichBCoupled a b = capRichBCoupled b a := by
  cases a <;> cases b <;> rfl

/-- Turnover profile for `mixCapRichA`: `totalGives = 7`, `totalTakes = 1`, `floorNeed = 1`
(`FloorSafe`), `renewingCount = 3`, `coupledPairCount = 3`. -/
def capRichATurnover : RelationalTurnoverProfile CapRichAChan where
  sys :=
    { step := fun a b =>
        (a = .hub ∧ b = .hub) ∨ (a = .leafA ∧ b = .leafB) ∨ (a = .leafB ∧ b = .leafA)
      admits := fun _ => True }
  active := [.hub, .leafA, .leafB]
  activeDistinct := distinct_capRichA
  activeAdmitted _ _ := trivial
  renewing _ := true
  coupled := capRichACoupled
  coupledSymm := capRichACoupled_symm
  gives c := match c with | .hub => 3 | .leafA => 2 | .leafB => 2
  takes c := match c with | .hub => 1 | .leafA => 0 | .leafB => 0
  floorNeed := 1

/-- Turnover profile for `mixCapRichB`: `totalGives = 4`, `totalTakes = 1`, `floorNeed = 1`
(`FloorSafe`), `renewingCount = 2`, `coupledPairCount = 1`. -/
def capRichBTurnover : RelationalTurnoverProfile CapRichBChan where
  sys :=
    { step := fun a b =>
        (a = .node0 ∧ b = .node1) ∨ (a = .node1 ∧ b = .node2) ∨ (a = .node2 ∧ b = .node0)
      admits := fun _ => True }
  active := [.node0, .node1, .node2]
  activeDistinct := distinct_capRichB
  activeAdmitted _ _ := trivial
  renewing c := match c with | .node0 => true | .node1 => true | .node2 => false
  coupled := capRichBCoupled
  coupledSymm := capRichBCoupled_symm
  gives c := match c with | .node0 => 2 | .node1 => 1 | .node2 => 1
  takes c := match c with | .node0 => 1 | .node1 => 0 | .node2 => 0
  floorNeed := 1

/-- Mixed profile A: higher renewal capacity (`Surplus = 7 - 1`, `3` renewing, `3` coupled pairs),
narrower relation-class repertoire (`2` classes: `.selfLoop`, `.twoCycle`). -/
def mixCapRichA :
    MixedTradeoffProfile StructuralBasic StructuralRelClass StructuralCtx CapRichAChan where
  turnover := capRichATurnover
  basicHeld _ := True
  relClasses := [.selfLoop, .twoCycle]
  relClassesDistinct := distinct_relClass_two
  ctxSurvives k := match k with
    | .highCapacity => True
    | .fixedLoopSurvival => True
    | .highRichness => False
    | .threeCycleSurvival => False

/-- Mixed profile B: lower renewal capacity (`Surplus = 4 - 1`, `2` renewing, `1` coupled pair),
richer relation-class repertoire (`4` classes: `.selfLoop`, `.twoCycle`, `.threeCycle`,
`.coupledBridge`). -/
def mixCapRichB :
    MixedTradeoffProfile StructuralBasic StructuralRelClass StructuralCtx CapRichBChan where
  turnover := capRichBTurnover
  basicHeld _ := True
  relClasses := [.selfLoop, .twoCycle, .threeCycle, .coupledBridge]
  relClassesDistinct := distinct_relClass_four
  ctxSurvives k := match k with
    | .highCapacity => False
    | .fixedLoopSurvival => False
    | .highRichness => True
    | .threeCycleSurvival => True

/-- Equal-capacity mixed profile lifting `OpenCarrierWidening.mixedTrajA` (`2`-cycle + self-loop). -/
def mixOrderTrajA :
    MixedTradeoffProfile StructuralBasic StructuralRelClass StructuralCtx MixedTrajAChan where
  turnover := mixedTrajA
  basicHeld _ := True
  relClasses := [.selfLoop, .twoCycle]
  relClassesDistinct := distinct_relClass_two
  ctxSurvives k := match k with
    | .fixedLoopSurvival => True
    | .highCapacity => False
    | .highRichness => False
    | .threeCycleSurvival => False

/-- Equal-capacity mixed profile lifting `OpenCarrierWidening.mixedTrajB` (`3`-cycle). -/
def mixOrderTrajB :
    MixedTradeoffProfile StructuralBasic StructuralRelClass StructuralCtx MixedTrajBChan where
  turnover := mixedTrajB
  basicHeld _ := True
  relClasses := [.threeCycle]
  relClassesDistinct := distinct_relClass_three
  ctxSurvives k := match k with
    | .threeCycleSurvival => True
    | .highCapacity => False
    | .highRichness => False
    | .fixedLoopSurvival => False

theorem mixCapRichA_floorSafe : mixCapRichA.turnover.FloorSafe := by
  show 1 + 1 ≤ 7; decide

theorem mixCapRichB_floorSafe : mixCapRichB.turnover.FloorSafe := by
  show 1 + 1 ≤ 4; decide

theorem mixCapRich_basicEqual : BasicFloorEqual mixCapRichA mixCapRichB :=
  ⟨fun x _ => match x with
    | .inl () => mixCapRichB_floorSafe
    | .inr .coreViable => trivial,
   fun x _ => match x with
    | .inl () => mixCapRichA_floorSafe
    | .inr .coreViable => trivial⟩

theorem mixCapRich_capacity_BA : RenewalCapacityStrict mixCapRichB mixCapRichA := by
  refine ⟨⟨?_, ?_, ?_⟩, .inl ?_⟩
  · show 1 + 4 ≤ 1 + 7; decide
  · show 2 ≤ 3; decide
  · show 1 ≤ 3; decide
  · show 1 + 4 < 1 + 7; decide

theorem mixCapRich_A_not_richness_B : ¬ RelationalRichnessLe mixCapRichA mixCapRichB := by
  intro hRich
  exact hRich.2 .highCapacity trivial

theorem mixCapRich_B_not_richness_A : ¬ RelationalRichnessLe mixCapRichB mixCapRichA := by
  intro hRich
  have hMem := hRich.1 .threeCycle (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  cases mem_cons_cases hMem with
  | inl h => exact nomatch h
  | inr hm => cases mem_cons_cases hm with
    | inl h => exact nomatch h
    | inr h => exact nomatch h

theorem mixCapRich_incomparable :
    ¬ ThreeAxisLe mixCapRichA mixCapRichB ∧ ¬ ThreeAxisLe mixCapRichB mixCapRichA := by
  refine ⟨?_, ?_⟩
  · intro hAB
    match hAB with
    | .inl hB => exact hB.2 mixCapRich_basicEqual.2
    | .inr ⟨_, _, hRich⟩ => exact mixCapRich_A_not_richness_B hRich
  · intro hBA
    match hBA with
    | .inl hB => exact hB.2 mixCapRich_basicEqual.1
    | .inr ⟨_, _, hRich⟩ => exact mixCapRich_B_not_richness_A hRich

theorem mixOrderTraj_basicEqual : BasicFloorEqual mixOrderTrajA mixOrderTrajB :=
  ⟨fun x _ => match x with
    | .inl () => by show 3 + 1 ≤ 6; decide
    | .inr .coreViable => trivial,
   fun x _ => match x with
    | .inl () => by show 3 + 1 ≤ 6; decide
    | .inr .coreViable => trivial⟩

theorem mixOrderTraj_equal_capacity :
    RenewalCapacityLe mixOrderTrajA mixOrderTrajB ∧
    RenewalCapacityLe mixOrderTrajB mixOrderTrajA :=
  ⟨⟨by show 3 + 6 ≤ 3 + 6; decide, Nat.le_refl _, Nat.le_refl _⟩,
   ⟨by show 3 + 6 ≤ 3 + 6; decide, Nat.le_refl _, Nat.le_refl _⟩⟩

theorem mixOrderTraj_incomparable :
    ¬ ThreeAxisLe mixOrderTrajA mixOrderTrajB ∧ ¬ ThreeAxisLe mixOrderTrajB mixOrderTrajA := by
  refine ⟨?_, ?_⟩
  · intro hAB
    match hAB with
    | .inl hB => exact hB.2 mixOrderTraj_basicEqual.2
    | .inr ⟨_, _, hRich⟩ => exact hRich.2 .fixedLoopSurvival trivial
  · intro hBA
    match hBA with
    | .inl hB => exact hB.2 mixOrderTraj_basicEqual.1
    | .inr ⟨_, _, hRich⟩ => exact hRich.2 .threeCycleSurvival trivial

set_option genInjectivity false in
/-- Named witness structure (Gate 3b) for the sharp mixed-part incomparability zone without an
explicit declared tradeoff premise. -/
structure MixedIncomparabilityWitness : Prop where
  capRichFloorSafeA : mixCapRichA.turnover.FloorSafe
  capRichFloorSafeB : mixCapRichB.turnover.FloorSafe
  capRichBasicEqual : BasicFloorEqual mixCapRichA mixCapRichB
  capRichCapacityStrictBA : RenewalCapacityStrict mixCapRichB mixCapRichA
  capRichRelCountLtAB : mixCapRichA.relClassCount < mixCapRichB.relClassCount
  capRichNotThreeAxisAB : ¬ ThreeAxisLe mixCapRichA mixCapRichB
  capRichNotThreeAxisBA : ¬ ThreeAxisLe mixCapRichB mixCapRichA
  capRichNotStrictAB : ¬ ThreeAxisStrict mixCapRichA mixCapRichB
  capRichNotStrictBA : ¬ ThreeAxisStrict mixCapRichB mixCapRichA
  trajEqualCapacityAB : RenewalCapacityLe mixOrderTrajA mixOrderTrajB
  trajEqualCapacityBA : RenewalCapacityLe mixOrderTrajB mixOrderTrajA
  trajNotThreeAxisAB : ¬ ThreeAxisLe mixOrderTrajA mixOrderTrajB
  trajNotThreeAxisBA : ¬ ThreeAxisLe mixOrderTrajB mixOrderTrajA
  trajNotWidensAB : ¬ RelationalCapacityWidens mixOrderTrajA.turnover mixOrderTrajB.turnover
  trajNotWidensBA : ¬ RelationalCapacityWidens mixOrderTrajB.turnover mixOrderTrajA.turnover

/-- **Sharp Mixed-Part Incomparability Theorem (`mixed_parts_incomparable_without_explicit_premise`,
`0` axioms):**
Without an extra declared tradeoff premise, mixed parts trading renewal capacity against structural
relational richness (as well as equal-capacity crossed-relation trajectories) are both `FloorSafe`
yet mutually incomparable under `ThreeAxisLe`, `ThreeAxisStrict`, and `RelationalCapacityWidens`. -/
theorem mixed_parts_incomparable_without_explicit_premise : MixedIncomparabilityWitness where
  capRichFloorSafeA := mixCapRichA_floorSafe
  capRichFloorSafeB := mixCapRichB_floorSafe
  capRichBasicEqual := mixCapRich_basicEqual
  capRichCapacityStrictBA := mixCapRich_capacity_BA
  capRichRelCountLtAB := by show 2 < 4; decide
  capRichNotThreeAxisAB := mixCapRich_incomparable.1
  capRichNotThreeAxisBA := mixCapRich_incomparable.2
  capRichNotStrictAB := fun h => mixCapRich_incomparable.1 (threeAxisStrict_implies_le h)
  capRichNotStrictBA := fun h => mixCapRich_incomparable.2 (threeAxisStrict_implies_le h)
  trajEqualCapacityAB := mixOrderTraj_equal_capacity.1
  trajEqualCapacityBA := mixOrderTraj_equal_capacity.2
  trajNotThreeAxisAB := mixOrderTraj_incomparable.1
  trajNotThreeAxisBA := mixOrderTraj_incomparable.2
  trajNotWidensAB := mixedTraj_not_widens_AB
  trajNotWidensBA := mixedTraj_not_widens_BA

/-! ## 3. Anti-Scalarity Wall via `Becoming.Kernel.Enriched.total_refutes_crossed_relations` -/

/-- **General Anti-Scalarity Theorem (`anti_scalarity_refutes_total_flattening`, `0` axioms):**
Directly invokes `Becoming.Kernel.Enriched.total_refutes_crossed_relations` and
`total_safe_iff_nested`: whenever two states `a, b : S` cross on contexts `c, d : K'`, NO scalar
flattening `score : S → V` into ANY `TotalPreorder V` preserves survival across all contexts. -/
theorem anti_scalarity_refutes_total_flattening {K' S V : Type}
    (live : K' → S → Prop) (P : TotalPreorder V) (score : S → V)
    {c d : K'} {a b : S}
    (hCA : live c a) (hCnB : ¬ live c b) (hDB : live d b) (hDnA : ¬ live d a) :
    ¬ SafeOrder live (fun x y => P.le (score x) (score y)) ∧
    ¬ NestedProfiles live ∧
    ¬ (∃ T : TotalPreorder S, SafeOrder live T.le) :=
  let hNotNest : ¬ NestedProfiles live := fun hNest => match hNest a b with
    | .inl hAB => hCnB (hAB c hCA)
    | .inr hBA => hDnA (hBA d hDB)
  ⟨total_refutes_crossed_relations live (fun x y => P.le (score x) (score y))
     (fun x y => P.total (score x) (score y)) hCA hCnB hDB hDnA,
   hNotNest,
   fun hEx => hNotNest ((total_safe_iff_nested live).mp hEx)⟩

/-- Contextual survival selector for the mixed capacity-vs-richness pair `(mixCapRichA, mixCapRichB)`. -/
def capRichLive (k : StructuralCtx) (isA : Bool) : Prop :=
  Bool.casesOn isA (mixCapRichB.ctxSurvives k) (mixCapRichA.ctxSurvives k)

/-- Contextual survival selector for the mixed equal-capacity pair `(mixOrderTrajA, mixOrderTrajB)`. -/
def trajLive (k : StructuralCtx) (isA : Bool) : Prop :=
  Bool.casesOn isA (mixOrderTrajB.ctxSurvives k) (mixOrderTrajA.ctxSurvives k)

theorem scalar_flattening_refuted_on_capRich {V : Type} (P : TotalPreorder V) (score : Bool → V) :
    ¬ SafeOrder capRichLive (fun x y => P.le (score x) (score y)) ∧
    ¬ (∃ T : TotalPreorder Bool, SafeOrder capRichLive T.le) :=
  let h := anti_scalarity_refutes_total_flattening capRichLive P score
    (c := .highCapacity) (d := .highRichness) (a := true) (b := false)
    trivial (fun hf => hf) trivial (fun hf => hf)
  ⟨h.1, h.2.2⟩

theorem scalar_flattening_refuted_on_traj {V : Type} (P : TotalPreorder V) (score : Bool → V) :
    ¬ SafeOrder trajLive (fun x y => P.le (score x) (score y)) ∧
    ¬ (∃ T : TotalPreorder Bool, SafeOrder trajLive T.le) :=
  let h := anti_scalarity_refutes_total_flattening trajLive P score
    (c := .fixedLoopSurvival) (d := .threeCycleSurvival) (a := true) (b := false)
    trivial (fun hf => hf) trivial (fun hf => hf)
  ⟨h.1, h.2.2⟩

set_option genInjectivity false in
/-- Named witness structure (Gate 3b) for the Anti-Scalarity Wall via `total_refutes_crossed_relations`. -/
structure AntiScalarityWallWitness : Prop where
  capRichNoScalarFlattening :
    ∀ {V : Type} (P : TotalPreorder V) (score : Bool → V),
      ¬ SafeOrder capRichLive (fun x y => P.le (score x) (score y))
  capRichNoSafeTotalPreorder :
    ¬ (∃ T : TotalPreorder Bool, SafeOrder capRichLive T.le)
  trajNoScalarFlattening :
    ∀ {V : Type} (P : TotalPreorder V) (score : Bool → V),
      ¬ SafeOrder trajLive (fun x y => P.le (score x) (score y))
  trajNoSafeTotalPreorder :
    ¬ (∃ T : TotalPreorder Bool, SafeOrder trajLive T.le)

/-- **Anti-Scalarity Wall Theorem (`anti_scalarity_wall_holds`, `0` axioms):**
Forbids flattening mixed-part comparison into any `TotalPreorder V` scalar score on either
capacity-vs-richness tradeoffs or crossed-relation trajectories. -/
theorem anti_scalarity_wall_holds : AntiScalarityWallWitness where
  capRichNoScalarFlattening P score := (scalar_flattening_refuted_on_capRich P score).1
  capRichNoSafeTotalPreorder := (scalar_flattening_refuted_on_capRich
    { le := fun (a b : Nat) => a ≤ b
      refl := Nat.le_refl
      trans := Nat.le_trans
      total := Nat.le_total } (fun _ => 0)).2
  trajNoScalarFlattening P score := (scalar_flattening_refuted_on_traj P score).1
  trajNoSafeTotalPreorder := (scalar_flattening_refuted_on_traj
    { le := fun (a b : Nat) => a ≤ b
      refl := Nat.le_refl
      trans := Nat.le_trans
      total := Nat.le_total } (fun _ => 0)).2

/-! ## 4. Explicit Declared Tradeoff Premise — Iff Characterization & Separation from Subset Inclusion -/

set_option genInjectivity false in
/-- **Explicit Declared Tradeoff Premise (`TradeoffWeightPremise`):**
Positive tradeoff weights `(wCap, wRich)` declared explicitly beyond the continuation condition
(`1 ≤ wCap`, `1 ≤ wRich`), weighing renewal-capacity surplus & coupling against distinct active
relation classes under `J1` basic-floor priority. -/
structure TradeoffWeightPremise : Type where
  wCap : Nat
  wRich : Nat
  capPos : 1 ≤ wCap
  richPos : 1 ≤ wRich

/-- Subtraction-free weighted positive term `wCap * capacityGainSum P + wRich * relClassCount P`. -/
def tradeoffPos {B R K C : Type} (wCap wRich : Nat) (P : MixedTradeoffProfile B R K C) : Nat :=
  wCap * P.capacityGainSum + wRich * P.relClassCount

/-- Subtraction-free weighted draw term `wCap * totalTakes`. -/
def tradeoffNeg {B R K C : Type} (wCap : Nat) (P : MixedTradeoffProfile B R K C) : Nat :=
  wCap * P.turnover.totalTakes

/-- Weak tradeoff margin comparison (`tradeoffNeg P₂ + tradeoffPos P₁ ≤ tradeoffNeg P₁ + tradeoffPos P₂`). -/
def TradeoffMarginLe {B R K C₁ C₂ : Type} (wCap wRich : Nat)
    (P₁ : MixedTradeoffProfile B R K C₁) (P₂ : MixedTradeoffProfile B R K C₂) : Prop :=
  tradeoffNeg wCap P₂ + tradeoffPos wCap wRich P₁ ≤
    tradeoffNeg wCap P₁ + tradeoffPos wCap wRich P₂

/-- Strict tradeoff margin comparison (`tradeoffNeg P₂ + tradeoffPos P₁ < tradeoffNeg P₁ + tradeoffPos P₂`). -/
def TradeoffMarginLt {B R K C₁ C₂ : Type} (wCap wRich : Nat)
    (P₁ : MixedTradeoffProfile B R K C₁) (P₂ : MixedTradeoffProfile B R K C₂) : Prop :=
  tradeoffNeg wCap P₂ + tradeoffPos wCap wRich P₁ <
    tradeoffNeg wCap P₁ + tradeoffPos wCap wRich P₂

/-- **Explicit-Premise Mixed-Part Comparison (`TradeoffBetter`):**
Strict comparison under a declared tradeoff premise `(wCap, wRich)` respecting `J1` basic-floor
priority first, and comparing subtraction-free tradeoff margins on tied basic floors. -/
def TradeoffBetter {B R K C₁ C₂ : Type} (wCap wRich : Nat)
    (P₁ : MixedTradeoffProfile B R K C₁) (P₂ : MixedTradeoffProfile B R K C₂) : Prop :=
  BasicFloorStrict P₁ P₂ ∨ (BasicFloorEqual P₁ P₂ ∧ TradeoffMarginLt wCap wRich P₁ P₂)

/-- Combined subtraction-free capacity-sum balance across heterogeneous carriers:
`P₂.totalTakes + P₁.capacityGainSum ≤ P₁.totalTakes + P₂.capacityGainSum`. -/
def CapGainBalanceLe {B R K C₁ C₂ : Type}
    (P₁ : MixedTradeoffProfile B R K C₁) (P₂ : MixedTradeoffProfile B R K C₂) : Prop :=
  P₂.turnover.totalTakes + P₁.capacityGainSum ≤ P₁.turnover.totalTakes + P₂.capacityGainSum

/-- Strict combined subtraction-free capacity-sum superiority across heterogeneous carriers. -/
def CapGainBalanceLt {B R K C₁ C₂ : Type}
    (P₁ : MixedTradeoffProfile B R K C₁) (P₂ : MixedTradeoffProfile B R K C₂) : Prop :=
  P₂.turnover.totalTakes + P₁.capacityGainSum < P₁.turnover.totalTakes + P₂.capacityGainSum

theorem tradeoffMarginLt_irrefl {B R K C : Type} (wCap wRich : Nat)
    (P : MixedTradeoffProfile B R K C) : ¬ TradeoffMarginLt wCap wRich P P :=
  Nat.lt_irrefl _

theorem tradeoffMarginLt_trans {B R K C₁ C₂ C₃ : Type} (wCap wRich : Nat)
    {P₁ : MixedTradeoffProfile B R K C₁} {P₂ : MixedTradeoffProfile B R K C₂}
    {P₃ : MixedTradeoffProfile B R K C₃}
    (h₁₂ : TradeoffMarginLt wCap wRich P₁ P₂) (h₂₃ : TradeoffMarginLt wCap wRich P₂ P₃) :
    TradeoffMarginLt wCap wRich P₁ P₃ := by
  have hAdd :
      (tradeoffNeg wCap P₂ + tradeoffPos wCap wRich P₁) +
      (tradeoffNeg wCap P₃ + tradeoffPos wCap wRich P₂) <
      (tradeoffNeg wCap P₁ + tradeoffPos wCap wRich P₂) +
      (tradeoffNeg wCap P₂ + tradeoffPos wCap wRich P₃) :=
    Nat.add_lt_add h₁₂ h₂₃
  have hL :
      (tradeoffNeg wCap P₂ + tradeoffPos wCap wRich P₁) +
      (tradeoffNeg wCap P₃ + tradeoffPos wCap wRich P₂) =
      (tradeoffNeg wCap P₃ + tradeoffPos wCap wRich P₁) +
      (tradeoffNeg wCap P₂ + tradeoffPos wCap wRich P₂) := by
    calc (tradeoffNeg wCap P₂ + tradeoffPos wCap wRich P₁) +
          (tradeoffNeg wCap P₃ + tradeoffPos wCap wRich P₂)
        = (tradeoffNeg wCap P₂ + tradeoffNeg wCap P₃) +
          (tradeoffPos wCap wRich P₁ + tradeoffPos wCap wRich P₂) := Nat.add_add_add_comm _ _ _ _
      _ = (tradeoffNeg wCap P₃ + tradeoffNeg wCap P₂) +
          (tradeoffPos wCap wRich P₁ + tradeoffPos wCap wRich P₂) :=
            congrArg (· + _) (Nat.add_comm _ _)
      _ = (tradeoffNeg wCap P₃ + tradeoffPos wCap wRich P₁) +
          (tradeoffNeg wCap P₂ + tradeoffPos wCap wRich P₂) := Nat.add_add_add_comm _ _ _ _
  have hR :
      (tradeoffNeg wCap P₁ + tradeoffPos wCap wRich P₂) +
      (tradeoffNeg wCap P₂ + tradeoffPos wCap wRich P₃) =
      (tradeoffNeg wCap P₁ + tradeoffPos wCap wRich P₃) +
      (tradeoffNeg wCap P₂ + tradeoffPos wCap wRich P₂) := by
    calc (tradeoffNeg wCap P₁ + tradeoffPos wCap wRich P₂) +
          (tradeoffNeg wCap P₂ + tradeoffPos wCap wRich P₃)
        = (tradeoffNeg wCap P₁ + tradeoffNeg wCap P₂) +
          (tradeoffPos wCap wRich P₂ + tradeoffPos wCap wRich P₃) := Nat.add_add_add_comm _ _ _ _
      _ = (tradeoffNeg wCap P₁ + tradeoffNeg wCap P₂) +
          (tradeoffPos wCap wRich P₃ + tradeoffPos wCap wRich P₂) :=
            congrArg (_ + ·) (Nat.add_comm _ _)
      _ = (tradeoffNeg wCap P₁ + tradeoffPos wCap wRich P₃) +
          (tradeoffNeg wCap P₂ + tradeoffPos wCap wRich P₂) := Nat.add_add_add_comm _ _ _ _
  rw [hL, hR] at hAdd
  exact Nat.lt_of_add_lt_add_right hAdd

theorem tradeoffBetter_irrefl {B R K C : Type} (wCap wRich : Nat)
    (P : MixedTradeoffProfile B R K C) : ¬ TradeoffBetter wCap wRich P P := by
  intro hB
  match hB with
  | .inl hS => exact basicFloorStrict_irrefl P hS
  | .inr ⟨_, hM⟩ => exact tradeoffMarginLt_irrefl wCap wRich P hM

theorem tradeoffBetter_trans {B R K C₁ C₂ C₃ : Type} (wCap wRich : Nat)
    {P₁ : MixedTradeoffProfile B R K C₁} {P₂ : MixedTradeoffProfile B R K C₂}
    {P₃ : MixedTradeoffProfile B R K C₃}
    (h₁₂ : TradeoffBetter wCap wRich P₁ P₂) (h₂₃ : TradeoffBetter wCap wRich P₂ P₃) :
    TradeoffBetter wCap wRich P₁ P₃ :=
  match h₁₂, h₂₃ with
  | .inl hB₁₂, .inl hB₂₃ => .inl (basicFloorStrict_trans hB₁₂ hB₂₃)
  | .inl hB₁₂, .inr ⟨hEq₂₃, _⟩ =>
    .inl ⟨basicFloorLe_trans hB₁₂.1 hEq₂₃.1, fun back => hB₁₂.2 (basicFloorLe_trans hEq₂₃.1 back)⟩
  | .inr ⟨hEq₁₂, _⟩, .inl hB₂₃ =>
    .inl ⟨basicFloorLe_trans hEq₁₂.1 hB₂₃.1, fun back => hB₂₃.2 (basicFloorLe_trans back hEq₁₂.1)⟩
  | .inr ⟨hEq₁₂, hM₁₂⟩, .inr ⟨hEq₂₃, hM₂₃⟩ =>
    .inr ⟨basicFloorEqual_trans hEq₁₂ hEq₂₃, tradeoffMarginLt_trans wCap wRich hM₁₂ hM₂₃⟩

theorem renewalCapacityLe_implies_capGainBalanceLe {B R K C₁ C₂ : Type}
    {P₁ : MixedTradeoffProfile B R K C₁} {P₂ : MixedTradeoffProfile B R K C₂}
    (hCap : RenewalCapacityLe P₁ P₂) : CapGainBalanceLe P₁ P₂ := by
  unfold CapGainBalanceLe MixedTradeoffProfile.capacityGainSum
  have h1 : P₂.turnover.totalTakes + P₁.turnover.totalGives ≤
      P₁.turnover.totalTakes + P₂.turnover.totalGives := hCap.1
  have h2 : P₁.turnover.renewingCount + P₁.turnover.coupledPairCount ≤
      P₂.turnover.renewingCount + P₂.turnover.coupledPairCount :=
    Nat.add_le_add hCap.2.1 hCap.2.2
  have hAdd := Nat.add_le_add h1 h2
  have hL :
      (P₂.turnover.totalTakes + P₁.turnover.totalGives) +
        (P₁.turnover.renewingCount + P₁.turnover.coupledPairCount) =
      P₂.turnover.totalTakes +
        (P₁.turnover.totalGives + P₁.turnover.renewingCount + P₁.turnover.coupledPairCount) := by
    rw [Nat.add_assoc, ← Nat.add_assoc P₁.turnover.totalGives]
  have hR :
      (P₁.turnover.totalTakes + P₂.turnover.totalGives) +
        (P₂.turnover.renewingCount + P₂.turnover.coupledPairCount) =
      P₁.turnover.totalTakes +
        (P₂.turnover.totalGives + P₂.turnover.renewingCount + P₂.turnover.coupledPairCount) := by
    rw [Nat.add_assoc, ← Nat.add_assoc P₂.turnover.totalGives]
  rw [hL, hR] at hAdd
  exact hAdd

theorem renewalCapacityStrict_implies_capGainBalanceLt {B R K C₁ C₂ : Type}
    {P₁ : MixedTradeoffProfile B R K C₁} {P₂ : MixedTradeoffProfile B R K C₂}
    (hCap : RenewalCapacityStrict P₁ P₂) : CapGainBalanceLt P₁ P₂ := by
  unfold CapGainBalanceLt MixedTradeoffProfile.capacityGainSum
  have hL :
      (P₂.turnover.totalTakes + P₁.turnover.totalGives) +
        (P₁.turnover.renewingCount + P₁.turnover.coupledPairCount) =
      P₂.turnover.totalTakes +
        (P₁.turnover.totalGives + P₁.turnover.renewingCount + P₁.turnover.coupledPairCount) := by
    rw [Nat.add_assoc, ← Nat.add_assoc P₁.turnover.totalGives]
  have hR :
      (P₁.turnover.totalTakes + P₂.turnover.totalGives) +
        (P₂.turnover.renewingCount + P₂.turnover.coupledPairCount) =
      P₁.turnover.totalTakes +
        (P₂.turnover.totalGives + P₂.turnover.renewingCount + P₂.turnover.coupledPairCount) := by
    rw [Nat.add_assoc, ← Nat.add_assoc P₂.turnover.totalGives]
  match hCap.2 with
  | .inl hS =>
    have hAdd := Nat.add_lt_add_of_lt_of_le hS (Nat.add_le_add hCap.1.2.1 hCap.1.2.2)
    rw [hL, hR] at hAdd
    exact hAdd
  | .inr (.inl hR') =>
    have hAdd := Nat.add_lt_add_of_le_of_lt hCap.1.1 (Nat.add_lt_add_of_lt_of_le hR' hCap.1.2.2)
    rw [hL, hR] at hAdd
    exact hAdd
  | .inr (.inr hC') =>
    have hAdd := Nat.add_lt_add_of_le_of_lt hCap.1.1 (Nat.add_lt_add_of_le_of_lt hCap.1.2.1 hC')
    rw [hL, hR] at hAdd
    exact hAdd

theorem tradeoffMarginLe_rearrange {B R K C₁ C₂ : Type} (wCap wRich : Nat)
    (P₁ : MixedTradeoffProfile B R K C₁) (P₂ : MixedTradeoffProfile B R K C₂) :
    tradeoffNeg wCap P₂ + tradeoffPos wCap wRich P₁ =
      wCap * (P₂.turnover.totalTakes + P₁.capacityGainSum) + wRich * P₁.relClassCount := by
  unfold tradeoffNeg tradeoffPos
  rw [Nat.mul_add, Nat.add_assoc]

theorem tradeoffMarginLe_rearrange_rhs {B R K C₁ C₂ : Type} (wCap wRich : Nat)
    (P₁ : MixedTradeoffProfile B R K C₁) (P₂ : MixedTradeoffProfile B R K C₂) :
    tradeoffNeg wCap P₁ + tradeoffPos wCap wRich P₂ =
      wCap * (P₁.turnover.totalTakes + P₂.capacityGainSum) + wRich * P₂.relClassCount := by
  unfold tradeoffNeg tradeoffPos
  rw [Nat.mul_add, Nat.add_assoc]

/-- **Iff Characterization #1 (`every_positive_tradeoff_le_iff_axis_dominated`, `0` axioms):**
Every positive tradeoff weighting `(wCap, wRich)` (`1 ≤ wCap`, `1 ≤ wRich`) weakly prefers `P₂`
over `P₁` **iff** `P₂` dominates `P₁` on BOTH combined renewal capacity (`CapGainBalanceLe`) AND
active relation-class count (`P₁.relClassCount ≤ P₂.relClassCount`). -/
theorem every_positive_tradeoff_le_iff_axis_dominated {B R K C₁ C₂ : Type}
    (P₁ : MixedTradeoffProfile B R K C₁) (P₂ : MixedTradeoffProfile B R K C₂) :
    (∀ wCap wRich, 1 ≤ wCap → 1 ≤ wRich → TradeoffMarginLe wCap wRich P₁ P₂) ↔
      (CapGainBalanceLe P₁ P₂ ∧ P₁.relClassCount ≤ P₂.relClassCount) := by
  constructor
  · intro hAll
    refine ⟨?_, ?_⟩
    · match Nat.decLe (P₂.turnover.totalTakes + P₁.capacityGainSum)
          (P₁.turnover.totalTakes + P₂.capacityGainSum) with
      | isTrue hLe => exact hLe
      | isFalse hNot =>
        have hGt : P₁.turnover.totalTakes + P₂.capacityGainSum + 1 ≤
            P₂.turnover.totalTakes + P₁.capacityGainSum := Nat.gt_of_not_le hNot
        have hW := hAll (P₂.relClassCount + 1) 1 (Nat.succ_pos _) (Nat.le_refl 1)
        unfold TradeoffMarginLe at hW
        rw [tradeoffMarginLe_rearrange, tradeoffMarginLe_rearrange_rhs] at hW
        have hMul :
            (P₂.relClassCount + 1) * (P₁.turnover.totalTakes + P₂.capacityGainSum) +
              (P₂.relClassCount + 1) * 1 ≤
            (P₂.relClassCount + 1) * (P₂.turnover.totalTakes + P₁.capacityGainSum) := by
          rw [← Nat.mul_add]
          exact Nat.mul_le_mul_left (P₂.relClassCount + 1) hGt
        have hOne : (P₂.relClassCount + 1) * 1 = P₂.relClassCount + 1 := Nat.mul_one _
        rw [hOne] at hMul
        have hBound :
            (P₂.relClassCount + 1) * (P₁.turnover.totalTakes + P₂.capacityGainSum) +
              (P₂.relClassCount + 1) + 1 * P₁.relClassCount ≤
            (P₂.relClassCount + 1) * (P₂.turnover.totalTakes + P₁.capacityGainSum) +
              1 * P₁.relClassCount :=
          Nat.add_le_add_right hMul _
        have hTrans := Nat.le_trans hBound hW
        rw [Nat.one_mul, Nat.one_mul, Nat.add_assoc,
            Nat.add_comm ((P₂.relClassCount + 1) * (P₁.turnover.totalTakes + P₂.capacityGainSum)) _,
            Nat.add_comm ((P₂.relClassCount + 1) * (P₁.turnover.totalTakes + P₂.capacityGainSum)) _] at hTrans
        have hCancel := le_of_add_le_add_right
          ((P₂.relClassCount + 1) * (P₁.turnover.totalTakes + P₂.capacityGainSum)) hTrans
        have hContra : P₂.relClassCount + 1 ≤ P₂.relClassCount :=
          Nat.le_trans (Nat.le_add_right (P₂.relClassCount + 1) P₁.relClassCount) hCancel
        exact absurd hContra (Nat.not_succ_le_self _)
    · match Nat.decLe P₁.relClassCount P₂.relClassCount with
      | isTrue hLe => exact hLe
      | isFalse hNot =>
        have hGt : P₂.relClassCount + 1 ≤ P₁.relClassCount := Nat.gt_of_not_le hNot
        let rhsCap := P₁.turnover.totalTakes + P₂.capacityGainSum
        have hW := hAll 1 (rhsCap + 1) (Nat.le_refl 1) (Nat.succ_pos _)
        unfold TradeoffMarginLe at hW
        rw [tradeoffMarginLe_rearrange, tradeoffMarginLe_rearrange_rhs] at hW
        have hMul :
            (rhsCap + 1) * P₂.relClassCount + (rhsCap + 1) ≤
            (rhsCap + 1) * P₁.relClassCount := by
          have h1 : (rhsCap + 1) * (P₂.relClassCount + 1) ≤ (rhsCap + 1) * P₁.relClassCount :=
            Nat.mul_le_mul_left (rhsCap + 1) hGt
          rw [Nat.mul_add, Nat.mul_one] at h1
          exact h1
        rw [Nat.one_mul, Nat.one_mul] at hW
        have hLeft :
            (rhsCap + 1) * P₂.relClassCount + (rhsCap + 1) ≤
            (P₂.turnover.totalTakes + P₁.capacityGainSum) + (rhsCap + 1) * P₁.relClassCount :=
          Nat.le_trans hMul (Nat.le_add_left _ _)
        have hTrans := Nat.le_trans hLeft hW
        rw [Nat.add_comm ((rhsCap + 1) * P₂.relClassCount) (rhsCap + 1)] at hTrans
        have hCancel := le_of_add_le_add_right ((rhsCap + 1) * P₂.relClassCount) hTrans
        exact absurd hCancel (Nat.not_succ_le_self _)
  · intro ⟨hCap, hRel⟩ wCap wRich _ _
    unfold TradeoffMarginLe
    rw [tradeoffMarginLe_rearrange, tradeoffMarginLe_rearrange_rhs]
    exact Nat.add_le_add (Nat.mul_le_mul_left wCap hCap) (Nat.mul_le_mul_left wRich hRel)

/-- **Iff Characterization #2 (`every_positive_tradeoff_strict_iff_pareto`, `0` axioms):**
Every positive declared tradeoff premise `(wCap, wRich)` (`1 ≤ wCap`, `1 ≤ wRich`) strictly ranks
`P₂` above `P₁` (`TradeoffBetter wCap wRich P₁ P₂`) **iff** EITHER `BasicFloorStrict P₁ P₂`, OR
`BasicFloorEqual P₁ P₂` and `(P₁, P₂)` satisfy strict Pareto dominance across capacity & relation
classes (`(CapGainBalanceLt ∧ relClassCount ≤) ∨ (CapGainBalanceLe ∧ relClassCount <)`). -/
theorem every_positive_tradeoff_strict_iff_pareto {B R K C₁ C₂ : Type}
    (P₁ : MixedTradeoffProfile B R K C₁) (P₂ : MixedTradeoffProfile B R K C₂) :
    (∀ wCap wRich, 1 ≤ wCap → 1 ≤ wRich → TradeoffBetter wCap wRich P₁ P₂) ↔
      BasicFloorStrict P₁ P₂ ∨
        (BasicFloorEqual P₁ P₂ ∧
          ((CapGainBalanceLt P₁ P₂ ∧ P₁.relClassCount ≤ P₂.relClassCount) ∨
           (CapGainBalanceLe P₁ P₂ ∧ P₁.relClassCount < P₂.relClassCount))) := by
  constructor
  · intro hAll
    match hAll 1 1 (Nat.le_refl 1) (Nat.le_refl 1) with
    | .inl hB => exact .inl hB
    | .inr ⟨hEq, h11⟩ =>
      have hMarginAll : ∀ wCap wRich, 1 ≤ wCap → 1 ≤ wRich → TradeoffMarginLe wCap wRich P₁ P₂ :=
        fun wCap wRich hwC hwR => match hAll wCap wRich hwC hwR with
          | .inl hB => absurd hEq.2 hB.2
          | .inr ⟨_, hLt⟩ => Nat.le_of_lt hLt
      have hBoth := (every_positive_tradeoff_le_iff_axis_dominated P₁ P₂).mp hMarginAll
      refine .inr ⟨hEq, ?_⟩
      match Nat.eq_or_lt_of_le hBoth.1 with
      | .inr hCapLt => exact .inl ⟨hCapLt, hBoth.2⟩
      | .inl hCapEq =>
        match Nat.eq_or_lt_of_le hBoth.2 with
        | .inr hRelLt => exact .inr ⟨hBoth.1, hRelLt⟩
        | .inl hRelEq =>
          unfold TradeoffMarginLt at h11
          rw [tradeoffMarginLe_rearrange, tradeoffMarginLe_rearrange_rhs, hCapEq, hRelEq] at h11
          exact absurd h11 (Nat.lt_irrefl _)
  · intro hRight wCap wRich hwC hwR
    match hRight with
    | .inl hB => exact .inl hB
    | .inr ⟨hEq, hPareto⟩ =>
      refine .inr ⟨hEq, ?_⟩
      unfold TradeoffMarginLt
      rw [tradeoffMarginLe_rearrange, tradeoffMarginLe_rearrange_rhs]
      match hPareto with
      | .inl ⟨hCapLt, hRelLe⟩ =>
        have h1 : wCap * (P₂.turnover.totalTakes + P₁.capacityGainSum) <
            wCap * (P₁.turnover.totalTakes + P₂.capacityGainSum) := by
          have hStep : wCap * (P₂.turnover.totalTakes + P₁.capacityGainSum + 1) ≤
              wCap * (P₁.turnover.totalTakes + P₂.capacityGainSum) :=
            Nat.mul_le_mul_left wCap hCapLt
          rw [Nat.mul_add, Nat.mul_one] at hStep
          exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hwC) (Nat.le_refl _)) hStep
        exact Nat.add_lt_add_of_lt_of_le h1 (Nat.mul_le_mul_left wRich hRelLe)
      | .inr ⟨hCapLe, hRelLt⟩ =>
        have h2 : wRich * P₁.relClassCount < wRich * P₂.relClassCount := by
          have hStep : wRich * (P₁.relClassCount + 1) ≤ wRich * P₂.relClassCount :=
            Nat.mul_le_mul_left wRich hRelLt
          rw [Nat.mul_add, Nat.mul_one] at hStep
          exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hwR) hStep
        exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left wCap hCapLe) h2

/-- **Explicit Declared Premise Iff (`declared_premise_compares_iff`):**
For any declared tradeoff premise `p : TradeoffWeightPremise`, `TradeoffBetter p.wCap p.wRich P₁ P₂`
holds **iff** either `BasicFloorStrict P₁ P₂` or `BasicFloorEqual P₁ P₂` with `TradeoffMarginLt
p.wCap p.wRich P₁ P₂`; and on tied basic floors, `ThreeAxisStrict` with `relClassCount` monotone
guarantees `TradeoffBetter p.wCap p.wRich P₁ P₂`. -/
theorem declared_premise_compares_iff {B R K C₁ C₂ : Type}
    (p : TradeoffWeightPremise)
    (P₁ : MixedTradeoffProfile B R K C₁) (P₂ : MixedTradeoffProfile B R K C₂) :
    (TradeoffBetter p.wCap p.wRich P₁ P₂ ↔
      (BasicFloorStrict P₁ P₂ ∨ (BasicFloorEqual P₁ P₂ ∧ TradeoffMarginLt p.wCap p.wRich P₁ P₂))) ∧
    ((BasicFloorEqual P₁ P₂ ∧ RenewalCapacityStrict P₁ P₂ ∧
        P₁.relClassCount ≤ P₂.relClassCount) →
      TradeoffBetter p.wCap p.wRich P₁ P₂) :=
  ⟨Iff.rfl,
   fun ⟨hEq, hCapS, hRelLe⟩ =>
     (every_positive_tradeoff_strict_iff_pareto P₁ P₂).mpr
       (.inr ⟨hEq, .inl ⟨renewalCapacityStrict_implies_capGainBalanceLt hCapS, hRelLe⟩⟩)
       p.wCap p.wRich p.capPos p.richPos⟩

/-! ### Explicit Premise Reversal on Mixed Parts & Separation from `SubsetIncludes` -/

/-- Capacity-prioritizing explicit tradeoff premise (`wCap = 10, wRich = 1`). -/
def capacityFirstPremise : TradeoffWeightPremise where
  wCap := 10
  wRich := 1
  capPos := by decide
  richPos := by decide

/-- Relational-richness-prioritizing explicit tradeoff premise (`wCap = 1, wRich = 10`). -/
def richnessFirstPremise : TradeoffWeightPremise where
  wCap := 1
  wRich := 10
  capPos := by decide
  richPos := by decide

theorem explicit_premise_reverses_on_mixed_parts :
    TradeoffBetter capacityFirstPremise.wCap capacityFirstPremise.wRich mixCapRichB mixCapRichA ∧
    TradeoffBetter richnessFirstPremise.wCap richnessFirstPremise.wRich mixCapRichA mixCapRichB :=
  ⟨.inr ⟨basicFloorEqual_symm mixCapRich_basicEqual, by
     unfold TradeoffMarginLt tradeoffNeg tradeoffPos MixedTradeoffProfile.capacityGainSum
       MixedTradeoffProfile.relClassCount capacityFirstPremise
     show 10 * 1 + (10 * (4 + 2 + 1) + 1 * 4) < 10 * 1 + (10 * (7 + 3 + 3) + 1 * 2)
     decide⟩,
   .inr ⟨mixCapRich_basicEqual, by
     unfold TradeoffMarginLt tradeoffNeg tradeoffPos MixedTradeoffProfile.capacityGainSum
       MixedTradeoffProfile.relClassCount richnessFirstPremise
     show 1 * 1 + (1 * (7 + 3 + 3) + 10 * 2) < 1 * 1 + (1 * (4 + 2 + 1) + 10 * 4)
     decide⟩⟩

/-- Lift `OpenCarrierWidening.oldTurnoverProfile` to `MixedTradeoffProfile`. -/
def mixOldTurnover :
    MixedTradeoffProfile StructuralBasic StructuralRelClass StructuralCtx TurnoverChan where
  turnover := oldTurnoverProfile
  basicHeld _ := True
  relClasses := [.selfLoop]
  relClassesDistinct := ⟨ListTests.not_mem_nil, trivial⟩
  ctxSurvives k := match k with
    | .fixedLoopSurvival => True
    | .highCapacity => False
    | .highRichness => False
    | .threeCycleSurvival => False

/-- Lift `OpenCarrierWidening.newTurnoverProfile` to `MixedTradeoffProfile`. -/
def mixNewTurnover :
    MixedTradeoffProfile StructuralBasic StructuralRelClass StructuralCtx TurnoverChan where
  turnover := newTurnoverProfile
  basicHeld _ := True
  relClasses := [.selfLoop, .twoCycle, .coupledBridge]
  relClassesDistinct :=
    ⟨(fun hm => match mem_cons_cases hm with
      | .inl h => nomatch h
      | .inr hm' => match mem_cons_cases hm' with
        | .inl h => nomatch h
        | .inr h => nomatch h),
     ⟨(fun hm => match mem_cons_cases hm with
       | .inl h => nomatch h
       | .inr h => nomatch h),
      ⟨ListTests.not_mem_nil, trivial⟩⟩⟩
  ctxSurvives k := match k with
    | .fixedLoopSurvival => True
    | .highCapacity => True
    | .highRichness => False
    | .threeCycleSurvival => False

/-- Depleted superset over `TurnoverChan`: `SubsetIncludes oldTurnoverProfile.sys.admits
depletedSupersetTurnover.sys.admits` holds (`∀ u, True`), yet `FloorSafe` fails (`takes = 6 + 1 > 4`). -/
def depletedSupersetTurnover : RelationalTurnoverProfile TurnoverChan where
  sys := { step := oldTurnoverProfile.sys.step, admits := fun _ => True }
  active := [.depOld, .coreKeep]
  activeDistinct := distinct_turnover_old
  activeAdmitted _ _ := trivial
  renewing := oldTurnoverProfile.renewing
  coupled := oldTurnoverProfile.coupled
  coupledSymm := oldTurnoverProfile.coupledSymm
  gives := oldTurnoverProfile.gives
  takes c := match c with | .depOld => 5 | .coreKeep => 1 | .renewA => 0 | .renewB => 0
  floorNeed := 1

def mixDepletedSuperset :
    MixedTradeoffProfile StructuralBasic StructuralRelClass StructuralCtx TurnoverChan where
  turnover := depletedSupersetTurnover
  basicHeld _ := True
  relClasses := [.selfLoop]
  relClassesDistinct := ⟨ListTests.not_mem_nil, trivial⟩
  ctxSurvives := mixOldTurnover.ctxSurvives

theorem mixOldTurnover_floorSafe : mixOldTurnover.turnover.FloorSafe := by
  show 3 + 1 ≤ 4; decide

theorem mixNewTurnover_floorSafe : mixNewTurnover.turnover.FloorSafe := by
  show 1 + 1 ≤ 7; decide

theorem mixDepletedSuperset_not_floorSafe : ¬ mixDepletedSuperset.turnover.FloorSafe := by
  show ¬ (6 + 1 ≤ 4); decide

set_option genInjectivity false in
/-- Named witness structure (Gate 3b) certifying strict two-way separation between
`TradeoffBetter` (explicit tradeoff premise) and fixed-carrier `SubsetIncludes`. -/
structure TradeoffSubsetSeparationWitness : Prop where
  widensWithoutSubset :
    (∀ p : TradeoffWeightPremise, TradeoffBetter p.wCap p.wRich mixOldTurnover mixNewTurnover) ∧
    ¬ SubsetIncludes mixOldTurnover.turnover.sys.admits mixNewTurnover.turnover.sys.admits
  subsetWithoutTradeoff :
    SubsetIncludes mixOldTurnover.turnover.sys.admits mixDepletedSuperset.turnover.sys.admits ∧
    (∀ p : TradeoffWeightPremise, ¬ TradeoffBetter p.wCap p.wRich mixOldTurnover mixDepletedSuperset)
  reversesOnMixedParts :
    TradeoffBetter capacityFirstPremise.wCap capacityFirstPremise.wRich mixCapRichB mixCapRichA ∧
    TradeoffBetter richnessFirstPremise.wCap richnessFirstPremise.wRich mixCapRichA mixCapRichB

/-- **Strict Separation of Explicit Tradeoff Comparison from Subset Inclusion
(`tradeoffBetter_separated_from_subset_inclusion`, `0` axioms):**
1. Constructive heterogeneous turnover achieves `TradeoffBetter` under EVERY positive declared
   premise while violating `SubsetIncludes`.
2. A depleted superset satisfies `SubsetIncludes` yet fails `FloorSafe` and is rejected under
   EVERY positive declared premise (`J1` no-trade).
3. On mixed parts (`mixCapRichA` vs `mixCapRichB`), comparison flips direction when the explicit
   declared premise switches from capacity-first `(10, 1)` to richness-first `(1, 10)`. -/
theorem tradeoffBetter_separated_from_subset_inclusion : TradeoffSubsetSeparationWitness where
  widensWithoutSubset :=
    ⟨fun p =>
       (every_positive_tradeoff_strict_iff_pareto mixOldTurnover mixNewTurnover).mpr
         (.inr ⟨⟨fun x _ => match x with
                  | .inl () => mixNewTurnover_floorSafe
                  | .inr .coreViable => trivial,
                 fun x _ => match x with
                  | .inl () => mixOldTurnover_floorSafe
                  | .inr .coreViable => trivial⟩,
                .inl ⟨by show 1 + (4 + 1 + 0) < 3 + (7 + 3 + 3); decide, by show 1 ≤ 3; decide⟩⟩)
         p.wCap p.wRich p.capPos p.richPos,
     turnover_not_subset_included⟩
  subsetWithoutTradeoff :=
    ⟨fun _ _ => trivial,
     fun p hBetter => match hBetter with
       | .inl hB => mixDepletedSuperset_not_floorSafe (hB.1 (.inl ()) mixOldTurnover_floorSafe)
       | .inr ⟨hEq, _⟩ => mixDepletedSuperset_not_floorSafe (hEq.1 (.inl ()) mixOldTurnover_floorSafe)⟩
  reversesOnMixedParts := explicit_premise_reverses_on_mixed_parts

/-! ## 5. Model–World (`验 ⊭`) & Evaluative (`独 ⊭`) Boundaries -/

/-- Exact finite prefix of length `T` from an infinite trace of mixed-profile persistence flags. -/
def tradeoffTracePrefix : Nat → (Nat → Bool) → List Bool
  | 0, _ => []
  | n + 1, tr => tr 0 :: tradeoffTracePrefix n (fun k => tr (k + 1))

/-- Delayed collapse trace passing every check before step `T` and failing at step `T`. -/
def delayedTradeoffTrace (T : Nat) : Nat → Bool :=
  fun n => Nat.ble (n + 1) T

theorem tradeoffTracePrefix_delayed_eq (T : Nat) :
    tradeoffTracePrefix T (fun _ => true) = tradeoffTracePrefix T (delayedTradeoffTrace T) := by
  induction T with
  | zero => rfl
  | succ k ih =>
    have hHead : delayedTradeoffTrace (k + 1) 0 = true := rfl
    have hTail : (fun m => delayedTradeoffTrace (k + 1) (m + 1)) = delayedTradeoffTrace k := rfl
    show true :: tradeoffTracePrefix k (fun _ => true) =
      delayedTradeoffTrace (k + 1) 0 ::
        tradeoffTracePrefix k (fun m => delayedTradeoffTrace (k + 1) (m + 1))
    rw [hHead, hTail, ih]

theorem delayedTradeoffTrace_at_self (T : Nat) :
    delayedTradeoffTrace T T = false := by
  induction T with
  | zero => rfl
  | succ k ih => exact ih

theorem delayedTradeoffTrace_fails (T : Nat) :
    ¬ (∀ n, delayedTradeoffTrace T n = true) := by
  intro hAll
  exact Bool.noConfusion ((delayedTradeoffTrace_at_self T).symm.trans (hAll T))

set_option genInjectivity false in
/-- Named witness structure (Gate 3b) capturing `验 ⊭` via `Becoming.FinitePrefixFirewall`
paired with mixed-part incomparability. -/
structure MixedTradeoffModelWorldBoundary : Prop where
  finitePrefixCannotCertifyEternal :
    ∀ (T : Nat) (cert : (Nat → Bool) → Prop),
      Closed (fun a b => tradeoffTracePrefix T a = tradeoffTracePrefix T b) cert →
      ¬ ((∀ tr, (∀ n, tr n = true) → cert tr) ∧ (∀ tr, cert tr → (∀ n, tr n = true)))
  soundPrefixMonitorPassesCollapse :
    ∀ (T : Nat) (refutes : List Bool → Bool),
      (∀ tr, (∀ n, tr n = true) → refutes (tradeoffTracePrefix T tr) = false) →
      refutes (tradeoffTracePrefix T (delayedTradeoffTrace T)) = false
  incomparableWithoutPremise : MixedIncomparabilityWitness

/-- **Model–World Boundary Theorem (`mixed_tradeoff_model_world_boundary`, `0` axioms):**
Establishes `验 ⊭` via `Becoming.FinitePrefixFirewall`: finite passing prefixes never certify
eternal persistence of a tradeoff-safe regime, and sound prefix monitors pass delayed collapse. -/
theorem mixed_tradeoff_model_world_boundary : MixedTradeoffModelWorldBoundary where
  finitePrefixCannotCertifyEternal T cert hCl :=
    (FinitePrefixFirewall.agree_refutes_exact_classifier
      (U := Nat → Bool)
      (Agree := fun a b => tradeoffTracePrefix T a = tradeoffTracePrefix T b)
      (TailProp := fun tr => ∀ n, tr n = true)
      (tradeoffTracePrefix_delayed_eq T)
      (fun _ => rfl)
      (delayedTradeoffTrace_fails T)
      cert hCl).2.2
  soundPrefixMonitorPassesCollapse T refutes hSound :=
    FinitePrefixFirewall.sound_prefix_monitor_passes_bad
      tradeoffTracePrefix T
      (TailProp := fun tr => ∀ n, tr n = true)
      (tradeoffTracePrefix_delayed_eq T)
      (fun _ => rfl)
      refutes hSound
  incomparableWithoutPremise := mixed_parts_incomparable_without_explicit_premise

/-- Inhabited mechanistic bundle packaging two `FloorSafe` mixed-tradeoff profiles without fixing
any evaluative tradeoff weights. -/
structure MixedTradeoffCore : Type 1 where
  C₁ : Type
  C₂ : Type
  profA : MixedTradeoffProfile StructuralBasic StructuralRelClass StructuralCtx C₁
  profB : MixedTradeoffProfile StructuralBasic StructuralRelClass StructuralCtx C₂
  safeA : profA.turnover.FloorSafe
  safeB : profB.turnover.FloorSafe

/-- Canonical inhabited `MixedTradeoffCore` built from `mixCapRichA` and `mixCapRichB`. -/
def canonicalMixedTradeoffCore : MixedTradeoffCore where
  C₁ := CapRichAChan
  C₂ := CapRichBChan
  profA := mixCapRichA
  profB := mixCapRichB
  safeA := mixCapRichA_floorSafe
  safeB := mixCapRichB_floorSafe

/-- Purely mechanistic mixed-turnover law over `MixedTradeoffCore`, independent of any
evaluative tradeoff premise `v : V`. -/
def mixedTradeoffCoreLaw {V : Type} (core : MixedTradeoffCore) (_ : V) : Prop :=
  core.profA.turnover.FloorSafe ∧ core.profB.turnover.FloorSafe

theorem canonicalMixedTradeoffCore_holds {V : Type} (v : V) :
    mixedTradeoffCoreLaw canonicalMixedTradeoffCore v :=
  ⟨canonicalMixedTradeoffCore.safeA, canonicalMixedTradeoffCore.safeB⟩

/-- Parameter independence (`EvaluativeIndependence.Independent` = `ParamIndep`) of
`mixedTradeoffCoreLaw`. -/
theorem mixed_tradeoff_mechanics_independent {V : Type} :
    Independent (mixedTradeoffCoreLaw (V := V)) :=
  fun _ _ _ h => h

/-- **General `独 ⊭` Non-Entailment Theorem (`mixed_tradeoff_evaluative_not_entails`, `0` axioms):**
Routed through `Becoming.EvaluativeIndependence.Independent.cannot_entail` (= `ParamIndep.cannot_entail`):
mechanistic floor safety and turnover dynamics never entail any evaluative target `Target : V → Prop`
that fails at some parameter `v₀`. -/
theorem mixed_tradeoff_evaluative_not_entails {V : Type}
    (Target : V → Prop) {v₀ : V} (hFails : ¬ Target v₀) :
    ¬ (∀ core v, mixedTradeoffCoreLaw core v → Target v) :=
  (mixed_tradeoff_mechanics_independent (V := V)).cannot_entail
    (canonicalMixedTradeoffCore_holds v₀) hFails

/-- Neither prioritizing capacity (`mixCapRichA` over `mixCapRichB`) nor prioritizing relational
richness (`mixCapRichB` over `mixCapRichA`) is entailed by `mixedTradeoffCoreLaw` over
`TradeoffWeightPremise` (`独 ⊭` via `ParamIndep.cannot_entail`). -/
theorem mixed_tradeoff_weights_not_entailed :
    ¬ (∀ core (p : TradeoffWeightPremise), mixedTradeoffCoreLaw core p →
        TradeoffBetter p.wCap p.wRich mixCapRichB mixCapRichA) ∧
    ¬ (∀ core (p : TradeoffWeightPremise), mixedTradeoffCoreLaw core p →
        TradeoffBetter p.wCap p.wRich mixCapRichA mixCapRichB) :=
  ⟨mixed_tradeoff_evaluative_not_entails
      (Target := fun p : TradeoffWeightPremise =>
        TradeoffBetter p.wCap p.wRich mixCapRichB mixCapRichA)
      (v₀ := richnessFirstPremise)
      (fun h => tradeoffBetter_irrefl _ _ mixCapRichA
        (tradeoffBetter_trans _ _ explicit_premise_reverses_on_mixed_parts.2 h)),
   mixed_tradeoff_evaluative_not_entails
      (Target := fun p : TradeoffWeightPremise =>
        TradeoffBetter p.wCap p.wRich mixCapRichA mixCapRichB)
      (v₀ := capacityFirstPremise)
      (fun h => tradeoffBetter_irrefl _ _ mixCapRichB
        (tradeoffBetter_trans _ _ explicit_premise_reverses_on_mixed_parts.1 h))⟩

set_option genInjectivity false in
/-- Named witness structure (Gate 3b) capturing `独 ⊭` via `Becoming.EvaluativeIndependence`
and `Becoming.Kernel.Modal.ParamIndep`. -/
structure MixedTradeoffEvaluativeBoundary (V : Type) (Target : V → Prop) (v₀ : V) : Prop where
  mechanicsIndependent : Independent (mixedTradeoffCoreLaw (V := V))
  mechanicsParamIndep : ParamIndep (mixedTradeoffCoreLaw (V := V))
  mechanicsInhabited : mixedTradeoffCoreLaw canonicalMixedTradeoffCore v₀
  admitsRivalNormative : mixedTradeoffCoreLaw canonicalMixedTradeoffCore v₀ ∧ ¬ Target v₀
  cannotEntailNormative : ¬ (∀ core v, mixedTradeoffCoreLaw core v → Target v)
  neitherWeightEntailed :
    ¬ (∀ core (p : TradeoffWeightPremise), mixedTradeoffCoreLaw core p →
        TradeoffBetter p.wCap p.wRich mixCapRichB mixCapRichA) ∧
    ¬ (∀ core (p : TradeoffWeightPremise), mixedTradeoffCoreLaw core p →
        TradeoffBetter p.wCap p.wRich mixCapRichA mixCapRichB)

/-- **Evaluative Boundary Theorem (`mixed_tradeoff_evaluative_boundary`, `0` axioms):**
Proves `MixedTradeoffEvaluativeBoundary V Target v₀` via `Becoming.EvaluativeIndependence` and
`ParamIndep.cannot_entail`, plus non-entailment of both tradeoff-weight directions (`独 ⊭`). -/
theorem mixed_tradeoff_evaluative_boundary {V : Type}
    (Target : V → Prop) {v₀ : V} (hFails : ¬ Target v₀) :
    MixedTradeoffEvaluativeBoundary V Target v₀ where
  mechanicsIndependent := mixed_tradeoff_mechanics_independent
  mechanicsParamIndep := mixed_tradeoff_mechanics_independent
  mechanicsInhabited := canonicalMixedTradeoffCore_holds v₀
  admitsRivalNormative :=
    (mixed_tradeoff_mechanics_independent (V := V)).admits_rival
      (canonicalMixedTradeoffCore_holds v₀) hFails
  cannotEntailNormative := mixed_tradeoff_evaluative_not_entails Target hFails
  neitherWeightEntailed := mixed_tradeoff_weights_not_entailed

/-! ## 6. Master Witness Welding Clauses (a)–(e) -/

set_option genInjectivity false in
/-- Named master witness (`Gate 3b`) welding all five deliverables of `MixedTradeoffScale`:
3-axis non-scalar partial order, sharp mixed-part incomparability, `total_refutes_crossed_relations`
anti-scalarity wall, explicit-premise iff & subset separation, and `验 ⊭` / `独 ⊭` boundaries. -/
structure MixedTradeoffMasterWitness : Prop where
  threeAxisOrderStrictIrrefl :
    ∀ {B R K C : Type} (P : MixedTradeoffProfile B R K C), ¬ ThreeAxisStrict P P
  threeAxisOrderTrans :
    ∀ {B R K C₁ C₂ C₃ : Type} {P₁ : MixedTradeoffProfile B R K C₁}
      {P₂ : MixedTradeoffProfile B R K C₂} {P₃ : MixedTradeoffProfile B R K C₃},
      ThreeAxisStrict P₁ P₂ → ThreeAxisStrict P₂ P₃ → ThreeAxisStrict P₁ P₃
  mixedIncomparability : MixedIncomparabilityWitness
  antiScalarityWall : AntiScalarityWallWitness
  everyPositiveTradeoffIffPareto :
    ∀ {B R K C₁ C₂ : Type} (P₁ : MixedTradeoffProfile B R K C₁)
      (P₂ : MixedTradeoffProfile B R K C₂),
      (∀ wCap wRich, 1 ≤ wCap → 1 ≤ wRich → TradeoffBetter wCap wRich P₁ P₂) ↔
        BasicFloorStrict P₁ P₂ ∨
          (BasicFloorEqual P₁ P₂ ∧
            ((CapGainBalanceLt P₁ P₂ ∧ P₁.relClassCount ≤ P₂.relClassCount) ∨
             (CapGainBalanceLe P₁ P₂ ∧ P₁.relClassCount < P₂.relClassCount)))
  tradeoffSubsetSeparation : TradeoffSubsetSeparationWitness
  modelWorldBoundary : MixedTradeoffModelWorldBoundary
  evaluativeBoundary :
    MixedTradeoffEvaluativeBoundary TradeoffWeightPremise
      (fun p => TradeoffBetter p.wCap p.wRich mixCapRichB mixCapRichA) richnessFirstPremise

/-- **Master Synthesis Theorem (`mixed_tradeoff_scale_master_holds`, `0` axioms):**
Closes `08-METHOD.md` Item 5's open clause (*mixed parts, explicit tradeoff premise without hiding
in inclusion, renewal capacity vs. relational richness*) with `0` axioms and `Init`-only `L1`. -/
theorem mixed_tradeoff_scale_master_holds : MixedTradeoffMasterWitness where
  threeAxisOrderStrictIrrefl := threeAxisStrict_irrefl
  threeAxisOrderTrans := threeAxisStrict_trans
  mixedIncomparability := mixed_parts_incomparable_without_explicit_premise
  antiScalarityWall := anti_scalarity_wall_holds
  everyPositiveTradeoffIffPareto := every_positive_tradeoff_strict_iff_pareto
  tradeoffSubsetSeparation := tradeoffBetter_separated_from_subset_inclusion
  modelWorldBoundary := mixed_tradeoff_model_world_boundary
  evaluativeBoundary :=
    mixed_tradeoff_evaluative_boundary
      (fun p : TradeoffWeightPremise =>
        TradeoffBetter p.wCap p.wRich mixCapRichB mixCapRichA)
      (fun h => tradeoffBetter_irrefl _ _ mixCapRichA
        (tradeoffBetter_trans _ _ explicit_premise_reverses_on_mixed_parts.2 h))

end OpenCarrierIdentity
