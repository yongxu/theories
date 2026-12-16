import Becoming.Prelude
import Becoming.CoreHelpers
import GenerativeCore
import Becoming.Kernel.Modal
import Becoming.Kernel.DissipativeOpen
import Becoming.Kernel.FiniteCounting
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence
import Becoming.DeadlineCore
import BipolarOpenTower.FourWallUnifiedCone

/-!
# Domain 5 — Residual-Driven Seam Discovery & No-Free-Lunch Walls (`UnificationFrontiers.EmpiricalSeamDiscovery`)

AI-written (`dc5_*`, December 2026). Pure `0`-axiom, `Init`-only module depending solely on
precompiled `0`-axiom `Becoming` and `BipolarOpenTower.FourWallUnifiedCone` modules (zero `Mathlib`,
zero `propext`, zero `Classical.choice`, zero `Quot.sound`, zero `sorry`, `-DwarningAsError=true`).

Formalizes constructive Rule 2 empirical seam discovery from persistent residual dispersion and
three sharp no-free-lunch walls:
1. **Residual-Driven Hidden Fiber Discovery (`dc5_structured_residual_witnesses_hidden_fiber`):**
   Persistent residual dispersion across observationally identical states (`obs s₁ = obs s₂` with
   `residual s₁ ≤ tol < residual s₂`) constructively witnesses `Becoming.Kernel.Modal.FiberSplit`,
   refutes `Modal.Closed` on `obs`-fibers, and refutes every `obs`-factored predictor via
   `Becoming.Kernel.Modal.merged_refutes_judge`.
2. **Blind-Spot Diameter Shrinkage (`dc5_residual_split_strictly_shrinks_blind_spot`):**
   Defines constructive pairwise blind-spot diameter `dc5_cellMaxDiff` over finite state cells
   and proves that any residual-aligned binary partition separating `[low, high]` at an interior
   threshold `low ≤ mid < high` strictly reduces worst-subcell blind-spot diameter below
   `high - low`.
3. **Three Sharp No-Free-Lunch Walls:**
   - **Stealth / Zero-Residual Masking (`dc5_stealth_zero_residual_evades_passive_discovery`):**
     A stealth regime achieving `0` residual across all passive probe states while hiding arbitrary
     deployment residual `≥ K` on an `obs`-aliased deployment state evades every passive
     residual-triggered split rule and every `obs`-factored Boolean monitor.
   - **Noise Oversplitting Upkeep Wall (`dc5_noise_oversplitting_exhausts_upkeep_cap`):**
     Spurious noise-driven splits adding `splitUpkeep > 0` per split to `FourWallEnvelope.ifaceDraw`
     exhaust remaining four-wall headroom within `(headroom - totalDraw) / splitUpkeep + 1` splits,
     breaching `FourWallEnvelope.withinEnvelope` and driving `remainingReserve < floor`.
   - **Regime-Drift Lag Wall (`dc5_fast_regime_drift_outruns_discovery_lag`):**
     Under a `Becoming.CutAt (lagReserveViable E) driftPeriod` drift horizon, discovery + actuation
     lag `detectLag + splitLag ≥ driftPeriod` arrives too late (`¬ E.withinEnvelope`), whereas
     `detectLag + splitLag < driftPeriod` preserves `E.withinEnvelope`.
4. **Both Non-Entailment Boundaries (`验 ⊭` and `独 ⊭`):**
   - `dc5_finite_prefix_cannot_certify_seam_discovery` via `Becoming.FinitePrefixFirewall`;
   - `dc5_seam_discovery_not_entails_orientation` via `Becoming.Kernel.Modal.ParamIndep.cannot_entail`.

Not proved and outside this formalism (Rule 2 limitations): empirical stationarity of residual
distributions, noise-vs-signal calibration on physical/neural datasets, eternal completeness of
finite-sample seam discovery from finite prefixes (`验 ⊭`), or normative choice of whether to
repair or exploit a discovered seam (`独 ⊭`).
-/

namespace UnificationFrontiers.EmpiricalSeamDiscovery

open Becoming
open Generative
open Becoming.Kernel.Modal
open Becoming.FinitePrefixFirewall
open BipolarOpenTower.FourWall

universe u v

/-! ## Section 1: Residual Dispersion, `Modal.FiberSplit` & Blind-Spot Shrinkage -/

/-- Absolute `Nat` difference `|a - b|`. -/
def dc5_absDiff (a b : Nat) : Nat :=
  if a ≤ b then b - a else a - b

theorem dc5_absDiff_self (a : Nat) : dc5_absDiff a a = 0 := by
  unfold dc5_absDiff
  rw [if_pos (Nat.le_refl a), Nat.sub_self a]

theorem dc5_absDiff_le_of_bounds {a b low high : Nat}
    (ha : low ≤ a ∧ a ≤ high) (hb : low ≤ b ∧ b ≤ high) :
    dc5_absDiff a b ≤ high - low := by
  unfold dc5_absDiff
  cases Nat.decLe a b with
  | isTrue hAb =>
    rw [if_pos hAb]
    have h1 : b - a ≤ high - a :=
      Naturals.sub_le_of_le_add (Nat.le_trans hb.2 (CoreHelpers.le_add_sub_self_nat high a))
    have h2 : high - a ≤ high - low := by
      cases Nat.decLe low high with
      | isFalse hNotLH => exact absurd (Nat.le_trans ha.1 ha.2) hNotLH
      | isTrue hLH =>
        have hSum : (high - a) + low ≤ (high - low) + low := by
          calc (high - a) + low
            _ ≤ (high - a) + a := Nat.add_le_add_left ha.1 (high - a)
            _ = high := Naturals.sub_add_cancel ha.2
            _ = (high - low) + low := (Naturals.sub_add_cancel hLH).symm
        exact le_of_add_le_add_right low hSum
    exact Nat.le_trans h1 h2
  | isFalse hNotAb =>
    rw [if_neg hNotAb]
    have h1 : a - b ≤ high - b :=
      Naturals.sub_le_of_le_add (Nat.le_trans ha.2 (CoreHelpers.le_add_sub_self_nat high b))
    have h2 : high - b ≤ high - low := by
      cases Nat.decLe low high with
      | isFalse hNotLH => exact absurd (Nat.le_trans hb.1 hb.2) hNotLH
      | isTrue hLH =>
        have hSum : (high - b) + low ≤ (high - low) + low := by
          calc (high - b) + low
            _ ≤ (high - b) + b := Nat.add_le_add_left hb.1 (high - b)
            _ = high := Naturals.sub_add_cancel hb.2
            _ = (high - low) + low := (Naturals.sub_add_cancel hLH).symm
        exact le_of_add_le_add_right low hSum
    exact Nat.le_trans h1 h2

/-- Empirical residual observation model over state space `S` and coarse summary space `Q`. -/
structure dc5_ResidualModel (S : Type u) (Q : Type v) where
  obs : S → Q
  pred : Q → Nat
  actual : S → Nat
  tol : Nat

/-- Unsigned prediction residual `|actual s - pred (obs s)|`. -/
def dc5_residual {S : Type u} {Q : Type v} (M : dc5_ResidualModel S Q) (s : S) : Nat :=
  dc5_absDiff (M.actual s) (M.pred (M.obs s))

/-- Predicate asserting a state's residual lies within tolerance `M.tol`. -/
def dc5_WithinTol {S : Type u} {Q : Type v} (M : dc5_ResidualModel S Q) (s : S) : Prop :=
  dc5_residual M s ≤ M.tol

/-- **Structured Residual Witnesses Hidden Fiber (`dc5_structured_residual_witnesses_hidden_fiber`, `0` axioms):**
Whenever two states `s₁, s₂` share the same coarse observation (`M.obs s₁ = M.obs s₂`) yet exhibit
divergent residual regimes (`dc5_residual M s₁ ≤ M.tol` and `M.tol < dc5_residual M s₂`):
(1) `Becoming.Kernel.Modal.FiberSplit M.obs (dc5_WithinTol M)` holds constructively;
(2) `dc5_WithinTol M` is NOT `Modal.Closed` under `obs`-fibers; and
(3) no `obs`-factored predictor `m : Q → Nat` matches `M.actual` across `{s₁, s₂}`
    (via `Becoming.Kernel.Modal.merged_refutes_judge`). -/
theorem dc5_structured_residual_witnesses_hidden_fiber
    {S : Type u} {Q : Type v} (M : dc5_ResidualModel S Q) {s₁ s₂ : S}
    (hObs : M.obs s₁ = M.obs s₂)
    (hLow : dc5_residual M s₁ ≤ M.tol)
    (hHigh : M.tol < dc5_residual M s₂) :
    FiberSplit M.obs (dc5_WithinTol M) ∧
    ¬ Closed (fun x y => M.obs x = M.obs y) (dc5_WithinTol M) ∧
    ¬ ∃ m : Q → Nat, (m (M.obs s₁) = M.actual s₁ ∧ m (M.obs s₂) = M.actual s₂) := by
  have hNotTol : ¬ dc5_WithinTol M s₂ := Nat.not_le_of_gt hHigh
  have hSplit : FiberSplit M.obs (dc5_WithinTol M) := ⟨s₁, s₂, hObs, hLow, hNotTol⟩
  have hNotClosed : ¬ Closed (fun x y => M.obs x = M.obs y) (dc5_WithinTol M) :=
    not_closed_of_fiberSplit hSplit
  have hDiffAct : M.actual s₁ ≠ M.actual s₂ := by
    intro hActEq
    have hResEq : dc5_residual M s₁ = dc5_residual M s₂ := by
      unfold dc5_residual
      rw [hActEq, hObs]
    exact hNotTol (Eq.subst (motive := fun r => r ≤ M.tol) hResEq hLow)
  have hNoPred : ¬ ∃ m : Q → Nat, (m (M.obs s₁) = M.actual s₁ ∧ m (M.obs s₂) = M.actual s₂) := by
    intro ⟨m, hm1, hm2⟩
    have hMerged : M.actual s₁ = M.actual s₂ :=
      merged_reads_alike (reads := fun w a => w = a) (same := Eq)
        (fun _ _ _ ha hb => ha.symm.trans hb) (judge := m) hObs hm1 hm2
    exact hDiffAct hMerged
  exact ⟨hSplit, hNotClosed, hNoPred⟩

/-- Constructive blind-spot diameter of a finite state cell `xs : List S` under latent coordinate
`f : S → Nat`: maximum pairwise `|f x - f y|` over `(x, y) ∈ xs × xs`. -/
def dc5_cellMaxDiff {S : Type} (xs : List S) (f : S → Nat) : Nat :=
  CoreHelpers.foldNatMax xs (fun x => CoreHelpers.foldNatMax xs (fun y => dc5_absDiff (f x) (f y)))

theorem dc5_le_cellMaxDiff {S : Type} (xs : List S) (f : S → Nat) {x y : S}
    (hx : x ∈ xs) (hy : y ∈ xs) :
    dc5_absDiff (f x) (f y) ≤ dc5_cellMaxDiff xs f :=
  Nat.le_trans (CoreHelpers.le_foldNatMax_of_mem (f := fun y => dc5_absDiff (f x) (f y)) hy)
    (CoreHelpers.le_foldNatMax_of_mem (f := fun a => CoreHelpers.foldNatMax xs (fun b => dc5_absDiff (f a) (f b))) hx)

theorem dc5_cellMaxDiff_le_of_bounds {S : Type} (xs : List S) (f : S → Nat) (low high : Nat)
    (hBound : ∀ x, x ∈ xs → low ≤ f x ∧ f x ≤ high) :
    dc5_cellMaxDiff xs f ≤ high - low :=
  CoreHelpers.foldNatMax_le_of_all fun x hx =>
    CoreHelpers.foldNatMax_le_of_all fun y hy =>
      dc5_absDiff_le_of_bounds (hBound x hx) (hBound y hy)

/-- Span certificate on a finite cell `xs`: all values lie in `[low, high]` and both endpoints
`low` and `high` are attained in `xs`. -/
def dc5_CellSpan {S : Type} (xs : List S) (f : S → Nat) (low high : Nat) : Prop :=
  (∀ x, x ∈ xs → low ≤ f x ∧ f x ≤ high) ∧
  (∃ xL, xL ∈ xs ∧ f xL = low) ∧
  (∃ xH, xH ∈ xs ∧ f xH = high)

theorem dc5_cellMaxDiff_eq_span {S : Type} (xs : List S) (f : S → Nat) (low high : Nat)
    (hLe : low ≤ high) (hSpan : dc5_CellSpan xs f low high) :
    dc5_cellMaxDiff xs f = high - low := by
  have hUpper : dc5_cellMaxDiff xs f ≤ high - low :=
    dc5_cellMaxDiff_le_of_bounds xs f low high hSpan.1
  match hSpan.2.1, hSpan.2.2 with
  | ⟨xL, hxL, hfL⟩, ⟨xH, hxH, hfH⟩ =>
    have hPair : dc5_absDiff (f xL) (f xH) ≤ dc5_cellMaxDiff xs f :=
      dc5_le_cellMaxDiff xs f hxL hxH
    have hDiffEq : dc5_absDiff (f xL) (f xH) = high - low := by
      unfold dc5_absDiff
      rw [hfL, hfH, if_pos hLe]
    have hLower : high - low ≤ dc5_cellMaxDiff xs f :=
      Eq.subst (motive := fun l => l ≤ dc5_cellMaxDiff xs f) hDiffEq hPair
    exact Nat.le_antisymm hUpper hLower

theorem dc5_sub_lt_of_lt_high {low mid high : Nat} (hLM : low ≤ mid) (hMH : mid < high) :
    mid - low < high - low := by
  have h1 : (mid - low) + low = mid := Naturals.sub_add_cancel hLM
  have h2 : (high - low) + low = high := Naturals.sub_add_cancel (Nat.le_trans hLM (Nat.le_of_lt hMH))
  have hLtAdd : (mid - low) + low < (high - low) + low :=
    Eq.subst (motive := fun r => (mid - low) + low < r) h2.symm
      (Eq.subst (motive := fun l => l < high) h1.symm hMH)
  exact Nat.lt_of_add_lt_add_right hLtAdd

theorem dc5_sub_lt_of_low_lt {low mid high : Nat} (hLM : low ≤ mid) (hMH : mid < high) :
    high - (mid + 1) < high - low := by
  have hSucc : mid + 1 ≤ high := hMH
  have h1 : (high - (mid + 1)) + (mid + 1) = high := Naturals.sub_add_cancel hSucc
  have h2 : (high - low) + low = high := Naturals.sub_add_cancel (Nat.le_trans hLM (Nat.le_of_lt hMH))
  have hLowLt : low < mid + 1 := Nat.lt_succ_of_le hLM
  have hAddLt : (high - (mid + 1)) + low < (high - (mid + 1)) + (mid + 1) :=
    Nat.add_lt_add_left hLowLt (high - (mid + 1))
  have hLtHigh : (high - (mid + 1)) + low < (high - low) + low :=
    Eq.subst (motive := fun r => (high - (mid + 1)) + low < r) h2.symm
      (Eq.subst (motive := fun r => (high - (mid + 1)) + low < r) h1 hAddLt)
  exact Nat.lt_of_add_lt_add_right hLtHigh

/-- **Residual-Aligned Split Strictly Shrinks Blind-Spot Diameter (`dc5_residual_split_strictly_shrinks_blind_spot`, `0` axioms):**
When a finite cell `xs` spans `[low, high]` under `f` and a residual-aligned binary split `split : S → Bool`
partitions `xs` cleanly around an interior threshold `low ≤ mid < high` (`split x = true ↔ f x ≤ mid`),
BOTH child cells `xs.filter split` and `xs.filter (fun s => !(split s))` have strictly smaller
blind-spot diameter than `xs`, so `natMax` of the child diameters strictly shrinks below `dc5_cellMaxDiff xs f`. -/
theorem dc5_residual_split_strictly_shrinks_blind_spot
    {S : Type} (xs : List S) (f : S → Nat) (split : S → Bool) (low mid high : Nat)
    (hSpan : dc5_CellSpan xs f low high)
    (hLM : low ≤ mid) (hMH : mid < high)
    (hAlign : ∀ x, x ∈ xs → (split x = true ↔ f x ≤ mid)) :
    let xsLow := xs.filter split
    let xsHigh := xs.filter (fun s => !(split s))
    dc5_cellMaxDiff xsLow f < dc5_cellMaxDiff xs f ∧
    dc5_cellMaxDiff xsHigh f < dc5_cellMaxDiff xs f ∧
    CoreHelpers.natMax (dc5_cellMaxDiff xsLow f) (dc5_cellMaxDiff xsHigh f) < dc5_cellMaxDiff xs f := by
  intro xsLow xsHigh
  have hOrig : dc5_cellMaxDiff xs f = high - low :=
    dc5_cellMaxDiff_eq_span xs f low high (Nat.le_trans hLM (Nat.le_of_lt hMH)) hSpan
  have hBoundLow : ∀ x, x ∈ xsLow → low ≤ f x ∧ f x ≤ mid := by
    intro x hx
    have hxF := ListTests.mem_filter_iff.mp hx
    exact ⟨(hSpan.1 x hxF.1).1, (hAlign x hxF.1).mp hxF.2⟩
  have hBoundHigh : ∀ x, x ∈ xsHigh → mid + 1 ≤ f x ∧ f x ≤ high := by
    intro x hx
    have hxF := ListTests.mem_filter_iff.mp hx
    have hNotTrue : ¬ split x = true := fun hT =>
      Bool.noConfusion ((congrArg (!·) hT).symm.trans hxF.2)
    have hNotLe : ¬ f x ≤ mid := fun hLe => hNotTrue ((hAlign x hxF.1).mpr hLe)
    exact ⟨Nat.gt_of_not_le hNotLe, (hSpan.1 x hxF.1).2⟩
  have hDiamLow : dc5_cellMaxDiff xsLow f < dc5_cellMaxDiff xs f := by
    rw [hOrig]
    exact Nat.lt_of_le_of_lt (dc5_cellMaxDiff_le_of_bounds xsLow f low mid hBoundLow)
      (dc5_sub_lt_of_lt_high hLM hMH)
  have hDiamHigh : dc5_cellMaxDiff xsHigh f < dc5_cellMaxDiff xs f := by
    rw [hOrig]
    exact Nat.lt_of_le_of_lt (dc5_cellMaxDiff_le_of_bounds xsHigh f (mid + 1) high hBoundHigh)
      (dc5_sub_lt_of_low_lt hLM hMH)
  have hMaxLt : CoreHelpers.natMax (dc5_cellMaxDiff xsLow f) (dc5_cellMaxDiff xsHigh f) <
      dc5_cellMaxDiff xs f := by
    unfold CoreHelpers.natMax
    cases Nat.decLe (dc5_cellMaxDiff xsLow f) (dc5_cellMaxDiff xsHigh f) with
    | isTrue hLe =>
      rw [if_pos hLe]
      exact hDiamHigh
    | isFalse hNotLe =>
      rw [if_neg hNotLe]
      exact hDiamLow
  exact ⟨hDiamLow, hDiamHigh, hMaxLt⟩

/-- Concrete `Type 0` residual discovery & blind-spot shrinkage witness over 4 states `{0, 1, 2, 3}`
aliased under `obs _ = ()`, `pred () = 0`, `tol = 1`: states `0, 1` stay within tolerance while `2, 3`
exceed tolerance, witnessing `FiberSplit` and shrinking cell diameter from `3` to `1 < 3`. -/
def dc5_sampleModel : dc5_ResidualModel (Fin 4) Unit where
  obs := fun _ => ()
  pred := fun _ => 0
  actual := fun s => s.val
  tol := 1

theorem dc5_sample_discovery_and_shrinkage_witness :
    let xs : List (Fin 4) :=
      [⟨0, Nat.zero_lt_succ 3⟩,
       ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 2)⟩,
       ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1))⟩,
       ⟨3, Nat.lt_succ_self 3⟩]
    let split : Fin 4 → Bool := fun s => Nat.ble (dc5_residual dc5_sampleModel s) 1
    FiberSplit dc5_sampleModel.obs (dc5_WithinTol dc5_sampleModel) ∧
    CoreHelpers.natMax
      (dc5_cellMaxDiff (xs.filter split) (fun s => s.val))
      (dc5_cellMaxDiff (xs.filter (fun s => !(split s))) (fun s => s.val)) <
      dc5_cellMaxDiff xs (fun s => s.val) := by
  intro xs split
  have hFib := (dc5_structured_residual_witnesses_hidden_fiber dc5_sampleModel
    (s₁ := ⟨0, Nat.zero_lt_succ 3⟩) (s₂ := ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1))⟩)
    rfl (Nat.zero_le 1) (Nat.lt_succ_self 1)).1
  have hSpan : dc5_CellSpan xs (fun s => s.val) 0 3 := by
    refine ⟨?_, ⟨⟨0, Nat.zero_lt_succ 3⟩, .head _, rfl⟩,
      ⟨⟨3, Nat.lt_succ_self 3⟩, .tail _ (.tail _ (.tail _ (.head _))), rfl⟩⟩
    intro x _
    exact ⟨Nat.zero_le x.val, Nat.le_of_lt_succ x.isLt⟩
  have hAlign : ∀ x, x ∈ xs → (split x = true ↔ x.val ≤ 1) := by
    intro x _
    dsimp only [split, dc5_residual, dc5_sampleModel, dc5_absDiff]
    cases Nat.decLe x.val 0 with
    | isTrue h0 =>
      have hxEq0 : x.val = 0 := Nat.le_antisymm h0 (Nat.zero_le x.val)
      rw [if_pos h0, hxEq0]
      exact ⟨fun _ => Nat.zero_le 1, fun _ => rfl⟩
    | isFalse hPos =>
      rw [if_neg hPos, Nat.sub_zero]
      exact CoreHelpers.natBle_true_iff x.val 1
  have hShrink := dc5_residual_split_strictly_shrinks_blind_spot xs (fun s => s.val) split 0 1 3
    hSpan (Nat.zero_le 1) (Nat.lt_trans (Nat.lt_succ_self 1) (Nat.lt_succ_self 2)) hAlign
  exact ⟨hFib, hShrink.2.2⟩

/-! ## Section 2: Three Sharp No-Free-Lunch Walls -/

/-- **No-Free-Lunch Wall 1 — Stealth Zero-Residual Evades Passive Discovery
(`dc5_stealth_zero_residual_evades_passive_discovery`, `0` axioms):**
If on every passive probe state (`inProbe x`) the model residual vanishes identically (`M.actual x = M.pred (M.obs x)`),
while a deployment state `xDep` (`inDeploy xDep`) aliases a probe state `xProbe` (`M.obs xProbe = M.obs xDep`)
with hidden residual `K ≤ dc5_residual M xDep` (`0 < K`):
(1) every passive residual-triggered rule (`trigger 0 = false`) triggers zero splits on probes;
(2) no `obs`-only Boolean monitor can accept all probes and reject `xDep` (`merged_reads_alike`); and
(3) when `M.tol < K`, `FiberSplit M.obs (dc5_WithinTol M)` holds yet stays unseen on probes. -/
theorem dc5_stealth_zero_residual_evades_passive_discovery
    {S : Type u} {Q : Type v} (M : dc5_ResidualModel S Q)
    (inProbe inDeploy : S → Prop)
    (hZeroProbe : ∀ x, inProbe x → M.actual x = M.pred (M.obs x))
    {xProbe xDep : S} (hP : inProbe xProbe) (hD : inDeploy xDep)
    (hAlias : M.obs xProbe = M.obs xDep)
    {K : Nat} (hPosK : 0 < K) (hHidden : K ≤ dc5_residual M xDep)
    (trigger : Nat → Bool) (hPassive : trigger 0 = false) :
    (∀ x, inProbe x → trigger (dc5_residual M x) = false) ∧
    (inDeploy xDep ∧ 0 < dc5_residual M xDep) ∧
    (∀ mon : Q → Bool, (∀ x, inProbe x → mon (M.obs x) = true) → ¬ mon (M.obs xDep) = false) ∧
    (M.tol < K → FiberSplit M.obs (dc5_WithinTol M)) := by
  have hZeroAt : ∀ x, inProbe x → dc5_residual M x = 0 := by
    intro x hx
    unfold dc5_residual
    rw [hZeroProbe x hx, dc5_absDiff_self]
  refine ⟨fun x hx => ?_, ⟨hD, Nat.lt_of_lt_of_le hPosK hHidden⟩, fun mon hMon hDepFalse => ?_, fun hTol => ?_⟩
  · rw [hZeroAt x hx]
    exact hPassive
  · have hEq : mon (M.obs xProbe) = mon (M.obs xDep) :=
      merged_reads_alike (reads := fun w v => w = v) (same := Eq)
        (fun _ _ _ ha hb => ha.symm.trans hb) (judge := mon) hAlias rfl rfl
    have hContra : true = false := (hMon xProbe hP).symm.trans (hEq.trans hDepFalse)
    exact Bool.noConfusion hContra
  · have hResProbe : dc5_residual M xProbe ≤ M.tol := by
      rw [hZeroAt xProbe hP]
      exact Nat.zero_le M.tol
    exact (dc5_structured_residual_witnesses_hidden_fiber M hAlias hResProbe
      (Nat.lt_of_lt_of_le hTol hHidden)).1

/-- Concrete `Type 0` stealth zero-residual witness (`x = false` probe has `0` residual,
`x = true` deploy has `residual = 5`, both aliased under `obs _ = ()`). -/
def dc5_stealthModel : dc5_ResidualModel Bool Unit where
  obs := fun _ => ()
  pred := fun _ => 0
  actual := fun b => if b then 5 else 0
  tol := 0

theorem dc5_stealth_concrete_witness :
    (∀ x, x = false → dc5_residual dc5_stealthModel x = 0) ∧
    5 ≤ dc5_residual dc5_stealthModel true ∧
    FiberSplit dc5_stealthModel.obs (dc5_WithinTol dc5_stealthModel) := by
  have hStealth := dc5_stealth_zero_residual_evades_passive_discovery dc5_stealthModel
    (fun b => b = false) (fun b => b = true)
    (fun _ hx => by rw [hx]; rfl)
    rfl rfl rfl (Nat.zero_lt_succ 4) (Nat.le_refl 5)
    (fun r => Nat.blt 0 r) rfl
  exact ⟨fun x hx => by unfold dc5_residual dc5_stealthModel; rw [hx]; rfl,
    Nat.le_refl 5, hStealth.2.2.2 (Nat.zero_lt_succ 4)⟩

/-- Four-wall envelope inflated by `k` spurious splits of per-split upkeep `splitUpkeep`. -/
def dc5_splitEnvelope (base : FourWallEnvelope) (k splitUpkeep : Nat) : FourWallEnvelope where
  floor := base.floor
  reserve := base.reserve
  coarseDraw := base.coarseDraw
  ifaceDraw := base.ifaceDraw + k * splitUpkeep
  lagSteps := base.lagSteps
  lagRate := base.lagRate
  pooledDeficit := base.pooledDeficit

theorem dc5_splitEnvelope_totalDraw (base : FourWallEnvelope) (k splitUpkeep : Nat) :
    (dc5_splitEnvelope base k splitUpkeep).totalDraw = base.totalDraw + k * splitUpkeep := by
  unfold FourWallEnvelope.totalDraw dc5_splitEnvelope
  dsimp only
  rw [← Nat.add_assoc base.coarseDraw base.ifaceDraw (k * splitUpkeep),
    Nat.add_right_comm (base.coarseDraw + base.ifaceDraw) (k * splitUpkeep) (base.lagSteps * base.lagRate),
    Nat.add_right_comm (base.coarseDraw + base.ifaceDraw + base.lagSteps * base.lagRate) (k * splitUpkeep) base.pooledDeficit]

theorem dc5_lt_succ_div_mul {a d : Nat} (hd : 0 < d) : a < (a / d + 1) * d := by
  have hDecomp := CoreHelpers.div_mod_decomp hd a
  rw [Nat.succ_mul]
  have hLt : (a / d) * d + a % d < (a / d) * d + d := Nat.add_lt_add_left hDecomp.2 ((a / d) * d)
  exact Eq.subst (motive := fun n => n < (a / d) * d + d) hDecomp.1.symm hLt

/-- **No-Free-Lunch Wall 2 — Noise Oversplitting Exhausts Upkeep Cap
(`dc5_noise_oversplitting_exhausts_upkeep_cap`, `0` axioms):**
Whenever `0 < base.floor ≤ base.reserve` and uninformative noise splits add `splitUpkeep > 0`
per split to `base.ifaceDraw` without reducing `coarseDraw` or `pooledDeficit`, by
`kStar := (base.headroom - base.totalDraw) / splitUpkeep + 1` splits (or any `k` with
`base.headroom < base.totalDraw + k * splitUpkeep`), the split-inflated envelope breaches
`FourWallEnvelope.withinEnvelope` and drops `remainingReserve` strictly below `base.floor`. -/
theorem dc5_noise_oversplitting_exhausts_upkeep_cap
    (base : FourWallEnvelope) (hPos : 0 < base.floor) (hInit : base.floor ≤ base.reserve)
    (splitUpkeep : Nat) (hUpPos : 0 < splitUpkeep) :
    let kStar := (base.headroom - base.totalDraw) / splitUpkeep + 1
    let inflated := dc5_splitEnvelope base kStar splitUpkeep
    base.headroom < inflated.totalDraw ∧
    ¬ inflated.withinEnvelope ∧
    inflated.remainingReserve < inflated.floor := by
  intro kStar inflated
  have hProdGt : base.headroom - base.totalDraw < kStar * splitUpkeep :=
    dc5_lt_succ_div_mul hUpPos
  have hHeadLt : base.headroom < base.totalDraw + kStar * splitUpkeep := by
    cases Nat.le_total base.totalDraw base.headroom with
    | inl hLe =>
      have hAdd := Nat.add_lt_add_left hProdGt base.totalDraw
      exact Eq.subst (motive := fun l => l < base.totalDraw + kStar * splitUpkeep)
        (Naturals.add_sub_of_le hLe) hAdd
    | inr hGe =>
      have hProdPos : 0 < kStar * splitUpkeep :=
        Nat.lt_of_le_of_lt (Nat.zero_le _) hProdGt
      have h1 : base.headroom < base.totalDraw + kStar * splitUpkeep :=
        Nat.lt_of_le_of_lt hGe
          (Eq.subst (motive := fun l => l < base.totalDraw + kStar * splitUpkeep)
            (Nat.add_zero base.totalDraw) (Nat.add_lt_add_left hProdPos base.totalDraw))
      exact h1
  have hTotEq : inflated.totalDraw = base.totalDraw + kStar * splitUpkeep :=
    dc5_splitEnvelope_totalDraw base kStar splitUpkeep
  have hExceed : inflated.headroom < inflated.totalDraw :=
    Eq.subst (motive := fun r => inflated.headroom < r) hTotEq.symm hHeadLt
  have hBr := breach_from_headroom_exceeded inflated hPos hInit hExceed
  exact ⟨hExceed, hBr.1, hBr.2⟩

/-- **No-Free-Lunch Wall 3 — Fast Regime Drift Outruns Discovery Lag
(`dc5_fast_regime_drift_outruns_discovery_lag`, `0` axioms):**
Under a regime-drift deadline `cut : CutAt (lagReserveViable E) driftPeriod` (`0 < E.floor ≤ E.reserve`),
splitting discovery + actuation lag as `E.lagSteps = detectLag + splitLag`:
(1) when `driftPeriod ≤ detectLag + splitLag`, the discovered seam is stale on arrival and
    breaches `E.withinEnvelope` (`lag_late_turnaround_breaches_cutAt`), whereas
(2) when `detectLag + splitLag < driftPeriod`, seam discovery completes in time and preserves
    `E.withinEnvelope` (`lag_turnaround_fits_cutAt`). -/
theorem dc5_fast_regime_drift_outruns_discovery_lag
    (E : FourWallEnvelope) (hPos : 0 < E.floor) (hInit : E.floor ≤ E.reserve)
    (driftPeriod detectLag splitLag : Nat)
    (cut : CutAt (lagReserveViable E) driftPeriod)
    (hSteps : E.lagSteps = detectLag + splitLag) :
    (driftPeriod ≤ detectLag + splitLag → ¬ E.withinEnvelope) ∧
    (detectLag + splitLag < driftPeriod → E.withinEnvelope) :=
  ⟨fun hLate => lag_late_turnaround_breaches_cutAt E hPos hInit cut hSteps hLate,
   fun hInTime => (lag_turnaround_fits_cutAt E hPos hInit cut hSteps).mpr hInTime⟩

/-- Concrete `Type 0` fast-drift vs timely-discovery separation witness (`driftPeriod = 3`). -/
def dc5_driftEnvelope (lagSteps : Nat) : FourWallEnvelope where
  floor := 10
  reserve := 20
  coarseDraw := 2
  ifaceDraw := 2
  lagSteps := lagSteps
  lagRate := 2
  pooledDeficit := 1

theorem dc5_driftEnvelope_cutAt_three :
    CutAt (lagReserveViable (dc5_driftEnvelope 1)) 3 := by
  refine ⟨?_, ?_⟩
  · intro hViable
    dsimp only [lagReserveViable, dc5_driftEnvelope] at hViable
    exact absurd hViable (Nat.not_le_of_gt (Nat.lt_succ_self 9))
  · intro m hLt
    dsimp only [lagReserveViable, dc5_driftEnvelope]
    cases m with
    | zero => exact Nat.le_add_right 10 5
    | succ m' =>
      cases m' with
      | zero => exact Nat.le_add_right 10 3
      | succ m'' =>
        cases m'' with
        | zero => exact Nat.le_add_right 10 1
        | succ m''' => exact absurd hLt (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le m''')))))

theorem dc5_walls_concrete_separation_witness :
    (¬ (dc5_splitEnvelope (dc5_driftEnvelope 1) 2 2).withinEnvelope) ∧
    (¬ (dc5_driftEnvelope 3).withinEnvelope) ∧
    (dc5_driftEnvelope 2).withinEnvelope := by
  have hOver := dc5_noise_oversplitting_exhausts_upkeep_cap (dc5_driftEnvelope 1)
    (Nat.succ_pos 9) (Nat.le_add_right 10 10) 2 (Nat.zero_lt_succ 1)
  have hkEq : ((dc5_driftEnvelope 1).headroom - (dc5_driftEnvelope 1).totalDraw) / 2 + 1 = 2 := rfl
  have hOver2 : ¬ (dc5_splitEnvelope (dc5_driftEnvelope 1) 2 2).withinEnvelope :=
    Eq.subst (motive := fun k => ¬ (dc5_splitEnvelope (dc5_driftEnvelope 1) k 2).withinEnvelope) hkEq hOver.2.1
  have hFast := (dc5_fast_regime_drift_outruns_discovery_lag (dc5_driftEnvelope 3)
    (Nat.succ_pos 9) (Nat.le_add_right 10 10) 3 1 2 dc5_driftEnvelope_cutAt_three rfl).1
    (Nat.le_refl 3)
  have hTimely := (dc5_fast_regime_drift_outruns_discovery_lag (dc5_driftEnvelope 2)
    (Nat.succ_pos 9) (Nat.le_add_right 10 10) 3 1 1 dc5_driftEnvelope_cutAt_three rfl).2
    (Nat.lt_succ_self 2)
  exact ⟨hOver2, hFast, hTimely⟩

/-! ## Section 3: Both Non-Entailment Boundaries (`验 ⊭` and `独 ⊭`) -/

/-- Finite `n`-step prefix of an empirical residual trace `Nat → Nat`. -/
def dc5_residualPrefix : Nat → (Nat → Nat) → List Nat
  | 0, tr => [tr 0]
  | n + 1, tr => tr (n + 1) :: dc5_residualPrefix n tr

def dc5_zeroResidualTrace : Nat → Nat := fun _ => 0

def dc5_lateDriftResidualTrace (T : Nat) : Nat → Nat :=
  fun t => if t ≤ T then 0 else 5

theorem dc5_residualPrefix_eq (T : Nat) :
    ∀ n, n ≤ T → dc5_residualPrefix n dc5_zeroResidualTrace =
      dc5_residualPrefix n (dc5_lateDriftResidualTrace T)
  | 0, hLe => by
    dsimp only [dc5_residualPrefix, dc5_zeroResidualTrace, dc5_lateDriftResidualTrace]
    rw [if_pos hLe]
  | n + 1, hLe => by
    dsimp only [dc5_residualPrefix, dc5_zeroResidualTrace, dc5_lateDriftResidualTrace]
    rw [if_pos hLe]
    exact congrArg (0 :: ·) (dc5_residualPrefix_eq T n (Nat.le_trans (Nat.le_succ n) hLe))

/-- **Model–World / Finite-Prefix Boundary (`dc5_finite_prefix_cannot_certify_seam_discovery`,
`0` axioms, `验 ⊭`):**
No sound and complete finite-prefix classifier `clf : List Nat → Prop` can certify eternal zero
residual `∀ t, tr t = 0` from any `T`-step prefix of empirical residuals (via `FinitePrefixFirewall`). -/
theorem dc5_finite_prefix_cannot_certify_seam_discovery (T : Nat) (clf : List Nat → Prop) :
    ((∀ tr, clf (dc5_residualPrefix T tr) → ∀ t, tr t = 0) →
      ¬ clf (dc5_residualPrefix T dc5_zeroResidualTrace)) ∧
    ¬ ((∀ tr, (∀ t, tr t = 0) → clf (dc5_residualPrefix T tr)) ∧
       (∀ tr, clf (dc5_residualPrefix T tr) → ∀ t, tr t = 0)) := by
  have hGood : ∀ t, dc5_zeroResidualTrace t = 0 := fun _ => rfl
  have hBad : ¬ ∀ t, dc5_lateDriftResidualTrace T t = 0 := by
    intro hAll
    have hStep : dc5_lateDriftResidualTrace T (T + 1) = 0 := hAll (T + 1)
    dsimp only [dc5_lateDriftResidualTrace] at hStep
    rw [if_neg (Nat.not_succ_le_self T)] at hStep
    exact Nat.noConfusion hStep
  have hClosed : Closed (fun a b => dc5_residualPrefix T a = dc5_residualPrefix T b)
      (fun tr => clf (dc5_residualPrefix T tr)) :=
    prefix_factored_closed dc5_residualPrefix T clf
  have hRef := agree_refutes_exact_classifier
    (Agree := fun a b => dc5_residualPrefix T a = dc5_residualPrefix T b)
    (TailProp := fun tr => ∀ t, tr t = 0)
    (dc5_residualPrefix_eq T T (Nat.le_refl T)) hGood hBad
    (fun tr => clf (dc5_residualPrefix T tr)) hClosed
  exact ⟨hRef.1, hRef.2.2⟩

/-- External normative stance independent of empirical seam discovery (`独 ⊭`). -/
inductive dc5_Orientation : Type where
  | repairSeam
  | exploitBlindSpot

/-- Bundled empirical discovery witness state (`Type 0`). -/
structure dc5_DiscoveryWitness where
  envelope : FourWallEnvelope
  model : dc5_ResidualModel (Fin 4) Unit

def dc5_HoldsDiscovery (w : dc5_DiscoveryWitness) : Prop :=
  w.envelope.withinEnvelope ∧ FiberSplit w.model.obs (dc5_WithinTol w.model)

def dc5_canonicalDiscoveryWitness : dc5_DiscoveryWitness where
  envelope := dc5_driftEnvelope 2
  model := dc5_sampleModel

theorem dc5_canonicalDiscoveryWitness_holds :
    dc5_HoldsDiscovery dc5_canonicalDiscoveryWitness :=
  ⟨dc5_walls_concrete_separation_witness.2.2, dc5_sample_discovery_and_shrinkage_witness.1⟩

/-- **Normative Non-Entailment Boundary (`dc5_seam_discovery_not_entails_orientation`,
`0` axioms, `独 ⊭`):**
Even successful empirical seam discovery (`FiberSplit`) paired with timely `FourWallEnvelope`
preservation is `ParamIndep` of `dc5_Orientation` and never entails `dc5_Orientation.repairSeam`
via `ParamIndep.cannot_entail`. -/
theorem dc5_seam_discovery_not_entails_orientation :
    ¬ (∀ (w : dc5_DiscoveryWitness) (o : dc5_Orientation),
        dc5_HoldsDiscovery w → o = dc5_Orientation.repairSeam) :=
  ParamIndep.cannot_entail
    (D := dc5_DiscoveryWitness) (V := dc5_Orientation)
    (paramIndep_of_dynamics dc5_HoldsDiscovery)
    (Target := fun o => o = dc5_Orientation.repairSeam)
    (d := dc5_canonicalDiscoveryWitness)
    (v := dc5_Orientation.repairSeam)
    (v₀ := dc5_Orientation.exploitBlindSpot)
    dc5_canonicalDiscoveryWitness_holds
    (fun hEq => dc5_Orientation.noConfusion hEq)

end UnificationFrontiers.EmpiricalSeamDiscovery
