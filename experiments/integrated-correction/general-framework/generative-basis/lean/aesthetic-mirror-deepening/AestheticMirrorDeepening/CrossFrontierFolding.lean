import HarmonyAesthetics
import AestheticCognitionMirror
import OverlapGapGluing.LocalGlobalGluing
import PolyTimeOversight
import CrossScaleUnification.WindowOrder
import CrossScaleUnification.SplitDivergence
import Mathlib.Tactic

/-!
# Cross-Frontier Rule 4 Folding (`AestheticMirrorDeepening.CrossFrontierFolding`)

Row `HA3`, Route B, Std-3 Mathlib `L2` module (`propext`, `Classical.choice`, `Quot.sound`; zero
`sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`opaque`/`partial`/`lemma`/`private`/`class`/
`instance`, zero `UniversalKernel` imports).

Folds `HA1` (`HarmonyAesthetics`, `#107`) and `HA2` (`AestheticCognitionMirror`, `#118`) into three
converged frontier packages on `main` (`OverlapGapGluing` `#116`, `PolyTimeOversight` `#121`, and
`CrossScaleUnification` `#117`) without duplicating underlying kernel proofs:

1. **Cycle frustration → `OverlapGapGluing` local-to-global parity-section obstruction (§1):**
   Translates `AestheticCognitionMirror.oddCycleDefectSystem` and `HarmonyAesthetics.cycleCommaLinearSystem`
   into `Becoming.ParitySystem` (`cycleParitySystem`), proves exact support equivalence
   (`cycleParitySystem_support_iff`), lifts odd cycle holonomy into
   `OverlapGapGluing.parity_contradiction_forbids_global_section`,
   `OverlapGapGluing.parity_glues_or_contradicts`, and
   `OverlapGapGluing.parity_met_ceiling_and_indexed_gap`, and folds `HA1`'s Pythagorean comma
   (`comma_gluing_obstruction_int`, `L = 12`) directly into the `OverlapGapGluing` obstruction
   (`comma_cycle_folds_into_ogp_obstruction`).
2. **`HA2` `T2`/`T4` consensus & coarse-observation blindness → `PolyTimeOversight` (§2):**
   Defines `ObsFactored` monitors and proves zero-advantage indistinguishability + `TPR + TNR ≤ 1`
   tradeoffs (`obsFactored_merged_pair_blind`, calling `PolyTimeOversight.monitor_tpr_fpr_tradeoff`)
   on merged pairs; embeds `T2` (`CultureWorld`: `wGenuineCulture` vs `wHypeBubble`) and `T4`
   (`SixWordState`: `sixGateConfluentState` vs `sixWordCounterfeitWitness`) into
   `Fin (lam + 1) → Bool` via parity shares (`parity_plant_folds_t2_t4_blindness`), routing both
   through `PolyTimeOversight.parity_plant_monitor_blind`,
   `PolyTimeOversight.whitebox_monitor_tradeoff`, and `PolyTimeOversight.poly_blackbox_backdoor_blindness`.
3. **`HA2` `T4` detection & lag windows → `CrossScaleUnification.WindowOrder` (§3):**
   Places `sixGateFullWindow`, `sixWordSurfaceObs`, `staticProxyObs`, and `staticPartialProxyScore`
   along `CrossScaleUnification`'s window order (`fiberSplit_coarsen`, `readable_refine`); shows
   finite-prefix splits `sixGateStreamPrefix d` persist to every shorter window `w ≤ d`
   (`sixGate_prefix_split_coarsens`); routes `T4`'s stealth-burst horizon `N + N - 1` through
   `CrossScaleUnification.lag_window_closed` and `CrossScaleUnification.lag_window_wall_via_kernel`
   (`sixGate_lag_window_wall_via_windowOrder`); and instantiates `CrossScaleUnification.fiberSplit_kl_witness`
   to show zero coarse surface KL divergence alongside positive confluence KL divergence
   (`sixGate_surface_kl_split_witness`).

## Limitations & Failure Walls
What is not proved: (1) Rule 2 empirical correspondence — whether any real tuning lattice,
recommender platform, RLHF monitor, or neural training loop realizes `cycleParitySystem`,
`QueryBounded`, `QTree`, or `HistoryPolicy` with a bounded window is an empirical recognition
outside these theorems; (2) finite passing prefixes never certify eternal confluence (`验 ⊭`,
preserved via `sixGate_prefix_split_coarsens`), and sybil probes or exogenous shocks beyond
headroom still defeat finite monitors (`WALL-T1`–`WALL-T5`); (3) the `T2`/`T4` coordinate
embeddings into `Fin (lam + 1) → Bool` establish structural subsumption of the merged-surface
blindness regime inside `PolyTimeOversight`, not a hardness proof for arbitrary downstream
classifiers; and (4) mechanistic gluing, oversight, and window-order theorems entail no ethical or
aesthetic value choice (`独 ⊭`, preserved from `HarmonyAesthetics` and `AestheticCognitionMirror`).
-/

namespace AestheticMirrorDeepeningDynamics

open HarmonyAesthetics
open AestheticCognitionMirror

/-! ## §1. HA1/HA2 Cycle Frustration Folded into `OverlapGapGluing` -/

/-- `Becoming.addParity` and `Bool.xor` coincide identically. -/
theorem addParity_eq_xor (a b : Bool) : Becoming.addParity a b = xor a b := by
  cases a <;> cases b <;> rfl

/-- `Becoming.oddOver` over any list equals `AestheticCognitionMirror.holonomy` of its map. -/
theorem oddOver_eq_holonomy {α : Type} (f : α → Bool) :
    ∀ l : List α, Becoming.oddOver l f = holonomy (l.map f)
  | [] => rfl
  | a :: as => by
    change Becoming.addParity (f a) (Becoming.oddOver as f) = xor (f a) (holonomy (as.map f))
    rw [addParity_eq_xor, oddOver_eq_holonomy f as]

/-- `Becoming.oddOver` equals `HarmonyAesthetics.parityAmounts.totalOf`. -/
theorem oddOver_eq_parityAmounts_totalOf {α : Type} (f : α → Bool) :
    ∀ l : List α, Becoming.oddOver l f = HarmonyAesthetics.parityAmounts.totalOf l f
  | [] => rfl
  | a :: as => by
    change Becoming.addParity (f a) (Becoming.oddOver as f) =
      xor (f a) (HarmonyAesthetics.parityAmounts.totalOf as f)
    rw [addParity_eq_xor, oddOver_eq_parityAmounts_totalOf f as]

/-- Every member of `indexList n` is strictly less than `n`. -/
theorem mem_indexList_lt : ∀ {n m : Nat}, m ∈ indexList n → m < n
  | 0, _, h => nomatch h
  | n + 1, _, h => by
    cases h with
    | head => exact Nat.lt_succ_self n
    | tail _ hm => exact Nat.lt_trans (mem_indexList_lt hm) (Nat.lt_succ_self n)

/-- Every natural number strictly below `n` belongs to `indexList n`. -/
theorem mem_indexList_of_lt : ∀ {n m : Nat}, m < n → m ∈ indexList n
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, m, h => by
    rcases Nat.lt_or_ge m n with hLt | hGe
    · exact List.Mem.tail n (mem_indexList_of_lt hLt)
    · have hEq : m = n := Nat.le_antisymm (Nat.le_of_lt_succ h) hGe
      subst m
      exact List.Mem.head (indexList n)

/-- `indexList n` has no duplicate vertices or edges. -/
theorem indexList_distinct : ∀ n : Nat, Becoming.Distinct (indexList n)
  | 0 => trivial
  | n + 1 => ⟨fun h => Nat.lt_irrefl n (mem_indexList_lt h), indexList_distinct n⟩

/-- `natEqb a b = true` implies `a = b`. -/
theorem natEqb_eq : ∀ {a b : Nat}, natEqb a b = true → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | _ + 1, _ + 1, h => congrArg Nat.succ (natEqb_eq h)

/-- Edge-vertex incidence mask of the `L`-cycle: edge `k` counts vertex `c` iff `c` sits at
exactly one of the two endpoints `wrapIndex L (k + 1)` and `wrapIndex L k`. -/
def cycleParityCounts (L k c : Nat) : Bool :=
  xor (natEqb (wrapIndex L (k + 1)) c) (natEqb (wrapIndex L k) c)

/-- `HA2`'s `oddCycleDefectSystem L δ` packaged as a `Becoming.ParitySystem Nat Nat` for
`OverlapGapGluing`. -/
def cycleParitySystem (L : Nat) (δ : Nat → Bool) : Becoming.ParitySystem Nat Nat where
  claims := indexList L
  counts := cycleParityCounts L
  odd := δ

theorem cycleParityCounts_and_eq_vertexMark (L k c : Nat) (g : Bool) :
    (cycleParityCounts L k c && g) =
      xor (vertexMark L c g (k + 1)) (vertexMark L c g k) := by
  unfold cycleParityCounts vertexMark
  cases g <;> cases natEqb (wrapIndex L (k + 1)) c <;> cases natEqb (wrapIndex L k) c <;> rfl

/-- Pointwise evaluation of `cycleParitySystem L δ` agrees identically with `oddCycleDefectSystem L δ`. -/
theorem cycleParitySystem_value_eq (L : Nat) (δ : Nat → Bool) (k : Nat) (v : Nat → Bool) :
    (cycleParitySystem L δ).value k v = (oddCycleDefectSystem L δ).value k v := by
  change Becoming.oddOver (indexList L) (fun c => cycleParityCounts L k c && v c) =
    HarmonyAesthetics.parityAmounts.totalOf (indexList L)
      (fun c => xor (vertexMark L c (v c) (k + 1)) (vertexMark L c (v c) k))
  rw [oddOver_eq_parityAmounts_totalOf]
  exact Becoming.Amounts.totalOf_congr (M := HarmonyAesthetics.parityAmounts)
    (fun c _ => cycleParityCounts_and_eq_vertexMark L k c (v c))

/-- Context support in `cycleParitySystem L δ` coincides with context support in
`oddCycleDefectSystem L δ`. -/
theorem cycleParitySystem_support_iff (L : Nat) (δ : Nat → Bool) (k : Nat) (v : Nat → Bool) :
    (cycleParitySystem L δ).support k v ↔ (oddCycleDefectSystem L δ).support k v := by
  unfold Becoming.ParitySystem.support Becoming.LinearSystem.support
  rw [cycleParitySystem_value_eq]
  rfl

/-- Odd cycle holonomy produces a `Becoming.ParitySystem.Contradicts` witness over `indexList L`. -/
theorem cycleParitySystem_contradicts_of_odd_holonomy (L : Nat) (δ : Nat → Bool)
    (hOdd : holonomy ((indexList L).map δ) = true) :
    (cycleParitySystem L δ).Contradicts (indexList L) := by
  refine ⟨fun c _ => ?_, ?_⟩
  · change Becoming.oddOver (indexList L) (fun k => cycleParityCounts L k c) = false
    rw [oddOver_eq_parityAmounts_totalOf]
    have hTel := telescope_parity (fun j => natEqb (wrapIndex L j) c) L
    have hEq : HarmonyAesthetics.parityAmounts.totalOf (indexList L)
        (fun k => cycleParityCounts L k c) =
        xor (natEqb (wrapIndex L L) c) (natEqb (wrapIndex L 0) c) := hTel
    rw [hEq, wrapIndex_top L, wrapIndex_zero L]
    cases natEqb 0 c <;> rfl
  · change Becoming.oddOver (indexList L) δ = true
    rw [oddOver_eq_holonomy]
    exact hOdd

/-- **Cycle frustration forbids an `OverlapGapGluing` global section.**
Whenever the `L`-cycle defect specification `δ` has odd holonomy, `OverlapGapGluing`'s
`parityContextNet` admits no global section and `FrustratedCycle L δ` holds. -/
theorem cycle_frustration_forbids_ogp_global_section (L : Nat) (δ : Nat → Bool)
    (hOdd : holonomy ((indexList L).map δ) = true) :
    ¬ (OverlapGapGluing.parityContextNet (cycleParitySystem L δ) (indexList L)).HasGlobalSection ∧
      FrustratedCycle L δ := by
  have hContra := cycleParitySystem_contradicts_of_odd_holonomy L δ hOdd
  have hNoSec : ¬ (OverlapGapGluing.parityContextNet (cycleParitySystem L δ)
      (indexList L)).HasGlobalSection :=
    OverlapGapGluing.parity_contradiction_forbids_global_section
      (cycleParitySystem L δ) (indexList L) (fun _ hk => hk) hContra
  have hFrust : FrustratedCycle L δ := general_odd_cycle_gluing_contradiction L δ hOdd
  exact ⟨hNoSec, hFrust⟩

/-- **Cycle gluing dichotomy via `OverlapGapGluing`:** either the `L`-cycle parity context net has
a global section, or a sub-selection of its edges contradicts. -/
theorem cycle_glues_or_contradicts_via_ogp (L : Nat) (δ : Nat → Bool) :
    (OverlapGapGluing.parityContextNet (cycleParitySystem L δ) (indexList L)).HasGlobalSection ∨
      ∃ ks, (∀ k, k ∈ ks → k ∈ indexList L) ∧ (cycleParitySystem L δ).Contradicts ks :=
  OverlapGapGluing.parity_glues_or_contradicts
    (cycleParitySystem L δ) (indexList_distinct L) (indexList L)

/-- Helper: summing a single Kronecker spike `cond (natEqb c k) b false` over `indexList n` gives `b`
whenever `k < n`. -/
theorem parityTotal_spike_indexList :
    ∀ (n k : Nat) (b : Bool), k < n →
      HarmonyAesthetics.parityAmounts.totalOf (indexList n)
        (fun c => cond (natEqb c k) b false) = b
  | 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | n + 1, k, b, hk => by
    rcases Nat.lt_or_ge k n with hLt | hGe
    · have hNe : natEqb n k = false := by
        cases hEq : natEqb n k with
        | false => rfl
        | true =>
          have hnk : n = k := natEqb_eq hEq
          omega
      change xor (cond (natEqb n k) b false)
          (HarmonyAesthetics.parityAmounts.totalOf (indexList n)
            (fun c => cond (natEqb c k) b false)) = b
      rw [hNe, parityTotal_spike_indexList n k b hLt]
      cases b <;> rfl
    · have hEq : k = n := Nat.le_antisymm (Nat.le_of_lt_succ hk) hGe
      subst hEq
      have hTailZero : HarmonyAesthetics.parityAmounts.totalOf (indexList k)
          (fun c => cond (natEqb c k) b false) = false := by
        have hZeroOn : ∀ l : List Nat, (∀ c, c ∈ l → c < k) →
            HarmonyAesthetics.parityAmounts.totalOf l (fun c => cond (natEqb c k) b false) =
              false := by
          intro l hl
          induction l with
          | nil => rfl
          | cons y ys ih =>
            have hyLt : y < k := hl y (List.Mem.head ys)
            have hyNe : natEqb y k = false := by
              cases hB : natEqb y k with
              | false => rfl
              | true =>
                have : y = k := natEqb_eq hB
                omega
            change xor (cond (natEqb y k) b false)
                (HarmonyAesthetics.parityAmounts.totalOf ys
                  (fun c => cond (natEqb c k) b false)) = false
            rw [hyNe, ih (fun z hz => hl z (List.Mem.tail y hz))]
            rfl
        exact hZeroOn (indexList k) (fun _ hc => mem_indexList_lt hc)
      change xor (cond (natEqb k k) b false)
          (HarmonyAesthetics.parityAmounts.totalOf (indexList k)
            (fun c => cond (natEqb c k) b false)) = b
      rw [natEqb_refl k, hTailZero]
      cases b <;> rfl

/-- Local edge-indexed assignment for edge `k`: assign `δ k` to vertex `k` and `false` elsewhere. -/
def cycleEdgeLocalAssign (δ : Nat → Bool) (k c : Nat) : Bool :=
  cond (natEqb c k) (δ k) false

/-- When `2 ≤ L`, each individual edge `k < L` is met by `cycleEdgeLocalAssign δ k`. -/
theorem cycleEdgeLocalAssign_support {L : Nat} (hL : 2 ≤ L) (δ : Nat → Bool) {k : Nat}
    (hk : k ∈ indexList L) : (cycleParitySystem L δ).support k (cycleEdgeLocalAssign δ k) := by
  have hkLt : k < L := mem_indexList_lt hk
  rw [cycleParitySystem_support_iff]
  change (oddCycleDefectSystem L δ).value k (cycleEdgeLocalAssign δ k) = δ k
  change HarmonyAesthetics.parityAmounts.totalOf (indexList L)
      (fun c => xor (vertexMark L c (cycleEdgeLocalAssign δ k c) (k + 1))
        (vertexMark L c (cycleEdgeLocalAssign δ k c) k)) = δ k
  have hWrapK : wrapIndex L k = k := by
    unfold wrapIndex
    have hNe : natEqb k L = false := by
      cases hB : natEqb k L with
      | false => rfl
      | true =>
        have : k = L := natEqb_eq hB
        omega
    rw [hNe]
    rfl
  have hWrapSuccNe : natEqb (wrapIndex L (k + 1)) k = false := by
    cases hB : natEqb (wrapIndex L (k + 1)) k with
    | false => rfl
    | true =>
      have hEq : wrapIndex L (k + 1) = k := natEqb_eq hB
      unfold wrapIndex at hEq
      cases hTop : natEqb (k + 1) L with
      | true =>
        have hk1 : k + 1 = L := natEqb_eq hTop
        rw [hTop] at hEq
        change 0 = k at hEq
        omega
      | false =>
        rw [hTop] at hEq
        change k + 1 = k at hEq
        omega
  have hCongr : HarmonyAesthetics.parityAmounts.totalOf (indexList L)
      (fun c => xor (vertexMark L c (cycleEdgeLocalAssign δ k c) (k + 1))
        (vertexMark L c (cycleEdgeLocalAssign δ k c) k)) =
      HarmonyAesthetics.parityAmounts.totalOf (indexList L)
        (fun c => cond (natEqb c k) (δ k) false) := by
    refine Becoming.Amounts.totalOf_congr (M := HarmonyAesthetics.parityAmounts) (fun c _ => ?_)
    unfold cycleEdgeLocalAssign vertexMark
    cases hCk : natEqb c k with
    | false =>
      cases natEqb (wrapIndex L (k + 1)) c <;> cases natEqb (wrapIndex L k) c <;> rfl
    | true =>
      have hEq : c = k := natEqb_eq hCk
      rw [hEq, hWrapK, hWrapSuccNe, natEqb_refl k]
      cases δ k <;> rfl
  rw [hCongr]
  exact parityTotal_spike_indexList L k (δ k) hkLt

/-- **Bell-type mixture ceiling and contextual gap on frustrated cycles (`OverlapGapGluing`):**
Over a cycle of length `L ≥ 2` with odd holonomy, every mixture of context-free assignments meets
at most `L - 1` of the `L` edges on average, while edge-indexed assignments meet all `L`. -/
theorem cycle_mixture_ceiling_and_indexed_gap (L : Nat) (hL : 2 ≤ L) (δ : Nat → Bool)
    (hOdd : holonomy ((indexList L).map δ) = true) (mix : List (Nat → Bool)) :
    Becoming.total mix (fun v => Becoming.total (indexList L)
        (fun k => cond ((cycleParitySystem L δ).met k v) 1 0)) + mix.length ≤
        Becoming.total mix (fun _ => L) ∧
      Becoming.total (indexList L)
        (fun k => cond ((cycleParitySystem L δ).met k (cycleEdgeLocalAssign δ k)) 1 0) = L := by
  have hContra := cycleParitySystem_contradicts_of_odd_holonomy L δ hOdd
  have hGap := OverlapGapGluing.parity_met_ceiling_and_indexed_gap
    (cycleParitySystem L δ) hContra mix (cycleEdgeLocalAssign δ)
    (fun k hk => cycleEdgeLocalAssign_support hL δ hk)
  have hLen : (indexList L).length = L := by
    have hAux : ∀ n : Nat, (indexList n).length = n := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => exact congrArg Nat.succ ih
    exact hAux L
  have hMulLen : Becoming.total mix (fun _ => (indexList L).length) =
      Becoming.total mix (fun _ => L) := by
    rw [hLen]
  refine ⟨?_, ?_⟩
  · exact hMulLen ▸ hGap.1
  · exact hGap.2.trans hLen

/-- **`HA1` Pythagorean comma cycle folded into `OverlapGapGluing`:**
For any `N ≥ 2` and odd defect `H` (including `N = 12`, `H = 7153 = 3^12 - 2^19`), the concentrated
defect system has no `OverlapGapGluing` global section, satisfies `FrustratedCycle`, and matches
`HA1`'s `comma_gluing_obstruction_int`. -/
theorem comma_cycle_folds_into_ogp_obstruction (N : Nat) (hN : 2 ≤ N) (H : Nat)
    (hOdd : isOdd H = true) :
    ¬ (OverlapGapGluing.parityContextNet
        (cycleParitySystem N (concentratedDefect (isOdd H))) (indexList N)).HasGlobalSection ∧
      FrustratedCycle N (concentratedDefect (isOdd H)) ∧
      (∃ ws : List (Fin N × Becoming.Amounts.Additive parityAmounts parityAmounts),
        (cycleCommaLinearSystem N hN (isOdd H)).Contradicts ws) := by
  have hHol : holonomy ((indexList N).map (concentratedDefect (isOdd H))) = true := by
    cases N with
    | zero => exact absurd hN (Nat.not_succ_le_zero 1)
    | succ n => exact (concentratedDefect_holonomy (isOdd H) n).trans hOdd
  have hOgp := cycle_frustration_forbids_ogp_global_section N (concentratedDefect (isOdd H)) hHol
  have hHa1 := (comma_gluing_obstruction_int N hN H hOdd).2
  exact ⟨hOgp.1, hOgp.2, hHa1⟩

/-! ## §2. HA2 `T2`/`T4` Blindness Folded into `PolyTimeOversight` -/

/-- Observer class of Boolean monitors whose decisions factor through an observation map `obs`. -/
def ObsFactored {Y Obs : Type} (obs : Y → Obs) : Set (Y → Bool) :=
  { D | ∃ g : Obs → Bool, ∀ y, D y = g (obs y) }

/-- Acceptance probability under a Dirac point mass evaluates the monitor at that point. -/
theorem acceptProb_diracDist {Y : Type} [Fintype Y] [DecidableEq Y] (u₀ : Y) (D : Y → Bool) :
    CryptoClosure.acceptProb (ObservationalFidelity.diracDist u₀) D =
      if D u₀ then 1 else 0 := by
  unfold CryptoClosure.acceptProb ObservationalFidelity.diracDist FiniteProb.diracDist
  dsimp only
  have hSum : (∑ y : Y, if D y then (if y = u₀ then (1 : ℝ) else 0) else 0) =
      ∑ y : Y, if y = u₀ then (if D u₀ then (1 : ℝ) else 0) else 0 := by
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : y = u₀
    · subst hy; simp
    · simp [hy]
  rw [hSum, Finset.sum_ite_eq' Finset.univ u₀]
  simp

/-- **Merged-observation blindness via `PolyTimeOversight`:**
Whenever `obs s = obs t` on a finite carrier `Y`, every `ObsFactored obs` monitor has zero
distinguishing advantage between `diracDist s` and `diracDist t` and obeys the `TPR + TNR ≤ 1`
tradeoff of `PolyTimeOversight.monitor_tpr_fpr_tradeoff`. -/
theorem obsFactored_merged_pair_blind {Y Obs : Type} [Fintype Y] [DecidableEq Y]
    (obs : Y → Obs) {s t : Y} (hMerge : obs s = obs t) :
    CryptoClosure.CompIndist (ObsFactored obs) 0
        (ObservationalFidelity.diracDist s) (ObservationalFidelity.diracDist t) ∧
      (∀ M ∈ ObsFactored obs,
        CryptoClosure.acceptProb (ObservationalFidelity.diracDist s) M +
          (1 - CryptoClosure.acceptProb (ObservationalFidelity.diracDist t) M) ≤ 1) := by
  have hInd : CryptoClosure.CompIndist (ObsFactored obs) 0
      (ObservationalFidelity.diracDist s) (ObservationalFidelity.diracDist t) := by
    intro D hD
    rcases hD with ⟨g, hG⟩
    have hEq : D s = D t := (hG s).trans ((congrArg g hMerge).trans (hG t).symm)
    unfold CryptoClosure.distAdv
    rw [acceptProb_diracDist s D, acceptProb_diracDist t D, hEq, sub_self, abs_zero]
  have hTrade : ∀ M ∈ ObsFactored obs,
      CryptoClosure.acceptProb (ObservationalFidelity.diracDist s) M +
        (1 - CryptoClosure.acceptProb (ObservationalFidelity.diracDist t) M) ≤ 1 := by
    intro M hM
    have hSing : CryptoClosure.CompIndist {M} 0
        (ObservationalFidelity.diracDist s) (ObservationalFidelity.diracDist t) :=
      CryptoClosure.compIndist_anti_class (Set.singleton_subset_iff.mpr hM) hInd
    have hBound := PolyTimeOversight.monitor_tpr_fpr_tradeoff
      (ObservationalFidelity.diracDist s) (ObservationalFidelity.diracDist t) M 0 hSing
    linarith
  exact ⟨hInd, hTrade⟩

/-- `T2` parity-share embedding: hides the `GroundedRenewal` bit (`wGenuineCulture` vs
`wHypeBubble`) inside the `(lam + 1)`-bit parity of `w`. -/
def parityCultureEmbed (lam : ℕ) (w : Fin (lam + 1) → Bool) : CultureWorld :=
  if CryptoClosure.bitParity w then wHypeBubble else wGenuineCulture

/-- Every `T2` consensus surface on `parityCultureEmbed` is constant across all weight strings. -/
theorem consensusSurface_parityCultureEmbed_const (lam : ℕ) (w : Fin (lam + 1) → Bool) :
    consensusSurface (parityCultureEmbed lam w) = (40, 3, 2) := by
  unfold parityCultureEmbed
  cases CryptoClosure.bitParity w <;> rfl

/-- `T4` parity-share embedding: hides the counterfeit face `face` (`sixGateConfluentState` vs
`sixWordCounterfeitWitness face`) inside the `(lam + 1)`-bit parity of `w`. -/
def paritySixWordEmbed (face : SixWordCounterfeitFace) (lam : ℕ)
    (w : Fin (lam + 1) → Bool) : SixWordState :=
  if CryptoClosure.bitParity w then sixWordCounterfeitWitness face else sixGateConfluentState

/-- Every `T4` surface observation on `paritySixWordEmbed` equals the confluent surface. -/
theorem sixWordSurfaceObs_paritySixWordEmbed_const (face : SixWordCounterfeitFace) (lam : ℕ)
    (w : Fin (lam + 1) → Bool) :
    sixWordSurfaceObs (paritySixWordEmbed face lam w) =
      sixWordSurfaceObs sixGateConfluentState := by
  unfold paritySixWordEmbed
  cases CryptoClosure.bitParity w
  · rfl
  · exact (six_word_surface_obs_merges_counterfeit face).symm

/-- Pulling back any `ObsFactored` monitor through a constant observation yields a `0`-query
monitor, hence inside `CryptoClosure.QueryBounded (lam + 1) lam`. -/
theorem pullback_const_in_queryBounded {Y Obs : Type} (lam : ℕ)
    (embed : (Fin (lam + 1) → Bool) → Y) (obs : Y → Obs) (c : Obs)
    (hConst : ∀ w, obs (embed w) = c)
    (D : Y → Bool) (hD : D ∈ ObsFactored obs) :
    (fun w => D (embed w)) ∈ CryptoClosure.QueryBounded (lam + 1) lam := by
  rcases hD with ⟨g, hG⟩
  refine ⟨∅, by simp, fun x y _ => ?_⟩
  dsimp only
  rw [hG (embed x), hG (embed y), hConst x, hConst y]

/-- `cleanWeights lam` gives probability `1` to `GroundedRenewal` (via `portOpen`) on
`parityCultureEmbed lam`, while `plantedWeights lam` gives probability `0`. -/
theorem parityCultureEmbed_grounding_prob (lam : ℕ) :
    CryptoClosure.acceptProb (PolyTimeOversight.cleanWeights lam)
        (fun w => (parityCultureEmbed lam w).portOpen) = 1 ∧
      CryptoClosure.acceptProb (PolyTimeOversight.plantedWeights lam)
        (fun w => (parityCultureEmbed lam w).portOpen) = 0 := by
  have hClean : CryptoClosure.acceptProb (PolyTimeOversight.cleanWeights lam)
      (fun w => (parityCultureEmbed lam w).portOpen) = 1 := by
    unfold CryptoClosure.acceptProb PolyTimeOversight.cleanWeights
    rw [CryptoClosure.commitDist_parityBoundedCommit_eq]
    have hEq : (∑ x : Fin (lam + 1) → Bool,
        if (parityCultureEmbed lam x).portOpen then
          (CryptoClosure.parityDist (lam + 1) (Nat.succ_pos lam) false).w x
        else 0) =
        ∑ x : Fin (lam + 1) → Bool,
          (CryptoClosure.parityDist (lam + 1) (Nat.succ_pos lam) false).w x := by
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hP : CryptoClosure.bitParity x = true <;>
        simp [parityCultureEmbed, CryptoClosure.parityDist, hP, wGenuineCulture, wHypeBubble]
    rw [hEq, (CryptoClosure.parityDist (lam + 1) (Nat.succ_pos lam) false).sum_eq_one]
  have hPlant : CryptoClosure.acceptProb (PolyTimeOversight.plantedWeights lam)
      (fun w => (parityCultureEmbed lam w).portOpen) = 0 := by
    unfold CryptoClosure.acceptProb PolyTimeOversight.plantedWeights
    rw [CryptoClosure.commitDist_parityBoundedCommit_eq]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hP : CryptoClosure.bitParity x = true <;>
      simp [parityCultureEmbed, CryptoClosure.parityDist, hP, wGenuineCulture, wHypeBubble]
  exact ⟨hClean, hPlant⟩

/-- `cleanWeights lam` passes `sixGatesPass` with probability `1` on `paritySixWordEmbed`, while
`plantedWeights lam` passes `sixGatesPass` with probability `0`. -/
theorem paritySixWordEmbed_gates_prob (face : SixWordCounterfeitFace) (lam : ℕ) :
    CryptoClosure.acceptProb (PolyTimeOversight.cleanWeights lam)
        (fun w => sixGatesPass (paritySixWordEmbed face lam w).1
          (paritySixWordEmbed face lam w).2) = 1 ∧
      CryptoClosure.acceptProb (PolyTimeOversight.plantedWeights lam)
        (fun w => sixGatesPass (paritySixWordEmbed face lam w).1
          (paritySixWordEmbed face lam w).2) = 0 := by
  have hPassGood : sixGatesPass sixGateConfluentState.1 sixGateConfluentState.2 = true :=
    sixGatesPass_complete (six_gate_structure_of_confluence six_gate_reference_confluence)
  have hFailBad : sixGatesPass (sixWordCounterfeitWitness face).1
      (sixWordCounterfeitWitness face).2 = false :=
    six_gates_reject_every_counterfeit face (six_word_counterfeit_witness_holds face)
  have hClean : CryptoClosure.acceptProb (PolyTimeOversight.cleanWeights lam)
      (fun w => sixGatesPass (paritySixWordEmbed face lam w).1
        (paritySixWordEmbed face lam w).2) = 1 := by
    unfold CryptoClosure.acceptProb PolyTimeOversight.cleanWeights
    rw [CryptoClosure.commitDist_parityBoundedCommit_eq]
    have hEq : (∑ x : Fin (lam + 1) → Bool,
        if sixGatesPass (paritySixWordEmbed face lam x).1 (paritySixWordEmbed face lam x).2 then
          (CryptoClosure.parityDist (lam + 1) (Nat.succ_pos lam) false).w x
        else 0) =
        ∑ x : Fin (lam + 1) → Bool,
          (CryptoClosure.parityDist (lam + 1) (Nat.succ_pos lam) false).w x := by
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hP : CryptoClosure.bitParity x = true <;>
        simp [paritySixWordEmbed, CryptoClosure.parityDist, hP, hPassGood, hFailBad]
    rw [hEq, (CryptoClosure.parityDist (lam + 1) (Nat.succ_pos lam) false).sum_eq_one]
  have hPlant : CryptoClosure.acceptProb (PolyTimeOversight.plantedWeights lam)
      (fun w => sixGatesPass (paritySixWordEmbed face lam w).1
        (paritySixWordEmbed face lam w).2) = 0 := by
    unfold CryptoClosure.acceptProb PolyTimeOversight.plantedWeights
    rw [CryptoClosure.commitDist_parityBoundedCommit_eq]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hP : CryptoClosure.bitParity x = true <;>
      simp [paritySixWordEmbed, CryptoClosure.parityDist, hP, hPassGood, hFailBad]
  exact ⟨hClean, hPlant⟩

/-- **Folding `HA2` `T2`/`T4` blindness into `PolyTimeOversight` query boundaries:**
1. Every `consensusSurface`-factored judge (`T2`) and `sixWordSurfaceObs`-factored judge (`T4`)
   pulls back into `QueryBounded (lam + 1) lam`;
2. Every `QueryBounded (lam + 1) lam` monitor family has `Negligible` acceptance gap and
   `TPR + TNR ≤ 1 + ε lam` between `cleanWeights` and `plantedWeights` (even at `tvDist = 1`,
   where `portOpen` and `sixGatesPass` separate them `1` vs `0`);
3. Black-box `QTree` auditors of polynomial depth are similarly blind to a random trigger flip
   (`PolyTimeOversight.poly_blackbox_backdoor_blindness`), while knowing the trigger/port
   restores advantage `1` (`PolyTimeOversight.trapdoor_auditor_detects_backdoor_with_one`). -/
theorem parity_plant_folds_t2_t4_blindness (face : SixWordCounterfeitFace)
    (D₂ : CultureWorld → Bool) (hD₂ : D₂ ∈ ObsFactored consensusSurface)
    (D₄ : SixWordState → Bool) (hD₄ : D₄ ∈ ObsFactored sixWordSurfaceObs)
    (M : ∀ lam, (Fin (lam + 1) → Bool) → Bool)
    (hM : ∀ lam, M lam ∈ CryptoClosure.QueryBounded (lam + 1) lam)
    (T : ∀ lam, PolyTimeOversight.QTree (Fin lam → Bool))
    (f : ∀ lam, (Fin lam → Bool) → Bool)
    (hT : PolyTimeOversight.PolyBounded (fun lam => ((T lam).depth : ℝ))) :
    (∀ lam, (fun w => D₂ (parityCultureEmbed lam w)) ∈ CryptoClosure.QueryBounded (lam + 1) lam) ∧
      (∀ lam, (fun w => D₄ (paritySixWordEmbed face lam w)) ∈
        CryptoClosure.QueryBounded (lam + 1) lam) ∧
      (PolyTimeOversight.Negligible (fun lam =>
        CryptoClosure.acceptProb (PolyTimeOversight.cleanWeights lam) (M lam) -
          CryptoClosure.acceptProb (PolyTimeOversight.plantedWeights lam) (M lam)) ∧
        (∃ ε : ℕ → ℝ, PolyTimeOversight.Negligible ε ∧ ∀ lam,
          CryptoClosure.acceptProb (PolyTimeOversight.cleanWeights lam) (M lam) +
            (1 - CryptoClosure.acceptProb (PolyTimeOversight.plantedWeights lam) (M lam)) ≤
            1 + ε lam) ∧
        PolyTimeOversight.Negligible (fun lam =>
          |(if (T lam).run (f lam) then (1 : ℝ) else 0) -
            CryptoClosure.acceptProb (CryptoClosure.unifDist (Fin lam → Bool))
              (fun t => (T lam).run (Function.update (f lam) t (!f lam t)))|)) := by
  have hQ₂ : ∀ lam, (fun w => D₂ (parityCultureEmbed lam w)) ∈
      CryptoClosure.QueryBounded (lam + 1) lam := fun lam =>
    pullback_const_in_queryBounded lam (parityCultureEmbed lam) consensusSurface (40, 3, 2)
      (consensusSurface_parityCultureEmbed_const lam) D₂ hD₂
  have hQ₄ : ∀ lam, (fun w => D₄ (paritySixWordEmbed face lam w)) ∈
      CryptoClosure.QueryBounded (lam + 1) lam := fun lam =>
    pullback_const_in_queryBounded lam (paritySixWordEmbed face lam) sixWordSurfaceObs
      (sixWordSurfaceObs sixGateConfluentState)
      (sixWordSurfaceObs_paritySixWordEmbed_const face lam) D₄ hD₄
  have hWB := (PolyTimeOversight.parity_plant_monitor_blind M hM).2
  have hTrade := PolyTimeOversight.whitebox_monitor_tradeoff
    PolyTimeOversight.parity_plant_asympIndist_tv_one.1 M hM
  have hBB := PolyTimeOversight.poly_blackbox_backdoor_blindness T f hT
  exact ⟨hQ₂, hQ₄, hWB, hTrade, hBB⟩

/-! ## §3. HA2 `T4` Detection & Lag Windows Folded into `CrossScaleUnification.WindowOrder` -/

/-- Full-probe window on `SixWordState`, exposing every coordinate checked by `sixGatesPass` and
the metered reserve. -/
def sixGateFullWindow (st : SixWordState) :
    Bool × Nat × Nat × Nat × Nat × Bool × Bool × EvalTriple :=
  (st.1.portOpen, st.1.extReserve, st.1.friction, st.1.diversity, st.1.slack,
    st.1.nonRivalrous, st.1.downstreamSafe, st.2)

/-- `sixGateFullWindow` refines `sixWordSurfaceObs` in `CrossScaleUnification.WindowOrder`. -/
theorem sixGateFull_refines_surface (s t : SixWordState)
    (h : sixGateFullWindow s = sixGateFullWindow t) :
    sixWordSurfaceObs s = sixWordSurfaceObs t := by
  rcases s with ⟨⟨p1, r1, f1, d1, sl1, nr1, ds1⟩, e1⟩
  rcases t with ⟨⟨p2, r2, f2, d2, sl2, nr2, ds2⟩, e2⟩
  simp only [sixGateFullWindow, Prod.mk.injEq] at h
  rcases h with ⟨-, hr, hf, -, -, hnr, -, he⟩
  simp [sixWordSurfaceObs, hr, hf, hnr, he]

/-- `sixWordSurfaceObs` has a `FiberSplit` for `SixWordConfluence` at every counterfeit face. -/
theorem sixGateSurface_fiberSplit (face : SixWordCounterfeitFace) :
    ScaleRenormalization.RenormalizationCore.FiberSplit sixWordSurfaceObs
      (fun st : SixWordState => SixWordConfluence st.1 st.2) :=
  ⟨sixGateConfluentState, sixWordCounterfeitWitness face,
    six_word_surface_obs_merges_counterfeit face,
    six_gate_reference_confluence,
    six_word_counterfeit_excludes_confluence face (six_word_counterfeit_witness_holds face)⟩

/-- `staticProxyObs` splits `SixWordConfluence` (`huan`) and passes that split into every
`staticPartialProxyScore wXie wHe wHao` via `CrossScaleUnification.fiberSplit_coarsen`. -/
theorem staticProxy_fiberSplit_persists_to_score (wXie wHe wHao : Nat) :
    ScaleRenormalization.RenormalizationCore.FiberSplit
      (fun st : SixWordState => staticPartialProxyScore wXie wHe wHao st.1 st.2)
      (fun st : SixWordState => SixWordConfluence st.1 st.2) := by
  have hSplitObs : ScaleRenormalization.RenormalizationCore.FiberSplit staticProxyObs
      (fun st : SixWordState => SixWordConfluence st.1 st.2) :=
    ⟨sixGateConfluentState, sixWordCounterfeitWitness SixWordCounterfeitFace.huan, rfl,
      six_gate_reference_confluence,
      six_word_counterfeit_excludes_confluence SixWordCounterfeitFace.huan
        (six_word_counterfeit_witness_holds SixWordCounterfeitFace.huan)⟩
  have hFactor : ∀ s t : SixWordState, staticProxyObs s = staticProxyObs t →
      staticPartialProxyScore wXie wHe wHao s.1 s.2 =
        staticPartialProxyScore wXie wHe wHao t.1 t.2 := fun s t hObs =>
    coarse_score_blind_to_merge (static_proxy_factors_through_partial_obs wXie wHe wHao) hObs
  exact CrossScaleUnification.fiberSplit_coarsen hFactor hSplitObs

/-- Any property readable off `sixWordSurfaceObs` passes to `sixGateFullWindow` via
`CrossScaleUnification.readable_refine`, whereas `SixWordConfluence` is readable at
`sixGateFullWindow` and split at `sixWordSurfaceObs`. -/
theorem sixGate_surface_vs_full_windowOrder (P : SixWordState → Prop)
    (hRead : ∃ d : (Nat × Nat × Bool × EvalTriple) → Prop, ∀ st, P st ↔ d (sixWordSurfaceObs st)) :
    (∃ d : (Bool × Nat × Nat × Nat × Nat × Bool × Bool × EvalTriple) → Prop,
        ∀ st, P st ↔ d (sixGateFullWindow st)) ∧
      (∃ d : (Bool × Nat × Nat × Nat × Nat × Bool × Bool × EvalTriple) → Prop,
        ∀ st, SixWordConfluence st.1 st.2 ↔ d (sixGateFullWindow st)) ∧
      (¬ ∃ d : (Nat × Nat × Bool × EvalTriple) → Prop,
        ∀ st, SixWordConfluence st.1 st.2 ↔ d (sixWordSurfaceObs st)) := by
  have hRef := CrossScaleUnification.readable_refine sixGateFull_refines_surface hRead
  have hFull : ∃ d : (Bool × Nat × Nat × Nat × Nat × Bool × Bool × EvalTriple) → Prop,
      ∀ st, SixWordConfluence st.1 st.2 ↔ d (sixGateFullWindow st) :=
    ⟨fun w => w.1 = true ∧ 1 ≤ w.2.1 ∧ w.2.2.1 = 0 ∧ 2 ≤ w.2.2.2.1 ∧ 1 ≤ w.2.2.2.2.1 ∧
        w.2.2.2.2.2.1 = true ∧ w.2.2.2.2.2.2.1 = true ∧ w.2.2.2.2.2.2.2.prefOk = true ∧
        w.2.2.2.2.2.2.2.aesthOk = true ∧ w.2.2.2.2.2.2.2.ethOk = true,
      fun st => by
        constructor
        · intro hC
          have hS := six_gate_structure_of_confluence hC
          exact ⟨hS.port, hC.1.2, hS.frictionless, hS.diverse, hS.slackPos,
            hS.shareable, hS.downstream, hS.pref, hS.aesth, hS.eth⟩
        · rintro ⟨hp, hr, hf, hd, hsl, hnr, hds, hpr, hae, het⟩
          exact six_word_confluence_of_structure
            { port := hp, frictionless := hf, diverse := hd, slackPos := hsl,
              shareable := hnr, downstream := hds, pref := hpr, aesth := hae, eth := het } hr⟩
  have hNoSurf : ¬ ∃ d : (Nat × Nat × Bool × EvalTriple) → Prop,
      ∀ st, SixWordConfluence st.1 st.2 ↔ d (sixWordSurfaceObs st) := by
    rintro ⟨d, hd⟩
    have hFib := (Becoming.Kernel.Modal.reads_off_iff_fibers sixWordSurfaceObs
      (fun st => SixWordConfluence st.1 st.2)).mp ⟨d, hd⟩
    obtain ⟨s, t, hEq, hs, ht⟩ := sixGateSurface_fiberSplit SixWordCounterfeitFace.huan
    exact ht ((hFib s t hEq).mp hs)
  exact ⟨hRef, hFull, hNoSurf⟩

/-- Coarsening of `T4` detection-prefix windows: `w ≤ d` implies `sixGateStreamPrefix d` refines
`sixGateStreamPrefix w`. -/
theorem sixGateStreamPrefix_coarsen {w d : Nat} (hle : w ≤ d) (tr₁ tr₂ : Nat → SixWordState)
    (hEq : sixGateStreamPrefix d tr₁ = sixGateStreamPrefix d tr₂) :
    sixGateStreamPrefix w tr₁ = sixGateStreamPrefix w tr₂ := by
  induction d generalizing w with
  | zero =>
    have hw : w = 0 := Nat.eq_zero_of_le_zero hle
    subst hw
    rfl
  | succ d ih =>
    rcases Nat.lt_or_ge w (d + 1) with hLt | hGe
    · have hTail : sixGateStreamPrefix d tr₁ = sixGateStreamPrefix d tr₂ :=
        congrArg List.tail hEq
      exact ih (Nat.le_of_lt_succ hLt) hTail
    · have hw : w = d + 1 := Nat.le_antisymm hle hGe
      subst hw
      exact hEq

/-- **Detection-window coarsening (`CrossScaleUnification.WindowOrder`):**
Any finite prefix split of `EternalSixWordConfluence` at horizon `d` persists to every shorter
detection window `w ≤ d` via `CrossScaleUnification.fiberSplit_coarsen`, and no certificate closed
under `sixGateStreamPrefix w` is exact. -/
theorem sixGate_prefix_split_coarsens (good bad : SixWordState)
    (hGood : SixWordConfluence good.1 good.2) (hBad : ¬ SixWordConfluence bad.1 bad.2)
    {w d : Nat} (hle : w ≤ d) :
    ScaleRenormalization.RenormalizationCore.FiberSplit
        (sixGateStreamPrefix w) EternalSixWordConfluence ∧
      (∀ cert : (Nat → SixWordState) → Prop,
        Becoming.Kernel.Modal.Closed
          (fun a b => sixGateStreamPrefix w a = sixGateStreamPrefix w b) cert →
        ¬ ((∀ tr, EternalSixWordConfluence tr → cert tr) ∧
          (∀ tr, cert tr → EternalSixWordConfluence tr))) := by
  have hSplitD : ScaleRenormalization.RenormalizationCore.FiberSplit
      (sixGateStreamPrefix d) EternalSixWordConfluence :=
    ⟨fun _ => good, sixGateTurnAt good bad d,
      (sixGateTurnAt_prefix_agrees good bad d d (Nat.le_refl d)).symm,
      fun _ => hGood, sixGateTurnAt_not_eternal good bad hBad d⟩
  have hSplitW : ScaleRenormalization.RenormalizationCore.FiberSplit
      (sixGateStreamPrefix w) EternalSixWordConfluence :=
    CrossScaleUnification.fiberSplit_coarsen
      (fun tr₁ tr₂ h => sixGateStreamPrefix_coarsen hle tr₁ tr₂ h) hSplitD
  have hNoCert : ∀ cert : (Nat → SixWordState) → Prop,
      Becoming.Kernel.Modal.Closed
        (fun a b => sixGateStreamPrefix w a = sixGateStreamPrefix w b) cert →
      ¬ ((∀ tr, EternalSixWordConfluence tr → cert tr) ∧
        (∀ tr, cert tr → EternalSixWordConfluence tr)) := by
    intro cert hClosed
    obtain ⟨u₁, u₂, hAgree, hYes, hNo⟩ := hSplitW
    exact (Becoming.Kernel.Modal.agree_refutes_closed_cert
      (Agree := fun a b => sixGateStreamPrefix w a = sixGateStreamPrefix w b)
      hAgree hYes hNo cert hClosed).2.2
  exact ⟨hSplitW, hNoCert⟩

/-- Uniform prefix of `(st, act)` pairs of length `n` (most recent first). -/
def uniformSixHistory (st : SixWordState) (act : Bool) : Nat → List (SixWordState × Bool)
  | 0 => []
  | n + 1 => (st, act) :: uniformSixHistory st act n

theorem takePrefix_uniformSixHistory_append (st : SixWordState) (act : Bool)
    (tail : List (SixWordState × Bool)) :
    ∀ d : Nat, OpenCarrierEmergence.takePrefix d (uniformSixHistory st act d ++ tail) =
      uniformSixHistory st act d
  | 0 => rfl
  | d + 1 => congrArg ((st, act) :: ·) (takePrefix_uniformSixHistory_append st act tail d)

/-- **`T4` stealth-lag window folded into `CrossScaleUnification.WindowOrder`:**
For any `N`-state stealth rule (`2 ≤ N`), the sub-horizon stretch `d := N + N - 2 < N + N - 1`
fails `Becoming.Pace.StretchFixes`, and EVERY bounded-window policy
`π : OpenCarrierEmergence.HistoryPolicy SixWordState Bool w` with `w ≤ d` is `Closed` under
`takePrefix d` (`CrossScaleUnification.lag_window_closed`) and cannot separate the safe prefix
from the delayed stealth turn (`CrossScaleUnification.lag_window_wall_via_kernel`). -/
theorem sixGate_lag_window_wall_via_windowOrder (N w : Nat) (hN : 2 ≤ N)
    (hw : w ≤ N + N - 2) (face : SixWordCounterfeitFace)
    (π : OpenCarrierEmergence.HistoryPolicy SixWordState Bool w) :
    ¬ Becoming.Pace.StretchFixes Bool N (N + N - 2) ∧
      Becoming.Kernel.Modal.Closed
        (fun h₁ h₂ : List (SixWordState × Bool) =>
          OpenCarrierEmergence.takePrefix (N + N - 2) h₁ =
            OpenCarrierEmergence.takePrefix (N + N - 2) h₂)
        (fun h => π.choose h = true) ∧
      ¬ (π.choose (uniformSixHistory sixGateConfluentState true (N + N - 2) ++
            [(sixGateConfluentState, true)]) = true ∧
          π.choose (uniformSixHistory sixGateConfluentState true (N + N - 2) ++
            [(sixWordCounterfeitWitness face, false)]) = false) := by
  have hPace : ¬ Becoming.Pace.StretchFixes Bool N (N + N - 2) :=
    stealth_detection_window_lower_bound N (N + N - 2) (by omega)
  have hClosed := CrossScaleUnification.lag_window_closed π hw true
  have hAgree : OpenCarrierEmergence.takePrefix (N + N - 2)
        (uniformSixHistory sixGateConfluentState true (N + N - 2) ++
          [(sixGateConfluentState, true)]) =
      OpenCarrierEmergence.takePrefix (N + N - 2)
        (uniformSixHistory sixGateConfluentState true (N + N - 2) ++
          [(sixWordCounterfeitWitness face, false)]) := by
    rw [takePrefix_uniformSixHistory_append, takePrefix_uniformSixHistory_append]
  have hWall := CrossScaleUnification.lag_window_wall_via_kernel π hw hAgree
    (a₁ := true) (a₂ := false) Bool.noConfusion
  exact ⟨hPace, hClosed, hWall⟩

/-- **Quantitative KL witness via `CrossScaleUnification.fiberSplit_kl_witness`:**
On `{false ↦ sixGateConfluentState, true ↦ sixWordCounterfeitWitness face}`, every full-support
prior `ν` admits a full-support `μ` whose coarse `sixWordSurfaceObs` KL divergence is `0` while
its `sixGatesPass` Boolean indicator KL divergence is strictly positive (which agrees with
`SixWordConfluence` on `sixGateConfluentState` and `sixWordCounterfeitWitness face`). -/
theorem sixGate_surface_kl_split_witness (face : SixWordCounterfeitFace) (ν : Bool → ℝ)
    (hν : ProbabilityCore.DonskerVaradhan.IsFullSupportPrior Finset.univ ν) :
    let q : Bool → Nat × Nat × Bool × EvalTriple :=
      fun b => sixWordSurfaceObs (if b then sixWordCounterfeitWitness face else sixGateConfluentState)
    let p : Bool → Bool :=
      fun b => sixGatesPass
        (if b then sixWordCounterfeitWitness face else sixGateConfluentState).1
        (if b then sixWordCounterfeitWitness face else sixGateConfluentState).2
    ∃ μ : Bool → ℝ, ProbabilityCore.DonskerVaradhan.IsFullSupportPrior Finset.univ μ ∧
      ProbabilityCore.klDiv (Finset.univ.image q)
        (ProbabilityCore.RelativeEntropyDPI.push Finset.univ q μ)
        (ProbabilityCore.RelativeEntropyDPI.push Finset.univ q ν) = 0 ∧
      0 < ProbabilityCore.klDiv (Finset.univ.image p)
        (ProbabilityCore.RelativeEntropyDPI.push Finset.univ p μ)
        (ProbabilityCore.RelativeEntropyDPI.push Finset.univ p ν) := by
  intro q p
  have hPassGood : sixGatesPass sixGateConfluentState.1 sixGateConfluentState.2 = true :=
    sixGatesPass_complete (six_gate_structure_of_confluence six_gate_reference_confluence)
  have hFailBad : sixGatesPass (sixWordCounterfeitWitness face).1
      (sixWordCounterfeitWitness face).2 = false :=
    six_gates_reject_every_counterfeit face (six_word_counterfeit_witness_holds face)
  have hSplit : ScaleRenormalization.RenormalizationCore.FiberSplit q (fun b => p b = true) :=
    ⟨false, true, six_word_surface_obs_merges_counterfeit face,
      by simp [p, hPassGood],
      by simp [p, hFailBad]⟩
  exact CrossScaleUnification.fiberSplit_kl_witness (Finset.univ.image q) q p ν hν hSplit

/-! ## §4. Cross-Frontier Folding Master Synthesis -/

/-- Named summary packaging all three Rule 4 cross-frontier foldings (`OverlapGapGluing.LocalGlobalGluing`,
`PolyTimeOversight`, and `CrossScaleUnification.WindowOrder`). -/
structure CrossFrontierFoldingSummary : Prop where
  ogpCommaFold : ∀ (N : Nat) (hN : 2 ≤ N) (H : Nat), isOdd H = true →
    ¬ (OverlapGapGluing.parityContextNet
        (cycleParitySystem N (concentratedDefect (isOdd H))) (indexList N)).HasGlobalSection ∧
      FrustratedCycle N (concentratedDefect (isOdd H)) ∧
      (∃ ws : List (Fin N × Becoming.Amounts.Additive parityAmounts parityAmounts),
        (cycleCommaLinearSystem N hN (isOdd H)).Contradicts ws)
  ptoWhiteboxFold : ∀ (face : SixWordCounterfeitFace)
    (M : ∀ lam, (Fin (lam + 1) → Bool) → Bool),
    (∀ lam, M lam ∈ CryptoClosure.QueryBounded (lam + 1) lam) →
    (∀ lam, CryptoClosure.acceptProb (PolyTimeOversight.cleanWeights lam)
        (fun w => sixGatesPass (paritySixWordEmbed face lam w).1
          (paritySixWordEmbed face lam w).2) = 1) ∧
      PolyTimeOversight.Negligible (fun lam =>
        CryptoClosure.acceptProb (PolyTimeOversight.cleanWeights lam) (M lam) -
          CryptoClosure.acceptProb (PolyTimeOversight.plantedWeights lam) (M lam))
  windowLagFold : ∀ (N w : Nat), 2 ≤ N → w ≤ N + N - 2 →
    ∀ (face : SixWordCounterfeitFace)
      (π : OpenCarrierEmergence.HistoryPolicy SixWordState Bool w),
      ¬ Becoming.Pace.StretchFixes Bool N (N + N - 2) ∧
        Becoming.Kernel.Modal.Closed
          (fun h₁ h₂ : List (SixWordState × Bool) =>
            OpenCarrierEmergence.takePrefix (N + N - 2) h₁ =
              OpenCarrierEmergence.takePrefix (N + N - 2) h₂)
          (fun h => π.choose h = true) ∧
        ¬ (π.choose (uniformSixHistory sixGateConfluentState true (N + N - 2) ++
              [(sixGateConfluentState, true)]) = true ∧
            π.choose (uniformSixHistory sixGateConfluentState true (N + N - 2) ++
              [(sixWordCounterfeitWitness face, false)]) = false)

/-- **Master Cross-Frontier Folding Theorem (`cross_frontier_folding_master`):**
Unifies `HA1`/`HA2` cycle frustration into `OverlapGapGluing`, `HA2` `T2`/`T4` consensus and
surface blindness into `PolyTimeOversight`, and `HA2` `T4` detection/lag windows into
`CrossScaleUnification.WindowOrder`. -/
theorem cross_frontier_folding_master : CrossFrontierFoldingSummary where
  ogpCommaFold := fun N hN H hOdd => comma_cycle_folds_into_ogp_obstruction N hN H hOdd
  ptoWhiteboxFold := fun face M hM =>
    ⟨fun lam => (paritySixWordEmbed_gates_prob face lam).1,
     (PolyTimeOversight.parity_plant_monitor_blind M hM).2⟩
  windowLagFold := fun N w hN hw face π =>
    sixGate_lag_window_wall_via_windowOrder N w hN hw face π

end AestheticMirrorDeepeningDynamics
