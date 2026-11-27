import Becoming.OpenEndedComposition
import Becoming.CoreHelpers

/-!
# Dynamic `Site`/`cap` Discovery Beyond `PulseSiteCapDiscovery` (`Becoming.DynamicSiteCapDiscovery`)

Promoted `L2` `0`-axiom Tier A core module advancing Frontier 2 (`R2`) strictly beyond
`Becoming.OpenEndedComposition`, `Becoming.PulseSiteCapDiscovery`, and `Becoming.SeamLoopSwitchoverBridge` across three open boundaries:

1. **Post-probe route rewiring & `LeaseEpoch` pre-commit confirmation:** Epoch/time-indexed
   `RouteAt Handle Site`, `LeaseWindow`, pre-commit `confirmLeaseReprobe`, positive recovery
   after pre-commit rewiring (`reprobe_refresh_recovers_after_precommit_rewire`), and universal
   TOCTOU impossibility outside the lease window (`rewire_outside_lease_defeats_any_precommit_verifier`).
2. **Hidden shared-cap / multi-resource bottleneck discovery:** `MultiResourceBank`, simultaneous
   subset-load probe `jointLoadProbe`, `DiscoveredCapSpec`, equivalence
   (`jointLoadProbe_true_iff_multiResourceAdmits`, `jointCapSpec_sound_and_complete`), positive
   3-way bottleneck discovery (`jointProbing_discovers_hidden_shared_cap`), and universal `≤ 2`-probe
   indistinguishability wall (`pairwise_only_probing_blind_to_shared_cap`).
3. **Unknown bounded `switchDraw ∈ [d_lo, d_hi]` bridge into `OpenEndedComposition.SwitchoverHandoffGate`:**
   `DrawInInterval`, `MinimaxSwitchoverCert`, uniform soundness (`minimax_discharges_switchover_gate_uniform`),
   exact characterization (`minimax_iff_uniform_switchover_gate`), end-to-end composition
   (`dynamicDiscovery_discharges_minimax_switchover_kernel`), and dual impossibility witnesses
   (`underestimated_d_hi_breaks_switchover_gate`, `omitted_shared_cap_breaks_switchover_reserve`).

Compiles from Lean's prelude alone (`PreludeOnly`, Lean `v4.30.0-rc2`, `0` authored axioms,
`0` unproved placeholders, `0` `MARKET_WORDS` in declaration names).

AI-written (Frontier 2 M4 prototype, 25–26 November 2026).
-/

namespace Becoming

namespace DynamicSiteCapDiscovery

open Generative OpenEndedComposition CoreHelpers

/-! ## Part 1: Post-probe route rewiring & `LeaseEpoch` pre-commit confirmation -/

/-- Time/epoch-indexed routing map from opaque callable handles to physical substrate sites. -/
abbrev RouteAt (Handle Site : Type) := Nat → Handle → Site

/-- Observable unit-step increment at site `s` when pulsing site `s₀`. -/
def unitStepCount {Site : Type} (eqS : Site → Site → Bool)
    (q : Site → Nat) (s₀ s : Site) : Nat :=
  cond (eqS s₀ s) (q s + 1) (q s)

/-- Reversible 1-unit pulse incidence test between handles `p` and `h` under routing `r`. -/
def probeSameSite {Handle Site : Type} (eqS : Site → Site → Bool)
    (r : Handle → Site) (q : Site → Nat) (p h : Handle) : Bool :=
  Nat.beq (unitStepCount eqS q (r p) (r h) - q (r h)) 1

/-- Exact probe-incidence characterization without site-ID oracle access. -/
theorem probeSameSite_true_iff {Handle Site : Type} {eqS : Site → Site → Bool}
    (eqS_iff : ∀ a b, eqS a b = true ↔ a = b)
    (r : Handle → Site) (q : Site → Nat) (p h : Handle) :
    probeSameSite eqS r q p h = true ↔ r p = r h := by
  unfold probeSameSite unitStepCount
  cases hs : eqS (r p) (r h) with
  | true =>
    have hEq : r p = r h := (eqS_iff (r p) (r h)).mp hs
    have hDiff : q (r h) + 1 - q (r h) = 1 := succ_sub_self (q (r h))
    refine ⟨fun _ => hEq, fun _ => ?_⟩
    show Nat.beq (q (r h) + 1 - q (r h)) 1 = true
    rw [hDiff]
    rfl
  | false =>
    have hSub : q (r h) - q (r h) = 0 := sub_eq_zero_of_le (Nat.le_refl _)
    refine ⟨fun hBeq => ?_, fun hEq => ?_⟩
    · have hBeq0 : Nat.beq (q (r h) - q (r h)) 1 = true := hBeq
      rw [hSub] at hBeq0
      exact Bool.noConfusion hBeq0
    · have hTrue : eqS (r p) (r h) = true := (eqS_iff (r p) (r h)).mpr hEq
      exact Bool.noConfusion (hs.symm.trans hTrue)

/-- Lease stability over `[t_a, t_b]` for catalog `handles`. -/
def LeaseWindow {Handle Site : Type} (routeSeq : RouteAt Handle Site)
    (handles : List Handle) (t_a t_b : Nat) : Prop :=
  ∀ t h, t_a ≤ t → t ≤ t_b → h ∈ handles → routeSeq t h = routeSeq t_a h

/-- Pre-commit confirmation probe at `t_reprobe` comparing current pairwise incidence
against initial discovery time `t_probe` across `assign` and retained protected `anchors`. -/
def confirmLeaseReprobe {Handle Site : Type} (eqS : Site → Site → Bool)
    (routeSeq : RouteAt Handle Site) (q : Site → Nat)
    (anchors assign : List Handle) (t_probe t_reprobe : Nat) : Bool :=
  assign.all (fun h₁ =>
    assign.all (fun h₂ =>
      CoreHelpers.boolEq
        (probeSameSite eqS (routeSeq t_reprobe) q h₁ h₂)
        (probeSameSite eqS (routeSeq t_probe) q h₁ h₂)) &&
    anchors.all (fun a =>
      CoreHelpers.boolEq
        (probeSameSite eqS (routeSeq t_reprobe) q h₁ a)
        (probeSameSite eqS (routeSeq t_probe) q h₁ a)))

/-- Induced load on physical site `s` from batch `assign` under routing `r`. -/
def handleLoadAt {Handle Site : Type} (eqS : Site → Site → Bool)
    (r : Handle → Site) (assign : List Handle) (s : Site) : Nat :=
  assign.foldr (fun h acc => cond (eqS (r h) s) (acc + 1) acc) 0

/-- Physical admissibility of handle batch `assign` against site capacities `avail`. -/
def BatchFitsSites {Handle Site : Type} (eqS : Site → Site → Bool)
    (r : Handle → Site) (assign : List Handle) (avail : Site → Nat) : Prop :=
  ∀ h, h ∈ assign → handleLoadAt eqS r assign (r h) ≤ avail (r h)

/-- Identical routing on `assign` induces identical site loads everywhere. -/
theorem handleLoadAt_congr_on_assign {Handle Site : Type} (eqS : Site → Site → Bool)
    {r₁ r₂ : Handle → Site} :
    ∀ {assign : List Handle}, (∀ h, h ∈ assign → r₁ h = r₂ h) →
      ∀ s, handleLoadAt eqS r₁ assign s = handleLoadAt eqS r₂ assign s
  | [], _, _ => rfl
  | a :: rest, hEq, s => by
    have ha : r₁ a = r₂ a := hEq a (.head rest)
    have hRest : ∀ s', handleLoadAt eqS r₁ rest s' = handleLoadAt eqS r₂ rest s' :=
      handleLoadAt_congr_on_assign eqS (fun h mh => hEq h (.tail a mh))
    show cond (eqS (r₁ a) s) (handleLoadAt eqS r₁ rest s + 1) (handleLoadAt eqS r₁ rest s) =
         cond (eqS (r₂ a) s) (handleLoadAt eqS r₂ rest s + 1) (handleLoadAt eqS r₂ rest s)
    rw [ha, hRest s]

/-- Identical routing on `assign` preserves `BatchFitsSites`. -/
theorem batchFitsSites_congr_on_assign {Handle Site : Type} (eqS : Site → Site → Bool)
    {r₁ r₂ : Handle → Site} {assign : List Handle} {avail : Site → Nat}
    (hEq : ∀ h, h ∈ assign → r₁ h = r₂ h) :
    BatchFitsSites eqS r₁ assign avail ↔ BatchFitsSites eqS r₂ assign avail := by
  refine ⟨fun hFits h mh => ?_, fun hFits h mh => ?_⟩
  · have hLoad := handleLoadAt_congr_on_assign eqS hEq (r₁ h)
    have hr := hEq h mh
    rw [← hr, ← hLoad]
    exact hFits h mh
  · have hLoad := handleLoadAt_congr_on_assign eqS hEq (r₂ h)
    have hr := hEq h mh
    rw [hr, hLoad]
    exact hFits h mh

/-- Within a valid commit lease `[t_reprobe, t_commit]`, any batch verified at `t_reprobe`
remains physically valid at commit time `t_commit`. -/
theorem leaseWindow_preserves_commit_load {Handle Site : Type} (eqS : Site → Site → Bool)
    (routeSeq : RouteAt Handle Site) (handles assign : List Handle)
    (avail : Site → Nat) (t_reprobe t_commit : Nat)
    (hWin : LeaseWindow routeSeq handles t_reprobe t_commit)
    (hLe : t_reprobe ≤ t_commit)
    (hSub : ∀ h, h ∈ assign → h ∈ handles)
    (hFits : BatchFitsSites eqS (routeSeq t_reprobe) assign avail) :
    BatchFitsSites eqS (routeSeq t_commit) assign avail := by
  have hEq : ∀ h, h ∈ assign → routeSeq t_commit h = routeSeq t_reprobe h :=
    fun h mh => hWin t_commit h hLe (Nat.le_refl t_commit) (hSub h mh)
  exact (batchFitsSites_congr_on_assign eqS hEq).mpr hFits

/-- Successful pre-commit lease confirmation certifies that pairwise and anchor incidence
at `t_reprobe` still matches initial discovery at `t_probe`; contrapositively, any alias drift
forces `confirmLeaseReprobe = false` before commit. -/
theorem confirmLeaseReprobe_catches_alias_drift {Handle Site : Type}
    {eqS : Site → Site → Bool} (eqS_iff : ∀ a b, eqS a b = true ↔ a = b)
    (routeSeq : RouteAt Handle Site) (q : Site → Nat)
    (anchors assign : List Handle) (t_probe t_reprobe : Nat)
    (hOk : confirmLeaseReprobe eqS routeSeq q anchors assign t_probe t_reprobe = true) :
    (∀ h₁ h₂, h₁ ∈ assign → h₂ ∈ assign →
      (routeSeq t_reprobe h₁ = routeSeq t_reprobe h₂ ↔
       routeSeq t_probe h₁ = routeSeq t_probe h₂)) ∧
    (∀ h₁ a, h₁ ∈ assign → a ∈ anchors →
      (routeSeq t_reprobe h₁ = routeSeq t_reprobe a ↔
       routeSeq t_probe h₁ = routeSeq t_probe a)) := by
  have hAll := ListTests.all_true_iff.mp hOk
  refine ⟨fun h₁ h₂ m₁ m₂ => ?_, fun h₁ a m₁ ma => ?_⟩
  · have hRow := ListTests.and_true_iff.mp (hAll h₁ m₁)
    have hPair := CoreHelpers.boolEq_true_iff _ _ |>.mp (ListTests.all_true_iff.mp hRow.1 h₂ m₂)
    refine ⟨fun hEq => ?_, fun hEq => ?_⟩
    · have hp : probeSameSite eqS (routeSeq t_reprobe) q h₁ h₂ = true :=
        (probeSameSite_true_iff eqS_iff _ q h₁ h₂).mpr hEq
      rw [hPair] at hp
      exact (probeSameSite_true_iff eqS_iff _ q h₁ h₂).mp hp
    · have hp : probeSameSite eqS (routeSeq t_probe) q h₁ h₂ = true :=
        (probeSameSite_true_iff eqS_iff _ q h₁ h₂).mpr hEq
      rw [← hPair] at hp
      exact (probeSameSite_true_iff eqS_iff _ q h₁ h₂).mp hp
  · have hRow := ListTests.and_true_iff.mp (hAll h₁ m₁)
    have hAnc := CoreHelpers.boolEq_true_iff _ _ |>.mp (ListTests.all_true_iff.mp hRow.2 a ma)
    refine ⟨fun hEq => ?_, fun hEq => ?_⟩
    · have hp : probeSameSite eqS (routeSeq t_reprobe) q h₁ a = true :=
        (probeSameSite_true_iff eqS_iff _ q h₁ a).mpr hEq
      rw [hAnc] at hp
      exact (probeSameSite_true_iff eqS_iff _ q h₁ a).mp hp
    · have hp : probeSameSite eqS (routeSeq t_probe) q h₁ a = true :=
        (probeSameSite_true_iff eqS_iff _ q h₁ a).mpr hEq
      rw [← hAnc] at hp
      exact (probeSameSite_true_iff eqS_iff _ q h₁ a).mp hp

/-- Concrete 3-site / 4-handle domain for Boundary 1 & Boundary 2 witnesses. -/
inductive DynSite : Type where
  | sA | sB | sC

inductive DynHandle : Type where
  | hA | hB_new | hAux | hSpare

def eqDynSite : DynSite → DynSite → Bool
  | .sA, .sA => true
  | .sA, .sB => false
  | .sA, .sC => false
  | .sB, .sA => false
  | .sB, .sB => true
  | .sB, .sC => false
  | .sC, .sA => false
  | .sC, .sB => false
  | .sC, .sC => true

theorem eqDynSite_iff : ∀ a b : DynSite, eqDynSite a b = true ↔ a = b
  | .sA, .sA => ⟨fun _ => rfl, fun _ => rfl⟩
  | .sB, .sB => ⟨fun _ => rfl, fun _ => rfl⟩
  | .sC, .sC => ⟨fun _ => rfl, fun _ => rfl⟩
  | .sA, .sB => ⟨fun h => Bool.noConfusion h, fun h => DynSite.noConfusion h⟩
  | .sA, .sC => ⟨fun h => Bool.noConfusion h, fun h => DynSite.noConfusion h⟩
  | .sB, .sA => ⟨fun h => Bool.noConfusion h, fun h => DynSite.noConfusion h⟩
  | .sB, .sC => ⟨fun h => Bool.noConfusion h, fun h => DynSite.noConfusion h⟩
  | .sC, .sA => ⟨fun h => Bool.noConfusion h, fun h => DynSite.noConfusion h⟩
  | .sC, .sB => ⟨fun h => Bool.noConfusion h, fun h => DynSite.noConfusion h⟩

/-- Evolving route: independent at `t = 0` (`t_probe`), rewires `hB_new` onto `sA` at `t = 1`
(`t_reprobe`), and holds lease `[1, 2]` through commit `t = 2`. -/
def driftThenLeaseRoute : RouteAt DynHandle DynSite
  | 0, .hA => .sA
  | 0, .hB_new => .sB
  | 0, .hAux => .sC
  | 0, .hSpare => .sB
  | _ + 1, .hA => .sA
  | _ + 1, .hB_new => .sA
  | _ + 1, .hAux => .sC
  | _ + 1, .hSpare => .sB

/-- **Positive Boundary 1 Witness:** Pre-commit `confirmLeaseReprobe` catches post-probe rewiring
on `[hA, hB_new]` at `t_reprobe = 1`; re-discovering routes admits `[hA, hAux]`, which stays
valid at `t_commit = 2` under `LeaseWindow [1, 2]`, while stale `[hA, hB_new]` would double-use `sA`. -/
theorem reprobe_refresh_recovers_after_precommit_rewire :
    confirmLeaseReprobe eqDynSite driftThenLeaseRoute (fun _ => 0) [.hA] [.hA, .hB_new] 0 1 = false ∧
    LeaseWindow driftThenLeaseRoute [.hA, .hB_new, .hAux, .hSpare] 1 2 ∧
    BatchFitsSites eqDynSite (driftThenLeaseRoute 2) [.hA, .hAux] (fun _ => 1) ∧
    handleLoadAt eqDynSite (driftThenLeaseRoute 2) [.hA, .hB_new] .sA = 2 := by
  have hCatch : confirmLeaseReprobe eqDynSite driftThenLeaseRoute (fun _ => 0) [.hA]
      [.hA, .hB_new] 0 1 = false := rfl
  have hWin : LeaseWindow driftThenLeaseRoute [.hA, .hB_new, .hAux, .hSpare] 1 2 := by
    intro t h ht1 _ _
    cases t with
    | zero => exact absurd ht1 (Nat.not_succ_le_zero 0)
    | succ k => cases h <;> rfl
  have hFits1 : BatchFitsSites eqDynSite (driftThenLeaseRoute 1) [.hA, .hAux] (fun _ => 1) := by
    intro h mh
    rcases ListTests.mem_cons_iff.mp mh with rfl | mh1
    · exact Nat.le_refl 1
    · rcases ListTests.mem_singleton_iff.mp mh1 with rfl
      exact Nat.le_refl 1
  have hFits2 := leaseWindow_preserves_commit_load eqDynSite driftThenLeaseRoute
    [.hA, .hB_new, .hAux, .hSpare] [.hA, .hAux] (fun _ => 1) 1 2 hWin (Nat.le_succ 1)
    (fun h mh => by
      rcases ListTests.mem_cons_iff.mp mh with rfl | mh1
      · exact .head _
      · rcases ListTests.mem_singleton_iff.mp mh1 with rfl
        exact .tail _ (.tail _ (.head _)))
    hFits1
  exact ⟨hCatch, hWin, hFits2, rfl⟩

/-- Stable reference route sequence for TOCTOU outside-lease witness. -/
def stableRouteSeq : RouteAt DynHandle DynSite
  | _, .hA => .sA
  | _, .hB_new => .sB
  | _, .hAux => .sC
  | _, .hSpare => .sB

/-- Adversarial route sequence identical to `stableRouteSeq` for `t ≤ 1` (all pre-commit probes),
then rewiring `.hB_new` onto `.sA` at `t = 2` outside the lease window. -/
def escapedRewireSeq : RouteAt DynHandle DynSite
  | 0, h => stableRouteSeq 0 h
  | 1, h => stableRouteSeq 1 h
  | _ + 2, .hA => .sA
  | _ + 2, .hB_new => .sA
  | _ + 2, .hAux => .sC
  | _ + 2, .hSpare => .sB

/-- **Negative Boundary 1 Wall (Universal TOCTOU Outside-Lease Impossibility):**
Every verifier `V` reading only `t ≤ 1` cannot distinguish `stableRouteSeq` from `escapedRewireSeq`;
if `V` admits the valid batch `[hA, hB_new]` on `stableRouteSeq`, it necessarily admits it on
`escapedRewireSeq`, causing double-use (`2 > 1`) at commit time `t = 2`. -/
theorem rewire_outside_lease_defeats_any_precommit_verifier
    (V : RouteAt DynHandle DynSite → Bool)
    (hPre : ∀ r₁ r₂, (∀ t h, t ≤ 1 → r₁ t h = r₂ t h) → V r₁ = V r₂) :
    V stableRouteSeq = V escapedRewireSeq ∧
    BatchFitsSites eqDynSite (stableRouteSeq 2) [.hA, .hB_new] (fun _ => 1) ∧
    1 < handleLoadAt eqDynSite (escapedRewireSeq 2) [.hA, .hB_new] .sA ∧
    ¬ BatchFitsSites eqDynSite (escapedRewireSeq 2) [.hA, .hB_new] (fun _ => 1) := by
  have hSame : V stableRouteSeq = V escapedRewireSeq := by
    apply hPre
    intro t h ht
    cases t with
    | zero => rfl
    | succ k =>
      cases k with
      | zero => rfl
      | succ m => exact absurd (Nat.le_of_succ_le_succ ht) (Nat.not_succ_le_zero m)
  have hStable : BatchFitsSites eqDynSite (stableRouteSeq 2) [.hA, .hB_new] (fun _ => 1) := by
    intro h mh
    rcases ListTests.mem_cons_iff.mp mh with rfl | mh1
    · exact Nat.le_refl 1
    · rcases ListTests.mem_singleton_iff.mp mh1 with rfl
      exact Nat.le_refl 1
  have hNotFit : ¬ BatchFitsSites eqDynSite (escapedRewireSeq 2) [.hA, .hB_new] (fun _ => 1) := by
    intro hFit
    have h2 : (2 : Nat) ≤ 1 := hFit .hA (.head _)
    exact absurd h2 (by decide)
  exact ⟨hSame, hStable, by decide, hNotFit⟩

/-! ## Part 2: Hidden shared-cap / multi-resource bottleneck discovery -/

/-- Physical multi-resource substrate: per-site caps plus hidden shared bottleneck pools. -/
structure MultiResourceBank (Site Pool : Type) where
  siteCap : Site → Nat
  poolList : List Pool
  poolSites : Pool → List Site
  poolCap : Pool → Nat

/-- Total load summed across a list of sites. -/
def sumSitesLoad {Site : Type} (sites : List Site) (load : Site → Nat) : Nat :=
  sites.foldr (fun s acc => load s + acc) 0

/-- Physical admissibility of a site-load vector against all per-site and shared pool caps. -/
def MultiResourceAdmits {Site Pool : Type} (bank : MultiResourceBank Site Pool)
    (load : Site → Nat) : Prop :=
  (∀ s, load s ≤ bank.siteCap s) ∧
  (∀ p, p ∈ bank.poolList → sumSitesLoad (bank.poolSites p) load ≤ bank.poolCap p)

/-- Simultaneous-load physical probe on a candidate handle multiset `probeHandles` under routing `r`. -/
def jointLoadProbe {Handle Site Pool : Type} (eqS : Site → Site → Bool)
    (bank : MultiResourceBank Site Pool) (r : Handle → Site)
    (probeHandles : List Handle) : Bool :=
  probeHandles.all (fun h =>
    Nat.ble (handleLoadAt eqS r probeHandles (r h)) (bank.siteCap (r h))) &&
  bank.poolList.all (fun p =>
    Nat.ble (sumSitesLoad (bank.poolSites p) (handleLoadAt eqS r probeHandles)) (bank.poolCap p))

/-- Discovered constraint table: site caps plus discovered `(subset, cap)` bottlenecks. -/
structure DiscoveredCapSpec (Site : Type) where
  discSiteCap : Site → Nat
  sharedCaps : List (List Site × Nat)

/-- Admissibility under the discovered constraint specification. -/
def DiscoveredCapSafe {Site : Type} (spec : DiscoveredCapSpec Site) (load : Site → Nat) : Prop :=
  (∀ s, load s ≤ spec.discSiteCap s) ∧
  (∀ sc, sc ∈ spec.sharedCaps → sumSitesLoad sc.1 load ≤ sc.2)

theorem handleLoadAt_eq_zero_of_all_false {Handle Site : Type} (eqS : Site → Site → Bool)
    (r : Handle → Site) (s : Site) :
    ∀ {assign : List Handle}, (∀ h, h ∈ assign → eqS (r h) s = false) →
      handleLoadAt eqS r assign s = 0
  | [], _ => rfl
  | a :: rest, hNone => by
    have ha : eqS (r a) s = false := hNone a (.head rest)
    have hRest : handleLoadAt eqS r rest s = 0 :=
      handleLoadAt_eq_zero_of_all_false eqS r s (fun h mh => hNone h (.tail a mh))
    show cond (eqS (r a) s) (handleLoadAt eqS r rest s + 1) (handleLoadAt eqS r rest s) = 0
    rw [ha, hRest]
    rfl

/-- Decidable simultaneous-load probe `jointLoadProbe` returns `true` on `probeHandles`
iff the physical multi-resource bank admits the induced site load. -/
theorem jointLoadProbe_true_iff_multiResourceAdmits {Handle Site Pool : Type}
    {eqS : Site → Site → Bool} (eqS_iff : ∀ a b, eqS a b = true ↔ a = b)
    (bank : MultiResourceBank Site Pool) (r : Handle → Site) (probeHandles : List Handle) :
    jointLoadProbe eqS bank r probeHandles = true ↔
      MultiResourceAdmits bank (handleLoadAt eqS r probeHandles) := by
  unfold jointLoadProbe MultiResourceAdmits
  refine ⟨fun hTrue => ?_, fun ⟨hSite, hPool⟩ => ?_⟩
  · have hAnd := ListTests.and_true_iff.mp hTrue
    have hSitesBool := ListTests.all_true_iff.mp hAnd.1
    have hPoolsBool := ListTests.all_true_iff.mp hAnd.2
    refine ⟨fun s => ?_, fun p mp => ?_⟩
    · cases hAny : probeHandles.any (fun h => eqS (r h) s) with
      | true =>
        obtain ⟨h, mh, hEqB⟩ := ListTests.any_true_iff.mp hAny
        have hEq : r h = s := (eqS_iff (r h) s).mp hEqB
        have hBle := (CoreHelpers.natBle_true_iff _ _).mp (hSitesBool h mh)
        rw [← hEq]
        exact hBle
      | false =>
        have hAllFalse : ∀ h, h ∈ probeHandles → eqS (r h) s = false := by
          intro h mh
          cases hb : eqS (r h) s with
          | false => rfl
          | true =>
            have hT : probeHandles.any (fun x => eqS (r x) s) = true :=
              ListTests.any_true_iff.mpr ⟨h, mh, hb⟩
            exact Bool.noConfusion (hAny.symm.trans hT)
        rw [handleLoadAt_eq_zero_of_all_false eqS r s hAllFalse]
        exact Nat.zero_le _
    · exact (CoreHelpers.natBle_true_iff _ _).mp (hPoolsBool p mp)
  · refine ListTests.and_true_iff.mpr ⟨?_, ?_⟩
    · exact ListTests.all_true_iff.mpr fun h _ =>
        (CoreHelpers.natBle_true_iff _ _).mpr (hSite (r h))
    · exact ListTests.all_true_iff.mpr fun p mp =>
        (CoreHelpers.natBle_true_iff _ _).mpr (hPool p mp)

/-- Soundness and completeness of a discovered `(siteCap, sharedCaps)` spec covering `bank`. -/
theorem jointCapSpec_sound_and_complete {Site Pool : Type}
    (bank : MultiResourceBank Site Pool) (spec : DiscoveredCapSpec Site)
    (hSite : ∀ s, spec.discSiteCap s = bank.siteCap s)
    (hPoolCov : ∀ p, p ∈ bank.poolList → (bank.poolSites p, bank.poolCap p) ∈ spec.sharedCaps)
    (hPoolSound : ∀ sc, sc ∈ spec.sharedCaps →
      ∃ p, p ∈ bank.poolList ∧ sc = (bank.poolSites p, bank.poolCap p))
    (load : Site → Nat) :
    DiscoveredCapSafe spec load ↔ MultiResourceAdmits bank load := by
  refine ⟨fun ⟨hS, hP⟩ => ⟨fun s => ?_, fun p mp => ?_⟩,
          fun ⟨hS, hP⟩ => ⟨fun s => ?_, fun sc msc => ?_⟩⟩
  · rw [← hSite s]; exact hS s
  · exact hP (bank.poolSites p, bank.poolCap p) (hPoolCov p mp)
  · rw [hSite s]; exact hS s
  · obtain ⟨p, mp, hEq⟩ := hPoolSound sc msc
    rw [hEq]
    exact hP p mp

def routeStatic3 : DynHandle → DynSite
  | .hA => .sA
  | .hB_new => .sB
  | .hAux => .sC
  | .hSpare => .sB

def bankIndep : MultiResourceBank DynSite Unit where
  siteCap _ := 1
  poolList := []
  poolSites _ := [.sA, .sB, .sC]
  poolCap _ := 2

def bankShared : MultiResourceBank DynSite Unit where
  siteCap _ := 1
  poolList := [()]
  poolSites _ := [.sA, .sB, .sC]
  poolCap _ := 2

def specShared : DiscoveredCapSpec DynSite where
  discSiteCap _ := 1
  sharedCaps := [([.sA, .sB, .sC], 2)]

/-- **Positive Boundary 2 Witness:** All singleton and pairwise probes pass on `bankShared`,
while the simultaneous 3-handle probe returns `false`, recovering the hidden 3-way cap `2`
so `DiscoveredCapSafe specShared` admits `[hA, hB_new]` and blocks `[hA, hB_new, hAux]`. -/
theorem jointProbing_discovers_hidden_shared_cap :
    jointLoadProbe eqDynSite bankShared routeStatic3 [.hA] = true ∧
    jointLoadProbe eqDynSite bankShared routeStatic3 [.hB_new] = true ∧
    jointLoadProbe eqDynSite bankShared routeStatic3 [.hAux] = true ∧
    jointLoadProbe eqDynSite bankShared routeStatic3 [.hA, .hB_new] = true ∧
    jointLoadProbe eqDynSite bankShared routeStatic3 [.hA, .hAux] = true ∧
    jointLoadProbe eqDynSite bankShared routeStatic3 [.hB_new, .hAux] = true ∧
    jointLoadProbe eqDynSite bankShared routeStatic3 [.hA, .hB_new, .hAux] = false ∧
    DiscoveredCapSafe specShared (handleLoadAt eqDynSite routeStatic3 [.hA, .hB_new]) ∧
    ¬ DiscoveredCapSafe specShared (handleLoadAt eqDynSite routeStatic3 [.hA, .hB_new, .hAux]) := by
  have hPairSafe : DiscoveredCapSafe specShared
      (handleLoadAt eqDynSite routeStatic3 [.hA, .hB_new]) := by
    refine ⟨fun s => ?_, fun sc msc => ?_⟩
    · cases s <;> decide
    · rcases ListTests.mem_singleton_iff.mp msc with rfl
      decide
  have hTripleUnsafe : ¬ DiscoveredCapSafe specShared
      (handleLoadAt eqDynSite routeStatic3 [.hA, .hB_new, .hAux]) := by
    intro hSafe
    have hPool : (3 : Nat) ≤ 2 := hSafe.2 ([.sA, .sB, .sC], 2) (.head _)
    exact absurd hPool (by decide)
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hPairSafe, hTripleUnsafe⟩

theorem sumSitesLoad_abc_eq_length :
    ∀ hs : List DynHandle,
      sumSitesLoad [.sA, .sB, .sC] (handleLoadAt eqDynSite routeStatic3 hs) = hs.length
  | [] => rfl
  | h :: rest => by
    have ih := sumSitesLoad_abc_eq_length rest
    let L := handleLoadAt eqDynSite routeStatic3 rest
    cases h with
    | hA =>
      show (L .sA + 1) + (L .sB + (L .sC + 0)) = rest.length + 1
      rw [Nat.add_right_comm (L .sA) 1 (L .sB + (L .sC + 0))]
      exact congrArg (· + 1) ih
    | hB_new =>
      show L .sA + ((L .sB + 1) + (L .sC + 0)) = rest.length + 1
      rw [Nat.add_right_comm (L .sB) 1 (L .sC + 0), ← Nat.add_assoc (L .sA) (L .sB + (L .sC + 0)) 1]
      exact congrArg (· + 1) ih
    | hAux =>
      show L .sA + (L .sB + (L .sC + 1)) = rest.length + 1
      rw [← Nat.add_assoc (L .sB) (L .sC) 1, ← Nat.add_assoc (L .sA) (L .sB + L .sC) 1]
      exact congrArg (· + 1) ih
    | hSpare =>
      show L .sA + ((L .sB + 1) + (L .sC + 0)) = rest.length + 1
      rw [Nat.add_right_comm (L .sB) 1 (L .sC + 0), ← Nat.add_assoc (L .sA) (L .sB + (L .sC + 0)) 1]
      exact congrArg (· + 1) ih

/-- **Negative Boundary 2 Wall (Universal Pairwise-Probe Blindness):**
On every handle list of length `≤ 2`, `jointLoadProbe` returns identical outcomes on `bankIndep`
and `bankShared`. Consequently, any classifier `C` observing only `≤ 2`-handle probes cannot
distinguish `bankIndep` (where `[hA, hB_new, hAux]` is admissible) from `bankShared` (where
it breaches the hidden shared cap `3 > 2`). -/
theorem pairwise_only_probing_blind_to_shared_cap
    (C : MultiResourceBank DynSite Unit → Bool)
    (hOnlyLe2 : ∀ b₁ b₂,
      (∀ hs : List DynHandle, hs.length ≤ 2 →
        jointLoadProbe eqDynSite b₁ routeStatic3 hs =
        jointLoadProbe eqDynSite b₂ routeStatic3 hs) → C b₁ = C b₂) :
    (∀ hs : List DynHandle, hs.length ≤ 2 →
      jointLoadProbe eqDynSite bankIndep routeStatic3 hs =
      jointLoadProbe eqDynSite bankShared routeStatic3 hs) ∧
    C bankIndep = C bankShared ∧
    MultiResourceAdmits bankIndep (handleLoadAt eqDynSite routeStatic3 [.hA, .hB_new, .hAux]) ∧
    ¬ MultiResourceAdmits bankShared (handleLoadAt eqDynSite routeStatic3 [.hA, .hB_new, .hAux]) := by
  have hAgree : ∀ hs : List DynHandle, hs.length ≤ 2 →
      jointLoadProbe eqDynSite bankIndep routeStatic3 hs =
      jointLoadProbe eqDynSite bankShared routeStatic3 hs := by
    intro hs hLen
    have hSum : sumSitesLoad [.sA, .sB, .sC] (handleLoadAt eqDynSite routeStatic3 hs) ≤ 2 := by
      rw [sumSitesLoad_abc_eq_length hs]
      exact hLen
    have hBle : Nat.ble (sumSitesLoad [.sA, .sB, .sC]
        (handleLoadAt eqDynSite routeStatic3 hs)) 2 = true :=
      (CoreHelpers.natBle_true_iff _ _).mpr hSum
    show (hs.all (fun h => Nat.ble (handleLoadAt eqDynSite routeStatic3 hs (routeStatic3 h)) 1) &&
          true) =
         (hs.all (fun h => Nat.ble (handleLoadAt eqDynSite routeStatic3 hs (routeStatic3 h)) 1) &&
          (Nat.ble (sumSitesLoad [.sA, .sB, .sC]
            (handleLoadAt eqDynSite routeStatic3 hs)) 2 && true))
    rw [hBle]
    rfl
  have hC : C bankIndep = C bankShared := hOnlyLe2 bankIndep bankShared hAgree
  have hAdmIndep : MultiResourceAdmits bankIndep
      (handleLoadAt eqDynSite routeStatic3 [.hA, .hB_new, .hAux]) := by
    refine ⟨fun s => ?_, fun _ mp => absurd mp ListTests.not_mem_nil⟩
    cases s <;> decide
  have hNotAdmShared : ¬ MultiResourceAdmits bankShared
      (handleLoadAt eqDynSite routeStatic3 [.hA, .hB_new, .hAux]) := by
    intro hAdm
    have hP : (3 : Nat) ≤ 2 := hAdm.2 () (.head _)
    exact absurd hP (by decide)
  exact ⟨hAgree, hC, hAdmIndep, hNotAdmShared⟩

/-! ## Part 3: Unknown bounded `switchDraw ∈ [d_lo, d_hi]` bridge to `SwitchoverHandoffGate` -/

/-- Unknown switchover draw lies within discovered interval `[d_lo, d_hi]` on transition `e → e'`. -/
def DrawInInterval {Epoch Site : Type}
    (d_lo d_hi switchDraw : Epoch → Epoch → Site → Nat) (e e' : Epoch) : Prop :=
  ∀ site, d_lo e e' site ≤ switchDraw e e' site ∧ switchDraw e e' site ≤ d_hi e e' site

/-- Conservative minimax handoff certificate using worst-case upper bound `d_hi`. -/
structure MinimaxSwitchoverCert {Epoch Site Env : Type} (F : EpochFamily Epoch Site Env)
    (AllowUpgrade : Epoch → Epoch → Prop) (d_lo d_hi : Epoch → Epoch → Site → Nat)
    (anchored : Bool) (x : Site → Nat) (e e' : Epoch) (p' : Σ m, F.S e' m) : Prop where
  allow : AllowUpgrade e e'
  anchor : anchored = true → F.AnchorStep e e'
  cert : F.Cert e'
  total : F.Total e'
  in_K : (F.c e').K p'
  bounds_valid : ∀ site, d_lo e e' site ≤ d_hi e e' site
  minimax_headroom : ∀ site, F.scope e' site = true →
    F.x_crit e' site + (F.c e').eta p' * (F.sitePreCap e' site + F.envCap e' site) +
      d_hi e e' site ≤ x site

/-- Uniform `SwitchoverHandoffGate` discharge from `MinimaxSwitchoverCert` alone. -/
theorem minimax_discharges_switchover_gate {Epoch Site Env : Type}
    (F : EpochFamily Epoch Site Env) (AllowUpgrade : Epoch → Epoch → Prop)
    (d_lo d_hi switchDraw : Epoch → Epoch → Site → Nat)
    (anchored : Bool) (x : Site → Nat) (e e' : Epoch) (p' : Σ m, F.S e' m)
    (m : MinimaxSwitchoverCert F AllowUpgrade d_lo d_hi anchored x e e' p')
    (hIn : DrawInInterval d_lo d_hi switchDraw e e') :
    SwitchoverHandoffGate F AllowUpgrade switchDraw anchored x e e' p' :=
  { allow := m.allow
    anchor := m.anchor
    cert := m.cert
    total := m.total
    in_K := m.in_K
    headroom_after := fun site hs => by
      have hReq : F.x_crit e' site +
          (F.c e').eta p' * (F.sitePreCap e' site + F.envCap e' site) ≤
          x site - d_hi e e' site := by
        have hSum := m.minimax_headroom site hs
        rw [Nat.add_comm _ (d_hi e e' site)] at hSum
        exact Naturals.le_sub_of_add_le hSum
      exact Nat.le_trans hReq (Naturals.sub_antitone (x site) (hIn site).2) }

/-- **Uniform Minimax Soundness:** A single `MinimaxSwitchoverCert` evaluated at `d_hi`
discharges `OpenEndedComposition.SwitchoverHandoffGate`, executes the upgrade step, and
places the post-switchover state into `Viability.Kernel (switchoverClosedProcess ...)` for
**every** `switchDraw ∈ [d_lo, d_hi]`. -/
theorem minimax_discharges_switchover_gate_uniform {Epoch Site Env : Type}
    (F : EpochFamily Epoch Site Env) (AllowUpgrade : Epoch → Epoch → Prop)
    (d_lo d_hi switchDraw : Epoch → Epoch → Site → Nat)
    (anchored : Bool) (x : Site → Nat) (e e' : Epoch)
    (p : Σ m, F.S e m) (p' : Σ m, F.S e' m)
    (m : MinimaxSwitchoverCert F AllowUpgrade d_lo d_hi anchored x e e' p')
    (hIn : DrawInInterval d_lo d_hi switchDraw e e') :
    SwitchoverHandoffGate F AllowUpgrade switchDraw anchored x e e' p' ∧
    (switchoverEpochProcess F AllowUpgrade switchDraw anchored).step
      (x, ⟨e, p⟩) (.upgrade e' p') (switchoverReserve switchDraw e e' x, ⟨e', p'⟩) ∧
    (anchored = true →
      (∀ site, RegimeMargin.Coupled.Indexed.Rises RegimeMargin.Drawn.whole (F.G site)) →
      Viability.Kernel (switchoverClosedProcess F AllowUpgrade switchDraw)
        (epochClosedGuard F e') (switchoverReserve switchDraw e e' x, ⟨e', p'⟩)) := by
  have hGate := minimax_discharges_switchover_gate F AllowUpgrade d_lo d_hi switchDraw
    anchored x e e' p' m hIn
  have hStep : (switchoverEpochProcess F AllowUpgrade switchDraw anchored).step
      (x, ⟨e, p⟩) (.upgrade e' p') (switchoverReserve switchDraw e e' x, ⟨e', p'⟩) :=
    SwitchoverEpochStep.upgrade x e p e' p' hGate
  refine ⟨hGate, hStep, fun hAnch G_rises => ?_⟩
  exact switchoverChain_viability_kernel_on_K F AllowUpgrade switchDraw e' p'
    (switchoverReserve switchDraw e e' x) G_rises m.cert m.in_K hGate.headroom_after

/-- **Exact Uniform Characterization:** Assuming `d_lo ≤ d_hi` and positive target requirement
on in-scope sites (preventing `Nat`-subtraction truncation at zero), `MinimaxSwitchoverCert`
holds **iff** `SwitchoverHandoffGate` holds for every `switchDraw ∈ [d_lo, d_hi]`. -/
theorem minimax_iff_uniform_switchover_gate {Epoch Site Env : Type}
    (F : EpochFamily Epoch Site Env) (AllowUpgrade : Epoch → Epoch → Prop)
    (d_lo d_hi : Epoch → Epoch → Site → Nat)
    (anchored : Bool) (x : Site → Nat) (e e' : Epoch) (p' : Σ m, F.S e' m)
    (hBounds : ∀ site, d_lo e e' site ≤ d_hi e e' site)
    (hPosReq : ∀ site, F.scope e' site = true →
      0 < F.x_crit e' site + (F.c e').eta p' * (F.sitePreCap e' site + F.envCap e' site)) :
    MinimaxSwitchoverCert F AllowUpgrade d_lo d_hi anchored x e e' p' ↔
      (∀ switchDraw, DrawInInterval d_lo d_hi switchDraw e e' →
        SwitchoverHandoffGate F AllowUpgrade switchDraw anchored x e e' p') := by
  refine ⟨fun m switchDraw hIn =>
      minimax_discharges_switchover_gate F AllowUpgrade d_lo d_hi switchDraw
        anchored x e e' p' m hIn,
    fun hAll => ?_⟩
  have hHi : DrawInInterval d_lo d_hi d_hi e e' :=
    fun site => ⟨hBounds site, Nat.le_refl _⟩
  have gHi := hAll d_hi hHi
  refine
    { allow := gHi.allow
      anchor := gHi.anchor
      cert := gHi.cert
      total := gHi.total
      in_K := gHi.in_K
      bounds_valid := hBounds
      minimax_headroom := fun site hs => ?_ }
  have hSub := gHi.headroom_after site hs
  have hCover : d_hi e e' site ≤ x site := by
    cases Nat.lt_or_ge (x site) (d_hi e e' site) with
    | inl hLt =>
      have hZero : switchoverReserve d_hi e e' x site = 0 :=
        sub_eq_zero_of_le (Nat.le_of_lt hLt)
      rw [hZero] at hSub
      exact absurd (Nat.lt_of_lt_of_le (hPosReq site hs) hSub) (Nat.lt_irrefl 0)
    | inr hGe => exact hGe
  have hAdd := Naturals.add_le_of_le_sub hCover hSub
  rw [Nat.add_comm (d_hi e e' site) _] at hAdd
  exact hAdd

/-- Concrete coupled `EpochFamily` instantiating a discovered shared-pool bottleneck of draw `2`
at `x_crit = 3`, paired with lag `1` and `warnLevel = 9`. -/
def dynPre : Bool → Nat
  | false => 2
  | true => 2

def dynSensor (_ : Bool) (_ : Unit) (x : Unit → Nat) : Bool := Nat.blt (x ()) 9

def dynFamily : EpochFamily Bool Unit Unit where
  Mode _ := Unit
  S _ _ := Nat
  Obs _ _ := Bool
  Dist _ _ := Unit
  Int _ _ := Empty
  Ext _ _ := Unit
  C e := lagAgent (fun _ => dynPre e) (fun _ => 0)
  init _ := ⟨(), 1⟩
  c e := lagContract (fun _ => dynPre e) (fun _ => 0) (fun _ => Nat.zero_le _)
  route _ _ _ := [()]
  obs := dynSensor
  channel _ em _ _ := em
  G := selfGain
  envDraw _ _ := 0
  envCap _ _ := 0
  jointAdm _ _ := True
  scope _ _ := true
  x_crit _ _ := 3
  warnLevel _ _ := 9
  H_safe _ _ := 1
  sitePreCap e _ := dynPre e
  sitePostCap _ _ := 0
  maxLagEnv _ := 1
  maxSilenceEnv _ := 0

theorem dynCert (e : Bool) : dynFamily.Cert e where
  env_within _ _ _ := Nat.le_refl 0
  pre_cap_bound _ _ _ _ _ := Nat.le_refl _
  post_cap_bound _ _ _ _ := Nat.le_refl 0
  lag_bound _ _ _ := Nat.le_refl 1
  silence_bound _ _ _ := Nat.le_refl 0
  obs_detects _ _ _ _ _ _ hlt := CoreHelpers.natBlt_true_iff.mpr hlt
  channel_fires _ _ _ _ := rfl
  post_viable := fun () => recovers_three
  post_allowance _ := Nat.zero_le 1
  warn_margin := fun () _ => by cases e <;> decide

theorem dynTotal (e : Bool) : dynFamily.Total e :=
  ⟨⟨(), trivial⟩, fun _ _ => ⟨(), fun _ => trivial⟩⟩

abbrev dynAllow (e e' : Bool) : Prop := e = false ∧ e' = true

def dynDrawLo : Bool → Bool → Unit → Nat := fun _ _ _ => 1
def dynDrawHi : Bool → Bool → Unit → Nat := fun _ _ _ => 3

/-- **End-to-End Composition of Boundaries 1 + 2 + 3:**
1. Pre-commit lease confirmation catches `[hA, hB_new]` rewiring and refreshes to `[hA, hAux]`
   preserving `BatchFitsSites` across `LeaseWindow [1, 2]`,
2. Simultaneous load probing discovers `bankShared`'s hidden 3-way bottleneck `poolCap = 2`,
   admitting the 2-handle batch `[hA, hAux]` (`dynPre = 2`),
3. At reserve `x₀ = 8`, `MinimaxSwitchoverCert` (`[d_lo, d_hi] = [1, 3]`) uniformly discharges
   `SwitchoverHandoffGate` and `Viability.Kernel (switchoverClosedProcess ...)` for **all**
   `switchDraw ∈ [1, 3]`, keeping the substrate floor `3 ≤ st.1 ()` forever. -/
theorem dynamicDiscovery_discharges_minimax_switchover_kernel :
    confirmLeaseReprobe eqDynSite driftThenLeaseRoute (fun _ => 0) [.hA] [.hA, .hB_new] 0 1 = false ∧
    BatchFitsSites eqDynSite (driftThenLeaseRoute 2) [.hA, .hAux] (fun _ => 1) ∧
    jointLoadProbe eqDynSite bankShared routeStatic3 [.hA, .hAux] = true ∧
    jointLoadProbe eqDynSite bankShared routeStatic3 [.hA, .hB_new, .hAux] = false ∧
    MinimaxSwitchoverCert dynFamily dynAllow dynDrawLo dynDrawHi true
      (fun _ => 8) false true ⟨(), (1 : Nat)⟩ ∧
    ∀ switchDraw, DrawInInterval dynDrawLo dynDrawHi switchDraw false true →
      SwitchoverHandoffGate dynFamily dynAllow switchDraw true
        (fun _ => 8) false true ⟨(), (1 : Nat)⟩ ∧
      Viability.Kernel (switchoverClosedProcess dynFamily dynAllow switchDraw)
        (epochClosedGuard dynFamily true)
        (switchoverReserve switchDraw false true (fun _ => 8), ⟨true, ⟨(), (1 : Nat)⟩⟩) ∧
      ∀ st, Reach (switchoverClosedProcess dynFamily dynAllow switchDraw)
        (switchoverReserve switchDraw false true (fun _ => 8), ⟨true, ⟨(), (1 : Nat)⟩⟩) st →
        3 ≤ st.1 () := by
  have hAnchor : dynFamily.AnchorStep false true :=
    ⟨fun _ h => ⟨h, Nat.le_refl 3⟩, fun _ => Nat.le_refl 0, fun _ h => h⟩
  have hMinimax : MinimaxSwitchoverCert dynFamily dynAllow dynDrawLo dynDrawHi true
      (fun _ => 8) false true ⟨(), (1 : Nat)⟩ :=
    { allow := ⟨rfl, rfl⟩
      anchor := fun _ => hAnchor
      cert := dynCert true
      total := dynTotal true
      in_K := Nat.le_refl 1
      bounds_valid := fun () => by decide
      minimax_headroom := fun () _ => by decide }
  refine ⟨reprobe_refresh_recovers_after_precommit_rewire.1,
    reprobe_refresh_recovers_after_precommit_rewire.2.2.1,
    rfl, rfl, hMinimax, fun switchDraw hIn => ?_⟩
  have hUnif := minimax_discharges_switchover_gate_uniform dynFamily dynAllow
    dynDrawLo dynDrawHi switchDraw true (fun _ => 8) false true ⟨(), (1 : Nat)⟩ ⟨(), (1 : Nat)⟩
    hMinimax hIn
  have hKern := hUnif.2.2 rfl selfGain_rises
  exact ⟨hUnif.1, hKern, fun st hReach => (hKern st hReach).1 ()⟩

/-- **Dual Impossibility Witness 1 (Underestimated `d_hi` Breaks Switchover Gate & Floor):**
At reserve `x₀ = 7`, an underestimated upper bound `d_hi_est = 2` passes `MinimaxSwitchoverCert`
(`3 + 2 + 2 = 7`), yet a realized draw `d_true = 4` leaves `3 < 5` so `switchover_gate_rejects_insufficient_margin`
refuses the target initial mode `⟨(), 1⟩`; at `x₀ = 6`, `d_hi_est = 1` passes (`3 + 2 + 1 = 6`),
while `d_true = 4` leaves `2 < 3 = x_crit`, refusing every `p'` and immediately breaching the floor. -/
theorem underestimated_d_hi_breaks_switchover_gate :
    MinimaxSwitchoverCert dynFamily dynAllow dynDrawLo (fun _ _ _ => 2) true
      (fun _ => 7) false true ⟨(), (1 : Nat)⟩ ∧
    (∀ (p : Σ _ : Unit, dynFamily.S false ()) (st' : dynFamily.State),
      ¬ (switchoverClosedProcess dynFamily dynAllow (fun _ _ _ => 4)).step
        (fun _ => 7, ⟨false, p⟩) (.upgrade true ⟨(), (1 : Nat)⟩) st') ∧
    MinimaxSwitchoverCert dynFamily dynAllow dynDrawLo (fun _ _ _ => 1) true
      (fun _ => 6) false true ⟨(), (1 : Nat)⟩ ∧
    (∀ (p : Σ _ : Unit, dynFamily.S false ()) (p' : Σ _ : Unit, dynFamily.S true ())
      (st' : dynFamily.State),
      ¬ (switchoverClosedProcess dynFamily dynAllow (fun _ _ _ => 4)).step
        (fun _ => 6, ⟨false, p⟩) (.upgrade true p') st') ∧
    switchoverReserve (fun _ _ _ => 4) false true (fun _ => 6) () < dynFamily.x_crit true () := by
  have hAnchor : dynFamily.AnchorStep false true :=
    ⟨fun _ h => ⟨h, Nat.le_refl 3⟩, fun _ => Nat.le_refl 0, fun _ h => h⟩
  have hCert7 : MinimaxSwitchoverCert dynFamily dynAllow dynDrawLo (fun _ _ _ => 2) true
      (fun _ => 7) false true ⟨(), (1 : Nat)⟩ :=
    { allow := ⟨rfl, rfl⟩
      anchor := fun _ => hAnchor
      cert := dynCert true
      total := dynTotal true
      in_K := Nat.le_refl 1
      bounds_valid := fun () => by decide
      minimax_headroom := fun () _ => by decide }
  have hCert6 : MinimaxSwitchoverCert dynFamily dynAllow dynDrawLo (fun _ _ _ => 1) true
      (fun _ => 6) false true ⟨(), (1 : Nat)⟩ :=
    { allow := ⟨rfl, rfl⟩
      anchor := fun _ => hAnchor
      cert := dynCert true
      total := dynTotal true
      in_K := Nat.le_refl 1
      bounds_valid := fun () => by decide
      minimax_headroom := fun () _ => by decide }
  refine ⟨hCert7, fun p st' => ?_, hCert6, fun p p' st' => ?_, by decide⟩
  · exact switchover_gate_rejects_insufficient_margin dynFamily dynAllow (fun _ _ _ => 4) true
      (site := ()) rfl (by decide)
  · exact switchover_gate_rejects_insufficient_margin dynFamily dynAllow (fun _ _ _ => 4) true
      (site := ()) rfl (Nat.lt_of_lt_of_le (by decide : 2 < 3) (Nat.le_add_right 3 _))

def omittedCapPre : Bool → Nat
  | false => 2
  | true => 3

def omittedCapFamily : EpochFamily Bool Unit Unit where
  Mode _ := Unit
  S _ _ := Nat
  Obs _ _ := Bool
  Dist _ _ := Unit
  Int _ _ := Empty
  Ext _ _ := Unit
  C e := lagAgent (fun _ => omittedCapPre e) (fun _ => 0)
  init _ := ⟨(), 1⟩
  c e := lagContract (fun _ => omittedCapPre e) (fun _ => 0) (fun _ => Nat.zero_le _)
  route _ _ _ := [()]
  obs := dynSensor
  channel _ em _ _ := em
  G := selfGain
  envDraw _ _ := 0
  envCap _ _ := 0
  jointAdm _ _ := True
  scope _ _ := true
  x_crit _ _ := 3
  warnLevel _ _ := 9
  H_safe _ _ := 1
  sitePreCap e _ := omittedCapPre e
  sitePostCap _ _ := 0
  maxLagEnv _ := 1
  maxSilenceEnv _ := 0

/-- **Dual Impossibility Witness 2 (Omitted Shared-Cap Breaks Post-Switchover Reserve & Floor):**
At reserve `x₀ = 8` with `d_hi = 3`, admitting an unverified 3-handle batch (`actualDraw = 3 > poolCap = 2`)
leaves post-switchover reserve `8 - 3 = 5 < 3 + 3 = 6`, so `switchover_gate_rejects_insufficient_margin`
refuses the target initial mode `⟨(), 1⟩`; at `x₀ = 5`, it refuses every `p'`; and at `x₀ = 7` with
`switchDraw = 3`, one unverified 3-draw step after switchover drops `4 - 3 = 1 < 3 = x_crit`,
immediately breaching the floor. -/
theorem omitted_shared_cap_breaks_switchover_reserve :
    (∀ (p : Σ _ : Unit, omittedCapFamily.S false ()) (st' : omittedCapFamily.State),
      ¬ (switchoverClosedProcess omittedCapFamily dynAllow dynDrawHi).step
        (fun _ => 8, ⟨false, p⟩) (.upgrade true ⟨(), (1 : Nat)⟩) st') ∧
    (∀ (p : Σ _ : Unit, omittedCapFamily.S false ()) (p' : Σ _ : Unit, omittedCapFamily.S true ())
      (st' : omittedCapFamily.State),
      ¬ (switchoverClosedProcess omittedCapFamily dynAllow dynDrawHi).step
        (fun _ => 5, ⟨false, p⟩) (.upgrade true p') st') ∧
    switchoverReserve dynDrawHi false true (fun _ => 7) () - 3 < omittedCapFamily.x_crit true () := by
  refine ⟨fun p st' => ?_, fun p p' st' => ?_, by decide⟩
  · exact switchover_gate_rejects_insufficient_margin omittedCapFamily dynAllow dynDrawHi true
      (site := ()) rfl (by decide)
  · exact switchover_gate_rejects_insufficient_margin omittedCapFamily dynAllow dynDrawHi true
      (site := ()) rfl (Nat.lt_of_lt_of_le (by decide : 2 < 3) (Nat.le_add_right 3 _))

end DynamicSiteCapDiscovery

end Becoming
