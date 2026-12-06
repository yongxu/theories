import Becoming.Kernel.Modal
import Becoming.Viability
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence
import NeuroBoundaryBridges.DualTraceExtinction

/-!
# Functional Consciousness Architecture Bounds & Non-Entailment of `qualia` (`NS-10`)

Pure `Init` + `Becoming.*` zero-axiom (`[]`) constructive formalization separating testable
functional mechanisms (GNW broadcast thresholds, HOT meta-representation decoupling, IIT-like
irreducible coupling) from phenomenal consciousness (`qualia`) and normative standing (`独 ⊭`):
1. **GNW Ignition Dual Walls & Necessity Falsifier (`gnw_low_threshold_noise_flood`,
   `gnw_high_threshold_alarm_drop`, `gnw_calibrated_ignition_viable`,
   `local_coordination_without_global_ignition`):**
   Calibrated global ignition prevents noise-flood drain and missed-alarm collapse, YET local
   pairwise coordination solves a multi-module task without global broadcast (`= 0`).
2. **HOT Decoupling & Tower Budget Wall (`hot_first_order_decoupled_from_meta`,
   `hot_bounded_meta_rescues_vs_unbounded_tower_drains`):**
   Identical first-order accuracy coexists with opposite second-order meta-calibration; bounded
   1-level meta-monitoring heals a split inside budget, while unbuffered `n`-level meta-towers
   breach every finite reserve ceiling `R_max`.
3. **IIT-Like Irreducible Coupling vs. Modular Survival (`coupled_is_irreducible`,
   `high_integration_cascading_collapse_vs_modular_survival`):**
   Irreducible cross-module coupling fails to imply robustness: a single-module fault cascades
   through an irreducible net while a modular residual architecture isolates the fault.
4. **Strict `独 ⊭` & `验 ⊭` Separation (`functional_architecture_eval_indep`,
   `functional_arch_prefix_undecided`):**
   For ANY `(ignitionLevel, hotOrder, couplingDegree)`, mechanistic viability remains `ParamIndep`
   and entails neither phenomenal `qualia` nor normative care (`向〔生〕`).

Not proved: empirical GNW vs IIT neuroimaging debates, first-person `qualia`, or moral status
(permanently outside dynamics under `独 ⊭`, Rule 2).
-/

namespace NeuroBoundaryBridges.FunctionalArchitectureBounds

open Becoming
open Becoming.Kernel.Modal
open Becoming.Viability
open Becoming.FinitePrefixFirewall
open Becoming.EvaluativeIndependence

/-! ## §1. GNW Ignition Dual Walls & Necessity Falsifier -/

/-- Broadcast step under threshold `theta`, background noise `noise`, and hazard alarm `alarm`:
- if `theta ≤ noise`, spurious noise triggers broadcast every step and drains `1`;
- if `alarm < theta`, hazard is missed and drains `1`;
- if `noise < theta ≤ alarm`, hazard triggers calibrated broadcast and renewal keeps `res`. -/
def gnwStep (theta noise alarm res : Nat) : Nat :=
  cond (Nat.ble theta noise) (res - 1)
    (cond (Nat.blt alarm theta) (res - 1) ((res + 1) - 1))

def gnwOrbit (theta noise alarm res₀ : Nat) : Nat → Nat
  | 0 => res₀
  | t + 1 => gnwStep theta noise alarm (gnwOrbit theta noise alarm res₀ t)

theorem gnw_low_threshold_noise_flood (theta noise alarm res₀ : Nat)
    (hFlood : theta ≤ noise) :
    gnwOrbit theta noise alarm res₀ res₀ = 0 := by
  have hStep : ∀ r, gnwStep theta noise alarm r = r - 1 := by
    intro r
    unfold gnwStep
    rw [Nat.ble_eq_true_of_le hFlood]
    rfl
  have hEq : ∀ k, gnwOrbit theta noise alarm res₀ k = Nat.rec res₀ (fun _ acc => acc - 1) k := by
    intro k
    induction k with
    | zero => rfl
    | succ m ih =>
      change gnwStep theta noise alarm (gnwOrbit theta noise alarm res₀ m) =
        (Nat.rec res₀ (fun _ acc => acc - 1) m : Nat) - 1
      rw [hStep, ih]
  rw [hEq res₀]
  exact DualTraceExtinction.nat_sub_one_chain_zero res₀ res₀ (Nat.le_refl res₀)

theorem gnw_high_threshold_alarm_drop (theta noise alarm res₀ : Nat)
    (hNoFlood : noise < theta) (hMiss : alarm < theta) :
    gnwOrbit theta noise alarm res₀ res₀ = 0 := by
  have hBle : Nat.ble theta noise = false := by
    cases hB : Nat.ble theta noise with
    | false => rfl
    | true => exact absurd (Nat.le_of_ble_eq_true hB) (fun hLe => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hNoFlood hLe))
  have hBlt : Nat.blt alarm theta = true := Nat.ble_eq_true_of_le hMiss
  have hStep : ∀ r, gnwStep theta noise alarm r = r - 1 := by
    intro r
    unfold gnwStep
    rw [hBle, hBlt]
    rfl
  have hEq : ∀ k, gnwOrbit theta noise alarm res₀ k = Nat.rec res₀ (fun _ acc => acc - 1) k := by
    intro k
    induction k with
    | zero => rfl
    | succ m ih =>
      change gnwStep theta noise alarm (gnwOrbit theta noise alarm res₀ m) =
        (Nat.rec res₀ (fun _ acc => acc - 1) m : Nat) - 1
      rw [hStep, ih]
  rw [hEq res₀]
  exact DualTraceExtinction.nat_sub_one_chain_zero res₀ res₀ (Nat.le_refl res₀)

theorem gnw_calibrated_ignition_viable (theta noise alarm res₀ : Nat)
    (hNoFlood : noise < theta) (hCatch : theta ≤ alarm) :
    ∀ t : Nat, gnwOrbit theta noise alarm res₀ t = res₀ := by
  have hBle : Nat.ble theta noise = false := by
    cases hB : Nat.ble theta noise with
    | false => rfl
    | true => exact absurd (Nat.le_of_ble_eq_true hB) (fun hLe => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hNoFlood hLe))
  have hBlt : Nat.blt alarm theta = false := by
    cases hB : Nat.blt alarm theta with
    | false => rfl
    | true => exact absurd (Nat.le_of_ble_eq_true hB) (fun hLt => Nat.lt_irrefl _ (Nat.lt_of_le_of_lt hCatch hLt))
  intro t
  induction t with
  | zero => rfl
  | succ m ih =>
    change gnwStep theta noise alarm (gnwOrbit theta noise alarm res₀ m) = res₀
    unfold gnwStep
    rw [hBle, hBlt, ih]
    exact DualTraceExtinction.nat_add_sub_cancel_right_pure res₀ 1

/-- Local pairwise coordination state with explicit global broadcast counter `globalBroadcast`. -/
structure LocalCoordState where
  m1Ok : Bool
  m2Ok : Bool
  globalBroadcast : Nat
  reserve : Nat
  deriving DecidableEq

def localCoordStep (s : LocalCoordState) (_hazard : Bool) : LocalCoordState :=
  ⟨true, s.m1Ok && s.m2Ok, 0, s.reserve⟩

def localCoordProcess : Generative.Process LocalCoordState Bool :=
  Becoming.Viability.disturbed localCoordStep (fun _ => True)

/-- **GNW Necessity Falsifier (`local_coordination_without_global_ignition`):**
A multi-module system achieves cross-module viability (`Viability.Kernel` with `1 ≤ reserve`)
while keeping `globalBroadcast = 0` at every step, refuting global ignition as a necessary
condition for coordination. -/
theorem local_coordination_without_global_ignition (s₀ : LocalCoordState)
    (hZero : s₀.globalBroadcast = 0) (hRes : 1 ≤ s₀.reserve) :
    Viability.Kernel localCoordProcess (fun s => s.globalBroadcast = 0 ∧ 1 ≤ s.reserve) s₀ := by
  refine Viability.kernel_iff_certificate.mpr ⟨fun s => s.globalBroadcast = 0 ∧ 1 ≤ s.reserve, ⟨hZero, hRes⟩, ⟨fun _ hx => hx, ?_⟩⟩
  intro x _ t ⟨_, ht⟩ hx
  rw [ht]
  exact ⟨rfl, hx.2⟩

/-! ## §2. HOT Higher-Order Decoupling & Tower Budget Ceiling -/

structure HOTSystem where
  firstOrder : Bool → Bool
  metaConfidence : Bool → Bool

def hotCalibrated : HOTSystem := ⟨fun x => x, fun x => x⟩
def hotBlindMeta : HOTSystem := ⟨fun x => x, fun _ => false⟩

/-- Two systems can achieve identical 100% first-order accuracy while exhibiting opposite
second-order meta-monitoring accuracy. -/
theorem hot_first_order_decoupled_from_meta :
    (∀ x, hotCalibrated.firstOrder x = hotBlindMeta.firstOrder x) ∧
    hotCalibrated.metaConfidence true = true ∧
    hotBlindMeta.metaConfidence true = false :=
  ⟨fun _ => rfl, rfl, rfl⟩

/-- Unbuffered meta-tower reserve remaining after stacking `n` levels at `cost` per level. -/
def towerReserveLeft (R₀ cost n : Nat) : Nat :=
  R₀ - n * cost

theorem hot_bounded_meta_rescues_vs_unbounded_tower_drains
    (R₀ cost : Nat) (hCost : 0 < cost) (hFit : 1 ≤ R₀ - 1 * cost) :
    (1 ≤ towerReserveLeft R₀ cost 1) ∧
    (∀ Rmax : Nat, ∃ n : Nat, Rmax < n * cost) := by
  refine ⟨hFit, ?_⟩
  intro Rmax
  refine ⟨Rmax + 1, ?_⟩
  have hMul : Rmax + 1 ≤ (Rmax + 1) * cost := by
    calc Rmax + 1 = (Rmax + 1) * 1 := (Nat.mul_one (Rmax + 1)).symm
      _ ≤ (Rmax + 1) * cost := Nat.mul_le_mul_left (Rmax + 1) hCost
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self Rmax) hMul

/-! ## §3. IIT-Like Irreducible Coupling vs. Modular Survival Falsifier -/

/-- Two-module network state `(mod0Healthy, mod1Healthy)`. -/
def TwoModState := Bool × Bool

/-- Irreducibly coupled update: each module's next health equals logical AND of both modules. -/
def coupledIrreducibleStep (s : Bool × Bool) : Bool × Bool :=
  (s.1 && s.2, s.1 && s.2)

/-- Modular residual update: a fault in module `0` stays isolated (`false`), preserving module `1`. -/
def modularResidualStep (s : Bool × Bool) : Bool × Bool :=
  (s.1, s.2)

/-- **Irreducible Coupling Witness (`coupled_is_irreducible`):**
No factorized bipartition `(f₀, f₁)` acting independently on each module can equal
`coupledIrreducibleStep` on all states. -/
theorem coupled_is_irreducible :
    ¬ ∃ f₀ f₁ : Bool → Bool,
      ∀ a b : Bool, coupledIrreducibleStep (a, b) = (f₀ a, f₁ b) := by
  intro ⟨f₀, _, hEq⟩
  have h10 := congrArg Prod.fst (hEq true false)
  have h11 := congrArg Prod.fst (hEq true true)
  change false = f₀ true at h10
  change true = f₀ true at h11
  exact Bool.noConfusion (Eq.trans h10 h11.symm)

/-- **High Integration Fails Single-Fault Survival (`high_integration_cascading_collapse_vs_modular_survival`):**
When module `0` suffers an external fault (`(false, true)`), the irreducibly coupled network
cascades failure to module `1` (`(false, false)`), whereas the modular residual network preserves
module `1` (`true`). -/
theorem high_integration_cascading_collapse_vs_modular_survival :
    (coupledIrreducibleStep (false, true)).2 = false ∧
    (modularResidualStep (false, true)).2 = true :=
  ⟨rfl, rfl⟩

/-! ## §4. Strict Non-Entailment of `qualia` & Normative Standing (`独 ⊭` & `验 ⊭`) -/

/-- Profile indexing any GNW ignition level, HOT meta-order, and IIT-like coupling degree. -/
structure FunctionalArchProfile where
  ignitionLevel : Nat
  hotOrder : Nat
  couplingDegree : Nat
  reserve : Nat
  deriving DecidableEq

/-- Mechanistic architectural viability law, invariant across phenomenological/normative `v : Bool`. -/
def ArchEvalLaw (p : FunctionalArchProfile) (_v : Bool) : Prop :=
  1 ≤ p.reserve

/-- For ANY functional complexity profile `(ig, k, phi)`, an inhabited viable system exists. -/
theorem functional_arch_profile_inhabited (ig k phi : Nat) :
    ArchEvalLaw ⟨ig, k, phi, 1⟩ false :=
  Nat.le_refl 1

/-- **Is–Ought & Qualia Boundary (`独 ⊭`, `functional_architecture_eval_indep`):**
For ANY GNW ignition level `ig`, HOT meta-order `k`, and coupling degree `phi`, `ArchEvalLaw`
remains `Independent` (`ParamIndep`) and entails NO non-universal claim about phenomenal
`qualia` or normative care (`Becoming.EvaluativeIndependence.Independent.cannot_entail`). -/
theorem functional_architecture_eval_indep (ig k phi : Nat) :
    Independent ArchEvalLaw ∧
    ¬ (∀ p v, ArchEvalLaw p v → p.ignitionLevel = ig → p.hotOrder = k → p.couplingDegree = phi → v = true) := by
  have hIndep : Independent ArchEvalLaw := fun _ _ _ h => h
  refine ⟨hIndep, ?_⟩
  intro hEntails
  have hContra := hEntails ⟨ig, k, phi, 1⟩ false (functional_arch_profile_inhabited ig k phi) rfl rfl rfl
  exact Bool.noConfusion hContra

def archTraceSafe (tr : Nat → FunctionalArchProfile) : Prop :=
  ∀ t : Nat, 1 ≤ (tr t).reserve

def goodArchTrace : Nat → FunctionalArchProfile := fun _ => ⟨2, 1, 3, 2⟩

def cascadeAfterTrace (T : Nat) : Nat → FunctionalArchProfile :=
  fun t => cond (Nat.ble t T) ⟨2, 1, 3, 2⟩ ⟨2, 1, 3, 0⟩

/-- **Model–World Boundary (`验 ⊭`, `functional_arch_prefix_undecided`):**
Finite passing ignition logs never certify eternal survival against delayed cascading faults. -/
theorem functional_arch_prefix_undecided (T : Nat)
    (refutes : List Nat → Bool)
    (hSound : ∀ tr, archTraceSafe tr →
      refutes (DualTraceExtinction.takePrefix (fun t => (tr t).ignitionLevel) T) = false) :
    refutes (DualTraceExtinction.takePrefix (fun t => (cascadeAfterTrace T t).ignitionLevel) T) = false := by
  have hPrefixEq :
      DualTraceExtinction.takePrefix (fun t => (goodArchTrace t).ignitionLevel) T =
      DualTraceExtinction.takePrefix (fun t => (cascadeAfterTrace T t).ignitionLevel) T := by
    apply DualTraceExtinction.takePrefix_eq_of_agree T
    intro t ht
    have hBle : Nat.ble t T = true := Nat.ble_eq_true_of_le ht
    change (goodArchTrace t).ignitionLevel =
      (cond (Nat.ble t T) ⟨2, 1, 3, 2⟩ (⟨2, 1, 3, 0⟩ : FunctionalArchProfile)).ignitionLevel
    rw [hBle]
    rfl
  exact FinitePrefixFirewall.sound_prefix_monitor_passes_bad
    (prefixOf := fun n (tr : Nat → FunctionalArchProfile) =>
      DualTraceExtinction.takePrefix (fun t => (tr t).ignitionLevel) n)
    T
    hPrefixEq
    (fun _ => Nat.le_succ 1)
    refutes
    hSound

end NeuroBoundaryBridges.FunctionalArchitectureBounds
