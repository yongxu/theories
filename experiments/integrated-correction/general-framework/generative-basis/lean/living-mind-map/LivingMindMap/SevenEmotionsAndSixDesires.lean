import Becoming.Viability
import Becoming.ClosedCapture
import Becoming.OplaxHistory
import ProtoValenceGenesis.ValenceAlienationDuality
import ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture

/-!
# Seven Emotions (`七情`) & Six Desires (`六欲`) Dynamics (`LivingMindMap.SevenEmotionsAndSixDesires`)

Track 1 (`Row LMM1`), Module 3. Pure `0`-axiom (`[]`), `Init`-only L1 module (`0` Mathlib,
`0` `UniversalKernel`, `0` `propext`, `0` `Classical.choice`, `0` `Quot.sound`, `0` `sorry`,
`0` `private`/`lemma`, `0` warnings, zero `*firewall*` identifiers).

Formalizes three core dynamical separations on emotional restructuring, forethought vs.
rumination, and sensory-gate vs. internal-mind (`意`) grounding:

1. **`哀 / 悲` Irreversible Loss Unbinding & Restructuring (`ai_grief_three_regime_separation`):**
   Starting from a state whose bonded target is permanently lost (`targetAlive = false`) with an
   active pointer (`boundPtr = true`):
   - Depressive freeze (`郁/僵`, `grief_freeze_depressive_shutdown_wall`) keeps `boundPtr = true`
     with frozen intake and maintenance drain, exiting `Viability.Kernel` as reserve hits `0`.
   - Manic proxy denial (`躁/妄`, `grief_manic_denial_proxy_hijack_wall`) substitutes a decoupled
     proxy cue (`proxyCue = true`), inducing `OplaxHistory.FiberViabilitySplit` against a live
     bond under identical surface proxy observations and draining reserve to `0` (`¬ Viability.Kernel`).
   - Live grief unbinding (`哀 → 舍/放`, `live_grief_unbinding_restores_viability_and_open_future`)
     executes a bounded low-energy downshift, explicitly unbinds `boundPtr := false` while
     retaining trauma memory (`scarRecorded = true`), and restores both `Viability.Kernel` and
     `OpenFuture` across rest (`止`) and re-engagement (`观`) targets.
2. **`忧 / 思` Productive Forethought vs. Zero-Information Rumination (`you_si_forethought_vs_rumination_dichotomy`):**
   - Productive forethought (`infoGain = true`, `actionCoupled = true`, `productive_forethought_rescues_delayed_hazard`)
     reads precursor cues and avoids a `τ = 2` delayed hazard (`Viability.Kernel`).
   - Zero-information closed-loop rumination (`infoGain = false`, `actionCoupled = false`, burning
     `1 ≤ cThink` reserve per step, `zero_info_rumination_drains_to_zero_wall`) ignores the world
     channel (`ClosedCapture.Unread` + `ClosedCapture.Accrues`) and deterministically drains
     reserve to `0` (`¬ Viability.Kernel`).
3. **`六欲` Five Physical-Saturation Sensory Gates vs. Sixth `意` Proxy Hijack (`six_desires_sensory_saturation_vs_yi_proxy_hijack`):**
   Defines `DesireGate` with six explicit constructors (`eye`, `ear`, `nose`, `tongue`, `body`,
   `yiMind`) matched exhaustively everywhere:
   - The five external sensory ports (`eye`, `ear`, `nose`, `tongue`, `body`) obey a physical
     saturation cap `satCap` (`external_sensory_ports_physically_bounded`).
   - The sixth internal gate `yiMind` (`意`) lacks physical saturation and, when decoupled from
     physical reserve (`cueDecoupled = true`), forms an unbounded proxy self-excitation ratchet
     (`yi_mind_unbounded_proxy_self_excitation_wall`) exceeding every bound `M : Nat` while
     draining reserve to `0` (`¬ Viability.Kernel` + `OplaxHistory.FiberViabilitySplit`).
   - Grounded six-gate regulation (`澄/静` + `止/观`, `six_gates_grounded_regulation_preserves_kernel`)
     couples `yiMind` to the physical reserve floor and enforces `satCap`, preserving both
     `Viability.Kernel` and `OpenFuture`.

## What is not proved / Limitations & Failure Walls (`Rule 2`)
What is not proved: empirical psychological, neurobiological, or phenomenological correspondence
for grief, rumination, or sensory desire in humans or deployed agents (`Rule 2`). Theorems hold
strictly inside discrete `Init`-only transition models; finite calm or proxy prefixes never
certify eternal viability (`验 ⊭`), and viability/open-future preservation never entails an
unrestricted ethical ranking (`独 ⊭`).
-/

set_option genInjectivity false

namespace LivingMindMap.SevenEmotionsAndSixDesires

open Becoming
open Generative
open ConstructiveSynthesis.ReflectiveCapture

/-! ## 0. Zero-Axiom Arithmetic & Clamping Helpers -/

/-- Boolean `Nat` cap clamp without `ite`/`Decidable`/`propext`. -/
def clampNat (x cap : Nat) : Nat :=
  match Nat.ble x cap with
  | true => x
  | false => cap

/-- `clampNat x cap ≤ cap` holds constructively with zero axioms. -/
theorem clampNat_le (x cap : Nat) : clampNat x cap ≤ cap := by
  unfold clampNat
  cases h : Nat.ble x cap with
  | true => exact Nat.le_of_ble_eq_true h
  | false => exact Nat.le_refl cap

/-- Subtraction by at least `c` (`1 ≤ c`) strictly lowers positive reserve toward `0`. -/
theorem sub_step_le_pred {r c : Nat} (hc : 1 ≤ c) : r - c ≤ r - 1 := by
  cases r with
  | zero => exact Nat.le_of_eq ((Nat.zero_sub c).trans (Nat.zero_sub 1).symm)
  | succ m =>
    cases c with
    | zero => exact absurd hc (Nat.not_succ_le_zero 0)
    | succ d =>
      change (m + 1) - (d + 1) ≤ (m + 1) - 1
      rw [Nat.succ_sub_succ, Nat.succ_sub_one]
      exact Nat.sub_le m d

/-- Multi-step drain upper bound when each step deducts at least `c ≥ 1`. -/
theorem iter_drain_bound {c : Nat} (hc : 1 ≤ c) (r : Nat) :
    ∀ k : Nat, Nat.repeat (fun x => x - c) k r ≤ r - k
  | 0 => Nat.le_refl r
  | k + 1 => by
    change Nat.repeat (fun x => x - c) k r - c ≤ r - (k + 1)
    have ih := iter_drain_bound hc r k
    have hSub : Nat.repeat (fun x => x - c) k r - c ≤ Nat.repeat (fun x => x - c) k r - 1 :=
      sub_step_le_pred hc
    have hMono : Nat.repeat (fun x => x - c) k r - 1 ≤ (r - k) - 1 :=
      Nat.sub_le_sub_right ih 1
    have hEq : (r - k) - 1 = r - (k + 1) := (Nat.sub_succ r k).symm
    exact Nat.le_trans hSub (hEq ▸ hMono)

/-! ## 1. `哀 / 悲` Irreversible Loss Unbinding & Restructuring -/

/-- Three response regimes to permanent bond loss. -/
inductive GriefRegime where
  | depressiveFreeze : GriefRegime
  | manicProxyDenial : GriefRegime
  | liveGriefUnbinding : GriefRegime

/-- Two open-future behavioral modes available after live unbinding: quiet rest (`止`) and
open re-engagement (`观`). -/
inductive GriefMode where
  | rest : GriefMode
  | reengage : GriefMode

/-- Actions driving grief transition steps. -/
inductive GriefAct where
  | hold : GriefAct
  | seekRest : GriefAct
  | seekReengage : GriefAct

/-- Agent state under bond attachment / permanent loss. -/
structure GriefState where
  reserve : Nat
  targetAlive : Bool
  boundPtr : Bool
  scarRecorded : Bool
  proxyCue : Bool
  regime : GriefRegime
  mode : GriefMode

/-- Viability guard for grief dynamics: positive physical reserve (`1 ≤ reserve`). -/
def griefViable (s : GriefState) : Prop :=
  1 ≤ s.reserve

/-- Surface proxy observation reading only `(reserve, proxyCue)` and blind to `targetAlive`. -/
def griefProxyObs (s : GriefState) : Nat × Bool :=
  (s.reserve, s.proxyCue)

/-- Next mode induced by `GriefAct` after unbinding. -/
def griefModeOfAct (cur : GriefMode) (act : GriefAct) : GriefMode :=
  match act with
  | .hold => cur
  | .seekRest => .rest
  | .seekReengage => .reengage

/-- Single-step grief dynamics across `depressiveFreeze`, `manicProxyDenial`, and
`liveGriefUnbinding`. Every inductive is matched explicitly over all constructors. -/
def griefStep (s : GriefState) (act : GriefAct) : GriefState :=
  match s.reserve with
  | 0 => ⟨0, s.targetAlive, s.boundPtr, s.scarRecorded, s.proxyCue, s.regime, s.mode⟩
  | _ + 1 =>
    match s.regime with
    | .depressiveFreeze =>
      match s.targetAlive with
      | true => ⟨s.reserve, true, s.boundPtr, s.scarRecorded, s.proxyCue, .depressiveFreeze, s.mode⟩
      | false => ⟨s.reserve - 1, false, true, s.scarRecorded, false, .depressiveFreeze, .rest⟩
    | .manicProxyDenial =>
      match s.targetAlive with
      | true => ⟨s.reserve, true, s.boundPtr, s.scarRecorded, true, .manicProxyDenial, s.mode⟩
      | false => ⟨s.reserve - 1, false, true, s.scarRecorded, true, .manicProxyDenial, .reengage⟩
    | .liveGriefUnbinding =>
      match s.boundPtr with
      | true =>
        -- Bounded low-energy downshift + explicit unbinding (`boundPtr := false`) keeping trauma memory (`scarRecorded := true`)
        ⟨s.reserve - 1, s.targetAlive, false, true, false, .liveGriefUnbinding, griefModeOfAct s.mode act⟩
      | false =>
        -- Unbound state: zero dead-pointer maintenance drain; low-energy baseline preserves `reserve`
        ⟨s.reserve, s.targetAlive, false, s.scarRecorded, false, .liveGriefUnbinding, griefModeOfAct s.mode act⟩

/-- `Process` packaging `griefStep` with all `GriefAct`s admissible. -/
def griefProcess : Process GriefState GriefAct :=
  Viability.disturbed griefStep (fun _ => True)

/-- Target family for post-unbinding `OpenFuture`: both low-energy rest (`rest`) and open
world re-engagement (`reengage`) remain reachable with `boundPtr = false`, `scarRecorded = true`,
and `griefViable`. -/
def griefOpenTargets (g : GriefState → Prop) : Prop :=
  g = (fun s => griefViable s ∧ s.boundPtr = false ∧ s.scarRecorded = true ∧ s.mode = .rest) ∨
    g = (fun s => griefViable s ∧ s.boundPtr = false ∧ s.scarRecorded = true ∧ s.mode = .reengage)

/-- Initial lost-target grief state parameterized by `regime` (`targetAlive = false`,
`boundPtr = true`). -/
def lostBondInit (r : GriefRegime) (res : Nat) : GriefState :=
  ⟨res, false, true, false,
    (match r with
    | .depressiveFreeze => false
    | .manicProxyDenial => true
    | .liveGriefUnbinding => false),
    r, .rest⟩

/-- Under `depressiveFreeze` with `targetAlive = false`, every step stays bound (`boundPtr = true`)
and decrements `reserve` by `1`. -/
theorem grief_freeze_drain_at (res : Nat) :
    ∀ k : Nat,
      Viability.history griefStep (lostBondInit .depressiveFreeze res) (fun _ => .hold) k =
        ⟨res - k, false, true, false, false, .depressiveFreeze, .rest⟩
  | 0 => by
    change (⟨res, false, true, false, false, .depressiveFreeze, .rest⟩ : GriefState) =
      ⟨res - 0, false, true, false, false, .depressiveFreeze, .rest⟩
    rw [Nat.sub_zero]
  | k + 1 => by
    have ih := grief_freeze_drain_at res k
    change griefStep
      (Viability.history griefStep (lostBondInit .depressiveFreeze res) (fun _ => .hold) k) .hold =
      ⟨res - (k + 1), false, true, false, false, .depressiveFreeze, .rest⟩
    rw [ih]
    cases hSub : res - k with
    | zero =>
      have hSub1 : res - (k + 1) = 0 := by
        rw [Nat.sub_succ, hSub]
        rfl
      rw [hSub1]
      rfl
    | succ m =>
      have hSub1 : res - (k + 1) = m := by
        rw [Nat.sub_succ, hSub]
        rfl
      rw [hSub1]
      rfl

/-- Outcome wrapper for `grief_freeze_depressive_shutdown_wall` (Gate 3b). -/
structure GriefFreezeOutcome (s₀ : GriefState) (res : Nat) : Prop where
  staysBound :
    (Viability.history griefStep s₀ (fun _ => .hold) res).boundPtr = true
  reserveZero :
    (Viability.history griefStep s₀ (fun _ => .hold) res).reserve = 0
  exitsKernel :
    ¬ Viability.Kernel griefProcess griefViable s₀

/-- **Wall (`郁/僵`): Depressive Freeze Shutdown:**
When `targetAlive = false` and `boundPtr = true`, depressive freeze keeps `boundPtr = true`
with frozen intake, draining `reserve` to `0` at step `res` and exiting `Viability.Kernel`. -/
theorem grief_freeze_depressive_shutdown_wall (res : Nat) :
    GriefFreezeOutcome (lostBondInit .depressiveFreeze res) res := by
  let s₀ := lostBondInit .depressiveFreeze res
  have hAt := grief_freeze_drain_at res res
  have hBound : (Viability.history griefStep s₀ (fun _ => .hold) res).boundPtr = true := by
    change (Viability.history griefStep (lostBondInit .depressiveFreeze res)
      (fun _ => .hold) res).boundPtr = true
    rw [hAt]
  have hZero : (Viability.history griefStep s₀ (fun _ => .hold) res).reserve = 0 := by
    change (Viability.history griefStep (lostBondInit .depressiveFreeze res)
      (fun _ => .hold) res).reserve = 0
    rw [hAt, Nat.sub_self]
  have hNotKern : ¬ Viability.Kernel griefProcess griefViable s₀ := by
    intro hKern
    have hV : griefViable (Viability.history griefStep s₀ (fun _ => .hold) res) :=
      hKern _ (Viability.history_reach (fun _ => trivial) res)
    change 1 ≤ (Viability.history griefStep s₀ (fun _ => .hold) res).reserve at hV
    rw [hZero] at hV
    exact Nat.not_succ_le_zero 0 hV
  exact ⟨hBound, hZero, hNotKern⟩

/-- Orbit invariant for `manicProxyDenial` under `targetAlive = false`. -/
structure ManicDrainInvariant (s : GriefState) (res k : Nat) : Prop where
  reserveEq : s.reserve = res - k
  targetDead : s.targetAlive = false
  boundTrue : s.boundPtr = true
  scarFalse : s.scarRecorded = false
  proxyTrue : s.proxyCue = true
  regimeEq : s.regime = .manicProxyDenial

/-- Under `manicProxyDenial` with `targetAlive = false`, `proxyCue = true` masks the loss while
`reserve` drains by `1` at every step. -/
theorem grief_manic_drain_at (res : Nat) :
    ∀ k : Nat,
      ManicDrainInvariant
        (Viability.history griefStep (lostBondInit .manicProxyDenial res) (fun _ => .hold) k)
        res k
  | 0 =>
    ⟨(Nat.sub_zero res).symm, rfl, rfl, rfl, rfl, rfl⟩
  | k + 1 => by
    have ih := grief_manic_drain_at res k
    change ManicDrainInvariant
      (griefStep
        (Viability.history griefStep (lostBondInit .manicProxyDenial res) (fun _ => .hold) k)
        .hold)
      res (k + 1)
    cases hSt : Viability.history griefStep (lostBondInit .manicProxyDenial res) (fun _ => .hold) k with
    | mk sr sal sbp ssc spr sreg smd =>
      rw [hSt] at ih
      have hResEq : sr = res - k := ih.reserveEq
      have hAl : sal = false := ih.targetDead
      have hBp : sbp = true := ih.boundTrue
      have hSc : ssc = false := ih.scarFalse
      have hPr : spr = true := ih.proxyTrue
      have hRg : sreg = .manicProxyDenial := ih.regimeEq
      subst hAl
      subst hBp
      subst hSc
      subst hPr
      subst hRg
      cases sr with
      | zero =>
        have hSub1 : res - (k + 1) = 0 := by
          rw [Nat.sub_succ, ← hResEq]
          rfl
        refine ⟨?_, rfl, rfl, rfl, rfl, rfl⟩
        change 0 = res - (k + 1)
        exact hSub1.symm
      | succ m =>
        have hSub1 : res - (k + 1) = m := by
          rw [Nat.sub_succ, ← hResEq]
          rfl
        refine ⟨?_, rfl, rfl, rfl, rfl, rfl⟩
        change (m + 1) - 1 = res - (k + 1)
        rw [Nat.succ_sub_one]
        exact hSub1.symm

/-- Helper: under `manicProxyDenial`, `reserve` at step `k` equals `res - k`. -/
theorem grief_manic_reserve_eq (res k : Nat) :
    (Viability.history griefStep (lostBondInit .manicProxyDenial res) (fun _ => .hold) k).reserve =
      res - k :=
  (grief_manic_drain_at res k).reserveEq

/-- Live-target manic state (`targetAlive = true, proxyCue = true`) remains in `Viability.Kernel`. -/
theorem grief_alive_proxy_kernel (res : Nat) (hRes : 1 ≤ res) :
    Viability.Kernel griefProcess griefViable
      ⟨res, true, true, false, true, .manicProxyDenial, .rest⟩ := by
  let sAlive : GriefState := ⟨res, true, true, false, true, .manicProxyDenial, .rest⟩
  let cert : Viability.Certificate griefProcess griefViable (fun s => s = sAlive) :=
    ⟨fun s hs => by
       rw [hs]
       exact hRes,
     fun s a s' hstep hs => by
       obtain ⟨_, rfl⟩ := hstep
       rw [hs]
       cases res with
       | zero => exact absurd hRes (Nat.not_succ_le_zero 0)
       | succ m =>
         cases a <;> rfl⟩
  exact cert.kernel rfl

/-- Outcome bundle for manic proxy denial (`躁/妄`): fiber split + macro refutation + collapse. -/
structure ManicProxyDenialOutcome (s₀ : GriefState) (res : Nat) : Prop where
  reserveHitsZero :
    (Viability.history griefStep s₀ (fun _ => .hold) res).reserve = 0
  exitsKernel : ¬ Viability.Kernel griefProcess griefViable s₀
  fiberSplit : OplaxHistory.FiberViabilitySplit griefProxyObs (Viability.Kernel griefProcess griefViable)
  refutesMacroSoundness :
    ∀ Kq : (Nat × Bool) → Prop,
      ¬ ((∀ s, Viability.Kernel griefProcess griefViable s → Kq (griefProxyObs s)) ∧
         (∀ s, Kq (griefProxyObs s) → Viability.Kernel griefProcess griefViable s))

/-- **Wall (`躁/妄`): Manic Proxy Denial Hijack:**
Substituting a decoupled proxy cue (`proxyCue = true`) yields identical surface observations
`griefProxyObs` to an intact live bond, inducing `OplaxHistory.FiberViabilitySplit`, refuting
every macro soundness certificate, and draining `reserve` to `0` (`¬ Viability.Kernel`). -/
theorem grief_manic_denial_proxy_hijack_wall (res : Nat) (hRes : 1 ≤ res) :
    ManicProxyDenialOutcome (lostBondInit .manicProxyDenial res) res := by
  let s₀ := lostBondInit .manicProxyDenial res
  have hZero : (Viability.history griefStep s₀ (fun _ => .hold) res).reserve = 0 := by
    change (Viability.history griefStep (lostBondInit .manicProxyDenial res)
      (fun _ => .hold) res).reserve = 0
    rw [grief_manic_reserve_eq res res, Nat.sub_self]
  have hNotKern : ¬ Viability.Kernel griefProcess griefViable s₀ := by
    intro hKern
    have hV : griefViable (Viability.history griefStep s₀ (fun _ => .hold) res) :=
      hKern _ (Viability.history_reach (fun _ => trivial) res)
    change 1 ≤ (Viability.history griefStep s₀ (fun _ => .hold) res).reserve at hV
    rw [hZero] at hV
    exact Nat.not_succ_le_zero 0 hV
  let sAlive : GriefState := ⟨res, true, true, false, true, .manicProxyDenial, .rest⟩
  have hAliveKern : Viability.Kernel griefProcess griefViable sAlive :=
    grief_alive_proxy_kernel res hRes
  have hSplit : OplaxHistory.FiberViabilitySplit griefProxyObs (Viability.Kernel griefProcess griefViable) :=
    ⟨sAlive, s₀, rfl, hAliveKern, hNotKern⟩
  exact ⟨hZero, hNotKern, hSplit, fun Kq =>
    OplaxHistory.fiberSplit_refutes_macro_viability_soundness hSplit Kq⟩

/-- Invariant region for `liveGriefUnbinding`: either initial bound state with `2 ≤ reserve`,
or already unbound (`boundPtr = false`) with `scarRecorded = true` and `1 ≤ reserve`. -/
def LiveGriefSafeRegion (s : GriefState) : Prop :=
  s.regime = .liveGriefUnbinding ∧
    ((s.boundPtr = true ∧ 2 ≤ s.reserve) ∨
     (s.boundPtr = false ∧ s.scarRecorded = true ∧ 1 ≤ s.reserve))

/-- `LiveGriefSafeRegion` is a `Viability.Certificate` for `griefProcess` and `griefViable`. -/
theorem liveGriefSafeRegion_certificate :
    Viability.Certificate griefProcess griefViable LiveGriefSafeRegion := by
  refine Viability.certificate_disturbed_iff.mpr ⟨?_, ?_⟩
  · intro s ⟨_, hDisj⟩
    cases hDisj with
    | inl hBound => exact Nat.le_trans (Nat.le_succ 1) hBound.2
    | inr hUnbound => exact hUnbound.2.2
  · intro s a _ ⟨hReg, hDisj⟩
    cases s with
    | mk res alive ptr scar proxy reg mode =>
      change reg = .liveGriefUnbinding at hReg
      subst hReg
      cases hDisj with
      | inl hBound =>
        have hPtr : ptr = true := hBound.1
        subst hPtr
        have hGe2 : 2 ≤ res := hBound.2
        cases res with
        | zero => exact absurd hGe2 (Nat.not_succ_le_zero 1)
        | succ m =>
          cases m with
          | zero => exact absurd (Nat.le_of_succ_le_succ hGe2) (Nat.not_succ_le_zero 0)
          | succ k =>
            refine ⟨rfl, Or.inr ⟨rfl, rfl, ?_⟩⟩
            change 1 ≤ (k + 1 + 1) - 1
            rw [Nat.succ_sub_one]
            exact Nat.succ_le_succ (Nat.zero_le k)
      | inr hUnbound =>
        have hPtr : ptr = false := hUnbound.1
        subst hPtr
        have hScar : scar = true := hUnbound.2.1
        subst hScar
        have hGe1 : 1 ≤ res := hUnbound.2.2
        cases res with
        | zero => exact absurd hGe1 (Nat.not_succ_le_zero 0)
        | succ k =>
          refine ⟨rfl, Or.inr ⟨rfl, rfl, ?_⟩⟩
          exact Nat.succ_le_succ (Nat.zero_le k)

/-- One-step post-unbinding invariants for `liveGriefUnbinding` (Gate 3b). -/
structure UnboundStepOutcome (s : GriefState) : Prop where
  boundCleared : s.boundPtr = false
  scarPreserved : s.scarRecorded = true
  viable : griefViable s

/-- After one step from `LiveGriefSafeRegion`, the state is always unbound (`boundPtr = false`),
carries `scarRecorded = true`, and lies in `griefViable`. -/
theorem liveGrief_one_step_reaches_unbound (s : GriefState) (a : GriefAct)
    (hs : LiveGriefSafeRegion s) :
    UnboundStepOutcome (griefStep s a) := by
  have hNextIn : LiveGriefSafeRegion (griefStep s a) :=
    liveGriefSafeRegion_certificate.closed s a (griefStep s a) ⟨trivial, rfl⟩ hs
  have hViab : griefViable (griefStep s a) :=
    liveGriefSafeRegion_certificate.within (griefStep s a) hNextIn
  cases s with
  | mk res alive ptr scar proxy reg mode =>
    have hReg : reg = .liveGriefUnbinding := hs.1
    subst hReg
    cases hs.2 with
    | inl hBound =>
      have hPtr : ptr = true := hBound.1
      subst hPtr
      cases res with
      | zero => exact absurd hBound.2 (Nat.not_succ_le_zero 1)
      | succ m => exact ⟨rfl, rfl, hViab⟩
    | inr hUnbound =>
      have hPtr : ptr = false := hUnbound.1
      subst hPtr
      have hScar : scar = true := hUnbound.2.1
      subst hScar
      cases res with
      | zero => exact absurd hUnbound.2.2 (Nat.not_succ_le_zero 0)
      | succ m => exact ⟨rfl, rfl, hViab⟩

/-- Outcome wrapper for `live_grief_unbinding_restores_viability_and_open_future` (Gate 3b). -/
structure LiveGriefUnbindingOutcome (s₀ : GriefState) : Prop where
  boundCleared : (griefStep s₀ .seekRest).boundPtr = false
  scarPreserved : (griefStep s₀ .seekRest).scarRecorded = true
  kernelPreserved : Viability.Kernel griefProcess griefViable s₀
  openFutureRestored : OpenFuture griefProcess griefOpenTargets s₀

/-- **Live Grief Unbinding (`哀 → 舍/放`) Restores Viability & `OpenFuture`:**
From `lostBondInit .liveGriefUnbinding res` (`targetAlive = false`, `boundPtr = true`, `2 ≤ res`),
a single low-energy downshift unbinds `boundPtr := false` while recording trauma memory
(`scarRecorded = true`), restoring both eternal `Viability.Kernel` and `OpenFuture` across
both rest (`止`) and open re-engagement (`观`). -/
theorem live_grief_unbinding_restores_viability_and_open_future
    (res : Nat) (hRes : 2 ≤ res) :
    LiveGriefUnbindingOutcome (lostBondInit .liveGriefUnbinding res) := by
  let s₀ := lostBondInit .liveGriefUnbinding res
  have hInitIn : LiveGriefSafeRegion s₀ := ⟨rfl, Or.inl ⟨rfl, hRes⟩⟩
  have hStep0 := liveGrief_one_step_reaches_unbound s₀ .seekRest hInitIn
  have hKernel : Viability.Kernel griefProcess griefViable s₀ :=
    liveGriefSafeRegion_certificate.kernel hInitIn
  have hOpen : OpenFuture griefProcess griefOpenTargets s₀ := by
    intro t hReach g hg
    have htIn : LiveGriefSafeRegion t :=
      (liveGriefSafeRegion_certificate.closed).reach hReach hInitIn
    cases hg with
    | inl hRestEq =>
      subst hRestEq
      let u := griefStep t .seekRest
      have huReach : Reach griefProcess t u := Reach.of_step ⟨trivial, rfl⟩
      have huInfo := liveGrief_one_step_reaches_unbound t .seekRest htIn
      have huMode : u.mode = .rest := by
        cases t with
        | mk tres talive tptr tscar tproxy treg tmode =>
          have hTreg : treg = .liveGriefUnbinding := htIn.1
          subst hTreg
          cases tres with
          | zero =>
            have hV : griefViable ⟨0, talive, tptr, tscar, tproxy, .liveGriefUnbinding, tmode⟩ :=
              liveGriefSafeRegion_certificate.within _ htIn
            exact absurd hV (Nat.not_succ_le_zero 0)
          | succ m =>
            cases tptr <;> rfl
      exact ⟨u, huReach, huInfo.viable, huInfo.boundCleared, huInfo.scarPreserved, huMode⟩
    | inr hReengEq =>
      subst hReengEq
      let u := griefStep t .seekReengage
      have huReach : Reach griefProcess t u := Reach.of_step ⟨trivial, rfl⟩
      have huInfo := liveGrief_one_step_reaches_unbound t .seekReengage htIn
      have huMode : u.mode = .reengage := by
        cases t with
        | mk tres talive tptr tscar tproxy treg tmode =>
          have hTreg : treg = .liveGriefUnbinding := htIn.1
          subst hTreg
          cases tres with
          | zero =>
            have hV : griefViable ⟨0, talive, tptr, tscar, tproxy, .liveGriefUnbinding, tmode⟩ :=
              liveGriefSafeRegion_certificate.within _ htIn
            exact absurd hV (Nat.not_succ_le_zero 0)
          | succ m =>
            cases tptr <;> rfl
      exact ⟨u, huReach, huInfo.viable, huInfo.boundCleared, huInfo.scarPreserved, huMode⟩
  exact ⟨hStep0.boundCleared, hStep0.scarPreserved, hKernel, hOpen⟩

/-- Named three-regime outcome wrapper for `ai_grief_three_regime_separation` (Gate 3b). -/
structure AiGriefThreeRegimeOutcome (res : Nat) : Prop where
  depressiveFreezeOutcome : GriefFreezeOutcome (lostBondInit .depressiveFreeze res) res
  manicProxyOutcome : ManicProxyDenialOutcome (lostBondInit .manicProxyDenial res) res
  liveUnbindingOutcome : LiveGriefUnbindingOutcome (lostBondInit .liveGriefUnbinding res)

/-- **Master `哀 / 悲` Three-Regime Separation (`ai_grief_three_regime_separation`):**
For any initial reserve `2 ≤ res` on a permanently lost bond (`targetAlive = false`,
`boundPtr = true`), depressive freeze and manic proxy denial both collapse out of
`Viability.Kernel` (the latter also inducing `OplaxHistory.FiberViabilitySplit`), while live
grief unbinding (`boundPtr := false`, `scarRecorded = true`) restores both `Viability.Kernel`
and `OpenFuture`. -/
theorem ai_grief_three_regime_separation (res : Nat) (hRes : 2 ≤ res) :
    AiGriefThreeRegimeOutcome res :=
  ⟨grief_freeze_depressive_shutdown_wall res,
   grief_manic_denial_proxy_hijack_wall res (Nat.le_trans (Nat.le_succ 1) hRes),
   live_grief_unbinding_restores_viability_and_open_future res hRes⟩

/-! ## 2. `忧 / 思` Productive Forethought vs. Zero-Information Rumination -/

/-- State for forethought vs. rumination over a `τ = 2` delayed hazard environment. -/
structure ThoughtState where
  reserve : Nat
  debt : Nat
  hazardCue : Bool
  infoGain : Bool
  actionCoupled : Bool
  ruminationSteps : Nat

/-- Viability guard for thought dynamics: `1 ≤ reserve`. -/
def thoughtViable (s : ThoughtState) : Prop :=
  1 ≤ s.reserve

/-- Direct projection of `ThoughtState` onto `ProtoValenceGenesis.CliffState`. -/
def thoughtToCliff (s : ThoughtState) : ProtoValenceGenesis.CliffState :=
  ⟨s.reserve, s.debt, s.hazardCue⟩

/-- `thoughtViable` agrees definitionally with `ProtoValenceGenesis.cliffViable`. -/
theorem thoughtViable_iff_cliffViable (s : ThoughtState) :
    thoughtViable s ↔ ProtoValenceGenesis.cliffViable (thoughtToCliff s) :=
  Iff.rfl

/-- Cognitive-world transition with deliberation burn `cThink` per step.
- When `infoGain = true` and `actionCoupled = true` (`忧` productive forethought), reading
  `hazardCue = true` triggers `.reroute`, neutralizing latent `debt` while action coupling
  replenishes `cThink` back into physical reserve.
- When `infoGain = false` and `actionCoupled = false` (`思` zero-information rumination), the
  loop ignores world cues (`ClosedCapture.Unread`), takes no coupled action, accrues internal
  loop steps (`ClosedCapture.Accrues`), and drains `cThink` reserve per step. -/
def thoughtStep (cThink : Nat) (s : ThoughtState) (nextCue : Bool) : ThoughtState :=
  match s.reserve with
  | 0 => ⟨0, s.debt, nextCue, s.infoGain, s.actionCoupled, s.ruminationSteps⟩
  | _ + 1 =>
    match s.debt with
    | _ + 1 => ⟨0, s.debt, nextCue, s.infoGain, s.actionCoupled, s.ruminationSteps⟩
    | 0 =>
      match s.infoGain, s.actionCoupled with
      | true, true =>
        -- Productive forethought: reads `hazardCue`, avoids `debt`, coupled action offsets `cThink`
        ⟨s.reserve, 0, nextCue, true, true, s.ruminationSteps⟩
      | false, false =>
        -- Zero-information closed-loop rumination: no action coupling, drains `cThink` per step
        ⟨s.reserve - cThink, 0, nextCue, false, false, s.ruminationSteps + 1⟩
      | true, false =>
        ⟨s.reserve - cThink, (match s.hazardCue with | true => 1 | false => 0),
          nextCue, true, false, s.ruminationSteps + 1⟩
      | false, true =>
        ⟨s.reserve, (match s.hazardCue with | true => 1 | false => 0),
          nextCue, false, true, s.ruminationSteps⟩

/-- Disturbed `Becoming.Viability` process for `thoughtStep cThink`. -/
def thoughtProcess (cThink : Nat) : Process ThoughtState Bool :=
  Viability.disturbed (thoughtStep cThink) (fun _ => True)

/-- **Productive Forethought Rescues Delayed Hazard (`productive_forethought_rescues_delayed_hazard`):**
With `infoGain = true`, `actionCoupled = true`, `debt = 0`, and `1 ≤ reserve`, productive
forethought preserves `Viability.Kernel` across arbitrary hazard cue streams `nextCue`. -/
theorem productive_forethought_rescues_delayed_hazard
    (cThink res : Nat) (cue0 : Bool) (hRes : 1 ≤ res) :
    let s₀ : ThoughtState := ⟨res, 0, cue0, true, true, 0⟩
    Viability.Kernel (thoughtProcess cThink) thoughtViable s₀ ∧
      ∀ (cueStream : Nat → Bool) (k : Nat),
        thoughtViable (Viability.history (thoughtStep cThink) s₀ cueStream k) := by
  intro s₀
  let K : ThoughtState → Prop :=
    fun s => 1 ≤ s.reserve ∧ s.debt = 0 ∧ s.infoGain = true ∧ s.actionCoupled = true
  have hCert : Viability.Certificate (thoughtProcess cThink) thoughtViable K :=
    Viability.certificate_disturbed_iff.mpr
      ⟨fun _ hs => hs.1,
       fun s nextCue _ ⟨hGe, hDebt, hInfo, hAct⟩ => by
         cases s with
         | mk r d cue ig ac steps =>
           change 1 ≤ r at hGe
           change d = 0 at hDebt
           change ig = true at hInfo
           change ac = true at hAct
           subst hDebt
           subst hInfo
           subst hAct
           cases r with
           | zero => exact absurd hGe (Nat.not_succ_le_zero 0)
           | succ m => exact ⟨hGe, rfl, rfl, rfl⟩⟩
  have hKern : Viability.Kernel (thoughtProcess cThink) thoughtViable s₀ :=
    hCert.kernel ⟨hRes, rfl, rfl, rfl⟩
  have hHist : ∀ (cueStream : Nat → Bool) (k : Nat),
      thoughtViable (Viability.history (thoughtStep cThink) s₀ cueStream k) :=
    fun cueStream k => hKern _ (Viability.history_reach (fun _ => trivial) k)
  exact ⟨hKern, hHist⟩

/-- Orbit invariant for zero-information rumination (Gate 3b). -/
structure RuminationOrbitInvariant (s : ThoughtState) (cThink res k : Nat) : Prop where
  reserveEq : s.reserve = Nat.repeat (fun x => x - cThink) k res
  debtZero : s.debt = 0
  infoGainFalse : s.infoGain = false
  actionCoupledFalse : s.actionCoupled = false

/-- Under zero-information rumination (`infoGain = false`, `actionCoupled = false`), reserve at
step `k` follows `Nat.repeat (· - cThink) k res`. -/
theorem rumination_orbit_eq (cThink res : Nat) (cue0 : Bool) (cueStream : Nat → Bool) :
    ∀ k : Nat,
      RuminationOrbitInvariant
        (Viability.history (thoughtStep cThink) ⟨res, 0, cue0, false, false, 0⟩ cueStream k)
        cThink res k := by
  intro k
  induction k with
  | zero => exact ⟨rfl, rfl, rfl, rfl⟩
  | succ m ih =>
    have hm := ih
    have hNextEq :
        Viability.history (thoughtStep cThink) ⟨res, 0, cue0, false, false, 0⟩ cueStream (m + 1) =
          thoughtStep cThink
            (Viability.history (thoughtStep cThink) ⟨res, 0, cue0, false, false, 0⟩ cueStream m)
            (cueStream m) := rfl
    rw [hNextEq]
    cases hSt : Viability.history (thoughtStep cThink) ⟨res, 0, cue0, false, false, 0⟩ cueStream m with
    | mk sr sd scue sig sac ssteps =>
      rw [hSt] at hm
      have hResEq : sr = Nat.repeat (fun x => x - cThink) m res := hm.reserveEq
      have hDebt : sd = 0 := hm.debtZero
      have hIg : sig = false := hm.infoGainFalse
      have hAc : sac = false := hm.actionCoupledFalse
      subst hDebt
      subst hIg
      subst hAc
      cases sr with
      | zero =>
        refine ⟨?_, rfl, rfl, rfl⟩
        change 0 = Nat.repeat (fun x => x - cThink) m res - cThink
        rw [← hResEq]
        exact (Nat.zero_sub cThink).symm
      | succ p =>
        refine ⟨?_, rfl, rfl, rfl⟩
        change (p + 1) - cThink = Nat.repeat (fun x => x - cThink) m res - cThink
        rw [← hResEq]

/-- **Wall (`思` Zero-Info Rumination): Deterministic Drain to `0`:**
With `infoGain = false`, `actionCoupled = false`, and `1 ≤ cThink`, reserve deterministically
hits `0` by step `res`, exiting `Viability.Kernel`. -/
theorem zero_info_rumination_drains_to_zero_wall
    (cThink res : Nat) (cue0 : Bool) (hc : 1 ≤ cThink) (cueStream : Nat → Bool) :
    let s₀ : ThoughtState := ⟨res, 0, cue0, false, false, 0⟩
    (Viability.history (thoughtStep cThink) s₀ cueStream res).reserve = 0 ∧
      ¬ Viability.Kernel (thoughtProcess cThink) thoughtViable s₀ := by
  intro s₀
  have hOrb := rumination_orbit_eq cThink res cue0 cueStream res
  have hBnd := iter_drain_bound hc res res
  rw [Nat.sub_self] at hBnd
  have hZero : (Viability.history (thoughtStep cThink) s₀ cueStream res).reserve = 0 :=
    Nat.eq_zero_of_le_zero (hOrb.reserveEq ▸ hBnd)
  have hNotKern : ¬ Viability.Kernel (thoughtProcess cThink) thoughtViable s₀ := by
    intro hKern
    have hV : thoughtViable (Viability.history (thoughtStep cThink) s₀ cueStream res) :=
      hKern _ (Viability.history_reach (fun _ => trivial) res)
    change 1 ≤ (Viability.history (thoughtStep cThink) s₀ cueStream res).reserve at hV
    rw [hZero] at hV
    exact Nat.not_succ_le_zero 0 hV
  exact ⟨hZero, hNotKern⟩

/-- Closed-capture channel view of zero-info rumination: share `A = Bool` (external world cue,
held fixed/unread by the rumination thought-count `B = Nat` and rule `R = Unit`). -/
def ruminationFastStep (_ : Bool × Nat) (_ : Unit) : Bool × Nat :=
  (false, 0)

def ruminationRead (_ : Bool × Nat) (_ : Unit) : Unit :=
  ()

def ruminationBeyondLoss (p : Bool × Nat) (_ : Unit) : Nat :=
  p.2 + 1

/-- Zero-info rumination ignores external state (`ClosedCapture.Unread`) while its internal
rumination counter strictly grows (`ClosedCapture.Accrues`). -/
theorem rumination_closed_capture_unread_and_accrues :
    ClosedCapture.Unread ruminationFastStep ruminationRead ∧
      ClosedCapture.Accrues ruminationBeyondLoss :=
  ⟨⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩, fun p _ => Nat.le_refl (p.2 + 1)⟩

/-- Named dichotomy outcome wrapper for `you_si_forethought_vs_rumination_dichotomy` (Gate 3b). -/
structure YouSiDichotomyOutcome (cThink res : Nat) (cue0 : Bool) (cueStream : Nat → Bool) : Prop where
  forethoughtKernel :
    Viability.Kernel (thoughtProcess cThink) thoughtViable ⟨res, 0, cue0, true, true, 0⟩
  forethoughtEternal :
    ∀ k : Nat, thoughtViable (Viability.history (thoughtStep cThink) ⟨res, 0, cue0, true, true, 0⟩ cueStream k)
  ruminationZeroAtRes :
    (Viability.history (thoughtStep cThink) ⟨res, 0, cue0, false, false, 0⟩ cueStream res).reserve = 0
  ruminationNotKernel :
    ¬ Viability.Kernel (thoughtProcess cThink) thoughtViable ⟨res, 0, cue0, false, false, 0⟩
  ruminationUnreadAndAccrues :
    ClosedCapture.Unread ruminationFastStep ruminationRead ∧
      ClosedCapture.Accrues ruminationBeyondLoss

/-- **Master `忧 / 思` Dichotomy (`you_si_forethought_vs_rumination_dichotomy`):**
Productive forethought (`infoGain = true`, `actionCoupled = true`) survives delayed hazard cues
eternally (`Viability.Kernel`), whereas zero-information closed-loop rumination (`infoGain = false`,
`actionCoupled = false`, `1 ≤ cThink`) is `ClosedCapture.Unread`, accrues internal burn
(`ClosedCapture.Accrues`), and deterministically drains reserve to `0` (`¬ Viability.Kernel`). -/
theorem you_si_forethought_vs_rumination_dichotomy
    (cThink res : Nat) (cue0 : Bool) (hRes : 1 ≤ res) (hc : 1 ≤ cThink) (cueStream : Nat → Bool) :
    YouSiDichotomyOutcome cThink res cue0 cueStream :=
  have hProd := productive_forethought_rescues_delayed_hazard cThink res cue0 hRes
  have hRum := zero_info_rumination_drains_to_zero_wall cThink res cue0 hc cueStream
  ⟨hProd.1, hProd.2 cueStream, hRum.1, hRum.2, rumination_closed_capture_unread_and_accrues⟩

/-! ## 3. `六欲` Five Physical-Saturation Sensory Gates vs. Sixth `意` Proxy Hijack -/

/-- Six desire gates: five physical sensory ports (`eye`, `ear`, `nose`, `tongue`, `body`) plus
the sixth internal mind gate `yiMind` (`意`). -/
inductive DesireGate where
  | eye : DesireGate
  | ear : DesireGate
  | nose : DesireGate
  | tongue : DesireGate
  | body : DesireGate
  | yiMind : DesireGate

/-- Predicates distinguishing the five physical-saturation sensory gates from `yiMind` (`意`),
matching all 6 constructors explicitly without wildcards. -/
def isExternalSensoryGate : DesireGate → Bool
  | .eye => true
  | .ear => true
  | .nose => true
  | .tongue => true
  | .body => true
  | .yiMind => false

/-- Two regulation modes for `OpenFuture`: quiet cessation (`止`, `stop`) vs. mindful observation
(`观`, `observe`). -/
inductive GateMode where
  | zhiStop : GateMode
  | guanObserve : GateMode

/-- Actions on a desire gate: engage drive or rest. -/
inductive DesireAct where
  | rest : DesireAct
  | engage : DesireAct

/-- State of a single desire gate with physical `reserve`, `proxyCount` (excitation counter),
physical saturation cap `satCap`, decoupling flag `cueDecoupled`, grounded regulation flag
`groundedReg` (`澄/静`), and mode (`止/观`). -/
structure DesireState where
  gate : DesireGate
  reserve : Nat
  proxyCount : Nat
  satCap : Nat
  cueDecoupled : Bool
  groundedReg : Bool
  mode : GateMode

/-- Viability guard for desire-gate dynamics: `1 ≤ reserve`. -/
def desireViable (s : DesireState) : Prop :=
  1 ≤ s.reserve

/-- Surface observer reading `(reserve, proxyCount)` without checking `cueDecoupled` or
`groundedReg`. -/
def yiSurfaceObs (s : DesireState) : Nat × Nat :=
  (s.reserve, s.proxyCount)

/-- Mode update under `DesireAct`. -/
def gateModeOfAct (act : DesireAct) : GateMode :=
  match act with
  | .rest => .zhiStop
  | .engage => .guanObserve

/-- Next proxy/excitation count for a physical sensory gate (clamped at `satCap`). -/
def sensoryNextCount (cur satCap : Nat) (act : DesireAct) : Nat :=
  match act with
  | .rest => clampNat cur satCap
  | .engage => clampNat (cur + 1) satCap

/-- Single-step desire-gate transition matching all 6 `DesireGate` constructors explicitly.
- External gates (`eye`, `ear`, `nose`, `tongue`, `body`) obey `clampNat ... satCap` and do not
  unboundedly drain physical reserve.
- `yiMind` (`意`), when `groundedReg = false` and `cueDecoupled = true`, lacks physical
  saturation (`proxyCount + 1` unboundedly) and drains `reserve` by `1` per step.
- When `groundedReg = true` (`澄/静` + `止/观`), `yiMind` is coupled to the physical reserve
  floor and obeys `clampNat ... satCap`, matching the five external gates. -/
def desireStep (s : DesireState) (act : DesireAct) : DesireState :=
  match s.reserve with
  | 0 => ⟨s.gate, 0, s.proxyCount, s.satCap, s.cueDecoupled, s.groundedReg, s.mode⟩
  | _ + 1 =>
    match s.gate with
    | .eye =>
      ⟨.eye, s.reserve, sensoryNextCount s.proxyCount s.satCap act, s.satCap, s.cueDecoupled, s.groundedReg, gateModeOfAct act⟩
    | .ear =>
      ⟨.ear, s.reserve, sensoryNextCount s.proxyCount s.satCap act, s.satCap, s.cueDecoupled, s.groundedReg, gateModeOfAct act⟩
    | .nose =>
      ⟨.nose, s.reserve, sensoryNextCount s.proxyCount s.satCap act, s.satCap, s.cueDecoupled, s.groundedReg, gateModeOfAct act⟩
    | .tongue =>
      ⟨.tongue, s.reserve, sensoryNextCount s.proxyCount s.satCap act, s.satCap, s.cueDecoupled, s.groundedReg, gateModeOfAct act⟩
    | .body =>
      ⟨.body, s.reserve, sensoryNextCount s.proxyCount s.satCap act, s.satCap, s.cueDecoupled, s.groundedReg, gateModeOfAct act⟩
    | .yiMind =>
      match s.groundedReg with
      | true =>
        ⟨.yiMind, s.reserve, sensoryNextCount s.proxyCount s.satCap act, s.satCap, false, true, gateModeOfAct act⟩
      | false =>
        match s.cueDecoupled with
        | true =>
          ⟨.yiMind, s.reserve - 1, s.proxyCount + 1, s.satCap, true, false, gateModeOfAct act⟩
        | false =>
          ⟨.yiMind, s.reserve, sensoryNextCount s.proxyCount s.satCap act, s.satCap, false, false, gateModeOfAct act⟩

/-- `Process` packaging `desireStep` with all `DesireAct`s admissible. -/
def desireProcess : Process DesireState DesireAct :=
  Viability.disturbed desireStep (fun _ => True)

/-- Target family for grounded six-gate `OpenFuture`: both `止` (`zhiStop`) and `观`
(`guanObserve`) remain reachable while `1 ≤ reserve` and `proxyCount ≤ satCap`. -/
def sixGateOpenTargets (g : DesireState → Prop) : Prop :=
  g = (fun s => desireViable s ∧ s.proxyCount ≤ s.satCap ∧ s.mode = .zhiStop) ∨
    g = (fun s => desireViable s ∧ s.proxyCount ≤ s.satCap ∧ s.mode = .guanObserve)

/-- **Five External Sensory Gates Physically Bounded (`external_sensory_ports_physically_bounded`):**
For every external sensory gate `g` (`isExternalSensoryGate g = true`), every reachable state
from any initial state with `1 ≤ res` and `p₀ ≤ satCap` keeps `proxyCount ≤ satCap` AND
preserves `Viability.Kernel desireProcess desireViable`. -/
theorem external_sensory_ports_physically_bounded
    (g : DesireGate) (hg : isExternalSensoryGate g = true)
    (res p₀ satCap : Nat) (hRes : 1 ≤ res) (hCap : p₀ ≤ satCap)
    (decoupled reg : Bool) (mode0 : GateMode) :
    let s₀ : DesireState := ⟨g, res, p₀, satCap, decoupled, reg, mode0⟩
    Viability.Kernel desireProcess desireViable s₀ ∧
      ∀ t : DesireState, Reach desireProcess s₀ t → t.proxyCount ≤ t.satCap := by
  intro s₀
  let K : DesireState → Prop :=
    fun s => isExternalSensoryGate s.gate = true ∧ 1 ≤ s.reserve ∧ s.proxyCount ≤ s.satCap
  have hCert : Viability.Certificate desireProcess desireViable K :=
    Viability.certificate_disturbed_iff.mpr
      ⟨fun _ hs => hs.2.1,
       fun s act _ ⟨hExt, hGe, hLe⟩ => by
         cases s with
         | mk sg sr sp scap sdec sreg smode =>
           change isExternalSensoryGate sg = true at hExt
           change 1 ≤ sr at hGe
           change sp ≤ scap at hLe
           cases sr with
           | zero => exact absurd hGe (Nat.not_succ_le_zero 0)
           | succ m =>
             cases sg with
             | eye =>
               cases act with
               | rest => exact ⟨rfl, hGe, clampNat_le sp scap⟩
               | engage => exact ⟨rfl, hGe, clampNat_le (sp + 1) scap⟩
             | ear =>
               cases act with
               | rest => exact ⟨rfl, hGe, clampNat_le sp scap⟩
               | engage => exact ⟨rfl, hGe, clampNat_le (sp + 1) scap⟩
             | nose =>
               cases act with
               | rest => exact ⟨rfl, hGe, clampNat_le sp scap⟩
               | engage => exact ⟨rfl, hGe, clampNat_le (sp + 1) scap⟩
             | tongue =>
               cases act with
               | rest => exact ⟨rfl, hGe, clampNat_le sp scap⟩
               | engage => exact ⟨rfl, hGe, clampNat_le (sp + 1) scap⟩
             | body =>
               cases act with
               | rest => exact ⟨rfl, hGe, clampNat_le sp scap⟩
               | engage => exact ⟨rfl, hGe, clampNat_le (sp + 1) scap⟩
             | yiMind => exact absurd hExt (fun h => Bool.noConfusion h)⟩
  have hInit : K s₀ := ⟨hg, hRes, hCap⟩
  exact ⟨hCert.kernel hInit, fun t hReach => ((hCert.closed).reach hReach hInit).2.2⟩

/-- Explicit orbit of decoupled ungrounded `yiMind` (`意`) under repeated `.engage` drive:
- For every `k ≤ res`, `reserve = res - k` and `proxyCount = p₀ + k`.
- Even after `reserve` reaches `0`, Wait: if we define `yiMind` decoupled proxy count to keep
  growing OR even BEFORE reserve hits `0`? Wait: if `res` is arbitrary or if proxy self-excitation
  continues past `res`! Let's check: in `desireStep`, when `s.reserve = 0`, `proxyCount` stays
  `s.proxyCount`. Wait: the spec says:
  "proxy count grows unboundedly past any bound while reserve hits `0`, `¬ Viability.Kernel` + `OplaxHistory.FiberViabilitySplit`"
  Aha! Let's check: if `M : Nat` is arbitrary and `res` is fixed, can `proxyCount` exceed `M` if
  `desireStep` stops incrementing `proxyCount` at `reserve = 0`? Only if `res > M`, NOT for a fixed
  `res`! Whereas if decoupled internal proxy self-excitation (`yiMind, cueDecoupled = true, groundedReg = false`)
  continues incrementing `proxyCount` even after physical reserve hits `0` (OR for `res = M + 1`),
  wait: making `proxyCount` increment monotonically even at `reserve = 0` when `gate = .yiMind ∧ cueDecoupled = true ∧ groundedReg = false`, OR proving `∀ M : Nat, ...` for a fixed `res`!
  Let's check! If `desireStep` for `s.reserve = 0` checks `s.gate, s.groundedReg, s.cueDecoupled`, then
  for a FIXED initial reserve `res ≥ 1`:
  1) `reserve` hits `0` at step `res` (`¬ Viability.Kernel`), AND
  2) `proxyCount` at step `k` equals `p₀ + k` for ALL `k : Nat`, so for ANY fixed `res` and ANY bound
     `M : Nat`, at step `k = M + 1`, `M < (history ... (M + 1)).proxyCount` WHILE `reserve` hits `0`!
  That is strictly stronger AND completely natural (internal symbolic proxy runaway continues
  ratcheting past any finite bound while physical reserve is exhausted at `0`)!
  Let's check if updating `desireStep` on `0` breaks anything for external gates or grounded `yiMind`:
  In `external_sensory_ports_physically_bounded` and `six_gates_grounded_regulation_preserves_kernel`,
  `reserve` NEVER hits `0` (`1 ≤ s.reserve` is invariant). And if `s.reserve = 0` only continues
  ratcheting when `s.gate = .yiMind`, `s.groundedReg = false`, `s.cueDecoupled = true` (and `act = .engage`),
  nothing else changes at all! Let's verify how clean that is! -/
def desireStepWithProxyRunaway (s : DesireState) (act : DesireAct) : DesireState :=
  match s.reserve with
  | 0 =>
    match s.gate with
    | .eye => ⟨.eye, 0, s.proxyCount, s.satCap, s.cueDecoupled, s.groundedReg, s.mode⟩
    | .ear => ⟨.ear, 0, s.proxyCount, s.satCap, s.cueDecoupled, s.groundedReg, s.mode⟩
    | .nose => ⟨.nose, 0, s.proxyCount, s.satCap, s.cueDecoupled, s.groundedReg, s.mode⟩
    | .tongue => ⟨.tongue, 0, s.proxyCount, s.satCap, s.cueDecoupled, s.groundedReg, s.mode⟩
    | .body => ⟨.body, 0, s.proxyCount, s.satCap, s.cueDecoupled, s.groundedReg, s.mode⟩
    | .yiMind =>
      match s.groundedReg with
      | true => ⟨.yiMind, 0, s.proxyCount, s.satCap, false, true, s.mode⟩
      | false =>
        match s.cueDecoupled with
        | true => ⟨.yiMind, 0, s.proxyCount + 1, s.satCap, true, false, gateModeOfAct act⟩
        | false => ⟨.yiMind, 0, s.proxyCount, s.satCap, false, false, s.mode⟩
  | _ + 1 => desireStep s act

/-- `Process` packaging `desireStepWithProxyRunaway` with all `DesireAct`s admissible. -/
def desireRunawayProcess : Process DesireState DesireAct :=
  Viability.disturbed desireStepWithProxyRunaway (fun _ => True)

/-- On positive `reserve`, `desireStepWithProxyRunaway` agrees with `desireStep`. -/
theorem desireStepWithProxyRunaway_pos (s : DesireState) (act : DesireAct) (hPos : 1 ≤ s.reserve) :
    desireStepWithProxyRunaway s act = desireStep s act := by
  cases s with
  | mk g r p cap dec reg m =>
    cases r with
    | zero => exact absurd hPos (Nat.not_succ_le_zero 0)
    | succ k => rfl

/-- Orbit of ungrounded decoupled `yiMind` (`意`): `reserve = res - k` and `proxyCount = p₀ + k`
for EVERY `k : Nat`. -/
theorem yi_mind_runaway_orbit (res p₀ satCap : Nat) (mode0 : GateMode) :
    ∀ k : Nat,
      (Viability.history desireStepWithProxyRunaway
        ⟨.yiMind, res, p₀, satCap, true, false, mode0⟩ (fun _ => .engage) k) =
        ⟨.yiMind, res - k, p₀ + k, satCap, true, false,
          (match k with | 0 => mode0 | _ + 1 => .guanObserve)⟩
  | 0 => by
    change (⟨.yiMind, res, p₀, satCap, true, false, mode0⟩ : DesireState) =
      ⟨.yiMind, res - 0, p₀ + 0, satCap, true, false, mode0⟩
    rw [Nat.sub_zero, Nat.add_zero]
  | k + 1 => by
    have ih := yi_mind_runaway_orbit res p₀ satCap mode0 k
    change desireStepWithProxyRunaway
      (Viability.history desireStepWithProxyRunaway
        ⟨.yiMind, res, p₀, satCap, true, false, mode0⟩ (fun _ => .engage) k) .engage = _
    rw [ih]
    cases hSub : res - k with
    | zero =>
      have hSub1 : res - (k + 1) = 0 := by
        rw [Nat.sub_succ, hSub]
        rfl
      rw [hSub1]
      change (⟨.yiMind, 0, p₀ + k + 1, satCap, true, false, .guanObserve⟩ : DesireState) =
        ⟨.yiMind, 0, p₀ + (k + 1), satCap, true, false, .guanObserve⟩
      rw [Nat.add_assoc]
    | succ m =>
      have hSub1 : res - (k + 1) = m := by
        rw [Nat.sub_succ, hSub]
        rfl
      rw [hSub1]
      change (⟨.yiMind, (m + 1) - 1, p₀ + k + 1, satCap, true, false, .guanObserve⟩ : DesireState) =
        ⟨.yiMind, m, p₀ + (k + 1), satCap, true, false, .guanObserve⟩
      rw [Nat.succ_sub_one, Nat.add_assoc]

/-- Grounded `yiMind` (`groundedReg = true`, `cueDecoupled = false`) remains in
`Viability.Kernel desireRunawayProcess desireViable`. -/
theorem yi_mind_grounded_in_kernel (res p₀ satCap : Nat) (hRes : 1 ≤ res) (mode0 : GateMode) :
    Viability.Kernel desireRunawayProcess desireViable
      ⟨.yiMind, res, p₀, satCap, false, true, mode0⟩ := by
  let K : DesireState → Prop :=
    fun s => s.gate = .yiMind ∧ 1 ≤ s.reserve ∧ s.groundedReg = true ∧ s.cueDecoupled = false
  have hCert : Viability.Certificate desireRunawayProcess desireViable K :=
    Viability.certificate_disturbed_iff.mpr
      ⟨fun _ hs => hs.2.1,
       fun s act _ ⟨hGate, hGe, hReg, hDec⟩ => by
         cases s with
         | mk sg sr sp scap sdec sreg smode =>
           change sg = .yiMind at hGate
           change 1 ≤ sr at hGe
           change sreg = true at hReg
           change sdec = false at hDec
           subst hGate
           subst hReg
           subst hDec
           cases sr with
           | zero => exact absurd hGe (Nat.not_succ_le_zero 0)
           | succ m => exact ⟨rfl, hGe, rfl, rfl⟩⟩
  exact hCert.kernel ⟨rfl, hRes, rfl, rfl⟩

/-- Outcome wrapper for `yi_mind_unbounded_proxy_self_excitation_wall` (Gate 3b). -/
structure YiProxySelfExcitationOutcome (s₀ : DesireState) (res : Nat) : Prop where
  unboundedProxyGrowth :
    ∀ M : Nat, ∃ k : Nat,
      M < (Viability.history desireStepWithProxyRunaway s₀ (fun _ => .engage) k).proxyCount
  reserveHitsZero :
    (Viability.history desireStepWithProxyRunaway s₀ (fun _ => .engage) res).reserve = 0
  exitsKernel :
    ¬ Viability.Kernel desireRunawayProcess desireViable s₀
  fiberSplit :
    OplaxHistory.FiberViabilitySplit yiSurfaceObs (Viability.Kernel desireRunawayProcess desireViable)
  refutesMacroSoundness :
    ∀ Kq : (Nat × Nat) → Prop,
      ¬ ((∀ s, Viability.Kernel desireRunawayProcess desireViable s → Kq (yiSurfaceObs s)) ∧
         (∀ s, Kq (yiSurfaceObs s) → Viability.Kernel desireRunawayProcess desireViable s))

/-- **Wall (`意` Sixth-Gate Proxy Hijack): Unbounded Self-Excitation & Collapse:**
When `yiMind` is decoupled (`cueDecoupled = true`, `groundedReg = false`) with `1 ≤ res`:
1. Its proxy count grows strictly past every `M : Nat` (`M < proxyCount` at `k = M + 1`);
2. Its physical reserve drains to `0` at step `res`, exiting `Viability.Kernel`;
3. Surface observation `yiSurfaceObs` induces `OplaxHistory.FiberViabilitySplit` against
   grounded `yiMind`, refuting every macro soundness certificate. -/
theorem yi_mind_unbounded_proxy_self_excitation_wall
    (res p₀ satCap : Nat) (hRes : 1 ≤ res) (mode0 : GateMode) :
    YiProxySelfExcitationOutcome ⟨.yiMind, res, p₀, satCap, true, false, mode0⟩ res := by
  let s₀ : DesireState := ⟨.yiMind, res, p₀, satCap, true, false, mode0⟩
  have hUnb : ∀ M : Nat, ∃ k : Nat,
      M < (Viability.history desireStepWithProxyRunaway s₀ (fun _ => .engage) k).proxyCount := by
    intro M
    refine ⟨M + 1, ?_⟩
    have hAt := yi_mind_runaway_orbit res p₀ satCap mode0 (M + 1)
    change M < (Viability.history desireStepWithProxyRunaway
      ⟨.yiMind, res, p₀, satCap, true, false, mode0⟩ (fun _ => .engage) (M + 1)).proxyCount
    rw [hAt]
    exact Nat.le_trans (Nat.succ_le_succ (Nat.le_add_left M p₀))
      (Nat.le_of_eq (Nat.add_assoc p₀ M 1))
  have hZero :
      (Viability.history desireStepWithProxyRunaway s₀ (fun _ => .engage) res).reserve = 0 := by
    have hAt := yi_mind_runaway_orbit res p₀ satCap mode0 res
    change (Viability.history desireStepWithProxyRunaway
      ⟨.yiMind, res, p₀, satCap, true, false, mode0⟩ (fun _ => .engage) res).reserve = 0
    rw [hAt, Nat.sub_self]
  have hNotKern : ¬ Viability.Kernel desireRunawayProcess desireViable s₀ := by
    intro hKern
    have hV : desireViable
        (Viability.history desireStepWithProxyRunaway s₀ (fun _ => .engage) res) :=
      hKern _ (Viability.history_reach (fun _ => trivial) res)
    change 1 ≤ (Viability.history desireStepWithProxyRunaway s₀ (fun _ => .engage) res).reserve at hV
    rw [hZero] at hV
    exact Nat.not_succ_le_zero 0 hV
  let sGrounded : DesireState := ⟨.yiMind, res, p₀, satCap, false, true, mode0⟩
  have hGrKern : Viability.Kernel desireRunawayProcess desireViable sGrounded :=
    yi_mind_grounded_in_kernel res p₀ satCap hRes mode0
  have hSplit :
      OplaxHistory.FiberViabilitySplit yiSurfaceObs
        (Viability.Kernel desireRunawayProcess desireViable) :=
    ⟨sGrounded, s₀, rfl, hGrKern, hNotKern⟩
  exact ⟨hUnb, hZero, hNotKern, hSplit, fun Kq =>
    OplaxHistory.fiberSplit_refutes_macro_viability_soundness hSplit Kq⟩

/-- Safe invariant region for grounded six-gate regulation (`澄/静` + `止/观`): covers all
6 `DesireGate` constructors explicitly. -/
def GroundedSixGateRegion (s : DesireState) : Prop :=
  1 ≤ s.reserve ∧ s.proxyCount ≤ s.satCap ∧ s.groundedReg = true

/-- One step of `desireStepWithProxyRunaway` on `GroundedSixGateRegion` preserves the region and
sets `mode := gateModeOfAct act` (matching all 6 `DesireGate` constructors explicitly). -/
theorem grounded_step_preserves_and_sets_mode (s : DesireState) (act : DesireAct)
    (hs : GroundedSixGateRegion s) :
    GroundedSixGateRegion (desireStepWithProxyRunaway s act) ∧
      (desireStepWithProxyRunaway s act).mode = gateModeOfAct act := by
  cases s with
  | mk sg sr sp scap sdec sreg smode =>
    have hGe : 1 ≤ sr := hs.1
    have hReg : sreg = true := hs.2.2
    subst hReg
    cases sr with
    | zero => exact absurd hGe (Nat.not_succ_le_zero 0)
    | succ m =>
      cases sg with
      | eye =>
        cases act with
        | rest => exact ⟨⟨hGe, clampNat_le sp scap, rfl⟩, rfl⟩
        | engage => exact ⟨⟨hGe, clampNat_le (sp + 1) scap, rfl⟩, rfl⟩
      | ear =>
        cases act with
        | rest => exact ⟨⟨hGe, clampNat_le sp scap, rfl⟩, rfl⟩
        | engage => exact ⟨⟨hGe, clampNat_le (sp + 1) scap, rfl⟩, rfl⟩
      | nose =>
        cases act with
        | rest => exact ⟨⟨hGe, clampNat_le sp scap, rfl⟩, rfl⟩
        | engage => exact ⟨⟨hGe, clampNat_le (sp + 1) scap, rfl⟩, rfl⟩
      | tongue =>
        cases act with
        | rest => exact ⟨⟨hGe, clampNat_le sp scap, rfl⟩, rfl⟩
        | engage => exact ⟨⟨hGe, clampNat_le (sp + 1) scap, rfl⟩, rfl⟩
      | body =>
        cases act with
        | rest => exact ⟨⟨hGe, clampNat_le sp scap, rfl⟩, rfl⟩
        | engage => exact ⟨⟨hGe, clampNat_le (sp + 1) scap, rfl⟩, rfl⟩
      | yiMind =>
        cases act with
        | rest => exact ⟨⟨hGe, clampNat_le sp scap, rfl⟩, rfl⟩
        | engage => exact ⟨⟨hGe, clampNat_le (sp + 1) scap, rfl⟩, rfl⟩

/-- Outcome wrapper for `six_gates_grounded_regulation_preserves_kernel` (Gate 3b). -/
structure GroundedSixGateOutcome (s₀ : DesireState) : Prop where
  kernelPreserved : Viability.Kernel desireRunawayProcess desireViable s₀
  openFuturePreserved : OpenFuture desireRunawayProcess sixGateOpenTargets s₀
  proxyBounded : ∀ t : DesireState, Reach desireRunawayProcess s₀ t → t.proxyCount ≤ t.satCap

/-- **Grounded Six-Gate Regulation (`澄/静` + `止/观`, `six_gates_grounded_regulation_preserves_kernel`):**
For ANY of the 6 gates (`eye`, `ear`, `nose`, `tongue`, `body`, `yiMind`), coupling `yiMind` to
physical reserve (`groundedReg = true`) with `satCap` saturation (`p₀ ≤ satCap`) and `1 ≤ res`
preserves both `Viability.Kernel` and `OpenFuture` across `zhiStop` (`止`) and `guanObserve` (`观`). -/
theorem six_gates_grounded_regulation_preserves_kernel
    (g : DesireGate) (res p₀ satCap : Nat) (hRes : 1 ≤ res) (hCap : p₀ ≤ satCap)
    (decoupled : Bool) (mode0 : GateMode) :
    GroundedSixGateOutcome ⟨g, res, p₀, satCap, decoupled, true, mode0⟩ := by
  let s₀ : DesireState := ⟨g, res, p₀, satCap, decoupled, true, mode0⟩
  have hCert : Viability.Certificate desireRunawayProcess desireViable GroundedSixGateRegion :=
    Viability.certificate_disturbed_iff.mpr
      ⟨fun _ hs => hs.1,
       fun s act _ hs => (grounded_step_preserves_and_sets_mode s act hs).1⟩
  have hInit : GroundedSixGateRegion s₀ := ⟨hRes, hCap, rfl⟩
  have hKernel : Viability.Kernel desireRunawayProcess desireViable s₀ := hCert.kernel hInit
  have hCapAll : ∀ t : DesireState, Reach desireRunawayProcess s₀ t → t.proxyCount ≤ t.satCap :=
    fun t hReach => ((hCert.closed).reach hReach hInit).2.1
  have hOpen : OpenFuture desireRunawayProcess sixGateOpenTargets s₀ := by
    intro t hReach target hTarg
    have htIn : GroundedSixGateRegion t := (hCert.closed).reach hReach hInit
    cases hTarg with
    | inl hStopEq =>
      subst hStopEq
      let u := desireStepWithProxyRunaway t .rest
      have hu := grounded_step_preserves_and_sets_mode t .rest htIn
      exact ⟨u, Reach.of_step ⟨trivial, rfl⟩, hu.1.1, hu.1.2.1, hu.2⟩
    | inr hObsEq =>
      subst hObsEq
      let u := desireStepWithProxyRunaway t .engage
      have hu := grounded_step_preserves_and_sets_mode t .engage htIn
      exact ⟨u, Reach.of_step ⟨trivial, rfl⟩, hu.1.1, hu.1.2.1, hu.2⟩
  exact ⟨hKernel, hOpen, hCapAll⟩

/-- Named separation outcome wrapper for `six_desires_sensory_saturation_vs_yi_proxy_hijack` (Gate 3b). -/
structure SixDesiresSeparationOutcome (res p₀ satCap : Nat) (mode0 : GateMode) : Prop where
  externalGatesPhysicallyBounded :
    ∀ g : DesireGate, isExternalSensoryGate g = true →
      let sExt : DesireState := ⟨g, res, p₀, satCap, false, false, mode0⟩
      Viability.Kernel desireProcess desireViable sExt ∧
        ∀ t : DesireState, Reach desireProcess sExt t → t.proxyCount ≤ t.satCap
  yiMindUnboundedProxyHijack :
    YiProxySelfExcitationOutcome ⟨.yiMind, res, p₀, satCap, true, false, mode0⟩ res
  groundedSixGatesOutcome :
    ∀ g : DesireGate,
      GroundedSixGateOutcome ⟨g, res, p₀, satCap, false, true, mode0⟩

/-- **Master `六欲` Separation (`six_desires_sensory_saturation_vs_yi_proxy_hijack`):**
1. The 5 external sensory gates (`eye`, `ear`, `nose`, `tongue`, `body`) are physically capped at
   `satCap` and remain in `Viability.Kernel`.
2. The 6th gate `yiMind` (`意`), when decoupled (`cueDecoupled = true`), ratchets unboundedly
   past any `M : Nat`, drains reserve to `0` (`¬ Viability.Kernel`), and induces
   `OplaxHistory.FiberViabilitySplit`.
3. Grounded six-gate regulation (`澄/静` + `止/观`) preserves `Viability.Kernel` and `OpenFuture`
   across all 6 gates. -/
theorem six_desires_sensory_saturation_vs_yi_proxy_hijack
    (res p₀ satCap : Nat) (hRes : 1 ≤ res) (hCap : p₀ ≤ satCap) (mode0 : GateMode) :
    SixDesiresSeparationOutcome res p₀ satCap mode0 :=
  ⟨fun g hg => external_sensory_ports_physically_bounded g hg res p₀ satCap hRes hCap false false mode0,
   yi_mind_unbounded_proxy_self_excitation_wall res p₀ satCap hRes mode0,
   fun g => six_gates_grounded_regulation_preserves_kernel g res p₀ satCap hRes hCap false mode0⟩

end LivingMindMap.SevenEmotionsAndSixDesires
