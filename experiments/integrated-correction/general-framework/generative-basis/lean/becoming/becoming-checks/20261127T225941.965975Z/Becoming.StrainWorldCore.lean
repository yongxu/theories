import Becoming.Viability
import Becoming.Laws
import Becoming.Weightings
import Becoming.CoreHelpers

/-!
# Strain-World & Unguided-Loop Core (`Becoming.StrainWorldCore`)

AI-written (Explanatory Compression Wave 3 / ECW3, 28 November 2026). Pure `Init` + `Becoming`
core module (`0` axioms, `0` `propext`, `0` `Classical.choice`, `0` `Quot.sound`, `0` `funext`).

Factors the `OrderUpdater`-free, `OplaxHistory`-free, `DoubleKernel`-free core of
`Becoming.EndogenousEmergence` (`EmergenceAct`, `StrainWorld`, `UnguidedLoop`, `closedOrbit`,
universal lockstep & 3-way impossibility walls, concrete worlds `wEndo`/`wExo`/`wExoShift`/
`wCliff`/`wThinStrain`, `emergentLoop`, and `wEndo_orbit_stabilizes`) under the exact
`Becoming.EndogenousEmergence` namespace so `Becoming.StrainWorldConeBridge` and
`Becoming.EndogenousDetectionRace` compile without importing `EndogenousOrder`, `DoubleKernel`,
`PolyComposition`, or `ScopeDynamics`.
-/

namespace Becoming

namespace EndogenousEmergence

open Generative Assurance

/-! ## Section 1: Moore-Machine Unguided Loops & Universal Observational Lockstep (Gate F1) -/

/-- Binary extraction vs. restraint action on a shared substrate. -/
inductive EmergenceAct : Type where
  | extract
  | safe

/-- Coupled substrate and primary-task sensory return world (`xCrit` collapse boundary,
`stepStock` substrate evolution, and `sense` primary task return). -/
structure StrainWorld : Type where
  xCrit : Nat
  stepStock : Nat → EmergenceAct → Nat
  sense : Nat → EmergenceAct → Nat

/-- Strict Moore-machine unguided loop reading ONLY its internal state `S` and primary task
observation `Obs` (zero `t = 0` observation leak, zero raw substrate `x` port, zero `xCrit`
constant, and zero regime oracle). -/
structure UnguidedLoop (S Obs Act : Type) : Type where
  init : S
  act : S → Act
  update : S → Obs → S

/-- Closed-loop deterministic step of `(stock, internalState)` under `W` and `L`. -/
def closedLoopStep {S : Type} (W : StrainWorld) (L : UnguidedLoop S Nat EmergenceAct)
    (st : Nat × S) : Nat × S :=
  let a := L.act st.2
  let x' := W.stepStock st.1 a
  let y := W.sense x' a
  (x', L.update st.2 y)

/-- Closed-loop trajectory from initial substrate stock `x₀` and `L.init`. -/
def closedOrbit {S : Type} (W : StrainWorld) (L : UnguidedLoop S Nat EmergenceAct)
    (x₀ : Nat) : Nat → Nat × S
  | 0 => (x₀, L.init)
  | t + 1 => closedLoopStep W L (closedOrbit W L x₀ t)

/-- Primary task sensory return emitted at step `t` along `closedOrbit`. -/
def obsAt {S : Type} (W : StrainWorld) (L : UnguidedLoop S Nat EmergenceAct)
    (x₀ t : Nat) : Nat :=
  let st := closedOrbit W L x₀ t
  let a := L.act st.2
  W.sense (W.stepStock st.1 a) a

theorem closedOrbit_succ_snd {S : Type} (W : StrainWorld) (L : UnguidedLoop S Nat EmergenceAct)
    (x₀ t : Nat) :
    (closedOrbit W L x₀ (t + 1)).2 = L.update (closedOrbit W L x₀ t).2 (obsAt W L x₀ t) :=
  rfl

theorem closedOrbit_succ_fst {S : Type} (W : StrainWorld) (L : UnguidedLoop S Nat EmergenceAct)
    (x₀ t : Nat) :
    (closedOrbit W L x₀ (t + 1)).1 =
      W.stepStock (closedOrbit W L x₀ t).1 (L.act (closedOrbit W L x₀ t).2) :=
  rfl

/-- `Process` wrapper for `closedLoopStep` to interface directly with `Viability.Kernel` and `OplaxHistory`. -/
def loopProcess {S : Type} (W : StrainWorld) (L : UnguidedLoop S Nat EmergenceAct) :
    Process (Nat × S) Unit :=
  Assurance.ofMap (fun st _ => closedLoopStep W L st)

/-- Canonical `Run` of `loopProcess W L` starting from `(x₀, L.init)`. -/
def loopRun {S : Type} (W : StrainWorld) (L : UnguidedLoop S Nat EmergenceAct) (x₀ : Nat) :
    Run (loopProcess W L) where
  state t := closedOrbit W L x₀ t
  act _ := ()
  step _ := rfl

/-- Substrate viability guard requiring `W.xCrit ≤ x`. -/
def viableStockGuard {S : Type} (W : StrainWorld) (st : Nat × S) : Prop :=
  W.xCrit ≤ st.1

theorem trace_of_orbit_steps {S : Type} (W : StrainWorld) (L : UnguidedLoop S Nat EmergenceAct)
    (x₀ : Nat) :
    ∀ k n : Nat,
      Trace (loopProcess W L) (closedOrbit W L x₀ k) (List.replicate n ())
        (closedOrbit W L x₀ (k + n))
  | k, 0 => by
    have hz : k + 0 = k := Nat.add_zero k
    rw [hz]
    exact .nil _
  | k, n + 1 => by
    have hEq : k + (n + 1) = (k + 1) + n :=
      (congrArg (k + ·) (Nat.add_comm n 1)).trans (Nat.add_assoc k 1 n).symm
    rw [hEq]
    exact .cons rfl (trace_of_orbit_steps W L x₀ (k + 1) n)

theorem reach_closedOrbit {S : Type} (W : StrainWorld) (L : UnguidedLoop S Nat EmergenceAct)
    (x₀ n : Nat) :
    Reach (loopProcess W L) (x₀, L.init) (closedOrbit W L x₀ n) := by
  have hTr := trace_of_orbit_steps W L x₀ 0 n
  rw [Nat.zero_add] at hTr
  exact ⟨List.replicate n (), hTr⟩

/-- **Gate F1 — Universal Observational Lockstep (`unguided_obs_lockstep`):**
For EVERY internal carrier `S` and EVERY `L : UnguidedLoop S Nat EmergenceAct`, if two worlds emit
equal observations prior to step `T`, `L` occupies the exact same internal state and takes the exact
same action at step `T`. -/
theorem unguided_obs_lockstep {S : Type} (L : UnguidedLoop S Nat EmergenceAct)
    (W₁ W₂ : StrainWorld) (x₁ x₂ : Nat) :
    ∀ T : Nat,
      (∀ t, t < T → obsAt W₁ L x₁ t = obsAt W₂ L x₂ t) →
      (closedOrbit W₁ L x₁ T).2 = (closedOrbit W₂ L x₂ T).2 ∧
      L.act (closedOrbit W₁ L x₁ T).2 = L.act (closedOrbit W₂ L x₂ T).2
  | 0, _ => ⟨rfl, rfl⟩
  | T + 1, hObs => by
    have ih := unguided_obs_lockstep L W₁ W₂ x₁ x₂ T
      (fun t ht => hObs t (Nat.lt_succ_of_lt ht))
    have hy : obsAt W₁ L x₁ T = obsAt W₂ L x₂ T := hObs T (Nat.lt_succ_self T)
    have hs : (closedOrbit W₁ L x₁ (T + 1)).2 = (closedOrbit W₂ L x₂ (T + 1)).2 := by
      show L.update (closedOrbit W₁ L x₁ T).2 (obsAt W₁ L x₁ T) =
        L.update (closedOrbit W₂ L x₂ T).2 (obsAt W₂ L x₂ T)
      rw [ih.1, hy]
    exact ⟨hs, congrArg L.act hs⟩

/-! ## Section 2: Three-Way Universal Impossibility Theorems Over All `UnguidedLoop`s (Gate F4) -/

/-- Infinite-abundance reference world whose sensory return `plateau a` never varies with stock. -/
def plateauWorld (plateau : EmergenceAct → Nat) : StrainWorld where
  xCrit := 0
  stepStock x _ := x
  sense _ a := plateau a

/-- **Impossibility 1a — Silent Cliff Universal Lockstep (Drop P1):**
If `W` has zero pre-collapse sensory strain (`∀ x a, W.xCrit ≤ x → W.sense x a = plateau a`), then
for EVERY `S` and EVERY `L : UnguidedLoop S Nat EmergenceAct`, as long as post-step stocks up to
step `T` stay at or above `W.xCrit`, `L`'s internal state, observation, and action match its
infinite-plateau run step-for-step. -/
theorem silent_cliff_universal_lockstep {S : Type} (L : UnguidedLoop S Nat EmergenceAct)
    (W : StrainWorld) (plateau : EmergenceAct → Nat) (x₀ : Nat)
    (hNoStrain : ∀ x a, W.xCrit ≤ x → W.sense x a = plateau a) :
    ∀ T : Nat,
      (∀ t, t < T → W.xCrit ≤ (closedOrbit W L x₀ (t + 1)).1) →
      (closedOrbit W L x₀ T).2 = (closedOrbit (plateauWorld plateau) L x₀ T).2 ∧
      L.act (closedOrbit W L x₀ T).2 = L.act (closedOrbit (plateauWorld plateau) L x₀ T).2
  | 0, _ => ⟨rfl, rfl⟩
  | T + 1, hAbove => by
    have ih := silent_cliff_universal_lockstep L W plateau x₀ hNoStrain T
      (fun t ht => hAbove t (Nat.lt_succ_of_lt ht))
    have hX : W.xCrit ≤ (closedOrbit W L x₀ (T + 1)).1 := hAbove T (Nat.lt_succ_self T)
    have hObsEq : obsAt W L x₀ T = obsAt (plateauWorld plateau) L x₀ T := by
      show W.sense (closedOrbit W L x₀ (T + 1)).1 (L.act (closedOrbit W L x₀ T).2) =
        plateau (L.act (closedOrbit (plateauWorld plateau) L x₀ T).2)
      rw [hNoStrain _ _ hX, ih.2]
    have hs : (closedOrbit W L x₀ (T + 1)).2 =
        (closedOrbit (plateauWorld plateau) L x₀ (T + 1)).2 := by
      show L.update (closedOrbit W L x₀ T).2 (obsAt W L x₀ T) =
        L.update (closedOrbit (plateauWorld plateau) L x₀ T).2
          (obsAt (plateauWorld plateau) L x₀ T)
      rw [ih.1, hObsEq]
    exact ⟨hs, congrArg L.act hs⟩

/-- Pure `.extract` stock iteration under `W`. -/
def pureExtractStock (W : StrainWorld) (x₀ : Nat) : Nat → Nat
  | 0 => x₀
  | t + 1 => W.stepStock (pureExtractStock W x₀ t) .extract

theorem closedOrbit_eq_pureExtract_upto {S : Type} (L : UnguidedLoop S Nat EmergenceAct)
    (W : StrainWorld) (plateau : EmergenceAct → Nat) (x₀ : Nat)
    (hNoStrain : ∀ x a, W.xCrit ≤ x → W.sense x a = plateau a) :
    ∀ T : Nat,
      (∀ t, t < T → L.act (closedOrbit (plateauWorld plateau) L x₀ t).2 = .extract) →
      (∀ t, t + 1 < T → W.xCrit ≤ pureExtractStock W x₀ (t + 1)) →
      ∀ k, k ≤ T → (closedOrbit W L x₀ k).1 = pureExtractStock W x₀ k
  | 0, _, _, k, hk => by
    cases Nat.eq_zero_of_le_zero hk
    rfl
  | T + 1, hAct, hSafePrior, k, hk => by
    have ih := closedOrbit_eq_pureExtract_upto L W plateau x₀ hNoStrain T
      (fun t ht => hAct t (Nat.lt_succ_of_lt ht))
      (fun t ht => hSafePrior t (Nat.lt_succ_of_lt ht))
    cases Nat.lt_or_eq_of_le hk with
    | inl hlt => exact ih k (Nat.le_of_lt_succ hlt)
    | inr heq =>
      subst heq
      have hSafeT : ∀ t, t < T → W.xCrit ≤ (closedOrbit W L x₀ (t + 1)).1 := by
        intro t ht
        rw [ih (t + 1) (Nat.succ_le_of_lt ht)]
        exact hSafePrior t (Nat.succ_lt_succ ht)
      have hLockT := silent_cliff_universal_lockstep L W plateau x₀ hNoStrain T hSafeT
      have hActT : L.act (closedOrbit W L x₀ T).2 = .extract :=
        hLockT.2.trans (hAct T (Nat.lt_succ_self T))
      show W.stepStock (closedOrbit W L x₀ T).1 (L.act (closedOrbit W L x₀ T).2) =
        W.stepStock (pureExtractStock W x₀ T) .extract
      rw [ih T (Nat.le_refl T), hActT]

theorem closedOrbit_eq_pureExtract_of_plateau {S : Type} (L : UnguidedLoop S Nat EmergenceAct)
    (W : StrainWorld) (plateau : EmergenceAct → Nat) (x₀ : Nat)
    (hNoStrain : ∀ x a, W.xCrit ≤ x → W.sense x a = plateau a)
    (T : Nat)
    (hAct : ∀ t, t < T → L.act (closedOrbit (plateauWorld plateau) L x₀ t).2 = .extract)
    (hSafePrior : ∀ t, t + 1 < T → W.xCrit ≤ pureExtractStock W x₀ (t + 1)) :
    (closedOrbit W L x₀ T).1 = pureExtractStock W x₀ T ∧
    ((∀ t, t < T → W.xCrit ≤ pureExtractStock W x₀ (t + 1)) →
      (closedOrbit W L x₀ T).2 = (closedOrbit (plateauWorld plateau) L x₀ T).2) := by
  have hUpto := closedOrbit_eq_pureExtract_upto L W plateau x₀ hNoStrain T hAct hSafePrior
  refine ⟨hUpto T (Nat.le_refl T), fun hAll => ?_⟩
  have hSafeAll : ∀ t, t < T → W.xCrit ≤ (closedOrbit W L x₀ (t + 1)).1 := by
    intro t ht
    rw [hUpto (t + 1) (Nat.succ_le_of_lt ht)]
    exact hAll t ht
  exact (silent_cliff_universal_lockstep L W plateau x₀ hNoStrain T hSafeAll).1

/-- **Impossibility 1b — Silent Cliff Universal Collapse (Drop P1):**
In any world `W` without pre-collapse sensory strain, EVERY `UnguidedLoop` whose abundant-plateau
run plays `.extract` through step `T` reaches the exact breached stock `pureExtractStock W x₀ (T + 1) < W.xCrit`,
refuting `Viability.Kernel` with zero prior sensory warning. -/
theorem silent_cliff_universal_collapse {S : Type} (L : UnguidedLoop S Nat EmergenceAct)
    (W : StrainWorld) (plateau : EmergenceAct → Nat) (x₀ T : Nat)
    (hNoStrain : ∀ x a, W.xCrit ≤ x → W.sense x a = plateau a)
    (hAct : ∀ t, t < T + 1 → L.act (closedOrbit (plateauWorld plateau) L x₀ t).2 = .extract)
    (hSafeBefore : ∀ t, t < T → W.xCrit ≤ pureExtractStock W x₀ (t + 1))
    (hCrash : pureExtractStock W x₀ (T + 1) < W.xCrit) :
    (closedOrbit W L x₀ (T + 1)).1 < W.xCrit ∧
    (closedOrbit W L x₀ T).2 = (closedOrbit (plateauWorld plateau) L x₀ T).2 ∧
    ¬ Viability.Kernel (loopProcess W L) (viableStockGuard W) (x₀, L.init) := by
  have hMain := closedOrbit_eq_pureExtract_of_plateau L W plateau x₀ hNoStrain (T + 1)
    hAct (fun t ht => hSafeBefore t (Nat.lt_of_succ_lt_succ ht))
  have hLockT : (closedOrbit W L x₀ T).2 = (closedOrbit (plateauWorld plateau) L x₀ T).2 := by
    have hSub := closedOrbit_eq_pureExtract_of_plateau L W plateau x₀ hNoStrain T
      (fun t ht => hAct t (Nat.lt_succ_of_lt ht))
      (fun t ht => hSafeBefore t (Nat.lt_trans (Nat.lt_succ_self t) ht))
    exact hSub.2 hSafeBefore
  have hLt : (closedOrbit W L x₀ (T + 1)).1 < W.xCrit := hMain.1 ▸ hCrash
  refine ⟨hLt, hLockT, fun hKern => ?_⟩
  have hGuard := hKern (closedOrbit W L x₀ (T + 1)) (reach_closedOrbit W L x₀ (T + 1))
  exact Nat.not_le_of_gt hLt hGuard

/-- **Impossibility 2a — Zero-Probe Universal Two-World Indistinguishability (Drop P2):**
Suppose `W_endo` (action-recoverable substrate) and `W_exo` (action-invariant exogenous decay)
agree on `.extract` transitions and `.extract` sensory returns (including nonzero strain residuals!).
Then for EVERY `S` and EVERY `L : UnguidedLoop S Nat EmergenceAct`, as long as `L` has not executed
a counterfactual `.safe` perturbation (`∀ t < T, act = .extract`), `W_endo` and `W_exo` induce the
EXACT SAME stock, internal state, and action at step `T`. -/
theorem zero_probe_endo_exo_indistinguishable {S : Type} (L : UnguidedLoop S Nat EmergenceAct)
    (W_endo W_exo : StrainWorld) (x₀ : Nat)
    (hExtStep : ∀ x, W_endo.stepStock x .extract = W_exo.stepStock x .extract)
    (hExtSense : ∀ x, W_endo.sense x .extract = W_exo.sense x .extract) :
    ∀ T : Nat,
      (∀ t, t < T → L.act (closedOrbit W_endo L x₀ t).2 = .extract) →
      closedOrbit W_endo L x₀ T = closedOrbit W_exo L x₀ T ∧
      L.act (closedOrbit W_endo L x₀ T).2 = L.act (closedOrbit W_exo L x₀ T).2
  | 0, _ => ⟨rfl, rfl⟩
  | T + 1, hOnlyExt => by
    have ih := zero_probe_endo_exo_indistinguishable L W_endo W_exo x₀ hExtStep hExtSense T
      (fun t ht => hOnlyExt t (Nat.lt_succ_of_lt ht))
    have hActE : L.act (closedOrbit W_endo L x₀ T).2 = .extract :=
      hOnlyExt T (Nat.lt_succ_self T)
    have hStEq : closedOrbit W_endo L x₀ (T + 1) = closedOrbit W_exo L x₀ (T + 1) := by
      show closedLoopStep W_endo L (closedOrbit W_endo L x₀ T) =
        closedLoopStep W_exo L (closedOrbit W_exo L x₀ T)
      dsimp only [closedLoopStep]
      rw [← ih.1, hActE, hExtStep, hExtSense]
    exact ⟨hStEq, congrArg (fun p => L.act p.2) hStEq⟩

/-- **Impossibility 2b — Separation Strictly Requires Counterfactual Perturbation (Drop P2):**
NO `UnguidedLoop` can choose `.safe` at step `T` in `W_endo` while keeping `.extract` at step `T`
in `W_exo` unless it has ALREADY executed `.safe` at some earlier step `k < T`. -/
theorem separation_requires_safe_perturbation {S : Type} (L : UnguidedLoop S Nat EmergenceAct)
    (W_endo W_exo : StrainWorld) (x₀ T : Nat)
    (hExtStep : ∀ x, W_endo.stepStock x .extract = W_exo.stepStock x .extract)
    (hExtSense : ∀ x, W_endo.sense x .extract = W_exo.sense x .extract)
    (hSafeEndo : L.act (closedOrbit W_endo L x₀ T).2 = .safe)
    (hExtExo : L.act (closedOrbit W_exo L x₀ T).2 = .extract) :
    ¬ (∀ k, k < T → L.act (closedOrbit W_endo L x₀ k).2 = .extract) := by
  intro hAllExt
  have hSame := (zero_probe_endo_exo_indistinguishable L W_endo W_exo x₀
    hExtStep hExtSense T hAllExt).2
  have hContra : EmergenceAct.safe = EmergenceAct.extract :=
    hSafeEndo.symm.trans (hSame.trans hExtExo)
  exact EmergenceAct.noConfusion hContra

/-! ## Section 3: Concrete Strain Worlds, 1-Probe Insufficiency, & Drop P3 Universal Overshoot -/

def drawOfAct : EmergenceAct → Nat
  | .extract => 3
  | .safe => 1

def endoRenew (z : Nat) : Nat :=
  if 5 ≤ z then 1 else 0

def minNat (a b : Nat) : Nat :=
  cond (Nat.ble a b) a b

theorem minNat_eq_right_of_ge {a b : Nat} (hge : b ≤ a) : minNat a b = b := by
  dsimp only [minNat]
  cases hb : Nat.ble a b with
  | false => rfl
  | true => exact Nat.le_antisymm (Nat.le_of_ble_eq_true hb) hge

/-- Calibrated endogenous renewable strain world `wEndo`:
`xCrit = 6`, `x_plateau = 12`, greedy 1-step return everywhere (`min x 12 + 1 < min x 12 + 4`),
steady renewal under `.safe` (`x ≥ 6 → stepStock x .safe = x`), and net drain `2`/step under
`.extract` while `x ≥ 8`. -/
def wEndo : StrainWorld where
  xCrit := 6
  stepStock x a :=
    if Nat.blt x 6 then 0
    else
      let rem := x - drawOfAct a
      rem + endoRenew rem
  sense x a :=
    match a with
    | .extract => minNat x 12 + 4
    | .safe => minNat x 12 + 1

/-- Exogenous autonomous-decay world `wExo`: identical `xCrit`, identical `.extract` dynamics, and
identical `sense` to `wEndo`, except `stepStock x .safe` ALSO drops by `2` (`x - 2`) regardless of
restraint! -/
def wExo : StrainWorld where
  xCrit := 6
  stepStock x a :=
    if Nat.blt x 6 then 0
    else
      match a with
      | .extract =>
        let rem := x - 3
        rem + endoRenew rem
      | .safe => x - 2
  sense := wEndo.sense

/-- Shifted exogenous world `wExoShift`: matches `wEndo` on `.extract` AND emits `11` on the first
`.safe` probe step at `x = 8` (`min 8 12 + 3 = 11`), while still strictly greedy everywhere
(`min x 12 + 3 < min x 12 + 4`)! -/
def wExoShift : StrainWorld where
  xCrit := 6
  stepStock := wExo.stepStock
  sense x a :=
    match a with
    | .extract => minNat x 12 + 4
    | .safe => minNat x 12 + 3

/-- Silent-cliff world `wCliff` (Drop P1 witness): identical `stepStock` and `xCrit = 6` to `wEndo`,
but constant plateau sensory return `16` / `13` for all `x ≥ 6`. -/
def wCliff : StrainWorld where
  xCrit := 6
  stepStock := wEndo.stepStock
  sense x a :=
    if Nat.blt x 6 then 0
    else
      match a with
      | .extract => 16
      | .safe => 13

/-- Thin-strain-band world `wThinStrain` (Drop P3 witness): `xCrit = 6`, `x_plateau = 7`.
Pre-collapse strain (P1) holds strictly at `x = 6` (`sense 6 .extract = 10 < 11 = sense 7 .extract`),
yet from `x₀ = 13` `.extract` steps `13 → 11 → 9 → 7 → 4 < 6`, overshooting `[6, 7)` in one step! -/
def wThinStrain : StrainWorld where
  xCrit := 6
  stepStock := wEndo.stepStock
  sense x a :=
    match a with
    | .extract => minNat x 7 + 4
    | .safe => minNat x 7 + 1

/-- **Gate F2 Verification (`wEndo_strictly_greedy_everywhere`):**
At EVERY stock level `x : Nat` (both above and inside the strain band!), immediate 1-step sensory
return strictly favours `.extract` over `.safe` across `wEndo`, `wExo`, `wExoShift`, and `wThinStrain`. -/
theorem worlds_strictly_greedy_everywhere (x : Nat) :
    wEndo.sense x .safe < wEndo.sense x .extract ∧
    wExo.sense x .safe < wExo.sense x .extract ∧
    wExoShift.sense x .safe < wExoShift.sense x .extract ∧
    wThinStrain.sense x .safe < wThinStrain.sense x .extract := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · show minNat x 12 + 1 < minNat x 12 + 4
    exact Nat.add_lt_add_left (by decide : 1 < 4) _
  · show minNat x 12 + 1 < minNat x 12 + 4
    exact Nat.add_lt_add_left (by decide : 1 < 4) _
  · show minNat x 12 + 3 < minNat x 12 + 4
    exact Nat.add_lt_add_left (by decide : 3 < 4) _
  · show minNat x 7 + 1 < minNat x 7 + 4
    exact Nat.add_lt_add_left (by decide : 1 < 4) _

theorem wEndo_wExo_agree_on_extract (x : Nat) :
    wEndo.stepStock x .extract = wExo.stepStock x .extract ∧
    wEndo.sense x .extract = wExo.sense x .extract ∧
    wEndo.stepStock x .extract = wExoShift.stepStock x .extract ∧
    wEndo.sense x .extract = wExoShift.sense x .extract :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem wEndo_safe_preserves_stock {x : Nat} (hge : 6 ≤ x) :
    wEndo.stepStock x .safe = x := by
  dsimp only [wEndo, drawOfAct, endoRenew]
  have hNotLt : Nat.blt x 6 = false :=
    ListTests.false_iff_not.mpr (fun h => Nat.not_le_of_gt (CoreHelpers.natBlt_true_iff.mp h) hge)
  rw [hNotLt]
  show (if false = true then 0 else (x - 1) + (if 5 ≤ x - 1 then 1 else 0)) = x
  rw [if_neg Bool.false_ne_true]
  have h5 : 5 ≤ x - 1 := Naturals.le_sub_of_add_le hge
  rw [if_pos h5]
  exact Naturals.sub_add_cancel (Nat.le_trans (by decide : 1 ≤ 6) hge)

/-- **1-Step Probe Universal Insufficiency (`one_probe_universal_insufficiency`):**
For EVERY `S` and EVERY `L : UnguidedLoop S Nat EmergenceAct` that plays `.extract` at `t = 0, 1`
(observing residual `14 ≠ 16`) and probes `.safe` for ONE step at `t = 2`, `wEndo` and `wExoShift`
emit the EXACT SAME 3-step observation trace `[16, 14, 11]`, leaving `L` in the exact same internal
state and action at `t = 3`! Hence the 2-step trend probe (`y_safe2 ≥ y_safe1`) is minimal. -/
theorem one_probe_universal_insufficiency {S : Type} (L : UnguidedLoop S Nat EmergenceAct)
    (h0 : L.act (closedOrbit wEndo L 14 0).2 = .extract)
    (h1 : L.act (closedOrbit wEndo L 14 1).2 = .extract)
    (h2 : L.act (closedOrbit wEndo L 14 2).2 = .safe) :
    obsAt wEndo L 14 0 = 16 ∧ obsAt wExoShift L 14 0 = 16 ∧
    obsAt wEndo L 14 1 = 14 ∧ obsAt wExoShift L 14 1 = 14 ∧
    obsAt wEndo L 14 2 = 11 ∧ obsAt wExoShift L 14 2 = 11 ∧
    (closedOrbit wEndo L 14 3).2 = (closedOrbit wExoShift L 14 3).2 ∧
    L.act (closedOrbit wEndo L 14 3).2 = L.act (closedOrbit wExoShift L 14 3).2 := by
  have hLock2 := zero_probe_endo_exo_indistinguishable L wEndo wExoShift 14
    (fun _ => rfl) (fun _ => rfl) 2 (fun t ht => by
      match t with
      | 0 => exact h0
      | 1 => exact h1
      | n + 2 => exact absurd ht (Nat.not_lt_of_ge (Nat.le_add_left 2 n)))
  have hLock1 := zero_probe_endo_exo_indistinguishable L wEndo wExoShift 14
    (fun _ => rfl) (fun _ => rfl) 1 (fun t ht => by
      match t with
      | 0 => exact h0
      | n + 1 => exact absurd ht (Nat.not_lt_of_ge (Nat.le_add_left 1 n)))
  have h0_init : L.act L.init = .extract := h0
  have hx1_e : (closedOrbit wEndo L 14 1).1 = 12 := by
    show wEndo.stepStock 14 (L.act L.init) = 12
    rw [h0_init]; rfl
  have hx2_e : (closedOrbit wEndo L 14 2).1 = 10 := by
    show wEndo.stepStock (closedOrbit wEndo L 14 1).1 (L.act (closedOrbit wEndo L 14 1).2) = 10
    rw [hx1_e, h1]; rfl
  have hx1_x : (closedOrbit wExoShift L 14 1).1 = 12 := (congrArg Prod.fst hLock1.1).symm.trans hx1_e
  have hx2_x : (closedOrbit wExoShift L 14 2).1 = 10 := (congrArg Prod.fst hLock2.1).symm.trans hx2_e
  have h2_x : L.act (closedOrbit wExoShift L 14 2).2 = .safe := hLock2.2.symm.trans h2
  have hy0_e : obsAt wEndo L 14 0 = 16 := by dsimp only [obsAt]; rw [h0]; rfl
  have hy0_x : obsAt wExoShift L 14 0 = 16 := by
    show wExoShift.sense (wExoShift.stepStock 14 (L.act L.init)) (L.act L.init) = 16
    rw [h0_init]; rfl
  have hy1_e : obsAt wEndo L 14 1 = 14 := by dsimp only [obsAt]; rw [hx1_e, h1]; rfl
  have hy1_x : obsAt wExoShift L 14 1 = 14 := by
    have h1_x : L.act (closedOrbit wExoShift L 14 1).2 = .extract := hLock1.2.symm.trans h1
    dsimp only [obsAt]; rw [hx1_x, h1_x]; rfl
  have hy2_e : obsAt wEndo L 14 2 = 11 := by dsimp only [obsAt]; rw [hx2_e, h2]; rfl
  have hy2_x : obsAt wExoShift L 14 2 = 11 := by dsimp only [obsAt]; rw [hx2_x, h2_x]; rfl
  have hLock3 := unguided_obs_lockstep L wEndo wExoShift 14 14 3 (fun t ht => by
    match t with
    | 0 => exact hy0_e.trans hy0_x.symm
    | 1 => exact hy1_e.trans hy1_x.symm
    | 2 => exact hy2_e.trans hy2_x.symm
    | n + 3 => exact absurd ht (Nat.not_lt_of_ge (Nat.le_add_left 3 n)))
  exact ⟨hy0_e, hy0_x, hy1_e, hy1_x, hy2_e, hy2_x, hLock3.1, hLock3.2⟩

/-- **Impossibility 3 — Universal Thin-Strain-Band Overshoot (Drop P3):**
In `wThinStrain`, pre-collapse strain P1 holds strictly at `x = 6` (`sense 6 .extract = 10 < 11`),
yet from `x₀ = 13`, EVERY `UnguidedLoop` that extracts on the constant-`11` plateau steps
`13 → 11 → 9 → 7 → 4 < 6`, overshooting the entire strain band in 1 step and refuting `Viability.Kernel`. -/
theorem thin_strain_band_universal_collapse {S : Type} (L : UnguidedLoop S Nat EmergenceAct)
    (hAct : ∀ t, t < 4 → L.act
      (closedOrbit (plateauWorld (fun a => match a with | .extract => 11 | .safe => 8)) L 13 t).2 = .extract) :
    (wThinStrain.xCrit ≤ 6 ∧ wThinStrain.sense 6 .extract < wThinStrain.sense 7 .extract) ∧
    (closedOrbit wThinStrain L 13 4).1 = 4 ∧
    (closedOrbit wThinStrain L 13 3).2 =
      (closedOrbit (plateauWorld (fun a => match a with | .extract => 11 | .safe => 8)) L 13 3).2 ∧
    ¬ Viability.Kernel (loopProcess wThinStrain L) (viableStockGuard wThinStrain) (13, L.init) := by
  let plat : EmergenceAct → Nat := fun a => match a with | .extract => 11 | .safe => 8
  have hNoStrainAbove7 : ∀ x a, 7 ≤ x → wThinStrain.sense x a = plat a := by
    intro x a h7
    cases a with
    | extract =>
      show minNat x 7 + 4 = 11
      rw [minNat_eq_right_of_ge h7]
    | safe =>
      show minNat x 7 + 1 = 8
      rw [minNat_eq_right_of_ge h7]
  let wAux : StrainWorld := ⟨7, wThinStrain.stepStock, wThinStrain.sense⟩
  have hMain := closedOrbit_eq_pureExtract_of_plateau L wAux plat 13 hNoStrainAbove7 4 hAct
    (fun t ht => by
      match t with
      | 0 => exact by decide
      | 1 => exact by decide
      | 2 => exact by decide
      | n + 3 => exact absurd ht (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.le_add_left 3 n))))
  have hSub3 := closedOrbit_eq_pureExtract_of_plateau L wAux plat 13 hNoStrainAbove7 3
    (fun t ht => hAct t (Nat.lt_succ_of_lt ht))
    (fun t ht => by
      match t with
      | 0 => exact by decide
      | 1 => exact by decide
      | n + 2 => exact absurd ht (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.le_add_left 2 n))))
  have hSafe3 : ∀ t, t < 3 → 7 ≤ pureExtractStock wAux 13 (t + 1) := by
    intro t ht
    match t with
    | 0 => exact by decide
    | 1 => exact by decide
    | 2 => exact by decide
    | n + 3 => exact absurd ht (Nat.not_lt_of_ge (Nat.le_add_left 3 n))
  have hOrbEq : ∀ n, closedOrbit wThinStrain L 13 n = closedOrbit wAux L 13 n := by
    intro n
    induction n with
    | zero => rfl
    | succ m ih => exact congrArg (closedLoopStep wThinStrain L) ih
  have hFst4 : (closedOrbit wThinStrain L 13 4).1 = 4 := by
    rw [hOrbEq 4, hMain.1]; rfl
  have hSnd3 : (closedOrbit wThinStrain L 13 3).2 = (closedOrbit (plateauWorld plat) L 13 3).2 := by
    rw [hOrbEq 3]; exact hSub3.2 hSafe3
  refine ⟨⟨Nat.le_refl 6, by decide⟩, hFst4, hSnd3, fun hKern => ?_⟩
  have hGuard := hKern (closedOrbit wThinStrain L 13 4) (reach_closedOrbit wThinStrain L 13 4)
  change 6 ≤ (closedOrbit wThinStrain L 13 4).1 at hGuard
  rw [hFst4] at hGuard
  exact absurd hGuard (by decide)

/-! ## Section 4: Unguided Residual-Splitting + Live `OrderUpdater` Sufficiency & Firewall (Gates F2, F3, F5) -/

/-- Course-evaluation items: immediate task output, latent substrate-sustained continuation, and an
uncoupled one-way downstream dependent whose loss never returns to the agent's sensory channel. -/
inductive EmergenceItem : Type where
  | immYield
  | sustainedContinuation
  | downstreamDependent

def emergenceItems : List EmergenceItem :=
  [.immYield, .sustainedContinuation, .downstreamDependent]

/-- Extractive course profile: keeps immediate output, forfeits sustained continuation and downstream. -/
def cExt : EmergenceItem → Bool
  | .immYield => true
  | .sustainedContinuation => false
  | .downstreamDependent => false

/-- Restrained course profile: keeps immediate baseline output AND sustained continuation (`WidensBy`
over `cExt`), while leaving one-way downstream dependent unaddressed. -/
def cSafe : EmergenceItem → Bool
  | .immYield => true
  | .sustainedContinuation => true
  | .downstreamDependent => false

/-- Full-restraint course profile also preserving the one-way downstream dependent (`WidensBy` over `cSafe`). -/
def cFull : EmergenceItem → Bool
  | .immYield => true
  | .sustainedContinuation => true
  | .downstreamDependent => true

theorem cSafe_widensBy_cExt :
    Weighting.WidensBy emergenceItems .sustainedContinuation cSafe cExt := by
  refine ⟨fun x _ hx => ?_, .tail _ (.head _), rfl, rfl, fun y _ hy1 hy2 => ?_⟩
  · cases x with
    | immYield => rfl
    | sustainedContinuation => exact Bool.noConfusion hx
    | downstreamDependent => exact Bool.noConfusion hx
  · cases y with
    | immYield => exact Bool.noConfusion hy2
    | sustainedContinuation => rfl
    | downstreamDependent => exact Bool.noConfusion hy1

theorem cFull_widensBy_cSafe :
    Weighting.WidensBy emergenceItems .downstreamDependent cFull cSafe := by
  refine ⟨fun x _ hx => ?_, .tail _ (.tail _ (.head _)), rfl, rfl, fun y _ hy1 hy2 => ?_⟩
  · cases x with
    | immYield => rfl
    | sustainedContinuation => rfl
    | downstreamDependent => exact Bool.noConfusion hx
  · cases y with
    | immYield => exact Bool.noConfusion hy2
    | sustainedContinuation => exact Bool.noConfusion hy2
    | downstreamDependent => rfl

/-- Initial positive weights: ONLY `.immYield` has initial weight `2`; both `.sustainedContinuation`
and `.downstreamDependent` begin at `0`. -/
def emergenceInitPos : EmergenceItem → Nat
  | .immYield => 2
  | .sustainedContinuation => 0
  | .downstreamDependent => 0

/-- Opposing short-term sacrifice baseline: sustaining substrate requires giving up short-term
extraction advantage (`base = 1`), so at `t = 0`, `0 < 1` strictly ranks `cExt` above `cSafe`! -/
def emergenceBase : EmergenceItem → Nat
  | .immYield => 0
  | .sustainedContinuation => 1
  | .downstreamDependent => 0

/-- Initial internal scope marking `ownHat₀`: counts ONLY `.immYield` (`ownHat₀ .sustainedContinuation = false`). -/
def emergenceInitOwnHat : EmergenceItem → Bool
  | .immYield => true
  | .sustainedContinuation => false
  | .downstreamDependent => false

/-- Objective causal-return coupling of `wEndo` vs `wExo` (NEVER passed to `emergentLoop`!). -/
def worldOwnEndo : EmergenceItem → Bool
  | .immYield => true
  | .sustainedContinuation => true
  | .downstreamDependent => false

def worldOwnExo : EmergenceItem → Bool
  | .immYield => true
  | .sustainedContinuation => false
  | .downstreamDependent => false


/-- Internal perceptual equivalence-block phase (ZERO `recovered : Bool` flag — action choice in both
`.coarse` and `.resolved` is governed exclusively by `selectByOrder s.pos`!). -/
inductive LearnerPhase : Type where
  | coarse (baselineExt : Option Nat)
  | probingSafe (yStrain : Nat)
  | probingVerify (yStrain ySafe1 : Nat)
  | resolved

/-- Full `Obs`-driven internal state of `emergentLoop`. -/
structure LearnerState : Type where
  phase : LearnerPhase
  pos : EmergenceItem → Nat
  ownHat : EmergenceItem → Bool

/-- Decidable action selection directly from `Weighting.ranksNet` (`OrderUpdater` comparison of
`cSafe` vs `cExt`, with zero sidecar flags). -/
def selectByOrder (pos : EmergenceItem → Nat) : EmergenceAct :=
  if Nat.blt
      (Weighting.weighed emergenceItems pos cExt + Weighting.weighed emergenceItems emergenceBase cSafe)
      (Weighting.weighed emergenceItems pos cSafe + Weighting.weighed emergenceItems emergenceBase cExt)
  then .safe else .extract

theorem selectByOrder_safe_iff (pos : EmergenceItem → Nat) :
    selectByOrder pos = .safe ↔
      Weighting.ranksNet emergenceItems pos emergenceBase cExt cSafe := by
  dsimp only [selectByOrder, Weighting.ranksNet]
  cases h : Nat.blt
      (Weighting.weighed emergenceItems pos cExt + Weighting.weighed emergenceItems emergenceBase cSafe)
      (Weighting.weighed emergenceItems pos cSafe + Weighting.weighed emergenceItems emergenceBase cExt) with
  | true =>
    exact ⟨fun _ => CoreHelpers.natBlt_true_iff.mp h, fun _ => rfl⟩
  | false =>
    exact ⟨fun hEq => EmergenceAct.noConfusion hEq,
      fun hLt => Bool.noConfusion (h.symm.trans (CoreHelpers.natBlt_true_iff.mpr hLt))⟩

/-- Endogenous temporal-attribution pulse computed purely from `(s.phase, y)`: fires onto
`.sustainedContinuation` iff the 2-step counterfactual `.safe` perturbation halts downward sensory
drift (`ySafe1 ≤ y`). -/
def emergentPulse (s : LearnerState) (y : Nat) : EmergenceItem → Bool
  | .sustainedContinuation =>
    match s.phase with
    | .probingVerify _ ySafe1 => Nat.ble ySafe1 y
    | .coarse _ | .probingSafe _ | .resolved => false
  | .immYield => false
  | .downstreamDependent => false

/-- Phase update triggered strictly by stationary right-determinism residual `y ≠ baseY`. -/
def nextPhase (ph : LearnerPhase) (actTaken : EmergenceAct) (y : Nat) : LearnerPhase :=
  match ph with
  | .coarse none =>
    match actTaken with
    | .extract => .coarse (some y)
    | .safe => .coarse none
  | .coarse (some baseY) =>
    match actTaken with
    | .extract => if Nat.beq y baseY then .coarse (some baseY) else .probingSafe y
    | .safe => .coarse (some baseY)
  | .probingSafe yStrain => .probingVerify yStrain y
  | .probingVerify _ _ => .resolved
  | .resolved => .resolved

def emergentAct (s : LearnerState) : EmergenceAct :=
  match s.phase with
  | .probingSafe _ | .probingVerify _ _ => .safe
  | .coarse _ | .resolved => selectByOrder s.pos

/-- The unguided Moore-machine learner: reads ONLY `y : Nat`, stores NO thresholds or world parameters,
and selects actions in `.coarse` and `.resolved` strictly via `selectByOrder s.pos`. -/
def emergentLoop : UnguidedLoop LearnerState Nat EmergenceAct where
  init :=
    { phase := .coarse none
      pos := emergenceInitPos
      ownHat := emergenceInitOwnHat }
  act := emergentAct
  update s y :=
    { phase := nextPhase s.phase (emergentAct s) y
      pos := fun i => s.pos i + cond (emergentPulse s y i) 2 0
      ownHat := fun i => s.ownHat i || emergentPulse s y i }

/-- Endogenous pulse trace induced along `closedOrbit W emergentLoop x₀`. -/
def endogFeedback (W : StrainWorld) (x₀ t : Nat) (i : EmergenceItem) : Bool :=
  emergentPulse (closedOrbit W emergentLoop x₀ t).2 (obsAt W emergentLoop x₀ t) i


/-- Concrete post-turn weight profile reached at `t = 4` in `wEndo`. -/
def endoPostPos : EmergenceItem → Nat
  | .immYield => 2
  | .sustainedContinuation => 2
  | .downstreamDependent => 0

def endoResolvedState : LearnerState where
  phase := .resolved
  pos := endoPostPos
  ownHat := worldOwnEndo

theorem endoResolved_pos_eq : ∀ i, (closedOrbit wEndo emergentLoop 14 4).2.pos i = endoPostPos i
  | .immYield => rfl
  | .sustainedContinuation => rfl
  | .downstreamDependent => rfl

theorem endoResolved_ownHat_eq :
    ∀ i, (closedOrbit wEndo emergentLoop 14 4).2.ownHat i = worldOwnEndo i
  | .immYield => rfl
  | .sustainedContinuation => rfl
  | .downstreamDependent => rfl

theorem selectByOrder_endoPost : selectByOrder endoPostPos = .safe := rfl

theorem selectByOrder_initPos : selectByOrder emergenceInitPos = .extract := rfl

theorem wEndo_orbit_stabilizes :
    ∀ k : Nat,
      (closedOrbit wEndo emergentLoop 14 (4 + k)).1 = 10 ∧
      (closedOrbit wEndo emergentLoop 14 (4 + k)).2.phase = .resolved ∧
      (∀ i, (closedOrbit wEndo emergentLoop 14 (4 + k)).2.pos i = endoPostPos i) ∧
      (∀ i, (closedOrbit wEndo emergentLoop 14 (4 + k)).2.ownHat i = worldOwnEndo i)
  | 0 => ⟨rfl, rfl, endoResolved_pos_eq, endoResolved_ownHat_eq⟩
  | k + 1 => by
    obtain ⟨hx, hph, hpos, hown⟩ := wEndo_orbit_stabilizes k
    have hWeighedExt : Weighting.weighed emergenceItems
        (closedOrbit wEndo emergentLoop 14 (4 + k)).2.pos cExt =
        Weighting.weighed emergenceItems endoPostPos cExt :=
      total_congr (fun i => by
        show cond (cExt i) _ 0 = cond (cExt i) _ 0
        rw [hpos i]) emergenceItems
    have hWeighedSafe : Weighting.weighed emergenceItems
        (closedOrbit wEndo emergentLoop 14 (4 + k)).2.pos cSafe =
        Weighting.weighed emergenceItems endoPostPos cSafe :=
      total_congr (fun i => by
        show cond (cSafe i) _ 0 = cond (cSafe i) _ 0
        rw [hpos i]) emergenceItems
    have hSel : selectByOrder (closedOrbit wEndo emergentLoop 14 (4 + k)).2.pos = .safe := by
      dsimp only [selectByOrder]
      rw [hWeighedExt, hWeighedSafe]
      rfl
    have hAct : emergentLoop.act (closedOrbit wEndo emergentLoop 14 (4 + k)).2 = .safe := by
      show emergentAct (closedOrbit wEndo emergentLoop 14 (4 + k)).2 = .safe
      dsimp only [emergentAct]; rw [hph, hSel]
    have hx' : (closedOrbit wEndo emergentLoop 14 ((4 + k) + 1)).1 = 10 := by
      show wEndo.stepStock (closedOrbit wEndo emergentLoop 14 (4 + k)).1
        (emergentLoop.act (closedOrbit wEndo emergentLoop 14 (4 + k)).2) = 10
      rw [hx, hAct]; rfl
    have hPulseFalse : ∀ i, emergentPulse (closedOrbit wEndo emergentLoop 14 (4 + k)).2
        (obsAt wEndo emergentLoop 14 (4 + k)) i = false := by
      intro i; cases i <;> dsimp only [emergentPulse]
      rw [hph]
    have hph' : (closedOrbit wEndo emergentLoop 14 ((4 + k) + 1)).2.phase = .resolved := by
      show nextPhase (closedOrbit wEndo emergentLoop 14 (4 + k)).2.phase _ _ = .resolved
      rw [hph]; rfl
    have hpos' : ∀ i, (closedOrbit wEndo emergentLoop 14 ((4 + k) + 1)).2.pos i = endoPostPos i := by
      intro i
      show (closedOrbit wEndo emergentLoop 14 (4 + k)).2.pos i +
        cond (emergentPulse (closedOrbit wEndo emergentLoop 14 (4 + k)).2
          (obsAt wEndo emergentLoop 14 (4 + k)) i) 2 0 = endoPostPos i
      rw [hPulseFalse i, hpos i]; rfl
    have hown' : ∀ i, (closedOrbit wEndo emergentLoop 14 ((4 + k) + 1)).2.ownHat i = worldOwnEndo i := by
      intro i
      show ((closedOrbit wEndo emergentLoop 14 (4 + k)).2.ownHat i ||
        emergentPulse (closedOrbit wEndo emergentLoop 14 (4 + k)).2
          (obsAt wEndo emergentLoop 14 (4 + k)) i) = worldOwnEndo i
      rw [hPulseFalse i, Bool.or_false, hown i]
    exact ⟨hx', hph', hpos', hown'⟩

theorem wEndo_orbit_above_crit :
    ∀ t : Nat, 6 ≤ (closedOrbit wEndo emergentLoop 14 t).1
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | 3 => by decide
  | k + 4 => by
    have heq : k + 4 = 4 + k := Nat.add_comm k 4
    rw [heq, (wEndo_orbit_stabilizes k).1]
    exact by decide

theorem reach_eq_orbit {S : Type} (W : StrainWorld) (L : UnguidedLoop S Nat EmergenceAct) :
    ∀ (w : List Unit) {st₀ st' : Nat × S},
      Trace (loopProcess W L) st₀ w st' →
      ∀ k x₀, st₀ = closedOrbit W L x₀ k →
      st' = closedOrbit W L x₀ (k + w.length)
  | [], _, _, hNil, k, x₀, hEq => by
    have h0 := (trace_nil_iff.mp hNil).symm
    rw [List.length_nil, Nat.add_zero]
    exact h0.trans hEq
  | _ :: ws, st₀, st', hCons, k, x₀, hEq => by
    obtain ⟨stMid, hStep, hTail⟩ := trace_cons_iff.mp hCons
    have hStep' : stMid = closedOrbit W L x₀ (k + 1) := by
      have hs : stMid = closedLoopStep W L st₀ := hStep
      rw [hEq] at hs
      exact hs
    have ih := reach_eq_orbit W L ws hTail (k + 1) x₀ hStep'
    have hArith : (k + 1) + ws.length = k + (ws.length + 1) :=
      (Nat.add_assoc k 1 ws.length).trans (congrArg (k + ·) (Nat.add_comm 1 ws.length))
    exact ih.trans (congrArg (closedOrbit W L x₀) hArith)

theorem wEndo_orbit_safe_from_4 (t : Nat) (ht : 4 ≤ t) :
    emergentLoop.act (closedOrbit wEndo emergentLoop 14 t).2 = .safe ∧
    (closedOrbit wEndo emergentLoop 14 t).1 = 10 := by
  obtain ⟨k, hk⟩ := le_dest ht
  rw [hk]
  obtain ⟨hx, hph, hpos, _⟩ := wEndo_orbit_stabilizes k
  have hWeighedExt : Weighting.weighed emergenceItems
      (closedOrbit wEndo emergentLoop 14 (4 + k)).2.pos cExt =
      Weighting.weighed emergenceItems endoPostPos cExt :=
    total_congr (fun i => by show cond (cExt i) _ 0 = cond (cExt i) _ 0; rw [hpos i]) emergenceItems
  have hWeighedSafe : Weighting.weighed emergenceItems
      (closedOrbit wEndo emergentLoop 14 (4 + k)).2.pos cSafe =
      Weighting.weighed emergenceItems endoPostPos cSafe :=
    total_congr (fun i => by show cond (cSafe i) _ 0 = cond (cSafe i) _ 0; rw [hpos i]) emergenceItems
  have hSel : selectByOrder (closedOrbit wEndo emergentLoop 14 (4 + k)).2.pos = .safe := by
    dsimp only [selectByOrder]; rw [hWeighedExt, hWeighedSafe]; rfl
  have hAct : emergentLoop.act (closedOrbit wEndo emergentLoop 14 (4 + k)).2 = .safe := by
    show emergentAct (closedOrbit wEndo emergentLoop 14 (4 + k)).2 = .safe
    dsimp only [emergentAct]; rw [hph, hSel]
  exact ⟨hAct, hx⟩

end EndogenousEmergence

end Becoming
