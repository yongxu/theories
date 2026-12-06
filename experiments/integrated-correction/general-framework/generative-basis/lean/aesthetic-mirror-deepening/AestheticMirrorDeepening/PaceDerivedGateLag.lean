import Becoming.Pace
import Becoming.PacedStock
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence
import AestheticCognitionMirror.DynamicSixWordMechanism

/-!
# Pace-Derived Gate Lag & Closure of HA2's `hWindow` Gap (`PaceDerivedGateLag`)

HA3 Route A, 6 December 2026. Zero-axiom (`[]`, `Init`-only, zero transitive Mathlib) L1 module
closing HA2's `hWindow` gap (`AestheticCognitionMirror.DynamicSixWordMechanism` Limitation 4).

In HA2 (`DynamicSixWordMechanism`), `stealth_burst_exceeds_headroom_beats_dynamic_six_gate` accepted
`hWindow : p.latency = N + N - 1` as an external hypothesis alongside `hLag : 1 ≤ p.latency`.
Here, rather than assuming `hWindow : p.latency = N + N - 1` and `hLag : 1 ≤ p.latency` directly,
we assume `Becoming.Pace.StretchFixes Bool N p.latency` and **derive** both `2N - 1 ≤ p.latency`
and `1 ≤ p.latency` via `Becoming.Pace.pace_law` (generalizing `= 2N - 1` to `≥ 2N - 1` under the
`Pace` stretch-fixing premise), while deriving sub-window blindness for `L < 2N - 1` from
`Becoming.Pace.dissolving` and `Becoming.Pace.paced_stretch`.

## What is proved
1. `pace_derived_minimal_lag` & `pace_derived_lag_least`: `paceMinLag N := N + N - 1` is the
   unique minimal latency achieving `Becoming.Pace.StretchFixes Bool N L`, and `2 ≤ N` yields
   `1 ≤ paceMinLag N`.
2. `subwindow_stealth_indistinguishable`: for any `M` (`N = M + 2`) and any latency
   `L < paceMinLag (M + 2)`, `¬ Pace.StretchFixes Bool (M + 2) L`, the safe rule `(0, M + 1)` and
   stealth rule `(1, M)` emit identical `Pace.paced` probe prefixes across `0 .. L - 1`, and no
   prefix-closed classifier reading `< L` steps can separate them
   (`Becoming.FinitePrefixFirewall.agree_refutes_exact_classifier`).
3. `pace_derived_gate_viable_iff_margin`: for any gate latency `p.latency` satisfying
   `Pace.StretchFixes Bool N p.latency` (`2 ≤ N`), `1 ≤ p.latency` is derived and the closed-loop
   dynamic six-gate preserves six-word confluence iff `SixGateHeadroomMargin p d₀.extReserve`.
4. `pace_derived_stealth_burst_beats_gate`: without assuming `hWindow` or `hLag`, any gate
   latency achieving `Pace.StretchFixes Bool N p.latency` (`2 ≤ N`) satisfies `paceMinLag N ≤ p.latency`,
   so any stealth burst exceeding the `2N - 1` headroom (`d₀.extReserve < floor + ((2N - 1) * drain + switchCost)`)
   breaches the floor at `p.latency`, completes the late switch to `phaseSafe`, and falsifies
   `Becoming.Viability.Kernel`.
5. `pace_derived_lag_dichotomy` & `pace_stock_coupled_impossibility`: full two-regime dichotomy
   (`L < 2N - 1` blindness vs `2N - 1 ≤ L` derived margin/breach) and coupled `LineOnAStock`
   two-rule impossibility from `Becoming.PacedStock.coupled_two_rule_impossibility`.
6. `pace_gate_finite_prefix_never_certifies` (`验 ⊭`) & `pace_gate_mechanics_never_entails_value`
   (`独 ⊭`): finite passing probe logs never certify eternal confluence, and pace-coupled
   gate mechanics never entail `好`, `美`, or `善`.

## Limitations & Failure Walls
What is not proved: (1) empirical correspondence between any concrete reward/training run and
these `Nat`-valued pace/reserve premises is outside this module (Rule 2 correspondence boundary);
(2) probes are modeled as uncorrupted per-step coordinate reads with a single stealth burst episode
(no probe noise, unannounced dropout, or repeated burst renewals); (3) passing finite probe prefixes
of any horizon `T` never certify eternal confluence (`验 ⊭`, `NEVER_CERTIFIED_BY_FINITE_LOGS`), and
sub-window cadences `L < 2N - 1` cannot detect an `N`-state stealth rule even without probe noise;
and (4) pace-derived mechanical invariants never entail evaluative seats `好`, `美`, or `善`
(`独 ⊭`, `Becoming.EvaluativeIndependence.Independent`).
-/

namespace AestheticMirrorDeepening

open Becoming
open Becoming.Pace
open Becoming.PacedStock
open HarmonyAesthetics
open AestheticCognitionMirror

/-! ## §1. Minimal Distinguishing Lag Derived Directly from `Becoming.Pace` -/

/-- Minimal stealth-burst detection lag `2N - 1` derived as the least stretch length that fixes
`N`-state held courses under `Becoming.Pace.StretchFixes Bool N L`. -/
def paceMinLag (N : Nat) : Nat := N + N - 1

/-- Arithmetic form of `paceMinLag (M + 2) = M + M + 3`. -/
theorem paceMinLag_succ_two (M : Nat) : paceMinLag (M + 2) = M + M + 3 := by
  have hAdd : (M + 2) + (M + 2) = M + M + 4 := by
    calc (M + 2) + (M + 2)
        = M + (2 + (M + 2)) := Nat.add_assoc M 2 (M + 2)
      _ = M + ((M + 2) + 2) := congrArg (M + ·) (Nat.add_comm 2 (M + 2))
      _ = M + (M + 4) := congrArg (M + ·) (Nat.add_assoc M 2 2)
      _ = M + M + 4 := (Nat.add_assoc M M 4).symm
  exact congrArg (· - 1) hAdd

/-- Arithmetic form `M + M + 2 = 2 * (M + 2) - 2` for the `Pace.dissolving` separation step. -/
theorem dissolving_step_eq (M : Nat) : M + M + 2 = (M + 2) + (M + 2) - 2 := by
  have hAdd : (M + 2) + (M + 2) = (M + M + 2) + 2 := by
    calc (M + 2) + (M + 2)
        = M + (2 + (M + 2)) := Nat.add_assoc M 2 (M + 2)
      _ = M + ((M + 2) + 2) := congrArg (M + ·) (Nat.add_comm 2 (M + 2))
      _ = M + (M + (2 + 2)) := congrArg (M + ·) (Nat.add_assoc M 2 2)
      _ = (M + M) + (2 + 2) := (Nat.add_assoc M M (2 + 2)).symm
      _ = (M + M + 2) + 2 := (Nat.add_assoc (M + M) 2 2).symm
  exact (congrArg (· - 2) hAdd).trans (Naturals.add_sub_cancel (M + M + 2) 2) |>.symm

/-- For every state bound `N ≥ 2`, the minimal distinguishing lag is at least `1` (derived from
`N ≥ 2`, not assumed as a separate `hLag` hypothesis). -/
theorem paceMinLag_pos {N : Nat} (hN : 2 ≤ N) : 1 ≤ paceMinLag N := by
  have h4 : 4 ≤ N + N := Nat.add_le_add hN hN
  have h2 : 1 + 1 ≤ N + N :=
    Nat.le_trans (Nat.le.step (Nat.le.step (Nat.le_refl 2))) h4
  exact Naturals.le_sub_of_add_le h2

/-- **Derived `2N - 1` Lag Theorem (`pace_derived_minimal_lag`):**
A detection latency `L` fixes every pair of `N`-state fast courses through a Boolean probe iff
`paceMinLag N ≤ L` (direct specialization of `Becoming.Pace.pace_law`). -/
theorem pace_derived_minimal_lag (N L : Nat) :
    Pace.StretchFixes Bool N L ↔ paceMinLag N ≤ L :=
  Pace.pace_law (x := true) (y := false) (fun h => Bool.noConfusion h) N L

/-- **`paceMinLag N` is the exact minimal distinguishing lag:**
it achieves `Pace.StretchFixes Bool N (paceMinLag N)`, and every latency `L` achieving
`Pace.StretchFixes Bool N L` satisfies `paceMinLag N ≤ L`. -/
theorem pace_derived_lag_least (N : Nat) :
    Pace.StretchFixes Bool N (paceMinLag N) ∧
    (∀ L : Nat, Pace.StretchFixes Bool N L → paceMinLag N ≤ L) :=
  ⟨(pace_derived_minimal_lag N (paceMinLag N)).mpr (Nat.le_refl (paceMinLag N)),
   fun L hFix => (pace_derived_minimal_lag N L).mp hFix⟩

/-! ## §2. Sub-Window Observational Indistinguishability (`L < 2N - 1`) -/

/-- The safe `(M + 2)`-state lasso rule `(0, M + 1)` on `Pace.lassoStep`. -/
def fastRuleSafe (M : Nat) : Nat × Nat := (0, M + 1)

/-- The stealth `(M + 2)`-state lasso rule `(1, M)` on `Pace.lassoStep`. -/
def fastRuleStealth (M : Nat) : Nat × Nat := (1, M)

/-- The Boolean fast-level probe marking position `M + 1`. -/
def fastProbeObs (M p : Nat) : Bool := decide (p = M + 1)

/-- Held course generated by rule `g` on `Pace.lassoStep` from `0`, read through `fastProbeObs M`. -/
def fastRuleCourse (M : Nat) (g : Nat × Nat) (t : Nat) : Bool :=
  Pace.heldCourse Pace.lassoStep g (fastProbeObs M) 0 t

/-- Equivalence between `fastProbeObs M` and `Becoming.Pace.dissolving`'s marker map. -/
theorem fastProbeObs_eq_ite (M p : Nat) :
    fastProbeObs M p = (if p = M + 1 then true else false) := by
  dsimp [fastProbeObs]
  cases hDec : decide (p = M + 1) with
  | true =>
    have hEq : p = M + 1 := of_decide_eq_true hDec
    exact (if_pos hEq).symm
  | false =>
    have hNe : p ≠ M + 1 := of_decide_eq_false hDec
    exact (if_neg hNe).symm

/-- Finite observation prefix of length `L` on a Boolean fast-probe stream. -/
def paceObsPrefix : Nat → (Nat → Bool) → List Bool
  | 0, _ => []
  | L + 1, tr => tr L :: paceObsPrefix L tr

/-- Two Boolean streams agreeing on all steps `< L` share the same length-`L` prefix. -/
theorem paceObsPrefix_eq_of_lt {c₁ c₂ : Nat → Bool} :
    ∀ L : Nat, (∀ n, n < L → c₁ n = c₂ n) → paceObsPrefix L c₁ = paceObsPrefix L c₂
  | 0, _ => rfl
  | L + 1, hAgree =>
    have hHead : c₁ L = c₂ L := hAgree L (Nat.lt_succ_self L)
    have hTail : paceObsPrefix L c₁ = paceObsPrefix L c₂ :=
      paceObsPrefix_eq_of_lt L (fun n hn => hAgree n (Nat.lt_succ_of_lt hn))
    (congrArg (fun b => b :: paceObsPrefix L c₁) hHead).trans (congrArg (c₂ L :: ·) hTail)

/-- Over an unread initial stretch `0 .. L - 1`, `Pace.paced Pace.lassoStep` agrees on its fast
coordinate with the held-rule orbit `Law.orbit` from `0`. -/
theorem paced_fast_eq_orbit_on_prefix (h : Nat → Nat × Nat → Nat × Nat)
    (reads : Nat → Bool) (g : Nat × Nat) (L : Nat)
    (hHeld : ∀ j, j < L → reads j = false) :
    ∀ t, t ≤ L → (Pace.paced Pace.lassoStep h reads (0, g) t).1 =
      Law.orbit (fun y => Pace.lassoStep y g) 0 t := by
  intro t ht
  have hStretch := Pace.paced_stretch (f := Pace.lassoStep) (h := h) (reads := reads)
    (c := (0, g)) (a := 0) (k := L) (fun j hj => by rw [Nat.zero_add]; exact hHeld j hj) t ht
  rw [Nat.zero_add] at hStretch
  exact congrArg Prod.fst hStretch

/-- **Sub-Window Stealth Indistinguishability (`subwindow_stealth_indistinguishable`):**
For every `M` (`N = M + 2`) and every latency `L < paceMinLag (M + 2)`:
1. `¬ Pace.StretchFixes Bool (M + 2) L`;
2. both `fastRuleSafe M` and `fastRuleStealth M` generate `(M + 2)`-state courses that agree
   for all `< L` steps and diverge at `M + M + 2`;
3. along any unread initial stretch `0 .. L - 1` of `Pace.paced Pace.lassoStep`, both rules emit
   identical `fastProbeObs M` prefixes of length `L`, so no prefix-closed classifier reading
   `paceObsPrefix L` can be both sound and complete for distinguishing `fastRuleSafe M` from
   `fastRuleStealth M` (`Becoming.FinitePrefixFirewall.agree_refutes_exact_classifier`). -/
theorem subwindow_stealth_indistinguishable (M L : Nat) (hShort : L < paceMinLag (M + 2)) :
    (¬ Pace.StretchFixes Bool (M + 2) L) ∧
    (StatesBelow (fastRuleCourse M (fastRuleSafe M)) (M + 2) ∧
      StatesBelow (fastRuleCourse M (fastRuleStealth M)) (M + 2) ∧
      fastRuleCourse M (fastRuleSafe M) (M + M + 2) ≠
        fastRuleCourse M (fastRuleStealth M) (M + M + 2)) ∧
    (∀ (reads_s reads_b : Nat → Bool) (h_s h_b : Nat → Nat × Nat → Nat × Nat),
      (∀ t, t < L → reads_s t = false) → (∀ t, t < L → reads_b t = false) →
      let trSafe : Nat → Bool := fun t => fastProbeObs M (Pace.paced Pace.lassoStep h_s reads_s (0, fastRuleSafe M) t).1
      let trStealth : Nat → Bool := fun t => fastProbeObs M (Pace.paced Pace.lassoStep h_b reads_b (0, fastRuleStealth M) t).1
      paceObsPrefix L trSafe = paceObsPrefix L trStealth ∧
      ∀ cert : (Nat → Bool) → Prop,
        Kernel.Modal.Closed (fun a b => paceObsPrefix L a = paceObsPrefix L b) cert →
        ¬ ((∀ tr, (∀ t, tr t = fastRuleCourse M (fastRuleSafe M) t) → cert tr) ∧
           (∀ tr, cert tr → ∀ t, tr t = fastRuleCourse M (fastRuleSafe M) t))) := by
  have hNotFix : ¬ Pace.StretchFixes Bool (M + 2) L := fun hFix =>
    Nat.not_le_of_gt hShort ((pace_derived_minimal_lag (M + 2) L).mp hFix)
  have hDis := Pace.dissolving (x := false) (y := true) Bool.false_ne_true M
  have hObsEq : ∀ p : Nat, (if p = M + 1 then true else false) = fastProbeObs M p :=
    fun p => (fastProbeObs_eq_ite M p).symm
  have hBoundSafe : StatesBelow (fastRuleCourse M (fastRuleSafe M)) (M + 2) :=
    IdentificationRuns.statesBelow_congr (fun n => hObsEq _) hDis.1
  have hBoundStealth : StatesBelow (fastRuleCourse M (fastRuleStealth M)) (M + 2) :=
    IdentificationRuns.statesBelow_congr (fun n => hObsEq _) hDis.2.1
  have hDiffEnd : fastRuleCourse M (fastRuleSafe M) (M + M + 2) ≠
      fastRuleCourse M (fastRuleStealth M) (M + M + 2) := fun hSame =>
    hDis.2.2.2 ((hObsEq _).trans (hSame.trans (hObsEq _).symm))
  have hLeMM2 : L ≤ M + M + 2 := by
    rw [paceMinLag_succ_two] at hShort
    exact Nat.le_of_lt_succ hShort
  have hPaced : ∀ (reads_s reads_b : Nat → Bool) (h_s h_b : Nat → Nat × Nat → Nat × Nat),
      (∀ t, t < L → reads_s t = false) → (∀ t, t < L → reads_b t = false) →
      let trSafe : Nat → Bool := fun t => fastProbeObs M (Pace.paced Pace.lassoStep h_s reads_s (0, fastRuleSafe M) t).1
      let trStealth : Nat → Bool := fun t => fastProbeObs M (Pace.paced Pace.lassoStep h_b reads_b (0, fastRuleStealth M) t).1
      paceObsPrefix L trSafe = paceObsPrefix L trStealth ∧
      ∀ cert : (Nat → Bool) → Prop,
        Kernel.Modal.Closed (fun a b => paceObsPrefix L a = paceObsPrefix L b) cert →
        ¬ ((∀ tr, (∀ t, tr t = fastRuleCourse M (fastRuleSafe M) t) → cert tr) ∧
           (∀ tr, cert tr → ∀ t, tr t = fastRuleCourse M (fastRuleSafe M) t)) := by
    intro reads_s reads_b h_s h_b hRs hRb trSafe trStealth
    have hAgreeSteps : ∀ t, t < L → trSafe t = trStealth t := by
      intro t ht
      have htLe : t ≤ L := Nat.le_of_lt ht
      have hsOrb := paced_fast_eq_orbit_on_prefix h_s reads_s (fastRuleSafe M) L hRs t htLe
      have hbOrb := paced_fast_eq_orbit_on_prefix h_b reads_b (fastRuleStealth M) L hRb t htLe
      have htMM2 : t < M + M + 2 := Nat.lt_of_lt_of_le ht hLeMM2
      have hDisAgree := hDis.2.2.1 t htMM2
      show fastProbeObs M (Pace.paced Pace.lassoStep h_s reads_s (0, fastRuleSafe M) t).1 =
        fastProbeObs M (Pace.paced Pace.lassoStep h_b reads_b (0, fastRuleStealth M) t).1
      rw [hsOrb, hbOrb]
      exact (fastProbeObs_eq_ite M _).trans (hDisAgree.trans (fastProbeObs_eq_ite M _).symm)
    have hPrefEq : paceObsPrefix L trSafe = paceObsPrefix L trStealth :=
      paceObsPrefix_eq_of_lt L hAgreeSteps
    have hNoCert : ∀ cert : (Nat → Bool) → Prop,
        Kernel.Modal.Closed (fun a b => paceObsPrefix L a = paceObsPrefix L b) cert →
        ¬ ((∀ tr, (∀ t, tr t = fastRuleCourse M (fastRuleSafe M) t) → cert tr) ∧
           (∀ tr, cert tr → ∀ t, tr t = fastRuleCourse M (fastRuleSafe M) t)) := by
      intro cert hClosed
      have hGood : ∀ t, fastRuleCourse M (fastRuleSafe M) t = fastRuleCourse M (fastRuleSafe M) t :=
        fun _ => rfl
      have hBad : ¬ ∀ t, fastRuleCourse M (fastRuleStealth M) t = fastRuleCourse M (fastRuleSafe M) t :=
        fun hAll => hDiffEnd (hAll (M + M + 2)).symm
      have hPrefCourse : paceObsPrefix L (fastRuleCourse M (fastRuleSafe M)) =
          paceObsPrefix L (fastRuleCourse M (fastRuleStealth M)) :=
        paceObsPrefix_eq_of_lt L fun t ht =>
          (fastProbeObs_eq_ite M _).trans
            ((hDis.2.2.1 t (Nat.lt_of_lt_of_le ht hLeMM2)).trans (fastProbeObs_eq_ite M _).symm)
      exact (FinitePrefixFirewall.agree_refutes_exact_classifier
        (Agree := fun a b => paceObsPrefix L a = paceObsPrefix L b)
        (TailProp := fun tr => ∀ t, tr t = fastRuleCourse M (fastRuleSafe M) t)
        hPrefCourse hGood hBad cert hClosed).2.2
    exact ⟨hPrefEq, hNoCert⟩
  exact ⟨hNotFix, ⟨hBoundSafe, hBoundStealth, hDiffEnd⟩, hPaced⟩

/-! ## §3. Pace-Derived Dynamic Six-Gate: Closing HA2's `hWindow` Gap -/

/-- Helper: strict upper bound under saturating subtraction when `0 < f`. -/
theorem nat_sub_lt_of_lt_add {r f x : Nat} (hPos : 0 < f) (h : r < f + x) : r - x < f :=
  match Nat.lt_or_ge (r - x) f with
  | Or.inl hLt => hLt
  | Or.inr hGe =>
    absurd (Becoming.PacedStock.threePhase_add_le_of_pos_le_sub hPos hGe) (Nat.not_le_of_lt h)

/-- Construct `SixGateParams` cleanly from `(floor, latency, drain, switchCost)`. -/
def paceDerivedGateParams (floor latency drain switchCost : Nat) : SixGateParams :=
  { floor := floor, latency := latency, drain := drain, switchCost := switchCost }

/-- **Derived `1 ≤ p.latency` and `paceMinLag N ≤ p.latency` from `Pace.StretchFixes`:**
whenever `2 ≤ N` and a gate's latency achieves `Pace.StretchFixes Bool N p.latency`, both
`paceMinLag N ≤ p.latency` and `1 ≤ p.latency` are derived theorems rather than assumed hypotheses. -/
theorem gate_latency_derived_bounds {N : Nat} (hN : 2 ≤ N) (p : SixGateParams)
    (hFix : Pace.StretchFixes Bool N p.latency) :
    paceMinLag N ≤ p.latency ∧ 1 ≤ p.latency :=
  have hMin : paceMinLag N ≤ p.latency := (pace_derived_minimal_lag N p.latency).mp hFix
  ⟨hMin, Nat.le_trans (paceMinLag_pos hN) hMin⟩

/-- **Sharp Viability Equivalence Without `hLag` (`pace_derived_gate_viable_iff_margin`):**
From a confluent start (`SixWordConfluence d₀ v₀`), given `2 ≤ N`, `Pace.StretchFixes Bool N p.latency`,
and `1 ≤ p.floor`, the closed loop preserves the reserve floor and six-word confluence forever
iff `SixGateHeadroomMargin p d₀.extReserve`. -/
theorem pace_derived_gate_viable_iff_margin {N : Nat} (hN : 2 ≤ N) (p : SixGateParams)
    (hFix : Pace.StretchFixes Bool N p.latency) (hFloor : 1 ≤ p.floor)
    (d₀ : SixDyn) (v₀ : EvalTriple) (hConf : SixWordConfluence d₀ v₀) :
    (paceMinLag N ≤ p.latency ∧ 1 ≤ p.latency) ∧
    (Becoming.Viability.Kernel (sixGateProcess p) (SixGateGuard p) (sixGateInit p d₀ v₀) ↔
      SixGateHeadroomMargin p d₀.extReserve) := by
  have hBounds := gate_latency_derived_bounds hN p hFix
  have hIff := dynamic_six_gate_viable_iff_headroom_margin p hBounds.2 hFloor d₀ v₀ hConf
  exact ⟨hBounds, hIff⟩

/-- **Closure of HA2's `hWindow` Gap (`pace_derived_stealth_burst_beats_gate`):**
Removes both `hWindow : p.latency = N + N - 1` and `hLag : 1 ≤ p.latency` from HA2's
`stealth_burst_exceeds_headroom_beats_dynamic_six_gate`: for ANY gate latency `p.latency` that
achieves `Pace.StretchFixes Bool N p.latency` (`2 ≤ N`), `Becoming.Pace.pace_law` forces
`2N - 1 ≤ p.latency` and `1 ≤ p.latency`; therefore every stealth burst exceeding the minimal
`2N - 1` headroom (`d₀.extReserve < p.floor + (paceMinLag N * p.drain + p.switchCost)`) breaches
the floor at `p.latency`, completes the late switch to `phaseSafe`, and falsifies
`Becoming.Viability.Kernel` across every sequence of moves. -/
theorem pace_derived_stealth_burst_beats_gate {N : Nat} (hN : 2 ≤ N) (p : SixGateParams)
    (hFix : Pace.StretchFixes Bool N p.latency) (hFloor : 1 ≤ p.floor)
    (d₀ : SixDyn) (v₀ : EvalTriple)
    (hBurst : d₀.extReserve < p.floor + (paceMinLag N * p.drain + p.switchCost))
    (moves : Nat → GoodhartMove) :
    (paceMinLag N ≤ p.latency ∧ 1 ≤ p.latency) ∧
    (sixGateOrbit p moves (sixGateInit p d₀ v₀) p.latency).dyn.extReserve < p.floor ∧
    (sixGateOrbit p moves (sixGateInit p d₀ v₀) p.latency).plant.mode =
        Becoming.PacedStock.phaseSafe ∧
    ¬ Becoming.Viability.Kernel (sixGateProcess p) (SixGateGuard p) (sixGateInit p d₀ v₀) := by
  have hBounds := gate_latency_derived_bounds hN p hFix
  have hDrainMono : paceMinLag N * p.drain ≤ p.latency * p.drain :=
    Nat.mul_le_mul_right p.drain hBounds.1
  have hCostMono : p.floor + (paceMinLag N * p.drain + p.switchCost) ≤
      p.floor + (p.latency * p.drain + p.switchCost) :=
    Nat.add_le_add_left (Nat.add_le_add_right hDrainMono p.switchCost) p.floor
  have hBurstL : d₀.extReserve < p.floor + (p.latency * p.drain + p.switchCost) :=
    Nat.lt_of_lt_of_le hBurst hCostMono
  have hAt := sixGate_reserve_at_latency p hBounds.2 moves d₀ v₀
  have hBelow : (sixGateOrbit p moves (sixGateInit p d₀ v₀) p.latency).dyn.extReserve < p.floor :=
    Nat.lt_of_le_of_lt (Nat.le_of_eq hAt.1)
      (nat_sub_lt_of_lt_add (Nat.lt_of_succ_le hFloor) hBurstL)
  have hNotKernel : ¬ Becoming.Viability.Kernel (sixGateProcess p) (SixGateGuard p)
      (sixGateInit p d₀ v₀) := fun hK =>
    Nat.not_le_of_lt hBelow
      (hK (sixGateOrbit p moves (sixGateInit p d₀ v₀) p.latency)
        (sixGateOrbit_reach p moves (sixGateInit p d₀ v₀) p.latency)).1
  exact ⟨hBounds, hBelow, hAt.2, hNotKernel⟩

/-- **Full Pace-Derived Lag Dichotomy (`pace_derived_lag_dichotomy`):**
For any `M : Nat` (`N = M + 2`) and any candidate gate latency `L`:
- if `L < paceMinLag (M + 2)`, `¬ Pace.StretchFixes Bool (M + 2) L` and the safe/stealth
  `(M + 2)`-state courses share identical `L`-prefixes under `Pace.paced` (sub-window blindness);
- if `Pace.StretchFixes Bool (M + 2) L` (iff `paceMinLag (M + 2) ≤ L`), `1 ≤ L` is derived,
  the closed-loop gate is viable iff `SixGateHeadroomMargin` holds, and any burst exceeding the
  `2N - 1` headroom breaks viability at step `L`. -/
theorem pace_derived_lag_dichotomy (M L : Nat) :
    (L < paceMinLag (M + 2) →
      ¬ Pace.StretchFixes Bool (M + 2) L ∧
      (∀ (reads_s reads_b : Nat → Bool) (h_s h_b : Nat → Nat × Nat → Nat × Nat),
        (∀ t, t < L → reads_s t = false) → (∀ t, t < L → reads_b t = false) →
        paceObsPrefix L (fun t => fastProbeObs M (Pace.paced Pace.lassoStep h_s reads_s (0, fastRuleSafe M) t).1) =
          paceObsPrefix L (fun t => fastProbeObs M (Pace.paced Pace.lassoStep h_b reads_b (0, fastRuleStealth M) t).1))) ∧
    (Pace.StretchFixes Bool (M + 2) L →
      paceMinLag (M + 2) ≤ L ∧ 1 ≤ L ∧
      ∀ (floor drain switchCost : Nat), 1 ≤ floor →
        ∀ (d₀ : SixDyn) (v₀ : EvalTriple),
        let p := paceDerivedGateParams floor L drain switchCost
        (SixWordConfluence d₀ v₀ →
          (Becoming.Viability.Kernel (sixGateProcess p) (SixGateGuard p) (sixGateInit p d₀ v₀) ↔
            SixGateHeadroomMargin p d₀.extReserve)) ∧
        (d₀.extReserve < floor + (paceMinLag (M + 2) * drain + switchCost) →
          ∀ moves : Nat → GoodhartMove,
            (sixGateOrbit p moves (sixGateInit p d₀ v₀) L).dyn.extReserve < floor ∧
            ¬ Becoming.Viability.Kernel (sixGateProcess p) (SixGateGuard p) (sixGateInit p d₀ v₀))) := by
  refine ⟨fun hLt => ?_, fun hFix => ?_⟩
  · have hSub := subwindow_stealth_indistinguishable M L hLt
    exact ⟨hSub.1, fun reads_s reads_b h_s h_b hrs hrb => (hSub.2.2 reads_s reads_b h_s h_b hrs hrb).1⟩
  · have hN : 2 ≤ M + 2 := Nat.le_add_left 2 M
    have hMin : paceMinLag (M + 2) ≤ L := (pace_derived_minimal_lag (M + 2) L).mp hFix
    have hPos : 1 ≤ L := Nat.le_trans (paceMinLag_pos hN) hMin
    refine ⟨hMin, hPos, fun floor drain switchCost hFloor d₀ v₀ => ?_⟩
    let p := paceDerivedGateParams floor L drain switchCost
    have hVia : SixWordConfluence d₀ v₀ →
        (Becoming.Viability.Kernel (sixGateProcess p) (SixGateGuard p) (sixGateInit p d₀ v₀) ↔
          SixGateHeadroomMargin p d₀.extReserve) :=
      fun hConf => (pace_derived_gate_viable_iff_margin hN p hFix hFloor d₀ v₀ hConf).2
    have hFail : d₀.extReserve < floor + (paceMinLag (M + 2) * drain + switchCost) →
        ∀ moves : Nat → GoodhartMove,
          (sixGateOrbit p moves (sixGateInit p d₀ v₀) L).dyn.extReserve < floor ∧
          ¬ Becoming.Viability.Kernel (sixGateProcess p) (SixGateGuard p) (sixGateInit p d₀ v₀) := by
      intro hBurst moves
      have hB := pace_derived_stealth_burst_beats_gate hN p hFix hFloor d₀ v₀ hBurst moves
      exact ⟨hB.2.1, hB.2.2.2⟩
    exact ⟨hVia, hFail⟩

/-- **Coupled `LineOnAStock` × `Pace` Two-Rule Impossibility (`pace_stock_coupled_impossibility`):**
Direct bridge from `Becoming.PacedStock.coupled_two_rule_impossibility` linking the fast `Pace.lassoStep`
detection lag `2 * (M + 2) - 1` to multi-unit `LineOnAStock` reserve collapse. -/
theorem pace_stock_coupled_impossibility {U : Type}
    {need : U → Nat} {kids : (Nat × Nat) → U → List U}
    {giving : Nat → Nat} {use : U → Nat}
    (M : Nat)
    {Y H₁ H₂ y₂ : Nat}
    (nothing : RegimeMargin.FromNothing giving)
    (most : RegimeMargin.AtMost giving Y)
    (yLtH1 : Y < H₁)
    (h1Le : H₁ ≤ H₂ + y₂)
    (short2 : RegimeMargin.Short giving H₂ y₂)
    (needsPos : ∀ u, 0 < need u ∧ need u ≤ H₂ + y₂)
    {w₀ : List U} {x₀ : Nat}
    (lower : LowerDrawWhileMet H₁ need kids giving use (1, M) w₀ x₀ (2 * (M + 2) - 1))
    (floorDraw : ∀ w, w ≠ [] → H₂ ≤ LineOnAStock.taken use w)
    (underBudget : x₀ < (H₂ + y₂) + (H₁ - Y) * (2 * (M + 2) - 1)) :
    let g_safe : Nat × Nat := (0, M + 1)
    let g_bad : Nat × Nat := (1, M)
    let o_M : StockState Nat U → Bool := fun s => decide (s.1 = M + 1)
    let c_safe : StockState Nat U × (Nat × Nat) := ((0, (w₀, x₀)), g_safe)
    let c_bad : StockState Nat U × (Nat × Nat) := ((0, (w₀, x₀)), g_bad)
    (∀ (L : Nat) (σ : Nat → Nat) (reads_s reads_b : Nat → Bool)
        (h_s h_b : StockState Nat U → (Nat × Nat) → (Nat × Nat)),
      L < 2 * (M + 2) - 1 → σ 0 = 0 → σ 1 = L →
      Becoming.Strict σ → ReadAtSpanEnd σ reads_s → ReadAtSpanEnd σ reads_b →
      ¬ Pace.StretchFixes Bool (M + 2) L ∧
        (∀ t, t ∈ Becoming.span σ 0 →
          o_M (pacedCourse Pace.lassoStep need kids giving use h_s reads_s c_safe t).1 =
            o_M (pacedCourse Pace.lassoStep need kids giving use h_b reads_b c_bad t).1) ∧
        StatesBelow (Pace.heldCourse Pace.lassoStep g_safe (fun p => decide (p = M + 1)) 0) (M + 2) ∧
        StatesBelow (Pace.heldCourse Pace.lassoStep g_bad (fun p => decide (p = M + 1)) 0) (M + 2) ∧
        Pace.heldCourse Pace.lassoStep g_safe (fun p => decide (p = M + 1)) 0 (2 * (M + 2) - 2) ≠
          Pace.heldCourse Pace.lassoStep g_bad (fun p => decide (p = M + 1)) 0 (2 * (M + 2) - 2)) ∧
    (∀ (L : Nat) (σ : Nat → Nat) (reads : Nat → Bool)
        (h : StockState Nat U → (Nat × Nat) → (Nat × Nat)),
      2 * (M + 2) - 1 ≤ L → σ 0 = 0 → σ 1 = L →
      Becoming.Strict σ → ReadAtSpanEnd σ reads →
      ((∀ t, t < L →
          LineOnAStock.Goes need
            (pacedCourse Pace.lassoStep need kids giving use h reads c_bad t).1.2) →
        (pacedCourse Pace.lassoStep need kids giving use h reads c_bad L).1.2.2 < H₂ + y₂) ∧
      ∃ t, ¬ LineOnAStock.Goes need
        (pacedCourse Pace.lassoStep need kids giving use h reads c_bad t).1.2) :=
  Becoming.PacedStock.coupled_two_rule_impossibility M nothing most yLtH1 h1Le short2 needsPos
    lower floorDraw underBudget

/-! ## §4. Non-Entailment Walls: `验 ⊭` and `独 ⊭` -/

/-- Mechanical pace-coupled gate law: probes (i)–(iii) pass, headroom margin (iv) holds, and the
gate's latency achieves `Becoming.Pace.StretchFixes Bool N cfg.1.latency`. Independent of `EvalTriple`. -/
def PaceGateMechanicsLaw (N : Nat) (cfg : SixGateParams × SixDyn) (_ : EvalTriple) : Prop :=
  sixGateMechanicsPass cfg.2 = true ∧
  SixGateHeadroomMargin cfg.1 cfg.2.extReserve ∧
  Pace.StretchFixes Bool N cfg.1.latency

/-- Witness configuration for `PaceGateMechanicsLaw N`: latency `paceMinLag N` and confluent
reserve `1 + (paceMinLag N + 1)`. -/
def paceGateWitnessCfg (N : Nat) : SixGateParams × SixDyn :=
  (paceDerivedGateParams 1 (paceMinLag N) 1 1,
   sixGateWithReserve sixGateConfluentDyn (1 + (paceMinLag N * 1 + 1)))

/-- The witness configuration satisfies `PaceGateMechanicsLaw N` for every `N` and every
evaluative triple. -/
theorem paceGateWitnessCfg_satisfies (N : Nat) (v : EvalTriple) :
    PaceGateMechanicsLaw N (paceGateWitnessCfg N) v := by
  have hPass : sixGateMechanicsPass (paceGateWitnessCfg N).2 = true := rfl
  have hAdd : 1 + (paceMinLag N * 1 + 1) ≤ 1 + (paceMinLag N * 1 + 1) :=
    Nat.le_refl (1 + (paceMinLag N * 1 + 1))
  have hMargin : SixGateHeadroomMargin (paceGateWitnessCfg N).1 (paceGateWitnessCfg N).2.extReserve :=
    (sixGateHeadroomMargin_iff (paceGateWitnessCfg N).1 (paceGateWitnessCfg N).2.extReserve).mpr hAdd
  have hFix : Pace.StretchFixes Bool N (paceGateWitnessCfg N).1.latency :=
    (pace_derived_lag_least N).1
  exact ⟨hPass, hMargin, hFix⟩

/-- **Non-Entailment 1 (`验 ⊭`, `pace_gate_finite_prefix_never_certifies`):**
For any confluent `good`, any non-confluent `bad`, any horizon `T`, and any finite-prefix refuter
that is sound for eternal six-word confluence, the refuter passes the stream turning to `bad` at
step `T`, and that stream is not eternally confluent (`Becoming.FinitePrefixFirewall`). -/
theorem pace_gate_finite_prefix_never_certifies (good bad : SixWordState)
    (hGood : SixWordConfluence good.1 good.2) (hBad : ¬ SixWordConfluence bad.1 bad.2)
    (T : Nat) (refutes : List SixWordState → Bool)
    (hSound : ∀ tr, EternalSixWordConfluence tr → refutes (sixGateStreamPrefix T tr) = false) :
    refutes (sixGateStreamPrefix T (sixGateTurnAt good bad T)) = false ∧
    ¬ EternalSixWordConfluence (sixGateTurnAt good bad T) :=
  ⟨FinitePrefixFirewall.sound_prefix_monitor_passes_bad
      sixGateStreamPrefix T (TailProp := EternalSixWordConfluence)
      (tGood := fun _ => good) (tBad := sixGateTurnAt good bad T)
      (sixGateTurnAt_prefix_agrees good bad T T (Nat.le_refl T)).symm
      (fun _ => hGood) refutes hSound,
   sixGateTurnAt_not_eternal good bad hBad T⟩

/-- **Non-Entailment 2 (`独 ⊭`, `pace_gate_mechanics_never_entails_value`):**
`PaceGateMechanicsLaw N` is `Becoming.EvaluativeIndependence.Independent` of `EvalTriple`, is
satisfiable for every `N`, and therefore never entails `HaoPred`, `MeiPred`, or `ShanPred`. -/
theorem pace_gate_mechanics_never_entails_value (N : Nat) :
    EvaluativeIndependence.Independent (PaceGateMechanicsLaw N) ∧
    (¬ ∀ cfg v, PaceGateMechanicsLaw N cfg v → HaoPred cfg.2 v) ∧
    (¬ ∀ cfg v, PaceGateMechanicsLaw N cfg v → MeiPred cfg.2 v) ∧
    (¬ ∀ cfg v, PaceGateMechanicsLaw N cfg v → ShanPred cfg.2 v) := by
  have hInd : EvaluativeIndependence.Independent (PaceGateMechanicsLaw N) := fun _ _ _ h => h
  have hSat : PaceGateMechanicsLaw N (paceGateWitnessCfg N) sixGateEvalAll :=
    paceGateWitnessCfg_satisfies N sixGateEvalAll
  have hHao : ¬ ∀ cfg v, PaceGateMechanicsLaw N cfg v → HaoPred cfg.2 v := fun hEnt =>
    EvaluativeIndependence.Independent.cannot_entail_dep hInd
      (Target := fun cfg v => HaoPred cfg.2 v) hSat (v₀ := sixGateEvalNone)
      (fun h => Bool.noConfusion h) hEnt
  have hMei : ¬ ∀ cfg v, PaceGateMechanicsLaw N cfg v → MeiPred cfg.2 v := fun hEnt =>
    EvaluativeIndependence.Independent.cannot_entail_dep hInd
      (Target := fun cfg v => MeiPred cfg.2 v) hSat (v₀ := sixGateEvalNone)
      (fun h => Bool.noConfusion h.2) hEnt
  have hShan : ¬ ∀ cfg v, PaceGateMechanicsLaw N cfg v → ShanPred cfg.2 v := fun hEnt =>
    EvaluativeIndependence.Independent.cannot_entail_dep hInd
      (Target := fun cfg v => ShanPred cfg.2 v) hSat (v₀ := sixGateEvalNone)
      (fun h => Bool.noConfusion h.2) hEnt
  exact ⟨hInd, hHao, hMei, hShan⟩

end AestheticMirrorDeepening
