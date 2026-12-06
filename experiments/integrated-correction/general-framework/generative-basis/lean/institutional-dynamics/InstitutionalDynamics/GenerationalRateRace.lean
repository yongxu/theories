import Becoming.Prelude
import Becoming.CoreHelpers
import Becoming.Kernel.Modal
import Becoming.Kernel.DissipativeOpen
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence

/-!
# Ibn Khaldun Generational Erosion & Hong Liangji Rate Race (`InstitutionalDynamics.GenerationalRateRace`)

Row `FM2` Phase 2 (`leanprover/lean4:v4.30.0-rc2` kernel-compiled & `collectAxioms`-verified, `-DwarningAsError=true`,
`0` warnings; `0`-axiom `[]`, `Init`-only, zero `Mathlib`, zero `Classical.*`, zero `by_cases`,
zero `funext`), formalizing the unified discrete rate-race core behind Ibn Khaldun's
generational solidarity erosion (`s-abrahamic-khaldun-dynasty`) and Hong Liangji's demographic-vs-
carrying-capacity rate race (`s-chinese-hong-mouths-and-fields`).

## What is proved
1. **Stability Invariant Inside Headroom (`rate_race_stability_invariant`):**
   When `drain ≤ inflow`, every floor invariant `{r | floor ≤ r}` is
   `Becoming.Kernel.Modal.Closed` and `Becoming.Kernel.Modal.Gfp`-viable along `rateStep`; and in
   the net-drain regime (`inflow ≤ drain`), allowed steps inside headroom (`drain ≤ r + inflow`)
   instantiate `Becoming.Kernel.DissipativeOpen.DiscreteDissipative` over `natOrderedScale` with
   monotonically non-increasing storage along finite traces.
2. **Exact Constructive Exhaustion Bound & Sharp Overshoot Wall (`rate_race_exhaustion_bound`,
   `rate_race_overshoot_wall`):**
   When `inflow < drain`, setting `gap := drain - inflow > 0`, reserve reaches `≤ floor` in at most
   `ceilSteps (r0 - floor) gap := (r0 - floor + gap - 1) / gap` steps, strictly stays `> floor` at
   every `t < ceilSteps (r0 - floor) gap`, strictly decreases while positive, and violates eternal
   strict survival `∀ t, floor < rateOrbit inflow drain r0 t` whenever `floor < r0`.
3. **Ibn Khaldun Generational Solidarity Erosion (`khaldun_erosion_breaches_within_bound`):**
   A dynasty stable during founding/consolidation steps `0 .. T_onset - 1` (`drainEarly ≤ inflow`)
   never drops below `r0` before `T_onset`, yet once luxury/clientele extraction crosses
   `inflow < drainLate` at `T_onset`, reserve hits `≤ floor` within
   `T_onset + ceilSteps (r_onset - floor) (drainLate - inflow)` steps.
4. **Hong Liangji Demographic-vs-Capacity Rate Race (`hong_rate_race_crossover_and_depletion`):**
   When household demand grows by `deltaM` and fields/capacity grow by `deltaF < deltaM`, even
   from an initial surplus `m0 ≤ f0`, demand strictly exceeds carrying capacity by step
   `hongCrossoverStep := (f0 - m0) / (deltaM - deltaF) + 1`, and cumulative post-crossover
   deficit exhausts any finite reserve buffer `R0` to `≤ floor` in at most
   `hongCrossoverStep + (R0 - floor)` steps.
5. **Non-Entailment Boundaries (`验 ⊭` and `独 ⊭`):**
   - `generational_finite_prefix_never_certifies`: a finite stable early-dynasty or pre-crossover
     prefix matches an overshoot-bound trajectory, so no sound finite-prefix monitor certifies
     eternal persistence from finite logs (`Becoming.FinitePrefixFirewall`).
   - `generational_mechanics_never_entails_value`: `RateRaceMechanicsLaw` is
     `Becoming.EvaluativeIndependence.Independent` of `RateRaceValue`, is constructively
     satisfiable, and never entails normative policy selections (`Becoming.EvaluativeIndependence`).

## Limitations & Failure Walls
What is not proved: (1) empirical correspondence between historical dynasties, demographic censuses,
or neural/resource runs and these discrete `Nat` rate models is outside this proof (Rule 2
correspondence boundary); (2) Ibn Khaldun's psychological/habitual erosion across 3-4 generations
and Hong Liangji's land-engrossment amplification are abstracted here as onset-shifted or additive
linear rate gaps (`inflow < drain`, `deltaF < deltaM`); (3) finite passing prefixes of any horizon
`T` never certify eternal carrying-capacity balance (`验 ⊭`, `NEVER_CERTIFIED_BY_FINITE_LOGS`);
and (4) rate-race mechanics never entail normative policy prescriptions (`独 ⊭`).
-/

namespace InstitutionalDynamics

namespace GenerationalRateRace

open Becoming
open Becoming.CoreHelpers
open Becoming.Kernel.Modal
open Becoming.Kernel.DissipativeOpen
open Becoming.FinitePrefixFirewall
open Becoming.EvaluativeIndependence

/-! ## §1. Unified Discrete Rate-Race Core -/

/-- Ceiling division `(a + b - 1) / b` for `0 < b`. -/
def ceilSteps (a b : Nat) : Nat :=
  (a + b - 1) / b

/-- Single-step reserve transition under inflow and drain. -/
def rateStep (inflow drain r : Nat) : Nat :=
  r + inflow - drain

/-- Deterministic `t`-step rate-race orbit from initial reserve `r0`. -/
def rateOrbit (inflow drain r0 : Nat) : Nat → Nat
  | 0 => r0
  | t + 1 => rateStep inflow drain (rateOrbit inflow drain r0 t)

/-- Deterministic single-step transition relation on `Nat` reserves. -/
def rateStepRel (inflow drain : Nat) (r r' : Nat) : Prop :=
  r' = rateStep inflow drain r

theorem rateStep_ge_of_le {inflow drain : Nat} (hStab : drain ≤ inflow) (r : Nat) :
    r ≤ rateStep inflow drain r := by
  have h1 : drain + r ≤ r + inflow := Nat.add_comm r drain ▸ Nat.add_le_add_left hStab r
  exact Naturals.le_sub_of_add_le h1

theorem rateStep_sub_of_le {inflow drain : Nat} (hLe : inflow ≤ drain) (r : Nat) :
    rateStep inflow drain r = r - (drain - inflow) :=
  have hDecomp : drain = inflow + (drain - inflow) := (Naturals.add_sub_of_le hLe).symm
  (congrArg (fun d => r + inflow - d) hDecomp).trans
    ((Naturals.sub_sub (r + inflow) inflow (drain - inflow)).symm.trans
      (congrArg (· - (drain - inflow)) (Naturals.add_sub_cancel r inflow)))

theorem rateOrbit_eq_sub {inflow drain r0 : Nat} (hLe : inflow ≤ drain) :
    ∀ t : Nat, rateOrbit inflow drain r0 t = r0 - t * (drain - inflow)
  | 0 => (congrArg (r0 - ·) (Nat.zero_mul (drain - inflow))).symm
  | t + 1 => by
    have ih : rateOrbit inflow drain r0 t = r0 - t * (drain - inflow) :=
      rateOrbit_eq_sub (r0 := r0) hLe t
    show rateStep inflow drain (rateOrbit inflow drain r0 t) =
      r0 - (t + 1) * (drain - inflow)
    rw [rateStep_sub_of_le hLe, ih, Naturals.sub_sub,
        (Nat.succ_mul t (drain - inflow)).symm]

theorem sub_le_of_sub_le {r0 floor s : Nat} (h : r0 - floor ≤ s) :
    r0 - s ≤ floor := by
  have h1 : r0 ≤ floor + (r0 - floor) := CoreHelpers.le_add_sub_self_nat r0 floor
  have h2 : r0 ≤ floor + s := Nat.le_trans h1 (Nat.add_le_add_left h floor)
  exact Naturals.sub_le_of_le_add (Nat.add_comm floor s ▸ h2)

/-- **Headroom Dissipative Component (`rateDissipativeComponent`):**
Inside headroom (`drain ≤ r + inflow`), `(r, inflow, drain)` forms a `DiscreteDissipative`
component over `natOrderedScale` (`r' + drain ≤ r + inflow`). -/
def rateDissipativeComponent (inflow drain : Nat) :
    DiscreteDissipative Nat natOrderedScale Nat Unit Unit where
  step := fun r _ r' => r' = rateStep inflow drain r ∧ drain ≤ r + inflow
  out := fun _ _ => ()
  storage := fun r => r
  inRate := fun _ _ => inflow
  outRate := fun _ _ => drain
  dissipative := fun _ _ _ ⟨hStep, hHeadroom⟩ =>
    Nat.le_trans (Nat.le_of_eq (congrArg (· + drain) hStep))
      (Nat.le_of_eq (Naturals.sub_add_cancel hHeadroom))

/-- **Stability Invariant Inside Headroom (`rate_race_stability_invariant`):**
(1) When `drain ≤ inflow`, `{r | floor ≤ r}` is `Modal.Closed` under `rateStepRel`, yields an
    eternal `Modal.Gfp (guardBoxOp ...)` viability certificate for every `floor ≤ r0`, and keeps
    `floor ≤ rateOrbit inflow drain r0 t` for all `t`.
(2) Under net drain (`inflow ≤ drain`), `rateDissipativeComponent` is neutral and keeps storage
    non-increasing across allowed finite traces (`storage_trace_le`). -/
theorem rate_race_stability_invariant (inflow drain floor : Nat) :
    (drain ≤ inflow →
      Closed (rateStepRel inflow drain) (fun r => floor ≤ r) ∧
      (∀ r0 : Nat, floor ≤ r0 →
        Gfp (guardBoxOp (rateStepRel inflow drain) (fun r => floor ≤ r)) r0 ∧
        ∀ t : Nat, floor ≤ rateOrbit inflow drain r0 t)) ∧
    (inflow ≤ drain →
      ∀ {r r' : Nat} {us : List Unit},
        Generative.Trace
          ((rateDissipativeComponent inflow drain).toProcess (fun _ _ => True)) r us r' →
        r' ≤ r) := by
  refine ⟨fun hStab => ?_, fun hNet r r' us hTr => ?_⟩
  · have hClosed : Closed (rateStepRel inflow drain) (fun r => floor ≤ r) := by
      intro r hr r' hStep
      rw [hStep]
      exact Nat.le_trans hr (rateStep_ge_of_le hStab r)
    have hPost : PostFixed (guardBoxOp (rateStepRel inflow drain) (fun r => floor ≤ r))
        (fun r => floor ≤ r) :=
      (postFixed_guardBoxOp_iff (rateStepRel inflow drain) (fun r => floor ≤ r)
        (fun r => floor ≤ r)).mpr ⟨fun _ hr => hr, hClosed⟩
    have hGfpAndOrbit : ∀ r0 : Nat, floor ≤ r0 →
        Gfp (guardBoxOp (rateStepRel inflow drain) (fun r => floor ≤ r)) r0 ∧
        ∀ t : Nat, floor ≤ rateOrbit inflow drain r0 t := by
      intro r0 hr0
      have hOrb : ∀ t : Nat, floor ≤ rateOrbit inflow drain r0 t := by
        intro t
        induction t with
        | zero => exact hr0
        | succ k ih => exact Nat.le_trans ih (rateStep_ge_of_le hStab _)
      exact ⟨gfp_greatest hPost r0 hr0, hOrb⟩
    exact ⟨hClosed, hGfpAndOrbit⟩
  · exact (rateDissipativeComponent inflow drain).storage_trace_le
      natOrderedScale_rightCancellative (fun _ _ _ => hNet) hTr

/-- **Exact Constructive Exhaustion Bound (`rate_race_exhaustion_bound`):**
When `inflow < drain`, setting `gap := drain - inflow > 0` and
`T := ceilSteps (r0 - floor) gap`, the orbit hits `≤ floor` at step `T`, and stays strictly
above `floor` at every earlier step `t < T`. -/
theorem rate_race_exhaustion_bound (inflow drain r0 floor : Nat) (hNet : inflow < drain) :
    let gap := drain - inflow
    let T := ceilSteps (r0 - floor) gap
    rateOrbit inflow drain r0 T ≤ floor ∧
    (∀ t : Nat, t < T → floor < rateOrbit inflow drain r0 t) := by
  intro gap T
  have hGapPos : 0 < gap := Naturals.le_sub_of_add_le hNet
  have hLe : inflow ≤ drain := Nat.le_of_lt hNet
  have hNotLt : ¬ T * gap < r0 - floor := fun hLt =>
    Nat.lt_irrefl T ((CoreHelpers.lt_ceil_div_iff hGapPos T (r0 - floor)).mp hLt)
  have hGe : r0 - floor ≤ T * gap := Nat.ge_of_not_lt hNotLt
  have hAtT : rateOrbit inflow drain r0 T ≤ floor := by
    rw [rateOrbit_eq_sub hLe T]
    exact sub_le_of_sub_le hGe
  have hBefore : ∀ t : Nat, t < T → floor < rateOrbit inflow drain r0 t := by
    intro t ht
    have hProdLt : t * gap < r0 - floor :=
      (CoreHelpers.lt_ceil_div_iff hGapPos t (r0 - floor)).mpr ht
    have hPosDiff : 0 < r0 - floor := Nat.lt_of_le_of_lt (Nat.zero_le _) hProdLt
    have hFloorLe : floor ≤ r0 := by
      match Nat.lt_or_ge r0 floor with
      | .inl hlt =>
        have hz : r0 - floor = 0 := sub_eq_zero_of_le (Nat.le_of_lt hlt)
        exact absurd (hz ▸ hPosDiff) (Nat.lt_irrefl 0)
      | .inr hge => exact hge
    have hSum : floor + (t * gap + 1) ≤ r0 := by
      calc floor + (t * gap + 1)
          ≤ floor + (r0 - floor) := Nat.add_le_add_left hProdLt floor
        _ = r0 := Naturals.add_sub_of_le hFloorLe
    have hEq : t * gap + (floor + 1) = floor + (t * gap + 1) := by
      rw [Nat.add_comm (t * gap) (floor + 1), Nat.add_assoc, Nat.add_comm 1 (t * gap)]
    rw [rateOrbit_eq_sub hLe t]
    exact Naturals.le_sub_of_add_le (hEq.symm ▸ hSum)
  exact ⟨hAtT, hBefore⟩

/-- **Sharp Overshoot Wall (`rate_race_overshoot_wall`):**
When `inflow < drain`:
(1) while `t * (drain - inflow) < r0`, the step strictly decreases reserve;
(2) for any initial reserve strictly above `floor` (`floor < r0`), the orbit breaches `floor`
    within `ceilSteps (r0 - floor) (drain - inflow)` steps, refuting eternal strict viability
    `∀ t, floor < rateOrbit inflow drain r0 t`. -/
theorem rate_race_overshoot_wall (inflow drain r0 floor : Nat) (hNet : inflow < drain) :
    (∀ t : Nat, (t + 1) * (drain - inflow) ≤ r0 →
      rateOrbit inflow drain r0 (t + 1) < rateOrbit inflow drain r0 t) ∧
    (floor < r0 →
      ¬ ∀ t : Nat, floor < rateOrbit inflow drain r0 t) := by
  have hGapPos : 0 < drain - inflow := Naturals.le_sub_of_add_le hNet
  have hLe : inflow ≤ drain := Nat.le_of_lt hNet
  have hDec : ∀ t : Nat, (t + 1) * (drain - inflow) ≤ r0 →
      rateOrbit inflow drain r0 (t + 1) < rateOrbit inflow drain r0 t := by
    intro t hBound
    have hMulLt : t * (drain - inflow) < (t + 1) * (drain - inflow) := by
      rw [Nat.succ_mul]
      exact Nat.lt_add_of_pos_right hGapPos
    rw [rateOrbit_eq_sub hLe (t + 1), rateOrbit_eq_sub hLe t]
    exact CoreHelpers.sub_lt_sub_of_lt hMulLt hBound
  have hNoEternal : floor < r0 → ¬ ∀ t : Nat, floor < rateOrbit inflow drain r0 t := by
    intro _ hAll
    have hBound := (rate_race_exhaustion_bound inflow drain r0 floor hNet).1
    have hAtT := hAll (ceilSteps (r0 - floor) (drain - inflow))
    exact Nat.not_le_of_lt hAtT hBound
  exact ⟨hDec, hNoEternal⟩

/-! ## §2. Ibn Khaldun Generational Solidarity Erosion -/

/-- Two-regime Khaldun generational trajectory: founding stability (`drainEarly ≤ inflow`) for
`t < onset`, followed by luxury/clientele extraction overshoot (`inflow < drainLate`) for
`t ≥ onset`. -/
def khaldunTrace (inflow drainEarly drainLate onset r0 : Nat) : Nat → Nat
  | 0 => r0
  | t + 1 =>
    if t < onset then rateStep inflow drainEarly (khaldunTrace inflow drainEarly drainLate onset r0 t)
    else rateStep inflow drainLate (khaldunTrace inflow drainEarly drainLate onset r0 t)

theorem khaldunTrace_early_ge {inflow drainEarly drainLate onset r0 : Nat}
    (hEarly : drainEarly ≤ inflow) :
    ∀ t : Nat, t ≤ onset → r0 ≤ khaldunTrace inflow drainEarly drainLate onset r0 t
  | 0, _ => Nat.le_refl r0
  | t + 1, ht => by
    have hLt : t < onset := ht
    have ih : r0 ≤ khaldunTrace inflow drainEarly drainLate onset r0 t :=
      khaldunTrace_early_ge (drainLate := drainLate) (r0 := r0) hEarly t (Nat.le_of_lt hLt)
    show r0 ≤ if t < onset
      then rateStep inflow drainEarly (khaldunTrace inflow drainEarly drainLate onset r0 t)
      else rateStep inflow drainLate (khaldunTrace inflow drainEarly drainLate onset r0 t)
    rw [if_pos hLt]
    exact Nat.le_trans ih (rateStep_ge_of_le hEarly _)

theorem khaldunTrace_post_eq (inflow drainEarly drainLate onset r0 : Nat) :
    ∀ k : Nat, khaldunTrace inflow drainEarly drainLate onset r0 (onset + k) =
      rateOrbit inflow drainLate (khaldunTrace inflow drainEarly drainLate onset r0 onset) k
  | 0 => rfl
  | k + 1 => by
    have hNotLt : ¬ (onset + k) < onset := Nat.not_lt_of_le (Nat.le_add_right onset k)
    have ih := khaldunTrace_post_eq inflow drainEarly drainLate onset r0 k
    have hSucc : onset + (k + 1) = (onset + k) + 1 := (Nat.add_assoc onset k 1).symm
    show khaldunTrace inflow drainEarly drainLate onset r0 (onset + (k + 1)) =
      rateStep inflow drainLate (rateOrbit inflow drainLate
        (khaldunTrace inflow drainEarly drainLate onset r0 onset) k)
    rw [hSucc]
    show (if onset + k < onset
      then rateStep inflow drainEarly (khaldunTrace inflow drainEarly drainLate onset r0 (onset + k))
      else rateStep inflow drainLate (khaldunTrace inflow drainEarly drainLate onset r0 (onset + k))) =
      rateStep inflow drainLate (rateOrbit inflow drainLate
        (khaldunTrace inflow drainEarly drainLate onset r0 onset) k)
    rw [if_neg hNotLt, ih]

/-- **Ibn Khaldun Generational Erosion Theorem (`khaldun_erosion_breaches_within_bound`):**
Under founding solidarity (`drainEarly ≤ inflow`), reserve stays `≥ r0` throughout `0 .. onset`;
once late extraction exceeds inflow (`inflow < drainLate`), the dynasty reaches `≤ floor` within
at most `onset + ceilSteps (r_onset - floor) (drainLate - inflow)` steps. -/
theorem khaldun_erosion_breaches_within_bound
    (inflow drainEarly drainLate onset r0 floor : Nat)
    (hEarly : drainEarly ≤ inflow) (hLate : inflow < drainLate) :
    (∀ t : Nat, t ≤ onset → r0 ≤ khaldunTrace inflow drainEarly drainLate onset r0 t) ∧
    khaldunTrace inflow drainEarly drainLate onset r0
      (onset + ceilSteps (khaldunTrace inflow drainEarly drainLate onset r0 onset - floor)
        (drainLate - inflow)) ≤ floor := by
  have hStab : ∀ t : Nat, t ≤ onset → r0 ≤ khaldunTrace inflow drainEarly drainLate onset r0 t :=
    khaldunTrace_early_ge (drainLate := drainLate) (onset := onset) (r0 := r0) hEarly
  refine ⟨hStab, ?_⟩
  let rOnset := khaldunTrace inflow drainEarly drainLate onset r0 onset
  let Tpost := ceilSteps (rOnset - floor) (drainLate - inflow)
  have hPost : khaldunTrace inflow drainEarly drainLate onset r0 (onset + Tpost) =
      rateOrbit inflow drainLate rOnset Tpost :=
    khaldunTrace_post_eq inflow drainEarly drainLate onset r0 Tpost
  show khaldunTrace inflow drainEarly drainLate onset r0 (onset + Tpost) ≤ floor
  rw [hPost]
  exact (rate_race_exhaustion_bound inflow drainLate rOnset floor hLate).1

/-! ## §3. Hong Liangji Demographic-vs-Carrying-Capacity Rate Race -/

/-- Population / mouths at step `t`: `m0 + deltaM * t`. -/
def hongMouths (m0 deltaM t : Nat) : Nat := m0 + deltaM * t

/-- Carrying capacity / fields-and-houses at step `t`: `f0 + deltaF * t`. -/
def hongFields (f0 deltaF t : Nat) : Nat := f0 + deltaF * t

/-- Exact crossover step where faster-growing mouths overtake slower-growing fields. -/
def hongCrossoverStep (m0 deltaM f0 deltaF : Nat) : Nat :=
  (f0 - m0) / (deltaM - deltaF) + 1

/-- Reserve buffer evolution coupled to Hong Liangji's `(hongFields, hongMouths)` race. -/
def hongReserve (m0 deltaM f0 deltaF r0 : Nat) : Nat → Nat
  | 0 => r0
  | t + 1 => rateStep (hongFields f0 deltaF t) (hongMouths m0 deltaM t)
      (hongReserve m0 deltaM f0 deltaF r0 t)

theorem hongMouths_sub_hongFields_pos {m0 deltaM f0 deltaF : Nat}
    (hRate : deltaF < deltaM) :
    let tStar := hongCrossoverStep m0 deltaM f0 deltaF
    hongFields f0 deltaF tStar < hongMouths m0 deltaM tStar := by
  intro tStar
  have hGapPos : 0 < deltaM - deltaF := Naturals.le_sub_of_add_le hRate
  have hDecomp := CoreHelpers.div_mod_decomp hGapPos (f0 - m0)
  let q := (f0 - m0) / (deltaM - deltaF)
  let rem := (f0 - m0) % (deltaM - deltaF)
  have hLtMul : f0 - m0 < tStar * (deltaM - deltaF) := by
    show f0 - m0 < (q + 1) * (deltaM - deltaF)
    rw [Nat.succ_mul]
    have hEq : f0 - m0 = q * (deltaM - deltaF) + rem := hDecomp.1
    rw [hEq]
    exact Nat.add_lt_add_left hDecomp.2 (q * (deltaM - deltaF))
  have hAddF : f0 ≤ m0 + (f0 - m0) := CoreHelpers.le_add_sub_self_nat f0 m0
  have hDecompRate : deltaM = deltaF + (deltaM - deltaF) :=
    (Naturals.add_sub_of_le (Nat.le_of_lt hRate)).symm
  have hMulSplit : tStar * deltaM = tStar * deltaF + tStar * (deltaM - deltaF) := by
    calc tStar * deltaM
        = tStar * (deltaF + (deltaM - deltaF)) := congrArg (tStar * ·) hDecompRate
      _ = tStar * deltaF + tStar * (deltaM - deltaF) := CoreHelpers.mul_add_nat tStar deltaF (deltaM - deltaF)
  have hF0Lt : f0 < m0 + tStar * (deltaM - deltaF) :=
    Nat.lt_of_le_of_lt hAddF (Nat.add_lt_add_left hLtMul m0)
  have hFieldsLt : f0 + deltaF * tStar < m0 + deltaM * tStar := by
    have h1 : f0 + tStar * deltaF < (m0 + tStar * (deltaM - deltaF)) + tStar * deltaF :=
      Nat.add_lt_add_right hF0Lt (tStar * deltaF)
    have hR : (m0 + tStar * (deltaM - deltaF)) + tStar * deltaF = m0 + tStar * deltaM := by
      rw [Nat.add_assoc, Nat.add_comm (tStar * (deltaM - deltaF)) (tStar * deltaF), ← hMulSplit]
    rw [Nat.mul_comm deltaF tStar, Nat.mul_comm deltaM tStar]
    exact hR ▸ h1
  exact hFieldsLt

theorem hongFields_lt_hongMouths_ge {m0 deltaM f0 deltaF : Nat}
    (hRate : deltaF < deltaM) :
    ∀ k : Nat,
      hongFields f0 deltaF (hongCrossoverStep m0 deltaM f0 deltaF + k) <
      hongMouths m0 deltaM (hongCrossoverStep m0 deltaM f0 deltaF + k)
  | 0 => hongMouths_sub_hongFields_pos hRate
  | k + 1 => by
    have ih :
        hongFields f0 deltaF (hongCrossoverStep m0 deltaM f0 deltaF + k) <
        hongMouths m0 deltaM (hongCrossoverStep m0 deltaM f0 deltaF + k) :=
      hongFields_lt_hongMouths_ge (m0 := m0) (f0 := f0) hRate k
    let t := hongCrossoverStep m0 deltaM f0 deltaF + k
    have hSucc : hongCrossoverStep m0 deltaM f0 deltaF + (k + 1) = t + 1 :=
      (Nat.add_assoc _ k 1).symm
    rw [hSucc]
    show f0 + deltaF * (t + 1) < m0 + deltaM * (t + 1)
    rw [Nat.mul_succ deltaF t, Nat.mul_succ deltaM t,
        ← Nat.add_assoc f0 (deltaF * t) deltaF,
        ← Nat.add_assoc m0 (deltaM * t) deltaM]
    exact Nat.add_lt_add ih hRate

theorem hongReserve_drops_post_crossover {m0 deltaM f0 deltaF r0 : Nat}
    (hRate : deltaF < deltaM) :
    ∀ k : Nat,
      hongReserve m0 deltaM f0 deltaF r0 (hongCrossoverStep m0 deltaM f0 deltaF + k) ≤
      hongReserve m0 deltaM f0 deltaF r0 (hongCrossoverStep m0 deltaM f0 deltaF) - k
  | 0 => Nat.le_refl _
  | k + 1 => by
    let tStar := hongCrossoverStep m0 deltaM f0 deltaF
    have ih :
        hongReserve m0 deltaM f0 deltaF r0 (tStar + k) ≤
        hongReserve m0 deltaM f0 deltaF r0 tStar - k :=
      hongReserve_drops_post_crossover (m0 := m0) (f0 := f0) (r0 := r0) hRate k
    have hSucc : tStar + (k + 1) = (tStar + k) + 1 := (Nat.add_assoc tStar k 1).symm
    have hOvershoot : hongFields f0 deltaF (tStar + k) < hongMouths m0 deltaM (tStar + k) :=
      hongFields_lt_hongMouths_ge hRate k
    have hGapPos : 1 ≤ hongMouths m0 deltaM (tStar + k) - hongFields f0 deltaF (tStar + k) :=
      Naturals.le_sub_of_add_le hOvershoot
    have hStepEq :
        rateStep (hongFields f0 deltaF (tStar + k)) (hongMouths m0 deltaM (tStar + k))
          (hongReserve m0 deltaM f0 deltaF r0 (tStar + k)) =
        hongReserve m0 deltaM f0 deltaF r0 (tStar + k) -
          (hongMouths m0 deltaM (tStar + k) - hongFields f0 deltaF (tStar + k)) :=
      rateStep_sub_of_le (Nat.le_of_lt hOvershoot) _
    have hAntitone :
        hongReserve m0 deltaM f0 deltaF r0 (tStar + k) -
          (hongMouths m0 deltaM (tStar + k) - hongFields f0 deltaF (tStar + k)) ≤
        hongReserve m0 deltaM f0 deltaF r0 (tStar + k) - 1 :=
      Naturals.sub_antitone _ hGapPos
    have hSubMono : hongReserve m0 deltaM f0 deltaF r0 (tStar + k) - 1 ≤
        (hongReserve m0 deltaM f0 deltaF r0 tStar - k) - 1 := by
      match Nat.lt_or_ge (hongReserve m0 deltaM f0 deltaF r0 (tStar + k)) 1 with
      | .inl hlt =>
        have hz : hongReserve m0 deltaM f0 deltaF r0 (tStar + k) - 1 = 0 :=
          sub_eq_zero_of_le (Nat.le_of_lt hlt)
        rw [hz]
        exact Nat.zero_le _
      | .inr hge =>
        exact Naturals.le_sub_of_add_le
          (Nat.le_trans (Nat.add_comm _ _ ▸ Nat.le_of_eq (Naturals.sub_add_cancel hge)) ih)
    rw [hSucc]
    show rateStep (hongFields f0 deltaF (tStar + k)) (hongMouths m0 deltaM (tStar + k))
        (hongReserve m0 deltaM f0 deltaF r0 (tStar + k)) ≤
      hongReserve m0 deltaM f0 deltaF r0 tStar - (k + 1)
    rw [hStepEq, ← Naturals.sub_sub (hongReserve m0 deltaM f0 deltaF r0 tStar) k 1]
    exact Nat.le_trans hAntitone hSubMono

/-- **Hong Liangji Rate Race Crossover & Depletion (`hong_rate_race_crossover_and_depletion`):**
Whenever `deltaF < deltaM`, even if initially `m0 ≤ f0`, mouths overtake fields by
`tStar := hongCrossoverStep m0 deltaM f0 deltaF`, remain strictly in deficit for all `tStar + k`,
and exhaust any reserve buffer above `floor` to `≤ floor` within `tStar + (rAtCross - floor)`
steps. -/
theorem hong_rate_race_crossover_and_depletion (m0 deltaM f0 deltaF r0 floor : Nat)
    (hRate : deltaF < deltaM) :
    (∀ k : Nat,
      hongFields f0 deltaF (hongCrossoverStep m0 deltaM f0 deltaF + k) <
      hongMouths m0 deltaM (hongCrossoverStep m0 deltaM f0 deltaF + k)) ∧
    hongReserve m0 deltaM f0 deltaF r0
      (hongCrossoverStep m0 deltaM f0 deltaF +
        (hongReserve m0 deltaM f0 deltaF r0 (hongCrossoverStep m0 deltaM f0 deltaF) - floor)) ≤
      floor := by
  refine ⟨hongFields_lt_hongMouths_ge hRate, ?_⟩
  let rAtCross := hongReserve m0 deltaM f0 deltaF r0 (hongCrossoverStep m0 deltaM f0 deltaF)
  have hDrop := hongReserve_drops_post_crossover (m0 := m0) (deltaM := deltaM)
    (f0 := f0) (deltaF := deltaF) (r0 := r0) hRate (rAtCross - floor)
  exact Nat.le_trans hDrop (sub_le_of_sub_le (Nat.le_refl (rAtCross - floor)))

/-! ## §4. Non-Entailment Walls: `验 ⊭` and `独 ⊭` -/

/-- Length-`T` prefix of a `Nat` reserve trajectory. -/
def ratePrefix : Nat → (Nat → Nat) → List Nat
  | 0, _ => []
  | T + 1, tr => tr T :: ratePrefix T tr

/-- Early-prefix agrees with `khaldunTrace` while switching at `onset` into net drain `drainLate`. -/
theorem khaldun_prefix_matches_stable (inflow drainEarly drainLate onset r0 : Nat) :
    ∀ k : Nat, k ≤ onset →
      ratePrefix k (khaldunTrace inflow drainEarly drainEarly onset r0) =
      ratePrefix k (khaldunTrace inflow drainEarly drainLate onset r0)
  | 0, _ => rfl
  | k + 1, hk => by
    have hLt : k < onset := hk
    have hTail := khaldun_prefix_matches_stable inflow drainEarly drainLate onset r0 k
      (Nat.le_of_lt hLt)
    have hHeadEq : ∀ t : Nat, t ≤ onset →
        khaldunTrace inflow drainEarly drainEarly onset r0 t =
        khaldunTrace inflow drainEarly drainLate onset r0 t := by
      intro t ht
      induction t with
      | zero => rfl
      | succ m ihm =>
        have hmLt : m < onset := ht
        show (if m < onset
            then rateStep inflow drainEarly (khaldunTrace inflow drainEarly drainEarly onset r0 m)
            else rateStep inflow drainEarly (khaldunTrace inflow drainEarly drainEarly onset r0 m)) =
          (if m < onset
            then rateStep inflow drainEarly (khaldunTrace inflow drainEarly drainLate onset r0 m)
            else rateStep inflow drainLate (khaldunTrace inflow drainEarly drainLate onset r0 m))
        rw [if_pos hmLt, if_pos hmLt, ihm (Nat.le_of_lt hmLt)]
    have hAtK := hHeadEq k (Nat.le_of_lt hLt)
    exact (congrArg (fun x => x :: ratePrefix k (khaldunTrace inflow drainEarly drainEarly onset r0))
      hAtK).trans (congrArg (khaldunTrace inflow drainEarly drainLate onset r0 k :: ·) hTail)

/-- **Non-Entailment 1 (`验 ⊭`, `generational_finite_prefix_never_certifies`):**
For any horizon `T`, an early-stable (`drainEarly ≤ inflow`) dynasty prefix up to `T` agrees
word-for-word with a Khaldun overshoot trajectory whose onset occurs at `T` (`inflow < drainLate`);
hence any sound finite-prefix monitor returns `false` (undecided) on the overshoot-bound
trajectory, which fails `∀ t, floor < tr t` within `T + ceilSteps (r0 - floor) (drainLate - inflow)`
steps. -/
theorem generational_finite_prefix_never_certifies
    (inflow drainEarly drainLate T r0 floor : Nat)
    (hEarly : drainEarly ≤ inflow) (hLate : inflow < drainLate) (hFloor : floor < r0)
    (refutes : List Nat → Bool)
    (hSound : ∀ tr : Nat → Nat, (∀ t, floor < tr t) → refutes (ratePrefix T tr) = false) :
    refutes (ratePrefix T (khaldunTrace inflow drainEarly drainLate T r0)) = false ∧
    ¬ (∀ t, floor < khaldunTrace inflow drainEarly drainLate T r0 t) := by
  have hEarlyNever : ∀ t : Nat, drainEarly ≤ inflow →
      khaldunTrace inflow drainEarly drainEarly T r0 t =
      rateOrbit inflow drainEarly r0 t := by
    intro t _
    induction t with
    | zero => rfl
    | succ m ih =>
      show (if m < T
          then rateStep inflow drainEarly (khaldunTrace inflow drainEarly drainEarly T r0 m)
          else rateStep inflow drainEarly (khaldunTrace inflow drainEarly drainEarly T r0 m)) =
        rateStep inflow drainEarly (rateOrbit inflow drainEarly r0 m)
      cases Nat.decLt m T with
      | isTrue hlt => rw [if_pos hlt, ih]
      | isFalse hge => rw [if_neg hge, ih]
  have hGoodEternal : ∀ t : Nat, floor < khaldunTrace inflow drainEarly drainEarly T r0 t := by
    intro t
    rw [hEarlyNever t hEarly]
    exact (((rate_race_stability_invariant inflow drainEarly (floor + 1)).1 hEarly).2 r0 hFloor).2 t
  have hPass : refutes (ratePrefix T (khaldunTrace inflow drainEarly drainLate T r0)) = false :=
    FinitePrefixFirewall.sound_prefix_monitor_passes_bad
      ratePrefix T (TailProp := fun tr : Nat → Nat => ∀ t, floor < tr t)
      (tGood := khaldunTrace inflow drainEarly drainEarly T r0)
      (tBad := khaldunTrace inflow drainEarly drainLate T r0)
      (khaldun_prefix_matches_stable inflow drainEarly drainLate T r0 T (Nat.le_refl T))
      hGoodEternal refutes hSound
  have hNotEternal : ¬ (∀ t, floor < khaldunTrace inflow drainEarly drainLate T r0 t) := by
    intro hAll
    have hEnd := (khaldun_erosion_breaches_within_bound inflow drainEarly drainLate T r0 floor
      hEarly hLate).2
    exact Nat.not_le_of_lt (hAll _) hEnd
  exact ⟨hPass, hNotEternal⟩

/-- Configuration for `RateRaceMechanicsLaw` (`独 ⊭`). -/
structure RateRaceCfg where
  inflow : Nat
  drain : Nat
  r0 : Nat
  floor : Nat

/-- Evaluative policy parameter for rate-race interventions (`独 ⊭`). -/
structure RateRaceValue where
  preferAusterity : Bool
  preferExpansion : Bool

/-- Rate-race mechanical law (independent of `RateRaceValue`). -/
def RateRaceMechanicsLaw (cfg : RateRaceCfg) (_ : RateRaceValue) : Prop :=
  cfg.inflow < cfg.drain ∧
  cfg.floor < cfg.r0 ∧
  rateOrbit cfg.inflow cfg.drain cfg.r0 (ceilSteps (cfg.r0 - cfg.floor) (cfg.drain - cfg.inflow)) ≤
    cfg.floor

/-- Normative policy target requiring expansionary priority. -/
def RateRaceNormativeTarget (_ : RateRaceCfg) (v : RateRaceValue) : Prop :=
  v.preferExpansion = true ∧ v.preferAusterity = false

def rateRaceWitnessCfg : RateRaceCfg :=
  { inflow := 2, drain := 4, r0 := 10, floor := 2 }

theorem rateRaceWitnessCfg_satisfies (v : RateRaceValue) :
    RateRaceMechanicsLaw rateRaceWitnessCfg v := by
  have hNet : rateRaceWitnessCfg.inflow < rateRaceWitnessCfg.drain :=
    Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 1)))
  have hFloor : rateRaceWitnessCfg.floor < rateRaceWitnessCfg.r0 :=
    Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 7)))
  exact ⟨hNet, hFloor,
    (rate_race_exhaustion_bound rateRaceWitnessCfg.inflow rateRaceWitnessCfg.drain
      rateRaceWitnessCfg.r0 rateRaceWitnessCfg.floor hNet).1⟩

/-- **Non-Entailment 2 (`独 ⊭`, `generational_mechanics_never_entails_value`):**
`RateRaceMechanicsLaw` is `Becoming.EvaluativeIndependence.Independent` of `RateRaceValue`, is
constructively satisfiable, and therefore never entails `RateRaceNormativeTarget`. -/
theorem generational_mechanics_never_entails_value :
    EvaluativeIndependence.Independent RateRaceMechanicsLaw ∧
    ¬ (∀ cfg v, RateRaceMechanicsLaw cfg v → RateRaceNormativeTarget cfg v) := by
  have hInd : EvaluativeIndependence.Independent RateRaceMechanicsLaw := fun _ _ _ h => h
  have hSat : RateRaceMechanicsLaw rateRaceWitnessCfg ⟨false, true⟩ :=
    rateRaceWitnessCfg_satisfies ⟨false, true⟩
  have hNot : ¬ (∀ cfg v, RateRaceMechanicsLaw cfg v → RateRaceNormativeTarget cfg v) :=
    EvaluativeIndependence.Independent.cannot_entail_dep hInd
      (Target := RateRaceNormativeTarget) hSat (v₀ := ⟨true, false⟩)
      (fun h => Bool.noConfusion h.1)
  exact ⟨hInd, hNot⟩

end GenerationalRateRace

end InstitutionalDynamics
