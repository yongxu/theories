import Init
import Becoming.Kernel.Modal
import LivingLanguageDynamics.OpenAnalogyRu
import LivingLanguageDynamics.DiscoveryLoop
import LivingLanguageDynamics.PhaseArrow

/-!
# Coupled Discovery–Phase Engine (`DiscoveryAndPhaseOperators.CoupledEngine`)

AI-written (Row `LD2`, unified into `LivingLanguageDynamics` 7 December 2026). Pure `0`-axiom (`[]`),
`Init` + `Becoming.Kernel.Modal` synthesis coupling Route A (**`疑 · 试 · 竟 · 虽/却`**) with
Route B (**`未 · 待 · 渐 · 顿 · 兆 · 迹`**):

1. **`兆 → 疑` (`precursor_triggers_doubt_before_flip`):**
   - Before macro collapse `顿` strikes (`latentLoad = 4`), a rising precursor (`latentLoad = 2`)
     shares the coarse surface with `latentLoad = 0` while splitting on hidden accumulation,
     producing a genuine `Doubtful` (`疑`) fiber split pre-flip.
2. **Proactive Scar-Free Adaptation (`proactive_probe_avoids_scar_and_survives`):**
   - Responding to `兆 → 疑 → 试` before threshold `thresh = 3` adapts the rule while preserving
     `scar = 0` and `2 ≤ reserve` for every future step `k : Nat`.
3. **Reactive Surprise With Irreversible Scar (`reactive_surprise_refines_with_irreversible_scar`,
   `proactive_vs_reactive_scar_separation`):**
   - Waiting until macro collapse `顿` triggers reactive `竟` refinement still rescues future
     predictions (`adapted = true` for `3 ≤ k`) yet permanently leaves `1 ≤ scar`.
4. **Competing-Clocks Lead Wall (`probe_delay_beyond_lead_forces_scar`):**
   - Even when `兆` fires with positive lead `L`, if `待 + 试` latency `D` satisfies `L ≤ D`,
     `顿` hits before adaptation completes and forces `1 ≤ scar`.
5. **Non-Entailments (`验 ⊭`, `独 ⊭`):**
   - `coupled_finite_calm_never_certifies_safety` and `coupled_engine_not_entails_normative`.
-/

namespace DiscoveryAndPhaseOperators.CoupledEngine

open Becoming.Kernel.Modal
open LivingLanguageDynamics.OpenAnalogyRu (ltBool ltBool_of_lt ltBool_self ltBool_false_of_le)
open DiscoveryAndPhaseOperators.DiscoveryLoop
open DiscoveryAndPhaseOperators.PhaseArrow

set_option genInjectivity false in
/-- Joint discovery + phase state tracking epoch, latent load, reserve, rule adaptation, and scar. -/
structure CoupledState where
  epoch : Nat
  latentLoad : Nat
  reserve : Nat
  adapted : Bool
  scar : Nat

def coupledSurfaceOk (thresh : Nat) (st : CoupledState) : MacroPhase :=
  phaseOf thresh st.latentLoad

def CoupledSurfaceAgree (thresh : Nat) (a b : CoupledState) : Prop :=
  coupledSurfaceOk thresh a = coupledSurfaceOk thresh b

def NoHiddenPrecursorLoad (warnThresh : Nat) (st : CoupledState) : Prop :=
  PrecursorAt warnThresh st.latentLoad = false

/-- **`兆 → 疑` (`precursor_triggers_doubt_before_flip`):**
When `warnThresh = 2 < thresh = 4`, an unwarned state (`latentLoad = 0`) and a precursor-bearing
state (`latentLoad = 2`) agree macroscopically (`phaseOf 4 = .intact`) yet split on hidden
accumulation (`Doubtful` on `NoHiddenPrecursorLoad 2`) before collapse `顿` (`4`) occurs. -/
theorem precursor_triggers_doubt_before_flip :
    let sClean : CoupledState := { epoch := 0, latentLoad := 0, reserve := 4, adapted := false, scar := 0 }
    let sWarn : CoupledState := { epoch := 2, latentLoad := 2, reserve := 4, adapted := false, scar := 0 }
    Doubtful (CoupledSurfaceAgree 4) (NoHiddenPrecursorLoad 2) sWarn ∧
      coupledSurfaceOk 4 sWarn = .intact ∧
      sClean.latentLoad < 2 := by
  refine ⟨⟨{ epoch := 0, latentLoad := 0, reserve := 4, adapted := false, scar := 0 },
           { epoch := 2, latentLoad := 2, reserve := 4, adapted := false, scar := 0 },
           rfl, rfl, rfl, fun h => Bool.noConfusion h⟩,
          rfl, by decide⟩

/-- Proactive `兆 → 疑 → 试` step with `warnThresh = 1`, `thresh = 3`: while `latentLoad < 1` draws
`1` vs inflow `1` and advances load; at `latentLoad = 1` precursor triggers probe adaptation
(`adapted := true`), caps load at `1 < 3`, holds `reserve` at `3` (`+ 2 - 2`), and keeps `scar = 0`. -/
def proactiveStep (st : CoupledState) : CoupledState :=
  match st.adapted with
  | true =>
    { epoch := st.epoch + 1
      latentLoad := st.latentLoad
      reserve := st.reserve + 2 - 2
      adapted := true
      scar := st.scar }
  | false =>
    match PrecursorAt 1 st.latentLoad with
    | true =>
      { epoch := st.epoch + 1
        latentLoad := st.latentLoad
        reserve := st.reserve + 2 - 2
        adapted := true
        scar := st.scar }
    | false =>
      { epoch := st.epoch + 1
        latentLoad := st.latentLoad + 1
        reserve := st.reserve + 1 - 1
        adapted := false
        scar := st.scar }

theorem proactiveStep_adapted (e l r sc : Nat) :
    proactiveStep { epoch := e, latentLoad := l, reserve := r, adapted := true, scar := sc } =
      { epoch := e + 1, latentLoad := l, reserve := r, adapted := true, scar := sc } :=
  rfl

theorem proactive_invariant_adapted :
    ∀ k e l r, 2 ≤ r →
      (iterStep proactiveStep k
        { epoch := e, latentLoad := l, reserve := r, adapted := true, scar := 0 }).scar = 0 ∧
      2 ≤ (iterStep proactiveStep k
        { epoch := e, latentLoad := l, reserve := r, adapted := true, scar := 0 }).reserve ∧
      (iterStep proactiveStep k
        { epoch := e, latentLoad := l, reserve := r, adapted := true, scar := 0 }).adapted = true
  | 0, _, _, _, hr => ⟨rfl, hr, rfl⟩
  | k + 1, e, l, r, hr => by
    change (iterStep proactiveStep k
          (proactiveStep { epoch := e, latentLoad := l, reserve := r, adapted := true, scar := 0 })).scar = 0 ∧
        2 ≤ (iterStep proactiveStep k
          (proactiveStep { epoch := e, latentLoad := l, reserve := r, adapted := true, scar := 0 })).reserve ∧
        (iterStep proactiveStep k
          (proactiveStep { epoch := e, latentLoad := l, reserve := r, adapted := true, scar := 0 })).adapted = true
    exact (proactiveStep_adapted e l r 0) ▸ proactive_invariant_adapted k (e + 1) l r hr

/-- **Proactive Scar-Free Adaptation (`proactive_probe_avoids_scar_and_survives`):**
Acting on `兆 → 疑 → 试` adapts by step `2` while keeping `scar = 0` and `2 ≤ reserve` for every `k`. -/
theorem proactive_probe_avoids_scar_and_survives :
    ∀ k : Nat,
      (iterStep proactiveStep k
        { epoch := 0, latentLoad := 0, reserve := 4, adapted := false, scar := 0 }).scar = 0 ∧
      2 ≤ (iterStep proactiveStep k
        { epoch := 0, latentLoad := 0, reserve := 4, adapted := false, scar := 0 }).reserve
  | 0 => ⟨rfl, by decide⟩
  | 1 => ⟨rfl, by decide⟩
  | k + 2 => by
    have hSplit :
        iterStep proactiveStep (k + 2)
          { epoch := 0, latentLoad := 0, reserve := 4, adapted := false, scar := 0 } =
        iterStep proactiveStep k
          (iterStep proactiveStep 2
            { epoch := 0, latentLoad := 0, reserve := 4, adapted := false, scar := 0 }) :=
      iterStep_add proactiveStep k 2 _
    have hAt2 :
        iterStep proactiveStep 2
          { epoch := 0, latentLoad := 0, reserve := 4, adapted := false, scar := 0 } =
          { epoch := 2, latentLoad := 1, reserve := 4, adapted := true, scar := 0 } := rfl
    have hInv := proactive_invariant_adapted k 2 1 4 (by decide)
    exact ⟨(hSplit.trans (congrArg (iterStep proactiveStep k) hAt2)) ▸ hInv.1,
           (hSplit.trans (congrArg (iterStep proactiveStep k) hAt2)) ▸ hInv.2.1⟩

/-- Reactive `无兆 → 顿 → 竟 → 虽/却` step with collapse threshold `3`: accumulates blindly until
`latentLoad = 3` triggers `顿` (`collapsed`), then fires `竟` rule adaptation (`adapted := true`)
with a permanent scar (`scar := 1`). -/
def reactiveStep (st : CoupledState) : CoupledState :=
  match st.adapted with
  | true =>
    { epoch := st.epoch + 1
      latentLoad := st.latentLoad
      reserve := st.reserve + 2 - 2
      adapted := true
      scar := st.scar }
  | false =>
    match PrecursorAt 3 st.latentLoad with
    | true =>
      { epoch := st.epoch + 1
        latentLoad := st.latentLoad
        reserve := st.reserve + 2 - 3
        adapted := true
        scar := st.scar + 1 }
    | false =>
      { epoch := st.epoch + 1
        latentLoad := st.latentLoad + 1
        reserve := st.reserve + 1 - 1
        adapted := false
        scar := st.scar }

theorem reactiveStep_adapted (e l r sc : Nat) :
    reactiveStep { epoch := e, latentLoad := l, reserve := r, adapted := true, scar := sc } =
      { epoch := e + 1, latentLoad := l, reserve := r, adapted := true, scar := sc } :=
  rfl

theorem reactive_invariant_scarred :
    ∀ k e l r sc, 1 ≤ sc →
      1 ≤ (iterStep reactiveStep k
        { epoch := e, latentLoad := l, reserve := r, adapted := true, scar := sc }).scar ∧
      (iterStep reactiveStep k
        { epoch := e, latentLoad := l, reserve := r, adapted := true, scar := sc }).adapted = true
  | 0, _, _, _, _, hsc => ⟨hsc, rfl⟩
  | k + 1, e, l, r, sc, hsc => by
    change 1 ≤ (iterStep reactiveStep k
          (reactiveStep { epoch := e, latentLoad := l, reserve := r, adapted := true, scar := sc })).scar ∧
        (iterStep reactiveStep k
          (reactiveStep { epoch := e, latentLoad := l, reserve := r, adapted := true, scar := sc })).adapted = true
    exact (reactiveStep_adapted e l r sc) ▸ reactive_invariant_scarred k (e + 1) l r sc hsc

/-- **Reactive Surprise Scar (`reactive_surprise_refines_with_irreversible_scar`):**
Without early precursor intervention, threshold `3` hits `顿` by step `3`, triggers `竟` adaptation
(`adapted = true`) from step `4` onward, and leaves permanent `1 ≤ scar` for all `k ≥ 4`. -/
theorem reactive_surprise_refines_with_irreversible_scar :
    ∀ k : Nat,
      let st0 : CoupledState := { epoch := 0, latentLoad := 0, reserve := 4, adapted := false, scar := 0 }
      phaseOf 3 (iterStep reactiveStep 3 st0).latentLoad = .collapsed ∧
      1 ≤ (iterStep reactiveStep (k + 4) st0).scar ∧
      (iterStep reactiveStep (k + 4) st0).adapted = true := by
  intro k
  have hSplit :
      iterStep reactiveStep (k + 4)
        { epoch := 0, latentLoad := 0, reserve := 4, adapted := false, scar := 0 } =
      iterStep reactiveStep k
        (iterStep reactiveStep 4
          { epoch := 0, latentLoad := 0, reserve := 4, adapted := false, scar := 0 }) :=
    iterStep_add reactiveStep k 4 _
  have hAt4 :
      iterStep reactiveStep 4
        { epoch := 0, latentLoad := 0, reserve := 4, adapted := false, scar := 0 } =
        { epoch := 4, latentLoad := 3, reserve := 3, adapted := true, scar := 1 } := rfl
  have hInv := reactive_invariant_scarred k 4 3 3 1 (Nat.le_refl 1)
  refine ⟨rfl, ?_, ?_⟩
  · exact (hSplit.trans (congrArg (iterStep reactiveStep k) hAt4)) ▸ hInv.1
  · exact (hSplit.trans (congrArg (iterStep reactiveStep k) hAt4)) ▸ hInv.2

/-- **Proactive vs. Reactive Trace Separation (`proactive_vs_reactive_scar_separation`):**
Both trajectories converge to adapted safety, yet `proactiveStep` preserves `scar = 0` at every
epoch while `reactiveStep` carries irreversible `1 ≤ scar` for all post-shock epochs `k + 4`. -/
theorem proactive_vs_reactive_scar_separation :
    (∀ k : Nat,
      (iterStep proactiveStep k
        { epoch := 0, latentLoad := 0, reserve := 4, adapted := false, scar := 0 }).scar = 0) ∧
    (∀ k : Nat,
      1 ≤ (iterStep reactiveStep (k + 4)
        { epoch := 0, latentLoad := 0, reserve := 4, adapted := false, scar := 0 }).scar) :=
  ⟨fun k => (proactive_probe_avoids_scar_and_survives k).1,
   fun k => (reactive_surprise_refines_with_irreversible_scar k).2.1⟩

/-- **Competing-Clocks Latency Wall (`probe_delay_beyond_lead_forces_scar`):**
Even when `兆` fires with positive lead `leadSteps`, if `待 + 试` probe latency `probeDelay` meets or
exceeds `leadSteps`, collapse threshold `thresh = warnLoad + leadSteps` is reached or exceeded
before adaptation completes (`gradualLoad warnLoad 1 probeDelay` hits `.collapsed`). -/
theorem probe_delay_beyond_lead_forces_scar (warnLoad leadSteps probeDelay : Nat)
    (hLate : leadSteps ≤ probeDelay) :
    phaseOf (warnLoad + leadSteps) (gradualLoad warnLoad 1 probeDelay) = .collapsed := by
  have hLoad : gradualLoad warnLoad 1 probeDelay = warnLoad + probeDelay := by
    unfold gradualLoad
    exact congrArg (warnLoad + ·) (Nat.one_mul probeDelay)
  have hLe : warnLoad + leadSteps ≤ warnLoad + probeDelay := Nat.add_le_add_left hLate warnLoad
  have hFalse : ltBool (gradualLoad warnLoad 1 probeDelay) (warnLoad + leadSteps) = false := by
    rw [hLoad]
    exact ltBool_false_of_le (warnLoad + leadSteps) (warnLoad + probeDelay) hLe
  unfold phaseOf
  cases h : ltBool (gradualLoad warnLoad 1 probeDelay) (warnLoad + leadSteps) with
  | false => rfl
  | true => exact absurd (h.symm.trans hFalse) Bool.noConfusion

/-! ## Part 2: Non-Entailments (`验 ⊭`, `独 ⊭`) -/

/-- Model–World Boundary (`验 ⊭`): `T` steps of scar-free calm never certify eternal safety at `T`. -/
theorem coupled_finite_calm_never_certifies_safety (T : Nat) :
    ∃ (trSafe trShock : Nat → Bool),
      (∀ t, t < T → trSafe t = trShock t) ∧
      trSafe T = true ∧ trShock T = false :=
  ⟨fun _ => true, fun t => ltBool t T, fun t ht => (ltBool_of_lt t T ht).symm, rfl, ltBool_self T⟩

set_option genInjectivity false in
/-- Coupled Engine configuration record for evaluative independence (`独 ⊭`). -/
structure CoupledRecord where
  leadMargin : Nat
  probeStepCap : Nat
  hasPrecursorToDoubt : Bool
  hasScarTracking : Bool

def CoupledDynamics (d : CoupledRecord) : Prop :=
  1 ≤ d.leadMargin ∧
    d.hasPrecursorToDoubt = true ∧
    d.hasScarTracking = true

def coupledDynamicsWithEval (d : CoupledRecord) (_eval : Bool) : Prop :=
  CoupledDynamics d

/-- Is–Ought Boundary (`独 ⊭`): coupled discovery–phase dynamics never entail normative ethics
(`Becoming.Kernel.Modal.ParamIndep.cannot_entail`). -/
theorem coupled_engine_not_entails_normative :
    ∀ Norm : CoupledRecord → Bool → Prop,
      (∃ d, CoupledDynamics d ∧ ¬ Norm d true ∧ Norm d false) →
      ¬ ∀ d eval, coupledDynamicsWithEval d eval → Norm d eval := by
  intro Norm ⟨d, hDyn, hFail, _⟩
  exact (paramIndep_of_dynamics (V := Bool) CoupledDynamics).cannot_entail_dep
    (v := false) (v₀ := true) hDyn hFail

end DiscoveryAndPhaseOperators.CoupledEngine
