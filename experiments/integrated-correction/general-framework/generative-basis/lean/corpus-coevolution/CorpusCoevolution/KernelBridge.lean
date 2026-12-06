import Becoming.Kernel.Modal
import Becoming.Kernel.DissipativeOpen
import Becoming.Kernel.FiniteCounting
import WorldModelLanguage.MetaPolarity
import WorldModelLanguage.LanguageToLearning
import CorpusCoevolution.Threshold
import CorpusCoevolution.RenewalAndCollapse
import CorpusCoevolution.Boundaries

/-!
# CorpusCoevolution.KernelBridge — Proof-Term Bridge to `Becoming.Kernel` & `WorldModelLanguage` (`WM7`, `0` axioms)

Connects `CorpusCoevolution` directly to the shared zero-axiom nuclei:
1. **Modal Exactness & Aliasing (`Becoming.Kernel.Modal`):**
   - `coev_tower_split_refutes_kernel_exact`: lifts multi-generation `GenFiberSplit` persistence
     (`multi_gen_fiber_split_persists`) to refute `Becoming.Kernel.Modal.ExactSummary` at every
     later generation `m ≥ k`.
   - `coev_untagged_pool_kernel_closure_fold`: folds `untagged_pool_provenance_split` directly
     onto `Becoming.Kernel.Modal.agree_refutes_closed_cert`.
2. **Corpus Sediment & Grounded Concept Renewal (`WorldModelLanguage.LanguageToLearning`):**
   - `coev_wml_residual_rescue_fold`: bridges `world_residual_passthrough_separates` with
     `grounded_residual_births_concept`, pairing corpus-only collapse against persistent
     world-residual viability and slow concept birth.
3. **Critical Bandwidth Cone as a `DiscreteDissipative` Component (`Becoming.Kernel.DissipativeOpen`):**
   - `coevDriftComponent`: packages `Threshold.TrackingParams` + `MeetsCriticalBandwidth` as a
     `Becoming.Kernel.DissipativeOpen.DiscreteDissipative Nat natOrderedScale` component with
     storage `Nat.max p.delta e`.
   - `coev_drift_sublevel_closed` & `coev_drift_trace_le`: derives viability-cone invariance via
     `Becoming.Kernel.DissipativeOpen.neutral_pair_invariant` and trace non-expansion via
     `DiscreteDissipative.storage_trace_le`.
4. **Finite Stock Shortfall (`Becoming.Kernel.FiniteCounting`) & Evaluative Independence:**
   - `coev_coinage_stock_shortfall`: combines `no_injective_into_shorter_list` with
     `babel_overcoinage_breaches_reserve`.
   - `coev_kernel_eval_indep_fold`: folds `coevolution_dynamics_eval_indep` directly through
     `Becoming.Kernel.Modal.ParamIndep.cannot_entail`.

Not proved (Rule 2): continuous measure-space rates, empirical LLM tokenization, or normative ethics.
-/

namespace CorpusCoevolution.KernelBridge

open CorpusCoevolution.Threshold
open CorpusCoevolution.RenewalAndCollapse
open CorpusCoevolution.Boundaries

/-! ## 1. Multi-Generation `GenFiberSplit` & Provenance Aliasing via `Becoming.Kernel.Modal` -/

/-- Any generation summary admitting `GenFiberSplit` refutes `Becoming.Kernel.Modal.ExactSummary`
for `viable` at every subsequent coarsened generation `m ≥ k`. -/
theorem coev_tower_split_refutes_kernel_exact {W Q : Type}
    (summary : Nat → W → Q) (coarsen : Nat → Q → Q) (viable : W → Prop)
    (hTower : ∀ n w, summary (n + 1) w = coarsen n (summary n w))
    {k : Nat} (hSplit : GenFiberSplit (summary k) viable) :
    ∀ m : Nat, k ≤ m →
      ¬ Becoming.Kernel.Modal.ExactSummary (fun (_ : Unit) w => viable w) (summary m) := by
  intro m hkm hExact
  have hFiber := (Becoming.Kernel.Modal.exactSummary_iff_fibers
    (fun (_ : Unit) w => viable w) (summary m)).mp hExact
  rcases multi_gen_fiber_split_persists summary coarsen viable hTower hSplit m hkm with
    ⟨w₁, w₂, hEq, hv1, hv2⟩
  exact hv2 ((hFiber w₁ w₂ hEq ()).mp hv1)

/-- Folds `untagged_pool_provenance_split` directly onto
`Becoming.Kernel.Modal.agree_refutes_closed_cert`: no `untaggedReadout`-closed predicate can
agree pointwise with `PoolSample.isGenuineCounterexample`. -/
theorem coev_untagged_pool_kernel_closure_fold (cert : PoolSample → Prop)
    (hClosed : Becoming.Kernel.Modal.Closed
      (fun a b => untaggedReadout a = untaggedReadout b) cert) :
    ¬ ((∀ s, s.isGenuineCounterexample → cert s) ∧
       (∀ s, cert s → s.isGenuineCounterexample)) := by
  rcases untagged_pool_provenance_split with ⟨s₁, s₂, hEq, hYes, hNo⟩
  exact (Becoming.Kernel.Modal.agree_refutes_closed_cert
    (Agree := fun a b => untaggedReadout a = untaggedReadout b)
    hEq hYes hNo cert hClosed).2.2

/-! ## 2. Cross-Package Bridge with `WorldModelLanguage.LanguageToLearning` -/

/-- Bridges `WorldModelLanguage.LanguageToLearning.world_residual_passthrough_separates` with
`CorpusCoevolution.RenewalAndCollapse.grounded_residual_births_concept`: while an exploiting
corpus-only learner drains substrate to `0` at step `1`, world-residual pass-through keeps
`1 ≤ sub` and a single grounded world-tagged counterexample births the missing concept while
preserving `1 ≤ reserve`. -/
theorem coev_wml_residual_rescue_fold {Param : Type}
    (L : WorldModelLanguage.LanguageToLearning.CorpusOnlyLearner Param Nat Nat)
    (p₀ : Param) (hExploit : L.policy p₀ 0 = 0)
    (v₀ r₀ : Nat) (hr : 1 ≤ r₀) (worldTag : Nat → Bool) (hTag0 : worldTag 0 = true) :
    (L.run WorldModelLanguage.LanguageToLearning.resCorpus
      WorldModelLanguage.LanguageToLearning.resStepW p₀ ⟨0, 1⟩ 1).2.sub = 0 ∧
    (∀ t : Nat, 1 ≤ (WorldModelLanguage.LanguageToLearning.passthroughRun ⟨0, 1⟩ t).sub) ∧
    (∀ n : Nat, 1 ≤ n →
      (renewalRun worldTag { vocab := v₀, reserve := r₀, anomalyNamed := false } n).anomalyNamed = true ∧
        1 ≤ (renewalRun worldTag { vocab := v₀, reserve := r₀, anomalyNamed := false } n).reserve) := by
  have hSep := WorldModelLanguage.LanguageToLearning.world_residual_passthrough_separates L p₀ hExploit
  exact ⟨hSep.corpus_drains_zero, hSep.passthrough_never_drains,
    grounded_residual_births_concept v₀ r₀ hr worldTag hTag0⟩

/-! ## 3. Critical Bandwidth Cone as a `Becoming.Kernel.DissipativeOpen` System -/

/-- Excess-drift storage above the viability radius `p.delta`: `max p.delta e`. -/
def coneStorage (delta e : Nat) : Nat :=
  cond (Nat.ble e delta) delta e

theorem le_coneStorage_self (delta e : Nat) : e ≤ coneStorage delta e := by
  unfold coneStorage
  cases hBle : Nat.ble e delta with
  | true => exact nat_ble_sound e delta hBle
  | false => exact nat_le_refl e

theorem delta_le_coneStorage (delta e : Nat) : delta ≤ coneStorage delta e := by
  unfold coneStorage
  cases hBle : Nat.ble e delta with
  | true => exact nat_le_refl delta
  | false =>
    cases nat_lt_or_ge delta e with
    | inl hLt => exact Nat.le_of_lt hLt
    | inr hLe =>
      have hT : Nat.ble e delta = true := by
        clear hBle
        induction e generalizing delta with
        | zero => rfl
        | succ e' ih =>
          cases delta with
          | zero => exact False.elim (Nat.not_succ_le_zero e' hLe)
          | succ d' => exact ih d' (Nat.le_of_succ_le_succ hLe)
      rw [hT] at hBle
      exact Bool.noConfusion hBle

theorem coneStorage_le_iff (delta e : Nat) : coneStorage delta e ≤ delta ↔ e ≤ delta := by
  refine ⟨fun h => nat_le_trans (le_coneStorage_self delta e) h, fun h => ?_⟩
  unfold coneStorage
  have hT : Nat.ble e delta = true := by
    induction e generalizing delta with
    | zero => rfl
    | succ e' ih =>
      cases delta with
      | zero => exact False.elim (Nat.not_succ_le_zero e' h)
      | succ d' => exact ih d' (Nat.le_of_succ_le_succ h)
  rw [hT]
  exact nat_le_refl delta

theorem step_cone_algebra_above (p : TrackingParams) (hCrit : MeetsCriticalBandwidth p)
    {e : Nat} (hGt : p.delta ≤ e) :
    (p.denom - p.refresh) * e + (p.denom - p.refresh) * p.eps + p.denom * p.vW ≤ p.denom * e := by
  have hMulR : p.refresh * (p.delta + p.eps) ≤ p.refresh * (e + p.eps) :=
    nat_mul_le_mul_left p.refresh (nat_add_le_add_right hGt p.eps)
  have hCritE : p.denom * (p.eps + p.vW) ≤ p.refresh * (e + p.eps) :=
    nat_le_trans hCrit hMulR
  exact step_cone_algebra { p with delta := e } hCritE (nat_le_refl e)

theorem coneStorage_step_nonincrease (p : TrackingParams) (hCrit : MeetsCriticalBandwidth p)
    {e e' : Nat}
    (hStep : p.denom * e' ≤ (p.denom - p.refresh) * e + (p.denom - p.refresh) * p.eps + p.denom * p.vW) :
    coneStorage p.delta e' ≤ coneStorage p.delta e := by
  cases nat_lt_or_ge e p.delta with
  | inl hLt =>
    have hLe : e ≤ p.delta := Nat.le_of_lt hLt
    have hMul : p.denom * e' ≤ p.denom * p.delta := nat_le_trans hStep (step_cone_algebra p hCrit hLe)
    have he' : e' ≤ p.delta := nat_le_of_mul_le_mul_left p.denom_pos hMul
    exact nat_le_trans ((coneStorage_le_iff p.delta e').mpr he') (delta_le_coneStorage p.delta e)
  | inr hGe =>
    have hMul : p.denom * e' ≤ p.denom * e := nat_le_trans hStep (step_cone_algebra_above p hCrit hGe)
    have he' : e' ≤ e := nat_le_of_mul_le_mul_left p.denom_pos hMul
    unfold coneStorage
    cases hBle' : Nat.ble e' p.delta with
    | true => exact delta_le_coneStorage p.delta e
    | false => exact nat_le_trans he' (le_coneStorage_self p.delta e)

/-- Packages critical-bandwidth tracking dynamics `TrackingParams` as a `DiscreteDissipative`
component over `natOrderedScale` with neutral input/output coupling (`0 ≤ 0`). -/
def coevDriftComponent (p : TrackingParams) (hCrit : MeetsCriticalBandwidth p) :
    Becoming.Kernel.DissipativeOpen.DiscreteDissipative Nat
      Becoming.Kernel.DissipativeOpen.natOrderedScale Nat Unit Nat where
  step e _ e' :=
    p.denom * e' ≤ (p.denom - p.refresh) * e + (p.denom - p.refresh) * p.eps + p.denom * p.vW
  out _ _ := 0
  storage := coneStorage p.delta
  inRate _ _ := 0
  outRate _ _ := 0
  dissipative _ _ _ hStep := coneStorage_step_nonincrease p hCrit hStep

/-- Via `Becoming.Kernel.DissipativeOpen.neutral_pair_invariant`, the viability cone sublevel
`{ e | coneStorage p.delta e ≤ p.delta }` is `Modal.Closed` under `coevDriftComponent` steps. -/
theorem coev_drift_sublevel_closed (p : TrackingParams) (hCrit : MeetsCriticalBandwidth p) :
    Becoming.Kernel.Modal.Closed
      ((coevDriftComponent p hCrit).allowedStepRel (fun _ _ => True))
      ((coevDriftComponent p hCrit).sublevel p.delta) :=
  Becoming.Kernel.DissipativeOpen.neutral_pair_invariant
    (coevDriftComponent p hCrit) p.delta
    Becoming.Kernel.DissipativeOpen.natOrderedScale_rightCancellative
    (fun _ _ _ => Nat.le_refl 0)

/-- Multi-generation monotone excess-drift non-increase along any `Generative.Trace` of
`coevDriftComponent`. -/
theorem coev_drift_trace_le (p : TrackingParams) (hCrit : MeetsCriticalBandwidth p)
    {e e' : Nat} {us : List Unit}
    (hTr : Generative.Trace ((coevDriftComponent p hCrit).toProcess (fun _ _ => True)) e us e') :
    coneStorage p.delta e' ≤ coneStorage p.delta e :=
  (coevDriftComponent p hCrit).storage_trace_le
    Becoming.Kernel.DissipativeOpen.natOrderedScale_rightCancellative
    (fun _ _ _ => Nat.le_refl 0) hTr

/-! ## 4. Finite Stock Shortfall (`Becoming.Kernel.FiniteCounting`) & Evaluative Independence -/

/-- Combines `babel_overcoinage_breaches_reserve` with
`Becoming.Kernel.FiniteCounting.no_injective_into_shorter_list`: the reserve-breaching coinage
count `n` (`reserveMax < n`) returned by `babel_overcoinage_breaches_reserve 0 1 reserveMax`
breaches `floor + n * upkeepPerWord` for any `1 ≤ upkeepPerWord` and cannot injectively embed any
duplicate-free list `xs` of length `n` into a table `ys` with `ys.length ≤ reserveMax`. -/
theorem coev_babel_overcoinage_overflows_stock {α β : Type}
    (floor upkeepPerWord reserveMax : Nat) (hUp : 1 ≤ upkeepPerWord) :
    ∃ n : Nat,
      reserveMax < floor + n * upkeepPerWord ∧
      ∀ (xs : List α) (ys : List β) (f : α → β),
        xs.length = n →
        ys.length ≤ reserveMax →
        Becoming.Distinct xs →
        (∀ x, x ∈ xs → f x ∈ ys) →
        (∀ x y, x ∈ xs → y ∈ xs → f x = f y → x = y) →
        False := by
  rcases babel_overcoinage_breaches_reserve 0 1 reserveMax (nat_le_refl 1) with ⟨n, hLtRaw⟩
  have hGt : reserveMax < n := by
    have h0 : 0 + n * 1 = n := (Nat.zero_add (n * 1)).trans (nat_mul_one n)
    rw [h0] at hLtRaw
    exact hLtRaw
  have hMul : n ≤ n * upkeepPerWord := by
    calc
      n = n * 1 := (nat_mul_one n).symm
      _ ≤ n * upkeepPerWord := nat_mul_le_mul_left n hUp
  refine ⟨n, nat_lt_of_lt_of_le hGt (nat_le_trans hMul (Nat.le_add_left (n * upkeepPerWord) floor)), ?_⟩
  intro xs ys f hLen hYs hDist hCov hInj
  have hShort : ys.length < xs.length := by
    rw [hLen]
    exact nat_lt_of_le_of_lt hYs hGt
  exact Becoming.Kernel.FiniteCounting.no_injective_into_shorter_list hDist f hCov hInj hShort

/-- Folds `CorpusCoevolution.Boundaries.CoevConfigHolds` directly through
`Becoming.Kernel.Modal.paramIndep_of_dynamics` and `Becoming.Kernel.Modal.ParamIndep.cannot_entail`:
coevolutionary viability never entails an unrestricted normative orientation `UnrestrictedNorm`. -/
theorem coev_kernel_eval_indep_fold :
    ¬ (∀ (cfg' : CoevViableConfig) (sig : Bool → Prop),
      CoevConfigHolds cfg' → UnrestrictedNorm sig) := by
  rcases inhabited_coev_config_holds with ⟨cfg0, hHolds⟩
  have hFail : ¬ UnrestrictedNorm boundedRivalNorm := fun hUnr => Bool.noConfusion (hUnr false)
  exact (Becoming.Kernel.Modal.paramIndep_of_dynamics CoevConfigHolds).cannot_entail
    (d := cfg0) (v := boundedRivalNorm) hHolds hFail

end CorpusCoevolution.KernelBridge
