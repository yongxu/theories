import StructuralRecurrence.Core
import OperationalSpace.WillemsDissipative
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# StructuralRecurrenceDynamics.ReservePhaseTransition — Real-Valued Reserve & Small-Gain Phase Transitions (`L2`, Mathlib)

AI-written (Row `SR3-L2`, 7 December 2026). Mathlib quantitative dynamical companion to `0`-axiom
`StructuralRecurrence` (`L1`), joining `StructuralRecurrence.Core` (`ClassUnceasing`) onto
`OperationalSpace.Willems` (`RelDissipative`, `run_dissipation_telescope`, `storage_exp_decay_run`,
`nNode_small_gain_certifies_kernel`, `small_gain_gt_one_escapes_parametric`):

1. **Real-Valued Reserve & Drawdown Components (`realReserveComp`, `realDrawdownComp`):**
   - `realReserveComp : OperationalSpace.Willems.RelDissipative ℝ (ℝ × ℝ) ℝ` models real reserve
     transitions `r' = r + renew - draw` with storage `-r` and signed supply `draw - renew`.
   - `realDrawdownComp` shares the exact transition relation with storage `r` and signed supply
     `renew - draw`, enabling direct telescoping upper bounds via `RelDissipative.run_dissipation_telescope`.
2. **Bilateral Draw–Renewal Phase Transition (`bilateral_draw_renewal_phase_transition`):**
   - Viable phase (`draw ≤ renew`): certifies eternal `Becoming.Viability.Kernel` for `{r | floor ≤ r}`
     and exhibits an inhabited linear-recurrence run with a reserve-gated `Becoming.Web` satisfying
     `StructuralRecurrence.ClassUnceasing`.
   - Deficit phase (`renew + δ ≤ draw`, `0 < δ`): proves finite-time floor breach at
     `N ≤ Nat.ceil ((r₀ - floor) / δ) + 1` via `RelDissipative.run_dissipation_telescope` and
     Archimedean ceiling bounds, refuting both `Becoming.Viability.Kernel` and any reserve-gated
     `StructuralRecurrence.ClassUnceasing`.
3. **Exponential Headroom Recovery (`exponential_headroom_recovery`):**
   - Derives `target - r n ≤ (1 - γ) ^ n * (target - r 0)` for `γ ≤ 1` directly from
     `RelDissipative.storage_exp_decay_run`, plus an inhabited concrete recovery witness.
4. **Plural Cyclic Renewal Small-Gain Phase Transition (`cyclic_plural_renewal_small_gain_phase_transition`):**
   - Joins `nNode_small_gain_certifies_kernel` (`vᵀ (I - G) ≥ 0`) against
     `small_gain_gt_one_escapes_parametric` (`1 < η₁ * η₂`), plus a concrete `Bool` 2-carrier witness.

Not proved and outside this module (Rule 2 limitations): empirical correspondence of reserve or
gain parameters on biological, neural, or institutional systems; certification of eternal recurrence
from finite observation prefixes (`验 ⊭`); or normative obligations from dynamical laws (`独 ⊭`).
-/

namespace StructuralRecurrenceDynamics

open OperationalSpace.Willems

/-- Real-valued reserve dissipative component with state `r : ℝ`, input `(draw, renew) : ℝ × ℝ`,
deterministic update `r' = r + renew - draw`, storage `V(r) := -r`, and signed supply rate
`w(draw, renew) := draw - renew`. -/
def realReserveComp : RelDissipative ℝ (ℝ × ℝ) ℝ :=
  RelDissipative.ofDet
    (fun r u => r + u.2 - u.1)
    (fun r _ => r)
    (fun r => -r)
    (fun u _ => u.1 - u.2)
    (fun _ _ => by linarith)

/-- Dual drawdown view of `realReserveComp` sharing the exact transition relation with storage `r`
and supply rate `renew - draw`, so `RelDissipative.run_dissipation_telescope` bounds reserve drawdown
from above. -/
def realDrawdownComp : RelDissipative ℝ (ℝ × ℝ) ℝ :=
  RelDissipative.ofDet
    (fun r u => r + u.2 - u.1)
    (fun r _ => r)
    (fun r => r)
    (fun u _ => u.2 - u.1)
    (fun _ _ => by linarith)

/-- A `Becoming.Web F C` is reserve-gated along a trajectory `r` at threshold `floor` when every
active formation at step `t` requires reserve at or above `floor`. -/
def ReserveGated {F C : Type} {Allowed : ℝ → ℝ × ℝ → Prop}
    (W : Becoming.Web F C) (r : Becoming.Run (realReserveComp.toProcess Allowed))
    (floor : ℝ) : Prop :=
  ∀ t f, W.active t f → floor ≤ r.state t

/-- **Viable Linear-Recurrence Phase (`draw ≤ renew`):**
Under non-overdraw (`draw ≤ renew`), `realReserveComp` certifies eternal `Becoming.Viability.Kernel`
on `{res | floor ≤ res}` from any `r₀ ≥ floor`, and any constant linear-recurrence schedule
`d ≤ p` inhabits a reserve-gated `Becoming.Web` satisfying `StructuralRecurrence.ClassUnceasing`. -/
theorem viable_reserve_phase (floor : ℝ) :
    (∀ (Allowed : ℝ → ℝ × ℝ → Prop) (r₀ : ℝ),
      (∀ res u, Allowed res u → u.1 ≤ u.2) →
      floor ≤ r₀ →
      Becoming.Viability.Kernel (realReserveComp.toProcess Allowed)
        (fun res => floor ≤ res) r₀) ∧
    (∀ (d p r₀ : ℝ), d ≤ p → floor ≤ r₀ →
      ∃ (r : Becoming.Run (realReserveComp.toProcess (fun _ u => u.1 ≤ u.2)))
        (W : Becoming.Web Unit Unit),
        r.state 0 = r₀ ∧
        (∀ n : Nat, r.state n = r₀ + (n : ℝ) * (p - d)) ∧
        ReserveGated W r floor ∧
        StructuralRecurrence.ClassUnceasing W (fun _ => ()) ()) := by
  constructor
  · intro Allowed r₀ hNonOverdraw hFloor
    have hSupply : ∀ res u, Allowed res u →
        realReserveComp.supplyRate u (realReserveComp.out res u) ≤ 0 := by
      intro res u hA
      change u.1 - u.2 ≤ 0
      linarith [hNonOverdraw res u hA]
    have hGuard : ∀ res, realReserveComp.storage res ≤ -floor → floor ≤ res := by
      intro res hS
      change -res ≤ -floor at hS
      linarith
    exact realReserveComp.sublevel_certifies_kernel (-floor) hSupply hGuard
      (by change -r₀ ≤ -floor; linarith)
  · intro d p r₀ hdp hr₀
    let r : Becoming.Run (realReserveComp.toProcess (fun _ u => u.1 ≤ u.2)) :=
      { state := fun n => r₀ + (n : ℝ) * (p - d)
        act := fun _ => (d, p)
        step := fun n => by
          refine ⟨hdp, ?_⟩
          change r₀ + ((n + 1 : Nat) : ℝ) * (p - d) =
            (r₀ + (n : ℝ) * (p - d)) + p - d
          push_cast
          ring }
    have hFloorAll : ∀ n : Nat, floor ≤ r.state n := by
      intro n
      have hNonneg : 0 ≤ (n : ℝ) * (p - d) :=
        mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hdp)
      change floor ≤ r₀ + (n : ℝ) * (p - d)
      linarith
    let W : Becoming.Web Unit Unit :=
      { level := fun _ _ => 0
        active := fun t _ => floor ≤ r.state t ∧ t % 2 = 1
        requires := fun _ _ _ => False
        need := fun _ _ _ => 0
        draws := fun _ _ _ => False }
    have hGated : ReserveGated W r floor := by
      intro t _ hAct
      exact hAct.1
    have hUnceasing : StructuralRecurrence.ClassUnceasing W (fun _ => ()) () := by
      intro N
      refine ⟨2 * N, by omega, (), rfl, ?_, ⟨hFloorAll (2 * N + 1), by omega⟩⟩
      intro hEven
      have hMod : (2 * N) % 2 = 1 := hEven.2
      omega
    have hr0 : r.state 0 = r₀ := by
      change r₀ + ((0 : Nat) : ℝ) * (p - d) = r₀
      simp
    exact ⟨r, W, hr0, fun _ => rfl, hGated, hUnceasing⟩

/-- **Finite-Time Deficit Breach Phase (`renew + δ ≤ draw`):**
Along any run of `realReserveComp` with persistent net deficit `renew + δ ≤ draw` (`0 < δ`),
`RelDissipative.run_dissipation_telescope` and the Archimedean ceiling bound establish
`r.state t < floor` for all `t ≥ N` with `N ≤ Nat.ceil ((r.state 0 - floor) / δ) + 1`,
refuting both `Becoming.Viability.Kernel` and any reserve-gated `ClassUnceasing`. -/
theorem drawdown_deficit_breach_phase (floor : ℝ)
    (Allowed : ℝ → ℝ × ℝ → Prop)
    (r : Becoming.Run (realReserveComp.toProcess Allowed))
    (δ : ℝ) (hδ : 0 < δ)
    (hDeficit : ∀ k : Nat, (r.act k).2 + δ ≤ (r.act k).1) :
    ∃ N : Nat,
      N ≤ Nat.ceil ((r.state 0 - floor) / δ) + 1 ∧
      (∀ t : Nat, N ≤ t → r.state t < floor) ∧
      ¬ Becoming.Viability.Kernel (realReserveComp.toProcess Allowed)
          (fun res => floor ≤ res) (r.state 0) ∧
      (∀ {F C S : Type} (W : Becoming.Web F C) (cls : F → S) (s : S),
        ReserveGated W r floor → ¬ StructuralRecurrence.ClassUnceasing W cls s) := by
  have hTele : ∀ n : Nat, r.state n ≤ r.state 0 - (n : ℝ) * δ := by
    intro n
    let rDraw : Becoming.Run (realDrawdownComp.toProcess Allowed) :=
      ⟨r.state, r.act, r.step⟩
    have hT := realDrawdownComp.run_dissipation_telescope rDraw n
    change r.state n - r.state 0 ≤
      ∑ k ∈ Finset.range n, ((r.act k).2 - (r.act k).1) at hT
    have hSumLe :
        ∑ k ∈ Finset.range n, ((r.act k).2 - (r.act k).1) ≤
          ∑ _k ∈ Finset.range n, (-δ) := by
      refine Finset.sum_le_sum fun k _ => ?_
      linarith [hDeficit k]
    have hConst : (∑ _k ∈ Finset.range n, (-δ)) = -(n : ℝ) * δ := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    linarith
  let N : Nat := Nat.ceil ((r.state 0 - floor) / δ) + 1
  have hCeil : (r.state 0 - floor) / δ ≤ (Nat.ceil ((r.state 0 - floor) / δ) : ℝ) :=
    Nat.le_ceil ((r.state 0 - floor) / δ)
  have hDivLt : (r.state 0 - floor) / δ < (N : ℝ) := by
    have hCastN : (N : ℝ) = (Nat.ceil ((r.state 0 - floor) / δ) : ℝ) + 1 := by
      simp [N]
    linarith
  have hMulLt : r.state 0 - floor < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp hDivLt
  have hBreachAll : ∀ t : Nat, N ≤ t → r.state t < floor := by
    intro t ht
    have htReal : (N : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr ht
    have hMulLe : (N : ℝ) * δ ≤ (t : ℝ) * δ := mul_le_mul_of_nonneg_right htReal hδ.le
    have htBound := hTele t
    linarith
  have hNotKern :
      ¬ Becoming.Viability.Kernel (realReserveComp.toProcess Allowed)
          (fun res => floor ≤ res) (r.state 0) := by
    intro hKern
    have hReachN :
        Becoming.Reach (realReserveComp.toProcess Allowed) (r.state 0) (r.state N) :=
      Nat.zero_add N ▸ r.reach 0 N
    have hGe : floor ≤ r.state N := hKern (r.state N) hReachN
    have hLt : r.state N < floor := hBreachAll N le_rfl
    linarith
  have hNotCls :
      ∀ {F C S : Type} (W : Becoming.Web F C) (cls : F → S) (s : S),
        ReserveGated W r floor → ¬ StructuralRecurrence.ClassUnceasing W cls s := by
    intro F C S W cls s hGated hCls
    obtain ⟨t, ht, f, _, _, hAct⟩ := hCls N
    have hGe : floor ≤ r.state (t + 1) := hGated (t + 1) f hAct
    have hLt : r.state (t + 1) < floor := hBreachAll (t + 1) (Nat.le_succ_of_le ht)
    linarith
  exact ⟨N, le_rfl, hBreachAll, hNotKern, hNotCls⟩

/-- **Bilateral Draw–Renewal Phase Transition (`bilateral_draw_renewal_phase_transition`):**
Sharp phase split on `realReserveComp`:
1. When `draw ≤ renew`, `{res | floor ≤ res}` lies inside `Becoming.Viability.Kernel` and admits a
   linear-recurrence trajectory sustaining a reserve-gated `StructuralRecurrence.ClassUnceasing` web.
2. When `renew + δ ≤ draw` (`0 < δ`), `RelDissipative.run_dissipation_telescope` + Archimedean
   bounds force `r.state t < floor` for all `t ≥ N` with `N ≤ Nat.ceil ((r.state 0 - floor) / δ) + 1`,
   refuting `Becoming.Viability.Kernel` and every reserve-gated `ClassUnceasing`. -/
theorem bilateral_draw_renewal_phase_transition (floor : ℝ) :
    ((∀ (Allowed : ℝ → ℝ × ℝ → Prop) (r₀ : ℝ),
        (∀ res u, Allowed res u → u.1 ≤ u.2) →
        floor ≤ r₀ →
        Becoming.Viability.Kernel (realReserveComp.toProcess Allowed)
          (fun res => floor ≤ res) r₀) ∧
      (∀ (d p r₀ : ℝ), d ≤ p → floor ≤ r₀ →
        ∃ (r : Becoming.Run (realReserveComp.toProcess (fun _ u => u.1 ≤ u.2)))
          (W : Becoming.Web Unit Unit),
          r.state 0 = r₀ ∧
          (∀ n : Nat, r.state n = r₀ + (n : ℝ) * (p - d)) ∧
          ReserveGated W r floor ∧
          StructuralRecurrence.ClassUnceasing W (fun _ => ()) ())) ∧
    (∀ (Allowed : ℝ → ℝ × ℝ → Prop)
      (r : Becoming.Run (realReserveComp.toProcess Allowed))
      (δ : ℝ), 0 < δ →
      (∀ k : Nat, (r.act k).2 + δ ≤ (r.act k).1) →
      ∃ N : Nat,
        N ≤ Nat.ceil ((r.state 0 - floor) / δ) + 1 ∧
        (∀ t : Nat, N ≤ t → r.state t < floor) ∧
        ¬ Becoming.Viability.Kernel (realReserveComp.toProcess Allowed)
            (fun res => floor ≤ res) (r.state 0) ∧
        (∀ {F C S : Type} (W : Becoming.Web F C) (cls : F → S) (s : S),
          ReserveGated W r floor → ¬ StructuralRecurrence.ClassUnceasing W cls s)) := by
  constructor
  · exact viable_reserve_phase floor
  · intro Allowed r δ hδ hDeficit
    exact drawdown_deficit_breach_phase floor Allowed r δ hδ hDeficit

/-- Target-headroom dissipative component with state `r : ℝ`, transition identical to
`realReserveComp`, storage `V(r) := target - r`, and signed supply rate `draw - renew`. -/
def targetGapComp (target : ℝ) : RelDissipative ℝ (ℝ × ℝ) ℝ where
  step := realReserveComp.step
  out := realReserveComp.out
  storage := fun r => target - r
  supplyRate := realReserveComp.supplyRate
  dissipative := fun x u x' hstep => by
    have hd := realReserveComp.dissipative x u x' hstep
    change -x' - (-x) ≤ realReserveComp.supplyRate u (realReserveComp.out x u) at hd
    change (target - x') - (target - x) ≤ realReserveComp.supplyRate u (realReserveComp.out x u)
    linarith

/-- **Exponential Headroom Recovery (`exponential_headroom_recovery`):**
Whenever net renewal meets proportional shortfall `u.1 - u.2 ≤ -γ * (target - x)` with `γ ≤ 1`,
the target gap `target - r.state n` decays geometrically along every run of `realReserveComp` via
`RelDissipative.storage_exp_decay_run`: `target - r.state n ≤ (1 - γ) ^ n * (target - r.state 0)`. -/
theorem exponential_headroom_recovery
    (Allowed : ℝ → ℝ × ℝ → Prop) (target γ : ℝ) (hγ1 : γ ≤ 1)
    (hDecay : ∀ x u, Allowed x u → u.1 - u.2 ≤ -γ * (target - x))
    (r : Becoming.Run (realReserveComp.toProcess Allowed)) (n : Nat) :
    target - r.state n ≤ (1 - γ) ^ n * (target - r.state 0) := by
  let rGap : Becoming.Run ((targetGapComp target).toProcess Allowed) :=
    ⟨r.state, r.act, r.step⟩
  have hDecayGap : ∀ x u, Allowed x u →
      (targetGapComp target).supplyRate u ((targetGapComp target).out x u) ≤
        -γ * (targetGapComp target).storage x :=
    fun x u hA => hDecay x u hA
  exact (targetGapComp target).storage_exp_decay_run hγ1 hDecayGap rGap n

/-- Helper trajectory for `exponential_headroom_recovery_witness`. -/
noncomputable def expRecoveryState : Nat → ℝ
  | 0 => 2
  | n + 1 => expRecoveryState n + (1 / 2 : ℝ) * (10 - expRecoveryState n)

/-- Inhabited concrete witness for `exponential_headroom_recovery` (`target = 10, r₀ = 2, γ = 1/2`). -/
theorem exponential_headroom_recovery_witness :
    let Allowed : ℝ → ℝ × ℝ → Prop := fun x u => u.1 = 0 ∧ u.2 = (1 / 2 : ℝ) * (10 - x)
    ∃ r : Becoming.Run (realReserveComp.toProcess Allowed),
      r.state 0 = 2 ∧
      ∀ n : Nat, 10 - r.state n ≤ (1 - (1 / 2 : ℝ)) ^ n * (10 - r.state 0) := by
  intro Allowed
  let r : Becoming.Run (realReserveComp.toProcess Allowed) :=
    { state := expRecoveryState
      act := fun n => (0, (1 / 2 : ℝ) * (10 - expRecoveryState n))
      step := fun n => by
        refine ⟨⟨rfl, rfl⟩, ?_⟩
        change expRecoveryState (n + 1) =
          expRecoveryState n + (1 / 2 : ℝ) * (10 - expRecoveryState n) - 0
        simp [expRecoveryState] }
  refine ⟨r, rfl, fun n => ?_⟩
  refine exponential_headroom_recovery Allowed 10 (1 / 2) (by norm_num) ?_ r n
  intro x u ⟨hu1, hu2⟩
  linarith

/-- **Cyclic Plural Renewal Small-Gain Phase Transition
(`cyclic_plural_renewal_small_gain_phase_transition`):**
Joins the general `n`-node M-matrix small-gain viability kernel
(`nNode_small_gain_certifies_kernel`) against the parametric supercritical cross-feedback escape wall
(`small_gain_gt_one_escapes_parametric` for `1 < η₁ * η₂`). -/
theorem cyclic_plural_renewal_small_gain_phase_transition :
    (∀ {ι : Type} [Fintype ι] {X U Y : ι → Type}
      (comp : ∀ i, RelDissipative (X i) (U i) (Y i))
      (Allowed : (∀ i, X i) → (∀ i, U i) → Prop)
      (φ : ∀ i, Y i → ℝ) (hφ : ∀ i y, 0 ≤ φ i y)
      (G : ι → ι → ℝ) (v : ι → ℝ) (hv : ∀ i, 0 ≤ v i)
      (hCol : ∀ j, ∑ i : ι, v i * G i j ≤ v j)
      (hSup : ∀ x u, Allowed x u → ∀ i,
        (comp i).supplyRate (u i) ((comp i).out (x i) (u i)) ≤
          (∑ j : ι, G i j * φ j ((comp j).out (x j) (u j))) -
            φ i ((comp i).out (x i) (u i)))
      (R : ℝ), ∀ {guard : (∀ i, X i) → Prop},
      (∀ x, (∑ i : ι, v i * (comp i).storage (x i)) ≤ R → guard x) →
      ∀ {x : ∀ i, X i}, (∑ i : ι, v i * (comp i).storage (x i)) ≤ R →
      Becoming.Viability.Kernel
        (nNodeSmallGainNetwork comp Allowed φ hφ G v hv hCol hSup).networkProcess guard x) ∧
    (∀ {η₁ η₂ : ℝ}, 0 < η₁ → 0 < η₂ → 1 < η₁ * η₂ →
      ∀ {x₀ : ℝ × ℝ}, x₀ ≠ (0, 0) →
      ∀ {w₁ w₂ : ℝ}, 0 < w₁ → 0 < w₂ → ∀ R' : ℝ,
      (∃ k : Nat,
        Becoming.Reach (crossFeedbackProcess (gainComp η₁) (gainComp η₂)) x₀
          ((gainLoopRun η₁ η₂ x₀).state (2 * k)) ∧
        R' < w₁ * (gainComp η₁).storage ((gainLoopRun η₁ η₂ x₀).state (2 * k)).1 +
            w₂ * (gainComp η₂).storage ((gainLoopRun η₁ η₂ x₀).state (2 * k)).2) ∧
      ¬ Becoming.Viability.Kernel (crossFeedbackProcess (gainComp η₁) (gainComp η₂))
          (fun x => w₁ * (gainComp η₁).storage x.1 + w₂ * (gainComp η₂).storage x.2 ≤ R') x₀) := by
  constructor
  · intro ι _ X U Y comp Allowed φ hφ G v hv hCol hSup R guard hGuard x hx
    exact nNode_small_gain_certifies_kernel comp Allowed φ hφ G v hv hCol hSup R hGuard hx
  · intro η₁ η₂ hη₁ hη₂ hProd x₀ hx₀ w₁ w₂ hw₁ hw₂ R'
    exact small_gain_gt_one_escapes_parametric hη₁ hη₂ hProd hx₀ hw₁ hw₂ R'

/-- Concrete `Bool` 2-carrier witness instantiating `nNode_small_gain_certifies_kernel` at
`(γ₁ = 1/2, γ₂ = 1)` versus `small_gain_gt_one_escapes_parametric` at `(η₁ = 2, η₂ = 1)`. -/
theorem cyclic_plural_renewal_small_gain_concrete_witness :
    let comp : Bool → RelDissipative ℝ ℝ ℝ := fun b => if b then gainComp 1 else gainComp (1 / 2)
    let Allowed : (Bool → ℝ) → (Bool → ℝ) → Prop := fun x u =>
      u false = (comp true).out (x true) (u true) ∧
      u true = (comp false).out (x false) (u false)
    let φ : Bool → ℝ → ℝ := fun _ y => y ^ 2
    let G : Bool → Bool → ℝ := fun i j =>
      match i, j with
      | false, true => (1 / 4 : ℝ)
      | true, false => 1
      | _, _ => 0
    let v : Bool → ℝ := fun b => if b then (5 / 8 : ℝ) else 1
    let hφ : ∀ i y, 0 ≤ φ i y := fun _ y => sq_nonneg y
    let hv : ∀ i, 0 ≤ v i := fun b => by cases b <;> (simp [v]; try norm_num)
    let hCol : ∀ j, ∑ i : Bool, v i * G i j ≤ v j := by
      intro j
      cases j <;> simp [v, G] <;> norm_num
    let hSup : ∀ x u, Allowed x u → ∀ i,
        (comp i).supplyRate (u i) ((comp i).out (x i) (u i)) ≤
          (∑ j : Bool, G i j * φ j ((comp j).out (x j) (u j))) -
            φ i ((comp i).out (x i) (u i)) := by
      intro x u hAllow i
      cases i
      · simp [comp, gainComp, RelDissipative.ofDet, φ, G, hAllow.1]
        nlinarith [sq_nonneg (x true), sq_nonneg (x false)]
      · simp [comp, gainComp, RelDissipative.ofDet, φ, G, hAllow.2]
    let x₀ : Bool → ℝ := fun _ => 1
    Becoming.Viability.Kernel
      (nNodeSmallGainNetwork comp Allowed φ hφ G v hv hCol hSup).networkProcess
      (fun x => ∑ i : Bool, v i * (comp i).storage (x i) ≤ 2) x₀ ∧
    ¬ Becoming.Viability.Kernel (crossFeedbackProcess (gainComp 2) (gainComp 1))
        (fun z => 1 * (gainComp 2).storage z.1 + (5 / 8 : ℝ) * (gainComp 1).storage z.2 ≤ 2)
        (1, 1) := by
  intro comp Allowed φ G v hφ hv hCol hSup x₀
  constructor
  · refine nNode_small_gain_certifies_kernel comp Allowed φ hφ G v hv hCol hSup 2
      (fun _ h => h) ?_
    simp [v, comp, gainComp, RelDissipative.ofDet, x₀]
    norm_num
  · refine (small_gain_gt_one_escapes_parametric (γ₁ := 2) (γ₂ := 1)
      (by norm_num) (by norm_num) (by norm_num)
      (x₀ := (1, 1)) (by simp) (w₁ := 1) (w₂ := 5 / 8)
      (by norm_num) (by norm_num) 2).2

end StructuralRecurrenceDynamics
