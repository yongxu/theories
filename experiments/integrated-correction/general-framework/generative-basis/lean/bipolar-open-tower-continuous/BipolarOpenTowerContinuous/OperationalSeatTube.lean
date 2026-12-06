import Mathlib.Tactic
import Becoming.Kernel.Enriched
import OperationalSpace.Base
import OperationalSpace.RealScale
import OperationalSpace.WillemsDissipative
import OperationalSpace.DPIAsDissipation

/-!
# Operational Seat Tube & Real-Valued Lax Simulation (`BipolarOpenTowerContinuous.SeatTube`)

AI-written (Row `BOT2`, 7 December 2026). Continuous/operational lift of
`BipolarOpenTower.ApproxSeat` onto `OperationalSpace.Base`, `OperationalSpace.RealScale`,
`OperationalSpace.Willems`, `OperationalSpace.DPIAsDissipation`, and `Becoming.Kernel.Enriched`
(`Std 3` axioms via Mathlib: `propext`, `Classical.choice`, `Quot.sound`; zero `sorry`, zero
`admit`, zero `axiom`, zero `private`, zero `lemma`, zero `class`, zero unnamed `instance`).

Formalizes:
1. **Channel-Induced Real Lax Simulation (`channel_induces_real_vsim`):**
   Every operational endo-channel `Φ : PositiveUnitMap B B` induces a zero-excursion
   `Becoming.Kernel.Enriched.VSimulation` over `OperationalSpace.realOrderedScale` via
   `PositiveUnitMap.baseDist_dpi`, linking directly to `channelPairSystem` / `statePairSystem`
   in `OperationalSpace.DPIAsDissipation`.
2. **Absorbing Margin Equivalence & Viability Transfer (`operational_seat_tube_absorbing_iff`,
   `operational_seat_tube_certifies_kernel`):**
   Proves the genuine equivalence `α * R + ε ≤ R ↔ ε ≤ (1 - α) * R` for `0 ≤ α < 1`, `0 ≤ ε`,
   `0 ≤ R`, lifts eternal `Becoming.Viability.Kernel` viability across `VSimulation.absorbing_radius_transfer`
   and `OperationalSpace.ContractiveTube.certifies_kernel`, and instantiates `mixState` tubes.
3. **Supercritical Drift Escape Witnesses (`supercritical_operational_drift_escapes`,
   `supercritical_gain_gt_one_escapes`):**
   Concrete `ℝ` trajectories where `ε > (1 - α) * R` or `α > 1` on a nonzero state escape the
   radius `R` band in finitely many steps and fail eternal `Becoming.Viability.Kernel`.

Not proved and outside this module (`AGENTS.md` Rule 2 limitations): empirical calibration of
base-norm distinguishability, contraction factors `α`, or excursion bounds `ε` on physical or
learned substrates, finite-prefix certification of eternal viability, or normative selection among
viable trajectories.
-/

namespace BipolarOpenTowerContinuous.SeatTube

open OperationalSpace

universe u v w z q

/-! ## 1. Channel-Induced Zero-Excursion `VSimulation` over `realOrderedScale` -/

/-- Zero-excursion `Becoming.Kernel.Enriched.VSimulation` over `OperationalSpace.realOrderedScale`
induced by any operational endo-channel `Φ : PositiveUnitMap B B` via `PositiveUnitMap.baseDist_dpi`. -/
noncomputable def channel_induces_real_vsim
    {V : Type u} [AddCommGroup V] [Module ℝ V] {B : BaseNormSpace V}
    (Φ : PositiveUnitMap B B) :
    Becoming.Kernel.Enriched.VSimulation OperationalSpace.realOrderedScale
      (OperationalSpace.detProcess Φ.applyState)
      (OperationalSpace.detProcess Φ.applyState) where
  near := fun ρ σ r => B.baseDist ρ.val σ.val ≤ r
  gain := id
  near_mono := fun hLe hNear => le_trans hNear hLe
  gain_mono := fun hLe => hLe
  step_sim := by
    intro ρ _ ρ' σ r hStep hNear
    refine ⟨(), Φ.applyState σ, rfl, ?_⟩
    change B.baseDist ρ'.val (Φ.applyState σ).val ≤ r
    have hEq : ρ' = Φ.applyState ρ := hStep
    rw [hEq]
    exact le_trans (Φ.baseDist_dpi ρ σ) hNear

/-- `channel_induces_real_vsim Φ` has identity gain (`gain r = r`, zero excursion) and preserves
every nonnegative radius `R` as an absorbing threshold. -/
theorem channel_vsim_zero_excursion
    {V : Type u} [AddCommGroup V] [Module ℝ V] {B : BaseNormSpace V}
    (Φ : PositiveUnitMap B B) (R : ℝ) :
    (∀ r : ℝ, (channel_induces_real_vsim Φ).gain r = r) ∧
    (∀ {r : ℝ}, OperationalSpace.realOrderedScale.le r R →
      OperationalSpace.realOrderedScale.le ((channel_induces_real_vsim Φ).gain r) R) :=
  ⟨fun _ => rfl, fun h => h⟩

/-- A zero-excursion channel `VSimulation` transfers eternal `Becoming.Viability.Kernel` viability
across any closed `baseDist` ball `B.baseDist ρ.val σ.val ≤ R` via `VSimulation.absorbing_radius_transfer`. -/
theorem channel_vsim_transfers_kernel
    {V : Type u} [AddCommGroup V] [Module ℝ V] {B : BaseNormSpace V}
    (Φ : PositiveUnitMap B B) {R r₀ : ℝ}
    {guardS guardQ : State B → Prop}
    (hGuardTransfer : ∀ ρ σ, guardQ σ → B.baseDist ρ.val σ.val ≤ R → guardS ρ)
    {ρ σ : State B}
    (hKern : Becoming.Viability.Kernel (OperationalSpace.detProcess Φ.applyState) guardQ σ)
    (hNear : B.baseDist ρ.val σ.val ≤ r₀) (hr₀ : r₀ ≤ R) :
    Becoming.Viability.Kernel (OperationalSpace.detProcess Φ.applyState) guardS ρ := by
  have hTransfer :=
    (channel_induces_real_vsim Φ).absorbing_radius_transfer
      (radius := R)
      (fun hr => hr)
      hGuardTransfer
      (Becoming.Viability.kernel_iff_gfp.mp hKern)
      hNear
      hr₀
  exact Becoming.Viability.kernel_iff_gfp.mpr hTransfer.1

/-- `channel_induces_real_vsim Φ` aligns with `OperationalSpace.DPIAsDissipation.statePairSystem`:
every pair within `R` also lies in the eternal viability kernel of the zero-supply Willems pair process. -/
theorem channel_vsim_pair_dissipation_kernel
    {V : Type u} [AddCommGroup V] [Module ℝ V] {B : BaseNormSpace V}
    (Φ : PositiveUnitMap B B) (R : ℝ) {ρ σ : State B}
    (hNear : (channel_induces_real_vsim Φ).near ρ σ R) :
    Becoming.Viability.Kernel
      ((OperationalSpace.DPIAsDissipation.statePairSystem (fun _ : Unit => Φ)).toProcess
        OperationalSpace.DPIAsDissipation.allInputs)
      (fun q : State B × State B => B.baseDist q.1.val q.2.val ≤ R)
      (ρ, σ) :=
  OperationalSpace.DPIAsDissipation.state_indistinguishable_stays_indistinguishable
    (fun _ : Unit => Φ) R hNear

/-! ## 2. Absorbing Radius Margin Equivalence & Eternal Kernel Certification -/

/-- **Absorbing Radius Margin Equivalence (`operational_seat_tube_absorbing_iff`):**
for contraction factor `0 ≤ α < 1`, excursion `0 ≤ ε`, and radius `0 ≤ R`,
tube closedness `α * R + ε ≤ R` holds if and only if excursion fits the remaining margin
`ε ≤ (1 - α) * R`. -/
theorem operational_seat_tube_absorbing_iff
    {α ε R : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hε : 0 ≤ ε) (hR : 0 ≤ R) :
    α * R + ε ≤ R ↔ ε ≤ (1 - α) * R := by
  have h1mα : 0 ≤ 1 - α := sub_nonneg.mpr (le_of_lt hα1)
  have hSumNN : 0 ≤ α * R + ε := add_nonneg (mul_nonneg hα0 hR) hε
  constructor
  · intro h
    have hLe : ε ≤ |1 - α| * R := by
      rw [abs_of_nonneg h1mα]
      linarith
    rwa [abs_of_nonneg h1mα] at hLe
  · intro h
    have hAbs : |α * R + ε| ≤ R := by
      rw [abs_of_nonneg hSumNN]
      linarith
    exact le_trans (le_abs_self (α * R + ε)) hAbs

/-- Under `0 ≤ α < 1`, `0 ≤ ε`, `0 ≤ R`, and `ε ≤ (1 - α) * R`, the affine gain `r ↦ α * r + ε`
is absorbing on `[ -∞, R ]`. -/
theorem operational_seat_tube_gain_absorbing
    {α ε R : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hε : 0 ≤ ε) (hR : 0 ≤ R)
    (hMargin : ε ≤ (1 - α) * R) :
    ∀ r : ℝ, r ≤ R → α * r + ε ≤ R := by
  intro r hr
  have hClosed : α * R + ε ≤ R :=
    (operational_seat_tube_absorbing_iff hα0 hα1 hε hR).mpr hMargin
  have hMul : α * r ≤ α * R := mul_le_mul_of_nonneg_left hr hα0
  linarith

/-- **Operational Seat Tube Kernel Certification (`operational_seat_tube_certifies_kernel`):**
any `VSimulation` over `realOrderedScale` whose gain on `r ≤ radius` is bounded by `α * r + ε`
with `0 ≤ α < 1`, `0 ≤ ε`, `0 ≤ radius`, and `ε ≤ (1 - α) * radius` transfers eternal
`Becoming.Viability.Kernel` viability from `R` to `P` via `VSimulation.absorbing_radius_transfer`. -/
theorem operational_seat_tube_certifies_kernel
    {S : Type v} {A : Type w} {Q : Type z} {B : Type q}
    {P : Generative.Process S A} {R : Generative.Process Q B}
    (sim : Becoming.Kernel.Enriched.VSimulation OperationalSpace.realOrderedScale P R)
    {α ε radius : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hε : 0 ≤ ε) (hRad : 0 ≤ radius)
    (hMargin : ε ≤ (1 - α) * radius)
    (hGain : ∀ r : ℝ, r ≤ radius → sim.gain r ≤ α * r + ε)
    {guardS : S → Prop} {guardQ : Q → Prop}
    (hGuardTransfer : ∀ s q, guardQ q → sim.near s q radius → guardS s)
    {s : S} {q : Q} {r₀ : ℝ}
    (hq : Becoming.Viability.Kernel R guardQ q)
    (hNear : sim.near s q r₀) (hr₀ : r₀ ≤ radius) :
    Becoming.Viability.Kernel P guardS s := by
  have hAbsorb : ∀ {r : ℝ},
      OperationalSpace.realOrderedScale.le r radius →
      OperationalSpace.realOrderedScale.le (sim.gain r) radius := fun {r} hr =>
    le_trans (hGain r hr)
      (operational_seat_tube_gain_absorbing hα0 hα1 hε hRad hMargin r hr)
  have hTransfer :=
    sim.absorbing_radius_transfer hAbsorb hGuardTransfer
      (Becoming.Viability.kernel_iff_gfp.mp hq) hNear hr₀
  exact Becoming.Viability.kernel_iff_gfp.mpr hTransfer.1

/-- Constructive `OperationalSpace.ContractiveTube` built from the margin condition
`ε ≤ (1 - α) * radius`, certifying eternal `Becoming.Viability.Kernel` via `ContractiveTube.certifies_kernel`. -/
noncomputable def contractiveTubeOfMargin {S : Type u}
    (metric : Distinguishability S)
    (step ref : S → S) (viable : S → Prop)
    (α ε radius : ℝ)
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hε : 0 ≤ ε) (hRad : 0 ≤ radius)
    (hMargin : ε ≤ (1 - α) * radius)
    (hStep : ∀ s, metric.dist (step s) (ref (step s)) ≤ α * metric.dist s (ref s) + ε)
    (hSound : ∀ s, metric.dist s (ref s) ≤ radius → viable s) :
    ContractiveTube S where
  metric := metric
  step := step
  ref := ref
  viable := viable
  α := α
  ε := ε
  radius := radius
  hAlphaNonneg := hα0
  hAlphaLtOne := hα1
  hEpsNonneg := hε
  hRadiusClosed := (operational_seat_tube_absorbing_iff hα0 hα1 hε hRad).mpr hMargin
  hStepContract := hStep
  hTubeSound := hSound

/-- Eternal `Becoming.Viability.Kernel` certification for any `contractiveTubeOfMargin`. -/
theorem contractive_tube_margin_certifies_kernel {S : Type u}
    (metric : Distinguishability S)
    (step ref : S → S) (viable : S → Prop)
    (α ε radius : ℝ)
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hε : 0 ≤ ε) (hRad : 0 ≤ radius)
    (hMargin : ε ≤ (1 - α) * radius)
    (hStep : ∀ s, metric.dist (step s) (ref (step s)) ≤ α * metric.dist s (ref s) + ε)
    (hSound : ∀ s, metric.dist s (ref s) ≤ radius → viable s)
    {s : S} (hs : metric.dist s (ref s) ≤ radius) :
    Becoming.Viability.Kernel (OperationalSpace.detProcess step) viable s :=
  (contractiveTubeOfMargin metric step ref viable α ε radius
    hα0 hα1 hε hRad hMargin hStep hSound).certifies_kernel hs

/-- Anchor mixing `ρ ↦ mixState lam h0 h1 ρ σ₀` with `0 < lam ≤ 1` forms a `ContractiveTube`
around `σ₀` and certifies eternal `Becoming.Viability.Kernel` inside any sound `baseDist` ball. -/
theorem mixState_contractive_tube_certifies_kernel
    {V : Type u} [AddCommGroup V] [Module ℝ V] {B : BaseNormSpace V}
    (lam : ℝ) (hPos : 0 < lam) (h1 : lam ≤ 1) (σ₀ : State B)
    (radius : ℝ) (hRad : 0 ≤ radius)
    (viable : State B → Prop)
    (hSound : ∀ ρ : State B, B.baseDist ρ.val σ₀.val ≤ radius → viable ρ)
    {ρ₀ : State B} (hρ₀ : B.baseDist ρ₀.val σ₀.val ≤ radius) :
    Becoming.Viability.Kernel
      (OperationalSpace.detProcess (fun ρ => mixState lam (le_of_lt hPos) h1 ρ σ₀))
      viable ρ₀ := by
  have hα0 : 0 ≤ 1 - lam := sub_nonneg.mpr h1
  have hα1 : 1 - lam < 1 := by linarith
  have hMixId : (mixState lam (le_of_lt hPos) h1 σ₀ σ₀).val = σ₀.val := by
    rw [mixState_val, ← add_smul, sub_add_cancel, one_smul]
  refine contractive_tube_margin_certifies_kernel
    B.stateDistinguishability
    (fun ρ => mixState lam (le_of_lt hPos) h1 ρ σ₀)
    (fun _ => σ₀)
    viable
    (1 - lam) 0 radius
    hα0 hα1 le_rfl hRad
    (by
      have hMul : 0 ≤ lam * radius := mul_nonneg (le_of_lt hPos) hRad
      linarith)
    (fun ρ => by
      change B.baseDist (mixState lam (le_of_lt hPos) h1 ρ σ₀).val σ₀.val ≤
        (1 - lam) * B.baseDist ρ.val σ₀.val + 0
      have hStep := baseDist_mixState_le lam (le_of_lt hPos) h1 ρ σ₀ σ₀
      rw [hMixId] at hStep
      linarith)
    hSound
    hρ₀

/-! ## 3. Supercritical Operational Drift Escape Witnesses -/

/-- **Supercritical Excursion Escape Witness (`supercritical_operational_drift_escapes`):**
for `α = 1 / 2`, `ε = 1`, and `R = 1`, we have `(1 - α) * R < ε` (`1 / 2 < 1`); starting inside the
band at `0` (`|0| ≤ 1`), the two-step iterate of `s ↦ (1 / 2) * s + 1` reaches `3 / 2`, strictly
escaping `|s| ≤ 1` and refuting eternal `Becoming.Viability.Kernel`. -/
theorem supercritical_operational_drift_escapes :
    (let α : ℝ := 1 / 2
     let ε : ℝ := 1
     let R : ℝ := 1
     (1 - α) * R < ε ∧
     (∃ n : Nat,
       Becoming.Reach (OperationalSpace.detProcess (fun s : ℝ => α * s + ε)) 0
         (Nat.iterate (fun s : ℝ => α * s + ε) n 0) ∧
       R < |Nat.iterate (fun s : ℝ => α * s + ε) n 0|) ∧
     ¬ Becoming.Viability.Kernel
         (OperationalSpace.detProcess (fun s : ℝ => α * s + ε))
         (fun s : ℝ => |s| ≤ R) 0) := by
  dsimp only
  let step : ℝ → ℝ := fun s => (1 / 2 : ℝ) * s + 1
  have hReach : Becoming.Reach (OperationalSpace.detProcess step) 0 (Nat.iterate step 2 0) := by
    have h1 : Becoming.Reach (OperationalSpace.detProcess step) 0 (step 0) :=
      Becoming.Reach.of_step (a := ()) rfl
    have h2 : Becoming.Reach (OperationalSpace.detProcess step) (step 0) (step (step 0)) :=
      Becoming.Reach.of_step (a := ()) rfl
    exact h1.trans h2
  have hVal : Nat.iterate step 2 0 = (3 / 2 : ℝ) := by
    change step (step 0) = 3 / 2
    dsimp [step]
    norm_num
  have hEscape : (1 : ℝ) < |Nat.iterate step 2 0| := by
    rw [hVal]
    norm_num
  refine ⟨by norm_num, ⟨2, hReach, hEscape⟩, ?_⟩
  intro hKern
  have hIn : |Nat.iterate step 2 0| ≤ 1 := hKern _ hReach
  linarith

/-- **Supercritical Gain Escape Witness (`supercritical_gain_gt_one_escapes`):**
for `α = 2 > 1` on nonzero initial state `1 / 2` inside `|s| ≤ 1`, two steps of `s ↦ 2 * s` reach
`2`, strictly escaping `|s| ≤ 1` and refuting eternal `Becoming.Viability.Kernel`. -/
theorem supercritical_gain_gt_one_escapes :
    (let α : ℝ := 2
     let R : ℝ := 1
     1 < α ∧
     (∃ n : Nat,
       Becoming.Reach (OperationalSpace.detProcess (fun s : ℝ => α * s)) (1 / 2 : ℝ)
         (Nat.iterate (fun s : ℝ => α * s) n (1 / 2 : ℝ)) ∧
       R < |Nat.iterate (fun s : ℝ => α * s) n (1 / 2 : ℝ)|) ∧
     ¬ Becoming.Viability.Kernel
         (OperationalSpace.detProcess (fun s : ℝ => α * s))
         (fun s : ℝ => |s| ≤ R) (1 / 2 : ℝ)) := by
  dsimp only
  let step : ℝ → ℝ := fun s => (2 : ℝ) * s
  have hReach : Becoming.Reach (OperationalSpace.detProcess step) (1 / 2 : ℝ)
      (Nat.iterate step 2 (1 / 2 : ℝ)) := by
    have h1 : Becoming.Reach (OperationalSpace.detProcess step) (1 / 2 : ℝ) (step (1 / 2 : ℝ)) :=
      Becoming.Reach.of_step (a := ()) rfl
    have h2 : Becoming.Reach (OperationalSpace.detProcess step) (step (1 / 2 : ℝ))
        (step (step (1 / 2 : ℝ))) :=
      Becoming.Reach.of_step (a := ()) rfl
    exact h1.trans h2
  have hVal : Nat.iterate step 2 (1 / 2 : ℝ) = (2 : ℝ) := by
    change step (step (1 / 2 : ℝ)) = 2
    dsimp [step]
    norm_num
  have hEscape : (1 : ℝ) < |Nat.iterate step 2 (1 / 2 : ℝ)| := by
    rw [hVal]
    norm_num
  refine ⟨by norm_num, ⟨2, hReach, hEscape⟩, ?_⟩
  intro hKern
  have hIn : |Nat.iterate step 2 (1 / 2 : ℝ)| ≤ 1 := hKern _ hReach
  linarith

end BipolarOpenTowerContinuous.SeatTube
