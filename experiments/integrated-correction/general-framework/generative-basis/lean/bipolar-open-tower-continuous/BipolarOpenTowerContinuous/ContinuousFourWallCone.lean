import Mathlib.Tactic
import OperationalSpace.Base
import OperationalSpace.WillemsDissipative
import OperationalSpace.ContinuousDissipative
import Becoming.Viability

/-!
# Continuous Four-Wall Unified Viability Cone (`BipolarOpenTowerContinuous.FourWall`)

AI-written (Row `BOT2`, 7 December 2026). Continuous `ℝ` lift of `BipolarOpenTower.FourWall`
onto `OperationalSpace.Willems` (`RelDissipative.sublevel_certifies_kernel`,
`quadratic_small_gain_certifies_kernel`, `small_gain_gt_one_escapes_parametric`),
`OperationalSpace.ContinuousDissipative` (`storage_antitone_of_supply_nonpos`,
`storage_le_gronwallBound`), and `Becoming.Viability.Kernel` (`Std 3` axioms via Mathlib:
`propext`, `Classical.choice`, `Quot.sound`; zero `sorry`, zero `admit`, zero `axiom`,
zero `private`, zero `lemma`, zero `class`, zero unnamed `instance`).

Formalizes:
1. **Continuous Four-Wall Envelope & Mother Equivalence (`ContinuousFourWallEnvelope`,
   `continuous_four_wall_headroom_iff`, `continuous_four_wall_certifies_kernel`):**
   Unifies coarse-quotient draw `coarseDraw`, interface upkeep `ifaceDraw`, turnaround lag draw
   `lagDuration * lagRate`, and pooled external deficit `pooledDeficit` over `ℝ`, certifying eternal
   `Becoming.Viability.Kernel` via `OperationalSpace.Willems.RelDissipative.sublevel_certifies_kernel`.
2. **Continuous-Time Storage & Grönwall Bounds (`continuous_time_four_wall_antitone`,
   `continuous_time_four_wall_gronwall_bound`):**
   Joins instantaneous four-wall supply bounds to `storage_antitone_of_supply_nonpos` and affine
   four-wall drift bounds to `storage_le_gronwallBound`.
3. **Quadratic Small-Gain Dichotomy (`willems_small_gain_dichotomy_witness`):**
   Pairs `quadratic_small_gain_certifies_kernel` (`γ₁ = 1/2, γ₂ = 1`) with
   `small_gain_gt_one_escapes_parametric` (`γ₁ = 2, γ₂ = 1`).
4. **Four Surgical Single-Wall Breach Witnesses (`real_breach_coarse_only`,
   `real_breach_interface_only`, `real_breach_lag_only`, `real_breach_pooled_only`):**
   Each strictly satisfies the remaining three walls individually and jointly (`< reserve - floor`)
   while breaching solely on the named wall.

Not proved and outside this module (`AGENTS.md` Rule 2 limitations): empirical estimation of
continuous draw rates, small-gain constants, or Grönwall drift parameters on physical or neural
substrates, finite-sample certification of eternal viability, or normative selection among feasible
envelopes.
-/

namespace BipolarOpenTowerContinuous.FourWall

open Set
open OperationalSpace.Willems
open OperationalSpace.ContinuousDissipative

/-! ## 1. Continuous Four-Wall Envelope & Eternal Kernel Certification -/

/-- Continuous real-valued four-wall viability envelope combining coarse-quotient draw,
interface upkeep draw, turnaround lag draw `lagDuration * lagRate`, and pooled external deficit
against `reserve` and viability `floor`. -/
structure ContinuousFourWallEnvelope where
  floor : ℝ
  reserve : ℝ
  coarseDraw : ℝ
  ifaceDraw : ℝ
  lagDuration : ℝ
  lagRate : ℝ
  pooledDeficit : ℝ
  floor_nonneg : 0 ≤ floor
  reserve_nonneg : 0 ≤ reserve
  coarseDraw_nonneg : 0 ≤ coarseDraw
  ifaceDraw_nonneg : 0 ≤ ifaceDraw
  lagDuration_nonneg : 0 ≤ lagDuration
  lagRate_nonneg : 0 ≤ lagRate
  pooledDeficit_nonneg : 0 ≤ pooledDeficit

/-- Turnaround lag draw `lagDuration * lagRate`. -/
def ContinuousFourWallEnvelope.lagDraw (E : ContinuousFourWallEnvelope) : ℝ :=
  E.lagDuration * E.lagRate

/-- Total combined four-wall draw. -/
def ContinuousFourWallEnvelope.totalDraw (E : ContinuousFourWallEnvelope) : ℝ :=
  E.coarseDraw + E.ifaceDraw + E.lagDuration * E.lagRate + E.pooledDeficit

/-- Available reserve headroom above `floor`. -/
def ContinuousFourWallEnvelope.headroom (E : ContinuousFourWallEnvelope) : ℝ :=
  E.reserve - E.floor

/-- Unified four-wall viability predicate over `ℝ`. -/
def ContinuousFourWallEnvelope.withinEnvelope (E : ContinuousFourWallEnvelope) : Prop :=
  E.floor + E.coarseDraw + E.ifaceDraw + E.lagDuration * E.lagRate + E.pooledDeficit ≤ E.reserve

/-- Post-draw remaining reserve after all four walls act. -/
def ContinuousFourWallEnvelope.remainingReserve (E : ContinuousFourWallEnvelope) : ℝ :=
  E.reserve - E.coarseDraw - E.ifaceDraw - E.lagDuration * E.lagRate - E.pooledDeficit

theorem ContinuousFourWallEnvelope.totalDraw_nonneg (E : ContinuousFourWallEnvelope) :
    0 ≤ E.totalDraw :=
  add_nonneg
    (add_nonneg
      (add_nonneg E.coarseDraw_nonneg E.ifaceDraw_nonneg)
      (mul_nonneg E.lagDuration_nonneg E.lagRate_nonneg))
    E.pooledDeficit_nonneg

/-- **Continuous Four-Wall Mother Equivalence (`continuous_four_wall_headroom_iff`):**
`floor + coarseDraw + ifaceDraw + lagDuration * lagRate + pooledDeficit ≤ reserve` holds if and only
if remaining reserve stays at or above `floor`. -/
theorem continuous_four_wall_headroom_iff (E : ContinuousFourWallEnvelope) :
    E.floor + E.coarseDraw + E.ifaceDraw + E.lagDuration * E.lagRate + E.pooledDeficit ≤ E.reserve ↔
      E.floor ≤ E.reserve - E.coarseDraw - E.ifaceDraw - E.lagDuration * E.lagRate - E.pooledDeficit := by
  constructor <;> intro h <;> linarith

/-- Equivalent headroom form `E.withinEnvelope ↔ E.totalDraw ≤ E.headroom`. -/
theorem continuous_four_wall_totalDraw_le_headroom_iff (E : ContinuousFourWallEnvelope) :
    E.withinEnvelope ↔ E.totalDraw ≤ E.headroom := by
  unfold ContinuousFourWallEnvelope.withinEnvelope
    ContinuousFourWallEnvelope.totalDraw
    ContinuousFourWallEnvelope.headroom
  constructor <;> intro h <;> linarith

/-- Continuous real-valued reserve component with state `res : ℝ`, input `(draw, renewal)`,
storage `V(res) := -res`, and supply rate `w((draw, renewal), _) := draw - renewal`. -/
noncomputable def continuousReserveComponent : RelDissipative ℝ (ℝ × ℝ) ℝ :=
  RelDissipative.ofDet
    (fun res u => res + u.2 - u.1)
    (fun res _ => res)
    (fun res => -res)
    (fun u _ => u.1 - u.2)
    (fun res u => by ring_nf; exact le_rfl)

/-- Sublevel equivalence `-res ≤ -floor ↔ floor ≤ res` for `continuousReserveComponent`. -/
theorem continuousReserve_sublevel_iff (res floor : ℝ) :
    continuousReserveComponent.storage res ≤ -floor ↔ floor ≤ res := by
  change -res ≤ -floor ↔ floor ≤ res
  constructor <;> intro h <;> linarith

/-- **Continuous Four-Wall Eternal Kernel Certification (`continuous_four_wall_certifies_kernel`):**
whenever `E.withinEnvelope` holds and every allowed transition has non-overdrawing inflow
(`draw ≤ renewal`), the post-four-wall reserve `E.remainingReserve` lies in eternal
`Becoming.Viability.Kernel` of `{res | E.floor ≤ res}` via
`OperationalSpace.Willems.RelDissipative.sublevel_certifies_kernel`. -/
theorem continuous_four_wall_certifies_kernel
    (E : ContinuousFourWallEnvelope)
    (hEnv : E.withinEnvelope)
    {Allowed : ℝ → ℝ × ℝ → Prop}
    (hNeutral : ∀ res u, Allowed res u → u.1 ≤ u.2) :
    Becoming.Viability.Kernel
      (continuousReserveComponent.toProcess Allowed)
      (fun res => E.floor ≤ res)
      E.remainingReserve := by
  have hPost : E.floor ≤ E.remainingReserve :=
    (continuous_four_wall_headroom_iff E).mp hEnv
  have hSub : continuousReserveComponent.storage E.remainingReserve ≤ -E.floor :=
    (continuousReserve_sublevel_iff E.remainingReserve E.floor).mpr hPost
  have hSupply : ∀ res u, Allowed res u →
      continuousReserveComponent.supplyRate u (continuousReserveComponent.out res u) ≤ 0 :=
    fun res u hA => sub_nonpos.mpr (hNeutral res u hA)
  have hGuard : ∀ res, continuousReserveComponent.storage res ≤ -E.floor → E.floor ≤ res :=
    fun res h => (continuousReserve_sublevel_iff res E.floor).mp h
  exact continuousReserveComponent.sublevel_certifies_kernel (-E.floor) hSupply hGuard hSub

/-! ## 2. Continuous-Time Antotonicity & Grönwall Four-Wall Drift Bounds -/

/-- **Continuous-Time Four-Wall Storage Antitonicity (`continuous_time_four_wall_antitone`):**
when instantaneous scalar deficit storage `V : ℝ → ℝ` has derivative bounded by the four-wall
draw rate minus `renewal`, and total four-wall draw rate never exceeds `renewal` on `Ioo a b`,
`V` is weakly antitone on `Icc a b` via
`OperationalSpace.ContinuousDissipative.storage_antitone_of_supply_nonpos`. -/
theorem continuous_time_four_wall_antitone
    {a b : ℝ} {V coarseRate ifaceRate lagInstRate pooledRate renewal : ℝ → ℝ}
    (hc : ContinuousOn V (Icc a b))
    (hd : DifferentiableOn ℝ V (Ioo a b))
    (hflow : ∀ t ∈ Ioo a b,
      deriv V t ≤ coarseRate t + ifaceRate t + lagInstRate t + pooledRate t - renewal t)
    (hnet : ∀ t ∈ Ioo a b,
      coarseRate t + ifaceRate t + lagInstRate t + pooledRate t ≤ renewal t) :
    AntitoneOn V (Icc a b) :=
  storage_antitone_of_supply_nonpos hc hd hflow (fun t ht => sub_nonpos.mpr (hnet t ht))

/-- **Continuous-Time Four-Wall Grönwall Bound (`continuous_time_four_wall_gronwall_bound`):**
under affine drift `rate t ≤ K * V t + E.totalDraw` on `Ico a b`, scalar storage `V t` obeys
the closed-form Grönwall envelope `gronwallBound (V a) K E.totalDraw (t - a)` on `Icc a b` via
`OperationalSpace.ContinuousDissipative.storage_le_gronwallBound`. -/
theorem continuous_time_four_wall_gronwall_bound
    (E : ContinuousFourWallEnvelope) {a b K : ℝ} {V rate : ℝ → ℝ}
    (hc : ContinuousOn V (Icc a b))
    (hd : ∀ t ∈ Ico a b, HasDerivWithinAt V (rate t) (Ici t) t)
    (hflow : ∀ t ∈ Ico a b, rate t ≤ K * V t + E.totalDraw) :
    ∀ t ∈ Icc a b, V t ≤ gronwallBound (V a) K E.totalDraw (t - a) :=
  storage_le_gronwallBound hc hd hflow

/-! ## 3. Quadratic Small-Gain Dichotomy (`γ₁ = 1/2, γ₂ = 1` vs. `γ₁ = 2, γ₂ = 1`) -/

/-- **Quadratic Small-Gain Dichotomy Witness (`willems_small_gain_dichotomy_witness`):**
for any nonzero `x₀ : ℝ × ℝ` and finite sublevel `R` covering `x₀` under `(γ₁ = 1/2, γ₂ = 1)`,
1. `(γ₁ = 1/2, γ₂ = 1)` (`γ₁ * γ₂ = 1/2 ≤ 1`) certifies eternal `Becoming.Viability.Kernel`
   via `OperationalSpace.Willems.quadratic_small_gain_certifies_kernel`;
2. `(γ₁ = 2, γ₂ = 1)` (`γ₁ * γ₂ = 2 > 1`) escapes every finite `R` sublevel in finitely many
   steps and refutes `Becoming.Viability.Kernel` via
   `OperationalSpace.Willems.small_gain_gt_one_escapes_parametric`. -/
theorem willems_small_gain_dichotomy_witness
    {x₀ : ℝ × ℝ} (hx₀ : x₀ ≠ (0, 0)) (R : ℝ)
    (hInit : smallGainStorage (gainComp (1 / 2)) (gainComp 1) (1 / 2) 1 x₀ ≤ R) :
    Becoming.Viability.Kernel
      (crossFeedbackProcess (gainComp (1 / 2)) (gainComp 1))
      (fun x => smallGainStorage (gainComp (1 / 2)) (gainComp 1) (1 / 2) 1 x ≤ R) x₀ ∧
    ((∃ k : Nat,
        Becoming.Reach (crossFeedbackProcess (gainComp 2) (gainComp 1)) x₀
          ((gainLoopRun 2 1 x₀).state (2 * k)) ∧
        R < smallGainStorage (gainComp 2) (gainComp 1) 2 1
          ((gainLoopRun 2 1 x₀).state (2 * k))) ∧
     ¬ Becoming.Viability.Kernel
        (crossFeedbackProcess (gainComp 2) (gainComp 1))
        (fun x => smallGainStorage (gainComp 2) (gainComp 1) 2 1 x ≤ R) x₀) := by
  have hStable :
      Becoming.Viability.Kernel
        (crossFeedbackProcess (gainComp (1 / 2)) (gainComp 1))
        (fun x => smallGainStorage (gainComp (1 / 2)) (gainComp 1) (1 / 2) 1 x ≤ R) x₀ :=
    quadratic_small_gain_certifies_kernel
      (gainComp (1 / 2)) (gainComp 1) (1 / 2) 1 R
      (by norm_num) (by norm_num) (by norm_num)
      (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ h => h) hInit
  have hEscape :=
    small_gain_gt_one_escapes_parametric
      (γ₁ := 2) (γ₂ := 1)
      (by norm_num) (by norm_num) (by norm_num)
      hx₀
      zero_lt_one (smallGainWeight₂_pos 2 1) R
  exact ⟨hStable, by simpa [smallGainStorage] using hEscape⟩

/-! ## 4. Four Surgical Single-Wall Breach Witnesses over `ℝ` -/

/-- Three-wall strict fitness helper: each of the three remaining walls individually, and all three
jointly, lie strictly below `cap = reserve - floor`. -/
def wallsFitWithin (w₁ w₂ w₃ cap : ℝ) : Prop :=
  w₁ < cap ∧ w₂ < cap ∧ w₃ < cap ∧ w₁ + w₂ + w₃ < cap

/-- Concrete envelope failing solely on the coarse-quotient wall (`9 > 8 = 10 - 2`). -/
def coarseOnlyEnv : ContinuousFourWallEnvelope where
  floor := 2
  reserve := 10
  coarseDraw := 9
  ifaceDraw := 1
  lagDuration := 1
  lagRate := 1
  pooledDeficit := 1
  floor_nonneg := by norm_num
  reserve_nonneg := by norm_num
  coarseDraw_nonneg := by norm_num
  ifaceDraw_nonneg := by norm_num
  lagDuration_nonneg := by norm_num
  lagRate_nonneg := by norm_num
  pooledDeficit_nonneg := by norm_num

/-- Concrete envelope failing solely on the fine-interface wall (`9 > 8 = 10 - 2`). -/
def ifaceOnlyEnv : ContinuousFourWallEnvelope where
  floor := 2
  reserve := 10
  coarseDraw := 1
  ifaceDraw := 9
  lagDuration := 1
  lagRate := 1
  pooledDeficit := 1
  floor_nonneg := by norm_num
  reserve_nonneg := by norm_num
  coarseDraw_nonneg := by norm_num
  ifaceDraw_nonneg := by norm_num
  lagDuration_nonneg := by norm_num
  lagRate_nonneg := by norm_num
  pooledDeficit_nonneg := by norm_num

/-- Concrete envelope failing solely on the turnaround-lag wall (`3 * 3 = 9 > 8 = 10 - 2`). -/
def lagOnlyEnv : ContinuousFourWallEnvelope where
  floor := 2
  reserve := 10
  coarseDraw := 1
  ifaceDraw := 1
  lagDuration := 3
  lagRate := 3
  pooledDeficit := 1
  floor_nonneg := by norm_num
  reserve_nonneg := by norm_num
  coarseDraw_nonneg := by norm_num
  ifaceDraw_nonneg := by norm_num
  lagDuration_nonneg := by norm_num
  lagRate_nonneg := by norm_num
  pooledDeficit_nonneg := by norm_num

/-- Concrete envelope failing solely on the pooled-deficit wall (`9 > 8 = 10 - 2`). -/
def pooledOnlyEnv : ContinuousFourWallEnvelope where
  floor := 2
  reserve := 10
  coarseDraw := 1
  ifaceDraw := 1
  lagDuration := 1
  lagRate := 1
  pooledDeficit := 9
  floor_nonneg := by norm_num
  reserve_nonneg := by norm_num
  coarseDraw_nonneg := by norm_num
  ifaceDraw_nonneg := by norm_num
  lagDuration_nonneg := by norm_num
  lagRate_nonneg := by norm_num
  pooledDeficit_nonneg := by norm_num

/-- **Surgical Breach Witness 1 (`real_breach_coarse_only`):**
interface, lag, and pooled walls fit strictly individually and jointly below `reserve - floor`,
while `coarseDraw` alone exceeds `reserve - floor` and breaks `withinEnvelope`. -/
theorem real_breach_coarse_only :
    ∃ E : ContinuousFourWallEnvelope,
      wallsFitWithin E.ifaceDraw E.lagDraw E.pooledDeficit E.headroom ∧
      E.headroom < E.coarseDraw ∧
      ¬ E.withinEnvelope := by
  refine ⟨coarseOnlyEnv, ?_, ?_, ?_⟩
  · dsimp [wallsFitWithin, coarseOnlyEnv,
      ContinuousFourWallEnvelope.lagDraw, ContinuousFourWallEnvelope.headroom]
    norm_num
  · dsimp [coarseOnlyEnv, ContinuousFourWallEnvelope.headroom]
    norm_num
  · dsimp [ContinuousFourWallEnvelope.withinEnvelope, coarseOnlyEnv]
    norm_num

/-- **Surgical Breach Witness 2 (`real_breach_interface_only`):**
coarse, lag, and pooled walls fit strictly individually and jointly below `reserve - floor`,
while `ifaceDraw` alone exceeds `reserve - floor` and breaks `withinEnvelope`. -/
theorem real_breach_interface_only :
    ∃ E : ContinuousFourWallEnvelope,
      wallsFitWithin E.coarseDraw E.lagDraw E.pooledDeficit E.headroom ∧
      E.headroom < E.ifaceDraw ∧
      ¬ E.withinEnvelope := by
  refine ⟨ifaceOnlyEnv, ?_, ?_, ?_⟩
  · dsimp [wallsFitWithin, ifaceOnlyEnv,
      ContinuousFourWallEnvelope.lagDraw, ContinuousFourWallEnvelope.headroom]
    norm_num
  · dsimp [ifaceOnlyEnv, ContinuousFourWallEnvelope.headroom]
    norm_num
  · dsimp [ContinuousFourWallEnvelope.withinEnvelope, ifaceOnlyEnv]
    norm_num

/-- **Surgical Breach Witness 3 (`real_breach_lag_only`):**
coarse, interface, and pooled walls fit strictly individually and jointly below `reserve - floor`,
while `lagDraw = lagDuration * lagRate` alone exceeds `reserve - floor` and breaks `withinEnvelope`. -/
theorem real_breach_lag_only :
    ∃ E : ContinuousFourWallEnvelope,
      wallsFitWithin E.coarseDraw E.ifaceDraw E.pooledDeficit E.headroom ∧
      E.headroom < E.lagDraw ∧
      ¬ E.withinEnvelope := by
  refine ⟨lagOnlyEnv, ?_, ?_, ?_⟩
  · dsimp [wallsFitWithin, lagOnlyEnv, ContinuousFourWallEnvelope.headroom]
    norm_num
  · dsimp [lagOnlyEnv, ContinuousFourWallEnvelope.lagDraw, ContinuousFourWallEnvelope.headroom]
    norm_num
  · dsimp [ContinuousFourWallEnvelope.withinEnvelope, lagOnlyEnv]
    norm_num

/-- **Surgical Breach Witness 4 (`real_breach_pooled_only`):**
coarse, interface, and lag walls fit strictly individually and jointly below `reserve - floor`,
while `pooledDeficit` alone exceeds `reserve - floor` and breaks `withinEnvelope`. -/
theorem real_breach_pooled_only :
    ∃ E : ContinuousFourWallEnvelope,
      wallsFitWithin E.coarseDraw E.ifaceDraw E.lagDraw E.headroom ∧
      E.headroom < E.pooledDeficit ∧
      ¬ E.withinEnvelope := by
  refine ⟨pooledOnlyEnv, ?_, ?_, ?_⟩
  · dsimp [wallsFitWithin, pooledOnlyEnv,
      ContinuousFourWallEnvelope.lagDraw, ContinuousFourWallEnvelope.headroom]
    norm_num
  · dsimp [pooledOnlyEnv, ContinuousFourWallEnvelope.headroom]
    norm_num
  · dsimp [ContinuousFourWallEnvelope.withinEnvelope, pooledOnlyEnv]
    norm_num

end BipolarOpenTowerContinuous.FourWall
