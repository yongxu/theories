import Becoming.Prelude
import Becoming.CoreHelpers
import Becoming.Kernel.Modal
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence
import InstitutionalDynamics.GenerationalRateRace

/-!
# Power Splitting, Asymmetric Adjudication, and Coordination (`InstitutionalDynamics.PowerSplittingConsensus`)

Row `FM3` Wave 2 (`0`-axiom `[]`, `Init`-only L1, zero `Mathlib`, zero `Classical.*`), formalizing
irreducible dynamical core `M1`:
1. One-sided adjudication blindness vs. two-sided separation (`one_sided_hearing_blind_to_dispute`,
   `two_sided_hearing_separates_disputes`: `s-abrahamic-prov-hearing`, `s-chinese-hear-both`).
2. Centralized single-bottleneck correlated collapse vs. partitioned local-authority shock isolation
   (`central_bottleneck_correlated_collapse`, `partitioned_local_cells_isolate_shock`:
   `s-chinese-gu-yanwu-local-power`, `s-philosophy-kpso-correlated-collapse`,
   `s-cybernetics-sty-split-authority-web-of-trust`, `s-ai-alignment-zhishan-leviathan-concentration`).
3. Common-knowledge coordination threshold vs. risk-dominant defection trap
   (`stag_hunt_low_trust_defects_vs_coordinated_attractor`:
   `s-ai-alignment-asc-common-knowledge-stag-hunt`, `s-economics-fork-plurality-many-societies`).
4. Non-entailment walls (`m1_prefix_never_certifies` via `FinitePrefixFirewall`,
   `m1_mechanics_never_entails_value` via `EvaluativeIndependence`).

## Limitations & Failure Walls
What is not proved: empirical correspondence to specific legal courts, federal polities, or software
collectives is outside this model; partitioned local-authority isolation fails if a correlated shock
breaches multiple cells simultaneously (examined empirically in
`experiments/wisdom-dynamics-frontier-lab/` as `WALL_M1_correlated_shock`); finite prefixes never
certify eternal coordination (`验 ⊭`); mechanics never entail normative commitments (`独 ⊭`).
-/

namespace InstitutionalDynamics

namespace PowerSplittingConsensus

open Becoming
open Becoming.CoreHelpers
open Becoming.Kernel.Modal
open Becoming.FinitePrefixFirewall
open Becoming.EvaluativeIndependence
open InstitutionalDynamics.GenerationalRateRace

/-! ## §1. Asymmetric vs. Two-Sided Adjudication -/

/-- Projection reading only party A's claim `(a, b) ↦ a` in a two-party dispute. -/
def hearOnlyPartyA (p : Nat × Nat) : Nat := p.1

/-- **One-Sided Hearing Blindness (`one_sided_hearing_blind_to_dispute`):**
Any adjudicator hearing only party A merges `(a, b₁)` and `(a, b₂)` into the same `Nat` projection,
assigns `same` outputs whenever both inputs are read accurately, and fails to discriminate whenever
true dispute values differ (`¬ same (val (a, b₁)) (val (a, b₂))`). -/
theorem one_sided_hearing_blind_to_dispute
    {W V : Type} {reads : W → V → Prop} {same : V → V → Prop}
    (hOne : ∀ w x y, reads w x → reads w y → same x y)
    {val : Nat × Nat → V} (a b₁ b₂ : Nat) :
    (∀ judge : Nat → W,
      reads (judge (hearOnlyPartyA (a, b₁))) (val (a, b₁)) →
      reads (judge (hearOnlyPartyA (a, b₂))) (val (a, b₂)) →
      same (val (a, b₁)) (val (a, b₂))) ∧
    (¬ same (val (a, b₁)) (val (a, b₂)) →
      ¬ ∃ judge : Nat → W,
        ∀ u, (u = (a, b₁) ∨ u = (a, b₂)) → reads (judge (hearOnlyPartyA u)) (val u)) := by
  have hMerge : hearOnlyPartyA (a, b₁) = hearOnlyPartyA (a, b₂) := rfl
  refine ⟨fun judge h1 h2 => merged_reads_alike hOne hMerge h1 h2, ?_⟩
  intro hApart
  exact merged_refutes_judge (D := fun u => u = (a, b₁) ∨ u = (a, b₂))
    hOne (Or.inl rfl) (Or.inr rfl) hMerge hApart

/-- **Two-Sided Separation (`two_sided_hearing_separates_disputes`):**
Hearing both sides `(a, b)` separates any two dispute states whose party-B accounts differ,
witnessed by the identity observer `(·)`. -/
theorem two_sided_hearing_separates_disputes (a b₁ b₂ : Nat) (hDiff : b₁ ≠ b₂) :
    (a, b₁) ≠ (a, b₂) := fun hEq =>
  hDiff (congrArg Prod.snd hEq)

/-! ## §2. Centralized Bottleneck Collapse vs. Partitioned Local Autonomy -/

/-- **Centralized Bottleneck Correlated Collapse (`central_bottleneck_correlated_collapse`):**
When `cellCount` dependent subsystems share one centralized reserve under total inflow
`totalInflow < cellCount * perCellDrain`, every dependent cell's shared service pool reaches
`≤ floor` simultaneously by `ceilSteps (r0 - floor) (cellCount * perCellDrain - totalInflow)`,
and cannot sustain eternal strict survival above `floor` when `floor < r0`. -/
theorem central_bottleneck_correlated_collapse
    (totalInflow cellCount perCellDrain r0 floor : Nat)
    (hOverload : totalInflow < cellCount * perCellDrain) (hFloor : floor < r0) :
    let gap := cellCount * perCellDrain - totalInflow
    let tStop := ceilSteps (r0 - floor) gap
    rateOrbit totalInflow (cellCount * perCellDrain) r0 tStop ≤ floor ∧
    ¬ ∀ t : Nat, floor < rateOrbit totalInflow (cellCount * perCellDrain) r0 t :=
  ⟨(rate_race_exhaustion_bound totalInflow (cellCount * perCellDrain) r0 floor hOverload).1,
   (rate_race_overshoot_wall totalInflow (cellCount * perCellDrain) r0 floor hOverload).2 hFloor⟩

/-- **Partitioned Local-Cell Shock Isolation (`partitioned_local_cells_isolate_shock`):**
When governance/capacity is partitioned into independent cell A and cell B:
if an exogenous shock pushes cell A into net drain (`inA < drainA`), cell A depletes to `≤ floorA`
by `ceilSteps (rA - floorA) (drainA - inA)`, yet cell B with local sufficiency (`drainB ≤ inB` and
`floorB ≤ rB`) remains `Modal.Closed` and `Modal.Gfp`-viable for all `t`. -/
theorem partitioned_local_cells_isolate_shock
    (inA drainA rA floorA inB drainB rB floorB : Nat)
    (hShockA : inA < drainA) (hSafeB : drainB ≤ inB) (hInitB : floorB ≤ rB) :
    rateOrbit inA drainA rA (ceilSteps (rA - floorA) (drainA - inA)) ≤ floorA ∧
    (Closed (rateStepRel inB drainB) (fun r => floorB ≤ r) ∧
      Gfp (guardBoxOp (rateStepRel inB drainB) (fun r => floorB ≤ r)) rB ∧
      ∀ t : Nat, floorB ≤ rateOrbit inB drainB rB t) := by
  refine ⟨(rate_race_exhaustion_bound inA drainA rA floorA hShockA).1, ?_⟩
  have hInv := (rate_race_stability_invariant inB drainB floorB).1 hSafeB
  have hSurv := hInv.2 rB hInitB
  exact ⟨hInv.1, hSurv.1, hSurv.2⟩

/-! ## §3. Common-Knowledge Coordination Threshold -/

/-- Coupled two-agent coordination trust step: mutual coordination grows by `coopGain` iff both
agents meet threshold `τ`; otherwise risk-dominant defection erodes trust by `defectDrain`. -/
def coordStep (τ coopGain defectDrain : Nat) (s : Nat × Nat) : Nat × Nat :=
  if τ ≤ s.1 ∧ τ ≤ s.2 then (s.1 + coopGain, s.2 + coopGain)
  else (s.1 - defectDrain, s.2 - defectDrain)

/-- Deterministic orbit of two-agent coordination trust under `coordStep`. -/
def coordOrbit (τ coopGain defectDrain : Nat) (s : Nat × Nat) : Nat → Nat × Nat
  | 0 => s
  | t + 1 => coordStep τ coopGain defectDrain (coordOrbit τ coopGain defectDrain s t)

/-- Inductive relation induced by `coordStep`. -/
def coordStepRel (τ coopGain defectDrain : Nat) (s s' : Nat × Nat) : Prop :=
  s' = coordStep τ coopGain defectDrain s

/-- **Stag-Hunt Threshold Separation (`stag_hunt_low_trust_defects_vs_coordinated_attractor`):**
(1) Above threshold (`τ ≤ s.1 ∧ τ ≤ s.2`), the coordinated basin `{s | τ ≤ s.1 ∧ τ ≤ s.2}` is
    `Modal.Closed` and stays coordinated for all `t`.
(2) Below threshold (`s.1 < τ`), defection keeps `s.1 < τ` for all `t` (`Modal.Closed`), and under
    positive defection loss (`0 < defectDrain`) drives first-agent trust to `0` by
    `ceilSteps s.1 defectDrain`. -/
theorem stag_hunt_low_trust_defects_vs_coordinated_attractor
    (τ coopGain defectDrain : Nat) :
    Closed (coordStepRel τ coopGain defectDrain) (fun s => τ ≤ s.1 ∧ τ ≤ s.2) ∧
    (∀ s : Nat × Nat, τ ≤ s.1 ∧ τ ≤ s.2 →
      ∀ t : Nat, τ ≤ (coordOrbit τ coopGain defectDrain s t).1 ∧
        τ ≤ (coordOrbit τ coopGain defectDrain s t).2) ∧
    (∀ s : Nat × Nat, s.1 < τ →
      (∀ t : Nat, (coordOrbit τ coopGain defectDrain s t).1 < τ) ∧
      (0 < defectDrain →
        (coordOrbit τ coopGain defectDrain s (ceilSteps s.1 defectDrain)).1 = 0)) := by
  have hClosedCoop : Closed (coordStepRel τ coopGain defectDrain) (fun s => τ ≤ s.1 ∧ τ ≤ s.2) := by
    intro s ⟨h1, h2⟩ s' hEq
    have hStep : coordStep τ coopGain defectDrain s = (s.1 + coopGain, s.2 + coopGain) :=
      if_pos ⟨h1, h2⟩
    rw [hEq, hStep]
    exact ⟨Nat.le_trans h1 (Nat.le_add_right s.1 coopGain),
      Nat.le_trans h2 (Nat.le_add_right s.2 coopGain)⟩
  have hOrbitCoop : ∀ s : Nat × Nat, τ ≤ s.1 ∧ τ ≤ s.2 →
      ∀ t : Nat, τ ≤ (coordOrbit τ coopGain defectDrain s t).1 ∧
        τ ≤ (coordOrbit τ coopGain defectDrain s t).2 := by
    intro s hs t
    induction t with
    | zero => exact hs
    | succ k ih => exact hClosedCoop _ ih _ rfl
  have hBelow : ∀ s : Nat × Nat, s.1 < τ →
      (∀ t : Nat, (coordOrbit τ coopGain defectDrain s t).1 < τ) ∧
      (0 < defectDrain →
        (coordOrbit τ coopGain defectDrain s (ceilSteps s.1 defectDrain)).1 = 0) := by
    intro s hs1
    have hStepBelow : ∀ u : Nat × Nat, u.1 < τ →
        coordStep τ coopGain defectDrain u = (u.1 - defectDrain, u.2 - defectDrain) := by
      intro u hu
      exact if_neg (fun hBoth => Nat.not_le_of_lt hu hBoth.1)
    have hOrbitEq : ∀ t : Nat, (coordOrbit τ coopGain defectDrain s t).1 =
        rateOrbit 0 defectDrain s.1 t := by
      intro t
      induction t with
      | zero => rfl
      | succ k ih =>
        have hkLt : (coordOrbit τ coopGain defectDrain s k).1 < τ := by
          have hSubLe : rateOrbit 0 defectDrain s.1 k ≤ s.1 := by
            rw [rateOrbit_eq_sub (Nat.zero_le defectDrain) k]
            exact Nat.sub_le s.1 _
          exact Nat.lt_of_le_of_lt (ih ▸ hSubLe) hs1
        show (coordStep τ coopGain defectDrain (coordOrbit τ coopGain defectDrain s k)).1 =
          rateStep 0 defectDrain (rateOrbit 0 defectDrain s.1 k)
        rw [hStepBelow _ hkLt, ih]
        show rateOrbit 0 defectDrain s.1 k - defectDrain =
          rateOrbit 0 defectDrain s.1 k + 0 - defectDrain
        rfl
    have hLtAll : ∀ t : Nat, (coordOrbit τ coopGain defectDrain s t).1 < τ := by
      intro t
      rw [hOrbitEq t, rateOrbit_eq_sub (Nat.zero_le defectDrain) t]
      exact Nat.lt_of_le_of_lt (Nat.sub_le s.1 _) hs1
    refine ⟨hLtAll, fun hPos => ?_⟩
    have hExh := (rate_race_exhaustion_bound 0 defectDrain s.1 0 hPos).1
    have hSub0 : s.1 - 0 = s.1 := rfl
    rw [hOrbitEq]
    exact Nat.eq_zero_of_le_zero (hSub0 ▸ hExh)
  exact ⟨hClosedCoop, hOrbitCoop, hBelow⟩

/-! ## §4. Non-Entailment Boundaries: `验 ⊭` and `独 ⊭` -/

/-- **Non-Entailment 1 (`验 ⊭`, `m1_prefix_never_certifies`):**
For any finite observation horizon `T`, an initially balanced central pool (`drainEarly ≤ inflow`)
matches an overload trajectory switching at `T` (`inflow < drainLate`) word-for-word over `T` steps;
every sound finite-prefix monitor returns `false` on the collapsing trajectory. -/
theorem m1_prefix_never_certifies
    (inflow drainEarly drainLate T r0 floor : Nat)
    (hEarly : drainEarly ≤ inflow) (hLate : inflow < drainLate) (hFloor : floor < r0)
    (refutes : List Nat → Bool)
    (hSound : ∀ tr : Nat → Nat, (∀ t, floor < tr t) → refutes (ratePrefix T tr) = false) :
    refutes (ratePrefix T (khaldunTrace inflow drainEarly drainLate T r0)) = false ∧
    ¬ (∀ t, floor < khaldunTrace inflow drainEarly drainLate T r0 t) :=
  generational_finite_prefix_never_certifies inflow drainEarly drainLate T r0 floor
    hEarly hLate hFloor refutes hSound

/-- Mechanical configuration for `M1MechanicsLaw` (`独 ⊭`). -/
structure PowerCfg where
  inflow : Nat
  cellCount : Nat
  perCellDrain : Nat
  r0 : Nat
  floor : Nat

/-- Evaluative governance preference for power allocation (`独 ⊭`). -/
structure PowerValue where
  preferCentralization : Bool
  preferAutonomy : Bool

/-- Structural bottleneck law (independent of `PowerValue`). -/
def M1MechanicsLaw (cfg : PowerCfg) (_ : PowerValue) : Prop :=
  cfg.inflow < cfg.cellCount * cfg.perCellDrain ∧
  cfg.floor < cfg.r0 ∧
  rateOrbit cfg.inflow (cfg.cellCount * cfg.perCellDrain) cfg.r0
    (ceilSteps (cfg.r0 - cfg.floor) (cfg.cellCount * cfg.perCellDrain - cfg.inflow)) ≤ cfg.floor

/-- Normative governance target requiring centralization. -/
def M1NormativeTarget (_ : PowerCfg) (v : PowerValue) : Prop :=
  v.preferCentralization = true ∧ v.preferAutonomy = false

def m1WitnessCfg : PowerCfg :=
  { inflow := 3, cellCount := 2, perCellDrain := 3, r0 := 10, floor := 1 }

theorem m1WitnessCfg_satisfies (v : PowerValue) : M1MechanicsLaw m1WitnessCfg v := by
  have hOver : m1WitnessCfg.inflow < m1WitnessCfg.cellCount * m1WitnessCfg.perCellDrain :=
    Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 2))))
  have hFloor : m1WitnessCfg.floor < m1WitnessCfg.r0 :=
    Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 8))
  exact ⟨hOver, hFloor,
    (rate_race_exhaustion_bound m1WitnessCfg.inflow
      (m1WitnessCfg.cellCount * m1WitnessCfg.perCellDrain)
      m1WitnessCfg.r0 m1WitnessCfg.floor hOver).1⟩

/-- **Non-Entailment 2 (`独 ⊭`, `m1_mechanics_never_entails_value`):**
`M1MechanicsLaw` is `EvaluativeIndependence.Independent` of `PowerValue`, constructively
satisfiable, and therefore never entails `M1NormativeTarget`. -/
theorem m1_mechanics_never_entails_value :
    EvaluativeIndependence.Independent M1MechanicsLaw ∧
    ¬ (∀ cfg v, M1MechanicsLaw cfg v → M1NormativeTarget cfg v) := by
  have hInd : EvaluativeIndependence.Independent M1MechanicsLaw := fun _ _ _ h => h
  have hSat : M1MechanicsLaw m1WitnessCfg ⟨false, true⟩ := m1WitnessCfg_satisfies ⟨false, true⟩
  have hNot : ¬ (∀ cfg v, M1MechanicsLaw cfg v → M1NormativeTarget cfg v) :=
    EvaluativeIndependence.Independent.cannot_entail_dep hInd
      (Target := M1NormativeTarget) hSat (v₀ := ⟨false, true⟩)
      (fun h => Bool.noConfusion h.1)
  exact ⟨hInd, hNot⟩

end PowerSplittingConsensus

end InstitutionalDynamics
