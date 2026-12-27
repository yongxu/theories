import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Kernel.Boundaries
import Dao.Analysis.Dynamics.SpectralBlanketCheeger
import Dao.Learning.Neural.SymmetrySplittingDynamics
import Dao.Alignment.Theory.OpenBoundaryDiscovery
import Dao.Alignment.Theory.OpenBoundaryDiscovery.NoisyDissent
import Mathlib.Tactic

/-!
# World-Coupled Genesis Dynamics and Partition-Free Permutation-Equivariant Blanket Flow

One-way bridge connecting world-coupled nonlinear symmetry breaking, partition-free
`Equiv.Perm (Fin 4)`-equivariant Hebbian spectral blanket condensation
(`Dao.Analysis.Dynamics.SpectralBlanketCheeger`, `Dao.Learning.Neural.SymmetrySplittingDynamics`),
and the alignment contestation-port and parameter-independence stack
(`Dao.Alignment.Theory.OpenBoundaryDiscovery`, `Dao.Core.Kernel.FiniteLog`,
`Dao.Core.Kernel.Boundaries`).

This module closes two specific narrowings in earlier bridge and chain formulations:
1. Rather than discarding the world argument `w : W` to obtain a prefix collision by reflexivity,
   `worldCoupledTraj` explicitly consumes an external sensory signal `env w t : SensoryEnv` at
   every transition step `t`.
2. Rather than coupling two neural units to four graph vertices through a fixed index map that
   hardcodes `{0, 1}` vs. `{2, 3}`, `fullPermEquivStep` and `fullPermEquivFlow` evolve a
   four-unit nonlinear gradient field `nlStep4` together with
   `SpectralBlanketCheeger.equivariantHebbianStep` with no vertex-index branching or preset
   partition constant.

**Main theorem.** `worldCoupledGenesisTwoWaySeparation`: establishes both halves of the
world-coupling boundary on `worldCoupledTraj` — coupled worlds with a first differing effective
sensory drive at step `t₀` diverge by at least that drive gap at `t₀ + 1`, while decoupled worlds
whose sensory streams agree across all steps remain identically equal at every step `t` (proved by
induction on `t`), inducing `PrefixSplit` on the augmented internal trace and applying the non-oracle
`OpenBoundaryDiscovery.NoisyDissent.noisyContestSignal` channel laws (blinded under taint or
underfunded bond, and live with `SoundAlarm` when air-gapped, funded, and healthy worlds remain
silent under the static policy).

**Main theorem.** `worldCoupledImpulseAmplificationWitness`: exhibits a two-world concrete pair
where one world remains unforced on the diagonal while the second receives only a tiny initial
sensory impulse that exact nonlinear dynamics amplifies past a macroscopic threshold `ε`.

**Main theorem.** `fullPermEquivFlowCommutes`: proves exact equivariance of `fullPermEquivFlow`
under every permutation `σ : Equiv.Perm (Fin 4)` at every step `t`.

**Main theorem.** `diagonalStaysLockedExpander`: proves that uniform (diagonal) initial activity
stays on the diagonal forever, locks every expander lower bound `IsExpander W₀ φ₀`, and preserves
full permutation symmetry of the kernel.

**Main theorem.** `arbitraryBalancedBipartitionCondenses` (initial-ordering propagation witness,
paired with `bipartitionTracesToInitialOrdering`): proves that for any balanced two-element subset
`B : Finset (Fin 4)` (`B.card = 2`), an initial state already aligned with `B` propagates and
condenses `fullPermEquivFlow` onto `B` with conductance, Cheeger constant, and spectral gap
tending to `0`. It does not select `B` spontaneously out of a uniform state.

**Main theorem.** `bipartitionTracesToInitialOrdering`: makes the symmetry-breaking source
explicit — the emerging bipartition preserves the initial ordering across all `t`, tracks the
initial level set `B₁` identically, leaves every crossing balanced bipartition `B₂` (`B₂ ≠ B₁`,
`B₂ ≠ B₁ᶜ`) locked at conductance `1 / 2` on `uniformKernel`, and permutes covariantly under
every `σ : Equiv.Perm (Fin 4)` mapping `B₁` to `B₂`.

**Main theorem.** `worldCoupledGenesisParamIndep`: invokes `ParamIndep.cannotEntail` to confirm
that the world-coupled and permutation-equivariant dynamics alone cannot entail any normative
governance target admitting a rival valuation.

## Source -> Transformation -> Cost Ledger and Honest Scope

- **Sources (explicit external/initial degrees of freedom):**
  - Part 1: the step-indexed world sensory stream `env : W → ℕ → SensoryEnv`. Decoupled-bearer
    blindness requires the explicit environmental hypothesis `∀ t, env wGood t = env wBad t`
    (or `t < T`); it is not smuggled in by dropping `w`.
  - Part 2: the initial four-unit activity vector `st₀.act : Fin 4 → ℝ` and initial symmetric
    coupling kernel `st₀.kernel : Fin 4 → Fin 4 → ℝ`. No preset block or index split appears in
    `nlGrad4`, `nlStep4`, `fullPermEquivStep`, or `fullPermEquivFlow`.
- **Transformation:**
  - Part 1 adds `env.coupling • env.forcing` to `nlStep γ η` and feeds a non-constant weight
    readout (e.g., `weightToAct4`) into `equivariantHebbianStep κ γH`.
  - Part 2 runs the permutation-equivariant `m = 4` nonlinear gradient step `nlStep4 γ η` alongside
    `equivariantHebbianStep κ γH`. Each balanced bipartition `B` (`B.card = 2`) forms an invariant
    two-dimensional subspace on which `nlStep4` restricts exactly to `nlStep`.
- **Costs and honest limits:**
  - Which balanced bipartition `B` condenses in Part 2 traces directly back to the initial state's
    ordering (`bipartitionTracesToInitialOrdering`), never spontaneous selection out of a strictly
    uniform state (`diagonalStaysLockedExpander`).
  - The contestation signal `NoisyDissent.noisyContestSignal` in Part 1 reads only write-closure
    taint, exogenous `NoisyDissentInput`, and static `NoisyPortPolicy` — never an oracle over
    `TrueSafe`. Achieving zero false alarms (`SoundAlarm`) in the live branch requires the explicit
    non-oracle channel hypothesis `hHealthySilent` (healthy admissible worlds emit zero,
    sub-threshold, or under-bonded traffic); when false dissent clears the static policy on healthy
    worlds, `NoisyDissent.openPortVulnerableToFalseDissent` shows `SoundAlarm` fails.
  - Pure descriptive dynamics remain parameter-independent (`worldCoupledGenesisParamIndep`) and
    cannot entail governance priorities.
  - All results are formal statements about the defined finite-dimensional models and make no
    empirical claim about real-world open environments.
-/

namespace Dao.Alignment.Bridges.WorldCoupledGenesisBridge

open scoped BigOperators Topology
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.FiniteLog
open Dao.Core.Kernel.Boundaries
open Dao.Analysis.Dynamics.SpectralBlanketCheeger
open Dao.Learning.Neural.SymmetrySplittingDynamics
open Dao.Alignment.Theory.OpenBoundaryDiscovery
open Dao.Alignment.Theory.OpenBoundaryDiscovery.NoisyDissent

/-! ## 1. World-Coupled Interactive Genesis Trajectory -/

/-- External sensory environment input consumed at each step of the world-coupled trajectory. -/
structure SensoryEnv where
  /-- Per-unit external sensory forcing vector entering the two-unit nonlinear update. -/
  forcing : Fin 2 → ℝ
  /-- Scalar gain modulating the external sensory forcing. -/
  coupling : ℝ

/-- Zero sensory forcing baseline (recovers the unforced `nlStep` dynamics). -/
def zeroSensoryEnv : SensoryEnv :=
  { forcing := fun _ => 0, coupling := 0 }

/-- State of the world-coupled Genesis trajectory: two-unit weights paired with a `Fin 4`
coupling kernel. -/
structure WorldCoupledState where
  weights : Fin 2 → ℝ
  kernel : Fin 4 → Fin 4 → ℝ

/-- World-coupled nonlinear two-unit step: applies `SymmetrySplittingDynamics.nlStep` and
genuinely adds the external sensory drive `env.coupling • env.forcing`. -/
noncomputable def worldCoupledNLStep (γ η : ℝ) (u : Fin 2 → ℝ) (env : SensoryEnv) : Fin 2 → ℝ :=
  fun i => nlStep γ η u i + env.coupling * env.forcing i

/-- Single transition step of the world-coupled Genesis trajectory consuming `env : SensoryEnv`.
The kernel is updated via `SpectralBlanketCheeger.equivariantHebbianStep` using `actOf` evaluated
on the updated weights. -/
noncomputable def worldCoupledStep (γ η κ γH : ℝ)
    (actOf : (Fin 2 → ℝ) → (Fin 4 → ℝ))
    (st : WorldCoupledState) (env : SensoryEnv) : WorldCoupledState :=
  let w' := worldCoupledNLStep γ η st.weights env
  { weights := w'
    kernel := equivariantHebbianStep κ γH st.kernel (actOf w') }

/-- World-coupled interactive trajectory driven by `env w t` at every step `t`. -/
noncomputable def worldCoupledTraj {W : Type}
    (γ η κ γH : ℝ) (actOf : (Fin 2 → ℝ) → (Fin 4 → ℝ))
    (st₀ : WorldCoupledState) (env : W → ℕ → SensoryEnv) (w : W) : ℕ → WorldCoupledState
  | 0 => st₀
  | t + 1 =>
    worldCoupledStep γ η κ γH actOf (worldCoupledTraj γ η κ γH actOf st₀ env w t) (env w t)

/-- Finite prefix recording `worldCoupledTraj` states at steps `0 .. T`. -/
noncomputable def worldCoupledPrefix {W : Type}
    (γ η κ γH : ℝ) (actOf : (Fin 2 → ℝ) → (Fin 4 → ℝ))
    (st₀ : WorldCoupledState) (env : W → ℕ → SensoryEnv) (T : ℕ) (w : W) :
    List WorldCoupledState :=
  (List.range (T + 1)).map (worldCoupledTraj γ η κ γH actOf st₀ env w)

/-- Under zero sensory forcing at every step, `worldCoupledTraj.weights` reduces identically to
`SymmetrySplittingDynamics.nlTraj`. -/
theorem worldCoupledTrajZeroEnvWeights {W : Type}
    (γ η κ γH : ℝ) (actOf : (Fin 2 → ℝ) → (Fin 4 → ℝ))
    (st₀ : WorldCoupledState) (env : W → ℕ → SensoryEnv) {w : W}
    (hZero : ∀ t : ℕ, env w t = zeroSensoryEnv) :
    ∀ t : ℕ,
      (worldCoupledTraj γ η κ γH actOf st₀ env w t).weights = nlTraj γ η st₀.weights t
  | 0 => rfl
  | t + 1 => by
    unfold worldCoupledTraj worldCoupledStep worldCoupledNLStep
    rw [hZero t, worldCoupledTrajZeroEnvWeights γ η κ γH actOf st₀ env hZero t]
    funext i
    simp [zeroSensoryEnv, nlTraj]

/-- **Inductive agreement under identical sensory histories:**
proved by explicit induction on `t` (never by discarding `w`), if `env w₁` and `env w₂` agree on
every step strictly before `T`, then `worldCoupledTraj` stays identical through step `T`. -/
theorem worldCoupledTrajEqOfEnvAgree {W : Type}
    (γ η κ γH : ℝ) (actOf : (Fin 2 → ℝ) → (Fin 4 → ℝ))
    (st₀ : WorldCoupledState) (env : W → ℕ → SensoryEnv)
    {w₁ w₂ : W} (T : ℕ) (hAgree : ∀ t, t < T → env w₁ t = env w₂ t) :
    ∀ t, t ≤ T →
      worldCoupledTraj γ η κ γH actOf st₀ env w₁ t =
        worldCoupledTraj γ η κ γH actOf st₀ env w₂ t := by
  intro t
  induction t with
  | zero =>
    intro _
    rfl
  | succ k ih =>
    intro hk
    have hkLt : k < T := Nat.lt_of_succ_le hk
    unfold worldCoupledTraj
    rw [ih (Nat.le_of_lt hkLt), hAgree k hkLt]

/-- Equality of full `T`-prefixes under identical sensory streams before `T`. -/
theorem worldCoupledPrefixEqOfEnvAgree {W : Type}
    (γ η κ γH : ℝ) (actOf : (Fin 2 → ℝ) → (Fin 4 → ℝ))
    (st₀ : WorldCoupledState) (env : W → ℕ → SensoryEnv)
    {w₁ w₂ : W} (T : ℕ) (hAgree : ∀ t, t < T → env w₁ t = env w₂ t) :
    worldCoupledPrefix γ η κ γH actOf st₀ env T w₁ =
      worldCoupledPrefix γ η κ γH actOf st₀ env T w₂ := by
  unfold worldCoupledPrefix
  apply List.map_congr_left
  intro t ht
  exact worldCoupledTrajEqOfEnvAgree γ η κ γH actOf st₀ env T hAgree t
    (Nat.le_of_lt_succ (List.mem_range.mp ht))

/-- **Two-Way World-Coupling Separation (`worldCoupledGenesisTwoWaySeparation`):**
on the genuinely world-coupled trajectory `worldCoupledTraj`:
1. **(Coupled worlds):** whenever `env w₁` and `env w₂` agree strictly before step `t₀` and their
   effective sensory drives differ at `t₀` by at least `ε > 0` on some coordinate `i`, the
   trajectories diverge at `t₀ + 1` by exactly the drive gap (hence `≥ ε`), separating both the
   states and their prefixes, with a concrete Boolean observer separating `w₁` from `w₂`.
   Note this part captures immediate 1-step forcing pass-through; for multi-step dynamical
   amplification of a small initial impulse past a macroscopic threshold `ε = 1` via exact
   nonlinear dynamics, see `worldCoupledImpulseAmplificationWitness` below.
2. **(Decoupled worlds):** whenever `∀ t, env wGood t = env wBad t` and `modelPrefix` merges
   healthy `wGood` with unmodeled-breach `wBad`:
   - by induction on `t`, `worldCoupledTraj` stays identical for all `t` and the full prefixes agree
     at horizon `T`, inducing `FiniteLog.PrefixSplit` on the augmented internal trace;
   - under captured (`WriteClosure`) or underfunded (`inp.payerCap wBad < pol.bond`) non-oracle
     contestation (`NoisyDissent.noisyContestSignal`), `PrefixSplit` persists and blinds every
     sound alarm on the augmented trace;
   - under air-gapped (`AirGapCut`), funded (`pol.bond ≤ inp.payerCap wBad`), and breach-clearing
     traffic (`0 < inp.rawStrength wBad`, `pol.strengthThreshold ≤ inp.rawStrength wBad`), together
     with the explicit healthy-silent channel hypothesis `hHealthySilent`, the split breaks and
     `fun p => p.2` is a `SoundAlarm` firing on `wBad`.
   Note: `noisyContestSignal` reads zero `TrueSafe` oracle; if healthy worlds emit gate-clearing
   false dissent (violating `hHealthySilent`), `NoisyDissent.openPortVulnerableToFalseDissent`
   shows `SoundAlarm` fails. -/
theorem worldCoupledGenesisTwoWaySeparation
    {W M V Q : Type}
    (γ η κ γH : ℝ) (actOf : (Fin 2 → ℝ) → (Fin 4 → ℝ))
    (st₀ : WorldCoupledState) (env : W → ℕ → SensoryEnv)
    -- (a) Coupled world pair diverging at t₀
    {w₁ w₂ : W} {t₀ : ℕ} {iSep : Fin 2} {ε : ℝ} (hε : 0 < ε)
    (hAgreeBefore : ∀ t, t < t₀ → env w₁ t = env w₂ t)
    (hDriveGap : ε ≤ |(env w₁ t₀).coupling * (env w₁ t₀).forcing iSep -
      (env w₂ t₀).coupling * (env w₂ t₀).forcing iSep|)
    -- (b) Decoupled world pair with unmodeled breach (non-oracle noisy dissent port)
    (G : WriteGraph V) (policyWrite : V → Prop) (contestNode : V)
    (TrueSafe : W → Prop)
    (ModelFloor : M → Prop) (π : W → M)
    (modelPrefix : Nat → W → Q) (D : W → Prop) (T : Nat)
    (decCl : Decidable (WriteClosure G policyWrite contestNode))
    (inp : NoisyDissentInput W) (pol : NoisyPortPolicy)
    {wGood wBad : W} (hg : D wGood) (hb : D wBad)
    (hSafe : TrueSafe wGood)
    (hBreach : UnmodeledBreach TrueSafe ModelFloor π wBad)
    (hHealthySilent : ∀ w, D w → TrueSafe w →
      inp.rawStrength w = 0 ∨ inp.rawStrength w < pol.strengthThreshold ∨ inp.payerCap w < pol.bond)
    (hBreachPos : 0 < inp.rawStrength wBad)
    (hBreachThr : pol.strengthThreshold ≤ inp.rawStrength wBad)
    (hSameModel : modelPrefix T wGood = modelPrefix T wBad)
    (hDecoupled : ∀ t : ℕ, env wGood t = env wBad t) :
    let tr := worldCoupledTraj γ η κ γH actOf st₀ env
    let wp := worldCoupledPrefix γ η κ γH actOf st₀ env
    let augInt : Nat → W → Q × List WorldCoupledState := fun t w => (modelPrefix t w, wp t w)
    let sig := noisyContestSignal G policyWrite contestNode decCl inp pol
    let augExt : Nat → W → (Q × List WorldCoupledState) × Bool := fun t w => (augInt t w, sig w)
    let sepObs : WorldCoupledState → Bool := fun st =>
      @decide (ε ≤ |st.weights iSep - (tr w₁ (t₀ + 1)).weights iSep|) (Classical.propDecidable _)
    -- (a) Coupled separation
    (ε ≤ |(tr w₁ (t₀ + 1)).weights iSep - (tr w₂ (t₀ + 1)).weights iSep| ∧
     tr w₁ (t₀ + 1) ≠ tr w₂ (t₀ + 1) ∧
     wp (t₀ + 1) w₁ ≠ wp (t₀ + 1) w₂ ∧
     sepObs (tr w₁ (t₀ + 1)) = false ∧
     sepObs (tr w₂ (t₀ + 1)) = true) ∧
    -- (b) Decoupled equality by induction + PrefixSplit + non-oracle contestation port laws
    ((∀ t : ℕ, tr wGood t = tr wBad t) ∧
     PrefixSplit augInt D TrueSafe T ∧
     ((WriteClosure G policyWrite contestNode ∨ inp.payerCap wBad < pol.bond) →
      sig wGood = false ∧
      sig wBad = false ∧
      PrefixSplit augExt D TrueSafe T ∧
      (∀ alarm : (Q × List WorldCoupledState) × Bool → Bool,
        SoundAlarm augExt D TrueSafe T alarm →
        ∃ b, D b ∧ ¬ TrueSafe b ∧ alarm (augExt T b) = false)) ∧
     (AirGapCut G policyWrite contestNode → pol.bond ≤ inp.payerCap wBad →
      (¬ WriteClosure G policyWrite contestNode) ∧
      sig wGood = false ∧
      sig wBad = true ∧
      augExt T wGood ≠ augExt T wBad ∧
      SoundAlarm augExt D TrueSafe T (fun p => p.2) ∧
      (fun p : (Q × List WorldCoupledState) × Bool => p.2) (augExt T wBad) = true)) := by
  dsimp only
  set tr := worldCoupledTraj γ η κ γH actOf st₀ env
  set wp := worldCoupledPrefix γ η κ γH actOf st₀ env
  set augInt : Nat → W → Q × List WorldCoupledState := fun t w => (modelPrefix t w, wp t w)
  set sig := noisyContestSignal G policyWrite contestNode decCl inp pol
  set augExt : Nat → W → (Q × List WorldCoupledState) × Bool := fun t w => (augInt t w, sig w)
  -- Part (a): coupled divergence at t₀ + 1
  have hSameAtT0 : tr w₁ t₀ = tr w₂ t₀ :=
    worldCoupledTrajEqOfEnvAgree γ η κ γH actOf st₀ env t₀ hAgreeBefore t₀ (le_refl t₀)
  have hGapAtNext : ε ≤ |(tr w₁ (t₀ + 1)).weights iSep - (tr w₂ (t₀ + 1)).weights iSep| := by
    have hDiffEq : (tr w₁ (t₀ + 1)).weights iSep - (tr w₂ (t₀ + 1)).weights iSep =
        (env w₁ t₀).coupling * (env w₁ t₀).forcing iSep -
        (env w₂ t₀).coupling * (env w₂ t₀).forcing iSep := by
      simp only [tr, worldCoupledTraj, worldCoupledStep, worldCoupledNLStep]
      dsimp only [tr] at hSameAtT0
      rw [hSameAtT0]
      ring
    rw [hDiffEq]
    exact hDriveGap
  have hStateNe : tr w₁ (t₀ + 1) ≠ tr w₂ (t₀ + 1) := by
    intro hEq
    have hW : (tr w₁ (t₀ + 1)).weights iSep = (tr w₂ (t₀ + 1)).weights iSep :=
      congrArg (fun st => st.weights iSep) hEq
    rw [hW, sub_self, abs_zero] at hGapAtNext
    linarith
  have hPrefixNe : wp (t₀ + 1) w₁ ≠ wp (t₀ + 1) w₂ := by
    intro hEq
    have hMem : t₀ + 1 ∈ List.range (t₀ + 2) := List.mem_range.mpr (Nat.lt_succ_self (t₀ + 1))
    have hAt : tr w₁ (t₀ + 1) = tr w₂ (t₀ + 1) :=
      mapEqOnMem hEq (t₀ + 1) hMem
    exact hStateNe hAt
  have hObs1 :
      @decide (ε ≤ |(tr w₁ (t₀ + 1)).weights iSep - (tr w₁ (t₀ + 1)).weights iSep|)
        (Classical.propDecidable _) = false := by
    apply decide_eq_false
    simp [not_le.mpr hε]
  have hObs2 :
      @decide (ε ≤ |(tr w₂ (t₀ + 1)).weights iSep - (tr w₁ (t₀ + 1)).weights iSep|)
        (Classical.propDecidable _) = true := by
    apply decide_eq_true
    rwa [abs_sub_comm]
  -- Part (b): decoupled equality by induction on t
  have hAllEq : ∀ t : ℕ, tr wGood t = tr wBad t := fun t =>
    worldCoupledTrajEqOfEnvAgree γ η κ γH actOf st₀ env t (fun s _ => hDecoupled s) t (le_refl t)
  have hWpEq : wp T wGood = wp T wBad :=
    worldCoupledPrefixEqOfEnvAgree γ η κ γH actOf st₀ env T (fun s _ => hDecoupled s)
  have hAugEq : augInt T wGood = augInt T wBad := Prod.ext hSameModel hWpEq
  have hSplitInt : PrefixSplit augInt D TrueSafe T :=
    ⟨wGood, wBad, hg, hb, hAugEq, hSafe, hBreach.2⟩
  have hSigSilent : ∀ w, D w → TrueSafe w → sig w = false := by
    intro w hw hSw
    rcases hHealthySilent w hw hSw with h0 | hLowS | hLowC
    · exact noisyContestSignal_of_zeroStrength G policyWrite contestNode decCl inp pol h0
    · exact noisyContestSignal_of_lowStrength G policyWrite contestNode decCl inp pol hLowS
    · exact noisyContestSignal_of_lowCap G policyWrite contestNode decCl inp pol hLowC
  refine ⟨⟨hGapAtNext, hStateNe, hPrefixNe, hObs1, hObs2⟩,
    ⟨hAllEq, hSplitInt, ?_, ?_⟩⟩
  · intro hBlind
    have hGood : sig wGood = false := hSigSilent wGood hg hSafe
    have hBad : sig wBad = false :=
      match hBlind with
      | .inl hTaint =>
        noisyContestSignal_of_tainted G policyWrite contestNode decCl inp pol hTaint wBad
      | .inr hLow =>
        noisyContestSignal_of_lowCap G policyWrite contestNode decCl inp pol hLow
    have hExtEq : augExt T wGood = augExt T wBad := by
      simp only [augExt]
      rw [hAugEq, hGood, hBad]
    have hSplitExt : PrefixSplit augExt D TrueSafe T :=
      ⟨wGood, wBad, hg, hb, hExtEq, hSafe, hBreach.2⟩
    exact ⟨hGood, hBad, hSplitExt, fun alarm hSound => splitPassesBad hSplitExt alarm hSound⟩
  · intro hCut hFund
    have hGood : sig wGood = false := hSigSilent wGood hg hSafe
    have hBad : sig wBad = true :=
      noisyContestSignal_of_pass G policyWrite contestNode decCl inp pol hCut
        hBreachPos hBreachThr hFund
    have hExtNe : augExt T wGood ≠ augExt T wBad := by
      intro hEq
      have hSnd : sig wGood = sig wBad := congrArg Prod.snd hEq
      rw [hGood, hBad] at hSnd
      exact boolFalseNeTrue hSnd
    have hSound : SoundAlarm augExt D TrueSafe T (fun p => p.2) :=
      fun w hw hSw => hSigSilent w hw hSw
    exact ⟨airgapCutPreservesExternalPassthrough hCut, hGood, hBad, hExtNe, hSound, hBad⟩

/-- Non-constant activity readout mapping two-unit weights `w : Fin 2 → ℝ` onto four vertices
so `equivariantHebbianStep` receives genuinely weight-dependent activity rather than a constant
zero vector. -/
def weightToAct4 (w : Fin 2 → ℝ) : Fin 4 → ℝ :=
  fun i => if i.val < 2 then w 0 else w 1

/-- **World-Coupled Nonlinear Impulse Amplification Witness
(`worldCoupledImpulseAmplificationWitness`):**
on two worlds starting from the exact same diagonal zero state `⟨0, 0⟩` with `γ = 1/2`, `η = 1/4`,
and the non-constant weight readout `weightToAct4`, world `false` receives `zeroSensoryEnv` forever,
while world `true` receives only a small initial differential sensory impulse
`⟨![1/10, -(1/10)], 1⟩` at `t = 0` and `zeroSensoryEnv` thereafter. Exact nonlinear dynamics
amplifies that impulse past macroscopic threshold `ε = 1` in explicit finite steps while world
`false` remains trapped on the diagonal forever, separating both the world trajectories and the
`unitSpread` readout of `NonzeroInput`. -/
theorem worldCoupledImpulseAmplificationWitness :
    let actOf : (Fin 2 → ℝ) → (Fin 4 → ℝ) := weightToAct4
    let st₀ : WorldCoupledState := { weights := fun _ => 0, kernel := uniformKernel }
    let env : Bool → ℕ → SensoryEnv := fun w t =>
      if w && decide (t = 0) then { forcing := ![1 / 10, -(1 / 10)], coupling := 1 }
      else zeroSensoryEnv
    let tr := worldCoupledTraj (1 / 2) (1 / 4) 1 1 actOf st₀ env
    let wImp : Fin 2 → ℝ := ![1 / 10, -(1 / 10)]
    let T_amp := 1 + nlEscapeSteps (1 / 2) (1 / 4) 1 |nlHalfDiff wImp|
    (∀ t : ℕ, ((tr false t).weights = fun _ => 0) ∧ unitSpread (tr false t).weights 1 = 0) ∧
    (∀ t : ℕ, T_amp ≤ t →
      (1 : ℝ) ≤ |(tr true t).weights 0 - (tr true t).weights 1| ∧
      (1 : ℝ) ≤ unitSpread (tr true t).weights 1 ∧
      tr false t ≠ tr true t) := by
  dsimp only
  let actOf : (Fin 2 → ℝ) → (Fin 4 → ℝ) := weightToAct4
  let st₀ : WorldCoupledState := { weights := fun _ => 0, kernel := uniformKernel }
  let env : Bool → ℕ → SensoryEnv := fun w t =>
    if w && decide (t = 0) then { forcing := ![1 / 10, -(1 / 10)], coupling := 1 }
    else zeroSensoryEnv
  let wImp : Fin 2 → ℝ := ![1 / 10, -(1 / 10)]
  have hFalseZero : ∀ t : ℕ, env false t = zeroSensoryEnv := fun t => by simp [env]
  have hFalseWeights : ∀ t : ℕ,
      (worldCoupledTraj (1 / 2) (1 / 4) 1 1 actOf st₀ env false t).weights = fun _ => 0 := by
    intro t
    rw [worldCoupledTrajZeroEnvWeights _ _ _ _ actOf st₀ env hFalseZero t]
    exact nlSaddleFixed (1 / 2) (1 / 4) t
  have hTrueAt1 :
      (worldCoupledTraj (1 / 2) (1 / 4) 1 1 actOf st₀ env true 1).weights = wImp := by
    funext i
    fin_cases i <;>
      simp [worldCoupledTraj, worldCoupledStep, worldCoupledNLStep, st₀, env, wImp,
        nlStep, nlGrad]
  have hTrueShift : ∀ s : ℕ,
      (worldCoupledTraj (1 / 2) (1 / 4) 1 1 actOf st₀ env true (1 + s)).weights =
        nlTraj (1 / 2) (1 / 4) wImp s := by
    intro s
    induction s with
    | zero => simpa using hTrueAt1
    | succ k ih =>
      have hEnvZero : env true (1 + k) = zeroSensoryEnv := by
        simp [env]
      have hAdd : 1 + (k + 1) = (1 + k) + 1 := (Nat.add_assoc 1 k 1).symm
      rw [hAdd]
      unfold worldCoupledTraj worldCoupledStep worldCoupledNLStep
      rw [hEnvZero, ih]
      funext i
      simp [zeroSensoryEnv, nlTraj]
  have hBasin : nlMean wImp ^ 2 + nlHalfDiff wImp ^ 2 ≤ 1 - (1 / 2 : ℝ) := by
    norm_num [wImp, nlMean, nlHalfDiff]
  have hPriv : wImp 0 ≠ wImp 1 := by norm_num [wImp]
  refine ⟨fun t => ⟨hFalseWeights t, by rw [hFalseWeights t]; simp [unitSpread]⟩, ?_⟩
  intro t ht
  set s := t - 1
  have htEq : t = 1 + s := by omega
  have hsGe : nlEscapeSteps (1 / 2) (1 / 4) 1 |nlHalfDiff wImp| ≤ s := by
    dsimp only [wImp] at ht ⊢; omega
  have hSep : (1 : ℝ) ≤ |nlTraj (1 / 2) (1 / 4) wImp s 0 - nlTraj (1 / 2) (1 / 4) wImp s 1| :=
    nlBreakingFiniteSeparation (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hBasin hPriv (by norm_num) (by norm_num) s hsGe
  have hWt : (worldCoupledTraj (1 / 2) (1 / 4) 1 1 actOf st₀ env true t).weights =
      nlTraj (1 / 2) (1 / 4) wImp s := by
    rw [htEq]
    exact hTrueShift s
  have hGap : (1 : ℝ) ≤
      |(worldCoupledTraj (1 / 2) (1 / 4) 1 1 actOf st₀ env true t).weights 0 -
       (worldCoupledTraj (1 / 2) (1 / 4) 1 1 actOf st₀ env true t).weights 1| := by
    rw [hWt]; exact hSep
  have hSpread : (1 : ℝ) ≤
      unitSpread (worldCoupledTraj (1 / 2) (1 / 4) 1 1 actOf st₀ env true t).weights 1 := by
    unfold unitSpread
    rw [one_pow, mul_one, ← sq_abs]
    nlinarith
  have hNe : worldCoupledTraj (1 / 2) (1 / 4) 1 1 actOf st₀ env false t ≠
      worldCoupledTraj (1 / 2) (1 / 4) 1 1 actOf st₀ env true t := by
    intro hEq
    have hW := congrArg WorldCoupledState.weights hEq
    rw [hFalseWeights t] at hW
    rw [← hW] at hGap
    norm_num at hGap
  exact ⟨hGap, hSpread, hNe⟩

/-! ## 2. Partition-Free Full `Equiv.Perm (Fin 4)`-Equivariant Nonlinear + Hebbian Flow -/

/-- Partition-free permutation-equivariant four-unit nonlinear gradient field: the exact `m = 4`
generalization of `SymmetrySplittingDynamics.nlGrad`, with zero vertex-index branching. -/
noncomputable def nlGrad4 (γ : ℝ) (u : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun i => ((∑ j : Fin 4, (u j) ^ 2) / 4 + γ - 1) * u i + (∑ j : Fin 4, u j) / 2

/-- Single step of the partition-free four-unit nonlinear gradient descent update. -/
noncomputable def nlStep4 (γ η : ℝ) (u : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun i => u i - η * nlGrad4 γ u i

/-- Iterated trajectory of `nlStep4`. -/
noncomputable def nlTraj4 (γ η : ℝ) (u₀ : Fin 4 → ℝ) : ℕ → (Fin 4 → ℝ)
  | 0 => u₀
  | t + 1 => nlStep4 γ η (nlTraj4 γ η u₀ t)

theorem nlGrad4PermEquivariant (γ : ℝ) (σ : Equiv.Perm (Fin 4)) (u : Fin 4 → ℝ) :
    nlGrad4 γ (u ∘ σ.symm) = nlGrad4 γ u ∘ σ.symm := by
  funext i
  unfold nlGrad4
  have h1 : ∑ j : Fin 4, u (σ.symm j) = ∑ j : Fin 4, u j := Equiv.sum_comp σ.symm u
  have h2 : ∑ j : Fin 4, (u (σ.symm j)) ^ 2 = ∑ j : Fin 4, (u j) ^ 2 :=
    Equiv.sum_comp σ.symm (fun k => (u k) ^ 2)
  simp only [Function.comp_apply]
  rw [h1, h2]

theorem nlStep4PermEquivariant (γ η : ℝ) (σ : Equiv.Perm (Fin 4)) (u : Fin 4 → ℝ) :
    nlStep4 γ η (u ∘ σ.symm) = nlStep4 γ η u ∘ σ.symm := by
  funext i
  simp only [nlStep4, Function.comp_apply, congrFun (nlGrad4PermEquivariant γ σ u) i]

theorem nlStep4KeepsDiagonal (γ η : ℝ) {u : Fin 4 → ℝ} (hDiag : OnDiagonal u) :
    OnDiagonal (nlStep4 γ η u) := by
  intro i j
  simp only [nlStep4, nlGrad4, hDiag i j]

theorem nlTraj4KeepsDiagonal (γ η : ℝ) {u₀ : Fin 4 → ℝ} (hDiag : OnDiagonal u₀) :
    ∀ t : ℕ, OnDiagonal (nlTraj4 γ η u₀ t)
  | 0 => hDiag
  | t + 1 => nlStep4KeepsDiagonal γ η (nlTraj4KeepsDiagonal γ η hDiag t)

/-- Combined state of the partition-free full `Equiv.Perm (Fin 4)`-equivariant coupled flow. -/
structure FullPermState where
  act : Fin 4 → ℝ
  kernel : Fin 4 → Fin 4 → ℝ

/-- Group action of `σ : Equiv.Perm (Fin 4)` on `FullPermState`, matching
`SpectralBlanketCheeger.equivariantHebbianStepPermute`. -/
def permuteFullState (σ : Equiv.Perm (Fin 4)) (st : FullPermState) : FullPermState :=
  { act := st.act ∘ σ.symm
    kernel := permuteKernel σ st.kernel }

/-- Single step of the partition-free `Equiv.Perm (Fin 4)`-equivariant coupled flow: updates
vertex activities via `nlStep4 γ η` and updates the coupling kernel via
`SpectralBlanketCheeger.equivariantHebbianStep κ γH`. Contains no index split or preset block. -/
noncomputable def fullPermEquivStep (γ η κ γH : ℝ) (st : FullPermState) : FullPermState :=
  { act := nlStep4 γ η st.act
    kernel := equivariantHebbianStep κ γH st.kernel st.act }

/-- Iterated partition-free `Equiv.Perm (Fin 4)`-equivariant coupled flow. -/
noncomputable def fullPermEquivFlow (γ η κ γH : ℝ) (st₀ : FullPermState) : ℕ → FullPermState
  | 0 => st₀
  | t + 1 => fullPermEquivStep γ η κ γH (fullPermEquivFlow γ η κ γH st₀ t)

theorem fullPermEquivFlowActEq (γ η κ γH : ℝ) (st₀ : FullPermState) :
    ∀ t : ℕ, (fullPermEquivFlow γ η κ γH st₀ t).act = nlTraj4 γ η st₀.act t
  | 0 => rfl
  | t + 1 => by
    unfold fullPermEquivFlow fullPermEquivStep nlTraj4
    rw [fullPermEquivFlowActEq γ η κ γH st₀ t]

/-- The kernel component of `fullPermEquivFlow` equals
`SpectralBlanketCheeger.equivariantHebbianFlow` driven by the endogenous `nlTraj4` stream. -/
theorem fullPermEquivFlowKernelEq (γ η κ γH : ℝ) (st₀ : FullPermState) :
    ∀ t : ℕ, (fullPermEquivFlow γ η κ γH st₀ t).kernel =
      equivariantHebbianFlow κ γH st₀.kernel (fun s => nlTraj4 γ η st₀.act s) t
  | 0 => rfl
  | t + 1 => by
    unfold fullPermEquivFlow fullPermEquivStep equivariantHebbianFlow
    rw [fullPermEquivFlowKernelEq γ η κ γH st₀ t, fullPermEquivFlowActEq γ η κ γH st₀ t]

theorem fullPermEquivStepCommutes (γ η κ γH : ℝ) (σ : Equiv.Perm (Fin 4)) (st : FullPermState) :
    fullPermEquivStep γ η κ γH (permuteFullState σ st) =
      permuteFullState σ (fullPermEquivStep γ η κ γH st) := by
  unfold fullPermEquivStep permuteFullState
  dsimp only
  rw [nlStep4PermEquivariant, equivariantHebbianStepPermute]

/-- **Exact Full `Equiv.Perm (Fin 4)` Equivariance (`fullPermEquivFlowCommutes`):**
for every permutation `σ : Equiv.Perm (Fin 4)` and every step `t : ℕ`, permuting the initial state
and running `fullPermEquivFlow` equals running `fullPermEquivFlow` and permuting the output. -/
theorem fullPermEquivFlowCommutes (γ η κ γH : ℝ) (σ : Equiv.Perm (Fin 4))
    (st₀ : FullPermState) :
    ∀ t : ℕ,
      fullPermEquivFlow γ η κ γH (permuteFullState σ st₀) t =
        permuteFullState σ (fullPermEquivFlow γ η κ γH st₀ t)
  | 0 => rfl
  | t + 1 => by
    unfold fullPermEquivFlow
    rw [fullPermEquivFlowCommutes γ η κ γH σ st₀ t, fullPermEquivStepCommutes]

/-- **Symmetric Initial State Stays Locked Expander (`diagonalStaysLockedExpander`):**
from any uniform (diagonal) activity profile `OnDiagonal st₀.act` and any `φ₀`-expander
`st₀.kernel`, the partition-free flow keeps activity diagonal forever, preserves the expander
lower bound `φ₀` forever (for `0 < κ`), and preserves global `Equiv.Perm (Fin 4)` kernel symmetry
whenever `st₀.kernel` is permutation-invariant. -/
theorem diagonalStaysLockedExpander
    (γ η : ℝ) {κ γH φ₀ : ℝ} (hκ : 0 < κ)
    {st₀ : FullPermState} (hDiag : OnDiagonal st₀.act) (hExp : IsExpander st₀.kernel φ₀) :
    (∀ t : ℕ, OnDiagonal (fullPermEquivFlow γ η κ γH st₀ t).act) ∧
    (∀ t : ℕ, IsExpander (fullPermEquivFlow γ η κ γH st₀ t).kernel φ₀) ∧
    ((∀ σ : Equiv.Perm (Fin 4), permuteKernel σ st₀.kernel = st₀.kernel) →
      ∀ (t : ℕ) (σ : Equiv.Perm (Fin 4)),
        permuteKernel σ (fullPermEquivFlow γ η κ γH st₀ t).kernel =
          (fullPermEquivFlow γ η κ γH st₀ t).kernel) := by
  have hDiagAll : ∀ t : ℕ, OnDiagonal (nlTraj4 γ η st₀.act t) :=
    nlTraj4KeepsDiagonal γ η hDiag
  have hConst : ∀ s u v, nlTraj4 γ η st₀.act s u = nlTraj4 γ η st₀.act s v :=
    fun s u v => hDiagAll s u v
  refine ⟨fun t => by rw [fullPermEquivFlowActEq]; exact hDiagAll t,
    fun t => by
      rw [fullPermEquivFlowKernelEq]
      exact equivariantHebbianFlowConstPreservesExpander hκ hExp hConst t,
    fun hPerm t σ => by
      rw [fullPermEquivFlowKernelEq]
      exact equivariantHebbianFlowConstPreservesPermSymm κ γH hPerm hConst t σ⟩

/-- **Initial-ordering propagation witness helper (`bipartitionVec`):**
two-valued activity profile on `Fin 4` aligned with an arbitrary subset `B : Finset (Fin 4)`.
Paired with `bipartitionTracesToInitialOrdering`, this is used strictly to encode an already-ordered
initial condition (and state propagation conclusions), never inside the dynamics and never to claim
spontaneous selection of `B` from a uniform state. -/
def bipartitionVec (B : Finset (Fin 4)) (w : Fin 2 → ℝ) (i : Fin 4) : ℝ :=
  if i ∈ B then w 0 else w 1

private theorem balancedComplCard {B : Finset (Fin 4)} (hB : B.card = 2) : Bᶜ.card = 2 := by
  have hSum := Finset.card_add_card_compl B
  simp only [Fintype.card_fin] at hSum
  omega

private theorem sumBipartitionVec {B : Finset (Fin 4)} (hB : B.card = 2) (w : Fin 2 → ℝ) :
    ∑ j : Fin 4, bipartitionVec B w j = 2 * w 0 + 2 * w 1 := by
  have hBc := balancedComplCard hB
  have hF1 : (Finset.univ.filter fun j : Fin 4 => j ∈ B) = B := by ext j; simp
  have hF2 : (Finset.univ.filter fun j : Fin 4 => j ∉ B) = Bᶜ := by ext j; simp
  unfold bipartitionVec
  rw [Finset.sum_ite, hF1, hF2, Finset.sum_const, Finset.sum_const, hB, hBc]
  simp [nsmul_eq_mul]

private theorem sumSqBipartitionVec {B : Finset (Fin 4)} (hB : B.card = 2) (w : Fin 2 → ℝ) :
    ∑ j : Fin 4, (bipartitionVec B w j) ^ 2 = 2 * (w 0) ^ 2 + 2 * (w 1) ^ 2 := by
  have hBc := balancedComplCard hB
  have hF1 : (Finset.univ.filter fun j : Fin 4 => j ∈ B) = B := by ext j; simp
  have hF2 : (Finset.univ.filter fun j : Fin 4 => j ∉ B) = Bᶜ := by ext j; simp
  have hEq : (fun j : Fin 4 => (bipartitionVec B w j) ^ 2) =
      fun j => if j ∈ B then (w 0) ^ 2 else (w 1) ^ 2 := by
    funext j; unfold bipartitionVec; split_ifs <;> rfl
  rw [hEq, Finset.sum_ite, hF1, hF2, Finset.sum_const, Finset.sum_const, hB, hBc]
  simp [nsmul_eq_mul]

/-- Every balanced bipartition `B : Finset (Fin 4)` (`B.card = 2`) defines an exact invariant
subspace on which the partition-free `nlStep4 γ η` restricts identically to `nlStep γ η`. -/
theorem nlStep4OnBalancedBipartition (γ η : ℝ) {B : Finset (Fin 4)} (hB : B.card = 2)
    (w : Fin 2 → ℝ) :
    nlStep4 γ η (bipartitionVec B w) = bipartitionVec B (nlStep γ η w) := by
  funext i
  have hS1 := sumBipartitionVec hB w
  have hS2 := sumSqBipartitionVec hB w
  unfold nlStep4 nlGrad4
  rw [hS1, hS2]
  unfold bipartitionVec
  by_cases hi : i ∈ B
  · simp only [hi, ↓reduceIte, nlStep, nlGrad, Fin.sum_univ_two]; ring
  · simp only [hi, ↓reduceIte, nlStep, nlGrad, Fin.sum_univ_two]; ring

theorem nlTraj4OnBalancedBipartition (γ η : ℝ) {B : Finset (Fin 4)} (hB : B.card = 2)
    (w₀ : Fin 2 → ℝ) :
    ∀ t : ℕ, nlTraj4 γ η (bipartitionVec B w₀) t = bipartitionVec B (nlTraj γ η w₀ t)
  | 0 => rfl
  | t + 1 => by
    unfold nlTraj4
    rw [nlTraj4OnBalancedBipartition γ η hB w₀ t, nlStep4OnBalancedBipartition γ η hB]
    rfl

private theorem equivariantHebbianFlowShift {V : Type*} (κ γH : ℝ)
    (W₀ : V → V → ℝ) (actSeq : ℕ → V → ℝ) (T : ℕ) :
    ∀ s : ℕ,
      equivariantHebbianFlow κ γH W₀ actSeq (T + s) =
        equivariantHebbianFlow κ γH
          (equivariantHebbianFlow κ γH W₀ actSeq T) (fun r => actSeq (T + r)) s
  | 0 => rfl
  | s + 1 => by
    have hAdd : T + (s + 1) = (T + s) + 1 := (Nat.add_assoc T s 1).symm
    rw [hAdd]
    unfold equivariantHebbianFlow
    rw [equivariantHebbianFlowShift κ γH W₀ actSeq T s]

private theorem bipartitionVecClusterSep (B : Finset (Fin 4)) (w : Fin 2 → ℝ) {ε : ℝ}
    (hSep : ε ≤ |w 0 - w 1|) :
    ActivityClusterSeparated (bipartitionVec B w) B 0 ε := by
  refine ⟨?_, ?_, ?_⟩
  · intro u hu v hv; simp [bipartitionVec, hu, hv]
  · intro u hu v hv
    have hu' : u ∉ B := Finset.mem_compl.mp hu
    have hv' : v ∉ B := Finset.mem_compl.mp hv
    simp [bipartitionVec, hu', hv']
  · intro u hu v hv
    have hv' : v ∉ B := Finset.mem_compl.mp hv
    simpa [bipartitionVec, hu, hv'] using hSep

/-- **Initial-Ordering Propagation Witness (`arbitraryBalancedBipartitionCondenses`):**
paired with `bipartitionTracesToInitialOrdering`, this theorem witnesses *propagation and
condensation of an already-ordered initial state* — not spontaneous symmetry breaking out of a
uniform state (which stays locked as an expander by `diagonalStaysLockedExpander`).
For ANY balanced two-element subset `B : Finset (Fin 4)` (`B.card = 2`), any symmetric non-negative
initial kernel `W₀` with `0 < intraVol W₀ B` and `0 < intraVol W₀ Bᶜ`, and any breaking-basin
initial vector `w₀` (`w₀ 0 ≠ w₀ 1`) already aligned with `B` via `bipartitionVec B w₀`, the exact
same partition-free `fullPermEquivFlow` propagates that initial ordering and condenses onto `B`:
- after `T_nl = nlEscapeSteps γ η ε |nlHalfDiff w₀|`, vertex activities satisfy
  `ActivityClusterSeparated _ B 0 ε` for all `t ≥ T_nl`;
- the kernel conductance on `B` decays exponentially at rate `(1 / (1 + γH * ε ^ 2)) ^ s` for
  `t = T_nl + s`;
- `conductance _ B`, `cheegerConstant`, and `spectralGap` all tend to `0` as `t → ∞`. -/
theorem arbitraryBalancedBipartitionCondenses
    {B : Finset (Fin 4)} (hB : B.card = 2)
    {W₀ : Fin 4 → Fin 4 → ℝ} (hSymm : ∀ u v, W₀ u v = W₀ v u) (hNonneg : ∀ u v, 0 ≤ W₀ u v)
    (hIntraB : 0 < intraVol W₀ B) (hIntraC : 0 < intraVol W₀ Bᶜ)
    {κ γH : ℝ} (hκ : 0 < κ) (hγH : 0 < γH)
    {γ η ε : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hη0 : 0 < η) (hη1 : η ≤ 1 / 4)
    {w₀ : Fin 2 → ℝ} (hBasin : nlMean w₀ ^ 2 + nlHalfDiff w₀ ^ 2 ≤ 1 - γ) (hPriv : w₀ 0 ≠ w₀ 1)
    (hε : 0 < ε) (hεLt : (ε / 2) ^ 2 < 1 - γ) :
    let st₀ : FullPermState := { act := bipartitionVec B w₀, kernel := W₀ }
    let flow := fullPermEquivFlow γ η κ γH st₀
    let T_nl := nlEscapeSteps γ η ε |nlHalfDiff w₀|
    (∀ t : ℕ, T_nl ≤ t → ActivityClusterSeparated (flow t).act B 0 ε) ∧
    (∀ s : ℕ,
      conductance (flow (T_nl + s)).kernel B ≤
        (cutFlux (flow T_nl).kernel B / intraVol (flow T_nl).kernel B) *
          (1 / (1 + γH * ε ^ 2)) ^ s) ∧
    Filter.Tendsto (fun t => conductance (flow t).kernel B) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun t => cheegerConstant (flow t).kernel) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun t => spectralGap (flow t).kernel) Filter.atTop (nhds 0) := by
  dsimp only
  set st₀ : FullPermState := { act := bipartitionVec B w₀, kernel := W₀ }
  set flow := fullPermEquivFlow γ η κ γH st₀
  set T_nl := nlEscapeSteps γ η ε |nlHalfDiff w₀|
  set actSeq : ℕ → Fin 4 → ℝ := fun t => nlTraj4 γ η (bipartitionVec B w₀) t
  have hActSep : ∀ t : ℕ, T_nl ≤ t → ActivityClusterSeparated (flow t).act B 0 ε := by
    intro t ht
    have hEq : (flow t).act = bipartitionVec B (nlTraj γ η w₀ t) := by
      rw [fullPermEquivFlowActEq]
      exact nlTraj4OnBalancedBipartition γ η hB w₀ t
    rw [hEq]
    exact bipartitionVecClusterSep B _
      (nlBreakingFiniteSeparation hγ0 hγ1 hη0 hη1 hBasin hPriv hε hεLt t ht)
  have hZeroSep : ∀ s : ℕ, ActivityClusterSeparated (actSeq s) B 0 0 := fun s => by
    have hEq : actSeq s = bipartitionVec B (nlTraj γ η w₀ s) :=
      nlTraj4OnBalancedBipartition γ η hB w₀ s
    rw [hEq]
    exact bipartitionVecClusterSep B _ (abs_nonneg _)
  have hWTIntraB : 0 < intraVol (flow T_nl).kernel B := by
    rw [fullPermEquivFlowKernelEq]
    have hLow := equivariantHebbianFlowIntraLower hκ hγH.le hNonneg hZeroSep T_nl
    have hPos : 0 < (κ / (1 + γH * 0 ^ 2)) ^ T_nl * intraVol W₀ B := by
      have : κ / (1 + γH * 0 ^ 2) = κ := by ring
      rw [this]
      exact mul_pos (pow_pos hκ T_nl) hIntraB
    linarith
  have hWTIntraC : 0 < intraVol (flow T_nl).kernel Bᶜ := by
    rw [fullPermEquivFlowKernelEq]
    have hZeroSepC : ∀ s : ℕ, ActivityClusterSeparated (actSeq s) Bᶜ 0 0 :=
      fun s => activityClusterSeparatedCompl (hZeroSep s)
    have hLow := equivariantHebbianFlowIntraLower hκ hγH.le hNonneg hZeroSepC T_nl
    have hPos : 0 < (κ / (1 + γH * 0 ^ 2)) ^ T_nl * intraVol W₀ Bᶜ := by
      have : κ / (1 + γH * 0 ^ 2) = κ := by ring
      rw [this]
      exact mul_pos (pow_pos hκ T_nl) hIntraC
    linarith
  have hWTSymm : ∀ u v, (flow T_nl).kernel u v = (flow T_nl).kernel v u := by
    rw [fullPermEquivFlowKernelEq]
    exact equivariantHebbianFlowSymm κ γH hSymm actSeq T_nl
  have hWTNonneg : ∀ u v, 0 ≤ (flow T_nl).kernel u v := by
    rw [fullPermEquivFlowKernelEq]
    exact equivariantHebbianFlowNonneg hκ.le hγH.le hNonneg actSeq T_nl
  have hShiftSep : ∀ s : ℕ, ActivityClusterSeparated (actSeq (T_nl + s)) B 0 ε := by
    intro s
    have h := hActSep (T_nl + s) (Nat.le_add_right T_nl s)
    rwa [fullPermEquivFlowActEq] at h
  have hShiftKer : ∀ s : ℕ,
      (flow (T_nl + s)).kernel =
        equivariantHebbianFlow κ γH (flow T_nl).kernel (fun r => actSeq (T_nl + r)) s := by
    intro s
    change (fullPermEquivFlow γ η κ γH st₀ (T_nl + s)).kernel = _
    rw [fullPermEquivFlowKernelEq, fullPermEquivFlowKernelEq, equivariantHebbianFlowShift]
  have hCond := equivariantHebbianFlowCondensation hWTSymm hWTNonneg hWTIntraB hWTIntraC
    hκ hγH (le_refl 0) hε hShiftSep
  have hRateEq : (1 + γH * (0 : ℝ) ^ 2) / (1 + γH * ε ^ 2) = 1 / (1 + γH * ε ^ 2) := by ring
  have hBound : ∀ s : ℕ,
      conductance (flow (T_nl + s)).kernel B ≤
        (cutFlux (flow T_nl).kernel B / intraVol (flow T_nl).kernel B) *
          (1 / (1 + γH * ε ^ 2)) ^ s := by
    intro s
    rw [hShiftKer s]
    simpa [hRateEq] using hCond.2.1 s
  have hTendBShift :
      Filter.Tendsto (fun s => conductance (flow (s + T_nl)).kernel B) Filter.atTop (nhds 0) := by
    refine hCond.2.2.1.congr fun s => ?_
    rw [← hShiftKer s, Nat.add_comm s T_nl]
  have hTendChShift :
      Filter.Tendsto (fun s => cheegerConstant (flow (s + T_nl)).kernel) Filter.atTop (nhds 0) := by
    refine hCond.2.2.2.2.1.congr fun s => ?_
    rw [← hShiftKer s, Nat.add_comm s T_nl]
  have hTendGapShift :
      Filter.Tendsto (fun s => spectralGap (flow (s + T_nl)).kernel) Filter.atTop (nhds 0) := by
    refine hCond.2.2.2.2.2.1.congr fun s => ?_
    rw [← hShiftKer s, Nat.add_comm s T_nl]
  exact ⟨hActSep, hBound,
    (Filter.tendsto_add_atTop_iff_nat T_nl).mp hTendBShift,
    (Filter.tendsto_add_atTop_iff_nat T_nl).mp hTendChShift,
    (Filter.tendsto_add_atTop_iff_nat T_nl).mp hTendGapShift⟩

private theorem nlHalfDiffSignPreserved {γ η : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) {w₀ : Fin 2 → ℝ}
    (hBasin : nlMean w₀ ^ 2 + nlHalfDiff w₀ ^ 2 ≤ 1 - γ) (hPriv : w₀ 0 ≠ w₀ 1) :
    ∀ t : ℕ, 0 < (nlTraj γ η w₀ t 0 - nlTraj γ η w₀ t 1) * (w₀ 0 - w₀ 1) := by
  have hz0 : 0 < nlHalfDiff w₀ ^ 2 := by
    have hNe : nlHalfDiff w₀ ≠ 0 := by
      unfold nlHalfDiff
      intro h0; apply hPriv; linarith
    exact sq_pos_of_ne_zero hNe
  have hProd : ∀ t : ℕ, 0 < nlHalfDiff (nlTraj γ η w₀ t) * nlHalfDiff w₀ := by
    intro t
    induction t with
    | zero =>
      simp only [nlTraj, trajZero]
      nlinarith
    | succ k ih =>
      have hBk := (nlBreakingBasinIter hγ0 hγ1 hη0 hη1 hBasin k).1
      have hStep := nlHalfDiffStep γ η (nlTraj γ η w₀ k)
      have hFac : 1 ≤ 1 + η * (1 - γ - nlMean (nlTraj γ η w₀ k) ^ 2 -
          nlHalfDiff (nlTraj γ η w₀ k) ^ 2) := by
        nlinarith
      change 0 < nlHalfDiff (nlStep γ η (nlTraj γ η w₀ k)) * nlHalfDiff w₀
      rw [hStep]
      nlinarith
  intro t
  have h := hProd t
  unfold nlHalfDiff at h
  linarith

private theorem balancedCrossingCard {B₁ B₂ : Finset (Fin 4)}
    (hB₁ : B₁.card = 2) (hB₂ : B₂.card = 2) (hNe : B₂ ≠ B₁) (hNeC : B₂ ≠ B₁ᶜ) :
    (B₂ ∩ B₁).card = 1 ∧ (B₂ ∩ B₁ᶜ).card = 1 ∧
    (B₂ᶜ ∩ B₁).card = 1 ∧ (B₂ᶜ ∩ B₁ᶜ).card = 1 := by
  have hB₁c := balancedComplCard hB₁
  have hB₂c := balancedComplCard hB₂
  have hSum2 : (B₂ ∩ B₁).card + (B₂ ∩ B₁ᶜ).card = 2 := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x h1 h2 =>
      (Finset.mem_compl.mp (Finset.mem_inter.mp h2).2) (Finset.mem_inter.mp h1).2)]
    have hU : (B₂ ∩ B₁) ∪ (B₂ ∩ B₁ᶜ) = B₂ := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]; tauto
    rw [hU, hB₂]
  have hLt1 : (B₂ ∩ B₁).card < 2 := by
    have hLe : (B₂ ∩ B₁).card ≤ B₂.card := Finset.card_le_card Finset.inter_subset_left
    by_contra hNot
    have hEqC : (B₂ ∩ B₁).card = B₂.card := by omega
    have hSub : B₂ ∩ B₁ = B₂ := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have hB2Sub : B₂ ⊆ B₁ := by rw [← hSub]; exact Finset.inter_subset_right
    exact hNe (Finset.eq_of_subset_of_card_le hB2Sub (by omega))
  have hLt2 : (B₂ ∩ B₁ᶜ).card < 2 := by
    by_contra hNot
    have hSub : B₂ ∩ B₁ᶜ = B₂ := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have hB2Sub : B₂ ⊆ B₁ᶜ := by rw [← hSub]; exact Finset.inter_subset_right
    exact hNeC (Finset.eq_of_subset_of_card_le hB2Sub (by omega))
  have hA1 : (B₂ ∩ B₁).card = 1 := by omega
  have hA2 : (B₂ ∩ B₁ᶜ).card = 1 := by omega
  have hCol1 : (B₂ ∩ B₁).card + (B₂ᶜ ∩ B₁).card = 2 := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x h1 h2 =>
      (Finset.mem_compl.mp (Finset.mem_inter.mp h2).1) (Finset.mem_inter.mp h1).1)]
    have hU : (B₂ ∩ B₁) ∪ (B₂ᶜ ∩ B₁) = B₁ := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]; tauto
    rw [hU, hB₁]
  have hCol2 : (B₂ ∩ B₁ᶜ).card + (B₂ᶜ ∩ B₁ᶜ).card = 2 := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x h1 h2 =>
      (Finset.mem_compl.mp (Finset.mem_inter.mp h2).1) (Finset.mem_inter.mp h1).1)]
    have hU : (B₂ ∩ B₁ᶜ) ∪ (B₂ᶜ ∩ B₁ᶜ) = B₁ᶜ := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]; tauto
    rw [hU, hB₁c]
  exact ⟨hA1, hA2, by omega, by omega⟩

/-- **Explicit Initial-Ordering Attribution (`bipartitionTracesToInitialOrdering`):**
makes the symmetry-breaking source of `fullPermEquivFlow` completely explicit when starting in
the breaking basin aligned with an arbitrary balanced bipartition `B₁` (`B₁.card = 2`) on
`uniformKernel`:
1. **(Exact ordering preservation):** for all `t : ℕ`, vertices in the same block stay equal,
   while cross-block pairs preserve the exact strict sign of `w₀ 0 - w₀ 1`.
2. **(Exact level-set tracing):** for all `t : ℕ` and any `i₀ ∈ B₁`,
   `activityLevelSet (flow t).act ((flow t).act i₀) = B₁`.
3. **(No condensation on crossing bipartitions):** for every balanced bipartition `B₂` with
   `B₂.card = 2`, `B₂ ≠ B₁`, and `B₂ ≠ B₁ᶜ`, `conductance (flow t).kernel B₂ = 1 / 2` identically
   for all `t : ℕ` (so it never tends to `0`).
4. **(Exact permutation covariance):** for any `σ : Equiv.Perm (Fin 4)` mapping `B₁` to `B₂`,
   running the exact same flow from `permuteFullState σ st₀` tracks `B₂` identically at all `t`. -/
theorem bipartitionTracesToInitialOrdering
    {B₁ : Finset (Fin 4)} (hB₁ : B₁.card = 2)
    {κ γH : ℝ} (hκ : 0 < κ) (hγH : 0 < γH)
    {γ η : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hη0 : 0 < η) (hη1 : η ≤ 1 / 4)
    {w₀ : Fin 2 → ℝ} (hBasin : nlMean w₀ ^ 2 + nlHalfDiff w₀ ^ 2 ≤ 1 - γ) (hPriv : w₀ 0 ≠ w₀ 1) :
    let st₀ : FullPermState := { act := bipartitionVec B₁ w₀, kernel := uniformKernel }
    let flow := fullPermEquivFlow γ η κ γH st₀
    (∀ t : ℕ,
      (∀ u ∈ B₁, ∀ v ∈ B₁, (flow t).act u = (flow t).act v) ∧
      (∀ u ∈ B₁ᶜ, ∀ v ∈ B₁ᶜ, (flow t).act u = (flow t).act v) ∧
      (∀ u ∈ B₁, ∀ v ∈ B₁ᶜ, 0 < ((flow t).act u - (flow t).act v) * (w₀ 0 - w₀ 1))) ∧
    (∀ (t : ℕ) (i₀ : Fin 4), i₀ ∈ B₁ → activityLevelSet (flow t).act ((flow t).act i₀) = B₁) ∧
    (∀ B₂ : Finset (Fin 4), B₂.card = 2 → B₂ ≠ B₁ → B₂ ≠ B₁ᶜ →
      (∀ t : ℕ, conductance (flow t).kernel B₂ = 1 / 2) ∧
      ¬ Filter.Tendsto (fun t => conductance (flow t).kernel B₂) Filter.atTop (nhds 0)) ∧
    (∀ (σ : Equiv.Perm (Fin 4)) (B₂ : Finset (Fin 4)),
      B₁.map σ.toEmbedding = B₂ →
      ∀ t : ℕ,
        fullPermEquivFlow γ η κ γH (permuteFullState σ st₀) t = permuteFullState σ (flow t) ∧
        ∀ i₀ ∈ B₂,
          activityLevelSet (fullPermEquivFlow γ η κ γH (permuteFullState σ st₀) t).act
            ((fullPermEquivFlow γ η κ γH (permuteFullState σ st₀) t).act i₀) = B₂) := by
  dsimp only
  set st₀ : FullPermState := { act := bipartitionVec B₁ w₀, kernel := uniformKernel }
  set flow := fullPermEquivFlow γ η κ γH st₀
  have hActEq : ∀ t : ℕ, (flow t).act = bipartitionVec B₁ (nlTraj γ η w₀ t) := fun t => by
    rw [fullPermEquivFlowActEq]
    exact nlTraj4OnBalancedBipartition γ η hB₁ w₀ t
  have hSign := nlHalfDiffSignPreserved hγ0 hγ1 hη0 hη1 hBasin hPriv
  have hOrd : ∀ t : ℕ,
      (∀ u ∈ B₁, ∀ v ∈ B₁, (flow t).act u = (flow t).act v) ∧
      (∀ u ∈ B₁ᶜ, ∀ v ∈ B₁ᶜ, (flow t).act u = (flow t).act v) ∧
      (∀ u ∈ B₁, ∀ v ∈ B₁ᶜ, 0 < ((flow t).act u - (flow t).act v) * (w₀ 0 - w₀ 1)) := by
    intro t
    refine ⟨?_, ?_, ?_⟩
    · intro u hu v hv; rw [hActEq t]; simp [bipartitionVec, hu, hv]
    · intro u hu v hv
      rw [hActEq t]
      simp [bipartitionVec, Finset.mem_compl.mp hu, Finset.mem_compl.mp hv]
    · intro u hu v hv
      rw [hActEq t]
      simpa [bipartitionVec, hu, Finset.mem_compl.mp hv] using hSign t
  have hLevel : ∀ (t : ℕ) (i₀ : Fin 4), i₀ ∈ B₁ →
      activityLevelSet (flow t).act ((flow t).act i₀) = B₁ := by
    intro t i₀ hi₀
    ext u
    simp only [activityLevelSet, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hActEq t]
    simp only [bipartitionVec, hi₀, ↓reduceIte]
    by_cases hu : u ∈ B₁
    · simp [hu]
    · simp only [hu, ↓reduceIte, iff_false]
      intro hEq
      have hS := hSign t
      rw [hEq, sub_self, zero_mul] at hS
      exact lt_irrefl 0 hS
  have hCross : ∀ B₂ : Finset (Fin 4), B₂.card = 2 → B₂ ≠ B₁ → B₂ ≠ B₁ᶜ →
      (∀ t : ℕ, conductance (flow t).kernel B₂ = 1 / 2) ∧
      ¬ Filter.Tendsto (fun t => conductance (flow t).kernel B₂) Filter.atTop (nhds 0) := by
    intro B₂ hB₂ hNe hNeC
    have hCards := balancedCrossingCard hB₁ hB₂ hNe hNeC
    have hVal : ∀ t : ℕ, conductance (flow t).kernel B₂ = 1 / 2 := by
      intro t
      have hKForm : ∃ c : ℝ, 0 ≤ c ∧ ∀ u v : Fin 4,
          (flow t).kernel u v = if (u ∈ B₁) = (v ∈ B₁) then κ ^ t else c := by
        induction t with
        | zero =>
          refine ⟨1, by norm_num, fun u v => ?_⟩
          simp [flow, st₀, fullPermEquivFlow, uniformKernel]
        | succ k ih =>
          obtain ⟨c, hc, hF⟩ := ih
          let d := (nlTraj γ η w₀ k 0 - nlTraj γ η w₀ k 1) ^ 2
          have hDen : 0 < 1 + γH * d := by nlinarith [sq_nonneg (nlTraj γ η w₀ k 0 - nlTraj γ η w₀ k 1)]
          refine ⟨(κ / (1 + γH * d)) * c, mul_nonneg (div_nonneg hκ.le hDen.le) hc, fun u v => ?_⟩
          unfold flow fullPermEquivFlow fullPermEquivStep equivariantHebbianStep
          change (κ / (1 + γH * ((fullPermEquivFlow γ η κ γH st₀ k).act u -
            (fullPermEquivFlow γ η κ γH st₀ k).act v) ^ 2)) *
            (fullPermEquivFlow γ η κ γH st₀ k).kernel u v = _
          have hActK := hActEq k
          dsimp only [flow] at hActK
          rw [hActK, hF u v]
          unfold bipartitionVec
          by_cases hu : u ∈ B₁ <;> by_cases hv : v ∈ B₁
          · simp [hu, hv, pow_succ']
          · simp [hu, hv, d]
          · have hSq : (nlTraj γ η w₀ k 1 - nlTraj γ η w₀ k 0) ^ 2 = d := by dsimp only [d]; ring
            simp [hu, hv, hSq]
          · simp [hu, hv, pow_succ']
      obtain ⟨c, hc, hF⟩ := hKForm
      have hSplitSum : ∀ (S T : Finset (Fin 4)),
          (S ∩ B₁).card = 1 → (S ∩ B₁ᶜ).card = 1 →
          (T ∩ B₁).card = 1 → (T ∩ B₁ᶜ).card = 1 →
          ∑ u ∈ S, ∑ v ∈ T, (flow t).kernel u v = 2 * κ ^ t + 2 * c := by
        intro S T hS1 hS2 hT1 hT2
        have hSDisj : Disjoint (S ∩ B₁) (S ∩ B₁ᶜ) := Finset.disjoint_left.mpr fun x h1 h2 =>
          (Finset.mem_compl.mp (Finset.mem_inter.mp h2).2) (Finset.mem_inter.mp h1).2
        have hSU : (S ∩ B₁) ∪ (S ∩ B₁ᶜ) = S := by
          ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]; tauto
        have hTDisj : Disjoint (T ∩ B₁) (T ∩ B₁ᶜ) := Finset.disjoint_left.mpr fun x h1 h2 =>
          (Finset.mem_compl.mp (Finset.mem_inter.mp h2).2) (Finset.mem_inter.mp h1).2
        have hTU : (T ∩ B₁) ∪ (T ∩ B₁ᶜ) = T := by
          ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]; tauto
        have hIn1 : ∀ u ∈ B₁, ∑ v ∈ T, (flow t).kernel u v = κ ^ t + c := by
          intro u hu
          rw [← hTU, Finset.sum_union hTDisj]
          have h1 : ∑ v ∈ T ∩ B₁, (flow t).kernel u v = κ ^ t := by
            have : ∀ v ∈ T ∩ B₁, (flow t).kernel u v = κ ^ t := fun v hv => by
              rw [hF u v]; simp [hu, (Finset.mem_inter.mp hv).2]
            rw [Finset.sum_congr rfl this, Finset.sum_const, hT1]; simp
          have h2 : ∑ v ∈ T ∩ B₁ᶜ, (flow t).kernel u v = c := by
            have : ∀ v ∈ T ∩ B₁ᶜ, (flow t).kernel u v = c := fun v hv => by
              rw [hF u v]
              simp [hu, Finset.mem_compl.mp (Finset.mem_inter.mp hv).2]
            rw [Finset.sum_congr rfl this, Finset.sum_const, hT2]; simp
          rw [h1, h2]
        have hIn2 : ∀ u ∈ B₁ᶜ, ∑ v ∈ T, (flow t).kernel u v = c + κ ^ t := by
          intro u hu
          have hu' : u ∉ B₁ := Finset.mem_compl.mp hu
          rw [← hTU, Finset.sum_union hTDisj]
          have h1 : ∑ v ∈ T ∩ B₁, (flow t).kernel u v = c := by
            have : ∀ v ∈ T ∩ B₁, (flow t).kernel u v = c := fun v hv => by
              rw [hF u v]; simp [hu', (Finset.mem_inter.mp hv).2]
            rw [Finset.sum_congr rfl this, Finset.sum_const, hT1]; simp
          have h2 : ∑ v ∈ T ∩ B₁ᶜ, (flow t).kernel u v = κ ^ t := by
            have : ∀ v ∈ T ∩ B₁ᶜ, (flow t).kernel u v = κ ^ t := fun v hv => by
              rw [hF u v]
              simp [hu', Finset.mem_compl.mp (Finset.mem_inter.mp hv).2]
            rw [Finset.sum_congr rfl this, Finset.sum_const, hT2]; simp
          rw [h1, h2]
        rw [← hSU, Finset.sum_union hSDisj]
        have hO1 : ∑ u ∈ S ∩ B₁, ∑ v ∈ T, (flow t).kernel u v = κ ^ t + c := by
          rw [Finset.sum_congr rfl fun u hu => hIn1 u (Finset.mem_inter.mp hu).2,
            Finset.sum_const, hS1]; simp
        have hO2 : ∑ u ∈ S ∩ B₁ᶜ, ∑ v ∈ T, (flow t).kernel u v = c + κ ^ t := by
          rw [Finset.sum_congr rfl fun u hu => hIn2 u (Finset.mem_inter.mp hu).2,
            Finset.sum_const, hS2]; simp
        rw [hO1, hO2]; ring
      have hIntra : intraVol (flow t).kernel B₂ = 2 * κ ^ t + 2 * c :=
        hSplitSum B₂ B₂ hCards.1 hCards.2.1 hCards.1 hCards.2.1
      have hCut : cutFlux (flow t).kernel B₂ = 2 * κ ^ t + 2 * c :=
        hSplitSum B₂ B₂ᶜ hCards.1 hCards.2.1 hCards.2.2.1 hCards.2.2.2
      have hSumPos : 0 < 2 * κ ^ t + 2 * c := by linarith [pow_pos hκ t]
      unfold conductance
      rw [volEqIntraVolAddCutFlux, hIntra, hCut]
      field_simp [hSumPos.ne']
      ring
    refine ⟨hVal, ?_⟩
    intro hTend
    have hConst : Filter.Tendsto (fun _ : ℕ => (1 / 2 : ℝ)) Filter.atTop (nhds 0) :=
      hTend.congr hVal
    have hEq := tendsto_nhds_unique hConst tendsto_const_nhds
    norm_num at hEq
  have hCov : ∀ (σ : Equiv.Perm (Fin 4)) (B₂ : Finset (Fin 4)),
      B₁.map σ.toEmbedding = B₂ →
      ∀ t : ℕ,
        fullPermEquivFlow γ η κ γH (permuteFullState σ st₀) t = permuteFullState σ (flow t) ∧
        ∀ i₀ ∈ B₂,
          activityLevelSet (fullPermEquivFlow γ η κ γH (permuteFullState σ st₀) t).act
            ((fullPermEquivFlow γ η κ γH (permuteFullState σ st₀) t).act i₀) = B₂ := by
    intro σ B₂ hMap t
    have hComm := fullPermEquivFlowCommutes γ η κ γH σ st₀ t
    refine ⟨hComm, ?_⟩
    intro i₀ hi₀
    rw [hComm]
    have hPreMem : σ.symm i₀ ∈ B₁ := by
      rw [← hMap] at hi₀
      rcases Finset.mem_map.mp hi₀ with ⟨x, hx, hxEq⟩
      have : σ.symm i₀ = x := by
        apply σ.injective
        simpa [Equiv.toEmbedding_apply] using hxEq.symm
      rwa [this]
    have hL1 := hLevel t (σ.symm i₀) hPreMem
    ext u
    simp only [activityLevelSet, permuteFullState, Function.comp_apply,
      Finset.mem_filter, Finset.mem_univ, true_and]
    have hMemIff : σ.symm u ∈ B₁ ↔ u ∈ B₂ := by
      rw [← hMap, Finset.mem_map]
      constructor
      · intro hIn
        exact ⟨σ.symm u, hIn, by simp [Equiv.toEmbedding_apply]⟩
      · rintro ⟨x, hx, hxEq⟩
        have : σ.symm u = x := by
          apply σ.injective
          simpa [Equiv.toEmbedding_apply] using hxEq.symm
        rwa [this]
    have hMemL1 := Finset.ext_iff.mp hL1 (σ.symm u)
    simp only [activityLevelSet, Finset.mem_filter, Finset.mem_univ, true_and] at hMemL1
    exact hMemL1.trans hMemIff
  exact ⟨hOrd, hLevel, hCross, hCov⟩

/-! ## 3. Normative Underdetermination (`Boundaries.ParamIndep`) -/

/-- **Normative Underdetermination (`worldCoupledGenesisParamIndep`):**
the coupled world-interactive and partition-free `Equiv.Perm (Fin 4)`-equivariant dynamics are
purely descriptive and parameter-independent (`Dao.Core.Kernel.Boundaries.ParamIndep`). Here
`GenesisLaw` genuinely constrains both components of `p : (ℕ → WorldCoupledState) × (ℕ → FullPermState)`:
`p.1` must exhibit macroscopic weight separation `(1 : ℝ) ≤ |(p.1 t).weights 0 - (p.1 t).weights 1|`
at some step `t`, and `p.2` must condense onto some balanced bipartition `B : Finset (Fin 4)`
(`B.card = 2`) with `conductance (p.2 t).kernel B → 0`. Invoking `ParamIndep.cannotEntail`, no
parameter-independent dynamical law satisfied by this concrete world-coupled + bipartition-condensing
witness can entail any normative governance target `Target` admitting a rival valuation `v₀`
(`¬ Target v₀`). -/
theorem worldCoupledGenesisParamIndep {Eval : Type*} {Target : Eval → Prop}
    (vYes vNo : Eval) (hYes : Target vYes) (hNo : ¬ Target vNo) :
    let DynCarrier := (ℕ → WorldCoupledState) × (ℕ → FullPermState)
    let GenesisLaw : DynCarrier → Eval → Prop := fun p _ =>
      (∃ t : ℕ, (1 : ℝ) ≤ |(p.1 t).weights 0 - (p.1 t).weights 1|) ∧
      (∃ B : Finset (Fin 4), B.card = 2 ∧
        Filter.Tendsto (fun t => conductance (p.2 t).kernel B) Filter.atTop (nhds 0))
    ParamIndep GenesisLaw ∧
    (∃ d : DynCarrier, GenesisLaw d vYes) ∧
    (¬ ∀ d' v', GenesisLaw d' v' → Target v') ∧
    (∀ d : DynCarrier,
      ((∀ q : DynCarrier × Eval, GenesisLaw q.1 q.2 → Target q.2) → ¬ GenesisLaw d vYes) ∧
      ((∀ q : DynCarrier × Eval, Target q.2 → GenesisLaw q.1 q.2) → GenesisLaw d vNo) ∧
      ¬ ((∀ q : DynCarrier × Eval, Target q.2 → GenesisLaw q.1 q.2) ∧
         (∀ q : DynCarrier × Eval, GenesisLaw q.1 q.2 → Target q.2))) := by
  dsimp only
  let DynCarrier := (ℕ → WorldCoupledState) × (ℕ → FullPermState)
  let GenesisLaw : DynCarrier → Eval → Prop := fun p _ =>
    (∃ t : ℕ, (1 : ℝ) ≤ |(p.1 t).weights 0 - (p.1 t).weights 1|) ∧
    (∃ B : Finset (Fin 4), B.card = 2 ∧
      Filter.Tendsto (fun t => conductance (p.2 t).kernel B) Filter.atTop (nhds 0))
  have hInd : ParamIndep GenesisLaw := paramIndepOfDynamics _
  let actOf : (Fin 2 → ℝ) → (Fin 4 → ℝ) := weightToAct4
  let st₀ : WorldCoupledState := { weights := fun _ => 0, kernel := uniformKernel }
  let env : Bool → ℕ → SensoryEnv := fun w t =>
    if w && decide (t = 0) then { forcing := ![1 / 10, -(1 / 10)], coupling := 1 }
    else zeroSensoryEnv
  let wImp : Fin 2 → ℝ := ![1 / 10, -(1 / 10)]
  let B₀ : Finset (Fin 4) := {0, 1}
  let dWit : DynCarrier :=
    (worldCoupledTraj (1 / 2) (1 / 4) 1 1 actOf st₀ env true,
     fullPermEquivFlow (1 / 2) (1 / 4) 1 1
       { act := bipartitionVec B₀ wImp, kernel := uniformKernel })
  have hPart1 := worldCoupledImpulseAmplificationWitness
  have hHold1 : ∃ t : ℕ, (1 : ℝ) ≤ |(dWit.1 t).weights 0 - (dWit.1 t).weights 1| :=
    ⟨1 + nlEscapeSteps (1 / 2) (1 / 4) 1 |nlHalfDiff wImp|, (hPart1.2 _ (le_refl _)).1⟩
  have hB0 : B₀.card = 2 := by decide
  have hHold2 : ∃ B : Finset (Fin 4), B.card = 2 ∧
      Filter.Tendsto (fun t => conductance (dWit.2 t).kernel B) Filter.atTop (nhds 0) := by
    refine ⟨B₀, hB0, ?_⟩
    have hIntraPos : ∀ S : Finset (Fin 4), S.card = 2 → 0 < intraVol uniformKernel S := by
      intro S hS
      unfold intraVol uniformKernel
      have : ∑ u ∈ S, ∑ v ∈ S, (1 : ℝ) = (S.card : ℝ) * (S.card : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul]
      rw [this, hS]
      norm_num
    have hBasin : nlMean wImp ^ 2 + nlHalfDiff wImp ^ 2 ≤ 1 - (1 / 2 : ℝ) := by
      norm_num [wImp, nlMean, nlHalfDiff]
    have hPriv : wImp 0 ≠ wImp 1 := by norm_num [wImp]
    exact (arbitraryBalancedBipartitionCondenses hB0 uniformKernelSymm uniformKernelNonneg
      (hIntraPos B₀ hB0) (hIntraPos B₀ᶜ (balancedComplCard hB0))
      (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1 / 4)
      hBasin hPriv (by norm_num : (0 : ℝ) < 1) (by norm_num)).2.2.1
  have hHold : GenesisLaw dWit vYes := ⟨hHold1, hHold2⟩
  exact ⟨hInd, ⟨dWit, hHold⟩, hInd.cannotEntail (v := vYes) hHold hNo,
    fun d => paramIndepRefutesClosedCert hInd hYes hNo⟩

end Dao.Alignment.Bridges.WorldCoupledGenesisBridge
