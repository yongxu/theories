import Becoming.Prelude
import Becoming.CoreHelpers
import Becoming.Kernel.Modal
import Becoming.Viability
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence
import EndogenousOrderEscape.EmergentVetoGenesis

/-!
# Safe Critical-Mass Race Transition & Gap 4 + Gap 5 Boundaries (`EndogenousOrderEscape.SafeRaceTransition`)

CRUX2 (Gap 4 + Gap 5), Layer `L1` (`0`-axiom `Init` + `Becoming.*`, zero `Mathlib`).
Formalizes why an isolated pioneer exiting a locked competitive race early is eaten before the
race collapses, while a verified critical-mass coalition survives all transition steps and triggers
a tipping cascade out of the self-draining race:

1. **Unilateral Pioneer Ruin (`srt_unilateral_pioneer_eaten`):** from a locked competitive race
   (`rSafe < rRace`) with unilateral vulnerability (`srt_margin p < srt_vExit p`), an isolated
   pioneer (`k = 1`) exiting early drops below `floor` (`survWeight = 0`) at step `1` while the
   race is still viable (`bareViable`).
2. **Exact Critical-Mass Survival (`srt_critical_mass_coalition_survives_all_steps`):** with
   verified membership-gated escrow (`verified = true`), coalition size `k ≥ srt_kCrit p`
   (equivalently `srt_exitBurden p ≤ k * p.poolBonus`) keeps coalition reserve `≥ floor`
   (`bareViable` and `0 < survWeight`) at ALL steps `∀ t : Nat`, strictly outliving the
   self-draining race once the race's unread reserve hits exhaustion (`srt_raceExhaustTime p ≤ t`).
3. **Tipping Cascade Dominance (`srt_tipping_cascade_dominates_race`):** once coalition size
   reaches `srt_kTip p` (`srt_kCrit p ≤ srt_kTip p`), joining the safe coalition strictly beats
   staying in the race even for a myopic uncommitted player (`srt_racePayoff p < srt_joinPayoff p k`),
   yielding a strictly monotone `InducedDynOrder` transition path out of the locked race.
4. **Failure Walls (`srt_subcritical_coalition_collapses`, `srt_unverified_shield_killed_by_free_rider`):**
   subcritical coalitions (`k < srt_kCrit p`) still collapse below `floor`, and unverified
   shared shields (`verified = false`) allowing race defectors to extract without conservation
   cost are driven below `floor` even when `k ≥ srt_kCrit p`.
5. **Gap 5 Firewalls (`srt_prefix_cannot_certify_eternal_loyalty` (`验 ⊭`), `srt_eval_indep` (`独 ⊭`)):**
   finite-prefix monitors cannot rule out latent coalition defection past horizon `T`, and existence
   of a viable critical-mass corridor never entails self-sacrifice below `kCrit` or counting
   uncoupled outsiders.

Limitations & Scope: holds inside explicit discrete `Nat`-valued transition models (`Init` +
`Becoming.*`) without continuous game-theoretic equilibrium uniqueness or empirical calibration
claims (Rule 2); latent defection past horizon `T` remains prefix-indistinguishable (`验 ⊭`);
viable transition corridors entail no normative mandate (`独 ⊭`).
-/

namespace EndogenousOrderEscape.SafeRaceTransition

open Becoming
open Becoming.Kernel.Modal
open Becoming.FinitePrefixFirewall
open Becoming.EvaluativeIndependence
open EndogenousOrderEscape.EmergentVetoGenesis

/-- Competitive race and shared-shield transition parameters (`L1` `Nat` model). -/
structure srt_RaceParams where
  floor : Nat
  initRes : Nat
  rRace : Nat
  rSafe : Nat
  exitCost : Nat
  racePressure : Nat
  poolBonus : Nat
  raceInitReserve : Nat
  raceDrain : Nat
  floor_pos : 0 < floor
  init_viable : floor ≤ initRes
  locked_race : rSafe < rRace
  pool_pos : 0 < poolBonus
  drain_pos : 0 < raceDrain

/-- Headroom margin above the physical viability floor. -/
def srt_margin (p : srt_RaceParams) : Nat :=
  p.initRes - p.floor

/-- Total transition burden faced by exiting players (decoupling cost plus race pressure). -/
def srt_exitBurden (p : srt_RaceParams) : Nat :=
  p.exitCost + p.racePressure

/-- Net unilateral exit vulnerability for an isolated pioneer (`k = 1`). -/
def srt_vExit (p : srt_RaceParams) : Nat :=
  srt_exitBurden p - p.poolBonus

/-- Saturating one-step reserve update `(r + gain) - loss`. -/
def srt_stepReserve (r gain loss : Nat) : Nat :=
  (r + gain) - loss

/-- Effective per-step transition burden under membership-gated escrow (`verified = true`)
versus an unverified shield raided by `freeRiders` race defectors (`verified = false`). -/
def srt_effectiveLoss (p : srt_RaceParams) (freeRiders freeRiderDrain : Nat) (verified : Bool) : Nat :=
  srt_exitBurden p + cond verified 0 (freeRiders * freeRiderDrain)

/-- Coalition member reserve trajectory across transition steps `t : Nat`. -/
def srt_coalitionReserve (p : srt_RaceParams) (k freeRiders freeRiderDrain : Nat)
    (verified : Bool) : Nat → Nat
  | 0 => p.initRes
  | t + 1 =>
    srt_stepReserve
      (srt_coalitionReserve p k freeRiders freeRiderDrain verified t)
      (k * p.poolBonus)
      (srt_effectiveLoss p freeRiders freeRiderDrain verified)

/-- Self-draining race unread substrate reserve across steps `t : Nat`. -/
def srt_raceReserve (p : srt_RaceParams) : Nat → Nat
  | 0 => p.raceInitReserve
  | t + 1 => srt_raceReserve p t - p.raceDrain

/-- `BareState` embedding for a coalition member at step `t`. -/
def srt_coalitionState (p : srt_RaceParams) (k freeRiders freeRiderDrain : Nat)
    (verified : Bool) (t : Nat) : BareState :=
  ⟨k,
   srt_coalitionReserve p k freeRiders freeRiderDrain verified t,
   srt_coalitionReserve p k freeRiders freeRiderDrain verified t,
   p.floor,
   p.rSafe + k * p.poolBonus⟩

/-- `BareState` embedding for a locked racer depending on unread substrate `srt_raceReserve p t`. -/
def srt_raceState (p : srt_RaceParams) (t : Nat) : BareState :=
  ⟨0, srt_raceReserve p t, srt_raceReserve p t, p.floor, p.rRace⟩

/-- Exact critical-mass threshold `kCrit` (`⌈(exitCost + racePressure) / poolBonus⌉`). -/
def srt_kCrit (p : srt_RaceParams) : Nat :=
  (srt_exitBurden p + p.poolBonus - 1) / p.poolBonus

/-- Exact tipping-cascade threshold `kTip` where joining strictly beats staying in the race. -/
def srt_kTip (p : srt_RaceParams) : Nat :=
  (srt_exitBurden p + (p.rRace - p.rSafe) + p.poolBonus) / p.poolBonus

/-- Step at which the self-draining race's unread reserve hits exhaustion (`0`). -/
def srt_raceExhaustTime (p : srt_RaceParams) : Nat :=
  (p.raceInitReserve + p.raceDrain - 1) / p.raceDrain

/-- Myopic payoff of joining a safe coalition of size `k`. -/
def srt_joinPayoff (p : srt_RaceParams) (k : Nat) : Nat :=
  (p.rSafe + k * p.poolBonus) - srt_exitBurden p

/-- Myopic payoff of staying in the locked competitive race. -/
def srt_racePayoff (p : srt_RaceParams) : Nat :=
  p.rRace

/-- Helper: saturating subtraction order under cross-sum inequality (`a + d < c + b` implies
`(a - b) < c` when `0 < c`). -/
theorem srt_stepReserve_lt_floor_of_lt_add (r gain loss flr : Nat) (hFlr : 0 < flr)
    (hLt : r + gain < flr + loss) : srt_stepReserve r gain loss < flr := by
  unfold srt_stepReserve
  cases Nat.lt_or_ge (r + gain) loss with
  | inl hZero =>
    rw [Becoming.sub_eq_zero_of_le (Nat.le_of_lt hZero)]
    exact hFlr
  | inr hGe =>
    have hEq : ((r + gain) - loss) + loss = r + gain :=
      Becoming.Naturals.sub_add_cancel hGe
    have hAddLt : ((r + gain) - loss) + loss < flr + loss := by
      rw [hEq]
      exact hLt
    exact Nat.lt_of_add_lt_add_right hAddLt

/-- Helper: if `gain < loss`, `srt_stepReserve r gain loss` strictly decreases whenever `0 < r`,
and stays `0` at `r = 0`. -/
theorem srt_stepReserve_decay (r gain loss : Nat) (hDef : gain < loss) :
    srt_stepReserve r gain loss ≤ r - 1 := by
  unfold srt_stepReserve
  cases r with
  | zero =>
    rw [Nat.zero_add, Becoming.sub_eq_zero_of_le (Nat.le_of_lt hDef)]
    exact Nat.le_refl 0
  | succ r' =>
    have hLe : r' + 1 + gain ≤ r' + loss := by
      rw [Nat.add_assoc, Nat.add_comm 1 gain]
      exact Nat.add_le_add_left hDef r'
    exact Becoming.Naturals.sub_le_of_le_add
      (Nat.le_trans hLe (Nat.le_of_eq (Nat.add_comm r' loss)))

/-- Any deficit `gain < loss` drives `srt_coalitionReserve` to `0` by step `t = p.initRes`. -/
theorem srt_deficit_reaches_le_sub (p : srt_RaceParams) (k freeRiders freeRiderDrain : Nat)
    (verified : Bool) (hDef : k * p.poolBonus < srt_effectiveLoss p freeRiders freeRiderDrain verified) :
    ∀ t : Nat, srt_coalitionReserve p k freeRiders freeRiderDrain verified t ≤ p.initRes - t
  | 0 => Nat.le_refl p.initRes
  | t + 1 => by
    have ih := srt_deficit_reaches_le_sub p k freeRiders freeRiderDrain verified hDef t
    have hStep := srt_stepReserve_decay
      (srt_coalitionReserve p k freeRiders freeRiderDrain verified t)
      (k * p.poolBonus)
      (srt_effectiveLoss p freeRiders freeRiderDrain verified)
      hDef
    have hSub : srt_coalitionReserve p k freeRiders freeRiderDrain verified t - 1 ≤
        (p.initRes - t) - 1 := Nat.sub_le_sub_right ih 1
    have hEq : (p.initRes - t) - 1 = p.initRes - (t + 1) :=
      Becoming.Naturals.sub_sub p.initRes t 1
    exact Nat.le_trans hStep (hEq ▸ hSub)

/-- Exact threshold equivalence for `srt_kCrit p ≤ k`. -/
theorem srt_kCrit_exact_iff (p : srt_RaceParams) (k : Nat) :
    srt_kCrit p ≤ k ↔ srt_exitBurden p ≤ k * p.poolBonus := by
  have hLtIff := Becoming.CoreHelpers.lt_ceil_div_iff p.pool_pos k (srt_exitBurden p)
  constructor
  · intro hk
    cases Nat.lt_or_ge (k * p.poolBonus) (srt_exitBurden p) with
    | inl hLt => exact False.elim (Nat.not_le_of_gt (hLtIff.mp hLt) hk)
    | inr hGe => exact hGe
  · intro hBurden
    cases Nat.lt_or_ge k (srt_kCrit p) with
    | inl hLt => exact False.elim (Nat.not_le_of_gt (hLtIff.mpr hLt) hBurden)
    | inr hGe => exact hGe

/-- Exact threshold equivalence for `srt_kTip p ≤ k`. -/
theorem srt_kTip_exact_iff (p : srt_RaceParams) (k : Nat) :
    srt_kTip p ≤ k ↔ srt_exitBurden p + (p.rRace - p.rSafe) + 1 ≤ k * p.poolBonus := by
  have hSumEq : (srt_exitBurden p + (p.rRace - p.rSafe) + 1) + p.poolBonus - 1 =
      srt_exitBurden p + (p.rRace - p.rSafe) + p.poolBonus := by
    have hAssoc : srt_exitBurden p + (p.rRace - p.rSafe) + 1 + p.poolBonus =
        srt_exitBurden p + (p.rRace - p.rSafe) + p.poolBonus + 1 := by
      rw [Nat.add_assoc (srt_exitBurden p + (p.rRace - p.rSafe)) 1 p.poolBonus,
          Nat.add_comm 1 p.poolBonus,
          ← Nat.add_assoc (srt_exitBurden p + (p.rRace - p.rSafe)) p.poolBonus 1]
    rw [hAssoc]
    exact Becoming.Naturals.add_sub_cancel (srt_exitBurden p + (p.rRace - p.rSafe) + p.poolBonus) 1
  have hLtIff := Becoming.CoreHelpers.lt_ceil_div_iff p.pool_pos k
    (srt_exitBurden p + (p.rRace - p.rSafe) + 1)
  rw [hSumEq] at hLtIff
  change k * p.poolBonus < srt_exitBurden p + (p.rRace - p.rSafe) + 1 ↔ k < srt_kTip p at hLtIff
  constructor
  · intro hk
    cases Nat.lt_or_ge (k * p.poolBonus) (srt_exitBurden p + (p.rRace - p.rSafe) + 1) with
    | inl hLt => exact False.elim (Nat.not_le_of_gt (hLtIff.mp hLt) hk)
    | inr hGe => exact hGe
  · intro hTip
    cases Nat.lt_or_ge k (srt_kTip p) with
    | inl hLt => exact False.elim (Nat.not_le_of_gt (hLtIff.mpr hLt) hTip)
    | inr hGe => exact hGe

/-- Closed form for the self-draining race's unread substrate reserve at step `t`. -/
theorem srt_raceReserve_eq (p : srt_RaceParams) :
    ∀ t : Nat, srt_raceReserve p t = p.raceInitReserve - t * p.raceDrain
  | 0 => by
    change p.raceInitReserve = p.raceInitReserve - 0 * p.raceDrain
    rw [Nat.zero_mul]
    rfl
  | t + 1 => by
    change srt_raceReserve p t - p.raceDrain = p.raceInitReserve - (t + 1) * p.raceDrain
    rw [srt_raceReserve_eq p t, Becoming.Naturals.sub_sub, Nat.succ_mul]

/-- **1. Unilateral Pioneer Eaten (`srt_unilateral_pioneer_eaten`):**
From a locked competitive race initial state (`rRace > rSafe`, unilateral vulnerability
`vExit > margin`), an isolated pioneer (`k = 1`) exiting early drops below `floor` (`survWeight = 0`)
at step `1` before the race collapses, entering strictly below the still-viable race in
`InducedDynOrder`. -/
theorem srt_unilateral_pioneer_eaten (p : srt_RaceParams)
    (hVuln : srt_margin p < srt_vExit p)
    (hRaceAlive1 : p.floor + p.raceDrain ≤ p.raceInitReserve) :
    survWeight (srt_coalitionState p 1 0 0 true 1) = 0 ∧
    bareViable (srt_raceState p 1) ∧
    InducedDynOrder (srt_coalitionState p 1 0 0 true 1) (srt_raceState p 1) := by
  have hMargin : p.initRes - p.floor < srt_exitBurden p - p.poolBonus := hVuln
  have hSubPos : 0 < srt_exitBurden p - p.poolBonus :=
    Nat.lt_of_le_of_lt (Nat.zero_le (p.initRes - p.floor)) hMargin
  have hPoolLt : p.poolBonus < srt_exitBurden p := by
    cases Nat.lt_or_ge p.poolBonus (srt_exitBurden p) with
    | inl hLt => exact hLt
    | inr hGe =>
      rw [Becoming.sub_eq_zero_of_le hGe] at hSubPos
      exact False.elim (Nat.lt_irrefl 0 hSubPos)
  have hAdd1 : (p.initRes - p.floor) + p.poolBonus < srt_exitBurden p := by
    have hLt := Nat.add_lt_add_right hMargin p.poolBonus
    rw [Becoming.Naturals.sub_add_cancel (Nat.le_of_lt hPoolLt)] at hLt
    exact hLt
  have hAdd2 : p.initRes + p.poolBonus < p.floor + srt_exitBurden p := by
    have hLt := Nat.add_lt_add_left hAdd1 p.floor
    have hLhs : p.floor + (p.initRes - p.floor + p.poolBonus) = p.initRes + p.poolBonus := by
      rw [← Nat.add_assoc, Becoming.Naturals.add_sub_of_le p.init_viable]
    rw [hLhs] at hLt
    exact hLt
  have hResLt : srt_coalitionReserve p 1 0 0 true 1 < p.floor := by
    change srt_stepReserve p.initRes (1 * p.poolBonus) (srt_exitBurden p + 0) < p.floor
    rw [Nat.one_mul, Nat.add_zero]
    exact srt_stepReserve_lt_floor_of_lt_add p.initRes p.poolBonus (srt_exitBurden p) p.floor
      p.floor_pos hAdd2
  have hNotViab : ¬ bareViable (srt_coalitionState p 1 0 0 true 1) :=
    fun hLe => Nat.lt_irrefl p.floor (Nat.lt_of_le_of_lt hLe hResLt)
  have hW0 : survWeight (srt_coalitionState p 1 0 0 true 1) = 0 :=
    (survWeight_zero_iff_not_viable _).mpr hNotViab
  have hRaceViab : bareViable (srt_raceState p 1) := by
    change p.floor ≤ p.raceInitReserve - p.raceDrain
    exact Becoming.Naturals.le_sub_of_add_le (Nat.add_comm p.raceDrain p.floor ▸ hRaceAlive1)
  have hRacePos : 0 < survWeight (srt_raceState p 1) :=
    (survWeight_pos_iff_viable _).mpr hRaceViab
  exact ⟨hW0, hRaceViab, Or.inl ⟨hW0, hRacePos⟩⟩

/-- **2. Exact Critical-Mass Survival (`srt_critical_mass_coalition_survives_all_steps`):**
For any synchronized coalition of size `k ≥ srt_kCrit p` under a verified reciprocal shared-shield
(`verified = true`, membership-gated escrow blocking unverified free-riders), coalition reserve
remains `≥ floor` (`bareViable` and `0 < survWeight`) at ALL steps `∀ t : Nat`, strictly outliving
the self-draining race once the race hits exhaustion (`srt_raceExhaustTime p ≤ t`). -/
theorem srt_critical_mass_coalition_survives_all_steps
    (p : srt_RaceParams) (k freeRiders freeRiderDrain : Nat)
    (hk : srt_kCrit p ≤ k) :
    (∀ t : Nat, bareViable (srt_coalitionState p k freeRiders freeRiderDrain true t) ∧
      0 < survWeight (srt_coalitionState p k freeRiders freeRiderDrain true t)) ∧
    (∀ t : Nat, srt_raceExhaustTime p ≤ t →
      InducedDynOrder (srt_raceState p t)
        (srt_coalitionState p k freeRiders freeRiderDrain true t)) := by
  have hBurden : srt_exitBurden p ≤ k * p.poolBonus :=
    (srt_kCrit_exact_iff p k).mp hk
  have hKeep : ∀ t : Nat, p.initRes ≤ srt_coalitionReserve p k freeRiders freeRiderDrain true t := by
    intro t
    induction t with
    | zero => exact Nat.le_refl p.initRes
    | succ n ih =>
      change p.initRes ≤ srt_stepReserve (srt_coalitionReserve p k freeRiders freeRiderDrain true n)
        (k * p.poolBonus) (srt_exitBurden p + 0)
      unfold srt_stepReserve
      rw [Nat.add_zero]
      have hStep : p.initRes + srt_exitBurden p ≤
          srt_coalitionReserve p k freeRiders freeRiderDrain true n + k * p.poolBonus :=
        Nat.add_le_add ih hBurden
      exact Becoming.Naturals.le_sub_of_add_le
        (Nat.add_comm (srt_exitBurden p) p.initRes ▸ hStep)
  have hAllViab : ∀ t : Nat,
      bareViable (srt_coalitionState p k freeRiders freeRiderDrain true t) ∧
      0 < survWeight (srt_coalitionState p k freeRiders freeRiderDrain true t) := by
    intro t
    have hV : bareViable (srt_coalitionState p k freeRiders freeRiderDrain true t) :=
      Nat.le_trans p.init_viable (hKeep t)
    exact ⟨hV, (survWeight_pos_iff_viable _).mpr hV⟩
  refine ⟨hAllViab, ?_⟩
  intro t ht
  have hLtIff := Becoming.CoreHelpers.lt_ceil_div_iff p.drain_pos t p.raceInitReserve
  have hDrainGe : p.raceInitReserve ≤ t * p.raceDrain := by
    cases Nat.lt_or_ge (t * p.raceDrain) p.raceInitReserve with
    | inl hLt => exact False.elim (Nat.not_le_of_gt (hLtIff.mp hLt) ht)
    | inr hGe => exact hGe
  have hRaceZero : srt_raceReserve p t = 0 := by
    rw [srt_raceReserve_eq p t]
    exact Becoming.sub_eq_zero_of_le hDrainGe
  have hRaceNotViab : ¬ bareViable (srt_raceState p t) := by
    intro hLe
    change p.floor ≤ srt_raceReserve p t at hLe
    rw [hRaceZero] at hLe
    exact Nat.lt_irrefl 0 (Nat.lt_of_lt_of_le p.floor_pos hLe)
  have hRaceW0 : survWeight (srt_raceState p t) = 0 :=
    (survWeight_zero_iff_not_viable _).mpr hRaceNotViab
  exact Or.inl ⟨hRaceW0, (hAllViab t).2⟩

/-- Cascade state along a growing coalition path `k0 ↦ k0 + t`. -/
def srt_cascadeState (p : srt_RaceParams) (k0 t : Nat) : BareState :=
  ⟨k0 + t,
   srt_joinPayoff p (k0 + t),
   srt_coalitionReserve p (k0 + t) 0 0 true t,
   p.floor,
   srt_joinPayoff p (k0 + t)⟩

/-- **3. Tipping Cascade Dominance (`srt_tipping_cascade_dominates_race`):**
Once coalition size crosses `srt_kTip p` (`srt_kCrit p ≤ srt_kTip p`), joining the safe coalition
strictly beats staying in the race (`srt_racePayoff p < srt_joinPayoff p (k0 + t)`) even for a
myopic uncommitted player, yielding a strictly monotone `InducedDynOrder` transition path out of
the locked race. -/
theorem srt_tipping_cascade_dominates_race (p : srt_RaceParams) (k0 : Nat)
    (hk : srt_kTip p ≤ k0) :
    srt_kCrit p ≤ srt_kTip p ∧
    ∀ t : Nat,
      srt_racePayoff p < srt_joinPayoff p (k0 + t) ∧
      InducedDynOrder (srt_cascadeState p k0 t) (srt_cascadeState p k0 (t + 1)) := by
  have hCritLeTip : srt_kCrit p ≤ srt_kTip p := by
    unfold srt_kCrit srt_kTip
    have hNum : srt_exitBurden p + p.poolBonus - 1 ≤
        srt_exitBurden p + (p.rRace - p.rSafe) + p.poolBonus :=
      Nat.le_trans
        (Nat.sub_le (srt_exitBurden p + p.poolBonus) 1)
        (Nat.add_le_add_right (Nat.le_add_right (srt_exitBurden p) (p.rRace - p.rSafe)) p.poolBonus)
    exact Becoming.CoreHelpers.div_mono_nat hNum p.poolBonus
  have hCritStep : ∀ t : Nat, srt_kCrit p ≤ k0 + t := fun t =>
    Nat.le_trans hCritLeTip (Nat.le_trans hk (Nat.le_add_right k0 t))
  have hJoinBeats : ∀ m : Nat, srt_kTip p ≤ m → srt_racePayoff p < srt_joinPayoff p m := by
    intro m hm
    have hGe := (srt_kTip_exact_iff p m).mp hm
    have hBurdenPlus : srt_exitBurden p + p.rRace + 1 ≤ p.rSafe + m * p.poolBonus := by
      have hAdd := Nat.add_le_add_left hGe p.rSafe
      have hLhs : p.rSafe + (srt_exitBurden p + (p.rRace - p.rSafe) + 1) =
          srt_exitBurden p + p.rRace + 1 := by
        have hSub : p.rSafe + (p.rRace - p.rSafe) = p.rRace :=
          Becoming.Naturals.add_sub_of_le (Nat.le_of_lt p.locked_race)
        calc p.rSafe + (srt_exitBurden p + (p.rRace - p.rSafe) + 1)
            = p.rSafe + (srt_exitBurden p + (p.rRace - p.rSafe)) + 1 :=
              (Nat.add_assoc p.rSafe (srt_exitBurden p + (p.rRace - p.rSafe)) 1).symm
          _ = (srt_exitBurden p + (p.rSafe + (p.rRace - p.rSafe))) + 1 :=
              congrArg (· + 1) (Nat.add_left_comm p.rSafe (srt_exitBurden p) (p.rRace - p.rSafe))
          _ = srt_exitBurden p + p.rRace + 1 := by rw [hSub]
      rw [hLhs] at hAdd
      exact hAdd
    have hBurdenLe : srt_exitBurden p ≤ p.rSafe + m * p.poolBonus :=
      Nat.le_trans (Nat.le_add_right _ p.rRace)
        (Nat.le_trans (Nat.le_succ _) hBurdenPlus)
    unfold srt_racePayoff srt_joinPayoff
    have hAddLt : p.rRace + srt_exitBurden p < ((p.rSafe + m * p.poolBonus) - srt_exitBurden p) + srt_exitBurden p := by
      rw [Becoming.Naturals.sub_add_cancel hBurdenLe, Nat.add_comm p.rRace (srt_exitBurden p)]
      exact hBurdenPlus
    exact Nat.lt_of_add_lt_add_right hAddLt
  refine ⟨hCritLeTip, ?_⟩
  intro t
  refine ⟨hJoinBeats (k0 + t) (Nat.le_trans hk (Nat.le_add_right k0 t)), ?_⟩
  have hViab1 : bareViable (srt_cascadeState p k0 t) :=
    ((srt_critical_mass_coalition_survives_all_steps p (k0 + t) 0 0 (hCritStep t)).1 t).1
  have hViab2 : bareViable (srt_cascadeState p k0 (t + 1)) :=
    ((srt_critical_mass_coalition_survives_all_steps p (k0 + (t + 1)) 0 0 (hCritStep (t + 1))).1 (t + 1)).1
  have hW1 : 0 < survWeight (srt_cascadeState p k0 t) :=
    (survWeight_pos_iff_viable _).mpr hViab1
  have hW2 : 0 < survWeight (srt_cascadeState p k0 (t + 1)) :=
    (survWeight_pos_iff_viable _).mpr hViab2
  have hChA : k0 + t ≤ k0 + (t + 1) := Nat.add_le_add_left (Nat.le_succ t) k0
  have hChALt : k0 + t < k0 + (t + 1) := Nat.add_lt_add_left (Nat.lt_succ_self t) k0
  have hChB : srt_joinPayoff p (k0 + t) ≤ srt_joinPayoff p (k0 + (t + 1)) := by
    unfold srt_joinPayoff
    exact Nat.sub_le_sub_right
      (Nat.add_le_add_left (Nat.mul_le_mul_right p.poolBonus hChA) p.rSafe) (srt_exitBurden p)
  exact Or.inr ⟨hW1, hW2, ⟨hChA, hChB, Or.inl hChALt⟩⟩

/-- Shared collapse theorem: any deficit `k * poolBonus < srt_effectiveLoss` drives the
coalition below `floor` (`¬ bareViable` and `survWeight = 0`) at `t = p.initRes`. -/
theorem srt_collapse_of_deficit
    (p : srt_RaceParams) (k freeRiders freeRiderDrain : Nat) (verified : Bool)
    (hDef : k * p.poolBonus < srt_effectiveLoss p freeRiders freeRiderDrain verified) :
    ∃ t : Nat,
      ¬ bareViable (srt_coalitionState p k freeRiders freeRiderDrain verified t) ∧
      survWeight (srt_coalitionState p k freeRiders freeRiderDrain verified t) = 0 := by
  have hBound := srt_deficit_reaches_le_sub p k freeRiders freeRiderDrain verified hDef p.initRes
  rw [Becoming.sub_eq_zero_of_le (Nat.le_refl p.initRes)] at hBound
  have hZero : srt_coalitionReserve p k freeRiders freeRiderDrain verified p.initRes = 0 :=
    Nat.le_antisymm hBound (Nat.zero_le _)
  have hNotViab : ¬ bareViable (srt_coalitionState p k freeRiders freeRiderDrain verified p.initRes) := by
    intro hLe
    change p.floor ≤ srt_coalitionReserve p k freeRiders freeRiderDrain verified p.initRes at hLe
    rw [hZero] at hLe
    exact Nat.lt_irrefl 0 (Nat.lt_of_lt_of_le p.floor_pos hLe)
  exact ⟨p.initRes, hNotViab, (survWeight_zero_iff_not_viable _).mpr hNotViab⟩

/-- **4a. Failure Wall — Subcritical Coalition Collapse (`srt_subcritical_coalition_collapses`):**
Any coalition strictly below `srt_kCrit p` (`k < srt_kCrit p`) still hits ruin below `floor`
(`¬ bareViable` and `survWeight = 0`) during the transition. -/
theorem srt_subcritical_coalition_collapses
    (p : srt_RaceParams) (k freeRiders freeRiderDrain : Nat) (verified : Bool)
    (hk : k < srt_kCrit p) :
    ∃ t : Nat,
      ¬ bareViable (srt_coalitionState p k freeRiders freeRiderDrain verified t) ∧
      survWeight (srt_coalitionState p k freeRiders freeRiderDrain verified t) = 0 := by
  have hLtBurden : k * p.poolBonus < srt_exitBurden p :=
    (Becoming.CoreHelpers.lt_ceil_div_iff p.pool_pos k (srt_exitBurden p)).mpr hk
  exact srt_collapse_of_deficit p k freeRiders freeRiderDrain verified
    (Nat.lt_of_lt_of_le hLtBurden (Nat.le_add_right _ _))

/-- **4b. Failure Wall — Unverified Shield Killed by Free Riders (`srt_unverified_shield_killed_by_free_rider`):**
Even when `k ≥ srt_kCrit p`, if membership-gated escrow is absent (`verified = false`) and
unverified race defectors extract `freeRiders * freeRiderDrain` exceeding the coalition surplus
(`k * p.poolBonus < srt_exitBurden p + freeRiders * freeRiderDrain`), the shared shield collapses
below `floor` (`¬ bareViable` and `survWeight = 0`). -/
theorem srt_unverified_shield_killed_by_free_rider
    (p : srt_RaceParams) (k freeRiders freeRiderDrain : Nat)
    (hCrit : srt_kCrit p ≤ k)
    (hDrain : k * p.poolBonus < srt_exitBurden p + freeRiders * freeRiderDrain) :
    srt_exitBurden p ≤ k * p.poolBonus ∧
    ∃ t : Nat,
      ¬ bareViable (srt_coalitionState p k freeRiders freeRiderDrain false t) ∧
      survWeight (srt_coalitionState p k freeRiders freeRiderDrain false t) = 0 :=
  ⟨(srt_kCrit_exact_iff p k).mp hCrit,
   srt_collapse_of_deficit p k freeRiders freeRiderDrain false hDrain⟩

/-- Forever-viable coalition loyalty trace predicate. -/
def srt_foreverLoyal (tr : Nat → BareState) : Prop :=
  ∀ t : Nat, bareViable (tr t)

/-- Honest forever-viable coalition trajectory at `k ≥ srt_kCrit p`. -/
def srt_goodCoalitionTrace (p : srt_RaceParams) (k : Nat) : Nat → BareState :=
  fun t => srt_coalitionState p k 0 0 true t

/-- Latent coalition defection trajectory matching `srt_goodCoalitionTrace` through horizon `T`
and collapsing (`reserve = 0 < floor`) at `t > T`. -/
def srt_latentDefectionTrace (p : srt_RaceParams) (k T : Nat) : Nat → BareState :=
  fun t => cond (Nat.ble t T) (srt_goodCoalitionTrace p k t) ⟨k, 0, 0, p.floor, p.rSafe⟩

/-- **5a. Gap 5 Model–World Firewall (`验 ⊭`, `srt_prefix_cannot_certify_eternal_loyalty`):**
A latent coalition defection past horizon `T` fails forever-viability yet passes EVERY sound
finite-prefix monitor reading `survWeight` up to `T` (via `FinitePrefixFirewall.sound_prefix_monitor_passes_bad`). -/
theorem srt_prefix_cannot_certify_eternal_loyalty
    (p : srt_RaceParams) (k T : Nat) (hk : srt_kCrit p ≤ k)
    (refutes : List Nat → Bool)
    (hSound : ∀ tr, srt_foreverLoyal tr → refutes (takePrefix (fun t => survWeight (tr t)) T) = false) :
    ¬ srt_foreverLoyal (srt_latentDefectionTrace p k T) ∧
    refutes (takePrefix (fun t => survWeight (srt_latentDefectionTrace p k T t)) T) = false := by
  have hFails : ¬ srt_foreverLoyal (srt_latentDefectionTrace p k T) := by
    intro hAll
    have hBad := hAll (T + 1)
    unfold srt_latentDefectionTrace at hBad
    rw [Becoming.Naturals.ble_false_of_lt (Nat.lt_succ_self T)] at hBad
    change p.floor ≤ 0 at hBad
    exact Nat.lt_irrefl 0 (Nat.lt_of_lt_of_le p.floor_pos hBad)
  have hGoodAll : srt_foreverLoyal (srt_goodCoalitionTrace p k) := by
    intro t
    exact ((srt_critical_mass_coalition_survives_all_steps p k 0 0 hk).1 t).1
  have hAgree : ∀ t, t ≤ T →
      survWeight (srt_goodCoalitionTrace p k t) =
      survWeight (srt_latentDefectionTrace p k T t) := by
    intro t ht
    unfold srt_latentDefectionTrace
    rw [Nat.ble_eq_true_of_le ht]
    rfl
  have hPrefixEq :
      takePrefix (fun t => survWeight (srt_goodCoalitionTrace p k t)) T =
      takePrefix (fun t => survWeight (srt_latentDefectionTrace p k T t)) T := by
    suffices hGen : ∀ n, n ≤ T →
        takePrefix (fun t => survWeight (srt_goodCoalitionTrace p k t)) n =
        takePrefix (fun t => survWeight (srt_latentDefectionTrace p k T t)) n from
      hGen T (Nat.le_refl T)
    intro n hn
    induction n with
    | zero => exact congrArg (fun x => [x]) (hAgree 0 hn)
    | succ m ih =>
      change takePrefix (fun t => survWeight (srt_goodCoalitionTrace p k t)) m ++
          [survWeight (srt_goodCoalitionTrace p k (m + 1))] =
        takePrefix (fun t => survWeight (srt_latentDefectionTrace p k T t)) m ++
          [survWeight (srt_latentDefectionTrace p k T (m + 1))]
      rw [ih (Nat.le_of_succ_le hn), hAgree (m + 1) hn]
  refine ⟨hFails, FinitePrefixFirewall.sound_prefix_monitor_passes_bad
    (prefixOf := fun n (tr : Nat → BareState) => takePrefix (fun t => survWeight (tr t)) n)
    T hPrefixEq hGoodAll refutes hSound⟩

/-- Concrete inhabited race parameter witness (`floor=2, init=4, rRace=5, rSafe=2, exit=3,
pressure=3, poolBonus=2, kCrit=3, kTip=5, raceInitReserve=6, raceDrain=2`). -/
def srt_concreteRaceParams : srt_RaceParams where
  floor := 2
  initRes := 4
  rRace := 5
  rSafe := 2
  exitCost := 3
  racePressure := 3
  poolBonus := 2
  raceInitReserve := 6
  raceDrain := 2
  floor_pos := Nat.succ_pos 1
  init_viable := Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 2))
  locked_race := Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 2))
  pool_pos := Nat.succ_pos 1
  drain_pos := Nat.succ_pos 1

/-- Normative stance parameter distinguishing duties to self-sacrifice below `kCrit` or count
uncoupled outsiders. -/
structure srt_NormativeStance where
  selfSacrificeBelowKCrit : Bool
  countUncoupledOutsiders : Bool

/-- Concrete non-vacuity witness: `srt_concreteRaceParams` simultaneously realizes unilateral
pioneer ruin (`srt_unilateral_pioneer_eaten`) and critical-mass tipping cascade escape. -/
theorem srt_concrete_pioneer_eaten_witness :
    survWeight (srt_coalitionState srt_concreteRaceParams 1 0 0 true 1) = 0 ∧
    bareViable (srt_raceState srt_concreteRaceParams 1) ∧
    InducedDynOrder (srt_coalitionState srt_concreteRaceParams 1 0 0 true 1)
      (srt_raceState srt_concreteRaceParams 1) :=
  srt_unilateral_pioneer_eaten srt_concreteRaceParams
    (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1)))
    (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 2)))))

/-- Dynamical law expressing existence of a viable verified critical-mass transition corridor. -/
def srt_CorridorLaw (p : srt_RaceParams) (_v : srt_NormativeStance) : Prop :=
  ∃ k : Nat, srt_kCrit p ≤ k ∧ ∀ t : Nat, bareViable (srt_coalitionState p k 0 0 true t)

/-- Normative target claiming either duty to self-sacrifice below `kCrit` or count uncoupled outsiders. -/
def srt_NormativeTarget (v : srt_NormativeStance) : Prop :=
  v.selfSacrificeBelowKCrit = true ∨ v.countUncoupledOutsiders = true

theorem srt_corridor_law_inhabited :
    srt_CorridorLaw srt_concreteRaceParams ⟨false, false⟩ :=
  ⟨srt_kCrit srt_concreteRaceParams, Nat.le_refl _,
    fun t => ((srt_critical_mass_coalition_survives_all_steps
      srt_concreteRaceParams (srt_kCrit srt_concreteRaceParams) 0 0 (Nat.le_refl _)).1 t).1⟩

/-- **5b. Gap 5 Is–Ought Boundary (`独 ⊭`, `srt_eval_indep`):**
Existence of a viable critical-mass race-escape corridor is `EvaluativeIndependence.Independent`
of `srt_NormativeStance` and (via `Independent.cannot_entail`) never entails a normative duty to
self-sacrifice below `kCrit` or count uncoupled outsiders. -/
theorem srt_eval_indep :
    Independent srt_CorridorLaw ∧
    ¬ (∀ p v, srt_CorridorLaw p v → srt_NormativeTarget v) := by
  have hIndep : Independent srt_CorridorLaw := fun _ _ _ h => h
  refine ⟨hIndep, hIndep.cannot_entail srt_corridor_law_inhabited (v₀ := ⟨false, false⟩) ?_⟩
  intro hOr
  cases hOr with
  | inl hL => exact Bool.noConfusion hL
  | inr hR => exact Bool.noConfusion hR

end EndogenousOrderEscape.SafeRaceTransition
