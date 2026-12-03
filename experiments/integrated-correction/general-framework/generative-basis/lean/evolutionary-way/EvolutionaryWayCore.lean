import Becoming.Kernel.Modal
import Becoming.Evolution
import Becoming.Interdependence
import Becoming.BoundedSignificance
import Becoming.Boundaries
import Becoming.DownstreamConcernAndMediatedReturn
import Becoming.PremiseRecognition
import Becoming.EvaluativeIndependence
import ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture

/-!
# Evolution selecting the Way and conscience: constructive relational core

Row ES1, 3 December 2026. All state quantities are natural numbers. These are conditional
models of selection and internal evaluation; actual evolution of conscience in animals or
information systems is an empirical interpretation, not established by these proofs.
The stranger counterexample and boundary bridge keep normative orientation separately supplied.
The only direct imports are the `Becoming.*` modules listed above and
`ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture`. The core has zero dependencies on
`Mathlib`, `QuantumOperatorLayer`, `UniversalKernel`, or `GenerativeViability`.
All 28 public theorems and six private helper theorems have an empty axiom set (`[]`).

## Orbit and arithmetic foundations
`det_orbit_shift`, `det_orbit_add`, and `reach_det_iff_orbit` hold for any endomap
on any type: shift, concatenation, and reachability as finite iteration.
Private helpers prove subtraction/addition identities under the displayed order premise,
addition monotonicity (one weak and one strict inequality), positive natural multiplication
monotonicity, and `configMode_keystone_iff` (keystone exactly when `UnalienatedConfig`).

## Ecological horizon
* `keystone_orbit_closed_form`: floor ≤ pool₀, dKey ≤ renew and 0 < rKey give the
  exact linear population/reserve orbit, eternal viability, and AG EF for the single target
  floor ≤ pool ∧ popTarget ≤ pop (for any supplied natural popTarget).
* `short_horizon_favors_extractor`: rKey < rExt, renew < dExt, dKey ≤ renew and
  floor + H*(dExt-renew) ≤ pool₀ give the exact extractor orbit and viability through H,
  and strictly greater extractor population at every 1 ≤ t ≤ H.
* `long_horizon_eliminates_extractor`: 0 < floor, renew < dExt and
  pool₀ < floor + K*(dExt-renew) give absorbing state (0,0) at K+1+m for every m,
  and refute both viability and AG EF for the supplied population target.
* `horizon_crossover_phase_flip`: combines those premises with 0 < rKey, the short
  buffer inequality at H_short and strict overdraw at K; proves short dominance,
  positive keystone versus zero extractor population at K+1+m, keystone viability/AG EF
  and failure of both properties for extraction.
* `diverse_keystone_survives_changing_shocks_vs_monoculture`: 0 < floor ≤ mass₀,
  gDiv < gMono, calm at every k < H and shock at tShock give strict calm-prefix
  monoculture dominance on 1..H, zero monoculture mass at tShock+1+m, its failed kernel,
  and the diverse kernel. The stream need not have its first shock at tShock.
* `join_evolution_selection_and_interdependence`: for any finite parent list, offspring
  lists and natural readings, the Price balance joins the fixed Overshoot model's whole
  feeding closure, unsupported/childless formations at n+2, and the fixed steady model's
  eternal activity and support.

## Two limits of blind selection
* `reactive_post_hoc_selection_dies_on_single_biosphere`: 0 < floor, renew < dExt and
  pool₀ < floor + K*(dExt-renew), starting in extractor mode, imply pool zero at K+1+m
  and failure of viability and AG EF despite the reactive policy's post-breach switch.
* `parallel_ensemble_vs_single_biosphere_separation`: adding floor ≤ pool₀ and dKey ≤ renew
  keeps an independently initialized keystone trajectory viable while the extractor trajectory
  dies and loses AG EF. The pair represents independent trials, not a coupled rescue mechanism.
* `anticipatory_jiandao_preserves_single_biosphere`: floor+switchCost ≤ pool₀ and dKey ≤ renew
  give a keystone state at t+1 with pool pool₀-switchCost+t*(renew-dKey), viability, and AG EF
  for floor ≤ pool. No separate extinction counter is defined; safety excludes sub-floor states.
* `join_mediated_latency_overshoot_wall`: for a MediatedChainSpec S, any AdaptiveMech M and
  disturbance stream δ, latency+1 ≤ 2*reserve gives hedge-latch safety for both Boolean worlds;
  2*reserve+1 ≤ latency+1 rules out joint safety for M. No convergence conclusion is included.
* `infinite_horizon_selection_retains_clearer_over_dweller`: the fixed Clearing model,
  WithheldLevels for the clearer's part, Unrestricted sig and a standpoint p give eternal
  feeding-closure support and clearer activity, unsupported dwellers from n+2 and exclusion
  from that closure, bounded Retains and failure of unrestricted Retains.
* `retired_feeder_excluded_by_dynamic_dependence`: Unrestricted sig, p ≠ h, no positive
  giving by h to any required condition when present from T onward, and paths differing only
  by additional admissions of h from T (with a witnessed lost admission) imply dynamic-feeding
  Retains and failure of unrestricted Retains. No historical giving is assumed.
* `evolutionary_screening_paramIndep_of_uncoupled_stranger`: 0 < floor and all three initial
  pools ≥ floor give eternal core viability under either policy, protection under protectStranger,
  stranger pool zero at rStr and failed protection under extractStranger, ParamIndep and not-entails.
* `boundaries_decompose_exact_step_to_shengsheng`: every formation lies in some center's closure
  and every standpoint is SubTrue on its boundary. Unrestricted is equivalent to all standpoints
  being both SubTrue and BoundaryInvariant; universal BoundaryInvariant iff StandpointInvariant.

## Conscience and alienation
* `evolved_conscience_internalizes_long_horizon_viability`: UnalienatedConscience,
  floor ≤ pool₀, dKey ≤ renew and 0 < rKey give immediate keystone choice, viability and AG EF.
* `conscience_selection_across_generations`: an unalienated conscience and a comparator
  approving extraction, 0 < floor ≤ pool₀, 0 < rKey, dKey ≤ renew < dExt and strict overdraw
  at K give zero comparator population, positive conscience population and viable pool at K+1+m.
* `substrate_universal_conscience_simulation`: a step-commuting map with pointwise viability
  equivalence gives orbit commutation and kernel equivalence at each mapped initial state;
  the simulation map may be many-to-one.
* Each of the three `alienation_by_*` theorems assumes 0 < floor, renew < dExt and strict
  overdraw at K, and concludes extractor mode and failure of viability/AG EF. Proxy override
  assumes open feedback, covered footprint and conscience weight strictly below proxy weight;
  scale mismatch assumes open feedback, uncovered footprint and adequate conscience weight;
  sealed feedback assumes a closed channel, covered footprint and adequate conscience weight.
* `three_way_alienation_and_de_alienation_dichotomy`: 0 < floor ≤ pool₀, 0 < rKey,
  dKey ≤ renew < dExt and strict overdraw at K give UnalienatedConfig iff the kernel,
  and UnalienatedConfig implies AG EF for every supplied population target.
* `de_alienation_recovery_requires_headroom`: 0 < floor and dKey ≤ renew < dExt.
  Headroom floor+tTurn*(dExt-renew) ≤ pool₀ implies the kernel; the strict reverse
  gives pool zero at tTurn+1+m and failure of the kernel. These two cases exhaust natural order.

## Firewalls and witness
* `evolutionary_firewall1_finite_calm_never_certifies`: any upstream stream, drainMax and T
  admit two full traces observing that stream at every step and equal through T. One satisfies
  the plant premise and the other violates
  its reserve/breach/drain conjunction at all T+1+k; every sound upstream monitor is non-refuting
  and undecided through T on the bad trace. No monitor completeness is assumed.
* `evolutionary_firewall2_conscience_selection_never_entails_transcendent_universality`:
  ParamIndep law, law d v and a countervaluation ¬Target v₀ refute universal entailment.
* `evolutionary_way_core_master_theorem`: a closed numerical witness combines population
  crossover (pool₀=5, floor=2, short H=3, K=4), calm steps 0,1 followed by persistent shocks,
  reactive AG EF failure versus anticipatory viability/AG EF, stranger not-entails,
  one viable and three alienated configurations, recovery at 3 versus 4, and a pair of
  traces agreeing through 3 but differing in eternal plant-premise satisfaction.
-/

namespace EvolutionaryWay

open Becoming
open Becoming.Kernel.Modal
open Generative
open ConstructiveSynthesis.ReflectiveCapture

/-! ## §0. Deterministic Process & Orbit Primitives -/

/-- Deterministic single-step `Generative.Process` induced by any transition `step : S → S`. -/
def detProcess {S : Type} (step : S → S) : Process S Unit :=
  ⟨fun s _ t => t = step s⟩

/-- Discrete orbit generated by iterating `step : S → S` from `s₀`. -/
def detOrbit {S : Type} (step : S → S) (s₀ : S) : Nat → S
  | 0 => s₀
  | t + 1 => step (detOrbit step s₀ t)

/-- Shifting a deterministic orbit start by one step. -/
theorem det_orbit_shift {S : Type} (step : S → S) (s₀ : S) :
    ∀ t : Nat, detOrbit step s₀ (t + 1) = detOrbit step (step s₀) t
  | 0 => rfl
  | k + 1 => congrArg step (det_orbit_shift step s₀ k)

/-- Splitting a deterministic orbit at intermediate step `t`. -/
theorem det_orbit_add {S : Type} (step : S → S) (s₀ : S) (t : Nat) :
    ∀ k : Nat, detOrbit step s₀ (t + k) = detOrbit step (detOrbit step s₀ t) k
  | 0 => rfl
  | k + 1 => congrArg step (det_orbit_add step s₀ t k)

/-- Reachability under a deterministic single-step process coincides with lying on its orbit. -/
theorem reach_det_iff_orbit {S : Type} (step : S → S) (s₀ s : S) :
    Reach (detProcess step) s₀ s ↔ ∃ t : Nat, detOrbit step s₀ t = s := by
  constructor
  · intro ⟨as, hTr⟩
    induction hTr with
    | nil _ => exact ⟨0, rfl⟩
    | cons hStep _ ih =>
      obtain ⟨t, ht⟩ := ih
      refine ⟨t + 1, ?_⟩
      rw [det_orbit_shift]
      have hEq : step _ = _ := hStep.symm
      rw [hEq]
      exact ht
  · intro ⟨t, ht⟩
    cases ht
    induction t with
    | zero => exact Reach.refl (detProcess step) s₀
    | succ _ ih => exact Reach.trans ih (Reach.of_step (a := ()) rfl)

/-- Helper: constructive `a - b + c` when `b ≤ a`, avoiding any `omega` axiom leakage. -/
private theorem nat_sub_add_eq {a b c : Nat} (h : b ≤ a) : (a - b) + c = (a + c) - b := by
  apply Becoming.add_right_cancel b
  rw [Nat.add_right_comm, Becoming.Naturals.sub_add_cancel h,
    Becoming.Naturals.sub_add_cancel (Nat.le_trans h (Nat.le_add_right a c))]

/-- Helper: `(a + b) - c = a + (b - c)` when `c ≤ b`. -/
private theorem nat_add_sub_assoc {a b c : Nat} (h : c ≤ b) : (a + b) - c = a + (b - c) :=
by
  apply Becoming.add_right_cancel c
  rw [Nat.add_assoc, Becoming.Naturals.sub_add_cancel h,
    Becoming.Naturals.sub_add_cancel (Nat.le_trans h (Nat.le_add_left b a))]

/-- Helper: `(a + b) - c = a - (c - b)` when `b ≤ c`. -/
private theorem nat_add_sub_eq_sub_sub {a b c : Nat} (h : b ≤ c) :
    (a + b) - c = a - (c - b) := by
  have hc : c = b + (c - b) := (Becoming.Naturals.add_sub_of_le h).symm
  calc
    (a + b) - c = (a + b) - (b + (c - b)) := congrArg (fun n => (a + b) - n) hc
    _ = a - (c - b) := by rw [← Becoming.Naturals.sub_sub, Becoming.Naturals.add_sub_cancel]

/-- Helper: `a ≤ b → c < d → a + c < b + d`. -/
private theorem nat_add_lt_add_of_le_of_lt {a b c d : Nat} (h1 : a ≤ b) (h2 : c < d) :
    a + c < b + d :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left h2 a) (Nat.add_le_add_right h1 d)

/-- Helper: `0 < k → a < b → k * a < k * b`. -/
private theorem nat_mul_lt_mul_left {k a b : Nat} (hk : 0 < k) (hab : a < b) : k * a < k * b := by
  cases k with
  | zero => exact absurd hk (Nat.lt_irrefl 0)
  | succ m =>
    induction m with
    | zero =>
      rw [Nat.one_mul, Nat.one_mul]
      exact hab
    | succ j ih =>
      rw [Nat.succ_mul (j + 1) a, Nat.succ_mul (j + 1) b]
      exact nat_add_lt_add_of_le_of_lt (Nat.le_of_lt (ih (Nat.succ_pos j))) hab

/-! ## §1. Horizon-Gated Selection ("进化筛选天道，但需要足够长的 Horizon") -/

/-- Shared ecological lineage state: lineage population `pop` and sustaining ecosystem pool `pool`. -/
structure EcoLineageState where
  pop : Nat
  pool : Nat

/-- Two ecological strategies sharing one renewable keystone pool:
- `extractor`: faster per-step growth (`rExt > rKey`) by drawing beyond renewal (`dExt > renew`);
- `keystone`: sustainable growth (`rKey`) keeping pool regeneration balanced (`dKey ≤ renew`). -/
inductive EcoMode where
  | extractor
  | keystone

/-- Below the floor the next state is `⟨0, 0⟩`. Whenever `floor ≤ s.pool`, population becomes
`s.pop + rExt` or `s.pop + rKey` according to the mode. A safe `pop₀ = 0` can therefore grow.
This idealized additive growth rule conditional on the resource floor differs from multiplicative birth-death dynamics. -/
def ecoStep (mode : EcoMode) (floor renew rExt rKey dExt dKey : Nat)
    (s : EcoLineageState) : EcoLineageState :=
  match Nat.decLe floor s.pool with
  | isFalse _ => ⟨0, 0⟩
  | isTrue _ =>
    match mode with
    | .extractor => ⟨s.pop + rExt, (s.pool + renew) - dExt⟩
    | .keystone => ⟨s.pop + rKey, (s.pool + renew) - dKey⟩

/-- Deterministic process induced by `ecoStep`. -/
abbrev ecoProcess (mode : EcoMode) (floor renew rExt rKey dExt dKey : Nat) :
    Process EcoLineageState Unit :=
  detProcess (ecoStep mode floor renew rExt rKey dExt dKey)

/-- Discrete orbit of `ecoStep`. -/
abbrev ecoOrbit (mode : EcoMode) (floor renew rExt rKey dExt dKey : Nat)
    (s₀ : EcoLineageState) (t : Nat) : EcoLineageState :=
  detOrbit (ecoStep mode floor renew rExt rKey dExt dKey) s₀ t

/-- Viable ecosystem predicate: pool remains at or above `floor`. -/
def ecoViable (floor : Nat) (s : EcoLineageState) : Prop :=
  floor ≤ s.pool

/-- Open-future flourishing target: ecosystem remains viable AND population reaches `popTarget`. -/
def ecoFlourishTarget (floor popTarget : Nat) :
    (EcoLineageState → Prop) → Prop :=
  fun g => g = fun s => floor ≤ s.pool ∧ popTarget ≤ s.pop

/-- **Theorem 1.1 (`keystone_orbit_closed_form`):**
When `floor ≤ pool₀` and `dKey ≤ renew`, the `keystone` lineage has exact closed-form orbit
`⟨pop₀ + t * rKey, pool₀ + t * (renew - dKey)⟩`, stays inside `Viability.Kernel` forever, and
whenever `0 < rKey` preserves `OpenFuture` for ANY population target `popTarget`. -/
theorem keystone_orbit_closed_form
    (floor renew rExt rKey dExt dKey pop₀ pool₀ popTarget : Nat)
    (hFloor : floor ≤ pool₀) (hSust : dKey ≤ renew) (hGrow : 0 < rKey) :
    (∀ t : Nat,
      ecoOrbit .keystone floor renew rExt rKey dExt dKey ⟨pop₀, pool₀⟩ t =
        ⟨pop₀ + t * rKey, pool₀ + t * (renew - dKey)⟩) ∧
    Viability.Kernel (ecoProcess .keystone floor renew rExt rKey dExt dKey)
      (ecoViable floor) ⟨pop₀, pool₀⟩ ∧
    OpenFuture (ecoProcess .keystone floor renew rExt rKey dExt dKey)
      (ecoFlourishTarget floor popTarget) ⟨pop₀, pool₀⟩ := by
  have hOrb : ∀ t : Nat,
      ecoOrbit .keystone floor renew rExt rKey dExt dKey ⟨pop₀, pool₀⟩ t =
        ⟨pop₀ + t * rKey, pool₀ + t * (renew - dKey)⟩ := by
    intro t
    induction t with
    | zero =>
      show (⟨pop₀, pool₀⟩ : EcoLineageState) = ⟨pop₀ + 0 * rKey, pool₀ + 0 * (renew - dKey)⟩
      rw [Nat.zero_mul, Nat.zero_mul, Nat.add_zero, Nat.add_zero]
    | succ k ih =>
      show ecoStep .keystone floor renew rExt rKey dExt dKey
          (ecoOrbit .keystone floor renew rExt rKey dExt dKey ⟨pop₀, pool₀⟩ k) =
        ⟨pop₀ + (k + 1) * rKey, pool₀ + (k + 1) * (renew - dKey)⟩
      rw [ih]
      unfold ecoStep
      have hGe : floor ≤ pool₀ + k * (renew - dKey) :=
        Nat.le_trans hFloor (Nat.le_add_right pool₀ _)
      cases hDec : Nat.decLe floor (pool₀ + k * (renew - dKey)) with
      | isFalse hNot => exact absurd hGe hNot
      | isTrue _ =>
        show (⟨(pop₀ + k * rKey) + rKey,
            ((pool₀ + k * (renew - dKey)) + renew) - dKey⟩ : EcoLineageState) =
          ⟨pop₀ + (k + 1) * rKey, pool₀ + (k + 1) * (renew - dKey)⟩
        rw [Nat.add_assoc, ← Nat.succ_mul, nat_add_sub_assoc hSust, Nat.add_assoc, ← Nat.succ_mul]
  refine ⟨hOrb, ?_, ?_⟩
  · intro s hReach
    obtain ⟨t, ht⟩ := (reach_det_iff_orbit _ ⟨pop₀, pool₀⟩ s).mp hReach
    rw [← ht]
    dsimp only [ecoOrbit] at hOrb
    rw [hOrb t]
    exact Nat.le_trans hFloor (Nat.le_add_right pool₀ _)
  · intro s hReach g hg
    rw [hg]
    obtain ⟨t, ht⟩ := (reach_det_iff_orbit _ ⟨pop₀, pool₀⟩ s).mp hReach
    refine ⟨ecoOrbit .keystone floor renew rExt rKey dExt dKey ⟨pop₀, pool₀⟩ (t + popTarget),
      ?_, ?_, ?_⟩
    · rw [← ht]
      exact (reach_det_iff_orbit _ _ _).mpr ⟨popTarget, (det_orbit_add _ (⟨pop₀, pool₀⟩ : EcoLineageState) t popTarget).symm⟩
    · rw [hOrb (t + popTarget)]
      exact Nat.le_trans hFloor (Nat.le_add_right pool₀ _)
    · rw [hOrb (t + popTarget)]
      show popTarget ≤ pop₀ + (t + popTarget) * rKey
      have h1 : popTarget ≤ (t + popTarget) * 1 := by
        rw [Nat.mul_one]
        exact Nat.le_add_left popTarget t
      have h2 : (t + popTarget) * 1 ≤ (t + popTarget) * rKey :=
        Nat.mul_le_mul_left (t + popTarget) hGrow
      exact Nat.le_trans (Nat.le_trans h1 h2) (Nat.le_add_left _ pop₀)

/-- **Theorem 1.2 (`short_horizon_favors_extractor`):**
Assume `rKey < rExt`, `renew < dExt`, `dKey ≤ renew`, and `floor + H * (dExt - renew) ≤ pool₀`.
At every `t ≤ H`, the extractor state is `⟨pop₀ + t * rExt, pool₀ - t * (dExt - renew)⟩`
and its pool is at least `floor`. Its population strictly exceeds the keystone population at
every `1 ≤ t ≤ H`. This last comparison is vacuous when `H = 0`. -/
theorem short_horizon_favors_extractor
    (floor renew rExt rKey dExt dKey pop₀ pool₀ H : Nat)
    (hFaster : rKey < rExt) (hOver : renew < dExt) (hSust : dKey ≤ renew)
    (hBuf : floor + H * (dExt - renew) ≤ pool₀) :
    (∀ t : Nat, t ≤ H →
      ecoOrbit .extractor floor renew rExt rKey dExt dKey ⟨pop₀, pool₀⟩ t =
        ⟨pop₀ + t * rExt, pool₀ - t * (dExt - renew)⟩ ∧
      floor ≤ (ecoOrbit .extractor floor renew rExt rKey dExt dKey ⟨pop₀, pool₀⟩ t).pool) ∧
    (∀ t : Nat, 1 ≤ t → t ≤ H →
      (ecoOrbit .keystone floor renew rExt rKey dExt dKey ⟨pop₀, pool₀⟩ t).pop <
      (ecoOrbit .extractor floor renew rExt rKey dExt dKey ⟨pop₀, pool₀⟩ t).pop) := by
  have hFloor0 : floor ≤ pool₀ := Nat.le_trans (Nat.le_add_right floor _) hBuf
  have hKeyOrb : ∀ t : Nat,
      ecoOrbit .keystone floor renew rExt rKey dExt dKey ⟨pop₀, pool₀⟩ t =
        ⟨pop₀ + t * rKey, pool₀ + t * (renew - dKey)⟩ := by
    intro t
    induction t with
    | zero =>
      show (⟨pop₀, pool₀⟩ : EcoLineageState) = ⟨pop₀ + 0 * rKey, pool₀ + 0 * (renew - dKey)⟩
      rw [Nat.zero_mul, Nat.zero_mul, Nat.add_zero, Nat.add_zero]
    | succ k ih =>
      show ecoStep .keystone floor renew rExt rKey dExt dKey
          (ecoOrbit .keystone floor renew rExt rKey dExt dKey ⟨pop₀, pool₀⟩ k) =
        ⟨pop₀ + (k + 1) * rKey, pool₀ + (k + 1) * (renew - dKey)⟩
      rw [ih]
      unfold ecoStep
      have hGe : floor ≤ pool₀ + k * (renew - dKey) :=
        Nat.le_trans hFloor0 (Nat.le_add_right pool₀ _)
      cases hDec : Nat.decLe floor (pool₀ + k * (renew - dKey)) with
      | isFalse hNot => exact absurd hGe hNot
      | isTrue _ =>
        show (⟨(pop₀ + k * rKey) + rKey,
            ((pool₀ + k * (renew - dKey)) + renew) - dKey⟩ : EcoLineageState) =
          ⟨pop₀ + (k + 1) * rKey, pool₀ + (k + 1) * (renew - dKey)⟩
        rw [Nat.add_assoc, ← Nat.succ_mul, nat_add_sub_assoc hSust, Nat.add_assoc, ← Nat.succ_mul]
  have hExtShort : ∀ t : Nat, t ≤ H →
      ecoOrbit .extractor floor renew rExt rKey dExt dKey ⟨pop₀, pool₀⟩ t =
        ⟨pop₀ + t * rExt, pool₀ - t * (dExt - renew)⟩ ∧
      floor ≤ (ecoOrbit .extractor floor renew rExt rKey dExt dKey ⟨pop₀, pool₀⟩ t).pool := by
    intro t ht
    induction t with
    | zero =>
      refine ⟨?_, hFloor0⟩
      show (⟨pop₀, pool₀⟩ : EcoLineageState) = ⟨pop₀ + 0 * rExt, pool₀ - 0 * (dExt - renew)⟩
      rw [Nat.zero_mul, Nat.zero_mul, Nat.add_zero, Nat.sub_zero]
    | succ k ih =>
      have hkLe : k ≤ H := Nat.le_trans (Nat.le_succ k) ht
      obtain ⟨ihEq, ihFloor⟩ := ih hkLe
      have hStepEq :
          ecoOrbit .extractor floor renew rExt rKey dExt dKey ⟨pop₀, pool₀⟩ (k + 1) =
            ⟨pop₀ + (k + 1) * rExt, pool₀ - (k + 1) * (dExt - renew)⟩ := by
        show ecoStep .extractor floor renew rExt rKey dExt dKey
            (ecoOrbit .extractor floor renew rExt rKey dExt dKey ⟨pop₀, pool₀⟩ k) = _
        rw [ihEq]
        unfold ecoStep
        rw [ihEq] at ihFloor
        cases hDec : Nat.decLe floor (pool₀ - k * (dExt - renew)) with
        | isFalse hNot => exact absurd ihFloor hNot
        | isTrue _ =>
          show (⟨(pop₀ + k * rExt) + rExt,
              ((pool₀ - k * (dExt - renew)) + renew) - dExt⟩ : EcoLineageState) =
            ⟨pop₀ + (k + 1) * rExt, pool₀ - (k + 1) * (dExt - renew)⟩
          rw [Nat.add_assoc, ← Nat.succ_mul,
            nat_add_sub_eq_sub_sub (Nat.le_of_lt hOver),
            Becoming.Naturals.sub_sub, ← Nat.succ_mul]
      refine ⟨hStepEq, ?_⟩
      rw [hStepEq]
      show floor ≤ pool₀ - (k + 1) * (dExt - renew)
      have hMul : (k + 1) * (dExt - renew) ≤ H * (dExt - renew) :=
        Nat.mul_le_mul_right (dExt - renew) ht
      have hAdd : floor + (k + 1) * (dExt - renew) ≤ pool₀ :=
        Nat.le_trans (Nat.add_le_add_left hMul floor) hBuf
      exact Becoming.Naturals.le_sub_of_add_le (Nat.add_comm floor _ ▸ hAdd)
  refine ⟨hExtShort, ?_⟩
  intro t hPos hLe
  rw [hKeyOrb t, (hExtShort t hLe).1]
  show pop₀ + t * rKey < pop₀ + t * rExt
  exact Nat.add_lt_add_left (nat_mul_lt_mul_left hPos hFaster) pop₀

/-- **Theorem 1.3 (`long_horizon_eliminates_extractor`):**
Whenever `0 < floor`, `renew < dExt`, and `pool₀ < floor + K * (dExt - renew)`, the `extractor`
drops strictly below `floor` by step `K`, hits the absorbing extinction state `⟨0, 0⟩` at every
step `t ≥ K + 1`, and fails BOTH `Viability.Kernel` and `OpenFuture` (for every `popTarget`). -/
theorem long_horizon_eliminates_extractor
    (floor renew rExt rKey dExt dKey pop₀ pool₀ K popTarget : Nat)
    (hFloorPos : 0 < floor) (hOver : renew < dExt)
    (hExceed : pool₀ < floor + K * (dExt - renew)) :
    (∀ m : Nat,
      ecoOrbit .extractor floor renew rExt rKey dExt dKey ⟨pop₀, pool₀⟩ (K + 1 + m) = ⟨0, 0⟩) ∧
    ¬ Viability.Kernel (ecoProcess .extractor floor renew rExt rKey dExt dKey)
        (ecoViable floor) ⟨pop₀, pool₀⟩ ∧
    ¬ OpenFuture (ecoProcess .extractor floor renew rExt rKey dExt dKey)
        (ecoFlourishTarget floor popTarget) ⟨pop₀, pool₀⟩ := by
  have hAbsorb : ecoStep .extractor floor renew rExt rKey dExt dKey ⟨0, 0⟩ = ⟨0, 0⟩ := by
    unfold ecoStep
    cases hDec : Nat.decLe floor 0 with
    | isTrue hLe => exact absurd hLe (Nat.not_le_of_gt hFloorPos)
    | isFalse _ => rfl
  have hZeroStays : ∀ s : EcoLineageState, s.pool < floor →
      ∀ m : Nat, ecoOrbit .extractor floor renew rExt rKey dExt dKey s (1 + m) = ⟨0, 0⟩ := by
    intro s hs m
    induction m with
    | zero =>
      show ecoStep .extractor floor renew rExt rKey dExt dKey s = ⟨0, 0⟩
      unfold ecoStep
      cases hDec : Nat.decLe floor s.pool with
      | isTrue hLe => exact absurd hLe (Nat.not_le_of_gt hs)
      | isFalse _ => rfl
    | succ j ih =>
      show ecoStep .extractor floor renew rExt rKey dExt dKey
          (ecoOrbit .extractor floor renew rExt rKey dExt dKey s (1 + j)) = ⟨0, 0⟩
      rw [ih, hAbsorb]
  -- At step t, pool ≤ pool₀ - t * (dExt - renew)
  have hPoolBound : ∀ t : Nat,
      (ecoOrbit .extractor floor renew rExt rKey dExt dKey ⟨pop₀, pool₀⟩ t).pool ≤
        pool₀ - t * (dExt - renew) := by
    intro t
    induction t with
    | zero =>
      show pool₀ ≤ pool₀ - 0 * (dExt - renew)
      rw [Nat.zero_mul, Nat.sub_zero]
      exact Nat.le_refl pool₀
    | succ j ih =>
      show (ecoStep .extractor floor renew rExt rKey dExt dKey
          (ecoOrbit .extractor floor renew rExt rKey dExt dKey ⟨pop₀, pool₀⟩ j)).pool ≤
        pool₀ - (j + 1) * (dExt - renew)
      unfold ecoStep
      cases hDec : Nat.decLe floor
          (ecoOrbit .extractor floor renew rExt rKey dExt dKey ⟨pop₀, pool₀⟩ j).pool with
      | isFalse _ => exact Nat.zero_le _
      | isTrue _ =>
        show ((ecoOrbit .extractor floor renew rExt rKey dExt dKey ⟨pop₀, pool₀⟩ j).pool + renew) - dExt ≤
          pool₀ - (j + 1) * (dExt - renew)
        rw [nat_add_sub_eq_sub_sub (Nat.le_of_lt hOver)]
        have h1 :
            (ecoOrbit .extractor floor renew rExt rKey dExt dKey ⟨pop₀, pool₀⟩ j).pool - (dExt - renew) ≤
            (pool₀ - j * (dExt - renew)) - (dExt - renew) :=
          Nat.sub_le_sub_right ih (dExt - renew)
        rw [Becoming.Naturals.sub_sub, ← Nat.succ_mul] at h1
        exact h1
  have hBelowK : (ecoOrbit .extractor floor renew rExt rKey dExt dKey ⟨pop₀, pool₀⟩ K).pool < floor := by
    have hSubLt : pool₀ - K * (dExt - renew) < floor := by
      cases Nat.decLe (K * (dExt - renew)) pool₀ with
      | isFalse hNot =>
        rw [Becoming.sub_eq_zero_of_le (Nat.le_of_lt (Nat.gt_of_not_le hNot))]
        exact hFloorPos
      | isTrue hGe =>
        have hAdd : (pool₀ - K * (dExt - renew)) + K * (dExt - renew) < floor + K * (dExt - renew) := by
          rw [Becoming.Naturals.sub_add_cancel hGe]
          exact hExceed
        exact Nat.lt_of_add_lt_add_right hAdd
    exact Nat.lt_of_le_of_lt (hPoolBound K) hSubLt
  have hCrash : ∀ m : Nat,
      ecoOrbit .extractor floor renew rExt rKey dExt dKey ⟨pop₀, pool₀⟩ (K + 1 + m) = ⟨0, 0⟩ := by
    intro m
    have hSplit : K + 1 + m = K + (1 + m) := Nat.add_assoc K 1 m
    rw [hSplit]
    dsimp only [ecoOrbit]
    rw [det_orbit_add]
    exact hZeroStays _ hBelowK m
  refine ⟨hCrash, ?_, ?_⟩
  · intro hKer
    have hReach : Reach (ecoProcess .extractor floor renew rExt rKey dExt dKey)
        ⟨pop₀, pool₀⟩
        (ecoOrbit .extractor floor renew rExt rKey dExt dKey ⟨pop₀, pool₀⟩ (K + 1)) :=
      (reach_det_iff_orbit _ _ _).mpr ⟨K + 1, rfl⟩
    have hGe := hKer _ hReach
    dsimp only [ecoViable] at hGe
    have hC0 := hCrash 0
    rw [Nat.add_zero] at hC0
    rw [hC0] at hGe
    exact Nat.not_lt_of_ge hGe hFloorPos
  · intro hOpen
    have hReach : Reach (ecoProcess .extractor floor renew rExt rKey dExt dKey)
        ⟨pop₀, pool₀⟩
        (ecoOrbit .extractor floor renew rExt rKey dExt dKey ⟨pop₀, pool₀⟩ (K + 1)) :=
      (reach_det_iff_orbit _ _ _).mpr ⟨K + 1, rfl⟩
    obtain ⟨u, hReachU, hGe, _⟩ := hOpen _ hReach _ rfl
    obtain ⟨m, hm⟩ := (reach_det_iff_orbit _ _ u).mp hReachU
    rw [← hm, ← det_orbit_add] at hGe
    dsimp only [ecoOrbit] at hCrash
    rw [hCrash m] at hGe
    exact Nat.not_lt_of_ge hGe hFloorPos

/-- **Theorem 1.4 (`horizon_crossover_phase_flip`):**
Assume `0 < floor`, `0 < rKey`, `rKey < rExt`, `renew < dExt`, `dKey ≤ renew`,
`floor + H_short * (dExt - renew) ≤ pool₀`, and `pool₀ < floor + K * (dExt - renew)`.
From the same `⟨pop₀, pool₀⟩`, the extractor population exceeds the keystone population
at every `1 ≤ t ≤ H_short` (vacuous for `H_short = 0`). At every `K + 1 + m` the extractor
population is zero and the keystone population is positive. The keystone initial state satisfies
the viability kernel for `ecoViable floor` and `OpenFuture` for `ecoFlourishTarget floor popTarget`.
The extractor initial state fails both properties. -/
theorem horizon_crossover_phase_flip
    (floor renew rExt rKey dExt dKey pop₀ pool₀ H_short K popTarget : Nat)
    (hFloorPos : 0 < floor) (hGrowKey : 0 < rKey) (hFaster : rKey < rExt)
    (hOver : renew < dExt) (hSust : dKey ≤ renew)
    (hShortBuf : floor + H_short * (dExt - renew) ≤ pool₀)
    (hLongExceed : pool₀ < floor + K * (dExt - renew)) :
    (∀ t : Nat, 1 ≤ t → t ≤ H_short →
      (ecoOrbit .keystone floor renew rExt rKey dExt dKey ⟨pop₀, pool₀⟩ t).pop <
      (ecoOrbit .extractor floor renew rExt rKey dExt dKey ⟨pop₀, pool₀⟩ t).pop) ∧
    (∀ m : Nat,
      (ecoOrbit .extractor floor renew rExt rKey dExt dKey ⟨pop₀, pool₀⟩ (K + 1 + m)).pop = 0 ∧
      0 < (ecoOrbit .keystone floor renew rExt rKey dExt dKey ⟨pop₀, pool₀⟩ (K + 1 + m)).pop) ∧
    (Viability.Kernel (ecoProcess .keystone floor renew rExt rKey dExt dKey)
        (ecoViable floor) ⟨pop₀, pool₀⟩ ∧
      OpenFuture (ecoProcess .keystone floor renew rExt rKey dExt dKey)
        (ecoFlourishTarget floor popTarget) ⟨pop₀, pool₀⟩) ∧
    (¬ Viability.Kernel (ecoProcess .extractor floor renew rExt rKey dExt dKey)
        (ecoViable floor) ⟨pop₀, pool₀⟩ ∧
      ¬ OpenFuture (ecoProcess .extractor floor renew rExt rKey dExt dKey)
        (ecoFlourishTarget floor popTarget) ⟨pop₀, pool₀⟩) := by
  have hFloor0 : floor ≤ pool₀ := Nat.le_trans (Nat.le_add_right floor _) hShortBuf
  have hKey := keystone_orbit_closed_form floor renew rExt rKey dExt dKey pop₀ pool₀ popTarget
    hFloor0 hSust hGrowKey
  have hShort := short_horizon_favors_extractor floor renew rExt rKey dExt dKey pop₀ pool₀ H_short
    hFaster hOver hSust hShortBuf
  have hLong := long_horizon_eliminates_extractor floor renew rExt rKey dExt dKey pop₀ pool₀ K popTarget
    hFloorPos hOver hLongExceed
  refine ⟨hShort.2, ?_, ⟨hKey.2.1, hKey.2.2⟩, ⟨hLong.2.1, hLong.2.2⟩⟩
  intro m
  refine ⟨?_, ?_⟩
  · rw [hLong.1 m]
  · rw [hKey.1 (K + 1 + m)]
    show 0 < pop₀ + (K + 1 + m) * rKey
    have hPosT : 0 < K + 1 + m := by
      rw [Nat.add_right_comm]
      exact Nat.succ_pos (K + m)
    have hProdPos : 0 < (K + 1 + m) * rKey := by
      have h1 : 1 * 1 ≤ (K + 1 + m) * rKey := Nat.mul_le_mul hPosT hGrowKey
      exact Nat.lt_of_lt_of_le (Nat.zero_lt_one) h1
    exact Nat.lt_of_lt_of_le hProdPos (Nat.le_add_left _ pop₀)

/-- Two ecological diversity architectures facing an arbitrary perturbation stream `shock : Nat → Bool`:
- `monoculture`: higher growth `gMono > gDiv` during calm steps (`shock t = false`), collapses to
  absorbing `0` upon any disturbance (`shock t = true`);
- `diverseKeystone`: maintains complementary redundancy across both calm and disturbed steps. -/
inductive DiversityMode where
  | monoculture
  | diverseKeystone

/-- State tracking step index `t` and standing biomass `mass`. -/
structure ShockState where
  stepIdx : Nat
  mass : Nat

/-- Step function under disturbance stream `shock : Nat → Bool`. -/
def shockStep (mode : DiversityMode) (shock : Nat → Bool) (gMono gDiv : Nat)
    (s : ShockState) : ShockState :=
  match s.mass with
  | 0 => ⟨s.stepIdx + 1, 0⟩
  | m + 1 =>
    match mode with
    | .monoculture =>
      match shock s.stepIdx with
      | true => ⟨s.stepIdx + 1, 0⟩
      | false => ⟨s.stepIdx + 1, (m + 1) + gMono⟩
    | .diverseKeystone =>
      match shock s.stepIdx with
      | true => ⟨s.stepIdx + 1, m + 1⟩
      | false => ⟨s.stepIdx + 1, (m + 1) + gDiv⟩

/-- Deterministic process under `shockStep`. -/
abbrev shockProcess (mode : DiversityMode) (shock : Nat → Bool) (gMono gDiv : Nat) :
    Process ShockState Unit :=
  detProcess (shockStep mode shock gMono gDiv)

/-- Orbit under `shockStep`. -/
abbrev shockOrbit (mode : DiversityMode) (shock : Nat → Bool) (gMono gDiv : Nat)
    (s₀ : ShockState) (t : Nat) : ShockState :=
  detOrbit (shockStep mode shock gMono gDiv) s₀ t

/-- **Theorem 1.5 (`diverse_keystone_survives_changing_shocks_vs_monoculture`):**
Under any changing environment `shock : Nat → Bool` with calm prefix `0..H-1` and a later shock
`shock tShock = true` (where `gDiv < gMono` and `0 < floor ≤ mass₀`):
1. On the calm prefix (`1 ≤ t ≤ H`), `monoculture` strictly outgrows `diverseKeystone`;
2. After `tShock`, `monoculture` crashes irreversibly to `0` (`¬ Viability.Kernel`);
3. `diverseKeystone` preserves `floor ≤ mass` (`Viability.Kernel`) across EVERY arbitrary
   disturbance stream `shock : Nat → Bool` eternally! -/
theorem diverse_keystone_survives_changing_shocks_vs_monoculture
    (shock : Nat → Bool) (floor gMono gDiv mass₀ H tShock : Nat)
    (hFloorPos : 0 < floor) (hMass : floor ≤ mass₀) (hMonoFast : gDiv < gMono)
    (hCalm : ∀ k : Nat, k < H → shock k = false)
    (hHit : shock tShock = true) :
    (∀ t : Nat, 1 ≤ t → t ≤ H →
      (shockOrbit .diverseKeystone shock gMono gDiv ⟨0, mass₀⟩ t).mass <
      (shockOrbit .monoculture shock gMono gDiv ⟨0, mass₀⟩ t).mass) ∧
    (∀ m : Nat,
      (shockOrbit .monoculture shock gMono gDiv ⟨0, mass₀⟩ (tShock + 1 + m)).mass = 0) ∧
    ¬ Viability.Kernel (shockProcess .monoculture shock gMono gDiv)
        (fun s => floor ≤ s.mass) ⟨0, mass₀⟩ ∧
    Viability.Kernel (shockProcess .diverseKeystone shock gMono gDiv)
        (fun s => floor ≤ s.mass) ⟨0, mass₀⟩ := by
  have hIdx : ∀ mode t,
      (shockOrbit mode shock gMono gDiv ⟨0, mass₀⟩ t).stepIdx = t := by
    intro mode t
    induction t with
    | zero => rfl
    | succ k ih =>
      show (shockStep mode shock gMono gDiv
          (shockOrbit mode shock gMono gDiv ⟨0, mass₀⟩ k)).stepIdx = k + 1
      unfold shockStep
      cases hM : (shockOrbit mode shock gMono gDiv ⟨0, mass₀⟩ k).mass with
      | zero => exact congrArg (· + 1) ih
      | succ m =>
        cases mode with
        | monoculture =>
          cases shock (shockOrbit .monoculture shock gMono gDiv ⟨0, mass₀⟩ k).stepIdx <;>
            exact congrArg (· + 1) ih
        | diverseKeystone =>
          cases shock (shockOrbit .diverseKeystone shock gMono gDiv ⟨0, mass₀⟩ k).stepIdx <;>
            exact congrArg (· + 1) ih
  have hMassPos : 0 < mass₀ := Nat.lt_of_lt_of_le hFloorPos hMass
  have hCalmClosed : ∀ t : Nat, t ≤ H →
      (shockOrbit .monoculture shock gMono gDiv ⟨0, mass₀⟩ t).mass = mass₀ + t * gMono ∧
      (shockOrbit .diverseKeystone shock gMono gDiv ⟨0, mass₀⟩ t).mass = mass₀ + t * gDiv := by
    intro t ht
    induction t with
    | zero =>
      show mass₀ = mass₀ + 0 * gMono ∧ mass₀ = mass₀ + 0 * gDiv
      rw [Nat.zero_mul, Nat.zero_mul, Nat.add_zero]
      exact ⟨rfl, rfl⟩
    | succ k ih =>
      obtain ⟨ihM, ihD⟩ := ih (Nat.le_trans (Nat.le_succ k) ht)
      have hSk : shock k = false := hCalm k ht
      refine ⟨?_, ?_⟩
      · show (shockStep .monoculture shock gMono gDiv
            (shockOrbit .monoculture shock gMono gDiv ⟨0, mass₀⟩ k)).mass = mass₀ + (k + 1) * gMono
        unfold shockStep
        have hPos : 0 < (shockOrbit .monoculture shock gMono gDiv ⟨0, mass₀⟩ k).mass := by
          rw [ihM]
          exact Nat.lt_of_lt_of_le hMassPos (Nat.le_add_right mass₀ _)
        cases hEq : (shockOrbit .monoculture shock gMono gDiv ⟨0, mass₀⟩ k).mass with
        | zero =>
          rw [hEq] at hPos
          exact absurd hPos (Nat.lt_irrefl 0)
        | succ m =>
          rw [hIdx .monoculture k, hSk]
          show (m + 1) + gMono = mass₀ + (k + 1) * gMono
          rw [← hEq, ihM, Nat.add_assoc, ← Nat.succ_mul]
      · show (shockStep .diverseKeystone shock gMono gDiv
            (shockOrbit .diverseKeystone shock gMono gDiv ⟨0, mass₀⟩ k)).mass = mass₀ + (k + 1) * gDiv
        unfold shockStep
        have hPos : 0 < (shockOrbit .diverseKeystone shock gMono gDiv ⟨0, mass₀⟩ k).mass := by
          rw [ihD]
          exact Nat.lt_of_lt_of_le hMassPos (Nat.le_add_right mass₀ _)
        cases hEq : (shockOrbit .diverseKeystone shock gMono gDiv ⟨0, mass₀⟩ k).mass with
        | zero =>
          rw [hEq] at hPos
          exact absurd hPos (Nat.lt_irrefl 0)
        | succ m =>
          rw [hIdx .diverseKeystone k, hSk]
          show (m + 1) + gDiv = mass₀ + (k + 1) * gDiv
          rw [← hEq, ihD, Nat.add_assoc, ← Nat.succ_mul]
  have hMonoZeroAt : (shockOrbit .monoculture shock gMono gDiv ⟨0, mass₀⟩ (tShock + 1)).mass = 0 := by
    show (shockStep .monoculture shock gMono gDiv
        (shockOrbit .monoculture shock gMono gDiv ⟨0, mass₀⟩ tShock)).mass = 0
    unfold shockStep
    cases hEq : (shockOrbit .monoculture shock gMono gDiv ⟨0, mass₀⟩ tShock).mass with
    | zero => rfl
    | succ m =>
      rw [hIdx .monoculture tShock, hHit]
  have hMonoAbsorb : ∀ m : Nat,
      (shockOrbit .monoculture shock gMono gDiv ⟨0, mass₀⟩ (tShock + 1 + m)).mass = 0 := by
    intro m
    induction m with
    | zero => exact hMonoZeroAt
    | succ j ih =>
      show (shockStep .monoculture shock gMono gDiv
          (shockOrbit .monoculture shock gMono gDiv ⟨0, mass₀⟩ (tShock + 1 + j))).mass = 0
      unfold shockStep
      rw [ih]
  have hDivViable : ∀ t : Nat,
      floor ≤ (shockOrbit .diverseKeystone shock gMono gDiv ⟨0, mass₀⟩ t).mass := by
    intro t
    induction t with
    | zero => exact hMass
    | succ k ih =>
      show floor ≤ (shockStep .diverseKeystone shock gMono gDiv
          (shockOrbit .diverseKeystone shock gMono gDiv ⟨0, mass₀⟩ k)).mass
      unfold shockStep
      have hPos : 0 < (shockOrbit .diverseKeystone shock gMono gDiv ⟨0, mass₀⟩ k).mass :=
        Nat.lt_of_lt_of_le hFloorPos ih
      cases hEq : (shockOrbit .diverseKeystone shock gMono gDiv ⟨0, mass₀⟩ k).mass with
      | zero =>
        rw [hEq] at hPos
        exact absurd hPos (Nat.lt_irrefl 0)
      | succ m =>
        rw [hEq] at ih
        cases shock (shockOrbit .diverseKeystone shock gMono gDiv ⟨0, mass₀⟩ k).stepIdx with
        | true => exact ih
        | false => exact Nat.le_trans ih (Nat.le_add_right (m + 1) gDiv)
  refine ⟨?_, hMonoAbsorb, ?_, ?_⟩
  · intro t hPos hLe
    rw [(hCalmClosed t hLe).1, (hCalmClosed t hLe).2]
    exact Nat.add_lt_add_left (nat_mul_lt_mul_left hPos hMonoFast) mass₀
  · intro hKer
    have hReach : Reach (shockProcess .monoculture shock gMono gDiv) ⟨0, mass₀⟩
        (shockOrbit .monoculture shock gMono gDiv ⟨0, mass₀⟩ (tShock + 1)) :=
      (reach_det_iff_orbit _ _ _).mpr ⟨tShock + 1, rfl⟩
    have hGe := hKer _ hReach
    dsimp only [ecoViable] at hGe
    rw [hMonoZeroAt] at hGe
    exact Nat.not_lt_of_ge hGe hFloorPos
  · intro s hReach
    obtain ⟨t, ht⟩ := (reach_det_iff_orbit _ _ s).mp hReach
    rw [← ht]
    exact hDivViable t

/-- **Theorem 1.6 (`join_evolution_selection_and_interdependence`):**
Direct zero-axiom kernel join connecting Darwinian descent & Price accounting (`Becoming.Evolution`:
`price`, `Flow.unsupported_childless`) with ecological feeding-closure interdependence
(`Becoming.Interdependence.Overshoot`): in `Overshoot`, both formations lie in each other's feeding
closure, undermining one's feeder destroys support for both from step `n + 2` onward and therefore
renders EVERY formation childless (`¬ DescendsAt`) from step `n + 2` onward, whereas balanced
mutual feeding (`steadyWeb`) keeps both active and supported at every step `t`. -/
theorem join_evolution_selection_and_interdependence
    {α : Type} (ps : List α) (kids : α → List α) (a b : α → Nat) :
    (offspring ps kids b + lowered ps kids a b = selected ps kids a + raised ps kids a b) ∧
    (∀ f g, Overshoot.flow.WithinFeeding Overshoot.web f g) ∧
    (∀ n f, ¬ Overshoot.web.Supported (n + 2) f) ∧
    (∀ n f x, ¬ Overshoot.flow.DescendsAt Overshoot.web (n + 2) x f) ∧
    (∀ t f, Overshoot.steadyWeb.active t f ∧ Overshoot.steadyWeb.Supported t f) :=
  have hEnds := Overshoot.ends_through_feeder
  ⟨price ps kids a b,
   Overshoot.closure_whole,
   fun n f => hEnds.2.2.2.2.2.2.2.2.2.2 (n + 2) f (Nat.le_add_left 2 n),
   fun n f x => Flow.unsupported_childless Overshoot.acting Overshoot.dependent
     (hEnds.2.2.2.2.2.2.2.2.2.2 (n + 2) f (Nat.le_add_left 2 n)) x,
   Overshoot.steady_continues.2.2.2.2⟩

/-! ## §2. Limit 1 of Blind Evolution — Trial-by-Extinction on `N = 1` vs. Pre-Commit `见道` -/

/-- State of a single coupled biosphere (`N = 1`) with an active strategy mode and reserve pool. -/
structure BiosphereState where
  mode : EcoMode
  pool : Nat

/-- Two adaptation policies for a single biosphere starting in `.extractor`:
- `reactiveTrial`: blind post-hoc evolutionary filter—switches to `.keystone` ONLY after observing
  a sub-floor breach (`pool < floor`);
- `anticipatoryJianDao`: pre-commit causal horizon foresight—switches to `.keystone` while
  headroom suffices (`floor + switchCost ≤ pool`), paying `switchCost` upfront. -/
inductive BiospherePolicy where
  | reactiveTrial
  | anticipatoryJianDao

/-- Single biosphere transition with an irreversible extinction trap once `pool < floor`. -/
def biosphereStep (pol : BiospherePolicy) (floor renew dExt dKey switchCost : Nat)
    (s : BiosphereState) : BiosphereState :=
  match Nat.decLe floor s.pool with
  | isFalse _ => ⟨.keystone, 0⟩   -- irreversible extinction even if mode switches post-hoc!
  | isTrue _ =>
    match s.mode with
    | .keystone => ⟨.keystone, (s.pool + renew) - dKey⟩
    | .extractor =>
      match pol with
      | .reactiveTrial => ⟨.extractor, (s.pool + renew) - dExt⟩
      | .anticipatoryJianDao =>
        match Nat.decLe (floor + switchCost) s.pool with
        | isTrue _ => ⟨.keystone, s.pool - switchCost⟩
        | isFalse _ => ⟨.extractor, (s.pool + renew) - dExt⟩

/-- Deterministic process of a single biosphere. -/
abbrev biosphereProcess (pol : BiospherePolicy) (floor renew dExt dKey switchCost : Nat) :
    Process BiosphereState Unit :=
  detProcess (biosphereStep pol floor renew dExt dKey switchCost)

/-- Orbit of a single biosphere. -/
abbrev biosphereOrbit (pol : BiospherePolicy) (floor renew dExt dKey switchCost : Nat)
    (s₀ : BiosphereState) (t : Nat) : BiosphereState :=
  detOrbit (biosphereStep pol floor renew dExt dKey switchCost) s₀ t

/-- Open-future viability target for a single biosphere: pool stays at or above `floor`. -/
def biosphereOpenTarget (floor : Nat) :
    (BiosphereState → Prop) → Prop :=
  fun g => g = fun s => floor ≤ s.pool

/-- **Theorem 2.1 (`reactive_post_hoc_selection_dies_on_single_biosphere`):**
On a single coupled biosphere (`N = 1`) starting in `.extractor` with `0 < floor`, `renew < dExt`,
and `pool₀ < floor + K * (dExt - renew)`, blind post-hoc reactive selection (`reactiveTrial`)
crosses the irreversible threshold by step `K`, collapses to absorbing `pool = 0` at every
`t ≥ K + 1`, and permanently loses both `Viability.Kernel` and `OpenFuture`. -/
theorem reactive_post_hoc_selection_dies_on_single_biosphere
    (floor renew dExt dKey switchCost pool₀ K : Nat)
    (hFloorPos : 0 < floor) (hOver : renew < dExt)
    (hExceed : pool₀ < floor + K * (dExt - renew)) :
    (∀ m : Nat,
      (biosphereOrbit .reactiveTrial floor renew dExt dKey switchCost ⟨.extractor, pool₀⟩
        (K + 1 + m)).pool = 0) ∧
    ¬ Viability.Kernel (biosphereProcess .reactiveTrial floor renew dExt dKey switchCost)
        (fun s => floor ≤ s.pool) ⟨.extractor, pool₀⟩ ∧
    ¬ OpenFuture (biosphereProcess .reactiveTrial floor renew dExt dKey switchCost)
        (biosphereOpenTarget floor) ⟨.extractor, pool₀⟩ := by
  have hAbsorb : ∀ md,
      biosphereStep .reactiveTrial floor renew dExt dKey switchCost ⟨md, 0⟩ = ⟨.keystone, 0⟩ := by
    intro md
    unfold biosphereStep
    cases hDec : Nat.decLe floor 0 with
    | isTrue hLe => exact absurd hLe (Nat.not_le_of_gt hFloorPos)
    | isFalse _ => rfl
  have hZeroStays : ∀ s : BiosphereState, s.pool < floor →
      ∀ m : Nat,
        (biosphereOrbit .reactiveTrial floor renew dExt dKey switchCost s (1 + m)).pool = 0 := by
    intro s hs m
    induction m with
    | zero =>
      show (biosphereStep .reactiveTrial floor renew dExt dKey switchCost s).pool = 0
      unfold biosphereStep
      cases hDec : Nat.decLe floor s.pool with
      | isTrue hLe => exact absurd hLe (Nat.not_le_of_gt hs)
      | isFalse _ => rfl
    | succ j ih =>
      show (biosphereStep .reactiveTrial floor renew dExt dKey switchCost
          (biosphereOrbit .reactiveTrial floor renew dExt dKey switchCost s (1 + j))).pool = 0
      unfold biosphereStep
      cases hDec : Nat.decLe floor (biosphereOrbit .reactiveTrial floor renew dExt dKey switchCost s (1 + j)).pool with
      | isTrue hLe =>
        rw [ih] at hLe
        exact absurd hLe (Nat.not_le_of_gt hFloorPos)
      | isFalse _ => rfl
  -- Before breach, reactiveTrial remains in .extractor and pool ≤ pool₀ - t * (dExt - renew).
  have hBound : ∀ t : Nat,
      let st := biosphereOrbit .reactiveTrial floor renew dExt dKey switchCost ⟨.extractor, pool₀⟩ t
      st.pool < floor ∨ (st.mode = .extractor ∧ st.pool ≤ pool₀ - t * (dExt - renew)) := by
    intro t
    induction t with
    | zero =>
      right
      refine ⟨rfl, ?_⟩
      show pool₀ ≤ pool₀ - 0 * (dExt - renew)
      rw [Nat.zero_mul, Nat.sub_zero]
      exact Nat.le_refl pool₀
    | succ j ih =>
      cases ih with
      | inl hLt =>
        left
        have hZ := hZeroStays _ hLt 0
        rw [Nat.add_zero] at hZ
        have hEq :
            biosphereOrbit .reactiveTrial floor renew dExt dKey switchCost ⟨.extractor, pool₀⟩ (j + 1) =
            biosphereOrbit .reactiveTrial floor renew dExt dKey switchCost
              (biosphereOrbit .reactiveTrial floor renew dExt dKey switchCost ⟨.extractor, pool₀⟩ j) 1 :=
          det_orbit_add _ (⟨.extractor, pool₀⟩ : BiosphereState) j 1
        rw [hEq, hZ]
        exact hFloorPos
      | inr hOk =>
        obtain ⟨hMd, hLe⟩ := hOk
        show (biosphereStep .reactiveTrial floor renew dExt dKey switchCost
            (biosphereOrbit .reactiveTrial floor renew dExt dKey switchCost ⟨.extractor, pool₀⟩ j)).pool < floor ∨
          ((biosphereStep .reactiveTrial floor renew dExt dKey switchCost
            (biosphereOrbit .reactiveTrial floor renew dExt dKey switchCost ⟨.extractor, pool₀⟩ j)).mode = .extractor ∧
           (biosphereStep .reactiveTrial floor renew dExt dKey switchCost
            (biosphereOrbit .reactiveTrial floor renew dExt dKey switchCost ⟨.extractor, pool₀⟩ j)).pool ≤ pool₀ - (j + 1) * (dExt - renew))
        unfold biosphereStep
        cases hDec : Nat.decLe floor
            (biosphereOrbit .reactiveTrial floor renew dExt dKey switchCost ⟨.extractor, pool₀⟩ j).pool with
        | isFalse _ =>
          left
          exact hFloorPos
        | isTrue _ =>
          rw [hMd]
          right
          refine ⟨rfl, ?_⟩
          show ((biosphereOrbit .reactiveTrial floor renew dExt dKey switchCost ⟨.extractor, pool₀⟩ j).pool + renew) - dExt ≤
            pool₀ - (j + 1) * (dExt - renew)
          rw [nat_add_sub_eq_sub_sub (Nat.le_of_lt hOver)]
          have h1 := Nat.sub_le_sub_right hLe (dExt - renew)
          rw [Becoming.Naturals.sub_sub, ← Nat.succ_mul] at h1
          exact h1
  have hBelowK :
      (biosphereOrbit .reactiveTrial floor renew dExt dKey switchCost ⟨.extractor, pool₀⟩ K).pool < floor := by
    cases hBound K with
    | inl hLt => exact hLt
    | inr hOk =>
      have hSubLt : pool₀ - K * (dExt - renew) < floor := by
        cases Nat.decLe (K * (dExt - renew)) pool₀ with
        | isFalse hNot =>
          rw [Becoming.sub_eq_zero_of_le (Nat.le_of_lt (Nat.gt_of_not_le hNot))]
          exact hFloorPos
        | isTrue hGe =>
          have hAdd : (pool₀ - K * (dExt - renew)) + K * (dExt - renew) < floor + K * (dExt - renew) := by
            rw [Becoming.Naturals.sub_add_cancel hGe]
            exact hExceed
          exact Nat.lt_of_add_lt_add_right hAdd
      exact Nat.lt_of_le_of_lt hOk.2 hSubLt
  have hCrash : ∀ m : Nat,
      (biosphereOrbit .reactiveTrial floor renew dExt dKey switchCost ⟨.extractor, pool₀⟩
        (K + 1 + m)).pool = 0 := by
    intro m
    have hSplit : K + 1 + m = K + (1 + m) := Nat.add_assoc K 1 m
    rw [hSplit]
    dsimp only [ecoOrbit, biosphereOrbit]
    rw [det_orbit_add]
    exact hZeroStays _ hBelowK m
  refine ⟨hCrash, ?_, ?_⟩
  · intro hKer
    have hReach : Reach (biosphereProcess .reactiveTrial floor renew dExt dKey switchCost)
        ⟨.extractor, pool₀⟩
        (biosphereOrbit .reactiveTrial floor renew dExt dKey switchCost ⟨.extractor, pool₀⟩ (K + 1)) :=
      (reach_det_iff_orbit _ _ _).mpr ⟨K + 1, rfl⟩
    have hGe := hKer _ hReach
    dsimp only [ecoViable] at hGe
    have hC0 := hCrash 0
    rw [Nat.add_zero] at hC0
    rw [hC0] at hGe
    exact Nat.not_lt_of_ge hGe hFloorPos
  · intro hOpen
    have hReach : Reach (biosphereProcess .reactiveTrial floor renew dExt dKey switchCost)
        ⟨.extractor, pool₀⟩
        (biosphereOrbit .reactiveTrial floor renew dExt dKey switchCost ⟨.extractor, pool₀⟩ (K + 1)) :=
      (reach_det_iff_orbit _ _ _).mpr ⟨K + 1, rfl⟩
    obtain ⟨u, hReachU, hGe⟩ := hOpen _ hReach _ rfl
    obtain ⟨m, hm⟩ := (reach_det_iff_orbit _ _ u).mp hReachU
    rw [← hm, ← det_orbit_add] at hGe
    dsimp only [ecoOrbit, biosphereOrbit] at hCrash
    rw [hCrash m] at hGe
    exact Nat.not_lt_of_ge hGe hFloorPos

/-- **Theorem 2.2 (`parallel_ensemble_vs_single_biosphere_separation`):**
Assume `0 < floor`, `floor ≤ pool₀`, `renew < dExt`, `dKey ≤ renew`, and
`pool₀ < floor + K * (dExt - renew)`. Compare two independent starts under `reactiveTrial`.
From `⟨.keystone, pool₀⟩` the pool stays at or above the floor at every step. From
`⟨.extractor, pool₀⟩` the pool is zero at every `K + 1 + m` and `OpenFuture` fails for
`biosphereOpenTarget floor`. -/
theorem parallel_ensemble_vs_single_biosphere_separation
    (floor renew dExt dKey switchCost pool₀ K : Nat)
    (hFloorPos : 0 < floor) (hFloor : floor ≤ pool₀)
    (hOver : renew < dExt) (hSust : dKey ≤ renew)
    (hExceed : pool₀ < floor + K * (dExt - renew)) :
    (∀ t : Nat,
      floor ≤ (biosphereOrbit .reactiveTrial floor renew dExt dKey switchCost ⟨.keystone, pool₀⟩ t).pool) ∧
    (∀ m : Nat,
      (biosphereOrbit .reactiveTrial floor renew dExt dKey switchCost ⟨.extractor, pool₀⟩
        (K + 1 + m)).pool = 0) ∧
    ¬ OpenFuture (biosphereProcess .reactiveTrial floor renew dExt dKey switchCost)
        (biosphereOpenTarget floor) ⟨.extractor, pool₀⟩ := by
  have hReact := reactive_post_hoc_selection_dies_on_single_biosphere
    floor renew dExt dKey switchCost pool₀ K hFloorPos hOver hExceed
  have hKeySafe : ∀ t : Nat,
      biosphereOrbit .reactiveTrial floor renew dExt dKey switchCost ⟨.keystone, pool₀⟩ t =
        ⟨.keystone, pool₀ + t * (renew - dKey)⟩ := by
    intro t
    induction t with
    | zero =>
      show (⟨.keystone, pool₀⟩ : BiosphereState) = ⟨.keystone, pool₀ + 0 * (renew - dKey)⟩
      rw [Nat.zero_mul, Nat.add_zero]
    | succ j ih =>
      show biosphereStep .reactiveTrial floor renew dExt dKey switchCost
          (biosphereOrbit .reactiveTrial floor renew dExt dKey switchCost ⟨.keystone, pool₀⟩ j) =
        ⟨.keystone, pool₀ + (j + 1) * (renew - dKey)⟩
      rw [ih]
      unfold biosphereStep
      have hGe : floor ≤ pool₀ + j * (renew - dKey) :=
        Nat.le_trans hFloor (Nat.le_add_right pool₀ _)
      cases hDec : Nat.decLe floor (pool₀ + j * (renew - dKey)) with
      | isFalse hNot => exact absurd hGe hNot
      | isTrue _ =>
        show (⟨.keystone, ((pool₀ + j * (renew - dKey)) + renew) - dKey⟩ : BiosphereState) =
          ⟨.keystone, pool₀ + (j + 1) * (renew - dKey)⟩
        rw [nat_add_sub_assoc hSust, Nat.add_assoc, ← Nat.succ_mul]
  refine ⟨?_, hReact.1, hReact.2.2⟩
  intro t
  rw [hKeySafe t]
  exact Nat.le_trans hFloor (Nat.le_add_right pool₀ _)

/-- **Theorem 2.3 (`anticipatory_jiandao_preserves_single_biosphere`):**
Assume `floor + switchCost ≤ pool₀` and `dKey ≤ renew`. From `⟨.extractor, pool₀⟩`,
`anticipatoryJianDao` reaches `⟨.keystone, (pool₀ - switchCost) + t * (renew - dKey)⟩`
at every `t + 1`. The initial state satisfies both the viability kernel and `OpenFuture` for
`floor ≤ pool`. This gives zero sub-floor breaches. Strictly positive survival follows when
`0 < floor`. With `floor = pool₀ = switchCost = renew = dKey = 0`, the premises hold and the
pool stays zero forever. -/
theorem anticipatory_jiandao_preserves_single_biosphere
    (floor renew dExt dKey switchCost pool₀ : Nat)
    (hHead : floor + switchCost ≤ pool₀) (hSust : dKey ≤ renew) :
    (∀ t : Nat,
      biosphereOrbit .anticipatoryJianDao floor renew dExt dKey switchCost ⟨.extractor, pool₀⟩ (t + 1) =
        ⟨.keystone, (pool₀ - switchCost) + t * (renew - dKey)⟩) ∧
    Viability.Kernel (biosphereProcess .anticipatoryJianDao floor renew dExt dKey switchCost)
      (fun s => floor ≤ s.pool) ⟨.extractor, pool₀⟩ ∧
    OpenFuture (biosphereProcess .anticipatoryJianDao floor renew dExt dKey switchCost)
      (biosphereOpenTarget floor) ⟨.extractor, pool₀⟩ := by
  have hFloor0 : floor ≤ pool₀ := Nat.le_trans (Nat.le_add_right floor switchCost) hHead
  have hPostFloor : floor ≤ pool₀ - switchCost :=
    Becoming.Naturals.le_sub_of_add_le (Nat.add_comm floor switchCost ▸ hHead)
  have hStep1 :
      biosphereStep .anticipatoryJianDao floor renew dExt dKey switchCost ⟨.extractor, pool₀⟩ =
        ⟨.keystone, pool₀ - switchCost⟩ := by
    unfold biosphereStep
    cases hDec0 : Nat.decLe floor pool₀ with
    | isFalse hNot => exact absurd hFloor0 hNot
    | isTrue _ =>
      cases hDec1 : Nat.decLe (floor + switchCost) pool₀ with
      | isFalse hNot => exact absurd hHead hNot
      | isTrue _ => rfl
  have hAfter : ∀ t : Nat,
      biosphereOrbit .anticipatoryJianDao floor renew dExt dKey switchCost ⟨.extractor, pool₀⟩ (t + 1) =
        ⟨.keystone, (pool₀ - switchCost) + t * (renew - dKey)⟩ := by
    intro t
    induction t with
    | zero =>
      show biosphereStep .anticipatoryJianDao floor renew dExt dKey switchCost ⟨.extractor, pool₀⟩ =
        ⟨.keystone, (pool₀ - switchCost) + 0 * (renew - dKey)⟩
      rw [hStep1, Nat.zero_mul, Nat.add_zero]
    | succ k ih =>
      show biosphereStep .anticipatoryJianDao floor renew dExt dKey switchCost
          (biosphereOrbit .anticipatoryJianDao floor renew dExt dKey switchCost ⟨.extractor, pool₀⟩ (k + 1)) =
        ⟨.keystone, (pool₀ - switchCost) + (k + 1) * (renew - dKey)⟩
      rw [ih]
      unfold biosphereStep
      have hGe : floor ≤ (pool₀ - switchCost) + k * (renew - dKey) :=
        Nat.le_trans hPostFloor (Nat.le_add_right _ _)
      cases hDec : Nat.decLe floor ((pool₀ - switchCost) + k * (renew - dKey)) with
      | isFalse hNot => exact absurd hGe hNot
      | isTrue _ =>
        show (⟨.keystone, (((pool₀ - switchCost) + k * (renew - dKey)) + renew) - dKey⟩ : BiosphereState) =
          ⟨.keystone, (pool₀ - switchCost) + (k + 1) * (renew - dKey)⟩
        rw [nat_add_sub_assoc hSust, Nat.add_assoc, ← Nat.succ_mul]
  have hKer : Viability.Kernel (biosphereProcess .anticipatoryJianDao floor renew dExt dKey switchCost)
      (fun s => floor ≤ s.pool) ⟨.extractor, pool₀⟩ := by
    intro s hReach
    obtain ⟨t, ht⟩ := (reach_det_iff_orbit _ _ s).mp hReach
    rw [← ht]
    cases t with
    | zero => exact hFloor0
    | succ k =>
      dsimp only [biosphereOrbit] at hAfter
      rw [hAfter k]
      exact Nat.le_trans hPostFloor (Nat.le_add_right _ _)
  refine ⟨hAfter, hKer, ?_⟩
  intro s hReach g hg
  rw [hg]
  exact ⟨s, Reach.refl _ s, hKer s hReach⟩

/-- **Theorem 2.4 (`join_mediated_latency_overshoot_wall`):**
Direct zero-axiom join to `Becoming.DownstreamConcernAndMediatedReturn`: across any `L`-hop
ecological return chain `S`, whenever cumulative latency satisfies `K + 1 ≤ 2 * S.reserve`,
hedged latching preserves viability in both Boolean worlds; whenever
`2 * S.reserve + 1 ≤ K + 1`, NO reactive `AdaptiveMech` preserves viability across both states! -/
theorem join_mediated_latency_overshoot_wall
    {S' Dist : Type} (S : DownstreamConcernAndMediatedReturn.MediatedChainSpec)
    (M : CausalConeDownstream.AdaptiveMech S' (Option Bool) Bool Dist) (δ : Nat → Dist) :
    (DownstreamConcernAndMediatedReturn.mediatedLatency S + 1 ≤ 2 * S.reserve →
      (∀ t, 1 ≤ (CausalConeDownstream.coneOrbit
        (CausalConeDownstream.delayedSignalExt
          (DownstreamConcernAndMediatedReturn.mediatedLatency S) true)
        (CausalConeDownstream.hedgeLatchMech S.reserve) (fun _ => ()) 0 (S.reserve + 1) t).d) ∧
      (∀ t, 1 ≤ (CausalConeDownstream.coneOrbit
        (CausalConeDownstream.delayedSignalExt
          (DownstreamConcernAndMediatedReturn.mediatedLatency S) false)
        (CausalConeDownstream.hedgeLatchMech S.reserve) (fun _ => ()) 0 (S.reserve + 1) t).d)) ∧
    (2 * S.reserve + 1 ≤ DownstreamConcernAndMediatedReturn.mediatedLatency S + 1 →
      ¬ ((∀ t, 1 ≤ (CausalConeDownstream.coneOrbit
            (CausalConeDownstream.delayedSignalExt
              (DownstreamConcernAndMediatedReturn.mediatedLatency S) true)
            M δ 0 (S.reserve + 1) t).d) ∧
         (∀ t, 1 ≤ (CausalConeDownstream.coneOrbit
            (CausalConeDownstream.delayedSignalExt
              (DownstreamConcernAndMediatedReturn.mediatedLatency S) false)
            M δ 0 (S.reserve + 1) t).d))) :=
  ⟨fun hLe => (DownstreamConcernAndMediatedReturn.mediated_chain_viable_of_le_two_h S hLe).1,
   fun hGt => DownstreamConcernAndMediatedReturn.mediated_chain_impossible_of_gt_two_h S M δ hGt⟩

/-! ## §3. Limit 2 of Blind Evolution — Uncoupled Beings (`Clearing` / Retired Feeders) & Seat of `生生` -/

/-- **Theorem 3.1 (`infinite_horizon_selection_retains_clearer_over_dweller`):**
In the fixed Clearing model, assume `l` gives the withheld levels for `Clearing.clearerPart`
and `sig` is unrestricted. Every formation in the clearer's feeding closure stays supported
forever, and the clearer stays active forever. The dweller lies outside that closure and lacks
support at every `n + 2`. Comparing `Clearing.web.level` with `l`, feeding-closure-bounded
significance satisfies `Retains` at the clearer, while `Retains sig` fails at any supplied
standpoint `p`. -/
theorem infinite_horizon_selection_retains_clearer_over_dweller
    {Pos : Type} {l : Nat → Clearing.Place → Nat}
    (without : Clearing.flow.WithheldLevels Clearing.clearerPart Clearing.web l)
    {sig : Pos → Nat → Clearing.Formation → Prop} (unrestricted : Unrestricted sig) (p : Pos) :
    (∀ t f, Clearing.flow.WithinFeeding Clearing.web .clearer f → Clearing.web.Supported t f) ∧
    (∀ t, Clearing.web.active t .clearer) ∧
    (∀ n, ¬ Clearing.web.Supported (n + 2) .dweller) ∧
    ¬ Clearing.flow.WithinFeeding Clearing.web .clearer .dweller ∧
    Clearing.web.Retains (bounded (Clearing.flow.WithinFeeding Clearing.web)) .clearer
      Clearing.web.level l ∧
    ¬ Clearing.web.Retains sig p Clearing.web.level l :=
  have hSup := Clearing.closure_supported
  have hParts := Clearing.within_closure_yet_loses without unrestricted p
  ⟨hSup.1, hSup.2.1, hSup.2.2.1, hSup.2.2.2, hParts.1, hParts.2.1⟩

/-- **Theorem 3.2 (`retired_feeder_excluded_by_dynamic_dependence`):**
Assume `sig` is unrestricted and `p ≠ h`. From time `T` onward, whenever `h` is present it gives
no positive amount to any condition required by any formation. Compare paths `l` and `l'`.
The premise `only` says every admission under `l'` also holds under `l`, except possibly
admissions of `h` from `T` onward. At a witnessed time `t`, assume `admits : W.Admits (l' t) t h`
and `lost : ¬ W.Admits (l t) t h`. Then `W.Retains` at `p` for `l` versus `l'` holds for
time-indexed feeding dependence (`WithinFeedingFrom`) and fails for `sig`. -/
theorem retired_feeder_excluded_by_dynamic_dependence
    {F C : Type} {L : Flow F C} {W : Web F C}
    {sig : F → Nat → F → Prop} (unrestricted : Unrestricted sig) {p h : F}
    (ne : p ≠ h) {T : Nat}
    (quits : ∀ t x c, T ≤ t → W.requires t x c → h ∈ L.present t → ¬ 0 < L.give t h c)
    {l l' : Nat → C → Nat}
    (only : ∀ t f, W.Admits (l' t) t f → W.Admits (l t) t f ∨ (f = h ∧ T ≤ t)) {t : Nat}
    (admits : W.Admits (l' t) t h) (lost : ¬ W.Admits (l t) t h) :
    W.Retains (fun q s g => L.WithinFeedingFrom W s q g) p l l' ∧ ¬ W.Retains sig p l l' :=
  Flow.feedingFrom_parts unrestricted ne quits only admits lost

/-- In the non-entailment countermodel, `(egoPool, keystonePool)` are fixed core coordinates
held constant by both policies. The policy determines only the evolution of `strangerPool`. -/
structure UncoupledBiosphereState where
  egoPool : Nat
  keystonePool : Nat
  strangerPool : Nat

/-- Both policies hold the core fixed. `protectStranger` preserves the stranger pool and
`extractStranger` drains it by one per step until it reaches zero. -/
inductive StrangerPolicy where
  | protectStranger
  | extractStranger

/-- One step under `StrangerPolicy`. -/
def strangerStep (pol : StrangerPolicy) (s : UncoupledBiosphereState) : UncoupledBiosphereState :=
  match pol with
  | .protectStranger => s
  | .extractStranger =>
    match s.strangerPool with
    | 0 => ⟨s.egoPool, s.keystonePool, 0⟩
    | k + 1 => ⟨s.egoPool, s.keystonePool, k⟩

/-- Orbit under `strangerStep`. -/
abbrev strangerOrbit (pol : StrangerPolicy) (s₀ : UncoupledBiosphereState) (t : Nat) :
    UncoupledBiosphereState :=
  detOrbit (strangerStep pol) s₀ t

/-- Infinite-horizon viability law on the fixed core coordinates `(egoPool, keystonePool)`. -/
def InfiniteHorizonCoreViabilityLaw (floor rEgo rKey rStr : Nat) (_ : Unit)
    (pol : StrangerPolicy) : Prop :=
  ∀ t : Nat,
    floor ≤ (strangerOrbit pol ⟨rEgo, rKey, rStr⟩ t).egoPool ∧
    floor ≤ (strangerOrbit pol ⟨rEgo, rKey, rStr⟩ t).keystonePool

/-- Unrestricted `生生` target: ALSO preserves the uncoupled stranger above `floor` eternally. -/
def ProtectUncoupledStranger (floor rEgo rKey rStr : Nat) (pol : StrangerPolicy) : Prop :=
  ∀ t : Nat, floor ≤ (strangerOrbit pol ⟨rEgo, rKey, rStr⟩ t).strangerPool

/-- **Theorem 3.3 (`evolutionary_screening_paramIndep_of_uncoupled_stranger`):**
Assume `0 < floor`, `floor ≤ rEgo`, `floor ≤ rKey`, and `floor ≤ rStr`. Both policies hold
the core coordinates `(egoPool, keystonePool)` fixed at `(rEgo, rKey)` and satisfy the core
viability law forever. The protecting policy keeps the stranger at or above the floor forever.
The extracting policy leaves the stranger pool at zero at time `rStr` and fails protection.
The core viability law satisfies `ParamIndep` across policies, and its universal implication
to `ProtectUncoupledStranger` is false. -/
theorem evolutionary_screening_paramIndep_of_uncoupled_stranger
    (floor rEgo rKey rStr : Nat) (hFloorPos : 0 < floor)
    (hEgo : floor ≤ rEgo) (hKey : floor ≤ rKey) (hStr : floor ≤ rStr) :
    (∀ pol : StrangerPolicy, InfiniteHorizonCoreViabilityLaw floor rEgo rKey rStr () pol) ∧
    ProtectUncoupledStranger floor rEgo rKey rStr .protectStranger ∧
    (strangerOrbit .extractStranger ⟨rEgo, rKey, rStr⟩ rStr).strangerPool = 0 ∧
    ¬ ProtectUncoupledStranger floor rEgo rKey rStr .extractStranger ∧
    ParamIndep (InfiniteHorizonCoreViabilityLaw floor rEgo rKey rStr) ∧
    ¬ (∀ d pol, InfiniteHorizonCoreViabilityLaw floor rEgo rKey rStr d pol →
        ProtectUncoupledStranger floor rEgo rKey rStr pol) := by
  have hProtOrb : ∀ t : Nat,
      strangerOrbit .protectStranger ⟨rEgo, rKey, rStr⟩ t = ⟨rEgo, rKey, rStr⟩ := by
    intro t
    induction t with
    | zero => rfl
    | succ k ih =>
      show strangerStep .protectStranger (strangerOrbit .protectStranger ⟨rEgo, rKey, rStr⟩ k) = _
      rw [ih]
      rfl
  have hExtOrb : ∀ t : Nat,
      strangerOrbit .extractStranger ⟨rEgo, rKey, rStr⟩ t = ⟨rEgo, rKey, rStr - t⟩ := by
    intro t
    induction t with
    | zero =>
      show (⟨rEgo, rKey, rStr⟩ : UncoupledBiosphereState) = ⟨rEgo, rKey, rStr - 0⟩
      rw [Nat.sub_zero]
    | succ k ih =>
      show strangerStep .extractStranger (strangerOrbit .extractStranger ⟨rEgo, rKey, rStr⟩ k) =
        ⟨rEgo, rKey, rStr - (k + 1)⟩
      rw [ih]
      unfold strangerStep
      cases hSub : rStr - k with
      | zero =>
        have h0 : rStr - (k + 1) = 0 := by
          rw [← Becoming.Naturals.sub_sub, hSub]
        rw [h0]
      | succ m =>
        have hm : rStr - (k + 1) = m := by
          rw [← Becoming.Naturals.sub_sub, hSub]
          rfl
        rw [hm]
  have hLawAll : ∀ pol, InfiniteHorizonCoreViabilityLaw floor rEgo rKey rStr () pol := by
    intro pol t
    cases pol with
    | protectStranger =>
      rw [hProtOrb t]
      exact ⟨hEgo, hKey⟩
    | extractStranger =>
      rw [hExtOrb t]
      exact ⟨hEgo, hKey⟩
  have hProt : ProtectUncoupledStranger floor rEgo rKey rStr .protectStranger := by
    intro t
    rw [hProtOrb t]
    exact hStr
  have hExtZero : (strangerOrbit .extractStranger ⟨rEgo, rKey, rStr⟩ rStr).strangerPool = 0 := by
    rw [hExtOrb rStr]
    exact Nat.sub_self rStr
  have hExtNo : ¬ ProtectUncoupledStranger floor rEgo rKey rStr .extractStranger := by
    intro hP
    have hGe := hP rStr
    rw [hExtZero] at hGe
    exact Nat.not_lt_of_ge hGe hFloorPos
  have hInd : ParamIndep (InfiniteHorizonCoreViabilityLaw floor rEgo rKey rStr) :=
    fun _ _ pol' _ => hLawAll pol'
  refine ⟨hLawAll, hProt, hExtZero, hExtNo, hInd, ?_⟩
  intro hEnt
  exact EvaluativeIndependence.Independent.not_entails hInd hEnt hExtNo (hLawAll .protectStranger)

/-- **Theorem 3.4 (`boundaries_decompose_exact_step_to_shengsheng`):**
Direct zero-axiom join to `Becoming.Boundaries`: locates the exact structural step separating
bounded self-presupposition along any causal relation `rel` from unrestricted `生生`, namely
`BoundaryInvariant` (equivalent to `StandpointInvariant` once every formation lies within some
center's closure and each standpoint's presupposition is sub-true). -/
theorem boundaries_decompose_exact_step_to_shengsheng
    {F Pos : Type} (rel : F → F → Prop) (center : Pos → F)
    {sig : Pos → Nat → F → Prop}
    (centers : ∀ g, ∃ q, WithinClosure rel (center q) g)
    (presupposed : ∀ p, SubTrue (Boundary rel (center p)) (SignificantWithin sig p)) :
    (Unrestricted sig ↔
      ∀ p, SubTrue (Boundary rel (center p)) (SignificantWithin sig p) ∧
        BoundaryInvariant (Boundary rel (center p)) (SignificantWithin sig p)) ∧
    ((∀ p, BoundaryInvariant (Boundary rel (center p)) (SignificantWithin sig p)) ↔
      StandpointInvariant sig) :=
  ⟨unrestricted_iff_presupposed_along rel center,
   boundaryInvariant_iff_standpointInvariant centers presupposed⟩

/-! ## §4. Evolved Conscience (`良知`) in Animals & Information Systems -/

/-- Fast local internal evaluative signal (`良知` heuristic) selecting an ecological mode at step 0
without waiting `H_dep` steps for extinction feedback. -/
structure InternalConscience where
  approves : EcoMode → Bool

/-- Mode selected immediately at step 0 by an `InternalConscience`: chooses `.keystone` whenever
conscience approves `.keystone` and recoils from `.extractor`. -/
def conscienceSelectedMode (c : InternalConscience) : EcoMode :=
  match c.approves .keystone with
  | false => .extractor
  | true =>
    match c.approves .extractor with
    | false => .keystone
    | true => .extractor

/-- Predicate asserting an unalienated internal conscience aligned with keystone viability. -/
def UnalienatedConscience (c : InternalConscience) : Prop :=
  c.approves .keystone = true ∧ c.approves .extractor = false

/-- **Theorem 4.1 (`evolved_conscience_internalizes_long_horizon_viability`):**
Assume `UnalienatedConscience c`, `floor ≤ pool₀`, `dKey ≤ renew`, and `0 < rKey`.
Then `conscienceSelectedMode c = .keystone`. From `⟨pop₀, pool₀⟩`, the selected ecological
process satisfies the viability kernel for `ecoViable floor` and `OpenFuture` for
`ecoFlourishTarget floor popTarget`, for any supplied population target. -/
theorem evolved_conscience_internalizes_long_horizon_viability
    (c : InternalConscience) (hUnal : UnalienatedConscience c)
    (floor renew rExt rKey dExt dKey pop₀ pool₀ popTarget : Nat)
    (hFloor : floor ≤ pool₀) (hSust : dKey ≤ renew) (hGrow : 0 < rKey) :
    conscienceSelectedMode c = .keystone ∧
    Viability.Kernel (ecoProcess (conscienceSelectedMode c) floor renew rExt rKey dExt dKey)
      (ecoViable floor) ⟨pop₀, pool₀⟩ ∧
    OpenFuture (ecoProcess (conscienceSelectedMode c) floor renew rExt rKey dExt dKey)
      (ecoFlourishTarget floor popTarget) ⟨pop₀, pool₀⟩ := by
  have hMode : conscienceSelectedMode c = .keystone := by
    dsimp only [conscienceSelectedMode]
    rw [hUnal.1, hUnal.2]
  rw [hMode]
  have hK := keystone_orbit_closed_form floor renew rExt rKey dExt dKey pop₀ pool₀ popTarget
    hFloor hSust hGrow
  exact ⟨rfl, hK.2.1, hK.2.2⟩

/-- **Theorem 4.2 (`conscience_selection_across_generations`):**
Given `UnalienatedConscience cGood`, an `InternalConscience` `cMyopic` approving extraction
(`cMyopic.approves .extractor = true`), `0 < floor ≤ pool₀`, `0 < rKey`, `dKey ≤ renew < dExt`,
and `pool₀ < floor + K * (dExt - renew)`, at every `t = K + 1 + m` the extraction-approving
lineage's population is `0` while `cGood`'s population stays positive (`0 < pop`) and `floor ≤ pool`. -/
theorem conscience_selection_across_generations
    (cGood cMyopic : InternalConscience)
    (hGood : UnalienatedConscience cGood) (hMyopic : cMyopic.approves .extractor = true)
    (floor renew rExt rKey dExt dKey pop₀ pool₀ K : Nat)
    (hFloorPos : 0 < floor) (hFloor : floor ≤ pool₀) (hGrow : 0 < rKey)
    (hOver : renew < dExt) (hSust : dKey ≤ renew)
    (hExceed : pool₀ < floor + K * (dExt - renew)) :
    ∀ m : Nat,
      (ecoOrbit (conscienceSelectedMode cMyopic) floor renew rExt rKey dExt dKey
        ⟨pop₀, pool₀⟩ (K + 1 + m)).pop = 0 ∧
      0 < (ecoOrbit (conscienceSelectedMode cGood) floor renew rExt rKey dExt dKey
        ⟨pop₀, pool₀⟩ (K + 1 + m)).pop ∧
      floor ≤ (ecoOrbit (conscienceSelectedMode cGood) floor renew rExt rKey dExt dKey
        ⟨pop₀, pool₀⟩ (K + 1 + m)).pool := by
  have hMGood : conscienceSelectedMode cGood = .keystone := by
    dsimp only [conscienceSelectedMode]
    rw [hGood.1, hGood.2]
  have hMMyop : conscienceSelectedMode cMyopic = .extractor := by
    dsimp only [conscienceSelectedMode]
    rw [hMyopic]
    cases cMyopic.approves .keystone <;> rfl
  rw [hMGood, hMMyop]
  have hKey := keystone_orbit_closed_form floor renew rExt rKey dExt dKey pop₀ pool₀ 0
    hFloor hSust hGrow
  have hExt := long_horizon_eliminates_extractor floor renew rExt rKey dExt dKey pop₀ pool₀ K 0
    hFloorPos hOver hExceed
  intro m
  refine ⟨?_, ?_, ?_⟩
  · rw [hExt.1 m]
  · rw [hKey.1 (K + 1 + m)]
    show 0 < pop₀ + (K + 1 + m) * rKey
    have hPosT : 0 < K + 1 + m := by
      rw [Nat.add_right_comm]
      exact Nat.succ_pos (K + m)
    have hProd : 0 < (K + 1 + m) * rKey :=
      Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.mul_le_mul hPosT hGrow)
    exact Nat.lt_of_lt_of_le hProd (Nat.le_add_left _ pop₀)
  · rw [hKey.1 (K + 1 + m)]
    exact Nat.le_trans hFloor (Nat.le_add_right pool₀ _)

/-- Faithful substrate simulation morphism between two arbitrary information systems `(S₁, step₁, V₁)`
and `(S₂, step₂, V₂)` (e.g., mammalian neural circuit, avian/cetacean cognition, or artificial
guarded runtime). -/
structure SubstrateMorphism {S₁ S₂ : Type}
    (step₁ : S₁ → S₁) (V₁ : S₁ → Prop)
    (step₂ : S₂ → S₂) (V₂ : S₂ → Prop) where
  map : S₁ → S₂
  comm : ∀ s, map (step₁ s) = step₂ (map s)
  viable_iff : ∀ s, V₁ s ↔ V₂ (map s)

/-- **Theorem 4.3 (`substrate_universal_conscience_simulation`):**
A faithful step-and-viability simulation morphism `φ` commutes with each step and satisfies
`V₁ s ↔ V₂ (φ.map s)` at every source state. The map may be many-to-one. For every `s₀` and
time `t`, it maps the source orbit at `t` to the target orbit from `φ.map s₀` at `t`.
Source kernel membership at `s₀` is equivalent to target kernel membership at `φ.map s₀`. -/
theorem substrate_universal_conscience_simulation
    {S₁ S₂ : Type} {step₁ : S₁ → S₁} {V₁ : S₁ → Prop}
    {step₂ : S₂ → S₂} {V₂ : S₂ → Prop}
    (φ : SubstrateMorphism step₁ V₁ step₂ V₂) (s₀ : S₁) :
    (∀ t : Nat, φ.map (detOrbit step₁ s₀ t) = detOrbit step₂ (φ.map s₀) t) ∧
    (Viability.Kernel (detProcess step₁) V₁ s₀ ↔
      Viability.Kernel (detProcess step₂) V₂ (φ.map s₀)) := by
  have hOrb : ∀ t : Nat, φ.map (detOrbit step₁ s₀ t) = detOrbit step₂ (φ.map s₀) t := by
    intro t
    induction t with
    | zero => rfl
    | succ k ih =>
      show φ.map (step₁ (detOrbit step₁ s₀ k)) = step₂ (detOrbit step₂ (φ.map s₀) k)
      rw [φ.comm, ih]
  refine ⟨hOrb, ?_⟩
  constructor
  · intro hKer₂ s₂ hReach₂
    obtain ⟨t, ht⟩ := (reach_det_iff_orbit step₂ (φ.map s₀) s₂).mp hReach₂
    rw [← ht, ← hOrb t]
    exact (φ.viable_iff _).mp (hKer₂ _ ((reach_det_iff_orbit step₁ s₀ _).mpr ⟨t, rfl⟩))
  · intro hKer₁ s₁ hReach₁
    obtain ⟨t, ht⟩ := (reach_det_iff_orbit step₁ s₀ s₁).mp hReach₁
    rw [← ht]
    apply (φ.viable_iff _).mpr
    rw [hOrb t]
    exact hKer₁ _ ((reach_det_iff_orbit step₂ (φ.map s₀) _).mpr ⟨t, rfl⟩)

/-! ## §5. Three Formal Mechanisms of Alienation (`异化`) & Constructive De-Alienation (`致良知`) -/

/-- Bounded cognitive agent with an evolved conscience channel subject to three alienation modes:
1. `channelOpen`: whether dissonant feedback from affected systems reaches conscience;
2. `rPerceived` vs. `rAction`: whether perceived causal radius covers actual action footprint;
3. `wC * harmSignal` vs. `wP * proxyGain`: whether conscience resists external proxy override. -/
structure ConscienceConfig where
  channelOpen : Bool
  rPerceived : Nat
  rAction : Nat
  wC : Nat
  harmSignal : Nat
  wP : Nat
  proxyGain : Nat

/-- Predicate characterizing an unalienated, reality-coupled conscience configuration. -/
def UnalienatedConfig (cfg : ConscienceConfig) : Prop :=
  cfg.channelOpen = true ∧
  cfg.rAction ≤ cfg.rPerceived ∧
  cfg.wP * cfg.proxyGain ≤ cfg.wC * cfg.harmSignal

/-- Mode chosen by an agent under `ConscienceConfig`. -/
def configMode (cfg : ConscienceConfig) : EcoMode :=
  match cfg.channelOpen with
  | false => .extractor
  | true =>
    match Nat.decLe cfg.rAction cfg.rPerceived with
    | isFalse _ => .extractor
    | isTrue _ =>
      match Nat.decLe (cfg.wP * cfg.proxyGain) (cfg.wC * cfg.harmSignal) with
      | isFalse _ => .extractor
      | isTrue _ => .keystone

/-- Helper lemma: `configMode cfg = .keystone ↔ UnalienatedConfig cfg`. -/
private theorem configMode_keystone_iff (cfg : ConscienceConfig) :
    configMode cfg = .keystone ↔ UnalienatedConfig cfg := by
  unfold configMode UnalienatedConfig
  cases hCh : cfg.channelOpen with
  | false =>
    constructor
    · intro h; cases h
    · intro ⟨hTrue, _, _⟩; cases hTrue
  | true =>
    cases hRad : Nat.decLe cfg.rAction cfg.rPerceived with
    | isFalse hNotRad =>
      constructor
      · intro h; cases h
      · intro ⟨_, hR, _⟩; exact absurd hR hNotRad
    | isTrue hR =>
      cases hW : Nat.decLe (cfg.wP * cfg.proxyGain) (cfg.wC * cfg.harmSignal) with
      | isFalse hNotW =>
        constructor
        · intro h; cases h
        · intro ⟨_, _, hWLe⟩; exact absurd hWLe hNotW
      | isTrue hWLe =>
        exact ⟨fun _ => ⟨rfl, hR, hWLe⟩, fun _ => rfl⟩

/-- **Theorem 5.1 (`alienation_by_proxy_override_reopens_collapse`):**
Assume open feedback (`channelOpen = true`), a covered footprint (`rAction ≤ rPerceived`),
and a proxy override (`wC * harmSignal < wP * proxyGain`).
With `0 < floor`, `renew < dExt`, and `pool₀ < floor + K * (dExt - renew)`,
`configMode cfg = .extractor`, and from `⟨pop₀, pool₀⟩` both the viability kernel for
`ecoViable floor` and `OpenFuture` for `ecoFlourishTarget floor popTarget` fail. -/
theorem alienation_by_proxy_override_reopens_collapse
    (cfg : ConscienceConfig)
    (hOpen : cfg.channelOpen = true) (hRad : cfg.rAction ≤ cfg.rPerceived)
    (hOverride : cfg.wC * cfg.harmSignal < cfg.wP * cfg.proxyGain)
    (floor renew rExt rKey dExt dKey pop₀ pool₀ K popTarget : Nat)
    (hFloorPos : 0 < floor) (hOver : renew < dExt)
    (hExceed : pool₀ < floor + K * (dExt - renew)) :
    configMode cfg = .extractor ∧
    ¬ Viability.Kernel (ecoProcess (configMode cfg) floor renew rExt rKey dExt dKey)
        (ecoViable floor) ⟨pop₀, pool₀⟩ ∧
    ¬ OpenFuture (ecoProcess (configMode cfg) floor renew rExt rKey dExt dKey)
        (ecoFlourishTarget floor popTarget) ⟨pop₀, pool₀⟩ := by
  have hMode : configMode cfg = .extractor := by
    unfold configMode
    rw [hOpen]
    cases hDecR : Nat.decLe cfg.rAction cfg.rPerceived with
    | isFalse hNot => exact absurd hRad hNot
    | isTrue _ =>
      cases hDecW : Nat.decLe (cfg.wP * cfg.proxyGain) (cfg.wC * cfg.harmSignal) with
      | isTrue hLe => exact absurd hLe (Nat.not_le_of_gt hOverride)
      | isFalse _ => rfl
  rw [hMode]
  have hL := long_horizon_eliminates_extractor floor renew rExt rKey dExt dKey pop₀ pool₀ K popTarget
    hFloorPos hOver hExceed
  exact ⟨rfl, hL.2.1, hL.2.2⟩

/-- **Theorem 5.2 (`alienation_by_scale_mismatch_blinds_ancestral_conscience`):**
Assume `channelOpen = true` and `rPerceived < rAction`. The isolation control hypothesis
`hWeight : wP * proxyGain ≤ wC * harmSignal` confirms that conscience weighting remains intact.
With `0 < floor`, `renew < dExt`, and `pool₀ < floor + K * (dExt - renew)`,
`configMode cfg = .extractor`, and from `⟨pop₀, pool₀⟩` both the viability kernel for
`ecoViable floor` and `OpenFuture` for `ecoFlourishTarget floor popTarget` fail. -/
theorem alienation_by_scale_mismatch_blinds_ancestral_conscience
    (cfg : ConscienceConfig)
    (hOpen : cfg.channelOpen = true)
    (hScale : cfg.rPerceived < cfg.rAction)
    (hWeight : cfg.wP * cfg.proxyGain ≤ cfg.wC * cfg.harmSignal)
    (floor renew rExt rKey dExt dKey pop₀ pool₀ K popTarget : Nat)
    (hFloorPos : 0 < floor) (hOver : renew < dExt)
    (hExceed : pool₀ < floor + K * (dExt - renew)) :
    configMode cfg = .extractor ∧
    ¬ Viability.Kernel (ecoProcess (configMode cfg) floor renew rExt rKey dExt dKey)
        (ecoViable floor) ⟨pop₀, pool₀⟩ ∧
    ¬ OpenFuture (ecoProcess (configMode cfg) floor renew rExt rKey dExt dKey)
        (ecoFlourishTarget floor popTarget) ⟨pop₀, pool₀⟩ := by
  have _ := hWeight
  have hMode : configMode cfg = .extractor := by
    unfold configMode
    rw [hOpen]
    cases hDecR : Nat.decLe cfg.rAction cfg.rPerceived with
    | isTrue hLe => exact absurd hLe (Nat.not_le_of_gt hScale)
    | isFalse _ => rfl
  rw [hMode]
  have hL := long_horizon_eliminates_extractor floor renew rExt rKey dExt dKey pop₀ pool₀ K popTarget
    hFloorPos hOver hExceed
  exact ⟨rfl, hL.2.1, hL.2.2⟩

/-- **Theorem 5.3 (`alienation_by_sealed_feedback_silences_conscience`):**
Assume `channelOpen = false`. The isolation control hypotheses `hRad : rAction ≤ rPerceived`
and `hWeight : wP * proxyGain ≤ wC * harmSignal` confirm that footprint coverage and conscience
weighting remain intact.
With `0 < floor`, `renew < dExt`, and `pool₀ < floor + K * (dExt - renew)`,
`configMode cfg = .extractor`, and from `⟨pop₀, pool₀⟩` both the viability kernel for
`ecoViable floor` and `OpenFuture` for `ecoFlourishTarget floor popTarget` fail. -/
theorem alienation_by_sealed_feedback_silences_conscience
    (cfg : ConscienceConfig)
    (hClosed : cfg.channelOpen = false)
    (hRad : cfg.rAction ≤ cfg.rPerceived)
    (hWeight : cfg.wP * cfg.proxyGain ≤ cfg.wC * cfg.harmSignal)
    (floor renew rExt rKey dExt dKey pop₀ pool₀ K popTarget : Nat)
    (hFloorPos : 0 < floor) (hOver : renew < dExt)
    (hExceed : pool₀ < floor + K * (dExt - renew)) :
    configMode cfg = .extractor ∧
    ¬ Viability.Kernel (ecoProcess (configMode cfg) floor renew rExt rKey dExt dKey)
        (ecoViable floor) ⟨pop₀, pool₀⟩ ∧
    ¬ OpenFuture (ecoProcess (configMode cfg) floor renew rExt rKey dExt dKey)
        (ecoFlourishTarget floor popTarget) ⟨pop₀, pool₀⟩ := by
  have _ := hRad
  have _ := hWeight
  have hMode : configMode cfg = .extractor := by
    unfold configMode
    rw [hClosed]
  rw [hMode]
  have hL := long_horizon_eliminates_extractor floor renew rExt rKey dExt dKey pop₀ pool₀ K popTarget
    hFloorPos hOver hExceed
  exact ⟨rfl, hL.2.1, hL.2.2⟩

/-- **Theorem 5.4 (`three_way_alienation_and_de_alienation_dichotomy`):**
Exact constructive necessity and sufficiency of unalienated causal pass-through:
under `0 < floor ≤ pool₀`, `0 < rKey`, `dKey ≤ renew < dExt`, and `pool₀ < floor + K * (dExt - renew)`,
`UnalienatedConfig cfg` holds IF AND ONLY IF `Viability.Kernel` holds (and implies eternal
`OpenFuture` for every `popTarget`). Violating any single condition breaks viability! -/
theorem three_way_alienation_and_de_alienation_dichotomy
    (cfg : ConscienceConfig)
    (floor renew rExt rKey dExt dKey pop₀ pool₀ K popTarget : Nat)
    (hFloorPos : 0 < floor) (hFloor : floor ≤ pool₀) (hGrow : 0 < rKey)
    (hSust : dKey ≤ renew) (hOver : renew < dExt)
    (hExceed : pool₀ < floor + K * (dExt - renew)) :
    (UnalienatedConfig cfg ↔
      Viability.Kernel (ecoProcess (configMode cfg) floor renew rExt rKey dExt dKey)
        (ecoViable floor) ⟨pop₀, pool₀⟩) ∧
    (UnalienatedConfig cfg →
      OpenFuture (ecoProcess (configMode cfg) floor renew rExt rKey dExt dKey)
        (ecoFlourishTarget floor popTarget) ⟨pop₀, pool₀⟩) := by
  have hK := keystone_orbit_closed_form floor renew rExt rKey dExt dKey pop₀ pool₀ popTarget
    hFloor hSust hGrow
  have hL := long_horizon_eliminates_extractor floor renew rExt rKey dExt dKey pop₀ pool₀ K popTarget
    hFloorPos hOver hExceed
  constructor
  · constructor
    · intro hU
      rw [(configMode_keystone_iff cfg).mpr hU]
      exact hK.2.1
    · intro hKer
      cases hM : configMode cfg with
      | keystone => exact (configMode_keystone_iff cfg).mp hM
      | extractor =>
        rw [hM] at hKer
        exact absurd hKer hL.2.1
  · intro hU
    rw [(configMode_keystone_iff cfg).mpr hU]
    exact hK.2.2

/-- State for timed de-alienation ("致良知 / 及时回头"): runs `.extractor` while `stepIdx < tTurn`,
then switches to `.keystone` from `tTurn` onward (provided pool has not already breached `floor`). -/
structure RecoveryState where
  stepIdx : Nat
  pool : Nat

/-- Step function for timed de-alienation at `tTurn`. -/
def recoveryStep (tTurn floor renew dExt dKey : Nat) (s : RecoveryState) : RecoveryState :=
  match Nat.decLe floor s.pool with
  | isFalse _ => ⟨s.stepIdx + 1, 0⟩
  | isTrue _ =>
    match Nat.decLe tTurn s.stepIdx with
    | isFalse _ => ⟨s.stepIdx + 1, (s.pool + renew) - dExt⟩
    | isTrue _ => ⟨s.stepIdx + 1, (s.pool + renew) - dKey⟩

/-- Deterministic process for timed de-alienation. -/
abbrev recoveryProcess (tTurn floor renew dExt dKey : Nat) : Process RecoveryState Unit :=
  detProcess (recoveryStep tTurn floor renew dExt dKey)

/-- Orbit for timed de-alienation. -/
abbrev recoveryOrbit (tTurn floor renew dExt dKey : Nat) (s₀ : RecoveryState) (t : Nat) :
    RecoveryState :=
  detOrbit (recoveryStep tTurn floor renew dExt dKey) s₀ t

/-- **Theorem 5.5 (`de_alienation_recovery_requires_headroom`):**
Assume `0 < floor`, `dKey ≤ renew`, and `renew < dExt`. From `⟨0, pool₀⟩`, switching at
`tTurn` with `floor + tTurn * (dExt - renew) ≤ pool₀` gives the viability kernel for
`floor ≤ pool`. If `pool₀ < floor + tTurn * (dExt - renew)`, the pool is zero at every
`tTurn + 1 + m` and the initial state fails the kernel. -/
theorem de_alienation_recovery_requires_headroom
    (tTurn floor renew dExt dKey pool₀ : Nat)
    (hFloorPos : 0 < floor) (hSust : dKey ≤ renew) (hOver : renew < dExt) :
    (floor + tTurn * (dExt - renew) ≤ pool₀ →
      Viability.Kernel (recoveryProcess tTurn floor renew dExt dKey)
        (fun s => floor ≤ s.pool) ⟨0, pool₀⟩) ∧
    (pool₀ < floor + tTurn * (dExt - renew) →
      (∀ m : Nat, (recoveryOrbit tTurn floor renew dExt dKey ⟨0, pool₀⟩ (tTurn + 1 + m)).pool = 0) ∧
      ¬ Viability.Kernel (recoveryProcess tTurn floor renew dExt dKey)
          (fun s => floor ≤ s.pool) ⟨0, pool₀⟩) := by
  have hIdx : ∀ t : Nat, (recoveryOrbit tTurn floor renew dExt dKey ⟨0, pool₀⟩ t).stepIdx = t := by
    intro t
    induction t with
    | zero => rfl
    | succ k ih =>
      show (recoveryStep tTurn floor renew dExt dKey
          (recoveryOrbit tTurn floor renew dExt dKey ⟨0, pool₀⟩ k)).stepIdx = k + 1
      unfold recoveryStep
      cases Nat.decLe floor (recoveryOrbit tTurn floor renew dExt dKey ⟨0, pool₀⟩ k).pool with
      | isFalse _ => exact congrArg (· + 1) ih
      | isTrue _ =>
        cases Nat.decLe tTurn (recoveryOrbit tTurn floor renew dExt dKey ⟨0, pool₀⟩ k).stepIdx <;>
          exact congrArg (· + 1) ih
  constructor
  · intro hEarly
    have hPre : ∀ t : Nat, t ≤ tTurn →
        (recoveryOrbit tTurn floor renew dExt dKey ⟨0, pool₀⟩ t).pool =
          pool₀ - t * (dExt - renew) ∧
        floor ≤ (recoveryOrbit tTurn floor renew dExt dKey ⟨0, pool₀⟩ t).pool := by
      intro t ht
      induction t with
      | zero =>
        refine ⟨?_, Nat.le_trans (Nat.le_add_right floor _) hEarly⟩
        show pool₀ = pool₀ - 0 * (dExt - renew)
        rw [Nat.zero_mul, Nat.sub_zero]
      | succ k ih =>
        obtain ⟨ihEq, ihFl⟩ := ih (Nat.le_trans (Nat.le_succ k) ht)
        have hEq : (recoveryOrbit tTurn floor renew dExt dKey ⟨0, pool₀⟩ (k + 1)).pool =
            pool₀ - (k + 1) * (dExt - renew) := by
          show (recoveryStep tTurn floor renew dExt dKey
              (recoveryOrbit tTurn floor renew dExt dKey ⟨0, pool₀⟩ k)).pool = _
          unfold recoveryStep
          cases hDecF : Nat.decLe floor (recoveryOrbit tTurn floor renew dExt dKey ⟨0, pool₀⟩ k).pool with
          | isFalse hNot => exact absurd ihFl hNot
          | isTrue _ =>
            cases hDecT : Nat.decLe tTurn (recoveryOrbit tTurn floor renew dExt dKey ⟨0, pool₀⟩ k).stepIdx with
            | isTrue hGe =>
              rw [hIdx k] at hGe
              exact absurd hGe (Nat.not_le_of_gt ht)
            | isFalse _ =>
              show ((recoveryOrbit tTurn floor renew dExt dKey ⟨0, pool₀⟩ k).pool + renew) - dExt = _
              rw [ihEq, nat_add_sub_eq_sub_sub (Nat.le_of_lt hOver),
                Becoming.Naturals.sub_sub, ← Nat.succ_mul]
        refine ⟨hEq, ?_⟩
        rw [hEq]
        have hMul : (k + 1) * (dExt - renew) ≤ tTurn * (dExt - renew) :=
          Nat.mul_le_mul_right (dExt - renew) ht
        have hAdd : floor + (k + 1) * (dExt - renew) ≤ pool₀ :=
          Nat.le_trans (Nat.add_le_add_left hMul floor) hEarly
        exact Becoming.Naturals.le_sub_of_add_le (Nat.add_comm floor _ ▸ hAdd)
    have hAll : ∀ t : Nat,
        floor ≤ (recoveryOrbit tTurn floor renew dExt dKey ⟨0, pool₀⟩ t).pool := by
      intro t
      cases Nat.decLe t tTurn with
      | isTrue hLe => exact (hPre t hLe).2
      | isFalse hNot =>
        have hGt : tTurn ≤ t := Nat.le_of_lt (Nat.gt_of_not_le hNot)
        have hDiff : tTurn + (t - tTurn) = t := Becoming.Naturals.add_sub_of_le hGt
        rw [← hDiff]
        generalize t - tTurn = m
        induction m with
        | zero =>
          rw [Nat.add_zero]
          exact (hPre tTurn (Nat.le_refl tTurn)).2
        | succ j ih =>
          rw [← Nat.add_assoc]
          show floor ≤ (recoveryStep tTurn floor renew dExt dKey
              (recoveryOrbit tTurn floor renew dExt dKey ⟨0, pool₀⟩ (tTurn + j))).pool
          unfold recoveryStep
          cases hDecF : Nat.decLe floor
              (recoveryOrbit tTurn floor renew dExt dKey ⟨0, pool₀⟩ (tTurn + j)).pool with
          | isFalse hNotF => exact absurd ih hNotF
          | isTrue _ =>
            cases hDecT : Nat.decLe tTurn (recoveryOrbit tTurn floor renew dExt dKey ⟨0, pool₀⟩ (tTurn + j)).stepIdx with
            | isFalse hNotT =>
              apply False.elim
              apply hNotT
              rw [hIdx (tTurn + j)]
              exact Nat.le_add_right tTurn j
            | isTrue _ =>
              show floor ≤ ((recoveryOrbit tTurn floor renew dExt dKey ⟨0, pool₀⟩ (tTurn + j)).pool + renew) - dKey
              rw [nat_add_sub_assoc hSust]
              exact Nat.le_trans ih (Nat.le_add_right _ _)
    intro s hReach
    obtain ⟨t, ht⟩ := (reach_det_iff_orbit _ _ s).mp hReach
    rw [← ht]
    exact hAll t
  · intro hLate
    have hPreBound : ∀ t : Nat, t ≤ tTurn →
        (recoveryOrbit tTurn floor renew dExt dKey ⟨0, pool₀⟩ t).pool ≤
          pool₀ - t * (dExt - renew) := by
      intro t ht
      induction t with
      | zero =>
        show pool₀ ≤ pool₀ - 0 * (dExt - renew)
        rw [Nat.zero_mul, Nat.sub_zero]
        exact Nat.le_refl pool₀
      | succ k ih =>
        have ih' := ih (Nat.le_trans (Nat.le_succ k) ht)
        show (recoveryStep tTurn floor renew dExt dKey
            (recoveryOrbit tTurn floor renew dExt dKey ⟨0, pool₀⟩ k)).pool ≤
          pool₀ - (k + 1) * (dExt - renew)
        unfold recoveryStep
        cases hDecF : Nat.decLe floor
            (recoveryOrbit tTurn floor renew dExt dKey ⟨0, pool₀⟩ k).pool with
        | isFalse _ => exact Nat.zero_le _
        | isTrue _ =>
          cases hDecT : Nat.decLe tTurn (recoveryOrbit tTurn floor renew dExt dKey ⟨0, pool₀⟩ k).stepIdx with
          | isTrue hGe =>
            rw [hIdx k] at hGe
            exact absurd hGe (Nat.not_le_of_gt ht)
          | isFalse _ =>
            show ((recoveryOrbit tTurn floor renew dExt dKey ⟨0, pool₀⟩ k).pool + renew) - dExt ≤
              pool₀ - (k + 1) * (dExt - renew)
            rw [nat_add_sub_eq_sub_sub (Nat.le_of_lt hOver)]
            have h1 := Nat.sub_le_sub_right ih' (dExt - renew)
            rw [Becoming.Naturals.sub_sub, ← Nat.succ_mul] at h1
            exact h1
    have hBelowT : (recoveryOrbit tTurn floor renew dExt dKey ⟨0, pool₀⟩ tTurn).pool < floor := by
      have hSubLt : pool₀ - tTurn * (dExt - renew) < floor := by
        cases Nat.decLe (tTurn * (dExt - renew)) pool₀ with
        | isFalse hNot =>
          rw [Becoming.sub_eq_zero_of_le (Nat.le_of_lt (Nat.gt_of_not_le hNot))]
          exact hFloorPos
        | isTrue hGe =>
          have hAdd :
              (pool₀ - tTurn * (dExt - renew)) + tTurn * (dExt - renew) <
              floor + tTurn * (dExt - renew) := by
            rw [Becoming.Naturals.sub_add_cancel hGe]
            exact hLate
          exact Nat.lt_of_add_lt_add_right hAdd
      exact Nat.lt_of_le_of_lt (hPreBound tTurn (Nat.le_refl tTurn)) hSubLt
    have hCrash : ∀ m : Nat,
        (recoveryOrbit tTurn floor renew dExt dKey ⟨0, pool₀⟩ (tTurn + 1 + m)).pool = 0 := by
      intro m
      induction m with
      | zero =>
        rw [Nat.add_zero]
        show (recoveryStep tTurn floor renew dExt dKey
            (recoveryOrbit tTurn floor renew dExt dKey ⟨0, pool₀⟩ tTurn)).pool = 0
        unfold recoveryStep
        cases hDecF : Nat.decLe floor
            (recoveryOrbit tTurn floor renew dExt dKey ⟨0, pool₀⟩ tTurn).pool with
        | isTrue hLe => exact absurd hLe (Nat.not_le_of_gt hBelowT)
        | isFalse _ => rfl
      | succ j ih =>
        show (recoveryStep tTurn floor renew dExt dKey
            (recoveryOrbit tTurn floor renew dExt dKey ⟨0, pool₀⟩ (tTurn + 1 + j))).pool = 0
        unfold recoveryStep
        cases hDecF : Nat.decLe floor (recoveryOrbit tTurn floor renew dExt dKey ⟨0, pool₀⟩ (tTurn + 1 + j)).pool with
        | isTrue hLe =>
          rw [ih] at hLe
          exact absurd hLe (Nat.not_le_of_gt hFloorPos)
        | isFalse _ => rfl
    refine ⟨hCrash, ?_⟩
    intro hKer
    have hReach : Reach (recoveryProcess tTurn floor renew dExt dKey) ⟨0, pool₀⟩
        (recoveryOrbit tTurn floor renew dExt dKey ⟨0, pool₀⟩ (tTurn + 1)) :=
      (reach_det_iff_orbit _ _ _).mpr ⟨tTurn + 1, rfl⟩
    have hGe := hKer _ hReach
    dsimp only [ecoViable] at hGe
    have hC0 := hCrash 0
    rw [Nat.add_zero] at hC0
    rw [hC0] at hGe
    exact Nat.not_lt_of_ge hGe hFloorPos

/-! ## §6. Firewalls 1 & 2 and Unified L1 Master Theorem -/

open PremiseRecognition in
/-- **Theorem 6.1 (`evolutionary_firewall1_finite_calm_never_certifies`):**
For every `upStream`, `drainMax`, and finite horizon `T`, both traces observe `upStream`
at every time and agree as full states through `T`. The good trace satisfies `conePlantPremise`
forever. At every `T + 1 + k`, the bad trace violates the reserve/breach/drain conjunction.
On every bad-trace prefix through `T`, each sound upstream monitor returns `refutes = false`
and verdict `.u`. -/
theorem evolutionary_firewall1_finite_calm_never_certifies
    (upStream : Nat → Nat) (drainMax T : Nat) :
    ∃ trGood trBad : Nat → PremiseRecognition.ConePlantState,
      (∀ t, PremiseRecognition.conePlantUpObs (trGood t) = upStream t) ∧
      (∀ t, PremiseRecognition.conePlantUpObs (trBad t) = upStream t) ∧
      (∀ t, t ≤ T → trGood t = trBad t) ∧
      PremiseRecognition.conePlantPremise drainMax trGood ∧
      (∀ k, ¬ (0 < (trBad (T + 1 + k)).downReserve ∧
        (trBad (T + 1 + k)).downBreach = false ∧
        (trBad (T + 1 + k)).downReserve - (trBad (T + 1 + k + 1)).downReserve ≤ drainMax)) ∧
      (∀ m : PremiseRecognition.PremiseMonitor Nat,
        PremiseRecognition.MonitorSound (PremiseRecognition.conePlantPremise drainMax)
          PremiseRecognition.conePlantUpObs m →
        ∀ t, t ≤ T →
          m.refutes (PremiseRecognition.tracePrefix
            (PremiseRecognition.upStreamOf PremiseRecognition.conePlantUpObs trBad) t) = false ∧
          PremiseRecognition.monitorVerdict m
            (PremiseRecognition.tracePrefix
              (PremiseRecognition.upStreamOf PremiseRecognition.conePlantUpObs trBad) t) =
            Undecided.Value.u) := by
  let dGood : Nat → Nat := fun _ => 0
  let dBad : Nat → Nat := fun t => if Nat.blt t T then 0 else drainMax + 1
  let trGood := conePlantRun upStream (drainMax + 1) drainMax dGood
  let trBad := conePlantRun upStream (drainMax + 1) drainMax dBad
  have hAgreeDown : ∀ t, t ≤ T →
      downSeq (drainMax + 1) drainMax dGood t = downSeq (drainMax + 1) drainMax dBad t := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      have htLe : t ≤ T := Nat.le_trans (Nat.le_succ t) ht
      have hlt : t < T := ht
      have hih := ih htLe
      have hblt : Nat.blt t T = true := CoreHelpers.natBlt_true_iff.mpr hlt
      have hd : dBad t = 0 := by
        show (if Nat.blt t T then 0 else drainMax + 1) = 0
        rw [hblt]
        rfl
      show (let prev := downSeq (drainMax + 1) drainMax dGood t
            (prev.1 - 0, Nat.blt drainMax (prev.1 - (prev.1 - 0)))) =
           (let prev := downSeq (drainMax + 1) drainMax dBad t
            (prev.1 - dBad t, Nat.blt drainMax (prev.1 - (prev.1 - dBad t))))
      rw [hd, hih]
  have hAgree : ∀ t, t ≤ T → trGood t = trBad t := by
    intro t ht
    unfold trGood trBad conePlantRun
    rw [hAgreeDown t ht]
  have hGoodPrem : conePlantPremise drainMax trGood :=
    conePlantRun_premise_of_zero upStream (Nat.succ_pos drainMax)
  have hGoodT : (downSeq (drainMax + 1) drainMax dBad T).1 = drainMax + 1 := by
    have heq := (hAgreeDown T (Nat.le_refl T)).symm
    have hconst : ∀ s, (downSeq (drainMax + 1) drainMax dGood s).1 = drainMax + 1 := by
      intro s
      induction s with
      | zero => rfl
      | succ s ih =>
        show (downSeq (drainMax + 1) drainMax dGood s).1 - 0 = drainMax + 1
        exact (Nat.sub_zero _).trans ih
    exact (congrArg Prod.fst heq).trans (hconst T)
  have hBadT1 : (trBad (T + 1)).downReserve = 0 := by
    show (downSeq (drainMax + 1) drainMax dBad T).1 - dBad T = 0
    have hfalse : Nat.blt T T = false := CoreHelpers.natBlt_false_iff.mpr (Nat.le_refl T)
    have hd : dBad T = drainMax + 1 := by
      show (if Nat.blt T T then 0 else drainMax + 1) = drainMax + 1
      rw [hfalse]
      rfl
    rw [hGoodT, hd]
    exact sub_eq_zero_of_le (Nat.le_refl (drainMax + 1))
  have hBadZero : ∀ k, (trBad (T + 1 + k)).downReserve = 0 := by
    intro k
    induction k with
    | zero => exact hBadT1
    | succ k ih =>
      show (downSeq (drainMax + 1) drainMax dBad (T + 1 + k)).1 - dBad (T + 1 + k) = 0
      have ih' : (downSeq (drainMax + 1) drainMax dBad (T + 1 + k)).1 = 0 := ih
      rw [ih']
      exact Nat.zero_sub _
  refine ⟨trGood, trBad, fun _ => rfl, fun _ => rfl, hAgree, hGoodPrem,
    fun k h => Nat.lt_irrefl 0 ((hBadZero k) ▸ h.1), ?_⟩
  intro m hm t ht
  have hngl := no_green_light_from_agreement (conePlantPremise drainMax) conePlantUpObs T
    trGood trBad hGoodPrem (fun s hs => congrArg conePlantUpObs (hAgree s hs)) m hm t ht
  exact ⟨hngl.1, hngl.2.1⟩

/-- **Theorem 6.2 (`evolutionary_firewall2_conscience_selection_never_entails_transcendent_universality`):**
Firewall 2: any satisfiable descriptive evolutionary law (`ParamIndep law`) together with a
counter-valuation `v₀` violating normative target `Target` never entails `Target`
(`EvaluativeIndependence.Independent.not_entails`). -/
theorem evolutionary_firewall2_conscience_selection_never_entails_transcendent_universality
    {D V : Type} {law : D → V → Prop} {Target : V → Prop}
    (hInd : ParamIndep law)
    {d : D} {v v₀ : V} (hSat : law d v) (hCounter : ¬ Target v₀) :
    ¬ (∀ d' v', law d' v' → Target v') :=
  fun hEnt => EvaluativeIndependence.Independent.not_entails hInd hEnt hCounter hSat

/-- **Theorem 6.3 (`evolutionary_way_core_master_theorem`):**
Closed numerical L1 witness (the conjunction below specifies the included projections):
1. Horizon crossover phase flip on `⟨1, 5⟩` (`floor = 2, renew = 1, rExt = 3, rKey = 1, dExt = 2, dKey = 1`,
   `H_short = 3`, `K = 4`): short horizon `1..3` selects `extractor`, long horizon `≥ 5` kills
   `extractor` (`pop = 0`) while keystone population is positive;
2. Shock-resilient biodiversity vs. brittle monoculture on a stream calm before step 2 and shocked from step 2 onward;
3. Limit 1: single biosphere reactive AG EF failure versus anticipatory viability and AG EF;
4. Limit 2: infinite-horizon `evolutionary_screening_paramIndep_of_uncoupled_stranger` (`not_entails`);
5. Evolved conscience internalization, three-way alienation/de-alienation dichotomy (`UnalienatedConfig`),
   early vs. late de-alienation recovery window, and Firewall 1 (`PremiseRecognition`). -/
theorem evolutionary_way_core_master_theorem :
    ((∀ t : Nat, 1 ≤ t → t ≤ 3 →
        (ecoOrbit .keystone 2 1 3 1 2 1 ⟨1, 5⟩ t).pop <
        (ecoOrbit .extractor 2 1 3 1 2 1 ⟨1, 5⟩ t).pop) ∧
      (∀ m : Nat,
        (ecoOrbit .extractor 2 1 3 1 2 1 ⟨1, 5⟩ (4 + 1 + m)).pop = 0 ∧
        0 < (ecoOrbit .keystone 2 1 3 1 2 1 ⟨1, 5⟩ (4 + 1 + m)).pop)) ∧
    ((∀ t : Nat, 1 ≤ t → t ≤ 2 →
        (shockOrbit .diverseKeystone (fun n => Nat.ble 2 n) 3 1 ⟨0, 2⟩ t).mass <
        (shockOrbit .monoculture (fun n => Nat.ble 2 n) 3 1 ⟨0, 2⟩ t).mass) ∧
      ¬ Viability.Kernel (shockProcess .monoculture (fun n => Nat.ble 2 n) 3 1)
          (fun s => 2 ≤ s.mass) ⟨0, 2⟩ ∧
      Viability.Kernel (shockProcess .diverseKeystone (fun n => Nat.ble 2 n) 3 1)
          (fun s => 2 ≤ s.mass) ⟨0, 2⟩) ∧
    (¬ OpenFuture (biosphereProcess .reactiveTrial 2 1 2 1 1)
        (biosphereOpenTarget 2) ⟨.extractor, 5⟩ ∧
      Viability.Kernel (biosphereProcess .anticipatoryJianDao 2 1 2 1 1)
        (fun s => 2 ≤ s.pool) ⟨.extractor, 5⟩ ∧
      OpenFuture (biosphereProcess .anticipatoryJianDao 2 1 2 1 1)
        (biosphereOpenTarget 2) ⟨.extractor, 5⟩) ∧
    (¬ (∀ d pol, InfiniteHorizonCoreViabilityLaw 2 4 4 4 d pol →
        ProtectUncoupledStranger 2 4 4 4 pol)) ∧
    (Viability.Kernel (ecoProcess (configMode ⟨true, 5, 3, 2, 4, 1, 5⟩) 2 1 3 1 2 1)
        (ecoViable 2) ⟨1, 5⟩ ∧
      ¬ Viability.Kernel (ecoProcess (configMode ⟨true, 5, 3, 1, 4, 2, 5⟩) 2 1 3 1 2 1)
        (ecoViable 2) ⟨1, 5⟩ ∧
      ¬ Viability.Kernel (ecoProcess (configMode ⟨true, 2, 3, 2, 4, 1, 5⟩) 2 1 3 1 2 1)
        (ecoViable 2) ⟨1, 5⟩ ∧
      ¬ Viability.Kernel (ecoProcess (configMode ⟨false, 5, 3, 2, 4, 1, 5⟩) 2 1 3 1 2 1)
        (ecoViable 2) ⟨1, 5⟩ ∧
      Viability.Kernel (recoveryProcess 3 2 1 2 1) (fun s => 2 ≤ s.pool) ⟨0, 5⟩ ∧
      ¬ Viability.Kernel (recoveryProcess 4 2 1 2 1) (fun s => 2 ≤ s.pool) ⟨0, 5⟩) ∧
    (∃ trGood trBad : Nat → PremiseRecognition.ConePlantState,
      (∀ t, t ≤ 3 → trGood t = trBad t) ∧
      PremiseRecognition.conePlantPremise 1 trGood ∧
      (∀ k, ¬ (0 < (trBad (3 + 1 + k)).downReserve ∧
        (trBad (3 + 1 + k)).downBreach = false ∧
        (trBad (3 + 1 + k)).downReserve - (trBad (3 + 1 + k + 1)).downReserve ≤ 1))) := by
  have hFlip := horizon_crossover_phase_flip 2 1 3 1 2 1 1 5 3 4 10
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hShock := diverse_keystone_survives_changing_shocks_vs_monoculture
    (fun n => Nat.ble 2 n) 2 3 1 2 2 2
    (by decide) (by decide) (by decide)
    (fun k hk => by
      cases k with
      | zero => rfl
      | succ j =>
        cases j with
        | zero => rfl
        | succ m => exact absurd hk (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le m)))))
    rfl
  have hReact := reactive_post_hoc_selection_dies_on_single_biosphere 2 1 2 1 1 5 4
    (by decide) (by decide) (by decide)
  have hJian := anticipatory_jiandao_preserves_single_biosphere 2 1 2 1 1 5
    (by decide) (by decide)
  have hStr := evolutionary_screening_paramIndep_of_uncoupled_stranger 2 4 4 4
    (by decide) (by decide) (by decide) (by decide)
  have hUnal := (three_way_alienation_and_de_alienation_dichotomy
    ⟨true, 5, 3, 2, 4, 1, 5⟩ 2 1 3 1 2 1 1 5 4 10
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1.mp
    ⟨rfl, by decide, by decide⟩
  have hProxy := (alienation_by_proxy_override_reopens_collapse
    ⟨true, 5, 3, 1, 4, 2, 5⟩ rfl (by decide) (by decide)
    2 1 3 1 2 1 1 5 4 10 (by decide) (by decide) (by decide)).2.1
  have hScale := (alienation_by_scale_mismatch_blinds_ancestral_conscience
    ⟨true, 2, 3, 2, 4, 1, 5⟩ rfl (by decide) (by decide)
    2 1 3 1 2 1 1 5 4 10 (by decide) (by decide) (by decide)).2.1
  have hSeal := (alienation_by_sealed_feedback_silences_conscience
    ⟨false, 5, 3, 2, 4, 1, 5⟩ rfl (by decide) (by decide)
    2 1 3 1 2 1 1 5 4 10 (by decide) (by decide) (by decide)).2.1
  have hRecEarly := (de_alienation_recovery_requires_headroom 3 2 1 2 1 5
    (by decide) (by decide) (by decide)).1 (by decide)
  have hRecLate := (de_alienation_recovery_requires_headroom 4 2 1 2 1 5
    (by decide) (by decide) (by decide)).2 (by decide)
  obtain ⟨trG, trB, _, _, hEq, hPrem, hFail, _⟩ :=
    evolutionary_firewall1_finite_calm_never_certifies (fun _ => 0) 1 3
  exact ⟨⟨hFlip.1, hFlip.2.1⟩,
    ⟨hShock.1, hShock.2.2.1, hShock.2.2.2⟩,
    ⟨hReact.2.2, hJian.2.1, hJian.2.2⟩,
    hStr.2.2.2.2.2,
    ⟨hUnal, hProxy, hScale, hSeal, hRecEarly, hRecLate.2⟩,
    ⟨trG, trB, hEq, hPrem, hFail⟩⟩

end EvolutionaryWay
