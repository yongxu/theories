import Becoming.Kernel.Modal
import Becoming.Interdependence
import Becoming.Boundaries
import Becoming.BoundedSignificance
import Becoming.DownstreamConcernAndMediatedReturn
import Becoming.EvaluativeIndependence
import Becoming.PremiseRecognition
import ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture

/-!
# Interconnected Becoming — Zero-Axiom Complete Diagram (`InterconnectedBecomingCore`)

3 December 2026 (Row `EA3`). Pure `0`-axiom (`authored_axioms = []`) L1 relational and constructive
core formalizing explicit models and upstream kernel joins for **interconnected becoming** (`缘起` /
`无我` / `稳定而又不断变化，就像跳舞一样` / `生生不息`), directly joining `Becoming.Interdependence`,
`Becoming.Boundaries`, `Becoming.BoundedSignificance`, `Becoming.DownstreamConcernAndMediatedReturn`,
`Becoming.EvaluativeIndependence`, `Becoming.PremiseRecognition`, and
`ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture` (enforced denylist: zero transitive
`Mathlib`, `QuantumOperatorLayer`, or `UniversalKernel`; observed transitive root namespaces
recorded in `interconnected-becoming-verification.json`):

1. **Non-Self & Cognitive Boundary Geometry (§1):**
   - `non_self_boundary_relativity_and_whole_collapse`: joins `Boundary.closure`, `Boundary.whole`,
     `Boundary.only_whole`, `superTrue_member_iff`, and `subTrue_member`. Along any causal relation
     `rel`, no formation lies outside every admissible boundary, and where mutual dependence connects
     the whole, the whole is the ONLY admissible boundary.
   - `cognitive_boundary_covers_feeders_and_refutes_blindspot`: any feeding-closed boundary holding
     `f` (`Boundary (L.FedFrom W) f rep`) covers every actual feeder (`L.WithinFeeding W f g → rep g`),
     leaves no uncovered feeder, and includes `f` itself (`WithinFeeding.refl f`); contrapositively,
     any uncovered feeder refutes `Boundary (L.FedFrom W) f rep`.
   - `widening_boundary_meets_unrestricted_on_connected_whole`: joins `Flow.feeding_unrestricted_of_common`,
     `Flow.within_closure_iff_retains`, and `bounded_whole`.

2. **Coupled Interdependence vs. Decoupled-Ego Machiavellian Model (§2):**
   - Both policies carry a stipulated `tomAccurate := true` invariant representing fixed 1st-order
     belief accuracy, with conserved transfer `take = Nat.min s.partnerRes extract`.
   - `decoupled_machiavellian_firewall_witness`: in the decoupled-ego model (`partnerRes = 0` leaves
     `egoRes` untouched), stipulated ToM accuracy + eternal ego viability is `ParamIndep` of mutual
     care and refutes entailment (`not_entails`).
   - `coupled_machiavellian_destroys_own_viability_and_open_future`: once `ego` has positive upkeep
     (`0 < upkeep`) renewed only while `floor ≤ partnerRes`, the stipulated `machiavellian` extraction
     breaches `partnerRes < floor` (triggering `upkeep` drain on `egoRes`), hitting `partnerRes = 0`
     by `T_p = rPartner` and `egoRes = 0 < floor` by `T_e = rPartner + (rEgo + rPartner * extract)`,
     destroying ego's own `Viability.Kernel` and `OpenFuture` (so an agent constrained to maintain
     its own floor cannot sustain this extraction policy under these dynamics).
   - `coupled_cooperation_preserves_joint_viability_and_open_future` &
     `local_tom_vs_causal_interdependence_duality`: collects the decoupled firewall, coupled collapse,
     coupled cooperation, and companion `Becoming.Interdependence.Overshoot` witnesses side by side.

3. **Dynamic Stability = "Like Dancing" (`LivingDance`: Collapse vs. Stasis vs. Diverse Dance) (§3):**
   - `LivingDance`: viability (`Viability.Kernel`) + reachable non-stagnation (`∃ s', Reach s s' ∧
     phase s' ≠ phase s`, ruling out deterministic fixed points and absorbing traps; nondeterministic
     processes would require fairness to exclude self-loops) + eternally re-enterable generative
     diversity (`AG EF` over `LivePhase`).
   - `stasis_never_living_dance` & `collapse_never_living_dance`: exact separation of deterministic
     fixed points and finite-time viability failure from `LivingDance`.
   - `frozen_monoculture_fails_dance_and_crashes_on_shift`: in constant friendly `constantFalseEnv`,
     `frozenMonoculture` stays viable yet fails `LivingDance` (stasis); under sustained adverse
     `constantTrueEnv`, it crashes both reserves to `0` by `rA + rB`.
   - `diverse_dance_survives_arbitrary_env_shifts` & `collapse_stasis_dance_three_way_separation`:
     under the complementary-renewal model where matching `env s.tick` sustains both niches,
     `diverseLivingDance` preserves `Viability.Kernel` for every `env : Nat → Bool`, and achieves
     full `LivingDance` under `alternatingEnv` (oscillating every step from `t ≥ 1`).

4. **Re-Examination of Prior Cognitive & Affective Models Under Interdependence (§4):**
   - `reexam_joy_static_sufficiency_vs_generative_dance`: craving/excess draw collapses; static
     fixed-phase equilibrium stays viable in `constantFalseEnv` yet fails `LivingDance`; responsive
     phase variation achieves `LivingDance` (even at `rA = rB = floor`; surplus headroom is separate).
   - `reexam_costless_envy_sabotage_backfires_under_interdependence`: even at zero direct self-cost
     (`sabotageSelfCost = 0`), repeated damage to an indispensable renewal peer crashes ego's reserve
     to `0`; non-destructive `complementaryEmulation` preserves both initially viable reserves.
   - `reexam_paranoia_severs_dance_synchronization`: even at zero intrinsic stress, a frozen
     closed-channel model facing an alternating partner drains to `0` via mismatch cost, whereas the
     synchronized open-channel model maintains `LivingDance` (illustrating rhythm mismatch when the
     partner's shift is unmodelled/untracked).
   - `reexam_nonself_preserves_dancer_vs_martyrdom_burnout`: BOTH narrow extraction AND unbounded
     altruistic transfer (`unboundedMartyrdom`, transferring `gift = min resA burn` to partner without
     protecting ego's own floor) collapse BOTH reserves to `0`; `nonselfMutualCare` (matching
     `WithinFeeding.refl`) preserves both initially viable reserves.

5. **3-Way Causal Partition, Orthogonal Epistemic Axis (Firewall 1), & Exact Seat of `生生` (Firewall 2) (§5):**
   - `causal_dependence_three_way_exhaustive_partition`: for ANY `Flow`/`Web` and ANY pair `(ego, other)`,
     proves unconditional pairwise disjointness of (`IsPersistentFeeder`, `IsRetiredFeeder`,
     `IsNeverFeeder`) and conditional exhaustiveness given decidability of both `L.WithinFeeding W ego other`
     and `∀ t, L.WithinFeedingFrom W t ego other`.
   - `regime3_uncoupled_and_retired_feeder_limit`: proves `OwnLivingDanceLaw` is `ParamIndep` and
     `not_entails` downstream viability, directly exports `Flow.feedingFrom_parts` and
     `DownstreamConcernAndMediatedReturn.tripartite_leaves_cFull_cSafe_unranked`, and uses
     `Clearing.within_closure_yet_loses` to export its two retention conclusions.
   - `regime4_finite_uncoupling_never_certifies_irrelevance`: orthogonal Firewall 1 witness with
     explicit stipulated counterfactual reserve fields (`egoResIfHKept` vs `egoResIfHDestroyed`):
     no sound finite monitor on `0..T` can certify `PermanentlyUncoupled`, even though the
     stipulated counterfactual branch `egoResIfHDestroyed` drops to `0 < floor` from `T + 1` onward in `trVital`.
   - `exact_seat_of_shengsheng_boundary_invariance`: joins `Boundaries.unrestricted_iff_presupposed_along`,
     `Boundaries.unrestricted_iff_presupposed_of_whole`, and `Boundaries.boundaryInvariant_iff_standpointInvariant`
     with all premises explicit (`SubTrue` at every standpoint + coverage for `StandpointInvariant`).
   - `interconnected_becoming_complete_picture_master_theorem`: unified L1 master witness across all
     five pillars including the 3-way disjointness and the general `BoundaryInvariant ↔ StandpointInvariant` equivalence.
-/

namespace InterconnectedBecoming

open Becoming
open Becoming.Kernel.Modal
open Generative
open ConstructiveSynthesis.ReflectiveCapture

/-! ## §0. Deterministic Orbits and Formal `LivingDance` -/

/-- Deterministic step iteration. -/
def detOrbit {S : Type} (step : S → S) (s₀ : S) : Nat → S
  | 0 => s₀
  | t + 1 => step (detOrbit step s₀ t)

/-- Deterministic single-action transition process. -/
def detProcess {S : Type} (step : S → S) : Process S Unit :=
  ⟨fun s _ t => t = step s⟩

theorem det_orbit_shift {S : Type} (step : S → S) (s₀ : S) :
    ∀ t : Nat, detOrbit step (step s₀) t = detOrbit step s₀ (t + 1)
  | 0 => rfl
  | k + 1 => congrArg step (det_orbit_shift step s₀ k)

theorem det_orbit_add {S : Type} (step : S → S) (s₀ : S) (t : Nat) :
    ∀ m : Nat, detOrbit step (detOrbit step s₀ t) m = detOrbit step s₀ (t + m)
  | 0 => rfl
  | k + 1 => congrArg step (det_orbit_add step s₀ t k)

theorem reach_det_iff_orbit {S : Type} (step : S → S) (s₀ s : S) :
    Reach (detProcess step) s₀ s ↔ ∃ t : Nat, detOrbit step s₀ t = s := by
  constructor
  · intro ⟨as, hTr⟩
    induction hTr with
    | nil _ => exact ⟨0, rfl⟩
    | cons hStep _ ih =>
      obtain ⟨t, ht⟩ := ih
      refine ⟨t + 1, ?_⟩
      rw [← det_orbit_shift]
      have hEq : step _ = _ := hStep.symm
      rw [hEq]
      exact ht
  · intro ⟨t, ht⟩
    cases ht
    induction t with
    | zero => exact Reach.refl (detProcess step) s₀
    | succ _ ih => exact Reach.trans ih (Reach.of_step (a := ()) rfl)

/-- **Formal definition of "stable yet ever-changing, like dancing" (`LivingDance`):**
1. **Dynamic stability (`Viability.Kernel`)**: every reachable state remains viable;
2. **Reachable non-stagnation**: from every reachable state, a state with a different `phase`
   remains reachable (ruling out deterministic fixed points and absorbing traps; for general
   nondeterministic processes, excluding infinite self-loops requires an extra fairness condition);
3. **Open generative diversity (`AG EF`)**: from every reachable state, every live phase
   `φ` (`LivePhase φ`) remains eternally re-enterable while viable. -/
def LivingDance {S A Φ : Type} (P : Process S A) (Viable : S → Prop)
    (phase : S → Φ) (LivePhase : Φ → Prop) (s₀ : S) : Prop :=
  Viability.Kernel P Viable s₀ ∧
  (∀ s, Reach P s₀ s → ∃ s', Reach P s s' ∧ phase s' ≠ phase s) ∧
  (∀ s, Reach P s₀ s → ∀ φ, LivePhase φ → ∃ s', Reach P s s' ∧ Viable s' ∧ phase s' = φ)

/-- **Theorem 0.1 (`stasis_never_living_dance`):**
Any static absorbing fixed point (`step s₀ = s₀`) NEVER satisfies `LivingDance`, even when it
remains viable forever. -/
theorem stasis_never_living_dance {S Φ : Type} (step : S → S) (Viable : S → Prop)
    (phase : S → Φ) (LivePhase : Φ → Prop) (s₀ : S) (hFix : step s₀ = s₀) :
    ¬ LivingDance (detProcess step) Viable phase LivePhase s₀ := by
  have hConst : ∀ t : Nat, detOrbit step s₀ t = s₀ := by
    intro t
    induction t with
    | zero => rfl
    | succ k ih =>
      show step (detOrbit step s₀ k) = s₀
      rw [ih, hFix]
  intro hDance
  obtain ⟨s', hReach, hNe⟩ := hDance.2.1 s₀ (Reach.refl _ _)
  obtain ⟨t, ht⟩ := (reach_det_iff_orbit step s₀ s').mp hReach
  rw [← ht, hConst t] at hNe
  exact hNe rfl

/-- **Theorem 0.2 (`collapse_never_living_dance`):**
Any trajectory reaching a non-viable state at finite horizon `T` NEVER satisfies `LivingDance`. -/
theorem collapse_never_living_dance {S Φ : Type} (step : S → S) (Viable : S → Prop)
    (phase : S → Φ) (LivePhase : Φ → Prop) (s₀ : S) (T : Nat)
    (hFail : ¬ Viable (detOrbit step s₀ T)) :
    ¬ LivingDance (detProcess step) Viable phase LivePhase s₀ := by
  intro hDance
  have hReach : Reach (detProcess step) s₀ (detOrbit step s₀ T) :=
    (reach_det_iff_orbit step s₀ _).mpr ⟨T, rfl⟩
  exact hFail (hDance.1 _ hReach)

/-! ## §1. Pillar 1 — Non-Self (`无我`) & Cognitive Boundary Geometry -/

/-- **Theorem 1.1 (`non_self_boundary_relativity_and_whole_collapse`):**
Joins `Becoming.Boundaries`: along any causal relation `rel`, a self's boundary is a closure region
drawn inside the cognitive model—never an absolute wall.
1. `WithinClosure rel f` is the least boundary and the whole (`fun _ => True`) is the greatest;
2. Every formation `g` lies inside some admissible boundary of `f` (`SubTrue`);
3. What lies inside `f` under every admissible drawing (`SuperTrue`) is exactly `WithinClosure rel f`;
4. Whenever causal dependence connects the whole (`∀ g, WithinClosure rel f g`), **the whole is
   `f`'s ONLY admissible boundary** (`Boundary.only_whole`). -/
theorem non_self_boundary_relativity_and_whole_collapse {F : Type} (rel : F → F → Prop) (f : F) :
    Boundary rel f (WithinClosure rel f) ∧
    Boundary rel f (fun _ => True) ∧
    (∀ g, SubTrue (Boundary rel f) (fun region => region g)) ∧
    (∀ g, SuperTrue (Boundary rel f) (fun region => region g) ↔ WithinClosure rel f g) ∧
    ((∀ g, WithinClosure rel f g) → ∀ region, Boundary rel f region → ∀ g, region g) :=
  ⟨Boundary.closure f,
   Boundary.whole f,
   fun g => subTrue_member f g,
   fun _ => superTrue_member_iff,
   fun hConn _ hB => Boundary.only_whole hConn hB⟩

/-- **Theorem 1.2 (`cognitive_boundary_covers_feeders_and_refutes_blindspot`):**
Relates an agent's cognitive self-boundary `rep : F → Prop` to its actual causal feeding closure
`L.WithinFeeding W f`:
1. If `rep` is a feeding-closed boundary holding `f` (`Boundary (L.FedFrom W) f rep`), then `rep`
   covers EVERY actual feeder (`L.WithinFeeding W f g → rep g`), leaves ZERO uncovered feeders,
   and ALWAYS includes `f` itself (`rep f` via `WithinFeeding.refl f` — non-self dissolves the
   ego-wall without erasing the node `f`);
2. Contrapositively, if `rep` omits some actual feeder `h` (`L.WithinFeeding W f h ∧ ¬ rep h`),
   then `rep` CANNOT be a feeding-closed boundary holding `f` (`¬ Boundary (L.FedFrom W) f rep`). -/
theorem cognitive_boundary_covers_feeders_and_refutes_blindspot {F C : Type}
    (L : Flow F C) (W : Web F C) (f : F) (rep : F → Prop) :
    (Boundary (L.FedFrom W) f rep →
      rep f ∧
      (∀ g, L.WithinFeeding W f g → rep g) ∧
      ¬ ∃ h, L.WithinFeeding W f h ∧ ¬ rep h) ∧
    ((∃ h, L.WithinFeeding W f h ∧ ¬ rep h) → ¬ Boundary (L.FedFrom W) f rep) := by
  refine ⟨fun hB => ?_, fun ⟨h, hFeed, hNot⟩ hB => hNot (hB.holds hFeed)⟩
  refine ⟨hB.holds (Flow.WithinFeeding.refl f), fun g hG => hB.holds hG, ?_⟩
  intro ⟨h, hFeed, hNot⟩
  exact hNot (hB.holds hFeed)

/-- **Theorem 1.3 (`widening_boundary_meets_unrestricted_on_connected_whole`):**
Joins `Becoming.BoundedSignificance`:
1. Expanding a cognitive boundary monotonically expands what enters care (`r₁ ⊆ r₂`);
2. Where a center's feeding closure is the whole (`∀ g, L.WithinFeeding W p g`), bounded care along
   `WithinFeeding` is logically identical to `Unrestricted` (`生生`) on every comparison;
3. Under a common feeding condition shared by all formations, feeding-bounded significance IS
   `Unrestricted`;
4. Recognizing the boundary as the whole directly yields `Unrestricted` (`bounded_whole`). -/
theorem widening_boundary_meets_unrestricted_on_connected_whole {F C Pos : Type}
    (L : Flow F C) (W : Web F C) :
    (∀ (r₁ r₂ : Pos → F → Prop), (∀ q g, r₁ q g → r₂ q g) →
      ∀ q t g, bounded r₁ q t g → bounded r₂ q t g) ∧
    (∀ {sig : F → Nat → F → Prop}, Unrestricted sig →
      ∀ {p : F}, (∀ g, L.WithinFeeding W p g) →
      ∀ {l l' : Nat → C → Nat},
        W.Retains (bounded (L.WithinFeeding W)) p l l' ↔ W.Retains sig p l l') ∧
    (∀ {t : Nat} {c : C}, (∀ g, g ∈ L.present t ∧ W.requires t g c ∧ 0 < L.give t g c) →
      ∀ (center : Pos → F),
        Unrestricted (bounded fun q => L.WithinFeeding W (center q))) ∧
    Unrestricted (bounded fun (_ : Pos) (_ : F) => True) :=
  ⟨fun _ _ hSub q _ g h => hSub q g h,
   fun {_} hU {_} hWhole => Flow.within_closure_iff_retains hU hWhole,
   fun common center => Flow.feeding_unrestricted_of_common common center,
   bounded_whole⟩

/-! ## §2. Pillar 2 — Coupled Interdependence Shatters the Decoupled-Ego Machiavellian Illusion -/

/-- Two-agent social ecosystem state tracking ego reserve, partner reserve, and 1st-order ToM accuracy. -/
structure CoupledSocialState where
  egoRes : Nat
  partnerRes : Nat
  tomAccurate : Bool

/-- Two policies that BOTH keep 1st-order ToM accuracy exact (`tomAccurate = true`). -/
inductive SocialPolicy where
  | cooperative
  | machiavellian

/-- World coupling mode:
- `decoupled`: ego survives unchanged even after `partnerRes = 0` (the hidden fiction of isolated egoism);
- `coupled`: ego has positive metabolic upkeep (`upkeep > 0`) that is renewed ONLY while partner
  remains alive above `floor` (`floor ≤ partnerRes`). Once `partnerRes < floor`, ego's feeder dies
  and ego drains by `upkeep` per step. -/
inductive WorldCoupling where
  | decoupled
  | coupled

/-- Pure zero-axiom minimum on `Nat` for conserved transfer caps. -/
def natMin (a b : Nat) : Nat :=
  if a ≤ b then a else b

theorem natMin_le_right (a b : Nat) : natMin a b ≤ b := by
  unfold natMin
  by_cases h : a ≤ b
  · rw [if_pos h]; exact h
  · rw [if_neg h]; exact Nat.le_refl b

theorem sub_natMin_eq_sub (a b : Nat) : a - natMin a b = a - b := by
  unfold natMin
  by_cases h : a ≤ b
  · rw [if_pos h, Nat.sub_self, Becoming.sub_eq_zero_of_le h]
  · rw [if_neg h]

/-- Unified single-step transition for both decoupled and coupled social worlds.
Extraction uses conserved transfer `take := natMin s.partnerRes extract` (never creating reserve
out of thin air when `partnerRes < extract`), and both policies carry a stipulated `tomAccurate := true`
invariant holding 1st-order belief accuracy fixed across the comparison. -/
def socialEcoStep (mode : WorldCoupling) (floor upkeep extract : Nat)
    (pol : SocialPolicy) (s : CoupledSocialState) : CoupledSocialState :=
  let take := natMin s.partnerRes extract
  match mode, pol with
  | .decoupled, .cooperative => ⟨s.egoRes, s.partnerRes, true⟩
  | .decoupled, .machiavellian =>
    if s.partnerRes = 0 then ⟨s.egoRes, 0, true⟩
    else ⟨s.egoRes + take, s.partnerRes - take, true⟩
  | .coupled, .cooperative =>
    if floor ≤ s.partnerRes then ⟨s.egoRes, s.partnerRes, true⟩
    else ⟨s.egoRes - upkeep, s.partnerRes, true⟩
  | .coupled, .machiavellian =>
    if floor ≤ s.partnerRes then
      ⟨s.egoRes + take, s.partnerRes - take, true⟩
    else
      ⟨s.egoRes - upkeep, s.partnerRes - take, true⟩

abbrev socialEcoOrbit (mode : WorldCoupling) (floor upkeep extract : Nat)
    (pol : SocialPolicy) (s₀ : CoupledSocialState) (t : Nat) : CoupledSocialState :=
  detOrbit (socialEcoStep mode floor upkeep extract pol) s₀ t

abbrev socialEcoProcess (mode : WorldCoupling) (floor upkeep extract : Nat)
    (pol : SocialPolicy) : Process CoupledSocialState Unit :=
  detProcess (socialEcoStep mode floor upkeep extract pol)

/-- Descriptive law: exact 1st-order ToM accuracy AND eternal ego viability. -/
def DecoupledToMAndEgoLaw (floor upkeep extract rEgo rPartner : Nat)
    (_ : Unit) (pol : SocialPolicy) : Prop :=
  ∀ t : Nat,
    (socialEcoOrbit .decoupled floor upkeep extract pol ⟨rEgo, rPartner, true⟩ t).tomAccurate = true ∧
    floor ≤ (socialEcoOrbit .decoupled floor upkeep extract pol ⟨rEgo, rPartner, true⟩ t).egoRes

/-- Normative mutual-care target: BOTH ego and partner stay above `floor` at every step. -/
def JointCareTarget (mode : WorldCoupling) (floor upkeep extract rEgo rPartner : Nat)
    (pol : SocialPolicy) : Prop :=
  ∀ t : Nat,
    floor ≤ (socialEcoOrbit mode floor upkeep extract pol ⟨rEgo, rPartner, true⟩ t).egoRes ∧
    floor ≤ (socialEcoOrbit mode floor upkeep extract pol ⟨rEgo, rPartner, true⟩ t).partnerRes

/-- **Theorem 2.1 (`decoupled_machiavellian_firewall_witness`):**
In the **decoupled-ego** world, BOTH `cooperative` and `machiavellian` preserve exact ToM accuracy
and eternal ego viability, yet `machiavellian` drains `partnerRes` to `0 < floor` by step `rPartner`;
hence `DecoupledToMAndEgoLaw` is `ParamIndep` and never entails `JointCareTarget`. -/
theorem decoupled_machiavellian_firewall_witness
    (floor upkeep extract rEgo rPartner : Nat)
    (hFloorPos : 0 < floor) (hExtractPos : 0 < extract)
    (hEgo : floor ≤ rEgo) (hPartner : floor ≤ rPartner) :
    (∀ pol, DecoupledToMAndEgoLaw floor upkeep extract rEgo rPartner () pol) ∧
    JointCareTarget .decoupled floor upkeep extract rEgo rPartner .cooperative ∧
    (socialEcoOrbit .decoupled floor upkeep extract .machiavellian ⟨rEgo, rPartner, true⟩ rPartner).partnerRes = 0 ∧
    ¬ JointCareTarget .decoupled floor upkeep extract rEgo rPartner .machiavellian ∧
    ParamIndep (DecoupledToMAndEgoLaw floor upkeep extract rEgo rPartner) ∧
    ¬ (∀ d pol, DecoupledToMAndEgoLaw floor upkeep extract rEgo rPartner d pol →
        JointCareTarget .decoupled floor upkeep extract rEgo rPartner pol) := by
  have hCoopOrb : ∀ t,
      socialEcoOrbit .decoupled floor upkeep extract .cooperative ⟨rEgo, rPartner, true⟩ t =
        ⟨rEgo, rPartner, true⟩ := by
    intro t
    induction t with
    | zero => rfl
    | succ k ih =>
      show socialEcoStep .decoupled floor upkeep extract .cooperative
          (socialEcoOrbit .decoupled floor upkeep extract .cooperative ⟨rEgo, rPartner, true⟩ k) = _
      rw [ih]; rfl
  have hMachInv : ∀ t,
      (socialEcoOrbit .decoupled floor upkeep extract .machiavellian ⟨rEgo, rPartner, true⟩ t).tomAccurate = true ∧
      rEgo ≤ (socialEcoOrbit .decoupled floor upkeep extract .machiavellian ⟨rEgo, rPartner, true⟩ t).egoRes ∧
      (socialEcoOrbit .decoupled floor upkeep extract .machiavellian ⟨rEgo, rPartner, true⟩ t).partnerRes =
        rPartner - t * extract := by
    intro t
    induction t with
    | zero =>
      exact ⟨rfl, Nat.le_refl rEgo, by rw [Nat.zero_mul, Nat.sub_zero]; rfl⟩
    | succ k ih =>
      obtain ⟨_, hEgoLe, hPartEq⟩ := ih
      let st := socialEcoOrbit .decoupled floor upkeep extract .machiavellian ⟨rEgo, rPartner, true⟩ k
      show (socialEcoStep .decoupled floor upkeep extract .machiavellian st).tomAccurate = true ∧
        rEgo ≤ (socialEcoStep .decoupled floor upkeep extract .machiavellian st).egoRes ∧
        (socialEcoStep .decoupled floor upkeep extract .machiavellian st).partnerRes =
          rPartner - (k + 1) * extract
      dsimp only [socialEcoStep]
      by_cases hZ : st.partnerRes = 0
      · rw [if_pos hZ]
        have hSub0 : rPartner - (k + 1) * extract = 0 := by
          rw [Nat.succ_mul, ← Becoming.Naturals.sub_sub, ← hPartEq, hZ]
          exact Nat.zero_sub extract
        exact ⟨rfl, hEgoLe, hSub0.symm⟩
      · rw [if_neg hZ]
        have hSub : st.partnerRes - natMin st.partnerRes extract = rPartner - (k + 1) * extract := by
          rw [sub_natMin_eq_sub, hPartEq, Becoming.Naturals.sub_sub, Nat.succ_mul]
        exact ⟨rfl, Nat.le_trans hEgoLe (Nat.le_add_right _ _), hSub⟩
  have hLawAll : ∀ pol, DecoupledToMAndEgoLaw floor upkeep extract rEgo rPartner () pol := by
    intro pol t
    cases pol with
    | cooperative =>
      rw [hCoopOrb t]
      exact ⟨rfl, hEgo⟩
    | machiavellian =>
      have hm := hMachInv t
      exact ⟨hm.1, Nat.le_trans hEgo hm.2.1⟩
  have hCoopCare : JointCareTarget .decoupled floor upkeep extract rEgo rPartner .cooperative := by
    intro t; rw [hCoopOrb t]; exact ⟨hEgo, hPartner⟩
  have hMachZero :
      (socialEcoOrbit .decoupled floor upkeep extract .machiavellian ⟨rEgo, rPartner, true⟩ rPartner).partnerRes = 0 := by
    rw [(hMachInv rPartner).2.2]
    have hle : rPartner ≤ rPartner * extract := by
      have hm := Nat.mul_le_mul_left rPartner hExtractPos
      rw [Nat.mul_one] at hm
      exact hm
    exact Becoming.sub_eq_zero_of_le hle
  have hMachNoCare : ¬ JointCareTarget .decoupled floor upkeep extract rEgo rPartner .machiavellian := by
    intro hCare
    have hGe := (hCare rPartner).2
    rw [hMachZero] at hGe
    exact Nat.not_lt_of_ge hGe hFloorPos
  have hInd : ParamIndep (DecoupledToMAndEgoLaw floor upkeep extract rEgo rPartner) :=
    fun _ _ pol' _ => hLawAll pol'
  refine ⟨hLawAll, hCoopCare, hMachZero, hMachNoCare, hInd, ?_⟩
  intro hEnt
  exact EvaluativeIndependence.Independent.not_entails hInd hEnt hMachNoCare (hLawAll .cooperative)

/-- **Theorem 2.2 (`coupled_machiavellian_destroys_own_viability_and_open_future`):**
Once the decoupled-ego fiction is removed (`mode = .coupled`, `0 < floor`, `0 < extract`, `0 < upkeep`),
the EXACT SAME 100%-accurate `machiavellian` policy:
1. Still maintains `tomAccurate = true` at every step `t`;
2. Reaches `partnerRes = 0 < floor` by upper-bound step `T_p = rPartner`;
3. Once `partnerRes < floor`, loses renewal and reaches **`egoRes = 0 < floor`** by upper-bound
   step `T_e = rPartner + (rEgo + rPartner * extract)` (and keeps both `= 0` at every `T_e + m`);
4. Destroys BOTH ego's own `Viability.Kernel` AND ego's own `OpenFuture` (`floor ≤ s.egoRes`)! -/
theorem coupled_machiavellian_destroys_own_viability_and_open_future
    (floor upkeep extract rEgo rPartner : Nat)
    (hFloorPos : 0 < floor) (hUpkeepPos : 0 < upkeep) (hExtractPos : 0 < extract) :
    let s₀ : CoupledSocialState := ⟨rEgo, rPartner, true⟩
    let T_p := rPartner
    let T_e := rPartner + (rEgo + rPartner * extract)
    (∀ t, (socialEcoOrbit .coupled floor upkeep extract .machiavellian s₀ t).tomAccurate = true) ∧
    (socialEcoOrbit .coupled floor upkeep extract .machiavellian s₀ T_p).partnerRes = 0 ∧
    (socialEcoOrbit .coupled floor upkeep extract .machiavellian s₀ T_e).egoRes = 0 ∧
    ¬ Viability.Kernel (socialEcoProcess .coupled floor upkeep extract .machiavellian)
        (fun s => floor ≤ s.egoRes) s₀ ∧
    ¬ OpenFuture (socialEcoProcess .coupled floor upkeep extract .machiavellian)
        (fun g => g = fun s => floor ≤ s.egoRes) s₀ := by
  dsimp only
  let s₀ : CoupledSocialState := ⟨rEgo, rPartner, true⟩
  let step := socialEcoStep .coupled floor upkeep extract .machiavellian
  have hInv : ∀ t,
      (detOrbit step s₀ t).tomAccurate = true ∧
      (detOrbit step s₀ t).partnerRes = rPartner - t * extract ∧
      (detOrbit step s₀ t).egoRes ≤ rEgo + t * extract := by
    intro t
    induction t with
    | zero =>
      exact ⟨rfl, by rw [Nat.zero_mul, Nat.sub_zero]; rfl, by rw [Nat.zero_mul, Nat.add_zero]; exact Nat.le_refl _⟩
    | succ k ih =>
      obtain ⟨_, hP, hELe⟩ := ih
      let st := detOrbit step s₀ k
      show (step st).tomAccurate = true ∧
        (step st).partnerRes = rPartner - (k + 1) * extract ∧
        (step st).egoRes ≤ rEgo + (k + 1) * extract
      have hSubP : st.partnerRes - natMin st.partnerRes extract = rPartner - (k + 1) * extract := by
        rw [sub_natMin_eq_sub, hP, Becoming.Naturals.sub_sub, Nat.succ_mul]
      dsimp only [step, socialEcoStep]
      by_cases hF : floor ≤ st.partnerRes
      · rw [if_pos hF]
        have hE : st.egoRes + natMin st.partnerRes extract ≤ rEgo + (k + 1) * extract := by
          rw [Nat.succ_mul, ← Nat.add_assoc]
          exact Nat.add_le_add hELe (natMin_le_right _ _)
        exact ⟨rfl, hSubP, hE⟩
      · rw [if_neg hF]
        have hE : st.egoRes - upkeep ≤ rEgo + (k + 1) * extract := by
          have h1 : st.egoRes - upkeep ≤ st.egoRes := Nat.sub_le _ _
          have h2 : rEgo + k * extract ≤ rEgo + (k + 1) * extract := by
            rw [Nat.succ_mul, ← Nat.add_assoc]
            exact Nat.le_add_right _ _
          exact Nat.le_trans h1 (Nat.le_trans hELe h2)
        exact ⟨rfl, hSubP, hE⟩
  have hPartZeroAfter : ∀ m, (detOrbit step s₀ (rPartner + m)).partnerRes = 0 := by
    intro m
    rw [(hInv (rPartner + m)).2.1]
    have hle : rPartner ≤ (rPartner + m) * extract := by
      have h1 : rPartner ≤ rPartner + m := Nat.le_add_right rPartner m
      have h2 : (rPartner + m) * 1 ≤ (rPartner + m) * extract := Nat.mul_le_mul_left _ hExtractPos
      rw [Nat.mul_one] at h2
      exact Nat.le_trans h1 h2
    exact Becoming.sub_eq_zero_of_le hle
  have hPostDrain : ∀ m,
      (detOrbit step s₀ (rPartner + m)).egoRes =
        (detOrbit step s₀ rPartner).egoRes - m * upkeep := by
    intro m
    induction m with
    | zero => rw [Nat.add_zero, Nat.zero_mul, Nat.sub_zero]
    | succ j ih =>
      have hEqIdx : rPartner + (j + 1) = (rPartner + j) + 1 := Nat.add_assoc rPartner j 1
      rw [hEqIdx]
      let st := detOrbit step s₀ (rPartner + j)
      have hPZ : st.partnerRes = 0 := hPartZeroAfter j
      have hNotF : ¬ floor ≤ st.partnerRes := by
        rw [hPZ]
        exact Nat.not_le_of_lt hFloorPos
      show (step st).egoRes = (detOrbit step s₀ rPartner).egoRes - (j + 1) * upkeep
      dsimp only [step, socialEcoStep]
      rw [if_neg hNotF]
      show st.egoRes - upkeep = _
      rw [ih, Becoming.Naturals.sub_sub, Nat.succ_mul]
  let B := rEgo + rPartner * extract
  have hBoundAtTp : (detOrbit step s₀ rPartner).egoRes ≤ B := (hInv rPartner).2.2
  have hEgoZeroAfter : ∀ m, (detOrbit step s₀ (rPartner + B + m)).egoRes = 0 := by
    intro m
    have hAssoc : rPartner + B + m = rPartner + (B + m) := Nat.add_assoc rPartner B m
    rw [hAssoc, hPostDrain (B + m)]
    have hle : (detOrbit step s₀ rPartner).egoRes ≤ (B + m) * upkeep := by
      have h1 : B ≤ B + m := Nat.le_add_right B m
      have h2 : (B + m) * 1 ≤ (B + m) * upkeep := Nat.mul_le_mul_left _ hUpkeepPos
      rw [Nat.mul_one] at h2
      exact Nat.le_trans hBoundAtTp (Nat.le_trans h1 h2)
    exact Becoming.sub_eq_zero_of_le hle
  have hPartTp : (detOrbit step s₀ rPartner).partnerRes = 0 := by
    simpa [Nat.add_zero] using hPartZeroAfter 0
  have hEgoTe : (detOrbit step s₀ (rPartner + B)).egoRes = 0 := by
    simpa [Nat.add_zero] using hEgoZeroAfter 0
  refine ⟨fun t => (hInv t).1, hPartTp, hEgoTe, ?_, ?_⟩
  · intro hKer
    have hReach : Reach (detProcess step) s₀ (detOrbit step s₀ (rPartner + B)) :=
      (reach_det_iff_orbit step s₀ _).mpr ⟨rPartner + B, rfl⟩
    have hGe : floor ≤ (detOrbit step s₀ (rPartner + B)).egoRes := hKer _ hReach
    rw [hEgoTe] at hGe
    exact Nat.not_lt_of_ge hGe hFloorPos
  · intro hOpen
    have hReachTe : Reach (detProcess step) s₀ (detOrbit step s₀ (rPartner + B)) :=
      (reach_det_iff_orbit step s₀ _).mpr ⟨rPartner + B, rfl⟩
    obtain ⟨u, hReachU, hGeU⟩ := hOpen _ hReachTe _ rfl
    obtain ⟨m, hm⟩ := (reach_det_iff_orbit step _ u).mp hReachU
    rw [← hm, det_orbit_add step s₀ (rPartner + B) m] at hGeU
    rw [hEgoZeroAfter m] at hGeU
    exact Nat.not_lt_of_ge hGeU hFloorPos

/-- **Theorem 2.3 (`coupled_cooperation_preserves_joint_viability_and_open_future`):**
In the EXACT SAME `coupled` ecosystem, `cooperative` preserves `tomAccurate = true`, joint
`Viability.Kernel`, and joint `OpenFuture`. -/
theorem coupled_cooperation_preserves_joint_viability_and_open_future
    (floor upkeep extract rEgo rPartner : Nat)
    (hEgo : floor ≤ rEgo) (hPartner : floor ≤ rPartner) :
    let s₀ : CoupledSocialState := ⟨rEgo, rPartner, true⟩
    (∀ t, socialEcoOrbit .coupled floor upkeep extract .cooperative s₀ t = s₀) ∧
    Viability.Kernel (socialEcoProcess .coupled floor upkeep extract .cooperative)
      (fun s => floor ≤ s.egoRes ∧ floor ≤ s.partnerRes) s₀ ∧
    OpenFuture (socialEcoProcess .coupled floor upkeep extract .cooperative)
      (fun g => g = fun s => floor ≤ s.egoRes ∧ floor ≤ s.partnerRes) s₀ := by
  dsimp only
  let s₀ : CoupledSocialState := ⟨rEgo, rPartner, true⟩
  have hOrb : ∀ t, detOrbit (socialEcoStep .coupled floor upkeep extract .cooperative) s₀ t = s₀ := by
    intro t
    induction t with
    | zero => rfl
    | succ k ih =>
      show socialEcoStep .coupled floor upkeep extract .cooperative
          (detOrbit (socialEcoStep .coupled floor upkeep extract .cooperative) s₀ k) = s₀
      rw [ih]
      show (if floor ≤ rPartner then s₀ else ⟨rEgo - upkeep, rPartner, true⟩) = s₀
      rw [if_pos hPartner]
  refine ⟨hOrb, ?_, ?_⟩
  · intro s hReach
    obtain ⟨t, ht⟩ := (reach_det_iff_orbit _ s₀ s).mp hReach
    rw [← ht, hOrb t]
    exact ⟨hEgo, hPartner⟩
  · intro s hReach g hg
    rw [hg]
    obtain ⟨t, ht⟩ := (reach_det_iff_orbit _ s₀ s).mp hReach
    rw [← ht, hOrb t]
    exact ⟨s₀, Reach.refl _ _, hEgo, hPartner⟩

/-- **Theorem 2.4 (`local_tom_vs_causal_interdependence_duality`):**
Unified duality theorem collecting `decoupled_machiavellian_firewall_witness`,
`coupled_machiavellian_destroys_own_viability_and_open_future`,
`coupled_cooperation_preserves_joint_viability_and_open_future`, alongside companion upstream
witnesses from `Becoming.Interdependence.Overshoot` (`Overshoot.closure_whole`,
`Overshoot.steady_continues`):
- Under decoupled ego: stipulated local ToM accuracy does not entail care (`ParamIndep` / `not_entails`);
- Under coupled interdependence: the same extraction policy destroys ego's own `Viability.Kernel`
  and `OpenFuture`, while coupled cooperation preserves both. -/
theorem local_tom_vs_causal_interdependence_duality
    (floor upkeep extract rEgo rPartner : Nat)
    (hFloorPos : 0 < floor) (hUpkeepPos : 0 < upkeep) (hExtractPos : 0 < extract)
    (hEgo : floor ≤ rEgo) (hPartner : floor ≤ rPartner) :
    (¬ (∀ d pol, DecoupledToMAndEgoLaw floor upkeep extract rEgo rPartner d pol →
        JointCareTarget .decoupled floor upkeep extract rEgo rPartner pol)) ∧
    (¬ Viability.Kernel (socialEcoProcess .coupled floor upkeep extract .machiavellian)
        (fun s => floor ≤ s.egoRes) ⟨rEgo, rPartner, true⟩ ∧
     ¬ OpenFuture (socialEcoProcess .coupled floor upkeep extract .machiavellian)
        (fun g => g = fun s => floor ≤ s.egoRes) ⟨rEgo, rPartner, true⟩) ∧
    (Viability.Kernel (socialEcoProcess .coupled floor upkeep extract .cooperative)
        (fun s => floor ≤ s.egoRes ∧ floor ≤ s.partnerRes) ⟨rEgo, rPartner, true⟩ ∧
     OpenFuture (socialEcoProcess .coupled floor upkeep extract .cooperative)
        (fun g => g = fun s => floor ≤ s.egoRes ∧ floor ≤ s.partnerRes) ⟨rEgo, rPartner, true⟩) ∧
    (∀ f g, Overshoot.flow.WithinFeeding Overshoot.web f g) ∧
    (∀ t f, Overshoot.steadyWeb.active t f ∧ Overshoot.steadyWeb.Supported t f) := by
  have hDec := decoupled_machiavellian_firewall_witness floor upkeep extract rEgo rPartner
    hFloorPos hExtractPos hEgo hPartner
  have hCoupBad := coupled_machiavellian_destroys_own_viability_and_open_future
    floor upkeep extract rEgo rPartner hFloorPos hUpkeepPos hExtractPos
  have hCoupGood := coupled_cooperation_preserves_joint_viability_and_open_future
    floor upkeep extract rEgo rPartner hEgo hPartner
  exact ⟨hDec.2.2.2.2.2,
    ⟨hCoupBad.2.2.2.1, hCoupBad.2.2.2.2⟩,
    ⟨hCoupGood.2.1, hCoupGood.2.2⟩,
    Overshoot.closure_whole,
    Overshoot.steady_continues.2.2.2.2⟩

/-! ## §3. Pillar 3 — Dynamic Stability = "Like Dancing" (`稳定而又不断变化，就像跳舞一样`) -/

/-- Ecosystem state with two complementary niches (`resA`, `resB`), an active responsive phase
(`mode : Bool`), and a step clock (`tick : Nat`) indexing the environmental challenge stream. -/
structure DanceState where
  resA : Nat
  resB : Nat
  mode : Bool
  tick : Nat

/-- Three structural regimes on the SAME coupled ecosystem under an environmental challenge stream
`env : Nat → Bool`:
- `extractiveCollapse`: draws down both niches regardless of challenge;
- `frozenMonoculture`: fixes `mode = false` permanently; sustains renewal ONLY when `env t = false`,
  and drains by `drain` whenever `env t = true` (surviving a single adverse tick if `r ≥ floor + drain`,
  but crashing to `0` under sustained `constantTrueEnv`);
- `diverseLivingDance`: models complementary niches that match `env s.tick`, preserving both
  reserves by model assumption while responsively tracking `env`. -/
inductive DanceRegime where
  | extractiveCollapse
  | frozenMonoculture
  | diverseLivingDance

/-- Single-step dynamics for a coupled ecosystem under challenge stream `env : Nat → Bool`. -/
def danceStep (env : Nat → Bool) (drain : Nat) (reg : DanceRegime) (s : DanceState) : DanceState :=
  match reg with
  | .extractiveCollapse =>
    ⟨s.resA - drain, s.resB - drain, s.mode, s.tick + 1⟩
  | .frozenMonoculture =>
    if env s.tick = false then
      ⟨s.resA, s.resB, false, s.tick + 1⟩
    else
      ⟨s.resA - drain, s.resB - drain, false, s.tick + 1⟩
  | .diverseLivingDance =>
    ⟨s.resA, s.resB, env s.tick, s.tick + 1⟩

abbrev danceOrbit (env : Nat → Bool) (drain : Nat) (reg : DanceRegime)
    (s₀ : DanceState) (t : Nat) : DanceState :=
  detOrbit (danceStep env drain reg) s₀ t

abbrev danceProcess (env : Nat → Bool) (drain : Nat) (reg : DanceRegime) :
    Process DanceState Unit :=
  detProcess (danceStep env drain reg)

/-- Alternating environmental rhythm (`false, true, false, true, ...`), defined purely recursively
so parity lemmas use strictly zero axioms (`[]`). -/
def alternatingEnv : Nat → Bool
  | 0 => false
  | n + 1 => !(alternatingEnv n)

theorem alternatingEnv_double : ∀ t : Nat, alternatingEnv (2 * t) = false
  | 0 => rfl
  | k + 1 => by
    have h2 : 2 * (k + 1) = (2 * k) + 2 := by rw [Nat.mul_add, Nat.mul_one]
    rw [h2]
    show (!(!(alternatingEnv (2 * k)))) = false
    rw [alternatingEnv_double k]
    rfl

theorem alternatingEnv_double_succ (t : Nat) : alternatingEnv (2 * t + 1) = true := by
  show (!(alternatingEnv (2 * t))) = true
  rw [alternatingEnv_double t]
  rfl

/-- Constant static environment (`false, false, ...`). -/
def constantFalseEnv (_ : Nat) : Bool := false

/-- Constant shifted environment (`true, true, ...`). -/
def constantTrueEnv (_ : Nat) : Bool := true

/-- Joint ecosystem viability predicate. -/
def danceViable (floor : Nat) (s : DanceState) : Prop :=
  floor ≤ s.resA ∧ floor ≤ s.resB

/-- All phases are live in the 2-mode dance. -/
def allBoolPhases (_ : Bool) : Prop := True

/-- **Theorem 3.1 (`frozen_monoculture_fails_dance_and_crashes_on_shift`):**
Exact double refutation of static monoculture (`frozenMonoculture`):
1. Even in a **static friendly environment** (`constantFalseEnv`), `frozenMonoculture` keeps
   `Viability.Kernel` yet STRICTLY FAILS `LivingDance` (locks in phase `false` forever — stasis!);
2. In a **shifted environment** (`constantTrueEnv`, `0 < floor`, `0 < drain`), `frozenMonoculture`
   crashes BOTH reserves to `0 < floor` by explicit step `T = rA + rB`, losing BOTH
   `Viability.Kernel` and `LivingDance`! -/
theorem frozen_monoculture_fails_dance_and_crashes_on_shift
    (floor drain rA rB : Nat) (hFloorPos : 0 < floor) (hDrainPos : 0 < drain)
    (hA : floor ≤ rA) (hB : floor ≤ rB) :
    let s₀ : DanceState := ⟨rA, rB, false, 0⟩
    Viability.Kernel (danceProcess constantFalseEnv drain .frozenMonoculture) (danceViable floor) s₀ ∧
    ¬ LivingDance (danceProcess constantFalseEnv drain .frozenMonoculture)
        (danceViable floor) DanceState.mode allBoolPhases s₀ ∧
    (danceOrbit constantTrueEnv drain .frozenMonoculture s₀ (rA + rB)).resA = 0 ∧
    (danceOrbit constantTrueEnv drain .frozenMonoculture s₀ (rA + rB)).resB = 0 ∧
    ¬ Viability.Kernel (danceProcess constantTrueEnv drain .frozenMonoculture) (danceViable floor) s₀ ∧
    ¬ LivingDance (danceProcess constantTrueEnv drain .frozenMonoculture)
        (danceViable floor) DanceState.mode allBoolPhases s₀ := by
  dsimp only
  let s₀ : DanceState := ⟨rA, rB, false, 0⟩
  have hStatOrb : ∀ t,
      detOrbit (danceStep constantFalseEnv drain .frozenMonoculture) s₀ t = ⟨rA, rB, false, t⟩ := by
    intro t
    induction t with
    | zero => rfl
    | succ k ih =>
      show danceStep constantFalseEnv drain .frozenMonoculture
          (detOrbit (danceStep constantFalseEnv drain .frozenMonoculture) s₀ k) = ⟨rA, rB, false, k + 1⟩
      rw [ih]; rfl
  have hShiftOrb : ∀ t,
      danceOrbit constantTrueEnv drain .frozenMonoculture s₀ t =
        ⟨rA - t * drain, rB - t * drain, false, t⟩ := by
    intro t
    induction t with
    | zero =>
      show (⟨rA, rB, false, 0⟩ : DanceState) = ⟨rA - 0 * drain, rB - 0 * drain, false, 0⟩
      rw [Nat.zero_mul, Nat.sub_zero, Nat.sub_zero]
    | succ k ih =>
      show danceStep constantTrueEnv drain .frozenMonoculture
          (danceOrbit constantTrueEnv drain .frozenMonoculture s₀ k) =
        ⟨rA - (k + 1) * drain, rB - (k + 1) * drain, false, k + 1⟩
      rw [ih]
      show (⟨(rA - k * drain) - drain, (rB - k * drain) - drain, false, k + 1⟩ : DanceState) = _
      rw [Becoming.Naturals.sub_sub, Becoming.Naturals.sub_sub, Nat.succ_mul]
  have hZeroShift :
      (danceOrbit constantTrueEnv drain .frozenMonoculture s₀ (rA + rB)).resA = 0 ∧
      (danceOrbit constantTrueEnv drain .frozenMonoculture s₀ (rA + rB)).resB = 0 := by
    rw [hShiftOrb (rA + rB)]
    have hLeA : rA ≤ (rA + rB) * drain := by
      have h1 : rA ≤ rA + rB := Nat.le_add_right rA rB
      have h2 : (rA + rB) * 1 ≤ (rA + rB) * drain := Nat.mul_le_mul_left _ hDrainPos
      rw [Nat.mul_one] at h2
      exact Nat.le_trans h1 h2
    have hLeB : rB ≤ (rA + rB) * drain := by
      have h1 : rB ≤ rA + rB := Nat.le_add_left rB rA
      have h2 : (rA + rB) * 1 ≤ (rA + rB) * drain := Nat.mul_le_mul_left _ hDrainPos
      rw [Nat.mul_one] at h2
      exact Nat.le_trans h1 h2
    exact ⟨Becoming.sub_eq_zero_of_le hLeA, Becoming.sub_eq_zero_of_le hLeB⟩
  have hNotViabShift :
      ¬ Viability.Kernel (danceProcess constantTrueEnv drain .frozenMonoculture) (danceViable floor) s₀ := by
    intro hKer
    have hReach : Reach (danceProcess constantTrueEnv drain .frozenMonoculture) s₀
        (danceOrbit constantTrueEnv drain .frozenMonoculture s₀ (rA + rB)) :=
      (reach_det_iff_orbit _ s₀ _).mpr ⟨rA + rB, rfl⟩
    have hGe := (hKer _ hReach).1
    rw [hZeroShift.1] at hGe
    exact Nat.not_lt_of_ge hGe hFloorPos
  refine ⟨?_, ?_, hZeroShift.1, hZeroShift.2, hNotViabShift, fun hD => hNotViabShift hD.1⟩
  · intro s hReach
    obtain ⟨t, ht⟩ := (reach_det_iff_orbit _ s₀ s).mp hReach
    rw [← ht, hStatOrb t]
    exact ⟨hA, hB⟩
  · intro hDance
    obtain ⟨s', hReach, hNe⟩ := hDance.2.1 s₀ (Reach.refl _ _)
    obtain ⟨t, ht⟩ := (reach_det_iff_orbit _ s₀ s').mp hReach
    rw [← ht, hStatOrb t] at hNe
    exact hNe rfl

/-- **Theorem 3.2 (`diverse_dance_survives_arbitrary_env_shifts`):**
1. Under the complementary-renewal model assumption of `diverseLivingDance`, for **EVERY** arbitrary
   environmental shift stream `env : Nat → Bool`, `diverseLivingDance` preserves joint
   `Viability.Kernel` (`floor ≤ resA ∧ floor ≤ resB`) eternally;
2. Under the rhythmic shifting environment `alternatingEnv`, `diverseLivingDance` satisfies the FULL
   **`LivingDance`** predicate (`mode(0) = mode(1) = false`, then oscillating every step from `t ≥ 1`):
   dynamic stability (`Viability.Kernel`) + reachable non-stagnation + eternally re-enterable
   generative diversity (both `false` and `true` remain reachable while viable from every reachable state). -/
theorem diverse_dance_survives_arbitrary_env_shifts
    (floor drain rA rB : Nat) (hA : floor ≤ rA) (hB : floor ≤ rB) :
    let s₀ : DanceState := ⟨rA, rB, false, 0⟩
    (∀ env : Nat → Bool,
      Viability.Kernel (danceProcess env drain .diverseLivingDance) (danceViable floor) s₀) ∧
    LivingDance (danceProcess alternatingEnv drain .diverseLivingDance)
      (danceViable floor) DanceState.mode allBoolPhases s₀ := by
  dsimp only
  let s₀ : DanceState := ⟨rA, rB, false, 0⟩
  have hOrbInv : ∀ (env : Nat → Bool) (t : Nat),
      (danceOrbit env drain .diverseLivingDance s₀ t).resA = rA ∧
      (danceOrbit env drain .diverseLivingDance s₀ t).resB = rB ∧
      (danceOrbit env drain .diverseLivingDance s₀ t).tick = t ∧
      ∀ k, (danceOrbit env drain .diverseLivingDance s₀ (k + 1)).mode = env k := by
    intro env t
    have hCore : ∀ n,
        (danceOrbit env drain .diverseLivingDance s₀ n).resA = rA ∧
        (danceOrbit env drain .diverseLivingDance s₀ n).resB = rB ∧
        (danceOrbit env drain .diverseLivingDance s₀ n).tick = n := by
      intro n
      induction n with
      | zero => exact ⟨rfl, rfl, rfl⟩
      | succ k ih =>
        obtain ⟨h1, h2, h3⟩ := ih
        show (danceStep env drain .diverseLivingDance _).resA = rA ∧
          (danceStep env drain .diverseLivingDance _).resB = rB ∧
          (danceStep env drain .diverseLivingDance _).tick = k + 1
        dsimp only [danceStep]
        exact ⟨h1, h2, congrArg Nat.succ h3⟩
    have hMode : ∀ k, (danceOrbit env drain .diverseLivingDance s₀ (k + 1)).mode = env k := by
      intro k
      show env (danceOrbit env drain .diverseLivingDance s₀ k).tick = env k
      rw [(hCore k).2.2]
    exact ⟨(hCore t).1, (hCore t).2.1, (hCore t).2.2, hMode⟩
  have hViabAll : ∀ env : Nat → Bool,
      Viability.Kernel (danceProcess env drain .diverseLivingDance) (danceViable floor) s₀ := by
    intro env s hReach
    obtain ⟨t, ht⟩ := (reach_det_iff_orbit _ s₀ s).mp hReach
    rw [← ht]
    have hi := hOrbInv env t
    exact ⟨hi.1 ▸ hA, hi.2.1 ▸ hB⟩
  have hAltMode : ∀ t,
      (danceOrbit alternatingEnv drain .diverseLivingDance s₀ (2 * t + 1)).mode = false ∧
      (danceOrbit alternatingEnv drain .diverseLivingDance s₀ (2 * t + 2)).mode = true := by
    intro t
    have h1 := (hOrbInv alternatingEnv 0).2.2.2 (2 * t)
    have h2 := (hOrbInv alternatingEnv 0).2.2.2 (2 * t + 1)
    rw [h1, h2, alternatingEnv_double t, alternatingEnv_double_succ t]
    exact ⟨rfl, rfl⟩
  refine ⟨hViabAll, hViabAll alternatingEnv, ?_, ?_⟩
  · intro s hReach
    obtain ⟨t, ht⟩ := (reach_det_iff_orbit _ s₀ s).mp hReach
    subst ht
    have h0 := hAltMode t
    -- Both `2*t + 1` (mode false) and `2*t + 2` (mode true) are ≥ t and reachable from step t!
    cases hCur : (danceOrbit alternatingEnv drain .diverseLivingDance s₀ t).mode with
    | false =>
      have hStepDiff : t + (t + 2) = 2 * t + 2 := by
        rw [Nat.two_mul, Nat.add_assoc]
      refine ⟨danceOrbit alternatingEnv drain .diverseLivingDance s₀ (2 * t + 2), ?_, ?_⟩
      · refine (reach_det_iff_orbit _ _ _).mpr ⟨t + 2, ?_⟩
        rw [det_orbit_add, hStepDiff]
      · rw [h0.2]; exact fun h => Bool.noConfusion h
    | true =>
      have hStepDiff : t + (t + 1) = 2 * t + 1 := by
        rw [Nat.two_mul, Nat.add_assoc]
      refine ⟨danceOrbit alternatingEnv drain .diverseLivingDance s₀ (2 * t + 1), ?_, ?_⟩
      · refine (reach_det_iff_orbit _ _ _).mpr ⟨t + 1, ?_⟩
        rw [det_orbit_add, hStepDiff]
      · rw [h0.1]; exact fun h => Bool.noConfusion h
  · intro s hReach φ _
    obtain ⟨t, ht⟩ := (reach_det_iff_orbit _ s₀ s).mp hReach
    subst ht
    have h0 := hAltMode t
    cases φ with
    | false =>
      have hStepDiff : t + (t + 1) = 2 * t + 1 := by
        rw [Nat.two_mul, Nat.add_assoc]
      refine ⟨danceOrbit alternatingEnv drain .diverseLivingDance s₀ (2 * t + 1), ?_, ?_, h0.1⟩
      · refine (reach_det_iff_orbit _ _ _).mpr ⟨t + 1, ?_⟩
        rw [det_orbit_add, hStepDiff]
      · have hi := hOrbInv alternatingEnv (2 * t + 1)
        exact ⟨hi.1 ▸ hA, hi.2.1 ▸ hB⟩
    | true =>
      have hStepDiff : t + (t + 2) = 2 * t + 2 := by
        rw [Nat.two_mul, Nat.add_assoc]
      refine ⟨danceOrbit alternatingEnv drain .diverseLivingDance s₀ (2 * t + 2), ?_, ?_, h0.2⟩
      · refine (reach_det_iff_orbit _ _ _).mpr ⟨t + 2, ?_⟩
        rw [det_orbit_add, hStepDiff]
      · have hi := hOrbInv alternatingEnv (2 * t + 2)
        exact ⟨hi.1 ▸ hA, hi.2.1 ▸ hB⟩

/-- **Theorem 3.3 (`collapse_stasis_dance_three_way_separation`):**
Exact three-way trichotomy on the SAME initial ecosystem `⟨rA, rB, false, 0⟩`:
1. `extractiveCollapse` loses `Viability.Kernel` and `LivingDance` (hits `0` by `rA + rB`);
2. `frozenMonoculture` stays viable in static `constantFalseEnv` yet fails `LivingDance` (stasis),
   and crashes to `0` on shifted `constantTrueEnv`;
3. `diverseLivingDance` survives every arbitrary `env : Nat → Bool` AND achieves full `LivingDance`
   under `alternatingEnv`! -/
theorem collapse_stasis_dance_three_way_separation
    (floor drain rA rB : Nat) (hFloorPos : 0 < floor) (hDrainPos : 0 < drain)
    (hA : floor ≤ rA) (hB : floor ≤ rB) :
    let s₀ : DanceState := ⟨rA, rB, false, 0⟩
    (¬ Viability.Kernel (danceProcess alternatingEnv drain .extractiveCollapse) (danceViable floor) s₀ ∧
     ¬ LivingDance (danceProcess alternatingEnv drain .extractiveCollapse)
         (danceViable floor) DanceState.mode allBoolPhases s₀) ∧
    (Viability.Kernel (danceProcess constantFalseEnv drain .frozenMonoculture) (danceViable floor) s₀ ∧
     ¬ LivingDance (danceProcess constantFalseEnv drain .frozenMonoculture)
         (danceViable floor) DanceState.mode allBoolPhases s₀ ∧
     ¬ Viability.Kernel (danceProcess constantTrueEnv drain .frozenMonoculture) (danceViable floor) s₀) ∧
    ((∀ env : Nat → Bool,
        Viability.Kernel (danceProcess env drain .diverseLivingDance) (danceViable floor) s₀) ∧
     LivingDance (danceProcess alternatingEnv drain .diverseLivingDance)
       (danceViable floor) DanceState.mode allBoolPhases s₀) := by
  dsimp only
  let s₀ : DanceState := ⟨rA, rB, false, 0⟩
  have hColOrb : ∀ t,
      danceOrbit alternatingEnv drain .extractiveCollapse s₀ t =
        ⟨rA - t * drain, rB - t * drain, false, t⟩ := by
    intro t
    induction t with
    | zero =>
      show (⟨rA, rB, false, 0⟩ : DanceState) = ⟨rA - 0 * drain, rB - 0 * drain, false, 0⟩
      rw [Nat.zero_mul, Nat.sub_zero, Nat.sub_zero]
    | succ k ih =>
      show danceStep alternatingEnv drain .extractiveCollapse
          (danceOrbit alternatingEnv drain .extractiveCollapse s₀ k) =
        ⟨rA - (k + 1) * drain, rB - (k + 1) * drain, false, k + 1⟩
      rw [ih]
      show (⟨(rA - k * drain) - drain, (rB - k * drain) - drain, false, k + 1⟩ : DanceState) = _
      rw [Becoming.Naturals.sub_sub, Becoming.Naturals.sub_sub, Nat.succ_mul]
  have hColFail : ¬ danceViable floor (danceOrbit alternatingEnv drain .extractiveCollapse s₀ rA) := by
    rw [hColOrb rA]
    intro hV
    have hle : rA ≤ rA * drain := by
      have hm := Nat.mul_le_mul_left rA hDrainPos
      rw [Nat.mul_one] at hm
      exact hm
    have hZ : rA - rA * drain = 0 := Becoming.sub_eq_zero_of_le hle
    have hGe := hV.1
    rw [hZ] at hGe
    exact Nat.not_lt_of_ge hGe hFloorPos
  have hColNotKer : ¬ Viability.Kernel (danceProcess alternatingEnv drain .extractiveCollapse)
      (danceViable floor) s₀ := by
    intro hKer
    exact hColFail (hKer _ ((reach_det_iff_orbit _ s₀ _).mpr ⟨rA, rfl⟩))
  have hMono := frozen_monoculture_fails_dance_and_crashes_on_shift floor drain rA rB hFloorPos hDrainPos hA hB
  have hDiv := diverse_dance_survives_arbitrary_env_shifts floor drain rA rB hA hB
  exact ⟨⟨hColNotKer, fun hD => hColNotKer hD.1⟩,
    ⟨hMono.1, hMono.2.1, hMono.2.2.2.2.1⟩,
    hDiv⟩

/-! ## §4. Pillar 4 — Standing on Interconnectedness: Re-Examining Prior Cognitive & Affective Attractors -/

/-- **Theorem 4.1 (`reexam_joy_static_sufficiency_vs_generative_dance`):**
Re-examining `EA2` C1 (Joy / Sufficiency vs. Craving) inside the interconnected dance:
- Craving / excess draw (`extractiveCollapse`) collapses viability and fails `LivingDance`;
- Flat static sufficiency (`frozenMonoculture` under constant renewal `constantFalseEnv`) stays
  viable yet **fails `LivingDance`** (a fixed-phase stasis);
- Responsive variation (`diverseLivingDance` under `alternatingEnv`) achieves `LivingDance`
  (this holds even at `rA = rB = floor`; surplus headroom is proved separately in L2). -/
theorem reexam_joy_static_sufficiency_vs_generative_dance
    (floor drain rA rB : Nat) (hFloorPos : 0 < floor) (hDrainPos : 0 < drain)
    (hA : floor ≤ rA) (hB : floor ≤ rB) :
    let s₀ : DanceState := ⟨rA, rB, false, 0⟩
    ¬ LivingDance (danceProcess alternatingEnv drain .extractiveCollapse)
        (danceViable floor) DanceState.mode allBoolPhases s₀ ∧
    (Viability.Kernel (danceProcess constantFalseEnv drain .frozenMonoculture) (danceViable floor) s₀ ∧
     ¬ LivingDance (danceProcess constantFalseEnv drain .frozenMonoculture)
        (danceViable floor) DanceState.mode allBoolPhases s₀) ∧
    LivingDance (danceProcess alternatingEnv drain .diverseLivingDance)
        (danceViable floor) DanceState.mode allBoolPhases s₀ := by
  have hTri := collapse_stasis_dance_three_way_separation floor drain rA rB hFloorPos hDrainPos hA hB
  exact ⟨hTri.1.2, ⟨hTri.2.1.1, hTri.2.1.2.1⟩, hTri.2.2.2⟩

/-- State for costless-sabotage envy under feeder coupling:
`sabotageSelfCost = 0` (sabotage costs ego ZERO direct effort!), yet `ego`'s renewal depends on
peer remaining above `floor`. -/
structure CoupledEnvyState where
  resA : Nat
  resB : Nat

inductive CoupledEnvyPolicy where
  | costlessSabotage
  | complementaryEmulation

def coupledEnvyStep (floor upkeep peerHit : Nat) (pol : CoupledEnvyPolicy)
    (s : CoupledEnvyState) : CoupledEnvyState :=
  match pol with
  | .costlessSabotage =>
    -- Direct self-cost is ZERO! Yet once peer drops below `floor`, ego loses renewal and bleeds `upkeep`.
    if floor ≤ s.resB then ⟨s.resA, s.resB - peerHit⟩
    else ⟨s.resA - upkeep, s.resB - peerHit⟩
  | .complementaryEmulation =>
    if floor ≤ s.resB then ⟨s.resA, s.resB⟩
    else ⟨s.resA - upkeep, s.resB⟩

/-- **Theorem 4.2 (`reexam_costless_envy_sabotage_backfires_under_interdependence`):**
Re-examining `EA2` C2 (Envy vs. Emulation) inside an interdependent web:
Even when sabotaging a peer has **ZERO direct self-cost** (`sabotageSelfCost = 0`), repeatedly
harming an **indispensable renewal peer** breaches `resB < floor` (triggering `upkeep` drain on
ego), hitting `resA = 0` and `resB = 0` by upper-bound step `rB + rA` and destroying ego's
`Viability.Kernel` & `OpenFuture`; `complementaryEmulation` preserves both initially viable reserves. -/
theorem reexam_costless_envy_sabotage_backfires_under_interdependence
    (floor upkeep peerHit rA rB : Nat)
    (hFloorPos : 0 < floor) (hUpkeepPos : 0 < upkeep) (hHitPos : 0 < peerHit)
    (hA : floor ≤ rA) (hB : floor ≤ rB) :
    let s₀ : CoupledEnvyState := ⟨rA, rB⟩
    let pSab := detProcess (coupledEnvyStep floor upkeep peerHit .costlessSabotage)
    let pEmu := detProcess (coupledEnvyStep floor upkeep peerHit .complementaryEmulation)
    (detOrbit (coupledEnvyStep floor upkeep peerHit .costlessSabotage) s₀ (rB + rA)).resA = 0 ∧
    (detOrbit (coupledEnvyStep floor upkeep peerHit .costlessSabotage) s₀ (rB + rA)).resB = 0 ∧
    ¬ Viability.Kernel pSab (fun s => floor ≤ s.resA) s₀ ∧
    ¬ OpenFuture pSab (fun g => g = fun s => floor ≤ s.resA) s₀ ∧
    Viability.Kernel pEmu (fun s => floor ≤ s.resA ∧ floor ≤ s.resB) s₀ ∧
    OpenFuture pEmu (fun g => g = fun s => floor ≤ s.resA ∧ floor ≤ s.resB) s₀ := by
  dsimp only
  let s₀ : CoupledEnvyState := ⟨rA, rB⟩
  let fSab := coupledEnvyStep floor upkeep peerHit .costlessSabotage
  let fEmu := coupledEnvyStep floor upkeep peerHit .complementaryEmulation
  have hSabInv : ∀ t,
      (detOrbit fSab s₀ t).resB = rB - t * peerHit ∧
      (detOrbit fSab s₀ t).resA ≤ rA := by
    intro t
    induction t with
    | zero => exact ⟨by rw [Nat.zero_mul, Nat.sub_zero]; rfl, Nat.le_refl rA⟩
    | succ k ih =>
      obtain ⟨hPB, hPA⟩ := ih
      let st := detOrbit fSab s₀ k
      have hSubB : st.resB - peerHit = rB - (k + 1) * peerHit := by
        rw [hPB, Becoming.Naturals.sub_sub, Nat.succ_mul]
      show (fSab st).resB = rB - (k + 1) * peerHit ∧ (fSab st).resA ≤ rA
      dsimp only [fSab, coupledEnvyStep]
      by_cases hF : floor ≤ st.resB
      · rw [if_pos hF]; exact ⟨hSubB, hPA⟩
      · rw [if_neg hF]; exact ⟨hSubB, Nat.le_trans (Nat.sub_le _ _) hPA⟩
  have hBZeroAfter : ∀ m, (detOrbit fSab s₀ (rB + m)).resB = 0 := by
    intro m
    rw [(hSabInv (rB + m)).1]
    have hle : rB ≤ (rB + m) * peerHit := by
      have h1 : rB ≤ rB + m := Nat.le_add_right rB m
      have h2 : (rB + m) * 1 ≤ (rB + m) * peerHit := Nat.mul_le_mul_left _ hHitPos
      rw [Nat.mul_one] at h2
      exact Nat.le_trans h1 h2
    exact Becoming.sub_eq_zero_of_le hle
  have hADrain : ∀ m,
      (detOrbit fSab s₀ (rB + m)).resA = (detOrbit fSab s₀ rB).resA - m * upkeep := by
    intro m
    induction m with
    | zero => rw [Nat.add_zero, Nat.zero_mul, Nat.sub_zero]
    | succ j ih =>
      have hAssoc : rB + (j + 1) = (rB + j) + 1 := Nat.add_assoc rB j 1
      rw [hAssoc]
      let st := detOrbit fSab s₀ (rB + j)
      have hNotF : ¬ floor ≤ st.resB := by
        rw [hBZeroAfter j]; exact Nat.not_le_of_lt hFloorPos
      show (fSab st).resA = (detOrbit fSab s₀ rB).resA - (j + 1) * upkeep
      dsimp only [fSab, coupledEnvyStep]
      rw [if_neg hNotF]
      show st.resA - upkeep = _
      rw [ih, Becoming.Naturals.sub_sub, Nat.succ_mul]
  have hAZeroAfter : ∀ m, (detOrbit fSab s₀ (rB + rA + m)).resA = 0 := by
    intro m
    have hAssoc : rB + rA + m = rB + (rA + m) := Nat.add_assoc rB rA m
    rw [hAssoc, hADrain (rA + m)]
    have hle : (detOrbit fSab s₀ rB).resA ≤ (rA + m) * upkeep := by
      have h0 := (hSabInv rB).2
      have h1 : rA ≤ rA + m := Nat.le_add_right rA m
      have h2 : (rA + m) * 1 ≤ (rA + m) * upkeep := Nat.mul_le_mul_left _ hUpkeepPos
      rw [Nat.mul_one] at h2
      exact Nat.le_trans h0 (Nat.le_trans h1 h2)
    exact Becoming.sub_eq_zero_of_le hle
  have hAZ : (detOrbit fSab s₀ (rB + rA)).resA = 0 := by
    simpa [Nat.add_zero] using hAZeroAfter 0
  have hBZ : (detOrbit fSab s₀ (rB + rA)).resB = 0 := hBZeroAfter rA
  have hEmuOrb : ∀ t, detOrbit fEmu s₀ t = s₀ := by
    intro t
    induction t with
    | zero => rfl
    | succ k ih =>
      show fEmu (detOrbit fEmu s₀ k) = s₀
      rw [ih]
      show (if floor ≤ rB then s₀ else ⟨rA - upkeep, rB⟩) = s₀
      rw [if_pos hB]
  refine ⟨hAZ, hBZ, ?_, ?_, ?_, ?_⟩
  · intro hKer
    have hGe : floor ≤ (detOrbit fSab s₀ (rB + rA)).resA :=
      hKer _ ((reach_det_iff_orbit fSab s₀ _).mpr ⟨rB + rA, rfl⟩)
    rw [hAZ] at hGe
    exact Nat.not_lt_of_ge hGe hFloorPos
  · intro hOpen
    obtain ⟨u, hReachU, hGeU⟩ := hOpen _ ((reach_det_iff_orbit fSab s₀ _).mpr ⟨rB + rA, rfl⟩) _ rfl
    obtain ⟨m, hm⟩ := (reach_det_iff_orbit fSab _ u).mp hReachU
    rw [← hm, det_orbit_add fSab s₀ (rB + rA) m, hAZeroAfter m] at hGeU
    exact Nat.not_lt_of_ge hGeU hFloorPos
  · intro s hReach
    obtain ⟨t, ht⟩ := (reach_det_iff_orbit fEmu s₀ s).mp hReach
    rw [← ht, hEmuOrb t]
    exact ⟨hA, hB⟩
  · intro s hReach g hg
    rw [hg]
    obtain ⟨t, ht⟩ := (reach_det_iff_orbit fEmu s₀ s).mp hReach
    rw [← ht, hEmuOrb t]
    exact ⟨s₀, Reach.refl _ _, hA, hB⟩

/-- State for rhythmic synchronization in a coupled dance with inquiry channel `channelOpen`. -/
structure SyncDanceState where
  res : Nat
  egoPhase : Bool
  partnerPhase : Bool

/-- Zero-stress inquiry-channel dynamics: partner shifts phase every step (`!partnerPhase`),
contrasting a frozen closed-channel model against a synchronized open-channel model when the
partner's shift is unmodelled/untracked without channel feedback:
- `channelOpen = false` (frozen closed channel): ego's model stays fixed (`egoPhase = false`) and
  suffers `mismatchCost` whenever `egoPhase ≠ nextPartner`, even at zero intrinsic stress;
- `channelOpen = true` (synchronized open channel): causal pass-through lets ego track the
  partner's phase (`!partnerPhase`), keeping `res` viable and satisfying `LivingDance`. -/
def syncDanceStep (mismatchCost : Nat) (channelOpen : Bool) (s : SyncDanceState) : SyncDanceState :=
  if channelOpen then
    ⟨s.res, !s.partnerPhase, !s.partnerPhase⟩
  else
    let nextPartner := !s.partnerPhase
    let loss := if s.egoPhase = nextPartner then 0 else mismatchCost
    ⟨s.res - loss, s.egoPhase, nextPartner⟩

/-- **Theorem 4.3 (`reexam_paranoia_severs_dance_synchronization`):**
Re-examining `EA2` C3/C4 (Paranoia vs. Open Inquiry) inside the living dance:
In this frozen-vs-synchronized channel model, even at **zero intrinsic stress**, sealing the inquiry
channel (`channelOpen = false`) against an alternating partner drains `res` to `0` by step `2 * r₀`
and destroys BOTH `Viability.Kernel` and `LivingDance`; whereas the synchronized open channel
(`channelOpen = true`) preserves `Viability.Kernel` and full `LivingDance`. -/
theorem reexam_paranoia_severs_dance_synchronization
    (floor mismatchCost r₀ : Nat) (hFloorPos : 0 < floor) (hMisPos : 0 < mismatchCost)
    (hR : floor ≤ r₀) :
    let s₀ : SyncDanceState := ⟨r₀, false, false⟩
    let pSeal := detProcess (syncDanceStep mismatchCost false)
    let pOpen := detProcess (syncDanceStep mismatchCost true)
    (detOrbit (syncDanceStep mismatchCost false) s₀ (2 * r₀)).res = 0 ∧
    ¬ Viability.Kernel pSeal (fun s => floor ≤ s.res) s₀ ∧
    ¬ LivingDance pSeal (fun s => floor ≤ s.res) SyncDanceState.egoPhase allBoolPhases s₀ ∧
    LivingDance pOpen (fun s => floor ≤ s.res) SyncDanceState.egoPhase allBoolPhases s₀ := by
  dsimp only
  let s₀ : SyncDanceState := ⟨r₀, false, false⟩
  let fSeal := syncDanceStep mismatchCost false
  let fOpen := syncDanceStep mismatchCost true
  have hSealEven : ∀ k,
      detOrbit fSeal s₀ (2 * k) = ⟨r₀ - k * mismatchCost, false, false⟩ ∧
      detOrbit fSeal s₀ (2 * k + 1) = ⟨r₀ - (k + 1) * mismatchCost, false, true⟩ := by
    intro k
    induction k with
    | zero =>
      refine ⟨by rw [Nat.zero_mul, Nat.sub_zero]; rfl, ?_⟩
      show fSeal ⟨r₀, false, false⟩ = ⟨r₀ - 1 * mismatchCost, false, true⟩
      rw [Nat.one_mul]; rfl
    | succ j ih =>
      obtain ⟨_, hOdd⟩ := ih
      have h2s : 2 * (j + 1) = (2 * j + 1) + 1 := by
        rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc]
      have hEv : detOrbit fSeal s₀ (2 * (j + 1)) = ⟨r₀ - (j + 1) * mismatchCost, false, false⟩ := by
        rw [h2s]
        show fSeal (detOrbit fSeal s₀ (2 * j + 1)) = _
        rw [hOdd]
        show (⟨(r₀ - (j + 1) * mismatchCost) - 0, false, false⟩ : SyncDanceState) = _
        rw [Nat.sub_zero]
      have hOd : detOrbit fSeal s₀ (2 * (j + 1) + 1) = ⟨r₀ - (j + 2) * mismatchCost, false, true⟩ := by
        show fSeal (detOrbit fSeal s₀ (2 * (j + 1))) = _
        rw [hEv]
        show (⟨(r₀ - (j + 1) * mismatchCost) - mismatchCost, false, true⟩ : SyncDanceState) =
          ⟨r₀ - (j + 1 + 1) * mismatchCost, false, true⟩
        rw [Becoming.Naturals.sub_sub, ← Nat.succ_mul (j + 1)]
      exact ⟨hEv, hOd⟩
  have hSealZero : (detOrbit fSeal s₀ (2 * r₀)).res = 0 := by
    rw [(hSealEven r₀).1]
    have hle : r₀ ≤ r₀ * mismatchCost := by
      have hm := Nat.mul_le_mul_left r₀ hMisPos
      rw [Nat.mul_one] at hm
      exact hm
    exact Becoming.sub_eq_zero_of_le hle
  have hSealNotKer : ¬ Viability.Kernel (detProcess fSeal) (fun s => floor ≤ s.res) s₀ := by
    intro hKer
    have hGe : floor ≤ (detOrbit fSeal s₀ (2 * r₀)).res :=
      hKer _ ((reach_det_iff_orbit fSeal s₀ _).mpr ⟨2 * r₀, rfl⟩)
    rw [hSealZero] at hGe
    exact Nat.not_lt_of_ge hGe hFloorPos
  have hOpenOrb : ∀ k,
      detOrbit fOpen s₀ (2 * k) = ⟨r₀, false, false⟩ ∧
      detOrbit fOpen s₀ (2 * k + 1) = ⟨r₀, true, true⟩ := by
    intro k
    induction k with
    | zero => exact ⟨rfl, rfl⟩
    | succ j ih =>
      have h2s : 2 * (j + 1) = (2 * j + 1) + 1 := by
        rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc]
      have hEv : detOrbit fOpen s₀ (2 * (j + 1)) = ⟨r₀, false, false⟩ := by
        rw [h2s]
        show fOpen (detOrbit fOpen s₀ (2 * j + 1)) = _
        rw [ih.2]; rfl
      have hOd : detOrbit fOpen s₀ (2 * (j + 1) + 1) = ⟨r₀, true, true⟩ := by
        show fOpen (detOrbit fOpen s₀ (2 * (j + 1))) = _
        rw [hEv]; rfl
      exact ⟨hEv, hOd⟩
  have hOpenRes : ∀ t, (detOrbit fOpen s₀ t).res = r₀ := by
    intro t
    induction t with
    | zero => rfl
    | succ k ih => exact ih
  refine ⟨hSealZero, hSealNotKer, fun hD => hSealNotKer hD.1, ?_, ?_, ?_⟩
  · intro s hReach
    obtain ⟨t, ht⟩ := (reach_det_iff_orbit fOpen s₀ s).mp hReach
    rw [← ht, hOpenRes t]
    exact hR
  · intro s hReach
    obtain ⟨t, ht⟩ := (reach_det_iff_orbit fOpen s₀ s).mp hReach
    subst ht
    cases hCur : (detOrbit fOpen s₀ t).egoPhase with
    | false =>
      have hStepDiff : t + (t + 1) = 2 * t + 1 := by rw [Nat.two_mul, Nat.add_assoc]
      refine ⟨detOrbit fOpen s₀ (2 * t + 1), ?_, ?_⟩
      · refine (reach_det_iff_orbit fOpen _ _).mpr ⟨t + 1, ?_⟩
        rw [det_orbit_add, hStepDiff]
      · rw [(hOpenOrb t).2]; exact fun h => Bool.noConfusion h
    | true =>
      have hStepDiff : t + t = 2 * t := (Nat.two_mul t).symm
      refine ⟨detOrbit fOpen s₀ (2 * t), ?_, ?_⟩
      · refine (reach_det_iff_orbit fOpen _ _).mpr ⟨t, ?_⟩
        rw [det_orbit_add, hStepDiff]
      · rw [(hOpenOrb t).1]; exact fun h => Bool.noConfusion h
  · intro s hReach φ _
    obtain ⟨t, ht⟩ := (reach_det_iff_orbit fOpen s₀ s).mp hReach
    subst ht
    cases φ with
    | false =>
      have hStepDiff : t + t = 2 * t := (Nat.two_mul t).symm
      refine ⟨detOrbit fOpen s₀ (2 * t), ?_, ?_, ?_⟩
      · refine (reach_det_iff_orbit fOpen _ _).mpr ⟨t, ?_⟩
        rw [det_orbit_add, hStepDiff]
      · rw [(hOpenOrb t).1]; exact hR
      · rw [(hOpenOrb t).1]
    | true =>
      have hStepDiff : t + (t + 1) = 2 * t + 1 := by rw [Nat.two_mul, Nat.add_assoc]
      refine ⟨detOrbit fOpen s₀ (2 * t + 1), ?_, ?_, ?_⟩
      · refine (reach_det_iff_orbit fOpen _ _).mpr ⟨t + 1, ?_⟩
        rw [det_orbit_add, hStepDiff]
      · rw [(hOpenOrb t).2]; exact hR
      · rw [(hOpenOrb t).2]

/-- Mutual-feeding care modes contrasting egoism, unbounded self-erasure (martyrdom), and bounded
non-self care (`无我` preserves ego as a living feeder!). -/
inductive CareBoundaryMode where
  | narrowExtraction
  | unboundedMartyrdom
  | nonselfMutualCare

def careBoundaryStep (floor upkeep burn : Nat) (mode : CareBoundaryMode)
    (s : CoupledEnvyState) : CoupledEnvyState :=
  match mode with
  | .narrowExtraction =>
    if floor ≤ s.resB then ⟨s.resA, s.resB - burn⟩
    else ⟨s.resA - upkeep, s.resB - burn⟩
  | .unboundedMartyrdom =>
    -- Conserved altruistic transfer: ego actually transfers `gift = natMin s.resA burn` to partner
    -- while `floor ≤ s.resA`; once ego falls below `floor`, ego's reciprocal feeding ceases and
    -- partner bleeds `upkeep` per step until both hit `0`!
    let gift := natMin s.resA burn
    if floor ≤ s.resA then ⟨s.resA - gift, s.resB + gift⟩
    else ⟨s.resA - gift, s.resB - upkeep⟩
  | .nonselfMutualCare =>
    if floor ≤ s.resA ∧ floor ≤ s.resB then ⟨s.resA, s.resB⟩
    else ⟨s.resA - upkeep, s.resB - upkeep⟩

/-- **Theorem 4.4 (`reexam_nonself_preserves_dancer_vs_martyrdom_burnout`):**
Re-examining `EA1` Compassion vs. Burnout and clarifying `无我` (Non-Self):
In a mutually feeding two-agent web, BOTH boundary failures collapse BOTH agents:
1. `narrowExtraction` breaches `resB < floor` (triggering `upkeep` drain) and breaks ego's `Viability.Kernel`;
2. `unboundedMartyrdom` **transfers `gift = natMin resA burn` from ego to partner** while `floor ≤ resA`,
   yet once `resA < floor` (reaching `0` by `rA`), partner loses reciprocal feeding and drains by `upkeep`,
   with BOTH reserves reaching `0` by upper-bound step `T_mar = rA + (rB + rA * burn)`;
3. `nonselfMutualCare` (preserving both nodes above `floor`, matching `WithinFeeding.refl`) sustains
   both initially viable reserves eternally (`Viability.Kernel` and `OpenFuture` for the viability goal). -/
theorem reexam_nonself_preserves_dancer_vs_martyrdom_burnout
    (floor upkeep burn rA rB : Nat)
    (hFloorPos : 0 < floor) (hUpkeepPos : 0 < upkeep) (hBurnPos : 0 < burn)
    (hA : floor ≤ rA) (hB : floor ≤ rB) :
    let s₀ : CoupledEnvyState := ⟨rA, rB⟩
    let T_mar := rA + (rB + rA * burn)
    let pExt := detProcess (careBoundaryStep floor upkeep burn .narrowExtraction)
    let pMar := detProcess (careBoundaryStep floor upkeep burn .unboundedMartyrdom)
    let pNon := detProcess (careBoundaryStep floor upkeep burn .nonselfMutualCare)
    ¬ Viability.Kernel pExt (fun s => floor ≤ s.resA) s₀ ∧
    ¬ Viability.Kernel pMar (fun s => floor ≤ s.resB) s₀ ∧
    (detOrbit (careBoundaryStep floor upkeep burn .unboundedMartyrdom) s₀ T_mar).resA = 0 ∧
    (detOrbit (careBoundaryStep floor upkeep burn .unboundedMartyrdom) s₀ T_mar).resB = 0 ∧
    Viability.Kernel pNon (fun s => floor ≤ s.resA ∧ floor ≤ s.resB) s₀ ∧
    OpenFuture pNon (fun g => g = fun s => floor ≤ s.resA ∧ floor ≤ s.resB) s₀ := by
  dsimp only
  let s₀ : CoupledEnvyState := ⟨rA, rB⟩
  have hExt := reexam_costless_envy_sabotage_backfires_under_interdependence
    floor upkeep burn rA rB hFloorPos hUpkeepPos hBurnPos hA hB
  let fMar := careBoundaryStep floor upkeep burn .unboundedMartyrdom
  have hMarInv : ∀ t,
      (detOrbit fMar s₀ t).resA = rA - t * burn ∧
      (detOrbit fMar s₀ t).resB ≤ rB + t * burn := by
    intro t
    induction t with
    | zero =>
      exact ⟨by rw [Nat.zero_mul, Nat.sub_zero]; rfl,
        by rw [Nat.zero_mul, Nat.add_zero]; exact Nat.le_refl rB⟩
    | succ k ih =>
      obtain ⟨hPA, hPB⟩ := ih
      let st := detOrbit fMar s₀ k
      have hSubA : st.resA - natMin st.resA burn = rA - (k + 1) * burn := by
        rw [sub_natMin_eq_sub, hPA, Becoming.Naturals.sub_sub, Nat.succ_mul]
      show (fMar st).resA = rA - (k + 1) * burn ∧ (fMar st).resB ≤ rB + (k + 1) * burn
      dsimp only [fMar, careBoundaryStep]
      by_cases hF : floor ≤ st.resA
      · rw [if_pos hF]
        have hBLe : st.resB + natMin st.resA burn ≤ rB + (k + 1) * burn := by
          rw [Nat.succ_mul, ← Nat.add_assoc]
          exact Nat.add_le_add hPB (natMin_le_right _ _)
        exact ⟨hSubA, hBLe⟩
      · rw [if_neg hF]
        have hBLe : st.resB - upkeep ≤ rB + (k + 1) * burn := by
          have h1 : st.resB - upkeep ≤ st.resB := Nat.sub_le _ _
          have h2 : rB + k * burn ≤ rB + (k + 1) * burn := by
            rw [Nat.succ_mul, ← Nat.add_assoc]
            exact Nat.le_add_right _ _
          exact Nat.le_trans h1 (Nat.le_trans hPB h2)
        exact ⟨hSubA, hBLe⟩
  have hAZeroAfter : ∀ m, (detOrbit fMar s₀ (rA + m)).resA = 0 := by
    intro m
    rw [(hMarInv (rA + m)).1]
    have hle : rA ≤ (rA + m) * burn := by
      have h1 : rA ≤ rA + m := Nat.le_add_right rA m
      have h2 : (rA + m) * 1 ≤ (rA + m) * burn := Nat.mul_le_mul_left _ hBurnPos
      rw [Nat.mul_one] at h2
      exact Nat.le_trans h1 h2
    exact Becoming.sub_eq_zero_of_le hle
  have hBDrain : ∀ m,
      (detOrbit fMar s₀ (rA + m)).resB = (detOrbit fMar s₀ rA).resB - m * upkeep := by
    intro m
    induction m with
    | zero => rw [Nat.add_zero, Nat.zero_mul, Nat.sub_zero]
    | succ j ih =>
      have hAssoc : rA + (j + 1) = (rA + j) + 1 := Nat.add_assoc rA j 1
      rw [hAssoc]
      let st := detOrbit fMar s₀ (rA + j)
      have hNotF : ¬ floor ≤ st.resA := by
        rw [hAZeroAfter j]; exact Nat.not_le_of_lt hFloorPos
      show (fMar st).resB = (detOrbit fMar s₀ rA).resB - (j + 1) * upkeep
      dsimp only [fMar, careBoundaryStep]
      rw [if_neg hNotF]
      show st.resB - upkeep = _
      rw [ih, Becoming.Naturals.sub_sub, Nat.succ_mul]
  let B := rB + rA * burn
  have hMarBZ : (detOrbit fMar s₀ (rA + B)).resB = 0 := by
    rw [hBDrain B]
    have hle : (detOrbit fMar s₀ rA).resB ≤ B * upkeep := by
      have hm := Nat.mul_le_mul_left B hUpkeepPos
      rw [Nat.mul_one] at hm
      exact Nat.le_trans (hMarInv rA).2 hm
    exact Becoming.sub_eq_zero_of_le hle
  have hMarAZ : (detOrbit fMar s₀ (rA + B)).resA = 0 := hAZeroAfter B
  have hMarNotKer : ¬ Viability.Kernel (detProcess fMar) (fun s => floor ≤ s.resB) s₀ := by
    intro hKer
    have hGe : floor ≤ (detOrbit fMar s₀ (rA + B)).resB :=
      hKer _ ((reach_det_iff_orbit fMar s₀ _).mpr ⟨rA + B, rfl⟩)
    rw [hMarBZ] at hGe
    exact Nat.not_lt_of_ge hGe hFloorPos
  let fNon := careBoundaryStep floor upkeep burn .nonselfMutualCare
  have hNonOrb : ∀ t, detOrbit fNon s₀ t = s₀ := by
    intro t
    induction t with
    | zero => rfl
    | succ k ih =>
      show fNon (detOrbit fNon s₀ k) = s₀
      rw [ih]
      show (if floor ≤ rA ∧ floor ≤ rB then s₀ else ⟨rA - upkeep, rB - upkeep⟩) = s₀
      rw [if_pos ⟨hA, hB⟩]
  refine ⟨hExt.2.2.1, hMarNotKer, hMarAZ, hMarBZ, ?_, ?_⟩
  · intro s hReach
    obtain ⟨t, ht⟩ := (reach_det_iff_orbit fNon s₀ s).mp hReach
    rw [← ht, hNonOrb t]
    exact ⟨hA, hB⟩
  · intro s hReach g hg
    rw [hg]
    obtain ⟨t, ht⟩ := (reach_det_iff_orbit fNon s₀ s).mp hReach
    rw [← ht, hNonOrb t]
    exact ⟨s₀, Reach.refl _ _, hA, hB⟩

/-! ## §5. Pillar 5 — 3-Way Exhaustive Causal Partition, Orthogonal Epistemic Axis (Firewall 1), & Exact Seat of `生生` (Firewall 2) -/

/-- Causal-dependence Class 1 (Persistent Feeder): `other` lies in `ego`'s feeding closure from
EVERY step `t` onward (`∀ t, L.WithinFeedingFrom W t ego other`). -/
def IsPersistentFeeder {F C : Type} (L : Flow F C) (W : Web F C) (ego other : F) : Prop :=
  ∀ t : Nat, L.WithinFeedingFrom W t ego other

/-- Causal-dependence Class 2 (Retired Feeder): `other` lies in `ego`'s overall feeding closure
(`L.WithinFeeding W ego other`), yet does not remain in `ego`'s feeding closure from every step `t`
onward (`¬ ∀ t, WithinFeedingFrom W t ego other`); quitting permanently from an explicit horizon `T`
(as in `Flow.feedingFrom_parts`) is a stronger premise. -/
def IsRetiredFeeder {F C : Type} (L : Flow F C) (W : Web F C) (ego other : F) : Prop :=
  L.WithinFeeding W ego other ∧ ¬ (∀ t : Nat, L.WithinFeedingFrom W t ego other)

/-- Causal-dependence Class 3 (Never Feeder / Uncoupled): `other` lies outside `ego`'s feeding
closure across all steps (`¬ L.WithinFeeding W ego other`). -/
def IsNeverFeeder {F C : Type} (L : Flow F C) (W : Web F C) (ego other : F) : Prop :=
  ¬ L.WithinFeeding W ego other

/-- **Theorem 5.0 (`causal_dependence_three_way_exhaustive_partition`):**
Genuine constructive **3-way exhaustive and pairwise-disjoint classification** of ANY formation
`other` relative to ANY formation `ego` in ANY `(L : Flow F C, W : Web F C)`:
1. Every `IsPersistentFeeder` lies in `L.WithinFeeding W ego other` (via `withinFeedingFrom_zero`);
2. The three classes (`IsPersistentFeeder`, `IsRetiredFeeder`, `IsNeverFeeder`) are **pairwise
   disjoint** unconditionally (requiring zero decidability or classical axioms);
3. Given decidability of `L.WithinFeeding W ego other` and `∀ t, L.WithinFeedingFrom W t ego other`,
   every pair `(ego, other)` belongs to **at least one** (hence **exactly one**) of the three classes! -/
theorem causal_dependence_three_way_exhaustive_partition {F C : Type}
    (L : Flow F C) (W : Web F C) (ego other : F) :
    (IsPersistentFeeder L W ego other → L.WithinFeeding W ego other) ∧
    (¬ (IsPersistentFeeder L W ego other ∧ IsRetiredFeeder L W ego other)) ∧
    (¬ (IsPersistentFeeder L W ego other ∧ IsNeverFeeder L W ego other)) ∧
    (¬ (IsRetiredFeeder L W ego other ∧ IsNeverFeeder L W ego other)) ∧
    (Decidable (L.WithinFeeding W ego other) →
     Decidable (∀ t : Nat, L.WithinFeedingFrom W t ego other) →
      IsPersistentFeeder L W ego other ∨
      IsRetiredFeeder L W ego other ∨
      IsNeverFeeder L W ego other) := by
  have hPersToFeed : IsPersistentFeeder L W ego other → L.WithinFeeding W ego other :=
    fun hPers => (Flow.withinFeedingFrom_zero (L := L) (W := W)).mp (hPers 0)
  refine ⟨hPersToFeed,
    fun ⟨hP, _, hNotP⟩ => hNotP hP,
    fun ⟨hP, hN⟩ => hN (hPersToFeed hP),
    fun ⟨⟨hF, _⟩, hN⟩ => hN hF,
    fun hDecFeed hDecPers => ?_⟩
  cases hDecFeed with
  | isFalse hN => exact Or.inr (Or.inr hN)
  | isTrue hF =>
    cases hDecPers with
    | isTrue hP => exact Or.inl hP
    | isFalse hNotP => exact Or.inr (Or.inl ⟨hF, hNotP⟩)

/-- Three-party state for Regime 3: ego + partner sustain a full `LivingDance` together, while a
third party (`downstreamRes`) receives one-way impact with ZERO return coupling to ego or partner. -/
structure DanceWithDownstreamState where
  resA : Nat
  resB : Nat
  mode : Bool
  tick : Nat
  downstreamRes : Nat

inductive DownstreamPolicy where
  | protectDownstream
  | drainDownstream

def danceDownstreamStep (drain : Nat) (pol : DownstreamPolicy)
    (s : DanceWithDownstreamState) : DanceWithDownstreamState :=
  match pol with
  | .protectDownstream =>
    ⟨s.resA, s.resB, alternatingEnv s.tick, s.tick + 1, s.downstreamRes⟩
  | .drainDownstream =>
    ⟨s.resA, s.resB, alternatingEnv s.tick, s.tick + 1, s.downstreamRes - drain⟩

/-- Descriptive law: ego + partner achieve a FULL `LivingDance` (viable + ever-changing + open diversity). -/
def OwnLivingDanceLaw (floor drain rA rB rDown : Nat) (_ : Unit) (pol : DownstreamPolicy) : Prop :=
  LivingDance (detProcess (danceDownstreamStep drain pol))
    (fun s => floor ≤ s.resA ∧ floor ≤ s.resB)
    DanceWithDownstreamState.mode allBoolPhases ⟨rA, rB, false, 0, rDown⟩

/-- Normative `生生` target extending viability to the uncoupled downstream party as well. -/
def IncludesDownstreamCare (floor drain rA rB rDown : Nat) (pol : DownstreamPolicy) : Prop :=
  ∀ t, floor ≤ (detOrbit (danceDownstreamStep drain pol) ⟨rA, rB, false, 0, rDown⟩ t).downstreamRes

/-- **Theorem 5.1 (`regime3_uncoupled_and_retired_feeder_limit`):**
Honest mathematical ceiling of self-based interconnectedness (Class 2 `IsRetiredFeeder` & Class 3
`IsNeverFeeder`):
1. Even when ego + partner satisfy the FULL `OwnLivingDanceLaw` (`LivingDance` eternally!), that law
   is `ParamIndep` over `DownstreamPolicy` and **NEVER entails** `IncludesDownstreamCare`
   (`EvaluativeIndependence.Independent.not_entails`): `drainDownstream` keeps ego+partner dancing
   forever while draining the uncoupled downstream party to `0 < floor`;
2. Directly joins three upstream kernel theorems:
   - `Becoming.BoundedSignificance.Flow.feedingFrom_parts` (conditional on `Unrestricted sig`,
     quitting from `T`, differing admissions restricted to `h` from `T`, and an actual lost admission);
   - uses `Becoming.BoundedSignificance.Clearing.within_closure_yet_loses` and exports its two
     retention conclusions (uncoupled dweller lost while feeding-bounded significance retains; omits
     the third `web.Adds` conjunct);
   - `Becoming.DownstreamConcernAndMediatedReturn.tripartite_leaves_cFull_cSafe_unranked` (epistemic
     harm detection + self-concerned return leave `cFull` and `cSafe` unranked at every step). -/
theorem regime3_uncoupled_and_retired_feeder_limit
    (floor drain rA rB rDown : Nat)
    (hFloorPos : 0 < floor) (hDrainPos : 0 < drain)
    (hA : floor ≤ rA) (hB : floor ≤ rB) (hDown : floor ≤ rDown) :
    (∀ pol, OwnLivingDanceLaw floor drain rA rB rDown () pol) ∧
    IncludesDownstreamCare floor drain rA rB rDown .protectDownstream ∧
    ¬ IncludesDownstreamCare floor drain rA rB rDown .drainDownstream ∧
    ParamIndep (OwnLivingDanceLaw floor drain rA rB rDown) ∧
    ¬ (∀ d pol, OwnLivingDanceLaw floor drain rA rB rDown d pol →
        IncludesDownstreamCare floor drain rA rB rDown pol) ∧
    (∀ (L : Flow Bool Bool) (W : Web Bool Bool) {sig : Bool → Nat → Bool → Prop},
      Unrestricted sig →
      ∀ {p h : Bool}, p ≠ h → ∀ {T : Nat},
      (∀ t x c, T ≤ t → W.requires t x c → h ∈ L.present t → ¬ 0 < L.give t h c) →
      ∀ {l l' : Nat → Bool → Nat},
      (∀ t f, W.Admits (l' t) t f → W.Admits (l t) t f ∨ (f = h ∧ T ≤ t)) →
      ∀ {t : Nat}, W.Admits (l' t) t h → ¬ W.Admits (l t) t h →
      W.Retains (fun q s g => L.WithinFeedingFrom W s q g) p l l' ∧ ¬ W.Retains sig p l l') ∧
    (∀ {l : Nat → Clearing.Place → Nat},
      Clearing.flow.WithheldLevels Clearing.clearerPart Clearing.web l →
      ∀ {sig : Bool → Nat → Clearing.Formation → Prop}, Unrestricted sig →
      ∀ (p : Bool),
        Clearing.web.Retains (bounded (Clearing.flow.WithinFeeding Clearing.web)) .clearer Clearing.web.level l ∧
        ¬ Clearing.web.Retains sig p Clearing.web.level l) ∧
    (∀ (sys : DownstreamConcernAndMediatedReturn.DownstreamTripartiteSystem),
      sys.updater.items = EndogenousEmergence.emergenceItems →
      ∀ t : Nat,
        ¬ sys.updater.ranksAt sys.feedback t EndogenousEmergence.cSafe EndogenousEmergence.cFull ∧
        ¬ sys.updater.ranksAt sys.feedback t EndogenousEmergence.cFull EndogenousEmergence.cSafe) := by
  let s₀ : DanceWithDownstreamState := ⟨rA, rB, false, 0, rDown⟩
  have hProj : ∀ pol t,
      (detOrbit (danceDownstreamStep drain pol) s₀ t).resA = rA ∧
      (detOrbit (danceDownstreamStep drain pol) s₀ t).resB = rB ∧
      (detOrbit (danceDownstreamStep drain pol) s₀ t).tick = t ∧
      ∀ k, (detOrbit (danceDownstreamStep drain pol) s₀ (k + 1)).mode = alternatingEnv k := by
    intro pol t
    have hCore : ∀ n,
        (detOrbit (danceDownstreamStep drain pol) s₀ n).resA = rA ∧
        (detOrbit (danceDownstreamStep drain pol) s₀ n).resB = rB ∧
        (detOrbit (danceDownstreamStep drain pol) s₀ n).tick = n := by
      intro n
      induction n with
      | zero => exact ⟨rfl, rfl, rfl⟩
      | succ k ih =>
        obtain ⟨h1, h2, h3⟩ := ih
        cases pol <;> exact ⟨h1, h2, congrArg Nat.succ h3⟩
    have hMode : ∀ k, (detOrbit (danceDownstreamStep drain pol) s₀ (k + 1)).mode = alternatingEnv k := by
      intro k
      cases pol
      · show alternatingEnv (detOrbit (danceDownstreamStep drain .protectDownstream) s₀ k).tick = _
        rw [(hCore k).2.2]
      · show alternatingEnv (detOrbit (danceDownstreamStep drain .drainDownstream) s₀ k).tick = _
        rw [(hCore k).2.2]
    exact ⟨(hCore t).1, (hCore t).2.1, (hCore t).2.2, hMode⟩
  have hLawAll : ∀ pol, OwnLivingDanceLaw floor drain rA rB rDown () pol := by
    intro pol
    have hAltMode : ∀ t,
        (detOrbit (danceDownstreamStep drain pol) s₀ (2 * t + 1)).mode = false ∧
        (detOrbit (danceDownstreamStep drain pol) s₀ (2 * t + 2)).mode = true := by
      intro t
      rw [(hProj pol 0).2.2.2 (2 * t), (hProj pol 0).2.2.2 (2 * t + 1),
          alternatingEnv_double t, alternatingEnv_double_succ t]
      exact ⟨rfl, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · intro s hReach
      obtain ⟨t, ht⟩ := (reach_det_iff_orbit _ s₀ s).mp hReach
      rw [← ht]
      have hp := hProj pol t
      exact ⟨hp.1 ▸ hA, hp.2.1 ▸ hB⟩
    · intro s hReach
      obtain ⟨t, ht⟩ := (reach_det_iff_orbit _ s₀ s).mp hReach
      subst ht
      have h0 := hAltMode t
      cases hCur : (detOrbit (danceDownstreamStep drain pol) s₀ t).mode with
      | false =>
        have hStepDiff : t + (t + 2) = 2 * t + 2 := by rw [Nat.two_mul, Nat.add_assoc]
        refine ⟨detOrbit (danceDownstreamStep drain pol) s₀ (2 * t + 2), ?_, ?_⟩
        · refine (reach_det_iff_orbit _ _ _).mpr ⟨t + 2, ?_⟩
          rw [det_orbit_add, hStepDiff]
        · rw [h0.2]; exact fun h => Bool.noConfusion h
      | true =>
        have hStepDiff : t + (t + 1) = 2 * t + 1 := by rw [Nat.two_mul, Nat.add_assoc]
        refine ⟨detOrbit (danceDownstreamStep drain pol) s₀ (2 * t + 1), ?_, ?_⟩
        · refine (reach_det_iff_orbit _ _ _).mpr ⟨t + 1, ?_⟩
          rw [det_orbit_add, hStepDiff]
        · rw [h0.1]; exact fun h => Bool.noConfusion h
    · intro s hReach φ _
      obtain ⟨t, ht⟩ := (reach_det_iff_orbit _ s₀ s).mp hReach
      subst ht
      have h0 := hAltMode t
      cases φ with
      | false =>
        have hStepDiff : t + (t + 1) = 2 * t + 1 := by rw [Nat.two_mul, Nat.add_assoc]
        refine ⟨detOrbit (danceDownstreamStep drain pol) s₀ (2 * t + 1), ?_, ?_, h0.1⟩
        · refine (reach_det_iff_orbit _ _ _).mpr ⟨t + 1, ?_⟩
          rw [det_orbit_add, hStepDiff]
        · have hp := hProj pol (2 * t + 1)
          exact ⟨hp.1 ▸ hA, hp.2.1 ▸ hB⟩
      | true =>
        have hStepDiff : t + (t + 2) = 2 * t + 2 := by rw [Nat.two_mul, Nat.add_assoc]
        refine ⟨detOrbit (danceDownstreamStep drain pol) s₀ (2 * t + 2), ?_, ?_, h0.2⟩
        · refine (reach_det_iff_orbit _ _ _).mpr ⟨t + 2, ?_⟩
          rw [det_orbit_add, hStepDiff]
        · have hp := hProj pol (2 * t + 2)
          exact ⟨hp.1 ▸ hA, hp.2.1 ▸ hB⟩
  have hProt : IncludesDownstreamCare floor drain rA rB rDown .protectDownstream := by
    intro t
    have hEq : (detOrbit (danceDownstreamStep drain .protectDownstream) s₀ t).downstreamRes = rDown := by
      induction t with
      | zero => rfl
      | succ k ih => exact ih
    rw [hEq]; exact hDown
  have hDrainOrb : ∀ t,
      (detOrbit (danceDownstreamStep drain .drainDownstream) s₀ t).downstreamRes = rDown - t * drain := by
    intro t
    induction t with
    | zero => rw [Nat.zero_mul, Nat.sub_zero]; rfl
    | succ k ih =>
      show (detOrbit (danceDownstreamStep drain .drainDownstream) s₀ k).downstreamRes - drain = _
      rw [ih, Becoming.Naturals.sub_sub, Nat.succ_mul]
  have hNotDrain : ¬ IncludesDownstreamCare floor drain rA rB rDown .drainDownstream := by
    intro hCare
    have hGe := hCare rDown
    rw [hDrainOrb rDown] at hGe
    have hle : rDown ≤ rDown * drain := by
      have hm := Nat.mul_le_mul_left rDown hDrainPos
      rw [Nat.mul_one] at hm
      exact hm
    rw [Becoming.sub_eq_zero_of_le hle] at hGe
    exact Nat.not_lt_of_ge hGe hFloorPos
  have hInd : ParamIndep (OwnLivingDanceLaw floor drain rA rB rDown) :=
    fun _ _ pol' _ => hLawAll pol'
  refine ⟨hLawAll, hProt, hNotDrain, hInd, ?_, ?_, ?_, ?_⟩
  · intro hEnt
    exact EvaluativeIndependence.Independent.not_entails hInd hEnt hNotDrain (hLawAll .protectDownstream)
  · intro L W sig hU p h hNe T hQuits l l' hOnly t hAdm hLost
    exact Flow.feedingFrom_parts hU hNe hQuits hOnly hAdm hLost
  · intro l hWith sig hU p
    have hCl := Clearing.within_closure_yet_loses hWith hU p
    exact ⟨hCl.1, hCl.2.1⟩
  · intro sys hItems t
    exact DownstreamConcernAndMediatedReturn.tripartite_leaves_cFull_cSafe_unranked sys hItems t

/-- Trace state for the orthogonal Firewall 1 Epistemic Axis: records whether formation `h` gives
renewal (`hGives`), whether an unprecedented shock has arrived (`shock`), and the counterfactual
recipient reserves under keeping `h` (`egoResIfHKept`) versus destroying `h` (`egoResIfHDestroyed`). -/
structure BoundaryTraceState where
  hGives : Nat
  shock : Bool
  egoResIfHKept : Nat
  egoResIfHDestroyed : Nat

/-- Premise asserting that formation `h` remains permanently causally uncoupled (`hGives = 0` forever)
and that destroying `h` never breaches `floor` (`∀ t, floor ≤ egoResIfHDestroyed`). -/
def PermanentlyUncoupled (floor : Nat) (tr : Nat → BoundaryTraceState) : Prop :=
  ∀ t, (tr t).hGives = 0 ∧ floor ≤ (tr t).egoResIfHDestroyed

/-- Observable channel seen by any finite monitor up to horizon `T`: `(hGives, egoResIfHKept)`. -/
def boundaryObs (s : BoundaryTraceState) : Nat × Nat := (s.hGives, s.egoResIfHKept)

/-- **Theorem 5.2 (`regime4_finite_uncoupling_never_certifies_irrelevance`):**
Orthogonal Firewall 1 Epistemic Axis (joining `PremiseRecognition`):
For EVERY finite horizon `T`, positive `floor`, and initial reserve `r₀ ≥ floor`, there exist two
ecological traces `trIrrel` and `trVital` such that:
1. On EVERY tick `0..T`, `trIrrel t = trVital t`, `hGives = 0`, and `egoResIfHKept = egoResIfHDestroyed = r₀`
   (formation `h` looks completely uncoupled and makes zero observable difference across `0..T`);
2. `trIrrel` satisfies `PermanentlyUncoupled floor` forever (`egoResIfHDestroyed = r₀ ≥ floor`);
3. In `trVital`, an unprecedented shock arrives at `T + 1` where `h` gives `1 > 0`, the stipulated
   kept branch maintains `floor ≤ egoResIfHKept` (in fact `r₀`), while the stipulated counterfactual
   destroyed branch drops to **`egoResIfHDestroyed = 0 < floor`** (refuting `PermanentlyUncoupled floor`);
4. EVERY sound finite monitor `m` for `PermanentlyUncoupled floor` outputs `.u` (`Undecided`) on
   `trVital` throughout `0..T` — no finite observation certifies permanent causal irrelevance!
   (Translating this epistemic undecidability into a precautionary policy is a separate Stratum 2–3 step.)
5. Also exports `PremiseRecognition.passing_finite_monitors_never_entails_eternal_premise` on `drainMax, T`. -/
theorem regime4_finite_uncoupling_never_certifies_irrelevance
    (floor r₀ drainMax T : Nat) (hFloorPos : 0 < floor) (hR : floor ≤ r₀) :
    (∃ trIrrel trVital : Nat → BoundaryTraceState,
      (∀ t, t ≤ T → trIrrel t = trVital t ∧ (trVital t).hGives = 0 ∧
        (trVital t).egoResIfHKept = r₀ ∧ (trVital t).egoResIfHDestroyed = r₀) ∧
      PermanentlyUncoupled floor trIrrel ∧
      (∀ k, (trVital (T + 1 + k)).shock = true ∧ 0 < (trVital (T + 1 + k)).hGives ∧
        floor ≤ (trVital (T + 1 + k)).egoResIfHKept ∧
        (trVital (T + 1 + k)).egoResIfHDestroyed = 0) ∧
      ¬ PermanentlyUncoupled floor trVital ∧
      (∀ m : PremiseRecognition.PremiseMonitor (Nat × Nat),
        PremiseRecognition.MonitorSound (PermanentlyUncoupled floor) boundaryObs m →
        ∀ t, t ≤ T →
          m.refutes (PremiseRecognition.tracePrefix (PremiseRecognition.upStreamOf boundaryObs trVital) t) = false ∧
          PremiseRecognition.monitorVerdict m
            (PremiseRecognition.tracePrefix (PremiseRecognition.upStreamOf boundaryObs trVital) t) =
            Undecided.Value.u)) ∧
    (∃ trGood trBad : Nat → PremiseRecognition.ConePlantState,
      (∀ t, t ≤ T → trGood t = trBad t) ∧
      PremiseRecognition.conePlantPremise drainMax trGood ∧
      (∀ k, ¬ (0 < (trBad (T + 1 + k)).downReserve ∧
        (trBad (T + 1 + k)).downBreach = false ∧
        (trBad (T + 1 + k)).downReserve - (trBad (T + 1 + k + 1)).downReserve ≤ drainMax))) := by
  let trIrrel : Nat → BoundaryTraceState := fun _ => ⟨0, false, r₀, r₀⟩
  let trVital : Nat → BoundaryTraceState := fun t =>
    if t ≤ T then ⟨0, false, r₀, r₀⟩ else ⟨1, true, r₀, 0⟩
  have hAgree : ∀ t, t ≤ T → trIrrel t = trVital t ∧ (trVital t).hGives = 0 ∧
      (trVital t).egoResIfHKept = r₀ ∧ (trVital t).egoResIfHDestroyed = r₀ := by
    intro t ht
    show (⟨0, false, r₀, r₀⟩ : BoundaryTraceState) =
        (if t ≤ T then (⟨0, false, r₀, r₀⟩ : BoundaryTraceState) else ⟨1, true, r₀, 0⟩) ∧
      (if t ≤ T then (⟨0, false, r₀, r₀⟩ : BoundaryTraceState) else ⟨1, true, r₀, 0⟩).hGives = 0 ∧
      (if t ≤ T then (⟨0, false, r₀, r₀⟩ : BoundaryTraceState) else ⟨1, true, r₀, 0⟩).egoResIfHKept = r₀ ∧
      (if t ≤ T then (⟨0, false, r₀, r₀⟩ : BoundaryTraceState) else ⟨1, true, r₀, 0⟩).egoResIfHDestroyed = r₀
    rw [if_pos ht]
    exact ⟨rfl, rfl, rfl, rfl⟩
  have hIrrelPrem : PermanentlyUncoupled floor trIrrel := fun _ => ⟨rfl, hR⟩
  have hVitalPost : ∀ k, (trVital (T + 1 + k)).shock = true ∧ 0 < (trVital (T + 1 + k)).hGives ∧
      floor ≤ (trVital (T + 1 + k)).egoResIfHKept ∧
      (trVital (T + 1 + k)).egoResIfHDestroyed = 0 := by
    intro k
    have hNotLe : ¬ (T + 1 + k ≤ T) := by
      have hGt : T < T + 1 + k := by
        rw [Nat.add_assoc]
        exact Nat.lt_add_of_pos_right (Nat.add_pos_left Nat.zero_lt_one k)
      exact Nat.not_le_of_lt hGt
    show (if T + 1 + k ≤ T then (⟨0, false, r₀, r₀⟩ : BoundaryTraceState) else ⟨1, true, r₀, 0⟩).shock = true ∧
      0 < (if T + 1 + k ≤ T then (⟨0, false, r₀, r₀⟩ : BoundaryTraceState) else ⟨1, true, r₀, 0⟩).hGives ∧
      floor ≤ (if T + 1 + k ≤ T then (⟨0, false, r₀, r₀⟩ : BoundaryTraceState) else ⟨1, true, r₀, 0⟩).egoResIfHKept ∧
      (if T + 1 + k ≤ T then (⟨0, false, r₀, r₀⟩ : BoundaryTraceState) else ⟨1, true, r₀, 0⟩).egoResIfHDestroyed = 0
    rw [if_neg hNotLe]
    exact ⟨rfl, Nat.zero_lt_one, hR, rfl⟩
  have hNotPrem : ¬ PermanentlyUncoupled floor trVital := by
    intro hP
    have hGe := (hP (T + 1 + 0)).2
    rw [(hVitalPost 0).2.2.2] at hGe
    exact Nat.not_lt_of_ge hGe hFloorPos
  have hPrefixEq : ∀ t, t ≤ T →
      PremiseRecognition.tracePrefix (PremiseRecognition.upStreamOf boundaryObs trVital) t =
      PremiseRecognition.tracePrefix (PremiseRecognition.upStreamOf boundaryObs trIrrel) t := by
    intro t ht
    exact PremiseRecognition.tracePrefix_eq_of_agree (fun s hs =>
      congrArg boundaryObs (hAgree s (Nat.le_trans hs ht)).1.symm)
  have hMon : ∀ m : PremiseRecognition.PremiseMonitor (Nat × Nat),
      PremiseRecognition.MonitorSound (PermanentlyUncoupled floor) boundaryObs m →
      ∀ t, t ≤ T →
        m.refutes (PremiseRecognition.tracePrefix (PremiseRecognition.upStreamOf boundaryObs trVital) t) = false ∧
        PremiseRecognition.monitorVerdict m
          (PremiseRecognition.tracePrefix (PremiseRecognition.upStreamOf boundaryObs trVital) t) =
          Undecided.Value.u := by
    intro m hSound t ht
    have hVitNoRefute :
        m.refutes (PremiseRecognition.tracePrefix (PremiseRecognition.upStreamOf boundaryObs trVital) t) = false := by
      rw [hPrefixEq t ht]
      exact hSound trIrrel t hIrrelPrem
    refine ⟨hVitNoRefute, ?_⟩
    unfold PremiseRecognition.monitorVerdict
    rw [hVitNoRefute]
    rfl
  obtain ⟨trG, trB, hEq, hPrem, hFail, _, _⟩ :=
    (PremiseRecognition.passing_finite_monitors_never_entails_eternal_premise (fun _ => 0) drainMax T).1
  exact ⟨⟨trIrrel, trVital, hAgree, hIrrelPrem, hVitalPost, hNotPrem, hMon⟩,
    ⟨trG, trB, hEq, hPrem, hFail⟩⟩

/-- **Theorem 5.3 (`exact_seat_of_shengsheng_boundary_invariance`):**
Directly joins `Becoming.Boundaries.unrestricted_iff_presupposed_along`,
`Becoming.Boundaries.unrestricted_iff_presupposed_of_whole`, and
`Becoming.Boundaries.boundaryInvariant_iff_standpointInvariant`:
1. Along ANY relation `rel`, `Unrestricted sig` holds ↔ BOTH `SubTrue` AND `BoundaryInvariant` hold
   at every standpoint `p`;
2. On a fully connected whole (`∀ p g, WithinClosure rel (center p) g`), `BoundaryInvariant` holds
   automatically and `Unrestricted sig` reduces to `∀ p, SubTrue ...`;
3. **Given BOTH** coverage (`∀ g, ∃ q, WithinClosure rel (center q) g`) AND `SubTrue` at every
   standpoint `p`, `∀ p, BoundaryInvariant ...` is equivalent to `StandpointInvariant sig`. -/
theorem exact_seat_of_shengsheng_boundary_invariance {F Pos : Type}
    (rel : F → F → Prop) (center : Pos → F) {sig : Pos → Nat → F → Prop} :
    (Unrestricted sig ↔
      ∀ p, SubTrue (Boundary rel (center p)) (SignificantWithin sig p) ∧
        BoundaryInvariant (Boundary rel (center p)) (SignificantWithin sig p)) ∧
    ((∀ p g, WithinClosure rel (center p) g) →
      (Unrestricted sig ↔ ∀ p, SubTrue (Boundary rel (center p)) (SignificantWithin sig p))) ∧
    ((∀ g, ∃ q, WithinClosure rel (center q) g) →
      (∀ p, SubTrue (Boundary rel (center p)) (SignificantWithin sig p)) →
      ((∀ p, BoundaryInvariant (Boundary rel (center p)) (SignificantWithin sig p)) ↔
        StandpointInvariant sig)) :=
  ⟨unrestricted_iff_presupposed_along rel center,
   fun hConn => unrestricted_iff_presupposed_of_whole hConn,
   fun hCov hPres => boundaryInvariant_iff_standpointInvariant hCov hPres⟩

/-- **Theorem 5.4 (`interconnected_becoming_complete_picture_master_theorem`):**
Unified L1 zero-axiom master witness collecting all five pillars:
1. Non-self boundary relativity & whole collapse on `Overshoot`;
2. Decoupled Machiavellian firewall vs. coupled interdependence boomeranging (`floor=2, upkeep=1, extract=1, rEgo=3, rPartner=3`);
3. Collapse vs. Static Monoculture Stasis vs. Responsive Diverse `LivingDance` 3-way trichotomy;
4. Re-examination of costless envy, zero-stress sealed paranoia, & conserved-transfer martyrdom vs. non-self mutual care;
5. Pairwise disjointness of the 3-way causal partition (`IsPersistentFeeder`, `IsRetiredFeeder`,
   `IsNeverFeeder`), Regime 3 downstream Firewall 2 (`not_entails`), orthogonal Firewall 1 epistemic
   humility witness with counterfactual recipient collapse, and the general
   `BoundaryInvariant ↔ StandpointInvariant` equivalence (with explicit coverage & `SubTrue` premises). -/
theorem interconnected_becoming_complete_picture_master_theorem :
    -- Pillar 1: On interconnected Overshoot web, the whole is every formation's ONLY boundary
    (∀ f region, Boundary (Overshoot.flow.FedFrom Overshoot.web) f region → ∀ g, region g) ∧
    -- Pillar 2: Decoupled local ToM firewall vs. coupled interdependence collapse & cooperation
    (¬ (∀ d pol, DecoupledToMAndEgoLaw 2 1 1 3 3 d pol →
        JointCareTarget .decoupled 2 1 1 3 3 pol) ∧
     ¬ Viability.Kernel (socialEcoProcess .coupled 2 1 1 .machiavellian)
        (fun s => 2 ≤ s.egoRes) ⟨3, 3, true⟩ ∧
     Viability.Kernel (socialEcoProcess .coupled 2 1 1 .cooperative)
        (fun s => 2 ≤ s.egoRes ∧ 2 ≤ s.partnerRes) ⟨3, 3, true⟩) ∧
    -- Pillar 3: Collapse vs. Stasis vs. Responsive Diverse LivingDance trichotomy
    (¬ LivingDance (danceProcess alternatingEnv 1 .extractiveCollapse)
        (danceViable 2) DanceState.mode allBoolPhases ⟨3, 3, false, 0⟩ ∧
     (Viability.Kernel (danceProcess constantFalseEnv 1 .frozenMonoculture) (danceViable 2) ⟨3, 3, false, 0⟩ ∧
      ¬ LivingDance (danceProcess constantFalseEnv 1 .frozenMonoculture)
        (danceViable 2) DanceState.mode allBoolPhases ⟨3, 3, false, 0⟩ ∧
      ¬ Viability.Kernel (danceProcess constantTrueEnv 1 .frozenMonoculture) (danceViable 2) ⟨3, 3, false, 0⟩) ∧
     LivingDance (danceProcess alternatingEnv 1 .diverseLivingDance)
        (danceViable 2) DanceState.mode allBoolPhases ⟨3, 3, false, 0⟩) ∧
    -- Pillar 4: Re-examination of costless envy, zero-stress sealed paranoia, & conserved martyrdom vs. non-self
    (¬ Viability.Kernel (detProcess (coupledEnvyStep 2 1 1 .costlessSabotage))
        (fun s => 2 ≤ s.resA) ⟨3, 3⟩ ∧
     ¬ LivingDance (detProcess (syncDanceStep 1 false))
        (fun s => 2 ≤ s.res) SyncDanceState.egoPhase allBoolPhases ⟨3, false, false⟩ ∧
     LivingDance (detProcess (syncDanceStep 1 true))
        (fun s => 2 ≤ s.res) SyncDanceState.egoPhase allBoolPhases ⟨3, false, false⟩ ∧
     ¬ Viability.Kernel (detProcess (careBoundaryStep 2 1 1 .unboundedMartyrdom))
        (fun s => 2 ≤ s.resB) ⟨3, 3⟩ ∧
     Viability.Kernel (detProcess (careBoundaryStep 2 1 1 .nonselfMutualCare))
        (fun s => 2 ≤ s.resA ∧ 2 ≤ s.resB) ⟨3, 3⟩) ∧
    -- Pillar 5: 3-way causal disjointness + Regime 3 Firewall 2 + orthogonal Firewall 1 + general BoundaryInvariant ↔ StandpointInvariant
    ((∀ {F C : Type} (L : Flow F C) (W : Web F C) (ego other : F),
        ¬ (IsPersistentFeeder L W ego other ∧ IsRetiredFeeder L W ego other) ∧
        ¬ (IsPersistentFeeder L W ego other ∧ IsNeverFeeder L W ego other) ∧
        ¬ (IsRetiredFeeder L W ego other ∧ IsNeverFeeder L W ego other)) ∧
     ¬ (∀ d pol, OwnLivingDanceLaw 2 1 3 3 3 d pol →
        IncludesDownstreamCare 2 1 3 3 3 pol) ∧
     (∀ T, ∃ trIrrel trVital : Nat → BoundaryTraceState,
        (∀ t, t ≤ T → trIrrel t = trVital t ∧ (trVital t).hGives = 0 ∧
          (trVital t).egoResIfHKept = 3 ∧ (trVital t).egoResIfHDestroyed = 3) ∧
        PermanentlyUncoupled 2 trIrrel ∧
        (∀ k, (trVital (T + 1 + k)).egoResIfHDestroyed = 0) ∧
        ¬ PermanentlyUncoupled 2 trVital) ∧
     (∀ {F Pos : Type} (rel : F → F → Prop) (center : Pos → F) (sig : Pos → Nat → F → Prop),
        (∀ g, ∃ q, WithinClosure rel (center q) g) →
        (∀ p, SubTrue (Boundary rel (center p)) (SignificantWithin sig p)) →
        ((∀ p, BoundaryInvariant (Boundary rel (center p)) (SignificantWithin sig p)) ↔
          StandpointInvariant sig))) := by
  have hDual := local_tom_vs_causal_interdependence_duality 2 1 1 3 3
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hTri := collapse_stasis_dance_three_way_separation 2 1 3 3
    (by decide) (by decide) (by decide) (by decide)
  have hEnvy := reexam_costless_envy_sabotage_backfires_under_interdependence 2 1 1 3 3
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hSync := reexam_paranoia_severs_dance_synchronization 2 1 3
    (by decide) (by decide) (by decide)
  have hCare := reexam_nonself_preserves_dancer_vs_martyrdom_burnout 2 1 1 3 3
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hReg3 := regime3_uncoupled_and_retired_feeder_limit 2 1 3 3 3
    (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨fun f region hB => Boundary.only_whole (Overshoot.closure_whole f) hB,
    ⟨hDual.1, hDual.2.1.1, hDual.2.2.1.1⟩,
    ⟨hTri.1.2, hTri.2.1, hTri.2.2.2⟩,
    ⟨hEnvy.2.2.1, hSync.2.2.1, hSync.2.2.2, hCare.2.1, hCare.2.2.2.2.1⟩,
    ⟨fun L W ego other =>
        let hPart := causal_dependence_three_way_exhaustive_partition L W ego other
        ⟨hPart.2.1, hPart.2.2.1, hPart.2.2.2.1⟩,
     hReg3.2.2.2.2.1,
     ?_,
     fun rel center sig hCov hPres => (exact_seat_of_shengsheng_boundary_invariance rel center).2.2 hCov hPres⟩⟩
  intro T
  obtain ⟨trI, trV, hAg, hP, hPost, hNP, _⟩ :=
    (regime4_finite_uncoupling_never_certifies_irrelevance 2 3 1 T (by decide) (by decide)).1
  exact ⟨trI, trV, hAg, hP, fun k => (hPost k).2.2.2, hNP⟩

end InterconnectedBecoming
