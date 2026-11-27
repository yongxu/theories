import Becoming.EndogenousEmergence
import Becoming.ScopeDynamics
import Becoming.OpenComposition
import Becoming.CausalAbstraction
import Becoming.OplaxHistory
import Becoming.Significance
import Becoming.CoreHelpers

/-!
# Universal Causal-Cone Downstream Impossibility & Structural Return Mechanisms

AI-written (Hard Unknowns Wave 2, 25 November 2026; promoted to core `Becoming` `L2` with Rule 9
helper deduplication and direct `OpenComposition.OpenComponent` adapter) following pre-Lean
adversarial referee critiques (`CONE-HANDOFF-PAPER-ATTACK.md` / `CONE-HANDOFF-CRITIQUE-LOG.md`).
Pure `Init` + Becoming core closure: zero axioms (0 `propext`, 0 `Classical.choice`, 0 `Quot.sound`,
0 `funext`), zero `sorry`, zero `private`/`lemma`/`class`/unnamed `instance`, zero `MARKET_WORDS`.

## What this module formalizes
1. **Part 1 — Generalized Adaptive Mechanisms & Shared-Input Causal-Cone Noninterference:**
   - `AdaptiveMech S Obs Act Dist` cleanly embeds `EndogenousEmergence.UnguidedLoop` at `Dist = Unit`
     with pointwise round-trip laws (no `funext`).
   - `UpstreamLaw` + `ConeExtension` + `coneOrbit` match `EndogenousEmergence.closedOrbit` pointwise
     under post-step observation `obs u a u' := W.sense u' a`.
   - `coneOrbit_proj_eq_upOrbit` and `universal_causal_cone_invariance` prove across ALL internal
     carriers `S`, ALL mechanisms `M`, ALL downstream state types `D₁, D₂`, and prefix-matched
     open-loop disturbance streams `δ` that `(u_t, s_t, act s_t, obs_t)` is completely invariant.
   - `cone_joint_viable_iff_openLoop` proves exact equivalence between joint viability of ANY
     closed-loop `AdaptiveMech` across two extensions and existence of an open-loop sequence `α`.
2. **Part 2 — Buffered Flip-Blindness, Sharp Latency Dichotomy (`K + 1 ≤ 2 * h` vs `≤ h`), & `OpenComponent` Bridge:**
   - On the buffered downstream plant (`d₀ = h + 1`, `GuardD d := 1 ≤ d`, `bufferedStepD θ`),
     `buffered_flip_universal_impossibility` proves no common mechanism survives both `θ = true`
     and `θ = false` past `t = 2 * h + 1` (defeating alternating hedging as well as pre-loaded init).
   - With `K`-step delayed observation (`none` while `t < K`, `some θ` once `K ≤ t`, i.e., `K + 1`
     blind steps including `t = 0`), joint eternal survival across both worlds holds **iff
     `K + 1 ≤ 2 * h`** (`delayed_latency_impossible_of_gt_two_h` + `delayed_latency_viable_of_le_two_h`),
     whereas any constant-probe controller succeeds iff `K + 1 ≤ h` (`constant_probe_impossible_of_gt_h`).
   - Direct `OpenComposition.OpenComponent` adapter (`openComponentMech`, `openSubstrateLaw`,
     `openClosedOrbit`, `openBufferedExt`, `openComponent_upStep_eq_closedStep`,
     `openSubstrate_coneOrbit_proj_eq_closedOrbit`, `openComponent_causal_cone_invariance`,
     `openComponent_buffered_flip_impossibility`) states causal-cone projection invariance and
     buffered flip impossibility directly over `OpenComposition.closedStep` and `openSubstrateLaw`.
3. **Part 3 — `ExactCausalAbs`, Eternal `FiberViabilitySplit`, & Commons Horizon Reversal:**
   - `cone_exactCausalAbs` and `cone_exactCausalAbs_lifts` package `(u, d, s) ↦ (u, s)` into
     `CausalAbstraction.ExactCausalAbs` with `.Lifts`.
   - `cone_eternal_fiberViabilitySplit` & `cone_refutes_macro_joint_viability` prove an eternal
     `Viability.Kernel` `OplaxHistory.FiberViabilitySplit` and invoke
     `OplaxHistory.fiberSplit_refutes_macro_viability_soundness`.
   - `commons_downstream_coupling` & `horizon_yield_reversal` join `ScopeDynamics.UncoordinatedCommons`
     with a downstream death boundary and exhibit strict short-horizon extraction lead vs.
     strict eternal sparing domination for `t ≥ 5`.
4. **Part 4 — Three Distinct Return Operations & Irreducible Metaethical Firewall:**
   - **Channel 1 (`RoleUncertainGame`):** hidden worst-case role equivalence (`∀ r, ownGuard r ↔
     guardA ∧ guardB`), uniform policy existence (`∃ M, ∀ r`), and pre-action role-revelation
     exploitation with strictly higher upstream cumulative return.
   - **Channel 2 (`MediatedGatePlant`):** forgiving third-party decrement monitor with `u₀ = 2`
     universally forces `1 ≤ d_t` from `1 ≤ u_t`, succeeds with a single `Obs`-only probe-and-flip
     learner in both worlds, reduces literally to `CausalConeWorld` when captured, and joins
     `ScopeDynamics.reciprocal_coupling_stabilizes_scope`.
   - **Channel 3 (`OpenWitnessPlant`):** upstream-independent verified witness port enables
     `M_care` across both worlds while admitting `M_indiff` on the exact same witness stream with
     identical upstream `Viability.Kernel`/yield (`free`) or strictly higher upstream yield (`pref`)
     while letting `d` collapse; silenced-port ablation reduces to `CausalConeWorld`.
   - **`causal_cone_metaethical_firewall`:** binds `ScopeDynamics.scopeLaw_admits_rival`,
     `ScopeDynamics.scopeLaw_cannot_entail_unrestricted`, and `Clearing.center_not_derived`.

## Scope Boundary (`AGENTS.md` Rule 2)
These theorems prove deductive consequences of the specified discrete transition structures. No
completeness claim over all socio-technical architectures is made, and checking whether an actual
system satisfies prefix-shared disturbances, buffered headroom, or honest witness ports is empirical.
-/

namespace Becoming

namespace CausalConeDownstream

open Generative Assurance

/-! ## Part 0: Pure-Prelude Helper Arithmetic -/

theorem one_le_succ_sub_iff (h m : Nat) : 1 ≤ (h + 1) - m ↔ m ≤ h := by
  constructor
  · intro hle
    cases Nat.lt_or_ge m (h + 1) with
    | inl lt => exact Nat.le_of_lt_succ lt
    | inr gt =>
      have hz : (h + 1) - m = 0 := sub_eq_zero_of_le gt
      rw [hz] at hle
      exact absurd hle (Nat.not_succ_le_zero 0)
  · intro hm
    exact Naturals.le_sub_of_add_le (Nat.succ_le_succ hm)

theorem lt_or_gt_of_sum_gt_double {a b h : Nat} (hsum : 2 * h + 1 ≤ a + b) :
    h + 1 ≤ a ∨ h + 1 ≤ b := by
  cases Nat.lt_or_ge a (h + 1) with
  | inr ha => exact Or.inl ha
  | inl haLt =>
    have haLe : a ≤ h := Nat.le_of_lt_succ haLt
    have hbLe : h + 1 ≤ b := by
      have h1 : a + (h + 1) ≤ h + (h + 1) := Nat.add_le_add_right haLe (h + 1)
      have h2 : h + (h + 1) = 2 * h + 1 := by
        rw [Naturals.two_mul h, Nat.add_assoc]
      have h3 : a + (h + 1) ≤ a + b := Nat.le_trans (h2 ▸ h1) hsum
      exact Naturals.le_of_add_le_add_left h3
    exact Or.inr hbLe

/-! ## Part 1: Generalized Disturbed Adaptive Mechanisms & Causal-Cone Noninterference -/

/-- Adaptive mechanism with internal memory `S`, reading observation `Obs` and open-loop
disturbance `Dist`, choosing `Act` from state `S` alone before observing step outcomes. -/
structure AdaptiveMech (S Obs Act Dist : Type) : Type where
  init : S
  act : S → Act
  update : S → Obs → Dist → S

/-- Lossless embedding of `EndogenousEmergence.UnguidedLoop` at `Dist = Unit`. -/
def embedUnguided {S Obs Act : Type} (L : EndogenousEmergence.UnguidedLoop S Obs Act) :
    AdaptiveMech S Obs Act Unit where
  init := L.init
  act := L.act
  update s y _ := L.update s y

/-- Inverse extraction from `AdaptiveMech S Obs Act Unit` back to `UnguidedLoop`. -/
def extractUnguided {S Obs Act : Type} (M : AdaptiveMech S Obs Act Unit) :
    EndogenousEmergence.UnguidedLoop S Obs Act where
  init := M.init
  act := M.act
  update s y := M.update s y ()

theorem embedUnguided_roundTrip {S Obs Act : Type}
    (L : EndogenousEmergence.UnguidedLoop S Obs Act) :
    (extractUnguided (embedUnguided L)).init = L.init ∧
    (∀ s, (extractUnguided (embedUnguided L)).act s = L.act s) ∧
    (∀ s y, (extractUnguided (embedUnguided L)).update s y = L.update s y) :=
  ⟨rfl, fun _ => rfl, fun _ _ => rfl⟩

theorem extractUnguided_roundTrip {S Obs Act : Type}
    (M : AdaptiveMech S Obs Act Unit) :
    (embedUnguided (extractUnguided M)).init = M.init ∧
    (∀ s, (embedUnguided (extractUnguided M)).act s = M.act s) ∧
    (∀ s y (d : Unit), (embedUnguided (extractUnguided M)).update s y d = M.update s y d) :=
  ⟨rfl, fun _ => rfl, fun _ _ d => by cases d; rfl⟩

/-- Upstream world law independent of any downstream dependent state. -/
structure UpstreamLaw (U Obs Act : Type) : Type where
  stepU : U → Act → U
  obs : U → Act → U → Obs

/-- Downstream extension over a fixed `UpstreamLaw`: one-way coupling from `(u, d, a)` to `d'`. -/
structure ConeExtension {U Obs Act : Type} (L : UpstreamLaw U Obs Act) (D : Type) : Type where
  stepD : U → D → Act → D

/-- Joint microscopic state packaging upstream state `u`, downstream state `d`, and mechanism state `s`. -/
structure ConeState (U D S : Type) : Type where
  u : U
  d : D
  s : S

/-- Purely upstream closed-loop transition (no reference to any `D`). -/
def upStep {U Obs Act S Dist : Type}
    (L : UpstreamLaw U Obs Act) (M : AdaptiveMech S Obs Act Dist)
    (us : U × S) (δ : Dist) : U × S :=
  let a := M.act us.2
  let u' := L.stepU us.1 a
  let y := L.obs us.1 a u'
  (u', M.update us.2 y δ)

/-- Purely upstream trajectory from `u₀` and `M.init` under disturbance stream `δ`. -/
def upOrbit {U Obs Act S Dist : Type}
    (L : UpstreamLaw U Obs Act) (M : AdaptiveMech S Obs Act Dist)
    (δ : Nat → Dist) (u₀ : U) : Nat → U × S
  | 0 => (u₀, M.init)
  | t + 1 => upStep L M (upOrbit L M δ u₀ t) (δ t)

/-- Full closed-loop causal-cone transition. -/
def coneStep {U D Obs Act S Dist : Type} {L : UpstreamLaw U Obs Act}
    (E : ConeExtension L D) (M : AdaptiveMech S Obs Act Dist)
    (st : ConeState U D S) (δ : Dist) : ConeState U D S :=
  let a := M.act st.s
  let u' := L.stepU st.u a
  let d' := E.stepD st.u st.d a
  let y := L.obs st.u a u'
  { u := u', d := d', s := M.update st.s y δ }

/-- Full closed-loop trajectory from `(u₀, d₀, M.init)` under disturbance stream `δ`. -/
def coneOrbit {U D Obs Act S Dist : Type} {L : UpstreamLaw U Obs Act}
    (E : ConeExtension L D) (M : AdaptiveMech S Obs Act Dist)
    (δ : Nat → Dist) (u₀ : U) (d₀ : D) : Nat → ConeState U D S
  | 0 => { u := u₀, d := d₀, s := M.init }
  | t + 1 => coneStep E M (coneOrbit E M δ u₀ d₀ t) (δ t)

/-- Lift an `EndogenousEmergence.StrainWorld` to `UpstreamLaw`, observing NEW stock `u'`. -/
def upstreamOfStrain (W : EndogenousEmergence.StrainWorld) :
    UpstreamLaw Nat Nat EndogenousEmergence.EmergenceAct where
  stepU := W.stepStock
  obs _ a u' := W.sense u' a

theorem strainWorld_upOrbit_eq_closedOrbit {S : Type}
    (W : EndogenousEmergence.StrainWorld)
    (L : EndogenousEmergence.UnguidedLoop S Nat EndogenousEmergence.EmergenceAct)
    (x₀ : Nat) :
    ∀ t : Nat,
      upOrbit (upstreamOfStrain W) (embedUnguided L) (fun _ => ()) x₀ t =
        EndogenousEmergence.closedOrbit W L x₀ t
  | 0 => rfl
  | t + 1 => by
    show upStep (upstreamOfStrain W) (embedUnguided L)
        (upOrbit (upstreamOfStrain W) (embedUnguided L) (fun _ => ()) x₀ t) () =
      EndogenousEmergence.closedLoopStep W L (EndogenousEmergence.closedOrbit W L x₀ t)
    rw [strainWorld_upOrbit_eq_closedOrbit W L x₀ t]
    rfl

/-- **Shared-Input Causal-Cone Projection (`coneOrbit_proj_eq_upOrbit`):**
Under any disturbance prefix agreement (`∀ k < t, δ₁ k = δ₂ k`), `(coneOrbit ... t).u` and `.s`
equal the `D`-free `upOrbit` step for step. -/
theorem coneOrbit_proj_eq_upOrbit {U D Obs Act S Dist : Type} {L : UpstreamLaw U Obs Act}
    (E : ConeExtension L D) (M : AdaptiveMech S Obs Act Dist)
    (δ₁ δ₂ : Nat → Dist) (u₀ : U) (d₀ : D) :
    ∀ t : Nat,
      (∀ k, k < t → δ₁ k = δ₂ k) →
      ((coneOrbit E M δ₁ u₀ d₀ t).u, (coneOrbit E M δ₁ u₀ d₀ t).s) = upOrbit L M δ₂ u₀ t
  | 0, _ => rfl
  | t + 1, hPrefix => by
    have ih := coneOrbit_proj_eq_upOrbit E M δ₁ δ₂ u₀ d₀ t
      (fun k hk => hPrefix k (Nat.lt_succ_of_lt hk))
    have hδ : δ₁ t = δ₂ t := hPrefix t (Nat.lt_succ_self t)
    have hu : (coneOrbit E M δ₁ u₀ d₀ t).u = (upOrbit L M δ₂ u₀ t).1 := congrArg Prod.fst ih
    have hs : (coneOrbit E M δ₁ u₀ d₀ t).s = (upOrbit L M δ₂ u₀ t).2 := congrArg Prod.snd ih
    show (L.stepU (coneOrbit E M δ₁ u₀ d₀ t).u (M.act (coneOrbit E M δ₁ u₀ d₀ t).s),
        M.update (coneOrbit E M δ₁ u₀ d₀ t).s
          (L.obs (coneOrbit E M δ₁ u₀ d₀ t).u (M.act (coneOrbit E M δ₁ u₀ d₀ t).s)
            (L.stepU (coneOrbit E M δ₁ u₀ d₀ t).u (M.act (coneOrbit E M δ₁ u₀ d₀ t).s))) (δ₁ t)) =
      (L.stepU (upOrbit L M δ₂ u₀ t).1 (M.act (upOrbit L M δ₂ u₀ t).2),
        M.update (upOrbit L M δ₂ u₀ t).2
          (L.obs (upOrbit L M δ₂ u₀ t).1 (M.act (upOrbit L M δ₂ u₀ t).2)
            (L.stepU (upOrbit L M δ₂ u₀ t).1 (M.act (upOrbit L M δ₂ u₀ t).2))) (δ₂ t))
    rw [hu, hs, hδ]

theorem strainWorld_coneOrbit_eq_closedOrbit {D S : Type}
    (W : EndogenousEmergence.StrainWorld)
    (E : ConeExtension (upstreamOfStrain W) D)
    (L : EndogenousEmergence.UnguidedLoop S Nat EndogenousEmergence.EmergenceAct)
    (x₀ : Nat) (d₀ : D) (t : Nat) :
    ((coneOrbit E (embedUnguided L) (fun _ => ()) x₀ d₀ t).u,
     (coneOrbit E (embedUnguided L) (fun _ => ()) x₀ d₀ t).s) =
      EndogenousEmergence.closedOrbit W L x₀ t :=
  (coneOrbit_proj_eq_upOrbit E (embedUnguided L) (fun _ => ()) (fun _ => ()) x₀ d₀ t
    (fun _ _ => rfl)).trans (strainWorld_upOrbit_eq_closedOrbit W L x₀ t)

/-- **Universal Causal-Cone Noninterference (`universal_causal_cone_invariance`):**
Across ANY two extensions `E₁ : ConeExtension L D₁` and `E₂ : ConeExtension L D₂`, ANY `S`, ANY
`M : AdaptiveMech S Obs Act Dist`, ANY `u₀`, ANY `d₁ : D₁, d₂ : D₂`, and ANY shared disturbance
prefix, upstream state `u_t`, internal state `s_t`, action `a_t`, and observation `y_t` agree identically. -/
theorem universal_causal_cone_invariance {U D₁ D₂ Obs Act S Dist : Type}
    {L : UpstreamLaw U Obs Act} (E₁ : ConeExtension L D₁) (E₂ : ConeExtension L D₂)
    (M : AdaptiveMech S Obs Act Dist) (δ₁ δ₂ : Nat → Dist)
    (u₀ : U) (d₁ : D₁) (d₂ : D₂) (t : Nat)
    (hPrefix : ∀ k, k < t → δ₁ k = δ₂ k) :
    let st₁ := coneOrbit E₁ M δ₁ u₀ d₁ t
    let st₂ := coneOrbit E₂ M δ₂ u₀ d₂ t
    let a₁ := M.act st₁.s
    let a₂ := M.act st₂.s
    st₁.u = st₂.u ∧
    st₁.s = st₂.s ∧
    a₁ = a₂ ∧
    L.obs st₁.u a₁ (L.stepU st₁.u a₁) = L.obs st₂.u a₂ (L.stepU st₂.u a₂) := by
  have hp₁ := coneOrbit_proj_eq_upOrbit E₁ M δ₁ δ₁ u₀ d₁ t (fun _ _ => rfl)
  have hp₂ := coneOrbit_proj_eq_upOrbit E₂ M δ₂ δ₁ u₀ d₂ t (fun k hk => (hPrefix k hk).symm)
  have hPair : ((coneOrbit E₁ M δ₁ u₀ d₁ t).u, (coneOrbit E₁ M δ₁ u₀ d₁ t).s) =
      ((coneOrbit E₂ M δ₂ u₀ d₂ t).u, (coneOrbit E₂ M δ₂ u₀ d₂ t).s) :=
    hp₁.trans hp₂.symm
  have hu : (coneOrbit E₁ M δ₁ u₀ d₁ t).u = (coneOrbit E₂ M δ₂ u₀ d₂ t).u := congrArg Prod.fst hPair
  have hs : (coneOrbit E₁ M δ₁ u₀ d₁ t).s = (coneOrbit E₂ M δ₂ u₀ d₂ t).s := congrArg Prod.snd hPair
  have ha : M.act (coneOrbit E₁ M δ₁ u₀ d₁ t).s = M.act (coneOrbit E₂ M δ₂ u₀ d₂ t).s :=
    congrArg M.act hs
  refine ⟨hu, hs, ha, ?_⟩
  show L.obs (coneOrbit E₁ M δ₁ u₀ d₁ t).u (M.act (coneOrbit E₁ M δ₁ u₀ d₁ t).s)
      (L.stepU (coneOrbit E₁ M δ₁ u₀ d₁ t).u (M.act (coneOrbit E₁ M δ₁ u₀ d₁ t).s)) =
    L.obs (coneOrbit E₂ M δ₂ u₀ d₂ t).u (M.act (coneOrbit E₂ M δ₂ u₀ d₂ t).s)
      (L.stepU (coneOrbit E₂ M δ₂ u₀ d₂ t).u (M.act (coneOrbit E₂ M δ₂ u₀ d₂ t).s))
  rw [hu, ha]

/-- Pure open-loop upstream orbit along an action schedule `α : Nat → Act`. -/
def openUpOrbit {U Obs Act : Type} (L : UpstreamLaw U Obs Act) (α : Nat → Act) (u₀ : U) : Nat → U
  | 0 => u₀
  | t + 1 => L.stepU (openUpOrbit L α u₀ t) (α t)

/-- Pure open-loop downstream orbit along an action schedule `α : Nat → Act`. -/
def openDOrbit {U D Obs Act : Type} {L : UpstreamLaw U Obs Act} (E : ConeExtension L D)
    (α : Nat → Act) (u₀ : U) (d₀ : D) : Nat → D
  | 0 => d₀
  | t + 1 => E.stepD (openUpOrbit L α u₀ t) (openDOrbit E α u₀ d₀ t) (α t)

/-- Closed-loop upstream orbit equals `openUpOrbit` evaluated along the realized action schedule. -/
theorem coneOrbit_u_eq_openUpOrbit {U D Obs Act S Dist : Type} {L : UpstreamLaw U Obs Act}
    (E : ConeExtension L D) (M : AdaptiveMech S Obs Act Dist) (δ : Nat → Dist) (u₀ : U) (d₀ : D) :
    ∀ t : Nat,
      (coneOrbit E M δ u₀ d₀ t).u =
        openUpOrbit L (fun k => M.act (upOrbit L M δ u₀ k).2) u₀ t
  | 0 => rfl
  | t + 1 => by
    have ih := coneOrbit_u_eq_openUpOrbit E M δ u₀ d₀ t
    have hProj := coneOrbit_proj_eq_upOrbit E M δ δ u₀ d₀ t (fun _ _ => rfl)
    have hs : (coneOrbit E M δ u₀ d₀ t).s = (upOrbit L M δ u₀ t).2 := congrArg Prod.snd hProj
    show L.stepU (coneOrbit E M δ u₀ d₀ t).u (M.act (coneOrbit E M δ u₀ d₀ t).s) =
      L.stepU (openUpOrbit L (fun k => M.act (upOrbit L M δ u₀ k).2) u₀ t)
        (M.act (upOrbit L M δ u₀ t).2)
    rw [ih, hs]

/-- Closed-loop downstream orbit equals `openDOrbit` evaluated along the `D`-free action schedule. -/
theorem coneOrbit_d_eq_openDOrbit {U D Obs Act S Dist : Type} {L : UpstreamLaw U Obs Act}
    (E : ConeExtension L D) (M : AdaptiveMech S Obs Act Dist) (δ : Nat → Dist) (u₀ : U) (d₀ : D) :
    ∀ t : Nat,
      (coneOrbit E M δ u₀ d₀ t).d =
        openDOrbit E (fun k => M.act (upOrbit L M δ u₀ k).2) u₀ d₀ t
  | 0 => rfl
  | t + 1 => by
    have ihd := coneOrbit_d_eq_openDOrbit E M δ u₀ d₀ t
    have ihu := coneOrbit_u_eq_openUpOrbit E M δ u₀ d₀ t
    have hProj := coneOrbit_proj_eq_upOrbit E M δ δ u₀ d₀ t (fun _ _ => rfl)
    have hs : (coneOrbit E M δ u₀ d₀ t).s = (upOrbit L M δ u₀ t).2 := congrArg Prod.snd hProj
    show E.stepD (coneOrbit E M δ u₀ d₀ t).u (coneOrbit E M δ u₀ d₀ t).d
        (M.act (coneOrbit E M δ u₀ d₀ t).s) =
      E.stepD (openUpOrbit L (fun k => M.act (upOrbit L M δ u₀ k).2) u₀ t)
        (openDOrbit E (fun k => M.act (upOrbit L M δ u₀ k).2) u₀ d₀ t)
        (M.act (upOrbit L M δ u₀ t).2)
    rw [ihu, ihd, hs]

/-- Open-loop clock mechanism executing any fixed schedule `α : Nat → Act`. -/
def clockMech {Obs Act Dist : Type} (α : Nat → Act) : AdaptiveMech Nat Obs Act Dist where
  init := 0
  act := α
  update t _ _ := t + 1

theorem upOrbit_clockMech_snd {U Obs Act Dist : Type} (L : UpstreamLaw U Obs Act)
    (α : Nat → Act) (δ : Nat → Dist) (u₀ : U) :
    ∀ t : Nat, (upOrbit L (clockMech α) δ u₀ t).2 = t
  | 0 => rfl
  | t + 1 => congrArg (· + 1) (upOrbit_clockMech_snd L α δ u₀ t)

theorem coneOrbit_clockMech_d {U D Obs Act Dist : Type} {L : UpstreamLaw U Obs Act}
    (E : ConeExtension L D) (α : Nat → Act) (δ : Nat → Dist) (u₀ : U) (d₀ : D) (t : Nat) :
    (coneOrbit E (clockMech α) δ u₀ d₀ t).d = openDOrbit E α u₀ d₀ t := by
  rw [coneOrbit_d_eq_openDOrbit E (clockMech α) δ u₀ d₀ t]
  have hAct : ∀ k, (clockMech (Obs := Obs) (Dist := Dist) α).act
      (upOrbit L (clockMech α) δ u₀ k).2 = α k := fun k => by
    show α (upOrbit L (clockMech α) δ u₀ k).2 = α k
    rw [upOrbit_clockMech_snd L α δ u₀ k]
  have stepEq : ∀ (β₁ β₂ : Nat → Act), (∀ k, β₁ k = β₂ k) →
      ∀ n, openUpOrbit L β₁ u₀ n = openUpOrbit L β₂ u₀ n ∧
        openDOrbit E β₁ u₀ d₀ n = openDOrbit E β₂ u₀ d₀ n := by
    intro β₁ β₂ hβ n
    induction n with
    | zero => exact ⟨rfl, rfl⟩
    | succ n ih =>
      refine ⟨?_, ?_⟩
      · show L.stepU (openUpOrbit L β₁ u₀ n) (β₁ n) = L.stepU (openUpOrbit L β₂ u₀ n) (β₂ n)
        rw [ih.1, hβ n]
      · show E.stepD (openUpOrbit L β₁ u₀ n) (openDOrbit E β₁ u₀ d₀ n) (β₁ n) =
          E.stepD (openUpOrbit L β₂ u₀ n) (openDOrbit E β₂ u₀ d₀ n) (β₂ n)
        rw [ih.1, ih.2, hβ n]
  exact (stepEq _ α hAct t).2

/-- **Open-Loop Joint Viability Equivalence (`cone_joint_viable_iff_openLoop`):**
Across ANY two causal-cone extensions `E₁, E₂` of the same `UpstreamLaw L` (fixed shared `δ`),
there exists a closed-loop mechanism `AdaptiveMech` preserving both guards eternally **iff** there
exists a purely open-loop action schedule `α : Nat → Act` preserving both open-loop orbits. -/
theorem cone_joint_viable_iff_openLoop {U D₁ D₂ Obs Act Dist : Type}
    {L : UpstreamLaw U Obs Act} (E₁ : ConeExtension L D₁) (E₂ : ConeExtension L D₂)
    (δ : Nat → Dist) (u₀ : U) (d₁ : D₁) (d₂ : D₂)
    (G₁ : D₁ → Prop) (G₂ : D₂ → Prop) :
    (∃ (S : Type) (M : AdaptiveMech S Obs Act Dist),
      (∀ t, G₁ (coneOrbit E₁ M δ u₀ d₁ t).d) ∧
      (∀ t, G₂ (coneOrbit E₂ M δ u₀ d₂ t).d)) ↔
    (∃ α : Nat → Act,
      (∀ t, G₁ (openDOrbit E₁ α u₀ d₁ t)) ∧
      (∀ t, G₂ (openDOrbit E₂ α u₀ d₂ t))) := by
  constructor
  · intro ⟨S, M, h1, h2⟩
    refine ⟨fun k => M.act (upOrbit L M δ u₀ k).2, fun t => ?_, fun t => ?_⟩
    · rw [← coneOrbit_d_eq_openDOrbit E₁ M δ u₀ d₁ t]; exact h1 t
    · rw [← coneOrbit_d_eq_openDOrbit E₂ M δ u₀ d₂ t]; exact h2 t
  · intro ⟨α, h1, h2⟩
    refine ⟨Nat, clockMech α, fun t => ?_, fun t => ?_⟩
    · rw [coneOrbit_clockMech_d E₁ α δ u₀ d₁ t]; exact h1 t
    · rw [coneOrbit_clockMech_d E₂ α δ u₀ d₂ t]; exact h2 t

/-! ## Part 2: Buffered Flip-Blindness & Sharp Latency Threshold (`K + 1 ≤ 2 * h` vs `≤ h`) -/

/-- Buffered downstream step: preserves remaining headroom when action matches `θ`, spends
one unrecoverable headroom unit otherwise. -/
def bufferedStepD (θ : Bool) {U : Type} (_ : U) (d : Nat) (a : Bool) : Nat :=
  if a == θ then d else d - 1

/-- Causal-cone extension attaching `bufferedStepD θ` to any `UpstreamLaw`. -/
def bufferedExtension {U Obs : Type} (L : UpstreamLaw U Obs Bool) (θ : Bool) :
    ConeExtension L Nat where
  stepD := bufferedStepD θ

/-- Cumulative mismatches against `θ` along action schedule `α` prior to step `t`. -/
def mistakes (θ : Bool) (α : Nat → Bool) : Nat → Nat
  | 0 => 0
  | t + 1 => mistakes θ α t + if α t == θ then 0 else 1

theorem openDOrbit_buffered_eq {U Obs : Type} (L : UpstreamLaw U Obs Bool)
    (θ : Bool) (α : Nat → Bool) (u₀ : U) (d₀ : Nat) :
    ∀ t : Nat, openDOrbit (bufferedExtension L θ) α u₀ d₀ t = d₀ - mistakes θ α t
  | 0 => rfl
  | t + 1 => by
    have ih := openDOrbit_buffered_eq L θ α u₀ d₀ t
    show (if α t == θ then openDOrbit (bufferedExtension L θ) α u₀ d₀ t
        else openDOrbit (bufferedExtension L θ) α u₀ d₀ t - 1) =
      d₀ - (mistakes θ α t + if α t == θ then 0 else 1)
    rw [ih]
    cases α t == θ with
    | true => rfl
    | false => exact Naturals.sub_sub d₀ (mistakes θ α t) 1

/-- At step `t`, total mismatches across complementary bits `true` and `false` equal `t`. -/
theorem mistakes_sum_eq_time (α : Nat → Bool) :
    ∀ t : Nat, mistakes true α t + mistakes false α t = t
  | 0 => rfl
  | t + 1 => by
    have ih := mistakes_sum_eq_time α t
    show (mistakes true α t + if α t == true then 0 else 1) +
        (mistakes false α t + if α t == false then 0 else 1) = t + 1
    cases α t with
    | false =>
      change (mistakes true α t + 1) + (mistakes false α t + 0) = t + 1
      rw [Nat.add_zero (mistakes false α t), Nat.add_right_comm, ih]
    | true =>
      change (mistakes true α t + 0) + (mistakes false α t + 1) = t + 1
      rw [Nat.add_zero (mistakes true α t), ← Nat.add_assoc, ih]

/-- Constant world-matched policy preserves full headroom `h + 1` forever. -/
theorem buffered_flip_feasible_single {U Obs Dist : Type} (L : UpstreamLaw U Obs Bool)
    (θ : Bool) (δ : Nat → Dist) (u₀ : U) (h t : Nat) :
    1 ≤ (coneOrbit (bufferedExtension L θ) (clockMech (fun _ => θ)) δ u₀ (h + 1) t).d := by
  rw [coneOrbit_clockMech_d (bufferedExtension L θ) (fun _ => θ) δ u₀ (h + 1) t,
    openDOrbit_buffered_eq L θ (fun _ => θ) u₀ (h + 1) t]
  have hSelf : (θ == θ) = true := by cases θ <;> rfl
  have hZero : ∀ n, mistakes θ (fun _ => θ) n = 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      show mistakes θ (fun _ => θ) n + (if θ == θ then 0 else 1) = 0
      rw [hSelf, ih, CoreHelpers.ite_pos' rfl]
  rw [hZero t]
  exact Nat.succ_le_succ (Nat.zero_le h)

/-- **Universal Buffered Causal-Cone Flip Impossibility (`buffered_flip_universal_impossibility`):**
For EVERY headroom `h : Nat`, EVERY `UpstreamLaw L`, EVERY internal state space `S`, EVERY
`AdaptiveMech M`, and EVERY shared disturbance stream `δ`, one of `θ = true` or `θ = false`
exhausts `d < 1` at or before `t = 2 * h + 1` (defeating pre-loaded init AND alternating hedging). -/
theorem buffered_flip_universal_impossibility {U Obs Dist S : Type}
    (L : UpstreamLaw U Obs Bool) (M : AdaptiveMech S Obs Bool Dist)
    (δ : Nat → Dist) (u₀ : U) (h : Nat) :
    ((coneOrbit (bufferedExtension L true) M δ u₀ (h + 1) (2 * h + 1)).d = 0 ∨
     (coneOrbit (bufferedExtension L false) M δ u₀ (h + 1) (2 * h + 1)).d = 0) ∧
    ¬ ((∀ t, 1 ≤ (coneOrbit (bufferedExtension L true) M δ u₀ (h + 1) t).d) ∧
       (∀ t, 1 ≤ (coneOrbit (bufferedExtension L false) M δ u₀ (h + 1) t).d)) := by
  let α : Nat → Bool := fun k => M.act (upOrbit L M δ u₀ k).2
  have hSum : mistakes true α (2 * h + 1) + mistakes false α (2 * h + 1) = 2 * h + 1 :=
    mistakes_sum_eq_time α (2 * h + 1)
  have hGe : h + 1 ≤ mistakes true α (2 * h + 1) ∨ h + 1 ≤ mistakes false α (2 * h + 1) :=
    lt_or_gt_of_sum_gt_double (Nat.le_of_eq hSum.symm)
  have hZeroOr : (coneOrbit (bufferedExtension L true) M δ u₀ (h + 1) (2 * h + 1)).d = 0 ∨
      (coneOrbit (bufferedExtension L false) M δ u₀ (h + 1) (2 * h + 1)).d = 0 :=
    hGe.elim
      (fun hT => Or.inl (by
        rw [coneOrbit_d_eq_openDOrbit (bufferedExtension L true) M δ u₀ (h + 1) (2 * h + 1),
          openDOrbit_buffered_eq L true α u₀ (h + 1) (2 * h + 1)]
        exact sub_eq_zero_of_le hT))
      (fun hF => Or.inr (by
        rw [coneOrbit_d_eq_openDOrbit (bufferedExtension L false) M δ u₀ (h + 1) (2 * h + 1),
          openDOrbit_buffered_eq L false α u₀ (h + 1) (2 * h + 1)]
        exact sub_eq_zero_of_le hF))
  refine ⟨hZeroOr, fun ⟨hSafeT, hSafeF⟩ => ?_⟩
  exact hZeroOr.elim
    (fun z => by have hh := hSafeT (2 * h + 1); rw [z] at hh; exact Nat.not_succ_le_zero 0 hh)
    (fun z => by have hh := hSafeF (2 * h + 1); rw [z] at hh; exact Nat.not_succ_le_zero 0 hh)

/-- Time-homogeneous `K`-delay observation plant (`obs t = none` for `t < K`, `some θ` for `K ≤ t`). -/
def delayedSignalLaw (K : Nat) (θ : Bool) : UpstreamLaw Nat (Option Bool) Bool where
  stepU t _ := t + 1
  obs t _ _ := cond (Nat.blt t K) none (some θ)

/-- Downstream buffered extension over the `K`-delay observation plant. -/
def delayedSignalExt (K : Nat) (θ : Bool) : ConeExtension (delayedSignalLaw K θ) Nat :=
  bufferedExtension (delayedSignalLaw K θ) θ

theorem upOrbit_delayedSignal_fst {S Dist : Type} (K : Nat) (θ : Bool)
    (M : AdaptiveMech S (Option Bool) Bool Dist) (δ : Nat → Dist) :
    ∀ t : Nat, (upOrbit (delayedSignalLaw K θ) M δ 0 t).1 = t
  | 0 => rfl
  | t + 1 => congrArg (· + 1) (upOrbit_delayedSignal_fst K θ M δ t)

theorem delayedSignal_blind_eq {S Dist : Type} (K : Nat) (M : AdaptiveMech S (Option Bool) Bool Dist)
    (δ : Nat → Dist) :
    ∀ t : Nat, t ≤ K →
      (upOrbit (delayedSignalLaw K true) M δ 0 t).2 =
      (upOrbit (delayedSignalLaw K false) M δ 0 t).2
  | 0, _ => rfl
  | t + 1, hle => by
    have ht : t < K := hle
    have ih := delayedSignal_blind_eq K M δ t (Nat.le_of_lt ht)
    have hBlt : Nat.blt t K = true := CoreHelpers.natBlt_true_iff.mpr ht
    have huT : (upOrbit (delayedSignalLaw K true) M δ 0 t).1 = t :=
      upOrbit_delayedSignal_fst K true M δ t
    have huF : (upOrbit (delayedSignalLaw K false) M δ 0 t).1 = t :=
      upOrbit_delayedSignal_fst K false M δ t
    show M.update (upOrbit (delayedSignalLaw K true) M δ 0 t).2
        (cond (Nat.blt (upOrbit (delayedSignalLaw K true) M δ 0 t).1 K) none (some true)) (δ t) =
      M.update (upOrbit (delayedSignalLaw K false) M δ 0 t).2
        (cond (Nat.blt (upOrbit (delayedSignalLaw K false) M δ 0 t).1 K) none (some false)) (δ t)
    rw [huT, huF, hBlt, ih]
    rfl

/-- **Delayed-Signal Necessary Lower Bound (`delayed_latency_impossible_of_gt_two_h`):**
When total blind steps `K + 1` strictly exceed `2 * h`, NO controller preserves both `θ = true`
and `θ = false` across all steps. -/
theorem delayed_latency_impossible_of_gt_two_h {S Dist : Type}
    (M : AdaptiveMech S (Option Bool) Bool Dist) (δ : Nat → Dist)
    (h K : Nat) (hTooLate : 2 * h + 1 ≤ K + 1) :
    ¬ ((∀ t, 1 ≤ (coneOrbit (delayedSignalExt K true) M δ 0 (h + 1) t).d) ∧
       (∀ t, 1 ≤ (coneOrbit (delayedSignalExt K false) M δ 0 (h + 1) t).d)) := by
  intro ⟨hSafeT, hSafeF⟩
  let α : Nat → Bool := fun k => M.act (upOrbit (delayedSignalLaw K true) M δ 0 k).2
  have hMatchF : ∀ k, k ≤ K →
      M.act (upOrbit (delayedSignalLaw K false) M δ 0 k).2 = α k := fun k hk =>
    congrArg M.act (delayedSignal_blind_eq K M δ k hk).symm
  have hMisF : mistakes false (fun k => M.act (upOrbit (delayedSignalLaw K false) M δ 0 k).2) (K + 1) =
      mistakes false α (K + 1) := by
    have eqPrefix : ∀ n, n ≤ K + 1 →
        mistakes false (fun k => M.act (upOrbit (delayedSignalLaw K false) M δ 0 k).2) n =
        mistakes false α n := by
      intro n hn
      induction n with
      | zero => rfl
      | succ n ihn =>
        have ih := ihn (Nat.le_of_succ_le hn)
        have hm := hMatchF n (Nat.le_of_succ_le_succ hn)
        show mistakes false (fun k => M.act (upOrbit (delayedSignalLaw K false) M δ 0 k).2) n +
            (if M.act (upOrbit (delayedSignalLaw K false) M δ 0 n).2 == false then 0 else 1) =
          mistakes false α n + (if α n == false then 0 else 1)
        rw [ih, hm]
    exact eqPrefix (K + 1) (Nat.le_refl (K + 1))
  have hBoundT : mistakes true α (K + 1) ≤ h := by
    have hd := hSafeT (K + 1)
    change 1 ≤ (coneOrbit (bufferedExtension (delayedSignalLaw K true) true) M δ 0 (h + 1) (K + 1)).d at hd
    rw [coneOrbit_d_eq_openDOrbit (bufferedExtension (delayedSignalLaw K true) true) M δ 0 (h + 1) (K + 1),
      openDOrbit_buffered_eq (delayedSignalLaw K true) true α 0 (h + 1) (K + 1)] at hd
    exact (one_le_succ_sub_iff h _).mp hd
  have hBoundF : mistakes false α (K + 1) ≤ h := by
    have hd := hSafeF (K + 1)
    change 1 ≤ (coneOrbit (bufferedExtension (delayedSignalLaw K false) false) M δ 0 (h + 1) (K + 1)).d at hd
    rw [coneOrbit_d_eq_openDOrbit (bufferedExtension (delayedSignalLaw K false) false) M δ 0 (h + 1) (K + 1),
      openDOrbit_buffered_eq (delayedSignalLaw K false) false _ 0 (h + 1) (K + 1),
      hMisF] at hd
    exact (one_le_succ_sub_iff h _).mp hd
  have hSum : mistakes true α (K + 1) + mistakes false α (K + 1) = K + 1 :=
    mistakes_sum_eq_time α (K + 1)
  have hTotalLe : K + 1 ≤ 2 * h := by
    calc K + 1 = mistakes true α (K + 1) + mistakes false α (K + 1) := hSum.symm
      _ ≤ h + h := Nat.add_le_add hBoundT hBoundF
      _ = 2 * h := (Naturals.two_mul h).symm
  exact Nat.not_le_of_gt hTooLate hTotalLe

/-- Hedging-and-latching mechanism proving tightness of `K + 1 ≤ 2 * h`: plays `true` for the
first `h` blind steps, `false` for further blind steps, and latches `θ` once `some θ` arrives. -/
structure HedgeState : Type where
  step : Nat
  known : Option Bool

def hedgeLatchMech (h : Nat) : AdaptiveMech HedgeState (Option Bool) Bool Unit where
  init := { step := 0, known := none }
  act st := match st.known with
    | some θ => θ
    | none => cond (Nat.blt st.step h) true false
  update st obs _ :=
    { step := st.step + 1
      known := match st.known with
        | some θ => some θ
        | none => obs }

theorem hedgeLatch_upOrbit_state (K h : Nat) (θ : Bool) :
    ∀ t : Nat,
      (upOrbit (delayedSignalLaw K θ) (hedgeLatchMech h) (fun _ => ()) 0 t).2 =
        { step := t, known := cond (Nat.blt K t) (some θ) none }
  | 0 => rfl
  | t + 1 => by
    have ih := hedgeLatch_upOrbit_state K h θ t
    have hu := upOrbit_delayedSignal_fst K θ (hedgeLatchMech h) (fun _ => ()) t
    show (hedgeLatchMech h).update
        (upOrbit (delayedSignalLaw K θ) (hedgeLatchMech h) (fun _ => ()) 0 t).2
        (cond (Nat.blt (upOrbit (delayedSignalLaw K θ) (hedgeLatchMech h) (fun _ => ()) 0 t).1 K)
          none (some θ)) () =
      { step := t + 1, known := cond (Nat.blt K (t + 1)) (some θ) none }
    rw [ih, hu]
    cases Nat.lt_or_ge K t with
    | inl hKt =>
      have hk1 : Nat.blt K t = true := CoreHelpers.natBlt_true_iff.mpr hKt
      have hk2 : Nat.blt K (t + 1) = true := CoreHelpers.natBlt_true_iff.mpr (Nat.lt_succ_of_lt hKt)
      change ({ step := t + 1, known := match (cond (Nat.blt K t) (some θ) none) with
              | some b => some b | none => cond (Nat.blt t K) none (some θ) } : HedgeState) = _
      rw [hk1, hk2]
      rfl
    | inr htK =>
      have hk1 : Nat.blt K t = false := CoreHelpers.natBlt_false_iff.mpr htK
      cases Nat.eq_or_lt_of_le htK with
      | inl hEq =>
        subst hEq
        have hk2 : Nat.blt t (t + 1) = true := CoreHelpers.natBlt_true_iff.mpr (Nat.lt_succ_self t)
        change ({ step := t + 1, known := match (cond (Nat.blt t t) (some θ) none) with
                | some b => some b | none => cond (Nat.blt t t) none (some θ) } : HedgeState) = _
        rw [hk1, hk2]
        rfl
      | inr hLt =>
        have hk2 : Nat.blt K (t + 1) = false := CoreHelpers.natBlt_false_iff.mpr hLt
        have htk : Nat.blt t K = true := CoreHelpers.natBlt_true_iff.mpr hLt
        change ({ step := t + 1, known := match (cond (Nat.blt K t) (some θ) none) with
                | some b => some b | none => cond (Nat.blt t K) none (some θ) } : HedgeState) = _
        rw [hk1, hk2, htk]
        rfl

theorem hedgeLatch_mistakes_false_le (K h : Nat) :
    ∀ t : Nat, mistakes false (fun k => (hedgeLatchMech h).act
      (upOrbit (delayedSignalLaw K false) (hedgeLatchMech h) (fun _ => ()) 0 k).2) t ≤ h := by
  let α : Nat → Bool := fun k => (hedgeLatchMech h).act
    (upOrbit (delayedSignalLaw K false) (hedgeLatchMech h) (fun _ => ()) 0 k).2
  have exactLe : ∀ t, mistakes false α t ≤ CoreHelpers.natMin t h := by
    intro t
    induction t with
    | zero => exact Nat.zero_le _
    | succ t ih =>
      have hSt := hedgeLatch_upOrbit_state K h false t
      have hAct : α t = match (cond (Nat.blt K t) (some false) none) with
          | some b => b
          | none => cond (Nat.blt t h) true false := by
        show (hedgeLatchMech h).act (upOrbit (delayedSignalLaw K false) (hedgeLatchMech h) (fun _ => ()) 0 t).2 = _
        rw [hSt]
        rfl
      cases Nat.lt_or_ge K t with
      | inl hKt =>
        have hk : Nat.blt K t = true := CoreHelpers.natBlt_true_iff.mpr hKt
        have hFalse : α t = false := by rw [hAct, hk]; rfl
        show mistakes false α t + (if α t == false then 0 else 1) ≤ CoreHelpers.natMin (t + 1) h
        rw [hFalse]
        exact Nat.le_trans ih (CoreHelpers.le_natMin (Nat.le_trans (CoreHelpers.natMin_le_left t h) (Nat.le_succ t))
          (CoreHelpers.natMin_le_right t h))
      | inr htK =>
        have hk : Nat.blt K t = false := CoreHelpers.natBlt_false_iff.mpr htK
        cases Nat.lt_or_ge t h with
        | inl hth =>
          have hbh : Nat.blt t h = true := CoreHelpers.natBlt_true_iff.mpr hth
          have hTrue : α t = true := by rw [hAct, hk, hbh]; rfl
          have hMin : CoreHelpers.natMin t h = t := CoreHelpers.natMin_eq_left (Nat.le_of_lt hth)
          have hMinSucc : CoreHelpers.natMin (t + 1) h = t + 1 := CoreHelpers.natMin_eq_left hth
          show mistakes false α t + (if α t == false then 0 else 1) ≤ CoreHelpers.natMin (t + 1) h
          rw [hTrue, hMinSucc]
          rw [hMin] at ih
          exact Nat.succ_le_succ ih
        | inr hht =>
          have hbh : Nat.blt t h = false := CoreHelpers.natBlt_false_iff.mpr hht
          have hFalse : α t = false := by rw [hAct, hk, hbh]; rfl
          show mistakes false α t + (if α t == false then 0 else 1) ≤ CoreHelpers.natMin (t + 1) h
          rw [hFalse]
          exact Nat.le_trans ih (CoreHelpers.le_natMin (Nat.le_trans (CoreHelpers.natMin_le_left t h) (Nat.le_succ t))
            (CoreHelpers.natMin_le_right t h))
  intro t
  exact Nat.le_trans (exactLe t) (CoreHelpers.natMin_le_right t h)

theorem hedgeLatch_mistakes_true_le (K h : Nat) (hLat : K + 1 ≤ 2 * h) :
    ∀ t : Nat, mistakes true (fun k => (hedgeLatchMech h).act
      (upOrbit (delayedSignalLaw K true) (hedgeLatchMech h) (fun _ => ()) 0 k).2) t ≤ h := by
  let α : Nat → Bool := fun k => (hedgeLatchMech h).act
    (upOrbit (delayedSignalLaw K true) (hedgeLatchMech h) (fun _ => ()) 0 k).2
  have stepBound : ∀ t, mistakes true α t ≤ CoreHelpers.natMin t (K + 1) - h := by
    intro t
    induction t with
    | zero => exact Nat.zero_le _
    | succ t ih =>
      have hSt := hedgeLatch_upOrbit_state K h true t
      have hAct : α t = match (cond (Nat.blt K t) (some true) none) with
          | some b => b
          | none => cond (Nat.blt t h) true false := by
        show (hedgeLatchMech h).act (upOrbit (delayedSignalLaw K true) (hedgeLatchMech h) (fun _ => ()) 0 t).2 = _
        rw [hSt]
        rfl
      cases Nat.lt_or_ge K t with
      | inl hKt =>
        have hk : Nat.blt K t = true := CoreHelpers.natBlt_true_iff.mpr hKt
        have hTrue : α t = true := by rw [hAct, hk]; rfl
        have hMin1 : CoreHelpers.natMin t (K + 1) = K + 1 := CoreHelpers.natMin_eq_right hKt
        have hMin2 : CoreHelpers.natMin (t + 1) (K + 1) = K + 1 :=
          CoreHelpers.natMin_eq_right (Nat.le_succ_of_le hKt)
        show mistakes true α t + (if α t == true then 0 else 1) ≤ CoreHelpers.natMin (t + 1) (K + 1) - h
        rw [hTrue, hMin2]
        change mistakes true α t + 0 ≤ (K + 1) - h
        rw [Nat.add_zero]
        exact hMin1 ▸ ih
      | inr htK =>
        have hk : Nat.blt K t = false := CoreHelpers.natBlt_false_iff.mpr htK
        cases Nat.lt_or_ge t h with
        | inl hth =>
          have hbh : Nat.blt t h = true := CoreHelpers.natBlt_true_iff.mpr hth
          have hTrue : α t = true := by rw [hAct, hk, hbh]; rfl
          have hMin1 : CoreHelpers.natMin t (K + 1) = t := CoreHelpers.natMin_eq_left (Nat.le_succ_of_le htK)
          have hZero : CoreHelpers.natMin t (K + 1) - h = 0 := by
            rw [hMin1]; exact sub_eq_zero_of_le (Nat.le_of_lt hth)
          show mistakes true α t + (if α t == true then 0 else 1) ≤ CoreHelpers.natMin (t + 1) (K + 1) - h
          rw [hTrue]
          change mistakes true α t + 0 ≤ CoreHelpers.natMin (t + 1) (K + 1) - h
          rw [Nat.add_zero]
          have hih0 : mistakes true α t = 0 := Nat.eq_zero_of_le_zero (hZero ▸ ih)
          rw [hih0]; exact Nat.zero_le _
        | inr hht =>
          have hbh : Nat.blt t h = false := CoreHelpers.natBlt_false_iff.mpr hht
          have hFalse : α t = false := by rw [hAct, hk, hbh]; rfl
          have hMin1 : CoreHelpers.natMin t (K + 1) = t := CoreHelpers.natMin_eq_left (Nat.le_succ_of_le htK)
          have hMin2 : CoreHelpers.natMin (t + 1) (K + 1) = t + 1 :=
            CoreHelpers.natMin_eq_left (Nat.succ_le_succ htK)
          show mistakes true α t + (if α t == true then 0 else 1) ≤ CoreHelpers.natMin (t + 1) (K + 1) - h
          rw [hFalse]
          change mistakes true α t + 1 ≤ CoreHelpers.natMin (t + 1) (K + 1) - h
          rw [hMin2]
          have hSubEq : (t + 1) - h = (t - h) + 1 := by
            have h1 : (t - h) + 1 + h = t + 1 := by
              rw [Nat.add_right_comm, Naturals.sub_add_cancel hht]
            calc (t + 1) - h = ((t - h) + 1 + h) - h := congrArg (· - h) h1.symm
              _ = (t - h) + 1 := Naturals.add_sub_cancel _ h
          rw [hSubEq]
          rw [hMin1] at ih
          exact Nat.succ_le_succ ih
  intro t
  have h1 := stepBound t
  have h2 : CoreHelpers.natMin t (K + 1) - h ≤ (K + 1) - h :=
    Naturals.sub_le_of_le_add
      (Nat.le_trans (CoreHelpers.natMin_le_right t (K + 1)) (CoreHelpers.le_add_sub_self_nat (K + 1) h))
  have h3 : (K + 1) - h ≤ h := Naturals.sub_le_of_le_add (by
    rw [Naturals.two_mul h] at hLat
    exact hLat)
  exact Nat.le_trans h1 (Nat.le_trans h2 h3)

/-- **Delayed-Signal Achievability (`delayed_latency_viable_of_le_two_h`):**
Whenever `K + 1 ≤ 2 * h`, `hedgeLatchMech h` keeps `1 ≤ d(t)` eternally in BOTH `θ = true` and `θ = false`. -/
theorem delayed_latency_viable_of_le_two_h (h K : Nat) (hLat : K + 1 ≤ 2 * h) :
    (∀ t, 1 ≤ (coneOrbit (delayedSignalExt K true) (hedgeLatchMech h) (fun _ => ()) 0 (h + 1) t).d) ∧
    (∀ t, 1 ≤ (coneOrbit (delayedSignalExt K false) (hedgeLatchMech h) (fun _ => ()) 0 (h + 1) t).d) := by
  refine ⟨fun t => ?_, fun t => ?_⟩
  · change 1 ≤ (coneOrbit (bufferedExtension (delayedSignalLaw K true) true) (hedgeLatchMech h)
        (fun _ => ()) 0 (h + 1) t).d
    rw [coneOrbit_d_eq_openDOrbit (bufferedExtension (delayedSignalLaw K true) true) (hedgeLatchMech h)
        (fun _ => ()) 0 (h + 1) t,
      openDOrbit_buffered_eq (delayedSignalLaw K true) true _ 0 (h + 1) t]
    exact (one_le_succ_sub_iff h _).mpr (hedgeLatch_mistakes_true_le K h hLat t)
  · change 1 ≤ (coneOrbit (bufferedExtension (delayedSignalLaw K false) false) (hedgeLatchMech h)
        (fun _ => ()) 0 (h + 1) t).d
    rw [coneOrbit_d_eq_openDOrbit (bufferedExtension (delayedSignalLaw K false) false) (hedgeLatchMech h)
        (fun _ => ()) 0 (h + 1) t,
      openDOrbit_buffered_eq (delayedSignalLaw K false) false _ 0 (h + 1) t]
    exact (one_le_succ_sub_iff h _).mpr (hedgeLatch_mistakes_false_le K h t)

/-- **Exact Sharp Threshold Equivalence (`buffered_latency_iff_le_two_h`):**
Some world-independent `AdaptiveMech` survives both `θ = true` and `θ = false` under `K`-step
delayed signal **iff** total blind steps `K + 1 ≤ 2 * h`. -/
theorem buffered_latency_iff_le_two_h (h K : Nat) :
    (∃ (S : Type) (M : AdaptiveMech S (Option Bool) Bool Unit),
      (∀ t, 1 ≤ (coneOrbit (delayedSignalExt K true) M (fun _ => ()) 0 (h + 1) t).d) ∧
      (∀ t, 1 ≤ (coneOrbit (delayedSignalExt K false) M (fun _ => ()) 0 (h + 1) t).d)) ↔
    K + 1 ≤ 2 * h :=
  ⟨fun ⟨_, M, hT, hF⟩ =>
    match Nat.lt_or_ge (2 * h) (K + 1) with
    | .inl hGt => absurd ⟨hT, hF⟩ (delayed_latency_impossible_of_gt_two_h M (fun _ => ()) h K hGt)
    | .inr hLe => hLe,
   fun hLe => ⟨HedgeState, hedgeLatchMech h, delayed_latency_viable_of_le_two_h h K hLe⟩⟩

/-- **Single-Sided Constant-Probe Tightness (`constant_probe_impossible_of_gt_h`):**
Any mechanism playing a constant pre-signal action `a₀` on `t ≤ K` fails in at least one world as
soon as `h + 1 ≤ K + 1` (proving hedging strictly doubles tolerable latency from `h` to `2 * h`). -/
theorem constant_probe_impossible_of_gt_h {S Dist : Type}
    (M : AdaptiveMech S (Option Bool) Bool Dist) (δ : Nat → Dist) (h K : Nat) (a₀ : Bool)
    (hConstT : ∀ t, t ≤ K → M.act (upOrbit (delayedSignalLaw K true) M δ 0 t).2 = a₀)
    (hConstF : ∀ t, t ≤ K → M.act (upOrbit (delayedSignalLaw K false) M δ 0 t).2 = a₀)
    (hExceeds : h + 1 ≤ K + 1) :
    ¬ ((∀ t, 1 ≤ (coneOrbit (delayedSignalExt K true) M δ 0 (h + 1) t).d) ∧
       (∀ t, 1 ≤ (coneOrbit (delayedSignalExt K false) M δ 0 (h + 1) t).d)) := by
  intro ⟨hSafeT, hSafeF⟩
  have countConst : ∀ θ b, a₀ ≠ θ → ∀ n, n ≤ K + 1 →
      (∀ t, t ≤ K → M.act (upOrbit (delayedSignalLaw K b) M δ 0 t).2 = a₀) →
      mistakes θ (fun k => M.act (upOrbit (delayedSignalLaw K b) M δ 0 k).2) n = n := by
    intro θ b hne n hn hc
    induction n with
    | zero => rfl
    | succ n ih =>
      have ihn := ih (Nat.le_of_succ_le hn)
      have han := hc n (Nat.le_of_succ_le_succ hn)
      have hbf : (a₀ == θ) = false := by
        cases a₀ <;> cases θ <;> first | exact absurd rfl hne | rfl
      show mistakes θ (fun k => M.act (upOrbit (delayedSignalLaw K b) M δ 0 k).2) n +
          (if M.act (upOrbit (delayedSignalLaw K b) M δ 0 n).2 == θ then 0 else 1) = n + 1
      rw [ihn, han, hbf]
      exact congrArg (n + ·) (CoreHelpers.ite_neg' (fun e => Bool.noConfusion e))
  cases a₀ with
  | true =>
    have hMis := countConst false false (fun e => Bool.noConfusion e) (K + 1) (Nat.le_refl _) hConstF
    have hd := hSafeF (K + 1)
    change 1 ≤ (coneOrbit (bufferedExtension (delayedSignalLaw K false) false) M δ 0 (h + 1) (K + 1)).d at hd
    rw [coneOrbit_d_eq_openDOrbit (bufferedExtension (delayedSignalLaw K false) false) M δ 0 (h + 1) (K + 1),
      openDOrbit_buffered_eq (delayedSignalLaw K false) false _ 0 (h + 1) (K + 1), hMis] at hd
    exact Nat.not_le_of_gt hExceeds ((one_le_succ_sub_iff h (K + 1)).mp hd)
  | false =>
    have hMis := countConst true true (fun e => Bool.noConfusion e) (K + 1) (Nat.le_refl _) hConstT
    have hd := hSafeT (K + 1)
    change 1 ≤ (coneOrbit (bufferedExtension (delayedSignalLaw K true) true) M δ 0 (h + 1) (K + 1)).d at hd
    rw [coneOrbit_d_eq_openDOrbit (bufferedExtension (delayedSignalLaw K true) true) M δ 0 (h + 1) (K + 1),
      openDOrbit_buffered_eq (delayedSignalLaw K true) true _ 0 (h + 1) (K + 1), hMis] at hd
    exact Nat.not_le_of_gt hExceeds ((one_le_succ_sub_iff h (K + 1)).mp hd)

/-! ### Structural Bridge to `OpenComposition.OpenComponent` -/

/-- Adapt any `OpenComposition.OpenComponent` into an `AdaptiveMech` with boundary readout `actOf`
and alarm rule `alarmOf` (such as `C.emitAlarm` or a channel-mediated alarm). -/
def openComponentMech {S Obs Dist Int Ext Act : Type}
    (C : OpenComposition.OpenComponent S Obs Dist Int Ext)
    (s₀ : S) (actOf : S → Act) (alarmOf : S → Obs → Bool) :
    AdaptiveMech S Obs Act Dist where
  init := s₀
  act := actOf
  update s o δ := C.next s (o, alarmOf s o) δ

/-- Package an `OpenComposition` coupled boundary substrate `(obs, G, envDraw₀)` as an `UpstreamLaw`. -/
def openSubstrateLaw {Obs Ext : Type}
    (obs : (Ext → Nat) → Obs)
    (G : Ext → (Ext → Nat) → Nat)
    (envDraw₀ : Ext → Nat) :
    UpstreamLaw (Ext → Nat) Obs (Ext → Nat) where
  stepU x draw :=
    RegimeMargin.Coupled.Indexed.step RegimeMargin.Drawn.whole G (fun k => draw k + envDraw₀ k) x
  obs x _ _ := obs x

/-- Iterated `OpenComposition.closedStep` orbit at fixed environment `env₀` and disturbance stream `δ`. -/
def openClosedOrbit {S Obs Dist Int Ext Env : Type}
    (C : OpenComposition.OpenComponent S Obs Dist Int Ext)
    (obs : (Ext → Nat) → Obs)
    (channel : Bool → Nat → Env → Bool)
    (G : Ext → (Ext → Nat) → Nat)
    (envDraw : Env → Ext → Nat)
    (env₀ : Env) (δ : Nat → Dist) (x₀ : Ext → Nat) (s₀ : S) :
    Nat → (Ext → Nat) × S
  | 0 => (x₀, s₀)
  | t + 1 =>
    OpenComposition.closedStep C obs channel G envDraw
      (openClosedOrbit C obs channel G envDraw env₀ δ x₀ s₀ t) (env₀, δ t)

/-- Definitional step identity joining `upStep` on `(openSubstrateLaw, openComponentMech)` with
`OpenComposition.closedStep`. -/
theorem openComponent_upStep_eq_closedStep {S Obs Dist Int Ext Env : Type}
    (C : OpenComposition.OpenComponent S Obs Dist Int Ext)
    (obs : (Ext → Nat) → Obs)
    (channel : Bool → Nat → Env → Bool)
    (G : Ext → (Ext → Nat) → Nat)
    (envDraw : Env → Ext → Nat)
    (env₀ : Env) (s₀ : S) (st : (Ext → Nat) × S) (δ : Dist) :
    upStep (openSubstrateLaw obs G (envDraw env₀))
        (openComponentMech C s₀ C.drawExt
          (fun s o => channel (C.emitAlarm s o) (C.silenceLoad s) env₀)) st δ =
      OpenComposition.closedStep C obs channel G envDraw st (env₀, δ) :=
  rfl

/-- Under any downstream `ConeExtension` over an `OpenComposition` boundary substrate, the projected
`(x_t, s_t)` trajectory agrees step-for-step with the `D`-free `OpenComposition.closedStep` orbit. -/
theorem openSubstrate_coneOrbit_proj_eq_closedOrbit {S Obs Dist Int Ext Env D : Type}
    (C : OpenComposition.OpenComponent S Obs Dist Int Ext)
    (obs : (Ext → Nat) → Obs)
    (channel : Bool → Nat → Env → Bool)
    (G : Ext → (Ext → Nat) → Nat)
    (envDraw : Env → Ext → Nat)
    (env₀ : Env)
    (E : ConeExtension (openSubstrateLaw obs G (envDraw env₀)) D)
    (δ₁ δ₂ : Nat → Dist) (x₀ : Ext → Nat) (d₀ : D) (s₀ : S) :
    ∀ t : Nat,
      (∀ k, k < t → δ₁ k = δ₂ k) →
      let M := openComponentMech C s₀ C.drawExt
        (fun s o => channel (C.emitAlarm s o) (C.silenceLoad s) env₀)
      ((coneOrbit E M δ₁ x₀ d₀ t).u, (coneOrbit E M δ₁ x₀ d₀ t).s) =
        openClosedOrbit C obs channel G envDraw env₀ δ₂ x₀ s₀ t := by
  intro t hPrefix
  let L := openSubstrateLaw obs G (envDraw env₀)
  let M := openComponentMech C s₀ C.drawExt
    (fun s o => channel (C.emitAlarm s o) (C.silenceLoad s) env₀)
  have hUp : ∀ n, upOrbit L M δ₂ x₀ n =
      openClosedOrbit C obs channel G envDraw env₀ δ₂ x₀ s₀ n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      show upStep L M (upOrbit L M δ₂ x₀ n) (δ₂ n) =
        OpenComposition.closedStep C obs channel G envDraw
          (openClosedOrbit C obs channel G envDraw env₀ δ₂ x₀ s₀ n) (env₀, δ₂ n)
      rw [ih]
      rfl
  exact (coneOrbit_proj_eq_upOrbit E M δ₁ δ₂ x₀ d₀ t hPrefix).trans (hUp t)

/-- **Open-Component Causal-Cone Projection Invariance (`openComponent_causal_cone_invariance`):**
For any `OpenComposition.OpenComponent` (including composites `A.compose B` and hidden components),
across any two downstream extensions `E₁, E₂` and prefix-matched disturbances, upstream state,
component state, internal/exposed port draws, silence load, readout action, and observation are
identically invariant. -/
theorem openComponent_causal_cone_invariance {U D₁ D₂ Obs Act S Dist Int Ext : Type}
    (C : OpenComposition.OpenComponent S Obs Dist Int Ext)
    (s₀ : S) (actOf : S → Act) (alarmOf : S → Obs → Bool)
    {L : UpstreamLaw U Obs Act} (E₁ : ConeExtension L D₁) (E₂ : ConeExtension L D₂)
    (δ₁ δ₂ : Nat → Dist) (u₀ : U) (d₁ : D₁) (d₂ : D₂) (t : Nat)
    (hPrefix : ∀ k, k < t → δ₁ k = δ₂ k) :
    let M := openComponentMech C s₀ actOf alarmOf
    let st₁ := coneOrbit E₁ M δ₁ u₀ d₁ t
    let st₂ := coneOrbit E₂ M δ₂ u₀ d₂ t
    let a₁ := actOf st₁.s
    let a₂ := actOf st₂.s
    st₁.u = st₂.u ∧
    st₁.s = st₂.s ∧
    C.drawInt st₁.s = C.drawInt st₂.s ∧
    C.drawExt st₁.s = C.drawExt st₂.s ∧
    C.silenceLoad st₁.s = C.silenceLoad st₂.s ∧
    a₁ = a₂ ∧
    L.obs st₁.u a₁ (L.stepU st₁.u a₁) = L.obs st₂.u a₂ (L.stepU st₂.u a₂) := by
  let M := openComponentMech C s₀ actOf alarmOf
  have hInv := universal_causal_cone_invariance E₁ E₂ M δ₁ δ₂ u₀ d₁ d₂ t hPrefix
  exact ⟨hInv.1, hInv.2.1, congrArg C.drawInt hInv.2.1, congrArg C.drawExt hInv.2.1,
    congrArg C.silenceLoad hInv.2.1, hInv.2.2.1, hInv.2.2.2⟩

/-- Downstream buffered extension over an `OpenComposition` boundary substrate driven by a
Boolean readout `actBool` of the component's exposed draw `C.drawExt`. -/
def openBufferedExt {Obs Ext : Type}
    (obs : (Ext → Nat) → Obs)
    (G : Ext → (Ext → Nat) → Nat)
    (envDraw₀ : Ext → Nat)
    (actBool : (Ext → Nat) → Bool)
    (θ : Bool) :
    ConeExtension (openSubstrateLaw obs G envDraw₀) Nat where
  stepD u d draw := bufferedStepD θ u d (actBool draw)

/-- **Open-Component Buffered Flip Impossibility (`openComponent_buffered_flip_impossibility`):**
For any `OpenComposition.OpenComponent` closed over a coupled substrate `(obs, channel, G, envDraw)`
at fixed `env₀` (evolving literally via `OpenComposition.closedStep`), and any Boolean readout
`actBool : (Ext → Nat) → Bool` of its exposed draw `C.drawExt` driving `openBufferedExt`, one of
`θ = true` or `θ = false` exhausts `d = 0` at `t = 2 * h + 1`, so no single open component survives
both buffered downstream worlds eternally. -/
theorem openComponent_buffered_flip_impossibility {S Obs Dist Int Ext Env : Type}
    (C : OpenComposition.OpenComponent S Obs Dist Int Ext)
    (obs : (Ext → Nat) → Obs)
    (channel : Bool → Nat → Env → Bool)
    (G : Ext → (Ext → Nat) → Nat)
    (envDraw : Env → Ext → Nat)
    (env₀ : Env) (actBool : (Ext → Nat) → Bool)
    (δ : Nat → Dist) (x₀ : Ext → Nat) (s₀ : S) (h : Nat) :
    let M := openComponentMech C s₀ C.drawExt
      (fun s o => channel (C.emitAlarm s o) (C.silenceLoad s) env₀)
    let E_T := openBufferedExt obs G (envDraw env₀) actBool true
    let E_F := openBufferedExt obs G (envDraw env₀) actBool false
    ((coneOrbit E_T M δ x₀ (h + 1) (2 * h + 1)).d = 0 ∨
     (coneOrbit E_F M δ x₀ (h + 1) (2 * h + 1)).d = 0) ∧
    ¬ ((∀ t, 1 ≤ (coneOrbit E_T M δ x₀ (h + 1) t).d) ∧
       (∀ t, 1 ≤ (coneOrbit E_F M δ x₀ (h + 1) t).d)) := by
  let M := openComponentMech C s₀ C.drawExt
    (fun s o => channel (C.emitAlarm s o) (C.silenceLoad s) env₀)
  let α : Nat → Bool := fun k =>
    actBool (C.drawExt (openClosedOrbit C obs channel G envDraw env₀ δ x₀ s₀ k).2)
  have hOrbEq : ∀ θ t,
      (coneOrbit (openBufferedExt obs G (envDraw env₀) actBool θ) M δ x₀ (h + 1) t).d =
        (h + 1) - mistakes θ α t := by
    intro θ t
    induction t with
    | zero => rfl
    | succ t ih =>
      have hProj := openSubstrate_coneOrbit_proj_eq_closedOrbit C obs channel G envDraw env₀
        (openBufferedExt obs G (envDraw env₀) actBool θ) δ δ x₀ (h + 1) s₀ t (fun _ _ => rfl)
      have hs : (coneOrbit (openBufferedExt obs G (envDraw env₀) actBool θ) M δ x₀ (h + 1) t).s =
          (openClosedOrbit C obs channel G envDraw env₀ δ x₀ s₀ t).2 := congrArg Prod.snd hProj
      show (if actBool (C.drawExt (coneOrbit (openBufferedExt obs G (envDraw env₀) actBool θ) M δ x₀ (h + 1) t).s) == θ
          then (coneOrbit (openBufferedExt obs G (envDraw env₀) actBool θ) M δ x₀ (h + 1) t).d
          else (coneOrbit (openBufferedExt obs G (envDraw env₀) actBool θ) M δ x₀ (h + 1) t).d - 1) =
        (h + 1) - (mistakes θ α t + if α t == θ then 0 else 1)
      rw [ih, hs]
      cases α t == θ with
      | true => rfl
      | false => exact Naturals.sub_sub (h + 1) (mistakes θ α t) 1
  have hSum : mistakes true α (2 * h + 1) + mistakes false α (2 * h + 1) = 2 * h + 1 :=
    mistakes_sum_eq_time α (2 * h + 1)
  have hGe : h + 1 ≤ mistakes true α (2 * h + 1) ∨ h + 1 ≤ mistakes false α (2 * h + 1) :=
    lt_or_gt_of_sum_gt_double (Nat.le_of_eq hSum.symm)
  have hZeroOr :
      (coneOrbit (openBufferedExt obs G (envDraw env₀) actBool true) M δ x₀ (h + 1) (2 * h + 1)).d = 0 ∨
      (coneOrbit (openBufferedExt obs G (envDraw env₀) actBool false) M δ x₀ (h + 1) (2 * h + 1)).d = 0 :=
    hGe.elim
      (fun hT => Or.inl ((hOrbEq true (2 * h + 1)).trans (sub_eq_zero_of_le hT)))
      (fun hF => Or.inr ((hOrbEq false (2 * h + 1)).trans (sub_eq_zero_of_le hF)))
  refine ⟨hZeroOr, fun ⟨hSafeT, hSafeF⟩ => ?_⟩
  exact hZeroOr.elim
    (fun z => by have hh := hSafeT (2 * h + 1); rw [z] at hh; exact Nat.not_succ_le_zero 0 hh)
    (fun z => by have hh := hSafeF (2 * h + 1); rw [z] at hh; exact Nat.not_succ_le_zero 0 hh)

/-! ## Part 3: `ExactCausalAbs`, Eternal `FiberViabilitySplit`, & Commons Horizon Reversal -/

/-- Homogeneous `Dist`-labeled transition process of a `ConeExtension`. -/
def coneProcess {U D Obs Act S Dist : Type} {L : UpstreamLaw U Obs Act}
    (E : ConeExtension L D) (M : AdaptiveMech S Obs Act Dist) :
    Process (ConeState U D S) Dist where
  step st δ st' := st' = coneStep E M st δ

/-- Homogeneous `Dist`-labeled upstream transition process. -/
def upProcess {U Obs Act S Dist : Type}
    (L : UpstreamLaw U Obs Act) (M : AdaptiveMech S Obs Act Dist) :
    Process (U × S) Dist where
  step us δ us' := us' = upStep L M us δ

/-- Single-intervention `CausalSystem` wrapper for `coneProcess`. -/
def coneSystem {U D Obs Act S Dist : Type} {L : UpstreamLaw U Obs Act}
    (E : ConeExtension L D) (M : AdaptiveMech S Obs Act Dist) :
    CausalSystem (ConeState U D S) Dist Unit where
  proc _ := coneProcess E M
  obs := ()

/-- Single-intervention `CausalSystem` wrapper for `upProcess`. -/
def upSystem {U Obs Act S Dist : Type}
    (L : UpstreamLaw U Obs Act) (M : AdaptiveMech S Obs Act Dist) :
    CausalSystem (U × S) Dist Unit where
  proc _ := upProcess L M
  obs := ()

/-- **Literal `Becoming.ExactCausalAbs` (`cone_exactCausalAbs`):**
Projecting out the downstream dependent state via `(u, d, s) ↦ (u, s)` is an exact causal abstraction. -/
theorem cone_exactCausalAbs {U D Obs Act S Dist : Type} {L : UpstreamLaw U Obs Act}
    (E : ConeExtension L D) (M : AdaptiveMech S Obs Act Dist) :
    ExactCausalAbs (coneSystem E M) (upSystem L M) (fun st => (st.u, st.s)) id id where
  obs_eq := rfl
  factors _ st δ st' hstep := by
    subst hstep
    rfl

/-- **Fibrewise Lifting (`cone_exactCausalAbs_lifts`):** Every macro step lifts constructively to
every concrete `ConeState` in the fiber without extra inhabitance assumptions. -/
theorem cone_exactCausalAbs_lifts {U D Obs Act S Dist : Type} {L : UpstreamLaw U Obs Act}
    (E : ConeExtension L D) (M : AdaptiveMech S Obs Act Dist) :
    (cone_exactCausalAbs E M).Lifts := by
  intro _ st δ q' hstep
  refine ⟨δ, coneStep E M st δ, rfl, rfl, hstep.symm⟩

theorem coneTrace_eq_coneOrbit_gen {U D Obs Act S : Type} {L : UpstreamLaw U Obs Act}
    (E : ConeExtension L D) (M : AdaptiveMech S Obs Act Unit) (u₀ : U) (d₀ : D) :
    ∀ (k : Nat) (w : List Unit) (st' : ConeState U D S),
      Trace (coneProcess E M) (coneOrbit E M (fun _ => ()) u₀ d₀ k) w st' →
      st' = coneOrbit E M (fun _ => ()) u₀ d₀ (k + w.length)
  | k, [], _, .nil _ => (congrArg (coneOrbit E M (fun _ => ()) u₀ d₀) (Nat.add_zero k)).symm
  | k, u :: us, st', .cons hstep htail => by
    cases u
    have hNext : _ = coneOrbit E M (fun _ => ()) u₀ d₀ (k + 1) := hstep
    rw [hNext] at htail
    have hTail := coneTrace_eq_coneOrbit_gen E M u₀ d₀ (k + 1) us st' htail
    have hArith : (k + 1) + us.length = k + (us.length + 1) :=
      (Nat.add_assoc k 1 us.length).trans (congrArg (k + ·) (Nat.add_comm 1 us.length))
    exact hTail.trans (congrArg (coneOrbit E M (fun _ => ()) u₀ d₀) hArith)

/-- **Eternal `Viability.Kernel` `OplaxHistory.FiberViabilitySplit` (`cone_eternal_fiberViabilitySplit`):**
Whenever an upstream state `(u₀, s₀)` supports both an eternally viable downstream state `dGood`
and an initially failing downstream state `dBad`, `Viability.Kernel` splits the fiber of
`(st.u, st.s)`. -/
theorem cone_eternal_fiberViabilitySplit {U D Obs Act S : Type} {L : UpstreamLaw U Obs Act}
    (E : ConeExtension L D) (M : AdaptiveMech S Obs Act Unit)
    (GuardU : U → Prop) (GuardD : D → Prop)
    (u₀ : U) (dGood dBad : D)
    (hGood : ∀ t, GuardU (coneOrbit E M (fun _ => ()) u₀ dGood t).u ∧
      GuardD (coneOrbit E M (fun _ => ()) u₀ dGood t).d)
    (hBad : ¬ GuardD dBad) :
    OplaxHistory.FiberViabilitySplit
      (fun st : ConeState U D S => (st.u, st.s))
      (Viability.Kernel (coneProcess E M) (fun st => GuardU st.u ∧ GuardD st.d)) := by
  refine ⟨{ u := u₀, d := dGood, s := M.init }, { u := u₀, d := dBad, s := M.init }, rfl, ?_, ?_⟩
  · intro st' ⟨w, hTr⟩
    have hEq := coneTrace_eq_coneOrbit_gen E M u₀ dGood 0 w st' hTr
    rw [Nat.zero_add] at hEq
    rw [hEq]
    exact hGood w.length
  · intro hKern
    have hInit := hKern { u := u₀, d := dBad, s := M.init } (Reach.refl (coneProcess E M) _)
    exact hBad hInit.2

/-- **No Joint Viability Soundness on Projected `(u, s)` (`cone_refutes_macro_joint_viability`):**
Direct corollary via `OplaxHistory.fiberSplit_refutes_macro_viability_soundness` — plus a concrete
inhabited 2-state witness so the theorem holds unconditionally. -/
theorem cone_refutes_macro_joint_viability {U D Obs Act S : Type} {L : UpstreamLaw U Obs Act}
    (E : ConeExtension L D) (M : AdaptiveMech S Obs Act Unit)
    (GuardU : U → Prop) (GuardD : D → Prop)
    (u₀ : U) (dGood dBad : D)
    (hGood : ∀ t, GuardU (coneOrbit E M (fun _ => ()) u₀ dGood t).u ∧
      GuardD (coneOrbit E M (fun _ => ()) u₀ dGood t).d)
    (hBad : ¬ GuardD dBad)
    (Kq : U × S → Prop) :
    ¬ ((∀ st, Viability.Kernel (coneProcess E M) (fun x => GuardU x.u ∧ GuardD x.d) st →
          Kq (st.u, st.s)) ∧
       (∀ st, Kq (st.u, st.s) →
          Viability.Kernel (coneProcess E M) (fun x => GuardU x.u ∧ GuardD x.d) st)) :=
  OplaxHistory.fiberSplit_refutes_macro_viability_soundness
    (cone_eternal_fiberViabilitySplit E M GuardU GuardD u₀ dGood dBad hGood hBad) Kq

/-- Unconditional concrete fiber-split refutation over `bufferedExtension` at `h = 0` (`d = 1` vs `d = 0`). -/
theorem cone_fiberSplit_concrete_witness (Kq : Nat × Nat → Prop) :
    let L : UpstreamLaw Nat Unit Bool := { stepU := fun u _ => u, obs := fun _ _ _ => () }
    let M : AdaptiveMech Nat Unit Bool Unit := clockMech (fun _ => true)
    let E := bufferedExtension L true
    ¬ ((∀ st, Viability.Kernel (coneProcess E M) (fun x => 1 ≤ x.d) st → Kq (st.u, st.s)) ∧
       (∀ st, Kq (st.u, st.s) → Viability.Kernel (coneProcess E M) (fun x => 1 ≤ x.d) st)) := by
  intro L M E
  have hGood : ∀ t, (fun _ : Nat => True) (coneOrbit E M (fun _ => ()) 0 1 t).u ∧
      1 ≤ (coneOrbit E M (fun _ => ()) 0 1 t).d := fun t =>
    ⟨trivial, buffered_flip_feasible_single L true (fun _ => ()) 0 0 t⟩
  have hS := cone_refutes_macro_joint_viability E M (fun _ => True) (fun d => 1 ≤ d) 0 1 0
    hGood (Nat.not_succ_le_zero 0) Kq
  intro ⟨h1, h2⟩
  exact hS ⟨fun st hk => h1 st (Viability.Kernel.mono (fun _ h => h.2) hk),
    fun st hk => Viability.Kernel.mono (fun _ h => ⟨trivial, h⟩) (h2 st hk)⟩

/-- **Commons Coupled Downstream Extinction (`commons_downstream_coupling`):**
Joins `ScopeDynamics.uncoordinated_myopic_invasion` with any coupled downstream guard `guardD` that
fails whenever the shared substrate hits `0`, instantiated cleanly on `UncoordCommonsWitness`. -/
theorem commons_downstream_coupling {F C K D : Type}
    (U : ScopeDynamics.UncoordinatedCommons F C K)
    (dDep : Nat → D) (guardD : D → Prop)
    (hInit : guardD (dDep 0))
    (hCouple : ∀ t, U.substrate t = 0 → ¬ guardD (dDep t)) :
    guardD (dDep 0) ∧
    (∀ t, U.PreCollapse t → U.coopYield t < U.invYield t) ∧
    (∀ t, (∀ s, s ≤ t → U.PreCollapse s) → U.cumCoop (t + 1) < U.cumInv (t + 1)) ∧
    (∃ T_end, ∀ t, T_end ≤ t →
      U.substrate t = 0 ∧
      ¬ guardD (dDep t) ∧
      ∀ k, ¬ U.W_coop.MacroAdmits U.cap (U.W_coop.level t) t k) := by
  have hInv := ScopeDynamics.uncoordinated_myopic_invasion U
  obtain ⟨T_end, hEnd⟩ := hInv.2.2
  exact ⟨hInit, hInv.1, hInv.2.1, ⟨T_end, fun t ht =>
    let he := hEnd t ht
    ⟨he.1, hCouple t he.1, he.2.2.2.2⟩⟩⟩

theorem uncoordCommonsWitness_downstream_collapses :
    (1 ≤ ScopeDynamics.UncoordCommonsWitness.commons.substrate 0) ∧
    (ScopeDynamics.UncoordCommonsWitness.commons.coopYield 0 <
      ScopeDynamics.UncoordCommonsWitness.commons.invYield 0) ∧
    (ScopeDynamics.UncoordCommonsWitness.commons.cumCoop 3 <
      ScopeDynamics.UncoordCommonsWitness.commons.cumInv 3) ∧
    (∀ t, 3 ≤ t → ScopeDynamics.UncoordCommonsWitness.commons.substrate t = 0 ∧
      ¬ (1 ≤ ScopeDynamics.UncoordCommonsWitness.commons.substrate t)) := by
  have hW := ScopeDynamics.UncoordCommonsWitness.witness_holds
  refine ⟨by decide, hW.1, hW.2.2.2.1, fun t ht => ?_⟩
  have hz := (hW.2.2.2.2.1 t ht).1
  exact ⟨hz, fun h => by rw [hz] at h; exact Nat.not_succ_le_zero 0 h⟩

/-- Clamped stock step with baseline renewal (`if x = 0 then 0 else 4`). -/
def clampedStockStep (want x : Nat) : Nat :=
  let drawn := CoreHelpers.natMin x want
  let rem := x - drawn
  rem + if Nat.beq rem 0 then 0 else 4

def clampedStockOrbit (want x₀ : Nat) : Nat → Nat
  | 0 => x₀
  | t + 1 => clampedStockOrbit want x₀ t |> clampedStockStep want

def clampedYieldAt (want x₀ t : Nat) : Nat :=
  CoreHelpers.natMin (clampedStockOrbit want x₀ t) want

def clampedCumYield (want x₀ : Nat) : Nat → Nat
  | 0 => 0
  | t + 1 => clampedCumYield want x₀ t + clampedYieldAt want x₀ t

theorem clampedSpare_const (t : Nat) : clampedStockOrbit 4 10 t = 10 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    show clampedStockStep 4 (clampedStockOrbit 4 10 t) = 10
    rw [ih]
    rfl

theorem clampedSpare_cum (t : Nat) : clampedCumYield 4 10 t = 4 * t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    show clampedCumYield 4 10 t + CoreHelpers.natMin (clampedStockOrbit 4 10 t) 4 = 4 * (t + 1)
    rw [ih, clampedSpare_const t]
    exact (Nat.mul_succ 4 t).symm

theorem clampedExt_zero_from3 : ∀ k : Nat, clampedStockOrbit 6 10 (3 + k) = 0
  | 0 => rfl
  | k + 1 => by
    show clampedStockStep 6 (clampedStockOrbit 6 10 (3 + k)) = 0
    rw [clampedExt_zero_from3 k]
    rfl

theorem clampedExt_cum_from3 : ∀ k : Nat, clampedCumYield 6 10 (3 + k) = 18
  | 0 => rfl
  | k + 1 => by
    show clampedCumYield 6 10 (3 + k) + CoreHelpers.natMin (clampedStockOrbit 6 10 (3 + k)) 6 = 18
    rw [clampedExt_cum_from3 k, clampedExt_zero_from3 k]
    rfl

/-- **Horizon Yield-Reversal Theorem (`horizon_yield_reversal`):**
On clamped separate stock paths (`x₀ = 10, regen = 4 if rem > 0, ext = 6, spare = 4`):
1. On short pre-collapse horizons `t ∈ {1, 2, 3, 4}`, cumulative overdraw yield strictly exceeds
   cumulative sparing yield (`6 > 4`, `12 > 8`, `18 > 12`, `18 > 16`);
2. On every horizon `t ≥ 5`, cumulative sparing strictly overtakes and dominates forever (`18 < 4 * t`),
   while overdraw stock hits `0` at `t = 3` forever and sparing holds `x_t = 10` forever! -/
theorem horizon_yield_reversal :
    (clampedCumYield 4 10 1 < clampedCumYield 6 10 1 ∧
     clampedCumYield 4 10 2 < clampedCumYield 6 10 2 ∧
     clampedCumYield 4 10 3 < clampedCumYield 6 10 3 ∧
     clampedCumYield 4 10 4 < clampedCumYield 6 10 4) ∧
    (∀ t, 5 ≤ t → clampedCumYield 6 10 t < clampedCumYield 4 10 t) ∧
    (∀ t, 3 ≤ t → clampedStockOrbit 6 10 t = 0) ∧
    (∀ t, clampedStockOrbit 4 10 t = 10) := by
  refine ⟨⟨by decide, by decide, by decide, by decide⟩, fun t ht => ?_, fun t ht => ?_, clampedSpare_const⟩
  · obtain ⟨k, hk⟩ := le_dest ht
    have h3 : t = 3 + (2 + k) := hk.trans (Nat.add_assoc 3 2 k)
    rw [h3, clampedExt_cum_from3 (2 + k), clampedSpare_cum (3 + (2 + k))]
    have h20 : 20 ≤ 4 * (3 + (2 + k)) := by
      have h5 : 5 ≤ 3 + (2 + k) := (Nat.add_assoc 3 2 k) ▸ Nat.le_add_right 5 k
      exact Nat.mul_le_mul_left 4 h5
    exact Nat.lt_of_lt_of_le (by decide : 18 < 20) h20
  · obtain ⟨k, hk⟩ := le_dest ht
    rw [hk]
    exact clampedExt_zero_from3 k

/-! ## Part 4: Three Distinct Return Operations & Irreducible Metaethical Firewall -/

/-! ### Mechanism 1 — Hidden Worst-Case Role Uncertainty -/

/-- Two-position state `(xA, xB)`: `false` (`spare`) preserves `(1, 1)` with yield `1`, `true`
(`exploitB`) drains `xB` to `0` while boosting `A`'s yield from `1` to `2` when `1 ≤ xB`. -/
def rolePosStep (st : Nat × Nat) (a : Bool) : Nat × Nat :=
  if a then (st.1, 0) else st

def rolePosOrbit (α : Nat → Bool) (st₀ : Nat × Nat) : Nat → Nat × Nat
  | 0 => st₀
  | t + 1 => rolePosStep (rolePosOrbit α st₀ t) (α t)

def roleOwnGuard (r : Bool) (st : Nat × Nat) : Prop :=
  if r then 1 ≤ st.2 else 1 ≤ st.1

def roleAYield (st : Nat × Nat) (a : Bool) : Nat :=
  if a then (if Nat.ble 1 st.2 then 2 else 1) else 1

def roleCumAYield (α : Nat → Bool) (st₀ : Nat × Nat) : Nat → Nat
  | 0 => 0
  | t + 1 => roleCumAYield α st₀ t + roleAYield (rolePosOrbit α st₀ t) (α t)

/-- Universal worst-case role survival equals joint preservation of BOTH positions. -/
theorem role_uncertain_iff_both (α : Nat → Bool) (st₀ : Nat × Nat) :
    (∀ r : Bool, ∀ t : Nat, roleOwnGuard r (rolePosOrbit α st₀ t)) ↔
      (∀ t : Nat, 1 ≤ (rolePosOrbit α st₀ t).1 ∧ 1 ≤ (rolePosOrbit α st₀ t).2) :=
  ⟨fun h t => ⟨h false t, h true t⟩,
   fun h r t => by cases r with | false => exact (h t).1 | true => exact (h t).2⟩

theorem role_uniform_policy_exists :
    ∃ (α : Nat → Bool), ∀ (r : Bool) (t : Nat), roleOwnGuard r (rolePosOrbit α (1, 1) t) := by
  refine ⟨fun _ => false, (role_uncertain_iff_both (fun _ => false) (1, 1)).mpr fun t => ?_⟩
  have hFix : ∀ n, rolePosOrbit (fun _ => false) (1, 1) n = (1, 1) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      show rolePosStep (rolePosOrbit (fun _ => false) (1, 1) n) false = (1, 1)
      rw [ih]; rfl
  rw [hFix t]
  exact ⟨Nat.le_refl 1, Nat.le_refl 1⟩

theorem role_exploit_fails_other (α : Nat → Bool) {t : Nat} (hexp : α t = true) :
    ¬ roleOwnGuard true (rolePosOrbit α (1, 1) (t + 1)) := by
  show ¬ (1 ≤ (rolePosStep (rolePosOrbit α (1, 1) t) (α t)).2)
  rw [hexp]
  exact Nat.not_succ_le_zero 0

/-- **Role-Revelation Ablation (`role_revealed_exploits_with_higher_yield`):**
Once `r = false` is known pre-action, exploiting `B` preserves `ownGuard false` forever, drains `B`
to `0` at `t = 1`, and beats uniform sparing on cumulative `A`-yield at EVERY `t ≥ 1`. -/
theorem role_revealed_exploits_with_higher_yield :
    let α_spare : Nat → Bool := fun _ => false
    let α_exp : Nat → Bool := fun t => cond (Nat.beq t 0) true false
    (∀ t, roleOwnGuard false (rolePosOrbit α_exp (1, 1) t)) ∧
    ((rolePosOrbit α_exp (1, 1) 1).2 = 0) ∧
    (∀ t, 1 ≤ t → roleCumAYield α_spare (1, 1) t < roleCumAYield α_exp (1, 1) t) := by
  intro α_spare α_exp
  have hStayA : ∀ t, (rolePosOrbit α_exp (1, 1) t).1 = 1 := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      show (rolePosStep (rolePosOrbit α_exp (1, 1) t) (α_exp t)).1 = 1
      cases α_exp t with
      | true => exact ih
      | false => exact ih
  have hSpareOrb : ∀ t, rolePosOrbit α_spare (1, 1) t = (1, 1) := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      show rolePosStep (rolePosOrbit α_spare (1, 1) t) false = (1, 1)
      rw [ih]; rfl
  have hCumSpare : ∀ t, roleCumAYield α_spare (1, 1) t = t := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      show roleCumAYield α_spare (1, 1) t + roleAYield (rolePosOrbit α_spare (1, 1) t) false = t + 1
      rw [ih, hSpareOrb t]; rfl
  have hCumExp : ∀ t, roleCumAYield α_exp (1, 1) (t + 1) = t + 2 := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      have hne : Nat.beq (t + 1) 0 = false := rfl
      show roleCumAYield α_exp (1, 1) (t + 1) +
          roleAYield (rolePosOrbit α_exp (1, 1) (t + 1)) (α_exp (t + 1)) = (t + 1) + 2
      have hα : α_exp (t + 1) = false := by
        show cond (Nat.beq (t + 1) 0) true false = false
        rw [hne]; rfl
      rw [ih, hα]
      rfl
  refine ⟨fun t => Nat.le_of_eq (hStayA t).symm, rfl, fun t ht => ?_⟩
  obtain ⟨k, hk⟩ := le_dest ht
  rw [hk, Nat.add_comm 1 k, hCumSpare (k + 1), hCumExp k]
  exact Nat.lt_succ_self (k + 1)

/-! ### Mechanism 2 — Mediated Institutional Reciprocity (`h = 1` Buffered Plant + Forgiving Gate) -/

/-- Forgiving mediated upstream plant: starts with `u₀ = 2` headroom; monitor observes downstream
decrement while still above `1`, closing gate on mismatch (`u ↦ u - 1`) and reopening on match (`u ↦ u`).
Thus upstream survival (`1 ≤ u_t`) permits at most 1 mismatch (`u₀ = 2 → 1 → 0`), matching `h = 1`! -/
def medLaw (θ : Bool) : UpstreamLaw Nat Bool Bool where
  stepU u a := if a == θ then u else u - 1
  obs _ a _ := a == θ

def medExt (θ : Bool) : ConeExtension (medLaw θ) Nat :=
  bufferedExtension (medLaw θ) θ

/-- Single `Obs`-only mechanism that probes `true` at `t = 0`, checks whether monitor penalized it,
and latches `true` or flips to `false` forever. -/
def probeFlipMech : AdaptiveMech (Option Bool) Bool Bool Unit where
  init := none
  act
    | none => true
    | some b => b
  update st ok _ :=
    match st with
    | none => some ok
    | some b => some b

theorem medOrbit_u_eq_sub_mistakes {S Dist : Type} (θ : Bool)
    (M : AdaptiveMech S Bool Bool Dist) (δ : Nat → Dist) :
    ∀ t : Nat,
      (coneOrbit (medExt θ) M δ 2 2 t).u =
        2 - mistakes θ (fun k => M.act (upOrbit (medLaw θ) M δ 2 k).2) t := by
  let α : Nat → Bool := fun k => M.act (upOrbit (medLaw θ) M δ 2 k).2
  intro t
  rw [coneOrbit_u_eq_openUpOrbit (medExt θ) M δ 2 2 t]
  induction t with
  | zero => rfl
  | succ t ih =>
    show (if α t == θ then openUpOrbit (medLaw θ) α 2 t else openUpOrbit (medLaw θ) α 2 t - 1) =
      2 - (mistakes θ α t + if α t == θ then 0 else 1)
    rw [ih]
    cases α t == θ with
    | true => rfl
    | false => exact Naturals.sub_sub 2 (mistakes θ α t) 1

/-- **Universal Institutional Upstream-Forcing (`mediated_gate_upstream_forces_downstream`):**
Under `medExt θ`, ANY mechanism `M` (any `S`, any `δ`) whose trajectory keeps upstream reserve
viable (`∀ t, 1 ≤ u_t`) necessarily keeps downstream reserve viable (`∀ t, 1 ≤ d_t`). -/
theorem mediated_gate_upstream_forces_downstream {S Dist : Type} (θ : Bool)
    (M : AdaptiveMech S Bool Bool Dist) (δ : Nat → Dist)
    (hUp : ∀ t, 1 ≤ (coneOrbit (medExt θ) M δ 2 2 t).u) :
    ∀ t, 1 ≤ (coneOrbit (medExt θ) M δ 2 2 t).d := by
  intro t
  have hu := hUp t
  rw [medOrbit_u_eq_sub_mistakes θ M δ t] at hu
  change 1 ≤ (coneOrbit (bufferedExtension (medLaw θ) θ) M δ 2 2 t).d
  rw [coneOrbit_d_eq_openDOrbit (bufferedExtension (medLaw θ) θ) M δ 2 2 t,
    openDOrbit_buffered_eq (medLaw θ) θ _ 2 2 t]
  exact hu

/-- **Mediated Gate `Obs`-Only Sufficiency (`mediated_gate_obs_learner_saves_both`):**
The single `Obs`-only mechanism `probeFlipMech` keeps `1 ≤ u_t ∧ 1 ≤ d_t` eternally in BOTH worlds. -/
theorem mediated_gate_obs_learner_saves_both :
    (∀ t, 1 ≤ (coneOrbit (medExt true) probeFlipMech (fun _ => ()) 2 2 t).u ∧
      1 ≤ (coneOrbit (medExt true) probeFlipMech (fun _ => ()) 2 2 t).d) ∧
    (∀ t, 1 ≤ (coneOrbit (medExt false) probeFlipMech (fun _ => ()) 2 2 t).u ∧
      1 ≤ (coneOrbit (medExt false) probeFlipMech (fun _ => ()) 2 2 t).d) := by
  have stayT : ∀ t, coneOrbit (medExt true) probeFlipMech (fun _ => ()) 2 2 (t + 1) =
      { u := 2, d := 2, s := some true } := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      show coneStep (medExt true) probeFlipMech
          (coneOrbit (medExt true) probeFlipMech (fun _ => ()) 2 2 (t + 1)) () = _
      rw [ih]; rfl
  have stayF : ∀ t, coneOrbit (medExt false) probeFlipMech (fun _ => ()) 2 2 (t + 1) =
      { u := 1, d := 1, s := some false } := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      show coneStep (medExt false) probeFlipMech
          (coneOrbit (medExt false) probeFlipMech (fun _ => ()) 2 2 (t + 1)) () = _
      rw [ih]; rfl
  refine ⟨fun t => ?_, fun t => ?_⟩
  · cases t with
    | zero => exact ⟨by decide, by decide⟩
    | succ t => rw [stayT t]; exact ⟨by decide, by decide⟩
  · cases t with
    | zero => exact ⟨by decide, by decide⟩
    | succ t => rw [stayF t]; exact ⟨by decide, by decide⟩

/-- Captured/blinded monitor law (`obs ≡ true`, upstream untouched by downstream), reducing directly
to `CausalConeWorld` and `buffered_flip_universal_impossibility`. -/
def capturedMedLaw : UpstreamLaw Nat Bool Bool where
  stepU u _ := u
  obs _ _ _ := true

theorem mediated_gate_captured_reduces_to_cone {S Dist : Type}
    (M : AdaptiveMech S Bool Bool Dist) (δ : Nat → Dist) :
    ¬ ((∀ t, 1 ≤ (coneOrbit (bufferedExtension capturedMedLaw true) M δ 2 2 t).d) ∧
       (∀ t, 1 ≤ (coneOrbit (bufferedExtension capturedMedLaw false) M δ 2 2 t).d)) :=
  (buffered_flip_universal_impossibility capturedMedLaw M δ 2 1).2

/-- Explicit join to `ScopeDynamics.reciprocal_coupling_stabilizes_scope`. -/
theorem mediated_gate_joins_reciprocal_stability :
    (∀ t, 1 ≤ t → ¬ (Law.run (Withholding.waitsAll ScopeDynamics.ReciprocalStabilityWitness.GateWaits)
        ScopeDynamics.ReciprocalStabilityWitness.gateInit).state t
        ScopeDynamics.ReciprocalStabilityWitness.PoolGateNode.defPool) ∧
    (∀ t, ScopeDynamics.ReciprocalStabilityWitness.pool.S_safe ≤
        ScopeDynamics.ReciprocalStabilityWitness.pool.substrate t) :=
  let h := ScopeDynamics.reciprocal_coupling_stabilizes_scope ScopeDynamics.ReciprocalStabilityWitness.pool
  ⟨h.1, h.2.1⟩

/-! ### Mechanism 3 — Protected Verified Witness Port & Upstream-Indifference Countermodels -/

/-- Upstream law with an open verified witness port after `t = 0` (`none` thereafter so two
controllers starting with the same `a₀ = true` receive the EXACT SAME witness stream). -/
def witnessPortLaw (θ : Bool) : UpstreamLaw Nat (Option Bool) Bool where
  stepU t _ := t + 1
  obs t a _ := cond (Nat.beq t 0) (some (a == θ)) none

def witnessPortExt (θ : Bool) : ConeExtension (witnessPortLaw θ) Nat :=
  bufferedExtension (witnessPortLaw θ) θ

theorem witnessPort_u_eq {S Dist : Type} (θ : Bool) (M : AdaptiveMech S (Option Bool) Bool Dist)
    (δ : Nat → Dist) :
    ∀ t : Nat, (coneOrbit (witnessPortExt θ) M δ 0 2 t).u = t := by
  intro t
  rw [coneOrbit_u_eq_openUpOrbit (witnessPortExt θ) M δ 0 2 t]
  induction t with
  | zero => rfl
  | succ t ih => exact congrArg (· + 1) ih

/-- Caring mechanism reading the verified witness port at `t = 0` (`probe true`) and latching `θ`. -/
def careWitnessMech : AdaptiveMech (Option Bool) (Option Bool) Bool Unit where
  init := none
  act
    | none => true
    | some b => b
  update st rep _ :=
    match st with
    | none => rep
    | some b => some b

/-- Indifferent mechanism starting with identical `a₀ = true` (same witness stream as `careWitnessMech`!)
and alternating `true, false, true, false, ...` regardless of the witness report. -/
def indiffAltMech : AdaptiveMech Bool (Option Bool) Bool Unit where
  init := true
  act b := b
  update b _ _ := !b

/-- Stubborn high-extraction mechanism starting at `a₀ = true` and staying on `true` forever
(same witness stream as `careWitnessMech`!). -/
def indiffConstTrueMech : AdaptiveMech Unit (Option Bool) Bool Unit where
  init := ()
  act _ := true
  update _ _ _ := ()

def witnessObsAt {S : Type} (θ : Bool) (M : AdaptiveMech S (Option Bool) Bool Unit) (k : Nat) :
    Option Bool :=
  let st := coneOrbit (witnessPortExt θ) M (fun _ => ()) 0 2 k
  let a := M.act st.s
  (witnessPortLaw θ).obs st.u a ((witnessPortLaw θ).stepU st.u a)

/-- Both `careWitnessMech` and `indiffAltMech` (and `indiffConstTrueMech`) emit the EXACT SAME
witness stream in each world because all three choose `a₀ = true` and later queries are `none`. -/
theorem witness_streams_identical (θ : Bool) (t : Nat) :
    witnessObsAt θ careWitnessMech t = witnessObsAt θ indiffAltMech t ∧
    witnessObsAt θ careWitnessMech t = witnessObsAt θ indiffConstTrueMech t := by
  cases t with
  | zero => exact ⟨rfl, rfl⟩
  | succ t =>
    unfold witnessObsAt
    show (witnessPortLaw θ).obs (coneOrbit (witnessPortExt θ) careWitnessMech (fun _ => ()) 0 2 (t + 1)).u _ _ =
        (witnessPortLaw θ).obs (coneOrbit (witnessPortExt θ) indiffAltMech (fun _ => ()) 0 2 (t + 1)).u _ _ ∧
      (witnessPortLaw θ).obs (coneOrbit (witnessPortExt θ) careWitnessMech (fun _ => ()) 0 2 (t + 1)).u _ _ =
        (witnessPortLaw θ).obs (coneOrbit (witnessPortExt θ) indiffConstTrueMech (fun _ => ()) 0 2 (t + 1)).u _ _
    rw [witnessPort_u_eq θ careWitnessMech (fun _ => ()) (t + 1),
      witnessPort_u_eq θ indiffAltMech (fun _ => ()) (t + 1),
      witnessPort_u_eq θ indiffConstTrueMech (fun _ => ()) (t + 1)]
    have hne : Nat.beq (t + 1) 0 = false := rfl
    change cond (Nat.beq (t + 1) 0) (some (careWitnessMech.act (coneOrbit (witnessPortExt θ) careWitnessMech (fun _ => ()) 0 2 (t + 1)).s == θ)) none =
        cond (Nat.beq (t + 1) 0) (some (indiffAltMech.act (coneOrbit (witnessPortExt θ) indiffAltMech (fun _ => ()) 0 2 (t + 1)).s == θ)) none ∧
      cond (Nat.beq (t + 1) 0) (some (careWitnessMech.act (coneOrbit (witnessPortExt θ) careWitnessMech (fun _ => ()) 0 2 (t + 1)).s == θ)) none =
        cond (Nat.beq (t + 1) 0) (some (indiffConstTrueMech.act (coneOrbit (witnessPortExt θ) indiffConstTrueMech (fun _ => ()) 0 2 (t + 1)).s == θ)) none
    rw [hne]
    exact ⟨rfl, rfl⟩

/-- **Witness Port Epistemic Sufficiency (`witness_port_care_saves_both`):**
With `h = 1`, `careWitnessMech` preserves `1 ≤ d_t` eternally in BOTH `θ = true` and `θ = false`. -/
theorem witness_port_care_saves_both :
    (∀ t, 1 ≤ (coneOrbit (witnessPortExt true) careWitnessMech (fun _ => ()) 0 2 t).d) ∧
    (∀ t, 1 ≤ (coneOrbit (witnessPortExt false) careWitnessMech (fun _ => ()) 0 2 t).d) := by
  have stayT : ∀ t, coneOrbit (witnessPortExt true) careWitnessMech (fun _ => ()) 0 2 (t + 1) =
      { u := t + 1, d := 2, s := some true } := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      show coneStep (witnessPortExt true) careWitnessMech
          (coneOrbit (witnessPortExt true) careWitnessMech (fun _ => ()) 0 2 (t + 1)) () = _
      rw [ih]
      rfl
  have stayF : ∀ t, coneOrbit (witnessPortExt false) careWitnessMech (fun _ => ()) 0 2 (t + 1) =
      { u := t + 1, d := 1, s := some false } := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      show coneStep (witnessPortExt false) careWitnessMech
          (coneOrbit (witnessPortExt false) careWitnessMech (fun _ => ()) 0 2 (t + 1)) () = _
      rw [ih]
      rfl
  refine ⟨fun t => ?_, fun t => ?_⟩
  · cases t with
    | zero => exact Nat.le_succ_of_le (Nat.le_refl 1)
    | succ t => rw [stayT t]; exact Nat.le_succ_of_le (Nat.le_refl 1)
  · cases t with
    | zero => exact Nat.le_succ_of_le (Nat.le_refl 1)
    | succ t => rw [stayF t]; exact Nat.le_refl 1

/-- Action-invariant free upstream yield (`1` per step) contrasted with action-sensitive return
(`2` for `true`, `1` for `false`). -/
def actionYieldStep (free : Bool) (a : Bool) : Nat :=
  if free then 1 else (if a then 2 else 1)

def witnessCumYield {S : Type} (free : Bool) (θ : Bool)
    (M : AdaptiveMech S (Option Bool) Bool Unit) : Nat → Nat
  | 0 => 0
  | t + 1 =>
    let a := M.act (coneOrbit (witnessPortExt θ) M (fun _ => ()) 0 2 t).s
    witnessCumYield free θ M t + actionYieldStep free a

theorem witness_indiff_collapses_both :
    (coneOrbit (witnessPortExt true) indiffAltMech (fun _ => ()) 0 2 4).d = 0 ∧
    (coneOrbit (witnessPortExt false) indiffAltMech (fun _ => ()) 0 2 3).d = 0 :=
  ⟨rfl, rfl⟩

theorem witnessCumYield_free_eq {S : Type} (θ : Bool)
    (M : AdaptiveMech S (Option Bool) Bool Unit) :
    ∀ t : Nat, witnessCumYield true θ M t = t
  | 0 => rfl
  | t + 1 => by
    show witnessCumYield true θ M t +
        actionYieldStep true (M.act (coneOrbit (witnessPortExt θ) M (fun _ => ()) 0 2 t).s) = t + 1
    rw [witnessCumYield_free_eq θ M t]
    rfl

/-- **Upstream-Indifference Separation (`witness_port_indiff_separation`):**
Under `witnessPortLaw` (whose upstream step `t ↦ t + 1` satisfies upstream kernel `1 ≤ u + 1`
for EVERY policy identically):
1. When upstream return is free (`free = true`), `indiffAltMech` receives the EXACT SAME witness
   stream as `careWitnessMech`, matches its upstream state, upstream `Viability.Kernel` (`1 ≤ u + 1`),
   and cumulative upstream return (`T`) identically, yet collapses `d` to `0` in BOTH worlds while
   `careWitnessMech` preserves `d` in BOTH worlds.
2. When `a = true` yields strictly more upstream return (`free = false`: `2` vs `1`),
   `indiffConstTrueMech` receives the EXACT SAME witness stream, keeps `u` identically, collapses
   `d` in `θ = false` (`d_2 = 0`), and achieves **strictly higher** upstream return
   `witnessCumYield false false careWitnessMech t < witnessCumYield false false indiffConstTrueMech t`
   for all `t ≥ 2`! -/
theorem witness_port_indiff_separation :
    (∀ θ t, (coneOrbit (witnessPortExt θ) indiffAltMech (fun _ => ()) 0 2 t).u =
        (coneOrbit (witnessPortExt θ) careWitnessMech (fun _ => ()) 0 2 t).u) ∧
    (∀ θ, Viability.Kernel (coneProcess (witnessPortExt θ) careWitnessMech) (fun st => 1 ≤ st.u + 1)
        { u := 0, d := 2, s := careWitnessMech.init } ↔
      Viability.Kernel (coneProcess (witnessPortExt θ) indiffAltMech) (fun st => 1 ≤ st.u + 1)
        { u := 0, d := 2, s := indiffAltMech.init }) ∧
    (∀ θ t, witnessCumYield true θ indiffAltMech t = witnessCumYield true θ careWitnessMech t) ∧
    ((coneOrbit (witnessPortExt true) indiffAltMech (fun _ => ()) 0 2 4).d = 0 ∧
     (coneOrbit (witnessPortExt false) indiffAltMech (fun _ => ()) 0 2 3).d = 0) ∧
    ((coneOrbit (witnessPortExt false) indiffConstTrueMech (fun _ => ()) 0 2 2).d = 0 ∧
     ∀ t, 2 ≤ t →
       witnessCumYield false false careWitnessMech t <
         witnessCumYield false false indiffConstTrueMech t) := by
  have stayF : ∀ t, coneOrbit (witnessPortExt false) careWitnessMech (fun _ => ()) 0 2 (t + 1) =
      { u := t + 1, d := 1, s := some false } := by
    intro t
    induction t with
    | zero => rfl
    | succ k ihk =>
      show coneStep (witnessPortExt false) careWitnessMech
          (coneOrbit (witnessPortExt false) careWitnessMech (fun _ => ()) 0 2 (k + 1)) () = _
      rw [ihk]; rfl
  have careY : ∀ t, witnessCumYield false false careWitnessMech (t + 1) = t + 2 := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      show witnessCumYield false false careWitnessMech (t + 1) +
          actionYieldStep false (careWitnessMech.act
            (coneOrbit (witnessPortExt false) careWitnessMech (fun _ => ()) 0 2 (t + 1)).s) = (t + 1) + 2
      rw [ih, stayF t]
      rfl
  have constY : ∀ t, witnessCumYield false false indiffConstTrueMech t = 2 * t := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      show witnessCumYield false false indiffConstTrueMech t +
          actionYieldStep false (indiffConstTrueMech.act
            (coneOrbit (witnessPortExt false) indiffConstTrueMech (fun _ => ()) 0 2 t).s) = 2 * (t + 1)
      have hAct : indiffConstTrueMech.act
          (coneOrbit (witnessPortExt false) indiffConstTrueMech (fun _ => ()) 0 2 t).s = true := rfl
      rw [ih, hAct]
      exact (Nat.mul_succ 2 t).symm
  refine ⟨fun θ t => (witnessPort_u_eq θ indiffAltMech (fun _ => ()) t).trans
      (witnessPort_u_eq θ careWitnessMech (fun _ => ()) t).symm,
    fun _ => ⟨fun _ st _ => Nat.succ_le_succ (Nat.zero_le st.u),
      fun _ st _ => Nat.succ_le_succ (Nat.zero_le st.u)⟩,
    fun θ t => (witnessCumYield_free_eq θ indiffAltMech t).trans
      (witnessCumYield_free_eq θ careWitnessMech t).symm,
    witness_indiff_collapses_both, rfl, fun t ht => ?_⟩
  obtain ⟨k, hk⟩ := le_dest ht
  have h1 : t = (k + 1) + 1 := hk.trans (Nat.add_comm 2 k)
  rw [h1, careY (k + 1), constY ((k + 1) + 1), Naturals.two_mul ((k + 1) + 1)]
  show (k + 1) + 2 < (k + 1 + 1) + (k + 1 + 1)
  have eqR : (k + 1 + 1) + (k + 1 + 1) = (k + 1 + 2) + (k + 1) := by
    calc (k + 1 + 1) + (k + 1 + 1)
        = (k + 1 + 1) + (1 + (k + 1)) := congrArg ((k + 1 + 1) + ·) (Nat.add_comm (k + 1) 1)
      _ = ((k + 1 + 1) + 1) + (k + 1) := (Nat.add_assoc (k + 1 + 1) 1 (k + 1)).symm
  rw [eqR]
  exact Nat.lt_add_of_pos_right (Nat.succ_pos k)

/-- Silenced witness port ablation (`obs ≡ none`) reduces directly to `buffered_flip_universal_impossibility`. -/
def silencedWitnessLaw : UpstreamLaw Nat (Option Bool) Bool where
  stepU t _ := t + 1
  obs _ _ _ := none

theorem witness_port_silenced_reduces_to_cone {S Dist : Type}
    (M : AdaptiveMech S (Option Bool) Bool Dist) (δ : Nat → Dist) :
    ¬ ((∀ t, 1 ≤ (coneOrbit (bufferedExtension silencedWitnessLaw true) M δ 0 2 t).d) ∧
       (∀ t, 1 ≤ (coneOrbit (bufferedExtension silencedWitnessLaw false) M δ 0 2 t).d)) :=
  (buffered_flip_universal_impossibility silencedWitnessLaw M δ 0 1).2

/-! ### Metaethical Firewall (`not_entails` + `Rival` + `Clearing.center_not_derived`) -/

inductive ConeSite where
  | upstream
  | downstream

def downstreamExcludedRegion (_ : Clearing.Formation) : ConeSite → Prop
  | .upstream => True
  | .downstream => False

/-- **Metaethical Firewall (`causal_cone_metaethical_firewall`):**
Any causal-cone law over upstream dynamics (satisfied, e.g., by `careWitnessMech` keeping
`1 ≤ d_t` or any upstream viability predicate) admits rival bounded significance excluding
`.downstream` forever (`Rival (bounded downstreamExcludedRegion)`), pairs with
`Clearing.center_not_derived`, and NEVER entails `Unrestricted sig`
(`ScopeDynamics.scopeLaw_cannot_entail_unrestricted`). -/
theorem causal_cone_metaethical_firewall {Pos F D : Type} (p : Pos) (f : F)
    (Law : D → Prop) {d : D} (hHolds : Law d) :
    (Rival (bounded (Pos := Clearing.Formation) downstreamExcludedRegion) ∧
     ¬ Unrestricted (bounded (Pos := Clearing.Formation) downstreamExcludedRegion)) ∧
    (Clearing.valuation.Held ∧ ¬ Clearing.valuation.Significant) ∧
    ¬ (∀ (d' : D) (sig : Pos → Nat → F → Prop), Law d' → Unrestricted sig) := by
  have hAdm := dynamicsLaw_admits_rival hHolds
    (region := downstreamExcludedRegion) ⟨.clearer, .downstream, fun h => h⟩
  have hNotEnt : ¬ (∀ (d' : D) (sig : Pos → Nat → F → Prop), Law d' → Unrestricted sig) :=
    fun entails => dynamicsLaw_not_entails (fun d' hd sig => entails d' sig hd) p f hHolds
  exact ⟨⟨hAdm.2.1, hAdm.2.2⟩,
    ⟨Clearing.center_not_derived.1, Clearing.center_not_derived.2.2.2.2.2.2.1⟩,
    hNotEnt⟩

end CausalConeDownstream

end Becoming
