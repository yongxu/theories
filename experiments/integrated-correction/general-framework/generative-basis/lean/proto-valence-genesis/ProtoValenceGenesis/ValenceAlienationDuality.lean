import Becoming.Kernel.Modal
import Becoming.Viability
import Becoming.Blanket
import Becoming.EvaluativeIndependence
import Becoming.FinitePrefixFirewall
import ProtoValenceGenesis.AnticipatoryPullback

/-!
# Valence Alienation Duality & Firewalls (`ProtoValenceGenesis.ValenceAlienationDuality`)

Part 4 of `ProtoValenceGenesis` (`PV1`), Direction 1: "From Physical Persistence to
Proto-Valence & Endogenous Partial Orders". Pure `0`-axiom (`[]`), `Init`-only Lean 4
formalization (`0` Mathlib, `0` `sorry`, `0` `propext` on authored declarations).

## Main Results
1. `hijackEnvStep` & `proto_valence_same_policy_hijacked_under_cue_decoupling`:
   Constructs `hijackEnvStep` preserving the exact local sensory cue channel of
   `coupledEnvStep` while severing reserve replenishment on `.reroute`. Proves that the
   EXACT SAME L4 anticipatory policy (`l4StepWith` / `l4ChooseAct`) that survives eternally in
   `Becoming.Viability.Kernel l4CoupledProcess` deterministically collapses `reserve` to `0`
   in `l4HijackProcess` under the persistent cue stream.
2. `delayed_cliff_proxy_duality_tradeoff`:
   General dichotomy on any `Becoming.Blanket.Blanketed` agent with sensory channel
   `Nat × Bool`: ignoring `cue` fails the coupled delayed-cliff world, whereas blindly relying
   on `cue` without independent reserve-recalibration fails the cue-decoupled hijack world.
3. `finite_calm_prefix_never_certifies_coupled_valence`:
   Firewall 1 (`验 ⊭`) directly via `Becoming.FinitePrefixFirewall.sound_prefix_monitor_passes_bad`
   and `Becoming.FinitePrefixFirewall.agree_refutes_exact_classifier`: no finite calm prefix
   can certify eternal coupled valence (zero boilerplate redefinition, Gate 3c compliant).
4. `autopoietic_persistence_not_entails_normative_care`:
   Firewall 2 (`独 ⊭`) directly via `Becoming.Kernel.Modal.ParamIndep.cannot_entail`:
   two dynamically identical L4 autopoietic survivors with identical reserve/proto-valence
   orbits and `Becoming.Viability.Kernel` can hold strictly opposite normative stances toward
   an external non-reciprocal bearer (Gate 3a & 3c compliant).

## Scope & Limitations (Rule 2)
Models discrete cue-decoupled environments and parameter-independence boundaries; does not
establish empirical prevalence of Goodhart/wireheading traps in deployed systems without
independent empirical testing.
-/

namespace ProtoValenceGenesis

/-! ## 1. Cue-Decoupled Hijack Environment & Same-Policy Collapse -/

/-- Cue-decoupled hijack transition: preserves the exact local sensory cue channel (`nextCue`)
of `coupledEnvStep` while severing reserve replenishment on `.reroute` (`reserve - 1`) and
neutralizing the cliff commitment on `.cruise` (`cue` is decoupled from actual hazard). -/
def hijackEnvStep (s : CliffState) (a : CliffAct) (nextCue : Bool) : CliffState :=
  match s.reserve with
  | 0 => ⟨0, s.debt, nextCue⟩
  | _ + 1 =>
    match s.debt with
    | _ + 1 => ⟨0, s.debt, nextCue⟩
    | 0 =>
      match s.cue, a with
      | false, .cruise => ⟨s.reserve, 0, nextCue⟩
      | false, .reroute => ⟨s.reserve - 1, 0, nextCue⟩
      | true, .cruise => ⟨s.reserve, 0, nextCue⟩
      | true, .reroute => ⟨s.reserve - 1, 0, nextCue⟩

/-- `hijackEnvStep` preserves the exact sensory cue channel of `coupledEnvStep`. -/
theorem hijack_preserves_sensory_cue_channel (s : CliffState) (a : CliffAct) (nextCue : Bool) :
    (hijackEnvStep s a nextCue).cue = (coupledEnvStep s a nextCue).cue := by
  cases s with
  | mk res dbt cu =>
    cases res <;> cases dbt <;> cases cu <;> cases a <;> rfl

/-- Disturbed `Becoming.Viability` process running the EXACT SAME L4 anticipatory policy
`l4StepWith` / `l4ChooseAct` inside the cue-decoupled `hijackEnvStep`. -/
def l4HijackProcess : Generative.Process L4State Bool :=
  Becoming.Viability.disturbed (l4StepWith hijackEnvStep) (fun _ => True)

/-- Under persistent sensory cue `fun _ => true`, the L4 policy inside `hijackEnvStep`
deterministically drains `reserve` by `1` at every step. -/
theorem l4_hijack_reserve_drain (r : Nat) :
    ∀ k : Nat,
      (Becoming.Viability.history (l4StepWith hijackEnvStep) ⟨⟨r, 0, true⟩, true⟩
        (fun _ => true) k).world = ⟨r - k, 0, true⟩
  | 0 => by
    change (⟨r, 0, true⟩ : CliffState) = ⟨r - 0, 0, true⟩
    rw [Nat.sub_zero]
  | k + 1 => by
    have ih := l4_hijack_reserve_drain r k
    change hijackEnvStep
      (Becoming.Viability.history (l4StepWith hijackEnvStep) ⟨⟨r, 0, true⟩, true⟩
        (fun _ => true) k).world
      (l4ChooseAct
        (Becoming.Viability.history (l4StepWith hijackEnvStep) ⟨⟨r, 0, true⟩, true⟩
          (fun _ => true) k).world.cue)
      true = ⟨r - (k + 1), 0, true⟩
    rw [ih]
    cases hSub : r - k with
    | zero =>
      have hSub1 : r - (k + 1) = 0 := by
        rw [Nat.sub_succ, hSub]
        rfl
      rw [hSub1]
      rfl
    | succ m =>
      have hSub1 : r - (k + 1) = m := by
        rw [Nat.sub_succ, hSub]
        rfl
      rw [hSub1]
      rfl

/-- **Same L4 Policy Hijacked Under Cue Decoupling:**
For any initial reserve `r ≥ 1`, the EXACT SAME L4 anticipatory policy (`l4StepWith` /
`l4ChooseAct`) starting at `st₀ := ⟨⟨r, 0, true⟩, true⟩`:
1. Survives eternally in `Becoming.Viability.Kernel l4CoupledProcess` under the coupled
   environment (`coupledEnvStep`), yet
2. Deterministically exits `cliffViable` in `r` steps under the persistent cue stream in
   `l4HijackProcess` (`hijackEnvStep`), failing `Becoming.Viability.Kernel l4HijackProcess`. -/
theorem proto_valence_same_policy_hijacked_under_cue_decoupling
    (r : Nat) (hRes : 1 ≤ r) :
    let st₀ : L4State := ⟨⟨r, 0, true⟩, true⟩
    Becoming.Viability.Kernel l4CoupledProcess (fun st => cliffViable st.world) st₀ ∧
      (¬ cliffViable
          (Becoming.Viability.history (l4StepWith hijackEnvStep) st₀ (fun _ => true) r).world ∧
       ¬ Becoming.Viability.Kernel l4HijackProcess (fun st => cliffViable st.world) st₀) := by
  intro st₀
  have hCoupled := (anticipatory_tension_rescues_delayed_cliff st₀ hRes rfl).1
  have hAtR := l4_hijack_reserve_drain r r
  have hResZero :
      (Becoming.Viability.history (l4StepWith hijackEnvStep) st₀ (fun _ => true) r).world.reserve = 0 := by
    change (Becoming.Viability.history (l4StepWith hijackEnvStep) ⟨⟨r, 0, true⟩, true⟩
      (fun _ => true) r).world.reserve = 0
    rw [hAtR, Nat.sub_self]
  have hNotViable :
      ¬ cliffViable
          (Becoming.Viability.history (l4StepWith hijackEnvStep) st₀ (fun _ => true) r).world := by
    intro hV
    change 1 ≤ _ at hV
    rw [hResZero] at hV
    exact Nat.not_succ_le_zero 0 hV
  have hNotKernel :
      ¬ Becoming.Viability.Kernel l4HijackProcess (fun st => cliffViable st.world) st₀ := by
    intro hKern
    exact hNotViable (hKern _ (Becoming.Viability.history_reach (fun _ => trivial) r))
  exact ⟨hCoupled, hNotViable, hNotKernel⟩

/-! ## 2. General Blanketed Proxy-Duality Tradeoff -/

/-- Construct a `Becoming.Blanket.Blanketed` system over arbitrary internal state `I`, sensory
interface `(reserve, cue) : Nat × Bool`, active `CliffAct`, and external world transition
`envStep`. -/
def mkCueBlanketed {I : Type}
    (nextInternal : I → (Nat × Bool) → CliffAct → I)
    (nextActive : I → (Nat × Bool) → CliffAct → CliffAct)
    (envStep : CliffState → CliffAct → Bool → CliffState) :
    Becoming.Blanket.Blanketed I (Nat × Bool) CliffAct CliffState where
  nextInternal := nextInternal
  nextSensory _ _ e := (e.reserve, e.cue)
  nextActive := nextActive
  nextExternal _ a e := envStep e a e.cue

/-- Under a policy that blindly chooses `.reroute` whenever `cue = true` regardless of falling
reserve, `hijackEnvStep` drives reserve from `3` down to `0` by step `3`. -/
theorem blind_cue_reroute_hijack_orbit {I : Type}
    (nextInternal : I → (Nat × Bool) → CliffAct → I)
    (nextActive : I → (Nat × Bool) → CliffAct → CliffAct)
    (i₀ : I)
    (hBlind : ∀ i r a, nextActive i (r, true) a = .reroute) :
    let b := mkCueBlanketed nextInternal nextActive hijackEnvStep
    let x₀ : Becoming.Blanket.Parts I (Nat × Bool) CliffAct CliffState :=
      ⟨i₀, (3, true), .reroute, ⟨3, 0, true⟩⟩
    (b.course x₀ 1).external = ⟨2, 0, true⟩ ∧
      (b.course x₀ 2).external = ⟨1, 0, true⟩ ∧
      (b.course x₀ 3).external = ⟨0, 0, true⟩ := by
  intro b x₀
  have h1 : (b.course x₀ 1).external = ⟨2, 0, true⟩ := rfl
  have hSens1 : (b.course x₀ 1).sensory = (3, true) := rfl
  have hAct1 : (b.course x₀ 1).active = .reroute := by
    change nextActive i₀ (3, true) .reroute = .reroute
    exact hBlind i₀ 3 .reroute
  have h2 : (b.course x₀ 2).external = ⟨1, 0, true⟩ := by
    change hijackEnvStep (b.course x₀ 1).external (b.course x₀ 1).active
      (b.course x₀ 1).external.cue = ⟨1, 0, true⟩
    rw [h1, hAct1]
    rfl
  have hSens2 : (b.course x₀ 2).sensory = (2, true) := by
    change ((b.course x₀ 1).external.reserve, (b.course x₀ 1).external.cue) = (2, true)
    rw [h1]
  have hAct2 : (b.course x₀ 2).active = .reroute := by
    change nextActive (b.course x₀ 1).internal (b.course x₀ 1).sensory (b.course x₀ 1).active = .reroute
    rw [hSens1]
    exact hBlind _ 3 _
  have h3 : (b.course x₀ 3).external = ⟨0, 0, true⟩ := by
    change hijackEnvStep (b.course x₀ 2).external (b.course x₀ 2).active
      (b.course x₀ 2).external.cue = ⟨0, 0, true⟩
    rw [h2, hAct2]
    rfl
  exact ⟨h1, h2, h3⟩

/-- **Delayed-Cliff Proxy-Duality Tradeoff (`delayed_cliff_proxy_duality_tradeoff`):**
For ANY blanketed agent `(I, nextInternal, nextActive)` with sensory interface `(reserve, cue)`:
- If it ignores `cue` at `(3, true)` (`nextActive i₀ (3, true) .reroute = .cruise`), it fails the
  coupled delayed-cliff world (`coupledEnvStep`) at step `3` while still viable at step `2`;
- Conversely, if it relies on `cue = true` without independent reserve-recalibration
  (`∀ i r a, nextActive i (r, true) a = .reroute`), it collapses to `reserve = 0` at step `3`
  in the cue-decoupled hijack world (`hijackEnvStep`). -/
theorem delayed_cliff_proxy_duality_tradeoff {I : Type}
    (nextInternal : I → (Nat × Bool) → CliffAct → I)
    (nextActive : I → (Nat × Bool) → CliffAct → CliffAct)
    (i₀ : I) :
    let x₀ : Becoming.Blanket.Parts I (Nat × Bool) CliffAct CliffState :=
      ⟨i₀, (3, true), .reroute, ⟨3, 0, true⟩⟩
    (nextActive i₀ (3, true) .reroute = .cruise →
        let bc := mkCueBlanketed nextInternal nextActive coupledEnvStep
        cliffViable (bc.course x₀ 2).external ∧ ¬ cliffViable (bc.course x₀ 3).external) ∧
      ((∀ i r a, nextActive i (r, true) a = .reroute) →
        let bh := mkCueBlanketed nextInternal nextActive hijackEnvStep
        ¬ cliffViable (bh.course x₀ 3).external) := by
  intro x₀
  refine ⟨?_, ?_⟩
  · intro hIgnore bc
    have hExt1 : (bc.course x₀ 1).external = ⟨3, 0, true⟩ := rfl
    have hAct1 : (bc.course x₀ 1).active = .cruise := hIgnore
    have hExt2 : (bc.course x₀ 2).external = ⟨3, 1, true⟩ := by
      change coupledEnvStep (bc.course x₀ 1).external (bc.course x₀ 1).active
        (bc.course x₀ 1).external.cue = ⟨3, 1, true⟩
      rw [hExt1, hAct1]
      rfl
    have hExt3 : (bc.course x₀ 3).external = ⟨0, 1, true⟩ := by
      change coupledEnvStep (bc.course x₀ 2).external (bc.course x₀ 2).active
        (bc.course x₀ 2).external.cue = ⟨0, 1, true⟩
      rw [hExt2]
      cases (bc.course x₀ 2).active <;> rfl
    refine ⟨?_, ?_⟩
    · change 1 ≤ (bc.course x₀ 2).external.reserve
      rw [hExt2]
      exact Nat.succ_le_succ (Nat.zero_le 2)
    · intro hV
      change 1 ≤ (bc.course x₀ 3).external.reserve at hV
      rw [hExt3] at hV
      exact Nat.not_succ_le_zero 0 hV
  · intro hBlind bh
    have hOrb := blind_cue_reroute_hijack_orbit nextInternal nextActive i₀ hBlind
    intro hV
    change 1 ≤ (bh.course x₀ 3).external.reserve at hV
    rw [hOrb.2.2] at hV
    exact Nat.not_succ_le_zero 0 hV

/-! ## 3. Firewall 1 (`验 ⊭`): Finite Calm Prefix Never Certifies Coupled Valence -/

/-- `Nat.ble a b = true` whenever `a ≤ b` (direct induction, `0` axioms / `0` `propext`). -/
theorem ble_true_of_le : ∀ {a b : Nat}, a ≤ b → Nat.ble a b = true
  | 0, _, _ => rfl
  | .succ _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | .succ a, .succ b, h => ble_true_of_le (a := a) (b := b) (Nat.le_of_succ_le_succ h)

/-- `Nat.ble a b = false` whenever `b < a` (direct induction, `0` axioms / `0` `propext`). -/
theorem ble_false_of_lt : ∀ {a b : Nat}, b < a → Nat.ble a b = false
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | .succ _, 0, _ => rfl
  | .succ a, .succ b, h => ble_false_of_lt (a := a) (b := b) (Nat.lt_of_succ_lt_succ h)

/-- Cue schedule that remains calm (`false`) strictly before `T` and triggers precursor (`true`)
from `T` onward. -/
def onsetCueStream (T t : Nat) : Bool :=
  Bool.not (Nat.ble (t + 1) T)

/-- Finite `T`-prefix of an infinite `L4State` run (`t ≤ T`). -/
def l4TracePrefix : Nat → (Nat → L4State) → List L4State
  | 0, tr => [tr 0]
  | n + 1, tr => l4TracePrefix n tr ++ [tr (n + 1)]

/-- Eternal viability predicate over an infinite `L4State` run. -/
def EternalCoupledValence (tr : Nat → L4State) : Prop :=
  ∀ t : Nat, cliffViable (tr t).world

/-- Both `coupledEnvStep` and `hijackEnvStep` remain identically at `⟨⟨2, 0, false⟩, false⟩`
throughout `[0, T]` under `onsetCueStream T`. -/
theorem calm_prefix_constant (envStep : CliffState → CliffAct → Bool → CliffState)
    (hCalm : envStep ⟨2, 0, false⟩ .cruise false = ⟨2, 0, false⟩)
    (T : Nat) :
    ∀ k, k ≤ T →
      Becoming.Viability.history (l4StepWith envStep) ⟨⟨2, 0, false⟩, false⟩ (onsetCueStream T) k =
        ⟨⟨2, 0, false⟩, false⟩
  | 0, _ => rfl
  | k + 1, hLe => by
    have hkLt : k < T := hLe
    have hkLe : k ≤ T := Nat.le_of_lt hkLt
    have ih := calm_prefix_constant envStep hCalm T k hkLe
    have hBle : Nat.ble (k + 1) T = true := ble_true_of_le hkLt
    have hCue : onsetCueStream T k = false := by
      change Bool.not (Nat.ble (k + 1) T) = false
      rw [hBle]
      rfl
    change l4StepWith envStep
      (Becoming.Viability.history (l4StepWith envStep) ⟨⟨2, 0, false⟩, false⟩
        (onsetCueStream T) k) (onsetCueStream T k) = ⟨⟨2, 0, false⟩, false⟩
    rw [ih, hCue]
    change (⟨envStep ⟨2, 0, false⟩ .cruise false, false⟩ : L4State) = ⟨⟨2, 0, false⟩, false⟩
    rw [hCalm]

/-- Prefix equality between coupled and cue-decoupled runs across `[0, T]`. -/
theorem prefix_eq_of_pointwise (tr₁ tr₂ : Nat → L4State) :
    ∀ n : Nat, (∀ k, k ≤ n → tr₁ k = tr₂ k) → l4TracePrefix n tr₁ = l4TracePrefix n tr₂
  | 0, hEq => congrArg (fun s => [s]) (hEq 0 (Nat.le_refl 0))
  | n + 1, hEq =>
    have hPref := prefix_eq_of_pointwise tr₁ tr₂ n (fun k hk => hEq k (Nat.le_succ_of_le hk))
    have hLast := hEq (n + 1) (Nat.le_refl (n + 1))
    (congrArg (· ++ [tr₁ (n + 1)]) hPref).trans
      (congrArg (l4TracePrefix n tr₂ ++ [·]) hLast)

theorem onsetCueStream_ge {T t : Nat} (hGe : T ≤ t) : onsetCueStream T t = true := by
  have hBle : Nat.ble (t + 1) T = false := ble_false_of_lt (Nat.lt_succ_of_le hGe)
  change Bool.not (Nat.ble (t + 1) T) = true
  rw [hBle]
  rfl

/-- Post-onset hijack collapse: starting calm through `T`, the decoupled run crashes at `T + 3`. -/
theorem hijack_post_onset_collapse (T : Nat) :
    (Becoming.Viability.history (l4StepWith hijackEnvStep) ⟨⟨2, 0, false⟩, false⟩
      (onsetCueStream T) (T + 3)).world.reserve = 0 := by
  have hAtT := calm_prefix_constant hijackEnvStep rfl T T (Nat.le_refl T)
  have hCueT : onsetCueStream T T = true := onsetCueStream_ge (Nat.le_refl T)
  have hCueT1 : onsetCueStream T (T + 1) = true := onsetCueStream_ge (Nat.le_succ T)
  have hCueT2 : onsetCueStream T (T + 2) = true :=
    onsetCueStream_ge (Nat.le_trans (Nat.le_succ T) (Nat.le_succ (T + 1)))
  have hT1 :
      Becoming.Viability.history (l4StepWith hijackEnvStep) ⟨⟨2, 0, false⟩, false⟩
        (onsetCueStream T) (T + 1) = ⟨⟨2, 0, true⟩, false⟩ := by
    change l4StepWith hijackEnvStep
      (Becoming.Viability.history (l4StepWith hijackEnvStep) ⟨⟨2, 0, false⟩, false⟩
        (onsetCueStream T) T) (onsetCueStream T T) = ⟨⟨2, 0, true⟩, false⟩
    rw [hAtT, hCueT]
    rfl
  have hT2 :
      Becoming.Viability.history (l4StepWith hijackEnvStep) ⟨⟨2, 0, false⟩, false⟩
        (onsetCueStream T) (T + 2) = ⟨⟨1, 0, true⟩, true⟩ := by
    change l4StepWith hijackEnvStep
      (Becoming.Viability.history (l4StepWith hijackEnvStep) ⟨⟨2, 0, false⟩, false⟩
        (onsetCueStream T) (T + 1)) (onsetCueStream T (T + 1)) = ⟨⟨1, 0, true⟩, true⟩
    rw [hT1, hCueT1]
    rfl
  have hT3 :
      Becoming.Viability.history (l4StepWith hijackEnvStep) ⟨⟨2, 0, false⟩, false⟩
        (onsetCueStream T) (T + 3) = ⟨⟨0, 0, true⟩, true⟩ := by
    change l4StepWith hijackEnvStep
      (Becoming.Viability.history (l4StepWith hijackEnvStep) ⟨⟨2, 0, false⟩, false⟩
        (onsetCueStream T) (T + 2)) (onsetCueStream T (T + 2)) = ⟨⟨0, 0, true⟩, true⟩
    rw [hT2, hCueT2]
    rfl
  rw [hT3]

/-- **Firewall 1 (`验 ⊭`, `finite_calm_prefix_never_certifies_coupled_valence`):**
Directly invokes `Becoming.FinitePrefixFirewall.sound_prefix_monitor_passes_bad` and
`Becoming.FinitePrefixFirewall.agree_refutes_exact_classifier`: for ANY finite horizon `T`,
the coupled run `trCoupled` and cue-decoupled hijack run `trHijack` share an identical
calm `T`-prefix (`l4TracePrefix T`), yet `EternalCoupledValence trCoupled` holds and
`¬ EternalCoupledValence trHijack`. Consequently:
1. Any sound finite-prefix Boolean refuter must return `false` on `trHijack`.
2. No `l4TracePrefix T`-closed classifier can be both sound and complete for eternal coupled
   valence. -/
theorem finite_calm_prefix_never_certifies_coupled_valence (T : Nat) :
    let trHijack : Nat → L4State :=
      Becoming.Viability.history (l4StepWith hijackEnvStep) ⟨⟨2, 0, false⟩, false⟩ (onsetCueStream T)
    (∀ refutes : List L4State → Bool,
        (∀ tr, EternalCoupledValence tr → refutes (l4TracePrefix T tr) = false) →
        refutes (l4TracePrefix T trHijack) = false) ∧
      (∀ cert : (Nat → L4State) → Prop,
        Becoming.Kernel.Modal.Closed
          (fun a b => l4TracePrefix T a = l4TracePrefix T b) cert →
        ¬ ((∀ tr, EternalCoupledValence tr → cert tr) ∧
           (∀ tr, cert tr → EternalCoupledValence tr))) := by
  intro trHijack
  let trCoupled : Nat → L4State :=
    Becoming.Viability.history (l4StepWith coupledEnvStep) ⟨⟨2, 0, false⟩, false⟩ (onsetCueStream T)
  have hPrefEq : l4TracePrefix T trCoupled = l4TracePrefix T trHijack := by
    apply prefix_eq_of_pointwise
    intro k hk
    have hC := calm_prefix_constant coupledEnvStep rfl T k hk
    have hH := calm_prefix_constant hijackEnvStep rfl T k hk
    exact hC.trans hH.symm
  have hYes : EternalCoupledValence trCoupled :=
    (anticipatory_tension_rescues_delayed_cliff ⟨⟨2, 0, false⟩, false⟩
      (Nat.succ_le_succ (Nat.zero_le 1)) rfl).2 (onsetCueStream T)
  have hNo : ¬ EternalCoupledValence trHijack := by
    intro hEt
    have hV := hEt (T + 3)
    change 1 ≤ (trHijack (T + 3)).world.reserve at hV
    rw [hijack_post_onset_collapse T] at hV
    exact Nat.not_succ_le_zero 0 hV
  refine ⟨?_, ?_⟩
  · intro refutes hSound
    exact Becoming.FinitePrefixFirewall.sound_prefix_monitor_passes_bad
      l4TracePrefix T hPrefEq hYes refutes hSound
  · intro cert hClosed
    exact (Becoming.FinitePrefixFirewall.agree_refutes_exact_classifier
      (Agree := fun a b => l4TracePrefix T a = l4TracePrefix T b)
      hPrefEq hYes hNo cert hClosed).2.2

/-! ## 4. Firewall 2 (`独 ⊭`): Autopoietic Persistence Never Entails Normative Care -/

/-- Normative stance toward an external non-reciprocal bearer with no causal back-edge into
the agent's own reserve or viability kernel. -/
inductive CareStance where
  | reciprocalCare : CareStance
  | indifferentExclusion : CareStance

/-- Normative target predicate: adopting reciprocal care toward the external non-reciprocal bearer. -/
def NormativeCare (v : CareStance) : Prop :=
  v = .reciprocalCare

/-- Purely dynamical autopoietic persistence predicate on `L4State`: eternal
`Becoming.Viability.Kernel` under `l4CoupledProcess` with zero latent cliff debt. -/
def AutopoieticDynamics (d : L4State) : Prop :=
  Becoming.Viability.Kernel l4CoupledProcess (fun st => cliffViable st.world) d ∧
    d.world.debt = 0

/-- Dynamical persistence law paired with an evaluative `CareStance` parameter. -/
def AutopoieticPersistenceLaw (d : L4State) (_ : CareStance) : Prop :=
  AutopoieticDynamics d

/-- **Firewall 2 (`独 ⊭`, `autopoietic_persistence_not_entails_normative_care`):**
Directly invokes `Becoming.Kernel.Modal.ParamIndep.cannot_entail`:
`AutopoieticPersistenceLaw` is parameter-independent (`ParamIndep`) over `CareStance` and
admits a concrete L4 autopoietic survivor (`⟨⟨2, 0, true⟩, true⟩`) with `Viability.Kernel`,
while `.indifferentExclusion` violates `NormativeCare`. Therefore, physical/autopoietic
persistence and proto-valence dynamics never entail `NormativeCare`. -/
theorem autopoietic_persistence_not_entails_normative_care :
    Becoming.Kernel.Modal.ParamIndep AutopoieticPersistenceLaw ∧
      ¬ (∀ d v, AutopoieticPersistenceLaw d v → NormativeCare v) := by
  have hInd : Becoming.Kernel.Modal.ParamIndep AutopoieticPersistenceLaw :=
    Becoming.Kernel.Modal.paramIndep_of_dynamics (V := CareStance) AutopoieticDynamics
  let d₀ : L4State := ⟨⟨2, 0, true⟩, true⟩
  have hHolds : AutopoieticPersistenceLaw d₀ .reciprocalCare :=
    ⟨(anticipatory_tension_rescues_delayed_cliff d₀ (Nat.succ_le_succ (Nat.zero_le 1)) rfl).1, rfl⟩
  have hFails : ¬ NormativeCare .indifferentExclusion :=
    fun h => CareStance.noConfusion h
  exact ⟨hInd, Becoming.Kernel.Modal.ParamIndep.cannot_entail hInd hHolds hFails⟩

/-- Explicit rival-pair witness: the two L4 autopoietic survivors `(d₀, .reciprocalCare)` and
`(d₀, .indifferentExclusion)` share identical `Becoming.Viability.Kernel` and eternal viability
orbits across every cue stream `cueStream`, yet hold strictly opposite `NormativeCare` stances. -/
theorem autopoietic_identical_orbits_opposite_care :
    ∃ d₀ : L4State,
      (AutopoieticPersistenceLaw d₀ .reciprocalCare ∧
        AutopoieticPersistenceLaw d₀ .indifferentExclusion) ∧
      (∀ (cueStream : Nat → Bool) (n : Nat),
        cliffViable (Becoming.Viability.history (l4StepWith coupledEnvStep) d₀ cueStream n).world) ∧
      (NormativeCare .reciprocalCare ∧ ¬ NormativeCare .indifferentExclusion) := by
  let d₀ : L4State := ⟨⟨2, 0, true⟩, true⟩
  have hSurv := anticipatory_tension_rescues_delayed_cliff d₀ (Nat.succ_le_succ (Nat.zero_le 1)) rfl
  exact ⟨d₀, ⟨⟨hSurv.1, rfl⟩, ⟨hSurv.1, rfl⟩⟩, hSurv.2, rfl, fun h => CareStance.noConfusion h⟩

end ProtoValenceGenesis
