import CausalFlowPhysics.InternalEntropyProduction
import CausalFlowPhysics.DecoherenceAndClassicality
import CausalFlowPhysics.CurieWeissSSB
import Becoming.FinitePrefixFirewall
import Becoming.Continuity
import Becoming.Presence
import Becoming.Continuation

namespace CausalFlowPhysics

open QuantumOperatorLayer QuantumMultiBody LayerJoins Filter Becoming.FinitePrefixFirewall
open scoped Topology

abbrev ObsTrace := Nat → DensityState (Fin 2)

def prefixOf {α : Type*} (T : Nat) (tr : Nat → α) :=
  List.ofFn (fun k : Fin (T + 1) => tr k.val)

def switchAfter {α : Type*} (T : Nat) (before after : α) (t : Nat) :=
  if t ≤ T then before else after

theorem prefixOf_switchAfter {α : Type*} (T : Nat) (before after : α) :
    prefixOf T (fun _ => before) = prefixOf T (switchAfter T before after) := by
  unfold prefixOf
  congr 1
  funext k
  simp [switchAfter, Nat.le_of_lt_succ k.isLt]

/-- Compatibility with an isolated product preparation, not tomography of its hidden joint state:
the system starts maximally mixed and only local unitaries act on it. -/
def AlwaysProductIsolated (tr : ObsTrace) : Prop :=
  ∀ t, ∃ U : Matrix (Fin 2) (Fin 2) ℂ, ∃ hU : IsUnitary U,
    tr t = (unitaryKrausChannel U hU.1).applyDensity (DensityState.maxMixed (Fin 2))

noncomputable def bellReleaseTrace (T : Nat) : ObsTrace :=
  switchAfter T (partialTraceB_density bellPhiPlus) (partialTraceB_density
    ((unitaryKrausChannel bellDisentangleU bellDisentangleU_isUnitary.1).applyDensity bellPhiPlus))

theorem mixedTrace_isolated : AlwaysProductIsolated (fun _ => DensityState.maxMixed (Fin 2)) := by
  intro t
  refine ⟨1, isUnitary_one, DensityState.ext ?_⟩
  rw [show ((unitaryKrausChannel 1 isUnitary_one.1).applyDensity
    (DensityState.maxMixed (Fin 2))).mat = _ from unitaryKrausChannel_apply_eq ..]
  simp

theorem bellReleaseTrace_agrees (T : Nat) :
    prefixOf T (fun _ => DensityState.maxMixed (Fin 2)) = prefixOf T (bellReleaseTrace T) := by
  rw [bellReleaseTrace, bellPhiPlus_marginalS_eq_maxMixed]
  exact prefixOf_switchAfter ..

theorem bellReleaseTrace_not_isolated (T : Nat) : ¬ AlwaysProductIsolated (bellReleaseTrace T) := by
  intro h
  obtain ⟨U, hU, heq⟩ := h (T+1)
  have ent := (congrArg vonNeumannEnt heq).trans (vonNeumannEnt_unitary_invariant U hU _)
  simp only [bellReleaseTrace, switchAfter, Nat.not_succ_le_self, if_false,
    bellDisentangleU_maps_bellPhiPlus_to_ket00, ket00State, partialTraceB_kronecker,
    ket0State, vonNeumannEnt_pure, vonNeumannEnt_maxMixed,
    Fintype.card_fin, Nat.cast_ofNat] at ent
  exact (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne' ent.symm

theorem local_observation_prefix_cannot_certify_global_isolation (T : Nat) (cert : ObsTrace → Prop)
    (closed : Becoming.Kernel.Modal.Closed (fun a b => prefixOf T a = prefixOf T b) cert) :
    ¬ ((∀ tr, AlwaysProductIsolated tr → cert tr) ∧ (∀ tr, cert tr → AlwaysProductIsolated tr)) :=
  (agree_refutes_exact_classifier (Agree := fun a b => prefixOf T a = prefixOf T b) (bellReleaseTrace_agrees T) mixedTrace_isolated
    (bellReleaseTrace_not_isolated T) cert closed).2.2

theorem local_sound_monitor_passes_bell_release (T : Nat) (refutes : List (DensityState (Fin 2)) → Bool)
    (sound : ∀ tr, AlwaysProductIsolated tr → refutes (prefixOf T tr) = false) :
    refutes (prefixOf T (bellReleaseTrace T)) = false :=
  sound_prefix_monitor_passes_bad prefixOf T (bellReleaseTrace_agrees T) mixedTrace_isolated refutes sound

/-- Observation traces, not a stochastic switching-time claim: both readings are available
even in the one-spin finite system, as `cwMag 1 1` and `cwMag 1 0`. -/
theorem finite_magnetization_prefix_cannot_certify_permanent_lock (T : Nat)
    (cert : (Nat → ℝ) → Prop)
    (closed : Becoming.Kernel.Modal.Closed (fun a b => prefixOf T a = prefixOf T b) cert) :
    ¬ ((∀ tr, (∀ t, 0 < tr t) → cert tr) ∧ (∀ tr, cert tr → ∀ t, 0 < tr t)) := by
  apply (agree_refutes_exact_classifier (Agree := fun a b => prefixOf T a = prefixOf T b) (prefixOf_switchAfter T (cwMag 1 1) (cwMag 1 0))
    (TailProp := fun tr => ∀ t, 0 < tr t) (fun _ => by norm_num [cwMag]) ?_ cert closed).2.2
  intro h
  have := h (T+1)
  norm_num [switchAfter, cwMag] at this

structure CausalFlowPhysicsSystem where
  input : DensityState (Fin 2)
  bath : DensityState (Fin 2)
  β : ℝ
  J : ℝ

structure PhysicsLaw (d : CausalFlowPhysicsSystem) : Prop where
  production :
    let joint := (unitaryKrausChannel czUnitary czUnitary_isUnitary.1).applyDensity (DensityState.kronecker d.input d.bath)
    0 ≤ localEntropyProduction d.input (partialTraceB_density joint) (partialTraceA_density joint) d.bath
  classicality : ∀ ρ : DensityState (Fin 2),
    (stinespringLocalChannel czUnitary czUnitary_isUnitary.1 d.bath).applyDensity ρ = pinch.applyDensity ρ
  brokenLimits : ∃ floor > 0,
    (∀ N ≥ 1, Tendsto (cwExpectedMag N d.β d.J) (𝓝 0) (𝓝 0) ∧ cwExpectedMag N d.β d.J 0 = 0) ∧
    ∀ h > 0, ∀ᶠ N : Nat in atTop, floor ≤ cwExpectedMag N d.β d.J h

noncomputable def causalFlowPhysicsWitness {Pos F : Type} (p : Pos) (f : F) :
    OperationalSpace.MetaethicalFirewallWitness Pos F CausalFlowPhysicsSystem where
  Law := PhysicsLaw
  d := ⟨ketPlusState, DensityState.maxMixed (Fin 2), 1, 2⟩
  holds := {
    production := cz_einselection_entropy_and_classicality.2.2.2.2.2.2.le
    classicality := fun ρ => (orthogonal_records_eq_pinch czFamily czFamily_isUnitary _
      czFamily_orthogonal_on_maxMixed ρ).1
    brokenLimits := cw_noncommuting_thermodynamic_limits (β := 1) (J := 2) (by norm_num) (by norm_num) }
  p := p
  f := f
  adverseEval := fun _ t _ => t ≠ 0
  notUnrestricted := fun hall => hall (p, 0, f) rfl

theorem causal_flow_physics_firewall_not_entails {Pos F : Type} (p : Pos) (f : F) :
    let w := causalFlowPhysicsWitness p f
    ¬ (∀ d' (sig : Pos → Nat → F → Prop), w.Law d' → Becoming.Unrestricted sig) ∧
    ¬ Becoming.Unrestricted w.adverseEval :=
  OperationalSpace.metaethical_firewall_universal (causalFlowPhysicsWitness p f)

theorem causal_flow_physics_cannot_entail_target {V : Type*} (target : V → Prop)
    (v₀ : V) (fails : ¬ target v₀) : ¬ (∀ d v, PhysicsLaw d → target v) :=
  Becoming.Kernel.Modal.ParamIndep.cannot_entail (law := fun d (_ : V) => PhysicsLaw d)
    (fun _ _ _ h => h) (v := v₀) (causalFlowPhysicsWitness () ()).holds fails

end CausalFlowPhysics
