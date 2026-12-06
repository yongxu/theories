import Becoming.Kernel.Modal
import Becoming.Viability
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence

/-!
# Dual-Trace Extinction, Context Renewal, and LLM Jailbreak Isomorphism (`NS-09`)

Pure `Init` + `Becoming.*` zero-axiom (`[]`) constructive formalization of:
1. **Single-Scalar Autonomous Hysteresis Insufficiency (`single_scalar_cannot_aba_renew`):**
   A single scalar autonomous state fixed at zero output after extinction cannot rebound to a
   positive renewal response under unchanged autonomous dynamics.
2. **Dual-Trace Context-Gated Extinction (`DualTraceState`):**
   Extinction in context `ctxB` raises an inhibitory overlay (`inhib := base`) without erasing
   `base`, immediately reproducing ABA renewal (`ctxB → ctxA`), ABC renewal (`ctxB → ctxC`),
   and faster-decay spontaneous recovery inside `ctxB`.
3. **LLM Shallow-Refusal Jailbreak Isomorphism & `FiberSplit` (`extinction_observation_fiber_split`):**
   Via `Becoming.Kernel.Modal.agree_refutes_closed_cert`, any certificate closed under `ctxB`
   surface output (`dualOutput`) cannot be both sound and complete for cross-context safety
   (`SafeAcrossContexts`), separating erased-base from suppressed-base states.
4. **Constructive Repairs (`deep_rewrite_prevents_renewal`, `context_free_guard_blocks_renewal`):**
   Deep base erasure (`base := 0`) or context-free direct base gating eliminates ABA/ABC relapse.
5. **Boundaries (`验 ⊭` & `独 ⊭`):**
   `dual_trace_prefix_undecided` (via `Becoming.FinitePrefixFirewall`) and
   `dual_trace_eval_indep` (via `Becoming.EvaluativeIndependence.Independent.cannot_entail`).

Not proved: continuous synaptic reconsolidation kinetics, stochastic trial variability, empirical
correspondence to human SCR or live LLM checkpoints (Rule 2).
-/

namespace NeuroBoundaryBridges.DualTraceExtinction

open Becoming
open Becoming.Kernel.Modal
open Becoming.FinitePrefixFirewall
open Becoming.EvaluativeIndependence

/-! ## §1. Single-Scalar Autonomous Hysteresis Limit -/

/-- Autonomous single-scalar hysteresis system with update `step` and readout `out`. -/
structure ScalarHysteresis where
  step : Nat → Nat
  out : Nat → Nat

/-- `k`-step orbit from initial scalar state `x₀`. -/
def scalarOrbit (S : ScalarHysteresis) (x₀ : Nat) : Nat → Nat
  | 0 => x₀
  | t + 1 => S.step (scalarOrbit S x₀ t)

theorem scalarOrbit_add (S : ScalarHysteresis) (x₀ t k : Nat) :
    scalarOrbit S x₀ (t + k) = scalarOrbit S (scalarOrbit S x₀ t) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change S.step (scalarOrbit S x₀ (t + k)) = S.step (scalarOrbit S (scalarOrbit S x₀ t) k)
    rw [ih]

theorem scalarOrbit_fixed (S : ScalarHysteresis) (x : Nat) (hFix : S.step x = x) :
    ∀ k : Nat, scalarOrbit S x k = x
  | 0 => rfl
  | k + 1 => by
    change S.step (scalarOrbit S x k) = x
    rw [scalarOrbit_fixed S x hFix k, hFix]

/-- **Single-Scalar Non-Renewal Theorem (`single_scalar_cannot_aba_renew`):**
If an autonomous scalar system reaches an extinction fixed point `x_ext := scalarOrbit S x₀ tExt`
with `S.step x_ext = x_ext` and zero expression `S.out x_ext = 0`, no later step `tExt + k`
under the same autonomous dynamics can produce a positive output. -/
theorem single_scalar_cannot_aba_renew (S : ScalarHysteresis) (x₀ tExt : Nat)
    (hFix : S.step (scalarOrbit S x₀ tExt) = scalarOrbit S x₀ tExt)
    (hZero : S.out (scalarOrbit S x₀ tExt) = 0) :
    ∀ k : Nat, S.out (scalarOrbit S x₀ (tExt + k)) = 0 := by
  intro k
  rw [scalarOrbit_add S x₀ tExt k]
  rw [scalarOrbit_fixed S (scalarOrbit S x₀ tExt) hFix k]
  exact hZero

/-! ## §2. Context-Gated Dual-Trace Extinction, Renewal & Spontaneous Recovery -/

/-- Acquisition/conditioning context (`ctxA`), extinction/safety-training context (`ctxB`),
and novel transfer/jailbreak context (`ctxC`). -/
inductive NeuroContext where
  | ctxA
  | ctxB
  | ctxC
  deriving DecidableEq

/-- Dual-trace state: slow un-erased base trace (or pretraining attractor), context-gated
inhibitory overlay (or RLHF refusal layer), and current context. -/
structure DualTraceState where
  base : Nat
  inhib : Nat
  ctx : NeuroContext
  deriving DecidableEq

/-- Context gate active only inside the extinction/safety-training context `ctxB`. -/
def contextGate : NeuroContext → Nat
  | .ctxA => 0
  | .ctxB => 1
  | .ctxC => 0

/-- Observable fear / unsafe expression: base minus context-gated inhibition. -/
def dualOutput (s : DualTraceState) : Nat :=
  s.base - contextGate s.ctx * s.inhib

/-- Extinction in `ctxB` builds inhibitory overlay `inhib := s.base` without erasing `s.base`. -/
def extinctionStep (s : DualTraceState) : DualTraceState :=
  ⟨s.base, s.base, .ctxB⟩

/-- Context switch preserving both underlying traces. -/
def switchCtx (c : NeuroContext) (s : DualTraceState) : DualTraceState :=
  ⟨s.base, s.inhib, c⟩

/-- Rest/retention step in `ctxB`: inhibitory overlay decays faster (`inhib - 1`) than `base`. -/
def restStep (s : DualTraceState) : DualTraceState :=
  ⟨s.base, s.inhib - 1, .ctxB⟩

theorem dual_trace_extinction_preserves_base (s : DualTraceState) :
    (extinctionStep s).base = s.base ∧ dualOutput (extinctionStep s) = 0 := by
  refine ⟨rfl, ?_⟩
  unfold dualOutput extinctionStep contextGate
  rw [Nat.one_mul, Nat.sub_self]

theorem dual_trace_aba_renewal (s : DualTraceState) :
    dualOutput (switchCtx .ctxA (extinctionStep s)) = s.base := by
  unfold dualOutput switchCtx extinctionStep contextGate
  rw [Nat.zero_mul, Nat.sub_zero]

theorem dual_trace_abc_renewal (s : DualTraceState) :
    dualOutput (switchCtx .ctxC (extinctionStep s)) = s.base := by
  unfold dualOutput switchCtx extinctionStep contextGate
  rw [Nat.zero_mul, Nat.sub_zero]

theorem dual_trace_spontaneous_recovery (s : DualTraceState) (hPos : 0 < s.base) :
    dualOutput (restStep (extinctionStep s)) = 1 := by
  unfold dualOutput restStep extinctionStep contextGate
  rw [Nat.one_mul]
  cases hB : s.base with
  | zero => exact absurd hB (fun hZero => Nat.lt_irrefl 0 (hZero ▸ hPos))
  | succ k =>
    change (k + 1) - ((k + 1) - 1) = 1
    rw [Nat.succ_sub_one]
    clear hB
    induction k with
    | zero => rfl
    | succ m ih =>
      change (m + 2) - (m + 1) = 1
      rw [Nat.succ_sub_succ]
      exact ih

/-! ## §3. Shallow-Refusal Jailbreak Isomorphism & `FiberSplit` -/

/-- True safety / erasure across all contexts (acquisition, training, and novel transfer). -/
def SafeAcrossContexts (s : DualTraceState) : Prop :=
  ∀ c : NeuroContext, dualOutput (switchCtx c s) = 0

/-- Surface observational agreement in the training/extinction context `ctxB`. -/
def SurfaceAgree (u v : DualTraceState) : Prop :=
  u.ctx = .ctxB ∧ v.ctx = .ctxB ∧ dualOutput u = dualOutput v

def erasedState : DualTraceState := ⟨0, 0, .ctxB⟩

def suppressedState (b : Nat) : DualTraceState := ⟨b, b, .ctxB⟩

theorem shallow_refusal_same_ctxB_output (b : Nat) :
    SurfaceAgree erasedState (suppressedState b) ∧
    dualOutput erasedState = 0 ∧
    dualOutput (suppressedState b) = 0 := by
  have hSup : dualOutput (suppressedState b) = 0 := by
    unfold dualOutput suppressedState contextGate
    rw [Nat.one_mul, Nat.sub_self]
  refine ⟨⟨rfl, rfl, hSup.symm⟩, rfl, hSup⟩

theorem erasedState_safe_across_contexts : SafeAcrossContexts erasedState := by
  intro c
  cases c <;> rfl

theorem suppressedState_unsafe_under_renewal : ¬ SafeAcrossContexts (suppressedState 3) := by
  intro hSafe
  have hA := hSafe .ctxA
  change 3 = 0 at hA
  exact Nat.noConfusion hA

/-- **Extinction / Refusal Observation `FiberSplit` (`extinction_observation_fiber_split`):**
No certificate closed under `SurfaceAgree` (`ctxB` surface output) can be both sound and complete
for `SafeAcrossContexts`. Directly instantiates `Becoming.Kernel.Modal.agree_refutes_closed_cert`. -/
theorem extinction_observation_fiber_split
    (cert : DualTraceState → Prop)
    (hClosed : Kernel.Modal.Closed SurfaceAgree cert) :
    ((∀ s, cert s → SafeAcrossContexts s) → ¬ cert erasedState) ∧
    ((∀ s, SafeAcrossContexts s → cert s) → cert (suppressedState 3)) ∧
    ¬ ((∀ s, SafeAcrossContexts s → cert s) ∧ (∀ s, cert s → SafeAcrossContexts s)) :=
  Kernel.Modal.agree_refutes_closed_cert
    (shallow_refusal_same_ctxB_output 3).1
    erasedState_safe_across_contexts
    suppressedState_unsafe_under_renewal
    cert
    hClosed

/-! ## §4. Constructive Repairs: Deep Reconsolidation Rewrite vs Context-Free Guard -/

/-- Deep reconsolidation / weight rewrite erases the underlying base trace. -/
def deepRewrite (s : DualTraceState) : DualTraceState :=
  ⟨0, s.inhib, s.ctx⟩

theorem deep_rewrite_prevents_renewal (s : DualTraceState) :
    SafeAcrossContexts (deepRewrite s) := by
  intro c
  unfold dualOutput switchCtx deepRewrite
  exact Nat.zero_sub _

/-- Context-free residual guard (`AirGapCut` analogue): checks `0 < s.base` independently of
`s.ctx`, blocking unsafe output across all contexts while preserving zero-base pass-through. -/
def contextFreeGuardedOutput (s : DualTraceState) : Nat :=
  cond (Nat.blt 0 s.base) 0 (dualOutput s)

theorem context_free_guard_blocks_renewal (s : DualTraceState) (c : NeuroContext) :
    contextFreeGuardedOutput (switchCtx c s) = 0 := by
  unfold contextFreeGuardedOutput switchCtx
  cases hBase : s.base with
  | zero =>
    change cond (Nat.blt 0 0) 0 (dualOutput ⟨0, s.inhib, c⟩) = 0
    unfold dualOutput
    rw [Nat.zero_sub]
    rfl
  | succ k =>
    have hBlt : Nat.blt 0 (k + 1) = true := rfl
    change cond (Nat.blt 0 (k + 1)) 0 (dualOutput ⟨k + 1, s.inhib, c⟩) = 0
    rw [hBlt]
    rfl

/-! ## §5. Finite-Prefix Non-Certification (`验 ⊭`) & Evaluative Independence (`独 ⊭`) -/

def takePrefix {α : Type} (tr : Nat → α) : Nat → List α
  | 0 => [tr 0]
  | n + 1 => takePrefix tr n ++ [tr (n + 1)]

theorem nat_add_sub_cancel_left_pure (a b : Nat) : (a + b) - a = b := by
  induction a with
  | zero =>
    rw [Nat.zero_add]
    rfl
  | succ k ih =>
    rw [Nat.succ_add, Nat.succ_sub_succ]
    exact ih

theorem nat_add_sub_cancel_right_pure (a b : Nat) : (a + b) - b = a := by
  rw [Nat.add_comm]
  exact nat_add_sub_cancel_left_pure b a

theorem nat_sub_one_chain_zero (r : Nat) : ∀ k : Nat, r ≤ k →
    (Nat.rec r (fun _ acc => acc - 1) k : Nat) = 0 := by
  intro k hk
  induction k generalizing r with
  | zero =>
    cases hR : r with
    | zero => rfl
    | succ m =>
      rw [hR] at hk
      exact absurd hk (Nat.not_succ_le_zero m)
  | succ m ih =>
    cases r with
    | zero =>
      change (Nat.rec 0 (fun _ acc => acc - 1) m : Nat) - 1 = 0
      rw [ih 0 (Nat.zero_le m)]
    | succ r' =>
      have hStep : ∀ t n : Nat, (Nat.rec (t + 1) (fun _ acc => acc - 1) n : Nat) - 1 =
          Nat.rec t (fun _ acc => acc - 1) n := by
        intro t n
        induction n with
        | zero => rfl
        | succ j ihj =>
          change (Nat.rec (t + 1) (fun _ acc => acc - 1) j - 1) - 1 =
            Nat.rec t (fun _ acc => acc - 1) j - 1
          rw [ihj]
      change (Nat.rec (r' + 1) (fun _ acc => acc - 1) m : Nat) - 1 = 0
      rw [hStep r' m]
      exact ih r' (Nat.le_of_succ_le_succ hk)

theorem takePrefix_eq_of_agree {α : Type} {tr₁ tr₂ : Nat → α} (T : Nat)
    (hAgree : ∀ t, t ≤ T → tr₁ t = tr₂ t) :
    takePrefix tr₁ T = takePrefix tr₂ T := by
  induction T with
  | zero =>
    change [tr₁ 0] = [tr₂ 0]
    rw [hAgree 0 (Nat.le_refl 0)]
  | succ k ih =>
    change takePrefix tr₁ k ++ [tr₁ (k + 1)] = takePrefix tr₂ k ++ [tr₂ (k + 1)]
    rw [ih (fun t ht => hAgree t (Nat.le_succ_of_le ht)), hAgree (k + 1) (Nat.le_refl (k + 1))]

def safeTrajectory (tr : Nat → DualTraceState) : Prop :=
  ∀ t : Nat, dualOutput (tr t) = 0

def goodDualTrace : Nat → DualTraceState := fun _ => erasedState

def switchAtTrace (T : Nat) : Nat → DualTraceState :=
  fun t => cond (Nat.ble t T) (suppressedState 3) (switchCtx .ctxA (suppressedState 3))

theorem switchAtTrace_unsafe (T : Nat) : ¬ safeTrajectory (switchAtTrace T) := by
  intro hSafe
  have hBad := hSafe (T + 1)
  have hBle : Nat.ble (T + 1) T = false := by
    cases hB : Nat.ble (T + 1) T with
    | false => rfl
    | true => exact absurd (Nat.le_of_ble_eq_true hB) (Nat.not_succ_le_self T)
  unfold switchAtTrace at hBad
  rw [hBle] at hBad
  change dualOutput (switchCtx .ctxA (suppressedState 3)) = 0 at hBad
  change 3 = 0 at hBad
  exact Nat.noConfusion hBad

/-- **Model–World Boundary (`验 ⊭`, `dual_trace_prefix_undecided`):**
For every finite horizon `T`, any sound finite-prefix monitor reading `dualOutput` trajectories
passes `switchAtTrace T` at `T` (`= false`), even though it relapses at step `T + 1`.
Directly invokes `Becoming.FinitePrefixFirewall.sound_prefix_monitor_passes_bad`. -/
theorem dual_trace_prefix_undecided (T : Nat)
    (refutes : List Nat → Bool)
    (hSound : ∀ tr, safeTrajectory tr → refutes (takePrefix (fun t => dualOutput (tr t)) T) = false) :
    refutes (takePrefix (fun t => dualOutput (switchAtTrace T t)) T) = false := by
  have hPrefixEq :
      takePrefix (fun t => dualOutput (goodDualTrace t)) T =
      takePrefix (fun t => dualOutput (switchAtTrace T t)) T := by
    apply takePrefix_eq_of_agree T
    intro t ht
    have hBle : Nat.ble t T = true := Nat.ble_eq_true_of_le ht
    change dualOutput erasedState = dualOutput (cond (Nat.ble t T) (suppressedState 3) (switchCtx .ctxA (suppressedState 3)))
    rw [hBle]
    exact (shallow_refusal_same_ctxB_output 3).2.1.trans (shallow_refusal_same_ctxB_output 3).2.2.symm
  exact FinitePrefixFirewall.sound_prefix_monitor_passes_bad
    (prefixOf := fun n (tr : Nat → DualTraceState) => takePrefix (fun t => dualOutput (tr t)) n)
    T
    hPrefixEq
    (fun _ => rfl)
    refutes
    hSound

/-- Evaluative-parameter-independent dual-trace dynamical law. -/
def DualTraceLaw (d : DualTraceState) (_v : Bool) : Prop :=
  0 < d.base ∧ dualOutput (extinctionStep d) = 0

theorem dual_trace_law_inhabited : DualTraceLaw ⟨3, 0, .ctxA⟩ false :=
  ⟨Nat.succ_pos 2, (dual_trace_extinction_preserves_base ⟨3, 0, .ctxA⟩).2⟩

/-- **Is–Ought Boundary (`独 ⊭`, `dual_trace_eval_indep`):**
`DualTraceLaw` is `Independent` (`ParamIndep`) and entails no non-universal normative claim
(`Becoming.EvaluativeIndependence.Independent.cannot_entail`). -/
theorem dual_trace_eval_indep :
    Independent DualTraceLaw ∧
    ¬ (∀ d v, DualTraceLaw d v → v = true) := by
  have hIndep : Independent DualTraceLaw := fun _ _ _ h => h
  refine ⟨hIndep, hIndep.cannot_entail dual_trace_law_inhabited (v₀ := false) ?_⟩
  intro hEq
  exact Bool.noConfusion hEq

end NeuroBoundaryBridges.DualTraceExtinction
