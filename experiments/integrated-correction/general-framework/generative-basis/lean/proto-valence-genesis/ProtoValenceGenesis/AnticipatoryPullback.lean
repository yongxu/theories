import Becoming.Kernel.Modal
import Becoming.Viability
import Becoming.Blanket
import Becoming.Weightings

/-!
# Anticipatory Pullback & Endogenous Proto-Valence (`ProtoValenceGenesis.AnticipatoryPullback`)

Part 3 of `ProtoValenceGenesis` (`PV1`), Direction 1: "From Physical Persistence to
Proto-Valence & Endogenous Partial Orders". Pure `0`-axiom (`[]`), `Init`-only Lean 4
formalization (`0` Mathlib, `0` `sorry`, `0` `propext` on authored declarations).

## Main Results
1. `DelayedCliffEnv`, `CliffState`, `coupledEnvStep`, and `memoryless_reflex_crashes_at_delayed_cliff`:
   Formalizes the `τ ≥ 2` pre-collapse trap: at `cliffTrap`, `viable` currently holds and
   one reflex step stays inside `viable`, yet all continuations from that intermediate state
   exit `viable` at step `2`. Any memoryless L3 policy calibrated on immediate reserve/viability
   to survive `safeCalm` deterministically exits `viable` at step `2` on `cliffTrap`.
2. `anticipatory_tension_rescues_delayed_cliff`:
   An explicit L4 anticipatory policy (`l4StepWith coupledEnvStep`) carrying an internal
   precursor tension signal maintains eternal `Becoming.Viability.Kernel` across arbitrary
   cue streams via `Becoming.Viability.Certificate`.
3. `viability_pullback_induces_strict_partial_order`:
   With zero pre-supplied utility or weighting, pulling back `Becoming.Viability.Kernel`
   across candidate contexts induces a strict partial order (`StrictPartialOrder`: irreflexive,
   asymmetric, transitive) over unexecuted actions, and connects faithfully to
   `Becoming.Weighting.IncreasingInOwn`.
4. `persistent_l4_survivor_must_differentiate_precursor_internally`:
   Using `Becoming.Blanket.Blanketed.agent_through_sensory`, proves that any blanketed L4
   agent surviving both reserve-identical calm and delayed-cliff trajectories must carry
   distinct internal states at the branch decision point, forced by an earlier sensory cue.

## Scope & Limitations (Rule 2)
Models discrete synchronous steps over explicit state records and `Becoming.Blanket.Blanketed`;
empirical correspondence to biological organisms or neural policies is not entailed and must
be tested empirically.
-/

namespace ProtoValenceGenesis

universe u v w

/-! ## 1. General & Concrete `τ ≥ 2` Delayed-Cliff Trap -/

/-- Policy-driven deterministic iteration from state `s` using observation map `obs`. -/
def iterPolicy {S : Type u} {A : Type v} {Obs : Type w}
    (step : S → A → S) (obs : S → Obs) (π : Obs → A) : Nat → S → S
  | 0, s => s
  | n + 1, s =>
    let cur := iterPolicy step obs π n s
    step cur (π (obs cur))

/-- General `τ = 2` pre-collapse delayed-cliff environment:
`safeCalm` and `cliffTrap` share immediate observation `obs`; `safeCalm` requires `reflexAct`
to stay viable, whereas at `cliffTrap`, `reflexAct` leads to a still-viable intermediate state
from which every subsequent action exits `viable`, while `rerouteAct` rescues viability. -/
structure DelayedCliffEnv (S : Type u) (A : Type v) (Obs : Type w) where
  step : S → A → S
  viable : S → Prop
  obs : S → Obs
  safeCalm : S
  cliffTrap : S
  reflexAct : A
  rerouteAct : A
  sameObs : obs safeCalm = obs cliffTrap
  calmViable : viable safeCalm
  calmReflexSafe : viable (step safeCalm reflexAct)
  calmRequiresReflex : ∀ a, viable (step safeCalm a) → a = reflexAct
  cliffViableNow : viable cliffTrap
  cliffStep1Viable : viable (step cliffTrap reflexAct)
  cliffStep2Doomed : ∀ a : A, ¬ viable (step (step cliffTrap reflexAct) a)
  rerouteRescues : viable (step cliffTrap rerouteAct)

/-- **Memoryless L3 Reflex Crashes at Delayed Cliff (General `τ = 2` Theorem):**
Any memoryless policy `π : Obs → A` depending only on `obs` that survives `safeCalm` remains
viable at step `1` on `cliffTrap`, yet inevitably exits `viable` at step `2`. -/
theorem memoryless_reflex_crashes_at_delayed_cliff
    {S : Type u} {A : Type v} {Obs : Type w}
    (env : DelayedCliffEnv S A Obs)
    (π : Obs → A)
    (hSurvCalm : env.viable (env.step env.safeCalm (π (env.obs env.safeCalm)))) :
    env.viable (iterPolicy env.step env.obs π 1 env.cliffTrap) ∧
      ¬ env.viable (iterPolicy env.step env.obs π 2 env.cliffTrap) := by
  have hCalmAct : π (env.obs env.safeCalm) = env.reflexAct :=
    env.calmRequiresReflex (π (env.obs env.safeCalm)) hSurvCalm
  have hCliffAct : π (env.obs env.cliffTrap) = env.reflexAct :=
    (congrArg π env.sameObs).symm.trans hCalmAct
  have hStep1 : iterPolicy env.step env.obs π 1 env.cliffTrap = env.step env.cliffTrap env.reflexAct :=
    congrArg (env.step env.cliffTrap) hCliffAct
  have hStep2 :
      iterPolicy env.step env.obs π 2 env.cliffTrap =
        env.step (env.step env.cliffTrap env.reflexAct)
          (π (env.obs (env.step env.cliffTrap env.reflexAct))) := by
    change env.step (iterPolicy env.step env.obs π 1 env.cliffTrap)
      (π (env.obs (iterPolicy env.step env.obs π 1 env.cliffTrap))) = _
    rw [hStep1]
  refine ⟨?_, ?_⟩
  · exact hStep1.symm ▸ env.cliffStep1Viable
  · exact hStep2.symm ▸ env.cliffStep2Doomed (π (env.obs (env.step env.cliffTrap env.reflexAct)))

/-- Two candidate actions in the concrete reserve-debt delayed-cliff system. -/
inductive CliffAct where
  | cruise : CliffAct
  | reroute : CliffAct

/-- Concrete world state with reserve, latent cliff commitment (`debt`), and local precursor cue. -/
structure CliffState where
  reserve : Nat
  debt : Nat
  cue : Bool

/-- Physical viability guard: reserve must stay at least `1`. -/
def cliffViable (s : CliffState) : Prop :=
  1 ≤ s.reserve

/-- Coupled world dynamics under action `a` and next-step sensory precursor `nextCue`.
- If `reserve = 0`, collapse is absorbing.
- If `debt ≥ 1`, latent commitment cashes out at the next step regardless of `a` (`τ = 2`).
- At `debt = 0`: in calm (`cue = false`), `.cruise` sustains reserve while `.reroute` drains `1`;
  at precursor (`cue = true`), `.cruise` locks in `debt = 1` (still viable for 1 step!) while
  `.reroute` avoids commitment and is replenished by the coupled environment. -/
def coupledEnvStep (s : CliffState) (a : CliffAct) (nextCue : Bool) : CliffState :=
  match s.reserve with
  | 0 => ⟨0, s.debt, nextCue⟩
  | _ + 1 =>
    match s.debt with
    | _ + 1 => ⟨0, s.debt, nextCue⟩
    | 0 =>
      match s.cue, a with
      | false, .cruise => ⟨s.reserve, 0, nextCue⟩
      | false, .reroute => ⟨s.reserve - 1, 0, nextCue⟩
      | true, .cruise => ⟨s.reserve, 1, nextCue⟩
      | true, .reroute => ⟨s.reserve, 0, nextCue⟩

/-- Concrete `DelayedCliffEnv` witness (`τ = 2`) where `obs` reads only immediate `reserve`. -/
def concreteDelayedCliffEnv : DelayedCliffEnv CliffState CliffAct Nat where
  step s a := coupledEnvStep s a false
  viable := cliffViable
  obs := CliffState.reserve
  safeCalm := ⟨1, 0, false⟩
  cliffTrap := ⟨1, 0, true⟩
  reflexAct := .cruise
  rerouteAct := .reroute
  sameObs := rfl
  calmViable := Nat.le_refl 1
  calmReflexSafe := Nat.le_refl 1
  calmRequiresReflex a hViable := by
    cases a with
    | cruise => rfl
    | reroute =>
      change 1 ≤ 0 at hViable
      exact absurd hViable (Nat.not_succ_le_zero 0)
  cliffViableNow := Nat.le_refl 1
  cliffStep1Viable := Nat.le_refl 1
  cliffStep2Doomed a := by
    cases a <;> exact Nat.not_succ_le_zero 0
  rerouteRescues := Nat.le_refl 1

/-- **Concrete `τ = 2` Witness:** Every memoryless reserve-only policy `π : Nat → CliffAct`
either fails immediately at step `1` on `safeCalm` or survives step `1` and crashes at step `2`
on `cliffTrap`. -/
theorem concrete_memoryless_reserve_policy_crashes (π : Nat → CliffAct) :
    ¬ cliffViable (iterPolicy concreteDelayedCliffEnv.step CliffState.reserve π 1
        concreteDelayedCliffEnv.safeCalm) ∨
      (cliffViable (iterPolicy concreteDelayedCliffEnv.step CliffState.reserve π 1
          concreteDelayedCliffEnv.cliffTrap) ∧
       ¬ cliffViable (iterPolicy concreteDelayedCliffEnv.step CliffState.reserve π 2
          concreteDelayedCliffEnv.cliffTrap)) := by
  cases hAct : π 1 with
  | reroute =>
    left
    change ¬ (1 ≤ (coupledEnvStep ⟨1, 0, false⟩ (π 1) false).reserve)
    rw [hAct]
    exact Nat.not_succ_le_zero 0
  | cruise =>
    right
    exact memoryless_reflex_crashes_at_delayed_cliff concreteDelayedCliffEnv π (by
      change 1 ≤ (coupledEnvStep ⟨1, 0, false⟩ (π 1) false).reserve
      rw [hAct]
      exact Nat.le_refl 1)

/-! ## 2. L4 Anticipatory Policy & Eternal `Viability.Kernel` -/

/-- Closed-loop state pairing physical `CliffState` with the agent's internal precursor tension. -/
structure L4State where
  world : CliffState
  tension : Bool

/-- Explicit L4 anticipatory policy mapping internal precursor tension to action. -/
def l4ChooseAct (tension : Bool) : CliffAct :=
  if tension then .reroute else .cruise

/-- Coupled/decoupled policy runner parameterized by environment transition `envStep`. -/
def l4StepWith (envStep : CliffState → CliffAct → Bool → CliffState)
    (st : L4State) (nextCue : Bool) : L4State :=
  ⟨envStep st.world (l4ChooseAct st.world.cue) nextCue, st.world.cue⟩

/-- Disturbed `Becoming.Viability` process for L4 policy in the coupled environment. -/
def l4CoupledProcess : Generative.Process L4State Bool :=
  Becoming.Viability.disturbed (l4StepWith coupledEnvStep) (fun _ => True)

/-- Inductive viability invariant for L4 anticipatory control: reserve `≥ 1` and zero cliff debt. -/
def l4CoupledInvariant (st : L4State) : Prop :=
  1 ≤ st.world.reserve ∧ st.world.debt = 0

/-- `l4CoupledInvariant` is a `Becoming.Viability.Certificate` for `cliffViable`. -/
theorem l4_coupled_certificate :
    Becoming.Viability.Certificate l4CoupledProcess (fun st => cliffViable st.world)
      l4CoupledInvariant := by
  refine (Becoming.Viability.certificate_disturbed_iff).mpr ⟨fun _ h => h.1, ?_⟩
  intro st nextCue _ hInv
  rcases hInv with ⟨hRes, hDebt⟩
  cases hr : st.world.reserve with
  | zero =>
    rw [hr] at hRes
    exact absurd hRes (Nat.not_succ_le_zero 0)
  | succ r =>
    cases hCue : st.world.cue with
    | false =>
      refine ⟨?_, ?_⟩
      · change 1 ≤ (l4StepWith coupledEnvStep st nextCue).world.reserve
        unfold l4StepWith coupledEnvStep l4ChooseAct
        rw [hCue, hr, hDebt]
        exact Nat.succ_le_succ (Nat.zero_le r)
      · change (l4StepWith coupledEnvStep st nextCue).world.debt = 0
        unfold l4StepWith coupledEnvStep l4ChooseAct
        rw [hCue, hr, hDebt]
        rfl
    | true =>
      refine ⟨?_, ?_⟩
      · change 1 ≤ (l4StepWith coupledEnvStep st nextCue).world.reserve
        unfold l4StepWith coupledEnvStep l4ChooseAct
        rw [hCue, hr, hDebt]
        exact Nat.succ_le_succ (Nat.zero_le r)
      · change (l4StepWith coupledEnvStep st nextCue).world.debt = 0
        unfold l4StepWith coupledEnvStep l4ChooseAct
        rw [hCue, hr, hDebt]
        rfl

/-- **L4 Anticipatory Tension Rescues Delayed Cliff (`anticipatory_tension_rescues_delayed_cliff`):**
From any initial state with `1 ≤ reserve` and `debt = 0` (including the exact delayed-cliff
trap `⟨1, 0, true⟩` where every memoryless L3 policy fails), the explicit L4 policy remains
eternally inside `Becoming.Viability.Kernel` across every cue stream `cueStream : Nat → Bool`. -/
theorem anticipatory_tension_rescues_delayed_cliff
    (st₀ : L4State) (hRes : 1 ≤ st₀.world.reserve) (hDebt : st₀.world.debt = 0) :
    Becoming.Viability.Kernel l4CoupledProcess (fun st => cliffViable st.world) st₀ ∧
      ∀ (cueStream : Nat → Bool) (n : Nat),
        cliffViable (Becoming.Viability.history (l4StepWith coupledEnvStep) st₀ cueStream n).world :=
  ⟨Becoming.Viability.Certificate.kernel l4_coupled_certificate ⟨hRes, hDebt⟩,
   fun cueStream n =>
     Becoming.Viability.certificate_never_leaves
       l4_coupled_certificate.within
       (fun x a hadm hK => l4_coupled_certificate.closed x a _ ⟨hadm, rfl⟩ hK)
       ⟨hRes, hDebt⟩ cueStream (fun _ => trivial) n⟩

/-! ## 3. Viability Pullback Induces an Endogenous Strict Partial Order -/

/-- Action `a` is kernel-safe at state `s` when `a` is enabled and every `a`-successor lies
inside `Becoming.Viability.Kernel P viable`. -/
def KernelSafe {S : Type u} {A : Type v}
    (P : Generative.Process S A) (viable : S → Prop) (s : S) (a : A) : Prop :=
  (∃ t, P.step s a t) ∧ ∀ t, P.step s a t → Becoming.Viability.Kernel P viable t

/-- Endogenous strict dominance induced by pulling back `Kernel P viable` across contexts `ctx`:
`a` dominates `b` iff `a` is kernel-safe on every context where `b` is, and strictly succeeds on
at least one context `c₀` where `b` fails. Zero pre-supplied utility or weighting. -/
def ViabilityPullbackOrder {S : Type u} {A : Type v} {C : Type w}
    (P : Generative.Process S A) (viable : S → Prop) (ctx : C → S) (a b : A) : Prop :=
  (∀ c : C, KernelSafe P viable (ctx c) b → KernelSafe P viable (ctx c) a) ∧
    ∃ c₀ : C, KernelSafe P viable (ctx c₀) a ∧ ¬ KernelSafe P viable (ctx c₀) b

/-- Explicit strict partial order witness (no `class` or `instance`). -/
structure StrictPartialOrder {α : Type u} (R : α → α → Prop) : Prop where
  irrefl : ∀ x, ¬ R x x
  asymm : ∀ x y, R x y → ¬ R y x
  trans : ∀ x y z, R x y → R y z → R x z

/-- **Viability Pullback Induces a Strict Partial Order & Aligns with `Becoming.Weightings`:**
1. Without any utility function or external weights, `ViabilityPullbackOrder P viable ctx` is
   always irreflexive, asymmetric, and transitive on candidate actions `A`.
2. Whenever `survives : C → A → Bool` faithfully reflects `KernelSafe` over a finite context
   list `items : List C` and `a` dominates `b` on `items` with an `own`-marked context `c₀`,
   every ordering `R` satisfying `Becoming.Weighting.IncreasingInOwn items own R` strictly
   ranks `a` above `b`. -/
theorem viability_pullback_induces_strict_partial_order
    {S : Type u} {A : Type v} {C : Type}
    (P : Generative.Process S A) (viable : S → Prop) (ctx : C → S) :
    StrictPartialOrder (ViabilityPullbackOrder P viable ctx) ∧
      ∀ (items : List C) (own : C → Bool) (survives : C → A → Bool),
        (∀ c, c ∈ items → ∀ a, survives c a = true ↔ KernelSafe P viable (ctx c) a) →
        ∀ (a b : A),
        (∀ c, c ∈ items → KernelSafe P viable (ctx c) b → KernelSafe P viable (ctx c) a) →
        (∃ c₀, c₀ ∈ items ∧ own c₀ = true ∧
          KernelSafe P viable (ctx c₀) a ∧ ¬ KernelSafe P viable (ctx c₀) b) →
        ∀ R : (C → Bool) → (C → Bool) → Prop,
          Becoming.Weighting.IncreasingInOwn items own R →
          R (fun c => survives c b) (fun c => survives c a) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro x hxx
    rcases hxx with ⟨_, c₀, hSafe, hNotSafe⟩
    exact hNotSafe hSafe
  · intro x y hxy hyx
    rcases hxy with ⟨_, c₀, hSafeX, hNotSafeY⟩
    exact hNotSafeY (hyx.1 c₀ hSafeX)
  · intro x y z hxy hyz
    refine ⟨fun c hZ => hxy.1 c (hyz.1 c hZ), ?_⟩
    rcases hyz with ⟨_, c₁, hSafeY, hNotSafeZ⟩
    exact ⟨c₁, hxy.1 c₁ hSafeY, hNotSafeZ⟩
  · intro items own survives hReflect a b hIncl ⟨c₀, hc₀Mem, hc₀Own, hSafeA, hNotSafeB⟩ R hInc
    have hSurvA : survives c₀ a = true := (hReflect c₀ hc₀Mem a).mpr hSafeA
    have hSurvB : survives c₀ b = false := by
      cases hb : survives c₀ b with
      | false => rfl
      | true => exact absurd ((hReflect c₀ hc₀Mem b).mp hb) hNotSafeB
    have hWidens : Becoming.Weighting.WidensOn items (fun c => survives c a) (fun c => survives c b) :=
      ⟨fun c hcMem hSb =>
         (hReflect c hcMem a).mpr (hIncl c hcMem ((hReflect c hcMem b).mp hSb)),
       ⟨c₀, hc₀Mem, hSurvA, hSurvB⟩⟩
    have hAdds : Becoming.Weighting.AddsOwn items own (fun c => survives c a) (fun c => survives c b) :=
      ⟨c₀, hc₀Mem, hc₀Own, hSurvA, hSurvB⟩
    exact hInc (fun c => survives c a) (fun c => survives c b) hWidens hAdds

/-- One-step candidate action evaluation from unexecuted state `(s, false)` followed by
baseline continuation from `(s, true)`. -/
def cliffContinuationProcess : Generative.Process (CliffState × Bool) CliffAct where
  step p a q :=
    if p.2 = false then q = (coupledEnvStep p.1 a p.1.cue, true)
    else q = (coupledEnvStep p.1 (l4ChooseAct p.1.cue) p.1.cue, true)

theorem cliff_fixed_trace_eq {s₀ : CliffState}
    (hFix : coupledEnvStep s₀ (l4ChooseAct s₀.cue) s₀.cue = s₀) :
    ∀ {acts : List CliffAct} {u : CliffState × Bool},
      Generative.Trace cliffContinuationProcess (s₀, true) acts u → u = (s₀, true)
  | [], _, .nil _ => rfl
  | _ :: _, _, .cons hStep rest =>
    have hNext : _ = (s₀, true) := hStep.trans (congrArg (·, true) hFix)
    cliff_fixed_trace_eq hFix (hNext ▸ rest)

/-- Concrete delayed-cliff witness showing `.reroute` strictly dominates `.cruise` under
`ViabilityPullbackOrder` on the cliff context, while `.cruise` and `.reroute` are incomparable
across `{calm, cliff}`. -/
theorem cliff_pullback_separation :
    ViabilityPullbackOrder cliffContinuationProcess (fun p => cliffViable p.1)
        (fun _ : Unit => (⟨1, 0, true⟩, false)) .reroute .cruise ∧
      ¬ ViabilityPullbackOrder cliffContinuationProcess (fun p => cliffViable p.1)
          (fun s => (s, false)) .reroute .cruise ∧
      ¬ ViabilityPullbackOrder cliffContinuationProcess (fun p => cliffViable p.1)
          (fun s => (s, false)) .cruise .reroute := by
  have hSafeRerouteCliff :
      KernelSafe cliffContinuationProcess (fun p => cliffViable p.1) (⟨1, 0, true⟩, false) .reroute := by
    refine ⟨⟨(⟨1, 0, true⟩, true), rfl⟩, ?_⟩
    intro t ht
    subst ht
    intro u ⟨acts, hTr⟩
    have hEq := cliff_fixed_trace_eq (s₀ := ⟨1, 0, true⟩) rfl hTr
    exact hEq ▸ Nat.le_refl 1
  have hNotSafeCruiseCliff :
      ¬ KernelSafe cliffContinuationProcess (fun p => cliffViable p.1) (⟨1, 0, true⟩, false) .cruise := by
    intro ⟨_, hKern⟩
    have hBad : cliffViable (⟨0, 1, true⟩, true).1 := by
      have hK1 := hKern (⟨1, 1, true⟩, true) rfl
      exact hK1 (⟨0, 1, true⟩, true) (Becoming.Reach.of_step (a := .cruise) rfl)
    exact Nat.not_succ_le_zero 0 hBad
  have hSafeCruiseCalm :
      KernelSafe cliffContinuationProcess (fun p => cliffViable p.1) (⟨1, 0, false⟩, false) .cruise := by
    refine ⟨⟨(⟨1, 0, false⟩, true), rfl⟩, ?_⟩
    intro t ht
    subst ht
    intro u ⟨acts, hTr⟩
    have hEq := cliff_fixed_trace_eq (s₀ := ⟨1, 0, false⟩) rfl hTr
    exact hEq ▸ Nat.le_refl 1
  have hNotSafeRerouteCalm :
      ¬ KernelSafe cliffContinuationProcess (fun p => cliffViable p.1) (⟨1, 0, false⟩, false) .reroute := by
    intro ⟨_, hKern⟩
    have hBad : cliffViable (⟨0, 0, false⟩, true).1 :=
      hKern (⟨0, 0, false⟩, true) rfl (⟨0, 0, false⟩, true) (Becoming.Reach.refl _ _)
    exact Nat.not_succ_le_zero 0 hBad
  refine ⟨⟨fun _ h => absurd h hNotSafeCruiseCliff, ⟨(), hSafeRerouteCliff, hNotSafeCruiseCliff⟩⟩,
          fun hDom => hNotSafeRerouteCalm (hDom.1 ⟨1, 0, false⟩ hSafeCruiseCalm),
          fun hDom => hNotSafeCruiseCliff (hDom.1 ⟨1, 0, true⟩ hSafeRerouteCliff)⟩

/-! ## 4. Markov Blanket Internal Precursor Differentiation (`agent_through_sensory`) -/

/-- General blanketed agent separation via `Becoming.Blanket.Blanketed.agent_through_sensory`:
if two courses share initial internal and active states, match on `sensory` and `active` at
decision step `n`, yet produce distinct actions at step `n + 1`, they MUST hold distinct
internal states at `n` and MUST have differed in `sensory` strictly before `n`. -/
theorem blanketed_branch_differentiation_from_agent_through_sensory
    {I S A E : Type} (b : Becoming.Blanket.Blanketed I S A E)
    {x y : Becoming.Blanket.Parts I S A E}
    (hInitInt : x.internal = y.internal)
    (hInitAct : x.active = y.active)
    {n : Nat}
    (hSameSensAt : (b.course x n).sensory = (b.course y n).sensory)
    (hSameActAt : (b.course x n).active = (b.course y n).active)
    (hDiffNextAct : (b.course x (n + 1)).active ≠ (b.course y (n + 1)).active) :
    (b.course x n).internal ≠ (b.course y n).internal ∧
      ¬ (∀ k, k < n → (b.course x k).sensory = (b.course y k).sensory) := by
  have hIntDiff : (b.course x n).internal ≠ (b.course y n).internal := by
    intro hSameInt
    apply hDiffNextAct
    exact Becoming.Blanket.congr3 b.nextActive hSameInt hSameSensAt hSameActAt
  refine ⟨hIntDiff, ?_⟩
  intro hAllSens
  have hAgent := b.agent_through_sensory hInitInt hInitAct n hAllSens
  exact hIntDiff hAgent.1

/-- External physical state for two-branch delayed-cliff world in a `Blanketed` system.
`phase = 0` emits the precursor cue; `phase = 1` hides the cue (both branches look
reserve-identical); `phase = 2` tests the survivor's committed branch action. -/
structure CliffBranchExt where
  reserve : Nat
  debt : Nat
  isCliff : Bool
  phase : Nat

/-- External transition for the branching delayed-cliff blanket environment. -/
def branchNextExternal (_s : Nat × Bool) (a : CliffAct) (e : CliffBranchExt) : CliffBranchExt :=
  match e.reserve with
  | 0 => ⟨0, e.debt, e.isCliff, e.phase⟩
  | _ + 1 =>
    match e.debt with
    | _ + 1 => ⟨0, e.debt, e.isCliff, e.phase⟩
    | 0 =>
      match e.phase with
      | 0 => ⟨e.reserve, 0, e.isCliff, 1⟩
      | 1 => ⟨e.reserve, 0, e.isCliff, 2⟩
      | _ =>
        match e.isCliff, a with
        | false, .cruise => ⟨e.reserve, 0, false, 2⟩
        | false, .reroute => ⟨e.reserve - 1, 0, false, 2⟩
        | true, .cruise => ⟨e.reserve, 1, true, 2⟩
        | true, .reroute => ⟨e.reserve, 0, true, 2⟩

/-- Sensory map: after `phase = 0` precursor, only immediate reserve is visible (`cue = false`). -/
def branchNextSensory (_s : Nat × Bool) (_a : CliffAct) (e : CliffBranchExt) : Nat × Bool :=
  (e.reserve, false)

/-- Construct an internal-mediated blanketed agent over the branching delayed-cliff environment. -/
def mkInternalBlanketedAgent {I : Type}
    (updI : I → (Nat × Bool) → CliffAct → I) (policy : I → CliffAct) :
    Becoming.Blanket.Blanketed I (Nat × Bool) CliffAct CliffBranchExt where
  nextInternal := updI
  nextSensory := branchNextSensory
  nextActive i _ _ := policy i
  nextExternal := branchNextExternal

/-- Calm initial configuration `(reserve = 1, cue = false)` for a blanketed agent. -/
def calmBranchStart {I : Type} (i₀ : I) :
    Becoming.Blanket.Parts I (Nat × Bool) CliffAct CliffBranchExt :=
  ⟨i₀, (1, false), .cruise, ⟨1, 0, false, 0⟩⟩

/-- Delayed-cliff initial configuration `(reserve = 1, cue = true)` sharing initial internal,
active, and reserve state with `calmBranchStart`. -/
def cliffBranchStart {I : Type} (i₀ : I) :
    Becoming.Blanket.Parts I (Nat × Bool) CliffAct CliffBranchExt :=
  ⟨i₀, (1, true), .cruise, ⟨1, 0, true, 0⟩⟩

/-- **Persistent L4 Survivor Must Differentiate Precursor Internally:**
For ANY internal state type `I`, update `updI`, and internal-mediated policy `policy`, if the
resulting blanketed agent keeps `1 ≤ reserve` eternally on both `calmBranchStart i₀` and
`cliffBranchStart i₀`, then at the reserve-identical decision point `t = 1` it MUST carry
distinct internal states, and by `Becoming.Blanket.Blanketed.agent_through_sensory` that
distinction must originate from the earlier sensory precursor (`t = 0`).
Also exhibits an explicit `Bool`-internal L4 survivor witnessing non-vacuity. -/
theorem persistent_l4_survivor_must_differentiate_precursor_internally
    {I : Type} (updI : I → (Nat × Bool) → CliffAct → I) (policy : I → CliffAct) (i₀ : I)
    (hCalmSurv : ∀ n, 1 ≤ ((mkInternalBlanketedAgent updI policy).course (calmBranchStart i₀) n).external.reserve)
    (hCliffSurv : ∀ n, 1 ≤ ((mkInternalBlanketedAgent updI policy).course (cliffBranchStart i₀) n).external.reserve) :
    let b := mkInternalBlanketedAgent updI policy
    (b.course (calmBranchStart i₀) 1).internal ≠ (b.course (cliffBranchStart i₀) 1).internal ∧
      ¬ (∀ k, k < 1 →
        (b.course (calmBranchStart i₀) k).sensory = (b.course (cliffBranchStart i₀) k).sensory) := by
  intro b
  have hCalmStep2 : (b.course (calmBranchStart i₀) 2).active = .cruise := by
    have h3 := hCalmSurv 3
    cases hAct2 : (b.course (calmBranchStart i₀) 2).active with
    | cruise => rfl
    | reroute =>
      change 1 ≤ (branchNextExternal (1, false) (b.course (calmBranchStart i₀) 2).active
        ⟨1, 0, false, 2⟩).reserve at h3
      rw [hAct2] at h3
      exact absurd h3 (Nat.not_succ_le_zero 0)
  have hCliffStep2 : (b.course (cliffBranchStart i₀) 2).active = .reroute := by
    have h4 := hCliffSurv 4
    cases hAct2 : (b.course (cliffBranchStart i₀) 2).active with
    | reroute => rfl
    | cruise =>
      have hExt3 : (b.course (cliffBranchStart i₀) 3).external = ⟨1, 1, true, 2⟩ := by
        change branchNextExternal (1, false) (b.course (cliffBranchStart i₀) 2).active ⟨1, 0, true, 2⟩ = _
        rw [hAct2]
        rfl
      have hRes4 : (b.course (cliffBranchStart i₀) 4).external.reserve = 0 := by
        change (branchNextExternal (b.course (cliffBranchStart i₀) 3).sensory
          (b.course (cliffBranchStart i₀) 3).active
          (b.course (cliffBranchStart i₀) 3).external).reserve = 0
        rw [hExt3]
        cases (b.course (cliffBranchStart i₀) 3).active <;> rfl
      rw [hRes4] at h4
      exact absurd h4 (Nat.not_succ_le_zero 0)
  have hDiffAct2 : (b.course (calmBranchStart i₀) 2).active ≠ (b.course (cliffBranchStart i₀) 2).active := by
    rw [hCalmStep2, hCliffStep2]
    intro hEq
    exact CliffAct.noConfusion hEq
  exact blanketed_branch_differentiation_from_agent_through_sensory b
    (x := calmBranchStart i₀) (y := cliffBranchStart i₀) (n := 1) rfl rfl rfl rfl hDiffAct2

/-- Explicit `Bool`-internal blanketed L4 survivor proving `persistent_l4_survivor_must_differentiate_precursor_internally`
is non-vacuously satisfied. -/
theorem explicit_blanketed_l4_survivor_witness :
    let updI : Bool → (Nat × Bool) → CliffAct → Bool := fun mem s _ => mem || s.2
    let b := mkInternalBlanketedAgent updI l4ChooseAct
    (∀ n, 1 ≤ (b.course (calmBranchStart false) n).external.reserve) ∧
      (∀ n, 1 ≤ (b.course (cliffBranchStart false) n).external.reserve) := by
  intro updI b
  refine ⟨?_, ?_⟩
  · intro n
    cases n with
    | zero => exact Nat.le_refl 1
    | succ n =>
      cases n with
      | zero => exact Nat.le_refl 1
      | succ n =>
        have hInv : ∀ m, b.course (calmBranchStart false) (m + 2) =
            ⟨false, (1, false), .cruise, ⟨1, 0, false, 2⟩⟩ := by
          intro m
          induction m with
          | zero => rfl
          | succ m ih =>
            change b.step (b.course (calmBranchStart false) (m + 2)) = _
            rw [ih]
            rfl
        rw [hInv n]
        exact Nat.le_refl 1
  · intro n
    cases n with
    | zero => exact Nat.le_refl 1
    | succ n =>
      cases n with
      | zero => exact Nat.le_refl 1
      | succ n =>
        have hInv : ∀ m, b.course (cliffBranchStart false) (m + 2) =
            ⟨true, (1, false), .reroute, ⟨1, 0, true, 2⟩⟩ := by
          intro m
          induction m with
          | zero => rfl
          | succ m ih =>
            change b.step (b.course (cliffBranchStart false) (m + 2)) = _
            rw [ih]
            rfl
        rw [hInv n]
        exact Nat.le_refl 1

end ProtoValenceGenesis
