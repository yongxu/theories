import Init
import Becoming.Kernel.Modal
import Becoming.Kernel.Enriched
import Becoming.Kernel.Diagonal

/-!
# Discovery Loop Operators (`DiscoveryAndPhaseOperators.DiscoveryLoop`)

AI-written (Row `LD2`, 7 December 2026). Pure `0`-axiom (`[]`), `Init` + `Becoming.Kernel.*`
formalization of Route A (**`疑 · 试 · 竟 · 虽/却`**), extending Row `LD1`'s open analogy (`如`)
into a full closed-loop discovery and belief-revision engine:

1. **`疑` (`ThreeValuedReading`, `Doubtful`, `SettledSafe`):**
   - Formalizes suspended doubt (`疑`) as an explicit fiber split (`Doubtful Agree Safe s`),
     distinct from classical negation (`doubt_is_not_negation`: `疑 ≠ 非`).
   - Proves premature binary closure into an equivalence class refutes every closed certificate
     (`premature_closure_refutes_sound_cert`), whereas suspending judgment preserves soundness on the
     settled region (`suspension_preserves_settled_safety`).
2. **`试` (Bounded Active Probing):**
   - Proves bounded informative probing resolves doubt while preserving `floor ≤ reserve`
     (`bounded_probe_resolves_doubt_within_headroom`), bounded above by a probe headroom wall
     (`probe_headroom_wall`) and contrasted with uninformative probing that drains reserve without
     resolving ambiguity (`uninformative_probe_drains_without_resolving`).
3. **`虽 / 却` & `竟` (`DefeasibleRule`, Surprise-Triggered Revision):**
   - Separates monotonic rules (`monotonic_implication_breaks_under_exception`) from concessive
     defeasible overrides (`concessive_override_consistent_and_separates`), proves surprise spikes
     trigger sound exception-domain refinement (`surprise_triggers_rule_refinement`), and proves
     bounded surprise counters stabilize in finite rank (`discovery_cycle_stabilizes_within_rank`).
4. **Diagonal Ceiling & Both Non-Entailments (`验 ⊭`, `独 ⊭`):**
   - `discovery_self_oracle_diagonal_obstruction` (`Kernel.Diagonal.gap_unsaid`),
     `finite_trials_never_certify_no_surprise` (`验 ⊭`), and `discovery_dynamics_not_entails_normative`
     (`独 ⊭` via `Becoming.Kernel.Modal.ParamIndep.cannot_entail`).
-/

namespace DiscoveryAndPhaseOperators.DiscoveryLoop

open Becoming.Kernel.Modal
open Becoming.Kernel.Enriched
open Becoming.Kernel.Diagonal

/-! ## Shared `0`-Axiom `Init`-Only Arithmetic & Iteration Helpers -/

/-- Structural strict-less-than Boolean predicate (`0`-axiom `Init`-only helper). -/
def ltBool : Nat → Nat → Bool
  | _, 0 => false
  | 0, _ + 1 => true
  | a + 1, b + 1 => ltBool a b

theorem ltBool_of_lt : ∀ a b : Nat, a < b → ltBool a b = true
  | _, 0, h => absurd h (Nat.not_lt_zero _)
  | 0, _ + 1, _ => rfl
  | a + 1, b + 1, h => ltBool_of_lt a b (Nat.lt_of_succ_lt_succ h)

theorem ltBool_self : ∀ n : Nat, ltBool n n = false
  | 0 => rfl
  | n + 1 => ltBool_self n

theorem ltBool_false_of_le : ∀ b a : Nat, b ≤ a → ltBool a b = false
  | 0, 0, _ => rfl
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | b + 1, a + 1, h => ltBool_false_of_le b a (Nat.le_of_succ_le_succ h)

/-- Structural equality on `Nat` (`0`-axiom `Init`-only helper). -/
def eqBool : Nat → Nat → Bool
  | 0, 0 => true
  | 0, _ + 1 => false
  | _ + 1, 0 => false
  | a + 1, b + 1 => eqBool a b

theorem eqBool_false_of_ne_lt {b a : Nat} (hlt : b < a) : eqBool a b = false := by
  induction b generalizing a with
  | zero =>
    cases a with
    | zero => exact absurd hlt (Nat.not_lt_zero 0)
    | succ a' => rfl
  | succ b' ih =>
    cases a with
    | zero => exact absurd hlt (Nat.not_lt_zero (b' + 1))
    | succ a' => exact ih (Nat.lt_of_succ_lt_succ hlt)

/-- Structural proof of `(r + k) - k = r` without importing `propext`. -/
theorem nat_add_sub_cancel (r k : Nat) : (r + k) - k = r := by
  induction k with
  | zero => rfl
  | succ k' ih =>
    change Nat.succ (r + k') - Nat.succ k' = r
    exact (Nat.succ_sub_succ (r + k') k').trans ih

/-- Generic step iteration helper. -/
def iterStep {α : Type} (step : α → α) : Nat → α → α
  | 0, st => st
  | n + 1, st => iterStep step n (step st)

theorem iterStep_add {α : Type} (step : α → α) (a : Nat) :
    ∀ (b : Nat) (st : α), iterStep step (a + b) st = iterStep step a (iterStep step b st)
  | 0, _ => rfl
  | b + 1, st => iterStep_add step a b (step st)

/-! ## Part 1: `疑` — Suspended Doubt vs. Negation & Premature Closure -/

set_option genInjectivity false in
/-- Epistemic stance under open exploration: settled true, settled false, or suspended `疑`. -/
inductive ThreeValuedReading where
  | settledTrue
  | settledFalse
  | suspendedDoubt

/-- A state `s` exhibits `Doubtful` (`疑`) when its equivalence fiber under `Agree` witnesses both
safe and failing states. -/
def Doubtful {S : Type} (Agree : S → S → Prop) (Safe : S → Prop) (s : S) : Prop :=
  ∃ s₁ s₂, Agree s s₁ ∧ Agree s s₂ ∧ Safe s₁ ∧ ¬ Safe s₂

/-- Settled-safe core: every `Agree`-equivalent state is guaranteed safe. -/
def SettledSafe {S : Type} (Agree : S → S → Prop) (Safe : S → Prop) (s : S) : Prop :=
  ∀ s', Agree s s' → Safe s'

set_option genInjectivity false in
/-- Concrete 4-state witness separating `疑` (`Doubtful`) from negation (`¬ Safe`). -/
inductive ProbeState where
  | safeCore
  | splitSafe
  | splitTrap
  | knownTrap

set_option genInjectivity false in
inductive ProbeObs where
  | tagCore
  | tagAmbig
  | tagKnownTrap

def probeObs : ProbeState → ProbeObs
  | .safeCore => .tagCore
  | .splitSafe => .tagAmbig
  | .splitTrap => .tagAmbig
  | .knownTrap => .tagKnownTrap

def probeObsAgree (a b : ProbeState) : Prop :=
  probeObs a = probeObs b

def probeSafe : ProbeState → Prop
  | .safeCore => True
  | .splitSafe => True
  | .splitTrap => False
  | .knownTrap => False

/-- **`疑 ≠ 非` (`doubt_is_not_negation`):**
`splitSafe` is genuinely `probeSafe` yet exhibits `Doubtful`, while `knownTrap` fails `probeSafe`
without ambiguity (`¬ Doubtful`). -/
theorem doubt_is_not_negation :
    (probeSafe .splitSafe ∧ Doubtful probeObsAgree probeSafe .splitSafe) ∧
    (¬ probeSafe .knownTrap ∧ ¬ Doubtful probeObsAgree probeSafe .knownTrap) := by
  constructor
  · exact ⟨trivial, .splitSafe, .splitTrap, rfl, rfl, trivial, fun h => h⟩
  · refine ⟨fun h => h, ?_⟩
    rintro ⟨s₁, _, hEq₁, _, hS₁, _⟩
    cases s₁ with
    | safeCore => exact ProbeObs.noConfusion hEq₁
    | splitSafe => exact ProbeObs.noConfusion hEq₁
    | splitTrap => exact hS₁
    | knownTrap => exact hS₁

/-- General refutation: prematurely collapsing a `Doubtful` fiber via an `Agree`-closed certificate
refutes every sound-and-complete certificate (`Becoming.Kernel.Modal.agree_refutes_closed_cert`). -/
theorem premature_closure_refutes_sound_cert {S : Type} {Agree : S → S → Prop}
    {Safe : S → Prop} {s : S} (hDoubt : Doubtful Agree Safe s)
    (hSymm : ∀ a b, Agree a b → Agree b a)
    (hTrans : ∀ a b c, Agree a b → Agree b c → Agree a c)
    (cert : S → Prop) (hClosed : Closed Agree cert) :
    ¬ ((∀ u, Safe u → cert u) ∧ (∀ u, cert u → Safe u)) := by
  rcases hDoubt with ⟨s₁, s₂, hAs₁, hAs₂, hSafe₁, hNotSafe₂⟩
  have h12 : Agree s₁ s₂ := hTrans s₁ s s₂ (hSymm s s₁ hAs₁) hAs₂
  exact (agree_refutes_closed_cert (Agree := Agree) (PropU := Safe) h12 hSafe₁ hNotSafe₂ cert hClosed).2.2

/-- Soundness and fiber closure of suspending judgment outside settled cores (`SettledSafe`). -/
theorem suspension_preserves_settled_safety {S : Type} (Agree : S → S → Prop)
    (Safe : S → Prop) (hRefl : ∀ s, Agree s s)
    (hTrans : ∀ a b c, Agree a b → Agree b c → Agree a c) :
    (∀ s, SettledSafe Agree Safe s → Safe s) ∧ Closed Agree (SettledSafe Agree Safe) := by
  constructor
  · intro s hSet
    exact hSet s (hRefl s)
  · intro x hSet y hAgree z hYz
    exact hSet z (hTrans x y z hAgree hYz)

/-! ## Part 2: `试` — Bounded Active Probing vs. Blind Drain -/

set_option genInjectivity false in
/-- Probe world state tracking epoch, reserve, and whether the fiber collision is resolved. -/
structure ProbeWorldState where
  epoch : Nat
  reserve : Nat
  resolved : Bool

/-- Informative probe step: at `epoch = 0` (`resolved = false`), executes bounded probe drawing
`probeDraw` alongside base `1` against inflow `2` and sets `resolved = true`; once resolved,
holds steady with `draw = 2 = inflow`. -/
def informativeProbeStep (probeDraw : Nat) (st : ProbeWorldState) : ProbeWorldState :=
  match st.resolved with
  | false =>
    { epoch := st.epoch + 1
      reserve := st.reserve + 2 - (1 + probeDraw)
      resolved := true }
  | true =>
    { epoch := st.epoch + 1
      reserve := st.reserve + 2 - 2
      resolved := true }

/-- Blind uninformative step: burns `1` unit of reserve without inflow and never resolves doubt. -/
def blindProbeStep (st : ProbeWorldState) : ProbeWorldState :=
  { epoch := st.epoch + 1
    reserve := st.reserve - 1
    resolved := false }

theorem informativeProbe_step_resolved (probeDraw e r : Nat) :
    informativeProbeStep probeDraw { epoch := e, reserve := r, resolved := true } =
      { epoch := e + 1, reserve := r, resolved := true } :=
  rfl

theorem informativeProbe_invariant_resolved (probeDraw : Nat) :
    ∀ k e r, 2 ≤ r →
      2 ≤ (iterStep (informativeProbeStep probeDraw) k
            { epoch := e, reserve := r, resolved := true }).reserve
  | 0, _, _, hr => hr
  | k + 1, e, r, hr => by
    change 2 ≤ (iterStep (informativeProbeStep probeDraw) k
      (informativeProbeStep probeDraw { epoch := e, reserve := r, resolved := true })).reserve
    exact (informativeProbe_step_resolved probeDraw e r) ▸
      informativeProbe_invariant_resolved probeDraw k (e + 1) r hr

/-- **Bounded Active Probing (`bounded_probe_resolves_doubt_within_headroom`):**
With `probeDraw = 1` and initial `reserve = 3` (`floor = 2`), probing resolves ambiguity in step `1`
and preserves `floor ≤ reserve` for every future step `k : Nat`. -/
theorem bounded_probe_resolves_doubt_within_headroom :
    (iterStep (informativeProbeStep 1) 1 { epoch := 0, reserve := 3, resolved := false }).resolved = true ∧
    ∀ k : Nat,
      2 ≤ (iterStep (informativeProbeStep 1) (k + 1)
            { epoch := 0, reserve := 3, resolved := false }).reserve := by
  constructor
  · rfl
  · intro k
    have hSplit :
        iterStep (informativeProbeStep 1) (k + 1)
          { epoch := 0, reserve := 3, resolved := false } =
        iterStep (informativeProbeStep 1) k
          (iterStep (informativeProbeStep 1) 1 { epoch := 0, reserve := 3, resolved := false }) :=
      iterStep_add (informativeProbeStep 1) k 1 { epoch := 0, reserve := 3, resolved := false }
    have hAt1 :
        iterStep (informativeProbeStep 1) 1 { epoch := 0, reserve := 3, resolved := false } =
          { epoch := 1, reserve := 3, resolved := true } :=
      rfl
    exact (hSplit.trans (congrArg (iterStep (informativeProbeStep 1) k) hAt1)) ▸
      informativeProbe_invariant_resolved 1 k 1 3 (by decide)

/-- **Probe Headroom Wall (`probe_headroom_wall`):**
When probe draw `4` exceeds available headroom (`reserve = 3`, `floor = 2`), even an informative
probe breaches the viability floor immediately at step `1`. -/
theorem probe_headroom_wall :
    (iterStep (informativeProbeStep 4) 1 { epoch := 0, reserve := 3, resolved := false }).reserve < 2 := by
  decide

/-- **Uninformative Drain (`uninformative_probe_drains_without_resolving`):**
Blind probing fails to resolve ambiguity (`resolved = false` for all `k`) and drains reserve
from `3` down to `0` by step `3`. -/
theorem uninformative_probe_drains_without_resolving :
    (∀ k : Nat,
      (iterStep blindProbeStep k { epoch := 0, reserve := 3, resolved := false }).resolved = false) ∧
    (iterStep blindProbeStep 3 { epoch := 0, reserve := 3, resolved := false }).reserve = 0 := by
  constructor
  · intro k
    have hGen : ∀ k' e r,
        (iterStep blindProbeStep (k' + 1) { epoch := e, reserve := r, resolved := false }).resolved = false := by
      intro k'
      induction k' with
      | zero => intro e r; rfl
      | succ k'' ih => intro e r; exact ih (e + 1) (r - 1)
    cases k with
    | zero => rfl
    | succ k' => exact hGen k' 0 3
  · rfl

/-! ## Part 3: `虽 / 却` & `竟` — Non-Monotonic Override & Surprise Revision -/

set_option genInjectivity false in
/-- Defeasible rule separating default regime (`normalConseq`) from explicit exceptions
(`exception` → `overrideConseq`). -/
structure DefeasibleRule (S : Type) where
  normalCond : S → Prop
  exception : S → Prop
  normalConseq : S → Prop
  overrideConseq : S → Prop
  disjointConseq : ∀ s, ¬ (normalConseq s ∧ overrideConseq s)

def defeasibleRuleHolds {S : Type} (R : DefeasibleRule S) (s : S) : Prop :=
  (R.normalCond s ∧ ¬ R.exception s → R.normalConseq s) ∧
  (R.normalCond s ∧ R.exception s → R.overrideConseq s)

/-- Any monotonic rule ignoring exceptions contradicts `defeasibleRuleHolds` at any exception state. -/
theorem monotonic_implication_breaks_under_exception {S : Type} (R : DefeasibleRule S)
    (hMono : ∀ s, R.normalCond s → R.normalConseq s)
    {s : S} (hCond : R.normalCond s) (hExc : R.exception s) (hRule : defeasibleRuleHolds R s) :
    False :=
  R.disjointConseq s ⟨hMono s hCond, hRule.2 ⟨hCond, hExc⟩⟩

/-- Concessive witness (`虽 ... 却 ...`): holds consistently on every state while monotonic
ignoring breaks on `false`. -/
theorem concessive_override_consistent_and_separates :
    let R : DefeasibleRule Bool :=
      { normalCond := fun _ => True
        exception := fun b => b = false
        normalConseq := fun b => b = true
        overrideConseq := fun b => b = false
        disjointConseq := fun _ h => Bool.noConfusion (h.1.symm.trans h.2) }
    (∀ b : Bool, defeasibleRuleHolds R b) ∧
    (¬ ∀ b : Bool, R.normalCond b → R.normalConseq b) := by
  refine ⟨fun b => ?_, fun hAll => Bool.noConfusion (hAll false trivial)⟩
  cases b with
  | true => exact ⟨fun _ => rfl, fun h => Bool.noConfusion h.2⟩
  | false => exact ⟨fun h => absurd rfl h.2, fun _ => rfl⟩

/-- `竟` Surprise spike: refines a `DefeasibleRule` by migrating counterexample `w` into
`exception`, keeping all prior normal predictions where `x ≠ w` unchanged. -/
def refineDefeasibleBySurprise {S : Type} (R : DefeasibleRule S) (w : S) : DefeasibleRule S where
  normalCond := R.normalCond
  exception x := R.exception x ∨ x = w
  normalConseq := R.normalConseq
  overrideConseq := R.overrideConseq
  disjointConseq := R.disjointConseq

theorem surprise_triggers_rule_refinement {S : Type} (R : DefeasibleRule S) (w : S) :
    (refineDefeasibleBySurprise R w).exception w ∧
    (∀ x, x ≠ w → ((refineDefeasibleBySurprise R w).exception x ↔ R.exception x)) :=
  ⟨.inr rfl, fun _ hNe => ⟨fun h => match h with | .inl e => e | .inr eq => False.elim (hNe eq), fun e => .inl e⟩⟩

/-- Bounded surprise-counter refinement stabilizes in finite steps
(`Becoming.Kernel.Enriched.BoundedRankChain.stabilizes`). -/
theorem discovery_cycle_stabilizes_within_rank {N : Nat} (C : BoundedRankChain N) :
    ∃ k, k ≤ N ∧ C.rank k = C.rank (k + 1) :=
  C.stabilizes

/-! ## Part 4: Diagonal Ceiling & Non-Entailments (`验 ⊭`, `独 ⊭`) -/

/-- No self-indexed discovery predicate decides its own surprise gap (`Kernel.Diagonal.gap_unsaid`). -/
theorem discovery_self_oracle_diagonal_obstruction {A : Type} (ψ : A → A → Prop) :
    ¬ Says Iff ψ (gap Not ψ) :=
  gap_unsaid moves_not ψ

/-- Model–World Boundary (`验 ⊭`): passing `N` bounded probes (`k < N`) never certifies absence
of surprise at step `N`. -/
theorem finite_trials_never_certify_no_surprise (N : Nat) :
    ∃ (trCalm trSpike : Nat → Bool),
      (∀ k, k < N → trCalm k = trSpike k) ∧
      trCalm N = true ∧ trSpike N = false :=
  ⟨fun _ => true, fun k => ltBool k N, fun k hk => (ltBool_of_lt k N hk).symm, rfl, ltBool_self N⟩

set_option genInjectivity false in
/-- Discovery configuration record for evaluative independence (`独 ⊭`). -/
structure DiscoveryRecord where
  probeDraw : Nat
  rankCap : Nat
  hasDoubtStance : Bool
  hasConcessiveOverride : Bool

def DiscoveryDynamics (d : DiscoveryRecord) : Prop :=
  1 ≤ d.rankCap ∧
    d.hasDoubtStance = true ∧
    d.hasConcessiveOverride = true

def discoveryDynamicsWithEval (d : DiscoveryRecord) (_eval : Bool) : Prop :=
  DiscoveryDynamics d

/-- Is–Ought Boundary (`独 ⊭`): evaluative orientation is parameter-independent of discovery
dynamics (`Becoming.Kernel.Modal.ParamIndep.cannot_entail`). -/
theorem discovery_dynamics_not_entails_normative :
    ∀ Norm : DiscoveryRecord → Bool → Prop,
      (∃ d, DiscoveryDynamics d ∧ ¬ Norm d true ∧ Norm d false) →
      ¬ ∀ d eval, discoveryDynamicsWithEval d eval → Norm d eval := by
  intro Norm ⟨d, hDyn, hFail, _⟩
  exact (paramIndep_of_dynamics (V := Bool) DiscoveryDynamics).cannot_entail_dep
    (v := false) (v₀ := true) hDyn hFail

end DiscoveryAndPhaseOperators.DiscoveryLoop
