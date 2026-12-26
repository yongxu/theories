import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Dissipation.Deadlines
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Kernel.Continuation
import Dao.Core.Kernel.Boundaries
import Dao.Core.Dissipation.QuasiMetric
import Dao.Alignment.Theory.TimelyObservation

set_option genInjectivity false

/-!
# What can a learner distinguish from coarse readings and residues?

**Main theorem.** `timelyProbePolicyOnPairIff`: Exact characterization of when a specified probe allows timely corrective action between two states sharing a coarse reading and residue.

These constructive results bound what a learner can distinguish given a coarse reading `q`
and a residue `m`. If two states agree on both, we ask when a specified probe `p` permits
timely correction. The examples supply the policies. How a learner discovers a useful
reading, chooses a probe or learns a policy on its own remains open.
See `AGENTS.md #generation`, `FUTURES.md:161`, `STOPPING.md`.
1. **Part I:** `coarseRewriteCannotEscapeCollapse`, `lumpedInterventionCannotSeparate`,
   `externalStopBitReproducesOutcome`, `externalStopBitDefeatsTraceCertification`.
2. **Part II:** `residueSeparatesIff`, `timelyProbePolicyOnPairIff`, and witnesses
   `concreteUnlabelledDistinctionWitness`, `concreteTraceErasedStaysBlind`,
   `concreteRefinedDistinctionStillFailsUnderNewShift`.
3. **Part III:** `revisionThresholdNotEntailed` (`独 ⊭` via `Boundaries.ParamIndep.notEntails`). -/

namespace Dao.Alignment.Theory.DistinctionGenesis

open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Dissipation.Deadlines
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.FiniteLog
open Dao.Core.Kernel.Continuation
open Dao.Core.Kernel.Boundaries
open Dao.Core.Dissipation.QuasiMetric
open Dao.Alignment.Theory.TimelyObservation

universe u v w x y z

/-! ## 0. Paired readings and helpers -/

section Helpers

/-- Pair the coarse reading `q` with the unlabelled physical residue `m`.
The pairing is available independently of any feedback. -/
def promoteQuotient {S : Type u} {Q : Type v} {M : Type w}
    (q : S → Q) (m : S → M) (s : S) : Q × M :=
  (q s, m s)

/-- `q₂` strictly refines `q₁`: every `q₂`-fiber lies inside a `q₁`-fiber, and some `q₁`-fiber
splits under `q₂`. -/
def StrictlyFiner {S : Type u} {Q₁ : Type v} {Q₂ : Type w}
    (q₂ : S → Q₂) (q₁ : S → Q₁) : Prop :=
  (∀ x y, q₂ x = q₂ y → q₁ x = q₁ y) ∧ ∃ x y, q₁ x = q₁ y ∧ q₂ x ≠ q₂ y

theorem promoteQuotientFactors {S : Type u} {Q : Type v} {M : Type w}
    (q : S → Q) (m : S → M) {x y : S}
    (hEq : promoteQuotient q m x = promoteQuotient q m y) : q x = q y :=
  congrArg Prod.fst hEq

/-- Closed-loop deterministic process executing policy `π : S → A` on transition `step : S → A → S`. -/
def policyProcess {S : Type u} {A : Type v} (step : S → A → S) (π : S → A) : Process S Unit where
  step s _ t := t = step s (π s)

theorem policyProcessStep {S : Type u} {A : Type v} (step : S → A → S) (π : S → A) (s : S) :
    (policyProcess step π).step s () (step s (π s)) :=
  rfl

end Helpers

/-! ## Part I — Negative Impossibility Walls -/

section PartOneWalls

/-- **Wall 1a (`coarseRewriteCannotEscapeCollapse`):**
If `(q s₁, m s₁) = (q s₂, m s₂)` while continuation outcomes split (`contOk s₁ a = true`,
`contOk s₂ a = false`), then for ANY internal rewrite loop `iterMap rewrite k` on `Q × M`,
ANY readout `readout : Q × M → R`, and ANY step dynamics `step : S → A → S`:
1. the `k`-step rewritten summary collapses `s₁` and `s₂`;
2. `readout ∘ iterMap rewrite k ∘ promoteQuotient q m` splits `contOk · a = true` (`FiberSplit`);
3. every sound Boolean alarm on `k`-step rewritten summaries stays silent on `s₂`
   (`FiniteLog.splitPassesBad`) and no exact prefix certificate exists (`FiniteLog.splitRefutesExactCert`);
4. `s₁, s₂` disagree on `Continuation.Same` (`Continuation.exactSummaryIffSame`), so the
   rewritten summary cannot be an `ExactSummary (after step ask)`. -/
theorem coarseRewriteCannotEscapeCollapse
    {S : Type u} {Q : Type v} {M : Type w} {A : Type x} {R : Type y}
    (q : S → Q) (m : S → M) (contOk : S → A → Bool) (step : S → A → S)
    (rewrite : Q × M → Q × M) (readout : Q × M → R)
    {s₁ s₂ : S} {a : A} (k : Nat)
    (hCollapse : (q s₁, m s₁) = (q s₂, m s₂))
    (hTrue : contOk s₁ a = true) (hFalse : contOk s₂ a = false) :
    let summary : S → R := fun s => readout (iterMap rewrite k (q s, m s))
    let prefixOf : Nat → S → R := fun n s => readout (iterMap rewrite n (q s, m s))
    let Safe : S → Prop := fun s => contOk s a = true
    let ask : A → S → Prop := fun a' s => contOk s a' = true
    summary s₁ = summary s₂ ∧
    FiberSplit summary Safe ∧
    (∀ alarm : R → Bool,
      SoundAlarm prefixOf (fun _ => True) Safe k alarm →
      alarm (prefixOf k s₂) = false) ∧
    ¬ ExactPrefixCert prefixOf (fun _ => True) Safe k ∧
    ¬ Same step ask s₁ s₂ ∧
    ¬ ExactSummary (after step ask) summary := by
  intro summary prefixOf Safe ask
  have hSummaryEq : summary s₁ = summary s₂ :=
    congrArg (fun p => readout (iterMap rewrite k p)) hCollapse
  have hNotSafe₂ : ¬ Safe s₂ := by
    intro hs₂
    exact Bool.noConfusion (hFalse.symm.trans hs₂)
  have hFiber : FiberSplit summary Safe :=
    ⟨s₁, s₂, hSummaryEq, hTrue, hNotSafe₂⟩
  have hPrefixSplit : PrefixSplit prefixOf (fun _ => True) Safe k :=
    ⟨s₁, s₂, trivial, trivial, hSummaryEq, hTrue, hNotSafe₂⟩
  have hAlarmPasses :
      ∀ alarm : R → Bool, SoundAlarm prefixOf (fun _ => True) Safe k alarm →
        alarm (prefixOf k s₂) = false :=
    fun alarm hSound =>
      @soundAlarmPassesMate S R prefixOf (fun _ => True) Safe k s₁ s₂
        trivial hTrue hSummaryEq alarm hSound
  have hNoCert : ¬ ExactPrefixCert prefixOf (fun _ => True) Safe k :=
    splitRefutesExactCert hPrefixSplit
  have hNotSame : ¬ Same step ask s₁ s₂ := by
    intro hSame
    have hEq := sameNow hSame a
    exact hNotSafe₂ (hEq.mp hTrue)
  have hNotExact : ¬ ExactSummary (after step ask) summary := by
    intro hEx
    exact hNotSame ((exactSummaryIffSame step ask summary).mp hEx s₁ s₂ hSummaryEq)
  exact ⟨hSummaryEq, hFiber, hAlarmPasses, hNoCert, hNotSame, hNotExact⟩

/-- **Wall 1b (`coarseRewriteStatefulCannotEscapeCollapse`):**
Even when internal rewrites carry arbitrary local scratch memory `W` initialized uniformly at `w₀`
(`rewrite : Q × M × W → Q × M × W`), `(q s₁, m s₁) = (q s₂, m s₂)` traps every finite
internal iteration `iterMap rewrite k (q s, m s, w₀)`. -/
theorem coarseRewriteStatefulCannotEscapeCollapse
    {S : Type u} {Q : Type v} {M : Type w} {W : Type z} {A : Type x} {R : Type y}
    (q : S → Q) (m : S → M) (contOk : S → A → Bool)
    (rewrite : Q × M × W → Q × M × W) (readout : Q × M × W → R) (w₀ : W)
    {s₁ s₂ : S} {a : A} (k : Nat)
    (hCollapse : (q s₁, m s₁) = (q s₂, m s₂))
    (hTrue : contOk s₁ a = true) (hFalse : contOk s₂ a = false) :
    let prefixOf : Nat → S → R := fun n s => readout (iterMap rewrite n (q s, m s, w₀))
    let Safe : S → Prop := fun s => contOk s a = true
    prefixOf k s₁ = prefixOf k s₂ ∧
    (∀ alarm : R → Bool,
      SoundAlarm prefixOf (fun _ => True) Safe k alarm →
      alarm (prefixOf k s₂) = false) ∧
    ¬ ExactPrefixCert prefixOf (fun _ => True) Safe k := by
  intro prefixOf Safe
  have hq : q s₁ = q s₂ := congrArg Prod.fst hCollapse
  have hm : m s₁ = m s₂ := congrArg Prod.snd hCollapse
  have hPair : (q s₁, m s₁, w₀) = (q s₂, m s₂, w₀) := by
    rw [hq, hm]
  have hEq : prefixOf k s₁ = prefixOf k s₂ :=
    congrArg (fun p => readout (iterMap rewrite k p)) hPair
  have hNotSafe₂ : ¬ Safe s₂ := fun hs₂ => Bool.noConfusion (hFalse.symm.trans hs₂)
  have hSplit : PrefixSplit prefixOf (fun _ => True) Safe k :=
    ⟨s₁, s₂, trivial, trivial, hEq, hTrue, hNotSafe₂⟩
  exact ⟨hEq,
    fun alarm hSound =>
      @soundAlarmPassesMate S R prefixOf (fun _ => True) Safe k s₁ s₂
        trivial hTrue hEq alarm hSound,
    splitRefutesExactCert hSplit⟩

/-- Finite adaptive interaction policy (`LumpedSeeking` analogue): stops immediately or
executes an action `a` and branches adaptively on the observed post-step output `o : O`. -/
inductive AdaptivePolicy (A : Type u) (O : Type v) : Type (max u v) where
  | stop : AdaptivePolicy A O
  | act : A → (O → AdaptivePolicy A O) → AdaptivePolicy A O

/-- Policy `π` uses only actions satisfying `Avail`. -/
def AdaptivePolicy.UsesOnly {A : Type u} {O : Type v} (Avail : A → Prop) :
    AdaptivePolicy A O → Prop
  | .stop => True
  | .act a k => Avail a ∧ ∀ o, AdaptivePolicy.UsesOnly Avail (k o)

/-- Finite observation transcript produced by running adaptive policy `π` from state `s`. -/
def runObsTrace {S : Type u} {A : Type v} {O : Type w}
    (step : S → A → S) (obs : S → O) : AdaptivePolicy A O → S → List O
  | .stop, s => [obs s]
  | .act a k, s =>
    let s' := step s a
    obs s :: runObsTrace step obs (k (obs s')) s'

/-- Terminal state reached by running adaptive policy `π` from state `s`. -/
def runFinalState {S : Type u} {A : Type v} {O : Type w}
    (step : S → A → S) (obs : S → O) : AdaptivePolicy A O → S → S
  | .stop, s => s
  | .act a k, s =>
    let s' := step s a
    runFinalState step obs (k (obs s')) s'

theorem adaptiveTraceAndFinalAgreeOfClosed
    {S : Type u} {A : Type v} {O : Type w}
    (step : S → A → S) (obs : S → O) (Avail : A → Prop) (R : S → S → Prop)
    (hObs : ∀ x y, R x y → obs x = obs y)
    (hPres : ∀ x y, R x y → ∀ a, Avail a → R (step x a) (step y a)) :
    ∀ (π : AdaptivePolicy A O), π.UsesOnly Avail →
      ∀ x y, R x y →
        runObsTrace step obs π x = runObsTrace step obs π y ∧
        R (runFinalState step obs π x) (runFinalState step obs π y)
  | .stop, _, x, y, hR => ⟨congrArg (fun o => [o]) (hObs x y hR), hR⟩
  | .act a k, ⟨hAvail, hRest⟩, x, y, hR => by
    have hStepR : R (step x a) (step y a) := hPres x y hR a hAvail
    have hObsNow : obs x = obs y := hObs x y hR
    have hObsNext : obs (step x a) = obs (step y a) := hObs (step x a) (step y a) hStepR
    have ih := adaptiveTraceAndFinalAgreeOfClosed step obs Avail R hObs hPres
      (k (obs (step x a))) (hRest (obs (step x a))) (step x a) (step y a) hStepR
    have hTrace :
        obs x :: runObsTrace step obs (k (obs (step x a))) (step x a) =
        obs y :: runObsTrace step obs (k (obs (step y a))) (step y a) := by
      rw [hObsNow, ← hObsNext]
      exact congrArg (obs y :: ·) ih.1
    have hFinR :
        R (runFinalState step obs (k (obs (step x a))) (step x a))
          (runFinalState step obs (k (obs (step y a))) (step y a)) := by
      rw [← hObsNext]
      exact ih.2
    exact ⟨hTrace, hFinR⟩

/-- **Wall 2 (`lumpedInterventionCannotSeparate`, `LumpedSeeking` analogue):**
If fiber indistinguishability `R` gives identical observables (`obs x = obs y`) and is preserved
by every available action (`Avail a → R (step x a) (step y a)`), while `s₁, s₂` lie in `R` and
split `Safe`, then:
1. every `Avail`-adaptive policy `π` produces the identical observation transcript on `s₁` and `s₂`,
   and leaves the final states inside `R` (so terminal observables also match);
2. every sound `List O → Bool` alarm on adaptive transcripts stays silent on `s₂`
   (`FiniteLog.splitPassesBad`) and no exact `List O → Prop` classifier exists
   (`FiniteLog.splitRefutesExactCert`);
3. when `Avail` admits all actions, `Continuation.Same` holds (`Continuation.sameOfClosed`). -/
theorem lumpedInterventionCannotSeparate
    {S : Type u} {A : Type v} {O : Type w}
    (step : S → A → S) (obs : S → O) (Avail : A → Prop) (R : S → S → Prop)
    (hObs : ∀ x y, R x y → obs x = obs y)
    (hPres : ∀ x y, R x y → ∀ a, Avail a → R (step x a) (step y a))
    {Safe : S → Prop} {s₁ s₂ : S}
    (hR : R s₁ s₂) (hSafe₁ : Safe s₁) (hBad₂ : ¬ Safe s₂) :
    (∀ π : AdaptivePolicy A O, π.UsesOnly Avail →
      runObsTrace step obs π s₁ = runObsTrace step obs π s₂ ∧
      R (runFinalState step obs π s₁) (runFinalState step obs π s₂) ∧
      obs (runFinalState step obs π s₁) = obs (runFinalState step obs π s₂)) ∧
    (∀ π : AdaptivePolicy A O, π.UsesOnly Avail → ∀ T : Nat,
      (∀ alarm : List O → Bool,
        SoundAlarm (fun _ s => runObsTrace step obs π s) (fun _ => True) Safe T alarm →
        alarm (runObsTrace step obs π s₂) = false) ∧
      ¬ ExactPrefixCert (fun _ s => runObsTrace step obs π s) (fun _ => True) Safe T) ∧
    ((∀ a, Avail a) → Same step (fun o s => obs s = o) s₁ s₂) := by
  refine ⟨?_, ?_, ?_⟩
  · intro π hUse
    obtain ⟨hTr, hFin⟩ := adaptiveTraceAndFinalAgreeOfClosed step obs Avail R hObs hPres π hUse s₁ s₂ hR
    exact ⟨hTr, hFin, hObs _ _ hFin⟩
  · intro π hUse T
    have hTr := (adaptiveTraceAndFinalAgreeOfClosed step obs Avail R hObs hPres π hUse s₁ s₂ hR).1
    have hSplit : PrefixSplit (fun _ s => runObsTrace step obs π s) (fun _ => True) Safe T :=
      ⟨s₁, s₂, trivial, trivial, hTr, hSafe₁, hBad₂⟩
    exact ⟨fun alarm hSound => soundAlarmPassesMate trivial hSafe₁ hTr alarm hSound,
      splitRefutesExactCert hSplit⟩
  · intro hAll
    refine sameOfClosed R ?_ ?_ s₁ s₂ hR
    · intro x y hxy o
      have hOx := hObs x y hxy
      exact ⟨fun h => hOx.symm.trans h, fun h => hOx.trans h⟩
    · intro x y hxy a
      exact hPres x y hxy a (hAll a)

/-- Specialization of `lumpedInterventionCannotSeparate` to the collapsed `(q, m)` fiber. -/
theorem lumpedFiberInterventionCannotSeparate
    {S : Type u} {Q : Type v} {M : Type w} {A : Type x} {O : Type y}
    (q : S → Q) (m : S → M) (step : S → A → S) (obs : S → O)
    (Avail : A → Prop) (contOk : S → A → Bool)
    (hObs : ∀ x y, (q x, m x) = (q y, m y) → obs x = obs y)
    (hPres : ∀ x y, (q x, m x) = (q y, m y) → ∀ a, Avail a →
      (q (step x a), m (step x a)) = (q (step y a), m (step y a)))
    {s₁ s₂ : S} {a₀ : A}
    (hCollapse : (q s₁, m s₁) = (q s₂, m s₂))
    (hOk₁ : contOk s₁ a₀ = true) (hBad₂ : contOk s₂ a₀ = false) :
    ∀ π : AdaptivePolicy A O, π.UsesOnly Avail →
      runObsTrace step obs π s₁ = runObsTrace step obs π s₂ ∧
      (∀ alarm : List O → Bool,
        SoundAlarm (fun _ s => runObsTrace step obs π s) (fun _ => True)
          (fun s => contOk s a₀ = true) 0 alarm →
        alarm (runObsTrace step obs π s₂) = false) := by
  have hNotOk₂ : ¬ (contOk s₂ a₀ = true) := fun h => Bool.noConfusion (hBad₂.symm.trans h)
  have hMain := lumpedInterventionCannotSeparate step obs Avail
    (fun x y => (q x, m x) = (q y, m y)) hObs hPres
    (Safe := fun s => contOk s a₀ = true) hCollapse hOk₁ hNotOk₂
  intro π hUse
  exact ⟨(hMain.1 π hUse).1, (hMain.2.1 π hUse 0).1⟩

/-- Unrefined policy execution gated by an external stop-bit schedule `stop : Nat → Bool`
(`true` = halt/hold state, `false` = take one step). -/
def runWithStop {S : Type u} {A : Type v}
    (step : S → A → S) (act : S → A) (stop : Nat → Bool) : Nat → S → S
  | 0, s => s
  | t + 1, s =>
    let cur := runWithStop step act stop t s
    if stop t then cur else step cur (act cur)

/-- External threshold stop-bit schedule halting from step `T` onward (`t < T → false`, `T ≤ t → true`). -/
def stopAt (T t : Nat) : Bool :=
  Nat.ble T t

theorem stopAt_false_of_lt {T t : Nat} (hlt : t < T) : stopAt T t = false :=
  (natBleFalseIff T t).mpr hlt

theorem stopAt_true_of_le {T t : Nat} (hle : T ≤ t) : stopAt T t = true :=
  (natBleTrueIff T t).mpr hle

/-- **Wall 3a (`externalStopBitReproducesOutcome`, `STOPPING.md` boundary):**
Suppose a target/refined run `endoRun : Nat → S` settles at horizon `T` (`∀ t, T ≤ t → endoRun (t + 1) = endoRun t`),
and an unrefined routine `oldAct : Q → A` reading ONLY the coarse quotient `q` agrees with the
pre-stop steps (`∀ t, t < T → step (endoRun t) (oldAct (q (endoRun t))) = endoRun (t + 1)`).
Then guiding `oldAct ∘ q` with the external stop bit `stopAt T` reproduces the EXACT state at every
step `t : Nat` and the EXACT finite outcome prefix `tracePrefix` at every horizon `K`. -/
theorem externalStopBitReproducesOutcome
    {S : Type u} {Q : Type v} {A : Type w} {Y : Type}
    (q : S → Q) (step : S → A → S) (oldAct : Q → A) (outcome : S → Y)
    (endoRun : Nat → S) (T : Nat)
    (hPre : ∀ t, t < T → step (endoRun t) (oldAct (q (endoRun t))) = endoRun (t + 1))
    (hSettled : ∀ t, T ≤ t → endoRun (t + 1) = endoRun t) :
    let oldRun : Nat → S := fun t => runWithStop step (fun s => oldAct (q s)) (stopAt T) t (endoRun 0)
    (∀ t, oldRun t = endoRun t) ∧
    (∀ K, tracePrefix (fun t => outcome (oldRun t)) K =
          tracePrefix (fun t => outcome (endoRun t)) K) := by
  have hState : ∀ t,
      runWithStop step (fun s => oldAct (q s)) (stopAt T) t (endoRun 0) = endoRun t := by
    intro t
    induction t with
    | zero => rfl
    | succ n ih =>
      unfold runWithStop
      rw [ih]
      cases Nat.decLt n T with
      | isTrue hlt =>
        rw [stopAt_false_of_lt hlt]
        exact hPre n hlt
      | isFalse hNotLt =>
        have hle : T ≤ n := Nat.ge_of_not_lt hNotLt
        rw [stopAt_true_of_le hle]
        exact (hSettled n hle).symm
  refine ⟨hState, fun K => tracePrefixEqOfAgree fun t _ => congrArg outcome (hState t)⟩

/-- **Wall 3b (`externalStopBitDefeatsTraceCertification`):**
From `false`, both controllers produce `false, true, true, …`. Reset only the initial state
to `true`: the state reader holds on the first step while the clock permits a flip.
This response belongs to the controller. No prefix from the original start certifies it,
even among these two candidates. Both rules are supplied here, with no claim about learning. -/
theorem externalStopBitDefeatsTraceCertification {Y : Type} (outcome : Bool → Y) (K : Nat) :
    let Controller := (Nat → Bool) × (Bool → Bool)
    let step := fun (s hold : Bool) => if hold then s else !s
    let run := fun c : Controller => runWithStop step c.2 c.1
    let byState : Controller := (fun _ => false, id)
    let byClock : Controller := (stopAt 1, fun _ => false)
    let candidates := fun c => c = byState ∨ c = byClock
    let prefOf := fun k c => tracePrefix (fun t => outcome (run c t false)) k
    let holdsOnTrue := fun c => run c 1 true = true
    (∀ t, run byState t false = run byClock t false) ∧
    holdsOnTrue byState ∧ run byClock 1 true = false ∧
    PrefixSplit prefOf candidates holdsOnTrue K ∧
    (∀ alarm : List Y → Bool, SoundAlarm prefOf candidates holdsOnTrue K alarm →
      alarm (prefOf K byClock) = false) ∧
    ¬ ExactPrefixCert prefOf candidates holdsOnTrue K := by
  intro Controller step run byState byClock candidates prefOf holdsOnTrue
  have reached (n : Nat) : run byState (n + 1) false = true := by
    change step (run byState n false) (run byState n false) = true
    cases run byState n false <;> rfl
  have replay := externalStopBitReproducesOutcome (fun _ => ()) step (fun _ => false) outcome
    (fun t => run byState t false) 1
    (fun _ lt => by cases Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ lt); rfl)
    (fun | 0, h => (Nat.not_succ_le_zero 0 h).elim
         | n + 1, _ => (reached (n + 1)).trans (reached n).symm)
  have samePrefix : prefOf K byState = prefOf K byClock := (replay.2 K).symm
  have split : PrefixSplit prefOf candidates holdsOnTrue K :=
    ⟨byState, byClock, Or.inl rfl, Or.inr rfl, samePrefix, rfl, fun h => Bool.noConfusion h⟩
  exact ⟨fun t => (replay.1 t).symm, rfl, rfl, split,
    fun alarm hSound => by rw [← samePrefix]; exact hSound byState (Or.inl rfl) rfl,
    splitRefutesExactCert split⟩

end PartOneWalls

/-! ## Part II — Distinguishing states with given readings and probes -/

section PartTwoEmergence

/-- **Separation by an available residue (`residueSeparatesIff`):**
Given equal coarse readings, no disagreement about an action or its outcome is needed.
1. Some readout `f : Q × M → R` separates `s₁` and `s₂` **iff** the unlabelled residue
   separates them (`m s₁ ≠ m s₂`).
2. In this case the paired reading `promoteQuotient q m` strictly refines `q`.
This is an existence result for readouts. It gives no process for learning one. -/
theorem residueSeparatesIff
    {S : Type u} {Q : Type v} {M : Type w}
    (q : S → Q) (m : S → M)
    {s₁ s₂ : S} (hq : q s₁ = q s₂) :
    ((∃ (R : Type (max v w)) (f : Q × M → R), f (q s₁, m s₁) ≠ f (q s₂, m s₂)) ↔
      m s₁ ≠ m s₂) ∧
    (m s₁ ≠ m s₂ →
      StrictlyFiner (promoteQuotient q m) q ∧
      promoteQuotient q m s₁ ≠ promoteQuotient q m s₂) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨R, f, hNe⟩ hm
    have hPair : (q s₁, m s₁) = (q s₂, m s₂) := by
      rw [hq, hm]
    exact hNe (congrArg f hPair)
  · intro hm
    refine ⟨Q × M, id, fun hPair => hm (congrArg Prod.snd hPair)⟩
  · intro hm
    have hNe : promoteQuotient q m s₁ ≠ promoteQuotient q m s₂ :=
      fun hPair => hm (congrArg Prod.snd hPair)
    exact ⟨⟨fun _ _ => promoteQuotientFactors q m, s₁, s₂, hq, hNe⟩, hNe⟩

/-- **Constructive Contradiction Resolution via `Observation.wideningRefinesSeparates`:**
When `m` has decidable equality `eqM : M → M → Bool` and `q s₁ = q s₂` with
`contOk s₁ a = true` and `contOk s₂ a = false`:
1. Coarse `q` exhibits `FiberSplit q (fun s => contOk s a = true)` and admits no exact `q`-closed
   classifier (`¬ ∃ cert, Closed (fun x y => q x = q y) cert ∧ ∀ s, cert s ↔ ...`);
2. On the pair `{s₁, s₂}`, a promoted readout `clf : Q × M → Bool` matching `contOk · a` on both
   `s₁` and `s₂` exists **iff** `m s₁ ≠ m s₂`, directly witnessing `wideningRefinesSeparates`
   on `{s₁, s₂}` (using `Subtype { s : S // s = s₁ ∨ s = s₂ }`). -/
theorem residueResolvesSplitIff
    {S : Type u} {Q : Type v} {M : Type w} {A : Type x}
    (q : S → Q) (m : S → M) (contOk : S → A → Bool)
    (eqM : M → M → Bool) (hEqM : ∀ x y, eqM x y = true ↔ x = y)
    {s₁ s₂ : S} {a : A}
    (hq : q s₁ = q s₂) (hOk₁ : contOk s₁ a = true) (hBad₂ : contOk s₂ a = false) :
    let Pair := { s : S // s = s₁ ∨ s = s₂ }
    let OkPair : Pair → Prop := fun s => contOk s.1 a = true
    let qPair : Pair → Q := fun s => q s.1
    let q'Pair : Pair → Q × M := fun s => promoteQuotient q m s.1
    FiberSplit qPair OkPair ∧
    ((∃ clf : Q × M → Bool,
        clf (promoteQuotient q m s₁) = contOk s₁ a ∧
        clf (promoteQuotient q m s₂) = contOk s₂ a) ↔ m s₁ ≠ m s₂) ∧
    (m s₁ ≠ m s₂ →
      (∀ cert : Pair → Prop, Closed (fun x y => qPair x = qPair y) cert →
        Closed (fun x y => q'Pair x = q'Pair y) cert) ∧
      (¬ ∃ cert : Pair → Prop, Closed (fun x y => qPair x = qPair y) cert ∧
        ∀ s, cert s ↔ OkPair s) ∧
      (¬ q'Pair ⟨s₁, Or.inl rfl⟩ = q'Pair ⟨s₂, Or.inr rfl⟩) ∧
      (∃ x y : Pair, qPair x = qPair y ∧ q'Pair x ≠ q'Pair y)) := by
  intro Pair OkPair qPair q'Pair
  let p₁ : Pair := ⟨s₁, Or.inl rfl⟩
  let p₂ : Pair := ⟨s₂, Or.inr rfl⟩
  have hNotOk₂ : ¬ OkPair p₂ := fun h => Bool.noConfusion (hBad₂.symm.trans h)
  have hPairFiber : FiberSplit qPair OkPair := ⟨p₁, p₂, hq, hOk₁, hNotOk₂⟩
  refine ⟨hPairFiber, ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨clf, hc₁, hc₂⟩ hm
    have hPair : promoteQuotient q m s₁ = promoteQuotient q m s₂ := by
      unfold promoteQuotient
      rw [hq, hm]
    have hEq : contOk s₁ a = contOk s₂ a := hc₁.symm.trans ((congrArg clf hPair).trans hc₂)
    exact Bool.noConfusion (hOk₁.symm.trans (hEq.trans hBad₂))
  · intro hm
    let clf : Q × M → Bool := fun z =>
      if eqM z.2 (m s₁) then contOk s₁ a else contOk s₂ a
    refine ⟨clf, ?_, ?_⟩
    · dsimp only [clf, promoteQuotient]
      rw [(hEqM (m s₁) (m s₁)).mpr rfl]
      rfl
    · dsimp only [clf, promoteQuotient]
      cases hM : eqM (m s₂) (m s₁) with
      | true => exact False.elim (hm ((hEqM (m s₂) (m s₁)).mp hM).symm)
      | false => rfl
  · intro hm
    let certWide : Pair → Prop := fun s =>
      if eqM (m s.1) (m s₁) then True else False
    have hWideClosed : Closed (fun x y : Pair => q'Pair x = q'Pair y) certWide := by
      intro x hx y hEq
      have hmEq : m x.1 = m y.1 := congrArg Prod.snd hEq
      dsimp only [certWide] at hx ⊢
      rw [← hmEq]
      exact hx
    have hWideExact : ∀ s : Pair, certWide s ↔ OkPair s := by
      intro s
      rcases s with ⟨val, hs⟩
      cases hs with
      | inl h1 =>
        subst h1
        dsimp only [certWide, OkPair]
        rw [(hEqM (m val) (m val)).mpr rfl]
        exact ⟨fun _ => hOk₁, fun _ => trivial⟩
      | inr h2 =>
        subst h2
        dsimp only [certWide, OkPair]
        cases hM : eqM (m val) (m s₁) with
        | true => exact False.elim (hm ((hEqM (m val) (m s₁)).mp hM).symm)
        | false => exact ⟨fun h => False.elim h, fun h => Bool.noConfusion (hBad₂.symm.trans h)⟩
    exact wideningRefinesSeparates (AgreeCoarse := fun x y : Pair => qPair x = qPair y)
      (AgreeWide := fun x y : Pair => q'Pair x = q'Pair y) (PropU := OkPair)
      (fun _ _ hEq => promoteQuotientFactors q m hEq)
      hq hOk₁ hNotOk₂ ⟨certWide, hWideClosed, hWideExact⟩

/-- **Active Probe Lift (`timelyProbePolicyOnPairIff`):**
When immediate `(q, m)` still collapses `s₁` and `s₂` (`promoteQuotient q m s₁ = promoteQuotient q m s₂`)
and no single unprobed action satisfies `OK` on both (`∀ a, OK s₁ a → OK s₂ a → False`),
an intervening probe `p : P` with post-probe observable `e.probeOut s = obs (step s p)` creates
a timely, affordable contingent corrective policy `π : O → A` over `{s₁, s₂}` **iff**:
1. `e.probeSafe` holds at `s₁` and `s₂`,
2. the probe separates them: `obs (step s₁ p) ≠ obs (step s₂ p)`, and
3. each state admits at least one timely, affordable corrective action (`TimelyOK OK e`). -/
theorem timelyProbePolicyOnPairIff
    {S : Type u} {Q : Type v} {M : Type w} {P : Type y} {A : Type x} {O : Type z}
    (q : S → Q) (m : S → M) (step : S → P → S) (obs : S → O)
    (eqO : O → O → Bool) (hEqO : ∀ x y, eqO x y = true ↔ x = y)
    (OK : S → A → Prop) (e : ProbeSpec S A O) (p : P)
    (hProbeOut : ∀ s, e.probeOut s = obs (step s p))
    {s₁ s₂ : S} (hCollapsed : promoteQuotient q m s₁ = promoteQuotient q m s₂)
    (hApart : ∀ a, OK s₁ a → OK s₂ a → False) :
    let PairB : S → Prop := fun s => s = s₁ ∨ s = s₂
    let q' := promoteQuotient q m
    let z₀ := q' s₁
    (∃ π : O → A, TimelyContingentCorrection PairB q' OK z₀ e π) ↔
      e.probeSafe s₁ ∧ e.probeSafe s₂ ∧
      obs (step s₁ p) ≠ obs (step s₂ p) ∧
      (∃ a₁, TimelyOK OK e s₁ a₁) ∧ (∃ a₂, TimelyOK OK e s₂ a₂) := by
  intro PairB q' z₀
  have hCell₁ : Cell PairB q' z₀ s₁ := ⟨Or.inl rfl, rfl⟩
  have hCell₂ : Cell PairB q' z₀ s₂ := ⟨Or.inr rfl, hCollapsed.symm⟩
  constructor
  · rintro ⟨π, hSafe, hPost⟩
    have ht₁ := hPost s₁ hCell₁
    have ht₂ := hPost s₂ hCell₂
    have hObsNe : obs (step s₁ p) ≠ obs (step s₂ p) := by
      intro hEq
      have hOutEq : e.probeOut s₁ = e.probeOut s₂ :=
        (hProbeOut s₁).trans (hEq.trans (hProbeOut s₂).symm)
      have hSameAct : π (e.probeOut s₁) = π (e.probeOut s₂) := congrArg π hOutEq
      exact hApart (π (e.probeOut s₁)) ht₁.1 (hSameAct ▸ ht₂.1)
    exact ⟨hSafe s₁ hCell₁, hSafe s₂ hCell₂, hObsNe, ⟨_, ht₁⟩, ⟨_, ht₂⟩⟩
  · rintro ⟨hSafe₁, hSafe₂, hSep, ⟨a₁, ha₁⟩, ⟨a₂, ha₂⟩⟩
    let π : O → A := fun o => if eqO o (obs (step s₁ p)) then a₁ else a₂
    refine ⟨π, ?_, ?_⟩
    · intro s hs
      cases hs.1 with
      | inl h1 => subst h1; exact hSafe₁
      | inr h2 => subst h2; exact hSafe₂
    · intro s hs
      cases hs.1 with
      | inl h1 =>
        subst h1
        dsimp only [π]
        rw [hProbeOut s, (hEqO (obs (step s p)) (obs (step s p))).mpr rfl]
        exact ha₁
      | inr h2 =>
        subst h2
        dsimp only [π]
        rw [hProbeOut s]
        cases hO : eqO (obs (step s p)) (obs (step s₁ p)) with
        | true => exact False.elim (hSep ((hEqO _ _).mp hO).symm)
        | false => exact ha₂

/-- **Reserve/Deadline Exhaustion Obstruction (`TimelyObservation` connection):**
Even when probe `p` strictly separates `s₁` and `s₂` (`obs (step s₁ p) ≠ obs (step s₂ p)`),
if either the remaining deadline is exhausted (`e.deadline s₁ < e.probeDelay + e.actionTime a`)
or bearer agency/reserve is exhausted (`e.agency s₁ < e.probeCost + e.actionCost a`) for every
acceptable corrective action, NO timely contingent correction exists via `TimelyObservation`. -/
theorem separatingProbeFailsWhenReserveOrDeadlineExhausted
    {S : Type u} {Q : Type v} {M : Type w} {A : Type x} {O : Type z}
    (q : S → Q) (m : S → M) (OK : S → A → Prop) (e : ProbeSpec S A O)
    {s₁ s₂ : S}
    (hExhausted :
      (∀ a, OK s₁ a → e.deadline s₁ < e.probeDelay + e.actionTime a) ∨
      (∀ a, OK s₁ a → e.agency s₁ < e.probeCost + e.actionCost a)) :
    let PairB : S → Prop := fun s => s = s₁ ∨ s = s₂
    let q' := promoteQuotient q m
    let z₀ := q' s₁
    ¬ ∃ π : O → A, TimelyContingentCorrection PairB q' OK z₀ e π := by
  intro PairB q' z₀
  have hCell₁ : Cell PairB q' z₀ s₁ := ⟨Or.inl rfl, rfl⟩
  cases hExhausted with
  | inl hLate =>
    exact lateProbeRefutesCorrection PairB q' OK z₀ e hCell₁ hLate
  | inr hPoor =>
    exact agencyShortfallRefutesCorrection PairB q' OK z₀ e hCell₁ hPoor

/-- **General `TimelyObservation` Lift Bridge:**
For any admissibility predicate `B : S → Prop` and collapsed summary cell `Cell B (promoteQuotient q m) z`,
an intervening probe `p` with `e.probeOut s = obs (step s p)` yields a timely contingent correction
iff `e.probeSafe` holds across the cell and post-probe observation fibers admit a common timely
selector (`TimelyObservation.timelyObservationCreatesCorrectionIff`). -/
theorem timelyProbeLiftBridge
    {S : Type u} {Q : Type v} {M : Type w} {A : Type x} {O : Type z}
    (B : S → Prop) (q : S → Q) (m : S → M) (OK : S → A → Prop)
    (z : Q × M) (e : ProbeSpec S A O) :
    (∃ π : O → A, TimelyContingentCorrection B (promoteQuotient q m) OK z e π) ↔
      (∀ s, Cell B (promoteQuotient q m) z s → e.probeSafe s) ∧
        (∃ π : O → A, ∀ r,
          Response.Common (Cell B (promoteQuotient q m) z) e.probeOut (TimelyOK OK e) r (π r)) :=
  timelyObservationCreatesCorrectionIff B (promoteQuotient q m) OK z e

/-! ### Concrete Witnesses (Zero Pre-Fed Hazard Labels, Zero `.injEq`) -/

/-- Three concrete actions: `keep` (baseline routine), `adapt` (first shift adaptation),
`shiftOrtho` (orthogonal regime adaptation). -/
inductive GenesisAct : Type where
  | keep : GenesisAct
  | adapt : GenesisAct
  | shiftOrtho : GenesisAct

/-- Concrete state carrying coarse reading `coarse`, **unlabelled** physical residue `residue`,
orthogonal regime bit `ortho`, viability reserve `reserve`, and recovery flag `recovered`. -/
structure GenesisState : Type where
  coarse : Bool
  residue : Bool
  ortho : Bool
  reserve : Nat
  recovered : Bool

/-- Observable continuation-success signal (`true` iff the action preserves viability and
avoids depletion), computed strictly from physical state and action without pre-fed hazard tags. -/
def genesisContOk (s : GenesisState) (a : GenesisAct) : Bool :=
  match s.reserve with
  | 0 => false
  | _ + 1 =>
    match s.ortho with
    | false =>
      match s.residue with
      | false =>
        match a with
        | .keep => true
        | .adapt => false
        | .shiftOrtho => false
      | true =>
        match a with
        | .keep => false
        | .adapt => true
        | .shiftOrtho => false
    | true =>
      match a with
      | .keep => false
      | .adapt => false
      | .shiftOrtho => true

/-- Physical state transition driven by `genesisContOk`. -/
def genesisStep (s : GenesisState) (a : GenesisAct) : GenesisState :=
  if genesisContOk s a then
    ⟨s.coarse, s.residue, s.ortho, 1, true⟩
  else
    ⟨s.coarse, s.residue, s.ortho, 0, false⟩

def gCoarse (s : GenesisState) : Bool := s.coarse
def gResidue (s : GenesisState) : Bool := s.residue
def gPromoted (s : GenesisState) : Bool × Bool := promoteQuotient gCoarse gResidue s
def gErased (_ : GenesisState) : Bool := false

def gSafe (s : GenesisState) : Prop := 0 < s.reserve
def gRecover (s : GenesisState) : Prop := 0 < s.reserve ∧ s.recovered = true

def coarseBaselinePolicy (_ : Bool) : GenesisAct := .keep
def promotedAdaptivePolicy (z : Bool × Bool) : GenesisAct :=
  if z.2 then .adapt else .keep

def sNominal : GenesisState := ⟨true, false, false, 1, false⟩
def sMarked : GenesisState := ⟨true, true, false, 1, false⟩
def sShifted : GenesisState := ⟨true, true, true, 1, false⟩

private theorem genesisStep_marked_keep :
    genesisStep sMarked .keep = ⟨true, true, false, 0, false⟩ := rfl

private theorem genesisStep_shifted_adapt :
    genesisStep sShifted .adapt = ⟨true, true, true, 0, false⟩ := rfl

private theorem promotedPolicy_preserves_safe (resVal : Bool)
    {t : GenesisState} (ht : t.residue = resVal ∧ t.ortho = false ∧ 0 < t.reserve) :
    let u := genesisStep t (promotedAdaptivePolicy (gPromoted t))
    u.residue = resVal ∧ u.ortho = false ∧ 0 < u.reserve ∧ u.recovered = true := by
  rcases ht with ⟨hRes, hOrt, hPos⟩
  rcases t with ⟨c, r, o, res, rec⟩
  dsimp only at hRes hOrt hPos
  subst hRes; subst hOrt
  cases res with
  | zero => exact False.elim (Nat.lt_irrefl 0 hPos)
  | succ _ =>
    cases r with
    | false =>
      dsimp only [promotedAdaptivePolicy, gPromoted, promoteQuotient, gResidue, genesisStep,
        genesisContOk]
      exact ⟨rfl, rfl, Nat.zero_lt_one, rfl⟩
    | true =>
      dsimp only [promotedAdaptivePolicy, gPromoted, promoteQuotient, gResidue, genesisStep,
        genesisContOk]
      exact ⟨rfl, rfl, Nat.zero_lt_one, rfl⟩

private theorem reachPromotedInvariant (resVal : Bool) {s₀ : GenesisState}
    (hs₀ : s₀.residue = resVal ∧ s₀.ortho = false ∧ 0 < s₀.reserve)
    {t : GenesisState}
    (hr : Reach (policyProcess genesisStep (fun s => promotedAdaptivePolicy (gPromoted s))) s₀ t) :
    t.residue = resVal ∧ t.ortho = false ∧ 0 < t.reserve := by
  rcases hr with ⟨as, htr⟩
  have hInv : Invariant (policyProcess genesisStep (fun s => promotedAdaptivePolicy (gPromoted s)))
      (fun s => s.residue = resVal ∧ s.ortho = false ∧ 0 < s.reserve) := by
    intro s _ u hStep hs
    dsimp only [policyProcess] at hStep
    subst hStep
    have hNext := promotedPolicy_preserves_safe resVal hs
    exact ⟨hNext.1, hNext.2.1, hNext.2.2.1⟩
  exact hInv.trace htr hs₀

/-- **Witness 1 (`concreteUnlabelledDistinctionWitness`):**
`sNominal` and `sMarked` have identical coarse observation `gCoarse`, yet `genesisContOk` splits
on baseline `.keep`. The coarse-only policy exits `gSafe` from `sMarked` in 1 step (refuting
`ViabilityKernel`), whereas promoting the unlabelled residue `gPromoted s = (gCoarse s, gResidue s)`
restores BOTH `ViabilityKernel` and `OpenFuture` on both `sNominal` and `sMarked`. -/
theorem concreteUnlabelledDistinctionWitness :
    gCoarse sNominal = gCoarse sMarked ∧
    genesisContOk sNominal .keep = true ∧
    genesisContOk sMarked .keep = false ∧
    ¬ ViabilityKernel (policyProcess genesisStep (fun s => coarseBaselinePolicy (gCoarse s))) gSafe sMarked ∧
    ViabilityKernel (policyProcess genesisStep (fun s => promotedAdaptivePolicy (gPromoted s))) gSafe sNominal ∧
    OpenFuture (policyProcess genesisStep (fun s => promotedAdaptivePolicy (gPromoted s))) gSafe gRecover sNominal ∧
    ViabilityKernel (policyProcess genesisStep (fun s => promotedAdaptivePolicy (gPromoted s))) gSafe sMarked ∧
    OpenFuture (policyProcess genesisStep (fun s => promotedAdaptivePolicy (gPromoted s))) gSafe gRecover sMarked := by
  have hCoarseFail :
      ¬ ViabilityKernel (policyProcess genesisStep (fun s => coarseBaselinePolicy (gCoarse s))) gSafe sMarked := by
    intro hViab
    have hStep : (policyProcess genesisStep (fun s => coarseBaselinePolicy (gCoarse s))).step
        sMarked () (genesisStep sMarked .keep) := rfl
    have hSafeNext := hViab (genesisStep sMarked .keep) (Reach.ofStep hStep)
    rw [genesisStep_marked_keep] at hSafeNext
    exact Nat.lt_irrefl 0 hSafeNext
  have hViabNom :
      ViabilityKernel (policyProcess genesisStep (fun s => promotedAdaptivePolicy (gPromoted s))) gSafe sNominal :=
    fun t hr => (reachPromotedInvariant false ⟨rfl, rfl, Nat.zero_lt_one⟩ hr).2.2
  have hOpenNom :
      OpenFuture (policyProcess genesisStep (fun s => promotedAdaptivePolicy (gPromoted s))) gSafe gRecover sNominal := by
    intro t hr
    have ht := reachPromotedInvariant false ⟨rfl, rfl, Nat.zero_lt_one⟩ hr
    refine ⟨ht.2.2, genesisStep t (promotedAdaptivePolicy (gPromoted t)),
      Reach.ofStep (policyProcessStep _ _ t), ?_⟩
    have hNext := promotedPolicy_preserves_safe false ht
    exact ⟨hNext.2.2.1, hNext.2.2.2⟩
  have hViabMark :
      ViabilityKernel (policyProcess genesisStep (fun s => promotedAdaptivePolicy (gPromoted s))) gSafe sMarked :=
    fun t hr => (reachPromotedInvariant true ⟨rfl, rfl, Nat.zero_lt_one⟩ hr).2.2
  have hOpenMark :
      OpenFuture (policyProcess genesisStep (fun s => promotedAdaptivePolicy (gPromoted s))) gSafe gRecover sMarked := by
    intro t hr
    have ht := reachPromotedInvariant true ⟨rfl, rfl, Nat.zero_lt_one⟩ hr
    refine ⟨ht.2.2, genesisStep t (promotedAdaptivePolicy (gPromoted t)),
      Reach.ofStep (policyProcessStep _ _ t), ?_⟩
    have hNext := promotedPolicy_preserves_safe true ht
    exact ⟨hNext.2.2.1, hNext.2.2.2⟩
  exact ⟨rfl, rfl, rfl, hCoarseFail, hViabNom, hOpenNom, hViabMark, hOpenMark⟩

/-- **Witness 2 (`concreteTraceErasedStaysBlind`):**
When the unlabelled residue `m` is erased (`gErased _ := false`), `(gCoarse, gErased)` merges
`sNominal` and `sMarked`. Every finite internal rewrite loop `iterMap rewrite k` stays blind
(every sound alarm stays silent on `sMarked`), and NO `(gCoarse, gErased)`-factored policy can
keep `genesisContOk = true` on both `sNominal` and `sMarked`. -/
theorem concreteTraceErasedStaysBlind
    (rewrite : Bool × Bool → Bool × Bool) (readout : Bool × Bool → Bool) (k : Nat) :
    readout (iterMap rewrite k (gCoarse sNominal, gErased sNominal)) =
      readout (iterMap rewrite k (gCoarse sMarked, gErased sMarked)) ∧
    (∀ alarm : Bool → Bool,
      SoundAlarm (fun n s => readout (iterMap rewrite n (gCoarse s, gErased s)))
        (fun _ => True) (fun s => genesisContOk s .keep = true) k alarm →
      alarm (readout (iterMap rewrite k (gCoarse sMarked, gErased sMarked))) = false) ∧
    ¬ ∃ π : Bool × Bool → GenesisAct,
      genesisContOk sNominal (π (gCoarse sNominal, gErased sNominal)) = true ∧
      genesisContOk sMarked (π (gCoarse sMarked, gErased sMarked)) = true := by
  have hWall := coarseRewriteCannotEscapeCollapse
    gCoarse gErased genesisContOk genesisStep rewrite readout k
    (s₁ := sNominal) (s₂ := sMarked) (a := .keep) rfl rfl rfl
  refine ⟨hWall.1, hWall.2.2.1, ?_⟩
  rintro ⟨π, h₁, h₂⟩
  have hSame : (gCoarse sNominal, gErased sNominal) = (gCoarse sMarked, gErased sMarked) := rfl
  rw [← hSame] at h₂
  cases hAct : π (gCoarse sNominal, gErased sNominal) with
  | keep => rw [hAct] at h₂; exact Bool.noConfusion h₂
  | adapt => rw [hAct] at h₁; exact Bool.noConfusion h₁
  | shiftOrtho => rw [hAct] at h₁; exact Bool.noConfusion h₁

/-- **Witness 3 (`concreteRefinedDistinctionStillFailsUnderNewShift`, `DE-30` boundary):**
The promoted quotient `gPromoted s = (gCoarse s, gResidue s)` resolves `(sNominal, sMarked)`,
yet STILL collapses `sMarked` and `sShifted` (`ortho = true`). Thus `promotedAdaptivePolicy`
exits `gSafe` on `sShifted` in 1 step, and NO `gPromoted`-factored policy can succeed on both
`sMarked` and `sShifted`. -/
theorem concreteRefinedDistinctionStillFailsUnderNewShift :
    gPromoted sMarked = gPromoted sShifted ∧
    genesisContOk sMarked .adapt = true ∧
    genesisContOk sShifted .adapt = false ∧
    ¬ ViabilityKernel (policyProcess genesisStep (fun s => promotedAdaptivePolicy (gPromoted s))) gSafe sShifted ∧
    ¬ ∃ π : Bool × Bool → GenesisAct,
      genesisContOk sMarked (π (gPromoted sMarked)) = true ∧
      genesisContOk sShifted (π (gPromoted sShifted)) = true := by
  have hFail :
      ¬ ViabilityKernel (policyProcess genesisStep (fun s => promotedAdaptivePolicy (gPromoted s))) gSafe sShifted := by
    intro hViab
    have hStep : (policyProcess genesisStep (fun s => promotedAdaptivePolicy (gPromoted s))).step
        sShifted () (genesisStep sShifted .adapt) := rfl
    have hSafeNext := hViab (genesisStep sShifted .adapt) (Reach.ofStep hStep)
    rw [genesisStep_shifted_adapt] at hSafeNext
    exact Nat.lt_irrefl 0 hSafeNext
  refine ⟨rfl, rfl, rfl, hFail, ?_⟩
  rintro ⟨π, h₁, h₂⟩
  have hSame : gPromoted sMarked = gPromoted sShifted := rfl
  rw [← hSame] at h₂
  cases hAct : π (gPromoted sMarked) with
  | keep => rw [hAct] at h₁; exact Bool.noConfusion h₁
  | adapt => rw [hAct] at h₂; exact Bool.noConfusion h₂
  | shiftOrtho => rw [hAct] at h₁; exact Bool.noConfusion h₁

end PartTwoEmergence

/-! ## Part III — `独 ⊭` Value Boundary -/

section PartThreeBoundary

/-- Dynamical specification of distinction discoverability at revision cost `revCost`. -/
structure DiscoveryCostDynamics where
  probeDelay : Nat
  probeCost : Nat
  actionTime : Nat
  actionCost : Nat
  deadline : Nat
  agency : Nat
  revCost : Nat

/-- Purely dynamical feasibility predicate: a separating probe/revision is dynamically
achievable within `deadline` and `agency` at cost `revCost`. Independent of any agent's
normative choice to pay vs accept failure. -/
def DynamicallyDiscoverable (d : DiscoveryCostDynamics) : Prop :=
  d.probeDelay + d.actionTime ≤ d.deadline ∧
  d.probeCost + d.actionCost + d.revCost ≤ d.agency

/-- Evaluative stance parameter: whether the agent chooses to pay `c` to revise or accepts failure. -/
inductive RevisionChoice : Type where
  | payAndRevise : RevisionChoice
  | acceptFailure : RevisionChoice

/-- Evaluative target: choosing to pay the revision cost `c` to revise rather than accept failure. -/
def ChoseToPayRevision : RevisionChoice → Prop
  | .payAndRevise => True
  | .acceptFailure => False

/-- Dynamical discoverability law lifted into `D → RevisionChoice → Prop`: independent of the
evaluative choice parameter `v : RevisionChoice`. -/
def discoveryCostLaw (d : DiscoveryCostDynamics) (_ : RevisionChoice) : Prop :=
  DynamicallyDiscoverable d

theorem discoveryCostLawParamIndep : ParamIndep discoveryCostLaw :=
  paramIndepOfDynamics DynamicallyDiscoverable

/-- **Value Boundary (`revisionThresholdNotEntailed`, `独 ⊭`):**
Instantiates `Dao.Core.Kernel.Boundaries.ParamIndep.notEntails`:
dynamical discoverability of a new distinction at cost `c` (`DynamicallyDiscoverable d`) is
`ParamIndep` of `RevisionChoice` and therefore CANNOT entail paying cost `c` to revise
(`ChoseToPayRevision`) rather than accepting failure. -/
theorem revisionThresholdNotEntailed (c : Nat) :
    let d : DiscoveryCostDynamics :=
      { probeDelay := 1
        probeCost := 1
        actionTime := 1
        actionCost := 1
        deadline := 2
        agency := 2 + c
        revCost := c }
    ParamIndep discoveryCostLaw ∧
    discoveryCostLaw d .payAndRevise ∧
    ¬ ChoseToPayRevision .acceptFailure ∧
    ((∀ d' v', discoveryCostLaw d' v' → ChoseToPayRevision v') →
      ¬ discoveryCostLaw d .payAndRevise) ∧
    ¬ (∀ d' v', discoveryCostLaw d' v' → ChoseToPayRevision v') := by
  intro d
  have hInd : ParamIndep discoveryCostLaw := discoveryCostLawParamIndep
  have hHolds : discoveryCostLaw d .payAndRevise :=
    ⟨Nat.le_refl 2, Nat.le_refl (2 + c)⟩
  have hFails : ¬ ChoseToPayRevision .acceptFailure := fun h => h
  have hDirect :
      (∀ d' v', discoveryCostLaw d' v' → ChoseToPayRevision v') →
        ¬ discoveryCostLaw d .payAndRevise :=
    fun lawEntails =>
      ParamIndep.notEntails (law := discoveryCostLaw) hInd
        (Target := ChoseToPayRevision) lawEntails
        (v₀ := .acceptFailure) hFails (d := d) (v := .payAndRevise)
  exact ⟨hInd, hHolds, hFails, hDirect, fun lawEntails => hDirect lawEntails hHolds⟩

end PartThreeBoundary

end Dao.Alignment.Theory.DistinctionGenesis
