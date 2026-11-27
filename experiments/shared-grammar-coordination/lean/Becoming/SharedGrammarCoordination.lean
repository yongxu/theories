import Becoming.Frame
import Becoming.CommonResponse
import Becoming.Viability
import Becoming.ClosedCapture
import Becoming.PacedStock
import Becoming.DownstreamConcernAndMediatedReturn

/-!
# Shared Grammar Coordination: Cross-Paradigm Translation, Closed-Loop Separation, and Core Reuses

AI-written (28 November 2026). Pure `0`-axiom Lean 4 module compiled via `scratch_build.py`
against `Becoming.Frame`, `Becoming.CommonResponse`, `Becoming.Viability`, `Becoming.ClosedCapture`,
`Becoming.PacedStock`, and `Becoming.DownstreamConcernAndMediatedReturn` (empty axiom report across
every declaration; zero market words).

Formalizes five modular results on how a checkable shared grammar bridges incompatible local
paradigms—and where shared grammars still break:

1. **Cross-Paradigm Translation & Quotient Blindness (joining `Becoming.Frame` & `Becoming.CommonResponse`):**
   - `common_response_both_iff_union`: a response workable under two paradigm readings simultaneously
     (each acting locally on its own indistinguishability relation) is equivalent to a common
     response (`«共应»`) over their union relation.
   - `public_grammar_blind_of_fiber_split` (via `Becoming.agree_refutes_factorizing_cert`): any
     shared public map merging viable and collapsing states refutes every sound-and-complete
     public-only monitor.
   - `faithful_public_grammar_iff_fibers` (via `Becoming.exactSummary_iff_fibers`): a shared public
     grammar faithfully decodes all paradigm queries iff its fibers preserve `ContextEq`.
   - `widening_public_grammar_heals_iff` (via `Becoming.widening_heals_iff`; note the upstream
     equivalence depends on `wide` while carrying `hRefines` in its signature).
   - Corollary (`slogan_reading_eq`, `slogan_adds_no_viability`): appending any state-invariant
     message (`IsConstantSlogan`) leaves quotient indistinguishability unchanged.
2. **Closed-Loop Separation & Pooled 1-Bit Written Invariant (`PlantState`):**
   - On `PlantState := { phase : Bool, reserve : Nat, service : Nat }`, the urgent indicator
     `isLowReserve r := natLtBool r 4` is **computed directly from the numerical reserve** (no
     disconnected Boolean).
   - Safe operation requires BOTH `2 ≤ reserve` AND `1 ≤ service`:
     - Under low reserve (`r < 4`), failing to conserve (`a = false`) drains `reserve` by `2`
       (crashing `r = 3` to `1 < 2`); conserving (`a = true`) restores `r + 2` with `service = 1`.
     - Under healthy reserve (`4 ≤ r`), blind throttling (`a = true`) drops `service` to `0 < 1`;
       normal operation (`a = false`) delivers `service = 2` with `reserve - 1`.
   - Paradigm A reads `obsA st := st.phase`; Paradigm B reads `obsB st := xorBool st.phase (isLowReserve st.reserve)`.
   - **Four sharp closed-loop impossibilities** (all proved dynamically on `detProcess`, not merely
     statically):
     - `no_always_false_policy_viable`: always pushing crashes low-reserve starts.
     - `no_always_true_policy_viable`: blind constant throttling crashes healthy starts on service.
     - `no_obsA_policy_closed_loop_viable`: NO memoryless policy reading only `obsA` preserves
       `PlantSafe` across all safe starts (`3 ≤ reserve ∧ 1 ≤ service`).
     - `no_obsB_policy_closed_loop_viable`: NO memoryless policy reading only `obsB` preserves
       `PlantSafe` across all safe starts.
     - Plus static `«共应»` impossibility (`unbridged_local_union_has_no_common_response`): no single
       response works locally under both `obsA` and `obsB`.
   - **Constructive pooled restoration:** Combining `(obsA st, obsB st)` via `writtenReserve st :=
     xorBool (obsA st) (obsB st)` recovers `isLowReserve st.reserve` (`writtenReserve_eq_isLow`).
     Publishing that single computed bit lets both paradigms act safely locally and certifies an
     infinite closed-loop `Viability.Certificate` / `Viability.Kernel` for `PlantSafe` from every
     start with `3 ≤ reserve ∧ 1 ≤ service` (`pooled_written_invariant_viable_forever`).
3. **Cadence-Lag Translation Wall (direct downward reuse of `Becoming.PacedStock`):**
   - `paced_grammar_slack_certifies_fine_kernel`: lifts `PacedStock.slack_certifies_fine_kernel`
     to block-cadence shared-grammar protocols.
   - `paced_grammar_cadence_dichotomy_witness`: directly re-exports the sharp `PacedStock`
     identification-vs-rescue impossibility (`x₀ = 20`, `L < 5` vs `5 ≤ L`) paired with its
     feasible counterpart (`x₀ = 52`, `L = 3`).
4. **Captured Shared Grammar (direct downward reuse of `Becoming.ClosedCapture`):**
   - `captured_grammar_outlives_unread_loss` & `loss_witness_turns_captured_grammar`: directly
     instantiate `ClosedCapture.lock_outlives_loss` and `ClosedCapture.turned_by_loss` under
     locked-start and accruing-loss hypotheses.
5. **One-Way Dependent Firewall (direct downward reuse of `Becoming.DownstreamConcernAndMediatedReturn`):**
   - `shared_grammar_one_way_firewall`: directly instantiates
     `DownstreamConcernAndMediatedReturn.true_one_way_drain_indifference` — when no return edge
     connects a one-way downstream node back to the shared-grammar upstream channel, every
     upstream-only coordinator executes identical orbits across downstream states, its updater
     keeps weight `0` on that node forever, and no dynamical law satisfied by it entails
     `Unrestricted` significance (honest parameter-independence boundary: a law that does not
     mention significance cannot fix it).

## Rule 2 Boundary
Parts 1–5 are modular theorems over their stated discrete models (they are NOT a single combined
meta-theorem claiming one plant simultaneously instantiates all five structures unless explicitly
joined). Whether any real human–AI protocol, organization, or translation satisfies these exact
premises is an empirical question.
-/

namespace Becoming

namespace SharedGrammarCoordination

open Generative

universe u v w

/-! ## Part 1: Cross-Paradigm Translation, Quotient Blindness & Constant-Slogan Corollary -/

/-- Indistinguishability relation induced by an observation / paradigm map `obs : S → L`. -/
abbrev readingOf {S : Type u} {L : Type v} (obs : S → L) : «际» S :=
  fun s t => obs s = obs t

/-- Union of two paradigm readings: two states are linked if either paradigm cannot tell them apart
    locally. A common response over `unionReading` must be executable locally by each paradigm alone
    (this is coarser than pooling `(obsA, obsB)`). -/
abbrev unionReading {S : Type u} (E₁ E₂ : «际» S) : «际» S :=
  fun s t => E₁ s t ∨ E₂ s t

/-- A response `J` is simultaneously common over both paradigm readings `E₁` and `E₂`
    iff it is common over their union reading `unionReading E₁ E₂`. -/
theorem common_response_both_iff_union {S : Type u} {A : Type v}
    (E₁ E₂ : «际» S) (G : A → S → Prop) (J : A → S → Prop) :
    («共应» E₁ G J ∧ «共应» E₂ G J) ↔ «共应» (unionReading E₁ E₂) G J :=
  ⟨fun ⟨⟨hIn, hCov, hCl₁⟩, ⟨_, _, hCl₂⟩⟩ =>
     ⟨hIn, hCov, fun a x y hx hU =>
       match hU with
       | Or.inl h1 => hCl₁ a x y hx h1
       | Or.inr h2 => hCl₂ a x y hx h2⟩,
   fun ⟨hIn, hCov, hClU⟩ =>
     ⟨⟨hIn, hCov, fun a x y hx h1 => hClU a x y hx (Or.inl h1)⟩,
      ⟨hIn, hCov, fun a x y hx h2 => hClU a x y hx (Or.inr h2)⟩⟩⟩

/-- **Quotient Translation Blindness:** Directly through Tier 0a `Becoming.agree_refutes_factorizing_cert`,
    if a shared public grammar `pub : S → G` assigns the same code to a viable state `s₁` and a
    collapsing state `s₂`, then no monitor factoring through `pub` can be both sound and complete. -/
theorem public_grammar_blind_of_fiber_split {S : Type u} {G : Type v}
    (pub : S → G) (Viable : S → Prop) {s₁ s₂ : S}
    (hSameCode : pub s₁ = pub s₂) (hYes : Viable s₁) (hNo : ¬ Viable s₂)
    (mon : G → Prop) :
    ((∀ s, mon (pub s) → Viable s) → ¬ mon (pub s₁)) ∧
    ((∀ s, Viable s → mon (pub s)) → mon (pub s₂)) ∧
    ¬ ((∀ s, Viable s → mon (pub s)) ∧ (∀ s, mon (pub s) → Viable s)) :=
  agree_refutes_factorizing_cert (Agree := readingOf pub) (PropU := Viable)
    hSameCode hYes hNo (fun s => mon (pub s))
    (fun _ _ hEq hMon =>
      have hPub : pub _ = pub _ := hEq
      Eq.subst (motive := fun g => mon g) hPub hMon)

/-- **Faithful Cross-Paradigm Translation Iff Fibers Preserve Context Equivalence:**
    Directly lifts Tier 0a `Becoming.exactSummary_iff_fibers`. -/
theorem faithful_public_grammar_iff_fibers {C : Type u} {S : Type v} {G : Type w}
    (query : C → S → Prop) (pub : S → G) :
    ExactSummary query pub ↔ ∀ s t, pub s = pub t → ContextEq query s t :=
  exactSummary_iff_fibers query pub

/-- **Widening a Shared Grammar Heals Blindness Iff Viability Respects the Finer Code:**
    Directly lifts Tier 0a `Becoming.widening_heals_iff` (which takes `hRefines` in its upstream
    signature while the equivalence depends on `wide`). -/
theorem widening_public_grammar_heals_iff {S : Type u} {G₁ G₂ : Type v}
    (coarse : S → G₁) (wide : S → G₂) (Viable : S → Prop)
    (hRefines : ∀ x y, wide x = wide y → coarse x = coarse y) :
    (∃ cert : S → Prop, Respects (readingOf wide) cert ∧ ∀ s, cert s ↔ Viable s) ↔
    Respects (readingOf wide) Viable :=
  widening_heals_iff (AgreeCoarse := readingOf coarse) (AgreeWide := readingOf wide)
    (PropU := Viable) hRefines

/-- A constant message assigns the same token to every state. -/
def IsConstantSlogan {S : Type u} {Msg : Type v} (slogan : S → Msg) : Prop :=
  ∀ s₁ s₂, slogan s₁ = slogan s₂

/-- Corollary: augmenting an observation `obs` with a constant message leaves its
    indistinguishability relation unchanged. -/
theorem slogan_reading_eq {S : Type u} {L : Type v} {Msg : Type w}
    (obs : S → L) (slogan : S → Msg) (hConst : IsConstantSlogan slogan) (s₁ s₂ : S) :
    readingOf (fun s => (obs s, slogan s)) s₁ s₂ ↔ readingOf obs s₁ s₂ :=
  ⟨fun hPair => congrArg Prod.fst hPair,
   fun hObs => Prod.ext hObs (hConst s₁ s₂)⟩

/-- Corollary: appending any state-invariant message to a blind reading preserves every fiber split. -/
theorem slogan_adds_no_viability {S : Type u} {L : Type v} {Msg : Type w}
    (obs : S → L) (slogan : S → Msg) (hConst : IsConstantSlogan slogan)
    (Viable : S → Prop) {s₁ s₂ : S}
    (hBlind : obs s₁ = obs s₂) (hYes : Viable s₁) (hNo : ¬ Viable s₂)
    (mon : L × Msg → Prop) :
    ((∀ s, mon (obs s, slogan s) → Viable s) → ¬ mon (obs s₁, slogan s₁)) ∧
    ((∀ s, Viable s → mon (obs s, slogan s)) → mon (obs s₂, slogan s₂)) ∧
    ¬ ((∀ s, Viable s → mon (obs s, slogan s)) ∧ (∀ s, mon (obs s, slogan s) → Viable s)) :=
  public_grammar_blind_of_fiber_split (fun s => (obs s, slogan s)) Viable
    ((slogan_reading_eq obs slogan hConst s₁ s₂).mpr hBlind) hYes hNo mon

/-! ## Part 2: Closed-Loop Separation & Pooled 1-Bit Written Invariant (`PlantState`) -/

def xorBool : Bool → Bool → Bool
  | false, false => false
  | false, true => true
  | true, false => true
  | true, true => false

theorem xorBool_left_cancel (p r : Bool) : xorBool p (xorBool p r) = r := by
  cases p <;> cases r <;> rfl

/-- Low-reserve indicator computed directly from the numerical reserve (`reserve < 4`). -/
def isLowReserve : Nat → Bool
  | 0 => true
  | 1 => true
  | 2 => true
  | 3 => true
  | _ + 4 => false

theorem isLowReserve_ge_four (n : Nat) : isLowReserve (n + 4) = false := rfl

/-- Closed-loop operational state: hidden `phase`, live numerical `reserve`, and delivered `service`. -/
structure PlantState where
  phase : Bool
  reserve : Nat
  service : Nat

/-- Joint safety predicate requiring BOTH substrate reserve (`2 ≤ reserve`) AND service (`1 ≤ service`). -/
def PlantSafe (st : PlantState) : Prop :=
  2 ≤ st.reserve ∧ 1 ≤ st.service

/-- Strong inductive invariant region (`3 ≤ reserve ∧ 1 ≤ service`). -/
def PlantHealthy (st : PlantState) : Prop :=
  3 ≤ st.reserve ∧ 1 ≤ st.service

/-- Paradigm A (phase/throughput language) sees only `st.phase`. -/
def obsA (st : PlantState) : Bool := st.phase

/-- Paradigm B (parity language) sees only `xorBool st.phase (isLowReserve st.reserve)`. -/
def obsB (st : PlantState) : Bool := xorBool st.phase (isLowReserve st.reserve)

/-- Shared 1-bit written invariant computed by pooling Paradigm A and Paradigm B's native readings. -/
def writtenReserve (st : PlantState) : Bool := xorBool (obsA st) (obsB st)

/-- Exact recovery lemma: pooling `obsA` and `obsB` via XOR recovers `isLowReserve st.reserve`
    for every `PlantState`. -/
theorem writtenReserve_eq_isLow (st : PlantState) :
    writtenReserve st = isLowReserve st.reserve :=
  xorBool_left_cancel st.phase (isLowReserve st.reserve)

/-- Safe one-step action requirement tied to numerical reserve: conserve (`true`) iff `reserve < 4`. -/
def SafeAct (a : Bool) (st : PlantState) : Prop :=
  a = isLowReserve st.reserve

/-- Closed-loop plant transition under policy `actOf : PlantState → Bool`:
    - When `reserve < 4` (`isLowReserve = true`):
      `a = true` (conserve) restores `reserve + 2` at emergency `service = 1`;
      `a = false` (overdraw) drains `reserve - 2` at `service = 2`.
    - When `4 ≤ reserve` (`isLowReserve = false`):
      `a = false` (normal throughput) delivers `service = 2` at `reserve - 1`;
      `a = true` (blind unnecessary throttle) holds `reserve` but stalls `service = 0`. -/
def plantStep (actOf : PlantState → Bool) (st : PlantState) : PlantState :=
  match isLowReserve st.reserve, actOf st with
  | true, true =>
      { phase := xorBool st.phase true, reserve := st.reserve + 2, service := 1 }
  | true, false =>
      { phase := xorBool st.phase true, reserve := st.reserve - 2, service := 2 }
  | false, false =>
      { phase := xorBool st.phase true, reserve := st.reserve - 1, service := 2 }
  | false, true =>
      { phase := xorBool st.phase true, reserve := st.reserve, service := 0 }

/-- Canonical healthy witness states inside `PlantHealthy` (`3 ≤ reserve ∧ 1 ≤ service`):
    `stLowFalse` has `reserve = 3` (`isLow = true`), `stHighFalse` has `reserve = 4` (`isLow = false`),
    and `stLowTrue` has `phase = true, reserve = 3` (`obsB = false = obsB stHighFalse`). -/
def stLowFalse : PlantState := { phase := false, reserve := 3, service := 1 }
def stHighFalse : PlantState := { phase := false, reserve := 4, service := 1 }
def stLowTrue : PlantState := { phase := true, reserve := 3, service := 1 }

theorem stLowFalse_healthy : PlantHealthy stLowFalse :=
  ⟨Nat.le_refl 3, Nat.le_refl 1⟩

theorem stHighFalse_healthy : PlantHealthy stHighFalse :=
  ⟨Nat.le_succ 3, Nat.le_refl 1⟩

theorem stLowTrue_healthy : PlantHealthy stLowTrue :=
  ⟨Nat.le_refl 3, Nat.le_refl 1⟩

private theorem one_step_not_safe {actOf : PlantState → Bool} {st : PlantState}
    (hBad : ¬ PlantSafe (plantStep actOf st)) :
    ¬ Viability.Kernel (detProcess (plantStep actOf)) PlantSafe st :=
  fun hK => hBad (hK (plantStep actOf st) (Reach.of_step (a := ()) rfl))

/-- **Closed-Loop Impossibility 1 (Always-Push fails):** The constant policy `fun _ => false`
    fails `Viability.Kernel` from healthy start `stLowFalse` (reserve crashes `3 → 1 < 2`). -/
theorem no_always_false_policy_viable :
    ¬ Viability.Kernel (detProcess (plantStep (fun _ => false))) PlantSafe stLowFalse :=
  one_step_not_safe fun h => Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ h.1)

/-- **Closed-Loop Impossibility 2 (Blind Constant Throttle / Always-Safe fails):** The constant
    policy `fun _ => true` fails `Viability.Kernel` from healthy start `stHighFalse` (service
    stalls `1 → 0 < 1`). -/
theorem no_always_true_policy_viable :
    ¬ Viability.Kernel (detProcess (plantStep (fun _ => true))) PlantSafe stHighFalse :=
  one_step_not_safe fun h => Nat.not_succ_le_zero 0 h.2

/-- **Closed-Loop Impossibility 3 (No Paradigm-A-only memoryless policy is viable across healthy starts):**
    Because `obsA stLowFalse = false = obsA stHighFalse`, any policy `fun st => f (obsA st)` crashes
    `reserve` on `stLowFalse` if `f false = false`, or stalls `service` on `stHighFalse` if `f false = true`. -/
theorem no_obsA_policy_closed_loop_viable (f : Bool → Bool) :
    ¬ (∀ st, PlantHealthy st →
        Viability.Kernel (detProcess (plantStep (fun s => f (obsA s)))) PlantSafe st) := by
  intro hAll
  cases hf : f false with
  | false =>
    have hK := hAll stLowFalse stLowFalse_healthy
    have hNext := hK (plantStep (fun s => f (obsA s)) stLowFalse) (Reach.of_step (a := ()) rfl)
    dsimp [plantStep, stLowFalse, isLowReserve, obsA] at hNext
    rw [hf] at hNext
    exact Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ hNext.1)
  | true =>
    have hK := hAll stHighFalse stHighFalse_healthy
    have hNext := hK (plantStep (fun s => f (obsA s)) stHighFalse) (Reach.of_step (a := ()) rfl)
    dsimp [plantStep, stHighFalse, isLowReserve, obsA] at hNext
    rw [hf] at hNext
    exact Nat.not_succ_le_zero 0 hNext.2

/-- **Closed-Loop Impossibility 4 (No Paradigm-B-only memoryless policy is viable across healthy starts):**
    Because `obsB stLowTrue = false = obsB stHighFalse`, any policy `fun st => g (obsB st)` crashes
    `reserve` on `stLowTrue` if `g false = false`, or stalls `service` on `stHighFalse` if `g false = true`. -/
theorem no_obsB_policy_closed_loop_viable (g : Bool → Bool) :
    ¬ (∀ st, PlantHealthy st →
        Viability.Kernel (detProcess (plantStep (fun s => g (obsB s)))) PlantSafe st) := by
  intro hAll
  cases hg : g false with
  | false =>
    have hK := hAll stLowTrue stLowTrue_healthy
    have hNext := hK (plantStep (fun s => g (obsB s)) stLowTrue) (Reach.of_step (a := ()) rfl)
    dsimp [plantStep, stLowTrue, isLowReserve, obsB, xorBool] at hNext
    rw [hg] at hNext
    exact Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ hNext.1)
  | true =>
    have hK := hAll stHighFalse stHighFalse_healthy
    have hNext := hK (plantStep (fun s => g (obsB s)) stHighFalse) (Reach.of_step (a := ()) rfl)
    dsimp [plantStep, stHighFalse, isLowReserve, obsB, xorBool] at hNext
    rw [hg] at hNext
    exact Nat.not_succ_le_zero 0 hNext.2

/-- Static local `«共应»` impossibility: no single response works locally under `obsA` alone,
    nor under `unionReading (readingOf obsA) (readingOf obsB)` without pooling. -/
theorem paradigmA_alone_has_no_common_response :
    ¬ ∃ J : Bool → PlantState → Prop, «共应» (readingOf obsA) SafeAct J :=
  fun ⟨J, hIn, hCov, hCl⟩ =>
    match hCov stHighFalse with
    | ⟨a, hAt0⟩ =>
      have hAt1 : J a stLowFalse := hCl a stHighFalse stLowFalse hAt0 rfl
      have ha0 : a = false := hIn a stHighFalse hAt0
      have ha1 : a = true := hIn a stLowFalse hAt1
      Bool.noConfusion (ha0.symm.trans ha1)

theorem unbridged_local_union_has_no_common_response :
    ¬ ∃ J : Bool → PlantState → Prop,
      «共应» (unionReading (readingOf obsA) (readingOf obsB)) SafeAct J :=
  fun ⟨J, hU⟩ =>
    paradigmA_alone_has_no_common_response
      ⟨J, ((common_response_both_iff_union _ _ _ _).mpr hU).1⟩

/-- Appending any constant slogan to `obsA` still admits no closed-loop viable policy across healthy starts. -/
theorem no_obsA_with_slogan_policy_closed_loop_viable {Msg : Type}
    (slogan : PlantState → Msg) (hConst : IsConstantSlogan slogan) (f : Bool × Msg → Bool) :
    ¬ (∀ st, PlantHealthy st →
        Viability.Kernel (detProcess (plantStep (fun s => f (obsA s, slogan s)))) PlantSafe st) := by
  intro hAll
  refine no_obsA_policy_closed_loop_viable (fun b => f (b, slogan stHighFalse)) ?_
  intro st hH
  have hK := hAll st hH
  have hStepEq : ∀ s, plantStep (fun x => f (obsA x, slogan stHighFalse)) s =
      plantStep (fun x => f (obsA x, slogan x)) s := fun s => by
    have hMsg : slogan stHighFalse = slogan s := hConst stHighFalse s
    dsimp [plantStep]
    rw [hMsg]
  -- Transport reachability across pointwise-equal deterministic steps
  have hReachEq : ∀ {x y},
      Reach (detProcess (plantStep (fun s => f (obsA s, slogan stHighFalse)))) x y →
      Reach (detProcess (plantStep (fun s => f (obsA s, slogan s)))) x y := by
    intro x y ⟨w, tr⟩
    refine ⟨w, ?_⟩
    induction tr with
    | nil s => exact .nil s
    | cons hStep _ ih =>
      have hEq : _ = plantStep (fun s => f (obsA s, slogan s)) _ := hStep.trans (hStepEq _)
      exact .cons hEq ih
  intro t hR
  exact hK t (hReachEq hR)

/-- Joint interfaces after broadcasting the 1-bit pooled written invariant `writtenReserve`:
    each paradigm reads its native view paired with the shared written bit. -/
def bridgedObsA (st : PlantState) : Bool × Bool := (obsA st, writtenReserve st)
def bridgedObsB (st : PlantState) : Bool × Bool := (obsB st, writtenReserve st)

/-- Broadcasting the pooled 1-bit invariant restores a common safe response (`«共应»`)
    admissible simultaneously for both Paradigm A and Paradigm B locally. -/
theorem published_invariant_admits_common_response :
    ∃ J : Bool → PlantState → Prop,
      «共应» (unionReading (readingOf bridgedObsA) (readingOf bridgedObsB)) SafeAct J := by
  refine ⟨SafeAct, fun _ _ h => h, fun st => ⟨isLowReserve st.reserve, rfl⟩, fun a x y hx hU => ?_⟩
  cases hU with
  | inl hA =>
    have hW : writtenReserve x = writtenReserve y := congrArg Prod.snd hA
    have hLow : isLowReserve x.reserve = isLowReserve y.reserve :=
      (writtenReserve_eq_isLow x).symm.trans (hW.trans (writtenReserve_eq_isLow y))
    exact hx.trans hLow
  | inr hB =>
    have hW : writtenReserve x = writtenReserve y := congrArg Prod.snd hB
    have hLow : isLowReserve x.reserve = isLowReserve y.reserve :=
      (writtenReserve_eq_isLow x).symm.trans (hW.trans (writtenReserve_eq_isLow y))
    exact hx.trans hLow

/-- **Constructive Closed-Loop Viability Restoration (`pooled_written_invariant_certificate`):**
    Executing the pooled 1-bit written invariant `writtenReserve` (equivalently available to both
    `bridgedObsA` and `bridgedObsB` locally) admits a closed-loop `Viability.Certificate` keeping
    `PlantHealthy` (`3 ≤ reserve ∧ 1 ≤ service`, hence `PlantSafe`) forever! -/
theorem pooled_written_invariant_certificate :
    Viability.Certificate (detProcess (plantStep writtenReserve)) PlantSafe PlantHealthy := by
  refine ⟨fun st hH => ⟨Nat.le_trans (Nat.le_succ 2) hH.1, hH.2⟩, fun s _ t hStep hH => ?_⟩
  cases hStep
  dsimp [plantStep]
  rw [writtenReserve_eq_isLow s]
  have hRes : 3 ≤ s.reserve := hH.1
  cases hR : s.reserve with
  | zero =>
    rw [hR] at hRes
    exact False.elim (Nat.not_succ_le_zero 2 hRes)
  | succ r1 =>
    cases r1 with
    | zero =>
      rw [hR] at hRes
      exact False.elim (Nat.not_succ_le_zero 1 (Nat.le_of_succ_le_succ hRes))
    | succ r2 =>
      cases r2 with
      | zero =>
        rw [hR] at hRes
        exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hRes)))
      | succ r3 =>
        cases r3 with
        | zero =>
          -- reserve = 3: isLowReserve 3 = true, action = true -> reserve = 5 ≥ 3, service = 1 ≥ 1
          exact ⟨Nat.le_succ_of_le (Nat.le_succ 3), Nat.le_refl 1⟩
        | succ r4 =>
          -- reserve = r4 + 4: isLowReserve (r4 + 4) = false, action = false -> reserve = r4 + 3 ≥ 3, service = 2 ≥ 1
          dsimp [isLowReserve]
          exact ⟨Nat.le_add_left 3 r4, Nat.le_succ 1⟩

/-- Every healthy start (`3 ≤ reserve ∧ 1 ≤ service`) stays in `Viability.Kernel` of `PlantSafe`
    (`2 ≤ reserve ∧ 1 ≤ service`) forever under the pooled written invariant. -/
theorem pooled_written_invariant_viable_forever (st₀ : PlantState) (hStart : PlantHealthy st₀) :
    Viability.Kernel (detProcess (plantStep writtenReserve)) PlantSafe st₀ :=
  Viability.kernel_iff_certificate.mpr ⟨PlantHealthy, hStart, pooled_written_invariant_certificate⟩

/-! ## Part 3: Cadence-Lag Translation Wall (Direct Downward Reuse of `Becoming.PacedStock`) -/

/-- **Block-Cadence Headroom Sufficiency (via `Becoming.PacedStock.slack_certifies_fine_kernel`):**
    Any fine-step system covered by translation/review blocks `expand` of length at most `L` with
    per-step reserve drop bound `stepDrop` stays above `thr` at every fine step whenever its
    block-boundary kernel maintains buffered headroom `thr + stepDrop * (L - 1) ≤ stock v`. -/
theorem paced_grammar_slack_certifies_fine_kernel
    {S : Type u} {A : Type v} {B : Type v'} {C : Type w}
    (F : Frame S A C) (expand : B → List A)
    (stock : S → Nat) (thr stepDrop L : Nat) {s : S}
    (covered : PacedStock.CoveredByBlocks F expand s)
    (drop : ∀ {u a w}, Reach F.P s u → F.P.step u a w → stock u ≤ stock w + stepDrop)
    (lenBound : ∀ blk, (expand blk).length ≤ L)
    (blockKernel : Viability.Kernel (F.blocks expand).P
      (fun v => thr + stepDrop * (L - 1) ≤ stock v) s) :
    Viability.Kernel F.P (fun v => thr ≤ stock v) s :=
  PacedStock.slack_certifies_fine_kernel F expand stock thr stepDrop L covered drop lenBound blockKernel

/-- **Sharp Cadence-Lag Impossibility vs. Feasibility Witness (via `Becoming.PacedStock.SandwichWitness`):**
    Directly joins the core Pace–Margin Sandwich witnesses without reinventing a toy recurrence:
    1. At insufficient headroom (`x₀ = 20 < 22`), short cadences `L < 5` fail rule identification
       while long cadences `5 ≤ L` fail rescue (breaching `12` / losing `Goes`);
    2. At sufficient headroom (`x₀ = 52`, `L = 3`), the paced controller identifies the regime
       and preserves `12 ≤ stock ≤ 60` and `Goes` for every `t ≥ 4`. -/
theorem paced_grammar_cadence_dichotomy_witness :
    (∀ (L : Nat) (σ : Nat → Nat) (reads : Nat → Bool)
        (h : PacedStock.StockState Nat PacedStock.SandwichWitness.UnitKind → (Nat × Nat) → (Nat × Nat)),
      5 ≤ L → σ 0 = 0 → σ 1 = L →
      Becoming.Strict σ → PacedStock.ReadAtSpanEnd σ reads →
      ∃ t, ¬ LineOnAStock.Goes PacedStock.SandwichWitness.need
        (PacedStock.pacedCourse Pace.lassoStep PacedStock.SandwichWitness.need
          (PacedStock.SandwichWitness.kids 1) PacedStock.SandwichWitness.giving
          PacedStock.SandwichWitness.use h reads PacedStock.SandwichWitness.impBadStart t).1.2) ∧
    (Pace.StretchFixes Bool 2 3 ∧
      ∀ t, 4 ≤ t →
        12 ≤ (PacedStock.SandwichWitness.feasRun t).1.2.2 ∧
        (PacedStock.SandwichWitness.feasRun t).1.2.2 ≤ 60 ∧
        LineOnAStock.Goes PacedStock.SandwichWitness.need
          (PacedStock.SandwichWitness.feasRun t).1.2) :=
  ⟨fun L σ reads h hL σ0 σ1 strict cad =>
     (PacedStock.SandwichWitness.imp_coupled_witness.2 L σ reads h hL σ0 σ1 strict cad).2,
   PacedStock.SandwichWitness.feas_witness⟩

/-! ## Part 4: Captured Shared Grammar (Direct Downward Reuse of `Becoming.ClosedCapture`) -/

/-- **Captured Shared Grammar Lock (`captured_grammar_outlives_unread_loss`):**
    Directly instantiating `Becoming.ClosedCapture.lock_outlives_loss`: under locked-start,
    `Raises`, monotone `ReadsShare`, upward-closed `favours`, and accruing unencoded loss `Accrues`,
    the locked rule persists at every step `t` while unread loss grows past `b + t`. -/
theorem captured_grammar_outlives_unread_loss
    {A R : Type} {P : Ideals.Preorder A} {M : Ideals.Preorder R} {favours : R → Prop}
    {fA : A → R → A} {fB : A × Nat → R → Nat} {hA : A → R → R} {reads : Nat → Bool}
    (raises : RuleCapture.Raises P favours fA)
    (monotone : RuleCapture.ReadsShare P M hA)
    (upper : ∀ {g g'}, M.le g g' → favours g → favours g')
    (accrues : ClosedCapture.Accrues fB)
    {a : A} {b : Nat} {g : R}
    (locked : RuleCapture.Locked M favours hA (a, g)) (t : Nat) :
    b + t ≤ (Pace.paced (ClosedCapture.join fA fB) (ClosedCapture.joinRead hA) reads ((a, b), g) t).1.2 ∧
    RuleCapture.Locked M favours hA
      ((Pace.paced (ClosedCapture.join fA fB) (ClosedCapture.joinRead hA) reads ((a, b), g) t).1.1,
       (Pace.paced (ClosedCapture.join fA fB) (ClosedCapture.joinRead hA) reads ((a, b), g) t).2) :=
  let h := ClosedCapture.lock_outlives_loss raises monotone upper accrues locked t
  ⟨h.1, h.2.1⟩

/-- **External Loss Witness Escapes Capture (`loss_witness_turns_captured_grammar`):**
    Directly instantiating `Becoming.ClosedCapture.turned_by_loss`. -/
theorem loss_witness_turns_captured_grammar
    {A R : Type} {fA : A → R → A} {fB : A × Nat → R → Nat} {h : A × Nat → R → R}
    {reads : Nat → Bool} {favours : R → Prop}
    (accrues : ClosedCapture.Accrues fB)
    {N : Nat} (turns : ∀ p g, N ≤ p.2 → ¬ favours (h p g))
    {a : A} {b : Nat} {g : R} {r : Nat}
    (at_r : reads r = true) (past : N ≤ b + r) :
    ¬ favours (Pace.paced (ClosedCapture.join fA fB) h reads ((a, b), g) (r + 1)).2 :=
  ClosedCapture.turned_by_loss accrues turns at_r past

/-! ## Part 5: One-Way Dependent Firewall (Direct Downward Reuse of `DownstreamConcernAndMediatedReturn`) -/

/-- **One-Way Downstream Indifference & `not_entails` Firewall (`shared_grammar_one_way_firewall`):**
    Directly instantiates `Becoming.DownstreamConcernAndMediatedReturn.true_one_way_drain_indifference`
    rather than building a disconnected toy witness:
    when no return edge feeds a one-way downstream node `S.hops` back into the shared-grammar
    upstream stream (`hNever`), every upstream-only `AdaptiveMech` executes identical orbits across
    downstream regimes, any `OrderUpdater` starting at `0` keeps weight `0` on node `S.hops`
    forever, and no dynamical law satisfied by it entails `Unrestricted` significance
    (pure parameter independence: a law over updater dynamics does not mention significance and
    therefore cannot exclude a rival bounded significance). -/
theorem shared_grammar_one_way_firewall {Pos F : Type} (p : Pos) (f : F)
    (S : DownstreamConcernAndMediatedReturn.MediatedChainSpec)
    (U : EndogenousOrder.OrderUpdater Nat)
    (feedback : Nat → Nat → Bool)
    (hItems : U.items = DownstreamConcernAndMediatedReturn.natRange (S.hops + 1))
    (hNever : ∀ t, feedback t S.hops = false) (hInit0 : U.initPos S.hops = 0) :
    (∀ {S' Dist : Type} (M : CausalConeDownstream.AdaptiveMech S' Unit Bool Dist)
        (δ : Nat → Dist) (u₀ d₁ d₂ t : Nat),
      M.act (CausalConeDownstream.coneOrbit (DownstreamConcernAndMediatedReturn.openDrainExt true) M δ u₀ d₁ t).s =
        M.act (CausalConeDownstream.coneOrbit (DownstreamConcernAndMediatedReturn.openDrainExt false) M δ u₀ d₂ t).s) ∧
    (∀ t, U.posAt feedback t S.hops = 0) ∧
    (Rival (bounded (Pos := Clearing.Formation)
        (DownstreamConcernAndMediatedReturn.openDrainExcludedRegion (S.hops + 1))) ∧
      ¬ Unrestricted (bounded (Pos := Clearing.Formation)
        (DownstreamConcernAndMediatedReturn.openDrainExcludedRegion (S.hops + 1)))) ∧
    ¬ (∀ (U' : EndogenousOrder.OrderUpdater Nat) (sig : Pos → Nat → F → Prop),
        (∀ t, U'.posAt feedback t S.hops = 0) → Unrestricted sig) := by
  have h := DownstreamConcernAndMediatedReturn.true_one_way_drain_indifference
    p f S U feedback hItems hNever hInit0
  exact ⟨fun M δ u₀ d₁ d₂ t => (h.1 M δ u₀ d₁ d₂ t).2.2,
         h.2.1,
         h.2.2.2.2.1,
         h.2.2.2.2.2.2⟩

end SharedGrammarCoordination

end Becoming
