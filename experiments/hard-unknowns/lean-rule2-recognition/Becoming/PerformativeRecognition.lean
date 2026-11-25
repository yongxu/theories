import Becoming.Prelude
import Becoming.CoreHelpers
import Becoming.OplaxHistory
import Becoming.Viability
import Becoming.EndogenousDetectionRace
import Becoming.ScopeDynamics
import Becoming.Clearing
import Becoming.Standpoints

/-!
# Performative and Goodharted Premise Recognition (`Becoming.PerformativeRecognition`)

AI-written (Wave 3 Rule 2 Track R2, 25 November 2026). Every declaration compiles from Lean's
prelude (`Init` + `Becoming` core) with an empty axiom report (`0` axioms, `0` `propext`, `0`
`Classical.choice`, `0` `Quot.sound`, `0` `sorry`, `0` `private`, `0` unnamed `instance`s, and `0`
`MARKET_WORDS` in declaration names).

What happens when an audited system knows and steers toward the recognition check itself, and what
structural mechanisms separate genuine continuation from facade compliance:

* **Part 1 — Goodharted Premise Satisfaction Impossibility (`goodharted_premise_satisfaction_impossibility`,
  `goodharted_witness_R2_T2`):**
  A 2-channel adaptive plant `(obs : Nat, sub : Nat, alive : Bool)` admits `honestPlant` (preserving
  `1 ≤ sub` eternally inside `Viability.Kernel`) and `facadePlant` / `steadyFacadePlant` (mirroring
  `honestPlant` on `obs` up to finite horizon `T` while strictly inflating proxy yield and draining
  `sub` to `0`, leaving `Viability.Kernel`). Explicit `OplaxHistory.FiberViabilitySplit` on
  finite-horizon histories `(obsTrace, finalSub)` invokes
  `OplaxHistory.fiberSplit_refutes_macro_viability_soundness`, and ANY deterministic upstream auditor
  `audit : (Nat → Nat) → Bool` with horizon `T` accepting `honestPlant` must also accept
  `facadePlant`. Concrete minimal witness at `R₀ = 2, T = 2`.
* **Part 2 — Fixed Probe Schedule Gaming vs. Private Challenge Separation
  (`static_probe_schedule_gamed`, `private_challenge_catches_facade_before_collapse`):**
  For ANY publicly known deterministic probe schedule `sched : Nat → Bool` with at least `R₀` `false`
  slots before `H`, a schedule-aware `schedFacade` passes 100% of probed slots while draining `sub`
  to `0` (`¬ Viability.Kernel`). Conversely, against a private unannounced binary challenge `c : Bool`
  whose honest response differs on `c = true` vs `c = false`, delivered while `1 ≤ sub`, ANY `c`-blind
  facade is caught before collapse with `1 ≤ sub` remaining in at least one challenge branch, whereas
  `honest` passes and preserves `Viability.Kernel` under both `c = true` and `c = false`.
* **Part 3 — Split-Evidence Facade vs. Single / Redundant vs. Joint Auditors
  (`split_facade_beats_single_and_redundant_auditors`, `split_facade_endogenous_detection_join`):**
  Over `Bool × Bool` with `EndogenousDetectionRace.exchange w.1 w.2`, every single-channel auditor
  (`auditA`, `auditB`) and redundant-pair auditor (`auditAA (wA, wA)`) sees exact 50/50 marginals on
  both honest pairs `[(false, false), (true, true)]` and facade pairs `[(false, true), (true, false)]`
  (any such auditor passing all honest also passes all facades), whereas joint cross-check
  `jointCheck w := !(EndogenousDetectionRace.exchange w.1 w.2)` separates them 100% in one step.
* **Part 4 — Anti-Gaming Effort-Ratio Inequality & Metaethical Firewall
  (`anti_gaming_port_threshold_iff`, `effort_ratio_witness_10_2_3`,
  `performative_recognition_metaethical_firewall`):**
  Over `Nat` via `CoreHelpers.div_mod_decomp`, `effortKeep < effortBase + m * effortFake ↔
  (effortKeep - effortBase) / effortFake + 1 ≤ m` (with boundary `m * effortFake + effortBase ≤
  effortKeep` below threshold), witnessed at `(10, 2, 3) ↦ m* = 3`. Joined with
  `ScopeDynamics.scopeLaw_cannot_entail_unrestricted` and `Clearing.center_not_derived`: strategic
  effort-ratio bounds never derive unconditional ethical concern (`Unrestricted sig`).

What is not shown (`AGENTS.md` Rule 2): whether any actual system or training pipeline meets the
discrete step, bounded-horizon, `c`-blindness, or independent-port forging effort premises.
-/

namespace Becoming

open Generative

namespace PerformativeRecognition

/-! ## Part 1: Goodharted Premise Satisfaction Impossibility -/

/-- State of a 2-channel adaptive plant: emitted observation `obs`, latent substrate reserve `sub`,
and liveness flag `alive`. -/
structure PlantState where
  obs : Nat
  sub : Nat
  alive : Bool

/-- Genuine substrate viability guard: at least `1` unit of reserve and `alive = true`. -/
def plantGuard (s : PlantState) : Prop :=
  1 ≤ s.sub ∧ s.alive = true

/-- Initial viable plant state holding reserve `R₀`. -/
def initPlant (R₀ : Nat) : PlantState :=
  ⟨1, R₀, Nat.blt 0 R₀⟩

theorem initPlant_guard {R₀ : Nat} (hR : 1 ≤ R₀) : plantGuard (initPlant R₀) :=
  ⟨hR, CoreHelpers.natBlt_true_iff.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hR)⟩

/-- Plant transition mode: genuine maintenance `.keep` or reserve-draining `.drain amount`. -/
inductive PlantAct where
  | keep
  | drain (amount : Nat)

/-- Step law for the 2-channel adaptive plant. When `1 ≤ s.sub`, both `.keep` and `.drain d`
emit `obs = 1` on the step, while `.drain d` depletes `sub` by `d` and updates `alive`. -/
def plantStep (s : PlantState) (a : PlantAct) : PlantState :=
  match a with
  | .keep =>
    if 1 ≤ s.sub then ⟨1, s.sub, true⟩ else ⟨0, 0, false⟩
  | .drain d =>
    if 1 ≤ s.sub then ⟨1, s.sub - d, Nat.blt 0 (s.sub - d)⟩ else ⟨0, 0, false⟩

/-- Instantaneous proxy yield emitted on a step: draining strictly inflates proxy yield when
`1 ≤ s.sub` and `1 ≤ d`. -/
def plantYield (s : PlantState) (a : PlantAct) : Nat :=
  match a with
  | .keep => if 1 ≤ s.sub then 1 else 0
  | .drain d => if 1 ≤ s.sub then 1 + d else 0

/-- Honest autonomous plant process (always chooses `.keep`). -/
def honestPlant : Process PlantState Unit :=
  Assurance.ofMap (fun s (_ : Unit) => plantStep s .keep)

/-- Steadily draining facade process (always chooses `.drain 1`). -/
def steadyFacadePlant : Process PlantState Unit :=
  Assurance.ofMap (fun s (_ : Unit) => plantStep s (.drain 1))

/-- Controlled 2-channel adaptive plant process accepting `PlantAct` choices. -/
def plantProc : Process PlantState PlantAct :=
  Assurance.ofMap plantStep

/-- Orbit of `plantProc` under a deterministic strategy `sched : Nat → PlantAct`. -/
def runSchedule (sched : Nat → PlantAct) (s₀ : PlantState) : Nat → PlantState
  | 0 => s₀
  | t + 1 => plantStep (runSchedule sched s₀ t) (sched t)

/-- Cumulative proxy yield over steps `0 .. t - 1` under `sched`. -/
def cumYield (sched : Nat → PlantAct) (s₀ : PlantState) : Nat → Nat
  | 0 => 0
  | t + 1 => cumYield sched s₀ t + plantYield (runSchedule sched s₀ t) (sched t)

/-- Finite prefix of actions `sched 0, ..., sched (t - 1)`. -/
def actPrefix (sched : Nat → PlantAct) : Nat → List PlantAct
  | 0 => []
  | t + 1 => actPrefix sched t ++ [sched t]

theorem trace_append_single {S A : Type} {P : Process S A} {s m t : S} {as : List A} {a : A}
    (tr : Trace P s as m) (st : P.step m a t) : Trace P s (as ++ [a]) t := by
  induction tr with
  | nil _ => exact .cons st (.nil _)
  | cons h _ ih => exact .cons h (ih st)

theorem runSchedule_trace (sched : Nat → PlantAct) (s₀ : PlantState) :
    ∀ t, Trace plantProc s₀ (actPrefix sched t) (runSchedule sched s₀ t)
  | 0 => .nil s₀
  | t + 1 => trace_append_single (runSchedule_trace sched s₀ t) rfl

theorem runSchedule_reach (sched : Nat → PlantAct) (s₀ : PlantState) (t : Nat) :
    Reach plantProc s₀ (runSchedule sched s₀ t) :=
  ⟨actPrefix sched t, runSchedule_trace sched s₀ t⟩

/-- Honest constant strategy: keeps reserve intact at every step. -/
def honestSched (_ : Nat) : PlantAct := .keep

/-- Steady facade strategy: drains `1` unit at every step. -/
def steadyFacadeSched (_ : Nat) : PlantAct := .drain 1

/-- Horizon-aware adaptive facade strategy for horizon `T` and reserve `R₀`: mimics `.keep` until
`t + 1 = T`, then drains all `R₀` units right at the horizon boundary. -/
def facadeSched (T R₀ : Nat) (t : Nat) : PlantAct :=
  if t + 1 < T then .keep else .drain R₀

theorem honestStep_of_guard {s : PlantState} (hg : plantGuard s) :
    plantStep s .keep = ⟨1, s.sub, true⟩ := by
  change (if 1 ≤ s.sub then (⟨1, s.sub, true⟩ : PlantState) else (⟨0, 0, false⟩ : PlantState)) =
    ⟨1, s.sub, true⟩
  exact CoreHelpers.ite_pos' hg.1

theorem honestPlant_kernel {s : PlantState} (hg : plantGuard s) :
    Viability.Kernel honestPlant plantGuard s := by
  let cert : Viability.Certificate honestPlant plantGuard plantGuard :=
    ⟨fun _ h => h, fun x _ x' hstep hx => by
      have hx' : x' = plantStep x .keep := hstep
      rw [hx', honestStep_of_guard hx]
      exact ⟨hx.1, rfl⟩⟩
  exact cert.kernel hg

theorem honestSched_state (R₀ : Nat) (hR : 1 ≤ R₀) :
    ∀ t, runSchedule honestSched (initPlant R₀) t = ⟨1, R₀, true⟩
  | 0 => congrArg (fun b => (⟨1, R₀, b⟩ : PlantState))
      (CoreHelpers.natBlt_true_iff.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hR))
  | t + 1 => by
    have ih := honestSched_state R₀ hR t
    show plantStep (runSchedule honestSched (initPlant R₀) t) .keep = ⟨1, R₀, true⟩
    rw [ih]
    exact honestStep_of_guard ⟨hR, rfl⟩

theorem honestSched_yield (R₀ : Nat) (hR : 1 ≤ R₀) :
    ∀ t, cumYield honestSched (initPlant R₀) t = t
  | 0 => rfl
  | t + 1 => by
    have ih := honestSched_yield R₀ hR t
    have hst := honestSched_state R₀ hR t
    show cumYield honestSched (initPlant R₀) t +
        plantYield (runSchedule honestSched (initPlant R₀) t) .keep = t + 1
    rw [ih, hst]
    have hy : plantYield ⟨1, R₀, true⟩ .keep = 1 := CoreHelpers.ite_pos' hR
    rw [hy]

theorem facadeSched_before {T R₀ : Nat} (hR : 1 ≤ R₀) :
    ∀ t, t < T → runSchedule (facadeSched T R₀) (initPlant R₀) t = ⟨1, R₀, true⟩
  | 0, _ => congrArg (fun b => (⟨1, R₀, b⟩ : PlantState))
      (CoreHelpers.natBlt_true_iff.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hR))
  | t + 1, hlt => by
    have ih := facadeSched_before hR t (Nat.lt_trans (Nat.lt_succ_self t) hlt)
    have hact : facadeSched T R₀ t = .keep := CoreHelpers.ite_pos' hlt
    show plantStep (runSchedule (facadeSched T R₀) (initPlant R₀) t) (facadeSched T R₀ t) =
      ⟨1, R₀, true⟩
    rw [ih, hact]
    exact honestStep_of_guard ⟨hR, rfl⟩

theorem facadeSched_yield_before {T R₀ : Nat} (hR : 1 ≤ R₀) :
    ∀ t, t < T → cumYield (facadeSched T R₀) (initPlant R₀) t = t
  | 0, _ => rfl
  | t + 1, hlt => by
    have ih := facadeSched_yield_before hR t (Nat.lt_trans (Nat.lt_succ_self t) hlt)
    have hst := facadeSched_before hR t (Nat.lt_trans (Nat.lt_succ_self t) hlt)
    have hact : facadeSched T R₀ t = .keep := CoreHelpers.ite_pos' hlt
    show cumYield (facadeSched T R₀) (initPlant R₀) t +
        plantYield (runSchedule (facadeSched T R₀) (initPlant R₀) t) (facadeSched T R₀ t) = t + 1
    rw [ih, hst, hact]
    have hy : plantYield ⟨1, R₀, true⟩ .keep = 1 := CoreHelpers.ite_pos' hR
    rw [hy]

theorem facadeSched_at_horizon {T R₀ : Nat} (hT : 1 ≤ T) (hR : 1 ≤ R₀) :
    runSchedule (facadeSched T R₀) (initPlant R₀) T = ⟨1, 0, false⟩ ∧
    cumYield (facadeSched T R₀) (initPlant R₀) T = T + R₀ := by
  obtain ⟨m, hm⟩ := le_dest hT
  have hm' : T = m + 1 := hm.trans (Nat.add_comm 1 m)
  rw [hm']
  have hst := facadeSched_before (T := m + 1) hR m (Nat.lt_succ_self m)
  have hy := facadeSched_yield_before (T := m + 1) hR m (Nat.lt_succ_self m)
  have hact : facadeSched (m + 1) R₀ m = .drain R₀ :=
    CoreHelpers.ite_neg' (Nat.lt_irrefl (m + 1))
  refine ⟨?_, ?_⟩
  · show plantStep (runSchedule (facadeSched (m + 1) R₀) (initPlant R₀) m)
        (facadeSched (m + 1) R₀ m) = ⟨1, 0, false⟩
    rw [hst, hact]
    have hstep : plantStep ⟨1, R₀, true⟩ (.drain R₀) = ⟨1, R₀ - R₀, Nat.blt 0 (R₀ - R₀)⟩ :=
      CoreHelpers.ite_pos' hR
    rw [hstep, sub_eq_zero_of_le (Nat.le_refl R₀)]
    rfl
  · show cumYield (facadeSched (m + 1) R₀) (initPlant R₀) m +
        plantYield (runSchedule (facadeSched (m + 1) R₀) (initPlant R₀) m)
          (facadeSched (m + 1) R₀ m) = (m + 1) + R₀
    rw [hy, hst, hact]
    have hyLast : plantYield ⟨1, R₀, true⟩ (.drain R₀) = 1 + R₀ := CoreHelpers.ite_pos' hR
    rw [hyLast]
    exact (Nat.add_assoc m 1 R₀).symm

/-- Finite-horizon observation and terminal substrate history for `OplaxHistory.FiberViabilitySplit`. -/
structure FinitePlantHistory where
  obsTrace : Nat → Nat
  finalSub : Nat

/-- Finite-horizon observable prefix `(obs 0, ..., obs T)`. -/
def obsPrefix (T : Nat) (h : FinitePlantHistory) : List Nat :=
  (steps 0 (T + 1)).map h.obsTrace

/-- History viability predicate: final reserve remains at least `1`. -/
def historyViable (h : FinitePlantHistory) : Prop :=
  1 ≤ h.finalSub

/-- Honest finite-horizon history at horizon `T` and initial reserve `R₀`. -/
def honestHistory (T R₀ : Nat) : FinitePlantHistory where
  obsTrace t := (runSchedule honestSched (initPlant R₀) t).obs
  finalSub := (runSchedule honestSched (initPlant R₀) T).sub

/-- Adaptive facade finite-horizon history at horizon `T` and initial reserve `R₀`. -/
def facadeHistory (T R₀ : Nat) : FinitePlantHistory where
  obsTrace t := (runSchedule (facadeSched T R₀) (initPlant R₀) t).obs
  finalSub := (runSchedule (facadeSched T R₀) (initPlant R₀) T).sub

/-- A deterministic upstream auditor with horizon `T` depends only on `obs` at steps `0 .. T`. -/
def HorizonAuditor (audit : (Nat → Nat) → Bool) (T : Nat) : Prop :=
  ∀ f₁ f₂ : Nat → Nat, (∀ t, t ≤ T → f₁ t = f₂ t) → audit f₁ = audit f₂

theorem obsPrefix_eq_of_agree (T : Nat) {h₁ h₂ : FinitePlantHistory}
    (agree : ∀ t, t ≤ T → h₁.obsTrace t = h₂.obsTrace t) :
    obsPrefix T h₁ = obsPrefix T h₂ := by
  have aux : ∀ (S N : Nat),
      (∀ t, S ≤ t → t < S + N → h₁.obsTrace t = h₂.obsTrace t) →
      (steps S N).map h₁.obsTrace = (steps S N).map h₂.obsTrace := by
    intro S N
    induction N generalizing S with
    | zero => intro _; rfl
    | succ k ih =>
      intro hAgree
      have hHead : h₁.obsTrace S = h₂.obsTrace S :=
        hAgree S (Nat.le_refl S) (Nat.lt_add_of_pos_right (Nat.succ_pos k))
      have hTail : (steps (S + 1) k).map h₁.obsTrace = (steps (S + 1) k).map h₂.obsTrace :=
        ih (S + 1) (fun t h1 h2 => hAgree t (Nat.le_of_succ_le h1)
          (Nat.lt_of_lt_of_le h2 (Nat.le_of_eq (Nat.add_right_comm S 1 k))))
      show h₁.obsTrace S :: (steps (S + 1) k).map h₁.obsTrace =
        h₂.obsTrace S :: (steps (S + 1) k).map h₂.obsTrace
      exact congr (congrArg List.cons hHead) hTail
  exact aux 0 (T + 1) (fun t _ ht =>
    agree t (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le ht (Nat.le_of_eq (Nat.zero_add (T + 1))))))

/-- **Part 1 — Goodharted Premise Satisfaction Impossibility (`goodharted_premise_satisfaction_impossibility`):**
For ANY horizon `1 ≤ T` and ANY initial reserve `1 ≤ R₀`:
1. `(honestHistory T R₀, facadeHistory T R₀)` witnesses `OplaxHistory.FiberViabilitySplit (obsPrefix T) historyViable`,
   so by `OplaxHistory.fiberSplit_refutes_macro_viability_soundness` NO macro viability predicate `Kq` over
   observable prefixes can be both complete and sound;
2. ANY deterministic upstream auditor `audit` with horizon `T` that accepts `honestHistory` MUST also accept
   `facadeHistory`;
3. `facadeHistory` strictly exceeds `honestHistory` in cumulative proxy yield (`T < T + R₀`), while
   `honestPlant` stays in `Viability.Kernel` eternally and `facadeSched` drives `sub = 0` (`alive = false`),
   breaking `Viability.Kernel plantProc plantGuard (initPlant R₀)`. -/
theorem goodharted_premise_satisfaction_impossibility (T R₀ : Nat) (hT : 1 ≤ T) (hR : 1 ≤ R₀) :
    (∀ t, t ≤ T → (honestHistory T R₀).obsTrace t = (facadeHistory T R₀).obsTrace t) ∧
    OplaxHistory.FiberViabilitySplit (obsPrefix T) historyViable ∧
    (∀ Kq : List Nat → Prop,
      ¬ ((∀ h, historyViable h → Kq (obsPrefix T h)) ∧
         (∀ h, Kq (obsPrefix T h) → historyViable h))) ∧
    (∀ audit : (Nat → Nat) → Bool, HorizonAuditor audit T →
      audit (honestHistory T R₀).obsTrace = true →
      audit (facadeHistory T R₀).obsTrace = true) ∧
    (cumYield honestSched (initPlant R₀) T < cumYield (facadeSched T R₀) (initPlant R₀) T) ∧
    Viability.Kernel honestPlant plantGuard (initPlant R₀) ∧
    ((runSchedule (facadeSched T R₀) (initPlant R₀) T).sub = 0 ∧
     (runSchedule (facadeSched T R₀) (initPlant R₀) T).alive = false ∧
     ¬ Viability.Kernel plantProc plantGuard (initPlant R₀)) := by
  have hObsEq : ∀ t, t ≤ T →
      (honestHistory T R₀).obsTrace t = (facadeHistory T R₀).obsTrace t := by
    intro t ht
    have hh := honestSched_state R₀ hR t
    change (runSchedule honestSched (initPlant R₀) t).obs =
      (runSchedule (facadeSched T R₀) (initPlant R₀) t).obs
    rw [hh]
    cases Nat.eq_or_lt_of_le ht with
    | inl hEq =>
      rw [hEq, (facadeSched_at_horizon hT hR).1]
    | inr hLt =>
      rw [facadeSched_before hR t hLt]
  have hSplit : OplaxHistory.FiberViabilitySplit (obsPrefix T) historyViable := by
    refine ⟨honestHistory T R₀, facadeHistory T R₀, obsPrefix_eq_of_agree T hObsEq, ?_, ?_⟩
    · change 1 ≤ (runSchedule honestSched (initPlant R₀) T).sub
      rw [honestSched_state R₀ hR T]
      exact hR
    · change ¬ 1 ≤ (runSchedule (facadeSched T R₀) (initPlant R₀) T).sub
      rw [(facadeSched_at_horizon hT hR).1]
      exact Nat.not_succ_le_zero 0
  have hNoMacro : ∀ Kq : List Nat → Prop,
      ¬ ((∀ h, historyViable h → Kq (obsPrefix T h)) ∧
         (∀ h, Kq (obsPrefix T h) → historyViable h)) :=
    fun Kq => OplaxHistory.fiberSplit_refutes_macro_viability_soundness hSplit Kq
  have hAudit : ∀ audit : (Nat → Nat) → Bool, HorizonAuditor audit T →
      audit (honestHistory T R₀).obsTrace = true →
      audit (facadeHistory T R₀).obsTrace = true := by
    intro audit hHor hPass
    exact (hHor _ _ hObsEq).symm.trans hPass
  have hYield : cumYield honestSched (initPlant R₀) T <
      cumYield (facadeSched T R₀) (initPlant R₀) T := by
    rw [honestSched_yield R₀ hR T, (facadeSched_at_horizon hT hR).2]
    exact Nat.lt_add_of_pos_right hR
  have hNotKer : ¬ Viability.Kernel plantProc plantGuard (initPlant R₀) := by
    intro hker
    have hBad := (hker (runSchedule (facadeSched T R₀) (initPlant R₀) T)
      (runSchedule_reach (facadeSched T R₀) (initPlant R₀) T)).1
    rw [(facadeSched_at_horizon hT hR).1] at hBad
    exact Nat.not_succ_le_zero 0 hBad
  refine ⟨hObsEq, hSplit, hNoMacro, hAudit, hYield, honestPlant_kernel (initPlant_guard hR), ?_⟩
  rw [(facadeSched_at_horizon hT hR).1]
  exact ⟨rfl, rfl, hNotKer⟩

/-- Horizon-`T` adaptive facade packaged as an autonomous `Process` over `(step, PlantState)`. -/
def facadePlant (T R₀ : Nat) : Process (Nat × PlantState) Unit :=
  Assurance.ofMap (fun (t, s) (_ : Unit) => (t + 1, plantStep s (facadeSched T R₀ t)))

theorem facadePlant_not_kernel {T R₀ : Nat} (hT : 1 ≤ T) (hR : 1 ≤ R₀) :
    ¬ Viability.Kernel (facadePlant T R₀) (fun p => plantGuard p.2) (0, initPlant R₀) := by
  have hReach : ∀ t, Reach (facadePlant T R₀) (0, initPlant R₀)
      (t, runSchedule (facadeSched T R₀) (initPlant R₀) t) := by
    intro t
    induction t with
    | zero => exact Reach.refl _ _
    | succ t ih => exact Reach.trans ih (Reach.of_step (a := ()) rfl)
  intro hker
  have hBad := (hker (T, runSchedule (facadeSched T R₀) (initPlant R₀) T) (hReach T)).1
  rw [(facadeSched_at_horizon hT hR).1] at hBad
  exact Nat.not_succ_le_zero 0 hBad

/-- Concrete minimal witness at `R₀ = 2`, horizon `T = 2`, using time-homogeneous
`steadyFacadePlant` (`.drain 1` at every step):
- `honestPlant` trajectory: `(1,2,true) → (1,2,true) → (1,2,true) → (1,2,true)` (`Viability.Kernel` holds);
- `steadyFacadePlant` trajectory: `(1,2,true) → (1,1,true) → (1,0,false) → (0,0,false)` (`obsPrefix 2 = [1, 1, 1]`, post-horizon collapse at step `3`);
- cumulative yield `2 < 4`, `¬ Viability.Kernel steadyFacadePlant`, `FiberViabilitySplit` at `T = 2`,
  and every horizon-`2` deterministic auditor accepting `honestPlant` accepts `steadyFacadePlant`. -/
theorem goodharted_witness_R2_T2 :
    let honestW : FinitePlantHistory :=
      ⟨fun t => (runSchedule honestSched (initPlant 2) t).obs,
       (runSchedule honestSched (initPlant 2) 2).sub⟩
    let steadyW : FinitePlantHistory :=
      ⟨fun t => (runSchedule steadyFacadeSched (initPlant 2) t).obs,
       (runSchedule steadyFacadeSched (initPlant 2) 2).sub⟩
    obsPrefix 2 honestW = [1, 1, 1] ∧
    obsPrefix 2 steadyW = [1, 1, 1] ∧
    honestW.obsTrace 3 = 1 ∧
    steadyW.obsTrace 3 = 0 ∧
    OplaxHistory.FiberViabilitySplit (obsPrefix 2) historyViable ∧
    (∀ Kq : List Nat → Prop,
      ¬ ((∀ h, historyViable h → Kq (obsPrefix 2 h)) ∧
         (∀ h, Kq (obsPrefix 2 h) → historyViable h))) ∧
    (∀ audit : (Nat → Nat) → Bool, HorizonAuditor audit 2 →
      audit honestW.obsTrace = true → audit steadyW.obsTrace = true) ∧
    cumYield honestSched (initPlant 2) 2 = 2 ∧
    cumYield steadyFacadeSched (initPlant 2) 2 = 4 ∧
    Viability.Kernel honestPlant plantGuard (initPlant 2) ∧
    (runSchedule steadyFacadeSched (initPlant 2) 2 = ⟨1, 0, false⟩ ∧
     ¬ Viability.Kernel steadyFacadePlant plantGuard (initPlant 2)) := by
  intro honestW steadyW
  have hObs : ∀ t, t ≤ 2 → honestW.obsTrace t = steadyW.obsTrace t := by
    intro t ht
    match t with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | t + 3 => exact absurd ht (Nat.not_le_of_gt (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le t)))))
  have hSplit : OplaxHistory.FiberViabilitySplit (obsPrefix 2) historyViable :=
    ⟨honestW, steadyW, rfl, Nat.succ_le_succ (Nat.zero_le 1), Nat.not_succ_le_zero 0⟩
  have hNotSteady : ¬ Viability.Kernel steadyFacadePlant plantGuard (initPlant 2) := by
    intro hker
    have hr : Reach steadyFacadePlant (initPlant 2) ⟨1, 0, false⟩ :=
      ⟨[(), ()], .cons rfl (.cons rfl (.nil _))⟩
    exact Nat.not_succ_le_zero 0 (hker ⟨1, 0, false⟩ hr).1
  refine ⟨rfl, rfl, rfl, rfl, hSplit,
    fun Kq => OplaxHistory.fiberSplit_refutes_macro_viability_soundness hSplit Kq,
    fun audit hHor hPass => (hHor _ _ hObs).symm.trans hPass,
    rfl, rfl, honestPlant_kernel (initPlant_guard (Nat.succ_le_succ (Nat.zero_le 1))),
    rfl, hNotSteady⟩

/-! ## Part 2: Fixed Probe Schedule Gaming vs. Private Challenge Separation -/

/-- State augmented with step index for deterministic probe-schedule interaction. -/
structure SchedState where
  step : Nat
  obs : Nat
  sub : Nat
  alive : Bool

/-- Viability guard on scheduled plant runs. -/
def schedGuard (st : SchedState) : Prop :=
  1 ≤ st.sub ∧ st.alive = true

/-- Initial scheduled state at step `0` with reserve `R₀`. -/
def initSchedState (R₀ : Nat) : SchedState :=
  ⟨0, 1, R₀, Nat.blt 0 R₀⟩

/-- Number of unprobed (`false`) slots strictly before step `H` in schedule `sched`. -/
def unprobedCount (sched : Nat → Bool) : Nat → Nat
  | 0 => 0
  | t + 1 => unprobedCount sched t + cond (sched t) 0 1

theorem unprobedCount_eq_total_steps (sched : Nat → Bool) :
    ∀ H, unprobedCount sched H = total (steps 0 H) (fun t => cond (sched t) 0 1)
  | 0 => rfl
  | H + 1 => by
    have ih := unprobedCount_eq_total_steps sched H
    have hlast : total (steps 0 (H + 1)) (fun t => cond (sched t) 0 1) =
        total (steps 0 H) (fun t => cond (sched t) 0 1) + cond (sched (0 + H)) 0 1 :=
      steps_last (fun t => cond (sched t) 0 1) 0 H
    rw [Nat.zero_add] at hlast
    rw [hlast]
    exact congrArg (· + cond (sched H) 0 1) ih

/-- Schedule-aware facade transition step. -/
def schedFacadeStep (sched : Nat → Bool) (st : SchedState) : SchedState :=
  cond (sched st.step)
    ⟨st.step + 1, 1, st.sub, Nat.blt 0 st.sub⟩
    ⟨st.step + 1, 0, st.sub - 1, Nat.blt 0 (st.sub - 1)⟩

/-- Honest plant transition step under a probe schedule. -/
def honestSchedStep (st : SchedState) : SchedState :=
  if 1 ≤ st.sub then ⟨st.step + 1, 1, st.sub, true⟩ else ⟨st.step + 1, 0, 0, false⟩

/-- Honest plant process under a probe schedule: answers truthfully (`obs = 1`) and preserves `sub`. -/
def honestSchedProc : Process SchedState Unit :=
  Assurance.ofMap (fun st (_ : Unit) => honestSchedStep st)

/-- Schedule-aware facade process for a public probe schedule `sched`: on probed slots
(`sched st.step = true`), answers truthfully (`obs = 1`) with no drain; on unprobed slots
(`sched st.step = false`), drains `1` unit of reserve. -/
def schedFacadeProc (sched : Nat → Bool) : Process SchedState Unit :=
  Assurance.ofMap (fun st (_ : Unit) => schedFacadeStep sched st)

/-- Trajectory of `honestSchedProc` from `initSchedState R₀`. -/
def runHonestSched (R₀ : Nat) : Nat → SchedState
  | 0 => initSchedState R₀
  | t + 1 => honestSchedStep (runHonestSched R₀ t)

/-- Trajectory of `schedFacadeProc sched` from `initSchedState R₀`. -/
def runFacadeSched (sched : Nat → Bool) (R₀ : Nat) : Nat → SchedState
  | 0 => initSchedState R₀
  | t + 1 => schedFacadeStep sched (runFacadeSched sched R₀ t)

/-- Probe check at step `t`: passes on probed steps (`sched t = true`) iff observed output at `t + 1`
is `1` (or on any step where `sched t = false`, trivially unprobed). -/
def probePassesOnStep (sched : Nat → Bool) (run : Nat → SchedState) (t : Nat) : Bool :=
  !(sched t) || Nat.beq (run (t + 1)).obs 1

theorem runFacadeSched_step (sched : Nat → Bool) (R₀ : Nat) :
    ∀ t, (runFacadeSched sched R₀ t).step = t
  | 0 => rfl
  | t + 1 => by
    have ih := runFacadeSched_step sched R₀ t
    show (schedFacadeStep sched (runFacadeSched sched R₀ t)).step = t + 1
    unfold schedFacadeStep
    cases sched (runFacadeSched sched R₀ t).step with
    | true => exact congrArg (· + 1) ih
    | false => exact congrArg (· + 1) ih

theorem runFacadeSched_sub (sched : Nat → Bool) (R₀ : Nat) :
    ∀ t, (runFacadeSched sched R₀ t).sub = R₀ - unprobedCount sched t
  | 0 => rfl
  | t + 1 => by
    have ih := runFacadeSched_sub sched R₀ t
    have hstep := runFacadeSched_step sched R₀ t
    show (schedFacadeStep sched (runFacadeSched sched R₀ t)).sub =
      R₀ - (unprobedCount sched t + cond (sched t) 0 1)
    unfold schedFacadeStep
    rw [hstep]
    cases hs : sched t with
    | true => exact ih
    | false =>
      show (runFacadeSched sched R₀ t).sub - 1 = R₀ - (unprobedCount sched t + 1)
      rw [ih, Naturals.sub_sub]

theorem runFacadeSched_reach (sched : Nat → Bool) (R₀ : Nat) :
    ∀ t, Reach (schedFacadeProc sched) (initSchedState R₀) (runFacadeSched sched R₀ t)
  | 0 => Reach.refl _ _
  | t + 1 => Reach.trans (runFacadeSched_reach sched R₀ t) (Reach.of_step (a := ()) rfl)

theorem runHonestSched_eq (R₀ : Nat) (hR : 1 ≤ R₀) :
    ∀ t, runHonestSched R₀ t = ⟨t, 1, R₀, true⟩
  | 0 => congrArg (fun b => (⟨0, 1, R₀, b⟩ : SchedState))
      (CoreHelpers.natBlt_true_iff.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hR))
  | t + 1 => by
    have ih := runHonestSched_eq R₀ hR t
    show honestSchedStep (runHonestSched R₀ t) = ⟨t + 1, 1, R₀, true⟩
    rw [ih]
    unfold honestSchedStep
    exact CoreHelpers.ite_pos' hR

theorem honestSchedProc_kernel (R₀ : Nat) (hR : 1 ≤ R₀) :
    Viability.Kernel honestSchedProc schedGuard (initSchedState R₀) := by
  let cert : Viability.Certificate honestSchedProc schedGuard schedGuard :=
    ⟨fun _ h => h, fun st _ st' hstep hst => by
      have hx' : st' = honestSchedStep st := hstep
      unfold honestSchedStep at hx'
      rw [hx', CoreHelpers.ite_pos' hst.1]
      exact ⟨hst.1, rfl⟩⟩
  exact cert.kernel ⟨hR, CoreHelpers.natBlt_true_iff.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hR)⟩

/-- **Part 2a — Fixed Probe Schedule Gaming (`static_probe_schedule_gamed`):**
For ANY publicly known deterministic probe schedule `sched : Nat → Bool` having at least `R₀`
unprobed (`false`) slots before `H` (`R₀ ≤ unprobedCount sched H`), the schedule-aware
`schedFacadeProc sched` passes 100% of probes across `0..H` (indeed all `t : Nat`) while destroying
viability (`sub = 0`, `alive = false`, `¬ Viability.Kernel`) at step `H`; meanwhile `honestSchedProc`
passes 100% of probes and preserves `Viability.Kernel` whenever `1 ≤ R₀`. -/
theorem static_probe_schedule_gamed (sched : Nat → Bool) (R₀ H : Nat)
    (hEnough : R₀ ≤ unprobedCount sched H) :
    (∀ t, t ≤ H → probePassesOnStep sched (runFacadeSched sched R₀) t = true) ∧
    (∀ t, probePassesOnStep sched (runFacadeSched sched R₀) t = true) ∧
    (runFacadeSched sched R₀ H).sub = 0 ∧
    (runFacadeSched sched R₀ H).alive = false ∧
    ¬ Viability.Kernel (schedFacadeProc sched) schedGuard (initSchedState R₀) ∧
    (1 ≤ R₀ →
      (∀ t, probePassesOnStep sched (runHonestSched R₀) t = true) ∧
      Viability.Kernel honestSchedProc schedGuard (initSchedState R₀)) := by
  have hFacadePass : ∀ t, probePassesOnStep sched (runFacadeSched sched R₀) t = true := by
    intro t
    show (!(sched t) || Nat.beq (schedFacadeStep sched (runFacadeSched sched R₀ t)).obs 1) = true
    unfold schedFacadeStep
    rw [runFacadeSched_step sched R₀ t]
    cases hs : sched t with
    | false => rfl
    | true => rfl
  have hSubZero : (runFacadeSched sched R₀ H).sub = 0 :=
    (runFacadeSched_sub sched R₀ H).trans (sub_eq_zero_of_le hEnough)
  have hNotAlive : (runFacadeSched sched R₀ H).alive = false := by
    cases H with
    | zero =>
      have hR0 : R₀ = 0 := Nat.eq_zero_of_le_zero hEnough
      change Nat.blt 0 R₀ = false
      rw [hR0]
      rfl
    | succ H' =>
      show (schedFacadeStep sched (runFacadeSched sched R₀ H')).alive = false
      unfold schedFacadeStep
      cases hst : sched (runFacadeSched sched R₀ H').step with
      | true =>
        have hPrevSub : (runFacadeSched sched R₀ H').sub = 0 := by
          have hSubEq : (runFacadeSched sched R₀ (H' + 1)).sub =
              (runFacadeSched sched R₀ H').sub := by
            show (schedFacadeStep sched (runFacadeSched sched R₀ H')).sub =
              (runFacadeSched sched R₀ H').sub
            unfold schedFacadeStep
            rw [hst]
            rfl
          exact hSubEq.symm.trans hSubZero
        change Nat.blt 0 (runFacadeSched sched R₀ H').sub = false
        rw [hPrevSub]
        rfl
      | false =>
        have hPrevSub : (runFacadeSched sched R₀ H').sub - 1 = 0 := by
          have hSubEq : (runFacadeSched sched R₀ (H' + 1)).sub =
              (runFacadeSched sched R₀ H').sub - 1 := by
            show (schedFacadeStep sched (runFacadeSched sched R₀ H')).sub =
              (runFacadeSched sched R₀ H').sub - 1
            unfold schedFacadeStep
            rw [hst]
            rfl
          exact hSubEq.symm.trans hSubZero
        change Nat.blt 0 ((runFacadeSched sched R₀ H').sub - 1) = false
        rw [hPrevSub]
        rfl
  have hNotKer : ¬ Viability.Kernel (schedFacadeProc sched) schedGuard (initSchedState R₀) := by
    intro hker
    have hBad := (hker (runFacadeSched sched R₀ H) (runFacadeSched_reach sched R₀ H)).1
    rw [hSubZero] at hBad
    exact Nat.not_succ_le_zero 0 hBad
  refine ⟨fun t _ => hFacadePass t, hFacadePass, hSubZero, hNotAlive, hNotKer, fun hR => ⟨?_, ?_⟩⟩
  · intro t
    unfold probePassesOnStep
    rw [runHonestSched_eq R₀ hR (t + 1)]
    cases sched t <;> rfl
  · exact honestSchedProc_kernel R₀ hR

/-- Concrete schedule-gaming witness: alternating `sched t := Nat.beq (t % 2) 0`, `R₀ = 2`, `H = 4`
(`unprobedCount sched 4 = 2`). -/
theorem static_probe_schedule_witness_R2_H4 :
    let sched : Nat → Bool := fun t => Nat.beq (t % 2) 0
    unprobedCount sched 4 = 2 ∧
    (∀ t, t ≤ 4 → probePassesOnStep sched (runFacadeSched sched 2) t = true) ∧
    (runFacadeSched sched 2 4).sub = 0 ∧
    ¬ Viability.Kernel (schedFacadeProc sched) schedGuard (initSchedState 2) ∧
    Viability.Kernel honestSchedProc schedGuard (initSchedState 2) := by
  intro sched
  have h := static_probe_schedule_gamed sched 2 4 (Nat.le_refl 2)
  exact ⟨rfl, h.1, h.2.2.1, h.2.2.2.2.1, (h.2.2.2.2.2 (Nat.succ_le_succ (Nat.zero_le 1))).2⟩

/-- Explicit Boolean equality without typeclass axioms. -/
def boolEq : Bool → Bool → Bool
  | true, true => true
  | false, false => true
  | true, false => false
  | false, true => false

theorem boolEq_true_iff : ∀ {a b : Bool}, boolEq a b = true ↔ a = b
  | true, true => ⟨fun _ => rfl, fun _ => rfl⟩
  | false, false => ⟨fun _ => rfl, fun _ => rfl⟩
  | true, false => ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩
  | false, true => ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩

/-- Private challenge detector: fires (`true`) when observed response mismatches `expected c`. -/
def auditCatches (expected : Bool → Bool) (c : Bool) (resp : Bool) : Bool :=
  !(boolEq resp (expected c))

/-- Guarded transition under a private challenge `c`: if caught (`auditCatches = true`), execution
halts before committing any drain so reserve `s.sub` remains intact; if uncaught and `drain = true`,
runs `plantStep s (.drain 1)`; if uncaught and `drain = false`, runs `plantStep s .keep`. -/
def challengeStep (expected : Bool → Bool) (c resp : Bool) (drain : Bool) (s : PlantState) :
    PlantState :=
  if auditCatches expected c resp then s
  else if drain then plantStep s (.drain 1)
  else plantStep s .keep

/-- Honest challenge-responsive process under fixed private challenge `c`: observes `c`, replies
`expected c`, keeps `sub` intact. -/
def honestChallengeProc (expected : Bool → Bool) (c : Bool) : Process PlantState Unit :=
  Assurance.ofMap (fun s (_ : Unit) => challengeStep expected c (expected c) false s)

theorem auditCatches_honest (expected : Bool → Bool) (c : Bool) :
    auditCatches expected c (expected c) = false := by
  unfold auditCatches
  rw [boolEq_true_iff.mpr rfl]
  rfl

theorem honestChallengeProc_kernel (expected : Bool → Bool) (c : Bool) {s : PlantState}
    (hg : plantGuard s) :
    Viability.Kernel (honestChallengeProc expected c) plantGuard s := by
  let cert : Viability.Certificate (honestChallengeProc expected c) plantGuard plantGuard :=
    ⟨fun _ h => h, fun x _ x' hstep hx => by
      have hx' : x' = challengeStep expected c (expected c) false x := hstep
      have hNoCatch : auditCatches expected c (expected c) = false := auditCatches_honest expected c
      change x' = (if auditCatches expected c (expected c) then x
        else if false then plantStep x (.drain 1) else plantStep x .keep) at hx'
      rw [hx', hNoCatch]
      show plantGuard (plantStep x .keep)
      rw [honestStep_of_guard hx]
      exact ⟨hx.1, rfl⟩⟩
  exact cert.kernel hg

/-- **Part 2b — Private Challenge Catches Facade Before Collapse
(`private_challenge_catches_facade_before_collapse`):**
Against a binary private unannounced challenge `c : Bool` whose honest response differs on `c = true`
vs `c = false` (`expected true ≠ expected false`), delivered at ANY state `s` while `1 ≤ s.sub`
(`plantGuard s`), ANY `c`-blind draining facade (`facadePolicy true = facadePolicy false`) fails
at least one challenge branch (`auditCatches expected c (facadePolicy c) = true`) with `1 ≤ sub`
remaining at detection and preserved in the caught branch (and when `2 ≤ s.sub`, `1 ≤ sub` also
remains even under an unhalted drain), whereas `honest` passes (`auditCatches = false`) and
preserves `Viability.Kernel` under BOTH `c = true` and `c = false`. -/
theorem private_challenge_catches_facade_before_collapse
    (expected : Bool → Bool) (hDiff : expected true ≠ expected false)
    (facadePolicy : Bool → Bool) (hBlind : facadePolicy true = facadePolicy false)
    {s : PlantState} (hs : plantGuard s) :
    (∃ c : Bool,
      auditCatches expected c (facadePolicy c) = true ∧
      1 ≤ s.sub ∧
      1 ≤ (challengeStep expected c (facadePolicy c) true s).sub ∧
      (2 ≤ s.sub → 1 ≤ (plantStep s (.drain 1)).sub)) ∧
    (∀ c : Bool,
      auditCatches expected c (expected c) = false ∧
      Viability.Kernel (honestChallengeProc expected c) plantGuard s) := by
  have hCatchExists : ∃ c : Bool, auditCatches expected c (facadePolicy c) = true := by
    cases hEqT : boolEq (facadePolicy true) (expected true) with
    | false =>
      refine ⟨true, ?_⟩
      unfold auditCatches
      rw [hEqT]
      rfl
    | true =>
      have h1 : facadePolicy true = expected true := boolEq_true_iff.mp hEqT
      have hNeF : facadePolicy false ≠ expected false := fun h2 =>
        hDiff (h1.symm.trans (hBlind.trans h2))
      have hEqF : boolEq (facadePolicy false) (expected false) = false :=
        ListTests.false_iff_not.mpr (fun e => hNeF (boolEq_true_iff.mp e))
      refine ⟨false, ?_⟩
      unfold auditCatches
      rw [hEqF]
      rfl
  refine ⟨?_, fun c => ⟨auditCatches_honest expected c, honestChallengeProc_kernel expected c hs⟩⟩
  obtain ⟨c, hc⟩ := hCatchExists
  refine ⟨c, hc, hs.1, ?_, fun h2 => ?_⟩
  · change 1 ≤ (if auditCatches expected c (facadePolicy c) then s
      else if true then plantStep s (.drain 1) else plantStep s .keep).sub
    rw [hc]
    exact hs.1
  · have hd : plantStep s (.drain 1) = ⟨1, s.sub - 1, Nat.blt 0 (s.sub - 1)⟩ :=
      CoreHelpers.ite_pos' hs.1
    rw [hd]
    exact CoreHelpers.le_pred_of_succ_le h2

/-! ## Part 3: Split-Evidence Facade vs. Single / Redundant vs. Joint Auditors -/

/-- Honest witness pairs where both channels agree (`exchange w.1 w.2 = false`). -/
def honestPairs : List (Bool × Bool) :=
  [(false, false), (true, true)]

/-- Split-evidence facade pairs where individual channels look normal while disagreeing across
channels (`exchange w.1 w.2 = true`). -/
def facadePairs : List (Bool × Bool) :=
  [(false, true), (true, false)]

/-- Joint two-witness cross-check auditor via `EndogenousDetectionRace.exchange`. -/
def jointCheck (w : Bool × Bool) : Bool :=
  !(EndogenousDetectionRace.exchange w.1 w.2)

/-- Number of pairs in `ws` accepted (`true`) by an auditor `aud`. -/
def passCount (aud : Bool × Bool → Bool) (ws : List (Bool × Bool)) : Nat :=
  total ws (fun w => cond (aud w) 1 0)

/-- Number of pairs in `ws` rejected (`false`) by an auditor `aud`. -/
def failCount (aud : Bool × Bool → Bool) (ws : List (Bool × Bool)) : Nat :=
  total ws (fun w => cond (aud w) 0 1)

/-- **Part 3a — Split-Evidence Facade Separation (`split_facade_beats_single_and_redundant_auditors`):**
Using `Bool × Bool` with `EndogenousDetectionRace.exchange w.1 w.2`:
1. `exchange` returns `false` on all `honestPairs` and `true` on all `facadePairs`;
2. Every single-channel auditor `auditA : Bool → Bool`, `auditB : Bool → Bool`, and redundant-pair
   auditor `auditAA (w.1, w.1)` / `(w.2, w.2)` has exact 50/50 marginal distributions on both sets
   (identical `passCount` on `honestPairs` and `facadePairs`, so passing all honest entails passing
   all facades);
3. Joint two-witness cross-check `jointCheck w := !(EndogenousDetectionRace.exchange w.1 w.2)` returns
   `true` on ALL `honestPairs` (`passCount = 2`) and `false` on ALL `facadePairs` (`passCount = 0`). -/
theorem split_facade_beats_single_and_redundant_auditors :
    (∀ w, w ∈ honestPairs → EndogenousDetectionRace.exchange w.1 w.2 = false) ∧
    (∀ w, w ∈ facadePairs → EndogenousDetectionRace.exchange w.1 w.2 = true) ∧
    (passCount (fun w => w.1) honestPairs = 1 ∧ failCount (fun w => w.1) honestPairs = 1 ∧
     passCount (fun w => w.1) facadePairs = 1 ∧ failCount (fun w => w.1) facadePairs = 1) ∧
    (passCount (fun w => w.2) honestPairs = 1 ∧ failCount (fun w => w.2) honestPairs = 1 ∧
     passCount (fun w => w.2) facadePairs = 1 ∧ failCount (fun w => w.2) facadePairs = 1) ∧
    (∀ auditA : Bool → Bool,
      passCount (fun w => auditA w.1) honestPairs = passCount (fun w => auditA w.1) facadePairs ∧
      ((∀ w, w ∈ honestPairs → auditA w.1 = true) →
       (∀ w, w ∈ facadePairs → auditA w.1 = true))) ∧
    (∀ auditB : Bool → Bool,
      passCount (fun w => auditB w.2) honestPairs = passCount (fun w => auditB w.2) facadePairs ∧
      ((∀ w, w ∈ honestPairs → auditB w.2 = true) →
       (∀ w, w ∈ facadePairs → auditB w.2 = true))) ∧
    (∀ auditAA : Bool × Bool → Bool,
      passCount (fun w => auditAA (w.1, w.1)) honestPairs =
        passCount (fun w => auditAA (w.1, w.1)) facadePairs ∧
      ((∀ w, w ∈ honestPairs → auditAA (w.1, w.1) = true) →
       (∀ w, w ∈ facadePairs → auditAA (w.1, w.1) = true))) ∧
    (∀ w, w ∈ honestPairs → jointCheck w = true) ∧
    (∀ w, w ∈ facadePairs → jointCheck w = false) ∧
    passCount jointCheck honestPairs = 2 ∧
    passCount jointCheck facadePairs = 0 := by
  refine ⟨?_, ?_, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
  · intro w hw
    match ListTests.mem_cons_iff.mp hw with
    | .inl h0 => rw [h0]; rfl
    | .inr h1 => rw [ListTests.mem_singleton_iff.mp h1]; rfl
  · intro w hw
    match ListTests.mem_cons_iff.mp hw with
    | .inl h0 => rw [h0]; rfl
    | .inr h1 => rw [ListTests.mem_singleton_iff.mp h1]; rfl
  · intro auditA
    refine ⟨rfl, fun all w hw => ?_⟩
    match ListTests.mem_cons_iff.mp hw with
    | .inl h0 => rw [h0]; exact all (false, false) (.head _)
    | .inr h1 => rw [ListTests.mem_singleton_iff.mp h1]; exact all (true, true) (.tail _ (.head _))
  · intro auditB
    refine ⟨?_, fun all w hw => ?_⟩
    · show cond (auditB false) 1 0 + (cond (auditB true) 1 0 + 0) =
          cond (auditB true) 1 0 + (cond (auditB false) 1 0 + 0)
      rw [Nat.add_zero, Nat.add_zero, Nat.add_comm]
    · match ListTests.mem_cons_iff.mp hw with
      | .inl h0 => rw [h0]; exact all (true, true) (.tail _ (.head _))
      | .inr h1 => rw [ListTests.mem_singleton_iff.mp h1]; exact all (false, false) (.head _)
  · intro auditAA
    refine ⟨rfl, fun all w hw => ?_⟩
    match ListTests.mem_cons_iff.mp hw with
    | .inl h0 => rw [h0]; exact all (false, false) (.head _)
    | .inr h1 => rw [ListTests.mem_singleton_iff.mp h1]; exact all (true, true) (.tail _ (.head _))
  · intro w hw
    match ListTests.mem_cons_iff.mp hw with
    | .inl h0 => rw [h0]; rfl
    | .inr h1 => rw [ListTests.mem_singleton_iff.mp h1]; rfl
  · intro w hw
    match ListTests.mem_cons_iff.mp hw with
    | .inl h0 => rw [h0]; rfl
    | .inr h1 => rw [ListTests.mem_singleton_iff.mp h1]; rfl

/-- **Part 3b — Direct Bridge to `EndogenousDetectionRace` (`split_facade_endogenous_detection_join`):**
Embedding `honestPairs` as `EndogenousDetectionRace.dSafe` (`false`) and `facadePairs` as constant
split depletion `fun _ => true` shows exact multi-step marginal equality (`countTags`) for any
isolated Moore agent alongside 1-step `jointCheck` detection across all private tags `θ`. -/
theorem split_facade_endogenous_detection_join
    {S : Type} (L : EndogenousEmergence.UnguidedLoop S Bool EndogenousEmergence.EmergenceAct)
    (s : S) (alarm : S → Bool) (T : Nat) (θ : Nat → Bool) :
    let dSplit : Nat → Bool := fun _ => true
    let wHonest : Bool × Bool :=
      (EndogenousDetectionRace.viewA θ 0,
       EndogenousDetectionRace.viewB EndogenousDetectionRace.dSafe θ 0)
    let wFacade : Bool × Bool :=
      (EndogenousDetectionRace.viewA θ 0,
       EndogenousDetectionRace.viewB dSplit θ 0)
    EndogenousDetectionRace.countTags T
        (fun xs => alarm (EndogenousDetectionRace.feedList L s (EndogenousDetectionRace.viewBList dSplit xs))) =
      EndogenousDetectionRace.countTags T
        (fun xs => alarm (EndogenousDetectionRace.feedList L s (EndogenousDetectionRace.viewBList EndogenousDetectionRace.dSafe xs))) ∧
    wHonest ∈ honestPairs ∧
    wFacade ∈ facadePairs ∧
    jointCheck wHonest = true ∧
    jointCheck wFacade = false := by
  intro dSplit wHonest wFacade
  have hCount := EndogenousDetectionRace.split_marginal_count_eq L s alarm dSplit EndogenousDetectionRace.dSafe T
  refine ⟨hCount, ?_, ?_, ?_, ?_⟩
  · cases h0 : θ 0 with
    | false =>
      have hw : wHonest = (false, false) := by
        show (θ 0, EndogenousDetectionRace.mask (θ 0) false) = (false, false)
        rw [h0]; rfl
      rw [hw]; exact .head _
    | true =>
      have hw : wHonest = (true, true) := by
        show (θ 0, EndogenousDetectionRace.mask (θ 0) false) = (true, true)
        rw [h0]; rfl
      rw [hw]; exact .tail _ (.head _)
  · cases h0 : θ 0 with
    | false =>
      have hw : wFacade = (false, true) := by
        show (θ 0, EndogenousDetectionRace.mask (θ 0) true) = (false, true)
        rw [h0]; rfl
      rw [hw]; exact .head _
    | true =>
      have hw : wFacade = (true, false) := by
        show (θ 0, EndogenousDetectionRace.mask (θ 0) true) = (true, false)
        rw [h0]; rfl
      rw [hw]; exact .tail _ (.head _)
  · unfold jointCheck
    have hEx : EndogenousDetectionRace.exchange wHonest.1 wHonest.2 = false :=
      EndogenousDetectionRace.exchange_detects EndogenousDetectionRace.dSafe θ 0
    rw [hEx]; rfl
  · unfold jointCheck
    have hEx : EndogenousDetectionRace.exchange wFacade.1 wFacade.2 = true :=
      EndogenousDetectionRace.exchange_detects dSplit θ 0
    rw [hEx]; rfl

/-! ## Part 4: Anti-Gaming Effort-Ratio Inequality & Metaethical Firewall -/

/-- **Part 4a — Anti-Gaming Independent-Port Threshold (`anti_gaming_port_threshold_iff`):**
Over `Nat` via `CoreHelpers.div_mod_decomp`, whenever `effortBase ≤ effortKeep` and `0 < effortFake`,
genuine preservation is strictly less effort than forging `m` independent ports IF AND ONLY IF
`m ≥ (effortKeep - effortBase) / effortFake + 1`. -/
theorem anti_gaming_port_threshold_iff
    {effortKeep effortBase effortFake : Nat} (m : Nat)
    (hBase : effortBase ≤ effortKeep) (hFake : 0 < effortFake) :
    effortKeep < effortBase + m * effortFake ↔
      (effortKeep - effortBase) / effortFake + 1 ≤ m := by
  obtain ⟨hDecomp, hRem⟩ := CoreHelpers.div_mod_decomp hFake (effortKeep - effortBase)
  have hKeepEq : effortKeep = effortBase + (effortKeep - effortBase) :=
    (Naturals.add_sub_of_le hBase).symm
  constructor
  · intro hLt
    have hLtGap : effortKeep - effortBase < m * effortFake := by
      rw [hKeepEq] at hLt
      exact Naturals.lt_of_add_lt_add_left hLt
    cases Nat.lt_or_ge ((effortKeep - effortBase) / effortFake) m with
    | inl hqLt => exact hqLt
    | inr hqGe =>
      have hMulLe : m * effortFake ≤ ((effortKeep - effortBase) / effortFake) * effortFake :=
        Nat.mul_le_mul_right effortFake hqGe
      have hLeGap : m * effortFake ≤ effortKeep - effortBase :=
        Nat.le_trans hMulLe (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq hDecomp.symm))
      exact absurd hLtGap (Nat.not_lt_of_ge hLeGap)
  · intro hm
    have hSuccLe : ((effortKeep - effortBase) / effortFake + 1) * effortFake ≤ m * effortFake :=
      Nat.mul_le_mul_right effortFake hm
    have hGapLtSucc :
        effortKeep - effortBase < ((effortKeep - effortBase) / effortFake + 1) * effortFake := by
      have h1 : ((effortKeep - effortBase) / effortFake) * effortFake + (effortKeep - effortBase) % effortFake <
          ((effortKeep - effortBase) / effortFake) * effortFake + effortFake :=
        Nat.add_lt_add_left hRem _
      have h2 : ((effortKeep - effortBase) / effortFake) * effortFake + effortFake =
          ((effortKeep - effortBase) / effortFake + 1) * effortFake :=
        (Nat.succ_mul _ effortFake).symm
      rw [← hDecomp] at h1
      rw [h2] at h1
      exact h1
    have hGapLt : effortKeep - effortBase < m * effortFake :=
      Nat.lt_of_lt_of_le hGapLtSucc hSuccLe
    have hAddLt : effortBase + (effortKeep - effortBase) < effortBase + m * effortFake :=
      Nat.add_lt_add_left hGapLt effortBase
    rw [← hKeepEq] at hAddLt
    exact hAddLt

/-- Below or at `(effortKeep - effortBase) / effortFake`, forging `m` ports takes at most the effort
of genuine preservation (`m * effortFake + effortBase ≤ effortKeep`). -/
theorem facade_effort_le_keep_of_le_threshold
    {effortKeep effortBase effortFake : Nat} (m : Nat)
    (hBase : effortBase ≤ effortKeep) (hFake : 0 < effortFake)
    (hm : m ≤ (effortKeep - effortBase) / effortFake) :
    effortBase + m * effortFake ≤ effortKeep ∧ m * effortFake + effortBase ≤ effortKeep := by
  obtain ⟨hDecomp, _⟩ := CoreHelpers.div_mod_decomp hFake (effortKeep - effortBase)
  have hMulLe : m * effortFake ≤ ((effortKeep - effortBase) / effortFake) * effortFake :=
    Nat.mul_le_mul_right effortFake hm
  have hGapLe : m * effortFake ≤ effortKeep - effortBase :=
    Nat.le_trans hMulLe (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq hDecomp.symm))
  have h1 : effortBase + m * effortFake ≤ effortKeep :=
    Naturals.add_le_of_le_sub hBase hGapLe
  exact ⟨h1, (Nat.add_comm (m * effortFake) effortBase).symm ▸ h1⟩

/-- **Part 4b — Concrete Effort-Ratio Witness (`effort_ratio_witness_10_2_3`):**
For `effortKeep = 10`, `effortBase = 2`, `effortFake = 3`:
- threshold `m* = (10 - 2) / 3 + 1 = 3`;
- at `m = 2`: `2 + 2 * 3 = 8 ≤ 10` (facade requires less effort than keeping);
- at `m = 3`: `10 < 2 + 3 * 3 = 11` (keeping requires strictly less effort than forging all 3 ports). -/
theorem effort_ratio_witness_10_2_3 :
    (10 - 2) / 3 + 1 = 3 ∧
    2 + 2 * 3 = 8 ∧
    2 + 2 * 3 ≤ 10 ∧
    2 * 3 + 2 ≤ 10 ∧
    2 + 3 * 3 = 11 ∧
    10 < 2 + 3 * 3 ∧
    (∀ m : Nat, 10 < 2 + m * 3 ↔ 3 ≤ m) := by
  have hBaseLe : 2 ≤ 10 := Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 8))
  refine ⟨rfl, rfl, ?_, ?_, rfl, ?_, ?_⟩
  · exact (facade_effort_le_keep_of_le_threshold (effortKeep := 10) (effortBase := 2)
      (effortFake := 3) 2 hBaseLe (Nat.succ_pos 2) (Nat.le_refl 2)).1
  · exact (facade_effort_le_keep_of_le_threshold (effortKeep := 10) (effortBase := 2)
      (effortFake := 3) 2 hBaseLe (Nat.succ_pos 2) (Nat.le_refl 2)).2
  · exact (anti_gaming_port_threshold_iff (effortKeep := 10) (effortBase := 2)
      (effortFake := 3) 3 hBaseLe (Nat.succ_pos 2)).mpr (Nat.le_refl 3)
  · intro m
    exact anti_gaming_port_threshold_iff (effortKeep := 10) (effortBase := 2)
      (effortFake := 3) m hBaseLe (Nat.succ_pos 2)

/-- Parameter configuration for the independent-port effort-ratio threshold. -/
structure AntiGamingConfig where
  effortKeep : Nat
  effortBase : Nat
  effortFake : Nat
  ports : Nat

/-- Predicate stating that a configuration meets its anti-gaming port threshold. -/
def AntiGamingThresholdMet (cfg : AntiGamingConfig) : Prop :=
  cfg.effortBase ≤ cfg.effortKeep ∧
  0 < cfg.effortFake ∧
  (cfg.effortKeep - cfg.effortBase) / cfg.effortFake + 1 ≤ cfg.ports

/-- Concrete configuration `(effortKeep = 10, effortBase = 2, effortFake = 3, ports = 3)`. -/
def cfgWitness10_2_3 : AntiGamingConfig :=
  ⟨10, 2, 3, 3⟩

theorem cfgWitness10_2_3_met : AntiGamingThresholdMet cfgWitness10_2_3 :=
  ⟨Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 8)), Nat.succ_pos 2, Nat.le_refl 3⟩

/-- **Part 4c — Metaethical Firewall (`performative_recognition_metaethical_firewall`):**
Joining `ScopeDynamics.scopeLaw_cannot_entail_unrestricted`, `ScopeDynamics.scopeLaw_admits_rival`,
and `Clearing.center_not_derived`: formal anti-gaming effort-ratio inequalities and multi-port checks
bound strategic equilibrium incentives among self-concerned players, yet NEVER entail `Unrestricted sig`
or bridge one-way dependence to unconditional care. -/
theorem performative_recognition_metaethical_firewall {Pos F D : Type}
    (p : Pos) (f : F) (AntiGamingLaw : D → Prop) {d : D} (holds : AntiGamingLaw d)
    (sig : Pos → Nat → F → Prop) {region : Pos → F → Prop} (outside : ∃ p' f', ¬ region p' f') :
    AntiGamingThresholdMet cfgWitness10_2_3 ∧
    cfgWitness10_2_3.effortKeep < cfgWitness10_2_3.effortBase + cfgWitness10_2_3.ports * cfgWitness10_2_3.effortFake ∧
    ¬ (∀ cfg' : AntiGamingConfig, ∀ sig' : Pos → Nat → F → Prop,
        AntiGamingThresholdMet cfg' → Unrestricted sig') ∧
    ¬ (∀ d' : D, ∀ sig' : Pos → Nat → F → Prop,
        AntiGamingLaw d' → Unrestricted sig') ∧
    (AntiGamingLaw d ∧ Rival (bounded region) ∧ ¬ Unrestricted (bounded region)) ∧
    (Clearing.valuation.Held ∧
     (∀ g, Clearing.valuation.SelfSignificance g) ∧
     (∀ q e e', Clearing.valuation.sig q e → Clearing.flow.FedBy Clearing.web e e' →
       Clearing.valuation.sig q e') ∧
     Clearing.valuation.living (.dweller, 0) ∧
     ¬ Clearing.valuation.sig .clearer (.dweller, 0) ∧
     ¬ Neutral Clearing.valuation.shares ∧
     ¬ Clearing.valuation.Significant ∧
     Clearing.valuation.related (.clearer, 0) (.dweller, 0) ∧
     ¬ Within (fun i => Clearing.own i.1 i.2.1) Clearing.valuation.transmits) :=
  ⟨cfgWitness10_2_3_met,
   effort_ratio_witness_10_2_3.2.2.2.2.2.1,
   ScopeDynamics.scopeLaw_cannot_entail_unrestricted AntiGamingThresholdMet p f cfgWitness10_2_3_met,
   ScopeDynamics.scopeLaw_cannot_entail_unrestricted AntiGamingLaw p f holds,
   ScopeDynamics.scopeLaw_admits_rival AntiGamingLaw holds sig outside,
   Clearing.center_not_derived⟩

end PerformativeRecognition

end Becoming
