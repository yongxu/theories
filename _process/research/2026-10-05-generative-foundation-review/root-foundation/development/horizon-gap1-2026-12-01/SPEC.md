# Track 4 Horizon R&D Spec — Gap #1: Endogenous Discovery + Costed Interface Switch + Timely Successor Handoff

> **Target Path:** `/Users/ren/theories/tmp/horizon-gap1-2026-12-01/SPEC.md`
> **Standing:** Specification (`[Spec — not yet compiled]`; anti-duplication sweep verified against local `main` and active `work/frontier-cliffs/` sources on 1 December 2026).
> **Scope & Write Boundary:** Read-only audit + frozen design spec. Zero tracked files or worktrees modified.

---

## 0. Gap Statement (from `SURVEY.md` Gap #1 & `_process/FRONTIER-PLAN.md` Candidate 1)

> *"Derive probe choice from visible history, pay probe and switch cost, preserve safety invariant across the interface transition, and hand off to a successor before margin exhaustion — on one unified run."*

Every building block exists in isolation on `main` or in `work/frontier-cliffs/`, **but no theorem currently derives an adaptive multi-step probe choice from visible history, pays both probe and interface-switch draws from one live reserve ledger, preserves safety across an anchored interface change, and completes a record-carrying handoff to a partial-observation successor strictly before margin exhaustion on a single unified process run.**

---

## 1. Anti-Duplication Sweep (`main` + `work/frontier-cliffs/`, Rule 4)

### 1.1 What is already proved on `main` and where each stops

| Module (exact path) | What is proved (exact declarations) | Supplied externally / static | Exact seam where the proof stops |
|---|---|---|---|
| `ScaleIrreducibility.LearnedInterface` (`experiments/integrated-correction/.../lean/scale-irreducibility/ScaleIrreducibility/LearnedInterface.lean`) | `exact_after_probe`: `splitBy O p` is an `ExactSummary` iff `(O.obs, p.read)` fibers preserve `ContextEq live`; `xor_probe_refinement_exact_interface` separates `pXor1` from `splitBy (splitBy oConstXor pXor1) pXor2`; `mutual_encounter_zero_xorDebit_creates_both_capacities` | `O`, `p`, and sequence `oConstXor → pXor1 → pXor2` supplied statically | Static partition algebra only: no dynamical state step, no visible-history probe choice, no live reserve debit, no handoff |
| `Becoming.SeamLoopSwitchoverBridge` & `Becoming.OpenEndedComposition` (`experiments/integrated-correction/.../lean/becoming/Becoming/`) | `detected_upgrade_preserves_switchover_kernel_on_run`, `switchoverChain_viability_kernel_on_K`, `switchoverChain_nonDeadlock`, `EndogenousSiteDiscoveryWitness.{endogenous_site_discovery_protects_both, silent_unmodelled_site_impossibility}` | External `hStep` (`Ctrl` already steps inside `switchoverClosedProcess`), external `hTrigger` (`detect ... = true → φ (r.act t_det) = .upgrade e_next p_next`), externally supplied `Cert e'`, `Total e'`, `AnchorStep`, `switchDraw` | Trigger and post-upgrade target `(e_next, p_next)` are assumed already valid on the fired step; no probe choice or probe cost deduction from visible history; no successor record/erasure seam |
| `Becoming.PulseSiteCapDiscovery` (`.../becoming/Becoming/PulseSiteCapDiscovery.lean`) | `pulse_delta_eq_one_iff_route_eq`, `inferredClass_bijective_on_touched`, `old_rep_preserves_site_floor`, `assignValid_iff_scheduleExecutes`, `coevolution_admits_new_joint_capability`, `pulse_schedule_discharges_switchover_gate_and_kernel`, 4 sharpness countermodels | Static handle list `handles`, uncharged `pulseDelta`, static `pulseSwitchDraw = 2` fed into `SwitchoverHandoffGate` | Probes are offline catalog checks without live reserve debit or history-driven stopping; switchover gate is discharged statically |
| `Becoming.DynamicSiteCapDiscovery` (`.../becoming/Becoming/DynamicSiteCapDiscovery.lean`) | `confirmLeaseReprobe_catches_alias_drift`, `leaseWindow_preserves_commit_load`, `reprobe_refresh_recovers_after_precommit_rewire`, `rewire_outside_lease_defeats_any_precommit_verifier`, `jointLoadProbe_true_iff_multiResourceAdmits`, `pairwise_only_probing_blind_to_shared_cap`, `minimax_iff_uniform_switchover_gate`, `dynamicDiscovery_discharges_minimax_switchover_kernel`, `underestimated_d_hi_breaks_switchover_gate` | External `(t_probe, t_reprobe, anchors, assign)`, uncharged `jointLoadProbe`, externally supplied `[d_lo, d_hi]` and `x₀ = 8` | Composes pre-commit check + bottleneck check + minimax switchover gate offline; no closed-loop policy deriving probes from visible history, no successor handoff channel |
| `Becoming.EndogenousHeadroomDP` (`.../becoming/Becoming/EndogenousHeadroomDP.lean`) | `V k d`, computable `synthStrategy` (`0` axioms), `minHeadroom_le_iff_exists_strategy`, `correlated_headroom_2_vs_naive_sum_4`, `silent_positive_debit_cycle_no_finite_headroom`, `captured_action_breaks_winning_strategy` | Fixed probe depth `k`, one-shot static terminal remedy debit map `b_r : Rem → Q → ExtNat`, no `gain` (`res' = res - c` only) | Terminates at a one-shot `Rem` without an interface transition `O → O'`, switch cost, infinite-horizon post-handoff `Viability.Kernel`, or successor observation mask |
| `GenerativeViability.Core` (`.../generative-viability/GenerativeViability/Core.lean`) | `selectProbe`, `closedLoopStep`, `headroom_gated_refinement_bound_and_kernel`, `universal_tension_split_opens_correction`, `xor_greedy_single_probe_stalls`, `closedLoopKeepsFloorAndSplits_phaseSys` | Greedy 1-step first-match `selectProbe`, externally supplied `InductiveRenewSafe Inv` certificate | Stalls on multi-probe dependencies (`xor_greedy_single_probe_stalls` returns `none` at `k = 1`); single fixed agent without `AnchorStep`/decoder change, switchover draw, or successor handoff |
| `Becoming.ActiveInquiryLoop` (`.../becoming/Becoming/ActiveInquiryLoop.lean`) | `exploration_margin_sandwich_viable` (`ExploreMarginInv` → `Viability.Kernel`), `ActiveProbeWitness`, 4 passive/delay impossibilities (`exploration_untaken_silence_collapse`, `learnable_passive_underdetermined`, `limit_passive_delay_obstruction`, `exploration_deadline_impossibility`) | **Exogenous** fixed `horizon : Nat` and open-loop `plan : Nat → Probe`, external `probe_identifies` premise, zero switch cost at `.probe → .operate`, direct internal state `hat : Θ` | Probe choice is open-loop (`plan t`), not derived from `hist`; cannot stop probing early; no interface-switch debit; no successor observation-record channel |
| `Becoming.MatchedHandoff` & `Becoming.GuardHorizon` (`experiments/shared-encounter/lean/Becoming/MatchedHandoff.lean`, `.../Becoming/GuardHorizon.lean`) | `uniform_policy_iff_fiber_feasible`; `matched_handoff` (`¬ UniformPolicy (read false) ∧ UniformPolicy (read true) ∧ ¬ UniformPolicy (eraseSample ∘ read true)`); `silent_decoder_flip_refutes` | Hardcoded Round-1 pairing `firstStep`, fixed tick-1 handoff, 1-step terminal `finish` | Proves record-retention separation at a fixed 2-tick plant, without endogenous probe selection, multi-step adaptation, or eternal post-handoff viability |
| `OpenConcern.Core` (`.../concern-emergence/OpenConcern/Core.lean`) | `ConcernPullback`, `ConcernHandoff`, `w1RelabelProbeB_admissible_baseHandoff`, `w1RelabelStage_admits_diagonal_proj_without_rule2_grounding` | `ConcernPullback` and `AdmissibleHandoff` supplied externally | Structural invariant & Rule-2 relabelling boundary on handoffs; does not synthesize probes along a run |
| `ConstructiveSynthesis.{PartialObsSynthesis, VilleSupermartingale, WaldChernoffDetection}` | Exact `POGame` belief `Gfp` synthesis (`≤ 2^|X|`), anytime Ville `e`-processes, Wald–Chernoff lower bound `binaryKL / maxActionKL ≤ expectedStop` & `stochastic_competing_clocks_impossibility` | Fixed `POGame` observation map (`PartialObs`), fixed `Obs` stream (`Ville`), lower bound only (`WaldChernoff`) | Tier `+1` (`Mathlib`); no adaptive interface-change + costed switchover + successor handoff on one run |

### 1.2 What active work in `work/frontier-cliffs/` (`2f8970fa`) already covers vs. what stays open

Read directly from `/Users/ren/theories/work/frontier-cliffs/FrontierCliffs/`:
- **`GuardedPolyTr.lean` (`Init`-only, `0` axioms):** Formalizes `InterfaceSystem` (`I, Act, Obs, nextI`), `PolyHist`, `CausalPolicy`, `GuardedWorld`, `PolyViabKernel`, soundness & constructive completeness (`polyTr_complete_fin`, `polyTr_complete_of_witness`), dynamic `coarse ↔ fine` separation (`strict_polyTr_beats_static_poly`), and `OpenFuture` (`oplax_switch_preserves_open_future` + 3 countermodels: `floor_wireheading_countermodel`, `refinement_suicide_countermodel`, `irreversible_self_blinding_countermodel`).
  - **Exact remaining seam in `GuardedPolyTr`:**
    1. `polyTr_complete_fin` requires an **externally supplied sound-and-complete `PolyViabKernel` oracle `kerBool`** (`hker_sound`, `hker_complete`) and finite `xList`; it does *not* compute a minimax reserve/headroom DP over unbounded dynamic `Nat` reserves (`res' = (res - draw) + gain` with pre-subtraction floor guard `floor + draw ≤ res`).
    2. `CausalPolicy` retains full unbounded history `PolyHist S i n` forever on one actor; there is **no predecessor–successor handoff seam** masking predecessor history behind an explicit `Record` channel (`succObs ι rec x`) and **no guaranteed finite stopping time $\tau \le k₀$** before margin exhaustion.
- **`StochasticPolyTr.lean` (`Mathlib`):** Proves `PolyTree` KL chain rules (`leafKL_eq_expectedStepKL`), `endogenous_time_clock`, `reserve_energy_kl_wall`, `two_stage_bootstrapping_separation`, `tensor_interface_outrunning_wall`, and `reciprocal_gated_reshaping_contract`.
  - **Exact remaining seam:** Tier `+1` probabilistic information bounds on given `PolyTree`s; does not give constructive `0`-axiom `Init`-only probe synthesis, dynamic `Nat` reserve transfer `(res - draw) + gain`, or deterministic/adversarial `Viability.Kernel` handoff.
- **`DirectedHandoffs.lean`, `StridedBlockSmallGain.lean`, `StochasticCoarseLaxSim.lean`, `ConeDiversity.lean`, `StrategicDissipativeCoexistence.lean`:** Address non-Abelian upgrade ordering (`green_dashboard_deadlock_basin`), heterogeneous-stride LCM small-gain, non-Markovian coarse Ville bounds, conic diversity Farkas walls, and strategic PPE coexistence. None duplicates Gap #1's history-derived probe + costed switch + timely successor handoff loop.

**Rule 4 anti-duplication mandate for Gap #1:** Do **not** re-prove:
- `ExactSummary` fiber characterization (`LearnedInterface.exact_after_probe` / `Kernel.Modal.exactSummary_iff_fibers`),
- `GuardHorizon.uniform_policy_iff_fiber_feasible`,
- `GuardedPolyTr`'s `PolyViabKernel` coinduction / `OpenFuture` core, or
- `StochasticPolyTr`'s `PolyTree` KL chain rule.
Instead, build the **exact missing bridge**: `Init`-only computable multi-step minimax discovery DP (`V` over `PrefixSummary`) driving a history-only predecessor policy through an explicit costed switchover and `Record`-mediated successor handoff on one unified `Process`.

---

## 2. Frozen Mathematical & Lean 4 Core Specification (`Init`-Only, `0` Axioms)

### 2.1 `v2` Clean-Core Design Conventions Followed

1. **Pure `Init`-only, `0` axioms:** No `Mathlib`, no `Classical.choice`, no `propext`, no `funext`, no `Quot.sound`, no `sorry`.
2. **Zero algebraic/order typeclasses:** Avoids `Init`-vs-`Mathlib` typeclass diamonds (`BEq`, `Fintype`, `Preorder`). Finite decidable equality uses explicit `EqDecision α` records; finite lists replace `Fintype`.
3. **100% plain ASCII English identifiers:** No guillemets (`«»`), no market vocabulary.
4. **Separation of Data (`DiscoverySystem`) from Named Premises (`DiscoveryPremises`):** Every situational hypothesis lives as a named `Prop` field of `DiscoveryPremises`, giving 1-to-1 coordinates for `@[daoli_wall ... drops ...]` countermodels.

### 2.2 Exact Reserve-Accounting Algebra (`PrefixSummary`)

When reserve updates via `res' = (res - draw) + gain` with the **pre-subtraction floor guard** `floor + draw ≤ res` (preventing `Nat`-subtraction truncation at zero), backward headroom propagates via:
$$\mathrm{stepReq}(\text{floor}, d, g, R_{\text{next}}) := d + \max(\text{floor},\; R_{\text{next}} - g).$$
**Exact algebraic composition law (holds unconditionally for all `Nat`):** Every finite prefix of transitions $(d_1, g_1), \dots, (d_t, g_t)$ collapses into a 3-`Nat` normal form `PrefixSummary := ⟨peakReq, sumDraw, sumGain⟩` where:
$$\mathrm{evalPrefix}(\langle M, D, G \rangle, R) := \max(M,\; (R + D) - G),$$
$$\mathrm{extendPrefix}(\langle M, D, G \rangle, \text{floor}, d, g) := \langle \max(M,\; (d + \text{floor} + D) - G),\; d + D,\; g + G \rangle,$$
satisfying the **exact composition identity**:
$$\mathrm{evalPrefix}(\mathrm{extendPrefix}(ps, \text{floor}, d, g), R) = \mathrm{evalPrefix}(ps,\; d + \max(\text{floor}, R - g))$$
and **exact path-correlation preservation** (dissolving the naive additive `2 + 2 = 4` vs `2` gap from `EndogenousHeadroomDP` even when probes replenish `gain > 0`!).

### 2.3 Proposed Lean 4 Types & Computable Synthesis `[Spec — not yet compiled]`

```lean
namespace Becoming.Core.EndogenousDiscoveryHandoff

/-- Extended natural number (`inf` = infeasible / uncertified). -/
inductive ExtNat where
  | fin (n : Nat)
  | inf

def extLe : ExtNat → ExtNat → Bool
  | .fin a, .fin b => Nat.ble a b
  | .fin _, .inf => true
  | .inf, .fin _ => false
  | .inf, .inf => true

abbrev ExtLe (x y : ExtNat) : Prop := extLe x y = true

def extMin (a b : ExtNat) : ExtNat := if extLe a b then a else b
def extMax (a b : ExtNat) : ExtNat := if extLe a b then b else a

def foldExtMin {α : Type} (xs : List α) (f : α → ExtNat) : ExtNat :=
  xs.foldr (fun x acc => extMin (f x) acc) .inf

def foldExtMax {α : Type} (xs : List α) (f : α → ExtNat) : ExtNat :=
  xs.foldr (fun x acc => extMax (f x) acc) (.fin 0)

def pickMin {α : Type} (f : α → ExtNat) (fallback : α) : List α → α
  | [] => fallback
  | x :: xs => if extLe (f x) (foldExtMin xs f) then x else pickMin f fallback xs

/-- Explicit decidable equality carrier (zero typeclasses). -/
structure EqDecision (α : Type) where
  eq : α → α → Bool
  eq_iff : ∀ a b, eq a b = true ↔ a = b

/-- Exact 3-Nat normal form for backward reserve requirements along a probe/switch prefix. -/
structure PrefixSummary where
  peakReq : Nat
  sumDraw : Nat
  sumGain : Nat

def prefixInit (floor : Nat) : PrefixSummary := ⟨floor, 0, 0⟩

def extendPrefix (ps : PrefixSummary) (floor draw gain : Nat) : PrefixSummary :=
  ⟨Nat.max ps.peakReq ((draw + floor + ps.sumDraw) - ps.sumGain),
   draw + ps.sumDraw,
   gain + ps.sumGain⟩

def evalPrefix (ps : PrefixSummary) (nextReq : Nat) : Nat :=
  Nat.max ps.peakReq ((nextReq + ps.sumDraw) - ps.sumGain)

def evalPrefixExt (ps : PrefixSummary) : ExtNat → ExtNat
  | .inf => .inf
  | .fin r => .fin (evalPrefix ps r)

def stepReq (floor draw gain : Nat) : ExtNat → ExtNat
  | .inf => .inf
  | .fin r => .fin (draw + Nat.max floor (r - gain))

/-- Data-only specification of the unified discovery + switch + handoff plant.
    Contains ZERO situational `Prop` obligations (those live in `DiscoveryPremises`). -/
structure DiscoverySystem where
  X : Type
  Obs0 : Type
  ProbeId : Type
  ProbeOut : Type
  Iface : Type
  Record : Type
  SuccObs : Type
  Cmd : Type
  eqObs0 : EqDecision Obs0
  eqOut : EqDecision ProbeOut
  initStates : List X
  probes : List ProbeId
  probeOuts : List ProbeOut
  ifaces : List Iface
  records : List Record
  floor : Nat
  obs0 : X → Obs0
  succObs : Iface → Record → X → SuccObs   -- partial-obs + record-retention channel
  preSafe : X → Bool
  postSafe : Iface → X → Bool
  -- Real relational plant dynamics (arbitrary, not forced finite-list):
  preStep : X → ProbeId → ProbeOut → Nat → Nat → X → Prop
  switchStep : Iface → X → Nat → Nat → X → Prop
  postStep : Iface → X → Cmd → Nat → Nat → X → Prop
  -- Computable finite planner over-approximations & post-handoff headroom function:
  modelPre : X → ProbeId → List (ProbeOut × Nat × Nat × X)
  modelSwitch : Iface → X → List (Nat × Nat × X)
  postNeed : Iface → Record → X → ExtNat

/-- Visible history seen by the predecessor (reverse-chronological probe steps). -/
structure VisHist (Obs0 ProbeId ProbeOut : Type) where
  initObs : Obs0
  steps : List (ProbeId × ProbeOut)

inductive PreAct (ProbeId Iface Record : Type) where
  | probe (p : ProbeId)
  | handoff (ι : Iface) (rec : Record)

/-- Unified closed-loop state across discovery (`.pre`) and successor control (`.post`). -/
inductive UnifiedState (X Obs0 ProbeId ProbeOut Iface Record : Type) where
  | pre (x : X) (res : Nat) (hist : VisHist Obs0 ProbeId ProbeOut)
  | post (x : X) (res : Nat) (ι : Iface) (rec : Record)

inductive UnifiedAct (ProbeId Iface Record Cmd : Type) where
  | preProbe (p : ProbeId)
  | preHandoff (ι : Iface) (rec : Record)
  | postCmd (c : Cmd)

/-- Unified safety guard: pre-handoff config safety + floor, and anchored post-handoff safety + floor. -/
def UnifiedGuard (sys : DiscoverySystem) :
    UnifiedState sys.X sys.Obs0 sys.ProbeId sys.ProbeOut sys.Iface sys.Record → Prop
  | .pre x res _ => sys.preSafe x = true ∧ sys.floor ≤ res
  | .post x res ι _ => sys.postSafe ι x = true ∧ sys.preSafe x = true ∧ sys.floor ≤ res

/-- Unified closed-loop process driven by:
    - predecessor policy `prePol : VisHist → PreAct` (no latent state access),
    - successor policy `succPol : Iface → SuccObs → Cmd` (reads only `ι` and `succObs ι rec x`). -/
inductive UnifiedStep (sys : DiscoverySystem)
    (prePol : VisHist sys.Obs0 sys.ProbeId sys.ProbeOut → PreAct sys.ProbeId sys.Iface sys.Record)
    (succPol : sys.Iface → sys.SuccObs → sys.Cmd) :
    UnifiedState sys.X sys.Obs0 sys.ProbeId sys.ProbeOut sys.Iface sys.Record →
    UnifiedAct sys.ProbeId sys.Iface sys.Record sys.Cmd →
    UnifiedState sys.X sys.Obs0 sys.ProbeId sys.ProbeOut sys.Iface sys.Record → Prop where
  | probe {x x' : sys.X} {res d g : Nat} {hist : VisHist sys.Obs0 sys.ProbeId sys.ProbeOut}
      {p : sys.ProbeId} {y : sys.ProbeOut} :
      prePol hist = .probe p →
      sys.preStep x p y d g x' →
      UnifiedStep sys prePol succPol
        (.pre x res hist) (.preProbe p) (.pre x' ((res - d) + g) ⟨hist.initObs, (p, y) :: hist.steps⟩)
  | handoff {x x' : sys.X} {res sd sg : Nat} {hist : VisHist sys.Obs0 sys.ProbeId sys.ProbeOut}
      {ι : sys.Iface} {rec : sys.Record} :
      prePol hist = .handoff ι rec →
      sys.switchStep ι x sd sg x' →
      UnifiedStep sys prePol succPol
        (.pre x res hist) (.preHandoff ι rec) (.post x' ((res - sd) + sg) ι rec)
  | operate {x x' : sys.X} {res d g : Nat} {ι : sys.Iface} {rec : sys.Record} :
      sys.postStep ι x (succPol ι (sys.succObs ι rec x)) d g x' →
      UnifiedStep sys prePol succPol
        (.post x res ι rec) (.postCmd (succPol ι (sys.succObs ι rec x))) (.post x' ((res - d) + g) ι rec)

/-! ## Computable Minimax Belief & History-Derived Policy Synthesis (`0` Axioms) -/

def initBelief (sys : DiscoverySystem) (o0 : sys.Obs0) : List (sys.X × PrefixSummary) :=
  (sys.initStates.filter (fun x => sys.eqObs0.eq (sys.obs0 x) o0)).map
    (fun x => (x, prefixInit sys.floor))

def beliefStep (sys : DiscoverySystem) (B : List (sys.X × PrefixSummary))
    (p : sys.ProbeId) (y : sys.ProbeOut) : List (sys.X × PrefixSummary) :=
  B.flatMap fun (x, ps) =>
    (sys.modelPre x p).filterMap fun (y', dm, gm, x') =>
      if sys.eqOut.eq y' y then some (x', extendPrefix ps sys.floor dm gm) else none

def beliefOfHist (sys : DiscoverySystem) :
    VisHist sys.Obs0 sys.ProbeId sys.ProbeOut → List (sys.X × PrefixSummary)
  | ⟨o0, []⟩ => initBelief sys o0
  | ⟨o0, (p, y) :: rest⟩ => beliefStep sys (beliefOfHist sys ⟨o0, rest⟩) p y

def probeAdmissible (sys : DiscoverySystem) (B : List (sys.X × PrefixSummary)) (p : sys.ProbeId) : Bool :=
  B.all fun (x, _) => !(sys.modelPre x p).isEmpty && (sys.modelPre x p).all fun (_, _, _, x') => sys.preSafe x'

def handoffAdmissible (sys : DiscoverySystem) (B : List (sys.X × PrefixSummary)) (ι : sys.Iface) : Bool :=
  B.all fun (x, _) => !(sys.modelSwitch ι x).isEmpty && (sys.modelSwitch ι x).all fun (_, _, x') => sys.postSafe ι x'

def handoffPairs (sys : DiscoverySystem) : List (sys.Iface × sys.Record) :=
  sys.ifaces.flatMap fun ι => sys.records.map fun rec => (ι, rec)

def handoffPairCost (sys : DiscoverySystem) (B : List (sys.X × PrefixSummary))
    (ir : sys.Iface × sys.Record) : ExtNat :=
  if B.isEmpty then .fin 0
  else if handoffAdmissible sys B ir.1 then
    foldExtMax B fun (x, ps) =>
      foldExtMax (sys.modelSwitch ir.1 x) fun (sd, sg, x') =>
        evalPrefixExt (extendPrefix ps sys.floor sd sg) (sys.postNeed ir.1 ir.2 x')
  else .inf

def V_handoff (sys : DiscoverySystem) (B : List (sys.X × PrefixSummary)) : ExtNat :=
  foldExtMin (handoffPairs sys) (handoffPairCost sys B)

mutual
  def V_probe (sys : DiscoverySystem) (k : Nat) (B : List (sys.X × PrefixSummary)) (p : sys.ProbeId) : ExtNat :=
    if probeAdmissible sys B p then
      foldExtMax sys.probeOuts fun y =>
        let B' := beliefStep sys B p y
        if B'.isEmpty then .fin 0 else V sys k B'
    else .inf

  def V_probeStep (sys : DiscoverySystem) (k : Nat) (B : List (sys.X × PrefixSummary)) : ExtNat :=
    foldExtMin sys.probes (V_probe sys k B)

  def V (sys : DiscoverySystem) : Nat → List (sys.X × PrefixSummary) → ExtNat
    | 0, B => V_handoff sys B
    | k + 1, B => extMin (V_handoff sys B) (V_probeStep sys k B)
end

def synthAction (sys : DiscoverySystem) (p0 : sys.ProbeId) (ι0 : sys.Iface) (rec0 : sys.Record)
    (k : Nat) (B : List (sys.X × PrefixSummary)) : PreAct sys.ProbeId sys.Iface sys.Record :=
  match k with
  | 0 =>
    let best := pickMin (handoffPairCost sys B) (ι0, rec0) (handoffPairs sys)
    .handoff best.1 best.2
  | k' + 1 =>
    if extLe (V_handoff sys B) (V_probeStep sys k' B) then
      let best := pickMin (handoffPairCost sys B) (ι0, rec0) (handoffPairs sys)
      .handoff best.1 best.2
    else
      .probe (pickMin (V_probe sys k' B) p0 sys.probes)

/-- Endogenous history-only policy: derives probe or handoff strictly from visible history `h`. -/
def synthPrePolicy (sys : DiscoverySystem) (p0 : sys.ProbeId) (ι0 : sys.Iface) (rec0 : sys.Record)
    (k0 : Nat) (h : VisHist sys.Obs0 sys.ProbeId sys.ProbeOut) :
    PreAct sys.ProbeId sys.Iface sys.Record :=
  synthAction sys p0 ι0 rec0 (k0 - h.steps.length) (beliefOfHist sys h)
```

### 2.4 Named Situational Premise Structure & Main Theorem Signature `[Spec — not yet compiled]`

```lean
/-- Explicit named premise coordinates (12 irreducible fields; every field has a Wall in §3). -/
structure DiscoveryPremises (sys : DiscoverySystem)
    (succPol : sys.Iface → sys.SuccObs → sys.Cmd)
    (k0 : Nat) (x0 : sys.X) (res0 : Nat) : Prop where
  init_mem : x0 ∈ sys.initStates
  init_safe : sys.preSafe x0 = true
  probe_outs_complete : ∀ x p y d g x', sys.preStep x p y d g x' → y ∈ sys.probeOuts
  pre_step_covered : ∀ x p y d g x', sys.preStep x p y d g x' →
    ∃ dm gm, (y, dm, gm, x') ∈ sys.modelPre x p ∧ d ≤ dm ∧ gm ≤ g
  switch_step_covered : ∀ ι x sd sg x', sys.switchStep ι x sd sg x' →
    ∃ sd_m sg_m, (sd_m, sg_m, x') ∈ sys.modelSwitch ι x ∧ sd ≤ sd_m ∧ sg_m ≤ sg
  pre_live : ∀ x p, sys.preSafe x = true → sys.modelPre x p ≠ [] →
    ∃ y d g x', sys.preStep x p y d g x'
  switch_live : ∀ ι x, sys.preSafe x = true → sys.modelSwitch ι x ≠ [] →
    ∃ sd sg x', sys.switchStep ι x sd sg x'
  anchor_safe : ∀ ι x, sys.postSafe ι x = true → sys.preSafe x = true
  post_nondeadlock : ∀ ι rec x, sys.postNeed ι rec x ≠ .inf →
    ∃ d g x', sys.postStep ι x (succPol ι (sys.succObs ι rec x)) d g x'
  post_safe_closed : ∀ ι rec x d g x', sys.postNeed ι rec x ≠ .inf →
    sys.postStep ι x (succPol ι (sys.succObs ι rec x)) d g x' →
    sys.postSafe ι x' = true ∧ sys.postNeed ι rec x' ≠ .inf
  post_headroom_closed : ∀ ι rec x d g x', sys.postNeed ι rec x ≠ .inf →
    sys.postStep ι x (succPol ι (sys.succObs ι rec x)) d g x' →
    ExtLe (stepReq sys.floor d g (sys.postNeed ι rec x')) (sys.postNeed ι rec x)
  budget_sufficient : ExtLe (V sys k0 (initBelief sys (sys.obs0 x0))) (.fin res0)

/-- Main Gap #1 Target Theorem (`[Spec — not yet compiled]`, 0-axiom Init-only):
    Under `DiscoveryPremises`, the history-only synthesized policy `synthPrePolicy` coupled with
    `succPol` on one unified closed-loop process:
    1. Preserves `UnifiedGuard` (safety + floor) eternally (`ViabilityKernel`),
    2. Never deadlocks (`NonDeadlock`),
    3. Satisfies the pre-subtraction guard `floor + draw ≤ res` on every probe, switch, and post step,
    4. Completes discovery and executes an interface-switch + record-carrying handoff at a finite
       tick `τ ≤ k0` strictly before margin exhaustion (`postNeed ι* rec* x_{τ+1} ≤ res_{τ+1}`),
       staying in `.post` forever thereafter. -/
theorem endogenous_discovery_and_safe_handoff
    (sys : DiscoverySystem)
    (succPol : sys.Iface → sys.SuccObs → sys.Cmd)
    (p0 : sys.ProbeId) (ι0 : sys.Iface) (rec0 : sys.Record)
    (k0 : Nat) (x0 : sys.X) (res0 : Nat)
    (h : DiscoveryPremises sys succPol k0 x0 res0) :
    let prePol := synthPrePolicy sys p0 ι0 rec0 k0
    let step := UnifiedStep sys prePol succPol
    let s0 := UnifiedState.pre x0 res0 ⟨sys.obs0 x0, []⟩
    -- (0) Universal reachability safety invariant across pre, switch, and post:
    (∀ st, Reach (fun a b => ∃ act, step a act b) s0 st → UnifiedGuard sys st) ∧
    -- (1) Eternal unified ViabilityKernel across pre, switch, and post:
    ViabilityKernel (fun st st' => ∃ act, step st act st') (UnifiedGuard sys) s0 ∧
    -- (2) Non-deadlock everywhere reachable:
    (∀ st, Reach (fun a b => ∃ act, step a act b) s0 st → ∃ act st', step st act st') ∧
    -- (3) Pre-subtraction reserve safety on every probe, switch, and post step:
    (∀ x res hist p y d g x',
      Reach (fun a b => ∃ act, step a act b) s0 (.pre x res hist) →
      prePol hist = .probe p → sys.preStep x p y d g x' → sys.floor + d ≤ res) ∧
    (∀ x res hist ι rec sd sg x',
      Reach (fun a b => ∃ act, step a act b) s0 (.pre x res hist) →
      prePol hist = .handoff ι rec → sys.switchStep ι x sd sg x' →
      sys.floor + sd ≤ res ∧
      ∃ rPost, sys.postNeed ι rec x' = .fin rPost ∧ sys.floor ≤ rPost ∧ rPost ≤ (res - sd) + sg) ∧
    (∀ x res ι rec d g x',
      Reach (fun a b => ∃ act, step a act b) s0 (.post x res ι rec) →
      sys.postStep ι x (succPol ι (sys.succObs ι rec x)) d g x' → sys.floor + d ≤ res) ∧
    -- (4) Guaranteed finite-time handoff (τ ≤ k0) on every infinite closed-loop trajectory:
    (∀ (tr : Nat → UnifiedState sys.X sys.Obs0 sys.ProbeId sys.ProbeOut sys.Iface sys.Record)
       (acts : Nat → UnifiedAct sys.ProbeId sys.Iface sys.Record sys.Cmd),
      tr 0 = s0 → (∀ t, step (tr t) (acts t) (tr (t + 1))) →
      ∃ τ, τ ≤ k0 ∧
        (∃ x τRes hτ, tr τ = .pre x τRes hτ) ∧
        (∀ t, τ + 1 ≤ t → ∃ xt rt ιt rect, tr t = .post xt rt ιt rect ∧ UnifiedGuard sys (tr t)))
```

### 2.5 Companion Sharpness Theorems `[Spec — not yet compiled]`

1. **Competing-Clocks Deadline Obstruction (`late_handoff_exhausts_margin`):**
   If delaying in `.pre` incurs positive net step drain `1 ≤ Δ` (`d - g ≥ Δ`) while every post-handoff safe state requires `handoffThreshold := floor + sd_min + postMargin`, then for every trajectory that remains in `.pre` for `t` steps with `(res0 - handoffThreshold) < Δ * t`, no safe handoff exists at or after `t` (any switch violates `floor + sd ≤ res_t` or `postMargin ≤ res_{t+1}`).
2. **Minimax Tightness (`minHeadroom_exact_for_certified_handoff`):**
   When `postNeed` is exact (no policy reading `(ι, succObs ι rec x)` can keep `UnifiedGuard` and `NonDeadlock` from `x'` below `postNeed ι rec x'`), `V sys k0 (initBelief sys (sys.obs0 x0)) ≤ .fin res0` holds **iff** there exists *any* history-only `(≤ k0)`-probe policy satisfying (1)–(4).
3. **2-Bit XOR + Retained-vs-Erased Benchmark (`xor_handoff_separation_witness`):**
   Instantiates `DiscoverySystem` on `X = Bool × Bool`, `obs0 _ = ()`, probes `[p1, p2]` (each cost `1`), `switchCost = 2`, `floor = 3`, `Record = Option Bool`:
   - `V 0 = .inf` (blind `obs0`), `V 1 = .inf` (1-step greedy stalls — neither `p1` nor `p2` alone lowers worst burden),
   - `V 2 = .fin 7`: `synthPrePolicy` executes `p1` (`t=0`), `p2` (`t=1`), then `.handoff fine (some (b1 ⊕ b2))` (`t=2`), landing at `res_3 = 3 = floor` inside `ViabilityKernel`,
   - Erased records (`rec = none`) and unrefined interfaces (`ι = coarse`) yield `postNeed = .inf` and are automatically rejected.

---

## 3. Premise Walls — One Concrete Countermodel for EVERY Premise

Every field of `DiscoveryPremises` has an explicit, minimal finite countermodel (`1` or `2` states) where **the other 11 premises hold** and the conclusion fails:

| # | Dropped Premise | Minimal Finite Countermodel (`X`, `res0`, `floor`, `k0`) | Why all other 11 premises hold | Exact failure in conclusion |
|---|---|---|---|---|
| 1 | `init_mem` | `X = Bool`, `initStates = [false]`, `x0 = true`, `obs0 _ = ()`, `k0 = 0`, `floor = 1`, `res0 = 2`; `switchStep () x 0 0 x` (`modelSwitch` exact); `postNeed () () false = .fin 1`, `postNeed () () true = .inf`; `succPol () _ = false`; on `false`, `postStep` drains `(0, 0)`; on `true`, `postStep` drains `(2, 0)` | `V 0 (initBelief ())` only inspects `[false]` so `V 0 = .fin 1 ≤ 2`; `post_*` hold on `false` and vacuously on `true` (`postNeed = .inf`) | Handoff runs from `x0 = true`, enters `.post true 2`, then drains `2 - 2 = 0 < 1 = floor` at `t = 2` (and `postNeed = .inf` breaks switch spec) |
| 2 | `init_safe` | `X = Bool`, `initStates = [false]`, `x0 = false`, `k0 = 0`, `floor = 1`, `res0 = 1`; `preSafe x = x`, `postSafe () x = x`; `switchStep () _ 0 0 true` (`modelSwitch () _ = [(0,0,true)]`); `postStep () _ _ 0 0 true`; `postNeed () () _ = .fin 1` | `anchor_safe` holds (`postSafe = preSafe`); `V 0 = .fin 1 ≤ 1`; post phase on `true` is trivial `(0,0,true)` | `UnifiedGuard` fails immediately at `t = 0` (`preSafe false = false`) |
| 3 | `probe_outs_complete` | `X = Bool`, `initStates = [false, true]`, `x0 = true`, `obs0 _ = ()`, `k0 = 1`, `floor = 1`, `res0 = 2`; `probeOuts = [false]` (omits `true`!); `preSafe _ = true`, `postSafe () _ = true`; `preStep false` emits `y = false, d = 0` (`x'=false`), `preStep true` emits `y = true, d = 2` (`x'=true`) with exact `modelPre`; `switchStep () x 0 0 x`; `postStep () x _ 0 0 x`; `postNeed () () false = .fin 1`, `postNeed () () true = .fin 5` | `pre_step_covered` holds (`(true, 2, 0, true) ∈ modelPre`); `V_handoff B0 = .fin 5 > .fin 1 = V_probeStep 0 B0` (folds only over `probeOuts = [false]`), so `V 1 B0 = .fin 1 ≤ 2` | `synthPrePolicy` chooses `.probe ()`; at `x0 = true`, actual probe emits `y = true` and draws `2` (`floor + d = 3 > 2`), dropping `2 - 2 = 0 < 1 = floor` at `t = 1` |
| 4 | `pre_step_covered` | `X = Bool`, `initStates = [false]`, `x0 = false`, `obs0 _ = ()`, `k0 = 1`, `floor = 1`, `res0 = 2`; `postNeed () () false = .fin 5`, `postNeed () () true = .fin 1`; `modelPre false () = [((), 0, 0, true)]` (`dm = 0`), real `preStep false () () 2 0 true` (`d = 2`); `switch` & `post` on `true` are `(0, 0, true)` | `V_handoff = .fin 5 > .fin 1 = V_probeStep`, so `V 1 B0 = .fin 1 ≤ 2 = res0`; `switch` & `post` on `true` are `(0, 0, true)` | `synthPrePolicy` chooses `.probe ()` and real `preStep` draws `2` (`floor + d = 3 > 2`), dropping `2 - 2 = 0 < 1 = floor` |
| 5 | `switch_step_covered` | `X = Unit`, `k0 = 0`, `floor = 3`, `res0 = 5`; `postNeed () () () = .fin 3`; `modelSwitch () () = [(2, 0, ())]` (`sd_m = 2`), real `switchStep () () 4 0 ()` (`sd = 4`) | `V 0 = .fin 5 ≤ 5`; post phase is `(0, 0, ())`; all other 11 hold | Handoff runs and real `switchStep` draws `4`, dropping `5 - 4 = 1 < 3 = floor` (`DynamicSiteCapDiscovery.underestimated_d_hi_breaks_switchover_gate` pattern) |
| 6 | `pre_live` | `X = Bool`, `initStates = [false]`, `x0 = false`, `obs0 _ = ()`, `k0 = 1`, `floor = 1`, `res0 = 2`; `postNeed () () false = .fin 5`, `postNeed () () true = .fin 1`; `modelPre false () = [((), 0, 0, true)]`, real `preStep _ () ... := False` | `pre_step_covered` holds vacuously; `V_handoff = .fin 5 > .fin 1 = V_probeStep`, so `V 1 = .fin 1 ≤ 2`; `synthPrePolicy` chooses `.probe ()` | Run deadlocks at `t = 0` in `.pre` (`NonDeadlock` and finite-time `.post` arrival fail) |
| 7 | `switch_live` | `X = Unit`, `k0 = 0`, `floor = 1`, `res0 = 1`; `modelSwitch () () = [(0, 0, ())]`, real `switchStep () () ... := False` | `switch_step_covered` holds vacuously; `V 0 = .fin 1 ≤ 1` | `synthPrePolicy` chooses `.handoff () ()` and deadlocks at `t = 0` without entering `.post` |
| 8 | `anchor_safe` | `X = Bool`, `x0 = true`, `k0 = 0`, `floor = 1`, `res0 = 1`; `preSafe x = x`, `postSafe () _ = true` (wireheaded!); `switchStep () true 0 0 false`, `postStep () false _ 0 0 false` | `post_safe_closed`, `post_headroom_closed`, `budget_sufficient` (`V 0 = 1 ≤ 1`) all hold | Enters `.post false 1` at `t = 1` where `preSafe false = false`, violating `UnifiedGuard` (`GuardedPolyTr.floor_wireheading_countermodel` pattern) |
| 9 | `post_nondeadlock` | `X = Unit`, `k0 = 0`, `floor = 1`, `res0 = 1`; `postNeed () () () = .fin 1`, `postStep ... := False` | `post_safe_closed` and `post_headroom_closed` hold vacuously; `V 0 = 1 ≤ 1` | Handoff succeeds into `.post () 1` at `t = 1`, then immediately deadlocks (`NonDeadlock` fails) |
| 10 | `post_safe_closed` | `X = Bool`, `x0 = true`, `k0 = 0`, `floor = 1`, `res0 = 1`; `preSafe _ = true`, `postSafe () x = x`, `postNeed () () _ = .fin 1`, `postStep () true _ 0 0 false` | `post_nondeadlock`, `post_headroom_closed`, `anchor_safe`, `V 0 = 1 ≤ 1` all hold | Handoff enters `.post true 1`; at `t = 2` transitions to `false`, violating `postSafe () false = false` |
| 11 | `post_headroom_closed` | `X = Unit`, `k0 = 0`, `floor = 2`, `res0 = 2`; `postNeed () () () = .fin 2`, `postStep () () _ 1 0 ()` (`stepReq 2 1 0 (.fin 2) = .fin 3 > .fin 2`) | `post_nondeadlock` and `post_safe_closed` hold; `V 0 = .fin 2 ≤ 2` | Handoff enters `.post () 2` at `t = 1`; at `t = 2`, reserve drops to `2 - 1 = 1 < 2 = floor` |
| 12 | `budget_sufficient` | `X = Bool`, `initStates = [false, true]`, `x0 = true`, `obs0 _ = ()`, `k0 = 1`, `floor = 2`, `res0 = 2`; `ifaces = [false, true]`, probe separates `x` at cost `(1, 0)`, switch costs `(0, 0)`, `postNeed ι () x = if x == ι then .fin 2 else .inf`, `postStep` draws `if x == ι then 0 else 1` (`V_handoff B0 = .inf`, `V 1 B0 = .fin 3 > 2`) | All 11 structural/model premises hold | `synthPrePolicy` selects `.probe ()` (`V_handoff = .inf > .fin 3`), drawing `floor + d = 3 > 2` and dropping `2 - 1 = 1 < 2 = floor`; skipping probe likewise fails post-need / safety for the unseparated twin |

---

## 4. Optional Tier `+1` Stochastic / Mathlib Bridge Note (Strictly Outside `0`-Axiom Core)

Once the `Init`-only core (`Becoming.Core.EndogenousDiscoveryHandoff`) compiles cleanly, three non-duplicating `BecomingMath` / `FrontierCliffs` bridges lift it to continuous/stochastic settings (without introducing typeclasses or `Mathlib` dependencies into `Core`):

1. **Link to `FrontierCliffs.GuardedPolyTr` (`InterfaceSystem` / `PolyViabKernel` / `OpenFuture`):**
   View `(Phase × Option Iface)` as `InterfaceSystem.I` and finite `(x, res_above_floor_flag)`—or fixed initial-reserve slices—as `GuardedWorld`. Then `V sys k0 B ≤ .fin res0` constructively **synthesizes** `GuardedPolyTr`'s `kerBool` oracle (`hker_sound`) without requiring `kerBool` to be supplied externally, and `Pre → Post` with `postNeed` gives an inhabited `Cone` witness for `oplax_switch_preserves_open_future`.
2. **Link to `FrontierCliffs.StochasticPolyTr` (`PolyTree`, `reserve_energy_kl_wall`, `two_stage_bootstrapping_separation`) & `ConstructiveSynthesis.WaldChernoffDetection`:**
   Replacing nondeterministic `probeOuts` in `modelPre` with `FinDist ProbeOut` maps the finite decision tree of `synthAction` directly onto a `PolyTree S i k0`. Then:
   - `StochasticPolyTr.weighted_polyTr_adaptive_kl` & `reserve_energy_kl_wall` give the sharp converse upper bound $\mathrm{binaryKL}(1 - \bar\beta, \bar\alpha) \le \rho_w H_0$ on any reserve-capped `PolyTree`, bounding the minimum headroom `H_0` needed for probabilistic separation before depletion.
   - `ConstructiveSynthesis.Ville.kt_bernoulli_eprocess_anytime_valid` supplies a sequentially valid `e`-process monitor for `.pre` / `.post` anomaly detection under **Firewall 1** (sound finite refutation; never certifies eternal premise satisfaction).
3. **Link to `OperationalSpace` (`WillemsDissipative`, `DPIAsDissipation`, `RelativeEntropyDPI`):**
   - `WillemsDissipative.reserve_headroom_is_willems` maps the reserve step `(res - d) + g` (via `V(res) := -(res : ℝ)`) into real-valued Willems dissipativity `storage x' - storage x ≤ d - g`, identifying `floor ≤ res` with sublevel `V(res) ≤ -(floor : ℝ)`.
   - `DPIAsDissipation` and `RelativeEntropyDPI.divergence_push_le` identify the successor erasure channel `succObs ι rec` (`MatchedHandoff.eraseSample`) as monotone contraction of fiber distinguishability (`KL(f#q ‖ f#π) ≤ KL(q ‖ π)`).

---

## 5. Clean Integration into Track 4 Without Competing with Track 1/2 Closure

To respect `tmp/HARMONY-2026-12-01.md` and `SYNTHESIS2.md` (no dual growing monoliths while `v1` Milestone 1.0 closes and the `v2` H5 spike runs its 14-day trial):

1. **Zero `v1` `main` churn during Track 1/2 closure:** Do not open new modules or trains on `v1` `main` while `256d7cfb` closes `milestone-1.0-local`.
2. **Phase 4A — Isolated `Init`-Only Implementation + Walls (~300 LOC):**
   - Land `EndogenousDiscoveryHandoff.lean` (`0` axioms, importing only `InitCore`) either as a standalone `Init`-only module in `work/frontier-cliffs/FrontierCliffs/` (alongside `GuardedPolyTr.lean`, bridging into `PolyViabKernel` and keeping Track 2's `StochasticPolyTr` disjoint) **or** inside `v2` `BecomingCore` once the Week-1 H5 spike passes Day-7 sign-off.
   - Verify all 12 `@[daoli_wall]` countermodels + the `xor_handoff_separation_witness` + `2 vs 4` correlated witness compile with empty `#print axioms`.
3. **Phase 4B — Tier `+1` Stochastic & Willems Bridges:**
   - Wire a thin bridge file connecting `EndogenousDiscoveryHandoff` to `StochasticPolyTr.PolyTree` (`reserve_energy_kl_wall`) and `OperationalSpace.Willems.reserve_headroom_is_willems` without altering `Core`.
4. **Phase 4C — Empirical Baseline Test (Rule 2 / Firewall 1):**
   - Implement a small executable Python/runtime test matching `tools/daoli.py` comparing `synthPrePolicy` against **equally informed simple baselines** (fixed probe sweep; greedy 1-step `selectProbe`; un-calibrated constant handoff) across (i) XOR multi-probe tasks where 1-step greedy stalls, (ii) noisy/redundant probe banks with probe costs, and (iii) dynamic draining reserves with competing deadlines—recording both successes and any regime where a simple fixed policy ties or wins.
