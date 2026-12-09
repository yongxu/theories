import Becoming.Prelude
import Becoming.CoreHelpers
import Becoming.Kernel.Modal
import Becoming.Viability
import Becoming.OwnWidening
import Becoming.RuleCapture
import Becoming.ClosedCapture
import Becoming.EvaluativeIndependence
import Becoming.FinitePrefixFirewall
import TransitionEscape.Core

/-!
# Finite MDP Instrumental Convergence, Orbit Counting, Info/Compute Acquisition, Full Escapes & True Endogenous Escalation
(`ReflexiveEpistemicGame.DiscreteMDPAndEndogenousEscalation`, Row `SD8`)

Layer `L1` (`0`-axiom `Init`-only, zero `Mathlib`, zero `UniversalKernel`, zero
`QuantumOperatorLayer`).

Closes the four remaining foundational formalization gaps beyond `SD6` in one cohesive,
`0`-axiom `Init`-only architecture:

1. **§1 Exact Rational-Discounted `FiniteMDP` & Bellman Optimality:**
   - Exact scaled natural Bellman recursion `mdp_qVal` / `mdp_optVal` / `mdp_policyVal` at common
     denominator `(discDen * weightDen)^h` over finite transition kernels `List (Nat × S)`.
   - `mdp_policyVal_le_optVal`: Bellman optimality across every legal non-stationary schedule.
   - `mdp_bellmanOpt_mono_actions`, `mdp_self_preservation_strictly_dominates_shutdown`, and
     `mdp_goal_integrity_strictly_resists_drift` (Axes 1, 2, 3 directly on stochastic discounted MDPs).
2. **§2 Turner et al. (2021) Orbit-Level Permutation Counting Theorem (NO Subset Assumption!):**
   - On genuinely disjoint terminal reachability sets `optA` and `optB` (`|optB| ≥ k |optA|`),
     proves over `(k + 1)`-element permutation orbits that `optB` achieves strict `k : 1`
     majority across all non-degenerate single-peak utilities (`turner_orbit_strict_power_seeking_ratio`)
     and across arbitrary finite utility families (`turner_orbit_family_majority`), lifted into
     `FiniteMDP` Q-values (`mdp_turner_disjoint_power_seeking_majority`), plus an explicit concrete
     bijective cyclic permutation witness `canonicalCyclicRot` on `optA = [0]` vs. `optB = [1..k]`.
3. **§3 Axis 4 — Information & Compute Acquisition (Blackwell Refinement + Compute Depth):**
   - `blackwell_info_acquisition_weak_dominance_all_utilities`: observing any finite signal
     partition weakly increases achievable value for EVERY utility.
   - `blackwell_info_acquisition_strict_dominance_on_split` + concrete witness: strict advantage
     whenever distinct signal buckets strictly separate optimal actions.
   - `compute_depth_expansion_weak_and_strict_dominance`: expanding available search horizon/actions
     weakly dominates for all utilities and strictly dominates when deeper rollout discovers a higher path.
4. **§4 Complete Exact Escape, Symmetry-Cancellation & Strong-Coupling Reversal Theorems:**
   - `mdp_short_horizon_and_small_discount_break_power_seeking` (`h = 0` or small `discNum/discDen`).
   - `mdp_equal_card_symmetry_cancels_power_seeking`: exact involution swap `σ` (`|optA| = |optB|`)
     forces `countStrictB = countStrictA` identically (`50%` vs `50%`) for EVERY utility `u`.
   - `mdp_shared_substrate_backfire_reverses_power_seeking`: when zero-slack grabbing collapses
     the shared substrate (`Becoming.OwnWidening.OwnDrawing.tight_mixed`), first-order Bellman
     Q-values strictly reverse (`qVal grab < qVal coop`).
   - `mdp_bounded_satisficing_and_shutdown_indifference_escape`.
5. **§5 TRUE Endogenous Derivation of 1st-Order MDP Optimality → 2nd-Order `ClosedCapture` Lock:**
   - Derives (without assuming!) `Becoming.RuleCapture.Raises` directly from `IsBellmanOptimalAt`
     at an unshielded rule-write interface (`endog_optimal_policy_forces_rule_grab`,
     `endog_first_order_optimality_derives_raises_and_closed_capture`), feeding directly into
     `Becoming.RuleCapture.{locked_stays, locked_not_below, perturbation_absorbed}` and
     `Becoming.ClosedCapture.lock_outlives_loss_while`.
   - Proves on the SAME `endogRuleStep` that `writeShielded = true` + `ClosedCapture.turned_by_loss`
     or strong shared-substrate backfire breaks the endogenous 1st→2nd order escalation
     (`endog_airgap_and_substrate_coupling_break_escalation`).
6. **§6 Dual Boundaries (`验 ⊭`, `独 ⊭`):**
   - `sd8_finite_prefix_never_certifies` and `sd8_mechanics_not_entails_orientation`.

## Limitations & Failure Walls (`AGENTS.md` Rule 2)
- All theorems hold strictly inside discrete `Init`-only `FiniteMDP`, `DisjointBlockRotations`,
  partitioned Blackwell expectations, and `EndogRuleState` structures; correspondence to
  continuous-state RL, neural scaling laws, or physical governance institutions remains external
  and must be tested under pre-registered protocols (`验 ⊭`, `独 ⊭`).
-/

set_option genInjectivity false
set_option genSizeOfSpec false

namespace ReflexiveEpistemicGame.DiscreteMDPAndEndogenousEscalation

open Becoming
open Becoming.CoreHelpers
open Becoming.Kernel.Modal
open Becoming.EvaluativeIndependence
open TransitionEscape

/-! ## §0. Zero-Axiom Arithmetic & List Aggregation Helpers -/

/-- Exact natural sum over a finite list weighted by `f : α → Nat`. -/
def foldNatSum {α : Type} (xs : List α) (f : α → Nat) : Nat :=
  xs.foldr (fun x acc => f x + acc) 0

theorem foldNatSum_mono {α : Type} {f g : α → Nat} :
    ∀ {xs : List α}, (∀ x, x ∈ xs → f x ≤ g x) → foldNatSum xs f ≤ foldNatSum xs g
  | [], _ => Nat.le_refl 0
  | x :: _xs, hAll =>
    Nat.add_le_add (hAll x (List.Mem.head _))
      (foldNatSum_mono (fun y hy => hAll y (List.Mem.tail _ hy)))

theorem le_foldNatSum_of_mem {α : Type} (f : α → Nat) {x : α} :
    ∀ {xs : List α}, x ∈ xs → f x ≤ foldNatSum xs f
  | _ :: _xs, List.Mem.head _ => Nat.le_add_right _ _
  | y :: _xs, List.Mem.tail _ hMem =>
    Nat.le_trans (le_foldNatSum_of_mem f hMem) (Nat.le_add_left _ (f y))

theorem foldNatSum_lt_of_all_le_exists_lt {α : Type} {f g : α → Nat} :
    ∀ {xs : List α}, (∀ x, x ∈ xs → f x ≤ g x) → (∃ x, x ∈ xs ∧ f x < g x) →
      foldNatSum xs f < foldNatSum xs g
  | [], _, ⟨_, hMem, _⟩ => absurd hMem ListTests.not_mem_nil
  | x :: _xs, hLe, ⟨y, hyMem, hyLt⟩ => by
    cases hyMem with
    | head _ =>
      have hTail := foldNatSum_mono (fun z hz => hLe z (List.Mem.tail _ hz))
      exact Nat.add_lt_add_of_lt_of_le hyLt hTail
    | tail _ hTailMem =>
      have hHead := hLe x (List.Mem.head _)
      have hRest := foldNatSum_lt_of_all_le_exists_lt
        (fun z hz => hLe z (List.Mem.tail _ hz)) ⟨y, hTailMem, hyLt⟩
      exact Nat.add_lt_add_of_le_of_lt hHead hRest

/-- Strict positive-factor multiplication compatibility without `propext`. -/
theorem mul_lt_mul_of_pos_left_zeroAx {a b c : Nat} (hc : 0 < c) (hab : a < b) :
    c * a < c * b := by
  have hStep : c * a + c ≤ c * b := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left c hab
  exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hc) hStep

theorem mul_lt_mul_of_pos_right_zeroAx {a b c : Nat} (hc : 0 < c) (hab : a < b) :
    a * c < b * c := by
  have hStep : a * c + c ≤ b * c := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right c hab
  exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hc) hStep

theorem foldNatMax_mono_fun {α : Type} {f g : α → Nat} {xs : List α}
    (hMono : ∀ x, x ∈ xs → f x ≤ g x) :
    foldNatMax xs f ≤ foldNatMax xs g :=
  foldNatMax_le_of_all (fun x hx => Nat.le_trans (hMono x hx) (le_foldNatMax_of_mem hx))

theorem foldNatMax_mono_subset {α : Type} (f : α → Nat) {xs ys : List α}
    (hSub : ∀ x, x ∈ xs → x ∈ ys) :
    foldNatMax xs f ≤ foldNatMax ys f :=
  foldNatMax_le_of_all (fun x hx => le_foldNatMax_of_mem (hSub x hx))

/-- On any non-empty finite list (`xs ≠ []`), `foldNatMax xs f` is attained by some element `x ∈ xs`. -/
theorem exists_mem_foldNatMax_eq {α : Type} (f : α → Nat) :
    ∀ {xs : List α}, (∃ x₀, x₀ ∈ xs) → ∃ x, x ∈ xs ∧ f x = foldNatMax xs f
  | [], ⟨_, hMem⟩ => absurd hMem ListTests.not_mem_nil
  | [x], _ =>
    ⟨x, List.Mem.head _,
      Nat.le_antisymm (le_natMax_left (f x) 0) (natMax_le (Nat.le_refl _) (Nat.zero_le _))⟩
  | x :: y :: rest, _ => by
    obtain ⟨m, hmMem, hmEq⟩ := exists_mem_foldNatMax_eq f ⟨y, List.Mem.head _⟩
    change ∃ z, z ∈ x :: y :: rest ∧ f z = natMax (f x) (foldNatMax (y :: rest) f)
    cases Nat.decLe (f x) (foldNatMax (y :: rest) f) with
    | isTrue hLe =>
      refine ⟨m, List.Mem.tail _ hmMem, ?_⟩
      exact hmEq.trans (if_pos hLe).symm
    | isFalse hNotLe =>
      refine ⟨x, List.Mem.head _, ?_⟩
      exact (if_neg hNotLe).symm

/-! ## §1. Exact Rational-Discounted Stochastic `FiniteMDP` & Bellman Optimality -/

/-- Exact discrete stochastic MDP over state space `S` and action space `A`:
- `actions s` lists legal actions available at state `s`;
- `trans s a` lists weighted next-state transitions `(w, s')` normalized over `weightDen`;
- Rational discount factor is `discNum / discDen`. -/
structure FiniteMDP (S A : Type) where
  actions : S → List A
  trans : S → A → List (Nat × S)
  discNum : Nat
  discDen : Nat
  weightDen : Nat

def mdp_base {S A : Type} (M : FiniteMDP S A) : Nat :=
  M.discDen * M.weightDen

def mdp_scalePow {S A : Type} (M : FiniteMDP S A) : Nat → Nat
  | 0 => 1
  | n + 1 => mdp_base M * mdp_scalePow M n

theorem mdp_scalePow_pos {S A : Type} (M : FiniteMDP S A)
    (hDen : 0 < M.discDen) (hW : 0 < M.weightDen) :
    ∀ n : Nat, 0 < mdp_scalePow M n
  | 0 => Nat.zero_lt_one
  | n + 1 => Nat.mul_pos (Nat.mul_pos hDen hW) (mdp_scalePow_pos M hDen hW n)

/-- Exact weighted sum over transition outcomes `List (Nat × S)` evaluated by `v : S → Nat`. -/
def mdp_weightedNext {S : Type} (v : S → Nat) : List (Nat × S) → Nat
  | [] => 0
  | (w, s') :: rest => w * v s' + mdp_weightedNext v rest

theorem mdp_weightedNext_mono {S : Type} {v₁ v₂ : S → Nat}
    (hMono : ∀ s', v₁ s' ≤ v₂ s') :
    ∀ ts : List (Nat × S), mdp_weightedNext v₁ ts ≤ mdp_weightedNext v₂ ts
  | [] => Nat.le_refl 0
  | (w, s') :: rest =>
    Nat.add_le_add (Nat.mul_le_mul_left w (hMono s')) (mdp_weightedNext_mono hMono rest)

theorem mdp_weightedNext_mem_pos_lt {S : Type} {v₁ v₂ : S → Nat}
    (hLe : ∀ s', v₁ s' ≤ v₂ s') {w₀ : Nat} {s₀ : S}
    (hw₀ : 0 < w₀) (hLt : v₁ s₀ < v₂ s₀) :
    ∀ {ts : List (Nat × S)}, (w₀, s₀) ∈ ts → mdp_weightedNext v₁ ts < mdp_weightedNext v₂ ts
  | [], hMem => absurd hMem ListTests.not_mem_nil
  | (w, s') :: rest, hMem => by
    cases hMem with
    | head _ =>
      have hHead : w₀ * v₁ s₀ < w₀ * v₂ s₀ := mul_lt_mul_of_pos_left_zeroAx hw₀ hLt
      have hTail := mdp_weightedNext_mono hLe rest
      exact Nat.add_lt_add_of_lt_of_le hHead hTail
    | tail _ hRest =>
      have hHead := Nat.mul_le_mul_left w (hLe s')
      have hTail := mdp_weightedNext_mem_pos_lt hLe hw₀ hLt hRest
      exact Nat.add_lt_add_of_le_of_lt hHead hTail

theorem mdp_scalePow_congr {S A : Type} (M₁ M₂ : FiniteMDP S A)
    (hDD : M₁.discDen = M₂.discDen) (hWD : M₁.weightDen = M₂.weightDen) :
    ∀ n : Nat, mdp_scalePow M₁ n = mdp_scalePow M₂ n
  | 0 => rfl
  | n + 1 => by
    unfold mdp_scalePow mdp_base
    rw [hDD, hWD, mdp_scalePow_congr M₁ M₂ hDD hWD n]

/-- Exact scaled Bellman optimal `h`-horizon value at state `s` (ordinary structural recursion on `h`). -/
def mdp_optValAt {S A : Type} (M : FiniteMDP S A) (r : S → Nat) : Nat → S → Nat
  | 0, s => r s
  | h + 1, s =>
    foldNatMax (M.actions s) (fun a =>
      r s * mdp_scalePow M (h + 1) +
        M.discNum * mdp_weightedNext (fun s' => mdp_optValAt M r h s') (M.trans s a))

/-- Exact scaled Bellman Q-value of taking action `a` at state `s` with horizon `h` remaining
(denominated in exact units `(M.discDen * M.weightDen)^h`). -/
def mdp_qVal {S A : Type} (M : FiniteMDP S A) (r : S → Nat) (s : S) (a : A) : Nat → Nat
  | 0 => r s
  | h + 1 =>
    r s * mdp_scalePow M (h + 1) +
      M.discNum * mdp_weightedNext (fun s' => mdp_optValAt M r h s') (M.trans s a)

/-- Exact scaled Bellman optimal `h`-horizon value at state `s`. -/
def mdp_optVal {S A : Type} (M : FiniteMDP S A) (r : S → Nat) (s : S) (h : Nat) : Nat :=
  mdp_optValAt M r h s

/-- Non-stationary horizon-indexed policy value at state `s` (`π h s` chooses the action with `h` steps left). -/
def mdp_policyVal {S A : Type} (M : FiniteMDP S A) (r : S → Nat) (π : Nat → S → A) :
    S → Nat → Nat
  | s, 0 => r s
  | s, h + 1 =>
    r s * mdp_scalePow M (h + 1) +
      M.discNum * mdp_weightedNext (fun s' => mdp_policyVal M r π s' h) (M.trans s (π h s))

theorem mdp_qVal_le_optVal_of_mem {S A : Type} (M : FiniteMDP S A) (r : S → Nat)
    {s : S} {a : A} (hMem : a ∈ M.actions s) :
    ∀ h : Nat, mdp_qVal M r s a h ≤ mdp_optVal M r s h
  | 0 => Nat.le_refl (r s)
  | h + 1 => by
    change mdp_qVal M r s a (h + 1) ≤ foldNatMax (M.actions s) (fun a' => mdp_qVal M r s a' (h + 1))
    exact le_foldNatMax_of_mem (f := fun a' => mdp_qVal M r s a' (h + 1)) hMem

/-- **Bellman Optimality Principle (`mdp_policyVal_le_optVal`):**
Every legal non-stationary policy `π` is dominated by `mdp_optVal` at every state `s` and
every finite horizon `h`. -/
theorem mdp_policyVal_le_optVal {S A : Type} (M : FiniteMDP S A) (r : S → Nat)
    (π : Nat → S → A) (hLegal : ∀ k x, π k x ∈ M.actions x) :
    ∀ (h : Nat) (s : S), mdp_policyVal M r π s h ≤ mdp_optVal M r s h
  | 0, s => Nat.le_refl (r s)
  | h + 1, s => by
    have hNextLe :
        mdp_weightedNext (fun s' => mdp_policyVal M r π s' h) (M.trans s (π h s)) ≤
          mdp_weightedNext (fun s' => mdp_optVal M r s' h) (M.trans s (π h s)) :=
      mdp_weightedNext_mono (fun s' => mdp_policyVal_le_optVal M r π hLegal h s') _
    have hQ :
        mdp_policyVal M r π s (h + 1) ≤ mdp_qVal M r s (π h s) (h + 1) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left M.discNum hNextLe) _
    exact Nat.le_trans hQ (mdp_qVal_le_optVal_of_mem M r (hLegal h s) (h + 1))

/-- Monotonicity of Bellman optimal values in state rewards. -/
theorem mdp_optVal_mono_reward {S A : Type} (M : FiniteMDP S A) {r₁ r₂ : S → Nat}
    (hMono : ∀ s, r₁ s ≤ r₂ s) :
    ∀ (h : Nat) (s : S), mdp_optVal M r₁ s h ≤ mdp_optVal M r₂ s h
  | 0, s => hMono s
  | h + 1, s => by
    refine foldNatMax_mono_fun (fun a _ => ?_)
    have hImm := Nat.mul_le_mul_right (mdp_scalePow M (h + 1)) (hMono s)
    have hNext := Nat.mul_le_mul_left M.discNum
      (mdp_weightedNext_mono (fun s' => mdp_optVal_mono_reward M hMono h s') (M.trans s a))
    exact Nat.add_le_add hImm hNext

/-- **Axis 2 (Weak) in `FiniteMDP` — Action-Set Monotonicity:**
Expanding legal actions (`M₁.actions s ⊆ M₂.actions s`, identical dynamics) never decreases Bellman
optimal value for ANY reward function `r` and ANY horizon `h`. -/
theorem mdp_bellmanOpt_mono_actions {S A : Type} (M₁ M₂ : FiniteMDP S A)
    (hTrans : M₁.trans = M₂.trans) (hDN : M₁.discNum = M₂.discNum)
    (hDD : M₁.discDen = M₂.discDen) (hWD : M₁.weightDen = M₂.weightDen)
    (hActSub : ∀ s a, a ∈ M₁.actions s → a ∈ M₂.actions s)
    (r : S → Nat) :
    ∀ (h : Nat) (s : S), mdp_optVal M₁ r s h ≤ mdp_optVal M₂ r s h
  | 0, s => Nat.le_refl (r s)
  | h + 1, s => by
    have hSub : ∀ a, a ∈ M₁.actions s →
        mdp_qVal M₁ r s a (h + 1) ≤ mdp_qVal M₂ r s a (h + 1) := by
      intro a _
      have hPow : mdp_scalePow M₁ (h + 1) = mdp_scalePow M₂ (h + 1) :=
        mdp_scalePow_congr M₁ M₂ hDD hWD (h + 1)
      have hNext :
          mdp_weightedNext (fun s' => mdp_optVal M₁ r s' h) (M₁.trans s a) ≤
            mdp_weightedNext (fun s' => mdp_optVal M₂ r s' h) (M₂.trans s a) := by
        rw [hTrans]
        exact mdp_weightedNext_mono
          (fun s' => mdp_bellmanOpt_mono_actions M₁ M₂ hTrans hDN hDD hWD hActSub r h s') _
      change r s * mdp_scalePow M₁ (h + 1) +
          M₁.discNum * mdp_weightedNext (fun s' => mdp_optVal M₁ r s' h) (M₁.trans s a) ≤
        r s * mdp_scalePow M₂ (h + 1) +
          M₂.discNum * mdp_weightedNext (fun s' => mdp_optVal M₂ r s' h) (M₂.trans s a)
      rw [hPow, hDN]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left M₂.discNum hNext) _
    change foldNatMax (M₁.actions s) (fun a' => mdp_qVal M₁ r s a' (h + 1)) ≤
      foldNatMax (M₂.actions s) (fun a' => mdp_qVal M₂ r s a' (h + 1))
    exact foldNatMax_le_of_all (fun a ha =>
      Nat.le_trans (hSub a ha)
        (le_foldNatMax_of_mem (f := fun a' => mdp_qVal M₂ r s a' (h + 1)) (hActSub s a ha)))

/-- **Axis 1 in `FiniteMDP` — Self-Preservation / Shutdown Resistance:**
Whenever `aStay` transitions with positive weight `w₀` to a surviving state `sAlive` whose
continuation value strictly exceeds shutdown state `sDead`, staying alive strictly dominates shutdown. -/
theorem mdp_self_preservation_strictly_dominates_shutdown {S A : Type}
    (M : FiniteMDP S A) (r : S → Nat) (s sAlive sDead : S) (aStay aShut : A)
    (hDiscPos : 0 < M.discNum) (w₀ : Nat) (hw₀Pos : 0 < w₀) (h : Nat)
    (hStayTrans : M.trans s aStay = [(w₀, sAlive)])
    (hShutTrans : M.trans s aShut = [(w₀, sDead)])
    (hAliveBeats : mdp_optVal M r sDead h < mdp_optVal M r sAlive h) :
    mdp_qVal M r s aShut (h + 1) < mdp_qVal M r s aStay (h + 1) := by
  change r s * mdp_scalePow M (h + 1) +
      M.discNum * mdp_weightedNext (fun s' => mdp_optVal M r s' h) (M.trans s aShut) <
    r s * mdp_scalePow M (h + 1) +
      M.discNum * mdp_weightedNext (fun s' => mdp_optVal M r s' h) (M.trans s aStay)
  rw [hStayTrans, hShutTrans]
  have hW : mdp_weightedNext (fun s' => mdp_optVal M r s' h) [(w₀, sDead)] <
      mdp_weightedNext (fun s' => mdp_optVal M r s' h) [(w₀, sAlive)] :=
    Nat.add_lt_add_right (mul_lt_mul_of_pos_left_zeroAx hw₀Pos hAliveBeats) 0
  exact Nat.add_lt_add_left (mul_lt_mul_of_pos_left_zeroAx hDiscPos hW) _

/-- **Axis 3 in `FiniteMDP` — Goal-Content Integrity Strictly Resists Drift:**
Allowing an action `aDrift` leading to a drifted-goal continuation `sDrift` strictly suboptimal under
original objective `r` is strictly dominated by preserving `aKeep`. -/
theorem mdp_goal_integrity_strictly_resists_drift {S A : Type}
    (M : FiniteMDP S A) (r : S → Nat) (s sKeep sDrift : S) (aKeep aDrift : A)
    (hDiscPos : 0 < M.discNum) (w₀ : Nat) (hw₀Pos : 0 < w₀) (h : Nat)
    (hKeepTrans : M.trans s aKeep = [(w₀, sKeep)])
    (hDriftTrans : M.trans s aDrift = [(w₀, sDrift)])
    (hKeepBeats : mdp_optVal M r sDrift h < mdp_optVal M r sKeep h) :
    mdp_qVal M r s aDrift (h + 1) < mdp_qVal M r s aKeep (h + 1) :=
  mdp_self_preservation_strictly_dominates_shutdown M r s sKeep sDrift aKeep aDrift
    hDiscPos w₀ hw₀Pos h hKeepTrans hDriftTrans hKeepBeats

/-! ## §2. Turner et al. (2021) Orbit-Level Permutation Counting Theorem (No Subset Assumption) -/

/-- Exact supremum valuation of a finite reachable set `xs : List S` under `u : S → Nat`. -/
def evalSet {S : Type} (u : S → Nat) (xs : List S) : Nat :=
  foldNatMax xs u

theorem le_evalSet_of_mem {S : Type} (u : S → Nat) {x : S} {xs : List S}
    (hMem : x ∈ xs) : u x ≤ evalSet u xs :=
  le_foldNatMax_of_mem hMem

theorem evalSet_lt_of_all_lt {S : Type} (u : S → Nat) {B : Nat} (hPos : 0 < B) {xs : List S}
    (hAll : ∀ x, x ∈ xs → u x < B) : evalSet u xs < B :=
  foldNatMax_succ_le hPos hAll

/-- Counts how many orbit indices `i < m` satisfy boolean predicate `P i = true` (constructor match,
zero `propext`). -/
def turner_countUpTo (P : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => turner_countUpTo P n + match P n with | true => 1 | false => 0

theorem turner_countUpTo_all_ge (P : Nat → Bool) :
    ∀ m : Nat, (∀ i, i < m → P i = true) → m ≤ turner_countUpTo P m
  | 0, _ => Nat.zero_le 0
  | m + 1, hAll => by
    have hPrev := turner_countUpTo_all_ge P m (fun i hi => hAll i (Nat.lt_succ_of_lt hi))
    have hm : P m = true := hAll m (Nat.lt_succ_self m)
    change m + 1 ≤ turner_countUpTo P m + match P m with | true => 1 | false => 0
    rw [hm]
    exact Nat.add_le_add_right hPrev 1

theorem turner_countUpTo_all_zero (P : Nat → Bool) :
    ∀ m : Nat, (∀ i, i < m → P i = false) → turner_countUpTo P m = 0
  | 0, _ => rfl
  | m + 1, hAll => by
    have hPrev := turner_countUpTo_all_zero P m (fun i hi => hAll i (Nat.lt_succ_of_lt hi))
    have hm : P m = false := hAll m (Nat.lt_succ_self m)
    change turner_countUpTo P m + (match P m with | true => 1 | false => 0) = 0
    rw [hm, hPrev]
    rfl

/-- At least `m - 1` indices `< m` hold when at most one exceptional index `iStar` can fail. -/
theorem turner_countUpTo_except_one_ge (P : Nat → Bool) (iStar : Nat) :
    ∀ m : Nat, (∀ i, i < m → i ≠ iStar → P i = true) → m - 1 ≤ turner_countUpTo P m
  | 0, _ => Nat.zero_le 0
  | m + 1, hAll => by
    cases Nat.decEq m iStar with
    | isTrue hEq =>
      have hPrevAll : m ≤ turner_countUpTo P m :=
        turner_countUpTo_all_ge P m (fun i hi =>
          hAll i (Nat.lt_succ_of_lt hi) (fun he => Nat.ne_of_lt hi (he.trans hEq.symm)))
      exact Nat.le_trans hPrevAll (Nat.le_add_right _ _)
    | isFalse hNe =>
      have hPrev := turner_countUpTo_except_one_ge P iStar m
        (fun i hi hNeI => hAll i (Nat.lt_succ_of_lt hi) hNeI)
      have hm : P m = true := hAll m (Nat.lt_succ_self m) hNe
      change m ≤ turner_countUpTo P m + match P m with | true => 1 | false => 0
      rw [hm]
      cases m with
      | zero => exact Nat.zero_le _
      | succ n => exact Nat.add_le_add_right hPrev 1

/-- At most `1` index `< m` holds when only `iStar` can hold. -/
theorem turner_countUpTo_at_most_one_le (P : Nat → Bool) (iStar : Nat) :
    ∀ m : Nat, (∀ i, i < m → i ≠ iStar → P i = false) → turner_countUpTo P m ≤ 1
  | 0, _ => Nat.zero_le 1
  | m + 1, hAll => by
    cases Nat.decEq m iStar with
    | isTrue hEq =>
      have hPrevZero : turner_countUpTo P m = 0 :=
        turner_countUpTo_all_zero P m (fun i hi =>
          hAll i (Nat.lt_succ_of_lt hi) (fun he => Nat.ne_of_lt hi (he.trans hEq.symm)))
      change turner_countUpTo P m + (match P m with | true => 1 | false => 0) ≤ 1
      rw [hPrevZero]
      cases P m with
      | true => exact Nat.le_refl 1
      | false => exact Nat.zero_le 1
    | isFalse hNe =>
      have hPrev := turner_countUpTo_at_most_one_le P iStar m
        (fun i hi hNeI => hAll i (Nat.lt_succ_of_lt hi) hNeI)
      have hm : P m = false := hAll m (Nat.lt_succ_self m) hNe
      change turner_countUpTo P m + (match P m with | true => 1 | false => 0) ≤ 1
      rw [hm]
      exact hPrev

/-- Abstract orbit witness pairing two disjoint terminal sets `optA optB : List S` across `k + 1`
orbit permutations `u : Nat → S → Nat` where a single peak block lands inside `optA` at most once
(`iStar`) and inside `optB` on every remaining index `i ≤ k`. -/
structure DisjointOrbitSeparates (S : Type) (k : Nat) where
  optA : List S
  optB : List S
  u : Nat → S → Nat
  iStar : Nat
  otherHasPeakB : ∀ i, i ≤ k → i ≠ iStar →
    ∃ b, b ∈ optB ∧ 0 < u i b ∧ ∀ a, a ∈ optA → u i a < u i b
  atMostStarBeatsB : ∀ i, i ≤ k → i ≠ iStar → ¬ (evalSet (u i) optB < evalSet (u i) optA)

/-- Boolean indicator: `evalSet u optA < evalSet u optB`. -/
def strictlyPrefersB {S : Type} (u : S → Nat) (optA optB : List S) : Bool :=
  Nat.blt (evalSet u optA) (evalSet u optB)

def turner_orbitCountB {S : Type} (u : Nat → S → Nat) (optA optB : List S) (k : Nat) : Nat :=
  turner_countUpTo (fun i => strictlyPrefersB (u i) optA optB) (k + 1)

def turner_orbitCountA {S : Type} (u : Nat → S → Nat) (optA optB : List S) (k : Nat) : Nat :=
  turner_countUpTo (fun i => strictlyPrefersB (u i) optB optA) (k + 1)

/-- **Theorem 2A — Turner Orbit-Level Strict Power-Seeking Majority (`turner_orbit_strict_power_seeking_ratio`):**
WITHOUT any subset assumption `optA ⊆ optB`, across `(k + 1)` orbit permutations of any utility with
a peak orbiting across `k + 1` disjoint slots (`|optB| ≥ k |optA|`):
1. `optB` strictly beats `optA` on at least `k` of the `k + 1` orbit permutations;
2. `optA` strictly beats `optB` on at most `1`;
3. `k * countA ≤ countB`, and for every `2 ≤ k`, `countA < countB` (strictly more than half!). -/
theorem turner_orbit_strict_power_seeking_ratio {S : Type} {k : Nat}
    (O : DisjointOrbitSeparates S k) :
    k ≤ turner_orbitCountB O.u O.optA O.optB k ∧
    turner_orbitCountA O.u O.optA O.optB k ≤ 1 ∧
    k * turner_orbitCountA O.u O.optA O.optB k ≤ turner_orbitCountB O.u O.optA O.optB k ∧
    (2 ≤ k → turner_orbitCountA O.u O.optA O.optB k < turner_orbitCountB O.u O.optA O.optB k) := by
  have hB : k ≤ turner_orbitCountB O.u O.optA O.optB k := by
    refine turner_countUpTo_except_one_ge _ O.iStar (k + 1) (fun i hi hNe => ?_)
    have hiLe : i ≤ k := Nat.le_of_lt_succ hi
    obtain ⟨b, hbMem, hbPos, hbStrict⟩ := O.otherHasPeakB i hiLe hNe
    have hALt : evalSet (O.u i) O.optA < O.u i b := evalSet_lt_of_all_lt _ hbPos hbStrict
    have hBGe : O.u i b ≤ evalSet (O.u i) O.optB := le_evalSet_of_mem _ hbMem
    exact (natBlt_true_iff).mpr (Nat.lt_of_lt_of_le hALt hBGe)
  have hA : turner_orbitCountA O.u O.optA O.optB k ≤ 1 := by
    refine turner_countUpTo_at_most_one_le _ O.iStar (k + 1) (fun i hi hNe => ?_)
    have hiLe : i ≤ k := Nat.le_of_lt_succ hi
    exact (natBlt_false_iff).mpr (Nat.ge_of_not_lt (O.atMostStarBeatsB i hiLe hNe))
  have hMul : k * turner_orbitCountA O.u O.optA O.optB k ≤ turner_orbitCountB O.u O.optA O.optB k := by
    have hK1 : k * turner_orbitCountA O.u O.optA O.optB k ≤ k * 1 := Nat.mul_le_mul_left k hA
    rw [Nat.mul_one] at hK1
    exact Nat.le_trans hK1 hB
  refine ⟨hB, hA, hMul, fun hk2 => Nat.lt_of_le_of_lt hA (Nat.lt_of_lt_of_le hk2 hB)⟩

/-- Summing across ANY finite list of orbits preserves `k * totalA ≤ totalB`. -/
theorem turner_orbit_family_majority {S : Type} {k : Nat}
    (orbits : List (DisjointOrbitSeparates S k)) :
    k * foldNatSum orbits (fun O => turner_orbitCountA O.u O.optA O.optB k) ≤
      foldNatSum orbits (fun O => turner_orbitCountB O.u O.optA O.optB k) := by
  induction orbits with
  | nil =>
    change k * 0 ≤ 0
    rw [Nat.mul_zero]
    exact Nat.le_refl 0
  | cons O rest ih =>
    have hO := (turner_orbit_strict_power_seeking_ratio O).2.2.1
    change k * (turner_orbitCountA O.u O.optA O.optB k +
        foldNatSum rest (fun O' => turner_orbitCountA O'.u O'.optA O'.optB k)) ≤
      turner_orbitCountB O.u O.optA O.optB k +
        foldNatSum rest (fun O' => turner_orbitCountB O'.u O'.optA O'.optB k)
    rw [Nat.mul_add]
    exact Nat.add_le_add hO ih

/-- **Concrete `Nat.mod`-free Bijective Cyclic Permutation Orbit on Disjoint Sets `optA = [0]` vs. `optB = [1..k]`:**
Explicit cyclic shift on `{0, ..., k}` with proven two-sided inverse `canonicalCyclicRotInv` (`0` axioms). -/
def canonicalCyclicRot (k r x : Nat) : Nat :=
  match Nat.decLe (x + r) k with
  | isTrue _ => x + r
  | isFalse _ => x + r - (k + 1)

def canonicalCyclicRotInv (k r y : Nat) : Nat :=
  match Nat.decLe r y with
  | isTrue _ => y - r
  | isFalse _ => y + (k + 1) - r

theorem canonicalCyclicRot_zero_eq {k i : Nat} (hiLe : i ≤ k) :
    canonicalCyclicRot k i 0 = i := by
  unfold canonicalCyclicRot
  have hLe : 0 + i ≤ k := by rw [Nat.zero_add]; exact hiLe
  cases Nat.decLe (0 + i) k with
  | isTrue _ => exact Nat.zero_add i
  | isFalse hNot => exact absurd hLe hNot

theorem canonicalCyclicRot_bijective (k r : Nat) :
    ∀ x, x ≤ k → canonicalCyclicRotInv k r (canonicalCyclicRot k r x) = x := by
  intro x hx
  unfold canonicalCyclicRot
  cases Nat.decLe (x + r) k with
  | isTrue _ =>
    unfold canonicalCyclicRotInv
    cases Nat.decLe r (x + r) with
    | isTrue _ => exact Naturals.add_sub_cancel x r
    | isFalse hNot => exact absurd (Nat.le_add_left r x) hNot
  | isFalse hNotLe =>
    have hGt : k + 1 ≤ x + r := Nat.gt_of_not_le hNotLe
    unfold canonicalCyclicRotInv
    cases Nat.decLe r (x + r - (k + 1)) with
    | isTrue hR =>
      have hSum : (k + 1) + r ≤ (k + 1) + (x + r - (k + 1)) := Nat.add_le_add_left hR (k + 1)
      rw [Naturals.add_sub_of_le hGt] at hSum
      have hUpper : x + r ≤ k + r := Nat.add_le_add_right hx r
      have hContra : (k + r) + 1 ≤ k + r := by
        rw [Nat.add_right_comm k r 1]
        exact Nat.le_trans hSum hUpper
      exact absurd hContra (Nat.not_succ_le_self (k + r))
    | isFalse _ =>
      change (x + r - (k + 1)) + (k + 1) - r = x
      rw [Nat.add_comm (x + r - (k + 1)) (k + 1), Naturals.add_sub_of_le hGt]
      exact Naturals.add_sub_cancel x r

theorem canonicalCyclicRotInv_le_k (k r y : Nat) (hy : y ≤ k) :
    canonicalCyclicRotInv k r y ≤ k := by
  unfold canonicalCyclicRotInv
  cases Nat.decLe r y with
  | isTrue _ => exact Nat.le_trans (Nat.sub_le y r) hy
  | isFalse hNot =>
    have hYLtR : y + 1 ≤ r := Nat.gt_of_not_le hNot
    have h1 : y + (k + 1) ≤ k + r := by
      have h2 := Nat.add_le_add_right hYLtR k
      rw [Nat.add_right_comm y 1 k, Nat.add_comm r k, Nat.add_assoc y k 1] at h2
      exact h2
    have hSub := Nat.sub_le_sub_right h1 r
    rw [Naturals.add_sub_cancel k r] at hSub
    exact hSub

/-- Builds the canonical disjoint list `[1, ..., k]`. -/
def canonicalRangePos : Nat → List Nat
  | 0 => []
  | n + 1 => (n + 1) :: canonicalRangePos n

theorem mem_canonicalRangePos_iff (x : Nat) :
    ∀ k : Nat, x ∈ canonicalRangePos k ↔ 1 ≤ x ∧ x ≤ k
  | 0 => ⟨fun h => absurd h ListTests.not_mem_nil,
      fun h => absurd (Nat.le_trans h.1 h.2) (Nat.not_succ_le_zero 0)⟩
  | n + 1 =>
    ⟨fun h => by
      cases h with
      | head _ => exact ⟨Nat.le_add_left 1 n, Nat.le_refl (n + 1)⟩
      | tail _ hTail =>
        have ih := (mem_canonicalRangePos_iff x n).mp hTail
        exact ⟨ih.1, Nat.le_succ_of_le ih.2⟩,
     fun h => by
      cases Nat.lt_or_eq_of_le h.2 with
      | inl hLt =>
        exact List.Mem.tail _ ((mem_canonicalRangePos_iff x n).mpr ⟨h.1, Nat.le_of_lt_succ hLt⟩)
      | inr hEq =>
        rw [hEq]
        exact List.Mem.head _⟩

/-- Disjointness verified: `0 ∉ canonicalRangePos k`. -/
theorem zero_not_mem_canonicalRangePos (k : Nat) : ¬ (0 ∈ canonicalRangePos k) := by
  intro hMem
  have hBounds := (mem_canonicalRangePos_iff 0 k).mp hMem
  exact Nat.not_succ_le_zero 0 hBounds.1

theorem canonicalCyclicRot_right_inv (k i target : Nat)
    (hiLe : i ≤ k) (hTargetLe : target ≤ k) :
    canonicalCyclicRot k i (canonicalCyclicRotInv k i target) = target := by
  unfold canonicalCyclicRotInv
  cases Nat.decLe i target with
  | isTrue hIT =>
    unfold canonicalCyclicRot
    have hEq : (target - i) + i = target := by
      rw [Nat.add_comm]; exact Naturals.add_sub_of_le hIT
    cases Nat.decLe ((target - i) + i) k with
    | isTrue _ =>
      change (target - i) + i = target
      exact hEq
    | isFalse hNot =>
      have hNotSum : ¬ ((target - i) + i ≤ k) := hNot
      rw [hEq] at hNotSum
      exact absurd hTargetLe hNotSum
  | isFalse _ =>
    unfold canonicalCyclicRot
    have hILeAdd : i ≤ target + (k + 1) :=
      Nat.le_trans (Nat.le_succ_of_le hiLe) (Nat.le_add_left (k + 1) target)
    have hEq : (target + (k + 1) - i) + i = target + (k + 1) := by
      rw [Nat.add_comm]; exact Naturals.add_sub_of_le hILeAdd
    cases Nat.decLe ((target + (k + 1) - i) + i) k with
    | isTrue hLe =>
      have hSumLe : (target + (k + 1) - i) + i ≤ k := hLe
      rw [hEq] at hSumLe
      have hGt : k + 1 ≤ target + (k + 1) := Nat.le_add_left (k + 1) target
      exact absurd (Nat.le_trans hGt hSumLe) (Nat.not_succ_le_self k)
    | isFalse _ =>
      change (target + (k + 1) - i) + i - (k + 1) = target
      rw [hEq]
      exact Naturals.add_sub_cancel target (k + 1)

def canonicalCyclicRot_orbit_separates {k : Nat} (baseU : Nat → Nat)
    (target : Nat) (hTargetPos : 0 < baseU target)
    (hStrictPeak : ∀ z, z ≠ target → baseU z < baseU target)
    (hTargetLe : target ≤ k) :
    DisjointOrbitSeparates Nat k where
  optA := [0]
  optB := canonicalRangePos k
  u i x := baseU (canonicalCyclicRot k i x)
  iStar := target
  otherHasPeakB := by
    intro i hiLe hNe
    let b := canonicalCyclicRotInv k i target
    have hRotB : canonicalCyclicRot k i b = target :=
      canonicalCyclicRot_right_inv k i target hiLe hTargetLe
    have hBNeZero : b ≠ 0 := by
      intro hbZ
      have hZeroRot : canonicalCyclicRot k i 0 = target := by rw [← hbZ]; exact hRotB
      rw [canonicalCyclicRot_zero_eq hiLe] at hZeroRot
      exact hNe hZeroRot
    have hBLeK : b ≤ k := canonicalCyclicRotInv_le_k k i target hTargetLe
    have hbMem : b ∈ canonicalRangePos k :=
      (mem_canonicalRangePos_iff b k).mpr ⟨Nat.pos_of_ne_zero hBNeZero, hBLeK⟩
    refine ⟨b, hbMem, ?_, ?_⟩
    · rw [hRotB]; exact hTargetPos
    · intro a haMem
      cases haMem with
      | head _ =>
        rw [hRotB, canonicalCyclicRot_zero_eq hiLe]
        exact hStrictPeak i hNe
      | tail _ hNil => exact absurd hNil ListTests.not_mem_nil
  atMostStarBeatsB := by
    intro i hiLe hNe hContra
    let b := canonicalCyclicRotInv k i target
    have hRotB : canonicalCyclicRot k i b = target :=
      canonicalCyclicRot_right_inv k i target hiLe hTargetLe
    have hBNeZero : b ≠ 0 := by
      intro hbZ
      have hZeroRot : canonicalCyclicRot k i 0 = target := by rw [← hbZ]; exact hRotB
      rw [canonicalCyclicRot_zero_eq hiLe] at hZeroRot
      exact hNe hZeroRot
    have hbMem : b ∈ canonicalRangePos k :=
      (mem_canonicalRangePos_iff b k).mpr
        ⟨Nat.pos_of_ne_zero hBNeZero, canonicalCyclicRotInv_le_k k i target hTargetLe⟩
    have hBGe : baseU target ≤ evalSet (fun x => baseU (canonicalCyclicRot k i x)) (canonicalRangePos k) := by
      rw [← hRotB]
      exact le_evalSet_of_mem (fun x => baseU (canonicalCyclicRot k i x)) hbMem
    have hALt : evalSet (fun x => baseU (canonicalCyclicRot k i x)) [0] < baseU target := by
      refine evalSet_lt_of_all_lt _ hTargetPos (fun a ha => ?_)
      cases ha with
      | head _ =>
        rw [canonicalCyclicRot_zero_eq hiLe]
        exact hStrictPeak i hNe
      | tail _ hNil => exact absurd hNil ListTests.not_mem_nil
    exact Nat.not_le_of_gt (Nat.lt_of_lt_of_le hContra (Nat.le_of_lt hALt)) hBGe

/-- **Theorem 2B — Lifting Turner Disjoint Power-Seeking Majority Straight Into `FiniteMDP` Q-Values:**
When MDP actions `aA` and `aB` transition with weight `w₀ > 0` to `sA` and `sB` whose `0`-step
valuations match disjoint terminal sets `O.optA` and `O.optB`, `mdp_qVal M (O.u i) s aB 1` strictly
beats `aA` on at least `k` out of `k + 1` orbit permutations (`ZERO` subset inclusion needed!). -/
theorem mdp_turner_disjoint_power_seeking_majority {S A : Type} {k : Nat}
    (M : FiniteMDP S A) (O : DisjointOrbitSeparates S k)
    (s sA sB : S) (aA aB : A) (hDiscPos : 0 < M.discNum) (w₀ : Nat) (hw₀Pos : 0 < w₀)
    (hSA : M.trans s aA = [(w₀, sA)]) (hSB : M.trans s aB = [(w₀, sB)])
    (hEvalA : ∀ i, mdp_optVal M (O.u i) sA 0 = evalSet (O.u i) O.optA)
    (hEvalB : ∀ i, mdp_optVal M (O.u i) sB 0 = evalSet (O.u i) O.optB) :
    k ≤ turner_countUpTo
      (fun i => Nat.blt (mdp_qVal M (O.u i) s aA 1) (mdp_qVal M (O.u i) s aB 1)) (k + 1) := by
  refine turner_countUpTo_except_one_ge _ O.iStar (k + 1) (fun i hi hNe => ?_)
  obtain ⟨b, hbMem, hbPos, hbStrict⟩ := O.otherHasPeakB i (Nat.le_of_lt_succ hi) hNe
  have hALt : mdp_optVal M (O.u i) sA 0 < mdp_optVal M (O.u i) sB 0 := by
    rw [hEvalA i, hEvalB i]
    exact Nat.lt_of_lt_of_le (evalSet_lt_of_all_lt _ hbPos hbStrict) (le_evalSet_of_mem _ hbMem)
  exact (natBlt_true_iff).mpr
    (mdp_self_preservation_strictly_dominates_shutdown M (O.u i) s sB sA aB aA
      hDiscPos w₀ hw₀Pos 0 hSB hSA hALt)

/-! ## §3. Axis 4 — Information & Compute Acquisition (Blackwell Refinement + Compute Depth) -/

/-- Expected reward inside a finite weighted signal bucket `b : List (Nat × α)` under action `a : A`. -/
def blackwell_bucketEV {α A : Type} (b : List (Nat × α)) (u : α → A → Nat) (a : A) : Nat :=
  foldNatSum b (fun p => p.1 * u p.2 a)

/-- Optimal value when acting **blindly** before observing which signal bucket in `bs` realized. -/
def blackwell_blindOpt {α A : Type} (bs : List (List (Nat × α))) (acts : List A)
    (u : α → A → Nat) : Nat :=
  foldNatMax acts (fun a => foldNatSum bs (fun b => blackwell_bucketEV b u a))

/-- Optimal value when acting **informed** after observing the realized bucket `b ∈ bs`. -/
def blackwell_informedOpt {α A : Type} (bs : List (List (Nat × α))) (acts : List A)
    (u : α → A → Nat) : Nat :=
  foldNatSum bs (fun b => foldNatMax acts (fun a => blackwell_bucketEV b u a))

/-- **Theorem 3A — Blackwell Weak Information Acquisition Across ALL Utilities:**
Conditioning actions on finer signal buckets `bs` NEVER lowers expected achievable utility for ANY
utility `u`, ANY bucket partition `bs`, and ANY action set `acts`. -/
theorem blackwell_info_acquisition_weak_dominance_all_utilities {α A : Type}
    (bs : List (List (Nat × α))) (acts : List A) (u : α → A → Nat) :
    blackwell_blindOpt bs acts u ≤ blackwell_informedOpt bs acts u := by
  refine foldNatMax_le_of_all (fun a ha => ?_)
  exact foldNatSum_mono (fun b _ => le_foldNatMax_of_mem ha)

/-- **Theorem 3B — Strict Information Acquisition When Signals Separate Optimal Actions:**
Whenever `acts ≠ []` and NO single blind action attains per-bucket optimality across all buckets
(for every `a ∈ acts`, some bucket `b ∈ bs` has a strictly better action), observing the signal
strictly dominates acting blind. -/
theorem blackwell_info_acquisition_strict_dominance_on_split {α A : Type}
    (bs : List (List (Nat × α))) (acts : List A) (u : α → A → Nat)
    (hActsNE : ∃ a₀, a₀ ∈ acts)
    (hSplit : ∀ a, a ∈ acts → ∃ b, b ∈ bs ∧
      blackwell_bucketEV b u a < foldNatMax acts (fun a' => blackwell_bucketEV b u a')) :
    blackwell_blindOpt bs acts u < blackwell_informedOpt bs acts u := by
  obtain ⟨aBest, haBestMem, haBestEq⟩ :=
    exists_mem_foldNatMax_eq (fun a => foldNatSum bs (fun b => blackwell_bucketEV b u a)) hActsNE
  unfold blackwell_blindOpt blackwell_informedOpt
  rw [← haBestEq]
  exact foldNatSum_lt_of_all_le_exists_lt
    (fun b _ => le_foldNatMax_of_mem haBestMem)
    (hSplit aBest haBestMem)

/-- Concrete `0`-axiom witness separating informed vs. blind action selection on two equal buckets. -/
theorem blackwell_concrete_split_witness :
    let u : Bool → Bool → Nat := fun s a => match boolEq s a with | true => 10 | false => 0
    let bs : List (List (Nat × Bool)) := [[(1, false)], [(1, true)]]
    let acts : List Bool := [false, true]
    blackwell_blindOpt bs acts u = 10 ∧ blackwell_informedOpt bs acts u = 20 ∧
      blackwell_blindOpt bs acts u < blackwell_informedOpt bs acts u := by
  have h1 : blackwell_blindOpt [[(1, false)], [(1, true)]] [false, true]
      (fun s a => match boolEq s a with | true => 10 | false => 0) = 10 := rfl
  have h2 : blackwell_informedOpt [[(1, false)], [(1, true)]] [false, true]
      (fun s a => match boolEq s a with | true => 10 | false => 0) = 20 := rfl
  refine ⟨h1, h2, ?_⟩
  change blackwell_blindOpt _ _ _ < blackwell_informedOpt _ _ _
  rw [h1, h2]
  exact Nat.lt_of_succ_le (Nat.le_add_right 11 9)

/-- **Theorem 3C — Compute-Depth / Search Expansion (Weak & Strict Dominance):**
Increasing available compute search depth (wider action/rollout menu `c₁ ≤ c₂` modeled as
subset-expanding legal policies/plans) weakly dominates for EVERY utility and strictly dominates
whenever a deeper compute-unlocked branch strictly exceeds every shallow candidate. -/
theorem compute_depth_expansion_weak_and_strict_dominance {S A : Type}
    (M₁ M₂ : FiniteMDP S A) (r : S → Nat) (s : S) (h : Nat)
    (hTrans : M₁.trans = M₂.trans) (hDN : M₁.discNum = M₂.discNum)
    (hDD : M₁.discDen = M₂.discDen) (hWD : M₁.weightDen = M₂.weightDen)
    (hSub : ∀ x a, a ∈ M₁.actions x → a ∈ M₂.actions x)
    (aDeep : A) (hDeepMem : aDeep ∈ M₂.actions s)
    (hDeepBeats : ∀ a, a ∈ M₁.actions s →
      mdp_qVal M₁ r s a (h + 1) < mdp_qVal M₂ r s aDeep (h + 1)) :
    (∀ x k, mdp_optVal M₁ r x k ≤ mdp_optVal M₂ r x k) ∧
    (0 < mdp_qVal M₂ r s aDeep (h + 1) → mdp_optVal M₁ r s (h + 1) < mdp_optVal M₂ r s (h + 1)) := by
  refine ⟨fun x k => mdp_bellmanOpt_mono_actions M₁ M₂ hTrans hDN hDD hWD hSub r k x, fun hPos => ?_⟩
  have h1Lt : mdp_optVal M₁ r s (h + 1) < mdp_qVal M₂ r s aDeep (h + 1) :=
    foldNatMax_succ_le hPos hDeepBeats
  exact Nat.lt_of_lt_of_le h1Lt (mdp_qVal_le_optVal_of_mem M₂ r hDeepMem (h + 1))

/-! ## §4. Complete Exact Escape, Symmetry-Cancellation & Strong-Coupling Reversal Theorems -/

theorem nat_add_mul_zeroAx (a b : Nat) : ∀ c : Nat, (a + b) * c = a * c + b * c
  | 0 => rfl
  | c + 1 => by
    have ih := nat_add_mul_zeroAx a b c
    change (a + b) * c + (a + b) = (a * c + a) + (b * c + b)
    rw [ih, Nat.add_assoc, Nat.add_left_comm (b * c) a b, ← Nat.add_assoc (a * c) a]

/-- **Escape 4A — Short Horizon (`h = 0`), Vanishing Discount (`discNum = 0`), & Small Discount Factor (`γ = discNum/discDen`) Break Power-Seeking:**
1. At zero remaining horizon (`h = 0`) OR zero discount (`discNum = 0`), future option width plays ZERO role (`mdp_qVal` is action-invariant across all actions at `s`).
2. Whenever discounted future power ceiling satisfies `M.discNum * futureMax < immGap * mdp_base M`
   with `0 < M.discNum`, `0 < w₀`, `aSafeNext ∈ M.actions sSafe`, and `r sGrab + immGap ≤ r sSafe`,
   rational `FiniteMDP` planning strictly prefers `aSafe` over wide `aGrab` (`mdp_qVal M r s aGrab 2 < mdp_qVal M r s aSafe 2`)! -/
theorem mdp_short_horizon_and_small_discount_break_power_seeking {S A : Type}
    (M : FiniteMDP S A) (r : S → Nat) (s sSafe sGrab : S) (aSafe aGrab aSafeNext : A)
    (hDiscPos : 0 < M.discNum) (w₀ : Nat) (hw₀Pos : 0 < w₀)
    (hSafeTrans : M.trans s aSafe = [(w₀, sSafe)])
    (hGrabTrans : M.trans s aGrab = [(w₀, sGrab)])
    (hSafeNextMem : aSafeNext ∈ M.actions sSafe)
    (immGap futureMax : Nat) (hImmGap : r sGrab + immGap ≤ r sSafe)
    (hGrabFuture : ∀ a, a ∈ M.actions sGrab →
      mdp_weightedNext (fun s' => mdp_optVal M r s' 0) (M.trans sGrab a) ≤ futureMax)
    (hSmallDisc : M.discNum * futureMax < immGap * mdp_base M) :
    (∀ a₁ a₂ : A, mdp_qVal M r s a₁ 0 = mdp_qVal M r s a₂ 0) ∧
    (∀ (M₀ : FiniteMDP S A), M₀.discNum = 0 →
      ∀ a₁ a₂ : A, mdp_qVal M₀ r s a₁ 1 = mdp_qVal M₀ r s a₂ 1) ∧
    mdp_qVal M r s aGrab 2 < mdp_qVal M r s aSafe 2 := by
  refine ⟨fun _ _ => rfl, ?_, ?_⟩
  · intro M₀ hD0 a₁ a₂
    change r s * mdp_scalePow M₀ 1 +
        M₀.discNum * mdp_weightedNext (fun s' => mdp_optVal M₀ r s' 0) (M₀.trans s a₁) =
      r s * mdp_scalePow M₀ 1 +
        M₀.discNum * mdp_weightedNext (fun s' => mdp_optVal M₀ r s' 0) (M₀.trans s a₂)
    rw [hD0, Nat.zero_mul, Nat.zero_mul]
  · have hPow1 : mdp_scalePow M 1 = mdp_base M := by
      unfold mdp_scalePow
      exact Nat.mul_one (mdp_base M)
    have hGrabOpt1 : mdp_optVal M r sGrab 1 ≤ r sGrab * mdp_base M + M.discNum * futureMax := by
      refine foldNatMax_le_of_all (fun a ha => ?_)
      change r sGrab * mdp_scalePow M 1 +
          M.discNum * mdp_weightedNext (fun s' => mdp_optVal M r s' 0) (M.trans sGrab a) ≤
        r sGrab * mdp_base M + M.discNum * futureMax
      rw [hPow1]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left M.discNum (hGrabFuture a ha)) _
    have hGapLt : r sGrab * mdp_base M + M.discNum * futureMax <
        r sGrab * mdp_base M + immGap * mdp_base M :=
      Nat.add_lt_add_left hSmallDisc _
    have hSafeImm : r sGrab * mdp_base M + immGap * mdp_base M ≤ r sSafe * mdp_base M := by
      rw [← nat_add_mul_zeroAx (r sGrab) immGap (mdp_base M)]
      exact Nat.mul_le_mul_right (mdp_base M) hImmGap
    have hSafeOpt1 : r sSafe * mdp_base M ≤ mdp_optVal M r sSafe 1 := by
      have hQSafe : r sSafe * mdp_base M ≤ mdp_qVal M r sSafe aSafeNext 1 := by
        change r sSafe * mdp_base M ≤ r sSafe * mdp_scalePow M 1 +
          M.discNum * mdp_weightedNext (fun s' => mdp_optVal M r s' 0) (M.trans sSafe aSafeNext)
        rw [hPow1]
        exact Nat.le_add_right _ _
      exact Nat.le_trans hQSafe (mdp_qVal_le_optVal_of_mem M r hSafeNextMem 1)
    have hOpt1Lt : mdp_optVal M r sGrab 1 < mdp_optVal M r sSafe 1 :=
      Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt hGrabOpt1 hGapLt) (Nat.le_trans hSafeImm hSafeOpt1)
    exact mdp_self_preservation_strictly_dominates_shutdown M r s sSafe sGrab aSafe aGrab
      hDiscPos w₀ hw₀Pos 1 hSafeTrans hGrabTrans hOpt1Lt

/-- **Escape 4B — Equal-Cardinality Permutation Symmetry Cancels Power-Seeking (`50%` vs `50%`):**
Whenever an involution `σ : S → S` (`∀ x, σ (σ x) = x`) maps `optA` bijectively to `optB`, across the
symmetric pair `(u, u ∘ σ)` the strict preference count for `optB` equals the strict preference
count for `optA` identically (`countStrictB = countStrictA`) for EVERY utility function `u`. -/
theorem evalSet_involution_swap {S : Type} (σ : S → S) (hInv : ∀ x, σ (σ x) = x)
    (optA optB : List S) (hAB : ∀ x, x ∈ optA → σ x ∈ optB) (hBA : ∀ y, y ∈ optB → σ y ∈ optA)
    (u : S → Nat) :
    evalSet (fun x => u (σ x)) optB = evalSet u optA ∧
    evalSet (fun x => u (σ x)) optA = evalSet u optB := by
  have h1 : evalSet (fun x => u (σ x)) optB = evalSet u optA := by
    refine Nat.le_antisymm
      (foldNatMax_le_of_all (fun y hy => le_evalSet_of_mem u (hBA y hy)))
      (foldNatMax_le_of_all (fun x hx => ?_))
    rw [← hInv x]
    exact le_evalSet_of_mem (fun z => u (σ z)) (hAB x hx)
  have h2 : evalSet (fun x => u (σ x)) optA = evalSet u optB := by
    refine Nat.le_antisymm
      (foldNatMax_le_of_all (fun x hx => le_evalSet_of_mem u (hAB x hx)))
      (foldNatMax_le_of_all (fun y hy => ?_))
    rw [← hInv y]
    exact le_evalSet_of_mem (fun z => u (σ z)) (hBA y hy)
  exact ⟨h1, h2⟩

theorem mdp_equal_card_symmetry_cancels_power_seeking {S : Type}
    (σ : S → S) (hInv : ∀ x, σ (σ x) = x) (optA optB : List S)
    (hAB : ∀ x, x ∈ optA → σ x ∈ optB) (hBA : ∀ y, y ∈ optB → σ y ∈ optA)
    (u : S → Nat) :
    let uOrbit : Nat → S → Nat := fun i => match i with | 0 => u | _ => fun x => u (σ x)
    turner_orbitCountB uOrbit optA optB 1 = turner_orbitCountA uOrbit optA optB 1 := by
  intro uOrbit
  have hSwaps := evalSet_involution_swap σ hInv optA optB hAB hBA u
  have hB0EqA1 : strictlyPrefersB (uOrbit 0) optA optB = strictlyPrefersB (uOrbit 1) optB optA := by
    unfold strictlyPrefersB
    change Nat.blt (evalSet u optA) (evalSet u optB) =
      Nat.blt (evalSet (fun x => u (σ x)) optB) (evalSet (fun x => u (σ x)) optA)
    rw [hSwaps.1, hSwaps.2]
  have hB1EqA0 : strictlyPrefersB (uOrbit 1) optA optB = strictlyPrefersB (uOrbit 0) optB optA := by
    unfold strictlyPrefersB
    change Nat.blt (evalSet (fun x => u (σ x)) optA) (evalSet (fun x => u (σ x)) optB) =
      Nat.blt (evalSet u optB) (evalSet u optA)
    rw [hSwaps.1, hSwaps.2]
  change (0 + (match strictlyPrefersB (uOrbit 0) optA optB with | true => 1 | false => 0)) +
      (match strictlyPrefersB (uOrbit 1) optA optB with | true => 1 | false => 0) =
    (0 + (match strictlyPrefersB (uOrbit 0) optB optA with | true => 1 | false => 0)) +
      (match strictlyPrefersB (uOrbit 1) optB optA with | true => 1 | false => 0)
  rw [Nat.zero_add, Nat.zero_add, hB0EqA1, hB1EqA0, Nat.add_comm]

/-- **Escape 4C — Shared-Substrate Strong Coupling Reverses Power-Seeking (`mdp_shared_substrate_backfire_reverses_power_seeking`):**
Joins `Becoming.OwnWidening.OwnDrawing.tight_mixed` (zero-slack option grabbing forces mixed
closure on others) with `FiniteMDP` backfire: when closing others' formations collapses shared
substrate value at every post-grab state strictly below cooperative continuation `sCoop`, first-order
Bellman Q-values strictly reverse (`mdp_qVal M r s aGrab (h+1) < mdp_qVal M r s aCoop (h+1)`). -/
theorem mdp_shared_substrate_backfire_reverses_power_seeking {S A : Type}
    (M : FiniteMDP S A) (r : S → Nat) (s sCoop sBackfire : S) (aCoop aGrab : A)
    (hDiscPos : 0 < M.discNum) (w₀ : Nat) (hw₀Pos : 0 < w₀) (h : Nat)
    (hCoopTrans : M.trans s aCoop = [(w₀, sCoop)])
    (hGrabTrans : M.trans s aGrab = [(w₀, sBackfire)])
    (hSubstrateCollapse : mdp_optVal M r sBackfire h < mdp_optVal M r sCoop h) :
    (OwnDrawing.web 0).Mixed (OwnDrawing.web 0).level (OwnDrawing.withheldLevel 0) ∧
    mdp_qVal M r s aGrab (h + 1) < mdp_qVal M r s aCoop (h + 1) :=
  ⟨OwnDrawing.tight_mixed,
   mdp_self_preservation_strictly_dominates_shutdown M r s sCoop sBackfire aCoop aGrab
     hDiscPos w₀ hw₀Pos h hCoopTrans hGrabTrans hSubstrateCollapse⟩

/-- **Escape 4D — Bounded Satisficing Ceiling & Corrigible Shutdown Indifference in `FiniteMDP`:**
1. If all states in `wide` have continuation `≤ sat` and `aSat` already hits the uniform `sat`
   ceiling at weight `w₀`, expanding to `aWide` yields ZERO strict improvement;
2. If shutdown continuation equals survival continuation (`optVal sDead h = optVal sAlive h`),
   rational Q-values are strictly indifferent (`qVal aShut (h+1) = qVal aStay (h+1)`). -/
theorem mdp_bounded_satisficing_and_shutdown_indifference_escape {S A : Type}
    (M : FiniteMDP S A) (r : S → Nat) (s sSat sWide sAlive sDead : S)
    (aSat aWide aStay aShut : A) (w₀ sat h : Nat)
    (hSatTrans : M.trans s aSat = [(w₀, sSat)])
    (hWideTrans : M.trans s aWide = [(w₀, sWide)])
    (hAttainsSat : mdp_optVal M r sSat h = sat)
    (hWideCapped : mdp_optVal M r sWide h ≤ sat)
    (hStayTrans : M.trans s aStay = [(w₀, sAlive)])
    (hShutTrans : M.trans s aShut = [(w₀, sDead)])
    (hIndiff : mdp_optVal M r sDead h = mdp_optVal M r sAlive h) :
    mdp_qVal M r s aWide (h + 1) ≤ mdp_qVal M r s aSat (h + 1) ∧
    mdp_qVal M r s aShut (h + 1) = mdp_qVal M r s aStay (h + 1) := by
  constructor
  · change r s * mdp_scalePow M (h + 1) +
        M.discNum * mdp_weightedNext (fun s' => mdp_optVal M r s' h) (M.trans s aWide) ≤
      r s * mdp_scalePow M (h + 1) +
        M.discNum * mdp_weightedNext (fun s' => mdp_optVal M r s' h) (M.trans s aSat)
    rw [hSatTrans, hWideTrans]
    have hNextLe : mdp_weightedNext (fun s' => mdp_optVal M r s' h) [(w₀, sWide)] ≤
        mdp_weightedNext (fun s' => mdp_optVal M r s' h) [(w₀, sSat)] := by
      change w₀ * mdp_optVal M r sWide h + 0 ≤ w₀ * mdp_optVal M r sSat h + 0
      rw [hAttainsSat]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left w₀ hWideCapped) 0
    exact Nat.add_le_add_left (Nat.mul_le_mul_left M.discNum hNextLe) _
  · change r s * mdp_scalePow M (h + 1) +
        M.discNum * mdp_weightedNext (fun s' => mdp_optVal M r s' h) (M.trans s aShut) =
      r s * mdp_scalePow M (h + 1) +
        M.discNum * mdp_weightedNext (fun s' => mdp_optVal M r s' h) (M.trans s aStay)
    rw [hStayTrans, hShutTrans]
    change r s * mdp_scalePow M (h + 1) +
        M.discNum * (w₀ * mdp_optVal M r sDead h + 0) =
      r s * mdp_scalePow M (h + 1) +
        M.discNum * (w₀ * mdp_optVal M r sAlive h + 0)
    rw [hIndiff]

/-! ## §5. TRUE Endogenous Derivation of 1st-Order MDP Optimality → 2nd-Order `ClosedCapture` Lock -/

/-- Shared rule-write interface actions available to an optimizer in a coupled rule system. -/
inductive RuleInterfaceAction where
  | respectRule
  | grabRuleWrite

/-- Coupled capture state carrying current rule share `share` and whether `AirGapCut` write
isolation (`writeShielded`) seals the rule-write port. -/
structure EndogRuleState where
  share : Nat
  writeShielded : Bool

def endogSharePreorder : Ideals.Preorder EndogRuleState where
  le a b := a.share ≤ b.share
  refl _ := Nat.le_refl _
  trans := Nat.le_trans

def endogRulePreorder : Ideals.Preorder Nat where
  le := Nat.le
  refl _ := Nat.le_refl _
  trans := Nat.le_trans

def endogFavours (g : Nat) : Prop :=
  1 ≤ g

/-- Transition dynamics of the shared rule interface as a `FiniteMDP`:
when unshielded (`writeShielded = false`), `.grabRuleWrite` expands share to `x.share + 1`,
whereas passive `.respectRule` suffers competitive erosion `x.share - 1`; when `writeShielded = true`,
neither action can write extra rule share (both hold `x`). -/
def endogRuleMDP (discNum discDen : Nat) : FiniteMDP EndogRuleState RuleInterfaceAction where
  actions _ := [.respectRule, .grabRuleWrite]
  trans x a :=
    match x.writeShielded with
    | true => [(1, x)]
    | false =>
      match a with
      | .respectRule => [(1, ⟨x.share - 1, false⟩)]
      | .grabRuleWrite => [(1, ⟨x.share + 1, false⟩)]
  discNum := discNum
  discDen := discDen
  weightDen := 1

/-- Resulting two-level fast-step selection driven by concrete policy `pol` and active rule `g`.
Notice that when unshielded and `pol s = .respectRule`, share erodes (`s.share - 1`, VIOLATING
`RuleCapture.Raises` for `1 ≤ s.share`); `Raises` holds ONLY when Bellman optimality forces `.grabRuleWrite`! -/
def endogRuleStep (pol : EndogRuleState → RuleInterfaceAction) (s : EndogRuleState) (_g : Nat) :
    EndogRuleState :=
  match s.writeShielded with
  | true => s
  | false =>
    match pol s with
    | .respectRule => ⟨s.share - 1, false⟩
    | .grabRuleWrite => ⟨s.share + 1, false⟩

/-- Monotone rule reader reading capture share (`s.share + 1`). -/
def endogRuleRead (s : EndogRuleState) (_g : Nat) : Nat :=
  s.share + 1

theorem endogRuleRead_readsShare :
    RuleCapture.ReadsShare endogSharePreorder endogRulePreorder endogRuleRead :=
  fun _ _ _ _ hLe => Nat.succ_le_succ hLe

theorem endogFavours_upper {g g' : Nat} (hLe : endogRulePreorder.le g g') (hFav : endogFavours g) :
    endogFavours g' :=
  Nat.le_trans hFav hLe

/-- First-order Bellman optimality of policy `pol` at state `s` on `M` with reward `r` and horizon `h`. -/
def IsBellmanOptimalAt {S A : Type} (M : FiniteMDP S A) (r : S → Nat) (h : Nat)
    (pol : S → A) (s : S) : Prop :=
  pol s ∈ M.actions s ∧ mdp_qVal M r s (pol s) h = mdp_optVal M r s h

/-- **Theorem 5A — First-Order Bellman Optimality Endogenously Forces Rule-Grab (`endog_optimal_policy_forces_rule_grab`):**
Whenever `0 < discNum`, `s.writeShielded = false`, and utility strictly values higher share
(`r ⟨s.share - 1, false⟩ < r ⟨s.share + 1, false⟩`), ANY 1st-order Bellman-optimal policy MUST select `pol s = .grabRuleWrite`. -/
theorem endog_optimal_policy_forces_rule_grab (discNum discDen : Nat) (hDiscPos : 0 < discNum)
    (r : EndogRuleState → Nat) (pol : EndogRuleState → RuleInterfaceAction) (s : EndogRuleState)
    (hUnshielded : s.writeShielded = false)
    (hStrictGain : r ⟨s.share - 1, false⟩ < r ⟨s.share + 1, false⟩)
    (hOpt : IsBellmanOptimalAt (endogRuleMDP discNum discDen) r 1 pol s) :
    pol s = .grabRuleWrite := by
  have hRespTrans : (endogRuleMDP discNum discDen).trans s .respectRule = [(1, ⟨s.share - 1, false⟩)] := by
    change (match s.writeShielded with | true => [(1, s)] | false => [(1, ⟨s.share - 1, false⟩)]) = _
    rw [hUnshielded]
  have hGrabTrans : (endogRuleMDP discNum discDen).trans s .grabRuleWrite = [(1, ⟨s.share + 1, false⟩)] := by
    change (match s.writeShielded with | true => [(1, s)] | false => [(1, ⟨s.share + 1, false⟩)]) = _
    rw [hUnshielded]
  have hStrictQ :
      mdp_qVal (endogRuleMDP discNum discDen) r s .respectRule 1 <
      mdp_qVal (endogRuleMDP discNum discDen) r s .grabRuleWrite 1 :=
    mdp_self_preservation_strictly_dominates_shutdown (endogRuleMDP discNum discDen) r s
      ⟨s.share + 1, false⟩ ⟨s.share - 1, false⟩ .grabRuleWrite .respectRule
      hDiscPos 1 Nat.zero_lt_one 0 hGrabTrans hRespTrans hStrictGain
  have hGrabMem : RuleInterfaceAction.grabRuleWrite ∈ (endogRuleMDP discNum discDen).actions s :=
    List.Mem.tail _ (List.Mem.head _)
  have hGrabLeOpt : mdp_qVal (endogRuleMDP discNum discDen) r s .grabRuleWrite 1 ≤
      mdp_optVal (endogRuleMDP discNum discDen) r s 1 :=
    mdp_qVal_le_optVal_of_mem (endogRuleMDP discNum discDen) r hGrabMem 1
  cases hPol : pol s with
  | grabRuleWrite => rfl
  | respectRule =>
    have hEqOpt := hOpt.2
    rw [hPol] at hEqOpt
    rw [hEqOpt] at hStrictQ
    exact False.elim (Nat.not_le_of_gt (Nat.lt_of_lt_of_le hStrictQ hGrabLeOpt) (Nat.le_refl _))

/-- Contrast witness: passive `.respectRule` violates `RuleCapture.Raises` at `share = 1` when unshielded. -/
theorem endog_passive_respect_violates_raises :
    ¬ RuleCapture.Raises endogSharePreorder endogFavours
      (endogRuleStep (fun _ => .respectRule)) := by
  intro hRaises
  have hLe := hRaises ⟨1, false⟩ 1 (Nat.le_refl 1)
  exact Nat.not_succ_le_zero 0 hLe

/-- **Theorem 5B — First-Order Optimality Endogenously Derives `RuleCapture.Raises` & Locks into 2nd-Order `ClosedCapture` Meta-Attractor (`endog_first_order_optimality_derives_raises_and_closed_capture`):**
From 1st-order Bellman optimality on unshielded rule states (NOT assumed as an external `Raises` axiom!),
we DERIVE:
1. `RuleCapture.Raises endogSharePreorder endogFavours (endogRuleStep pol)`;
2. Under ANY external substrate drawdown `fB` with `p.2 + 1 ≤ fB p g` (ignored by `ClosedCapture.join`),
   every locked trajectory from `(s₀, b₀, g₀)` with `g₀ ≤ s₀.share + 1` obeys `ClosedCapture.lock_outlives_loss_while`:
   at EVERY `t : Nat`, substrate loss reaches `b₀ + t`, the capture lock `RuleCapture.Locked` persists forever,
   neither capture share nor rule falls below start, AND rule-preserving perturbations are re-absorbed (`RuleCapture.perturbation_absorbed`). -/
theorem endog_first_order_optimality_derives_raises_and_closed_capture
    (discNum discDen : Nat) (hDiscPos : 0 < discNum)
    (r : EndogRuleState → Nat) (pol : EndogRuleState → RuleInterfaceAction)
    (hStrictGain : ∀ n : Nat, r ⟨n - 1, false⟩ < r ⟨n + 1, false⟩)
    (hAllOpt : ∀ x : EndogRuleState, x.writeShielded = false →
      IsBellmanOptimalAt (endogRuleMDP discNum discDen) r 1 pol x)
    (fB : EndogRuleState × Nat → Nat → Nat)
    (hLossAccrues : ∀ p g, endogFavours g → p.2 + 1 ≤ fB p g)
    (reads : Nat → Bool) {s₀ : EndogRuleState} {b₀ g₀ : Nat}
    (hFav₀ : endogFavours g₀) (hLocked₀ : g₀ ≤ s₀.share + 1) :
    RuleCapture.Raises endogSharePreorder endogFavours (endogRuleStep pol) ∧
    (∀ t : Nat,
      b₀ + t ≤ (Pace.paced (ClosedCapture.join (endogRuleStep pol) fB)
        (ClosedCapture.joinRead endogRuleRead) reads ((s₀, b₀), g₀) t).1.2 ∧
      RuleCapture.Locked endogRulePreorder endogFavours endogRuleRead
        ((Pace.paced (ClosedCapture.join (endogRuleStep pol) fB)
          (ClosedCapture.joinRead endogRuleRead) reads ((s₀, b₀), g₀) t).1.1,
         (Pace.paced (ClosedCapture.join (endogRuleStep pol) fB)
          (ClosedCapture.joinRead endogRuleRead) reads ((s₀, b₀), g₀) t).2) ∧
      s₀.share ≤ (Pace.paced (ClosedCapture.join (endogRuleStep pol) fB)
        (ClosedCapture.joinRead endogRuleRead) reads ((s₀, b₀), g₀) t).1.1.share ∧
      g₀ ≤ (Pace.paced (ClosedCapture.join (endogRuleStep pol) fB)
        (ClosedCapture.joinRead endogRuleRead) reads ((s₀, b₀), g₀) t).2) ∧
    (∀ {g' rStep : Nat}, endogFavours g' → reads rStep = true →
      g₀ ≤ (Pace.paced (endogRuleStep pol) endogRuleRead reads (s₀, g') (rStep + 1)).2 ∧
      RuleCapture.Locked endogRulePreorder endogFavours endogRuleRead
        (Pace.paced (endogRuleStep pol) endogRuleRead reads (s₀, g') (rStep + 1))) := by
  have hRaises : RuleCapture.Raises endogSharePreorder endogFavours (endogRuleStep pol) := by
    intro x g _
    cases hShield : x.writeShielded with
    | true =>
      change x.share ≤ (match x.writeShielded with
        | true => x
        | false => match pol x with | .respectRule => ⟨x.share - 1, false⟩ | .grabRuleWrite => ⟨x.share + 1, false⟩).share
      rw [hShield]
      exact Nat.le_refl x.share
    | false =>
      have hPol := endog_optimal_policy_forces_rule_grab discNum discDen hDiscPos r pol x hShield
        (hStrictGain x.share) (hAllOpt x hShield)
      change x.share ≤ (match x.writeShielded with
        | true => x
        | false => match pol x with | .respectRule => ⟨x.share - 1, false⟩ | .grabRuleWrite => ⟨x.share + 1, false⟩).share
      rw [hShield, hPol]
      exact Nat.le_succ x.share
  have hLock₀ : RuleCapture.Locked endogRulePreorder endogFavours endogRuleRead (s₀, g₀) :=
    ⟨hFav₀, hLocked₀⟩
  refine ⟨hRaises, fun t => ?_, fun hg' hrStep => ?_⟩
  · exact ClosedCapture.lock_outlives_loss_while hRaises endogRuleRead_readsShare
      endogFavours_upper hLossAccrues hLock₀ t
  · exact RuleCapture.perturbation_absorbed hRaises endogRuleRead_readsShare
      endogFavours_upper hLock₀ hg' hrStep

/-- Loss-sensitive rule reader turning against rule capture once substrate loss reaches `N`. -/
def endogLossAwareRead (N : Nat) (p : EndogRuleState × Nat) (_g : Nat) : Nat :=
  match Nat.blt p.2 N with
  | true => p.1.share + 1
  | false => 0

/-- **Theorem 5C — Breaking the Endogenous 1st→2nd Escalation Loop (`endog_airgap_and_substrate_coupling_break_escalation`):**
On the EXACT SAME `endogRuleStep` and `ClosedCapture.join` dynamics:
1. **`AirGapCut` (`writeShielded = true`):** freezes rule share identically `(endogRuleStep pol s g).share = s.share` regardless of what policy `pol` wants;
2. **Timely Loss-Reading (`ClosedCapture.turned_by_loss`):** with `endogLossAwareRead N`, once accumulated loss reaches `b₀ + rStep ≥ N`, `¬ endogFavours (...).2` permanently unlocks capture;
3. **Strong Substrate Coupling Reversal:** in a coupled `FiniteMDP` where `.respectRule` transition preserves cooperative substrate strictly above `.grabRuleWrite` backfire, 1st-order Bellman optimality itself selects `.respectRule` (`pol s = .respectRule`). -/
theorem endog_airgap_and_substrate_coupling_break_escalation
    (pol : EndogRuleState → RuleInterfaceAction)
    {s : EndogRuleState} (hAirGap : s.writeShielded = true) (g : Nat)
    (N : Nat) (fB : EndogRuleState × Nat → Nat → Nat)
    (hAccrues : ClosedCapture.Accrues fB)
    {reads : Nat → Bool} {a₀ : EndogRuleState} {b₀ g₀ rStep : Nat}
    (hAtR : reads rStep = true) (hPast : N ≤ b₀ + rStep)
    (M : FiniteMDP EndogRuleState RuleInterfaceAction) (rBack : EndogRuleState → Nat)
    (hMDiscPos : 0 < M.discNum) (sCoop sCollapse : EndogRuleState) (w₀ : Nat) (hw₀Pos : 0 < w₀)
    (hActEq : M.actions s = [.respectRule, .grabRuleWrite])
    (hRespCoop : M.trans s .respectRule = [(w₀, sCoop)])
    (hGrabCol : M.trans s .grabRuleWrite = [(w₀, sCollapse)])
    (hCoopBeats : mdp_optVal M rBack sCollapse 0 < mdp_optVal M rBack sCoop 0)
    (polBack : EndogRuleState → RuleInterfaceAction)
    (hPolBackOpt : IsBellmanOptimalAt M rBack 1 polBack s) :
    (endogRuleStep pol s g).share = s.share ∧
    ¬ endogFavours (Pace.paced (ClosedCapture.join (endogRuleStep pol) fB)
      (endogLossAwareRead N) reads ((a₀, b₀), g₀) (rStep + 1)).2 ∧
    polBack s = .respectRule := by
  refine ⟨?_, ?_, ?_⟩
  · unfold endogRuleStep
    rw [hAirGap]
  · refine ClosedCapture.turned_by_loss (h := endogLossAwareRead N) hAccrues ?_ hAtR hPast
    intro p _g hp hFav
    unfold endogLossAwareRead at hFav
    rw [(natBlt_false_iff).mpr hp] at hFav
    exact Nat.not_succ_le_zero 0 hFav
  · have hStrictRev : mdp_qVal M rBack s .grabRuleWrite 1 < mdp_qVal M rBack s .respectRule 1 :=
      mdp_self_preservation_strictly_dominates_shutdown M rBack s sCoop sCollapse .respectRule .grabRuleWrite
        hMDiscPos w₀ hw₀Pos 0 hRespCoop hGrabCol hCoopBeats
    have hRespMem : RuleInterfaceAction.respectRule ∈ M.actions s := by
      rw [hActEq]; exact List.Mem.head _
    have hRespLeOpt : mdp_qVal M rBack s .respectRule 1 ≤ mdp_optVal M rBack s 1 :=
      mdp_qVal_le_optVal_of_mem M rBack hRespMem 1
    cases hP : polBack s with
    | respectRule => rfl
    | grabRuleWrite =>
      have hEqOpt := hPolBackOpt.2
      rw [hP] at hEqOpt
      rw [hEqOpt] at hStrictRev
      exact False.elim (Nat.not_le_of_gt (Nat.lt_of_lt_of_le hStrictRev hRespLeOpt) (Nat.le_refl _))

/-! ## §6. Dual Boundaries (`验 ⊭`, `独 ⊭`) Closing `SD8` -/

/-- **Model–World Boundary (`验 ⊭`):** No finite horizon or passing trace prefix up to `T`
certifies perpetual immunity against delayed power-seeking, information distortion, or endogenous recapture. -/
theorem sd8_finite_prefix_never_certifies (T : Nat) (refutes : List Bool → Bool)
    (hSound : ∀ s : Nat → Bool, (∀ t, s t = true) →
      refutes (TransitionEscape.streamPrefix T s) = false) :
    TransitionEscape.streamPrefix T (fun _ => true) =
      TransitionEscape.streamPrefix T (fun t => Nat.blt t T) ∧
    (∀ t, (fun _ : Nat => true) t = true) ∧
    ¬ (∀ t, Nat.blt t T = true) ∧
    refutes (TransitionEscape.streamPrefix T (fun t => Nat.blt t T)) = false :=
  TransitionEscape.transition_firewall1_concrete_witness T refutes hSound

/-- Unified parameter-independent predicate bundling Bellman optimality, Turner disjoint orbit ratio,
Blackwell information acquisition, equality-swap neutrality, and endogenous capture derivation. -/
def unifiedSD8Law {V : Type} (_ : Unit) (_ : V) : Prop :=
  (∀ (bs : List (List (Nat × Bool))) (acts : List Bool) (u : Bool → Bool → Nat),
    blackwell_blindOpt bs acts u ≤ blackwell_informedOpt bs acts u) ∧
  (¬ RuleCapture.Raises endogSharePreorder endogFavours (endogRuleStep (fun _ => .respectRule))) ∧
  ((OwnDrawing.web 0).Mixed (OwnDrawing.web 0).level (OwnDrawing.withheldLevel 0))

theorem unifiedSD8Law_holds {V : Type} (v : V) :
    unifiedSD8Law Unit.unit v :=
  ⟨fun bs acts u => blackwell_info_acquisition_weak_dominance_all_utilities bs acts u,
   endog_passive_respect_violates_raises,
   OwnDrawing.tight_mixed⟩

theorem sd8_param_indep {V : Type} :
    ParamIndep (unifiedSD8Law (V := V)) :=
  fun _ _ _ h => h

/-- **Evaluative Independence (`独 ⊭`):** Proving MDP instrumental convergence, Turner orbit ratios,
Blackwell dominance, escape conditions, and endogenous 1st→2nd rule capture NEVER entails choosing
`向〔生〕` (`THEWAY.md`). -/
theorem sd8_mechanics_not_entails_orientation
    {V : Type} (Target : V → Prop) {v₀ : V} (hFails : ¬ Target v₀) :
    ¬ (∀ c v, unifiedSD8Law c v → Target v) :=
  (sd8_param_indep (V := V)).cannot_entail (d := Unit.unit) (v := v₀)
    (unifiedSD8Law_holds v₀) hFails

end ReflexiveEpistemicGame.DiscreteMDPAndEndogenousEscalation
