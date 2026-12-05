import Becoming.Kernel.Modal
import Becoming.Kernel.DissipativeOpen
import Becoming.Viability
import Becoming.Weightings
import Becoming.EndogenousOrder
import OpenCarrierEmergence.CarrierDynamics

/-!
# Pillar B — Non-Markov Multi-Agent Open Scope Emergence and Obstructions (`OpenCarrierEmergence.MultiAgentHistory`)

Pure `0`-axiom, `Init`-only non-Markov history-policy and multi-agent open-scope layer depending
only on `Becoming.Kernel.Modal`, `Becoming.Kernel.DissipativeOpen`, `Becoming.Viability`,
`Becoming.Weightings`, `Becoming.EndogenousOrder`, and `OpenCarrierEmergence.CarrierDynamics`
(`0` axioms, `0` `propext`, `0` `Classical.choice`, `0` `Quot.sound`, `0` `sorry`, `0` warnings).

## What this module establishes
1. **Structural Bounded-Window Policies (`HistoryPolicy`, `Markov1Policy`):**
   - Histories store `(Obs × Act)` pairs in most-recent-first order so `takePrefix window hist`
     structurally exposes ONLY the last `window` `(Obs × Act)` pairs (length `≤ window`).
   - `Markov1Policy Obs Act := HistoryPolicy Obs Act 1`.
   - Lag blindness (`historyPolicy_lockstep`, `lag_window_lockstep_wall`) is PROVED directly from
     `window ≤ d` rather than assumed.
   - On the concrete `d = 2` delayed-return system with legal observation words `(0, 0, 0)` and
     `(1, 0, 0)` requiring opposite actions, EVERY `HistoryPolicy` with `window ≤ 2` makes the
     identical action (`delay2_lockstep_wall`), whereas the constructive `window = 3` policy
     `delay3Policy` succeeds (`delay3Policy_succeeds`).
2. **Deterministic Open Score-Update and Lineage-Transport Rules (`posAt`, `liveScopeAt`):**
   - Across `t → t + 1`, parent scores transport via `CoreHelpers.foldNatMax (O.parentsOf t g)`
     and increment by `stepGain` on measured return above baseline (`measuredFeedback`).
   - Births with zero active parents and no feedback automatically initialize at `pos = 0` and
     `liveScope = false` (`posAt_birth_no_feedback`, `liveScopeAt_birth_no_feedback`).
   - Lineage chains accumulate feedback hits (`posAt_lineage_chain_accumulates`), activating
     `liveScopeAt T g = true`, inducing `Weighting.IncreasingInOwn` via
     `Becoming.EndogenousOrder.ranksNet_increasingInOwn_of_bounds` with an explicit strict
     comparison (`liveScope_increasingInOwn_strict`), and pairing with `ProbeHeadroomCert` to
     certify `Becoming.Kernel.Modal.Gfp`, `Becoming.Viability.Kernel`, and a constructive
     infinite continuing `Becoming.Run`.
3. **Multi-Agent Split Dilution vs Joint-Interface Pooling (`split_dilution_vs_joint_pooling`):**
   - Two uncoupled agents each contributing `1 < 2` fail individually (`UncoupledAgentsFail`),
     while an explicit joint action with verified lower delivered-return transfer `1 + 1 = 2 ≥ 2`
     restores emergence AND obeys the pooled conservation upper bound
     `Becoming.Kernel.DissipativeOpen.Network.pooled_le`.
-/

namespace OpenCarrierEmergence

open Becoming
open Generative
open Becoming.Kernel.Modal
open Becoming.Kernel.DissipativeOpen

/-! ## 1. Structural Bounded-Window History Policies and Universal Lag-`< d` Lockstep Wall -/

/-- Truncate a most-recent-first history list to at most `n` recent entries. -/
def takePrefix {α : Type} : Nat → List α → List α
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, x :: xs => x :: takePrefix n xs

/-- `takePrefix n xs` always has length at most `n`. -/
theorem takePrefix_length_le {α : Type} :
    ∀ (n : Nat) (xs : List α), (takePrefix n xs).length ≤ n
  | 0, _ => Nat.zero_le 0
  | n + 1, [] => Nat.zero_le (n + 1)
  | n + 1, _ :: xs => Nat.succ_le_succ (takePrefix_length_le n xs)

/-- Agreement on the last `d` entries implies agreement on any shorter window `w ≤ d`. -/
theorem takePrefix_of_le_eq {α : Type} :
    ∀ {w d : Nat} {xs ys : List α}, w ≤ d → takePrefix d xs = takePrefix d ys →
      takePrefix w xs = takePrefix w ys
  | 0, _, _, _, _, _ => rfl
  | _ + 1, 0, _, _, hle, _ => absurd hle (Nat.not_succ_le_zero _)
  | _ + 1, _ + 1, [], [], _, _ => rfl
  | _ + 1, _ + 1, [], _ :: _, _, heq => nomatch heq
  | _ + 1, _ + 1, _ :: _, [], _, heq => nomatch heq
  | w + 1, d + 1, x :: xs, y :: ys, hle, heq => by
    have hxy : x = y := congrArg (fun l => match l with | a :: _ => a | [] => x) heq
    have htail : takePrefix d xs = takePrefix d ys :=
      congrArg (fun l => match l with | _ :: rest => rest | [] => []) heq
    change x :: takePrefix w xs = y :: takePrefix w ys
    exact congr (congrArg List.cons hxy) (takePrefix_of_le_eq (Nat.le_of_succ_le_succ hle) htail)

/-- Contrapositive: if two histories differ within lag `d + 1`, then every window `w ≥ d + 1`
preserves that distinction (`takePrefix w h₁ ≠ takePrefix w h₂`). -/
theorem takePrefix_ne_of_le {α : Type} {d w : Nat} {xs ys : List α}
    (hle : d + 1 ≤ w) (hne : takePrefix (d + 1) xs ≠ takePrefix (d + 1) ys) :
    takePrefix w xs ≠ takePrefix w ys :=
  fun hEq => hne (takePrefix_of_le_eq hle hEq)

/-- Prepend a fresh `(obs, act)` pair to a most-recent-first history. -/
def recordObsAct {Obs Act : Type} (hist : List (Obs × Act)) (o : Obs) (a : Act) :
    List (Obs × Act) :=
  (o, a) :: hist

set_option genInjectivity false in
/-- Structural bounded-window policy receiving ONLY the last `window` `(Obs × Act)` pairs. -/
structure HistoryPolicy (Obs Act : Type) (window : Nat) : Type where
  decide : List (Obs × Act) → Act

/-- Evaluate a `HistoryPolicy` strictly through its truncated `window`-length prefix. -/
def HistoryPolicy.choose {Obs Act : Type} {window : Nat}
    (π : HistoryPolicy Obs Act window) (hist : List (Obs × Act)) : Act :=
  π.decide (takePrefix window hist)

/-- A 1-step Markov policy is a `HistoryPolicy` with `window = 1`. -/
abbrev Markov1Policy (Obs Act : Type) : Type := HistoryPolicy Obs Act 1

/-- **Structural Lockstep Theorem:** any `HistoryPolicy` of window `w ≤ d` produces the identical
action on any two histories agreeing on their last `d` `(Obs × Act)` pairs. -/
theorem historyPolicy_lockstep {Obs Act : Type} {w d : Nat}
    (π : HistoryPolicy Obs Act w) (hle : w ≤ d) {h₁ h₂ : List (Obs × Act)}
    (hAgree : takePrefix d h₁ = takePrefix d h₂) :
    π.choose h₁ = π.choose h₂ :=
  congrArg π.decide (takePrefix_of_le_eq hle hAgree)

/-- **Universal Lag-`< d` Lockstep Obstruction:** if two legal histories agree on their last `d`
`(Obs × Act)` pairs yet require distinct actions `a₁ ≠ a₂`, NO `HistoryPolicy` with `w ≤ d`
succeeds on both. -/
theorem lag_window_lockstep_wall {Obs Act : Type} {w d : Nat}
    (π : HistoryPolicy Obs Act w) (hle : w ≤ d) {h₁ h₂ : List (Obs × Act)}
    (hAgree : takePrefix d h₁ = takePrefix d h₂) {a₁ a₂ : Act} (hne : a₁ ≠ a₂) :
    ¬ (π.choose h₁ = a₁ ∧ π.choose h₂ = a₂) :=
  fun ⟨h1, h2⟩ => hne ((h1.symm.trans (historyPolicy_lockstep π hle hAgree)).trans h2)

/-! ### Concrete `d = 2` Delayed-Return System (`(0, 0, 0)` vs `(1, 0, 0)`) -/

/-- Branch 0 of the concrete `d = 2` delayed-return system: chronological observations `(0, 0, 0)`
stored most-recent-first alongside the transit action `false`. -/
def delay2Branch0 : List (Nat × Bool) :=
  [(0, false), (0, false), (0, false)]

/-- Branch 1 of the concrete `d = 2` delayed-return system: chronological observations `(1, 0, 0)`
stored most-recent-first alongside the transit action `false`. -/
def delay2Branch1 : List (Nat × Bool) :=
  [(0, false), (0, false), (1, false)]

/-- On the `d = 2` delayed-return system, both branches share the exact last `2` `(Obs × Act)` pairs. -/
theorem delay2_branches_agree_two :
    takePrefix 2 delay2Branch0 = takePrefix 2 delay2Branch1 := rfl

/-- **Concrete `d = 2` Universal Lockstep Wall:** EVERY `HistoryPolicy Nat Bool w` with `w ≤ 2`
(including `Markov1Policy` at `w = 1`) chooses the identical action on `(0, 0, 0)` and `(1, 0, 0)`,
so it cannot output `false` on `(0, 0, 0)` and `true` on `(1, 0, 0)`. -/
theorem delay2_lockstep_wall {w : Nat} (hle : w ≤ 2) (π : HistoryPolicy Nat Bool w) :
    π.choose delay2Branch0 = π.choose delay2Branch1 ∧
    ¬ (π.choose delay2Branch0 = false ∧ π.choose delay2Branch1 = true) :=
  ⟨historyPolicy_lockstep π hle delay2_branches_agree_two,
   lag_window_lockstep_wall π hle delay2_branches_agree_two (fun h => Bool.noConfusion h)⟩

/-- Constructive decision rule inspecting the 3rd most-recent observation (`t = 0` at `t = 2`). -/
def delay3Decide : List (Nat × Bool) → Bool
  | [] => false
  | _ :: [] => false
  | _ :: _ :: [] => false
  | _ :: _ :: (o₀, _) :: _ =>
    match o₀ with
    | Nat.zero => false
    | Nat.succ n =>
      match n with
      | Nat.zero => true
      | Nat.succ _ => false

/-- Constructive `window = 3` policy resolving the `d = 2` delayed-return separation. -/
def delay3Policy : HistoryPolicy Nat Bool 3 := ⟨delay3Decide⟩

/-- The constructive `window = 3` policy succeeds on both `(0, 0, 0)` and `(1, 0, 0)`. -/
theorem delay3Policy_succeeds :
    delay3Policy.choose delay2Branch0 = false ∧
    delay3Policy.choose delay2Branch1 = true :=
  ⟨rfl, rfl⟩

/-! ## 2. Multi-Agent Open Systems, Score Update, Lineage Transport, and `IncreasingInOwn` -/

set_option genInjectivity false in
/-- Multi-agent open-carrier dynamical system with a finite `Distinct` agent roster, time-varying
`OpenCarrierWeb`, history-dependent observation and action maps, and measured vs baseline returns. -/
structure MultiAgentOpenSystem (Agent Obs Act : Type) (Form Cond : Nat → Type) : Type where
  agents : List Agent
  agentsDistinct : Distinct agents
  web : OpenCarrierWeb Form Cond
  obsAt : ∀ t, Agent → Form t → Obs
  actAt : Nat → Agent → List (Obs × Act) → Act
  measuredReturn : ∀ t, Form t → Nat
  baseReturn : ∀ t, Form t → Nat
  stepGain : Nat
  threshold : Nat

/-- Constructive `Bool` feedback pulse: `true` iff measured return at `(t + 1, g)` strictly
exceeds baseline return (subtraction-free via `Nat.blt`). -/
def measuredFeedback {Form : Nat → Type}
    (measured base : ∀ t, Form t → Nat) (t : Nat) (g : Form (t + 1)) : Bool :=
  Nat.blt (base (t + 1) g) (measured (t + 1) g)

/-- Measured joint return strictly exceeding baseline at `(t + 1, g)`. -/
def JointReturnAboveBase {Form : Nat → Type}
    (measured base : ∀ t, Form t → Nat) (t : Nat) (g : Form (t + 1)) : Prop :=
  base (t + 1) g < measured (t + 1) g

theorem measuredFeedback_true_iff {Form : Nat → Type}
    (measured base : ∀ t, Form t → Nat) (t : Nat) (g : Form (t + 1)) :
    measuredFeedback measured base t g = true ↔ JointReturnAboveBase measured base t g :=
  CoreHelpers.natBlt_true_iff

theorem measuredFeedback_false_iff {Form : Nat → Type}
    (measured base : ∀ t, Form t → Nat) (t : Nat) (g : Form (t + 1)) :
    measuredFeedback measured base t g = false ↔ measured (t + 1) g ≤ base (t + 1) g :=
  CoreHelpers.natBlt_false_iff

/-- **Deterministic Open Score-Update and Lineage-Transport Rule (`posAt`):**
At `t = 0`, starts at `initPos`. Across `t → t + 1`, transports parent scores from active parents
`O.parentsOf t g` via `CoreHelpers.foldNatMax` (so births with zero active parents automatically
transport `0` and merges inherit the maximum parent score) and adds `stepGain` when `feedback t g = true`. -/
def posAt {Form Cond : Nat → Type} (O : OpenCarrierWeb Form Cond)
    (initPos : Form 0 → Nat) (feedback : ∀ t, Form (t + 1) → Bool) (stepGain : Nat) :
    ∀ t, Form t → Nat
  | 0, f => initPos f
  | t + 1, g =>
    CoreHelpers.foldNatMax (O.parentsOf t g) (posAt O initPos feedback stepGain t) +
      cond (feedback t g) stepGain 0

/-- **Constructive Live-Scope Activation (`liveScopeAt`):** `true` iff `threshold < posAt`. -/
def liveScopeAt {Form Cond : Nat → Type} (O : OpenCarrierWeb Form Cond)
    (initPos : Form 0 → Nat) (feedback : ∀ t, Form (t + 1) → Bool) (stepGain threshold : Nat)
    (t : Nat) (f : Form t) : Bool :=
  Nat.blt threshold (posAt O initPos feedback stepGain t f)

theorem liveScopeAt_true_iff {Form Cond : Nat → Type} (O : OpenCarrierWeb Form Cond)
    (initPos : Form 0 → Nat) (feedback : ∀ t, Form (t + 1) → Bool) (stepGain threshold : Nat)
    (t : Nat) (f : Form t) :
    liveScopeAt O initPos feedback stepGain threshold t f = true ↔
      threshold < posAt O initPos feedback stepGain t f :=
  CoreHelpers.natBlt_true_iff

/-- A birth with zero active parents and no feedback initializes at `posAt = 0`. -/
theorem posAt_birth_no_feedback {Form Cond : Nat → Type} (O : OpenCarrierWeb Form Cond)
    (initPos : Form 0 → Nat) (feedback : ∀ t, Form (t + 1) → Bool) (stepGain : Nat)
    {t : Nat} {g : Form (t + 1)} (hBirth : O.IsBirth t g) (hNoFb : feedback t g = false) :
    posAt O initPos feedback stepGain (t + 1) g = 0 := by
  show CoreHelpers.foldNatMax (O.parentsOf t g) (posAt O initPos feedback stepGain t) +
      cond (feedback t g) stepGain 0 = 0
  rw [hBirth.2, hNoFb]
  rfl

/-- A birth with zero active parents and no feedback initializes with `liveScopeAt = false`. -/
theorem liveScopeAt_birth_no_feedback {Form Cond : Nat → Type} (O : OpenCarrierWeb Form Cond)
    (initPos : Form 0 → Nat) (feedback : ∀ t, Form (t + 1) → Bool) (stepGain threshold : Nat)
    {t : Nat} {g : Form (t + 1)} (hBirth : O.IsBirth t g) (hNoFb : feedback t g = false) :
    liveScopeAt O initPos feedback stepGain threshold (t + 1) g = false := by
  unfold liveScopeAt
  rw [posAt_birth_no_feedback O initPos feedback stepGain hBirth hNoFb]
  exact CoreHelpers.natBlt_false_iff.mpr (Nat.zero_le threshold)

/-- Lineage transport is monotone along any active parent-child link. -/
theorem posAt_parent_le {Form Cond : Nat → Type} (O : OpenCarrierWeb Form Cond)
    (initPos : Form 0 → Nat) (feedback : ∀ t, Form (t + 1) → Bool) (stepGain : Nat)
    {t : Nat} {f : Form t} {g : Form (t + 1)}
    (hAct : O.Active t f) (hLin : O.lineage t f g = true) :
    posAt O initPos feedback stepGain t f ≤ posAt O initPos feedback stepGain (t + 1) g :=
  Nat.le_trans
    (CoreHelpers.le_foldNatMax_of_mem ((O.mem_parentsOf_iff t f g).mpr ⟨hAct, hLin⟩))
    (Nat.le_add_right _ _)

/-- Under a merge `f₁, f₂ → g`, the merged child dominates the maximum of both parents' scores. -/
theorem posAt_merge_ge_max {Form Cond : Nat → Type} (O : OpenCarrierWeb Form Cond)
    (initPos : Form 0 → Nat) (feedback : ∀ t, Form (t + 1) → Bool) (stepGain : Nat)
    {t : Nat} {f₁ f₂ : Form t} {g : Form (t + 1)} (hMerge : O.IsMerge t f₁ f₂ g) :
    CoreHelpers.natMax (posAt O initPos feedback stepGain t f₁)
      (posAt O initPos feedback stepGain t f₂) ≤
      posAt O initPos feedback stepGain (t + 1) g :=
  Nat.le_trans (hMerge.natMax_le_parents (posAt O initPos feedback stepGain t))
    (Nat.le_add_right _ _)

/-- A positive feedback hit increments the score by at least `stepGain` above every active parent. -/
theorem posAt_ge_stepGain_of_feedback {Form Cond : Nat → Type} (O : OpenCarrierWeb Form Cond)
    (initPos : Form 0 → Nat) (feedback : ∀ t, Form (t + 1) → Bool) (stepGain : Nat)
    {t : Nat} {g : Form (t + 1)} (hFb : feedback t g = true) :
    stepGain ≤ posAt O initPos feedback stepGain (t + 1) g := by
  show stepGain ≤ CoreHelpers.foldNatMax (O.parentsOf t g) (posAt O initPos feedback stepGain t) +
      cond (feedback t g) stepGain 0
  rw [hFb]
  exact Nat.le_add_left stepGain _

/-- Helper: `cond b stepGain 0 = stepGain * cond b 1 0` (0-axiom). -/
theorem cond_eq_mul_cond_one (stepGain : Nat) :
    ∀ b : Bool, cond b stepGain 0 = stepGain * cond b 1 0
  | true => (Nat.mul_one stepGain).symm
  | false => (Nat.mul_zero stepGain).symm

/-- Number of feedback hits along an active lineage chain `c : ∀ k, Form (t₀ + k)` over `k` steps. -/
def chainHitCount {Form : Nat → Type} (t₀ : Nat) (c : ∀ k, Form (t₀ + k))
    (feedback : ∀ t, Form (t + 1) → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => chainHitCount t₀ c feedback k + cond (feedback (t₀ + k) (c (k + 1))) 1 0

/-- **Multi-step lineage accumulation:** along any active lineage chain `c`, score accumulates at
least `posAt t₀ (c 0) + stepGain * chainHitCount k`. -/
theorem posAt_lineage_chain_accumulates {Form Cond : Nat → Type} (O : OpenCarrierWeb Form Cond)
    (initPos : Form 0 → Nat) (feedback : ∀ t, Form (t + 1) → Bool) (stepGain : Nat)
    (t₀ : Nat) (c : ∀ k, Form (t₀ + k))
    (hChain : ∀ k, O.Active (t₀ + k) (c k) ∧ O.lineage (t₀ + k) (c k) (c (k + 1)) = true) :
    ∀ k : Nat,
      posAt O initPos feedback stepGain t₀ (c 0) + stepGain * chainHitCount t₀ c feedback k ≤
        posAt O initPos feedback stepGain (t₀ + k) (c k)
  | 0 => Nat.le_of_eq (Nat.add_zero _)
  | k + 1 => by
    have ih := posAt_lineage_chain_accumulates O initPos feedback stepGain t₀ c hChain k
    have hPar : posAt O initPos feedback stepGain (t₀ + k) (c k) ≤
        CoreHelpers.foldNatMax (O.parentsOf (t₀ + k) (c (k + 1)))
          (posAt O initPos feedback stepGain (t₀ + k)) :=
      CoreHelpers.le_foldNatMax_of_mem
        ((O.mem_parentsOf_iff (t₀ + k) (c k) (c (k + 1))).mpr (hChain k))
    have hStep :
        (posAt O initPos feedback stepGain t₀ (c 0) + stepGain * chainHitCount t₀ c feedback k) +
          cond (feedback (t₀ + k) (c (k + 1))) stepGain 0 ≤
        posAt O initPos feedback stepGain (t₀ + (k + 1)) (c (k + 1)) :=
      Nat.add_le_add_right (Nat.le_trans ih hPar) _
    have hEq :
        posAt O initPos feedback stepGain t₀ (c 0) +
          stepGain * chainHitCount t₀ c feedback (k + 1) =
        (posAt O initPos feedback stepGain t₀ (c 0) + stepGain * chainHitCount t₀ c feedback k) +
          cond (feedback (t₀ + k) (c (k + 1))) stepGain 0 := by
      show posAt O initPos feedback stepGain t₀ (c 0) +
          stepGain * (chainHitCount t₀ c feedback k + cond (feedback (t₀ + k) (c (k + 1))) 1 0) = _
      rw [CoreHelpers.mul_add_nat, ← Nat.add_assoc, ← cond_eq_mul_cond_one stepGain]
    exact Eq.subst (motive := fun z => z ≤ posAt O initPos feedback stepGain (t₀ + (k + 1)) (c (k + 1)))
      hEq.symm hStep

/-- **Single decisive return activation:** if `JointReturnAboveBase measured base t g` holds and
`threshold < stepGain`, then `liveScopeAt ... (t + 1) g = true`. -/
theorem liveScopeAt_of_jointReturn {Form Cond : Nat → Type} (O : OpenCarrierWeb Form Cond)
    (initPos : Form 0 → Nat) (measured base : ∀ t, Form t → Nat)
    {stepGain threshold t : Nat} {g : Form (t + 1)}
    (hRet : JointReturnAboveBase measured base t g) (hThresh : threshold < stepGain) :
    liveScopeAt O initPos (measuredFeedback measured base) stepGain threshold (t + 1) g = true := by
  apply (liveScopeAt_true_iff O initPos (measuredFeedback measured base) stepGain threshold (t + 1) g).mpr
  have hFb : measuredFeedback measured base t g = true :=
    (measuredFeedback_true_iff measured base t g).mpr hRet
  exact Nat.lt_of_lt_of_le hThresh (posAt_ge_stepGain_of_feedback O initPos _ stepGain hFb)

/-- **Non-vacuous `Weighting.IncreasingInOwn` induction on active slices:**
Whenever `base x ≤ threshold` on `liveScopeAt`-active formations and `base y ≤ posAt` off-scope,
`Weighting.ranksNet (O.activeList T) (posAt ...) base` satisfies `Weighting.IncreasingInOwn`;
furthermore, any active formation `g` with `liveScopeAt = true` witnesses a strict comparison
between `fun _ => true` and `fun _ => false`. -/
theorem liveScope_increasingInOwn_strict {Form Cond : Nat → Type} (O : OpenCarrierWeb Form Cond)
    (initPos : Form 0 → Nat) (feedback : ∀ t, Form (t + 1) → Bool)
    (stepGain threshold T : Nat) (base : Form T → Nat)
    (hBaseOwn : ∀ x, x ∈ O.activeList T →
      liveScopeAt O initPos feedback stepGain threshold T x = true → base x ≤ threshold)
    (hBaseOff : ∀ y, y ∈ O.activeList T →
      liveScopeAt O initPos feedback stepGain threshold T y = false →
        base y ≤ posAt O initPos feedback stepGain T y)
    {g : Form T} (hgAct : O.Active T g)
    (hgLive : liveScopeAt O initPos feedback stepGain threshold T g = true) :
    Weighting.IncreasingInOwn (O.activeList T)
      (liveScopeAt O initPos feedback stepGain threshold T)
      (Weighting.ranksNet (O.activeList T) (posAt O initPos feedback stepGain T) base) ∧
    Weighting.WidensOn (O.activeList T) (fun _ => true) (fun _ => false) ∧
    Weighting.AddsOwn (O.activeList T)
      (liveScopeAt O initPos feedback stepGain threshold T) (fun _ => true) (fun _ => false) ∧
    Weighting.ranksNet (O.activeList T) (posAt O initPos feedback stepGain T) base
      (fun _ => false) (fun _ => true) := by
  have hInc :
      Weighting.IncreasingInOwn (O.activeList T)
        (liveScopeAt O initPos feedback stepGain threshold T)
        (Weighting.ranksNet (O.activeList T) (posAt O initPos feedback stepGain T) base) :=
    EndogenousOrder.ranksNet_increasingInOwn_of_bounds
      (fun x hx hLive =>
        Nat.lt_of_le_of_lt (hBaseOwn x hx hLive)
          ((liveScopeAt_true_iff O initPos feedback stepGain threshold T x).mp hLive))
      hBaseOff
  have hWid : Weighting.WidensOn (O.activeList T) (fun _ => true) (fun _ => false) :=
    ⟨fun _ _ h => Bool.noConfusion h, ⟨g, hgAct, rfl, rfl⟩⟩
  have hAdds : Weighting.AddsOwn (O.activeList T)
      (liveScopeAt O initPos feedback stepGain threshold T) (fun _ => true) (fun _ => false) :=
    ⟨g, hgAct, hgLive, rfl, rfl⟩
  exact ⟨hInc, hWid, hAdds, hInc (fun _ => true) (fun _ => false) hWid hAdds⟩

/-! ## 3. All-Prefix `ProbeHeadroom` Certifying `Modal.Gfp`, `Viability.Kernel`, and Continuing `Run` -/

set_option genInjectivity false in
/-- Constructive all-prefix probe-headroom certificate: a non-deadlocked post-fixed safe band
`band ⊆ Safe` closed under every admissible step of `P`, together with a constructive continuation
selector `(nextAct, nextState)` producing an infinite run without `Classical.choice`. -/
structure ProbeHeadroomCert {State Act : Type}
    (P : Process State Act) (Safe : State → Prop) : Type where
  band : State → Prop
  within : ∀ s, band s → Safe s
  preserved : ∀ s a s', P.step s a s' → band s → band s'
  nextAct : State → Act
  nextState : State → State
  stepValid : ∀ s, band s → P.step s (nextAct s) (nextState s)

/-- Constructive trajectory states generated by `ProbeHeadroomCert.nextState`. -/
def ProbeHeadroomCert.runState {State Act : Type} {P : Process State Act} {Safe : State → Prop}
    (C : ProbeHeadroomCert P Safe) (s₀ : State) : Nat → State
  | 0 => s₀
  | n + 1 => C.nextState (C.runState s₀ n)

/-- Constructive trajectory actions generated by `ProbeHeadroomCert.nextAct`. -/
def ProbeHeadroomCert.runAct {State Act : Type} {P : Process State Act} {Safe : State → Prop}
    (C : ProbeHeadroomCert P Safe) (s₀ : State) (n : Nat) : Act :=
  C.nextAct (C.runState s₀ n)

/-- Every state of the constructive trajectory remains in `C.band`. -/
theorem ProbeHeadroomCert.runState_in_band {State Act : Type} {P : Process State Act}
    {Safe : State → Prop} (C : ProbeHeadroomCert P Safe) {s₀ : State} (hs₀ : C.band s₀) :
    ∀ n : Nat, C.band (C.runState s₀ n)
  | 0 => hs₀
  | n + 1 => C.preserved _ _ _ (C.stepValid _ (C.runState_in_band hs₀ n)) (C.runState_in_band hs₀ n)

/-- Constructive infinite continuing `Becoming.Run P` starting at `s₀`. -/
def ProbeHeadroomCert.continuingRun {State Act : Type} {P : Process State Act}
    {Safe : State → Prop} (C : ProbeHeadroomCert P Safe) {s₀ : State} (hs₀ : C.band s₀) :
    Run P where
  state := C.runState s₀
  act := C.runAct s₀
  step n := C.stepValid (C.runState s₀ n) (C.runState_in_band hs₀ n)

/-- `C.band` is a `Modal.PostFixed` invariant for `guardBoxOp (procStepRel P) Safe`. -/
theorem ProbeHeadroomCert.postFixed {State Act : Type} {P : Process State Act}
    {Safe : State → Prop} (C : ProbeHeadroomCert P Safe) :
    PostFixed (guardBoxOp (procStepRel P) Safe) C.band :=
  (postFixed_guardBoxOp_iff (procStepRel P) Safe C.band).mpr
    ⟨C.within, closed_iff_process_invariant.mpr C.preserved⟩

/-- **`ProbeHeadroomCert` certifies `Modal.Gfp`, `Viability.Kernel`, and an eternal safe `Run`.** -/
theorem ProbeHeadroomCert.certifies_gfp_and_run {State Act : Type} {P : Process State Act}
    {Safe : State → Prop} (C : ProbeHeadroomCert P Safe) {s₀ : State} (hs₀ : C.band s₀) :
    PostFixed (guardBoxOp (procStepRel P) Safe) C.band ∧
    Gfp (guardBoxOp (procStepRel P) Safe) s₀ ∧
    Viability.Kernel P Safe s₀ ∧
    ∃ r : Run P, r.state 0 = s₀ ∧ ∀ n, Safe (r.state n) := by
  have hPost := C.postFixed
  have hGfp : Gfp (guardBoxOp (procStepRel P) Safe) s₀ := gfp_greatest hPost s₀ hs₀
  have hKern : Viability.Kernel P Safe s₀ := Viability.kernel_iff_gfp.mpr hGfp
  exact ⟨hPost, hGfp, hKern, ⟨C.continuingRun hs₀, rfl, fun n => hKern.run (C.continuingRun hs₀) n⟩⟩

/-! ## 4. Multi-Agent Split Dilution (`1 < 2`) vs Joint-Interface Pooling (`1 + 1 = 2`) -/

/-- Sum over `[false, true]` on `natOrderedScale` equals `f false + f true`. -/
theorem natOrderedScale_sum_pair (f : Bool → Nat) :
    natOrderedScale.sum [false, true] f = f false + f true :=
  congrArg (f false + ·) (Nat.add_zero (f true))

/-- Uncoupled agents fail individually when each individual contribution lies strictly below `τ`. -/
def UncoupledAgentsFail (c₁ c₂ τ : Nat) : Prop :=
  c₁ < τ ∧ c₂ < τ ∧ Nat.ble τ c₁ = false ∧ Nat.ble τ c₂ = false

/-- **General Split-Dilution vs Joint-Interface Pooling Theorem (`split_dilution_vs_joint_pooling`):**
When two uncoupled agents have individual contributions `c₁ < τ` and `c₂ < τ` yet `τ ≤ c₁ + c₂`,
an explicit joint step on a 2-node dissipative `Network` with verified lower delivered-return
transfer (`c₁ ≤ outRate false`, `c₂ ≤ outRate true`, `outRate false + outRate true ≤ deliveredJoint`)
crosses threshold `τ` (`Nat.ble τ deliveredJoint = true`) while respecting the pooled conservation
upper bound `Becoming.Kernel.DissipativeOpen.Network.pooled_le`. -/
theorem split_dilution_vs_joint_pooling {X U : Type}
    (N : Network Nat natOrderedScale Bool X U) (hNodes : N.nodes = [false, true])
    {c₁ c₂ τ deliveredJoint : Nat}
    (hFail₁ : c₁ < τ) (hFail₂ : c₂ < τ) (hJointSum : τ ≤ c₁ + c₂)
    {x x' : X} {u : U} (hStep : N.step x u x')
    (hLow₁ : c₁ ≤ N.outRate false x u) (hLow₂ : c₂ ≤ N.outRate true x u)
    (hTransfer : N.outRate false x u + N.outRate true x u ≤ deliveredJoint) :
    UncoupledAgentsFail c₁ c₂ τ ∧
    (τ ≤ deliveredJoint ∧ Nat.ble τ deliveredJoint = true) ∧
    (N.storage false x' + N.storage true x') +
      (N.outRate false x u + N.outRate true x u) ≤
      (N.storage false x + N.storage true x) +
      (N.inRate false x u + N.inRate true x u) := by
  have hUnc : UncoupledAgentsFail c₁ c₂ τ :=
    ⟨hFail₁, hFail₂, (CoreHelpers.natBle_false_iff τ c₁).mpr hFail₁,
     (CoreHelpers.natBle_false_iff τ c₂).mpr hFail₂⟩
  have hDel : τ ≤ deliveredJoint :=
    Nat.le_trans hJointSum (Nat.le_trans (Nat.add_le_add hLow₁ hLow₂) hTransfer)
  have hPool := N.pooled_le natOrderedScale_interchange hStep
  rw [hNodes] at hPool
  rw [natOrderedScale_sum_pair, natOrderedScale_sum_pair,
      natOrderedScale_sum_pair, natOrderedScale_sum_pair] at hPool
  exact ⟨hUnc, ⟨hDel, (CoreHelpers.natBle_true_iff τ deliveredJoint).mpr hDel⟩, hPool⟩

/-- Concrete 2-agent dissipative open network: each agent can hold (`false`, rate `0`) or
contribute `1` unit (`true`, `inRate = 1`, `outRate = 1`). -/
def twoAgentPoolNetwork : Network Nat natOrderedScale Bool (Nat × Nat) (Bool × Bool) where
  nodes := [false, true]
  step p u p' :=
    (p'.1 + cond u.1 1 0 ≤ p.1 + cond u.1 1 0) ∧
    (p'.2 + cond u.2 1 0 ≤ p.2 + cond u.2 1 0)
  storage b p := match b with
    | false => p.1
    | true => p.2
  inRate b _ u := match b with
    | false => cond u.1 1 0
    | true => cond u.2 1 0
  outRate b _ u := match b with
    | false => cond u.1 1 0
    | true => cond u.2 1 0
  dissipative b _ _ _ _ hStep := match b with
    | false => hStep.1
    | true => hStep.2

/-- **Concrete `1 < 2` vs `1 + 1 = 2` Split-Dilution / Joint-Pooling Instantiation:**
At threshold `2`, neither uncoupled agent (`1`) activates, while joint action `(true, true)`
delivers `1 + 1 = 2 ≥ 2` and obeys `Network.pooled_le`. -/
theorem twoAgentPool_split_vs_joint (r₁ r₂ : Nat) :
    UncoupledAgentsFail 1 1 2 ∧
    (2 ≤ twoAgentPoolNetwork.outRate false (r₁, r₂) (true, true) +
         twoAgentPoolNetwork.outRate true (r₁, r₂) (true, true) ∧
     Nat.ble 2 (twoAgentPoolNetwork.outRate false (r₁, r₂) (true, true) +
         twoAgentPoolNetwork.outRate true (r₁, r₂) (true, true)) = true) ∧
    ((r₁ + r₂) + (1 + 1) ≤ (r₁ + r₂) + (1 + 1)) :=
  split_dilution_vs_joint_pooling twoAgentPoolNetwork rfl
    (Nat.lt_succ_self 1) (Nat.lt_succ_self 1) (Nat.le_refl 2)
    (x := (r₁, r₂)) (x' := (r₁, r₂)) (u := (true, true))
    ⟨Nat.le_refl _, Nat.le_refl _⟩
    (Nat.le_refl 1) (Nat.le_refl 1) (Nat.le_refl 2)

/-! ## 5. Flagship Pillar B Theorem (`nonMarkov_open_scope_emergence_and_obstructions`) -/

/-- **Pillar B Flagship Theorem (`nonMarkov_open_scope_emergence_and_obstructions`, `0` axioms):**
Combines all three non-Markov open-scope pillars:
1. **Sufficiency:** for `window ≥ d + 1` with a constructive policy distinguishing the delayed
   branch (`hPolicySep`), all-prefix `ProbeHeadroomCert` (`C`, `hs₀`), and measured
   `JointReturnAboveBase` exceeding threshold (`threshold < stepGain`), the score-update rule
   activates `liveScopeAt (t + 1) g = true`, induces `Weighting.IncreasingInOwn` with a strict
   non-vacuous comparison, AND certifies `Modal.Gfp`, `Viability.Kernel`, and an infinite safe `Run`.
2. **Universal lag-`< d` lockstep wall:** on the concrete `d = 2` delayed-return system
   `(0, 0, 0)` vs `(1, 0, 0)`, EVERY `HistoryPolicy Nat Bool w` with `w ≤ 2` makes the identical
   action (failing on at least one branch), whereas `delay3Policy` (`window = 3`) succeeds.
3. **Multi-agent split dilution vs joint-interface pooling:** two uncoupled agents (`1 < 2`) fail
   individually, while joint pooling (`1 + 1 = 2 ≥ 2`) with lower delivered-return transfer restores
   emergence and respects `Becoming.Kernel.DissipativeOpen.Network.pooled_le`. -/
theorem nonMarkov_open_scope_emergence_and_obstructions
    {Agent Obs Act State PAct : Type} {Form Cond : Nat → Type}
    (sys : MultiAgentOpenSystem Agent Obs Act Form Cond)
    (initPos : Form 0 → Nat)
    {d w : Nat} (hWin : d + 1 ≤ w)
    (π : HistoryPolicy Obs Act w) {hLo hHi : List (Obs × Act)}
    (hLagDiff : takePrefix (d + 1) hLo ≠ takePrefix (d + 1) hHi)
    (hDecideSep : takePrefix w hLo ≠ takePrefix w hHi → π.choose hLo ≠ π.choose hHi)
    {t : Nat} {g : Form (t + 1)} (hgAct : sys.web.Active (t + 1) g)
    (hRetOfSep : π.choose hLo ≠ π.choose hHi →
      JointReturnAboveBase sys.measuredReturn sys.baseReturn t g)
    (hThresh : sys.threshold < sys.stepGain)
    {P : Process State PAct} {Safe : State → Prop}
    (C : ProbeHeadroomCert P Safe) {s₀ : State} (hs₀ : C.band s₀) :
    (takePrefix w hLo ≠ takePrefix w hHi ∧
      π.choose hLo ≠ π.choose hHi ∧
      liveScopeAt sys.web initPos (measuredFeedback sys.measuredReturn sys.baseReturn)
        sys.stepGain sys.threshold (t + 1) g = true ∧
      Weighting.IncreasingInOwn (sys.web.activeList (t + 1))
        (liveScopeAt sys.web initPos (measuredFeedback sys.measuredReturn sys.baseReturn)
          sys.stepGain sys.threshold (t + 1))
        (Weighting.ranksNet (sys.web.activeList (t + 1))
          (posAt sys.web initPos (measuredFeedback sys.measuredReturn sys.baseReturn)
            sys.stepGain (t + 1))
          (fun _ => 0)) ∧
      Weighting.ranksNet (sys.web.activeList (t + 1))
        (posAt sys.web initPos (measuredFeedback sys.measuredReturn sys.baseReturn)
          sys.stepGain (t + 1))
        (fun _ => 0)
        (fun _ => false) (fun _ => true) ∧
      PostFixed (guardBoxOp (procStepRel P) Safe) C.band ∧
      Gfp (guardBoxOp (procStepRel P) Safe) s₀ ∧
      Viability.Kernel P Safe s₀ ∧
      ∃ r : Run P, r.state 0 = s₀ ∧ ∀ n, Safe (r.state n)) ∧
    ((∀ (w' : Nat), w' ≤ 2 → ∀ (π' : HistoryPolicy Nat Bool w'),
        π'.choose delay2Branch0 = π'.choose delay2Branch1 ∧
        ¬ (π'.choose delay2Branch0 = false ∧ π'.choose delay2Branch1 = true)) ∧
      (delay3Policy.choose delay2Branch0 = false ∧ delay3Policy.choose delay2Branch1 = true)) ∧
    (∀ r₁ r₂ : Nat,
      UncoupledAgentsFail 1 1 2 ∧
      (2 ≤ twoAgentPoolNetwork.outRate false (r₁, r₂) (true, true) +
           twoAgentPoolNetwork.outRate true (r₁, r₂) (true, true) ∧
       Nat.ble 2 (twoAgentPoolNetwork.outRate false (r₁, r₂) (true, true) +
           twoAgentPoolNetwork.outRate true (r₁, r₂) (true, true)) = true) ∧
      ((r₁ + r₂) + (1 + 1) ≤ (r₁ + r₂) + (1 + 1))) := by
  have hWinNe : takePrefix w hLo ≠ takePrefix w hHi := takePrefix_ne_of_le hWin hLagDiff
  have hPolicySep : π.choose hLo ≠ π.choose hHi := hDecideSep hWinNe
  have hRet : JointReturnAboveBase sys.measuredReturn sys.baseReturn t g := hRetOfSep hPolicySep
  have hLive :
      liveScopeAt sys.web initPos (measuredFeedback sys.measuredReturn sys.baseReturn)
        sys.stepGain sys.threshold (t + 1) g = true :=
    liveScopeAt_of_jointReturn sys.web initPos sys.measuredReturn sys.baseReturn hRet hThresh
  have hIncPack :=
    liveScope_increasingInOwn_strict sys.web initPos
      (measuredFeedback sys.measuredReturn sys.baseReturn) sys.stepGain sys.threshold (t + 1)
      (fun _ => 0) (fun _ _ _ => Nat.zero_le _) (fun _ _ _ => Nat.zero_le _) hgAct hLive
  have hGfpPack := C.certifies_gfp_and_run hs₀
  exact ⟨⟨hWinNe, hPolicySep, hLive, hIncPack.1, hIncPack.2.2.2,
          hGfpPack.1, hGfpPack.2.1, hGfpPack.2.2.1, hGfpPack.2.2.2⟩,
         ⟨fun _ hle π' => delay2_lockstep_wall hle π', delay3Policy_succeeds⟩,
         fun r₁ r₂ => twoAgentPool_split_vs_joint r₁ r₂⟩

end OpenCarrierEmergence
