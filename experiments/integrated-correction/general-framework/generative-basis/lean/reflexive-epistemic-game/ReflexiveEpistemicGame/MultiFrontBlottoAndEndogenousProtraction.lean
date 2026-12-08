import Becoming.Prelude
import Becoming.CoreHelpers
import Becoming.Kernel.Modal
import Becoming.Viability
import Becoming.DeadlineCore
import Becoming.FinitePrefixFirewall
import Becoming.RelativePosition

/-!
# Multi-Front Colonel Blotto, Endogenous Protracted War, On Practice Loop, and Two-Factor Qualitative Antagonism (`ReflexiveEpistemicGame.MultiFrontBlottoAndEndogenousProtraction`)

Row `SD2`, Layer `L1` (`0`-axiom `Init`-only, zero `Mathlib`, zero `UniversalKernel`,
zero `QuantumOperatorLayer`).

Deepens `AsymmetricAttritionAndReversal` (`SD1`) across four mechanisms in pure `Init`-only
constructive Lean:
1. **True Multi-Front Discrete Colonel Blotto Majority & Mobile-Reserve Counter-Wall:**
   - `blotto_majority_win_with_global_inferiority`: over `2 * m + 1` fronts (`List Nat`), a
     globally weaker attacker (`total atk < total defn`, e.g., `(m + 1) * v < (2 * m + 1) * u` with
     `u < v`) concentrating on `m + 1` fronts wins strict majority (`m + 1` fronts,
     `2 * m + 1 < 2 * wins`) against uniform dispersion.
   - `mobile_reserve_blocks_blotto_concentration_wall`: using `Becoming.RelativePosition.least_not_ahead`,
     proves that for ANY attacker allocation `atk` of length `2 * m + 1` and ANY reactive mobile
     reserve `R` satisfying `(m + 1) * total atk id ≤ (2 * m + 1) * R` (in particular any `R`
     matching or exceeding uniform total force `(2 * m + 1) * u > total atk id`), there exists a
     reserve deployment holding `m + 1` fronts and blocking attacker majority (`2 * wins < 2 * m + 1`).
2. **Endogenous Space–Logistics–Organization Protracted War & Two-Level Coupling ("战略持久 × 战役速决"):**
   - Derives constant-rate decomposed net attrition from fixed `occupiedDepth * frictionPerDepth`
     (logistic stretch), `campaignStrikeGain` (locally superior quick campaign strikes),
     `enemyHomeSupply`, and `baseMobilization - (regularWear + campaignWear)` (nonlinear
     state-coupled depth dynamics are studied empirically in `C6b` of `sim_sd2.py`).
   - `logistic_overextension_flips_principal_aspect_iff`: exact `Nat` characterization of when
     cumulative endogenous logistic stretch + campaign strikes reverse initial inferiority.
   - `two_level_protraction_endogenous_reversal`: proves `Viability.Kernel`, `Modal.Closed`, and
     3-stage progression (`.strategicDefense → .strategicStalemate → .strategicCounteroffensive`).
   - `capitulation_zero_resistance_collapses_wall`: passive zero-resistance capitulation collapses
     below `viabilityFloor` in finite steps (`¬ Viability.Kernel`) via `DeadlineCore`.
3. **《实践论》 Active-Intervention Practice Loop (`Becoming.Kernel.Modal` + `Becoming.FinitePrefixFirewall`):**
   - `passive_theory_blind_to_practice_split`: `FiberSplit` along passive observation refutes
     passive certificates, decoders, and boolean policies.
   - `active_practice_probe_reduces_model_error`: active practice probe both refines passive
     observation (`widening_refines_separates`) and strictly reduces `modelError` under
     directional residual-sign probe feedback until convergence (`0` error; state-coupled noisy
     Bayesian practice probing is simulated in `C6c` of `sim_sd2.py`).
   - `finite_practice_cycles_never_certify_final_truth`: `验 ⊭` via `FinitePrefixFirewall`.
4. **Two-Factor Qualitative Contradiction Antagonism:**
   - `qualitative_contradiction_antagonism_iff`: constructive static classification equivalence
     between `(CoreSurvivalIncompatible ∨ ErrorCorrectionClosed)` and
     `¬ (CoreSurvivalCompatible ∧ ErrorCorrectionOpen)`, paired dynamically with
     `two_level_protraction_endogenous_reversal` and
     `EndogenousVictorSelectionAndSpineBridge.endogenous_dragon_capture_from_survival_selection`.
     `CoreSurvivalIncompatible ∨ ErrorCorrectionClosed` and `¬ (CoreSurvivalCompatible ∧ ErrorCorrectionOpen)`.

## Limitations & Failure Walls (Rule 2)
- Theorems hold strictly inside discrete `Init`-only `List Nat`, transition, and observation models;
  empirical correspondence to historical military campaigns, political alliances, or real-world
  epistemic loops is not established inside the formalism (`验 ⊭`, `独 ⊭`).
-/

set_option genInjectivity false
set_option genSizeOfSpec false

namespace ReflexiveEpistemicGame.MultiFrontBlottoAndEndogenousProtraction

open Becoming
open Generative
open Becoming.Kernel.Modal
open Becoming.FinitePrefixFirewall
open Becoming.RelativePosition

/-! ## Shared `0`-Axiom `Nat` Arithmetic Helpers -/

theorem blotto_mul_add (a b c : Nat) : a * (b + c) = a * b + a * c := by
  rw [Nat.mul_comm a (b + c), add_mul_split b c a, Nat.mul_comm b a, Nat.mul_comm c a]

theorem blotto_mul_le_mul_left (a b c : Nat) (h : b ≤ c) : a * b ≤ a * c := by
  induction a with
  | zero => rw [Nat.zero_mul, Nat.zero_mul]; exact Nat.le_refl 0
  | succ k ih =>
    rw [Nat.succ_mul, Nat.succ_mul]
    exact Nat.add_le_add ih h

theorem blotto_mul_le_mul_right (a b c : Nat) (h : a ≤ b) : a * c ≤ b * c := by
  rw [Nat.mul_comm a c, Nat.mul_comm b c]
  exact blotto_mul_le_mul_left c a b h

theorem blotto_le_of_mul_le_mul_left {a b c : Nat} (ha : 0 < a) (h : a * b ≤ a * c) : b ≤ c := by
  match Nat.lt_or_ge c b with
  | .inr hGe => exact hGe
  | .inl hLt =>
    exfalso
    have hStep : a * c + a ≤ a * b := by
      have hMul := blotto_mul_le_mul_left a (c + 1) b hLt
      rw [blotto_mul_add, Nat.mul_one] at hMul
      exact hMul
    have hStrict : a * c < a * b := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right ha) hStep
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hStrict h)

/-! ## 1. Multi-Front Discrete Colonel Blotto Majority & Mobile-Reserve Counter-Wall -/

/-- Number of fronts strictly won by attacker `atk` against defender `defn` (`defn_i < atk_i`). -/
def countFrontWins : List Nat → List Nat → Nat
  | [], _ => 0
  | _, [] => 0
  | a :: as, d :: ds => (if d < a then 1 else 0) + countFrontWins as ds

/-- Number of fronts held/blocked by defender `defn` against attacker `atk` (`atk_i ≤ defn_i`). -/
def countFrontBlocked : List Nat → List Nat → Nat
  | [], _ => 0
  | _, [] => 0
  | a :: as, d :: ds => (if a ≤ d then 1 else 0) + countFrontBlocked as ds

theorem countFrontWins_add_blocked :
    ∀ (as ds : List Nat), as.length = ds.length →
      countFrontWins as ds + countFrontBlocked as ds = as.length
  | [], [], _ => rfl
  | [], _ :: _, h => absurd h (Nat.noConfusion)
  | _ :: _, [], h => absurd h (Nat.noConfusion)
  | a :: as, d :: ds, hLen => by
    have hTail : as.length = ds.length := Nat.succ.inj hLen
    have ih := countFrontWins_add_blocked as ds hTail
    show ((if d < a then 1 else 0) + countFrontWins as ds) +
        ((if a ≤ d then 1 else 0) + countFrontBlocked as ds) = as.length + 1
    match Nat.lt_or_ge d a with
    | .inl hWin =>
      have hNotBlk : ¬ a ≤ d := Nat.not_le_of_gt hWin
      rw [if_pos hWin, if_neg hNotBlk, Nat.zero_add, Nat.add_comm 1 (countFrontWins as ds),
        Nat.add_assoc, Nat.add_comm 1 (countFrontBlocked as ds), ← Nat.add_assoc, ih]
    | .inr hBlk =>
      have hNotWin : ¬ d < a := Nat.not_lt_of_ge hBlk
      rw [if_neg hNotWin, if_pos hBlk, Nat.zero_add]
      rw [Nat.add_comm 1 (countFrontBlocked as ds), ← Nat.add_assoc, ih]

theorem countFrontWins_append :
    ∀ (a₁ a₂ d₁ d₂ : List Nat), a₁.length = d₁.length →
      countFrontWins (a₁ ++ a₂) (d₁ ++ d₂) = countFrontWins a₁ d₁ + countFrontWins a₂ d₂
  | [], _, [], _, _ => (Nat.zero_add _).symm
  | [], _, _ :: _, _, h => absurd h (Nat.noConfusion)
  | _ :: _, _, [], _, h => absurd h (Nat.noConfusion)
  | a :: a₁, a₂, d :: d₁, d₂, hLen => by
    have ih := countFrontWins_append a₁ a₂ d₁ d₂ (Nat.succ.inj hLen)
    show (if d < a then 1 else 0) + countFrontWins (a₁ ++ a₂) (d₁ ++ d₂) =
      ((if d < a then 1 else 0) + countFrontWins a₁ d₁) + countFrontWins a₂ d₂
    rw [ih, Nat.add_assoc]

theorem countFrontBlocked_append :
    ∀ (a₁ a₂ d₁ d₂ : List Nat), a₁.length = d₁.length →
      countFrontBlocked (a₁ ++ a₂) (d₁ ++ d₂) = countFrontBlocked a₁ d₁ + countFrontBlocked a₂ d₂
  | [], _, [], _, _ => (Nat.zero_add _).symm
  | [], _, _ :: _, _, h => absurd h (Nat.noConfusion)
  | _ :: _, _, [], _, h => absurd h (Nat.noConfusion)
  | a :: a₁, a₂, d :: d₁, d₂, hLen => by
    have ih := countFrontBlocked_append a₁ a₂ d₁ d₂ (Nat.succ.inj hLen)
    show (if a ≤ d then 1 else 0) + countFrontBlocked (a₁ ++ a₂) (d₁ ++ d₂) =
      ((if a ≤ d then 1 else 0) + countFrontBlocked a₁ d₁) + countFrontBlocked a₂ d₂
    rw [ih, Nat.add_assoc]

theorem blotto_replicate_length (n a : Nat) : (List.replicate n a).length = n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    show (a :: List.replicate k a).length = k + 1
    rw [List.length_cons, ih]

theorem replicate_add (m n a : Nat) :
    List.replicate (m + n) a = List.replicate m a ++ List.replicate n a := by
  induction m with
  | zero =>
    rw [Nat.zero_add]
    rfl
  | succ k ih =>
    rw [Nat.succ_add]
    show a :: List.replicate (k + n) a = a :: (List.replicate k a ++ List.replicate n a)
    rw [ih]

theorem total_replicate_id (n a : Nat) : total (List.replicate n a) id = n * a := by
  induction n with
  | zero => rw [Nat.zero_mul]; rfl
  | succ k ih =>
    show a + total (List.replicate k a) id = (k + 1) * a
    rw [ih, Nat.succ_mul, Nat.add_comm]

theorem countFrontWins_replicate_win (n v u : Nat) (hLt : u < v) :
    countFrontWins (List.replicate n v) (List.replicate n u) = n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    show (if u < v then 1 else 0) + countFrontWins (List.replicate k v) (List.replicate k u) = k + 1
    rw [if_pos hLt, ih, Nat.add_comm]

theorem countFrontWins_replicate_zero (n u : Nat) :
    countFrontWins (List.replicate n 0) (List.replicate n u) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hNot : ¬ u < 0 := Nat.not_lt_zero u
    show (if u < 0 then 1 else 0) + countFrontWins (List.replicate k 0) (List.replicate k u) = 0
    rw [if_neg hNot, ih]

/-- Concentrated Blotto allocation placing `v` on the first `m + 1` fronts and `0` on the
remaining `m` fronts of a `2 * m + 1`-front theater. -/
def blottoConcentratedAlloc (m v : Nat) : List Nat :=
  List.replicate (m + 1) v ++ List.replicate m 0

/-- Uniform dispersed defender allocation placing `u` on all `2 * m + 1` fronts. -/
def blottoUniformAlloc (m u : Nat) : List Nat :=
  List.replicate (2 * m + 1) u

/-- Named Prop-witness (`Gate 3b`) for a globally inferior Blotto attacker winning a strict
majority across `2 * m + 1` fronts against uniform dispersal. -/
structure BlottoMajorityWinWitness (m u v : Nat) : Prop where
  sameFrontCount :
    (blottoConcentratedAlloc m v).length = 2 * m + 1 ∧
    (blottoUniformAlloc m u).length = 2 * m + 1
  globallyInferior :
    total (blottoConcentratedAlloc m v) id < total (blottoUniformAlloc m u) id
  exactMajorityWins :
    countFrontWins (blottoConcentratedAlloc m v) (blottoUniformAlloc m u) = m + 1
  strictMajority :
    (blottoUniformAlloc m u).length <
      2 * countFrontWins (blottoConcentratedAlloc m v) (blottoUniformAlloc m u)

/-- **Multi-Front Discrete Colonel Blotto Majority Theorem (`blotto_majority_win_with_global_inferiority`, `0` axioms):**
Across `2 * m + 1` fronts, whenever `u < v` and `(m + 1) * v < (2 * m + 1) * u` (e.g. `m = 2, u = 2,
v = 3` giving `9 < 10`), a globally inferior attacker concentrating `v` on `m + 1` fronts wins
strictly `m + 1` fronts (`2 * wins > 2 * m + 1`) against a uniformly dispersed defender. -/
theorem blotto_majority_win_with_global_inferiority (m u v : Nat)
    (hLocal : u < v) (hGlobal : (m + 1) * v < (2 * m + 1) * u) :
    BlottoMajorityWinWitness m u v := by
  have hLenAtk : (blottoConcentratedAlloc m v).length = 2 * m + 1 := by
    unfold blottoConcentratedAlloc
    rw [ListTests.length_append, blotto_replicate_length, blotto_replicate_length]
    rw [Nat.add_right_comm m 1 m, ← Naturals.two_mul]
  have hLenDef : (blottoUniformAlloc m u).length = 2 * m + 1 :=
    blotto_replicate_length (2 * m + 1) u
  have hTotAtk : total (blottoConcentratedAlloc m v) id = (m + 1) * v := by
    unfold blottoConcentratedAlloc
    rw [total_append, total_replicate_id, total_replicate_id, Nat.mul_zero, Nat.add_zero]
  have hTotDef : total (blottoUniformAlloc m u) id = (2 * m + 1) * u :=
    total_replicate_id (2 * m + 1) u
  have hWins : countFrontWins (blottoConcentratedAlloc m v) (blottoUniformAlloc m u) = m + 1 := by
    have hSplitDef : blottoUniformAlloc m u =
        List.replicate (m + 1) u ++ List.replicate m u := by
      unfold blottoUniformAlloc
      have hTwo : 2 * m + 1 = (m + 1) + m := by
        rw [Naturals.two_mul, Nat.add_right_comm m m 1]
      rw [hTwo, replicate_add]
    unfold blottoConcentratedAlloc
    rw [hSplitDef]
    have hLenEq : (List.replicate (m + 1) v).length = (List.replicate (m + 1) u).length := by
      rw [blotto_replicate_length, blotto_replicate_length]
    rw [countFrontWins_append _ _ _ _ hLenEq, countFrontWins_replicate_win (m + 1) v u hLocal,
      countFrontWins_replicate_zero m u, Nat.add_zero]
  have hMaj : 2 * m + 1 < 2 * (m + 1) := by
    rw [blotto_mul_add 2 m 1, Nat.mul_one]
    exact Nat.lt_succ_self (2 * m + 1)
  exact {
    sameFrontCount := ⟨hLenAtk, hLenDef⟩
    globallyInferior := by rw [hTotAtk, hTotDef]; exact hGlobal
    exactMajorityWins := hWins
    strictMajority := by rw [hLenDef, hWins]; exact hMaj
  }

theorem exists_min_split :
    ∀ (x : Nat) (xs : List Nat),
      ∃ pre post : List Nat, ∃ mVal : Nat,
        x :: xs = pre ++ mVal :: post ∧ Least (x :: xs) id mVal
  | x, [] =>
    ⟨[], [], x, rfl, fun _ hq => match mem_cons_cases hq with
      | .inl hEq => Nat.le_of_eq hEq.symm
      | .inr hNil => absurd hNil ListTests.not_mem_nil⟩
  | x, y :: ys =>
    match exists_min_split y ys with
    | ⟨pre, post, mVal, hEq, hMin⟩ =>
      match Nat.decLe x mVal with
      | isTrue hLe =>
        ⟨[], y :: ys, x, rfl, fun q hq => match mem_cons_cases hq with
          | .inl hQ => Nat.le_of_eq hQ.symm
          | .inr hIn => Nat.le_trans hLe (hMin q hIn)⟩
      | isFalse hNot =>
        have hLt : mVal < x := Nat.gt_of_not_le hNot
        ⟨x :: pre, post, mVal, congrArg (x :: ·) hEq, fun q hq => match mem_cons_cases hq with
          | .inl hQ => Nat.le_of_lt (hQ.symm ▸ hLt)
          | .inr hIn => hMin q hIn⟩

theorem list_split_at_len :
    ∀ (a b : Nat) (xs : List Nat), xs.length = a + b →
      ∃ r₁ r₂ : List Nat, xs = r₁ ++ r₂ ∧ r₁.length = a ∧ r₂.length = b
  | 0, b, xs, hLen => ⟨[], xs, rfl, rfl, hLen.trans (Nat.zero_add b)⟩
  | _ + 1, _, [], hLen => by
    rw [List.length_nil, Nat.succ_add] at hLen
    exact Nat.noConfusion hLen
  | a + 1, b, x :: xs, hLen => by
    have hTail : xs.length = a + b := Nat.succ.inj (by rw [Nat.succ_add] at hLen; exact hLen)
    match list_split_at_len a b xs hTail with
    | ⟨r₁, r₂, hEq, hL1, hL2⟩ =>
      exact ⟨x :: r₁, r₂, congrArg (x :: ·) hEq, congrArg Nat.succ hL1, hL2⟩

/-- Core pigeonhole-and-least-element allocation lemma (using `Becoming.RelativePosition.least_not_ahead`
and `RelativePosition.total_split`): for any `atk : List Nat` and `k ≤ atk.length`, selecting the `k`
smallest fronts builds `res` holding `k` fronts with `atk.length * total res id ≤ k * total atk id`. -/
theorem exists_mobile_reserve_blocking :
    ∀ (k : Nat) (atk : List Nat), k ≤ atk.length →
      ∃ res : List Nat,
        res.length = atk.length ∧
        k ≤ countFrontBlocked atk res ∧
        atk.length * total res id ≤ k * total atk id
  | 0, atk, _ =>
    ⟨List.replicate atk.length 0, blotto_replicate_length atk.length 0, Nat.zero_le _, by
      rw [total_replicate_id, Nat.mul_zero, Nat.mul_zero, Nat.zero_mul]
      exact Nat.le_refl 0⟩
  | k + 1, [], hLe => absurd hLe (Nat.not_succ_le_zero k)
  | k + 1, x :: xs, hLe => by
    rcases exists_min_split x xs with ⟨pre, post, mVal, hSplit, hLeast⟩
    have hLeastMul : (x :: xs).length * mVal ≤ total (x :: xs) id :=
      RelativePosition.least_not_ahead hLeast
    let atk' := pre ++ post
    have hLenAtk : (x :: xs).length = atk'.length + 1 := by
      rw [hSplit, ListTests.length_append, List.length_cons]
      unfold atk'
      rw [ListTests.length_append, Nat.add_assoc]
    have hTotAtk : total (x :: xs) id = mVal + total atk' id := by
      rw [hSplit]
      exact RelativePosition.total_split id pre mVal post
    have hKLe : k ≤ atk'.length := by
      rw [hLenAtk] at hLe
      exact Nat.le_of_succ_le_succ hLe
    rcases exists_mobile_reserve_blocking k atk' hKLe with ⟨res', hLenRes', hBlk', hMul'⟩
    have hLenParts : res'.length = pre.length + post.length := by
      rw [hLenRes']
      exact ListTests.length_append pre post
    rcases list_split_at_len pre.length post.length res' hLenParts with ⟨r₁, r₂, hEqR, hL1, hL2⟩
    let res := r₁ ++ mVal :: r₂
    have hLenRes : res.length = (x :: xs).length := by
      unfold res
      rw [hSplit, ListTests.length_append, ListTests.length_append, List.length_cons,
        List.length_cons, hL1, hL2]
    have hBlkRes : countFrontBlocked (x :: xs) res = countFrontBlocked atk' res' + 1 := by
      unfold res atk'
      rw [hSplit, hEqR, countFrontBlocked_append _ _ _ _ hL1.symm,
        countFrontBlocked_append _ _ _ _ hL1.symm]
      show countFrontBlocked pre r₁ + ((if mVal ≤ mVal then 1 else 0) + countFrontBlocked post r₂) =
        countFrontBlocked pre r₁ + countFrontBlocked post r₂ + 1
      rw [if_pos (Nat.le_refl mVal), Nat.add_comm 1 (countFrontBlocked post r₂), ← Nat.add_assoc]
    have hTotRes : total res id = mVal + total res' id := by
      unfold res
      rw [hEqR]
      exact RelativePosition.total_split id r₁ mVal r₂
    have hBound : (x :: xs).length * total res id ≤ (k + 1) * total (x :: xs) id := by
      rw [hLenAtk, hTotRes, hTotAtk]
      let R := total res' id
      let S := total atk' id
      show (atk'.length + 1) * (mVal + R) ≤ (k + 1) * (mVal + S)
      cases hN : atk'.length with
      | zero =>
        rw [hN] at hKLe hLenRes'
        have hK0 : k = 0 := Nat.eq_zero_of_le_zero hKLe
        have hRes0 : res' = [] := match res', hLenRes' with
          | [], _ => rfl
          | _ :: _, h => absurd h (Nat.noConfusion)
        have hR0 : R = 0 := by show total res' id = 0; rw [hRes0]; rfl
        rw [hK0, hR0, Nat.zero_add, Nat.add_zero, Nat.one_mul, Nat.one_mul]
        exact Nat.le_add_right mVal S
      | succ n' =>
        let N := n' + 1
        have hNPos : 0 < N := Nat.zero_lt_succ n'
        have hKLeN : k ≤ N := by unfold N; rw [← hN]; exact hKLe
        have hMulN : N * R ≤ k * S := by unfold N; rw [← hN]; exact hMul'
        have hNDecomp : k + (N - k) = N := Naturals.add_sub_of_le hKLeN
        have hMinN : (N + 1) * mVal ≤ mVal + S := by
          rw [hLenAtk, hTotAtk, hN] at hLeastMul
          exact hLeastMul
        have hMul1 : (N - k) * ((N + 1) * mVal) ≤ (N - k) * (mVal + S) :=
          blotto_mul_le_mul_left (N - k) ((N + 1) * mVal) (mVal + S) hMinN
        have hMul2 : (N + 1) * (N * R) ≤ (N + 1) * (k * S) :=
          blotto_mul_le_mul_left (N + 1) (N * R) (k * S) hMulN
        have hLhsEq : N * ((N + 1) * (mVal + R)) =
            k * ((N + 1) * mVal) + (N - k) * ((N + 1) * mVal) + (N + 1) * (N * R) := by
          calc N * ((N + 1) * (mVal + R))
              = N * ((N + 1) * mVal + (N + 1) * R) := by rw [blotto_mul_add]
            _ = N * ((N + 1) * mVal) + N * ((N + 1) * R) := blotto_mul_add _ _ _
            _ = (k + (N - k)) * ((N + 1) * mVal) + (N + 1) * (N * R) := by
                rw [hNDecomp, mul_turn N (N + 1) R]
            _ = k * ((N + 1) * mVal) + (N - k) * ((N + 1) * mVal) + (N + 1) * (N * R) := by
                rw [add_mul_split]
        have hRhsEq : k * ((N + 1) * mVal) + (N - k) * (mVal + S) + (N + 1) * (k * S) =
            N * ((k + 1) * (mVal + S)) := by
          have hCoeff1 : k * (N + 1) + (N - k) = N * (k + 1) := by
            calc k * (N + 1) + (N - k)
                = k * N + k * 1 + (N - k) := by rw [blotto_mul_add]
              _ = k * N + (k + (N - k)) := by rw [Nat.mul_one, Nat.add_assoc]
              _ = k * N + N := by rw [hNDecomp]
              _ = N * k + N * 1 := by rw [Nat.mul_comm k N, Nat.mul_one]
              _ = N * (k + 1) := (blotto_mul_add N k 1).symm
          have hCoeff2 : (N - k) + (N + 1) * k = N * (k + 1) := by
            calc (N - k) + (N + 1) * k
                = (N - k) + (N * k + 1 * k) := by rw [add_mul_split]
              _ = (N - k) + (k + N * k) := by rw [Nat.one_mul, Nat.add_comm (N * k) k]
              _ = ((N - k) + k) + N * k := (Nat.add_assoc _ _ _).symm
              _ = N + N * k := by rw [Naturals.sub_add_cancel hKLeN]
              _ = N * 1 + N * k := by rw [Nat.mul_one]
              _ = N * (1 + k) := (blotto_mul_add N 1 k).symm
              _ = N * (k + 1) := by rw [Nat.add_comm 1 k]
          calc k * ((N + 1) * mVal) + (N - k) * (mVal + S) + (N + 1) * (k * S)
              = (k * (N + 1)) * mVal + ((N - k) * mVal + (N - k) * S) + ((N + 1) * k) * S := by
                rw [mul_assoc_nat k (N + 1) mVal, blotto_mul_add (N - k) mVal S,
                  mul_assoc_nat (N + 1) k S]
            _ = ((k * (N + 1)) * mVal + (N - k) * mVal) + ((N - k) * S + ((N + 1) * k) * S) := by
                rw [← Nat.add_assoc ((k * (N + 1)) * mVal) ((N - k) * mVal) ((N - k) * S),
                  Nat.add_assoc ((k * (N + 1)) * mVal + (N - k) * mVal) ((N - k) * S) (((N + 1) * k) * S)]
            _ = (k * (N + 1) + (N - k)) * mVal + ((N - k) + (N + 1) * k) * S := by
                rw [← add_mul_split, ← add_mul_split]
            _ = (N * (k + 1)) * mVal + (N * (k + 1)) * S := by rw [hCoeff1, hCoeff2]
            _ = N * ((k + 1) * (mVal + S)) := by
                rw [mul_assoc_nat N (k + 1) mVal, mul_assoc_nat N (k + 1) S,
                  ← blotto_mul_add N ((k + 1) * mVal) ((k + 1) * S), ← blotto_mul_add (k + 1) mVal S]
        have hScaled : N * ((N + 1) * (mVal + R)) ≤ N * ((k + 1) * (mVal + S)) := by
          rw [hLhsEq, ← hRhsEq]
          exact Nat.add_le_add (Nat.add_le_add_left hMul1 _) hMul2
        exact blotto_le_of_mul_le_mul_left hNPos hScaled
    exact ⟨res, hLenRes, hBlkRes ▸ Nat.succ_le_succ hBlk', hBound⟩

/-- Named Prop-witness (`Gate 3b`) for reactive mobile reserve defeating Blotto concentration. -/
structure MobileReserveCounterWallWitness (m : Nat) (atk res : List Nat) (R : Nat) : Prop where
  sameLength : res.length = 2 * m + 1
  withinReserveCap : total res id ≤ R
  blocksMajorityCount : m + 1 ≤ countFrontBlocked atk res
  attackerLosesMajority : 2 * countFrontWins atk res < 2 * m + 1

/-- **Mobile-Reserve Counter-Wall (`mobile_reserve_blocks_blotto_concentration_wall`, `0` axioms):**
Against ANY `2 * m + 1`-front attacker allocation `atk` whose total satisfies
`(m + 1) * total atk id ≤ (2 * m + 1) * R` (in particular ANY `R ≥ total atk id`), a defender
with reactive mobile reserve `R` can constructively deploy `res` within reserve `R` to hold
`m + 1` fronts and strictly block attacker majority (`2 * countFrontWins atk res < 2 * m + 1`). -/
theorem mobile_reserve_blocks_blotto_concentration_wall (m : Nat) (atk : List Nat) (R : Nat)
    (hLen : atk.length = 2 * m + 1)
    (hResCap : (m + 1) * total atk id ≤ (2 * m + 1) * R) :
    ∃ res : List Nat, MobileReserveCounterWallWitness m atk res R := by
  have hK : m + 1 ≤ atk.length := by
    rw [hLen, Naturals.two_mul, Nat.add_assoc]
    exact Nat.le_add_left (m + 1) m
  rcases exists_mobile_reserve_blocking (m + 1) atk hK with ⟨res, hLenRes, hBlk, hMul⟩
  rw [hLen] at hLenRes hMul
  have hWithin : total res id ≤ R :=
    blotto_le_of_mul_le_mul_left (Nat.zero_lt_succ (2 * m)) (Nat.le_trans hMul hResCap)
  have hSum : countFrontWins atk res + countFrontBlocked atk res = 2 * m + 1 := by
    rw [← hLen]
    exact countFrontWins_add_blocked atk res (hLen.trans hLenRes.symm)
  have hWinsLe : countFrontWins atk res ≤ m := by
    have hLow : countFrontWins atk res + (m + 1) ≤ countFrontWins atk res + countFrontBlocked atk res :=
      Nat.add_le_add_left hBlk (countFrontWins atk res)
    rw [hSum, Naturals.two_mul, Nat.add_assoc] at hLow
    exact @le_of_add_le_add_right (countFrontWins atk res) m (m + 1) hLow
  have hNoMaj : 2 * countFrontWins atk res < 2 * m + 1 :=
    Nat.lt_succ_of_le (blotto_mul_le_mul_left 2 (countFrontWins atk res) m hWinsLe)
  exact ⟨res, {
    sameLength := hLenRes
    withinReserveCap := hWithin
    blocksMajorityCount := hBlk
    attackerLosesMajority := hNoMaj
  }⟩

/-! ## 2. Endogenous Space–Logistics–Organization Protracted War & Capitulation Wall -/

/-- Endogenous protracted-war parameters: logistic decay (`occupiedDepth * frictionPerDepth`),
quick local campaign strike gain (`campaignStrikeGain`) and wear (`campaignWear`), adversary home
supply (`enemyHomeSupply`), and protagonist base-area mobilization (`baseMobilization`). -/
structure EndogenousProtractionModel where
  baseMobilization : Nat
  regularWear : Nat
  campaignWear : Nat
  enemyHomeSupply : Nat
  occupiedDepth : Nat
  frictionPerDepth : Nat
  campaignStrikeGain : Nat
  viabilityFloor : Nat

/-- Bilateral force balance `(ours, theirs)` under endogenous protraction. -/
structure ProtractBalance where
  ours : Nat
  theirs : Nat

/-- Three classical stages of protracted war. -/
inductive EndogProtractedStage where
  | strategicDefense
  | strategicStalemate
  | strategicCounteroffensive

def classifyEndogStage (st : ProtractBalance) : EndogProtractedStage :=
  if 2 * st.ours ≤ st.theirs then .strategicDefense
  else if st.theirs < st.ours then .strategicCounteroffensive
  else .strategicStalemate

/-- Endogenous one-cycle transition combining base-area regeneration minus routine+campaign wear
with adversary home supply minus logistic-stretch decay and quick local campaign strikes. -/
def endogProtractStep (M : EndogenousProtractionModel) (st : ProtractBalance) : ProtractBalance :=
  { ours := st.ours + M.baseMobilization - (M.regularWear + M.campaignWear)
    theirs := st.theirs + M.enemyHomeSupply -
      (M.occupiedDepth * M.frictionPerDepth + M.campaignStrikeGain) }

def endogProtractIter (M : EndogenousProtractionModel) : Nat → ProtractBalance → ProtractBalance
  | 0, st => st
  | t + 1, st => endogProtractIter M t (endogProtractStep M st)

def endogProtractProc (M : EndogenousProtractionModel) : Process ProtractBalance Unit :=
  detProcess (endogProtractStep M)

def endogOurStepGain (M : EndogenousProtractionModel) : Nat :=
  M.baseMobilization - (M.regularWear + M.campaignWear)

def endogEnemyStepDrain (M : EndogenousProtractionModel) : Nat :=
  (M.occupiedDepth * M.frictionPerDepth + M.campaignStrikeGain) - M.enemyHomeSupply

theorem endog_step_ours_eq (M : EndogenousProtractionModel)
    (hOurNet : M.regularWear + M.campaignWear ≤ M.baseMobilization) (st : ProtractBalance) :
    (endogProtractStep M st).ours = st.ours + endogOurStepGain M := by
  unfold endogProtractStep endogOurStepGain
  have h1 : (st.ours + M.baseMobilization) - (M.regularWear + M.campaignWear) +
      (M.regularWear + M.campaignWear) = st.ours + M.baseMobilization :=
    Naturals.sub_add_cancel (Nat.le_trans hOurNet (Nat.le_add_left _ st.ours))
  have h2 : (st.ours + (M.baseMobilization - (M.regularWear + M.campaignWear))) +
      (M.regularWear + M.campaignWear) = st.ours + M.baseMobilization := by
    rw [Nat.add_assoc, Naturals.sub_add_cancel hOurNet]
  exact add_right_cancel (M.regularWear + M.campaignWear) (h1.trans h2.symm)

theorem endog_step_theirs_eq (M : EndogenousProtractionModel)
    (hEnemyNet : M.enemyHomeSupply ≤ M.occupiedDepth * M.frictionPerDepth + M.campaignStrikeGain)
    (hBound : endogEnemyStepDrain M ≤ st.theirs) :
    (endogProtractStep M st).theirs = st.theirs - endogEnemyStepDrain M := by
  unfold endogProtractStep endogEnemyStepDrain
  let drain := M.occupiedDepth * M.frictionPerDepth + M.campaignStrikeGain
  have hSubAdd : drain - M.enemyHomeSupply + M.enemyHomeSupply = drain :=
    Naturals.sub_add_cancel hEnemyNet
  have hLe : drain ≤ st.theirs + M.enemyHomeSupply := by
    have h1 := Nat.add_le_add_right hBound M.enemyHomeSupply
    unfold endogEnemyStepDrain at h1
    rw [hSubAdd] at h1
    exact h1
  apply add_right_cancel drain
  rw [Naturals.sub_add_cancel hLe]
  have hR : st.theirs - (drain - M.enemyHomeSupply) + drain =
      (st.theirs - (drain - M.enemyHomeSupply) + (drain - M.enemyHomeSupply)) + M.enemyHomeSupply := by
    rw [Nat.add_assoc, hSubAdd]
  unfold endogEnemyStepDrain at hBound
  rw [hR, Naturals.sub_add_cancel hBound]

theorem endog_iter_state_eq (M : EndogenousProtractionModel)
    (hOurNet : M.regularWear + M.campaignWear ≤ M.baseMobilization)
    (hEnemyNet : M.enemyHomeSupply ≤ M.occupiedDepth * M.frictionPerDepth + M.campaignStrikeGain) :
    ∀ (T : Nat) (st : ProtractBalance),
      T * endogEnemyStepDrain M ≤ st.theirs →
      (endogProtractIter M T st).ours = st.ours + T * endogOurStepGain M ∧
      (endogProtractIter M T st).theirs = st.theirs - T * endogEnemyStepDrain M
  | 0, st, _ => by
    rw [Nat.zero_mul, Nat.zero_mul, Nat.add_zero, Nat.sub_zero]
    exact ⟨rfl, rfl⟩
  | t + 1, st, hBound => by
    have hOneLe : endogEnemyStepDrain M ≤ st.theirs := by
      have hMul : 1 * endogEnemyStepDrain M ≤ (t + 1) * endogEnemyStepDrain M :=
        blotto_mul_le_mul_right 1 (t + 1) _ (Nat.succ_le_succ (Nat.zero_le t))
      rw [Nat.one_mul] at hMul
      exact Nat.le_trans hMul hBound
    have hNextBound : t * endogEnemyStepDrain M ≤ (endogProtractStep M st).theirs := by
      rw [endog_step_theirs_eq M hEnemyNet hOneLe]
      apply Naturals.le_sub_of_add_le
      rw [Nat.add_comm (endogEnemyStepDrain M) (t * endogEnemyStepDrain M), ← Nat.succ_mul]
      exact hBound
    have ih := endog_iter_state_eq M hOurNet hEnemyNet t (endogProtractStep M st) hNextBound
    have hStepO := endog_step_ours_eq M hOurNet st
    have hStepT := endog_step_theirs_eq M hEnemyNet hOneLe
    constructor
    · show (endogProtractIter M t (endogProtractStep M st)).ours = _
      rw [ih.1, hStepO, Nat.add_assoc, Nat.succ_mul, Nat.add_comm (t * endogOurStepGain M)]
    · show (endogProtractIter M t (endogProtractStep M st)).theirs = _
      rw [ih.2, hStepT, Naturals.sub_sub, Nat.succ_mul, Nat.add_comm (t * endogEnemyStepDrain M)]

/-- **Logistic Overextension Principal-Aspect Flip (`logistic_overextension_flips_principal_aspect_iff`, `0` axioms):**
Under nonnegative base mobilization (`regularWear + campaignWear ≤ baseMobilization`) and
bounded cumulative enemy drain (`T * enemyStepDrain ≤ st₀.theirs`), `T` cycles flip dominance
(`theirs_T < ours_T`) if and only if cumulative logistic-stretch decay plus quick local campaign
strikes and base mobilization bridge the initial gap plus enemy home supply and campaign wear. -/
theorem logistic_overextension_flips_principal_aspect_iff
    (M : EndogenousProtractionModel) (T : Nat) (st₀ : ProtractBalance)
    (hOurNet : M.regularWear + M.campaignWear ≤ M.baseMobilization)
    (hEnemyNet : M.enemyHomeSupply ≤ M.occupiedDepth * M.frictionPerDepth + M.campaignStrikeGain)
    (hBound : T * endogEnemyStepDrain M ≤ st₀.theirs) :
    (endogProtractIter M T st₀).theirs < (endogProtractIter M T st₀).ours ↔
      st₀.theirs + T * M.enemyHomeSupply + T * (M.regularWear + M.campaignWear) <
        st₀.ours + T * M.baseMobilization +
          T * (M.occupiedDepth * M.frictionPerDepth + M.campaignStrikeGain) := by
  have hSt := endog_iter_state_eq M hOurNet hEnemyNet T st₀ hBound
  rw [hSt.1, hSt.2]
  have hSubAddT : T * endogEnemyStepDrain M + T * M.enemyHomeSupply =
      T * (M.occupiedDepth * M.frictionPerDepth + M.campaignStrikeGain) := by
    unfold endogEnemyStepDrain
    rw [← blotto_mul_add, Naturals.sub_add_cancel hEnemyNet]
  have hSubAddO : T * endogOurStepGain M + T * (M.regularWear + M.campaignWear) =
      T * M.baseMobilization := by
    unfold endogOurStepGain
    rw [← blotto_mul_add, Naturals.sub_add_cancel hOurNet]
  let d := T * endogEnemyStepDrain M
  let w := T * (M.regularWear + M.campaignWear)
  have hSubSt : st₀.theirs - d + d = st₀.theirs := Naturals.sub_add_cancel hBound
  constructor
  · intro hFlip
    have hAdded := Nat.add_lt_add_right hFlip (d + w)
    have hL : st₀.theirs - d + (d + w) = st₀.theirs + w := by
      rw [← Nat.add_assoc, hSubSt]
    have hR : st₀.ours + T * endogOurStepGain M + (d + w) =
        st₀.ours + T * M.baseMobilization + d := by
      rw [Nat.add_comm d w, ← Nat.add_assoc, Nat.add_assoc st₀.ours, hSubAddO,
        Nat.add_assoc]
    rw [hL, hR] at hAdded
    have hFinal := Nat.add_lt_add_right hAdded (T * M.enemyHomeSupply)
    have hL2 : st₀.theirs + w + T * M.enemyHomeSupply =
        st₀.theirs + T * M.enemyHomeSupply + w := by
      rw [Nat.add_assoc, Nat.add_comm w _, ← Nat.add_assoc]
    have hR2 : st₀.ours + T * M.baseMobilization + d + T * M.enemyHomeSupply =
        st₀.ours + T * M.baseMobilization +
          T * (M.occupiedDepth * M.frictionPerDepth + M.campaignStrikeGain) := by
      rw [Nat.add_assoc (st₀.ours + T * M.baseMobilization), hSubAddT]
    rw [hL2, hR2] at hFinal
    exact hFinal
  · intro hGap
    have hAdded : st₀.theirs - d + (d + w + T * M.enemyHomeSupply) <
        st₀.ours + T * endogOurStepGain M + (d + w + T * M.enemyHomeSupply) := by
      have hL : st₀.theirs - d + (d + w + T * M.enemyHomeSupply) =
          st₀.theirs + T * M.enemyHomeSupply + w := by
        rw [Nat.add_assoc d w (T * M.enemyHomeSupply), ← Nat.add_assoc (st₀.theirs - d) d,
          hSubSt, Nat.add_assoc, Nat.add_comm w (T * M.enemyHomeSupply), ← Nat.add_assoc]
      have hR : st₀.ours + T * endogOurStepGain M + (d + w + T * M.enemyHomeSupply) =
          st₀.ours + T * M.baseMobilization +
            T * (M.occupiedDepth * M.frictionPerDepth + M.campaignStrikeGain) := by
        calc st₀.ours + T * endogOurStepGain M + (d + w + T * M.enemyHomeSupply)
            = st₀.ours + T * endogOurStepGain M + (w + (d + T * M.enemyHomeSupply)) := by
              rw [Nat.add_assoc d w (T * M.enemyHomeSupply), Nat.add_left_comm d w (T * M.enemyHomeSupply)]
          _ = (st₀.ours + (T * endogOurStepGain M + w)) + (d + T * M.enemyHomeSupply) := by
              rw [← Nat.add_assoc (st₀.ours + T * endogOurStepGain M) w _,
                Nat.add_assoc st₀.ours (T * endogOurStepGain M) w]
          _ = st₀.ours + T * M.baseMobilization +
                T * (M.occupiedDepth * M.frictionPerDepth + M.campaignStrikeGain) := by
              rw [hSubAddO, hSubAddT]
      rw [hL, hR]
      exact hGap
    exact Nat.lt_of_add_lt_add_right hAdded

/-- Canonical endogenous protracted-war model:
`baseMobilization = 3`, `regularWear = 1`, `campaignWear = 1` (`+1` net/cycle),
`enemyHomeSupply = 2`, `occupiedDepth = 2`, `frictionPerDepth = 1`, `campaignStrikeGain = 1`
(`-1` net/cycle), `viabilityFloor = 2`. -/
def canonicalEndogProtractModel : EndogenousProtractionModel where
  baseMobilization := 3
  regularWear := 1
  campaignWear := 1
  enemyHomeSupply := 2
  occupiedDepth := 2
  frictionPerDepth := 1
  campaignStrikeGain := 1
  viabilityFloor := 2

def canonicalEndogInit : ProtractBalance where
  ours := 2
  theirs := 6

/-- Named Prop-witness (`Gate 3b`) for two-level protracted war reversal (`战略持久 × 战役速决`). -/
structure TwoLevelProtractionReversalWitness (M : EndogenousProtractionModel)
    (st₀ : ProtractBalance) : Prop where
  generalViabilityClosed : Closed (procStepRel (endogProtractProc M)) (fun s => M.viabilityFloor ≤ s.ours)
  generalViabilityKernel : Viability.Kernel (endogProtractProc M) (fun s => M.viabilityFloor ≤ s.ours) st₀
  stage0Defense : classifyEndogStage (endogProtractIter M 0 st₀) = .strategicDefense
  stage1Stalemate : classifyEndogStage (endogProtractIter M 1 st₀) = .strategicStalemate
  stage3Counteroffensive : classifyEndogStage (endogProtractIter M 3 st₀) = .strategicCounteroffensive
  principalFlippedAt3 : (endogProtractIter M 3 st₀).theirs < (endogProtractIter M 3 st₀).ours

/-- **Two-Level Protraction Endogenous Reversal (`two_level_protraction_endogenous_reversal`, `0` axioms):**
Under `canonicalEndogProtractModel` (`+1` net base mobilization, `-1` net logistic-stretch +
quick-campaign attrition) from `⟨2, 6⟩`, viability `2 ≤ ours` is `Modal.Closed` and satisfies
`Becoming.Viability.Kernel`, while endogenously traversing all three protracted-war stages and
reversing the principal aspect (`3 < 5`) by `t = 3`. -/
theorem two_level_protraction_endogenous_reversal :
    TwoLevelProtractionReversalWitness canonicalEndogProtractModel canonicalEndogInit := by
  have hOurNet : canonicalEndogProtractModel.regularWear + canonicalEndogProtractModel.campaignWear ≤
      canonicalEndogProtractModel.baseMobilization :=
    Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 1))
  have hEnemyNet : canonicalEndogProtractModel.enemyHomeSupply ≤
      canonicalEndogProtractModel.occupiedDepth * canonicalEndogProtractModel.frictionPerDepth +
        canonicalEndogProtractModel.campaignStrikeGain :=
    Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 1))
  have hClosed : Closed (procStepRel (endogProtractProc canonicalEndogProtractModel))
      (fun s => canonicalEndogProtractModel.viabilityFloor ≤ s.ours) := by
    intro s hs s' ⟨_, hStep⟩
    rw [hStep, endog_step_ours_eq canonicalEndogProtractModel hOurNet s]
    exact Nat.le_trans hs (Nat.le_add_right s.ours _)
  have hKer : Viability.Kernel (endogProtractProc canonicalEndogProtractModel)
      (fun s => canonicalEndogProtractModel.viabilityFloor ≤ s.ours) canonicalEndogInit :=
    (Viability.kernel_iff_certificate).mpr
      ⟨fun s => canonicalEndogProtractModel.viabilityFloor ≤ s.ours,
       Nat.le_refl 2,
       ⟨fun _ h => h, (closed_iff_process_invariant).mp hClosed⟩⟩
  have hBound3 : 3 * endogEnemyStepDrain canonicalEndogProtractModel ≤ canonicalEndogInit.theirs :=
    Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 3)))
  have hFlip3 : (endogProtractIter canonicalEndogProtractModel 3 canonicalEndogInit).theirs <
      (endogProtractIter canonicalEndogProtractModel 3 canonicalEndogInit).ours := by
    refine (logistic_overextension_flips_principal_aspect_iff
      canonicalEndogProtractModel 3 canonicalEndogInit hOurNet hEnemyNet hBound3).mpr ?_
    exact Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ
      (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ
      (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ
      (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ
      (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1))))))))))))))))))
  exact {
    generalViabilityClosed := hClosed
    generalViabilityKernel := hKer
    stage0Defense := rfl
    stage1Stalemate := rfl
    stage3Counteroffensive := rfl
    principalFlippedAt3 := hFlip3
  }

/-- Zero-resistance capitulation step: zero mobilization, zero campaign resistance, unopposed
pressure `unopposedPressure` drains `ours` while enemy continues replenishing `enemySupply`. -/
def capitulationStep (unopposedPressure enemySupply : Nat) (st : ProtractBalance) : ProtractBalance :=
  { ours := st.ours - unopposedPressure
    theirs := st.theirs + enemySupply }

def capitulationIter (unopposedPressure enemySupply : Nat) :
    Nat → ProtractBalance → ProtractBalance
  | 0, st => st
  | t + 1, st => capitulationIter unopposedPressure enemySupply t
      (capitulationStep unopposedPressure enemySupply st)

def capitulationProc (unopposedPressure enemySupply : Nat) : Process ProtractBalance Unit :=
  detProcess (capitulationStep unopposedPressure enemySupply)

theorem capitulation_iter_state_eq (unopposedPressure enemySupply : Nat) :
    ∀ (t : Nat) (st : ProtractBalance),
      (capitulationIter unopposedPressure enemySupply t st).ours =
        st.ours - t * unopposedPressure ∧
      (capitulationIter unopposedPressure enemySupply t st).theirs =
        st.theirs + t * enemySupply
  | 0, _ => by rw [Nat.zero_mul, Nat.zero_mul, Nat.sub_zero, Nat.add_zero]; exact ⟨rfl, rfl⟩
  | t + 1, st => by
    have ih := capitulation_iter_state_eq unopposedPressure enemySupply t
      (capitulationStep unopposedPressure enemySupply st)
    constructor
    · show (capitulationIter unopposedPressure enemySupply t _).ours = _
      rw [ih.1]
      unfold capitulationStep
      rw [Naturals.sub_sub, Nat.succ_mul, Nat.add_comm unopposedPressure]
    · show (capitulationIter unopposedPressure enemySupply t _).theirs = _
      rw [ih.2]
      unfold capitulationStep
      rw [Nat.add_assoc, Nat.succ_mul, Nat.add_comm enemySupply]

theorem capitulation_reach_iter (unopposedPressure enemySupply : Nat) :
    ∀ (t : Nat) (st : ProtractBalance),
      Reach (capitulationProc unopposedPressure enemySupply) st
        (capitulationIter unopposedPressure enemySupply t st)
  | 0, _ => Reach.refl _ _
  | t + 1, _ =>
    Reach.trans (Reach.of_step (a := ()) rfl)
      (capitulation_reach_iter unopposedPressure enemySupply t _)

/-- Named Prop-witness (`Gate 3b`) for passive zero-resistance capitulation collapsing via
`DeadlineCore.monotone_reserve_antitone`. -/
structure CapitulationCollapseWall (unopposedPressure enemySupply floor : Nat)
    (st₀ : ProtractBalance) : Prop where
  reserveDecayAntitone :
    AntitoneNat (fun t => floor ≤ st₀.ours - t * unopposedPressure)
  collapsesBelowFloor :
    ∃ k : Nat, (capitulationIter unopposedPressure enemySupply k st₀).ours < floor
  violatesViabilityKernel :
    ¬ Viability.Kernel (capitulationProc unopposedPressure enemySupply) (fun s => floor ≤ s.ours) st₀
  enemyNeverAttenuates :
    ∀ t : Nat, st₀.theirs ≤ (capitulationIter unopposedPressure enemySupply t st₀).theirs

/-- **Capitulation Zero-Resistance Collapses Wall (`capitulation_zero_resistance_collapses_wall`, `0` axioms):**
Under any positive unopposed pressure (`0 < unopposedPressure`) and `floor ≤ st₀.ours` (`0 < floor`),
capitulation's reserve survival is antitone (`Becoming.monotone_reserve_antitone`),
collapses strictly below `floor` in finite steps, refutes `Becoming.Viability.Kernel`, and never
attenuates enemy strength. -/
theorem capitulation_zero_resistance_collapses_wall (unopposedPressure enemySupply floor : Nat)
    (st₀ : ProtractBalance) (hPress : 0 < unopposedPressure) (hFloorPos : 0 < floor)
    (hInit : floor ≤ st₀.ours) :
    CapitulationCollapseWall unopposedPressure enemySupply floor st₀ := by
  have hMono : MonotoneNat (fun t => t * unopposedPressure) := by
    intro a b hAb
    exact blotto_mul_le_mul_right a b unopposedPressure hAb
  have hAnti : AntitoneNat (fun t => floor ≤ st₀.ours - t * unopposedPressure) :=
    monotone_reserve_antitone hFloorPos hInit hMono
  let k := st₀.ours + 1
  have hExceed : st₀.ours - floor < k * unopposedPressure := by
    have hKGe : st₀.ours + 1 ≤ k * unopposedPressure := by
      have hMul := blotto_mul_le_mul_left k 1 unopposedPressure hPress
      rw [Nat.mul_one] at hMul
      exact hMul
    exact Nat.lt_of_le_of_lt (Nat.sub_le st₀.ours floor) hKGe
  have hLtK : (capitulationIter unopposedPressure enemySupply k st₀).ours < floor := by
    rw [(capitulation_iter_state_eq unopposedPressure enemySupply k st₀).1]
    exact late_margin_breach hFloorPos hInit hExceed
  have hNoKer : ¬ Viability.Kernel (capitulationProc unopposedPressure enemySupply)
      (fun s => floor ≤ s.ours) st₀ := by
    intro hKer
    have hReach := capitulation_reach_iter unopposedPressure enemySupply k st₀
    exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (hKer _ hReach) hLtK)
  exact {
    reserveDecayAntitone := hAnti
    collapsesBelowFloor := ⟨k, hLtK⟩
    violatesViabilityKernel := hNoKer
    enemyNeverAttenuates := fun t => by
      rw [(capitulation_iter_state_eq unopposedPressure enemySupply t st₀).2]
      exact Nat.le_add_right st₀.theirs _
  }

/-! ## 3. 《实践论》 Active-Intervention Practice Loop (`Modal.FiberSplit` + `FinitePrefixFirewall`) -/

/-- Named Prop-witness (`Gate 3b`) showing passive observation cannot resolve a `FiberSplit`
between viable and failing situations (`实践论`). -/
structure PassiveTheoryBlindnessWitness {Sit Obs : Type}
    (passiveObs : Sit → Obs) (viable : Sit → Prop) (sGood sBad : Sit) : Prop where
  samePassiveAppearance : passiveObs sGood = passiveObs sBad
  goodIsViable : viable sGood
  badNotViable : ¬ viable sBad
  noClosedCert :
    ∀ cert : Sit → Prop, Closed (fun a b => passiveObs a = passiveObs b) cert →
      ¬ ((∀ s, viable s → cert s) ∧ (∀ s, cert s → viable s))
  noPassiveDecoder : ¬ ∃ dec : Obs → Prop, ∀ s, viable s ↔ dec (passiveObs s)
  everyPassivePlanFails :
    ∀ plan : Obs → Bool,
      (plan (passiveObs sGood) = false ∧ viable sGood) ∨
      (plan (passiveObs sBad) = true ∧ ¬ viable sBad)

/-- **Passive Theory Blind to Practice Split (`passive_theory_blind_to_practice_split`, `0` axioms):**
Whenever `FiberSplit passiveObs viable` holds, via `Becoming.FinitePrefixFirewall.agree_refutes_exact_classifier`
and `Kernel.Modal.fiberSplit_refutes_reads_off`, passive theory admits no exact certificate, no exact
decoder, and no error-free passive plan selector. -/
theorem passive_theory_blind_to_practice_split {Sit Obs : Type}
    (passiveObs : Sit → Obs) (viable : Sit → Prop)
    (hSplit : FiberSplit passiveObs viable) :
    ∃ sGood sBad, PassiveTheoryBlindnessWitness passiveObs viable sGood sBad := by
  obtain ⟨sGood, sBad, hEq, hGood, hBad⟩ := hSplit
  have hNoDec : ¬ ∃ dec : Obs → Prop, ∀ s, viable s ↔ dec (passiveObs s) :=
    fiberSplit_refutes_reads_off ⟨sGood, sBad, hEq, hGood, hBad⟩
  have hEvery : ∀ plan : Obs → Bool,
      (plan (passiveObs sGood) = false ∧ viable sGood) ∨
      (plan (passiveObs sBad) = true ∧ ¬ viable sBad) := by
    intro plan
    cases hP : plan (passiveObs sGood) with
    | false => exact .inl ⟨rfl, hGood⟩
    | true => exact .inr ⟨hEq ▸ hP, hBad⟩
  exact ⟨sGood, sBad, {
    samePassiveAppearance := hEq
    goodIsViable := hGood
    badNotViable := hBad
    noClosedCert := fun cert hCl =>
      (FinitePrefixFirewall.agree_refutes_exact_classifier
        (Agree := fun a b => passiveObs a = passiveObs b) hEq hGood hBad cert hCl).2.2
    noPassiveDecoder := hNoDec
    everyPassivePlanFails := hEvery
  }⟩

/-- Exact `Nat` absolute discrepancy `|trueVal - estVal|` measuring model error in practice. -/
def practiceModelError (trueVal estVal : Nat) : Nat :=
  (trueVal - estVal) + (estVal - trueVal)

/-- Directional discrepancy-sign probe output returned by an active practice trial comparing
estimate `estVal` against world parameter `trueVal`. -/
inductive PracticeProbeDirection where
  | underEstimate
  | overEstimate
  | aligned

def practiceSignProbe (trueVal estVal : Nat) : PracticeProbeDirection :=
  if estVal < trueVal then .underEstimate
  else if trueVal < estVal then .overEstimate
  else .aligned

/-- Active-intervention practice update driven by `practiceSignProbe trueVal estVal`: shifts
`estVal` by `1` in the probed error direction (`underEstimate` → `+1`, `overEstimate` → `-1`). -/
def practiceRevise (trueVal estVal : Nat) : Nat :=
  match practiceSignProbe trueVal estVal with
  | .underEstimate => estVal + 1
  | .overEstimate => estVal - 1
  | .aligned => estVal

/-- Iterated practice–cognition–re-practice loop over `k` active cycles. -/
def practiceLoop (trueVal : Nat) : Nat → Nat → Nat
  | 0, estVal => estVal
  | k + 1, estVal => practiceLoop trueVal k (practiceRevise trueVal estVal)

/-- Named Prop-witness (`Gate 3b`) for active practice probing both refining `passiveObs`
(`widening_refines_separates`) and strictly shrinking model error to zero (`实践 → 认识 → 再实践`). -/
structure ActivePracticeErrorReductionWitness {Sit Obs ProbeOut : Type}
    (passiveObs : Sit → Obs) (probeObs : Sit → ProbeOut) (viable : Sit → Prop)
    (trueVal estVal : Nat) : Prop where
  coarseSplitBrokenByProbe :
    (∀ cert : Sit → Prop, Closed (fun a b => passiveObs a = passiveObs b) cert →
      ¬ ((∀ s, viable s → cert s) ∧ (∀ s, cert s → viable s))) ∧
    (∃ x y, passiveObs x = passiveObs y ∧ ¬ (passiveObs x = passiveObs y ∧ probeObs x = probeObs y))
  singleCycleStrictlyShrinks :
    0 < practiceModelError trueVal estVal →
    practiceModelError trueVal (practiceRevise trueVal estVal) <
      practiceModelError trueVal estVal
  convergesToZeroError :
    practiceModelError trueVal
      (practiceLoop trueVal (practiceModelError trueVal estVal) estVal) = 0

theorem practice_step_shrinks_error (trueVal estVal : Nat)
    (hPos : 0 < practiceModelError trueVal estVal) :
    practiceModelError trueVal (practiceRevise trueVal estVal) <
      practiceModelError trueVal estVal := by
  unfold practiceModelError practiceRevise practiceSignProbe
  match Nat.lt_or_ge estVal trueVal with
  | .inl hLt =>
    rw [if_pos hLt]
    dsimp only
    have hZero1 : estVal - trueVal = 0 := sub_eq_zero_of_le (Nat.le_of_lt hLt)
    have hZero2 : (estVal + 1) - trueVal = 0 := sub_eq_zero_of_le hLt
    rw [hZero1, hZero2, Nat.add_zero, Nat.add_zero]
    have hDecomp : trueVal - (estVal + 1) + 1 = trueVal - estVal := by
      have hSub1 : trueVal - (estVal + 1) + (estVal + 1) = trueVal :=
        Naturals.sub_add_cancel hLt
      have hSub2 : trueVal - estVal + estVal = trueVal :=
        Naturals.sub_add_cancel (Nat.le_of_lt hLt)
      apply add_right_cancel estVal
      rw [hSub2, Nat.add_assoc, Nat.add_comm 1 estVal, hSub1]
    rw [← hDecomp]
    exact Nat.lt_succ_self _
  | .inr hGe =>
    have hNotLt : ¬ estVal < trueVal := Nat.not_lt_of_ge hGe
    rw [if_neg hNotLt]
    match Nat.lt_or_ge trueVal estVal with
    | .inl hGt =>
      rw [if_pos hGt]
      have hZero1 : trueVal - estVal = 0 := sub_eq_zero_of_le hGe
      have hGt1 : trueVal + 1 ≤ estVal := hGt
      have hSub1 : estVal - 1 - trueVal = estVal - (trueVal + 1) := by
        rw [Naturals.sub_sub, Nat.add_comm 1 trueVal]
      have hZero2 : trueVal - (estVal - 1) = 0 :=
        sub_eq_zero_of_le (Naturals.le_sub_of_add_le (Nat.add_comm 1 trueVal ▸ hGt1))
      rw [hZero1, hZero2, Nat.zero_add, Nat.zero_add]
      have hDecomp : (estVal - 1 - trueVal) + 1 = estVal - trueVal := by
        apply add_right_cancel trueVal
        rw [Naturals.sub_add_cancel (Nat.le_of_lt hGt), Nat.add_assoc, Nat.add_comm 1 trueVal,
          hSub1, Naturals.sub_add_cancel hGt1]
      rw [← hDecomp]
      exact Nat.lt_succ_self _
    | .inr hLe =>
      exfalso
      have hEq : trueVal = estVal := Nat.le_antisymm hGe hLe
      unfold practiceModelError at hPos
      rw [hEq, Nat.sub_self, Nat.add_zero] at hPos
      exact Nat.lt_irrefl 0 hPos

theorem practice_loop_zero_of_le :
    ∀ (k trueVal estVal : Nat), practiceModelError trueVal estVal ≤ k →
      practiceModelError trueVal (practiceLoop trueVal k estVal) = 0
  | 0, trueVal, estVal, hLe => Nat.eq_zero_of_le_zero hLe
  | k + 1, trueVal, estVal, hLe => by
    have hNextLe : practiceModelError trueVal (practiceRevise trueVal estVal) ≤ k := by
      cases hErr : practiceModelError trueVal estVal with
      | zero =>
        have hEqE : estVal = trueVal := by
          unfold practiceModelError at hErr
          match Nat.lt_or_ge estVal trueVal with
          | .inl hL =>
            have hS : 0 < trueVal - estVal :=
              @Nat.lt_of_add_lt_add_right 0 (trueVal - estVal) estVal
                (by rw [Nat.zero_add, Naturals.sub_add_cancel (Nat.le_of_lt hL)]; exact hL)
            have hPosZ : 0 < (trueVal - estVal) + (estVal - trueVal) :=
              Nat.lt_of_lt_of_le hS (Nat.le_add_right _ _)
            exact absurd (hErr ▸ hPosZ) (Nat.lt_irrefl 0)
          | .inr hG =>
            match Nat.lt_or_ge trueVal estVal with
            | .inl hR =>
              have hS : 0 < estVal - trueVal :=
                @Nat.lt_of_add_lt_add_right 0 (estVal - trueVal) trueVal
                  (by rw [Nat.zero_add, Naturals.sub_add_cancel (Nat.le_of_lt hR)]; exact hR)
              have hPosZ : 0 < (trueVal - estVal) + (estVal - trueVal) :=
                Nat.lt_of_lt_of_le hS (Nat.le_add_left _ _)
              exact absurd (hErr ▸ hPosZ) (Nat.lt_irrefl 0)
            | .inr hL2 => exact Nat.le_antisymm hL2 hG
        have hRev : practiceRevise trueVal estVal = estVal := by
          unfold practiceRevise practiceSignProbe
          rw [hEqE, if_neg (Nat.lt_irrefl _), if_neg (Nat.lt_irrefl _)]
        rw [hRev, hErr]
        exact Nat.zero_le k
      | succ err' =>
        have hPos : 0 < practiceModelError trueVal estVal := by
          rw [hErr]; exact Nat.zero_lt_succ err'
        have hLt := practice_step_shrinks_error trueVal estVal hPos
        exact Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hLt hLe)
    exact practice_loop_zero_of_le k trueVal (practiceRevise trueVal estVal) hNextLe

/-- **Active Practice Probe Reduces Model Error (`active_practice_probe_reduces_model_error`, `0` axioms):**
Combining `Kernel.Modal.widening_refines_separates` over `(passiveObs, probeObs)` with the
abstract directional discrepancy-sign stepping loop (`practiceSignProbe` / `practiceRevise`), active
probing breaks the passive `FiberSplit`, strictly shrinks `practiceModelError` at every misaligned
step, and converges to zero error in `practiceModelError trueVal estVal` cycles. (Noisy Bayesian
posterior updating from fiber-splitting probes is modeled in `C6c` of `sim_sd2.py`.) -/
theorem active_practice_probe_reduces_model_error {Sit Obs ProbeOut : Type}
    (passiveObs : Sit → Obs) (probeObs : Sit → ProbeOut) (viable : Sit → Prop)
    {sGood sBad : Sit}
    (hCoarse : passiveObs sGood = passiveObs sBad) (hGood : viable sGood) (hBad : ¬ viable sBad)
    (hExactRefined :
      ∃ cert : Sit → Prop,
        Closed (fun a b => passiveObs a = passiveObs b ∧ probeObs a = probeObs b) cert ∧
        ∀ s, cert s ↔ viable s)
    (trueVal estVal : Nat) :
    ActivePracticeErrorReductionWitness passiveObs probeObs viable trueVal estVal := by
  have hWide := widening_refines_separates
    (AgreeCoarse := fun a b => passiveObs a = passiveObs b)
    (AgreeWide := fun a b => passiveObs a = passiveObs b ∧ probeObs a = probeObs b)
    (PropU := viable)
    (fun _ _ h => h.1) hCoarse hGood hBad hExactRefined
  exact {
    coarseSplitBrokenByProbe := ⟨fun cert hCl => by
      intro hBoth
      rcases hWide.2.1 with hNo
      exact hNo ⟨cert, hCl, fun s => ⟨fun hC => hBoth.2 s hC, fun hV => hBoth.1 s hV⟩⟩,
      hWide.2.2.2⟩
    singleCycleStrictlyShrinks := fun hPos => practice_step_shrinks_error trueVal estVal hPos
    convergesToZeroError := practice_loop_zero_of_le _ trueVal estVal (Nat.le_refl _)
  }

/-- Finite prefix of `T` passing practice cycles. -/
def practicePrefix : Nat → (Nat → Bool) → List Bool
  | 0, _ => []
  | n + 1, tr => tr 0 :: practicePrefix n (fun k => tr (k + 1))

/-- Non-stationary regime shift trace passing `0 .. T - 1` (`true`) and failing at `T` (`false`). -/
def delayedPracticeShiftTrace (T : Nat) : Nat → Bool :=
  fun n => Nat.ble (n + 1) T

theorem practicePrefix_delayedShift_eq (T : Nat) :
    practicePrefix T (fun _ => true) = practicePrefix T (delayedPracticeShiftTrace T) := by
  induction T with
  | zero => rfl
  | succ k ih =>
    have hHead : delayedPracticeShiftTrace (k + 1) 0 = true := rfl
    have hTail : (fun m => delayedPracticeShiftTrace (k + 1) (m + 1)) =
        delayedPracticeShiftTrace k := rfl
    show true :: practicePrefix k (fun _ => true) =
      delayedPracticeShiftTrace (k + 1) 0 ::
        practicePrefix k (fun m => delayedPracticeShiftTrace (k + 1) (m + 1))
    rw [hHead, hTail, ih]

theorem delayedPracticeShift_at_self (T : Nat) :
    delayedPracticeShiftTrace T T = false := by
  induction T with
  | zero => rfl
  | succ k ih => exact ih

/-- Named Prop-witness (`Gate 3b`) for `验 ⊭` (`NEVER_CERTIFIED_BY_FINITE_LOGS`) over finite
practice cycles. -/
structure FinitePracticeHorizonBoundary (T : Nat) : Prop where
  noExactPrefixCert :
    ∀ cert : (Nat → Bool) → Prop,
      Closed (fun a b => practicePrefix T a = practicePrefix T b) cert →
      ¬ ((∀ tr, (∀ n, tr n = true) → cert tr) ∧ (∀ tr, cert tr → (∀ n, tr n = true)))
  soundRefuterPassesShift :
    ∀ refutes : List Bool → Bool,
      (∀ tr, (∀ n, tr n = true) → refutes (practicePrefix T tr) = false) →
      refutes (practicePrefix T (delayedPracticeShiftTrace T)) = false

/-- **Finite Practice Cycles Never Certify Final Truth (`finite_practice_cycles_never_certify_final_truth`, `0` axioms, `验 ⊭`):**
Via `Becoming.FinitePrefixFirewall`, no finite `T`-cycle practice log certifies permanent truth and
every sound finite-prefix refuter passes a delayed regime shift at `T`. -/
theorem finite_practice_cycles_never_certify_final_truth (T : Nat) :
    FinitePracticeHorizonBoundary T :=
  have hYes : ∀ n, (fun _ : Nat => true) n = true := fun _ => rfl
  have hNo : ¬ (∀ n, delayedPracticeShiftTrace T n = true) := fun hAll =>
    Bool.noConfusion ((delayedPracticeShift_at_self T).symm.trans (hAll T))
  { noExactPrefixCert := fun cert hClosed =>
      (FinitePrefixFirewall.agree_refutes_exact_classifier
        (Agree := fun a b => practicePrefix T a = practicePrefix T b)
        (practicePrefix_delayedShift_eq T) hYes hNo cert hClosed).2.2
    soundRefuterPassesShift := fun refutes hSound =>
      FinitePrefixFirewall.sound_prefix_monitor_passes_bad
        practicePrefix T (practicePrefix_delayedShift_eq T) hYes refutes hSound }

/-! ## 4. Two-Factor Qualitative Contradiction Antagonism (`矛盾论`) -/

/-- Two-factor qualitative contradiction state combining substrate survival compatibility with
institutional/epistemic error-correction openness. -/
structure QualitativeContradictionState where
  minSurvivalA : Nat
  minSurvivalB : Nat
  sharedSurvivalSpace : Nat
  errorCorrectionOpen : Bool

def CoreSurvivalCompatible (s : QualitativeContradictionState) : Prop :=
  s.minSurvivalA + s.minSurvivalB ≤ s.sharedSurvivalSpace

def CoreSurvivalIncompatible (s : QualitativeContradictionState) : Prop :=
  s.sharedSurvivalSpace < s.minSurvivalA + s.minSurvivalB

def ErrorCorrectionOpen (s : QualitativeContradictionState) : Prop :=
  s.errorCorrectionOpen = true

def ErrorCorrectionClosed (s : QualitativeContradictionState) : Prop :=
  s.errorCorrectionOpen = false

def IsNonAntagonisticQualitative (s : QualitativeContradictionState) : Prop :=
  CoreSurvivalCompatible s ∧ ErrorCorrectionOpen s

def IsAntagonisticQualitative (s : QualitativeContradictionState) : Prop :=
  CoreSurvivalIncompatible s ∨ ErrorCorrectionClosed s

/-- **Two-Factor Qualitative Contradiction Antagonism (`qualitative_contradiction_antagonism_iff`, `0` axioms):**
Constructively proves (without `Classical.em` or `by_cases`) that qualitative antagonism
(`CoreSurvivalIncompatible s ∨ ErrorCorrectionClosed s`) holds if and only if joint non-antagonistic
coexistence (`CoreSurvivalCompatible s ∧ ErrorCorrectionOpen s`) fails. -/
theorem qualitative_contradiction_antagonism_iff (s : QualitativeContradictionState) :
    IsAntagonisticQualitative s ↔ ¬ IsNonAntagonisticQualitative s := by
  constructor
  · rintro (hIncomp | hClosed) ⟨hComp, hOpen⟩
    · exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hIncomp hComp)
    · exact Bool.noConfusion (hClosed.symm.trans hOpen)
  · intro hNotNon
    match Nat.lt_or_ge s.sharedSurvivalSpace (s.minSurvivalA + s.minSurvivalB) with
    | .inl hIncomp => exact Or.inl hIncomp
    | .inr hComp =>
      match hErr : s.errorCorrectionOpen with
      | true => exact False.elim (hNotNon ⟨hComp, hErr⟩)
      | false => exact Or.inr hErr

end ReflexiveEpistemicGame.MultiFrontBlottoAndEndogenousProtraction
