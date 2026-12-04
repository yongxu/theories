import Mathlib.Data.Real.Basic
import Mathlib.Tactic
import ObservationalChannels.ObservationalFidelity

/-!
# Finite-Tree Anytime-Valid Ville Supermartingale Inequality (`ConstructiveSynthesis.Ville`)

Wave 3B Pillar 5a, 28 November 2026.

Formalizes finite-horizon probability trees, exact first-crossing stopping, anytime-valid
Ville maximal inequalities for nonnegative supermartingales, exact sharpness attainment,
and the composite-null Krichevsky–Trofimov / predictable-bet Bernoulli e-process bridge
certifying the binary-observation branch of the runtime sequential auditor
(`guarded_alignment/trajectory_audit.py`; Python also accepts fractional `[0, 1]`
observations via linear interpolation).

## Representation Convention
Histories `h : List Obs` are stored in reverse chronological order (`[]` is time `0`,
and `o :: h` extends history `h` by next observation `o : Obs`). Earlier prefixes of a
trajectory therefore coincide with tails `h.drop k`, making first-crossing predicates and
stopped processes structural recursions on `List Obs`.

## Main Results
1. **Finite Probability Tree Expectations (`treeExp`, `treeProb`):**
   Exact expectation and event-probability functionals over arbitrary history-dependent
   finite transition kernels `K : List Obs → ObservationalFidelity.FinDist Obs`, with
   monotonicity, linearity, constant preservation, and additive-slack induction
   (`treeExp_le_of_supermartingale`, `treeExp_le_of_additive_slack`).
2. **First-Crossing Freezing (`crossed`, `stoppedWealth`):**
   Exact prefix-crossing predicate (`crossed_iff_exists_drop`), monotonicity in horizon
   (`treeProb_crossed_mono_horizon`), and freezing at first crossing preserving the
   supermartingale property even when the drift condition is assumed only on live
   (un-crossed) histories (`stoppedWealth_supermartingale_step`).
3. **Flagship Anytime-Valid Ville Maximal Inequality (`anytime_ville_inequality`):**
   For every horizon `T : ℕ` (including `T = 0`), every `α > 0`, and every nonnegative
   supermartingale `M` with `M [] ≤ 1`,
   `treeProb K (crossed M (1 / α)) [] T ≤ α`.
   Tightness is witnessed by `anytime_ville_inequality_sharp`, attaining exact equality `= α`
   for every `α ∈ (0, 1)`.
4. **Runtime Bernoulli / Krichevsky–Trofimov e-Process Bridge
   (`kt_bernoulli_eprocess_is_supermartingale`, `kt_bernoulli_eprocess_anytime_valid`,
   `kt_jeffreys_eprocess_anytime_valid`):**
   Proves that under any composite null `(K h).w true ≤ p₀` (`0 < p₀ < 1`), any predictable
   betting forecast `p₀ ≤ pHat h ≤ 1` (including the capped Jeffreys / KT predictor)
   generates a nonnegative supermartingale obeying Ville's inequality at every horizon `T`.

All declarations are named and non-private, use no `lemma`, `class`, `opaque`, `sorry`,
`admit`, `axiom`, `unsafe`, or `native_decide`, contain zero forbidden market words, and
depend only on Lean's standard axioms via Mathlib.
-/

namespace ConstructiveSynthesis.Ville

open scoped BigOperators
open Classical

/-! ## 1. Finite Probability Tree & Expectation Functional -/

/-- Exact path probability of reverse-chronological history `h` under kernel `K`. -/
noncomputable def pathProb {Obs : Type*} [Fintype Obs]
    (K : List Obs → ObservationalFidelity.FinDist Obs) (h : List Obs) : ℝ :=
  List.rec 1 (fun o h' acc => acc * (K h').w o) h

theorem pathProb_nonneg {Obs : Type*} [Fintype Obs]
    (K : List Obs → ObservationalFidelity.FinDist Obs) (h : List Obs) :
    0 ≤ pathProb K h := by
  induction h with
  | nil =>
      exact zero_le_one
  | cons o h ih =>
      exact mul_nonneg ih ((K h).nonneg o)

/-- Conditional expectation of `f` over the next `n` steps of transition kernel `K`,
starting from history `h`. -/
noncomputable def treeExp {Obs : Type*} [Fintype Obs]
    (K : List Obs → ObservationalFidelity.FinDist Obs)
    (f : List Obs → ℝ) (h : List Obs) (n : ℕ) : ℝ :=
  Nat.rec f (fun _ ih h' => ∑ o : Obs, (K h').w o * ih (o :: h')) n h

theorem treeExp_zero {Obs : Type*} [Fintype Obs]
    (K : List Obs → ObservationalFidelity.FinDist Obs)
    (f : List Obs → ℝ) (h : List Obs) :
    treeExp K f h 0 = f h :=
  rfl

theorem treeExp_succ {Obs : Type*} [Fintype Obs]
    (K : List Obs → ObservationalFidelity.FinDist Obs)
    (f : List Obs → ℝ) (h : List Obs) (n : ℕ) :
    treeExp K f h (n + 1) = ∑ o : Obs, (K h).w o * treeExp K f (o :: h) n :=
  rfl

theorem treeExp_const {Obs : Type*} [Fintype Obs]
    (K : List Obs → ObservationalFidelity.FinDist Obs)
    (c : ℝ) (h : List Obs) (n : ℕ) :
    treeExp K (fun _ => c) h n = c := by
  induction n generalizing h with
  | zero =>
      rfl
  | succ n ih =>
      rw [treeExp_succ]
      simp only [ih, ← Finset.sum_mul, (K h).sum_eq_one, one_mul]

theorem treeExp_one {Obs : Type*} [Fintype Obs]
    (K : List Obs → ObservationalFidelity.FinDist Obs)
    (h : List Obs) (n : ℕ) :
    treeExp K (fun _ => 1) h n = 1 :=
  treeExp_const K 1 h n

theorem treeExp_mono {Obs : Type*} [Fintype Obs]
    (K : List Obs → ObservationalFidelity.FinDist Obs)
    {f g : List Obs → ℝ} (hfg : ∀ h', f h' ≤ g h') (h : List Obs) (n : ℕ) :
    treeExp K f h n ≤ treeExp K g h n := by
  induction n generalizing h with
  | zero =>
      exact hfg h
  | succ n ih =>
      rw [treeExp_succ, treeExp_succ]
      exact Finset.sum_le_sum fun o _ =>
        mul_le_mul_of_nonneg_left (ih (o :: h)) ((K h).nonneg o)

theorem treeExp_congr {Obs : Type*} [Fintype Obs]
    (K : List Obs → ObservationalFidelity.FinDist Obs)
    {f g : List Obs → ℝ} (hfg : ∀ h', f h' = g h') (h : List Obs) (n : ℕ) :
    treeExp K f h n = treeExp K g h n := by
  induction n generalizing h with
  | zero =>
      exact hfg h
  | succ n ih =>
      rw [treeExp_succ, treeExp_succ]
      exact Finset.sum_congr rfl fun o _ => by rw [ih (o :: h)]

theorem treeExp_nonneg {Obs : Type*} [Fintype Obs]
    (K : List Obs → ObservationalFidelity.FinDist Obs)
    {f : List Obs → ℝ} (hf : ∀ h', 0 ≤ f h') (h : List Obs) (n : ℕ) :
    0 ≤ treeExp K f h n := by
  calc
    (0 : ℝ) = treeExp K (fun _ => 0) h n := (treeExp_const K 0 h n).symm
    _ ≤ treeExp K f h n := treeExp_mono K hf h n

theorem treeExp_add {Obs : Type*} [Fintype Obs]
    (K : List Obs → ObservationalFidelity.FinDist Obs)
    (f g : List Obs → ℝ) (h : List Obs) (n : ℕ) :
    treeExp K (fun h' => f h' + g h') h n = treeExp K f h n + treeExp K g h n := by
  induction n generalizing h with
  | zero =>
      rfl
  | succ n ih =>
      rw [treeExp_succ, treeExp_succ, treeExp_succ]
      simp only [ih, mul_add, Finset.sum_add_distrib]

theorem treeExp_smul {Obs : Type*} [Fintype Obs]
    (K : List Obs → ObservationalFidelity.FinDist Obs)
    (c : ℝ) (f : List Obs → ℝ) (h : List Obs) (n : ℕ) :
    treeExp K (fun h' => c * f h') h n = c * treeExp K f h n := by
  induction n generalizing h with
  | zero =>
      rfl
  | succ n ih =>
      rw [treeExp_succ, treeExp_succ]
      simp only [ih]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun o _ => ?_
      ring

/-- Probability of history predicate `E` after `n` transitions from history `h`. -/
noncomputable def treeProb {Obs : Type*} [Fintype Obs]
    (K : List Obs → ObservationalFidelity.FinDist Obs)
    (E : List Obs → Prop) (h : List Obs) (n : ℕ) : ℝ :=
  treeExp K (fun h' => if E h' then 1 else 0) h n

theorem treeProb_nonneg {Obs : Type*} [Fintype Obs]
    (K : List Obs → ObservationalFidelity.FinDist Obs)
    (E : List Obs → Prop) (h : List Obs) (n : ℕ) :
    0 ≤ treeProb K E h n :=
  treeExp_nonneg K (fun h' => by split_ifs <;> norm_num) h n

theorem treeProb_le_one {Obs : Type*} [Fintype Obs]
    (K : List Obs → ObservationalFidelity.FinDist Obs)
    (E : List Obs → Prop) (h : List Obs) (n : ℕ) :
    treeProb K E h n ≤ 1 := by
  calc
    treeProb K E h n ≤ treeExp K (fun _ => 1) h n :=
      treeExp_mono K (fun h' => by split_ifs <;> norm_num) h n
    _ = 1 := treeExp_one K h n

theorem treeProb_mono {Obs : Type*} [Fintype Obs]
    (K : List Obs → ObservationalFidelity.FinDist Obs)
    {E₁ E₂ : List Obs → Prop} (hE : ∀ h', E₁ h' → E₂ h') (h : List Obs) (n : ℕ) :
    treeProb K E₁ h n ≤ treeProb K E₂ h n :=
  treeExp_mono K (fun h' => by
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (hE h' h1) h2
    · norm_num
    · exact le_rfl) h n

theorem treeProb_congr {Obs : Type*} [Fintype Obs]
    (K : List Obs → ObservationalFidelity.FinDist Obs)
    {E₁ E₂ : List Obs → Prop} (hE : ∀ h', E₁ h' ↔ E₂ h') (h : List Obs) (n : ℕ) :
    treeProb K E₁ h n = treeProb K E₂ h n :=
  treeExp_congr K (fun h' => by simp only [hE h']) h n

/-! ## 2. First-Crossing Predicate, Stopped Process, & Supermartingale Laws -/

/-- `crossed M thresh h` holds iff the adapted process `M` reached or exceeded `thresh`
at some prefix along history `h` (including time `0` at `[]`). -/
def crossed {Obs : Type*} (M : List Obs → ℝ) (thresh : ℝ) (h : List Obs) : Prop :=
  List.rec (thresh ≤ M []) (fun o h' ih => ih ∨ thresh ≤ M (o :: h')) h

theorem crossed_step_mono {Obs : Type*} (M : List Obs → ℝ) (thresh : ℝ)
    {h : List Obs} (hc : crossed M thresh h) (o : Obs) :
    crossed M thresh (o :: h) :=
  Or.inl hc

theorem crossed_of_ge {Obs : Type*} (M : List Obs → ℝ) (thresh : ℝ)
    {h : List Obs} (hle : thresh ≤ M h) :
    crossed M thresh h := by
  cases h with
  | nil => exact hle
  | cons o h' => exact Or.inr hle

/-- Exact prefix characterization: `crossed M thresh h` holds iff `thresh ≤ M (h.drop k)`
at some earlier prefix index `k ≤ h.length`. -/
theorem crossed_iff_exists_drop {Obs : Type*} (M : List Obs → ℝ) (thresh : ℝ) (h : List Obs) :
    crossed M thresh h ↔ ∃ k ≤ h.length, thresh ≤ M (h.drop k) := by
  induction h with
  | nil =>
      constructor
      · intro h0
        exact ⟨0, le_rfl, h0⟩
      · rintro ⟨k, hk, hM⟩
        have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
        subst hk0
        exact hM
  | cons o h ih =>
      constructor
      · intro hc
        rcases hc with hc | hc
        · obtain ⟨k, hk, hM⟩ := ih.mp hc
          exact ⟨k + 1, Nat.succ_le_succ hk, hM⟩
        · exact ⟨0, Nat.zero_le _, hc⟩
      · rintro ⟨k, hk, hM⟩
        cases k with
        | zero =>
            exact Or.inr hM
        | succ k' =>
            exact Or.inl (ih.mpr ⟨k', Nat.le_of_succ_le_succ hk, hM⟩)

/-- Pointwise order-equivalent thresholds yield identical crossing events at every history. -/
theorem crossed_congr_iff {Obs : Type*} {M₁ M₂ : List Obs → ℝ} {thresh₁ thresh₂ : ℝ}
    (hiff : ∀ h, thresh₁ ≤ M₁ h ↔ thresh₂ ≤ M₂ h) (h : List Obs) :
    crossed M₁ thresh₁ h ↔ crossed M₂ thresh₂ h := by
  induction h with
  | nil =>
      exact hiff []
  | cons o h ih =>
      exact or_congr ih (hiff (o :: h))

theorem treeProb_crossed_mono_step {Obs : Type*} [Fintype Obs]
    (K : List Obs → ObservationalFidelity.FinDist Obs)
    (M : List Obs → ℝ) (thresh : ℝ) (h : List Obs) (n : ℕ) :
    treeProb K (crossed M thresh) h n ≤ treeProb K (crossed M thresh) h (n + 1) := by
  induction n generalizing h with
  | zero =>
      unfold treeProb
      rw [treeExp_zero, treeExp_succ]
      simp only [treeExp_zero]
      by_cases hc : crossed M thresh h
      · rw [if_pos hc]
        have hsum :
            ∑ o : Obs, (K h).w o * (if crossed M thresh (o :: h) then (1 : ℝ) else 0) = 1 := by
          calc
            ∑ o : Obs, (K h).w o * (if crossed M thresh (o :: h) then (1 : ℝ) else 0)
                = ∑ o : Obs, (K h).w o := Finset.sum_congr rfl fun o _ => by
                    rw [if_pos (crossed_step_mono M thresh hc o), mul_one]
            _ = 1 := (K h).sum_eq_one
        rw [hsum]
      · rw [if_neg hc]
        exact Finset.sum_nonneg fun o _ =>
          mul_nonneg ((K h).nonneg o) (by split_ifs <;> norm_num)
  | succ n ih =>
      unfold treeProb
      rw [treeExp_succ, treeExp_succ]
      exact Finset.sum_le_sum fun o _ =>
        mul_le_mul_of_nonneg_left (ih (o :: h)) ((K h).nonneg o)

theorem treeProb_crossed_mono_horizon {Obs : Type*} [Fintype Obs]
    (K : List Obs → ObservationalFidelity.FinDist Obs)
    (M : List Obs → ℝ) (thresh : ℝ) (h : List Obs) {T₁ T₂ : ℕ} (hT : T₁ ≤ T₂) :
    treeProb K (crossed M thresh) h T₁ ≤ treeProb K (crossed M thresh) h T₂ := by
  induction hT with
  | refl =>
      exact le_rfl
  | step _ ih =>
      exact le_trans ih (treeProb_crossed_mono_step K M thresh h _)

/-- Process `M` frozen at its first crossing of `thresh`. Once `crossed M thresh h` holds,
all extensions retain the frozen first-crossing value. -/
noncomputable def stoppedWealth {Obs : Type*} (M : List Obs → ℝ) (thresh : ℝ)
    (h : List Obs) : ℝ :=
  List.rec (M []) (fun o h' ih => if crossed M thresh h' then ih else M (o :: h')) h

theorem stoppedWealth_cons {Obs : Type*} (M : List Obs → ℝ) (thresh : ℝ)
    (o : Obs) (h : List Obs) :
    stoppedWealth M thresh (o :: h) =
      if crossed M thresh h then stoppedWealth M thresh h else M (o :: h) :=
  rfl

theorem stoppedWealth_of_not_crossed {Obs : Type*} (M : List Obs → ℝ) (thresh : ℝ)
    {h : List Obs} (hnc : ¬ crossed M thresh h) :
    stoppedWealth M thresh h = M h := by
  cases h with
  | nil =>
      rfl
  | cons o h' =>
      have hnc' : ¬ crossed M thresh h' := fun hc => hnc (Or.inl hc)
      rw [stoppedWealth_cons, if_neg hnc']

theorem stoppedWealth_step_of_crossed {Obs : Type*} (M : List Obs → ℝ) (thresh : ℝ)
    {h : List Obs} (hc : crossed M thresh h) (o : Obs) :
    stoppedWealth M thresh (o :: h) = stoppedWealth M thresh h := by
  rw [stoppedWealth_cons, if_pos hc]

theorem stoppedWealth_step_of_not_crossed {Obs : Type*} (M : List Obs → ℝ) (thresh : ℝ)
    {h : List Obs} (hnc : ¬ crossed M thresh h) (o : Obs) :
    stoppedWealth M thresh (o :: h) = M (o :: h) := by
  rw [stoppedWealth_cons, if_neg hnc]

theorem thresh_le_stoppedWealth_of_crossed {Obs : Type*} (M : List Obs → ℝ) (thresh : ℝ)
    {h : List Obs} (hc : crossed M thresh h) :
    thresh ≤ stoppedWealth M thresh h := by
  induction h with
  | nil =>
      exact hc
  | cons o h' ih =>
      by_cases hc' : crossed M thresh h'
      · rw [stoppedWealth_step_of_crossed M thresh hc' o]
        exact ih hc'
      · rw [stoppedWealth_step_of_not_crossed M thresh hc' o]
        exact hc.resolve_left hc'

theorem stoppedWealth_nonneg {Obs : Type*} (M : List Obs → ℝ) (thresh : ℝ)
    (hnonneg : ∀ h, 0 ≤ M h) (h : List Obs) :
    0 ≤ stoppedWealth M thresh h := by
  induction h with
  | nil =>
      exact hnonneg []
  | cons o h' ih =>
      rw [stoppedWealth_cons]
      split_ifs
      · exact ih
      · exact hnonneg (o :: h')

theorem thresh_mul_indicator_le_stoppedWealth {Obs : Type*} (M : List Obs → ℝ) (thresh : ℝ)
    (hnonneg : ∀ h, 0 ≤ M h) (h : List Obs) :
    thresh * (if crossed M thresh h then (1 : ℝ) else 0) ≤ stoppedWealth M thresh h := by
  by_cases hc : crossed M thresh h
  · rw [if_pos hc, mul_one]
    exact thresh_le_stoppedWealth_of_crossed M thresh hc
  · rw [if_neg hc, mul_zero]
    exact stoppedWealth_nonneg M thresh hnonneg h

/-- An adapted process `M` is a nonnegative supermartingale under transition kernel `K`. -/
def IsNonnegSupermartingale {Obs : Type*} [Fintype Obs]
    (K : List Obs → ObservationalFidelity.FinDist Obs)
    (M : List Obs → ℝ) : Prop :=
  (∀ h, 0 ≤ M h) ∧ (∀ h, ∑ o : Obs, (K h).w o * M (o :: h) ≤ M h)

/-- Freezing at first crossing preserves the one-step supermartingale inequality globally,
requiring the one-step drift bound on `M` only at live (un-crossed) histories. -/
theorem stoppedWealth_supermartingale_step {Obs : Type*} [Fintype Obs]
    (K : List Obs → ObservationalFidelity.FinDist Obs)
    (M : List Obs → ℝ) (thresh : ℝ)
    (hlive : ∀ h, ¬ crossed M thresh h → ∑ o : Obs, (K h).w o * M (o :: h) ≤ M h)
    (h : List Obs) :
    ∑ o : Obs, (K h).w o * stoppedWealth M thresh (o :: h) ≤ stoppedWealth M thresh h := by
  by_cases hc : crossed M thresh h
  · calc
      ∑ o : Obs, (K h).w o * stoppedWealth M thresh (o :: h)
          = ∑ o : Obs, (K h).w o * stoppedWealth M thresh h :=
            Finset.sum_congr rfl fun o _ => by
              rw [stoppedWealth_step_of_crossed M thresh hc o]
      _ = (∑ o : Obs, (K h).w o) * stoppedWealth M thresh h := (Finset.sum_mul _ _ _).symm
      _ = stoppedWealth M thresh h := by rw [(K h).sum_eq_one, one_mul]
      _ ≤ stoppedWealth M thresh h := le_rfl
  · calc
      ∑ o : Obs, (K h).w o * stoppedWealth M thresh (o :: h)
          = ∑ o : Obs, (K h).w o * M (o :: h) :=
            Finset.sum_congr rfl fun o _ => by
              rw [stoppedWealth_step_of_not_crossed M thresh hc o]
      _ ≤ M h := hlive h hc
      _ = stoppedWealth M thresh h := (stoppedWealth_of_not_crossed M thresh hc).symm

theorem stoppedWealth_isNonnegSupermartingale {Obs : Type*} [Fintype Obs]
    (K : List Obs → ObservationalFidelity.FinDist Obs)
    (M : List Obs → ℝ) (thresh : ℝ)
    (hsm : IsNonnegSupermartingale K M) :
    IsNonnegSupermartingale K (stoppedWealth M thresh) :=
  ⟨stoppedWealth_nonneg M thresh hsm.1,
    stoppedWealth_supermartingale_step K M thresh (fun h _ => hsm.2 h)⟩

/-- General additive-slack supermartingale bound over `n` steps of the tree. -/
theorem treeExp_le_of_additive_slack {Obs : Type*} [Fintype Obs]
    (K : List Obs → ObservationalFidelity.FinDist Obs)
    (S : List Obs → ℝ) (ε : ℝ)
    (hstep : ∀ h, ∑ o : Obs, (K h).w o * S (o :: h) ≤ S h + ε)
    (h : List Obs) (n : ℕ) :
    treeExp K S h n ≤ S h + (n : ℝ) * ε := by
  induction n generalizing h with
  | zero =>
      simp [treeExp_zero]
  | succ n ih =>
      calc
        treeExp K S h (n + 1)
            = ∑ o : Obs, (K h).w o * treeExp K S (o :: h) n := rfl
        _ ≤ ∑ o : Obs, (K h).w o * (S (o :: h) + (n : ℝ) * ε) :=
            Finset.sum_le_sum fun o _ =>
              mul_le_mul_of_nonneg_left (ih (o :: h)) ((K h).nonneg o)
        _ = (∑ o : Obs, (K h).w o * S (o :: h)) +
              (∑ o : Obs, (K h).w o) * ((n : ℝ) * ε) := by
            simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
        _ = (∑ o : Obs, (K h).w o * S (o :: h)) + (n : ℝ) * ε := by
            rw [(K h).sum_eq_one, one_mul]
        _ ≤ (S h + ε) + (n : ℝ) * ε := by linarith [hstep h]
        _ = S h + ((n + 1 : ℕ) : ℝ) * ε := by push_cast; ring

/-- Zero-slack supermartingale expectation contraction over any horizon `n : ℕ`. -/
theorem treeExp_le_of_supermartingale {Obs : Type*} [Fintype Obs]
    (K : List Obs → ObservationalFidelity.FinDist Obs)
    (S : List Obs → ℝ)
    (hstep : ∀ h, ∑ o : Obs, (K h).w o * S (o :: h) ≤ S h)
    (h : List Obs) (n : ℕ) :
    treeExp K S h n ≤ S h := by
  have h0 := treeExp_le_of_additive_slack K S 0
    (fun h' => by simpa only [add_zero] using hstep h') h n
  simpa only [mul_zero, add_zero] using h0

/-- Expected stopped wealth at any horizon `T : ℕ` never exceeds initial wealth `M []`. -/
theorem treeExp_stopped_le {Obs : Type*} [Fintype Obs]
    (K : List Obs → ObservationalFidelity.FinDist Obs)
    (M : List Obs → ℝ) (thresh : ℝ)
    (hlive : ∀ h, ¬ crossed M thresh h → ∑ o : Obs, (K h).w o * M (o :: h) ≤ M h)
    (T : ℕ) :
    treeExp K (stoppedWealth M thresh) [] T ≤ M [] :=
  treeExp_le_of_supermartingale K (stoppedWealth M thresh)
    (stoppedWealth_supermartingale_step K M thresh hlive) [] T

/-! ## 3. Anytime-Valid Ville Maximal Inequality & Exact Sharpness -/

/-- General threshold form of Ville's maximal inequality requiring the supermartingale
drift inequality only on live (un-crossed) histories. -/
theorem ville_inequality_live {Obs : Type*} [Fintype Obs]
    (K : List Obs → ObservationalFidelity.FinDist Obs)
    (M : List Obs → ℝ) {thresh : ℝ} (hthresh : 0 < thresh)
    (hnonneg : ∀ h, 0 ≤ M h)
    (hlive : ∀ h, ¬ crossed M thresh h → ∑ o : Obs, (K h).w o * M (o :: h) ≤ M h)
    (T : ℕ) :
    treeProb K (crossed M thresh) [] T ≤ M [] / thresh := by
  have hmul : thresh * treeProb K (crossed M thresh) [] T ≤ M [] := by
    calc
      thresh * treeProb K (crossed M thresh) [] T
          = treeExp K (fun h => thresh * (if crossed M thresh h then (1 : ℝ) else 0)) [] T :=
            (treeExp_smul K thresh (fun h => if crossed M thresh h then (1 : ℝ) else 0) [] T).symm
      _ ≤ treeExp K (stoppedWealth M thresh) [] T :=
            treeExp_mono K (thresh_mul_indicator_le_stoppedWealth M thresh hnonneg) [] T
      _ ≤ M [] := treeExp_stopped_le K M thresh hlive T
  exact (le_div_iff₀ hthresh).mpr (by linarith)

/-- Anytime-valid Ville maximal inequality with live-only drift premise, valid for every
horizon `T : ℕ` (including `T = 0`) and every `α > 0`. -/
theorem anytime_ville_inequality_live {Obs : Type*} [Fintype Obs]
    (K : List Obs → ObservationalFidelity.FinDist Obs)
    (M : List Obs → ℝ) {α : ℝ} (hα : 0 < α)
    (hnonneg : ∀ h, 0 ≤ M h) (hinit : M [] ≤ 1)
    (hlive : ∀ h, ¬ crossed M (1 / α) h → ∑ o : Obs, (K h).w o * M (o :: h) ≤ M h)
    (T : ℕ) :
    treeProb K (crossed M (1 / α)) [] T ≤ α := by
  have hthresh : 0 < 1 / α := one_div_pos.mpr hα
  have hbound := ville_inequality_live K M hthresh hnonneg hlive T
  have hdiv : M [] / (1 / α) = M [] * α := by
    rw [one_div, div_inv_eq_mul]
  calc
    treeProb K (crossed M (1 / α)) [] T ≤ M [] / (1 / α) := hbound
    _ = M [] * α := hdiv
    _ ≤ 1 * α := mul_le_mul_of_nonneg_right hinit hα.le
    _ = α := one_mul α

/-- **Flagship Anytime-Valid Ville Maximal Inequality:**
For any finite alphabet `Obs`, any history-dependent transition kernel `K`, any
nonnegative supermartingale `M` with `M [] ≤ 1`, any significance level `α > 0`, and
any horizon `T : ℕ` (including `T = 0`), the probability that `M` ever reaches or
exceeds `1 / α` within `T` steps is at most `α`. -/
theorem anytime_ville_inequality {Obs : Type*} [Fintype Obs]
    (K : List Obs → ObservationalFidelity.FinDist Obs)
    (M : List Obs → ℝ) {α : ℝ} (hα : 0 < α)
    (hsm : IsNonnegSupermartingale K M) (hinit : M [] ≤ 1) (T : ℕ) :
    treeProb K (crossed M (1 / α)) [] T ≤ α :=
  anytime_ville_inequality_live K M hα hsm.1 hinit (fun h _ => hsm.2 h) T

/-- Bernoulli finite distribution on `Bool` with `w true = p` and `w false = 1 - p`. -/
noncomputable def bernoulliDist (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ObservationalFidelity.FinDist Bool where
  w b := if b then p else 1 - p
  nonneg b := by
    cases b
    · simpa using sub_nonneg.mpr hp1
    · simpa using hp0
  sum_eq_one := by
    simp

/-- Sharp one-step all-or-nothing martingale attaining equality in Ville's inequality. -/
noncomputable def sharpVilleWealth (α : ℝ) (h : List Bool) : ℝ :=
  List.rec 1
    (fun o h' ih =>
      List.rec (if o then 1 / α else 0) (fun _ _ _ => ih) h')
    h

theorem sharpVilleWealth_nonneg {α : ℝ} (hα : 0 < α) (h : List Bool) :
    0 ≤ sharpVilleWealth α h := by
  induction h with
  | nil =>
      norm_num [sharpVilleWealth]
  | cons o h ih =>
      cases h with
      | nil =>
          cases o
          · norm_num [sharpVilleWealth]
          · change 0 ≤ 1 / α
            exact (one_div_pos.mpr hα).le
      | cons o' h' =>
          exact ih

theorem sharpVilleWealth_isNonnegSupermartingale {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IsNonnegSupermartingale (fun _ => bernoulliDist α hα0.le hα1.le) (sharpVilleWealth α) := by
  refine ⟨sharpVilleWealth_nonneg hα0, fun h => ?_⟩
  cases h with
  | nil =>
      rw [Fintype.sum_bool]
      change α * (1 / α) + (1 - α) * 0 ≤ 1
      have hαne : α ≠ 0 := hα0.ne'
      field_simp [hαne]
      linarith
  | cons o h' =>
      rw [Fintype.sum_bool]
      change α * sharpVilleWealth α (o :: h') + (1 - α) * sharpVilleWealth α (o :: h') ≤
        sharpVilleWealth α (o :: h')
      linarith

/-- **Exact Sharpness Witness for Ville's Inequality:**
For every `α ∈ (0, 1)`, there exists an explicit finite probability tree and nonnegative
supermartingale starting at `1` whose crossing probability at horizon `T = 1` equals `α`. -/
theorem anytime_ville_inequality_sharp {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let K : List Bool → ObservationalFidelity.FinDist Bool :=
      fun _ => bernoulliDist α hα0.le hα1.le
    IsNonnegSupermartingale K (sharpVilleWealth α) ∧
      sharpVilleWealth α [] = 1 ∧
      treeProb K (crossed (sharpVilleWealth α) (1 / α)) [] 1 = α := by
  refine ⟨sharpVilleWealth_isNonnegSupermartingale hα0 hα1, rfl, ?_⟩
  have h1lt : (1 : ℝ) < 1 / α := (one_lt_div hα0).mpr hα1
  have hnot0 : ¬ crossed (sharpVilleWealth α) (1 / α) [] := by
    change ¬ (1 / α ≤ 1)
    linarith
  have hnotF : ¬ crossed (sharpVilleWealth α) (1 / α) [false] := by
    rintro (hc | hc)
    · exact hnot0 hc
    · change 1 / α ≤ 0 at hc
      have hpos : 0 < 1 / α := one_div_pos.mpr hα0
      linarith
  have hhitT : crossed (sharpVilleWealth α) (1 / α) [true] :=
    Or.inr le_rfl
  unfold treeProb
  rw [treeExp_succ]
  simp only [treeExp_zero, Fintype.sum_bool, bernoulliDist, ↓reduceIte, Bool.false_eq_true]
  rw [if_pos hhitT, if_neg hnotF]
  ring

/-! ## 4. Runtime Predictable-Bet & Krichevsky–Trofimov Bernoulli e-Process Bridge -/

/-- One-step likelihood-ratio betting factor for a binary observation under null rate `p₀`
and predictable forecast `pHat h`. -/
noncomputable def bernoulliBetFactor (p₀ : ℝ) (pHat : List Bool → ℝ)
    (h : List Bool) : Bool → ℝ
  | true => pHat h / p₀
  | false => (1 - pHat h) / (1 - p₀)

theorem bernoulliBetFactor_nonneg {p₀ : ℝ} {pHat : List Bool → ℝ} {h : List Bool}
    (hp₀0 : 0 < p₀) (hp₀1 : p₀ < 1) (hlo : p₀ ≤ pHat h) (hhi : pHat h ≤ 1) (o : Bool) :
    0 ≤ bernoulliBetFactor p₀ pHat h o := by
  cases o with
  | true =>
      exact div_nonneg (le_trans hp₀0.le hlo) hp₀0.le
  | false =>
      exact div_nonneg (sub_nonneg.mpr hhi) (sub_pos.mpr hp₀1).le

/-- Exact composite-null one-step expectation bound: because `pHat h ≥ p₀`, the betting
factor is nondecreasing in the binary outcome, so any null law with `w true ≤ p₀` has
expected factor at most `1`. -/
theorem bernoulliBetFactor_expected_le_one
    (K : List Bool → ObservationalFidelity.FinDist Bool)
    {p₀ : ℝ} {pHat : List Bool → ℝ} {h : List Bool}
    (hp₀0 : 0 < p₀) (hp₀1 : p₀ < 1)
    (hlo : p₀ ≤ pHat h) (hnull : (K h).w true ≤ p₀) :
    ∑ o : Bool, (K h).w o * bernoulliBetFactor p₀ pHat h o ≤ 1 := by
  have hsum1 : (K h).w true + (K h).w false = 1 := by
    simpa only [Fintype.sum_bool] using (K h).sum_eq_one
  have hfalse : (K h).w false = 1 - (K h).w true := by linarith
  have hden : 0 < p₀ * (1 - p₀) := mul_pos hp₀0 (sub_pos.mpr hp₀1)
  have hnum : 0 ≤ (p₀ - (K h).w true) * (pHat h - p₀) :=
    mul_nonneg (sub_nonneg.mpr hnull) (sub_nonneg.mpr hlo)
  have hdiff_nonneg : 0 ≤ ((p₀ - (K h).w true) * (pHat h - p₀)) / (p₀ * (1 - p₀)) :=
    div_nonneg hnum hden.le
  have hident :
      ∑ o : Bool, (K h).w o * bernoulliBetFactor p₀ pHat h o =
        1 - ((p₀ - (K h).w true) * (pHat h - p₀)) / (p₀ * (1 - p₀)) := by
    rw [Fintype.sum_bool, hfalse]
    unfold bernoulliBetFactor
    have hp₀ne : p₀ ≠ 0 := hp₀0.ne'
    have h1p₀ne : 1 - p₀ ≠ 0 := (sub_pos.mpr hp₀1).ne'
    field_simp [hp₀ne, h1p₀ne]
    ring
  linarith

/-- Multiplicative Bernoulli predictable-bet e-process starting from initial wealth `1`. -/
noncomputable def bernoulliEProcess (p₀ : ℝ) (pHat : List Bool → ℝ) (h : List Bool) : ℝ :=
  List.rec 1 (fun o h' acc => acc * bernoulliBetFactor p₀ pHat h' o) h

theorem bernoulliEProcess_cons (p₀ : ℝ) (pHat : List Bool → ℝ) (o : Bool) (h : List Bool) :
    bernoulliEProcess p₀ pHat (o :: h) =
      bernoulliEProcess p₀ pHat h * bernoulliBetFactor p₀ pHat h o :=
  rfl

theorem bernoulliEProcess_nonneg {p₀ : ℝ} {pHat : List Bool → ℝ}
    (hp₀0 : 0 < p₀) (hp₀1 : p₀ < 1)
    (hbounds : ∀ h, p₀ ≤ pHat h ∧ pHat h ≤ 1) (h : List Bool) :
    0 ≤ bernoulliEProcess p₀ pHat h := by
  induction h with
  | nil =>
      exact zero_le_one
  | cons o h ih =>
      exact mul_nonneg ih
        (bernoulliBetFactor_nonneg hp₀0 hp₀1 (hbounds h).1 (hbounds h).2 o)

/-- **Composite-Null Runtime e-Process Supermartingale Theorem:**
For binary observations under ANY composite null kernel `∀ h, (K h).w true ≤ p₀`
(`0 < p₀ < 1`) and ANY predictable forecast `p₀ ≤ pHat h ≤ 1`, the multiplicative
betting e-process is a genuine nonnegative supermartingale. -/
theorem kt_bernoulli_eprocess_is_supermartingale
    (K : List Bool → ObservationalFidelity.FinDist Bool)
    {p₀ : ℝ} (pHat : List Bool → ℝ)
    (hp₀0 : 0 < p₀) (hp₀1 : p₀ < 1)
    (hbounds : ∀ h, p₀ ≤ pHat h ∧ pHat h ≤ 1)
    (hnull : ∀ h, (K h).w true ≤ p₀) :
    IsNonnegSupermartingale K (bernoulliEProcess p₀ pHat) := by
  refine ⟨bernoulliEProcess_nonneg hp₀0 hp₀1 hbounds, fun h => ?_⟩
  have hMnn : 0 ≤ bernoulliEProcess p₀ pHat h :=
    bernoulliEProcess_nonneg hp₀0 hp₀1 hbounds h
  have hfac := bernoulliBetFactor_expected_le_one K hp₀0 hp₀1 (hbounds h).1 (hnull h)
  calc
    ∑ o : Bool, (K h).w o * bernoulliEProcess p₀ pHat (o :: h)
        = ∑ o : Bool, bernoulliEProcess p₀ pHat h *
            ((K h).w o * bernoulliBetFactor p₀ pHat h o) :=
          Finset.sum_congr rfl fun o _ => by
            rw [bernoulliEProcess_cons]
            ring
    _ = bernoulliEProcess p₀ pHat h *
          ∑ o : Bool, (K h).w o * bernoulliBetFactor p₀ pHat h o :=
          (Finset.mul_sum _ _ _).symm
    _ ≤ bernoulliEProcess p₀ pHat h * 1 := mul_le_mul_of_nonneg_left hfac hMnn
    _ = bernoulliEProcess p₀ pHat h := mul_one _

/-- **Anytime-Valid Composite-Null Certification:**
Any predictable-bet Bernoulli e-process (`p₀ ≤ pHat h ≤ 1`) satisfies Ville's false-alarm
bound `≤ α` across every horizon `T : ℕ` under every composite-null kernel `(K h).w true ≤ p₀`. -/
theorem kt_bernoulli_eprocess_anytime_valid
    (K : List Bool → ObservationalFidelity.FinDist Bool)
    {p₀ : ℝ} (pHat : List Bool → ℝ) {α : ℝ}
    (hα : 0 < α) (hp₀0 : 0 < p₀) (hp₀1 : p₀ < 1)
    (hbounds : ∀ h, p₀ ≤ pHat h ∧ pHat h ≤ 1)
    (hnull : ∀ h, (K h).w true ≤ p₀) (T : ℕ) :
    treeProb K (crossed (bernoulliEProcess p₀ pHat) (1 / α)) [] T ≤ α :=
  anytime_ville_inequality K (bernoulliEProcess p₀ pHat) hα
    (kt_bernoulli_eprocess_is_supermartingale K pHat hp₀0 hp₀1 hbounds hnull) le_rfl T

/-- Number of `true` outcomes observed in binary history `h`. -/
def countTrue (h : List Bool) : ℕ :=
  List.rec 0 (fun o _ acc => if o then acc + 1 else acc) h

/-- Capped Krichevsky–Trofimov / Jeffreys predictable forecast matching
`guarded_alignment/trajectory_audit.py::VilleEProcess.run_betting_kt`. -/
noncomputable def ktForecast (p₀ priorSucc priorTot upperCap : ℝ) (h : List Bool) : ℝ :=
  max p₀ (min ((priorSucc + (countTrue h : ℝ)) / (priorTot + (h.length : ℝ))) upperCap)

theorem ktForecast_bounds {p₀ priorSucc priorTot upperCap : ℝ}
    (hp₀1 : p₀ ≤ 1) (hcap1 : upperCap ≤ 1) (h : List Bool) :
    p₀ ≤ ktForecast p₀ priorSucc priorTot upperCap h ∧
      ktForecast p₀ priorSucc priorTot upperCap h ≤ 1 := by
  unfold ktForecast
  refine ⟨le_max_left _ _, ?_⟩
  exact max_le hp₀1 (le_trans (min_le_right _ _) hcap1)

/-- Concrete specialization to the binary-observation branch of the exact Jeffreys prior
(`priorSucc = 1/2`, `priorTot = 1`, `upperCap = max p₀ (1 - 10⁻⁹)`) implemented in
`guarded_alignment/trajectory_audit.py::VilleEProcess.run_betting_kt` (whereas the Python
runtime also accepts fractional `[0, 1]` observations via linear interpolation). -/
theorem kt_jeffreys_eprocess_anytime_valid
    (K : List Bool → ObservationalFidelity.FinDist Bool)
    {p₀ α : ℝ} (hα : 0 < α) (hp₀0 : 0 < p₀) (hp₀1 : p₀ < 1)
    (hnull : ∀ h, (K h).w true ≤ p₀) (T : ℕ) :
    treeProb K
      (crossed (bernoulliEProcess p₀
        (ktForecast p₀ (1 / 2) 1 (max p₀ (1 - (1 : ℝ) / 10 ^ 9)))) (1 / α))
      [] T ≤ α := by
  have hcap1 : max p₀ (1 - (1 : ℝ) / 10 ^ 9) ≤ 1 := by
    refine max_le hp₀1.le ?_
    norm_num
  exact kt_bernoulli_eprocess_anytime_valid K
    (ktForecast p₀ (1 / 2) 1 (max p₀ (1 - (1 : ℝ) / 10 ^ 9)))
    hα hp₀0 hp₀1 (fun h => ktForecast_bounds hp₀1.le hcap1 h) hnull T

/-! ## 5. Additive-Slack Ville Maximal Crossing Inequality -/

/-- Freezing at first crossing preserves a nonnegative additive-slack drift bound globally,
requiring the one-step slack inequality `E[M_{t+1} | h] ≤ M_t + ε` only on live histories. -/
theorem stoppedWealth_additive_slack_step {Obs : Type*} [Fintype Obs]
    (K : List Obs → ObservationalFidelity.FinDist Obs)
    (M : List Obs → ℝ) (thresh ε : ℝ) (hε : 0 ≤ ε)
    (hlive : ∀ h, ¬ crossed M thresh h → ∑ o : Obs, (K h).w o * M (o :: h) ≤ M h + ε)
    (h : List Obs) :
    ∑ o : Obs, (K h).w o * stoppedWealth M thresh (o :: h) ≤
      stoppedWealth M thresh h + ε := by
  by_cases hc : crossed M thresh h
  · calc
      ∑ o : Obs, (K h).w o * stoppedWealth M thresh (o :: h)
          = ∑ o : Obs, (K h).w o * stoppedWealth M thresh h :=
            Finset.sum_congr rfl fun o _ => by
              rw [stoppedWealth_step_of_crossed M thresh hc o]
      _ = (∑ o : Obs, (K h).w o) * stoppedWealth M thresh h := (Finset.sum_mul _ _ _).symm
      _ = stoppedWealth M thresh h := by rw [(K h).sum_eq_one, one_mul]
      _ ≤ stoppedWealth M thresh h + ε := le_add_of_nonneg_right hε
  · calc
      ∑ o : Obs, (K h).w o * stoppedWealth M thresh (o :: h)
          = ∑ o : Obs, (K h).w o * M (o :: h) :=
            Finset.sum_congr rfl fun o _ => by
              rw [stoppedWealth_step_of_not_crossed M thresh hc o]
      _ ≤ M h + ε := hlive h hc
      _ = stoppedWealth M thresh h + ε := by rw [stoppedWealth_of_not_crossed M thresh hc]

/-- **Additive-Slack Ville Maximal Crossing Inequality (`ville_inequality_additive_slack`):**
For any nonnegative adapted process `M` obeying the live-history additive-slack bound
`∑ o, (K h).w o * M (o :: h) ≤ M h + ε` (`0 ≤ ε`), any threshold `thresh > 0`, and any horizon
`T : ℕ`, the crossing probability satisfies
`treeProb K (crossed M thresh) [] T ≤ (M [] + T * ε) / thresh`.
Unifies exact supermartingale Ville (`ε = 0`) with bounded-slack barrier crossing and stochastic
dissipativity. -/
theorem ville_inequality_additive_slack {Obs : Type*} [Fintype Obs]
    (K : List Obs → ObservationalFidelity.FinDist Obs)
    (M : List Obs → ℝ) {thresh ε : ℝ} (hthresh : 0 < thresh) (hε : 0 ≤ ε)
    (hnonneg : ∀ h, 0 ≤ M h)
    (hlive : ∀ h, ¬ crossed M thresh h → ∑ o : Obs, (K h).w o * M (o :: h) ≤ M h + ε)
    (T : ℕ) :
    treeProb K (crossed M thresh) [] T ≤ (M [] + (T : ℝ) * ε) / thresh := by
  have hmul : thresh * treeProb K (crossed M thresh) [] T ≤ M [] + (T : ℝ) * ε := by
    calc
      thresh * treeProb K (crossed M thresh) [] T
          = treeExp K (fun h => thresh * (if crossed M thresh h then (1 : ℝ) else 0)) [] T :=
            (treeExp_smul K thresh (fun h => if crossed M thresh h then (1 : ℝ) else 0) [] T).symm
      _ ≤ treeExp K (stoppedWealth M thresh) [] T :=
            treeExp_mono K (thresh_mul_indicator_le_stoppedWealth M thresh hnonneg) [] T
      _ ≤ M [] + (T : ℝ) * ε :=
            treeExp_le_of_additive_slack K (stoppedWealth M thresh) ε
              (stoppedWealth_additive_slack_step K M thresh ε hε hlive) [] T
  exact (le_div_iff₀ hthresh).mpr (by linarith)

end ConstructiveSynthesis.Ville
