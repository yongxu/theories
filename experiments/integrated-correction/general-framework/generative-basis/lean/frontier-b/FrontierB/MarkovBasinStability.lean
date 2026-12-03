import OpenFrontier.BasinSelectionFirewall
import OperationalSpace.DonskerVaradhan
import Becoming.PremiseRecognition
import Becoming.EvaluativeIndependence
import Becoming.Clearing

/-!
# Perturbed Finite-State KMR Markov-Chain Stochastic Stability & Firewall-1 Precautionary Scope Widening (`FrontierB.MarkovBasinStability`)

`FB1` / Gaps 5B & 5C (`B5` / `08-METHOD.md` §12 item 12), `L2` module (targeted Mathlib via
`BasinSelectionFirewall` and `DonskerVaradhan`, ZERO project-L3 imports, standard 3 axioms
`⊆ {Classical.choice, Quot.sound, propext}`, `0` `sorry`, `0` `private`, `0` `lemma`, `0` `class`,
`0` `opaque`, `0` unnamed `instance`, `0` banned market words in declaration names).

Closes two foundational gaps from `OpenFrontier`:

1. **Gap 5B — Genuine Finite-Population Perturbed Birth–Death KMR Markov Chain on `Fin (N + 1)`:**
   - Constructs the explicit perturbed transition kernel `kmrTrans N C I ε : Fin (N + 1) → Fin (N + 1) → ℝ`
     (for `N ≥ 2`; trivial 1-state identity kernel at `N = 0`), with upward drift (`1 - ε` up, `ε` down)
     at interior states `k / N > tippingThreshold C I`, downward drift (`1 - ε` down, `ε` up) at
     interior states `k / N ≤ tippingThreshold C I` (strict `<` in `kmrDriftUp` breaks exact ties
     `k / N = x*` downward), and mutation escape rate `ε` at boundaries `0` and `N` (absorbing
     boundaries at `ε = 0`).
   - Proves exact Markov stochasticity (`kmrTrans_nonneg`, `kmrTrans_sum_one`).
   - Constructs the exact closed-form stationary distribution `kmrStationary N C I ε` via
     birth–death product weights `w_k = ∏_{j < k} (p_j / q_{j+1})`, proving strict positivity
     (`kmrStationary_pos`), normalization (`kmrStationary_sum_one`), exact detailed balance
     (`kmrStationary_detailed_balance`), **exact global Markov stationarity**
     (`kmrStationary_is_stationary`: `∑ j, π j * P j k = π k`), and **uniqueness** of the stationary
     distribution (`kmrStationary_unique`, via birth–death flux conservation).
   - Proves the genuine `Filter.Tendsto` `ε → 0⁺` stochastic stability limits using exact integer
     resistance exponents (`kmrResistToCoop`, `kmrResistToDefect`):
     - `kmr_markov_coop_stochastically_stable` (unique stationary distribution with `π_ε(Fin.last N) → 1`,
       `π_ε(k) → 0` for `k ≠ Fin.last N`) and large-`N` corollary
       `kmr_markov_coop_stochastically_stable_eventually` from `tippingThreshold < 1/2`;
     - `kmr_markov_defect_stochastically_stable` (opposite strict-resistance regime: unique stationary
       distribution with `π_ε(0) → 1`, `π_ε(k) → 0` for `k ≠ 0`; the equal-resistance tie case
       `kmrResistToCoop = kmrResistToDefect` is separate) and large-`N` corollary
       `kmr_markov_defect_stochastically_stable_eventually` from `1/2 < tippingThreshold`;
     - `interface_knobs_flip_markov_stationary_limit`: holding `fixedStageCore`'s `gc2StageReturn`
       strictly invariant (`stageReturn_invariant_under_interface`), switching `subcriticalKnobs`
       to `supercriticalKnobs` flips the genuine `ε → 0⁺` Markov stationary limit at `N = 10`
       from `δ_0` to `δ_10`;
     - `markov_basin_flip_preserves_firewall2`: preserves Firewall 2 (`Becoming.EvaluativeIndependence`).
2. **Gap 5C — Firewall-1 Precautionary Scope Widening under Uncertain Coupling:**
   - Couples Firewall 1 (`Becoming.PremiseRecognition.no_green_light_from_agreement`) directly to
     candidate scenario sets `(U, S, π)` via `scenarioTrace : U → (Nat → St)` and monitor-retained
     scenarios `unrefutedScenarios S obs scenarioTrace m T`, joined with
     `OperationalSpace.DonskerVaradhan.{riskSensitiveValue, tendsto_riskSensitiveValue_atTop,
     riskSensitiveValue_mono_theta, le_riskSensitiveValue_of_mem}` and Firewall 2
     (`Becoming.EvaluativeIndependence.Independent.cannot_entail`, `Becoming.Clearing.center_not_derived`):
     - `precautionary_minimax_widens_to_candidate_reflux`: when every candidate `u ∈ S` agrees
       observationally with a premise-satisfying nominal scenario `uNom ∈ S` through horizon `T`,
       every sound finite monitor leaves every `u ∈ S` unrefuted (`unrefutedScenarios ... = S`,
       retaining the premise-violating severe scenario `uSev ∈ S` and full-support prior `π`), so
       Donsker–Varadhan risk-sensitive evaluation on `unrefutedScenarios` converges as `θ → +∞` to
       worst-case burden across `S` and crosses any intermediate threshold `τ ∈ (expected, ℓ uSev)`
       above an explicit finite `θ₀` (instantiated end-to-end on `PremiseRecognition.conePlantRun`
       and `witnessPortMonitor` at `T = 5` in `precautionary_widening_concrete_witness`);
     - `precautionary_prudence_stops_at_firewall2`: for permanently uncoupled one-way dependents
       (identical reflux burden across every `u ∈ S`), `PrecautionaryMinimaxInvariant` holds identically
       for all `θ` and in the `θ → +∞` limit, yet is `EvaluativeIndependence.Independent` of every
       evaluative parameter `V` and NEVER entails normative standing.

What is not shown: whether any empirical population follows exact birth–death KMR mutation
dynamics or whether a real agent's prior maintains full support on all unrefuted scenarios
(`AGENTS.md` Rule 2). No normative commitment is derived from dynamics (`not_entails` / Firewall 2).
-/

namespace FrontierB.MarkovBasinStability

open scoped BigOperators Classical
open OpenFrontier.BasinSelectionFirewall
open ConstructiveSynthesis.APS
open OperationalSpace.DonskerVaradhan
open Becoming.EvaluativeIndependence
open Becoming.PremiseRecognition
open Becoming
open Set Filter

/-! ## Part 1: Perturbed Birth–Death KMR Markov Kernel on `Fin (N + 1)` -/

/-- Upward drift indicator at population count `k : ℕ`: holds iff `k / N > tippingThreshold C I`.
Strict `<` breaks exact threshold ties `k / N = tippingThreshold C I` downward. -/
def kmrDriftUp (N : ℕ) (C : StagePayoffCore) (I : InterfaceKnobs) (k : ℕ) : Prop :=
  tippingThreshold C I < (k : ℝ) / (N : ℝ)

/-- Birth (upward step `j → j + 1`) transition probability for `j < N`:
- at `j = 0`, mutation escape probability `ε`;
- at interior `0 < j < N`, `1 - ε` if drifting up (`j / N > x*`), else `ε`. -/
noncomputable def kmrBirth (N : ℕ) (C : StagePayoffCore) (I : InterfaceKnobs) (ε : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then ε
  else if kmrDriftUp N C I j then 1 - ε else ε

/-- Death (downward step `j → j - 1`) transition probability for `0 < j ≤ N`:
- at `j = N`, mutation escape probability `ε`;
- at interior `0 < j < N`, `ε` if drifting up (`j / N > x*`), else `1 - ε`. -/
noncomputable def kmrDeath (N : ℕ) (C : StagePayoffCore) (I : InterfaceKnobs) (ε : ℝ) (j : ℕ) : ℝ :=
  if j = N then ε
  else if kmrDriftUp N C I j then ε else 1 - ε

/-- Explicit perturbed birth–death KMR Markov transition kernel on `Fin (N + 1)`:
- degenerate singleton `N = 0`: trivial 1-state identity kernel `1`;
- for `N ≥ 1` (primary regime `N ≥ 2` with interior states):
  - boundary `0` (absorbing at `ε = 0`): `0 → 1` with `ε`, `0 → 0` with `1 - ε`;
  - interior `0 < j < N`: `j → j + 1` with `kmrBirth`, `j → j - 1` with `kmrDeath`;
  - boundary `N` (absorbing at `ε = 0`): `N → N - 1` with `ε`, `N → N` with `1 - ε`. -/
noncomputable def kmrTrans (N : ℕ) (C : StagePayoffCore) (I : InterfaceKnobs) (ε : ℝ)
    (j k : Fin (N + 1)) : ℝ :=
  if N = 0 then 1
  else if k.1 = j.1 + 1 then kmrBirth N C I ε j.1
  else if k.1 + 1 = j.1 then kmrDeath N C I ε j.1
  else if k = j ∧ (j.1 = 0 ∨ j.1 = N) then 1 - ε
  else 0

theorem kmrBirth_pos (N : ℕ) (C : StagePayoffCore) (I : InterfaceKnobs) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (j : ℕ) :
    0 < kmrBirth N C I ε j := by
  unfold kmrBirth
  split_ifs <;> linarith

theorem kmrDeath_pos (N : ℕ) (C : StagePayoffCore) (I : InterfaceKnobs) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (j : ℕ) :
    0 < kmrDeath N C I ε j := by
  unfold kmrDeath
  split_ifs <;> linarith

theorem kmrBirth_add_death_interior (N : ℕ) (C : StagePayoffCore) (I : InterfaceKnobs)
    (ε : ℝ) {k : ℕ} (hk0 : 0 < k) (hkN : k < N) :
    kmrBirth N C I ε k + kmrDeath N C I ε k = 1 := by
  unfold kmrBirth kmrDeath
  rw [if_neg (Nat.ne_of_gt hk0), if_neg (Nat.ne_of_lt hkN)]
  split_ifs <;> ring

/-- Every entry of `kmrTrans` is nonnegative for `ε ∈ (0, 1)`. -/
theorem kmrTrans_nonneg (N : ℕ) (C : StagePayoffCore) (I : InterfaceKnobs) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (j k : Fin (N + 1)) :
    0 ≤ kmrTrans N C I ε j k := by
  unfold kmrTrans
  split_ifs
  · exact zero_le_one
  · exact (kmrBirth_pos N C I hε0 hε1 j.1).le
  · exact (kmrDeath_pos N C I hε0 hε1 j.1).le
  · linarith
  · exact le_rfl

theorem fin_sum_eq_add_two {N : ℕ} (f : Fin (N + 1) → ℝ) {a b : Fin (N + 1)} (hab : a ≠ b)
    (hZero : ∀ k : Fin (N + 1), k ≠ a → k ≠ b → f k = 0) :
    ∑ k : Fin (N + 1), f k = f a + f b := by
  have h1 : ∑ k : Fin (N + 1), f k = f a + ∑ k ∈ Finset.univ.erase a, f k :=
    (Finset.add_sum_erase Finset.univ f (Finset.mem_univ a)).symm
  have hbMem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  have h2 : ∑ k ∈ Finset.univ.erase a, f k =
      f b + ∑ k ∈ (Finset.univ.erase a).erase b, f k :=
    (Finset.add_sum_erase (Finset.univ.erase a) f hbMem).symm
  have h3 : ∑ k ∈ (Finset.univ.erase a).erase b, f k = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    have hkB : k ≠ b := (Finset.mem_erase.mp hk).1
    have hkA : k ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    exact hZero k hkA hkB
  rw [h1, h2, h3, add_zero]

/-- Exact Markov row-stochasticity: every row of `kmrTrans` sums to `1` for every `N : ℕ`
(including `N = 0`, `N = 1`, and the primary interior-state regime `N ≥ 2`). -/
theorem kmrTrans_sum_one (N : ℕ) (C : StagePayoffCore) (I : InterfaceKnobs) (ε : ℝ)
    (j : Fin (N + 1)) :
    ∑ k : Fin (N + 1), kmrTrans N C I ε j k = 1 := by
  by_cases hN0 : N = 0
  · subst hN0
    simp [kmrTrans]
  · by_cases hj0 : j.1 = 0
    · let a : Fin (N + 1) := ⟨0, by omega⟩
      let b : Fin (N + 1) := ⟨1, by omega⟩
      have hab : a ≠ b := by intro h; have := congrArg Fin.val h; dsimp [a, b] at this; omega
      rw [fin_sum_eq_add_two (kmrTrans N C I ε j) hab]
      · have haVal : kmrTrans N C I ε j a = 1 - ε := by
          unfold kmrTrans
          have hja : a = j := Fin.ext (by dsimp [a]; omega)
          rw [if_neg hN0, if_neg (by dsimp [a]; omega), if_neg (by dsimp [a]; omega),
            if_pos ⟨hja, Or.inl hj0⟩]
        have hbVal : kmrTrans N C I ε j b = ε := by
          unfold kmrTrans kmrBirth
          rw [if_neg hN0, if_pos (by dsimp [b]; omega), if_pos hj0]
        rw [haVal, hbVal]
        ring
      · intro k hka hkb
        have hk0 : k.1 ≠ 0 := fun h => hka (Fin.ext h)
        have hk1 : k.1 ≠ 1 := fun h => hkb (Fin.ext h)
        unfold kmrTrans
        rw [if_neg hN0, if_neg (by omega), if_neg (by omega),
          if_neg (by intro h; exact hk0 (by rw [h.1]; exact hj0))]
    · by_cases hjN : j.1 = N
      · let a : Fin (N + 1) := ⟨N - 1, by omega⟩
        let b : Fin (N + 1) := ⟨N, by omega⟩
        have hab : a ≠ b := by intro h; have := congrArg Fin.val h; dsimp [a, b] at this; omega
        rw [fin_sum_eq_add_two (kmrTrans N C I ε j) hab]
        · have haVal : kmrTrans N C I ε j a = ε := by
            unfold kmrTrans kmrDeath
            rw [if_neg hN0, if_neg (by dsimp [a]; omega), if_pos (by dsimp [a]; omega), if_pos hjN]
          have hbVal : kmrTrans N C I ε j b = 1 - ε := by
            unfold kmrTrans
            have hjb : b = j := Fin.ext (by dsimp [b]; omega)
            rw [if_neg hN0, if_neg (by dsimp [b]; omega), if_neg (by dsimp [b]; omega),
              if_pos ⟨hjb, Or.inr hjN⟩]
          rw [haVal, hbVal]
          ring
        · intro k hka hkb
          have hkA : k.1 ≠ N - 1 := fun h => hka (Fin.ext h)
          have hkB : k.1 ≠ N := fun h => hkb (Fin.ext h)
          unfold kmrTrans
          rw [if_neg hN0, if_neg (by omega), if_neg (by omega),
            if_neg (by intro h; exact hkB (by rw [h.1]; exact hjN))]
      · have hjLt : j.1 < N := by omega
        let a : Fin (N + 1) := ⟨j.1 - 1, by omega⟩
        let b : Fin (N + 1) := ⟨j.1 + 1, by omega⟩
        have hab : a ≠ b := by intro h; have := congrArg Fin.val h; dsimp [a, b] at this; omega
        rw [fin_sum_eq_add_two (kmrTrans N C I ε j) hab]
        · have haVal : kmrTrans N C I ε j a = kmrDeath N C I ε j.1 := by
            unfold kmrTrans
            rw [if_neg hN0, if_neg (by dsimp [a]; omega), if_pos (by dsimp [a]; omega)]
          have hbVal : kmrTrans N C I ε j b = kmrBirth N C I ε j.1 := by
            unfold kmrTrans
            rw [if_neg hN0, if_pos rfl]
          rw [haVal, hbVal, add_comm]
          exact kmrBirth_add_death_interior N C I ε (by omega) hjLt
        · intro k hka hkb
          have hkA : k.1 ≠ j.1 - 1 := fun h => hka (Fin.ext h)
          have hkB : k.1 ≠ j.1 + 1 := fun h => hkb (Fin.ext h)
          unfold kmrTrans
          rw [if_neg hN0, if_neg (by omega), if_neg (by omega),
            if_neg (by intro h; exact h.2.elim hj0 hjN)]

/-! ## Part 2: Closed-Form Stationary Distribution, Detailed Balance, & Global Stationarity -/

/-- Unnormalized birth–death stationary weights on `ℕ`: `w_k = ∏_{j < k} (p_j / q_{j+1})`. -/
noncomputable def kmrWeightNat (N : ℕ) (C : StagePayoffCore) (I : InterfaceKnobs) (ε : ℝ)
    (k : ℕ) : ℝ :=
  ∏ j ∈ Finset.range k, kmrBirth N C I ε j / kmrDeath N C I ε (j + 1)

/-- Unnormalized birth–death stationary weights indexed by `Fin (N + 1)`. -/
noncomputable def kmrWeight (N : ℕ) (C : StagePayoffCore) (I : InterfaceKnobs) (ε : ℝ)
    (k : Fin (N + 1)) : ℝ :=
  kmrWeightNat N C I ε k.1

theorem kmrWeightNat_zero (N : ℕ) (C : StagePayoffCore) (I : InterfaceKnobs) (ε : ℝ) :
    kmrWeightNat N C I ε 0 = 1 := by
  unfold kmrWeightNat
  simp

theorem kmrWeightNat_succ (N : ℕ) (C : StagePayoffCore) (I : InterfaceKnobs) (ε : ℝ) (k : ℕ) :
    kmrWeightNat N C I ε (k + 1) =
      kmrWeightNat N C I ε k * (kmrBirth N C I ε k / kmrDeath N C I ε (k + 1)) := by
  unfold kmrWeightNat
  exact Finset.prod_range_succ _ k

theorem kmrWeightNat_pos (N : ℕ) (C : StagePayoffCore) (I : InterfaceKnobs) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (k : ℕ) :
    0 < kmrWeightNat N C I ε k := by
  unfold kmrWeightNat
  exact Finset.prod_pos fun j _ =>
    div_pos (kmrBirth_pos N C I hε0 hε1 j) (kmrDeath_pos N C I hε0 hε1 (j + 1))

theorem kmrWeight_pos (N : ℕ) (C : StagePayoffCore) (I : InterfaceKnobs) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (k : Fin (N + 1)) :
    0 < kmrWeight N C I ε k :=
  kmrWeightNat_pos N C I hε0 hε1 k.1

theorem kmrWeight_detailed_balance (N : ℕ) (C : StagePayoffCore) (I : InterfaceKnobs) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (j k : Fin (N + 1)) :
    kmrWeight N C I ε j * kmrTrans N C I ε j k =
      kmrWeight N C I ε k * kmrTrans N C I ε k j := by
  by_cases hN0 : N = 0
  · have hjk : j = k := Fin.ext (by omega)
    subst hjk; rfl
  · by_cases hUp : k.1 = j.1 + 1
    · have hTransJK : kmrTrans N C I ε j k = kmrBirth N C I ε j.1 := by
        unfold kmrTrans
        rw [if_neg hN0, if_pos hUp]
      have hTransKJ : kmrTrans N C I ε k j = kmrDeath N C I ε k.1 := by
        unfold kmrTrans
        rw [if_neg hN0, if_neg (by omega), if_pos (by omega)]
      rw [hTransJK, hTransKJ]
      unfold kmrWeight
      rw [hUp, kmrWeightNat_succ]
      have hDeathNe : kmrDeath N C I ε (j.1 + 1) ≠ 0 :=
        (kmrDeath_pos N C I hε0 hε1 (j.1 + 1)).ne'
      field_simp [hDeathNe]
    · by_cases hDown : k.1 + 1 = j.1
      · have hTransJK : kmrTrans N C I ε j k = kmrDeath N C I ε j.1 := by
          unfold kmrTrans
          rw [if_neg hN0, if_neg hUp, if_pos hDown]
        have hTransKJ : kmrTrans N C I ε k j = kmrBirth N C I ε k.1 := by
          unfold kmrTrans
          rw [if_neg hN0, if_pos (by omega)]
        rw [hTransJK, hTransKJ]
        unfold kmrWeight
        rw [← hDown, kmrWeightNat_succ]
        have hDeathNe : kmrDeath N C I ε (k.1 + 1) ≠ 0 :=
          (kmrDeath_pos N C I hε0 hε1 (k.1 + 1)).ne'
        field_simp [hDeathNe]
      · by_cases hEq : k = j
        · subst hEq; rfl
        · have hTransJK : kmrTrans N C I ε j k = 0 := by
            unfold kmrTrans
            rw [if_neg hN0, if_neg hUp, if_neg hDown, if_neg (fun h => hEq h.1)]
          have hTransKJ : kmrTrans N C I ε k j = 0 := by
            unfold kmrTrans
            rw [if_neg hN0, if_neg (by omega), if_neg (by omega), if_neg (fun h => hEq h.1.symm)]
          rw [hTransJK, hTransKJ, mul_zero, mul_zero]

/-- Normalization constant `Z_ε = ∑ k, w_k`. -/
noncomputable def kmrNormalizer (N : ℕ) (C : StagePayoffCore) (I : InterfaceKnobs) (ε : ℝ) : ℝ :=
  ∑ k : Fin (N + 1), kmrWeight N C I ε k

theorem kmrNormalizer_pos (N : ℕ) (C : StagePayoffCore) (I : InterfaceKnobs) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    0 < kmrNormalizer N C I ε := by
  unfold kmrNormalizer
  exact Finset.sum_pos (fun k _ => kmrWeight_pos N C I hε0 hε1 k) Finset.univ_nonempty

/-- Explicit closed-form stationary distribution of the perturbed birth–death KMR Markov chain. -/
noncomputable def kmrStationary (N : ℕ) (C : StagePayoffCore) (I : InterfaceKnobs) (ε : ℝ)
    (k : Fin (N + 1)) : ℝ :=
  kmrWeight N C I ε k / kmrNormalizer N C I ε

/-- Every state receives strictly positive stationary mass for `ε ∈ (0, 1)`. -/
theorem kmrStationary_pos (N : ℕ) (C : StagePayoffCore) (I : InterfaceKnobs) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (k : Fin (N + 1)) :
    0 < kmrStationary N C I ε k :=
  div_pos (kmrWeight_pos N C I hε0 hε1 k) (kmrNormalizer_pos N C I hε0 hε1)

/-- The closed-form stationary distribution sums to `1`. -/
theorem kmrStationary_sum_one (N : ℕ) (C : StagePayoffCore) (I : InterfaceKnobs) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∑ k : Fin (N + 1), kmrStationary N C I ε k = 1 := by
  unfold kmrStationary
  rw [← Finset.sum_div]
  exact div_self (kmrNormalizer_pos N C I hε0 hε1).ne'

/-- Exact detailed balance for `kmrStationary` and `kmrTrans`. -/
theorem kmrStationary_detailed_balance (N : ℕ) (C : StagePayoffCore) (I : InterfaceKnobs) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (j k : Fin (N + 1)) :
    kmrStationary N C I ε j * kmrTrans N C I ε j k =
      kmrStationary N C I ε k * kmrTrans N C I ε k j := by
  unfold kmrStationary
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div,
    kmrWeight_detailed_balance N C I hε0 hε1 j k]

/-- **Exact Global Markov Stationarity (`kmrStationary_is_stationary`):**
`π P = π` holds identically at every state `k : Fin (N + 1)`. -/
theorem kmrStationary_is_stationary (N : ℕ) (C : StagePayoffCore)
    (I : InterfaceKnobs) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (k : Fin (N + 1)) :
    ∑ j : Fin (N + 1), kmrStationary N C I ε j * kmrTrans N C I ε j k =
      kmrStationary N C I ε k := by
  calc
    ∑ j : Fin (N + 1), kmrStationary N C I ε j * kmrTrans N C I ε j k
        = ∑ j : Fin (N + 1), kmrStationary N C I ε k * kmrTrans N C I ε k j := by
            refine Finset.sum_congr rfl fun j _ => kmrStationary_detailed_balance N C I hε0 hε1 j k
    _ = kmrStationary N C I ε k * ∑ j : Fin (N + 1), kmrTrans N C I ε k j :=
          (Finset.mul_sum ..).symm
    _ = kmrStationary N C I ε k := by
          rw [kmrTrans_sum_one N C I ε k, mul_one]

/-- Birth–death flux conservation: any invariant vector `π'` of `kmrTrans` satisfies detailed
flux balance `π'(k) p_k = π'(k + 1) q_{k + 1}` across every edge `k < N`. -/
theorem kmrStationary_flux_balance (N : ℕ) (hN : 1 ≤ N) (C : StagePayoffCore)
    (I : InterfaceKnobs) (ε : ℝ) (π' : Fin (N + 1) → ℝ)
    (hStat : ∀ k : Fin (N + 1), ∑ j : Fin (N + 1), π' j * kmrTrans N C I ε j k = π' k) :
    ∀ k : ℕ, (hk : k < N) →
      π' ⟨k, by omega⟩ * kmrBirth N C I ε k = π' ⟨k + 1, by omega⟩ * kmrDeath N C I ε (k + 1)
  | 0, hk => by
    have hN0 : N ≠ 0 := by omega
    let a : Fin (N + 1) := ⟨0, by omega⟩
    let b : Fin (N + 1) := ⟨1, by omega⟩
    have hab : a ≠ b := by intro h; have := congrArg Fin.val h; dsimp [a, b] at this; omega
    have hEq := hStat a
    rw [fin_sum_eq_add_two (fun j => π' j * kmrTrans N C I ε j a) hab] at hEq
    · have haT : kmrTrans N C I ε a a = 1 - ε := by
        unfold kmrTrans
        rw [if_neg hN0, if_neg (by dsimp [a]; omega), if_neg (by dsimp [a]; omega),
          if_pos ⟨rfl, Or.inl rfl⟩]
      have hbT : kmrTrans N C I ε b a = kmrDeath N C I ε 1 := by
        unfold kmrTrans
        rw [if_neg hN0, if_neg (by dsimp [a, b]; omega), if_pos (by dsimp [a, b])]
      have hBirth0 : kmrBirth N C I ε 0 = ε := by unfold kmrBirth; rw [if_pos rfl]
      rw [haT, hbT] at hEq
      rw [hBirth0]
      linarith
    · intro j hja hjb
      have hj0 : j.1 ≠ 0 := fun h => hja (Fin.ext h)
      have hj1 : j.1 ≠ 1 := fun h => hjb (Fin.ext h)
      have hZero : kmrTrans N C I ε j a = 0 := by
        unfold kmrTrans
        rw [if_neg hN0, if_neg (by dsimp [a]; omega), if_neg (by dsimp [a]; omega),
          if_neg (by intro h; exact hj0 (by rw [← h.1]))]
      rw [hZero, mul_zero]
  | k + 1, hk => by
    have hN0 : N ≠ 0 := by omega
    have hPrev := kmrStationary_flux_balance N hN C I ε π' hStat k (by omega)
    let a : Fin (N + 1) := ⟨k, by omega⟩
    let z : Fin (N + 1) := ⟨k + 1, by omega⟩
    let b : Fin (N + 1) := ⟨k + 2, by omega⟩
    have hab : a ≠ b := by intro h; have := congrArg Fin.val h; dsimp [a, b] at this; omega
    have hEq := hStat z
    rw [fin_sum_eq_add_two (fun j => π' j * kmrTrans N C I ε j z) hab] at hEq
    · have haT : kmrTrans N C I ε a z = kmrBirth N C I ε k := by
        unfold kmrTrans
        rw [if_neg hN0, if_pos rfl]
      have hbT : kmrTrans N C I ε b z = kmrDeath N C I ε (k + 2) := by
        unfold kmrTrans
        rw [if_neg hN0, if_neg (by dsimp [b, z]; omega), if_pos (by dsimp [b, z])]
      rw [haT, hbT] at hEq
      have hPrev' : π' a * kmrBirth N C I ε k = π' z * kmrDeath N C I ε (k + 1) := hPrev
      rw [hPrev'] at hEq
      have hAdd := kmrBirth_add_death_interior N C I ε (by omega : 0 < k + 1) hk
      have hSplit : π' z * kmrBirth N C I ε (k + 1) + π' z * kmrDeath N C I ε (k + 1) = π' z := by
        rw [← mul_add, hAdd, mul_one]
      linarith
    · intro j hja hjb
      have hjA : j.1 ≠ k := fun h => hja (Fin.ext h)
      have hjB : j.1 ≠ k + 2 := fun h => hjb (Fin.ext h)
      have hZero : kmrTrans N C I ε j z = 0 := by
        unfold kmrTrans
        rw [if_neg hN0, if_neg (by dsimp [z]; omega), if_neg (by dsimp [z]; omega),
          if_neg (by intro h; have hVal : j.1 = k + 1 := congrArg Fin.val h.1.symm; omega)]
      rw [hZero, mul_zero]

/-- Proportionality of any invariant vector `π'` to the unnormalized birth–death weights `kmrWeightNat`. -/
theorem kmrStationary_eq_mul_weight (N : ℕ) (hN : 1 ≤ N) (C : StagePayoffCore)
    (I : InterfaceKnobs) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (π' : Fin (N + 1) → ℝ)
    (hStat : ∀ k : Fin (N + 1), ∑ j : Fin (N + 1), π' j * kmrTrans N C I ε j k = π' k) :
    ∀ k : ℕ, (hk : k ≤ N) → π' ⟨k, by omega⟩ = π' 0 * kmrWeightNat N C I ε k
  | 0, _ => by
    rw [kmrWeightNat_zero, mul_one]
    rfl
  | k + 1, hk => by
    have ih := kmrStationary_eq_mul_weight N hN C I hε0 hε1 π' hStat k (by omega)
    have hFlux := kmrStationary_flux_balance N hN C I ε π' hStat k (by omega)
    have hDeathNe : kmrDeath N C I ε (k + 1) ≠ 0 :=
      (kmrDeath_pos N C I hε0 hε1 (k + 1)).ne'
    apply mul_right_cancel₀ hDeathNe
    rw [← hFlux, ih, kmrWeightNat_succ]
    field_simp [hDeathNe]

/-- **Uniqueness of the KMR Stationary Distribution (`kmrStationary_unique`):**
For every `N : ℕ` and `ε ∈ (0, 1)`, ANY normalized invariant vector `π' : Fin (N + 1) → ℝ`
(`∑ k, π' k = 1` and `π' P = π'`) coincides identically with `kmrStationary N C I ε`. -/
theorem kmrStationary_unique (N : ℕ) (C : StagePayoffCore) (I : InterfaceKnobs) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (π' : Fin (N + 1) → ℝ)
    (hSum : ∑ k : Fin (N + 1), π' k = 1)
    (hStat : ∀ k : Fin (N + 1), ∑ j : Fin (N + 1), π' j * kmrTrans N C I ε j k = π' k) :
    π' = kmrStationary N C I ε := by
  by_cases hN0 : N = 0
  · subst hN0
    funext k
    have hk0 : k = 0 := Fin.ext (by omega)
    subst hk0
    have h1 : π' 0 = 1 := by simpa using hSum
    have h2 : kmrStationary 0 C I ε 0 = 1 := by
      simpa using kmrStationary_sum_one 0 C I hε0 hε1
    rw [h1, h2]
  · have hN1 : 1 ≤ N := by omega
    have hProp : ∀ k : Fin (N + 1), π' k = π' 0 * kmrWeight N C I ε k := fun k => by
      have hk := kmrStationary_eq_mul_weight N hN1 C I hε0 hε1 π' hStat k.1 (by omega)
      simpa [kmrWeight] using hk
    have hMulNorm : π' 0 * kmrNormalizer N C I ε = 1 := by
      unfold kmrNormalizer
      rw [Finset.mul_sum]
      calc ∑ k : Fin (N + 1), π' 0 * kmrWeight N C I ε k
          = ∑ k : Fin (N + 1), π' k := Finset.sum_congr rfl fun k _ => (hProp k).symm
        _ = 1 := hSum
    have hNormNe : kmrNormalizer N C I ε ≠ 0 := (kmrNormalizer_pos N C I hε0 hε1).ne'
    have hZeroEq : π' 0 = 1 / kmrNormalizer N C I ε := eq_div_of_mul_eq hNormNe hMulNorm
    funext k
    rw [hProp k, hZeroEq]
    unfold kmrStationary
    ring

/-! ## Part 3: Exact Resistance Exponents & Genuine `ε → 0⁺` Stochastic Stability Limits -/

/-- Exact integer threshold index `m = ⌊N * x*⌋`: interior states `≤ m` drift down, `> m` drift up. -/
noncomputable def kmrThresholdIdx (N : ℕ) (C : StagePayoffCore) (I : InterfaceKnobs) : ℕ :=
  Nat.floor ((N : ℝ) * tippingThreshold C I)

/-- Exact integer resistance (number of against-drift steps) from all-defect `0` to enter the
cooperative drift basin (`m + 1`, matching `BasinSelectionFirewall.kmrMinMutToCoop`). -/
noncomputable def kmrResistToCoop (N : ℕ) (C : StagePayoffCore) (I : InterfaceKnobs) : ℕ :=
  kmrThresholdIdx N C I + 1

/-- Exact integer resistance (number of against-drift steps) from all-coop `N` to enter the
defection drift basin (`N - m`). -/
noncomputable def kmrResistToDefect (N : ℕ) (C : StagePayoffCore) (I : InterfaceKnobs) : ℕ :=
  N - kmrThresholdIdx N C I

theorem kmrResistToCoop_eq_minMut (N : ℕ) (C : StagePayoffCore) (I : InterfaceKnobs) :
    kmrResistToCoop N C I = kmrMinMutToCoop N (tippingThreshold C I) :=
  rfl

theorem kmrThresholdIdx_lt (N : ℕ) (hN : 0 < N) (C : StagePayoffCore) (I : InterfaceKnobs)
    (hSurplus : 0 < coopSurplus C I) :
    kmrThresholdIdx N C I < N := by
  have hIoo := tippingThreshold_mem_Ioo C I hSurplus
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  unfold kmrThresholdIdx
  exact (Nat.floor_lt (mul_nonneg hNpos.le hIoo.1.le)).mpr (by nlinarith)

theorem kmrDriftUp_iff_gt_thresholdIdx (N : ℕ) (hN : 0 < N) (C : StagePayoffCore)
    (I : InterfaceKnobs) (hSurplus : 0 < coopSurplus C I) (k : ℕ) :
    kmrDriftUp N C I k ↔ kmrThresholdIdx N C I < k := by
  have hIoo := tippingThreshold_mem_Ioo C I hSurplus
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hProdNonneg : 0 ≤ (N : ℝ) * tippingThreshold C I := mul_nonneg hNpos.le hIoo.1.le
  unfold kmrDriftUp kmrThresholdIdx
  rw [lt_div_iff₀ hNpos, mul_comm (tippingThreshold C I) (N : ℝ)]
  constructor
  · intro hlt
    by_contra hNotLt
    have hLe : k ≤ Nat.floor ((N : ℝ) * tippingThreshold C I) := Nat.le_of_not_lt hNotLt
    have hCast : (k : ℝ) ≤ Nat.floor ((N : ℝ) * tippingThreshold C I) := Nat.cast_le.mpr hLe
    linarith [Nat.floor_le hProdNonneg]
  · intro hGt
    have hSuccLe : Nat.floor ((N : ℝ) * tippingThreshold C I) + 1 ≤ k := hGt
    have hCast : (Nat.floor ((N : ℝ) * tippingThreshold C I) : ℝ) + 1 ≤ (k : ℝ) := by
      exact_mod_cast hSuccLe
    linarith [Nat.lt_floor_add_one ((N : ℝ) * tippingThreshold C I)]

theorem kmrRatio_lt_threshold (N : ℕ) (hN : 0 < N) (C : StagePayoffCore) (I : InterfaceKnobs)
    (hSurplus : 0 < coopSurplus C I) {ε : ℝ} {j : ℕ} (hj : j < kmrThresholdIdx N C I) :
    kmrBirth N C I ε j / kmrDeath N C I ε (j + 1) = ε / (1 - ε) := by
  have hmLt : kmrThresholdIdx N C I < N := kmrThresholdIdx_lt N hN C I hSurplus
  have hNotUpJ : ¬ kmrDriftUp N C I j := by
    rw [kmrDriftUp_iff_gt_thresholdIdx N hN C I hSurplus j]
    omega
  have hNotUpJ1 : ¬ kmrDriftUp N C I (j + 1) := by
    rw [kmrDriftUp_iff_gt_thresholdIdx N hN C I hSurplus (j + 1)]
    omega
  have hBirth : kmrBirth N C I ε j = ε := by
    unfold kmrBirth
    rw [if_neg hNotUpJ]
    split_ifs <;> rfl
  have hDeath : kmrDeath N C I ε (j + 1) = 1 - ε := by
    unfold kmrDeath
    rw [if_neg (by omega), if_neg hNotUpJ1]
  rw [hBirth, hDeath]

theorem kmrRatio_eq_threshold (N : ℕ) (hN : 0 < N) (C : StagePayoffCore) (I : InterfaceKnobs)
    (hSurplus : 0 < coopSurplus C I) {ε : ℝ} (hε0 : 0 < ε) :
    kmrBirth N C I ε (kmrThresholdIdx N C I) / kmrDeath N C I ε (kmrThresholdIdx N C I + 1) = 1 := by
  have hNotUpM : ¬ kmrDriftUp N C I (kmrThresholdIdx N C I) := by
    rw [kmrDriftUp_iff_gt_thresholdIdx N hN C I hSurplus]
    exact lt_irrefl _
  have hUpM1 : kmrDriftUp N C I (kmrThresholdIdx N C I + 1) :=
    (kmrDriftUp_iff_gt_thresholdIdx N hN C I hSurplus _).mpr (Nat.lt_succ_self _)
  have hBirth : kmrBirth N C I ε (kmrThresholdIdx N C I) = ε := by
    unfold kmrBirth
    rw [if_neg hNotUpM]
    split_ifs <;> rfl
  have hDeath : kmrDeath N C I ε (kmrThresholdIdx N C I + 1) = ε := by
    unfold kmrDeath
    rw [if_pos hUpM1]
    split_ifs <;> rfl
  rw [hBirth, hDeath, div_self hε0.ne']

theorem kmrRatio_gt_threshold (N : ℕ) (hN : 0 < N) (C : StagePayoffCore) (I : InterfaceKnobs)
    (hSurplus : 0 < coopSurplus C I) {ε : ℝ} {j : ℕ}
    (hjLo : kmrThresholdIdx N C I < j) :
    kmrBirth N C I ε j / kmrDeath N C I ε (j + 1) = (ε / (1 - ε))⁻¹ := by
  have hUpJ : kmrDriftUp N C I j :=
    (kmrDriftUp_iff_gt_thresholdIdx N hN C I hSurplus j).mpr hjLo
  have hUpJ1 : kmrDriftUp N C I (j + 1) :=
    (kmrDriftUp_iff_gt_thresholdIdx N hN C I hSurplus (j + 1)).mpr (by omega)
  have hBirth : kmrBirth N C I ε j = 1 - ε := by
    unfold kmrBirth
    rw [if_neg (by omega), if_pos hUpJ]
  have hDeath : kmrDeath N C I ε (j + 1) = ε := by
    unfold kmrDeath
    rw [if_pos hUpJ1]
    split_ifs <;> rfl
  rw [hBirth, hDeath, inv_div]

theorem kmrWeightNat_eq_pow_of_le (N : ℕ) (hN : 0 < N) (C : StagePayoffCore) (I : InterfaceKnobs)
    (hSurplus : 0 < coopSurplus C I) {ε : ℝ} :
    ∀ k : ℕ, k ≤ kmrThresholdIdx N C I → kmrWeightNat N C I ε k = (ε / (1 - ε)) ^ k
  | 0, _ => by rw [kmrWeightNat_zero, pow_zero]
  | k + 1, hk => by
    rw [kmrWeightNat_succ, kmrWeightNat_eq_pow_of_le N hN C I hSurplus k (by omega),
      kmrRatio_lt_threshold N hN C I hSurplus (by omega), pow_succ]

theorem kmrWeightNat_mul_pow_of_gt (N : ℕ) (hN : 0 < N) (C : StagePayoffCore) (I : InterfaceKnobs)
    (hSurplus : 0 < coopSurplus C I) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∀ k : ℕ, kmrThresholdIdx N C I < k →
      kmrWeightNat N C I ε k * (ε / (1 - ε)) ^ (k - (kmrThresholdIdx N C I + 1)) =
        (ε / (1 - ε)) ^ (kmrThresholdIdx N C I)
  | 0, hk => absurd hk (Nat.not_lt_zero _)
  | k + 1, hk => by
    by_cases hEq : k = kmrThresholdIdx N C I
    · subst hEq
      have hSub : kmrThresholdIdx N C I + 1 - (kmrThresholdIdx N C I + 1) = 0 := Nat.sub_self _
      rw [hSub, pow_zero, mul_one, kmrWeightNat_succ,
        kmrWeightNat_eq_pow_of_le N hN C I hSurplus _ le_rfl,
        kmrRatio_eq_threshold N hN C I hSurplus hε0, mul_one]
    · have hkGt : kmrThresholdIdx N C I < k := by omega
      have hSub : k + 1 - (kmrThresholdIdx N C I + 1) = (k - (kmrThresholdIdx N C I + 1)) + 1 := by
        omega
      have hRhoNe : ε / (1 - ε) ≠ 0 := (div_pos hε0 (sub_pos.mpr hε1)).ne'
      have ih := kmrWeightNat_mul_pow_of_gt N hN C I hSurplus hε0 hε1 k hkGt
      rw [kmrWeightNat_succ, kmrRatio_gt_threshold N hN C I hSurplus hkGt, hSub, pow_succ]
      calc
        kmrWeightNat N C I ε k * (ε / (1 - ε))⁻¹ *
            ((ε / (1 - ε)) ^ (k - (kmrThresholdIdx N C I + 1)) * (ε / (1 - ε)))
            = kmrWeightNat N C I ε k * (ε / (1 - ε)) ^ (k - (kmrThresholdIdx N C I + 1)) *
                ((ε / (1 - ε))⁻¹ * (ε / (1 - ε))) := by ring
        _ = (ε / (1 - ε)) ^ (kmrThresholdIdx N C I) * 1 := by rw [ih, inv_mul_cancel₀ hRhoNe]
        _ = (ε / (1 - ε)) ^ (kmrThresholdIdx N C I) := mul_one _

/-- Excess resistance exponent relative to `Fin.last N` in the cooperative-dominant regime
(`kmrResistToCoop < kmrResistToDefect`, i.e. `2 * m + 1 < N`). -/
noncomputable def kmrCoopExcessExp (N : ℕ) (C : StagePayoffCore) (I : InterfaceKnobs)
    (k : Fin (N + 1)) : ℕ :=
  if k.1 ≤ kmrThresholdIdx N C I then
    (N - (2 * kmrThresholdIdx N C I + 1)) + k.1
  else
    N - k.1

/-- Excess resistance exponent relative to `0` in the defection-dominant regime
(`kmrResistToDefect < kmrResistToCoop`, i.e. `N < 2 * m + 1`). -/
noncomputable def kmrDefectExcessExp (N : ℕ) (C : StagePayoffCore) (I : InterfaceKnobs)
    (k : Fin (N + 1)) : ℕ :=
  if k.1 ≤ kmrThresholdIdx N C I then
    k.1
  else
    2 * kmrThresholdIdx N C I + 1 - k.1

theorem kmrCoopExcessExp_last (N : ℕ) (hN : 0 < N) (C : StagePayoffCore) (I : InterfaceKnobs)
    (hSurplus : 0 < coopSurplus C I) :
    kmrCoopExcessExp N C I (Fin.last N) = 0 := by
  have hmLt := kmrThresholdIdx_lt N hN C I hSurplus
  unfold kmrCoopExcessExp
  rw [Fin.val_last, if_neg (by omega), Nat.sub_self]

theorem kmrCoopExcessExp_pos_of_ne_last (N : ℕ) (hN : 0 < N) (C : StagePayoffCore)
    (I : InterfaceKnobs) (hSurplus : 0 < coopSurplus C I)
    (hResist : kmrResistToCoop N C I < kmrResistToDefect N C I)
    {k : Fin (N + 1)} (hk : k ≠ Fin.last N) :
    0 < kmrCoopExcessExp N C I k := by
  have hmLt := kmrThresholdIdx_lt N hN C I hSurplus
  have hkNe : k.1 ≠ N := fun h => hk (Fin.ext (by rw [Fin.val_last]; exact h))
  unfold kmrResistToCoop kmrResistToDefect at hResist
  unfold kmrCoopExcessExp
  split_ifs <;> omega

theorem kmrDefectExcessExp_zero (N : ℕ) (C : StagePayoffCore) (I : InterfaceKnobs) :
    kmrDefectExcessExp N C I 0 = 0 := by
  unfold kmrDefectExcessExp
  rw [Fin.val_zero, if_pos (Nat.zero_le _)]

theorem kmrDefectExcessExp_pos_of_ne_zero (N : ℕ) (C : StagePayoffCore) (I : InterfaceKnobs)
    (hResist : kmrResistToDefect N C I < kmrResistToCoop N C I)
    {k : Fin (N + 1)} (hk : k ≠ 0) :
    0 < kmrDefectExcessExp N C I k := by
  have hkNe : k.1 ≠ 0 := fun h => hk (Fin.ext h)
  unfold kmrResistToCoop kmrResistToDefect at hResist
  unfold kmrDefectExcessExp
  split_ifs <;> omega

theorem kmrWeight_div_last_eq_pow (N : ℕ) (hN : 0 < N) (C : StagePayoffCore) (I : InterfaceKnobs)
    (hSurplus : 0 < coopSurplus C I)
    (hResist : kmrResistToCoop N C I < kmrResistToDefect N C I)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (k : Fin (N + 1)) :
    kmrWeight N C I ε k / kmrWeight N C I ε (Fin.last N) =
      (ε / (1 - ε)) ^ (kmrCoopExcessExp N C I k) := by
  have hmLt := kmrThresholdIdx_lt N hN C I hSurplus
  have hRhoPos : 0 < ε / (1 - ε) := div_pos hε0 (sub_pos.mpr hε1)
  have hLastEq : kmrWeight N C I ε (Fin.last N) * (ε / (1 - ε)) ^ (N - (kmrThresholdIdx N C I + 1)) =
      (ε / (1 - ε)) ^ (kmrThresholdIdx N C I) := by
    simpa [kmrWeight, Fin.val_last] using
      kmrWeightNat_mul_pow_of_gt N hN C I hSurplus hε0 hε1 N hmLt
  rw [div_eq_iff (kmrWeight_pos N C I hε0 hε1 (Fin.last N)).ne']
  unfold kmrResistToCoop kmrResistToDefect at hResist
  unfold kmrCoopExcessExp
  split_ifs with hLe
  · have hwK : kmrWeight N C I ε k = (ε / (1 - ε)) ^ k.1 :=
      kmrWeightNat_eq_pow_of_le N hN C I hSurplus k.1 hLe
    apply mul_right_cancel₀ (pow_ne_zero (N - (kmrThresholdIdx N C I + 1)) hRhoPos.ne')
    calc
      kmrWeight N C I ε k * (ε / (1 - ε)) ^ (N - (kmrThresholdIdx N C I + 1))
          = (ε / (1 - ε)) ^ (k.1 + (N - (kmrThresholdIdx N C I + 1))) := by
              rw [hwK, ← pow_add]
      _ = (ε / (1 - ε)) ^ ((N - (2 * kmrThresholdIdx N C I + 1) + k.1) + kmrThresholdIdx N C I) := by
            congr 1; omega
      _ = (ε / (1 - ε)) ^ (N - (2 * kmrThresholdIdx N C I + 1) + k.1) *
            (ε / (1 - ε)) ^ (kmrThresholdIdx N C I) := pow_add _ _ _
      _ = (ε / (1 - ε)) ^ (N - (2 * kmrThresholdIdx N C I + 1) + k.1) *
            kmrWeight N C I ε (Fin.last N) * (ε / (1 - ε)) ^ (N - (kmrThresholdIdx N C I + 1)) := by
            rw [← hLastEq, mul_assoc]
  · have hkGt : kmrThresholdIdx N C I < k.1 := by omega
    have hwK : kmrWeight N C I ε k * (ε / (1 - ε)) ^ (k.1 - (kmrThresholdIdx N C I + 1)) =
        (ε / (1 - ε)) ^ (kmrThresholdIdx N C I) :=
      kmrWeightNat_mul_pow_of_gt N hN C I hSurplus hε0 hε1 k.1 hkGt
    apply mul_right_cancel₀ (pow_ne_zero (k.1 - (kmrThresholdIdx N C I + 1)) hRhoPos.ne')
    calc
      kmrWeight N C I ε k * (ε / (1 - ε)) ^ (k.1 - (kmrThresholdIdx N C I + 1))
          = (ε / (1 - ε)) ^ (kmrThresholdIdx N C I) := hwK
      _ = kmrWeight N C I ε (Fin.last N) *
            (ε / (1 - ε)) ^ (N - (kmrThresholdIdx N C I + 1)) := hLastEq.symm
      _ = kmrWeight N C I ε (Fin.last N) *
            (ε / (1 - ε)) ^ ((N - k.1) + (k.1 - (kmrThresholdIdx N C I + 1))) := by
            congr 2; omega
      _ = (ε / (1 - ε)) ^ (N - k.1) * kmrWeight N C I ε (Fin.last N) *
            (ε / (1 - ε)) ^ (k.1 - (kmrThresholdIdx N C I + 1)) := by
            rw [pow_add]; ring

theorem kmrStationary_eq_coop_ratio (N : ℕ) (hN : 0 < N) (C : StagePayoffCore) (I : InterfaceKnobs)
    (hSurplus : 0 < coopSurplus C I)
    (hResist : kmrResistToCoop N C I < kmrResistToDefect N C I)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (k : Fin (N + 1)) :
    kmrStationary N C I ε k =
      (ε / (1 - ε)) ^ (kmrCoopExcessExp N C I k) /
        ∑ j : Fin (N + 1), (ε / (1 - ε)) ^ (kmrCoopExcessExp N C I j) := by
  have hLastNe : kmrWeight N C I ε (Fin.last N) ≠ 0 :=
    (kmrWeight_pos N C I hε0 hε1 (Fin.last N)).ne'
  unfold kmrStationary kmrNormalizer
  rw [← div_div_div_cancel_right₀ hLastNe (kmrWeight N C I ε k), Finset.sum_div,
    kmrWeight_div_last_eq_pow N hN C I hSurplus hResist hε0 hε1 k]
  congr 1
  refine Finset.sum_congr rfl fun j _ =>
    kmrWeight_div_last_eq_pow N hN C I hSurplus hResist hε0 hε1 j

theorem kmrWeight_eq_defect_pow (N : ℕ) (hN : 0 < N) (C : StagePayoffCore) (I : InterfaceKnobs)
    (hSurplus : 0 < coopSurplus C I)
    (hResist : kmrResistToDefect N C I < kmrResistToCoop N C I)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (k : Fin (N + 1)) :
    kmrWeight N C I ε k = (ε / (1 - ε)) ^ (kmrDefectExcessExp N C I k) := by
  have hRhoPos : 0 < ε / (1 - ε) := div_pos hε0 (sub_pos.mpr hε1)
  unfold kmrResistToCoop kmrResistToDefect at hResist
  unfold kmrDefectExcessExp
  split_ifs with hLe
  · exact kmrWeightNat_eq_pow_of_le N hN C I hSurplus k.1 hLe
  · have hkGt : kmrThresholdIdx N C I < k.1 := by omega
    have hwK := kmrWeightNat_mul_pow_of_gt N hN C I hSurplus hε0 hε1 k.1 hkGt
    apply mul_right_cancel₀ (pow_ne_zero (k.1 - (kmrThresholdIdx N C I + 1)) hRhoPos.ne')
    calc
      kmrWeight N C I ε k * (ε / (1 - ε)) ^ (k.1 - (kmrThresholdIdx N C I + 1))
          = (ε / (1 - ε)) ^ (kmrThresholdIdx N C I) := hwK
      _ = (ε / (1 - ε)) ^ ((2 * kmrThresholdIdx N C I + 1 - k.1) +
            (k.1 - (kmrThresholdIdx N C I + 1))) := by
            congr 1; omega
      _ = (ε / (1 - ε)) ^ (2 * kmrThresholdIdx N C I + 1 - k.1) *
            (ε / (1 - ε)) ^ (k.1 - (kmrThresholdIdx N C I + 1)) := pow_add _ _ _

theorem kmrStationary_eq_defect_ratio (N : ℕ) (hN : 0 < N) (C : StagePayoffCore)
    (I : InterfaceKnobs) (hSurplus : 0 < coopSurplus C I)
    (hResist : kmrResistToDefect N C I < kmrResistToCoop N C I)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (k : Fin (N + 1)) :
    kmrStationary N C I ε k =
      (ε / (1 - ε)) ^ (kmrDefectExcessExp N C I k) /
        ∑ j : Fin (N + 1), (ε / (1 - ε)) ^ (kmrDefectExcessExp N C I j) := by
  unfold kmrStationary kmrNormalizer
  rw [kmrWeight_eq_defect_pow N hN C I hSurplus hResist hε0 hε1 k]
  congr 1
  refine Finset.sum_congr rfl fun j _ =>
    kmrWeight_eq_defect_pow N hN C I hSurplus hResist hε0 hε1 j

theorem tendsto_kmrOdds_zero :
    Tendsto (fun ε : ℝ => ε / (1 - ε)) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have hId : Tendsto (fun ε : ℝ => ε) (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hDen : Tendsto (fun ε : ℝ => 1 - ε) (nhdsWithin 0 (Ioi 0)) (nhds (1 - 0)) :=
    tendsto_const_nhds.sub hId
  simpa using hId.div hDen (by norm_num)

theorem tendsto_kmrOdds_pow_zero {e : ℕ} (he : 0 < e) :
    Tendsto (fun ε : ℝ => (ε / (1 - ε)) ^ e) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  simpa [zero_pow (Nat.ne_of_gt he)] using tendsto_kmrOdds_zero.pow e

theorem tippingThreshold_lt_half_of_resistToCoop_lt (N : ℕ) (hN : 0 < N)
    (C : StagePayoffCore) (I : InterfaceKnobs) (hSurplus : 0 < coopSurplus C I)
    (hResist : kmrResistToCoop N C I < kmrResistToDefect N C I) :
    tippingThreshold C I < 1 / 2 := by
  have hIoo := tippingThreshold_mem_Ioo C I hSurplus
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  unfold kmrResistToCoop kmrResistToDefect kmrThresholdIdx at hResist
  have hTwo : 2 * Nat.floor ((N : ℝ) * tippingThreshold C I) + 2 ≤ N := by omega
  have hFloor : (N : ℝ) * tippingThreshold C I <
      (Nat.floor ((N : ℝ) * tippingThreshold C I) : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hCast : (2 * (Nat.floor ((N : ℝ) * tippingThreshold C I) : ℝ) + 2) ≤ (N : ℝ) := by
    exact_mod_cast hTwo
  nlinarith

/-- **Genuine Finite-Population KMR Cooperative Stochastic Stability (`kmr_markov_coop_stochastically_stable`):**
Whenever `N ≥ 2`, `0 < coopSurplus C I`, and `kmrResistToCoop N C I < kmrResistToDefect N C I`
(which entails `tippingThreshold C I < 1/2`), `kmrStationary N C I ε` is the **unique** stationary
distribution of the perturbed birth–death Markov chain for every `ε ∈ (0, 1)`, and converges as
`ε → 0⁺` to the Dirac mass `δ_N` on all-cooperation (`→ 1` at `Fin.last N`, and `→ 0` at every
`k ≠ Fin.last N`). -/
theorem kmr_markov_coop_stochastically_stable (N : ℕ) (hN : 2 ≤ N)
    (C : StagePayoffCore) (I : InterfaceKnobs)
    (hSurplus : 0 < coopSurplus C I)
    (hResist : kmrResistToCoop N C I < kmrResistToDefect N C I) :
    tippingThreshold C I < 1 / 2 ∧
    (∀ ε : ℝ, 0 < ε → ε < 1 → ∀ π' : Fin (N + 1) → ℝ,
      (∑ k : Fin (N + 1), π' k = 1) →
      (∀ k : Fin (N + 1), ∑ j : Fin (N + 1), π' j * kmrTrans N C I ε j k = π' k) →
      π' = kmrStationary N C I ε) ∧
    Tendsto (fun ε => kmrStationary N C I ε (Fin.last N)) (nhdsWithin 0 (Ioi 0)) (nhds 1) ∧
    ∀ k : Fin (N + 1), k ≠ Fin.last N →
      Tendsto (fun ε => kmrStationary N C I ε k) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have hNpos : 0 < N := by omega
  have hDenTendsto :
      Tendsto (fun ε : ℝ => ∑ j : Fin (N + 1), (ε / (1 - ε)) ^ (kmrCoopExcessExp N C I j))
        (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
    have hSumLim :
        Tendsto (fun ε : ℝ => ∑ j : Fin (N + 1), (ε / (1 - ε)) ^ (kmrCoopExcessExp N C I j))
          (nhdsWithin 0 (Ioi 0))
          (nhds (∑ j : Fin (N + 1), if j = Fin.last N then (1 : ℝ) else 0)) := by
      refine tendsto_finsetSum Finset.univ fun j _ => ?_
      by_cases hj : j = Fin.last N
      · subst hj
        rw [if_pos rfl, kmrCoopExcessExp_last N hNpos C I hSurplus]
        simp only [pow_zero]
        exact tendsto_const_nhds
      · rw [if_neg hj]
        exact tendsto_kmrOdds_pow_zero
          (kmrCoopExcessExp_pos_of_ne_last N hNpos C I hSurplus hResist hj)
    have hSumOne : (∑ j : Fin (N + 1), if j = Fin.last N then (1 : ℝ) else 0) = 1 := by
      simp
    rwa [hSumOne] at hSumLim
  have hEvEq : ∀ k : Fin (N + 1),
      (fun ε : ℝ => (ε / (1 - ε)) ^ (kmrCoopExcessExp N C I k) /
          ∑ j : Fin (N + 1), (ε / (1 - ε)) ^ (kmrCoopExcessExp N C I j)) =ᶠ[nhdsWithin 0 (Ioi 0)]
        (fun ε : ℝ => kmrStationary N C I ε k) := fun k => by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
    exact (kmrStationary_eq_coop_ratio N hNpos C I hSurplus hResist hε.1 (by linarith [hε.2]) k).symm
  refine ⟨tippingThreshold_lt_half_of_resistToCoop_lt N hNpos C I hSurplus hResist,
    fun ε hε0 hε1 π' hSum hStat => kmrStationary_unique N C I hε0 hε1 π' hSum hStat, ?_, ?_⟩
  · have hNum : Tendsto (fun ε : ℝ => (ε / (1 - ε)) ^ (kmrCoopExcessExp N C I (Fin.last N)))
        (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
      rw [kmrCoopExcessExp_last N hNpos C I hSurplus]
      simp only [pow_zero]
      exact tendsto_const_nhds
    have hDiv : Tendsto (fun ε : ℝ => (ε / (1 - ε)) ^ (kmrCoopExcessExp N C I (Fin.last N)) /
          ∑ j : Fin (N + 1), (ε / (1 - ε)) ^ (kmrCoopExcessExp N C I j))
        (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
      simpa using hNum.div hDenTendsto one_ne_zero
    exact hDiv.congr' (hEvEq (Fin.last N))
  · intro k hk
    have hNum : Tendsto (fun ε : ℝ => (ε / (1 - ε)) ^ (kmrCoopExcessExp N C I k))
        (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
      tendsto_kmrOdds_pow_zero
        (kmrCoopExcessExp_pos_of_ne_last N hNpos C I hSurplus hResist hk)
    have hDiv : Tendsto (fun ε : ℝ => (ε / (1 - ε)) ^ (kmrCoopExcessExp N C I k) /
          ∑ j : Fin (N + 1), (ε / (1 - ε)) ^ (kmrCoopExcessExp N C I j))
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      simpa using hNum.div hDenTendsto one_ne_zero
    exact hDiv.congr' (hEvEq k)

/-- **Genuine Finite-Population KMR Defection Stochastic Stability — Opposite Strict-Resistance
Regime (`kmr_markov_defect_stochastically_stable`):**
Whenever `N ≥ 2`, `0 < coopSurplus C I`, and `kmrResistToDefect N C I < kmrResistToCoop N C I`
(the equal-resistance tie `kmrResistToCoop = kmrResistToDefect` is a separate boundary case),
`kmrStationary N C I ε` is the **unique** stationary distribution for every `ε ∈ (0, 1)`, and
converges as `ε → 0⁺` to the Dirac mass `δ_0` on all-defection (`→ 1` at `0`, and `→ 0` at every
`k ≠ 0`). -/
theorem kmr_markov_defect_stochastically_stable (N : ℕ) (hN : 2 ≤ N)
    (C : StagePayoffCore) (I : InterfaceKnobs)
    (hSurplus : 0 < coopSurplus C I)
    (hResist : kmrResistToDefect N C I < kmrResistToCoop N C I) :
    (∀ ε : ℝ, 0 < ε → ε < 1 → ∀ π' : Fin (N + 1) → ℝ,
      (∑ k : Fin (N + 1), π' k = 1) →
      (∀ k : Fin (N + 1), ∑ j : Fin (N + 1), π' j * kmrTrans N C I ε j k = π' k) →
      π' = kmrStationary N C I ε) ∧
    Tendsto (fun ε => kmrStationary N C I ε 0) (nhdsWithin 0 (Ioi 0)) (nhds 1) ∧
    ∀ k : Fin (N + 1), k ≠ 0 →
      Tendsto (fun ε => kmrStationary N C I ε k) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have hNpos : 0 < N := by omega
  have hDenTendsto :
      Tendsto (fun ε : ℝ => ∑ j : Fin (N + 1), (ε / (1 - ε)) ^ (kmrDefectExcessExp N C I j))
        (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
    have hSumLim :
        Tendsto (fun ε : ℝ => ∑ j : Fin (N + 1), (ε / (1 - ε)) ^ (kmrDefectExcessExp N C I j))
          (nhdsWithin 0 (Ioi 0))
          (nhds (∑ j : Fin (N + 1), if j = 0 then (1 : ℝ) else 0)) := by
      refine tendsto_finsetSum Finset.univ fun j _ => ?_
      by_cases hj : j = 0
      · subst hj
        rw [if_pos rfl, kmrDefectExcessExp_zero]
        simp only [pow_zero]
        exact tendsto_const_nhds
      · rw [if_neg hj]
        exact tendsto_kmrOdds_pow_zero (kmrDefectExcessExp_pos_of_ne_zero N C I hResist hj)
    have hSumOne : (∑ j : Fin (N + 1), if j = (0 : Fin (N + 1)) then (1 : ℝ) else 0) = 1 := by
      simp
    rwa [hSumOne] at hSumLim
  have hEvEq : ∀ k : Fin (N + 1),
      (fun ε : ℝ => (ε / (1 - ε)) ^ (kmrDefectExcessExp N C I k) /
          ∑ j : Fin (N + 1), (ε / (1 - ε)) ^ (kmrDefectExcessExp N C I j)) =ᶠ[nhdsWithin 0 (Ioi 0)]
        (fun ε : ℝ => kmrStationary N C I ε k) := fun k => by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
    exact (kmrStationary_eq_defect_ratio N hNpos C I hSurplus hResist hε.1 (by linarith [hε.2]) k).symm
  refine ⟨fun ε hε0 hε1 π' hSum hStat => kmrStationary_unique N C I hε0 hε1 π' hSum hStat,
    ?_, ?_⟩
  · have hNum : Tendsto (fun ε : ℝ => (ε / (1 - ε)) ^ (kmrDefectExcessExp N C I 0))
        (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
      rw [kmrDefectExcessExp_zero]
      simp only [pow_zero]
      exact tendsto_const_nhds
    have hDiv : Tendsto (fun ε : ℝ => (ε / (1 - ε)) ^ (kmrDefectExcessExp N C I 0) /
          ∑ j : Fin (N + 1), (ε / (1 - ε)) ^ (kmrDefectExcessExp N C I j))
        (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
      simpa using hNum.div hDenTendsto one_ne_zero
    exact hDiv.congr' (hEvEq 0)
  · intro k hk
    have hNum : Tendsto (fun ε : ℝ => (ε / (1 - ε)) ^ (kmrDefectExcessExp N C I k))
        (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
      tendsto_kmrOdds_pow_zero (kmrDefectExcessExp_pos_of_ne_zero N C I hResist hk)
    have hDiv : Tendsto (fun ε : ℝ => (ε / (1 - ε)) ^ (kmrDefectExcessExp N C I k) /
          ∑ j : Fin (N + 1), (ε / (1 - ε)) ^ (kmrDefectExcessExp N C I j))
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      simpa using hNum.div hDenTendsto one_ne_zero
    exact hDiv.congr' (hEvEq k)

/-- Whenever `tippingThreshold C I < 1 / 2`, every sufficiently large population `N ≥ N₀` satisfies
`kmrResistToCoop N C I < kmrResistToDefect N C I` and concentrates `kmrStationary` on `δ_N`. -/
theorem kmr_markov_coop_stochastically_stable_eventually
    (C : StagePayoffCore) (I : InterfaceKnobs)
    (hSurplus : 0 < coopSurplus C I) (hLt : tippingThreshold C I < 1 / 2) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      kmrResistToCoop N C I < kmrResistToDefect N C I ∧
      Tendsto (fun ε => kmrStationary N C I ε (Fin.last N)) (nhdsWithin 0 (Ioi 0)) (nhds 1) ∧
      ∀ k : Fin (N + 1), k ≠ Fin.last N →
        Tendsto (fun ε => kmrStationary N C I ε k) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have hIoo := tippingThreshold_mem_Ioo C I hSurplus
  have hGap : 0 < 1 - 2 * tippingThreshold C I := by linarith
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / (1 - 2 * tippingThreshold C I))
  refine ⟨max M 2, le_max_right M 2, fun N hN => ?_⟩
  have hN2 : 2 ≤ N := le_trans (le_max_right M 2) hN
  have hNM : M ≤ N := le_trans (le_max_left M 2) hN
  have hMLt : 1 < (M : ℝ) * (1 - 2 * tippingThreshold C I) := (div_lt_iff₀ hGap).mp hM
  have hNLt : 1 < (N : ℝ) * (1 - 2 * tippingThreshold C I) := by
    have hCast : (M : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hNM
    nlinarith
  have hFloorLe : (kmrThresholdIdx N C I : ℝ) ≤ (N : ℝ) * tippingThreshold C I :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) hIoo.1.le)
  have hRealLt : 2 * (kmrThresholdIdx N C I : ℝ) + 1 < (N : ℝ) := by linarith
  have hNatLt : 2 * kmrThresholdIdx N C I + 1 < N := by exact_mod_cast hRealLt
  have hResist : kmrResistToCoop N C I < kmrResistToDefect N C I := by
    unfold kmrResistToCoop kmrResistToDefect
    omega
  have hLim := kmr_markov_coop_stochastically_stable N hN2 C I hSurplus hResist
  exact ⟨hResist, hLim.2.2.1, hLim.2.2.2⟩

/-- Opposite strict-resistance regime: whenever `1 / 2 < tippingThreshold C I`, every sufficiently
large population `N ≥ N₀` satisfies `kmrResistToDefect N C I < kmrResistToCoop N C I` and
concentrates the unique stationary distribution `kmrStationary` on `δ_0`. -/
theorem kmr_markov_defect_stochastically_stable_eventually
    (C : StagePayoffCore) (I : InterfaceKnobs)
    (hSurplus : 0 < coopSurplus C I) (hGt : 1 / 2 < tippingThreshold C I) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      kmrResistToDefect N C I < kmrResistToCoop N C I ∧
      Tendsto (fun ε => kmrStationary N C I ε 0) (nhdsWithin 0 (Ioi 0)) (nhds 1) ∧
      ∀ k : Fin (N + 1), k ≠ 0 →
        Tendsto (fun ε => kmrStationary N C I ε k) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have hGap : 0 < 2 * tippingThreshold C I - 1 := by linarith
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / (2 * tippingThreshold C I - 1))
  refine ⟨max M 2, le_max_right M 2, fun N hN => ?_⟩
  have hN2 : 2 ≤ N := le_trans (le_max_right M 2) hN
  have hNM : M ≤ N := le_trans (le_max_left M 2) hN
  have hMLt : 1 < (M : ℝ) * (2 * tippingThreshold C I - 1) := (div_lt_iff₀ hGap).mp hM
  have hNLt : 1 < (N : ℝ) * (2 * tippingThreshold C I - 1) := by
    have hCast : (M : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hNM
    nlinarith
  have hLtFloor : (N : ℝ) * tippingThreshold C I < (kmrThresholdIdx N C I : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hRealLt : (N : ℝ) < 2 * (kmrThresholdIdx N C I : ℝ) + 1 := by linarith
  have hNatLt : N < 2 * kmrThresholdIdx N C I + 1 := by exact_mod_cast hRealLt
  have hResist : kmrResistToDefect N C I < kmrResistToCoop N C I := by
    unfold kmrResistToCoop kmrResistToDefect
    omega
  have hLim := kmr_markov_defect_stochastically_stable N hN2 C I hSurplus hResist
  exact ⟨hResist, hLim.2.1, hLim.2.2⟩

/-! ## Part 4: Concrete Interface-Knob Flip Witness & Firewall 2 Preservation -/

/-- **Concrete Markov-Chain Basin Flip Under Invariant Stage Returns
(`interface_knobs_flip_markov_stationary_limit`):**
On `fixedStageCore` (`g = 1/2, l = 4, δ = 4/5`) at population size `N = 10`, with `gc2StageReturn`
identically invariant (`stageReturn_invariant_under_interface`):
- Under `subcriticalKnobs` (`x* = 16/21`), `kmrThresholdIdx = 7`, `kmrResistToDefect = 3 < 8 = kmrResistToCoop`,
  and the exact Markov stationary distribution `kmrStationary 10 fixedStageCore subcriticalKnobs ε`
  converges as `ε → 0⁺` to `δ_0` (`→ 1` at `0`, `→ 0` at every `k ≠ 0`).
- Under `supercriticalKnobs` (`x* = 1/7`), `kmrThresholdIdx = 1`, `kmrResistToCoop = 2 < 9 = kmrResistToDefect`,
  and the exact Markov stationary distribution `kmrStationary 10 fixedStageCore supercriticalKnobs ε`
  converges as `ε → 0⁺` to `δ_10` (`→ 1` at `Fin.last 10`, `→ 0` at every `k ≠ Fin.last 10`). -/
theorem interface_knobs_flip_markov_stationary_limit :
    (gc2Game (toGC2Spec fixedStageCore subcriticalKnobs.q subcriticalKnobs.hqHalf
        subcriticalKnobs.hq1)).stageReturn =
      (gc2Game (toGC2Spec fixedStageCore supercriticalKnobs.q supercriticalKnobs.hqHalf
        supercriticalKnobs.hq1)).stageReturn ∧
    kmrResistToDefect 10 fixedStageCore subcriticalKnobs = 3 ∧
    kmrResistToCoop 10 fixedStageCore subcriticalKnobs = 8 ∧
    kmrResistToCoop 10 fixedStageCore supercriticalKnobs = 2 ∧
    kmrResistToDefect 10 fixedStageCore supercriticalKnobs = 9 ∧
    (∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      (∀ k : Fin 11, ∑ j : Fin 11,
        kmrStationary 10 fixedStageCore subcriticalKnobs ε j *
          kmrTrans 10 fixedStageCore subcriticalKnobs ε j k =
        kmrStationary 10 fixedStageCore subcriticalKnobs ε k) ∧
      (∀ k : Fin 11, ∑ j : Fin 11,
        kmrStationary 10 fixedStageCore supercriticalKnobs ε j *
          kmrTrans 10 fixedStageCore supercriticalKnobs ε j k =
        kmrStationary 10 fixedStageCore supercriticalKnobs ε k)) ∧
    (Tendsto (fun ε => kmrStationary 10 fixedStageCore subcriticalKnobs ε 0)
        (nhdsWithin 0 (Ioi 0)) (nhds 1) ∧
      ∀ k : Fin 11, k ≠ 0 →
        Tendsto (fun ε => kmrStationary 10 fixedStageCore subcriticalKnobs ε k)
          (nhdsWithin 0 (Ioi 0)) (nhds 0)) ∧
    (Tendsto (fun ε => kmrStationary 10 fixedStageCore supercriticalKnobs ε (Fin.last 10))
        (nhdsWithin 0 (Ioi 0)) (nhds 1) ∧
      ∀ k : Fin 11, k ≠ Fin.last 10 →
        Tendsto (fun ε => kmrStationary 10 fixedStageCore supercriticalKnobs ε k)
          (nhdsWithin 0 (Ioi 0)) (nhds 0)) := by
  have hW := concrete_fixed_payoff_interface_steering_witness
  have hTipSub : tippingThreshold fixedStageCore subcriticalKnobs = 16 / 21 := hW.2.1
  have hTipSup : tippingThreshold fixedStageCore supercriticalKnobs = 1 / 7 := hW.2.2.1
  have hSurpSub : 0 < coopSurplus fixedStageCore subcriticalKnobs := by
    apply coopSurplus_pos_of_zhige
    dsimp [fixedStageCore, subcriticalKnobs]; norm_num
  have hSurpSup : 0 < coopSurplus fixedStageCore supercriticalKnobs := by
    apply coopSurplus_pos_of_zhige
    dsimp [fixedStageCore, supercriticalKnobs]; norm_num
  have hFloorSub : kmrThresholdIdx 10 fixedStageCore subcriticalKnobs = 7 := by
    unfold kmrThresholdIdx
    rw [hTipSub]
    exact Nat.floor_eq_iff (by norm_num) |>.mpr ⟨by norm_num, by norm_num⟩
  have hFloorSup : kmrThresholdIdx 10 fixedStageCore supercriticalKnobs = 1 := by
    unfold kmrThresholdIdx
    rw [hTipSup]
    exact Nat.floor_eq_iff (by norm_num) |>.mpr ⟨by norm_num, by norm_num⟩
  have hRDSub : kmrResistToDefect 10 fixedStageCore subcriticalKnobs = 3 := by
    unfold kmrResistToDefect; rw [hFloorSub]
  have hRCSub : kmrResistToCoop 10 fixedStageCore subcriticalKnobs = 8 := by
    unfold kmrResistToCoop; rw [hFloorSub]
  have hRCSup : kmrResistToCoop 10 fixedStageCore supercriticalKnobs = 2 := by
    unfold kmrResistToCoop; rw [hFloorSup]
  have hRDSup : kmrResistToDefect 10 fixedStageCore supercriticalKnobs = 9 := by
    unfold kmrResistToDefect; rw [hFloorSup]
  have hLimSub := kmr_markov_defect_stochastically_stable 10 (by omega)
    fixedStageCore subcriticalKnobs hSurpSub (by rw [hRDSub, hRCSub]; omega)
  have hLimSup := kmr_markov_coop_stochastically_stable 10 (by omega)
    fixedStageCore supercriticalKnobs hSurpSup (by rw [hRCSup, hRDSup]; omega)
  exact ⟨hW.1, hRDSub, hRCSub, hRCSup, hRDSup,
    fun ε hε0 hεHalf =>
      ⟨fun k => kmrStationary_is_stationary 10 fixedStageCore subcriticalKnobs
          hε0 (by linarith) k,
       fun k => kmrStationary_is_stationary 10 fixedStageCore supercriticalKnobs
          hε0 (by linarith) k⟩,
    ⟨hLimSub.2.1, hLimSub.2.2⟩, ⟨hLimSup.2.2.1, hLimSup.2.2.2⟩⟩

/-- Dynamical-only Markov basin-steering predicate over `(N, C, I)`: exact `ε → 0⁺` stationary
concentration on all-cooperation `δ_N` together with `StructuralSteersToCoop`. -/
def MarkovSteersToCoop (d : ℕ × StagePayoffCore × InterfaceKnobs) : Prop :=
  2 ≤ d.1 ∧
  StructuralSteersToCoop (d.2.1, d.2.2) ∧
  kmrResistToCoop d.1 d.2.1 d.2.2 < kmrResistToDefect d.1 d.2.1 d.2.2 ∧
  Tendsto (fun ε => kmrStationary d.1 d.2.1 d.2.2 ε (Fin.last d.1))
    (nhdsWithin 0 (Ioi 0)) (nhds 1)

/-- **Firewall 2 Preservation Under Markov Stationary-Measure Flip
(`markov_basin_flip_preserves_firewall2`):**
For any `(N, C, I)` (`N ≥ 2`) satisfying the APS patience threshold, positive `coopSurplus`, and
`kmrResistToCoop N C I < kmrResistToDefect N C I`:
1. `MarkovSteersToCoop (N, C, I)` holds (genuine `ε → 0⁺` convergence of `kmrStationary` to `δ_N`
   together with `StructuralSteersToCoop`);
2. For ANY evaluative parameter space `V` and ANY parameter-only normative target `Target : V → Prop`
   admitting a rival `v₀` (`¬ Target v₀`), `fun d _ => MarkovSteersToCoop d` is
   `EvaluativeIndependence.Independent` of `V` and NEVER entails `Target` (`Independent.cannot_entail`);
3. For ANY instance-dependent normative target `TargetDep` admitting a rival `v₀` at `(N, C, I)`
   (`¬ TargetDep (N, C, I) v₀`), `fun d _ => MarkovSteersToCoop d` is `Independent` of `V` and
   NEVER entails `TargetDep` (`Independent.cannot_entail_dep`). -/
theorem markov_basin_flip_preserves_firewall2
    (N : ℕ) (hN : 2 ≤ N) (C : StagePayoffCore) (I : InterfaceKnobs)
    (hAPS : (1 - C.δ) * C.g ≤ C.δ * I.q)
    (hSurplus : 0 < coopSurplus C I)
    (hResist : kmrResistToCoop N C I < kmrResistToDefect N C I) :
    MarkovSteersToCoop (N, C, I) ∧
    (∀ {V : Type*} {Target : V → Prop} {v₀ : V}, ¬ Target v₀ →
      let markovLaw : (ℕ × StagePayoffCore × InterfaceKnobs) → V → Prop :=
        fun d _ => MarkovSteersToCoop d
      Becoming.EvaluativeIndependence.Independent markovLaw ∧
      ¬ (∀ d v, markovLaw d v → Target v)) ∧
    (∀ {V : Type*} {TargetDep : (ℕ × StagePayoffCore × InterfaceKnobs) → V → Prop} {v₀ : V},
      ¬ TargetDep (N, C, I) v₀ →
      let markovLaw : (ℕ × StagePayoffCore × InterfaceKnobs) → V → Prop :=
        fun d _ => MarkovSteersToCoop d
      Becoming.EvaluativeIndependence.Independent markovLaw ∧
      ¬ (∀ d v, markovLaw d v → TargetDep d v)) := by
  have hCoop := kmr_markov_coop_stochastically_stable N hN C I hSurplus hResist
  have hHolds : MarkovSteersToCoop (N, C, I) :=
    ⟨hN, ⟨hAPS, hSurplus, hCoop.1⟩, hResist, hCoop.2.2.1⟩
  refine ⟨hHolds, ?_, ?_⟩
  · intro V Target v₀ hFails markovLaw
    have hInd : Becoming.EvaluativeIndependence.Independent markovLaw :=
      Becoming.EvaluativeIndependence.independent_of_dynamics MarkovSteersToCoop
    exact ⟨hInd, hInd.cannot_entail (d := (N, C, I)) (v := v₀) hHolds hFails⟩
  · intro V TargetDep v₀ hFails markovLaw
    have hInd : Becoming.EvaluativeIndependence.Independent markovLaw :=
      Becoming.EvaluativeIndependence.independent_of_dynamics MarkovSteersToCoop
    exact ⟨hInd, hInd.cannot_entail_dep (d := (N, C, I)) (v := v₀) hHolds hFails⟩

/-! ## Part 5 (Gap 5C): Firewall-1 Precautionary Scope Widening & Exact Firewall-2 Ceiling -/

/-- Nominal prior-expected reflux burden over uncertain candidate coupling scenarios `S`. -/
noncomputable def expectedRefluxBurden {U : Type*} (S : Finset U) (π ℓ : U → ℝ) : ℝ :=
  ∑ u ∈ S, π u * ℓ u

/-- Worst-case reflux burden across all potentially-coupled candidate scenarios `S`. -/
noncomputable def worstCaseRefluxBurden {U : Type*} (S : Finset U) (hNe : S.Nonempty)
    (ℓ : U → ℝ) : ℝ :=
  S.sup' hNe ℓ

/-- Explicit finite risk-aversion threshold above which `riskSensitiveValue S π ℓ θ` strictly exceeds
an intermediate threshold `τ` whenever an unrefuted candidate reflux scenario `uSev ∈ S` satisfies
`τ < ℓ uSev`. -/
theorem precautionary_exceeds_threshold_of_tail_scenario {U : Type*} (S : Finset U)
    (π ℓ : U → ℝ) (hπ : IsFullSupportPrior S π)
    {uSev : U} (huSev : uSev ∈ S) {τ : ℝ} (hTauLt : τ < ℓ uSev) :
    ∃ θ₀ : ℝ, 0 < θ₀ ∧ ∀ θ : ℝ, θ₀ ≤ θ →
      τ < riskSensitiveValue S π ℓ θ := by
  have hGap : 0 < ℓ uSev - τ := sub_pos.mpr hTauLt
  have hPiLeOne : π uSev ≤ 1 := by
    calc π uSev ≤ ∑ u ∈ S, π u := Finset.single_le_sum (fun u hu => (hπ.1 u hu).le) huSev
      _ = 1 := hπ.2
  have hLogNonpos : Real.log (π uSev) ≤ 0 := Real.log_nonpos (hπ.1 uSev huSev).le hPiLeOne
  let θ₀ : ℝ := max 1 ((-Real.log (π uSev)) / (ℓ uSev - τ) + 1)
  have hθ₀Pos : 0 < θ₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨θ₀, hθ₀Pos, fun θ hθ => ?_⟩
  have hθPos : 0 < θ := lt_of_lt_of_le hθ₀Pos hθ
  have hθGt : (-Real.log (π uSev)) / (ℓ uSev - τ) < θ := by
    have hLe : (-Real.log (π uSev)) / (ℓ uSev - τ) + 1 ≤ θ :=
      le_trans (le_max_right _ _) hθ
    linarith
  have hMul : -Real.log (π uSev) < θ * (ℓ uSev - τ) := by
    have h := (div_lt_iff₀ hGap).mp hθGt
    linarith
  have hDiv : -Real.log (π uSev) / θ < ℓ uSev - τ :=
    (div_lt_iff₀ hθPos).mpr (by linarith)
  have hLower := le_riskSensitiveValue_of_mem S π ℓ hπ huSev hθPos
  have hNegDiv : Real.log (π uSev) / θ = -(-Real.log (π uSev) / θ) := by ring
  linarith

/-- Candidate coupling scenarios in `S` left unrefuted by finite monitor `m` at observation
horizon `T` under `obs` and scenario-to-trace map `scenarioTrace`. -/
def unrefutedScenarios {U : Type*} {St Obs : Type}
    (S : Finset U) (obs : St → Obs) (scenarioTrace : U → (Nat → St))
    (m : PremiseMonitor Obs) (T : Nat) : Finset U :=
  S.filter (fun u => m.refutes (tracePrefix (upStreamOf obs (scenarioTrace u)) T) = false)

/-- **Gap 5C Flagship Theorem 1 (`precautionary_minimax_widens_to_candidate_reflux`):**
Genuinely couples Firewall 1 (`Becoming.PremiseRecognition.no_green_light_from_agreement`) to
Donsker–Varadhan precautionary evaluation (`OperationalSpace.DonskerVaradhan`) over a finite
candidate scenario set `S : Finset U` via `scenarioTrace : U → (Nat → St)`:
Suppose a nominal scenario `uNom ∈ S` satisfies `Premise (scenarioTrace uNom)`, EVERY candidate
`u ∈ S` agrees observationally with `uNom` through horizon `T`
(`∀ u ∈ S, ∀ t ≤ T, obs (scenarioTrace u t) = obs (scenarioTrace uNom t)`), and a severe
delayed-reflux scenario `uSev ∈ S` violates `Premise (scenarioTrace uSev)` with
`expectedRefluxBurden S π ℓ < τ < ℓ uSev`.
Then for EVERY sound finite monitor `m` (`MonitorSound Premise obs m`):
1. **Firewall-1 Observational Retention:** `m` leaves EVERY `u ∈ S` unrefuted at every `t ≤ T`
   with verdict `.u` (never `.t`), so observational filtering at horizon `T` retains the exact
   full candidate set `unrefutedScenarios S obs scenarioTrace m T = S` (including the premise-violating
   `uSev`) and preserves the full-support prior `IsFullSupportPrior (unrefutedScenarios ...) π`;
2. **Donsker–Varadhan Precautionary Minimax Limit on Monitor-Retained Scenarios:** On
   `S_m := unrefutedScenarios S obs scenarioTrace m T`, `riskSensitiveValue S_m π ℓ θ` is monotone
   in `θ`, converges as `θ → 0⁺` to `expectedRefluxBurden S_m π ℓ`, and converges as `θ → +∞` to
   `worstCaseRefluxBurden S_m hNe_m ℓ`;
3. **Strict Widening & Threshold Crossing:** Above an explicit finite risk-aversion threshold
   `θ₀ > 0`, `riskSensitiveValue S_m π ℓ θ` strictly exceeds `τ` (flipping the course from
   nominally acceptable `expected < τ` to precautionarily rejected `τ < riskSensitiveValue ≤ worstCase`). -/
theorem precautionary_minimax_widens_to_candidate_reflux
    {St Obs : Type} (Premise : (Nat → St) → Prop) (obs : St → Obs) (T : Nat)
    {U : Type*} (S : Finset U) (scenarioTrace : U → (Nat → St))
    {uNom : U} (hNomGood : Premise (scenarioTrace uNom))
    (hAgreeAll : ∀ u ∈ S, ∀ t, t ≤ T → obs (scenarioTrace u t) = obs (scenarioTrace uNom t))
    (π ℓ : U → ℝ) (hπ : IsFullSupportPrior S π)
    {uSev : U} (huSev : uSev ∈ S) (hSevBad : ¬ Premise (scenarioTrace uSev))
    (hSev : expectedRefluxBurden S π ℓ < ℓ uSev)
    {τ : ℝ} (hTauLo : expectedRefluxBurden S π ℓ < τ) (hTauHi : τ < ℓ uSev) :
    ∀ m : PremiseMonitor Obs, MonitorSound Premise obs m →
      let S_m := unrefutedScenarios S obs scenarioTrace m T
      (∀ u ∈ S, ∀ t, t ≤ T →
        m.refutes (tracePrefix (upStreamOf obs (scenarioTrace u)) t) = false ∧
        monitorVerdict m (tracePrefix (upStreamOf obs (scenarioTrace u)) t) = .u ∧
        monitorVerdict m (tracePrefix (upStreamOf obs (scenarioTrace u)) t) ≠ .t) ∧
      S_m = S ∧
      (uSev ∈ S_m ∧ ¬ Premise (scenarioTrace uSev)) ∧
      IsFullSupportPrior S_m π ∧
      ∃ hNe_m : S_m.Nonempty,
        (∀ θ₁ θ₂ : ℝ, 0 < θ₁ → θ₁ ≤ θ₂ →
          riskSensitiveValue S_m π ℓ θ₁ ≤ riskSensitiveValue S_m π ℓ θ₂) ∧
        Tendsto (fun θ => riskSensitiveValue S_m π ℓ θ) (nhdsWithin 0 (Ioi 0))
          (nhds (expectedRefluxBurden S_m π ℓ)) ∧
        Tendsto (fun θ => riskSensitiveValue S_m π ℓ θ) atTop
          (nhds (worstCaseRefluxBurden S_m hNe_m ℓ)) ∧
        expectedRefluxBurden S_m π ℓ < worstCaseRefluxBurden S_m hNe_m ℓ ∧
        (∃ θ₀ : ℝ, 0 < θ₀ ∧ ∀ θ : ℝ, θ₀ ≤ θ →
          expectedRefluxBurden S_m π ℓ < τ ∧
          τ < riskSensitiveValue S_m π ℓ θ ∧
          riskSensitiveValue S_m π ℓ θ ≤ worstCaseRefluxBurden S_m hNe_m ℓ) := by
  intro m hm S_m
  have hNoGreen : ∀ u ∈ S, ∀ t, t ≤ T →
      m.refutes (tracePrefix (upStreamOf obs (scenarioTrace u)) t) = false ∧
      monitorVerdict m (tracePrefix (upStreamOf obs (scenarioTrace u)) t) = .u ∧
      monitorVerdict m (tracePrefix (upStreamOf obs (scenarioTrace u)) t) ≠ .t :=
    fun u hu => no_green_light_from_agreement Premise obs T (scenarioTrace uNom) (scenarioTrace u)
      hNomGood (fun t ht => (hAgreeAll u hu t ht).symm) m hm
  have hRetain : S_m = S := by
    dsimp [S_m, unrefutedScenarios]
    refine Finset.filter_true_of_mem fun u hu => ?_
    exact (hNoGreen u hu T (Nat.le_refl T)).1
  have hπ_m : IsFullSupportPrior S_m π := hRetain.symm ▸ hπ
  have hNe_m : S_m.Nonempty := nonempty_of_isFullSupportPrior hπ_m
  have huSev_m : uSev ∈ S_m := hRetain.symm ▸ huSev
  have hExpEq : expectedRefluxBurden S_m π ℓ = expectedRefluxBurden S π ℓ := by
    unfold expectedRefluxBurden
    rw [hRetain]
  have hSevLeSup : ℓ uSev ≤ worstCaseRefluxBurden S_m hNe_m ℓ := Finset.le_sup' ℓ huSev_m
  obtain ⟨θ₀, hθ₀Pos, hExceeds⟩ :=
    precautionary_exceeds_threshold_of_tail_scenario S_m π ℓ hπ_m huSev_m hTauHi
  refine ⟨hNoGreen, hRetain, ⟨huSev_m, hSevBad⟩, hπ_m, hNe_m,
    fun θ₁ θ₂ h1 h12 => riskSensitiveValue_mono_theta S_m π ℓ hπ_m h1 h12,
    tendsto_riskSensitiveValue_zero_right S_m π ℓ hπ_m,
    tendsto_riskSensitiveValue_atTop S_m hNe_m π ℓ hπ_m,
    lt_of_lt_of_le (hExpEq.symm ▸ hSev) hSevLeSup,
    ⟨θ₀, hθ₀Pos, fun θ hθ =>
      ⟨hExpEq.symm ▸ hTauLo, hExceeds θ hθ,
        riskSensitiveValue_le_sup S_m hNe_m π ℓ hπ_m (lt_of_lt_of_le hθ₀Pos hθ)⟩⟩⟩

/-- Concrete 2-scenario `PremiseRecognition.conePlantRun` family for `drainMax = 1, R₀ = 2, T = 5`:
- `false` (`uNom`): zero downstream drain (`conePlantPremise 1` holds forever);
- `true` (`uSev`): zero drain for `t < 5`, then abrupt drain `2` at `t = 5`, matching
  `conePlantPortObs` identically for all `t ≤ 5` before collapsing to `downReserve = 0` at `t = 6`. -/
def concretePrecautionaryTrace : Bool → (Nat → ConePlantState)
  | false => conePlantRun (fun _ => 1) 2 1 (fun _ => 0)
  | true  => conePlantRun (fun _ => 1) 2 1 (fun t => if Nat.blt t 5 then 0 else 2)

/-- **Concrete End-to-End Witness for Firewall-1 Precautionary Scope Widening
(`precautionary_widening_concrete_witness`):**
Instantiates `precautionary_minimax_widens_to_candidate_reflux` directly on `concretePrecautionaryTrace`
(`PremiseRecognition.conePlantRun`), `conePlantPortObs`, `conePlantPremise 1`, and concrete sound
monitor `witnessPortMonitor` at horizon `T = 5`, with `S = {false, true}`, `π = (9/10, 1/10)`,
`ℓ = (0, 10)`, and rejection threshold `τ = 5`:
- `false` satisfies `conePlantPremise 1`, `true` violates it at `t = 6` (`downReserve = 0`), yet both
  agree identically on `conePlantPortObs` for all `t ≤ 5`;
- `witnessPortMonitor` is sound (`witnessPortMonitor_sound 1`), passes both scenarios through `T = 5`
  with verdict `.u`, and retains `unrefutedScenarios S ... = S`;
- On the monitor-retained scenario set `S_m`, `expectedRefluxBurden = 1 < 5`, `worstCaseRefluxBurden = 10`,
  `riskSensitiveValue S_m π ℓ θ → 10` as `θ → +∞`, and `5 < riskSensitiveValue S_m π ℓ θ ≤ 10`
  for all `θ ≥ θ₀`. -/
theorem precautionary_widening_concrete_witness :
    let S : Finset Bool := Finset.univ
    let π : Bool → ℝ := fun b => if b then 1 / 10 else 9 / 10
    let ℓ : Bool → ℝ := fun b => if b then 10 else 0
    let S_m := unrefutedScenarios S conePlantPortObs concretePrecautionaryTrace witnessPortMonitor 5
    MonitorSound (conePlantPremise 1) conePlantPortObs witnessPortMonitor ∧
    conePlantPremise 1 (concretePrecautionaryTrace false) ∧
    ¬ conePlantPremise 1 (concretePrecautionaryTrace true) ∧
    (∀ b ∈ S, ∀ t, t ≤ 5 →
      conePlantPortObs (concretePrecautionaryTrace b t) =
        conePlantPortObs (concretePrecautionaryTrace false t)) ∧
    monitorVerdict witnessPortMonitor
      (tracePrefix (upStreamOf conePlantPortObs (concretePrecautionaryTrace true)) 5) = .u ∧
    S_m = S ∧
    IsFullSupportPrior S_m π ∧
    expectedRefluxBurden S_m π ℓ = 1 ∧
    Tendsto (fun θ => riskSensitiveValue S_m π ℓ θ) atTop (nhds 10) ∧
    (∃ θ₀ : ℝ, 0 < θ₀ ∧ ∀ θ : ℝ, θ₀ ≤ θ →
      (5 : ℝ) < riskSensitiveValue S_m π ℓ θ ∧ riskSensitiveValue S_m π ℓ θ ≤ 10) := by
  intro S π ℓ S_m
  have hSound : MonitorSound (conePlantPremise 1) conePlantPortObs witnessPortMonitor :=
    witnessPortMonitor_sound 1
  have hNomGood : conePlantPremise 1 (concretePrecautionaryTrace false) :=
    conePlantRun_premise_of_zero (fun _ => 1) (drainMax := 1) (by omega : 0 < 2)
  have hSevBad : ¬ conePlantPremise 1 (concretePrecautionaryTrace true) := by
    intro hPrem
    have hPos6 : 0 < (concretePrecautionaryTrace true 6).downReserve := (hPrem 6).1
    have hZero6 : (concretePrecautionaryTrace true 6).downReserve = 0 := rfl
    omega
  have hAgreeAll : ∀ b ∈ S, ∀ t, t ≤ 5 →
      conePlantPortObs (concretePrecautionaryTrace b t) =
        conePlantPortObs (concretePrecautionaryTrace false t) := by
    intro b _ t ht
    cases b with
    | false => rfl
    | true =>
      match t with
      | 0 | 1 | 2 | 3 | 4 | 5 => rfl
      | t + 6 => omega
  have hπ : IsFullSupportPrior S π := by
    refine ⟨fun b _ => by cases b <;> dsimp [π] <;> norm_num, ?_⟩
    simp [S, π]
    norm_num
  have hExp : expectedRefluxBurden S π ℓ = 1 := by
    unfold expectedRefluxBurden
    simp [S, π, ℓ]
  have hMain := precautionary_minimax_widens_to_candidate_reflux
    (conePlantPremise 1) conePlantPortObs 5 S concretePrecautionaryTrace
    (uNom := false) hNomGood hAgreeAll π ℓ hπ (uSev := true) (Finset.mem_univ true) hSevBad
    (by rw [hExp]; dsimp [ℓ]; norm_num) (τ := 5)
    (by rw [hExp]; norm_num) (by dsimp [ℓ]; norm_num) witnessPortMonitor hSound
  obtain ⟨hNoGreen, hRetain, ⟨hTrueInSm, _⟩, hπ_m, hNe_m, _, _, hLimTop, _, ⟨θ₀, hθ₀Pos, hCross⟩⟩ := hMain
  have hSup_m : worstCaseRefluxBurden S_m hNe_m ℓ = 10 := by
    unfold worstCaseRefluxBurden
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun b _ => ?_
      cases b <;> dsimp [ℓ] <;> norm_num
    · exact Finset.le_sup' (f := ℓ) hTrueInSm
  rw [hSup_m] at hLimTop
  refine ⟨hSound, hNomGood, hSevBad, hAgreeAll,
    (hNoGreen true (Finset.mem_univ true) 5 (Nat.le_refl 5)).2.1,
    hRetain, hπ_m, ?_, hLimTop, ⟨θ₀, hθ₀Pos, fun θ hθ => ?_⟩⟩
  · unfold expectedRefluxBurden
    dsimp only [S_m]
    rw [hRetain]
    exact hExp
  · have hc := hCross θ hθ
    rw [hSup_m] at hc
    exact ⟨hc.2.1, hc.2.2⟩

/-- Exact invariance of `riskSensitiveValue` and minimax worst-case burden whenever two courses
carry identical reflux burden across all candidate scenarios `u ∈ S` (differing only on a
permanently uncoupled one-way dependent). -/
theorem precautionary_invariance_on_uncoupled_dependent {U : Type*} (S : Finset U)
    (π ℓ_keep ℓ_drop : U → ℝ) (hπ : IsFullSupportPrior S π)
    (hSameReflux : ∀ u ∈ S, ℓ_keep u = ℓ_drop u) :
    have hNe : S.Nonempty := nonempty_of_isFullSupportPrior hπ
    (∀ θ : ℝ, riskSensitiveValue S π ℓ_keep θ = riskSensitiveValue S π ℓ_drop θ) ∧
    worstCaseRefluxBurden S hNe ℓ_keep = worstCaseRefluxBurden S hNe ℓ_drop := by
  intro hNe
  refine ⟨fun θ => ?_, ?_⟩
  · unfold riskSensitiveValue partitionFn
    congr 2
    refine Finset.sum_congr rfl fun u hu => by rw [hSameReflux u hu]
  · unfold worstCaseRefluxBurden
    exact Finset.sup'_congr hNe rfl hSameReflux

/-- Dynamical precautionary minimax invariance predicate over `(S, π, ℓ_keep, ℓ_drop)`: `π` has full
support on `S`, both courses carry identical reflux burden on every candidate scenario `u ∈ S`,
their Donsker–Varadhan risk-sensitive values coincide for every `θ`, and both converge as `θ → +∞`
to the exact same worst-case reflux burden. -/
def PrecautionaryMinimaxInvariant {U : Type*}
    (d : Finset U × (U → ℝ) × (U → ℝ) × (U → ℝ)) : Prop :=
  ∃ hπ : IsFullSupportPrior d.1 d.2.1,
    let hNe : d.1.Nonempty := nonempty_of_isFullSupportPrior hπ
    (∀ u ∈ d.1, d.2.2.1 u = d.2.2.2 u) ∧
    (∀ θ : ℝ, riskSensitiveValue d.1 d.2.1 d.2.2.1 θ = riskSensitiveValue d.1 d.2.1 d.2.2.2 θ) ∧
    Tendsto (fun θ => riskSensitiveValue d.1 d.2.1 d.2.2.1 θ) atTop
      (nhds (worstCaseRefluxBurden d.1 hNe d.2.2.1)) ∧
    Tendsto (fun θ => riskSensitiveValue d.1 d.2.1 d.2.2.2 θ) atTop
      (nhds (worstCaseRefluxBurden d.1 hNe d.2.2.2)) ∧
    worstCaseRefluxBurden d.1 hNe d.2.2.1 = worstCaseRefluxBurden d.1 hNe d.2.2.2

/-- **Gap 5C Flagship Theorem 2 — Exact Firewall-2 Ceiling (`precautionary_prudence_stops_at_firewall2`):**
Even under maximum Firewall-1 precautionary hedging (`θ → +∞` over full-support unrefuted scenarios):
1. Any two courses `ℓ_keep, ℓ_drop` whose difference falls strictly on a permanently uncoupled
   one-way dependent (`∀ u ∈ S, ℓ_keep u = ℓ_drop u`) satisfy `PrecautionaryMinimaxInvariant`
   (identical `riskSensitiveValue` for every `θ`, identical `θ → +∞` minimax `worstCaseRefluxBurden`,
   and zero limiting gap `Tendsto (riskSensitiveValue ℓ_keep - riskSensitiveValue ℓ_drop) atTop (nhds 0)`).
2. The precautionary minimax law itself (`fun d _ => PrecautionaryMinimaxInvariant d`, witnessed
   by `(S, π, ℓ_keep, ℓ_drop)`) is `Becoming.EvaluativeIndependence.Independent` of EVERY evaluative
   parameter space `V` and:
   - NEVER entails ANY parameter-only normative target `Target : V → Prop` admitting a rival `v₀`
     (`Independent.cannot_entail`);
   - NEVER entails ANY instance-dependent normative target `TargetDep` admitting a rival `v₀` at
     `(S, π, ℓ_keep, ℓ_drop)` (`Independent.cannot_entail_dep`);
   - NEVER entails counting the permanently uncoupled one-way dependent `(.dweller, 0)` from
     `.clearer`'s standpoint in `Becoming.Clearing` (`Clearing.center_not_derived`). -/
theorem precautionary_prudence_stops_at_firewall2
    {U : Type*} (S : Finset U) (π ℓ_keep ℓ_drop : U → ℝ) (hπ : IsFullSupportPrior S π)
    (hSameReflux : ∀ u ∈ S, ℓ_keep u = ℓ_drop u) :
    have hNe : S.Nonempty := nonempty_of_isFullSupportPrior hπ
    PrecautionaryMinimaxInvariant (S, π, ℓ_keep, ℓ_drop) ∧
    (∀ θ : ℝ, riskSensitiveValue S π ℓ_keep θ = riskSensitiveValue S π ℓ_drop θ) ∧
    worstCaseRefluxBurden S hNe ℓ_keep = worstCaseRefluxBurden S hNe ℓ_drop ∧
    Tendsto (fun θ => riskSensitiveValue S π ℓ_keep θ - riskSensitiveValue S π ℓ_drop θ)
      atTop (nhds 0) ∧
    (∀ {V : Type*} {Target : V → Prop} {v₀ : V}, ¬ Target v₀ →
      Becoming.EvaluativeIndependence.Independent
        (fun d (_ : V) => PrecautionaryMinimaxInvariant (U := U) d) ∧
      ¬ (∀ d v, PrecautionaryMinimaxInvariant (U := U) d → Target v)) ∧
    (∀ {V : Type*}
        {TargetDep : (Finset U × (U → ℝ) × (U → ℝ) × (U → ℝ)) → V → Prop} {v₀ : V},
      ¬ TargetDep (S, π, ℓ_keep, ℓ_drop) v₀ →
      Becoming.EvaluativeIndependence.Independent
        (fun d (_ : V) => PrecautionaryMinimaxInvariant (U := U) d) ∧
      ¬ (∀ d v, PrecautionaryMinimaxInvariant (U := U) d → TargetDep d v)) ∧
    ¬ (∀ d (sig : Clearing.Formation → Clearing.Formation × Nat → Prop),
        PrecautionaryMinimaxInvariant (U := U) d → sig .clearer (.dweller, 0)) := by
  intro hNe
  have hInv := precautionary_invariance_on_uncoupled_dependent S π ℓ_keep ℓ_drop hπ hSameReflux
  have hPrec : PrecautionaryMinimaxInvariant (S, π, ℓ_keep, ℓ_drop) :=
    ⟨hπ, hSameReflux, hInv.1,
      tendsto_riskSensitiveValue_atTop S hNe π ℓ_keep hπ,
      tendsto_riskSensitiveValue_atTop S hNe π ℓ_drop hπ,
      hInv.2⟩
  have hDiffZero :
      Tendsto (fun θ => riskSensitiveValue S π ℓ_keep θ - riskSensitiveValue S π ℓ_drop θ)
        atTop (nhds 0) := by
    have hEq : (fun θ => riskSensitiveValue S π ℓ_keep θ - riskSensitiveValue S π ℓ_drop θ) =
        fun _ => (0 : ℝ) := by
      funext θ
      rw [hInv.1 θ, sub_self]
    rw [hEq]
    exact tendsto_const_nhds
  have hIndClear : Becoming.EvaluativeIndependence.Independent
      (fun d (_ : Clearing.Formation → Clearing.Formation × Nat → Prop) =>
        PrecautionaryMinimaxInvariant (U := U) d) :=
    Becoming.EvaluativeIndependence.independent_of_dynamics PrecautionaryMinimaxInvariant
  have hNotClear : ¬ (∀ d (sig : Clearing.Formation → Clearing.Formation × Nat → Prop),
      PrecautionaryMinimaxInvariant (U := U) d → sig .clearer (.dweller, 0)) :=
    hIndClear.cannot_entail (Target := fun sig => sig .clearer (.dweller, 0))
      (d := (S, π, ℓ_keep, ℓ_drop)) (v := Clearing.valuation.sig) hPrec
      Clearing.center_not_derived.2.2.2.2.1
  refine ⟨hPrec, hInv.1, hInv.2, hDiffZero, ?_, ?_, hNotClear⟩
  · intro V Target v₀ hFails
    have hInd : Becoming.EvaluativeIndependence.Independent
        (fun d (_ : V) => PrecautionaryMinimaxInvariant (U := U) d) :=
      Becoming.EvaluativeIndependence.independent_of_dynamics PrecautionaryMinimaxInvariant
    exact ⟨hInd, hInd.cannot_entail (d := (S, π, ℓ_keep, ℓ_drop)) (v := v₀) hPrec hFails⟩
  · intro V TargetDep v₀ hFails
    have hInd : Becoming.EvaluativeIndependence.Independent
        (fun d (_ : V) => PrecautionaryMinimaxInvariant (U := U) d) :=
      Becoming.EvaluativeIndependence.independent_of_dynamics PrecautionaryMinimaxInvariant
    exact ⟨hInd, hInd.cannot_entail_dep (d := (S, π, ℓ_keep, ℓ_drop)) (v := v₀) hPrec hFails⟩

end FrontierB.MarkovBasinStability
