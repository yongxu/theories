import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Becoming.EvaluativeIndependence

/-!
# Interconnected Becoming — Discrete-Time Real-Valued Phase Transitions (`InterconnectedBecomingPhaseTransitions`)

3 December 2026 (Row `EA3`). L2 discrete-time real-valued (`ℝ`) dynamical phase-transition companion
to `InterconnectedBecomingCore` (standard Mathlib Lean axioms `{propext, Classical.choice, Quot.sound}`,
`0` custom axioms, `0` `sorry`, `0` `QuantumOperatorLayer` imports):

1. **Coupled Extraction Overshoot: Initial Ego Gain → Delayed Mutual Collapse (§1):**
   - `coupledRealOrbit`: discrete-time two-agent coupled reserve recurrence `(r_A, r_B) ∈ ℝ × ℝ`
     where ego enjoys immediate extraction gain `+extract` while partner remains alive (`floor ≤ r_B`),
     but loses partner-fed renewal and bleeds `-upkeep` once `r_B < floor`.
   - `coupled_extraction_initial_gain_then_delayed_ego_collapse`: under `0 < upkeep`, `0 < extract`,
     and initially viable partner `floor ≤ r₀B`:
     (i) at step `t = 1`, ego strictly gains (`r_A(1) = r₀A + extract > r₀A`);
     (ii) at finite time `T_p`, partner breaches `r_B(T_p) < floor`;
     (iii) at finite time `T_e ≥ T_p`, ego breaches `r_A(T_e) < floor`.
   - `coupled_extraction_vs_cooperation_dichotomy`: starting from joint viability (`floor ≤ r₀A`,
     `floor ≤ r₀B`) and `0 < upkeep`, contrasts `extract = 0` (eternal joint viability for every
     `t : ℕ`) against any `0 < extract` (initial gain at `t = 1` followed by finite-time breach of
     both partner and ego below `floor`).

2. **Monoculture Extinction vs. Diverse Living Dance Drift Comparison (§2):**
   - `monocultureCycleOrbit` & `diverseDanceOrbit`: discrete-time real recurrences comparing a
     static single-niche cycle against an alternating two-mode recurrence.
   - `monoculture_cycle_closed_form_and_collapse`: exact 2-step cycle closed form
     `r(k) = r₀ + k * (g_hi + g_lo - 2 * upkeep)` and finite-time breach below `floor` whenever
     `g_hi + g_lo < 2 * upkeep`.
   - `diverse_dance_closed_form_and_headroom`: exact closed form `r(t) = r₀ + t * (g_hi - u_div)`,
     preserving `floor ≤ r(t)`, growing headroom past ANY finite `margin`, and toggling active mode
     `false ↔ true` at every step whenever `u_div < g_hi` and `floor ≤ r₀`.
   - `monoculture_vs_diverse_dance_phase_transition`: sufficient drift-inequality separation
     (`g_hi + g_lo < 2 * upkeep` vs. `u_div < g_hi`) on the same initial reserve `r₀ ≥ floor`.

3. **Horizon-Discount Payoff Threshold (`β_crit`: Algebraic Ranking of Present Values) (§3):**
   - `pvCoop` (`v_coop / (1 - β)`) vs. `pvExtract` (`(v_coop + bonus) + β * v_post / (1 - β)`),
     representing closed-form discounted sums over `β ∈ [0, 1)`.
   - `horizon_discount_phase_boundary_iff`: under `0 ≤ β ∧ β < 1`, `0 < bonus`, `v_post < v_coop`,
     proves `β_crit = bonus / (bonus + (v_coop - v_post)) ∈ (0, 1)` and the exact algebraic ranking:
     - `β_crit < β ↔ pvExtract < pvCoop`;
     - `β < β_crit ↔ pvCoop < pvExtract`;
     - `pvCoop = pvExtract` at `β = β_crit` (linking payoff ranking to agent choice requires an
       explicit present-value maximization rule outside the algebra).

4. **Real-Valued One-Way Downstream Drain Firewall (L2 Firewall 2) & Master Synthesis (§4):**
   - `continuous_downstream_firewall_not_entails`: proves that `ContinuousOwnDanceLaw` (own real
     reserve `≥ floor` + toggling `Bool` phase) is `ParamIndep` of downstream drain rate `d_down : ℝ`
     and strictly refutes entailment (`EvaluativeIndependence.Independent.not_entails`) to downstream
     viability.
   - `interconnected_becoming_phase_transitions_master_synthesis`: concrete real-valued master witness
     combining coupled extraction overshoot, zero-extraction cooperation, monoculture extinction vs.
     diverse dance, `β_crit = 1/2`, and downstream Firewall 2.
-/

namespace InterconnectedBecomingDynamics

open Becoming
open Becoming.Kernel.Modal

/-! ## §1. Coupled Extraction Overshoot (Initial Ego Gain → Delayed Self-Collapse) -/

/-- One step of the two-agent coupled real ecosystem:
- While partner stays alive (`floor ≤ s.2`), ego receives partner-fed renewal matching `upkeep` PLUS
  extractive take `extract` (net `+extract`), while partner drains by `-extract`.
- Once partner drops below `floor` (`s.2 < floor`), partner feeding ceases and ego bleeds `-upkeep`. -/
noncomputable def coupledRealStep (floor upkeep extract : ℝ) (s : ℝ × ℝ) : ℝ × ℝ :=
  if floor ≤ s.2 then
    (s.1 + extract, s.2 - extract)
  else
    (s.1 - upkeep, s.2 - extract)

/-- Discrete orbit of `coupledRealStep`. -/
noncomputable def coupledRealOrbit (floor upkeep extract r₀A r₀B : ℝ) : ℕ → ℝ × ℝ
  | 0 => (r₀A, r₀B)
  | t + 1 => coupledRealStep floor upkeep extract (coupledRealOrbit floor upkeep extract r₀A r₀B t)

/-- Partner reserve follows the exact linear trajectory `r₀B - t * extract`. -/
theorem coupledRealOrbit_partner_closed_form (floor upkeep extract r₀A r₀B : ℝ) :
    ∀ t : ℕ, (coupledRealOrbit floor upkeep extract r₀A r₀B t).2 = r₀B - (t : ℝ) * extract
  | 0 => by simp [coupledRealOrbit]
  | k + 1 => by
    have ih := coupledRealOrbit_partner_closed_form floor upkeep extract r₀A r₀B k
    simp only [coupledRealOrbit, coupledRealStep]
    split_ifs <;> simp only [ih, Nat.cast_add, Nat.cast_one] <;> ring

/-- Ego reserve is bounded above by `r₀A + t * extract` at every step `t` under `0 ≤ upkeep` and `0 ≤ extract`. -/
theorem coupledRealOrbit_ego_upper_bound (floor upkeep extract r₀A r₀B : ℝ)
    (hUp : 0 ≤ upkeep) (hExt : 0 ≤ extract) :
    ∀ t : ℕ, (coupledRealOrbit floor upkeep extract r₀A r₀B t).1 ≤ r₀A + (t : ℝ) * extract
  | 0 => by simp [coupledRealOrbit]
  | k + 1 => by
    have ih := coupledRealOrbit_ego_upper_bound floor upkeep extract r₀A r₀B hUp hExt k
    simp only [coupledRealOrbit, coupledRealStep]
    split_ifs <;> simp only [Nat.cast_add, Nat.cast_one] <;> linarith

/-- **Theorem 1.1 (`coupled_extraction_initial_gain_then_delayed_ego_collapse`):**
Under `0 < upkeep`, `0 < extract`, and initially viable partner `floor ≤ r₀B`:
1. At `t = 1`, ego strictly gains (`r_A(1) = r₀A + extract > r₀A`);
2. There exists finite `T_p : ℕ` where partner breaches `r_B(T_p) < floor`;
3. There exists finite `T_e : ℕ` (`T_p ≤ T_e`) where ego breaches `r_A(T_e) < floor`
   (for a collapse starting from joint viability `floor ≤ r₀A ∧ floor ≤ r₀B`, see
   `coupled_extraction_vs_cooperation_dichotomy`). -/
theorem coupled_extraction_initial_gain_then_delayed_ego_collapse
    (floor upkeep extract r₀A r₀B : ℝ)
    (hUp : 0 < upkeep) (hExt : 0 < extract) (hB : floor ≤ r₀B) :
    (coupledRealOrbit floor upkeep extract r₀A r₀B 1).1 = r₀A + extract ∧
    r₀A < (coupledRealOrbit floor upkeep extract r₀A r₀B 1).1 ∧
    ∃ T_p T_e : ℕ,
      T_p ≤ T_e ∧
      (coupledRealOrbit floor upkeep extract r₀A r₀B T_p).2 < floor ∧
      (coupledRealOrbit floor upkeep extract r₀A r₀B T_e).1 < floor := by
  have hStep1 : (coupledRealOrbit floor upkeep extract r₀A r₀B 1).1 = r₀A + extract := by
    simp [coupledRealOrbit, coupledRealStep, hB]
  obtain ⟨T_p, hTp⟩ := exists_nat_gt ((r₀B - floor) / extract)
  have hTpPartner : ∀ m : ℕ,
      (coupledRealOrbit floor upkeep extract r₀A r₀B (T_p + m)).2 < floor := by
    intro m
    rw [coupledRealOrbit_partner_closed_form]
    have h1 : r₀B - floor < (T_p : ℝ) * extract := (div_lt_iff₀ hExt).mp hTp
    have h2 : (T_p : ℝ) * extract ≤ ((T_p + m : ℕ) : ℝ) * extract := by
      have hm : (T_p : ℝ) ≤ ((T_p + m : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right T_p m
      nlinarith
    linarith
  have hPostDrain : ∀ m : ℕ,
      (coupledRealOrbit floor upkeep extract r₀A r₀B (T_p + m)).1 =
        (coupledRealOrbit floor upkeep extract r₀A r₀B T_p).1 - (m : ℝ) * upkeep := by
    intro m
    induction m with
    | zero => simp
    | succ j ih =>
      have hAssoc : T_p + (j + 1) = (T_p + j) + 1 := Nat.add_assoc T_p j 1
      rw [hAssoc]
      have hNotF : ¬ (floor ≤ (coupledRealOrbit floor upkeep extract r₀A r₀B (T_p + j)).2) :=
        not_le_of_gt (hTpPartner j)
      simp only [coupledRealOrbit, coupledRealStep, hNotF, ↓reduceIte, ih, Nat.cast_add, Nat.cast_one]
      ring
  let rTp := (coupledRealOrbit floor upkeep extract r₀A r₀B T_p).1
  obtain ⟨M, hM⟩ := exists_nat_gt ((rTp - floor) / upkeep)
  refine ⟨hStep1, by linarith, T_p, T_p + M, Nat.le_add_right T_p M, ?_, ?_⟩
  · simpa [Nat.add_zero] using hTpPartner 0
  · rw [hPostDrain M]
    have hM1 : rTp - floor < (M : ℝ) * upkeep := (div_lt_iff₀ hUp).mp hM
    linarith

/-- **Theorem 1.2 (`coupled_extraction_vs_cooperation_dichotomy`):**
Exact dichotomy on the coupled real ecosystem under `0 < upkeep`, `floor ≤ r₀A`, `floor ≤ r₀B`:
- **Cooperation (`extract = 0`)**: preserves `r_A(t) = r₀A ≥ floor` and `r_B(t) = r₀B ≥ floor` for all `t : ℕ`;
- **Any positive extraction (`0 < extract`)**: yields immediate gain at `t = 1` yet inevitably
  breaches BOTH partner and ego below `floor` in finite time! -/
theorem coupled_extraction_vs_cooperation_dichotomy
    (floor upkeep r₀A r₀B : ℝ) (hUp : 0 < upkeep) (hA : floor ≤ r₀A) (hB : floor ≤ r₀B) :
    (∀ t : ℕ,
      floor ≤ (coupledRealOrbit floor upkeep 0 r₀A r₀B t).1 ∧
      floor ≤ (coupledRealOrbit floor upkeep 0 r₀A r₀B t).2) ∧
    (∀ extract : ℝ, 0 < extract →
      r₀A < (coupledRealOrbit floor upkeep extract r₀A r₀B 1).1 ∧
      ∃ T_p T_e : ℕ,
        T_p ≤ T_e ∧
        (coupledRealOrbit floor upkeep extract r₀A r₀B T_p).2 < floor ∧
        (coupledRealOrbit floor upkeep extract r₀A r₀B T_e).1 < floor) := by
  have hCoopOrb : ∀ t : ℕ, coupledRealOrbit floor upkeep 0 r₀A r₀B t = (r₀A, r₀B) := by
    intro t
    induction t with
    | zero => rfl
    | succ k ih =>
      simp [coupledRealOrbit, coupledRealStep, ih, hB]
  refine ⟨fun t => by rw [hCoopOrb t]; exact ⟨hA, hB⟩, fun extract hExt => ?_⟩
  have h := coupled_extraction_initial_gain_then_delayed_ego_collapse floor upkeep extract r₀A r₀B hUp hExt hB
  exact ⟨h.2.1, h.2.2⟩

/-! ## §2. Monoculture Extinction vs. Diverse Living Dance Phase Transition -/

/-- One 2-step environmental cycle (regime 0 followed by regime 1) for a static monoculture
locked into niche A: gains `g_hi - upkeep` on regime 0 and `g_lo - upkeep` on regime 1. -/
def monocultureCycleStep (g_hi g_lo upkeep r : ℝ) : ℝ :=
  r + (g_hi - upkeep) + (g_lo - upkeep)

/-- Cycle orbit of a static monoculture across alternating environmental regimes. -/
def monocultureCycleOrbit (g_hi g_lo upkeep r₀ : ℝ) : ℕ → ℝ
  | 0 => r₀
  | k + 1 => monocultureCycleStep g_hi g_lo upkeep (monocultureCycleOrbit g_hi g_lo upkeep r₀ k)

/-- Responsive diverse dance state `(reserve, activeMode)` where `activeMode` alternates across
the two complementary niches (`false ↔ true`) every step, achieving net step margin `g_hi - u_div`. -/
def diverseDanceStep (g_hi u_div : ℝ) (s : ℝ × Bool) : ℝ × Bool :=
  (s.1 + (g_hi - u_div), !s.2)

/-- Orbit of the responsive diverse dance. -/
def diverseDanceOrbit (g_hi u_div r₀ : ℝ) : ℕ → ℝ × Bool
  | 0 => (r₀, false)
  | t + 1 => diverseDanceStep g_hi u_div (diverseDanceOrbit g_hi u_div r₀ t)

/-- **Theorem 2.1 (`monoculture_cycle_closed_form_and_collapse`):**
Under alternating environmental regimes:
1. Closed-form 2-step cycle reserve: `r(k) = r₀ + k * (g_hi + g_lo - 2 * upkeep)`;
2. Whenever `g_hi + g_lo < 2 * upkeep` (shocks outrun single-niche recovery), monoculture breaches
   strictly below `floor` in explicit finite cycles `∃ K, r(K) < floor`! -/
theorem monoculture_cycle_closed_form_and_collapse
    (g_hi g_lo upkeep r₀ floor : ℝ) (hNeg : g_hi + g_lo < 2 * upkeep) :
    (∀ k : ℕ, monocultureCycleOrbit g_hi g_lo upkeep r₀ k =
      r₀ + (k : ℝ) * (g_hi + g_lo - 2 * upkeep)) ∧
    (∃ K : ℕ, monocultureCycleOrbit g_hi g_lo upkeep r₀ K < floor) := by
  have hClosed : ∀ k : ℕ, monocultureCycleOrbit g_hi g_lo upkeep r₀ k =
      r₀ + (k : ℝ) * (g_hi + g_lo - 2 * upkeep) := by
    intro k
    induction k with
    | zero => simp [monocultureCycleOrbit]
    | succ j ih =>
      simp only [monocultureCycleOrbit, monocultureCycleStep, ih, Nat.cast_add, Nat.cast_one]
      ring
  have hDefPos : 0 < 2 * upkeep - (g_hi + g_lo) := by linarith
  obtain ⟨K, hK⟩ := exists_nat_gt ((r₀ - floor) / (2 * upkeep - (g_hi + g_lo)))
  refine ⟨hClosed, K, ?_⟩
  rw [hClosed K]
  have h1 : r₀ - floor < (K : ℝ) * (2 * upkeep - (g_hi + g_lo)) := (div_lt_iff₀ hDefPos).mp hK
  linarith

/-- **Theorem 2.2 (`diverse_dance_closed_form_and_headroom`):**
For the responsive diverse dance under `u_div < g_hi` and `floor ≤ r₀`:
1. Closed-form reserve: `(diverseDanceOrbit t).1 = r₀ + t * (g_hi - u_div)`;
2. Dynamic stability: `floor ≤ (diverseDanceOrbit t).1` for ALL `t : ℕ`;
3. Non-stagnation: `(diverseDanceOrbit (t + 1)).2 ≠ (diverseDanceOrbit t).2` at EVERY step `t`;
4. Unbounded headroom: for EVERY `margin : ℝ`, there exists `T : ℕ` such that for all `t ≥ T`,
   `floor + margin ≤ (diverseDanceOrbit t).1`! -/
theorem diverse_dance_closed_form_and_headroom
    (g_hi u_div r₀ floor : ℝ) (hPos : u_div < g_hi) (hR : floor ≤ r₀) :
    (∀ t : ℕ, (diverseDanceOrbit g_hi u_div r₀ t).1 = r₀ + (t : ℝ) * (g_hi - u_div)) ∧
    (∀ t : ℕ, floor ≤ (diverseDanceOrbit g_hi u_div r₀ t).1) ∧
    (∀ t : ℕ, (diverseDanceOrbit g_hi u_div r₀ (t + 1)).2 ≠ (diverseDanceOrbit g_hi u_div r₀ t).2) ∧
    (∀ margin : ℝ, ∃ T : ℕ, ∀ t : ℕ, T ≤ t → floor + margin ≤ (diverseDanceOrbit g_hi u_div r₀ t).1) := by
  have hClosed : ∀ t : ℕ, (diverseDanceOrbit g_hi u_div r₀ t).1 = r₀ + (t : ℝ) * (g_hi - u_div) := by
    intro t
    induction t with
    | zero => simp [diverseDanceOrbit]
    | succ k ih =>
      simp only [diverseDanceOrbit, diverseDanceStep, ih, Nat.cast_add, Nat.cast_one]
      ring
  have hMarginPos : 0 < g_hi - u_div := by linarith
  refine ⟨hClosed, ?_, ?_, ?_⟩
  · intro t
    rw [hClosed t]
    have ht : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
    nlinarith
  · intro t
    show (!(diverseDanceOrbit g_hi u_div r₀ t).2) ≠ (diverseDanceOrbit g_hi u_div r₀ t).2
    cases (diverseDanceOrbit g_hi u_div r₀ t).2 <;> decide
  · intro margin
    obtain ⟨T, hT⟩ := exists_nat_gt ((floor + margin - r₀) / (g_hi - u_div))
    refine ⟨T, fun t hTt => ?_⟩
    rw [hClosed t]
    have h1 : floor + margin - r₀ < (T : ℝ) * (g_hi - u_div) := (div_lt_iff₀ hMarginPos).mp hT
    have h2 : (T : ℝ) ≤ (t : ℝ) := by exact_mod_cast hTt
    nlinarith

/-- **Theorem 2.3 (`monoculture_vs_diverse_dance_phase_transition`):**
Sufficient drift comparison separating monoculture collapse (`g_hi + g_lo < 2 * upkeep`)
from responsive diverse dance persistence (`u_div < g_hi`) on the same initial reserve `r₀ ≥ floor`. -/
theorem monoculture_vs_diverse_dance_phase_transition
    (g_hi g_lo upkeep u_div r₀ floor : ℝ)
    (hMonoNeg : g_hi + g_lo < 2 * upkeep) (hDivPos : u_div < g_hi) (hR : floor ≤ r₀) :
    (∃ K : ℕ, monocultureCycleOrbit g_hi g_lo upkeep r₀ K < floor) ∧
    (∀ t : ℕ, floor ≤ (diverseDanceOrbit g_hi u_div r₀ t).1) ∧
    (∀ t : ℕ, (diverseDanceOrbit g_hi u_div r₀ (t + 1)).2 ≠ (diverseDanceOrbit g_hi u_div r₀ t).2) := by
  have hM := monoculture_cycle_closed_form_and_collapse g_hi g_lo upkeep r₀ floor hMonoNeg
  have hD := diverse_dance_closed_form_and_headroom g_hi u_div r₀ floor hDivPos hR
  exact ⟨hM.2, hD.2.1, hD.2.2.1⟩

/-! ## §3. Horizon-Discount Phase Boundary (`β_crit`: Myopic Extraction vs. Patient Interconnected Dance) -/

/-- Present discounted value of sustainable coupled dance yielding steady flow `v_coop` forever:
`∑_{t=0}^∞ β^t v_coop = v_coop / (1 - β)`. -/
noncomputable def pvCoop (v_coop β : ℝ) : ℝ :=
  v_coop / (1 - β)

/-- Present discounted value of one-shot extraction yielding `v_coop + bonus` at `t = 0` followed by
degraded post-collapse flow `v_post < v_coop` for all `t ≥ 1`:
`(v_coop + bonus) + β * v_post / (1 - β)`. -/
noncomputable def pvExtract (v_coop v_post bonus β : ℝ) : ℝ :=
  (v_coop + bonus) + β * v_post / (1 - β)

/-- Exact critical discount threshold `β_crit = bonus / (bonus + (v_coop - v_post))`. -/
noncomputable def betaCrit (v_coop v_post bonus : ℝ) : ℝ :=
  bonus / (bonus + (v_coop - v_post))

/-- **Theorem 3.1 (`horizon_discount_phase_boundary_iff`):**
Exact algebraic ranking of the two discounted present-value functions `pvCoop` and `pvExtract`
under `0 ≤ β ∧ β < 1`, `0 < bonus`, `v_post < v_coop`:
1. `0 < β_crit ∧ β_crit < 1`;
2. `β_crit < β ↔ pvExtract < pvCoop`;
3. `β < β_crit ↔ pvCoop < pvExtract`;
4. Exact indifference at `β = β_crit`: `pvCoop = pvExtract`.
(Interpreting `pvCoop` / `pvExtract` as discounted ecological payoffs and assuming an agent selects
the higher present value are explicit modeling and decision-rule premises.) -/
theorem horizon_discount_phase_boundary_iff
    (v_coop v_post bonus β : ℝ)
    (hB : 0 ≤ β ∧ β < 1) (hBonus : 0 < bonus) (hDrop : v_post < v_coop) :
    (0 < betaCrit v_coop v_post bonus ∧ betaCrit v_coop v_post bonus < 1) ∧
    (betaCrit v_coop v_post bonus < β ↔ pvExtract v_coop v_post bonus β < pvCoop v_coop β) ∧
    (β < betaCrit v_coop v_post bonus ↔ pvCoop v_coop β < pvExtract v_coop v_post bonus β) ∧
    (pvCoop v_coop (betaCrit v_coop v_post bonus) =
      pvExtract v_coop v_post bonus (betaCrit v_coop v_post bonus)) := by
  have hDenPos : 0 < bonus + (v_coop - v_post) := by linarith
  have h1mB : 0 < 1 - β := by linarith [hB.2]
  have hCrit0 : 0 < betaCrit v_coop v_post bonus := div_pos hBonus hDenPos
  have hCrit1 : betaCrit v_coop v_post bonus < 1 := by
    unfold betaCrit
    rw [div_lt_one hDenPos]
    linarith
  have hDiff : pvCoop v_coop β - pvExtract v_coop v_post bonus β =
      (β * (bonus + (v_coop - v_post)) - bonus) / (1 - β) := by
    unfold pvCoop pvExtract
    have hNe : 1 - β ≠ 0 := ne_of_gt h1mB
    rw [eq_div_iff hNe, sub_mul, add_mul, div_mul_cancel₀ _ hNe, div_mul_cancel₀ _ hNe]
    ring
  refine ⟨⟨hCrit0, hCrit1⟩, ?_, ?_, ?_⟩
  · constructor
    · intro hGt
      have hMul : bonus < β * (bonus + (v_coop - v_post)) := (div_lt_iff₀ hDenPos).mp hGt
      have hPos : 0 < pvCoop v_coop β - pvExtract v_coop v_post bonus β := by
        rw [hDiff]
        exact div_pos (by linarith) h1mB
      linarith
    · intro hLt
      have hPos : 0 < (β * (bonus + (v_coop - v_post)) - bonus) / (1 - β) := by
        rw [← hDiff]; linarith
      have hNum : 0 < β * (bonus + (v_coop - v_post)) - bonus := by
        by_contra hNotGt
        have hLe : β * (bonus + (v_coop - v_post)) - bonus ≤ 0 := le_of_not_gt hNotGt
        have hDivLe : (β * (bonus + (v_coop - v_post)) - bonus) / (1 - β) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg hLe (le_of_lt h1mB)
        linarith
      unfold betaCrit
      exact (div_lt_iff₀ hDenPos).mpr (by linarith)
  · constructor
    · intro hLt
      have hMul : β * (bonus + (v_coop - v_post)) < bonus := (lt_div_iff₀ hDenPos).mp hLt
      have hNeg : pvCoop v_coop β - pvExtract v_coop v_post bonus β < 0 := by
        rw [hDiff]
        exact div_neg_of_neg_of_pos (by linarith) h1mB
      linarith
    · intro hGt
      have hNeg : (β * (bonus + (v_coop - v_post)) - bonus) / (1 - β) < 0 := by
        rw [← hDiff]; linarith
      have hNum : β * (bonus + (v_coop - v_post)) - bonus < 0 := by
        by_contra hNotLt
        have hGe : 0 ≤ β * (bonus + (v_coop - v_post)) - bonus := le_of_not_gt hNotLt
        have hDivGe : 0 ≤ (β * (bonus + (v_coop - v_post)) - bonus) / (1 - β) :=
          div_nonneg hGe (le_of_lt h1mB)
        linarith
      unfold betaCrit
      exact (lt_div_iff₀ hDenPos).mpr (by linarith)
  · have h1mC : 1 - betaCrit v_coop v_post bonus ≠ 0 := ne_of_gt (by linarith)
    have hDenNe : bonus + (v_coop - v_post) ≠ 0 := ne_of_gt hDenPos
    have hCritMul : betaCrit v_coop v_post bonus * (bonus + (v_coop - v_post)) = bonus :=
      div_mul_cancel₀ bonus hDenNe
    have hDiffC : pvCoop v_coop (betaCrit v_coop v_post bonus) -
        pvExtract v_coop v_post bonus (betaCrit v_coop v_post bonus) =
        (betaCrit v_coop v_post bonus * (bonus + (v_coop - v_post)) - bonus) /
          (1 - betaCrit v_coop v_post bonus) := by
      unfold pvCoop pvExtract
      rw [eq_div_iff h1mC, sub_mul, add_mul, div_mul_cancel₀ _ h1mC, div_mul_cancel₀ _ h1mC]
      ring
    rw [hCritMul, sub_self, zero_div] at hDiffC
    linarith

/-! ## §4. Continuous One-Way Downstream Drain Firewall (L2 Firewall 2) & Master Synthesis -/

/-- Continuous 3-component state `(ownReserve, activeMode, downstreamReserve)` with ZERO return
coupling from downstream to ego's living dance. -/
def contDownstreamStep (g_hi u_div d_down : ℝ) (s : (ℝ × Bool) × ℝ) : (ℝ × Bool) × ℝ :=
  (diverseDanceStep g_hi u_div s.1, s.2 - d_down)

def contDownstreamOrbit (g_hi u_div d_down r₀ rDown₀ : ℝ) : ℕ → (ℝ × Bool) × ℝ
  | 0 => ((r₀, false), rDown₀)
  | t + 1 => contDownstreamStep g_hi u_div d_down (contDownstreamOrbit g_hi u_div d_down r₀ rDown₀ t)

/-- Descriptive law: continuous own `LivingDance` (viable + oscillating phase for all `t`). -/
def ContinuousOwnDanceLaw (g_hi u_div r₀ rDown₀ floor : ℝ) (_ : Unit) (d_down : ℝ) : Prop :=
  (∀ t : ℕ, floor ≤ (contDownstreamOrbit g_hi u_div d_down r₀ rDown₀ t).1.1) ∧
  (∀ t : ℕ, (contDownstreamOrbit g_hi u_div d_down r₀ rDown₀ (t + 1)).1.2 ≠
    (contDownstreamOrbit g_hi u_div d_down r₀ rDown₀ t).1.2)

/-- Normative downstream preservation target in `ℝ`. -/
def ContinuousDownstreamSafe (g_hi u_div r₀ rDown₀ floor : ℝ) (d_down : ℝ) : Prop :=
  ∀ t : ℕ, floor ≤ (contDownstreamOrbit g_hi u_div d_down r₀ rDown₀ t).2

/-- **Theorem 4.1 (`continuous_downstream_firewall_not_entails`):**
L2 Firewall 2 (`ParamIndep` + `EvaluativeIndependence.Independent.not_entails`):
Under `u_div < g_hi`, `floor ≤ r₀`, `floor ≤ rDown₀`, `ContinuousOwnDanceLaw` holds for EVERY
downstream drain parameter `d_down : ℝ` and is `ParamIndep`, while `ContinuousDownstreamSafe` holds
at `d_down = 0`, fails at `d_down = 1` (breaching `r_down < floor`), and is NEVER entailed by
`ContinuousOwnDanceLaw`. -/
theorem continuous_downstream_firewall_not_entails
    (g_hi u_div r₀ rDown₀ floor : ℝ) (hPos : u_div < g_hi) (hR : floor ≤ r₀) (hDown : floor ≤ rDown₀) :
    (∀ d_down : ℝ, ContinuousOwnDanceLaw g_hi u_div r₀ rDown₀ floor () d_down) ∧
    ContinuousDownstreamSafe g_hi u_div r₀ rDown₀ floor 0 ∧
    ¬ ContinuousDownstreamSafe g_hi u_div r₀ rDown₀ floor 1 ∧
    ParamIndep (ContinuousOwnDanceLaw g_hi u_div r₀ rDown₀ floor) ∧
    ¬ (∀ u d_down, ContinuousOwnDanceLaw g_hi u_div r₀ rDown₀ floor u d_down →
        ContinuousDownstreamSafe g_hi u_div r₀ rDown₀ floor d_down) := by
  have hFst : ∀ d_down t, (contDownstreamOrbit g_hi u_div d_down r₀ rDown₀ t).1 =
      diverseDanceOrbit g_hi u_div r₀ t := by
    intro d_down t
    induction t with
    | zero => rfl
    | succ k ih =>
      simp only [contDownstreamOrbit, contDownstreamStep, diverseDanceOrbit, ih]
  have hSnd : ∀ d_down t, (contDownstreamOrbit g_hi u_div d_down r₀ rDown₀ t).2 =
      rDown₀ - (t : ℝ) * d_down := by
    intro d_down t
    induction t with
    | zero => simp [contDownstreamOrbit]
    | succ k ih =>
      simp only [contDownstreamOrbit, contDownstreamStep, ih, Nat.cast_add, Nat.cast_one]
      ring
  have hDance := diverse_dance_closed_form_and_headroom g_hi u_div r₀ floor hPos hR
  have hLawAll : ∀ d_down : ℝ, ContinuousOwnDanceLaw g_hi u_div r₀ rDown₀ floor () d_down := by
    intro d_down
    refine ⟨fun t => ?_, fun t => ?_⟩
    · rw [hFst d_down t]; exact hDance.2.1 t
    · rw [hFst d_down (t + 1), hFst d_down t]; exact hDance.2.2.1 t
  have hSafe0 : ContinuousDownstreamSafe g_hi u_div r₀ rDown₀ floor 0 := by
    intro t
    rw [hSnd 0 t]
    linarith
  have hNotSafe1 : ¬ ContinuousDownstreamSafe g_hi u_div r₀ rDown₀ floor 1 := by
    intro hSafe
    obtain ⟨K, hK⟩ := exists_nat_gt (rDown₀ - floor)
    have hGe := hSafe K
    rw [hSnd 1 K] at hGe
    linarith
  have hInd : ParamIndep (ContinuousOwnDanceLaw g_hi u_div r₀ rDown₀ floor) :=
    fun _ _ d' _ => hLawAll d'
  refine ⟨hLawAll, hSafe0, hNotSafe1, hInd, ?_⟩
  intro hEnt
  exact EvaluativeIndependence.Independent.not_entails hInd hEnt hNotSafe1 (hLawAll 0)

/-- **Theorem 4.2 (`interconnected_becoming_phase_transitions_master_synthesis`):**
Concrete discrete-time real-valued (`ℝ`) master synthesis uniting all four L2 regimes:
1. Coupled extraction overshoot (`floor=2, upkeep=1, extract=1, r₀A=3, r₀B=3`): initial profit `4 > 3`,
   then finite-time breach of both partner and ego below `2`; zero-extraction cooperation (`extract = 0`)
   preserves joint viability forever;
2. Monoculture collapse (`g_hi=3, g_lo=0, upkeep=2`, cycle drift `-1 < 0`) vs. responsive diverse
   dance (`g_hi=3, u_div=2`, step margin `+1 > 0` with oscillating mode);
3. Exact horizon-discount algebraic threshold `β_crit = 1/2` (`v_coop=2, v_post=1, bonus=1`):
   at `β = 1/4 < 1/2`, `pvCoop < pvExtract`; at `β = 3/4 > 1/2`, `pvExtract < pvCoop`; exact
   equality `pvCoop = pvExtract` at `β = 1/2`;
4. Discrete-time real-valued one-way downstream Firewall 2 (`not_entails`). -/
theorem interconnected_becoming_phase_transitions_master_synthesis :
    ((∀ t : ℕ, 2 ≤ (coupledRealOrbit 2 1 0 3 3 t).1 ∧ 2 ≤ (coupledRealOrbit 2 1 0 3 3 t).2) ∧
     (coupledRealOrbit 2 1 1 3 3 1).1 = 4 ∧
     ∃ T_p T_e : ℕ, T_p ≤ T_e ∧
       (coupledRealOrbit 2 1 1 3 3 T_p).2 < 2 ∧
       (coupledRealOrbit 2 1 1 3 3 T_e).1 < 2) ∧
    (∃ K : ℕ, monocultureCycleOrbit 3 0 2 3 K < 2) ∧
    (∀ t : ℕ, 2 ≤ (diverseDanceOrbit 3 2 3 t).1 ∧
      (diverseDanceOrbit 3 2 3 (t + 1)).2 ≠ (diverseDanceOrbit 3 2 3 t).2) ∧
    (betaCrit 2 1 1 = 1 / 2 ∧
     pvCoop 2 (1 / 4) < pvExtract 2 1 1 (1 / 4) ∧
     pvExtract 2 1 1 (3 / 4) < pvCoop 2 (3 / 4) ∧
     pvCoop 2 (1 / 2) = pvExtract 2 1 1 (1 / 2)) ∧
    ¬ (∀ u d_down, ContinuousOwnDanceLaw 3 2 3 3 2 u d_down →
        ContinuousDownstreamSafe 3 2 3 3 2 d_down) := by
  have hDich := coupled_extraction_vs_cooperation_dichotomy 2 1 3 3
    (by norm_num) (by norm_num) (by norm_num)
  have hCoup := coupled_extraction_initial_gain_then_delayed_ego_collapse 2 1 1 3 3
    (by norm_num) (by norm_num) (by norm_num)
  have hPhase := monoculture_vs_diverse_dance_phase_transition 3 0 2 2 3 2
    (by norm_num) (by norm_num) (by norm_num)
  have hCritVal : betaCrit 2 1 1 = 1 / 2 := by unfold betaCrit; norm_num
  have hMyop := (horizon_discount_phase_boundary_iff 2 1 1 (1 / 4)
    (by constructor <;> norm_num) (by norm_num) (by norm_num)).2.2.1.mp (by rw [hCritVal]; norm_num)
  have hPat := (horizon_discount_phase_boundary_iff 2 1 1 (3 / 4)
    (by constructor <;> norm_num) (by norm_num) (by norm_num)).2.1.mp (by rw [hCritVal]; norm_num)
  have hEq := (horizon_discount_phase_boundary_iff 2 1 1 (1 / 2)
    (by constructor <;> norm_num) (by norm_num) (by norm_num)).2.2.2
  rw [hCritVal] at hEq
  have hFw := (continuous_downstream_firewall_not_entails 3 2 3 3 2
    (by norm_num) (by norm_num) (by norm_num)).2.2.2.2
  refine ⟨⟨hDich.1, by linarith [hCoup.1], hCoup.2.2⟩,
    hPhase.1,
    fun t => ⟨hPhase.2.1 t, hPhase.2.2 t⟩,
    ⟨hCritVal, hMyop, hPat, hEq⟩,
    hFw⟩

end InterconnectedBecomingDynamics
