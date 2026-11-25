import Becoming.HeldForReading
import Becoming.EndogenousDetectionRace
import Becoming.OplaxHistory
import Becoming.PolyComposition
import Becoming.CoreHelpers
import Becoming.Undecided
import Becoming.Viability

/-!
# Option-Value Coarsening Loss, Complementary Newcomer Screening, & Constructive Handoff Bounds

AI-written (Hard Unknowns Wave 2, 25 November 2026) following pre-Lean adversarial referee
critiques (`CONE-HANDOFF-PAPER-ATTACK.md` / `CONE-HANDOFF-CRITIQUE-LOG.md`). Pure `Init` +
Becoming core closure: zero axioms (0 `propext`, 0 `Classical.choice`, 0 `Quot.sound`, 0 `funext`),
zero `sorry`, zero `private`/`lemma`/`class`/unnamed `instance`, zero `MARKET_WORDS`.

## What this module formalizes (`DIRECTION.md` §8.2–§8.3 & `ZETA-AND-THE-FULL-MAP.zh.md`)
1. **Part 1 — Exact `Nat`-Scaled Threshold-Decision Value, `HeldForReading` Bridge, & Aligned-Grid Brier Gap:**
   - Cell-clipped optimal threshold-decision value `optVal` under strict equality reflectors
     (`eqO a b = true ↔ a = b`, avoiding unaligned setoid double-counting) joined directly onto
     `Becoming.HeldForReading` (`total_by_cells`, `leastThrough`, `least_through`, `least_zero_iff`,
     `finer_least_le`).
   - Exact per-cell coarsening loss `CoreHelpers.natMin (A z) (C z)` (`coarse_cell_loss_eq_natMin`),
     global monotonicity `coarse_graining_optionValue_le` for all `(k, D)`, fixed-threshold
     zero-loss characterization, and all-threshold Blackwell ratio invariance
     `optionValue_eq_all_thresholds_iff_const_ratio` (constructive separating threshold
     `k = P₁ + P₂, D = T₁ + T₂`, zero-mass safe).
   - 4-row `ZETA` §8.3 witness (`0.6` and `0.9` merged to `0.75`: zero loss at `1/2` with uniform act
     optimal, strict `6/80 = 3/40` loss at `3/4`) and exact aligned-grid Brier variance gap identity
     `2 * ∑_{k<D} L_k = ∑_o T_o * sqAbsDiff n_o n_{g(o)}` instantiated at `D = 20` (`2 * 90 = 180`).
2. **Part 2 — Greedy Single-Entrant Screening Exclusion, Redundant-Copy Control, & Operational Race:**
   - Conditional-ratio zero-gain corollary of Part 1 (`greedy_marginal_screen_zero_gain_of_cond_ratio`)
     for `GreedyMarginalAccepts` against retained baseline `obs₀`.
   - Uniform 4-row XOR split-evidence table (`Q := EndogenousDetectionRace.exchange`): both
     singletons earn `0` gain at every `(k, D)` (rejected by greedy marginal screening), joint pair
     `(A, B)` earns exact gain `2 * natMin k (D - k) > 0` iff `0 < k < D` (aligned `D = 2` rate `1/8`),
     and redundant copy `(A, A)` (keeping the SAME `Q = exchange`) earns `0` gain everywhere.
   - Explicit two-phase deadline `Viability.Kernel` process proving uniform failure (`¬ Kernel`)
     under greedy marginal screening vs. uniform survival (`Kernel`) under pair admission across all
     4 XOR worlds, joined explicitly to `EndogenousDetectionRace.split_marginal_impossibility` and
     `split_exchange_turns`.
3. **Part 3 — Sharp `B / M` Handoff Bound, Encoder `FiberViabilitySplit`, Tightness, & `B = 30` Protocols:**
   - Arbitrary nonmonotone decoder constructive spaced-collision disjunction
     `handoff_safety_or_loss_constructive` via `Becoming.Prelude.revisits_within` + `CoreHelpers.div_mod_decomp`,
     implying `SafeHandoff → ∃ r ≤ B, B / M ≤ handoffLoss enc allow r` and `((B + 1 + M - 1) / M - 1) = B / M`.
   - Encoder `OplaxHistory.FiberViabilitySplit` for `0 < M ≤ B`, invoking
     `OplaxHistory.fiberSplit_refutes_macro_viability_soundness` independently of decoder behavior.
   - Tight construction (`encOpt r := r / (B / M + 1)`, `allowOpt m q := natLeBool q (m * (B / M + 1))`)
     attaining `handoffLoss = B / M`.
   - Separated `B = 30` protocols: scalar pre-proposal (`4` bits `M = 16` loses `1` tight; `5` bits
     `M = 32` loses `0`) vs. three-way split (`static_quota_triples_le_1331` and
     `independent_menus_triples_le_1331` proved via exact cubic AM-GM smoothing in pure `Nat`;
     `safe_triples_count_30_eq_5456` with constructive membership-count verification; holder-in-the-loop
     post-proposal 1-bit reply protocol retaining all safe triples).

## Scope Boundary (`AGENTS.md` Rule 2)
Proves exact discrete threshold, screening, and handoff theorems over finite weighted tables and
natural-number limits. Empirical verification that a real system's hazard probabilities match a
table or satisfy `SafeHandoff` bounds stays outside Lean.
-/

namespace Becoming

namespace HandoffOptionEntry

open Generative Assurance

/-! ## Part 0: Pure-Prelude Arithmetic, Decidable Equality Reflectors, & Cell Regrouping -/

/-- Pure `Bool` equality on `Bool`. -/
def boolEq : Bool → Bool → Bool
  | true, true => true
  | false, false => true
  | true, false => false
  | false, true => false

theorem boolEq_true_iff : ∀ a b : Bool, boolEq a b = true ↔ a = b
  | true, true => ⟨fun _ => rfl, fun _ => rfl⟩
  | false, false => ⟨fun _ => rfl, fun _ => rfl⟩
  | true, false => ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩
  | false, true => ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩

/-- Pure `Unit` equality returning `true`. -/
def unitEq (_ _ : Unit) : Bool := true

theorem unitEq_true_iff (a b : Unit) : unitEq a b = true ↔ a = b :=
  ⟨fun _ => by cases a; cases b; rfl, fun _ => rfl⟩

/-- Pure `Bool × Bool` equality. -/
def boolPairEq (p q : Bool × Bool) : Bool :=
  boolEq p.1 q.1 && boolEq p.2 q.2

theorem boolPairEq_true_iff (p q : Bool × Bool) : boolPairEq p q = true ↔ p = q := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := ListTests.and_true_iff.mp h
    cases p; cases q
    have e1 := (boolEq_true_iff _ _).mp h1
    have e2 := (boolEq_true_iff _ _).mp h2
    subst e1; subst e2; rfl
  · intro h
    subst h
    exact ListTests.and_true_iff.mpr ⟨(boolEq_true_iff p.1 p.1).mpr rfl, (boolEq_true_iff p.2 p.2).mpr rfl⟩

/-- Pure `Nat` `≤` test into `Bool`. -/
def natLeBool : Nat → Nat → Bool
  | 0, _ => true
  | _ + 1, 0 => false
  | a + 1, b + 1 => natLeBool a b

theorem natLeBool_true_iff : ∀ a b : Nat, natLeBool a b = true ↔ a ≤ b
  | 0, _ => ⟨fun _ => Nat.zero_le _, fun _ => rfl⟩
  | _ + 1, 0 => ⟨fun h => Bool.noConfusion h, fun h => absurd h (Nat.not_succ_le_zero _)⟩
  | a + 1, b + 1 =>
    let ih := natLeBool_true_iff a b
    ⟨fun h => Nat.succ_le_succ (ih.mp h), fun h => ih.mpr (Nat.le_of_succ_le_succ h)⟩

theorem natLeBool_false_iff (a b : Nat) : natLeBool a b = false ↔ b < a :=
  ListTests.false_iff_not.trans
    ⟨fun h => Nat.gt_of_not_le (fun le => h ((natLeBool_true_iff a b).mpr le)),
     fun lt h => Nat.not_le_of_gt lt ((natLeBool_true_iff a b).mp h)⟩

/-- Construct `DecidableEq X` explicitly from a strict boolean equality reflector `eqX`. -/
def decOfBoolEq {X : Type} (eqX : X → X → Bool) (h : ∀ a b, eqX a b = true ↔ a = b) :
    DecidableEq X :=
  fun a b => match e : eqX a b with
  | true => isTrue ((h a b).mp e)
  | false => isFalse (fun hab => Bool.noConfusion (e.symm.trans ((h a b).mpr hab)))

theorem cond_const_eq {α : Type} (b : Bool) (x : α) : cond b x x = x := by
  cases b <;> rfl

theorem ite_eq_cond_dec {X α : Type} (eqX : X → X → Bool) (h : ∀ a b, eqX a b = true ↔ a = b)
    (a b : X) (t e : α) :
    @ite α (a = b) (decOfBoolEq eqX h a b) t e = cond (eqX a b) t e := by
  let inst := decOfBoolEq eqX h
  cases hE : eqX a b with
  | true =>
    have hab : a = b := (h a b).mp hE
    exact @CoreHelpers.ite_pos' (a = b) (inst a b) hab α t e
  | false =>
    have hnab : a ≠ b := fun hab => Bool.noConfusion (hE.symm.trans ((h a b).mpr hab))
    exact @CoreHelpers.ite_neg' (a = b) (inst a b) hnab α t e

theorem total_add {α : Type} (f g : α → Nat) :
    ∀ xs : List α, total xs (fun x => f x + g x) = total xs f + total xs g
  | [] => rfl
  | x :: xs => by
    show (f x + g x) + total xs (fun x => f x + g x) = (f x + total xs f) + (g x + total xs g)
    rw [total_add f g xs, Nat.add_add_add_comm]

theorem total_mul_left {α : Type} (c : Nat) (f : α → Nat) :
    ∀ xs : List α, total xs (fun x => c * f x) = c * total xs f
  | [] => (Nat.mul_zero c).symm
  | x :: xs => by
    show c * f x + total xs (fun x => c * f x) = c * (f x + total xs f)
    rw [total_mul_left c f xs, Nat.mul_add]

theorem total_cond_split {α : Type} (p : α → Bool) (f : α → Nat) :
    ∀ xs : List α,
      total xs (fun x => cond (p x) (f x) 0) + total xs (fun x => cond (p x) 0 (f x)) =
        total xs f := by
  intro xs
  rw [← total_add]
  exact total_congr (fun x => by
    cases p x with
    | false => exact Nat.zero_add (f x)
    | true => exact Nat.add_zero (f x)) xs

theorem total_pos_nat {α : Type} {f : α → Nat} :
    ∀ {xs : List α}, 0 < total xs f → ∃ x, x ∈ xs ∧ 0 < f x
  | [], h => absurd h (Nat.lt_irrefl 0)
  | x :: xs, h =>
    match Nat.lt_or_ge 0 (f x) with
    | .inl hpos => ⟨x, .head xs, hpos⟩
    | .inr hz =>
      have hfx : f x = 0 := Nat.eq_zero_of_le_zero hz
      have hrest : 0 < total xs f := by
        change 0 < f x + total xs f at h
        rw [hfx, Nat.zero_add] at h
        exact h
      let ⟨y, hy, hpy⟩ := total_pos_nat hrest
      ⟨y, .tail x hy, hpy⟩

theorem le_total_mem_nat {α : Type} {f : α → Nat} :
    ∀ {xs : List α} {x : α}, x ∈ xs → f x ≤ total xs f
  | [], _, mem => absurd mem ListTests.not_mem_nil
  | _ :: _, _, .head _ => Nat.le_add_right _ _
  | _ :: _, _, .tail _ mem => Nat.le_trans (le_total_mem_nat mem) (Nat.le_add_left _ _)

theorem mul_sub_right_nat (a b c : Nat) : (a - b) * c = a * c - b * c :=
  match Nat.le_or_ge a b with
  | .inl le => (congrArg (· * c) (sub_eq_zero_of_le le)).trans
      ((Nat.zero_mul c).trans (sub_eq_zero_of_le (Nat.mul_le_mul_right c le)).symm)
  | .inr ge => by
    have h1 : ((a - b) + b) * c = a * c := congrArg (· * c) (Naturals.sub_add_cancel ge)
    have h2 : (a - b) * c + b * c = a * c := (add_mul_split (a - b) b c).symm.trans h1
    exact (Naturals.add_sub_cancel ((a - b) * c) (b * c)).symm.trans (congrArg (· - b * c) h2)

theorem mul_sub_left_nat (c a b : Nat) : c * (a - b) = c * a - c * b := by
  rw [Nat.mul_comm c (a - b), mul_sub_right_nat a b c, Nat.mul_comm a c, Nat.mul_comm b c]

theorem total_pos_diff_balance {α : Type} (gain loss : α → Nat) :
    ∀ xs : List α,
      total xs gain + total xs (fun x => loss x - gain x) =
        total xs loss + total xs (fun x => gain x - loss x)
  | [] => rfl
  | x :: xs => by
    have ih := total_pos_diff_balance gain loss xs
    show (gain x + total xs gain) + ((loss x - gain x) + total xs (fun x => loss x - gain x)) =
      (loss x + total xs loss) + ((gain x - loss x) + total xs (fun x => gain x - loss x))
    rw [Nat.add_add_add_comm, Nat.add_add_add_comm (loss x), add_sub_turn (gain x) (loss x), ih]

/-- Exact clipped excess identity on any finite list: `(∑ gain) - (∑ loss) = A - C`. -/
theorem total_sub_total_eq_diff {α : Type} (gain loss : α → Nat) (xs : List α) :
    total xs gain - total xs loss =
      total xs (fun x => gain x - loss x) - total xs (fun x => loss x - gain x) := by
  let G := total xs gain
  let L := total xs loss
  let A := total xs (fun x => gain x - loss x)
  let C := total xs (fun x => loss x - gain x)
  have hBal : G + C = L + A := total_pos_diff_balance gain loss xs
  cases Nat.le_or_ge G L with
  | inl hGL =>
    have hSub1 : G - L = 0 := sub_eq_zero_of_le hGL
    have hAC : A ≤ C := by
      cases Nat.lt_or_ge C A with
      | inl ltCA =>
        have hBad : G + C < L + A := Nat.add_lt_add_of_le_of_lt hGL ltCA
        exact absurd hBal (Naturals.ne_of_lt hBad)
      | inr leAC => exact leAC
    rw [hSub1, sub_eq_zero_of_le hAC]
  | inr hLG =>
    have hCA : C ≤ A := by
      cases Nat.lt_or_ge A C with
      | inl ltAC =>
        have hBad : L + A < G + C := Nat.add_lt_add_of_le_of_lt hLG ltAC
        exact absurd hBal.symm (Naturals.ne_of_lt hBad)
      | inr leCA => exact leCA
    apply add_right_cancel C
    rw [Naturals.sub_add_cancel hCA]
    apply add_right_cancel L
    calc (G - L + C) + L
        = (G - L + L) + C := Nat.add_right_comm _ C L
      _ = G + C := congrArg (· + C) (Naturals.sub_add_cancel hLG)
      _ = L + A := hBal
      _ = A + L := Nat.add_comm L A

/-- `A - (A - C) = min A C` in pure `Nat`. -/
theorem sub_sub_eq_natMin (A C : Nat) : A - (A - C) = CoreHelpers.natMin A C :=
  match Nat.le_or_ge A C with
  | .inl hAC =>
    have h1 : A - (A - C) = A := by rw [sub_eq_zero_of_le hAC]; rfl
    h1.trans (CoreHelpers.natMin_eq_left hAC).symm
  | .inr hCA =>
    have h1 : A - (A - C) = C := CoreHelpers.sub_sub_mid hCA (Nat.zero_le C)
    h1.trans (CoreHelpers.natMin_eq_right hCA).symm

/-- Squared absolute difference `|a - b|²` in pure `Nat`. -/
def sqAbsDiff (a b : Nat) : Nat :=
  (a - b) * (a - b) + (b - a) * (b - a)

theorem sqAbsDiff_zero_iff (a b : Nat) : sqAbsDiff a b = 0 ↔ a = b := by
  constructor
  · intro h
    cases Nat.lt_or_ge a b with
    | inl hlt =>
      have hPos : 0 < (b - a) * (b - a) :=
        Nat.mul_pos (Naturals.le_sub_of_add_le hlt) (Naturals.le_sub_of_add_le hlt)
      have hTotPos : 0 < sqAbsDiff a b := Nat.lt_of_lt_of_le hPos (Nat.le_add_left _ _)
      rw [h] at hTotPos
      exact absurd hTotPos (Nat.lt_irrefl 0)
    | inr hba =>
      cases Nat.lt_or_ge b a with
      | inl hlt =>
        have hPos : 0 < (a - b) * (a - b) :=
          Nat.mul_pos (Naturals.le_sub_of_add_le hlt) (Naturals.le_sub_of_add_le hlt)
        have hTotPos : 0 < sqAbsDiff a b := Nat.lt_of_lt_of_le hPos (Nat.le_add_right _ _)
        rw [h] at hTotPos
        exact absurd hTotPos (Nat.lt_irrefl 0)
      | inr hab => exact Nat.le_antisymm hab hba
  · intro heq
    subst heq
    show (a - a) * (a - a) + (a - a) * (a - a) = 0
    rw [Nat.sub_self a]

/-- Exact pure-`Nat` quadratic identity: `|a - b|² + 2 * a * b = a² + b²`. -/
theorem sqAbsDiff_add_two_mul (a b : Nat) :
    sqAbsDiff a b + 2 * (a * b) = a * a + b * b := by
  have sqDiff : ∀ u v : Nat, v ≤ u → (u - v) * (u - v) + 2 * (u * v) = u * u + v * v := by
    intro u v hv
    have hUV : u = (u - v) + v := (Naturals.sub_add_cancel hv).symm
    have hExp : u * u + v * v = ((u - v) + v) * ((u - v) + v) + v * v := by rw [← hUV]
    rw [hExp, Nat.mul_add, add_mul_split, add_mul_split]
    have hMid : ((u - v) * (u - v) + v * (u - v)) + ((u - v) * v + v * v) + v * v =
        (u - v) * (u - v) + (2 * (u * v)) := by
      have h1 : v * (u - v) = (u - v) * v := Nat.mul_comm v (u - v)
      have h2 : (u - v) * v + v * v = u * v := by
        rw [← add_mul_split, Naturals.sub_add_cancel hv]
      calc ((u - v) * (u - v) + v * (u - v)) + ((u - v) * v + v * v) + v * v
          = ((u - v) * (u - v) + (u - v) * v) + (((u - v) * v + v * v) + v * v) := by
              rw [h1, Nat.add_assoc ((u - v) * (u - v) + (u - v) * v)]
        _ = ((u - v) * (u - v) + (u - v) * v) + (v * v + ((u - v) * v + v * v)) := by
              rw [Nat.add_comm ((u - v) * v + v * v) (v * v)]
        _ = ((u - v) * (u - v) + ((u - v) * v + v * v)) + ((u - v) * v + v * v) := by
              rw [← Nat.add_assoc ((u - v) * (u - v) + (u - v) * v) (v * v),
                Nat.add_assoc ((u - v) * (u - v)) ((u - v) * v) (v * v)]
        _ = (u - v) * (u - v) + (u * v + u * v) := by rw [h2, Nat.add_assoc]
        _ = (u - v) * (u - v) + 2 * (u * v) := by rw [Naturals.two_mul (u * v)]
    exact hMid.symm
  cases Nat.le_or_ge a b with
  | inl hAB =>
    have hz : a - b = 0 := sub_eq_zero_of_le hAB
    show ((a - b) * (a - b) + (b - a) * (b - a)) + 2 * (a * b) = a * a + b * b
    rw [hz, Nat.zero_mul, Nat.zero_add, Nat.mul_comm a b]
    exact (sqDiff b a hAB).trans (Nat.add_comm (b * b) (a * a))
  | inr hBA =>
    have hz : b - a = 0 := sub_eq_zero_of_le hBA
    show ((a - b) * (a - b) + (b - a) * (b - a)) + 2 * (a * b) = a * a + b * b
    rw [hz, Nat.zero_mul, Nat.add_zero]
    exact sqDiff a b hBA

/-! ## Part 1: Exact `Nat`-Scaled Threshold Value, `HeldForReading` Bridge, & Aligned-Grid Brier Gap -/

/-- Total weighted positive mass in fine cell `o`. -/
def posMass {W O : Type} (ws : List (W × Nat)) (eqO : O → O → Bool) (f : W → O) (Q : W → Bool)
    (o : O) : Nat :=
  total ws (fun row => cond (eqO (f row.1) o && Q row.1) row.2 0)

/-- Total weighted mass in fine cell `o`. -/
def totMass {W O : Type} (ws : List (W × Nat)) (eqO : O → O → Bool) (f : W → O) (o : O) : Nat :=
  total ws (fun row => cond (eqO (f row.1) o) row.2 0)

theorem posMass_le_totMass {W O : Type} (ws : List (W × Nat)) (eqO : O → O → Bool)
    (f : W → O) (Q : W → Bool) (o : O) :
    posMass ws eqO f Q o ≤ totMass ws eqO f o :=
  total_le ws fun row _ => by
    cases eqO (f row.1) o <;> cases Q row.1 <;> first | exact Nat.le_refl _ | exact Nat.zero_le _

theorem posMass_eq_zero_of_totMass_eq_zero {W O : Type} (ws : List (W × Nat))
    (eqO : O → O → Bool) (f : W → O) (Q : W → Bool) {o : O}
    (hz : totMass ws eqO f o = 0) : posMass ws eqO f Q o = 0 :=
  Nat.eq_zero_of_le_zero (hz ▸ posMass_le_totMass ws eqO f Q o)

theorem pos_row_of_totMass_pos {W O : Type} {ws : List (W × Nat)} {eqO : O → O → Bool}
    {f : W → O} {o : O} (hPos : 0 < totMass ws eqO f o) :
    ∃ row, row ∈ ws ∧ eqO (f row.1) o = true ∧ 0 < row.2 := by
  obtain ⟨row, hMem, hTerm⟩ := total_pos_nat hPos
  cases hEq : eqO (f row.1) o with
  | true =>
    change 0 < cond (eqO (f row.1) o) row.2 0 at hTerm
    rw [hEq] at hTerm
    exact ⟨row, hMem, hEq, hTerm⟩
  | false =>
    change 0 < cond (eqO (f row.1) o) row.2 0 at hTerm
    rw [hEq] at hTerm
    exact absurd hTerm (Nat.lt_irrefl 0)

/-- Cell-clipped scaled expected net threshold-decision surplus at cost ratio `k / D`. -/
def optVal {W O : Type} (ws : List (W × Nat)) (obsVals : List O) (eqO : O → O → Bool)
    (f : W → O) (Q : W → Bool) (k D : Nat) : Nat :=
  total obsVals (fun o => D * posMass ws eqO f Q o - k * totMass ws eqO f o)

/-- Cell-level `HeldForReading.Model O` connecting `optVal` directly to `Becoming.HeldForReading`. -/
def cellModel {O : Type} (obsVals : List O) : HeldForReading.Model O where
  listed := obsVals
  weight _ := 1

/-- Fine-cell excess of acting (`D * P_o - k * T_o`) inside coarse fiber `z`. -/
def fiberGoExcess {W O Z : Type} (ws : List (W × Nat)) (obsVals : List O) (eqO : O → O → Bool)
    (eqZ : Z → Z → Bool) (f : W → O) (g : O → Z) (Q : W → Bool) (k D : Nat) (z : Z) : Nat :=
  total obsVals (fun o => cond (eqZ (g o) z) (D * posMass ws eqO f Q o - k * totMass ws eqO f o) 0)

/-- Fine-cell excess of abstaining (`k * T_o - D * P_o`) inside coarse fiber `z`. -/
def fiberOffExcess {W O Z : Type} (ws : List (W × Nat)) (obsVals : List O) (eqO : O → O → Bool)
    (eqZ : Z → Z → Bool) (f : W → O) (g : O → Z) (Q : W → Bool) (k D : Nat) (z : Z) : Nat :=
  total obsVals (fun o => cond (eqZ (g o) z) (k * totMass ws eqO f o - D * posMass ws eqO f Q o) 0)

theorem total_single_bool {X : Type} (eqX : X → X → Bool) (eq_iff : ∀ a b, eqX a b = true ↔ a = b)
    {x₀ : X} {v : Nat} : ∀ {xs : List X}, List.Pairwise (fun a b => a ≠ b) xs → x₀ ∈ xs →
    total xs (fun x => cond (eqX x₀ x) v 0) = v := by
  intro xs once mem
  have h1 : total xs (fun x => cond (eqX x₀ x) v 0) =
      total xs (fun x => @ite Nat (x₀ = x) (decOfBoolEq eqX eq_iff x₀ x) v 0) :=
    total_congr (fun x => (ite_eq_cond_dec eqX eq_iff x₀ x v 0).symm) xs
  exact h1.trans (@HeldForReading.total_single X (decOfBoolEq eqX eq_iff) x₀ v xs once mem)

theorem total_by_cells_bool {α X : Type} (eqX : X → X → Bool) (eq_iff : ∀ a b, eqX a b = true ↔ a = b)
    (xs : List α) (π : α → X) {zs : List X}
    (once : List.Pairwise (fun a b => a ≠ b) zs) (covers : ∀ a, a ∈ xs → π a ∈ zs)
    (f : α → Nat) :
    total xs f = total zs (fun z => total xs (fun a => cond (eqX (π a) z) (f a) 0)) := by
  let decX := decOfBoolEq eqX eq_iff
  have hL : total xs f =
      total zs (fun z => total xs (fun a => @ite Nat (π a = z) (decX (π a) z) (f a) 0)) := by
    let m : HeldForReading.Model α := { listed := xs, weight := fun _ => 1 }
    exact @HeldForReading.total_by_cells α X decX m π zs once covers f
  exact hL.trans (total_congr (fun z =>
    total_congr (fun a => ite_eq_cond_dec eqX eq_iff (π a) z (f a) 0) xs) zs)

theorem total_coarse_mass_eq {W O Z : Type}
    (ws : List (W × Nat)) (obsVals : List O) (eqO : O → O → Bool) (eqZ : Z → Z → Bool)
    (eqO_iff : ∀ a b, eqO a b = true ↔ a = b) (eqZ_iff : ∀ a b, eqZ a b = true ↔ a = b)
    (onceO : List.Pairwise (fun a b => a ≠ b) obsVals)
    (f : W → O)
    (coversO : ∀ row, row ∈ ws → f row.1 ∈ obsVals)
    (v : W × Nat → Nat) (g : O → Z) (z : Z) :
    total ws (fun row => cond (eqZ (g (f row.1)) z) (v row) 0) =
      total obsVals (fun o => cond (eqZ (g o) z)
        (total ws (fun row => cond (eqO (f row.1) o) (v row) 0)) 0) := by
  let _ := eqZ_iff
  have h1 := total_by_cells_bool eqO eqO_iff ws (fun row => f row.1) onceO coversO
    (fun row => cond (eqZ (g (f row.1)) z) (v row) 0)
  refine h1.trans (total_congr (fun o => ?_) obsVals)
  cases hGz : eqZ (g o) z with
  | false =>
    exact total_eq_zero (fun row _ => by
      cases hEo : eqO (f row.1) o with
      | false => rfl
      | true =>
        have heq : f row.1 = o := (eqO_iff _ _).mp hEo
        rw [heq, hGz]; rfl)
  | true =>
    exact total_congr (fun row => by
      cases hEo : eqO (f row.1) o with
      | false => rfl
      | true =>
        have heq : f row.1 = o := (eqO_iff _ _).mp hEo
        rw [heq, hGz]; rfl) ws

theorem posMass_coarse_eq_fiber {W O Z : Type}
    (ws : List (W × Nat)) (obsVals : List O) (eqO : O → O → Bool) (eqZ : Z → Z → Bool)
    (eqO_iff : ∀ a b, eqO a b = true ↔ a = b) (eqZ_iff : ∀ a b, eqZ a b = true ↔ a = b)
    (onceO : List.Pairwise (fun a b => a ≠ b) obsVals)
    (f : W → O) (g : O → Z) (Q : W → Bool)
    (coversO : ∀ row, row ∈ ws → f row.1 ∈ obsVals) (z : Z) :
    posMass ws eqZ (fun w => g (f w)) Q z =
      total obsVals (fun o => cond (eqZ (g o) z) (posMass ws eqO f Q o) 0) := by
  have hRaw := total_coarse_mass_eq ws obsVals eqO eqZ eqO_iff eqZ_iff onceO f coversO
    (fun row => cond (Q row.1) row.2 0) g z
  have hL : posMass ws eqZ (fun w => g (f w)) Q z =
      total ws (fun row => cond (eqZ (g (f row.1)) z) (cond (Q row.1) row.2 0) 0) :=
    total_congr (fun row => by cases eqZ (g (f row.1)) z <;> cases Q row.1 <;> rfl) ws
  have hR : total obsVals (fun o => cond (eqZ (g o) z) (posMass ws eqO f Q o) 0) =
      total obsVals (fun o => cond (eqZ (g o) z)
        (total ws (fun row => cond (eqO (f row.1) o) (cond (Q row.1) row.2 0) 0)) 0) :=
    total_congr (fun o => congrArg (fun x => cond (eqZ (g o) z) x 0)
      (total_congr (fun row => by cases eqO (f row.1) o <;> cases Q row.1 <;> rfl) ws)) obsVals
  exact hL.trans (hRaw.trans hR.symm)

theorem totMass_coarse_eq_fiber {W O Z : Type}
    (ws : List (W × Nat)) (obsVals : List O) (eqO : O → O → Bool) (eqZ : Z → Z → Bool)
    (eqO_iff : ∀ a b, eqO a b = true ↔ a = b) (eqZ_iff : ∀ a b, eqZ a b = true ↔ a = b)
    (onceO : List.Pairwise (fun a b => a ≠ b) obsVals)
    (f : W → O) (g : O → Z)
    (coversO : ∀ row, row ∈ ws → f row.1 ∈ obsVals) (z : Z) :
    totMass ws eqZ (fun w => g (f w)) z =
      total obsVals (fun o => cond (eqZ (g o) z) (totMass ws eqO f o) 0) :=
  total_coarse_mass_eq ws obsVals eqO eqZ eqO_iff eqZ_iff onceO f coversO Prod.snd g z

/-- **Exact Per-Cell Coarsening Loss (`coarse_cell_loss_eq_natMin`):**
On any coarse fiber `z`, coarse optimal value equals `A(z) - C(z)` and its exact shortfall from
the summed fine optima inside `z` is `min(A(z), C(z))`. -/
theorem coarse_cell_loss_eq_natMin {W O Z : Type}
    (ws : List (W × Nat)) (obsVals : List O) (eqO : O → O → Bool) (eqZ : Z → Z → Bool)
    (eqO_iff : ∀ a b, eqO a b = true ↔ a = b) (eqZ_iff : ∀ a b, eqZ a b = true ↔ a = b)
    (onceO : List.Pairwise (fun a b => a ≠ b) obsVals)
    (f : W → O) (g : O → Z) (Q : W → Bool)
    (coversO : ∀ row, row ∈ ws → f row.1 ∈ obsVals) (k D : Nat) (z : Z) :
    (D * posMass ws eqZ (fun w => g (f w)) Q z - k * totMass ws eqZ (fun w => g (f w)) z =
      fiberGoExcess ws obsVals eqO eqZ f g Q k D z -
        fiberOffExcess ws obsVals eqO eqZ f g Q k D z) ∧
    (fiberGoExcess ws obsVals eqO eqZ f g Q k D z -
        (D * posMass ws eqZ (fun w => g (f w)) Q z - k * totMass ws eqZ (fun w => g (f w)) z) =
      CoreHelpers.natMin
        (fiberGoExcess ws obsVals eqO eqZ f g Q k D z)
        (fiberOffExcess ws obsVals eqO eqZ f g Q k D z)) := by
  let gain : O → Nat := fun o => cond (eqZ (g o) z) (D * posMass ws eqO f Q o) 0
  let loss : O → Nat := fun o => cond (eqZ (g o) z) (k * totMass ws eqO f o) 0
  have hP : D * posMass ws eqZ (fun w => g (f w)) Q z = total obsVals gain := by
    rw [posMass_coarse_eq_fiber ws obsVals eqO eqZ eqO_iff eqZ_iff onceO f g Q coversO z,
      ← total_mul_left D _ obsVals]
    exact total_congr (fun o => by
      dsimp only [gain]
      cases eqZ (g o) z with
      | false => exact Nat.mul_zero D
      | true => rfl) obsVals
  have hT : k * totMass ws eqZ (fun w => g (f w)) z = total obsVals loss := by
    rw [totMass_coarse_eq_fiber ws obsVals eqO eqZ eqO_iff eqZ_iff onceO f g coversO z,
      ← total_mul_left k _ obsVals]
    exact total_congr (fun o => by
      dsimp only [loss]
      cases eqZ (g o) z with
      | false => exact Nat.mul_zero k
      | true => rfl) obsVals
  have hA : total obsVals (fun o => gain o - loss o) = fiberGoExcess ws obsVals eqO eqZ f g Q k D z :=
    total_congr (fun o => by dsimp only [gain, loss]; cases eqZ (g o) z <;> rfl) obsVals
  have hC : total obsVals (fun o => loss o - gain o) = fiberOffExcess ws obsVals eqO eqZ f g Q k D z :=
    total_congr (fun o => by dsimp only [gain, loss]; cases eqZ (g o) z <;> rfl) obsVals
  have hMain := total_sub_total_eq_diff gain loss obsVals
  rw [← hP, ← hT, hA, hC] at hMain
  exact ⟨hMain, (congrArg (fiberGoExcess ws obsVals eqO eqZ f g Q k D z - ·) hMain).trans
    (sub_sub_eq_natMin _ _)⟩

theorem cond_decide_le_eq_natMin (a b : Nat) :
    cond (decide (a ≤ b)) a b = CoreHelpers.natMin a b := by
  dsimp only [decide]
  cases Nat.decLe a b with
  | isTrue hle => exact (CoreHelpers.natMin_eq_left hle).symm
  | isFalse hgt => exact (CoreHelpers.natMin_eq_right (Nat.le_of_lt (Nat.gt_of_not_le hgt))).symm

/-- **`HeldForReading` Join (`handoff_joins_heldForReading`):**
Viewing fine cells as `cellModel obsVals` with `(gain o := D * P_o, loss o := k * T_o)`,
every coarse cell excess matches `HeldForReading.goExcessWithin` / `offExcessWithin`, and the exact
global coarsening option-value loss equals `HeldForReading.shortfall` under `leastThrough`,
dominating every alternative coarse policy via `HeldForReading.least_through`. -/
theorem handoff_joins_heldForReading {W O Z : Type}
    (ws : List (W × Nat)) (obsVals : List O) (zVals : List Z)
    (eqO : O → O → Bool) (eqZ : Z → Z → Bool)
    (eqO_iff : ∀ a b, eqO a b = true ↔ a = b) (eqZ_iff : ∀ a b, eqZ a b = true ↔ a = b)
    (onceO : List.Pairwise (fun a b => a ≠ b) obsVals)
    (onceZ : List.Pairwise (fun a b => a ≠ b) zVals)
    (f : W → O) (g : O → Z) (Q : W → Bool)
    (coversO : ∀ row, row ∈ ws → f row.1 ∈ obsVals)
    (coversG : ∀ o, o ∈ obsVals → g o ∈ zVals)
    (k D : Nat) (s : Z → Bool) :
    let decZ := decOfBoolEq eqZ eqZ_iff
    let m := cellModel obsVals
    let gain := fun o => D * posMass ws eqO f Q o
    let loss := fun o => k * totMass ws eqO f o
    (∀ z, @HeldForReading.goExcessWithin O Z decZ m gain loss g z =
      fiberGoExcess ws obsVals eqO eqZ f g Q k D z) ∧
    (∀ z, @HeldForReading.offExcessWithin O Z decZ m gain loss g z =
      fiberOffExcess ws obsVals eqO eqZ f g Q k D z) ∧
    (optVal ws zVals eqZ (fun w => g (f w)) Q k D +
      @HeldForReading.shortfall O m gain loss
        (fun o => @HeldForReading.leastThrough O Z decZ m gain loss g (g o)) =
      optVal ws obsVals eqO f Q k D) ∧
    (@HeldForReading.shortfall O m gain loss
        (fun o => @HeldForReading.leastThrough O Z decZ m gain loss g (g o)) ≤
      @HeldForReading.shortfall O m gain loss (fun o => s (g o))) := by
  intro decZ m gain loss
  have hGo : ∀ z, @HeldForReading.goExcessWithin O Z decZ m gain loss g z =
      fiberGoExcess ws obsVals eqO eqZ f g Q k D z := fun z =>
    total_congr (fun o => by
      change @ite Nat (g o = z) (decZ (g o) z) (1 * (gain o - loss o)) 0 =
        cond (eqZ (g o) z) (gain o - loss o) 0
      rw [Nat.one_mul]
      exact ite_eq_cond_dec eqZ eqZ_iff (g o) z (gain o - loss o) 0) obsVals
  have hOff : ∀ z, @HeldForReading.offExcessWithin O Z decZ m gain loss g z =
      fiberOffExcess ws obsVals eqO eqZ f g Q k D z := fun z =>
    total_congr (fun o => by
      change @ite Nat (g o = z) (decZ (g o) z) (1 * (loss o - gain o)) 0 =
        cond (eqZ (g o) z) (loss o - gain o) 0
      rw [Nat.one_mul]
      exact ite_eq_cond_dec eqZ eqZ_iff (g o) z (loss o - gain o) 0) obsVals
  have hShort := @HeldForReading.shortfall_through O Z decZ m gain loss g zVals onceZ coversG
    (@HeldForReading.leastThrough O Z decZ m gain loss g)
  have hTerm : total zVals (fun z => cond (@HeldForReading.leastThrough O Z decZ m gain loss g z)
      (@HeldForReading.goExcessWithin O Z decZ m gain loss g z)
      (@HeldForReading.offExcessWithin O Z decZ m gain loss g z)) =
      total zVals (fun z => CoreHelpers.natMin
        (fiberGoExcess ws obsVals eqO eqZ f g Q k D z)
        (fiberOffExcess ws obsVals eqO eqZ f g Q k D z)) := by
    refine total_congr (fun z => ?_) zVals
    dsimp only [HeldForReading.leastThrough]
    rw [hGo z, hOff z]
    exact cond_decide_le_eq_natMin _ _
  have hFineCells : optVal ws obsVals eqO f Q k D =
      total zVals (fun z => fiberGoExcess ws obsVals eqO eqZ f g Q k D z) := by
    exact total_by_cells_bool eqZ eqZ_iff obsVals g onceZ coversG
      (fun o => D * posMass ws eqO f Q o - k * totMass ws eqO f o)
  have hCoarseSum : optVal ws zVals eqZ (fun w => g (f w)) Q k D +
      total zVals (fun z => CoreHelpers.natMin
        (fiberGoExcess ws obsVals eqO eqZ f g Q k D z)
        (fiberOffExcess ws obsVals eqO eqZ f g Q k D z)) =
      total zVals (fun z => fiberGoExcess ws obsVals eqO eqZ f g Q k D z) := by
    dsimp only [optVal]
    rw [← total_add]
    refine total_congr (fun z => ?_) zVals
    have hCell := coarse_cell_loss_eq_natMin ws obsVals eqO eqZ eqO_iff eqZ_iff onceO f g Q coversO k D z
    have hLe : D * posMass ws eqZ (fun w => g (f w)) Q z - k * totMass ws eqZ (fun w => g (f w)) z ≤
        fiberGoExcess ws obsVals eqO eqZ f g Q k D z := by
      rw [hCell.1]; exact Nat.sub_le _ _
    rw [← hCell.2]
    exact Naturals.add_sub_of_le hLe
  refine ⟨hGo, hOff, ?_, ?_⟩
  · rw [hShort, hTerm, ← hFineCells] at *
    exact hCoarseSum
  · exact @HeldForReading.least_through O Z decZ m gain loss g zVals onceZ coversG s

/-- **T2.1 (`coarse_graining_optionValue_le`):**
For ANY coarse-graining `g : O → Z` and ALL thresholds `(k, D : Nat)` (no `0 < D` or `k ≤ D` needed),
coarsening cannot increase optimal threshold-decision value. -/
theorem coarse_graining_optionValue_le {W O Z : Type}
    (ws : List (W × Nat)) (obsVals : List O) (zVals : List Z)
    (eqO : O → O → Bool) (eqZ : Z → Z → Bool)
    (eqO_iff : ∀ a b, eqO a b = true ↔ a = b) (eqZ_iff : ∀ a b, eqZ a b = true ↔ a = b)
    (onceO : List.Pairwise (fun a b => a ≠ b) obsVals)
    (onceZ : List.Pairwise (fun a b => a ≠ b) zVals)
    (f : W → O) (g : O → Z) (Q : W → Bool)
    (coversO : ∀ row, row ∈ ws → f row.1 ∈ obsVals)
    (coversG : ∀ o, o ∈ obsVals → g o ∈ zVals)
    (k D : Nat) :
    optVal ws zVals eqZ (fun w => g (f w)) Q k D ≤ optVal ws obsVals eqO f Q k D := by
  have hJoin := handoff_joins_heldForReading ws obsVals zVals eqO eqZ eqO_iff eqZ_iff onceO onceZ f g Q coversO coversG k D (fun _ => false)
  rw [← hJoin.2.2.1]
  exact Nat.le_add_right _ _

/-- **Fixed-Threshold Zero-Loss Characterization (`fixed_threshold_zero_loss_iff`):**
At fixed `(k, D)`, coarsening incurs zero option loss **iff** every coarse cell merges fine cells
weakly on the same side of `k / D` (`A(z) = 0 ∨ C(z) = 0`). -/
theorem fixed_threshold_zero_loss_iff {W O Z : Type}
    (ws : List (W × Nat)) (obsVals : List O) (zVals : List Z)
    (eqO : O → O → Bool) (eqZ : Z → Z → Bool)
    (eqO_iff : ∀ a b, eqO a b = true ↔ a = b) (eqZ_iff : ∀ a b, eqZ a b = true ↔ a = b)
    (onceO : List.Pairwise (fun a b => a ≠ b) obsVals)
    (onceZ : List.Pairwise (fun a b => a ≠ b) zVals)
    (f : W → O) (g : O → Z) (Q : W → Bool)
    (coversO : ∀ row, row ∈ ws → f row.1 ∈ obsVals)
    (coversG : ∀ o, o ∈ obsVals → g o ∈ zVals)
    (k D : Nat) :
    optVal ws zVals eqZ (fun w => g (f w)) Q k D = optVal ws obsVals eqO f Q k D ↔
      ∀ z, z ∈ zVals →
        fiberGoExcess ws obsVals eqO eqZ f g Q k D z = 0 ∨
        fiberOffExcess ws obsVals eqO eqZ f g Q k D z = 0 := by
  let decZ := decOfBoolEq eqZ eqZ_iff
  let m := cellModel obsVals
  let gain := fun o => D * posMass ws eqO f Q o
  let loss := fun o => k * totMass ws eqO f o
  have hJoin := handoff_joins_heldForReading ws obsVals zVals eqO eqZ eqO_iff eqZ_iff onceO onceZ f g Q coversO coversG k D (fun _ => false)
  have hLeast := @HeldForReading.least_zero_iff O Z decZ m gain loss g zVals onceZ coversG
  constructor
  · intro hEq
    have hShort0 : @HeldForReading.shortfall O m gain loss
        (fun o => @HeldForReading.leastThrough O Z decZ m gain loss g (g o)) = 0 := by
      have hSum := hJoin.2.2.1
      rw [hEq] at hSum
      exact Naturals.add_left_cancel (hSum.trans (Nat.add_zero _).symm)
    have hRaw := hLeast.mp hShort0
    intro z hz
    have hR := hRaw z hz
    rw [hJoin.1 z, hJoin.2.1 z] at hR
    exact hR
  · intro hNoMix
    have hRaw : ∀ z, z ∈ zVals →
        @HeldForReading.goExcessWithin O Z decZ m gain loss g z = 0 ∨
        @HeldForReading.offExcessWithin O Z decZ m gain loss g z = 0 := fun z hz => by
      rw [hJoin.1 z, hJoin.2.1 z]
      exact hNoMix z hz
    have hShort0 := hLeast.mpr hRaw
    have hSum := hJoin.2.2.1
    rw [hShort0, Nat.add_zero] at hSum
    exact hSum

/-- **T2.2 — All-Threshold Invariance Characterization (`optionValue_eq_all_thresholds_iff_const_ratio`):**
Threshold decision value is preserved across EVERY rational cost `0 < D, k ≤ D` **iff** every pair
of fine cells merged under `g` has equal conditional positive mass ratio `P₁ * T₂ = P₂ * T₁`
(zero-mass safe, constructive midpoint threshold `k = P₁ + P₂, D = T₁ + T₂`). -/
theorem optionValue_eq_all_thresholds_iff_const_ratio {W O Z : Type}
    (ws : List (W × Nat)) (obsVals : List O) (zVals : List Z)
    (eqO : O → O → Bool) (eqZ : Z → Z → Bool)
    (eqO_iff : ∀ a b, eqO a b = true ↔ a = b) (eqZ_iff : ∀ a b, eqZ a b = true ↔ a = b)
    (onceO : List.Pairwise (fun a b => a ≠ b) obsVals)
    (onceZ : List.Pairwise (fun a b => a ≠ b) zVals)
    (f : W → O) (g : O → Z) (Q : W → Bool)
    (coversO : ∀ row, row ∈ ws → f row.1 ∈ obsVals)
    (coversG : ∀ o, o ∈ obsVals → g o ∈ zVals) :
    (∀ k D, 0 < D → k ≤ D →
      optVal ws zVals eqZ (fun w => g (f w)) Q k D = optVal ws obsVals eqO f Q k D) ↔
    (∀ o₁ o₂, o₁ ∈ obsVals → o₂ ∈ obsVals → g o₁ = g o₂ →
      posMass ws eqO f Q o₁ * totMass ws eqO f o₂ =
        posMass ws eqO f Q o₂ * totMass ws eqO f o₁) := by
  constructor
  · intro hAll o₁ o₂ ho₁ ho₂ hSame
    let P₁ := posMass ws eqO f Q o₁
    let T₁ := totMass ws eqO f o₁
    let P₂ := posMass ws eqO f Q o₂
    let T₂ := totMass ws eqO f o₂
    have hSplit : ∀ u v : O, u ∈ obsVals → v ∈ obsVals → g u = g v →
        posMass ws eqO f Q u * totMass ws eqO f v < posMass ws eqO f Q v * totMass ws eqO f u →
        False := by
      intro u v hu hv hguv hLt
      let Pu := posMass ws eqO f Q u
      let Tu := totMass ws eqO f u
      let Pv := posMass ws eqO f Q v
      let Tv := totMass ws eqO f v
      have hPuLe : Pu ≤ Tu := posMass_le_totMass ws eqO f Q u
      have hPvLe : Pv ≤ Tv := posMass_le_totMass ws eqO f Q v
      have hTuPos : 0 < Tu := by
        cases Nat.lt_or_ge 0 Tu with
        | inl p => exact p
        | inr z =>
          have hTu0 : Tu = 0 := Nat.eq_zero_of_le_zero z
          have hPu0 : Pu = 0 := posMass_eq_zero_of_totMass_eq_zero ws eqO f Q hTu0
          change Pu * Tv < Pv * Tu at hLt
          rw [hTu0, hPu0, Nat.zero_mul, Nat.mul_zero] at hLt
          exact absurd hLt (Nat.lt_irrefl 0)
      have hDPos : 0 < Tu + Tv := Nat.lt_of_lt_of_le hTuPos (Nat.le_add_right Tu Tv)
      have hkLeD : Pu + Pv ≤ Tu + Tv := Nat.add_le_add hPuLe hPvLe
      have hEqZero := hAll (Pu + Pv) (Tu + Tv) hDPos hkLeD
      have hNoMix := (fixed_threshold_zero_loss_iff ws obsVals zVals eqO eqZ eqO_iff eqZ_iff
        onceO onceZ f g Q coversO coversG (Pu + Pv) (Tu + Tv)).mp hEqZero (g u) (coversG u hu)
      have hOffPos : 0 < (Pu + Pv) * Tu - (Tu + Tv) * Pu := by
        have eq1 : (Pu + Pv) * Tu = Pu * Tu + Pv * Tu := add_mul_split Pu Pv Tu
        have eq2 : (Tu + Tv) * Pu = Tu * Pu + Tv * Pu := add_mul_split Tu Tv Pu
        rw [eq1, eq2, Nat.mul_comm Tu Pu, Nat.mul_comm Tv Pu]
        have eq3 : (Pu * Tu + Pv * Tu) - (Pu * Tu + Pu * Tv) = Pv * Tu - Pu * Tv := by
          have leGap : Pu * Tu + Pu * Tv ≤ Pu * Tu + Pv * Tu := Nat.add_le_add_left (Nat.le_of_lt hLt) _
          apply add_right_cancel (Pu * Tu + Pu * Tv)
          rw [Naturals.sub_add_cancel leGap]
          have eqSwap : Pu * Tu + Pv * Tu = Pv * Tu - Pu * Tv + (Pu * Tu + Pu * Tv) := by
            calc Pu * Tu + Pv * Tu
                = Pv * Tu + Pu * Tu := Nat.add_comm _ _
              _ = (Pv * Tu - Pu * Tv + Pu * Tv) + Pu * Tu :=
                  congrArg (· + Pu * Tu) (Naturals.sub_add_cancel (Nat.le_of_lt hLt)).symm
              _ = Pv * Tu - Pu * Tv + (Pu * Tv + Pu * Tu) := Nat.add_assoc _ (Pu * Tv) (Pu * Tu)
              _ = Pv * Tu - Pu * Tv + (Pu * Tu + Pu * Tv) := by rw [Nat.add_comm (Pu * Tv) (Pu * Tu)]
          exact eqSwap
        rw [eq3]
        exact Naturals.le_sub_of_add_le hLt
      have hGoPos : 0 < (Tu + Tv) * Pv - (Pu + Pv) * Tv := by
        have eq1 : (Tu + Tv) * Pv = Tu * Pv + Tv * Pv := add_mul_split Tu Tv Pv
        have eq2 : (Pu + Pv) * Tv = Pu * Tv + Pv * Tv := add_mul_split Pu Pv Tv
        rw [eq1, eq2, Nat.mul_comm Tu Pv, Nat.mul_comm Tv Pv]
        have eq3 : (Pv * Tu + Pv * Tv) - (Pu * Tv + Pv * Tv) = Pv * Tu - Pu * Tv := by
          have leGap : Pu * Tv + Pv * Tv ≤ Pv * Tu + Pv * Tv := Nat.add_le_add_right (Nat.le_of_lt hLt) _
          apply add_right_cancel (Pu * Tv + Pv * Tv)
          rw [Naturals.sub_add_cancel leGap]
          exact (calc Pv * Tu - Pu * Tv + (Pu * Tv + Pv * Tv)
              = (Pv * Tu - Pu * Tv + Pu * Tv) + Pv * Tv := (Nat.add_assoc _ _ _).symm
            _ = Pv * Tu + Pv * Tv := congrArg (· + Pv * Tv) (Naturals.sub_add_cancel (Nat.le_of_lt hLt))).symm
        rw [eq3]
        exact Naturals.le_sub_of_add_le hLt
      have hFiberGoPos : 0 < fiberGoExcess ws obsVals eqO eqZ f g Q (Pu + Pv) (Tu + Tv) (g u) := by
        have hMem := le_total_mem_nat (f := fun o => cond (eqZ (g o) (g u))
            ((Tu + Tv) * posMass ws eqO f Q o - (Pu + Pv) * totMass ws eqO f o) 0) hv
        have hEz : eqZ (g v) (g u) = true := (eqZ_iff _ _).mpr hguv.symm
        change _ ≤ fiberGoExcess ws obsVals eqO eqZ f g Q (Pu + Pv) (Tu + Tv) (g u) at hMem
        dsimp only at hMem
        rw [hEz] at hMem
        exact Nat.lt_of_lt_of_le hGoPos hMem
      have hFiberOffPos : 0 < fiberOffExcess ws obsVals eqO eqZ f g Q (Pu + Pv) (Tu + Tv) (g u) := by
        have hMem := le_total_mem_nat (f := fun o => cond (eqZ (g o) (g u))
            ((Pu + Pv) * totMass ws eqO f o - (Tu + Tv) * posMass ws eqO f Q o) 0) hu
        have hEz : eqZ (g u) (g u) = true := (eqZ_iff _ _).mpr rfl
        change _ ≤ fiberOffExcess ws obsVals eqO eqZ f g Q (Pu + Pv) (Tu + Tv) (g u) at hMem
        dsimp only at hMem
        rw [hEz] at hMem
        exact Nat.lt_of_lt_of_le hOffPos hMem
      exact hNoMix.elim
        (fun h => Nat.lt_irrefl 0 (h ▸ hFiberGoPos))
        (fun h => Nat.lt_irrefl 0 (h ▸ hFiberOffPos))
    cases Nat.lt_or_ge (P₁ * T₂) (P₂ * T₁) with
    | inl hLt1 => exact absurd (hSplit o₁ o₂ ho₁ ho₂ hSame hLt1) False.elim
    | inr hGe1 =>
      cases Nat.lt_or_ge (P₂ * T₁) (P₁ * T₂) with
      | inl hLt2 => exact absurd (hSplit o₂ o₁ ho₂ ho₁ hSame.symm hLt2) False.elim
      | inr hGe2 => exact Nat.le_antisymm hGe2 hGe1
  · intro hCross k D _ _
    refine (fixed_threshold_zero_loss_iff ws obsVals zVals eqO eqZ eqO_iff eqZ_iff
      onceO onceZ f g Q coversO coversG k D).mpr fun z hz => ?_
    match hA : fiberGoExcess ws obsVals eqO eqZ f g Q k D z with
    | 0 => exact Or.inl rfl
    | a + 1 =>
      match hC : fiberOffExcess ws obsVals eqO eqZ f g Q k D z with
      | 0 => exact Or.inr rfl
      | c + 1 =>
        have hAPos : 0 < fiberGoExcess ws obsVals eqO eqZ f g Q k D z := by rw [hA]; exact Nat.succ_pos a
        have hCPos : 0 < fiberOffExcess ws obsVals eqO eqZ f g Q k D z := by rw [hC]; exact Nat.succ_pos c
        obtain ⟨o₂, ho₂, hTerm₂⟩ := total_pos_nat hAPos
        obtain ⟨o₁, ho₁, hTerm₁⟩ := total_pos_nat hCPos
        cases hZ₂ : eqZ (g o₂) z with
        | false => change 0 < cond (eqZ (g o₂) z) _ 0 at hTerm₂; rw [hZ₂] at hTerm₂; exact absurd hTerm₂ (Nat.lt_irrefl 0)
        | true =>
          cases hZ₁ : eqZ (g o₁) z with
          | false => change 0 < cond (eqZ (g o₁) z) _ 0 at hTerm₁; rw [hZ₁] at hTerm₁; exact absurd hTerm₁ (Nat.lt_irrefl 0)
          | true =>
            have hg₁ : g o₁ = z := (eqZ_iff _ _).mp hZ₁
            have hg₂ : g o₂ = z := (eqZ_iff _ _).mp hZ₂
            change 0 < cond (eqZ (g o₂) z) (D * posMass ws eqO f Q o₂ - k * totMass ws eqO f o₂) 0 at hTerm₂
            rw [hZ₂] at hTerm₂
            change 0 < cond (eqZ (g o₁) z) (k * totMass ws eqO f o₁ - D * posMass ws eqO f Q o₁) 0 at hTerm₁
            rw [hZ₁] at hTerm₁
            have hGt₂ : k * totMass ws eqO f o₂ < D * posMass ws eqO f Q o₂ := by
              cases Nat.lt_or_ge (k * totMass ws eqO f o₂) (D * posMass ws eqO f Q o₂) with
              | inl lt => exact lt
              | inr ge => rw [sub_eq_zero_of_le ge] at hTerm₂; exact absurd hTerm₂ (Nat.lt_irrefl 0)
            have hGt₁ : D * posMass ws eqO f Q o₁ < k * totMass ws eqO f o₁ := by
              cases Nat.lt_or_ge (D * posMass ws eqO f Q o₁) (k * totMass ws eqO f o₁) with
              | inl lt => exact lt
              | inr ge => rw [sub_eq_zero_of_le ge] at hTerm₁; exact absurd hTerm₁ (Nat.lt_irrefl 0)
            have hEqProd := hCross o₁ o₂ ho₁ ho₂ (hg₁.trans hg₂.symm)
            have hMulLt : (D * posMass ws eqO f Q o₁) * (k * totMass ws eqO f o₂) <
                (k * totMass ws eqO f o₁) * (D * posMass ws eqO f Q o₂) :=
              Nat.mul_lt_mul_of_lt_of_lt hGt₁ hGt₂
            have hLhs : (D * posMass ws eqO f Q o₁) * (k * totMass ws eqO f o₂) =
                (D * k) * (posMass ws eqO f Q o₁ * totMass ws eqO f o₂) :=
              Naturals.mul_mul_mul_comm D _ k _
            have hRhs : (k * totMass ws eqO f o₁) * (D * posMass ws eqO f Q o₂) =
                (D * k) * (posMass ws eqO f Q o₂ * totMass ws eqO f o₁) := by
              calc (k * totMass ws eqO f o₁) * (D * posMass ws eqO f Q o₂)
                  = (k * D) * (totMass ws eqO f o₁ * posMass ws eqO f Q o₂) := Naturals.mul_mul_mul_comm k _ D _
                _ = (D * k) * (posMass ws eqO f Q o₂ * totMass ws eqO f o₁) := by
                    rw [Nat.mul_comm k D, Nat.mul_comm (totMass ws eqO f o₁)]
            rw [hLhs, hRhs, hEqProd] at hMulLt
            exact absurd hMulLt (Nat.lt_irrefl _)

/-- **Threshold Summation Identity for Aligned Grids:**
`2 * ∑_{k ∈ upto D} (n - k) = n * (n + 1)` for every `n ≤ D`. -/
theorem two_mul_sum_upto_sub (D : Nat) :
    ∀ n : Nat, n ≤ D → 2 * total (Undecided.upto D) (fun k => n - k) = n * (n + 1) := by
  intro n
  induction n with
  | zero =>
    intro _
    have hz : total (Undecided.upto D) (fun k => 0 - k) = 0 :=
      total_eq_zero (fun k _ => Nat.zero_sub k)
    rw [hz]
  | succ n ih =>
    intro hnD
    have ihn := ih (Nat.le_of_succ_le hnD)
    have hStepSum : ∀ M : Nat, n < M →
        total (Undecided.upto M) (fun k => (n + 1) - k) =
          total (Undecided.upto M) (fun k => n - k) + (n + 1) := by
      intro M
      induction M with
      | zero => intro lt; exact absurd lt (Nat.not_lt_zero _)
      | succ M ihM =>
        intro hLtM
        show ((n + 1) - M) + total (Undecided.upto M) (fun k => (n + 1) - k) =
          ((n - M) + total (Undecided.upto M) (fun k => n - k)) + (n + 1)
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hLtM) with
        | inl hNltM =>
          have h1 : (n + 1) - M = 0 := sub_eq_zero_of_le hNltM
          have h2 : n - M = 0 := sub_eq_zero_of_le (Nat.le_of_lt hNltM)
          rw [h1, h2, Nat.zero_add, Nat.zero_add, ihM hNltM]
        | inr hNeqM =>
          subst hNeqM
          have h1 : (n + 1) - n = 1 := succ_sub_self n
          have h2 : n - n = 0 := Nat.sub_self n
          have hRest : ∀ L : Nat, L ≤ n →
              total (Undecided.upto L) (fun k => (n + 1) - k) =
                total (Undecided.upto L) (fun k => n - k) + L := by
            intro L
            induction L with
            | zero => intro _; rfl
            | succ L ihL =>
              intro hLn
              have ih' := ihL (Nat.le_of_succ_le hLn)
              show ((n + 1) - L) + total (Undecided.upto L) (fun k => (n + 1) - k) =
                ((n - L) + total (Undecided.upto L) (fun k => n - k)) + (L + 1)
              have hStepDiff : (n + 1) - L = (n - L) + 1 := by
                have hLe : L ≤ n := Nat.le_of_succ_le hLn
                have hA : (n - L) + 1 + L = n + 1 := by
                  rw [Nat.add_right_comm, Naturals.sub_add_cancel hLe]
                calc (n + 1) - L = ((n - L) + 1 + L) - L := congrArg (· - L) hA.symm
                  _ = (n - L) + 1 := Naturals.add_sub_cancel _ L
              rw [hStepDiff, ih']
              calc ((n - L) + 1) + (total (Undecided.upto L) (fun k => n - k) + L)
                  = (n - L) + (1 + (total (Undecided.upto L) (fun k => n - k) + L)) :=
                      Nat.add_assoc (n - L) 1 _
                _ = (n - L) + (total (Undecided.upto L) (fun k => n - k) + (L + 1)) := by
                      rw [Nat.add_comm 1 (total (Undecided.upto L) (fun k => n - k) + L),
                        Nat.add_assoc (total (Undecided.upto L) (fun k => n - k)) L 1]
                _ = ((n - L) + total (Undecided.upto L) (fun k => n - k)) + (L + 1) :=
                      (Nat.add_assoc (n - L) (total (Undecided.upto L) (fun k => n - k)) (L + 1)).symm
          rw [h1, h2, Nat.zero_add, hRest n (Nat.le_refl n)]
          rw [Nat.add_comm 1 (total (Undecided.upto n) (fun k => n - k) + n), Nat.add_assoc]
    rw [hStepSum D hnD, Nat.mul_add, ihn]
    have eqPoly : n * (n + 1) + 2 * (n + 1) = (n + 1) * (n + 1 + 1) := by
      rw [Nat.mul_comm n (n + 1), Nat.mul_comm 2 (n + 1), ← Nat.mul_add (n + 1) n 2]
    exact eqPoly

/-- **Aligned-Grid Brier Variance Gap Theorem (`aligned_grid_brier_gap_identity`):**
For any aligned denominator `D > 0` making `D * P_o = n_o * T_o` (`n_o ≤ D`) and `D * P_z = m_z * T_z`
(`m_z ≤ D`), summing twice the option-value coarsening gap over `k = 0 .. D - 1` equals the
weighted conditional Brier variance across fine vs. coarse posteriors. -/
theorem aligned_grid_brier_gap_identity {W O Z : Type}
    (ws : List (W × Nat)) (obsVals : List O) (zVals : List Z)
    (eqO : O → O → Bool) (eqZ : Z → Z → Bool)
    (eqO_iff : ∀ a b, eqO a b = true ↔ a = b) (eqZ_iff : ∀ a b, eqZ a b = true ↔ a = b)
    (onceO : List.Pairwise (fun a b => a ≠ b) obsVals)
    (onceZ : List.Pairwise (fun a b => a ≠ b) zVals)
    (f : W → O) (g : O → Z) (Q : W → Bool)
    (coversO : ∀ row, row ∈ ws → f row.1 ∈ obsVals)
    (coversG : ∀ o, o ∈ obsVals → g o ∈ zVals)
    (D : Nat) (hD : 0 < D)
    (nO : O → Nat) (nZ : Z → Nat)
    (hnO_le : ∀ o, o ∈ obsVals → nO o ≤ D)
    (hnZ_le : ∀ z, z ∈ zVals → nZ z ≤ D)
    (hAlignO : ∀ o, o ∈ obsVals → D * posMass ws eqO f Q o = nO o * totMass ws eqO f o)
    (hAlignZ : ∀ z, z ∈ zVals → D * posMass ws eqZ (fun w => g (f w)) Q z = nZ z * totMass ws eqZ (fun w => g (f w)) z) :
    2 * total (Undecided.upto D) (fun k =>
        optVal ws obsVals eqO f Q k D - optVal ws zVals eqZ (fun w => g (f w)) Q k D) =
      total obsVals (fun o => totMass ws eqO f o * sqAbsDiff (nO o) (nZ (g o))) := by
  let _ := hD
  have fineSum : ∀ (uVals : List O), (∀ o, o ∈ uVals → nO o ≤ D ∧ D * posMass ws eqO f Q o = nO o * totMass ws eqO f o) →
      2 * total (Undecided.upto D) (fun k => optVal ws uVals eqO f Q k D) =
        total uVals (fun o => totMass ws eqO f o * (nO o * (nO o + 1))) := by
    intro uVals hu
    have hSwap := @total_swap Nat O
      (fun k o => D * posMass ws eqO f Q o - k * totMass ws eqO f o) uVals (Undecided.upto D)
    have hOpt : total (Undecided.upto D) (fun k => optVal ws uVals eqO f Q k D) =
        total uVals (fun o => total (Undecided.upto D) (fun k => D * posMass ws eqO f Q o - k * totMass ws eqO f o)) :=
      hSwap
    rw [hOpt, ← total_mul_left 2 _ uVals]
    refine total_congr_on (fun o ho => ?_)
    obtain ⟨hnLe, hAl⟩ := hu o ho
    have hSub : total (Undecided.upto D) (fun k => D * posMass ws eqO f Q o - k * totMass ws eqO f o) =
        total (Undecided.upto D) (fun k => (nO o - k) * totMass ws eqO f o) :=
      total_congr (fun k => by rw [hAl]; exact (mul_sub_right_nat (nO o) k _).symm) (Undecided.upto D)
    have hMul : total (Undecided.upto D) (fun k => (nO o - k) * totMass ws eqO f o) =
        totMass ws eqO f o * total (Undecided.upto D) (fun k => nO o - k) := by
      rw [← total_mul_left (totMass ws eqO f o) (fun k => nO o - k) (Undecided.upto D)]
      exact total_congr (fun k => Nat.mul_comm _ _) (Undecided.upto D)
    rw [hSub, hMul, mul_turn 2 (totMass ws eqO f o) _, two_mul_sum_upto_sub D (nO o) hnLe]
  have coarseSum :
      2 * total (Undecided.upto D) (fun k => optVal ws zVals eqZ (fun w => g (f w)) Q k D) =
        total zVals (fun z => totMass ws eqZ (fun w => g (f w)) z * (nZ z * (nZ z + 1))) := by
    have hSwap := @total_swap Nat Z
      (fun k z => D * posMass ws eqZ (fun w => g (f w)) Q z - k * totMass ws eqZ (fun w => g (f w)) z)
      zVals (Undecided.upto D)
    have hOpt : total (Undecided.upto D) (fun k => optVal ws zVals eqZ (fun w => g (f w)) Q k D) =
        total zVals (fun z => total (Undecided.upto D) (fun k =>
          D * posMass ws eqZ (fun w => g (f w)) Q z - k * totMass ws eqZ (fun w => g (f w)) z)) :=
      hSwap
    rw [hOpt, ← total_mul_left 2 _ zVals]
    refine total_congr_on (fun z hz => ?_)
    have hAl := hAlignZ z hz
    have hnLe := hnZ_le z hz
    have hSub : total (Undecided.upto D) (fun k => D * posMass ws eqZ (fun w => g (f w)) Q z -
        k * totMass ws eqZ (fun w => g (f w)) z) =
        total (Undecided.upto D) (fun k => (nZ z - k) * totMass ws eqZ (fun w => g (f w)) z) :=
      total_congr (fun k => by rw [hAl]; exact (mul_sub_right_nat (nZ z) k _).symm) (Undecided.upto D)
    have hMul : total (Undecided.upto D) (fun k => (nZ z - k) * totMass ws eqZ (fun w => g (f w)) z) =
        totMass ws eqZ (fun w => g (f w)) z * total (Undecided.upto D) (fun k => nZ z - k) := by
      rw [← total_mul_left (totMass ws eqZ (fun w => g (f w)) z) (fun k => nZ z - k) (Undecided.upto D)]
      exact total_congr (fun k => Nat.mul_comm _ _) (Undecided.upto D)
    rw [hSub, hMul, mul_turn 2 (totMass ws eqZ (fun w => g (f w)) z) _, two_mul_sum_upto_sub D (nZ z) hnLe]
  have hDiffOpt :
      total (Undecided.upto D) (fun k =>
          optVal ws obsVals eqO f Q k D - optVal ws zVals eqZ (fun w => g (f w)) Q k D) +
        total (Undecided.upto D) (fun k => optVal ws zVals eqZ (fun w => g (f w)) Q k D) =
      total (Undecided.upto D) (fun k => optVal ws obsVals eqO f Q k D) := by
    rw [← total_add]
    exact total_congr (fun k => Naturals.sub_add_cancel
      (coarse_graining_optionValue_le ws obsVals zVals eqO eqZ eqO_iff eqZ_iff
        onceO onceZ f g Q coversO coversG k D)) (Undecided.upto D)
  have hMain :
      total obsVals (fun o => totMass ws eqO f o * sqAbsDiff (nO o) (nZ (g o))) +
        total zVals (fun z => totMass ws eqZ (fun w => g (f w)) z * (nZ z * (nZ z + 1))) =
      total obsVals (fun o => totMass ws eqO f o * (nO o * (nO o + 1))) := by
    have hBySq := total_by_cells_bool eqZ eqZ_iff obsVals g onceZ coversG
      (fun o => totMass ws eqO f o * sqAbsDiff (nO o) (nZ (g o)))
    have hByFine := total_by_cells_bool eqZ eqZ_iff obsVals g onceZ coversG
      (fun o => totMass ws eqO f o * (nO o * (nO o + 1)))
    rw [hBySq, hByFine, ← total_add]
    refine total_congr_on (fun z hz => ?_)
    have hCellFirst :
        total obsVals (fun o => cond (eqZ (g o) z) (totMass ws eqO f o * nO o) 0) =
          totMass ws eqZ (fun w => g (f w)) z * nZ z := by
      have h1 : total obsVals (fun o => cond (eqZ (g o) z) (totMass ws eqO f o * nO o) 0) =
          total obsVals (fun o => cond (eqZ (g o) z) (D * posMass ws eqO f Q o) 0) :=
        total_congr_on (fun o ho => by
          cases eqZ (g o) z with
          | false => rfl
          | true =>
            show totMass ws eqO f o * nO o = D * posMass ws eqO f Q o
            rw [Nat.mul_comm, ← hAlignO o ho])
      have h2 : total obsVals (fun o => cond (eqZ (g o) z) (D * posMass ws eqO f Q o) 0) =
          D * posMass ws eqZ (fun w => g (f w)) Q z := by
        rw [posMass_coarse_eq_fiber ws obsVals eqO eqZ eqO_iff eqZ_iff onceO f g Q coversO z,
          ← total_mul_left D _ obsVals]
        exact total_congr (fun o => by
          cases eqZ (g o) z with
          | false => exact (Nat.mul_zero D).symm
          | true => rfl) obsVals
      exact h1.trans (h2.trans ((hAlignZ z hz).trans (Nat.mul_comm (nZ z) _)))
    have hCellSq :
        total obsVals (fun o => cond (eqZ (g o) z) (totMass ws eqO f o * sqAbsDiff (nO o) (nZ (g o))) 0) +
          (2 * (totMass ws eqZ (fun w => g (f w)) z * (nZ z * nZ z))) =
        total obsVals (fun o => cond (eqZ (g o) z) (totMass ws eqO f o * (nO o * nO o)) 0) +
          (totMass ws eqZ (fun w => g (f w)) z * (nZ z * nZ z)) := by
      have hTermEq : total obsVals (fun o => cond (eqZ (g o) z) (totMass ws eqO f o * sqAbsDiff (nO o) (nZ (g o))) 0) +
          2 * (totMass ws eqZ (fun w => g (f w)) z * (nZ z * nZ z)) =
          total obsVals (fun o => cond (eqZ (g o) z) (totMass ws eqO f o * (sqAbsDiff (nO o) (nZ z) + 2 * (nO o * nZ z))) 0) := by
        have hMidTerm : 2 * (totMass ws eqZ (fun w => g (f w)) z * (nZ z * nZ z)) =
            total obsVals (fun o => cond (eqZ (g o) z) (totMass ws eqO f o * (2 * (nO o * nZ z))) 0) := by
          rw [← mul_assoc_nat (totMass ws eqZ (fun w => g (f w)) z) (nZ z) (nZ z), ← hCellFirst]
          have hMove : 2 * (total obsVals (fun o => cond (eqZ (g o) z) (totMass ws eqO f o * nO o) 0) * nZ z) =
              total obsVals (fun o => cond (eqZ (g o) z) (totMass ws eqO f o * (2 * (nO o * nZ z))) 0) := by
            calc 2 * (total obsVals (fun o => cond (eqZ (g o) z) (totMass ws eqO f o * nO o) 0) * nZ z)
                = (2 * nZ z) * total obsVals (fun o => cond (eqZ (g o) z) (totMass ws eqO f o * nO o) 0) := by
                    rw [mul_turn 2 _ (nZ z), Nat.mul_comm (total obsVals _) (2 * nZ z)]
              _ = total obsVals (fun o => (2 * nZ z) * cond (eqZ (g o) z) (totMass ws eqO f o * nO o) 0) :=
                    (total_mul_left (2 * nZ z) _ obsVals).symm
              _ = total obsVals (fun o => cond (eqZ (g o) z) (totMass ws eqO f o * (2 * (nO o * nZ z))) 0) :=
                    total_congr (fun o => by
                      cases eqZ (g o) z with
                      | false => exact Nat.mul_zero _
                      | true =>
                        change (2 * nZ z) * (totMass ws eqO f o * nO o) = totMass ws eqO f o * (2 * (nO o * nZ z))
                        calc (2 * nZ z) * (totMass ws eqO f o * nO o)
                            = totMass ws eqO f o * ((2 * nZ z) * nO o) := mul_turn (2 * nZ z) _ (nO o)
                          _ = totMass ws eqO f o * (2 * (nZ z * nO o)) := by rw [mul_assoc_nat 2 (nZ z) (nO o)]
                          _ = totMass ws eqO f o * (2 * (nO o * nZ z)) := by rw [Nat.mul_comm (nZ z) (nO o)]) obsVals
          exact hMove
        rw [hMidTerm, ← total_add]
        refine total_congr (fun o => ?_) obsVals
        cases hZ : eqZ (g o) z with
        | false => rfl
        | true =>
          have hgz : g o = z := (eqZ_iff _ _).mp hZ
          change totMass ws eqO f o * sqAbsDiff (nO o) (nZ (g o)) +
              totMass ws eqO f o * (2 * (nO o * nZ z)) =
              totMass ws eqO f o * (sqAbsDiff (nO o) (nZ z) + 2 * (nO o * nZ z))
          rw [hgz, ← Nat.mul_add]
      rw [hTermEq]
      have hSqSum : total obsVals (fun o => cond (eqZ (g o) z) (totMass ws eqO f o * (sqAbsDiff (nO o) (nZ z) + 2 * (nO o * nZ z))) 0) =
          total obsVals (fun o => cond (eqZ (g o) z) (totMass ws eqO f o * (nO o * nO o)) 0) +
          totMass ws eqZ (fun w => g (f w)) z * (nZ z * nZ z) := by
        have hSubst := total_congr (fun o => congrArg (fun k => cond (eqZ (g o) z) (totMass ws eqO f o * k) 0)
            (sqAbsDiff_add_two_mul (nO o) (nZ z))) obsVals
        have hSplit : total obsVals (fun o => cond (eqZ (g o) z) (totMass ws eqO f o * (nO o * nO o + nZ z * nZ z)) 0) =
            total obsVals (fun o => cond (eqZ (g o) z) (totMass ws eqO f o * (nO o * nO o)) 0) +
            total obsVals (fun o => cond (eqZ (g o) z) (totMass ws eqO f o * (nZ z * nZ z)) 0) := by
          rw [← total_add]
          exact total_congr (fun o => by cases eqZ (g o) z with | false => rfl | true => exact Nat.mul_add _ _ _) obsVals
        have hRight : total obsVals (fun o => cond (eqZ (g o) z) (totMass ws eqO f o * (nZ z * nZ z)) 0) =
            totMass ws eqZ (fun w => g (f w)) z * (nZ z * nZ z) := by
          rw [totMass_coarse_eq_fiber ws obsVals eqO eqZ eqO_iff eqZ_iff onceO f g coversO z,
            Nat.mul_comm (total obsVals (fun o => cond (eqZ (g o) z) (totMass ws eqO f o) 0)) (nZ z * nZ z),
            ← total_mul_left (nZ z * nZ z) _ obsVals]
          exact total_congr (fun o => by
            cases eqZ (g o) z with
            | false => exact (Nat.mul_zero _).symm
            | true => exact Nat.mul_comm _ _) obsVals
        exact hSubst.trans (hSplit.trans (congrArg (_ + ·) hRight))
      exact hSqSum
    have hZExp : totMass ws eqZ (fun w => g (f w)) z * (nZ z * (nZ z + 1)) =
        totMass ws eqZ (fun w => g (f w)) z * (nZ z * nZ z) +
          totMass ws eqZ (fun w => g (f w)) z * nZ z := by
      rw [Nat.mul_add (nZ z) (nZ z) 1, Nat.mul_one, Nat.mul_add]
    have hOExp : total obsVals (fun o => cond (eqZ (g o) z) (totMass ws eqO f o * (nO o * (nO o + 1))) 0) =
        total obsVals (fun o => cond (eqZ (g o) z) (totMass ws eqO f o * (nO o * nO o)) 0) +
          total obsVals (fun o => cond (eqZ (g o) z) (totMass ws eqO f o * nO o) 0) := by
      rw [← total_add]
      exact total_congr (fun o => by
        cases eqZ (g o) z with
        | false => rfl
        | true =>
          change totMass ws eqO f o * (nO o * (nO o + 1)) =
              totMass ws eqO f o * (nO o * nO o) + totMass ws eqO f o * nO o
          rw [Nat.mul_add (nO o) (nO o) 1, Nat.mul_one, Nat.mul_add]) obsVals
    apply add_right_cancel (totMass ws eqZ (fun w => g (f w)) z * (nZ z * nZ z))
    have hSq := hCellSq
    rw [hZExp, hOExp, hCellFirst]
    let A := total obsVals (fun o => cond (eqZ (g o) z) (totMass ws eqO f o * sqAbsDiff (nO o) (nZ (g o))) 0)
    let B := totMass ws eqZ (fun w => g (f w)) z * (nZ z * nZ z)
    let C := totMass ws eqZ (fun w => g (f w)) z * nZ z
    have hRegroup : (A + (B + C)) + B = (A + 2 * B) + C := by
      rw [Naturals.two_mul B]
      calc (A + (B + C)) + B
          = A + ((B + C) + B) := Nat.add_assoc A (B + C) B
        _ = A + ((B + B) + C) := by rw [Nat.add_right_comm B C B]
        _ = (A + (B + B)) + C := (Nat.add_assoc A (B + B) C).symm
    calc (A + (B + C)) + B
        = (A + 2 * B) + C := hRegroup
      _ = (total obsVals (fun o => cond (eqZ (g o) z) (totMass ws eqO f o * (nO o * nO o)) 0) + B) + C :=
          congrArg (· + C) hSq
      _ = (total obsVals (fun o => cond (eqZ (g o) z) (totMass ws eqO f o * (nO o * nO o)) 0) + C) + B := by
          rw [Nat.add_assoc, Nat.add_comm B C, ← Nat.add_assoc]
  have hLHS : 2 * total (Undecided.upto D) (fun k =>
        optVal ws obsVals eqO f Q k D - optVal ws zVals eqZ (fun w => g (f w)) Q k D) +
      2 * total (Undecided.upto D) (fun k => optVal ws zVals eqZ (fun w => g (f w)) Q k D) =
      total obsVals (fun o => totMass ws eqO f o * (nO o * (nO o + 1))) := by
    rw [← Nat.mul_add, hDiffOpt]
    exact fineSum obsVals (fun o ho => ⟨hnO_le o ho, hAlignO o ho⟩)
  rw [coarseSum] at hLHS
  exact add_right_cancel (total zVals (fun z => totMass ws eqZ (fun w => g (f w)) z * (nZ z * (nZ z + 1))))
    (hLHS.trans hMain.symm)

/-! ### Exact `ZETA` §8.3 `(0.6, 0.9) ↦ 0.75` Witness (`D = 2` vs `D = 4` vs `D = 20`) -/

def zetaRows : List ((Bool × Bool) × Nat) :=
  [((false, true), 6), ((false, false), 4), ((true, true), 9), ((true, false), 1)]

/-- **T2.3 (`zeta_8_3_fixed_act_vs_shifted_threshold`):**
With equiprobable fine records `r₁ = false` (`p = 6/10`) and `r₂ = true` (`p = 9/10`) coarsened to
`0.75` (`unitEq`), at threshold `1/2` (`(1, 2)`) acting is strictly optimal in both fine cells and
coarsening loses nothing (`10 = 10`), whereas at shifted threshold `3/4` (`(3, 4)`) fine value is
`6` vs. coarse value `0` (loss `6/80 = 3/40`) and over `D = 20`, `2 * ∑ L_k = 180` (`9/800`). -/
theorem zeta_8_3_witness :
    optVal zetaRows [()] unitEq (fun _ => ()) Prod.snd 1 2 = 10 ∧
    optVal zetaRows [false, true] boolEq Prod.fst Prod.snd 1 2 = 10 ∧
    optVal zetaRows [()] unitEq (fun _ => ()) Prod.snd 3 4 = 0 ∧
    optVal zetaRows [false, true] boolEq Prod.fst Prod.snd 3 4 = 6 ∧
    2 * total (Undecided.upto 20) (fun k =>
      optVal zetaRows [false, true] boolEq Prod.fst Prod.snd k 20 -
        optVal zetaRows [()] unitEq (fun _ => ()) Prod.snd k 20) = 180 := by
  have h1 : optVal zetaRows [()] unitEq (fun _ => ()) Prod.snd 1 2 = 10 := rfl
  have h2 : optVal zetaRows [false, true] boolEq Prod.fst Prod.snd 1 2 = 10 := rfl
  have h3 : optVal zetaRows [()] unitEq (fun _ => ()) Prod.snd 3 4 = 0 := rfl
  have h4 : optVal zetaRows [false, true] boolEq Prod.fst Prod.snd 3 4 = 6 := rfl
  have h5 : 2 * total (Undecided.upto 20) (fun k =>
      optVal zetaRows [false, true] boolEq Prod.fst Prod.snd k 20 -
        optVal zetaRows [()] unitEq (fun _ => ()) Prod.snd k 20) = 180 := by
    have hId := aligned_grid_brier_gap_identity zetaRows [false, true] [()]
      boolEq unitEq boolEq_true_iff unitEq_true_iff
      (.cons (fun _ mem => by cases mem with | head _ => exact fun h => Bool.noConfusion h | tail _ h => exact absurd h ListTests.not_mem_nil) (.cons (fun _ h => absurd h ListTests.not_mem_nil) .nil))
      (.cons (fun _ h => absurd h ListTests.not_mem_nil) .nil)
      Prod.fst (fun _ => ()) Prod.snd
      (fun row _ => by
        cases row with | mk p _ => cases p with | mk b _ => cases b <;> first | exact .head _ | exact .tail _ (.head _))
      (fun _ _ => .head _)
      20 (by decide)
      (fun b => if b then 18 else 12) (fun _ => 15)
      (fun b _ => by cases b <;> exact Nat.le_of_lt (by decide))
      (fun u _ => by cases u; exact Nat.le_of_lt (by decide : 15 < 20))
      (fun b _ => by cases b <;> rfl)
      (fun u _ => by cases u; rfl)
    exact hId.trans rfl
  exact ⟨h1, h2, h3, h4, h5⟩

/-! ## Part 2: Greedy Single-Entrant Screening Exclusion, Redundant-Copy Control, & Operational Separation -/

/-- Greedy single-entrant screen against baseline `obs₀`: admits candidate feature `obs_c` when some
threshold `(k, D)` yields strictly higher value than `obs₀` alone. -/
def GreedyMarginalAccepts {W Z C : Type}
    (ws : List (W × Nat)) (zVals : List Z) (zcVals : List (Z × C))
    (eqZ : Z → Z → Bool) (eqZC : Z × C → Z × C → Bool)
    (f₀ : W → Z) (fc : W → C) (Q : W → Bool) : Prop :=
  ∃ k D, 0 < D ∧ k ≤ D ∧
    optVal ws zVals eqZ f₀ Q k D <
      optVal ws zcVals eqZC (fun w => (f₀ w, fc w)) Q k D

/-- **T2.4 — Greedy Marginal Rejection Under Conditional Independence (`greedy_marginal_screen_zero_gain_of_cond_ratio`):**
Derived directly from `optionValue_eq_all_thresholds_iff_const_ratio` along `Prod.fst : Z × C → Z`:
whenever adding `fc` leaves conditional positive ratios equal inside every baseline fiber `z`,
`optVal (f₀, fc) k D = optVal f₀ k D` for ALL `(k, D)`, so greedy marginal screening rejects `fc`. -/
theorem greedy_marginal_screen_zero_gain_of_cond_ratio {W Z C : Type}
    (ws : List (W × Nat)) (zcVals : List (Z × C)) (zVals : List Z)
    (eqZC : Z × C → Z × C → Bool) (eqZ : Z → Z → Bool)
    (eqZC_iff : ∀ a b, eqZC a b = true ↔ a = b) (eqZ_iff : ∀ a b, eqZ a b = true ↔ a = b)
    (onceZC : List.Pairwise (fun a b => a ≠ b) zcVals)
    (onceZ : List.Pairwise (fun a b => a ≠ b) zVals)
    (f₀ : W → Z) (fc : W → C) (Q : W → Bool)
    (coversZC : ∀ row, row ∈ ws → (f₀ row.1, fc row.1) ∈ zcVals)
    (coversG : ∀ p, p ∈ zcVals → p.1 ∈ zVals)
    (hCondRatio : ∀ p₁ p₂, p₁ ∈ zcVals → p₂ ∈ zcVals → p₁.1 = p₂.1 →
      posMass ws eqZC (fun w => (f₀ w, fc w)) Q p₁ * totMass ws eqZC (fun w => (f₀ w, fc w)) p₂ =
        posMass ws eqZC (fun w => (f₀ w, fc w)) Q p₂ * totMass ws eqZC (fun w => (f₀ w, fc w)) p₁) :
    (∀ k D, 0 < D → k ≤ D →
      optVal ws zVals eqZ f₀ Q k D = optVal ws zcVals eqZC (fun w => (f₀ w, fc w)) Q k D) ∧
    ¬ GreedyMarginalAccepts ws zVals zcVals eqZ eqZC f₀ fc Q := by
  have hEq : ∀ k D, 0 < D → k ≤ D →
      optVal ws zVals eqZ f₀ Q k D = optVal ws zcVals eqZC (fun w => (f₀ w, fc w)) Q k D :=
    fun k D hD hk =>
      (optionValue_eq_all_thresholds_iff_const_ratio ws zcVals zVals eqZC eqZ eqZC_iff eqZ_iff
        onceZC onceZ (fun w => (f₀ w, fc w)) Prod.fst Q coversZC coversG).mpr hCondRatio k D hD hk
  refine ⟨hEq, fun ⟨k, D, hD, hk, hLt⟩ => ?_⟩
  rw [hEq k D hD hk] at hLt
  exact Nat.lt_irrefl _ hLt

def xorRows : List ((Bool × Bool) × Nat) :=
  [((false, false), 1), ((false, true), 1), ((true, false), 1), ((true, true), 1)]

def xorQ (w : Bool × Bool) : Bool :=
  EndogenousDetectionRace.exchange w.1 w.2

def allBoolPairs : List (Bool × Bool) :=
  [(false, false), (false, true), (true, false), (true, true)]

theorem allBoolPairs_pairwise : List.Pairwise (fun (a b : Bool × Bool) => a ≠ b) allBoolPairs := by
  refine .cons (fun _ m => ?_) (.cons (fun _ m => ?_) (.cons (fun _ m => ?_) (.cons (fun _ m => ?_) .nil)))
  · cases m with
    | head _ => exact fun h => Bool.noConfusion (congrArg Prod.snd h)
    | tail _ m =>
      cases m with
      | head _ => exact fun h => Bool.noConfusion (congrArg Prod.fst h)
      | tail _ m =>
        cases m with
        | head _ => exact fun h => Bool.noConfusion (congrArg Prod.fst h)
        | tail _ m => exact absurd m ListTests.not_mem_nil
  · cases m with
    | head _ => exact fun h => Bool.noConfusion (congrArg Prod.fst h)
    | tail _ m =>
      cases m with
      | head _ => exact fun h => Bool.noConfusion (congrArg Prod.fst h)
      | tail _ m => exact absurd m ListTests.not_mem_nil
  · cases m with
    | head _ => exact fun h => Bool.noConfusion (congrArg Prod.snd h)
    | tail _ m => exact absurd m ListTests.not_mem_nil
  · exact absurd m ListTests.not_mem_nil

theorem pairUnitBool_pairwise :
    List.Pairwise (fun (a b : Unit × Bool) => a ≠ b) [((), false), ((), true)] := by
  refine .cons (fun _ m => ?_) (.cons (fun _ m => ?_) .nil)
  · cases m with
    | head _ => exact fun h => Bool.noConfusion (congrArg Prod.snd h)
    | tail _ m => exact absurd m ListTests.not_mem_nil
  · exact absurd m ListTests.not_mem_nil

def unitBoolEq (a b : Unit × Bool) : Bool := boolEq a.2 b.2

theorem unitBoolEq_true_iff (a b : Unit × Bool) : unitBoolEq a b = true ↔ a = b := by
  cases a; cases b
  exact (boolEq_true_iff _ _).trans ⟨fun h => by subst h; rfl, fun h => congrArg Prod.snd h⟩

/-- **T2.5 — XOR Complementary Pair Beats Greedy Marginal Screen + Redundant Control (`xor_complementary_pair_and_redundant_control`):**
On uniform 4-world XOR (`Q := EndogenousDetectionRace.exchange`):
1. Both individual newcomers `A` (`Prod.fst`) and `B` (`Prod.snd`) fail greedy marginal screening
   at EVERY threshold `(k, D)` (`0` gain vs baseline);
2. Joint pair `(A, B)` earns exact gain `2 * natMin k (D - k)` for all `k ≤ D` (`> 0 ↔ 0 < k ∧ k < D`),
   with discrete aligned `D = 2` normalized gap `2 / (2 * 4 * 2^2)` → `2 * (1/2) = 1`, `1/8` continuous rate;
3. Redundant-copy control `(A, A)` keeping the EXACT SAME hazard `xorQ` earns `0` gain over
   both baseline and `A` alone (proved via `optionValue_eq_all_thresholds_iff_const_ratio`)! -/
theorem xor_complementary_pair_and_redundant_control :
    (∀ k D, 0 < D → k ≤ D →
      optVal xorRows [((), false), ((), true)] unitBoolEq (fun w => ((), w.1)) xorQ k D =
        optVal xorRows [()] unitEq (fun _ => ()) xorQ k D) ∧
    (∀ k D, 0 < D → k ≤ D →
      optVal xorRows [((), false), ((), true)] unitBoolEq (fun w => ((), w.2)) xorQ k D =
        optVal xorRows [()] unitEq (fun _ => ()) xorQ k D) ∧
    ¬ GreedyMarginalAccepts xorRows [()] [((), false), ((), true)] unitEq unitBoolEq
        (fun _ => ()) Prod.fst xorQ ∧
    ¬ GreedyMarginalAccepts xorRows [()] [((), false), ((), true)] unitEq unitBoolEq
        (fun _ => ()) Prod.snd xorQ ∧
    (∀ k D, k ≤ D →
      optVal xorRows allBoolPairs boolPairEq id xorQ k D -
        optVal xorRows [()] unitEq (fun _ => ()) xorQ k D =
        2 * CoreHelpers.natMin k (D - k)) ∧
    (∀ k D, 0 < k → k < D →
      optVal xorRows [()] unitEq (fun _ => ()) xorQ k D <
        optVal xorRows allBoolPairs boolPairEq id xorQ k D) ∧
    (total (Undecided.upto 2) (fun k =>
      optVal xorRows allBoolPairs boolPairEq id xorQ k 2 -
        optVal xorRows [()] unitEq (fun _ => ()) xorQ k 2) = 2) ∧
    (∀ k D, 0 < D → k ≤ D →
      optVal xorRows allBoolPairs boolPairEq (fun w => (w.1, w.1)) xorQ k D =
        optVal xorRows [((), false), ((), true)] unitBoolEq (fun w => ((), w.1)) xorQ k D) := by
  have hBaseA := greedy_marginal_screen_zero_gain_of_cond_ratio xorRows [((), false), ((), true)] [()]
    unitBoolEq unitEq unitBoolEq_true_iff unitEq_true_iff pairUnitBool_pairwise
    (.cons (fun _ h => absurd h ListTests.not_mem_nil) .nil)
    (fun _ => ()) Prod.fst xorQ
    (fun row _ => by cases row.1.1 <;> first | exact .head _ | exact .tail _ (.head _))
    (fun _ _ => .head _)
    (fun p₁ p₂ hp₁ hp₂ _ => by
      cases hp₁ with
      | head _ =>
        cases hp₂ with
        | head _ => rfl
        | tail _ h2 =>
          cases h2 with
          | head _ => rfl
          | tail _ h3 => exact absurd h3 ListTests.not_mem_nil
      | tail _ h1 =>
        cases h1 with
        | head _ =>
          cases hp₂ with
          | head _ => rfl
          | tail _ h2 =>
            cases h2 with
            | head _ => rfl
            | tail _ h3 => exact absurd h3 ListTests.not_mem_nil
        | tail _ h3 => exact absurd h3 ListTests.not_mem_nil)
  have hBaseB := greedy_marginal_screen_zero_gain_of_cond_ratio xorRows [((), false), ((), true)] [()]
    unitBoolEq unitEq unitBoolEq_true_iff unitEq_true_iff pairUnitBool_pairwise
    (.cons (fun _ h => absurd h ListTests.not_mem_nil) .nil)
    (fun _ => ()) Prod.snd xorQ
    (fun row _ => by cases row.1.2 <;> first | exact .head _ | exact .tail _ (.head _))
    (fun _ _ => .head _)
    (fun p₁ p₂ hp₁ hp₂ _ => by
      cases hp₁ with
      | head _ =>
        cases hp₂ with
        | head _ => rfl
        | tail _ h2 =>
          cases h2 with
          | head _ => rfl
          | tail _ h3 => exact absurd h3 ListTests.not_mem_nil
      | tail _ h1 =>
        cases h1 with
        | head _ =>
          cases hp₂ with
          | head _ => rfl
          | tail _ h2 =>
            cases h2 with
            | head _ => rfl
            | tail _ h3 => exact absurd h3 ListTests.not_mem_nil
        | tail _ h3 => exact absurd h3 ListTests.not_mem_nil)
  have hJointFormula : ∀ k D, k ≤ D →
      optVal xorRows allBoolPairs boolPairEq id xorQ k D -
        optVal xorRows [()] unitEq (fun _ => ()) xorQ k D =
        2 * CoreHelpers.natMin k (D - k) := by
    intro k D hkD
    have hFine : optVal xorRows allBoolPairs boolPairEq id xorQ k D = 2 * (D - k) := by
      show ((D * 0 - k * 1) + ((D * 1 - k * 1) + ((D * 1 - k * 1) + ((D * 0 - k * 1) + 0)))) = 2 * (D - k)
      rw [Nat.mul_zero, Nat.mul_one, Nat.zero_sub, Nat.zero_add, Nat.add_zero]
      have hSub : D * 1 - k = D - k := by rw [Nat.mul_one]
      rw [hSub, Naturals.two_mul (D - k)]
    have hCoarse : optVal xorRows [()] unitEq (fun _ => ()) xorQ k D = 2 * D - 4 * k := by
      show (D * 2 - k * 4) + 0 = 2 * D - 4 * k
      rw [Nat.add_zero, Nat.mul_comm D 2, Nat.mul_comm k 4]
    rw [hFine, hCoarse]
    cases Nat.le_or_ge (2 * k) D with
    | inl h2kD =>
      have hMin : CoreHelpers.natMin k (D - k) = k :=
        CoreHelpers.natMin_eq_left (Naturals.le_sub_of_add_le (Naturals.two_mul k ▸ h2kD))
      rw [hMin]
      have h4k2D : 4 * k ≤ 2 * D := by
        have h1 : 2 * (2 * k) ≤ 2 * D := Nat.mul_le_mul_left 2 h2kD
        rw [← mul_assoc_nat 2 2 k] at h1
        exact h1
      have hEq1 : 2 * D - 2 * k - (2 * D - 4 * k) = 2 * k := by
        have h2k_le_4k : 2 * k ≤ 4 * k := Nat.mul_le_mul_right k (by decide : 2 ≤ 4)
        have hSub := CoreHelpers.sub_sub_mid h4k2D h2k_le_4k
        rw [← mul_sub_right_nat 4 2 k] at hSub
        exact hSub
      rw [mul_sub_left_nat 2 D k, hEq1]
    | inr hD2k =>
      have hMin : CoreHelpers.natMin k (D - k) = D - k :=
        CoreHelpers.natMin_eq_right (Naturals.sub_le_of_le_add ((Naturals.two_mul k).symm ▸ hD2k))
      rw [hMin]
      have h2D4k : 2 * D ≤ 4 * k := by
        have h1 : 2 * D ≤ 2 * (2 * k) := Nat.mul_le_mul_left 2 hD2k
        rw [← mul_assoc_nat 2 2 k] at h1
        exact h1
      rw [sub_eq_zero_of_le h2D4k, Nat.sub_zero]
  have hJointPos : ∀ k D, 0 < k → k < D →
      optVal xorRows [()] unitEq (fun _ => ()) xorQ k D <
        optVal xorRows allBoolPairs boolPairEq id xorQ k D := by
    intro k D hkPos hkD
    have hLe := coarse_graining_optionValue_le xorRows allBoolPairs [()] boolPairEq unitEq
      boolPairEq_true_iff unitEq_true_iff allBoolPairs_pairwise
      (.cons (fun _ h => absurd h ListTests.not_mem_nil) .nil)
      id (fun _ => ()) xorQ
      (fun ⟨⟨a, b⟩, _⟩ _ => by cases a <;> cases b <;> first | exact .head _ | exact .tail _ (.head _) | exact .tail _ (.tail _ (.head _)) | exact .tail _ (.tail _ (.tail _ (.head _))))
      (fun _ _ => .head _) k D
    have hGap := hJointFormula k D (Nat.le_of_lt hkD)
    have hMinPos : 0 < 2 * CoreHelpers.natMin k (D - k) := by
      have hDk : 0 < D - k := Naturals.le_sub_of_add_le hkD
      exact Nat.mul_pos (by decide : 0 < 2) (CoreHelpers.le_natMin hkPos hDk)
    rw [← hGap] at hMinPos
    have hSum : optVal xorRows [()] unitEq (fun _ => ()) xorQ k D <
        optVal xorRows allBoolPairs boolPairEq id xorQ k D := by
      apply Nat.lt_of_lt_of_le _ (Nat.le_of_eq (Naturals.sub_add_cancel hLe))
      exact Nat.lt_add_of_pos_left hMinPos
    exact hSum
  have hRedundant : ∀ k D, 0 < D → k ≤ D →
      optVal xorRows allBoolPairs boolPairEq (fun w => (w.1, w.1)) xorQ k D =
        optVal xorRows [((), false), ((), true)] unitBoolEq (fun w => ((), w.1)) xorQ k D := by
    intro k D hD hk
    -- Coarse-graining `(b₁, b₂) ↦ ((), b₁)` along `allBoolPairs` from `(fun p => ((), p.1))`
    -- yields equality with `(fun w => ((), w.1))`, while on `(w.1, w.1)` only diagonal cells have mass!
    have hDiag : ∀ o₁ o₂, o₁ ∈ allBoolPairs → o₂ ∈ allBoolPairs → ((), o₁.1) = ((), o₂.1) →
        posMass xorRows boolPairEq (fun w => (w.1, w.1)) xorQ o₁ *
          totMass xorRows boolPairEq (fun w => (w.1, w.1)) o₂ =
        posMass xorRows boolPairEq (fun w => (w.1, w.1)) xorQ o₂ *
          totMass xorRows boolPairEq (fun w => (w.1, w.1)) o₁ := by
      intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ _ _ hPair
      have hFst : a₁ = a₂ := congrArg Prod.snd hPair
      cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;> first | exact rfl | exact absurd hFst (fun h => Bool.noConfusion h)
    have hEq := (optionValue_eq_all_thresholds_iff_const_ratio xorRows allBoolPairs [((), false), ((), true)]
      boolPairEq unitBoolEq boolPairEq_true_iff unitBoolEq_true_iff allBoolPairs_pairwise pairUnitBool_pairwise
      (fun w => (w.1, w.1)) (fun p => ((), p.1)) xorQ
      (fun ⟨⟨a, _⟩, _⟩ _ => by cases a <;> first | exact .head _ | exact .tail _ (.tail _ (.tail _ (.head _))))
      (fun ⟨a, _⟩ _ => by cases a <;> first | exact .head _ | exact .tail _ (.head _))).mpr hDiag k D hD hk
    exact hEq.symm
  exact ⟨fun k D hD hk => (hBaseA.1 k D hD hk).symm, fun k D hD hk => (hBaseB.1 k D hD hk).symm,
    hBaseA.2, hBaseB.2, hJointFormula, hJointPos, by decide, hRedundant⟩

/-! ### Operational Two-Phase Deadline Separation + `EndogenousDetectionRace` Part B Join -/

inductive XorPhase where
  | obs
  | viable
  | failed

def screenView (w : Bool × Bool) (admA admB : Bool) : Option Bool × Option Bool :=
  (cond admA (some w.1) none, cond admB (some w.2) none)

/-- Closed-loop two-phase deadline process over `Bool × Bool`: any controller `policy` reads ONLY
`screenView w admA admB`, guesses `Q = exchange w.1 w.2`, and stays in `.viable` iff correct. -/
def xorClosedProc (admA admB : Bool) (policy : Option Bool × Option Bool → Bool) (w : Bool × Bool) :
    Process XorPhase Unit where
  step st _ st' :=
    match st with
    | .obs => st' = cond (boolEq (policy (screenView w admA admB)) (xorQ w)) .viable .failed
    | .viable => st' = .viable
    | .failed => st' = .failed

def xorDeadlineGuard : XorPhase → Prop
  | .obs => True
  | .viable => True
  | .failed => False

def greedyScreenPassA : Bool :=
  Nat.blt (optVal xorRows [()] unitEq (fun _ => ()) xorQ 1 2)
    (optVal xorRows [((), false), ((), true)] unitBoolEq (fun w => ((), w.1)) xorQ 1 2)

def greedyScreenPassB : Bool :=
  Nat.blt (optVal xorRows [()] unitEq (fun _ => ()) xorQ 1 2)
    (optVal xorRows [((), false), ((), true)] unitBoolEq (fun w => ((), w.2)) xorQ 1 2)

def pairScreenPass : Bool :=
  Nat.blt (optVal xorRows [()] unitEq (fun _ => ()) xorQ 1 2)
    (optVal xorRows allBoolPairs boolPairEq id xorQ 1 2)

def exchangeDecodePolicy : Option Bool × Option Bool → Bool
  | (some a, some b) => EndogenousDetectionRace.exchange a b
  | (some _, none) => false
  | (none, some _) => false
  | (none, none) => false

theorem xor_viable_kernel (admA admB : Bool) (policy : Option Bool × Option Bool → Bool) (w : Bool × Bool) :
    Viability.Kernel (xorClosedProc admA admB policy w) xorDeadlineGuard .viable := by
  intro t ⟨plan, tr⟩
  have stay : ∀ k : XorPhase, k = .viable → ∀ xs u, Trace (xorClosedProc admA admB policy w) k xs u →
      u = .viable := by
    intro k hk xs
    induction xs generalizing k with
    | nil =>
      intro u tr0
      cases tr0 with | nil _ => exact hk
    | cons a as ih =>
      intro u tr1
      cases tr1 with
      | cons hstep htail =>
        subst hk
        have hm : _ = XorPhase.viable := hstep
        exact ih _ hm u htail
  have ht : t = .viable := stay .viable rfl plan t tr
  rw [ht]
  trivial

theorem xor_operational_deadline_separation :
    greedyScreenPassA = false ∧
    greedyScreenPassB = false ∧
    pairScreenPass = true ∧
    (∀ policy : Option Bool × Option Bool → Bool,
      ∃ w : Bool × Bool,
        ¬ Viability.Kernel (xorClosedProc greedyScreenPassA greedyScreenPassB policy w)
            xorDeadlineGuard .obs) ∧
    (∀ w : Bool × Bool,
      Viability.Kernel (xorClosedProc pairScreenPass pairScreenPass exchangeDecodePolicy w)
        xorDeadlineGuard .obs) ∧
    (∀ (S_A S_B : Type) (L_A : EndogenousEmergence.UnguidedLoop S_A Bool EndogenousEmergence.EmergenceAct)
      (L_B : EndogenousEmergence.UnguidedLoop S_B Bool EndogenousEmergence.EmergenceAct)
      (dD dS : Nat → Bool) (T : Nat) (alarmA : S_A → Bool) (alarmB : S_B → Bool),
      ¬ ((∀ θ, alarmA (EndogenousDetectionRace.feed L_A (EndogenousDetectionRace.viewA θ) T) = true) ∧
         (∀ θ, alarmA (EndogenousDetectionRace.feed L_A (EndogenousDetectionRace.viewA θ) T) = false)) ∧
      ¬ ((∀ θ, alarmB (EndogenousDetectionRace.feed L_B (EndogenousDetectionRace.viewB dD θ) T) = true) ∧
         (∀ θ, alarmB (EndogenousDetectionRace.feed L_B (EndogenousDetectionRace.viewB dS θ) T) = false))) ∧
    (∀ (dD dS : Nat → Bool), dD 0 = false → dD 1 = true → (∀ t, dS t = false) → ∀ θ : Nat → Bool,
      ∀ k, RuleCapture.CarrierCounts.disfavours ((EndogenousDetectionRace.markCourse
          (EndogenousDetectionRace.feedStep EndogenousDetectionRace.exchangeLoop
            (fun j => (EndogenousDetectionRace.viewA θ j, EndogenousDetectionRace.viewB dD θ j)))
          (fun b => b.2) RuleCapture.CarrierCounts.hi RuleCapture.Second.oneToOne
          RuleCapture.CarrierCounts.lo (fun _ => true)
          ((EndogenousDetectionRace.s20, (0, false)), RuleCapture.CarrierCounts.hi) (3 + k)).2)) := by
  refine ⟨rfl, rfl, rfl, fun policy => ?_, fun w => ?_, fun S_A S_B L_A L_B dD dS T alarmA alarmB => ?_,
    fun dD dS hd0 hd1 hsafe θ k => ?_⟩
  · cases hg : policy (none, none) with
    | false =>
      refine ⟨(false, true), fun hKern => ?_⟩
      have hStep : (xorClosedProc false false policy (false, true)).step .obs () .failed := by
        show XorPhase.failed = cond (boolEq (policy (none, none)) true) .viable .failed
        rw [hg]
        rfl
      exact hKern .failed (Reach.of_step hStep)
    | true =>
      refine ⟨(false, false), fun hKern => ?_⟩
      have hStep : (xorClosedProc false false policy (false, false)).step .obs () .failed := by
        show XorPhase.failed = cond (boolEq (policy (none, none)) false) .viable .failed
        rw [hg]
        rfl
      exact hKern .failed (Reach.of_step hStep)
  · intro st ⟨plan, tr⟩
    cases plan with
    | nil =>
      cases tr with
      | nil _ => trivial
    | cons u rest =>
      cases tr with
      | cons hstep htail =>
        have hMatch : exchangeDecodePolicy (screenView w true true) = xorQ w := by
          cases w with | mk b₁ b₂ => cases b₁ <;> cases b₂ <;> rfl
        have hb : boolEq (exchangeDecodePolicy (screenView w true true)) (xorQ w) = true :=
          (boolEq_true_iff _ _).mpr hMatch
        have hs : _ = cond (boolEq (exchangeDecodePolicy (screenView w true true)) (xorQ w))
            XorPhase.viable XorPhase.failed := hstep
        rw [hb] at hs
        have hSt1 : _ = XorPhase.viable := hs
        have hKernV := xor_viable_kernel true true exchangeDecodePolicy w
        exact hKernV st ⟨rest, hSt1 ▸ htail⟩
  · have hImp := EndogenousDetectionRace.split_marginal_impossibility L_A L_B dD dS T
    exact ⟨hImp.2.2.1 alarmA, hImp.2.2.2 alarmB⟩
  · exact ((EndogenousDetectionRace.split_exchange_turns dD dS hd0 hd1 hsafe θ).2.1 k).1

/-! ## Part 3: Sharp `B / M` Handoff Bound, Encoder `FiberViabilitySplit`, Tightness, & `B = 30` Protocols -/

/-- Exact number of safe requests `q ≤ r` rejected by `allow (enc r) q`. -/
def handoffLoss (enc : Nat → Nat) (allow : Nat → Nat → Bool) (r : Nat) : Nat :=
  total (Undecided.upto (r + 1)) (fun q => cond (allow (enc r) q) 0 1)

/-- Handoff safety specification: for every valid remainder `r ≤ B`, every allowed request `q` obeys `q ≤ r`. -/
def SafeHandoff (B : Nat) (enc : Nat → Nat) (allow : Nat → Nat → Bool) : Prop :=
  ∀ r q, r ≤ B → allow (enc r) q = true → q ≤ r

/-- Identity linking ceiling minus one to floor division (`⌈(B+1)/M⌉ - 1 = B / M`). -/
theorem ceil_div_sub_one_eq_div (B M : Nat) (hM : 0 < M) :
    (B + 1 + M - 1) / M - 1 = B / M := by
  have hNum : B + 1 + M - 1 = B + M := by
    have eq1 : B + 1 + M = (B + M) + 1 := Nat.add_right_comm B 1 M
    rw [eq1, Naturals.add_sub_cancel (B + M) 1]
  rw [hNum, CoreHelpers.div_add_self M hM B, Naturals.add_sub_cancel (B / M) 1]

/-- Descending integer list `(base + len), ..., (base + 1)` over `(base, base + len]`. -/
def descRange (base : Nat) : Nat → List Nat
  | 0 => []
  | len + 1 => (base + len + 1) :: descRange base len

/-- Constructive linear search over `(base, base + len]` for any request allowed by `allow m`. -/
def findAllowed? (allow : Nat → Nat → Bool) (m base : Nat) : Nat → Option Nat
  | 0 => none
  | len + 1 =>
    match allow m (base + len + 1) with
    | true => some (base + len + 1)
    | false => findAllowed? allow m base len

theorem descRange_total_le_upto (f : Nat → Nat) (base : Nat) :
    ∀ len : Nat, total (descRange base len) f ≤ total (Undecided.upto (base + len + 1)) f
  | 0 => Nat.zero_le _
  | len + 1 => by
    show f (base + len + 1) + total (descRange base len) f ≤
      f (base + len + 1) + total (Undecided.upto (base + len + 1)) f
    exact Nat.add_le_add_left (descRange_total_le_upto f base len) _

theorem findAllowed_some_spec {allow : Nat → Nat → Bool} {m base : Nat} :
    ∀ {len q : Nat}, findAllowed? allow m base len = some q →
      base < q ∧ q ≤ base + len ∧ allow m q = true
  | 0, _, h => by cases h
  | len + 1, q, h => by
    cases hA : allow m (base + len + 1) with
    | true =>
      have h' : (match allow m (base + len + 1) with
          | true => some (base + len + 1)
          | false => findAllowed? allow m base len) = some q := h
      rw [hA] at h'
      cases h'
      exact ⟨Nat.lt_succ_of_le (Nat.le_add_right base len), Nat.le_refl _, hA⟩
    | false =>
      have h' : (match allow m (base + len + 1) with
          | true => some (base + len + 1)
          | false => findAllowed? allow m base len) = some q := h
      rw [hA] at h'
      have hRec := findAllowed_some_spec h'
      exact ⟨hRec.1, Nat.le_succ_of_le hRec.2.1, hRec.2.2⟩

theorem findAllowed_none_count {allow : Nat → Nat → Bool} {m base : Nat} :
    ∀ {len : Nat}, findAllowed? allow m base len = none →
      total (descRange base len) (fun q => cond (allow m q) 0 1) = len
  | 0, _ => rfl
  | len + 1, h => by
    cases hA : allow m (base + len + 1) with
    | true =>
      have h' : (match allow m (base + len + 1) with
          | true => some (base + len + 1)
          | false => findAllowed? allow m base len) = none := h
      rw [hA] at h'
      cases h'
    | false =>
      have h' : (match allow m (base + len + 1) with
          | true => some (base + len + 1)
          | false => findAllowed? allow m base len) = none := h
      rw [hA] at h'
      show (cond (allow m (base + len + 1)) 0 1) + total (descRange base len) _ = len + 1
      rw [hA, findAllowed_none_count h']
      exact Nat.add_comm 1 len

/-- Shared constructive pigeonhole collision along multiples `0, H, 2H, ..., M*H` (`H = B / M > 0`). -/
theorem handoff_spaced_collision {B M : Nat} (hM : 0 < M) (hPos : 0 < B / M)
    (enc : Nat → Nat) (hEnc : ∀ r, r ≤ B → enc r < M) :
    ∃ r₀ r₁ : Nat, r₀ < r₁ ∧ r₁ ≤ B ∧ B / M ≤ r₁ - r₀ ∧ enc r₀ = enc r₁ := by
  let H := B / M
  have hDecomp := (CoreHelpers.div_mod_decomp hM B).1
  have hMHLe : M * H ≤ B := by
    rw [Nat.mul_comm M H]
    exact Nat.le_trans (Nat.le_add_right (H * M) (B % M)) (Nat.le_of_eq hDecomp.symm)
  have hRevisit := Becoming.revisits_within (Undecided.upto M) (fun i => enc (i * H))
    (fun i hi => by
      have hiB : i * H ≤ B := Nat.le_trans (Nat.mul_le_mul_right H (Undecided.upto_length M ▸ hi)) hMHLe
      exact Undecided.mem_upto (hEnc (i * H) hiB))
  obtain ⟨i, j, hij, hjLen, hSame⟩ := hRevisit
  have hjM : j ≤ M := Undecided.upto_length M ▸ hjLen
  have hr₁B : j * H ≤ B := Nat.le_trans (Nat.mul_le_mul_right H hjM) hMHLe
  have hij_sub : 1 ≤ j - i := Naturals.le_sub_of_add_le hij
  have hH_le_sub : H ≤ j * H - i * H := by
    rw [← mul_sub_right_nat j i H]
    exact Nat.le_trans (Nat.le_of_eq (Nat.one_mul H).symm) (Nat.mul_le_mul_right H hij_sub)
  have hr₀_lt_r₁ : i * H < j * H := Nat.mul_lt_mul_of_pos_right hij hPos
  exact ⟨i * H, j * H, hr₀_lt_r₁, hr₁B, hH_le_sub, hSame⟩

/-- **T2.6a — Constructive Spaced-Collision Handoff Safety-or-Loss Disjunction (`handoff_safety_or_loss_constructive`):**
For ANY `B`, ANY `M > 0`, ANY encoder into `< M`, and ANY arbitrary (not necessarily monotone)
decoder `allow : Nat → Nat → Bool`, either `allow` constructively admits an unsafe request `q > r₀`
at some colliding `r₀ ≤ B`, or some `r₁ ≤ B` loses at least `B / M` genuinely safe requests `q ≤ r₁`. -/
theorem handoff_safety_or_loss_constructive (B M : Nat) (hM : 0 < M)
    (enc : Nat → Nat) (hEnc : ∀ r, r ≤ B → enc r < M)
    (allow : Nat → Nat → Bool) :
    (∃ r, r ≤ B ∧ ∃ q, r < q ∧ allow (enc r) q = true) ∨
    (∃ r, r ≤ B ∧ B / M ≤ handoffLoss enc allow r) := by
  let H := B / M
  cases Nat.lt_or_ge 0 H with
  | inr hz =>
    have hZ : B / M = 0 := Nat.eq_zero_of_le_zero hz
    exact Or.inr ⟨0, Nat.zero_le B, by rw [hZ]; exact Nat.zero_le _⟩
  | inl hPos =>
    obtain ⟨r₀, r₁, hr₀_lt_r₁, hr₁B, hH_le_diff, hSame⟩ :=
      handoff_spaced_collision hM hPos enc hEnc
    have hr₀B : r₀ ≤ B := Nat.le_trans (Nat.le_of_lt hr₀_lt_r₁) hr₁B
    let d := r₁ - r₀
    have hd_sum : r₀ + d = r₁ := Naturals.add_sub_of_le (Nat.le_of_lt hr₀_lt_r₁)
    cases hScan : findAllowed? allow (enc r₀) r₀ d with
    | some q =>
      have hSpec := findAllowed_some_spec hScan
      exact Or.inl ⟨r₀, hr₀B, q, hSpec.1, hSpec.2.2⟩
    | none =>
      have hCount := findAllowed_none_count hScan
      have hLeLoss : d ≤ handoffLoss enc allow r₁ := by
        rw [← hCount]
        have hRange0 := descRange_total_le_upto (fun q => cond (allow (enc r₁) q) 0 1) r₀ d
        have hUptoEq : total (Undecided.upto (r₀ + d + 1)) (fun q => cond (allow (enc r₁) q) 0 1) =
            handoffLoss enc allow r₁ :=
          congrArg (fun n => total (Undecided.upto (n + 1)) (fun q => cond (allow (enc r₁) q) 0 1)) hd_sum
        have hRewrite : total (descRange r₀ d) (fun q => cond (allow (enc r₀) q) 0 1) =
            total (descRange r₀ d) (fun q => cond (allow (enc r₁) q) 0 1) :=
          total_congr (fun q => congrArg (fun m => cond (allow m q) 0 1) hSame) (descRange r₀ d)
        exact Nat.le_trans (Nat.le_of_eq hRewrite) (Nat.le_trans hRange0 (Nat.le_of_eq hUptoEq))
      exact Or.inr ⟨r₁, hr₁B, Nat.le_trans hH_le_diff hLeLoss⟩

/-- **T2.6b — Handoff Lower Bound (`handoff_safe_implies_loss_ge_div`):**
Any `SafeHandoff` decoder over an `M`-codeword encoder necessarily drops at least `B / M =
(B + 1 + M - 1) / M - 1` genuinely safe requests at some valid remainder `r ≤ B`. -/
theorem handoff_safe_implies_loss_ge_div (B M : Nat) (hM : 0 < M)
    (enc : Nat → Nat) (hEnc : ∀ r, r ≤ B → enc r < M)
    (allow : Nat → Nat → Bool) (hSafe : SafeHandoff B enc allow) :
    (∃ r, r ≤ B ∧ B / M ≤ handoffLoss enc allow r) ∧
    (∃ r, r ≤ B ∧ (B + 1 + M - 1) / M - 1 ≤ handoffLoss enc allow r) := by
  have hDisj := handoff_safety_or_loss_constructive B M hM enc hEnc allow
  have hRes : ∃ r, r ≤ B ∧ B / M ≤ handoffLoss enc allow r :=
    hDisj.elim
      (fun ⟨r, hr, q, hgt, hallow⟩ => absurd (hSafe r q hr hallow) (Nat.not_le_of_gt hgt))
      id
  refine ⟨hRes, ?_⟩
  rw [ceil_div_sub_one_eq_div B M hM]
  exact hRes

/-- **T2.6c — Encoder `FiberViabilitySplit` (`handoff_encoder_fiberViabilitySplit`):**
Whenever `0 < M ≤ B` (i.e. `M < B + 1`), the projection `(r, q) ↦ (enc r, q)` itself admits an
`OplaxHistory.FiberViabilitySplit` over `ValidReq B (r, q) := r ≤ B ∧ q ≤ r` independently of the
decoder, calling `OplaxHistory.fiberSplit_refutes_macro_viability_soundness` to refute any sound
and complete encoded decoder. -/
theorem handoff_encoder_fiberViabilitySplit (B M : Nat) (hM : 0 < M) (hSmall : M ≤ B)
    (enc : Nat → Nat) (hEnc : ∀ r, r ≤ B → enc r < M) :
    (OplaxHistory.FiberViabilitySplit (fun p : Nat × Nat => (enc p.1, p.2))
      (fun p => p.1 ≤ B ∧ p.2 ≤ p.1)) ∧
    (∀ allow : Nat → Nat → Bool,
      ¬ ((∀ p : Nat × Nat, (p.1 ≤ B ∧ p.2 ≤ p.1) → allow (enc p.1) p.2 = true) ∧
         (∀ p : Nat × Nat, allow (enc p.1) p.2 = true → (p.1 ≤ B ∧ p.2 ≤ p.1)))) := by
  have hPos : 0 < B / M := by
    cases Nat.lt_or_ge 0 (B / M) with
    | inl p => exact p
    | inr z =>
      have hz : B / M = 0 := Nat.eq_zero_of_le_zero z
      have hDecomp := (CoreHelpers.div_mod_decomp hM B).1
      have hRem := (CoreHelpers.div_mod_decomp hM B).2
      rw [hz, Nat.zero_mul, Nat.zero_add] at hDecomp
      rw [hDecomp] at hSmall
      exact absurd hSmall (Nat.not_le_of_gt hRem)
  obtain ⟨r₀, r₁, hr₀_lt_r₁, hr₁B, _, hSame⟩ := handoff_spaced_collision hM hPos enc hEnc
  have hSplit : OplaxHistory.FiberViabilitySplit (fun p : Nat × Nat => (enc p.1, p.2))
      (fun p => p.1 ≤ B ∧ p.2 ≤ p.1) :=
    ⟨(r₁, r₁), (r₀, r₁), by show (enc r₁, r₁) = (enc r₀, r₁); rw [hSame],
      ⟨hr₁B, Nat.le_refl r₁⟩, fun h => Nat.not_le_of_gt hr₀_lt_r₁ h.2⟩
  refine ⟨hSplit, fun allow => ?_⟩
  exact OplaxHistory.fiberSplit_refutes_macro_viability_soundness hSplit
    (fun m => allow m.1 m.2 = true)

theorem lt_of_mem_upto : ∀ {n i : Nat}, i ∈ Undecided.upto n → i < n
  | _ + 1, _, .head _ => Nat.lt_succ_self _
  | _ + 1, _, .tail _ mem => Nat.lt_succ_of_lt (lt_of_mem_upto mem)

/-- **T2.7 — Tightness of `B / M` Bound (`handoff_loss_tight`):**
Balanced contiguous binning (`L := B / M + 1`, `encOpt r := r / L`, `allowOpt m q := natLeBool q (m * L)`)
stays within `< M`, obeys `SafeHandoff`, loses `r % L ≤ B / M` at every `r ≤ B`, and attains `B / M`
at `r = B / M`. -/
theorem handoff_loss_tight (B M : Nat) (hM : 0 < M) :
    let L := B / M + 1
    let encOpt : Nat → Nat := fun r => r / L
    let allowOpt : Nat → Nat → Bool := fun m q => natLeBool q (m * L)
    (∀ r, r ≤ B → encOpt r < M) ∧
    SafeHandoff B encOpt allowOpt ∧
    (∀ r, r ≤ B → handoffLoss encOpt allowOpt r = r % L ∧ handoffLoss encOpt allowOpt r ≤ B / M) ∧
    (B / M ≤ B ∧ handoffLoss encOpt allowOpt (B / M) = B / M) := by
  intro L encOpt allowOpt
  have hLPos : 0 < L := Nat.succ_pos (B / M)
  have hB_lt_ML : B < M * L := by
    have hDecomp := (CoreHelpers.div_mod_decomp hM B).1
    have hRem := (CoreHelpers.div_mod_decomp hM B).2
    have hL : (B / M) * M + M = M * L := by
      rw [Nat.mul_comm (B / M) M, ← Nat.mul_succ M (B / M)]
    calc B = (B / M) * M + B % M := hDecomp
      _ < (B / M) * M + M := Nat.add_lt_add_left hRem ((B / M) * M)
      _ = M * L := hL
  have hEncBound : ∀ r, r ≤ B → encOpt r < M := by
    intro r hr
    cases Nat.lt_or_ge (r / L) M with
    | inl lt => exact lt
    | inr ge =>
      have hMul : M * L ≤ (r / L) * L := Nat.mul_le_mul_right L ge
      have hDecompR := (CoreHelpers.div_mod_decomp hLPos r).1
      have hrLe : (r / L) * L ≤ r := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq hDecompR.symm)
      have hContra : M * L ≤ B := Nat.le_trans hMul (Nat.le_trans hrLe hr)
      exact absurd hContra (Nat.not_le_of_gt hB_lt_ML)
  have hSafe : SafeHandoff B encOpt allowOpt := by
    intro r q _ hAllow
    have hq : q ≤ (r / L) * L := (natLeBool_true_iff q ((r / L) * L)).mp hAllow
    have hDecompR := (CoreHelpers.div_mod_decomp hLPos r).1
    exact Nat.le_trans hq (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq hDecompR.symm))
  have hLossExact : ∀ r, handoffLoss encOpt allowOpt r = r % L := by
    intro r
    have hCountPrefix : ∀ b k : Nat,
        total (Undecided.upto (b + k + 1)) (fun q => cond (natLeBool q b) 0 1) = k := by
      intro b k
      induction k with
      | zero =>
        have hZero : total (Undecided.upto (b + 1)) (fun q => cond (natLeBool q b) 0 1) = 0 :=
          total_eq_zero (fun q hq => by
            have hqLe : q ≤ b := Nat.le_of_lt_succ (lt_of_mem_upto hq)
            rw [(natLeBool_true_iff q b).mpr hqLe]
            rfl)
        exact hZero
      | succ k ih =>
        have hLt : b < b + k + 1 := Nat.lt_succ_of_le (Nat.le_add_right b k)
        have hF : natLeBool (b + k + 1) b = false := (natLeBool_false_iff _ _).mpr hLt
        show (cond (natLeBool (b + k + 1) b) 0 1) +
            total (Undecided.upto (b + k + 1)) (fun q => cond (natLeBool q b) 0 1) = k + 1
        rw [hF, ih]
        exact Nat.add_comm 1 k
    have hDecompR := (CoreHelpers.div_mod_decomp hLPos r).1
    calc handoffLoss encOpt allowOpt r
        = total (Undecided.upto ((r / L) * L + r % L + 1)) (fun q => cond (natLeBool q ((r / L) * L)) 0 1) := by
            rw [← hDecompR]; rfl
      _ = r % L := hCountPrefix ((r / L) * L) (r % L)
  have hDivLe : B / M ≤ B := by
    have hDecomp := (CoreHelpers.div_mod_decomp hM B).1
    have h1 : B / M * 1 ≤ B / M * M := Nat.mul_le_mul_left (B / M) hM
    rw [Nat.mul_one] at h1
    exact Nat.le_trans h1 (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq hDecomp.symm))
  have hModLe : ∀ r, r % L ≤ B / M := fun r =>
    Nat.le_of_lt_succ ((CoreHelpers.div_mod_decomp hLPos r).2)
  have hAttain : handoffLoss encOpt allowOpt (B / M) = B / M := by
    rw [hLossExact (B / M)]
    exact CoreHelpers.mod_eq_self_of_lt hLPos (Nat.lt_succ_self (B / M))
  exact ⟨hEncBound, hSafe, fun r _ => ⟨hLossExact r, (hLossExact r).symm ▸ hModLe r⟩, hDivLe, hAttain⟩

/-! ### `B = 30` Scalar Remainder vs Three-Way Split Protocols (`ZETA` §8.2) -/

/-- **Scalar Pre-Proposal Handoff at `B = 30` (`scalar_30_4bit_vs_5bit`):**
- `4` bits (`M = 16`): every `SafeHandoff` encoder drops `≥ 1` safe request, and optimal binning drops `1`;
- `5` bits (`M = 32`): identity encoder retains `0` loss across all remainders `0..30`. -/
theorem scalar_30_4bit_vs_5bit :
    (∀ (enc : Nat → Nat) (allow : Nat → Nat → Bool),
      (∀ r, r ≤ 30 → enc r < 16) → SafeHandoff 30 enc allow →
        ∃ r, r ≤ 30 ∧ 1 ≤ handoffLoss enc allow r) ∧
    ((∀ r, r ≤ 30 → (r / 2) < 16) ∧
      SafeHandoff 30 (fun r => r / 2) (fun m q => natLeBool q (m * 2)) ∧
      (∀ r, r ≤ 30 → handoffLoss (fun r => r / 2) (fun m q => natLeBool q (m * 2)) r ≤ 1) ∧
      handoffLoss (fun r => r / 2) (fun m q => natLeBool q (m * 2)) 1 = 1) ∧
    ((∀ r, r ≤ 30 → r < 32) ∧
      SafeHandoff 30 id (fun m q => natLeBool q m) ∧
      (∀ r, r ≤ 30 → handoffLoss id (fun m q => natLeBool q m) r = 0)) := by
  have h4 := fun enc allow hE hS => (handoff_safe_implies_loss_ge_div 30 16 (by decide) enc hE allow hS).1
  have h4T := handoff_loss_tight 30 16 (by decide)
  have h5T := handoff_loss_tight 30 32 (by decide)
  refine ⟨h4, ⟨h4T.1, h4T.2.1, fun r hr => (h4T.2.2.1 r hr).2, h4T.2.2.2.2⟩,
    fun r hr => Nat.lt_succ_of_le (Nat.le_trans hr (by decide : 30 ≤ 31)),
    fun r q _ hq => (natLeBool_true_iff q r).mp hq,
    fun r hr => ?_⟩
  have h5Eq : handoffLoss (fun r => r / 1) (fun m q => natLeBool q (m * 1)) r = 0 :=
    Nat.eq_zero_of_le_zero (h5T.2.2.1 r hr).2
  have hd := CoreHelpers.div_mod_decomp (by decide : 0 < 1) r
  have hrem0 : r % 1 = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hd.2)
  have hDiv1 : r = (r / 1) * 1 := hd.1.trans (by rw [hrem0, Nat.add_zero])
  have hCon : handoffLoss id (fun m q => natLeBool q m) r =
      handoffLoss (fun r => r / 1) (fun m q => natLeBool q (m * 1)) r :=
    total_congr (fun q => by
      change cond (natLeBool q r) 0 1 = cond (natLeBool q ((r / 1) * 1)) 0 1
      rw [← hDiv1]) (Undecided.upto (r + 1))
  exact hCon.trans h5Eq

/-- Pure-`Nat` univariate cubic upper bound over `0..33` (algebraic difference-of-cubes, zero kernel recursion). -/
theorem cubic_one_var_le_5324 (x : Nat) (hx : x ≤ 33) :
    x * ((33 - x) * (33 - x)) ≤ 5324 := by
  cases Nat.le_or_ge x 11 with
  | inl hx11 =>
    let d := 11 - x
    have hxd : x + d = 11 := Naturals.add_sub_of_le hx11
    have hx33 : x + (22 + d) = 33 := by
      calc x + (22 + d) = (x + 22) + d := (Nat.add_assoc x 22 d).symm
        _ = (22 + x) + d := by rw [Nat.add_comm x 22]
        _ = 22 + (x + d) := Nat.add_assoc 22 x d
        _ = 22 + 11 := by rw [hxd]
    have h33x : 33 - x = 22 + d := by
      calc 33 - x = ((22 + d) + x) - x := by rw [Nat.add_comm (22 + d) x, hx33]
        _ = 22 + d := Naturals.add_sub_cancel (22 + d) x
    have hSq22 : (22 + d) * (22 + d) = 484 + 44 * d + d * d := by
      calc (22 + d) * (22 + d)
          = (22 + d) * 22 + (22 + d) * d := Nat.mul_add (22 + d) 22 d
        _ = (484 + d * 22) + (22 * d + d * d) := by rw [add_mul_split 22 d 22, add_mul_split 22 d d]
        _ = 484 + ((22 * d + 22 * d) + d * d) := by
              rw [Nat.mul_comm d 22, Nat.add_assoc 484 (22 * d) (22 * d + d * d),
                ← Nat.add_assoc (22 * d) (22 * d) (d * d)]
        _ = 484 + 44 * d + d * d := by
              rw [← add_mul_split 22 22 d, Nat.add_assoc 484 (44 * d) (d * d)]
    have hId : x * ((22 + d) * (22 + d)) + (d * d) * (33 + d) = 5324 := by
      have hLHS1 : x * (484 + 44 * d + d * d) = 484 * x + 44 * (x * d) + x * (d * d) := by
        rw [Nat.mul_add x (484 + 44 * d) (d * d), Nat.mul_add x 484 (44 * d),
          Nat.mul_comm x 484, mul_turn x 44 d]
      have hLHS2 : (d * d) * (33 + d) = 33 * (d * d) + d * (d * d) := by
        rw [Nat.mul_add (d * d) 33 d, Nat.mul_comm (d * d) 33, Nat.mul_comm (d * d) d]
      have hCube : x * (d * d) + (33 * (d * d) + d * (d * d)) = 44 * (d * d) := by
        calc x * (d * d) + (33 * (d * d) + d * (d * d))
            = (x * (d * d) + d * (d * d)) + 33 * (d * d) := by
                rw [Nat.add_comm (33 * (d * d)) (d * (d * d)), ← Nat.add_assoc]
          _ = (x + d) * (d * d) + 33 * (d * d) := by rw [add_mul_split x d (d * d)]
          _ = (11 + 33) * (d * d) := by rw [hxd, add_mul_split 11 33 (d * d)]
          _ = 44 * (d * d) := rfl
      have hMid : 44 * (x * d) + 44 * (d * d) = 484 * d := by
        calc 44 * (x * d) + 44 * (d * d)
            = 44 * (x * d + d * d) := (Nat.mul_add 44 (x * d) (d * d)).symm
          _ = 44 * ((x + d) * d) := by rw [← add_mul_split x d d]
          _ = 44 * (11 * d) := by rw [hxd]
          _ = 484 * d := by rw [mul_assoc_nat 44 11 d]
      calc x * ((22 + d) * (22 + d)) + (d * d) * (33 + d)
          = (484 * x + 44 * (x * d) + x * (d * d)) + (33 * (d * d) + d * (d * d)) := by
              rw [hSq22, hLHS1, hLHS2]
        _ = 484 * x + (44 * (x * d) + (x * (d * d) + (33 * (d * d) + d * (d * d)))) := by
              rw [Nat.add_assoc (484 * x) (44 * (x * d)) (x * (d * d)),
                Nat.add_assoc (484 * x) (44 * (x * d) + x * (d * d)),
                Nat.add_assoc (44 * (x * d)) (x * (d * d))]
        _ = 484 * x + (44 * (x * d) + 44 * (d * d)) := by rw [hCube]
        _ = 484 * x + 484 * d := by rw [hMid]
        _ = 484 * (x + d) := (Nat.mul_add 484 x d).symm
        _ = 5324 := by rw [hxd]
    rw [h33x]
    exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq hId)
  | inr hx11 =>
    let d := x - 11
    let e := 33 - x
    have hdx : d + 11 = x := Naturals.sub_add_cancel hx11
    have hxe : e + x = 33 := by rw [Nat.add_comm e x]; exact Naturals.add_sub_of_le hx
    have hde : d + e = 22 := by
      have hSum11 : (d + e) + 11 = 33 := by
        calc (d + e) + 11 = (d + 11) + e := Nat.add_right_comm d e 11
          _ = e + x := by rw [hdx, Nat.add_comm x e]
          _ = 33 := hxe
      calc d + e = ((d + e) + 11) - 11 := (Naturals.add_sub_cancel (d + e) 11).symm
        _ = 22 := by rw [hSum11]
    have hCross : d * (e * e) + (d * d) * e = 11 * (2 * (d * e)) := by
      calc d * (e * e) + (d * d) * e
          = (d * e) * e + (d * e) * d := by
              rw [← mul_assoc_nat d e e, mul_assoc_nat d d e, Nat.mul_comm d (d * e)]
        _ = (d * e) * (e + d) := (Nat.mul_add (d * e) e d).symm
        _ = (d * e) * (11 * 2) := by rw [Nat.add_comm e d, hde]
        _ = 11 * (2 * (d * e)) := by
              rw [Nat.mul_comm (d * e) (11 * 2), ← mul_assoc_nat 11 2 (d * e)]
    have hId : (11 + d) * (e * e) + (d * d) * (11 + e) = 5324 := by
      calc (11 + d) * (e * e) + (d * d) * (11 + e)
          = (11 * (e * e) + d * (e * e)) + (11 * (d * d) + (d * d) * e) := by
              rw [add_mul_split 11 d (e * e), Nat.mul_add (d * d) 11 e, Nat.mul_comm (d * d) 11]
        _ = (11 * (d * d) + 11 * (e * e)) + (d * (e * e) + (d * d) * e) := by
              rw [Nat.add_assoc (11 * (e * e)) (d * (e * e)),
                Nat.add_comm (d * (e * e)) (11 * (d * d) + (d * d) * e),
                Nat.add_assoc (11 * (d * d)) ((d * d) * e) (d * (e * e)),
                ← Nat.add_assoc (11 * (e * e)) (11 * (d * d)),
                Nat.add_comm (11 * (e * e)) (11 * (d * d)),
                Nat.add_comm ((d * d) * e) (d * (e * e))]
        _ = 11 * (d * d + e * e + 2 * (d * e)) := by
              rw [hCross, ← Nat.mul_add 11 (d * d) (e * e), ← Nat.mul_add 11 (d * d + e * e) (2 * (d * e))]
        _ = 11 * ((d + e) * (d + e)) := by
              have hSqDE : (d + e) * (d + e) = d * d + e * e + 2 * (d * e) := by
                calc (d + e) * (d + e)
                    = d * (d + e) + e * (d + e) := add_mul_split d e (d + e)
                  _ = (d * d + d * e) + (e * d + e * e) := by rw [Nat.mul_add d d e, Nat.mul_add e d e]
                  _ = d * d + ((d * e + d * e) + e * e) := by
                        rw [Nat.mul_comm e d, Nat.add_assoc (d * d) (d * e) (d * e + e * e),
                          ← Nat.add_assoc (d * e) (d * e) (e * e)]
                  _ = d * d + (e * e + 2 * (d * e)) := by
                        rw [← Naturals.two_mul (d * e), Nat.add_comm (2 * (d * e)) (e * e)]
                  _ = d * d + e * e + 2 * (d * e) := (Nat.add_assoc (d * d) (e * e) (2 * (d * e))).symm
              rw [hSqDE]
        _ = 5324 := by rw [hde]
    calc x * ((33 - x) * (33 - x))
        = (11 + d) * (e * e) := by rw [Nat.add_comm 11 d, hdx]
      _ ≤ (11 + d) * (e * e) + (d * d) * (11 + e) := Nat.le_add_right _ _
      _ = 5324 := hId

/-- Pure-`Nat` AM-GM bound (`static_quota_triples_le_1331`):
For ALL `a b c : Nat`, `a + b + c ≤ 30 → (a + 1) * (b + 1) * (c + 1) ≤ 1331`
(reducing 3 variables to 1 variable via 2-variable AM-GM, attaining `11^3 = 1331` at `(10, 10, 10)`). -/
theorem static_quota_triples_le_1331 (a b c : Nat) (hSum : a + b + c ≤ 30) :
    (a + 1) * (b + 1) * (c + 1) ≤ 1331 := by
  let x := a + 1
  let y := b + 1
  let z := c + 1
  have hXYZ : x + y + z ≤ 33 := by
    calc (a + 1) + (b + 1) + (c + 1)
        = (a + 1 + b) + 1 + (c + 1) := by rw [← Nat.add_assoc (a + 1) b 1]
      _ = (a + b + 1) + 1 + (c + 1) := by rw [Nat.add_right_comm a 1 b]
      _ = (a + b) + 2 + (c + 1) := by rw [Nat.add_assoc (a + b) 1 1]
      _ = ((a + b) + 2 + c) + 1 := (Nat.add_assoc ((a + b) + 2) c 1).symm
      _ = ((a + b) + c + 2) + 1 := by rw [Nat.add_right_comm (a + b) 2 c]
      _ = ((a + b) + c) + 3 := Nat.add_assoc ((a + b) + c) 2 1
      _ ≤ 30 + 3 := Nat.add_le_add_right hSum 3
  have hx33 : x ≤ 33 := Nat.le_trans (Nat.le_add_right x (y + z)) (Nat.add_assoc x y z ▸ hXYZ)
  have hyz : y + z ≤ 33 - x :=
    Naturals.le_sub_of_add_le (Nat.add_assoc x y z ▸ hXYZ)
  have h4yz : 4 * (y * z) ≤ (33 - x) * (33 - x) := by
    have hSq : sqAbsDiff y z + 4 * (y * z) = (y + z) * (y + z) := by
      have eqSq : ∀ u v : Nat, (u + v) * (u + v) = (u * u + v * v) + 2 * (u * v) := by
        intro u v
        calc (u + v) * (u + v)
            = u * (u + v) + v * (u + v) := add_mul_split u v (u + v)
          _ = (u * u + u * v) + (v * u + v * v) := by rw [Nat.mul_add u u v, Nat.mul_add v u v]
          _ = u * u + ((u * v + u * v) + v * v) := by
                rw [Nat.mul_comm v u, Nat.add_assoc (u * u) (u * v) (u * v + v * v),
                  ← Nat.add_assoc (u * v) (u * v) (v * v)]
          _ = u * u + (v * v + 2 * (u * v)) := by
                rw [← Naturals.two_mul (u * v), Nat.add_comm (2 * (u * v)) (v * v)]
          _ = (u * u + v * v) + 2 * (u * v) := (Nat.add_assoc (u * u) (v * v) (2 * (u * v))).symm
      have hId := sqAbsDiff_add_two_mul y z
      calc sqAbsDiff y z + 4 * (y * z)
          = (sqAbsDiff y z + 2 * (y * z)) + 2 * (y * z) := by
              rw [show 4 * (y * z) = 2 * (y * z) + 2 * (y * z) by
                rw [← add_mul_split 2 2 (y * z)]]
              exact (Nat.add_assoc _ _ _).symm
        _ = (y * y + z * z) + 2 * (y * z) := congrArg (· + 2 * (y * z)) hId
        _ = (y + z) * (y + z) := (eqSq y z).symm
    exact Nat.le_trans (Nat.le_add_left (4 * (y * z)) (sqAbsDiff y z))
      (hSq ▸ Nat.mul_le_mul hyz hyz)
  have h4xyz : 4 * (x * y * z) ≤ 4 * 1331 := by
    have h1 : x * (4 * (y * z)) ≤ x * ((33 - x) * (33 - x)) := Nat.mul_le_mul_left x h4yz
    rw [mul_turn x 4 (y * z), ← mul_assoc_nat x y z] at h1
    exact Nat.le_trans h1 (cubic_one_var_le_5324 x hx33)
  cases Nat.lt_or_ge 1331 (x * y * z) with
  | inl hGt => exact absurd h4xyz (Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_left hGt (by decide : 0 < 4)))
  | inr hLe => exact hLe

def menuCount (P : Nat → Bool) : Nat :=
  total (Undecided.upto 31) (fun i => cond (P i) 1 0)

def maxTrueBelow (P : Nat → Bool) : Nat → Option Nat
  | 0 => none
  | n + 1 => match P n with | true => some n | false => maxTrueBelow P n

theorem total_upto_const_one : ∀ k : Nat, total (Undecided.upto k) (fun _ => 1) = k
  | 0 => rfl
  | k + 1 => by
    show 1 + total (Undecided.upto k) (fun _ => 1) = k + 1
    rw [total_upto_const_one k]
    exact Nat.add_comm 1 k

theorem total_triple_prod (xs ys zs : List Nat) (A B C : Nat → Bool) :
    total xs (fun a => total ys (fun b => total zs (fun c => cond (A a && B b && C c) 1 0))) =
      total xs (fun a => cond (A a) 1 0) * total ys (fun b => cond (B b) 1 0) *
        total zs (fun c => cond (C c) 1 0) := by
  let mc := total zs (fun c => cond (C c) 1 0)
  let mb := total ys (fun b => cond (B b) 1 0)
  have hBC : ∀ a, total ys (fun b => total zs (fun c => cond (A a && B b && C c) 1 0)) =
      cond (A a) 1 0 * (mb * mc) := by
    intro a
    cases hAa : A a with
    | false =>
      have hz : total ys (fun b => total zs (fun c => cond (false && B b && C c) 1 0)) = 0 :=
        total_eq_zero (fun b _ => total_eq_zero (fun c _ => rfl))
      exact hz.trans (Nat.zero_mul (mb * mc)).symm
    | true =>
      have hInner : ∀ b, total zs (fun c => cond (true && B b && C c) 1 0) = cond (B b) 1 0 * mc := by
        intro b
        cases hBb : B b with
        | false =>
          have hz : total zs (fun c => cond (true && false && C c) 1 0) = 0 :=
            total_eq_zero (fun c _ => rfl)
          exact hz.trans (Nat.zero_mul mc).symm
        | true =>
          exact (Nat.one_mul mc).symm
      calc total ys (fun b => total zs (fun c => cond (true && B b && C c) 1 0))
          = total ys (fun b => cond (B b) 1 0 * mc) := total_congr hInner ys
        _ = total ys (fun b => mc * cond (B b) 1 0) := total_congr (fun b => Nat.mul_comm _ _) ys
        _ = mc * mb := total_mul_left mc _ ys
        _ = mb * mc := Nat.mul_comm mc mb
        _ = 1 * (mb * mc) := (Nat.one_mul _).symm
  calc total xs (fun a => total ys (fun b => total zs (fun c => cond (A a && B b && C c) 1 0)))
      = total xs (fun a => cond (A a) 1 0 * (mb * mc)) := total_congr hBC xs
    _ = total xs (fun a => (mb * mc) * cond (A a) 1 0) := total_congr (fun a => Nat.mul_comm _ _) xs
    _ = (mb * mc) * total xs (fun a => cond (A a) 1 0) := total_mul_left (mb * mc) _ xs
    _ = total xs (fun a => cond (A a) 1 0) * (mb * mc) := Nat.mul_comm _ _
    _ = total xs (fun a => cond (A a) 1 0) * mb * mc := (mul_assoc_nat _ mb mc).symm

theorem maxTrueBelow_spec (P : Nat → Bool) :
    ∀ n : Nat,
      (maxTrueBelow P n = none → total (Undecided.upto n) (fun i => cond (P i) 1 0) = 0) ∧
      (∀ m, maxTrueBelow P n = some m →
        m < n ∧ P m = true ∧ total (Undecided.upto n) (fun i => cond (P i) 1 0) ≤ m + 1) := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun _ => rfl, fun _ h => by cases h⟩
  | succ n ih =>
    cases hPn : P n with
    | true =>
      have hNone : maxTrueBelow P (n + 1) = some n := by
        show (match P n with | true => some n | false => maxTrueBelow P n) = some n
        rw [hPn]
      refine ⟨fun h => (by rw [hNone] at h; cases h), fun m hm => ?_⟩
      rw [hNone] at hm
      cases hm
      have hLeAll : total (Undecided.upto (n + 1)) (fun i => cond (P i) 1 0) ≤
          total (Undecided.upto (n + 1)) (fun _ => 1) :=
        total_le _ fun i _ => by cases P i <;> first | exact Nat.le_refl 1 | exact Nat.zero_le 1
      exact ⟨Nat.lt_succ_self n, hPn, Nat.le_trans hLeAll (Nat.le_of_eq (total_upto_const_one (n + 1)))⟩
    | false =>
      have hEq : maxTrueBelow P (n + 1) = maxTrueBelow P n := by
        show (match P n with | true => some n | false => maxTrueBelow P n) = _
        rw [hPn]
      have hStepTot : total (Undecided.upto (n + 1)) (fun i => cond (P i) 1 0) =
          total (Undecided.upto n) (fun i => cond (P i) 1 0) := by
        show cond (P n) 1 0 + total (Undecided.upto n) (fun i => cond (P i) 1 0) = _
        rw [hPn]
        exact Nat.zero_add _
      rw [hEq, hStepTot]
      exact ⟨ih.1, fun m hm => let r := ih.2 m hm; ⟨Nat.lt_succ_of_lt r.1, r.2.1, r.2.2⟩⟩

/-- Lift `static_quota_triples_le_1331` to ANY three independent menus `A, B, C : Nat → Bool`
over `0..30` whose combinations never exceed `30` (including empty menus). -/
theorem independent_menus_triples_le_1331 (A B C : Nat → Bool)
    (hSafe : ∀ a b c, a ≤ 30 → b ≤ 30 → c ≤ 30 →
      A a = true → B b = true → C c = true → a + b + c ≤ 30) :
    total (Undecided.upto 31) (fun a => total (Undecided.upto 31) (fun b =>
      total (Undecided.upto 31) (fun c => cond (A a && B b && C c) 1 0))) ≤ 1331 := by
  have hProd := total_triple_prod (Undecided.upto 31) (Undecided.upto 31) (Undecided.upto 31) A B C
  change total (Undecided.upto 31) (fun a => total (Undecided.upto 31) (fun b =>
      total (Undecided.upto 31) (fun c => cond (A a && B b && C c) 1 0))) =
      menuCount A * menuCount B * menuCount C at hProd
  rw [hProd]
  cases hA : maxTrueBelow A 31 with
  | none =>
    rw [show menuCount A = 0 from (maxTrueBelow_spec A 31).1 hA, Nat.zero_mul, Nat.zero_mul]
    exact Nat.zero_le _
  | some aMax =>
    cases hB : maxTrueBelow B 31 with
    | none =>
      rw [show menuCount B = 0 from (maxTrueBelow_spec B 31).1 hB, Nat.mul_zero, Nat.zero_mul]
      exact Nat.zero_le _
    | some bMax =>
      cases hC : maxTrueBelow C 31 with
      | none =>
        rw [show menuCount C = 0 from (maxTrueBelow_spec C 31).1 hC, Nat.mul_zero]
        exact Nat.zero_le _
      | some cMax =>
        have sA := (maxTrueBelow_spec A 31).2 aMax hA
        have sB := (maxTrueBelow_spec B 31).2 bMax hB
        have sC := (maxTrueBelow_spec C 31).2 cMax hC
        have h30 := hSafe aMax bMax cMax (Nat.le_of_lt_succ sA.1) (Nat.le_of_lt_succ sB.1)
          (Nat.le_of_lt_succ sC.1) sA.2.1 sB.2.1 sC.2.1
        have hM := Nat.mul_le_mul (Nat.mul_le_mul sA.2.2 sB.2.2) sC.2.2
        exact Nat.le_trans hM (static_quota_triples_le_1331 aMax bMax cMax h30)

/-- Fast triangle counter over safe triples `(a, b, c)` with `a + b + c ≤ B`. -/
def safeTriplesFast (B : Nat) : Nat :=
  total (Undecided.upto (B + 1)) (fun a =>
    total (Undecided.upto (B + 1 - a)) (fun b =>
      total (Undecided.upto (B + 1 - (a + b))) (fun _ => 1)))

/-- Literal full-cube counter over all `0..B × 0..B × 0..B` triples checking `natLeBool (a + b + c) B`. -/
def safeTriplesCube (B : Nat) : Nat :=
  total (Undecided.upto (B + 1)) (fun a =>
    total (Undecided.upto (B + 1)) (fun b =>
      total (Undecided.upto (B + 1)) (fun c => cond (natLeBool (a + b + c) B) 1 0)))

theorem total_upto_truncate (f : Nat → Nat) (M N : Nat) (hMN : M ≤ N)
    (hz : ∀ i, M ≤ i → f i = 0) :
    total (Undecided.upto M) f = total (Undecided.upto N) f := by
  induction N with
  | zero => cases Nat.eq_zero_of_le_zero hMN; rfl
  | succ N ih =>
    cases Nat.eq_or_lt_of_le hMN with
    | inl heq => rw [heq]
    | inr hlt =>
      have ihM := ih (Nat.le_of_lt_succ hlt)
      show total (Undecided.upto M) f = f N + total (Undecided.upto N) f
      rw [hz N (Nat.le_of_lt_succ hlt), Nat.zero_add, ihM]

/-- **Total Safe Three-Way Budget Triples (`safe_triples_count_30_eq_5456`):**
Constructive equivalence between the triangle counter `safeTriplesFast B` and the literal
full-cube indicator sum `safeTriplesCube B` for EVERY `B : Nat`, evaluating to `5456` at `B = 30`. -/
theorem safe_triples_count_30_eq_5456 :
    (∀ B, safeTriplesCube B = safeTriplesFast B) ∧
    safeTriplesCube 30 = 5456 := by
  have hEq : ∀ B, safeTriplesCube B = safeTriplesFast B := by
    intro B
    have hInner : ∀ a b : Nat,
        total (Undecided.upto (B + 1)) (fun c => cond (natLeBool (a + b + c) B) 1 0) =
          total (Undecided.upto (B + 1 - (a + b))) (fun _ => 1) := by
      intro a b
      rw [total_upto_const_one]
      cases Nat.le_or_ge (a + b) B with
      | inr hGt =>
        cases Nat.eq_or_lt_of_le hGt with
        | inl hEqB =>
          -- `a + b = B` (`hEqB : B = a + b`), only `c = 0` passes:
          have hTrunc : total (Undecided.upto 1) (fun c => cond (natLeBool (a + b + c) B) 1 0) =
              total (Undecided.upto (B + 1)) (fun c => cond (natLeBool (a + b + c) B) 1 0) :=
            total_upto_truncate _ 1 (B + 1) (Nat.succ_pos B) fun c hc => by
              have hGtC : B < a + b + c := by
                rw [← hEqB]
                exact Nat.lt_of_lt_of_le (Nat.lt_succ_self B) (Nat.add_le_add_left hc B)
              rw [(natLeBool_false_iff _ _).mpr hGtC]; rfl
          rw [← hTrunc]
          have h0 : natLeBool (a + b + 0) B = true := (natLeBool_true_iff _ _).mpr (Nat.le_of_eq hEqB.symm)
          have hSub : B + 1 - (a + b) = 1 := by rw [← hEqB]; exact succ_sub_self B
          show cond (natLeBool (a + b + 0) B) 1 0 + 0 = B + 1 - (a + b)
          rw [h0, hSub]; rfl
        | inr hStrictGt =>
          have hSub0 : B + 1 - (a + b) = 0 := sub_eq_zero_of_le hStrictGt
          rw [hSub0]
          exact total_eq_zero (fun c _ => by
            have hF : natLeBool (a + b + c) B = false :=
              (natLeBool_false_iff _ _).mpr (Nat.lt_of_lt_of_le hStrictGt (Nat.le_add_right _ c))
            rw [hF]; rfl)
      | inl hLe =>
        have hM : B + 1 - (a + b) ≤ B + 1 := Nat.sub_le (B + 1) (a + b)
        have hTrunc : total (Undecided.upto (B + 1 - (a + b))) (fun c => cond (natLeBool (a + b + c) B) 1 0) =
            total (Undecided.upto (B + 1)) (fun c => cond (natLeBool (a + b + c) B) 1 0) :=
          total_upto_truncate _ (B + 1 - (a + b)) (B + 1) hM fun c hc => by
            have hGt : B < a + b + c := by
              have h1 : B + 1 ≤ (a + b) + c := by
                have h2 := Nat.add_le_add_left hc (a + b)
                exact Nat.le_trans (Nat.le_of_eq (Naturals.add_sub_of_le (Nat.le_succ_of_le hLe)).symm) h2
              exact h1
            rw [(natLeBool_false_iff _ _).mpr hGt]; rfl
        rw [← hTrunc]
        have hAll1 : total (Undecided.upto (B + 1 - (a + b))) (fun c => cond (natLeBool (a + b + c) B) 1 0) =
            total (Undecided.upto (B + 1 - (a + b))) (fun _ => 1) :=
          total_congr_on (fun c hc => by
            have hLt : c < B + 1 - (a + b) := lt_of_mem_upto hc
            have hSum : a + b + c ≤ B := by
              have h1 : a + b + c < a + b + (B + 1 - (a + b)) := Nat.add_lt_add_left hLt (a + b)
              rw [Naturals.add_sub_of_le (Nat.le_succ_of_le hLe)] at h1
              exact Nat.le_of_lt_succ h1
            rw [(natLeBool_true_iff _ _).mpr hSum]; rfl)
        exact hAll1.trans (total_upto_const_one _)
    have hOuter : ∀ a : Nat,
        total (Undecided.upto (B + 1)) (fun b => total (Undecided.upto (B + 1))
          (fun c => cond (natLeBool (a + b + c) B) 1 0)) =
        total (Undecided.upto (B + 1 - a)) (fun b =>
          total (Undecided.upto (B + 1 - (a + b))) (fun _ => 1)) := by
      intro a
      rw [total_congr (fun b => hInner a b) _]
      have hM : B + 1 - a ≤ B + 1 := Nat.sub_le (B + 1) a
      exact (total_upto_truncate _ (B + 1 - a) (B + 1) hM fun b hb => by
        have hGt : B < a + b := by
          have h1 : B + 1 ≤ a + b := by
            cases Nat.le_or_ge a (B + 1) with
            | inl ha =>
              exact Nat.le_trans (Nat.le_of_eq (Naturals.add_sub_of_le ha).symm)
                (Nat.add_le_add_left hb a)
            | inr ha => exact Nat.le_trans ha (Nat.le_add_right a b)
          exact h1
        have hSub0 : B + 1 - (a + b) = 0 := sub_eq_zero_of_le hGt
        rw [hSub0]; rfl).symm
    exact total_congr hOuter _
  have h5456 : safeTriplesFast 30 = 5456 := rfl
  exact ⟨hEq, (hEq 30).trans h5456⟩

/-- **Holder-in-the-Loop Post-Proposal Protocol (`post_proposal_revocable_gate_retains_all`):**
Contrasts pre-proposal fixed handoff with a post-proposal gate receiving the revocable tuple
`(q₁, q₂, q₃)` and returning a single-bit decision before execution: retains ALL safe triples
(`5456` at `B = 30`) while blocking every unsafe triple `q₁ + q₂ + q₃ > B`. -/
def postProposalGateAccept (B q₁ q₂ q₃ : Nat) : Bool :=
  natLeBool (q₁ + q₂ + q₃) B

theorem post_proposal_revocable_gate_retains_all (B q₁ q₂ q₃ : Nat) :
    postProposalGateAccept B q₁ q₂ q₃ = true ↔ q₁ + q₂ + q₃ ≤ B :=
  natLeBool_true_iff _ B

end HandoffOptionEntry

end Becoming


