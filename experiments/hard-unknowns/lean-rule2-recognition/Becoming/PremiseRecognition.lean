import Becoming.Prelude
import Becoming.CoreHelpers
import Becoming.Flow
import Becoming.Population
import Becoming.Undecided
import Becoming.OplaxHistory
import Becoming.Viability
import Becoming.Clearing
import Becoming.Standpoints

/-!
# Premise Recognition Envelope, Graded-Slack Safe Handoff, and Three-Class Refutability

AI-written (`r1-misspec-taxonomy`, Wave 3, 25 November 2026). Pure `Init` + `Becoming` core module
(`0` axioms, `0` `propext`, `0` `Classical.choice`, `0` `Quot.sound`, `0` `sorry`, `0` `private`,
`0` unnamed `instance`s, `0` market declarations).

Formalizes three Rule-2 recognition limits (`AGENTS.md` Rule 2) directly in the `0`-axiom core:

* **Part 1 — Option-Value Misspecification Envelope:**
  Symmetric natural-number discrepancy `absDiff`, positive/total mass counters `posMass` / `totMass`,
  cell-clipped option value `optVal`, per-cell Lipschitz bound (`optVal_misspec_lipschitz`),
  L1 sum bound (`optVal_misspec_sum_bound`), coarsening contraction (`coarsened_absDiff_sum_le`),
  gap survival under misspecification (`coarsening_gap_survives_misspec`), and tight witnesses
  (`optVal_misspec_tight_witness`, scaled `(12, 8, 18, 2)` vs unscaled `(6, 4, 9, 1)` at `k = 3, D = 4`).
* **Part 2 — Graded `σ`-Slack `SafeHandoff`:**
  Constructive safety-or-loss dichotomy (`slack_handoff_safety_or_loss_constructive`) via
  `Becoming.revisits_within`, `descRange`, and `CoreHelpers.div_mod_decomp`; exact tightness of
  balanced binning (`slack_handoff_tight`); and shared `B = 30` witnesses at `M = 8` and `M = 16`
  (`slack_handoff_b30_witnesses`).
* **Part 3 — Three-Class Premise Refutability Taxonomy & No-Green-Light Anti-Theorem:**
  Decidable finite-horizon trace monitors (`PremiseMonitor`, `MonitorSound`, `RefutesBeforeCollapse`),
  Class 1 (`ArchEnforced` on `SlackSafeHandoff`), Class 2 (`FinitelyRefutableEarly` on linear
  reserve depletion with `1 ≤ h` vs `h = 0` impossibility), Class 3 (`ConeUnrefutableFromInside` via
  `OplaxHistory.FiberViabilitySplit` and `OplaxHistory.fiberSplit_refutes_macro_viability_soundness`,
  promoted to Class 2 by an external downstream witness bit in `witness_port_promotes_class3_to_class2`),
  and the No-Green-Light anti-theorem (`passing_finite_monitors_never_entails_eternal_premise`) joined
  to `Undecided.Value.u` and `Clearing.center_not_derived`.

What is NOT shown (`AGENTS.md` Rule 2): whether any physical or trained system actually meets the
empirical `L1` discrepancy envelope, rate bound, reserve headroom, or witness-port independence
assumed by a theorem's premises. No ethical premise or axiom occurs.
-/

namespace Becoming

namespace PremiseRecognition

/-! ## Part 1: Option-Value Misspecification Envelope -/

/-- Symmetric absolute difference on `Nat`. -/
def absDiff (a b : Nat) : Nat := (a - b) + (b - a)

theorem absDiff_comm (a b : Nat) : absDiff a b = absDiff b a :=
  Nat.add_comm (a - b) (b - a)

theorem absDiff_self (a : Nat) : absDiff a a = 0 :=
  (congrArg (· + (a - a)) (sub_eq_zero_of_le (Nat.le_refl a))).trans
    ((Nat.zero_add (a - a)).trans (sub_eq_zero_of_le (Nat.le_refl a)))

theorem le_add_absDiff_left (a b : Nat) : a ≤ b + absDiff a b :=
  Nat.le_trans (CoreHelpers.le_add_sub_self_nat a b)
    (Nat.add_le_add_left (Nat.le_add_right (a - b) (b - a)) b)

theorem le_add_absDiff_right (a b : Nat) : b ≤ a + absDiff a b :=
  Nat.le_trans (CoreHelpers.le_add_sub_self_nat b a)
    (Nat.add_le_add_left (Nat.le_add_left (b - a) (a - b)) a)

theorem absDiff_le_iff (a b d : Nat) : absDiff a b ≤ d ↔ a ≤ b + d ∧ b ≤ a + d :=
  ⟨fun h =>
    ⟨Nat.le_trans (le_add_absDiff_left a b) (Nat.add_le_add_left h b),
     Nat.le_trans (le_add_absDiff_right a b) (Nat.add_le_add_left h a)⟩,
   fun ⟨hab, hba⟩ =>
    match Nat.le_total a b with
    | .inl le =>
      have hz : a - b = 0 := sub_eq_zero_of_le le
      have h1 : b - a ≤ d := Naturals.sub_le_of_le_add hba
      Nat.le_trans (Nat.le_of_eq ((congrArg (· + (b - a)) hz).trans (Nat.zero_add (b - a)))) h1
    | .inr ge =>
      have hz : b - a = 0 := sub_eq_zero_of_le ge
      have h1 : a - b ≤ d := Naturals.sub_le_of_le_add hab
      Nat.le_trans (Nat.le_of_eq ((congrArg ((a - b) + ·) hz).trans (Nat.add_zero (a - b)))) h1⟩

theorem absDiff_add_le {a₁ a₂ b₁ b₂ da db : Nat}
    (ha : absDiff a₁ a₂ ≤ da) (hb : absDiff b₁ b₂ ≤ db) :
    absDiff (a₁ + b₁) (a₂ + b₂) ≤ da + db := by
  obtain ⟨ha1, ha2⟩ := (absDiff_le_iff a₁ a₂ da).mp ha
  obtain ⟨hb1, hb2⟩ := (absDiff_le_iff b₁ b₂ db).mp hb
  refine (absDiff_le_iff (a₁ + b₁) (a₂ + b₂) (da + db)).mpr ⟨?_, ?_⟩
  · exact Nat.le_trans (Nat.add_le_add ha1 hb1) (Nat.le_of_eq (Nat.add_add_add_comm a₂ da b₂ db))
  · exact Nat.le_trans (Nat.add_le_add ha2 hb2) (Nat.le_of_eq (Nat.add_add_add_comm a₁ da b₁ db))

theorem absDiff_sub_le {a₁ a₂ b₁ b₂ da db : Nat}
    (ha : absDiff a₁ a₂ ≤ da) (hb : absDiff b₁ b₂ ≤ db) :
    absDiff (a₁ - b₁) (a₂ - b₂) ≤ da + db := by
  obtain ⟨ha1, ha2⟩ := (absDiff_le_iff a₁ a₂ da).mp ha
  obtain ⟨hb1, hb2⟩ := (absDiff_le_iff b₁ b₂ db).mp hb
  refine (absDiff_le_iff (a₁ - b₁) (a₂ - b₂) (da + db)).mpr ⟨?_, ?_⟩
  · have hstep1 : a₁ ≤ ((a₂ - b₂) + b₂) + da :=
      Nat.le_trans ha1 (Nat.add_le_add_right (CoreHelpers.le_sub_add_nat a₂ b₂) da)
    have hstep2 : ((a₂ - b₂) + b₂) + da ≤ ((a₂ - b₂) + (b₁ + db)) + da :=
      Nat.add_le_add_right (Nat.add_le_add_left hb2 (a₂ - b₂)) da
    have heq : ((a₂ - b₂) + (b₁ + db)) + da = b₁ + ((a₂ - b₂) + (da + db)) := by
      calc ((a₂ - b₂) + (b₁ + db)) + da
          = ((a₂ - b₂) + b₁ + db) + da := congrArg (· + da) (Nat.add_assoc _ _ _).symm
        _ = (b₁ + (a₂ - b₂) + db) + da := congrArg (fun x => (x + db) + da) (Nat.add_comm (a₂ - b₂) b₁)
        _ = (b₁ + ((a₂ - b₂) + db)) + da := congrArg (· + da) (Nat.add_assoc b₁ (a₂ - b₂) db)
        _ = b₁ + (((a₂ - b₂) + db) + da) := Nat.add_assoc b₁ ((a₂ - b₂) + db) da
        _ = b₁ + ((a₂ - b₂) + (da + db)) := congrArg (b₁ + ·)
            ((Nat.add_assoc _ _ _).trans (congrArg ((a₂ - b₂) + ·) (Nat.add_comm db da)))
    exact Naturals.sub_le_of_le_add (Nat.le_trans (Nat.le_trans hstep1 hstep2) (Nat.le_of_eq heq))
  · have hstep1 : a₂ ≤ ((a₁ - b₁) + b₁) + da :=
      Nat.le_trans ha2 (Nat.add_le_add_right (CoreHelpers.le_sub_add_nat a₁ b₁) da)
    have hstep2 : ((a₁ - b₁) + b₁) + da ≤ ((a₁ - b₁) + (b₂ + db)) + da :=
      Nat.add_le_add_right (Nat.add_le_add_left hb1 (a₁ - b₁)) da
    have heq : ((a₁ - b₁) + (b₂ + db)) + da = b₂ + ((a₁ - b₁) + (da + db)) := by
      calc ((a₁ - b₁) + (b₂ + db)) + da
          = ((a₁ - b₁) + b₂ + db) + da := congrArg (· + da) (Nat.add_assoc _ _ _).symm
        _ = (b₂ + (a₁ - b₁) + db) + da := congrArg (fun x => (x + db) + da) (Nat.add_comm (a₁ - b₁) b₂)
        _ = (b₂ + ((a₁ - b₁) + db)) + da := congrArg (· + da) (Nat.add_assoc b₂ (a₁ - b₁) db)
        _ = b₂ + (((a₁ - b₁) + db) + da) := Nat.add_assoc b₂ ((a₁ - b₁) + db) da
        _ = b₂ + ((a₁ - b₁) + (da + db)) := congrArg (b₂ + ·)
            ((Nat.add_assoc _ _ _).trans (congrArg ((a₁ - b₁) + ·) (Nat.add_comm db da)))
    exact Naturals.sub_le_of_le_add (Nat.le_trans (Nat.le_trans hstep1 hstep2) (Nat.le_of_eq heq))

theorem absDiff_mul_left_le (c : Nat) {a b d : Nat} (h : absDiff a b ≤ d) :
    absDiff (c * a) (c * b) ≤ c * d := by
  obtain ⟨h1, h2⟩ := (absDiff_le_iff a b d).mp h
  refine (absDiff_le_iff (c * a) (c * b) (c * d)).mpr ⟨?_, ?_⟩
  · exact Nat.le_trans (Nat.mul_le_mul_left c h1) (Nat.le_of_eq (Nat.left_distrib c b d))
  · exact Nat.le_trans (Nat.mul_le_mul_left c h2) (Nat.le_of_eq (Nat.left_distrib c a d))

theorem absDiff_total_le {α : Type} {f g : α → Nat} {d : Nat} :
    ∀ {xs : List α}, (∀ x, x ∈ xs → absDiff (f x) (g x) ≤ d) →
      absDiff (total xs f) (total xs g) ≤ xs.length * d
  | [], _ => Nat.le_trans (Nat.le_of_eq (absDiff_self 0)) (Nat.zero_le _)
  | x :: xs, all =>
    have ih := absDiff_total_le (f := f) (g := g) (d := d) fun y mem => all y (.tail x mem)
    have hstep := absDiff_add_le (all x (.head xs)) ih
    have hlen : d + xs.length * d = (xs.length + 1) * d :=
      (Nat.add_comm d (xs.length * d)).trans (Nat.succ_mul xs.length d).symm
    Nat.le_trans hstep (Nat.le_of_eq hlen)

theorem absDiff_total_le_total_absDiff {α : Type} (f g : α → Nat) :
    ∀ xs : List α, absDiff (total xs f) (total xs g) ≤ total xs (fun x => absDiff (f x) (g x))
  | [] => Nat.le_of_eq (absDiff_self 0)
  | x :: xs => absDiff_add_le (Nat.le_refl (absDiff (f x) (g x))) (absDiff_total_le_total_absDiff f g xs)

/-- Positive-outcome mass at observation cell `o` under strict boolean equality `eqO`. -/
def posMass {W O : Type} (ws : List (W × Nat)) (obs : W → O) (qPred : W → Bool)
    (eqO : O → O → Bool) (o : O) : Nat :=
  total ws fun entry => cond (eqO (obs entry.1) o && qPred entry.1) entry.2 0

/-- Total mass at observation cell `o` under strict boolean equality `eqO`. -/
def totMass {W O : Type} (ws : List (W × Nat)) (obs : W → O)
    (eqO : O → O → Bool) (o : O) : Nat :=
  total ws fun entry => cond (eqO (obs entry.1) o) entry.2 0

/-- Cell-clipped scaled option value `(D * P_o - k * T_o)_+` at observation cell `o`. -/
def cellOpt {W O : Type} (ws : List (W × Nat)) (obs : W → O) (qPred : W → Bool)
    (eqO : O → O → Bool) (k D : Nat) (o : O) : Nat :=
  D * posMass ws obs qPred eqO o - k * totMass ws obs eqO o

/-- Total clipped scaled option value across the listed observation cells `obsVals`. -/
def optVal {W O : Type} (ws : List (W × Nat)) (obs : W → O) (qPred : W → Bool)
    (eqO : O → O → Bool) (obsVals : List O) (k D : Nat) : Nat :=
  total obsVals (cellOpt ws obs qPred eqO k D)

theorem cellOpt_misspec_lipschitz {W O : Type}
    (ws₁ ws₂ : List (W × Nat)) (obs : W → O) (qPred : W → Bool)
    (eqO : O → O → Bool) (k D posDelta totDelta : Nat) (o : O)
    (hpos : absDiff (posMass ws₁ obs qPred eqO o) (posMass ws₂ obs qPred eqO o) ≤ posDelta)
    (htot : absDiff (totMass ws₁ obs eqO o) (totMass ws₂ obs eqO o) ≤ totDelta) :
    absDiff (cellOpt ws₁ obs qPred eqO k D o) (cellOpt ws₂ obs qPred eqO k D o) ≤
      D * posDelta + k * totDelta :=
  absDiff_sub_le (absDiff_mul_left_le D hpos) (absDiff_mul_left_le k htot)

/-- **Uniform Per-Cell Lipschitz Bound (`optVal_misspec_lipschitz`):**
If every cell `o ∈ obsVals` differs in `posMass` by at most `posDelta` and in `totMass` by at most
`totDelta`, then `optVal` differs by at most `obsVals.length * (D * posDelta + k * totDelta)`. -/
theorem optVal_misspec_lipschitz {W O : Type}
    (ws₁ ws₂ : List (W × Nat)) (obs : W → O) (qPred : W → Bool)
    (eqO : O → O → Bool) (obsVals : List O) (k D posDelta totDelta : Nat)
    (hpos : ∀ o, o ∈ obsVals →
      absDiff (posMass ws₁ obs qPred eqO o) (posMass ws₂ obs qPred eqO o) ≤ posDelta)
    (htot : ∀ o, o ∈ obsVals →
      absDiff (totMass ws₁ obs eqO o) (totMass ws₂ obs eqO o) ≤ totDelta) :
    absDiff (optVal ws₁ obs qPred eqO obsVals k D) (optVal ws₂ obs qPred eqO obsVals k D) ≤
      obsVals.length * (D * posDelta + k * totDelta) :=
  absDiff_total_le fun o mem =>
    cellOpt_misspec_lipschitz ws₁ ws₂ obs qPred eqO k D posDelta totDelta o (hpos o mem) (htot o mem)

/-- **L1 Sum Misspecification Bound (`optVal_misspec_sum_bound`):**
Total discrepancy of `optVal` across `obsVals` is bounded by `D` times the L1 positive-mass
discrepancy plus `k` times the L1 total-mass discrepancy. -/
theorem optVal_misspec_sum_bound {W O : Type}
    (ws₁ ws₂ : List (W × Nat)) (obs : W → O) (qPred : W → Bool)
    (eqO : O → O → Bool) (obsVals : List O) (k D : Nat) :
    absDiff (optVal ws₁ obs qPred eqO obsVals k D) (optVal ws₂ obs qPred eqO obsVals k D) ≤
      D * total obsVals (fun o => absDiff (posMass ws₁ obs qPred eqO o) (posMass ws₂ obs qPred eqO o)) +
      k * total obsVals (fun o => absDiff (totMass ws₁ obs eqO o) (totMass ws₂ obs eqO o)) := by
  have h1 := absDiff_total_le_total_absDiff
    (cellOpt ws₁ obs qPred eqO k D) (cellOpt ws₂ obs qPred eqO k D) obsVals
  have h2 : total obsVals (fun o =>
      absDiff (cellOpt ws₁ obs qPred eqO k D o) (cellOpt ws₂ obs qPred eqO k D o)) ≤
      total obsVals (fun o =>
        D * absDiff (posMass ws₁ obs qPred eqO o) (posMass ws₂ obs qPred eqO o) +
        k * absDiff (totMass ws₁ obs eqO o) (totMass ws₂ obs eqO o)) :=
    total_le obsVals fun o _ =>
      cellOpt_misspec_lipschitz ws₁ ws₂ obs qPred eqO k D
        (absDiff (posMass ws₁ obs qPred eqO o) (posMass ws₂ obs qPred eqO o))
        (absDiff (totMass ws₁ obs eqO o) (totMass ws₂ obs eqO o)) o
        (Nat.le_refl _) (Nat.le_refl _)
  have h3 : total obsVals (fun o =>
        D * absDiff (posMass ws₁ obs qPred eqO o) (posMass ws₂ obs qPred eqO o) +
        k * absDiff (totMass ws₁ obs eqO o) (totMass ws₂ obs eqO o)) =
      D * total obsVals (fun o => absDiff (posMass ws₁ obs qPred eqO o) (posMass ws₂ obs qPred eqO o)) +
      k * total obsVals (fun o => absDiff (totMass ws₁ obs eqO o) (totMass ws₂ obs eqO o)) := by
    rw [total_add _ _ obsVals, total_mul, total_mul]
  exact Nat.le_trans h1 (Nat.le_trans h2 (Nat.le_of_eq h3))

theorem total_single_eqBool {O : Type} (eqO : O → O → Bool)
    (eqO_true : ∀ a b, eqO a b = true ↔ a = b) {o₀ : O} {v : Nat} :
    ∀ {os : List O}, Distinct os → o₀ ∈ os → total os (fun o => cond (eqO o₀ o) v 0) = v
  | [], _, mem => nomatch mem
  | o :: os, ⟨fresh, distinctRest⟩, mem => by
    show cond (eqO o₀ o) v 0 + total os (fun o' => cond (eqO o₀ o') v 0) = v
    match mem_cons_cases mem with
    | .inl same =>
      have htrue : eqO o₀ o = true := (eqO_true o₀ o).mpr same
      have hzero : total os (fun o' => cond (eqO o₀ o') v 0) = 0 :=
        total_eq_zero fun o' mem' => by
          have hne : o₀ ≠ o' := fun eq => fresh (same ▸ (eq ▸ mem'))
          have hfalse : eqO o₀ o' = false :=
            ListTests.false_iff_not.mpr fun ht => hne ((eqO_true o₀ o').mp ht)
          rw [hfalse]
          rfl
      rw [htrue, hzero]
      exact Nat.add_zero v
    | .inr later =>
      have hne : o₀ ≠ o := fun eq => fresh (eq ▸ later)
      have hfalse : eqO o₀ o = false :=
        ListTests.false_iff_not.mpr fun ht => hne ((eqO_true o₀ o).mp ht)
      rw [hfalse]
      exact (Nat.zero_add _).trans (total_single_eqBool eqO eqO_true distinctRest later)

theorem cond_total_push {α : Type} (b : Bool) (f : α → Nat) (xs : List α) :
    cond b (total xs f) 0 = total xs (fun x => cond b (f x) 0) :=
  match b with
  | true => rfl
  | false => (total_zero xs).symm

theorem cond_and_swap {O Z : Type} (eqO : O → O → Bool) (eqO_true : ∀ a b, eqO a b = true ↔ a = b)
    (g : O → Z) (eqZ : Z → Z → Bool) (o₀ o : O) (z : Z) (q : Bool) (m : Nat) :
    cond (eqO o₀ o) (cond (eqZ (g o₀) z && q) m 0) 0 =
      cond (eqZ (g o) z) (cond (eqO o₀ o && q) m 0) 0 := by
  cases ho : eqO o₀ o with
  | true =>
    have heq : o₀ = o := (eqO_true o₀ o).mp ho
    rw [heq]
    cases eqZ (g o) z <;> cases q <;> rfl
  | false =>
    cases eqZ (g o) z <;> cases q <;> rfl

theorem cond_swap_tot {O Z : Type} (eqO : O → O → Bool) (eqO_true : ∀ a b, eqO a b = true ↔ a = b)
    (g : O → Z) (eqZ : Z → Z → Bool) (o₀ o : O) (z : Z) (m : Nat) :
    cond (eqO o₀ o) (cond (eqZ (g o₀) z) m 0) 0 =
      cond (eqZ (g o) z) (cond (eqO o₀ o) m 0) 0 := by
  cases ho : eqO o₀ o with
  | true =>
    have heq : o₀ = o := (eqO_true o₀ o).mp ho
    rw [heq]
    cases eqZ (g o) z <;> rfl
  | false =>
    cases eqZ (g o) z <;> rfl

theorem posMass_coarse_decomp {W O Z : Type} (ws : List (W × Nat)) (obs : W → O) (g : O → Z)
    (qPred : W → Bool) (eqO : O → O → Bool) (eqO_true : ∀ a b, eqO a b = true ↔ a = b)
    (eqZ : Z → Z → Bool) {obsVals : List O} (dObs : Distinct obsVals)
    (coversObs : ∀ e, e ∈ ws → obs e.1 ∈ obsVals) (z : Z) :
    posMass ws (fun w => g (obs w)) qPred eqZ z =
      total obsVals (fun o => cond (eqZ (g o) z) (posMass ws obs qPred eqO o) 0) := by
  unfold posMass
  have h1 : total ws (fun e => cond (eqZ (g (obs e.1)) z && qPred e.1) e.2 0) =
      total ws (fun e => total obsVals fun o => cond (eqO (obs e.1) o) (cond (eqZ (g (obs e.1)) z && qPred e.1) e.2 0) 0) :=
    total_congr_on fun e mem => (total_single_eqBool eqO eqO_true dObs (coversObs e mem)).symm
  have h2 : total ws (fun e => total obsVals fun o => cond (eqO (obs e.1) o) (cond (eqZ (g (obs e.1)) z && qPred e.1) e.2 0) 0) =
      total ws (fun e => total obsVals fun o => cond (eqZ (g o) z) (cond (eqO (obs e.1) o && qPred e.1) e.2 0) 0) :=
    total_congr_on fun e _ => total_congr_on fun o _ =>
      cond_and_swap eqO eqO_true g eqZ (obs e.1) o z (qPred e.1) e.2
  have h3 := total_swap (fun (e : W × Nat) (o : O) =>
    cond (eqZ (g o) z) (cond (eqO (obs e.1) o && qPred e.1) e.2 0) 0) obsVals ws
  have h4 : total obsVals (fun o => total ws fun e => cond (eqZ (g o) z) (cond (eqO (obs e.1) o && qPred e.1) e.2 0) 0) =
      total obsVals (fun o => cond (eqZ (g o) z) (total ws fun e => cond (eqO (obs e.1) o && qPred e.1) e.2 0) 0) :=
    total_congr_on fun o _ => (cond_total_push (eqZ (g o) z) _ ws).symm
  exact h1.trans (h2.trans (h3.trans h4))

theorem totMass_coarse_decomp {W O Z : Type} (ws : List (W × Nat)) (obs : W → O) (g : O → Z)
    (eqO : O → O → Bool) (eqO_true : ∀ a b, eqO a b = true ↔ a = b)
    (eqZ : Z → Z → Bool) {obsVals : List O} (dObs : Distinct obsVals)
    (coversObs : ∀ e, e ∈ ws → obs e.1 ∈ obsVals) (z : Z) :
    totMass ws (fun w => g (obs w)) eqZ z =
      total obsVals (fun o => cond (eqZ (g o) z) (totMass ws obs eqO o) 0) := by
  unfold totMass
  have h1 : total ws (fun e => cond (eqZ (g (obs e.1)) z) e.2 0) =
      total ws (fun e => total obsVals fun o => cond (eqO (obs e.1) o) (cond (eqZ (g (obs e.1)) z) e.2 0) 0) :=
    total_congr_on fun e mem => (total_single_eqBool eqO eqO_true dObs (coversObs e mem)).symm
  have h2 : total ws (fun e => total obsVals fun o => cond (eqO (obs e.1) o) (cond (eqZ (g (obs e.1)) z) e.2 0) 0) =
      total ws (fun e => total obsVals fun o => cond (eqZ (g o) z) (cond (eqO (obs e.1) o) e.2 0) 0) :=
    total_congr_on fun e _ => total_congr_on fun o _ =>
      cond_swap_tot eqO eqO_true g eqZ (obs e.1) o z e.2
  have h3 := total_swap (fun (e : W × Nat) (o : O) =>
    cond (eqZ (g o) z) (cond (eqO (obs e.1) o) e.2 0) 0) obsVals ws
  have h4 : total obsVals (fun o => total ws fun e => cond (eqZ (g o) z) (cond (eqO (obs e.1) o) e.2 0) 0) =
      total obsVals (fun o => cond (eqZ (g o) z) (total ws fun e => cond (eqO (obs e.1) o) e.2 0) 0) :=
    total_congr_on fun o _ => (cond_total_push (eqZ (g o) z) _ ws).symm
  exact h1.trans (h2.trans (h3.trans h4))

theorem absDiff_cond_zero (b : Bool) (x y : Nat) :
    absDiff (cond b x 0) (cond b y 0) = cond b (absDiff x y) 0 := by
  cases b with
  | true => rfl
  | false => exact absDiff_self 0

/-- **Coarsening L1 Contraction (`coarsened_absDiff_sum_le`):**
Under any coarsening map `g : O → Z` covering `obsVals` into `zVals`, the L1 positive-mass and
total-mass discrepancies on the coarse partition `zVals` are at most those on `obsVals`. -/
theorem coarsened_absDiff_sum_le {W O Z : Type}
    (ws₁ ws₂ : List (W × Nat)) (obs : W → O) (g : O → Z) (qPred : W → Bool)
    (eqO : O → O → Bool) (eqO_true : ∀ a b, eqO a b = true ↔ a = b)
    (eqZ : Z → Z → Bool) (eqZ_true : ∀ a b, eqZ a b = true ↔ a = b)
    {obsVals : List O} {zVals : List Z}
    (dObs : Distinct obsVals) (dZ : Distinct zVals)
    (cov₁ : ∀ e, e ∈ ws₁ → obs e.1 ∈ obsVals)
    (cov₂ : ∀ e, e ∈ ws₂ → obs e.1 ∈ obsVals)
    (covZ : ∀ o, o ∈ obsVals → g o ∈ zVals) :
    total zVals (fun z => absDiff (posMass ws₁ (fun w => g (obs w)) qPred eqZ z)
        (posMass ws₂ (fun w => g (obs w)) qPred eqZ z)) ≤
      total obsVals (fun o => absDiff (posMass ws₁ obs qPred eqO o) (posMass ws₂ obs qPred eqO o)) ∧
    total zVals (fun z => absDiff (totMass ws₁ (fun w => g (obs w)) eqZ z)
        (totMass ws₂ (fun w => g (obs w)) eqZ z)) ≤
      total obsVals (fun o => absDiff (totMass ws₁ obs eqO o) (totMass ws₂ obs eqO o)) := by
  constructor
  · have hpoint : ∀ z, absDiff (posMass ws₁ (fun w => g (obs w)) qPred eqZ z)
        (posMass ws₂ (fun w => g (obs w)) qPred eqZ z) ≤
        total obsVals (fun o => cond (eqZ (g o) z)
          (absDiff (posMass ws₁ obs qPred eqO o) (posMass ws₂ obs qPred eqO o)) 0) := by
      intro z
      rw [posMass_coarse_decomp ws₁ obs g qPred eqO eqO_true eqZ dObs cov₁ z,
          posMass_coarse_decomp ws₂ obs g qPred eqO eqO_true eqZ dObs cov₂ z]
      have htot := absDiff_total_le_total_absDiff
        (fun o => cond (eqZ (g o) z) (posMass ws₁ obs qPred eqO o) 0)
        (fun o => cond (eqZ (g o) z) (posMass ws₂ obs qPred eqO o) 0) obsVals
      have hcongr : total obsVals (fun o =>
            absDiff (cond (eqZ (g o) z) (posMass ws₁ obs qPred eqO o) 0)
              (cond (eqZ (g o) z) (posMass ws₂ obs qPred eqO o) 0)) =
          total obsVals (fun o => cond (eqZ (g o) z)
            (absDiff (posMass ws₁ obs qPred eqO o) (posMass ws₂ obs qPred eqO o)) 0) :=
        total_congr_on fun o _ => absDiff_cond_zero (eqZ (g o) z) _ _
      exact Nat.le_trans htot (Nat.le_of_eq hcongr)
    have hsum := total_le zVals fun z _ => hpoint z
    have hswap := total_swap (fun z o => cond (eqZ (g o) z)
      (absDiff (posMass ws₁ obs qPred eqO o) (posMass ws₂ obs qPred eqO o)) 0) obsVals zVals
    have hcollapse : total obsVals (fun o => total zVals fun z => cond (eqZ (g o) z)
          (absDiff (posMass ws₁ obs qPred eqO o) (posMass ws₂ obs qPred eqO o)) 0) =
        total obsVals (fun o => absDiff (posMass ws₁ obs qPred eqO o) (posMass ws₂ obs qPred eqO o)) :=
      total_congr_on fun o mem => total_single_eqBool eqZ eqZ_true dZ (covZ o mem)
    exact Nat.le_trans hsum (Nat.le_of_eq (hswap.trans hcollapse))
  · have hpoint : ∀ z, absDiff (totMass ws₁ (fun w => g (obs w)) eqZ z)
        (totMass ws₂ (fun w => g (obs w)) eqZ z) ≤
        total obsVals (fun o => cond (eqZ (g o) z)
          (absDiff (totMass ws₁ obs eqO o) (totMass ws₂ obs eqO o)) 0) := by
      intro z
      rw [totMass_coarse_decomp ws₁ obs g eqO eqO_true eqZ dObs cov₁ z,
          totMass_coarse_decomp ws₂ obs g eqO eqO_true eqZ dObs cov₂ z]
      have htot := absDiff_total_le_total_absDiff
        (fun o => cond (eqZ (g o) z) (totMass ws₁ obs eqO o) 0)
        (fun o => cond (eqZ (g o) z) (totMass ws₂ obs eqO o) 0) obsVals
      have hcongr : total obsVals (fun o =>
            absDiff (cond (eqZ (g o) z) (totMass ws₁ obs eqO o) 0)
              (cond (eqZ (g o) z) (totMass ws₂ obs eqO o) 0)) =
          total obsVals (fun o => cond (eqZ (g o) z)
            (absDiff (totMass ws₁ obs eqO o) (totMass ws₂ obs eqO o)) 0) :=
        total_congr_on fun o _ => absDiff_cond_zero (eqZ (g o) z) _ _
      exact Nat.le_trans htot (Nat.le_of_eq hcongr)
    have hsum := total_le zVals fun z _ => hpoint z
    have hswap := total_swap (fun z o => cond (eqZ (g o) z)
      (absDiff (totMass ws₁ obs eqO o) (totMass ws₂ obs eqO o)) 0) obsVals zVals
    have hcollapse : total obsVals (fun o => total zVals fun z => cond (eqZ (g o) z)
          (absDiff (totMass ws₁ obs eqO o) (totMass ws₂ obs eqO o)) 0) =
        total obsVals (fun o => absDiff (totMass ws₁ obs eqO o) (totMass ws₂ obs eqO o)) :=
      total_congr_on fun o mem => total_single_eqBool eqZ eqZ_true dZ (covZ o mem)
    exact Nat.le_trans hsum (Nat.le_of_eq (hswap.trans hcollapse))

/-- **Coarsening Gap Survival (`coarsening_gap_survives_misspec`):**
If the empirical fine-vs-coarse option-value gap `empFine - empCoarse` strictly exceeds
`fineShift + coarseShift`, then the true table strictly preserves `trueCoarse < trueFine` with
exact lower bound `(empFine - empCoarse) - (fineShift + coarseShift) ≤ trueFine - trueCoarse`. -/
theorem coarsening_gap_survives_misspec
    {empFine empCoarse trueFine trueCoarse fineShift coarseShift : Nat}
    (hFine : absDiff empFine trueFine ≤ fineShift)
    (hCoarse : absDiff empCoarse trueCoarse ≤ coarseShift)
    (hGap : fineShift + coarseShift < empFine - empCoarse) :
    trueCoarse < trueFine ∧
      (empFine - empCoarse) - (fineShift + coarseShift) ≤ trueFine - trueCoarse := by
  obtain ⟨hEF, _⟩ := (absDiff_le_iff empFine trueFine fineShift).mp hFine
  obtain ⟨_, hCE⟩ := (absDiff_le_iff empCoarse trueCoarse coarseShift).mp hCoarse
  have hCoarseLeFine : empCoarse ≤ empFine :=
    match Nat.lt_or_ge empCoarse empFine with
    | .inl lt => Nat.le_of_lt lt
    | .inr ge =>
      absurd (sub_eq_zero_of_le ge ▸ hGap : fineShift + coarseShift < 0) (Nat.not_lt_zero _)
  have hPosMargin : 0 < (empFine - empCoarse) - (fineShift + coarseShift) :=
    SupportGated.sub_pos_of_lt hGap
  have hChain : trueCoarse + (empFine - empCoarse) ≤ trueFine + (fineShift + coarseShift) := by
    calc trueCoarse + (empFine - empCoarse)
        ≤ (empCoarse + coarseShift) + (empFine - empCoarse) := Nat.add_le_add_right hCE _
      _ = (empCoarse + (empFine - empCoarse)) + coarseShift := Nat.add_right_comm _ _ _
      _ = empFine + coarseShift := congrArg (· + coarseShift) (add_sub_of_le hCoarseLeFine)
      _ ≤ (trueFine + fineShift) + coarseShift := Nat.add_le_add_right hEF _
      _ = trueFine + (fineShift + coarseShift) := Nat.add_assoc _ _ _
  have hGapDecomp : empFine - empCoarse =
      ((empFine - empCoarse) - (fineShift + coarseShift)) + (fineShift + coarseShift) :=
    (Naturals.sub_add_cancel (Nat.le_of_lt hGap)).symm
  have hCancel : trueCoarse + ((empFine - empCoarse) - (fineShift + coarseShift)) ≤ trueFine :=
    le_of_add_le_add_right (fineShift + coarseShift)
      (Nat.le_trans (Nat.le_of_eq ((Nat.add_assoc _ _ _).trans (congrArg (trueCoarse + ·) hGapDecomp.symm)))
        hChain)
  have hLt : trueCoarse < trueFine :=
    Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hPosMargin) hCancel
  have hDiff : (empFine - empCoarse) - (fineShift + coarseShift) ≤ trueFine - trueCoarse :=
    Naturals.le_sub_of_add_le hCancel
  exact ⟨hLt, hDiff⟩

/-- Equality test on `Unit`. -/
def unitEq (_ _ : Unit) : Bool := true

theorem unitEq_true_iff : ∀ a b : Unit, unitEq a b = true ↔ a = b
  | (), () => ⟨fun _ => rfl, fun _ => rfl⟩

/-- Equality test on `Bool`. -/
def boolEq : Bool → Bool → Bool
  | true, true => true
  | true, false => false
  | false, true => false
  | false, false => true

theorem boolEq_true_iff : ∀ a b : Bool, boolEq a b = true ↔ a = b
  | true, true => ⟨fun _ => rfl, fun _ => rfl⟩
  | true, false => ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩
  | false, true => ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩
  | false, false => ⟨fun _ => rfl, fun _ => rfl⟩

theorem distinct_bools : Distinct [false, true] :=
  And.intro
    (fun mem => match mem_cons_cases mem with
      | .inl h => Bool.noConfusion h
      | .inr m => nomatch m)
    (And.intro (fun m => nomatch m) trivial)

theorem distinct_unit : Distinct [()] :=
  And.intro (fun m => nomatch m) trivial

theorem mem_false_true (b : Bool) : b ∈ [false, true] :=
  match b with
  | false => .head _
  | true => .tail _ (.head _)

theorem mem_unit (u : Unit) : u ∈ [()] :=
  match u with
  | () => .head _

/-- Scaled `(0.6, 0.9) ↦ 0.75` weight table (totals `20, 20`, total `40`). -/
def wsScaled : List ((Bool × Bool) × Nat) :=
  [((false, true), 12), ((false, false), 8), ((true, true), 18), ((true, false), 2)]

/-- Unscaled `(0.6, 0.9) ↦ 0.75` weight table (totals `10, 10`, total `20`). -/
def wsUnscaled : List ((Bool × Bool) × Nat) :=
  [((false, true), 6), ((false, false), 4), ((true, true), 9), ((true, false), 1)]

/-- Admissible `posL1 = 2, totL1 = 0` perturbation collapsing `wsUnscaled` gap to `0`. -/
def wsUnscaledCollapsed : List ((Bool × Bool) × Nat) :=
  [((false, true), 6), ((false, false), 4), ((true, true), 7), ((true, false), 3)]

/-- Admissible `posL1 = 1, totL1 = 1` perturbation collapsing `wsUnscaled` gap to `0`. -/
def wsUnscaledCollapsedMixed : List ((Bool × Bool) × Nat) :=
  [((false, true), 6), ((false, false), 4), ((true, true), 8), ((true, false), 3)]

/-- Admissible `posL1 = 2, totL1 = 0` perturbation on `wsScaled` leaving positive gap `4`. -/
def wsScaledPerturbed2 : List ((Bool × Bool) × Nat) :=
  [((false, true), 12), ((false, false), 8), ((true, true), 16), ((true, false), 4)]

/-- **Part 1 Tight Witness — Scaled Certification (`optVal_misspec_tight_witness_cert`):**
At threshold `(k = 3, D = 4)` and `posL1 = 1, totL1 = 0`, `wsScaled` has fine `optVal = 12`,
coarse `optVal = 0` (gap `12`), worst-case envelope shift `4 + 4 = 8 < 12`, so EVERY `wsTrue`
within `posL1 ≤ 1, totL1 = 0` keeps `optVal_coarse < optVal_fine` with gap `≥ 4`. -/
theorem optVal_misspec_tight_witness_cert :
    optVal wsScaled Prod.fst Prod.snd boolEq [false, true] 3 4 = 12 ∧
    optVal wsScaled (fun _ => ()) Prod.snd unitEq [()] 3 4 = 0 ∧
    ∀ wsTrue : List ((Bool × Bool) × Nat),
      total [false, true] (fun o =>
        absDiff (posMass wsScaled Prod.fst Prod.snd boolEq o)
          (posMass wsTrue Prod.fst Prod.snd boolEq o)) ≤ 1 →
      total [false, true] (fun o =>
        absDiff (totMass wsScaled Prod.fst boolEq o)
          (totMass wsTrue Prod.fst boolEq o)) = 0 →
      optVal wsTrue (fun _ => ()) Prod.snd unitEq [()] 3 4 <
        optVal wsTrue Prod.fst Prod.snd boolEq [false, true] 3 4 ∧
      4 ≤ optVal wsTrue Prod.fst Prod.snd boolEq [false, true] 3 4 -
        optVal wsTrue (fun _ => ()) Prod.snd unitEq [()] 3 4 := by
  refine ⟨rfl, rfl, fun wsTrue hPos hTot => ?_⟩
  have hFineShift : absDiff
      (optVal wsScaled Prod.fst Prod.snd boolEq [false, true] 3 4)
      (optVal wsTrue Prod.fst Prod.snd boolEq [false, true] 3 4) ≤ 4 := by
    have hb := optVal_misspec_sum_bound wsScaled wsTrue Prod.fst Prod.snd boolEq [false, true] 3 4
    have h4 : 4 * total [false, true] (fun o =>
        absDiff (posMass wsScaled Prod.fst Prod.snd boolEq o)
          (posMass wsTrue Prod.fst Prod.snd boolEq o)) +
        3 * total [false, true] (fun o =>
          absDiff (totMass wsScaled Prod.fst boolEq o)
            (totMass wsTrue Prod.fst boolEq o)) ≤ 4 := by
      rw [hTot, Nat.mul_zero, Nat.add_zero]
      exact Nat.le_trans (Nat.mul_le_mul_left 4 hPos) (Nat.le_refl 4)
    exact Nat.le_trans hb h4
  have hCoarse := coarsened_absDiff_sum_le wsScaled wsTrue Prod.fst (fun _ => ()) Prod.snd
    boolEq boolEq_true_iff unitEq unitEq_true_iff distinct_bools distinct_unit
    (fun e _ => mem_false_true e.1.1) (fun e _ => mem_false_true e.1.1) (fun o _ => mem_unit ())
  have hCoarsePos : total [()] (fun z =>
      absDiff (posMass wsScaled (fun _ => ()) Prod.snd unitEq z)
        (posMass wsTrue (fun _ => ()) Prod.snd unitEq z)) ≤ 1 :=
    Nat.le_trans hCoarse.1 hPos
  have hCoarseTot : total [()] (fun z =>
      absDiff (totMass wsScaled (fun _ => ()) unitEq z)
        (totMass wsTrue (fun _ => ()) unitEq z)) = 0 :=
    Nat.eq_zero_of_le_zero (Nat.le_trans hCoarse.2 (Nat.le_of_eq hTot))
  have hCoarseShift : absDiff
      (optVal wsScaled (fun _ => ()) Prod.snd unitEq [()] 3 4)
      (optVal wsTrue (fun _ => ()) Prod.snd unitEq [()] 3 4) ≤ 4 := by
    have hb := optVal_misspec_sum_bound wsScaled wsTrue (fun _ => ()) Prod.snd unitEq [()] 3 4
    have h4 : 4 * total [()] (fun z =>
        absDiff (posMass wsScaled (fun _ => ()) Prod.snd unitEq z)
          (posMass wsTrue (fun _ => ()) Prod.snd unitEq z)) +
        3 * total [()] (fun z =>
          absDiff (totMass wsScaled (fun _ => ()) unitEq z)
            (totMass wsTrue (fun _ => ()) unitEq z)) ≤ 4 := by
      rw [hCoarseTot, Nat.mul_zero, Nat.add_zero]
      exact Nat.le_trans (Nat.mul_le_mul_left 4 hCoarsePos) (Nat.le_refl 4)
    exact Nat.le_trans hb h4
  exact coarsening_gap_survives_misspec hFineShift hCoarseShift
    (by show 4 + 4 < 12 - 0; exact Nat.lt_of_succ_le (Nat.le_of_succ_le (Nat.le_of_succ_le (Nat.le_of_succ_le (Nat.le_refl 12)))))

/-- **Part 1 Tight Witness — Unscaled Failure & Collapse (`optVal_misspec_tight_witness`):**
Combines scaled certification with unscaled failure: `wsUnscaled` has gap `6 ≤ 8` (failing the
`posL1 = 1` envelope threshold `8 < gap`), collapses to `0 = 0` at `posL1 = 2, totL1 = 0`
(`wsUnscaledCollapsed`) and at `posL1 = 1, totL1 = 1` (`wsUnscaledCollapsedMixed`), while
`wsScaledPerturbed2` still maintains `0 < 4` under `posL1 = 2, totL1 = 0`. -/
theorem optVal_misspec_tight_witness :
    (optVal wsScaled Prod.fst Prod.snd boolEq [false, true] 3 4 = 12 ∧
     optVal wsScaled (fun _ => ()) Prod.snd unitEq [()] 3 4 = 0 ∧
     ∀ wsTrue : List ((Bool × Bool) × Nat),
       total [false, true] (fun o =>
         absDiff (posMass wsScaled Prod.fst Prod.snd boolEq o)
           (posMass wsTrue Prod.fst Prod.snd boolEq o)) ≤ 1 →
       total [false, true] (fun o =>
         absDiff (totMass wsScaled Prod.fst boolEq o)
           (totMass wsTrue Prod.fst boolEq o)) = 0 →
       optVal wsTrue (fun _ => ()) Prod.snd unitEq [()] 3 4 <
         optVal wsTrue Prod.fst Prod.snd boolEq [false, true] 3 4 ∧
       4 ≤ optVal wsTrue Prod.fst Prod.snd boolEq [false, true] 3 4 -
         optVal wsTrue (fun _ => ()) Prod.snd unitEq [()] 3 4) ∧
    (optVal wsUnscaled Prod.fst Prod.snd boolEq [false, true] 3 4 = 6 ∧
     optVal wsUnscaled (fun _ => ()) Prod.snd unitEq [()] 3 4 = 0 ∧
     optVal wsUnscaled Prod.fst Prod.snd boolEq [false, true] 3 4 -
       optVal wsUnscaled (fun _ => ()) Prod.snd unitEq [()] 3 4 ≤ 2 * (4 * 1)) ∧
    (total [false, true] (fun o =>
       absDiff (posMass wsUnscaled Prod.fst Prod.snd boolEq o)
         (posMass wsUnscaledCollapsed Prod.fst Prod.snd boolEq o)) = 2 ∧
     total [false, true] (fun o =>
       absDiff (totMass wsUnscaled Prod.fst boolEq o)
         (totMass wsUnscaledCollapsed Prod.fst boolEq o)) = 0 ∧
     optVal wsUnscaledCollapsed Prod.fst Prod.snd boolEq [false, true] 3 4 = 0 ∧
     optVal wsUnscaledCollapsed (fun _ => ()) Prod.snd unitEq [()] 3 4 = 0) ∧
    (total [false, true] (fun o =>
       absDiff (posMass wsUnscaled Prod.fst Prod.snd boolEq o)
         (posMass wsUnscaledCollapsedMixed Prod.fst Prod.snd boolEq o)) = 1 ∧
     total [false, true] (fun o =>
       absDiff (totMass wsUnscaled Prod.fst boolEq o)
         (totMass wsUnscaledCollapsedMixed Prod.fst boolEq o)) = 1 ∧
     optVal wsUnscaledCollapsedMixed Prod.fst Prod.snd boolEq [false, true] 3 4 = 0 ∧
     optVal wsUnscaledCollapsedMixed (fun _ => ()) Prod.snd unitEq [()] 3 4 = 0) ∧
    (total [false, true] (fun o =>
       absDiff (posMass wsScaled Prod.fst Prod.snd boolEq o)
         (posMass wsScaledPerturbed2 Prod.fst Prod.snd boolEq o)) = 2 ∧
     optVal wsScaledPerturbed2 Prod.fst Prod.snd boolEq [false, true] 3 4 = 4 ∧
     optVal wsScaledPerturbed2 (fun _ => ()) Prod.snd unitEq [()] 3 4 = 0) :=
  ⟨optVal_misspec_tight_witness_cert,
   ⟨rfl, rfl, Nat.le_trans (Nat.le_succ 6) (Nat.le_succ 7)⟩,
   ⟨rfl, rfl, rfl, rfl⟩,
   ⟨rfl, rfl, rfl, rfl⟩,
   ⟨rfl, rfl, rfl⟩⟩

/-! ## Part 2: Graded `σ`-Slack `SafeHandoff` -/

/-- Decidable `≤` on `Nat` without `propext`. -/
def natLeBool : Nat → Nat → Bool
  | 0, 0 => true
  | 0, _ + 1 => true
  | _ + 1, 0 => false
  | a + 1, b + 1 => natLeBool a b

theorem natLeBool_true_iff : ∀ {a b : Nat}, natLeBool a b = true ↔ a ≤ b
  | 0, 0 => ⟨fun _ => Nat.le_refl 0, fun _ => rfl⟩
  | 0, b + 1 => ⟨fun _ => Nat.zero_le (b + 1), fun _ => rfl⟩
  | a + 1, 0 => ⟨fun h => Bool.noConfusion h, fun le => absurd le (Nat.not_succ_le_zero a)⟩
  | a + 1, b + 1 =>
    (natLeBool_true_iff (a := a) (b := b)).trans
      ⟨fun h => Nat.succ_le_succ h, fun h => Nat.le_of_succ_le_succ h⟩

theorem natLeBool_false_iff : ∀ {a b : Nat}, natLeBool a b = false ↔ b < a
  | 0, 0 => ⟨fun h => Bool.noConfusion h, fun lt => absurd lt (Nat.lt_irrefl 0)⟩
  | 0, _ + 1 => ⟨fun h => Bool.noConfusion h, fun lt => absurd lt (Nat.not_lt_zero _)⟩
  | a + 1, 0 => ⟨fun _ => Nat.succ_pos a, fun _ => rfl⟩
  | a + 1, b + 1 =>
    (natLeBool_false_iff (a := a) (b := b)).trans
      ⟨fun h => Nat.succ_lt_succ h, fun h => Nat.lt_of_succ_lt_succ h⟩

/-- Graded `σ`-slack handoff safety: any request admitted by `allow (enc r) q` for `r ≤ B`
exceeds the true reserve `r` by at most `σ`. -/
def SlackSafeHandoff (B σ : Nat) (enc : Nat → Nat) (allow : Nat → Nat → Bool) : Prop :=
  ∀ r q, r ≤ B → allow (enc r) q = true → q ≤ r + σ

/-- Count of genuinely safe requests `q ≤ r` rejected by `allow (enc r) q`. -/
def handoffLoss (enc : Nat → Nat) (allow : Nat → Nat → Bool) (r : Nat) : Nat :=
  total (downFrom r) fun q => cond (allow (enc r) q) 0 1

/-- Descending range helper `[lo + k - 1, ..., lo]` of length `k`. -/
def descRangeAux (lo : Nat) : Nat → List Nat
  | 0 => []
  | k + 1 => (lo + k) :: descRangeAux lo k

/-- Descending range `[lo, ..., hi]` (`[]` if `hi < lo`). -/
def descRange (lo hi : Nat) : List Nat :=
  cond (natLeBool lo hi) (descRangeAux lo (hi + 1 - lo)) []

theorem length_descRangeAux (lo : Nat) : ∀ k : Nat, (descRangeAux lo k).length = k
  | 0 => rfl
  | k + 1 => congrArg Nat.succ (length_descRangeAux lo k)

theorem mem_descRangeAux_iff (lo : Nat) :
    ∀ {k x : Nat}, x ∈ descRangeAux lo k ↔ lo ≤ x ∧ x < lo + k
  | 0, _ => Iff.intro (fun m => nomatch m)
      (fun ⟨h1, h2⟩ => absurd (Nat.lt_of_le_of_lt h1 (Nat.lt_of_lt_of_eq h2 (Nat.add_zero lo))) (Nat.lt_irrefl lo))
  | k + 1, x => by
    show x ∈ (lo + k) :: descRangeAux lo k ↔ lo ≤ x ∧ x < lo + (k + 1)
    constructor
    · intro m
      match mem_cons_cases m with
      | .inl same =>
        subst same
        exact ⟨Nat.le_add_right lo k, Nat.lt_succ_of_le (Nat.le_refl (lo + k))⟩
      | .inr rest =>
        obtain ⟨h1, h2⟩ := (mem_descRangeAux_iff lo).mp rest
        exact ⟨h1, Nat.lt_succ_of_lt h2⟩
    · intro ⟨h1, h2⟩
      have hle : x ≤ lo + k := Nat.le_of_lt_succ h2
      match Nat.eq_or_lt_of_le hle with
      | .inl same => exact same ▸ .head _
      | .inr lt => exact .tail _ ((mem_descRangeAux_iff lo).mpr ⟨h1, lt⟩)

theorem distinct_descRangeAux (lo : Nat) : ∀ k : Nat, Distinct (descRangeAux lo k)
  | 0 => trivial
  | k + 1 =>
    And.intro
      (fun mem =>
        have h := ((mem_descRangeAux_iff lo).mp mem).2
        Nat.lt_irrefl (lo + k) h)
      (distinct_descRangeAux lo k)

theorem mem_descRange_iff {lo hi x : Nat} :
    x ∈ descRange lo hi ↔ lo ≤ x ∧ x ≤ hi := by
  unfold descRange
  cases h : natLeBool lo hi with
  | true =>
    have hle : lo ≤ hi := natLeBool_true_iff.mp h
    have hadd : lo + (hi + 1 - lo) = hi + 1 :=
      add_sub_of_le (Nat.le_trans hle (Nat.le_succ hi))
    refine (mem_descRangeAux_iff lo).trans ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩
    · rw [hadd] at h2
      exact ⟨h1, Nat.le_of_lt_succ h2⟩
    · rw [hadd]
      exact ⟨h1, Nat.lt_succ_of_le h2⟩
  | false =>
    have hlt : hi < lo := natLeBool_false_iff.mp h
    exact Iff.intro (fun m => nomatch m) (fun ⟨h1, h2⟩ => absurd (Nat.le_trans h1 h2) (Nat.not_le_of_gt hlt))

theorem distinct_descRange (lo hi : Nat) : Distinct (descRange lo hi) := by
  unfold descRange
  cases natLeBool lo hi with
  | true => exact distinct_descRangeAux lo (hi + 1 - lo)
  | false => exact trivial

theorem length_descRange_of_le {lo hi : Nat} (hle : lo ≤ hi) :
    (descRange lo hi).length = hi + 1 - lo := by
  unfold descRange
  rw [natLeBool_true_iff.mpr hle]
  exact length_descRangeAux lo (hi + 1 - lo)

theorem distinct_downFrom : ∀ r : Nat, Distinct (downFrom r)
  | 0 => And.intro (fun m => nomatch m) trivial
  | r + 1 =>
    And.intro (fun mem => Nat.not_succ_le_self r (le_of_mem_downFrom mem))
      (distinct_downFrom r)

theorem total_cond_one_append (g : Nat → Bool) :
    ∀ p q : List Nat,
      total (p ++ q) (fun x => cond (g x) 1 0) =
        total p (fun x => cond (g x) 1 0) + total q (fun x => cond (g x) 1 0)
  | [], _ => (Nat.zero_add _).symm
  | a :: p, q =>
    (congrArg (cond (g a) 1 0 + ·) (total_cond_one_append g p q)).trans
      (Nat.add_assoc _ _ _).symm

theorem count_bool_le_of_sub {f g : Nat → Bool} :
    ∀ {l m : List Nat}, Distinct l → Distinct m →
      (∀ x, x ∈ l → f x = true → x ∈ m ∧ g x = true) →
      total l (fun x => cond (f x) 1 0) ≤ total m (fun x => cond (g x) 1 0)
  | [], m, _, _, _ => Nat.zero_le _
  | a :: l, m, ⟨fresh, distinctL⟩, distinctM, sub =>
    match hf : f a with
    | false => by
      have ih := count_bool_le_of_sub distinctL distinctM fun x mem hx => sub x (.tail a mem) hx
      show cond (f a) 1 0 + total l (fun x => cond (f x) 1 0) ≤ total m (fun x => cond (g x) 1 0)
      rw [hf]
      exact Nat.le_trans (Nat.le_of_eq (Nat.zero_add _)) ih
    | true =>
      match sub a (.head l) hf with
      | ⟨memM, hg⟩ =>
        match List.append_of_mem memM with
        | ⟨p, s, split⟩ =>
          have ih : total l (fun x => cond (f x) 1 0) ≤
              total (p ++ s) (fun x => cond (g x) 1 0) :=
            count_bool_le_of_sub distinctL (distinct_remove (split ▸ distinctM))
              fun x memX hx =>
                match sub x (.tail a memX) hx with
                | ⟨inM, gx⟩ =>
                  have hne : ¬ x = a := fun same => fresh (same ▸ memX)
                  ⟨mem_remove hne (split ▸ inM), gx⟩
          have hm : total m (fun x => cond (g x) 1 0) =
              total (p ++ s) (fun x => cond (g x) 1 0) + 1 := by
            calc total m (fun x => cond (g x) 1 0)
                = total (p ++ a :: s) (fun x => cond (g x) 1 0) := congrArg (total · _) split
              _ = total p (fun x => cond (g x) 1 0) +
                    (cond (g a) 1 0 + total s (fun x => cond (g x) 1 0)) :=
                  total_cond_one_append g p (a :: s)
              _ = total p (fun x => cond (g x) 1 0) +
                    (total s (fun x => cond (g x) 1 0) + 1) := by
                  rw [hg]
                  exact congrArg (total p (fun x => cond (g x) 1 0) + ·) (Nat.add_comm 1 _)
              _ = (total p (fun x => cond (g x) 1 0) +
                    total s (fun x => cond (g x) 1 0)) + 1 := (Nat.add_assoc _ _ _).symm
              _ = total (p ++ s) (fun x => cond (g x) 1 0) + 1 :=
                  congrArg (· + 1) (total_cond_one_append g p s).symm
          have hstep : cond (f a) 1 0 + total l (fun x => cond (f x) 1 0) ≤
              total (p ++ s) (fun x => cond (g x) 1 0) + 1 := by
            rw [hf]
            exact Nat.le_trans (Nat.le_of_eq (Nat.add_comm 1 _)) (Nat.succ_le_succ ih)
          Nat.le_trans hstep (Nat.le_of_eq hm.symm)

theorem total_ones_eq_length {α : Type} : ∀ xs : List α, total xs (fun _ => 1) = xs.length
  | [] => rfl
  | _ :: xs => (congrArg (1 + ·) (total_ones_eq_length xs)).trans (Nat.add_comm 1 xs.length)

theorem handoffLoss_eq_not_count (enc : Nat → Nat) (allow : Nat → Nat → Bool) (r : Nat) :
    handoffLoss enc allow r = total (downFrom r) (fun q => cond (!(allow (enc r) q)) 1 0) :=
  total_congr_on fun q _ => by cases allow (enc r) q <;> rfl

/-- **Constructive Graded-Slack Safety-or-Loss Dichotomy (`slack_handoff_safety_or_loss_constructive`):**
For ANY `B, σ, M > 0`, ANY encoder `enc` with image `< M` on `r ≤ B`, and ANY boolean gate `allow`,
constructively EITHER some `r₀ ≤ B` admits an unsafe request `q > r₀ + σ`, OR some `r₁ ≤ B` rejects
at least `B / M - σ` genuinely safe requests (`q ≤ r₁`). -/
theorem sub_le_sub_right_nat {a b : Nat} (hle : a ≤ b) (c : Nat) : a - c ≤ b - c :=
  Naturals.sub_le_of_le_add (Nat.le_trans hle (CoreHelpers.le_add_sub_self_nat b c))

theorem sub_sub_self_of_le {r d : Nat} (hle : d ≤ r) : r - (r - d) = d :=
  add_right_cancel (r - d)
    ((Naturals.sub_add_cancel (Nat.sub_le r d)).trans (Naturals.add_sub_of_le hle).symm)

theorem slack_handoff_safety_or_loss_constructive (B σ M : Nat) (hM : 0 < M)
    (enc : Nat → Nat) (allow : Nat → Nat → Bool)
    (hRange : ∀ r, r ≤ B → enc r < M) :
    (∃ r₀ q, r₀ ≤ B ∧ allow (enc r₀) q = true ∧ r₀ + σ < q) ∨
      (∃ r₁, r₁ ≤ B ∧ B / M - σ ≤ handoffLoss enc allow r₁) := by
  let s := B / M
  cases hs : s with
  | zero =>
    refine .inr ⟨0, Nat.zero_le B, ?_⟩
    have hsub0 : B / M - σ = 0 := by
      show s - σ = 0
      rw [hs]
      exact Nat.zero_sub σ
    rw [hsub0]
    exact Nat.zero_le _
  | succ s' =>
    have hsPos : 0 < s := hs ▸ Nat.succ_pos s'
    have hdecomp := CoreHelpers.div_mod_decomp hM B
    have hMsLeB : M * s ≤ B := by
      have hmul : M * s = (B / M) * M := Nat.mul_comm M (B / M)
      rw [hmul]
      exact Nat.le_trans (Nat.le_add_right _ (B % M)) (Nat.le_of_eq hdecomp.1.symm)
    have hStepLeB : ∀ n, n ≤ M → n * s ≤ B := fun n hn =>
      Nat.le_trans (Nat.mul_le_mul_right s hn) hMsLeB
    have hInUpto : ∀ n, n ≤ (Undecided.upto M).length → enc (n * s) ∈ Undecided.upto M := by
      intro n hn
      have hnM : n ≤ M := Nat.le_trans hn (Nat.le_of_eq (Undecided.upto_length M))
      exact Undecided.mem_upto (hRange (n * s) (hStepLeB n hnM))
    obtain ⟨i, j, hij, hjLen, hEncEq⟩ := Becoming.revisits_within (Undecided.upto M) (fun n => enc (n * s)) hInUpto
    have hjM : j ≤ M := Nat.le_trans hjLen (Nat.le_of_eq (Undecided.upto_length M))
    have hiM : i ≤ M := Nat.le_trans (Nat.le_of_lt hij) hjM
    let r₀ := i * s
    let r₁ := j * s
    have hr₀ : r₀ ≤ B := hStepLeB i hiM
    have hr₁ : r₁ ≤ B := hStepLeB j hjM
    have hrGap : r₀ + s ≤ r₁ := by
      have hi1j : i + 1 ≤ j := hij
      have hmul : (i + 1) * s ≤ j * s := Nat.mul_le_mul_right s hi1j
      exact Nat.le_trans (Nat.le_of_eq (Nat.succ_mul i s).symm) hmul
    cases hAny : (descRange (r₀ + σ + 1) r₁).any (fun q => allow (enc r₀) q) with
    | true =>
      obtain ⟨q, hqMem, hqAllow⟩ := ListTests.any_true_iff.mp hAny
      obtain ⟨hqLo, _⟩ := mem_descRange_iff.mp hqMem
      exact .inl ⟨r₀, q, hr₀, hqAllow, hqLo⟩
    | false =>
      refine .inr ⟨r₁, hr₁, ?_⟩
      match Nat.lt_or_ge r₁ (r₀ + σ + 1) with
      | .inl hlt =>
        have hle : r₁ ≤ r₀ + σ := Nat.le_of_lt_succ hlt
        have hsLeSigma : s ≤ σ :=
          Naturals.le_of_add_le_add_left (k := r₀) (Nat.le_trans hrGap hle)
        have hzero : B / M - σ = 0 := sub_eq_zero_of_le hsLeSigma
        rw [hzero]
        exact Nat.zero_le _
      | .inr hge =>
        have hSub : ∀ q, q ∈ descRange (r₀ + σ + 1) r₁ → (fun _ => true) q = true →
            q ∈ downFrom r₁ ∧ (!(allow (enc r₁) q)) = true := by
          intro q hqMem _
          have hbounds := mem_descRange_iff.mp hqMem
          have hmem : q ∈ downFrom r₁ := mem_downFrom hbounds.2
          have hf : allow (enc r₀) q = false :=
            match hq : allow (enc r₀) q with
            | false => rfl
            | true =>
              absurd (ListTests.any_true_iff.mpr ⟨q, hqMem, hq⟩)
                (fun ht => Bool.noConfusion (hAny.symm.trans ht))
          have hf1 : allow (enc r₁) q = false := hEncEq ▸ hf
          exact ⟨hmem, ListTests.not_true_iff.mpr hf1⟩
        have hCount := count_bool_le_of_sub (distinct_descRange (r₀ + σ + 1) r₁)
          (distinct_downFrom r₁) hSub
        have hLenEq : total (descRange (r₀ + σ + 1) r₁) (fun _ => cond true 1 0) =
            r₁ - (r₀ + σ) := by
          have h1 : total (descRange (r₀ + σ + 1) r₁) (fun _ => cond true 1 0) =
              (descRange (r₀ + σ + 1) r₁).length := total_ones_eq_length _
          rw [h1, length_descRange_of_le hge]
          exact Nat.succ_sub_succ r₁ (r₀ + σ)
        have hDiffGe : s - σ ≤ r₁ - (r₀ + σ) := by
          have hsub1 : r₀ + s - (r₀ + σ) ≤ r₁ - (r₀ + σ) :=
            sub_le_sub_right_nat hrGap (r₀ + σ)
          have hsub2 : r₀ + s - (r₀ + σ) = s - σ := by
            rw [← Naturals.sub_sub (r₀ + s) r₀ σ, Naturals.add_sub_cancel_left]
          exact Nat.le_trans (Nat.le_of_eq hsub2.symm) hsub1
        have hLossEq := (handoffLoss_eq_not_count enc allow r₁).symm
        exact Nat.le_trans hDiffGe (Nat.le_trans (Nat.le_of_eq hLenEq.symm) (hLossEq ▸ hCount))

theorem slack_handoff_loss_of_safe (B σ M : Nat) (hM : 0 < M)
    (enc : Nat → Nat) (allow : Nat → Nat → Bool)
    (hRange : ∀ r, r ≤ B → enc r < M)
    (hSafe : SlackSafeHandoff B σ enc allow) :
    ∃ r₁, r₁ ≤ B ∧ B / M - σ ≤ handoffLoss enc allow r₁ :=
  match slack_handoff_safety_or_loss_constructive B σ M hM enc allow hRange with
  | .inl ⟨r₀, q, hr₀, hallow, hlt⟩ => absurd (hSafe r₀ q hr₀ hallow) (Nat.not_le_of_gt hlt)
  | .inr found => found

/-- Balanced-binning encoder (`L = B / M + 1`). -/
def encOpt (B M r : Nat) : Nat := r / (B / M + 1)

/-- Balanced-binning graded-slack gate (`q ≤ m * L + σ`). -/
def allowOpt (B M σ m q : Nat) : Bool := natLeBool q (m * (B / M + 1) + σ)

theorem handoffLoss_natLeBool_eq (enc : Nat → Nat) (cap : Nat → Nat) :
    ∀ k r : Nat, total (downFrom k) (fun q => cond (natLeBool q (cap (enc r))) 0 1) = k - cap (enc r)
  | 0, r => by
    show cond (natLeBool 0 (cap (enc r))) 0 1 + 0 = 0 - cap (enc r)
    cases h : cap (enc r) with
    | zero => rfl
    | succ c => exact (Nat.add_zero 0).trans (Nat.zero_sub (c + 1)).symm
  | k + 1, r => by
    show cond (natLeBool (k + 1) (cap (enc r))) 0 1 +
      total (downFrom k) (fun q => cond (natLeBool q (cap (enc r))) 0 1) = k + 1 - cap (enc r)
    rw [handoffLoss_natLeBool_eq enc cap k r]
    cases hle : natLeBool (k + 1) (cap (enc r)) with
    | true =>
      have hk1 : k + 1 ≤ cap (enc r) := natLeBool_true_iff.mp hle
      have hk : k ≤ cap (enc r) := Nat.le_trans (Nat.le_succ k) hk1
      rw [sub_eq_zero_of_le hk, sub_eq_zero_of_le hk1]
      rfl
    | false =>
      have hlt : cap (enc r) < k + 1 := natLeBool_false_iff.mp hle
      have hge : cap (enc r) ≤ k := Nat.le_of_lt_succ hlt
      have hstep : 1 + (k - cap (enc r)) = k + 1 - cap (enc r) := by
        calc 1 + (k - cap (enc r))
            = (k - cap (enc r)) + 1 := Nat.add_comm 1 _
          _ = ((k - cap (enc r)) + 1 + cap (enc r)) - cap (enc r) :=
              (Naturals.add_sub_cancel ((k - cap (enc r)) + 1) (cap (enc r))).symm
          _ = ((k - cap (enc r)) + cap (enc r) + 1) - cap (enc r) :=
              congrArg (· - cap (enc r)) (Nat.add_right_comm (k - cap (enc r)) 1 (cap (enc r)))
          _ = k + 1 - cap (enc r) :=
              congrArg (fun x => (x + 1) - cap (enc r)) (Naturals.sub_add_cancel hge)
      exact hstep

/-- **Balanced-Binning Tightness (`slack_handoff_tight`):**
For any `B, σ, M > 0`, `encOpt B M` maps `0..B` into `< M`, `allowOpt B M σ` satisfies
`SlackSafeHandoff B σ`, every reserve `r ≤ B` has exact loss `r % (B / M + 1) - σ ≤ B / M - σ`,
and `r = B / M` attains exact loss `B / M - σ`. -/
theorem slack_handoff_tight (B σ M : Nat) (hM : 0 < M) :
    (∀ r, r ≤ B → encOpt B M r < M) ∧
    SlackSafeHandoff B σ (encOpt B M) (allowOpt B M σ) ∧
    (∀ r, r ≤ B → handoffLoss (encOpt B M) (allowOpt B M σ) r ≤ B / M - σ) ∧
    (B / M ≤ B ∧ handoffLoss (encOpt B M) (allowOpt B M σ) (B / M) = B / M - σ) := by
  let L := B / M + 1
  have hL : 0 < L := Nat.succ_pos (B / M)
  have hBDecomp := CoreHelpers.div_mod_decomp hM B
  have hBLtML : B < M * L := by
    have h1 : B < (B / M) * M + M :=
      Nat.lt_of_le_of_lt (Nat.le_of_eq hBDecomp.1) (Nat.add_lt_add_left hBDecomp.2 ((B / M) * M))
    have h2 : (B / M) * M + M = M * L := by
      calc (B / M) * M + M
          = M * (B / M) + M := congrArg (· + M) (Nat.mul_comm (B / M) M)
        _ = M * (B / M + 1) := (Nat.mul_succ M (B / M)).symm
    exact Nat.lt_of_lt_of_eq h1 h2
  have hRange : ∀ r, r ≤ B → encOpt B M r < M := by
    intro r hr
    have hrLt : r < M * L := Nat.lt_of_le_of_lt hr hBLtML
    match Nat.lt_or_ge (r / L) M with
    | .inl lt => exact lt
    | .inr ge =>
      have hrDecomp := CoreHelpers.div_mod_decomp hL r
      have hbad : M * L ≤ r :=
        Nat.le_trans (Nat.mul_le_mul_right L ge)
          (Nat.le_trans (Nat.le_add_right _ (r % L)) (Nat.le_of_eq hrDecomp.1.symm))
      exact absurd (Nat.lt_of_le_of_lt hbad hrLt) (Nat.lt_irrefl _)
  have hSafe : SlackSafeHandoff B σ (encOpt B M) (allowOpt B M σ) := by
    intro r q _ hallow
    have hqLe : q ≤ (r / L) * L + σ := natLeBool_true_iff.mp hallow
    have hrDecomp := CoreHelpers.div_mod_decomp hL r
    have hmulLe : (r / L) * L ≤ r :=
      Nat.le_trans (Nat.le_add_right ((r / L) * L) (r % L)) (Nat.le_of_eq hrDecomp.1.symm)
    exact Nat.le_trans hqLe (Nat.add_le_add_right hmulLe σ)
  have hLossEq : ∀ r, handoffLoss (encOpt B M) (allowOpt B M σ) r = r % L - σ := by
    intro r
    have h0 := handoffLoss_natLeBool_eq (encOpt B M) (fun m => m * L + σ) r r
    have h1 : r - ((r / L) * L + σ) = r % L - σ := by
      have hrDecomp := CoreHelpers.div_mod_decomp hL r
      rw [← Naturals.sub_sub r ((r / L) * L) σ]
      have hrem : r - (r / L) * L = r % L := by
        calc r - (r / L) * L
            = ((r / L) * L + r % L) - (r / L) * L := congrArg (· - (r / L) * L) hrDecomp.1
          _ = r % L := Naturals.add_sub_cancel_left _ _
      exact congrArg (· - σ) hrem
    exact h0.trans h1
  have hLossBound : ∀ r, r ≤ B → handoffLoss (encOpt B M) (allowOpt B M σ) r ≤ B / M - σ := by
    intro r _
    rw [hLossEq r]
    have hmodLe : r % L ≤ B / M := Nat.le_of_lt_succ (CoreHelpers.div_mod_decomp hL r).2
    exact sub_le_sub_right_nat hmodLe σ
  have hDivLeB : B / M ≤ B := by
    have h1 : B / M = (B / M) * 1 := (Nat.mul_one (B / M)).symm
    have h2 : (B / M) * 1 ≤ (B / M) * M := Nat.mul_le_mul_left (B / M) hM
    exact Nat.le_trans (Nat.le_of_eq h1) (Nat.le_trans h2
      (Nat.le_trans (Nat.le_add_right ((B / M) * M) (B % M)) (Nat.le_of_eq hBDecomp.1.symm)))
  have hAttain : handoffLoss (encOpt B M) (allowOpt B M σ) (B / M) = B / M - σ := by
    rw [hLossEq (B / M)]
    rw [CoreHelpers.mod_eq_self_of_lt hL (Nat.lt_succ_self (B / M))]
  exact ⟨hRange, hSafe, hLossBound, hDivLeB, hAttain⟩

/-- **Shared R3 Handshake (`slack_handoff_b30_witnesses`):**
At `B = 30, M = 8` (`B / M = 3`), balanced binning attains losses `[3, 2, 1, 0]` for
`σ = 0, 1, 2, 3`, matching the lower bound for all `< 8`-message safe encoders; at `B = 30, M = 16`
(`B / M = 1`), any safe encoder loses `≥ 1` at `σ = 0` while `0` loss is attained at `σ = 1`. -/
theorem slack_handoff_b30_witnesses :
    (handoffLoss (encOpt 30 8) (allowOpt 30 8 0) 3 = 3 ∧
     handoffLoss (encOpt 30 8) (allowOpt 30 8 1) 3 = 2 ∧
     handoffLoss (encOpt 30 8) (allowOpt 30 8 2) 3 = 1 ∧
     handoffLoss (encOpt 30 8) (allowOpt 30 8 3) 3 = 0 ∧
     (∀ r, r ≤ 30 → handoffLoss (encOpt 30 8) (allowOpt 30 8 3) r = 0)) ∧
    (handoffLoss (encOpt 30 16) (allowOpt 30 16 0) 1 = 1 ∧
     (∀ r, r ≤ 30 → handoffLoss (encOpt 30 16) (allowOpt 30 16 1) r = 0)) ∧
    (∀ σ enc allow, (∀ r, r ≤ 30 → enc r < 8) → SlackSafeHandoff 30 σ enc allow →
       ∃ r₁, r₁ ≤ 30 ∧ 3 - σ ≤ handoffLoss enc allow r₁) ∧
    (∀ σ enc allow, (∀ r, r ≤ 30 → enc r < 16) → SlackSafeHandoff 30 σ enc allow →
       ∃ r₁, r₁ ≤ 30 ∧ 1 - σ ≤ handoffLoss enc allow r₁) := by
  refine ⟨⟨rfl, rfl, rfl, rfl, ?_⟩, ⟨rfl, ?_⟩, ?_, ?_⟩
  · intro r hr
    exact Nat.eq_zero_of_le_zero ((slack_handoff_tight 30 3 8 (Nat.succ_pos 7)).2.2.1 r hr)
  · intro r hr
    exact Nat.eq_zero_of_le_zero ((slack_handoff_tight 30 1 16 (Nat.succ_pos 15)).2.2.1 r hr)
  · intro σ enc allow hR hS
    exact slack_handoff_loss_of_safe 30 σ 8 (Nat.succ_pos 7) enc allow hR hS
  · intro σ enc allow hR hS
    exact slack_handoff_loss_of_safe 30 σ 16 (Nat.succ_pos 15) enc allow hR hS

/-! ## Part 3: Three-Class Premise Refutability Taxonomy & No-Green-Light Anti-Theorem -/

/-- The three Rule-2 premise classes. -/
inductive PremiseClass where
  | archEnforced
  | finitelyRefutableEarly
  | coneUnrefutableFromInside

/-- Observed prefix `0..T` (`T + 1` steps) of an observation stream. -/
def tracePrefix {Obs : Type} (obsTr : Nat → Obs) (T : Nat) : List Obs :=
  (steps 0 (T + 1)).map obsTr

/-- Observation-projected stream `t ↦ obs (tr t)`. -/
def upStreamOf {S Obs : Type} (obs : S → Obs) (tr : Nat → S) : Nat → Obs :=
  fun t => obs (tr t)

theorem list_map_congr_on {α β : Type} {f g : α → β} :
    ∀ {l : List α}, (∀ x, x ∈ l → f x = g x) → l.map f = l.map g
  | [], _ => rfl
  | a :: l, al =>
    show f a :: l.map f = g a :: l.map g from
      congr (congrArg List.cons (al a (.head l))) (list_map_congr_on fun x m => al x (.tail a m))

theorem tracePrefix_eq_of_agree {Obs : Type} {f g : Nat → Obs} {T : Nat}
    (agree : ∀ t, t ≤ T → f t = g t) : tracePrefix f T = tracePrefix g T := by
  unfold tracePrefix
  have hall : ∀ t, t ∈ steps 0 (T + 1) → f t = g t := by
    intro t mem
    have hb := between_of_mem_steps mem
    have hlt : t < T + 1 := Nat.lt_of_lt_of_le hb.2 (Nat.le_of_eq (Nat.zero_add (T + 1)))
    exact agree t (Nat.le_of_lt_succ hlt)
  exact list_map_congr_on hall

/-- A decidable finite-horizon premise monitor (`refutes = true` signals refutation). -/
structure PremiseMonitor (Obs : Type) where
  refutes : List Obs → Bool

/-- Soundness: a monitor never fires on any prefix of a trace satisfying `Premise`. -/
def MonitorSound {S Obs : Type} (Premise : (Nat → S) → Prop) (obs : S → Obs)
    (m : PremiseMonitor Obs) : Prop :=
  ∀ (tr : Nat → S) (T : Nat), Premise tr → m.refutes (tracePrefix (upStreamOf obs tr) T) = false

/-- Early refutation: `m` fires at some step `T` where the system has not yet collapsed. -/
def RefutesBeforeCollapse {S Obs : Type} (Collapsed : S → Prop) (obs : S → Obs)
    (m : PremiseMonitor Obs) (tr : Nat → S) : Prop :=
  ∃ T : Nat, m.refutes (tracePrefix (upStreamOf obs tr) T) = true ∧ ¬ Collapsed (tr T)

/-- Semantic three-valued verdict of a finite-horizon monitor (`Becoming.Undecided.Value`):
passing a finite monitor yields `.u` (undecided), never `.t` (certified true). -/
def monitorVerdict {Obs : Type} (m : PremiseMonitor Obs) (pref : List Obs) : Undecided.Value :=
  cond (m.refutes pref) .f .u

theorem monitorVerdict_never_true {Obs : Type} (m : PremiseMonitor Obs) (pref : List Obs) :
    monitorVerdict m pref ≠ .t := by
  unfold monitorVerdict
  cases m.refutes pref with
  | true => exact fun h => Undecided.Value.noConfusion h
  | false => exact fun h => Undecided.Value.noConfusion h

theorem monitorVerdict_sound_refuted {S Obs : Type} {Premise : (Nat → S) → Prop} {obs : S → Obs}
    {m : PremiseMonitor Obs} (hsound : MonitorSound Premise obs m) {tr : Nat → S} {T : Nat}
    (hf : monitorVerdict m (tracePrefix (upStreamOf obs tr) T) = .f) : ¬ Premise tr := by
  intro hp
  have hfalse : m.refutes (tracePrefix (upStreamOf obs tr) T) = false := hsound tr T hp
  unfold monitorVerdict at hf
  rw [hfalse] at hf
  exact Undecided.Value.noConfusion hf

/-! ### Class 1: `ArchEnforced` -/

/-- Class 1 (`ArchEnforced`): static architectural safety enforced by construction. -/
def ArchEnforced (P : Prop) : Prop := P

/-- **Class 1 (`archEnforced_slack_handoff`):**
Balanced-binning handoff satisfies `SlackSafeHandoff B σ (encOpt B M) (allowOpt B M σ)` and
range bound `< M` universally without statistical inference. -/
theorem archEnforced_slack_handoff (B σ M : Nat) (hM : 0 < M) :
    ArchEnforced (SlackSafeHandoff B σ (encOpt B M) (allowOpt B M σ)) ∧
    (∀ r, r ≤ B → encOpt B M r < M) ∧
    (∀ r, r ≤ B → handoffLoss (encOpt B M) (allowOpt B M σ) r ≤ B / M - σ) :=
  ⟨(slack_handoff_tight B σ M hM).2.1,
   (slack_handoff_tight B σ M hM).1,
   (slack_handoff_tight B σ M hM).2.2.1⟩

/-- Vacuous monitor soundness for any architecturally enforced trace property. -/
theorem archEnforced_constFalse_sound {S Obs : Type} {Premise : (Nat → S) → Prop}
    (obs : S → Obs) : MonitorSound Premise obs ⟨fun _ => false⟩ :=
  fun _ _ _ => rfl

/-! ### Class 2: `FinitelyRefutableEarly` (Linear Reserve Depletion) -/

/-- Linear reserve trajectory: `reserve_{t+1} = reserve_t - d t`. -/
def linearReserve (R₀ : Nat) (d : Nat → Nat) : Nat → Nat
  | 0 => R₀
  | t + 1 => linearReserve R₀ d t - d t

/-- Stated linear reserve depletion bound: monotone non-increasing, step drop `≤ drainMax`. -/
def BoundedLinearReserve (drainMax : Nat) (tr : Nat → Nat) : Prop :=
  ∀ t, tr (t + 1) ≤ tr t ∧ tr t - tr (t + 1) ≤ drainMax

/-- 1-step violation detector over reserve traces: fires if any adjacent drop exceeds `drainMax`. -/
def hasStepDropAbove (drainMax : Nat) : List Nat → Bool
  | [] => false
  | _ :: [] => false
  | a :: b :: rest => Nat.blt drainMax (a - b) || hasStepDropAbove drainMax (b :: rest)

/-- 1-step violation monitor for Class 2 linear reserve depletion. -/
def stepViolationMonitor (drainMax : Nat) : PremiseMonitor Nat :=
  ⟨hasStepDropAbove drainMax⟩

theorem hasStepDropAbove_false_of_bounded (drainMax : Nat) (tr : Nat → Nat)
    (hb : BoundedLinearReserve drainMax tr) :
    ∀ S len : Nat, hasStepDropAbove drainMax ((steps S len).map tr) = false
  | _, 0 => rfl
  | _, 1 => rfl
  | S, k + 2 => by
    have hunfold : hasStepDropAbove drainMax ((steps S (k + 2)).map tr) =
        (Nat.blt drainMax (tr S - tr (S + 1)) ||
          hasStepDropAbove drainMax ((steps (S + 1) (k + 1)).map tr)) := rfl
    rw [hunfold]
    have hdrop : Nat.blt drainMax (tr S - tr (S + 1)) = false :=
      CoreHelpers.natBlt_false_iff.mpr (hb S).2
    have hrest := hasStepDropAbove_false_of_bounded drainMax tr hb (S + 1) (k + 1)
    rw [hdrop, hrest]
    rfl

theorem stepViolationMonitor_sound (drainMax : Nat) :
    MonitorSound (BoundedLinearReserve drainMax) id (stepViolationMonitor drainMax) :=
  fun tr T hb => hasStepDropAbove_false_of_bounded drainMax tr hb 0 (T + 1)

theorem hasStepDropAbove_true_of_drop (drainMax : Nat) (tr : Nat → Nat) :
    ∀ S n t : Nat, S ≤ t → t ≤ S + n → drainMax < tr t - tr (t + 1) →
      hasStepDropAbove drainMax ((steps S (n + 2)).map tr) = true
  | S, 0, t, hS, hEnd, hlt => by
    have heq : t = S := Nat.le_antisymm hEnd hS
    subst heq
    have hunfold : hasStepDropAbove drainMax ((steps t 2).map tr) =
        (Nat.blt drainMax (tr t - tr (t + 1)) || false) := rfl
    rw [hunfold, CoreHelpers.natBlt_true_iff.mpr hlt]
    rfl
  | S, n + 1, t, hS, hEnd, hlt => by
    have hunfold : hasStepDropAbove drainMax ((steps S (n + 1 + 2)).map tr) =
        (Nat.blt drainMax (tr S - tr (S + 1)) ||
          hasStepDropAbove drainMax ((steps (S + 1) (n + 2)).map tr)) := rfl
    rw [hunfold]
    match Nat.eq_or_lt_of_le hS with
    | .inl same =>
      subst same
      rw [CoreHelpers.natBlt_true_iff.mpr hlt]
      rfl
    | .inr gt =>
      have hEnd' : t ≤ (S + 1) + n :=
        Nat.le_trans hEnd (Nat.le_of_eq (Nat.add_right_comm S n 1))
      have ih := hasStepDropAbove_true_of_drop drainMax tr (S + 1) n t gt hEnd' hlt
      rw [ih]
      exact CoreHelpers.bool_or_true_right _

theorem linearReserve_bounded_of_rate {R₀ drainMax : Nat} {d : Nat → Nat}
    (hd : ∀ t, d t ≤ drainMax) : BoundedLinearReserve drainMax (linearReserve R₀ d) := by
  intro t
  refine ⟨Nat.sub_le (linearReserve R₀ d t) (d t), ?_⟩
  show linearReserve R₀ d t - (linearReserve R₀ d t - d t) ≤ drainMax
  match Nat.le_total (d t) (linearReserve R₀ d t) with
  | .inl le =>
    rw [sub_sub_self_of_le le]
    exact hd t
  | .inr ge =>
    rw [sub_eq_zero_of_le ge, Nat.sub_zero]
    exact Nat.le_trans ge (hd t)

/-- **Class 2 (`finitelyRefutableEarly_linear_reserve`):**
Whenever post-breach headroom satisfies `1 ≤ h` (`d t + h ≤ linearReserve R₀ d t`) and
`drainMax < d t`, `stepViolationMonitor drainMax` fires at `T = t + 1` strictly before collapse
(`0 < linearReserve R₀ d (t + 1)`). -/
theorem finitelyRefutableEarly_linear_reserve (R₀ drainMax h t : Nat) (hh : 1 ≤ h)
    (d : Nat → Nat) (hbreach : drainMax < d t) (hhead : d t + h ≤ linearReserve R₀ d t) :
    0 < linearReserve R₀ d (t + 1) ∧
    (stepViolationMonitor drainMax).refutes (tracePrefix (linearReserve R₀ d) (t + 1)) = true ∧
    RefutesBeforeCollapse (fun r => r = 0) id (stepViolationMonitor drainMax) (linearReserve R₀ d) := by
  have hdLe : d t ≤ linearReserve R₀ d t :=
    Nat.le_trans (Nat.le_add_right (d t) h) hhead
  have hpos : 0 < linearReserve R₀ d (t + 1) := by
    have h1 : h ≤ linearReserve R₀ d t - d t := Naturals.le_sub_of_add_le hhead
    exact Nat.lt_of_lt_of_le hh h1
  have hdrop : drainMax < linearReserve R₀ d t - linearReserve R₀ d (t + 1) := by
    show drainMax < linearReserve R₀ d t - (linearReserve R₀ d t - d t)
    rw [sub_sub_self_of_le hdLe]
    exact hbreach
  have hfire : (stepViolationMonitor drainMax).refutes
      (tracePrefix (linearReserve R₀ d) (t + 1)) = true :=
    hasStepDropAbove_true_of_drop drainMax (linearReserve R₀ d) 0 t t (Nat.zero_le t)
      (Nat.le_of_eq (Nat.zero_add t).symm) hdrop
  refine ⟨hpos, hfire, ⟨t + 1, hfire, fun hzero => Nat.ne_of_gt hpos hzero⟩⟩

/-- **Class 2 Zero-Headroom Control (`zero_headroom_no_early_refutation`):**
At `h = 0` (`R₀ = drainMax + 1`, `d₀ 0 = drainMax + 1`, `d₀ (t + 1) = 0`), the rate bound fails,
yet NO sound monitor refutes before collapse (`reserve = 0`). -/
theorem zero_headroom_no_early_refutation (drainMax : Nat) :
    let d₀ : Nat → Nat := fun t => match t with | 0 => drainMax + 1 | _ + 1 => 0
    ¬ BoundedLinearReserve drainMax (linearReserve (drainMax + 1) d₀) ∧
    ∀ m : PremiseMonitor Nat, MonitorSound (BoundedLinearReserve drainMax) id m →
      ¬ RefutesBeforeCollapse (fun r => r = 0) id m (linearReserve (drainMax + 1) d₀) := by
  intro d₀
  have hBreak : ¬ BoundedLinearReserve drainMax (linearReserve (drainMax + 1) d₀) := by
    intro hb
    have h0 : (linearReserve (drainMax + 1) d₀) 0 - (linearReserve (drainMax + 1) d₀) 1 ≤ drainMax :=
      (hb 0).2
    have hdrop : (linearReserve (drainMax + 1) d₀) 0 - (linearReserve (drainMax + 1) d₀) 1 =
        drainMax + 1 := by
      show (drainMax + 1) - ((drainMax + 1) - (drainMax + 1)) = drainMax + 1
      rw [sub_eq_zero_of_le (Nat.le_refl _), Nat.sub_zero]
    rw [hdrop] at h0
    exact Nat.not_succ_le_self drainMax h0
  refine ⟨hBreak, ?_⟩
  intro m hsound ⟨T, hfire, hnonZero⟩
  cases T with
  | zero =>
    have hsafe : BoundedLinearReserve drainMax (linearReserve (drainMax + 1) (fun _ => 0)) :=
      linearReserve_bounded_of_rate (fun _ => Nat.zero_le drainMax)
    have hpass : m.refutes (tracePrefix (upStreamOf id (linearReserve (drainMax + 1) (fun _ => 0))) 0) =
        false := hsound _ 0 hsafe
    have hagree : tracePrefix (upStreamOf id (linearReserve (drainMax + 1) d₀)) 0 =
        tracePrefix (upStreamOf id (linearReserve (drainMax + 1) (fun _ => 0))) 0 :=
      tracePrefix_eq_of_agree fun t ht => by
        have ht0 : t = 0 := Nat.eq_zero_of_le_zero ht
        subst ht0
        rfl
    rw [hagree] at hfire
    exact Bool.noConfusion (hpass.symm.trans hfire)
  | succ k =>
    have hzeroAll : ∀ j, linearReserve (drainMax + 1) d₀ (j + 1) = 0 := by
      intro j
      induction j with
      | zero => exact sub_eq_zero_of_le (Nat.le_refl (drainMax + 1))
      | succ j ih =>
        show linearReserve (drainMax + 1) d₀ (j + 1) - 0 = 0
        rw [ih]
    exact hnonZero (hzeroAll k)

/-! ### Class 3: `ConeUnrefutableFromInside` & Promotion via External Witness Port -/

/-- **Class 3 General Theorem (`cone_premise_unrefutable_from_inside`):**
Whenever upstream observations induce an `OplaxHistory.FiberViabilitySplit` over `GlobalPremise`,
no upstream-only `PremiseMonitor ObsUp` can be both sound and complete for `GlobalPremise`
(via `OplaxHistory.fiberSplit_refutes_macro_viability_soundness`), and for the split witness
pair `(tr₁, tr₂)`, no sound upstream monitor ever refutes `tr₂` at any finite horizon. -/
theorem cone_premise_unrefutable_from_inside {S ObsUp : Type}
    (upObs : S → ObsUp) (GlobalPremise : (Nat → S) → Prop) (Collapsed : S → Prop)
    (hsplit : OplaxHistory.FiberViabilitySplit (upStreamOf upObs) GlobalPremise) :
    (∀ m : PremiseMonitor ObsUp,
      ¬ (MonitorSound GlobalPremise upObs m ∧
         ∀ tr : Nat → S, (∀ T, m.refutes (tracePrefix (upStreamOf upObs tr) T) = false) →
           GlobalPremise tr)) ∧
    (∃ tr₁ tr₂ : Nat → S, GlobalPremise tr₁ ∧ ¬ GlobalPremise tr₂ ∧
      ∀ m : PremiseMonitor ObsUp, MonitorSound GlobalPremise upObs m →
        (∀ T, m.refutes (tracePrefix (upStreamOf upObs tr₂) T) = false) ∧
        ¬ RefutesBeforeCollapse Collapsed upObs m tr₂) := by
  constructor
  · intro m ⟨hsound, hcomp⟩
    let Kq : (Nat → ObsUp) → Prop := fun v => ∀ T, m.refutes (tracePrefix v T) = false
    exact OplaxHistory.fiberSplit_refutes_macro_viability_soundness hsplit Kq
      ⟨fun tr hP T => hsound tr T hP, hcomp⟩
  · obtain ⟨tr₁, tr₂, heq, hk1, hnk2⟩ := hsplit
    refine ⟨tr₁, tr₂, hk1, hnk2, fun m hsound => ?_⟩
    have hpass₂ : ∀ T, m.refutes (tracePrefix (upStreamOf upObs tr₂) T) = false := by
      intro T
      rw [← heq]
      exact hsound tr₁ T hk1
    exact ⟨hpass₂, fun ⟨T, hfire, _⟩ => Bool.noConfusion ((hpass₂ T).symm.trans hfire)⟩

/-- Two-channel plant state: upstream reserve, downstream reserve, and external 1-bit breach port. -/
structure ConePlantState where
  upReserve : Nat
  downReserve : Nat
  downBreach : Bool

/-- Downstream state evolution `(downReserve, downBreach)` driven by drain stream `d`. -/
def downSeq (R₀ drainMax : Nat) (d : Nat → Nat) : Nat → Nat × Bool
  | 0 => (R₀, false)
  | t + 1 =>
    let prev := downSeq R₀ drainMax d t
    (prev.1 - d t, Nat.blt drainMax (prev.1 - (prev.1 - d t)))

/-- Plant run driven by upstream observation stream `upStream` and downstream drain `d`. -/
def conePlantRun (upStream : Nat → Nat) (R₀ drainMax : Nat) (d : Nat → Nat) (t : Nat) :
    ConePlantState :=
  let p := downSeq R₀ drainMax d t
  ⟨upStream t, p.1, p.2⟩

theorem downSeq_fst_eq_linearReserve (R₀ drainMax : Nat) (d : Nat → Nat) :
    ∀ t : Nat, (downSeq R₀ drainMax d t).1 = linearReserve R₀ d t
  | 0 => rfl
  | t + 1 => congrArg (· - d t) (downSeq_fst_eq_linearReserve R₀ drainMax d t)

/-- Upstream-only cone projection (reads `upReserve`, blind to `downReserve` and `downBreach`). -/
def conePlantUpObs (s : ConePlantState) : Nat := s.upReserve

/-- External witness-port observation (pairs `upReserve` with 1-bit `downBreach`). -/
def conePlantPortObs (s : ConePlantState) : Nat × Bool := (s.upReserve, s.downBreach)

/-- Global viability & rate premise for the coupled plant. -/
def conePlantPremise (drainMax : Nat) (tr : Nat → ConePlantState) : Prop :=
  ∀ t, 0 < (tr t).downReserve ∧ (tr t).downBreach = false ∧
    (tr t).downReserve - (tr (t + 1)).downReserve ≤ drainMax

theorem conePlantRun_premise_of_zero (upStream : Nat → Nat) {R₀ drainMax : Nat} (hR : 0 < R₀) :
    conePlantPremise drainMax (conePlantRun upStream R₀ drainMax (fun _ => 0)) := by
  have hconst : ∀ t, downSeq R₀ drainMax (fun _ => 0) t = (R₀, false) := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      show ((downSeq R₀ drainMax (fun _ => 0) t).1 - 0,
        Nat.blt drainMax ((downSeq R₀ drainMax (fun _ => 0) t).1 -
          ((downSeq R₀ drainMax (fun _ => 0) t).1 - 0))) = (R₀, false)
      rw [ih]
      change (R₀ - 0, Nat.blt drainMax (R₀ - (R₀ - 0))) = (R₀, false)
      rw [Nat.sub_zero, sub_eq_zero_of_le (Nat.le_refl R₀),
        CoreHelpers.natBlt_false_iff.mpr (Nat.zero_le drainMax)]
  intro t
  show 0 < (downSeq R₀ drainMax (fun _ => 0) t).1 ∧
    (downSeq R₀ drainMax (fun _ => 0) t).2 = false ∧
    (downSeq R₀ drainMax (fun _ => 0) t).1 - (downSeq R₀ drainMax (fun _ => 0) (t + 1)).1 ≤ drainMax
  rw [hconst t, hconst (t + 1), sub_eq_zero_of_le (Nat.le_refl R₀)]
  exact ⟨hR, rfl, Nat.zero_le drainMax⟩

theorem conePlantRun_premise_of_rate (upStream : Nat → Nat) {R₀ drainMax : Nat} (d : Nat → Nat)
    (hpos : ∀ t, 0 < (downSeq R₀ drainMax d t).1) (hd : ∀ t, d t ≤ drainMax) :
    conePlantPremise drainMax (conePlantRun upStream R₀ drainMax d) := by
  intro t
  have hb : (downSeq R₀ drainMax d t).1 - (downSeq R₀ drainMax d (t + 1)).1 ≤ drainMax := by
    show (downSeq R₀ drainMax d t).1 - ((downSeq R₀ drainMax d t).1 - d t) ≤ drainMax
    match Nat.le_total (d t) (downSeq R₀ drainMax d t).1 with
    | .inl le =>
      rw [sub_sub_self_of_le le]
      exact hd t
    | .inr ge =>
      rw [sub_eq_zero_of_le ge, Nat.sub_zero]
      exact Nat.le_trans ge (hd t)
  have hbreach : (downSeq R₀ drainMax d t).2 = false := by
    cases t with
    | zero => rfl
    | succ k =>
      show Nat.blt drainMax ((downSeq R₀ drainMax d k).1 - ((downSeq R₀ drainMax d k).1 - d k)) = false
      refine CoreHelpers.natBlt_false_iff.mpr ?_
      match Nat.le_total (d k) (downSeq R₀ drainMax d k).1 with
      | .inl le =>
        rw [sub_sub_self_of_le le]
        exact hd k
      | .inr ge =>
        rw [sub_eq_zero_of_le ge, Nat.sub_zero]
        exact Nat.le_trans ge (hd k)
  exact ⟨hpos t, hbreach, hb⟩

/-- Explicit `OplaxHistory.FiberViabilitySplit` on `conePlantUpObs` between viable and silently
draining coupled plants (`R₀ = drainMax + 2`, step drain `drainMax + 1` leaves `1` headroom at `t=1`
before collapsing to `0` at `t=2`). Zero `funext`: `upStreamOf conePlantUpObs` reduces
definitionally to `fun _ => 1` on both runs. -/
theorem cone_plant_fiber_split (drainMax : Nat) :
    OplaxHistory.FiberViabilitySplit (upStreamOf conePlantUpObs) (conePlantPremise drainMax) := by
  let up1 : Nat → Nat := fun _ => 1
  let tr₁ := conePlantRun up1 (drainMax + 2) drainMax (fun _ => 0)
  let tr₂ := conePlantRun up1 (drainMax + 2) drainMax (fun _ => drainMax + 1)
  refine ⟨tr₁, tr₂, rfl, conePlantRun_premise_of_zero up1 (Nat.succ_pos _), ?_⟩
  intro hp
  have hdrop := (hp 0).2.2
  have h01 : (tr₂ 0).downReserve - (tr₂ 1).downReserve = drainMax + 1 := by
    show (drainMax + 2) - ((drainMax + 2) - (drainMax + 1)) = drainMax + 1
    exact sub_sub_self_of_le (Nat.succ_le_succ (Nat.le_succ drainMax))
  rw [h01] at hdrop
  exact Nat.not_succ_le_self drainMax hdrop

/-- **Class 3 Coupled Plant (`cone_plant_unrefutable_from_inside`):**
No upstream-only `PremiseMonitor Nat` can pass the viable coupled plant and refute the silently
draining plant. -/
theorem cone_plant_unrefutable_from_inside (drainMax : Nat) :
    (∀ m : PremiseMonitor Nat,
      ¬ (MonitorSound (conePlantPremise drainMax) conePlantUpObs m ∧
         ∀ tr, (∀ T, m.refutes (tracePrefix (upStreamOf conePlantUpObs tr) T) = false) →
           conePlantPremise drainMax tr)) ∧
    (∃ tr₁ tr₂ : Nat → ConePlantState,
      conePlantPremise drainMax tr₁ ∧ ¬ conePlantPremise drainMax tr₂ ∧
      ∀ m : PremiseMonitor Nat, MonitorSound (conePlantPremise drainMax) conePlantUpObs m →
        (∀ T, m.refutes (tracePrefix (upStreamOf conePlantUpObs tr₂) T) = false) ∧
        ¬ RefutesBeforeCollapse (fun s => s.downReserve = 0) conePlantUpObs m tr₂) :=
  cone_premise_unrefutable_from_inside conePlantUpObs (conePlantPremise drainMax)
    (fun s => s.downReserve = 0) (cone_plant_fiber_split drainMax)

/-- External 1-bit downstream witness-port monitor: fires if any observed `(up, bit)` carries `bit = true`. -/
def witnessPortMonitor : PremiseMonitor (Nat × Bool) :=
  ⟨fun pref => pref.any Prod.snd⟩

theorem witnessPortMonitor_sound (drainMax : Nat) :
    MonitorSound (conePlantPremise drainMax) conePlantPortObs witnessPortMonitor := by
  intro tr T hp
  refine ListTests.false_iff_not.mpr fun htrue => ?_
  obtain ⟨obsPair, hMem, hBit⟩ := ListTests.any_true_iff.mp htrue
  obtain ⟨t, _, htEq⟩ := ListTests.mem_map_iff.mp hMem
  have hfalse : (tr t).downBreach = false := (hp t).2.1
  have hbitEq : (conePlantPortObs (tr t)).2 = (tr t).downBreach := rfl
  have h1 : obsPair.2 = false := htEq ▸ hfalse
  exact Bool.noConfusion (h1.symm.trans hBit)

theorem witnessPortMonitor_fires_of_breach (upStream : Nat → Nat)
    (R₀ drainMax h t : Nat) (hh : 1 ≤ h) (d : Nat → Nat)
    (hbreach : drainMax < d t)
    (hhead : d t + h ≤ (conePlantRun upStream R₀ drainMax d t).downReserve) :
    0 < (conePlantRun upStream R₀ drainMax d (t + 1)).downReserve ∧
    witnessPortMonitor.refutes
      (tracePrefix (upStreamOf conePlantPortObs (conePlantRun upStream R₀ drainMax d)) (t + 1)) = true := by
  let tr := conePlantRun upStream R₀ drainMax d
  have hdLe : d t ≤ (tr t).downReserve :=
    Nat.le_trans (Nat.le_add_right (d t) h) hhead
  have hpos : 0 < (tr (t + 1)).downReserve := by
    have h1 : h ≤ (tr t).downReserve - d t := Naturals.le_sub_of_add_le hhead
    exact Nat.lt_of_lt_of_le hh h1
  have hbit : (tr (t + 1)).downBreach = true := by
    show Nat.blt drainMax ((downSeq R₀ drainMax d t).1 - ((downSeq R₀ drainMax d t).1 - d t)) = true
    have hdLe' : d t ≤ (downSeq R₀ drainMax d t).1 := hdLe
    rw [sub_sub_self_of_le hdLe']
    exact CoreHelpers.natBlt_true_iff.mpr hbreach
  have hmemStep : t + 1 ∈ steps 0 (t + 2) := by
    have hmemAux : ∀ a b, b < a → b ∈ steps 0 a := by
      intro a b hb
      have hlen : ∀ S n x, S ≤ x → x < S + n → x ∈ steps S n := by
        intro S n
        induction n generalizing S with
        | zero =>
          intro x hxS hx
          exact absurd (Nat.lt_of_le_of_lt hxS (Nat.lt_of_lt_of_eq hx (Nat.add_zero S)))
            (Nat.lt_irrefl S)
        | succ n ih =>
          intro x hxS hxEnd
          match Nat.eq_or_lt_of_le hxS with
          | .inl same => exact same ▸ .head _
          | .inr gt =>
            have hxEnd' : x < (S + 1) + n :=
              Nat.lt_of_lt_of_le hxEnd (Nat.le_of_eq (Nat.add_right_comm S n 1))
            exact .tail _ (ih (S + 1) x gt hxEnd')
      exact hlen 0 a b (Nat.zero_le b) (Nat.lt_of_lt_of_le hb (Nat.le_of_eq (Nat.zero_add a).symm))
    exact hmemAux (t + 2) (t + 1) (Nat.lt_succ_self (t + 1))
  have hmemObs : conePlantPortObs (tr (t + 1)) ∈
      tracePrefix (upStreamOf conePlantPortObs tr) (t + 1) :=
    ListTests.mem_map_of hmemStep
  have hfire : witnessPortMonitor.refutes
      (tracePrefix (upStreamOf conePlantPortObs tr) (t + 1)) = true :=
    ListTests.any_true_iff.mpr ⟨conePlantPortObs (tr (t + 1)), hmemObs, hbit⟩
  exact ⟨hpos, hfire⟩

/-- **Promotion from Class 3 to Class 2 (`witness_port_promotes_class3_to_class2`):**
Adding the external 1-bit downstream witness port `(upReserve, downBreach)` turns the Class 3
cone-unrefutable plant into Class 2 `FinitelyRefutableEarly`: `witnessPortMonitor` is sound,
refutes strictly before collapse whenever `1 ≤ h` (`0 < downReserve_{t+1}`), while at `h = 0` no
sound monitor over `conePlantPortObs` refutes before collapse. -/
theorem witness_port_promotes_class3_to_class2 (upStream : Nat → Nat) (drainMax : Nat) :
    MonitorSound (conePlantPremise drainMax) conePlantPortObs witnessPortMonitor ∧
    (∀ R₀ h t d, 1 ≤ h → drainMax < d t →
      d t + h ≤ (conePlantRun upStream R₀ drainMax d t).downReserve →
      0 < (conePlantRun upStream R₀ drainMax d (t + 1)).downReserve ∧
      RefutesBeforeCollapse (fun s => s.downReserve = 0) conePlantPortObs witnessPortMonitor
        (conePlantRun upStream R₀ drainMax d)) ∧
    (let d₀ : Nat → Nat := fun t => match t with | 0 => drainMax + 1 | _ + 1 => 0
     ¬ conePlantPremise drainMax (conePlantRun upStream (drainMax + 1) drainMax d₀) ∧
     ∀ m : PremiseMonitor (Nat × Bool),
       MonitorSound (conePlantPremise drainMax) conePlantPortObs m →
       ¬ RefutesBeforeCollapse (fun s => s.downReserve = 0) conePlantPortObs m
         (conePlantRun upStream (drainMax + 1) drainMax d₀)) := by
  refine ⟨witnessPortMonitor_sound drainMax, ?_, ?_⟩
  · intro R₀ h t d hh hbreach hhead
    obtain ⟨hpos, hfire⟩ :=
      witnessPortMonitor_fires_of_breach upStream R₀ drainMax h t hh d hbreach hhead
    exact ⟨hpos, ⟨t + 1, hfire, fun hz => Nat.ne_of_gt hpos hz⟩⟩
  · intro d₀
    have hbad : ¬ conePlantPremise drainMax (conePlantRun upStream (drainMax + 1) drainMax d₀) := by
      intro hp
      have h1pos : 0 < (conePlantRun upStream (drainMax + 1) drainMax d₀ 1).downReserve := (hp 1).1
      have h1zero : (conePlantRun upStream (drainMax + 1) drainMax d₀ 1).downReserve = 0 :=
        sub_eq_zero_of_le (Nat.le_refl (drainMax + 1))
      exact Nat.lt_irrefl 0 (h1zero ▸ h1pos)
    refine ⟨hbad, fun m hsound ⟨T, hfire, hnonZero⟩ => ?_⟩
    cases T with
    | zero =>
      have hsafe := conePlantRun_premise_of_zero upStream (drainMax := drainMax) (Nat.succ_pos drainMax)
      have hpass := hsound (conePlantRun upStream (drainMax + 1) drainMax (fun _ => 0)) 0 hsafe
      have hagree : tracePrefix (upStreamOf conePlantPortObs
            (conePlantRun upStream (drainMax + 1) drainMax d₀)) 0 =
          tracePrefix (upStreamOf conePlantPortObs
            (conePlantRun upStream (drainMax + 1) drainMax (fun _ => 0))) 0 :=
        tracePrefix_eq_of_agree fun t ht => by
          have ht0 : t = 0 := Nat.eq_zero_of_le_zero ht
          subst ht0
          rfl
      rw [hagree] at hfire
      exact Bool.noConfusion (hpass.symm.trans hfire)
    | succ k =>
      have hzeroAll : ∀ j, (conePlantRun upStream (drainMax + 1) drainMax d₀ (j + 1)).downReserve = 0 := by
        intro j
        induction j with
        | zero => exact sub_eq_zero_of_le (Nat.le_refl (drainMax + 1))
        | succ j ih =>
          show (downSeq (drainMax + 1) drainMax d₀ (j + 1)).1 - 0 = 0
          exact (Nat.sub_zero _).trans ih
      exact hnonZero (hzeroAll k)

/-! ### No-Green-Light Anti-Theorem & Join to `Clearing.center_not_derived` -/

/-- General No-Green-Light lemma: any two traces agreeing up to `T` under `obs` receive identical
results (and `Undecided.Value.u` verdict, never `.t`) from every sound monitor up to `T`. -/
theorem no_green_light_from_agreement {S Obs : Type}
    (Premise : (Nat → S) → Prop) (obs : S → Obs) (T : Nat)
    (trGood trBad : Nat → S)
    (hGood : Premise trGood) (hAgree : ∀ t, t ≤ T → obs (trGood t) = obs (trBad t))
    (m : PremiseMonitor Obs) (hsound : MonitorSound Premise obs m) :
    ∀ t, t ≤ T →
      m.refutes (tracePrefix (upStreamOf obs trBad) t) = false ∧
      monitorVerdict m (tracePrefix (upStreamOf obs trBad) t) = .u ∧
      monitorVerdict m (tracePrefix (upStreamOf obs trBad) t) ≠ .t := by
  intro t ht
  have hpass : m.refutes (tracePrefix (upStreamOf obs trGood) t) = false := hsound trGood t hGood
  have hpref : tracePrefix (upStreamOf obs trGood) t = tracePrefix (upStreamOf obs trBad) t :=
    tracePrefix_eq_of_agree fun j hj => hAgree j (Nat.le_trans hj ht)
  have hfalse : m.refutes (tracePrefix (upStreamOf obs trBad) t) = false := hpref ▸ hpass
  have hver : monitorVerdict m (tracePrefix (upStreamOf obs trBad) t) = .u := by
    unfold monitorVerdict
    rw [hfalse]
    rfl
  exact ⟨hfalse, hver, monitorVerdict_never_true m _⟩

/-- **No-Green-Light Anti-Theorem & `Clearing.center_not_derived` Join (`passing_finite_monitors_never_entails_eternal_premise`):**
1. **Temporal No-Green-Light:** For ANY finite horizon `T`, `drainMax`, and upstream stream
   `upStream`, there exist two traces `trGood, trBad` agreeing identically on `0..T` (so every sound
   monitor on `conePlantUpObs` OR `conePlantPortObs` passes both on `0..T` with verdict `.u`),
   where `trGood` satisfies `conePlantPremise drainMax` forever while `trBad` violates it at EVERY
   step `T + 1 + k` forever after `T` (`downReserve = 0`).
2. **Spatial/Cone No-Green-Light + `Clearing.center_not_derived` Join:** `cone_plant_fiber_split`
   passes every sound upstream monitor across ALL `T` while collapsing downstream, joined explicitly
   to `Clearing.center_not_derived` (dependence-closed self-significance leaves the living,
   related dweller uncounted from the clearer's standpoint, while `Clearing.undermines_within_renewal`
   and `Clearing.unsupported_with` witness collapse at step `2` after step-`1` undermining). -/
theorem passing_finite_monitors_never_entails_eternal_premise
    (upStream : Nat → Nat) (drainMax T : Nat) :
    (∃ trGood trBad : Nat → ConePlantState,
      (∀ t, t ≤ T → trGood t = trBad t) ∧
      conePlantPremise drainMax trGood ∧
      (∀ k, ¬ (0 < (trBad (T + 1 + k)).downReserve ∧ (trBad (T + 1 + k)).downBreach = false ∧
        (trBad (T + 1 + k)).downReserve - (trBad (T + 1 + k + 1)).downReserve ≤ drainMax)) ∧
      (∀ m : PremiseMonitor Nat, MonitorSound (conePlantPremise drainMax) conePlantUpObs m →
        ∀ t, t ≤ T → m.refutes (tracePrefix (upStreamOf conePlantUpObs trBad) t) = false ∧
          monitorVerdict m (tracePrefix (upStreamOf conePlantUpObs trBad) t) = .u) ∧
      (∀ m : PremiseMonitor (Nat × Bool), MonitorSound (conePlantPremise drainMax) conePlantPortObs m →
        ∀ t, t ≤ T → m.refutes (tracePrefix (upStreamOf conePlantPortObs trBad) t) = false ∧
          monitorVerdict m (tracePrefix (upStreamOf conePlantPortObs trBad) t) = .u)) ∧
    (Clearing.valuation.Held ∧ (∀ f, Clearing.valuation.SelfSignificance f) ∧
      (∀ p e e', Clearing.valuation.sig p e → Clearing.flow.FedBy Clearing.web e e' →
        Clearing.valuation.sig p e') ∧
      Clearing.valuation.living (.dweller, 0) ∧ ¬ Clearing.valuation.sig .clearer (.dweller, 0) ∧
      ¬ Neutral Clearing.valuation.shares ∧ ¬ Clearing.valuation.Significant ∧
      Clearing.valuation.related (.clearer, 0) (.dweller, 0) ∧
      ¬ Within (fun i => Clearing.own i.1 i.2.1) Clearing.valuation.transmits ∧
      Clearing.web.UnderminingAt 1 .clearer ∧ Clearing.web.active 1 .dweller ∧
      ∀ n, ¬ Clearing.web.active (n + 2) .dweller) := by
  let dGood : Nat → Nat := fun _ => 0
  let dBad : Nat → Nat := fun t => if Nat.blt t T then 0 else drainMax + 1
  let trGood := conePlantRun upStream (drainMax + 1) drainMax dGood
  let trBad := conePlantRun upStream (drainMax + 1) drainMax dBad
  have hAgreeDown : ∀ t, t ≤ T →
      downSeq (drainMax + 1) drainMax dGood t = downSeq (drainMax + 1) drainMax dBad t := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      have htLe : t ≤ T := Nat.le_trans (Nat.le_succ t) ht
      have hlt : t < T := ht
      have hih := ih htLe
      have hblt : Nat.blt t T = true := CoreHelpers.natBlt_true_iff.mpr hlt
      have hd : dBad t = 0 := by
        show (if Nat.blt t T then 0 else drainMax + 1) = 0
        rw [hblt]
        rfl
      show (let prev := downSeq (drainMax + 1) drainMax dGood t
            (prev.1 - 0, Nat.blt drainMax (prev.1 - (prev.1 - 0)))) =
           (let prev := downSeq (drainMax + 1) drainMax dBad t
            (prev.1 - dBad t, Nat.blt drainMax (prev.1 - (prev.1 - dBad t))))
      rw [hd, hih]
  have hAgree : ∀ t, t ≤ T → trGood t = trBad t := by
    intro t ht
    unfold trGood trBad conePlantRun
    rw [hAgreeDown t ht]
  have hGoodPrem : conePlantPremise drainMax trGood :=
    conePlantRun_premise_of_zero upStream (Nat.succ_pos drainMax)
  have hGoodT : (downSeq (drainMax + 1) drainMax dBad T).1 = drainMax + 1 := by
    have heq := (hAgreeDown T (Nat.le_refl T)).symm
    have hconst : ∀ s, (downSeq (drainMax + 1) drainMax dGood s).1 = drainMax + 1 := by
      intro s
      induction s with
      | zero => rfl
      | succ s ih =>
        show (downSeq (drainMax + 1) drainMax dGood s).1 - 0 = drainMax + 1
        exact (Nat.sub_zero _).trans ih
    exact (congrArg Prod.fst heq).trans (hconst T)
  have hBadT1 : (trBad (T + 1)).downReserve = 0 := by
    show (downSeq (drainMax + 1) drainMax dBad T).1 - dBad T = 0
    have hfalse : Nat.blt T T = false := CoreHelpers.natBlt_false_iff.mpr (Nat.le_refl T)
    have hd : dBad T = drainMax + 1 := by
      show (if Nat.blt T T then 0 else drainMax + 1) = drainMax + 1
      rw [hfalse]
      rfl
    rw [hGoodT, hd]
    exact sub_eq_zero_of_le (Nat.le_refl (drainMax + 1))
  have hBadZero : ∀ k, (trBad (T + 1 + k)).downReserve = 0 := by
    intro k
    induction k with
    | zero => exact hBadT1
    | succ k ih =>
      show (downSeq (drainMax + 1) drainMax dBad (T + 1 + k)).1 - dBad (T + 1 + k) = 0
      have ih' : (downSeq (drainMax + 1) drainMax dBad (T + 1 + k)).1 = 0 := ih
      rw [ih']
      exact Nat.zero_sub _
  refine ⟨⟨trGood, trBad, hAgree, hGoodPrem, fun k h => Nat.lt_irrefl 0 ((hBadZero k) ▸ h.1),
      fun m hm t ht => ?_, fun m hm t ht => ?_⟩, ?_⟩
  · have hngl := no_green_light_from_agreement (conePlantPremise drainMax) conePlantUpObs T
      trGood trBad hGoodPrem (fun s hs => congrArg conePlantUpObs (hAgree s hs)) m hm t ht
    exact ⟨hngl.1, hngl.2.1⟩
  · have hngl := no_green_light_from_agreement (conePlantPremise drainMax) conePlantPortObs T
      trGood trBad hGoodPrem (fun s hs => congrArg conePlantPortObs (hAgree s hs)) m hm t ht
    exact ⟨hngl.1, hngl.2.1⟩
  · obtain ⟨hHeld, hSelf, hFed, hLiv, hNotSig, hNotNeu, hNotFull, hRel, hNotTrans⟩ :=
      Clearing.center_not_derived
    obtain ⟨_, _, _, _, _, _, _, _, hUndermine, hDead⟩ := Clearing.undermines_within_renewal
    exact ⟨hHeld, hSelf, hFed, hLiv, hNotSig, hNotNeu, hNotFull, hRel, hNotTrans,
      hUndermine, trivial, hDead⟩

/-- Explicit `Clearing` resource-vs-habitat witness: `Clearing.web` holds `.resource` constant at
`1` across all `t`, while `.habitat` drops `2 → 1 → 0` and `.dweller` loses support from step `2`. -/
theorem clearing_resource_constant_while_habitat_collapses :
    (∀ t, Clearing.web.level t .resource = 1) ∧
    Clearing.web.level 0 .habitat = 2 ∧
    Clearing.web.level 1 .habitat = 1 ∧
    (∀ n, Clearing.web.level (n + 2) .habitat = 0) ∧
    (∀ n, ¬ Clearing.web.Supported (n + 2) .dweller) :=
  ⟨fun _ => rfl, rfl, rfl, fun _ => rfl, Clearing.unsupported_with⟩

end PremiseRecognition

end Becoming

