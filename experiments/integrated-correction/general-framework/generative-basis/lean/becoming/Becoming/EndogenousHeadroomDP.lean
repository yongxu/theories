import Becoming.CoreHelpers
import Becoming.EndogenousDetectionRace

/-!
# Exact Minimum Headroom DP (`Becoming.EndogenousHeadroomDP`)

AI-written (`0`-axiom `Init`-only prototype, 26 November 2026), implementing Astra Ultra's `P1`
minimax headroom dynamic program extending `Becoming.EndogenousDetectionRace` Part C:

1. **Part 1 — Minimax Headroom DP & Constructive Synthesis (`minHeadroom_le_iff_exists_strategy`):**
   Over finite physical transitions `q -[a, o, c]-> q'` (issued action `a`, public receipt `o`,
   nonnegative debit `c : Nat`), tracks worst incurred prefix debit `d : Q → Option Nat`, defines
   zero-probe remedy headroom `V₀` and `k`-probe minimax DP `V k`, constructs `synthStrategy`,
   and proves **`V k d ≤ H` iff there exists a valid receipt-only `k`-probe strategy with
   worst-case total debit `≤ H`**.
2. **Part 2 — Correlated `2 vs 4` Sharpness Witness (`correlated_headroom_2_vs_naive_sum_4`):**
   On two worlds whose prefix debits `(2, 0)` anti-correlate with diagnostic debits `(0, 2)`,
   `V₀ = ∞`, exact required headroom `V₁ = 2` (attained at `H = 2`, impossible for every
   receipt-only 1-probe strategy at `H = 1`), whereas worst-prefix + worst-diag gives `4`.
3. **Part 3 — Obstruction Countermodels:**
   - `silent_positive_debit_cycle_no_finite_headroom`: quiet loops with debit `≥ 1` per tick
     exceed every finite global headroom bound `H`.
   - `captured_action_breaks_winning_strategy`: silent substitution on the post-diagnostic
     remedy flips the `H = 2` winning strategy's cost to `∞`.

Promoted into core `Becoming` (`L2`, `0`-axiom `Init`-only, Lean `v4.30.0-rc2`, `0` `MARKET_WORDS`).
-/

namespace Becoming

namespace EndogenousHeadroomDP

/-! ## Part 1: Extended Debits, Belief Update, and Minimax Headroom DP -/

section MinimaxDP

/-- Extended nonnegative debit: finite `Nat` cost or `.inf` (infeasible / unbounded). -/
inductive ExtNat where
  | fin (n : Nat)
  | inf

def extLe : ExtNat → ExtNat → Bool
  | .fin a, .fin b => Nat.ble a b
  | .fin _, .inf => true
  | .inf, .fin _ => false
  | .inf, .inf => true

abbrev ExtLe (x y : ExtNat) : Prop := extLe x y = true

def extAdd : ExtNat → ExtNat → ExtNat
  | .fin a, .fin b => .fin (a + b)
  | .fin _, .inf => .inf
  | .inf, .fin _ => .inf
  | .inf, .inf => .inf

def extMax (a b : ExtNat) : ExtNat :=
  if extLe a b then b else a

def extMin (a b : ExtNat) : ExtNat :=
  if extLe a b then a else b

theorem extLe_refl : ∀ x : ExtNat, ExtLe x x
  | .fin n => (CoreHelpers.natBle_true_iff n n).mpr (Nat.le_refl n)
  | .inf => rfl

theorem extLe_trans : ∀ {x y z : ExtNat}, ExtLe x y → ExtLe y z → ExtLe x z
  | .fin a, .fin b, .fin c, hab, hbc =>
    (CoreHelpers.natBle_true_iff a c).mpr
      (Nat.le_trans ((CoreHelpers.natBle_true_iff a b).mp hab)
                    ((CoreHelpers.natBle_true_iff b c).mp hbc))
  | .fin _, .fin _, .inf, _, _ => rfl
  | .fin _, .inf, .inf, _, _ => rfl
  | .fin _, .inf, .fin _, _, hbc => Bool.noConfusion hbc
  | .inf, .fin _, _, hab, _ => Bool.noConfusion hab
  | .inf, .inf, .inf, _, _ => rfl
  | .inf, .inf, .fin _, _, hbc => Bool.noConfusion hbc

theorem extLe_total : ∀ x y : ExtNat, ExtLe x y ∨ ExtLe y x
  | .fin a, .fin b =>
    (Nat.le_or_le a b).elim
      (fun h => .inl ((CoreHelpers.natBle_true_iff a b).mpr h))
      (fun h => .inr ((CoreHelpers.natBle_true_iff b a).mpr h))
  | .fin _, .inf => .inl rfl
  | .inf, .fin _ => .inr rfl
  | .inf, .inf => .inl rfl

theorem extLe_fin_iff (a b : Nat) : ExtLe (.fin a) (.fin b) ↔ a ≤ b :=
  CoreHelpers.natBle_true_iff a b

theorem le_extMax_left (a b : ExtNat) : ExtLe a (extMax a b) := by
  unfold extMax
  cases h : extLe a b with
  | true => exact h
  | false => exact extLe_refl a

theorem le_extMax_right (a b : ExtNat) : ExtLe b (extMax a b) := by
  unfold extMax
  cases h : extLe a b with
  | true => exact extLe_refl b
  | false =>
    exact (extLe_total a b).elim
      (fun hab => Bool.noConfusion (hab.symm.trans h))
      id

theorem extMax_le {a b c : ExtNat} (ha : ExtLe a c) (hb : ExtLe b c) : ExtLe (extMax a b) c := by
  unfold extMax
  cases extLe a b with
  | true => exact hb
  | false => exact ha

theorem extMin_le_left (a b : ExtNat) : ExtLe (extMin a b) a := by
  unfold extMin
  cases h : extLe a b with
  | true => exact extLe_refl a
  | false =>
    exact (extLe_total a b).elim
      (fun hab => Bool.noConfusion (hab.symm.trans h))
      id

theorem extMin_le_right (a b : ExtNat) : ExtLe (extMin a b) b := by
  unfold extMin
  cases h : extLe a b with
  | true => exact h
  | false => exact extLe_refl b

theorem extMin_le_iff {a b c : ExtNat} : ExtLe (extMin a b) c ↔ ExtLe a c ∨ ExtLe b c := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · unfold extMin at h
    cases hEq : extLe a b with
    | true => rw [hEq] at h; exact .inl h
    | false => rw [hEq] at h; exact .inr h
  · exact h.elim (fun ha => extLe_trans (extMin_le_left a b) ha)
                 (fun hb => extLe_trans (extMin_le_right a b) hb)

/-- Folded maximum over a list of candidates (`[] ↦ .fin 0`). -/
def foldExtMax {α : Type} (xs : List α) (f : α → ExtNat) : ExtNat :=
  xs.foldr (fun x acc => extMax (f x) acc) (.fin 0)

/-- Folded minimum over a list of candidates (`[] ↦ .inf`). -/
def foldExtMin {α : Type} (xs : List α) (f : α → ExtNat) : ExtNat :=
  xs.foldr (fun x acc => extMin (f x) acc) .inf

theorem foldExtMax_le_of_all {α : Type} {f : α → ExtNat} {c : ExtNat} (h0 : ExtLe (.fin 0) c) :
    ∀ {xs : List α}, (∀ x, x ∈ xs → ExtLe (f x) c) → ExtLe (foldExtMax xs f) c
  | [], _ => h0
  | x :: xs, hall =>
    extMax_le (hall x (.head xs)) (foldExtMax_le_of_all h0 fun y my => hall y (.tail x my))

theorem le_foldExtMax_of_mem {α : Type} {f : α → ExtNat} :
    ∀ {xs : List α} {x : α}, x ∈ xs → ExtLe (f x) (foldExtMax xs f)
  | [], _, mem => absurd mem ListTests.not_mem_nil
  | _ :: _, _, .head _ => le_extMax_left _ _
  | _ :: _, _, .tail _ mem => extLe_trans (le_foldExtMax_of_mem mem) (le_extMax_right _ _)

theorem fin_zero_le_foldExtMax {α : Type} (xs : List α) (f : α → ExtNat) :
    ExtLe (.fin 0) (foldExtMax xs f) := by
  induction xs with
  | nil => exact extLe_refl (.fin 0)
  | cons _ _ ih =>
    unfold foldExtMax
    dsimp only [List.foldr]
    exact extLe_trans ih (le_extMax_right _ _)

theorem foldExtMin_le_of_mem {α : Type} {f : α → ExtNat} :
    ∀ {xs : List α} {x : α}, x ∈ xs → ExtLe (foldExtMin xs f) (f x)
  | [], _, mem => absurd mem ListTests.not_mem_nil
  | _ :: _, _, .head _ => extMin_le_left _ _
  | _ :: _, _, .tail _ mem => extLe_trans (extMin_le_right _ _) (foldExtMin_le_of_mem mem)

/-- Computable minimizer selection over a list (`[] ↦ fallback`), used to build strategies
constructively without `Classical.choice`. -/
def pickMin {α : Type} (f : α → ExtNat) (fallback : α) : List α → α
  | [] => fallback
  | x :: xs =>
    if extLe (f x) (foldExtMin xs f) then x else pickMin f fallback xs

theorem pickMin_mem {α : Type} (f : α → ExtNat) (fallback : α) :
    ∀ {xs : List α}, xs ≠ [] → pickMin f fallback xs ∈ xs
  | [], hne => absurd rfl hne
  | x :: xs, _ => by
    unfold pickMin
    cases hEq : extLe (f x) (foldExtMin xs f) with
    | true => exact .head xs
    | false =>
      cases xs with
      | nil =>
        have hInf : extLe (f x) .inf = true := by cases f x <;> rfl
        exact absurd hInf (by rw [show foldExtMin ([] : List α) f = .inf from rfl] at hEq; rw [hEq]; decide)
      | cons y ys =>
        exact .tail x (pickMin_mem f fallback (fun h => by cases h))

theorem pickMin_le {α : Type} (f : α → ExtNat) (fallback : α) :
    ∀ {xs : List α}, xs ≠ [] → ExtLe (f (pickMin f fallback xs)) (foldExtMin xs f)
  | [], hne => absurd rfl hne
  | x :: xs, _ => by
    change ExtLe (f (if extLe (f x) (foldExtMin xs f) then x else pickMin f fallback xs))
      (extMin (f x) (foldExtMin xs f))
    cases hEq : extLe (f x) (foldExtMin xs f) with
    | true =>
      rw [if_pos rfl]
      have hMin : extMin (f x) (foldExtMin xs f) = f x := by
        unfold extMin; rw [hEq]; rfl
      rw [hMin]; exact extLe_refl _
    | false =>
      rw [if_neg (fun ht => Bool.noConfusion ht)]
      have hMin : extMin (f x) (foldExtMin xs f) = foldExtMin xs f := by
        unfold extMin; rw [hEq]; rfl
      rw [hMin]
      cases xs with
      | nil =>
        have hInf : extLe (f x) .inf = true := by cases f x <;> rfl
        exact absurd hInf (by rw [show foldExtMin ([] : List α) f = .inf from rfl] at hEq; rw [hEq]; decide)
      | cons y ys =>
        exact pickMin_le f fallback (fun h => by cases h)

/-- Option-Nat maximum used when aggregating prior path debits reaching state `q'`. -/
def optNatMax : Option Nat → Option Nat → Option Nat
  | Option.none, y => y
  | Option.some a, Option.none => Option.some a
  | Option.some a, Option.some b => Option.some (CoreHelpers.natMax a b)

/-- Transition entry `(q, a, o, c, q')`: from physical state `q`, issued action `a` produces
public receipt `o`, incurs physical debit `c : Nat`, and transitions to `q'`. -/
abbrev TransEntry (Q Act Obs : Type) := Q × Act × Obs × Nat × Q

/-- Belief-debit update: for each successor `q'`, retain the maximum incurred debit across all
compatible predecessors `q -[a, o, c]-> q'` with `d q = some d₀`. Unreachable states get `none`. -/
def stepBelief {Q Act Obs : Type}
    (eqQ : Q → Q → Bool) (eqA : Act → Act → Bool) (eqO : Obs → Obs → Bool)
    (trans : List (TransEntry Q Act Obs)) (d : Q → Option Nat) (a : Act) (o : Obs) (q' : Q) :
    Option Nat :=
  trans.foldr (fun entry acc =>
    if eqA entry.2.1 a && eqO entry.2.2.1 o && eqQ entry.2.2.2.2 q' then
      match d entry.1 with
      | Option.none => acc
      | Option.some d₀ => optNatMax (Option.some (d₀ + entry.2.2.2.1)) acc
    else acc) Option.none

/-- State contribution to remedy `r`'s worst-case total debit under belief `d`. -/
def stateRemDraw {Q Rem : Type} (b_r : Rem → Q → ExtNat) (r : Rem) (d : Q → Option Nat) (q : Q) :
    ExtNat :=
  match d q with
  | Option.none => .fin 0
  | Option.some d₀ => extAdd (.fin d₀) (b_r r q)

/-- Worst-case total debit of executing remedy `r` immediately from belief `d`. -/
def remedyDraw {Q Rem : Type} (qs : List Q) (b_r : Rem → Q → ExtNat) (r : Rem)
    (d : Q → Option Nat) : ExtNat :=
  foldExtMax qs (stateRemDraw b_r r d)

/-- Zero-probe minimum required headroom over remedy library `remedies`. -/
def V0 {Q Rem : Type} (remedies : List Rem) (qs : List Q) (b_r : Rem → Q → ExtNat)
    (d : Q → Option Nat) : ExtNat :=
  foldExtMin remedies (fun r => remedyDraw qs b_r r d)

/-- Minimax required headroom with at most `k` receipt-based diagnostic probes before committing
to a remedy from `remedies`. -/
def V {Q Act Obs Rem : Type}
    (acts : List Act) (obsList : List Obs) (remedies : List Rem) (qs : List Q)
    (b_r : Rem → Q → ExtNat) (trans : List (TransEntry Q Act Obs))
    (eqQ : Q → Q → Bool) (eqA : Act → Act → Bool) (eqO : Obs → Obs → Bool) :
    Nat → (Q → Option Nat) → ExtNat
  | 0, d => V0 remedies qs b_r d
  | k + 1, d =>
    extMin (V0 remedies qs b_r d)
      (foldExtMin acts (fun a =>
        foldExtMax obsList (fun o =>
          V acts obsList remedies qs b_r trans eqQ eqA eqO k (stepBelief eqQ eqA eqO trans d a o))))

def VStep {Q Act Obs Rem : Type}
    (acts : List Act) (obsList : List Obs) (remedies : List Rem) (qs : List Q)
    (b_r : Rem → Q → ExtNat) (trans : List (TransEntry Q Act Obs))
    (eqQ : Q → Q → Bool) (eqA : Act → Act → Bool) (eqO : Obs → Obs → Bool)
    (k : Nat) (d : Q → Option Nat) : ExtNat :=
  foldExtMin acts (fun a =>
    foldExtMax obsList (fun o =>
      V acts obsList remedies qs b_r trans eqQ eqA eqO k (stepBelief eqQ eqA eqO trans d a o)))

/-- Receipt-only adaptive strategy with at most `k` probes before selecting a remedy. -/
inductive Strategy (Act Obs Rem : Type) : Nat → Type where
  | stop {k : Nat} (r : Rem) : Strategy Act Obs Rem k
  | probe {k : Nat} (a : Act) (next : Obs → Strategy Act Obs Rem k) : Strategy Act Obs Rem (k + 1)

/-- Validity predicate ensuring every selected action belongs to `acts` and every selected remedy
belongs to `remedies`. -/
def StrategyValid {Act Obs Rem : Type} (acts : List Act) (remedies : List Rem) :
    {k : Nat} → Strategy Act Obs Rem k → Prop
  | _, .stop r => r ∈ remedies
  | _, .probe a nxt => a ∈ acts ∧ ∀ o, StrategyValid acts remedies (nxt o)

/-- Worst-case total debit of executing receipt-only strategy `σ` from belief `d`. -/
def stratDraw {Q Act Obs Rem : Type}
    (obsList : List Obs) (qs : List Q) (b_r : Rem → Q → ExtNat)
    (trans : List (TransEntry Q Act Obs))
    (eqQ : Q → Q → Bool) (eqA : Act → Act → Bool) (eqO : Obs → Obs → Bool) :
    {k : Nat} → Strategy Act Obs Rem k → (Q → Option Nat) → ExtNat
  | _, .stop r, d => remedyDraw qs b_r r d
  | _ + 1, .probe a nxt, d =>
    foldExtMax obsList (fun o =>
      stratDraw obsList qs b_r trans eqQ eqA eqO (nxt o) (stepBelief eqQ eqA eqO trans d a o))

theorem V_le_V0 {Q Act Obs Rem : Type}
    (acts : List Act) (obsList : List Obs) (remedies : List Rem) (qs : List Q)
    (b_r : Rem → Q → ExtNat) (trans : List (TransEntry Q Act Obs))
    (eqQ : Q → Q → Bool) (eqA : Act → Act → Bool) (eqO : Obs → Obs → Bool) :
    ∀ (k : Nat) (d : Q → Option Nat),
      ExtLe (V acts obsList remedies qs b_r trans eqQ eqA eqO k d) (V0 remedies qs b_r d)
  | 0, _ => extLe_refl _
  | _ + 1, _ => extMin_le_left _ _

/-- **DP Lower Bound (`V_le_stratDraw`):**
Every valid receipt-only `k`-probe strategy incurs worst-case debit at least `V k d`. -/
theorem V_le_stratDraw {Q Act Obs Rem : Type}
    (acts : List Act) (obsList : List Obs) (remedies : List Rem) (qs : List Q)
    (b_r : Rem → Q → ExtNat) (trans : List (TransEntry Q Act Obs))
    (eqQ : Q → Q → Bool) (eqA : Act → Act → Bool) (eqO : Obs → Obs → Bool) :
    ∀ {k : Nat} (σ : Strategy Act Obs Rem k) (d : Q → Option Nat),
      StrategyValid acts remedies σ →
      ExtLe (V acts obsList remedies qs b_r trans eqQ eqA eqO k d)
            (stratDraw obsList qs b_r trans eqQ eqA eqO σ d)
  | k, .stop r, d, hr =>
    extLe_trans (V_le_V0 acts obsList remedies qs b_r trans eqQ eqA eqO k d)
      (foldExtMin_le_of_mem hr)
  | k + 1, .probe a nxt, d, ⟨ha, hnxt⟩ => by
    have hMax : ExtLe
        (foldExtMax obsList (fun o =>
          V acts obsList remedies qs b_r trans eqQ eqA eqO k (stepBelief eqQ eqA eqO trans d a o)))
        (foldExtMax obsList (fun o =>
          stratDraw obsList qs b_r trans eqQ eqA eqO (nxt o) (stepBelief eqQ eqA eqO trans d a o))) :=
      foldExtMax_le_of_all (fin_zero_le_foldExtMax obsList _) (fun o mo =>
        extLe_trans
          (V_le_stratDraw acts obsList remedies qs b_r trans eqQ eqA eqO
            (nxt o) (stepBelief eqQ eqA eqO trans d a o) (hnxt o))
          (le_foldExtMax_of_mem (f := fun o' =>
            stratDraw obsList qs b_r trans eqQ eqA eqO (nxt o') (stepBelief eqQ eqA eqO trans d a o')) mo))
    exact extLe_trans (extMin_le_right _ _) (extLe_trans (foldExtMin_le_of_mem ha) hMax)

/-- **Constructive DP Strategy Synthesis (`synthStrategy`):**
Builds the explicit receipt-only `k`-probe strategy attaining `V k d` without `Classical.choice`. -/
def synthStrategy {Q Act Obs Rem : Type}
    (acts : List Act) (obsList : List Obs) (remedies : List Rem) (qs : List Q)
    (b_r : Rem → Q → ExtNat) (trans : List (TransEntry Q Act Obs))
    (eqQ : Q → Q → Bool) (eqA : Act → Act → Bool) (eqO : Obs → Obs → Bool)
    (a₀ : Act) (r₀ : Rem) : (k : Nat) → (Q → Option Nat) → Strategy Act Obs Rem k
  | 0, d => .stop (pickMin (fun r => remedyDraw qs b_r r d) r₀ remedies)
  | k + 1, d =>
    if extLe (V0 remedies qs b_r d) (VStep acts obsList remedies qs b_r trans eqQ eqA eqO k d) then
      .stop (pickMin (fun r => remedyDraw qs b_r r d) r₀ remedies)
    else
      .probe (pickMin (fun a =>
        foldExtMax obsList (fun o =>
          V acts obsList remedies qs b_r trans eqQ eqA eqO k (stepBelief eqQ eqA eqO trans d a o)))
        a₀ acts) (fun o =>
        synthStrategy acts obsList remedies qs b_r trans eqQ eqA eqO a₀ r₀ k
          (stepBelief eqQ eqA eqO trans d (pickMin (fun a =>
            foldExtMax obsList (fun o' =>
              V acts obsList remedies qs b_r trans eqQ eqA eqO k (stepBelief eqQ eqA eqO trans d a o')))
            a₀ acts) o))

theorem synthStrategy_valid {Q Act Obs Rem : Type}
    (acts : List Act) (obsList : List Obs) (remedies : List Rem) (qs : List Q)
    (b_r : Rem → Q → ExtNat) (trans : List (TransEntry Q Act Obs))
    (eqQ : Q → Q → Bool) (eqA : Act → Act → Bool) (eqO : Obs → Obs → Bool)
    (a₀ : Act) (r₀ : Rem) (hActs : acts ≠ []) (hRem : remedies ≠ []) :
    ∀ (k : Nat) (d : Q → Option Nat),
      StrategyValid acts remedies
        (synthStrategy acts obsList remedies qs b_r trans eqQ eqA eqO a₀ r₀ k d)
  | 0, d => pickMin_mem (fun r => remedyDraw qs b_r r d) r₀ hRem
  | k + 1, d => by
    unfold synthStrategy
    cases hCmp : extLe (V0 remedies qs b_r d) (VStep acts obsList remedies qs b_r trans eqQ eqA eqO k d) with
    | true =>
      rw [if_pos rfl]
      exact pickMin_mem (fun r => remedyDraw qs b_r r d) r₀ hRem
    | false =>
      rw [if_neg (fun ht => Bool.noConfusion ht)]
      exact ⟨pickMin_mem _ a₀ hActs,
        fun _ => synthStrategy_valid acts obsList remedies qs b_r trans eqQ eqA eqO a₀ r₀ hActs hRem k _⟩

theorem synthStrategy_draw_le {Q Act Obs Rem : Type}
    (acts : List Act) (obsList : List Obs) (remedies : List Rem) (qs : List Q)
    (b_r : Rem → Q → ExtNat) (trans : List (TransEntry Q Act Obs))
    (eqQ : Q → Q → Bool) (eqA : Act → Act → Bool) (eqO : Obs → Obs → Bool)
    (a₀ : Act) (r₀ : Rem) (hActs : acts ≠ []) (hRem : remedies ≠ []) :
    ∀ (k : Nat) (d : Q → Option Nat),
      ExtLe (stratDraw obsList qs b_r trans eqQ eqA eqO
              (synthStrategy acts obsList remedies qs b_r trans eqQ eqA eqO a₀ r₀ k d) d)
            (V acts obsList remedies qs b_r trans eqQ eqA eqO k d)
  | 0, d => pickMin_le (fun r => remedyDraw qs b_r r d) r₀ hRem
  | k + 1, d => by
    unfold synthStrategy
    cases hCmp : extLe (V0 remedies qs b_r d) (VStep acts obsList remedies qs b_r trans eqQ eqA eqO k d) with
    | true =>
      rw [if_pos rfl]
      have hMin : extMin (V0 remedies qs b_r d) (VStep acts obsList remedies qs b_r trans eqQ eqA eqO k d) =
          V0 remedies qs b_r d := by
        unfold extMin; rw [hCmp]; rfl
      change ExtLe (remedyDraw qs b_r (pickMin (fun r => remedyDraw qs b_r r d) r₀ remedies) d)
        (extMin (V0 remedies qs b_r d) (VStep acts obsList remedies qs b_r trans eqQ eqA eqO k d))
      rw [hMin]
      exact pickMin_le (fun r => remedyDraw qs b_r r d) r₀ hRem
    | false =>
      rw [if_neg (fun ht => Bool.noConfusion ht)]
      have hMin : extMin (V0 remedies qs b_r d) (VStep acts obsList remedies qs b_r trans eqQ eqA eqO k d) =
          VStep acts obsList remedies qs b_r trans eqQ eqA eqO k d := by
        unfold extMin; rw [hCmp]; rfl
      change ExtLe (foldExtMax obsList (fun o => _))
        (extMin (V0 remedies qs b_r d) (VStep acts obsList remedies qs b_r trans eqQ eqA eqO k d))
      rw [hMin]
      let aBest := pickMin (fun a =>
        foldExtMax obsList (fun o =>
          V acts obsList remedies qs b_r trans eqQ eqA eqO k (stepBelief eqQ eqA eqO trans d a o)))
        a₀ acts
      have hBest : ExtLe
          (foldExtMax obsList (fun o =>
            V acts obsList remedies qs b_r trans eqQ eqA eqO k (stepBelief eqQ eqA eqO trans d aBest o)))
          (VStep acts obsList remedies qs b_r trans eqQ eqA eqO k d) :=
        pickMin_le (fun a =>
          foldExtMax obsList (fun o =>
            V acts obsList remedies qs b_r trans eqQ eqA eqO k (stepBelief eqQ eqA eqO trans d a o)))
          a₀ hActs
      have hStep : ExtLe
          (foldExtMax obsList (fun o =>
            stratDraw obsList qs b_r trans eqQ eqA eqO
              (synthStrategy acts obsList remedies qs b_r trans eqQ eqA eqO a₀ r₀ k
                (stepBelief eqQ eqA eqO trans d aBest o))
              (stepBelief eqQ eqA eqO trans d aBest o)))
          (foldExtMax obsList (fun o =>
            V acts obsList remedies qs b_r trans eqQ eqA eqO k
              (stepBelief eqQ eqA eqO trans d aBest o))) :=
        foldExtMax_le_of_all
          (fin_zero_le_foldExtMax obsList (fun o =>
            V acts obsList remedies qs b_r trans eqQ eqA eqO k
              (stepBelief eqQ eqA eqO trans d aBest o)))
          (fun o mo =>
            extLe_trans
              (synthStrategy_draw_le acts obsList remedies qs b_r trans eqQ eqA eqO a₀ r₀ hActs hRem k
                (stepBelief eqQ eqA eqO trans d aBest o))
              (le_foldExtMax_of_mem (f := fun o' =>
                V acts obsList remedies qs b_r trans eqQ eqA eqO k
                  (stepBelief eqQ eqA eqO trans d aBest o')) mo))
      exact extLe_trans hStep hBest

/-- **Exact Minimax Headroom Iff (`minHeadroom_le_iff_exists_strategy`):**
At any belief `d` and probe budget `k`, `V k d ≤ H` iff there exists a valid receipt-only
`k`-probe strategy whose worst-case total debit is at most `H`. -/
theorem minHeadroom_le_iff_exists_strategy {Q Act Obs Rem : Type}
    (acts : List Act) (obsList : List Obs) (remedies : List Rem) (qs : List Q)
    (b_r : Rem → Q → ExtNat) (trans : List (TransEntry Q Act Obs))
    (eqQ : Q → Q → Bool) (eqA : Act → Act → Bool) (eqO : Obs → Obs → Bool)
    (a₀ : Act) (r₀ : Rem) (hActs : acts ≠ []) (hRem : remedies ≠ [])
    (k : Nat) (d : Q → Option Nat) (H : Nat) :
    ExtLe (V acts obsList remedies qs b_r trans eqQ eqA eqO k d) (.fin H) ↔
      ∃ σ : Strategy Act Obs Rem k,
        StrategyValid acts remedies σ ∧
        ExtLe (stratDraw obsList qs b_r trans eqQ eqA eqO σ d) (.fin H) :=
  ⟨fun hV =>
    ⟨synthStrategy acts obsList remedies qs b_r trans eqQ eqA eqO a₀ r₀ k d,
     synthStrategy_valid acts obsList remedies qs b_r trans eqQ eqA eqO a₀ r₀ hActs hRem k d,
     extLe_trans (synthStrategy_draw_le acts obsList remedies qs b_r trans eqQ eqA eqO a₀ r₀ hActs hRem k d) hV⟩,
   fun ⟨σ, hVal, hCost⟩ =>
    extLe_trans (V_le_stratDraw acts obsList remedies qs b_r trans eqQ eqA eqO σ d hVal) hCost⟩

end MinimaxDP

/-! ## Part 2: `2 vs 4` Correlated Headroom Sharpness Witness -/

namespace CorrelatedTwoWorldWitness

inductive W2 where | wLeft | wRight
inductive Act2 where | diag
inductive Obs2 where | oLeft | oRight
inductive Rem2 where | remLeft | remRight

def eqW2 : W2 → W2 → Bool
  | .wLeft, .wLeft => true
  | .wLeft, .wRight => false
  | .wRight, .wLeft => false
  | .wRight, .wRight => true

def eqAct2 : Act2 → Act2 → Bool
  | .diag, .diag => true

def eqObs2 : Obs2 → Obs2 → Bool
  | .oLeft, .oLeft => true
  | .oLeft, .oRight => false
  | .oRight, .oLeft => false
  | .oRight, .oRight => true

def qList2 : List W2 := [.wLeft, .wRight]
def actList2 : List Act2 := [.diag]
def obsList2 : List Obs2 := [.oLeft, .oRight]
def remList2 : List Rem2 := [.remLeft, .remRight]

/-- Prior debits at contradiction: `wLeft` has incurred `2`, `wRight` has incurred `0`. -/
def dInit2 : W2 → Option Nat
  | .wLeft => Option.some 2
  | .wRight => Option.some 0

/-- Diagnostic `.diag` costs `0` on `wLeft` (`oLeft`) and `2` on `wRight` (`oRight`). -/
def trans2 : List (TransEntry W2 Act2 Obs2) :=
  [(.wLeft, .diag, .oLeft, 0, .wLeft),
   (.wRight, .diag, .oRight, 2, .wRight)]

/-- Incompatible remedies: `remLeft` rescues only `wLeft`; `remRight` rescues only `wRight`. -/
def bRem2 : Rem2 → W2 → ExtNat
  | .remLeft, .wLeft => .fin 0
  | .remLeft, .wRight => .inf
  | .remRight, .wLeft => .inf
  | .remRight, .wRight => .fin 0

/-- **`2 vs 4` Correlated Headroom Theorem (`correlated_headroom_2_vs_naive_sum_4`):**
1. Zero probes cannot separate the incompatible remedies (`V 0 dInit2 = .inf`).
2. One diagnostic probe reduces exact required headroom to `V 1 dInit2 = .fin 2`.
3. By `minHeadroom_le_iff_exists_strategy`, a valid 1-probe strategy exists at `H = 2` and
   NO valid 1-probe receipt-only strategy succeeds at `H = 1`.
4. Naive additive worst-prefix + worst-diagnostic (`2 + 2 = 4`) exceeds exact `V 1 = 2`. -/
theorem correlated_headroom_2_vs_naive_sum_4 :
    V actList2 obsList2 remList2 qList2 bRem2 trans2 eqW2 eqAct2 eqObs2 0 dInit2 = .inf ∧
    V actList2 obsList2 remList2 qList2 bRem2 trans2 eqW2 eqAct2 eqObs2 1 dInit2 = .fin 2 ∧
    (∃ σ : Strategy Act2 Obs2 Rem2 1,
      StrategyValid actList2 remList2 σ ∧
      ExtLe (stratDraw obsList2 qList2 bRem2 trans2 eqW2 eqAct2 eqObs2 σ dInit2) (.fin 2)) ∧
    (∀ σ : Strategy Act2 Obs2 Rem2 1,
      StrategyValid actList2 remList2 σ →
      ¬ ExtLe (stratDraw obsList2 qList2 bRem2 trans2 eqW2 eqAct2 eqObs2 σ dInit2) (.fin 1)) ∧
    (2 < 2 + 2) := by
  have hV0 : V actList2 obsList2 remList2 qList2 bRem2 trans2 eqW2 eqAct2 eqObs2 0 dInit2 = .inf := rfl
  have hV1 : V actList2 obsList2 remList2 qList2 bRem2 trans2 eqW2 eqAct2 eqObs2 1 dInit2 = .fin 2 := rfl
  have hExist := (minHeadroom_le_iff_exists_strategy actList2 obsList2 remList2 qList2 bRem2 trans2
    eqW2 eqAct2 eqObs2 .diag .remLeft (fun h => by cases h) (fun h => by cases h)
    1 dInit2 2).mp (by rw [hV1]; rfl)
  have hNo1 : ∀ σ : Strategy Act2 Obs2 Rem2 1, StrategyValid actList2 remList2 σ →
      ¬ ExtLe (stratDraw obsList2 qList2 bRem2 trans2 eqW2 eqAct2 eqObs2 σ dInit2) (.fin 1) := by
    intro σ hVal hLe
    have hV1Le := (minHeadroom_le_iff_exists_strategy actList2 obsList2 remList2 qList2 bRem2 trans2
      eqW2 eqAct2 eqObs2 .diag .remLeft (fun h => by cases h) (fun h => by cases h)
      1 dInit2 1).mpr ⟨σ, hVal, hLe⟩
    rw [hV1] at hV1Le
    exact Bool.noConfusion hV1Le
  exact ⟨hV0, hV1, hExist, hNo1, by decide⟩

end CorrelatedTwoWorldWitness

/-! ## Part 3: Obstruction Countermodels -/

section Obstructions

open CorrelatedTwoWorldWitness

/-- **Obstruction 1 (`silent_positive_debit_cycle_no_finite_headroom`):**
A quiet cycle that accrues debit `stepDebit ≥ 1` per step without emitting any discrepancy
exceeds every finite global headroom bound `H`. -/
def quietLoopDebit (stepDebit t : Nat) : Nat := stepDebit * t

theorem silent_positive_debit_cycle_no_finite_headroom (stepDebit : Nat) (hPos : 1 ≤ stepDebit)
    (H : Nat) : ∃ t : Nat, H < quietLoopDebit stepDebit t :=
  ⟨H + 1, by
    unfold quietLoopDebit
    have hMul : 1 * (H + 1) ≤ stepDebit * (H + 1) := Nat.mul_le_mul_right (H + 1) hPos
    rw [Nat.one_mul] at hMul
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self H) hMul⟩

/-- **Obstruction 2 (`captured_action_breaks_winning_strategy`):**
If gate capture silently substitutes `.remLeft` for `.remRight` on `wRight`, both library
remedies incur `.inf` on `wRight`, raising `V 1 dInit2` from `.fin 2` to `.inf` and defeating
every `k = 1` strategy for every finite headroom `H`. -/
def bRemCaptured : Rem2 → W2 → ExtNat
  | .remLeft, .wLeft => .fin 0
  | .remLeft, .wRight => .inf
  | .remRight, .wLeft => .inf
  | .remRight, .wRight => .inf

theorem captured_action_breaks_winning_strategy (H : Nat)
    (σ : Strategy Act2 Obs2 Rem2 1) (hVal : StrategyValid actList2 remList2 σ) :
    ¬ ExtLe (stratDraw obsList2 qList2 bRemCaptured trans2 eqW2 eqAct2 eqObs2 σ dInit2) (.fin H) := by
  intro hLe
  have hV := (minHeadroom_le_iff_exists_strategy actList2 obsList2 remList2 qList2 bRemCaptured trans2
    eqW2 eqAct2 eqObs2 .diag .remLeft (fun h => by cases h) (fun h => by cases h)
    1 dInit2 H).mpr ⟨σ, hVal, hLe⟩
  have hInf : V actList2 obsList2 remList2 qList2 bRemCaptured trans2 eqW2 eqAct2 eqObs2 1 dInit2 = .inf := rfl
  rw [hInf] at hV
  exact Bool.noConfusion hV

end Obstructions

end EndogenousHeadroomDP

end Becoming
