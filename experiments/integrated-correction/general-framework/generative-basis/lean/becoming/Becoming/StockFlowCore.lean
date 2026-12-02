import Becoming.Continuation
import Becoming.WayStepCore
import Becoming.Kernel.DissipativeOpen

/-!
# StockFlowCore: unclamped unit-stock Web/Flow carrier and finite-horizon pre-overdraw bridges

Explanatory Compression Wave 4, 28 November 2026.

Extracted below `Becoming.StockFlowBridge` and `Becoming.UnifiedDrawdown` so that the unclamped
`Web Unit Unit` + `Flow Unit Unit` carrier (`unitWeb`, `unitFlow`, `lineWeb`, `lineFlow`,
`wayWeb`, `wayFlow`), clamped-step discrepancy laws, and finite-horizon pre-overdraw balance
theorems compile directly on `Becoming.Continuation` and `Becoming.WayStepCore` without pulling
`Becoming.Stock`, `Becoming.WayUnderARule`, or `Becoming.LineOnAStock`.

Every declaration preserves its exact fully qualified name under `Becoming.WayUnderARule` or
`Becoming.StockFlowBridge`, exact signature, and empty axiom report.
-/

namespace Becoming

/-! ## 1. Pre-overdraw strict bound in `Becoming.WayUnderARule` -/

namespace WayUnderARule

/-- Units reachable in `n` generations from initial way `w₀` under some sequence of rules in `R`. -/
inductive ReachUnit {U R : Type} (kids : R → U → List U) (w₀ : List U) : Nat → U → Prop
  | start {u : U} : u ∈ w₀ → ReachUnit kids w₀ 0 u
  | step {n : Nat} {g : R} {u v : U} :
      ReachUnit kids w₀ n u → v ∈ kids g u → ReachUnit kids w₀ (n + 1) v

/-- Every unit reachable along any sequence of rule generations from `w₀` needs something positive. -/
def Needing {U R : Type} (need : U → Nat) (kids : R → U → List U) (w₀ : List U) : Prop :=
  ∀ n u, ReachUnit kids w₀ n u → 0 < need u

/-- Every unit present in `(WayUnderARule.course ... s n).1.1` is reachable from `s.1.1` in `n` steps. -/
theorem reachUnit_course {U R : Type} {need : U → Nat} {kids : R → U → List U}
    {next : List U → R → R} {giving : Nat → Nat} {use : U → Nat} {s : (List U × R) × Nat} :
    ∀ (n : Nat) {u : U},
      u ∈ (course need kids next giving use s n).1.1 → ReachUnit kids s.1.1 n u
  | 0, _, mu => .start mu
  | n + 1, _, mu => by
    have hmem : _ ∈ LineOnAStock.after need (kids (course need kids next giving use s n).1.2)
        (course need kids next giving use s n).1.1 (course need kids next giving use s n).2 := mu
    match LineOnAStock.mem_after_iff.mp hmem with
    | ⟨p, mp, _, mk⟩ => exact .step (reachUnit_course n mp) mk

/-- Pre-overdraw strict bound for `WayUnderARule`: under `FromNothing giving` and `Needing`,
    where some unit's need is met at step `n + 1`, the total taken at step `n` is strictly less
    than the level at step `n`. -/
theorem taken_below {U R : Type} {need : U → Nat} {kids : R → U → List U}
    {next : List U → R → R} {giving : Nat → Nat} {use : U → Nat}
    (nothing : RegimeMargin.FromNothing giving) {s : (List U × R) × Nat}
    (needs : Needing need kids s.1.1) {n : Nat}
    (goes : Goes need (course need kids next giving use s (n + 1))) :
    LineOnAStock.taken use (course need kids next giving use s n).1.1 <
      (course need kids next giving use s n).2 :=
  (Nat.lt_or_ge (LineOnAStock.taken use (course need kids next giving use s n).1.1)
      (course need kids next giving use s n).2).elim id fun ge =>
    match goes with
    | ⟨u, mu, le⟩ =>
      have hzero : (course need kids next giving use s (n + 1)).2 = 0 :=
        LineOnAStock.step_zero nothing ge
      absurd (Nat.le_trans le (Nat.le_of_eq hzero))
        (Nat.not_le_of_gt (needs (n + 1) u (reachUnit_course (n + 1) mu)))

end WayUnderARule

/-! ## 2. Shared unclamped `Web Unit Unit` + `Flow Unit Unit` embedding and pre-overdraw bridges -/

namespace StockFlowBridge

/-- Single-condition `Web Unit Unit` tracking a scalar stock trajectory `levelFn : Nat → Nat`. -/
def unitWeb (levelFn : Nat → Nat) : Web Unit Unit where
  level t _ := levelFn t
  active _ _ := True
  requires _ _ _ := True
  need _ _ _ := 1
  draws _ _ _ := True

/-- Single-condition `Flow Unit Unit` with exact unclamped extraction `takeFn` and return `giveFn`. -/
def unitFlow (takeFn giveFn : Nat → Nat) : Flow Unit Unit where
  present _ := [()]
  take t _ _ := takeFn t
  give t _ _ := giveFn t

theorem unitFlow_taken (takeFn giveFn : Nat → Nat) (t : Nat) :
    (unitFlow takeFn giveFn).taken t () = takeFn t :=
  Nat.add_zero (takeFn t)

theorem unitFlow_given (takeFn giveFn : Nat → Nat) (t : Nat) :
    (unitFlow takeFn giveFn).given t () = giveFn t :=
  Nat.add_zero (giveFn t)

theorem unitFlow_uptake (takeFn giveFn : Nat → Nat) (t : Nat) :
    (unitFlow takeFn giveFn).uptake [()] t = takeFn t :=
  (Nat.add_zero _).trans (unitFlow_taken takeFn giveFn t)

theorem unitFlow_replenishment (takeFn giveFn : Nat → Nat) (t : Nat) :
    (unitFlow takeFn giveFn).replenishment [()] t = giveFn t :=
  (Nat.add_zero _).trans (unitFlow_given takeFn giveFn t)

theorem unitWeb_stock (levelFn : Nat → Nat) (k : Nat) :
    (unitWeb levelFn).stock [()] k = levelFn k :=
  Nat.add_zero (levelFn k)

/-- Single-step clamped-subtraction balance discrepancy identity:
for any `x' = (x - d) + u`, `x' + d = (x + u) + (d - x)`. -/
theorem clampedStep_balance_discrepancy {x' x d u : Nat}
    (step_eq : x' = (x - d) + u) :
    x' + d = (x + u) + (d - x) := by
  rw [step_eq, Nat.add_comm (x - d + u) d, Becoming.add_sub_turn_add x d u,
    Nat.add_comm (d - x) u, ← Nat.add_assoc]

/-- Pointwise clamped-step conservation holds if and only if draw does not exceed stock. -/
theorem clampedStep_balance_iff_le {x' x d u : Nat}
    (step_eq : x' = (x - d) + u) :
    x' + d = x + u ↔ d ≤ x := by
  rw [clampedStep_balance_discrepancy step_eq]
  constructor
  · intro hEq
    exact Becoming.le_of_sub_eq_zero
      (Becoming.add_right_cancel (x + u)
        (by rw [Nat.zero_add, Nat.add_comm (d - x) (x + u)]; exact hEq))
  · intro hle
    rw [Becoming.sub_eq_zero_of_le hle, Nat.add_zero]

/-- Finite-list clamped-step aggregate discrepancy: over any list of sites `ks`, total
`(x' k + d k)` equals total `(x k + u k)` plus total pointwise overdraws `(d k - x k)`,
even when replenishment `u k` depends on all residual stocks. -/
theorem list_clampedStep_imbalance_eq_sum_overdraw {Site : Type}
    (x' x d u : Site → Nat)
    (step_eq : ∀ k, x' k = (x k - d k) + u k) :
    ∀ ks : List Site,
      total ks (fun k => x' k + d k) =
        total ks (fun k => x k + u k) + total ks (fun k => d k - x k) := fun ks =>
  let net : Kernel.DissipativeOpen.Network Nat Kernel.DissipativeOpen.natEqScale Site (Site → Nat) Unit :=
    { nodes := ks
      step := fun s _ s' => s = x ∧ s' = x'
      storage := fun k s => s k
      draw := fun k _ _ => u k + (d k - x k)
      supply := fun k _ _ => d k
      dissipative := fun k _ s _ s' ⟨hs, hs'⟩ => by
        rw [hs, hs']
        exact (clampedStep_balance_discrepancy (step_eq k)).trans
          (Nat.add_assoc (x k) (u k) (d k - x k)) }
  have pooled := net.pooled_le Kernel.DissipativeOpen.natEqScale_interchange (x := x) (x' := x') (u := ()) ⟨rfl, rfl⟩
  have hL : total ks (fun k => x' k + d k) =
      Kernel.DissipativeOpen.natEqScale.sum ks x' + Kernel.DissipativeOpen.natEqScale.sum ks d :=
    (total_add x' d ks).trans (Naturals.add_congr
      (Kernel.DissipativeOpen.natEqScale.sum_eq_total rfl (fun _ _ => rfl) x' ks).symm
      (Kernel.DissipativeOpen.natEqScale.sum_eq_total rfl (fun _ _ => rfl) d ks).symm)
  have hR : Kernel.DissipativeOpen.natEqScale.sum ks x +
        Kernel.DissipativeOpen.natEqScale.sum ks (fun k => u k + (d k - x k)) =
      total ks (fun k => x k + u k) + total ks (fun k => d k - x k) :=
    (Naturals.add_congr
      (Kernel.DissipativeOpen.natEqScale.sum_eq_total rfl (fun _ _ => rfl) x ks)
      ((Kernel.DissipativeOpen.natEqScale.sum_eq_total rfl (fun _ _ => rfl)
        (fun k => u k + (d k - x k)) ks).trans (total_add u (fun k => d k - x k) ks))).trans
      ((Nat.add_assoc (total ks x) (total ks u) (total ks fun k => d k - x k)).symm.trans
        (congrArg (· + total ks fun k => d k - x k) (total_add x u ks).symm))
  hL.trans (pooled.trans hR)

/-- Exact aggregate conservation on a finite list `ks` holds if and only if every listed site
is covered (`d k ≤ x k`), derived solely from `list_clampedStep_imbalance_eq_sum_overdraw`. -/
theorem list_clampedStep_exact_balance_iff_all_covered {Site : Type}
    (x' x d u : Site → Nat)
    (step_eq : ∀ k, x' k = (x k - d k) + u k) (ks : List Site) :
    total ks (fun k => x' k + d k) = total ks (fun k => x k + u k) ↔
      ∀ k, k ∈ ks → d k ≤ x k := by
  rw [list_clampedStep_imbalance_eq_sum_overdraw x' x d u step_eq ks]
  constructor
  · intro hEq k hk
    have hSum0 : total ks (fun j => d j - x j) = 0 :=
      Becoming.add_right_cancel (total ks (fun j => x j + u j))
        (by
          rw [Nat.zero_add, Nat.add_comm (total ks fun j => d j - x j) (total ks fun j => x j + u j)]
          exact hEq)
    exact Becoming.le_of_sub_eq_zero
      (Nat.le_zero.mp (hSum0 ▸ Becoming.le_total_of_mem (q := fun j => d j - x j) hk))
  · intro hCov
    rw [total_eq_zero (fun k hk => Becoming.sub_eq_zero_of_le (hCov k hk)), Nat.add_zero]

/-- Unclamped single-step conservation theorem shared by both `LineOnAStock` and `WayUnderARule`. -/
theorem unitBalancesOn_of_le {levelFn takeFn giving : Nat → Nat} {t : Nat}
    (step_eq : levelFn (t + 1) = RegimeMargin.step giving (takeFn t) (levelFn t))
    (within : takeFn t ≤ levelFn t) :
    (unitFlow takeFn (fun k => giving (levelFn k - takeFn k))).BalancesOn (unitWeb levelFn) [()] t := by
  intro c _
  cases c
  rw [unitFlow_taken, unitFlow_given]
  exact (clampedStep_balance_iff_le step_eq).mpr within

/-! ### `LineOnAStock` unclamped embedding -/

section LineBridge

variable {U : Type} (need : U → Nat) (kids : U → List U) (giving : Nat → Nat) (use : U → Nat)
  (s : List U × Nat)

/-- Unclamped `Web Unit Unit` reading of a `LineOnAStock.course`. -/
def lineWeb : Web Unit Unit :=
  unitWeb fun t => (LineOnAStock.course need kids giving use s t).2

/-- Unclamped `Flow Unit Unit` reading of a `LineOnAStock.course`. -/
def lineFlow : Flow Unit Unit :=
  unitFlow
    (fun t => LineOnAStock.taken use (LineOnAStock.course need kids giving use s t).1)
    (fun t => giving ((LineOnAStock.course need kids giving use s t).2 -
      LineOnAStock.taken use (LineOnAStock.course need kids giving use s t).1))

variable {need kids giving use s}

theorem line_taken_lt_of_goes {T N : Nat} (nothing : RegimeMargin.FromNothing giving)
    (needs : LineOnAStock.Needing need kids s.1)
    (goes : ∀ t, T ≤ t → t ≤ T + N →
      LineOnAStock.Goes need (LineOnAStock.course need kids giving use s t))
    {t : Nat} (ht_ge : T ≤ t) (ht_lt : t < T + N) :
    LineOnAStock.taken use (LineOnAStock.course need kids giving use s t).1 <
      (LineOnAStock.course need kids giving use s t).2 :=
  LineOnAStock.taken_below nothing needs
    (goes (t + 1) (Nat.le_trans ht_ge (Nat.le_succ t)) ht_lt)

theorem line_balancesOn_of_within {T N : Nat}
    (within : ∀ t, T ≤ t → t < T + N →
      LineOnAStock.taken use (LineOnAStock.course need kids giving use s t).1 ≤
        (LineOnAStock.course need kids giving use s t).2) :
    ∀ t, T ≤ t → t < T + N →
      (lineFlow need kids giving use s).BalancesOn (lineWeb need kids giving use s) [()] t :=
  fun t ht_ge ht_lt => unitBalancesOn_of_le (t := t) rfl (within t ht_ge ht_lt)

theorem line_balancesOn_of_goes {T N : Nat} (nothing : RegimeMargin.FromNothing giving)
    (needs : LineOnAStock.Needing need kids s.1)
    (goes : ∀ t, T ≤ t → t ≤ T + N →
      LineOnAStock.Goes need (LineOnAStock.course need kids giving use s t)) :
    ∀ t, T ≤ t → t < T + N →
      (lineFlow need kids giving use s).BalancesOn (lineWeb need kids giving use s) [()] t :=
  line_balancesOn_of_within fun _ ht_ge ht_lt =>
    Nat.le_of_lt (line_taken_lt_of_goes nothing needs goes ht_ge ht_lt)

end LineBridge

/-! ### `WayUnderARule` unclamped embedding -/

section WayBridge

variable {U R : Type} (need : U → Nat) (kids : R → U → List U) (next : List U → R → R)
  (giving : Nat → Nat) (use : U → Nat) (s : (List U × R) × Nat)

/-- Unclamped `Web Unit Unit` reading of a `WayUnderARule.course`. -/
def wayWeb : Web Unit Unit :=
  unitWeb fun t => (WayUnderARule.course need kids next giving use s t).2

/-- Unclamped `Flow Unit Unit` reading of a `WayUnderARule.course`. -/
def wayFlow : Flow Unit Unit :=
  unitFlow
    (fun t => LineOnAStock.taken use (WayUnderARule.course need kids next giving use s t).1.1)
    (fun t => giving ((WayUnderARule.course need kids next giving use s t).2 -
      LineOnAStock.taken use (WayUnderARule.course need kids next giving use s t).1.1))

variable {need kids next giving use s}

theorem way_taken_lt_of_goes {T N : Nat} (nothing : RegimeMargin.FromNothing giving)
    (needs : WayUnderARule.Needing need kids s.1.1)
    (goes : ∀ t, T ≤ t → t ≤ T + N →
      WayUnderARule.Goes need (WayUnderARule.course need kids next giving use s t))
    {t : Nat} (ht_ge : T ≤ t) (ht_lt : t < T + N) :
    LineOnAStock.taken use (WayUnderARule.course need kids next giving use s t).1.1 <
      (WayUnderARule.course need kids next giving use s t).2 :=
  WayUnderARule.taken_below nothing needs
    (goes (t + 1) (Nat.le_trans ht_ge (Nat.le_succ t)) ht_lt)

theorem way_balancesOn_of_within {T N : Nat}
    (within : ∀ t, T ≤ t → t < T + N →
      LineOnAStock.taken use (WayUnderARule.course need kids next giving use s t).1.1 ≤
        (WayUnderARule.course need kids next giving use s t).2) :
    ∀ t, T ≤ t → t < T + N →
      (wayFlow need kids next giving use s).BalancesOn (wayWeb need kids next giving use s) [()] t :=
  fun t ht_ge ht_lt => unitBalancesOn_of_le (t := t) rfl (within t ht_ge ht_lt)

theorem way_balancesOn_of_goes {T N : Nat} (nothing : RegimeMargin.FromNothing giving)
    (needs : WayUnderARule.Needing need kids s.1.1)
    (goes : ∀ t, T ≤ t → t ≤ T + N →
      WayUnderARule.Goes need (WayUnderARule.course need kids next giving use s t)) :
    ∀ t, T ≤ t → t < T + N →
      (wayFlow need kids next giving use s).BalancesOn (wayWeb need kids next giving use s) [()] t :=
  way_balancesOn_of_within fun _ ht_ge ht_lt =>
    Nat.le_of_lt (way_taken_lt_of_goes nothing needs goes ht_ge ht_lt)

end WayBridge

end StockFlowBridge

end Becoming
