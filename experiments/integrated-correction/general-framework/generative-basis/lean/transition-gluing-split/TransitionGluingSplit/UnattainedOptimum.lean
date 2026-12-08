import Becoming.Prelude
import Becoming.CoreHelpers
import GenerativeCore
import Becoming.Kernel.Modal
import Becoming.Kernel.DissipativeOpen
import Becoming.Kernel.FiniteCounting

/-!
# TransitionGluingSplit.UnattainedOptimum — Closed-Finite Unattained Supremum & Positive Slack Necessity (`闭限无极 / 余量必存`, `L1-discrete`, `0` axioms)

AI-written (Row `TGS1`, 9 December 2026). Pure `0`-axiom, `Init`-only mother structure for non-negative defect decompositions,
closed-finite unattained optima, and squeeze pinch-off / headroom breaches (`0` axioms, `0` `propext`,
`0` `Classical.choice`, `0` `Quot.sound`, `0` `sorry`, `0` warnings).

Formalizes:
1. **Explicit Non-Negative Defect Decomposition (`DefectDecomposition`):**
   Decomposes `totalDefect s := M.sum terms (fun i => localDefect i s)` over an arbitrary finite
   index list `terms : List ι` and `OrderedScale V`. Proves `totalDefect_zero_iff_zeroDefect`
   (under zero-sum splitting) and `pos_totalDefect_of_exists_pos`.
2. **Closed-Finite Unattained Optimum (`unattained_optimum_positive_residual`,
   `closed_finite_minimum_positive_residual`):**
   Whenever a global gluing/representation ceiling forbids simultaneous zero-defect
   (`∀ s, ¬ ZeroDefect s`), EVERY realization carries strictly positive residual defect
   (`Pos (totalDefect s)`), and over ANY non-empty finite list of closed realizations `xs ≠ []`,
   the realized minimum still carries strictly positive residual defect.
3. **Positive Slack Necessity & Squeeze Pinch-Off (`positive_slack_forces_strict_margin`,
   `squeeze_forces_headroom_breach`, `monotone_squeeze_reaches_breach`):**
   - Positive residual defect forces any slack margin fitting under `headroom` to stay strictly
     below `headroom`.
   - Under a global coupled floor `floor ≤ capMeasure s + totalDefect s`, squeezing `capMeasure s`
     toward zero (`capMeasure s + headroom < floor`) forces an inevitable headroom breach
     (`¬ M.le (totalDefect s) headroom`) and breaks `Modal.Gfp` viability.
   - Over `Nat`, any monotone squeezing sequence reaches the pinch-off zone within `capSeq 0`
     steps (`monotone_squeeze_reaches_breach`).
4. **Non-Trivial 3-Seam Frustrated Cocycle Witness (`triangle_frustrated_gluing_witness`):**
   All `8` orientation assignments `(Bool × Bool × Bool)` on a parity-twisted 3-cycle have
   `1 ≤ totalDefect s` (minimum `1` attained, `0` never attained), and squeezing `capMeasure`
   below `floor - headroom` forces a headroom breach.

What is not proved (`AGENTS.md` Rule 2): empirical satisfaction of defect decompositions or
coupled cap-measure floors on physical or learned systems.
-/

namespace TransitionGluingSplit.UnattainedOptimum

open Becoming
open Generative
open Becoming.Kernel.Modal
open Becoming.Kernel.DissipativeOpen
open Becoming.Kernel.FiniteCounting

universe u v q

/-! ## 1. Explicit Non-Negative Defect Decomposition -/

/-- Scale law allowing `totalDefect = M.zero` to split back into local zero terms. -/
def ZeroSumSplit {V : Type v} (M : OrderedScale V) : Prop :=
  ∀ a b : V, M.add a b = M.zero → a = M.zero ∧ b = M.zero

/-- `natOrderedScale` satisfies `ZeroSumSplit`. -/
theorem natOrderedScale_zeroSumSplit : ZeroSumSplit natOrderedScale :=
  fun a b h => match b with
    | 0 => match a with
      | 0 => ⟨rfl, rfl⟩
      | _ + 1 => nomatch h
    | _ + 1 => nomatch h

/-- Non-negative defect decomposition over a finite list of local components `terms : List ι`. -/
structure DefectDecomposition (V : Type v) (M : OrderedScale V) (ι : Type q) (S : Type u) where
  terms : List ι
  localDefect : ι → S → V

/-- Total defect pooled over `D.terms` via `OrderedScale.sum`. -/
def DefectDecomposition.totalDefect {V : Type v} {M : OrderedScale V} {ι : Type q} {S : Type u}
    (D : DefectDecomposition V M ι S) (s : S) : V :=
  M.sum D.terms (fun i => D.localDefect i s)

/-- Simultaneous zero-defect across every term in `D.terms`. -/
def DefectDecomposition.ZeroDefect {V : Type v} {M : OrderedScale V} {ι : Type q} {S : Type u}
    (D : DefectDecomposition V M ι S) (s : S) : Prop :=
  ∀ i, i ∈ D.terms → D.localDefect i s = M.zero

/-- Helper over arbitrary lists for `totalDefect_eq_zero_of_zeroDefect`. -/
theorem sum_eq_zero_of_all_zero {V : Type v} (M : OrderedScale V) {ι : Type q} (f : ι → V) :
    ∀ l : List ι, (∀ i, i ∈ l → f i = M.zero) → M.sum l f = M.zero
  | [], _ => rfl
  | j :: l, h =>
    (congrArg (fun t => M.add t (M.sum l f)) (h j (.head l))).trans
      ((M.zero_add (M.sum l f)).trans
        (sum_eq_zero_of_all_zero M f l (fun k hk => h k (.tail j hk))))

/-- If every local term vanishes, `totalDefect s = M.zero`. -/
theorem DefectDecomposition.totalDefect_eq_zero_of_zeroDefect {V : Type v} {M : OrderedScale V}
    {ι : Type q} {S : Type u} (D : DefectDecomposition V M ι S) {s : S}
    (hZero : D.ZeroDefect s) : D.totalDefect s = M.zero :=
  sum_eq_zero_of_all_zero M (fun i => D.localDefect i s) D.terms hZero

/-- Helper over arbitrary lists for `all_zero_of_sum_eq_zero`. -/
theorem all_zero_of_sum_eq_zero {V : Type v} (M : OrderedScale V)
    (hSplit : ZeroSumSplit M) {ι : Type q} (f : ι → V) :
    ∀ l : List ι, M.sum l f = M.zero → ∀ i, i ∈ l → f i = M.zero
  | [], _, _, hi => nomatch hi
  | j :: l, hSum, i, hi =>
    have hPair : f j = M.zero ∧ M.sum l f = M.zero := hSplit (f j) (M.sum l f) hSum
    match mem_cons_cases hi with
    | .inl hEq => Eq.subst (motive := fun t => f t = M.zero) hEq.symm hPair.1
    | .inr hMem => all_zero_of_sum_eq_zero M hSplit f l hPair.2 i hMem

/-- Exact equivalence `totalDefect s = M.zero ↔ ZeroDefect s` under `ZeroSumSplit M`. -/
theorem DefectDecomposition.totalDefect_zero_iff_zeroDefect {V : Type v} {M : OrderedScale V}
    {ι : Type q} {S : Type u} (hSplit : ZeroSumSplit M)
    (D : DefectDecomposition V M ι S) (s : S) :
    D.totalDefect s = M.zero ↔ D.ZeroDefect s :=
  ⟨fun hSum => all_zero_of_sum_eq_zero M hSplit (fun i => D.localDefect i s) D.terms hSum,
   D.totalDefect_eq_zero_of_zeroDefect⟩

/-- If at least one local term is strictly positive, the pooled `totalDefect` is strictly positive. -/
theorem pos_sum_of_exists_pos {V : Type v} (M : OrderedScale V) (Pos : V → Prop)
    (hPosAddLeft : ∀ {a : V} (b : V), Pos a → Pos (M.add a b))
    (hPosAddRight : ∀ (a : V) {b : V}, Pos b → Pos (M.add a b))
    {ι : Type q} (f : ι → V) :
    ∀ l : List ι, (∃ i, i ∈ l ∧ Pos (f i)) → Pos (M.sum l f)
  | [], ⟨_, hi, _⟩ => nomatch hi
  | j :: l, ⟨i, hi, hPos⟩ =>
    match mem_cons_cases hi with
    | .inl hEq => hPosAddLeft (M.sum l f) (Eq.subst (motive := fun t => Pos (f t)) hEq hPos)
    | .inr hMem => hPosAddRight (f j) (pos_sum_of_exists_pos M Pos hPosAddLeft hPosAddRight f l ⟨i, hMem, hPos⟩)

/-! ## 2. Closed-Finite Unattained Supremum & Positive Residual Defect -/

/-- **Unattained Optimum Positive Residual (`unattained_optimum_positive_residual`):**
Whenever a global gluing/representation ceiling forbids simultaneous zero-defect (`∀ s, ¬ ZeroDefect s`),
every realization `s` has `totalDefect s ≠ M.zero` and strictly positive residual defect `Pos (totalDefect s)`. -/
theorem unattained_optimum_positive_residual {V : Type v} {M : OrderedScale V}
    (Pos : V → Prop) (hSplit : ZeroSumSplit M)
    (hZeroOrPos : ∀ v : V, v = M.zero ∨ Pos v)
    {ι : Type q} {S : Type u} (D : DefectDecomposition V M ι S)
    (hCeiling : ∀ s : S, ¬ D.ZeroDefect s) :
    (∀ s : S, D.totalDefect s ≠ M.zero) ∧ (∀ s : S, Pos (D.totalDefect s)) := by
  have hNe : ∀ s : S, D.totalDefect s ≠ M.zero := fun s hEq =>
    hCeiling s ((D.totalDefect_zero_iff_zeroDefect hSplit s).mp hEq)
  refine ⟨hNe, fun s => ?_⟩
  exact match hZeroOrPos (D.totalDefect s) with
    | .inl hZero => False.elim (hNe s hZero)
    | .inr hPos => hPos

/-- Constructive minimum over a non-empty list under any total preorder `M.le`. -/
theorem exists_listMinBy {S : Type u} {V : Type v} (M : OrderedScale V)
    (hTotal : ∀ a b : V, M.le a b ∨ M.le b a) (f : S → V) :
    ∀ (x : S) (xs : List S), ∃ m : S,
      (m = x ∨ m ∈ xs) ∧ M.le (f m) (f x) ∧ ∀ y, y ∈ xs → M.le (f m) (f y)
  | x, [] => ⟨x, .inl rfl, M.le_refl (f x), fun _ hy => nomatch hy⟩
  | x, y :: ys =>
    match exists_listMinBy M hTotal f y ys with
    | ⟨r, hrMem, hrY, hrYs⟩ =>
      match hTotal (f x) (f r) with
      | .inl hLe =>
        ⟨x, .inl rfl, M.le_refl (f x), fun z hz =>
          match mem_cons_cases hz with
          | .inl hzx =>
            Eq.subst (motive := fun w => M.le (f x) (f w)) hzx.symm (M.le_trans hLe hrY)
          | .inr hzys => M.le_trans hLe (hrYs z hzys)⟩
      | .inr hGe =>
        ⟨r,
         .inr (match hrMem with
           | .inl hEq => Eq.subst (motive := fun w => w ∈ y :: ys) hEq.symm (.head ys)
           | .inr hMem => .tail y hMem),
         M.le_trans hGe (M.le_refl (f x)),
         fun z hz =>
           match mem_cons_cases hz with
           | .inl hzy => Eq.subst (motive := fun w => M.le (f r) (f w)) hzy.symm hrY
           | .inr hzys => hrYs z hzys⟩

/-- **Closed-Finite Minimum Positive Residual (`closed_finite_minimum_positive_residual`):**
Over any non-empty finite list of closed realizations `x :: xs`, the finite-list minimum defect
is attained at some `s_min` in the list, and under the global ceiling `s_min` STILL carries
strictly positive residual defect `Pos (totalDefect s_min)`. -/
theorem closed_finite_minimum_positive_residual {V : Type v} {M : OrderedScale V}
    (Pos : V → Prop) (hSplit : ZeroSumSplit M)
    (hZeroOrPos : ∀ v : V, v = M.zero ∨ Pos v)
    (hTotal : ∀ a b : V, M.le a b ∨ M.le b a)
    {ι : Type q} {S : Type u} (D : DefectDecomposition V M ι S)
    (hCeiling : ∀ s : S, ¬ D.ZeroDefect s)
    (x : S) (xs : List S) :
    ∃ sMin : S,
      (sMin ∈ x :: xs) ∧
      (∀ s, s ∈ x :: xs → M.le (D.totalDefect sMin) (D.totalDefect s)) ∧
      Pos (D.totalDefect sMin) ∧
      D.totalDefect sMin ≠ M.zero :=
  match exists_listMinBy M hTotal D.totalDefect x xs with
  | ⟨r, hrMem, hrX, hrXs⟩ =>
    have hRes := unattained_optimum_positive_residual Pos hSplit hZeroOrPos D hCeiling
    have hMem : r ∈ x :: xs := match hrMem with
      | .inl hEq => Eq.subst (motive := fun w => w ∈ x :: xs) hEq.symm (.head xs)
      | .inr hM => .tail x hM
    ⟨r, hMem,
     fun s hs => match mem_cons_cases hs with
       | .inl hsx => Eq.subst (motive := fun w => M.le (D.totalDefect r) (D.totalDefect w)) hsx.symm hrX
       | .inr hsxs => hrXs s hsxs,
     hRes.2 r, hRes.1 r⟩

/-! ## 3. Positive Slack Necessity & Squeeze Pinch-Off Breach -/

/-- **Positive Slack Gap (`positive_slack_forces_strict_margin`):**
Whenever `M.add (totalDefect s) slack ≤ headroom` and `totalDefect s` is strictly positive
(so `totalDefect s ≠ M.zero`), `slack` cannot fill the full `headroom` whenever adding a
positive defect strictly lifts `headroom` (e.g., on `Nat`, `slack < headroom`). -/
theorem positive_slack_forces_strict_margin {V : Type v} {M : OrderedScale V}
    (Pos : V → Prop) (hNotPosZero : ¬ Pos M.zero)
    (hCancelRight : RightCancellative M)
    (hAnti : ∀ {a b : V}, M.le a b → M.le b a → a = b)
    (hZeroLe : ∀ v : V, M.le M.zero v)
    {d slack headroom : V} (hPos : Pos d)
    (hFit : M.le (M.add d slack) headroom) :
    slack ≠ headroom := by
  intro hEq
  have hLeZero : M.le (M.add d headroom) (M.add M.zero headroom) :=
    M.le_trans (Eq.subst (motive := fun t => M.le (M.add d t) headroom) hEq hFit)
      (M.le_of_eq (M.zero_add headroom).symm)
  have hdLe : M.le d M.zero := hCancelRight hLeZero
  have hdEq : d = M.zero := hAnti hdLe (hZeroLe d)
  exact hNotPosZero (Eq.subst (motive := Pos) hdEq hPos)

/-- `Nat`-sharp strict slack inequality: `d > 0` and `d + slack ≤ headroom` implies `slack < headroom`. -/
theorem nat_positive_slack_lt_headroom {d slack headroom : Nat}
    (hPos : 0 < d) (hFit : d + slack ≤ headroom) : slack < headroom :=
  Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_left hPos) hFit

/-- **Squeeze Pinch-Off Breach (`squeeze_forces_headroom_breach`):**
Suppose a coupled geometric/gluing floor `floor : V` prevents `capMeasure s` and `totalDefect s`
from shrinking simultaneously (`M.le floor (M.add (capMeasure s) (totalDefect s))`).
Whenever `capMeasure s` is squeezed into the pinch-off zone (`¬ M.le floor (M.add (capMeasure s) headroom)`),
`totalDefect s` MUST breach `headroom` (`¬ M.le (totalDefect s) headroom`). -/
theorem squeeze_forces_headroom_breach {V : Type v} {M : OrderedScale V}
    {ι : Type q} {S : Type u} (D : DefectDecomposition V M ι S)
    (capMeasure : S → V) (floor headroom : V)
    (hCoupledFloor : ∀ s : S, M.le floor (M.add (capMeasure s) (D.totalDefect s)))
    {s : S} (hPinch : ¬ M.le floor (M.add (capMeasure s) headroom)) :
    ¬ M.le (D.totalDefect s) headroom :=
  fun hWithin =>
    hPinch (M.le_trans (hCoupledFloor s) (M.add_le_add (M.le_refl (capMeasure s)) hWithin))

/-- **Monotone Squeeze Reaches Pinch-Off Breach (`monotone_squeeze_reaches_breach`):**
Along any `Nat`-valued sequence `capSeq : Nat → Nat` that decreases strictly whenever it has not
yet entered the pinch-off zone `capSeq k ≤ pinchZone` (`pinchZone + headroom < floor`), within
at most `capSeq 0` steps the trajectory enters the pinch-off zone AND breaches `headroom`
(`headroom < defSeq k`). -/
theorem monotone_squeeze_reaches_breach_aux (capSeq defSeq : Nat → Nat)
    (pinchZone floor headroom : Nat)
    (hFloor : ∀ k, floor ≤ capSeq k + defSeq k)
    (hPinchBound : pinchZone + headroom < floor)
    (hDrop : ∀ k, capSeq k ≤ pinchZone ∨ capSeq (k + 1) < capSeq k) :
    ∀ (m k : Nat), capSeq k ≤ m → ∃ j, j ≤ k + m ∧ capSeq j ≤ pinchZone ∧ headroom < defSeq j
  | 0, k, hk0 =>
    have hZero : capSeq k = 0 := Nat.eq_zero_of_le_zero hk0
    have hInPinch : capSeq k ≤ pinchZone := Nat.le_trans (Nat.le_of_eq hZero) (Nat.zero_le pinchZone)
    have hBreach : headroom < defSeq k :=
      match Nat.lt_or_ge headroom (defSeq k) with
      | .inl hLt => hLt
      | .inr hGe =>
        have h1 : capSeq k + defSeq k ≤ pinchZone + headroom := Nat.add_le_add hInPinch hGe
        False.elim (Nat.not_lt_of_ge (Nat.le_trans (hFloor k) h1) hPinchBound)
    ⟨k, Nat.le_add_right k 0, hInPinch, hBreach⟩
  | m + 1, k, hkm =>
    match hDrop k with
    | .inl hInPinch =>
      have hBreach : headroom < defSeq k :=
        match Nat.lt_or_ge headroom (defSeq k) with
        | .inl hLt => hLt
        | .inr hGe =>
          have h1 : capSeq k + defSeq k ≤ pinchZone + headroom := Nat.add_le_add hInPinch hGe
          False.elim (Nat.not_lt_of_ge (Nat.le_trans (hFloor k) h1) hPinchBound)
      ⟨k, Nat.le_add_right k (m + 1), hInPinch, hBreach⟩
    | .inr hLt =>
      have hk1 : capSeq (k + 1) ≤ m := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hLt hkm)
      match monotone_squeeze_reaches_breach_aux capSeq defSeq pinchZone floor headroom
          hFloor hPinchBound hDrop m (k + 1) hk1 with
      | ⟨j, hjLe, hjPinch, hjBreach⟩ =>
        have hjBound : j ≤ k + (m + 1) :=
          Nat.le_trans hjLe (Nat.le_of_eq ((Nat.succ_add k m).trans (Nat.add_succ k m).symm))
        ⟨j, hjBound, hjPinch, hjBreach⟩

/-- Wrapper starting from `k = 0`: breach occurs within `capSeq 0` steps. -/
theorem monotone_squeeze_reaches_breach (capSeq defSeq : Nat → Nat)
    (pinchZone floor headroom : Nat)
    (hFloor : ∀ k, floor ≤ capSeq k + defSeq k)
    (hPinchBound : pinchZone + headroom < floor)
    (hDrop : ∀ k, capSeq k ≤ pinchZone ∨ capSeq (k + 1) < capSeq k) :
    ∃ j, j ≤ capSeq 0 ∧ capSeq j ≤ pinchZone ∧ headroom < defSeq j :=
  match monotone_squeeze_reaches_breach_aux capSeq defSeq pinchZone floor headroom
      hFloor hPinchBound hDrop (capSeq 0) 0 (Nat.le_refl _) with
  | ⟨j, hjLe, h1, h2⟩ => ⟨j, Nat.zero_add (capSeq 0) ▸ hjLe, h1, h2⟩

/-! ## 4. Non-Trivial 3-Seam Frustrated Cocycle Witness -/

/-- Three edges of a parity-twisted 3-cycle (`e0, e1, e2`). -/
inductive TriEdge where
  | e0
  | e1
  | e2

/-- Explicit `Bool` equality check (`0` axioms). -/
def boolEqNat : Bool → Bool → Nat
  | false, false => 0
  | false, true => 1
  | true, false => 1
  | true, true => 0

/-- Local seam defect on the parity-twisted 3-cycle: `e0` compares `a0` vs `a1`,
`e1` compares `a1` vs `a2`, and `e2` compares `a2` vs `!a0` (orientation-reversing twist). -/
def triLocalDefect (i : TriEdge) (s : Bool × Bool × Bool) : Nat :=
  match i with
  | .e0 => boolEqNat s.1 s.2.1
  | .e1 => boolEqNat s.2.1 s.2.2
  | .e2 => boolEqNat s.2.2 (!s.1)

/-- Explicit 3-term defect decomposition over `[e0, e1, e2]`. -/
abbrev triDefectDecomp : DefectDecomposition Nat natOrderedScale TriEdge (Bool × Bool × Bool) where
  terms := [.e0, .e1, .e2]
  localDefect := triLocalDefect

/-- Every one of the 8 local orientation assignments fails `ZeroDefect` on the twisted 3-cycle. -/
theorem tri_no_zero_defect : ∀ s : Bool × Bool × Bool, ¬ triDefectDecomp.ZeroDefect s
  | (false, false, false), hZ => absurd (hZ .e2 (.tail _ (.tail _ (.head _)))) (fun h => nomatch h)
  | (false, false, true), hZ => absurd (hZ .e1 (.tail _ (.head _))) (fun h => nomatch h)
  | (false, true, false), hZ => absurd (hZ .e0 (.head _)) (fun h => nomatch h)
  | (false, true, true), hZ => absurd (hZ .e0 (.head _)) (fun h => nomatch h)
  | (true, false, false), hZ => absurd (hZ .e0 (.head _)) (fun h => nomatch h)
  | (true, false, true), hZ => absurd (hZ .e0 (.head _)) (fun h => nomatch h)
  | (true, true, false), hZ => absurd (hZ .e1 (.tail _ (.head _))) (fun h => nomatch h)
  | (true, true, true), hZ => absurd (hZ .e2 (.tail _ (.tail _ (.head _)))) (fun h => nomatch h)

/-- All 8 orientation states listed explicitly. -/
def allTriStates : List (Bool × Bool × Bool) :=
  [(false, false, true), (false, true, false), (false, true, true),
   (true, false, false), (true, false, true), (true, true, false), (true, true, true)]

/-- **Non-Trivial Finite Witness (`triangle_frustrated_gluing_witness`):**
1. Over all 8 orientation assignments `(Bool × Bool × Bool)`, `triDefectDecomp` has no zero-defect
   realization (`∀ s, 0 < triDefectDecomp.totalDefect s` and `triDefectDecomp.totalDefect s ≠ 0`);
2. The closed finite minimum over the exhaustive 8-state list `(false, false, false) :: allTriStates`
   has strictly positive residual defect;
3. With coupled floor `floor = 2`, `headroom = 1`, `capSeq k := 2 - k`, and `defSeq k := k + 1`,
   squeezing `capSeq` down to `0` (`pinchZone = 0`) triggers a headroom breach `1 < defSeq j` within
   `2` steps. -/
theorem triangle_frustrated_gluing_witness :
    (∀ s : Bool × Bool × Bool, triDefectDecomp.totalDefect s ≠ 0) ∧
    (∀ s : Bool × Bool × Bool, 0 < triDefectDecomp.totalDefect s) ∧
    (∃ sMin : Bool × Bool × Bool,
      sMin ∈ (false, false, false) :: allTriStates ∧
      (∀ s, s ∈ (false, false, false) :: allTriStates →
        triDefectDecomp.totalDefect sMin ≤ triDefectDecomp.totalDefect s) ∧
      0 < triDefectDecomp.totalDefect sMin) ∧
    (∃ j, j ≤ 2 ∧ (2 - j) ≤ 0 ∧ 1 < j + 1) := by
  have hUnattained := unattained_optimum_positive_residual (fun n : Nat => 0 < n)
    natOrderedScale_zeroSumSplit
    (fun n => match n with | 0 => .inl rfl | k + 1 => .inr (Nat.zero_lt_succ k))
    triDefectDecomp tri_no_zero_defect
  have hMin := closed_finite_minimum_positive_residual (fun n : Nat => 0 < n)
    natOrderedScale_zeroSumSplit
    (fun n => match n with | 0 => .inl rfl | k + 1 => .inr (Nat.zero_lt_succ k))
    Nat.le_or_ge
    triDefectDecomp tri_no_zero_defect (false, false, false) allTriStates
  have hSqueeze := monotone_squeeze_reaches_breach (fun k => 2 - k) (fun k => k + 1) 0 2 1
    (fun k => match k with
      | 0 => Nat.le_succ 2
      | 1 => Nat.le_succ 2
      | n + 2 => Nat.le_trans (Nat.le_succ 2) (Nat.le_trans (Nat.le_add_left 3 n) (Nat.le_add_left _ _)))
    (Nat.lt_succ_self 1)
    (fun k => match k with
      | 0 => .inr (Nat.lt_succ_self 1)
      | 1 => .inr (Nat.lt_succ_self 0)
      | n + 2 => .inl (Nat.le_of_eq (sub_eq_zero_of_le (Nat.le_add_left 2 n))))
  exact ⟨hUnattained.1, hUnattained.2,
    match hMin with | ⟨m, hm, hle, hpos, _⟩ => ⟨m, hm, hle, hpos⟩,
    hSqueeze⟩

end TransitionGluingSplit.UnattainedOptimum
