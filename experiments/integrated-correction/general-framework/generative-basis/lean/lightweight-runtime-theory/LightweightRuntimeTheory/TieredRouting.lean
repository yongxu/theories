/-!
# LightweightRuntimeTheory.TieredRouting

Standalone `Init`-only, `0`-axiom Lean 4 formalization of two-tier (`Live Duality`)
fast/slow routing cost-latency frontiers and boundary-completeness viability boundaries:

1. **Exact Cost Separation & Threshold (`fast_slow_strictly_cheaper_than_always_slow`,
   `precheck_strictly_cheaper_iff`):**
   Switching only `K` boundary-crossing calls out of `T` onto a heavy slow-path judge
   (`cFast < cSlow`, `K < T`) strictly reduces cumulative latency below always-slow judging;
   when every call also pays a fast pre-check `cFast`, total cost is strictly lower than always-slow
   iff `T * cFast < (T - K) * cSlow`.
2. **Boundary-Complete Inductive Viability (`boundary_complete_fast_slow_preserves_viability`):**
   If non-boundary fast-path steps incur zero net reserve drain (`crossesBoundary = false → draw = 0`),
   every boundary-crossing step escalates (`BoundaryCompleteStep`), and the slow-path gate enforces
   `floor + draw ≤ reserve`, then `floor ≤ runGuardedTrace floor reserve trace` holds for all finite
   traces.
3. **Missed-Boundary Converse Wall (`missed_boundary_breaks_fast_path_wall`):**
   Conversely, if `0 < floor` and even a single draining boundary crossing slips past the fast path
   (`slowChecked = false`), total cost stays minimal (`cFast = 0`) yet reserve drops strictly below `floor`.
-/

namespace LightweightRuntimeTheory

/-! ## 0. Strictly `0`-Axiom `Nat` Arithmetic Helpers -/

theorem nat_add_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  induction a with
  | zero =>
    rw [Nat.zero_add, Nat.zero_mul, Nat.zero_add]
  | succ k ih =>
    rw [Nat.succ_add, Nat.succ_mul, ih, Nat.succ_mul, Nat.add_assoc, Nat.add_comm (b * c) c, Nat.add_assoc]

theorem nat_mul_lt_mul_of_pos_left {a b c : Nat} (hab : a < b) (hc : 0 < c) :
    c * a < c * b := by
  induction c with
  | zero => cases Nat.not_lt_zero _ hc
  | succ k ih =>
    cases k with
    | zero =>
      rw [Nat.one_mul, Nat.one_mul]
      exact hab
    | succ m =>
      have hSub : (m + 1) * a < (m + 1) * b := ih (Nat.succ_pos m)
      rw [Nat.succ_mul (m + 1) a, Nat.succ_mul (m + 1) b]
      exact Nat.add_lt_add hSub hab

theorem nat_sub_add_cancel {a b : Nat} (h : a ≤ b) : (b - a) + a = b := by
  induction a generalizing b with
  | zero => rw [Nat.sub_zero, Nat.add_zero]
  | succ k ih =>
    cases b with
    | zero => cases Nat.not_lt_zero _ h
    | succ m =>
      rw [Nat.succ_sub_succ, Nat.add_succ]
      exact congrArg Nat.succ (ih (Nat.le_of_succ_le_succ h))

theorem nat_sub_pos_of_lt {a b : Nat} (h : a < b) : 0 < b - a := by
  induction a generalizing b with
  | zero =>
    rw [Nat.sub_zero]
    exact h
  | succ k ih =>
    cases b with
    | zero => cases Nat.not_lt_zero _ h
    | succ m =>
      rw [Nat.succ_sub_succ]
      exact ih (Nat.lt_of_succ_lt_succ h)

theorem nat_le_sub_of_add_le {a b c : Nat} (h : a + b ≤ c) : a ≤ c - b := by
  induction b generalizing a c with
  | zero =>
    rw [Nat.sub_zero]
    rw [Nat.add_zero] at h
    exact h
  | succ k ih =>
    cases c with
    | zero =>
      rw [Nat.add_succ] at h
      cases Nat.not_lt_zero _ h
    | succ m =>
      rw [Nat.succ_sub_succ]
      rw [Nat.add_succ] at h
      exact ih (Nat.le_of_succ_le_succ h)

theorem nat_add_le_of_le_sub {a b c : Nat} (hbc : b ≤ c) (h : a ≤ c - b) : a + b ≤ c := by
  induction b generalizing a c with
  | zero =>
    rw [Nat.sub_zero] at h
    rw [Nat.add_zero]
    exact h
  | succ k ih =>
    cases c with
    | zero => cases Nat.not_lt_zero _ hbc
    | succ m =>
      rw [Nat.succ_sub_succ] at h
      rw [Nat.add_succ]
      exact Nat.succ_le_succ (ih (Nat.le_of_succ_le_succ hbc) h)

theorem nat_sub_eq_zero_of_le {a b : Nat} (h : a ≤ b) : a - b = 0 := by
  induction b generalizing a with
  | zero =>
    cases a with
    | zero => rfl
    | succ k => cases Nat.not_lt_zero _ h
  | succ k ih =>
    cases a with
    | zero => exact Nat.zero_sub _
    | succ m =>
      rw [Nat.succ_sub_succ]
      exact ih (Nat.le_of_succ_le_succ h)

theorem nat_sub_lt_left_of_lt_add {k n m : Nat} (hkn : k ≤ n) (h : n < k + m) : n - k < m := by
  induction k generalizing n m with
  | zero =>
    rw [Nat.sub_zero]
    rw [Nat.zero_add] at h
    exact h
  | succ j ih =>
    cases n with
    | zero => cases Nat.not_lt_zero _ hkn
    | succ p =>
      rw [Nat.succ_sub_succ]
      rw [Nat.succ_add] at h
      exact ih (Nat.le_of_succ_le_succ hkn) (Nat.lt_of_succ_lt_succ h)

/-! ## 1. Exact Latency-Cost Algebra for Two-Tier Fast/Slow Routing -/

/-- Total cost of routing `T - K` calls on the fast path (`cFast`) and `K` calls on the slow path (`cSlow`). -/
def tieredCost (cFast cSlow T K : Nat) : Nat :=
  (T - K) * cFast + K * cSlow

/-- Total cost when every call (`T`) incurs fast pre-check overhead `cFast`, plus `K` slow-path escalations. -/
def precheckCost (cFast cSlow T K : Nat) : Nat :=
  T * cFast + K * cSlow

theorem always_slow_split (cSlow T K : Nat) (hKT : K ≤ T) :
    T * cSlow = (T - K) * cSlow + K * cSlow := by
  have hSum : (T - K) + K = T := nat_sub_add_cancel hKT
  calc
    T * cSlow = ((T - K) + K) * cSlow := by rw [hSum]
    _ = (T - K) * cSlow + K * cSlow := nat_add_mul (T - K) K cSlow

/-- **Exact Tiered-Routing Speedup (`fast_slow_strictly_cheaper_than_always_slow`):**
Whenever `cFast < cSlow` and at least one call stays on the fast path (`K < T`),
`tieredCost cFast cSlow T K < T * cSlow`. -/
theorem fast_slow_strictly_cheaper_than_always_slow
    (cFast cSlow T K : Nat)
    (hCheaper : cFast < cSlow)
    (hSomeFast : K < T) :
    tieredCost cFast cSlow T K < T * cSlow := by
  have hLe : K ≤ T := Nat.le_of_lt hSomeFast
  have hPos : 0 < T - K := nat_sub_pos_of_lt hSomeFast
  have hLeft : (T - K) * cFast < (T - K) * cSlow :=
    nat_mul_lt_mul_of_pos_left hCheaper hPos
  have hStep : (T - K) * cFast + K * cSlow < (T - K) * cSlow + K * cSlow :=
    Nat.add_lt_add_right hLeft (K * cSlow)
  rw [← always_slow_split cSlow T K hLe] at hStep
  exact hStep

/-- **Exact Precheck Speedup Biconditional (`precheck_strictly_cheaper_iff`):**
When every call pays `cFast` upfront and `K ≤ T` calls escalate to `cSlow`,
total cost beats always-slow `T * cSlow` if and only if `T * cFast < (T - K) * cSlow`. -/
theorem precheck_strictly_cheaper_iff
    (cFast cSlow T K : Nat)
    (hKT : K ≤ T) :
    precheckCost cFast cSlow T K < T * cSlow ↔ T * cFast < (T - K) * cSlow := by
  unfold precheckCost
  have hSplit := always_slow_split cSlow T K hKT
  constructor
  · intro h
    rw [hSplit] at h
    exact Nat.lt_of_add_lt_add_right h
  · intro h
    rw [hSplit]
    exact Nat.add_lt_add_right h (K * cSlow)

/-! ## 2. Boundary-Complete Viability vs. Missed-Boundary Collapse Wall -/

set_option genInjectivity false in
/-- Single step of a guarded runtime trace with net reserve drain `draw`, boundary flag
`crossesBoundary`, and slow-path gating decision `slowChecked`. -/
structure TieredStep where
  draw : Nat
  crossesBoundary : Bool
  slowChecked : Bool

/-- Boundary completeness: every boundary-crossing step escalates to `slowChecked = true`. -/
def BoundaryCompleteStep (s : TieredStep) : Prop :=
  s.crossesBoundary = true → s.slowChecked = true

def guardedSlowStep (floor reserve draw : Nat) : Nat :=
  match Nat.ble (floor + draw) reserve with
  | true => reserve - draw
  | false => reserve

/-- Guarded reserve transition using `Nat.ble` (avoiding `Prop` `ite` and `propext`). -/
def guardedNextReserve (floor reserve : Nat) (s : TieredStep) : Nat :=
  match s.slowChecked with
  | true => guardedSlowStep floor reserve s.draw
  | false => reserve - s.draw

/-- Inductive trace execution of `guardedNextReserve` over a list of steps. -/
def runGuardedTrace (floor reserve : Nat) : List TieredStep → Nat
  | [] => reserve
  | s :: rest => runGuardedTrace floor (guardedNextReserve floor reserve s) rest

theorem single_step_preserves_floor
    (floor reserve : Nat) (s : TieredStep)
    (hRes : floor ≤ reserve)
    (hFastZero : s.crossesBoundary = false → s.draw = 0)
    (hComp : BoundaryCompleteStep s) :
    floor ≤ guardedNextReserve floor reserve s := by
  unfold guardedNextReserve
  cases hSlow : s.slowChecked
  · have hCrossFalse : s.crossesBoundary = false := by
      cases hCross : s.crossesBoundary
      · rfl
      · have hT := hComp hCross
        rw [hSlow] at hT
        cases hT
    have hDrawZero : s.draw = 0 := hFastZero hCrossFalse
    rw [hDrawZero, Nat.sub_zero]
    exact hRes
  · unfold guardedSlowStep
    cases hRoom : Nat.ble (floor + s.draw) reserve
    · exact hRes
    · have hLe : floor + s.draw ≤ reserve := Nat.le_of_ble_eq_true hRoom
      exact nat_le_sub_of_add_le hLe

/-- **Boundary-Complete Inductive Viability (`boundary_complete_fast_slow_preserves_viability`):**
If `floor ≤ reserve` initially, non-boundary fast-path calls carry zero net drain, and every
boundary-crossing step escalates to the slow-path gate, then `floor ≤ runGuardedTrace floor reserve trace`
holds across every finite trace. -/
theorem boundary_complete_fast_slow_preserves_viability
    (floor reserve : Nat)
    (trace : List TieredStep)
    (hInit : floor ≤ reserve)
    (hFastZero : ∀ s, s ∈ trace → s.crossesBoundary = false → s.draw = 0)
    (hComplete : ∀ s, s ∈ trace → BoundaryCompleteStep s) :
    floor ≤ runGuardedTrace floor reserve trace := by
  induction trace generalizing reserve with
  | nil => exact hInit
  | cons s rest ih =>
    have hStep := single_step_preserves_floor floor reserve s hInit
      (hFastZero s List.mem_cons_self) (hComplete s List.mem_cons_self)
    exact ih (guardedNextReserve floor reserve s) hStep
      (fun x hx => hFastZero x (List.mem_cons_of_mem s hx))
      (fun x hx => hComplete x (List.mem_cons_of_mem s hx))

theorem nat_sub_lt_of_lt_add_pos_floor {floor reserve draw : Nat}
    (hPos : 0 < floor) (hDrain : reserve < floor + draw) :
    reserve - draw < floor := by
  cases Nat.lt_or_ge reserve draw with
  | inl hLt =>
    have hZero : reserve - draw = 0 := nat_sub_eq_zero_of_le (Nat.le_of_lt hLt)
    rw [hZero]
    exact hPos
  | inr hGe =>
    have hDrain' : reserve < draw + floor := by
      rw [Nat.add_comm]
      exact hDrain
    exact nat_sub_lt_left_of_lt_add hGe hDrain'

/-- **Missed-Boundary Converse Wall (`missed_boundary_breaks_fast_path_wall`):**
If `0 < floor` and even one boundary-crossing step with `reserve < floor + draw` slips past
the fast path (`slowChecked = false`), guarded reserve drops strictly below `floor`. -/
theorem missed_boundary_breaks_fast_path_wall
    (floor reserve : Nat) (s : TieredStep)
    (hPosFloor : 0 < floor)
    (hSlip : s.slowChecked = false)
    (hDrain : reserve < floor + s.draw) :
    guardedNextReserve floor reserve s < floor := by
  unfold guardedNextReserve
  rw [hSlip]
  exact nat_sub_lt_of_lt_add_pos_floor hPosFloor hDrain

/-- Concrete witness: `floor = 2, reserve = 5, draw = 4` slipping past fast path collapses to `1 < 2`,
while boundary-complete slow gating blocks the drain and stays at `5 ≥ 2`. -/
theorem missed_boundary_concrete_witness :
    let slipped : TieredStep := ⟨4, true, false⟩
    let caught : TieredStep := ⟨4, true, true⟩
    guardedNextReserve 2 5 slipped < 2 ∧
    2 ≤ runGuardedTrace 2 5 [caught] ∧
    tieredCost 1 50 100 5 < 100 * 50 :=
  ⟨by decide, by decide, by decide⟩

end LightweightRuntimeTheory
