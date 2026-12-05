import Becoming.SampledSelection
import Becoming.Counterfactual

/-!
# DeadlineCore: earliest separation, recoverability, point of no return, and reading in time

Explanatory Compression Wave 4, 28 November 2026.

Extracted below `Becoming.ReadOffInTime` and `Becoming.UnifiedDrawdown` so that the core
deadline vocabulary (`Web.FirstApart`, `Web.TellsApartAt`, `first_of_decided`, `Recoverable`,
`NoReturnAt`, `Web.ReadableInTime`, `Web.ReadsInTime`, and `Web.too_late_of_alike`) compiles
directly on `Becoming.SampledSelection` and `Becoming.Counterfactual` without pulling
`Becoming.BeyondCoupling`, `Becoming.ConditionInTime`, `Becoming.Propagation`,
`Becoming.SelectionPool`, or `Becoming.RegimeMargin`.

Every declaration preserves its exact fully qualified name under `Becoming` or `Becoming.Web`,
exact signature, and empty axiom report.
-/

namespace Becoming

variable {F C : Type}

/-! ## When a selection read off continuation can first read -/

namespace Web

variable (W : Web F C)

/-- **The first step apart**: the step at which some member of the group is first admitted under one
course and not the other. -/
def FirstApart (group : F → Prop) (l l' : Nat → C → Nat) (T : Nat) : Prop :=
  (∃ g, group g ∧ ¬ (W.Admits (l T) T g ↔ W.Admits (l' T) T g)) ∧
    ∀ g, group g → ∀ t, t < T → (W.Admits (l t) t g ↔ W.Admits (l' t) t g)

/-- **A family of selections tells two courses apart at a step**: the one for that step selects
them differently, and the one for every earlier step alike. -/
def TellsApartAt (sel : Nat → (Nat → C → Nat) → Prop) (l l' : Nat → C → Nat) (T : Nat) : Prop :=
  ¬ (sel T l ↔ sel T l') ∧ ∀ s, s < T → (sel s l ↔ sel s l')

variable {W} {group : F → Prop} {l l' : Nat → C → Nat} {T : Nat}
  {select : (Nat → C → Nat) → Prop}

/-- **Alike through a group's couplings by threshold only is alike in its continuations**: every
member admitted alike at every step up to `T`. -/
theorem alikeThroughAll_thresholdOnly_iff :
    W.AlikeThroughAll thresholdOnly group l l' T ↔
      ∀ g, group g → ∀ t, t ≤ T → (W.Admits (l t) t g ↔ W.Admits (l' t) t g) :=
  ⟨fun alike g member t le => (alike g member t le).1,
   fun same g member t le => ⟨same g member t le, fun _ no => False.elim no⟩⟩

/-- **Before the first step apart, nothing read off the continuations up to an earlier step tells
the courses apart.** -/
theorem FirstApart.alike_before (first : W.FirstApart group l l' T) {s : Nat} (before : s < T)
    (reads : W.SelectsThroughAll thresholdOnly group s select) : select l ↔ select l' :=
  reads l l' (alikeThroughAll_thresholdOnly_iff.mpr fun g member t le =>
    first.2 g member t (Nat.lt_of_le_of_lt le before))

/-- **At the first step apart, a selection read off the continuations up to it tells the courses
apart.** -/
theorem FirstApart.separates (first : W.FirstApart group l l' T) :
    ∃ select, W.SelectsThroughAll thresholdOnly group T select ∧ select l ∧ ¬ select l' :=
  separates_all fun alike => match first.1 with
    | ⟨g, member, differ⟩ => differ (alikeThroughAll_thresholdOnly_iff.mp alike g member T
        (Nat.le_refl T))

/-- The first step apart is one step. -/
theorem FirstApart.unique {T' : Nat} (first : W.FirstApart group l l' T)
    (first' : W.FirstApart group l l' T') : T = T' :=
  match Nat.lt_or_ge T T' with
  | .inl lt => match first.1 with
    | ⟨g, member, differ⟩ => absurd (first'.2 g member T lt) differ
  | .inr ge => match Nat.lt_or_eq_of_le ge with
    | .inl lt => match first'.1 with
      | ⟨g, member, differ⟩ => absurd (first.2 g member T' lt) differ
    | .inr same => same.symm

/-- **No family read off the continuations tells the courses apart before the first step apart.** -/
theorem TellsApartAt.not_before {sel : Nat → (Nat → C → Nat) → Prop} {T₀ : Nat}
    (reads : ∀ s, W.SelectsThroughAll thresholdOnly group s (sel s))
    (first : W.FirstApart group l l' T₀) (tells : TellsApartAt sel l l' T) : T₀ ≤ T :=
  match Nat.lt_or_ge T T₀ with
  | .inl lt => absurd (first.alike_before lt (reads T)) tells.1
  | .inr ge => ge

end Web

/-- **A first failing step, where each step is decided.** Where at every step `P` or `Q` holds,
by any step either `P` holds throughout, or some step by then has `Q` with `P` at every step before
it. -/
abbrev first_of_decided := @Kernel.FiniteCounting.first_of_decided

namespace Web

variable {W : Web F C} {group : F → Prop} {l l' : Nat → C → Nat}

/-- **The first step apart exists where admission alike is decided at each step.** Where at every
step every member is admitted alike or some member is not, and some member is admitted differently
at `n`, a first step apart comes at or before `n`. -/
theorem firstApart_of_apart
    (decided : ∀ t, (∀ g, group g → (W.Admits (l t) t g ↔ W.Admits (l' t) t g)) ∨
      ∃ g, group g ∧ ¬ (W.Admits (l t) t g ↔ W.Admits (l' t) t g))
    {n : Nat} {g : F} (member : group g) (differ : ¬ (W.Admits (l n) n g ↔ W.Admits (l' n) n g)) :
    ∃ T, T ≤ n ∧ W.FirstApart group l l' T :=
  match first_of_decided decided n with
  | .inl all => absurd (all n (Nat.le_refl n) g member) differ
  | .inr ⟨m, le, apart, before⟩ => ⟨m, le, apart, fun g member t lt => before t lt g member⟩

end Web

/-! ## The point of no return, on courses -/

section NoReturn

variable {C : Type}

/-- **Recoverable at a step**: some course among the feasible ones, agreeing with `l` at every step
up to `N`, keeps what `keeps` asks of a course. -/
abbrev Recoverable (feasible keeps : (Nat → C → Nat) → Prop) (l : Nat → C → Nat) (N : Nat) : Prop :=
  Kernel.FiniteCounting.Recoverable feasible keeps l N

/-- **The point of no return of a course**: the first step at which it is not recoverable. -/
abbrev NoReturnAt (feasible keeps : (Nat → C → Nat) → Prop) (l : Nat → C → Nat) (N : Nat) : Prop :=
  Kernel.FiniteCounting.NoReturnAt feasible keeps l N

variable {feasible keeps : (Nat → C → Nat) → Prop} {l : Nat → C → Nat} {N : Nat}

/-- Recoverable at a step is recoverable at every earlier step. -/
theorem Recoverable.earlier (rec : Recoverable feasible keeps l N) {n : Nat} (le : n ≤ N) :
    Recoverable feasible keeps l n :=
  Kernel.FiniteCounting.Recoverable.earlier rec le

/-- **Before the point, and only before it, the course is recoverable.** -/
theorem NoReturnAt.recoverable_iff (point : NoReturnAt feasible keeps l N) {n : Nat} :
    Recoverable feasible keeps l n ↔ n < N :=
  Kernel.FiniteCounting.NoReturnAt.recoverable_iff point

/-- The point of no return is one step. -/
theorem NoReturnAt.unique {N' : Nat} (point : NoReturnAt feasible keeps l N)
    (point' : NoReturnAt feasible keeps l N') : N = N' :=
  Kernel.FiniteCounting.NoReturnAt.unique point point'

/-- **At the step before the point the courses part**: a feasible course agreeing with `l` up to
that step keeps, and every feasible course agreeing with `l` up to the point does not. -/
theorem NoReturnAt.parts (point : NoReturnAt feasible keeps l (N + 1)) :
    (∃ l', feasible l' ∧ AgreeUpTo l' l N ∧ keeps l') ∧
      ∀ l', feasible l' → AgreeUpTo l' l (N + 1) → ¬ keeps l' :=
  Kernel.FiniteCounting.NoReturnAt.parts point

/-- **A point of no return exists where recoverability is decided at each step and fails at
some.** -/
theorem noReturnAt_of_past (decided : ∀ n, Recoverable feasible keeps l n ∨
      ¬ Recoverable feasible keeps l n) {n : Nat} (past : ¬ Recoverable feasible keeps l n) :
    ∃ N, N ≤ n ∧ NoReturnAt feasible keeps l N :=
  Kernel.FiniteCounting.noReturnAt_of_past decided past

end NoReturn

/-! ## Abstract competing-clocks deadline cut (`CutAt`) and reserve-margin biconditional -/

section CompetingClocksCut

/-- A time-indexed predicate is antitone when holding later implies holding earlier. -/
def AntitoneNat (Rec : Nat → Prop) : Prop :=
  ∀ ⦃m n : Nat⦄, m ≤ n → Rec n → Rec m

/-- A time-indexed quantity is monotone when it never decreases with time. -/
def MonotoneNat (f : Nat → Nat) : Prop :=
  ∀ ⦃m n : Nat⦄, m ≤ n → f m ≤ f n

/-- **Abstract deadline cut (`CutAt`):** the first step `N` at which an antitone recoverability
predicate `Rec` fails. Generalizes `NoReturnAt` across webs, causal cones, paced reserves,
and competing-clocks rollback horizons. -/
def CutAt (Rec : Nat → Prop) (N : Nat) : Prop :=
  ¬ Rec N ∧ ∀ n, n < N → Rec n

/-- `NoReturnAt` is literally `CutAt` applied to `Recoverable feasible keeps l`. -/
theorem noReturnAt_iff_cutAt {C : Type} {feasible keeps : (Nat → C → Nat) → Prop}
    {l : Nat → C → Nat} {N : Nat} :
    NoReturnAt feasible keeps l N ↔ CutAt (Recoverable feasible keeps l) N :=
  Iff.rfl

/-- **Before the cut, and only before it, `Rec` holds** (under `AntitoneNat Rec`). -/
theorem CutAt.iff_lt {Rec : Nat → Prop} (hAnti : AntitoneNat Rec) {N : Nat}
    (cut : CutAt Rec N) {n : Nat} : Rec n ↔ n < N :=
  ⟨fun rec => match Nat.lt_or_ge n N with
     | .inl lt => lt
     | .inr ge => absurd (hAnti ge rec) cut.1,
   cut.2 n⟩

/-- The deadline cut is unique. -/
theorem CutAt.unique {Rec : Nat → Prop} {N N' : Nat}
    (cut : CutAt Rec N) (cut' : CutAt Rec N') : N = N' :=
  match Nat.lt_or_ge N N' with
  | .inl lt => absurd (cut'.2 N lt) cut.1
  | .inr ge => match Nat.lt_or_eq_of_le ge with
    | .inl lt => absurd (cut.2 N' lt) cut'.1
    | .inr same => same.symm

/-- A deadline cut exists whenever `Rec` is decided at each step and fails at some step `n`. -/
theorem cutAt_of_past {Rec : Nat → Prop} (decided : ∀ n, Rec n ∨ ¬ Rec n)
    {n : Nat} (past : ¬ Rec n) : ∃ N, N ≤ n ∧ CutAt Rec N :=
  match first_of_decided decided n with
  | .inl all => absurd (all n (Nat.le_refl n)) past
  | .inr ⟨m, le, fails, before⟩ => ⟨m, le, fails, before⟩

/-- **Competing-clocks turnaround window (`CutAt.turn_in_time_iff`):** with turnaround delay `δ`,
a turn initiated at `t` completes in time (`Rec (t + δ)`) iff `t + δ < N`. -/
theorem CutAt.turn_in_time_iff {Rec : Nat → Prop} (hAnti : AntitoneNat Rec) {N : Nat}
    (cut : CutAt Rec N) (t δ : Nat) : Rec (t + δ) ↔ t + δ < N :=
  cut.iff_lt hAnti

/-- **Late turn impossibility (`CutAt.late_turn_fails`):** whenever `N ≤ t + δ`, turning at `t`
with turnaround delay `δ` arrives too late (`¬ Rec (t + δ)`). -/
theorem CutAt.late_turn_fails {Rec : Nat → Prop} (hAnti : AntitoneNat Rec) {N : Nat}
    (cut : CutAt Rec N) {t δ : Nat} (hLate : N ≤ t + δ) : ¬ Rec (t + δ) :=
  fun rec => Nat.not_lt_of_ge hLate ((cut.iff_lt hAnti).mp rec)

/-- **Reserve-margin viability biconditional (`reserve_margin_viable_iff`):**
For a positive floor `0 < floor ≤ reserve`, subtracting a cumulative drain `d` preserves `floor`
(`floor ≤ reserve - d`) iff `d ≤ reserve - floor`. -/
theorem reserve_margin_viable_iff {floor reserve d : Nat}
    (hPosFloor : 0 < floor) (hInit : floor ≤ reserve) :
    floor ≤ reserve - d ↔ d ≤ reserve - floor := by
  constructor
  · intro hPost
    have hSub : d ≤ reserve :=
      match Nat.lt_or_ge reserve d with
      | .inl hLt =>
        have hZero : reserve - d = 0 := sub_eq_zero_of_le (Nat.le_of_lt hLt)
        False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le hPosFloor (hZero ▸ hPost)))
      | .inr hGe => hGe
    have h1 : d + floor ≤ reserve := Naturals.add_le_of_le_sub hSub hPost
    exact Naturals.le_sub_of_add_le (Nat.add_comm d floor ▸ h1)
  · intro hMargin
    have h1 : floor + d ≤ reserve := Naturals.add_le_of_le_sub hInit hMargin
    exact Naturals.le_sub_of_add_le (Nat.add_comm floor d ▸ h1)

/-- **Late-margin breach (`late_margin_breach`):**
When `0 < floor ≤ reserve` and total drain exceeds headroom (`reserve - floor < d`),
the post-drain reserve drops strictly below `floor`. -/
theorem late_margin_breach {floor reserve d : Nat}
    (hPosFloor : 0 < floor) (hInit : floor ≤ reserve) (hTooLate : reserve - floor < d) :
    reserve - d < floor :=
  match Nat.lt_or_ge (reserve - d) floor with
  | .inl hLt => hLt
  | .inr hGe =>
    False.elim (Nat.not_lt_of_ge ((reserve_margin_viable_iff hPosFloor hInit).mp hGe) hTooLate)

/-- For any monotone cumulative drain `drain : Nat → Nat`, staying within headroom
`drain t ≤ headroom` is antitone in time. -/
theorem monotone_drain_antitone {drain : Nat → Nat} (hMono : MonotoneNat drain) (headroom : Nat) :
    AntitoneNat (fun t => drain t ≤ headroom) :=
  fun _ _ hLe hHold => Nat.le_trans (hMono hLe) hHold

/-- Under positive floor `0 < floor ≤ reserve`, reserve survival `floor ≤ reserve - drain t`
for a monotone cumulative drain is antitone in time. -/
theorem monotone_reserve_antitone {floor reserve : Nat} {drain : Nat → Nat}
    (hPosFloor : 0 < floor) (hInit : floor ≤ reserve) (hMono : MonotoneNat drain) :
    AntitoneNat (fun t => floor ≤ reserve - drain t) :=
  fun _ _ hLe hHold =>
    (reserve_margin_viable_iff hPosFloor hInit).mpr
      (Nat.le_trans (hMono hLe) ((reserve_margin_viable_iff hPosFloor hInit).mp hHold))

end CompetingClocksCut

/-! ## Read in time -/

namespace Web

/-- **Readable in time**: the first step at which a selection read off the group's continuations
can tell the losing course `l` from `l'` is a step at which `l` is still recoverable. -/
def ReadableInTime (W : Web F C) (group : F → Prop) (feasible keeps : (Nat → C → Nat) → Prop)
    (l l' : Nat → C → Nat) : Prop :=
  ∃ T, W.FirstApart group l l' T ∧ Recoverable feasible keeps l T

/-- **A family of selections reads in time**: it tells the losing course `l` from `l'` apart at a
step at which `l` is still recoverable. -/
def ReadsInTime (sel : Nat → (Nat → C → Nat) → Prop) (feasible keeps : (Nat → C → Nat) → Prop)
    (l l' : Nat → C → Nat) : Prop :=
  ∃ T, TellsApartAt sel l l' T ∧ Recoverable feasible keeps l T

variable {W W' : Web F C} {group : F → Prop} {feasible keeps : (Nat → C → Nat) → Prop}
  {l l' : Nat → C → Nat} {T N D : Nat} {sel : Nat → (Nat → C → Nat) → Prop}

/-- **Readable in time exactly where the first step apart comes before the point of no return.** -/
theorem readableInTime_iff (first : W.FirstApart group l l' T)
    (point : NoReturnAt feasible keeps l N) : W.ReadableInTime group feasible keeps l l' ↔ T < N :=
  ⟨fun ⟨_, first', rec⟩ => point.recoverable_iff.mp
     (Eq.subst (motive := fun r => Recoverable feasible keeps l r) (first'.unique first) rec),
   fun lt => ⟨T, first, point.recoverable_iff.mpr lt⟩⟩

/-- **A family read off the continuations that reads in time makes the courses readable in time**:
it reads no earlier than the first step apart. -/
theorem ReadsInTime.readable (reads : ∀ s, W.SelectsThroughAll thresholdOnly group s (sel s))
    (first : W.FirstApart group l l' T) (inTime : ReadsInTime sel feasible keeps l l') :
    W.ReadableInTime group feasible keeps l l' :=
  match inTime with
  | ⟨_, tells, rec⟩ => ⟨T, first, rec.earlier (tells.not_before reads first)⟩

/-- **Too late where nothing is read until the point.** Where every member is admitted alike at
every step up to `D` and the losing course is past return at `D`, the courses are not readable in
time, and no family of selections read off the group's continuations reads them in time. -/
theorem too_late_of_alike
    (alike : ∀ g, group g → ∀ t, t ≤ D → (W.Admits (l t) t g ↔ W.Admits (l' t) t g))
    (past : ¬ Recoverable feasible keeps l D) :
    ¬ W.ReadableInTime group feasible keeps l l' ∧
      ∀ sel, (∀ s, W.SelectsThroughAll thresholdOnly group s (sel s)) →
        ¬ ReadsInTime sel feasible keeps l l' :=
  ⟨fun ⟨T, first, rec⟩ => match Nat.lt_or_ge D T with
     | .inl lt => past (rec.earlier (Nat.le_of_lt lt))
     | .inr ge => match first.1 with
       | ⟨g, member, differ⟩ => differ (alike g member T ge),
   fun _ reads ⟨T, tells, rec⟩ => match Nat.lt_or_ge D T with
     | .inl lt => past (rec.earlier (Nat.le_of_lt lt))
     | .inr ge => tells.1 (reads T l l' (alikeThroughAll_thresholdOnly_iff.mpr
         fun g member t le => alike g member t (Nat.le_trans le ge)))⟩

end Web

end Becoming
