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
theorem first_of_decided {P Q : Nat → Prop} (decided : ∀ t, P t ∨ Q t) :
    ∀ n, (∀ t, t ≤ n → P t) ∨ ∃ m, m ≤ n ∧ Q m ∧ ∀ t, t < m → P t
  | 0 => match decided 0 with
    | .inl holds => .inl fun t le => match t, le with
      | 0, _ => holds
      | _ + 1, le => absurd le (Nat.not_succ_le_zero _)
    | .inr fails => .inr ⟨0, Nat.le_refl 0, fails, fun _ lt => absurd lt (Nat.not_lt_zero _)⟩
  | n + 1 => match first_of_decided decided n with
    | .inr ⟨m, le, fails, before⟩ => .inr ⟨m, Nat.le_succ_of_le le, fails, before⟩
    | .inl all => match decided (n + 1) with
      | .inl holds => .inl fun t le => match Nat.lt_or_eq_of_le le with
        | .inl lt => all t (Nat.le_of_lt_succ lt)
        | .inr same => Eq.subst (motive := P) same.symm holds
      | .inr fails => .inr ⟨n + 1, Nat.le_refl _, fails,
          fun t lt => all t (Nat.le_of_lt_succ lt)⟩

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
def Recoverable (feasible keeps : (Nat → C → Nat) → Prop) (l : Nat → C → Nat) (N : Nat) : Prop :=
  ∃ l', feasible l' ∧ AgreeUpTo l' l N ∧ keeps l'

/-- **The point of no return of a course**: the first step at which it is not recoverable. -/
def NoReturnAt (feasible keeps : (Nat → C → Nat) → Prop) (l : Nat → C → Nat) (N : Nat) : Prop :=
  ¬ Recoverable feasible keeps l N ∧ ∀ n, n < N → Recoverable feasible keeps l n

variable {feasible keeps : (Nat → C → Nat) → Prop} {l : Nat → C → Nat} {N : Nat}

/-- Recoverable at a step is recoverable at every earlier step. -/
theorem Recoverable.earlier (rec : Recoverable feasible keeps l N) {n : Nat} (le : n ≤ N) :
    Recoverable feasible keeps l n :=
  match rec with
  | ⟨l', fe, agree, keep⟩ => ⟨l', fe, fun s le' => agree s (Nat.le_trans le' le), keep⟩

/-- **Before the point, and only before it, the course is recoverable.** -/
theorem NoReturnAt.recoverable_iff (point : NoReturnAt feasible keeps l N) {n : Nat} :
    Recoverable feasible keeps l n ↔ n < N :=
  ⟨fun rec => match Nat.lt_or_ge n N with
     | .inl lt => lt
     | .inr ge => absurd (rec.earlier ge) point.1,
   point.2 n⟩

/-- The point of no return is one step. -/
theorem NoReturnAt.unique {N' : Nat} (point : NoReturnAt feasible keeps l N)
    (point' : NoReturnAt feasible keeps l N') : N = N' :=
  match Nat.lt_or_ge N N' with
  | .inl lt => absurd (point'.2 N lt) point.1
  | .inr ge => match Nat.lt_or_eq_of_le ge with
    | .inl lt => absurd (point.2 N' lt) point'.1
    | .inr same => same.symm

/-- **At the step before the point the courses part**: a feasible course agreeing with `l` up to
that step keeps, and every feasible course agreeing with `l` up to the point does not. -/
theorem NoReturnAt.parts (point : NoReturnAt feasible keeps l (N + 1)) :
    (∃ l', feasible l' ∧ AgreeUpTo l' l N ∧ keeps l') ∧
      ∀ l', feasible l' → AgreeUpTo l' l (N + 1) → ¬ keeps l' :=
  ⟨point.2 N (Nat.lt_succ_self N), fun l' fe agree keep => point.1 ⟨l', fe, agree, keep⟩⟩

/-- **A point of no return exists where recoverability is decided at each step and fails at
some.** -/
theorem noReturnAt_of_past (decided : ∀ n, Recoverable feasible keeps l n ∨
      ¬ Recoverable feasible keeps l n) {n : Nat} (past : ¬ Recoverable feasible keeps l n) :
    ∃ N, N ≤ n ∧ NoReturnAt feasible keeps l N :=
  match first_of_decided decided n with
  | .inl all => absurd (all n (Nat.le_refl n)) past
  | .inr ⟨m, le, fails, before⟩ => ⟨m, le, fails, before⟩

end NoReturn

/-! ## Carrier-general trace point of no return (`TraceRecoverable`, `TraceNoReturnAt`) -/

section TraceNoReturn

universe u_tr

variable {S : Type u_tr}

/-- **Trace-level recoverability at step `N`**: some feasible trajectory `x' : Nat → S` agreeing
with `x` on every step `t ≤ N` keeps `keeps`. Generalizes `Recoverable` from `Nat → C → Nat`
to any trajectory carrier `S : Type u_tr`. -/
def TraceRecoverable (feasible keeps : (Nat → S) → Prop) (x : Nat → S) (N : Nat) : Prop :=
  ∃ x', feasible x' ∧ (∀ t, t ≤ N → x' t = x t) ∧ keeps x'

/-- **Trace-level point of no return**: the first step `N` at which `x` is no longer recoverable
under `feasible` and `keeps`. Generalizes `NoReturnAt` to any trajectory carrier `S : Type u_tr`. -/
def TraceNoReturnAt (feasible keeps : (Nat → S) → Prop) (x : Nat → S) (N : Nat) : Prop :=
  ¬ TraceRecoverable feasible keeps x N ∧ ∀ n, n < N → TraceRecoverable feasible keeps x n

variable {feasible keeps : (Nat → S) → Prop} {x : Nat → S} {N : Nat}

/-- Trace-level recoverability is downward closed in the step horizon. -/
theorem TraceRecoverable.earlier (rec : TraceRecoverable feasible keeps x N) {n : Nat}
    (le : n ≤ N) : TraceRecoverable feasible keeps x n :=
  match rec with
  | ⟨x', fe, agree, keep⟩ => ⟨x', fe, fun t le' => agree t (Nat.le_trans le' le), keep⟩

/-- **Before the point, and only before it, the trace is recoverable.** -/
theorem TraceNoReturnAt.recoverable_iff (point : TraceNoReturnAt feasible keeps x N) {n : Nat} :
    TraceRecoverable feasible keeps x n ↔ n < N :=
  ⟨fun rec => match Nat.lt_or_ge n N with
     | .inl lt => lt
     | .inr ge => absurd (rec.earlier ge) point.1,
   point.2 n⟩

/-- A trace point of no return exists wherever recoverability is decided at each step and fails
at some step. -/
theorem traceNoReturnAt_of_past
    (decided : ∀ n, TraceRecoverable feasible keeps x n ∨ ¬ TraceRecoverable feasible keeps x n)
    {n : Nat} (past : ¬ TraceRecoverable feasible keeps x n) :
    ∃ N, N ≤ n ∧ TraceNoReturnAt feasible keeps x N :=
  match first_of_decided decided n with
  | .inl all => absurd (all n (Nat.le_refl n)) past
  | .inr ⟨m, le, fails, before⟩ => ⟨m, le, fails, before⟩

/-- **At or after the trace point of no return, no feasible trace `x` can satisfy `keeps`.** -/
theorem TraceNoReturnAt.past_fails (point : TraceNoReturnAt feasible keeps x N)
    (hFeas : feasible x) {D : Nat} (hPast : N ≤ D) : ¬ keeps x :=
  fun hKeeps => Nat.not_lt_of_ge hPast
    (point.recoverable_iff.mp ⟨x, hFeas, fun _ _ => rfl, hKeeps⟩)

/-- **Past return with identical observations up to `D`, no selector reading only the
observations up to `D` separates `x` from `x'`.** -/
theorem TraceNoReturnAt.too_late_of_alike {Obs : Type u_tr}
    (point : TraceNoReturnAt feasible keeps x N) {D : Nat} (hPast : N ≤ D)
    {obs : S → Obs} {x' : Nat → S} (hAlike : ∀ t, t ≤ D → obs (x t) = obs (x' t)) :
    ¬ TraceRecoverable feasible keeps x D ∧
      ∀ (sel : (Nat → Obs) → Prop),
        (∀ y y' : Nat → S, (∀ t, t ≤ D → obs (y t) = obs (y' t)) →
          (sel (fun t => obs (y t)) ↔ sel (fun t => obs (y' t)))) →
        (sel (fun t => obs (x t)) ↔ sel (fun t => obs (x' t))) :=
  ⟨fun rec => Nat.not_lt_of_ge hPast (point.recoverable_iff.mp rec),
   fun _ hSel => hSel x x' hAlike⟩

end TraceNoReturn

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
