import Becoming.Prelude
import Becoming.CoreHelpers

/-!
# Core Kernel I — Finite Counting, Pigeonhole, Deadlines, and Finite Cycles (`Becoming.Kernel.FiniteCounting`)

Core Kernel I, 28 November 2026. Pure `0`-axiom, `Init`-only finite combinatorial
nucleus depending solely on `Becoming.Prelude` and `Becoming.CoreHelpers` (`0` axioms, `0` `propext`,
`0` `Classical.choice`, `0` `Quot.sound`, `0` `sorry`, `0` warnings).

Houses three domain-neutral combinatorial pillars cleanly separated from concrete schedule tables:
1. **Atom `B7` (Finite Pigeonhole & Stock Exhaustion):**
   - `stock_unheld`: pairwise non-alike `Nat`-indexed readings cannot all match elements of any
     finite list `stock : List B` (zero decidability, zero choice, constructive even/odd halving).
   - `indexed_stock_unheld`: `L : Nat`-indexed specialization backing `Diagonal.stock_unheld`.
   - `no_injective_into_shorter_list`, `card_lower_bound_of_pairwise_sep` (backing
     `ScaleIrreducibility.Core.exactSummary_card_lower_bound`), and `nat_pigeonhole_bounded`
     (3-line `revisits_within` pigeonhole for `J : Nat → Nat` bounded below `M`).
2. **Deadlines & Point of No Return (promoted from `DeadlineCore`):**
   - `AgreeUpTo`, `first_of_decided`, `AntitoneNat`, `MonotoneNat`, `CutAt`, `CutAt.iff_lt`,
     `CutAt.unique`, `cutAt_of_past`, `CutAt.turn_in_time_iff`, `CutAt.late_turn_fails`,
     `reserve_margin_viable_iff`, `late_margin_breach`, `monotone_drain_antitone`,
     `monotone_reserve_antitone`, `Recoverable`, `NoReturnAt`, `Recoverable.earlier`,
     `NoReturnAt.recoverable_iff`, `NoReturnAt.unique`, `NoReturnAt.parts`, `noReturnAt_of_past`.
3. **Finite Cycles (promoted `Init`-only from `FiniteCycles`):**
   - `Reach`, `StepIn`, `PathIn`, `HasPredecessors`, `hasPredecessors_iff_reached_from_cycle`,
     `exists_cycle_iff_nonempty`, `cycle_has_distinct_predecessor`, `singleton_hasPredecessors_iff`
     (proved directly via `revisits_within` without `GrammarLaws`).
-/

namespace Becoming.Kernel.FiniteCounting

open Becoming

universe u v

/-! ## 1. Atom `B7`: Finite Stock Exhaustion & Pigeonhole -/

/-- No even number equals an odd number (`0` axioms). -/
theorem two_ne_odd : ∀ a b : Nat, a + a ≠ b + b + 1
  | 0, _, h => nomatch h
  | a + 1, 0, h => nomatch Nat.succ.inj ((congrArg Nat.succ (Nat.succ_add a a)).symm.trans h)
  | a + 1, b + 1, h => two_ne_odd a b (Nat.succ.inj (Nat.succ.inj
      ((congrArg Nat.succ (Nat.succ_add a a)).symm.trans
        (h.trans (congrArg (· + 1) (congrArg Nat.succ (Nat.succ_add b b)))))))

/-- **Finite Stock Exhaustion (`stock_unheld`, Atom `B7`):**
Pairwise non-alike `Nat`-indexed readings `d : Nat → B` cannot all match elements of a finite list
`stock : List B`, with zero decidability and zero axioms (constructive even/odd halving). -/
theorem stock_unheld {B : Type u} {same : B → B → Prop}
    (hSymm : ∀ b b', same b b' → same b' b)
    (hTrans : ∀ b b' b'', same b b' → same b' b'' → same b b'') :
    ∀ (stock : List B) (d : Nat → B),
      (∀ m n, m < n → ¬ same (d m) (d n)) →
      ¬ ∀ n, ∃ b, b ∈ stock ∧ same b (d n)
  | [], _, _, hCov => match hCov 0 with | ⟨_, hb, _⟩ => nomatch hb
  | a :: rest, d, hDiff, hCov =>
    have notBoth : ¬ ((∃ k, same a (d (k + k))) ∧ (∃ m, same a (d (m + m + 1)))) :=
      fun ⟨⟨k, hk⟩, ⟨m, hm⟩⟩ =>
        have hAlike : same (d (k + k)) (d (m + m + 1)) :=
          hTrans _ _ _ (hSymm _ _ hk) hm
        match Nat.lt_or_gt_of_ne (two_ne_odd k m) with
        | .inl hlt => hDiff _ _ hlt hAlike
        | .inr hgt => hDiff _ _ hgt (hSymm _ _ hAlike)
    have evens : ¬ (∃ k, same a (d (k + k))) → False := fun hNone =>
      stock_unheld hSymm hTrans rest (fun n => d (n + n))
        (fun _ _ hlt => hDiff _ _ (Nat.add_lt_add hlt hlt))
        (fun n => match hCov (n + n) with
          | ⟨b, hb, hSame⟩ => match mem_cons_cases hb with
            | .inl hEq => False.elim (hNone ⟨n, hEq ▸ hSame⟩)
            | .inr hMem => ⟨b, hMem, hSame⟩)
    have odds : ¬ (∃ m, same a (d (m + m + 1))) → False := fun hNone =>
      stock_unheld hSymm hTrans rest (fun n => d (n + n + 1))
        (fun _ _ hlt => hDiff _ _ (Nat.succ_lt_succ (Nat.add_lt_add hlt hlt)))
        (fun n => match hCov (n + n + 1) with
          | ⟨b, hb, hSame⟩ => match mem_cons_cases hb with
            | .inl hEq => False.elim (hNone ⟨n, hEq ▸ hSame⟩)
            | .inr hMem => ⟨b, hMem, hSame⟩)
    evens (fun e => odds (fun o => notBoth ⟨e, o⟩))

/-- `L`-indexed finite-stock exhaustion for function-valued readings `A → B` (corollary of
`stock_unheld` over `(Undecided.upto L).map r`, zero decidability needed). -/
theorem indexed_stock_unheld {A : Type u} {B : Type v} {same : B → B → Prop}
    (hSymm : ∀ b b', same b b' → same b' b)
    (hTrans : ∀ b b' b'', same b b' → same b' b'' → same b b'')
    (L : Nat) (r : Nat → A → B) (d : Nat → A → B)
    (hDiff : ∀ m n, m < n → ¬ ∀ x, same (d m x) (d n x)) :
    ¬ ∀ n, ∃ i, i < L ∧ ∀ x, same (r i x) (d n x) :=
  fun hCov =>
    stock_unheld (B := A → B) (same := fun g h => ∀ x, same (g x) (h x))
      (fun _ _ h x => hSymm _ _ (h x))
      (fun _ _ _ h1 h2 x => hTrans _ _ _ (h1 x) (h2 x))
      ((Undecided.upto L).map r) d hDiff
      (fun n => match hCov n with
        | ⟨i, hi, hr⟩ => ⟨r i, ListTests.mem_map_of (Undecided.mem_upto hi), hr⟩)

/-- No map injective on a duplicate-free list `xs` can map `xs` into a strictly shorter list `ys`. -/
theorem no_injective_into_shorter_list {α : Type u} {β : Type v}
    {xs : List α} {ys : List β} (hDist : Distinct xs) (f : α → β)
    (hCover : ∀ x, x ∈ xs → f x ∈ ys)
    (hInj : ∀ x y, x ∈ xs → y ∈ xs → f x = f y → x = y)
    (hShort : ys.length < xs.length) : False :=
  Nat.not_le_of_gt hShort
    (length_le_of_matched (S := fun x b => f x = b) hDist
      (fun x hx => ⟨f x, hCover x hx, rfl⟩)
      (fun x y _ hx hy hfx hfy => hInj x y hx hy (hfx.trans hfy.symm)))

/-- Any list pairwise separated under a reflexive relation `R` is duplicate-free (`Distinct`). -/
theorem distinct_of_distinctUnder {α : Type u} {R : α → α → Prop}
    (hRefl : ∀ x, R x x) : ∀ {xs : List α}, DistinctUnder R xs → Distinct xs
  | [], _ => trivial
  | x :: _, ⟨hApart, hRest⟩ =>
    ⟨fun hMem => hApart x hMem (hRefl x), distinct_of_distinctUnder hRefl hRest⟩

/-- Within a `DistinctUnder R` list (for symmetric `R`), any two `R`-related entries must be equal. -/
theorem eq_of_rel_of_distinctUnder {α : Type u} {R : α → α → Prop}
    (hSymm : ∀ {x y}, R x y → R y x) :
    ∀ {xs : List α}, DistinctUnder R xs → ∀ a b, a ∈ xs → b ∈ xs → R a b → a = b
  | [], _, _, _, ha, _, _ => nomatch ha
  | _ :: _, ⟨hApart, hRest⟩, a, b, ha, hb, hRel =>
    match mem_cons_cases ha, mem_cons_cases hb with
    | .inl haHd, .inl hbHd => haHd.trans hbHd.symm
    | .inl haHd, .inr hbTl => absurd (haHd ▸ hRel) (hApart b hbTl)
    | .inr haTl, .inl hbHd => absurd (hSymm (hbHd ▸ hRel)) (hApart a haTl)
    | .inr haTl, .inr hbTl => eq_of_rel_of_distinctUnder hSymm hRest a b haTl hbTl hRel

/-- **Pairwise-Separation Cardinality Lower Bound (`card_lower_bound_of_pairwise_sep`):**
If `xs` is pairwise separated under a reflexive symmetric relation `R`, and `q : α → β` maps `xs`
into `ys` while respecting `R` on equal codes (`q x = q y → R x y`), then `xs.length ≤ ys.length`. -/
theorem card_lower_bound_of_pairwise_sep {α : Type u} {β : Type v} {R : α → α → Prop}
    (hRefl : ∀ x, R x x) (hSymm : ∀ {x y}, R x y → R y x)
    {xs : List α} {ys : List β} (hSep : DistinctUnder R xs) (q : α → β)
    (hCover : ∀ x, x ∈ xs → q x ∈ ys)
    (hSound : ∀ x y, x ∈ xs → y ∈ xs → q x = q y → R x y) :
    xs.length ≤ ys.length :=
  length_le_of_matched (S := fun x b => q x = b)
    (distinct_of_distinctUnder hRefl hSep)
    (fun x hx => ⟨q x, hCover x hx, rfl⟩)
    (fun x y _ hx hy hqx hqy =>
      eq_of_rel_of_distinctUnder hSymm hSep x y hx hy (hSound x y hx hy (hqx.trans hqy.symm)))

/-- Length of `Undecided.upto M` is `M`. -/
theorem upto_length : ∀ M : Nat, (Undecided.upto M).length = M
  | 0 => rfl
  | M + 1 => congrArg Nat.succ (upto_length M)

/-- **Constructive `0`-Axiom Bounded `Nat` Pigeonhole (`nat_pigeonhole_bounded`):**
Any `J : Nat → Nat` mapping `{0, …, M}` into `{0, …, M - 1}` collides on some `i < j ≤ M`
(3-line corollary of `Becoming.revisits_within`). -/
theorem nat_pigeonhole_bounded (M : Nat) (J : Nat → Nat)
    (hBound : ∀ i, i ≤ M → J i < M) :
    ∃ i j, i < j ∧ j ≤ M ∧ J i = J j :=
  have hLen : (Undecided.upto M).length = M := upto_length M
  match revisits_within (Undecided.upto M) J
      (fun n hn => Undecided.mem_upto (hBound n (hLen ▸ hn))) with
  | ⟨i, j, hlt, hle, hEq⟩ => ⟨i, j, hlt, hLen ▸ hle, hEq⟩

/-! ## 2. Deadlines & Point of No Return (`DeadlineCore` Core) -/

/-- Two level histories agree at every step up to `t`. -/
def AgreeUpTo {C : Type v} (l l' : Nat → C → Nat) (t : Nat) : Prop :=
  ∀ s, s ≤ t → ∀ c, l s c = l' s c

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

/-! ### Abstract competing-clocks deadline cut (`CutAt`) and reserve-margin biconditional -/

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

section NoReturn

variable {C : Type v}

/-- **Recoverable at a step**: some course among the feasible ones, agreeing with `l` at every step
up to `N`, keeps what `keeps` asks of a course. -/
def Recoverable (feasible keeps : (Nat → C → Nat) → Prop) (l : Nat → C → Nat) (N : Nat) : Prop :=
  ∃ l', feasible l' ∧ AgreeUpTo l' l N ∧ keeps l'

/-- **The point of no return of a course**: the first step at which it is not recoverable. -/
def NoReturnAt (feasible keeps : (Nat → C → Nat) → Prop) (l : Nat → C → Nat) (N : Nat) : Prop :=
  CutAt (Recoverable feasible keeps l) N

variable {feasible keeps : (Nat → C → Nat) → Prop} {l : Nat → C → Nat} {N : Nat}

/-- Recoverable at a step is recoverable at every earlier step. -/
theorem Recoverable.earlier (rec : Recoverable feasible keeps l N) {n : Nat} (le : n ≤ N) :
    Recoverable feasible keeps l n :=
  match rec with
  | ⟨l', fe, agree, keep⟩ => ⟨l', fe, fun s le' => agree s (Nat.le_trans le' le), keep⟩

/-- **Before the point, and only before it, the course is recoverable.** -/
theorem NoReturnAt.recoverable_iff (point : NoReturnAt feasible keeps l N) {n : Nat} :
    Recoverable feasible keeps l n ↔ n < N :=
  CutAt.iff_lt (fun _ _ le rec => rec.earlier le) point

/-- The point of no return is one step. -/
theorem NoReturnAt.unique {N' : Nat} (point : NoReturnAt feasible keeps l N)
    (point' : NoReturnAt feasible keeps l N') : N = N' :=
  CutAt.unique point point'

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
  cutAt_of_past decided past

end NoReturn

/-! ## 3. Finite Cycles (`Init`-only Core) -/

section FiniteCycles

/-- Positive-length reachability along a relation `R`. -/
inductive Reach {α : Type u} (R : α → α → Prop) : α → α → Prop
  | one {a b : α} : R a b → Reach R a b
  | more {a b c : α} : R a b → Reach R b c → Reach R a c

theorem Reach.trans {α : Type u} {R : α → α → Prop} {a b c : α}
    (p : Reach R a b) (q : Reach R b c) : Reach R a c :=
  match p with
  | .one r => .more r q
  | .more r rest => .more r (rest.trans q)

theorem Reach.head_step {α : Type u} {R : α → α → Prop} {a b : α} :
    Reach R a b → ∃ y, R a y
  | .one r => ⟨b, r⟩
  | .more r _ => ⟨_, r⟩

theorem Reach.last_step {α : Type u} {R : α → α → Prop} {a b : α} :
    Reach R a b → R a b ∨ ∃ y, Reach R a y ∧ R y b
  | .one r => .inl r
  | .more r rest => match rest.last_step with
    | .inl r' => .inr ⟨_, .one r, r'⟩
    | .inr ⟨y, p, r'⟩ => .inr ⟨y, .more r p, r'⟩

/-- An edge of `R` with both endpoints in the list `xs`. -/
def StepIn {α : Type u} (xs : List α) (R : α → α → Prop) (a b : α) : Prop :=
  a ∈ xs ∧ b ∈ xs ∧ R a b

/-- A positive-length path of listed edges. A path from a member to itself is a cycle. -/
def PathIn {α : Type u} (xs : List α) (R : α → α → Prop) : α → α → Prop :=
  Reach (StepIn xs R)

/-- Every member of `xs` has a predecessor in `xs`. -/
def HasPredecessors {α : Type u} (xs : List α) (R : α → α → Prop) : Prop :=
  ∀ x, x ∈ xs → ∃ y, y ∈ xs ∧ R y x

theorem exists_pred_chain {α : Type u} {xs : List α} {R : α → α → Prop}
    (hPred : HasPredecessors xs R) (x : α) (hx : x ∈ xs) :
    ∀ N : Nat, ∃ g : Nat → α, g 0 = x ∧ (∀ n, n ≤ N → g n ∈ xs) ∧
      (∀ n, n < N → StepIn xs R (g (n + 1)) (g n))
  | 0 => ⟨fun _ => x, rfl, fun _ _ => hx, fun _ hlt => absurd hlt (Nat.not_lt_zero _)⟩
  | N + 1 =>
    match exists_pred_chain hPred x hx N with
    | ⟨g, hg0, hgMem, hgStep⟩ =>
      match hPred (g N) (hgMem N (Nat.le_refl N)) with
      | ⟨y, hyMem, hyR⟩ =>
        ⟨fun k => if k = N + 1 then y else g k,
         (CoreHelpers.ite_neg' (fun h => Nat.noConfusion h)).trans hg0,
         fun n hn => match Nat.eq_or_lt_of_le hn with
           | .inl hEq =>
             Eq.subst (motive := fun z => z ∈ xs) (CoreHelpers.ite_pos' hEq).symm hyMem
           | .inr hLt =>
             Eq.subst (motive := fun z => z ∈ xs) (CoreHelpers.ite_neg' (Nat.ne_of_lt hLt)).symm
               (hgMem n (Nat.le_of_lt_succ hLt)),
         fun n hn => match Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hn) with
           | .inl hEq =>
             have h1 : (if n + 1 = N + 1 then y else g (n + 1)) = y :=
               CoreHelpers.ite_pos' (congrArg Nat.succ hEq)
             have h0 : (if n = N + 1 then y else g n) = g N :=
               (CoreHelpers.ite_neg' (Nat.ne_of_lt hn)).trans (congrArg g hEq)
             Eq.subst (motive := fun z => StepIn xs R z (if n = N + 1 then y else g n)) h1.symm
               (Eq.subst (motive := fun z => StepIn xs R y z) h0.symm
                 ⟨hyMem, hgMem N (Nat.le_refl N), hyR⟩)
           | .inr hLt =>
             have h1 : (if n + 1 = N + 1 then y else g (n + 1)) = g (n + 1) :=
               CoreHelpers.ite_neg' (Nat.ne_of_lt (Nat.succ_lt_succ hLt))
             have h0 : (if n = N + 1 then y else g n) = g n :=
               CoreHelpers.ite_neg' (Nat.ne_of_lt hn)
             Eq.subst (motive := fun z => StepIn xs R z (if n = N + 1 then y else g n)) h1.symm
               (Eq.subst (motive := fun z => StepIn xs R (g (n + 1)) z) h0.symm
                 (hgStep n hLt))⟩

theorem reach_of_back_chain {α : Type u} {xs : List α} {R : α → α → Prop}
    {g : Nat → α} {N : Nat}
    (hgStep : ∀ n, n < N → StepIn xs R (g (n + 1)) (g n)) :
    ∀ d k, k + (d + 1) ≤ N → PathIn xs R (g (k + (d + 1))) (g k)
  | 0, k, hle => .one (hgStep k hle)
  | d + 1, k, hle =>
    have hlt : k + (d + 1) < N :=
      Nat.lt_of_lt_of_le
        ((Nat.add_assoc k (d + 1) 1) ▸ Nat.lt_succ_self (k + (d + 1)))
        ((Nat.add_assoc k (d + 1) 1) ▸ hle)
    have hTail : PathIn xs R (g (k + (d + 1))) (g k) :=
      reach_of_back_chain hgStep d k (Nat.le_of_lt hlt)
    have hStep : StepIn xs R (g (k + (d + 1 + 1))) (g (k + (d + 1))) :=
      (Nat.add_assoc k (d + 1) 1) ▸ hgStep (k + (d + 1)) hlt
    Reach.more hStep hTail

/-- **Every listed member has a listed predecessor exactly when each lies a positive number
of steps downstream of some listed cycle, with the whole path inside the list (`0` axioms,
`Init`-only via `revisits_within`).** -/
theorem hasPredecessors_iff_reached_from_cycle {α : Type u} {xs : List α} {R : α → α → Prop} :
    HasPredecessors xs R ↔ ∀ x, x ∈ xs → ∃ c, PathIn xs R c c ∧ PathIn xs R c x := by
  constructor
  · intro hPred x hx
    obtain ⟨g, hg0, hgMem, hgStep⟩ := exists_pred_chain hPred x hx xs.length
    obtain ⟨i, j, hlt, hle, hEq⟩ := revisits_within xs g hgMem
    obtain ⟨d, hj⟩ := gap_of_lt hlt
    have hLoop : PathIn xs R (g i) (g i) :=
      Eq.subst (motive := fun z => PathIn xs R z (g i))
        (hEq.trans (congrArg g hj)).symm
        (reach_of_back_chain hgStep d i (hj ▸ hle))
    cases i with
    | zero => exact ⟨g 0, hLoop, hg0 ▸ hLoop⟩
    | succ i' =>
      have hiLe : 0 + (i' + 1) ≤ xs.length :=
        (Nat.zero_add (i' + 1)).symm ▸ Nat.le_trans (Nat.le_of_lt hlt) hle
      have hReach : PathIn xs R (g (i' + 1)) x :=
        hg0 ▸ (Nat.zero_add (i' + 1)) ▸ reach_of_back_chain hgStep i' 0 hiLe
      exact ⟨g (i' + 1), hLoop, hReach⟩
  · intro hReached x hx
    obtain ⟨c, _, path⟩ := hReached x hx
    match path.last_step with
    | .inl edge => exact ⟨c, edge.1, edge.2.2⟩
    | .inr ⟨y, _, edge⟩ => exact ⟨y, edge.1, edge.2.2⟩

/-- **When every member has a listed predecessor, the list contains a cycle exactly when
it is nonempty.** -/
theorem exists_cycle_iff_nonempty {α : Type u} {xs : List α} {R : α → α → Prop}
    (predecessors : HasPredecessors xs R) :
    (∃ c, PathIn xs R c c) ↔ xs ≠ [] := by
  constructor
  · intro ⟨_, loop⟩ empty
    obtain ⟨_, edge⟩ := loop.head_step
    exact ListTests.not_mem_nil (empty ▸ edge.1)
  · intro nonempty
    cases xs with
    | nil => exact absurd rfl nonempty
    | cons head _ =>
      obtain ⟨c, loop, _⟩ := hasPredecessors_iff_reached_from_cycle.mp predecessors head (.head _)
      exact ⟨c, loop⟩

/-- **A listed cycle through a vertex without a self-edge comes back through a different
listed predecessor, reached from that vertex within the list.** -/
theorem cycle_has_distinct_predecessor {α : Type u} {xs : List α} {R : α → α → Prop}
    {x : α} (noSelf : ¬ R x x) (loop : PathIn xs R x x) :
    ∃ y, y ∈ xs ∧ y ≠ x ∧ R y x ∧ PathIn xs R x y := by
  match loop.last_step with
  | .inl edge => exact absurd edge.2.2 noSelf
  | .inr ⟨y, path, edge⟩ =>
    exact ⟨y, edge.1, fun same => noSelf (same ▸ edge.2.2), edge.2.2, path⟩

/-- **A singleton has a predecessor for its sole member exactly when that member has a
self-edge.** -/
theorem singleton_hasPredecessors_iff {α : Type u} {R : α → α → Prop} (x : α) :
    HasPredecessors [x] R ↔ R x x :=
  ⟨fun predecessors => match predecessors x (.head _) with
    | ⟨_, listed, edge⟩ => ListTests.mem_singleton_iff.mp listed ▸ edge,
   fun self _ listed => ⟨x, .head _, (ListTests.mem_singleton_iff.mp listed).symm ▸ self⟩⟩

end FiniteCycles

/-! ## 4. General Coprime Phase-Hit / Chinese Remainder Theorem (`0` axioms, `Init`-only) -/

section CoprimePhaseHit

/-- Auxiliary `0`-axiom shift removing `r` from `{0, …, m}` by subtracting `1` above `r`. -/
def shiftRemoving (r v : Nat) : Nat :=
  match Nat.decLt v r with
  | .isTrue _ => v
  | .isFalse _ => v - 1

theorem shiftRemoving_of_lt {r v : Nat} (hlt : v < r) : shiftRemoving r v = v := by
  unfold shiftRemoving
  cases h : Nat.decLt v r with
  | isTrue _ => rfl
  | isFalse hge => exact absurd hlt hge

theorem shiftRemoving_of_ge {r v : Nat} (hge : r ≤ v) : shiftRemoving r v = v - 1 := by
  unfold shiftRemoving
  cases h : Nat.decLt v r with
  | isTrue hlt => exact absurd (Nat.lt_of_lt_of_le hlt hge) (Nat.lt_irrefl v)
  | isFalse _ => rfl

/-- **Constructive Bounded Pigeonhole Surjectivity (`surjective_of_inj_on_lt`, `0` axioms):**
Any map `f : Nat → Nat` taking `{0, …, q - 1}` injectively into `{0, …, q - 1}` hits every
target `r < q`. Proved directly via `nat_pigeonhole_bounded` and `first_of_decided` with zero
axioms (`0` `propext`, `0` `Classical.choice`, `0` `Quot.sound`). -/
theorem surjective_of_inj_on_lt (q : Nat) (f : Nat → Nat)
    (hBound : ∀ k, k < q → f k < q)
    (hInj : ∀ a b, a < q → b < q → f a = f b → a = b)
    (r : Nat) (hr : r < q) :
    ∃ k, k < q ∧ f k = r := by
  cases q with
  | zero => exact absurd hr (Nat.not_lt_zero r)
  | succ m =>
    have hDec : ∀ t, f t ≠ r ∨ f t = r := fun t =>
      match decEq (f t) r with
      | .isTrue hEq => .inr hEq
      | .isFalse hNe => .inl hNe
    match first_of_decided hDec m with
    | .inr ⟨k, hkLe, hkEq, _⟩ => exact ⟨k, Nat.lt_succ_of_le hkLe, hkEq⟩
    | .inl hMiss =>
      let h : Nat → Nat := fun k => shiftRemoving r (f k)
      have hLess : ∀ i, i ≤ m → h i < m := by
        intro i hi
        have hiLt : i < m + 1 := Nat.lt_succ_of_le hi
        have hfi : f i < m + 1 := hBound i hiLt
        have hne : f i ≠ r := hMiss i hi
        match Nat.lt_or_ge (f i) r with
        | .inl hlt =>
          have heq : h i = f i := shiftRemoving_of_lt hlt
          exact Eq.subst (motive := fun z => z < m) heq.symm
            (Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ hr))
        | .inr hge =>
          have heq : h i = f i - 1 := shiftRemoving_of_ge hge
          have hgt : r < f i := Nat.lt_of_le_of_ne hge (Ne.symm hne)
          have hpos : 1 ≤ f i := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le r) hgt)
          have hltM : f i - 1 < m :=
            Nat.lt_of_succ_lt_succ (Eq.subst (motive := fun z => z < m + 1)
              (Naturals.sub_add_cancel hpos).symm hfi)
          exact Eq.subst (motive := fun z => z < m) heq.symm hltM
      match nat_pigeonhole_bounded m h hLess with
      | ⟨i, j, hij, hjLe, hEq⟩ =>
        have hiLe : i ≤ m := Nat.le_trans (Nat.le_of_lt hij) hjLe
        have hiLt : i < m + 1 := Nat.lt_succ_of_le hiLe
        have hjLt : j < m + 1 := Nat.lt_succ_of_le hjLe
        have hfiNe : f i ≠ r := hMiss i hiLe
        have hfjNe : f j ≠ r := hMiss j hjLe
        have hfeq : f i = f j :=
          match Nat.lt_or_ge (f i) r, Nat.lt_or_ge (f j) r with
          | .inl hiR, .inl hjR =>
            ((shiftRemoving_of_lt hiR).symm.trans hEq).trans (shiftRemoving_of_lt hjR)
          | .inl hiR, .inr hjGe =>
            have hjGt : r < f j := Nat.lt_of_le_of_ne hjGe (Ne.symm hfjNe)
            have hle : r ≤ f j - 1 :=
              Naturals.le_sub_of_add_le (Nat.add_comm r 1 ▸ Nat.succ_le_of_lt hjGt)
            have hfiEq : f i = f j - 1 :=
              ((shiftRemoving_of_lt hiR).symm.trans hEq).trans (shiftRemoving_of_ge hjGe)
            absurd (Nat.lt_of_lt_of_le hiR (hfiEq ▸ hle)) (Nat.lt_irrefl (f i))
          | .inr hiGe, .inl hjR =>
            have hiGt : r < f i := Nat.lt_of_le_of_ne hiGe (Ne.symm hfiNe)
            have hle : r ≤ f i - 1 :=
              Naturals.le_sub_of_add_le (Nat.add_comm r 1 ▸ Nat.succ_le_of_lt hiGt)
            have hfjEq : f j = f i - 1 :=
              ((shiftRemoving_of_lt hjR).symm.trans hEq.symm).trans (shiftRemoving_of_ge hiGe)
            absurd (Nat.lt_of_lt_of_le hjR (hfjEq ▸ hle)) (Nat.lt_irrefl (f j))
          | .inr hiGe, .inr hjGe =>
            have hiPos : 1 ≤ f i :=
              Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le r)
                (Nat.lt_of_le_of_ne hiGe (Ne.symm hfiNe)))
            have hjPos : 1 ≤ f j :=
              Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le r)
                (Nat.lt_of_le_of_ne hjGe (Ne.symm hfjNe)))
            have hSubEq : f i - 1 = f j - 1 :=
              ((shiftRemoving_of_ge hiGe).symm.trans hEq).trans (shiftRemoving_of_ge hjGe)
            ((Naturals.sub_add_cancel hiPos).symm.trans (congrArg (· + 1) hSubEq)).trans
              (Naturals.sub_add_cancel hjPos)
        exact absurd (hInj i j hiLt hjLt hfeq) (Nat.ne_of_lt hij)

/-- `0`-axiom `Nat` Bézout coprimality: `x * p = y * q + 1 ∨ y * q = x * p + 1`. -/
def BezoutCoprime (p q : Nat) : Prop :=
  ∃ x y : Nat, x * p = y * q + 1 ∨ y * q = x * p + 1

/-- Pure `0`-axiom structural Euclidean subtraction GCD (computes `gcd a b` for `fuel ≥ a + b`). -/
def euclidGcd : Nat → Nat → Nat → Nat
  | 0, a, _ => a
  | fuel + 1, a, b =>
    match a, b with
    | 0, b => b
    | a, 0 => a
    | a + 1, b + 1 =>
      match Nat.decLe (a + 1) (b + 1) with
      | .isTrue _ => euclidGcd fuel (a + 1) ((b + 1) - (a + 1))
      | .isFalse _ => euclidGcd fuel ((a + 1) - (b + 1)) (b + 1)

/-- Pure `0`-axiom `Nat` Bézout witness for `euclidGcd` (zero `Int`, zero `Quot.sound`,
zero `propext`). -/
theorem bezout_euclidGcd :
    ∀ (fuel a b : Nat), a + b ≤ fuel →
      ∃ x y : Nat,
        x * a = y * b + euclidGcd fuel a b ∨
        y * b = x * a + euclidGcd fuel a b
  | 0, a, b, hle =>
    have ha0 : a = 0 := Nat.eq_zero_of_le_zero (Naturals.le_of_add_le_right hle)
    have hb0 : b = 0 := Nat.eq_zero_of_le_zero (Naturals.le_of_add_le_left hle)
    ⟨0, 0, .inl (by subst ha0; subst hb0; rfl)⟩
  | fuel + 1, 0, b, _ =>
    ⟨0, 1, .inr (by
      show 1 * b = 0 * 0 + b
      rw [Nat.one_mul, Nat.zero_mul, Nat.zero_add])⟩
  | fuel + 1, a + 1, 0, _ =>
    ⟨1, 0, .inl (by
      show 1 * (a + 1) = 0 * 0 + (a + 1)
      rw [Nat.one_mul, Nat.zero_mul, Nat.zero_add])⟩
  | fuel + 1, a + 1, b + 1, hle => by
    change ∃ x y : Nat,
      x * (a + 1) = y * (b + 1) +
        (match Nat.decLe (a + 1) (b + 1) with
          | .isTrue _ => euclidGcd fuel (a + 1) ((b + 1) - (a + 1))
          | .isFalse _ => euclidGcd fuel ((a + 1) - (b + 1)) (b + 1)) ∨
      y * (b + 1) = x * (a + 1) +
        (match Nat.decLe (a + 1) (b + 1) with
          | .isTrue _ => euclidGcd fuel (a + 1) ((b + 1) - (a + 1))
          | .isFalse _ => euclidGcd fuel ((a + 1) - (b + 1)) (b + 1))
    cases h : Nat.decLe (a + 1) (b + 1) with
    | isTrue hAB =>
      have hSub : (a + 1) + ((b + 1) - (a + 1)) ≤ fuel := by
        have hEq : (a + 1) + ((b + 1) - (a + 1)) = b + 1 := Naturals.add_sub_of_le hAB
        have hLt : b + 1 < (a + 1) + (b + 1) :=
          Nat.lt_of_le_of_lt (Nat.le_of_eq (Nat.zero_add (b + 1)).symm)
            (Nat.add_lt_add_right (Nat.zero_lt_succ a) (b + 1))
        exact Nat.le_of_lt_succ
          (Nat.lt_of_le_of_lt (Nat.le_of_eq hEq) (Nat.lt_of_lt_of_le hLt hle))
      match bezout_euclidGcd fuel (a + 1) ((b + 1) - (a + 1)) hSub with
      | ⟨x, y, .inl hEq⟩ =>
        refine ⟨x + y, y, .inl ?_⟩
        have hb : (b + 1) = (b + 1) - (a + 1) + (a + 1) := (Naturals.sub_add_cancel hAB).symm
        calc (x + y) * (a + 1)
            = x * (a + 1) + y * (a + 1) := add_mul_split x y (a + 1)
          _ = (y * ((b + 1) - (a + 1)) + euclidGcd fuel (a + 1) ((b + 1) - (a + 1))) + y * (a + 1) :=
              congrArg (· + y * (a + 1)) hEq
          _ = (y * ((b + 1) - (a + 1)) + y * (a + 1)) + euclidGcd fuel (a + 1) ((b + 1) - (a + 1)) :=
              Nat.add_right_comm _ _ _
          _ = y * ((b + 1) - (a + 1) + (a + 1)) + euclidGcd fuel (a + 1) ((b + 1) - (a + 1)) :=
              congrArg (· + _) (CoreHelpers.mul_add_nat y _ _).symm
          _ = y * (b + 1) + euclidGcd fuel (a + 1) ((b + 1) - (a + 1)) :=
              congrArg (fun z => y * z + _) hb.symm
      | ⟨x, y, .inr hEq⟩ =>
        refine ⟨x + y, y, .inr ?_⟩
        have hb : (b + 1) = (b + 1) - (a + 1) + (a + 1) := (Naturals.sub_add_cancel hAB).symm
        calc y * (b + 1)
            = y * ((b + 1) - (a + 1) + (a + 1)) := congrArg (y * ·) hb
          _ = y * ((b + 1) - (a + 1)) + y * (a + 1) := CoreHelpers.mul_add_nat y _ _
          _ = (x * (a + 1) + euclidGcd fuel (a + 1) ((b + 1) - (a + 1))) + y * (a + 1) :=
              congrArg (· + y * (a + 1)) hEq
          _ = (x * (a + 1) + y * (a + 1)) + euclidGcd fuel (a + 1) ((b + 1) - (a + 1)) :=
              Nat.add_right_comm _ _ _
          _ = (x + y) * (a + 1) + euclidGcd fuel (a + 1) ((b + 1) - (a + 1)) :=
              congrArg (· + _) (add_mul_split x y (a + 1)).symm
    | isFalse hNotAB =>
      have hBA : b + 1 ≤ a + 1 := Nat.le_of_lt (Nat.lt_of_not_ge hNotAB)
      have hSub : ((a + 1) - (b + 1)) + (b + 1) ≤ fuel := by
        have hEq : ((a + 1) - (b + 1)) + (b + 1) = a + 1 := Naturals.sub_add_cancel hBA
        have hLt : a + 1 < (a + 1) + (b + 1) :=
          Nat.lt_of_le_of_lt (Nat.le_of_eq (Nat.add_zero (a + 1)).symm)
            (Nat.add_lt_add_left (Nat.zero_lt_succ b) (a + 1))
        exact Nat.le_of_lt_succ
          (Nat.lt_of_le_of_lt (Nat.le_of_eq hEq) (Nat.lt_of_lt_of_le hLt hle))
      match bezout_euclidGcd fuel ((a + 1) - (b + 1)) (b + 1) hSub with
      | ⟨x, y, .inl hEq⟩ =>
        refine ⟨x, y + x, .inl ?_⟩
        have ha : (a + 1) = (a + 1) - (b + 1) + (b + 1) := (Naturals.sub_add_cancel hBA).symm
        calc x * (a + 1)
            = x * ((a + 1) - (b + 1) + (b + 1)) := congrArg (x * ·) ha
          _ = x * ((a + 1) - (b + 1)) + x * (b + 1) := CoreHelpers.mul_add_nat x _ _
          _ = (y * (b + 1) + euclidGcd fuel ((a + 1) - (b + 1)) (b + 1)) + x * (b + 1) :=
              congrArg (· + x * (b + 1)) hEq
          _ = (y * (b + 1) + x * (b + 1)) + euclidGcd fuel ((a + 1) - (b + 1)) (b + 1) :=
              Nat.add_right_comm _ _ _
          _ = (y + x) * (b + 1) + euclidGcd fuel ((a + 1) - (b + 1)) (b + 1) :=
              congrArg (· + _) (add_mul_split y x (b + 1)).symm
      | ⟨x, y, .inr hEq⟩ =>
        refine ⟨x, y + x, .inr ?_⟩
        have ha : (a + 1) = (a + 1) - (b + 1) + (b + 1) := (Naturals.sub_add_cancel hBA).symm
        calc (y + x) * (b + 1)
            = y * (b + 1) + x * (b + 1) := add_mul_split y x (b + 1)
          _ = (x * ((a + 1) - (b + 1)) + euclidGcd fuel ((a + 1) - (b + 1)) (b + 1)) + x * (b + 1) :=
              congrArg (· + x * (b + 1)) hEq
          _ = (x * ((a + 1) - (b + 1)) + x * (b + 1)) + euclidGcd fuel ((a + 1) - (b + 1)) (b + 1) :=
              Nat.add_right_comm _ _ _
          _ = x * ((a + 1) - (b + 1) + (b + 1)) + euclidGcd fuel ((a + 1) - (b + 1)) (b + 1) :=
              congrArg (· + _) (CoreHelpers.mul_add_nat x _ _).symm
          _ = x * (a + 1) + euclidGcd fuel ((a + 1) - (b + 1)) (b + 1) :=
              congrArg (fun z => x * z + _) ha.symm

/-- Decidable `0`-axiom witness: `euclidGcd (p + q) p q = 1 → BezoutCoprime p q`. -/
theorem bezoutCoprime_of_euclidGcd_one {p q : Nat} (h : euclidGcd (p + q) p q = 1) :
    BezoutCoprime p q :=
  match bezout_euclidGcd (p + q) p q (Nat.le_refl (p + q)) with
  | ⟨x, y, hBez⟩ => ⟨x, y, h ▸ hBez⟩

/-- `0`-axiom Euclid's lemma from `BezoutCoprime`: if `BezoutCoprime p q` and `q ∣ k * p`,
then `q ∣ k`. -/
theorem dvd_of_bezoutCoprime_mul {p q k : Nat} (hCop : BezoutCoprime p q)
    (hDvd : ∃ m, k * p = m * q) : ∃ c, k = c * q := by
  rcases hDvd with ⟨m, hm⟩
  rcases hCop with ⟨x, y, hBez | hBez⟩
  · have hEq : (k * y) * q + k = (x * m) * q :=
      calc (k * y) * q + k
          = k * (y * q) + k * 1 := by rw [mul_assoc_nat, Nat.mul_one]
        _ = k * (y * q + 1) := (CoreHelpers.mul_add_nat k _ _).symm
        _ = k * (x * p) := congrArg (k * ·) hBez.symm
        _ = x * (k * p) := mul_turn k x p
        _ = x * (m * q) := congrArg (x * ·) hm
        _ = (x * m) * q := (mul_assoc_nat x m q).symm
    cases q with
    | zero =>
      rw [Nat.mul_zero, Nat.mul_zero, Nat.zero_add] at hEq
      exact ⟨0, hEq⟩
    | succ q' =>
      have hLe : k * y ≤ x * m := by
        match Nat.lt_or_ge (x * m) (k * y) with
        | .inr hge => exact hge
        | .inl hlt =>
          have hStrict : (x * m) * (q' + 1) < (k * y) * (q' + 1) :=
            Nat.mul_lt_mul_of_pos_right hlt (Nat.zero_lt_succ q')
          have hLe2 : (k * y) * (q' + 1) ≤ (x * m) * (q' + 1) :=
            hEq ▸ Nat.le_add_right _ k
          exact absurd (Nat.lt_of_lt_of_le hStrict hLe2) (Nat.lt_irrefl _)
      refine ⟨x * m - k * y, ?_⟩
      have hAdd : (k * y) * (q' + 1) + k = (k * y) * (q' + 1) + (x * m - k * y) * (q' + 1) :=
        calc (k * y) * (q' + 1) + k
            = (x * m) * (q' + 1) := hEq
          _ = (k * y + (x * m - k * y)) * (q' + 1) :=
              congrArg (· * (q' + 1)) (Naturals.add_sub_of_le hLe).symm
          _ = (k * y) * (q' + 1) + (x * m - k * y) * (q' + 1) := add_mul_split _ _ (q' + 1)
      exact Naturals.add_left_cancel hAdd
  · have hEq : (x * m) * q + k = (k * y) * q :=
      calc (x * m) * q + k
          = x * (m * q) + k := congrArg (· + k) (mul_assoc_nat x m q)
        _ = x * (k * p) + k := congrArg (fun z => x * z + k) hm.symm
        _ = k * (x * p) + k * 1 := by rw [mul_turn x k p, Nat.mul_one]
        _ = k * (x * p + 1) := (CoreHelpers.mul_add_nat k _ _).symm
        _ = k * (y * q) := congrArg (k * ·) hBez.symm
        _ = (k * y) * q := (mul_assoc_nat k y q).symm
    cases q with
    | zero =>
      rw [Nat.mul_zero, Nat.mul_zero, Nat.zero_add] at hEq
      exact ⟨0, hEq⟩
    | succ q' =>
      have hLe : x * m ≤ k * y := by
        match Nat.lt_or_ge (k * y) (x * m) with
        | .inr hge => exact hge
        | .inl hlt =>
          have hStrict : (k * y) * (q' + 1) < (x * m) * (q' + 1) :=
            Nat.mul_lt_mul_of_pos_right hlt (Nat.zero_lt_succ q')
          have hLe2 : (x * m) * (q' + 1) ≤ (k * y) * (q' + 1) :=
            hEq ▸ Nat.le_add_right _ k
          exact absurd (Nat.lt_of_lt_of_le hStrict hLe2) (Nat.lt_irrefl _)
      refine ⟨k * y - x * m, ?_⟩
      have hAdd : (x * m) * (q' + 1) + k = (x * m) * (q' + 1) + (k * y - x * m) * (q' + 1) :=
        calc (x * m) * (q' + 1) + k
            = (k * y) * (q' + 1) := hEq
          _ = (x * m + (k * y - x * m)) * (q' + 1) :=
              congrArg (· * (q' + 1)) (Naturals.add_sub_of_le hLe).symm
          _ = (x * m) * (q' + 1) + (k * y - x * m) * (q' + 1) := add_mul_split _ _ (q' + 1)
      exact Naturals.add_left_cancel hAdd

/-- `0`-axiom `mod` shift by a multiple of `m`: `(k * m + r) % m = r % m`. -/
theorem mod_mul_add_self {m : Nat} (hm : 0 < m) (r : Nat) :
    ∀ k : Nat, (k * m + r) % m = r % m
  | 0 => by rw [Nat.zero_mul, Nat.zero_add]
  | k + 1 =>
    have hEq : (k + 1) * m + r = (k * m + r) + m :=
      (congrArg (· + r) (Nat.succ_mul k m)).trans (Nat.add_right_comm (k * m) m r)
    (congrArg (· % m) hEq).trans ((CoreHelpers.mod_add_self m hm (k * m + r)).trans (mod_mul_add_self hm r k))

/-- `0`-axiom `div_le_div_right`: `a ≤ b` and `a % m = b % m` yield `∃ d, b - a = d * m`. -/
theorem diff_eq_mul_of_mod_eq {m a b : Nat} (hm : 0 < m) (hle : a ≤ b) (hmod : a % m = b % m) :
    ∃ d, b - a = d * m := by
  have ha := (CoreHelpers.div_mod_decomp hm a).1
  have hb := (CoreHelpers.div_mod_decomp hm b).1
  have hq : a / m ≤ b / m := by
    match Nat.lt_or_ge (b / m) (a / m) with
    | .inr hge => exact hge
    | .inl hlt =>
      have hStrict : (b / m) * m < (a / m) * m := Nat.mul_lt_mul_of_pos_right hlt hm
      have hLt2 : b < a := by
        rw [hb, ha, ← hmod]
        exact Nat.add_lt_add_right hStrict (a % m)
      exact absurd (Nat.lt_of_lt_of_le hLt2 hle) (Nat.lt_irrefl b)
  refine ⟨b / m - a / m, ?_⟩
  have hEq : (b - a) + a = (b / m - a / m) * m + a :=
    calc (b - a) + a = b := Naturals.sub_add_cancel hle
      _ = (b / m) * m + b % m := hb
      _ = (b / m - a / m + a / m) * m + a % m := by rw [Naturals.sub_add_cancel hq, hmod]
      _ = (b / m - a / m) * m + (a / m) * m + a % m := by rw [add_mul_split]
      _ = (b / m - a / m) * m + ((a / m) * m + a % m) := Nat.add_assoc _ _ _
      _ = (b / m - a / m) * m + a := congrArg ((b / m - a / m) * m + ·) ha.symm
  exact add_right_cancel a hEq

/-- `0`-axiom subtraction distributes over right multiplication: `a ≤ b → (b - a) * p = b * p - a * p`. -/
theorem sub_mul_nat {a b : Nat} (hle : a ≤ b) (p : Nat) :
    b * p - a * p = (b - a) * p := by
  have hAdd : (b * p - a * p) + a * p = (b - a) * p + a * p :=
    calc (b * p - a * p) + a * p
        = b * p := Naturals.sub_add_cancel (Nat.mul_le_mul_right p hle)
      _ = (b - a + a) * p := congrArg (· * p) (Naturals.sub_add_cancel hle).symm
      _ = (b - a) * p + a * p := add_mul_split _ _ p
  exact add_right_cancel (a * p) hAdd

/-- **General Coprime Phase-Hit / Chinese Remainder Theorem (`coprime_phase_hit`, `0` axioms,
`Init`-only):** for ANY `BezoutCoprime p q` (discharged for any concrete pair via
`bezoutCoprime_of_euclidGcd_one rfl`) and ANY target phases `r₁ < p`, `r₂ < q`, there exists a
UNIQUE step `t < p * q` with `t % p = r₁ ∧ t % q = r₂`.
Pure `0`-axiom (`0` `propext`, `0` `Classical.choice`, `0` `Quot.sound`) generalization of fixed
`(2, 3)` mod-6 schedule tables to all coprime periods in `Core Kernel I`. -/
theorem coprime_phase_hit {p q : Nat} (hCop : BezoutCoprime p q)
    {r₁ r₂ : Nat} (hr₁ : r₁ < p) (hr₂ : r₂ < q) :
    (∃ t, t < p * q ∧ t % p = r₁ ∧ t % q = r₂) ∧
    (∀ t₁ t₂, t₁ < p * q → t₂ < p * q →
      t₁ % p = t₂ % p → t₁ % q = t₂ % q → t₁ = t₂) := by
  have hp : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le r₁) hr₁
  have hq : 0 < q := Nat.lt_of_le_of_lt (Nat.zero_le r₂) hr₂
  let f : Nat → Nat := fun k => (k * p + r₁) % q
  have hfBound : ∀ k, k < q → f k < q := fun k _ => (CoreHelpers.div_mod_decomp hq _).2
  have hfInj : ∀ a b, a < q → b < q → f a = f b → a = b := by
    intro a b ha hb hEq
    have aux : ∀ x y, x < y → y < q → f x = f y → False := by
      intro x y hlt hy hxy
      have hle : x * p + r₁ ≤ y * p + r₁ :=
        Nat.add_le_add_right (Nat.mul_le_mul_right p (Nat.le_of_lt hlt)) r₁
      obtain ⟨m, hm⟩ := diff_eq_mul_of_mod_eq hq hle hxy
      have hDiff : (y * p + r₁) - (x * p + r₁) = (y - x) * p := by
        have h1 : (y * p + r₁) - (x * p + r₁) + (x * p + r₁) = (y - x) * p + (x * p + r₁) :=
          calc (y * p + r₁) - (x * p + r₁) + (x * p + r₁)
              = y * p + r₁ := Naturals.sub_add_cancel hle
            _ = ((y - x) * p + x * p) + r₁ := by
                rw [← sub_mul_nat (Nat.le_of_lt hlt) p,
                  Naturals.sub_add_cancel (Nat.mul_le_mul_right p (Nat.le_of_lt hlt))]
            _ = (y - x) * p + (x * p + r₁) := Nat.add_assoc _ _ _
        exact add_right_cancel (x * p + r₁) h1
      have hMul : (y - x) * p = m * q := hDiff.symm.trans hm
      obtain ⟨c, hc⟩ := dvd_of_bezoutCoprime_mul hCop ⟨m, hMul⟩
      have hpos : 0 < y - x := by
        cases hdiff : y - x with
        | zero =>
          have hleYX : y ≤ x := Nat.le_of_sub_eq_zero hdiff
          exact absurd (Nat.lt_of_lt_of_le hlt hleYX) (Nat.lt_irrefl x)
        | succ _ => exact Nat.zero_lt_succ _
      cases c with
      | zero =>
        rw [Nat.zero_mul] at hc
        exact absurd (hc ▸ hpos) (Nat.lt_irrefl 0)
      | succ c' =>
        have hqLe : q ≤ y - x := by
          rw [hc, Nat.succ_mul]
          exact Nat.le_add_left q (c' * q)
        have hltQ : y - x < q := Nat.lt_of_le_of_lt (Nat.sub_le y x) hy
        exact absurd (Nat.lt_of_le_of_lt hqLe hltQ) (Nat.lt_irrefl q)
    match Nat.lt_or_ge a b with
    | .inl hlt => exact False.elim (aux a b hlt hb hEq)
    | .inr hge =>
      match Nat.eq_or_lt_of_le hge with
      | .inl hBA => exact hBA.symm
      | .inr hgt => exact False.elim (aux b a hgt ha hEq.symm)
  have hExist : ∃ t, t < p * q ∧ t % p = r₁ ∧ t % q = r₂ := by
    match surjective_of_inj_on_lt q f hfBound hfInj r₂ hr₂ with
    | ⟨k, hk, hfk⟩ =>
      refine ⟨k * p + r₁, ?_, ?_, hfk⟩
      · have h1 : k * p + r₁ < k * p + p := Nat.add_lt_add_left hr₁ (k * p)
        have h2 : k * p + p = (k + 1) * p := (Nat.succ_mul k p).symm
        have h3 : (k + 1) * p ≤ q * p := Nat.mul_le_mul_right p (Nat.succ_le_of_lt hk)
        exact Nat.lt_of_lt_of_le (h2 ▸ h1) (Nat.mul_comm q p ▸ h3)
      · exact (mod_mul_add_self hp r₁ k).trans (CoreHelpers.mod_eq_self_of_lt hp hr₁)
  have hUniq : ∀ t₁ t₂, t₁ < p * q → t₂ < p * q →
      t₁ % p = t₂ % p → t₁ % q = t₂ % q → t₁ = t₂ := by
    intro t₁ t₂ ht₁ ht₂ hmp hmq
    have aux : ∀ x y, x < y → y < p * q → x % p = y % p → x % q = y % q → False := by
      intro x y hlt hy hxp hxq
      obtain ⟨a, ha⟩ := diff_eq_mul_of_mod_eq hp (Nat.le_of_lt hlt) hxp
      obtain ⟨b, hb⟩ := diff_eq_mul_of_mod_eq hq (Nat.le_of_lt hlt) hxq
      obtain ⟨c, hc⟩ := dvd_of_bezoutCoprime_mul hCop ⟨b, ha.symm.trans hb⟩
      have hDiff : y - x = c * (q * p) :=
        calc y - x = a * p := ha
          _ = (c * q) * p := congrArg (· * p) hc
          _ = c * (q * p) := mul_assoc_nat c q p
      have hpos : 0 < y - x := by
        cases hdiff : y - x with
        | zero =>
          have hleYX : y ≤ x := Nat.le_of_sub_eq_zero hdiff
          exact absurd (Nat.lt_of_lt_of_le hlt hleYX) (Nat.lt_irrefl x)
        | succ _ => exact Nat.zero_lt_succ _
      cases c with
      | zero =>
        rw [Nat.zero_mul] at hDiff
        exact absurd (hDiff ▸ hpos) (Nat.lt_irrefl 0)
      | succ c' =>
        have hpqLe : p * q ≤ y - x := by
          rw [hDiff, Nat.succ_mul, Nat.mul_comm q p]
          exact Nat.le_add_left (p * q) (c' * (p * q))
        have hltPQ : y - x < p * q := Nat.lt_of_le_of_lt (Nat.sub_le y x) hy
        exact absurd (Nat.lt_of_le_of_lt hpqLe hltPQ) (Nat.lt_irrefl (p * q))
    match Nat.lt_or_ge t₁ t₂ with
    | .inl hlt => exact False.elim (aux t₁ t₂ hlt ht₂ hmp hmq)
    | .inr hge =>
      match Nat.eq_or_lt_of_le hge with
      | .inl hEq => exact hEq.symm
      | .inr hgt => exact False.elim (aux t₂ t₁ hgt ht₁ hmp.symm hmq.symm)
  exact ⟨hExist, hUniq⟩

end CoprimePhaseHit

end Becoming.Kernel.FiniteCounting
