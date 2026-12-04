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
   - `AgreeUpTo`, `first_of_decided`, `Recoverable`, `NoReturnAt`, `Recoverable.earlier`,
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

section NoReturn

variable {C : Type v}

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

/-! ## 3. Finite Cycles (`Init`-only Core) -/

section FiniteCycles

/-- Positive-length reachability along a relation `R`. -/
inductive Reach {α : Type u} (R : α → α → Prop) : α → α → Prop
  | single {a b : α} : R a b → Reach R a b
  | step {a b c : α} : R a b → Reach R b c → Reach R a c

theorem Reach.trans {α : Type u} {R : α → α → Prop} {a b c : α}
    (p : Reach R a b) (q : Reach R b c) : Reach R a c :=
  match p with
  | .single r => .step r q
  | .step r rest => .step r (rest.trans q)

theorem Reach.head_step {α : Type u} {R : α → α → Prop} {a b : α} :
    Reach R a b → ∃ y, R a y
  | .single r => ⟨b, r⟩
  | .step r _ => ⟨_, r⟩

theorem Reach.last_step {α : Type u} {R : α → α → Prop} {a b : α} :
    Reach R a b → R a b ∨ ∃ y, Reach R a y ∧ R y b
  | .single r => .inl r
  | .step r rest => match rest.last_step with
    | .inl r' => .inr ⟨_, .single r, r'⟩
    | .inr ⟨y, p, r'⟩ => .inr ⟨y, .step r p, r'⟩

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
  | 0, k, hle => .single (hgStep k hle)
  | d + 1, k, hle =>
    have hlt : k + (d + 1) < N :=
      Nat.lt_of_lt_of_le
        ((Nat.add_assoc k (d + 1) 1) ▸ Nat.lt_succ_self (k + (d + 1)))
        ((Nat.add_assoc k (d + 1) 1) ▸ hle)
    have hTail : PathIn xs R (g (k + (d + 1))) (g k) :=
      reach_of_back_chain hgStep d k (Nat.le_of_lt hlt)
    have hStep : StepIn xs R (g (k + (d + 1 + 1))) (g (k + (d + 1))) :=
      (Nat.add_assoc k (d + 1) 1) ▸ hgStep (k + (d + 1)) hlt
    Reach.step hStep hTail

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

end Becoming.Kernel.FiniteCounting
