import Dao.Core.Kernel.Arithmetic

set_option genInjectivity false
set_option autoImplicit false

/-!
# Reserves, Dormancy Bounds, and Lagged Coextinction

**Main theorem.** `Web.Carries.lastsWithin`: a formation unsupported from a step on with a carried
reserve bounded by capacity is active over any later stretch at most that many times.

**Main theorem.** `Web.lateReturnFindsNone`: once a carried, decaying reserve runs out over an
unsupported stretch and ending stays final, later return of support finds the formation inactive
forever.

**Main theorem.** `Web.lpoOfEnding`: without assuming decay, if every never-supported formation
with decidable activity and a carried reserve has some step after which it remains inactive, then
the limited principle of omniscience holds.

Restores the shared `Web` and `Flow` record base and the reserve laws from the archived
Becoming/World.lean, Becoming/Flow.lean, and Becoming/Reserve.lean modules in `archive/v1-final`,
reusing `Dao.Core.Kernel.Arithmetic` for finite sums, step stretches, and balance accumulation.

1. **Records and balance** (§1): `Web`, `Flow`, `Web.Supported`, `Web.Dependent`, `Web.Arises`,
   `Web.Embodied`, `Web.ComesToStand`, `Flow.Balances`, `Flow.BalancesOn`, `Flow.balancesOnOver`,
   and `Flow.balancesOnAccumulates`.
2. **Reserve bounds and dormancy** (§2): `Web.Carries`, `Web.Decays`, `Web.carriesZero`,
   `Web.lastsOn`, `Web.Carries.lastsWithin`, `Web.decaysByOn`, `Web.endsWithinOn`,
   `Web.endedForGood`, `Web.lateReturnFindsNone`, and `Web.Carries.consumedLasts`.
3. **Held conditions and redirected dependence** (§3): `Flow.carriesOfHeld`, `Flow.carriesOfOwn`,
   and `Web.redirectDependent` (lag represented as dependence moved onto the held condition).
4. **Coextinction along a chain** (§4): `Web.Carries.coextinctLasts`, `Web.chainEndsFrom`,
   `Web.Carries.chainEnds`, `Web.Carries.chainEndsOfEm`, `Web.noUnendingChain`, and
   `Web.cameToStand`.
5. **Constructive sharpness and compact witnesses** (§5): `Once`, `Web.lpoOfEnding`, `Seed`
   (bound attainment without decay and supplied rather than held reserve), and `Bridged` (a
   reserve bridging a temporary gap in support).

What was intentionally omitted from the archived Becoming/Reserve.lean: the narrative witnesses
Famine, Viable, Cascade, ShortCascade, Sleeper, and Provisioned; the compact witnesses `Seed`,
`Bridged`, and `Once` are retained.
-/

namespace Dao.Core.Structure.ReserveDuration

open Dao.Core.Kernel.Arithmetic

universe u

/-! ## 0. Small constructive helpers -/

/-- Indicator returning `1` when a decided proposition holds and `0` otherwise. -/
def mark (P : Prop) [Decidable P] : Nat :=
  if P then 1 else 0

theorem markCases {P : Prop} [Decidable P] {q : Nat → Prop}
    (yes : P → q 1) (no : ¬ P → q 0) : q (mark P) := by
  unfold mark
  cases ‹Decidable P› with
  | isTrue hp => exact yes hp
  | isFalse hnp => exact no hnp

/-- A step-indexed profile taking values from a list and defaulting to `rest` afterward. -/
def profile {α : Type u} : List α → α → Nat → α
  | [], rest, _ => rest
  | value :: _, _, 0 => value
  | _ :: values, rest, n + 1 => profile values rest n

private theorem leFromStep {f : Nat → Nat} {T a : Nat}
    (noRise : ∀ t, T ≤ t → f (t + 1) ≤ f t) (ha : T ≤ a) :
    ∀ m : Nat, f (a + m) ≤ f a
  | 0 => Nat.le_refl _
  | m + 1 => Nat.le_trans (noRise (a + m) (Nat.le_trans ha (Nat.le_add_right a m)))
      (leFromStep noRise ha m)

private theorem fallsNotRecurringGo (f : Nat → Nat)
    (hFalls : ∀ N, ∃ t, N ≤ t ∧ f (t + 1) < f t) :
    ∀ (k S : Nat), f S ≤ k → (∀ t, S ≤ t → f (t + 1) ≤ f t) → False
  | 0, S, hBound, noRiseS =>
    match hFalls S with
    | ⟨t, hGe, hLt⟩ =>
      match leDest hGe with
      | ⟨m, hm⟩ =>
        have hFt : f t ≤ 0 := Nat.le_trans (hm ▸ leFromStep noRiseS (Nat.le_refl S) m) hBound
        Nat.not_lt_zero (f (t + 1)) (Nat.lt_of_lt_of_le hLt hFt)
  | k + 1, S, hBound, noRiseS =>
    match hFalls S with
    | ⟨t, hGe, hLt⟩ =>
      match leDest hGe with
      | ⟨m, hm⟩ =>
        have hFt : f t ≤ f S := hm ▸ leFromStep noRiseS (Nat.le_refl S) m
        have hNext : f (t + 1) ≤ k :=
          Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hLt (Nat.le_trans hFt hBound))
        fallsNotRecurringGo f hFalls k (t + 1) hNext
          (fun s hs => noRiseS s (Nat.le_trans hGe (Nat.le_of_succ_le hs)))

/-- A sequence that never rises from `T` on cannot strictly fall at arbitrarily late steps. -/
theorem fallsNotRecurring (f : Nat → Nat) (T : Nat)
    (noRise : ∀ t, T ≤ t → f (t + 1) ≤ f t)
    (hFalls : ∀ N, ∃ t, N ≤ t ∧ f (t + 1) < f t) : False :=
  fallsNotRecurringGo f hFalls (f T) T (Nat.le_refl (f T)) noRise

private theorem keptOnwardAux {I : Nat → Prop} {a : Nat}
    (step : ∀ n, a ≤ n → I n → I (n + 1)) (start : I a) :
    ∀ m : Nat, I (a + m)
  | 0 => start
  | m + 1 => step (a + m) (Nat.le_add_right a m) (keptOnwardAux step start m)

/-- A property holding at `a` and preserved by each step from `a` on holds for every `n ≥ a`. -/
theorem keptOnward {I : Nat → Prop} {a : Nat}
    (step : ∀ n, a ≤ n → I n → I (n + 1)) (start : I a) :
    ∀ {n : Nat}, a ≤ n → I n
  | _, hLe =>
    match leDest hLe with
    | ⟨m, hm⟩ => hm ▸ keptOnwardAux step start m

private theorem arisesAtAStepAux {p : Nat → Prop} {T t : Nat}
    (absent : ¬ p T) (noCross : ∀ s, T ≤ s → s < t → ¬ (¬ p s ∧ p (s + 1))) :
    ∀ m : Nat, T + m ≤ t → ¬ p (T + m)
  | 0, _ => absent
  | m + 1, hLe => fun hp =>
    have hNotPrev : ¬ p (T + m) := arisesAtAStepAux absent noCross m (Nat.le_of_succ_le hLe)
    noCross (T + m) (Nat.le_add_right T m) hLe ⟨hNotPrev, hp⟩

/-- If `p` fails at `T` and holds at `t ≥ T`, some step in `[T, t)` cannot fail to cross from
`¬ p` to `p`. -/
theorem arisesAtAStep {p : Nat → Prop} {T t : Nat}
    (le : T ≤ t) (absent : ¬ p T) (present : p t) :
    ¬ ∀ s, T ≤ s → s < t → ¬ (¬ p s ∧ p (s + 1)) :=
  fun noCross =>
    match leDest le with
    | ⟨m, hm⟩ => arisesAtAStepAux absent noCross m (hm ▸ Nat.le_refl t) (hm ▸ present)

/-- From excluded middle, `¬ ∀ n, P n` yields a witness `∃ n, ¬ P n`. -/
theorem existsNotOfEm (em : ∀ P : Prop, P ∨ ¬ P) {P : Nat → Prop}
    (hNotAll : ¬ ∀ n, P n) : ∃ n, ¬ P n :=
  match em (∃ n, ¬ P n) with
  | .inl hEx => hEx
  | .inr hNoEx =>
    False.elim (hNotAll fun n =>
      match em (P n) with
      | .inl hp => hp
      | .inr hnp => False.elim (hNoEx ⟨n, hnp⟩))

/-! ## 1. Shared `Web` and `Flow` records -/

/-- One unfolding read through condition levels, active formations, and what each formation
requires, needs, and draws at each step. -/
structure Web (F C : Type) where
  level : Nat → C → Nat
  active : Nat → F → Prop
  requires : Nat → F → C → Prop
  need : Nat → F → C → Nat
  draws : Nat → F → C → Prop

/-- Amounts flowing between formations and conditions across each step. -/
structure Flow (F C : Type) where
  present : Nat → List F
  take : Nat → F → C → Nat
  give : Nat → F → C → Nat

namespace Web

variable {F C : Type} (W : Web F C)

/-- All conditions required by `f` at step `t` meet their need. -/
def Supported (t : Nat) (f : F) : Prop :=
  ∀ c, W.requires t f c → W.need t f c ≤ W.level t c

/-- Every active formation is supported at every step. -/
def Dependent : Prop :=
  ∀ t f, W.active t f → W.Supported t f

/-- Formation `f` arises across the step from `t`. -/
def Arises (t : Nat) (f : F) : Prop :=
  ¬ W.active t f ∧ W.active (t + 1) f

/-- Condition `c` comes to stand across the step from `t`. -/
def ComesToStand (t : Nat) (c : C) : Prop :=
  ¬ 0 < W.level t c ∧ 0 < W.level (t + 1) c

/-- Sum of levels across a finite family of conditions at step `t`. -/
def stock (cs : List C) (t : Nat) : Nat :=
  total cs (W.level t)

/-- A relatum stands as a positive condition exactly while it is active. -/
def Embodied {X : Type} (W : Web X X) (x : X) : Prop :=
  ∀ t, W.active t x ↔ 0 < W.level t x

end Web

namespace Flow

variable {F C : Type} (L : Flow F C)

/-- Total taken from condition `c` across the step from `t`. -/
def taken (t : Nat) (c : C) : Nat :=
  total (L.present t) fun f => L.take t f c

/-- Total given to condition `c` across the step from `t`. -/
def given (t : Nat) (c : C) : Nat :=
  total (L.present t) fun f => L.give t f c

/-- Total taken from a condition family `cs` across the step from `t`. -/
def uptake (cs : List C) (t : Nat) : Nat :=
  total cs (L.taken t)

/-- Total given to a condition family `cs` across the step from `t`. -/
def replenishment (cs : List C) (t : Nat) : Nat :=
  total cs (L.given t)

/-- Balance at every step and every condition. -/
def Balances (W : Web F C) : Prop :=
  ∀ t c, W.level (t + 1) c + L.taken t c = W.level t c + L.given t c

/-- Balance on a family `cs` across the step from `t`. -/
def BalancesOn (W : Web F C) (cs : List C) (t : Nat) : Prop :=
  ∀ c, c ∈ cs → W.level (t + 1) c + L.taken t c = W.level t c + L.given t c

/-- Only active formations give. -/
def Acting (W : Web F C) : Prop :=
  ∀ t f c, f ∈ L.present t → 0 < L.give t f c → W.active t f

variable {L} {W : Web F C}

/-- Global balance implies balance on every family at every step. -/
theorem Balances.on (balances : L.Balances W) (cs : List C) (t : Nat) : L.BalancesOn W cs t :=
  fun c _ => balances t c

/-- Summing per-condition balance over a family `cs` gives stock balance across the step. -/
theorem balancesOnOver {cs : List C} {t : Nat} (balances : L.BalancesOn W cs t) :
    W.stock cs (t + 1) + L.uptake cs t = W.stock cs t + L.replenishment cs t := by
  unfold Web.stock Flow.uptake Flow.replenishment
  rw [← totalAdd (W.level (t + 1)) (L.taken t) cs,
      ← totalAdd (W.level t) (L.given t) cs]
  exact totalCongrOn balances

/-- Accumulating family balance across `[S, S + n)` via `Arithmetic.balanceOverStretchOn`. -/
theorem balancesOnAccumulates {cs : List C} {S n : Nat}
    (balances : ∀ t, S ≤ t → t < S + n → L.BalancesOn W cs t) :
    W.stock cs (S + n) + total (steps S n) (L.uptake cs) =
      W.stock cs S + total (steps S n) (L.replenishment cs) :=
  balanceOverStretchOn S n fun t ha hb => balancesOnOver (balances t ha hb)

end Flow

/-! ## 2. Reserve carrying, activity counts, and bounded dormancy -/

namespace Web

variable {F C : Type} (W : Web F C)

/-- A reserve `r` carries activity beyond support: across an unsupported step it does not rise,
and if the formation is active there it strictly falls. -/
def Carries (r : Nat → F → Nat) : Prop :=
  ∀ t f, ¬ W.Supported t f → r (t + 1) f ≤ r t f ∧ (W.active t f → r (t + 1) f < r t f)

/-- A reserve `r` decays when it falls across every unsupported step where it is positive, whether
or not the formation is active. -/
def Decays (r : Nat → F → Nat) : Prop :=
  ∀ t f, ¬ W.Supported t f → 0 < r t f → r (t + 1) f < r t f

/-- Single-step, single-formation version of `Carries`. -/
def CarriesAcross (r : Nat → F → Nat) (t : Nat) (f : F) : Prop :=
  ¬ W.Supported t f → r (t + 1) f ≤ r t f ∧ (W.active t f → r (t + 1) f < r t f)

/-- Single-step, single-formation version of `Decays`. -/
def DecaysAcross (r : Nat → F → Nat) (t : Nat) (f : F) : Prop :=
  ¬ W.Supported t f → 0 < r t f → r (t + 1) f < r t f

variable {W} {r : Nat → F → Nat}

/-- At one step and formation, the zero reserve carries it exactly when activity requires support. -/
theorem carriesZeroAcross {t : Nat} {f : F} :
    W.CarriesAcross (fun _ _ => 0) t f ↔ (W.active t f → W.Supported t f) :=
  ⟨fun carries active c depends => Nat.ge_of_not_lt fun short => Nat.lt_irrefl 0
      ((carries fun supported => Nat.not_le_of_gt short (supported c depends)).2 active),
   fun dependent unsupported =>
      ⟨Nat.le_refl 0, fun active => absurd (dependent active) unsupported⟩⟩

/-- `Dependent` is exactly the zero reserve. -/
theorem carriesZero : W.Carries (fun _ _ => 0) ↔ W.Dependent :=
  ⟨fun carries t f => carriesZeroAcross.mp (carries t f),
   fun dependent t f => carriesZeroAcross.mpr (dependent t f)⟩

/-- Carried across the step, an active unsupported formation has a positive reserve. -/
theorem CarriesAcross.pos {t : Nat} {f : F} (carries : W.CarriesAcross r t f)
    (active : W.active t f) (unsupported : ¬ W.Supported t f) : 0 < r t f :=
  Nat.lt_of_le_of_lt (Nat.zero_le _) ((carries unsupported).2 active)

/-- An active unsupported formation with a carried reserve has a positive reserve. -/
theorem Carries.pos (carries : W.Carries r) {t : Nat} {f : F} (active : W.active t f)
    (unsupported : ¬ W.Supported t f) : 0 < r t f :=
  CarriesAcross.pos (carries t f) active unsupported

/-- Carried and unsupported from `T` on, a formation is not active at arbitrarily late steps. -/
theorem activeNotRecurringFrom {f : F} {T : Nat} (carries : ∀ t, T ≤ t → W.CarriesAcross r t f)
    (unsupported : ∀ t, T ≤ t → ¬ W.Supported t f) : ¬ ∀ N, ∃ t, N ≤ t ∧ W.active t f :=
  fun recurs => fallsNotRecurring (fun t => r t f) T
    (fun t later => (carries t later (unsupported t later)).1)
    fun N => match recurs (N + T) with
      | ⟨t, later, active⟩ =>
        have fromT := Nat.le_trans (Nat.le_add_left T N) later
        ⟨t, Nat.le_trans (Nat.le_add_right N T) later,
          (carries t fromT (unsupported t fromT)).2 active⟩

/-- Unsupported from `T` on, a carried formation is not active at arbitrarily late steps. -/
theorem Carries.activeNotRecurring (carries : W.Carries r) {f : F} {T : Nat}
    (unsupported : ∀ t, T ≤ t → ¬ W.Supported t f) : ¬ ∀ N, ∃ t, N ≤ t ∧ W.active t f :=
  activeNotRecurringFrom (fun t _ => carries t f) unsupported

/-- Carried across an unsupported step, the reserve drops by at least one if the formation is active. -/
theorem CarriesAcross.step {t : Nat} {f : F} [Decidable (W.active t f)]
    (carries : W.CarriesAcross r t f) (unsupported : ¬ W.Supported t f) :
    r (t + 1) f + mark (W.active t f) ≤ r t f :=
  markCases (q := fun m => r (t + 1) f + m ≤ r t f) (carries unsupported).2
    fun _ => (carries unsupported).1

/-- Across an unsupported step, a carried reserve drops by at least one when active. -/
theorem Carries.step (carries : W.Carries r) {t : Nat} {f : F} [Decidable (W.active t f)]
    (unsupported : ¬ W.Supported t f) : r (t + 1) f + mark (W.active t f) ≤ r t f :=
  CarriesAcross.step (carries t f) unsupported

/-- Carried and unsupported across `[S, S + N)`, a formation is active at most as often as its
starting reserve. -/
theorem lastsOn {f : F} [∀ t, Decidable (W.active t f)] :
    ∀ S N, (∀ t, S ≤ t → t < S + N → W.CarriesAcross r t f) →
      (∀ t, S ≤ t → t < S + N → ¬ W.Supported t f) →
      r (S + N) f + total (steps S N) (fun t => mark (W.active t f)) ≤ r S f
  | _, 0, _, _ => Nat.le_refl _
  | S, N + 1, carries, unsupported =>
    have shift : ∀ t, t < S + 1 + N → t < S + (N + 1) := fun _ below =>
      Nat.lt_of_lt_of_le below (Nat.le_of_eq (Nat.add_right_comm S 1 N))
    have first : S < S + (N + 1) :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_self S) (Nat.succ_le_succ (Nat.le_add_right S N))
    have later := lastsOn (S + 1) N
      (fun t after below => carries t (Nat.le_of_succ_le after) (shift t below))
      (fun t after below => unsupported t (Nat.le_of_succ_le after) (shift t below))
    Nat.le_trans
      (Nat.le_of_eq ((Nat.add_left_comm _ _ _).trans (congrArg
        (fun n => mark (W.active S f) + (r n f + total (steps (S + 1) N) fun t =>
          mark (W.active t f)))
        (Nat.add_right_comm S 1 N).symm)))
      (Nat.le_trans (Nat.add_le_add_left later _)
        (Nat.le_trans (Nat.le_of_eq (Nat.add_comm _ _))
          ((carries S (Nat.le_refl S) first).step (unsupported S (Nat.le_refl S) first))))

/-- Unsupported from `S` on, a formation is active over any stretch from `S` at most as often as
its reserve at `S`. -/
theorem Carries.lasts (carries : W.Carries r) {f : F} [∀ t, Decidable (W.active t f)] :
    ∀ S N, (∀ t, S ≤ t → ¬ W.Supported t f) →
      r (S + N) f + total (steps S N) (fun t => mark (W.active t f)) ≤ r S f :=
  fun S N unsupported => lastsOn S N (fun t _ _ => carries t f)
    fun t fromS _ => unsupported t fromS

/-- With a reserve bounded by capacity `k`, a formation unsupported from `S` on is active over any
later stretch at most `k` times. -/
theorem Carries.lastsWithin (carries : W.Carries r) {f : F} [∀ t, Decidable (W.active t f)]
    {k : Nat} (capacity : ∀ t, r t f ≤ k) (S N : Nat)
    (unsupported : ∀ t, S ≤ t → ¬ W.Supported t f) :
    total (steps S N) (fun t => mark (W.active t f)) ≤ k :=
  Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) (carries.lasts S N unsupported))
    (capacity S)

/-- Carried and unsupported from `T` on, a formation does not arise at arbitrarily late steps. -/
theorem arisingNotRecurringFrom {f : F} {T : Nat} (carries : ∀ t, T ≤ t → W.CarriesAcross r t f)
    (unsupported : ∀ t, T ≤ t → ¬ W.Supported t f) : ¬ ∀ N, ∃ t, N ≤ t ∧ W.Arises t f :=
  fun arising => activeNotRecurringFrom carries unsupported fun N => match arising N with
    | ⟨t, later, arises⟩ => ⟨t + 1, Nat.le_succ_of_le later, arises.2⟩

/-- Unsupported from `T` on, a carried formation does not arise at arbitrarily late steps. -/
theorem Carries.arisingNotRecurring (carries : W.Carries r) {f : F} {T : Nat}
    (unsupported : ∀ t, T ≤ t → ¬ W.Supported t f) : ¬ ∀ N, ∃ t, N ≤ t ∧ W.Arises t f :=
  arisingNotRecurringFrom (fun t _ => carries t f) unsupported

/-- Bounded dormancy over a stretch: carried, decaying, and unsupported across `[S, S + n)`, the
reserve has fallen by `n` or reached zero. -/
theorem decaysByOn {f : F} {S : Nat} : ∀ n,
    (∀ t, S ≤ t → t < S + n → W.CarriesAcross r t f) →
    (∀ t, S ≤ t → t < S + n → W.DecaysAcross r t f) →
    (∀ t, S ≤ t → t < S + n → ¬ W.Supported t f) →
    r (S + n) f + n ≤ r S f ∨ r (S + n) f = 0
  | 0, _, _, _ => .inl (Nat.le_refl _)
  | n + 1, carries, decays, unsupported =>
    have fromN := Nat.le_add_right S n
    have last : S + n < S + (n + 1) := Nat.lt_succ_self (S + n)
    have step := carries (S + n) fromN last (unsupported (S + n) fromN last)
    have spent (empty : r (S + n) f = 0) : r (S + n + 1) f = 0 :=
      Nat.le_antisymm (Nat.le_trans step.1 (Nat.le_of_eq empty)) (Nat.zero_le _)
    match decaysByOn n (fun t a b => carries t a (Nat.lt_succ_of_lt b))
        (fun t a b => decays t a (Nat.lt_succ_of_lt b))
        (fun t a b => unsupported t a (Nat.lt_succ_of_lt b)),
      Nat.eq_zero_or_pos (r (S + n) f) with
    | .inr empty, _ => .inr (spent empty)
    | .inl _, .inl empty => .inr (spent empty)
    | .inl fell, .inr left => .inl (Nat.le_trans
        (Nat.le_of_eq (Nat.add_right_comm (r (S + n + 1) f) 1 n).symm)
        (Nat.le_trans (Nat.add_le_add_right (Nat.succ_le_of_lt
          (decays (S + n) fromN last (unsupported (S + n) fromN last) left)) n) fell))

/-- Carried, decaying, and unsupported from `S` on, the reserve falls by `n` or hits zero. -/
theorem decaysByFrom {f : F} {S : Nat} (carries : ∀ t, S ≤ t → W.CarriesAcross r t f)
    (decays : ∀ t, S ≤ t → W.DecaysAcross r t f) (unsupported : ∀ t, S ≤ t → ¬ W.Supported t f) :
    ∀ n, r (S + n) f + n ≤ r S f ∨ r (S + n) f = 0 :=
  fun n => decaysByOn n (fun t a _ => carries t a) (fun t a _ => decays t a)
    (fun t a _ => unsupported t a)

/-- Unsupported from `S` on, a decaying carried reserve falls by `n` or hits zero after `n` steps. -/
theorem Carries.decaysBy (carries : W.Carries r) (decays : W.Decays r) {f : F} {S : Nat}
    (unsupported : ∀ t, S ≤ t → ¬ W.Supported t f) :
    ∀ n, r (S + n) f + n ≤ r S f ∨ r (S + n) f = 0 :=
  decaysByFrom (fun t _ => carries t f) (fun t _ => decays t f) unsupported

private theorem eqZeroOfAddLe {a n : Nat} (h : a + n ≤ n) : a = 0 :=
  match a, h with
  | 0, _ => rfl
  | k + 1, h =>
    False.elim (Nat.not_succ_le_self n
      (Nat.le_trans (Nat.succ_le_succ (Nat.le_add_left n k))
        ((Nat.succ_add k n) ▸ h)))

/-- Bounded dormancy over `[S, S + n]`: when `r S f ≤ n`, the formation is inactive at `S + n`
and its reserve is zero there. -/
theorem endsWithinOn {f : F} {S n : Nat} (carries : ∀ t, S ≤ t → t ≤ S + n → W.CarriesAcross r t f)
    (decays : ∀ t, S ≤ t → t < S + n → W.DecaysAcross r t f)
    (unsupported : ∀ t, S ≤ t → t ≤ S + n → ¬ W.Supported t f) (spent : r S f ≤ n) :
    ¬ W.active (S + n) f ∧ r (S + n) f = 0 :=
  have gone : r (S + n) f = 0 :=
    match decaysByOn n (fun t a b => carries t a (Nat.le_of_lt b)) decays
        (fun t a b => unsupported t a (Nat.le_of_lt b)) with
    | .inl fell => eqZeroOfAddLe (Nat.le_trans fell spent)
    | .inr empty => empty
  ⟨fun active => Nat.lt_irrefl 0 (Nat.lt_of_lt_of_le
      ((carries (S + n) (Nat.le_add_right S n) (Nat.le_refl _)).pos active
        (unsupported (S + n) (Nat.le_add_right S n) (Nat.le_refl _)))
      (Nat.le_of_eq gone)),
   gone⟩

/-- Bounded dormancy from `S` on: once `r S f ≤ n`, the formation is inactive at `S + n`. -/
theorem endsWithinFrom {f : F} {S : Nat} (carries : ∀ t, S ≤ t → W.CarriesAcross r t f)
    (decays : ∀ t, S ≤ t → W.DecaysAcross r t f) (unsupported : ∀ t, S ≤ t → ¬ W.Supported t f)
    {n : Nat} (spent : r S f ≤ n) : ¬ W.active (S + n) f :=
  (endsWithinOn (fun t a _ => carries t a) (fun t a _ => decays t a)
    (fun t a _ => unsupported t a) spent).1

/-- An ending that is final stays: once inactive with reserve zero, if no step from `U` on lets it
arise or refill its reserve, it remains inactive with reserve zero forever. -/
theorem endedForGood {f : F} {U : Nat} (inactive : ¬ W.active U f) (spent : r U f = 0)
    (final : ∀ t, U ≤ t → ¬ W.active t f → r t f = 0 → ¬ W.Arises t f ∧ r (t + 1) f = 0) :
    ∀ k, ¬ W.active (U + k) f ∧ r (U + k) f = 0 :=
  fun k => keptOnward (I := fun n => ¬ W.active (U + n) f ∧ r (U + n) f = 0) (a := 0)
    (fun n _ held => match held with
      | ⟨before, empty⟩ => match final (U + n) (Nat.le_add_right U n) before empty with
        | ⟨stays, kept⟩ => ⟨fun after => stays ⟨before, after⟩, kept⟩)
    ⟨inactive, spent⟩ (Nat.zero_le k)

/-- A return later than the reserve finds no one: support restored after a decaying reserve runs
out and ending becomes final restores nothing. -/
theorem lateReturnFindsNone {f : F} {S n : Nat}
    (carries : ∀ t, S ≤ t → t ≤ S + n → W.CarriesAcross r t f)
    (decays : ∀ t, S ≤ t → t < S + n → W.DecaysAcross r t f)
    (unsupported : ∀ t, S ≤ t → t ≤ S + n → ¬ W.Supported t f) (spent : r S f ≤ n)
    (final : ∀ t, S + n ≤ t → ¬ W.active t f → r t f = 0 → ¬ W.Arises t f ∧ r (t + 1) f = 0) :
    ∀ k, ¬ W.active (S + n + k) f :=
  match endsWithinOn carries decays unsupported spent with
  | ⟨inactive, gone⟩ => fun k => (endedForGood inactive gone final k).1

/-- Unsupported from `S` on, a decaying carried formation is inactive once `r S f ≤ n`. -/
theorem Carries.endsWithin (carries : W.Carries r) (decays : W.Decays r) {f : F} {S : Nat}
    (unsupported : ∀ t, S ≤ t → ¬ W.Supported t f) {n : Nat} (spent : r S f ≤ n) :
    ¬ W.active (S + n) f :=
  endsWithinFrom (fun t _ => carries t f) (fun t _ => decays t f) unsupported spent

/-- After a loss without return with the dependence unchanged, a formation is unsupported forever. -/
theorem unsupportedAfterLoss {T : Nat} {g : F} {c : C}
    (fixed : ∀ t, T < t → W.requires t g c ∧ W.need T g c ≤ W.need t g c)
    (below : ∀ t, T < t → W.level t c < W.need T g c) : ∀ t, T < t → ¬ W.Supported t g :=
  fun t later supported => Nat.not_le_of_gt (below t later)
    (Nat.le_trans (fixed t later).2 (supported c (fixed t later).1))

/-- Lagged ending: after a loss without return with the dependence unchanged, a carried formation
is not active at arbitrarily late steps. -/
theorem Carries.consumedLasts (carries : W.Carries r) {T : Nat} {g : F} {c : C}
    (fixed : ∀ t, T < t → W.requires t g c ∧ W.need T g c ≤ W.need t g c)
    (below : ∀ t, T < t → W.level t c < W.need T g c) : ¬ ∀ N, ∃ t, N ≤ t ∧ W.active t g :=
  activeNotRecurringFrom (T := T + 1) (fun t _ => carries t g)
    (unsupportedAfterLoss fixed below)

end Web

/-! ## 3. Held conditions as reserve and redirected dependence -/

namespace Flow

variable {F C : Type} {L : Flow F C} {W : Web F C}

/-- With balance at a held condition across step `t`, if nothing gives to it while its holder is
unsupported and it is drawn while its holder is active, its level carries the holder across `t`. -/
theorem carriesAcrossOfHeld {t : Nat} {f : F} (hold : F → C)
    (balances : L.BalancesOn W [hold f] t)
    (unreplenished : ¬ W.Supported t f → L.given t (hold f) = 0)
    (drawn : ¬ W.Supported t f → W.active t f → 0 < L.taken t (hold f)) :
    W.CarriesAcross (fun t f => W.level t (hold f)) t f :=
  fun unsupported =>
    have balance : W.level (t + 1) (hold f) + L.taken t (hold f) = W.level t (hold f) :=
      (balances (hold f) (.head [])).trans
        (congrArg (W.level t (hold f) + ·) (unreplenished unsupported))
    ⟨Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq balance),
     fun active => Nat.lt_of_lt_of_le
       (Nat.lt_add_of_pos_right (drawn unsupported active)) (Nat.le_of_eq balance)⟩

/-- Global version of `carriesAcrossOfHeld`. -/
theorem carriesOfHeld (balances : L.Balances W) (hold : F → C)
    (unreplenished : ∀ t f, ¬ W.Supported t f → L.given t (hold f) = 0)
    (drawn : ∀ t f, ¬ W.Supported t f → W.active t f → 0 < L.taken t (hold f)) :
    W.Carries fun t f => W.level t (hold f) :=
  fun t f => carriesAcrossOfHeld hold (balances.on [hold f] t) (unreplenished t f) (drawn t f)

/-- Special case where the holder itself is present and draws from what it holds while unsupported
and active. -/
theorem carriesOfOwn (balances : L.Balances W) (hold : F → C)
    (unreplenished : ∀ t f, ¬ W.Supported t f → L.given t (hold f) = 0)
    (takes : ∀ t f, ¬ W.Supported t f → W.active t f →
      f ∈ L.present t ∧ 0 < L.take t f (hold f)) :
    W.Carries fun t f => W.level t (hold f) :=
  carriesOfHeld balances hold unreplenished fun t f unsupported active =>
    totalPosOfMem (takes t f unsupported active).1 (takes t f unsupported active).2

end Flow

namespace Web

variable {F C : Type} (W : Web F C) [∀ t f, Decidable (W.Supported t f)]

/-- The unfolding re-read with each unsupported formation's dependence moved onto its held
condition at need `1`. -/
def redirect (hold : F → C) : Web F C :=
  { W with
    requires := fun t f c => if W.Supported t f then W.requires t f c else c = hold f
    need := fun t f c => if W.Supported t f then W.need t f c else 1 }

variable {W}

/-- Levels, activity, and drawing are unchanged by `redirect`. -/
theorem redirectSame (hold : F → C) :
    (W.redirect hold).level = W.level ∧ (W.redirect hold).active = W.active ∧
      (W.redirect hold).draws = W.draws :=
  ⟨rfl, rfl, rfl⟩

/-- Where a held condition carries a formation across step `t`, the redirected reading supports it
whenever it is active there. -/
theorem redirectSupportedAt {hold : F → C} {t : Nat} {f : F}
    (carries : W.CarriesAcross (fun t f => W.level t (hold f)) t f) (active : W.active t f) :
    (W.redirect hold).Supported t f :=
  fun c depends =>
    if supported : W.Supported t f then
      Nat.le_trans (Nat.le_of_eq (if_pos supported :
          (W.redirect hold).need t f c = W.need t f c))
        (supported c (Eq.mp (if_pos supported :
          (W.redirect hold).requires t f c = W.requires t f c) depends))
    else
      Nat.le_trans (Nat.le_of_eq (if_neg supported : (W.redirect hold).need t f c = 1))
        (Eq.subst (motive := fun y => 1 ≤ W.level t y)
          (Eq.mp (if_neg supported : (W.redirect hold).requires t f c = (c = hold f))
            depends).symm
          (carries.pos active supported))

/-- Wherever a held condition carries the formations, the redirected reading is `Dependent`. -/
theorem redirectDependent {hold : F → C} (carries : W.Carries fun t f => W.level t (hold f)) :
    (W.redirect hold).Dependent :=
  fun t f active => redirectSupportedAt (carries t f) active

end Web

/-! ## 4. Coextinction along a chain and standing beyond activity -/

namespace Web

variable {X : Type} {W : Web X X}

/-- After an embodied relatum ends, any formation depending on it at positive need is unsupported. -/
theorem unsupportedAfterEnd {y g : X} (embodied : W.Embodied y) {T : Nat}
    (bears : ∀ t, T ≤ t → W.requires t g y ∧ 0 < W.need t g y)
    (ended : ∀ t, T ≤ t → ¬ W.active t y) : ∀ t, T ≤ t → ¬ W.Supported t g :=
  fun t later supported => ended t later ((embodied t).mpr
    (Nat.lt_of_lt_of_le (bears t later).2 (supported y (bears t later).1)))

/-- Lagged coextinction: after an embodied relatum ends, a carried dependent is not active at
arbitrarily late steps. -/
theorem Carries.coextinctLasts {r : Nat → X → Nat} (carries : W.Carries r) {y g : X}
    (embodied : W.Embodied y) {T : Nat}
    (bears : ∀ t, T ≤ t → W.requires t g y ∧ 0 < W.need t g y)
    (ended : ∀ t, T ≤ t → ¬ W.active t y) : ¬ ∀ N, ∃ t, N ≤ t ∧ W.active t g :=
  activeNotRecurringFrom (fun t _ => carries t g) (unsupportedAfterEnd embodied bears ended)

/-- Step by which each link of a dependence chain has ended. -/
def chainEnd (r : Nat → X → Nat) (chain : Nat → X) (T : Nat) : Nat → Nat
  | 0 => T
  | k + 1 => chainEnd r chain T k + r (chainEnd r chain T k) (chain (k + 1))

theorem chainEndGe (r : Nat → X → Nat) (chain : Nat → X) (T : Nat) :
    ∀ k, T ≤ chainEnd r chain T k
  | 0 => Nat.le_refl T
  | k + 1 => Nat.le_trans (chainEndGe r chain T k) (Nat.le_add_right _ _)

/-- With the zero reserve every link ends at `T`. -/
theorem chainEndZero (chain : Nat → X) (T : Nat) :
    ∀ k, chainEnd (fun _ _ => 0) chain T k = T
  | 0 => rfl
  | k + 1 => chainEndZero chain T k

/-- Coextinction along a chain with decaying reserves carried only at its links from `T` on. -/
theorem chainEndsFrom {r : Nat → X → Nat} {chain : Nat → X} {n : Nat} {T : Nat}
    (carries : ∀ k t, k < n → T ≤ t → W.CarriesAcross r t (chain (k + 1)))
    (decays : ∀ k t, k < n → T ≤ t → W.DecaysAcross r t (chain (k + 1)))
    (embodied : ∀ k, k < n → W.Embodied (chain k))
    (bears : ∀ k t, k < n → T ≤ t →
      W.requires t (chain (k + 1)) (chain k) ∧ 0 < W.need t (chain (k + 1)) (chain k))
    (ended : ∀ t, T ≤ t → ¬ W.active t (chain 0)) :
    ∀ k, k ≤ n → ∀ t, chainEnd r chain T k ≤ t → ¬ W.active t (chain k)
  | 0, _ => ended
  | k + 1, within => fun _ later active =>
    have start := chainEndGe r chain T k
    have unsupported := unsupportedAfterEnd (embodied k within)
      (fun s fromS => bears k s within (Nat.le_trans start fromS))
      (chainEndsFrom carries decays embodied bears ended k (Nat.le_of_succ_le within))
    match leDest later with
    | ⟨m, same⟩ => endsWithinFrom (fun t fromS => carries k t within (Nat.le_trans start fromS))
        (fun t fromS => decays k t within (Nat.le_trans start fromS)) unsupported
        (Nat.le_add_right _ m)
        (Eq.subst (motive := fun s => W.active s (chain (k + 1)))
          (same.trans (Nat.add_assoc _ _ m)) active)

/-- Global version of `chainEndsFrom`. -/
theorem Carries.chainEnds {r : Nat → X → Nat} (carries : W.Carries r) (decays : W.Decays r)
    {chain : Nat → X} {n : Nat} (embodied : ∀ k, k < n → W.Embodied (chain k)) {T : Nat}
    (bears : ∀ k t, k < n → T ≤ t →
      W.requires t (chain (k + 1)) (chain k) ∧ 0 < W.need t (chain (k + 1)) (chain k))
    (ended : ∀ t, T ≤ t → ¬ W.active t (chain 0)) :
    ∀ k, k ≤ n → ∀ t, chainEnd r chain T k ≤ t → ¬ W.active t (chain k) :=
  chainEndsFrom (fun k t _ _ => carries t (chain (k + 1))) (fun k t _ _ => decays t (chain (k + 1)))
    embodied bears ended

/-- Coextinction along a chain without decay, using excluded middle explicitly (no bound given). -/
theorem chainEndsOfEmFrom (em : ∀ P : Prop, P ∨ ¬ P) {r : Nat → X → Nat}
    {chain : Nat → X} {n : Nat} {T : Nat}
    (carries : ∀ k t, k < n → T ≤ t → W.CarriesAcross r t (chain (k + 1)))
    (embodied : ∀ k, k < n → W.Embodied (chain k))
    (bears : ∀ k t, k < n → T ≤ t →
      W.requires t (chain (k + 1)) (chain k) ∧ 0 < W.need t (chain (k + 1)) (chain k))
    (ended : ∀ t, T ≤ t → ¬ W.active t (chain 0)) :
    ∀ k, k ≤ n → ∃ E, T ≤ E ∧ ∀ t, E ≤ t → ¬ W.active t (chain k)
  | 0, _ => ⟨T, Nat.le_refl T, ended⟩
  | k + 1, within => match chainEndsOfEmFrom em carries embodied bears ended k
      (Nat.le_of_succ_le within) with
    | ⟨E, fromT, gone⟩ =>
      match existsNotOfEm em (activeNotRecurringFrom (T := E)
          (fun t fromE => carries k t within (Nat.le_trans fromT fromE))
          (unsupportedAfterEnd (embodied k within)
            (fun s fromE => bears k s within (Nat.le_trans fromT fromE)) gone)) with
      | ⟨N, quiet⟩ => ⟨E + N, Nat.le_trans fromT (Nat.le_add_right E N),
          fun t later active => quiet ⟨t, Nat.le_trans (Nat.le_add_left N E) later, active⟩⟩

/-- Global version of `chainEndsOfEmFrom`. -/
theorem Carries.chainEndsOfEm (em : ∀ P : Prop, P ∨ ¬ P) {r : Nat → X → Nat}
    (carries : W.Carries r) {chain : Nat → X} {n : Nat}
    (embodied : ∀ k, k < n → W.Embodied (chain k)) {T : Nat}
    (bears : ∀ k t, k < n → T ≤ t →
      W.requires t (chain (k + 1)) (chain k) ∧ 0 < W.need t (chain (k + 1)) (chain k))
    (ended : ∀ t, T ≤ t → ¬ W.active t (chain 0)) :
    ∀ k, k ≤ n → ∃ E, T ≤ E ∧ ∀ t, E ≤ t → ¬ W.active t (chain k) :=
  chainEndsOfEmFrom em (fun k t _ _ => carries t (chain (k + 1))) embodied bears ended

/-- A strictly climbing rank satisfies `k ≤ ρ (chain k)`. -/
theorem climbs {ρ : X → Nat} {chain : Nat → X}
    (up : ∀ k, ρ (chain k) < ρ (chain (k + 1))) : ∀ k, k ≤ ρ (chain k)
  | 0 => Nat.zero_le _
  | k + 1 => Nat.lt_of_le_of_lt (climbs up k) (up k)

/-- Where every dependence climbs a rank bounded by `K`, no unending chain of dependence exists. -/
theorem noUnendingChain {ρ : X → Nat} {K : Nat}
    (ranked : ∀ t g c, W.requires t g c → ρ c < ρ g ∧ ρ g ≤ K) {chain : Nat → X} {T : Nat}
    (bears : ∀ k t, T ≤ t →
      W.requires t (chain (k + 1)) (chain k) ∧ 0 < W.need t (chain (k + 1)) (chain k)) :
    False :=
  Nat.not_succ_le_self K (Nat.le_trans
    (climbs (fun k => (ranked T _ _ (bears k T (Nat.le_refl T)).1).1) (K + 1))
    (ranked T _ _ (bears K T (Nat.le_refl T)).1).2)

/-- A relatum standing while active, absent at `T` and active at `t ≥ T`, rules out having no step
in `[T, t)` where it comes to stand. -/
theorem cameToStand {x : X} (stands : ∀ t, W.active t x → 0 < W.level t x) {T t : Nat}
    (le : T ≤ t) (absent : ¬ 0 < W.level T x) (active : W.active t x) :
    ¬ ∀ s, T ≤ s → s < t → ¬ W.ComesToStand s x :=
  arisesAtAStep (p := fun s => 0 < W.level s x) le absent (stands t active)

end Web

/-! ## 5. Constructive sharpness (`LPO`) and compact witnesses -/

/-- Limited principle of omniscience. -/
def LPO : Prop :=
  ∀ s : Nat → Bool, (∃ n, s n = true) ∨ ∀ n, s n = false

/-- `true` at step `t` iff `s` has returned `false` at every step strictly before `t`. -/
def clear (s : Nat → Bool) : Nat → Bool
  | 0 => true
  | t + 1 => clear s t && !s t

namespace Clear

theorem falseBefore (s : Nat → Bool) : ∀ {t k : Nat}, clear s t = true → k < t → s k = false
  | 0, _, _, lt => absurd lt (Nat.not_lt_zero _)
  | t + 1, k, hClear, lt =>
    have hSplit : clear s t = true ∧ (!s t) = true :=
      match hC : clear s t, hS : s t with
      | true, false => ⟨rfl, rfl⟩
      | false, _ => by rw [clear, hC] at hClear; exact Bool.noConfusion hClear
      | true, true => by rw [clear, hC, hS] at hClear; exact Bool.noConfusion hClear
    match Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with
    | .inl hk => falseBefore s hSplit.1 hk
    | .inr heq => heq ▸ (match hS : s t with
        | false => rfl
        | true => by rw [hS] at hSplit; exact Bool.noConfusion hSplit.2)

theorem orFirst (s : Nat → Bool) :
    ∀ n, clear s n = true ∨ ∃ m, m < n ∧ clear s m = true ∧ s m = true
  | 0 => .inl rfl
  | n + 1 => match orFirst s n with
    | .inr ⟨m, lt, cm, ym⟩ => .inr ⟨m, Nat.lt_succ_of_lt lt, cm, ym⟩
    | .inl cn => match hS : s n with
      | false => .inl (by rw [clear, cn, hS]; rfl)
      | true => .inr ⟨n, Nat.lt_succ_self n, cn, hS⟩

theorem firstOfTrue (s : Nat → Bool) {n : Nat} (yes : s n = true) :
    ∃ m, clear s m = true ∧ s m = true :=
  match orFirst s n with
  | .inl cn => ⟨n, cn, yes⟩
  | .inr ⟨m, _, cm, ym⟩ => ⟨m, cm, ym⟩

theorem firstUnique (s : Nat → Bool) {t u : Nat}
    (ct : clear s t = true) (yt : s t = true)
    (cu : clear s u = true) (yu : s u = true) : t = u :=
  match Nat.lt_or_ge t u with
  | .inl lt => Bool.noConfusion ((falseBefore s cu lt).symm.trans yt)
  | .inr ge => match Nat.lt_or_eq_of_le ge with
    | .inl lt => Bool.noConfusion ((falseBefore s ct lt).symm.trans yu)
    | .inr eq => eq.symm

end Clear

namespace Once

/-- `1` for `true`, `0` for `false`. -/
def ind : Bool → Nat
  | true => 1
  | false => 0

theorem indAndLe : ∀ b c : Bool, ind (b && c) ≤ ind b
  | true, true => Nat.le_refl 1
  | true, false => Nat.zero_le 1
  | false, _ => Nat.le_refl 0

theorem indFall : ∀ b c : Bool, b = true → c = true → ind (b && !c) < ind b
  | true, true, _, _ => Nat.zero_lt_one
  | false, _, no, _ => nomatch no
  | true, false, _, no => nomatch no

variable (s : Nat → Bool)

/-- One formation, never supported, active exactly at the first `true` of `s`. -/
def web : Web Unit Unit where
  level _ _ := 0
  active t _ := clear s t = true ∧ s t = true
  requires _ _ _ := True
  need _ _ _ := 1
  draws _ _ _ := False

/-- Reserve of `1` until the first `true` has passed, then `0`. -/
def reserve (t : Nat) (_ : Unit) : Nat :=
  ind (clear s t)

theorem unsupported (t : Nat) : ¬ (web s).Supported t () :=
  fun supported => Nat.not_succ_le_zero 0 (supported () trivial)

theorem carries : (web s).Carries (reserve s) :=
  fun t _ _ => ⟨indAndLe (clear s t) (!s t),
    fun active => indFall (clear s t) (s t) active.1 active.2⟩

def decided (t : Nat) : Decidable ((web s).active t ()) :=
  (instDecidableAnd : Decidable (clear s t = true ∧ s t = true))

/-- Active at most once. -/
theorem once {t u : Nat} (atT : (web s).active t ()) (atU : (web s).active u ()) : t = u :=
  Clear.firstUnique s atT.1 atT.2 atU.1 atU.2

end Once

/-- Without assuming decay, if every never-supported formation with decidable activity and a
carried reserve has some step after which it remains inactive, then `LPO` holds. -/
theorem Web.lpoOfEnding
    (ending : ∀ (W : Web Unit Unit) (r : Nat → Unit → Nat), (∀ t, Decidable (W.active t ())) →
      W.Carries r → (∀ t, ¬ W.Supported t ()) → ∃ E, ∀ t, E ≤ t → ¬ W.active t ()) :
    LPO := fun s =>
  match ending (Once.web s) (Once.reserve s) (Once.decided s) (Once.carries s)
      (Once.unsupported s) with
  | ⟨E, quiet⟩ => match Clear.orFirst s E with
    | .inr ⟨m, _, _, yes⟩ => .inl ⟨m, yes⟩
    | .inl c => .inr fun n =>
      match hS : s n with
      | false => rfl
      | true =>
        match Clear.firstOfTrue s hS with
        | ⟨m, cm, ym⟩ => match Nat.lt_or_ge m E with
          | .inl lt => Bool.noConfusion ((Clear.falseBefore s c lt).symm.trans ym)
          | .inr ge => False.elim (quiet m ge ⟨cm, ym⟩)

namespace Seed

/-- Awake at steps `1` and `3`. -/
def wake : Nat → Nat := profile [0, 1, 0, 1] 0

/-- Two units until first wake, one until second wake, then zero. -/
def reserve : Nat → Nat := profile [2, 2, 1, 1] 0

/-- A seed in the dark, depending on light at need `1`, awake at steps `1` and `3`. -/
def web : Web Unit Unit where
  level _ _ := 0
  active t _ := 0 < wake t
  requires _ _ _ := True
  need _ _ _ := 1
  draws _ _ _ := False

instance decAwake (t : Nat) : Decidable (web.active t ()) := Nat.decLt 0 (wake t)

theorem dark (t : Nat) : ¬ web.Supported t () :=
  fun supported => Nat.not_succ_le_zero 0 (supported () trivial)

theorem carries : web.Carries fun t _ => reserve t
  | 0, (), _ => ⟨Nat.le_refl 2, fun awake => absurd awake (Nat.lt_irrefl 0)⟩
  | 1, (), _ => ⟨Nat.le_succ 1, fun _ => Nat.lt_succ_self 1⟩
  | 2, (), _ => ⟨Nat.le_refl 1, fun awake => absurd awake (Nat.lt_irrefl 0)⟩
  | 3, (), _ => ⟨Nat.zero_le 1, fun _ => Nat.zero_lt_one⟩
  | _ + 4, (), _ => ⟨Nat.le_refl 0, fun awake => absurd awake (Nat.lt_irrefl 0)⟩

/-- Dormant and awake by turns in the dark, the seed attains the bound of `Carries.lasts`. -/
theorem seed : ¬ web.Dependent ∧ web.Carries (fun t _ => reserve t) ∧
    web.Arises 0 () ∧ web.Arises 2 () ∧ (∀ t, ¬ web.active (t + 4) ()) ∧
    total (steps 0 4) (fun t => mark (web.active t ())) = reserve 0 :=
  ⟨fun dependent => dark 1 (dependent 1 () Nat.zero_lt_one), carries,
   ⟨Nat.lt_irrefl 0, Nat.zero_lt_one⟩, ⟨Nat.lt_irrefl 0, Nat.zero_lt_one⟩,
   fun _ awake => Nat.lt_irrefl 0 awake, rfl⟩

/-- The seed's reserve does not decay while dormant at step `0`. -/
theorem notDecays : ¬ web.Decays fun t _ => reserve t :=
  fun decays => Nat.lt_irrefl 2 (decays 0 () (dark 0) (Nat.succ_pos 1))

/-- The reserve is supplied, not held by any condition of the web. -/
theorem noHeld (hold : Unit → Unit) : ¬ web.Carries fun t f => web.level t (hold f) :=
  fun carries => Nat.lt_irrefl 0 (carries.pos (t := 1) (f := ()) Nat.zero_lt_one (dark 1))

end Seed

namespace Bridged

/-- No support at steps `0..2`, then support at `1` from step `3` on. -/
def standing : Nat → Nat := profile [0, 0, 0] 1

/-- A reserve of `3`, spent one unit per unsupported step. -/
def reserve : Nat → Nat := profile [3, 2, 1] 0

/-- One formation, active at every step, depending on one condition at need `1`. -/
def web : Web Unit Unit where
  level t _ := standing t
  active _ _ := True
  requires _ _ _ := True
  need _ _ _ := 1
  draws _ _ _ := False

/-- A reserve spanning a temporary gap in support carries the formation across it. -/
theorem bridged :
    (∀ t, web.CarriesAcross (fun t _ => reserve t) t ()) ∧ (∀ t, t < 3 → ¬ web.Supported t ()) ∧
      (∀ t, 3 ≤ t → web.Supported t ()) ∧ ∀ t, web.active t () :=
  ⟨fun t unsupported => match t, unsupported with
    | 0, _ => ⟨Nat.le_succ 2, fun _ => Nat.lt_succ_self 2⟩
    | 1, _ => ⟨Nat.le_succ 1, fun _ => Nat.lt_succ_self 1⟩
    | 2, _ => ⟨Nat.le_succ 0, fun _ => Nat.lt_succ_self 0⟩
    | _ + 3, unsupported => absurd (fun _ _ => Nat.le_refl 1) unsupported,
   fun t below supported => match t, below with
    | 0, _ => absurd (supported () trivial) (Nat.not_succ_le_zero 0)
    | 1, _ => absurd (supported () trivial) (Nat.not_succ_le_zero 0)
    | 2, _ => absurd (supported () trivial) (Nat.not_succ_le_zero 0)
    | _ + 3, late => absurd late (Nat.not_lt_of_le (Nat.le_add_left 3 _)),
   fun t late _ _ => match t, late with
    | _ + 3, _ => Nat.le_refl 1,
   fun _ => trivial⟩

end Bridged

end Dao.Core.Structure.ReserveDuration
