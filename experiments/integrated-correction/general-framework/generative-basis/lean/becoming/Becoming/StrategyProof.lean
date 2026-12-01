import Becoming.ArrowAggregation
import Becoming.Flow
import Becoming.Likeness
import Becoming.CoreHelpers
import Becoming.SetPointOptimum

/-!
# Strategy-proof choice: the Gibbard–Satterthwaite theorem derived from Arrow's

A choice rule takes a profile of strict ballots (decidable complete transitive orders with no ties
between distinct alternatives) for a finite nonempty electorate and returns one alternative. It is
**strategy-proof** when no voter, judging by their own sincere ballot, gains by reporting another:
for profiles `P` and `Q` agreeing off voter `v`, the choice at `Q` is not strictly above the choice at
`P` on `P v` (`StrategyProof`). This is the agree-off-one-voter form. It is the single-update form
together with extensionality of the rule in the profile (`strategyProof_iff_byUpdate`); every Lean
function is extensional by `funext`, which the core does not use.

* **Strategy-proof is Maskin-monotone** (`strategyProof_iff_monotone`, the equivalence of Muller and
  Satterthwaite on strict ballots): a rule is strategy-proof exactly when an alternative chosen at a
  profile stays chosen at every profile on which, for every voter, whatever was strictly below it
  stays strictly below it. On the way: a strategy-proof rule reads ballots only through their
  pairwise comparisons (`choice_congr_views`), and an onto one never chooses an alternative every
  voter ranks strictly below another (`pareto_of_onto`).
* **Gibbard–Satterthwaite** (`gibbard_satterthwaite`): with three distinct alternatives in `A`, every
  onto strategy-proof rule on all strict ballots of `Fin (m + 1)` voters has a dictator, a voter whose
  ballot never has an alternative strictly above the choice. Hence an onto rule without a dictator is
  not strategy-proof; that form is weaker in this core, since from strategy-proofness it gives only
  that a dictator is not refuted, not a dictator; no
  manipulating profile is exhibited, since finding one for an
  arbitrary `A` is a search the core does not assume.
* **Derived from Arrow by proof term.** The proof induces, from the choice rule, a social weak order
  on every profile of weak orders: `a` is at least `b` when `a = b` or the rule chooses `a` once `a` and
  `b` are lifted to the top of every ballot (`induced`). Weak ballots are first made strict by breaking
  their ties with one fixed strict ballot through row WD's `ArrowAggregation.lexRule` (`refine`, whose
  comparisons are `lex_view`). The induced rule meets Pareto and independence of irrelevant
  alternatives (`welfare_pareto`, `welfare_iia`), so `ArrowAggregation.arrow` gives a voter who
  dictates it; that voter dictates the choice rule.
* **The range form** (`gibbard_satterthwaite_range`): a strategy-proof rule whose range is a decidable
  set holding three distinct alternatives has a dictator on its range, a voter whose ballot never has
  a member of the range strictly above the choice. It is derived from `gibbard_satterthwaite` by proof
  term, applied to the rule read on ballots of the range (`onRange`), whose ballots are extended to all
  alternatives with the range on top (`extendBallot`).
* **The premises are needed.** Majority between two fixed alternatives over three voters is
  strategy-proof (`pairChoice_strategyProof`). On two alternatives it is onto and no voter dictates
  (`two_outcomes_wall`), so three alternatives are needed. On three alternatives its range is exactly
  the two it is between, and no voter dictates on that range (`range_two_wall`), so the range form's
  three members are needed: a range of three gives a dictator on it, a range of two need not. These are the
  choice-rule face of row WD's welfare-rule boundary `ArrowAggregation.two_alternatives_majority`.
* **A lottery over who decides** (the random dictatorship of Gibbard 1977): the mass that choosing a
  voter uniformly and taking their top puts on any upper set of voter `i`'s sincere ballot does not
  grow when `i` reports another ballot (`randomDictatorship_sd_strategyProof`, one call of
  `Becoming.total_le`); unanimous tops get the whole mass and split tops leave none the whole mass. At
  three voters and three alternatives the lottery is onto, leaves some profile with no alternative
  the whole mass, and gives no voter a gain in stochastic dominance (`randomDictatorship_wall`): there
  dropping determinism escapes the theorem. Gibbard's characterization of all strategy-proof random
  rules is not stated here.

* **A restricted domain: the median of reported set points.** Each of three voters reports a set
  point on a family of conditions; the rule takes the median report at each condition. Wherever a
  report changes the outcome, the sincere outcome is nearer the voter's own set point
  (`median_nearer`: at each condition it lies between the set point and the outcome of the report,
  in `Regulation.Between`, and strictly nearer at one, through `Regulation.Between.gap_falls`), so
  every order nearing that set point (`Optimum.Nearing`, the stock's single-peaked orders) ranks the
  sincere outcome above (`median_strategyProof`). The rule is onto (`median_unanimous`) and no voter
  dictates (`median_outvoted`): shared one-dimensional structure in the ballots, not a guardian,
  removes the gain from shaping a report. On one condition, with each voter preferring outcomes
  nearer their own point, the median is strategy-proof in the sense `StrategyProofOn` that
  `StrategyProof` takes on strict ballots (`median_strategyProofOn`, through
  `Regulation.Between.gap_le`). The general n-voter generalized median is not attempted.

Beside it, cited and not called: row WD's `JudgingTogether.majority_cycle` (pairwise majority cycles)
and `ArrowAggregation.borda_wall`. The infinite-electorate counterexample needs a free ultrafilter,
outside the zero-axiom core, as for Arrow.
-/

namespace Becoming.StrategyProof

open Becoming.ArrowAggregation

variable {V A B : Type}

/-! ## Strict ballots, choice rules and strategy-proofness -/

/-- A strict ballot: a decidable complete transitive weak order with no ties between distinct
alternatives. -/
structure Ballot (A : Type) where
  order : WO A
  tieless : ∀ {x y : A}, order.ge x y → order.ge y x → x = y

/-- A choice rule: one alternative for every profile of strict ballots. -/
abbrev Choice (V A : Type) := (V → Ballot A) → A

/-- Strategy-proofness for ballots read as weak orders by `read`: at profiles `P` and `Q` agreeing off
voter `v`, the choice at `Q` is not strictly above the choice at `P` on `v`'s ballot at `P`. -/
def StrategyProofOn (read : B → WO A) (f : (V → B) → A) : Prop :=
  ∀ (P Q : V → B) (v : V), (∀ w, w ≠ v → P w = Q w) → ¬ Strict (read (P v)) (f Q) (f P)

/-- Strategy-proofness on strict ballots, in the agree-off-one-voter form. -/
abbrev StrategyProof (f : Choice V A) : Prop := StrategyProofOn Ballot.order f

/-- Maskin monotonicity: an alternative chosen at `P` is chosen at `P'` wherever, for every voter,
whatever is strictly below it on their ballot at `P` is strictly below it at `P'`. -/
def Monotone (f : Choice V A) : Prop :=
  ∀ (P P' : V → Ballot A) (a : A), f P = a →
    (∀ v t, Strict (P v).order a t → Strict (P' v).order a t) → f P' = a

/-- Every alternative is chosen at some profile. -/
def Onto (f : Choice V A) : Prop := ∀ a, ∃ P, f P = a

/-- Voter `v` is a dictator: at every profile, nothing is strictly above the choice on `v`'s ballot. -/
def Dictator (f : Choice V A) (v : V) : Prop := ∀ P a, ¬ Strict (P v).order a (f P)

/-- The profile `P` with voter `v`'s ballot replaced by `b`. -/
def update [DecidableEq V] (P : V → Ballot A) (v : V) (b : Ballot A) : V → Ballot A :=
  fun w => if w = v then b else P w

/-- Strategy-proofness in the single-update form. -/
def StrategyProofByUpdate [DecidableEq V] (f : Choice V A) : Prop :=
  ∀ P v b, ¬ Strict (P v).order (f (update P v b)) (f P)

/-- The rule gives one choice at profiles agreeing voter by voter. -/
def Extensional (f : Choice V A) : Prop := ∀ P Q, (∀ v, P v = Q v) → f P = f Q

/-! ## Orders, truth values and lifted ballots -/

theorem bool_ne {b : Bool} (yes : b = true) (no : b = false) : False :=
  nomatch yes.symm.trans no

theorem wo_refl (r : WO A) (x : A) : r.ge x x := (r.total x x).elim id id

theorem wo_irrefl (r : WO A) (x : A) : ¬ Strict r x x := fun h => h (wo_refl r x)

theorem wo_asymm (r : WO A) {x y : A} (h : Strict r x y) : ¬ Strict r y x :=
  fun k => (r.total x y).elim k h

/-- A comparison that is not refuted holds: the order is decidable. -/
theorem ge_of_not_strict (r : WO A) {x y : A} (h : ¬ Strict r y x) : r.ge x y :=
  match r.dec x y with
  | isTrue g => g
  | isFalse n => absurd n h

/-- On a strict ballot, of two distinct alternatives one not strictly below the other is strictly
above it. -/
theorem Ballot.strict_of_not_strict (b : Ballot A) {x y : A} (ne : x ≠ y)
    (h : ¬ Strict b.order y x) : Strict b.order x y :=
  fun back => ne (b.tieless (ge_of_not_strict b.order h) back)

/-- On a strict ballot, comparing two alternatives as tied makes them one. -/
theorem Ballot.eq_of_view_eq (b : Ballot A) {x y : A} (h : view b.order x y = .eq) : x = y :=
  b.tieless (ge_of_not_strict b.order fun s => nomatch h.symm.trans ((view_lt _ _ _).mpr s))
    (ge_of_not_strict b.order fun s => nomatch h.symm.trans ((view_gt _ _ _).mpr s))

/-- Orders with the same two comparisons of `x` and `y` compare them alike. -/
theorem view_congr {r r' : WO A} {x y : A} (h1 : r.ge y x ↔ r'.ge y x) (h2 : r.ge x y ↔ r'.ge x y) :
    view r x y = view r' x y := by
  unfold view
  by_cases a : r.ge y x
  · rw [if_pos a, if_pos (h1.mp a)]
    by_cases b : r.ge x y
    · rw [if_pos b, if_pos (h2.mp b)]
    · rw [if_neg b, if_neg (fun k => b (h2.mpr k))]
  · rw [if_neg a, if_neg (fun k => a (h1.mpr k))]

/-- The order lifting the members of `S` above the rest, each part keeping its order under `r`. -/
def LiftGe (S : A → Bool) (r : WO A) (x y : A) : Prop :=
  (S x = true ∧ S y = false) ∨ (S x = S y ∧ r.ge x y)

theorem liftGe_total (S : A → Bool) (r : WO A) (x y : A) : LiftGe S r x y ∨ LiftGe S r y x :=
  match Bool.eq_false_or_eq_true (S x), Bool.eq_false_or_eq_true (S y) with
  | .inl hx, .inr hy => Or.inl (Or.inl ⟨hx, hy⟩)
  | .inr hx, .inl hy => Or.inr (Or.inl ⟨hy, hx⟩)
  | .inl hx, .inl hy => (r.total x y).elim (fun g => Or.inl (Or.inr ⟨hx.trans hy.symm, g⟩))
      (fun g => Or.inr (Or.inr ⟨hy.trans hx.symm, g⟩))
  | .inr hx, .inr hy => (r.total x y).elim (fun g => Or.inl (Or.inr ⟨hx.trans hy.symm, g⟩))
      (fun g => Or.inr (Or.inr ⟨hy.trans hx.symm, g⟩))

theorem liftGe_trans (S : A → Bool) (r : WO A) {x y z : A} (h : LiftGe S r x y)
    (k : LiftGe S r y z) : LiftGe S r x z :=
  match h, k with
  | .inl ⟨_, hy⟩, .inl ⟨hy', _⟩ => (bool_ne hy' hy).elim
  | .inl ⟨hx, hy⟩, .inr ⟨e, _⟩ => Or.inl ⟨hx, e.symm.trans hy⟩
  | .inr ⟨e, _⟩, .inl ⟨hy, hz⟩ => Or.inl ⟨e.trans hy, hz⟩
  | .inr ⟨e, g⟩, .inr ⟨e', g'⟩ => Or.inr ⟨e.trans e', r.trans g g'⟩

/-- The lifted order. -/
def liftOrder (S : A → Bool) (r : WO A) : WO A where
  ge := LiftGe S r
  dec x y := inferInstanceAs (Decidable ((S x = true ∧ S y = false) ∨ (S x = S y ∧ r.ge x y)))
  total := liftGe_total S r
  trans h k := liftGe_trans S r h k

theorem lift_tieless (S : A → Bool) (b : Ballot A) {x y : A} (h : LiftGe S b.order x y)
    (k : LiftGe S b.order y x) : x = y :=
  match h, k with
  | .inl ⟨hx, _⟩, .inl ⟨_, hx'⟩ => (bool_ne hx hx').elim
  | .inl ⟨hx, hy⟩, .inr ⟨e, _⟩ => (bool_ne (e.trans hx) hy).elim
  | .inr ⟨e, _⟩, .inl ⟨hy, hx⟩ => (bool_ne hy (e.symm.trans hx)).elim
  | .inr ⟨_, g⟩, .inr ⟨_, g'⟩ => b.tieless g g'

/-- The strict ballot `b` with the members of `S` lifted to the top. -/
def lift (S : A → Bool) (b : Ballot A) : Ballot A where
  order := liftOrder S b.order
  tieless h k := lift_tieless S b h k

/-- A lifted member is strictly above everything not lifted. -/
theorem lift_top {S : A → Bool} {r : WO A} {a t : A} (ha : S a = true) (ht : S t = false) :
    Strict (liftOrder S r) a t :=
  fun h => match h with
    | .inl ⟨ht', _⟩ => bool_ne ht' ht
    | .inr ⟨e, _⟩ => bool_ne (e.trans ha) ht

theorem lift_ge_inside {S : A → Bool} {r : WO A} {x y : A} (e : S x = S y) :
    (liftOrder S r).ge x y ↔ r.ge x y :=
  ⟨fun h => match h with
    | .inl ⟨hx, hy⟩ => (bool_ne (e.symm.trans hx) hy).elim
    | .inr ⟨_, g⟩ => g,
   fun g => Or.inr ⟨e, g⟩⟩

/-- Within one part, the lifted order compares as the old one. -/
theorem lift_strict_inside {S : A → Bool} {r : WO A} {x y : A} (e : S x = S y) :
    Strict (liftOrder S r) x y ↔ Strict r x y :=
  ⟨fun h g => h ((lift_ge_inside e.symm).mpr g), fun h g => h ((lift_ge_inside e.symm).mp g)⟩

/-- The two alternatives `a` and `b`, as a set. -/
def pairSet [DecidableEq A] (a b : A) : A → Bool := fun t => decide (t = a ∨ t = b)

/-- The three alternatives `a`, `b` and `c`, as a set. -/
def tripleSet [DecidableEq A] (a b c : A) : A → Bool := fun t => decide (t = a ∨ t = b ∨ t = c)

section Sets

variable [DecidableEq A]

theorem pairSet_left (a b : A) : pairSet a b a = true := decide_eq_true (Or.inl rfl)

theorem pairSet_right (a b : A) : pairSet a b b = true := decide_eq_true (Or.inr rfl)

theorem pairSet_out {a b t : A} (ha : t ≠ a) (hb : t ≠ b) : pairSet a b t = false :=
  decide_eq_false (fun h => h.elim ha hb)

theorem pairSet_mem {a b t : A} (h : pairSet a b t = true) : t = a ∨ t = b := of_decide_eq_true h

theorem pairSet_swap {a b t : A} (h : pairSet b a t = true) : pairSet a b t = true :=
  decide_eq_true (Or.symm (of_decide_eq_true h))

theorem tripleSet_first (a b c : A) : tripleSet a b c a = true := decide_eq_true (Or.inl rfl)

theorem tripleSet_mem {a b c t : A} (h : tripleSet a b c t = true) : t = a ∨ t = b ∨ t = c :=
  of_decide_eq_true h

theorem pair_sub_triple_ab {a b c t : A} (h : pairSet a b t = true) : tripleSet a b c t = true :=
  decide_eq_true ((of_decide_eq_true h : t = a ∨ t = b).elim Or.inl (fun e => Or.inr (Or.inl e)))

theorem pair_sub_triple_ac {a b c t : A} (h : pairSet a c t = true) : tripleSet a b c t = true :=
  decide_eq_true ((of_decide_eq_true h : t = a ∨ t = c).elim Or.inl (fun e => Or.inr (Or.inr e)))

theorem pair_sub_triple_bc {a b c t : A} (h : pairSet b c t = true) : tripleSet a b c t = true :=
  decide_eq_true ((of_decide_eq_true h : t = b ∨ t = c).elim (fun e => Or.inr (Or.inl e))
    (fun e => Or.inr (Or.inr e)))

end Sets

/-- Where two orders compare `x` and `y` alike, their strict comparisons among `x` and `y` agree. -/
theorem pair_strict_transfer {r r' : WO A} {x y c u : A} (agree : view r x y = view r' x y)
    (hc : c = x ∨ c = y) (hu : u = x ∨ u = y) (k : Strict r c u) : Strict r' c u := by
  rcases hc with rfl | rfl <;> rcases hu with rfl | rfl
  · exact absurd k (wo_irrefl r _)
  · exact (view_gt r' _ _).mp (agree.symm.trans ((view_gt r _ _).mpr k))
  · exact (view_lt r' _ _).mp (agree.symm.trans ((view_lt r _ _).mpr k))
  · exact absurd k (wo_irrefl r _)

/-! ## Strategy-proof is Maskin-monotone -/

theorem update_self [DecidableEq V] (P : V → Ballot A) (v : V) (b : Ballot A) :
    update P v b v = b := if_pos rfl

theorem update_other [DecidableEq V] (P : V → Ballot A) (v : V) (b : Ballot A) {w : V}
    (h : w ≠ v) : update P v b w = P w := if_neg h

/-- A strategy-proof rule is extensional: two uses of strategy-proofness at one voter compare the
two choices both ways on one strict ballot. -/
theorem extensional_of_strategyProof {f : Choice V A} (sp : StrategyProof f) (v₀ : V) :
    Extensional f := fun P Q same =>
  have h1 : ¬ Strict (P v₀).order (f Q) (f P) := sp P Q v₀ (fun w _ => same w)
  have h2 : ¬ Strict (P v₀).order (f P) (f Q) :=
    Eq.subst (motive := fun b : Ballot A => ¬ Strict b.order (f P) (f Q)) (same v₀).symm
      (sp Q P v₀ (fun w _ => (same w).symm))
  (P v₀).tieless (ge_of_not_strict _ h1) (ge_of_not_strict _ h2)

/-- **The agree-off form is the single-update form plus extensionality**, with one voter given. -/
theorem strategyProof_iff_byUpdate [DecidableEq V] (v₀ : V) (f : Choice V A) :
    StrategyProof f ↔ StrategyProofByUpdate f ∧ Extensional f :=
  ⟨fun sp => ⟨fun P v b => sp P (update P v b) v (fun _ h => (update_other P v b h).symm),
      extensional_of_strategyProof sp v₀⟩,
   fun ⟨byUpdate, ext⟩ P Q v agree =>
    Eq.subst (motive := fun x => ¬ Strict (P v).order x (f P))
      (ext (update P v (Q v)) Q (fun w => if e : w = v then
          (congrArg (update P v (Q v)) e).trans ((update_self P v (Q v)).trans (congrArg Q e.symm))
        else (update_other P v (Q v) e).trans (agree w e)))
      (byUpdate P v (Q v))⟩

/-- One voter's change: where `P` and `P'` agree off `v` and what was strictly below the choice `a`
on `v`'s ballot stays strictly below it, the choice stays `a`. -/
theorem one_voter_monotone [DecidableEq A] {f : Choice V A} (sp : StrategyProof f)
    {P P' : V → Ballot A} {v : V} (agree : ∀ w, w ≠ v → P w = P' w) {a : A} (chosen : f P = a)
    (keeps : ∀ t, Strict (P v).order a t → Strict (P' v).order a t) : f P' = a := by
  subst chosen
  cases decEq (f P') (f P) with
  | isTrue same => exact same
  | isFalse differ =>
    exact absurd (keeps (f P') ((P v).strict_of_not_strict (Ne.symm differ) (sp P P' v agree)))
      (sp P' P v (fun w h => (agree w h).symm))

/-- The voters below `k` take their ballot from `P'`, the others from `P`. -/
def hybrid {m : Nat} (P P' : Fin (m + 1) → Ballot A) (k : Nat) : Fin (m + 1) → Ballot A :=
  fun w => if w.val < k then P' w else P w

/-- **A strategy-proof rule is Maskin-monotone**, one voter at a time. -/
theorem monotone_of_strategyProof [DecidableEq A] {m : Nat} {f : Choice (Fin (m + 1)) A}
    (sp : StrategyProof f) : Monotone f := by
  intro P P' a chosen keeps
  have ext := extensional_of_strategyProof sp ⟨0, Nat.zero_lt_succ m⟩
  have step : ∀ k, k ≤ m + 1 → f (hybrid P P' k) = a := by
    intro k
    induction k with
    | zero => exact fun _ => (ext (hybrid P P' 0) P (fun w => if_neg (Nat.not_lt_zero w.val))).trans chosen
    | succ k ih =>
      intro le
      have lt : k < m + 1 := le
      refine one_voter_monotone sp (v := ⟨k, lt⟩) ?_ (ih (Nat.le_of_lt lt)) ?_
      · intro w ne
        show (if w.val < k then P' w else P w) = (if w.val < k + 1 then P' w else P w)
        by_cases below : w.val < k
        · rw [if_pos below, if_pos (Nat.lt_succ_of_lt below)]
        · have notNext : ¬ w.val < k + 1 := fun h =>
            ne (Fin.ext ((Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h)).resolve_left below))
          rw [if_neg below, if_neg notNext]
      · intro t h
        have e1 : hybrid P P' k ⟨k, lt⟩ = P ⟨k, lt⟩ := if_neg (Nat.lt_irrefl k)
        have e2 : hybrid P P' (k + 1) ⟨k, lt⟩ = P' ⟨k, lt⟩ := if_pos (Nat.lt_succ_self k)
        rw [e2]
        rw [e1] at h
        exact keeps _ t h
  exact (ext P' (hybrid P P' (m + 1)) (fun w => (if_pos w.isLt).symm)).trans
    (step (m + 1) (Nat.le_refl _))

/-- **A Maskin-monotone rule is strategy-proof** on strict ballots. A gainful report would lift the
two choices to the top of the liar's sincere ballot; monotonicity from either profile then forces
both choices there. -/
theorem strategyProof_of_monotone [DecidableEq A] [DecidableEq V] {f : Choice V A}
    (mono : Monotone f) : StrategyProof f := by
  intro P Q v agree h
  have ne : f Q ≠ f P := fun e =>
    wo_irrefl _ _ (Eq.subst (motive := fun x => Strict (P v).order x (f P)) e h)
  have fromP : f (update P v (lift (pairSet (f Q) (f P)) (P v))) = f P := by
    refine mono P _ (f P) rfl (fun w t k => ?_)
    by_cases e : w = v
    · rw [e, update_self]
      rw [e] at k
      by_cases t1 : t = f Q
      · rw [t1] at k; exact absurd k (wo_asymm _ h)
      · by_cases t2 : t = f P
        · rw [t2] at k; exact absurd k (wo_irrefl _ _)
        · exact lift_top (pairSet_right _ _) (pairSet_out t1 t2)
    · rw [update_other P v _ e]; exact k
  have fromQ : f (update P v (lift (pairSet (f Q) (f P)) (P v))) = f Q := by
    refine mono Q _ (f Q) rfl (fun w t k => ?_)
    by_cases e : w = v
    · rw [e, update_self]
      rw [e] at k
      by_cases t1 : t = f Q
      · rw [t1] at k; exact absurd k (wo_irrefl _ _)
      · by_cases t2 : t = f P
        · rw [t2]
          exact (lift_strict_inside ((pairSet_left _ _).trans (pairSet_right _ _).symm)).mpr h
        · exact lift_top (pairSet_left _ _) (pairSet_out t1 t2)
    · rw [update_other P v _ e, agree w e]; exact k
  exact ne (fromQ.symm.trans fromP)

/-- **Strategy-proof exactly when Maskin-monotone**, on all strict ballots of a finite electorate. -/
theorem strategyProof_iff_monotone [DecidableEq A] {m : Nat} (f : Choice (Fin (m + 1)) A) :
    StrategyProof f ↔ Monotone f :=
  ⟨monotone_of_strategyProof, strategyProof_of_monotone⟩

/-- **A strategy-proof rule reads ballots only through their pairwise comparisons.** -/
theorem choice_congr_views [DecidableEq A] {m : Nat} {f : Choice (Fin (m + 1)) A}
    (sp : StrategyProof f) {P Q : Fin (m + 1) → Ballot A}
    (same : ∀ v x y, view (P v).order x y = view (Q v).order x y) : f P = f Q :=
  (monotone_of_strategyProof sp P Q (f P) rfl (fun v t k =>
    (view_gt _ _ _).mp ((same v (f P) t).symm.trans ((view_gt _ _ _).mpr k)))).symm

/-! ## Onto strategy-proof rules: unanimity, lifting, restriction -/

/-- An onto strategy-proof rule chooses an alternative every ballot puts on top. -/
theorem unanimous_top [DecidableEq A] {m : Nat} {f : Choice (Fin (m + 1)) A}
    (sp : StrategyProof f) (onto : Onto f) {P : Fin (m + 1) → Ballot A} {a : A}
    (top : ∀ v t, t ≠ a → Strict (P v).order a t) : f P = a :=
  match onto a with
  | ⟨Q, chosen⟩ => monotone_of_strategyProof sp Q P a chosen (fun v t k =>
      if e : t = a then absurd (Eq.subst (motive := fun x => Strict (Q v).order a x) e k)
        (wo_irrefl _ a)
      else top v t e)

/-- **An onto strategy-proof rule never chooses an alternative every voter ranks strictly below
another** (Pareto). -/
theorem pareto_of_onto [DecidableEq A] {m : Nat} {f : Choice (Fin (m + 1)) A}
    (sp : StrategyProof f) (onto : Onto f) {P : Fin (m + 1) → Ballot A} {s t : A}
    (all : ∀ v, Strict (P v).order s t) : f P ≠ t := by
  intro chosen
  have st : s ≠ t := fun e => wo_irrefl _ t
    (Eq.subst (motive := fun x => Strict (P ⟨0, Nat.zero_lt_succ m⟩).order x t) e (all _))
  have toS : f (fun v => lift (pairSet s t) (P v)) = s := unanimous_top sp onto (fun v u ne => by
    by_cases ut : u = t
    · rw [ut]
      exact (lift_strict_inside ((pairSet_left s t).trans (pairSet_right s t).symm)).mpr (all v)
    · exact lift_top (pairSet_left s t) (pairSet_out ne ut))
  have toT : f (fun v => lift (pairSet s t) (P v)) = t :=
    monotone_of_strategyProof sp P (fun v => lift (pairSet s t) (P v)) t chosen (fun v u k => by
      by_cases us : u = s
      · rw [us] at k; exact absurd k (wo_asymm _ (all v))
      · by_cases ut : u = t
        · rw [ut] at k; exact absurd k (wo_irrefl _ _)
        · exact lift_top (pairSet_right s t) (pairSet_out us ut))
  exact st (toS.symm.trans toT)

/-- Once a nonempty set is lifted to the top of every ballot, an onto strategy-proof rule chooses in
it. -/
theorem lands_in [DecidableEq A] {m : Nat} {f : Choice (Fin (m + 1)) A} (sp : StrategyProof f)
    (onto : Onto f) (S : A → Bool) {s : A} (hs : S s = true) (Q : Fin (m + 1) → Ballot A) :
    S (f (fun v => lift S (Q v))) = true :=
  match Bool.eq_false_or_eq_true (S (f (fun v => lift S (Q v)))) with
  | .inl yes => yes
  | .inr no => absurd rfl
      (pareto_of_onto sp onto (P := fun v => lift S (Q v)) (fun _ => lift_top hs no))

/-- Lifting a set that holds the choice keeps the choice. -/
theorem lift_keeps_choice [DecidableEq A] {m : Nat} {f : Choice (Fin (m + 1)) A}
    (sp : StrategyProof f) {S : A → Bool} {Q : Fin (m + 1) → Ballot A} (h : S (f Q) = true) :
    f (fun v => lift S (Q v)) = f Q :=
  monotone_of_strategyProof sp Q (fun v => lift S (Q v)) (f Q) rfl (fun _ u k =>
    match Bool.eq_false_or_eq_true (S u) with
    | .inr out => lift_top h out
    | .inl inn => (lift_strict_inside (h.trans inn.symm)).mpr k)

/-- Lifting a smaller set holding the choice keeps the choice. -/
theorem restrict [DecidableEq A] {m : Nat} {f : Choice (Fin (m + 1)) A} (sp : StrategyProof f)
    {S S' : A → Bool} (sub : ∀ t, S' t = true → S t = true) {Q : Fin (m + 1) → Ballot A} {x : A}
    (hx : S' x = true) (chosen : f (fun v => lift S (Q v)) = x) :
    f (fun v => lift S' (Q v)) = x :=
  monotone_of_strategyProof sp (fun v => lift S (Q v)) (fun v => lift S' (Q v)) x chosen
    (fun _ u k => match Bool.eq_false_or_eq_true (S' u) with
      | .inr out => lift_top hx out
      | .inl inn => (lift_strict_inside (hx.trans inn.symm)).mpr
          ((lift_strict_inside ((sub x hx).trans (sub u inn).symm)).mp k))

/-- With a pair lifted to the top, an onto strategy-proof rule depends only on how each voter
compares the pair. -/
theorem pair_choice_iia [DecidableEq A] {m : Nat} {f : Choice (Fin (m + 1)) A}
    (sp : StrategyProof f) (onto : Onto f) {Q Q' : Fin (m + 1) → Ballot A} {x y : A}
    (agree : ∀ v, view (Q v).order x y = view (Q' v).order x y) :
    f (fun v => lift (pairSet x y) (Q v)) = f (fun v => lift (pairSet x y) (Q' v)) := by
  have lands := lands_in sp onto (pairSet x y) (pairSet_left x y) Q
  refine (monotone_of_strategyProof sp (fun v => lift (pairSet x y) (Q v))
    (fun v => lift (pairSet x y) (Q' v)) _ rfl (fun v u k => ?_)).symm
  cases Bool.eq_false_or_eq_true (pairSet x y u) with
  | inr out => exact lift_top lands out
  | inl inn =>
    exact (lift_strict_inside (lands.trans inn.symm)).mpr
      (pair_strict_transfer (agree v) (pairSet_mem lands) (pairSet_mem inn)
        ((lift_strict_inside (lands.trans inn.symm)).mp k))

/-! ## The induced social order, and Arrow -/

/-- The weak order a choice rule induces at a profile: `a` is at least `b` when `a = b` or the rule
chooses `a` once `a` and `b` are lifted to the top of every ballot. -/
def InducedGe [DecidableEq A] (f : Choice V A) (Q : V → Ballot A) (a b : A) : Prop :=
  a = b ∨ f (fun v => lift (pairSet a b) (Q v)) = a

theorem induced_total [DecidableEq A] {m : Nat} {f : Choice (Fin (m + 1)) A}
    (sp : StrategyProof f) (onto : Onto f) (Q : Fin (m + 1) → Ballot A) (a b : A) :
    InducedGe f Q a b ∨ InducedGe f Q b a :=
  match decEq a b with
  | isTrue e => Or.inl (Or.inl e)
  | isFalse _ =>
    match pairSet_mem (lands_in sp onto (pairSet a b) (pairSet_left a b) Q) with
    | .inl ha => Or.inl (Or.inr ha)
    | .inr hb => Or.inr (Or.inr (restrict sp (S := pairSet a b) (S' := pairSet b a) (Q := Q)
        (fun _ h => pairSet_swap h) (pairSet_left b a) hb))

/-- The induced order is transitive: lift the three alternatives, and restrict to the pair holding
the choice. -/
theorem induced_trans [DecidableEq A] {m : Nat} {f : Choice (Fin (m + 1)) A}
    (sp : StrategyProof f) (onto : Onto f) (Q : Fin (m + 1) → Ballot A) {a b c : A}
    (h : InducedGe f Q a b) (k : InducedGe f Q b c) : InducedGe f Q a c :=
  match h, k with
  | Or.inl e, k => Eq.subst (motive := fun x => InducedGe f Q x c) e.symm k
  | h, Or.inl e => Eq.subst (motive := fun x => InducedGe f Q a x) e h
  | Or.inr hab, Or.inr hbc =>
    match tripleSet_mem (lands_in sp onto (tripleSet a b c) (tripleSet_first a b c) Q) with
    | .inl xa => Or.inr (restrict sp (S := tripleSet a b c) (S' := pairSet a c) (Q := Q)
        (fun _ h => pair_sub_triple_ac h) (pairSet_left a c) xa)
    | .inr (.inl xb) => Eq.subst (motive := fun x => InducedGe f Q x c)
        (hab.symm.trans (restrict sp (S := tripleSet a b c) (S' := pairSet a b) (Q := Q)
          (fun _ h => pair_sub_triple_ab h) (pairSet_right a b) xb)).symm (Or.inr hbc)
    | .inr (.inr xc) => Eq.subst (motive := fun x => InducedGe f Q a x)
        (hbc.symm.trans (restrict sp (S := tripleSet a b c) (S' := pairSet b c) (Q := Q)
          (fun _ h => pair_sub_triple_bc h) (pairSet_right b c) xc)) (Or.inr hab)

/-- The induced weak order at a profile of strict ballots. -/
def induced [DecidableEq A] {m : Nat} {f : Choice (Fin (m + 1)) A} (sp : StrategyProof f)
    (onto : Onto f) (Q : Fin (m + 1) → Ballot A) : WO A where
  ge := InducedGe f Q
  dec a b := inferInstanceAs (Decidable (a = b ∨ f (fun v => lift (pairSet a b) (Q v)) = a))
  total := induced_total sp onto Q
  trans h k := induced_trans sp onto Q h k

/-- A weak order first, the second at its ties. -/
def tiePair (r t : WO A) : Profile Bool A := fun i => cond i t r

/-- The weak order `r` with its ties broken by the strict ballot `tie`, through row WD's `lexRule`. -/
def refine (r : WO A) (tie : Ballot A) : Ballot A where
  order := lexRule (tiePair r tie.order)
  tieless h k := tie.tieless (h.2 k.1) (k.2 h.1)

theorem refine_view (r : WO A) (tie : Ballot A) (x y : A) : view (refine r tie).order x y =
    (if view r x y = .eq then view tie.order x y else view r x y) :=
  lex_view (tiePair r tie.order) x y

/-- Breaking the ties of a strict ballot changes none of its comparisons. -/
theorem refine_views (b tie : Ballot A) (x y : A) :
    view (refine b.order tie).order x y = view b.order x y := by
  rw [refine_view]
  by_cases h : view b.order x y = .eq
  · rw [if_pos h]
    have e := b.eq_of_view_eq h
    subst e
    rw [view_self, view_self]
  · rw [if_neg h]

/-- The welfare rule induced by an onto strategy-proof choice rule on weak orders. -/
def welfare [DecidableEq A] {m : Nat} {f : Choice (Fin (m + 1)) A} (sp : StrategyProof f)
    (onto : Onto f) (tie : Ballot A) : Rule (Fin (m + 1)) A :=
  fun P => induced sp onto (fun v => refine (P v) tie)

/-- The induced welfare rule meets Pareto. -/
theorem welfare_pareto [DecidableEq A] {m : Nat} {f : Choice (Fin (m + 1)) A}
    (sp : StrategyProof f) (onto : Onto f) (tie : Ballot A) : Pareto (welfare sp onto tie) := by
  intro P x y all h
  have allQ : ∀ v, Strict (refine (P v) tie).order x y := fun v g => all v g.1
  cases h with
  | inl e => exact wo_irrefl _ _ (Eq.subst
      (motive := fun u => Strict (refine (P ⟨0, Nat.zero_lt_succ m⟩) tie).order x u) e (allQ _))
  | inr e =>
    exact (pareto_of_onto sp onto (P := fun v => lift (pairSet y x) (refine (P v) tie))
      (s := x) (t := y)
      (fun v => (lift_strict_inside ((pairSet_right y x).trans (pairSet_left y x).symm)).mpr
        (allQ v))) e

/-- The induced welfare rule is independent of irrelevant alternatives. -/
theorem welfare_iia [DecidableEq A] {m : Nat} {f : Choice (Fin (m + 1)) A}
    (sp : StrategyProof f) (onto : Onto f) (tie : Ballot A) : IIA (welfare sp onto tie) := by
  intro P P' x y agree
  have agreeQ : ∀ v, view (refine (P v) tie).order x y = view (refine (P' v) tie).order x y := by
    intro v
    have a : view (P v) x y = view (P' v) x y := agree v
    rw [refine_view, refine_view, a]
  have agreeQ' : ∀ v, view (refine (P v) tie).order y x = view (refine (P' v) tie).order y x := by
    intro v
    rw [view_swap (refine (P v) tie).order x y, view_swap (refine (P' v) tie).order x y, agreeQ v]
  have e1 := pair_choice_iia sp onto (Q := fun v => refine (P v) tie)
    (Q' := fun v => refine (P' v) tie) agreeQ
  have e2 := pair_choice_iia sp onto (Q := fun v => refine (P v) tie)
    (Q' := fun v => refine (P' v) tie) agreeQ'
  exact view_congr ⟨fun h => Or.imp id (fun k => e2.symm.trans k) h,
      fun h => Or.imp id (fun k => e2.trans k) h⟩
    ⟨fun h => Or.imp id (fun k => e1.symm.trans k) h, fun h => Or.imp id (fun k => e1.trans k) h⟩

/-- **Gibbard–Satterthwaite.** Suppose equality of alternatives is decidable and three distinct
alternatives are given. Every onto choice rule on all strict ballots of `Fin (m + 1)` voters that is
strategy-proof in the agree-off-one-voter form (`StrategyProof`) has a dictator. The agree-off form
is the single-update form together with extensionality (`strategyProof_iff_byUpdate`). The proof
calls `ArrowAggregation.arrow` on the induced welfare rule, whose weak ballots are made strict by
`ArrowAggregation.lexRule` with one fixed ballot; a manipulation of a rule without a dictator is not
exhibited. -/
theorem gibbard_satterthwaite [DecidableEq A] (x y z : A) (d : PairwiseDistinct x y z) (m : Nat)
    (f : Choice (Fin (m + 1)) A) (onto : Onto f) (sp : StrategyProof f) : ∃ v, Dictator f v := by
  obtain ⟨P₀, _⟩ := onto x
  let tie := P₀ ⟨0, Nat.zero_lt_succ m⟩
  obtain ⟨v, dictates⟩ := arrow x y z d m (welfare sp onto tie) (welfare_pareto sp onto tie)
    (welfare_iia sp onto tie)
  refine ⟨v, fun Q a h => dictates (fun w => (Q w).order) a (f Q) h (Or.inr ?_)⟩
  exact (pair_choice_iia sp onto (Q := fun w => refine (Q w).order tie) (Q' := Q)
    (fun w => refine_views (Q w) tie (f Q) a)).trans
    (lift_keeps_choice sp (S := pairSet (f Q) a) (Q := Q) (pairSet_left (f Q) a))

/-! ## The range form -/

/-- The members of `S`. -/
abbrev Members (S : A → Bool) : Type := {a : A // S a = true}

/-- An order read through a map. -/
def pullOrder (g : A → B) (r : WO B) : WO A where
  ge a b := r.ge (g a) (g b)
  dec a b := r.dec (g a) (g b)
  total a b := r.total (g a) (g b)
  trans h k := r.trans h k

/-- A strict ballot read on the members of `S`. -/
def restrictBallot (S : A → Bool) (b : Ballot A) : Ballot (Members S) where
  order := pullOrder Subtype.val b.order
  tieless h k := Subtype.ext (b.tieless h k)

/-- Each member of `S` to itself, every other alternative to `s₀`. -/
def retract (S : A → Bool) (s₀ : Members S) (a : A) : Members S :=
  if h : S a = true then ⟨a, h⟩ else s₀

theorem retract_of {S : A → Bool} {s₀ : Members S} {a : A} (h : S a = true) :
    retract S s₀ a = ⟨a, h⟩ := dif_pos h

/-- A strict ballot on the members of `S`, extended to all alternatives: the members of `S` on top in
its order, the others below them, their ties broken by `tie`. -/
def extendBallot (S : A → Bool) (s₀ : Members S) (tie : Ballot A) (b : Ballot (Members S)) :
    Ballot A :=
  lift S (refine (pullOrder (retract S s₀) b.order) tie)

/-- Between members of `S`, the extended ballot is strict where the ballot is. -/
theorem extend_strict {S : A → Bool} {s₀ : Members S} {tie : Ballot A}
    {b : Ballot (Members S)} {x y : A} (hx : S x = true) (hy : S y = true)
    (h : Strict b.order ⟨x, hx⟩ ⟨y, hy⟩) : Strict (extendBallot S s₀ tie b).order x y := by
  show Strict (liftOrder S (refine (pullOrder (retract S s₀) b.order) tie).order) x y
  exact (lift_strict_inside (hx.trans hy.symm)).mpr fun back => h (by
    have k : b.order.ge (retract S s₀ y) (retract S s₀ x) := back.1
    rw [retract_of hx, retract_of hy] at k
    exact k)

/-- A choice rule landing in `S`, read on ballots of the members of `S`. -/
def onRange (S : A → Bool) (s₀ : Members S) (tie : Ballot A) (f : Choice V A)
    (inS : ∀ Q, S (f Q) = true) : Choice V (Members S) :=
  fun P => ⟨f (fun v => extendBallot S s₀ tie (P v)), inS _⟩

theorem onRange_strategyProof {S : A → Bool} {s₀ : Members S} {tie : Ballot A}
    {f : Choice V A} {inS : ∀ Q, S (f Q) = true} (sp : StrategyProof f) :
    StrategyProof (onRange S s₀ tie f inS) :=
  fun P Q v agree h => sp (fun w => extendBallot S s₀ tie (P w))
    (fun w => extendBallot S s₀ tie (Q w)) v
    (fun w ne => congrArg (extendBallot S s₀ tie) (agree w ne)) (extend_strict (inS _) (inS _) h)

/-- At a profile whose choice lies in `S`, reading the ballots on `S` and extending them back keeps
the choice: whatever was strictly below it stays strictly below it. -/
theorem extend_restrict_choice [DecidableEq A] {m : Nat} {S : A → Bool} {s₀ : Members S}
    {tie : Ballot A} {f : Choice (Fin (m + 1)) A} (sp : StrategyProof f)
    (P : Fin (m + 1) → Ballot A) (hP : S (f P) = true) :
    f (fun v => extendBallot S s₀ tie (restrictBallot S (P v))) = f P :=
  monotone_of_strategyProof sp (fun v => lift S (P v)) _ (f P) (lift_keeps_choice sp hP)
    (fun _ t k => match Bool.eq_false_or_eq_true (S t) with
      | .inr out => lift_top hP out
      | .inl inn => extend_strict hP inn ((lift_strict_inside (hP.trans inn.symm)).mp k))

theorem onRange_restrict [DecidableEq A] {m : Nat} {S : A → Bool} {s₀ : Members S}
    {tie : Ballot A} {f : Choice (Fin (m + 1)) A} {inS : ∀ Q, S (f Q) = true}
    (sp : StrategyProof f) (P : Fin (m + 1) → Ballot A) :
    onRange S s₀ tie f inS (fun v => restrictBallot S (P v)) = ⟨f P, inS P⟩ :=
  Subtype.ext (extend_restrict_choice sp P (inS P))

theorem onRange_onto [DecidableEq A] {m : Nat} {S : A → Bool} {s₀ : Members S} {tie : Ballot A}
    {f : Choice (Fin (m + 1)) A} {inS : ∀ Q, S (f Q) = true} (sp : StrategyProof f)
    (range : ∀ a, S a = true → ∃ P, f P = a) : Onto (onRange S s₀ tie f inS) :=
  fun ⟨a, ha⟩ => match range a ha with
    | ⟨P, chosen⟩ => ⟨fun v => restrictBallot S (P v),
        (onRange_restrict (s₀ := s₀) (tie := tie) (inS := inS) sp P).trans (Subtype.ext chosen)⟩

/-- **Gibbard–Satterthwaite, range form.** Suppose equality of alternatives is decidable, and the
range of the choice rule `f` on all strict ballots of `Fin (m + 1)` voters is exactly the decidable
set `S`, which holds three distinct alternatives. If `f` is strategy-proof (agree-off form), some
voter is a dictator on the range: at every profile, no member of `S` is strictly above the choice on
that voter's ballot. The proof calls `gibbard_satterthwaite` on the rule read on ballots of the
members of `S` (`onRange`); `range_two_wall` shows that a range of two escapes. -/
theorem gibbard_satterthwaite_range [DecidableEq A] (S : A → Bool) (x y z : A)
    (hx : S x = true) (hy : S y = true) (hz : S z = true) (d : PairwiseDistinct x y z) (m : Nat)
    (f : Choice (Fin (m + 1)) A) (range : ∀ a, S a = true ↔ ∃ P, f P = a)
    (sp : StrategyProof f) : ∃ v, ∀ P a, S a = true → ¬ Strict (P v).order a (f P) :=
  match (range x).mp hx with
  | ⟨P₀, _⟩ =>
    have inS : ∀ Q, S (f Q) = true := fun Q => (range (f Q)).mpr ⟨Q, rfl⟩
    match gibbard_satterthwaite (⟨x, hx⟩ : Members S) ⟨y, hy⟩ ⟨z, hz⟩
        ⟨fun e => d.1 (congrArg Subtype.val e), fun e => d.2.1 (congrArg Subtype.val e),
          fun e => d.2.2 (congrArg Subtype.val e)⟩ m
        (onRange S ⟨x, hx⟩ (P₀ ⟨0, Nat.zero_lt_succ m⟩) f inS)
        (onRange_onto sp (fun a ha => (range a).mp ha)) (onRange_strategyProof sp) with
    | ⟨v, dict⟩ => ⟨v, fun P a ha h => dict (fun w => restrictBallot S (P w)) ⟨a, ha⟩
        (Eq.subst (motive := fun u => Strict (restrictBallot S (P v)).order ⟨a, ha⟩ u)
          (onRange_restrict (s₀ := ⟨x, hx⟩) (tie := P₀ ⟨0, Nat.zero_lt_succ m⟩) (inS := inS)
            sp P).symm h)⟩

/-! ## The premises are needed: majority between two alternatives -/

/-- The three voters, listed. -/
def voters : List (Fin 3) :=
  [⟨0, Nat.zero_lt_succ 2⟩, ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩, ⟨2, Nat.lt_succ_self 2⟩]

/-- One vote for `x` over `y` where the ballot ranks `x` strictly above `y`. -/
def tally (x y : A) (b : Ballot A) : Nat := if Strict b.order x y then 1 else 0

/-- Majority between `x` and `y`: `x` when at least two of three voters rank it strictly above `y`. -/
def pairChoice (x y : A) : Choice (Fin 3) A :=
  fun P => if 2 ≤ total voters (fun v => tally x y (P v)) then x else y

theorem tally_le_one (x y : A) (b : Ballot A) : tally x y b ≤ 1 := by
  unfold tally
  by_cases h : Strict b.order x y
  · rw [if_pos h]; exact Nat.le_refl 1
  · rw [if_neg h]; exact Nat.zero_le 1

theorem tallies_le {P Q : Fin 3 → Ballot A} {x y : A} {v : Fin 3}
    (agree : ∀ w, w ≠ v → P w = Q w) (at_v : tally x y (P v) ≤ tally x y (Q v)) :
    total voters (fun w => tally x y (P w)) ≤ total voters (fun w => tally x y (Q w)) :=
  total_le voters (fun w _ => match decEq w v with
    | isTrue e => Eq.subst (motive := fun u => tally x y (P u) ≤ tally x y (Q u)) e.symm at_v
    | isFalse ne => Nat.le_of_eq (congrArg (tally x y) (agree w ne)))

/-- A voter who ranks `x` above `y` can only lower the count for `x`, one who does not can only raise
it; either way no report gains. -/
theorem pair_step (b : Ballot A) {x y : A} {T T' : Nat} (hx : Strict b.order x y → T' ≤ T)
    (hy : ¬ Strict b.order x y → T ≤ T') :
    ¬ Strict b.order (if 2 ≤ T' then x else y) (if 2 ≤ T then x else y) := by
  intro h
  by_cases sx : Strict b.order x y
  · by_cases t : 2 ≤ T
    · rw [if_pos t] at h
      by_cases t' : 2 ≤ T'
      · rw [if_pos t'] at h; exact wo_irrefl _ _ h
      · rw [if_neg t'] at h; exact wo_asymm _ sx h
    · have t' : ¬ 2 ≤ T' := fun k => t (Nat.le_trans k (hx sx))
      rw [if_neg t, if_neg t'] at h; exact wo_irrefl _ _ h
  · by_cases t : 2 ≤ T
    · rw [if_pos t, if_pos (Nat.le_trans t (hy sx))] at h; exact wo_irrefl _ _ h
    · rw [if_neg t] at h
      by_cases t' : 2 ≤ T'
      · rw [if_pos t'] at h; exact sx h
      · rw [if_neg t'] at h; exact wo_irrefl _ _ h

/-- **Majority between two fixed alternatives is strategy-proof**, whatever the alternatives. -/
theorem pairChoice_strategyProof (x y : A) : StrategyProof (pairChoice x y) := by
  intro P Q v agree
  exact pair_step (P v)
    (fun sx => tallies_le (fun w h => (agree w h).symm)
      (Nat.le_trans (tally_le_one x y (Q v)) (Nat.le_of_eq (if_pos sx).symm)))
    (fun nx => tallies_le agree (Nat.le_trans (Nat.le_of_eq (if_neg nx)) (Nat.zero_le _)))

/-- Higher natural scores rank first; distinct alternatives get distinct scores. -/
def scoreBallot (s : A → Nat) (inj : ∀ x y, s x = s y → x = y) : Ballot A where
  order := ranked s
  tieless h k := inj _ _ (Nat.le_antisymm k h)

def tf : Ballot Bool := scoreBallot (fun t => cond t 1 0) (fun a b h => by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide))

def ft : Ballot Bool := scoreBallot (fun t => cond t 0 1) (fun a b h => by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide))

/-- Voter `k` ranks `true` first, the others `false`. -/
def oneTrue (k : Nat) : Fin 3 → Ballot Bool := fun w => if w.val = k then tf else ft

theorem oneTrue_outcome : ∀ k, k < 3 → pairChoice true false (oneTrue k) = false
  | 0, _ => by decide
  | 1, _ => by decide
  | 2, _ => by decide
  | k + 3, lt => absurd lt (Nat.not_lt_of_le (Nat.le_add_left 3 k))

/-- **Two alternatives escape**: on `Bool`, majority is onto, strategy-proof and has no dictator. -/
theorem two_outcomes_wall : Onto (pairChoice true false) ∧ StrategyProof (pairChoice true false) ∧
    ∀ v, ¬ Dictator (pairChoice true false) v :=
  ⟨fun a => match a with
    | true => ⟨fun _ => tf, by decide⟩
    | false => ⟨fun _ => ft, by decide⟩,
   pairChoice_strategyProof true false,
   fun v dict => dict (oneTrue v.val) true (by
      have e1 : pairChoice true false (oneTrue v.val) = false := oneTrue_outcome v.val v.isLt
      have e2 : oneTrue v.val v = tf := if_pos rfl
      rw [e1, e2]
      decide)⟩

/-- The ballot `c` above `a` above `b`. -/
def cab : Ballot Place := scoreBallot (scores 1 0 2) (fun p q h => by
  cases p <;> cases q <;> first | rfl | exact absurd h (by decide))

theorem pairChoice_cases (x y : A) (P : Fin 3 → Ballot A) :
    pairChoice x y P = x ∨ pairChoice x y P = y :=
  match Nat.decLe 2 (total voters (fun w => tally x y (P w))) with
  | isTrue t => Or.inl (if_pos t)
  | isFalse t => Or.inr (if_neg t)

/-- The ballot `a` above `b` above `c`. -/
def ballotABC : Ballot Place := scoreBallot (scores 2 1 0) (fun p q h => by
  cases p <;> cases q <;> first | rfl | exact absurd h (by decide))

/-- The ballot `b` above `a` above `c`. -/
def ballotBAC : Ballot Place := scoreBallot (scores 1 2 0) (fun p q h => by
  cases p <;> cases q <;> first | rfl | exact absurd h (by decide))

/-- Voter `k` ranks `a` above `b`, the others `b` above `a`. -/
def oneA (k : Nat) : Fin 3 → Ballot Place := fun w => if w.val = k then ballotABC else ballotBAC

theorem oneA_outcome : ∀ k, k < 3 → pairChoice Place.a Place.b (oneA k) = Place.b
  | 0, _ => by decide
  | 1, _ => by decide
  | 2, _ => by decide
  | k + 3, lt => absurd lt (Nat.not_lt_of_le (Nat.le_add_left 3 k))

/-- **A range of two escapes**: on three alternatives, majority between `a` and `b` is
strategy-proof, its range is exactly the decidable set `pairSet a b` (so it never chooses `c`), and
no voter dictates on that range: each voter, at some profile, ranks a member of it strictly above the
choice (so, a fortiori, no voter is a `Dictator`). Every premise of `gibbard_satterthwaite_range` at
`S = pairSet a b` holds except three distinct members of `S`, and its conclusion fails: a range
holding three alternatives gives a dictator on it, a range of two need not. -/
theorem range_two_wall : StrategyProof (pairChoice Place.a Place.b) ∧
    (∀ u, pairSet Place.a Place.b u = true ↔ ∃ P, pairChoice Place.a Place.b P = u) ∧
    ∀ v, ∃ P u, pairSet Place.a Place.b u = true ∧
      Strict (P v).order u (pairChoice Place.a Place.b P) :=
  ⟨pairChoice_strategyProof _ _,
   fun u => ⟨fun h => (pairSet_mem h).elim
      (fun e => ⟨fun _ => ballotABC,
        (by decide : pairChoice Place.a Place.b (fun _ => ballotABC) = Place.a).trans e.symm⟩)
      (fun e => ⟨fun _ => ballotBAC,
        (by decide : pairChoice Place.a Place.b (fun _ => ballotBAC) = Place.b).trans e.symm⟩),
    fun ⟨P, h⟩ => (pairChoice_cases _ _ P).elim
      (fun e => Eq.subst (motive := fun t => pairSet Place.a Place.b t = true) (e.symm.trans h)
        (pairSet_left _ _))
      (fun e => Eq.subst (motive := fun t => pairSet Place.a Place.b t = true) (e.symm.trans h)
        (pairSet_right _ _))⟩,
   fun v => ⟨oneA v.val, Place.a, pairSet_left _ _, by
      have e1 : pairChoice Place.a Place.b (oneA v.val) = Place.b := oneA_outcome v.val v.isLt
      have e2 : oneA v.val v = ballotABC := if_pos rfl
      rw [e1, e2]
      decide⟩⟩

/-! ## A lottery over who decides -/

/-- A strict ballot with its top named. -/
structure TopBallot (A : Type) where
  ballot : Ballot A
  top : A
  is_top : ∀ t, ballot.order.ge top t

/-- The voters of `Fin (m + 1)`, listed (`Becoming.finBelow`). -/
def everyone (m : Nat) : List (Fin (m + 1)) := finBelow (m + 1) (m + 1) (Nat.le_refl _)

/-- The number of voters whose top lies in `U`: the mass a uniform draw of one voter, taking their
top, puts on `U`, in units of one voter. -/
def rdMass (m : Nat) (P : Fin (m + 1) → TopBallot A) (U : A → Bool) : Nat :=
  total (everyone m) (fun w => if U (P w).top then 1 else 0)

/-- The alternatives at least `c` on the ballot `b`. -/
def upper (b : Ballot A) (c : A) : A → Bool := fun a => decide (b.order.ge a c)

theorem indicator_le_one (u : Bool) : (if u = true then 1 else 0) ≤ 1 :=
  match u with
  | true => Nat.le_refl 1
  | false => Nat.zero_le 1

theorem indicator_eq_one {u : Bool} (h : u = true) : (if u = true then 1 else 0) = 1 := if_pos h

/-- **No voter gains, in stochastic dominance, by misreporting to the random dictatorship**: on every
upper set of voter `i`'s sincere ballot, the mass after `i`'s report is at most the mass before. -/
theorem randomDictatorship_sd_strategyProof {m : Nat} (P Q : Fin (m + 1) → TopBallot A)
    (i : Fin (m + 1)) (agree : ∀ w, w ≠ i → P w = Q w) (c : A) :
    rdMass m Q (upper (P i).ballot c) ≤ rdMass m P (upper (P i).ballot c) :=
  total_le (everyone m) (fun w _ => match decEq w i with
    | isTrue e => Eq.subst (motive := fun u =>
          (if upper (P i).ballot c (Q u).top = true then 1 else 0) ≤
          (if upper (P i).ballot c (P u).top = true then 1 else 0)) e.symm
        (Nat.le_trans (indicator_le_one _)
          (Nat.le_of_eq (indicator_eq_one (decide_eq_true ((P i).is_top c))).symm))
    | isFalse ne => Nat.le_of_eq (congrArg
        (fun T : TopBallot A => if upper (P i).ballot c T.top = true then 1 else 0)
        (agree w ne).symm))

/-- Unanimous tops get the whole mass. -/
theorem randomDictatorship_unanimous [DecidableEq A] {m : Nat} (P : Fin (m + 1) → TopBallot A)
    {a : A} (all : ∀ w, (P w).top = a) : rdMass m P (fun t => decide (t = a)) = m + 1 :=
  (total_congr (p := fun w => if decide ((P w).top = a) = true then 1 else 0) (q := fun _ => 1)
    (fun w => indicator_eq_one (decide_eq_true (all w))) (everyone m)).trans
    ((total_ones (everyone m)).trans (length_finBelow (m + 1) (m + 1) (Nat.le_refl _)))

/-- Two voters with different tops leave no alternative the whole mass: the lottery has no dictator. -/
theorem randomDictatorship_shared [DecidableEq A] {m : Nat} (P : Fin (m + 1) → TopBallot A)
    {w₁ w₂ : Fin (m + 1)} (differ : (P w₁).top ≠ (P w₂).top) (a : A) :
    rdMass m P (fun t => decide (t = a)) < m + 1 := by
  have outside : ∃ w, (P w).top ≠ a := match decEq (P w₁).top a with
    | isTrue e => ⟨w₂, fun e' => differ (e.trans e'.symm)⟩
    | isFalse ne => ⟨w₁, ne⟩
  obtain ⟨w, ne⟩ := outside
  have lt := total_lt_of_mem (f := fun w => if decide ((P w).top = a) = true then 1 else 0)
    (g := fun _ => 1) (mem_finBelow w (m + 1) (Nat.le_refl _) w.isLt)
    (Nat.lt_of_le_of_lt (Nat.le_of_eq (if_neg (fun h => ne (of_decide_eq_true h)))) Nat.zero_lt_one)
    (fun b _ => indicator_le_one _)
  exact Nat.lt_of_lt_of_le lt (Nat.le_of_eq ((total_ones _).trans
    (length_finBelow (m + 1) (m + 1) (Nat.le_refl _))))

/-- A strict ballot on the three places with the given place on top. -/
def topAt : Place → TopBallot Place
  | .a => ⟨ballotABC, .a, fun t => by cases t <;> decide⟩
  | .b => ⟨ballotBAC, .b, fun t => by cases t <;> decide⟩
  | .c => ⟨cab, .c, fun t => by cases t <;> decide⟩

theorem topAt_top : ∀ p, (topAt p).top = p
  | .a => rfl
  | .b => rfl
  | .c => rfl

/-- **The lottery over who decides escapes the theorem**, at three voters and three alternatives:
every alternative gets the whole mass at some profile, some profile leaves no alternative the whole
mass (no voter's top is certain), and no voter gains in stochastic dominance by misreporting. -/
theorem randomDictatorship_wall :
    (∀ p : Place, ∃ P : Fin 3 → TopBallot Place, rdMass 2 P (fun t => decide (t = p)) = 3) ∧
    (∃ P : Fin 3 → TopBallot Place, ∀ p, rdMass 2 P (fun t => decide (t = p)) < 3) ∧
    ∀ (P Q : Fin 3 → TopBallot Place) (i : Fin 3), (∀ w, w ≠ i → P w = Q w) → ∀ q,
      rdMass 2 Q (upper (P i).ballot q) ≤ rdMass 2 P (upper (P i).ballot q) :=
  ⟨fun p => ⟨fun _ => topAt p, randomDictatorship_unanimous _ (fun _ => topAt_top p)⟩,
   ⟨fun w => if w.val = 0 then topAt .a else topAt .b, fun p =>
      randomDictatorship_shared _ (w₁ := ⟨0, Nat.zero_lt_succ 2⟩)
        (w₂ := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩) (by decide) p⟩,
   fun P Q i agree q => randomDictatorship_sd_strategyProof P Q i agree q⟩

/-! ## A restricted domain: the median of reported set points -/

section Median

open Becoming.Optimum Becoming.CoreHelpers

variable {C : Type}

theorem natMax_of_le {a b : Nat} (h : a ≤ b) : natMax a b = b := if_pos h

theorem natMax_of_ge {a b : Nat} (h : b ≤ a) : natMax a b = a :=
  match Nat.decLe a b with
  | isTrue k => (if_pos k).trans (Nat.le_antisymm h k)
  | isFalse k => if_neg k

theorem natMin_swap (a b : Nat) : natMin a b = natMin b a :=
  match Nat.le_total a b with
  | .inl h => (natMin_eq_left h).trans (natMin_eq_right h).symm
  | .inr h => (natMin_eq_right h).trans (natMin_eq_left h).symm

/-- The median of three numbers. -/
def med3 (a b c : Nat) : Nat := natMax (natMin a b) (natMin (natMax a b) c)

/-- For `x ≤ y ≤ z`, the median of the three in every order is `y`. -/
theorem med3_mid {x y z : Nat} (xy : x ≤ y) (yz : y ≤ z) :
    med3 x y z = y ∧ med3 x z y = y ∧ med3 y x z = y ∧ med3 y z x = y ∧ med3 z x y = y ∧
      med3 z y x = y := by
  have xz := Nat.le_trans xy yz
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show natMax (natMin x y) (natMin (natMax x y) z) = y
    rw [natMin_eq_left xy, natMax_of_le xy, natMin_eq_left yz, natMax_of_le xy]
  · show natMax (natMin x z) (natMin (natMax x z) y) = y
    rw [natMin_eq_left xz, natMax_of_le xz, natMin_eq_right yz, natMax_of_le xy]
  · show natMax (natMin y x) (natMin (natMax y x) z) = y
    rw [natMin_eq_right xy, natMax_of_ge xy, natMin_eq_left yz, natMax_of_le xy]
  · show natMax (natMin y z) (natMin (natMax y z) x) = y
    rw [natMin_eq_left yz, natMax_of_le yz, natMin_eq_right xz, natMax_of_ge xy]
  · show natMax (natMin z x) (natMin (natMax z x) y) = y
    rw [natMin_eq_right xz, natMax_of_ge xz, natMin_eq_right yz, natMax_of_le xy]
  · show natMax (natMin z y) (natMin (natMax z y) x) = y
    rw [natMin_eq_right yz, natMax_of_ge yz, natMin_eq_right xz, natMax_of_ge xy]

theorem med3_swap12 (a b c : Nat) : med3 a b c = med3 b a c := by
  show natMax (natMin a b) (natMin (natMax a b) c) = natMax (natMin b a) (natMin (natMax b a) c)
  rw [natMin_swap a b, natMax_comm a b]

theorem med3_swap23 (a b c : Nat) : med3 a b c = med3 a c b :=
  match Nat.le_total a b, Nat.le_total b c, Nat.le_total a c with
  | .inl ab, .inl bc, _ => (med3_mid ab bc).1.trans (med3_mid ab bc).2.1.symm
  | .inl _, .inr cb, .inl ac => (med3_mid ac cb).2.1.trans (med3_mid ac cb).1.symm
  | .inl ab, .inr _, .inr ca => (med3_mid ca ab).2.2.2.1.trans (med3_mid ca ab).2.2.1.symm
  | .inr ba, .inl _, .inl ac => (med3_mid ba ac).2.2.1.trans (med3_mid ba ac).2.2.2.1.symm
  | .inr _, .inl bc, .inr ca => (med3_mid bc ca).2.2.2.2.1.trans (med3_mid bc ca).2.2.2.2.2.symm
  | .inr ba, .inr cb, _ => (med3_mid cb ba).2.2.2.2.2.trans (med3_mid cb ba).2.2.2.2.1.symm

/-- `p` held within `lo` and `hi`. -/
def clamp (p lo hi : Nat) : Nat := natMax lo (natMin hi p)

/-- **The clamped point lies between the point and every clamped report**: for `lo ≤ hi`, clamping
`p` gives a level between `p` and the clamp of any `p'`. -/
theorem clamp_between {lo hi : Nat} (h : lo ≤ hi) (p p' : Nat) :
    Regulation.Between p (clamp p' lo hi) (clamp p lo hi) :=
  have xlo : lo ≤ clamp p' lo hi := le_natMax_left lo _
  have xhi : clamp p' lo hi ≤ hi := natMax_le h (natMin_le_left hi p')
  ⟨fun px => ⟨Nat.le_trans (Nat.le_of_eq (natMin_eq_right (Nat.le_trans px xhi)).symm)
      (le_natMax_right lo _), natMax_le xlo (Nat.le_trans (natMin_le_right hi p) px)⟩,
   fun xp => ⟨Nat.le_trans (le_natMin xhi xp) (le_natMax_right lo _),
      natMax_le (Nat.le_trans xlo xp) (natMin_le_right hi p)⟩⟩

def p0 : Fin 3 := ⟨0, Nat.zero_lt_succ 2⟩
def p1 : Fin 3 := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩
def p2 : Fin 3 := ⟨2, Nat.lt_succ_self 2⟩

/-- The median of the three voters' reports at each condition. -/
def medianAt (s : Fin 3 → C → Nat) : C → Nat := fun c => med3 (s p0 c) (s p1 c) (s p2 c)

theorem min_le_max (a b : Nat) : natMin a b ≤ natMax a b :=
  Nat.le_trans (natMin_le_left a b) (le_natMax_left a b)

theorem fin3_ne {a b : Fin 3} (h : a.val ≠ b.val) : a ≠ b := fun e => h (congrArg Fin.val e)

/-- At each condition, the median of the sincere reports lies between the voter's set point and the
median after the voter's report. -/
theorem median_between (s s' : Fin 3 → C → Nat) :
    ∀ v : Fin 3, (∀ w, w ≠ v → ∀ c, s w c = s' w c) → ∀ c,
      Regulation.Between (s v c) (medianAt s' c) (medianAt s c)
  | ⟨0, _⟩, agree, c => by
    have e1 : s' p1 c = s p1 c := (agree p1 (fin3_ne (by decide : (1 : Nat) ≠ 0)) c).symm
    have e2 : s' p2 c = s p2 c := (agree p2 (fin3_ne (by decide : (2 : Nat) ≠ 0)) c).symm
    have hs : medianAt s c = clamp (s p0 c) (natMin (s p1 c) (s p2 c)) (natMax (s p1 c) (s p2 c)) :=
      (med3_swap12 _ _ _).trans (med3_swap23 _ _ _)
    have hs' : medianAt s' c =
        clamp (s' p0 c) (natMin (s p1 c) (s p2 c)) (natMax (s p1 c) (s p2 c)) := by
      rw [← e1, ← e2]; exact (med3_swap12 _ _ _).trans (med3_swap23 _ _ _)
    rw [hs, hs']
    exact clamp_between (min_le_max _ _) (s p0 c) (s' p0 c)
  | ⟨1, _⟩, agree, c => by
    have e0 : s' p0 c = s p0 c := (agree p0 (fin3_ne (by decide : (0 : Nat) ≠ 1)) c).symm
    have e2 : s' p2 c = s p2 c := (agree p2 (fin3_ne (by decide : (2 : Nat) ≠ 1)) c).symm
    have hs : medianAt s c = clamp (s p1 c) (natMin (s p0 c) (s p2 c)) (natMax (s p0 c) (s p2 c)) :=
      med3_swap23 _ _ _
    have hs' : medianAt s' c =
        clamp (s' p1 c) (natMin (s p0 c) (s p2 c)) (natMax (s p0 c) (s p2 c)) := by
      rw [← e0, ← e2]; exact med3_swap23 _ _ _
    rw [hs, hs']
    exact clamp_between (min_le_max _ _) (s p1 c) (s' p1 c)
  | ⟨2, _⟩, agree, c => by
    have e0 : s' p0 c = s p0 c := (agree p0 (fin3_ne (by decide : (0 : Nat) ≠ 2)) c).symm
    have e1 : s' p1 c = s p1 c := (agree p1 (fin3_ne (by decide : (1 : Nat) ≠ 2)) c).symm
    have hs' : medianAt s' c =
        clamp (s' p2 c) (natMin (s p0 c) (s p1 c)) (natMax (s p0 c) (s p1 c)) := by
      show med3 (s' p0 c) (s' p1 c) (s' p2 c) = _
      rw [e0, e1]; rfl
    rw [hs']
    exact clamp_between (min_le_max _ _) (s p2 c) (s' p2 c)
  | ⟨k + 3, lt⟩, _, _ => absurd lt (Nat.not_lt_of_le (Nat.le_add_left 3 k))

/-- **The median of reported set points: no report brings the outcome nearer.** For three voters
reporting set points on a family of conditions, a report by voter `v` either leaves the median
unchanged on the family, or the sincere median is nearer `v`'s set point than the median after the
report (`Optimum.Nearer`). -/
theorem median_nearer (ds : List C) (s s' : Fin 3 → C → Nat) (v : Fin 3)
    (agree : ∀ w, w ≠ v → ∀ c, s w c = s' w c) :
    (∀ c, c ∈ ds → medianAt s' c = medianAt s c) ∨ Nearer ds (s v) (medianAt s) (medianAt s') :=
  match Decided.exists_mem (l := ds) (P := fun c => medianAt s' c ≠ medianAt s c)
      (fun c _ => match Nat.decEq (medianAt s' c) (medianAt s c) with
        | isTrue e => .inr (fun ne => ne e)
        | isFalse ne => .inl ne) with
  | .inl ⟨c, mc, ne⟩ =>
    have bt := median_between s s' v agree c
    .inr ⟨fun c _ => median_between s s' v agree c, c, mc,
      bt.gap_falls (fun mx => Nat.lt_of_le_of_ne (bt.1 (Nat.le_of_lt mx)).2 (fun e => ne e.symm))
        (fun xm => Nat.lt_of_le_of_ne (bt.2 (Nat.le_of_lt xm)).1 ne)
        (fun e => ne (e.trans (bt.stays e).symm))⟩
  | .inr absent => .inl (fun c mc => match Nat.decEq (medianAt s' c) (medianAt s c) with
    | isTrue e => e
    | isFalse ne => absurd ⟨c, mc, ne⟩ absent)

/-- **The median is strategy-proof for every order nearing the voter's set point**: a report that
changes the outcome on the family leaves an outcome every such order ranks below the sincere one. -/
theorem median_strategyProof (ds : List C) (s s' : Fin 3 → C → Nat) (v : Fin 3)
    (agree : ∀ w, w ≠ v → ∀ c, s w c = s' w c) :
    (∀ c, c ∈ ds → medianAt s' c = medianAt s c) ∨
      ∀ better, Nearing ds (s v) better → better (medianAt s) (medianAt s') :=
  (median_nearer ds s s' v agree).imp id (fun nearer _ nearing => nearing _ _ nearer)

/-- Three equal reports give that report: the median rule is onto. -/
theorem median_unanimous (o : C → Nat) (c : C) : medianAt (fun _ => o) c = o c :=
  (med3_mid (Nat.le_refl (o c)) (Nat.le_refl (o c))).1

/-- No voter dictates the median: each is outvoted at some profile, at every condition. -/
theorem median_outvoted : ∀ v : Fin 3, ∃ s : Fin 3 → C → Nat, ∀ c, medianAt s c ≠ s v c
  | ⟨0, _⟩ => ⟨fun w _ => if w.val = 0 then 0 else 1, fun _ => (by decide : med3 0 1 1 ≠ 0)⟩
  | ⟨1, _⟩ => ⟨fun w _ => if w.val = 1 then 0 else 1, fun _ => (by decide : med3 1 0 1 ≠ 0)⟩
  | ⟨2, _⟩ => ⟨fun w _ => if w.val = 2 then 0 else 1, fun _ => (by decide : med3 1 1 0 ≠ 0)⟩
  | ⟨k + 3, lt⟩ => absurd lt (Nat.not_lt_of_le (Nat.le_add_left 3 k))

/-- Outcomes on a line read by a voter at `p`: the nearer `p`, the higher. -/
def nearOrder (p : Nat) : WO Nat where
  ge a b := gap a p ≤ gap b p
  dec a b := Nat.decLe (gap a p) (gap b p)
  total a b := Nat.le_total (gap a p) (gap b p)
  trans h k := Nat.le_trans h k

/-- The median of three reported points. -/
def median3 (s : Fin 3 → Nat) : Nat := med3 (s p0) (s p1) (s p2)

/-- **The median of three reported points on a line is strategy-proof for preferences by distance**,
in the sense `StrategyProofOn nearOrder` (the definition `StrategyProof` reads on strict ballots): no
report brings the outcome strictly nearer the voter's own point. It is the one-condition case of
`median_between`, through `Regulation.Between.gap_le`. -/
theorem median_strategyProofOn : StrategyProofOn nearOrder median3 :=
  fun P Q v agree nearer => nearer (Regulation.Between.gap_le
    (median_between (fun w (_ : Unit) => P w) (fun w _ => Q w) v (fun w ne _ => agree w ne) ()))

end Median

end Becoming.StrategyProof
