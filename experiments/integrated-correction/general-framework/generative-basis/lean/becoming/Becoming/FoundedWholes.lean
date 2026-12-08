import Becoming.WhatLasts
import Becoming.RevisionPlans

/-!
# What changes when separately renewing parts come to live as one?

Fix the labels and their condition families. On the earlier window each listed fibre is closed
under feeding and uses a balanced family. On the later window its present residents give less than
they take on every step. On both windows initial stock is strictly below final stock plus window
length. The stock can increase. The windows are positive and may have a gap in between.

* For a previously closed region whose membership admits double-negation elimination,
  `fedClosedAt_next_iff` characterizes closure at the next step. At a witnessed crossing, deciding
  the old present-gift yields a newly required condition or a newly present positive gift, or both.
* `oneOn_iff_crosses` grows a distinct list of reached labels using supplied crossings and label
  equality. For feeding, each inhabited proper side must receive from its listed complement.
  Lifting image paths between all named members requires reach between equal-label members
  in the ambient relation (`closure_reflects_iff`).
* Accumulated balance gives the two budget equivalences. A shortage against all family uptake
  forces a gross gift. A shortage against resident uptake forces outsiders' gifts, summed over the
  window, to exceed their withdrawals summed over the same window (`Flow.DependsAcross.net_import`). Active family use identifies an outside feeder.
  In the earlier interval each part has a step of own cover. A positive amount charged to an
  additional named family can verify resident shortage (`dependsAcross_of_export`).
* At two labels, dependence across and roster closure suffice. For larger sides, net imports on
  families required inside supply the additional crossings (`liveAsOne_of_short_sides`).
  `across_loop` finds a cycle upstream of each listed label, with feeding dates anywhere in
  the interval. On a roster feeding-closed throughout the stretch, dependence across on every contained window supplies predecessors both through
  the members and in the summed flow on the fixed roster (`across_predecessorsWithin_wholes`).
  `FiniteCycles.returns_in_time` then reaches each late label from a loop. Consecutive
  feedings can use different members at an intermediate label.
* `Flow.FoundedAcross.handover` locates the loss of resident cover and the onset of positive
  outside giving. They may occur on different steps.
-/

namespace Becoming

open FiniteCycles

local instance instDecidableMemFoundedWholes [DecidableEq α] (a : α) (xs : List α) : Decidable (a ∈ xs) := decideMem a xs

variable {F C D : Type} {L : Flow F C} {W : Web F C} {q : F → D}

/-- A region contains every giver feeding one of its members at this step. -/
abbrev Flow.FedClosedAt (L : Flow F C) (W : Web F C) (P : F → Prop) (t : Nat) : Prop :=
  ClosedUnder (fun f g => L.FedBy W (f, t) (g, t)) P

/-- The formation is present and gives a positive amount to the condition at the step. -/
def Flow.GivesAt (L : Flow F C) (g : F) (c : C) (t : Nat) : Prop :=
  g ∈ L.present t ∧ 0 < L.give t g c

/-- What the present members labelled d give to the condition family at this step. -/
def Flow.givenBy [DecidableEq D] (L : Flow F C) (q : F → D) (d : D)
    (cs : List C) (t : Nat) : Nat :=
  total (L.present t) fun f => if q f = d then total cs (L.give t f) else 0

/-- What present formations with labels other than d give to the family at this step. -/
def Flow.givenAcross [DecidableEq D] (L : Flow F C) (q : F → D) (d : D)
    (cs : List C) (t : Nat) : Nat :=
  total (L.present t) fun f => if q f = d then 0 else total cs (L.give t f)

/-- What the present members labelled d take from the family at this step. -/
def Flow.takenOwn [DecidableEq D] (L : Flow F C) (q : F → D) (d : D)
    (cs : List C) (t : Nat) : Nat :=
  total (L.present t) fun f => if q f = d then total cs (L.take t f) else 0

/-- What present formations with labels other than d take from the family at this step. -/
def Flow.takenAcross [DecidableEq D] (L : Flow F C) (q : F → D) (d : D)
    (cs : List C) (t : Nat) : Nat :=
  total (L.present t) fun f => if q f = d then 0 else total cs (L.take t f)

/-- A finite matrix total splits by the row label after exchanging the order of summation. -/
private theorem splitAmount [DecidableEq D] (q : F → D) (d : D) (xs : List F) (cs : List C)
    (v : F → C → Nat) : total cs (fun c => total xs (fun x => v x c)) =
      total xs (fun x => if q x = d then total cs (v x) else 0) +
      total xs (fun x => if q x = d then 0 else total cs (v x)) :=
  (total_swap v cs xs).symm.trans
    ((total_congr_on fun x _ => split_by (p := q x = d) (total cs (v x))).trans
      ((total_add _ _ xs).trans (Nat.add_comm _ _)))

/-- At any step, resident and outside gifts sum to replenishment, and resident and outside takes
sum to uptake, counting each list entry. -/
theorem FoundedWholes.amounts_by_part [DecidableEq D] (d : D) (cs : List C) (t : Nat) :
    L.replenishment cs t = L.givenBy q d cs t + L.givenAcross q d cs t ∧
    L.uptake cs t = L.takenOwn q d cs t + L.takenAcross q d cs t := by
  exact ⟨splitAmount _ _ _ _ _, splitAmount _ _ _ _ _⟩

/-- The directed image from recipient label to giver label of feedings at the admitted steps. -/
abbrev Flow.PartFedByOn (L : Flow F C) (W : Web F C) (q : F → D)
    (I : Nat → Prop) : D → D → Prop :=
  «像» q (fun f g => ∃ t, I t ∧ L.FedBy W (f, t) (g, t))

open FoundedWholes

/-- An inhabited list included by membership in the roster, with a listed label outside it. -/
abbrev FoundedWholes.Side (ws side : List D) : Prop :=
  (∀ d, d ∈ side → d ∈ ws) ∧ (∃ d, d ∈ side) ∧ ∃ e, e ∈ ws ∧ ¬ e ∈ side

/-- Every ordered pair of listed labels is connected by directed closure within the list. -/
abbrev FoundedWholes.OneOn (ws : List D) (R : D → D → Prop) : Prop :=
  ∀ d, d ∈ ws → ∀ e, e ∈ ws → «所闭» (StepIn ws R) d e

/-- Each family condition has an active resident requirer, and a present active resident takes from
the family. These witnesses may differ across times and conditions. -/
def Flow.UsedBy (L : Flow F C) (W : Web F C) (q : F → D) (d : D)
    (cs : List C) (t : Nat) : Prop :=
  (∀ c, c ∈ cs → ∃ f, q f = d ∧ W.active t f ∧ W.requires t f c) ∧
  ∃ f, q f = d ∧ W.active t f ∧ f ∈ L.present t ∧ 0 < total cs (L.take t f)

/-- Throughout the interval the family balances, residents use it and their uptake exceeds their
giving. Initial stock is below final stock plus the number of steps. -/
structure Flow.DependsAcross [DecidableEq D] (L : Flow F C) (W : Web F C) (q : F → D)
    (d : D) (cs : List C) (T n : Nat) : Prop where
  used : ∀ t, t ∈ steps T n → L.UsedBy W q d cs t
  balances : ∀ t, t ∈ steps T n → L.BalancesOn W cs t
  short : ∀ t, t ∈ steps T n → L.givenBy q d cs t < L.takenOwn q d cs t
  beyond : W.stock cs T < W.stock cs (T + n) + n

/-- Each listed fibre is separately closed at every step, uses a balanced family, and has a stock
decline smaller than the interval length. -/
structure Flow.LastsApart (L : Flow F C) (W : Web F C) (q : F → D)
    (ws : List D) (own : D → List C) (T n : Nat) : Prop where
  closed : ∀ d, d ∈ ws → ∀ t, t ∈ steps T n → L.FedClosedAt W (fun f => q f = d) t
  used : ∀ d, d ∈ ws → ∀ t, t ∈ steps T n → L.UsedBy W q d (own d) t
  balances : ∀ d, d ∈ ws → ∀ t, t ∈ steps T n → L.BalancesOn W (own d) t
  beyond : ∀ d, d ∈ ws → W.stock (own d) T < W.stock (own d) (T + n) + n

/-- An inhabited roster is closed under feeding, each part depends across, and every listed label
reaches every other using listed edges from this interval. -/
structure Flow.LiveAsOne [DecidableEq D] (L : Flow F C) (W : Web F C) (q : F → D)
    (ws : List D) (own : D → List C) (T n : Nat) : Prop where
  inhabited : ∃ d, d ∈ ws
  closed : ∀ t, t ∈ steps T n → L.FedClosedAt W (fun f => q f ∈ ws) t
  across : ∀ d, d ∈ ws → L.DependsAcross W q d (own d) T n
  one : OneOn ws (L.PartFedByOn W q (fun t => t ∈ steps T n))

/-- Separate closure and active use on an earlier interval followed by living as one on a later
interval. The earlier end may coincide with the later start. -/
def Flow.FoundedAcross [DecidableEq D] (L : Flow F C) (W : Web F C) (q : F → D)
    (ws : List D) (own : D → List C) (T n U m : Nat) : Prop :=
  T + n ≤ U ∧ L.LastsApart W q ws own T n ∧ L.LiveAsOne W q ws own U m

/-- A previously closed region with double-negation-stable membership stays closed exactly when new requirements
receive no outside gift and new outside gifts meet no inside requirement. -/
theorem FoundedWholes.fedClosedAt_next_iff {P : F → Prop} (stable : ∀ g, ¬ ¬ P g → P g) {t : Nat}
    (closed : L.FedClosedAt W P t) :
    L.FedClosedAt W P (t + 1) ↔
      (∀ f g c, P f → ¬ P g → W.Forms t f c → g ∈ L.present (t + 1) →
        L.give (t + 1) g c = 0) ∧
      (∀ f g c, P f → ¬ P g → ComesToBe (L.GivesAt g c) t → ¬ W.requires (t + 1) f c) := by
  constructor
  · intro next
    constructor
    · intro f g c hf hg forms mem
      exact Nat.eq_zero_of_not_pos fun pos => hg (next f g hf ⟨rfl, c, forms.2, mem, pos⟩)
    · intro f g c hf hg new req
      exact hg (next f g hf ⟨rfl, c, req, new.2⟩)
  · rintro ⟨noReq, noGift⟩ f g hf ⟨_, c, req, mem, pos⟩
    apply stable g
    intro hg
    have noOld : ¬ L.GivesAt g c t := fun gift =>
      Nat.ne_of_gt pos (noReq f g c hf hg ⟨fun r => hg (closed f g hf ⟨rfl, c, r, gift⟩), req⟩ mem)
    exact noGift f g c hf hg ⟨noOld, mem, pos⟩ req

/-- A witnessed crossing out of a previously closed region, with the old present-gift decided,
exhibits a new requirement or a new present-gift at that step. -/
theorem FoundedWholes.cause_of_new_crossing {P : F → Prop} {t : Nat} {f g : F} {c : C}
    (before : L.FedClosedAt W P t) (inside : P f) (outside : ¬ P g)
    (requires : W.requires (t + 1) f c) (gives : L.GivesAt g c (t + 1))
    (old : Decided (L.GivesAt g c t)) :
    W.Forms t f c ∨ ComesToBe (L.GivesAt g c) t := by
  cases old with
  | inl gift => exact .inl ⟨fun r => outside (before f g inside ⟨rfl, c, r, gift⟩), requires⟩
  | inr absent => exact .inr ⟨absent, gives⟩

/-- All image closures lift between their named representatives exactly when every equal-label pair
is connected in the ambient directed closure. -/
theorem FoundedWholes.closure_reflects_iff {X Y : Type} (p : X → Y) (R : X → X → Prop) :
    (∀ x y, «所闭» («像» p R) (p x) (p y) → «所闭» R x y) ↔
      ∀ x y, p x = p y → «所闭» R x y := by
  constructor
  · intro lift x y h
    apply lift
    rw [h]
    exact «所闭之自反» _ _
  · intro fibre x y reach
    apply reach (fun d => ∀ z, p z = d → «所闭» R x z) _ (fun z hz => fibre x z hz.symm) y rfl
    rintro _ _ arrived ⟨u, v, hu, edge, hv⟩ z hz
    exact «所闭之传递» («所闭之传递» (arrived u hu) («缘在所闭» edge)) (fibre v z (hv.trans hz.symm))

/-- On a finite list with decidable label equality, all listed pairs are connected internally
exactly when every inhabited proper side has an edge to its listed complement. -/
theorem FoundedWholes.oneOn_iff_crosses [DecidableEq D] (ws : List D) (R : D → D → Prop) :
    OneOn ws R ↔ ∀ side, Side ws side →
      ∃ d e, d ∈ side ∧ e ∈ ws ∧ ¬ e ∈ side ∧ R d e := by
  constructor
  · rintro one side ⟨sub, ⟨x, hx⟩, y, hy, out⟩
    let Cross := ∃ d e, d ∈ side ∧ e ∈ ws ∧ ¬ e ∈ side ∧ R d e
    have arrived := one x (sub x hx) y hy (fun z => z ∈ side ∨ Cross)
      (fun a b state edge => match state with
        | .inr found => Or.inr found
        | .inl ha => if hb : b ∈ side then Or.inl hb else Or.inr ⟨a, b, ha, edge.2.1, hb, edge.2.2⟩)
      (.inl hx)
    exact arrived.elim (fun m => (out m).elim) id
  · intro crosses x hx y hy
    have grow : ∀ fuel (seen : List D), Distinct seen → (∀ z, z ∈ seen → z ∈ ws) →
        (∀ z, z ∈ seen → «所闭» (StepIn ws R) x z) → x ∈ seen →
        ws.length < seen.length + fuel → «所闭» (StepIn ws R) x y := by
      intro fuel
      induction fuel with
      | zero => intro seen unique sub _ _ h; exact (Nat.not_lt_of_ge (length_le_of_sub unique sub) h).elim
      | succ fuel ih =>
        intro seen unique sub reached start h
        exact if hit : y ∈ seen then reached y hit else by
          obtain ⟨u, v, hu, hv, fresh, edge⟩ := crosses seen ⟨sub, ⟨x, start⟩, y, hy, hit⟩
          have got := «所闭之传递» (reached u hu) («缘在所闭» (show StepIn ws R u v from ⟨sub u hu, hv, edge⟩))
          apply ih (v :: seen) ⟨fresh, unique⟩
            (fun z hz => (mem_cons_cases hz).elim (fun eq => eq ▸ hv) (sub z))
            (fun z hz => (mem_cons_cases hz).elim (fun eq => eq ▸ got) (reached z))
            (.tail _ start)
          change ws.length < (seen.length + 1) + fuel
          rw [Nat.succ_add]
          exact h
    apply grow ws.length [x] ⟨ListTests.not_mem_nil, trivial⟩
      (fun z hz => ((mem_cons_cases hz).elim (fun eq => eq ▸ hx) (fun h => (ListTests.not_mem_nil h).elim)))
      (fun z hz => ((mem_cons_cases hz).elim (fun eq => by cases eq; exact «所闭之自反» _ _) (fun h => (ListTests.not_mem_nil h).elim)))
      (.head _)
    change ws.length < 1 + ws.length
    rw [Nat.one_add]
    exact Nat.lt_succ_self _

/-- Summing the per-step splits in a balanced interval gives the four boundary amounts. -/
private theorem partBalance [DecidableEq D] {d : D} {cs : List C} {T n : Nat}
    (bal : ∀ t, t ∈ steps T n → L.BalancesOn W cs t) :
    W.stock cs (T + n) + (total (steps T n) (L.takenOwn q d cs) + total (steps T n) (L.takenAcross q d cs)) =
    W.stock cs T + (total (steps T n) (L.givenBy q d cs) + total (steps T n) (L.givenAcross q d cs)) := by
  have h := Flow.accumulates_on T n (fun t lo hi => bal t (steps_of_within lo hi))
  have tk := (total_congr_on (as := steps T n) fun t _ => (amounts_by_part (L := L) (q := q) d cs t).2).trans (total_add _ _ _)
  have gv := (total_congr_on (as := steps T n) fun t _ => (amounts_by_part (L := L) (q := q) d cs t).1).trans (total_add _ _ _)
  rw [tk, gv] at h
  exact h

/-- Over balanced steps, the final stock and outside withdrawals fit the initial stock, outside
gifts and credit after charging cost exactly when resident gifts and cost fit resident takes and
credit. -/
theorem FoundedWholes.boundary_margin_iff [DecidableEq D] {d : D} {cs : List C} {T n : Nat}
    (bal : ∀ t, t ∈ steps T n → L.BalancesOn W cs t) (cost credit : Nat) :
    (W.stock cs (T + n) + (cost + total (steps T n) (L.takenAcross q d cs)) ≤
      W.stock cs T + total (steps T n) (L.givenAcross q d cs) + credit) ↔
    (total (steps T n) (L.givenBy q d cs) + cost ≤
      total (steps T n) (L.takenOwn q d cs) + credit) := by
  have h := partBalance (q := q) (d := d) bal
  have flip (x y z : Nat) : x + (y + z) = (x + z) + y :=
    (congrArg (x + ·) (Nat.add_comm y z)).trans (Nat.add_assoc x z y).symm
  have eqn := (flip _ _ _).symm.trans (h.symm.trans (flip _ _ _))
  have test := RevisionPlans.le_iff_of_balance (L := cost) (M := credit) eqn
  rw [flip (W.stock cs (T + n)) cost _,
    Nat.add_comm (total _ (L.givenBy q d cs)) cost, Nat.add_comm (total _ (L.takenOwn q d cs)) credit]
  exact test

/-- Over balanced steps, outside gifts exceed outside takes exactly when final stock plus resident
takes exceeds initial stock plus resident gifts. -/
theorem FoundedWholes.net_import_iff [DecidableEq D] {d : D} {cs : List C} {T n : Nat}
    (bal : ∀ t, t ∈ steps T n → L.BalancesOn W cs t) :
    total (steps T n) (L.takenAcross q d cs) < total (steps T n) (L.givenAcross q d cs) ↔
    W.stock cs T + total (steps T n) (L.givenBy q d cs) <
      W.stock cs (T + n) + total (steps T n) (L.takenOwn q d cs) := by
  have h := partBalance (q := q) (d := d) bal
  rw [← Nat.add_assoc, ← Nat.add_assoc] at h
  have test := RevisionPlans.le_iff_of_balance (L := 1) (M := 0) h
  rw [Nat.one_add, Nat.zero_add, Nat.add_zero] at test
  exact test.symm

/-- Stock falling by less than the length of a balanced interval forces a covered step. -/
private theorem coverStep {cs : List C} {T n : Nat}
    (bal : ∀ t, t ∈ steps T n → L.BalancesOn W cs t)
    (beyond : W.stock cs T < W.stock cs (T + n) + n) :
    ∃ t, t ∈ steps T n ∧ L.uptake cs t ≤ L.replenishment cs t := by
  cases decideSome (p := fun t => L.uptake cs t ≤ L.replenishment cs t) (steps T n) with
  | isTrue h => exact h
  | isFalse no =>
    have mem (k : Nat) (hk : k < n) : T + k ∈ steps T n :=
      steps_of_within (Nat.le_add_right _ _) (Nat.add_lt_add_left hk _)
    exact (Nat.not_le_of_gt beyond (Flow.family_excess_bounded_at n (fun k h => bal _ (mem k h))
      (fun k h => Nat.lt_of_not_ge fun yes => no ⟨_, mem k h, yes⟩))).elim

/-- A positive outside gift selects its present giver and the family condition receiving it. -/
private theorem outsider [DecidableEq D] {d : D} {cs : List C} {t : Nat}
    (positive : 0 < L.givenAcross q d cs t) :
    ∃ g c, q g ≠ d ∧ c ∈ cs ∧ L.GivesAt g c t := by
  obtain ⟨g, mem, h⟩ := total_pos (L.present t) positive
  change 0 < (if q g = d then 0 else total cs (L.give t g)) at h
  cases decEq (q g) d with
  | isTrue same => rw [if_pos same] at h; exact (Nat.lt_irrefl _ h).elim
  | isFalse diff =>
    rw [if_neg diff] at h
    obtain ⟨c, hc, gift⟩ := total_pos _ h
    exact ⟨g, c, diff, hc, mem, gift⟩

/-- If resident gifts fall short of family uptake at every balanced step and stock falls by less
than the length, there is a step with a positive outside gift. -/
theorem FoundedWholes.given_across_of_short [DecidableEq D] {d : D} {cs : List C} {T n : Nat}
    (bal : ∀ t, t ∈ steps T n → L.BalancesOn W cs t)
    (short : ∀ t, t ∈ steps T n → L.givenBy q d cs t < L.uptake cs t)
    (beyond : W.stock cs T < W.stock cs (T + n) + n) :
    ∃ t, t ∈ steps T n ∧ 0 < L.givenAcross q d cs t := by
  obtain ⟨t, ht, cover⟩ := coverStep bal beyond
  refine ⟨t, ht, Nat.pos_of_ne_zero ?_⟩
  intro zero
  rw [(amounts_by_part (L := L) (q := q) d cs t).1, zero] at cover
  exact Nat.not_le_of_gt (short t ht) cover

/-- On a used, balanced family with resident deficit and the stated stock bound, outside gifts
summed over the window strictly exceed outside withdrawals summed over that window. -/
theorem Flow.DependsAcross.net_import [DecidableEq D] {d : D} {cs : List C} {T n : Nat}
    (h : L.DependsAcross W q d cs T n) :
    total (steps T n) (L.takenAcross q d cs) < total (steps T n) (L.givenAcross q d cs) := by
  have summed := total_le (p := fun t => L.givenBy q d cs t + 1) (steps T n) h.short
  rw [total_add, total_ones, steps_length] at summed
  apply (net_import_iff h.balances).mpr
  have headroom := Nat.add_lt_add_right h.beyond (total (steps T n) (L.givenBy q d cs))
  rw [Nat.add_right_comm, Nat.add_assoc] at headroom
  exact Nat.lt_of_lt_of_le headroom (Nat.add_le_add_left summed _)

/-- Resident uptake is at most all uptake of the same family at the step. -/
private theorem own_le_uptake [DecidableEq D] (d : D) (cs : List C) (t : Nat) :
    L.takenOwn q d cs t ≤ L.uptake cs t := by
  rw [(amounts_by_part (L := L) (q := q) d cs t).2]
  exact Nat.le_add_right _ _

/-- Resident shortage on a used balanced family with stock falling by less than the stretch yields
an in-window feeding from a different label to an active resident. -/
theorem Flow.DependsAcross.fed_across [DecidableEq D] {d : D} {cs : List C} {T n : Nat}
    (a : L.DependsAcross W q d cs T n) :
    ∃ t, t ∈ steps T n ∧ ∃ f g, q f = d ∧ q g ≠ d ∧ W.active t f ∧ L.FedBy W (f, t) (g, t) := by
  obtain ⟨t, ht, pos⟩ := total_pos _ (Nat.lt_of_le_of_lt (Nat.zero_le _) a.net_import)
  obtain ⟨g, c, diff, hc, gift⟩ := outsider pos
  obtain ⟨f, hf, alive, req⟩ := (a.used t ht).1 c hc
  exact ⟨t, ht, f, g, hf, diff, alive, rfl, c, req, gift⟩

/-- For a fibre closed at the step, a family with a resident requirer of each condition receives
zero from outsiders. -/
theorem FoundedWholes.outside_giving_zero [DecidableEq D] {d : D} {cs : List C} {t : Nat}
    (closed : L.FedClosedAt W (fun f => q f = d) t)
    (required : ∀ c, c ∈ cs → ∃ f, q f = d ∧ W.requires t f c) :
    L.givenAcross q d cs t = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro pos
  obtain ⟨g, c, diff, hc, gift⟩ := outsider pos
  obtain ⟨f, hf, req⟩ := required c hc
  exact diff (closed f g hf ⟨rfl, c, req, gift⟩)

/-- Each part lasting apart has a step with positive resident uptake, zero outside gift and
resident giving covering the entire family uptake. -/
theorem Flow.LastsApart.covers [DecidableEq D] {ws : List D} {own : D → List C}
    {T n : Nat} (old : L.LastsApart W q ws own T n) {d : D} (member : d ∈ ws) :
    ∃ t, t ∈ steps T n ∧ L.givenAcross q d (own d) t = 0 ∧
      0 < L.takenOwn q d (own d) t ∧ L.uptake (own d) t ≤ L.givenBy q d (own d) t := by
  obtain ⟨t, ht, cover⟩ := coverStep (old.balances d member) (old.beyond d member)
  have use := old.used d member t ht
  have zero := outside_giving_zero (old.closed d member t ht) (fun c hc =>
    match use.1 c hc with | ⟨f, hf, _, req⟩ => ⟨f, hf, req⟩)
  obtain ⟨f, hf, _, mem, pos⟩ := use.2
  rw [(amounts_by_part (L := L) (q := q) d (own d) t).1, zero] at cover
  exact ⟨t, ht, zero, grouped_pos_of_mem mem hf pos, cover⟩

/-- On a used balanced stretch with the stock bound, positive giving charged to an additional named family at each
step forces resident shortage if resident giving to both families is funded by resident uptake of
the first. -/
theorem FoundedWholes.dependsAcross_of_export [DecidableEq D] {d : D} {cs out : List C} {T n : Nat}
    (used : ∀ t, t ∈ steps T n → L.UsedBy W q d cs t)
    (bal : ∀ t, t ∈ steps T n → L.BalancesOn W cs t)
    (funded : ∀ t, t ∈ steps T n →
      L.givenBy q d cs t + L.givenBy q d out t ≤ L.takenOwn q d cs t)
    (exports : ∀ t, t ∈ steps T n → 0 < L.givenBy q d out t)
    (beyond : W.stock cs T < W.stock cs (T + n) + n) :
    L.DependsAcross W q d cs T n := by
  exact ⟨used, bal, fun t ht => Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (exports t ht)) (funded t ht), beyond⟩

/-- Given an inhabited roster closed throughout the interval and resident dependence across for
every label, living as one is equivalent to an actual in-window feeding across every inhabited
proper side. -/
theorem FoundedWholes.liveAsOne_iff_crossings [DecidableEq D] {ws : List D} {own : D → List C} {T n : Nat}
    (nonempty : ∃ d, d ∈ ws)
    (closed : ∀ t, t ∈ steps T n → L.FedClosedAt W (fun f => q f ∈ ws) t)
    (across : ∀ d, d ∈ ws → L.DependsAcross W q d (own d) T n) :
    L.LiveAsOne W q ws own T n ↔ ∀ side, Side ws side →
      ∃ t, t ∈ steps T n ∧ ∃ f g, q f ∈ side ∧ q g ∈ ws ∧ ¬ q g ∈ side ∧
        L.FedBy W (f, t) (g, t) := by
  constructor
  · intro live side div
    obtain ⟨_, _, hd, he, out, f, g, rfl, ⟨t, ht, edge⟩, rfl⟩ :=
      (oneOn_iff_crosses _ _).mp live.one side div
    exact ⟨t, ht, f, g, hd, he, out, edge⟩
  · intro crossings
    refine ⟨nonempty, closed, across, (oneOn_iff_crosses _ _).mpr ?_⟩
    intro side div
    obtain ⟨t, ht, f, g, hf, hg, out, edge⟩ := crossings side div
    exact ⟨q f, q g, hf, hg, out, f, g, rfl, ⟨t, ht, edge⟩, rfl⟩

/-- A closed inhabited roster of dependent parts lives as one if every proper side with two
different labels has a balanced family required inside whose final stock plus resident takes
exceeds its initial stock plus resident gifts. -/
theorem FoundedWholes.liveAsOne_of_short_sides [DecidableEq D] {ws : List D} {own : D → List C} {T n : Nat}
    (nonempty : ∃ d, d ∈ ws)
    (closed : ∀ t, t ∈ steps T n → L.FedClosedAt W (fun f => q f ∈ ws) t)
    (across : ∀ d, d ∈ ws → L.DependsAcross W q d (own d) T n)
    (larger : ∀ side, Side ws side → (∃ d e, d ∈ side ∧ e ∈ side ∧ d ≠ e) →
      let p := fun f : F => decide (q f ∈ side)
      ∃ cs : List C, (∀ t, t ∈ steps T n → L.BalancesOn W cs t) ∧
        (∀ t, t ∈ steps T n → ∀ c, c ∈ cs → ∃ f, q f ∈ side ∧ W.requires t f c) ∧
        W.stock cs T + total (steps T n) (L.givenBy p true cs) <
          W.stock cs (T + n) + total (steps T n) (L.takenOwn p true cs)) :
    L.LiveAsOne W q ws own T n := by
  apply (liveAsOne_iff_crossings nonempty closed across).mpr
  intro side div
  obtain ⟨d, hd⟩ := div.2.1
  cases decideSome (p := fun e => e ≠ d) side with
  | isFalse alone =>
    obtain ⟨t, ht, f, g, hf, diff, _, edge⟩ := (across d (div.1 d hd)).fed_across
    have inside : q f ∈ side := hf ▸ hd
    exact ⟨t, ht, f, g, inside, closed t ht f g (div.1 _ inside) edge, fun hg => alone ⟨_, hg, diff⟩, edge⟩
  | isTrue found =>
    obtain ⟨e, he, ne⟩ := found
    obtain ⟨cs, bal, req, net⟩ := larger side div ⟨e, d, he, hd, ne⟩
    let p := fun f : F => decide (q f ∈ side)
    have pos := (net_import_iff (q := p) (d := true) bal).mpr net
    obtain ⟨t, ht, h⟩ := total_pos _ (Nat.lt_of_le_of_lt (Nat.zero_le _) pos)
    obtain ⟨g, c, diff, hc, gift⟩ := outsider h
    obtain ⟨f, hf, r⟩ := req t ht c hc
    have edge : L.FedBy W (f, t) (g, t) := ⟨rfl, c, r, gift⟩
    exact ⟨t, ht, f, g, hf, closed t ht f g (div.1 _ hf) edge, fun hg => diff (decide_eq_true hg), edge⟩

/-- Two parts depending across on the same interval live as one if their union is closed at each
step. -/
theorem FoundedWholes.liveAsOne_of_two [DecidableEq D] {a b : D} {own : D → List C} {T n : Nat}
    (closed : ∀ t, t ∈ steps T n → L.FedClosedAt W (fun f => q f ∈ [a, b]) t)
    (da : L.DependsAcross W q a (own a) T n) (db : L.DependsAcross W q b (own b) T n) :
    L.LiveAsOne W q [a, b] own T n := by
  have split {d : D} (h : d ∈ [a, b]) : d = a ∨ d = b :=
    (mem_cons_cases h).elim Or.inl (fun rest => (mem_cons_cases rest).elim Or.inr (fun empty => nomatch empty))
  apply liveAsOne_of_short_sides ⟨a, .head _⟩ closed
    (fun d hd => (split hd).elim (fun h => h ▸ da) (fun h => h ▸ db))
  rintro side div ⟨d, e, hd, he, ne⟩
  obtain ⟨z, hz, out⟩ := div.2.2
  have covers : ∀ u, u ∈ [a, b] → u ∈ side := by
    intro u hu
    rcases split (div.1 d hd) with rfl | rfl <;> rcases split (div.1 e he) with h | h
    · exact (ne h.symm).elim
    · exact (split hu).elim (fun k => k ▸ hd) (fun k => k ▸ (h ▸ he))
    · exact (split hu).elim (fun k => k ▸ (h ▸ he)) (fun k => k ▸ hd)
    · exact (ne h.symm).elim
  exact (out (covers z hz)).elim

/-- If a roster is closed and each part depends across on the interval, every listed part lies
downstream of a directed cycle through listed parts, with different labels and an in-window feeding
on every edge. -/
theorem FoundedWholes.across_loop [DecidableEq D] {ws : List D} {own : D → List C} {T n : Nat}
    (closed : ∀ t, t ∈ steps T n → L.FedClosedAt W (fun f => q f ∈ ws) t)
    (across : ∀ d, d ∈ ws → L.DependsAcross W q d (own d) T n) :
    let edge := fun e d => e ≠ d ∧ L.PartFedByOn W q (fun t => t ∈ steps T n) d e
    ∀ d, d ∈ ws → ∃ e, PathIn ws edge e e ∧ PathIn ws edge e d := by
  apply hasPredecessors_iff_reached_from_cycle.mp
  intro d hd
  obtain ⟨t, ht, f, g, hf, diff, _, edge⟩ := (across d hd).fed_across
  exact ⟨q g, closed t ht f g (show q f ∈ ws from hf ▸ hd) edge, diff, f, g, hf, ⟨t, ht, edge⟩, rfl⟩

/-- Under roster closure and dependence across on every width-w window, every listed label
has a cross-label feeder strictly earlier and within w steps. This is the predecessor premise
of `FiniteCycles.returns_in_time` for edges with their feeding dates retained. -/
theorem FoundedWholes.across_predecessorsWithin [DecidableEq D] {ws : List D}
    {own : D → List C} {T N w : Nat}
    (closed : ∀ s, s ∈ steps T N → L.FedClosedAt W (fun f => q f ∈ ws) s)
    (windows : ∀ u, T ≤ u → u + w ≤ T + N → ∀ d, d ∈ ws →
      L.DependsAcross W q d (own d) u w) :
    PredecessorsWithin ws (fun a b : D × Nat =>
      a.1 ∈ ws ∧ b.1 ∈ ws ∧ a.1 ≠ b.1 ∧ a.2 < b.2 ∧
      L.PartFedByOn W q (fun s => s = a.2) b.1 a.1) T N w := by
  intro d hd t late within
  obtain ⟨k, eq⟩ := le_dest late
  rw [Nat.add_right_comm] at eq
  subst t
  have start := Nat.le_add_right T k
  obtain ⟨s, hs, f, g, hf, diff, _, edge⟩ := (windows _ start within d hd).fed_across
  obtain ⟨lo, hi⟩ := between_of_mem_steps hs
  have listed := closed s (steps_of_within (Nat.le_trans start lo) (Nat.lt_of_lt_of_le hi within))
    f g (show q f ∈ ws from hf ▸ hd) edge
  exact ⟨q g, s, listed, hi, Nat.add_le_add_right lo w, listed, hd, diff, hi,
    f, g, hf, ⟨s, rfl, edge⟩, rfl⟩

/-- A dated edge in the summed flow is exactly a member feeding at the earlier date between
the two listed labels. Only the endpoints need to be listed, for any reading of whole need. -/
theorem FoundedWholes.feedsBefore_wholes_iff [DecidableEq D] {ws : List D}
    (nd : Nat → D → C → Nat) {a b : D × Nat} :
    WhatLasts.FeedsBefore (L.wholes q ws) (W.wholesWith q nd) ws a b ↔
      a.1 ∈ ws ∧ b.1 ∈ ws ∧ a.2 < b.2 ∧
        L.PartFedByOn W q (fun s => s = a.2) b.1 a.1 := by
  constructor
  · rintro ⟨ha, hb, before, fed⟩
    obtain ⟨f, g, hf, hg, edge⟩ := Flow.wholes_fedBy_members fed
    exact ⟨ha, hb, before, f, g, hf, ⟨a.2, rfl, edge⟩, hg⟩
  · rintro ⟨ha, hb, before, f, g, hf, ⟨_, rfl, _, c, req, present, gift⟩, hg⟩
    exact ⟨ha, hb, before, rfl, c, ⟨f, hf, req⟩, ha,
      grouped_pos_of_mem (g := fun x => L.give a.2 x c) present hg gift⟩

/-- The sliding-window cross-label predecessors are predecessors in the summed flow itself,
if the roster is feeding-closed throughout the stretch and each label depends across on every contained window, under any reading of the wholes' needs. The endpoints identify labels at dates. Successive
links can use different members at their common label. -/
theorem FoundedWholes.across_predecessorsWithin_wholes [DecidableEq D] {ws : List D}
    {own : D → List C} {T N w : Nat} (nd : Nat → D → C → Nat)
    (closed : ∀ s, s ∈ steps T N → L.FedClosedAt W (fun f => q f ∈ ws) s)
    (windows : ∀ u, T ≤ u → u + w ≤ T + N → ∀ d, d ∈ ws →
      L.DependsAcross W q d (own d) u w) :
    PredecessorsWithin ws (fun a b : D × Nat =>
      a.1 ≠ b.1 ∧ WhatLasts.FeedsBefore (L.wholes q ws) (W.wholesWith q nd) ws a b) T N w := by
  intro d hd t late within
  obtain ⟨e, s, he, before, near, _, _, diff, _, edge⟩ :=
    across_predecessorsWithin closed windows d hd t late within
  exact ⟨e, s, he, before, near, diff, (feedsBefore_wholes_iff nd).mpr ⟨he, hd, before, edge⟩⟩

/-- Across two founding intervals every listed part loses resident cover before the later start and
gains positive outside giving before the later end, at potentially different transitions. -/
theorem Flow.FoundedAcross.handover [DecidableEq D] {ws : List D} {own : D → List C}
    {T n U m : Nat} (founded : L.FoundedAcross W q ws own T n U m) {d : D} (hd : d ∈ ws) :
    (∃ s, T ≤ s ∧ s < U ∧ CeasesToBe
      (fun t => L.takenOwn q d (own d) t ≤ L.givenBy q d (own d) t) s) ∧
    (∃ s, T ≤ s ∧ s < U + m ∧ ComesToBe (fun t => 0 < L.givenAcross q d (own d) t) s) := by
  obtain ⟨ord, old, live⟩ := founded
  obtain ⟨t, ht, zero, _, cover⟩ := old.covers hd
  have bounds := between_of_mem_steps ht
  have past := Nat.le_trans (Nat.le_of_lt bounds.2) ord
  have a := live.across d hd
  have first : U ∈ steps U m := by
    cases m with
    | zero => exact (Nat.lt_irrefl _ a.beyond).elim
    | succ k => exact .head _
  have oldCover := Nat.le_trans (own_le_uptake (L := L) (q := q) d (own d) t) cover
  have newShort := a.short U first
  let covered := fun s => L.takenOwn q d (own d) s ≤ L.givenBy q d (own d) s
  constructor
  · obtain ⟨s, hs, hu, tr⟩ := came_between (q := fun u => ¬ covered u) past
      (fun no => no oldCover) (Nat.not_le_of_gt newShort)
    exact ⟨s, Nat.le_trans bounds.1 hs, hu, ComesToBe.of_not (Decidable.byContradiction ·) tr⟩
  · obtain ⟨v, hv, gift⟩ := total_pos _ (Nat.lt_of_le_of_lt (Nat.zero_le _) a.net_import)
    have later := between_of_mem_steps hv
    obtain ⟨s, hs, before, tr⟩ := came_between (q := fun u => 0 < L.givenAcross q d (own d) u)
      (Nat.le_trans past later.1) (Nat.not_lt_of_ge (Nat.le_of_eq zero)) gift
    exact ⟨s, Nat.le_trans bounds.1 hs, Nat.lt_trans before later.2, tr⟩

end Becoming
