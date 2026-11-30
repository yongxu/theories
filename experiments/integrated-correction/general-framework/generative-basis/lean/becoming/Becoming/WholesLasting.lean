import Becoming.WhatLasts

/-!
# Wholes lasting through turnover, and the limit of dependence on a fixed flow

* In `EachOnce`, a new member of each of two wholes takes one unit from its own condition and
  feeds the other whole at each step. No list of members has a loop in time. Under any reading of
  need, every whole from four steps into the stretch is reached from a distinct-whole loop begun
  within the preceding four steps, allowing a reach of length zero
  (`WholesLasting.wholes_last_while_members_turn_over`). A generational lineage is an analogy
  for this turnover. The witness specifies participation and feeding at each date.
* The requiring and taking hypotheses for whole consumption can be discharged separately at each step
  (`WholesLasting.wholes_consuming_premises`, an unfolding). The check module applies the charter's
  lasting and drain laws on the wholes' own flow. Closure under feeding unfolds to a condition on
  listed feeders (`Flow.wholesAlong_fedClosed_iff`). For unfed taking the stock bound reads only
  total uptake (`Flow.unfed_taking_ends_at`). Under acting and dependence every feeder is supported.
  The checks transfer absence of feeding from members to wholes and apply the consumption laws
  with the wholes' dependence obtained from a bounded reading.
* Equal net exchange preserves the initial difference between two balanced level paths
  (`Flow.Balances.levels_shift`). For a fixed balanced flow with dependent members, a fixed reading and decidable condition equality, all balanced re-levellings preserving
  member dependence preserve whole dependence iff every uniform lowering that the stock and every
  active requirer can spare also fits the need of every active whole requiring the condition
  (`Flow.Balances.wholes_dependent_iff_no_slack`). A violating lowering at a named step constructs
  the failure there. Both sides occur on `NotPassing.cycle`, where each member takes from its own
  condition and gives to the other's.
* Under the reading summed over current participants, a whole is supported where each member's need
  for each condition the whole requires fits its take and the grouped take fits the level
  (`Web.wholes_supported_of_takes`, an unfolding). The two consuming witnesses separate these premises
  (`WholesLasting.dependence_fails_on_a_lasting_pair`, `WholesLasting.taking_beyond_what_stands`).
-/

namespace Becoming

variable {F C D : Type}

/-! ## Levels on one flow -/

/-- **Balance fixes a level path up to its start.** Where `L` balances `W` and `L'` balances `W'`, and
the two flows' net exchange with `c` agrees at every step (what `L` takes and `L'` gives is what `L'`
takes and `L` gives), `W`'s and `W'`s levels of `c` differ by the same amount at every two steps `s`,
`t`. Only balance at `c` is read. -/
theorem Flow.Balances.levels_shift {L L' : Flow F C} {W W' : Web F C} (balances : L.Balances W)
    (balances' : L'.Balances W') {c : C}
    (net : ∀ t, L.taken t c + L'.given t c = L'.taken t c + L.given t c) :
    ∀ s t, W.level t c + W'.level s c = W'.level t c + W.level s c :=
  have zero : ∀ t, W.level t c + W'.level 0 c = W'.level t c + W.level 0 c := by
    intro t
    let ts := steps 0 t
    let taken := total ts (fun k => L.taken k c)
    let taken' := total ts (fun k => L'.taken k c)
    let given := total ts (fun k => L.given k c)
    let given' := total ts (fun k => L'.given k c)
    have book : W.level t c + taken = W.level 0 c + given := by
      have h := LevelWebs.Balances.level_over_stretch balances c 0 t
      rw [Nat.zero_add] at h
      exact h
    have book' : W'.level t c + taken' = W'.level 0 c + given' := by
      have h := LevelWebs.Balances.level_over_stretch balances' c 0 t
      rw [Nat.zero_add] at h
      exact h
    have exchange : taken + given' = taken' + given :=
      (total_add _ _ ts).symm.trans ((total_congr (fun k => net k) ts).trans (total_add _ _ ts))
    apply add_right_cancel (taken + given')
    calc W.level t c + W'.level 0 c + (taken + given')
        = (W.level t c + taken) + (W'.level 0 c + given') := Nat.add_add_add_comm _ _ _ _
      _ = (W.level 0 c + given) + (W'.level t c + taken') := by rw [book, book']
      _ = (W'.level t c + taken') + (W.level 0 c + given) := Nat.add_comm _ _
      _ = W'.level t c + W.level 0 c + (taken' + given) := Nat.add_add_add_comm _ _ _ _
      _ = W'.level t c + W.level 0 c + (taken + given') := congrArg (_ + ·) exchange.symm
  fun s t => add_right_cancel (W'.level 0 c + W.level 0 c) (by
    calc W.level t c + W'.level s c + (W'.level 0 c + W.level 0 c)
        = (W.level t c + W'.level 0 c) + (W'.level s c + W.level 0 c) :=
          Nat.add_add_add_comm _ _ _ _
      _ = (W'.level t c + W.level 0 c) + (W.level s c + W'.level 0 c) := by
          rw [zero t, ← zero s]
      _ = (W'.level t c + W.level s c) + (W.level 0 c + W'.level 0 c) :=
          Nat.add_add_add_comm _ _ _ _
      _ = (W'.level t c + W.level s c) + (W'.level 0 c + W.level 0 c) := by
          rw [Nat.add_comm (W.level 0 c) (W'.level 0 c)])

/-- **An order between two level paths on one flow holds at every step.** Under the premises of
`Flow.Balances.levels_shift`, where `W` stands no higher than `W'` on `c` at one step `s`, it stands
no higher at every step, before `s` as well as after. -/
theorem Flow.Balances.level_le_of_le_at {L L' : Flow F C} {W W' : Web F C}
    (balances : L.Balances W) (balances' : L'.Balances W') {c : C}
    (net : ∀ t, L.taken t c + L'.given t c = L'.taken t c + L.given t c) {s : Nat}
    (pin : W.level s c ≤ W'.level s c) : ∀ t, W.level t c ≤ W'.level t c :=
  fun t => le_of_add_le_add_right (W'.level s c)
    (Nat.le_trans (Nat.le_of_eq (balances.levels_shift balances' net s t))
      (Nat.add_le_add_left pin (W'.level t c)))

/-! ## Unfed taking ends -/

/-- **Unfed taking ends, whoever takes.** Over `n` consecutive steps from `T` at each of which `c`
balances, nothing taking part gives to `c`, and something
taking part takes from it, `c`'s level falls by at least `n`. No formation is named: the taker may
change at every step. It is `Flow.excess_bounded_at`, nothing being given. -/
theorem Flow.unfed_taking_ends_at {L : Flow F C} {W : Web F C} {c : C} {T : Nat} (n : Nat)
    (balances : ∀ k, k < n → L.BalancesOn W [c] (T + k))
    (unfed : ∀ k, k < n → ∀ f, f ∈ L.present (T + k) → L.give (T + k) f c = 0)
    (takes : ∀ k, k < n → 0 < L.taken (T + k) c) :
    W.level (T + n) c + n ≤ W.level T c :=
  Flow.excess_bounded_at n balances fun k below =>
    Nat.lt_of_le_of_lt (Nat.le_of_eq (total_eq_zero (unfed k below))) (takes k below)

/-! ## Closure under feeding -/

/-- **Closure under feeding passes exactly.** For any grouping, listing of wholes along the steps and
reading, a region of wholes is closed under feeding in the wholes' own flow exactly where, among the
formations, whatever feeds a formation whose whole lies in the region, at a step at which the feeder's
whole is listed, has its whole in the region: a whole is fed only through members
(`Flow.wholes_fedBy_members`), and a member's feeding is its whole's (`grouped_pos_of_mem`). -/
theorem Flow.wholesAlong_fedClosed_iff [DecidableEq D] {L : Flow F C} {W : Web F C} {q : F → D}
    {ws : Nat → List D} {nd : Nat → D → C → Nat} {region : D → Prop} :
    (L.wholesAlong q ws).FedClosed (W.wholesWith q nd) region ↔
      ∀ t f g, region (q f) → q g ∈ ws t → L.FedBy W (f, t) (g, t) → region (q g) :=
  ⟨fun closed t f g inside listed ⟨_, c, required, present, gives⟩ =>
      closed (q f) (q g) inside ⟨t, rfl, c, ⟨f, rfl, required⟩, listed,
        grouped_pos_of_mem (g := fun g => L.give t g c) present rfl gives⟩,
    fun pulled _ _ inside ⟨t, fed⟩ =>
      match Flow.wholes_fedBy_members fed, fed with
      | ⟨f, g, named, named', fedBy⟩, ⟨_, _, _, listed, _⟩ =>
        Eq.subst (motive := region) named'
          (pulled t f g (Eq.subst (motive := region) named.symm inside)
            (Eq.subst (motive := fun x => x ∈ ws t) named'.symm listed) fedBy)⟩

/-! ## Lowering one condition -/

/-- `W` with condition `c` standing `δ` lower at every step, all else kept. -/
def Web.loweredBy [DecidableEq C] (W : Web F C) (c : C) (δ : Nat) : Web F C :=
  W.withLevel fun s x => if x = c then W.level s x - δ else W.level s x

/-- **Lowering a condition keeps balance on the same flow**, where it is lowered by no more than its
level at any step. -/
theorem Web.loweredBy_balances [DecidableEq C] {L : Flow F C} {W : Web F C} {c : C} {δ : Nat}
    (balances : L.Balances W) (room : ∀ s, δ ≤ W.level s c) : L.Balances (W.loweredBy c δ) :=
  fun s x => by
    show (if x = c then W.level (s + 1) x - δ else W.level (s + 1) x) + L.taken s x =
      (if x = c then W.level s x - δ else W.level s x) + L.given s x
    exact if here : x = c then by
        rw [if_pos here, if_pos here, here]
        apply add_right_cancel δ
        rw [Nat.add_right_comm (W.level (s + 1) c - δ) (L.taken s c) δ,
          Naturals.sub_add_cancel (room (s + 1)),
          Nat.add_right_comm (W.level s c - δ) (L.given s c) δ, Naturals.sub_add_cancel (room s)]
        exact balances s c
      else by
        rw [if_neg here, if_neg here]
        exact balances s x

/-- **Lowering a condition keeps the members dependent** where every active requirer's need of it
leaves the lowering to spare at every step. -/
theorem Web.loweredBy_dependent [DecidableEq C] {W : Web F C} {c : C} {δ : Nat}
    (dependent : W.Dependent)
    (slack : ∀ s f, W.active s f → W.requires s f c → W.need s f c + δ ≤ W.level s c) :
    (W.loweredBy c δ).Dependent :=
  fun s f act x req => by
    show W.need s f x ≤ (if x = c then W.level s x - δ else W.level s x)
    exact if here : x = c then by
        rw [if_pos here, here]
        exact Naturals.le_sub_of_add_le
          (Nat.le_trans (Nat.le_of_eq (Nat.add_comm δ (W.need s f c)))
            (slack s f act (here ▸ req)))
      else by
        rw [if_neg here]
        exact dependent s f act x req

/-- A lowering that puts an active whole's required condition below its need refutes dependence. -/
theorem Web.loweredBy_wholes_not_dependent [DecidableEq C] {W : Web F C} {q : F → D}
    {nd : Nat → D → C → Nat} {t : Nat} {d : D} {c : C} {δ : Nat}
    (active : (W.wholesWith q nd).active t d) (requires : (W.wholesWith q nd).requires t d c)
    (room : δ ≤ W.level t c) (short : W.level t c < nd t d c + δ) :
    ¬ ((W.loweredBy c δ).wholesWith q nd).Dependent := by
  intro dependent
  have h := dependent t d active c requires
  change nd t d c ≤ (if c = c then W.level t c - δ else W.level t c) at h
  rw [if_pos rfl] at h
  exact Nat.not_le_of_lt short (Nat.le_trans (Nat.le_of_eq (Nat.add_comm (nd t d c) δ))
    (Naturals.add_le_of_le_sub room h))

/-- **A level path below a number gives a shared slack.** Let `L` balance `W` with activity needing
support, and let `L` also balance `W` read with levels `l`, under which activity still needs support.
Where `l` puts `c` below `v` at step `t`, some `δ` is no more than `c`'s level in `W` at any step,
leaves every active requirer's need of `c` in `W` at every step `δ` to spare, and has `c`'s level in
`W` at `t` below `v + δ`. The `δ` is read off the given path (`levels_shift`): `W`'s start less `l`'s
where `l` starts lower, else zero. -/
theorem Flow.Balances.slack_of_level_below {L : Flow F C} {W : Web F C} (balances : L.Balances W)
    (dependent : W.Dependent) {l : Nat → C → Nat} (balances' : L.Balances (W.withLevel l))
    (dependent' : (W.withLevel l).Dependent) {t : Nat} {c : C} {v : Nat} (below : l t c < v) :
    ∃ δ, (∀ s, δ ≤ W.level s c) ∧
      (∀ s f, W.active s f → W.requires s f c → W.need s f c + δ ≤ W.level s c) ∧
      W.level t c < v + δ :=
  have shift : ∀ s, W.level s c + l 0 c = l s c + W.level 0 c :=
    fun s => balances.levels_shift balances' (fun _ => rfl) 0 s
  match Nat.le_total (l 0 c) (W.level 0 c) with
  | .inl lower =>
    have fill : l 0 c + (W.level 0 c - l 0 c) = W.level 0 c := add_sub_of_le lower
    have same : ∀ s, W.level s c = l s c + (W.level 0 c - l 0 c) := fun s =>
      add_right_cancel (l 0 c)
        ((shift s).trans ((congrArg (l s c + ·) fill.symm).trans
          ((Nat.add_assoc (l s c) (l 0 c) (W.level 0 c - l 0 c)).symm.trans
            (Nat.add_right_comm (l s c) (l 0 c) (W.level 0 c - l 0 c)))))
    ⟨W.level 0 c - l 0 c,
      fun s => Nat.le_trans (Nat.le_add_left _ (l s c)) (Nat.le_of_eq (same s).symm),
      fun s f act req => Nat.le_trans
        (Nat.add_le_add_right (dependent' s f act c req) (W.level 0 c - l 0 c))
        (Nat.le_of_eq (same s).symm),
      Nat.lt_of_le_of_lt (Nat.le_of_eq (same t))
        (Nat.add_lt_add_right below (W.level 0 c - l 0 c))⟩
  | .inr higher =>
    ⟨0, fun _ => Nat.zero_le _, fun s f act req => dependent s f act c req,
      Nat.lt_of_le_of_lt
        (balances.level_le_of_le_at balances' (fun _ => rfl) (s := 0) higher t)
        below⟩

/-- **How low a condition can stand on a fixed flow, exactly.** On a balanced flow with activity
needing support, some level path that the same flow balances, under which activity still needs
support, puts `c` below `v` at step `t` exactly where some `δ` is no more than `c`'s level at any step,
leaves every active requirer's need of `c` at every step `δ` to spare, and has `c`'s level at `t` below
`v + δ`. The path of the "if" lowers `c` by `δ` and keeps every other condition
(`Web.loweredBy`); the "only if" lets every condition's path vary. -/
theorem Flow.Balances.level_below_iff_slack [DecidableEq C] {L : Flow F C} {W : Web F C}
    (balances : L.Balances W) (dependent : W.Dependent) {t : Nat} {c : C} {v : Nat} :
    (∃ l, L.Balances (W.withLevel l) ∧ (W.withLevel l).Dependent ∧ l t c < v) ↔
      ∃ δ, (∀ s, δ ≤ W.level s c) ∧
        (∀ s f, W.active s f → W.requires s f c → W.need s f c + δ ≤ W.level s c) ∧
        W.level t c < v + δ :=
  ⟨fun ⟨_, balances', dependent', below⟩ =>
      balances.slack_of_level_below dependent balances' dependent' below,
    fun ⟨δ, room, slack, short⟩ =>
      ⟨fun s x => if x = c then W.level s x - δ else W.level s x,
        Web.loweredBy_balances balances room, Web.loweredBy_dependent dependent slack, by
          show (if c = c then W.level t c - δ else W.level t c) < v
          rw [if_pos rfl]
          exact le_of_add_le_add_right δ
            (Nat.le_trans (Nat.le_of_eq (Nat.add_right_comm (W.level t c - δ) 1 δ))
              (Nat.le_trans (Nat.le_of_eq (congrArg (· + 1) (Naturals.sub_add_cancel (room t))))
                short))⟩⟩

/-- If every uniform slack available to the members also fits the active wholes' requirements,
whole dependence survives arbitrary balanced re-levellings preserving member dependence. -/
theorem Flow.Balances.wholes_dependent_of_no_slack {L : Flow F C} {W : Web F C} {q : F → D}
    {nd : Nat → D → C → Nat} (balances : L.Balances W) (dependent : W.Dependent)
    (safe : ∀ t d c δ, (W.wholesWith q nd).active t d → (W.wholesWith q nd).requires t d c →
      (∀ s, δ ≤ W.level s c) →
      (∀ s f, W.active s f → W.requires s f c → W.need s f c + δ ≤ W.level s c) →
      nd t d c + δ ≤ W.level t c) :
    ∀ l, L.Balances (W.withLevel l) → (W.withLevel l).Dependent →
      ((W.withLevel l).wholesWith q nd).Dependent := by
  intro l balanced supported t d active c req
  apply Nat.ge_of_not_lt
  intro short
  obtain ⟨δ, room, slack, below⟩ := balances.slack_of_level_below dependent balanced supported short
  exact Nat.not_le_of_lt below (safe t d c δ active req room slack)

/-- With decidable condition equality and a fixed balanced flow with dependent members, exactly when the wholes stay dependent under every balanced re-levelling that preserves member
dependence. The right side tests each uniform amount the level and all active requirers can spare.
A violation at a named whole, condition and step yields a lowering of that condition alone. -/
theorem Flow.Balances.wholes_dependent_iff_no_slack [DecidableEq C] {L : Flow F C}
    {W : Web F C} {q : F → D} {nd : Nat → D → C → Nat}
    (balances : L.Balances W) (dependent : W.Dependent) :
    (∀ l, L.Balances (W.withLevel l) → (W.withLevel l).Dependent →
      ((W.withLevel l).wholesWith q nd).Dependent) ↔
    ∀ t d c δ, (W.wholesWith q nd).active t d → (W.wholesWith q nd).requires t d c →
      (∀ s, δ ≤ W.level s c) →
      (∀ s f, W.active s f → W.requires s f c → W.need s f c + δ ≤ W.level s c) →
      nd t d c + δ ≤ W.level t c := by
  constructor
  · intro all t d c δ active req room slack
    apply Nat.ge_of_not_lt
    intro short
    exact Web.loweredBy_wholes_not_dependent active req (room t) short
      (all _ (Web.loweredBy_balances balances room) (Web.loweredBy_dependent dependent slack))
  · exact balances.wholes_dependent_of_no_slack dependent

/-! ## Need tied to take -/

/-- **A whole of members needing no more than they take is supported where its take fits.** Under the
summed reading over the formations taking part at step `t`, where each of a whole's members taking part
needs of each condition the whole requires no more than it takes from it, and the whole's own take of
each such condition is no more than that condition's level, the whole is supported at `t`: its summed
need is at most its take (an unfolding). -/
theorem Web.wholes_supported_of_takes [DecidableEq D] {L : Flow F C} {W : Web F C} {q : F → D}
    {t : Nat} {d : D}
    (needs : ∀ c, (W.wholes q (L.present t)).requires t d c →
      ∀ f, f ∈ L.present t → q f = d → W.need t f c ≤ L.take t f c)
    (within : ∀ c, (W.wholes q (L.present t)).requires t d c →
      total (L.present t) (fun f => if q f = d then L.take t f c else 0) ≤ W.level t c) :
    (W.wholes q (L.present t)).Supported t d :=
  fun c requires => Nat.le_trans
    (total_le (p := fun f => if q f = d then W.need t f c else 0)
      (q := fun f => if q f = d then L.take t f c else 0)
      (L.present t) fun f present => by
        show (if q f = d then W.need t f c else 0) ≤ (if q f = d then L.take t f c else 0)
        exact match decEq (q f) d with
          | isTrue same => by
            rw [if_pos same, if_pos same]; exact needs c requires f present same
          | isFalse other => by rw [if_neg other, if_neg other]; exact Nat.le_refl 0)
    (within c requires)

namespace WholesLasting

open WhatLasts FiniteCycles

/-! ## Balance and consumption, with the members changing -/

/-- Consumption passes at a step of any listing: a member requires the condition and a
participant of the same listed whole takes from it. These hypotheses can be discharged separately at each step. Balance passes
independently through `Flow.wholesAlong_balancesOn_iff`. -/
theorem wholes_consuming_premises [DecidableEq D] {L : Flow F C} {W : Web F C} {q : F → D}
    {ws : Nat → List D} {nd : Nat → D → C → Nat} {t : Nat} {d : D} {c : C}
    (listed : d ∈ ws t) (requires : ∃ f, q f = d ∧ W.requires t f c)
    (takes : ∃ g, g ∈ L.present t ∧ q g = d ∧ 0 < L.take t g c) :
    (W.wholesWith q nd).requires t d c ∧ d ∈ (L.wholesAlong q ws).present t ∧
      0 < (L.wholesAlong q ws).take t d c := by
  obtain ⟨g, present, named, positive⟩ := takes
  exact ⟨requires, listed, grouped_pos_of_mem (g := fun f => L.take t f c) present named positive⟩

/-! ## Wholes last while their members turn over -/

namespace EachOnce

/-- Two wholes, `true` and `false`. The formation `(w, n)` is the member of whole `w` that lives at
step `n` only: it takes one unit from its whole's condition and gives one to the other whole's. -/
def flow : Flow (Bool × Nat) Bool :=
  ⟨fun t => [(true, t), (false, t)], fun _ f c => if c = f.1 then 1 else 0,
    fun _ f c => if c = f.1 then 0 else 1⟩

/-- Both conditions stand at one. A formation is active at its own step and then requires its
whole's condition; its need of every condition is one. -/
def web : Web (Bool × Nat) Bool :=
  ⟨fun _ _ => 1, fun t f => f.2 = t, fun t f c => f.2 = t ∧ c = f.1, fun _ _ _ => 1,
    fun _ _ _ => True⟩

/-- A formation taking part at a step lives at that step. -/
theorem step_of_present {t : Nat} {f : Bool × Nat} (present : f ∈ flow.present t) : f.2 = t :=
  match mem_cons_cases (show f ∈ [(true, t), (false, t)] from present) with
  | .inl same => congrArg Prod.snd same
  | .inr rest => match mem_cons_cases rest with
    | .inl same => congrArg Prod.snd same
    | .inr empty => absurd empty ListTests.not_mem_nil

/-- The member of each whole living at a step takes part there. -/
theorem present_at : ∀ (d : Bool) (t : Nat), (d, t) ∈ flow.present t
  | true, _ => .head _
  | false, _ => .tail _ (.head _)

/-- The member of each whole living at a step takes a unit from its whole's condition. -/
theorem takes_own : ∀ (d : Bool) (t : Nat), 0 < flow.take t (d, t) d
  | true, _ => Nat.zero_lt_one
  | false, _ => Nat.zero_lt_one

/-- The flow balances on the web. -/
theorem balances : flow.Balances web := fun _ c => by cases c <;> rfl

/-- A link ends after the receiver's only step of participation, and feeds a different whole. -/
theorem no_member_loop (xs : List (Bool × Nat)) (f : Bool × Nat) (s s' : Nat) :
    ¬ LoopInTime flow web xs f s s' := by
  have ends : ∀ {a b}, FeedsBefore flow web xs a b →
      a.1.2 = a.2 ∧ b.1.2 < b.2 ∧ a.1.1 ≠ b.1.1 := by
    intro a b link
    obtain ⟨_, _, later, _, c, ⟨birth, condition⟩, present, gift⟩ := link
    refine ⟨step_of_present present, birth ▸ later, fun same => ?_⟩
    change 0 < (if c = a.1.1 then 0 else 1) at gift
    rw [if_pos (condition.trans same.symm)] at gift
    exact Nat.lt_irrefl 0 gift
  intro loop
  cases loop with
  | one edge => exact (ends edge).2.2 rfl
  | more edge rest =>
    have expired := (ends edge).2.1
    cases rest with
    | one next => exact Nat.ne_of_lt expired (ends next).1
    | more next _ => exact Nat.ne_of_lt expired (ends next).1

end EachOnce

/-- **Wholes last while their members turn over.** In `EachOnce` the flow balances, only active
formations give, only active formations take and only from what they draw on, activity needs support,
no formation takes part at two different steps, and no member list has a loop in time. Under any reading of a whole's need, from any step
`T` on a stretch of any length `N`, every whole at every step `t` with `T + 4 ≤ t ≤ T + N` is the end
of, or is reached by feeding before in the wholes' own flow from the end of, a loop in time of a whole
`e` starting at a step `s` no more than four before `t`, each of whose links, and each link of the
reach, joins two distinct wholes. -/
theorem wholes_last_while_members_turn_over (nd : Nat → Bool → Bool → Nat) :
    EachOnce.flow.Balances EachOnce.web ∧ EachOnce.flow.Acting EachOnce.web ∧
      EachOnce.flow.Taking EachOnce.web ∧ EachOnce.web.Dependent ∧
      (∀ t t' f, f ∈ EachOnce.flow.present t → f ∈ EachOnce.flow.present t' → t = t') ∧
      (∀ xs f s s', ¬ LoopInTime EachOnce.flow EachOnce.web xs f s s') ∧
      ∀ T N : Nat,
        let feeds := fun a b : Bool × Nat => a.1 ≠ b.1 ∧
          FeedsBefore (EachOnce.flow.wholes Prod.fst [true, false])
            (EachOnce.web.wholesWith Prod.fst nd) [true, false] a b
        ∀ d ∈ [true, false], ∀ t, T + [true, false].length * 2 ≤ t → t ≤ T + N →
          ∃ e s s', e ∈ [true, false] ∧ t ≤ s + [true, false].length * 2 ∧ s < s' ∧ s' ≤ t ∧
            «及» feeds (e, s) (e, s') ∧ «所闭» feeds (e, s') (d, t) :=
  ⟨EachOnce.balances,
    fun _ _ _ present _ => EachOnce.step_of_present present,
    fun _ _ _ present _ => ⟨EachOnce.step_of_present present, trivial⟩,
    fun _ _ _ _ _ => Nat.le_refl 1,
    fun _ _ _ present present' =>
      (EachOnce.step_of_present present).symm.trans (EachOnce.step_of_present present'),
    EachOnce.no_member_loop, fun T N =>
      lasting_composition_plural_loops_in_time (L := EachOnce.flow.wholes Prod.fst [true, false])
        (W := EachOnce.web.wholesWith Prod.fst nd) (members := [true, false]) (T := T) (N := N)
        (w := 1 + 1) (fun d => d) Flow.wholes_fedClosed
        (fun d _ k _ => (Flow.wholes_balancesOn_iff Pass.pair_distinct
          (fun f _ => ListTests.mem_bools f.1)).mpr (EachOnce.balances.on [d] (T + k)))
        (fun d listed k _ => wholes_consuming_premises listed ⟨(d, T + k), rfl, rfl, rfl⟩
          ⟨(d, T + k), EachOnce.present_at d (T + k), rfl, EachOnce.takes_own d (T + k)⟩)
        (keeps_of_capped (cap := 1) fun _ _ _ _ => Nat.le_refl 1)
        (fun d _ k _ => Flow.wholes_give_eq_zero_iff.mpr fun f _ named => by
          show (if d = f.1 then 0 else 1) = 0
          rw [if_pos named.symm])⟩

/-! ## The limit of the dependence failure on a fixed flow -/

namespace GiveBack

/-- Two formations at one condition: each takes a unit a step and gives a unit back. -/
def flow : Flow Bool Unit := ⟨fun _ => [true, false], fun _ _ _ => 1, fun _ _ _ => 1⟩

end GiveBack

namespace Slack

/-- The shared condition `true` stands at two and the other at one. Each formation needs one
unit of its own condition and of the shared condition. -/
def web : Web Bool Bool :=
  ⟨fun _ c => if c then 2 else 1, fun _ _ => True, fun _ f c => c = true ∨ c = f,
    fun _ f c => if c = true then 1 else if c = f then 1 else 0, fun _ _ _ => True⟩

end Slack

namespace SharedNeed

/-- Lowering only the shared condition makes both levels one. -/
def web := Slack.web.loweredBy true 1

/-- Every member need is at most one unit. -/
theorem need_le : ∀ (t : Nat) (f c : Bool), web.need t f c ≤ 1
  | _, true, true => Nat.le_refl 1
  | _, false, true => Nat.le_refl 1
  | _, true, false => Nat.zero_le 1
  | _, false, false => Nat.le_refl 1

end SharedNeed

/-- **Dependence fails on a lasting pair, need not being take.** Two formations each take a unit a
step from their own condition and give a unit to the other's (`NotPassing.cycle`); both require
condition `true` (`SharedNeed.web`). The flow balances, only active formations give and take, activity
needs support, each formation requires, takes part in and takes from its own condition at every step,
none gives to its own condition, and what is taken from each condition at each step is no more than
its level. The whole they make is active at step zero, and activity does not need support among the
wholes under the summed reading: `false` needs a unit of condition `true`, which it does not take. -/
theorem dependence_fails_on_a_lasting_pair :
    NotPassing.cycle.Balances SharedNeed.web ∧ NotPassing.cycle.Acting SharedNeed.web ∧
      NotPassing.cycle.Taking SharedNeed.web ∧ SharedNeed.web.Dependent ∧
      (∀ t f, SharedNeed.web.requires t f f ∧ f ∈ NotPassing.cycle.present t ∧
        0 < NotPassing.cycle.take t f f) ∧
      (∀ t f, NotPassing.cycle.give t f f = 0) ∧
      (∀ t c, NotPassing.cycle.taken t c ≤ SharedNeed.web.level t c) ∧
      (SharedNeed.web.wholes (fun _ => ()) [true, false]).active 0 () ∧
      ¬ (SharedNeed.web.wholes (fun _ => ()) [true, false]).Dependent := by
  refine ⟨fun _ c => by cases c <;> rfl, fun _ _ _ _ _ => trivial,
    fun _ _ _ _ _ => ⟨trivial, trivial⟩, fun t f _ c _ => by cases c <;> exact SharedNeed.need_le _ _ _,
    fun _ f => ⟨.inr rfl,
      ListTests.mem_bools f, ?_⟩, fun _ f => ?_, fun _ c => ?_, ⟨true, rfl, trivial⟩,
    fun dependent => ?_⟩
  · show 0 < (if f = f then 1 else 0)
    rw [if_pos rfl]
    exact Nat.zero_lt_one
  · show (if f ≠ f then 1 else 0) = 0
    rw [if_neg (fun other : f ≠ f => other rfl)]
  · cases c <;> exact Nat.le_refl 1
  · have needs := dependent 0 () ⟨true, rfl, trivial⟩ true ⟨true, rfl, .inl rfl⟩
    exact absurd needs (by decide)

/-- On the cross-feeding pair, lowering the shared stock by one preserves balance and member
dependence. The summed need of the two members fits before the lowering and exceeds stock after. -/
theorem relevelling_fails_where_slack :
    NotPassing.cycle.Balances Slack.web ∧ NotPassing.cycle.Acting Slack.web ∧
      NotPassing.cycle.Taking Slack.web ∧ Slack.web.Dependent ∧
      (Slack.web.wholes (fun _ => ()) [true, false]).Dependent ∧
      (∀ t f, Slack.web.requires t f f ∧ f ∈ NotPassing.cycle.present t ∧
        0 < NotPassing.cycle.take t f f) ∧
      (∀ t f, NotPassing.cycle.give t f f = 0) ∧
      NotPassing.cycle.Balances (Slack.web.loweredBy true 1) ∧
      (Slack.web.loweredBy true 1).Dependent ∧
      ¬ ((Slack.web.loweredBy true 1).wholes (fun _ => ()) [true, false]).Dependent := by
  obtain ⟨lowered, acting, taking, supported, consumes, noReturn, _, _, failure⟩ :=
    dependence_fails_on_a_lasting_pair
  refine ⟨fun _ c => by cases c <;> rfl, acting, taking, ?_, ?_, consumes, noReturn,
    lowered, supported, failure⟩
  · intro t f _ c _
    cases c <;> cases f <;> exact Nat.le_of_ble_eq_true rfl
  · intro t d _ c _
    cases d
    cases c <;> exact Nat.le_refl _

namespace TightStep

/-- The same stocks and requirements. At step zero one member needs the entire shared stock.
From step one each needs one unit of it. -/
def web : Web Bool Bool :=
  { Slack.web with need := fun t f c =>
      if c then (if t = 0 then (if f then 2 else 0) else 1) else Slack.web.need t f c }

/-- The whole needs precisely the original stock of each condition at every step. -/
theorem summed (t : Nat) (c : Bool) :
    (web.wholes (fun _ => ()) [true, false]).need t () c = web.level t c := by
  cases c <;> cases t <;> rfl

end TightStep

/-- On the same cross-feeding pair the shared reading exceeds both member needs at step one.
At step zero an active requirer uses the full allowance on each condition. Every balanced
re-levelling that preserves member dependence therefore preserves the summed whole's dependence. -/
theorem relevelling_cannot_fail_where_tight :
    NotPassing.cycle.Balances TightStep.web ∧ NotPassing.cycle.Acting TightStep.web ∧
      NotPassing.cycle.Taking TightStep.web ∧ TightStep.web.Dependent ∧
      (∀ t f, TightStep.web.requires t f f ∧ f ∈ NotPassing.cycle.present t ∧
        0 < NotPassing.cycle.take t f f) ∧
      (∀ t f, NotPassing.cycle.give t f f = 0) ∧
      ((TightStep.web.wholes (fun _ => ()) [true, false]).active 1 () ∧
        (TightStep.web.wholes (fun _ => ()) [true, false]).requires 1 () true ∧
        0 < (TightStep.web.wholes (fun _ => ()) [true, false]).need 1 () true ∧
        ∀ f, TightStep.web.need 1 f true <
          (TightStep.web.wholes (fun _ => ()) [true, false]).need 1 () true) ∧
      ∀ l, NotPassing.cycle.Balances (TightStep.web.withLevel l) →
        (TightStep.web.withLevel l).Dependent →
        ((TightStep.web.withLevel l).wholes (fun _ => ()) [true, false]).Dependent := by
  obtain ⟨balance, acting, taking, _, _, consumes, noReturn, _⟩ := relevelling_fails_where_slack
  have dep : TightStep.web.Dependent := by
    intro t f _ c _
    cases c <;> cases t <;> cases f <;> exact Nat.le_of_ble_eq_true rfl
  refine ⟨balance, acting, taking, dep, consumes, noReturn,
    ⟨⟨true, rfl, trivial⟩, ⟨true, rfl, Or.inl rfl⟩, Nat.zero_lt_two, fun _ => Nat.lt_succ_self 1⟩,
    ?_⟩
  apply Flow.Balances.wholes_dependent_of_no_slack (W := TightStep.web) (L := NotPassing.cycle)
    (q := fun _ => ()) (nd := (TightStep.web.wholes (fun _ => ()) [true, false]).need) balance dep
  intro t d c δ _ _ _ slack
  cases d
  change (TightStep.web.wholes (fun _ => ()) [true, false]).need t () c + δ ≤ TightStep.web.level t c
  rw [TightStep.summed]
  have pin := slack 0 c trivial (Or.inr rfl)
  cases c <;> exact pin

/-- **Dependence fails where more is taken than stands, every need a take.** Two formations share one
condition standing at one (`NotPassing.shared`), each needing a unit of it, and each takes a unit and
gives it back at every step (`GiveBack.flow`). The flow balances, only active formations give and take,
activity needs support, each formation requires, takes part in and takes from the condition, needing
no more than it takes; what is taken at each step exceeds the level; and activity does not need
support among the wholes under the summed reading. -/
theorem taking_beyond_what_stands :
    GiveBack.flow.Balances NotPassing.shared ∧ GiveBack.flow.Acting NotPassing.shared ∧
      GiveBack.flow.Taking NotPassing.shared ∧ NotPassing.shared.Dependent ∧
      (∀ t f, NotPassing.shared.requires t f () ∧ f ∈ GiveBack.flow.present t ∧
        0 < GiveBack.flow.take t f () ∧ NotPassing.shared.need t f () ≤ GiveBack.flow.take t f ()) ∧
      (∀ t, NotPassing.shared.level t () < GiveBack.flow.taken t ()) ∧
      ¬ (NotPassing.shared.wholes (fun _ => ()) [true, false]).Dependent :=
  ⟨fun _ _ => rfl, fun _ _ _ _ _ => trivial, fun _ _ _ _ _ => ⟨trivial, trivial⟩,
    support_does_not_pass.2.2.2.1,
    fun _ f => ⟨trivial, ListTests.mem_bools f, Nat.zero_lt_one, Nat.le_refl 1⟩,
    fun _ => Nat.lt_succ_self 1,
    support_does_not_pass.2.2.2.2.2⟩

end WholesLasting

end Becoming
