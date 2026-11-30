import Becoming.Interdependence

/-!
# Whole flows: a flow summed along a grouping into wholes

A grouping `q` puts each formation in a whole. The flow of the wholes lists the wholes as taking
part at every step and gives each whole, on each condition, what its members taking part take and
give, summed (`Flow.wholes`); netted, each whole is seen by its exchange with what lies beyond it
(`Flow.wholesNet`). The web of the wholes keeps the members' levels and
reads a whole as requiring, drawing on and active where one of its members is; its need of a
condition is a reading (`Web.wholesWith`), the summed reading adding the needs of a listed set of its
members (`Web.wholes`), the reading of the neediest taking what a whole's neediest member of a kind
requiring the condition needs (`Web.ReadsNeediest`). This module states, for the flow-wide premises of
the core's lasting laws, which pass from the members to the wholes' own flow, under which readings of a
whole's need, and which do not.

* **Summing loses and adds nothing.** Over wholes listed without repeats that hold the whole of
  every formation taking part, the wholes' totals are the formations' totals (`total_regroup`, from
  `total_single`). So what the wholes take from and give to a condition is what the formations do
  (`Flow.wholes_taken`, `Flow.wholes_given`).
* **Balance passes, exactly.** Over such wholes the wholes' flow balances on a family across a step
  exactly where the members' flow does (`Flow.wholes_balancesOn_iff`), and so at every step exactly
  where the members' does (`Flow.wholes_balances_iff`). The levels are the same, so premises reading
  levels only pass as they stand.
* **Acting and taking pass up.** A whole gives to or takes from a condition only through a member
  that does (`grouped_pos`). So only active wholes give where only active members give, and only active
  wholes take, from conditions they draw on, where the same holds of the members
  (`Flow.wholes_acting`, `Flow.wholes_taking`); no listing premise is needed. Not down, a whole being
  active through one member while another, inactive, may give (argued).
* **Feeding passes, as an image, and its closures pass one way.** A whole is fed by another at a step
  only through members (`Flow.wholes_fedBy_members`), and, where every formation taking part is in a
  listed whole, exactly where some member of the first is fed by some member of the second
  (`Flow.wholes_fedBy_iff`): a sum of naturals is positive exactly where a summand is. The listed wholes
  are closed under feeding in their own flow, since every giver there is a listed whole
  (`Flow.wholes_fedClosed`), and a region closed under feeding that is a union of wholes passes to the
  wholes holding it (`Flow.wholes_fedClosed_image`). Where every formation taking part is in a listed
  whole, a formation within another's feeding closure has its whole within the other's whole's closure
  in the wholes' own flow (`Flow.wholes_withinFeeding`, by the grammar's `«保之所闭»`), so where every
  two members of a list lie within each other's feeding closures, their wholes do. None of these reads
  a whole's need.
* **Dependence passes by the reading of a whole's need.** Up: a whole is supported at a step where it
  needs of each condition it requires nothing, or no more than some supported formation requiring it
  (`Web.supported_of_bound`); so where activity needs support among the formations, it does among the
  wholes under a reading by which an active whole needs of each condition it requires nothing, or no
  more than some active formation requiring it then needs (`Web.wholesWith_dependent`). For a reading
  that does not vary with the level the bound is exact: where it fails at a step, active whole and
  required condition, the need is positive and above every active requirer's, and setting that one
  level to one less than the whole's need keeps activity needing support among the formations and not
  among the wholes (`Web.dependence_fails_above`); exact for dependence alone, the levels free, not
  shown jointly with balance. Down: under a reading by which a whole needs at least what each of its
  active members needs, the members' dependence follows from the wholes' (`Web.supported_of_whole`,
  `Web.dependent_of_whole`). Under the reading of the neediest, a level meets a whole's need exactly where
  it meets each of its members' of that kind requiring the condition (`Web.wholesWith_met_iff`); with
  activity as the kind, a whole is supported at a step exactly where each of its active members is
  (`Web.wholesWith_supported_iff`). The summed reading covers every listed member
  (`Web.wholes_covers`), so under it support passes down to each listed member, and dependence where
  every active formation is listed; up it need not pass: wherever its need is positive and above every
  active requirer's, at the one level set by `Web.dependence_fails_above` the members stay dependent and
  the wholes do not, as for two members each needing one unit of a condition standing at one
  (`support_does_not_pass`). Under the summed reading, then, a whole's dependence is at least as strong
  as its listed members' and can be stronger.
* **Need read without activity passes under the reading of the neediest requirer.** With every
  formation as the kind, a whole's dependence is kept across a step exactly where each of its members
  requiring the condition keeps its own (`Web.wholesWith_kept_iff`); a condition is renewed, and
  consumed, for the wholes exactly where it is for the formations (`Web.wholesWith_renewed_iff`,
  `Web.wholesWith_consumed_iff`). A whole's broken dependence is a member's, and a condition lost for
  the wholes is lost for the formations (`Web.broken_of_whole`, `Web.lost_of_whole`); up these need not
  pass, a member's dependence breaking while another member's is unmet already (argued).
* **Counting passes by the size of the wholes.** The wholes' flow is never more without end: its takers
  are listed wholes (`Flow.wholes_not_more`, through `count_le_length`). Over wholes listed without
  repeats holding every formation taking part, members more without end leave no bound on how many
  members of each whole take (`Flow.More.wholes_unbounded`), and on a balanced flow no bound on what
  each whole gives the family a step (`Flow.More.wholes_no_capacity`). A bound `g` on what each
  formation gives passes as `g · m` where at most `m` members of each whole give
  (`Flow.wholes_capacity`), and not at `g` itself (`capacity_not_kept`).
* **Kinds pass through the grouping.** A whole gives nothing exactly where none of its present members
  does (`Flow.wholes_give_eq_zero_iff`), so a premise naming a kind of wholes is the members' premise
  for the kind their whole is of; read so, each whole consuming beyond its stock, none of whose kind
  renews its condition, is fed by a whole of another kind (`WhatLasts.wholes_fed_by_other_kinds`).
  Chains of shared needs join wholes, and so kinds, read either way in their own flow
  (`WhatLasts.wholes_shared_needs_join`), and two kinds every two of whose members share a need need
  not be one piece read forward (`WhatLasts.kinds_joined_not_forward`).
* **A certified drain and shared needs pass.** Over wholes listed without repeats holding every
  formation taking part: a drain certified among the members by a kind made of whole wholes is
  certified in the wholes' own flow by that kind, under a reading covering its givers, only the
  certificate passing (`WhatLasts.DrawGate.DrainedBy.wholes`); a shared need of two members whose
  wholes are listed is one of their wholes (`WhatLasts.SharesNeed.wholes`).
* **What does not pass, whatever the reading.** A whole can feed itself where no member does: two
  formations each giving to the other's condition and neither to its own make one whole that gives to
  a condition it requires (`exchange_feeds_whole_itself`). So a premise that no member gives to its own
  required condition does not pass to the whole; feeding reads no need.
* **Premises about particular formations** (what one formation consumes while active, that its feeders
  are unsupported, that it requires a condition at a gate) are supplied at the wholes' scale by whoever
  applies a law there. A whole's activity is any member's, so consumption while active asks every
  active member to take; premises reading support in negative position, as in
  `Flow.Balances.consumption_ends_with_feeders`, ask support to pass down while its `dependent` premise
  asks it to pass up, so such laws apply at the wholes' scale under a reading both bounded and covering
  (argued).
* **The netted flow sees a whole from outside.** It balances exactly where the summed flow does, on any
  web (`Flow.wholesNet_balancesOn_iff`, through `add_sub_exchange` and `book_iff`), and so where the
  members' does; it feeds only where the summed flow feeds (`Flow.wholesNet_fedBy`), so its closures lie
  within the summed flow's. It can hide feeding: two formations each taking from their own condition and
  giving to the other's make a whole fed by itself in the summed flow and by nothing in the netted one
  (`netting_hides_feeding`), so the members' laws of feeding and loops need not pass to it.
* **What is left.** Whether the dependence bound is exact jointly with balance; a witness that broken
  and lost dependence do not pass up.

So, argued from the statements: over wholes listed without repeats holding every formation taking part,
every theorem of the core whose premises are exactly balance, only active formations giving and
taking, and activity needing support holds of the wholes' own flow, applied to it, where the members'
flow and web meet those premises, under a reading bounded by an active requirer.

AI reading, not a theorem: a member's support reads its need as a threshold that the level meets,
which every formation requiring a condition can meet at once. Where a member's need of a condition it
does not require is zero, the summed reading, which counts every listed member, active or not, reads a
whole's need as the sum of its members' claims, the test for a condition shared out among them.
Rivalry in the flow is carried by what is taken; nothing ties the summed need to the takes, so this
stays a reading.

`Becoming.WhatLasts` applies the loops-in-time theorem and its plural
form to the wholes' own flow (`WhatLasts.wholes_flow_loops_in_time`,
`WhatLasts.wholes_flow_plural_loops_in_time`) and shows each loop of wholes read off the members to be
a loop of that flow (`WhatLasts.WholeLoopInTime.flow`). Natural-number amounts, discrete steps, a decided
equality of wholes; no axiom.
-/

namespace Becoming

variable {F C D : Type}

/-! ## Sums along a grouping -/

section Sums

variable [DecidableEq D]

/-- **Over wholes listed without repeats, an amount that is `v` at one listed whole and nothing at
the others totals `v`.** -/
theorem total_single : ∀ {ds : List D}, Distinct ds → ∀ {d : D}, d ∈ ds → ∀ v : Nat,
    total ds (fun e => if d = e then v else 0) = v
  | [], _, _, member, _ => nomatch member
  | e :: ds, ⟨fresh, distinct⟩, d, member, v => by
    show (if d = e then v else 0) + total ds (fun e => if d = e then v else 0) = v
    match decEq d e with
    | isTrue same =>
      rw [if_pos same, total_eq_zero (fun e' listed => if_neg (fun again : d = e' =>
        fresh (Eq.subst (motive := fun x => x ∈ ds) (again.symm.trans same) listed)))]
      rfl
    | isFalse other =>
      have inner : d ∈ ds := match member with
        | .head _ => absurd rfl other
        | .tail _ listed => listed
      rw [if_neg other, Nat.zero_add]
      exact total_single distinct inner v

/-- **Summing along a grouping loses and adds nothing.** Over wholes listed without repeats that
hold the whole of every listed formation, the wholes' totals of their members' amounts are the
formations' total. -/
theorem total_regroup {q : F → D} {ds : List D} (distinct : Distinct ds) (g : F → Nat) :
    ∀ {xs : List F}, (∀ f, f ∈ xs → q f ∈ ds) →
      total ds (fun d => total xs (fun f => if q f = d then g f else 0)) = total xs g
  | [], _ => total_zero ds
  | x :: xs, into => by
    have split : total ds (fun d => total (x :: xs) (fun f => if q f = d then g f else 0)) =
        total ds (fun d => if q x = d then g x else 0) +
          total ds (fun d => total xs (fun f => if q f = d then g f else 0)) :=
      total_add (fun d => if q x = d then g x else 0)
        (fun d => total xs (fun f => if q f = d then g f else 0)) ds
    rw [split, total_single distinct (into x (.head _)) (g x),
      total_regroup distinct g (fun f listed => into f (.tail _ listed))]
    rfl

end Sums

/-! ## The flow and web of the wholes -/

/-- **The flow of the wholes.** Every listed whole takes part at every step, taking from and giving
to each condition what its members taking part then take and give: summed, not netted. -/
def Flow.wholes [DecidableEq D] (L : Flow F C) (q : F → D) (ws : List D) : Flow D C :=
  ⟨fun _ => ws, fun t d c => total (L.present t) (fun f => if q f = d then L.take t f c else 0),
    fun t d c => total (L.present t) (fun f => if q f = d then L.give t f c else 0)⟩

/-- **The web of the wholes, under a reading of a whole's need.** The conditions stand at the
members' levels; a whole requires, draws on and is active where some formation grouped into it does;
its need of a condition at a step is read by `nd`. -/
def Web.wholesWith (W : Web F C) (q : F → D) (nd : Nat → D → C → Nat) : Web D C :=
  ⟨W.level, fun t d => ∃ f, q f = d ∧ W.active t f, fun t d c => ∃ f, q f = d ∧ W.requires t f c,
    nd, fun t d c => ∃ f, q f = d ∧ W.draws t f c⟩

/-- **The web of the wholes under the summed reading**: a whole's need of a condition is the summed
`need` of the listed `fs` grouped into it, whether or not each requires the condition. -/
def Web.wholes [DecidableEq D] (W : Web F C) (q : F → D) (fs : List F) : Web D C :=
  W.wholesWith q fun t d c => total fs (fun f => if q f = d then W.need t f c else 0)

section Passing

variable [DecidableEq D] {L : Flow F C} {W : Web F C} {q : F → D} {ws : List D}
  {nd : Nat → D → C → Nat}

/-- **An amount grouped into a whole is positive only through a member of it**: a positive total
of a grouped amount has a listed formation grouped into the whole at which the amount is positive. -/
theorem grouped_pos {xs : List F} {d : D} {g : F → Nat}
    (positive : 0 < total xs (fun f => if q f = d then g f else 0)) :
    ∃ f, f ∈ xs ∧ q f = d ∧ 0 < g f :=
  match total_pos _ positive with
  | ⟨f, listed, pos⟩ =>
    match decEq (q f) d with
    | isTrue same => ⟨f, listed, same, by rw [if_pos same] at pos; exact pos⟩
    | isFalse other => by rw [if_neg other] at pos; exact absurd pos (Nat.lt_irrefl 0)

/-- **What the wholes take is what the formations take.** -/
theorem Flow.wholes_taken (distinct : Distinct ws) {t : Nat}
    (into : ∀ f, f ∈ L.present t → q f ∈ ws) (c : C) : (L.wholes q ws).taken t c = L.taken t c :=
  total_regroup distinct (fun f => L.take t f c) into

/-- **What the wholes give is what the formations give.** -/
theorem Flow.wholes_given (distinct : Distinct ws) {t : Nat}
    (into : ∀ f, f ∈ L.present t → q f ∈ ws) (c : C) : (L.wholes q ws).given t c = L.given t c :=
  total_regroup distinct (fun f => L.give t f c) into

/-- **Balance passes, exactly.** Over wholes listed without repeats holding the whole of every
formation taking part across the step, the wholes' flow balances on a family exactly where the
members' flow does. -/
theorem Flow.wholes_balancesOn_iff (distinct : Distinct ws) {t : Nat}
    (into : ∀ f, f ∈ L.present t → q f ∈ ws) {cs : List C} :
    (L.wholes q ws).BalancesOn (W.wholesWith q nd) cs t ↔ L.BalancesOn W cs t := by
  constructor
  · intro balance c listed
    have kept := balance c listed
    rw [Flow.wholes_taken distinct into, Flow.wholes_given distinct into] at kept
    exact kept
  · intro balance c listed
    show W.level (t + 1) c + (L.wholes q ws).taken t c = W.level t c + (L.wholes q ws).given t c
    rw [Flow.wholes_taken distinct into, Flow.wholes_given distinct into]
    exact balance c listed

/-- **A whole is fed by another only through members**: where a whole is fed by another at a step,
some member of the first is fed there by some member of the second. -/
theorem Flow.wholes_fedBy_members {t : Nat} {d d' : D}
    (fed : (L.wholes q ws).FedBy (W.wholesWith q nd) (d, t) (d', t)) :
    ∃ f g, q f = d ∧ q g = d' ∧ L.FedBy W (f, t) (g, t) :=
  match fed with
  | ⟨_, c, ⟨f, named, required⟩, _, gives⟩ =>
    match grouped_pos (g := fun g => L.give t g c) gives with
    | ⟨g, present, same, positive⟩ => ⟨f, g, named, same, rfl, c, required, present, positive⟩

/-- **Feeding passes, as an image.** A whole is fed by another at a step exactly where some member
of the first is fed there by some member of the second, the giver's whole listed: a sum of naturals
is positive exactly where a summand is. -/
theorem Flow.wholes_fedBy_iff {t : Nat} (into : ∀ f, f ∈ L.present t → q f ∈ ws) {d d' : D} :
    (L.wholes q ws).FedBy (W.wholesWith q nd) (d, t) (d', t) ↔
      ∃ f g, q f = d ∧ q g = d' ∧ L.FedBy W (f, t) (g, t) :=
  ⟨Flow.wholes_fedBy_members, fun ⟨f, g, named, named', _, c, required, present, gives⟩ =>
    ⟨rfl, c, ⟨f, named, required⟩, named' ▸ into g present,
      total_pos_of_mem (q := fun g => if q g = d' then L.give t g c else 0) present
        (by show 0 < (if q g = d' then L.give t g c else 0); rw [if_pos named']; exact gives)⟩⟩

/-- **The listed wholes are closed under feeding in their own flow**: every giver there is a
listed whole. -/
theorem Flow.wholes_fedClosed : (L.wholes q ws).FedClosed (W.wholesWith q nd) (fun d => d ∈ ws) :=
  fun _ _ _ ⟨_, _, _, _, listed, _⟩ => listed

/-- **Balance passes, exactly, at every step**: `Flow.wholes_balancesOn_iff` at each step and
condition. -/
theorem Flow.wholes_balances_iff (distinct : Distinct ws)
    (into : ∀ t f, f ∈ L.present t → q f ∈ ws) :
    (L.wholes q ws).Balances (W.wholesWith q nd) ↔ L.Balances W :=
  ⟨fun balance t c => (Flow.wholes_balancesOn_iff (cs := [c]) distinct (into t)).mp
      (fun x _ => balance t x) c (.head _),
    fun balance t c => (Flow.wholes_balancesOn_iff (cs := [c]) distinct (into t)).mpr
      (fun x _ => balance t x) c (.head _)⟩

/-- **Only active wholes give, where only active members give**: a whole gives only through a member
that gives (`grouped_pos`), and that member is active. It passes up; not down, a whole being active
through one member while another, inactive, may give (argued). -/
theorem Flow.wholes_acting (acting : L.Acting W) : (L.wholes q ws).Acting (W.wholesWith q nd) :=
  fun t _ c _ gives =>
    match grouped_pos (g := fun f => L.give t f c) gives with
    | ⟨f, present, named, positive⟩ => ⟨f, named, acting t f c present positive⟩

/-- **Only active wholes take, and only from conditions they draw on, where the same holds of the
members** (up, as `Flow.wholes_acting`). -/
theorem Flow.wholes_taking (taking : L.Taking W) : (L.wholes q ws).Taking (W.wholesWith q nd) :=
  fun t _ c _ takes =>
    match grouped_pos (g := fun f => L.take t f c) takes with
    | ⟨f, present, named, positive⟩ =>
      match taking t f c present positive with
      | ⟨active, draws⟩ => ⟨⟨f, named, active⟩, ⟨f, named, draws⟩⟩

/-- **Feeding closures pass along the grouping, one way.** Where every formation taking part is in a
listed whole, a formation within another's feeding closure has its whole within the other's whole's
feeding closure in the wholes' own flow: each region of wholes closed under feeding there pulls back to
a region of formations closed under feeding (`Flow.wholes_fedBy_iff`). So where every two members of
a list lie within each other's feeding closures, their wholes do, in the wholes' own flow. The converse
need not hold: grouped into one whole, any formations are within that whole's closure (argued). -/
theorem Flow.wholes_withinFeeding (into : ∀ t f, f ∈ L.present t → q f ∈ ws) {f g : F}
    (within : L.WithinFeeding W f g) :
    (L.wholes q ws).WithinFeeding (W.wholesWith q nd) (q f) (q g) :=
  «保之所闭» (R := L.FedFrom W) q
    (fun x y ⟨t, fed⟩ => ⟨t, (Flow.wholes_fedBy_iff (into t)).mpr ⟨x, y, rfl, rfl, fed⟩⟩) within

/-- **A region closed under feeding that is a union of wholes passes to the wholes.** Where a region
of formations closed under feeding holds, with each formation, every formation of its whole, the wholes
holding a formation of the region are closed under feeding in the wholes' own flow: a whole feeding one
of them feeds it through members (`Flow.wholes_fedBy_members`), and the feeder lies in the region.
Where the region is not a union of wholes this need not hold, a whole holding a member outside the
region fed from outside it (argued). -/
theorem Flow.wholes_fedClosed_image {region : F → Prop} (closed : L.FedClosed W region)
    (whole : ∀ f g, q f = q g → region f → region g) :
    (L.wholes q ws).FedClosed (W.wholesWith q nd) (fun d => ∃ f, q f = d ∧ region f) :=
  fun _ _ ⟨f₀, named₀, inside⟩ ⟨t, fed⟩ =>
    match Flow.wholes_fedBy_members fed with
    | ⟨f, g, named, named', fedBy⟩ =>
      ⟨g, named', closed f g (whole f₀ f (named₀.trans named.symm) inside) ⟨t, fedBy⟩⟩

/-- **A whole gives nothing exactly where none of its present members gives.** -/
theorem Flow.wholes_give_eq_zero_iff {t : Nat} {d : D} {c : C} :
    (L.wholes q ws).give t d c = 0 ↔ ∀ f, f ∈ L.present t → q f = d → L.give t f c = 0 :=
  ⟨fun zero f present named => Nat.eq_zero_of_le_zero (Nat.le_trans
      (Nat.le_of_eq (if_pos named).symm)
      (Nat.le_trans (le_total_of_mem (q := fun g => if q g = d then L.give t g c else 0) present)
        (Nat.le_of_eq zero))),
    fun none => total_eq_zero fun f present => match decEq (q f) d with
      | isTrue named => by rw [if_pos named]; exact none f present named
      | isFalse other => by rw [if_neg other]⟩

/-- A quantity is positive at no more members of a list than the list has. -/
theorem count_le_length {α : Type} (g : α → Nat) : ∀ as : List α, count as g ≤ as.length
  | [] => Nat.le_refl 0
  | a :: as => Nat.le_trans (Nat.add_le_add (sign_le_one (g a)) (count_le_length g as))
      (Nat.le_of_eq (Nat.add_comm 1 as.length))

/-- **The wholes' flow is never more without end.** Its takers, and its renewers, are listed wholes,
so no more than the list has (`count_le_length`). -/
theorem Flow.wholes_not_more (cs : List C) : ¬ (L.wholes q ws).More cs :=
  fun more => match more (ws.length + 1) with
    | ⟨T, many⟩ => Nat.not_succ_le_self ws.length
        (Nat.le_trans (many T (Nat.le_refl T)) (count_le_length _ ws))

/-- **Members more without end make wholes without a bound on their taking members.** Over finitely
many wholes listed without repeats that hold every formation taking part, where the members are more
without end, no number bounds, at every step, how many members of each whole take from the family: the
members' takers are the sum over the wholes of each whole's taking members (`total_regroup`). -/
theorem Flow.More.wholes_unbounded {cs : List C} (more : L.More cs) (distinct : Distinct ws)
    (into : ∀ t f, f ∈ L.present t → q f ∈ ws) :
    ¬ ∃ m, ∀ t d, d ∈ ws →
      count (L.present t) (fun f => if q f = d then total cs (L.take t f) else 0) ≤ m :=
  fun ⟨m, sizes⟩ => match more (ws.length * m + 1) with
    | ⟨T, many⟩ =>
      have pieces : ∀ d, count (L.present T) (fun f => if q f = d then total cs (L.take T f) else 0) =
          total (L.present T) (fun f => if q f = d then sign (total cs (L.take T f)) else 0) :=
        fun d => total_congr (fun f => match decEq (q f) d with
          | isTrue named => by
              show sign (if q f = d then total cs (L.take T f) else 0) =
                (if q f = d then sign (total cs (L.take T f)) else 0)
              rw [if_pos named, if_pos named]
          | isFalse other => by
              show sign (if q f = d then total cs (L.take T f) else 0) =
                (if q f = d then sign (total cs (L.take T f)) else 0)
              rw [if_neg other, if_neg other]
              exact Nat.eq_zero_of_le_zero (sign_le 0)) _
      have regrouped : L.takers cs T = total ws (fun d =>
          count (L.present T) (fun f => if q f = d then total cs (L.take T f) else 0)) :=
        (total_regroup distinct (fun f => sign (total cs (L.take T f))) (into T)).symm.trans
          (total_congr (fun d => (pieces d).symm) ws)
      have bounded : L.takers cs T ≤ ws.length * m := by
        rw [regrouped]
        exact Nat.le_trans (total_le ws fun d listed => sizes T d listed)
          (Nat.le_of_eq ((total_congr (fun _ => (Nat.mul_one m).symm) ws).trans
            ((total_mul m (fun _ => 1) ws).trans
              ((congrArg (m * ·) (total_ones ws)).trans (Nat.mul_comm m ws.length)))))
      Nat.not_succ_le_self _ (Nat.le_trans (many T (Nat.le_refl T)) bounded)

/-- **A capacity passes to the wholes multiplied by how many members of a whole give.** Where each
formation gives a family at most `g` a step and at most `m` members of each whole give to it at each
step, each whole gives it at most `g · m` (`total_le_count`). At the same bound it need not pass
(`capacity_not_kept`). -/
theorem Flow.wholes_capacity {cs : List C} {g m : Nat} (capacity : L.Capacity cs g)
    (sizes : ∀ t d, d ∈ ws →
      count (L.present t) (fun f => if q f = d then total cs (L.give t f) else 0) ≤ m) :
    (L.wholes q ws).Capacity cs (g * m) :=
  fun t d listed =>
    have pieces : ∀ f, total cs (fun c => if q f = d then L.give t f c else 0) =
        (if q f = d then total cs (L.give t f) else 0) :=
      fun f => match decEq (q f) d with
        | isTrue named => by
            rw [if_pos named]
            exact total_congr (fun c => if_pos named) cs
        | isFalse other => by
            rw [if_neg other]
            exact (total_congr (fun c => if_neg other) cs).trans (total_zero cs)
    Nat.le_trans (Nat.le_of_eq ((total_swap (fun c f => if q f = d then L.give t f c else 0)
        (L.present t) cs).trans (total_congr pieces _)))
      (Nat.le_trans (total_le_count (L.present t) fun f present => match decEq (q f) d with
          | isTrue named => by rw [if_pos named]; exact capacity t f present
          | isFalse other => by rw [if_neg other]; exact Nat.zero_le g)
        (Nat.mul_le_mul_left g (sizes t d listed)))

/-- **Members more without end leave the wholes without any capacity.** Over finitely many wholes
listed without repeats that hold every formation taking part, on a balanced flow whose members are
more without end, no bound `g` caps what each whole gives the family a step: the wholes' renewers are
at most the list's length, and their replenishment, the members', is unbounded
(`Flow.More.replenishment_unbounded`). -/
theorem Flow.More.wholes_no_capacity {cs : List C} (balances : L.Balances W) (more : L.More cs)
    (distinct : Distinct ws) (into : ∀ t f, f ∈ L.present t → q f ∈ ws) (g : Nat) :
    ¬ (L.wholes q ws).Capacity cs g :=
  fun capacity => more.replenishment_unbounded balances (g * ws.length) 0 fun t _ =>
    Nat.le_trans (Nat.le_of_eq (total_congr (fun c => (Flow.wholes_given distinct (into t) c).symm) cs))
      (Nat.le_trans (Flow.replenishment_le capacity t)
        (Nat.mul_le_mul_left g (count_le_length _ ws)))

end Passing

/-! ## Readings of a whole's need -/

section Readings

variable {q : F → D} {W : Web F C} {nd : Nat → D → C → Nat}

/-- **Support passes up under a reading bounded by a supported requirer.** At a step, where a whole
needs of each condition it requires nothing, or no more than some supported formation requiring it
needs, the whole is supported there. -/
theorem Web.supported_of_bound {t : Nat} {d : D}
    (bound : ∀ c, (W.wholesWith q nd).requires t d c →
      nd t d c = 0 ∨ ∃ f, W.requires t f c ∧ W.Supported t f ∧ nd t d c ≤ W.need t f c) :
    (W.wholesWith q nd).Supported t d :=
  fun c requires =>
    match bound c requires with
    | .inl zero => by show nd t d c ≤ W.level t c; rw [zero]; exact Nat.zero_le _
    | .inr ⟨_, req, supported, le⟩ => Nat.le_trans le (supported c req)

/-- **Dependence passes up under a reading bounded by an active requirer.** Where activity needs
support among the formations, and an active whole needs of each condition it requires nothing, or no
more than some active formation requiring that condition then needs, activity needs support among
the wholes: that formation is supported (`Web.supported_of_bound`). -/
theorem Web.wholesWith_dependent (dependent : W.Dependent)
    (bounded : ∀ t d c, (W.wholesWith q nd).active t d → (W.wholesWith q nd).requires t d c →
      nd t d c = 0 ∨ ∃ f, W.active t f ∧ W.requires t f c ∧ nd t d c ≤ W.need t f c) :
    (W.wholesWith q nd).Dependent :=
  fun t d active => Web.supported_of_bound fun c requires =>
    match bounded t d c active requires with
    | .inl zero => .inl zero
    | .inr ⟨f, act, req, le⟩ => .inr ⟨f, req, dependent t f act, le⟩

/-- `W` with condition `c`'s level at step `t` set to `v`, all else kept. -/
def Web.withLevelAt [DecidableEq C] (W : Web F C) (t : Nat) (c : C) (v : Nat) : Web F C :=
  ⟨fun s x => if s = t ∧ x = c then v else W.level s x, W.active, W.requires, W.need, W.draws⟩

/-- **Dependence fails to pass under a reading above every active requirer.** Where activity needs
support among the formations, and at step `t` an active whole requiring `c` needs of it a positive
amount more than every active formation requiring `c` then needs, set `c`'s level at `t` to one less
than the whole's need, all else kept: activity still needs support among the formations, and not among
the wholes, the whole being unsupported there. With `Web.wholesWith_dependent`: where the reading's
bound fails at a step, active whole and required condition, the need is positive and above every active
requirer's, and setting that one level fails dependence among the wholes. So the bound is exact for a
reading that does not vary with the level, for dependence alone, the levels free; not shown jointly with
balance, which the set level may break. -/
theorem Web.dependence_fails_above [DecidableEq C] (dependent : W.Dependent) {t : Nat} {d : D}
    {c : C} (active : (W.wholesWith q nd).active t d) (requires : (W.wholesWith q nd).requires t d c)
    (positive : 0 < nd t d c)
    (above : ∀ f, W.active t f → W.requires t f c → W.need t f c < nd t d c) :
    (W.withLevelAt t c (nd t d c - 1)).Dependent ∧
      ¬ ((W.withLevelAt t c (nd t d c - 1)).wholesWith q nd).Dependent := by
  refine ⟨fun s f act x req => ?_, fun wholeDependent => ?_⟩
  · show W.need s f x ≤ (if s = t ∧ x = c then nd t d c - 1 else W.level s x)
    exact if here : s = t ∧ x = c then by
        rw [if_pos here]
        obtain ⟨rfl, rfl⟩ := here
        exact Nat.le_sub_one_of_lt (above f act req)
      else by
        rw [if_neg here]
        exact dependent s f act x req
  · have needs := wholeDependent t d active c requires
    change nd t d c ≤ (if t = t ∧ c = c then nd t d c - 1 else W.level t c) at needs
    rw [if_pos ⟨rfl, rfl⟩] at needs
    exact absurd needs (Nat.not_le_of_lt (Nat.sub_lt positive Nat.zero_lt_one))

/-- **Support passes down under a reading covering a member's need.** Where a whole needs of each
condition a member requires at least what that member needs, the member is supported wherever its
whole is. -/
theorem Web.supported_of_whole {t : Nat} {f : F}
    (covers : ∀ c, W.requires t f c → W.need t f c ≤ nd t (q f) c)
    (whole : (W.wholesWith q nd).Supported t (q f)) : W.Supported t f :=
  fun c requires => Nat.le_trans (covers c requires) (whole c ⟨f, rfl, requires⟩)

/-- **Dependence passes down under a reading covering every active member's need.** -/
theorem Web.dependent_of_whole
    (covers : ∀ t f c, W.active t f → W.requires t f c → W.need t f c ≤ nd t (q f) c)
    (whole : (W.wholesWith q nd).Dependent) : W.Dependent :=
  fun t f active => Web.supported_of_whole (covers t f · active) (whole t (q f) ⟨f, rfl, active⟩)

/-- **A reading of the neediest.** At step `t`, a whole `d`'s need of `c` is read as what its neediest
member of a kind `P` requiring `c` needs: it is nothing, or no more than one such member needs, and at
least what each such member needs. With `P` activity it is the reading for support; with every
formation, for a dependence read without activity. Where `P` and requiring are decided and each whole
has finitely many members, the most that such members need, and nothing where none does, meets it
(argued). -/
def Web.ReadsNeediest (W : Web F C) (q : F → D) (nd : Nat → D → C → Nat) (P : Nat → F → Prop)
    (t : Nat) (d : D) (c : C) : Prop :=
  (nd t d c = 0 ∨ ∃ f, q f = d ∧ P t f ∧ W.requires t f c ∧ nd t d c ≤ W.need t f c) ∧
    ∀ f, q f = d → P t f → W.requires t f c → W.need t f c ≤ nd t d c

/-- **Under a reading of the neediest, a level meets a whole's need exactly where it meets each of its
members'** of that kind requiring the condition. -/
theorem Web.wholesWith_met_iff {P : Nat → F → Prop} {t : Nat} {d : D} {c : C}
    (reads : W.ReadsNeediest q nd P t d c) (l : Nat) :
    nd t d c ≤ l ↔ ∀ f, q f = d → P t f → W.requires t f c → W.need t f c ≤ l :=
  ⟨fun le f named holds requires => Nat.le_trans (reads.2 f named holds requires) le,
    fun all => match reads.1 with
      | .inl zero => by rw [zero]; exact Nat.zero_le l
      | .inr ⟨f, named, holds, requires, le⟩ => Nat.le_trans le (all f named holds requires)⟩

/-- **Under a reading of its neediest active member, a whole is supported exactly where its active
members are** (`Web.wholesWith_met_iff` at each condition, with `P` activity). -/
theorem Web.wholesWith_supported_iff {t : Nat} {d : D}
    (reads : ∀ c, W.ReadsNeediest q nd W.active t d c) :
    (W.wholesWith q nd).Supported t d ↔ ∀ f, q f = d → W.active t f → W.Supported t f :=
  ⟨fun whole f named active c requires =>
      ((Web.wholesWith_met_iff (reads c) _).mp (whole c ⟨f, named, requires⟩)) f named active requires,
    fun members c _ => (Web.wholesWith_met_iff (reads c) _).mpr
      fun f named active requires => members f named active c requires⟩

/-- **Under a reading of its neediest requirer, a whole's dependence is kept across a step exactly where
each of its members requiring the condition keeps its own** (`Web.wholesWith_met_iff` at both
levels, with `P` every formation). -/
theorem Web.wholesWith_kept_iff {t : Nat} {d : D} {c : C}
    (reads : W.ReadsNeediest q nd (fun _ _ => True) t d c) :
    (W.wholesWith q nd).Kept t d c ↔ ∀ f, q f = d → W.requires t f c → W.Kept t f c :=
  ⟨fun ⟨now, next⟩ f named requires =>
      ⟨(Web.wholesWith_met_iff reads _).mp now f named trivial requires,
        (Web.wholesWith_met_iff reads _).mp next f named trivial requires⟩,
    fun kept => ⟨(Web.wholesWith_met_iff reads _).mpr fun f named _ requires =>
        (kept f named requires).1,
      (Web.wholesWith_met_iff reads _).mpr fun f named _ requires => (kept f named requires).2⟩⟩

/-- **Under a reading of the neediest requirer at every step, a condition is renewed for the wholes
exactly where it is for the formations**: every dependence on it is kept (`Web.wholesWith_kept_iff`). -/
theorem Web.wholesWith_renewed_iff {c : C}
    (reads : ∀ t d, W.ReadsNeediest q nd (fun _ _ => True) t d c) :
    (W.wholesWith q nd).Renewed c ↔ W.Renewed c :=
  ⟨fun renewed t g requires =>
      (Web.wholesWith_kept_iff (reads t (q g))).mp (renewed t (q g) ⟨g, rfl, requires⟩) g rfl requires,
    fun renewed t d _ => (Web.wholesWith_kept_iff (reads t d)).mpr fun f _ requires =>
      renewed t f requires⟩

/-- **Under a reading of the neediest requirer at every step, a condition is consumed for the wholes
exactly where it is for the formations**: a dependence on it, once held, met at no later step. -/
theorem Web.wholesWith_consumed_iff {c : C}
    (reads : ∀ t d, W.ReadsNeediest q nd (fun _ _ => True) t d c) :
    (W.wholesWith q nd).Consumed c ↔ W.Consumed c :=
  ⟨fun ⟨d, T, _, later⟩ => match (reads T d).1 with
      | .inl zero => absurd (later (T + 1) (Nat.lt_succ_self T))
          (by show ¬ W.level (T + 1) c < nd T d c; rw [zero]; exact Nat.not_lt_zero _)
      | .inr ⟨f, _, _, requires, le⟩ =>
        ⟨f, T, requires, fun t after => Nat.lt_of_lt_of_le (later t after) le⟩,
    fun ⟨g, T, requires, later⟩ => ⟨q g, T, ⟨g, rfl, requires⟩, fun t after =>
      Nat.lt_of_lt_of_le (later t after) ((reads T (q g)).2 g rfl trivial requires)⟩⟩

/-- **Under a reading of the neediest requirer, a whole's broken dependence is a member's.** Where a
whole's dependence on a condition is broken across a step, so is the dependence of a member requiring
it whose need bounds the whole's. Up it need not pass: a member's may break while another member's is
unmet already (argued). -/
theorem Web.broken_of_whole {t : Nat} {d : D} {c : C}
    (reads : W.ReadsNeediest q nd (fun _ _ => True) t d c)
    (broken : (W.wholesWith q nd).Broken t d c) :
    ∃ f, q f = d ∧ W.Broken t f c ∧ nd t d c ≤ W.need t f c :=
  match broken, reads.1 with
  | ⟨_, _, unmet⟩, .inl zero =>
    absurd unmet (by show ¬ W.level (t + 1) c < nd t d c; rw [zero]; exact Nat.not_lt_zero _)
  | ⟨_, met, unmet⟩, .inr ⟨f, named, _, requires, le⟩ =>
    ⟨f, named, ⟨requires, Nat.le_trans (reads.2 f named trivial requires) met,
      Nat.lt_of_lt_of_le unmet le⟩, le⟩

/-- **Under a reading of the neediest requirer, a condition lost for the wholes is lost for the
formations**: the member whose broken dependence bounds the whole's is never met again
(`Web.broken_of_whole`). -/
theorem Web.lost_of_whole {c : C} (reads : ∀ t d, W.ReadsNeediest q nd (fun _ _ => True) t d c)
    (lost : (W.wholesWith q nd).Lost c) : W.Lost c :=
  match lost with
  | ⟨d, T, broken, later⟩ => match Web.broken_of_whole (reads T d) broken with
    | ⟨f, _, broken', le⟩ => ⟨f, T, broken', fun t after => Nat.lt_of_lt_of_le (later t after) le⟩

/-- **The summed reading covers every listed member's need**: a summand is at most the total. So under
it support passes down to each listed member (`Web.supported_of_whole`), and dependence passes down
where every active formation is listed (`Web.dependent_of_whole`); up they need not
(`support_does_not_pass`, `Web.dependence_fails_above`). -/
theorem Web.wholes_covers [DecidableEq D] {fs : List F} {f : F} (listed : f ∈ fs) (t : Nat) (c : C) :
    W.need t f c ≤ (W.wholes q fs).need t (q f) c :=
  Nat.le_trans (Nat.le_of_eq (if_pos (rfl : q f = q f)).symm)
    (le_total_of_mem (q := fun g => if q g = q f then W.need t g c else 0) listed)

end Readings

/-! ## The netted flow of the wholes -/

section Netted

variable [DecidableEq D] {L : Flow F C} {q : F → D} {ws : List D}

/-- **The netted flow of the wholes.** Each listed whole takes from a condition what its members take
from it beyond what they give it, and gives what they give beyond what they take: the whole seen from
outside, by its exchange with what lies beyond it. -/
def Flow.wholesNet (L : Flow F C) (q : F → D) (ws : List D) : Flow D C :=
  ⟨fun _ => ws, fun t d c => (L.wholes q ws).take t d c - (L.wholes q ws).give t d c,
    fun t d c => (L.wholes q ws).give t d c - (L.wholes q ws).take t d c⟩

/-- Taking `a` and giving `b`, netted: what is taken with what is given beyond it is what is given
with what is taken beyond it. -/
theorem add_sub_exchange (a b : Nat) : a + (b - a) = b + (a - b) :=
  match Nat.le_total a b with
  | .inl le => (add_sub_of_le le).trans
      ((Nat.add_zero b).symm.trans (congrArg (b + ·) (sub_eq_zero_of_le le).symm))
  | .inr le => ((congrArg (a + ·) (sub_eq_zero_of_le le)).trans (Nat.add_zero a)).trans
      (add_sub_of_le le).symm

/-- Two ways of booking one change agree where the takes and gives differ alike. -/
theorem book_iff {after before taken given taken' given' : Nat}
    (alike : taken + given' = given + taken') :
    after + taken = before + given ↔ after + taken' = before + given' := by
  constructor
  · intro book
    apply add_right_cancel given
    rw [Nat.add_assoc, Nat.add_comm taken' given, ← alike, ← Nat.add_assoc, book, Nat.add_assoc,
      Nat.add_comm given given', ← Nat.add_assoc]
  · intro book
    apply add_right_cancel given'
    rw [Nat.add_assoc, alike, ← Nat.add_assoc, Nat.add_right_comm after given taken', book,
      Nat.add_right_comm before given' given]

/-- **The netted flow balances exactly where the summed one does**, on any web: across a step, per
condition, the summed take with the netted give is the summed give with the netted take
(`add_sub_exchange`), so the two book each level's change alike (`book_iff`). With
`Flow.wholes_balancesOn_iff` it balances exactly where the members' flow does. -/
theorem Flow.wholesNet_balancesOn_iff {V : Web D C} {cs : List C} {t : Nat} :
    (L.wholesNet q ws).BalancesOn V cs t ↔ (L.wholes q ws).BalancesOn V cs t :=
  have alike : ∀ c, (L.wholes q ws).taken t c + (L.wholesNet q ws).given t c =
      (L.wholes q ws).given t c + (L.wholesNet q ws).taken t c := fun c =>
    (total_add _ _ ws).symm.trans ((total_congr (fun d => add_sub_exchange
      ((L.wholes q ws).take t d c) ((L.wholes q ws).give t d c)) ws).trans (total_add _ _ ws))
  ⟨fun net c listed => (book_iff (alike c)).mpr (net c listed),
    fun summed c listed => (book_iff (alike c)).mp (summed c listed)⟩

/-- **The netted flow feeds only where the summed one does**: a whole giving beyond what it takes
gives. So its feeding closures lie within the summed flow's (`«所闭之单调»`). -/
theorem Flow.wholesNet_fedBy {V : Web D C} {a b : D × Nat}
    (fed : (L.wholesNet q ws).FedBy V a b) : (L.wholes q ws).FedBy V a b :=
  match fed with
  | ⟨same, c, requires, listed, gives⟩ =>
    ⟨same, c, requires, listed, Nat.lt_of_lt_of_le gives (Nat.sub_le _ _)⟩

end Netted

/-! ## What does not pass, whatever the reading, and what does not pass up -/

namespace NotPassing

/-- Two formations, each present at every step, giving one unit to the other's condition at step
zero and nothing to its own. -/
def exchange : Flow Bool Bool :=
  ⟨fun _ => [true, false], fun _ _ _ => 0, fun t f c => if t = 0 ∧ f ≠ c then 1 else 0⟩

/-- Each formation requires its own condition, which stands at one and of which it needs one unit;
it needs nothing of the other's. -/
def web : Web Bool Bool :=
  ⟨fun _ _ => 1, fun _ _ => True, fun _ f c => c = f, fun _ f c => if c = f then 1 else 0,
    fun _ _ _ => True⟩

/-- Two formations sharing one condition, which stands at one: each requires it and needs one unit
of it, and each is active. -/
def shared : Web Bool Unit :=
  ⟨fun _ _ => 1, fun _ _ => True, fun _ _ _ => True, fun _ _ _ => 1, fun _ _ _ => True⟩

/-- Two formations, each present at every step, each taking one unit a step from its own condition and
giving one unit a step to the other's. -/
def cycle : Flow Bool Bool :=
  ⟨fun _ => [true, false], fun _ f c => if c = f then 1 else 0, fun _ f c => if f ≠ c then 1 else 0⟩

end NotPassing

open NotPassing in
/-- **A whole can feed itself where no member does.** Two formations each give to the other's
condition at step zero and neither to its own: neither is fed by itself at any step, and the whole
they make is fed by itself at step zero. So a premise that no member gives to its own condition
does not pass to the whole. -/
theorem exchange_feeds_whole_itself :
    (∀ f, ¬ exchange.FedFrom web f f) ∧
      (exchange.wholes (fun _ => ()) [()]).FedBy (web.wholes (fun _ => ()) [true, false])
        ((), 0) ((), 0) := by
  refine ⟨fun f ⟨t, _, c, required, _, gives⟩ => ?_, ?_⟩
  · change c = f at required
    subst required
    change 0 < (if t = 0 ∧ c ≠ c then 1 else 0) at gives
    rw [if_neg (fun both => both.2 rfl)] at gives
    exact Nat.lt_irrefl 0 gives
  · refine (Flow.wholes_fedBy_iff (fun _ _ => .head _)).mpr ⟨false, true, rfl, rfl, rfl, false, rfl,
      .head _, ?_⟩
    show 0 < (if 0 = 0 ∧ true ≠ false then 1 else 0)
    rw [if_pos ⟨rfl, fun same => Bool.noConfusion same⟩]
    exact Nat.zero_lt_one

open NotPassing in
/-- **Support does not pass up under the summed reading.** Two formations share one condition standing
at one, and each needs one unit of it: each is supported. The whole they make is active and needs two
units, so it is not supported, and a premise that activity needs support (`Web.Dependent`) does not
pass up to the whole under the summed reading (`Web.wholes`), whose need of two exceeds each member's
need of one: the setting of `Web.dependence_fails_above`, at a level one less than the whole's need,
so a witness that the summed reading meets that theorem's premises. Down it passes
(`Web.wholes_covers`). -/
theorem support_does_not_pass :
    (∀ t f, shared.Supported t f) ∧ (shared.wholes (fun _ => ()) [true, false]).active 0 () ∧
      ¬ (shared.wholes (fun _ => ()) [true, false]).Supported 0 () := by
  refine ⟨fun _ _ _ _ => Nat.le_refl 1, ⟨true, rfl, trivial⟩, fun supported => ?_⟩
  have needs := supported () ⟨true, rfl, trivial⟩
  change total [true, false] (fun f => if () = () then 1 else 0) ≤ 1 at needs
  rw [if_pos rfl] at needs
  exact Nat.lt_irrefl 1 (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) needs)

open NotPassing in
/-- **A capacity need not pass at the same bound.** Each of the exchange's two formations gives the
two conditions together at most one unit a step; the whole they make gives two at step zero. -/
theorem capacity_not_kept :
    exchange.Capacity [true, false] 1 ∧
      ¬ (exchange.wholes (fun _ => ()) [()]).Capacity [true, false] 1 := by
  refine ⟨fun t f _ => ?_, fun capacity => ?_⟩
  · cases f
    · show (if t = 0 ∧ false ≠ true then 1 else 0) + ((if t = 0 ∧ false ≠ false then 1 else 0) + 0) ≤ 1
      rw [if_neg (fun both : t = 0 ∧ false ≠ false => both.2 rfl)]
      exact if here : t = 0 ∧ false ≠ true then by rw [if_pos here]; decide else by rw [if_neg here]; decide
    · show (if t = 0 ∧ true ≠ true then 1 else 0) + ((if t = 0 ∧ true ≠ false then 1 else 0) + 0) ≤ 1
      rw [if_neg (fun both : t = 0 ∧ true ≠ true => both.2 rfl)]
      exact if here : t = 0 ∧ true ≠ false then by rw [if_pos here]; decide else by rw [if_neg here]; decide
  · exact absurd (capacity 0 () (.head _)) (by decide)

open NotPassing in
/-- **Netting can hide feeding.** Two formations each take a unit a step from their own condition and
give one to the other's: the flow balances and each is fed by the other at every step. Summed into one
whole, the whole is fed by itself at every step; netted, it takes and gives nothing, so it is fed by
nothing, though the netted flow balances too (`Flow.wholesNet_balancesOn_iff`). The netted flow sees a
whole by its exchange with what lies beyond it, and a whole whose inner exchange closes on itself
does not appear. -/
theorem netting_hides_feeding :
    cycle.Balances web ∧ (∀ t f, cycle.FedBy web (f, t) (!f, t)) ∧
      (∀ t, (cycle.wholes (fun _ => ()) [()]).FedBy (web.wholes (fun _ => ()) [true, false])
        ((), t) ((), t)) ∧
      (cycle.wholesNet (fun _ => ()) [()]).Balances (web.wholes (fun _ => ()) [true, false]) ∧
      ∀ t a, ¬ (cycle.wholesNet (fun _ => ()) [()]).FedBy (web.wholes (fun _ => ()) [true, false])
        ((), t) a := by
  have balances : cycle.Balances web := fun _ c => by cases c <;> rfl
  have fed : ∀ t f, cycle.FedBy web (f, t) (!f, t) := fun t f => by
    cases f
    · exact ⟨rfl, false, rfl, .head _, Nat.zero_lt_one⟩
    · exact ⟨rfl, true, rfl, .tail _ (.head _), Nat.zero_lt_one⟩
  refine ⟨balances, fed, fun t => (Flow.wholes_fedBy_iff (fun _ _ => .head _)).mpr
      ⟨true, false, rfl, rfl, fed t true⟩, fun t c => ?_, fun _ ⟨⟨⟩, _⟩ ⟨_, c, _, _, gives⟩ => ?_⟩
  · exact (Flow.wholesNet_balancesOn_iff (cs := [c])).mpr
      ((Flow.wholes_balancesOn_iff (ws := [()])
        (show Distinct [()] from ⟨(fun none => nomatch none), trivial⟩)
        (fun _ _ => .head _)).mpr (fun x _ => balances t x)) c (.head _)
  · cases c <;> exact absurd gives (Nat.lt_irrefl 0)

end Becoming
