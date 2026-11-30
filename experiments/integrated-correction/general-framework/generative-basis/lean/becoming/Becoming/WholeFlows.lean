import Becoming.Interdependence

/-!
# Whole flows: a flow summed along a grouping into wholes

A grouping `q` puts each formation in a whole. The flow of the wholes lists the wholes as taking
part at every step and gives each whole, on each condition, what its members taking part take and
give, summed (`Flow.wholes`), or netting, on each condition, what its members give against what they
take (`Flow.wholesNet`); where the listed wholes change from step to step, the grouping fixed, they
arise (`Flow.wholesAlong`, of which `Flow.wholes` is the constant case). The web of the wholes keeps the members' levels and
reads a whole as requiring, drawing on and active where one of its members is; its need of a
condition is a reading (`Web.wholesWith`), the summed reading adding the needs of a listed set of its
members (`Web.wholes`). A reading may be bounded by a member of a kind requiring the condition
(`Web.NeedBounded`), cover every such member (`Web.NeedCovers`), or both, the reading of the neediest
(`Web.ReadsNeediest`). This module states, for the flow-wide premises of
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
  a whole's need. A member's positive amount makes its whole's positive (`grouped_pos_of_mem`).
* **Dependence passes by the reading of a whole's need.** Up: a whole is supported at a step where it
  needs of each condition it requires nothing, or no more than some supported formation requiring it
  (`Web.supported_of_bound`); so where activity needs support among the formations, it does among the
  wholes under a reading by which an active whole needs of each condition it requires nothing, or no
  more than some active formation requiring it then needs (`Web.wholesWith_dependent`). For a reading
  that does not vary with the level the bound is exact: where it fails at a step, active whole and
  required condition, the need is positive and above every active requirer's, and setting that one
  level to one less than the whole's need keeps activity needing support among the formations and not
  among the wholes (`Web.dependence_fails_above`, a law of webs alone, changing one level). Keeping only
  the step's data, the failure holds under the same reading jointly with balance and with only active
  formations giving and taking: frozen at the step, the web with a flow exchanging nothing balances,
  only active formations give and take (nothing being given or taken), activity needs support among the
  formations and not among the wholes (`Web.dependence_fails_frozen`, through `Flow.idle` and
  `Web.frozenAt`); nothing is consumed there, so the failure jointly with a composition that consumes is
  not shown. Under the summed reading, two members of one shared condition meet its premises
  (`support_does_not_pass`). Down: under a reading by which a whole needs at least what each of its
  active members needs, the members' dependence follows from the wholes' (`Web.supported_of_whole`,
  `Web.dependent_of_whole`). Under the reading of its neediest active member, a whole is supported at a
  step exactly where each of its active members is (`Web.wholesWith_supported_iff`). The summed reading
  covers every listed member
  (`Web.wholes_covers`), so under it support passes down to each listed member, and dependence where
  every active formation is listed; up it need not pass: wherever its need is positive and above every
  active requirer's, at the one level set by `Web.dependence_fails_above` the members stay dependent and
  the wholes do not, as for two members each needing one unit of a condition standing at one
  (`support_does_not_pass`). Under the summed reading, then, a whole's dependence is at least as strong
  as its listed members' and can be stronger.
* **A level read against a whole, by halves.** Under a bounded reading a level meeting each member's
  need meets the whole's, and a level short of the whole's is short of a member's
  (`Web.met_of_bounded`, `Web.unmet_of_bounded`, through `Web.NeedBounded.attained`: a positive bounded
  need is at most some member's); under a covering reading the converse two (`Web.met_of_covers`,
  `Web.unmet_of_covers`). So, for members of any kind requiring the condition: a kept dependence passes
  down under a covering reading and up under a bounded one (`Web.kept_of_whole`, `Web.wholesWith_kept`);
  a renewed condition likewise, the readings holding at every whole and step (`Web.renewed_of_whole`,
  `Web.wholesWith_renewed`); a consumed condition the other way, down under bounded readings and up
  under covering ones (`Web.consumed_of_whole`, `Web.wholesWith_consumed`). The summed reading over a
  list holding every formation requiring the condition covers, with the kind being listed
  (`Web.wholes_covers`), so under it kept and renewed pass down and consumed up (argued from the
  statements). Under the reading of the neediest of a kind, a whole's dependence is broken across a
  step exactly where each of its members of the kind requiring the condition is met at the step and one
  of their dependences is broken (`Web.wholesWith_broken_iff`), and a condition is lost for the wholes
  exactly where some member's dependence is broken and never met again at a step at which every other
  member of its whole of the kind requiring it is met, the reading holding at every whole and step, and
  "never met again" read against that step's need (`Web.wholesWith_lost_iff`); without that, a member's
  loss need not be its whole's (`loss_not_lifted`). Under a reading only attaining a positive need at a
  requiring member, a condition lost for the wholes is lost for the formations (`Web.lost_of_whole`). The dependence laws above keep their own premises: `Web.supported_of_bound`'s
  bounding formation need not be a member of the whole, so they are not cases of these.
* **Counting.** The wholes' flow is never more without end, by construction: it lists the same finitely
  many wholes at every step (`Flow.wholes_not_more`, the case of `Flow.not_more_of_bounded`), so laws
  premised on more without end are vacuous at the scale of wholes over one list. Over wholes listed without repeats
  holding every formation taking part, the members' takers are the sum over the wholes of each whole's
  taking members (`Flow.wholes_takers_regroup`), so where the members are more without end no one number
  bounds, for every listed whole at every step, how many of its members take
  (`Flow.More.wholes_unbounded`); on a balanced flow no one bound caps what every whole gives the family
  at every step (`Flow.More.wholes_no_capacity`). Where the wholes arise, listed without repeats at each
  step and holding every formation then taking part, taking, giving, balance and feeding pass step by
  step (`Flow.wholesAlong_taken`, `Flow.wholesAlong_given`, `Flow.wholesAlong_balancesOn_iff`,
  `Flow.wholesAlong_fedBy_iff`), and members more without end make wholes with a bound on their taking
  members more without end: the members' takers are at most that bound times the wholes'
  (`Flow.More.wholesAlong_more`). So no one bound holds on the wholes' taking members, or the wholes
  multiply without end; the bound over one list is its case (`Flow.More.wholes_unbounded`, with
  `Flow.wholes_not_more`). Upper bounds pass: no more wholes take, or give, than
  formations do (`Flow.wholes_takers_le`, `Flow.wholes_renewers_le`, through `count_grouped_le`). A bound
  `g` on what each formation gives passes as `g · m` where at most `m` members of each whole give
  (`Flow.wholes_capacity`, through `total_grouped_swap`), and need not pass at `g` itself
  (`capacity_not_kept`).
* **Kinds.** A whole gives nothing exactly where none of its members taking part does
  (`Flow.wholes_give_eq_zero_iff`), so the premise that none of a kind gives to a condition, for a kind
  of wholes, is that premise for the members whose whole is of the kind. A member's balance and
  consumption at a step are its whole's (`WhatLasts.wholes_at_member`), so the members' lasting
  premises pass at representatives (`WhatLasts.wholes_lasting_premises`). Over wholes listed without
  repeats, each holding a representative that consumes a balanced condition beyond its starting stock
  on its stretch, every formation taking part there in a listed whole, where no formation taking part
  whose whole is of a listed whole's kind gives to its representative's condition on the stretch,
  every listed whole is fed by a whole of another kind and reached from a loop of wholes changing kind
  at every link (`WhatLasts.wholes_fed_by_other_kinds`, `WhatLasts.wholes_kinds_loop`). Over wholes
  listed without repeats holding every formation taking part and every listed member, chains of shared
  needs join wholes, and so kinds, read either way in their own flow
  (`WhatLasts.wholes_shared_needs_join`); two kinds every two of whose members share a need need not be
  one piece read forward (`WhatLasts.kinds_joined_not_forward`).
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
* **The netted flow.** It balances exactly where the summed flow does, on any web
  (`Flow.wholesNet_balancesOn_iff`, through `add_sub_turn` and `book_iff`), and so, over wholes listed
  without repeats holding every formation taking part and on a web keeping the members' levels, where
  the members' does. It feeds only where the summed flow feeds (`Flow.wholesNet_fedBy`), so its feeding
  closures lie within the summed flow's (`Flow.wholesNet_withinFeeding`). It can hide feeding within a
  whole: two formations each taking from their own condition and giving to the other's make a whole
  fed by itself in the summed flow and by nothing in the netted one, the netted flow still balancing
  and the netted whole taking nothing (`netting_hides_feeding`), so the consuming premise of the lasting
  laws does not pass to it; and between wholes, each formation its own whole: one giving back what it
  takes feeds another in the summed flow and nothing in the netted one
  (`netting_hides_feeding_between`). Of the lasting premises, then, balance passes to the netted flow
  and consumption and feeding need not; its loops in time are loops of the summed flow
  (`WhatLasts.wholesNet_loop_in_time`). Netted into one whole of everything, on a step where a condition
  balances, the whole takes its fall and gives its rise (`Flow.wholesNet_of_all`), the balance equation
  read through truncated subtraction: the amounts of the levelling flow, which balances on any web
  (`Flow.levelling`, `Flow.levelling_balances`). Read as a whole seen from outside, by its exchange with
  what lies beyond it: a reading, not a theorem, since netting cancels a whole's gives against its takes
  on a condition whether or not the counterpart lies within the whole.
* **What is left.** A grouping that changes with the step: its per-step laws and counting hold verbatim
  (argued), leaving the identity of a whole across steps, its closures and loops in time; joining read
  forward in time; the lasting laws beyond loops and kinds stated of the wholes' own flow, and the
  dependence failure jointly with a composition that consumes; how wholes are founded.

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
a loop of that flow (`WhatLasts.WholeLoopInTime.flow`) and, where every formation taking part or
requiring a condition is a member, each loop of that flow to be one read off the members
(`WhatLasts.WholeLoopInTime.of_flow`); loops of the netted flow are loops of the summed flow
(`WhatLasts.wholesNet_loop_in_time`); and where every formation taking part is a member, giving only
to what one requires passes to the wholes (`WhatLasts.GivesOnlyNeeded.wholes`). Natural-number
amounts, discrete steps, a decided equality of wholes; no axiom.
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

/-- **The flow of wholes that arise.** The wholes listed at a step take part at that step, each taking
from and giving to each condition what its members taking part then take and give: summed, not
netted. -/
def Flow.wholesAlong [DecidableEq D] (L : Flow F C) (q : F → D) (ws : Nat → List D) : Flow D C :=
  ⟨ws, fun t d c => total (L.present t) (fun f => if q f = d then L.take t f c else 0),
    fun t d c => total (L.present t) (fun f => if q f = d then L.give t f c else 0)⟩

/-- **The flow of the wholes**: the flow of wholes listed alike at every step. -/
def Flow.wholes [DecidableEq D] (L : Flow F C) (q : F → D) (ws : List D) : Flow D C :=
  L.wholesAlong q (fun _ => ws)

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

/-- **A member's positive amount makes its whole's grouped amount positive**: the converse of
`grouped_pos`. -/
theorem grouped_pos_of_mem {xs : List F} {d : D} {g : F → Nat} {f : F} (listed : f ∈ xs)
    (named : q f = d) (positive : 0 < g f) : 0 < total xs (fun f => if q f = d then g f else 0) :=
  total_pos_of_mem (q := fun f => if q f = d then g f else 0) listed
    (by show 0 < (if q f = d then g f else 0); rw [if_pos named]; exact positive)

/-- **What the wholes take is what the formations take**, at a step, over the wholes listed then
without repeats holding every formation then taking part. -/
theorem Flow.wholesAlong_taken {ws : Nat → List D} {t : Nat} (distinct : Distinct (ws t))
    (into : ∀ f, f ∈ L.present t → q f ∈ ws t) (c : C) :
    (L.wholesAlong q ws).taken t c = L.taken t c :=
  total_regroup distinct (fun f => L.take t f c) into

/-- **What the wholes give is what the formations give**, as `Flow.wholesAlong_taken`. -/
theorem Flow.wholesAlong_given {ws : Nat → List D} {t : Nat} (distinct : Distinct (ws t))
    (into : ∀ f, f ∈ L.present t → q f ∈ ws t) (c : C) :
    (L.wholesAlong q ws).given t c = L.given t c :=
  total_regroup distinct (fun f => L.give t f c) into

/-- `Flow.wholesAlong_taken` over one list. -/
theorem Flow.wholes_taken (distinct : Distinct ws) {t : Nat}
    (into : ∀ f, f ∈ L.present t → q f ∈ ws) (c : C) : (L.wholes q ws).taken t c = L.taken t c :=
  Flow.wholesAlong_taken (ws := fun _ => ws) distinct into c

/-- `Flow.wholesAlong_given` over one list. -/
theorem Flow.wholes_given (distinct : Distinct ws) {t : Nat}
    (into : ∀ f, f ∈ L.present t → q f ∈ ws) (c : C) : (L.wholes q ws).given t c = L.given t c :=
  Flow.wholesAlong_given (ws := fun _ => ws) distinct into c

/-- **Balance passes, exactly, step by step.** Over the wholes listed at a step without repeats,
holding every formation then taking part, the wholes' flow balances on a family across the step exactly
where the members' flow does. -/
theorem Flow.wholesAlong_balancesOn_iff {ws : Nat → List D} {t : Nat} (distinct : Distinct (ws t))
    (into : ∀ f, f ∈ L.present t → q f ∈ ws t) {cs : List C} :
    (L.wholesAlong q ws).BalancesOn (W.wholesWith q nd) cs t ↔ L.BalancesOn W cs t := by
  constructor
  · intro balance c listed
    have kept := balance c listed
    rw [Flow.wholesAlong_taken distinct into, Flow.wholesAlong_given distinct into] at kept
    exact kept
  · intro balance c listed
    show W.level (t + 1) c + (L.wholesAlong q ws).taken t c =
      W.level t c + (L.wholesAlong q ws).given t c
    rw [Flow.wholesAlong_taken distinct into, Flow.wholesAlong_given distinct into]
    exact balance c listed

/-- **Balance passes, exactly**: `Flow.wholesAlong_balancesOn_iff` over one list. -/
theorem Flow.wholes_balancesOn_iff (distinct : Distinct ws) {t : Nat}
    (into : ∀ f, f ∈ L.present t → q f ∈ ws) {cs : List C} :
    (L.wholes q ws).BalancesOn (W.wholesWith q nd) cs t ↔ L.BalancesOn W cs t :=
  Flow.wholesAlong_balancesOn_iff (ws := fun _ => ws) distinct into

/-- **A whole is fed by another only through members**: where a whole is fed by another at a step,
some member of the first is fed there by some member of the second, whatever wholes are listed. -/
theorem Flow.wholes_fedBy_members {ws : Nat → List D} {t : Nat} {d d' : D}
    (fed : (L.wholesAlong q ws).FedBy (W.wholesWith q nd) (d, t) (d', t)) :
    ∃ f g, q f = d ∧ q g = d' ∧ L.FedBy W (f, t) (g, t) :=
  match fed with
  | ⟨_, c, ⟨f, named, required⟩, _, gives⟩ =>
    match grouped_pos (g := fun g => L.give t g c) gives with
    | ⟨g, present, same, positive⟩ => ⟨f, g, named, same, rfl, c, required, present, positive⟩

/-- **Feeding passes, as an image, step by step.** A whole is fed by another at a step exactly where
some member of the first is fed there by some member of the second, the giver's whole listed at that
step: a sum of naturals is positive exactly where a summand is. -/
theorem Flow.wholesAlong_fedBy_iff {ws : Nat → List D} {t : Nat}
    (into : ∀ f, f ∈ L.present t → q f ∈ ws t) {d d' : D} :
    (L.wholesAlong q ws).FedBy (W.wholesWith q nd) (d, t) (d', t) ↔
      ∃ f g, q f = d ∧ q g = d' ∧ L.FedBy W (f, t) (g, t) :=
  ⟨Flow.wholes_fedBy_members, fun ⟨f, g, named, named', _, c, required, present, gives⟩ =>
    ⟨rfl, c, ⟨f, named, required⟩, named' ▸ into g present,
      grouped_pos_of_mem (g := fun g => L.give t g c) present named' gives⟩⟩

/-- **Feeding passes, as an image**: `Flow.wholesAlong_fedBy_iff` over one list. -/
theorem Flow.wholes_fedBy_iff {t : Nat} (into : ∀ f, f ∈ L.present t → q f ∈ ws) {d d' : D} :
    (L.wholes q ws).FedBy (W.wholesWith q nd) (d, t) (d', t) ↔
      ∃ f g, q f = d ∧ q g = d' ∧ L.FedBy W (f, t) (g, t) :=
  Flow.wholesAlong_fedBy_iff (ws := fun _ => ws) into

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
theorem Flow.wholes_acting {ws : Nat → List D} (acting : L.Acting W) :
    (L.wholesAlong q ws).Acting (W.wholesWith q nd) :=
  fun t _ c _ gives =>
    match grouped_pos (g := fun f => L.give t f c) gives with
    | ⟨f, present, named, positive⟩ => ⟨f, named, acting t f c present positive⟩

/-- **Only active wholes take, and only from conditions they draw on, where the same holds of the
members** (up, as `Flow.wholes_acting`). -/
theorem Flow.wholes_taking {ws : Nat → List D} (taking : L.Taking W) :
    (L.wholesAlong q ws).Taking (W.wholesWith q nd) :=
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
    (fun x y ⟨t, fed⟩ => «缘在所闭» ⟨t, (Flow.wholes_fedBy_iff (into t)).mpr ⟨x, y, rfl, rfl, fed⟩⟩)
    within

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

/-- **The wholes' flow is never more without end**, by construction: it lists the same finitely many
wholes at every step (`Flow.not_more_of_bounded`, `count_le_length`), so laws premised on more without
end are vacuous at the scale of wholes over one list. Where the list varies with the step
(`Flow.wholesAlong`) the wholes can be more without end (`Flow.More.wholesAlong_more`). -/
theorem Flow.wholes_not_more (cs : List C) : ¬ (L.wholes q ws).More cs :=
  Flow.not_more_of_bounded (fun _ => count_le_length _ ws)

/-- **The members' takers are the sum over the wholes of each whole's taking members**, over wholes
listed without repeats that hold every formation taking part (`total_regroup`). -/
theorem Flow.wholes_takers_regroup {cs : List C} (distinct : Distinct ws) {t : Nat}
    (into : ∀ f, f ∈ L.present t → q f ∈ ws) :
    L.takers cs t = total ws (fun d =>
      count (L.present t) (fun f => if q f = d then total cs (L.take t f) else 0)) :=
  (total_regroup distinct (fun f => sign (total cs (L.take t f))) into).symm.trans
    (total_congr (fun d => total_congr (fun f => match decEq (q f) d with
        | isTrue named => by
            show (if q f = d then sign (total cs (L.take t f)) else 0) =
              sign (if q f = d then total cs (L.take t f) else 0)
            rw [if_pos named, if_pos named]
        | isFalse other => by
            show (if q f = d then sign (total cs (L.take t f)) else 0) =
              sign (if q f = d then total cs (L.take t f) else 0)
            rw [if_neg other, if_neg other]
            exact (Nat.eq_zero_of_le_zero (sign_le 0)).symm) _) ws)

/-- **A whole's amount on a family is the sum of its members' amounts on it**: totals over conditions
and members taken in either order (`total_swap`). -/
theorem total_grouped_swap {xs : List F} {d : D} (g : F → C → Nat) (cs : List C) :
    total cs (fun c => total xs (fun f => if q f = d then g f c else 0)) =
      total xs (fun f => if q f = d then total cs (g f) else 0) :=
  (total_swap (fun c f => if q f = d then g f c else 0) xs cs).trans
    (total_congr (fun f => match decEq (q f) d with
      | isTrue named => by
          rw [if_pos named]
          exact total_congr (fun c => if_pos named) cs
      | isFalse other => by
          rw [if_neg other]
          exact (total_congr (fun c => if_neg other) cs).trans (total_zero cs)) xs)

/-- A positive total has a sign no more than how many of its summands are positive. -/
theorem sign_total_le_count {α : Type} (h : α → Nat) (as : List α) : sign (total as h) ≤ count as h :=
  match Nat.eq_zero_or_pos (total as h) with
  | .inl zero => by rw [zero]; exact Nat.le_trans (sign_le 0) (Nat.zero_le _)
  | .inr positive => match total_pos as positive with
    | ⟨_, listed, pos⟩ => Nat.le_trans (sign_le_one _)
        (Nat.le_trans (Nat.le_of_eq (sign_eq_one pos).symm)
          (le_total_of_mem (q := fun a => sign (h a)) listed))

/-- **Grouping counts no more than it groups.** Over wholes listed without repeats that hold every
listed formation, the wholes at which a grouped amount is positive are no more than the formations at
which it is (`sign_total_le_count`, `total_regroup`). -/
theorem count_grouped_le {xs : List F} (distinct : Distinct ws) (into : ∀ f, f ∈ xs → q f ∈ ws)
    (h : F → Nat) :
    count ws (fun d => total xs (fun f => if q f = d then h f else 0)) ≤ count xs h :=
  Nat.le_trans (total_le ws fun d _ => Nat.le_trans (sign_total_le_count _ xs)
      (Nat.le_of_eq (total_congr (fun f => match decEq (q f) d with
        | isTrue named => by
            show sign (if q f = d then h f else 0) = (if q f = d then sign (h f) else 0)
            rw [if_pos named, if_pos named]
        | isFalse other => by
            show sign (if q f = d then h f else 0) = (if q f = d then sign (h f) else 0)
            rw [if_neg other, if_neg other]
            exact Nat.eq_zero_of_le_zero (sign_le 0)) xs)))
    (Nat.le_of_eq (total_regroup distinct (fun f => sign (h f)) into))

/-- **Upper bounds on takers pass to the wholes**: over wholes listed without repeats holding every
formation taking part, no more wholes take from a family than formations do (`total_grouped_swap`,
`count_grouped_le`). -/
theorem Flow.wholes_takers_le {cs : List C} (distinct : Distinct ws) {t : Nat}
    (into : ∀ f, f ∈ L.present t → q f ∈ ws) : (L.wholes q ws).takers cs t ≤ L.takers cs t :=
  Nat.le_trans (Nat.le_of_eq (total_congr (fun d =>
      congrArg sign (total_grouped_swap (xs := L.present t) (d := d) (L.take t) cs)) ws))
    (count_grouped_le distinct into (fun f => total cs (L.take t f)))

/-- **Upper bounds on renewers pass to the wholes**, as `Flow.wholes_takers_le`. -/
theorem Flow.wholes_renewers_le {cs : List C} (distinct : Distinct ws) {t : Nat}
    (into : ∀ f, f ∈ L.present t → q f ∈ ws) : (L.wholes q ws).renewers cs t ≤ L.renewers cs t :=
  Nat.le_trans (Nat.le_of_eq (total_congr (fun d =>
      congrArg sign (total_grouped_swap (xs := L.present t) (d := d) (L.give t) cs)) ws))
    (count_grouped_le distinct into (fun f => total cs (L.give t f)))

/-- A total and the count of its positive summands are positive together. -/
theorem total_pos_iff_count_pos {α : Type} (h : α → Nat) (as : List α) :
    0 < total as h ↔ 0 < count as h :=
  ⟨fun positive => match total_pos as positive with
      | ⟨_, listed, pos⟩ => total_pos_of_mem (q := fun a => sign (h a)) listed
          (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_of_eq (sign_eq_one pos).symm)),
    fun positive => Nat.lt_of_lt_of_le positive (count_le h as)⟩

/-- Two amounts positive together have one sign. -/
theorem sign_eq_of_pos_iff : ∀ {x y : Nat}, (0 < x ↔ 0 < y) → sign x = sign y
  | 0, 0, _ => rfl
  | 0, _ + 1, both => absurd (both.mpr (Nat.succ_pos _)) (Nat.lt_irrefl 0)
  | _ + 1, 0, both => absurd (both.mp (Nat.succ_pos _)) (Nat.lt_irrefl 0)
  | _ + 1, _ + 1, _ => (sign_eq_one (Nat.succ_pos _)).trans (sign_eq_one (Nat.succ_pos _)).symm

/-- **Members more without end make wholes with a bound on their taking members more without end.** Where the wholes listed at each step are listed without repeats and
hold every formation then taking part, and at most `m` members of each listed whole take from the
family at each step, the members' takers are at most `m` times the wholes' (`Flow.wholes_takers_regroup`,
`total_le_count`, a whole taking exactly where one of its members does), so where the members are more
without end, so are the wholes: no one bound holds on the wholes' taking members, or the wholes multiply
without end. The grouping is fixed; only the listing changes with the step. -/
theorem Flow.More.wholesAlong_more {cs : List C} {ws : Nat → List D} {m : Nat} (more : L.More cs)
    (distinct : ∀ t, Distinct (ws t)) (into : ∀ t f, f ∈ L.present t → q f ∈ ws t)
    (sizes : ∀ t d, d ∈ ws t →
      count (L.present t) (fun f => if q f = d then total cs (L.take t f) else 0) ≤ m) :
    (L.wholesAlong q ws).More cs :=
  fun K => match more (m * K + 1) with
    | ⟨T, many⟩ => ⟨T, fun t late =>
        have same : ∀ d, sign (count (L.present t) (fun f => if q f = d then total cs (L.take t f) else 0)) =
            sign (total cs ((L.wholesAlong q ws).take t d)) := fun d =>
          sign_eq_of_pos_iff ((total_pos_iff_count_pos _ (L.present t)).symm.trans (by
            show (0 < total (L.present t) (fun f => if q f = d then total cs (L.take t f) else 0)) ↔
              0 < total cs (fun c => total (L.present t) (fun f => if q f = d then L.take t f c else 0))
            rw [total_grouped_swap (q := q) (xs := L.present t) (d := d) (L.take t) cs]))
        have members : L.takers cs t ≤ m * (L.wholesAlong q ws).takers cs t := by
          rw [Flow.wholes_takers_regroup (ws := ws t) (distinct t) (into t)]
          exact Nat.le_trans (total_le_count (ws t) fun d listed => sizes t d listed)
            (Nat.mul_le_mul_left m (Nat.le_of_eq (total_congr same (ws t))))
        match Nat.lt_or_ge K ((L.wholesAlong q ws).takers cs t) with
        | .inl lt => Nat.le_of_lt lt
        | .inr ge => absurd (Nat.le_trans (many t late) members)
            (Nat.not_le_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left m ge) (Nat.lt_succ_self _)))⟩

/-- **Members more without end leave no one bound on the wholes' taking members.** Over finitely many
wholes listed without repeats that hold every formation taking part, where the members are more
without end, no one number bounds, for every listed whole at every step, how many of its members take
from the family: else the wholes would be more without end (`Flow.More.wholesAlong_more`), which over
one list they never are (`Flow.wholes_not_more`). -/
theorem Flow.More.wholes_unbounded {cs : List C} (more : L.More cs) (distinct : Distinct ws)
    (into : ∀ t f, f ∈ L.present t → q f ∈ ws) :
    ¬ ∃ m, ∀ t d, d ∈ ws →
      count (L.present t) (fun f => if q f = d then total cs (L.take t f) else 0) ≤ m :=
  fun ⟨_, sizes⟩ => Flow.wholes_not_more cs
    (more.wholesAlong_more (ws := fun _ => ws) (fun _ => distinct) into sizes)

/-- **A capacity passes to the wholes multiplied by how many members of a whole give.** Where each
formation gives a family at most `g` a step and at most `m` members of each whole give to it at each
step, each whole gives it at most `g · m` (`total_grouped_swap`, `total_le_count`). At the same bound it
need not pass (`capacity_not_kept`). -/
theorem Flow.wholes_capacity {cs : List C} {g m : Nat} (capacity : L.Capacity cs g)
    (sizes : ∀ t d, d ∈ ws →
      count (L.present t) (fun f => if q f = d then total cs (L.give t f) else 0) ≤ m) :
    (L.wholes q ws).Capacity cs (g * m) :=
  fun t d listed =>
    Nat.le_trans (Nat.le_of_eq (total_grouped_swap (xs := L.present t) (L.give t) cs))
      (Nat.le_trans (total_le_count (L.present t) fun f present => match decEq (q f) d with
          | isTrue named => by rw [if_pos named]; exact capacity t f present
          | isFalse other => by rw [if_neg other]; exact Nat.zero_le g)
        (Nat.mul_le_mul_left g (sizes t d listed)))

/-- **Members more without end leave the wholes without any one capacity.** Over finitely many wholes
listed without repeats that hold every formation taking part, on a balanced flow whose members are
more without end, no one bound `g` caps what every whole gives the family at every step: the wholes'
renewers are at most the list's length, and their replenishment, the members', is unbounded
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

/-- **A flow levelling a web.** One formation `f₀` takes part at every step, taking from each condition
its fall across the step and giving it its rise. -/
def Flow.levelling (V : Web F C) (f₀ : F) : Flow F C :=
  ⟨fun _ => [f₀], fun t _ c => V.level t c - V.level (t + 1) c,
    fun t _ c => V.level (t + 1) c - V.level t c⟩

/-- **Balance does not constrain the levels**: every web has a flow balancing on it, one formation
taking part (`add_sub_turn`); a new flow, meeting neither only active formations giving nor taking in
general. Netted into one whole of everything, a flow has its amounts (`Flow.wholesNet_of_all`). -/
theorem Flow.levelling_balances (V : Web F C) (f₀ : F) : (Flow.levelling V f₀).Balances V :=
  fun t c => by
    show V.level (t + 1) c + ((V.level t c - V.level (t + 1) c) + 0) =
      V.level t c + ((V.level (t + 1) c - V.level t c) + 0)
    rw [Nat.add_zero, Nat.add_zero]
    exact add_sub_turn _ _

/-- **A flow exchanging nothing**: the listed formations take part at every step, taking and giving
nothing. -/
def Flow.idle (xs : List F) : Flow F C := ⟨fun _ => xs, fun _ _ _ => 0, fun _ _ _ => 0⟩

/-- **A web frozen at a step**: every step reads step `t`'s activity, requirements, needs and drawing,
and step `t`'s levels, condition `c`'s set to `v`. -/
def Web.frozenAt [DecidableEq C] (W : Web F C) (t : Nat) (c : C) (v : Nat) : Web F C :=
  ⟨fun _ x => if x = c then v else W.level t x, fun _ f => W.active t f,
    fun _ f x => W.requires t f x, fun _ f x => W.need t f x, fun _ f x => W.draws t f x⟩

/-- **Dependence fails to pass under a reading above every active requirer, jointly with balance and
with only active formations giving and taking.** Where at step `t` activity needs support among the
formations, and an active whole requiring `c` needs of it a positive amount more than every active
formation requiring `c` then needs, freeze the web at `t` with `c`'s level one less than that need, and
let the formations exchange nothing: the flow balances, only active formations give and take (nothing
being given or taken), activity needs support among the formations, and not among the wholes under the
same reading. Nothing is consumed: the failure jointly with a composition that consumes is not shown. -/
theorem Web.dependence_fails_frozen [DecidableEq C] {t : Nat} {d : D} {c : C}
    (dependent : ∀ f, W.active t f → W.Supported t f) (active : (W.wholesWith q nd).active t d)
    (requires : (W.wholesWith q nd).requires t d c) (positive : 0 < nd t d c)
    (above : ∀ f, W.active t f → W.requires t f c → W.need t f c < nd t d c) (xs : List F) :
    (Flow.idle xs).Balances (W.frozenAt t c (nd t d c - 1)) ∧
      (Flow.idle xs).Acting (W.frozenAt t c (nd t d c - 1)) ∧
      (Flow.idle xs).Taking (W.frozenAt t c (nd t d c - 1)) ∧
      (W.frozenAt t c (nd t d c - 1)).Dependent ∧
      ¬ ((W.frozenAt t c (nd t d c - 1)).wholesWith q nd).Dependent := by
  refine ⟨fun _ _ => by
      show _ + total xs (fun _ => 0) = _ + total xs (fun _ => 0)
      rfl,
    fun _ _ _ _ gives => absurd gives (Nat.lt_irrefl 0),
    fun _ _ _ _ takes => absurd takes (Nat.lt_irrefl 0),
    fun _ f act x req => ?_, fun wholeDependent => ?_⟩
  · show W.need t f x ≤ (if x = c then nd t d c - 1 else W.level t x)
    exact if here : x = c then by
        rw [if_pos here]
        subst here
        exact Nat.le_sub_one_of_lt (above f act req)
      else by
        rw [if_neg here]
        exact dependent f act x req
  · have needs := wholeDependent t d active c requires
    change nd t d c ≤ (if c = c then nd t d c - 1 else W.level t c) at needs
    rw [if_pos rfl] at needs
    exact absurd needs (Nat.not_le_of_lt (Nat.sub_lt positive Nat.zero_lt_one))

/-- **Dependence fails to pass under a reading above every active requirer.** Where activity needs
support among the formations, and at step `t` an active whole requiring `c` needs of it a positive
amount more than every active formation requiring `c` then needs, set `c`'s level at `t` to one less
than the whole's need, all else kept: activity still needs support among the formations, and not among
the wholes, the whole being unsupported there. With `Web.wholesWith_dependent`: where the reading's
bound fails at a step, active whole and required condition, the need is positive and above every active
requirer's, and setting that one level fails dependence among the wholes. So the bound is exact for a
reading that does not vary with the level, as a law of webs alone. Keeping only the step's data, the
failure holds jointly with balance and with only active formations giving and taking, nothing consumed
(`Web.dependence_fails_frozen`). -/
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

/-- **A reading bounded by a member.** At step `t`, a whole `d` needs of `c` nothing, or no more than one
of its members of a kind `P` requiring `c` then needs. -/
def Web.NeedBounded (W : Web F C) (q : F → D) (nd : Nat → D → C → Nat) (P : Nat → F → Prop)
    (t : Nat) (d : D) (c : C) : Prop :=
  nd t d c = 0 ∨ ∃ f, q f = d ∧ P t f ∧ W.requires t f c ∧ nd t d c ≤ W.need t f c

/-- **A reading covering the members.** At step `t`, a whole `d` needs of `c` at least what each of its
members of a kind `P` requiring `c` then needs. The summed reading covers every listed member
(`Web.wholes_covers`). -/
def Web.NeedCovers (W : Web F C) (q : F → D) (nd : Nat → D → C → Nat) (P : Nat → F → Prop)
    (t : Nat) (d : D) (c : C) : Prop :=
  ∀ f, q f = d → P t f → W.requires t f c → W.need t f c ≤ nd t d c

/-- **The reading of the neediest**: bounded by a member and covering the members, so a whole needs of a
condition what its neediest member of the kind requiring it needs, and nothing where none does. With
activity as the kind it is the reading for support; with every formation, for a dependence read
without activity. Where the kind and requiring are decided and each whole has finitely many members,
the most that such members need, and nothing where none does, meets it (argued). -/
def Web.ReadsNeediest (W : Web F C) (q : F → D) (nd : Nat → D → C → Nat) (P : Nat → F → Prop)
    (t : Nat) (d : D) (c : C) : Prop :=
  W.NeedBounded q nd P t d c ∧ W.NeedCovers q nd P t d c

/-- **A level meeting each member's need meets a whole's, under a bounded reading.** -/
theorem Web.met_of_bounded {P : Nat → F → Prop} {t : Nat} {d : D} {c : C} {l : Nat}
    (bounded : W.NeedBounded q nd P t d c)
    (all : ∀ f, q f = d → P t f → W.requires t f c → W.need t f c ≤ l) : nd t d c ≤ l :=
  match bounded with
  | .inl zero => by rw [zero]; exact Nat.zero_le l
  | .inr ⟨f, named, holds, requires, le⟩ => Nat.le_trans le (all f named holds requires)

/-- **A level meeting a whole's need meets each member's, under a covering reading.** -/
theorem Web.met_of_covers {P : Nat → F → Prop} {t : Nat} {d : D} {c : C} {l : Nat}
    (covers : W.NeedCovers q nd P t d c) (le : nd t d c ≤ l) :
    ∀ f, q f = d → P t f → W.requires t f c → W.need t f c ≤ l :=
  fun f named holds requires => Nat.le_trans (covers f named holds requires) le

/-- **A positive bounded need is at most some member's.** Under a reading bounded by a member, a whole
needing a condition at all needs no more than one of its members of the kind requiring it needs. -/
theorem Web.NeedBounded.attained {P : Nat → F → Prop} {t : Nat} {d : D} {c : C}
    (bounded : W.NeedBounded q nd P t d c) (positive : 0 < nd t d c) :
    ∃ f, q f = d ∧ P t f ∧ W.requires t f c ∧ nd t d c ≤ W.need t f c :=
  match bounded with
  | .inl zero => absurd positive (by rw [zero]; exact Nat.lt_irrefl 0)
  | .inr found => found

/-- **A level short of a whole's need is short of a member's, under a bounded reading**
(`Web.NeedBounded.attained`). -/
theorem Web.unmet_of_bounded {P : Nat → F → Prop} {t : Nat} {d : D} {c : C} {l : Nat}
    (bounded : W.NeedBounded q nd P t d c) (short : l < nd t d c) :
    ∃ f, q f = d ∧ P t f ∧ W.requires t f c ∧ l < W.need t f c :=
  match bounded.attained (Nat.lt_of_le_of_lt (Nat.zero_le l) short) with
  | ⟨f, named, holds, requires, le⟩ => ⟨f, named, holds, requires, Nat.lt_of_lt_of_le short le⟩

/-- **A level short of a member's need is short of its whole's, under a covering reading.** -/
theorem Web.unmet_of_covers {P : Nat → F → Prop} {t : Nat} {d : D} {c : C} {l : Nat}
    (covers : W.NeedCovers q nd P t d c)
    (short : ∃ f, q f = d ∧ P t f ∧ W.requires t f c ∧ l < W.need t f c) : l < nd t d c :=
  match short with
  | ⟨f, named, holds, requires, lt⟩ => Nat.lt_of_lt_of_le lt (covers f named holds requires)

/-- **Under the reading of its neediest active member, a whole is supported exactly where its active
members are** (`Web.met_of_covers`, `Web.met_of_bounded`, with activity as the kind), the reading
asked only at the conditions the whole requires. -/
theorem Web.wholesWith_supported_iff {t : Nat} {d : D}
    (reads : ∀ c, (W.wholesWith q nd).requires t d c → W.ReadsNeediest q nd W.active t d c) :
    (W.wholesWith q nd).Supported t d ↔ ∀ f, q f = d → W.active t f → W.Supported t f :=
  ⟨fun whole f named active c requires =>
      Web.met_of_covers (reads c ⟨f, named, requires⟩).2 (whole c ⟨f, named, requires⟩) f named
        active requires,
    fun members c required => Web.met_of_bounded (reads c required).1
      fun f named active requires => members f named active c requires⟩

/-- **Kept dependence passes down under a covering reading**: where a whole's dependence on a condition
is kept across a step, so is that of each of its members of the kind requiring it
(`Web.met_of_covers` at both levels). -/
theorem Web.kept_of_whole {P : Nat → F → Prop} {t : Nat} {d : D} {c : C}
    (covers : W.NeedCovers q nd P t d c) (kept : (W.wholesWith q nd).Kept t d c) :
    ∀ f, q f = d → P t f → W.requires t f c → W.Kept t f c :=
  fun f named holds requires => ⟨Web.met_of_covers covers kept.1 f named holds requires,
    Web.met_of_covers covers kept.2 f named holds requires⟩

/-- **Kept dependence passes up under a bounded reading**: where each member of the kind requiring a
condition keeps its dependence on it across a step, so does the whole (`Web.met_of_bounded` at both
levels). -/
theorem Web.wholesWith_kept {P : Nat → F → Prop} {t : Nat} {d : D} {c : C}
    (bounded : W.NeedBounded q nd P t d c)
    (kept : ∀ f, q f = d → P t f → W.requires t f c → W.Kept t f c) :
    (W.wholesWith q nd).Kept t d c :=
  ⟨Web.met_of_bounded bounded fun f named holds requires => (kept f named holds requires).1,
    Web.met_of_bounded bounded fun f named holds requires => (kept f named holds requires).2⟩

/-- **A renewed condition passes down under readings covering every whole at every step**
(`Web.kept_of_whole`): every dependence on it of a formation of the kind is kept. -/
theorem Web.renewed_of_whole {P : Nat → F → Prop} {c : C}
    (covers : ∀ t d, W.NeedCovers q nd P t d c) (renewed : (W.wholesWith q nd).Renewed c) :
    ∀ t g, P t g → W.requires t g c → W.Kept t g c :=
  fun t g holds requires => Web.kept_of_whole (covers t (q g)) (renewed t (q g) ⟨g, rfl, requires⟩) g
    rfl holds requires

/-- **A renewed condition passes up under readings bounded at every whole and step**
(`Web.wholesWith_kept`): where every dependence on it of a formation of the kind is kept, every whole's
is. -/
theorem Web.wholesWith_renewed {P : Nat → F → Prop} {c : C}
    (bounded : ∀ t d, W.NeedBounded q nd P t d c)
    (renewed : ∀ t g, P t g → W.requires t g c → W.Kept t g c) : (W.wholesWith q nd).Renewed c :=
  fun t d _ => Web.wholesWith_kept (bounded t d) fun f _ holds requires => renewed t f holds requires

/-- **A consumed condition passes down under readings bounded at every whole and step**: a whole's
need unmet at every later step is at most a requiring member's (`Web.NeedBounded.attained`), unmet
then too. -/
theorem Web.consumed_of_whole {P : Nat → F → Prop} {c : C}
    (bounded : ∀ t d, W.NeedBounded q nd P t d c) (consumed : (W.wholesWith q nd).Consumed c) :
    W.Consumed c :=
  match consumed with
  | ⟨d, T, _, later⟩ =>
    match (bounded T d).attained (Nat.lt_of_le_of_lt (Nat.zero_le _) (later (T + 1)
        (Nat.lt_succ_self T))) with
    | ⟨f, _, _, requires, le⟩ => ⟨f, T, requires, fun t after => Nat.lt_of_lt_of_le (later t after) le⟩

/-- **A consumed condition passes up under readings covering every whole and step**
(`Web.unmet_of_covers`), where a formation consuming it is of the kind at that step. -/
theorem Web.wholesWith_consumed {P : Nat → F → Prop} {c : C}
    (covers : ∀ t d, W.NeedCovers q nd P t d c)
    (consumed : ∃ g T, P T g ∧ W.requires T g c ∧ ∀ t, T < t → W.level t c < W.need T g c) :
    (W.wholesWith q nd).Consumed c :=
  match consumed with
  | ⟨g, T, holds, requires, later⟩ => ⟨q g, T, ⟨g, rfl, requires⟩, fun t after =>
      Web.unmet_of_covers (covers T (q g)) ⟨g, rfl, holds, requires, later t after⟩⟩

/-- **Under the reading of the neediest of a kind, a whole's dependence is broken across a step exactly
where each of its members of the kind requiring the condition is met at the step and the dependence
of one of them is broken.** -/
theorem Web.wholesWith_broken_iff {P : Nat → F → Prop} {t : Nat} {d : D} {c : C}
    (reads : W.ReadsNeediest q nd P t d c) :
    (W.wholesWith q nd).Broken t d c ↔
      (∀ f, q f = d → P t f → W.requires t f c → W.need t f c ≤ W.level t c) ∧
        ∃ f, q f = d ∧ P t f ∧ W.Broken t f c :=
  ⟨fun ⟨_, met, unmet⟩ =>
      have all := Web.met_of_covers reads.2 met
      ⟨all, match Web.unmet_of_bounded reads.1 unmet with
        | ⟨f, named, holds, requires, lt⟩ =>
          ⟨f, named, holds, requires, all f named holds requires, lt⟩⟩,
    fun ⟨all, ⟨f, named, holds, requires, _, lt⟩⟩ =>
      ⟨⟨f, named, requires⟩, Web.met_of_bounded reads.1 all,
        Web.unmet_of_covers reads.2 ⟨f, named, holds, requires, lt⟩⟩⟩

/-- **A condition lost for the wholes is lost for the formations, under a reading that attains a positive
need at a requiring member**: the member whose need the whole's equals, at the step the whole's
dependence was broken, is met there and unmet ever after. The reading of the neediest requirer attains
so (argued from `Web.NeedBounded.attained` and the covering). -/
theorem Web.lost_of_whole {c : C}
    (attains : ∀ t d, 0 < nd t d c → ∃ f, q f = d ∧ W.requires t f c ∧ nd t d c = W.need t f c)
    (lost : (W.wholesWith q nd).Lost c) : W.Lost c :=
  match lost with
  | ⟨d, T, ⟨_, met, unmet⟩, later⟩ =>
    match attains T d (Nat.lt_of_le_of_lt (Nat.zero_le _) unmet) with
    | ⟨f, _, requires, same⟩ =>
      ⟨f, T, ⟨requires, same ▸ met, same ▸ unmet⟩, fun t after => same ▸ later t after⟩

/-- **Under the reading of the neediest of a kind at every step, a condition is lost for the wholes
exactly where, for some whole and step, each of its members of the kind requiring the condition is met
there and one of them has its dependence broken and never met again** (`Web.wholesWith_broken_iff`,
`Web.NeedBounded.attained`, the covering). So a member's loss at a step is its whole's loss at that step
exactly where every other requiring member of the whole is met there; "never met again" is read against
that step's need, as in `Web.Lost`. -/
theorem Web.wholesWith_lost_iff {P : Nat → F → Prop} {c : C}
    (reads : ∀ t d, W.ReadsNeediest q nd P t d c) :
    (W.wholesWith q nd).Lost c ↔ ∃ d T,
      (∀ f, q f = d → P T f → W.requires T f c → W.need T f c ≤ W.level T c) ∧
        ∃ f, q f = d ∧ P T f ∧ W.Broken T f c ∧ ∀ t, T < t → W.level t c < W.need T f c :=
  ⟨fun ⟨d, T, broken, later⟩ =>
      match (Web.wholesWith_broken_iff (reads T d)).mp broken,
        (reads T d).1.attained (Nat.lt_of_le_of_lt (Nat.zero_le _) broken.2.2) with
      | ⟨all, _⟩, ⟨f, named, holds, requires, le⟩ =>
        ⟨d, T, all, f, named, holds,
          ⟨requires, all f named holds requires, Nat.lt_of_lt_of_le broken.2.2 le⟩,
          fun t after => Nat.lt_of_lt_of_le (later t after) le⟩,
    fun ⟨d, T, all, f, named, holds, broken, later⟩ =>
      ⟨d, T, (Web.wholesWith_broken_iff (reads T d)).mpr ⟨all, f, named, holds, broken⟩,
        fun t after => Nat.lt_of_lt_of_le (later t after) ((reads T d).2 f named holds broken.1)⟩⟩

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
from it beyond what they give it, and gives what they give beyond what they take: on each condition,
what its members give netted against what they take. -/
def Flow.wholesNet (L : Flow F C) (q : F → D) (ws : List D) : Flow D C :=
  ⟨fun _ => ws, fun t d c => (L.wholes q ws).take t d c - (L.wholes q ws).give t d c,
    fun t d c => (L.wholes q ws).give t d c - (L.wholes q ws).take t d c⟩

/-- **The netted flow balances exactly where the summed one does**, on any web: across a step, per
condition, the summed take with the netted give is the summed give with the netted take
(`add_sub_turn`), so the two book each level's change alike (`book_iff`). With
`Flow.wholes_balancesOn_iff`, over wholes listed without repeats holding every formation taking part
and on a web keeping the members' levels, it balances exactly where the members' flow does. -/
theorem Flow.wholesNet_balancesOn_iff {V : Web D C} {cs : List C} {t : Nat} :
    (L.wholesNet q ws).BalancesOn V cs t ↔ (L.wholes q ws).BalancesOn V cs t :=
  have alike : ∀ c, (L.wholes q ws).taken t c + (L.wholesNet q ws).given t c =
      (L.wholes q ws).given t c + (L.wholesNet q ws).taken t c := fun c =>
    (total_add _ _ ws).symm.trans ((total_congr (fun d => add_sub_turn
      ((L.wholes q ws).give t d c) ((L.wholes q ws).take t d c)) ws).trans (total_add _ _ ws))
  ⟨fun net c listed => (book_iff (alike c)).mpr (net c listed),
    fun summed c listed => (book_iff (alike c)).mp (summed c listed)⟩

/-- **The netted flow feeds only where the summed one does**: a whole giving beyond what it takes
gives. -/
theorem Flow.wholesNet_fedBy {V : Web D C} {a b : D × Nat}
    (fed : (L.wholesNet q ws).FedBy V a b) : (L.wholes q ws).FedBy V a b :=
  match fed with
  | ⟨same, c, requires, listed, gives⟩ =>
    ⟨same, c, requires, listed, Nat.lt_of_lt_of_le gives (Nat.sub_le _ _)⟩

/-- **The netted flow's feeding closures lie within the summed flow's** (`Flow.wholesNet_fedBy`,
`«所闭之单调»`). -/
theorem Flow.wholesNet_withinFeeding {V : Web D C} {d d' : D}
    (within : (L.wholesNet q ws).WithinFeeding V d d') : (L.wholes q ws).WithinFeeding V d d' :=
  «所闭之单调» (fun _ _ ⟨t, fed⟩ => ⟨t, Flow.wholesNet_fedBy fed⟩) d d' within

/-- What is taken beyond what is given, where both book one change, is the change's fall. -/
theorem sub_eq_sub_of_add_eq {a b x y : Nat} (h : a + x = b + y) : x - y = b - a :=
  calc x - y = a + x - a - y := by rw [Naturals.add_sub_cancel_left a x]
    _ = a + x - (a + y) := Naturals.sub_sub (a + x) a y
    _ = b + y - (a + y) := by rw [h]
    _ = b + y - (y + a) := by rw [Nat.add_comm a y]
    _ = b + y - y - a := (Naturals.sub_sub (b + y) y a).symm
    _ = b - a := by rw [Naturals.add_sub_cancel b y]

/-- **Netted into one whole of everything, the flow is the change of the levels.** Where one listed
whole holds every formation taking part across a step on which a condition balances, the netted whole
takes from the condition exactly its fall across the step and gives it exactly its rise
(`Flow.wholes_taken`, `Flow.wholes_given`, `sub_eq_sub_of_add_eq`). -/
theorem Flow.wholesNet_of_all {W : Web F C} {d : D} {t : Nat} {c : C}
    (into : ∀ f, f ∈ L.present t → q f = d) (balances : L.BalancesOn W [c] t) :
    (L.wholesNet q [d]).take t d c = W.level t c - W.level (t + 1) c ∧
      (L.wholesNet q [d]).give t d c = W.level (t + 1) c - W.level t c :=
  have distinct : Distinct [d] := ⟨(fun none => nomatch none), trivial⟩
  have into' : ∀ f, f ∈ L.present t → q f ∈ [d] := fun f present => by
    rw [into f present]; exact .head _
  have takes : (L.wholes q [d]).take t d c = L.taken t c :=
    (Nat.add_zero _).symm.trans (Flow.wholes_taken distinct into' c)
  have gives : (L.wholes q [d]).give t d c = L.given t c :=
    (Nat.add_zero _).symm.trans (Flow.wholes_given distinct into' c)
  have book := balances c (.head _)
  ⟨show (L.wholes q [d]).take t d c - (L.wholes q [d]).give t d c = _ by
      rw [takes, gives]; exact sub_eq_sub_of_add_eq book,
    show (L.wholes q [d]).give t d c - (L.wholes q [d]).take t d c = _ by
      rw [takes, gives]; exact sub_eq_sub_of_add_eq book.symm⟩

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

/-- Two formations present at every step, exchanging nothing. -/
def still : Flow Bool Unit := Flow.idle [true, false]

/-- One condition standing at one at step zero and at nothing after; both formations require it, `true`
needing one unit and `false` five. -/
def losing : Web Bool Unit :=
  ⟨fun t _ => if t = 0 then 1 else 0, fun _ _ => True, fun _ _ _ => True,
    fun _ f _ => if f = true then 1 else 5, fun _ _ _ => True⟩

/-- Two formations present at every step: `true` takes a unit a step from the one condition and gives
one back; `false` does nothing. -/
def renews : Flow Bool Unit :=
  ⟨fun _ => [true, false], fun _ f _ => if f = true then 1 else 0, fun _ f _ => if f = true then 1 else 0⟩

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
/-- **Support does not pass up under the summed reading, jointly with balance and with only active
formations giving and taking.** Two formations share one condition standing at one, each needing one
unit of it, and exchange nothing (`still`, a `Flow.idle`): the flow balances, only active formations
give and take, and activity needs support among the formations. The whole they make is active and,
needing two under the summed reading (`Web.wholes`), is not supported, so activity does not need support
among the wholes. Its content is that the summed reading meets the premises of
`Web.dependence_fails_frozen`, at a level one less than the whole's need. Down it passes
(`Web.wholes_covers`). -/
theorem support_does_not_pass :
    still.Balances shared ∧ still.Acting shared ∧ still.Taking shared ∧ shared.Dependent ∧
      (shared.wholes (fun _ => ()) [true, false]).active 0 () ∧
      ¬ (shared.wholes (fun _ => ()) [true, false]).Dependent := by
  refine ⟨fun _ _ => rfl, fun _ _ _ _ gives => absurd gives (Nat.lt_irrefl 0),
    fun _ _ _ _ takes => absurd takes (Nat.lt_irrefl 0), fun _ _ _ _ _ => Nat.le_refl 1,
    ⟨true, rfl, trivial⟩, fun dependent => ?_⟩
  have needs := dependent 0 () ⟨true, rfl, trivial⟩ () ⟨true, rfl, trivial⟩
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
nothing, though the netted flow balances too (`Flow.wholesNet_balancesOn_iff`). The netted flow nets a
whole's gives against its takes on each condition, so a whole whose inner exchange closes on itself
does not appear; there the netted whole takes nothing, so the consuming premise of the lasting laws
does not pass to it. -/
theorem netting_hides_feeding :
    cycle.Balances web ∧ (∀ t f, cycle.FedBy web (f, t) (!f, t)) ∧
      (∀ t, (cycle.wholes (fun _ => ()) [()]).FedBy (web.wholes (fun _ => ()) [true, false])
        ((), t) ((), t)) ∧
      (cycle.wholesNet (fun _ => ()) [()]).Balances (web.wholes (fun _ => ()) [true, false]) ∧
      (∀ t c, (cycle.wholesNet (fun _ => ()) [()]).take t () c = 0) ∧
      ∀ t a, ¬ (cycle.wholesNet (fun _ => ()) [()]).FedBy (web.wholes (fun _ => ()) [true, false])
        ((), t) a := by
  have balances : cycle.Balances web := fun _ c => by cases c <;> rfl
  have fed : ∀ t f, cycle.FedBy web (f, t) (!f, t) := fun t f => by
    cases f
    · exact ⟨rfl, false, rfl, .head _, Nat.zero_lt_one⟩
    · exact ⟨rfl, true, rfl, .tail _ (.head _), Nat.zero_lt_one⟩
  refine ⟨balances, fed, fun t => (Flow.wholes_fedBy_iff (fun _ _ => .head _)).mpr
      ⟨true, false, rfl, rfl, fed t true⟩, fun t c => ?_, fun _ c => by cases c <;> rfl,
      fun _ ⟨⟨⟩, _⟩ ⟨_, c, _, _, gives⟩ => ?_⟩
  · exact (Flow.wholesNet_balancesOn_iff (cs := [c])).mpr
      ((Flow.wholes_balancesOn_iff (ws := [()])
        (show Distinct [()] from ⟨(fun none => nomatch none), trivial⟩)
        (fun _ _ => .head _)).mpr (fun x _ => balances t x)) c (.head _)
  · cases c <;> exact absurd gives (Nat.lt_irrefl 0)

open NotPassing in
/-- **Netting can hide feeding between wholes.** One formation takes a unit a step from a condition and
gives one back; another requires the condition and does nothing; each is its own whole, under any
reading of a whole's need. The flow balances, and in the summed flow the second whole is fed by the
first at every step; in the netted flow the first gives nothing beyond what it takes, so the second is
fed by nothing. -/
theorem netting_hides_feeding_between (nd : Nat → Bool → Unit → Nat) :
    renews.Balances shared ∧
      (∀ t, (renews.wholes id [true, false]).FedBy (shared.wholesWith id nd) (false, t) (true, t)) ∧
      ∀ t a, ¬ (renews.wholesNet id [true, false]).FedBy (shared.wholesWith id nd) (false, t) a := by
  refine ⟨fun _ _ => rfl, fun t => (Flow.wholes_fedBy_iff (fun f _ => by
      cases f
      · exact .tail _ (.head _)
      · exact .head _)).mpr ⟨false, true, rfl, rfl, rfl, (), trivial, .head _, Nat.zero_lt_one⟩,
    fun _ ⟨e, _⟩ ⟨_, _, _, _, gives⟩ => ?_⟩
  cases e <;> exact absurd gives (Nat.lt_irrefl 0)

open NotPassing in
/-- **A member's loss need not be its whole's.** One condition stands at one, then at nothing; two
formations require it, one needing one unit and the other five. The first's dependence is met, then
broken and never met again: the condition is lost for the formations. Under any reading by which their
whole needs at least five, the whole's need is never met, so its dependence is never broken and the
condition is not lost for the wholes: the case `Web.wholesWith_lost_iff` excludes, the other requiring
member unmet at the step. -/
theorem loss_not_lifted (nd : Nat → Unit → Unit → Nat) (covers : ∀ t d, 5 ≤ nd t d ()) :
    losing.Lost () ∧ ¬ (losing.wholesWith (fun _ => ()) nd).Lost () := by
  refine ⟨⟨true, 0, ⟨trivial, Nat.le_refl 1, Nat.zero_lt_one⟩, fun t after => ?_⟩,
    fun ⟨d, T, ⟨_, met, _⟩, _⟩ => ?_⟩
  · show (if t = 0 then 1 else 0) < (if true = true then 1 else 5)
    rw [if_neg (fun same : t = 0 => Nat.lt_irrefl 0 (same ▸ after))]
    exact Nat.zero_lt_one
  · have low : (if T = 0 then 1 else 0) ≤ 1 :=
      if here : T = 0 then Nat.le_of_eq (if_pos here)
      else Nat.le_trans (Nat.le_of_eq (if_neg here)) (Nat.zero_le 1)
    exact absurd (Nat.le_trans (covers T d) (Nat.le_trans met low)) (by decide)

end Becoming
