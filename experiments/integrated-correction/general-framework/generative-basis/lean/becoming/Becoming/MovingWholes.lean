import Becoming.WhatLasts
import Becoming.KeepingWidening

/-!
# Moving wholes: a grouping that changes with the step

Trace a listed member's feeding predecessors through a time-dependent grouping `q : Nat → F → D`.
If each listed member has a predecessor within `w` steps whenever `T + w ≤ t ≤ T + N`, and a list
of length `n` covers the labels borne on the stretch, then from step `T + n*w` through its end each
member is reached from a label loop begun at most `n*w` steps earlier (`label_loops_in_time`).
`returns_to_label` finds two equally labelled events on a single line of predecessors. The fixed
whole law follows by taking the grouping constant and choosing a member at the target. Its plural
form uses `returns_to_label` together with `predecessorsWithin_between`, which distinguishes two
wholes at the step of giving. The member law uses the formation itself as label. Separately,
`predecessorsWithin_moving` generalizes regrouping when each target label is inhabited.

**Defined.** A formation counted by `P` across a step carries its earlier whole to its later whole
(`MemberCarried`). A loop along this continuation has both a path of feeding labels and a chain
of such carries between the same endpoints (`LoopAlong`). With a fixed classification of members
covered by a list of length `m`, if members of the same class share a moving whole throughout the
stretch, `member_line_in_time` retains a path of members' feeding from `f` to `g` in the same fixed
class. At the later event `g` is in `f`'s then whole, and from there the feeding closure reaches the
specified member. Its window is `m*w`. Projecting this path and following `f` across the interval
gives `loops_along_in_time`. The carried-chain conjunct here follows from membership alone. If
whole-mates at the start stay together, that step's covering list suffices despite subsequent
merges (`loops_along_in_time_unsplit`). On the steady pair an exchange of labels gives a label loop
with no continuing whole on it, a new label at every step gives a continuing loop with no repeated
label, and a split can invalidate the initial bound (the three steady-pair witnesses below).

**The connection to lineage.** With carriers active at both ends of their step, carried chains
are exactly `Web.Lineage` in the moving web (`linked_iff_lineage`). Under its `Web.NoSplit`,
a label retaining an active carrier across each intervening step has a unique endpoint at the
specified final step (`label_names_one_whole_of_noSplit`, by `Web.Lineage.unique`). Under
`Web.NoMerge` two chains reaching one whole at one step have the same origin at their common
starting step (`linked_origin_of_noMerge`, by `Web.Lineage.origin`). The tests for splitting,
merging and arising are near-definitional (`noSplit_iff_together`, `noMerge_iff_apart`,
`arisesFrom_iff`). For arbitrary carriers, agreement of successors only on the chain's transitions
suffices for endpoint uniqueness (`Web.Linked.unique`, `linked_unique`). Coarsening requires
agreement only on the interval of the chain or loop (`LabelsFeedBefore.coarsen`, `linked_coarsen`,
`LoopAlong.coarsen`). The label-chain proof shares `image_reach_along` with fixed-group lifting.

**The moving flow.** `Flow.movingWholes` sums the present formations at their current grouping,
and `Web.movingWholesWith` reads activity, requirements and draws from formations grouped there.
Constant grouping recovers the fixed definitions by reflexivity. Distinct listed wholes covering
the present formations give equality of total take and give and equivalence of balance. Coverage
gives the feeding image. Acting, taking and dependence under the stated bound on need pass up.
With distinct covering lists at every step and a uniform bound on takers per whole, if the member count eventually stays above each bound then so does the whole count
(`Flow.takers_le_mul_wholesAlong`, `Flow.More.of_takers_le`, `Flow.More.movingWholes_more`).
Under that counting law's premises, a census, `Taking`, decided continuation and no splitting
among formations active across a step give arbitrary late arising (`Flow.More.movingWholes_arise_unless_split`).

**The flow bridge.** At the giving step, suppose every present formation's whole is listed and
every present or requiring formation is a listed member. If listed whole-mates stay together
across the transitions from the giving step to the target step, a feeding link of labels is
equivalent to strict time increase and a feeding in the wholes' flow followed by the recipient
whole's chain of listed-member carries (`labelsFeedBefore_iff_through`). Each transition may use a different listed carrier. On `WhatLasts.TwoPairs`, two members of
different pairs part at step one and rejoin at step two. Predecessors still cross between wholes at
the giving step (`plural_through_split_merge`). At the split the fed member and the carrying member
can diverge, and the converse bridge fails despite full listings (`split_breaks_converse_bridge`).

**Reading.** Membership gives one possible account of a whole's identity. A split can make its
future ambiguous and a merge can make its past ambiguous.

**Scope.** Natural-number amounts, discrete steps, and decidable equality of whole labels for the
summed flow. **Argued.** On the steady pair `Witness.swapping` also meets the plural premises at
`need := id`, `w := 1`, by relabelling singleton wholes. **Argued.** Other one-step need readings
and the netted flow can be studied at the current grouping. **Open here.** Lasting, kinds and
drains across changing membership, closures with time collapsed, and the first-window form of
the moving law. Further open items and integration proposals are in the lane's tellings.
-/

namespace Becoming

universe u v w

variable {F C D : Type}

/-! ## The flow and web of moving wholes -/

/-- **The flow of wholes whose grouping moves.** The wholes listed at a step take part at that step,
each taking from and giving to each condition what the formations grouped into it at that step then
take and give: summed. -/
def Flow.movingWholes [DecidableEq D] (L : Flow F C) (q : Nat → F → D) (ws : Nat → List D) :
    Flow D C :=
  ⟨ws, fun t d c => total (L.present t) (fun f => if q t f = d then L.take t f c else 0),
    fun t d c => total (L.present t) (fun f => if q t f = d then L.give t f c else 0)⟩

/-- **The web of wholes whose grouping moves, under a reading of a whole's need.** The levels are
the formations'; a whole is active, requires and draws at a step where a formation grouped into it at
that step does; its need is the reading `nd`. -/
def Web.movingWholesWith (W : Web F C) (q : Nat → F → D) (nd : Nat → D → C → Nat) : Web D C :=
  ⟨W.level, fun t d => ∃ f, q t f = d ∧ W.active t f, fun t d c => ∃ f, q t f = d ∧ W.requires t f c,
    nd, fun t d c => ∃ f, q t f = d ∧ W.draws t f c⟩

/-- **At a constant grouping the moving wholes' web is the fixed one**, by definition. -/
theorem Web.movingWholesWith_const (W : Web F C) (q : F → D) (nd : Nat → D → C → Nat) :
    W.movingWholesWith (fun _ => q) nd = W.wholesWith q nd := rfl

/-- **More without end passes along a bound on takers.** Where at every step the formations of one
flow taking from a family are at most `m` times those of another flow taking from it, the first more
without end makes the second more without end: else the second's takers stay at some `K` at
arbitrarily late steps, and the first's at `m · K`. The counting step of
`Flow.More.wholesAlong_more`, for any two flows. -/
theorem Flow.More.of_takers_le {L : Flow F C} {L' : Flow D C} {cs : List C} {m : Nat}
    (more : L.More cs) (le : ∀ t, L.takers cs t ≤ m * L'.takers cs t) : L'.More cs :=
  fun K => match more (m * K + 1) with
    | ⟨T, many⟩ => ⟨T, fun t late => match Nat.lt_or_ge K (L'.takers cs t) with
      | .inl lt => Nat.le_of_lt lt
      | .inr ge => absurd (Nat.le_trans (many t late) (le t))
          (Nat.not_le_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left m ge) (Nat.lt_succ_self _)))⟩

section PerStep

variable [DecidableEq D] {L : Flow F C} {W : Web F C} {q : Nat → F → D} {nd : Nat → D → C → Nat}

/-- **At a constant grouping the moving wholes' flow is `Flow.wholesAlong`**, by definition. -/
theorem Flow.movingWholes_const (L : Flow F C) (q : F → D) (ws : Nat → List D) :
    L.movingWholes (fun _ => q) ws = L.wholesAlong q ws := rfl

/-- **What the moving wholes take is what the formations take**, at a step, over the wholes listed
then without repeats holding every formation then taking part: `Flow.wholesAlong_taken` at the
step's grouping `q t`, called. -/
theorem Flow.movingWholes_taken {ws : Nat → List D} {t : Nat} (distinct : Distinct (ws t))
    (into : ∀ f, f ∈ L.present t → q t f ∈ ws t) (c : C) :
    (L.movingWholes q ws).taken t c = L.taken t c :=
  Flow.wholesAlong_taken (q := q t) distinct into c

/-- **What the moving wholes give is what the formations give**: `Flow.wholesAlong_given` at the
step's grouping `q t`, called. -/
theorem Flow.movingWholes_given {ws : Nat → List D} {t : Nat} (distinct : Distinct (ws t))
    (into : ∀ f, f ∈ L.present t → q t f ∈ ws t) (c : C) :
    (L.movingWholes q ws).given t c = L.given t c :=
  Flow.wholesAlong_given (q := q t) distinct into c

/-- **Balance passes exactly, step by step, the grouping moving.** Over the wholes listed at a step
without repeats, holding the step's whole of every formation then taking part, the moving wholes'
flow balances on a family across the step exactly where the formations' flow does:
`Flow.wholesAlong_balancesOn_iff` at the step's grouping `q t`, called. -/
theorem Flow.movingWholes_balancesOn_iff {ws : Nat → List D} {t : Nat} (distinct : Distinct (ws t))
    (into : ∀ f, f ∈ L.present t → q t f ∈ ws t) {cs : List C} :
    (L.movingWholes q ws).BalancesOn (W.movingWholesWith q nd) cs t ↔ L.BalancesOn W cs t :=
  Flow.wholesAlong_balancesOn_iff (q := q t) (W := W) (nd := nd) distinct into

/-- **Balance passes exactly at every step, the grouping moving**: where at each step the listed
wholes are without repeats and hold the step's whole of every formation then taking part, the moving
wholes' flow balances exactly where the formations' does. A formation may change whole at every step
and no unit is lost or made by the regrouping. -/
theorem Flow.movingWholes_balances_iff {ws : Nat → List D} (distinct : ∀ t, Distinct (ws t))
    (into : ∀ t f, f ∈ L.present t → q t f ∈ ws t) :
    (L.movingWholes q ws).Balances (W.movingWholesWith q nd) ↔ L.Balances W :=
  ⟨fun balance t c => (Flow.movingWholes_balancesOn_iff (W := W) (nd := nd) (cs := [c]) (distinct t)
      (into t)).mp (fun x _ => balance t x) c (.head _),
    fun balance t c => (Flow.movingWholes_balancesOn_iff (W := W) (nd := nd) (cs := [c]) (distinct t)
      (into t)).mpr (fun x _ => balance t x) c (.head _)⟩

/-- **A moving whole is fed by another only through members**: where whole `d` is fed by whole `d'`
at step `t`, some formation in `d` at `t` is fed there by some formation in `d'` at `t`, whatever
wholes are listed: `Flow.wholes_fedBy_members` at `q t`, called. -/
theorem Flow.movingWholes_fedBy_members {ws : Nat → List D} {t : Nat} {d d' : D}
    (fed : (L.movingWholes q ws).FedBy (W.movingWholesWith q nd) (d, t) (d', t)) :
    ∃ f g, q t f = d ∧ q t g = d' ∧ L.FedBy W (f, t) (g, t) :=
  Flow.wholes_fedBy_members (q := q t) (W := W) (nd := nd) (ws := ws) fed

/-- **Feeding at a step is an image, the grouping moving.** Where every formation taking part at `t`
has its whole at `t` listed then, whole `d` is fed by whole `d'` at `t` exactly where some formation
in `d` at `t` is fed there by some formation in `d'` at `t`: `Flow.wholesAlong_fedBy_iff` at
`q t`, called. -/
theorem Flow.movingWholes_fedBy_iff {ws : Nat → List D} {t : Nat}
    (into : ∀ f, f ∈ L.present t → q t f ∈ ws t) {d d' : D} :
    (L.movingWholes q ws).FedBy (W.movingWholesWith q nd) (d, t) (d', t) ↔
      ∃ f g, q t f = d ∧ q t g = d' ∧ L.FedBy W (f, t) (g, t) :=
  Flow.wholesAlong_fedBy_iff (q := q t) (W := W) (nd := nd) into

/-- **Only active moving wholes give, where only active formations give**: at each step,
`Flow.wholes_acting` at `q t`, called. -/
theorem Flow.movingWholes_acting {ws : Nat → List D} (acting : L.Acting W) :
    (L.movingWholes q ws).Acting (W.movingWholesWith q nd) :=
  fun t => Flow.wholes_acting (q := q t) (ws := ws) (nd := nd) acting t

/-- **Only active moving wholes take, and only from conditions they draw on, where the same holds of
the formations**: at each step, `Flow.wholes_taking` at `q t`, called. -/
theorem Flow.movingWholes_taking {ws : Nat → List D} (taking : L.Taking W) :
    (L.movingWholes q ws).Taking (W.movingWholesWith q nd) :=
  fun t => Flow.wholes_taking (q := q t) (ws := ws) (nd := nd) taking t

/-- **Per step, the formations taking are at most `m` times the wholes taking**, at a fixed grouping:
over the wholes listed at `t` without repeats, holding the whole of every formation then taking part,
where at most `m` formations of each listed whole take from the family at `t`. The inequality inside
`Flow.More.wholesAlong_more`, at one step (`Flow.wholes_takers_regroup`, `total_grouped_swap`). -/
theorem Flow.takers_le_mul_wholesAlong {q : F → D} {cs : List C} {ws : Nat → List D} {m t : Nat}
    (distinct : Distinct (ws t)) (into : ∀ f, f ∈ L.present t → q f ∈ ws t)
    (sizes : ∀ d, d ∈ ws t →
      count (L.present t) (fun f => if q f = d then total cs (L.take t f) else 0) ≤ m) :
    L.takers cs t ≤ m * (L.wholesAlong q ws).takers cs t := by
  have same : ∀ d, sign (count (L.present t)
      (fun f => if q f = d then total cs (L.take t f) else 0)) =
      sign (total cs ((L.wholesAlong q ws).take t d)) := fun d =>
    sign_eq_of_pos_iff ((total_pos_iff_count_pos _ (L.present t)).symm.trans (by
      show (0 < total (L.present t) (fun f => if q f = d then total cs (L.take t f) else 0)) ↔
        0 < total cs (fun c => total (L.present t) (fun f => if q f = d then L.take t f c else 0))
      rw [total_grouped_swap (q := q) (xs := L.present t) (d := d) (L.take t) cs]))
  rw [Flow.wholes_takers_regroup (ws := ws t) distinct into]
  exact Nat.le_trans (total_le_count (ws t) fun d listed => sizes d listed)
    (Nat.mul_le_mul_left m (Nat.le_of_eq (total_congr same (ws t))))

/-- **The moving wholes' flow is more without end where the formations are, the wholes' taking
members bounded.** Where the wholes listed at each step are without repeats and hold the step's whole
of every formation then taking part, and at most `m` formations of each listed whole take from the
family at each step, members more without end make the moving wholes more without end. Two calls:
the per-step inequality at the step's grouping `q t` (`Flow.takers_le_mul_wholesAlong`) and the
counting step (`Flow.More.of_takers_le`); the constant case is proved below. -/
theorem Flow.More.movingWholes_more {cs : List C} {ws : Nat → List D} {m : Nat} (more : L.More cs)
    (distinct : ∀ t, Distinct (ws t)) (into : ∀ t f, f ∈ L.present t → q t f ∈ ws t)
    (sizes : ∀ t d, d ∈ ws t →
      count (L.present t) (fun f => if q t f = d then total cs (L.take t f) else 0) ≤ m) :
    (L.movingWholes q ws).More cs :=
  more.of_takers_le (L' := L.movingWholes q ws) fun t =>
    Flow.takers_le_mul_wholesAlong (q := q t) (distinct t) (into t) (sizes t)

/-- **`Flow.More.wholesAlong_more` is the constant case of `Flow.More.movingWholes_more`**: its landed
statement, proved by the moving law at the grouping `fun _ => q`. -/
theorem Flow.More.wholesAlong_more_as_case {q : F → D} {cs : List C} {ws : Nat → List D} {m : Nat}
    (more : L.More cs) (distinct : ∀ t, Distinct (ws t)) (into : ∀ t f, f ∈ L.present t → q f ∈ ws t)
    (sizes : ∀ t d, d ∈ ws t →
      count (L.present t) (fun f => if q f = d then total cs (L.take t f) else 0) ≤ m) :
    (L.wholesAlong q ws).More cs :=
  more.movingWholes_more (q := fun _ => q) distinct into sizes

end PerStep

section Dependence

variable {W : Web F C} {q : Nat → F → D} {nd : Nat → D → C → Nat}

/-- **Dependence passes up under a reading bounded by an active requirer, the grouping moving.**
Where activity needs support among the formations, and an active moving whole needs of each condition
it requires nothing, or no more than some active formation requiring that condition then needs,
activity needs support among the moving wholes: at each step, `Web.supported_of_bound` at `q t`,
called, as `Web.wholesWith_dependent` goes. -/
theorem Web.movingWholesWith_dependent (dependent : W.Dependent)
    (bounded : ∀ t d c, (W.movingWholesWith q nd).active t d → (W.movingWholesWith q nd).requires t d c →
      nd t d c = 0 ∨ ∃ f, W.active t f ∧ W.requires t f c ∧ nd t d c ≤ W.need t f c) :
    (W.movingWholesWith q nd).Dependent :=
  fun t d active => Web.supported_of_bound (q := q t) fun c requires =>
    match bounded t d c active requires with
    | .inl zero => .inl zero
    | .inr ⟨f, act, req, le⟩ => .inr ⟨f, req, dependent t f act, le⟩

end Dependence

namespace MovingWholes

open WhatLasts FiniteCycles

/-! ## What continues a whole: what its members carry -/

/-- **What is carried across a step.** Whole `e` after the step from `t` continues whole `d` before
it where some formation counted by `P` at `t` is grouped into `d` at `t` and into `e` at `t + 1`. A
continuation in the sense of `Becoming.Identity`; it may split and merge. -/
def MemberCarried (P : Nat → F → Prop) (q : Nat → F → D) : Nat → D → D → Prop :=
  fun t d e => ∃ f, P t f ∧ q t f = d ∧ q (t + 1) f = e

/-- A formation active before and after the step from `t`. -/
def activeAcross (W : Web F C) (t : Nat) (f : F) : Prop := W.active t f ∧ W.active (t + 1) f

/-- **Under a fixed grouping a whole continues only itself** (near-definitional): carried across a
step exactly where the label is kept and some counted formation is in it. -/
theorem memberCarried_const_iff {P : Nat → F → Prop} {q : F → D} {t : Nat} {d e : D} :
    MemberCarried P (fun _ => q) t d e ↔ d = e ∧ ∃ f, P t f ∧ q f = d :=
  ⟨fun ⟨f, counted, named, named'⟩ => ⟨named.symm.trans named', f, counted, named⟩,
   fun ⟨same, f, counted, named⟩ => ⟨f, counted, named, named.trans same⟩⟩

/-- **Carriers kept together make no split**, for any web of wholes and any carriers: where any two
formations counted at a step and sharing a whole before it share one after, no whole is continued as
two. The activity premises of `Web.NoSplit` are not used (near-definitional: an unfolding of
`Web.NoSplit` at `MemberCarried`). -/
theorem noSplit_of_together {V : Web D C} {P : Nat → F → Prop} {q : Nat → F → D}
    (together : ∀ t f g, P t f → P t g → q t f = q t g → q (t + 1) f = q (t + 1) g) :
    V.NoSplit (MemberCarried P q) :=
  fun t _ _ _ _ ⟨f, cf, nf, af⟩ ⟨g, cg, ng, ag⟩ _ _ =>
    af.symm.trans ((together t f g cf cg (nf.trans ng.symm)).trans ag)

/-- **Carriers kept apart make no merge**, for any web of wholes and any carriers: where any two
formations counted at a step and sharing a whole after it shared one before, no whole continues two
(near-definitional). -/
theorem noMerge_of_apart {V : Web D C} {P : Nat → F → Prop} {q : Nat → F → D}
    (apart : ∀ t f g, P t f → P t g → q (t + 1) f = q (t + 1) g → q t f = q t g) :
    V.NoMerge (MemberCarried P q) :=
  fun t _ _ _ _ _ ⟨f, cf, nf, af⟩ ⟨g, cg, ng, ag⟩ _ =>
    nf.symm.trans ((apart t f g cf cg (af.trans ag.symm)).trans ng)

section Identity

variable {W : Web F C} {q : Nat → F → D} {nd : Nat → D → C → Nat}

/-- **The moving wholes do not split exactly where formations active across a step that share a
whole before it share one after**, the continuation being what the formations active across each step
carry (near-definitional: `Web.NoSplit` unfolded at `MemberCarried`). -/
theorem noSplit_iff_together :
    (W.movingWholesWith q nd).NoSplit (MemberCarried (activeAcross W) q) ↔
      ∀ t f g, activeAcross W t f → activeAcross W t g → q t f = q t g →
        q (t + 1) f = q (t + 1) g :=
  ⟨fun noSplit t f g af ag same =>
      noSplit t (q t f) (q (t + 1) f) (q (t + 1) g) ⟨f, rfl, af.1⟩ ⟨f, af, rfl, rfl⟩
        ⟨g, ag, same.symm, rfl⟩ ⟨f, rfl, af.2⟩ ⟨g, rfl, ag.2⟩,
   noSplit_of_together⟩

/-- **The moving wholes do not merge exactly where formations active across a step that share a
whole after it shared one before**, under the same continuation (near-definitional). -/
theorem noMerge_iff_apart :
    (W.movingWholesWith q nd).NoMerge (MemberCarried (activeAcross W) q) ↔
      ∀ t f g, activeAcross W t f → activeAcross W t g → q (t + 1) f = q (t + 1) g →
        q t f = q t g :=
  ⟨fun noMerge t f g af ag same =>
      noMerge t (q t f) (q t g) (q (t + 1) f) ⟨f, rfl, af.1⟩ ⟨g, rfl, ag.1⟩ ⟨f, af, rfl, rfl⟩
        ⟨g, ag, rfl, same.symm⟩ ⟨f, rfl, af.2⟩,
   noMerge_of_apart⟩

/-- **A moving whole arises exactly where all its active members have just become active**: whole
`d` arises across the step from `t`, under what formations active across the step carry, exactly
where some formation in `d` at `t + 1` is active then and every formation in `d` at `t + 1` active then
was inactive at `t` (near-definitional). It says nothing of how the members come to live as one. -/
theorem arisesFrom_iff {t : Nat} {d : D} :
    (W.movingWholesWith q nd).ArisesFrom (MemberCarried (activeAcross W) q) t d ↔
      (∃ f, q (t + 1) f = d ∧ W.active (t + 1) f) ∧
        ∀ f, q (t + 1) f = d → W.active (t + 1) f → ¬ W.active t f :=
  ⟨fun ⟨after, alone⟩ => ⟨after, fun f named act before =>
      alone ⟨q t f, ⟨f, rfl, before⟩, f, ⟨before, act⟩, rfl, named⟩⟩,
   fun ⟨after, never⟩ => ⟨after, fun ⟨_, _, f, ⟨before, act⟩, _, named⟩ => never f named act before⟩⟩

end Identity

/-! ### Link chains along the carried continuation -/

/-- **A line of related steps is a link chain**: where `R` relates `g j` at `s + j` to `g (j + 1)`
for each `j < k`, `g 0` at `s` is linked to `g k` at `s + k`. -/
theorem linked_of_steps {R : Nat → D → D → Prop} (g : Nat → D) (s : Nat) :
    ∀ k, (∀ j, j < k → R (s + j) (g j) (g (j + 1))) → Web.Linked R s (g 0) (s + k) (g k)
  | 0, _ => .here s (g 0)
  | k + 1, steps => Web.Linked.snoc (linked_of_steps g s k fun j lt => steps j (Nat.lt_succ_of_lt lt))
      (steps k (Nat.lt_succ_self k))

/-- **One member, counted across each step of a stretch, links its wholes**: the whole of `f` at `s`
is linked to its whole at `s + k` through what `f` carries. -/
theorem linked_member {P : Nat → F → Prop} {q : Nat → F → D} {f : F} (s k : Nat)
    (counted : ∀ j, j < k → P (s + j) f) :
    Web.Linked (MemberCarried P q) s (q s f) (s + k) (q (s + k) f) :=
  linked_of_steps (R := MemberCarried P q) (fun j => q (s + j) f) s k
    (fun j lt => ⟨f, counted j lt, rfl, rfl⟩)

/-- **A label kept across each step links to itself**: where some counted formation is in `d` before
and after each step from `s` to `s + k`, `d` at `s` is linked to `d` at `s + k`. -/
theorem linked_kept {P : Nat → F → Prop} {q : Nat → F → D} {d : D} {s k : Nat}
    (kept : ∀ j, j < k → MemberCarried P q (s + j) d d) : Web.Linked (MemberCarried P q) s d (s + k) d :=
  linked_of_steps (fun _ => d) s k kept

/-- **Under a fixed grouping a link chain keeps its label**: every carry of a constant grouping
continues a whole as itself (`memberCarried_const_iff`), so the chain is one of `Web.itself`
(`Web.Linked.mono`, `Web.Linked.itself_same`). -/
theorem linked_const {P : Nat → F → Prop} {q : F → D} {s : Nat} {d : D} {u : Nat} {e : D}
    (linked : Web.Linked (MemberCarried P (fun _ => q)) s d u e) : d = e :=
  (Web.Linked.itself_same (Web.Linked.mono (S := Web.itself)
    (fun _ _ _ carried => (memberCarried_const_iff.mp carried).1) linked)).2

/-- A continuation functional on the transitions of a chain has at most one endpoint at a given
step from a given start. This is the indexed fixed-successor law for `Web.Linked`. -/
theorem _root_.Becoming.Web.Linked.unique {R : Nat → D → D → Prop} :
    ∀ {s u : Nat} {d e e' : D}, Web.Linked R s d u e → Web.Linked R s d u e' →
      (∀ t, s ≤ t → t < u → ∀ a b c, R t a b → R t a c → b = c) → e = e'
  | _, _, _, _, _, .here _ _, other, _ => Web.Linked.same_of_at other rfl
  | _, _, _, _, _, .next step rest, .here _ _, _ =>
    (Web.Linked.same_of_at (.next step rest) rfl).symm
  | s, _, _, _, _, .next step rest, .next step' rest', fixed =>
    Web.Linked.unique rest
      (Eq.subst (motive := fun z => Web.Linked R (s + 1) z _ _)
        (fixed s (Nat.le_refl s) (Web.Linked.steps_le rest) _ _ _ step' step) rest')
      (fun t le lt => fixed t (Nat.le_of_succ_le le) lt)

/-- **Without splits on a chain's steps the continuation is single-valued**, for any carriers. Two
chains of carried members from one whole at step `s` to one later step `u` end at one whole, where
across each step from `s` to `u` any two formations counted at the step and sharing a whole before it
share one after it. It is the grammar's fixed-successor law (`«分处定后则迭之定于»`: with the successor
fixed where lines could part, `n` steps lead to one occurrence) at the carried continuation, the
successor fixed on the chain's steps only; its sister under activity is `Web.Lineage.unique`, which
`label_names_one_whole_of_noSplit` calls through `linked_iff_lineage`. -/
theorem linked_unique {P : Nat → F → Prop} {q : Nat → F → D}
    {s : Nat} {d : D} {u : Nat} {e e' : D} (left : Web.Linked (MemberCarried P q) s d u e)
    (right : Web.Linked (MemberCarried P q) s d u e')
    (together : ∀ t, s ≤ t → t < u → ∀ f g, P t f → P t g → q t f = q t g → q (t + 1) f = q (t + 1) g) : e = e' :=
  left.unique right fun t le lt _ _ _ ⟨f, mf, before, after⟩ ⟨g, mg, before', after'⟩ =>
    after.symm.trans ((together t le lt f g mf mg (before.trans before'.symm)).trans after')

/-- **Without splits a chain ends where a counted member goes.** Under the premise of
`linked_unique` on the chain's steps, a chain of carried members from whole `d` at `s` to whole `e` at
`u` ends where any formation in `d` at `s`, counted across each step from `s` to `u`, is at `u`:
`q u f = e`. So the chain sense of `Web.Linked` and "one member throughout" agree. `linked_unique`
against `linked_member`. -/
theorem linked_eq_of_together {P : Nat → F → Prop} {q : Nat → F → D} {s : Nat} {d : D} {u : Nat}
    {e : D} (linked : Web.Linked (MemberCarried P q) s d u e)
    (together : ∀ t, s ≤ t → t < u → ∀ f g, P t f → P t g → q t f = q t g →
      q (t + 1) f = q (t + 1) g)
    (f : F) (counted : ∀ t, s ≤ t → t < u → P t f) (named : q s f = d) :
    q u f = e := by
  obtain ⟨k, gap⟩ := le_dest (Web.Linked.steps_le linked)
  subst gap
  subst named
  exact linked_unique
    (linked_member s k fun j lt => counted (s + j) (Nat.le_add_right s j) (Nat.add_lt_add_left lt s))
    linked together

/-- **Carried chains pass to a coarser moving grouping.** Where on a chain's steps, from its first
through its last, listed members sharing a whole of `q` share a whole of `q'`, a chain of members
carried in `q` from `d` at `s` to `e` at `u` is, from the `q'`-whole of any listed member of `d` at `s`
to the `q'`-whole of any listed member of `e` at `u`, a chain of members carried in `q'`. -/
theorem linked_coarsen {members : List F} {q : Nat → F → D} {E : Type} {q' : Nat → F → E} :
    ∀ {s : Nat} {d : D} {u : Nat} {e : D}, Web.Linked (MemberCarried (fun _ f => f ∈ members) q) s d u e →
      (∀ t, s ≤ t → t ≤ u → ∀ f g, f ∈ members → g ∈ members → q t f = q t g → q' t f = q' t g) →
      ∀ f g, f ∈ members → g ∈ members → q s f = d → q u g = e →
        Web.Linked (MemberCarried (fun _ f => f ∈ members) q') s (q' s f) u (q' u g)
  | s, _, _, _, .here _ _, finer, f, g, mf, mg, named, named' =>
    Eq.subst (motive := fun z => Web.Linked (MemberCarried (fun _ f => f ∈ members) q') s (q' s f) s z)
      (finer s (Nat.le_refl s) (Nat.le_refl s) f g mf mg (named.trans named'.symm)) (.here s _)
  | s, _, _, _, .next ⟨h, mh, before, after⟩ rest, finer, f, g, mf, mg, named, named' =>
    .next ⟨h, mh, (finer s (Nat.le_refl s) (Nat.le_of_succ_le (Web.Linked.steps_le rest)) f h mf mh
        (named.trans before.symm)).symm, rfl⟩
      (linked_coarsen rest (fun t le le' => finer t (Nat.le_of_succ_le le) le') h g mh mg after named')

/-- **When a label names one whole over a stretch**, for any carriers. Where across each step from
`s` to `s + k` any two formations counted at the step and sharing a whole before it share one after
it, and label `d` keeps a counted formation across each of those steps, `d` at `s` is continued at
`s + k` by `d` and by no other label. Merging does not disturb this (others may join `d`); a split
does (witness C). -/
theorem label_names_one_whole {P : Nat → F → Prop} {q : Nat → F → D} {s k : Nat} {d : D}
    (together : ∀ t, s ≤ t → t < s + k → ∀ f g, P t f → P t g → q t f = q t g →
      q (t + 1) f = q (t + 1) g)
    (kept : ∀ j, j < k → MemberCarried P q (s + j) d d) :
    Web.Linked (MemberCarried P q) s d (s + k) d ∧
      ∀ e, Web.Linked (MemberCarried P q) s d (s + k) e → e = d :=
  ⟨linked_kept kept, fun _ linked => linked_unique linked (linked_kept kept) together⟩

/-- **Chains of members active across each step are lineages of the moving wholes.** Under what the
formations active across each step carry, `d` at `s` is linked to `e` at `s + k` exactly where the
lineage of `d` from `s` in the moving wholes' web reaches `e` in `k` steps (`Web.Lineage` of
`Becoming.Identity`): each carry joins wholes active at both of its ends, the carrier's activity
making them so. So the laws of lineages are laws of moving wholes. -/
theorem linked_iff_lineage {W : Web F C} {q : Nat → F → D} {nd : Nat → D → C → Nat} :
    ∀ (k : Nat) {s : Nat} {d e : D},
      Web.Linked (MemberCarried (activeAcross W) q) s d (s + k) e ↔
        (W.movingWholesWith q nd).Lineage (MemberCarried (activeAcross W) q) s d k e
  | 0, s, d, _ =>
    ⟨fun linked => (Web.Linked.same_of_at linked rfl).symm,
     fun same => Eq.subst (motive := fun z => Web.Linked (MemberCarried (activeAcross W) q) s d s z)
       (Eq.symm same) (.here s d)⟩
  | k + 1, s, _, _ =>
    ⟨fun linked => match Web.Linked.last linked with
      | .inl ⟨at_, _⟩ =>
        absurd (Eq.subst (motive := fun z => s < z) at_.symm
            (Nat.lt_of_lt_of_le (Nat.lt_succ_self s) (Nat.succ_le_succ (Nat.le_add_right s k))))
          (Nat.lt_irrefl s)
      | .inr ⟨t, g, at_, rest, carried⟩ => by
        obtain ⟨f, ⟨before, after⟩, named, named'⟩ := carried
        have step : t = s + k := Nat.succ.inj (at_.trans (Nat.add_succ s k))
        subst step
        exact ⟨g, (linked_iff_lineage (nd := nd) k).mp rest, ⟨f, named, before⟩,
          ⟨f, ⟨before, after⟩, named, named'⟩, ⟨f, named', after⟩⟩,
     fun ⟨_, lineage, _, step, _⟩ =>
       Web.Linked.snoc ((linked_iff_lineage (nd := nd) k).mpr lineage) step⟩

/-- **Where the moving wholes do not split, a kept label names one whole.** Under what formations
active across each step carry, where the moving wholes' web does not split (`Web.NoSplit`), a label
that keeps a formation active across each step from `s` to `s + k` is continued at `s + k` by itself
and by nothing else: `Web.Lineage.unique` of `Becoming.Identity`, read through
`linked_iff_lineage`. -/
theorem label_names_one_whole_of_noSplit {W : Web F C} {q : Nat → F → D} {nd : Nat → D → C → Nat}
    {s k : Nat} {d : D}
    (noSplit : (W.movingWholesWith q nd).NoSplit (MemberCarried (activeAcross W) q))
    (kept : ∀ j, j < k → MemberCarried (activeAcross W) q (s + j) d d) :
    Web.Linked (MemberCarried (activeAcross W) q) s d (s + k) d ∧
      ∀ e, Web.Linked (MemberCarried (activeAcross W) q) s d (s + k) e → e = d :=
  ⟨linked_kept kept, fun _ linked => Web.Lineage.unique (W := W.movingWholesWith q nd)
    (fun t _ => noSplit t) ((linked_iff_lineage (nd := nd) k).mp linked)
    ((linked_iff_lineage (nd := nd) k).mp (linked_kept kept))⟩

/-- **Without merges, chains to one whole start from one whole**: the mirror, read backward. Under
what formations active across each step carry, where the moving wholes' web does not merge
(`Web.NoMerge`), two chains from `d` and from `d'` at `s` to one whole `e` at `s + k` have `d = d'`; so
a label kept across each step of a stretch is continued at its end from itself and from no other label
(with `linked_kept`). `Web.Lineage.origin` of `Becoming.Identity`, read through `linked_iff_lineage`.
-/
theorem linked_origin_of_noMerge {W : Web F C} {q : Nat → F → D} {nd : Nat → D → C → Nat}
    (noMerge : (W.movingWholesWith q nd).NoMerge (MemberCarried (activeAcross W) q))
    {s k : Nat} {d d' e : D}
    (linked : Web.Linked (MemberCarried (activeAcross W) q) s d (s + k) e)
    (linked' : Web.Linked (MemberCarried (activeAcross W) q) s d' (s + k) e) : d = d' :=
  Web.Lineage.origin (W := W.movingWholesWith q nd) (fun t _ => noMerge t)
    ((linked_iff_lineage (nd := nd) k).mp linked) ((linked_iff_lineage (nd := nd) k).mp linked')

/-- **Wholes that multiply without splitting are founded anew.** Under a census of the moving wholes'
web, where the formations are more without end, only active formations take and only from what they
draw on, the wholes listed at each step are without repeats and hold the step's whole of every
formation then taking part, each listed whole holds at most `m` taking formations at each step, and
formations active across a step that share a whole before it share one after, moving wholes arise
(under what the formations active across each step carry) at arbitrarily late steps. The instance
premise, that whether a whole continues one active before the step is decided, is not free: under a
census it follows where carrying is decided. Read with `arisesFrom_iff` (a reading, not a further
theorem): wholes with a bound on their taking members multiply only by splitting or by founding from
newly active formations. -/
theorem _root_.Becoming.Flow.More.movingWholes_arise_unless_split [DecidableEq D] {L : Flow F C}
    {W : Web F C} {q : Nat → F → D} {nd : Nat → D → C → Nat} {cs : List C} {ws : Nat → List D}
    {m : Nat}
    [∀ t d, Decidable ((W.movingWholesWith q nd).Continues (MemberCarried (activeAcross W) q) t d)]
    {alive : Nat → List D} (census : (W.movingWholesWith q nd).Census alive)
    (more : L.More cs) (taking : L.Taking W)
    (distinct : ∀ t, Distinct (ws t)) (into : ∀ t f, f ∈ L.present t → q t f ∈ ws t)
    (sizes : ∀ t d, d ∈ ws t →
      count (L.present t) (fun f => if q t f = d then total cs (L.take t f) else 0) ≤ m)
    (together : ∀ t f g, activeAcross W t f → activeAcross W t g → q t f = q t g →
      q (t + 1) f = q (t + 1) g) :
    (W.movingWholesWith q nd).UnceasingFrom (MemberCarried (activeAcross W) q) :=
  Flow.More.unceasingFrom (L := L.movingWholes q ws) census distinct (Flow.movingWholes_taking taking)
    (more.movingWholes_more distinct into sizes) (noSplit_of_together together)

/-! ## Loops in time -/

/-- **A traced line of predecessors returns to a label.** Where every listed member, at every step
from `T + w` through `T + N`, has a listed predecessor in `Q` within the `w` steps before
(`PredecessorsWithin`), and a labelling of events sends each listed member at each step from `T`
through `T + N` into the list `ys`, every listed member `x` at a step `t` from `T + ys.length · w`
through `T + N` is reached, within the closure of `Q`, from an event `b` of a listed member that is
reached by a chain of `Q` from an earlier event `a` of a listed member bearing the same label, with
`T ≤ a.2`, `t ≤ a.2 + ys.length · w` and `a.2 < b.2 ≤ t`. The pigeonhole (`revisits_within`) is
applied to the labels of the traced line (`trace_back`), not to its members. -/
theorem returns_to_label {α : Type u} {β : Type v} {xs : List α} {Q : α × Nat → α × Nat → Prop}
    {T N w : Nat} (pred : PredecessorsWithin xs Q T N w) (label : α × Nat → β) {ys : List β}
    (into : ∀ x, x ∈ xs → ∀ s, T ≤ s → s ≤ T + N → label (x, s) ∈ ys)
    {x : α} (member : x ∈ xs) {t : Nat} (late : T + ys.length * w ≤ t) (within : t ≤ T + N) :
    ∃ a b : α × Nat, a.1 ∈ xs ∧ b.1 ∈ xs ∧ label a = label b ∧ label b ∈ ys ∧ T ≤ a.2 ∧
      t ≤ a.2 + ys.length * w ∧ a.2 < b.2 ∧ b.2 ≤ t ∧ «及» Q a b ∧ «所闭» Q b (x, t) := by
  obtain ⟨h, start, held, steps⟩ := trace_back pred ys.length x t member late within
  have line : ∀ n, n < ys.length → «逆» (fun a b => Q a b ∧ a.2 < b.2) (h n) (h (n + 1)) := steps
  have back : ∀ n, n ≤ ys.length → «所闭» (fun a b => Q a b ∧ a.2 < b.2) (h n) (h 0) :=
    fun n le => «所闭之逆».mp («线则所闭» line n le)
  have upper : ∀ n, n ≤ ys.length → (h n).2 ≤ t := fun n le => by
    have ending : (h n).2 ≤ (h 0).2 :=
      back n le (fun z => (h n).2 ≤ z.2)
        (fun _ _ before step => Nat.le_trans before (Nat.le_of_lt step.2)) (Nat.le_refl _)
    rw [start] at ending
    exact ending
  have lower : ∀ n, n ≤ ys.length → T ≤ (h n).2 := fun n le =>
    le_of_add_le_add_right (ys.length * w) (Nat.le_trans late (held n le).2)
  have labelled : ∀ n, n ≤ ys.length → label (h n) ∈ ys := fun n le =>
    into (h n).1 (held n le).1 (h n).2 (lower n le) (Nat.le_trans (upper n le) within)
  obtain ⟨i, j, lt, le, same⟩ := revisits_within ys (fun n => label (h n)) labelled
  obtain ⟨d, gap⟩ := gap_of_lt lt
  subst gap
  have inside : i ≤ ys.length := Nat.le_trans (Nat.le_add_right i _) le
  obtain ⟨m, counted⟩ := «及即迭».mp («线则及» line d i le)
  have loop : «及» (fun a b => Q a b ∧ a.2 < b.2) (h (i + (d + 1))) (h i) :=
    «及即迭».mpr ⟨m, («迭之逆» (m + 1)).mp counted⟩
  have onward : «所闭» (fun a b => Q a b ∧ a.2 < b.2) (h i) (h 0) := back i inside
  obtain ⟨_, first, rest⟩ := «及当且仅当一步而所闭».mp loop
  have later : (h (i + (d + 1))).2 < (h i).2 :=
    rest (fun z => (h (i + (d + 1))).2 < z.2) (fun _ _ before step => Nat.lt_trans before step.2)
      first.2
  rw [start] at onward
  exact ⟨h (i + (d + 1)), h i, (held _ le).1, (held i inside).1, same.symm, labelled i inside,
    lower _ le, (held _ le).2, later, upper i inside,
    «及之单调» (fun _ _ q => q.1) _ _ loop, «所闭之单调» (fun _ _ q => q.1) _ _ onward⟩

/-- **`FiniteCycles.returns_in_time` is the case of `returns_to_label` at the label `Prod.fst`**:
its landed statement, with `ys := xs`. -/
theorem returns_in_time_as_case {α : Type u} {xs : List α} {Q : α × Nat → α × Nat → Prop}
    {T N w : Nat} (pred : PredecessorsWithin xs Q T N w) {x : α} (member : x ∈ xs)
    {t : Nat} (late : T + xs.length * w ≤ t) (within : t ≤ T + N) :
    ∃ y s s', y ∈ xs ∧ t ≤ s + xs.length * w ∧ s < s' ∧ s' ≤ t ∧ «及» Q (y, s) (y, s') ∧
      «所闭» Q (y, s') (x, t) :=
  match returns_to_label pred Prod.fst (fun _ m _ _ _ => m) member late within with
  | ⟨a, b, _, member', same, _, _, early, later, ending, loop, onward⟩ =>
    ⟨b.1, a.2, b.2, member', early, later, ending,
      Eq.subst (motive := fun z => «及» Q (z, a.2) (b.1, b.2)) same loop, onward⟩

/-- **Predecessors pass along a moving grouping, where every listed label is inhabited at each step.**
Along a grouping `q` that moves, sending the listed members at each step of the stretch into `ys`,
where at each step
from `T + w` through `T + N` every listed label holds a listed member, each listed label has a listed
predecessor within the `w` steps before in the image of `Q` along `(f, t) ↦ (q t f, t)`. Neither loop
law of this module goes through it (`returns_to_label` needs no regrouping); it answers whether
`FiniteCycles.PredecessorsWithin.regroup` needs a fixed grouping: it does not. -/
theorem predecessorsWithin_moving {α : Type u} {β : Type v} {xs : List α}
    {Q : α × Nat → α × Nat → Prop} {T N w : Nat} {ys : List β} (q : Nat → α → β)
    (pred : PredecessorsWithin xs Q T N w) (into : ∀ t, T ≤ t → t ≤ T + N → ∀ x, x ∈ xs → q t x ∈ ys)
    (onto : ∀ t, T + w ≤ t → t ≤ T + N → ∀ y, y ∈ ys → ∃ x, x ∈ xs ∧ q t x = y) :
    PredecessorsWithin ys («像» (fun a : α × Nat => (q a.2 a.1, a.2)) Q) T N w :=
  fun y listed t late within =>
    match onto t late within y listed with
    | ⟨x, member, named⟩ => match pred x member t late within with
      | ⟨x', s, member', before, near, edge⟩ =>
        ⟨q s x', s, into s (le_of_add_le_add_right w (Nat.le_trans late near))
            (Nat.le_trans (Nat.le_of_lt before) within) x' member', before, near,
          ⟨(x', s), (x, t), rfl, edge, congrArg (fun z => (z, t)) named⟩⟩

/-- **`FiniteCycles.PredecessorsWithin.regroup` is the constant case of `predecessorsWithin_moving`**:
its landed statement. -/
theorem regroup_as_case {α : Type u} {β : Type v} {xs : List α} {Q : α × Nat → α × Nat → Prop}
    {T N w : Nat} {ys : List β} (q : α → β) (pred : PredecessorsWithin xs Q T N w)
    (into : ∀ x, x ∈ xs → q x ∈ ys) (onto : ∀ y, y ∈ ys → ∃ x, x ∈ xs ∧ q x = y) :
    PredecessorsWithin ys («像» (fun a : α × Nat => (q a.1, a.2)) Q) T N w :=
  predecessorsWithin_moving (fun _ => q) pred (fun _ _ _ => into) (fun _ _ _ => onto)

/-- **A chain of an image, pointed, passes to another image of the same relation.** For maps `f`, `g`
from `α` and a property `K`, where any `K`-point and any point with the same `f`-image that steps by `R`
have the same `g`-image and step to a `K`-point (`fine`), every chain of the `f`-image of `R` from `x`
to `y`, started at a `K`-point `a` over `x`, ends at a `K`-point `b` over `y` with a chain of the
`g`-image of `R` from `g a` to `g b`. One induction behind `LabelsFeedBefore.coarsen` and
`WhatLasts.WholeLoopInTime.lift` (`wholeLoopInTime_lift_as_case`). -/
theorem image_reach_along {α : Type u} {β : Type v} {γ : Type w} {R : α → α → Prop} (f : α → β) (g : α → γ) (K : α → Prop)
    (fine : ∀ a a' b', K a → f a = f a' → R a' b' → g a = g a' ∧ K b') :
    ∀ {x y : β}, «及» («像» f R) x y → ∀ a, K a → f a = x →
      ∃ b, K b ∧ f b = y ∧ «及» («像» g R) (g a) (g b)
  | _, _, .one ⟨a', b', named', r, ended⟩, a, ka, named =>
    match fine a a' b' ka (named.trans named'.symm) r with
    | ⟨same, kb⟩ => ⟨b', kb, ended, .one ⟨a', b', same.symm, r, rfl⟩⟩
  | _, _, .more ⟨a', b', named', r, ended⟩ rest, a, ka, named =>
    match fine a a' b' ka (named.trans named'.symm) r with
    | ⟨same, kb⟩ => match image_reach_along f g K fine rest b' kb ended with
      | ⟨b, kb', ended', reach⟩ => ⟨b, kb', ended', .more ⟨a', b', same.symm, r, rfl⟩ reach⟩

/-- **Wholes feed one another before a step, the grouping moving**: feeding before read through
`(f, t) ↦ (q t f, t)`, by the grammar's image. Label `x.1` at step `x.2` feeds label `y.1` before step
`y.2` where a member then labelled `x.1` gives at `x.2` to a condition required there by a member
labelled `y.1` at `y.2`. A label is a name; it need not be a whole that continues. -/
def LabelsFeedBefore (L : Flow F C) (W : Web F C) (members : List F) (q : Nat → F → D) :
    D × Nat → D × Nat → Prop :=
  «像» (fun a : F × Nat => (q a.2 a.1, a.2)) (FeedsBefore L W members)

/-- **At a constant grouping labels feeding before are wholes feeding before**
(`WhatLasts.WholesFeedBefore`), by definition. -/
theorem labelsFeedBefore_const (L : Flow F C) (W : Web F C) (members : List F) (p : F → D) :
    LabelsFeedBefore L W members (fun _ => p) = WholesFeedBefore L W members p := rfl

/-- **A loop of a moving whole in time, along the continuation**: label `e` at step `s'` is reached
by labels feeding before from label `d` at step `s`, and continues it, link by link, through members
carried across each step between. -/
def LoopAlong (L : Flow F C) (W : Web F C) (members : List F) (q : Nat → F → D)
    (d : D) (s : Nat) (e : D) (s' : Nat) : Prop :=
  «及» (LabelsFeedBefore L W members q) (d, s) (e, s') ∧
    Web.Linked (MemberCarried (fun _ f => f ∈ members) q) s d s' e

section Loops

variable {L : Flow F C} {W : Web F C} {members : List F} {q : Nat → F → D}

/-- **A link of labels runs forward in time** (near-definitional: a projection of the link). -/
theorem LabelsFeedBefore.rises {x y : D × Nat} (link : LabelsFeedBefore L W members q x y) :
    x.2 < y.2 := by
  obtain ⟨a, b, named, edge, ended⟩ := link
  subst named
  subst ended
  exact edge.2.2.1

/-- **A chain of labels feeding before runs forward in time** (`FiniteCycles.within_end`). -/
theorem LabelsFeedBefore.later {x y : D × Nat} (reach : «及» (LabelsFeedBefore L W members q) x y) :
    x.2 < y.2 :=
  (within_end (fun _ _ link => LabelsFeedBefore.rises link) reach).1

/-- A pointed chain of labels passes to a coarser grouping. Refinement is used at the sources
of the links, all between the starting step (inclusive) and the final step (exclusive). -/
theorem LabelsFeedBefore.coarsen {E : Type} {q' : Nat → F → E} {x y : D × Nat}
    (finer : ∀ t, x.2 ≤ t → t < y.2 → ∀ f g, f ∈ members → g ∈ members →
      q t f = q t g → q' t f = q' t g)
    (reach : «及» (LabelsFeedBefore L W members q) x y) (a : F × Nat)
    (member : a.1 ∈ members) (named : (q a.2 a.1, a.2) = x) :
    ∃ b : F × Nat, b.1 ∈ members ∧ (q b.2 b.1, b.2) = y ∧
      «及» (LabelsFeedBefore L W members q') (q' a.2 a.1, a.2) (q' b.2 b.1, b.2) := by
  let Q := fun u v : F × Nat => FeedsBefore L W members u v ∧ v.2 ≤ y.2
  let atLabel := fun u : F × Nat => (q u.2 u.1, u.2)
  let atCoarse := fun u : F × Nat => (q' u.2 u.1, u.2)
  have bounded := (within_end (fun _ _ edge => LabelsFeedBefore.rises edge) reach).2
  have path : «及» («像» atLabel Q) x y :=
    «及之单调» (fun _ _ ⟨⟨u, v, hu, edge, hv⟩, le⟩ =>
      ⟨u, v, hu, ⟨edge, Nat.le_trans (Nat.le_of_eq (congrArg (fun z : D × Nat => z.2) hv)) le⟩, hv⟩) _ _ bounded
  obtain ⟨b, ⟨mb, _⟩, ended, chain⟩ := image_reach_along atLabel atCoarse
    (fun u => u.1 ∈ members ∧ x.2 ≤ u.2)
    (fun ⟨f, t⟩ ⟨g, t'⟩ v ⟨mf, lower⟩ same (edge : Q _ v) => by
      have time : t = t' := congrArg Prod.snd same
      subst time
      have later := edge.1.2.2.1
      exact ⟨Prod.ext (finer t lower (Nat.lt_of_lt_of_le later edge.2) f g mf edge.1.1
          (congrArg Prod.fst same)) rfl, edge.1.2.1, Nat.le_trans lower (Nat.le_of_lt later)⟩)
    path a ⟨member, Nat.le_of_eq (congrArg Prod.snd named).symm⟩ named
  exact ⟨b, mb, ended, «及之单调» (fun _ _ ⟨u, v, hu, edge, hv⟩ =>
    ⟨u, v, hu, edge.1, hv⟩) _ _ chain⟩

/-- A loop between specified members' wholes passes to any grouping coarser on the closed
interval between its endpoints. Refinement at the final step identifies the specified endpoint. -/
theorem LoopAlong.coarsen {E : Type} {q' : Nat → F → E} {s s' : Nat}
    (finer : ∀ t, s ≤ t → t ≤ s' → ∀ f g, f ∈ members → g ∈ members →
      q t f = q t g → q' t f = q' t g)
    {f g : F} (member : f ∈ members) (member' : g ∈ members)
    (loop : LoopAlong L W members q (q s f) s (q s' g) s') :
    LoopAlong L W members q' (q' s f) s (q' s' g) s' := by
  obtain ⟨⟨h, u⟩, mh, ended, chain⟩ := LabelsFeedBefore.coarsen
    (fun t le lt => finer t le (Nat.le_of_lt lt)) loop.1 (f, s) member rfl
  have time : u = s' := congrArg Prod.snd ended
  subst time
  have same := finer u (Web.Linked.steps_le loop.2) (Nat.le_refl u) h g mh member' (congrArg Prod.fst ended)
  exact ⟨Eq.subst (motive := fun z => «及» (LabelsFeedBefore L W members q') (q' s f, s) (z, u))
      same chain, linked_coarsen loop.2 finer f g member member' rfl rfl⟩

/-- **`WhatLasts.WholeLoopInTime.lift` is a case of `image_reach_along`**: its landed statement
(where the grouping keeps members apart, a loop of the whole of a member is a loop of that member),
proved at the identity on events and members as the property. -/
theorem wholeLoopInTime_lift_as_case (p : F → D)
    (apart : ∀ f g, f ∈ members → g ∈ members → p f = p g → f = g) {f : F} (member : f ∈ members)
    {s s' : Nat} (loop : WholeLoopInTime L W members p (p f) s s') : LoopInTime L W members f s s' :=
  match image_reach_along (R := FeedsBefore L W members) (fun a : F × Nat => (p a.1, a.2))
      (fun a => a) (fun a => a.1 ∈ members)
      (fun _ _ _ ma same edge =>
        ⟨Prod.ext (apart _ _ ma edge.1 (Prod.mk.inj same).1) (Prod.mk.inj same).2, edge.2.1⟩)
      loop (f, s) member rfl with
  | ⟨b, mb, ended, reach⟩ =>
    have last : b = (f, s') :=
      Prod.ext (apart _ _ mb member (Prod.mk.inj ended).1) (Prod.mk.inj ended).2
    Eq.subst (motive := fun z => «及» (FeedsBefore L W members) (f, s) z) last
      («及之单调» (fun x _ ⟨_, b', ha, r, hb⟩ =>
        Eq.subst (motive := fun z => FeedsBefore L W members x z) hb
          (Eq.subst (motive := fun z => FeedsBefore L W members z b') ha r)) _ _ reach)

/-- **The plural premise for a moving grouping, read at the step of giving.** Under the premises of
`WhatLasts.fed_within_window` (a list closed under feeding whose members each consume, at every step of
a stretch, a required condition `need f` that balances there and falls by less than `w` across any `w`
steps of it), where no member gives, at a step of the stretch, to the consumed condition of a member
then in its whole (itself included), every member at every step from `T + w` through `T + N` is fed before, within the
`w` steps before, by a member in another whole at the step of giving. `returns_to_label` then applies
as it stands, at any labelling. -/
theorem predecessorsWithin_between {T N w : Nat} (need : F → C)
    (closed : L.FedClosed W (fun f => f ∈ members))
    (balances : ∀ f ∈ members, ∀ k, k < N → L.BalancesOn W [need f] (T + k))
    (consumes : ∀ f ∈ members, ∀ k, k < N →
      W.requires (T + k) f (need f) ∧ f ∈ L.present (T + k) ∧ 0 < L.take (T + k) f (need f))
    (keeps : ∀ f ∈ members, ∀ k, k + w ≤ N →
      W.level (T + k) (need f) < W.level (T + k + w) (need f) + w)
    (noReturn : ∀ f ∈ members, ∀ g ∈ members, ∀ k, k < N → q (T + k) g = q (T + k) f →
      L.give (T + k) g (need f) = 0) :
    PredecessorsWithin members
      (fun a b => q a.2 a.1 ≠ q a.2 b.1 ∧ FeedsBefore L W members a b) T N w :=
  fun f member t late within =>
    match fed_within_window need closed balances consumes keeps f member t late within with
    | ⟨g, k, inside, before, near, feeds, gives⟩ =>
      ⟨g, T + k, feeds.1, before, near, ⟨fun same => Nat.lt_irrefl 0 (Nat.lt_of_lt_of_le gives
        (Nat.le_of_eq (noReturn f member g feeds.1 k inside same))), feeds⟩⟩

/-- **The line of members' feeding returns to a label.** Where every member at every step from
`T + w` through `T + N` is fed before by a member within the `w` steps before (`pred`), and the labels
the members bear at the steps from `T` through `T + N` lie in `wholes`, every member `x` at every step
`t` from `T + wholes.length · w` through `T + N` is reached, by labels feeding before (within their
closure), from the end of a loop of a label `e` in `wholes` from step `s` to step `s'`, with
`t ≤ s + wholes.length · w` and `s < s' ≤ t`. No premise asks a label to stay inhabited. -/
theorem label_loops_in_time {T N w : Nat} {wholes : List D}
    (pred : PredecessorsWithin members (FeedsBefore L W members) T N w)
    (into : ∀ f, f ∈ members → ∀ s, T ≤ s → s ≤ T + N → q s f ∈ wholes)
    {x : F} (member : x ∈ members) {t : Nat} (late : T + wholes.length * w ≤ t)
    (within : t ≤ T + N) :
    ∃ e s s', e ∈ wholes ∧ t ≤ s + wholes.length * w ∧ s < s' ∧ s' ≤ t ∧
      «及» (LabelsFeedBefore L W members q) (e, s) (e, s') ∧
        «所闭» (LabelsFeedBefore L W members q) (e, s') (q t x, t) :=
  match returns_to_label pred (fun a => q a.2 a.1) into member late within with
  | ⟨a, b, _, _, same, listed, _, early, later, ending, loop, onward⟩ =>
    ⟨q b.2 b.1, a.2, b.2, listed, early, later, ending,
      Eq.subst (motive := fun z => «及» (LabelsFeedBefore L W members q) (z, a.2) (q b.2 b.1, b.2)) same
        («保之及» (S := LabelsFeedBefore L W members q) (fun a : F × Nat => (q a.2 a.1, a.2))
          (fun x y r => ⟨x, y, rfl, r, rfl⟩) loop),
      «保之所闭» (S := LabelsFeedBefore L W members q) (fun a : F × Nat => (q a.2 a.1, a.2))
        (fun x y r => «缘在所闭» ⟨x, y, rfl, r, rfl⟩) onward⟩

/-- **`WhatLasts.wholes_loops_in_time` is a case of `label_loops_in_time`**: its landed statement,
under its premises (a list closed under feeding whose members each consume, at every step of a
stretch, a required condition that balances there and falls by less than `w` across any `w` steps of
it; a fixed grouping into listed wholes, each holding a member), proved by the label law at the
constant grouping, with `onto` used once, to find a member of the target whole. -/
theorem wholes_loops_in_time_as_case {T N w : Nat} (need : F → C)
    (closed : L.FedClosed W (fun f => f ∈ members))
    (balances : ∀ f ∈ members, ∀ k, k < N → L.BalancesOn W [need f] (T + k))
    (consumes : ∀ f ∈ members, ∀ k, k < N →
      W.requires (T + k) f (need f) ∧ f ∈ L.present (T + k) ∧ 0 < L.take (T + k) f (need f))
    (keeps : ∀ f ∈ members, ∀ k, k + w ≤ N →
      W.level (T + k) (need f) < W.level (T + k + w) (need f) + w)
    (p : F → D) {wholes : List D}
    (into : ∀ f, f ∈ members → p f ∈ wholes) (onto : ∀ d, d ∈ wholes → ∃ f, f ∈ members ∧ p f = d) :
    ∀ d ∈ wholes, ∀ t, T + wholes.length * w ≤ t → t ≤ T + N →
      ∃ e s s', e ∈ wholes ∧ t ≤ s + wholes.length * w ∧ s' ≤ t ∧
        WholeLoopInTime L W members p e s s' ∧
          «所闭» (WholesFeedBefore L W members p) (e, s') (d, t) :=
  fun d listed t late within =>
    match onto d listed with
    | ⟨_, member, named⟩ =>
      match label_loops_in_time (q := fun _ => p)
          (predecessorsWithin_feedsBefore need closed balances consumes keeps)
          (fun f m _ _ _ => into f m) member late within with
      | ⟨e, s, s', listed', early, _, ending, loop, onward⟩ =>
        ⟨e, s, s', listed', early, ending, loop,
          Eq.subst (motive := fun z => «所闭» (WholesFeedBefore L W members p) (e, s') (z, t)) named
            onward⟩

/-- **`WhatLasts.wholes_plural_loops_in_time` is a case of `returns_to_label`**: its landed
statement, under its premises, proved through the plural premise read at the step of giving
(`predecessorsWithin_between` at the constant grouping), the pigeonhole on the labels of the traced
line, and the image of the line's links, with `onto` used once, to find a member of the target whole.
For a grouping that moves the plural relation compares two labels at the step of giving, which is not
a relation of the image's two labels `(q a.2 a.1, q b.2 b.1)`; so no plural law of labels is posed
there, and `predecessorsWithin_between` with `returns_to_label` is what holds. -/
theorem wholes_plural_loops_in_time_as_case {T N w : Nat} (need : F → C)
    (closed : L.FedClosed W (fun f => f ∈ members))
    (balances : ∀ f ∈ members, ∀ k, k < N → L.BalancesOn W [need f] (T + k))
    (consumes : ∀ f ∈ members, ∀ k, k < N →
      W.requires (T + k) f (need f) ∧ f ∈ L.present (T + k) ∧ 0 < L.take (T + k) f (need f))
    (keeps : ∀ f ∈ members, ∀ k, k + w ≤ N →
      W.level (T + k) (need f) < W.level (T + k + w) (need f) + w)
    (p : F → D) {wholes : List D}
    (into : ∀ f, f ∈ members → p f ∈ wholes) (onto : ∀ d, d ∈ wholes → ∃ f, f ∈ members ∧ p f = d)
    (noReturn : ∀ f ∈ members, ∀ g ∈ members, p g = p f → ∀ k, k < N →
      L.give (T + k) g (need f) = 0) :
    let feeds := fun a b : D × Nat => a.1 ≠ b.1 ∧ WholesFeedBefore L W members p a b
    ∀ d ∈ wholes, ∀ t, T + wholes.length * w ≤ t → t ≤ T + N →
      ∃ e s s', e ∈ wholes ∧ t ≤ s + wholes.length * w ∧ s < s' ∧ s' ≤ t ∧
        «及» feeds (e, s) (e, s') ∧ «所闭» feeds (e, s') (d, t) :=
  fun d listed t late within =>
    match onto d listed with
    | ⟨_, member, named⟩ =>
      match returns_to_label
          (predecessorsWithin_between (q := fun _ => p) need closed balances consumes keeps
            (fun f mf g mg k inside same => noReturn f mf g mg same k inside))
          (fun a => p a.1) (fun f m _ _ _ => into f m) member late within with
      | ⟨a, b, _, _, same, listed', _, early, later, ending, loop, onward⟩ =>
        ⟨p b.1, a.2, b.2, listed', early, later, ending,
          Eq.subst (motive := fun z => «及» (fun a b : D × Nat => a.1 ≠ b.1 ∧
              WholesFeedBefore L W members p a b) (z, a.2) (p b.1, b.2)) same
            («保之及» (S := fun a b : D × Nat => a.1 ≠ b.1 ∧ WholesFeedBefore L W members p a b)
              (fun a : F × Nat => (p a.1, a.2)) (fun x y r => ⟨r.1, x, y, rfl, r.2, rfl⟩) loop),
          Eq.subst (motive := fun z => «所闭» (fun a b : D × Nat => a.1 ≠ b.1 ∧
              WholesFeedBefore L W members p a b) (p b.1, b.2) (z, t)) named
            («保之所闭» (S := fun a b : D × Nat => a.1 ≠ b.1 ∧ WholesFeedBefore L W members p a b)
              (fun a : F × Nat => (p a.1, a.2))
              (fun x y r => «缘在所闭» ⟨r.1, x, y, rfl, r.2, rfl⟩) onward)⟩

/-- The member feeding path behind the continuation bound. Labelling by a fixed class gives
two events of that class on one traced path. If its members share a moving whole at the later
event, the path ends in the starting member's whole there and continues to the target. -/
theorem member_line_in_time {D₀ : Type} {T N w : Nat} (q₀ : F → D₀) {wholes : List D₀}
    (pred : PredecessorsWithin members (FeedsBefore L W members) T N w)
    (into : ∀ f, f ∈ members → q₀ f ∈ wholes)
    (finer : ∀ t, T ≤ t → t ≤ T + N → ∀ f g, f ∈ members → g ∈ members → q₀ f = q₀ g →
      q t f = q t g)
    {x : F} (member : x ∈ members) {t : Nat} (late : T + wholes.length * w ≤ t)
    (within : t ≤ T + N) :
    ∃ a b : F × Nat, a.1 ∈ members ∧ b.1 ∈ members ∧ q₀ a.1 = q₀ b.1 ∧
      q b.2 a.1 = q b.2 b.1 ∧ T ≤ a.2 ∧ t ≤ a.2 + wholes.length * w ∧ a.2 < b.2 ∧ b.2 ≤ t ∧
      «及» (FeedsBefore L W members) a b ∧ «所闭» (FeedsBefore L W members) b (x, t) := by
  obtain ⟨a, b, ma, mb, same, _, start, near, later, ending, path, onward⟩ :=
    returns_to_label pred (fun a => q₀ a.1) (fun f m _ _ _ => into f m) member late within
  exact ⟨a, b, ma, mb, same, finer b.2 (Nat.le_trans start (Nat.le_of_lt later))
    (Nat.le_trans ending within) _ _ ma mb same, start, near, later, ending, path, onward⟩

/-- **Loops along the continuation: the window is the covering-list length times the predecessor window.**
Where every member at every step from `T + w` through `T + N` is fed before by a member within the
`w` steps before (`pred`), `q₀` is a fixed grouping of the members into a list `wholes` holding its
classes, and at every step of the stretch members of one class of `q₀` share a moving whole (`finer`),
every member
`x` at every step `t` from `T + wholes.length · w` through `T + N` is reached, by labels feeding
before (within their closure), from the end of a loop along the continuation of the whole of one
member `f`, from its whole at `s` to its whole at `s'`, with `t ≤ s + wholes.length · w` and
`s < s' ≤ t`; the loop's chain of carried wholes is carried by `f` throughout. No premise asks a class
to be inhabited or a label to stay listed. Because the chain is carried by one listed member, the
`Web.Linked` conjunct of the conclusion holds of any listed member (`linked_member`); what the
conclusion adds is a chain of labels feeding before from the whole holding `f` at `s` to the whole
holding `f` at `s'`. -/
theorem loops_along_in_time {D₀ : Type} {T N w : Nat} (q₀ : F → D₀) {wholes : List D₀}
    (pred : PredecessorsWithin members (FeedsBefore L W members) T N w)
    (into : ∀ f, f ∈ members → q₀ f ∈ wholes)
    (finer : ∀ t, T ≤ t → t ≤ T + N → ∀ f g, f ∈ members → g ∈ members → q₀ f = q₀ g →
      q t f = q t g)
    {x : F} (member : x ∈ members) {t : Nat} (late : T + wholes.length * w ≤ t)
    (within : t ≤ T + N) :
    ∃ f s s', f ∈ members ∧ t ≤ s + wholes.length * w ∧ s < s' ∧ s' ≤ t ∧
      LoopAlong L W members q (q s f) s (q s' f) s' ∧
        «所闭» (LabelsFeedBefore L W members q) (q s' f, s') (q t x, t) :=
  match member_line_in_time q₀ pred into finer member late within with
  | ⟨a, b, ma, _, _, meet, _, early, later, ending, loop, onward⟩ =>
    have reach : «及» (LabelsFeedBefore L W members q) (q a.2 a.1, a.2) (q b.2 a.1, b.2) :=
      Eq.subst (motive := fun z => «及» (LabelsFeedBefore L W members q) (q a.2 a.1, a.2) (z, b.2))
        meet.symm
        («保之及» (S := LabelsFeedBefore L W members q) (fun a : F × Nat => (q a.2 a.1, a.2))
          (fun x y r => ⟨x, y, rfl, r, rfl⟩) loop)
    have closure : «所闭» (LabelsFeedBefore L W members q) (q b.2 a.1, b.2) (q t x, t) :=
      Eq.subst (motive := fun z => «所闭» (LabelsFeedBefore L W members q) (z, b.2) (q t x, t))
        meet.symm
        («保之所闭» (S := LabelsFeedBefore L W members q) (fun a : F × Nat => (q a.2 a.1, a.2))
          (fun x y r => «缘在所闭» ⟨x, y, rfl, r, rfl⟩) onward)
    match le_dest (Nat.le_of_lt later) with
    | ⟨k, gap⟩ =>
      ⟨a.1, a.2, b.2, ma, early, later, ending,
        ⟨reach, Eq.subst (motive := fun z => Web.Linked (MemberCarried (fun _ f => f ∈ members) q)
            a.2 (q a.2 a.1) z (q z a.1)) gap.symm (linked_member a.2 k fun _ _ => ma)⟩,
        closure⟩

/-- **The members' own case: no premise on the grouping.** Where every member at every step from
`T + w` through `T + N` is fed before by a member within the `w` steps before (`pred`), every member at
every step `t` from `T + members.length · w` through `T + N` is reached from the end of a loop along
the continuation of the whole of one member, within `members.length · w` steps: `loops_along_in_time`
at the finest grouping, each member its own class. It is the members' law
(`FiniteCycles.returns_in_time`) read through the image; nothing is added to it. -/
theorem loops_along_in_time_members {T N w : Nat}
    (pred : PredecessorsWithin members (FeedsBefore L W members) T N w)
    {x : F} (member : x ∈ members) {t : Nat} (late : T + members.length * w ≤ t)
    (within : t ≤ T + N) :
    ∃ f s s', f ∈ members ∧ t ≤ s + members.length * w ∧ s < s' ∧ s' ≤ t ∧
      LoopAlong L W members q (q s f) s (q s' f) s' ∧
        «所闭» (LabelsFeedBefore L W members q) (q s' f, s') (q t x, t) :=
  loops_along_in_time (fun f => f) pred (fun _ m => m)
    (fun t _ _ _ _ _ _ same => congrArg (q t) same) member late within

/-- **Wholes that do not split on a stretch keep the classes of its first step.** Where across each
step of the stretch from `T` to `T + N` members sharing a whole before the step share one after it,
members sharing a whole at `T` share one at every step of the stretch. The grammar's `kept_onward` at
the region `T ≤ n ∧ (n ≤ T + N → q n f = q n g)`. -/
theorem finer_of_together {T N : Nat}
    (together : ∀ t, T ≤ t → t < T + N → ∀ f g, f ∈ members → g ∈ members → q t f = q t g →
      q (t + 1) f = q (t + 1) g) :
    ∀ t, T ≤ t → t ≤ T + N → ∀ f g, f ∈ members → g ∈ members → q T f = q T g → q t f = q t g :=
  fun _ le bound f g mf mg same =>
    (kept_onward (I := fun n => T ≤ n ∧ (n ≤ T + N → q n f = q n g))
      (fun n held => ⟨Nat.le_succ_of_le held.1, fun le' =>
        together n held.1 (Nat.lt_of_succ_le le') f g mf mg (held.2 (Nat.le_of_succ_le le'))⟩)
      ⟨Nat.le_refl T, fun _ => same⟩ le).2 bound

/-- **Wholes that do not split on the stretch: the bound counts the wholes of step `T`.** Where
every member at every step from `T + w` through `T + N` is fed before within `w` steps, the members'
wholes at step `T` lie in the list `wholes`, and across each step of the stretch members sharing a
whole before the step share one after it, every member at every step `t` from `T + wholes.length · w`
through `T + N` is reached from the end of a loop along the continuation of the whole of one member,
within `wholes.length · w` steps. Wholes may merge on the way: merging never raises the bound; after a
split the law applies again from the later step. -/
theorem loops_along_in_time_unsplit {T N w : Nat} {wholes : List D}
    (pred : PredecessorsWithin members (FeedsBefore L W members) T N w)
    (into : ∀ f, f ∈ members → q T f ∈ wholes)
    (together : ∀ t, T ≤ t → t < T + N → ∀ f g, f ∈ members → g ∈ members → q t f = q t g →
      q (t + 1) f = q (t + 1) g)
    {x : F} (member : x ∈ members) {t : Nat} (late : T + wholes.length * w ≤ t)
    (within : t ≤ T + N) :
    ∃ f s s', f ∈ members ∧ t ≤ s + wholes.length * w ∧ s < s' ∧ s' ≤ t ∧
      LoopAlong L W members q (q s f) s (q s' f) s' ∧
        «所闭» (LabelsFeedBefore L W members q) (q s' f, s') (q t x, t) :=
  loops_along_in_time (q T) pred into (finer_of_together together) member late within

/-- **Where a label keeps a member across each step, its label loops are loops along the
continuation** (near-definitional): a loop of label `d` from `s` to `s'`, with some listed member in
`d` before and after each step between, is a loop of `d` along the continuation. -/
theorem LoopAlong.of_label {d : D} {s s' : Nat}
    (kept : ∀ t, s ≤ t → t < s' → MemberCarried (fun _ f => f ∈ members) q t d d)
    (loop : «及» (LabelsFeedBefore L W members q) (d, s) (d, s')) : LoopAlong L W members q d s d s' :=
  match le_dest (Nat.le_of_lt (LabelsFeedBefore.later loop)) with
  | ⟨_, gap⟩ =>
    ⟨loop, Eq.subst (motive := fun z => Web.Linked (MemberCarried (fun _ f => f ∈ members) q) s d z d)
      gap.symm (linked_kept fun j lt => kept (s + j) (Nat.le_add_right s j)
        (Eq.subst (motive := fun z => s + j < z) gap.symm (Nat.add_lt_add_left lt s)))⟩

/-- **A members' loop in time is a loop along the continuation**, under any moving grouping
(near-definitional: the image of the loop, with `linked_member`): the loop of `f` from `s` to `s'` is
a loop of `f`'s whole at `s` to `f`'s whole at `s'`, carried by `f`. -/
theorem _root_.Becoming.WhatLasts.LoopInTime.along (p : Nat → F → D) {f : F} {s s' : Nat}
    (loop : LoopInTime L W members f s s') : LoopAlong L W members p (p s f) s (p s' f) s' :=
  have member : f ∈ members := match «及之首步» loop with | ⟨_, edge⟩ => edge.1
  match le_dest (Nat.le_of_lt (feedsBefore_reach loop).1) with
  | ⟨k, gap⟩ =>
    ⟨«保之及» (S := LabelsFeedBefore L W members p) (fun a : F × Nat => (p a.2 a.1, a.2))
        (fun x y r => ⟨x, y, rfl, r, rfl⟩) loop,
      Eq.subst (motive := fun z => Web.Linked (MemberCarried (fun _ f => f ∈ members) p) s (p s f) z
        (p z f)) gap.symm (linked_member s k fun _ _ => member)⟩

/-- **At a constant grouping a loop along the continuation is a loop of wholes in time**
(`WhatLasts.WholeLoopInTime`) whose end is its start, and conversely. -/
theorem loopAlong_const_iff {p : F → D} {d e : D} {s s' : Nat} :
    LoopAlong L W members (fun _ => p) d s e s' ↔ WholeLoopInTime L W members p d s s' ∧ e = d :=
  ⟨fun ⟨reach, linked⟩ =>
      have same : d = e := linked_const linked
      ⟨Eq.subst (motive := fun z => «及» (WholesFeedBefore L W members p) (d, s) (z, s')) same.symm
        reach, same.symm⟩,
   fun ⟨loop, same⟩ =>
      match «及之首步» loop with
      | ⟨_, a, _, named, edge, _⟩ =>
        have label : p a.1 = d := congrArg Prod.fst named
        match le_dest (Nat.le_of_lt (LabelsFeedBefore.later (q := fun _ => p) loop)) with
        | ⟨_, gap⟩ =>
          Eq.subst (motive := fun z => LoopAlong L W members (fun _ => p) d s z s') same.symm
            ⟨loop, Eq.subst (motive := fun z => Web.Linked (MemberCarried (fun _ f => f ∈ members)
                (fun _ => p)) s d z d) gap.symm
              (linked_kept fun _ _ => ⟨a.1, edge.1, label, label⟩)⟩⟩

/-- **A reach that crosses one step is one link**, for a relation whose links run forward in time. -/
theorem reach_one_step {R : D × Nat → D × Nat → Prop} (rises : ∀ x y, R x y → x.2 < y.2)
    {x y : D × Nat} (reach : «及» R x y) (next : y.2 = x.2 + 1) : R x y :=
  match «及当且仅当一步而所闭».mp reach with
  | ⟨z, r, rest⟩ => match «所闭当且仅当同一或及».mp rest with
    | .inl same => Eq.subst (motive := fun v => R x v) same r
    | .inr further => absurd (Nat.le_trans (rises _ _ r)
        (Nat.le_of_lt_succ (Eq.subst (motive := fun n => z.2 < n) next (within_end rises further).1)))
        (Nat.not_succ_le_self _)

end Loops

/-! ## The wholes' own flow, read along the continuation -/

section Through

variable [DecidableEq D] {L : Flow F C} {W : Web F C} {members : List F} {q : Nat → F → D}
  {nd : Nat → D → C → Nat}

/-- If the wholes of present formations are listed at the source step, a label link identifies
a member of the target whose whole received a feeding at the source step. -/
theorem LabelsFeedBefore.through {ws : Nat → List D}
    {x y : D × Nat}
    (into : ∀ f, f ∈ L.present x.2 → q x.2 f ∈ ws x.2)
    (link : LabelsFeedBefore L W members q x y) :
    x.2 < y.2 ∧ ∃ f, f ∈ members ∧ q y.2 f = y.1 ∧
      (L.movingWholes q ws).FedBy (W.movingWholesWith q nd) (q x.2 f, x.2) x := by
  obtain ⟨a, b, named, edge, ended⟩ := link
  subst named
  subst ended
  exact ⟨edge.2.2.1, b.1, edge.2.1, rfl,
    (Flow.movingWholes_fedBy_iff into).mpr ⟨b.1, a.1, rfl, rfl, edge.2.2.2⟩⟩

/-- If present formations and requirers at the giving step are members, and listed whole-mates
stay together on the chain's transitions, feeding followed by that chain gives a label link. -/
theorem LabelsFeedBefore.of_through {ws : Nat → List D} {s s' : Nat}
    (present : ∀ g, g ∈ L.present s → g ∈ members)
    (requirers : ∀ f c, W.requires s f c → f ∈ members)
    (together : ∀ t, s ≤ t → t < s' → ∀ f g, f ∈ members → g ∈ members → q t f = q t g →
      q (t + 1) f = q (t + 1) g)
    {d e e' : D} (later : s < s')
    (fed : (L.movingWholes q ws).FedBy (W.movingWholesWith q nd) (e, s) (d, s))
    (linked : Web.Linked (MemberCarried (fun _ f => f ∈ members) q) s e s' e') :
    LabelsFeedBefore L W members q (d, s) (e', s') :=
  match Flow.movingWholes_fedBy_members fed with
  | ⟨f, g, named, named', fedBy⟩ =>
    have mf : f ∈ members := match fedBy with | ⟨_, _, req, _, _⟩ => requirers _ _ req
    have mg : g ∈ members := match fedBy with | ⟨_, _, _, pres, _⟩ => present _ pres
    have ended : q s' f = e' := linked_eq_of_together (P := fun _ f => f ∈ members) linked together
      f (fun _ _ _ => mf) named
    ⟨(g, s), (f, s'), congrArg (fun z => (z, s)) named', ⟨mg, mf, later, fedBy⟩,
      congrArg (fun z => (z, s')) ended⟩

/-- If every present formation's whole is listed at the giving step, every present or requiring
formation there is a member, and listed whole-mates stay together on the intervening transitions,
a label link is exactly a feeding in the wholes' flow at the earlier date followed by listed-member carries from the recipient to the strictly later target. -/
theorem labelsFeedBefore_iff_through {ws : Nat → List D} {x y : D × Nat}
    (into : ∀ f, f ∈ L.present x.2 → q x.2 f ∈ ws x.2)
    (present : ∀ g, g ∈ L.present x.2 → g ∈ members)
    (requirers : ∀ f c, W.requires x.2 f c → f ∈ members)
    (together : ∀ t, x.2 ≤ t → t < y.2 → ∀ f g, f ∈ members → g ∈ members → q t f = q t g →
      q (t + 1) f = q (t + 1) g) :
    LabelsFeedBefore L W members q x y ↔
      x.2 < y.2 ∧ ∃ e, (L.movingWholes q ws).FedBy (W.movingWholesWith q nd) (e, x.2) x ∧
        Web.Linked (MemberCarried (fun _ f => f ∈ members) q) x.2 e y.2 y.1 := by
  constructor
  · intro link
    obtain ⟨later, f, member, named, fed⟩ := LabelsFeedBefore.through (nd := nd) into link
    obtain ⟨k, gap⟩ := le_dest (Nat.le_of_lt later)
    refine ⟨later, q x.2 f, fed, ?_⟩
    have chain := linked_member (P := fun _ f => f ∈ members) (q := q) x.2 k fun _ _ => member
    rw [← gap, named] at chain
    exact chain
  · intro ⟨later, _, fed, linked⟩
    exact LabelsFeedBefore.of_through (d := x.1) present requirers together later fed linked

end Through

/-! ## Witnesses on the steady pair -/

namespace Witness

/-- The two exchange labels across the first step. -/
def swapping : Nat → Bool → Bool
  | 0, f => f
  | _ + 1, f => !f

/-- Everyone in one whole, labelled by the step. -/
def stamped : Nat → Bool → Nat := fun t _ => t

/-- One whole at step 0, each formation its own whole from step 1 on. -/
def splitting : Nat → Bool → Bool
  | 0, _ => true
  | _ + 1, f => f

end Witness

open Overshoot (steadyFlow steadyWeb)

open ListTests (mem_bools)

/-- **In the steady pair a member feeds before only the other one.** -/
theorem steady_feeds_other {g f : Bool} {s t : Nat}
    (edge : FeedsBefore steadyFlow steadyWeb [true, false] (g, s) (f, t)) : g = !f :=
  match edge with
  | ⟨_, _, _, _, c, req, _, gives⟩ => match g, f, c, req, gives with
    | true, true, true, _, gives => absurd gives (Nat.lt_irrefl 0)
    | true, true, false, req, _ => False.elim req
    | true, false, true, _, _ => rfl
    | true, false, false, _, _ => rfl
    | false, true, true, _, _ => rfl
    | false, true, false, _, _ => rfl
    | false, false, true, req, _ => False.elim req
    | false, false, false, _, gives => absurd gives (Nat.lt_irrefl 0)

/-- **In the steady pair each member feeds the other before every later step.** -/
theorem steady_feeds {f : Bool} {s t : Nat} (before : s < t) :
    FeedsBefore steadyFlow steadyWeb [true, false] (!f, s) (f, t) :=
  match f with
  | true => ⟨mem_bools false, mem_bools true, before, rfl, true, trivial, mem_bools false, Nat.zero_lt_one⟩
  | false => ⟨mem_bools true, mem_bools false, before, rfl, false, trivial, mem_bools true, Nat.zero_lt_one⟩

/-- **Witness A: a loop of a label that no continuing whole is on.** On the steady pair with the
labels exchanged across the first step (`Witness.swapping`): every label is listed and inhabited at
every step; label `true` loops from step 0 to step 1; no loop along the continuation runs from step 0
to step 1, from any label to any label; and, under every reading of need, the moving wholes' own flow
has no loop of `true` from step 0 to step 1. -/
theorem label_loop_on_no_continuing_whole :
    (∀ t f, f ∈ [true, false] → Witness.swapping t f ∈ [true, false]) ∧
    (∀ t d, d ∈ [true, false] → ∃ f, f ∈ [true, false] ∧ Witness.swapping t f = d) ∧
    «及» (LabelsFeedBefore steadyFlow steadyWeb [true, false] Witness.swapping) (true, 0) (true, 1) ∧
    (∀ d e, ¬ LoopAlong steadyFlow steadyWeb [true, false] Witness.swapping d 0 e 1) ∧
    ∀ nd, ¬ LoopInTime (steadyFlow.movingWholes Witness.swapping (fun _ => [true, false]))
      (steadyWeb.movingWholesWith Witness.swapping nd) [true, false] true 0 1 :=
  ⟨fun _ f _ => mem_bools _,
   fun t d _ => match t, d with
    | 0, d => ⟨d, mem_bools d, rfl⟩
    | _ + 1, true => ⟨false, mem_bools false, rfl⟩
    | _ + 1, false => ⟨true, mem_bools true, rfl⟩,
   .one ⟨(true, 0), (false, 1), rfl, steady_feeds (f := false) Nat.zero_lt_one, rfl⟩,
   fun d e loop => by
    obtain ⟨reach, linked⟩ := loop
    obtain ⟨f, _, named, carried⟩ := Web.Linked.one_step linked rfl
    obtain ⟨⟨g, u⟩, ⟨h, v⟩, named', edge, ended'⟩ :=
      reach_one_step (fun _ _ r => LabelsFeedBefore.rises r) reach rfl
    have hu : u = 0 := congrArg Prod.snd named'
    have hv : v = 1 := congrArg Prod.snd ended'
    subst hu
    subst hv
    have gd : g = d := congrArg Prod.fst named'
    have he : (!h) = e := congrArg Prod.fst ended'
    have fd : f = d := named
    have fe : (!f) = e := carried
    exact ListTests.ne_not d ((gd.symm.trans ((steady_feeds_other edge).trans he)).trans
      (fe.symm.trans (congrArg (fun b => !b) fd))),
   fun nd loop =>
    match reach_one_step (fun _ _ r => r.2.2.1) loop rfl with
    | ⟨_, _, _, _, c, ⟨f, named, req⟩, _, gives⟩ => match f, c, named, req, gives with
      | true, true, _, _, gives => absurd gives (Nat.lt_irrefl 0)
      | true, false, _, req, _ => False.elim req
      | false, _, named, _, _ => Bool.noConfusion named⟩

/-- **A link of a step-stamped grouping goes from a label equal to its step to a label equal to its
step.** -/
theorem stamped_link {L : Flow F C} {W : Web F C} {members : List F} {x y : Nat × Nat}
    (link : LabelsFeedBefore L W members (fun t _ => t) x y) : x.1 = x.2 ∧ y.1 = y.2 := by
  obtain ⟨a, b, named, _, ended⟩ := link
  subst named
  subst ended
  exact ⟨rfl, rfl⟩

/-- **Witness B: a whole that keeps its members and has no label loop.** On the steady pair with both
in one whole, labelled by the step (`Witness.stamped`): the two share a whole at every step, no label
loops between any two steps, and at every step the whole loops along the continuation to the next. -/
theorem kept_whole_without_label_loop :
    (∀ t, Witness.stamped t true = Witness.stamped t false) ∧
    (∀ d s s', ¬ «及» (LabelsFeedBefore steadyFlow steadyWeb [true, false] Witness.stamped)
      (d, s) (d, s')) ∧
    ∀ s, LoopAlong steadyFlow steadyWeb [true, false] Witness.stamped s s (s + 1) (s + 1) :=
  ⟨fun _ => rfl, fun d s s' reach =>
    have later : s < s' := LabelsFeedBefore.later reach
    match «及之首步» reach with
    | ⟨_, first⟩ =>
      have start : d = s := (stamped_link first).1
      have finish : d = s' := match «及之末步» reach with
        | .inl last => (stamped_link last).2
        | .inr ⟨_, _, last⟩ => (stamped_link last).2
      Nat.lt_irrefl s (Eq.subst (motive := fun z => s < z) (finish.symm.trans start) later),
   fun s => ⟨.one ⟨(true, s), (false, s + 1), rfl, steady_feeds (f := false) (Nat.lt_succ_self s), rfl⟩,
     .next ⟨true, mem_bools true, rfl, rfl⟩ (.here _ _)⟩⟩

/-- **After the split no label loops across one step.** Under `Witness.splitting`, from step 1 on each
formation is its own whole, and no label reaches itself, as the whole of one formation, across one
step. -/
theorem split_no_step_loop (f : Bool) (s : Nat) :
    ¬ «及» (LabelsFeedBefore steadyFlow steadyWeb [true, false] Witness.splitting)
      (Witness.splitting (s + 1) f, s + 1) (Witness.splitting (s + 2) f, s + 2) := by
  intro reach
  obtain ⟨⟨g, u⟩, ⟨h, v⟩, named, edge, ended⟩ :=
    reach_one_step (fun _ _ r => LabelsFeedBefore.rises r) reach rfl
  have hu : u = s + 1 := congrArg Prod.snd named
  have hv : v = s + 2 := congrArg Prod.snd ended
  subst hu
  subst hv
  have gf : g = f := congrArg Prod.fst named
  have hf : h = f := congrArg Prod.fst ended
  exact ListTests.ne_not f (gf.symm.trans ((steady_feeds_other edge).trans (congrArg (fun b => !b) hf)))

/-- **Witness C: the premise `finer` of `loops_along_in_time` cannot be dropped.** On the steady pair
with one whole at step 0 split into the two formations from step 1 on (`Witness.splitting`): the
members are fed before within one step at every step of every stretch from 0; the one class of step 0
holds both; under the grouping of step 0 the one whole loops at every step; no label loops across
any one step from step 1 on; the conclusion of `loops_along_in_time` at that class, window one, step
2 fails (stated without its last conjunct, so the negation is the stronger); and the split label has
two continuations. -/
theorem split_loses_the_wholes_bound :
    (∀ N, PredecessorsWithin [true, false] (FeedsBefore steadyFlow steadyWeb [true, false]) 0 N 1) ∧
    (∀ f, f ∈ [true, false] → Witness.splitting 0 f ∈ [true]) ∧
    (∀ s, WholeLoopInTime steadyFlow steadyWeb [true, false] (Witness.splitting 0) true s (s + 1)) ∧
    (∀ f s, ¬ «及» (LabelsFeedBefore steadyFlow steadyWeb [true, false] Witness.splitting)
      (Witness.splitting (s + 1) f, s + 1) (Witness.splitting (s + 2) f, s + 2)) ∧
    (¬ ∃ f s s', f ∈ [true, false] ∧ 2 ≤ s + [true].length * 1 ∧ s < s' ∧ s' ≤ 2 ∧
      LoopAlong steadyFlow steadyWeb [true, false] Witness.splitting
        (Witness.splitting s f) s (Witness.splitting s' f) s') ∧
    Web.Linked (MemberCarried (fun _ f => f ∈ [true, false]) Witness.splitting) 0 true 1 true ∧
    Web.Linked (MemberCarried (fun _ f => f ∈ [true, false]) Witness.splitting) 0 true 1 false :=
  ⟨fun _ x _ t late _ => match t, late with
    | 0, late => absurd late (Nat.not_succ_le_zero 0)
    | k + 1, _ => ⟨!x, k, mem_bools _, Nat.lt_succ_self k, Nat.le_refl _,
        steady_feeds (f := x) (Nat.lt_succ_self k)⟩,
   fun _ _ => .head _,
   fun s => .one ⟨(true, s), (false, s + 1), rfl, steady_feeds (f := false) (Nat.lt_succ_self s), rfl⟩,
   split_no_step_loop,
   fun ⟨f, s, s', _, low, lt, high, loop⟩ => match s, s', low, lt, high, loop with
    | 0, _, low, _, _, _ => absurd low (Nat.not_succ_le_self 1)
    | 1, 0, _, lt, _, _ => absurd lt (Nat.not_succ_le_zero 1)
    | 1, 1, _, lt, _, _ => absurd lt (Nat.lt_irrefl 1)
    | 1, 2, _, _, _, loop => split_no_step_loop f 0 loop.1
    | 1, k + 3, _, _, high, _ => absurd high fun h =>
        Nat.not_succ_le_zero k (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h))
    | k + 2, _, _, lt, high, _ => absurd (Nat.le_trans lt high) fun h =>
        Nat.not_succ_le_zero k (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h)),
   .next ⟨true, mem_bools true, rfl, rfl⟩ (.here _ _),
   .next ⟨false, mem_bools false, rfl, rfl⟩ (.here _ _)⟩

/-! ## A changing partition of two feeding pairs -/

open WhatLasts.TwoPairs

/-- On the two feeding pairs the second coordinate is always visible. The two false-side members
share a whole except at step one, when every formation has its own whole. -/
def Witness.partThenRejoin (t : Nat) (f : Bool × Bool) : Bool × Bool :=
  (if f.2 || (t == 1) then f.1 else false, f.2)

/-- On every stretch the members have predecessors in other wholes at the giving step, even while
two members part at step one and rejoin at step two. Each gives only to its opposite-side partner. -/
theorem plural_through_split_merge :
    Witness.partThenRejoin 0 (true, false) = Witness.partThenRejoin 0 (false, false) ∧
    Witness.partThenRejoin 1 (true, false) ≠ Witness.partThenRejoin 1 (false, false) ∧
    Witness.partThenRejoin 2 (true, false) = Witness.partThenRejoin 2 (false, false) ∧
    ∀ T N, PredecessorsWithin all (fun a b =>
      Witness.partThenRejoin a.2 a.1 ≠ Witness.partThenRejoin a.2 b.1 ∧
      FeedsBefore flow web all a b) T N 1 := by
  obtain ⟨closed, balance, consume, _⟩ := WhatLasts.two_pairs_last_apart
  refine ⟨rfl, (fun same => Bool.noConfusion (congrArg Prod.fst same)), rfl, fun T N =>
    predecessorsWithin_between (fun f => f) closed (fun f _ k _ => balance (T + k) f)
      (fun f _ k _ => consume (T + k) f) (fun _ _ _ _ => Nat.lt_succ_self 1) ?_⟩
  intro f _ g _ k _ same
  have side := congrArg Prod.snd same
  change g.2 = f.2 at side
  exact if_neg fun (eq : f = partner g) => ListTests.ne_not g.2 (side.trans (congrArg Prod.snd eq))

/-- The converse flow bridge can fail at a split even with full listings. At step zero the
true-side giver of the first pair feeds the shared whole. A member of the second pair carries that
whole to its own at step one, but this giver did not feed that member. -/
theorem split_breaks_converse_bridge :
    let q := Witness.partThenRejoin
    let ws := fun _ : Nat => all
    let d := (true, true)
    let e := (false, false)
    (∀ f, f ∈ flow.present 0 → q 0 f ∈ ws 0) ∧
    (∀ f, f ∈ flow.present 0 → f ∈ all) ∧ (∀ f c, web.requires 0 f c → f ∈ all) ∧
    (flow.movingWholes q ws).FedBy (web.movingWholesWith q (fun _ _ _ => 1)) (e, 0) (d, 0) ∧
    Web.Linked (MemberCarried (fun _ f => f ∈ all) q) 0 e 1 e ∧
    ¬ LabelsFeedBefore flow web all q (d, 0) (e, 1) := by
  refine ⟨fun _ _ => listed _, fun f _ => listed f, fun f _ _ => listed f, ?_,
    .next ⟨(false, false), listed _, rfl, rfl⟩ (.here _ _), ?_⟩
  · apply (Flow.movingWholes_fedBy_iff (fun _ _ => listed _)).mpr
    exact ⟨(true, false), (true, true), rfl, rfl, rfl, (true, false), rfl, listed _, Nat.zero_lt_one⟩
  · intro ⟨⟨g, s⟩, ⟨f, u⟩, named, edge, ended⟩
    have start : s = 0 := congrArg Prod.snd named
    have finish : u = 1 := congrArg Prod.snd ended
    subst s
    subst u
    have side : g.2 = true := congrArg (fun z : (Bool × Bool) × Nat => z.1.2) named
    have pair : g.1 = true := by
      have h := congrArg (fun z : (Bool × Bool) × Nat => z.1.1) named
      change (if g.2 || (0 == 1) then g.1 else false) = true at h
      rw [side] at h
      exact h
    have other : f.1 = false := by
      have h := congrArg (fun z : (Bool × Bool) × Nat => z.1.1) ended
      cases f with
      | mk p m => cases m <;> exact h
    obtain ⟨_, _, _, _, c, req, _, gives⟩ := edge
    have different : c ≠ partner g := fun eq =>
      Bool.noConfusion (other.symm.trans (((congrArg Prod.fst req).symm.trans (congrArg Prod.fst eq)).trans pair))
    change 0 < (if c = partner g then 1 else 0) at gives
    rw [if_neg different] at gives
    exact Nat.lt_irrefl 0 gives

end MovingWholes

end Becoming
