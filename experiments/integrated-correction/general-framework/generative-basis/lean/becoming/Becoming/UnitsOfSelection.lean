import Becoming.GroupEnding
import Becoming.WholeFlows

/-!
# Units of selection: wholes that have offspring wholes

Two listings of the same descent give opposite signs for the whole selection term. The member
mean rises under both listings (`TwoListings.either`). Suppose each brood relists its
parent's member offspring. If d times its total member count equals n times its number of
offspring wholes for each brood, d times each among-whole pair sum equals n times the
corresponding pair sum weighted by offspring wholes (`among_own_ratio`). The integer brood
mean uses d = 1 (`among_own`).

* **Which wholes reproduce?** A grouping with decidable equality supplies each parent whole with
  the distinct wholes of its members' offspring. With a distinct founding list covering every
  first member's whole, this descent composes the generations exactly when two offspring in one
  whole have parents in one whole (`composes_iff_respects`). If instead a parent label fixes its
  offspring label, each derived brood has at most one whole (`wholesOf_kids_le_one`). For a descent supplied separately,
  `composes_of_grouping` assumes distinct founding wholes covering the initial members, that
  member descent follows whole descent, distinct successors of each parent, at most one listed
  parent for each successor, and whole amounts equal to the listed members' totals.
* **When do the wholes carry the verdict?** In a composition with equal-sized parent wholes,
  suppose member transmission gains equal losses and within-whole concordance and discordance
  sum to the same number over the parents. For a common brood ratio n/d with d,n positive,
  count one per listed offspring-whole occurrence. The members' mean rises exactly when concordance of these counts with parent
  totals exceeds discordance. It balances exactly when those pair sums are equal
  (`Composes.verdict_of_ratio`). Mean comparisons use cross-products, including empty
  generations. The parent size may differ from the brood mean. At zero brood mean even this
  sign test can fail (`EmptySuccessor.zero_size`).
* **What do offspring wholes inherit?** For each parent, at arbitrary sizes, a balance equates
  its size-weighted changes in offspring-whole means with member transmission and selection
  within it (`whole_transmission`, from `SelectionTerm.offspring_covariation`). For a composed step (`Step`) with exact
  member transmission and a common size on each side, whole transmission of
  cross-multiplied totals has the sign of selection within, summed over the wholes
  (`wholes_transmit_iff`). At one size across the step the same result holds for the wholes'
  own totals (`Composes.transmits_iff`). In a composition with exact member transmission, a
  uniform parent passes its per-member value to each successor at any sizes, in cross-products (`Composes.wholes_cross_of_uniform`).
* **When do wholes end?** In a composition by grouping, under acting flow descent and with
  inhabited successors, inactivity in `Web.wholesWith` gives zero offspring wholes
  (`Flow.inactive_whole_childless`). With the derived descent every successor is inhabited.
  Under acting flow descent, if every listed whole carrying less than another listed whole is
  inactive, derived discordance vanishes for any founder list (`Flow.derived_none_against`). Separately, under balance, acting, dependence, flow descent
  and composition, take a family whose renewal is gated at need at least `m`. If uptake exceeds
  renewal for `n` steps starting at `T` from stock below `n + m`, a whole listed at
  `T + n + k` whose members then require family conditions at need at least `m` has zero
  offspring wholes if every whole listed in the next generation has a member (`Flow.confined_whole_childless`). The membership sums in `Flow.wholesAlong`
  are identified by `wholesAlong_members` on the flow's own list of present formations.
* **How are lineages counted at extinction?** Keeping one successor list, even an empty one,
  gives constant weight one by definition (`lineageWholes_own_none`). Counting only nonempty
  successors preserves composition when the founding groups concatenate to the initial family.
  The weight is then the survival indicator and own discordance vanishes when every lineage
  with less than another ends (`livingLineages_composes`, `livingLineages_weight`,
  `livingLineages_none_against`).
* **Witnesses.** The second listing reverses the whole term while the member mean still rises. Its broods have mean sizes four and one (`TwoListings.either`, `TwoListings.no_size`).
  Selection within a differentiated, more prolific whole can erase its amount even with
  exact member transmission and equal sizes (`Transported.no_unit`). A growing whole can
  raise its total while its members' mean stays fixed (`Growing.size_needed`). A merged
  offspring whole violates the criterion for derived descent (`Merging.not_composed`).

Reading: a grouping can transport its members together while the wholes fail to transmit their
amount. The proved conditions distinguish these cases in the listed descent. Argued: recognizing the
grouping, offspring and amount of an actual population is an empirical step.

Untouched: founding, mechanisms that remove within-whole variation, reproducing wholes over
several member generations, and flow conditions sufficient for descent to respect a grouping,
equal brood means, net within balance, or a relation between feeding loops and reproduction.
The per-parent identity admits arbitrary sizes. A general generation-level change-of-unit
verdict for parents of different sizes is open.
-/

namespace Becoming

namespace UnitsOfSelection

open SelectionTerm SelectionLevels

variable {α ι D : Type}

/-! ## Wholes with offspring wholes -/

/-- Two lists are relisted where every reading totals alike over both (classical reading: they hold
the same members as often). Equal lists are relisted (`Relisted.of_eq`); that a permutation is
follows from `CountedCodes.total_perm` and is not stated here. -/
def Relisted (xs ys : List α) : Prop := ∀ F : α → Nat, total xs F = total ys F

/-- **One step of wholes that have offspring wholes.** `ws` lists the wholes, `mem i` the members
of whole `i`, `brood i` its offspring wholes and `mem' j` the members of an offspring whole. The
wholes' members relist the parents, and each whole's offspring wholes relist the offspring of its
members. -/
structure Step (ps : List α) (kids : α → List α) (ws : List ι) (mem : ι → List α)
    (brood : ι → List ι) (mem' : ι → List α) : Prop where
  parents : Relisted (whole (ws.map mem)) ps
  offspring : ∀ i, i ∈ ws → Relisted (whole ((brood i).map mem')) ((mem i).flatMap kids)

/-- **Generations composed of wholes with a descent of their own.** `G` is the members' descent,
`H` the wholes' (a whole's `kids` are its offspring wholes), `mem t i` lists the members of whole
`i` at step `t`. The first wholes relist the first members; each whole's offspring wholes relist
its members' offspring; a whole's members belong to their generation; and a whole of a generation
is read by its members' total of the amount. -/
structure Composes (G : Generations α) (H : Generations ι)
    (mem : Nat → ι → List α) : Prop where
  first : Relisted (whole (H.first.map (mem 0))) G.first
  offspring : ∀ t i, i ∈ H.family t →
    Relisted (whole ((H.kids t i).map (mem (t + 1)))) ((mem t i).flatMap (G.kids t))
  within : ∀ t i, i ∈ H.family t → ∀ p, p ∈ mem t i → p ∈ G.family t
  amount : ∀ t i, i ∈ H.family t → H.amount t i = total (mem t i) (G.amount t)

/-- The members of a whole under a grouping: the listed formations the grouping puts in it, kept
by `GrammarLaws.keep`. -/
def membersOf [DecidableEq D] (q : α → D) (d : D) (xs : List α) : List α :=
  GrammarLaws.keep (fun x => decide (q x = d)) xs

/-- Groups formed by descent (`SelectionLevels.lineages`), read as wholes each with one offspring
whole: a group's one offspring whole is its members' offspring, the empty list where they leave
none. -/
def lineageWholes (G : Generations α) (gs : List (List α)) : Generations (List α) :=
  ⟨gs, fun t g => [g.flatMap (G.kids t)], fun t g => total g (G.amount t)⟩

/-! ## Helpers: relisting, scaling, maps and balances -/

/-- Equal lists are relisted. -/
theorem Relisted.of_eq {xs ys : List α} (same : xs = ys) : Relisted xs ys :=
  fun F => congrArg (total · F) same

/-- Relisted lists have the same length. -/
theorem Relisted.length {xs ys : List α} (same : Relisted xs ys) : xs.length = ys.length :=
  (total_ones xs).symm.trans ((same fun _ => 1).trans (total_ones ys))

/-- Relisted lists have the same concordance, under any weight and amount. -/
theorem Relisted.concord_eq {xs ys : List α} (same : Relisted xs ys) (w a : α → Nat) :
    concord xs w a = concord ys w a :=
  (same fun p => total xs fun q => excess (w p) (w q) * excess (a p) (a q)).trans
    (total_congr (fun p => same fun q => excess (w p) (w q) * excess (a p) (a q)) ys)

/-- And the same discordance. -/
theorem Relisted.discord_eq {xs ys : List α} (same : Relisted xs ys) (w a : α → Nat) :
    discord xs w a = discord ys w a :=
  (same fun p => total xs fun q => excess (w p) (w q) * excess (a q) (a p)).trans
    (total_congr (fun p => same fun q => excess (w p) (w q) * excess (a q) (a p)) ys)

/-- A total over wholes listed by a map is the total of the wholes' totals. -/
theorem whole_map_total (mem : ι → List α) (ws : List ι) (F : α → Nat) :
    total (whole (ws.map mem)) F = total ws fun i => total (mem i) F :=
  (whole_total (ws.map mem) F).trans (total_map mem (fun g => total g F) ws)

/-- Where wholes relist a family, the wholes' totals of a reading sum to the family's. -/
theorem Relisted.by_wholes {ws : List ι} {mem : ι → List α} {ps : List α}
    (lists : Relisted (whole (ws.map mem)) ps) (F : α → Nat) :
    (total ws fun i => total (mem i) F) = total ps F :=
  (whole_map_total mem ws F).symm.trans (lists F)

/-- Interchanging the two readings preserves concordance. -/
theorem concord_comm (ps : List ι) (w a : ι → Nat) : concord ps w a = concord ps a w :=
  total_congr_on fun _ _ => total_congr_on fun _ _ => Nat.mul_comm _ _

/-- Interchanging the readings preserves discordance by exchanging the ordered pair. -/
theorem discord_comm (ps : List ι) (w a : ι → Nat) : discord ps w a = discord ps a w :=
  (total_swap (fun p q => excess (w p) (w q) * excess (a q) (a p)) ps ps).trans
    (total_congr_on fun _ _ => total_congr_on fun _ _ => Nat.mul_comm _ _)

/-- Recounting both amounts from the same origin multiplies their excess by the unit. -/
theorem excess_moved (k c x y : Nat) : excess (k * x + c) (k * y + c) = k * excess x y :=
  (excess_add_right _ _ c).trans (Reproduction.Breeding.excess_mul k x y)

/-- A common factor in every entry can be taken outside both totals. -/
theorem nested_total_scale {ps : List ι} (rows : ι → List α) {f g : ι → α → Nat} {k : Nat}
    (each : ∀ p, p ∈ ps → ∀ q, q ∈ rows p → f p q = k * g p q) :
    (total ps fun p => total (rows p) (f p)) = k * total ps fun p => total (rows p) (g p) :=
  (total_congr_on (fun p mp => (total_congr_on (each p mp)).trans (total_mul k (g p) (rows p)))).trans
    (total_mul k _ ps)

/-- Independent affine recountings on the listed members multiply both covariation terms
by the product of their units. Either unit can be zero. -/
theorem covPair_affine {ps : List ι} {w w' a a' : ι → Nat} {e d M M' : Nat}
    (weights : ∀ p, p ∈ ps → w' p = e * w p + M')
    (amounts : ∀ p, p ∈ ps → a' p = d * a p + M) :
    Reproduction.Breeding.covPair ps w' a' =
      Reproduction.Breeding.scale (e * d) (Reproduction.Breeding.covPair ps w a) := by
  have entry := fun p (mp : p ∈ ps) q (mq : q ∈ ps) x (mx : x ∈ ps) y (my : y ∈ ps) =>
    show excess (w' p) (w' q) * excess (a' x) (a' y) =
        e * d * (excess (w p) (w q) * excess (a x) (a y)) by
      rw [weights p mp, weights q mq, amounts x mx, amounts y my, excess_moved, excess_moved]
      exact Naturals.mul_mul_mul_comm _ _ _ _
  exact Prod.ext (nested_total_scale (fun _ => ps) fun p mp q mq => entry p mp q mq p mp q mq)
    (nested_total_scale (fun _ => ps) fun p mp q mq => entry p mp q mq q mq p mp)

/-- A weight recounted from a common origin scales both terms by the same factor. -/
theorem covPair_weight_affine (ps : List ι) (w a : ι → Nat) (k c : Nat) :
    Reproduction.Breeding.covPair ps (fun p => k * w p + c) a =
      Reproduction.Breeding.scale k (Reproduction.Breeding.covPair ps w a) := by
  have pair := covPair_affine (ps := ps) (w := w) (a := a)
    (w' := fun p => k * w p + c) (a' := a) (e := k) (d := 1) (M := 0) (M' := c)
    (fun _ _ => rfl) (fun p _ => (Nat.one_mul (a p)).symm)
  rw [Nat.mul_one] at pair
  exact pair

/-- A multiple of the weight multiplies the concordance. -/
theorem concord_scale (ps : List ι) (w a : ι → Nat) (k : Nat) :
    concord ps (fun p => k * w p) a = k * concord ps w a :=
  congrArg Prod.fst (covPair_weight_affine ps w a k 0)

/-- A multiple of the weight multiplies the discordance. -/
theorem discord_scale (ps : List ι) (w a : ι → Nat) (k : Nat) :
    discord ps (fun p => k * w p) a = k * discord ps w a :=
  congrArg Prod.snd (covPair_weight_affine ps w a k 0)

/-- Concordance over a mapped list is concordance of the composed weight and amount. -/
theorem concord_map (f : ι → α) (ps : List ι) (w a : α → Nat) :
    concord (ps.map f) w a = concord ps (fun i => w (f i)) (fun i => a (f i)) :=
  (total_map f (fun p => total (ps.map f) fun q => excess (w p) (w q) * excess (a p) (a q))
      ps).trans
    (total_congr (fun i => total_map f
      (fun q => excess (w (f i)) (w q) * excess (a (f i)) (a q)) ps) ps)

/-- And discordance. -/
theorem discord_map (f : ι → α) (ps : List ι) (w a : α → Nat) :
    discord (ps.map f) w a = discord ps (fun i => w (f i)) (fun i => a (f i)) :=
  (total_map f (fun p => total (ps.map f) fun q => excess (w p) (w q) * excess (a q) (a p))
      ps).trans
    (total_congr (fun i => total_map f
      (fun q => excess (w (f i)) (w q) * excess (a q) (a (f i))) ps) ps)

/-- Weights and amounts that agree on the members of a list have the same concordance over it. -/
theorem concord_congr_on {ps : List ι} {w w' a a' : ι → Nat}
    (sw : ∀ p, p ∈ ps → w p = w' p) (sa : ∀ p, p ∈ ps → a p = a' p) :
    concord ps w a = concord ps w' a' :=
  total_congr_on fun p mp => total_congr_on fun q mq =>
    show excess (w p) (w q) * excess (a p) (a q) = excess (w' p) (w' q) * excess (a' p) (a' q) by
      rw [sw p mp, sw q mq, sa p mp, sa q mq]

/-- And the same discordance. -/
theorem discord_congr_on {ps : List ι} {w w' a a' : ι → Nat}
    (sw : ∀ p, p ∈ ps → w p = w' p) (sa : ∀ p, p ∈ ps → a p = a' p) :
    discord ps w a = discord ps w' a' :=
  total_congr_on fun p mp => total_congr_on fun q mq =>
    show excess (w p) (w q) * excess (a q) (a p) = excess (w' p) (w' q) * excess (a' q) (a' p) by
      rw [sw p mp, sw q mq, sa p mp, sa q mq]

/-- Balances at each member of a list total to a balance. -/
theorem total_balance {xs : List ι} {x p y q : ι → Nat}
    (each : ∀ i, i ∈ xs → x i + p i = y i + q i) :
    total xs x + total xs p = total xs y + total xs q :=
  (total_add x p xs).symm.trans ((total_congr_on each).trans (total_add y q xs))

/-- Recount the amount on parents and children in the same unit and from the same origin.
Both transmission terms scale by the unit. -/
theorem transmission_affine (ps : List ι) (kids : ι → List ι) (a b : ι → Nat) (k c : Nat) :
    raised ps kids (fun p => k * a p + c) (fun j => k * b j + c) = k * raised ps kids a b ∧
    lowered ps kids (fun p => k * a p + c) (fun j => k * b j + c) = k * lowered ps kids a b :=
  ⟨nested_total_scale kids fun p _ j _ => excess_moved k c (b j) (a p),
   nested_total_scale kids fun p _ j _ => excess_moved k c (a p) (b j)⟩

/-- What transmission raised scales with the amounts. -/
theorem raised_scale (ps : List ι) (kids : ι → List ι) (a b : ι → Nat) (k : Nat) :
    raised ps kids (fun p => k * a p) (fun j => k * b j) = k * raised ps kids a b :=
  (transmission_affine ps kids a b k 0).1

/-- And what it lowered. -/
theorem lowered_scale (ps : List ι) (kids : ι → List ι) (a b : ι → Nat) (k : Nat) :
    lowered ps kids (fun p => k * a p) (fun j => k * b j) = k * lowered ps kids a b :=
  (transmission_affine ps kids a b k 0).2

/-! ## One whole and its offspring wholes -/

/-- **A whole's member offspring are its offspring wholes' sizes, summed.** Where the offspring
wholes `js` of a whole `g` relist the offspring of its members, the number of those offspring is
the total of the offspring wholes' numbers of members. No premise on sizes; near-definitional once
`Relisted` is in hand (`Relisted.length`, `Reproduction.born_flatMap`, `whole_length`). -/
theorem brood_count {kids : α → List α} {mem' : ι → List α} {g : List α} {js : List ι}
    (lists : Relisted (whole (js.map mem')) (g.flatMap kids)) :
    born g kids = total js fun j => (mem' j).length :=
  (Reproduction.born_flatMap g kids).trans (lists.length.symm.trans
    ((whole_length (js.map mem')).trans (total_map mem' (fun e => e.length) js)))

/-- **A whole that leaves no member leaves no whole.** Where the offspring wholes of `g` relist
its members' offspring and each offspring whole has a member, a whole whose members leave no
offspring has no offspring whole. -/
theorem childless_whole {kids : α → List α} {mem' : ι → List α} {g : List α} {js : List ι}
    (lists : Relisted (whole (js.map mem')) (g.flatMap kids))
    (peopled : ∀ j, j ∈ js → 0 < (mem' j).length) (childless : born g kids = 0) :
    js.length = 0 :=
  match Nat.eq_zero_or_pos js.length with
  | .inl zero => zero
  | .inr pos => match Reproduction.exists_mem_of_length_pos pos with
    | ⟨j, mj⟩ => absurd (Nat.lt_of_lt_of_le (peopled j mj)
        (Nat.le_trans (le_total_of_mem (q := fun j => (mem' j).length) mj)
          (Nat.le_of_eq ((brood_count lists).symm.trans childless)))) (Nat.lt_irrefl 0)

/-- **A whole's transmission to its offspring wholes is the selection within it, with its
members' transmission.** For any whole `g` and any listing `es` of its members' offspring into
offspring wholes (`lists`; the offspring wholes of any sizes, alike or not), read with an amount
`a` on the members and `b` on their offspring: by how much the offspring wholes' means fall below
the whole's mean (each offspring whole `e` cross-multiplied against `g` as
`excess (e.length * total g a) (g.length * total e b)`, so weighted by its size), with
`g.length` times what the members' transmission raised and the concordance within `g` of
offspring number and amount, is by how much the offspring wholes' means exceed the whole's, with
`g.length` times what the members' transmission lowered and the discordance within `g`. No
premise beyond the relisting. The arithmetic is `SelectionTerm.offspring_covariation` within the
whole, with the offspring's total split along the listing by one `excess_balance` for each
offspring whole; what is new is the reading at a whole against its offspring wholes. -/
theorem whole_transmission {kids : α → List α} {g : List α} {es : List (List α)}
    (lists : Relisted (whole es) (g.flatMap kids)) (a b : α → Nat) :
    (total es fun e => excess (e.length * total g a) (g.length * total e b)) +
        (g.length * raised g kids a b + concord g (fun p => (kids p).length) a) =
      (total es fun e => excess (g.length * total e b) (e.length * total g a)) +
        (g.length * lowered g kids a b + discord g (fun p => (kids p).length) a) :=
  have first : (total es fun e => g.length * total e b) = g.length * offspring g kids b :=
    (total_mul g.length (fun e => total e b) es).trans (congrArg (g.length * ·)
      ((whole_total es b).symm.trans ((lists b).trans (Reproduction.total_bind kids b g))))
  have third : (total es fun e => e.length * total g a) = born g kids * total g a :=
    (total_congr (fun e => Nat.mul_comm e.length (total g a)) es).trans
      ((total_mul (total g a) (fun e => e.length) es).trans
        ((congrArg (total g a * ·) ((whole_length es).symm.trans
          (lists.length.trans (Reproduction.born_flatMap g kids).symm))).trans
            (Nat.mul_comm _ _)))
  have split : (total es fun e => g.length * total e b) +
        (total es fun e => excess (e.length * total g a) (g.length * total e b)) =
      (total es fun e => e.length * total g a) +
        (total es fun e => excess (g.length * total e b) (e.length * total g a)) :=
    total_balance fun e _ => excess_balance (g.length * total e b) (e.length * total g a)
  have one : g.length * offspring g kids b +
        (total es fun e => excess (e.length * total g a) (g.length * total e b)) =
      born g kids * total g a +
        (total es fun e => excess (g.length * total e b) (e.length * total g a)) := by
    rw [← first, ← third]; exact split
  (congrArg ((total es fun e => excess (e.length * total g a) (g.length * total e b)) + ·)
      (Nat.add_comm (g.length * raised g kids a b)
        (concord g (fun p => (kids p).length) a))).trans
    (cancel_two one (offspring_covariation g kids a b))

/-! ## One step of wholes -/

/-- Each brood's offspring wholes have `m` members on the mean, where each has `m`. -/
theorem sized_of_equal {ws : List ι} {brood : ι → List ι} {mem' : ι → List α} {m : Nat}
    (equal' : ∀ i, i ∈ ws → ∀ j, j ∈ brood i → (mem' j).length = m) :
    ∀ i, i ∈ ws → (total (brood i) fun j => (mem' j).length) = m * (brood i).length :=
  fun i mi => (total_congr_on (equal' i mi)).trans
    ((total_const m (brood i)).trans (Nat.mul_comm _ _))

/-- A common ratio of member births to offspring wholes scales both among-whole pair sums.
The count identities allow zero factors and empty broods. -/
theorem among_own_ratio {kids : α → List α} {ws : List ι} {mem : ι → List α}
    {brood : ι → List ι} {mem' : ι → List α} {d n : Nat}
    (lists : ∀ i, i ∈ ws → Relisted (whole ((brood i).map mem')) ((mem i).flatMap kids))
    (ratio : ∀ i, i ∈ ws →
      d * (total (brood i) fun j => (mem' j).length) = n * (brood i).length)
    (a : α → Nat) :
    d * concordAmong (ws.map mem) (fun p => (kids p).length) a =
        n * concord ws (fun i => (brood i).length) (fun i => total (mem i) a) ∧
      d * discordAmong (ws.map mem) (fun p => (kids p).length) a =
        n * discord ws (fun i => (brood i).length) (fun i => total (mem i) a) := by
  let births := fun g : List α => total g fun p => (kids p).length
  let amount := fun g : List α => total g a
  have weight : ∀ i, i ∈ ws → d * births (mem i) = n * (brood i).length :=
    fun i mi => (congrArg (d * ·) (brood_count (lists i mi))).trans (ratio i mi)
  change d * concord (ws.map mem) births amount = _ ∧ d * discord (ws.map mem) births amount = _
  rw [concord_map, discord_map, ← concord_scale, ← discord_scale,
    ← concord_scale ws _ _ n, ← discord_scale ws _ _ n]
  exact ⟨concord_congr_on weight fun _ _ => rfl, discord_congr_on weight fun _ _ => rfl⟩

/-- At a common integer brood mean, each among term is that multiple of the own term. -/
theorem among_own {kids : α → List α} {ws : List ι}
    {mem : ι → List α} {brood : ι → List ι}
    {mem' : ι → List α}
    (lists : ∀ i, i ∈ ws → Relisted (whole ((brood i).map mem')) ((mem i).flatMap kids))
    {m : Nat}
    (sized : ∀ i, i ∈ ws → (total (brood i) fun j => (mem' j).length) = m * (brood i).length)
    (a : α → Nat) :
    concordAmong (ws.map mem) (fun p => (kids p).length) a =
        m * concord ws (fun i => (brood i).length) (fun i => total (mem i) a) ∧
      discordAmong (ws.map mem) (fun p => (kids p).length) a =
        m * discord ws (fun i => (brood i).length) (fun i => total (mem i) a) :=
  have scaled := among_own_ratio (d := 1) lists
    (fun i mi => (Nat.one_mul _).trans (sized i mi)) a
  ⟨(Nat.one_mul _).symm.trans scaled.1, (Nat.one_mul _).symm.trans scaled.2⟩

/-- The levels balance at a common ratio. Multiply the member and within terms by the
denominator and the own terms by the numerator. -/
theorem levels_own_ratio {ps : List α} {kids : α → List α} {ws : List ι} {mem : ι → List α}
    {brood : ι → List ι} {mem' : ι → List α} (step : Step ps kids ws mem brood mem')
    {m d n : Nat}
    (equal : ∀ i, i ∈ ws → (mem i).length = m)
    (ratio : ∀ i, i ∈ ws → d * (total (brood i) fun j => (mem' j).length) = n * (brood i).length)
    (a : α → Nat) :
    d * concord ps (fun p => (kids p).length) a +
        (d * (ws.length * discordWithin (ws.map mem) (fun p => (kids p).length) a) +
          n * discord ws (fun i => (brood i).length) (fun i => total (mem i) a)) =
      d * discord ps (fun p => (kids p).length) a +
        (d * (ws.length * concordWithin (ws.map mem) (fun p => (kids p).length) a) +
          n * concord ws (fun i => (brood i).length) (fun i => total (mem i) a)) := by
  have base := levels (ws.map mem) (fun p => (kids p).length) a (m := m)
    (fun g mg => match preimage_of_mem_map mg with
      | ⟨i, mi, same⟩ => (congrArg List.length same).symm.trans (equal i mi))
  rw [step.parents.concord_eq, step.parents.discord_eq, length_map] at base
  have among := among_own_ratio step.offspring ratio a
  rw [← among.1, ← among.2, ← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add]
  exact congrArg (d * ·) base

/-- The levels balance for a common integer brood mean. -/
theorem levels_own {ps : List α} {kids : α → List α} {ws : List ι} {mem : ι → List α}
    {brood : ι → List ι} {mem' : ι → List α} (step : Step ps kids ws mem brood mem')
    {m m' : Nat}
    (equal : ∀ i, i ∈ ws → (mem i).length = m)
    (sized : ∀ i, i ∈ ws → (total (brood i) fun j => (mem' j).length) = m' * (brood i).length)
    (a : α → Nat) :
    concord ps (fun p => (kids p).length) a +
        (ws.length * discordWithin (ws.map mem) (fun p => (kids p).length) a +
          m' * discord ws (fun i => (brood i).length) (fun i => total (mem i) a)) =
      discord ps (fun p => (kids p).length) a +
        (ws.length * concordWithin (ws.map mem) (fun p => (kids p).length) a +
          m' * concord ws (fun i => (brood i).length) (fun i => total (mem i) a)) := by
  have base := levels_own_ratio (d := 1) step equal
    (fun i mi => (Nat.one_mul _).trans (sized i mi)) a
  repeat rw [Nat.one_mul] at base
  exact base

/-- **The wholes' transmission is the selection within them, summed over a step.** For one step
of wholes of one size `m` whose offspring wholes all have `m'` members (`m` and `m'` may differ),
each whole read by `m'` times its members' total of `a` and each offspring whole by `m` times its
members' total of `b` (means cross-multiplied): what the wholes' own descent lowered, with `m`
times what the members' transmission raised and the concordance within the wholes, is what the
wholes' own descent raised, with `m` times what the members' transmission lowered and the
discordance within the wholes. `whole_transmission` totalled over the wholes. -/
theorem transmission_within {ps : List α} {kids : α → List α} {ws : List ι}
    {mem : ι → List α}
    {brood : ι → List ι} {mem' : ι → List α} (step : Step ps kids ws mem brood mem')
    {m m' : Nat}
    (equal : ∀ i, i ∈ ws → (mem i).length = m)
    (equal' : ∀ i, i ∈ ws → ∀ j, j ∈ brood i → (mem' j).length = m')
    (a b : α → Nat) :
    lowered ws brood (fun i => m' * total (mem i) a) (fun j => m * total (mem' j) b) +
        (m * raised ps kids a b + concordWithin (ws.map mem) (fun p => (kids p).length) a) =
      raised ws brood (fun i => m' * total (mem i) a) (fun j => m * total (mem' j) b) +
        (m * lowered ps kids a b + discordWithin (ws.map mem) (fun p => (kids p).length) a) :=
  have each : ∀ i, i ∈ ws →
      (total (brood i) fun j => excess (m' * total (mem i) a) (m * total (mem' j) b)) +
          (m * raised (mem i) kids a b + concord (mem i) (fun p => (kids p).length) a) =
        (total (brood i) fun j => excess (m * total (mem' j) b) (m' * total (mem i) a)) +
          (m * lowered (mem i) kids a b + discord (mem i) (fun p => (kids p).length) a) :=
    fun i mi => by
      have low : (total ((brood i).map mem') fun e =>
            excess (e.length * total (mem i) a) ((mem i).length * total e b)) =
          total (brood i) fun j => excess (m' * total (mem i) a) (m * total (mem' j) b) :=
        (total_map mem' (fun e => excess (e.length * total (mem i) a)
            ((mem i).length * total e b)) (brood i)).trans
          (total_congr_on fun j mj =>
            show excess ((mem' j).length * total (mem i) a)
                ((mem i).length * total (mem' j) b) =
              excess (m' * total (mem i) a) (m * total (mem' j) b) by
            rw [equal' i mi j mj, equal i mi])
      have high : (total ((brood i).map mem') fun e =>
            excess ((mem i).length * total e b) (e.length * total (mem i) a)) =
          total (brood i) fun j => excess (m * total (mem' j) b) (m' * total (mem i) a) :=
        (total_map mem' (fun e => excess ((mem i).length * total e b)
            (e.length * total (mem i) a)) (brood i)).trans
          (total_congr_on fun j mj =>
            show excess ((mem i).length * total (mem' j) b)
                ((mem' j).length * total (mem i) a) =
              excess (m * total (mem' j) b) (m' * total (mem i) a) by
            rw [equal' i mi j mj, equal i mi])
      have one := whole_transmission (step.offspring i mi) a b
      rw [low, high, equal i mi] at one
      exact one
  have member : ∀ R C : ι → Nat,
      (total ws fun i => m * R i + C i) = m * total ws R + total ws C := fun R C =>
    (total_add (fun i => m * R i) C ws).trans (congrArg (· + total ws C) (total_mul m R ws))
  have up : (total ws fun i =>
        m * raised (mem i) kids a b + concord (mem i) (fun p => (kids p).length) a) =
      m * raised ps kids a b + concordWithin (ws.map mem) (fun p => (kids p).length) a :=
    (member (fun i => raised (mem i) kids a b)
        (fun i => concord (mem i) (fun p => (kids p).length) a)).trans
      (Naturals.add_congr
        (congrArg (m * ·)
          (step.parents.by_wholes fun p => total (kids p) fun k => excess (b k) (a p)))
        (total_map mem (fun g => concord g (fun p => (kids p).length) a) ws).symm)
  have down : (total ws fun i =>
        m * lowered (mem i) kids a b + discord (mem i) (fun p => (kids p).length) a) =
      m * lowered ps kids a b + discordWithin (ws.map mem) (fun p => (kids p).length) a :=
    (member (fun i => lowered (mem i) kids a b)
        (fun i => discord (mem i) (fun p => (kids p).length) a)).trans
      (Naturals.add_congr
        (congrArg (m * ·)
          (step.parents.by_wholes fun p => total (kids p) fun k => excess (a p) (b k)))
        (total_map mem (fun g => discord g (fun p => (kids p).length) a) ws).symm)
  (congrArg (lowered ws brood (fun i => m' * total (mem i) a)
      (fun j => m * total (mem' j) b) + ·) up.symm).trans
    ((total_balance each).trans
      (congrArg (raised ws brood (fun i => m' * total (mem i) a)
        (fun j => m * total (mem' j) b) + ·) down))

/-- **The wholes transmit in balance exactly where selection within them comes to nothing, net.**
For one step of wholes of one size `m` whose offspring wholes all have `m'` members (`m` and `m'`
may differ, either may be nothing), with exact transmission among the members, each whole read by
`m'` times its members' total and each offspring whole by `m` times its members' total (means
cross-multiplied): net, over the wholes of the step, the wholes' own descent raises more than it
lowers exactly where concordance within the wholes exceeds discordance within them; and it raises
as much as it lowers exactly where the two are equal. A balance of sums over the wholes of the
step, not exact transmission by each whole (for that see `Composes.wholes_exact_of_uniform`);
wholes that grow across the step and wholes that divide are both covered. -/
theorem wholes_transmit_iff {ps : List α} {kids : α → List α} {ws : List ι}
    {mem : ι → List α}
    {brood : ι → List ι} {mem' : ι → List α} (step : Step ps kids ws mem brood mem')
    {m m' : Nat}
    (equal : ∀ i, i ∈ ws → (mem i).length = m)
    (equal' : ∀ i, i ∈ ws → ∀ j, j ∈ brood i → (mem' j).length = m') {a b : α → Nat}
    (exact : Exact ps kids a b) :
    (lowered ws brood (fun i => m' * total (mem i) a) (fun j => m * total (mem' j) b) <
          raised ws brood (fun i => m' * total (mem i) a) (fun j => m * total (mem' j) b) ↔
        discordWithin (ws.map mem) (fun p => (kids p).length) a <
          concordWithin (ws.map mem) (fun p => (kids p).length) a) ∧
      (raised ws brood (fun i => m' * total (mem i) a) (fun j => m * total (mem' j) b) =
          lowered ws brood (fun i => m' * total (mem i) a) (fun j => m * total (mem' j) b) ↔
        concordWithin (ws.map mem) (fun p => (kids p).length) a =
          discordWithin (ws.map mem) (fun p => (kids p).length) a) := by
  have balance := transmission_within step equal equal' a b
  rw [raised_exact exact, lowered_exact exact, Nat.mul_zero, Nat.zero_add, Nat.zero_add]
    at balance
  exact ⟨lt_iff_of_balance balance.symm, eq_iff_of_balance balance⟩

/-! ## Generations of wholes -/

/-- **The wholes list every generation.** Where generations are composed of wholes with a descent
of their own, the wholes of each generation relist the members of that generation. -/
theorem Composes.listed {G : Generations α} {H : Generations ι} {mem : Nat → ι → List α}
    (composes : Composes G H mem) :
    ∀ t, Relisted (whole ((H.family t).map (mem t))) (G.family t)
  | 0 => composes.first
  | t + 1 => fun F =>
    (whole_map_total (mem (t + 1)) (H.family (t + 1)) F).trans
      ((Reproduction.total_bind (H.kids t) (fun j => total (mem (t + 1) j) F) (H.family t)).trans
        ((total_congr_on fun i mi => ((composes.offspring t i mi).by_wholes F).trans
            (Reproduction.total_bind (G.kids t) F (mem t i))).trans
          (((Composes.listed composes t).by_wholes fun p => total (G.kids t p) F).trans
            (Reproduction.total_bind (G.kids t) F (G.family t)).symm)))

/-- So every step of such generations is a step of wholes that have offspring wholes. -/
theorem Composes.step {G : Generations α} {H : Generations ι} {mem : Nat → ι → List α}
    (composes : Composes G H mem) (t : Nat) :
    Step (G.family t) (G.kids t) (H.family t) (mem t) (H.kids t) (mem (t + 1)) :=
  ⟨composes.listed t, composes.offspring t⟩

/-- The members' total of the amount is the wholes' total of theirs, at every generation and at
any sizes. -/
theorem Composes.sum_eq {G : Generations α} {H : Generations ι} {mem : Nat → ι → List α}
    (composes : Composes G H mem) (t : Nat) : G.sum t = H.sum t :=
  ((composes.listed t).by_wholes (G.amount t)).symm.trans
    (total_congr_on fun i mi => (composes.amount t i mi).symm)

/-- Where the wholes of a generation have `m` members each, the generation has `m` members for
each whole. -/
theorem Composes.size_eq {G : Generations α} {H : Generations ι} {mem : Nat → ι → List α}
    (composes : Composes G H mem) {t m : Nat}
    (equal : ∀ i, i ∈ H.family t → (mem t i).length = m) : G.size t = H.size t * m :=
  (composes.listed t).length.symm.trans
    ((whole_length_of_equal (fun _ mg => match preimage_of_mem_map mg with
        | ⟨i, mi, same⟩ => (congrArg List.length same).symm.trans (equal i mi))).trans
      (congrArg (· * m) (length_map (mem t) (H.family t))))

/-- **One mean, two populations.** Where the wholes have `m` members each at a step and at
the next, the members' mean rises across the step exactly where the wholes' mean (each whole read
by its members' total) does: near-definitional, from `Composes.sum_eq` and `Composes.size_eq`.
A common size across the step is needed in general: `Growing.size_needed`. -/
theorem Composes.raises_iff_wholes {G : Generations α} {H : Generations ι}
    {mem : Nat → ι → List α} (composes : Composes G H mem) {t m : Nat}
    (equal : ∀ i, i ∈ H.family t → (mem t i).length = m)
    (equal' : ∀ j, j ∈ H.family (t + 1) → (mem (t + 1) j).length = m) :
    G.Raises t ↔ H.Raises t :=
  have left : G.size (t + 1) * G.sum t = m * (H.size (t + 1) * H.sum t) := by
    rw [composes.size_eq equal', composes.sum_eq t]
    exact (Naturals.mul_right_comm _ _ _).trans (Nat.mul_comm _ _)
  have right : G.size t * G.sum (t + 1) = m * (H.size t * H.sum (t + 1)) := by
    rw [composes.size_eq equal, composes.sum_eq (t + 1)]
    exact (Naturals.mul_right_comm _ _ _).trans (Nat.mul_comm _ _)
  have scaled : G.size (t + 1) * G.sum t < G.size t * G.sum (t + 1) ↔
      H.size (t + 1) * H.sum t < H.size t * H.sum (t + 1) := by
    rw [left, right]
    cases Nat.eq_zero_or_pos m with
    | inr pos => exact ⟨Naturals.lt_of_mul_lt_mul_left, Naturals.mul_lt_mul_of_pos pos⟩
    | inl zero =>
      have empty : G.size t = 0 := (composes.size_eq equal).trans
        ((congrArg (H.size t * ·) zero).trans (Nat.mul_zero _))
      have now := (composes.sum_eq t).symm.trans (G.empty_sum empty)
      have next := (composes.sum_eq (t + 1)).symm.trans (G.empty_after empty).2
      rw [now, next, Nat.mul_zero, Nat.mul_zero]
      exact ⟨fun h => absurd h (Nat.lt_irrefl _), fun h => absurd h (Nat.lt_irrefl _)⟩
  (G.rises_step_iff t).symm.trans (scaled.trans (H.rises_step_iff t))

/-- The ratio form of the levels balance at a composed step, using both descents' own amounts. -/
theorem Composes.levels_at_ratio {G : Generations α} {H : Generations ι} {mem : Nat → ι → List α}
    (composes : Composes G H mem) {t m d n : Nat}
    (equal : ∀ i, i ∈ H.family t → (mem t i).length = m)
    (ratio : ∀ i, i ∈ H.family t →
      d * (total (H.kids t i) fun j => (mem (t + 1) j).length) = n * (H.kids t i).length) :
    d * G.concordAt t +
        (d * (H.size t * discordWithin ((H.family t).map (mem t)) (G.offspringNumber t) (G.amount t)) +
          n * H.discordAt t) =
      d * G.discordAt t +
        (d * (H.size t * concordWithin ((H.family t).map (mem t)) (G.offspringNumber t) (G.amount t)) +
          n * H.concordAt t) := by
  have ownC : concord (H.family t) (fun i => (H.kids t i).length)
      (fun i => total (mem t i) (G.amount t)) = H.concordAt t :=
    concord_congr_on (fun _ _ => rfl) (fun i mi => (composes.amount t i mi).symm)
  have ownD : discord (H.family t) (fun i => (H.kids t i).length)
      (fun i => total (mem t i) (G.amount t)) = H.discordAt t :=
    discord_congr_on (fun _ _ => rfl) (fun i mi => (composes.amount t i mi).symm)
  have base := levels_own_ratio (composes.step t) equal ratio (G.amount t)
  rw [ownC, ownD] at base
  exact base

/-- The integer brood mean specialization of the composed levels balance. -/
theorem Composes.levels_at {G : Generations α} {H : Generations ι} {mem : Nat → ι → List α}
    (composes : Composes G H mem) {t m m' : Nat}
    (equal : ∀ i, i ∈ H.family t → (mem t i).length = m)
    (sized : ∀ i, i ∈ H.family t →
      (total (H.kids t i) fun j => (mem (t + 1) j).length) = m' * (H.kids t i).length) :
    G.concordAt t +
        (H.size t * discordWithin ((H.family t).map (mem t)) (G.offspringNumber t) (G.amount t) +
          m' * H.discordAt t) =
      G.discordAt t +
        (H.size t * concordWithin ((H.family t).map (mem t)) (G.offspringNumber t) (G.amount t) +
          m' * H.concordAt t) := by
  have base := composes.levels_at_ratio (d := 1) equal
    (fun i mi => (Nat.one_mul _).trans (sized i mi))
  repeat rw [Nat.one_mul] at base
  exact base

/-- At a composed step with equal parent size and a common positive brood-size ratio,
net balance both in member transmission and in within-whole selection leaves the rise and
balance of the member mean determined by the wholes' own concordance and discordance, counting one per entry of each parent's offspring-whole list. -/
theorem Composes.verdict_of_ratio {G : Generations α} {H : Generations ι}
    {mem : Nat → ι → List α}
    (composes : Composes G H mem) {t m d n : Nat} (den : 0 < d) (num : 0 < n)
    (equal : ∀ i, i ∈ H.family t → (mem t i).length = m)
    (ratio : ∀ i, i ∈ H.family t →
      d * (total (H.kids t i) fun j => (mem (t + 1) j).length) = n * (H.kids t i).length)
    (net : G.raisedAt t = G.loweredAt t)
    (spent : concordWithin ((H.family t).map (mem t)) (G.offspringNumber t) (G.amount t) =
      discordWithin ((H.family t).map (mem t)) (G.offspringNumber t) (G.amount t)) :
    (G.Raises t ↔ H.discordAt t < H.concordAt t) ∧
      (G.Balanced t ↔ H.discordAt t = H.concordAt t) := by
  have base := composes.levels_at_ratio equal ratio
  rw [spent] at base
  have rise : G.Raises t ↔ G.discordAt t < G.concordAt t := by
    unfold Generations.Raises
    rw [net, Nat.add_comm (G.concordAt t)]
    exact Naturals.add_lt_add_left_iff
  have balance : G.Balanced t ↔ G.discordAt t = G.concordAt t := by
    unfold Generations.Balanced
    rw [net, Nat.add_comm (G.concordAt t)]
    exact ⟨Naturals.add_left_cancel, congrArg (_ + ·)⟩
  constructor
  · exact rise.trans ((Iff.intro (Naturals.mul_lt_mul_of_pos den)
      Naturals.lt_of_mul_lt_mul_left).trans ((lt_iff_of_balance base).trans
        (Naturals.add_lt_add_left_iff.trans
          ⟨Naturals.lt_of_mul_lt_mul_left, Naturals.mul_lt_mul_of_pos num⟩)))
  · exact balance.trans ((Iff.intro (congrArg (d * ·)) (Nat.eq_of_mul_eq_mul_left den)).trans
      ((eq_iff_of_balance base).trans
        ⟨fun same => Nat.eq_of_mul_eq_mul_left num (Naturals.add_left_cancel same),
          fun same => by rw [same]⟩))

/-- **The change of unit: where selection within wholes is spent, the selection term is the
wholes' own.** At a step where the wholes have `m` members each, every whole's offspring wholes
have `m' > 0` members on the mean (`m` and `m'` may differ), transmission among the members is
exact and, net over the wholes of the step, concordance within them equals discordance within
them (`spent`): the members' mean rises across the step exactly where the wholes' own selection
term is positive, that is, where the wholes' own offspring numbers (how many offspring wholes) are
concordant with the wholes' amounts beyond their discordance. `0 < m'` is needed: with every
offspring whole empty the members' mean does not rise while the wholes' own term can be
positive (`EmptySuccessor.composes`, `EmptySuccessor.zero_size`). -/
theorem Composes.raises_iff_own {G : Generations α} {H : Generations ι}
    {mem : Nat → ι → List α}
    (composes : Composes G H mem) {t m m' : Nat} (pos : 0 < m')
    (equal : ∀ i, i ∈ H.family t → (mem t i).length = m)
    (sized : ∀ i, i ∈ H.family t →
      (total (H.kids t i) fun j => (mem (t + 1) j).length) = m' * (H.kids t i).length)
    (exact : Exact (G.family t) (G.kids t) (G.amount t) (G.amount (t + 1)))
    (spent : concordWithin ((H.family t).map (mem t)) (G.offspringNumber t) (G.amount t) =
      discordWithin ((H.family t).map (mem t)) (G.offspringNumber t) (G.amount t)) :
    G.Raises t ↔ H.discordAt t < H.concordAt t :=
  (composes.verdict_of_ratio (d := 1) (by decide) pos equal
    (fun i mi => (Nat.one_mul _).trans (sized i mi))
    ((raised_exact exact).trans (lowered_exact exact).symm) spent).1

/-- **The change of unit, the kept half.** Under the premises of `Composes.raises_iff_own`, the
step is balanced (so the members' mean is kept, `Generations.kept_step_iff`) exactly where the
wholes' own selection term is in balance. -/
theorem Composes.balanced_iff_own {G : Generations α} {H : Generations ι}
    {mem : Nat → ι → List α} (composes : Composes G H mem) {t m m' : Nat} (pos : 0 < m')
    (equal : ∀ i, i ∈ H.family t → (mem t i).length = m)
    (sized : ∀ i, i ∈ H.family t →
      (total (H.kids t i) fun j => (mem (t + 1) j).length) = m' * (H.kids t i).length)
    (exact : Exact (G.family t) (G.kids t) (G.amount t) (G.amount (t + 1)))
    (spent : concordWithin ((H.family t).map (mem t)) (G.offspringNumber t) (G.amount t) =
      discordWithin ((H.family t).map (mem t)) (G.offspringNumber t) (G.amount t)) :
    G.Balanced t ↔ H.discordAt t = H.concordAt t :=
  (composes.verdict_of_ratio (d := 1) (by decide) pos equal
    (fun i mi => (Nat.one_mul _).trans (sized i mi))
    ((raised_exact exact).trans (lowered_exact exact).symm) spent).2

/-- **Over generations, the wholes transmit in balance exactly where selection within them comes
to nothing, net.** `wholes_transmit_iff` at a step of generations composed of wholes, read by the
wholes' own amounts: with `m` members to each whole at the step and at the next and exact
transmission among the members, the wholes' own descent raises more than it lowers, net over the
wholes of the step, exactly where concordance within the wholes exceeds discordance within them,
and as much as it lowers exactly where the two are equal. A common size across the step is
needed in general:
in `TwoListings` nothing is selected within (`TwoListings.within_zero`) and the wholes of the second
listing, of sizes four, one and one at the next step, are not in balance
(`TwoListings.transmission_unlike`). -/
theorem Composes.transmits_iff {G : Generations α} {H : Generations ι}
    {mem : Nat → ι → List α}
    (composes : Composes G H mem) {t m : Nat}
    (equal : ∀ i, i ∈ H.family t → (mem t i).length = m)
    (equal' : ∀ j, j ∈ H.family (t + 1) → (mem (t + 1) j).length = m)
    (exact : Exact (G.family t) (G.kids t) (G.amount t) (G.amount (t + 1))) :
    (H.loweredAt t < H.raisedAt t ↔
        discordWithin ((H.family t).map (mem t)) (G.offspringNumber t) (G.amount t) <
          concordWithin ((H.family t).map (mem t)) (G.offspringNumber t) (G.amount t)) ∧
      (H.raisedAt t = H.loweredAt t ↔
        concordWithin ((H.family t).map (mem t)) (G.offspringNumber t) (G.amount t) =
          discordWithin ((H.family t).map (mem t)) (G.offspringNumber t) (G.amount t)) := by
  have low : lowered (H.family t) (H.kids t) (fun i => total (mem t i) (G.amount t))
      (fun j => total (mem (t + 1) j) (G.amount (t + 1))) = H.loweredAt t :=
    total_congr_on fun i mi => total_congr_on fun j mj =>
      show excess (total (mem t i) (G.amount t)) (total (mem (t + 1) j) (G.amount (t + 1))) =
          excess (H.amount t i) (H.amount (t + 1) j) by
        rw [composes.amount t i mi,
          composes.amount (t + 1) j (ListTests.mem_flatMap_iff.mpr ⟨i, mi, mj⟩)]
  have high : raised (H.family t) (H.kids t) (fun i => total (mem t i) (G.amount t))
      (fun j => total (mem (t + 1) j) (G.amount (t + 1))) = H.raisedAt t :=
    total_congr_on fun i mi => total_congr_on fun j mj =>
      show excess (total (mem (t + 1) j) (G.amount (t + 1))) (total (mem t i) (G.amount t)) =
          excess (H.amount (t + 1) j) (H.amount t i) by
        rw [composes.amount t i mi,
          composes.amount (t + 1) j (ListTests.mem_flatMap_iff.mpr ⟨i, mi, mj⟩)]
  have base := wholes_transmit_iff (composes.step t) equal
    (fun i mi j mj => equal' j (ListTests.mem_flatMap_iff.mpr ⟨i, mi, mj⟩)) exact
  rw [lowered_scale (H.family t) (H.kids t) (fun i => total (mem t i) (G.amount t))
      (fun j => total (mem (t + 1) j) (G.amount (t + 1))) m,
    raised_scale (H.family t) (H.kids t) (fun i => total (mem t i) (G.amount t))
      (fun j => total (mem (t + 1) j) (G.amount (t + 1))) m, low, high] at base
  cases Nat.eq_zero_or_pos m with
  | inr pos =>
    exact ⟨Iff.trans ⟨Naturals.mul_lt_mul_of_pos pos, Naturals.lt_of_mul_lt_mul_left⟩ base.1,
      Iff.trans ⟨congrArg (m * ·), Nat.eq_of_mul_eq_mul_left pos⟩ base.2⟩
  | inl zero =>
    have inherited : Exact (H.family t) (H.kids t) (H.amount t) (H.amount (t + 1)) := by
      intro i mi j mj
      have next := ListTests.mem_flatMap_iff.mpr ⟨i, mi, mj⟩
      rw [composes.amount t i mi, composes.amount (t + 1) j next,
        nil_of_length_zero ((equal i mi).trans zero),
        nil_of_length_zero ((equal' j next).trans zero)]
      rfl
    have lo : H.loweredAt t = 0 := lowered_exact inherited
    have hi : H.raisedAt t = 0 := raised_exact inherited
    rw [lo, hi, Nat.mul_zero] at base
    rw [lo, hi]
    exact base

/-- Where offspring numbers are levelled within each group, nothing is selected within the
groups, whatever the amounts: two calls of `concord_uniform` and `discord_uniform`, the companion
of `SelectionLevels.within_none_of_uniform` (amounts uniform within each group). -/
theorem within_none_of_levelled {gs : List (List α)} {w a : α → Nat}
    (levelled : ∀ g, g ∈ gs → ∃ c, ∀ p, p ∈ g → w p = c) :
    concordWithin gs w a = 0 ∧ discordWithin gs w a = 0 :=
  ⟨total_eq_zero fun g mg => match levelled g mg with
      | ⟨_, same⟩ => concord_uniform same a,
    total_eq_zero fun g mg => match levelled g mg with
      | ⟨_, same⟩ => discord_uniform same a⟩

/-- **A uniform whole's offspring wholes are uniform at its value.** Where the offspring wholes
`es` of a whole `g` relist its members' offspring, the members of `g` all carry `v` and
transmission from them is exact, every member of every offspring whole carries `v`. The proof
uses totals of deviations from the common value. -/
theorem uniform_brood {kids : α → List α} {a b : α → Nat} {g : List α} {es : List (List α)}
    (lists : Relisted (whole es) (g.flatMap kids)) {v : Nat}
    (uniform : ∀ p, p ∈ g → a p = v) (exact : Exact g kids a b) :
    ∀ e, e ∈ es → ∀ k, k ∈ e → b k = v :=
  have zero : total (whole es) (fun k => excess (b k) v + excess v (b k)) = 0 :=
    (lists fun k => excess (b k) v + excess v (b k)).trans
      ((Reproduction.total_bind kids (fun k => excess (b k) v + excess v (b k)) g).trans
        (total_eq_zero fun p mp => total_eq_zero fun k mk =>
          (congrArg (fun x => excess x v + excess v x)
              ((exact p mp k mk).trans (uniform p mp))).trans
            ((congrArg (· + excess v v) (excess_self v)).trans
              ((Nat.zero_add _).trans (excess_self v)))))
  fun _ me k mk =>
    have small : excess (b k) v + excess v (b k) ≤ 0 :=
      Nat.le_trans (le_total_of_mem (q := fun k => excess (b k) v + excess v (b k))
        (GroupEnding.mem_whole me mk)) (Nat.le_of_eq zero)
    Nat.le_antisymm
      (Reproduction.le_of_excess_zero (Nat.le_antisymm
        (Nat.le_trans (Nat.le_add_right _ _) small) (Nat.zero_le _)))
      (Reproduction.le_of_excess_zero (Nat.le_antisymm
        (Nat.le_trans (Nat.le_add_left _ _) small) (Nat.zero_le _)))

/-- **Wholes founded uniform stay uniform through their offspring wholes.** With exact
transmission among the members at every step and the first wholes each uniform in the amount,
every whole of every generation is uniform in it. -/
theorem Composes.uniform_at {G : Generations α} {H : Generations ι} {mem : Nat → ι → List α}
    (composes : Composes G H mem)
    (exact : ∀ t, Exact (G.family t) (G.kids t) (G.amount t) (G.amount (t + 1)))
    (uniform : ∀ i, i ∈ H.first → ∃ v, ∀ p, p ∈ mem 0 i → G.amount 0 p = v) :
    ∀ t i, i ∈ H.family t → ∃ v, ∀ p, p ∈ mem t i → G.amount t p = v
  | 0, i, mi => uniform i mi
  | t + 1, j, mj => match ListTests.mem_flatMap_iff.mp mj with
    | ⟨i, mi, kid⟩ => match Composes.uniform_at composes exact uniform t i mi with
      | ⟨v, same⟩ => ⟨v, uniform_brood (composes.offspring t i mi) same
          (fun p mp => exact t p (composes.within t i mi p mp))
          (mem (t + 1) j) (ListTests.mem_map_of kid)⟩

/-- A whole of a generation whose members all carry `v` is read as its size times `v`. -/
theorem Composes.amount_of_uniform {G : Generations α} {H : Generations ι}
    {mem : Nat → ι → List α} (composes : Composes G H mem) {t : Nat} {i : ι}
    (mi : i ∈ H.family t) {v : Nat} (same : ∀ p, p ∈ mem t i → G.amount t p = v) :
    H.amount t i = (mem t i).length * v :=
  (composes.amount t i mi).trans ((total_congr_on same).trans (total_const v (mem t i)))

/-- **A uniform whole passes its value per member to every offspring whole, at any sizes.** At a
step with exact transmission among the members where each whole is uniform in the amount, each
offspring whole's amount stands to its size as its parent whole's amount stands to its size
(cross-multiplied): the whole's size times the offspring whole's amount is the offspring whole's
size times the whole's amount. -/
theorem Composes.wholes_cross_of_uniform {G : Generations α} {H : Generations ι}
    {mem : Nat → ι → List α} (composes : Composes G H mem) {t : Nat}
    (exact : Exact (G.family t) (G.kids t) (G.amount t) (G.amount (t + 1)))
    (uniform : ∀ i, i ∈ H.family t → ∃ v, ∀ p, p ∈ mem t i → G.amount t p = v) :
    ∀ i, i ∈ H.family t → ∀ j, j ∈ H.kids t i →
      (mem t i).length * H.amount (t + 1) j = (mem (t + 1) j).length * H.amount t i :=
  fun i mi j mj => match uniform i mi with
    | ⟨v, same⟩ =>
      have mj' : j ∈ H.family (t + 1) := ListTests.mem_flatMap_iff.mpr ⟨i, mi, mj⟩
      (congrArg ((mem t i).length * ·) (composes.amount_of_uniform mj'
          (uniform_brood (composes.offspring t i mi) same
            (fun p mp => exact p (composes.within t i mi p mp))
            (mem (t + 1) j) (ListTests.mem_map_of mj)))).trans
        ((mul_turn _ _ v).trans
          (congrArg ((mem (t + 1) j).length * ·) (composes.amount_of_uniform mi same).symm))

/-- **Uniform wholes of one size transmit exactly.** At a step where the wholes have `m` members
each and at the next, transmission among the members is exact and each whole is uniform in the
amount, each offspring whole carries its parent whole's total: transmission among the wholes is
exact, whole by whole. -/
theorem Composes.wholes_exact_of_uniform {G : Generations α} {H : Generations ι}
    {mem : Nat → ι → List α} (composes : Composes G H mem) {t m : Nat}
    (equal : ∀ i, i ∈ H.family t → (mem t i).length = m)
    (equal' : ∀ j, j ∈ H.family (t + 1) → (mem (t + 1) j).length = m)
    (exact : Exact (G.family t) (G.kids t) (G.amount t) (G.amount (t + 1)))
    (uniform : ∀ i, i ∈ H.family t → ∃ v, ∀ p, p ∈ mem t i → G.amount t p = v) :
    Exact (H.family t) (H.kids t) (H.amount t) (H.amount (t + 1)) :=
  fun i mi j mj => match uniform i mi with
    | ⟨v, same⟩ =>
      have mj' : j ∈ H.family (t + 1) := ListTests.mem_flatMap_iff.mpr ⟨i, mi, mj⟩
      (composes.amount_of_uniform mj' (uniform_brood (composes.offspring t i mi) same
          (fun p mp => exact p (composes.within t i mi p mp))
          (mem (t + 1) j) (ListTests.mem_map_of mj))).trans
        ((congrArg (· * v) ((equal' j mj').trans (equal i mi).symm)).trans
          (composes.amount_of_uniform mi same).symm)

/-- **Wholes founded uniform, of one size: selection is the wholes' own at every generation.**
With `m` members to every whole of every generation, exact transmission among the members at
every step and the first wholes each uniform in the amount, the members' mean rises across any
step exactly where the wholes' own selection term is positive. The companion, for wholes of one
size that have offspring wholes, of `SelectionLevels.rises_iff_lineages` (groups that only
persist, read by the members' offspring); it does not have that law as a case, since lineages
change size. -/
theorem Composes.raises_iff_own_of_uniform {G : Generations α} {H : Generations ι}
    {mem : Nat → ι → List α} (composes : Composes G H mem) {m : Nat}
    (equal : ∀ t i, i ∈ H.family t → (mem t i).length = m)
    (exact : ∀ t, Exact (G.family t) (G.kids t) (G.amount t) (G.amount (t + 1)))
    (uniform : ∀ i, i ∈ H.first → ∃ v, ∀ p, p ∈ mem 0 i → G.amount 0 p = v)
    (t : Nat) :
    G.Raises t ↔ H.discordAt t < H.concordAt t :=
  (composes.raises_iff_wholes (equal t) (equal (t + 1))).trans
    (H.raises_exact_iff (composes.wholes_exact_of_uniform (equal t) (equal (t + 1))
      (exact t) (composes.uniform_at exact uniform t)))

/-! ## Ending in the wholes' own term -/

/-- **Where the wholes with less of an amount leave no member, nothing is discordant in the
wholes' own selection term.** Each whole's offspring wholes relisting its members' offspring and
each offspring whole having a member, where every whole with less of a reading `A` than another
leaves no member offspring, the wholes' own offspring numbers are nowhere discordant with `A`.
No premise on sizes. The spine's ending laws carried to the wholes' own count, through
`childless_whole` and `SelectionTerm.discord_zero_of_below`. -/
theorem own_none_against {kids : α → List α} {ws : List ι} {mem : ι → List α}
    {brood : ι → List ι} {mem' : ι → List α}
    (lists : ∀ i, i ∈ ws → Relisted (whole ((brood i).map mem')) ((mem i).flatMap kids))
    (peopled : ∀ i, i ∈ ws → ∀ j, j ∈ brood i → 0 < (mem' j).length) {A : ι → Nat}
    (ended : ∀ i j, i ∈ ws → j ∈ ws → A j < A i → born (mem j) kids = 0) :
    discord ws (fun i => (brood i).length) A = 0 :=
  discord_zero_of_below fun p q mp mq less =>
    Nat.le_trans (Nat.le_of_eq (childless_whole (lists p mp) (peopled p mp)
      (ended q p mq mp less))) (Nat.zero_le _)

/-- **And where a whole with more leaves an offspring whole, the wholes' own term is for the
amount.** Under the premises of `own_none_against`, where some whole `i` has more of `A` than a
whole `j` and leaves an offspring whole, the wholes' own concordance exceeds their own
discordance. The positive half, in the manner of `GroupEnding.rises_of_ended`. -/
theorem own_for_of_ended {kids : α → List α} {ws : List ι} {mem : ι → List α}
    {brood : ι → List ι} {mem' : ι → List α}
    (lists : ∀ i, i ∈ ws → Relisted (whole ((brood i).map mem')) ((mem i).flatMap kids))
    (peopled : ∀ i, i ∈ ws → ∀ j, j ∈ brood i → 0 < (mem' j).length) {A : ι → Nat}
    (ended : ∀ i j, i ∈ ws → j ∈ ws → A j < A i → born (mem j) kids = 0)
    {i j : ι} (mi : i ∈ ws) (mj : j ∈ ws) (less : A j < A i) (leaves : 0 < (brood i).length) :
    discord ws (fun i => (brood i).length) A < concord ws (fun i => (brood i).length) A :=
  Nat.lt_of_le_of_lt (Nat.le_of_eq (own_none_against lists peopled ended))
    (GroupEnding.pairs_pos
      (F := fun x y => excess (brood x).length (brood y).length * excess (A x) (A y)) mi mj
      (Nat.mul_pos
        (GroupEnding.excess_pos_of_lt (Nat.lt_of_le_of_lt
          (Nat.le_of_eq (childless_whole (lists j mj) (peopled j mj) (ended i j mi mj less)))
          leaves))
        (GroupEnding.excess_pos_of_lt less)))

namespace Flow

variable {X : Type} {L : Flow X X} {W : Web X X}

/-- **On the World: where the wholes with less have members not active, nothing is discordant
in the wholes' own term.** Where positive giving by a present formation requires it to be active, over generations of descent in the
flow composed of wholes, each whole of the next generation having a member: where every whole
with less of the wholes' amount than another has its members not active at the step, nothing is
discordant in the wholes' own selection term at that step. `own_none_against` with
`GroupEnding.Flow.group_childless`. -/
theorem own_none_against_of_inactive (acting : L.Acting W) {G : Generations X}
    {H : Generations ι} {mem : Nat → ι → List X}
    (descended : SelectionTerm.Flow.Descended L W G) (composes : Composes G H mem) {t : Nat}
    (peopled : ∀ j, j ∈ H.family (t + 1) → 0 < (mem (t + 1) j).length)
    (inactive : ∀ i j, i ∈ H.family t → j ∈ H.family t → H.amount t j < H.amount t i →
      ∀ p, p ∈ mem t j → ¬ W.active t p) :
    H.discordAt t = 0 :=
  own_none_against (kids := G.kids t) (mem := mem t) (brood := H.kids t) (mem' := mem (t + 1))
    (A := H.amount t) (composes.offspring t)
    (fun i mi j mj => peopled j (ListTests.mem_flatMap_iff.mpr ⟨i, mi, mj⟩))
    (fun i j mi mj less => GroupEnding.Flow.group_childless acting descended
      (composes.within t j mj) (inactive i j mi mj less))

/-- **On the World: a whole confined to an overdrawn family leaves no offspring whole.** Under
the premises of `GroupEnding.Flow.family_childless` (balance, positive giving by present formations requiring activity,
activity needing support; a family of conditions whose renewal is gated on the family at a need
of at least `m`, in excess over `n` steps from `T` starting from a stock below `n + m`), over
generations of descent in the flow composed of wholes, each whole of the next generation having a
member: a whole listed at `T + n + k` whose members each then depend, at need at least `m`,
on a family condition has no offspring whole at that step, however many members it has and
whatever selection within it had raised. The first conjunct of
`GroupEnding.Flow.coupled_end_together` at one whole, carried to the count of offspring wholes
by `childless_whole`. -/
theorem confined_whole_childless (balances : L.Balances W) (acting : L.Acting W)
    (dependent : W.Dependent) {G : Generations X} {H : Generations ι} {mem : Nat → ι → List X}
    (descended : SelectionTerm.Flow.Descended L W G) (composes : Composes G H mem)
    {ds : List X} {m : Nat}
    (gated : ∀ t f, f ∈ L.present t → ∀ d, d ∈ ds → 0 < L.give t f d →
      ∃ e, e ∈ ds ∧ W.requires t f e ∧ m ≤ W.need t f e)
    {T n : Nat} (excess : ∀ k, k < n → L.replenishment ds (T + k) < L.uptake ds (T + k))
    (start : W.stock ds T < n + m) (k : Nat)
    (peopled : ∀ j, j ∈ H.family (T + n + k + 1) → 0 < (mem (T + n + k + 1) j).length)
    {i : ι} (mi : i ∈ H.family (T + n + k))
    (confined : ∀ p, p ∈ mem (T + n + k) i →
      ∃ e, e ∈ ds ∧ W.requires (T + n + k) p e ∧ m ≤ W.need (T + n + k) p e) :
    H.offspringNumber (T + n + k) i = 0 :=
  childless_whole (composes.offspring (T + n + k) i mi)
    (fun j mj => peopled j (ListTests.mem_flatMap_iff.mpr ⟨i, mi, mj⟩))
    (GroupEnding.Flow.group_childless acting descended (composes.within (T + n + k) i mi)
      fun p mp => match confined p mp with
        | ⟨e, inside, depends, high⟩ =>
          Becoming.Flow.family_excess_ends balances acting dependent gated excess start k p e
            inside depends high)

end Flow

/-! ## A grouping of the members whose descent follows it -/

section Grouping

variable [DecidableEq D]

/-- A formation is a member of a whole under a grouping exactly where it is listed and the
grouping puts it there. -/
theorem mem_membersOf_iff {q : α → D} {d : D} {p : α} {xs : List α} :
    p ∈ membersOf q d xs ↔ p ∈ xs ∧ q p = d :=
  ⟨fun m => match GrammarLaws.mem_keep.mp m with
      | ⟨listed, named⟩ => ⟨listed, of_decide_eq_true named⟩,
    fun m => GrammarLaws.mem_keep.mpr ⟨m.1, decide_eq_true m.2⟩⟩

/-- A whole's total of a reading over its members is the sum `Flow.wholesAlong` takes: the
reading where the grouping names the whole, nothing elsewhere. -/
theorem membersOf_total (q : α → D) (d : D) (F : α → Nat) :
    ∀ xs : List α, total (membersOf q d xs) F = total xs fun f => if q f = d then F f else 0
  | [] => rfl
  | x :: xs => match decEq (q x) d with
    | isTrue same =>
      show total (cond (decide (q x = d)) (x :: membersOf q d xs) (membersOf q d xs)) F =
          (if q x = d then F x else 0) + total xs (fun f => if q f = d then F f else 0) by
        rw [decide_eq_true same, if_pos same]
        exact congrArg (F x + ·) (membersOf_total q d F xs)
    | isFalse other =>
      show total (cond (decide (q x = d)) (x :: membersOf q d xs) (membersOf q d xs)) F =
          (if q x = d then F x else 0) + total xs (fun f => if q f = d then F f else 0) by
        rw [decide_eq_false other, if_neg other, Nat.zero_add]
        exact membersOf_total q d F xs

/-- **Wholes listed without repeats that hold every listed formation relist the formations.**
The members of the wholes under the grouping, whole by whole, total every reading as the list
itself does (`total_regroup`). -/
theorem relisted_of_grouping {q : α → D} {ds : List D} (distinct : Distinct ds)
    {xs : List α} (into : ∀ f, f ∈ xs → q f ∈ ds) :
    Relisted (whole (ds.map fun d => membersOf q d xs)) xs :=
  fun F => (whole_map_total (fun d => membersOf q d xs) ds F).trans
    ((total_congr (fun d => membersOf_total q d F xs) ds).trans (total_regroup distinct F into))

omit [DecidableEq D] in
/-- Where the first members' wholes are listed and each offspring's whole is among its parent's
whole's offspring wholes, every member of every generation is in a whole of that generation. -/
theorem follows_into {G : Generations α} {H : Generations D} {q : α → D}
    (first : ∀ p, p ∈ G.first → q p ∈ H.first)
    (follows : ∀ t p k, p ∈ G.family t → k ∈ G.kids t p → q k ∈ H.kids t (q p)) :
    ∀ t p, p ∈ G.family t → q p ∈ H.family t
  | 0, p, mp => first p mp
  | t + 1, k, mk => match ListTests.mem_flatMap_iff.mp mk with
    | ⟨p, mp, kid⟩ => ListTests.mem_flatMap_iff.mpr
        ⟨q p, follows_into first follows t p mp, follows t p k mp kid⟩

/-- **A grouping whose descent follows it composes the generations of wholes.** Given a grouping
`q` of the members into wholes of type `D` and a descent `H` of the wholes: the first wholes
listed without repeats (`once`) and holding the first members' wholes (`first`); each offspring's
whole among its parent's whole's offspring wholes (`follows`); each whole's offspring wholes
listed without repeats (`onceEach`); no offspring whole with two parent wholes of one generation
(`oneParent`: an offspring's whole fixes its parent's whole); and each whole of a generation read
by its members' total (`amount`). Then the members' generations are composed of the wholes, the
members of whole `d` at step `t` being the members of that generation the grouping puts in `d`,
so the laws stated of `Composes` apply to them, each under its further premises. -/
theorem composes_of_grouping {G : Generations α} {H : Generations D} {q : α → D}
    (once : Distinct H.first) (first : ∀ p, p ∈ G.first → q p ∈ H.first)
    (follows : ∀ t p k, p ∈ G.family t → k ∈ G.kids t p → q k ∈ H.kids t (q p))
    (onceEach : ∀ t d, d ∈ H.family t → Distinct (H.kids t d))
    (oneParent : ∀ t d d' e, d ∈ H.family t → d' ∈ H.family t →
      e ∈ H.kids t d → e ∈ H.kids t d' → d = d')
    (amount : ∀ t d, d ∈ H.family t → H.amount t d =
      total (G.family t) fun p => if q p = d then G.amount t p else 0) :
    Composes G H fun t d => membersOf q d (G.family t) :=
  ⟨relisted_of_grouping once first,
    fun t d md F =>
      have left : total (whole ((H.kids t d).map fun e => membersOf q e (G.family (t + 1)))) F =
          total (G.family t) fun p => total (G.kids t p) fun k =>
            total (H.kids t d) fun e => if q k = e then F k else 0 :=
        (whole_map_total (fun e => membersOf q e (G.family (t + 1))) (H.kids t d) F).trans
          ((total_congr (fun e => membersOf_total q e F (G.family (t + 1))) (H.kids t d)).trans
            ((total_swap (fun e k => if q k = e then F k else 0) (G.family (t + 1))
                (H.kids t d)).trans
              (Reproduction.total_bind (G.kids t)
                (fun k => total (H.kids t d) fun e => if q k = e then F k else 0) (G.family t))))
      have right : total ((membersOf q d (G.family t)).flatMap (G.kids t)) F =
          total (G.family t) fun p => if q p = d then total (G.kids t p) F else 0 :=
        (Reproduction.total_bind (G.kids t) F (membersOf q d (G.family t))).trans
          (membersOf_total q d (fun p => total (G.kids t p) F) (G.family t))
      left.trans ((total_congr_on fun p mp => match decEq (q p) d with
        | isTrue same =>
          (total_congr_on fun k mk => total_single (onceEach t d md)
            ((congrArg (fun z => q k ∈ H.kids t z) same).mp (follows t p k mp mk)) (F k)).trans
            (if_pos same).symm
        | isFalse other =>
          (total_eq_zero fun k mk => total_eq_zero fun e me => if_neg fun hit : q k = e =>
            other (oneParent t (q p) d e (follows_into first follows t p mp) md
              ((congrArg (· ∈ H.kids t (q p)) hit).mp (follows t p k mp mk)) me)).trans
            (if_neg other).symm).trans right.symm),
    fun _ _ _ _ mp => (mem_membersOf_iff.mp mp).1,
    fun t d md => (amount t d md).trans (membersOf_total q d (G.amount t) (G.family t)).symm⟩

/-- The same grouping read in the flow: what a whole of `Flow.wholesAlong` gives to and takes
from a condition at a step is its members' total, the members being those taking part that the
grouping puts in it. Near-definitional (`membersOf_total`); it says only that the two bodies of
law share the grouping and its sums. -/
theorem wholesAlong_members {C : Type} (L : Becoming.Flow α C) (q : α → D) (ws : Nat → List D)
    (t : Nat) (d : D) (c : C) :
    (L.wholesAlong q ws).give t d c =
        total (membersOf q d (L.present t)) (fun f => L.give t f c) ∧
      (L.wholesAlong q ws).take t d c =
        total (membersOf q d (L.present t)) (fun f => L.take t f c) :=
  ⟨(membersOf_total q d (fun f => L.give t f c) (L.present t)).symm,
    (membersOf_total q d (fun f => L.take t f c) (L.present t)).symm⟩

/-! ### The wholes' descent, derived from the grouping -/

/-- The wholes of a list of formations under a grouping: the values of `q` over the list, each
listed once. -/
def wholesIn (q : α → D) : List α → List D
  | [] => []
  | x :: xs => q x :: GrammarLaws.keep (fun e => decide (¬ e = q x)) (wholesIn q xs)

/-- A whole is among the wholes of a list exactly where the grouping puts a listed formation in
it. -/
theorem mem_wholesIn_iff {q : α → D} {d : D} :
    ∀ {xs : List α}, d ∈ wholesIn q xs ↔ ∃ x, x ∈ xs ∧ q x = d
  | [] => ⟨fun m => absurd m ListTests.not_mem_nil,
      fun m => match m with | ⟨_, mx, _⟩ => absurd mx ListTests.not_mem_nil⟩
  | y :: ys =>
    ⟨fun m => match mem_cons_cases (show d ∈ q y ::
          GrammarLaws.keep (fun e => decide (¬ e = q y)) (wholesIn q ys) from m) with
        | .inl here => ⟨y, .head ys, here.symm⟩
        | .inr later => match mem_wholesIn_iff.mp (GrammarLaws.mem_keep.mp later).1 with
          | ⟨x, mx, named⟩ => ⟨x, .tail y mx, named⟩,
      fun m => show d ∈ q y ::
          GrammarLaws.keep (fun e => decide (¬ e = q y)) (wholesIn q ys) from
        match m with
        | ⟨x, mx, named⟩ => match decEq d (q y) with
          | isTrue same => (congrArg (· ∈ q y ::
              GrammarLaws.keep (fun e => decide (¬ e = q y)) (wholesIn q ys)) same).mpr (.head _)
          | isFalse other => .tail (q y) (GrammarLaws.mem_keep.mpr
              ⟨mem_wholesIn_iff.mpr (match mem_cons_cases mx with
                | .inl here => absurd (named.symm.trans (congrArg q here)) other
                | .inr later => ⟨x, later, named⟩), decide_eq_true other⟩)⟩

/-- The wholes of a list are listed without repeats. -/
theorem wholesIn_distinct (q : α → D) : ∀ xs : List α, Distinct (wholesIn q xs)
  | [] => trivial
  | x :: xs =>
    show Distinct (q x :: GrammarLaws.keep (fun e => decide (¬ e = q x)) (wholesIn q xs)) from
      ⟨fun again => of_decide_eq_true (GrammarLaws.mem_keep.mp again).2 rfl,
        GrammarLaws.distinct_keep _ (wholesIn_distinct q xs)⟩

/-- Where the grouping puts every listed formation in one whole, the list has at most one
whole. -/
theorem wholesIn_length_le_one {q : α → D} {xs : List α}
    (one : ∀ x y, x ∈ xs → y ∈ xs → q x = q y) : (wholesIn q xs).length ≤ 1 :=
  length_le_of_matched (m := [()]) (S := fun _ _ => True) (wholesIn_distinct q xs)
    (fun _ _ => ⟨(), .head _, trivial⟩)
    (fun _ _ _ md me _ _ => match mem_wholesIn_iff.mp md, mem_wholesIn_iff.mp me with
      | ⟨x, mx, dx⟩, ⟨y, my, ey⟩ => dx.symm.trans ((one x y mx my).trans ey))

/-- **The wholes' own descent, derived from the members' descent and the grouping.** The first
wholes are `ds`; a whole's offspring wholes are the wholes of its members' offspring, each listed
once; a whole is read by its members' total of the amount. -/
def wholesOf (G : Generations α) (q : α → D) (ds : List D) : Generations D where
  first := ds
  kids := fun t d => wholesIn q ((membersOf q d (G.family t)).flatMap (G.kids t))
  amount := fun t d => total (G.family t) fun p => if q p = d then G.amount t p else 0

/-- Under the derived descent each offspring's whole is among its parent's whole's offspring
wholes. -/
theorem wholesOf_follows (G : Generations α) (q : α → D) (ds : List D) :
    ∀ t p k, p ∈ G.family t → k ∈ G.kids t p → q k ∈ (wholesOf G q ds).kids t (q p) :=
  fun _ p k mp mk => mem_wholesIn_iff.mpr
    ⟨k, ListTests.mem_flatMap_iff.mpr ⟨p, mem_membersOf_iff.mpr ⟨mp, rfl⟩, mk⟩, rfl⟩

/-- **Every derived offspring whole has a member.** A whole of the next generation under the
derived descent holds some offspring of the step. -/
theorem wholesOf_peopled (G : Generations α) (q : α → D) (ds : List D) {t : Nat} {e : D}
    (me : e ∈ (wholesOf G q ds).family (t + 1)) :
    0 < (membersOf q e (G.family (t + 1))).length :=
  match ListTests.mem_flatMap_iff.mp me with
  | ⟨_, _, kid⟩ => match mem_wholesIn_iff.mp kid with
    | ⟨_, mx, named⟩ => match ListTests.mem_flatMap_iff.mp mx with
      | ⟨p, mp, kx⟩ => length_pos_of_mem (mem_membersOf_iff.mpr
          ⟨ListTests.mem_flatMap_iff.mpr ⟨p, (mem_membersOf_iff.mp mp).1, kx⟩, named⟩)

/-- **A grouping that descent respects has a descent of wholes.** Where the first wholes `ds` are
listed without repeats and hold the first members' wholes, and an offspring's whole fixes its
parent's whole (`respects`: two offspring in one whole, of parents of one generation, have their
parents in one whole), the members' generations are composed of the wholes with the derived
descent `wholesOf G q ds`. A call of `composes_of_grouping`. -/
theorem composes_of_respecting {G : Generations α} {q : α → D} {ds : List D}
    (once : Distinct ds) (first : ∀ p, p ∈ G.first → q p ∈ ds)
    (respects : ∀ t p p' k k', p ∈ G.family t → p' ∈ G.family t →
      k ∈ G.kids t p → k' ∈ G.kids t p' → q k = q k' → q p = q p') :
    Composes G (wholesOf G q ds) fun t d => membersOf q d (G.family t) :=
  composes_of_grouping (H := wholesOf G q ds) once first (wholesOf_follows G q ds)
    (fun t d _ => wholesIn_distinct q ((membersOf q d (G.family t)).flatMap (G.kids t)))
    (fun t _ _ _ _ _ me me' =>
      match mem_wholesIn_iff.mp me, mem_wholesIn_iff.mp me' with
      | ⟨k, mk, named⟩, ⟨k', mk', named'⟩ =>
        match ListTests.mem_flatMap_iff.mp mk, ListTests.mem_flatMap_iff.mp mk' with
        | ⟨p, mp, kid⟩, ⟨p', mp', kid'⟩ =>
          (mem_membersOf_iff.mp mp).2.symm.trans
            ((respects t p p' k k' (mem_membersOf_iff.mp mp).1 (mem_membersOf_iff.mp mp').1
              kid kid' (named.trans named'.symm)).trans (mem_membersOf_iff.mp mp').2))
    (fun _ _ _ => rfl)

/-- One for a formation the grouping puts in whole `e`, nothing elsewhere. -/
def inWhole (q : α → D) (e : D) (x : α) : Nat := if q x = e then 1 else 0

/-- **Composition with the derived descent needs the respecting grouping.** Where the first
members' wholes are among `ds` and the members' generations are composed of the wholes with the
derived descent, two offspring in one whole, of parents of one generation, have their parents in
one whole. Read at the indicator of the offspring's whole: were the second parent in another
whole, its offspring in that whole would be counted among the members of the first parent's
offspring wholes and not among the offspring of its members. -/
theorem respects_of_composes {G : Generations α} {q : α → D} {ds : List D}
    (first : ∀ p, p ∈ G.first → q p ∈ ds)
    (composes : Composes G (wholesOf G q ds) fun t d => membersOf q d (G.family t)) :
    ∀ t p p' k k', p ∈ G.family t → p' ∈ G.family t →
      k ∈ G.kids t p → k' ∈ G.kids t p' → q k = q k' → q p = q p' :=
  fun t p p' k k' mp mp' mk mk' same => match decEq (q p) (q p') with
  | isTrue fixed => fixed
  | isFalse other =>
    have md : q p ∈ (wholesOf G q ds).family t :=
      follows_into (H := wholesOf G q ds) first (wholesOf_follows G q ds) t p mp
    have lists := composes.offspring t (q p) md (inWhole q (q k))
    have spread : total (whole (((wholesOf G q ds).kids t (q p)).map fun e =>
          membersOf q e (G.family (t + 1)))) (inWhole q (q k)) =
        total ((wholesOf G q ds).kids t (q p)) fun e =>
          total (membersOf q e (G.family (t + 1))) (inWhole q (q k)) :=
      whole_map_total _ _ _
    have atOne : total (membersOf q (q k) (G.family (t + 1))) (inWhole q (q k)) ≤
        total ((wholesOf G q ds).kids t (q p)) fun e =>
          total (membersOf q e (G.family (t + 1))) (inWhole q (q k)) :=
      le_total_of_mem (q := fun e => total (membersOf q e (G.family (t + 1))) (inWhole q (q k)))
        (wholesOf_follows G q ds t p k mp mk)
    have named : total (membersOf q (q k) (G.family (t + 1))) (inWhole q (q k)) =
        total (G.family (t + 1)) fun x => if q x = q k then inWhole q (q k) x else 0 :=
      membersOf_total q (q k) (inWhole q (q k)) (G.family (t + 1))
    have kept : total (G.family (t + 1)) (inWhole q (q k)) ≤
        total (G.family (t + 1)) fun x => if q x = q k then inWhole q (q k) x else 0 :=
      total_le (G.family (t + 1)) fun x _ => match decEq (q x) (q k) with
        | isTrue s => Nat.le_of_eq (if_pos s).symm
        | isFalse o => Nat.le_of_eq
            ((show inWhole q (q k) x = 0 from if_neg o).trans (if_neg o).symm)
    have next : total (G.family (t + 1)) (inWhole q (q k)) =
        total (G.family t) fun r => total (G.kids t r) (inWhole q (q k)) :=
      Reproduction.total_bind (G.kids t) (inWhole q (q k)) (G.family t)
    have inside : total ((membersOf q (q p) (G.family t)).flatMap (G.kids t)) (inWhole q (q k)) =
        total (G.family t) fun r =>
          if q r = q p then total (G.kids t r) (inWhole q (q k)) else 0 :=
      (Reproduction.total_bind (G.kids t) (inWhole q (q k)) (membersOf q (q p) (G.family t))).trans
        (membersOf_total q (q p) (fun r => total (G.kids t r) (inWhole q (q k))) (G.family t))
    have outside : (if q p' = q p then total (G.kids t p') (inWhole q (q k)) else 0) <
        total (G.kids t p') (inWhole q (q k)) := by
      rw [if_neg fun s : q p' = q p => other s.symm]
      exact total_pos_of_mem mk' (Nat.lt_of_lt_of_le Nat.zero_lt_one
        (Nat.le_of_eq (if_pos same.symm : inWhole q (q k) k' = 1).symm))
    have lower : total ((membersOf q (q p) (G.family t)).flatMap (G.kids t)) (inWhole q (q k)) <
        total (G.family t) fun r => total (G.kids t r) (inWhole q (q k)) :=
      Nat.lt_of_le_of_lt (Nat.le_of_eq inside)
        (total_lt_of_mem mp' outside fun r _ => match decEq (q r) (q p) with
          | isTrue s => Nat.le_of_eq (if_pos s)
          | isFalse o => Nat.le_trans (Nat.le_of_eq (if_neg o)) (Nat.zero_le _))
    absurd (Nat.lt_of_lt_of_le lower (Nat.le_trans (Nat.le_of_eq next.symm)
        (Nat.le_trans kept (Nat.le_trans (Nat.le_of_eq named.symm)
          (Nat.le_trans atOne (Nat.le_of_eq (spread.symm.trans lists)))))))
      (Nat.lt_irrefl _)

/-- **The members' generations are composed of the wholes with the derived descent exactly where
an offspring's whole fixes its parent's whole.** With the first wholes `ds` listed without repeats
and holding the first members' wholes. -/
theorem composes_iff_respects {G : Generations α} {q : α → D} {ds : List D}
    (once : Distinct ds) (first : ∀ p, p ∈ G.first → q p ∈ ds) :
    Composes G (wholesOf G q ds) (fun t d => membersOf q d (G.family t)) ↔
      ∀ t p p' k k', p ∈ G.family t → p' ∈ G.family t →
        k ∈ G.kids t p → k' ∈ G.kids t p' → q k = q k' → q p = q p' :=
  ⟨respects_of_composes first, composes_of_respecting once first⟩

/-- **Where a parent's whole fixes its offspring's whole, each whole has at most one offspring
whole.** Under the derived descent, if two parents of one generation in one whole have their
offspring in one whole, every whole's offspring wholes number at most one: a parent whole has
zero or one successor. -/
theorem wholesOf_kids_le_one (G : Generations α) (q : α → D) (ds : List D)
    (forward : ∀ t p p' k k', p ∈ G.family t → p' ∈ G.family t →
      k ∈ G.kids t p → k' ∈ G.kids t p' → q p = q p' → q k = q k') (t : Nat) (d : D) :
    ((wholesOf G q ds).kids t d).length ≤ 1 :=
  wholesIn_length_le_one fun x y mx my =>
    match ListTests.mem_flatMap_iff.mp mx, ListTests.mem_flatMap_iff.mp my with
    | ⟨p, mp, kx⟩, ⟨p', mp', ky⟩ =>
      forward t p p' x y (mem_membersOf_iff.mp mp).1 (mem_membersOf_iff.mp mp').1 kx ky
        ((mem_membersOf_iff.mp mp).2.trans (mem_membersOf_iff.mp mp').2.symm)

namespace Flow

variable {X : Type} {L : Flow X X} {W : Web X X}

/-- **On the World: a whole not active in the web of the wholes leaves no offspring whole.**
Where positive giving by a present formation requires it to be active, over generations of descent in the flow composed of the wholes
of a grouping, each whole of the next generation having a member: a whole of the generation that
is not active in the wholes' web (`Web.wholesWith`, under any reading `nd` of a whole's need; a
whole is active there where some formation grouped into it is) has no offspring whole. -/
theorem inactive_whole_childless (acting : L.Acting W) {G : Generations X} {H : Generations D}
    {q : X → D} (descended : SelectionTerm.Flow.Descended L W G)
    (composes : Composes G H fun t d => membersOf q d (G.family t)) {t : Nat}
    (peopled : ∀ e, e ∈ H.family (t + 1) → 0 < (membersOf q e (G.family (t + 1))).length)
    {d : D} (md : d ∈ H.family t) (nd : Nat → D → X → Nat)
    (inactive : ¬ (W.wholesWith q nd).active t d) :
    H.offspringNumber t d = 0 :=
  childless_whole (composes.offspring t d md)
    (fun j mj => peopled j (ListTests.mem_flatMap_iff.mpr ⟨d, md, mj⟩))
    (GroupEnding.Flow.group_childless acting descended (composes.within t d md)
      fun p mp act => inactive
        (⟨p, (mem_membersOf_iff.mp mp).2, act⟩ : ∃ f, q f = d ∧ W.active t f))

/-- **On the World: where the wholes with less are not active in the web of the wholes, nothing
is discordant in the wholes' own term.** For a composition by a grouping, each whole of the next
generation having a member: where every whole with less of the wholes' amount than another is not
active in the wholes' web, nothing is discordant in the wholes' own selection term at the step.
`own_none_against_of_inactive`, its premise read in the wholes' web. -/
theorem own_none_of_inactive_wholes (acting : L.Acting W) {G : Generations X}
    {H : Generations D} {q : X → D} (descended : SelectionTerm.Flow.Descended L W G)
    (composes : Composes G H fun t d => membersOf q d (G.family t)) {t : Nat}
    (peopled : ∀ e, e ∈ H.family (t + 1) → 0 < (membersOf q e (G.family (t + 1))).length)
    (nd : Nat → D → X → Nat)
    (inactive : ∀ i j, i ∈ H.family t → j ∈ H.family t → H.amount t j < H.amount t i →
      ¬ (W.wholesWith q nd).active t j) :
    H.discordAt t = 0 :=
  own_none_against_of_inactive acting descended composes peopled
    fun i j mi mj less p mp act => inactive i j mi mj less
      (⟨p, (mem_membersOf_iff.mp mp).2, act⟩ : ∃ f, q f = j ∧ W.active t f)

/-- In acting flow descent an inactive label has no derived successor, for any founder list.
All of its listed members are inactive and hence leave no offspring. -/
theorem derived_childless_of_inactive (acting : L.Acting W) {G : Generations X} {q : X → D}
    {ds : List D} (descended : SelectionTerm.Flow.Descended L W G)
    {t : Nat} {d : D} (nd : Nat → D → X → Nat) (inactive : ¬ (W.wholesWith q nd).active t d) :
    (wholesOf G q ds).offspringNumber t d = 0 := by
  have zero := GroupEnding.Flow.group_childless acting descended
    (h := membersOf q d (G.family t)) (fun _ mp => (mem_membersOf_iff.mp mp).1)
    (fun p mp act => inactive ⟨p, (mem_membersOf_iff.mp mp).2, act⟩)
  change (wholesIn q ((membersOf q d (G.family t)).flatMap (G.kids t))).length = 0
  rw [nil_of_length_zero ((Reproduction.born_flatMap _ _).symm.trans zero)]
  rfl

/-- In acting flow descent, inactivity of lower-amount labels makes derived discordance zero
for every founder list, including groupings where offspring labels merge. -/
theorem derived_none_against (acting : L.Acting W) {G : Generations X} {q : X → D}
    {ds : List D} (descended : SelectionTerm.Flow.Descended L W G)
    {t : Nat} (nd : Nat → D → X → Nat)
    (inactive : ∀ i j, i ∈ (wholesOf G q ds).family t → j ∈ (wholesOf G q ds).family t →
      (wholesOf G q ds).amount t j < (wholesOf G q ds).amount t i →
        ¬ (W.wholesWith q nd).active t j) :
    (wholesOf G q ds).discordAt t = 0 :=
  discord_zero_of_below fun i j mi mj less =>
    Nat.le_trans (Nat.le_of_eq
      (derived_childless_of_inactive (ds := ds) acting descended nd (inactive j i mj mi less)))
      (Nat.zero_le _)

end Flow

end Grouping

/-! ## Groups that only persist -/

/-- A list mapped by the identity is itself. -/
theorem map_self : ∀ l : List ι, (l.map fun x => x) = l
  | [] => rfl
  | x :: l => congrArg (x :: ·) (map_self l)

/-- One offspring each, listed. -/
theorem flatMap_singleton (f : ι → α) : ∀ l : List ι, (l.flatMap fun x => [f x]) = l.map f
  | [] => rfl
  | x :: l => congrArg (f x :: ·) (flatMap_singleton f l)

/-- The wholes of `lineageWholes` at each generation are the lineages. -/
theorem lineageWholes_family (G : Generations α) (gs : List (List α)) :
    ∀ t, (lineageWholes G gs).family t = lineages G gs t
  | 0 => (map_self gs).symm
  | t + 1 =>
    show ((lineageWholes G gs).family t).flatMap (fun g : List α => [g.flatMap (G.kids t)]) =
        gs.map fun g => (lineage G g t).flatMap (G.kids t) from
      (congrArg (List.flatMap fun g : List α => [g.flatMap (G.kids t)])
          (lineageWholes_family G gs t)).trans
        ((flatMap_singleton (fun g : List α => g.flatMap (G.kids t)) (lineages G gs t)).trans
          (map_comp_eq (fun g => lineage G g t) (fun h : List α => h.flatMap (G.kids t)) gs))

/-- **Groups formed by descent are wholes with one offspring whole each.** A first generation
listed as groups composes the members' generations with `lineageWholes`, each whole listing its
own members. A lineage that has ended is a whole with no members, and its one offspring whole is
empty. -/
theorem lineageWholes_composes (G : Generations α) {gs : List (List α)}
    (listed : whole gs = G.family 0) : Composes G (lineageWholes G gs) (fun _ g => g) :=
  ⟨fun F => (whole_map_total (fun g => g) gs F).trans
      ((whole_total gs F).symm.trans (congrArg (total · F) listed)),
    fun t g _ => Relisted.of_eq
      (show g.flatMap (G.kids t) ++ [] = g.flatMap (G.kids t) from ListTests.append_nil _),
    fun t g mg p mp =>
      match preimage_of_mem_map ((congrArg (g ∈ ·) (lineageWholes_family G gs t)).mp mg) with
      | ⟨_, mg0, same⟩ => lineage_within G
          (fun r mr => (congrArg (r ∈ ·) listed).mp (GroupEnding.mem_whole mg0 mr)) t p
          ((congrArg (p ∈ ·) same).mpr mp),
    fun _ _ _ => rfl⟩

/-- At a common whole amount, both own terms vanish by the amount-uniform selection laws. -/
theorem own_none_of_alike (H : Generations ι) {t v : Nat}
    (same : ∀ i, i ∈ H.family t → H.amount t i = v) :
    H.concordAt t = 0 ∧ H.discordAt t = 0 :=
  ⟨concord_alike same _, discord_alike same _⟩

/-- In a composed lineage descent the founding wholes [0] and [1, 2] both have mean one,
yet their whole amounts are respectively one and two. -/
theorem equal_means_unequal_totals :
    let G : Generations Nat := ⟨[0, 1, 2], fun _ p => [p], fun _ _ => 1⟩
    let gs : List (List Nat) := [[0], [1, 2]]
    let H := lineageWholes G gs
    Composes G H (fun _ g => g) ∧ [0] ∈ H.family 0 ∧ [1, 2] ∈ H.family 0 ∧
      H.amount 0 [0] = [0].length * 1 ∧ H.amount 0 [1, 2] = [1, 2].length * 1 ∧
      H.amount 0 [0] = 1 ∧ H.amount 0 [1, 2] = 2 :=
  ⟨lineageWholes_composes _ rfl, .head _, .tail _ (.head _), rfl, rfl, rfl, rfl⟩

/-- Read as wholes with one offspring whole each, groups formed by descent have the wholes' own
offspring number one everywhere, an ended lineage's empty whole included, so nothing is
concordant or discordant in their own selection term. Near-definitional: `concord_uniform` and
`discord_uniform` at `1`, by the definition of `lineageWholes`. -/
theorem lineageWholes_own_none (G : Generations α) (gs : List (List α)) (t : Nat) :
    (lineageWholes G gs).concordAt t = 0 ∧ (lineageWholes G gs).discordAt t = 0 :=
  ⟨concord_uniform (k := 1) (fun _ _ => rfl) _, discord_uniform (k := 1) (fun _ _ => rfl) _⟩

/-- Count the descendants together as one whole precisely when there are descendants. -/
def inhabitedBrood : List α → List (List α)
  | [] => []
  | x :: xs => [x :: xs]

/-- Membership records both the identity of the descendants and positive size. -/
theorem mem_inhabitedBrood {j : List α} :
    ∀ {xs : List α}, j ∈ inhabitedBrood xs ↔ j = xs ∧ 0 < xs.length
  | [] => ⟨fun h => absurd h ListTests.not_mem_nil, fun h => absurd h.2 (Nat.lt_irrefl 0)⟩
  | _ :: _ => ⟨fun h => ⟨ListTests.mem_singleton_iff.mp h, Nat.succ_pos _⟩,
      fun h => ListTests.mem_singleton_iff.mpr h.1⟩

/-- Keep the founding list and count a successor lineage only when it has members. -/
def livingLineages (G : Generations α) (gs : List (List α)) : Generations (List α) :=
  ⟨gs, fun t g => inhabitedBrood (g.flatMap (G.kids t)), fun t g => total g (G.amount t)⟩

/-- With this count every listed lineage belongs to the ordinary list at the same generation. -/
theorem livingLineages_within (G : Generations α) (gs : List (List α)) :
    ∀ t g, g ∈ (livingLineages G gs).family t → g ∈ (lineageWholes G gs).family t
  | 0, _, mg => mg
  | t + 1, _, mg => match ListTests.mem_flatMap_iff.mp mg with
    | ⟨p, mp, mk⟩ => ListTests.mem_flatMap_iff.mpr ⟨p, livingLineages_within G gs t p mp,
        ListTests.mem_singleton_iff.mpr (mem_inhabitedBrood.mp mk).1⟩

/-- Omitting empty successors preserves the composition of a founding list of groups. -/
theorem livingLineages_composes (G : Generations α) {gs : List (List α)}
    (listed : whole gs = G.family 0) : Composes G (livingLineages G gs) (fun _ g => g) :=
  have full := lineageWholes_composes G listed
  ⟨full.first, fun t g _ => by
      change Relisted (whole ((inhabitedBrood (g.flatMap (G.kids t))).map id))
        (g.flatMap (G.kids t))
      cases g.flatMap (G.kids t) with
      | nil => exact Relisted.of_eq rfl
      | cons x xs => exact Relisted.of_eq (ListTests.append_nil (x :: xs)),
    fun t g mg => full.within t g (livingLineages_within G gs t g mg), fun _ _ _ => rfl⟩

/-- Every successor lineage has members, even when some lineages have ended. -/
theorem livingLineages_peopled (G : Generations α) (gs : List (List α)) {t : Nat} {j : List α}
    (mj : j ∈ (livingLineages G gs).family (t + 1)) : 0 < j.length :=
  match ListTests.mem_flatMap_iff.mp mj with
  | ⟨_, _, mk⟩ => match mem_inhabitedBrood.mp mk with
    | ⟨same, pos⟩ => (congrArg (fun l : List α => 0 < l.length) same).mpr pos

/-- The lineage's selection weight is its survival indicator, at every member offspring count. -/
theorem livingLineages_weight (G : Generations α) (gs : List (List α)) (t : Nat) (g : List α) :
    (livingLineages G gs).offspringNumber t g = if born g (G.kids t) = 0 then 0 else 1 := by
  change (inhabitedBrood (g.flatMap (G.kids t))).length = _
  rw [Reproduction.born_flatMap]
  cases g.flatMap (G.kids t) <;> rfl

/-- Where each lineage with less than another ends, its own selection term has zero discordance,
including at a step on which a lineage ends. -/
theorem livingLineages_none_against (G : Generations α) {gs : List (List α)}
    (listed : whole gs = G.family 0) (t : Nat)
    (ended : ∀ i j, i ∈ (livingLineages G gs).family t →
      j ∈ (livingLineages G gs).family t →
      total j (G.amount t) < total i (G.amount t) → born j (G.kids t) = 0) :
    (livingLineages G gs).discordAt t = 0 :=
  own_none_against (kids := G.kids t) (mem := id) (mem' := id)
    ((livingLineages_composes G listed).offspring t)
    (fun i mi _ mj => livingLineages_peopled G gs (t := t)
      (ListTests.mem_flatMap_iff.mpr ⟨i, mi, mj⟩)) ended

/-! ## Witnesses -/

/-- A family whose members all leave nothing has no offspring. -/
theorem flatMap_nil {f : ι → List α} (empty : ∀ i, f i = []) :
    ∀ l : List ι, l.flatMap f = []
  | [] => rfl
  | i :: l => show f i ++ l.flatMap f = [] from
      (congrArg (· ++ l.flatMap f) (empty i)).trans (flatMap_nil empty l)

/-- One unit at the even numbers, none at the odd. -/
def carries (p : Nat) : Nat := (p + 1) % 2

/-- The first listed member of a whole listed by its members. -/
def lead : List Nat → Nat
  | [] => 0
  | p :: _ => p

/-- The names `0` and `1` are listed without repeats. -/
theorem distinct_zero_one : Distinct ([0, 1] : List Nat) :=
  show Distinct ([0, 1] : List Nat) from
    ⟨fun m => match mem_cons_cases m with
        | .inl same => absurd same (by decide)
        | .inr later => absurd later ListTests.not_mem_nil,
      ⟨fun m => absurd m ListTests.not_mem_nil, trivial⟩⟩

/-! ### One descent listed two ways: the whole term changes sign while the member mean rises -/

namespace TwoListings

/-- At the first step the members `0` and `2` leave two offspring each and `1` and `3` one each;
later none. -/
def kids : Nat → Nat → List Nat
  | 0, p => bif p == 0 then [10, 12] else bif p == 2 then [14, 16] else
      bif p == 1 then [11] else bif p == 3 then [13] else []
  | _ + 1, _ => []

/-- The members: four at first, the even carrying one unit; offspring carry their parent's. -/
def G : Generations Nat := ⟨[0, 2, 1, 3], kids, fun _ p => carries p⟩

/-- Offspring wholes of one size: the whole `[0, 2]` leaves two wholes of two, `[1, 3]` one. -/
def broodE : Nat → List Nat → List (List Nat)
  | 0, g => bif lead g == 0 then [[10, 12], [14, 16]] else
      bif lead g == 1 then [[11, 13]] else []
  | _ + 1, _ => []

/-- Offspring wholes of unequal sizes: `[0, 2]` leaves one whole of four, `[1, 3]` two of one. -/
def broodU : Nat → List Nat → List (List Nat)
  | 0, g => bif lead g == 0 then [[10, 12, 14, 16]] else
      bif lead g == 1 then [[11], [13]] else []
  | _ + 1, _ => []

/-- The wholes with offspring wholes of one size, read by their members' total. -/
def HE : Generations (List Nat) := ⟨[[0, 2], [1, 3]], broodE, fun _ g => total g carries⟩

/-- The same wholes with offspring wholes of unequal sizes, read by their members' total. -/
def HU : Generations (List Nat) := ⟨[[0, 2], [1, 3]], broodU, fun _ g => total g carries⟩

/-- The wholes of `HU` read by the common value of their members. -/
def HV : Generations (List Nat) := ⟨[[0, 2], [1, 3]], broodU, fun _ g => carries (lead g)⟩

/-- Transmission among the members is exact. -/
theorem exact_members : Exact (G.family 0) (G.kids 0) (G.amount 0) (G.amount 1)
  | _, .head _, _, .head _ => rfl
  | _, .head _, _, .tail _ (.head _) => rfl
  | _, .tail _ (.head _), _, .head _ => rfl
  | _, .tail _ (.head _), _, .tail _ (.head _) => rfl
  | _, .tail _ (.tail _ (.head _)), _, .head _ => rfl
  | _, .tail _ (.tail _ (.tail _ (.head _))), _, .head _ => rfl

/-- Each whole's offspring wholes list its members' offspring, in the first listing. -/
theorem listsE : ∀ t g, g ∈ HE.family t →
    Relisted (whole ((HE.kids t g).map fun h => h)) (g.flatMap (G.kids t))
  | 0, _, .head _ => Relisted.of_eq rfl
  | 0, _, .tail _ (.head _) => Relisted.of_eq rfl
  | t + 1, g, _ => fun F =>
    ((Reproduction.total_bind (G.kids (t + 1)) F g).trans (total_zero g)).symm

/-- Each whole's members belong to their generation, in the first listing. -/
theorem withinE : ∀ t g, g ∈ HE.family t → ∀ p, p ∈ g → p ∈ G.family t
  | 0, _, .head _, _, .head _ => .head _
  | 0, _, .head _, _, .tail _ (.head _) => .tail _ (.head _)
  | 0, _, .tail _ (.head _), _, .head _ => .tail _ (.tail _ (.head _))
  | 0, _, .tail _ (.head _), _, .tail _ (.head _) => .tail _ (.tail _ (.tail _ (.head _)))
  | 1, _, .head _, _, .head _ => .head _
  | 1, _, .head _, _, .tail _ (.head _) => .tail _ (.head _)
  | 1, _, .tail _ (.head _), _, .head _ => .tail _ (.tail _ (.head _))
  | 1, _, .tail _ (.head _), _, .tail _ (.head _) => .tail _ (.tail _ (.tail _ (.head _)))
  | 1, _, .tail _ (.tail _ (.head _)), _, .head _ =>
    .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
  | 1, _, .tail _ (.tail _ (.head _)), _, .tail _ (.head _) =>
    .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  | t + 2, g, mg, _, _ => absurd ((congrArg (g ∈ ·)
      (flatMap_nil (f := HE.kids (t + 1)) (fun _ => rfl) (HE.family (t + 1)))).mp mg)
      ListTests.not_mem_nil

/-- The members' generations are composed of the wholes with offspring wholes of one size. -/
theorem composesE : Composes G HE fun _ g => g :=
  ⟨Relisted.of_eq rfl, listsE, withinE, fun _ _ _ => rfl⟩

/-- Each whole's offspring wholes list its members' offspring, in the second listing. -/
theorem listsU : ∀ t g, g ∈ HU.family t →
    Relisted (whole ((HU.kids t g).map fun h => h)) (g.flatMap (G.kids t))
  | 0, _, .head _ => Relisted.of_eq rfl
  | 0, _, .tail _ (.head _) => Relisted.of_eq rfl
  | t + 1, g, _ => fun F =>
    ((Reproduction.total_bind (G.kids (t + 1)) F g).trans (total_zero g)).symm

/-- Each whole's members belong to their generation, in the second listing. -/
theorem withinU : ∀ t g, g ∈ HU.family t → ∀ p, p ∈ g → p ∈ G.family t
  | 0, _, .head _, _, .head _ => .head _
  | 0, _, .head _, _, .tail _ (.head _) => .tail _ (.head _)
  | 0, _, .tail _ (.head _), _, .head _ => .tail _ (.tail _ (.head _))
  | 0, _, .tail _ (.head _), _, .tail _ (.head _) => .tail _ (.tail _ (.tail _ (.head _)))
  | 1, _, .head _, _, .head _ => .head _
  | 1, _, .head _, _, .tail _ (.head _) => .tail _ (.head _)
  | 1, _, .head _, _, .tail _ (.tail _ (.head _)) => .tail _ (.tail _ (.head _))
  | 1, _, .head _, _, .tail _ (.tail _ (.tail _ (.head _))) =>
    .tail _ (.tail _ (.tail _ (.head _)))
  | 1, _, .tail _ (.head _), _, .head _ => .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
  | 1, _, .tail _ (.tail _ (.head _)), _, .head _ =>
    .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  | t + 2, g, mg, _, _ => absurd ((congrArg (g ∈ ·)
      (flatMap_nil (f := HU.kids (t + 1)) (fun _ => rfl) (HU.family (t + 1)))).mp mg)
      ListTests.not_mem_nil

/-- And of the same wholes with offspring wholes of unequal sizes: descent follows both
listings. -/
theorem composesU : Composes G HU fun _ g => g :=
  ⟨Relisted.of_eq rfl, listsU, withinU, fun _ _ _ => rfl⟩

/-- Both first wholes have two members. -/
theorem equal : ∀ g, g ∈ [[0, 2], [1, 3]] → g.length = 2
  | _, .head _ => rfl
  | _, .tail _ (.head _) => rfl

/-- Nothing is selected within the wholes: each is uniform. -/
theorem within_zero :
    concordWithin ([[0, 2], [1, 3]].map fun g => g) (G.offspringNumber 0) (G.amount 0) = 0 ∧
      discordWithin ([[0, 2], [1, 3]].map fun g => g) (G.offspringNumber 0) (G.amount 0) = 0 :=
  ⟨rfl, rfl⟩

/-- In the first listing every brood has two members to an offspring whole. -/
theorem sizedE : ∀ g, g ∈ HE.family 0 →
    (total (HE.kids 0 g) fun j => j.length) = 2 * (HE.kids 0 g).length
  | _, .head _ => rfl
  | _, .tail _ (.head _) => rfl

/-- **At one size the wholes carry the verdict.** The first listing meets every premise of
`Composes.raises_iff_own`, so the members' mean rises exactly where the wholes' own selection
term is positive. -/
theorem own_verdict : G.Raises 0 ↔ HE.discordAt 0 < HE.concordAt 0 :=
  composesE.raises_iff_own (m := 2) (m' := 2) (by decide) equal sizedE exact_members
    (within_zero.1.trans within_zero.2.symm)

/-- In the second listing no one mean size holds of both broods: one whole of four against two
of one. It is the one premise of `Composes.raises_iff_own` that fails there. -/
theorem no_size : ¬ ∃ m', ∀ g, g ∈ HU.family 0 →
    (total (HU.kids 0 g) fun j => j.length) = m' * (HU.kids 0 g).length :=
  fun sized => match sized with
    | ⟨m', each⟩ =>
      have four : 4 = m' * 1 := each [0, 2] (.head _)
      have two : 2 = m' * 2 := each [1, 3] (.tail _ (.head _))
      have eight : 2 = 4 * 2 :=
        two.trans (congrArg (· * 2) (four.trans (Nat.mul_one m')).symm)
      absurd eight (by decide)

/-- **Changing the listing can reverse the whole term.** One members' descent, exact, with nothing
selected within the wholes; the members' mean rises, and the selection among the wholes read by
their members' offspring is for the amount (concordance four, discordance none). Listed into
offspring wholes of one size, the wholes' own selection term is for it too (two against none).
Listed into one large offspring whole against two small ones, the wholes' own selection term is
against it (none against two), and the wholes, read by their totals, are raised in transmission
(the large offspring whole has twice its parent's total). -/
theorem either :
    G.Raises 0 ∧
      concordAmong (HU.family 0) (G.offspringNumber 0) (G.amount 0) = 4 ∧
      discordAmong (HU.family 0) (G.offspringNumber 0) (G.amount 0) = 0 ∧
      HE.concordAt 0 = 2 ∧ HE.discordAt 0 = 0 ∧
      HU.concordAt 0 = 0 ∧ HU.discordAt 0 = 2 ∧
      HU.raisedAt 0 = 2 ∧ HU.loweredAt 0 = 0 :=
  ⟨by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- So with broods unlike in mean size the change of unit fails: the members' mean rises and the
wholes' own selection term is not positive. -/
theorem no_unit : ¬ (G.Raises 0 ↔ HU.discordAt 0 < HU.concordAt 0) :=
  fun same => absurd (same.mp (by decide)) (by decide)

/-- Every other premise of `Composes.raises_iff_own` holds of the second listing: a positive
mean size common to its broods would give the change of unit. With `no_size` and `no_unit`, the
mean size is the one premise failing. -/
theorem unit_of_size {m' : Nat} (pos : 0 < m')
    (sized : ∀ g, g ∈ HU.family 0 →
      (total (HU.kids 0 g) fun j => j.length) = m' * (HU.kids 0 g).length) :
    G.Raises 0 ↔ HU.discordAt 0 < HU.concordAt 0 :=
  composesU.raises_iff_own (m := 2) pos equal sized exact_members (within_zero.1.trans within_zero.2.symm)

/-- **The size at the next step is needed for `Composes.transmits_iff`.** In the second listing
nothing is selected within the wholes, and the wholes, read by their totals, are not in balance
in transmission: offspring wholes of four, one and one. -/
theorem transmission_unlike :
    ¬ (HU.raisedAt 0 = HU.loweredAt 0 ↔
      concordWithin ((HU.family 0).map fun g => g) (G.offspringNumber 0) (G.amount 0) =
        discordWithin ((HU.family 0).map fun g => g) (G.offspringNumber 0) (G.amount 0)) :=
  fun same => absurd (same.mpr (within_zero.1.trans within_zero.2.symm)) (by decide)

/-- Read by the common value of their members, the wholes of the second listing transmit exactly
and their mean falls (from a half to a third) while the members' mean rises. -/
theorem wholes_fall :
    Exact (HV.family 0) (HV.kids 0) (HV.amount 0) (HV.amount 1) ∧
      HV.size 0 * HV.sum 1 < HV.size 1 * HV.sum 0 :=
  ⟨fun g mg j mj => match g, mg, j, mj with
      | _, .head _, _, .head _ => rfl
      | _, .tail _ (.head _), _, .head _ => rfl
      | _, .tail _ (.head _), _, .tail _ (.head _) => rfl,
    by decide⟩

/-- The first listing as a grouping: the first wholes named `0` and `1`, the offspring wholes
`10`, `14` and `11`. -/
def name (p : Nat) : Nat :=
  bif Nat.blt p 4 then p % 2 else bif p == 12 then 10 else bif p == 16 then 14 else
    bif p == 13 then 11 else p

/-- The parent whole of an offspring whole, by name. -/
def above (e : Nat) : Nat := bif e == 11 then 1 else 0

/-- The first members' wholes are listed. -/
theorem first : ∀ p, p ∈ G.first → name p ∈ [0, 1]
  | _, .head _ => .head _
  | _, .tail _ (.head _) => .head _
  | _, .tail _ (.tail _ (.head _)) => .tail _ (.head _)
  | _, .tail _ (.tail _ (.tail _ (.head _))) => .tail _ (.head _)

/-- An offspring's whole fixes its parent's whole. -/
theorem link : ∀ t p k, p ∈ G.family t → k ∈ G.kids t p → name p = above (name k)
  | 0, _, _, .head _, .head _ => rfl
  | 0, _, _, .head _, .tail _ (.head _) => rfl
  | 0, _, _, .tail _ (.head _), .head _ => rfl
  | 0, _, _, .tail _ (.head _), .tail _ (.head _) => rfl
  | 0, _, _, .tail _ (.tail _ (.head _)), .head _ => rfl
  | 0, _, _, .tail _ (.tail _ (.tail _ (.head _))), .head _ => rfl
  | _ + 1, _, _, _, mk => absurd mk ListTests.not_mem_nil

/-- **The grouping meets the premises of `composes_of_respecting`**, so the members' generations
are composed of the named wholes with the descent derived from the grouping; the derived wholes
of the next generation are `10`, `14` and `11`, and their own selection term at the first step is
that of the first listing (two against none). -/
theorem derived :
    Composes G (wholesOf G name [0, 1]) (fun t d => membersOf name d (G.family t)) ∧
      (wholesOf G name [0, 1]).family 1 = [10, 14, 11] ∧
      (wholesOf G name [0, 1]).concordAt 0 = 2 ∧ (wholesOf G name [0, 1]).discordAt 0 = 0 :=
  ⟨composes_of_respecting distinct_zero_one first fun t p p' k k' mp mp' mk mk' same =>
      (link t p k mp mk).trans ((congrArg above same).trans (link t p' k' mp' mk').symm),
    rfl, rfl, rfl⟩

end TwoListings

/-! ### Descent follows the wholes, the fitter leaves more wholes, and they are no unit -/

namespace Transported

/-- At the first step the member `0` leaves nothing, `1` four offspring, `3` and `5` one each;
later none. -/
def kids : Nat → Nat → List Nat
  | 0, p => bif p == 1 then [11, 13, 15, 17] else bif p == 3 then [31] else
      bif p == 5 then [51] else []
  | _ + 1, _ => []

/-- The members: only `0` carries the unit; offspring carry their parent's. -/
def G : Generations Nat := ⟨[0, 1, 3, 5], kids, fun _ p => carries p⟩

/-- The whole `[0, 1]` leaves two offspring wholes of two, `[3, 5]` one. -/
def brood : Nat → List Nat → List (List Nat)
  | 0, g => bif lead g == 0 then [[11, 13], [15, 17]] else
      bif lead g == 3 then [[31, 51]] else []
  | _ + 1, _ => []

/-- The wholes, read by their members' total. -/
def H : Generations (List Nat) := ⟨[[0, 1], [3, 5]], brood, fun _ g => total g carries⟩

/-- Transmission among the members is exact. -/
theorem exact_members : Exact (G.family 0) (G.kids 0) (G.amount 0) (G.amount 1)
  | _, .head _, _, mk => absurd mk ListTests.not_mem_nil
  | _, .tail _ (.head _), _, .head _ => rfl
  | _, .tail _ (.head _), _, .tail _ (.head _) => rfl
  | _, .tail _ (.head _), _, .tail _ (.tail _ (.head _)) => rfl
  | _, .tail _ (.head _), _, .tail _ (.tail _ (.tail _ (.head _))) => rfl
  | _, .tail _ (.tail _ (.head _)), _, .head _ => rfl
  | _, .tail _ (.tail _ (.tail _ (.head _))), _, .head _ => rfl

/-- Each whole's offspring wholes list its members' offspring. -/
theorem lists : ∀ t g, g ∈ H.family t →
    Relisted (whole ((H.kids t g).map fun h => h)) (g.flatMap (G.kids t))
  | 0, _, .head _ => Relisted.of_eq rfl
  | 0, _, .tail _ (.head _) => Relisted.of_eq rfl
  | t + 1, g, _ => fun F =>
    ((Reproduction.total_bind (G.kids (t + 1)) F g).trans (total_zero g)).symm

/-- Each whole's members belong to their generation. -/
theorem within : ∀ t g, g ∈ H.family t → ∀ p, p ∈ g → p ∈ G.family t
  | 0, _, .head _, _, .head _ => .head _
  | 0, _, .head _, _, .tail _ (.head _) => .tail _ (.head _)
  | 0, _, .tail _ (.head _), _, .head _ => .tail _ (.tail _ (.head _))
  | 0, _, .tail _ (.head _), _, .tail _ (.head _) => .tail _ (.tail _ (.tail _ (.head _)))
  | 1, _, .head _, _, .head _ => .head _
  | 1, _, .head _, _, .tail _ (.head _) => .tail _ (.head _)
  | 1, _, .tail _ (.head _), _, .head _ => .tail _ (.tail _ (.head _))
  | 1, _, .tail _ (.head _), _, .tail _ (.head _) => .tail _ (.tail _ (.tail _ (.head _)))
  | 1, _, .tail _ (.tail _ (.head _)), _, .head _ =>
    .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
  | 1, _, .tail _ (.tail _ (.head _)), _, .tail _ (.head _) =>
    .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  | t + 2, g, mg, _, _ => absurd ((congrArg (g ∈ ·)
      (flatMap_nil (f := H.kids (t + 1)) (fun _ => rfl) (H.family (t + 1)))).mp mg)
      ListTests.not_mem_nil

/-- The members' generations are composed of the wholes: descent follows them. -/
theorem composes : Composes G H fun _ g => g :=
  ⟨Relisted.of_eq rfl, lists, within, fun _ _ _ => rfl⟩

/-- The wholes have two members each, at the first step. -/
theorem equal : ∀ g, g ∈ H.family 0 → g.length = 2
  | _, .head _ => rfl
  | _, .tail _ (.head _) => rfl

/-- And the offspring wholes two each. -/
theorem equal_next : ∀ g, g ∈ H.family 1 → g.length = 2
  | _, .head _ => rfl
  | _, .tail _ (.head _) => rfl
  | _, .tail _ (.tail _ (.head _)) => rfl

/-- **The wholes' failure to transmit is the selection within them.** The witness meets every
premise of `Composes.transmits_iff`, and of `Composes.raises_iff_wholes`. -/
theorem transmission :
    ((H.loweredAt 0 < H.raisedAt 0 ↔
        discordWithin ((H.family 0).map fun g => g) (G.offspringNumber 0) (G.amount 0) <
          concordWithin ((H.family 0).map fun g => g) (G.offspringNumber 0) (G.amount 0)) ∧
      (H.raisedAt 0 = H.loweredAt 0 ↔
        concordWithin ((H.family 0).map fun g => g) (G.offspringNumber 0) (G.amount 0) =
          discordWithin ((H.family 0).map fun g => g) (G.offspringNumber 0) (G.amount 0))) ∧
      (G.Raises 0 ↔ H.Raises 0) :=
  ⟨composes.transmits_iff (m := 2) equal equal_next exact_members,
    composes.raises_iff_wholes (m := 2) equal equal_next⟩

/-- **Common transport does not alone make a unit.** Descent follows the wholes, all of one size,
with exact transmission among the members; the wholes differ in the amount and the whole with
more of it leaves more offspring wholes, so the wholes' own selection term is for it (one against
none). Within that whole the member without the amount leaves all the offspring (discordance
within four, concordance none), so the wholes do not pass on what they carried (lowered two,
raised none), and neither the members' mean nor the wholes' rises. -/
theorem no_unit :
    H.concordAt 0 = 1 ∧ H.discordAt 0 = 0 ∧
      concordWithin ((H.family 0).map fun g => g) (G.offspringNumber 0) (G.amount 0) = 0 ∧
      discordWithin ((H.family 0).map fun g => g) (G.offspringNumber 0) (G.amount 0) = 4 ∧
      H.raisedAt 0 = 0 ∧ H.loweredAt 0 = 2 ∧
      G.concordAt 0 = 0 ∧ G.discordAt 0 = 6 ∧ ¬ G.Raises 0 ∧ ¬ H.Raises 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩

/-- So where selection within is not spent the change of unit fails: the wholes' own selection
term is positive and the members' mean does not rise. -/
theorem not_own : ¬ (G.Raises 0 ↔ H.discordAt 0 < H.concordAt 0) :=
  fun same => absurd (same.mpr (by decide)) (by decide)

/-- Every brood has two members to an offspring whole. -/
theorem sized : ∀ g, g ∈ H.family 0 →
    (total (H.kids 0 g) fun j => j.length) = 2 * (H.kids 0 g).length
  | _, .head _ => rfl
  | _, .tail _ (.head _) => rfl

/-- Selection within being spent is the one premise of `Composes.raises_iff_own` that fails
here: every other premise holds, so with it the law would give the change of unit. -/
theorem within_unequal :
    concordWithin ((H.family 0).map fun g => g) (G.offspringNumber 0) (G.amount 0) ≠
      discordWithin ((H.family 0).map fun g => g) (G.offspringNumber 0) (G.amount 0) :=
  fun spent => not_own (composes.raises_iff_own (m := 2) (m' := 2) (by decide) equal sized
    exact_members spent)

end Transported

/-! ### One whole that grows: one size across the step is needed -/

namespace Growing

/-- At the first step the one member `0` leaves `10` and `11`; later none. -/
def kids : Nat → Nat → List Nat
  | 0, p => bif p == 0 then [10, 11] else []
  | _ + 1, _ => []

/-- The members, each carrying one unit. -/
def G : Generations Nat := ⟨[0], kids, fun _ _ => 1⟩

/-- The whole `[0]` leaves one offspring whole of two. -/
def brood : Nat → List Nat → List (List Nat)
  | 0, g => bif lead g == 0 then [[10, 11]] else []
  | _ + 1, _ => []

/-- The wholes, read by their members' total. -/
def H : Generations (List Nat) := ⟨[[0]], brood, fun _ g => total g fun _ => 1⟩

/-- Each whole's offspring wholes list its members' offspring. -/
theorem lists : ∀ t g, g ∈ H.family t →
    Relisted (whole ((H.kids t g).map fun h => h)) (g.flatMap (G.kids t))
  | 0, _, .head _ => Relisted.of_eq rfl
  | t + 1, g, _ => fun F =>
    ((Reproduction.total_bind (G.kids (t + 1)) F g).trans (total_zero g)).symm

/-- Each whole's members belong to their generation. -/
theorem within : ∀ t g, g ∈ H.family t → ∀ p, p ∈ g → p ∈ G.family t
  | 0, _, .head _, _, .head _ => .head _
  | 1, _, .head _, _, .head _ => .head _
  | 1, _, .head _, _, .tail _ (.head _) => .tail _ (.head _)
  | t + 2, g, mg, _, _ => absurd ((congrArg (g ∈ ·)
      (flatMap_nil (f := H.kids (t + 1)) (fun _ => rfl) (H.family (t + 1)))).mp mg)
      ListTests.not_mem_nil

/-- The members' generations are composed of the wholes. -/
theorem composes : Composes G H fun _ g => g :=
  ⟨Relisted.of_eq rfl, lists, within, fun _ _ _ => rfl⟩

/-- The first whole has one member. -/
theorem equal : ∀ g, g ∈ H.family 0 → g.length = 1
  | _, .head _ => rfl

/-- **One size across the step is needed for `Composes.raises_iff_wholes`.** Every other premise
holds (the composition, a common size at the first step), so one size at the next step would
give the law's equivalence; the offspring whole has two members, and the equivalence fails: the
members' mean is kept (one, then one) while the wholes' mean rises (one, then two). -/
theorem size_needed :
    ((∀ j, j ∈ H.family 1 → j.length = 1) → (G.Raises 0 ↔ H.Raises 0)) ∧
      ¬ (∀ j, j ∈ H.family 1 → j.length = 1) ∧ ¬ (G.Raises 0 ↔ H.Raises 0) :=
  ⟨fun equal' => composes.raises_iff_wholes (m := 1) equal equal',
    fun equal' => absurd (equal' [10, 11] (.head _)) (by decide),
    fun same => absurd (same.mpr (by decide)) (by decide)⟩

end Growing

/-! ### A zero mean brood size can give a positive selection term to empty successors -/

namespace EmptySuccessor

/-- Two parents, the first a carrier. Neither leaves member offspring. -/
def G : Generations Nat := ⟨[0, 1], fun _ _ => [], fun _ => carries⟩

/-- The two founding wholes are singletons. Every later member list is empty. -/
def members : Nat → Nat → List Nat
  | 0, i => [i]
  | _ + 1, _ => []

/-- Count one empty successor for the first whole and none for the second. -/
def H : Generations Nat :=
  ⟨[0, 1], fun t i => if t = 0 ∧ i = 0 then [0] else [],
    fun t i => total (members t i) (G.amount t)⟩

/-- The empty offspring lists satisfy the same relisting law as ordinary broods. -/
theorem composes : Composes G H members :=
  ⟨Relisted.of_eq rfl, fun t i _ F =>
      (whole_map_total (members (t + 1)) (H.kids t i) F).trans
        ((total_zero (H.kids t i)).trans
          (congrArg (total · F) (flatMap_nil (f := G.kids t) (fun _ => rfl) (members t i))).symm),
    fun t _ mi _ mp => match t with
      | 0 => (congrArg (· ∈ G.first) (ListTests.mem_singleton_iff.mp mp)).mpr mi
      | _ + 1 => absurd mp ListTests.not_mem_nil,
    fun _ _ _ => rfl⟩

/-- All other change-of-unit premises hold with brood mean zero. The members balance and the
wholes' own selection term is strictly positive. -/
theorem zero_size :
    (∀ i, i ∈ H.family 0 → (members 0 i).length = 1) ∧
    (∀ i, i ∈ H.family 0 →
      (total (H.kids 0 i) fun j => (members 1 j).length) = 0 * (H.kids 0 i).length) ∧
    Exact (G.family 0) (G.kids 0) (G.amount 0) (G.amount 1) ∧
    concordWithin ((H.family 0).map (members 0)) (G.offspringNumber 0) (G.amount 0) =
      discordWithin ((H.family 0).map (members 0)) (G.offspringNumber 0) (G.amount 0) ∧
    G.Balanced 0 ∧ ¬ G.Raises 0 ∧ H.discordAt 0 < H.concordAt 0 :=
  ⟨fun _ _ => rfl, fun i _ => (total_zero (H.kids 0 i)).trans (Nat.zero_mul _).symm,
    fun _ _ _ mk => absurd mk ListTests.not_mem_nil, rfl, rfl, by decide, by decide⟩

end EmptySuccessor

/-! ### Wholes that merge: the one condition of `composes_of_respecting` fails -/

namespace Merging

/-- Two first members, each leaving one offspring; later none. -/
def kids : Nat → Nat → List Nat
  | 0, p => bif p == 0 then [10] else bif p == 1 then [11] else []
  | _ + 1, _ => []

/-- The members, read by an amount that is nothing everywhere. -/
def G : Generations Nat := ⟨[0, 1], kids, fun _ _ => 0⟩

/-- Each first member is its own whole; both offspring are grouped into one whole. -/
def q (p : Nat) : Nat := bif p == 0 then 0 else bif p == 1 then 1 else 5

/-- The first members' wholes are listed. -/
theorem first : ∀ p, p ∈ G.first → q p ∈ [0, 1]
  | _, .head _ => .head _
  | _, .tail _ (.head _) => .tail _ (.head _)

/-- **An offspring whole with two parent wholes is outside the model.** The first wholes are
listed without repeats and hold the first members' wholes, and the offspring of two wholes are
grouped into one whole: descent does not respect the grouping, and so, by
`respects_of_composes`, the members' generations are not composed of the wholes with the derived
descent. -/
theorem not_composed :
    Distinct ([0, 1] : List Nat) ∧ (∀ p, p ∈ G.first → q p ∈ [0, 1]) ∧
      (¬ ∀ t p p' k k', p ∈ G.family t → p' ∈ G.family t →
        k ∈ G.kids t p → k' ∈ G.kids t p' → q k = q k' → q p = q p') ∧
      ¬ Composes G (wholesOf G q [0, 1]) fun t d => membersOf q d (G.family t) :=
  have broken : ¬ ∀ t p p' k k', p ∈ G.family t → p' ∈ G.family t →
      k ∈ G.kids t p → k' ∈ G.kids t p' → q k = q k' → q p = q p' :=
    fun respects => absurd (respects 0 0 1 10 11 (.head _) (.tail _ (.head _)) (.head _)
      (.head _) rfl) (by decide)
  ⟨distinct_zero_one, first, broken,
    fun composes => broken (respects_of_composes first composes)⟩

end Merging

end UnitsOfSelection

end Becoming
