import Dao.Core.Structure.Renewal

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# When a thing and its surroundings make each other

Parts wear out and stocks are used up, as in `Renewal`. Now put each kind of part and each stock on
one of two sides, in any way: say a thing and its surroundings. An act makes something of a side if
it forms a lasting part there, or leaves more of some stock there than it took, counting what the
parts it forms bring in. For one side, an act draws on the other if it takes more of some stock
there than it makes good without the help of parts from there, or if it forms a part there that
brings something in here. All this is reckoned act by act and stock by stock. Done at some moment,
it leans on the other side if it draws on it, or if only parts from there hold it up. Acts of a
chosen sort can go on alone on a side (`Alone`) if one of them belongs to a group that renews
itself, none of whose acts draws on the other side, and whose acts are free or held up by parts of
this side that the group forms. A few makings out of what is in store are not that.

**Main theorem.** `needsOtherIff`: acts of a chosen sort that make something of a side cannot go on
alone exactly when, in every history in which they are done again and again, the side is again and
again made by acts that lean on the other. The leaning acts need not be of the chosen sort.

**Main theorem.** `theOtherIsMade`: if they cannot go on alone, then whenever they are done again
and again, something of the other side is made again and again. `eachMakesTheOther`: if neither side
can go on being made alone, then in every history, whenever one side is made again and again, both
are, each by acts that lean on the other.

**Main theorem.** `cutOffStops`: if such acts cannot go on alone and from some moment on no act
makes anything of the other side, they are not done again and again, with breaks or without.
`cutOffEnds`: if lasting parts of a chosen sort on one side cannot go on being formed alone, there
are finitely many acts and each takes something, then for every state some number of turns bounds
how long there can be such a part at every moment from that state on while no act makes anything of
the other side, whatever else is done.

Making each other is not needed for going on: in the meadow with wild flowers, flowers and nectar
can go on alone (`wildFlowersAlone`), and bees and flowers together can still go on
(`meadowGoesOn`). Nor is it enough that each leans on the other, since the two together must also
bring in what they use: where flowers need a bee and bring back only what raising them took, each
side is still made only by acts that lean on the other, bees out of what nectar there is and flowers
beside a bee, and neither lasts (`meadowEnds`). Going on by making each other is unavoidable exactly
where neither side can go on being made alone.

**Assumes.** What `Renewal` assumes: finitely many kinds and stocks, each kind listed once, stocks
that do not fade, more never hurts, any number of acts in one turn; and that it is settled which
acts are free, which kinds support which acts and, for `cutOffEnds`, which kinds are of the chosen
sort.

**Does not show.** That the two need each other: this is put in, by writing what each act takes and
gives and what holds it up. What is shown is that no order or timing of the acts gets round it. What
pays for the two together: a flower brings in nectar that is taken from nothing on the list, and
that this keeps up is assumed. That a thing owes nothing to what is not counted: what one act takes
from a stock there and itself gives back, such as a stone it borrows, is not counted as leaning,
though the stone has to be there. A part there that alone holds an act up is counted, though it is
not used up, so the ground counts if it is written as such a part and nothing else holds the act up.
Supporters are alternatives, any one is enough: that an act needs both a bee and the ground has to
be written with the ground as a stock which the act takes and which is brought again. Since the
reckoning is act by act, a stone that one act takes and another puts back is drawn on by the first
and made by the second, and one stone passed to and fro makes each side lean on the other. What of
the surroundings is not known: every need has to be on the list, and one left out makes going on
look easier than it is. Another who chooses: one choice sets the acts of both sides. That what can
go on alone would go on if cut off: an act of this side that leaves something on the other makes
something there, and is itself ruled out where nothing is made of the other side. That all of a side
can do without the other: `Alone` asks for one group with one act of the chosen sort. Moss that
needs nobody makes the flowers' side one that can go on being made alone, though flowers still need
bees; asked of the forming of flowers, the answer is theirs. How to find out whether a side can go
on alone; and where nothing can go on, no side can, so that the theorems hold for want of a case.
Where the flowers are not wild, `meadowGoesOn` is a case (`beesNotAlone`, `flowersNotAlone`), though
a plain one: with the nectar on the flowers' side, each act that makes something of a side leans on
the other whenever it can be done. With the nectar on the bees' side, raising a bee does not lean,
and what leans is the raising of flowers. An act that forms a part of the other side which brings
something in here counts as leaning even if the group could do without what it brings. Two unrelated
makings written down as one act look the same as one, so what is one act has to be found out too.
Where to cut: every cut has its own answer. What makes one side a self, how two such sides first
met, or that either will change in order to go on. This is `Renewal` with a line drawn through it;
that some partners cannot do without each other and others can is an old distinction in the study of
living things, and no novelty is claimed.
-/

namespace Dao.Core.Structure.MutualMaking

open Dao.Core.Structure.GoingOn
open Dao.Core.Structure.Upkeep hiding total
open Dao.Core.Structure.Upkeep.World
open Dao.Core.Structure.Renewal
open Dao.Core.Kernel.Arithmetic

universe u v w

variable {Kind : Type u} {Stock : Type v} {P : Type w}

/-! ## 1. Two sides -/

/-- Each kind of part and each stock is put on one of two sides. -/
structure Cut (Kind : Type u) (Stock : Type v) where
  part : Kind → Bool
  stock : Stock → Bool

variable (M : Make Kind Stock P) (kinds : List Kind) (cut : Cut Kind Stock)

/-- The act makes something of the side `z`: a part that lasts at least a turn, or, on balance, more
of some stock, counting what the parts it forms bring in. What an act takes and itself hands back is
not made; what it hands back after another act took it is. -/
def Makes (z : Bool) (p : P) : Prop :=
  Forms M (fun k => cut.part k = z) p ∨ ∃ s, cut.stock s = z ∧ M.takes p s < yields M kinds s p

/-- What the act yields of a stock, leaving out what parts of the other side bring in. -/
def ownYields (z : Bool) (s : Stock) (p : P) : Nat :=
  M.gives p s + total kinds (fun k =>
    if cut.part k = z then M.forms p k * (M.brings k s * M.span k) else 0)

/-- For the side `z` the act draws on the other side: it uses up some stock there that is not made
good without parts from there, or it forms a part there that brings something in here. -/
def Draws (z : Bool) (p : P) : Prop :=
  (∃ s, cut.stock s = (!z) ∧ ownYields M kinds cut z s p < M.takes p s) ∨
    ∃ k s, (cut.part k = (!z) ∧ cut.stock s = z) ∧ 0 < M.forms p k * (M.brings k s * M.span k)

/-- Done here, the act of the side `z` leans on the other side: it draws on it, or it is held up
only by parts from there. -/
def Leans (z : Bool) (p : P) (m : Item Kind Stock → Nat) : Prop :=
  Draws M kinds cut z p ∨
    (¬ M.free p ∧ ∀ j n, M.supports j p → 0 < m (.part j (n + 1)) → cut.part j = !z)

/-- A group that renews itself, none of whose acts draws on the other side, and whose acts are free
or held up by parts of their own side that the group forms. -/
def RenewsAlone (z : Bool) (group : List P) : Prop :=
  (∀ p, p ∈ group → ¬ Draws M kinds cut z p ∧ (M.free p ∨
    ∃ q j, q ∈ group ∧ 0 < M.forms q j ∧ M.supports j p ∧ 2 ≤ M.span j ∧ cut.part j = z)) ∧
  ∀ s, total group (fun p => M.takes p s) ≤ total group (yields M kinds s)

/-- Acts of a chosen sort can go on alone on the side `z`: some group that renews itself alone has
one. -/
def Alone (z : Bool) (sort : P → Prop) : Prop :=
  ∃ group, RenewsAlone M kinds cut z group ∧ ∃ p, p ∈ group ∧ sort p

variable {M kinds cut} {N : Nat}

theorem RenewsAlone.renews {z : Bool} {group : List P} (h : RenewsAlone M kinds cut z group) :
    Renews M kinds group :=
  ⟨fun p hp => (h.1 p hp).2.imp id (fun ⟨q, j, hq, f, sup, two, _⟩ => ⟨q, j, hq, f, sup, two⟩), h.2⟩

theorem sideOr (z b : Bool) : b = z ∨ b = !z := by
  cases b <;> cases z <;> first | exact Or.inl rfl | exact Or.inr rfl

theorem notBothSides {z b : Bool} (h : b = z) (k : b = !z) : False := by
  cases b <;> cases z <;> first | exact Bool.noConfusion h | exact Bool.noConfusion k

theorem andOr {a b : Prop} (ha : a ∨ ¬ a) (hb : b ∨ ¬ b) : (a ∧ b) ∨ ¬ (a ∧ b) :=
  ha.elim (fun h => hb.elim (fun k => Or.inl ⟨h, k⟩) (fun k => Or.inr (fun c => k c.2)))
    (fun h => Or.inr (fun c => h c.1))

theorem boolOr (a b : Bool) : a = b ∨ ¬ a = b :=
  match decEq a b with
  | isTrue h => Or.inl h
  | isFalse h => Or.inr h

theorem ltOr (a b : Nat) : a < b ∨ ¬ a < b :=
  match Nat.decLt a b with
  | isTrue h => Or.inl h
  | isFalse h => Or.inr h

theorem someOr {A : Type w} {K : A → Prop} (dec : ∀ a, K a ∨ ¬ K a) : ∀ l : List A,
    (∃ a, a ∈ l ∧ K a) ∨ ∀ a, a ∈ l → ¬ K a
  | [] => Or.inr (fun _ h => nomatch h)
  | a :: l => (dec a).elim (fun h => Or.inl ⟨a, .head _, h⟩) (fun h => (someOr dec l).elim
      (fun ⟨b, hb, k⟩ => Or.inl ⟨b, .tail _ hb, k⟩) (fun none => Or.inr (fun b hb => by
        cases hb with
        | head => exact h
        | tail _ hb => exact none b hb)))

/-- Where a list on the whole gives back what it takes and one of it does not, another gives more
than it takes. -/
theorem madeGood {A : Type w} {t g : A → Nat} {l : List A} {a : A} (pays : total l t ≤ total l g)
    (ha : a ∈ l) (short : g a < t a) : ∃ b, b ∈ l ∧ t b < g b :=
  (someOr (fun b => ltOr (t b) (g b)) l).elim id (fun none => absurd (Nat.lt_of_lt_of_le
    (totalLtOfMem ha short (fun b hb => Nat.le_of_not_lt (none b hb))) pays) (Nat.lt_irrefl _))

theorem makesOr {stocks : List Stock} (hs : ∀ s, s ∈ stocks) (hk : ∀ k, k ∈ kinds) (z : Bool)
    (p : P) : Makes M kinds cut z p ∨ ¬ Makes M kinds cut z p :=
  orOr ((findOr (fun k => andOr (boolOr (cut.part k) z) (andOr (posOr (M.forms p k))
      (posOr (M.span k)))) kinds).elim Or.inl (fun none => Or.inr (fun ⟨k, h⟩ => none k (hk k) h)))
    ((findOr (fun s => andOr (boolOr (cut.stock s) z) (ltOr _ _)) stocks).elim
      Or.inl (fun none => Or.inr (fun ⟨s, h⟩ => none s (hs s) h)))

theorem drawsOr {stocks : List Stock} (hs : ∀ s, s ∈ stocks) (hk : ∀ k, k ∈ kinds) (z : Bool)
    (p : P) : Draws M kinds cut z p ∨ ¬ Draws M kinds cut z p :=
  orOr ((findOr (fun s => andOr (boolOr (cut.stock s) (!z)) (ltOr _ _)) stocks).elim
      Or.inl (fun none => Or.inr (fun ⟨s, h⟩ => none s (hs s) h)))
    ((findOr (fun k => (findOr (fun s => andOr (andOr (boolOr (cut.part k) (!z))
      (boolOr (cut.stock s) z)) (posOr (M.forms p k * (M.brings k s * M.span k)))) stocks).elim
        Or.inl (fun none => Or.inr (fun ⟨s, h⟩ => none s (hs s) h))) kinds).elim Or.inl
      (fun none => Or.inr (fun ⟨k, h⟩ => none k (hk k) h)))

theorem ownLe (z : Bool) (s : Stock) (p : P) :
    ownYields M kinds cut z s p ≤ yields M kinds s p :=
  Nat.add_le_add_left (totalLe kinds (fun k _ => by
    cases boolOr (cut.part k) z with
    | inl e => rw [if_pos e]; exact Nat.le_refl _
    | inr no => rw [if_neg no]; exact Nat.zero_le _)) _

/-- What makes the difference is a part of the other side. -/
theorem ownShort {z : Bool} {s : Stock} {p : P}
    (short : ownYields M kinds cut z s p < yields M kinds s p) :
    ∃ k, cut.part k = (!z) ∧ 0 < M.forms p k * (M.brings k s * M.span k) := by
  cases someOr (fun k => ltOr (if cut.part k = z then M.forms p k * (M.brings k s * M.span k)
      else 0) (M.forms p k * (M.brings k s * M.span k))) kinds with
  | inr none =>
      exact absurd (Nat.lt_of_lt_of_le short (Nat.add_le_add_left (totalLe kinds (fun k hk =>
        Nat.le_of_not_lt (none k hk))) _)) (Nat.lt_irrefl _)
  | inl found =>
      obtain ⟨k, _, less⟩ := found
      cases sideOr z (cut.part k) with
      | inl e => rw [if_pos e] at less; exact absurd less (Nat.lt_irrefl _)
      | inr e => exact ⟨k, e, Nat.lt_of_le_of_lt (Nat.zero_le _) less⟩

theorem usesNone {z : Bool} {p : P} (no : ¬ Draws M kinds cut z p) {s : Stock}
    (e : cut.stock s = !z) : M.takes p s ≤ yields M kinds s p :=
  Nat.le_trans (Nat.le_of_not_lt (fun short => no (Or.inl ⟨s, e, short⟩))) (ownLe z s p)

/-- At a state where it can be done, an act leans on the other side or stands on its own. -/
theorem standsOrLeans {stocks : List Stock} (hs : ∀ s, s ∈ stocks) (hk : ∀ k, k ∈ kinds)
    (knownFree : ∀ p, M.free p ∨ ¬ M.free p) (known : ∀ j p, M.supports j p ∨ ¬ M.supports j p)
    (z : Bool) (p : P) {m : Item Kind Stock → Nat} (b : Bounded N m) :
    (¬ Draws M kinds cut z p ∧ (M.free p ∨
      ∃ j n, (cut.part j = z ∧ M.supports j p) ∧ 0 < m (.part j (n + 1)))) ∨
    Leans M kinds cut z p m := by
  cases drawsOr (M := M) (cut := cut) hs hk z p with
  | inl draws => exact Or.inr (Or.inl draws)
  | inr own =>
      cases orOr (knownFree p) (partOr hk (Q := fun j => cut.part j = z ∧ M.supports j p)
        (fun j => andOr (boolOr _ _) (known j p)) 1 b) with
      | inl h => exact Or.inl ⟨own, h⟩
      | inr no =>
          exact Or.inr (Or.inr ⟨fun f => no (Or.inl f), fun j n sup there =>
            (sideOr z (cut.part j)).elim (fun e => absurd (Or.inr ⟨j, n, ⟨e, sup⟩, there⟩) no) id⟩)

/-! ## 2. Setting aside what leans on the other side -/

/-- Put aside each act of the list that has the second mark. Either one of those makes something of
the side, or the rest keep every act that makes something of it, and are no worse off on balance. -/
theorem setAside {E F G : P → Prop} (dec : ∀ p, G p ∨ ¬ G p) {side : Stock → Prop}
    {t g : Stock → P → Nat} (adds : ∀ s, side s → ∀ p, ¬ G p → g s p ≤ t s p) : ∀ {l : List P},
    (∀ p, p ∈ l → E p ∨ F p) →
    (∃ q, q ∈ l ∧ G q ∧ F q) ∨ ∃ B, (∀ q, q ∈ B → q ∈ l ∧ E q) ∧ (∀ q, q ∈ l → G q → q ∈ B) ∧
      ∀ s, side s → total B (t s) + total l (g s) ≤ total l (t s) + total B (g s)
  | [], _ => Or.inr ⟨[], (fun _ h => nomatch h), (fun _ h => nomatch h),
      (fun _ _ => Nat.le_refl _)⟩
  | p :: l, h => by
      cases setAside dec (t := t) adds (fun q hq => h q (.tail _ hq)) with
      | inl found => obtain ⟨q, hq, r⟩ := found; exact Or.inl ⟨q, .tail _ hq, r⟩
      | inr rest =>
          obtain ⟨B, inl, all, sums⟩ := rest
          cases h p (.head _) with
          | inl e =>
              refine Or.inr ⟨p :: B, fun q hq => ?_, fun q hq k => ?_, fun s hs => ?_⟩
              · cases hq with
                | head => exact ⟨.head _, e⟩
                | tail _ hq => exact ⟨.tail _ (inl q hq).1, (inl q hq).2⟩
              · cases hq with
                | head => exact .head _
                | tail _ hq => exact .tail _ (all q hq k)
              · show t s p + total B (t s) + (g s p + total l (g s)) ≤
                  t s p + total l (t s) + (g s p + total B (g s))
                rw [Nat.add_add_add_comm, Nat.add_add_add_comm (t s p) (total l (t s))]
                exact Nat.add_le_add_left (sums s hs) _
          | inr f =>
              cases dec p with
              | inl k => exact Or.inl ⟨p, .head _, k, f⟩
              | inr no =>
                  refine Or.inr ⟨B, fun q hq => ⟨.tail _ (inl q hq).1, (inl q hq).2⟩,
                    fun q hq k => ?_, fun s hs => ?_⟩
                  · cases hq with
                    | head => exact absurd k no
                    | tail _ hq => exact all q hq k
                  · show total B (t s) + (g s p + total l (g s)) ≤
                      t s p + total l (t s) + total B (g s)
                    rw [Nat.add_left_comm, Nat.add_assoc]
                    exact Nat.add_le_add (adds s hs p no) (sums s hs)

/-- In a round, either some act that makes something of the side `z` leans on the other side when it
is done, or the acts that make anything of the side belong to a group that renews itself alone. -/
theorem leansOrAlone {stocks : List Stock} (hs : ∀ s, s ∈ stocks) (hk : ∀ k, k ∈ kinds)
    (fits : ∀ k, M.span k ≤ N + 1)
    (knownFree : ∀ p, M.free p ∨ ¬ M.free p) (known : ∀ j p, M.supports j p ∨ ¬ M.supports j p)
    (z : Bool) {a : List P} {ls : List (List P)} {m : Item Kind Stock → Nat} (b : Bounded N m)
    (r : (turns M kinds N).Round a ls m) :
    (∃ q l s, q ∈ l ∧ l ∈ a :: ls ∧ Makes M kinds cut z q ∧ Leans M kinds cut z q s ∧ Bounded N s ∧
      (turns M kinds N).can l s ∧
      ∀ K : List P → (Item Kind Stock → Nat) → Prop, K l s →
        (forming M kinds N).During K (a :: ls) m) ∨
    ∃ B, RenewsAlone M kinds cut z B ∧ ∀ q, q ∈ acts (a :: ls) → Makes M kinds cut z q → q ∈ B := by
  have g := turnsGoes r.1
  have back := r.2
  rw [turnsRun] at back
  have pays := (roundRenews fits b r).2
  cases setAside (l := acts (a :: ls)) (makesOr (M := M) (cut := cut) hs hk z)
    (side := fun s => cut.stock s = z) (t := fun s p => M.takes p s) (g := yields M kinds)
    (E := fun p => ∃ l s, Bounded N s ∧ (¬ Draws M kinds cut z p ∧ (M.free p ∨
      ∃ j n, (cut.part j = z ∧ M.supports j p) ∧ 0 < s (.part j (n + 1)))) ∧
      ∀ K : List P → (Item Kind Stock → Nat) → Prop, K l s →
        (forming M kinds N).During K (a :: ls) m)
    (F := fun q => ∃ l s, q ∈ l ∧ l ∈ a :: ls ∧ Leans M kinds cut z q s ∧ Bounded N s ∧
      (turns M kinds N).can l s ∧ ∀ K : List P → (Item Kind Stock → Nat) → Prop, K l s →
        (forming M kinds N).During K (a :: ls) m)
    (fun s e p no => Nat.le_of_not_lt (fun more => no (Or.inr ⟨s, e, more⟩)))
    (fun p hp => by
      obtain ⟨l, hl, hpl⟩ := ofActs hp
      obtain ⟨s, bs, can, here⟩ := doneAt fits b hl r.1
      exact (standsOrLeans hs hk knownFree known z p bs).imp (fun h => ⟨l, s, bs, h, here⟩)
        (fun h => ⟨l, s, hpl, hl, h, bs, can, here⟩)) with
  | inl found =>
      obtain ⟨q, _, k, l, s, hq, hl, lean, rest⟩ := found
      exact Or.inl ⟨q, l, s, hq, hl, k, lean, rest⟩
  | inr rest =>
      obtain ⟨B, own, all, sums⟩ := rest
      refine Or.inr ⟨B, ⟨fun p hp => ?_, fun s => ?_⟩, all⟩
      · obtain ⟨_, l, s, bs, ⟨draws, held⟩, here⟩ := own p hp
        refine ⟨draws, held.imp id (fun ⟨j, n, ⟨e, sup⟩, there⟩ => ?_)⟩
        obtain ⟨q, hq, f, n', hn, pos⟩ := formedAgain g back bs here (w := fun n => n)
          (fun n => Nat.lt_succ_self n) (Nat.succ_pos n) there
        have two : 2 ≤ M.span j := by rw [← hn]; exact Nat.succ_le_succ pos
        exact ⟨q, j, all q hq (Or.inl ⟨j, e, f, Nat.le_of_succ_le two⟩), f, sup, two, e⟩
      · cases sideOr z (cut.stock s) with
        | inl e =>
            refine leOfAddLeAddLeft (k := total (acts (a :: ls)) (yields M kinds s)) ?_
            rw [Nat.add_comm]
            exact Nat.le_trans (sums s e) (Nat.add_le_add_right (pays s) _)
        | inr e => exact totalLe B (fun p hp => by
            obtain ⟨_, _, _, _, h, _⟩ := own p hp
            exact usesNone h.1 e)

/-! ## 3. Each holds up the other -/

theorem momentOf {K : List P → (Item Kind Stock → Nat) → Prop} {m : Item Kind Stock → Nat}
    {does : Nat → List P} : ∀ {n i : Nat}, (forming M kinds N).During K (Doing.stretch does i n)
      ((turns M kinds N).state m does i) →
        ∃ t, i ≤ t ∧ K (does t) ((turns M kinds N).state m does t)
  | _ + 1, i, h => h.elim (fun k => ⟨i, Nat.le_refl _, k⟩) (fun k => by
      obtain ⟨t, ht, r⟩ := momentOf (i := i + 1) k
      exact ⟨t, Nat.le_of_succ_le ht, r⟩)

section

variable {stocks : List Stock} (hs : ∀ s, s ∈ stocks) (hk : ∀ k, k ∈ kinds)
  (fits : ∀ k, M.span k ≤ N + 1) (knownFree : ∀ p, M.free p ∨ ¬ M.free p)
  (known : ∀ j p, M.supports j p ∨ ¬ M.supports j p)

include hs hk fits knownFree known

/-- Take acts of a chosen sort, each of which makes something of the side `z`. No group of that side
alone can go on doing them exactly when, in every history in which they are done again and again,
the side is again and again made by acts that lean on the other. -/
theorem needsOtherIff (z : Bool) {sort : P → Prop} (ofSide : ∀ p, sort p → Makes M kinds cut z p) :
    (∀ m does, Bounded N m → (turns M kinds N).Endless m does →
      Doing.Again (fun l => ∃ p, p ∈ l ∧ sort p) does → ∀ i, ∃ t, i ≤ t ∧ ∃ q, q ∈ does t ∧
        Makes M kinds cut z q ∧ Leans M kinds cut z q ((turns M kinds N).state m does t)) ↔
    ¬ Alone M kinds cut z sort := by
  constructor
  · intro always ⟨group, alone, p, hp, sp⟩
    obtain ⟨t, _, q, hq, _, lean⟩ := always _ _ (standingBounded fits group)
      (renewsEndless fits alone.renews) (fun i => ⟨i, Nat.le_refl _, p, by
        rw [overOne]; exact hp, sp⟩) 0
    rw [overOne] at hq
    cases lean with
    | inl draws => exact (alone.1 q hq).1 draws
    | inr held =>
        exact (alone.1 q hq).2.elim held.1 (fun ⟨x, j, hx, f, sup, two, e⟩ =>
          notBothSides e (held.2 j 0 sup (Nat.lt_of_lt_of_le (standingThere hx f two)
            (renewsHolds fits alone.renews t _))))
  · intro no m does b e again i
    have ins := (turns M kinds N).staysInside b (fun l s _ _ => staysBounded fits l s) e
    obtain ⟨i', k, hi, r, d⟩ := (turns M kinds N).lateRound e ins (boundedRises hs hk)
      [fun l => ∃ p, p ∈ l ∧ sort p] (fun t ht => by
        cases ht with
        | head => exact again
        | tail _ h => exact nomatch h) i
    obtain ⟨l, hl, p, hp, sp⟩ := d _ (.head _)
    cases leansOrAlone (cut := cut) hs hk fits knownFree known z (ins i') r with
    | inr alone =>
        obtain ⟨B, h, all⟩ := alone
        exact absurd ⟨B, h, p, all p (memActs hp hl) (ofSide p sp), sp⟩ no
    | inl found =>
        obtain ⟨q, l, s, hq, _, k', lean, _, _, here⟩ := found
        obtain ⟨t, ht, x, hx, r⟩ := momentOf (n := k + 1) (here (fun l s => ∃ q, q ∈ l ∧
          Makes M kinds cut z q ∧ Leans M kinds cut z q s) ⟨q, hq, k', lean⟩)
        exact ⟨t, Nat.le_trans hi ht, x, hx, r⟩

/-- What cannot go on alone goes on only while the other side is made too. Take acts of a chosen
sort, each of which makes something of the side `z`. If they cannot go on alone, then whenever they
are done again and again, something of the other side is made again and again. -/
theorem theOtherIsMade {z : Bool} {sort : P → Prop} (ofSide : ∀ p, sort p → Makes M kinds cut z p)
    (not : ¬ Alone M kinds cut z sort)
    {m : Item Kind Stock → Nat} {does : Nat → List P} (b : Bounded N m)
    (e : (turns M kinds N).Endless m does)
    (again : Doing.Again (fun l => ∃ p, p ∈ l ∧ sort p) does) :
    Doing.Again (fun l => ∃ p, p ∈ l ∧ Makes M kinds cut (!z) p) does := by
  intro i
  have ins := (turns M kinds N).staysInside b (fun l s _ _ => staysBounded fits l s) e
  obtain ⟨i', k, hi, r, d⟩ := (turns M kinds N).lateRound e ins (boundedRises hs hk)
    [fun l => ∃ p, p ∈ l ∧ sort p] (fun t ht => by
      cases ht with
      | head => exact again
      | tail _ h => exact nomatch h) i
  obtain ⟨l, hl, p, hp, sp⟩ := d _ (.head _)
  have g := turnsGoes r.1
  have back := r.2
  rw [turnsRun] at back
  have made : ∃ q, q ∈ acts (does i' :: Doing.stretch does (i' + 1) k) ∧
      Makes M kinds cut (!z) q := by
    cases leansOrAlone (cut := cut) hs hk fits knownFree known z (ins i') r with
    | inr alone =>
        obtain ⟨B, h, all⟩ := alone
        exact absurd ⟨B, h, p, all p (memActs hp hl) (ofSide p sp), sp⟩ not
    | inl found =>
        obtain ⟨q, l, s, hq, hl, _, lean, bs, can, here⟩ := found
        cases lean with
        | inr held =>
            cases can.1 q hq with
            | inl free => exact absurd free held.1
            | inr sup =>
                obtain ⟨j, n, sup, there⟩ := sup
                obtain ⟨x, hx, f, _, hn, _⟩ := formedAgain g back bs here (w := fun n => n)
                  (fun n => Nat.lt_succ_self n) (Nat.succ_pos n) there
                exact ⟨x, hx, Or.inl ⟨j, held.2 j n sup there, f, by
                  rw [← hn]; exact Nat.succ_pos _⟩⟩
        | inl draws =>
            cases draws with
            | inr way =>
                obtain ⟨j, _, ⟨e, _⟩, pos⟩ := way
                exact ⟨q, memActs hq hl, Or.inl ⟨j, e, (bothPos pos).1,
                  (bothPos (bothPos pos).2).2⟩⟩
            | inl uses =>
                obtain ⟨x, ex, short⟩ := uses
                cases ltOr (yields M kinds x q) (M.takes q x) with
                | inl less =>
                    obtain ⟨p, hp, more⟩ := madeGood ((roundRenews fits (ins i') r).2 x)
                      (memActs hq hl) less
                    exact ⟨p, hp, Or.inr ⟨x, ex, more⟩⟩
                | inr no =>
                    obtain ⟨j, e, pos⟩ := ownShort (Nat.lt_of_lt_of_le short (Nat.le_of_not_lt no))
                    exact ⟨q, memActs hq hl, Or.inl ⟨j, e, (bothPos pos).1,
                      (bothPos (bothPos pos).2).2⟩⟩
  obtain ⟨q, hq, h⟩ := made
  obtain ⟨l, hl, hql⟩ := ofActs hq
  obtain ⟨t, ht, el⟩ := Doing.ofStretch (n := k + 1) (i := i') does hl
  exact ⟨t, Nat.le_trans hi ht, q, by rw [el]; exact hql, h⟩

/-- Each makes the other. If neither side can go on being made alone, then in every history,
whenever one side is made again and again, both are, each by acts that lean on the other. -/
theorem eachMakesTheOther (neither : ∀ z, ¬ Alone M kinds cut z (Makes M kinds cut z))
    {m : Item Kind Stock → Nat} {does : Nat → List P} (b : Bounded N m)
    (e : (turns M kinds N).Endless m does) {z : Bool}
    (again : Doing.Again (fun l => ∃ p, p ∈ l ∧ Makes M kinds cut z p) does) (y : Bool) (i : Nat) :
    ∃ t, i ≤ t ∧ ∃ q, q ∈ does t ∧ Makes M kinds cut y q ∧
      Leans M kinds cut y q ((turns M kinds N).state m does t) := by
  refine (needsOtherIff hs hk fits knownFree known y (fun _ h => h)).2 (neither y) m does b e ?_ i
  cases sideOr z y with
  | inl h => rw [h]; exact again
  | inr h =>
      rw [h]
      exact theOtherIsMade hs hk fits knownFree known (fun _ h => h) (neither z) b e again

/-- Cut it off and it stops, with breaks or without. If acts of a chosen sort cannot go on alone on
their side, and from some moment on no act makes anything of the other side, they are not done again
and again. -/
theorem cutOffStops {z : Bool} {sort : P → Prop} (ofSide : ∀ p, sort p → Makes M kinds cut z p)
    (not : ¬ Alone M kinds cut z sort)
    {m : Item Kind Stock → Nat} {does : Nat → List P} (b : Bounded N m)
    (e : (turns M kinds N).Endless m does) {i : Nat}
    (none : ∀ t, i ≤ t → ∀ p, p ∈ does t → ¬ Makes M kinds cut (!z) p) :
    ¬ Doing.Again (fun l => ∃ p, p ∈ l ∧ sort p) does := fun again => by
  obtain ⟨t, ht, p, hp, h⟩ := theOtherIsMade hs hk fits knownFree known ofSide not b e again i
  exact none t ht p hp h

/-- And there is a date. If lasting parts of a chosen sort, all on one side, cannot go on being
formed alone, there are finitely many acts and each takes something, then for every state there is a
number of turns such that, while no act makes anything of the other side, no course has such a part
there from that state on, turn after turn, for longer. -/
theorem cutOffEnds {ps : List P} (every : ∀ p, p ∈ ps) (dear : ∀ p, ∃ s, 0 < M.takes p s) {z : Bool}
    {sort : Kind → Prop} (knownSort : ∀ k, sort k ∨ ¬ sort k)
    (ofSide : ∀ k, sort k → cut.part k = z)
    (not : ¬ Alone M kinds cut z (Forms M sort))
    {m : Item Kind Stock → Nat} (b : Bounded N m) :
    ∃ n, ∀ ls, (kept M kinds N sort).Goes ls m →
      (∀ p, p ∈ acts ls → ¬ Makes M kinds cut (!z) p) → ls.length ≤ n := by
  let still := (kept M kinds N sort).only
    (fun l _ => ∀ p, p ∈ l → ¬ Makes M kinds cut (!z) p) (fun _ h => h)
  have same : ∀ (does : Nat → List P) t, still.state m does t =
      (kept M kinds N sort).state m does t := fun does t => by
    induction t with
    | zero => rfl
    | succ t ih =>
        show (forming M kinds N).doing.after _ _ = (forming M kinds N).doing.after _ _
        rw [ih]
  obtain ⟨n, hn⟩ := still.hasADate b (fun l s _ _ => staysBounded fits l s) (boundedRises hs hk)
    (fun l s bs => by
      cases allOr (fun p => (makesOr (M := M) (cut := cut) hs hk (!z) p).elim
        (fun h => Or.inr (fun no => no h)) Or.inl) l with
      | inr no => exact Or.inr (fun can => no can.1)
      | inl none =>
          exact (keptOr hs hk knownFree known knownSort l bs).imp
            (fun can => ⟨none, can⟩) (fun no can => no can.2))
    (fun s _ => ⟨listsUpTo ps (total stocks (fun x => s (.stock x))), fun l can => inLists every
      (noMoreThanStock (m := fun x => s (.stock x)) hs dear (fun x => by
        have pays := can.2.2.2.1 (.stock x)
        rw [totalIs] at pays
        exact pays))⟩)
    (fun ⟨does, e⟩ => by
      have e' : (kept M kinds N sort).Endless m does := fun t => by
        rw [← same does t]; exact (e t).2
      obtain ⟨t, _, p, hp, h⟩ := theOtherIsMade (cut := cut) hs hk fits knownFree known
        (fun _ ⟨k, sk, f⟩ => Or.inl ⟨k, ofSide k sk, f⟩) not b (keptTurns e')
        (stayingIsRemaking hs hk fits b e') 0
      exact (e t).1 p hp h)
  refine ⟨n, fun ls go none => hn ls ?_⟩
  have both : ∀ (ls : List (List P)) (m : Item Kind Stock → Nat),
      (kept M kinds N sort).Goes ls m →
        (∀ p, p ∈ acts ls → ¬ Makes M kinds cut (!z) p) → still.Goes ls m := by
    intro ls
    induction ls with
    | nil => exact fun _ _ _ => trivial
    | cons l ls ih => exact fun m go none => ⟨⟨fun p hp => none p (memLeft _ hp), go.1⟩,
        ih _ go.2 (fun p hp => none p (memRight _ hp))⟩
  exact both ls m go none

end

/-! ## 4. A meadow

Bees (`true`) and flowers (`false`) each live two turns, and a flower brings in one of the nectar in
each. Raising either takes so much nectar, its `cost`, and must be done beside a bee that will still
be there next turn; if the flowers are `wild`, they need no bee. Bees are the thing; flowers and
nectar are its surroundings. -/

/-- Raising a bee, or a flower. -/
def meadow (wild : Bool) (cost : Nat) : Make Bool Unit Bool where
  span _ := 2
  brings k _ := if k then 0 else 1
  takes _ _ := cost
  gives _ _ := 0
  forms p k := if p = k then 1 else 0
  free p := p = false ∧ wild = true
  supports j _ := j = true

/-- The bees on one side, flowers and nectar on the other. -/
def bees : Cut Bool Unit where
  part k := k
  stock _ := false

/-- The same two with the nectar counted on the side of the bees. -/
def larder : Cut Bool Unit where
  part k := k
  stock _ := true

variable {wild : Bool} {cost : Nat}

theorem meadowForms {p k : Bool} (f : 0 < (meadow wild cost).forms p k) : p = k :=
  (boolOr p k).elim id (fun no => by
    have e : (meadow wild cost).forms p k = 0 := if_neg no
    rw [e] at f; exact absurd f (Nat.lt_irrefl 0))

/-- The one who makes nectar here on balance is a flower that costs less than it brings. -/
theorem meadowGains {p : Bool}
    (more : (meadow wild cost).takes p () < yields (meadow wild cost) [false, true] () p) :
    p = false ∧ cost < 2 := by
  cases p with
  | true => exact absurd more (Nat.not_lt_zero _)
  | false => exact ⟨rfl, more⟩

/-- The bees cannot go on alone: raising one uses nectar. -/
theorem beesNotAlone : ¬ Alone (meadow wild (cost + 1)) [false, true] bees true
    (Makes (meadow wild (cost + 1)) [false, true] bees true) := by
  intro ⟨_, alone, p, hp, makes⟩
  cases makes with
  | inr stock => obtain ⟨_, e, _⟩ := stock; exact Bool.noConfusion e
  | inl forms =>
      obtain ⟨k, e, f, _⟩ := forms
      have raising : p = true := (meadowForms f).trans e
      refine (alone.1 p hp).1 (Or.inl ⟨(), rfl, ?_⟩)
      rw [raising]; exact Nat.succ_pos cost

/-- Nor can they if the nectar is counted as theirs, since it comes by way of flowers. -/
theorem beesStillNotAlone : ¬ Alone (meadow wild (cost + 1)) [false, true] larder true
    (Makes (meadow wild (cost + 1)) [false, true] larder true) := by
  intro ⟨group, alone, p, hp, _⟩
  have noFlower : ∀ q, q ∈ group → q = true := fun q hq => by
    cases q with
    | true => rfl
    | false => exact absurd (Or.inr ⟨false, (), ⟨rfl, rfl⟩, Nat.succ_pos 1⟩) (alone.1 _ hq).1
  obtain ⟨q, hq, more⟩ := madeGood (alone.2 ()) hp (by
    rw [noFlower p hp]; exact Nat.succ_pos cost)
  exact Bool.noConfusion ((noFlower q hq).symm.trans (meadowGains more).1)

/-- The flowers cannot go on alone: only a bee holds up the raising of one. -/
theorem flowersNotAlone : ¬ Alone (meadow false cost) [false, true] bees false
    (Makes (meadow false cost) [false, true] bees false) :=
  fun ⟨_, alone, p, hp, _⟩ => (alone.1 p hp).2.elim (fun f => Bool.noConfusion f.2)
    (fun ⟨_, _, _, _, sup, _, e⟩ => Bool.noConfusion (sup.symm.trans e))

theorem meadowFits : ∀ k, (meadow wild cost).span k ≤ 1 + 1 :=
  fun _ => Nat.le_refl 2

/-- Where raising takes one of the nectar, a bee and a flower raised together each turn keep a bee
and a flower there at every moment. -/
theorem meadowGoesOn (wild : Bool) :
    ∃ m does, Bounded 1 m ∧ (turns (meadow wild 1) [false, true] 1).Endless m does ∧
      ∀ t k, ∃ n, 0 < (turns (meadow wild 1) [false, true] 1).state m does t (.part k n) := by
  have renews : Renews (meadow wild 1) [false, true] [true, false] :=
    ⟨fun p _ => Or.inr ⟨true, true, .head _, Nat.succ_pos 0, rfl, Nat.le_refl 2⟩,
      fun _ => Nat.le_refl 2⟩
  refine ⟨_, _, standingBounded meadowFits _, renewsEndless meadowFits renews,
    fun t k => ⟨0, Nat.lt_of_lt_of_le ?_ (renewsHolds meadowFits renews t _)⟩⟩
  cases k with
  | true => exact standingThere (q := true) (.head _) (Nat.succ_pos 0) (Nat.succ_pos 1)
  | false => exact standingThere (q := false) (.tail _ (.head _)) (Nat.succ_pos 0) (Nat.succ_pos 1)

/-- Wild flowers can go on alone, so the two can go on without each making the other. -/
theorem wildFlowersAlone : Alone (meadow true 1) [false, true] bees false
    (Makes (meadow true 1) [false, true] bees false) := by
  refine ⟨[false], ⟨fun p hp => ⟨fun draws => draws.elim (fun ⟨_, e, _⟩ => Bool.noConfusion e)
    (fun ⟨k, _, ⟨e, _⟩, pos⟩ => ?_), Or.inl ⟨?_, rfl⟩⟩, fun _ => Nat.succ_le_succ (Nat.zero_le 1)⟩,
    false, .head _, Or.inl ⟨false, rfl, Nat.succ_pos 0, Nat.succ_pos 1⟩⟩
  · cases k with
    | false => exact Bool.noConfusion e
    | true => exact Nat.lt_irrefl 0 pos
  · exact memSingletonIff.mp hp

/-- Where raising takes two of the nectar, a flower brings back only what raising it took. Bees are
still raised out of nectar and flowers still beside a bee, neither side can go on alone, and from no
state does either last: that each leans on the other is not enough. -/
theorem meadowEnds {m : Item Bool Unit → Nat} (b : Bounded 1 m) (k : Bool) :
    ∃ n, ∀ ls, (kept (meadow false 2) [false, true] 1 (fun j => j = k)).Goes ls m →
      ls.length ≤ n := by
  refine lastTurn oneStock bothKinds bothKinds meadowFits (fun p => ⟨(), Nat.succ_pos 1⟩)
    (fun p => andOr (boolOr p false) (boolOr false true)) (fun j _ => boolOr j true)
    (fun j => boolOr j k) (fun ⟨group, r, p, hp, _⟩ => ?_) b
  refine (r.1 p hp).elim (fun f => Bool.noConfusion f.2) (fun ⟨q, j, hq, f, sup, _⟩ => ?_)
  obtain ⟨x, _, more⟩ := madeGood (r.2 ()) hq (by
    rw [(meadowForms f).trans sup]; exact Nat.succ_pos 1)
  exact Nat.lt_irrefl 2 (meadowGains more).2

end Dao.Core.Structure.MutualMaking
