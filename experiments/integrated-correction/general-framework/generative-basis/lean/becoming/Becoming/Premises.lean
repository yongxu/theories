import Becoming.Space
import Becoming.Witnesses

/-!
# Premises: how the premises carve the space

`Becoming.Space` shows that each premise of the spine is met by some worlds and not by
others. This module maps the premises against one another: which follow from which, and
that the rest are independent, none following from all the others together.

* **Two more premises as parts.** A census lists the relata active at each step, each
  once, so finitely many are active at each step (`World.Counted`, after
  `Becoming.Population`). Descent transmits every dependence within one bound
  (`World.Transmitting`, after `Becoming.Evolution`).
* **What follows from what.** Activity needing support is the zero reserve, so it is
  carried (`World.Dependent.carried`); where every relatum is embodied, whatever arises is
  (`World.Embodied.arising`). In a finite world whose activity is decided, a census exists
  (`World.Finite.counted`). Where only active relata take and the flow dissipates, only
  active relata give across an enclosed step, since giving needs uptake there
  (`World.acting_across`); so only active relata give where every step is enclosed,
  as every step of a finite world is (`World.acting_of_enclosed`,
  `World.Finite.acting`).
* **The rest are independent.** Eight premises remain: activity needing support,
  balance, only active relata giving, only active relata taking and only from what they
  draw on, dissipation, embodiment, a census and bounded transmission (`World.premises`).
  For each, a world meets the other seven and not it (`World.independent`), so none
  follows from the others (`World.none_follows`). The worlds failing a census or only
  active relata giving are infinite, as the implications require. Independence is
  relative to these eight: finiteness, enclosure and decidability, on which the rest
  theorems turn, are not among them, and with them only active relata giving and a
  census follow. Several witnesses have no flow, so the four premises about the flow
  hold there vacuously; that suffices for independence. For balance a second witness
  takes from a closed family at every step, so taking and dissipation bind there
  (`World.draining_but`).
* **All together.** Mutualists active throughout meet all eight
  (`World.mutualism_premised`), the four about the flow vacuously, since nothing flows.
  A finite world which meets the eight comes to rest, with no decision procedure:
  neither arising nor ceasing recurs (`World.premised_rests_unrefuted`). The proof uses three of
  them: balance, dissipation and embodiment.
* **Selections.** The premises are named (`World.Premise`), and a selection of them is a
  function to `Bool` (`World.Meets`); a world meeting all eight meets every selection
  (`World.Premised.meets`). What the premises add to the laws of counting, under all eight
  and under each selection, is stated in `Becoming.Counting`.
* **Each binding.** A premise binds where something meets its condition
  (`World.Premise.Binds`, `World.Binds`): the condition has an instance, which need not
  exclude anything the representation allows. In `hatch` all eight hold and each binds
  (`World.hatch_binds`): a parent takes two units of food and its own unit and gives its
  young one unit; the young comes to stand depending on the food as the parent did, and the
  parent ceases. Activity needing support binds without being tight, the food never falling
  below the need, and the four premises about the flow bind at the first step only. A census
  binds in that the world is not finite, its infinitely many ground relata idle
  (`World.hatch_idle`): only the food, the parent and the child are ever active
  (`World.hatch_ever`), and a census exists wherever some list holds every relatum ever
  active and activity is decided (`World.counted_of_ever`). In every world that comes to
  rest under the rest theorem, not unboundedly many relata are ever active or stand
  (`World.rest_few` in `Becoming.Openness`), so there a census binds only so. No finite
  world binds every premise (`World.Finite.not_binds`); without its idle ground, `hatch` is
  a finite world meeting the eight in which every premise but the census binds
  (`World.finiteHatch_binds_but_census`).

Premises stated relative to a further reading, such as a continuation relation
(`Becoming.Identity`), a renewal relation (`Becoming.Arising`), a reserve that decays
(`Becoming.Reserve`) or a family of conditions (`Becoming.Flow`, `Becoming.Dissipation`),
are not mapped here. That each formation taking part in a flow is listed once is a
condition of the representation, not of the world. No ethical predicate, ranking or axiom
occurs.
-/

namespace Becoming

/-! ## Lists and totals -/

/-- A number beyond every member of a list. -/
def beyond : List Nat → Nat
  | [] => 0
  | n :: l => n + 1 + beyond l

theorem lt_beyond {m : Nat} : ∀ {l : List Nat}, m ∈ l → m < beyond l
  | _ :: _, .head _ => Nat.lt_of_lt_of_le (Nat.lt_succ_self m) (Nat.le_add_right _ _)
  | n :: _, .tail _ mem => Nat.lt_of_lt_of_le (lt_beyond mem) (Nat.le_add_left _ (n + 1))

/-- No finite list holds every number. -/
theorem beyond_not_mem (l : List Nat) : ¬ beyond l ∈ l :=
  fun mem => Nat.lt_irrefl _ (lt_beyond mem)

/-- The members of a list at which a decided property holds. -/
def keep {α : Type} (p : α → Prop) [∀ a, Decidable (p a)] : List α → List α
  | [] => []
  | a :: as => if p a then a :: keep p as else keep p as

theorem mem_keep {α : Type} {p : α → Prop} [∀ a, Decidable (p a)] {x : α} :
    ∀ {as : List α}, x ∈ keep p as ↔ x ∈ as ∧ p x
  | [] => ⟨fun no => (nomatch no), fun ⟨no, _⟩ => (nomatch no)⟩
  | a :: as => by
    have ih : x ∈ keep p as ↔ x ∈ as ∧ p x := mem_keep
    show x ∈ (if p a then a :: keep p as else keep p as) ↔ _
    by_cases h : p a
    · rw [if_pos h]
      exact ⟨fun mem => match mem with
          | .head _ => ⟨.head _, h⟩
          | .tail _ mem => ⟨.tail _ (ih.mp mem).1, (ih.mp mem).2⟩,
        fun ⟨mem, px⟩ => match mem with
          | .head _ => .head _
          | .tail _ mem => .tail _ (ih.mpr ⟨mem, px⟩)⟩
    · rw [if_neg h]
      exact ⟨fun mem => ⟨.tail _ (ih.mp mem).1, (ih.mp mem).2⟩,
        fun ⟨mem, px⟩ => match mem with
          | .head _ => absurd px h
          | .tail _ mem => ih.mpr ⟨mem, px⟩⟩

theorem keep_distinct {α : Type} {p : α → Prop} [∀ a, Decidable (p a)] :
    ∀ {as : List α}, Distinct as → Distinct (keep p as)
  | [], _ => trivial
  | a :: as, ⟨fresh, distinct⟩ => by
    show Distinct (if p a then a :: keep p as else keep p as)
    by_cases h : p a
    · rw [if_pos h]
      exact ⟨fun mem => fresh (mem_keep.mp mem).1, keep_distinct distinct⟩
    · rw [if_neg h]
      exact keep_distinct distinct

/-- Where every member of which a decided determination ever holds is on one list
without repetition, what holds is listed at each step. -/
theorem listed_of_ever {α : Type} {p : α → Nat → Prop} [∀ a t, Decidable (p a t)]
    {L : List α} (distinct : Distinct L) (ever : ∀ t a, p a t → a ∈ L) :
    Listed p (fun t => keep (fun a => p a t) L) :=
  fun t => ⟨keep_distinct distinct, fun a =>
    ⟨fun holds => mem_keep.mpr ⟨ever t a holds, holds⟩, fun mem => (mem_keep.mp mem).2⟩⟩

/-- Giving a family nothing, a formation dissipates on it, whatever it takes. -/
theorem gives_nothing {G T : Nat} (nothing : G = 0) : G + sign T ≤ T :=
  Nat.le_trans (Nat.le_of_eq ((congrArg (· + sign T) nothing).trans (Nat.zero_add _))) (sign_le T)

namespace World

variable (w : World)

/-! ## Two more premises -/


/-- Descent transmits every dependence within one bound (`Flow.TransmitsWithin`). -/
def Transmitting : Prop :=
  ∃ δ, ∀ c, w.flow.TransmitsWithin w.web c δ

/-! ## What follows from what -/

variable {w}

/-- Activity needing support is the zero reserve, so it is carried. -/
theorem Dependent.carried (dependent : w.Dependent) : w.Carried :=
  ⟨fun _ _ => 0, Web.carries_zero.mpr dependent⟩

/-- With activity decided, a list without repetition covering the relata active at a step
lists them there, each once, by keeping those active: only that step is used. -/
theorem keep_lists {t : Nat} [∀ x, Decidable (w.web.active t x)] {l : List w.Relatum}
    (distinct : Distinct l) (covers : ∀ x, w.web.active t x → x ∈ l) :
    Distinct (keep (w.web.active t) l) ∧ ∀ x, w.web.active t x ↔ x ∈ keep (w.web.active t) l :=
  ⟨keep_distinct distinct, fun x =>
    ⟨fun active => mem_keep.mpr ⟨covers x active, active⟩, fun mem => (mem_keep.mp mem).2⟩⟩

/-- In a finite world whose activity is decided, the active relata at each step can be
listed: a census exists. -/
theorem Finite.counted [∀ t x, Decidable (w.web.active t x)] (finite : w.Finite) :
    w.Counted :=
  match finite with
  | ⟨all, distinct, every⟩ =>
    ⟨fun t => keep (w.web.active t) all, fun _ => keep_lists distinct fun x _ => every x⟩

/-- A world whose activity is decided and whose relata ever active lie on one list has a
census (the eleventh review's probe). -/
theorem counted_of_ever [∀ t x, Decidable (w.web.active t x)] {L : List w.Relatum}
    (distinct : Distinct L) (ever : ∀ t x, w.web.active t x → x ∈ L) : w.Counted :=
  ⟨_, listed_of_ever (p := fun x t => w.web.active t x) distinct ever⟩

/-- In a finite world the exchange of every step lies within the finitely many relata. -/
theorem Finite.enclosed (finite : w.Finite) (t : Nat) : w.flow.Enclosed t :=
  match finite with
  | ⟨all, distinct, every⟩ => ⟨all, distinct, fun _ _ c outside => absurd (every c) outside⟩

/-- Across a step at which some family is closed and dissipated on, and whatever takes is
active, whatever gives is active: giving needs uptake from the family. Only that step and
that family are used. -/
theorem acting_across_on {t : Nat} {cs : List w.Relatum} (closed : w.flow.ClosedAt cs t)
    (dissipates : w.flow.DissipatesOn cs t)
    (taking : ∀ f c, f ∈ w.flow.present t → 0 < w.flow.take t f c → w.web.active t f)
    {f c : w.Relatum} (present : f ∈ w.flow.present t) (gives : 0 < w.flow.give t f c) :
    w.web.active t f :=
  match total_pos (q := w.flow.take t f) cs (Nat.lt_of_le_of_lt (Nat.zero_le _)
      (dissipates.gives_less_closed closed present gives)) with
  | ⟨_, _, takes⟩ => taking f _ present takes

/-- Where only active relata take and the flow dissipates, only active relata give across
an enclosed step: giving needs uptake there (`Flow.Dissipative.giving_needs_uptake`). -/
theorem acting_across (taking : w.Taking) (dissipative : w.Dissipative) {t : Nat}
    (enclosed : w.flow.Enclosed t) {f c : w.Relatum} (present : f ∈ w.flow.present t)
    (gives : 0 < w.flow.give t f c) : w.web.active t f :=
  match enclosed with
  | ⟨cs, distinct, closed⟩ => acting_across_on closed (dissipative cs t distinct closed)
      (fun f c present takes => (taking t f c present takes).1) present gives

/-- So where every step is enclosed, only active relata give. -/
theorem acting_of_enclosed (taking : w.Taking) (dissipative : w.Dissipative)
    (enclosed : ∀ t, w.flow.Enclosed t) : w.Acting :=
  fun t _ _ present gives => acting_across taking dissipative (enclosed t) present gives

/-- So in a finite world, where only active relata take and the flow dissipates, only
active relata give. -/
theorem Finite.acting (finite : w.Finite) (taking : w.Taking) (dissipative : w.Dissipative) :
    w.Acting :=
  acting_of_enclosed taking dissipative finite.enclosed

/-- What follows from what. -/
theorem follows :
    (∀ w : World, w.Dependent → w.Carried) ∧
    (∀ w : World, w.Embodied → w.ArisingEmbodied) ∧
    (∀ (w : World) [∀ t x, Decidable (w.web.active t x)], w.Finite → w.Counted) ∧
    (∀ w : World, (∀ t, w.flow.Enclosed t) → w.Taking → w.Dissipative → w.Acting) ∧
    (∀ w : World, w.Finite → ∀ t, w.flow.Enclosed t) :=
  ⟨fun _ => Dependent.carried, fun _ => Embodied.arising, fun _ _ => Finite.counted,
   fun _ enclosed taking dissipative => acting_of_enclosed taking dissipative enclosed,
   fun _ => Finite.enclosed⟩

/-! ## The premises -/

/-- The eight premises: activity needing support, balance, only active relata giving,
only active relata taking and only from what they draw on, dissipation, embodiment, a
census and bounded transmission. -/
abbrev premises : List (World → Prop) :=
  [Dependent, Balanced, Acting, Taking, Dissipative, Embodied, Counted, Transmitting]

/-- A world meets every premise. -/
def Premised (w : World) : Prop :=
  ∀ P, P ∈ premises → P w

/-- A world meets every premise but `P`, and does not meet `P`. -/
def MeetsAllBut (w : World) (P : World → Prop) : Prop :=
  (∀ Q, Q ∈ premises → Q ≠ P → Q w) ∧ ¬ P w

theorem Premised.of (dependent : w.Dependent) (balanced : w.Balanced) (acting : w.Acting)
    (taking : w.Taking) (dissipative : w.Dissipative) (embodied : w.Embodied)
    (counted : w.Counted) (transmitting : w.Transmitting) : w.Premised
  | _, .head _ => dependent
  | _, .tail _ (.head _) => balanced
  | _, .tail _ (.tail _ (.head _)) => acting
  | _, .tail _ (.tail _ (.tail _ (.head _))) => taking
  | _, .tail _ (.tail _ (.tail _ (.tail _ (.head _)))) => dissipative
  | _, .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) => embodied
  | _, .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) => counted
  | _, .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) =>
    transmitting
  | _, .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ no))))))) =>
    nomatch no

theorem MeetsAllBut.of {P : World → Prop}
    (dependent : P ≠ Dependent → w.Dependent) (balanced : P ≠ Balanced → w.Balanced)
    (acting : P ≠ Acting → w.Acting) (taking : P ≠ Taking → w.Taking)
    (dissipative : P ≠ Dissipative → w.Dissipative) (embodied : P ≠ Embodied → w.Embodied)
    (counted : P ≠ Counted → w.Counted) (transmitting : P ≠ Transmitting → w.Transmitting)
    (fails : ¬ P w) : w.MeetsAllBut P :=
  ⟨fun Q mem ne => match Q, mem, ne with
    | _, .head _, ne => dependent fun same => ne same.symm
    | _, .tail _ (.head _), ne => balanced fun same => ne same.symm
    | _, .tail _ (.tail _ (.head _)), ne => acting fun same => ne same.symm
    | _, .tail _ (.tail _ (.tail _ (.head _))), ne => taking fun same => ne same.symm
    | _, .tail _ (.tail _ (.tail _ (.tail _ (.head _)))), ne =>
      dissipative fun same => ne same.symm
    | _, .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), ne =>
      embodied fun same => ne same.symm
    | _, .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), ne =>
      counted fun same => ne same.symm
    | _, .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), ne =>
      transmitting fun same => ne same.symm
    | _, .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ no))))))), _ =>
      (nomatch no),
   fails⟩

/-- Where nothing takes part, nothing gives, takes or descends, and dissipation holds
vacuously. -/
theorem still_vacuous {R : Type} (W : Web R R) :
    (World.of R Flow.still W : World).Acting ∧ (World.of R Flow.still W : World).Taking ∧
    (World.of R Flow.still W : World).Dissipative ∧ (World.of R Flow.still W : World).Transmitting :=
  ⟨fun _ _ _ present _ => (nomatch present), fun _ _ _ present _ => (nomatch present),
   Flow.still_dissipative, ⟨0, fun _ _ _ _ descends _ => (nomatch descends.1)⟩⟩

/-- Where no level changes, nothing comes to stand, so nothing descends. -/
theorem steady_transmitting {w : World} (steady : ∀ t x, w.web.level (t + 1) x = w.web.level t x) :
    w.Transmitting :=
  ⟨0, fun _ t x _ descends _ => absurd (Nat.lt_of_lt_of_le descends.2.2.2
    (Nat.le_of_eq (steady t x))) descends.2.2.1⟩

/-! ## Independence -/

namespace Strained

/-- One relatum standing at one, active throughout, depending on itself at need two. -/
def web : Web Unit Unit where
  level _ _ := 1
  active _ _ := True
  requires _ _ _ := True
  need _ _ _ := 2
  draws _ _ _ := False

end Strained

/-- A relatum active beyond its own standing, with no flow. -/
def strained : World :=
  World.of Unit Flow.still Strained.web

instance strained_decided : ∀ t x, Decidable (strained.web.active t x) :=
  fun _ _ => isTrue trivial

theorem strained_finite : strained.Finite :=
  ⟨[()], ⟨fun no => (nomatch no), trivial⟩, fun () => .head _⟩

/-- Every premise but activity needing support. -/
theorem strained_but : strained.MeetsAllBut Dependent :=
  .of (fun ne => absurd rfl ne) (fun _ _ _ => rfl) (fun _ => (still_vacuous _).1)
    (fun _ => (still_vacuous _).2.1) (fun _ => (still_vacuous _).2.2.1)
    (fun _ _ _ => ⟨fun _ => Nat.zero_lt_one, fun _ => trivial⟩)
    (fun _ => strained_finite.counted) (fun _ => (still_vacuous _).2.2.2)
    fun dependent => Nat.not_succ_le_self 1 (dependent 0 () trivial () trivial)

instance unbalanced_decided : ∀ t x, Decidable (unbalanced.web.active t x) :=
  fun t x => Nat.decLt 0 (Shuttle.stands x t)

/-- Every premise but balance: the sides of `Shuttle` with no flow. -/
theorem unbalanced_but : unbalanced.MeetsAllBut Balanced :=
  .of (fun _ => Shuttle.dependent) (fun ne => absurd rfl ne) (fun _ => (still_vacuous _).1)
    (fun _ => (still_vacuous _).2.1) (fun _ => (still_vacuous _).2.2.1)
    (fun _ => unbalanced_world.2.2.2.1) (fun _ => unbalanced_world.1.counted)
    (fun _ => (still_vacuous _).2.2.2) unbalanced_world.2.2.2.2

/-- The flow of `leaking` on the web of `selfDrawing`: the holder takes its own unit at every
step, drawing on it, and gives nothing (the tenth review's probe). -/
def draining : World :=
  World.of Bool Leaking.flow SelfDrawing.web

instance draining_decided : ∀ t x, Decidable (draining.web.active t x) :=
  fun t x => Nat.decLt 0 (Shuttle.stands x t)

/-- Every premise but balance, with taking and dissipation binding: the family of both
sides is closed and taken from at every step. -/
theorem draining_but :
    draining.MeetsAllBut Balanced ∧
    ∀ t, Leaking.flow.ClosedAt [true, false] t ∧
      0 < total [true, false] (Leaking.flow.take t (Shuttle.holder t)) :=
  ⟨.of (fun _ => Shuttle.dependent) (fun ne => absurd rfl ne)
     (fun _ _ _ _ _ gives => absurd gives (Nat.lt_irrefl 0))
     (fun _ => SelfDrawing.taking) (fun _ => leaking_world.2.2.1)
     (fun _ _ _ => Iff.rfl)
     (fun _ => Finite.counted (w := draining) ⟨[true, false], Shuttle.distinct, ListTests.mem_bools⟩)
     (fun _ => ⟨0, fun _ _ _ _ descends _ => absurd descends.2.1 (Nat.lt_irrefl 0)⟩)
     leaking_world.2.2.2.2.1,
   leaking_world.2.2.2.2.2⟩

namespace Scatter

inductive Relatum where
  | taker
  | source
  | ground (n : Nat)

/-- One unit at each ground relatum and nothing elsewhere. -/
def unit : Relatum → Nat
  | .taker => 0
  | .source => 0
  | .ground _ => 1

/-- The taker stands at one; the source and the ground stand at nothing. -/
def level : Relatum → Nat
  | .taker => 1
  | .source => 0
  | .ground _ => 0

/-- Across every step the source gives a unit to every ground relatum and the taker takes
it back. -/
def flow : Flow Relatum Relatum where
  present _ := [.taker, .source]
  take _ x y := match x with
    | .taker => unit y
    | .source => 0
    | .ground _ => 0
  give _ x y := match x with
    | .taker => 0
    | .source => unit y
    | .ground _ => 0

/-- A relatum is active while it stands; the taker draws on everything. -/
def web : Web Relatum Relatum where
  level _ x := level x
  active _ x := 0 < level x
  requires _ _ _ := False
  need _ _ _ := 0
  draws _ x _ := x = .taker

/-- The index of a ground relatum. -/
def index : Relatum → Nat
  | .taker => 0
  | .source => 0
  | .ground n => n

/-- No finite family holds every ground relatum. -/
theorem outside (cs : List Relatum) : ¬ Relatum.ground (beyond (cs.map index)) ∈ cs :=
  fun mem => beyond_not_mem _ (mem_map_of (g := index) mem)

end Scatter

/-- A relatum never active gives to infinitely many while an active one takes as much
back. -/
def scatter : World :=
  World.of Scatter.Relatum Scatter.flow Scatter.web

/-- Every premise but only active relata giving. No step is enclosed: the exchange of
every step reaches infinitely many relata, so dissipation holds vacuously. -/
theorem scatter_but : scatter.MeetsAllBut Acting :=
  .of (fun _ _ _ _ _ no => no.elim)
    (fun _ _ c => match c with
      | .taker => rfl
      | .source => rfl
      | .ground _ => rfl)
    (fun ne => absurd rfl ne)
    (fun _ _ f _ present takes => match f, present, takes with
      | .taker, _, _ => ⟨Nat.zero_lt_one, rfl⟩
      | .source, _, takes => absurd takes (Nat.lt_irrefl 0)
      | .ground _, .tail _ (.tail _ no), _ => nomatch no)
    (fun _ cs _ _ closed => absurd
      (closed .taker (.head _) (.ground (beyond (cs.map Scatter.index)))
        (Scatter.outside cs)).1.symm Nat.zero_ne_one)
    (fun _ _ _ => Iff.rfl)
    (fun _ => ⟨fun _ => [.taker], fun _ => ⟨⟨fun no => (nomatch no), trivial⟩, fun x =>
      match x with
      | .taker => ⟨fun _ => .head _, fun _ => Nat.zero_lt_one⟩
      | .source => ⟨fun no => absurd no (Nat.lt_irrefl 0),
          fun mem => match mem with | .tail _ no => (nomatch no)⟩
      | .ground _ => ⟨fun no => absurd no (Nat.lt_irrefl 0),
          fun mem => match mem with | .tail _ no => (nomatch no)⟩⟩⟩)
    (fun _ => steady_transmitting fun _ _ => rfl)
    fun acting => Nat.lt_irrefl 0 (acting 0 .source (.ground 0) (.tail _ (.head _))
      Nat.zero_lt_one)

namespace Morsel

inductive Relatum where
  | eater
  | morsel

/-- One at the first step, nothing after. -/
def first : Nat → Nat := Witnesses.profile [1] 0

/-- The eater stands at one throughout; the morsel at one at the first step. -/
def level (t : Nat) : Relatum → Nat
  | .eater => 1
  | .morsel => first t

/-- Across the first step the eater takes the morsel. -/
def flow : Flow Relatum Relatum where
  present _ := [.eater]
  take t x y := match x, y with
    | .eater, .morsel => first t
    | .eater, .eater => 0
    | .morsel, .eater => 0
    | .morsel, .morsel => 0
  give _ _ _ := 0

/-- A relatum is active while it stands; nothing depends on or draws on anything. -/
def web : Web Relatum Relatum where
  level := level
  active t x := 0 < level t x
  requires _ _ _ := False
  need _ _ _ := 0
  draws _ _ _ := False

end Morsel

/-- An eater takes a morsel it does not draw on. -/
def morsel : World :=
  World.of Morsel.Relatum Morsel.flow Morsel.web

instance morsel_decided : ∀ t x, Decidable (morsel.web.active t x) :=
  fun t x => Nat.decLt 0 (Morsel.level t x)

theorem morsel_finite : morsel.Finite :=
  ⟨[.eater, .morsel],
   ⟨fun mem => match mem with | .tail _ no => (nomatch no), fun no => (nomatch no), trivial⟩,
   fun
    | .eater => .head _
    | .morsel => .tail _ (.head _)⟩

/-- Every premise but only active relata taking and only from what they draw on. -/
theorem morsel_but : morsel.MeetsAllBut Taking :=
  .of (fun _ _ _ _ _ no => no.elim)
    (fun _ t c => match t, c with
      | _, .eater => rfl
      | 0, .morsel => rfl
      | _ + 1, .morsel => rfl)
    (fun _ _ _ _ _ gives => absurd gives (Nat.lt_irrefl 0))
    (fun ne => absurd rfl ne)
    (fun _ cs _ _ _ _ _ => gives_nothing (total_zero cs))
    (fun _ _ _ => Iff.rfl) (fun _ => morsel_finite.counted)
    (fun _ => ⟨0, fun _ _ x _ descends _ => match x, descends.2.2 with
      | .eater, comes => absurd Nat.zero_lt_one comes.1
      | .morsel, comes => absurd comes.2 (Nat.lt_irrefl 0)⟩)
    fun taking => (taking 0 .eater .morsel (.head _) Nat.zero_lt_one).2

namespace Lossless

inductive Relatum where
  | drawer
  | store

/-- One unit, at the store. -/
def atStore : Relatum → Nat
  | .drawer => 0
  | .store => 1

/-- Across every step the drawer takes the store's unit and gives it back. -/
def flow : Flow Relatum Relatum where
  present _ := [.drawer]
  take _ x y := match x with
    | .drawer => atStore y
    | .store => 0
  give _ x y := match x with
    | .drawer => atStore y
    | .store => 0

/-- Both stand at one and are active throughout; the drawer depends on the store at need
one and draws on it. -/
def web : Web Relatum Relatum where
  level _ _ := 1
  active _ _ := True
  requires _ x y := x = .drawer ∧ y = .store
  need _ _ _ := 1
  draws _ x y := x = .drawer ∧ y = .store

end Lossless

/-- A drawer takes its store's unit and gives it back: nothing is lost. -/
def lossless : World :=
  World.of Lossless.Relatum Lossless.flow Lossless.web

instance lossless_decided : ∀ t x, Decidable (lossless.web.active t x) :=
  fun _ _ => isTrue trivial

theorem lossless_finite : lossless.Finite :=
  ⟨[.drawer, .store],
   ⟨fun mem => match mem with | .tail _ no => (nomatch no), fun no => (nomatch no), trivial⟩,
   fun
    | .drawer => .head _
    | .store => .tail _ (.head _)⟩

/-- Every premise but dissipation: the store, closed around, is given as much as is taken
from it. -/
theorem lossless_but : lossless.MeetsAllBut Dissipative :=
  .of (fun _ _ _ _ _ _ => Nat.le_refl 1) (fun _ _ _ => rfl) (fun _ _ _ _ _ _ => trivial)
    (fun _ _ f c present takes => match f, present, c, takes with
      | .drawer, _, .store, _ => ⟨trivial, rfl, rfl⟩
      | .drawer, _, .drawer, takes => absurd takes (Nat.lt_irrefl 0)
      | .store, .tail _ no, _, _ => nomatch no)
    (fun ne => absurd rfl ne)
    (fun _ _ _ => ⟨fun _ => Nat.zero_lt_one, fun _ => trivial⟩)
    (fun _ => lossless_finite.counted) (fun _ => steady_transmitting fun _ _ => rfl)
    fun dissipative => Nat.not_succ_le_self 1
      (dissipative [.store] 0 ⟨fun no => (nomatch no), trivial⟩
        (fun f present c outside => match f, present, c, outside with
          | .drawer, _, .drawer, _ => ⟨rfl, rfl⟩
          | .drawer, _, .store, outside => absurd (.head _) outside
          | .store, .tail _ no, _, _ => nomatch no)
        .drawer (.head _))

namespace Latent

/-- One relatum standing at one throughout and never active. -/
def web : Web Unit Unit where
  level _ _ := 1
  active _ _ := False
  requires _ _ _ := False
  need _ _ _ := 0
  draws _ _ _ := False

end Latent

/-- A relatum that stands and is never active, with no flow. -/
def latent : World :=
  World.of Unit Flow.still Latent.web

instance latent_decided : ∀ t x, Decidable (latent.web.active t x) :=
  fun _ _ => isFalse id

theorem latent_finite : latent.Finite :=
  ⟨[()], ⟨fun no => (nomatch no), trivial⟩, fun () => .head _⟩

/-- Every premise but embodiment. -/
theorem latent_but : latent.MeetsAllBut Embodied :=
  .of (fun _ _ _ no => no.elim) (fun _ _ _ => rfl) (fun _ => (still_vacuous _).1)
    (fun _ => (still_vacuous _).2.1) (fun _ => (still_vacuous _).2.2.1) (fun ne => absurd rfl ne)
    (fun _ => latent_finite.counted) (fun _ => (still_vacuous _).2.2.2)
    fun embodied => (embodied () 0).mpr Nat.zero_lt_one

namespace Multitude

/-- Every number stands at one and is active throughout. -/
def web : Web Nat Nat where
  level _ _ := 1
  active _ _ := True
  requires _ _ _ := False
  need _ _ _ := 0
  draws _ _ _ := False

end Multitude

/-- Infinitely many relata active at once, with no flow. -/
def multitude : World :=
  World.of Nat Flow.still Multitude.web

/-- Every premise but a census. -/
theorem multitude_but : multitude.MeetsAllBut Counted :=
  .of (fun _ _ _ _ _ no => no.elim) (fun _ _ _ => rfl) (fun _ => (still_vacuous _).1)
    (fun _ => (still_vacuous _).2.1) (fun _ => (still_vacuous _).2.2.1)
    (fun _ _ _ => ⟨fun _ => Nat.zero_lt_one, fun _ => trivial⟩) (fun ne => absurd rfl ne)
    (fun _ => (still_vacuous _).2.2.2)
    fun ⟨alive, census⟩ => beyond_not_mem (alive 0) (((census 0).2 (beyond (alive 0))).mp trivial)

namespace Novel

inductive Relatum where
  | parent
  | fuel
  | child

/-- `k` at the first step, nothing after. -/
def firstly (k : Nat) : Nat → Nat
  | 0 => k
  | _ + 1 => 0

/-- Nothing at the first step, one after. -/
def after : Nat → Nat := Witnesses.profile [0] 1

/-- The parent stands at one throughout, the fuel at two at the first step, the child at
one after it. -/
def level (t : Nat) : Relatum → Nat
  | .parent => 1
  | .fuel => firstly 2 t
  | .child => after t

/-- What the parent takes: the fuel's two units, across the first step. -/
def fromFuel (t : Nat) : Relatum → Nat
  | .parent => 0
  | .fuel => firstly 2 t
  | .child => 0

/-- What the parent gives: one unit to the child, across the first step. -/
def toChild (t : Nat) : Relatum → Nat
  | .parent => 0
  | .fuel => 0
  | .child => firstly 1 t

def flow : Flow Relatum Relatum where
  present _ := [.parent]
  take t x y := match x with
    | .parent => fromFuel t y
    | .fuel => 0
    | .child => 0
  give t x y := match x with
    | .parent => toChild t y
    | .fuel => 0
    | .child => 0

/-- A relatum is active while it stands. The child depends on the parent at need one, a
dependence the parent never had; the parent draws on the fuel. -/
def web : Web Relatum Relatum where
  level := level
  active t x := 0 < level t x
  requires _ x y := match x with
    | .parent => False
    | .fuel => False
    | .child => y = .parent
  need _ _ _ := 1
  draws _ x y := x = .parent ∧ y = .fuel

theorem fuel_mem_or : ∀ cs : List Relatum, Relatum.fuel ∈ cs ∨ ¬ Relatum.fuel ∈ cs
  | [] => .inr fun no => (nomatch no)
  | .fuel :: _ => .inl (.head _)
  | .parent :: cs => match fuel_mem_or cs with
    | .inl mem => .inl (.tail _ mem)
    | .inr out => .inr fun mem => match mem with | .tail _ mem => out mem
  | .child :: cs => match fuel_mem_or cs with
    | .inl mem => .inl (.tail _ mem)
    | .inr out => .inr fun mem => match mem with | .tail _ mem => out mem

end Novel

/-- A parent burns fuel to give a child its standing, and the child comes to depend on the
parent. -/
def novel : World :=
  World.of Novel.Relatum Novel.flow Novel.web

instance novel_decided : ∀ t x, Decidable (novel.web.active t x) :=
  fun t x => Nat.decLt 0 (Novel.level t x)

theorem novel_finite : novel.Finite :=
  ⟨[.parent, .fuel, .child],
   ⟨fun mem => match mem with
     | .tail _ (.tail _ no) => (nomatch no),
    fun mem => match mem with | .tail _ no => (nomatch no), fun no => (nomatch no), trivial⟩,
   fun
    | .parent => .head _
    | .fuel => .tail _ (.head _)
    | .child => .tail _ (.tail _ (.head _))⟩

/-- Across the first step the parent gives the closed family no more than one unit and
takes two from it. -/
theorem novel_dissipative : novel.Dissipative :=
  fun cs t distinct closed f present => match f, present, t with
  | .parent, _, 0 =>
    match Novel.fuel_mem_or cs with
    | .inl mem =>
      have given : total cs (novel.flow.give 0 .parent) ≤ 1 :=
        total_le_at (a := .child) (fun b positive => match b, positive with
          | .child, _ => rfl
          | .parent, positive => absurd positive (Nat.lt_irrefl 0)
          | .fuel, positive => absurd positive (Nat.lt_irrefl 0)) distinct
      have taken : 2 ≤ total cs (novel.flow.take 0 .parent) :=
        le_total_of_mem (q := novel.flow.take 0 .parent) mem
      Nat.le_trans (Nat.add_le_add given (sign_le_one _)) taken
    | .inr out => absurd (Nat.le_of_eq (closed .parent (.head _) .fuel out).1)
        (Nat.not_succ_le_zero 1)
  | .parent, _, _ + 1 => gives_nothing (total_eq_zero fun c _ => match c with
      | .parent => rfl
      | .fuel => rfl
      | .child => rfl)
  | .fuel, .tail _ no, _ => nomatch no
  | .child, .tail _ no, _ => nomatch no

/-- Every premise but bounded transmission: the child descends from the parent and
depends on it, while the parent depended on nothing. -/
theorem novel_but : novel.MeetsAllBut Transmitting :=
  .of (fun _ _ f _ c requires => match f, c, requires with
      | .child, .parent, _ => Nat.le_refl 1
      | .child, .fuel, no => nomatch no
      | .child, .child, no => nomatch no
      | .parent, _, no => no.elim
      | .fuel, _, no => no.elim)
    (fun _ t c => match t, c with
      | _, .parent => rfl
      | 0, .fuel => rfl
      | _ + 1, .fuel => rfl
      | 0, .child => rfl
      | _ + 1, .child => rfl)
    (fun _ _ f _ present _ => match f, present with
      | .parent, _ => Nat.zero_lt_one
      | .fuel, .tail _ no => nomatch no
      | .child, .tail _ no => nomatch no)
    (fun _ _ f c present takes => match f, present, c, takes with
      | .parent, _, .fuel, _ => ⟨Nat.zero_lt_one, rfl, rfl⟩
      | .parent, _, .parent, takes => absurd takes (Nat.lt_irrefl 0)
      | .parent, _, .child, takes => absurd takes (Nat.lt_irrefl 0)
      | .fuel, .tail _ no, _, _ => nomatch no
      | .child, .tail _ no, _, _ => nomatch no)
    (fun _ => novel_dissipative) (fun _ _ _ => Iff.rfl) (fun _ => novel_finite.counted)
    (fun ne => absurd rfl ne)
    fun ⟨_, transmits⟩ => (transmits .parent 0 .child .parent
      ⟨.head _, Nat.zero_lt_one, Nat.lt_irrefl 0, Nat.zero_lt_one⟩ rfl).1

/-- The premises are independent: for each, a world meets the other seven and not it. -/
theorem independent :
    strained.MeetsAllBut Dependent ∧ unbalanced.MeetsAllBut Balanced ∧
    scatter.MeetsAllBut Acting ∧ morsel.MeetsAllBut Taking ∧
    lossless.MeetsAllBut Dissipative ∧ latent.MeetsAllBut Embodied ∧
    multitude.MeetsAllBut Counted ∧ novel.MeetsAllBut Transmitting :=
  ⟨strained_but, unbalanced_but, scatter_but, morsel_but, lossless_but, latent_but,
   multitude_but, novel_but⟩

/-- So no premise follows from the others. -/
theorem none_follows :
    ∀ P, P ∈ premises → ¬ ∀ w : World, (∀ Q, Q ∈ premises → Q ≠ P → Q w) → P w
  | _, .head _ => fun follows => strained_but.2 (follows _ strained_but.1)
  | _, .tail _ (.head _) => fun follows => unbalanced_but.2 (follows _ unbalanced_but.1)
  | _, .tail _ (.tail _ (.head _)) => fun follows => scatter_but.2 (follows _ scatter_but.1)
  | _, .tail _ (.tail _ (.tail _ (.head _))) => fun follows =>
    morsel_but.2 (follows _ morsel_but.1)
  | _, .tail _ (.tail _ (.tail _ (.tail _ (.head _)))) => fun follows =>
    lossless_but.2 (follows _ lossless_but.1)
  | _, .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) => fun follows =>
    latent_but.2 (follows _ latent_but.1)
  | _, .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) => fun follows =>
    multitude_but.2 (follows _ multitude_but.1)
  | _, .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) =>
    fun follows => novel_but.2 (follows _ novel_but.1)
  | _, .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ no))))))) =>
    nomatch no

/-! ## All together -/

instance mutualism_decided : ∀ t x, Decidable (mutualism.web.active t x) :=
  fun _ _ => isTrue trivial

/-- Mutualists active throughout meet every premise. -/
theorem mutualism_premised : mutualism.Premised :=
  .of Mutualism.dependent (fun _ _ => rfl) (still_vacuous _).1 (still_vacuous _).2.1
    (still_vacuous _).2.2.1 mutualism_world.2.2.2.2.2 mutualism_finite.counted
    (still_vacuous _).2.2.2

/-- In a finite world which meets the premises, that it rests from some step on cannot be
refuted, so neither arising nor ceasing recurs (`not_recurring_of_rests_unrefuted`). The proof
uses balance, dissipation and embodiment, and no decision procedure. -/
theorem premised_rests_unrefuted (finite : w.Finite)
    (premised : w.Premised) : ¬ ¬ ∃ N, w.RestsFrom N :=
  rests_unrefuted finite (premised _ (.tail _ (.head _)))
    (premised _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (Embodied.arising (premised _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))

/-! ## Selections of the premises -/

/-- The eight premises by name, for selecting among them. -/
inductive Premise
  | dependent | balanced | acting | taking | dissipative | embodied | counted | transmitting

/-- What a premise asks of a world. -/
def Premise.Holds : Premise → World → Prop
  | .dependent, w => w.Dependent
  | .balanced, w => w.Balanced
  | .acting, w => w.Acting
  | .taking, w => w.Taking
  | .dissipative, w => w.Dissipative
  | .embodied, w => w.Embodied
  | .counted, w => w.Counted
  | .transmitting, w => w.Transmitting

/-- The world meets every premise the selection `S` selects. -/
def Meets (w : World) (S : Premise → Bool) : Prop :=
  ∀ p, S p = true → p.Holds w

/-- A world meeting every premise meets every selection. -/
theorem Premised.meets {w : World} (premised : w.Premised) (S : Premise → Bool) : w.Meets S
  | .dependent, _ => premised _ (.head _)
  | .balanced, _ => premised _ (.tail _ (.head _))
  | .acting, _ => premised _ (.tail _ (.tail _ (.head _)))
  | .taking, _ => premised _ (.tail _ (.tail _ (.tail _ (.head _))))
  | .dissipative, _ => premised _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  | .embodied, _ => premised _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
  | .counted, _ =>
    premised _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
  | .transmitting, _ =>
    premised _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))

/-! ## Each binding -/

/-- A premise binds where something meets its condition, so that it does not hold
vacuously. An instance need not exclude anything the representation allows: in a queue
closed once, activity needing support and bounded transmission hold whatever is active and
whatever flows (`OnceClosedQueue.dependent_any_activity`, `transmits_any_flow`). Activity
needing support binds where an active relatum depends on a condition at a positive need;
balance where a level changes; only active relata giving, and only active relata taking,
where something taking part gives, and takes; dissipation where something taking part takes
from a closed family; embodiment where a relatum arises; a census where the world is not
finite, which says only that the census does not follow from the world being finite, not
that it does work beyond finitely many relata ever active (`rest_few`); and bounded
transmission where a descendant depends on a condition at its first standing step. -/
def Premise.Binds : Premise → World → Prop
  | .dependent, w => ∃ t f c, w.web.active t f ∧ w.web.requires t f c ∧ 0 < w.web.need t f c
  | .balanced, w => ∃ t c, w.web.level (t + 1) c ≠ w.web.level t c
  | .acting, w => ∃ t f c, f ∈ w.flow.present t ∧ 0 < w.flow.give t f c
  | .taking, w => ∃ t f c, f ∈ w.flow.present t ∧ 0 < w.flow.take t f c
  | .dissipative, w => ∃ cs t f, Distinct cs ∧ w.flow.ClosedAt cs t ∧ f ∈ w.flow.present t ∧
      0 < total cs (w.flow.take t f)
  | .embodied, w => ∃ t x, w.web.Arises t x
  | .counted, w => ¬ w.Finite
  | .transmitting, w => ∃ t x g c, w.flow.DescendsAt w.web t x g ∧ w.web.requires (t + 1) x c

/-- Every premise binds. -/
def Binds (w : World) : Prop :=
  ∀ p : Premise, p.Binds w

/-- So no finite world binds every premise. -/
theorem Finite.not_binds {w : World} (finite : w.Finite) : ¬ w.Binds :=
  fun binds => binds .counted finite

namespace Hatch

inductive Relatum where
  | food
  | parent
  | child
  | ground (n : Nat)

/-- The food stands at three at the first step and one after it, the parent at one at the
first step and nothing after, the child at nothing at the first step and one after; the
ground relata stand at nothing. -/
def level (t : Nat) : Relatum → Nat
  | .food => Novel.firstly 2 t + 1
  | .parent => Novel.firstly 1 t
  | .child => Novel.after t
  | .ground _ => 0

/-- What the parent takes: two units of food and its own unit. -/
def fed : Relatum → Nat
  | .food => 2
  | .parent => 1
  | .child => 0
  | .ground _ => 0

/-- What the parent gives: one unit to the child. -/
def toChild : Relatum → Nat
  | .food => 0
  | .parent => 0
  | .child => 1
  | .ground _ => 0

/-- Across the first step the parent takes two units of food and its own unit, and gives
the child one unit. -/
def flow : Flow Relatum Relatum where
  present
    | 0 => [.parent]
    | _ + 1 => []
  take _ x y := match x with
    | .food => 0
    | .parent => fed y
    | .child => 0
    | .ground _ => 0
  give _ x y := match x with
    | .food => 0
    | .parent => toChild y
    | .child => 0
    | .ground _ => 0

/-- The parent and the child live on the food. -/
def eats : Relatum → Prop
  | .food => False
  | .parent => True
  | .child => True
  | .ground _ => False

/-- A relatum is active while it stands. The parent and the child depend on the food at
need one; the parent draws on the food and on itself. -/
def web : Web Relatum Relatum where
  level := level
  active t x := 0 < level t x
  requires _ x y := eats x ∧ y = .food
  need _ _ _ := 1
  draws _ x y := x = .parent ∧ (y = .food ∨ y = .parent)

/-- Only the parent takes part, and only across the first step. -/
theorem taking_part : ∀ {t : Nat} {g : Relatum}, g ∈ flow.present t → t = 0 ∧ g = .parent
  | 0, _, .head _ => ⟨rfl, rfl⟩
  | 0, _, .tail _ no => nomatch no
  | _ + 1, _, no => nomatch no

/-- The food, the parent and the child. -/
abbrev kin : List Relatum :=
  [.food, .parent, .child]

theorem kin_distinct : Distinct kin :=
  ⟨fun mem => match mem with | .tail _ (.tail _ no) => (nomatch no),
   fun mem => match mem with | .tail _ no => (nomatch no), fun no => (nomatch no), trivial⟩

/-- Every step's exchange lies within the food, the parent and the child. -/
theorem closed (t : Nat) : flow.ClosedAt kin t :=
  fun f present c out => match f, taking_part present, c, out with
  | _, ⟨_, rfl⟩, .food, out => absurd (.head _) out
  | _, ⟨_, rfl⟩, .parent, out => absurd (.tail _ (.head _)) out
  | _, ⟨_, rfl⟩, .child, out => absurd (.tail _ (.tail _ (.head _))) out
  | _, ⟨_, rfl⟩, .ground _, _ => ⟨rfl, rfl⟩

/-- The food and the parent are active at the first step, the food and the child after it. -/
def alive : Nat → List Relatum
  | 0 => [.food, .parent]
  | _ + 1 => [.food, .child]

def index : Relatum → Nat
  | .food => 0
  | .parent => 0
  | .child => 0
  | .ground n => n

/-- No finite family holds every ground relatum. -/
theorem outside (cs : List Relatum) : ¬ Relatum.ground (beyond (cs.map index)) ∈ cs :=
  fun mem => beyond_not_mem _ (mem_map_of (g := index) mem)

end Hatch

/-- A parent takes food and its own unit to give its young one unit; the young comes to
stand depending on the food as the parent did, and the parent ceases. Infinitely many
ground relata stand at nothing and take no part (`hatch_idle`). -/
def hatch : World :=
  World.of Hatch.Relatum Hatch.flow Hatch.web

theorem hatch_balanced : hatch.Balanced
  | 0, .food => rfl
  | 0, .parent => rfl
  | 0, .child => rfl
  | 0, .ground _ => rfl
  | _ + 1, .food => rfl
  | _ + 1, .parent => rfl
  | _ + 1, .child => rfl
  | _ + 1, .ground _ => rfl

/-- Across the first step the parent gives the closed family one unit and takes at least
the food's two. -/
theorem hatch_dissipative : hatch.Dissipative :=
  fun cs t distinct closed f present => match t, f, Hatch.taking_part present with
  | _, _, ⟨rfl, rfl⟩ =>
    have given : total cs (hatch.flow.give 0 .parent) ≤ 1 :=
      total_le_at (a := .child) (fun b positive => match b, positive with
        | .child, _ => rfl
        | .food, positive => absurd positive (Nat.lt_irrefl 0)
        | .parent, positive => absurd positive (Nat.lt_irrefl 0)
        | .ground _, positive => absurd positive (Nat.lt_irrefl 0)) distinct
    Decidable.of_not_not fun wrong => absurd (Nat.le_of_eq (closed .parent present .food
      fun mem => wrong (Nat.le_trans (Nat.add_le_add given (sign_le_one _))
        (le_total_of_mem (q := hatch.flow.take 0 .parent) mem))).1) (Nat.not_succ_le_zero 1)

theorem hatch_counted : hatch.Counted :=
  ⟨Hatch.alive, fun
    | 0 => ⟨⟨fun mem => match mem with | .tail _ no => (nomatch no), fun no => (nomatch no),
        trivial⟩, fun
      | .food => ⟨fun _ => .head _, fun _ => Nat.zero_lt_succ _⟩
      | .parent => ⟨fun _ => .tail _ (.head _), fun _ => Nat.zero_lt_one⟩
      | .child => ⟨fun no => absurd no (Nat.lt_irrefl 0),
          fun mem => match mem with | .tail _ (.tail _ no) => nomatch no⟩
      | .ground _ => ⟨fun no => absurd no (Nat.lt_irrefl 0),
          fun mem => match mem with | .tail _ (.tail _ no) => nomatch no⟩⟩
    | _ + 1 => ⟨⟨fun mem => match mem with | .tail _ no => (nomatch no), fun no => (nomatch no),
        trivial⟩, fun
      | .food => ⟨fun _ => .head _, fun _ => Nat.zero_lt_one⟩
      | .parent => ⟨fun no => absurd no (Nat.lt_irrefl 0),
          fun mem => match mem with | .tail _ (.tail _ no) => nomatch no⟩
      | .child => ⟨fun _ => .tail _ (.head _), fun _ => Nat.zero_lt_one⟩
      | .ground _ => ⟨fun no => absurd no (Nat.lt_irrefl 0),
          fun mem => match mem with | .tail _ (.tail _ no) => nomatch no⟩⟩⟩

/-- All eight premises hold in `hatch`, and each binds: the parent depends on the food,
the food falls, the parent gives and takes, taking from the closed family of food, parent
and child, the child arises, the world is not finite, and the child depends on the food at
its first standing step as the parent did. -/
theorem hatch_binds : hatch.Premised ∧ hatch.Binds :=
  ⟨.of (fun _ _ _ c requires => match c, requires with | _, ⟨_, rfl⟩ => Nat.le_add_left 1 _)
      hatch_balanced
      (fun t f _ present _ => match t, f, Hatch.taking_part present with
        | _, _, ⟨rfl, rfl⟩ => Nat.zero_lt_one)
      (fun t f c present takes => match t, f, Hatch.taking_part present, c, takes with
        | _, _, ⟨rfl, rfl⟩, .food, _ => ⟨Nat.zero_lt_one, rfl, .inl rfl⟩
        | _, _, ⟨rfl, rfl⟩, .parent, _ => ⟨Nat.zero_lt_one, rfl, .inr rfl⟩
        | _, _, ⟨rfl, rfl⟩, .child, takes => absurd takes (Nat.lt_irrefl 0)
        | _, _, ⟨rfl, rfl⟩, .ground _, takes => absurd takes (Nat.lt_irrefl 0))
      hatch_dissipative (fun _ _ => Iff.rfl) hatch_counted
      ⟨0, fun _ _ _ g descends requires => match g, Hatch.taking_part descends.1 with
        | _, ⟨_, rfl⟩ => ⟨⟨trivial, requires.2⟩, Nat.le_refl 1⟩⟩,
   fun
    | .dependent => ⟨0, .parent, .food, Nat.zero_lt_one, ⟨trivial, rfl⟩, Nat.zero_lt_one⟩
    | .balanced => ⟨0, .food, Nat.ne_of_lt (Nat.succ_lt_succ (Nat.zero_lt_succ 1))⟩
    | .acting => ⟨0, .parent, .child, .head _, Nat.zero_lt_one⟩
    | .taking => ⟨0, .parent, .food, .head _, Nat.zero_lt_two⟩
    | .dissipative => ⟨Hatch.kin, 0, .parent, Hatch.kin_distinct, Hatch.closed 0, .head _,
        Nat.lt_of_lt_of_le Nat.zero_lt_two (le_total_of_mem (a := Hatch.Relatum.food)
          (q := hatch.flow.take 0 Hatch.Relatum.parent) (.head _))⟩
    | .embodied => ⟨0, .child, Nat.lt_irrefl 0, Nat.zero_lt_one⟩
    | .counted => fun ⟨all, _, every⟩ => Hatch.outside all (every _)
    | .transmitting => ⟨0, .child, .parent, .food,
        ⟨.head _, Nat.zero_lt_one, Nat.lt_irrefl 0, Nat.zero_lt_one⟩, ⟨trivial, rfl⟩⟩⟩

namespace FiniteHatch

/-- The food, the parent and the child, with no ground. -/
inductive Relatum where
  | food
  | parent
  | child

/-- Each as the relatum of `hatch` it is. -/
def into : Relatum → Hatch.Relatum
  | .food => .food
  | .parent => .parent
  | .child => .child

def flow : Flow Relatum Relatum where
  present
    | 0 => [.parent]
    | _ + 1 => []
  take t x y := Hatch.flow.take t (into x) (into y)
  give t x y := Hatch.flow.give t (into x) (into y)

def web : Web Relatum Relatum where
  level t x := Hatch.level t (into x)
  active t x := 0 < Hatch.level t (into x)
  requires _ x y := Hatch.eats (into x) ∧ y = .food
  need _ _ _ := 1
  draws _ x y := x = .parent ∧ (y = .food ∨ y = .parent)

theorem taking_part : ∀ {t : Nat} {g : Relatum}, g ∈ flow.present t → t = 0 ∧ g = .parent
  | 0, _, .head _ => ⟨rfl, rfl⟩
  | 0, _, .tail _ no => nomatch no
  | _ + 1, _, no => nomatch no

abbrev kin : List Relatum :=
  [.food, .parent, .child]

theorem kin_distinct : Distinct kin :=
  ⟨fun mem => match mem with | .tail _ (.tail _ no) => (nomatch no),
   fun mem => match mem with | .tail _ no => (nomatch no), fun no => (nomatch no), trivial⟩

theorem closed (t : Nat) : flow.ClosedAt kin t :=
  fun f present c out => match f, taking_part present, c, out with
  | _, ⟨_, rfl⟩, .food, out => absurd (.head _) out
  | _, ⟨_, rfl⟩, .parent, out => absurd (.tail _ (.head _)) out
  | _, ⟨_, rfl⟩, .child, out => absurd (.tail _ (.tail _ (.head _))) out

end FiniteHatch

/-- `hatch` without its ground: the parent, the food and the child alone (the fourteenth
review's probe). -/
def finiteHatch : World :=
  World.of FiniteHatch.Relatum FiniteHatch.flow FiniteHatch.web

instance finiteHatch_decided : ∀ t x, Decidable (finiteHatch.web.active t x) :=
  fun t x => Nat.decLt 0 (Hatch.level t (FiniteHatch.into x))

theorem finiteHatch_finite : finiteHatch.Finite :=
  ⟨FiniteHatch.kin, FiniteHatch.kin_distinct, fun
    | .food => .head _
    | .parent => .tail _ (.head _)
    | .child => .tail _ (.tail _ (.head _))⟩

theorem finiteHatch_balanced : finiteHatch.Balanced
  | 0, .food => rfl
  | 0, .parent => rfl
  | 0, .child => rfl
  | _ + 1, .food => rfl
  | _ + 1, .parent => rfl
  | _ + 1, .child => rfl

theorem finiteHatch_dissipative : finiteHatch.Dissipative :=
  fun cs t distinct closed f present => match t, f, FiniteHatch.taking_part present with
  | _, _, ⟨rfl, rfl⟩ =>
    have given : total cs (finiteHatch.flow.give 0 .parent) ≤ 1 :=
      total_le_at (a := .child) (fun b positive => match b, positive with
        | .child, _ => rfl
        | .food, positive => absurd positive (Nat.lt_irrefl 0)
        | .parent, positive => absurd positive (Nat.lt_irrefl 0)) distinct
    Decidable.of_not_not fun wrong => absurd (Nat.le_of_eq (closed .parent present .food
      fun mem => wrong (Nat.le_trans (Nat.add_le_add given (sign_le_one _))
        (le_total_of_mem (q := finiteHatch.flow.take 0 .parent) mem))).1)
      (Nat.not_succ_le_zero 1)

theorem finiteHatch_premised : finiteHatch.Premised :=
  .of (fun _ _ _ c requires => match c, requires with | _, ⟨_, rfl⟩ => Nat.le_add_left 1 _)
    finiteHatch_balanced
    (fun t f _ present _ => match t, f, FiniteHatch.taking_part present with
      | _, _, ⟨rfl, rfl⟩ => Nat.zero_lt_one)
    (fun t f c present takes => match t, f, FiniteHatch.taking_part present, c, takes with
      | _, _, ⟨rfl, rfl⟩, .food, _ => ⟨Nat.zero_lt_one, rfl, .inl rfl⟩
      | _, _, ⟨rfl, rfl⟩, .parent, _ => ⟨Nat.zero_lt_one, rfl, .inr rfl⟩
      | _, _, ⟨rfl, rfl⟩, .child, takes => absurd takes (Nat.lt_irrefl 0))
    finiteHatch_dissipative (fun _ _ => Iff.rfl) (Finite.counted finiteHatch_finite)
    ⟨0, fun _ _ _ g descends requires => match g, FiniteHatch.taking_part descends.1 with
      | _, ⟨_, rfl⟩ => ⟨⟨trivial, requires.2⟩, Nat.le_refl 1⟩⟩

/-- So among finite worlds only the census keeps every premise from binding: the finite hatch
meets the eight, and every premise but the census binds in it, while `hatch` binds the
census only through its idle ground. -/
theorem finiteHatch_binds_but_census :
    finiteHatch.Finite ∧ finiteHatch.Premised ∧ ¬ finiteHatch.Binds ∧
      ∀ p : Premise, p ≠ .counted → p.Binds finiteHatch :=
  ⟨finiteHatch_finite, finiteHatch_premised, Finite.not_binds finiteHatch_finite, fun
    | .dependent, _ => ⟨0, .parent, .food, Nat.zero_lt_one, ⟨trivial, rfl⟩, Nat.zero_lt_one⟩
    | .balanced, _ => ⟨0, .food, Nat.ne_of_lt (Nat.succ_lt_succ (Nat.zero_lt_succ 1))⟩
    | .acting, _ => ⟨0, .parent, .child, .head _, Nat.zero_lt_one⟩
    | .taking, _ => ⟨0, .parent, .food, .head _, Nat.zero_lt_two⟩
    | .dissipative, _ => ⟨FiniteHatch.kin, 0, .parent, FiniteHatch.kin_distinct,
        FiniteHatch.closed 0, .head _, Nat.lt_of_lt_of_le Nat.zero_lt_two
          (le_total_of_mem (a := FiniteHatch.Relatum.food)
            (q := finiteHatch.flow.take 0 FiniteHatch.Relatum.parent) (.head _))⟩
    | .embodied, _ => ⟨0, .child, Nat.lt_irrefl 0, Nat.zero_lt_one⟩
    | .counted, other => absurd rfl other
    | .transmitting, _ => ⟨0, .child, .parent, .food,
        ⟨.head _, Nat.zero_lt_one, Nat.lt_irrefl 0, Nat.zero_lt_one⟩, ⟨trivial, rfl⟩⟩⟩

/-- Only the food, the parent and the child are ever active in `hatch`, so its census is a
census of these three (`counted_of_ever`). -/
theorem hatch_ever : ∀ t x, hatch.web.active t x → x ∈ Hatch.kin
  | _, .food, _ => .head _
  | _, .parent, _ => .tail _ (.head _)
  | _, .child, _ => .tail _ (.tail _ (.head _))
  | _, .ground _, active => absurd active (Nat.lt_irrefl 0)

/-- The ground relata of `hatch` are idle: at every step each stands at nothing and is not
active, takes no part in the flow, is neither taken from nor given to, and is neither
depended on nor drawn on (the eleventh review's probe). -/
theorem hatch_idle (t n : Nat) :
    hatch.web.level t (.ground n) = 0 ∧ ¬ hatch.web.active t (.ground n) ∧
    ¬ Hatch.Relatum.ground n ∈ hatch.flow.present t ∧
    (∀ f, hatch.flow.take t f (.ground n) = 0 ∧ hatch.flow.give t f (.ground n) = 0) ∧
    (∀ f, ¬ hatch.web.requires t f (.ground n)) ∧ (∀ f, ¬ hatch.web.draws t f (.ground n)) :=
  ⟨rfl, Nat.lt_irrefl 0,
   fun mem => match t, mem with
     | 0, .tail _ no => (nomatch no)
     | _ + 1, no => (nomatch no),
   fun f => match f with
     | .food => ⟨rfl, rfl⟩
     | .parent => ⟨rfl, rfl⟩
     | .child => ⟨rfl, rfl⟩
     | .ground _ => ⟨rfl, rfl⟩,
   fun _ requires => (nomatch requires.2),
   fun _ draws => match draws.2 with
     | .inl no => (nomatch no)
     | .inr no => (nomatch no)⟩

/-! ## Complete Moore (`2^8 = 256`) premise independence -/

/-- Empty web on `Empty` relata, used as the all-satisfied neutral unit for `disjointUnion`. -/
def emptyWeb : Web Empty Empty where
  level _ x := Empty.elim x
  active _ x := Empty.elim x
  requires _ x _ := Empty.elim x
  need _ x _ := Empty.elim x
  draws _ x _ := Empty.elim x

/-- Empty world: zero relata, no flow, meeting all eight premises vacuously. -/
def empty : World :=
  World.of Empty Flow.still emptyWeb

theorem empty_enclosed (t : Nat) : empty.flow.Enclosed t :=
  ⟨[], trivial, fun _ present => nomatch present⟩

theorem empty_premised : empty.Premised :=
  .of (fun _ x => Empty.elim x) (fun _ x => Empty.elim x)
    (still_vacuous emptyWeb).1 (still_vacuous emptyWeb).2.1
    (still_vacuous emptyWeb).2.2.1 (fun x _ => Empty.elim x)
    ⟨fun _ => [], fun _ => ⟨trivial, fun x => Empty.elim x⟩⟩
    (still_vacuous emptyWeb).2.2.2

theorem empty_holds (p : Premise) : p.Holds empty :=
  empty_premised.meets (fun _ => true) p rfl

namespace ScatterAt1

/-- Twin of `Scatter.flow` whose exchange occurs at step `1` so step `0` is enclosed. -/
def flow : Flow Scatter.Relatum Scatter.Relatum where
  present
    | 1 => [.taker, .source]
    | _ => []
  take t x y := Scatter.flow.take t x y
  give t x y := Scatter.flow.give t x y

theorem present_step (t : Nat) :
    (t = 1 ∧ flow.present t = [.taker, .source]) ∨ (t ≠ 1 ∧ flow.present t = []) :=
  match t with
  | 0 => .inr ⟨Nat.zero_ne_one, rfl⟩
  | 1 => .inl ⟨rfl, rfl⟩
  | _ + 2 => .inr ⟨fun eq => Nat.noConfusion (Nat.succ.inj eq), rfl⟩

end ScatterAt1

/-- Twin of `scatter` acting at step `1`: meets every premise except `Acting`, and is enclosed
at step `0`. -/
def scatterAt1 : World :=
  World.of Scatter.Relatum ScatterAt1.flow Scatter.web

theorem scatterAt1_enclosed_zero : scatterAt1.flow.Enclosed 0 :=
  ⟨[], trivial, fun _ present => nomatch present⟩

theorem scatterAt1_but : scatterAt1.MeetsAllBut Acting :=
  .of (fun _ _ _ _ _ no => no.elim)
    (fun _ t c => match t, c with
      | 0, .taker => rfl
      | 0, .source => rfl
      | 0, .ground _ => rfl
      | 1, .taker => rfl
      | 1, .source => rfl
      | 1, .ground _ => rfl
      | _ + 2, .taker => rfl
      | _ + 2, .source => rfl
      | _ + 2, .ground _ => rfl)
    (fun ne => absurd rfl ne)
    (fun _ t f _ present takes => match t, f, present, takes with
      | 1, .taker, _, _ => ⟨Nat.zero_lt_one, rfl⟩
      | 1, .source, _, takes => absurd takes (Nat.lt_irrefl 0)
      | 1, .ground _, .tail _ (.tail _ no), _ => (nomatch no)
      | 0, _, no, _ => (nomatch no)
      | _ + 2, _, no, _ => (nomatch no))
    (fun _ cs t _ closed f present => match t, f, present with
      | 1, _, _ =>
        absurd (closed .taker (.head _) (.ground (beyond (cs.map Scatter.index)))
          (Scatter.outside cs)).1.symm Nat.zero_ne_one
      | 0, _, p => (nomatch p)
      | _ + 2, _, p => (nomatch p))
    (fun _ _ _ => Iff.rfl)
    (fun _ => ⟨fun _ => [.taker], fun _ => ⟨⟨fun no => (nomatch no), trivial⟩, fun x =>
      match x with
      | .taker => ⟨fun _ => .head _, fun _ => Nat.zero_lt_one⟩
      | .source => ⟨fun no => absurd no (Nat.lt_irrefl 0),
          fun mem => match mem with | .tail _ no => (nomatch no)⟩
      | .ground _ => ⟨fun no => absurd no (Nat.lt_irrefl 0),
          fun mem => match mem with | .tail _ no => (nomatch no)⟩⟩⟩)
    (fun _ => steady_transmitting fun _ _ => rfl)
    fun acting => Nat.lt_irrefl 0 (acting 1 .source (.ground 0) (.tail _ (.head _))
      Nat.zero_lt_one)

section DisjointUnion

private theorem mem_map_inl {α β : Type} {x : α} :
    ∀ {l : List α}, (Sum.inl x : α ⊕ β) ∈ l.map Sum.inl ↔ x ∈ l
  | [] => ⟨fun no => (nomatch no), fun no => (nomatch no)⟩
  | _ :: as =>
    ⟨fun mem => match mem with
      | .head _ => .head _
      | .tail _ mem => .tail _ (mem_map_inl (l := as).mp mem),
     fun mem => match mem with
      | .head _ => .head _
      | .tail _ mem => .tail _ (mem_map_inl (l := as).mpr mem)⟩

private theorem mem_map_inr {α β : Type} {y : β} :
    ∀ {l : List β}, (Sum.inr y : α ⊕ β) ∈ l.map Sum.inr ↔ y ∈ l
  | [] => ⟨fun no => (nomatch no), fun no => (nomatch no)⟩
  | _ :: bs =>
    ⟨fun mem => match mem with
      | .head _ => .head _
      | .tail _ mem => .tail _ (mem_map_inr (l := bs).mp mem),
     fun mem => match mem with
      | .head _ => .head _
      | .tail _ mem => .tail _ (mem_map_inr (l := bs).mpr mem)⟩

private theorem inl_not_mem_map_inr {α β : Type} {x : α} :
    ∀ {l : List β}, ¬ (Sum.inl x : α ⊕ β) ∈ l.map Sum.inr
  | _ :: bs, .tail _ mem => inl_not_mem_map_inr (l := bs) mem

private theorem inr_not_mem_map_inl {α β : Type} {y : β} :
    ∀ {l : List α}, ¬ (Sum.inr y : α ⊕ β) ∈ l.map Sum.inl
  | _ :: as, .tail _ mem => inr_not_mem_map_inl (l := as) mem

private theorem distinct_append_sum {α β : Type} :
    ∀ (l₁ : List α) (l₂ : List β),
      Distinct l₁ → Distinct l₂ → Distinct (l₁.map Sum.inl ++ l₂.map Sum.inr) := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ _h₁ d₂
    induction l₂ with
    | nil => exact trivial
    | cons _b _bs ih =>
      exact ⟨fun mem => d₂.1 (mem_map_inr.mp mem), ih d₂.2⟩
  | cons _a _as ih =>
    intro l₂ d₁ d₂
    exact ⟨fun mem => match mem_append_cases mem with
      | .inl m => d₁.1 (mem_map_inl.mp m)
      | .inr m => inl_not_mem_map_inr m, ih l₂ d₁.2 d₂⟩

private def sumLefts {α β : Type} : List (α ⊕ β) → List α
  | [] => []
  | .inl a :: cs => a :: sumLefts cs
  | .inr _ :: cs => sumLefts cs

private def sumRights {α β : Type} : List (α ⊕ β) → List β
  | [] => []
  | .inl _ :: cs => sumRights cs
  | .inr b :: cs => b :: sumRights cs

private theorem mem_sumLefts {α β : Type} {x : α} :
    ∀ {cs : List (α ⊕ β)}, x ∈ sumLefts cs ↔ Sum.inl x ∈ cs
  | [] => ⟨fun no => (nomatch no), fun no => (nomatch no)⟩
  | .inl _ :: cs =>
    ⟨fun mem => match mem with
      | .head _ => .head _
      | .tail _ m => .tail _ (mem_sumLefts (cs := cs).mp m),
     fun mem => match mem with
      | .head _ => .head _
      | .tail _ m => .tail _ (mem_sumLefts (cs := cs).mpr m)⟩
  | .inr _ :: cs =>
    ⟨fun mem => .tail _ (mem_sumLefts (cs := cs).mp mem),
     fun mem => match mem with
      | .tail _ m => mem_sumLefts (cs := cs).mpr m⟩

private theorem mem_sumRights {α β : Type} {y : β} :
    ∀ {cs : List (α ⊕ β)}, y ∈ sumRights cs ↔ Sum.inr y ∈ cs
  | [] => ⟨fun no => (nomatch no), fun no => (nomatch no)⟩
  | .inl _ :: cs =>
    ⟨fun mem => .tail _ (mem_sumRights (cs := cs).mp mem),
     fun mem => match mem with
      | .tail _ m => mem_sumRights (cs := cs).mpr m⟩
  | .inr _ :: cs =>
    ⟨fun mem => match mem with
      | .head _ => .head _
      | .tail _ m => .tail _ (mem_sumRights (cs := cs).mp m),
     fun mem => match mem with
      | .head _ => .head _
      | .tail _ m => .tail _ (mem_sumRights (cs := cs).mpr m)⟩

private theorem distinct_sumLefts {α β : Type} :
    ∀ (cs : List (α ⊕ β)), Distinct cs → Distinct (sumLefts cs)
  | [], _ => trivial
  | .inl _ :: cs, ⟨fresh, dl⟩ => ⟨fun mem => fresh (mem_sumLefts.mp mem), distinct_sumLefts cs dl⟩
  | .inr _ :: cs, ⟨_, dl⟩ => distinct_sumLefts cs dl

private theorem distinct_sumRights {α β : Type} :
    ∀ (cs : List (α ⊕ β)), Distinct cs → Distinct (sumRights cs)
  | [], _ => trivial
  | .inl _ :: cs, ⟨_, dl⟩ => distinct_sumRights cs dl
  | .inr _ :: cs, ⟨fresh, dl⟩ => ⟨fun mem => fresh (mem_sumRights.mp mem), distinct_sumRights cs dl⟩

private theorem sumLefts_append_sum {α β : Type} :
    ∀ (l₁ : List α) (l₂ : List β), sumLefts (l₁.map Sum.inl ++ l₂.map Sum.inr) = l₁ := by
  intro l₁ l₂
  induction l₁ with
  | nil =>
    induction l₂ with
    | nil => rfl
    | cons _b _bs ih => exact ih
  | cons a _as ih => exact congrArg (a :: ·) ih

private theorem total_sum_eq_left {α β : Type} (q : α ⊕ β → Nat) (q₁ : α → Nat)
    (hl : ∀ a, q (.inl a) = q₁ a) (hr : ∀ b, q (.inr b) = 0) :
    ∀ cs : List (α ⊕ β), total cs q = total (sumLefts cs) q₁
  | [] => rfl
  | .inl a :: cs =>
    (congrArg (· + total cs q) (hl a)).trans (congrArg (q₁ a + ·) (total_sum_eq_left q q₁ hl hr cs))
  | .inr b :: cs =>
    (congrArg (· + total cs q) (hr b)).trans ((Nat.zero_add _).trans (total_sum_eq_left q q₁ hl hr cs))

private theorem total_sum_eq_right {α β : Type} (q : α ⊕ β → Nat) (q₂ : β → Nat)
    (hl : ∀ a, q (.inl a) = 0) (hr : ∀ b, q (.inr b) = q₂ b) :
    ∀ cs : List (α ⊕ β), total cs q = total (sumRights cs) q₂
  | [] => rfl
  | .inl a :: cs =>
    (congrArg (· + total cs q) (hl a)).trans ((Nat.zero_add _).trans (total_sum_eq_right q q₂ hl hr cs))
  | .inr b :: cs =>
    (congrArg (· + total cs q) (hr b)).trans (congrArg (q₂ b + ·) (total_sum_eq_right q q₂ hl hr cs))

/-- Block-diagonal flow on the disjoint sum `w₁.Relatum ⊕ w₂.Relatum`. -/
def unionFlow (w₁ w₂ : World) : Flow (w₁.Relatum ⊕ w₂.Relatum) (w₁.Relatum ⊕ w₂.Relatum) where
  present t := (w₁.flow.present t).map Sum.inl ++ (w₂.flow.present t).map Sum.inr
  take t f c := match f with
    | .inl f₁ => match c with | .inl c₁ => w₁.flow.take t f₁ c₁ | .inr _ => 0
    | .inr f₂ => match c with | .inl _ => 0 | .inr c₂ => w₂.flow.take t f₂ c₂
  give t f c := match f with
    | .inl f₁ => match c with | .inl c₁ => w₁.flow.give t f₁ c₁ | .inr _ => 0
    | .inr f₂ => match c with | .inl _ => 0 | .inr c₂ => w₂.flow.give t f₂ c₂

/-- Block-diagonal web on the disjoint sum `w₁.Relatum ⊕ w₂.Relatum`. -/
def unionWeb (w₁ w₂ : World) : Web (w₁.Relatum ⊕ w₂.Relatum) (w₁.Relatum ⊕ w₂.Relatum) where
  level t x := match x with
    | .inl x₁ => w₁.web.level t x₁
    | .inr x₂ => w₂.web.level t x₂
  active t x := match x with
    | .inl x₁ => w₁.web.active t x₁
    | .inr x₂ => w₂.web.active t x₂
  requires t f c := match f with
    | .inl f₁ => match c with | .inl c₁ => w₁.web.requires t f₁ c₁ | .inr _ => False
    | .inr f₂ => match c with | .inl _ => False | .inr c₂ => w₂.web.requires t f₂ c₂
  need t f c := match f with
    | .inl f₁ => match c with | .inl c₁ => w₁.web.need t f₁ c₁ | .inr _ => 0
    | .inr f₂ => match c with | .inl _ => 0 | .inr c₂ => w₂.web.need t f₂ c₂
  draws t f c := match f with
    | .inl f₁ => match c with | .inl c₁ => w₁.web.draws t f₁ c₁ | .inr _ => False
    | .inr f₂ => match c with | .inl _ => False | .inr c₂ => w₂.web.draws t f₂ c₂

/-- Disjoint union of two worlds with zero cross-interaction. -/
def disjointUnion (w₁ w₂ : World) : World :=
  World.of (w₁.Relatum ⊕ w₂.Relatum) (unionFlow w₁ w₂) (unionWeb w₁ w₂)

private theorem union_taken_inl (w₁ w₂ : World) (t : Nat) (c₁ : w₁.Relatum) :
    (unionFlow w₁ w₂).taken t (.inl c₁) = w₁.flow.taken t c₁ := by
  change total ((w₁.flow.present t).map Sum.inl ++ (w₂.flow.present t).map Sum.inr)
    (fun f => (unionFlow w₁ w₂).take t f (.inl c₁)) = w₁.flow.taken t c₁
  rw [total_append, total_map, total_map]
  have z : total (w₂.flow.present t) (fun f₂ => (unionFlow w₁ w₂).take t (.inr f₂) (.inl c₁)) = 0 :=
    total_eq_zero fun _ _ => rfl
  exact (congrArg (_ + ·) z).trans (Nat.add_zero _)

private theorem union_taken_inr (w₁ w₂ : World) (t : Nat) (c₂ : w₂.Relatum) :
    (unionFlow w₁ w₂).taken t (.inr c₂) = w₂.flow.taken t c₂ := by
  change total ((w₁.flow.present t).map Sum.inl ++ (w₂.flow.present t).map Sum.inr)
    (fun f => (unionFlow w₁ w₂).take t f (.inr c₂)) = w₂.flow.taken t c₂
  rw [total_append, total_map, total_map]
  have z : total (w₁.flow.present t) (fun f₁ => (unionFlow w₁ w₂).take t (.inl f₁) (.inr c₂)) = 0 :=
    total_eq_zero fun _ _ => rfl
  exact (congrArg (· + _) z).trans (Nat.zero_add _)

private theorem union_given_inl (w₁ w₂ : World) (t : Nat) (c₁ : w₁.Relatum) :
    (unionFlow w₁ w₂).given t (.inl c₁) = w₁.flow.given t c₁ := by
  change total ((w₁.flow.present t).map Sum.inl ++ (w₂.flow.present t).map Sum.inr)
    (fun f => (unionFlow w₁ w₂).give t f (.inl c₁)) = w₁.flow.given t c₁
  rw [total_append, total_map, total_map]
  have z : total (w₂.flow.present t) (fun f₂ => (unionFlow w₁ w₂).give t (.inr f₂) (.inl c₁)) = 0 :=
    total_eq_zero fun _ _ => rfl
  exact (congrArg (_ + ·) z).trans (Nat.add_zero _)

private theorem union_given_inr (w₁ w₂ : World) (t : Nat) (c₂ : w₂.Relatum) :
    (unionFlow w₁ w₂).given t (.inr c₂) = w₂.flow.given t c₂ := by
  change total ((w₁.flow.present t).map Sum.inl ++ (w₂.flow.present t).map Sum.inr)
    (fun f => (unionFlow w₁ w₂).give t f (.inr c₂)) = w₂.flow.given t c₂
  rw [total_append, total_map, total_map]
  have z : total (w₁.flow.present t) (fun f₁ => (unionFlow w₁ w₂).give t (.inl f₁) (.inr c₂)) = 0 :=
    total_eq_zero fun _ _ => rfl
  exact (congrArg (· + _) z).trans (Nat.zero_add _)

theorem disjointUnion_enclosed (w₁ w₂ : World) (t : Nat)
    (e₁ : w₁.flow.Enclosed t) (e₂ : w₂.flow.Enclosed t) :
    (w₁.disjointUnion w₂).flow.Enclosed t := by
  obtain ⟨cs₁, d₁, cl₁⟩ := e₁
  obtain ⟨cs₂, d₂, cl₂⟩ := e₂
  refine ⟨cs₁.map Sum.inl ++ cs₂.map Sum.inr, distinct_append_sum cs₁ cs₂ d₁ d₂, ?_⟩
  intro f present c outside
  have ofLeft {f₁ : w₁.Relatum} (hf : f₁ ∈ w₁.flow.present t) :
      (w₁.disjointUnion w₂).flow.take t (.inl f₁) c = 0 ∧
        (w₁.disjointUnion w₂).flow.give t (.inl f₁) c = 0 :=
    match c with
    | .inl c₁ => cl₁ f₁ hf c₁ fun m => outside (mem_append_of_left _ (mem_map_inl.mpr m))
    | .inr _ => ⟨rfl, rfl⟩
  have ofRight {f₂ : w₂.Relatum} (hf : f₂ ∈ w₂.flow.present t) :
      (w₁.disjointUnion w₂).flow.take t (.inr f₂) c = 0 ∧
        (w₁.disjointUnion w₂).flow.give t (.inr f₂) c = 0 :=
    match c with
    | .inl _ => ⟨rfl, rfl⟩
    | .inr c₂ => cl₂ f₂ hf c₂ fun m => outside (mem_append_of_right _ (mem_map_inr.mpr m))
  match f, mem_append_cases present with
  | .inl _, .inl hf => exact ofLeft (mem_map_inl.mp hf)
  | .inl _, .inr hf => exact absurd hf inl_not_mem_map_inr
  | .inr _, .inl hf => exact absurd hf inr_not_mem_map_inl
  | .inr _, .inr hf => exact ofRight (mem_map_inr.mp hf)

theorem disjointUnion_dependent_iff (w₁ w₂ : World) :
    (w₁.disjointUnion w₂).Dependent ↔ w₁.Dependent ∧ w₂.Dependent := by
  constructor
  · intro dep
    exact ⟨fun t f₁ act c₁ req => dep t (.inl f₁) act (.inl c₁) req,
           fun t f₂ act c₂ req => dep t (.inr f₂) act (.inr c₂) req⟩
  · intro ⟨h₁, h₂⟩ t f act c req
    cases f <;> cases c
    · exact h₁ t _ act _ req
    · exact nomatch req
    · exact nomatch req
    · exact h₂ t _ act _ req

theorem disjointUnion_balanced_iff (w₁ w₂ : World) :
    (w₁.disjointUnion w₂).Balanced ↔ w₁.Balanced ∧ w₂.Balanced := by
  constructor
  · intro bal
    refine ⟨fun t c₁ => ?_, fun t c₂ => ?_⟩
    · have h := bal t (.inl c₁)
      change (w₁.disjointUnion w₂).web.level (t + 1) (.inl c₁) +
          (unionFlow w₁ w₂).taken t (.inl c₁) =
          (w₁.disjointUnion w₂).web.level t (.inl c₁) +
          (unionFlow w₁ w₂).given t (.inl c₁) at h
      rw [union_taken_inl, union_given_inl] at h
      exact h
    · have h := bal t (.inr c₂)
      change (w₁.disjointUnion w₂).web.level (t + 1) (.inr c₂) +
          (unionFlow w₁ w₂).taken t (.inr c₂) =
          (w₁.disjointUnion w₂).web.level t (.inr c₂) +
          (unionFlow w₁ w₂).given t (.inr c₂) at h
      rw [union_taken_inr, union_given_inr] at h
      exact h
  · intro ⟨h₁, h₂⟩ t c
    cases c with
    | inl c₁ =>
      change w₁.web.level (t + 1) c₁ + (unionFlow w₁ w₂).taken t (.inl c₁) =
        w₁.web.level t c₁ + (unionFlow w₁ w₂).given t (.inl c₁)
      rw [union_taken_inl, union_given_inl]
      exact h₁ t c₁
    | inr c₂ =>
      change w₂.web.level (t + 1) c₂ + (unionFlow w₁ w₂).taken t (.inr c₂) =
        w₂.web.level t c₂ + (unionFlow w₁ w₂).given t (.inr c₂)
      rw [union_taken_inr, union_given_inr]
      exact h₂ t c₂

theorem disjointUnion_acting_iff (w₁ w₂ : World) :
    (w₁.disjointUnion w₂).Acting ↔ w₁.Acting ∧ w₂.Acting := by
  constructor
  · intro act
    exact ⟨fun t f₁ c₁ pf pos => act t (.inl f₁) (.inl c₁) (mem_append_of_left _ (mem_map_inl.mpr pf)) pos,
           fun t f₂ c₂ pf pos => act t (.inr f₂) (.inr c₂) (mem_append_of_right _ (mem_map_inr.mpr pf)) pos⟩
  · intro ⟨h₁, h₂⟩ t f c present pos
    match f, c, mem_append_cases present with
    | .inl f₁, .inl c₁, .inl hf => exact h₁ t f₁ c₁ (mem_map_inl.mp hf) pos
    | .inl _, .inl _, .inr hf => exact absurd hf inl_not_mem_map_inr
    | .inl _, .inr _, _ => exact absurd pos (Nat.lt_irrefl 0)
    | .inr _, .inl _, _ => exact absurd pos (Nat.lt_irrefl 0)
    | .inr _, .inr _, .inl hf => exact absurd hf inr_not_mem_map_inl
    | .inr f₂, .inr c₂, .inr hf => exact h₂ t f₂ c₂ (mem_map_inr.mp hf) pos

theorem disjointUnion_taking_iff (w₁ w₂ : World) :
    (w₁.disjointUnion w₂).Taking ↔ w₁.Taking ∧ w₂.Taking := by
  constructor
  · intro tak
    exact ⟨fun t f₁ c₁ pf pos => tak t (.inl f₁) (.inl c₁) (mem_append_of_left _ (mem_map_inl.mpr pf)) pos,
           fun t f₂ c₂ pf pos => tak t (.inr f₂) (.inr c₂) (mem_append_of_right _ (mem_map_inr.mpr pf)) pos⟩
  · intro ⟨h₁, h₂⟩ t f c present pos
    match f, c, mem_append_cases present with
    | .inl f₁, .inl c₁, .inl hf => exact h₁ t f₁ c₁ (mem_map_inl.mp hf) pos
    | .inl _, .inl _, .inr hf => exact absurd hf inl_not_mem_map_inr
    | .inl _, .inr _, _ => exact absurd pos (Nat.lt_irrefl 0)
    | .inr _, .inl _, _ => exact absurd pos (Nat.lt_irrefl 0)
    | .inr _, .inr _, .inl hf => exact absurd hf inr_not_mem_map_inl
    | .inr f₂, .inr c₂, .inr hf => exact h₂ t f₂ c₂ (mem_map_inr.mp hf) pos

theorem disjointUnion_embodied_iff (w₁ w₂ : World) :
    (w₁.disjointUnion w₂).Embodied ↔ w₁.Embodied ∧ w₂.Embodied := by
  constructor
  · intro emb
    exact ⟨fun x₁ t => emb (.inl x₁) t, fun x₂ t => emb (.inr x₂) t⟩
  · intro ⟨h₁, h₂⟩ x t
    cases x with
    | inl x₁ => exact h₁ x₁ t
    | inr x₂ => exact h₂ x₂ t

theorem disjointUnion_counted_iff (w₁ w₂ : World) :
    (w₁.disjointUnion w₂).Counted ↔ w₁.Counted ∧ w₂.Counted := by
  constructor
  · intro ⟨alive, census⟩
    refine ⟨⟨fun t => sumLefts (alive t), fun t => ⟨distinct_sumLefts (alive t) (census t).1, fun x₁ => ?_⟩⟩,
            ⟨fun t => sumRights (alive t), fun t => ⟨distinct_sumRights (alive t) (census t).1, fun x₂ => ?_⟩⟩⟩
    · exact ((census t).2 (.inl x₁)).trans mem_sumLefts.symm
    · exact ((census t).2 (.inr x₂)).trans mem_sumRights.symm
  · intro ⟨⟨a₁, h₁⟩, ⟨a₂, h₂⟩⟩
    refine ⟨fun t => (a₁ t).map Sum.inl ++ (a₂ t).map Sum.inr, fun t =>
      ⟨distinct_append_sum (a₁ t) (a₂ t) (h₁ t).1 (h₂ t).1, fun x => ?_⟩⟩
    cases x with
    | inl x₁ =>
      exact ⟨fun act => mem_append_of_left _ (mem_map_inl.mpr (((h₁ t).2 x₁).mp act)),
        fun mem => match mem_append_cases mem with
          | .inl m => ((h₁ t).2 x₁).mpr (mem_map_inl.mp m)
          | .inr m => absurd m inl_not_mem_map_inr⟩
    | inr x₂ =>
      exact ⟨fun act => mem_append_of_right _ (mem_map_inr.mpr (((h₂ t).2 x₂).mp act)),
        fun mem => match mem_append_cases mem with
          | .inl m => absurd m inr_not_mem_map_inl
          | .inr m => ((h₂ t).2 x₂).mpr (mem_map_inr.mp m)⟩

theorem disjointUnion_transmitting_iff (w₁ w₂ : World) :
    (w₁.disjointUnion w₂).Transmitting ↔ w₁.Transmitting ∧ w₂.Transmitting := by
  constructor
  · intro ⟨δ, ht⟩
    refine ⟨⟨δ, fun c₁ t x₁ g₁ desc req => ?_⟩, ⟨δ, fun c₂ t x₂ g₂ desc req => ?_⟩⟩
    · have h := ht (.inl c₁) t (.inl x₁) (.inl g₁)
        ⟨mem_append_of_left _ (mem_map_inl.mpr desc.1), desc.2.1, desc.2.2⟩ req
      exact h
    · have h := ht (.inr c₂) t (.inr x₂) (.inr g₂)
        ⟨mem_append_of_right _ (mem_map_inr.mpr desc.1), desc.2.1, desc.2.2⟩ req
      exact h
  · intro ⟨⟨δ₁, h₁⟩, ⟨δ₂, h₂⟩⟩
    refine ⟨δ₁ + δ₂, fun c t x g desc req => ?_⟩
    cases c with
    | inl c₁ =>
      cases x with
      | inl x₁ =>
        cases g with
        | inl g₁ =>
          have hg : g₁ ∈ w₁.flow.present t := match mem_append_cases desc.1 with
            | .inl m => mem_map_inl.mp m
            | .inr m => absurd m inl_not_mem_map_inr
          have res := h₁ c₁ t x₁ g₁ ⟨hg, desc.2.1, desc.2.2⟩ req
          exact ⟨res.1, Nat.le_trans res.2 (Nat.add_le_add_left (Nat.le_add_right δ₁ δ₂) _)⟩
        | inr _ => exact absurd desc.2.1 (Nat.lt_irrefl 0)
      | inr _ => exact nomatch req
    | inr c₂ =>
      cases x with
      | inl _ => exact nomatch req
      | inr x₂ =>
        cases g with
        | inl _ => exact absurd desc.2.1 (Nat.lt_irrefl 0)
        | inr g₂ =>
          have hg : g₂ ∈ w₂.flow.present t := match mem_append_cases desc.1 with
            | .inl m => absurd m inr_not_mem_map_inl
            | .inr m => mem_map_inr.mp m
          have res := h₂ c₂ t x₂ g₂ ⟨hg, desc.2.1, desc.2.2⟩ req
          exact ⟨res.1, Nat.le_trans res.2 (Nat.add_le_add_left (Nat.le_add_left δ₂ δ₁) _)⟩

theorem disjointUnion_dissipative_of {w₁ w₂ : World}
    (d₁ : w₁.Dissipative) (d₂ : w₂.Dissipative) : (w₁.disjointUnion w₂).Dissipative := by
  intro cs t distinct closed f present
  have cl₁ : w₁.flow.ClosedAt (sumLefts cs) t := fun f₁ hf₁ c₁ notIn =>
    closed (.inl f₁) (mem_append_of_left _ (mem_map_inl.mpr hf₁)) (.inl c₁)
      fun m => notIn (mem_sumLefts.mpr m)
  have cl₂ : w₂.flow.ClosedAt (sumRights cs) t := fun f₂ hf₂ c₂ notIn =>
    closed (.inr f₂) (mem_append_of_right _ (mem_map_inr.mpr hf₂)) (.inr c₂)
      fun m => notIn (mem_sumRights.mpr m)
  match f, mem_append_cases present with
  | .inl f₁, .inl hf =>
    have hf₁ : f₁ ∈ w₁.flow.present t := mem_map_inl.mp hf
    have res := d₁ (sumLefts cs) t (distinct_sumLefts cs distinct) cl₁ f₁ hf₁
    have tg : total cs ((w₁.disjointUnion w₂).flow.give t (.inl f₁)) =
        total (sumLefts cs) (w₁.flow.give t f₁) :=
      total_sum_eq_left _ _ (fun _ => rfl) (fun _ => rfl) cs
    have tt : total cs ((w₁.disjointUnion w₂).flow.take t (.inl f₁)) =
        total (sumLefts cs) (w₁.flow.take t f₁) :=
      total_sum_eq_left _ _ (fun _ => rfl) (fun _ => rfl) cs
    rw [tg, tt]
    exact res
  | .inl _, .inr hf => exact absurd hf inl_not_mem_map_inr
  | .inr _, .inl hf => exact absurd hf inr_not_mem_map_inl
  | .inr f₂, .inr hf =>
    have hf₂ : f₂ ∈ w₂.flow.present t := mem_map_inr.mp hf
    have res := d₂ (sumRights cs) t (distinct_sumRights cs distinct) cl₂ f₂ hf₂
    have tg : total cs ((w₁.disjointUnion w₂).flow.give t (.inr f₂)) =
        total (sumRights cs) (w₂.flow.give t f₂) :=
      total_sum_eq_right _ _ (fun _ => rfl) (fun _ => rfl) cs
    have tt : total cs ((w₁.disjointUnion w₂).flow.take t (.inr f₂)) =
        total (sumRights cs) (w₂.flow.take t f₂) :=
      total_sum_eq_right _ _ (fun _ => rfl) (fun _ => rfl) cs
    rw [tg, tt]
    exact res

theorem disjointUnion_not_dissipative_left {w₁ w₂ : World} {t : Nat} {cs₁ : List w₁.Relatum}
    (enc₂ : w₂.flow.Enclosed t) (dist₁ : Distinct cs₁) (closed₁ : w₁.flow.ClosedAt cs₁ t)
    (notDiss₁ : ¬ w₁.flow.DissipatesOn cs₁ t) : ¬ (w₁.disjointUnion w₂).Dissipative := by
  intro diss
  obtain ⟨cs₂, dist₂, closed₂⟩ := enc₂
  let cs := cs₁.map Sum.inl ++ cs₂.map Sum.inr
  have dist : Distinct cs := distinct_append_sum cs₁ cs₂ dist₁ dist₂
  have closed : (w₁.disjointUnion w₂).flow.ClosedAt cs t := by
    intro f present c outside
    have ofLeft {f₁ : w₁.Relatum} (hf : f₁ ∈ w₁.flow.present t) :
        (w₁.disjointUnion w₂).flow.take t (.inl f₁) c = 0 ∧
          (w₁.disjointUnion w₂).flow.give t (.inl f₁) c = 0 :=
      match c with
      | .inl c₁ => closed₁ f₁ hf c₁ fun m => outside (mem_append_of_left _ (mem_map_inl.mpr m))
      | .inr _ => ⟨rfl, rfl⟩
    have ofRight {f₂ : w₂.Relatum} (hf : f₂ ∈ w₂.flow.present t) :
        (w₁.disjointUnion w₂).flow.take t (.inr f₂) c = 0 ∧
          (w₁.disjointUnion w₂).flow.give t (.inr f₂) c = 0 :=
      match c with
      | .inl _ => ⟨rfl, rfl⟩
      | .inr c₂ => closed₂ f₂ hf c₂ fun m => outside (mem_append_of_right _ (mem_map_inr.mpr m))
    match f with
    | .inl _ =>
      match mem_append_cases present with
      | .inl hf => exact ofLeft (mem_map_inl.mp hf)
      | .inr hf => exact absurd hf inl_not_mem_map_inr
    | .inr _ =>
      match mem_append_cases present with
      | .inl hf => exact absurd hf inr_not_mem_map_inl
      | .inr hf => exact ofRight (mem_map_inr.mp hf)
  apply notDiss₁
  intro f₁ hf₁
  have h := diss cs t dist closed (.inl f₁) (mem_append_of_left _ (mem_map_inl.mpr hf₁))
  have tg : total cs ((w₁.disjointUnion w₂).flow.give t (.inl f₁)) =
      total cs₁ (w₁.flow.give t f₁) :=
    (total_sum_eq_left _ _ (fun _ => rfl) (fun _ => rfl) cs).trans
      (congrArg (fun l => total l (w₁.flow.give t f₁)) (sumLefts_append_sum cs₁ cs₂))
  have tt : total cs ((w₁.disjointUnion w₂).flow.take t (.inl f₁)) =
      total cs₁ (w₁.flow.take t f₁) :=
    (total_sum_eq_left _ _ (fun _ => rfl) (fun _ => rfl) cs).trans
      (congrArg (fun l => total l (w₁.flow.take t f₁)) (sumLefts_append_sum cs₁ cs₂))
  rw [← tg, ← tt]
  exact h

theorem lossless_disjointUnion_not_dissipative {w : World} (enc : w.flow.Enclosed 0) :
    ¬ (lossless.disjointUnion w).Dissipative := by
  refine disjointUnion_not_dissipative_left enc
    (cs₁ := [Lossless.Relatum.store]) ⟨fun no => (nomatch no), trivial⟩ ?_ ?_
  · intro f present c outside
    match f, present, c, outside with
    | .drawer, _, .drawer, _ => exact ⟨rfl, rfl⟩
    | .drawer, _, .store, outside => exact absurd (.head _) outside
    | .store, .tail _ no, _, _ => exact nomatch no
  · intro diss
    exact Nat.not_succ_le_self 1 (diss .drawer (.head _))

end DisjointUnion

private theorem strained_holds : ∀ p : Premise, p.Holds strained ↔ p ≠ .dependent
  | .dependent =>
    ⟨fun dep => False.elim (Nat.not_succ_le_self 1 (dep 0 () trivial () trivial)),
     fun ne => absurd rfl ne⟩
  | .balanced => ⟨fun _ eq => Premise.noConfusion eq, fun _ _ _ => rfl⟩
  | .acting => ⟨fun _ eq => Premise.noConfusion eq, fun _ => (still_vacuous _).1⟩
  | .taking => ⟨fun _ eq => Premise.noConfusion eq, fun _ => (still_vacuous _).2.1⟩
  | .dissipative => ⟨fun _ eq => Premise.noConfusion eq, fun _ => (still_vacuous _).2.2.1⟩
  | .embodied => ⟨fun _ eq => Premise.noConfusion eq, fun _ _ _ => ⟨fun _ => Nat.zero_lt_one, fun _ => trivial⟩⟩
  | .counted => ⟨fun _ eq => Premise.noConfusion eq, fun _ => strained_finite.counted⟩
  | .transmitting => ⟨fun _ eq => Premise.noConfusion eq, fun _ => (still_vacuous _).2.2.2⟩

private theorem unbalanced_holds : ∀ p : Premise, p.Holds unbalanced ↔ p ≠ .balanced
  | .dependent => ⟨fun _ eq => Premise.noConfusion eq, fun _ => Shuttle.dependent⟩
  | .balanced => ⟨fun bal => False.elim (unbalanced_world.2.2.2.2 bal), fun ne => absurd rfl ne⟩
  | .acting => ⟨fun _ eq => Premise.noConfusion eq, fun _ => (still_vacuous _).1⟩
  | .taking => ⟨fun _ eq => Premise.noConfusion eq, fun _ => (still_vacuous _).2.1⟩
  | .dissipative => ⟨fun _ eq => Premise.noConfusion eq, fun _ => (still_vacuous _).2.2.1⟩
  | .embodied => ⟨fun _ eq => Premise.noConfusion eq, fun _ => unbalanced_world.2.2.2.1⟩
  | .counted => ⟨fun _ eq => Premise.noConfusion eq, fun _ => unbalanced_world.1.counted⟩
  | .transmitting => ⟨fun _ eq => Premise.noConfusion eq, fun _ => (still_vacuous _).2.2.2⟩

private theorem scatterAt1_holds : ∀ p : Premise, p.Holds scatterAt1 ↔ p ≠ .acting
  | .dependent => ⟨fun _ eq => Premise.noConfusion eq, fun _ _ _ _ _ no => no.elim⟩
  | .balanced => ⟨fun _ eq => Premise.noConfusion eq, fun _ t c => match t, c with
      | 0, .taker => rfl
      | 0, .source => rfl
      | 0, .ground _ => rfl
      | 1, .taker => rfl
      | 1, .source => rfl
      | 1, .ground _ => rfl
      | _ + 2, .taker => rfl
      | _ + 2, .source => rfl
      | _ + 2, .ground _ => rfl⟩
  | .acting => ⟨fun act => False.elim (scatterAt1_but.2 act), fun ne => absurd rfl ne⟩
  | .taking => ⟨fun _ eq => Premise.noConfusion eq, fun _ t f _ present takes => match t, f, present, takes with
      | 1, .taker, _, _ => ⟨Nat.zero_lt_one, rfl⟩
      | 1, .source, _, takes => absurd takes (Nat.lt_irrefl 0)
      | 1, .ground _, .tail _ (.tail _ no), _ => (nomatch no)
      | 0, _, no, _ => (nomatch no)
      | _ + 2, _, no, _ => (nomatch no)⟩
  | .dissipative => ⟨fun _ eq => Premise.noConfusion eq, fun _ cs t _ closed f present => match t, f, present with
      | 1, _, _ =>
        absurd (closed .taker (.head _) (.ground (beyond (cs.map Scatter.index)))
          (Scatter.outside cs)).1.symm Nat.zero_ne_one
      | 0, _, p => (nomatch p)
      | _ + 2, _, p => (nomatch p)⟩
  | .embodied => ⟨fun _ eq => Premise.noConfusion eq, fun _ _ _ => Iff.rfl⟩
  | .counted => ⟨fun _ eq => Premise.noConfusion eq, fun _ => ⟨fun _ => [.taker], fun _ =>
      ⟨⟨fun no => (nomatch no), trivial⟩, fun x => match x with
        | .taker => ⟨fun _ => .head _, fun _ => Nat.zero_lt_one⟩
        | .source => ⟨fun no => absurd no (Nat.lt_irrefl 0),
            fun mem => match mem with | .tail _ no => (nomatch no)⟩
        | .ground _ => ⟨fun no => absurd no (Nat.lt_irrefl 0),
            fun mem => match mem with | .tail _ no => (nomatch no)⟩⟩⟩⟩
  | .transmitting => ⟨fun _ eq => Premise.noConfusion eq, fun _ => steady_transmitting fun _ _ => rfl⟩

private theorem morsel_holds : ∀ p : Premise, p.Holds morsel ↔ p ≠ .taking
  | .dependent => ⟨fun _ eq => Premise.noConfusion eq, fun _ _ _ _ _ no => no.elim⟩
  | .balanced => ⟨fun _ eq => Premise.noConfusion eq, fun _ t c => match t, c with
      | _, .eater => rfl
      | 0, .morsel => rfl
      | _ + 1, .morsel => rfl⟩
  | .acting => ⟨fun _ eq => Premise.noConfusion eq, fun _ _ _ _ _ gives => absurd gives (Nat.lt_irrefl 0)⟩
  | .taking => ⟨fun tak => False.elim (morsel_but.2 tak), fun ne => absurd rfl ne⟩
  | .dissipative => ⟨fun _ eq => Premise.noConfusion eq, fun _ cs _ _ _ _ _ => gives_nothing (total_zero cs)⟩
  | .embodied => ⟨fun _ eq => Premise.noConfusion eq, fun _ _ _ => Iff.rfl⟩
  | .counted => ⟨fun _ eq => Premise.noConfusion eq, fun _ => morsel_finite.counted⟩
  | .transmitting => ⟨fun _ eq => Premise.noConfusion eq, fun _ => ⟨0, fun _ _ x _ descends _ =>
      match x, descends.2.2 with
      | .eater, comes => absurd Nat.zero_lt_one comes.1
      | .morsel, comes => absurd comes.2 (Nat.lt_irrefl 0)⟩⟩

private theorem lossless_holds : ∀ p : Premise, p.Holds lossless ↔ p ≠ .dissipative
  | .dependent => ⟨fun _ eq => Premise.noConfusion eq, fun _ _ _ _ _ _ => Nat.le_refl 1⟩
  | .balanced => ⟨fun _ eq => Premise.noConfusion eq, fun _ _ _ => rfl⟩
  | .acting => ⟨fun _ eq => Premise.noConfusion eq, fun _ _ _ _ _ _ => trivial⟩
  | .taking => ⟨fun _ eq => Premise.noConfusion eq, fun _ _ f c present takes =>
      match f, present, c, takes with
      | .drawer, _, .store, _ => ⟨trivial, rfl, rfl⟩
      | .drawer, _, .drawer, takes => absurd takes (Nat.lt_irrefl 0)
      | .store, .tail _ no, _, _ => (nomatch no)⟩
  | .dissipative => ⟨fun diss => False.elim (lossless_but.2 diss), fun ne => absurd rfl ne⟩
  | .embodied => ⟨fun _ eq => Premise.noConfusion eq, fun _ _ _ => ⟨fun _ => Nat.zero_lt_one, fun _ => trivial⟩⟩
  | .counted => ⟨fun _ eq => Premise.noConfusion eq, fun _ => lossless_finite.counted⟩
  | .transmitting => ⟨fun _ eq => Premise.noConfusion eq, fun _ => steady_transmitting fun _ _ => rfl⟩

private theorem latent_holds : ∀ p : Premise, p.Holds latent ↔ p ≠ .embodied
  | .dependent => ⟨fun _ eq => Premise.noConfusion eq, fun _ _ _ _ _ no => no.elim⟩
  | .balanced => ⟨fun _ eq => Premise.noConfusion eq, fun _ _ _ => rfl⟩
  | .acting => ⟨fun _ eq => Premise.noConfusion eq, fun _ => (still_vacuous _).1⟩
  | .taking => ⟨fun _ eq => Premise.noConfusion eq, fun _ => (still_vacuous _).2.1⟩
  | .dissipative => ⟨fun _ eq => Premise.noConfusion eq, fun _ => (still_vacuous _).2.2.1⟩
  | .embodied => ⟨fun emb => False.elim (latent_but.2 emb), fun ne => absurd rfl ne⟩
  | .counted => ⟨fun _ eq => Premise.noConfusion eq, fun _ => latent_finite.counted⟩
  | .transmitting => ⟨fun _ eq => Premise.noConfusion eq, fun _ => (still_vacuous _).2.2.2⟩

private theorem multitude_holds : ∀ p : Premise, p.Holds multitude ↔ p ≠ .counted
  | .dependent => ⟨fun _ eq => Premise.noConfusion eq, fun _ _ _ _ _ no => no.elim⟩
  | .balanced => ⟨fun _ eq => Premise.noConfusion eq, fun _ _ _ => rfl⟩
  | .acting => ⟨fun _ eq => Premise.noConfusion eq, fun _ => (still_vacuous _).1⟩
  | .taking => ⟨fun _ eq => Premise.noConfusion eq, fun _ => (still_vacuous _).2.1⟩
  | .dissipative => ⟨fun _ eq => Premise.noConfusion eq, fun _ => (still_vacuous _).2.2.1⟩
  | .embodied => ⟨fun _ eq => Premise.noConfusion eq, fun _ _ _ => ⟨fun _ => Nat.zero_lt_one, fun _ => trivial⟩⟩
  | .counted => ⟨fun cnt => False.elim (multitude_but.2 cnt), fun ne => absurd rfl ne⟩
  | .transmitting => ⟨fun _ eq => Premise.noConfusion eq, fun _ => (still_vacuous _).2.2.2⟩

private theorem novel_holds : ∀ p : Premise, p.Holds novel ↔ p ≠ .transmitting
  | .dependent => ⟨fun _ eq => Premise.noConfusion eq, fun _ _ f _ c requires => match f, c, requires with
      | .child, .parent, _ => Nat.le_refl 1
      | .child, .fuel, no => (nomatch no)
      | .child, .child, no => (nomatch no)
      | .parent, _, no => no.elim
      | .fuel, _, no => no.elim⟩
  | .balanced => ⟨fun _ eq => Premise.noConfusion eq, fun _ t c => match t, c with
      | _, .parent => rfl
      | 0, .fuel => rfl
      | _ + 1, .fuel => rfl
      | 0, .child => rfl
      | _ + 1, .child => rfl⟩
  | .acting => ⟨fun _ eq => Premise.noConfusion eq, fun _ _ f _ present _ => match f, present with
      | .parent, _ => Nat.zero_lt_one
      | .fuel, .tail _ no => (nomatch no)
      | .child, .tail _ no => (nomatch no)⟩
  | .taking => ⟨fun _ eq => Premise.noConfusion eq, fun _ _ f c present takes =>
      match f, present, c, takes with
      | .parent, _, .fuel, _ => ⟨Nat.zero_lt_one, rfl, rfl⟩
      | .parent, _, .parent, takes => absurd takes (Nat.lt_irrefl 0)
      | .parent, _, .child, takes => absurd takes (Nat.lt_irrefl 0)
      | .fuel, .tail _ no, _, _ => (nomatch no)
      | .child, .tail _ no, _, _ => (nomatch no)⟩
  | .dissipative => ⟨fun _ eq => Premise.noConfusion eq, fun _ => novel_dissipative⟩
  | .embodied => ⟨fun _ eq => Premise.noConfusion eq, fun _ _ _ => Iff.rfl⟩
  | .counted => ⟨fun _ eq => Premise.noConfusion eq, fun _ => novel_finite.counted⟩
  | .transmitting => ⟨fun tr => False.elim (novel_but.2 tr), fun ne => absurd rfl ne⟩

private theorem if_empty_holds_of_holds_iff {p q : Premise} {w : World}
    (hw : ∀ r : Premise, r.Holds w ↔ r ≠ q) (b : Bool) :
    p.Holds (if b then empty else w) ↔ (p = q → b = true) := by
  cases b with
  | false =>
    change p.Holds w ↔ (p = q → false = true)
    refine (hw p).trans ⟨fun ne eq => absurd eq ne, fun f eq => Bool.noConfusion (f eq)⟩
  | true =>
    change p.Holds empty ↔ (p = q → true = true)
    exact ⟨fun _ _ => rfl, fun _ => empty_holds p⟩

private theorem disjointUnion_holds_of_ne_dissipative (w₁ w₂ : World) :
    ∀ {p : Premise}, p ≠ .dissipative → (p.Holds (w₁.disjointUnion w₂) ↔ p.Holds w₁ ∧ p.Holds w₂)
  | .dependent, _ => disjointUnion_dependent_iff w₁ w₂
  | .balanced, _ => disjointUnion_balanced_iff w₁ w₂
  | .acting, _ => disjointUnion_acting_iff w₁ w₂
  | .taking, _ => disjointUnion_taking_iff w₁ w₂
  | .dissipative, ne => absurd rfl ne
  | .embodied, _ => disjointUnion_embodied_iff w₁ w₂
  | .counted, _ => disjointUnion_counted_iff w₁ w₂
  | .transmitting, _ => disjointUnion_transmitting_iff w₁ w₂

private theorem strained_enclosed_zero : strained.flow.Enclosed 0 :=
  ⟨[], trivial, fun _ present => (nomatch present)⟩

private theorem unbalanced_enclosed_zero : unbalanced.flow.Enclosed 0 :=
  ⟨[], trivial, fun _ present => (nomatch present)⟩

private theorem latent_enclosed_zero : latent.flow.Enclosed 0 :=
  ⟨[], trivial, fun _ present => (nomatch present)⟩

private theorem multitude_enclosed_zero : multitude.flow.Enclosed 0 :=
  ⟨[], trivial, fun _ present => (nomatch present)⟩

private theorem enclosed_if_empty {w : World} (h : w.flow.Enclosed 0) :
    ∀ b : Bool, (if b then empty else w).flow.Enclosed 0
  | false => h
  | true => empty_enclosed 0

private theorem iff_and_congr {A B C D : Prop} (h1 : A ↔ C) (h2 : B ↔ D) : (A ∧ B) ↔ (C ∧ D) :=
  ⟨fun h => ⟨h1.mp h.1, h2.mp h.2⟩, fun h => ⟨h1.mpr h.1, h2.mpr h.2⟩⟩

/-- **Complete Moore (`2^8 = 256`) independence of the eight premises (`Premise`):**
For every Boolean selection `sel : Premise → Bool`, there exists a constructively built `World`
holding each premise `p` if and only if `sel p = true`. Uses zero axioms (`[]`). -/
theorem moore_complete_independence (sel : Premise → Bool) :
    ∃ w : World, ∀ p : Premise, p.Holds w ↔ sel p = true := by
  let w₀ : World := if sel .dissipative then empty else lossless
  let w₁ : World := if sel .dependent then empty else strained
  let w₂ : World := if sel .balanced then empty else unbalanced
  let w₃ : World := if sel .acting then empty else scatterAt1
  let w₄ : World := if sel .taking then empty else morsel
  let w₅ : World := if sel .embodied then empty else latent
  let w₆ : World := if sel .counted then empty else multitude
  let w₇ : World := if sel .transmitting then empty else novel
  let wRest := w₁.disjointUnion (w₂.disjointUnion (w₃.disjointUnion
    (w₄.disjointUnion (w₅.disjointUnion (w₆.disjointUnion w₇)))))
  let w := w₀.disjointUnion wRest
  have encRest : wRest.flow.Enclosed 0 :=
    disjointUnion_enclosed _ _ 0 (enclosed_if_empty strained_enclosed_zero (sel .dependent))
      (disjointUnion_enclosed _ _ 0 (enclosed_if_empty unbalanced_enclosed_zero (sel .balanced))
        (disjointUnion_enclosed _ _ 0 (enclosed_if_empty scatterAt1_enclosed_zero (sel .acting))
          (disjointUnion_enclosed _ _ 0 (enclosed_if_empty (morsel_finite.enclosed 0) (sel .taking))
            (disjointUnion_enclosed _ _ 0 (enclosed_if_empty latent_enclosed_zero (sel .embodied))
              (disjointUnion_enclosed _ _ 0 (enclosed_if_empty multitude_enclosed_zero (sel .counted))
                (enclosed_if_empty (novel_finite.enclosed 0) (sel .transmitting)))))))
  refine ⟨w, fun p => ?_⟩
  have splitNe {q : Premise} (hne : q ≠ .dissipative) :
      q.Holds w ↔
        (q.Holds w₀ ∧ q.Holds w₁ ∧ q.Holds w₂ ∧ q.Holds w₃ ∧
          q.Holds w₄ ∧ q.Holds w₅ ∧ q.Holds w₆ ∧ q.Holds w₇) :=
    (disjointUnion_holds_of_ne_dissipative _ _ hne).trans
      (iff_and_congr Iff.rfl
        ((disjointUnion_holds_of_ne_dissipative _ _ hne).trans
          (iff_and_congr Iff.rfl
            ((disjointUnion_holds_of_ne_dissipative _ _ hne).trans
              (iff_and_congr Iff.rfl
                ((disjointUnion_holds_of_ne_dissipative _ _ hne).trans
                  (iff_and_congr Iff.rfl
                    ((disjointUnion_holds_of_ne_dissipative _ _ hne).trans
                      (iff_and_congr Iff.rfl
                        ((disjointUnion_holds_of_ne_dissipative _ _ hne).trans
                          (iff_and_congr Iff.rfl
                            (disjointUnion_holds_of_ne_dissipative _ _ hne))))))))))))
  have impNe {q : Premise} (hne : q ≠ .dissipative) :
      q.Holds w ↔
        ((q = .dissipative → sel .dissipative = true) ∧
          (q = .dependent → sel .dependent = true) ∧
          (q = .balanced → sel .balanced = true) ∧
          (q = .acting → sel .acting = true) ∧
          (q = .taking → sel .taking = true) ∧
          (q = .embodied → sel .embodied = true) ∧
          (q = .counted → sel .counted = true) ∧
          (q = .transmitting → sel .transmitting = true)) :=
    (splitNe hne).trans
      (iff_and_congr (if_empty_holds_of_holds_iff lossless_holds (sel .dissipative))
        (iff_and_congr (if_empty_holds_of_holds_iff strained_holds (sel .dependent))
          (iff_and_congr (if_empty_holds_of_holds_iff unbalanced_holds (sel .balanced))
            (iff_and_congr (if_empty_holds_of_holds_iff scatterAt1_holds (sel .acting))
              (iff_and_congr (if_empty_holds_of_holds_iff morsel_holds (sel .taking))
                (iff_and_congr (if_empty_holds_of_holds_iff latent_holds (sel .embodied))
                  (iff_and_congr (if_empty_holds_of_holds_iff multitude_holds (sel .counted))
                    (if_empty_holds_of_holds_iff novel_holds (sel .transmitting)))))))))
  cases p with
  | dissipative =>
    cases hd : sel .dissipative with
    | false =>
      have hnot := lossless_disjointUnion_not_dissipative encRest
      have hw0 : w₀ = lossless := by
        change (if sel .dissipative = true then empty else lossless) = lossless
        rw [hd]
        exact if_neg Bool.false_ne_true
      exact ⟨fun hw => by
          change w.Dissipative at hw
          dsimp only [w] at hw
          rw [hw0] at hw
          exact absurd hw hnot,
        fun h => Bool.noConfusion h⟩
    | true =>
      have d₀ : w₀.Dissipative := by
        change (if sel .dissipative = true then empty else lossless).Dissipative
        rw [if_pos hd]
        exact empty_holds .dissipative
      have d₁ : w₁.Dissipative :=
        (if_empty_holds_of_holds_iff (p := .dissipative) strained_holds (sel .dependent)).mpr
          fun eq => Premise.noConfusion eq
      have d₂ : w₂.Dissipative :=
        (if_empty_holds_of_holds_iff (p := .dissipative) unbalanced_holds (sel .balanced)).mpr
          fun eq => Premise.noConfusion eq
      have d₃ : w₃.Dissipative :=
        (if_empty_holds_of_holds_iff (p := .dissipative) scatterAt1_holds (sel .acting)).mpr
          fun eq => Premise.noConfusion eq
      have d₄ : w₄.Dissipative :=
        (if_empty_holds_of_holds_iff (p := .dissipative) morsel_holds (sel .taking)).mpr
          fun eq => Premise.noConfusion eq
      have d₅ : w₅.Dissipative :=
        (if_empty_holds_of_holds_iff (p := .dissipative) latent_holds (sel .embodied)).mpr
          fun eq => Premise.noConfusion eq
      have d₆ : w₆.Dissipative :=
        (if_empty_holds_of_holds_iff (p := .dissipative) multitude_holds (sel .counted)).mpr
          fun eq => Premise.noConfusion eq
      have d₇ : w₇.Dissipative :=
        (if_empty_holds_of_holds_iff (p := .dissipative) novel_holds (sel .transmitting)).mpr
          fun eq => Premise.noConfusion eq
      have dall : w.Dissipative :=
        disjointUnion_dissipative_of d₀
          (disjointUnion_dissipative_of d₁
            (disjointUnion_dissipative_of d₂
              (disjointUnion_dissipative_of d₃
                (disjointUnion_dissipative_of d₄
                  (disjointUnion_dissipative_of d₅
                    (disjointUnion_dissipative_of d₆ d₇))))))
      exact ⟨fun _ => rfl, fun _ => dall⟩
  | dependent | balanced | acting | taking | embodied | counted | transmitting =>
    refine (impNe (fun eq => Premise.noConfusion eq)).trans ⟨fun h => ?_, fun hb => ?_⟩
    · first
      | exact h.2.1 rfl
      | exact h.2.2.1 rfl
      | exact h.2.2.2.1 rfl
      | exact h.2.2.2.2.1 rfl
      | exact h.2.2.2.2.2.1 rfl
      | exact h.2.2.2.2.2.2.1 rfl
      | exact h.2.2.2.2.2.2.2 rfl
    · exact ⟨fun eq => Premise.noConfusion eq,
        fun h => by first | (cases h; exact hb) | exact Premise.noConfusion h,
        fun h => by first | (cases h; exact hb) | exact Premise.noConfusion h,
        fun h => by first | (cases h; exact hb) | exact Premise.noConfusion h,
        fun h => by first | (cases h; exact hb) | exact Premise.noConfusion h,
        fun h => by first | (cases h; exact hb) | exact Premise.noConfusion h,
        fun h => by first | (cases h; exact hb) | exact Premise.noConfusion h,
        fun h => by first | (cases h; exact hb) | exact Premise.noConfusion h⟩

end World

end Becoming
