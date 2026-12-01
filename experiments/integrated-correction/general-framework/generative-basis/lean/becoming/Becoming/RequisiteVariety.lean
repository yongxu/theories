import Becoming.Kernel.FiniteCounting
import Becoming.Likeness
import Becoming.CommonResponse
import Becoming.Blanket

/-!
# Requisite variety, and what holding a sensed value needs (`Becoming.RequisiteVariety`)

A regulator meets each disturbance with a response, and the pair gives an outcome. Ashby's premise
on the table of outcomes is that no response gives one outcome at two disturbances
(`ColumnsApart`; `ColumnsApartOn` asks it only of the disturbances listed). This module proves four
things about such regulators. The laws use no choice, no decision and no probability; the witness
tables (`mark`, `attain`, `attained`, `Ramp`) use decidable equality.

* **Ashby's count** (`outcomes_times_readings`, and `outcomes_times_responses` at the response
  itself). Where no column repeats an outcome among a list `ds` of disturbances without repetition,
  whose outcomes lie in `os` and whose readings (or responses) lie in `ys`, `ds` is no longer than
  `os.length * ys.length`. The proof is a case of the kernel's
  `Kernel.FiniteCounting.no_injective_into_shorter_list`, at the map sending a disturbance to its
  outcome and reading, into `pairsOf os ys`, whose length is the product (`length_pairsOf`). Holding
  the outcome at one value, the readings need as many values as there are disturbances
  (`held_needs_readings`). The bound is attained at every pair of sizes (`attained`, through
  `distinct_pairsOf`). One table without the column premise breaks the count, `held_needs_readings`
  and the conclusion of `held_responds_apart` and `held_reads_apart` (`columns_needed`).
* **Where no column repeats an outcome, a held outcome makes the response a one-to-one copy of the
  disturbance** (`held_responds_apart`, `held_reads_apart`). The covering law of `CommonResponse` is
  read at regulation: where each act is acceptable at one situation at most, a reading supports a
  common response exactly where it tells every two situations apart (`common_response_iff_apart`,
  the dual of `«遍定应共应当且仅当同读同应»`, which assumes one act per situation). A regulator
  holding the outcome at `o` is such a reading, by `«依读而应则共应»`.
* **Holding what is sensed: the sensory step is a table.** On a blanketed law (`Blanket.Blanketed`),
  take a regulator whose whole sensory part is the held quantity: `HeldAt b o x` says the sensed value
  is `o` at every step after the start. At a sensed value `s`, the sensory step is a table in which
  the world's part is the disturbance, the active part the response and the next sensed value the
  outcome. Where no column of that table repeats a sensed value at the held value `o`, the active part
  at held steps fixes the world's part (`active_is_model`), and over steps at which the sensed value
  is `o` before and after and the world's parts differ, the active part takes at least as many values
  (`held_needs_actives`, a case of `held_needs_readings` at that table). That count needs holding,
  as every other fact of the course, only at the steps it lists, so a finite record can refute that a
  course held `o` there with fewer active values. Where no column repeats at any sensed value, the
  blanket's course fixes the world's start (`detects_of_apart`).
* **Holding what is sensed needs a model in the regulator, and an unlisted regulator against an open
  world.** Where the blanket's course fixes the world's start (`Detects`), two held courses from one
  internal, sensory and active state have one world (`held_world_through_agent`, through
  `Blanket.Blanketed.agent_through_sensory`). At any two held steps, equal internal and active parts
  give equal world parts (`model_of_held`): across every course holding `o`, the regulator's internal
  and active parts at held steps determine the world's part. This functional relation, read as a
  function `π` on held configurations (none is constructed), carries the regulator's step under the
  held value onto the world's step (`model_steps`). Where the world's part never returns, the pair of
  the regulator's internal and active parts never returns (`agent_new`). So within any window of
  `is.length * as.length + 1` held steps on which the world's part does not return, the regulator's
  internal part leaves `is` or its active part leaves `as` (`held_leaves_list_within`, through the
  stock pigeonhole `Becoming.revisits_within`; holding is used at every later step, through
  `Detects`); and against a world that never returns, no pair of lists holds the regulator's parts
  (`unreturning_needs_unlisted_agent`, a case of the kernel's `Kernel.FiniteCounting.stock_unheld` at
  equality). `Ramp` meets every premise with a counter regulator whose internal part equals the
  world's at every step; `detects_needed` and `held_needed` meet every premise but `Detects`, or but
  holding, with a regulator in `[()]` beside an open world, so each of the two does work.

**Standing.** Short compositions: `outcomes_times_readings` (one call of
`no_injective_into_shorter_list`), `outcomes_times_responses`, `held_needs_readings`,
`common_response_iff_apart` (its backward direction is `«静之共应当且仅当遍»` carried by
`«共应之细»`), `held_responds_apart`, `held_reads_apart`, `held_needs_actives` (one call of
`held_needs_readings`), `held_world_through_agent`, `held_from` (through `Law.orbit_add`),
`model_of_held`, `model_steps`, `agent_new`, `held_leaves_list_within` (one call of
`revisits_within`) and `unreturning_needs_unlisted_agent`. Most of the work of
`held_world_through_agent` lies in the premise `Detects`, which assumes the world observable through
the blanket; `detects_of_apart` gives a one-step condition that meets it. `held_responds_apart` calls
the covering law (`«依读而应则共应»`, `common_response_iff_apart`), a join by proof term that the
conclusion does not need: a two-line direct proof from `ColumnsApart` exists. `model_steps` adds to
`model_of_held` only the determinism of the step. Witnesses: `attained`, `columns_needed`,
`detects_needed`, `held_needed` and `Ramp`; the table `mark` with the identity as reading and response
meets every premise of section 3 at every type with decidable equality (`mark_apart`, `mark_self`).
New helpers on lists: the converse membership of `pairedWith` and `pairsOf`, and `distinct_pairsOf`.

**Readings** [AI reading]. `outcomes_times_readings` is Ashby's law of requisite variety (Ashby
1956, ch. 11) in counting form, under his premise that no column of the table repeats an outcome:
outcomes reached times responses (or readings) is at least the disturbances. Its sequence form, `k`
disturbances indexed by `Nat`, has the shape of `Law.distinct_within`, of which Landauer's count
`Law.Lossless.narrowing_spreads` is a case; the two are not joined here by proof term. The entropy
form of Ashby's law is not proved. `held_needs_actives` is that count read at the sensory step of a
regulator holding what it senses: its active part needs the variety of the worlds it meets while
holding. `held_responds_apart` is the deterministic content of "the regulator is an image of the
disturbance"; the good-regulator theorem of Conant and Ashby (1970) concerns the simplest optimal
regulator, and neither optimality nor simplicity is proved here. `model_of_held` with `model_steps`
is a deterministic, possibilistic form of the necessity half of the internal model principle
(Francis and Wonham 1976), for a regulator whose whole sensory part is the held quantity, with no
linear systems and no robustness. The model is a functional relation from the regulator's parts at
held steps to the world's part, read as a function on held configurations only (none is
constructed); `model_steps` states the square in which the
regulator's step under the held value, read through it, is the world's step. In the principle the
exosystem runs on its own; here the world's step takes the regulator's active part.
`Becoming.InternalModel`, which imports this module, goes on from the same premises: where the
sensed value stays at one value from step one, the regulator's internal and active parts run by
one map that reads nothing of the world (`held_runs_frozen`); where the blanket also detects the
world, equal states of that run carry equal world parts (`world_of_frozen`, a call of
`model_of_held`); and, still where the blanket detects the world and the sensed value is held,
for a world that steps by itself, with the regulator's parts listed and their equality decided,
the regulator's step on the states it reaches factors through a constructed reading into the
world's step (`listed_model_factors`). Sufficiency, robustness and linear systems are not proved
there either. A feedforward
regulator, which senses the disturbance, falls under the count and `held_reads_apart` instead: its
reading must be faithful; `model_of_held`, whose regulator senses only what it holds, does not speak
of it. `held_leaves_list_within` and `unreturning_needs_unlisted_agent` are the discrete counterpart
of needing an unbounded integrator against an unbounded drift; by recognition, not by proof term,
they are the open-course blindness of row SY's unlanded `ReturnInReadings` (`blind_from_every_step`,
`not_injective_on_open_course`) read at the regulator's parts, and they sit beside
`Law.Lossless.reset_unlisted`, which likewise needs a whole that no list holds. These are readings,
not containments.

**Modelling choices.** A table `outcome : D → R → O`; finite variety as a list without repetition;
discrete synchronous steps on the blanket's four parts, as in `Becoming.Blanket`. Every declaration
has an empty axiom report.
-/

namespace Becoming

namespace RequisiteVariety

/-! ## 1. Ashby's count -/

/-- **No column repeats an outcome.** Under each response, the outcome tells disturbances apart:
no response gives one outcome at two disturbances. -/
def ColumnsApart {D R O : Type} (outcome : D → R → O) : Prop :=
  ∀ r d d', outcome d r = outcome d' r → d = d'

/-- **No column repeats an outcome among the listed disturbances**: no response gives one outcome
at two members of `ds`. `ColumnsApart` gives it at every list. -/
def ColumnsApartOn {D R O : Type} (outcome : D → R → O) (ds : List D) : Prop :=
  ∀ r d d', d ∈ ds → d' ∈ ds → outcome d r = outcome d' r → d = d'

/-- **Ashby's law of requisite variety, counting form, at the regulator's reading.** Where no column
of the table `outcome` repeats an outcome among a list `ds` of disturbances without repetition, a
regulator reading each disturbance by `read` and responding by `respond` meets `ds` with outcomes in
`os` and readings in `ys` only if `ds` is no longer than `os.length * ys.length`. A case of the
kernel's `Kernel.FiniteCounting.no_injective_into_shorter_list` at the map sending a disturbance to
its outcome and its reading, into `pairsOf os ys` (`length_pairsOf`). -/
theorem outcomes_times_readings {D R O Y : Type} {outcome : D → R → O} {ds : List D}
    (apart : ColumnsApartOn outcome ds) (read : D → Y) (respond : Y → R)
    (distinct : Distinct ds) {os : List O} {ys : List Y}
    (inO : ∀ d, d ∈ ds → outcome d (respond (read d)) ∈ os)
    (inY : ∀ d, d ∈ ds → read d ∈ ys) :
    ¬ os.length * ys.length < ds.length := fun beyond =>
  Kernel.FiniteCounting.no_injective_into_shorter_list (ys := pairsOf os ys) distinct
    (fun d => (outcome d (respond (read d)), read d))
    (fun d mem => mem_pairsOf (inO d mem) (inY d mem))
    (fun d d' mem mem' same =>
      apart (respond (read d)) d d' mem mem'
        ((congrArg Prod.fst same).trans
          (congrArg (fun y => outcome d' (respond y)) (congrArg Prod.snd same).symm)))
    (Nat.lt_of_le_of_lt (Nat.le_of_eq ((length_pairsOf ys os).trans (Nat.mul_comm _ _))) beyond)

/-- **Ashby's count at the responses.** Where no column repeats an outcome among a list of
disturbances without repetition, met by responses `ρ` in `rs` with outcomes in `os`, the list is no
longer than `os.length * rs.length`: `outcomes_times_readings` with the response as the reading. -/
theorem outcomes_times_responses {D R O : Type} {outcome : D → R → O} {ds : List D}
    (apart : ColumnsApartOn outcome ds) (ρ : D → R) (distinct : Distinct ds)
    {os : List O} {rs : List R} (inO : ∀ d, d ∈ ds → outcome d (ρ d) ∈ os)
    (inR : ∀ d, d ∈ ds → ρ d ∈ rs) : ¬ os.length * rs.length < ds.length :=
  outcomes_times_readings apart ρ id distinct inO inR

/-- **Holding the outcome at one value, the readings need the disturbances' number.** Where no
column repeats an outcome among a list of disturbances without repetition, and the regulator gives
the outcome `o` at each of them, the list is no longer than a list `ys` holding their readings:
`outcomes_times_readings` at `os := [o]`. -/
theorem held_needs_readings {D R O Y : Type} {outcome : D → R → O} {ds : List D}
    (apart : ColumnsApartOn outcome ds) (read : D → Y) (respond : Y → R) {o : O}
    (held : ∀ d, d ∈ ds → outcome d (respond (read d)) = o) (distinct : Distinct ds)
    {ys : List Y} (inY : ∀ d, d ∈ ds → read d ∈ ys) : ¬ ys.length < ds.length := fun short =>
  outcomes_times_readings apart read respond distinct (os := [o])
    (fun d mem => Eq.subst (motive := fun v => v ∈ [o]) (held d mem).symm (.head []))
    inY (Nat.lt_of_le_of_lt (Nat.le_of_eq (Nat.one_mul ys.length)) short)

/-! ## 2. The bound is attained, and needs its premise -/

/-- The value `mark` takes, by the case of a decision whether `s` is `r`. -/
def markBy {R : Type} (s r : R) : Decidable (s = r) → Option R
  | isTrue _ => none
  | isFalse _ => some s

/-- **The disturbance left after a response**: nothing where the response `r` matches the
disturbance `s`, and `s` itself otherwise. -/
def mark {R : Type} [DecidableEq R] (s r : R) : Option R := markBy s r (decEq s r)

theorem markBy_self {R : Type} (s : R) : ∀ p : Decidable (s = s), markBy s s p = none
  | isTrue _ => rfl
  | isFalse ne => absurd rfl ne

/-- The matching response leaves nothing. -/
theorem mark_self {R : Type} [DecidableEq R] (s : R) : mark s s = none :=
  markBy_self s (decEq s s)

theorem markBy_apart {R : Type} {r s s' : R} :
    ∀ (p : Decidable (s = r)) (p' : Decidable (s' = r)), markBy s r p = markBy s' r p' → s = s'
  | isTrue e, isTrue e', _ => e.trans e'.symm
  | isTrue _, isFalse _, same => absurd same ListTests.none_ne_some
  | isFalse _, isTrue _, same => absurd same.symm ListTests.none_ne_some
  | isFalse _, isFalse _, same => Option.some.inj same

/-- **Under one response, what is left tells disturbances apart**: no column of `mark` repeats an
outcome. -/
theorem mark_apart {R : Type} [DecidableEq R] (r : R) : ∀ s s', mark s r = mark s' r → s = s' :=
  fun s s' => markBy_apart (decEq s r) (decEq s' r)

/-- The table of the attained bound: a disturbance is a block and a residue; the outcome is the
block with what the response leaves of the residue. -/
def attain {B R : Type} [DecidableEq R] (d : B × R) (r : R) : B × Option R := (d.1, mark d.2 r)

/-- No column of `attain` repeats an outcome. -/
theorem attain_apart {B R : Type} [DecidableEq R] : ColumnsApart (attain (B := B) (R := R)) :=
  fun r _ _ same =>
    have first := congrArg Prod.fst same
    have second := congrArg Prod.snd same
    Prod.ext first (mark_apart r _ _ second)

/-- A member of the pairs of `b` before `rest` is a pair of `b` or a member of `rest`. -/
theorem mem_pairedWith_cases {B R : Type} {b : B} {x : B × R} {rest : List (B × R)} :
    ∀ {m : List R}, x ∈ pairedWith b m rest → (x.1 = b ∧ x.2 ∈ m) ∨ x ∈ rest
  | [], mem => .inr mem
  | c :: m, mem => match mem_cons_cases mem with
    | .inl same => .inl ⟨congrArg Prod.fst same,
        Eq.subst (motive := fun v => v ∈ c :: m) (congrArg Prod.snd same).symm (.head m)⟩
    | .inr inner => match mem_pairedWith_cases inner with
      | .inl ⟨first, second⟩ => .inl ⟨first, .tail c second⟩
      | .inr inRest => .inr inRest

/-- **A member of `pairsOf l m` pairs a member of `l` with a member of `m`**, the converse of
`mem_pairsOf`. -/
theorem mem_pairsOf_cases {B R : Type} {x : B × R} :
    ∀ {l : List B} {m : List R}, x ∈ pairsOf l m → x.1 ∈ l ∧ x.2 ∈ m
  | [], _, mem => absurd mem ListTests.not_mem_nil
  | b :: l, _, mem => match mem_pairedWith_cases mem with
    | .inl ⟨first, second⟩ =>
      ⟨Eq.subst (motive := fun v => v ∈ b :: l) first.symm (.head l), second⟩
    | .inr inRest => match mem_pairsOf_cases inRest with
      | ⟨first, second⟩ => ⟨.tail b first, second⟩

theorem distinct_pairedWith {B R : Type} {b : B} {rest : List (B × R)}
    (fresh : ∀ x, x ∈ rest → x.1 ≠ b) (restDistinct : Distinct rest) :
    ∀ {m : List R}, Distinct m → Distinct (pairedWith b m rest)
  | [], _ => restDistinct
  | _ :: _, ⟨outside, inner⟩ =>
    ⟨fun mem => match mem_pairedWith_cases mem with
      | .inl ⟨_, inM⟩ => outside inM
      | .inr inRest => fresh _ inRest rfl,
     distinct_pairedWith fresh restDistinct inner⟩

/-- **The pairs of two lists without repetition have no repetition.** -/
theorem distinct_pairsOf {B R : Type} {rs : List R} (rsDistinct : Distinct rs) :
    ∀ {bs : List B}, Distinct bs → Distinct (pairsOf bs rs)
  | [], _ => True.intro
  | b :: _, ⟨outside, inner⟩ =>
    distinct_pairedWith (b := b)
      (fun _ mem same =>
        outside (Eq.subst (motive := fun v => v ∈ _) same (mem_pairsOf_cases mem).1))
      (distinct_pairsOf rsDistinct inner) rsDistinct

/-- **Ashby's count is attained at every pair of sizes.** For lists `bs` and `rs` without
repetition, the disturbances `pairsOf bs rs`, the table `attain` and the response `Prod.snd` meet
every premise of `outcomes_times_responses`: no column repeats an outcome (at any list), the
disturbances have no repetition, their outcomes lie in `bs.map (·, none)` and their responses in
`rs`; and the number of disturbances equals the product of the two lengths. So the bound cannot be
raised for any sizes. -/
theorem attained {B R : Type} [DecidableEq R] {bs : List B} {rs : List R}
    (bsDistinct : Distinct bs) (rsDistinct : Distinct rs) :
    ColumnsApart (attain (B := B) (R := R)) ∧ Distinct (pairsOf bs rs) ∧
      (∀ d, d ∈ pairsOf bs rs → attain d d.2 ∈ bs.map (fun b => (b, (none : Option R)))) ∧
      (∀ d, d ∈ pairsOf bs rs → d.2 ∈ rs) ∧
      (pairsOf bs rs).length = (bs.map (fun b => (b, (none : Option R)))).length * rs.length :=
  ⟨attain_apart, distinct_pairsOf rsDistinct bsDistinct,
   fun d mem =>
     Eq.subst (motive := fun v => (d.1, v) ∈ bs.map (fun b => (b, (none : Option R))))
       (mark_self d.2).symm (ListTests.mem_map_of (mem_pairsOf_cases mem).1),
   fun _ mem => (mem_pairsOf_cases mem).2,
   (length_pairsOf rs bs).trans ((Nat.mul_comm _ _).trans
     (congrArg (· * rs.length) (length_map (fun b => (b, (none : Option R))) bs).symm))⟩

/-- **Without its column premise the count fails, and a held regulator need not copy the
disturbance.** One table, whose one response gives one outcome at both of two disturbances, meets
every premise of `outcomes_times_readings` at `os := [o]` but the column premise and breaks its
bound; it holds the outcome at `o` with fewer reading values than disturbances, against
`held_needs_readings`; and it gives both disturbances one response, against `held_responds_apart`
and `held_reads_apart`. So the column premise does work in the count, in `held_needs_readings`, and
in `held_responds_apart` and `held_reads_apart`. -/
theorem columns_needed :
    ∃ (outcome : Bool → Unit → Unit) (read : Bool → Unit) (respond : Unit → Unit) (o : Unit)
      (ds : List Bool) (ys : List Unit),
      ¬ ColumnsApartOn outcome ds ∧ Distinct ds ∧
        (∀ d, d ∈ ds → outcome d (respond (read d)) ∈ [o]) ∧ (∀ d, d ∈ ds → read d ∈ ys) ∧
        [o].length * ys.length < ds.length ∧
        (∀ d, outcome d (respond (read d)) = o) ∧ ys.length < ds.length ∧
        ¬ ∀ d d', respond (read d) = respond (read d') → d = d' :=
  ⟨fun _ _ => (), fun _ => (), id, (), [false, true], [()],
   fun apart => (nomatch apart () false true (.head _) (.tail _ (.head _)) rfl),
   ⟨fun mem => match mem_cons_cases mem with
      | .inl same => (nomatch same)
      | .inr nil => (nomatch nil),
    fun mem => (nomatch mem), True.intro⟩,
   fun _ _ => .head [], fun _ _ => .head [], Nat.lt_succ_self 1, fun _ => rfl,
   Nat.lt_succ_self 1, fun apart => (nomatch apart false true rfl)⟩

/-! ## 3. A held outcome: the response copies the disturbance -/

/-- **Where each act is acceptable at one situation at most, a reading supports a common response
exactly where it tells every two situations apart.** For every requirement `G` covering the
situations; the forward direction uses only that each act is acceptable at one situation at most,
and the backward direction is the common response under staying the same (`«静之共应当且仅当遍»`)
carried to the reading's sameness (`«共应之细»`). The dual of `«遍定应共应当且仅当同读同应»`, whose
premise is one act per situation. -/
theorem common_response_iff_apart {S A O : Type} (read : S → O) (G : A → S → Prop)
    (covers : ∀ s, ∃ a, G a s) (once : ∀ a s s', G a s → G a s' → s = s') :
    (∃ J, «共应» (fun s s' => read s = read s') G J) ↔ ∀ s s', read s = read s' → s = s' :=
  ⟨fun ⟨_, inside, has, closed⟩ s s' same =>
     match has s with
     | ⟨a, holds⟩ => once a s s' (inside a s holds) (inside a s' (closed a s s' holds same)),
   fun apart => match («静之共应当且仅当遍» G).mpr covers with
     | ⟨J, common⟩ =>
       ⟨J, «共应之细» (E := «静») (E' := fun s s' => read s = read s')
         (fun x y same => apart x y same) common⟩⟩

/-- **Holding the outcome at one value, the response is a one-to-one copy of the disturbance.**
Where no column repeats an outcome and a regulator reading by `read` and responding by `respond`
gives the outcome `o` at every disturbance, two disturbances given one response are one. Proved by
reading the regulator as a common response (`«依读而应则共应»`) and applying
`common_response_iff_apart`, with the requirement "the outcome is `o`", which each response meets
at one disturbance at most. The premises hold together at the table `mark`, held at `none` by the
identity as reading and response (`mark_apart`, `mark_self`); without the column premise the
conclusion fails (`columns_needed`). -/
theorem held_responds_apart {D R O Y : Type} {outcome : D → R → O}
    (apart : ColumnsApart outcome) (read : D → Y) (respond : Y → R) {o : O}
    (held : ∀ d, outcome d (respond (read d)) = o) :
    ∀ d d', respond (read d) = respond (read d') → d = d' :=
  (common_response_iff_apart (fun d => respond (read d)) (fun r d => outcome d r = o)
      (fun d => ⟨respond (read d), held d⟩)
      (fun r d d' atD atD' => apart r d d' (atD.trans atD'.symm))).mp
    ⟨_, «依读而应则共应» (fun d => respond (read d)) (fun r d => outcome d r = o) id held⟩

/-- **Holding the outcome at one value, the reading tells every two disturbances apart**: the
corollary of `held_responds_apart` through the response. -/
theorem held_reads_apart {D R O Y : Type} {outcome : D → R → O}
    (apart : ColumnsApart outcome) (read : D → Y) (respond : Y → R) {o : O}
    (held : ∀ d, outcome d (respond (read d)) = o) : ∀ d d', read d = read d' → d = d' :=
  fun d d' same => held_responds_apart apart read respond held d d' (congrArg respond same)

/-! ## 4. Holding what is sensed, on a blanketed law -/

section Held

variable {I S A E : Type}

/-- **The blanket's course fixes the world's start**: two courses alike on the sensory and active
parts at every step start from one external part. -/
def Detects (b : Blanket.Blanketed I S A E) : Prop :=
  ∀ x y : Blanket.Parts I S A E,
    (∀ k, (b.course x k).sensory = (b.course y k).sensory ∧
      (b.course x k).active = (b.course y k).active) → x.external = y.external

/-- **The course from `x` holds the sensed value at `o`** at every step after the start. -/
def HeldAt (b : Blanket.Blanketed I S A E) (o : S) (x : Blanket.Parts I S A E) : Prop :=
  ∀ n, (b.course x (n + 1)).sensory = o

/-- **Where no column of the sensory step's table repeats a sensed value, the blanket detects the
world.** At each sensed value `s`, read the sensory step as a table with the world's part as the
disturbance, the active part as the response and the next sensed value as the outcome. If no column
of it repeats an outcome (`ColumnsApart`) at every `s`, the first step's sensed values fix the world's
start. -/
theorem detects_of_apart (b : Blanket.Blanketed I S A E)
    (apart : ∀ s, ColumnsApart (fun (e : E) (a : A) => b.nextSensory s a e)) : Detects b :=
  fun x y alike => apart x.sensory x.active x.external y.external
    ((alike 1).1.trans (Blanket.congr3 b.nextSensory (alike 0).1.symm (alike 0).2.symm rfl))

/-- **Two held courses from one regulator state have one world.** Where the blanket detects the
world, two courses from one internal, sensory and active state, each holding the sensed value at
`o`, start from one external part: their sensory courses agree, so by
`Blanket.Blanketed.agent_through_sensory` their active courses agree, and `Detects` gives the world.
Holding the sensed value tells the regulator nothing; what tells the worlds apart must already be in
its start. -/
theorem held_world_through_agent (b : Blanket.Blanketed I S A E) (detects : Detects b) {o : S}
    {x y : Blanket.Parts I S A E} (internal : x.internal = y.internal)
    (sensory : x.sensory = y.sensory) (active : x.active = y.active) (heldX : HeldAt b o x)
    (heldY : HeldAt b o y) : x.external = y.external :=
  have sensed : ∀ k, (b.course x k).sensory = (b.course y k).sensory := fun
    | 0 => sensory
    | n + 1 => (heldX n).trans (heldY n).symm
  detects x y fun k =>
    ⟨sensed k, (b.agent_through_sensory internal active k fun j _ => sensed j).2⟩

/-- A course holding the sensed value holds it from every step on (by `Law.orbit_add`). -/
theorem held_from (b : Blanket.Blanketed I S A E) {o : S} {x : Blanket.Parts I S A E}
    (held : HeldAt b o x) (t : Nat) : HeldAt b o (b.course x t) :=
  fun n => (congrArg Blanket.Parts.sensory (Law.orbit_add b.step x t (n + 1))).symm.trans
    (held (t + n))

/-- **Along held courses the regulator's parts determine the world's part.** Where the
blanket detects the world and two courses hold the sensed value at `o`, at any steps `t + 1` and
`t' + 1` after their starts, equal internal and equal active parts give equal external parts: the
regulator, sensing only what it holds, carries a model of the world in its internal and active
parts. That the model is carried by the step is `model_steps`. -/
theorem model_of_held (b : Blanket.Blanketed I S A E) (detects : Detects b) {o : S}
    {x y : Blanket.Parts I S A E} (heldX : HeldAt b o x) (heldY : HeldAt b o y) (t t' : Nat)
    (internal : (b.course x (t + 1)).internal = (b.course y (t' + 1)).internal)
    (active : (b.course x (t + 1)).active = (b.course y (t' + 1)).active) :
    (b.course x (t + 1)).external = (b.course y (t' + 1)).external :=
  held_world_through_agent b detects internal ((heldX t).trans (heldY t').symm) active
    (held_from b heldX (t + 1)) (held_from b heldY (t' + 1))

/-- **The model is carried by the step.** Where the blanket detects the world and two courses hold
the sensed value at `o`, if at steps `t + 1` and `t' + 1` their internal and active parts are equal,
then one step on their internal and active parts are again equal, and the first course's world part
one step on is the world's next part `b.nextExternal o a e` from the second course's active part `a`
and world part `e` at `t' + 1`. Read with `model_of_held`, by which the regulator's internal and
active parts at held steps determine the world's part (a functional relation, read as a function `π`
on held configurations; no `π` is constructed), this is the square
`π (the regulator's next parts) = b.nextExternal o a (π (its parts))`: the regulator's own step under
the held value, read through the model, gives the world's step. The first two conjuncts use only the
determinism of the step; the third uses `model_of_held`. -/
theorem model_steps (b : Blanket.Blanketed I S A E) (detects : Detects b) {o : S}
    {x y : Blanket.Parts I S A E} (heldX : HeldAt b o x) (heldY : HeldAt b o y) (t t' : Nat)
    (internal : (b.course x (t + 1)).internal = (b.course y (t' + 1)).internal)
    (active : (b.course x (t + 1)).active = (b.course y (t' + 1)).active) :
    (b.course x (t + 1 + 1)).internal = (b.course y (t' + 1 + 1)).internal ∧
      (b.course x (t + 1 + 1)).active = (b.course y (t' + 1 + 1)).active ∧
      (b.course x (t + 1 + 1)).external =
        b.nextExternal o (b.course y (t' + 1)).active (b.course y (t' + 1)).external :=
  have sensed := (heldX t).trans (heldY t').symm
  ⟨Blanket.congr3 b.nextInternal internal sensed active,
   Blanket.congr3 b.nextActive internal sensed active,
   Blanket.congr3 b.nextExternal (heldX t) active
     (model_of_held b detects heldX heldY t t' internal active)⟩

/-- **Where no column of the sensory step's table repeats at the held value, the active part alone
is the model.** If no column of the sensory step's table at `o` repeats a sensed value, then at held
steps `t + 1` and `t' + 1` of two courses holding the sensed value at `o`, equal active parts give
equal external parts: the sensed value one step on is `o`, from `o`, the active part and the world's
part, and the column of the active part tells the world's part. -/
theorem active_is_model (b : Blanket.Blanketed I S A E) {o : S}
    (apart : ColumnsApart (fun (e : E) (a : A) => b.nextSensory o a e))
    {x y : Blanket.Parts I S A E} (heldX : HeldAt b o x) (heldY : HeldAt b o y) (t t' : Nat)
    (active : (b.course x (t + 1)).active = (b.course y (t' + 1)).active) :
    (b.course x (t + 1)).external = (b.course y (t' + 1)).external :=
  apart (b.course x (t + 1)).active (b.course x (t + 1)).external (b.course y (t' + 1)).external
    ((Blanket.congr3 b.nextSensory (heldX t).symm rfl rfl).trans
      ((heldX (t + 1)).trans ((heldY (t' + 1)).symm.trans
        (Blanket.congr3 b.nextSensory (heldY t') active.symm rfl))))

/-- **Holding what is sensed, the active part needs the variety of the worlds it meets**: Ashby's
count at the sensory step's table. If no column of the sensory step's table at `o` repeats a sensed
value, then for a list `ts` of steps without repetition at each of which the course from `x` has the
sensed value `o` at `t + 1` and at `t + 2`, and at whose successors `t + 1` the world's parts are
pairwise different, a list `as` holding the active parts at those steps is no shorter than `ts`. A
case of `held_needs_readings` at the table
`fun t a => b.nextSensory o a (b.course x (t + 1)).external`, with the active part as the reading and
the identity as the response, held at `o`. Of the course, only the steps `t + 1` and `t + 2` for `t`
in `ts` are used, for holding as for the world and the active part; so, under the column premise, a
finite record of those steps refutes that the course held the sensed value there with its active
parts in a list shorter than `ts`. A course with `HeldAt b o x` meets the holding premise at every
`ts`. -/
theorem held_needs_actives (b : Blanket.Blanketed I S A E) {o : S}
    (apart : ColumnsApart (fun (e : E) (a : A) => b.nextSensory o a e))
    {x : Blanket.Parts I S A E} {ts : List Nat}
    (held : ∀ t, t ∈ ts → (b.course x (t + 1)).sensory = o ∧ (b.course x (t + 1 + 1)).sensory = o)
    (distinct : Distinct ts)
    (worlds : ∀ t t', t ∈ ts → t' ∈ ts →
      (b.course x (t + 1)).external = (b.course x (t' + 1)).external → t = t')
    {as : List A} (inA : ∀ t, t ∈ ts → (b.course x (t + 1)).active ∈ as) :
    ¬ as.length < ts.length :=
  held_needs_readings (ds := ts) (o := o)
    (outcome := fun t a => b.nextSensory o a (b.course x (t + 1)).external)
    (fun a t t' mem mem' same => worlds t t' mem mem'
      (apart a (b.course x (t + 1)).external (b.course x (t' + 1)).external same))
    (fun t => (b.course x (t + 1)).active) id
    (fun t mem => (Blanket.congr3 b.nextSensory (held t mem).1.symm rfl rfl).trans (held t mem).2)
    distinct inA

/-- **Against a world that never returns, a held regulator never returns.** Where the blanket
detects the world and a course holds the sensed value, if the world's part never returns along it,
the pair of the regulator's internal and active parts never returns after the start
(`model_of_held`). It says nothing of either part alone. -/
theorem agent_new (b : Blanket.Blanketed I S A E) (detects : Detects b) {o : S}
    {x : Blanket.Parts I S A E} (held : HeldAt b o x)
    (unreturning : ∀ t t', t < t' → (b.course x t).external ≠ (b.course x t').external) :
    ∀ t t', t < t' →
      ((b.course x (t + 1)).internal, (b.course x (t + 1)).active) ≠
        ((b.course x (t' + 1)).internal, (b.course x (t' + 1)).active) :=
  fun t t' lt same => unreturning (t + 1) (t' + 1) (Nat.succ_lt_succ lt)
    (model_of_held b detects held held t t' (congrArg Prod.fst same) (congrArg Prod.snd same))

/-- **Within `is.length * as.length + 1` held steps of a moving world, a listed regulator leaves its
lists.** Where the blanket detects the world and a course holds the sensed value at `o`, take any
step `N`. If the world's part does not return within the window of steps `N + t + 1`,
`t ≤ is.length * as.length`, then at one of those steps the regulator's internal part is not in `is`
or its active part is not in `as`. The pairs of the regulator's parts at the window's steps would lie
in `pairsOf is as`, which has `is.length * as.length` members, so two of them would be equal (the
stock pigeonhole `Becoming.revisits_within`), and `model_of_held` would make the world's parts at
those two steps equal. Of the world's non-return and of the lists, only the window's steps are used;
holding is used at every later step, through `Detects`, which reads whole courses. So, where the
blanket detects the world, a finite record of the window refutes that a course whose regulator stays
in `is` and `as` there holds the sensed value at every step after its start. A form that needs holding only at listed
steps is on the column-premise side (`held_needs_actives`). -/
theorem held_leaves_list_within (b : Blanket.Blanketed I S A E) (detects : Detects b) {o : S}
    {x : Blanket.Parts I S A E} (held : HeldAt b o x) (is : List I) (as : List A) (N : Nat)
    (unreturning : ∀ t t', t < t' → t' ≤ is.length * as.length →
      (b.course x (N + t + 1)).external ≠ (b.course x (N + t' + 1)).external) :
    ¬ ∀ t, t ≤ is.length * as.length →
      (b.course x (N + t + 1)).internal ∈ is ∧ (b.course x (N + t + 1)).active ∈ as :=
  fun listed =>
    have size : (pairsOf is as).length = is.length * as.length :=
      (length_pairsOf as is).trans (Nat.mul_comm _ _)
    match revisits_within (pairsOf is as)
        (fun t => ((b.course x (N + t + 1)).internal, (b.course x (N + t + 1)).active))
        (fun t le => match listed t (Nat.le_trans le (Nat.le_of_eq size)) with
          | ⟨inI, inA⟩ => mem_pairsOf inI inA) with
    | ⟨i, j, lt, le, same⟩ =>
      unreturning i j lt (Nat.le_trans le (Nat.le_of_eq size))
        (model_of_held b detects held held (N + i) (N + j) (congrArg Prod.fst same)
          (congrArg Prod.snd same))

/-- **No listed regulator holds its sensed value against a world that never returns.** Where the
blanket detects the world and a course holds the sensed value at `o` while the world's part never
returns, no lists `is` and `as` hold the regulator's internal and active parts at every step. The
regulator's pairs never return (`agent_new`), and no list holds a sequence whose members are pairwise
unequal: the kernel's `Kernel.FiniteCounting.stock_unheld` at equality, over `pairsOf is as`. The
window form `held_leaves_list_within` at `N := 0` gives it too, and says within how many steps. -/
theorem unreturning_needs_unlisted_agent (b : Blanket.Blanketed I S A E) (detects : Detects b)
    {o : S} {x : Blanket.Parts I S A E} (held : HeldAt b o x)
    (unreturning : ∀ t t', t < t' → (b.course x t).external ≠ (b.course x t').external)
    (is : List I) (as : List A) :
    ¬ ∀ t, (b.course x t).internal ∈ is ∧ (b.course x t).active ∈ as := fun listed =>
  Kernel.FiniteCounting.stock_unheld (same := Eq) (fun _ _ e => e.symm)
    (fun _ _ _ e e' => e.trans e') (pairsOf is as)
    (fun n => ((b.course x (n + 1)).internal, (b.course x (n + 1)).active))
    (agent_new b detects held unreturning)
    (fun n => ⟨_, mem_pairsOf (listed (n + 1)).1 (listed (n + 1)).2, rfl⟩)

end Held

/-- Where the world's part counts up by one at every step, it is its start plus the steps. -/
theorem counting_external {I S A : Type} (b : Blanket.Blanketed I S A Nat)
    (counts : ∀ s a e, b.nextExternal s a e = e + 1) (x : Blanket.Parts I S A Nat) :
    ∀ t, (b.course x t).external = x.external + t
  | 0 => rfl
  | t + 1 => (counts _ _ _).trans (congrArg (· + 1) (counting_external b counts x t))

/-- A world counting up by one at every step never returns. -/
theorem counting_unreturning {I S A : Type} (b : Blanket.Blanketed I S A Nat)
    (counts : ∀ s a e, b.nextExternal s a e = e + 1) (x : Blanket.Parts I S A Nat) :
    ∀ t t', t < t' → (b.course x t).external ≠ (b.course x t').external :=
  fun t t' lt same => Naturals.ne_of_lt lt (Naturals.add_left_cancel
    ((counting_external b counts x t).symm.trans (same.trans (counting_external b counts x t'))))


/-! ## 5. Witnesses: each premise does work -/

/-- A one-state regulator sensing a constant beside a world counting up. -/
def drift : Blanket.Blanketed Unit Unit Unit Nat where
  nextInternal := fun _ _ _ => ()
  nextSensory := fun _ _ _ => ()
  nextActive := fun _ _ _ => ()
  nextExternal := fun _ _ e => e + 1

/-- **Without `Detects`, holding fixes no world, and a listed regulator holds against an open
world.** On `drift`, two courses from one regulator state, both holding the sensed value, start
from different worlds; along the first, the world never returns while the regulator's parts lie in
`[()]` at every step; the blanket does not detect the world, the one premise of
`unreturning_needs_unlisted_agent` that fails; and the sensory step's table at the held value has a
column that repeats, the one premise of `held_needs_actives` that fails at the steps `[0, 1]`. -/
theorem detects_needed :
    ∃ (b : Blanket.Blanketed Unit Unit Unit Nat) (x y : Blanket.Parts Unit Unit Unit Nat),
      x.internal = y.internal ∧ x.sensory = y.sensory ∧ x.active = y.active ∧
      HeldAt b () x ∧ HeldAt b () y ∧ x.external ≠ y.external ∧
      (∀ t t', t < t' → (b.course x t).external ≠ (b.course x t').external) ∧
      (∀ t, (b.course x t).internal ∈ [()] ∧ (b.course x t).active ∈ [()]) ∧ ¬ Detects b ∧
      ¬ ColumnsApart (fun (e : Nat) (a : Unit) => b.nextSensory () a e) :=
  have held : HeldAt drift () ⟨(), (), (), 0⟩ := fun _ => rfl
  have unreturning := counting_unreturning drift (fun _ _ _ => rfl) ⟨(), (), (), 0⟩
  have listed : ∀ t, (drift.course ⟨(), (), (), 0⟩ t).internal ∈ [()] ∧
      (drift.course ⟨(), (), (), 0⟩ t).active ∈ [()] := fun _ => ⟨.head [], .head []⟩
  have counted := counting_external drift (fun _ _ _ => rfl) ⟨(), (), (), 0⟩
  have worlds : ∀ t t', t ∈ [0, 1] → t' ∈ [0, 1] →
      (drift.course ⟨(), (), (), 0⟩ (t + 1)).external =
        (drift.course ⟨(), (), (), 0⟩ (t' + 1)).external → t = t' :=
    fun t t' _ _ same => Nat.succ.inj (Naturals.add_left_cancel
      ((counted (t + 1)).symm.trans (same.trans (counted (t' + 1)))))
  have distinct : Distinct [0, 1] :=
    ⟨fun mem => match mem_cons_cases mem with
      | .inl same => Naturals.succ_ne_zero 0 same.symm
      | .inr nil => (nomatch nil),
     fun mem => (nomatch mem), True.intro⟩
  ⟨drift, ⟨(), (), (), 0⟩, ⟨(), (), (), 1⟩, rfl, rfl, rfl, held, fun _ => rfl,
   fun same => Naturals.succ_ne_zero 0 same.symm, unreturning, listed,
   fun detects => unreturning_needs_unlisted_agent drift detects held unreturning [()] [()] listed,
   fun apart => held_needs_actives drift apart (fun t _ => ⟨held t, held (t + 1)⟩) distinct worlds
     (as := [()])
     (fun t _ => (listed (t + 1)).2) (Nat.lt_succ_self 1)⟩

/-- A one-state regulator sensing the world's part itself, beside a world counting up. -/
def copy : Blanket.Blanketed Unit Nat Unit Nat where
  nextInternal := fun _ _ _ => ()
  nextSensory := fun _ _ e => e
  nextActive := fun _ _ _ => ()
  nextExternal := fun _ _ e => e + 1

/-- **Without holding, a listed regulator lives beside an open world it detects.** On `copy`, the
blanket detects the world, the world never returns, and the regulator's parts lie in `[()]` at every
step; and no course from its start holds the sensed value, the one premise of
`unreturning_needs_unlisted_agent` that fails. -/
theorem held_needed :
    ∃ (b : Blanket.Blanketed Unit Nat Unit Nat) (x : Blanket.Parts Unit Nat Unit Nat),
      Detects b ∧ (∀ t t', t < t' → (b.course x t).external ≠ (b.course x t').external) ∧
        (∀ t, (b.course x t).internal ∈ [()] ∧ (b.course x t).active ∈ [()]) ∧
        ∀ o, ¬ HeldAt b o x :=
  have detects : Detects copy := detects_of_apart copy fun _ _ _ _ same => same
  have unreturning := counting_unreturning copy (fun _ _ _ => rfl) ⟨(), 0, (), 0⟩
  have listed : ∀ t, (copy.course ⟨(), 0, (), 0⟩ t).internal ∈ [()] ∧
      (copy.course ⟨(), 0, (), 0⟩ t).active ∈ [()] := fun _ => ⟨.head [], .head []⟩
  ⟨copy, ⟨(), 0, (), 0⟩, detects, unreturning, listed,
   fun _ held => unreturning_needs_unlisted_agent copy detects held unreturning [()] [()] listed⟩

namespace Ramp

/-- **A counter regulator beside a counter world.** The internal and active parts count up; the
world counts up; the sensed value is what the active part leaves of the world (`mark`), so the
sensory step's table at every sensed value is the table `mark` of section 2. The regulator ignores
what it senses: it is an open-loop counter that holds only because its start is aligned with the
world's. -/
def law : Blanket.Blanketed Nat (Option Nat) Nat Nat where
  nextInternal := fun i _ _ => i + 1
  nextSensory := fun _ a e => mark e a
  nextActive := fun i _ _ => i + 1
  nextExternal := fun _ _ e => e + 1

/-- The aligned start. -/
def start : Blanket.Parts Nat (Option Nat) Nat Nat := ⟨0, none, 0, 0⟩

/-- The course from the aligned start: every count is the step, and nothing is left. -/
theorem course_eq : ∀ t, law.course start t = ⟨t, none, t, t⟩
  | 0 => rfl
  | t + 1 => (congrArg law.step (course_eq t)).trans
      (congrArg (fun v => (⟨t + 1, v, t + 1, t + 1⟩ : Blanket.Parts Nat (Option Nat) Nat Nat))
        (mark_self t))

/-- The blanket detects the world (`detects_of_apart`, through `mark_apart`: no column of the
sensory step's table repeats a sensed value). -/
theorem detects : Detects law :=
  detects_of_apart law fun _ a e e' same => mark_apart a e e' same

/-- The course from the aligned start holds the sensed value at `none`. -/
theorem held : HeldAt law none start :=
  fun n => congrArg Blanket.Parts.sensory (course_eq (n + 1))

/-- The world never returns. -/
theorem unreturning :
    ∀ t t', t < t' → (law.course start t).external ≠ (law.course start t').external :=
  counting_unreturning law (fun _ _ _ => rfl) start

/-- **The model is a literal copy**: the regulator's internal part equals the world's at every
step. -/
theorem internal_is_external : ∀ t, (law.course start t).internal = (law.course start t).external :=
  fun t => (congrArg Blanket.Parts.internal (course_eq t)).trans
    (congrArg Blanket.Parts.external (course_eq t)).symm

/-- **The obstruction applies, and its list premise is the one that fails**: `Ramp` meets
`Detects`, holding and an open world, and no lists hold its regulator's parts. -/
theorem unlisted (is as : List Nat) :
    ¬ ∀ t, (law.course start t).internal ∈ is ∧ (law.course start t).active ∈ as :=
  unreturning_needs_unlisted_agent law detects held unreturning is as

end Ramp

end RequisiteVariety

end Becoming
