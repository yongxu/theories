import Becoming.DrawnBeyond
import Becoming.Admission

/-!
# Going past is falling short elsewhere: the cap derived in a closed whole

`Becoming.DrawnBeyond` showed that, where a whole gains nothing, a rise of a family is drawn from
the conditions beyond it, and that above the slack of the dependences there one of them breaks
(`Flow.Balances.breaks_beyond`, `Flow.Balances.breaks_beyond_ends`), and over a stretch that the
family rises by at most what the beyond lost (`Flow.Balances.rise_bounded_by_beyond`). The stretch
bound was never joined to a break or an ending, and no law named one bearer on the whole beyond.
`Becoming.Admission` gave a band to a formation (`Web.FitsBand`: each condition it requires stands
at least at its need and at most at a cap), but the cap was a parameter of the definition from
which nothing followed. This module joins the two.

* **Over a stretch, above the slack, a need beyond falls short.** Where each condition of a beyond
  was depended on at a start at a need it met, and the family with the beyond falls over a stretch
  by at least what the family rose past its start and the slack, some condition beyond stands at
  the end below the need it had at the start (`Web.MetOn.short_of_falls`, in
  `Becoming.DrawnBeyond`, whose step law `Web.MetOn.breaks_of_falls` is its case of one step).
* **Going past is falling short elsewhere.** In a balanced flow whose whole `ds ++ rest` gains
  nothing at every step of a stretch, let one bearer depend on every condition of `rest` at the
  start at needs met there. If the family's stock at the end stands above its start and the slack
  the bearer's needs leave beyond, some condition beyond stands below the bearer's need; and where
  activity needs support and the bearer at the end still requires each, at needs no smaller, the
  bearer is not active (`Flow.Balances.excess_falls_short`). Graded by the inflow, the same holds
  past the stretch's inflow (`Flow.Balances.excess_falls_short_inflow`); with stock nothing
  depends on inside the whole, past that stock counted in full
  (`Flow.Balances.excess_falls_short_past_free`).
* **By how much.** Under the same gainless whole and met needs, the family's stock at the end with
  the beyond's is at most the family's stock at the start, the slack and the bearer's needs beyond
  (`Flow.Balances.excess_within_needs`): the beyond's stock at the end stands below the total of
  the bearer's needs at the start by at least the family's excess over its start with the slack.
* **The cap is derived.** Take the family as one condition `c`. Its cap at the start is its level
  there with the slack beyond; with the bearer's needs beyond it is all the whole then held
  (`Web.MetOn.cap_with_needs`). Where the bearer is active at the end of the stretch, `c` stands at
  most at that cap (`Flow.Balances.active_within_cap`); with every condition the bearer then
  requires so placed, the bearer's activity gives `Web.FitsBand` with this cap: active only within
  the band (`Flow.Balances.active_fitsBand`). An excess at `c` above this cap brings some condition
  beyond below the bearer's need.
* **Instances.** In `Overfull` a bearer requires what is raised, at need one, met at the start,
  and what it is raised from, at need two; the rise above the derived cap ends the bearer
  (`Overfull.excess_ends_bearer`). The main law does not ask that the bearer require the family;
  the bearer's own requirement shows in the band: in the roomy world the bearer's band at what is
  raised runs from its need, one, to the derived cap, two (`Overfull.roomy_fitsBand`). The dweller
  of `Becoming.DrawnBeyond`, whom another's rise ends, is the same law with the bearer not
  requiring the family (`Overfull.dweller_is_a_case`).
* **Walls.** Each premise of the ending is needed. Without activity read off support the bearer
  stays active short of its need (`Overfull.unread_stays`); with its need weakened at the end it
  goes on by needing less (`Overfull.weakened_stays`). In one witness the gainless premise binds,
  and the inflow and free-stock caps are both reached exactly (`Overfull.spared_stays`): drawing
  from what the bearer does not need is, seen from its whole, inflow. The derived cap is exact:
  reached with a slack of one, the bearer stays (`Overfull.at_cap_stays`).

**Reading (the AI's).** Within a whole that gains nothing, more of what a bearer requires is drawn
from what else the whole holds; where the bearer also depends on that, raising it above the start
with the slack of its own needs beyond brings it short of them: 过 at `c` goes with 不及 beyond,
and by at least as much (`Flow.Balances.excess_within_needs`). The band of `Web.FitsBand` is then
not a stipulated harm of too much: its upper side is a consequence of conservation and of the
bearer's needs elsewhere. Where the whole is fed from outside, or holds stock nothing depends on,
the derived cap rises by that much, and in `Overfull.spared_stays` it is reached; where the bearer
does not depend on what is drawn, the excess ends another (the dweller), not the bearer.

What is not derived: that the whole gains nothing (a hypothesis); that the bearer depends on the
beyond at those needs; that its needs stay at the end; that activity needs support. Whether an
actual bearer meets these is a recognition. A cap that comes from a structural cost, not from
conservation (an axle's strength), is not this law. Discrete steps and natural amounts; no ethical
predicate, ranking or axiom occurs.
-/

namespace Becoming

variable {F C : Type}

namespace Web

variable {W : Web F C}

/-- **Short of a need that has not weakened, the bearer is not active.** Where activity needs
support, a formation that at `T` still requires each condition of `rest` at a need no smaller than
at `S`, and stands at `T` below its need at `S` on one of them, is not active at `T`. -/
theorem not_active_of_short {f : F} {rest : List C} {S T : Nat} (dependent : W.Dependent)
    (fixed : ∀ r, r ∈ rest → W.requires T f r ∧ W.need S f r ≤ W.need T f r)
    (short : ∃ r, r ∈ rest ∧ W.level T r < W.need S f r) : ¬ W.active T f :=
  match short with
  | ⟨r, mem, below⟩ => fun active => Nat.not_le_of_gt below
      (Nat.le_trans (fixed r mem).2 (dependent T f active r (fixed r mem).1))

/-- **The cap is all the whole held, less the bearer's needs beyond.** Where one bearer depends on
each condition of `rest` at `S` at a need it meets, the stock of a family `ds` there with the slack
beyond, and with the bearer's needs beyond, is the stock of `ds ++ rest` at `S`: from
`Web.MetOn.stock_eq`. With `ds = [c]` the family's stock is the level of `c`. -/
theorem MetOn.cap_with_needs {f : F} {ds rest : List C} {S : Nat}
    (met : W.MetOn (fun _ => f) rest S) :
    W.stock ds S + W.slack (fun _ => f) rest S + total rest (fun r => W.need S f r) =
      W.stock (ds ++ rest) S :=
  (Nat.add_assoc _ _ _).trans
    ((congrArg (W.stock ds S + ·) ((Nat.add_comm _ _).trans met.stock_eq.symm)).trans
      (total_append (W.level S) rest ds).symm)

end Web

namespace Flow

variable {L : Flow F C} {W : Web F C} {ds rest : List C}

/-- **Going past is falling short elsewhere, past the inflow.** In a balanced flow, let a bearer
`f` depend at `S` on every condition of `rest` at a need it meets there. If the stock of `ds` at
`S + N` stands above its stock at `S`, the slack `f`'s needs leave beyond, and the inflow to the
whole `ds ++ rest` over the stretch, then some condition beyond stands at `S + N` below `f`'s need
at `S`; where activity needs support and `f` at `S + N` still requires each at a need no smaller,
`f` is not active there. From `Flow.Balances.rise_bounded_by_beyond_inflow` and
`Web.MetOn.short_of_falls`. -/
theorem Balances.excess_falls_short_inflow {f : F} (balances : L.Balances W)
    (dependent : W.Dependent) {S N : Nat} (met : W.MetOn (fun _ => f) rest S)
    (fixed : ∀ r, r ∈ rest → W.requires (S + N) f r ∧ W.need S f r ≤ W.need (S + N) f r)
    (above : W.stock ds S + W.slack (fun _ => f) rest S +
      total (steps S N) (L.inflow (ds ++ rest)) < W.stock ds (S + N)) :
    (∃ r, r ∈ rest ∧ W.level (S + N) r < W.need S f r) ∧ ¬ W.active (S + N) f :=
  have short : ∃ r, r ∈ rest ∧ W.level (S + N) r < W.need S f r :=
    met.short_of_falls (k := 0) (balances.rise_bounded_by_beyond_inflow S N) above
  ⟨short, Web.not_active_of_short dependent fixed short⟩

/-- **Going past is falling short elsewhere.** In a balanced flow whose whole `ds ++ rest` gains
nothing at every step of the stretch from `S` to `S + N`, let a bearer `f` depend at `S` on every
condition of `rest` at a need it meets there. If the stock of `ds` at `S + N` stands above its
stock at `S` with the slack `f`'s needs leave beyond, some condition beyond stands at `S + N` below
`f`'s need at `S`; where activity needs support (`Web.Dependent`) and `f` at `S + N` still
requires each at a need no smaller, `f` is not active at `S + N`. From
`Flow.Balances.rise_bounded_by_beyond` and `Web.MetOn.short_of_falls`. At one step it agrees with
`Flow.Balances.breaks_beyond_ends` named `dep := fun _ => f`, which there also counts what the whole
loses; over a stretch the loss is not counted here. The family and the beyond need not be
disjoint. -/
theorem Balances.excess_falls_short {f : F} (balances : L.Balances W) (dependent : W.Dependent)
    {S N : Nat} (gainless : ∀ t, S ≤ t → t < S + N → L.GainlessOn (ds ++ rest) t)
    (met : W.MetOn (fun _ => f) rest S)
    (fixed : ∀ r, r ∈ rest → W.requires (S + N) f r ∧ W.need S f r ≤ W.need (S + N) f r)
    (above : W.stock ds S + W.slack (fun _ => f) rest S < W.stock ds (S + N)) :
    (∃ r, r ∈ rest ∧ W.level (S + N) r < W.need S f r) ∧ ¬ W.active (S + N) f :=
  have short : ∃ r, r ∈ rest ∧ W.level (S + N) r < W.need S f r :=
    met.short_of_falls (k := 0) (m := 0) (balances.rise_bounded_by_beyond gainless) above
  ⟨short, Web.not_active_of_short dependent fixed short⟩

/-- **Going past is bounded by what falls short.** In a balanced flow whose whole `ds ++ rest`
gains nothing at every step of the stretch from `S` to `S + N`, let a bearer `f` depend at `S` on
every condition of `rest` at a need it meets there. Then the stock of `ds` at `S + N` with that of
`rest` is at most the stock of `ds` at `S`, the slack `f`'s needs leave beyond, and the total of
those needs: the beyond's stock at `S + N` stands below the total of `f`'s needs at `S` by at least
what `ds` rose past its start with the slack. From `Flow.Balances.rise_bounded_by_beyond` and
`Web.MetOn.cap_with_needs`. -/
theorem Balances.excess_within_needs {f : F} (balances : L.Balances W) {S N : Nat}
    (gainless : ∀ t, S ≤ t → t < S + N → L.GainlessOn (ds ++ rest) t)
    (met : W.MetOn (fun _ => f) rest S) :
    W.stock ds (S + N) + W.stock rest (S + N) ≤
      W.stock ds S + W.slack (fun _ => f) rest S + total rest (fun r => W.need S f r) :=
  Nat.le_trans (balances.rise_bounded_by_beyond gainless)
    (Nat.le_of_eq ((total_append (W.level S) rest ds).symm.trans
      (met.cap_with_needs (ds := ds)).symm))

/-- **What nothing depends on counts in full.** Where the whole also holds conditions `free` on
which the bearer's needs are not counted, and `ds ++ rest ++ free` gains nothing over the stretch,
the law of `Flow.Balances.excess_falls_short` holds past the slack and the stock of `free` at `S`:
the stretch form of `Flow.Balances.breaks_beyond_past_free`. -/
theorem Balances.excess_falls_short_past_free {f : F} {free : List C} (balances : L.Balances W)
    (dependent : W.Dependent) {S N : Nat}
    (gainless : ∀ t, S ≤ t → t < S + N → L.GainlessOn (ds ++ rest ++ free) t)
    (met : W.MetOn (fun _ => f) rest S)
    (fixed : ∀ r, r ∈ rest → W.requires (S + N) f r ∧ W.need S f r ≤ W.need (S + N) f r)
    (above : W.stock ds S + W.slack (fun _ => f) rest S + W.stock free S < W.stock ds (S + N)) :
    (∃ r, r ∈ rest ∧ W.level (S + N) r < W.need S f r) ∧ ¬ W.active (S + N) f :=
  have split : ∀ T, W.stock (ds ++ rest ++ free) T =
      W.stock ds T + W.stock rest T + W.stock free T := fun T =>
    (total_append (W.level T) free (ds ++ rest)).trans
      (congrArg (· + W.stock free T) (total_append (W.level T) rest ds))
  have falls : W.stock ds (S + N) + W.stock rest (S + N) + W.stock free (S + N) ≤
      W.stock ds S + W.stock rest S + W.stock free S :=
    Nat.le_trans (Nat.le_of_eq (split (S + N)).symm)
      (Nat.le_trans (balances.stock_not_rises_over N gainless) (Nat.le_of_eq (split S)))
  have short : ∃ r, r ∈ rest ∧ W.level (S + N) r < W.need S f r :=
    met.short_of_falls falls (Nat.lt_of_lt_of_le above (Nat.le_add_right _ _))
  ⟨short, Web.not_active_of_short dependent fixed short⟩

/-- **Active only below the derived cap.** Take the family as one condition `c`. In a balanced
flow whose whole `[c] ++ rest` gains nothing over the stretch, where activity needs support and a
bearer `f` depends at `S` on every condition of `rest` at a need it meets, still requiring each at
`S + N` at a need no smaller: if `f` is active at `S + N`, then `c` stands there at most at its
level at `S` with the slack `f`'s needs leave beyond. The cap is not given; it is what the whole
held at `S` less `f`'s needs beyond (`Web.MetOn.cap_with_needs` at `ds = [c]`). The bearer need
not require `c`: the cap bounds any `c` whose whole with `rest` gains nothing. -/
theorem Balances.active_within_cap {f : F} {c : C} (balances : L.Balances W)
    (dependent : W.Dependent) {S N : Nat}
    (gainless : ∀ t, S ≤ t → t < S + N → L.GainlessOn ([c] ++ rest) t)
    (met : W.MetOn (fun _ => f) rest S)
    (fixed : ∀ r, r ∈ rest → W.requires (S + N) f r ∧ W.need S f r ≤ W.need (S + N) f r)
    (active : W.active (S + N) f) :
    W.level (S + N) c ≤ W.level S c + W.slack (fun _ => f) rest S :=
  Nat.ge_of_not_lt fun above =>
    (balances.excess_falls_short (ds := [c]) dependent gainless met fixed above).2 active

/-- **The band of `Web.FitsBand` is a consequence.** In a balanced flow where activity needs
support, let a bearer `f` be active at `S + N`, and for each condition `c` it then requires let a
beyond `rest c` be given such that the whole `[c] ++ rest c` gains nothing over the stretch, `f`
depends at `S` on each condition of `rest c` at a need it meets, and still requires each at `S + N`
at a need no smaller. Then the levels at `S + N` keep `f` within its band (`Web.FitsBand`), with the
cap at `c` its level at `S` with the slack `f`'s needs leave in `rest c`. The need side is
`Web.Dependent`; the cap side is `Flow.Balances.active_within_cap`. The cap depends on the beyond
chosen: with `rest c` empty it is the level of `c` at `S`. -/
theorem Balances.active_fitsBand {f : F} (balances : L.Balances W) (dependent : W.Dependent)
    {S N : Nat} {rest : C → List C}
    (gainless : ∀ c, W.requires (S + N) f c →
      ∀ t, S ≤ t → t < S + N → L.GainlessOn ([c] ++ rest c) t)
    (met : ∀ c, W.requires (S + N) f c → W.MetOn (fun _ => f) (rest c) S)
    (fixed : ∀ c, W.requires (S + N) f c → ∀ r, r ∈ rest c →
      W.requires (S + N) f r ∧ W.need S f r ≤ W.need (S + N) f r)
    (active : W.active (S + N) f) :
    W.FitsBand (fun _ _ c => W.level S c + W.slack (fun _ => f) (rest c) S)
      (W.level (S + N)) (S + N) f :=
  fun c requires => ⟨dependent (S + N) f active c requires,
    balances.active_within_cap dependent (gainless c requires) (met c requires)
      (fixed c requires) active⟩

end Flow

namespace ExcessElsewhere

/-! ## Witnesses -/

/-- A bearer and a mover. -/
inductive Who where
  | bearer
  | mover

/-- What is raised, what it is drawn from, and a spare nothing depends on. -/
inductive Part where
  | held
  | beyond
  | spare

/-- One unit across the first step, nothing after. -/
def first : Nat → Nat := Witnesses.profile [1] 0

/-- Across the first step the mover takes one unit from the beyond and gives it to what is held. -/
def drawing : Flow Who Part where
  present _ := [.mover, .bearer]
  take t f c := match f, c with
    | .mover, .beyond => first t
    | .mover, .held => 0
    | .mover, .spare => 0
    | .bearer, _ => 0
  give t f c := match f, c with
    | .mover, .held => first t
    | .mover, .beyond => 0
    | .mover, .spare => 0
    | .bearer, _ => 0

/-- Across the first step the mover takes one unit from the spare and gives it to what is held. -/
def sparing : Flow Who Part where
  present _ := [.mover, .bearer]
  take t f c := match f, c with
    | .mover, .spare => first t
    | .mover, .held => 0
    | .mover, .beyond => 0
    | .bearer, _ => 0
  give := drawing.give

/-- The levels of the drawing flow: held from one to two, the beyond from two to one. -/
def drawnLevel (t : Nat) : Part → Nat
  | .held => Witnesses.profile [1] 2 t
  | .beyond => Witnesses.profile [2] 1 t
  | .spare => 0

/-- The levels of the sparing flow: held from one to two, the beyond at two, the spare from one to
nothing. -/
def sparedLevel (t : Nat) : Part → Nat
  | .held => Witnesses.profile [1] 2 t
  | .beyond => 2
  | .spare => Witnesses.profile [1] 0 t

/-- The bearer requires what is held at need one and the beyond at need `need2 t`, and is active
where `on`; the mover requires nothing and is active throughout. -/
def web (level : Nat → Part → Nat) (on : Nat → Prop) (need2 : Nat → Nat) : Web Who Part where
  level := level
  active t f := match f with
    | .bearer => on t
    | .mover => True
  requires _ f c := match f, c with
    | .bearer, .held => True
    | .bearer, .beyond => True
    | .bearer, .spare => False
    | .mover, _ => False
  need t f c := match f, c with
    | .bearer, .beyond => need2 t
    | .bearer, .held => 1
    | .bearer, .spare => 0
    | .mover, _ => 0
  draws _ _ _ := False

/-- The bearer read off support: active exactly where what is held stands at one and the beyond
at its need. -/
def supported (level : Nat → Part → Nat) (need2 : Nat → Nat) : Nat → Prop :=
  fun t => 1 ≤ level t .held ∧ need2 t ≤ level t .beyond

/-- The bearer's need at the beyond, two throughout. -/
def two : Nat → Nat := fun _ => 2

theorem drawing_balances (on : Nat → Prop) (need2 : Nat → Nat) :
    drawing.Balances (web drawnLevel on need2)
  | 0, .held => rfl
  | _ + 1, .held => rfl
  | 0, .beyond => rfl
  | _ + 1, .beyond => rfl
  | _, .spare => rfl

theorem sparing_balances (on : Nat → Prop) (need2 : Nat → Nat) :
    sparing.Balances (web sparedLevel on need2)
  | 0, .held => rfl
  | _ + 1, .held => rfl
  | _, .beyond => rfl
  | 0, .spare => rfl
  | _ + 1, .spare => rfl

/-- Read off support, activity needs support. -/
theorem dependent (level : Nat → Part → Nat) (need2 : Nat → Nat) :
    (web level (supported level need2) need2).Dependent
  | _, .bearer, on, .held, _ => And.left on
  | _, .bearer, on, .beyond, _ => And.right on
  | _, .bearer, _, .spare, no => nomatch no
  | _, .mover, _, .held, no => nomatch no
  | _, .mover, _, .beyond, no => nomatch no
  | _, .mover, _, .spare, no => nomatch no

/-- In the drawing flow the whole of what is held and the beyond gains nothing. -/
theorem drawing_gainless (t : Nat) : drawing.GainlessOn ([Part.held] ++ [Part.beyond]) t :=
  fun f _ => match t, f with
    | 0, .mover => Nat.le_refl 1
    | _ + 1, .mover => Nat.le_refl 0
    | _, .bearer => Nat.le_refl 0

/-- In the drawing flow the beyond alone gains nothing: it only loses. -/
theorem beyond_gainless (t : Nat) : drawing.GainlessOn ([Part.beyond] ++ []) t :=
  fun f _ => match t, f with
    | 0, .mover => Nat.zero_le 1
    | _ + 1, .mover => Nat.le_refl 0
    | _, .bearer => Nat.le_refl 0

/-- In the sparing flow the whole with the spare gains nothing. -/
theorem sparing_gainless (t : Nat) :
    sparing.GainlessOn ([Part.held] ++ [Part.beyond] ++ [Part.spare]) t :=
  fun f _ => match t, f with
    | 0, .mover => Nat.le_refl 1
    | _ + 1, .mover => Nat.le_refl 0
    | _, .bearer => Nat.le_refl 0

/-- In the sparing flow the whole of what is held and the beyond gains at the first step. -/
theorem sparing_gains : ¬ sparing.GainlessOn ([Part.held] ++ [Part.beyond]) 0 :=
  fun gainless => Nat.not_succ_le_zero 0 (gainless .mover (.head _))

/-- At the start the bearer depends on the beyond at need two, which it meets. -/
theorem met (level : Nat → Part → Nat) (on : Nat → Prop) (need2 : Nat → Nat)
    (stands : need2 0 ≤ level 0 .beyond) :
    (web level on need2).MetOn (fun _ => Who.bearer) [Part.beyond] 0
  | _, .head _ => ⟨trivial, stands⟩
  | _, .tail _ nothing => nomatch nothing

/-- With its need two throughout, the bearer still requires the beyond at a need no smaller. -/
theorem fixed (level : Nat → Part → Nat) (on : Nat → Prop) (t : Nat) :
    ∀ r, r ∈ [Part.beyond] → (web level on two).requires t .bearer r ∧
      (web level on two).need 0 .bearer r ≤ (web level on two).need t .bearer r
  | _, .head _ => ⟨trivial, Nat.le_refl 2⟩
  | _, .tail _ nothing => nomatch nothing

namespace Overfull

/-- The world: the drawing flow, the bearer read off support at need two. -/
abbrev W : Web Who Part := web drawnLevel (supported drawnLevel two) two

/-- At the start the bearer is active and within the derived band. -/
theorem active_at_start : W.active 0 .bearer := And.intro (Nat.le_refl 1) (Nat.le_refl 2)

/-- **The rise above the derived cap ends the bearer.** The bearer requires what is held at need
one, which it meets at the start, and the beyond at need two. What is held rises from one to two;
the cap derived at the start is one (the beyond stands at the bearer's need, so the slack is
nothing). The beyond falls below the bearer's need, and the bearer is not active after the step:
derived from `Flow.Balances.excess_falls_short`. -/
theorem excess_ends_bearer :
    W.requires 0 .bearer .held ∧ 0 < W.need 0 .bearer .held ∧
      W.need 0 .bearer .held ≤ W.level 0 .held ∧
      W.level 0 .held + W.slack (fun _ => Who.bearer) [Part.beyond] 0 < W.level (0 + 1) .held ∧
      (∃ r, r ∈ [Part.beyond] ∧ W.level (0 + 1) r < W.need 0 .bearer r) ∧
      ¬ W.active (0 + 1) .bearer :=
  have ends := Flow.Balances.excess_falls_short (L := drawing) (ds := [Part.held]) (S := 0) (N := 1)
    (drawing_balances _ _) (dependent drawnLevel two)
    (fun t _ _ => drawing_gainless t) (met drawnLevel _ two (Nat.le_refl 2))
    (fixed drawnLevel _ 1) (Nat.lt_succ_self 1)
  ⟨trivial, Nat.zero_lt_one, Nat.le_refl 1, Nat.lt_succ_self 1, ends.1, ends.2⟩

/-- **The dweller is a case.** In `Diversion`, the store's rise ends the dweller, which does not
require the store: the law of `Flow.Balances.excess_falls_short` with the bearer apart from the
family. This rederives the ending of `DrawnBeyond.Dweller.rise_ends_dweller` from the stretch law. -/
theorem dweller_is_a_case :
    (∃ r, r ∈ [Diversion.Place.source] ∧
        (Diversion.web Diversion.divertedLevel).level (0 + 1) r <
          (Diversion.web Diversion.divertedLevel).need 0 .dweller r) ∧
      ¬ (Diversion.web Diversion.divertedLevel).active (0 + 1) .dweller :=
  Flow.Balances.excess_falls_short (L := Diversion.diverting) (ds := [Diversion.Place.store])
    Diversion.diverting_balances (Diversion.dependent Diversion.divertedLevel)
    (fun t _ _ => match t with
      | 0 => DrawnBeyond.whole_gainless Diversion.diverting 0 (Nat.le_refl 1) (Nat.le_refl 0)
      | _ + 1 => DrawnBeyond.whole_gainless Diversion.diverting _ (Nat.le_refl 0) (Nat.le_refl 0))
    (DrawnBeyond.met_source Diversion.divertedLevel 0 (Nat.le_refl 2))
    (DrawnBeyond.fixed_source Diversion.divertedLevel 0) (Nat.lt_succ_self 0)

/-- The levels of the drawing flow from a beyond at three: held from one to two, the beyond from
three to two. -/
def roomyLevel (t : Nat) : Part → Nat
  | .held => Witnesses.profile [1] 2 t
  | .beyond => Witnesses.profile [3] 2 t
  | .spare => 0

theorem roomy_balances (on : Nat → Prop) (need2 : Nat → Nat) :
    drawing.Balances (web roomyLevel on need2)
  | 0, .held => rfl
  | _ + 1, .held => rfl
  | 0, .beyond => rfl
  | _ + 1, .beyond => rfl
  | _, .spare => rfl

/-- The roomy world: the drawing flow from a beyond at three, the bearer read off support at need
two. -/
abbrev R : Web Who Part := web roomyLevel (supported roomyLevel two) two

/-- **The derived cap is exact.** With the beyond one above the bearer's need at the start, the
slack is one; balance, the whole gaining nothing, activity needing support, the met need and the
need as it was all hold, what is held rises to exactly its start with that slack, and the bearer
stays active: the cap of `Flow.Balances.active_within_cap` cannot be lowered. -/
theorem at_cap_stays :
    drawing.Balances R ∧ (∀ t, drawing.GainlessOn ([Part.held] ++ [Part.beyond]) t) ∧
      R.Dependent ∧ R.MetOn (fun _ => Who.bearer) [Part.beyond] 0 ∧
      (∀ r, r ∈ [Part.beyond] →
        R.requires 1 .bearer r ∧ R.need 0 .bearer r ≤ R.need 1 .bearer r) ∧
      R.level 1 .held = R.level 0 .held + R.slack (fun _ => Who.bearer) [Part.beyond] 0 ∧
      R.active 1 .bearer :=
  ⟨roomy_balances _ _, drawing_gainless, dependent roomyLevel two,
   met roomyLevel _ two (Nat.le_succ 2), fixed roomyLevel _ 1, rfl,
   And.intro (Nat.le_succ 1) (Nat.le_refl 2)⟩

/-- The beyond chosen for each condition: for what is held, the beyond; for the others, nothing. -/
def beyondOf : Part → List Part
  | .held => [.beyond]
  | .beyond => []
  | .spare => []

/-- **The band, derived, in the roomy world.** After the step the bearer is active, and from
`Flow.Balances.active_fitsBand` it stands within its band: at what is held, between its need, one,
and the derived cap, its level at the start with the slack beyond, two (what is held stands at
two); at the beyond, with nothing chosen beyond it, between its need, two, and its level at the
start, three. -/
theorem roomy_fitsBand :
    R.FitsBand (fun _ _ c => R.level 0 c + R.slack (fun _ => Who.bearer) (beyondOf c) 0)
      (R.level (0 + 1)) (0 + 1) .bearer :=
  Flow.Balances.active_fitsBand (L := drawing) (f := .bearer) (S := 0) (N := 1) (rest := beyondOf)
    (roomy_balances _ _) (dependent roomyLevel two)
    (fun c requires t _ _ => match c, requires with
      | .held, _ => drawing_gainless t
      | .beyond, _ => beyond_gainless t
      | .spare, no => nomatch no)
    (fun c requires => match c, requires with
      | .held, _ => met roomyLevel _ two (Nat.le_succ 2)
      | .beyond, _ => fun _ nothing => nomatch nothing
      | .spare, no => nomatch no)
    (fun c requires => match c, requires with
      | .held, _ => fixed roomyLevel _ 1
      | .beyond, _ => fun _ nothing => nomatch nothing
      | .spare, no => nomatch no)
    (And.intro (Nat.le_succ 1) (Nat.le_refl 2))

/-! ## Walls -/

/-- The drawing world with the bearer active throughout. -/
abbrev U : Web Who Part := web drawnLevel (fun _ => True) two

/-- **Without activity read off support, the bearer stays.** The drawing flow with the bearer
active throughout: balance, the whole gaining nothing, the met need, the need as it was and the
rise above the derived cap all hold, the bearer is short of its need, and it is active after the
step; activity there does not need support. -/
theorem unread_stays :
    drawing.Balances U ∧ (∀ t, drawing.GainlessOn ([Part.held] ++ [Part.beyond]) t) ∧
      U.MetOn (fun _ => Who.bearer) [Part.beyond] 0 ∧
      (∀ r, r ∈ [Part.beyond] →
        U.requires 1 .bearer r ∧ U.need 0 .bearer r ≤ U.need 1 .bearer r) ∧
      U.stock [Part.held] 0 + U.slack (fun _ => Who.bearer) [Part.beyond] 0 <
        U.stock [Part.held] 1 ∧
      U.level 1 .beyond < U.need 0 .bearer .beyond ∧
      U.active 1 .bearer ∧ ¬ U.Dependent :=
  ⟨drawing_balances _ _, drawing_gainless, met drawnLevel _ two (Nat.le_refl 2),
   fixed drawnLevel _ 1, Nat.lt_succ_self 1, Nat.lt_succ_self 1, trivial,
   fun dependent => Nat.lt_irrefl 1 (dependent 1 .bearer trivial .beyond trivial)⟩

/-- The bearer's need at the beyond, two at the start and one after. -/
def weakening : Nat → Nat := Witnesses.profile [2] 1

/-- The drawing world with the bearer read off support at the weakening need. -/
abbrev K : Web Who Part := web drawnLevel (supported drawnLevel weakening) weakening

/-- **With its need weakened, the bearer goes on by needing less.** The drawing flow, the bearer
read off support, its need at the beyond two at the start and one after: balance, the whole gaining
nothing, activity needing support, the met need and the rise above the derived cap all hold; the
bearer still requires the beyond after the step, but at a need smaller than at the start. The
beyond falls below the need at the start, yet the bearer is active after the step. -/
theorem weakened_stays :
    drawing.Balances K ∧ (∀ t, drawing.GainlessOn ([Part.held] ++ [Part.beyond]) t) ∧
      K.Dependent ∧ K.MetOn (fun _ => Who.bearer) [Part.beyond] 0 ∧
      K.requires 1 .bearer .beyond ∧ ¬ K.need 0 .bearer .beyond ≤ K.need 1 .bearer .beyond ∧
      K.stock [Part.held] 0 + K.slack (fun _ => Who.bearer) [Part.beyond] 0 <
        K.stock [Part.held] 1 ∧
      K.level 1 .beyond < K.need 0 .bearer .beyond ∧
      K.active 1 .bearer :=
  ⟨drawing_balances _ _, drawing_gainless, dependent drawnLevel weakening,
   met drawnLevel _ weakening (Nat.le_refl 2), trivial, Nat.lt_irrefl 1,
   Nat.lt_succ_self 1, Nat.lt_succ_self 1, And.intro (Nat.le_succ 1) (Nat.le_refl 1)⟩

/-- The sparing world, the bearer read off support at need two. -/
abbrev V : Web Who Part := web sparedLevel (supported sparedLevel two) two

/-- **Drawn from outside the beyond, the family passes the cap and the bearer stays.** In the
sparing flow, balance, activity needing support, the met need and the need as it was hold, and
what is held rises above the cap at the start with the slack beyond; the whole of what is held and
the beyond gains at the step (an inflow of one, from the spare), and the bearer is active after it.
The gainless premise binds. The cap of `Flow.Balances.excess_falls_short_inflow` (start, slack and
inflow) is reached exactly. Counting the spare, on which nothing depends, the whole gains nothing
and the cap of `Flow.Balances.excess_falls_short_past_free` (start, slack and spare) is reached
exactly: the stock nothing depends on counts in full. -/
theorem spared_stays :
    sparing.Balances V ∧ V.Dependent ∧ V.MetOn (fun _ => Who.bearer) [Part.beyond] 0 ∧
      (∀ r, r ∈ [Part.beyond] →
        V.requires 1 .bearer r ∧ V.need 0 .bearer r ≤ V.need 1 .bearer r) ∧
      V.stock [Part.held] 0 + V.slack (fun _ => Who.bearer) [Part.beyond] 0 <
        V.stock [Part.held] 1 ∧
      ¬ sparing.GainlessOn ([Part.held] ++ [Part.beyond]) 0 ∧
      total (steps 0 1) (sparing.inflow ([Part.held] ++ [Part.beyond])) = 1 ∧
      (∀ t, sparing.GainlessOn ([Part.held] ++ [Part.beyond] ++ [Part.spare]) t) ∧
      V.stock [Part.held] 1 =
        V.stock [Part.held] 0 + V.slack (fun _ => Who.bearer) [Part.beyond] 0 +
          V.stock [Part.spare] 0 ∧
      V.active 1 .bearer :=
  ⟨sparing_balances _ _, dependent sparedLevel two, met sparedLevel _ two (Nat.le_refl 2),
   fixed sparedLevel _ 1, Nat.lt_succ_self 1, sparing_gains, rfl, sparing_gainless, rfl,
   And.intro (Nat.le_succ 1) (Nat.le_refl 2)⟩

end Overfull

end ExcessElsewhere

end Becoming
