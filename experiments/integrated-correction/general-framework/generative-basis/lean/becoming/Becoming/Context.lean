import Becoming.Prelude

/-!
# Contextual worlds: claims shown in context

A `Frame` fixes whether each claim is realized by the configuration alone: what is shown of a
claim does not depend on what else is shown with it. This module states that as a commitment of
the representation and what follows where it fails, with no premise.

A claim is shown in a context (`Contextual`): `within k c` says that claim `c` lies within
context `k`, and `shows s k c` is what `k` shows of `c` at configuration `s`. Nothing is
decided and no choice is made.

* **Gluing is agreement where contexts meet.** What the contexts show at a configuration glues,
  one context-free reading agreeing with every context (`Contextual.Glues`), exactly where every
  two contexts a claim lies within show it alike (`Contextual.glues_iff_agree`, given a
  context each claim lies within).
* **Context-free claims are a commitment.** Read with its context, everything a context shows is
  a claim of a frame (`Contextual.indexed`, `Contextual.indexed_fits`). A frame of context-free
  claims fits exactly where what the contexts show glues at every configuration
  (`Contextual.fitsFree_iff`).
* **Where the possibilities do not glue, no configuration does.** If what each context can show
  depends only on the claims within it (`Local`) and no context-free reading lies within every
  context's possibilities (`NoGlobal`), then no configuration respecting them glues
  (`Contextual.not_glues`), and no frame of context-free claims fits a world one of whose
  configurations respects them (`Contextual.no_free_frame`), while the indexed frame does.
* **Two ways the parts fail a whole.** What a whole of possibilities allows within each context
  (`restrict`) is local (`restrict_local`), and the whole lies within what these glue to
  (`glued_of_whole`). The parts can fail it in two ways: they may not give it back
  (`PartsDetermine` fails; a relation held by the whole and by no part, as `Becoming.Description`
  shows for parity on Specker's pairs), or they may allow what no whole has: possibilities
  with no context-free reading, where some context allows something, are the parts of no whole
  (`no_whole`; `Specker.no_whole`, `Square.no_whole`).
* **Specker's three boxes** (1960): any two boxes may be opened together, and exactly one of the
  two opened holds the gem. Each opening's possibilities are local, every box can show either
  way in every opening it belongs to (`Specker.unforced`), no placement fits them all
  (`Specker.noGlobal`), and a world showing a gem in each opening exists (`Specker.respects`).
* **The Mermin–Peres square** (Mermin 1990, Peres 1990). Nine claims in three rows and three columns, each line
  holding three; a row's three values have even parity, as do the first two columns', and
  the third column's odd. Each line's possibilities are local, every cell can show either value
  in both its lines (`Square.unforced`), and no assignment fits all six lines
  (`Square.noGlobal`). Two-qubit observables realize the square, so what quantum measurements
  show is of this kind: `Becoming.Quantum` (P72q), which imports this module, checks it
  (`line_product`, `shows_support`, `support_shown`, `no_context_free_values`).

* **Laws in context.** A law can also hold in a context: a family gives each context its law
  (`pooledLaw`, `retainedLaw`). Forgetting which context supports a step pools the laws; the pooled
  law runs exactly the courses some single context runs, for an inhabited family, exactly where
  such courses compose (`pooledLaw_exact_iff_joinClosed`). Two contexts, one stepping from `0` to
  `1` and the other from `1` to `2`, pool into a course from `0` to `2` that no context runs
  (`CrossingContexts.pooled_crosses`, `CrossingContexts.not_inOne`). Retaining the context, as the
  indexed frame retains it for claims, runs exactly these courses (`retainedLaw_trace_iff`,
  `retainedLaw_realizes_inOne`). Where contexts and configurations change together
  (`evolvingLaw`), the law with the context forgotten (`erasedLaw`) runs the courses of the
  evolving law from every context exactly where every context can follow each forgotten step,
  which is the foundation's `projection_exact_iff` read along `Prod.snd`
  (`erasedLaw_exact_iff_lifts`); the contexts a course can arrive in are those its last step
  advances from the contexts its earlier part arrives in (`arrives_append`, `arrives_snoc`). A
  context can change within one course, and the course can end (`ChangingContext.joins`,
  `ChangingContext.ends`), and the forgotten law can take a step the given context cannot follow
  (`ChangingContext.erased_not_lifted`).
So a frame of context-free claims is a commitment of the representation: it holds of a world
exactly where what its contexts show glues, and in some worlds it cannot glue at any
configuration. Claims indexed by the context in which they are shown always fit, at the cost
that a claim shown in two contexts is two claims. Readings of this as wave and particle, as
the Kochen–Specker theorem, or as values being relations shown in context belong to the
study, not to this module.

**Classical sources.** Reading a family of values shown in context as gluing to one context-free
reading is the sheaf-theoretic account of contextuality (Abramsky and Brandenburger 2011), and
possibilities that are the parts of no whole are its logical contextuality; the parity form of the
obstruction, its cohomological reading and the magic-square games are credited in
`Becoming.Gluing` (Abramsky, Barbosa, Kishida, Lal and Mansfield 2015; Arkhipov 2012).

No ethical predicate, ranking or axiom occurs.

Contexts read as laws on configurations (`Contextual.indexed`, `Contextual.no_free_frame`,
`pooledLaw`, `retainedLaw`, `evolvingLaw`, `erasedLaw`, `Arrives` and the witnesses
`CrossingContexts` and `ChangingContext`) are in `Becoming.ContextArrivalTraces`, so this module
does not import the frame (board item W).
-/

namespace Becoming

universe u v w u' u''

/-- Claims shown in contexts: which claims lie within each context, and what it shows of each at
each configuration. -/
structure Contextual (S : Type u) (K : Type v) (C : Type w) (V : Type u') where
  within : K → C → Prop
  shows : S → K → C → V

/-- What each context can show depends only on the claims within it. -/
def Local {K : Type v} {C : Type w} {V : Type u'} (within : K → C → Prop)
    (support : K → (C → V) → Prop) : Prop :=
  ∀ k v v', (∀ c, within k c → v c = v' c) → support k v → support k v'

/-- No context-free reading lies within every context's possibilities. -/
def NoGlobal {K : Type v} {C : Type w} {V : Type u'} (support : K → (C → V) → Prop) : Prop :=
  ¬ ∃ v : C → V, ∀ k, support k v

/-- No context forces a claim: every claim can show every value in every context it lies
within. -/
def Unforced {K : Type v} {C : Type w} {V : Type u'} (within : K → C → Prop)
    (support : K → (C → V) → Prop) : Prop :=
  ∀ k c b, within k c → ∃ v, support k v ∧ v c = b

namespace Contextual

variable {S : Type u} {K : Type v} {C : Type w} {V : Type u'} (X : Contextual S K C V)

/-! ## Gluing -/

/-- At `s` what the contexts show glues: one context-free reading agrees with every context on
every claim within it. -/
def Glues (s : S) : Prop :=
  ∃ v : C → V, ∀ k c, X.within k c → X.shows s k c = v c

/-- At `s` every two contexts a claim lies within show it alike. -/
def Agree (s : S) : Prop :=
  ∀ k k' c, X.within k c → X.within k' c → X.shows s k c = X.shows s k' c

theorem Glues.agree {X : Contextual S K C V} {s : S} (glues : X.Glues s) : X.Agree s :=
  match glues with
  | ⟨_, hv⟩ => fun k k' c w w' => (hv k c w).trans (hv k' c w').symm

/-! ### Multi-report colouring & gluing (WT Fold #1) -/

/-- Two contexts conflict at configuration `s` when they both include some claim and show
different values for it. -/
def Conflict (s : S) (k k' : K) : Prop :=
  ∃ c, X.within k c ∧ X.within k' c ∧ X.shows s k c ≠ X.shows s k' c

theorem conflict_irrefl (s : S) (k : K) : ¬ X.Conflict s k k :=
  fun ⟨_, _, _, diff⟩ => diff rfl

theorem conflict_symm {s : S} {k k' : K} : X.Conflict s k k' → X.Conflict s k' k :=
  fun ⟨c, wk, wk', diff⟩ => ⟨c, wk', wk, Ne.symm diff⟩

/-- A palette colouring of contexts is proper at `s` when conflicting contexts receive
distinct palette colours. -/
def Proper {P : Type u''} (s : S) (colour : K → P) : Prop :=
  ∀ k k', X.Conflict s k k' → colour k ≠ colour k'

/-- A palette colouring of contexts is consistent at `s` when any two contexts given the
same colour show the same value on every claim they share. Equivalent to `Proper` whenever
value equality `DecidableEq V` is available, and constructive without it. -/
def Consistent {P : Type u''} (s : S) (colour : K → P) : Prop :=
  ∀ k k' c, X.within k c → X.within k' c → colour k = colour k' → X.shows s k c = X.shows s k' c

theorem Consistent.proper {P : Type u''} {s : S} {colour : K → P}
    (h : X.Consistent s colour) : X.Proper s colour :=
  fun k k' ⟨c, wk, wk', diff⟩ same => diff (h k k' c wk wk' same)

theorem Proper.consistent [DecidableEq V] {P : Type u''} {s : S} {colour : K → P}
    (h : X.Proper s colour) : X.Consistent s colour :=
  fun k k' c wk wk' same =>
    match decEq (X.shows s k c) (X.shows s k' c) with
    | isTrue eq => eq
    | isFalse neq => absurd same (h k k' ⟨c, wk, wk', neq⟩)

/-- A family of `P`-indexed reports realizes what contexts show at `s` when each context
can read every claim within it off its assigned report. -/
def Reports (P : Type u'') (s : S) : Prop :=
  ∃ (colour : K → P) (report : P → C → V),
    ∀ k c, X.within k c → report (colour k) c = X.shows s k c

theorem Reports.consistent {P : Type u''} {s : S} (r : X.Reports P s) :
    ∃ colour : K → P, X.Consistent s colour :=
  match r with
  | ⟨colour, report, fits⟩ =>
    ⟨colour, fun k k' c wk wk' same =>
      (fits k c wk).symm.trans ((congrArg (fun p => report p c) same).trans (fits k' c wk'))⟩

theorem Reports.proper {P : Type u''} {s : S} (r : X.Reports P s) :
    ∃ colour : K → P, X.Proper s colour :=
  match r.consistent with
  | ⟨colour, cons⟩ => ⟨colour, cons.proper⟩

/-- Given a consistent palette colouring and a constructive representative picker choosing a
context of the same colour covering each pair `(p, c)` in use, `P`-indexed reports realize
everything the contexts show at `s`. -/
theorem reports_of_consistent_with_picker {P : Type u''} {s : S} {colour : K → P}
    (cons : X.Consistent s colour) (pick : P → C → K)
    (covers : ∀ k c, X.within k c → X.within (pick (colour k) c) c ∧ colour (pick (colour k) c) = colour k) :
    X.Reports P s :=
  ⟨colour, fun p c => X.shows s (pick p c) c, fun k c wk =>
    match covers k c wk with
    | ⟨wpick, same⟩ => cons (pick (colour k) c) k c wpick wk same⟩

/-- Given a proper palette colouring with decidable values and a representative picker,
`P`-indexed reports realize everything the contexts show at `s`. -/
theorem reports_of_proper_with_picker [DecidableEq V] {P : Type u''} {s : S} {colour : K → P}
    (proper : X.Proper s colour) (pick : P → C → K)
    (covers : ∀ k c, X.within k c → X.within (pick (colour k) c) c ∧ colour (pick (colour k) c) = colour k) :
    X.Reports P s :=
  X.reports_of_consistent_with_picker proper.consistent pick covers

/-- One report (`P = Unit`) realizes all contexts iff what they show glues. -/
theorem one_reports_iff_glues (s : S) : X.Reports Unit s ↔ X.Glues s :=
  ⟨fun ⟨colour, report, fits⟩ =>
    ⟨report (), fun k c wk =>
      match colour k, fits k c wk with
      | (), h => h.symm⟩,
   fun ⟨v, hv⟩ => ⟨fun _ => (), fun _ => v, fun k c wk => (hv k c wk).symm⟩⟩

theorem consistent_unit_iff_agree (s : S) : X.Consistent s (fun _ => ()) ↔ X.Agree s :=
  ⟨fun h k k' c wk wk' => h k k' c wk wk' rfl, fun agree k k' c wk wk' _ => agree k k' c wk wk'⟩

theorem proper_unit_iff_agree [DecidableEq V] (s : S) : X.Proper s (fun _ => ()) ↔ X.Agree s :=
  ⟨fun h => (X.consistent_unit_iff_agree s).mp h.consistent,
   fun agree => ((X.consistent_unit_iff_agree s).mpr agree).proper⟩

/-- **What the contexts show glues exactly where contexts agree where they meet.**
Derived from `one_reports_iff_glues`, `reports_of_consistent_with_picker` (`P = Unit`), and
`consistent_unit_iff_agree`. -/
theorem glues_iff_agree (home : C → K) (covers : ∀ c, X.within (home c) c) (s : S) :
    X.Glues s ↔ X.Agree s :=
  ⟨Glues.agree, fun agree =>
    (X.one_reports_iff_glues s).mp
      (X.reports_of_consistent_with_picker ((X.consistent_unit_iff_agree s).mpr agree)
        (fun _ c => home c) fun _ c _ => ⟨covers c, rfl⟩)⟩

/-! ## Frames -/

/-! ## Where the possibilities do not glue -/

/-- What every context shows at `s` lies within its possibilities. -/
def Respects (support : K → (C → V) → Prop) (s : S) : Prop := ∀ k, support k (X.shows s k)

/-- **Where the possibilities allow no context-free reading, no configuration respecting them
glues.** -/
theorem not_glues {support : K → (C → V) → Prop} (loc : Local X.within support)
    (none : NoGlobal support) {s : S} (respects : X.Respects support s) : ¬ X.Glues s :=
  fun ⟨v, hv⟩ => none ⟨v, fun k => loc k (X.shows s k) v (fun c w => hv k c w) (respects k)⟩

end Contextual

/-! ## A whole and the readings of its parts -/

section Wholes

variable {K : Type v} {C : Type w} {V : Type u'}

/-- What a whole of possibilities allows within a context: the readings some possibility agrees
with on every claim within the context. -/
def restrict (within : K → C → Prop) (W : (C → V) → Prop) (k : K) (u : C → V) : Prop :=
  ∃ v, W v ∧ ∀ c, within k c → v c = u c

/-- A reading every context allows: what the descriptions of the parts glue to. -/
def Glued (support : K → (C → V) → Prop) (v : C → V) : Prop := ∀ k, support k v

/-- The parts of a whole give it back: every reading that every context allows is possible. -/
def PartsDetermine (within : K → C → Prop) (W : (C → V) → Prop) : Prop :=
  ∀ v, Glued (restrict within W) v → W v

/-- A whole lies within what its parts glue to. -/
theorem glued_of_whole {within : K → C → Prop} {W : (C → V) → Prop} {v : C → V} (h : W v) :
    Glued (restrict within W) v :=
  fun _ => ⟨v, h, fun _ _ => rfl⟩

/-- What a whole allows within a context depends only on the claims within it. -/
theorem restrict_local (within : K → C → Prop) (W : (C → V) → Prop) :
    Local within (restrict within W) :=
  fun _ _ _ same ⟨v, hv, agree⟩ => ⟨v, hv, fun c w => (agree c w).trans (same c w)⟩

/-- **Possibilities with no context-free reading, where some context allows something, are the
parts of no whole**, whatever lies within each context: locality is not used. Where nothing is
allowed anywhere, the empty whole has these parts. -/
theorem no_whole {within : K → C → Prop} {support : K → (C → V) → Prop}
    (none : NoGlobal support) (some : ∃ k u, support k u) :
    ¬ ∃ W : (C → V) → Prop, ∀ k u, support k u ↔ restrict within W k u :=
  fun ⟨_, parts⟩ => match some with
    | ⟨k, u, h⟩ => match (parts k u).mp h with
      | ⟨v, hv, _⟩ => none ⟨v, fun k' => (parts k' v).mpr ⟨v, hv, fun _ _ => rfl⟩⟩

end Wholes

/-! ## Specker's three boxes -/

namespace Specker

/-- Three boxes. -/
inductive Box where
  | a
  | b
  | c

/-- The three ways to open two of them. -/
inductive Opening where
  | ab
  | bc
  | ca

def first : Opening → Box
  | .ab => .a
  | .bc => .b
  | .ca => .c

def second : Opening → Box
  | .ab => .b
  | .bc => .c
  | .ca => .a

/-- An opening holds its two boxes. -/
def within (k : Opening) (x : Box) : Prop := x = first k ∨ x = second k

/-- Exactly one of the two opened holds the gem. -/
def support (k : Opening) (v : Box → Bool) : Prop := v (first k) ≠ v (second k)

theorem local_ : Local within support :=
  fun _ _ _ same h e => h ((same _ (.inl rfl)).trans (e.trans (same _ (.inr rfl)).symm))

theorem three_do_not : ∀ x y z : Bool, ¬ (x ≠ y ∧ y ≠ z ∧ z ≠ x) := by decide

/-- **No placement of gems fits every opening.** -/
theorem noGlobal : NoGlobal support :=
  fun ⟨v, hv⟩ => three_do_not (v .a) (v .b) (v .c) ⟨hv .ab, hv .bc, hv .ca⟩

/-- `marks x y`: `y` is `x`. -/
def marks : Box → Box → Bool
  | .a, .a => true
  | .b, .b => true
  | .c, .c => true
  | .a, .b => false
  | .a, .c => false
  | .b, .a => false
  | .b, .c => false
  | .c, .a => false
  | .c, .b => false

theorem marks_self : ∀ x, marks x x = true
  | .a => rfl
  | .b => rfl
  | .c => rfl

theorem marks_other : ∀ k, marks (first k) (second k) = false ∧ marks (second k) (first k) = false
  | .ab => ⟨rfl, rfl⟩
  | .bc => ⟨rfl, rfl⟩
  | .ca => ⟨rfl, rfl⟩

/-- **No opening forces a box**: every box can show either way in every opening it belongs to,
so whatever a box shows in one opening it can show in the other. -/
theorem unforced : Unforced within support :=
  fun k x b w => match w with
    | .inl e => ⟨fun y => cond (marks (first k) y) b (!b),
        by
          show cond (marks (first k) (first k)) b (!b) ≠ cond (marks (first k) (second k)) b (!b)
          rw [marks_self, (marks_other k).1]
          exact ListTests.ne_not b,
        by
          subst e
          show cond (marks (first k) (first k)) b (!b) = b
          rw [marks_self]
          rfl⟩
    | .inr e => ⟨fun y => cond (marks (second k) y) b (!b),
        by
          show cond (marks (second k) (first k)) b (!b) ≠ cond (marks (second k) (second k)) b (!b)
          rw [marks_self, (marks_other k).2]
          exact fun h => ListTests.ne_not b h.symm,
        by
          subst e
          show cond (marks (second k) (second k)) b (!b) = b
          rw [marks_self]
          rfl⟩

/-- A world with one configuration: each opening shows the gem in its first box. -/
def world : Contextual Unit Opening Box Bool := ⟨within, fun _ k y => marks (first k) y⟩

/-- It respects every opening's possibilities, so it glues nowhere. -/
theorem respects : world.Respects support () :=
  fun k => by
    show marks (first k) (first k) ≠ marks (first k) (second k)
    rw [marks_self, (marks_other k).1]
    exact fun h => nomatch h

theorem not_glues : ¬ world.Glues () :=
  world.not_glues local_ noGlobal respects

/-- **The openings' possibilities are the parts of no whole.** -/
theorem no_whole : ¬ ∃ W : (Box → Bool) → Prop, ∀ k u, support k u ↔ restrict within W k u :=
  Becoming.no_whole noGlobal (match unforced .ab .a true (.inl rfl) with
    | ⟨v, h, _⟩ => ⟨.ab, v, h⟩)

end Specker

/-! ## The Mermin–Peres square -/

namespace Square

/-- A cell: its row and its column. -/
abbrev Cell := Fin 3 × Fin 3

/-- The three positions, named without numerals: a numeral of `Fin 3` goes through an instance
whose proof uses `propext`. -/
def i0 : Fin 3 := ⟨0, by decide⟩
def i1 : Fin 3 := ⟨1, by decide⟩
def i2 : Fin 3 := ⟨2, by decide⟩

/-- A line holds three cells. -/
inductive Line where
  | row (i : Fin 3)
  | column (j : Fin 3)

def within : Line → Cell → Prop
  | .row i, p => p.1 = i
  | .column j, p => p.2 = j

/-- The cell at position `q` of a line. -/
def at_ : Line → Fin 3 → Cell
  | .row i, q => (i, q)
  | .column j, q => (q, j)

theorem within_at : ∀ (l : Line) (q : Fin 3), within l (at_ l q)
  | .row _, _ => rfl
  | .column _, _ => rfl

/-- The parity of three values. -/
def parity (x y z : Bool) : Bool := x ^^ (y ^^ z)

/-- Odd parity: only the third column (`true` is the outcome −1). -/
def odd : Line → Bool
  | .row _ => false
  | .column j => Nat.beq j.val 2

/-- A line's three values have the parity the line requires. -/
def support (l : Line) (v : Cell → Bool) : Prop :=
  parity (v (at_ l i0)) (v (at_ l i1)) (v (at_ l i2)) = odd l

theorem local_ : Local within support :=
  fun l v v' same h =>
    (congrArg (fun z => parity z (v' (at_ l i1)) (v' (at_ l i2))) (same _ (within_at l i0))).symm.trans
      ((congrArg (fun z => parity (v (at_ l i0)) z (v' (at_ l i2))) (same _ (within_at l i1))).symm.trans
        ((congrArg (fun z => parity (v (at_ l i0)) (v (at_ l i1)) z) (same _ (within_at l i2))).symm.trans h))

theorem nine : ∀ a b c d e f g h i : Bool,
    ¬ (parity a b c = false ∧ parity d e f = false ∧ parity g h i = false ∧
       parity a d g = false ∧ parity b e h = false ∧ parity c f i = true) := by decide

/-- **No assignment fits all six lines.** -/
theorem noGlobal : NoGlobal support :=
  fun ⟨v, hv⟩ => nine (v (i0, i0)) (v (i0, i1)) (v (i0, i2)) (v (i1, i0)) (v (i1, i1)) (v (i1, i2))
    (v (i2, i0)) (v (i2, i1)) (v (i2, i2))
    ⟨hv (.row i0), hv (.row i1), hv (.row i2), hv (.column i0), hv (.column i1), hv (.column i2)⟩

/-- The position of a cell within a line. -/
def pos : Line → Cell → Fin 3
  | .row _, p => p.2
  | .column _, p => p.1

theorem pos_at : ∀ (l : Line) (q : Fin 3), pos l (at_ l q) = q
  | .row _, _ => rfl
  | .column _, _ => rfl

theorem at_pos : ∀ (l : Line) (p : Cell), within l p → at_ l (pos l p) = p
  | .row _, (_, _), w => by cases w; rfl
  | .column _, (_, _), w => by cases w; rfl

/-- Values by position: `b` at position `q`, `t` at the next, `b` at the third. -/
def fill (q : Fin 3) (b t : Bool) (r : Fin 3) : Bool :=
  cond (Nat.beq r.val q.val) b (cond (Nat.beq r.val ((q.val + 1) % 3)) t b)

theorem fill_parity : ∀ (q : Fin 3) (b t : Bool), parity (fill q b t i0) (fill q b t i1) (fill q b t i2) = t ∧ fill q b t q = b := by
  decide

/-- **No line forces a cell**: every cell can show either value in both its lines. -/
theorem unforced : Unforced within support :=
  fun l p b w =>
    ⟨fun y => fill (pos l p) b (odd l) (pos l y),
     by
       show parity (fill (pos l p) b (odd l) (pos l (at_ l i0))) (fill (pos l p) b (odd l) (pos l (at_ l i1)))
         (fill (pos l p) b (odd l) (pos l (at_ l i2))) = odd l
       rw [pos_at, pos_at, pos_at]
       exact (fill_parity (pos l p) b (odd l)).1,
     (fill_parity (pos l p) b (odd l)).2⟩

/-- **The lines' possibilities are the parts of no whole.** -/
theorem no_whole : ¬ ∃ W : (Cell → Bool) → Prop, ∀ l u, support l u ↔ restrict within W l u :=
  Becoming.no_whole noGlobal (match unforced (.row i0) (i0, i0) true rfl with
    | ⟨v, h, _⟩ => ⟨.row i0, v, h⟩)

end Square

/-! ## Laws in context -/

section Laws

variable {I : Type u} {S : Type v} {A : Type w}

/-- The contexts one step advances to from the contexts in `possible`. -/
def Advance (R : I → S → A → I → S → Prop) (possible : I → Prop) (s : S) (a : A) (t : S)
    (j : I) : Prop :=
  ∃ i, possible i ∧ R i s a j t

end Laws

/-! ### Two contexts that pool into a crossing no context runs -/

/-! ### A context that changes within one course -/

namespace ChangingContext

/-- From `0` in context `false` to `1` in context `true`, then from `1` to `2` in context `true`. -/
def relation (i : Bool) (s : Nat) (_ : Unit) (j : Bool) (t : Nat) : Prop :=
  (i = false ∧ s = 0 ∧ j = true ∧ t = 1) ∨ (i = true ∧ s = 1 ∧ j = true ∧ t = 2)

/-- **The course ends at `2`.** -/
theorem ends (j : Bool) (t : Nat) : ¬ relation true 2 () j t
  | .inl ⟨on, _, _, _⟩ => Bool.noConfusion on
  | .inr ⟨_, two, _, _⟩ => Nat.noConfusion two fun one => Nat.noConfusion one

end ChangingContext

end Becoming
