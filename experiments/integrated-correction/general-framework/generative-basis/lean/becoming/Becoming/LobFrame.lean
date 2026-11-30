import Becoming.Kernel.Modal
import Becoming.GrammarMap
import Becoming.GrammarTransport
import Becoming.CommonResponse
import Becoming.Amounts

/-!
# Where the kernel box obeys Löb's axiom, and where a self-reading looking one step ahead is settled (`Becoming.LobFrame`)

Row MP, lane lob (30 November 2026). `Init`-only, no axioms.

**The frame condition of Löb's axiom, pointwise.** For the kernel's box
`Box R P x := ∀ y, R x y → P y` (`Becoming.Kernel.Modal.Box`), write
`LobAt R P x` for Löb's axiom read at `x`: `Box R (fun y => Box R P y → P y) x → Box R P x`.
Then `lobAt_iff` proves, with no classical principle:

  `(∀ P, LobAt R P x) ↔ ((∀ y z, R x y → R y z → R x z) ∧ «尽» R «一» x)`.

Löb's axiom holds at `x` for every predicate exactly where `R` is transitive on the triangles that
start at `x` and `x` ends on every branch of `R` (`Becoming.«尽»`, the grammar's inductive
accessibility). `«尽»` at `x` implies there is no infinite chain from `x` (`ends_no_line`); the
converse, from no infinite chain to `«尽»`, depends on branching, decidability and bar induction or
the fan theorem, and is not stated (`LOGIC.md` L-09, Q23). This is the pointwise form (van
Benthem's) of the frame correspondence for the provability logic GL, whose global form is
Segerberg's (transitive frames with a well-founded converse); it is not Löb's theorem. The global form is `lob_iff_frame`. Its
transitivity half is routed through the stock's 4-correspondence `Becoming.«诸承闭当且仅当传递»`
(`CommonResponse`), beside which Löb's correspondence sits; `lobAt_iff` alone also gives that half,
so the call is a seating, not a reduction.

Each clause does work, and the pointwise form is sharper:
* `lob_fails_nontransitive`: a three-point chain ends on every branch, but Löb fails at its start.
  On the same chain Löb's rule is sound while the axiom fails (`lob_rule_without_axiom`): the rule
  needs only `«尽»`, the axiom also needs transitivity.
* `lobAt_irrefl`, `lob_fails_at_loop`: Löb at `x` excludes a loop at `x`, so at one reflexive point,
  a transitive frame, Löb fails.
* `lob_at_without_global_trans`: on a five-edge frame Löb holds at `a` for every predicate while
  transitivity, and so Löb, fails at its successor `b`: pointwise Löb is not inherited.

Joined to the grammar by proof term:
* `ends_no_line` (calls `«延尽不并»`) and `xi_no_line` (calls `«生生不息»` and `«生生即延»`): what ends
  on every branch has no infinite line of continuations, and what ceases has no infinite line of
  renewals. These are the two one-step corollaries of `LOGIC.md` L-09. Both call
  `Becoming.yan_of_line` (`GrammarMap`: a line of continuations goes on along some branch, of which
  `Becoming.run_yan` is the case at a process's steps). Its converse at `L := «一»`, from `«延»` to a
  line, asked of every relation on a type of the first universe, is exactly dependent choice (`Becoming.yan_line_iff_dependentChoice`) and holds with
  nothing chosen within finitely many points (`Becoming.yan_line_of_list`): going on along some
  branch is having a line, choice-free from the line and exactly dependent choice toward it. The
  stock's recurrence form of the same obstruction is `Becoming.«尽则不屡»` (`GrammarLaws`).
  `lobAt_no_chain` and `lobAt_irrefl` go through `ends_no_line`.
* `ends_reach_iff` (its forward half calls `«尽之拉回»`): ending on every branch is the same for a
  relation and for its lines (`«相续»`).
* `lobAt_reach_iff_ends`, `not_lobAt_of_goes_on` (calls `«延尽不并»`), `xi_iff_lobAt` (calls
  `«息即尽»`): for the box over the lines of a pattern, Löb's axiom holds at `x` exactly where the
  pattern degenerates there (`«尽»`, `«退化»`); for the box over renewing-into, exactly where `x`
  ceases (`«息»`); and it fails wherever the pattern goes on along some branch (`«延»`).
* `lob_or_goes_on_iff_em`: a corollary of `«延尽之定当且仅当排中»` through one iff: that every point
  of every model goes on along some branch or obeys Löb for the box over its lines is exactly
  excluded middle.

Helpers and recognitions (no stock law called):
* `lob_excludes_reflexive` (calls only `lobAt_irrefl`): Löb's axiom and the T-schema cannot both
  hold at one point for every predicate. Read with the stock's T-correspondence
  `«诸承在内当且仅当自反»` (the T-schema everywhere is reflexivity everywhere), Löb and T together
  everywhere leave no point; that global form is told, not written, since it would only seat the
  stock law.
* `lob_rule_iff`: `«尽»`'s own induction principle restated as Löb's rule at `x` (a predicate
  progressive everywhere holds at `x`), with its converse.

**Modalized self-readings.** `F : (S → Prop) → S → Prop` is modalized over `R` when `F K x` depends
only on `K` at the `R`-successors of `x`. `modalized_fixed_unique`: two fixed points of a modalized
`F` agree wherever the frame ends. `fixed_unique_iff_ends`: at `x`, every modalized `F` has at most
one fixed-point value exactly where `x` ends on every branch; where it does not, the box itself has
two fixed points that differ there (everything, and the part that ends, `ends_box_fixed`). On a
ranked frame (`Ranked rank x y := rank y < rank x`, which ends everywhere by the amounts' falls law
`Becoming.Amounts.falls_end` pulled back along the rank (`ends_ranked`; `Below` is its case
`rank := id`)), a modalized `F` has a fixed point, unique up to pointwise `↔`, given by the finite
iterate: `approx`, `approx_settles`, `modalized_fixed_exists`, and
`modalized_fixed_iff_approx` (a predicate is a fixed point exactly where it agrees with the iterate
at every point). `approx` is a `Prop`-valued unfolding; no decision procedure is stated. This is
the semantic (frame) form of the uniqueness half of the de Jongh–Sambin fixed-point theorem, with existence on
ranked frames; it is not the syntactic theorem of GL. Unmodalized self-readings with two answers
stand beside it as contrasts, not calls: `Becoming.Undecided.truthTeller_keeps`,
`Becoming.ReflexivePrediction.ThresholdResponse.both_right`, and downward reference decided under
Kleene revision, `Becoming.Undecided.chain_decided`.

Recognitions, not theorems: reading `R` as the future of a course, "induction over the future is
sound exactly where every branch ahead ends" is a reading of `lob_rule_iff`; the frame relation
of provability logic is not time.
-/

namespace Becoming.LobFrame

open Becoming
open Becoming.Kernel.Modal

universe u

variable {S : Type u}

/-! ## 1. The frame condition of Löb's axiom -/

/-- Löb's axiom for the kernel box, read at `x`: if at every successor `Box R P → P`, then `Box R P`. -/
def LobAt (R : S → S → Prop) (P : S → Prop) (x : S) : Prop :=
  Box R (fun y => Box R P y → P y) x → Box R P x

/-- Löb's axiom at `x` for every predicate gives the 4-axiom at `x`: `Box R Q x → Box R (Box R Q) x`
(Löb at `fun y => Q y ∧ Box R Q y`). -/
theorem four_of_lobAt {R : S → S → Prop} {x : S} (h : ∀ P, LobAt R P x) (Q : S → Prop)
    (hQ : Box R Q x) : Box R (Box R Q) x :=
  fun y r => (h (fun y => Q y ∧ Box R Q y)
    (fun y r hb => ⟨hQ y r, fun z rz => (hb z rz).1⟩) y r).2

/-- Transitivity at `x` and ending on every branch at `x` give Löb's axiom at `x` for every
predicate: induction on `«尽»` at each successor, using only triangles that start at `x`. -/
theorem lobAt_of_frame {R : S → S → Prop} {x : S} (trans : ∀ y z, R x y → R y z → R x z)
    (ends : «尽» R «一» x) (P : S → Prop) : LobAt R P x := by
  intro hyp
  have key : ∀ y, «尽» R «一» y → R x y → P y := by
    intro y hy
    induction hy with
    | mk _ ih =>
      intro rxy
      exact hyp _ rxy fun z ryz => ih z ⟨ryz, trivial⟩ (trans _ _ rxy ryz)
  intro y rxy
  match ends with
  | .mk f => exact key y (f y ⟨rxy, trivial⟩) rxy

/-- **The frame condition of Löb's axiom, pointwise.** Löb's axiom holds at `x` for every
predicate exactly where `R` is transitive on the triangles starting at `x` and `x` ends on every
branch of `R`. No classical principle. -/
theorem lobAt_iff {R : S → S → Prop} {x : S} :
    (∀ P : S → Prop, LobAt R P x) ↔ ((∀ y z, R x y → R y z → R x z) ∧ «尽» R «一» x) :=
  ⟨fun h =>
    ⟨fun y z rxy ryz => four_of_lobAt h (R x) (fun _ r => r) y rxy z ryz,
     .mk fun y c => h («尽» R «一») (fun _ _ b => .mk fun z c' => b z c'.1) y c.1⟩,
   fun ⟨trans, ends⟩ P => lobAt_of_frame trans ends P⟩

/-- **The frame condition of Löb's axiom, globally** (Segerberg's correspondence for GL, read on
the kernel box): Löb's axiom holds everywhere exactly where `R` is transitive and every point ends
on every branch. The transitivity half is routed through the stock's 4-correspondence
`«诸承闭当且仅当传递»`, fed by `four_of_lobAt`; `lobAt_iff` alone also gives it, so the call seats
this law beside the stock's rather than reducing it. -/
theorem lob_iff_frame {R : S → S → Prop} :
    (∀ P x, LobAt R P x) ↔ ((∀ x y z, R x y → R y z → R x z) ∧ ∀ x, «尽» R «一» x) :=
  ⟨fun h =>
    ⟨(«诸承闭当且仅当传递» R).mp fun P x y hx r => four_of_lobAt (fun Q => h Q x) P hx y r,
     fun x => (lobAt_iff.mp fun P => h P x).2⟩,
   fun ⟨trans, ends⟩ P x => lobAt_iff.mpr ⟨trans x, ends x⟩ P⟩

/-- **What ends on every branch has no infinite line** (`«延尽不并»` with `Becoming.yan_of_line`):
no sequence starting at a point that ends on every branch is continued at every step. The first
one-step corollary that `LOGIC.md` L-09 names; `«尽则不屡»` is the stock's recurrence form of the same
obstruction. -/
theorem ends_no_line {R L : «际» S} {x : S} (h : «尽» R L x) (s : Nat → S) (start : s 0 = x) :
    ¬ ∀ n, «续» R L (s n) (s (n + 1)) :=
  fun line => «延尽不并» h (yan_of_line s start line)

/-- **What ceases has no infinite line of renewals** (`«生生不息»`, through `«生生即延»` and
`Becoming.yan_of_line`): no sequence starting at a ceasing point renews into its next point at
every step. The second one-step corollary that `LOGIC.md` L-09 names. -/
theorem xi_no_line {R E : «际» S} {x : S} (h : «息» R E x) (s : Nat → S) (start : s 0 = x) :
    ¬ ∀ n, «复生至» R E (s n) (s (n + 1)) :=
  fun line => «生生不息» (R := R) (E := E)
    («生生即延».mpr (yan_of_line s start fun n => ⟨line n, trivial⟩)) h

/-- Löb's axiom at `x` for every predicate excludes every infinite `R`-chain from `x`
(through `lobAt_iff` and `ends_no_line`). -/
theorem lobAt_no_chain {R : S → S → Prop} {x : S} (h : ∀ P, LobAt R P x) (s : Nat → S)
    (start : s 0 = x) : ¬ ∀ n, R (s n) (s (n + 1)) :=
  fun line => ends_no_line (lobAt_iff.mp h).2 s start fun n => ⟨line n, trivial⟩

/-- Löb's axiom at `x` for every predicate excludes a loop at `x`: the constant line is a case of
`lobAt_no_chain`. -/
theorem lobAt_irrefl {R : S → S → Prop} {x : S} (h : ∀ P, LobAt R P x) : ¬ R x x :=
  fun r => lobAt_no_chain h (fun _ => x) rfl fun _ => r

/-- The instance of `lobAt_irrefl` at one reflexive point: there Löb's axiom fails for some
predicate, though the frame is transitive. -/
theorem lob_fails_at_loop : ¬ ∀ P : Unit → Prop, LobAt (fun _ _ => True) P () :=
  fun h => lobAt_irrefl h trivial

/-- **Löb's axiom and the T-schema exclude each other at a point.** If at `s` Löb's axiom holds for
every predicate and `Box R P s → P s` holds for every `P`, there is nothing: the T-schema at `s` for
`P := R s` gives a loop at `s`, which Löb excludes (`lobAt_irrefl`, the only law called). Read with
the stock's T-correspondence `«诸承在内当且仅当自反»`, Löb and T together everywhere leave no point;
that global form is told, not written. -/
theorem lob_excludes_reflexive {R : S → S → Prop} {s : S} (lob : ∀ P, LobAt R P s)
    (inside : ∀ P : S → Prop, Box R P s → P s) : False :=
  lobAt_irrefl lob (inside (R s) fun _ r => r)

/-- What ends on every branch of continuation ends on every branch of its lines: a line from `x`
begins with a continuation step from `x` (`«及».one`, `«及».more`). -/
theorem ends_reach_of_ends {R L : «际» S} {x : S} (h : «尽» R L x) :
    «尽» («相续» R L) «一» x := by
  induction h with
  | mk _ ih =>
    exact .mk fun w c => match w, c.1 with
      | _, .one c' => ih _ c'
      | _, .more c' l => match ih _ c' with
        | .mk f => f _ ⟨l, trivial⟩

/-- **Ending on every branch is the same along a relation and along its lines.** The forward half
calls `«尽之拉回»` with the identity map. -/
theorem ends_reach_iff {R L : «际» S} {x : S} : «尽» («相续» R L) «一» x ↔ «尽» R L x :=
  ⟨fun h => «尽之拉回» (R' := «相续» R L) (L' := «一») (fun z => z) (fun _ => True)
      (fun _ _ _ _ => trivial) (fun _ _ _ c => ⟨.one c, trivial⟩) x trivial h,
   ends_reach_of_ends⟩

/-- **For the box over the lines of a pattern, Löb's axiom holds at `x` exactly where the pattern
ends on every branch there** (a case of `lobAt_iff`, with transitivity from `«及之传递»` and
`ends_reach_iff`). -/
theorem lobAt_reach_iff_ends {R L : «际» S} {x : S} :
    (∀ P, LobAt («相续» R L) P x) ↔ «尽» R L x :=
  ⟨fun h => ends_reach_iff.mp (lobAt_iff.mp h).2,
   fun h => lobAt_iff.mpr ⟨fun _ _ a b => «及之传递» a b, ends_reach_iff.mpr h⟩⟩

/-- Where a pattern goes on along some branch (`«延»`), Löb's axiom fails at that point for the box
over its lines (calls `«延尽不并»`). With `«生生即延»` it gives: where renewal goes on without end
(`«生生»`), Löb's axiom fails for the box over the lines of renewing-into. -/
theorem not_lobAt_of_goes_on {R L : «际» S} {x : S} (h : «延» R L x) :
    ¬ ∀ P, LobAt («相续» R L) P x :=
  fun l => «延尽不并» (lobAt_reach_iff_ends.mp l) h

/-- **Ceasing is Löb's axiom for the box over renewing-into** (`«息即尽»` then
`lobAt_reach_iff_ends`). -/
theorem xi_iff_lobAt {R E : «际» S} {x : S} :
    «息» R E x ↔ ∀ P, LobAt («相续» («复生至» R E) «一») P x :=
  «息即尽».trans lobAt_reach_iff_ends.symm

/-- A corollary of `«延尽之定当且仅当排中»` through `lobAt_reach_iff_ends`: that every point of every
model goes on along some branch or obeys Löb's axiom for the box over its lines is exactly
excluded middle. -/
theorem lob_or_goes_on_iff_em :
    (∀ (β : Type) (R L : «际» β) (x : β), «延» R L x ∨ ∀ P, LobAt («相续» R L) P x) ↔
      ∀ P : Prop, P ∨ ¬ P :=
  ⟨fun h => «延尽之定当且仅当排中».mp fun β R L x =>
      (h β R L x).imp id lobAt_reach_iff_ends.mp,
   fun em β R L x => («延尽之定当且仅当排中».mpr em β R L x).imp id lobAt_reach_iff_ends.mpr⟩

/-- A helper restating `«尽»`'s own induction principle as Löb's rule at `x`: every predicate that
holds wherever it holds at every successor holds at `x`, exactly where `x` ends on every branch.
The global rule (such a predicate holds everywhere, exactly where every point ends) is its
`∀`-lift and is not written. -/
theorem lob_rule_iff {R : S → S → Prop} {x : S} :
    (∀ P : S → Prop, (∀ y, Box R P y → P y) → P x) ↔ «尽» R «一» x :=
  ⟨fun h => h («尽» R «一») fun _ b => .mk fun z c => b z c.1,
   fun ends P prog => by
    induction ends with
    | mk _ ih => exact prog _ fun z r => ih z ⟨r, trivial⟩⟩

/-! ### Witnesses: each clause does work, and the pointwise form is sharper -/

/-- Three points. -/
inductive Three
  | a
  | b
  | c

/-- The chain `a → b → c`, not transitive. -/
inductive Chain : Three → Three → Prop
  | ab : Chain .a .b
  | bc : Chain .b .c

theorem chain_ends_c : «尽» Chain «一» Three.c :=
  .mk fun _ c => nomatch c.1

theorem chain_ends_b : «尽» Chain «一» Three.b :=
  .mk fun y c => match y, c.1 with
    | _, .bc => chain_ends_c

/-- The chain ends on every branch at `a`. -/
theorem chain_ends_a : «尽» Chain «一» Three.a :=
  .mk fun y c => match y, c.1 with
    | _, .ab => chain_ends_b

/-- At the start of the chain, which ends on every branch, Löb's axiom fails for some predicate:
the transitivity clause of `lobAt_iff` does work. -/
theorem lob_fails_nontransitive : ¬ ∀ P, LobAt Chain P Three.a :=
  fun h => nomatch (lobAt_iff.mp h).1 .b .c .ab .bc

/-- **Löb's rule without Löb's axiom.** On the chain, every point ends on every branch, so Löb's
rule is sound there (a predicate progressive everywhere holds everywhere, `lob_rule_iff`), while
Löb's axiom fails at `a` (`lob_fails_nontransitive`): the rule needs only `«尽»`, the axiom also
needs transitivity. -/
theorem lob_rule_without_axiom :
    (∀ P : Three → Prop, (∀ y, Box Chain P y → P y) → ∀ y, P y) ∧ ¬ ∀ P, LobAt Chain P Three.a :=
  ⟨fun P prog y => lob_rule_iff.mpr (show «尽» Chain «一» y from match y with
      | .a => chain_ends_a
      | .b => chain_ends_b
      | .c => chain_ends_c) P prog,
   lob_fails_nontransitive⟩

/-- Four points. -/
inductive Four
  | a
  | b
  | c
  | d

/-- Five edges: `a → b`, `a → c`, `a → d`, `b → c`, `c → d`. Transitive on the triangles from
`a`, not on those from `b`. -/
inductive Fan : Four → Four → Prop
  | ab : Fan .a .b
  | ac : Fan .a .c
  | ad : Fan .a .d
  | bc : Fan .b .c
  | cd : Fan .c .d

theorem fan_ends_d : «尽» Fan «一» Four.d :=
  .mk fun _ c => nomatch c.1

theorem fan_ends_c : «尽» Fan «一» Four.c :=
  .mk fun y c => match y, c.1 with
    | _, .cd => fan_ends_d

theorem fan_ends_b : «尽» Fan «一» Four.b :=
  .mk fun y c => match y, c.1 with
    | _, .bc => fan_ends_c

theorem fan_ends_a : «尽» Fan «一» Four.a :=
  .mk fun y c => match y, c.1 with
    | _, .ab => fan_ends_b
    | _, .ac => fan_ends_c
    | _, .ad => fan_ends_d

/-- **The pointwise condition is sharper than the global one, and pointwise Löb is not inherited.**
On the five-edge frame Löb's axiom holds at `a` for every predicate, while transitivity fails at
its successor `b` (`b → c → d`, no `b → d`), so Löb's axiom fails at `b`. -/
theorem lob_at_without_global_trans :
    (∀ P, LobAt Fan P Four.a) ∧ ¬ (∀ y z, Fan Four.b y → Fan y z → Fan Four.b z) ∧
      ¬ ∀ P, LobAt Fan P Four.b :=
  have notTrans : ¬ (∀ y z, Fan Four.b y → Fan y z → Fan Four.b z) :=
    fun h => nomatch h .c .d .bc .cd
  ⟨lobAt_iff.mpr ⟨fun y z r₁ r₂ => match y, z, r₁, r₂ with
      | _, _, .ab, .bc => .ac
      | _, _, .ac, .cd => .ad,
    fan_ends_a⟩,
   notTrans, fun h => notTrans (lobAt_iff.mp h).1⟩

/-! ## 2. Modalized self-readings -/

/-- `F` is modalized over `R`: `F K x` depends only on `K` at the `R`-successors of `x`. -/
def Modalized (R : S → S → Prop) (F : (S → Prop) → S → Prop) : Prop :=
  ∀ (K K' : S → Prop) (x : S), (∀ y, R x y → (K y ↔ K' y)) → (F K x ↔ F K' x)

/-- **Two fixed points of a modalized self-reading agree wherever the frame ends on every
branch** (induction on `«尽»`). -/
theorem modalized_fixed_unique {R : S → S → Prop} {F : (S → Prop) → S → Prop} {K K' : S → Prop}
    (mod : Modalized R F) (hK : ∀ y, K y ↔ F K y) (hK' : ∀ y, K' y ↔ F K' y) {x : S}
    (ends : «尽» R «一» x) : K x ↔ K' x := by
  induction ends with
  | mk _ ih => exact (hK _).trans ((mod K K' _ fun y r => ih y ⟨r, trivial⟩).trans (hK' _).symm)

/-- Ending on every branch is a fixed point of the box. -/
theorem ends_box_fixed {R : S → S → Prop} (y : S) : «尽» R «一» y ↔ Box R («尽» R «一») y :=
  ⟨fun h => match h with | .mk f => fun z r => f z ⟨r, trivial⟩,
   fun b => .mk fun z c => b z c.1⟩

/-- **Modalized self-readings are determinate at `x` exactly where `x` ends on every branch.**
Forward: the box is modalized and has the two fixed points `fun _ => True` and `«尽» R «一»`
(`ends_box_fixed`), so their agreement at `x` is ending at `x`. Backward: `modalized_fixed_unique`.
The global form (determinate everywhere exactly where every point ends) is its `∀`-lift and is not
written. -/
theorem fixed_unique_iff_ends {R : S → S → Prop} {x : S} :
    (∀ F, Modalized R F → ∀ K K' : S → Prop, (∀ y, K y ↔ F K y) → (∀ y, K' y ↔ F K' y) →
      (K x ↔ K' x)) ↔ «尽» R «一» x :=
  ⟨fun h => (h (Box R)
      (fun _ _ _ e => ⟨fun b y r => (e y r).mp (b y r), fun b y r => (e y r).mpr (b y r)⟩)
      (fun _ => True) («尽» R «一»)
      (fun _ => ⟨fun _ _ _ => trivial, fun _ => trivial⟩) ends_box_fixed).mp trivial,
   fun ends _ mod _ _ hK hK' => modalized_fixed_unique mod hK hK' ends⟩

/-! ### Ranked frames: one fixed point up to pointwise `↔`, given by the finite iterate -/

/-- The frame of finite depths: from depth `n` one sees every smaller depth. -/
def Below (n m : Nat) : Prop := m < n

/-- A frame ranked by `rank`: from `x` one sees every point of smaller rank. `Below` is the case
`rank := id` on the depths. -/
def Ranked (rank : S → Nat) (x y : S) : Prop := rank y < rank x

/-- Every point of a ranked frame ends on every branch: a step is a fall of a whole amount by at
least one, and such falls end (`Becoming.Amounts.falls_end` at `Amounts.whole`), pulled back along
the rank by `«尽之拉回»`. -/
theorem ends_ranked (rank : S → Nat) (x : S) : «尽» (Ranked rank) «一» x :=
  «尽之拉回» (L' := «一») rank (fun _ => True) (fun _ _ _ _ => trivial)
    (fun a _ _ c => ⟨⟨rank a, fun _ _ held => held, c.1⟩, trivial⟩) x trivial
    (Amounts.falls_end (M := Amounts.whole) (ε := 1) (rank x + 1) (rank x)
      (Amounts.whole_within (rank x)))

/-- Every depth ends on every branch of `Below`: the ranked frame at `rank := id`. -/
theorem ends_below (n : Nat) : «尽» Below «一» n :=
  ends_ranked id n

/-- Finite iteration of a self-reading from `True`. -/
def approx (F : (S → Prop) → S → Prop) : Nat → S → Prop
  | 0 => fun _ => True
  | k + 1 => F (approx F k)

/-- For a modalized `F` on a ranked frame, the iterates settle at a point of rank `m` after `m + 1`
rounds (proved by Löb's rule at each point, `lob_rule_iff`, with `ends_ranked`). -/
theorem approx_settles {rank : S → Nat} {F : (S → Prop) → S → Prop}
    (mod : Modalized (Ranked rank) F) :
    ∀ x j k, rank x < j → rank x < k → (approx F j x ↔ approx F k x) :=
  fun x => lob_rule_iff.mpr (ends_ranked rank x)
    (fun x => ∀ j k, rank x < j → rank x < k → (approx F j x ↔ approx F k x))
    fun x ih j k hj hk => match j, k, hj, hk with
      | 0, _, hj, _ => absurd hj (Nat.not_lt_zero (rank x))
      | _ + 1, 0, _, hk => absurd hk (Nat.not_lt_zero (rank x))
      | j + 1, k + 1, hj, hk =>
        mod (approx F j) (approx F k) x fun y r =>
          ih y r j k (Nat.lt_of_lt_of_le r (Nat.le_of_lt_succ hj))
            (Nat.lt_of_lt_of_le r (Nat.le_of_lt_succ hk))

/-- **A modalized self-reading on a ranked frame has a fixed point, given by the finite iterate**:
its value at `x` is the `rank x + 1`-th iterate there (a `Prop`, not a decided value). -/
theorem modalized_fixed_exists {rank : S → Nat} {F : (S → Prop) → S → Prop}
    (mod : Modalized (Ranked rank) F) :
    ∀ x, approx F (rank x + 1) x ↔ F (fun y => approx F (rank y + 1) y) x :=
  fun x => mod (approx F (rank x)) (fun y => approx F (rank y + 1) y) x fun y r =>
    approx_settles mod y (rank x) (rank y + 1) r (Nat.lt_succ_self (rank y))

/-- **A modalized self-reading on a ranked frame has one fixed point up to pointwise `↔`, the
iterate**: a predicate is a fixed point exactly where it agrees with the iterate at every point.
Forward:
`modalized_fixed_unique` with `ends_ranked` and `modalized_fixed_exists`; backward: `mod` and
`modalized_fixed_exists`. -/
theorem modalized_fixed_iff_approx {rank : S → Nat} {F : (S → Prop) → S → Prop}
    (mod : Modalized (Ranked rank) F) {K : S → Prop} :
    (∀ x, K x ↔ F K x) ↔ ∀ x, K x ↔ approx F (rank x + 1) x :=
  ⟨fun hK x => modalized_fixed_unique (K' := fun y => approx F (rank y + 1) y) mod hK
      (modalized_fixed_exists mod) (ends_ranked rank x),
   fun e x => (e x).trans ((modalized_fixed_exists mod x).trans
      (mod (fun y => approx F (rank y + 1) y) K x fun y _ => (e y).symm))⟩

end Becoming.LobFrame
