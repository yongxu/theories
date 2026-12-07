import Becoming.Prelude
import Becoming.GrammarLaws
import GenerativeCore
import Becoming.Kernel.Modal

/-!
# The Becoming spine: one frame for the whole unfolding

The core `Generative.Process` declares admissible changes of configuration. A
`Frame` adds one thing: which claims are realized at each configuration. Claims
describe differentiated realizations and their relations, not independent owners.
Which claims count as living and further generation, as basic conditions or as
significant is not part of the frame; such readings and premises are stated over
it in later layers. Evaluation therefore has no world model of its own.

This module supplies the combinators that ethics and dynamics modules repeatedly
rebuilt: infinite runs, the closure of a relation, reachability, invariants and new
realization. Runs, reachability and invariants are defined through the core `Trace`, so
results compose with the core's composition, product and transport theorems. Every
declaration has an empty axiom report.

**One closure, the grammar's.** A region is closed under a relation when whatever a member bears
the relation to is a member (`ClosedUnder`); one element lies within another's closure when every
closed region holding the other holds it (`WithinClosure`). Both are the grammar's, at the
relation: `ClosedUnder rel` is `«闭» rel` and `WithinClosure rel` is `«所闭» rel` of
`Becoming.GrammarLaws`, by definition (`closedUnder_iff_closed`, `withinClosure_iff_within`), and
their laws here are the grammar's closure laws at the relation. The closure is reflexive and
transitive, grows with the relation, is symmetric under a symmetric relation, and nothing
within it bears the relation to what lies beyond it (`WithinClosure.refl`,
`WithinClosure.trans`, `WithinClosure.mono`, `WithinClosure.symm`, `WithinClosure.not_rel`).
A region is an element's closure exactly when it holds the element, is closed and lies within
the closure (`closure_iff_certified`). An element *returns* along a relation where whatever lies
within its closure has it within its own (`ReturnsAlong`); its closure is then its loop, and one
returning element whose closure is the whole makes every closure the whole (`ReturnsAlong.loop`,
`ReturnsAlong.whole`). A group's closure is the union of its members' closures
(`WithinClosureOf`). A process's reach is the closure of its steps
(`reach_iff_withinClosure`), and an invariant is a region closed under them
(`invariant_iff_closedUnder`), so what holds where a process starts and is kept by its steps
holds wherever it reaches because the closure is closed (`Invariant.reach`). The closures of
the later layers, under feeding, influence, reach, sharing, coupling and pooled coupling, and
the scope a presupposition reaches, are this closure under their relations. `ClosedUnder`,
`WithinClosure` and their laws moved here unchanged, with their names, from
`Becoming.Feedback`, and `WithinClosureOf` from `Becoming.Selection`, now defined as the union it
was proved to be (board item EC1, 21 October 2026), all stated for elements of any type. `ReturnsAlong`
and its three laws moved here, with their names, from `Becoming.FlowCenters` (route (b)'s join,
9 November 2026), and `Flow.ReachReturns` of `Becoming.Centers` is its case along affecting.
-/

namespace Becoming

open Generative

universe u v w

/-- One unfolding: a declared process and the claims realized at each configuration. -/
structure Frame (S : Type u) (A : Type v) (C : Type w) where
  P : Process S A
  realized : S → C → Prop

variable {S : Type u} {A : Type v} {C : Type w}

/-! ## Runs -/

/-- An infinite execution: every successive configuration is an admissible step. -/
structure Run (P : Process S A) where
  state : Nat → S
  act : Nat → A
  step : ∀ n, P.step (state n) (act n) (state (n + 1))

/-- The `k` actions of a run from time `n`. -/
def Run.window {P : Process S A} (r : Run P) : Nat → Nat → List A
  | _, 0 => []
  | n, k + 1 => r.act n :: r.window (n + 1) k

/-- Every finite window of a run is a core trace. -/
theorem Run.window_trace {P : Process S A} (r : Run P) :
    ∀ k n, Trace P (r.state n) (r.window n k) (r.state (n + k))
  | 0, n => .nil _
  | k + 1, n => by
    have shift : n + 1 + k = n + (k + 1) := (Nat.succ_add n k).trans (Nat.add_succ n k).symm
    exact .cons (r.step n) (shift ▸ Run.window_trace r k (n + 1))

/-- **Two runs stay related** where each pair of steps keeps the relation and the moves at each
step are related wherever the runs have been related up to it. -/
theorem runs_related {S S' A A' : Type} {P : Process S A} {P' : Process S' A'}
    (R : S → S' → Prop) (Act : A → A' → Prop)
    (keep : ∀ s s' a a' u u', R s s' → Act a a' → P.step s a u → P'.step s' a' u' → R u u')
    (r : Run P) (r' : Run P') (start : R (r.state 0) (r'.state 0))
    (acts : ∀ n, (∀ k, k ≤ n → R (r.state k) (r'.state k)) → Act (r.act n) (r'.act n)) :
    ∀ n k, k ≤ n → R (r.state k) (r'.state k)
  | 0, k, le => match k, le with
    | 0, _ => start
    | _ + 1, le => absurd le (Nat.not_succ_le_zero _)
  | n + 1, k, le =>
    have ih := runs_related R Act keep r r' start acts n
    match Nat.lt_or_eq_of_le le with
    | .inl before => ih k (Nat.le_of_lt_succ before)
    | .inr same => same ▸
        keep _ _ _ _ _ _ (ih n (Nat.le_refl n)) (acts n ih) (r.step n) (r'.step n)

/-! ## Closure -/

/-- A region is closed under a relation: whatever a member bears the relation to is a member. It
is the grammar's closed region `«闭»` at the relation. -/
def ClosedUnder {X : Type u} (rel : X → X → Prop) (region : X → Prop) : Prop :=
  «闭» rel region

/-- `g` lies within `f`'s closure under a relation: every region closed under it that holds `f`
holds `g`. It is the grammar's closure `«所闭»` at the relation. -/
def WithinClosure {X : Type u} (rel : X → X → Prop) (f g : X) : Prop :=
  «所闭» rel f g

/-- A region closed under a relation is the grammar's closed region, by definition. -/
theorem closedUnder_iff_closed {X : Type u} {rel : X → X → Prop} {region : X → Prop} :
    ClosedUnder rel region ↔ «闭» rel region :=
  Iff.rfl

/-- Lying within a closure is the grammar's, by definition. -/
theorem withinClosure_iff_within {X : Type u} {rel : X → X → Prop} {f g : X} :
    WithinClosure rel f g ↔ «所闭» rel f g :=
  Iff.rfl

namespace WithinClosure

variable {X : Type u} {rel rel' : X → X → Prop}

/-- An element lies within its own closure (`«所闭之自反»`). -/
theorem refl (f : X) : WithinClosure rel f f :=
  «所闭之自反» rel f

/-- A closure is transitive (`«所闭之传递»`). -/
theorem trans {f g h : X} (first : WithinClosure rel f g) (second : WithinClosure rel g h) :
    WithinClosure rel f h :=
  «所闭之传递» first second

/-- What an element bears the relation to lies within its closure (`«缘在所闭»`). -/
theorem of_rel {f g : X} (related : rel f g) : WithinClosure rel f g :=
  «缘在所闭» related

/-- A larger relation has a larger closure (`«所闭之单调»`). -/
theorem mono (larger : ∀ g h, rel g h → rel' g h) {f g : X} (within : WithinClosure rel f g) :
    WithinClosure rel' f g :=
  «所闭之单调» larger f g within

/-- Under a symmetric relation the closure is symmetric (`«所闭之对称»`). -/
theorem symm (symmetric : ∀ g h, rel g h → rel h g) {f g : X} (within : WithinClosure rel f g) :
    WithinClosure rel g f :=
  «所闭之对称» symmetric f g within

/-- Nothing within a closure bears the relation to what lies beyond it (`«所闭之界»`). -/
theorem not_rel {f g h : X} (within : WithinClosure rel f g) (beyond : ¬ WithinClosure rel f h) :
    ¬ rel g h :=
  «所闭之界» within beyond

end WithinClosure

/-- An element's closure is closed under the relation (`«所闭之闭»`). -/
theorem closedUnder_withinClosure {X : Type u} {rel : X → X → Prop} (f : X) :
    ClosedUnder rel (WithinClosure rel f) :=
  «所闭之闭» rel f

/-- **A certificate of a closure.** A region is an element's closure exactly when it holds the
element, is closed under the relation and lies within the element's closure: what the region
holds is reached, and nothing reached leaves it (`«所闭之证»`). -/
theorem closure_iff_certified {X : Type u} {rel : X → X → Prop} {region : X → Prop} {f : X} :
    (∀ g, region g ↔ WithinClosure rel f g) ↔
      region f ∧ ClosedUnder rel region ∧ ∀ g, region g → WithinClosure rel f g :=
  «所闭之证»

/-- **Certified regions apart are closures apart.** Where a closed region holds `f` but not `g`,
`g` is not within `f`'s closure (`«闭而外则不所闭»`). -/
theorem not_within_of_closed {X : Type u} {rel : X → X → Prop} {region : X → Prop} {f g : X}
    (closed : ClosedUnder rel region) (holds : region f) (outside : ¬ region g) :
    ¬ WithinClosure rel f g :=
  «闭而外则不所闭» closed holds outside

/-- `c` *returns* along a relation: whatever lies within its closure has `c` within its own
closure. Along affecting this is `Flow.ReachReturns`: whatever a formation can affect can affect
it. -/
def ReturnsAlong {X : Type u} (rel : X → X → Prop) (c : X) : Prop :=
  ∀ g, WithinClosure rel c g → WithinClosure rel g c

/-- A returning element's own closure is its loop: what lies within it has the element within its
own closure. -/
theorem ReturnsAlong.loop {X : Type u} {rel : X → X → Prop} {c g : X} (returns : ReturnsAlong rel c)
    (within : WithinClosure rel c g) : WithinClosure rel c g ∧ WithinClosure rel g c :=
  ⟨within, returns g within⟩

/-- Where every closure is the whole, every element returns. -/
theorem returnsAlong_of_whole {X : Type u} {rel : X → X → Prop}
    (whole : ∀ f g, WithinClosure rel f g) (c : X) : ReturnsAlong rel c :=
  fun g _ => whole g c

/-- **One returning element whose closure is the whole makes every closure the whole.** -/
theorem ReturnsAlong.whole {X : Type u} {rel : X → X → Prop} {c : X} (returns : ReturnsAlong rel c)
    (whole : ∀ g, WithinClosure rel c g) : ∀ f g, WithinClosure rel f g :=
  fun f g => (returns f (whole f)).trans (whole g)

/-- `g` lies within a group's closure under a relation: within some member's closure. -/
def WithinClosureOf {X : Type u} (rel : X → X → Prop) (group : X → Prop) (g : X) : Prop :=
  ∃ f, group f ∧ WithinClosure rel f g

/-- **A group's closure is the union of its members' closures**, by definition. -/
theorem withinClosureOf_iff {X : Type u} {rel : X → X → Prop} {group : X → Prop} {g : X} :
    WithinClosureOf rel group g ↔ ∃ f, group f ∧ WithinClosure rel f g :=
  Iff.rfl

/-- What lies within a member's closure lies within the group's. -/
theorem WithinClosureOf.of_member {X : Type u} {rel : X → X → Prop} {group : X → Prop} {f g : X}
    (member : group f) (within : WithinClosure rel f g) : WithinClosureOf rel group g :=
  ⟨f, member, within⟩

/-- A group's closure lies in every region closed under the relation that holds every member: it
is the least such region. -/
theorem WithinClosureOf.least {X : Type u} {rel : X → X → Prop} {group : X → Prop} {g : X}
    (within : WithinClosureOf rel group g) (region : X → Prop) (closed : ClosedUnder rel region)
    (holds : ∀ f, group f → region f) : region g :=
  match within with
  | ⟨f, member, inside⟩ => inside region closed (holds f member)

/-- A group's closure is closed under the relation. -/
theorem closedUnder_withinClosureOf {X : Type u} {rel : X → X → Prop} {group : X → Prop} :
    ClosedUnder rel (WithinClosureOf rel group) :=
  fun _ _ ⟨f, member, within⟩ related => ⟨f, member, within.trans (WithinClosure.of_rel related)⟩

/-- The closure of the group holding one element is that element's closure. -/
theorem withinClosureOf_single {X : Type u} {rel : X → X → Prop} {f g : X} :
    WithinClosureOf rel (fun x => x = f) g ↔ WithinClosure rel f g :=
  ⟨fun ⟨_, same, within⟩ => same ▸ within, fun within => ⟨f, rfl, within⟩⟩

/-! ## Reachability -/

/-- Some finite admissible path leads from `s` to `t`. -/
def Reach (P : Process S A) (s t : S) : Prop := ∃ as, Trace P s as t

theorem Reach.refl (P : Process S A) (s : S) : Reach P s s := ⟨[], .nil s⟩

theorem Reach.of_step {P : Process S A} {s t : S} {a : A} (h : P.step s a t) : Reach P s t :=
  ⟨[a], .cons h (.nil t)⟩

theorem Reach.trans {P : Process S A} {s m t : S} :
    Reach P s m → Reach P m t → Reach P s t
  | ⟨xs, hx⟩, ⟨ys, hy⟩ => ⟨xs ++ ys, trace_append_iff.mpr ⟨m, hx, hy⟩⟩

/-- A step-preserving map carries reachability (core `trace_map`). -/
theorem Reach.map {S' : Type u} {P : Process S A} {Q : Process S' A} {f : S → S'}
    (preserve : ∀ s a t, P.step s a t → Q.step (f s) a (f t)) {s t : S} :
    Reach P s t → Reach Q (f s) (f t)
  | ⟨as, h⟩ => ⟨as, trace_map preserve h⟩

/-- A summary whose steps lift from every concrete configuration reflects
reachability (core `trace_lift`). -/
theorem Reach.lift {S' : Type u} {P : Process S A} {Q : Process S' A} {q : S → S'}
    (lift : ∀ s a r, Q.step (q s) a r → ∃ t, P.step s a t ∧ q t = r) {s : S} {r : S'} :
    Reach Q (q s) r → ∃ t, Reach P s t ∧ q t = r
  | ⟨_, h⟩ => match trace_lift lift h with
    | ⟨t, path, same⟩ => ⟨t, ⟨_, path⟩, same⟩

/-- One step of a process, whatever its action. -/
def Steps (P : Process S A) (s t : S) : Prop := ∃ a, P.step s a t

/-- The end of a core trace lies within its start's closure under the steps. -/
theorem withinClosure_of_trace {P : Process S A} :
    ∀ {s : S} {as : List A} {t : S}, Trace P s as t → WithinClosure (Steps P) s t
  | _, _, _, .nil x => WithinClosure.refl x
  | _, _, _, .cons step rest => (WithinClosure.of_rel ⟨_, step⟩).trans (withinClosure_of_trace rest)

/-- **Reach is the closure of the steps.** A configuration is reached from another exactly
when it lies within the other's closure under one step of the process. -/
theorem reach_iff_withinClosure {P : Process S A} {s t : S} :
    Reach P s t ↔ WithinClosure (Steps P) s t :=
  ⟨fun ⟨_, path⟩ => withinClosure_of_trace path,
   fun within => within (Reach P s) (fun _ _ reached ⟨_, step⟩ => reached.trans (.of_step step))
     (Reach.refl P s)⟩

/-- A run reaches every later configuration from every earlier one. -/
theorem Run.reach {P : Process S A} (r : Run P) (n k : Nat) :
    Reach P (r.state n) (r.state (n + k)) :=
  ⟨r.window n k, r.window_trace k n⟩

/-! ## Invariants -/

/-- A property preserved by every admissible step. -/
def Invariant (P : Process S A) (I : S → Prop) : Prop :=
  ∀ s a t, P.step s a t → I s → I t

theorem Invariant.trace {P : Process S A} {I : S → Prop} (inv : Invariant P I)
    {s t : S} {as : List A} (h : Trace P s as t) : I s → I t := by
  induction h with
  | nil => exact id
  | cons step _ ih => exact fun held => ih (inv _ _ _ step held)

/-- An invariant is a region closed under the steps. -/
theorem invariant_iff_closedUnder {P : Process S A} {I : S → Prop} :
    Invariant P I ↔ ClosedUnder (Steps P) I :=
  ⟨fun inv s t held ⟨a, step⟩ => inv s a t step held,
   fun closed s a t step held => closed s t held ⟨a, step⟩⟩

/-- What holds where a process starts and is kept by its steps holds wherever it reaches: the
closure of the steps is closed. -/
theorem Invariant.reach {P : Process S A} {I : S → Prop} (inv : Invariant P I)
    {s t : S} (reached : Reach P s t) : I s → I t :=
  reach_iff_withinClosure.mp reached I (invariant_iff_closedUnder.mp inv)

theorem Invariant.run {P : Process S A} {I : S → Prop} (inv : Invariant P I)
    (r : Run P) (start : I (r.state 0)) : ∀ n, I (r.state n)
  | 0 => start
  | n + 1 => inv _ _ _ (r.step n) (inv.run r start n)

/-! ## New realization -/

/-- A claim of the given reading realized at `t` and not recorded as realized
before. Following the core convention, the configuration retains whatever history
the question needs, so `before` is an observable of the configuration itself. -/
def Novel (F : Frame S A C) (reading : C → Prop) (before : S → C → Prop) (t : S) : Prop :=
  ∃ c, reading c ∧ F.realized t c ∧ ¬ before t c

/-- Novelty is monotone in the reading. -/
theorem Novel.mono {F : Frame S A C} {reading reading' : C → Prop} {before : S → C → Prop}
    {t : S} (sub : ∀ c, reading c → reading' c) : Novel F reading before t → Novel F reading' before t
  | ⟨c, read, real, fresh⟩ => ⟨c, sub c read, real, fresh⟩

/-! ## Processes and Quotient Blindness (`Tier 0a`) -/

/-- The process with one step, from `a` to `b`, by any move. -/
def singleProcess {S : Type u} (A : Type v) (a b : S) : Process S A :=
  ⟨fun s _ t => s = a ∧ t = b⟩

/-- Predicate `P` respects an agreement relation `Agree` when `Agree`-related states preserve `P`. -/
def Respects {U : Type u} (Agree : U → U → Prop) (P : U → Prop) : Prop :=
  ∀ x y, Agree x y → P x → P y

/-- For any agreement relation, an `Agree`-respecting certificate pointwise equivalent to `PropU`
exists iff `PropU` itself respects `Agree`. -/
theorem factorizing_cert_iff_respects {U : Type u} {Agree : U → U → Prop} {PropU : U → Prop} :
    (∃ cert : U → Prop, Respects Agree cert ∧ ∀ u, cert u ↔ PropU u) ↔
    Respects Agree PropU :=
  ⟨fun ⟨cert, hResp, hEq⟩ =>
     _root_.Becoming.Kernel.Modal.closed_iff_respects.mp
       (_root_.Becoming.Kernel.Modal.factorizing_cert_iff_closed.mp
         ⟨cert, _root_.Becoming.Kernel.Modal.closed_iff_respects.mpr hResp, hEq⟩),
   fun hResp =>
     match _root_.Becoming.Kernel.Modal.factorizing_cert_iff_closed.mpr
         (_root_.Becoming.Kernel.Modal.closed_iff_respects.mpr hResp) with
     | ⟨cert, hClosed, hEq⟩ =>
         ⟨cert, _root_.Becoming.Kernel.Modal.closed_iff_respects.mp hClosed, hEq⟩⟩

/-- **Tier 0a Common Indistinguishability Bus (`agree_refutes_factorizing_cert`):**
Whenever `u₁, u₂ : U` agree under `Agree` while disagreeing on `PropU`, any `Agree`-invariant
certificate `cert : U → Prop` (1) if sound, withholds certification on `u₁`, (2) if complete,
falsely certifies `u₂`, and (3) cannot be both complete and sound. -/
theorem agree_refutes_factorizing_cert {U : Type u} {Agree : U → U → Prop} {PropU : U → Prop}
    {u₁ u₂ : U} (hAgree : Agree u₁ u₂) (hYes : PropU u₁) (hNo : ¬ PropU u₂)
    (cert : U → Prop) (hResp : ∀ x y, Agree x y → cert x → cert y) :
    ((∀ u, cert u → PropU u) → ¬ cert u₁) ∧
    ((∀ u, PropU u → cert u) → cert u₂) ∧
    ¬ ((∀ u, PropU u → cert u) ∧ (∀ u, cert u → PropU u)) :=
  _root_.Becoming.Kernel.Modal.agree_refutes_closed_cert hAgree hYes hNo cert
    (_root_.Becoming.Kernel.Modal.closed_iff_respects.mpr hResp)

/-- Quotient widening iff-law: a finer relation `AgreeWide` (refining `AgreeCoarse`) admits a
pointwise-exact factorizing certificate iff `PropU` respects `AgreeWide`. Retained for backward
compatibility; see `widening_refines_separates` for the strict separation form that genuinely
consumes `hRefines`. -/
theorem widening_heals_iff {U : Type u} {AgreeCoarse AgreeWide : U → U → Prop} {PropU : U → Prop}
    (_hRefines : ∀ x y, AgreeWide x y → AgreeCoarse x y) :
    (∃ cert : U → Prop, Respects AgreeWide cert ∧ ∀ u, cert u ↔ PropU u) ↔
    Respects AgreeWide PropU :=
  factorizing_cert_iff_respects

/-- Widening separates a witnessed split `(u₁, u₂)` (`PropU u₁ ∧ ¬ PropU u₂`) only if
`¬ AgreeWide u₁ u₂`. -/
theorem widening_heals_pair_breaks_agree {U : Type u} {AgreeWide : U → U → Prop}
    {PropU : U → Prop} {u₁ u₂ : U} (hYes : PropU u₁) (hNo : ¬ PropU u₂)
    (hRespect : Respects AgreeWide PropU) :
    ¬ AgreeWide u₁ u₂ :=
  _root_.Becoming.Kernel.Modal.widening_pair_breaks_agree hYes hNo
    (_root_.Becoming.Kernel.Modal.closed_iff_respects.mpr hRespect)

/-- **Strict Widening Separation (`widening_refines_separates`):**
When `AgreeWide` refines `AgreeCoarse` (`hRefines`), `AgreeCoarse` merges a witnessed split
`(u₁, u₂)` (`PropU u₁ ∧ ¬ PropU u₂`), and `AgreeWide` admits an exact respecting certificate for
`PropU`: (1) every `AgreeCoarse`-respecting certificate remains `AgreeWide`-respecting (using
`hRefines`), (2) `AgreeCoarse` admits no exact respecting certificate for `PropU`,
(3) `¬ AgreeWide u₁ u₂`, and (4) `AgreeWide` strictly refines `AgreeCoarse`. -/
theorem widening_refines_separates {U : Type u} {AgreeCoarse AgreeWide : U → U → Prop}
    {PropU : U → Prop}
    (hRefines : ∀ x y, AgreeWide x y → AgreeCoarse x y)
    {u₁ u₂ : U} (hCoarse : AgreeCoarse u₁ u₂) (hYes : PropU u₁) (hNo : ¬ PropU u₂)
    (hWide : ∃ cert : U → Prop, Respects AgreeWide cert ∧ ∀ u, cert u ↔ PropU u) :
    (∀ cert : U → Prop, Respects AgreeCoarse cert → Respects AgreeWide cert) ∧
    (¬ ∃ cert : U → Prop, Respects AgreeCoarse cert ∧ ∀ u, cert u ↔ PropU u) ∧
    (¬ AgreeWide u₁ u₂) ∧
    (∃ x y, AgreeCoarse x y ∧ ¬ AgreeWide x y) :=
  have hModal := _root_.Becoming.Kernel.Modal.widening_refines_separates hRefines hCoarse hYes hNo
    (match hWide with
     | ⟨cert, hResp, hEq⟩ =>
         ⟨cert, _root_.Becoming.Kernel.Modal.closed_iff_respects.mpr hResp, hEq⟩)
  ⟨fun cert hC =>
     _root_.Becoming.Kernel.Modal.closed_iff_respects.mp
       (hModal.1 cert (_root_.Becoming.Kernel.Modal.closed_iff_respects.mpr hC)),
   fun ⟨cert, hC, hEq⟩ =>
     hModal.2.1 ⟨cert, _root_.Becoming.Kernel.Modal.closed_iff_respects.mpr hC, hEq⟩,
   hModal.2.2.1,
   hModal.2.2.2⟩

/-! ## Deterministic Maps, Operational Maps, Contextual Summaries & Parameter Independence (`L0`) -/

/-- Deterministic discrete transition process induced by a state endomap `step : S → S`. -/
def detProcess {S : Type u} (step : S → S) : Process S Unit :=
  ⟨fun s _ t => t = step s⟩

/-- Typed operational map `S → T` whose carrier types encode state admissibility. -/
structure AdmissibleMap (S : Type u) (T : Type v) where
  apply : S → T

/-- Identity admissible map on any carrier `S`. -/
def AdmissibleMap.id (S : Type u) : AdmissibleMap S S :=
  ⟨fun s => s⟩

/-- Sequential composition of typed admissible maps `S → T → W`. -/
def AdmissibleMap.comp {S : Type u} {T : Type v} {W : Type w}
    (g : AdmissibleMap T W) (f : AdmissibleMap S T) : AdmissibleMap S W :=
  ⟨fun s => g.apply (f.apply s)⟩

/-- Contextual indistinguishability across `live : C → S → Prop`: the kernel's `Kernel.Modal.ContextEq`. -/
abbrev ContextEq {C : Type u} {S : Type v} (live : C → S → Prop) (s t : S) : Prop :=
  _root_.Becoming.Kernel.Modal.ContextEq live s t

/-- Contextual dominance: the kernel's `Kernel.Modal.ContextDominates`. -/
abbrev ContextDominates {C : Type u} {S : Type v} (live : C → S → Prop) (s t : S) : Prop :=
  _root_.Becoming.Kernel.Modal.ContextDominates live s t

/-- A pointwise exact summary `q : S → Q` of `live`: the kernel's `Kernel.Modal.ExactSummary`. -/
abbrev ExactSummary {C : Type u} {S : Type v} {Q : Type w}
    (live : C → S → Prop) (q : S → Q) : Prop :=
  _root_.Becoming.Kernel.Modal.ExactSummary live q

/-- Contextual equivalence `ContextEq live` forms a grammar equivalence class (`«类»`). -/
theorem contextEq_is_grammar_class {C : Type u} {S : Type v} (live : C → S → Prop) :
    «类» (ContextEq live) :=
  _root_.Becoming.Kernel.Modal.contextEq_is_grammar_class live

/-- **Zero-Axiom Contextual Summary Factorization (`exactSummary_iff_fibers`):**
`q : S → Q` admits a pointwise-exact decoder across all contexts `c : C` iff `q`-fibers preserve
`ContextEq live` (`0` axioms, constructing `decode c z := ∃ s, q s = z ∧ live c s` without `propext`,
`funext`, or `Quot`). -/
theorem exactSummary_iff_fibers {C : Type u} {S : Type v} {Q : Type w}
    (live : C → S → Prop) (q : S → Q) :
    ExactSummary live q ↔ ∀ s t, q s = q t → ContextEq live s t :=
  _root_.Becoming.Kernel.Modal.exactSummary_iff_fibers live q

/-- Parameter independence: `law d v` does not vary with `v`. This is the kernel's `Kernel.Modal.ParamIndep`. -/
abbrev ParamIndependent {D : Type u} {V : Type v} (law : D → V → Prop) : Prop :=
  _root_.Becoming.Kernel.Modal.ParamIndep law

/-- Any predicate over `D` alone is independent of every parameter type `V`. -/
theorem paramIndependent_of_dynamics {D : Type u} {V : Type v} (law : D → Prop) :
    ParamIndependent (fun d (_ : V) => law d) :=
  _root_.Becoming.Kernel.Modal.paramIndep_of_dynamics law

/-- Any parameter-independent law holding at `(d, v)` admits every rival parameter `v₀` violating `Target`. -/
theorem ParamIndependent.admits_rival {D : Type u} {V : Type v} {law : D → V → Prop}
    (ind : ParamIndependent law) {Target : V → Prop} {d : D} {v : V}
    (holds : law d v) {v₀ : V} (fails : ¬ Target v₀) :
    law d v₀ ∧ ¬ Target v₀ :=
  _root_.Becoming.Kernel.Modal.ParamIndep.admits_rival ind holds fails

/-- Universal `not_entails`: if `law` is independent of `V` and some `v₀` violates `Target`, then any
`law` entailing `Target` holds of no `d` at any `v`. -/
theorem ParamIndependent.not_entails {D : Type u} {V : Type v} {law : D → V → Prop}
    (ind : ParamIndependent law) {Target : V → Prop}
    (entails : ∀ d v, law d v → Target v)
    {v₀ : V} (fails : ¬ Target v₀) {d : D} {v : V} :
    ¬ law d v :=
  _root_.Becoming.Kernel.Modal.ParamIndep.not_entails ind entails fails

/-- Instance-dependent `not_entails_dep` for `Target : D → V → Prop`. -/
theorem ParamIndependent.not_entails_dep {D : Type u} {V : Type v} {law : D → V → Prop}
    (ind : ParamIndependent law) {Target : D → V → Prop}
    (entails : ∀ d v, law d v → Target d v)
    {d : D} {v₀ : V} (fails : ¬ Target d v₀) {v : V} :
    ¬ law d v :=
  _root_.Becoming.Kernel.Modal.ParamIndep.not_entails_dep ind entails fails

/-- Refutation form: no satisfiable parameter-independent law entails `Target` when a counter-parameter exists. -/
theorem ParamIndependent.cannot_entail {D : Type u} {V : Type v} {law : D → V → Prop}
    (ind : ParamIndependent law) {Target : V → Prop}
    {d : D} {v : V} (holds : law d v) {v₀ : V} (fails : ¬ Target v₀) :
    ¬ (∀ d' v', law d' v' → Target v') :=
  _root_.Becoming.Kernel.Modal.ParamIndep.cannot_entail ind holds fails

/-- Instance-dependent refutation form for `Target : D → V → Prop`. -/
theorem ParamIndependent.cannot_entail_dep {D : Type u} {V : Type v} {law : D → V → Prop}
    (ind : ParamIndependent law) {Target : D → V → Prop}
    {d : D} {v : V} (holds : law d v) {v₀ : V} (fails : ¬ Target d v₀) :
    ¬ (∀ d' v', law d' v' → Target d' v') :=
  _root_.Becoming.Kernel.Modal.ParamIndep.cannot_entail_dep ind holds fails

/-- Sharp holding-witness biconditional: a satisfiable `V`-independent law entails `Target` iff `∀ v', Target v'`. -/
theorem ParamIndependent.entails_iff_universal {D : Type u} {V : Type v} {law : D → V → Prop}
    (ind : ParamIndependent law) {Target : V → Prop} {d : D} {v : V} (holds : law d v) :
    (∀ d' v', law d' v' → Target v') ↔ ∀ v', Target v' :=
  _root_.Becoming.Kernel.Modal.ParamIndep.entails_iff_universal ind holds

/-! ## Observation-Prefix Lockstep & Constructive Complementary Resolution (`L0`, `0` Axioms) -/

/-- Iterative state update driven by an observation stream `o : Nat → O`. -/
def obsStreamState {S : Type u} {O : Type v} (init : S) (upd : S → O → S) (o : Nat → O) : Nat → S
  | 0 => init
  | t + 1 => upd (obsStreamState init upd o t) (o t)

/-- **Universal Moore/Mealy Observation-Prefix Lockstep (`obs_prefix_lockstep`):**
Any two streams agreeing on `[0, T)` induce identical controller states at `T` (`0` axioms). -/
theorem obs_prefix_lockstep {S : Type u} {O : Type v} (init : S) (upd : S → O → S)
    (o₁ o₂ : Nat → O) :
    ∀ (T : Nat), (∀ t, t < T → o₁ t = o₂ t) →
      obsStreamState init upd o₁ T = obsStreamState init upd o₂ T
  | 0, _ => rfl
  | T + 1, hEq =>
    have ih := obs_prefix_lockstep init upd o₁ o₂ T (fun t ht => hEq t (Nat.lt_trans ht (Nat.lt_succ_self T)))
    (congrArg (fun s => upd s (o₁ T)) ih).trans (congrArg (upd (obsStreamState init upd o₂ T)) (hEq T (Nat.lt_succ_self T)))

/-- Policy `pol : X → Act` respects an equivalence-free indistinguishability relation `Agree`
(`和非同` Wall #6: `Agree` need not be transitive or symmetric). -/
def PolicyRespects {X : Type u} {Act : Type w} (Agree : X → X → Prop) (pol : X → Act) : Prop :=
  ∀ x y, Agree x y → pol x = pol y

/-- Refining `Agree` with a typed signal `sig : X → Sig` (`Sig` need not be `Bool`). -/
def RefinedAgree {X : Type u} {Sig : Type v} (Agree : X → X → Prop) (sig : X → Sig) (x y : X) : Prop :=
  Agree x y ∧ sig x = sig y

/-- **Unresolved-Fiber Joint-Action Obstruction (`unresolved_fiber_forces_joint_action`):**
If `Agree x₁ x₂` and no single action is safe on both `x₁` and `x₂`, no `Agree`-respecting policy
succeeds on both (`0` axioms). -/
theorem unresolved_fiber_forces_joint_action {X : Type u} {Act : Type w}
    {Agree : X → X → Prop} {Safe : X → Act → Prop} {x₁ x₂ : X}
    (hAgree : Agree x₁ x₂) (hDisjoint : ∀ a, ¬ (Safe x₁ a ∧ Safe x₂ a))
    (pol : X → Act) (hResp : PolicyRespects Agree pol) :
    ¬ (Safe x₁ (pol x₁) ∧ Safe x₂ (pol x₂)) :=
  fun ⟨hs1, hs2⟩ => hDisjoint (pol x₁) ⟨hs1, (hResp x₁ x₂ hAgree) ▸ hs2⟩

/-- **Universal Redundancy / Clone Wall (`aligned_signal_preserves_policies_iff`, `同` vs `和`):**
Any signal `sig` that is already invariant across `Agree`-pairs leaves the space of admissible
policies strictly unchanged (`0` axioms). -/
theorem aligned_signal_preserves_policies_iff {X : Type u} {Sig : Type v} {Act : Type w}
    {Agree : X → X → Prop} {sig : X → Sig} (hAligned : PolicyRespects Agree sig) (pol : X → Act) :
    PolicyRespects (RefinedAgree Agree sig) pol ↔ PolicyRespects Agree pol :=
  ⟨fun h x y hxy => h x y ⟨hxy, hAligned x y hxy⟩, fun h x y ⟨hxy, _⟩ => h x y hxy⟩

/-- **Constructive Complementary Resolution & Headroom Sandwich (`complementary_resolution_headroom_sandwich`, `相异而相成`):**
When `Agree x₁ x₂` forces every `Agree`-respecting policy to overdraw `res` against `floor > 0` on
`x₁` or `x₂`, a complementary signal (`sig x₁ ≠ sig x₂`) with acquisition debit `sigDraw` strictly
opens `floor`-viability on `{x₁, x₂}` for any refined-observation-respecting policy `polFine`
(`PolicyRespects (RefinedAgree Agree sig) polFine`) whenever
`floor + sigDraw + draw xᵢ (polFine xᵢ) ≤ res` (`0` axioms). -/
theorem complementary_resolution_headroom_sandwich {X : Type u} {Sig : Type v} {Act : Type w}
    {Agree : X → X → Prop} {draw : X → Act → Nat}
    {x₁ x₂ : X} {floor res sigDraw : Nat}
    (hFloorPos : 0 < floor)
    (hAgree : Agree x₁ x₂)
    (hCoarseBreach : ∀ a, res < floor + draw x₁ a ∨ res < floor + draw x₂ a)
    (sig : X → Sig)
    (hSep : sig x₁ ≠ sig x₂)
    (polFine : X → Act)
    (hFineResp : PolicyRespects (RefinedAgree Agree sig) polFine)
    (hHeadroom₁ : floor + sigDraw + draw x₁ (polFine x₁) ≤ res)
    (hHeadroom₂ : floor + sigDraw + draw x₂ (polFine x₂) ≤ res) :
    ¬ RefinedAgree Agree sig x₁ x₂ ∧
    PolicyRespects (RefinedAgree Agree sig) polFine ∧
    (∀ pol : X → Act, PolicyRespects Agree pol →
      res - draw x₁ (pol x₁) < floor ∨ res - draw x₂ (pol x₂) < floor) ∧
    (floor ≤ (res - sigDraw) - draw x₁ (polFine x₁) ∧
     floor ≤ (res - sigDraw) - draw x₂ (polFine x₂)) := by
  have add_le_of_sub : ∀ {d : Nat}, floor ≤ res - d → floor + d ≤ res := fun {d} hle =>
    match Nat.lt_or_ge res d with
    | .inl hlt =>
      have hz : res - d = 0 := sub_eq_zero_of_le (Nat.le_of_lt hlt)
      have hpos : 0 < res - d := Nat.lt_of_lt_of_le hFloorPos hle
      absurd (hz ▸ hpos) (Nat.lt_irrefl 0)
    | .inr hge => (Naturals.sub_add_cancel hge) ▸ Nat.add_le_add_right hle d
  refine ⟨fun hRef => hSep hRef.2, hFineResp, fun pol hResp => ?_, ?_, ?_⟩
  · cases hCoarseBreach (pol x₁) with
    | inl hlt1 =>
      exact .inl (Nat.lt_of_not_ge fun hge => Nat.not_le_of_lt hlt1 (add_le_of_sub hge))
    | inr hlt2 =>
      have hlt2' : res < floor + draw x₂ (pol x₂) := (hResp x₁ x₂ hAgree) ▸ hlt2
      exact .inr (Nat.lt_of_not_ge fun hge => Nat.not_le_of_lt hlt2' (add_le_of_sub hge))
  · have h1 : (sigDraw + draw x₁ (polFine x₁)) + floor ≤ res :=
      (Nat.add_comm floor (sigDraw + draw x₁ (polFine x₁))) ▸
        ((Nat.add_assoc floor sigDraw (draw x₁ (polFine x₁))) ▸ hHeadroom₁)
    exact (Naturals.sub_sub res sigDraw (draw x₁ (polFine x₁))).symm ▸ Naturals.le_sub_of_add_le h1
  · have h1 : (sigDraw + draw x₂ (polFine x₂)) + floor ≤ res :=
      (Nat.add_comm floor (sigDraw + draw x₂ (polFine x₂))) ▸
        ((Nat.add_assoc floor sigDraw (draw x₂ (polFine x₂))) ▸ hHeadroom₂)
    exact (Naturals.sub_sub res sigDraw (draw x₂ (polFine x₂))).symm ▸ Naturals.le_sub_of_add_le h1

end Becoming
