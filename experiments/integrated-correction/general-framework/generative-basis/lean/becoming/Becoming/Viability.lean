import Becoming.Frame
import Becoming.CommonResponse
import Becoming.CoreHelpers
import Becoming.Kernel.Modal
import Becoming.Kernel.DissipativeOpen
import Becoming.Kernel.Enriched

/-!
# Viability: where no course leaves a guard

A guard `guard : S → Prop` marks the configurations in which an activity can go on. This module
states, for every process, exactly where no course leaves the guard, and reads the statement on
laws of change driven by admissible disturbances.

* **The kernel and its certificates.** The invariance kernel of a guard holds the configurations
  from which no course leaves it (`Kernel`). A certificate is a set of configurations within the
  guard that every step keeps (`Certificate`: within, and a `Frame` invariant). No course from
  `s` leaves the guard exactly when some certificate contains `s` (`kernel_iff_certificate`);
  the kernel is itself a certificate (`kernel_certificate`) and contains every other
  (`Certificate.kernel`), so it is the largest. The kernel is what holds throughout the closure of
  the steps (`kernel_iff_held`), so these two laws are the grammar's law of the largest closed
  region inside a region (`«所闭之承最大»`) at a process's steps, and are proved from it. One step: a
  configuration is in the kernel exactly when it is within the guard and every successor is in the
  kernel (`kernel_step_iff`). The kernel is `Kernel.Modal.Gfp` of the guarded step
  (`kernel_iff_gfp`), and the one-step law is that fixed point's equation (`Kernel.Modal.gfp_fixed`).
  If a list covers the guard, the kernel is `regionStep` applied to the guard as many times as
  the list is long (`kernel_iff_iter`). If a list of length n + 1 covers every configuration,
  n applications suffice (`kernel_iff_iter_pred_length`).
  The guard alone need not be a certificate (`Leaves.within_not_kernel`).
* **Laws of change under disturbances.** A law `f : S → A → S` with an admissibility condition
  `adm` on disturbances is a process (`disturbed`): its traces are the admissible courses,
  ending where the law takes the start (`trace_disturbed_iff`). Given one admissible
  disturbance, no history driven by admissible disturbances ever leaves the guard exactly when
  some set containing the start lies within the guard and is closed under every admissible
  disturbance (`never_leaves_iff_certificate`). Without an admissible disturbance the histories
  constrain nothing and the law fails (`needs_admissible`).
* **Draws dominated by an edge.** Where the law keeps a transitive relation `rel` at every
  disturbance, and every admissible disturbance gives a step related to the step at an
  admissible edge `e`: once one step at the edge keeps `a` related to `a`, every admissible
  disturbance keeps the set `{x | rel x a}` (`below_closed`), and `a` is in the kernel of that
  set exactly when `rel a a` and `rel (f a e) a` (`kept_below_iff`). No reflexivity is assumed.
  The mirror, for the set `{x | rel a x}`, is the same theorem at the converse relation.
* **Guarded histories.** A guarded law stops (`none`) at the first step beginning or ending
  outside the guard, and a stopped history stays stopped (`guardedStep_none`). A guarded
  history agrees with the history at every time exactly when the history stays within the guard
  (`guarded_iff`), so the certificate law holds for guarded histories as well
  (`guarded_never_fails_iff`).

The certificate condition is local: one step from each configuration of the set. Which guard
marks what an activity needs, and which disturbances are admissible, are supplied with each
application; nothing here says that some certificate exists. No premise is added; every
declaration has an empty axiom report.
-/

namespace Becoming

open Generative

universe u v w

namespace Viability

variable {S : Type u} {A : Type v}

/-! ## The kernel and its certificates -/

/-- The **invariance kernel** of a guard: the configurations from which no course leaves it. -/
def Kernel (P : Process S A) (guard : S → Prop) (s : S) : Prop :=
  ∀ t, Reach P s t → guard t

/-- A **certificate** for a guard: configurations within the guard that every step keeps. -/
structure Certificate (P : Process S A) (guard : S → Prop) (K : S → Prop) : Prop where
  within : ∀ s, K s → guard s
  closed : Invariant P K

/-- **The kernel is what holds throughout the closure of the steps**: the grammar's `«承»` along
the converse of `«所闭»` at the process's steps. -/
theorem kernel_iff_held {P : Process S A} {guard : S → Prop} {s : S} :
    Kernel P guard s ↔ «承» («逆» («所闭» (Steps P))) guard s :=
  ⟨fun kept t within => kept t (reach_iff_withinClosure.mpr within),
   fun held t reach => held t (reach_iff_withinClosure.mp reach)⟩

/-- The invariance kernel of a guard is `Kernel.Modal.Gfp` of the guarded step of the process:
`Kernel.Modal.gfp_step_viability` with its sides exchanged. -/
theorem kernel_iff_gfp {P : Process S A} {guard : S → Prop} {s : S} :
    Kernel P guard s ↔
      _root_.Becoming.Kernel.Modal.Gfp
        (_root_.Becoming.Kernel.Modal.guardBoxOp
          (_root_.Becoming.Kernel.Modal.procStepRel P) guard) s :=
  (_root_.Becoming.Kernel.Modal.gfp_step_viability P guard s).symm

section Kernels

open Iteration
variable {P : Process S A} {guard : S → Prop}

/-- If all guarded states are listed, the kernel is the guard after `regionStep` has been
applied to it as many times as the list is long. -/
theorem kernel_iff_iter {all : List S} (within : ∀ x, guard x → x ∈ all) {s : S} :
    Kernel P guard s ↔ iter (regionStep (Steps P) guard) guard all.length s :=
  kernel_iff_held.trans (held_iff_iter (Steps P) guard within)

/-- If a list of length n + 1 holds every state, the kernel consists of the states in
iterate n (`Iteration.iter`) of the process's region step from the guard. -/
theorem kernel_iff_iter_pred_length {all : List S} (every : ∀ x, x ∈ all)
    {n : Nat} (len : all.length = n + 1) {s : S} :
    Kernel P guard s ↔ iter (regionStep (Steps P) guard) guard n s :=
  kernel_iff_held.trans (held_iff_iter_pred_length (Steps P) guard every len)
end Kernels

/-- **Every certificate lies within the kernel**: a region inside the guard and closed under the
steps lies within what holds throughout their closure (`«闭在内则在所闭之承»`). -/
theorem Certificate.kernel {P : Process S A} {guard K : S → Prop} (cert : Certificate P guard K)
    {s : S} (held : K s) : Kernel P guard s :=
  kernel_iff_held.mpr («闭在内则在所闭之承» cert.within (invariant_iff_closedUnder.mp cert.closed) held)

/-- **The kernel is a certificate**: what holds throughout the closure of the steps lies inside the
guard and is closed under them (`«所闭之承在内»`, `«所闭之承闭»`). -/
theorem kernel_certificate (P : Process S A) (guard : S → Prop) :
    Certificate P guard (Kernel P guard) :=
  ⟨fun _ kept => «所闭之承在内» (Steps P) (kernel_iff_held.mp kept),
   invariant_iff_closedUnder.mpr fun x y kept step =>
     kernel_iff_held.mpr («所闭之承闭» (Steps P) guard x y (kernel_iff_held.mp kept) step)⟩

/-- **No course from `s` leaves the guard exactly when some certificate contains `s`**
(routed through `Kernel.Modal.gfp_step_viability_iff_cert`). -/
theorem kernel_iff_certificate {P : Process S A} {guard : S → Prop} {s : S} :
    Kernel P guard s ↔ ∃ K : S → Prop, K s ∧ Certificate P guard K :=
  (kernel_iff_gfp.trans (_root_.Becoming.Kernel.Modal.gfp_step_viability_iff_cert P guard s)).trans
    ⟨fun ⟨K, hs, hWithin, hInv⟩ => ⟨K, hs, ⟨hWithin, hInv⟩⟩,
     fun ⟨K, hs, cert⟩ => ⟨K, hs, cert.within, cert.closed⟩⟩

/-- **The kernel is the largest certificate**: it is one, and it contains every other. -/
theorem kernel_largest {P : Process S A} {guard : S → Prop} :
    Certificate P guard (Kernel P guard) ∧
      ∀ K : S → Prop, Certificate P guard K → ∀ s, K s → Kernel P guard s :=
  ⟨kernel_certificate P guard, fun _ cert _ held => cert.kernel held⟩

/-- **One step.** A configuration is in the kernel exactly when it is within the guard and every
successor is in the kernel. The law is `Kernel.Modal.gfp_fixed` at the guarded step, read through
`kernel_iff_gfp`. -/
theorem kernel_step_iff {P : Process S A} {guard : S → Prop} {s : S} :
    Kernel P guard s ↔ guard s ∧ ∀ a t, P.step s a t → Kernel P guard t :=
  kernel_iff_gfp.trans
    ((_root_.Becoming.Kernel.Modal.gfp_fixed
        (_root_.Becoming.Kernel.Modal.guardBoxOp_mono
          (_root_.Becoming.Kernel.Modal.procStepRel P) guard) s).trans
      ⟨fun ⟨inside, next⟩ => ⟨inside, fun a t step => kernel_iff_gfp.mpr (next t ⟨a, step⟩)⟩,
       fun ⟨inside, next⟩ => ⟨inside, fun t ⟨a, step⟩ => kernel_iff_gfp.mp (next a t step)⟩⟩)

/-- A wider guard has a wider kernel. -/
theorem Kernel.mono {P : Process S A} {guard guard' : S → Prop} (wider : ∀ s, guard s → guard' s)
    {s : S} (kept : Kernel P guard s) : Kernel P guard' s :=
  fun t reach => wider t (kept t reach)

/-- Along every run starting in the kernel, every configuration is within the guard. -/
theorem Kernel.run {P : Process S A} {guard : S → Prop} (r : Run P)
    (kept : Kernel P guard (r.state 0)) (n : Nat) : guard (r.state n) :=
  kept _ (Nat.zero_add n ▸ r.reach 0 n)

/-! ## The guard alone is not a certificate -/

namespace Leaves

/-- From `true` one step leads to `false`. -/
def process : Process Bool Unit := singleProcess Unit true false

/-- The guard holds at `true`, yet a course from `true` leaves it. -/
theorem within_not_kernel :
    (fun b : Bool => b = true) true ∧ ¬ Kernel process (fun b => b = true) true :=
  ⟨rfl, fun kept => Bool.noConfusion (kept false (Reach.of_step (a := ()) ⟨rfl, rfl⟩))⟩

end Leaves

/-! ## Laws of change under disturbances -/

/-- A **law of change under disturbances**: an admissible disturbance `a` takes `s` to
`f s a`. -/
def disturbed (f : S → A → S) (adm : A → Prop) : Process S A :=
  ⟨fun s a t => adm a ∧ t = f s a⟩

/-- The history of a law of change under a sequence of disturbances (`Frame.obsStreamState`). -/
def history (f : S → A → S) (s : S) (d : Nat → A) : Nat → S :=
  obsStreamState s f d

/-- **The traces of a disturbed law are its admissible courses**, ending where the law takes the
start. -/
theorem trace_disturbed_iff {f : S → A → S} {adm : A → Prop} :
    ∀ {s t : S} {plan : List A},
      Trace (disturbed f adm) s plan t ↔ (∀ a, a ∈ plan → adm a) ∧ plan.foldl f s = t
  | s, t, [] =>
    ⟨fun path => match path with
      | .nil _ => ⟨fun _ mem => (nomatch mem), rfl⟩,
     fun ⟨_, same⟩ => by
      subst same
      exact .nil s⟩
  | s, t, a :: rest =>
    ⟨fun path => match path with
      | .cons (m := m) ⟨admitted, moved⟩ tail => by
        subst moved
        exact match (trace_disturbed_iff (f := f) (adm := adm)).mp tail with
          | ⟨rest_admitted, ended⟩ =>
            ⟨fun b mem => match mem with
              | .head _ => admitted
              | .tail _ inner => rest_admitted b inner, ended⟩,
     fun ⟨admitted, ended⟩ =>
      .cons ⟨admitted a (.head _), rfl⟩
        ((trace_disturbed_iff (f := f) (adm := adm)).mpr
          ⟨fun b mem => admitted b (.tail _ mem), ended⟩)⟩

/-- **A certificate for a disturbed law** is a set within the guard closed under every
admissible disturbance. -/
theorem certificate_disturbed_iff {f : S → A → S} {adm : A → Prop} {guard K : S → Prop} :
    Certificate (disturbed f adm) guard K ↔
      (∀ x, K x → guard x) ∧ ∀ x a, adm a → K x → K (f x a) :=
  ⟨fun cert => ⟨cert.within, fun x a admitted held => cert.closed x a _ ⟨admitted, rfl⟩ held⟩,
   fun ⟨within, closed⟩ => ⟨within, fun x a _ ⟨admitted, moved⟩ held => by
     subst moved
     exact closed x a admitted held⟩⟩

/-- Every configuration of a history driven by admissible disturbances is reached. -/
theorem history_reach {f : S → A → S} {adm : A → Prop} {s : S} {d : Nat → A}
    (admissible : ∀ n, adm (d n)) : ∀ n, Reach (disturbed f adm) s (history f s d n)
  | 0 => Reach.refl _ s
  | n + 1 => Reach.trans (history_reach admissible n) (Reach.of_step ⟨admissible n, rfl⟩)

/-- A finite course of disturbances continued by `a₀` without end. -/
def extend : List A → A → Nat → A
  | [], a₀, _ => a₀
  | a :: _, _, 0 => a
  | _ :: rest, a₀, n + 1 => extend rest a₀ n

theorem extend_admissible {adm : A → Prop} {a₀ : A} (h₀ : adm a₀) :
    ∀ {plan : List A}, (∀ a, a ∈ plan → adm a) → ∀ n, adm (extend plan a₀ n)
  | [], _, _ => h₀
  | a :: _, all, 0 => all a (.head _)
  | _ :: _, all, n + 1 => extend_admissible h₀ (fun b mem => all b (.tail _ mem)) n

/-- A history read from its first disturbance on. -/
theorem history_shift (f : S → A → S) (s : S) (d : Nat → A) :
    ∀ n, history f s d (n + 1) = history f (f s (d 0)) (fun k => d (k + 1)) n
  | 0 => rfl
  | n + 1 => congrArg (fun x => f x (d (n + 1))) (history_shift f s d n)

/-- The extended course reaches, at the length of the finite course, where the law takes the
start along it. -/
theorem history_extend (f : S → A → S) (a₀ : A) :
    ∀ (plan : List A) (s : S), history f s (extend plan a₀) plan.length = plan.foldl f s
  | [], _ => rfl
  | a :: rest, s =>
    (history_shift f s (extend (a :: rest) a₀) rest.length).trans
      (history_extend f a₀ rest (f s a))

/-- **Given one admissible disturbance, no admissible history leaves the guard exactly when the
start is in the kernel.** -/
theorem never_leaves_iff_kernel {f : S → A → S} {adm : A → Prop} {guard : S → Prop} {s : S}
    {a₀ : A} (h₀ : adm a₀) :
    (∀ d : Nat → A, (∀ n, adm (d n)) → ∀ n, guard (history f s d n)) ↔
      Kernel (disturbed f adm) guard s :=
  ⟨fun every t ⟨plan, path⟩ =>
    match trace_disturbed_iff.mp path with
    | ⟨admitted, ended⟩ => by
      subst ended
      exact history_extend f a₀ plan s ▸
        every (extend plan a₀) (extend_admissible h₀ admitted) plan.length,
   fun kept _ admissible n => kept _ (history_reach admissible n)⟩

/-- **Given one admissible disturbance, no history driven by admissible disturbances ever leaves
the guard exactly when some set containing the start lies within the guard and is closed under
every admissible disturbance.** -/
theorem never_leaves_iff_certificate {f : S → A → S} {adm : A → Prop} {guard : S → Prop}
    {s : S} {a₀ : A} (h₀ : adm a₀) :
    (∀ d : Nat → A, (∀ n, adm (d n)) → ∀ n, guard (history f s d n)) ↔
      ∃ K : S → Prop, K s ∧ (∀ x, K x → guard x) ∧ ∀ x a, adm a → K x → K (f x a) :=
  (never_leaves_iff_kernel h₀).trans
    (kernel_iff_certificate.trans
      ⟨fun ⟨K, held, cert⟩ => ⟨K, held, certificate_disturbed_iff.mp cert⟩,
       fun ⟨K, held, cert⟩ => ⟨K, held, certificate_disturbed_iff.mpr cert⟩⟩)

/-- **A certificate suffices with no further condition**: every history from a configuration of
a certificate stays within the guard. -/
theorem certificate_never_leaves {f : S → A → S} {adm : A → Prop} {guard K : S → Prop}
    (within : ∀ x, K x → guard x) (closed : ∀ x a, adm a → K x → K (f x a)) {s : S} (held : K s)
    (d : Nat → A) (admissible : ∀ n, adm (d n)) : ∀ n, guard (history f s d n) :=
  fun n => (Certificate.kernel (certificate_disturbed_iff.mpr ⟨within, closed⟩) held) _
    (history_reach admissible n)

/-! ## Draws dominated by an edge -/

/-- **Under the edge's one step, the set below `a` is closed under every admissible disturbance.**
Where the law keeps a transitive relation `rel` at every disturbance (`mono`), every admissible
disturbance gives a step related to the step at the edge `e` (`dominated`), and one step at the
edge keeps `a` related to `a` (`rel (f a e) a`): every admissible disturbance takes every `x` with
`rel x a` to a configuration related to `a`. The one-step certificate at the safe draw of
`OpenComposition.scoped_substrate_margin_step` is this law at the converse pointwise order. -/
theorem below_closed {rel : S → S → Prop} (trans : ∀ a b c, rel a b → rel b c → rel a c)
    {f : S → A → S} {adm : A → Prop} {e : A} (mono : ∀ p a b, rel a b → rel (f a p) (f b p))
    (dominated : ∀ p x, adm p → rel (f x p) (f x e)) {a : S} (edgeStep : rel (f a e) a) :
    ∀ x p, adm p → rel x a → rel (f x p) a :=
  fun x p hp below => trans _ _ _ (dominated p x hp) (trans _ _ _ (mono e x a below) edgeStep)

/-- **A set below a level is kept under every admissible disturbance exactly when the level is in
it and one step at the edge keeps it.** Where the law keeps a transitive relation `rel` at every
disturbance and every admissible disturbance gives a step related to the step at an admissible edge
`e`: `a` is in the invariance kernel of `{x | rel x a}` under the disturbed law exactly when
`rel a a` and `rel (f a e) a`. Necessity is the start and one step at the edge; sufficiency is the
certificate `{x | rel x a}` (`below_closed`, `certificate_disturbed_iff`, `Certificate.kernel`). No
reflexivity is assumed. The mirror, for the set `{x | rel a x}`, is this theorem at the converse
relation. -/
theorem kept_below_iff {rel : S → S → Prop}
    (trans : ∀ a b c, rel a b → rel b c → rel a c) {f : S → A → S} {adm : A → Prop} {e : A}
    (edge : adm e) (mono : ∀ p a b, rel a b → rel (f a p) (f b p))
    (dominated : ∀ p x, adm p → rel (f x p) (f x e)) {a : S} :
    Kernel (disturbed f adm) (fun x => rel x a) a ↔ rel a a ∧ rel (f a e) a :=
  ⟨fun kept => ⟨kept a (Reach.refl _ a), kept (f a e) (Reach.of_step (a := e) ⟨edge, rfl⟩)⟩,
   fun ⟨home, edgeStep⟩ => Certificate.kernel
    (certificate_disturbed_iff.mpr
      ⟨fun _ held => held, fun x p hp held => below_closed trans mono dominated edgeStep x p hp held⟩)
    home⟩

/-- **The admissible disturbance is needed**: with none, every history condition holds
vacuously, while no set within an empty guard contains the start. -/
theorem needs_admissible :
    (∀ d : Nat → Unit, (∀ n, (fun _ : Unit => False) (d n)) →
        ∀ n, (fun _ : Unit => False) (history (fun s _ => s) () d n)) ∧
      ¬ ∃ K : Unit → Prop, K () ∧ (∀ x, K x → False) ∧
        ∀ x a, (fun _ : Unit => False) a → K x → K ((fun s _ => s) x a) :=
  ⟨fun _ admissible _ => admissible 0, fun ⟨_, held, within, _⟩ => within () held⟩

/-! ## Guarded histories -/

/-- A **guarded law** stops at the first step that begins or ends outside the guard. -/
def guardedStep (f : S → A → S) (guard : S → Prop) [DecidablePred guard] (a : A) :
    Option S → Option S
  | none => none
  | some s => if guard s ∧ guard (f s a) then some (f s a) else none

/-- The guarded history under a sequence of disturbances. -/
def guardedHistory (f : S → A → S) (guard : S → Prop) [DecidablePred guard] (s : S)
    (d : Nat → A) : Nat → Option S
  | 0 => some s
  | n + 1 => guardedStep f guard (d n) (guardedHistory f guard s d n)

/-- A stopped history stays stopped. -/
theorem guardedStep_none (f : S → A → S) (guard : S → Prop) [DecidablePred guard] (a : A) :
    guardedStep f guard a none = none := rfl

/-- A guarded step goes on only from and into the guard. -/
theorem ready_of_step {f : S → A → S} {guard : S → Prop} [DecidablePred guard] {a : A}
    {s t : S} (moved : guardedStep f guard a (some s) = some t) : guard s ∧ guard (f s a) := by
  change (if guard s ∧ guard (f s a) then some (f s a) else none) = some t at moved
  by_cases ready : guard s ∧ guard (f s a)
  · exact ready
  · rw [if_neg ready] at moved
    exact absurd moved ListTests.none_ne_some

/-- Within the guard at both ends, a guarded step goes on. -/
theorem step_of_ready {f : S → A → S} {guard : S → Prop} [DecidablePred guard] {a : A} {s : S}
    (ready : guard s ∧ guard (f s a)) : guardedStep f guard a (some s) = some (f s a) := by
  change (if guard s ∧ guard (f s a) then some (f s a) else none) = some (f s a)
  rw [if_pos ready]

/-- A history within the guard at every time is its own guarded history. -/
theorem agrees_of_within {f : S → A → S} {guard : S → Prop} [DecidablePred guard] {s : S}
    {d : Nat → A} (within : ∀ n, guard (history f s d n)) :
    ∀ n, guardedHistory f guard s d n = some (history f s d n)
  | 0 => rfl
  | n + 1 => (congrArg (guardedStep f guard (d n)) (agrees_of_within within n)).trans
      (step_of_ready ⟨within n, within (n + 1)⟩)

/-- **A guarded history agrees with the history at every time exactly when the history stays
within the guard.** -/
theorem guarded_iff {f : S → A → S} {guard : S → Prop} [DecidablePred guard] {s : S}
    {d : Nat → A} :
    (∀ n, guardedHistory f guard s d n = some (history f s d n)) ↔
      ∀ n, guard (history f s d n) :=
  ⟨fun agree n =>
    (ready_of_step (((congrArg (guardedStep f guard (d n)) (agree n)).symm).trans
      (agree (n + 1)))).1,
   agrees_of_within⟩

/-- **Given one admissible disturbance, no guarded history driven by admissible disturbances
ever stops exactly when some set containing the start lies within the guard and is closed under
every admissible disturbance.** -/
theorem guarded_never_fails_iff {f : S → A → S} {adm : A → Prop} {guard : S → Prop}
    [DecidablePred guard] {s : S} {a₀ : A} (h₀ : adm a₀) :
    (∀ d : Nat → A, (∀ n, adm (d n)) →
        ∀ n, guardedHistory f guard s d n = some (history f s d n)) ↔
      ∃ K : S → Prop, K s ∧ (∀ x, K x → guard x) ∧ ∀ x a, adm a → K x → K (f x a) :=
  (⟨fun every d admissible => guarded_iff.mp (every d admissible),
    fun every d admissible => guarded_iff.mpr (every d admissible)⟩ :
      (∀ d : Nat → A, (∀ n, adm (d n)) →
          ∀ n, guardedHistory f guard s d n = some (history f s d n)) ↔
        ∀ d : Nat → A, (∀ n, adm (d n)) → ∀ n, guard (history f s d n)).trans
    (never_leaves_iff_certificate h₀)

/-! ## Carrier-Polymorphic Ordered Scales, Quasi-Metrics, DPI & Contractive Tubes (`L0`) -/

universe z

/-- Preordered additive scale. This is `Becoming.Kernel.DissipativeOpen.OrderedScale` under its
`Viability` name: one structure, two names. -/
abbrev OrderedScale (V : Type u) := _root_.Becoming.Kernel.DissipativeOpen.OrderedScale V

/-- The `Nat` scale. This is `Becoming.Kernel.DissipativeOpen.natOrderedScale` under its
`Viability` name. -/
abbrev natOrderedScale : OrderedScale Nat :=
  _root_.Becoming.Kernel.DissipativeOpen.natOrderedScale

/-- Directed quasi-pseudometric over an `OrderedScale` (no symmetry, so the one-sided drawdown
`SlackDist.drop` and symmetric distances share it). This is `Becoming.Kernel.Enriched.QuasiDist`
under its `Viability` name. -/
abbrev QuasiDist {V : Type u} (M : OrderedScale V) (S : Type v) :=
  _root_.Becoming.Kernel.Enriched.QuasiDist M S

/-- Non-expansive Data Processing Inequality (`coeff ≤ 1`) over any `OrderedScale`. -/
def IsScaleDPI {V : Type u} {M : OrderedScale V} {S : Type v} {T : Type w}
    (dS : QuasiDist M S) (dT : QuasiDist M T) (f : AdmissibleMap S T) : Prop :=
  ∀ x y, M.le (dT.d (f.apply x) (f.apply y)) (dS.d x y)

/-- `n`-step iteration of a self-map. This is `Becoming.Kernel.Enriched.iterMap` under its
`Viability` name; the recursion is written once, in the kernel. -/
def iterMap {S : Type u} (g : S → S) : Nat → S → S :=
  _root_.Becoming.Kernel.Enriched.iterMap g

/-- Identity maps obey non-expansive DPI on every `QuasiDist`. -/
theorem dpi_scale_id {V : Type u} {M : OrderedScale V} {S : Type v} (dS : QuasiDist M S) :
    IsScaleDPI dS dS (AdmissibleMap.id S) :=
  _root_.Becoming.Kernel.Enriched.dpi_scale_id dS

/-- Composition of non-expansive DPI maps preserves non-expansive DPI across typed carriers. -/
theorem dpi_scale_comp {V : Type u} {M : OrderedScale V} {S : Type v} {T : Type w} {W : Type z}
    {dS : QuasiDist M S} {dT : QuasiDist M T} {dW : QuasiDist M W}
    {g : AdmissibleMap T W} {f : AdmissibleMap S T}
    (hg : IsScaleDPI dT dW g) (hf : IsScaleDPI dS dT f) :
    IsScaleDPI dS dW (g.comp f) :=
  _root_.Becoming.Kernel.Enriched.dpi_scale_comp
    (dS := dS) (dT := dT) (dW := dW)
    (g := g.apply) (f := f.apply) hg hf

/-- `n`-step iteration of a non-expansive self-map preserves non-expansiveness. -/
theorem dpi_scale_iter {V : Type u} {M : OrderedScale V} {S : Type v}
    {dS : QuasiDist M S} {f : AdmissibleMap S S} (hf : IsScaleDPI dS dS f) :
    ∀ (n : Nat) (x y : S), M.le (dS.d (iterMap f.apply n x) (iterMap f.apply n y)) (dS.d x y) :=
  fun n x y =>
    _root_.Becoming.Kernel.Enriched.dpi_scale_iter (dS := dS) (f := f.apply) hf n x y

/-- Contractive tube around `ref : S → S` with monotone gain `gain` and excursion `ε` satisfying
`M.le (M.add (gain radius) ε) radius`. This is `Becoming.Kernel.Enriched.ScaleTube` under its
`Viability` name. Its band `{s | d(s, ref s) ≤ radius}` is
`Becoming.Kernel.Enriched.ScaleTube.tubeSet`, written `T.tubeSet`. -/
abbrev ScaleTube {V : Type u} (M : OrderedScale V) (S : Type v) :=
  _root_.Becoming.Kernel.Enriched.ScaleTube M S

/-- **Proved-Once `L0` Tube Invariance (`ScaleTube.toViabilityInvariant`):**
The tube band is an inductive `Frame.Invariant` of `detProcess T.step` (`0` axioms;
delegated downward to `Becoming.Kernel.Enriched.ScaleTube.closed`). -/
theorem ScaleTube.toViabilityInvariant {V : Type u} {M : OrderedScale V} {S : Type v}
    (T : ScaleTube M S) :
    Invariant (detProcess T.step) T.tubeSet :=
  _root_.Becoming.Kernel.Modal.closed_iff_process_invariant.mp
    (_root_.Becoming.Kernel.Enriched.ScaleTube.closed T)

/-- **Proved-Once `L0` Tube Certificate (`ScaleTube.toViabilityCertificate`):**
Constructive `Viability.Certificate` built directly from `ScaleTube` (`0` axioms). -/
theorem ScaleTube.toViabilityCertificate {V : Type u} {M : OrderedScale V} {S : Type v}
    (T : ScaleTube M S) :
    Certificate (detProcess T.step) T.viable T.tubeSet :=
  ⟨T.tube_sound, T.toViabilityInvariant⟩

/-- Every state in `T.tubeSet` belongs to the eternal `Viability.Kernel` of `detProcess T.step`
(delegated downward via `Becoming.Kernel.Enriched.ScaleTube.certifies_gfp` and `kernel_iff_gfp`). -/
theorem ScaleTube.certifies_kernel {V : Type u} {M : OrderedScale V} {S : Type v}
    (T : ScaleTube M S) {s : S} (hs : T.tubeSet s) :
    Kernel (detProcess T.step) T.viable s :=
  kernel_iff_gfp.mpr (_root_.Becoming.Kernel.Enriched.ScaleTube.certifies_gfp T hs)

/-! ## Universal `iterMap` Algebra & Sampled Block-Trace Lax Simulation (`L0`, `0` Axioms) -/

universe q

/-- Head-step unfolding of tail-recursive `iterMap`: `iterMap g (n + 1) x = g (iterMap g n x)`.
This is `Becoming.Kernel.Enriched.iterMap_succ_apply` under its `Viability` name. -/
theorem iterMap_succ_apply {S : Type u} (g : S → S) :
    ∀ (n : Nat) (x : S), iterMap g (n + 1) x = g (iterMap g n x) :=
  _root_.Becoming.Kernel.Enriched.iterMap_succ_apply g

/-- Monotone self-map iteration on any `OrderedScale`
(`Becoming.Kernel.Enriched.iterMap_mono` under its `Viability` name). -/
theorem OrderedScale.iterMap_mono {V : Type u} (M : OrderedScale V) {g : V → V}
    (hmono : ∀ {a b : V}, M.le a b → M.le (g a) (g b)) :
    ∀ (n : Nat) {x y : V}, M.le x y → M.le (iterMap g n x) (iterMap g n y) :=
  _root_.Becoming.Kernel.Enriched.iterMap_mono M hmono

/-- Absorbing upper bound under iterated self-map on any `OrderedScale`
(`Becoming.Kernel.Enriched.iterMap_le_of_absorb` under its `Viability` name). -/
theorem OrderedScale.iterMap_le_of_absorb {V : Type u} (M : OrderedScale V) {g : V → V} {Δ : V}
    (habsorb : ∀ {a : V}, M.le a Δ → M.le (g a) Δ) :
    ∀ (n : Nat) {r : V}, M.le r Δ → M.le (iterMap g n r) Δ :=
  _root_.Becoming.Kernel.Enriched.iterMap_le_of_absorb M habsorb

/-- Every trace of `detProcess g` evaluates to `iterMap g w.length x`. -/
theorem trace_detProcess_eq_iterMap {S : Type u} (g : S → S) :
    ∀ {x y : S} {w : List Unit}, Trace (detProcess g) x w y → y = iterMap g w.length x
  | _, _, [], .nil _ => rfl
  | _, _, _ :: ws, .cons hstep rest =>
    (trace_detProcess_eq_iterMap g rest).trans (congrArg (iterMap g ws.length) hstep)

/-- Every iterate `iterMap g n x` is reachable along `detProcess g`. -/
theorem reach_detProcess_iterMap {S : Type u} (g : S → S) :
    ∀ (n : Nat) (x : S), Reach (detProcess g) x (iterMap g n x)
  | 0, x => ⟨[], .nil x⟩
  | n + 1, x =>
    match reach_detProcess_iterMap g n (g x) with
    | ⟨ws, tr⟩ => ⟨() :: ws, .cons rfl tr⟩

/-- Eternal `Kernel (detProcess g) G x` holds iff every iterate `iterMap g n x` satisfies `G`. -/
theorem kernel_detProcess_iff_iterMap {S : Type u} (g : S → S) (G : S → Prop) (x : S) :
    Kernel (detProcess g) G x ↔ ∀ n, G (iterMap g n x) :=
  ⟨fun hk n => hk (iterMap g n x) (reach_detProcess_iterMap g n x),
   fun hall _ ⟨w, tr⟩ => (trace_detProcess_eq_iterMap g tr) ▸ hall w.length⟩

/-- Strict step-by-step clock growth implies weak monotonicity (`0` axioms; defeq with `Becoming.Strict`). -/
theorem strict_mono_le {σ : Nat → Nat} (strict : ∀ k, σ k < σ (k + 1)) :
    ∀ {i j : Nat}, i ≤ j → σ i ≤ σ j := by
  intro i j h
  have step : ∀ d : Nat, σ i ≤ σ (i + d) := fun d => by
    induction d with
    | zero => exact Nat.le_refl (σ i)
    | succ d ih => exact Nat.le_trans ih (Nat.le_of_lt (strict (i + d)))
  obtain ⟨d, rfl⟩ := le_dest h
  exact step d

/-- Strict clock order reflects back to indices. -/
theorem strict_lt_of_lt {σ : Nat → Nat} (strict : ∀ k, σ k < σ (k + 1))
    {a b : Nat} (h : σ a < σ b) : a < b :=
  match Nat.lt_or_ge a b with
  | .inl lt => lt
  | .inr ge => absurd (Nat.lt_of_lt_of_le h (strict_mono_le strict ge)) (Nat.lt_irrefl _)

/-- Every time `t ≥ σ 0` falls in some half-open block `[σ k, σ (k + 1))` (`0` axioms). -/
theorem block_of_strict {σ : Nat → Nat} (strict : ∀ k, σ k < σ (k + 1)) :
    ∀ {t : Nat}, σ 0 ≤ t → ∃ k, σ k ≤ t ∧ t < σ (k + 1) := by
  intro t h0
  suffices ∀ n j, t - σ j ≤ n → σ j ≤ t → ∃ k, σ k ≤ t ∧ t < σ (k + 1) from
    this (t - σ 0) 0 (Nat.le_refl _) h0
  intro n
  induction n with
  | zero =>
    intro j hle hge
    have hz : t - σ j = 0 := Nat.le_antisymm hle (Nat.zero_le _)
    have heq : t = σ j := ((Naturals.add_sub_of_le hge).symm.trans (congrArg (σ j + ·) hz)).trans (Nat.add_zero (σ j))
    exact ⟨j, hge, heq ▸ strict j⟩
  | succ n ih =>
    intro j hle hge
    cases Nat.lt_or_ge t (σ (j + 1)) with
    | inl hlt => exact ⟨j, hge, hlt⟩
    | inr hge1 =>
      have hlt_sub : t - σ (j + 1) < t - σ j :=
        CoreHelpers.sub_lt_sub_of_lt (strict j) hge1
      exact ih (j + 1) (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt_sub hle)) hge1

/-- Split any `Trace P s w t` with `m ≤ w.length` into a prefix of length `m` and a remainder. -/
theorem trace_split {S : Type u} {A : Type v} {P : Process S A} :
    ∀ (m : Nat) {s t : S} {w : List A}, m ≤ w.length → Trace P s w t →
      ∃ u w₁ w₂, w = w₁ ++ w₂ ∧ w₁.length = m ∧ Trace P s w₁ u ∧ Trace P u w₂ t
  | 0, s, _, w, _, tr => ⟨s, [], w, rfl, rfl, .nil s, tr⟩
  | m + 1, _, _, _ :: _, hle, .cons step rest =>
    match trace_split m (Nat.le_of_succ_le_succ hle) rest with
    | ⟨u, w₁, w₂, heq, hlen, tr₁, tr₂⟩ =>
      ⟨u, _ :: w₁, w₂, congrArg (_ :: ·) heq, congrArg Nat.succ hlen, .cons step tr₁, tr₂⟩

/-- Stepwise epoch predicate transport along any finite `Trace` (`0` axioms). -/
theorem epochTrace {S : Type u} {A : Type v} {P : Process S A} {E : Nat → S → Prop}
    (estep : ∀ {t s a u}, E t s → P.step s a u → E (t + 1) u) :
    ∀ {n : Nat} {s t : S} {w : List A}, E n s → Trace P s w t → E (n + w.length) t
  | n, _, _, [], ep, .nil _ => (Nat.add_zero n).symm ▸ ep
  | n, _, _, _ :: ws, ep, .cons step rest => by
    have ih := epochTrace estep (estep ep step) rest
    have eq : n + 1 + ws.length = n + (ws.length + 1) :=
      (Nat.add_assoc n 1 ws.length).trans (congrArg (n + ·) (Nat.add_comm 1 ws.length))
    exact eq ▸ ih

/-- Relational single-block lax simulation step (`0` axioms; requires neither symmetry nor ring arithmetic). -/
def BlockStep {S : Type u} {A : Type v} {Q : Type w} {B : Type z} {V : Type q}
    (P : Process S A) (R : Process Q B) (σ : Nat → Nat)
    (E : Nat → S → Prop) (F : Nat → Q → Prop)
    (near : S → Q → V → Prop) (gain : V → V) : Prop :=
  ∀ k s q r w u, E (σ k) s → F k q → near s q r →
    w.length = σ (k + 1) - σ k → Trace P s w u →
    ∃ b q', R.step q b q' ∧ F (k + 1) q' ∧ near u q' (gain r)

/-- **Proved-Once Multi-Block Sampled Trace Induction (`blockAdvance`, `0` axioms):**
Unifies `MultiScaleViability.LaxSim.advance_blocks` (`Nat`) and `AlignmentReals.MetricLaxSim.advance_blocks` (`ℝ`). -/
theorem blockAdvance {S : Type u} {A : Type v} {Q : Type w} {B : Type z} {V : Type q}
    {P : Process S A} {R : Process Q B} {σ : Nat → Nat}
    {E : Nat → S → Prop} {F : Nat → Q → Prop}
    {near : S → Q → V → Prop} {gain : V → V}
    (mono : ∀ {i j : Nat}, i ≤ j → σ i ≤ σ j)
    (estep : ∀ {t s a u}, E t s → P.step s a u → E (t + 1) u)
    (block : BlockStep P R σ E F near gain) :
    ∀ (m j : Nat) {s : S} {q : Q} {r : V} {w : List A} {t : S},
      E (σ j) s → F j q → near s q r →
      σ (j + m) - σ j ≤ w.length → Trace P s w t →
      ∃ u wr bs q',
        wr.length + (σ (j + m) - σ j) = w.length ∧
        bs.length = m ∧ Trace R q bs q' ∧ Trace P u wr t ∧
        E (σ (j + m)) u ∧ F (j + m) q' ∧
        near u q' (iterMap gain m r)
  | 0, j, s, q, r, w, _, e, f, n, _, tr =>
    have hz : σ (j + 0) - σ j = 0 := (Nat.add_zero j).symm ▸ sub_eq_zero_of_le (Nat.le_refl (σ j))
    ⟨s, w, [], q, hz.symm ▸ Nat.add_zero w.length, rfl, .nil q, tr,
     (Nat.add_zero j).symm ▸ e, (Nat.add_zero j).symm ▸ f, n⟩
  | m + 1, j, s, q, r, w, t, e, f, n, hlen, tr => by
    have heq_idx : j + 1 + m = j + (m + 1) :=
      (Nat.add_assoc j 1 m).trans (congrArg (j + ·) (Nat.add_comm 1 m))
    have hab : σ j ≤ σ (j + 1) := mono (Nat.le_succ j)
    have hbc : σ (j + 1) ≤ σ (j + (m + 1)) :=
      heq_idx ▸ mono (Nat.le_add_right (j + 1) m)
    have htel : (σ (j + (m + 1)) - σ (j + 1)) + (σ (j + 1) - σ j) = σ (j + (m + 1)) - σ j :=
      CoreHelpers.sub_sub_cancel_mono hab hbc
    have h1 : σ (j + 1) - σ j ≤ w.length :=
      Nat.le_trans (Nat.le_add_left _ _) (htel.symm ▸ hlen)
    obtain ⟨u₁, w₁, w₂, hw, hw₁, tr₁, tr₂⟩ := trace_split (σ (j + 1) - σ j) h1 tr
    have he₁ : E (σ (j + 1)) u₁ := by
      have ep := epochTrace estep e tr₁
      have hsum : σ j + w₁.length = σ (j + 1) :=
        (congrArg (σ j + ·) hw₁).trans (Naturals.add_sub_of_le hab)
      exact hsum ▸ ep
    obtain ⟨b, q₁, stepR, hf₁, hn₁⟩ := block j s q r w₁ u₁ e f n hw₁ tr₁
    have hw_len : w.length = w₂.length + (σ (j + 1) - σ j) :=
      (congrArg List.length hw).trans
        ((ListTests.length_append w₁ w₂).trans ((congrArg (· + w₂.length) hw₁).trans (Nat.add_comm _ w₂.length)))
    have hrem : σ ((j + 1) + m) - σ (j + 1) ≤ w₂.length := by
      have hle_add : (σ (j + (m + 1)) - σ (j + 1)) + (σ (j + 1) - σ j) ≤ w₂.length + (σ (j + 1) - σ j) :=
        hw_len ▸ (htel.symm ▸ hlen)
      exact heq_idx.symm ▸ le_of_add_le_add_right (σ (j + 1) - σ j) hle_add
    obtain ⟨u, wr, bs, q', hwr, hbs, trR, trP, he, hf, hn⟩ :=
      blockAdvance mono estep block m (j + 1) he₁ hf₁ hn₁ hrem tr₂
    have hwr_tot : wr.length + (σ (j + (m + 1)) - σ j) = w.length := by
      have hwr' : wr.length + (σ (j + (m + 1)) - σ (j + 1)) = w₂.length := heq_idx ▸ hwr
      calc wr.length + (σ (j + (m + 1)) - σ j)
          = wr.length + ((σ (j + (m + 1)) - σ (j + 1)) + (σ (j + 1) - σ j)) :=
            congrArg (wr.length + ·) htel.symm
        _ = (wr.length + (σ (j + (m + 1)) - σ (j + 1))) + (σ (j + 1) - σ j) :=
            (Nat.add_assoc _ _ _).symm
        _ = w₂.length + (σ (j + 1) - σ j) := congrArg (· + (σ (j + 1) - σ j)) hwr'
        _ = w.length := hw_len.symm
    exact ⟨u, wr, b :: bs, q', hwr_tot, congrArg Nat.succ hbs, .cons stepR trR, trP,
           heq_idx ▸ he, heq_idx ▸ hf, hn⟩

/-- **Proved-Once Sampled Trace & Excursion Bound (`blockTraceBound`, `0` axioms):**
Combines `blockAdvance` over completed blocks `[σ 0, σ k)` with sub-block excursion on `[σ k, σ 0 + |w|]`. -/
theorem blockTraceBound {S : Type u} {A : Type v} {Q : Type w} {B : Type z} {V : Type q}
    {P : Process S A} {R : Process Q B} {σ : Nat → Nat}
    {E : Nat → S → Prop} {F : Nat → Q → Prop}
    {near : S → Q → V → Prop} {gain : V → V}
    (mono : ∀ {i j : Nat}, i ≤ j → σ i ≤ σ j)
    (cover : ∀ n, ∃ k, σ k ≤ σ 0 + n ∧ σ 0 + n < σ (k + 1))
    (estep : ∀ {t s a u}, E t s → P.step s a u → E (t + 1) u)
    (block : BlockStep P R σ E F near gain)
    {after : S → Q → V → Prop}
    (exc : ∀ k s q r w u, E (σ k) s → F k q → near s q r →
      w.length < σ (k + 1) - σ k → Trace P s w u → after u q r)
    {s₀ t : S} {q₀ : Q} {r₀ : V} {w : List A}
    (e : E (σ 0) s₀) (f : F 0 q₀) (n : near s₀ q₀ r₀)
    (tr : Trace P s₀ w t) :
    ∃ (k : Nat) (q : Q) (bs : List B), bs.length = k ∧
      σ k ≤ σ 0 + w.length ∧ σ 0 + w.length < σ (k + 1) ∧
      F k q ∧ Trace R q₀ bs q ∧ after t q (iterMap gain k r₀) := by
  obtain ⟨k, hk_lo, hk_hi⟩ := cover w.length
  have hk_sub : σ (0 + k) - σ 0 ≤ w.length :=
    (Nat.zero_add k).symm ▸ Naturals.sub_le_of_le_add hk_lo
  obtain ⟨u, wr, bs, q, hwr, hbs, trR, trP, he, hf, hn⟩ :=
    blockAdvance mono estep block k 0 e f n hk_sub tr
  have hwr_lt : wr.length < σ (k + 1) - σ k := by
    have heq_wr : wr.length + (σ k - σ 0) = w.length := (Nat.zero_add k) ▸ hwr
    have h0k : σ 0 ≤ σ k := mono (Nat.zero_le k)
    have htot : σ 0 + w.length = wr.length + σ k :=
      (congrArg (σ 0 + ·) heq_wr.symm).trans
        ((Nat.add_left_comm (σ 0) wr.length (σ k - σ 0)).trans
          (congrArg (wr.length + ·) (Naturals.add_sub_of_le h0k)))
    have hlt_add : wr.length + σ k + 1 ≤ (σ (k + 1) - σ k) + σ k :=
      (Naturals.sub_add_cancel (mono (Nat.le_succ k))).symm ▸ (htot ▸ hk_hi)
    have heq1 : (wr.length + 1) + σ k = wr.length + σ k + 1 :=
      (Nat.add_assoc wr.length 1 (σ k)).trans
        ((congrArg (wr.length + ·) (Nat.add_comm 1 (σ k))).trans
          (Nat.add_assoc wr.length (σ k) 1).symm)
    exact le_of_add_le_add_right (σ k) (heq1.symm ▸ hlt_add)
  exact ⟨k, q, bs, hbs, hk_lo, hk_hi, (Nat.zero_add k) ▸ hf, trR,
         exc k u q (iterMap gain k r₀) wr t ((Nat.zero_add k) ▸ he) ((Nat.zero_add k) ▸ hf) hn hwr_lt trP⟩

end Viability

end Becoming
