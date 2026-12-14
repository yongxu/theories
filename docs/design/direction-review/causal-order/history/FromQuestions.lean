import Descent
import Effects
import Support
import RecoverOrder
import OrderEvents

set_option autoImplicit false

namespace Intrinsic.Inquiry

universe u v w z

variable {H : Type u} {C : Type v} {I : Type w}

/-!
How much of an effective causal order, its one-step transitions, and its event presentation
is forced solely by an inquiry `F : Inquiry H C I`, an origin `o : H`, and an operation `i : I`
— without presupposing effective states, step relations, discreteness, finiteness, or decidability?
-/

/-- A transition system `D` on the effective state space `F.State` realizes the inquiry
operation `F.pre i` from origin `o : H` when `D.root = F.state o` and, for every
`F`-generated predicate `p : H → Prop` and every history `x : H`, `F.pre i p x` holds iff
some history `y : H` satisfying `p` is `D`-reachable from `F.state x`. -/
def Realizes (F : Inquiry H C I) (o : H) (i : I) (D : System F.State) : Prop :=
  D.root = F.state o ∧
    ∀ p, F.Generated p → ∀ x, (F.pre i p x ↔ ∃ y, D.Reach (F.state x) (F.state y) ∧ p y)

/-- Every predicate `q : F.State → Prop` on the effective state space is `F.reduced`-generated,
because `F.reduced.Same` coincides with equality (`F.reduced_same_iff_eq`) and generated
predicates are precisely `Same`-invariant ones (`generated_iff`). -/
theorem reduced_generated (F : Inquiry H C I) (q : F.State → Prop) :
    F.reduced.Generated q := by
  refine (F.reduced.generated_iff q).mpr ?_
  intro s t hst
  rw [F.reduced_same_iff_eq.mp hst]

/-- Realizing `F.pre i` on all `F`-generated predicates over `H` is equivalent to sharing
root `F.state o` and realizing `F.reduced.pre i` on all predicates over `F.State` via
`May D.Reach`. -/
theorem realizes_iff_may_reach (F : Inquiry H C I) (o : H) (i : I) (D : System F.State) :
    F.Realizes o i D ↔ D.root = F.state o ∧ May D.Reach = F.reduced.pre i := by
  have hlift : ∀ (q : F.State → Prop) (x : H),
      May D.Reach q (F.state x) ↔ ∃ y, D.Reach (F.state x) (F.state y) ∧ q (F.state y) := by
    intro q x
    constructor
    · rintro ⟨t, hxt, hqt⟩
      rcases F.state_onto t with ⟨y, rfl⟩
      exact ⟨y, hxt, hqt⟩
    · rintro ⟨y, hxy, hqy⟩
      exact ⟨F.state y, hxy, hqy⟩
  constructor
  · rintro ⟨hroot, hreal⟩
    refine ⟨hroot, funext fun q => funext fun s => propext ?_⟩
    rcases F.state_onto s with ⟨x, rfl⟩
    have hgen : F.Generated (fun y => q (F.state y)) :=
      F.generated_pullback F.reduced_exact (F.reduced_generated q)
    exact (hlift q x).trans ((hreal _ hgen x).symm.trans (F.reduced_exact.2 i q x).symm)
  · rintro ⟨hroot, hmay⟩
    refine ⟨hroot, fun p hp x => ?_⟩
    rcases F.exists_generated_pullback F.reduced_exact hp with ⟨q, _, rfl⟩
    rw [← F.reduced_exact.2 i q x, ← hmay]
    exact hlift q x

/-- `ReachLaw (F.state o) (F.reduced.pre i)` expressed directly in terms of the original
inquiry `F` on `H`: arbitrary union additivity over families `B` of `F`-generated predicates,
reflexivity (`now`), transitivity (`compose`), rootedness from `o`, and separation up to
`F.Same` across all `F`-generated predicates `p` and histories `x, y : H`. -/
theorem reachLaw_iff (F : Inquiry H C I) (o : H) (i : I) :
    ReachLaw (F.state o) (F.reduced.pre i) ↔
      (∀ (B : (H → Prop) → Prop), (∀ p, B p → F.Generated p) → ∀ x,
          F.pre i (fun z => ∃ p, B p ∧ p z) x ↔ ∃ p, B p ∧ F.pre i p x) ∧
      (∀ p, F.Generated p → ∀ x, p x → F.pre i p x) ∧
      (∀ p, F.Generated p → ∀ x, F.pre i (F.pre i p) x → F.pre i p x) ∧
      (∀ p, F.Generated p → (∃ x, p x) → F.pre i p o) ∧
      (∀ x y, (∀ p, F.Generated p → (F.pre i p x ↔ F.pre i p y)) → F.Same x y) := by
  have hpull : ∀ q : F.State → Prop, F.Generated (fun z => q (F.state z)) :=
    fun q => F.generated_pullback F.reduced_exact (F.reduced_generated q)
  have hinner : ∀ q : F.State → Prop,
      (fun y => F.reduced.pre i q (F.state y)) = F.pre i (fun z => q (F.state z)) :=
    fun q => funext fun y => propext (F.reduced_exact.2 i q y)
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro B hB x
      let B' : (F.State → Prop) → Prop :=
        fun q => ∃ p, B p ∧ (fun z => q (F.state z)) = p
      have hunion : (fun z => ∃ q, B' q ∧ q (F.state z)) = (fun z => ∃ p, B p ∧ p z) := by
        funext z
        apply propext
        constructor
        · rintro ⟨q, ⟨p, hBp, rfl⟩, hqz⟩
          exact ⟨_, hBp, hqz⟩
        · rintro ⟨p, hBp, hpz⟩
          rcases F.exists_generated_pullback F.reduced_exact (hB p hBp) with ⟨q, _, rfl⟩
          exact ⟨q, ⟨_, hBp, rfl⟩, hpz⟩
      rw [← hunion, ← F.reduced_exact.2 i (fun s => ∃ q, B' q ∧ q s) x,
        h.additive B' (F.state x)]
      constructor
      · rintro ⟨q, ⟨p, hBp, rfl⟩, hq⟩
        exact ⟨_, hBp, (F.reduced_exact.2 i q x).mp hq⟩
      · rintro ⟨p, hBp, hp⟩
        rcases F.exists_generated_pullback F.reduced_exact (hB p hBp) with ⟨q, _, rfl⟩
        exact ⟨q, ⟨_, hBp, rfl⟩, (F.reduced_exact.2 i q x).mpr hp⟩
    · intro p hp x hpx
      rcases F.exists_generated_pullback F.reduced_exact hp with ⟨q, _, rfl⟩
      exact (F.reduced_exact.2 i q x).mp (h.now q (F.state x) hpx)
    · intro p hp x hpre
      rcases F.exists_generated_pullback F.reduced_exact hp with ⟨q, _, rfl⟩
      have h2 : F.reduced.pre i (F.reduced.pre i q) (F.state x) :=
        (F.reduced_exact.2 i (F.reduced.pre i q) x).mpr ((hinner q).symm ▸ hpre)
      exact (F.reduced_exact.2 i q x).mp (h.compose q (F.state x) h2)
    · intro p hp ⟨x, hpx⟩
      rcases F.exists_generated_pullback F.reduced_exact hp with ⟨q, _, rfl⟩
      exact (F.reduced_exact.2 i q o).mp (h.rooted q ⟨F.state x, hpx⟩)
    · intro x y heq
      apply F.state_eq.mp
      apply h.separates (F.state x) (F.state y)
      intro q
      rw [F.reduced_exact.2 i q x, F.reduced_exact.2 i q y]
      exact heq (fun z => q (F.state z)) (hpull q)
  · rintro ⟨hadd, hnow, hcomp, hroot, hsep⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro B' s
      rcases F.state_onto s with ⟨x, rfl⟩
      let B : (H → Prop) → Prop :=
        fun p => ∃ q, B' q ∧ (fun z => q (F.state z)) = p
      have hB : ∀ p, B p → F.Generated p := by
        rintro p ⟨q, _, rfl⟩
        exact hpull q
      have hunion : (fun z => ∃ q, B' q ∧ q (F.state z)) = (fun z => ∃ p, B p ∧ p z) := by
        funext z
        apply propext
        exact ⟨fun ⟨q, hBq, hqz⟩ => ⟨_, ⟨q, hBq, rfl⟩, hqz⟩,
               fun ⟨_, ⟨q, hBq, rfl⟩, hpz⟩ => ⟨q, hBq, hpz⟩⟩
      rw [F.reduced_exact.2 i (fun t => ∃ q, B' q ∧ q t) x, hunion, hadd B hB x]
      constructor
      · rintro ⟨_, ⟨q, hBq, rfl⟩, hp⟩
        exact ⟨q, hBq, (F.reduced_exact.2 i q x).mpr hp⟩
      · rintro ⟨q, hBq, hq⟩
        exact ⟨_, ⟨q, hBq, rfl⟩, (F.reduced_exact.2 i q x).mp hq⟩
    · intro q s hqs
      rcases F.state_onto s with ⟨x, rfl⟩
      exact (F.reduced_exact.2 i q x).mpr (hnow _ (hpull q) x hqs)
    · intro q s hq2
      rcases F.state_onto s with ⟨x, rfl⟩
      have hpre2 : F.pre i (F.pre i (fun z => q (F.state z))) x :=
        hinner q ▸ (F.reduced_exact.2 i (F.reduced.pre i q) x).mp hq2
      exact (F.reduced_exact.2 i q x).mpr (hcomp _ (hpull q) x hpre2)
    · intro q ⟨s, hqs⟩
      rcases F.state_onto s with ⟨x, rfl⟩
      exact (F.reduced_exact.2 i q o).mpr (hroot _ (hpull q) ⟨x, hqs⟩)
    · intro s t heq
      rcases F.state_onto s with ⟨x, rfl⟩
      rcases F.state_onto t with ⟨y, rfl⟩
      refine F.state_eq.mpr (hsep x y fun p hp => ?_)
      rcases F.exists_generated_pullback F.reduced_exact hp with ⟨q, _, rfl⟩
      exact (F.reduced_exact.2 i q x).symm.trans ((heq q).trans (F.reduced_exact.2 i q y))

/-- Under `h : ReachLaw (F.state o) (F.reduced.pre i)`, the recovered extension partial
order between effective states `F.state x` and `F.state y` is directly given by the
original inquiry predicate `F.pre i (F.Same y) x`, without selecting state representatives. -/
theorem order_le_iff_pre_same (F : Inquiry H C I) {o : H} {i : I}
    (h : ReachLaw (F.state o) (F.reduced.pre i)) (x y : H) :
    h.order.le (F.state x) (F.state y) ↔ F.pre i (F.Same y) x :=
  F.edge_state_iff i x y

/-- Under `h : ReachLaw (F.state o) (F.reduced.pre i)`, `h.order.le s t` holds for effective
states `s, t : F.State` iff `F.reduced.pre i _ s` is sensitive to the truth value (boolean value)
of the target predicate at the single effective class `t`. This is semantic dependence on a
target predicate's value at `t`, not a physical causal intervention or experiment. -/
theorem order_iff_sensitive (F : Inquiry H C I) {o : H} {i : I}
    (h : ReachLaw (F.state o) (F.reduced.pre i)) (s t : F.State) :
    h.order.le s t ↔ F.reduced.Sensitive i s t :=
  (F.reduced.sensitive_iff_edge i h.additive s t).symm

/-- Unconditional forced-step characterization under `h : ReachLaw (F.state o) (F.reduced.pre i)`:
for arbitrary effective states `s, t : F.State`, `(s, t)` is a canonical covering step of
`h.order.steps` iff every transition system `D : System F.State` realizing `(o, i)` must contain
the one-step edge `D.step s t` (without assuming `D` is event-presentable, discrete, or finite). -/
theorem step_iff_all_realizations (F : Inquiry H C I) {o : H} {i : I}
    (h : ReachLaw (F.state o) (F.reduced.pre i)) (s t : F.State) :
    h.order.steps.step s t ↔ ∀ D : System F.State, F.Realizes o i D → D.step s t :=
  (h.order.atom_iff_forall_generates s t).trans
    ⟨fun hall D hreal => by
      cases D with
      | mk r₀ r =>
        rcases (F.realizes_iff_may_reach o i ⟨r₀, r⟩).mp hreal with ⟨rfl, hmay⟩
        exact hall r ((h.may_reach_eq_iff_generates r).mp hmay),
     fun hall r hr =>
      hall ⟨F.state o, r⟩
        ((F.realizes_iff_may_reach o i ⟨F.state o, r⟩).mpr
          ⟨rfl, (h.may_reach_eq_iff_generates r).mpr hr⟩)⟩

/-- Any rooted acyclic transition system (every state reachable from `D.root`, and no one-step
transition returns to its source along any finite path, ruling out self-loops and all nonempty
cycles) induces a rooted partial order on its states via `D.Reach`, without finiteness or
event-presentability assumptions. -/
private def extensionOfDag {S : Type u} {D : System S}
    (hrooted : ∀ s, D.Reach D.root s)
    (hacyc : ∀ ⦃s t⦄, D.step s t → ¬ D.Reach t s) : Extension S where
  root := D.root
  le := D.Reach
  refl := System.Reach.refl
  trans := fun hxy hyz => hxy.trans hyz
  antisymm := fun hst hts => by
    cases hst with
    | refl => rfl
    | tail hsb hbt => exact False.elim (hacyc hbt (hts.trans hsb))
  least := hrooted

/-- Exact rooted-DAG characterization from inquiry semantics alone: for arbitrary
`F : Inquiry H C I`, `o : H`, and `i : I`, there exists a rooted acyclic transition system
`D : System F.State` (every state reachable from `D.root`, and no step returning to its source
via finite reachability, ruling out self-loops and all nonempty cycles) realizing `(o, i)`
iff `F.reduced.pre i` satisfies `ReachLaw` from `F.state o` — with no discreteness, finiteness,
or event-presentability assumption. -/
theorem realizes_dag_iff (F : Inquiry H C I) (o : H) (i : I) :
    (∃ D : System F.State, F.Realizes o i D ∧ (∀ s, D.Reach D.root s) ∧
      (∀ ⦃s t⦄, D.step s t → ¬ D.Reach t s)) ↔
      ReachLaw (F.state o) (F.reduced.pre i) := by
  constructor
  · rintro ⟨D, hreal, hrooted, hacyc⟩
    rcases (F.realizes_iff_may_reach o i D).mp hreal with ⟨hroot, hmay⟩
    have hL : ReachLaw D.root (May D.Reach) := reachLaw_may (extensionOfDag hrooted hacyc)
    rw [hroot, hmay] at hL
    exact hL
  · intro h
    have hgen : h.order.Generates h.order.strictLe := h.order.strictGenerates_strictLe.1
    refine ⟨⟨F.state o, h.order.strictLe⟩, ?_, ?_, ?_⟩
    · exact (F.realizes_iff_may_reach o i ⟨F.state o, h.order.strictLe⟩).mpr
        ⟨rfl, (h.may_reach_eq_iff_generates h.order.strictLe).mpr hgen⟩
    · exact fun s => (hgen (F.state o) s).mpr (h.order.least s)
    · exact fun _ _ hst hts => hst.2 (h.order.antisymm hst.1 ((hgen _ _).mp hts))

/-- Given `h : ReachLaw (F.state o) (F.reduced.pre i)` and `h.order.Configurable`, the
canonical covering system `h.order.steps` (`System.mk (F.state o) h.order.Atom`) both
realizes `(o, i)` on `F.State` and satisfies `System.Laws` (directly feeding downstream
`System.Laws.paths_connected` and `System.Presentation.linearization_iff`). -/
theorem steps_realizes_and_laws (F : Inquiry H C I) {o : H} {i : I}
    (h : ReachLaw (F.state o) (F.reduced.pre i)) (hc : h.order.Configurable) :
    F.Realizes o i h.order.steps ∧ h.order.steps.Laws := by
  rcases h.order.configurable_iff_laws.mp hc with ⟨hdisc, hlaws⟩
  have hmay : May h.order.steps.Reach = F.reduced.pre i :=
    (h.may_reach_eq_iff_generates h.order.Atom).mpr hdisc
  exact ⟨(F.realizes_iff_may_reach o i h.order.steps).mpr ⟨rfl, hmay⟩, hlaws⟩

/-- Main characterization from inquiry semantics alone: for arbitrary `F : Inquiry H C I`,
`o : H`, and `i : I`, there exist a transition system `D : System F.State` realizing
`(o, i)` and an event type `E : Type u` carrying a finite-configuration presentation of `D`
iff `F.reduced.pre i` satisfies `ReachLaw` from `F.state o` and the recovered partial order
`h.order` satisfies `Configurable`. -/
theorem realizes_events_iff (F : Inquiry H C I) (o : H) (i : I) :
    (∃ D : System F.State, F.Realizes o i D ∧
        ∃ E : Type u, Nonempty (System.Presentation D E)) ↔
      ∃ h : ReachLaw (F.state o) (F.reduced.pre i), h.order.Configurable := by
  constructor
  · rintro ⟨⟨r₀, r⟩, hreal, E, ⟨P⟩⟩
    have h : ReachLaw (F.state o) (F.reduced.pre i) :=
      (F.realizes_dag_iff o i).mp
        ⟨⟨r₀, r⟩, hreal, P.laws.rooted, fun _ _ hst => P.laws.no_return hst⟩
    rcases (F.realizes_iff_may_reach o i ⟨r₀, r⟩).mp hreal with ⟨rfl, hmay⟩
    have hgen : h.order.Generates r := (h.may_reach_eq_iff_generates r).mp hmay
    exact ⟨h, h.order.configurable_iff_exists.mpr ⟨r, hgen, E, ⟨P⟩⟩⟩
  · rintro ⟨h, hc⟩
    rcases F.steps_realizes_and_laws h hc with ⟨hreal, hlaws⟩
    exact ⟨h.order.steps, hreal, (System.laws_iff_presentation h.order.steps).mp hlaws⟩

/-- Uniqueness of the realizing system on `F.State`: under
`h : ReachLaw (F.state o) (F.reduced.pre i)`, any transition system `D : System F.State`
that realizes `(o, i)` and admits a finite-configuration presentation (over any event type
`E : Type z`) necessarily has root `F.state o` and step relation `h.order.Atom`, i.e.,
`D = h.order.steps`. -/
theorem realizes_unique (F : Inquiry H C I) {o : H} {i : I}
    (h : ReachLaw (F.state o) (F.reduced.pre i))
    {D : System F.State} (hreal : F.Realizes o i D)
    (hp : ∃ E : Type z, Nonempty (System.Presentation D E)) :
    D = h.order.steps := by
  cases D with
  | mk r₀ r =>
    rcases (F.realizes_iff_may_reach o i ⟨r₀, r⟩).mp hreal with ⟨hroot, hmay⟩
    subst hroot
    have hgen : h.order.Generates r := (h.may_reach_eq_iff_generates r).mp hmay
    have hstep : r = h.order.Atom := by
      funext s t
      exact propext (h.order.step_iff_atom_of_presentation hgen hp s t)
    subst hstep
    rfl

/-- Negative boundary against fabricating distinctions from a bare reflexive reachability order:
if every inquiry operation `F.reduced.pre i` satisfies `ReachLaw` from `F.state o` (in particular
including zero-step reachability `now` and strictness via `represents`), then all histories are
`F.Same` iff every atomic question `F.ask c` is constant across `H`. Thus reflexive reachability
operations alone cannot generate any nontrivial effective state when atomic questions do not
already distinguish histories. -/
theorem all_same_iff_of_reach (F : Inquiry H C I) (o : H)
    (h : ∀ i, ReachLaw (F.state o) (F.reduced.pre i)) :
    (∀ x y, F.Same x y) ↔ ∀ c x y, F.ask c x ↔ F.ask c y := by
  have hT : ∀ i x, F.pre i (fun _ => True) x := fun i x =>
    (F.reduced_exact.2 i (fun _ => True) x).mp ((h i).now (fun _ => True) (F.state x) trivial)
  have hF : ∀ i x, ¬ F.pre i (fun _ => False) x := fun i x hx => by
    have hred : F.reduced.pre i (fun _ => False) (F.state x) :=
      (F.reduced_exact.2 i (fun _ => False) x).mpr hx
    rw [← (h i).represents] at hred
    exact strict_may (h i).order.le (F.state x) hred
  exact F.all_same_iff.trans
    ⟨fun hboth => hboth.1,
     fun hask => ⟨hask, fun i x y =>
       ⟨⟨fun _ => hT i y, fun _ => hT i x⟩,
        ⟨fun hx => False.elim (hF i x hx), fun hy => False.elim (hF i y hy)⟩⟩⟩⟩

end Intrinsic.Inquiry
