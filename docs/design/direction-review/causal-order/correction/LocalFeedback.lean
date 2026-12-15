import LiveMessages
import ReactiveControl

/-!
# LocalFeedback: State-Dependent Anonymous Feedback over Visibility Channels

Static per-event gates `b : E → Prop` cannot revoke an already admitted action once another
event occurs. Here, each candidate event still computes its own message along the causal
anonymous feed `I`, and at decision time may also reread stored signals along a visibility
relation `C d e`:
- Storage visibility `C` is an explicit additional physical assumption, not guaranteed by
  causal order alone; `shared H` is an anonymous candidate linking events that share an
  immediate causal predecessor.
- Messages remain anonymous outputs of `I`, and decision rules receive no timestamps,
  event identities, or distinguished markers for `q`.
- `feedback_iff` and `feedback_viable_iff` characterize anonymous local feedback via
  `Reads (observation I C)` and `Viable H K (observation I C)`.
- `atomic_difference`, `switch_requires`, and `can_switch_iff` show that a single step
  `AddsOne H q x y` can change a local feedback decision at `e` iff `q` delivers a
  `Fresh` signal to `e` along `C`.
-/

set_option autoImplicit false

namespace Intrinsic.Repair

open Intrinsic.System

universe u

variable {S E M : Type u} {D : System S} {H : Presentation D E}

/-- Anonymous candidate visibility relation: `d` and `e` share an immediate causal predecessor. -/
def shared (H : Presentation D E) (d e : E) : Prop :=
  ∃ p, (immediate H).input p d ∧ (immediate H).input p e

/-- Set of messages currently stored in `r` that are visible to `e` along channel `C`. -/
def notice (C : E → E → Prop) (r : E → M → Prop) (e : E) (m : M) : Prop :=
  ∃ d, C d e ∧ r d m

/-- Canonical local observation at `(x, e)`: `e`'s own anonymous feed view paired with the
set of canonical views currently visible to `e` along `C`. -/
def observation (I : Feed H) (C : E → E → Prop) (x : S) (e : E) :
    Report.{u} × (Report.{u} → Prop) :=
  (I.view e, notice C (record H I.view x) e)

/-- Realizability by an anonymous causal signal machine whose decision at `(x, e)` reads
`e`'s own signal together with the signals currently visible to `e` along `C`. -/
def Feedback (I : Feed H) (C : E → E → Prop) (free : E → Prop) (b : S → E → Prop) : Prop :=
  ∃ (V : Type u) (up : (V → Prop) → V) (decideAt : V → (V → Prop) → Prop) (v : E → V),
     Signals I up v ∧ ∀ x e, b x e ↔ free e ∨ decideAt (v e) (notice C (record H v x) e)

/-- Event `q` is visible to `e` along `C` and its canonical view is not yet present in `e`'s
visible record at `x`. -/
def Fresh (I : Feed H) (C : E → E → Prop) (x : S) (e q : E) : Prop :=
  C q e ∧ ¬ notice C (record H I.view x) e (I.view q)

variable {I : Feed H} {C : E → E → Prop} {free : E → Prop} {b : S → E → Prop}
  {x y z : S} {d e f q : E}

private theorem notice_eq_of_view_eq {V : Type u} {up : (V → Prop) → V} {v : E → V}
    (hv : Signals I up v)
    (h : notice C (record H I.view x) e = notice C (record H I.view y) f) :
    notice C (record H v x) e = notice C (record H v y) f := by
  funext m
  apply propext
  constructor
  · rintro ⟨d, hde, hxd, rfl⟩
    have hmem : notice C (record H I.view x) e (I.view d) := ⟨d, hde, hxd, rfl⟩
    rw [h] at hmem
    rcases hmem with ⟨c, hcf, hyc, hview⟩
    exact ⟨c, hcf, hyc, hv.same hview⟩
  · rintro ⟨c, hcf, hyc, rfl⟩
    have hmem : notice C (record H I.view y) f (I.view c) := ⟨c, hcf, hyc, rfl⟩
    rw [← h] at hmem
    rcases hmem with ⟨d, hde, hxd, hview⟩
    exact ⟨d, hde, hxd, hv.same hview⟩

/-- Local feedback realizability coincides with reading `observation I C`. -/
theorem feedback_iff :
    Feedback I C free b ↔ Reads (observation I C) free b := by
  constructor
  · rintro ⟨_, _, decideAt, v, hv, hb⟩
    refine ⟨fun o => ∃ x e, observation I C x e = o ∧ decideAt (v e) (notice C (record H v x) e),
      fun x e => ?_⟩
    rw [hb x e]
    constructor
    · rintro (hfree | hdec)
      · exact Or.inl hfree
      · exact Or.inr ⟨x, e, rfl, hdec⟩
    · rintro (hfree | ⟨y, f, hobs, hdec⟩)
      · exact Or.inl hfree
      · have hve : v f = v e := hv.same (congrArg Prod.fst hobs)
        have hnot : notice C (record H v y) f = notice C (record H v x) e :=
          notice_eq_of_view_eq hv (congrArg Prod.snd hobs)
        rw [hve, hnot] at hdec
        exact Or.inr hdec
  · rintro ⟨rule, hb⟩
    exact ⟨Report.{u}, collect, fun s ns => rule (s, ns), I.view, I.view_signals, hb⟩

/-- Existence of a reactive local-feedback controller coincides with viability under `observation I C`. -/
theorem feedback_viable_iff (I : Feed H) (C : E → E → Prop) (K : Mandate S E) :
    (∃ b, Feedback I C K.free b ∧ Reacts H K b) ↔ ∃ Z lt, Viable H K (observation I C) Z lt := by
  rw [← reactive_iff H K (observation I C)]
  constructor
  · rintro ⟨b, hb, hr⟩
    exact ⟨b, feedback_iff.mp hb, hr⟩
  · rintro ⟨b, hb, hr⟩
    exact ⟨b, feedback_iff.mpr hb, hr⟩

/-- A single step adding `q` changes `e`'s canonical observation iff `q` is `Fresh` for `e` at `x`. -/
theorem atomic_difference (a : AddsOne H q x y) :
    observation I C x e ≠ observation I C y e ↔ Fresh I C x e q := by
  constructor
  · intro hne
    apply Classical.byContradiction
    intro hnf
    have hnot : notice C (record H I.view x) e = notice C (record H I.view y) e := by
      funext m
      apply propext
      constructor
      · rintro ⟨d, hde, hxd, rfl⟩
        exact ⟨d, hde, (a.seen d).mpr (Or.inl hxd), rfl⟩
      · rintro ⟨d, hde, hyd, rfl⟩
        rcases (a.seen d).mp hyd with hxd | rfl
        · exact ⟨d, hde, hxd, rfl⟩
        · exact Classical.byContradiction fun hnx => hnf ⟨hde, hnx⟩
    exact hne (congrArg (Prod.mk (I.view e)) hnot)
  · rintro ⟨hqe, hnx⟩ heq
    have hnot : notice C (record H I.view x) e = notice C (record H I.view y) e :=
      congrArg Prod.snd heq
    have hy : notice C (record H I.view y) e (I.view q) := ⟨q, hqe, a.2.2, rfl⟩
    rw [← hnot] at hy
    exact hnx hy

/-- Any local-feedback controller that flips its decision at `e` across `AddsOne H q x y`
requires `q` to be `Fresh` for `e` at `x`. -/
theorem switch_requires (hb : Feedback I C free b) (a : AddsOne H q x y)
    (change : ¬(b x e ↔ b y e)) : Fresh I C x e q := by
  rcases feedback_iff.mp hb with ⟨rule, hrule⟩
  refine (atomic_difference a).mp fun heq => change ?_
  rw [hrule x e, hrule y e, heq]

/-- For a non-free event `e`, some local-feedback controller can admit `e` at `x` and revoke it
after `AddsOne H q x y` iff `q` is `Fresh` for `e` at `x`. -/
theorem can_switch_iff (nf : ¬free e) (a : AddsOne H q x y) :
    (∃ c, Feedback I C free c ∧ c x e ∧ ¬c y e) ↔ Fresh I C x e q := by
  constructor
  · rintro ⟨c, hc, hcx, hncy⟩
    exact switch_requires hc a fun hiff => hncy (hiff.mp hcx)
  · intro hf
    have hne : observation I C x e ≠ observation I C y e := (atomic_difference a).mpr hf
    let c : S → E → Prop := fun z f => free f ∨ observation I C z f = observation I C x e
    refine ⟨c, feedback_iff.mpr ⟨fun o => o = observation I C x e, fun _ _ => Iff.rfl⟩,
      Or.inr rfl, ?_⟩
    rintro (hfe | heq)
    · exact nf hfe
    · exact hne heq.symm

end Intrinsic.Repair
