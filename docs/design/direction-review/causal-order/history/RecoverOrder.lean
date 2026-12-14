import Transformers
import Extension

set_option autoImplicit false

namespace Intrinsic

universe u

variable {X : Type u}

/-!
# Recovering a Rooted Partial Order from a Reachability Transformer

Given an arbitrary space `X : Type u`, an origin `o : X`, and a predicate transformer
`T : (X → Prop) → X → Prop`, we ask when `T` is the existential reachability
transformer `May L.le` of a rooted partial order `L : Extension X`, and when `T`
further admits a minimal one-step generator. Complete additivity, `now`, `compose`,
and `rooted` turn `Edge T` into a rooted preorder whose antisymmetry is equivalent
to separation by `T`-readings, so `ReachLaw o T` characterizes and uniquely recovers
`L`. Transferring finite reachability to `Extension` then shows that minimal one-step
relations realizing `T` exist iff the recovered order is discrete, in which case the
covering relation `Atom` is unique.
-/

/-! ## Preorder structure of `Edge T` without separation -/

/-- `now` implies reflexivity of `Edge T`. -/
theorem edge_refl_of_now {T : (X → Prop) → X → Prop}
    (hnow : ∀ (p : X → Prop) (x : X), p x → T p x) (x : X) :
    Edge T x x :=
  hnow (fun z => z = x) x rfl

/-- `Additive T` and `compose` imply transitivity of `Edge T`. -/
theorem edge_trans_of_additive_compose {T : (X → Prop) → X → Prop}
    (hadd : Additive T)
    (hcomp : ∀ (p : X → Prop) (x : X), T (T p) x → T p x)
    {x y z : X} (hxy : Edge T x y) (hyz : Edge T y z) :
    Edge T x z := by
  have hTT : T (T (fun w => w = z)) x := by
    have hmay : May (Edge T) (T (fun w => w = z)) x := ⟨y, hxy, hyz⟩
    rwa [may_edge hadd] at hmay
  exact hcomp (fun w => w = z) x hTT

/-- `rooted` implies that `o` is a least element for `Edge T`. -/
theorem edge_least_of_rooted {o : X} {T : (X → Prop) → X → Prop}
    (hroot : ∀ (p : X → Prop), (∃ x, p x) → T p o) (x : X) :
    Edge T o x :=
  hroot (fun z => z = x) ⟨x, rfl⟩

/-- Without `separates` (assuming only `Additive T`, `now`, and `compose`), `Edge T` is a
preorder whose mutual reachability between `x` and `y` is equivalent to `x` and `y` having
identical `T`-readings on every predicate `p : X → Prop`. -/
theorem edge_mutual_iff_eq_readings {T : (X → Prop) → X → Prop}
    (hadd : Additive T)
    (hnow : ∀ (p : X → Prop) (x : X), p x → T p x)
    (hcomp : ∀ (p : X → Prop) (x : X), T (T p) x → T p x)
    (x y : X) :
    (Edge T x y ∧ Edge T y x) ↔ ∀ (p : X → Prop), T p x ↔ T p y := by
  constructor
  · rintro ⟨hxy, hyx⟩ p
    rw [← may_edge hadd]
    constructor
    · rintro ⟨z, hxz, hpz⟩
      exact ⟨z, edge_trans_of_additive_compose hadd hcomp hyx hxz, hpz⟩
    · rintro ⟨z, hyz, hpz⟩
      exact ⟨z, edge_trans_of_additive_compose hadd hcomp hxy hyz, hpz⟩
  · intro heq
    exact ⟨(heq (fun z => z = y)).mpr (edge_refl_of_now hnow y),
           (heq (fun z => z = x)).mp (edge_refl_of_now hnow x)⟩

/-- Under `Additive T`, `now`, and `compose`, antisymmetry of `Edge T` (absence of nontrivial
cycles) is equivalent to separation of points by `T`-readings. -/
theorem edge_antisymm_iff_separates {T : (X → Prop) → X → Prop}
    (hadd : Additive T)
    (hnow : ∀ (p : X → Prop) (x : X), p x → T p x)
    (hcomp : ∀ (p : X → Prop) (x : X), T (T p) x → T p x) :
    (∀ x y, Edge T x y → Edge T y x → x = y) ↔
      (∀ x y, (∀ p : X → Prop, T p x ↔ T p y) → x = y) := by
  constructor
  · intro hanti x y heq
    have hmut := (edge_mutual_iff_eq_readings hadd hnow hcomp x y).mpr heq
    exact hanti x y hmut.1 hmut.2
  · intro hsep x y hxy hyx
    exact hsep x y ((edge_mutual_iff_eq_readings hadd hnow hcomp x y).mp ⟨hxy, hyx⟩)

/-! ## Intrinsic characterization of rooted partial orders -/

/-- Intrinsic laws on a predicate transformer `T : (X → Prop) → X → Prop` with origin `o : X`
characterizing existential reachability `May L.le` of a rooted partial order `L : Extension X`
with `L.root = o`. -/
structure ReachLaw {X : Type u} (o : X) (T : (X → Prop) → X → Prop) : Prop where
  additive : Additive T
  now : ∀ (p : X → Prop) (x : X), p x → T p x
  compose : ∀ (p : X → Prop) (x : X), T (T p) x → T p x
  rooted : ∀ (p : X → Prop), (∃ x, p x) → T p o
  separates : ∀ (x y : X), (∀ p : X → Prop, T p x ↔ T p y) → x = y

/-- `r` is an inclusion-minimal one-step relation whose finite reachability realizes `T`:
`May (System.mk o r).Reach = T` (i.e., `∀ p x, T p x ↔ ∃ y, (System.mk o r).Reach x y ∧ p y`),
and no strictly smaller relation `r'` realizes `T` via finite reachability. -/
def MinimalStep (o : X) (T : (X → Prop) → X → Prop) (r : X → X → Prop) : Prop :=
  May (System.mk o r).Reach = T ∧
    ∀ r' : X → X → Prop, May (System.mk o r').Reach = T →
      (∀ x y, r' x y → r x y) → ∀ x y, r x y → r' x y

namespace ReachLaw

variable {o : X} {T : (X → Prop) → X → Prop}

/-- The rooted partial order `Extension X` recovered from `h : ReachLaw o T`,
with root `o` and order `Edge T`. -/
def order (h : ReachLaw o T) : Extension X where
  root := o
  le := Edge T
  refl := edge_refl_of_now h.now
  trans := edge_trans_of_additive_compose h.additive h.compose
  antisymm := fun hxy hyx =>
    (edge_antisymm_iff_separates h.additive h.now h.compose).mpr h.separates _ _ hxy hyx
  least := edge_least_of_rooted h.rooted

/-- Existential reachability along `h.order.le` recovers `T` identically. -/
theorem represents (h : ReachLaw o T) : May h.order.le = T :=
  may_edge h.additive

/-- `h.order` is the unique `Extension X` with root `o` whose existential reachability is `T`. -/
theorem order_unique (h : ReachLaw o T) {L : Extension X}
    (hroot : L.root = o) (hrep : May L.le = T) : L = h.order := by
  have hle : L.le = h.order.le := by
    rw [← edge_may L.le, hrep]
    rfl
  cases L
  cases hroot
  cases hle
  rfl

/-- Under `h : ReachLaw o T`, a one-step relation `r` realizes `T` via finite reachability
(`May (System.mk o r).Reach = T`) iff `r` generates `h.order`. -/
theorem may_reach_eq_iff_generates (h : ReachLaw o T) (r : X → X → Prop) :
    May (System.mk o r).Reach = T ↔ h.order.Generates r := by
  constructor
  · intro hrep x y
    have hrel : (System.mk o r).Reach = h.order.le := by
      rw [← edge_may (System.mk o r).Reach, hrep]
      rfl
    change (System.mk o r).Reach x y ↔ h.order.le x y
    rw [hrel]
  · intro hgen
    have hrel : (System.mk o r).Reach = h.order.le := by
      funext x y
      exact propext (hgen x y)
    rw [hrel]
    exact h.represents

/-- Under `h : ReachLaw o T`, `r` is an inclusion-minimal one-step relation realizing `T`
via finite reachability iff `r` is an inclusion-minimal generator of `h.order`. -/
theorem minimalStep_iff_minimalGenerator (h : ReachLaw o T) (r : X → X → Prop) :
    MinimalStep o T r ↔ h.order.MinimalGenerator r := by
  constructor
  · rintro ⟨hrep, hmin⟩
    refine ⟨(h.may_reach_eq_iff_generates r).mp hrep, fun r' hr' hsub => ?_⟩
    exact hmin r' ((h.may_reach_eq_iff_generates r').mpr hr') hsub
  · rintro ⟨hgen, hmin⟩
    refine ⟨(h.may_reach_eq_iff_generates r).mpr hgen, fun r' hr' hsub => ?_⟩
    exact hmin r' ((h.may_reach_eq_iff_generates r').mp hr') hsub

/-- Under `h : ReachLaw o T`, `r` is an inclusion-minimal one-step relation realizing `T`
via finite reachability iff `h.order.Discrete` holds and `r = h.order.Atom`.
Hence whenever such a minimal one-step relation exists, it is uniquely `h.order.Atom`. -/
theorem minimalStep_iff_atom (h : ReachLaw o T) (r : X → X → Prop) :
    MinimalStep o T r ↔ h.order.Discrete ∧ r = h.order.Atom := by
  rw [h.minimalStep_iff_minimalGenerator r, h.order.minimalGenerator_iff_atom r]
  constructor
  · rintro ⟨hdisc, heq⟩
    refine ⟨hdisc, ?_⟩
    funext x y
    exact propext (heq x y)
  · rintro ⟨hdisc, rfl⟩
    exact ⟨hdisc, fun _ _ => Iff.rfl⟩

/-- Under `h : ReachLaw o T`, an inclusion-minimal one-step relation `r` realizing `T` via
finite reachability exists if and only if `h.order.Discrete`. -/
theorem exists_minimalStep_iff_discrete (h : ReachLaw o T) :
    (∃ r : X → X → Prop, MinimalStep o T r) ↔ h.order.Discrete := by
  constructor
  · rintro ⟨r, hr⟩
    exact ((h.minimalStep_iff_atom r).mp hr).1
  · intro hdisc
    exact ⟨h.order.Atom, (h.minimalStep_iff_atom h.order.Atom).mpr ⟨hdisc, rfl⟩⟩

end ReachLaw

/-- Every rooted partial order `L : Extension X` yields a transformer `May L.le` satisfying
`ReachLaw L.root (May L.le)`. -/
theorem reachLaw_may (L : Extension X) : ReachLaw L.root (May L.le) where
  additive := additive_may L.le
  now := fun _ x hpx => ⟨x, L.refl x, hpx⟩
  compose := fun _ _ ⟨_, hxy, z, hyz, hpz⟩ => ⟨z, L.trans hxy hyz, hpz⟩
  rooted := fun _ ⟨x, hpx⟩ => ⟨x, L.least x, hpx⟩
  separates := fun x y heq => by
    have hxy : L.le x y := by
      rcases (heq (fun z => z = y)).mpr ⟨y, L.refl y, rfl⟩ with ⟨z, hxz, rfl⟩
      exact hxz
    have hyx : L.le y x := by
      rcases (heq (fun z => z = x)).mp ⟨x, L.refl x, rfl⟩ with ⟨z, hyz, rfl⟩
      exact hyz
    exact L.antisymm hxy hyx

/-- `ReachLaw o T` holds if and only if `T` is realized as `May L.le` for some rooted partial
order `L : Extension X` with `L.root = o`, and such an `Extension X` is unique. -/
theorem reachLaw_iff_exists_unique_extension (o : X) (T : (X → Prop) → X → Prop) :
    ReachLaw o T ↔
      ∃ L : Extension X, L.root = o ∧ May L.le = T ∧
        ∀ L' : Extension X, L'.root = o → May L'.le = T → L' = L := by
  constructor
  · intro h
    exact ⟨h.order, rfl, h.represents, fun _ hroot hrep => h.order_unique hroot hrep⟩
  · rintro ⟨L, rfl, rfl, _⟩
    exact reachLaw_may L

end Intrinsic
