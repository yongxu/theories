import Descent
import Transformers

set_option autoImplicit false

namespace Intrinsic.Inquiry

universe u v w

variable {H : Type u} {C : Type v} {I : Type w}

/-!
# Relational Realizability and Edge Discernibility for an Inquiry Operation

Over an arbitrary space `H : Type u` and inquiry `F : Inquiry H C I`, we ask when an
operation `F.pre i` is realized on all `F`-generated predicates by some binary
relation `r : H → H → Prop` (`F.Fits i r`), and which edges are possible, forced, or
uniquely determined across all fitting relations. Realizability holds iff the reduced
transformer `F.reduced.pre i` is completely additive, with `F.maximalRelation i` as
the greatest fitting relation. Forced edges and global uniqueness are governed by
whether reachable `F.Same`-classes are singletons, because non-singleton classes
allow removing edges into a point without changing class reachability.
-/

/-- A binary relation `r : H → H → Prop` fits operation `i` of `F` when `F.pre i`
agrees with existential reachability `May r` on every `F`-generated predicate. -/
def Fits (F : Inquiry H C I) (i : I) (r : H → H → Prop) : Prop :=
  ∀ p, F.Generated p → ∀ x, F.pre i p x ↔ May r p x

private theorem same_eq_of_same (F : Inquiry H C I) {y z : H} (h : F.Same y z) :
    F.Same y = F.Same z := by
  funext w
  apply propext
  exact ⟨F.same_equiv.trans (F.same_equiv.symm h), F.same_equiv.trans h⟩

/-- On effective states `F.State`, the singleton edge predicate of `F.reduced.pre i`
between `F.state x` and `F.state y` is equivalent to `F.pre i (F.Same y) x`, where
`F.Same y` is the entire `F.Same`-equivalence class of `y`. -/
theorem edge_state_iff (F : Inquiry H C I) (i : I) (x y : H) :
    Edge (F.reduced.pre i) (F.state x) (F.state y) ↔ F.pre i (F.Same y) x := by
  have heq : (fun z => F.state z = F.state y) = F.Same y := by
    funext z
    apply propext
    exact F.state_eq.trans ⟨F.same_equiv.symm, F.same_equiv.symm⟩
  exact heq ▸ F.reduced_exact.2 i (fun s => s = F.state y) x

/-- Characterization of relational realizability on `F`-generated predicates:
an arbitrary binary relation `r : H → H → Prop` satisfies `F.Fits i r` if and only if
`F.reduced.pre i` is completely additive on `F.State` and, for all `x y : H`,
`F.pre i (F.Same y) x` holds iff `x` has an `r`-successor in `y`'s `F.Same`-class. -/
theorem fits_iff (F : Inquiry H C I) (i : I) (r : H → H → Prop) :
    F.Fits i r ↔
      Additive (F.reduced.pre i) ∧
      ∀ x y, F.pre i (F.Same y) x ↔ ∃ z, r x z ∧ F.Same y z := by
  constructor
  · intro hfit
    have hpull : ∀ q : F.State → Prop, F.Generated (fun z => q (F.state z)) := fun q =>
      (F.generated_iff _).mpr fun a b hab => by
        show q (F.state a) ↔ q (F.state b)
        rw [F.state_eq.mpr hab]
    have hred : ∀ (q : F.State → Prop) (x : H),
        F.reduced.pre i q (F.state x) ↔ ∃ z, r x z ∧ q (F.state z) :=
      fun q x => (F.reduced_exact.2 i q x).trans (hfit _ (hpull q) x)
    refine ⟨?_, fun x y => hfit (F.Same y) (F.generated_class y) x⟩
    intro B s
    let ⟨x, hx⟩ := F.state_onto s
    subst hx
    constructor
    · intro hpre
      rcases (hred (fun t => ∃ q, B q ∧ q t) x).mp hpre with ⟨z, hxz, q, hBq, hqz⟩
      exact ⟨q, hBq, (hred q x).mpr ⟨z, hxz, hqz⟩⟩
    · rintro ⟨q, hBq, hpre⟩
      rcases (hred q x).mp hpre with ⟨z, hxz, hqz⟩
      exact (hred (fun t => ∃ q, B q ∧ q t) x).mpr ⟨z, hxz, q, hBq, hqz⟩
  · rintro ⟨hadd, hclass⟩ p hp x
    let ⟨p', _, heq⟩ := F.exists_generated_pullback F.reduced_exact hp
    have hpre_iff : F.pre i p x ↔ May (Edge (F.reduced.pre i)) p' (F.state x) := by
      rw [← heq, ← F.reduced_exact.2 i p' x, may_edge hadd]
    rw [hpre_iff]
    constructor
    · rintro ⟨s, hedge, hp's⟩
      let ⟨y, hy⟩ := F.state_onto s
      subst hy
      rcases (hclass x y).mp ((F.edge_state_iff i x y).mp hedge) with ⟨z, hxz, hyz⟩
      have hst : F.state z = F.state y := F.state_eq.mpr (F.same_equiv.symm hyz)
      have hpz : p z := by
        rw [← congrFun heq z, hst]
        exact hp's
      exact ⟨z, hxz, hpz⟩
    · rintro ⟨z, hxz, hpz⟩
      have hp'z : p' (F.state z) := by
        rw [congrFun heq z]
        exact hpz
      have hedge : Edge (F.reduced.pre i) (F.state x) (F.state z) :=
        (F.edge_state_iff i x z).mpr ((hclass x z).mpr ⟨z, hxz, F.same_equiv.refl z⟩)
      exact ⟨F.state z, hedge, hp'z⟩

/-- The largest candidate binary relation on `H` compatible with operation `i`:
connects `x` to every member `y` of every `F.Same`-class `i`-reachable from `x`. -/
def maximalRelation (F : Inquiry H C I) (i : I) (x y : H) : Prop :=
  F.pre i (F.Same y) x

/-- When `F.reduced.pre i` is completely additive, `F.maximalRelation i` fits `i`. -/
theorem fits_maximalRelation (F : Inquiry H C I) (i : I)
    (h : Additive (F.reduced.pre i)) :
    F.Fits i (F.maximalRelation i) := by
  refine (F.fits_iff i (F.maximalRelation i)).mpr ⟨h, fun x y => ?_⟩
  constructor
  · intro hxy
    exact ⟨y, hxy, F.same_equiv.refl y⟩
  · rintro ⟨z, hxz, hyz⟩
    exact (same_eq_of_same F hyz).symm ▸ hxz

/-- Some binary relation on `H` fits operation `i` if and only if
`F.reduced.pre i` is completely additive on `F.State`. -/
theorem exists_fits_iff (F : Inquiry H C I) (i : I) :
    (∃ r, F.Fits i r) ↔ Additive (F.reduced.pre i) :=
  ⟨fun ⟨r, hfit⟩ => ((F.fits_iff i r).mp hfit).1,
   fun h => ⟨F.maximalRelation i, F.fits_maximalRelation i h⟩⟩

/-- Possible edges under complete additivity of `F.reduced.pre i`:
an edge `(x, y)` belongs to some binary relation fitting `i` if and only if
`F.pre i (F.Same y) x` holds. -/
theorem exists_fits_edge_iff (F : Inquiry H C I) (i : I)
    (h : Additive (F.reduced.pre i)) (x y : H) :
    (∃ r, F.Fits i r ∧ r x y) ↔ F.pre i (F.Same y) x := by
  constructor
  · rintro ⟨r, hfit, hxy⟩
    exact (hfit (F.Same y) (F.generated_class y) x).mpr ⟨y, hxy, F.same_equiv.refl y⟩
  · intro hpre
    exact ⟨F.maximalRelation i, F.fits_maximalRelation i h, hpre⟩

/-- Forced edges under complete additivity of `F.reduced.pre i` over arbitrary binary
relations `r : H → H → Prop` (with no order or rootedness requirement):
an edge `(x, y)` belongs to every fitting binary relation if and only if
`F.pre i (F.Same y) x` holds and `y`'s `F.Same`-class is a singleton `{y}`.
When `y`'s class contains another point `z ≠ y`, deleting all edges into `y` from
`F.maximalRelation i` still yields a fitting binary relation because `z` covers `y`'s class. -/
theorem forall_fits_edge_iff (F : Inquiry H C I) (i : I)
    (h : Additive (F.reduced.pre i)) (x y : H) :
    (∀ r, F.Fits i r → r x y) ↔ F.pre i (F.Same y) x ∧ ∀ z, F.Same y z → z = y := by
  constructor
  · intro hall
    refine ⟨hall (F.maximalRelation i) (F.fits_maximalRelation i h), fun z hyz => ?_⟩
    exact Classical.byContradiction fun hne => by
      let r : H → H → Prop := fun a b => F.maximalRelation i a b ∧ b ≠ y
      have hfit : F.Fits i r := by
        refine (F.fits_iff i r).mpr ⟨h, fun a b => ?_⟩
        constructor
        · intro hab
          cases Classical.em (b = y) with
          | inl hby =>
            subst hby
            exact ⟨z, ⟨(same_eq_of_same F hyz ▸ hab : F.pre i (F.Same z) a), hne⟩, hyz⟩
          | inr hby =>
            exact ⟨b, ⟨hab, hby⟩, F.same_equiv.refl b⟩
        · rintro ⟨w, ⟨haw, _⟩, hbw⟩
          exact (same_eq_of_same F hbw).symm ▸ haw
      exact (hall r hfit).2 rfl
  · rintro ⟨hpre, hsing⟩ r hfit
    rcases (hfit (F.Same y) (F.generated_class y) x).mp hpre with ⟨z, hxz, hyz⟩
    exact hsing z hyz ▸ hxz

/-- Global uniqueness under complete additivity of `F.reduced.pre i`:
there is a unique binary relation `r : H → H → Prop` fitting `i` if and only if
every `F.Same`-class reachable via `i` from some `x : H` is a singleton. -/
theorem fits_unique_iff (F : Inquiry H C I) (i : I)
    (h : Additive (F.reduced.pre i)) :
    (∀ r₁ r₂, F.Fits i r₁ → F.Fits i r₂ → r₁ = r₂) ↔
      ∀ x y, F.pre i (F.Same y) x → ∀ z, F.Same y z → z = y := by
  constructor
  · intro huniq x y hpre
    have hall : ∀ r, F.Fits i r → r x y := fun r hfit => by
      rw [huniq r (F.maximalRelation i) hfit (F.fits_maximalRelation i h)]
      exact hpre
    exact ((F.forall_fits_edge_iff i h x y).mp hall).2
  · intro hsing r₁ r₂ h₁ h₂
    funext x y
    apply propext
    constructor
    · intro hxy
      have hpre : F.pre i (F.Same y) x :=
        (F.exists_fits_edge_iff i h x y).mp ⟨r₁, h₁, hxy⟩
      exact (F.forall_fits_edge_iff i h x y).mpr ⟨hpre, hsing x y hpre⟩ r₂ h₂
    · intro hxy
      have hpre : F.pre i (F.Same y) x :=
        (F.exists_fits_edge_iff i h x y).mp ⟨r₂, h₂, hxy⟩
      exact (F.forall_fits_edge_iff i h x y).mpr ⟨hpre, hsing x y hpre⟩ r₁ h₁

end Intrinsic.Inquiry
