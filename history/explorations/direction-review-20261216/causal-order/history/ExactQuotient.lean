import Projection
import Detour
import JointRefinement

set_option autoImplicit false

namespace Intrinsic.System

universe u v z w r

variable {H : Type u} {X : Type v} {Y : Type z} {C : Type w} {I : Type r}

/-!
For an arbitrary transition system `D : System H`, inquiry `F : Inquiry H C I`, and readouts across
arbitrary universes, `D.Exact F q` packages surjectivity, inquiry descent, step lifting,
reducedness, commuting-square protection, and square lifting, matching
`D.Valid (D.observe F) D.Detour` on kernels. Every valid relation is realized by an exact `Quotient`
in `Type u`, so coarsest valid kernels correspond to exact quotients with unique factorization and
to the three `D.Chain` criteria. Moreover, exactness composes and cancels along any exact quotient:
for `p` exact with `F.Descends p G`, a factor map `r` is exact on `(D.image p, G)` iff `r ∘ p` is
exact on `(D, F)`.
-/

/-- An exact quotient readout `q : H → X` for `(D, F)`: `q` is surjective, `F` descends along `q`,
`D.image q` lifts one-step transitions along `q` and is reduced, `q` protects commuting squares of
`D`, and `D.image q` lifts commuting squares back to `D`. -/
structure Exact (D : System H) (F : Inquiry H C I) (q : H → X) : Prop where
  onto : ∀ x, ∃ h, q h = x
  read : ∃ G : Inquiry X C I, F.Descends q G
  lift : D.Lifts (D.image q) q
  reduced : (D.image q).Reduced
  protect : D.Protects (fun x y => q x = q y)
  restore : D.SquareLift (D.image q) q

/-- For any surjective readout `q : H → X` (`H : Type u`, `X : Type v`, `C : Type w`, `I : Type r`
arbitrary), `D.Exact F q` holds iff the kernel relation of `q` is valid for
`(D.observe F, D.Detour)`. -/
theorem exact_iff_valid (D : System H) (F : Inquiry H C I) (q : H → X)
    (onto : ∀ x, ∃ h, q h = x) :
    D.Exact F q ↔ D.Valid (D.observe F) D.Detour (fun x y => q x = q y) := by
  have hobs := D.descends_and_lifts_iff_stable_observe F q
  have hsend := D.sends_image q
  constructor
  · intro h
    exact {
      equiv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
      stable := hobs.mp ⟨h.read, h.lift⟩
      avoids := (D.reduced_iff_no_detour (D.image q) q onto hsend h.lift).mp h.reduced
      protects := h.protect
      restores := (D.squareLift_iff (D.image q) q hsend h.lift).mp h.restore
    }
  · intro hv
    have ⟨hread, hlift⟩ := hobs.mpr hv.stable
    exact {
      onto := onto
      read := hread
      lift := hlift
      reduced := (D.reduced_iff_no_detour (D.image q) q onto hsend hlift).mpr hv.avoids
      protect := hv.protects
      restore := (D.squareLift_iff (D.image q) q hsend hlift).mpr hv.restores
    }

/-- Every valid relation `R` for `(D.observe F, D.Detour)` is represented as the kernel of an exact
quotient `q : H → X` with `X : Type u` (constructed as the `Quotient` of `H` by `R`). -/
theorem exists_exact_of_valid (D : System H) (F : Inquiry H C I) {R : H → H → Prop}
    (hR : D.Valid (D.observe F) D.Detour R) :
    ∃ (X : Type u) (q : H → X), D.Exact F q ∧ ∀ x y, q x = q y ↔ R x y := by
  let s : Setoid H := ⟨R, hR.equiv⟩
  let q : H → Quotient s := Quotient.mk s
  have hker : ∀ x y, q x = q y ↔ R x y := fun x y => ⟨@Quotient.exact H s x y, @Quotient.sound H s x y⟩
  have heq : (fun x y => q x = q y) = R :=
    funext fun x => funext fun y => propext (hker x y)
  exact ⟨Quotient s, q, (D.exact_iff_valid F q Quotient.exists_rep).mpr (heq ▸ hR), hker⟩

/-- General heterogeneous-universe factoring: for arbitrary `H : Type u`, `X : Type v`, `Y : Type z`,
if the kernel of `q : H → X` is coarsest valid for `(D.observe F, D.Detour)`, then every exact
quotient `p : H → Y` factors `q` through a unique map `r : Y → X` with `∀ h, r (p h) = q h`. -/
theorem coarsest_factor_exact (D : System H) (F : Inquiry H C I) {q : H → X}
    (hc : D.Coarsest (D.observe F) D.Detour (fun x y => q x = q y))
    {p : H → Y} (hp : D.Exact F p) :
    ∃ r : Y → X, (∀ h, r (p h) = q h) ∧
      ∀ r' : Y → X, (∀ h, r' (p h) = q h) → r' = r := by
  have hv : D.Valid (D.observe F) D.Detour (fun x y => p x = p y) :=
    (D.exact_iff_valid F p hp.onto).mp hp
  let r : Y → X := fun y => q (Classical.choose (hp.onto y))
  have hr : ∀ h, r (p h) = q h := fun h =>
    hc.2 _ hv (Classical.choose_spec (hp.onto (p h)))
  refine ⟨r, hr, fun r' hr' => funext fun y => ?_⟩
  rcases hp.onto y with ⟨h, rfl⟩
  exact (hr' h).trans (hr h).symm

/-- Universal characterization of coarsest exact quotients: for any `q : H → X` (`H : Type u`,
`X : Type v` arbitrary), `q` is surjective with coarsest valid kernel for `(D.observe F, D.Detour)`
iff `D.Exact F q` holds and every exact quotient `p : H → Y` (`Y : Type u`) admits a unique map
`r : Y → X` with `∀ h, r (p h) = q h`. -/
theorem coarsest_iff_exact_universal (D : System H) (F : Inquiry H C I) (q : H → X) :
    (D.Coarsest (D.observe F) D.Detour (fun x y => q x = q y) ∧ ∀ x, ∃ h, q h = x) ↔
      D.Exact F q ∧
      ∀ (Y : Type u) (p : H → Y), D.Exact F p →
        ∃ r : Y → X, (∀ h, r (p h) = q h) ∧
          ∀ r' : Y → X, (∀ h, r' (p h) = q h) → r' = r := by
  constructor
  · rintro ⟨hc, honto⟩
    exact ⟨(D.exact_iff_valid F q honto).mpr hc.1,
      fun _ _ hp => D.coarsest_factor_exact F hc hp⟩
  · rintro ⟨hq, hfac⟩
    refine ⟨⟨(D.exact_iff_valid F q hq.onto).mp hq, fun S hS x y hSxy => ?_⟩, hq.onto⟩
    rcases D.exists_exact_of_valid F hS with ⟨Y, p, hp, hker⟩
    rcases hfac Y p hp with ⟨r, hr, _⟩
    exact (hr x).symm.trans ((congrArg r ((hker x y).mpr hSxy)).trans (hr y))

/-- Any exact quotient `q : H → X` (in an arbitrary universe `v`) with the universal factoring
property has kernel extensionally equivalent to `D.Chain (D.observe F) D.Detour`. -/
theorem exact_coarsest_eq_iff_chain (D : System H) (F : Inquiry H C I) {q : H → X}
    (hq : D.Exact F q)
    (hfac : ∀ (Y : Type u) (p : H → Y), D.Exact F p →
      ∃ r : Y → X, (∀ h, r (p h) = q h) ∧
        ∀ r' : Y → X, (∀ h, r' (p h) = q h) → r' = r)
    (x y : H) :
    q x = q y ↔ D.Chain (D.observe F) D.Detour x y :=
  D.iff_chain_of_coarsest (D.observe F) D.Detour
    ((D.coarsest_iff_exact_universal F q).mpr ⟨hq, hfac⟩).1 x y

/-- Existence criterion for a coarsest exact quotient `(X : Type u, q : H → X)`: one exists iff
`D.Chain (D.observe F) D.Detour` avoids every detour of `D`, protects every commuting square of `D`,
and unconditionally restores every two-step fork of `D`. -/
theorem exists_coarsest_exact_iff (D : System H) (F : Inquiry H C I) :
    (∃ (X : Type u) (q : H → X),
      D.Exact F q ∧
      ∀ (Y : Type u) (p : H → Y), D.Exact F p →
        ∃ r : Y → X, (∀ h, r (p h) = q h) ∧
          ∀ r' : Y → X, (∀ h, r' (p h) = q h) → r' = r) ↔
    (∀ ⦃x y⦄, D.Detour x y → ¬ D.Chain (D.observe F) D.Detour x y) ∧
    D.Protects (D.Chain (D.observe F) D.Detour) ∧
    (∀ ⦃x a b z w⦄, D.step x a → D.step a z → D.step x b → D.step b w →
      D.Chain (D.observe F) D.Detour z w →
      ∃ c, D.step x c ∧ D.step c z ∧ D.Chain (D.observe F) D.Detour c b) := by
  rw [← D.coarsest_iff (D.observe F) D.Detour]
  constructor
  · rintro ⟨X, q, hq, hfac⟩
    exact ⟨fun x y => q x = q y, ((D.coarsest_iff_exact_universal F q).mpr ⟨hq, hfac⟩).1⟩
  · rintro ⟨R, hR⟩
    rcases D.exists_exact_of_valid F hR.1 with ⟨X, q, hq, hker⟩
    have heq : (fun x y => q x = q y) = R :=
      funext fun x => funext fun y => propext (hker x y)
    have hc : D.Coarsest (D.observe F) D.Detour (fun x y => q x = q y) := heq.symm ▸ hR
    exact ⟨X, q, (D.coarsest_iff_exact_universal F q).mp ⟨hc, hq.onto⟩⟩

/-- Composition and left cancellation of exact quotients across arbitrary universes (without
`Laws`): given an exact quotient `p : H → Y` along which `F` descends to `G`, a map `r : Y → X` is
an exact quotient for `(D.image p, G)` iff `fun h => r (p h)` is an exact quotient for `(D, F)`. -/
theorem exact_comp_iff (D : System H) (F : Inquiry H C I) {p : H → Y} {r : Y → X}
    {G : Inquiry Y C I} (hp : D.Exact F p) (hread : F.Descends p G) :
    (D.image p).Exact G r ↔ D.Exact F (fun h => r (p h)) := by
  have himg := D.image_comp p r
  have hsend := D.sends_image p
  constructor
  · intro hr
    refine {
      onto := fun x =>
        let ⟨y, hy⟩ := hr.onto x
        let ⟨h, hh⟩ := hp.onto y
        ⟨h, hh.symm ▸ hy⟩
      read :=
        let ⟨K, hK⟩ := hr.read
        ⟨K, F.descends_comp hread hK⟩
      lift := fun x v hxv => by
        rcases hr.lift (himg ▸ hxv) with ⟨u, hpu, hru⟩
        rcases hp.lift hpu with ⟨y, hxy, hpy⟩
        exact ⟨y, hxy, (congrArg r hpy).trans hru⟩
      reduced := himg ▸ hr.reduced
      protect := fun x a b z hxa haz hxb hbz hne =>
        hr.protect (hsend hxa) (hsend haz) (hsend hxb) (hsend hbz)
          (hp.protect hxa haz hxb hbz hne)
      restore := fun x a z b hxa haz hxb hbz hne => by
        rcases hr.restore (hsend hxa) (hsend haz) (himg ▸ hxb) (himg ▸ hbz) hne with
          ⟨u, hpxu, huz, hru⟩
        have hpne : p a ≠ u := fun hEq => hne ((congrArg r hEq).trans hru)
        rcases hp.restore hxa haz hpxu huz hpne with ⟨c, hxc, hcz, hpc⟩
        exact ⟨c, hxc, hcz, (congrArg r hpc).trans hru⟩
    }
  · intro hq
    refine {
      onto := fun x =>
        let ⟨h, hh⟩ := hq.onto x
        ⟨p h, hh⟩
      read :=
        let ⟨K, hK⟩ := hq.read
        ⟨K, F.descends_of_comp hp.onto hread hK⟩
      lift := himg.symm ▸ D.lifts_image_of_comp hp.onto (fun _ => rfl) hq.lift
      reduced := himg.symm ▸ hq.reduced
      protect := fun u a b v hua hav hub hbv hne => by
        rcases hp.onto u with ⟨x, rfl⟩
        rcases hp.lift hua with ⟨a', hxa', rfl⟩
        rcases hp.lift hav with ⟨z, ha'z, rfl⟩
        rcases hp.restore hxa' ha'z hub hbv hne with ⟨c, hxc, hcz, hpc⟩
        have hac : a' ≠ c := fun hEq => hne ((congrArg p hEq).trans hpc)
        exact hpc ▸ hq.protect hxa' ha'z hxc hcz hac
      restore := fun u a v b hua hav hub hbv hne => by
        rcases hp.onto u with ⟨x, rfl⟩
        rcases hp.lift hua with ⟨a', hxa', rfl⟩
        rcases hp.lift hav with ⟨z, ha'z, rfl⟩
        rcases hq.restore hxa' ha'z (himg ▸ hub) (himg ▸ hbv) hne with ⟨c, hxc, hcz, hrc⟩
        exact ⟨p c, hsend hxc, hsend hcz, hrc⟩
    }

/-- Any factor map `r : Y → X` with `∀ h, r (p h) = q h` between exact quotients `p` and `q`
(with `F.Descends p G`, without `Laws`) is itself an exact quotient for `(D.image p, G)`. -/
theorem exact_of_comp (D : System H) (F : Inquiry H C I) {q : H → X} {p : H → Y} {r : Y → X}
    {G : Inquiry Y C I} (hp : D.Exact F p) (hq : D.Exact F q) (hread : F.Descends p G)
    (hr : ∀ h, r (p h) = q h) :
    (D.image p).Exact G r :=
  (D.exact_comp_iff F hp hread).mpr ((funext hr).symm ▸ hq)

/-- Composition of exact quotients (without `Laws`): if `p` is exact for `(D, F)` with
`F.Descends p G` and `r` is exact for `(D.image p, G)`, then `r ∘ p` is exact for `(D, F)`. -/
theorem exact_comp (D : System H) (F : Inquiry H C I) {p : H → Y} {r : Y → X}
    {G : Inquiry Y C I} (hp : D.Exact F p) (hread : F.Descends p G)
    (hr : (D.image p).Exact G r) :
    D.Exact F (fun h => r (p h)) :=
  (D.exact_comp_iff F hp hread).mp hr

end Intrinsic.System
