import Reconstruction
import Exchange

set_option autoImplicit false

namespace Intrinsic.System

universe u

/-- States of `D` reachable from `D.root`. -/
abbrev Active {S : Type u} (D : System S) : Type u :=
  { x : S // D.Reach D.root x }

/-- Restriction of an arbitrary transition system `D` to its reachable states. -/
def active {S : Type u} (D : System S) : System D.Active where
  root := ⟨D.root, Reach.refl D.root⟩
  step x y := D.step x.val y.val

/-- Every one-step transition from a reachable state lifts into `D.active` without losing branches. -/
theorem active_step_lift {S : Type u} (D : System S) {x : D.Active} {y : S}
    (hxy : D.step x.val y) :
    ∃ y' : D.Active, y'.val = y ∧ D.active.step x y' :=
  ⟨⟨y, Reach.tail x.property hxy⟩, rfl, hxy⟩

/-- Reachability in `D.active` coincides with reachability in `D` between reachable states. -/
theorem active_reach_iff {S : Type u} (D : System S) (x y : D.Active) :
    D.active.Reach x y ↔ D.Reach x.val y.val := by
  constructor
  · intro h
    induction h with
    | refl => exact Reach.refl x.val
    | tail _ hstep ih => exact Reach.tail ih hstep
  · intro h
    have lift : ∀ {a b : S}, D.Reach a b →
        ∀ (ha : D.Reach D.root a) (hb : D.Reach D.root b),
        D.active.Reach ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a b hab
      induction hab with
      | refl =>
        intro _ _
        exact Reach.refl _
      | tail hau huv ih =>
        intro ha _
        exact Reach.tail (ih ha (ha.trans hau)) huv
    exact lift h x.property y.property

/-- Every state of `D.active` is reachable from `D.active.root`. -/
theorem active_rooted {S : Type u} (D : System S) (x : D.Active) :
    D.active.Reach D.active.root x :=
  (D.active_reach_iff D.active.root x).mpr x.property

/-- Having a common upper bound in `D.active` coincides with `D.Bounded` on reachable states. -/
theorem active_bounded_iff {S : Type u} (D : System S) (x y : D.Active) :
    D.active.Bounded x y ↔ D.Bounded x.val y.val := by
  constructor
  · rintro ⟨z, hxz, hyz⟩
    exact ⟨z.val, (D.active_reach_iff x z).mp hxz, (D.active_reach_iff y z).mp hyz⟩
  · rintro ⟨z, hxz, hyz⟩
    refine ⟨⟨z, x.property.trans hxz⟩, ?_, ?_⟩
    · exact (D.active_reach_iff x ⟨z, x.property.trans hxz⟩).mpr hxz
    · exact (D.active_reach_iff y ⟨z, x.property.trans hxz⟩).mpr hyz

/-- Least upper bounds in `D.active` coincide with `D.Join` on reachable states. -/
theorem active_join_iff {S : Type u} (D : System S) (x y z : D.Active) :
    D.active.Join x y z ↔ D.Join x.val y.val z.val := by
  constructor
  · rintro ⟨hxz, hyz, hmin⟩
    refine ⟨(D.active_reach_iff x z).mp hxz, (D.active_reach_iff y z).mp hyz, fun u hxu hyu => ?_⟩
    let u' : D.Active := ⟨u, x.property.trans hxu⟩
    exact (D.active_reach_iff z u').mp
      (hmin u' ((D.active_reach_iff x u').mpr hxu) ((D.active_reach_iff y u').mpr hyu))
  · rintro ⟨hxz, hyz, hmin⟩
    refine ⟨(D.active_reach_iff x z).mpr hxz, (D.active_reach_iff y z).mpr hyz, fun u hxu hyu => ?_⟩
    exact (D.active_reach_iff z u).mpr
      (hmin u.val ((D.active_reach_iff x u).mp hxu) ((D.active_reach_iff y u).mp hyu))

/-- Covering relations in `D.active` coincide with `D.Cover` on reachable states. -/
theorem active_cover_iff {S : Type u} (D : System S) (x y : D.Active) :
    D.active.Cover x y ↔ D.Cover x.val y.val := by
  constructor
  · rintro ⟨hxy, hne, hmid⟩
    refine ⟨(D.active_reach_iff x y).mp hxy, fun hEq => hne (Subtype.ext hEq), fun z hxz hzy => ?_⟩
    let z' : D.Active := ⟨z, x.property.trans hxz⟩
    rcases hmid z' ((D.active_reach_iff x z').mpr hxz) ((D.active_reach_iff z' y).mpr hzy) with
      hEq | hEq
    · exact Or.inl (congrArg Subtype.val hEq)
    · exact Or.inr (congrArg Subtype.val hEq)
  · rintro ⟨hxy, hne, hmid⟩
    refine ⟨(D.active_reach_iff x y).mpr hxy, fun hEq => hne (congrArg Subtype.val hEq),
      fun z hxz hzy => ?_⟩
    rcases hmid z.val ((D.active_reach_iff x z).mp hxz) ((D.active_reach_iff z y).mp hzy) with
      hEq | hEq
    · exact Or.inl (Subtype.ext hEq)
    · exact Or.inr (Subtype.ext hEq)

/-- A system satisfies the intrinsic order laws and weak local confluence iff it admits a full
presentation. -/
theorem laws_forkBounded_iff_full {S : Type u} (D : System S) :
    (D.Laws ∧ D.ForkBounded) ↔ ∃ (E : Type u) (P : Presentation D E), P.Full := by
  constructor
  · rintro ⟨h, hfb⟩
    exact (laws_directed_iff_full D).mp ⟨h, h.directed_iff_forkBounded.mpr hfb⟩
  · intro hfull
    rcases (laws_directed_iff_full D).mpr hfull with ⟨h, hdir⟩
    exact ⟨h, h.directed_iff_forkBounded.mp hdir⟩

/-- A system satisfies the intrinsic order laws and the strong one-step diamond property iff it
admits a full presentation. -/
theorem laws_diamond_iff_full {S : Type u} (D : System S) :
    (D.Laws ∧ D.Diamond) ↔ ∃ (E : Type u) (P : Presentation D E), P.Full := by
  constructor
  · rintro ⟨h, hd⟩
    exact (laws_directed_iff_full D).mp ⟨h, h.directed_iff_diamond.mpr hd⟩
  · intro hfull
    rcases (laws_directed_iff_full D).mpr hfull with ⟨h, hdir⟩
    exact ⟨h, h.directed_iff_diamond.mp hdir⟩

/-- Intrinsic presentation theorem applied to the reachable subsystem `D.active`. -/
theorem active_laws_iff_presentation {S : Type u} (D : System S) :
    D.active.Laws ↔ ∃ E : Type u, Nonempty (Presentation D.active E) :=
  laws_iff_presentation D.active

/-- Weak local confluence criterion for full representability of the reachable subsystem `D.active`. -/
theorem active_laws_forkBounded_iff_full {S : Type u} (D : System S) :
    (D.active.Laws ∧ D.active.ForkBounded) ↔ ∃ (E : Type u) (P : Presentation D.active E), P.Full :=
  laws_forkBounded_iff_full D.active

/-- Strong one-step diamond criterion for full representability of the reachable subsystem `D.active`. -/
theorem active_laws_diamond_iff_full {S : Type u} (D : System S) :
    (D.active.Laws ∧ D.active.Diamond) ↔ ∃ (E : Type u) (P : Presentation D.active E), P.Full :=
  laws_diamond_iff_full D.active

namespace Laws

/-- Under `D.Laws`, failure of full (conflict-free) representability is witnessed by a distinct
one-step fork whose targets admit no common reachable upper bound. -/
theorem not_full_iff_incompat_fork {S : Type u} {D : System S} (h : D.Laws) :
    ¬ (∃ (E : Type u) (P : Presentation D E), P.Full) ↔
      ∃ x y z, D.step x y ∧ D.step x z ∧ y ≠ z ∧ ¬ D.Bounded y z := by
  constructor
  · intro hnot
    apply Classical.byContradiction
    intro hno
    apply hnot
    refine (laws_forkBounded_iff_full D).mp ⟨h, fun {x y z} hxy hxz => ?_⟩
    apply Classical.byContradiction
    intro hnb
    have hne : y ≠ z := by
      intro hEq
      subst hEq
      exact hnb ⟨y, Reach.refl y, Reach.refl y⟩
    exact hno ⟨x, y, z, hxy, hxz, hne, hnb⟩
  · rintro ⟨x, y, z, hxy, hxz, _, hnb⟩ hfull
    exact hnb (((laws_forkBounded_iff_full D).mpr hfull).2 hxy hxz)

/-- Under `D.Laws`, failure of full representability is equivalently witnessed by a distinct
one-step fork with no one-step closing corner. -/
theorem not_full_iff_unclosed_fork {S : Type u} {D : System S} (h : D.Laws) :
    ¬ (∃ (E : Type u) (P : Presentation D E), P.Full) ↔
      ∃ x y z, D.step x y ∧ D.step x z ∧ y ≠ z ∧ ¬ ∃ u, D.step y u ∧ D.step z u := by
  rw [h.not_full_iff_incompat_fork]
  constructor
  · rintro ⟨x, y, z, hxy, hxz, hne, hnb⟩
    exact ⟨x, y, z, hxy, hxz, hne, fun hsq => hnb ((h.square_iff hxy hxz hne).mpr hsq)⟩
  · rintro ⟨x, y, z, hxy, hxz, hne, hnsq⟩
    exact ⟨x, y, z, hxy, hxz, hne, fun hb => hnsq ((h.square_iff hxy hxz hne).mp hb)⟩

end Laws

end Intrinsic.System
