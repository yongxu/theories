import Extension
import Reconstruction

set_option autoImplicit false

namespace Intrinsic.Extension

universe u v

variable {H : Type u}

/-- `z` is the least upper bound of `x` and `y` in the extension partial order `L.le`. -/
def Join (L : Extension H) (x y z : H) : Prop :=
  L.le x z ∧ L.le y z ∧ ∀ t, L.le x t → L.le y t → L.le z t

/-- Purely order-theoretic conditions on a rooted extension partial order `L`
    (finite past, joins of bounded pairs, and join-refinement), without fixing a step relation
    or presupposing event realizability. -/
structure Configurable (L : Extension H) : Prop where
  finite : L.FinitePast
  joins : ∀ {x y}, (∃ t, L.le x t ∧ L.le y t) → ∃ z, L.Join x y z
  refine : ∀ {x y z w}, L.Join x y z → L.le w z → ∃ a b, L.le a x ∧ L.le b y ∧ L.Join a b w

/-- For any generating relation `r` of `L`, order joins in `L.le` coincide with reachability joins
    in `System.mk L.root r`. -/
private theorem join_iff_sysJoin (L : Extension H) {r : H → H → Prop} (hr : L.Generates r)
    (x y z : H) : L.Join x y z ↔ (System.mk L.root r).Join x y z := by
  constructor
  · rintro ⟨hxz, hyz, hmin⟩
    exact ⟨(hr x z).mpr hxz, (hr y z).mpr hyz,
      fun t hxt hyt => (hr z t).mpr (hmin t ((hr x t).mp hxt) ((hr y t).mp hyt))⟩
  · rintro ⟨hxz, hyz, hmin⟩
    exact ⟨(hr x z).mp hxz, (hr y z).mp hyz,
      fun t hxt hyt => (hr z t).mp (hmin t ((hr x t).mpr hxt) ((hr y t).mpr hyt))⟩

/-- Any generating step relation whose transition system satisfies `System.Laws` forces `L`
    to be `Configurable` (deriving `L.FinitePast` from `Laws.past`). -/
private theorem configurable_of_laws (L : Extension H) {r : H → H → Prop}
    (hr : L.Generates r) (hlaws : (System.mk L.root r).Laws) : L.Configurable where
  finite y := (hlaws.past y).subset fun x hxy => (hr x y).mpr hxy
  joins := by
    rintro x y ⟨t, hxt, hyt⟩
    rcases hlaws.joins ⟨t, (hr x t).mpr hxt, (hr y t).mpr hyt⟩ with ⟨z, hj⟩
    exact ⟨z, (L.join_iff_sysJoin hr x y z).mpr hj⟩
  refine := by
    intro x y z w hj hwz
    rcases hlaws.refine ((L.join_iff_sysJoin hr x y z).mp hj) ((hr w z).mpr hwz) with
      ⟨a, b, hax, hby, habw⟩
    exact ⟨a, b, (hr a x).mp hax, (hr b y).mp hby, (L.join_iff_sysJoin hr a b w).mpr habw⟩

/-- For any rooted extension order `L` on `H : Type u`, `L.Configurable` is equivalent to
    discreteness (`L.Atom` generates `L.le`, preserving all reachability) together with
    `L.steps.Laws`. -/
theorem configurable_iff_laws (L : Extension H) : L.Configurable ↔ L.Discrete ∧ L.steps.Laws := by
  constructor
  · intro hc
    have hdisc : L.Discrete := L.finitePast_discrete hc.finite
    refine ⟨hdisc, ?_⟩
    exact
      { rooted := fun x => (hdisc L.root x).mpr (L.least x)
        antisymm := fun hxy hyx => L.antisymm ((hdisc _ _).mp hxy) ((hdisc _ _).mp hyx)
        joins := by
          rintro x y ⟨t, hxt, hyt⟩
          rcases hc.joins ⟨t, (hdisc x t).mp hxt, (hdisc y t).mp hyt⟩ with ⟨z, hj⟩
          exact ⟨z, (L.join_iff_sysJoin hdisc x y z).mp hj⟩
        refine := by
          intro x y z w hj hwz
          rcases hc.refine ((L.join_iff_sysJoin hdisc x y z).mpr hj) ((hdisc w z).mp hwz) with
            ⟨a, b, hax, hby, habw⟩
          exact ⟨a, b, (hdisc a x).mpr hax, (hdisc b y).mpr hby,
            (L.join_iff_sysJoin hdisc a b w).mp habw⟩
        atomic := fun hstep => (L.atom_iff_cover hdisc).mp hstep }
  · rintro ⟨hdisc, hlaws⟩
    exact L.configurable_of_laws hdisc hlaws

/-- Uniqueness of the generating step relation: for any `r` generating `L` and any event type
    `E : Type v`, if `System.mk L.root r` admits a finite-configuration presentation over `E`,
    then `r` must coincide pointwise with the intrinsic covering relation `L.Atom`. -/
theorem step_iff_atom_of_presentation (L : Extension H) {r : H → H → Prop}
    (hr : L.Generates r)
    (hp : ∃ E : Type v, Nonempty (System.Presentation (System.mk L.root r) E))
    (x y : H) : r x y ↔ L.Atom x y := by
  rcases hp with ⟨_, ⟨p⟩⟩
  exact ⟨fun hxy => (L.atom_iff_cover hr).mpr (p.laws.atomic hxy),
         fun hatom => ((L.atom_iff_cover hr).mp hatom).step⟩

/-- Step-free characterization of event representability: `L` satisfies the order conditions
    `L.Configurable` iff there exist some generating relation `r` of `L` and some event type
    `E : Type u` such that `System.mk L.root r` admits a finite-configuration presentation over `E`. -/
theorem configurable_iff_exists (L : Extension H) :
    L.Configurable ↔
      ∃ r, L.Generates r ∧ ∃ E : Type u, Nonempty (System.Presentation (System.mk L.root r) E) := by
  constructor
  · intro hc
    rcases L.configurable_iff_laws.mp hc with ⟨hdisc, hlaws⟩
    exact ⟨L.Atom, hdisc, (System.laws_iff_presentation L.steps).mp hlaws⟩
  · rintro ⟨_, hr, _, ⟨p⟩⟩
    exact L.configurable_of_laws hr p.laws

end Intrinsic.Extension
