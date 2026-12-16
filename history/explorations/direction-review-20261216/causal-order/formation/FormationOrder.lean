import Resumption
import LocalOrder

/-!
# FormationOrder: Rooted Acyclic Reachability of Effective Formation Classes

This module connects the question-free formation inquiry `inquiry L A` on feasible
histories `Made L` to the rooted-DAG realizability criterion of `LocalOrder`.

Note the distinction between two structures:
- Inside a single well-founded tree `Tree P`, combinatorial formation dependency
  connects a composite node to its immediate port inputs and down to zero-input
  `Seed` trees.
- On the quotient `((inquiry L A).withClosure (fun _ => True)).State`, a transition
  system `D` is a reachability graph on effective `SameWith L A`-classes under
  `A`-ready single-hole path resumptions (`Extends L A`).

This characterizes when effective continuation reachability admits a rooted acyclic
realization, without assuming finite ports, a unique seed, a distinguished world-root
baked into `Tree P`, or making claims about physical causality.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

/-- A zero-input (spontaneous) formation tree whose root constructor has an empty port type. -/
def Seed {S : Type u} (P : S → Type u) (t : Tree P) : Prop :=
  ∃ (a : S) (f : P a → Tree P), (P a → False) ∧ t = .node a f

section

variable {S : Type u} {P : S → Type u}

/-- `x` extends to `y`'s `SameWith L A`-class along some `A`-ready path context. -/
def Extends (L A : Tree P → Prop) (x y : Made L) : Prop :=
  ∃ c, Uses A c ∧ ∃ z : Made L, plug c x.val = z.val ∧ SameWith L A y.val z.val

theorem extends_refl {L A : Tree P → Prop} (x : Made L) : Extends L A x x :=
  ⟨[], uses_nil A, x, rfl, (sameWith_eqv L A).refl x.val⟩

theorem extends_trans {L A : Tree P → Prop} {x y z : Made L}
    (hxy : Extends L A x y) (hyz : Extends L A y z) : Extends L A x z := by
  rcases hxy with ⟨b, hb, u, hbu, hyu⟩
  rcases hyz with ⟨c, hc, v, hcv, hzv⟩
  have hcu : SameWith L A v.val (plug c u.val) := by
    rw [← hcv]
    exact sameWith_plug hyu hc
  have hlive : L (plug (b ++ c) x.val) := by
    rw [plug_append, hbu]
    exact (sameWith_now hcu).mp v.property
  refine ⟨b ++ c, uses_append.mpr ⟨hb, hc⟩, ⟨plug (b ++ c) x.val, hlive⟩, rfl, ?_⟩
  change SameWith L A z.val (plug (b ++ c) x.val)
  rw [plug_append, hbu]
  exact (sameWith_eqv L A).trans hzv hcu

/-- Under `Hereditary L`, `Extends L A x y` coincides with deriving `y`'s effective class
from `x` in `inquiry L A`. -/
theorem extends_iff_derives {L A : Tree P → Prop} (hL : Hereditary L) (x y : Made L) :
    Extends L A x y ↔ (inquiry L A).Derives (fun _ => True) ((inquiry L A).Same y) x := by
  rw [derives_iff_plug hL ((inquiry L A).generated_class y) x]
  constructor
  · rintro ⟨c, hc, z, hplug, hsame⟩
    exact ⟨c, hc, z, hplug, (same_iff_sameWith hL y z).mpr hsame⟩
  · rintro ⟨c, hc, z, hplug, hsame⟩
    exact ⟨c, hc, z, hplug, (same_iff_sameWith hL y z).mp hsame⟩

/-- Under `Hereditary L`, `Extends L A x y` is equivalent to implication across all
`(inquiry L A)`-generated cuts. -/
theorem extends_iff_cuts {L A : Tree P → Prop} (hL : Hereditary L) (x y : Made L) :
    Extends L A x y ↔
      ∀ K, (inquiry L A).Cut (fun _ => True) K → K y → K x :=
  (extends_iff_derives hL x y).trans ((inquiry L A).derives_class_iff (fun _ => True) x y)

/-- Under `Hereditary L`, `ReachLaw` for the closure of `inquiry L A` from `o` holds iff
`o` extends to every feasible history and mutual extension collapses to `SameWith L A`. -/
theorem reachLaw_iff_extends {L A : Tree P → Prop} (hL : Hereditary L) (o : Made L) :
    ReachLaw (((inquiry L A).withClosure (fun _ => True)).state o)
      (((inquiry L A).withClosure (fun _ => True)).reduced.pre none) ↔
      (∀ y, Extends L A o y) ∧
      (∀ x y, Extends L A x y → Extends L A y x → SameWith L A x.val y.val) := by
  rw [(inquiry L A).reachLaw_derived_iff (fun _ => True) o]
  constructor
  · rintro ⟨_, hroot, hsep⟩
    refine ⟨fun y => (extends_iff_cuts hL o y).mpr fun K hK hKy => hroot K hK ⟨y, hKy⟩,
      fun x y hxy hyx => (same_iff_sameWith hL x y).mp (hsep x y fun K hK =>
        ⟨(extends_iff_cuts hL y x).mp hyx K hK, (extends_iff_cuts hL x y).mp hxy K hK⟩)⟩
  · rintro ⟨hroot, hanti⟩
    refine ⟨inquiry_singleTarget L A,
      fun K hK hex => let ⟨y, hKy⟩ := hex; (extends_iff_cuts hL o y).mp (hroot y) K hK hKy,
      fun x y hcut => (same_iff_sameWith hL x y).mpr (hanti x y
        ((extends_iff_cuts hL x y).mpr fun K hK hKy => (hcut K hK).mpr hKy)
        ((extends_iff_cuts hL y x).mpr fun K hK hKx => (hcut K hK).mp hKx))⟩

/-- Under `Hereditary L`, the derived reachability of `inquiry L A` from `o` is realized by
a rooted acyclic transition system on effective classes iff `o` extends to every feasible
history and mutual extension collapses to `SameWith L A`. -/
theorem realizes_dag_iff_extends {L A : Tree P → Prop} (hL : Hereditary L) (o : Made L) :
    (∃ D : System ((inquiry L A).withClosure (fun _ => True)).State,
      ((inquiry L A).withClosure (fun _ => True)).Realizes o none D ∧
      (∀ s, D.Reach D.root s) ∧
      (∀ ⦃s t⦄, D.step s t → ¬ D.Reach t s)) ↔
      (∀ y, Extends L A o y) ∧
      (∀ x y, Extends L A x y → Extends L A y x → SameWith L A x.val y.val) :=
  (((inquiry L A).withClosure (fun _ => True)).realizes_dag_iff o none).trans
    (reachLaw_iff_extends hL o)

/-- Under `Hereditary L`, every `L`-feasible tree is reached from some `L`-feasible
zero-input `Seed` along a path of `L`-ready frames (no finite-port or unique-seed assumption). -/
theorem exists_seed_plug {L : Tree P → Prop} (hL : Hereditary L) :
    ∀ t : Tree P, L t →
      ∃ s : Tree P, L s ∧ Seed P s ∧ ∃ c : List (Frame P), Uses L c ∧ plug c s = t := by
  intro t
  induction t with
  | node a f ih =>
    intro ht
    by_cases hne : Nonempty (P a)
    · rcases hne with ⟨i⟩
      rcases ih i (hL ht i) with ⟨s, hs, hseed, c, hc, hplug⟩
      let e : Frame P := ⟨a, i, f⟩
      have hput : e.put (f i) = .node a f := by
        change Tree.node a (replace f i (f i)) = Tree.node a f
        apply congrArg (Tree.node a)
        funext j
        by_cases hj : j = i
        · rw [hj]
          exact replace_self f i (f i)
        · exact replace_other f (f i) hj
      have hready : Ready L e := fun j _ => hL ht j
      refine ⟨s, hs, hseed, c ++ [e],
        uses_append.mpr ⟨hc, uses_cons.mpr ⟨hready, uses_nil L⟩⟩, ?_⟩
      rw [plug_append, hplug]
      exact hput
    · exact ⟨.node a f, ht, ⟨a, f, fun i => hne ⟨i⟩, rfl⟩, [], uses_nil L, rfl⟩

/-- Every `L`-feasible history extends some `L`-feasible zero-input seed under `Extends L L`. -/
theorem exists_seed_extends {L : Tree P → Prop} (hL : Hereditary L) (y : Made L) :
    ∃ s : Made L, Seed P s.val ∧ Extends L L s y := by
  rcases exists_seed_plug hL y.val y.property with ⟨s, hs, hseed, c, hc, hplug⟩
  exact ⟨⟨s, hs⟩, hseed, c, hc, y, hplug, (sameWith_eqv L L).refl y.val⟩

/-- For `A = L` under `Hereditary L`, rootedness from `o` across all feasible histories
reduces to checking only feasible zero-input seeds, without baking a global root into `Tree P`
or assuming finite ports or a unique seed. -/
theorem forall_extends_self_iff_seeds {L : Tree P → Prop} (hL : Hereditary L) (o : Made L) :
    (∀ y, Extends L L o y) ↔ (∀ y : Made L, Seed P y.val → Extends L L o y) := by
  constructor
  · intro hall y _
    exact hall y
  · intro hseeds y
    rcases exists_seed_extends hL y with ⟨s, hseed, hsy⟩
    exact extends_trans (hseeds s hseed) hsy

/-- Rooted-DAG criterion for `A = L` under `Hereditary L`: effective-class reachability from
`o` is realized by a rooted acyclic transition system iff `o` extends to every feasible
zero-input seed and mutual extension collapses to contextual equivalence `Equiv L`. -/
theorem realizes_dag_self_iff {L : Tree P → Prop} (hL : Hereditary L) (o : Made L) :
    (∃ D : System ((inquiry L L).withClosure (fun _ => True)).State,
      ((inquiry L L).withClosure (fun _ => True)).Realizes o none D ∧
      (∀ s, D.Reach D.root s) ∧
      (∀ ⦃s t⦄, D.step s t → ¬ D.Reach t s)) ↔
      (∀ y : Made L, Seed P y.val → Extends L L o y) ∧
      (∀ x y, Extends L L x y → Extends L L y x → Equiv L x.val y.val) := by
  rw [realizes_dag_iff_extends (A := L) hL o, forall_extends_self_iff_seeds hL o]
  constructor
  · rintro ⟨hroot, hanti⟩
    exact ⟨hroot, fun x y hxy hyx => (sameWith_self_iff_equiv hL x.val y.val).mp (hanti x y hxy hyx)⟩
  · rintro ⟨hroot, hanti⟩
    exact ⟨hroot, fun x y hxy hyx => (sameWith_self_iff_equiv hL x.val y.val).mpr (hanti x y hxy hyx)⟩

end

end Intrinsic.Formation
