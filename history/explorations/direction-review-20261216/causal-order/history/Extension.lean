import OrderBasis

set_option autoImplicit false

namespace Intrinsic

universe u

/-- A rooted partial order of history extension, without presupposing one-step transitions,
    linearity, tree structure, or any finiteness condition. -/
structure Extension (H : Type u) where
  root : H
  le : H → H → Prop
  refl : ∀ x, le x x
  trans : ∀ {x y z}, le x y → le y z → le x z
  antisymm : ∀ {x y}, le x y → le y x → x = y
  least : ∀ x, le root x

namespace Extension

variable {H : Type u} (L : Extension H)

/-- Immediate covering extension in `L`: `x < y` with no strict intermediate history. -/
def Atom (x y : H) : Prop := L.le x y ∧ x ≠ y ∧ ∀ z, L.le x z → L.le z y → z = x ∨ z = y

/-- One-step transition system whose steps are the covering extensions `L.Atom`. -/
def steps : System H := ⟨L.root, L.Atom⟩

/-- A binary relation `r` generates `L` iff finite reachability under `r` agrees with `L.le`
    for all pairs `(x, y)`. -/
def Generates (r : H → H → Prop) : Prop := ∀ x y, (System.mk L.root r).Reach x y ↔ L.le x y

/-- `L` is discrete iff its covering relation `L.Atom` generates `L.le`. -/
def Discrete : Prop := L.Generates L.Atom

/-- Every history `y` has finitely many predecessors under `L.le` (no global finiteness assumed). -/
def FinitePast : Prop := ∀ y, FinitePred (fun x => L.le x y)

/-- Strict history extension `L.le x y ∧ x ≠ y`. -/
def strictLe (x y : H) : Prop := L.le x y ∧ x ≠ y

/-- Relation `r` with the single ordered edge `(a, b)` removed. -/
def erase (r : H → H → Prop) (a b : H) : H → H → Prop :=
  fun u v => r u v ∧ ¬ (u = a ∧ v = b)

/-- `r` is minimal among generating relations of `L` under pointwise inclusion. -/
def MinimalGenerator (r : H → H → Prop) : Prop :=
  L.Generates r ∧ ∀ r', L.Generates r' → (∀ x y, r' x y → r x y) → ∀ x y, r x y → r' x y

/-- `r` is least among generating relations of `L` under pointwise inclusion. -/
def LeastGenerator (r : H → H → Prop) : Prop :=
  L.Generates r ∧ ∀ r', L.Generates r' → ∀ x y, r x y → r' x y

/-- `r` is a strict (irreflexive) generating relation of `L`. -/
def StrictGenerates (r : H → H → Prop) : Prop :=
  L.Generates r ∧ ∀ x, ¬ r x x

/-- Strict extension is transitive by transitivity and antisymmetry of `L.le`. -/
theorem strictTrans {a b c : H} (hab : L.strictLe a b) (hbc : L.strictLe b c) :
    L.strictLe a c :=
  ⟨L.trans hab.1 hbc.1, fun hac => by cases hac; exact hab.2 (L.antisymm hab.1 hbc.1)⟩

/-- Monotonicity of finite reachability in the step relation. -/
theorem reach_mono {r₁ r₂ : H → H → Prop} (hsub : ∀ u v, r₁ u v → r₂ u v)
    {x y : H} (h : (System.mk L.root r₁).Reach x y) : (System.mk L.root r₂).Reach x y := by
  induction h with
  | refl => exact System.Reach.refl _
  | tail _ hstep ih => exact System.Reach.tail ih (hsub _ _ hstep)

/-- Pointwise-equivalent relations generate `L` simultaneously. -/
theorem generates_congr {r₁ r₂ : H → H → Prop} (heq : ∀ x y, r₁ x y ↔ r₂ x y) :
    L.Generates r₁ ↔ L.Generates r₂ := by
  constructor
  · intro h x y
    exact ⟨fun hr => (h x y).mp (L.reach_mono (fun _ _ huv => (heq _ _).mpr huv) hr),
           fun hle => L.reach_mono (fun _ _ huv => (heq _ _).mp huv) ((h x y).mpr hle)⟩
  · intro h x y
    exact ⟨fun hr => (h x y).mp (L.reach_mono (fun _ _ huv => (heq _ _).mp huv) hr),
           fun hle => L.reach_mono (fun _ _ huv => (heq _ _).mpr huv) ((h x y).mpr hle)⟩

/-- The full extension order `L.le` always generates `L`. -/
theorem generates_le : L.Generates L.le := by
  intro x y
  constructor
  · intro h
    induction h with
    | refl => exact L.refl _
    | tail _ hstep ih => exact L.trans ih hstep
  · exact fun h => System.Reach.ofStep h

/-- Every finite chain of atoms respects `L.le`, without assuming `L.Discrete`. -/
theorem steps_reach_le {x y : H} (h : L.steps.Reach x y) : L.le x y := by
  induction h with
  | refl => exact L.refl _
  | tail _ hatom ih => exact L.trans ih hatom.1

/-- `L.Discrete` is equivalent to every extension decomposing into finitely many atoms. -/
theorem discrete_iff_le_reach : L.Discrete ↔ ∀ x y, L.le x y → L.steps.Reach x y := by
  constructor
  · intro h x y hxy
    exact (h x y).mpr hxy
  · intro h x y
    exact ⟨L.steps_reach_le, h x y⟩

/-- Every step of a generating relation lies in `L.le`. -/
theorem step_le_of_generates {r : H → H → Prop} (hr : L.Generates r) {x y : H} (h : r x y) :
    L.le x y :=
  (hr x y).mp (System.Reach.ofStep h)

/-- For any generating relation `r`, order-theoretic `L.Atom` coincides with `System.Cover`. -/
theorem atom_iff_cover {r : H → H → Prop} (hr : L.Generates r) {x y : H} :
    L.Atom x y ↔ (System.mk L.root r).Cover x y := by
  constructor
  · rintro ⟨hxy, hne, hmid⟩
    exact ⟨(hr x y).mpr hxy, hne, fun z hxz hzy => hmid z ((hr x z).mp hxz) ((hr z y).mp hzy)⟩
  · rintro ⟨hxy, hne, hmid⟩
    exact ⟨(hr x y).mp hxy, hne, fun z hxz hzy => hmid z ((hr x z).mpr hxz) ((hr z y).mpr hzy)⟩

/-- Every generating relation of `L` must contain every covering extension `L.Atom`. -/
theorem atom_subset_of_generates {r : H → H → Prop} (hr : L.Generates r) {x y : H}
    (h : L.Atom x y) : r x y :=
  ((L.atom_iff_cover hr).mp h).step

/-- Any `r`-path ending at or below `z` with `z < b` cannot traverse `(a, b)`, by antisymmetry. -/
private theorem reach_erase_of_le_right {r : H → H → Prop} (hr : L.Generates r)
    {a b z : H} (hzb : L.le z b) (hzbNe : z ≠ b)
    {u v : H} (huv : (System.mk L.root r).Reach u v) :
    L.le v z → (System.mk L.root (erase r a b)).Reach u v := by
  induction huv with
  | refl =>
    intro _
    exact System.Reach.refl _
  | tail _ hstep ih =>
    intro hvz
    refine System.Reach.tail (ih (L.trans (L.step_le_of_generates hr hstep) hvz)) ⟨hstep, ?_⟩
    rintro ⟨rfl, rfl⟩
    exact hzbNe (L.antisymm hzb hvz)

/-- Any `r`-path starting at or above `z` with `a < z` cannot traverse `(a, b)`, by antisymmetry. -/
private theorem reach_erase_of_le_left {r : H → H → Prop} (hr : L.Generates r)
    {a b z : H} (haz : L.le a z) (hzaNe : z ≠ a)
    {u v : H} (hzu : L.le z u) (huv : (System.mk L.root r).Reach u v) :
    (System.mk L.root (erase r a b)).Reach u v := by
  induction huv with
  | refl => exact System.Reach.refl _
  | tail huw hstep ih =>
    have hzw : L.le z _ := L.trans hzu ((hr _ _).mp huw)
    refine System.Reach.tail ih ⟨hstep, ?_⟩
    rintro ⟨rfl, rfl⟩
    exact hzaNe (L.antisymm hzw haz)

/-- Deleting any single non-covering pair `(a, b)` (including any self-loop `a = b`)
    from a generating relation `r` preserves finite reachability and hence generation. -/
theorem generates_erase {r : H → H → Prop} (hr : L.Generates r) {a b : H}
    (hnot : ¬ L.Atom a b) : L.Generates (erase r a b) := by
  have hstepReach : ∀ {u v : H}, r u v → (System.mk L.root (erase r a b)).Reach u v := by
    intro u v hstep
    by_cases heq : u = a ∧ v = b
    · rcases heq with ⟨hu, hv⟩
      subst u
      subst v
      by_cases hloop : a = b
      · cases hloop
        exact System.Reach.refl a
      · have hab : L.le a b := L.step_le_of_generates hr hstep
        have hmid : ∃ z, L.le a z ∧ L.le z b ∧ z ≠ a ∧ z ≠ b := by
          apply Classical.byContradiction
          intro hnone
          apply hnot
          refine ⟨hab, hloop, fun z haz hzb => ?_⟩
          apply Classical.byContradiction
          intro hneither
          exact hnone ⟨z, haz, hzb, fun hza => hneither (Or.inl hza),
            fun hzbEq => hneither (Or.inr hzbEq)⟩
        rcases hmid with ⟨z, haz, hzb, hzaNe, hzbNe⟩
        have h1 : (System.mk L.root (erase r a b)).Reach a z :=
          L.reach_erase_of_le_right hr hzb hzbNe ((hr a z).mpr haz) (L.refl z)
        have h2 : (System.mk L.root (erase r a b)).Reach z b :=
          L.reach_erase_of_le_left hr haz hzaNe (L.refl z) ((hr z b).mpr hzb)
        exact h1.trans h2
    · exact System.Reach.ofStep ⟨hstep, heq⟩
  intro x y
  constructor
  · intro h
    exact (hr x y).mp (L.reach_mono (fun _ _ huv => huv.1) h)
  · intro hxy
    have hreach : (System.mk L.root r).Reach x y := (hr x y).mpr hxy
    clear hxy
    induction hreach with
    | refl => exact System.Reach.refl _
    | tail _ hstep ih => exact ih.trans (hstepReach hstep)

/-- In any generating relation `r`, an edge `(x, y)` is irremovable (deleting it breaks
    generation) iff `L.Atom x y`. -/
theorem atom_iff_not_generates_erase {r : H → H → Prop} (hr : L.Generates r) (x y : H) :
    L.Atom x y ↔ ¬ L.Generates (erase r x y) := by
  constructor
  · intro hatom hgen
    exact (L.atom_subset_of_generates hgen hatom).2 ⟨rfl, rfl⟩
  · intro hnotgen
    apply Classical.byContradiction
    intro hnotatom
    exact hnotgen (L.generates_erase hr hnotatom)

/-- `L.Atom` is the exact intersection of all generating relations of `L`
    (holding unconditionally, since any non-atom can be deleted from `L.le`). -/
theorem atom_iff_forall_generates (x y : H) :
    L.Atom x y ↔ ∀ r, L.Generates r → r x y := by
  constructor
  · intro hatom r hr
    exact L.atom_subset_of_generates hr hatom
  · intro hall
    apply Classical.byContradiction
    intro hnot
    exact (hall (erase L.le x y) (L.generates_erase L.generates_le hnot)).2 ⟨rfl, rfl⟩

/-- `r` is an inclusion-minimal generating relation iff `L.Discrete` holds and `r` agrees
    pointwise with `L.Atom`. Hence, whenever a minimal generator exists, `L.Atom` is the unique one. -/
theorem minimalGenerator_iff_atom (r : H → H → Prop) :
    L.MinimalGenerator r ↔ L.Discrete ∧ ∀ x y, r x y ↔ L.Atom x y := by
  constructor
  · rintro ⟨hr, hmin⟩
    have heq : ∀ x y, r x y ↔ L.Atom x y := by
      intro x y
      constructor
      · intro hxy
        apply Classical.byContradiction
        intro hnot
        exact (hmin (erase r x y) (L.generates_erase hr hnot)
          (fun _ _ huv => huv.1) x y hxy).2 ⟨rfl, rfl⟩
      · exact L.atom_subset_of_generates hr
    exact ⟨(L.generates_congr heq).mp hr, heq⟩
  · rintro ⟨hdisc, heq⟩
    refine ⟨(L.generates_congr heq).mpr hdisc, fun r' hr' _ x y hxy => ?_⟩
    exact L.atom_subset_of_generates hr' ((heq x y).mp hxy)

/-- `r` is an inclusion-least generating relation iff `L.Discrete` holds and `r` agrees
    pointwise with `L.Atom`. -/
theorem leastGenerator_iff_atom (r : H → H → Prop) :
    L.LeastGenerator r ↔ L.Discrete ∧ ∀ x y, r x y ↔ L.Atom x y := by
  constructor
  · rintro ⟨hr, hleast⟩
    exact (L.minimalGenerator_iff_atom r).mp ⟨hr, fun r' hr' _ => hleast r' hr'⟩
  · rintro ⟨hdisc, heq⟩
    refine ⟨(L.generates_congr heq).mpr hdisc, fun r' hr' x y hxy => ?_⟩
    exact L.atom_subset_of_generates hr' ((heq x y).mp hxy)

/-- Inclusion-minimal and inclusion-least generating relations coincide. -/
theorem minimalGenerator_iff_leastGenerator (r : H → H → Prop) :
    L.MinimalGenerator r ↔ L.LeastGenerator r :=
  (L.minimalGenerator_iff_atom r).trans (L.leastGenerator_iff_atom r).symm

/-- Existence of an inclusion-minimal generating relation is equivalent to `L.Discrete`. -/
theorem exists_minimalGenerator_iff_discrete :
    (∃ r, L.MinimalGenerator r) ↔ L.Discrete := by
  constructor
  · rintro ⟨r, hr⟩
    exact ((L.minimalGenerator_iff_atom r).mp hr).1
  · intro hdisc
    exact ⟨L.Atom, (L.minimalGenerator_iff_atom L.Atom).mpr ⟨hdisc, fun _ _ => Iff.rfl⟩⟩

/-- The strict extension relation `L.strictLe` always strictly generates `L`. -/
theorem strictGenerates_strictLe : L.StrictGenerates L.strictLe := by
  refine ⟨fun x y => ?_, fun _ h => h.2 rfl⟩
  constructor
  · intro h
    induction h with
    | refl => exact L.refl _
    | tail _ hstep ih => exact L.trans ih hstep.1
  · intro hxy
    by_cases heq : x = y
    · cases heq
      exact System.Reach.refl x
    · exact System.Reach.ofStep ⟨hxy, heq⟩

/-- Strict (irreflexive) generating relations are unique iff every strict extension is already an atom. -/
theorem strictGenerates_unique_iff_strict_atom :
    (∀ r₁ r₂, L.StrictGenerates r₁ → L.StrictGenerates r₂ → ∀ x y, r₁ x y ↔ r₂ x y) ↔
      ∀ x y, L.le x y → x ≠ y → L.Atom x y := by
  constructor
  · intro huniq x y hxy hne
    apply Classical.byContradiction
    intro hnot
    have hr₂ : L.StrictGenerates (erase L.strictLe x y) :=
      ⟨L.generates_erase L.strictGenerates_strictLe.1 hnot, fun _ hu => hu.1.2 rfl⟩
    have hmem : erase L.strictLe x y x y :=
      (huniq L.strictLe (erase L.strictLe x y) L.strictGenerates_strictLe hr₂ x y).mp ⟨hxy, hne⟩
    exact hmem.2 ⟨rfl, rfl⟩
  · intro hall r₁ r₂ hr₁ hr₂ x y
    have hchar : ∀ {r}, L.StrictGenerates r → ∀ u v, r u v ↔ L.Atom u v := fun hr u v =>
      ⟨fun huv => hall u v (L.step_le_of_generates hr.1 huv)
          (fun hEq => by cases hEq; exact hr.2 u huv),
       L.atom_subset_of_generates hr.1⟩
    exact (hchar hr₁ x y).trans (hchar hr₂ x y).symm

/-- Every strict extension is an atom iff `L` has no strict two-step chain `x < y < z`. -/
theorem strict_atom_iff_no_two_step :
    (∀ x y, L.le x y → x ≠ y → L.Atom x y) ↔ ∀ x y z, L.le x y → L.le y z → x = y ∨ y = z := by
  constructor
  · intro hall x y z hxy hyz
    by_cases h1 : x = y
    · exact Or.inl h1
    · by_cases h2 : y = z
      · exact Or.inr h2
      · have hxzNe : x ≠ z := fun hEq => by cases hEq; exact h1 (L.antisymm hxy hyz)
        rcases (hall x z (L.trans hxy hyz) hxzNe).2.2 y hxy hyz with hEq | hEq
        · exact absurd hEq.symm h1
        · exact absurd hEq h2
  · intro hno x y hxy hne
    refine ⟨hxy, hne, fun z hxz hzy => ?_⟩
    rcases hno x z y hxz hzy with hEq | hEq
    · exact Or.inl hEq.symm
    · exact Or.inr hEq

/-- Having no strict two-step chain is equivalent to height at most 1 (every strict extension
    starts at `L.root`). -/
theorem no_two_step_iff_root_or_eq :
    (∀ x y z, L.le x y → L.le y z → x = y ∨ y = z) ↔ ∀ x y, L.le x y → x = L.root ∨ x = y := by
  constructor
  · intro hno x y hxy
    rcases hno L.root x y (L.least x) hxy with hEq | hEq
    · exact Or.inl hEq.symm
    · exact Or.inr hEq
  · intro hflat x y z hxy hyz
    rcases hflat y z hyz with rfl | hEq
    · exact Or.inl (L.antisymm hxy (L.least x))
    · exact Or.inr hEq

/-- Exact characterization of uniqueness of strict generating relations: `L` has height at most 1. -/
theorem strictGenerates_unique_iff_root_or_eq :
    (∀ r₁ r₂, L.StrictGenerates r₁ → L.StrictGenerates r₂ → ∀ x y, r₁ x y ↔ r₂ x y) ↔
      ∀ x y, L.le x y → x = L.root ∨ x = y :=
  L.strictGenerates_unique_iff_strict_atom.trans
    (L.strict_atom_iff_no_two_step.trans L.no_two_step_iff_root_or_eq)

/-- Finite past suffices for `L.Atom` to generate `L.le`, without assuming global finiteness. -/
theorem finitePast_discrete (hf : L.FinitePast) : L.Discrete := by
  refine L.discrete_iff_le_reach.mpr fun x y hxy => ?_
  apply Classical.byContradiction
  intro hnot
  have hfinBad : FinitePred (fun z => L.le x z ∧ L.le z y ∧ ¬ L.steps.Reach x z) :=
    (hf y).subset fun _ hz => hz.2.1
  rcases hfinBad.exists_minimal L.strictLe ⟨y, hxy, L.refl y, hnot⟩
      (fun _ h => h.2 rfl) (fun hab hbc => L.strictTrans hab hbc) with
    ⟨m, ⟨hxm, hmy, hmNot⟩, hmMin⟩
  have hfinPred : FinitePred (fun t => L.le x t ∧ L.le t m ∧ t ≠ m) :=
    (hf m).subset fun _ ht => ht.2.1
  have hxmNe : x ≠ m := fun hEq => by cases hEq; exact hmNot (System.Reach.refl x)
  rcases hfinPred.exists_maximal L.strictLe ⟨x, L.refl x, hxm, hxmNe⟩
      (fun _ h => h.2 rfl) (fun hab hbc => L.strictTrans hab hbc) with
    ⟨w, ⟨hxw, hwm, hwmNe⟩, hwMax⟩
  have hreachW : L.steps.Reach x w :=
    Classical.byContradiction fun hwNot =>
      hmMin w ⟨hxw, L.trans hwm hmy, hwNot⟩ ⟨hwm, hwmNe⟩
  have hatom : L.Atom w m := by
    refine ⟨hwm, hwmNe, fun z hwz hzm => ?_⟩
    by_cases hzmEq : z = m
    · exact Or.inr hzmEq
    · refine Or.inl (Classical.byContradiction fun hzwNe => ?_)
      exact hwMax z ⟨L.trans hxw hwz, hzm, hzmEq⟩ ⟨hwz, fun hEq => hzwNe hEq.symm⟩
  exact hmNot (System.Reach.tail hreachW hatom)

end Extension

end Intrinsic
