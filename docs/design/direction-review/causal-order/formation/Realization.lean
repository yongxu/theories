import Substitution

/-!
# Realization: Intrinsic Quotient Laws and Exact Boundary

Given only which formation trees are possible (`L : Tree P → Prop`), without presupposing
observers, queries, success labels, or rewards, this module proves:
1. Determinate soundness (`equiv_possible_of_same_value`) via pointwise `Builds` congruence.
2. The canonical quotient law `quotientLaw L` on `Class L := Quotient (equivSetoid L)`.
3. Exact boundary (`compositional_iff_exists_exact_realization`) and finite-port corollary.
4. Universal coarseness (`exists_unique_factor_to_class`, `factor_preserves_law`) on
   reachable values `{ v : V // ∃ t, Builds R t v }`.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

section

variable {S : Type u} {P : S → Type u} {V : Type u}

/-- Contextual equivalence depends only on the extension of the feasibility predicate. -/
theorem equiv_congr {L₁ L₂ : Tree P → Prop} (h : ∀ t, L₁ t ↔ L₂ t) {x y : Tree P} :
    Equiv L₁ x y ↔ Equiv L₂ x y :=
  ⟨fun hxy c => (h (plug c x)).symm.trans ((hxy c).trans (h (plug c y))),
   fun hxy c => (h (plug c x)).trans ((hxy c).trans (h (plug c y)).symm)⟩

/-- For any law `R`, children with identical built-value sets yield nodes with
identical built-value sets. -/
theorem builds_node_congr {R : Law P V} {a : S} {f f' : P a → Tree P}
    (h : ∀ i w, Builds R (f i) w ↔ Builds R (f' i) w) (v : V) :
    Builds R (.node a f) v ↔ Builds R (.node a f') v := by
  simp only [builds_node]
  constructor
  · intro ⟨g, hR, hkids⟩
    exact ⟨g, hR, fun i => (h i (g i)).mp (hkids i)⟩
  · intro ⟨g, hR, hkids⟩
    exact ⟨g, hR, fun i => (h i (g i)).mpr (hkids i)⟩

/-- Single-frame substitution preserves pointwise `Builds` agreement for any law `R`. -/
theorem builds_put_congr {R : Law P V} {t u : Tree P}
    (h : ∀ w, Builds R t w ↔ Builds R u w) (e : Frame P) (v : V) :
    Builds R (e.put t) v ↔ Builds R (e.put u) v := by
  unfold Frame.put
  refine builds_node_congr (fun i w => ?_) v
  by_cases hi : i = e.port
  · rw [hi, replace_self, replace_self]
    exact h w
  · have hEq : replace e.rest e.port t i = replace e.rest e.port u i :=
      (replace_other e.rest t hi).trans (replace_other e.rest u hi).symm
    exact ⟨fun hb => hEq ▸ hb, fun hb => hEq.symm ▸ hb⟩

/-- Path-context substitution preserves pointwise `Builds` agreement for any law `R`. -/
theorem builds_plug_congr {R : Law P V} {t u : Tree P}
    (h : ∀ w, Builds R t w ↔ Builds R u w) (c : List (Frame P)) (v : V) :
    Builds R (plug c t) v ↔ Builds R (plug c u) v := by
  induction c generalizing t u with
  | nil => exact h v
  | cons e c ih => exact ih (builds_put_congr h e)

/-- Trees with identical built-value sets under `R` are contextually equivalent
for `Possible R`. -/
theorem equiv_possible_of_builds_iff {R : Law P V} {t u : Tree P}
    (h : ∀ w, Builds R t w ↔ Builds R u w) :
    Equiv (Possible R) t u := by
  intro c
  constructor
  · intro ⟨v, hv⟩
    exact ⟨v, (builds_plug_congr h c v).mp hv⟩
  · intro ⟨v, hv⟩
    exact ⟨v, (builds_plug_congr h c v).mpr hv⟩

/-- Under a determinate law `R`, two trees that build the same value have the exact
same built-value set. -/
theorem builds_iff_of_same_value {R : Law P V} (hR : Determinate R) {t u : Tree P} {v : V}
    (ht : Builds R t v) (hu : Builds R u v) (w : V) :
    Builds R t w ↔ Builds R u w :=
  ⟨fun htw => by rw [← builds_unique hR ht htw]; exact hu,
   fun huw => by rw [← builds_unique hR hu huw]; exact ht⟩

/-- Under any determinate law `R` (not required to be total), if two trees build
the same value `v`, they are contextually equivalent for `Possible R`. -/
theorem equiv_possible_of_same_value {R : Law P V} (hR : Determinate R) {t u : Tree P} {v : V}
    (ht : Builds R t v) (hu : Builds R u v) :
    Equiv (Possible R) t u :=
  equiv_possible_of_builds_iff (builds_iff_of_same_value hR ht hu)

end

section

variable {S : Type u} {P : S → Type u}

/-- Setoid induced by contextual equivalence `Equiv L` on all formation trees. -/
def equivSetoid (L : Tree P → Prop) : Setoid (Tree P) where
  r := Equiv L
  iseqv := equiv_eqv L

/-- Contextual equivalence classes of formation trees under `L`. -/
def Class (L : Tree P → Prop) : Type u :=
  Quotient (equivSetoid L)

/-- Canonical projection of a formation tree to its `Equiv L`-class. -/
def classOf (L : Tree P → Prop) (t : Tree P) : Class L :=
  Quotient.mk (equivSetoid L) t

theorem classOf_eq_iff {L : Tree P → Prop} {t u : Tree P} :
    classOf L t = classOf L u ↔ Equiv L t u := by
  let _inst : Setoid (Tree P) := equivSetoid L
  unfold classOf
  exact ⟨fun h => Quotient.exact h, fun h => @Quotient.sound _ (equivSetoid L) t u h⟩

/-- The canonical local formation law on `Class L`, with no success tag or external
readout. When `L` excludes some trees, infeasible classes are never produced by
`quotientLaw L` (so not every element of `Class L` is reachable). -/
def quotientLaw (L : Tree P → Prop) : Law P (Class L) :=
  fun a g v =>
    ∃ f : P a → Tree P, L (.node a f) ∧ g = (fun i => classOf L (f i)) ∧ v = classOf L (.node a f)

/-- Under `Compositional L`, `quotientLaw L` is determinate. -/
theorem determinate_quotientLaw {L : Tree P → Prop} (hC : Compositional L) :
    Determinate (quotientLaw L) := by
  intro a g v w ⟨f₁, _, hg₁, hv⟩ ⟨f₂, _, hg₂, hw⟩
  have heq : ∀ i, Equiv L (f₁ i) (f₂ i) := fun i =>
    classOf_eq_iff.mp (congrFun (hg₁.symm.trans hg₂) i)
  exact hv.trans ((classOf_eq_iff.mpr (hC a f₁ f₂ heq)).trans hw.symm)

/-- Under `Hereditary L` and `Compositional L`, `quotientLaw L` builds `v` from `t`
if and only if `t` is feasible (`L t`) and `v` is its contextual equivalence class. -/
theorem builds_quotientLaw {L : Tree P → Prop} (hL : Hereditary L) (hC : Compositional L)
    (t : Tree P) (v : Class L) :
    Builds (quotientLaw L) t v ↔ L t ∧ v = classOf L t := by
  induction t generalizing v with
  | node a f ih =>
    simp only [builds_node]
    constructor
    · intro ⟨g, ⟨f', hf', hg', hv⟩, hkids⟩
      have heq : ∀ i, Equiv L (f' i) (f i) := fun i =>
        classOf_eq_iff.mp ((congrFun hg' i).symm.trans ((ih i (g i)).mp (hkids i)).2)
      have hnode : Equiv L (.node a f') (.node a f) := hC a f' f heq
      exact ⟨(equiv_now hnode).mp hf', hv.trans (classOf_eq_iff.mpr hnode)⟩
    · intro ⟨ht, hv⟩
      exact ⟨fun i => classOf L (f i), ⟨f, ht, rfl, hv⟩,
        fun i => (ih i (classOf L (f i))).mpr ⟨hL ht i, rfl⟩⟩

theorem possible_quotientLaw {L : Tree P → Prop} (hL : Hereditary L) (hC : Compositional L)
    (t : Tree P) :
    Possible (quotientLaw L) t ↔ L t := by
  constructor
  · intro ⟨v, hv⟩
    exact ((builds_quotientLaw hL hC t v).mp hv).1
  · intro ht
    exact ⟨classOf L t, (builds_quotientLaw hL hC t (classOf L t)).mpr ⟨ht, rfl⟩⟩

theorem equiv_iff_same_value_quotientLaw {L : Tree P → Prop}
    (hL : Hereditary L) (hC : Compositional L)
    {t u : Tree P} (ht : L t) (hu : L u) :
    Equiv L t u ↔ ∃ v, Builds (quotientLaw L) t v ∧ Builds (quotientLaw L) u v := by
  constructor
  · intro heq
    exact ⟨classOf L t,
      (builds_quotientLaw hL hC t (classOf L t)).mpr ⟨ht, rfl⟩,
      (builds_quotientLaw hL hC u (classOf L t)).mpr ⟨hu, classOf_eq_iff.mpr heq⟩⟩
  · intro ⟨v, htv, huv⟩
    have h1 : v = classOf L t := ((builds_quotientLaw hL hC t v).mp htv).2
    have h2 : v = classOf L u := ((builds_quotientLaw hL hC u v).mp huv).2
    exact classOf_eq_iff.mp (h1.symm.trans h2)

/-- Exact boundary for intrinsic realization: for a hereditary predicate `L`,
simultaneous port congruence (`Compositional L`) holds if and only if `L` admits
a determinate formation law `R` whose feasible set is `L` and whose built values
coincide on feasible trees precisely when they are contextually equivalent. -/
theorem compositional_iff_exists_exact_realization {L : Tree P → Prop} (hL : Hereditary L) :
    Compositional L ↔
      ∃ (V : Type u) (R : Law P V),
        Determinate R ∧
        (∀ t, Possible R t ↔ L t) ∧
        (∀ t u, L t → L u → (Equiv L t u ↔ ∃ v, Builds R t v ∧ Builds R u v)) := by
  constructor
  · intro hC
    exact ⟨Class L, quotientLaw L, determinate_quotientLaw hC, possible_quotientLaw hL hC,
      fun _ _ ht hu => equiv_iff_same_value_quotientLaw hL hC ht hu⟩
  · intro ⟨_, R, hdet, hpos, heqv⟩ a f g hfg
    by_cases hall : ∀ i, L (f i)
    · have hkids : ∀ i w, Builds R (f i) w ↔ Builds R (g i) w := by
        intro i w
        have hfi : L (f i) := hall i
        have hgi : L (g i) := (equiv_now (hfg i)).mp hfi
        rcases (heqv (f i) (g i) hfi hgi).mp (hfg i) with ⟨v, hfv, hgv⟩
        exact builds_iff_of_same_value hdet hfv hgv w
      have hnode : Equiv (Possible R) (.node a f) (.node a g) :=
        equiv_possible_of_builds_iff (builds_node_congr hkids)
      exact (equiv_congr hpos).mp hnode
    · have hf_not : ¬ L (.node a f) := fun hf => hall (fun i => hL hf i)
      have hg_not : ¬ L (.node a g) := fun hg => hall (fun i => (equiv_now (hfg i)).mpr (hL hg i))
      exact equiv_of_not_live hL hf_not hg_not

/-- Corollary: when every constructor has finitely many ports, every hereditary
predicate `L` admits an exact determinate realization. -/
theorem exists_exact_realization_of_finitePorts {L : Tree P → Prop}
    (hL : Hereditary L) (hf : FinitePorts P) :
    ∃ (V : Type u) (R : Law P V),
      Determinate R ∧
      (∀ t, Possible R t ↔ L t) ∧
      (∀ t u, L t → L u → (Equiv L t u ↔ ∃ v, Builds R t v ∧ Builds R u v)) :=
  (compositional_iff_exists_exact_realization hL).mp (compositional_of_finitePorts hf)

/-- Universal coarseness on reachable values: for any determinate law `R` realizing `L`,
there is a unique map from the values actually built by `R` to `Class L` sending every
built value of `t` to `classOf L t`. -/
theorem exists_unique_factor_to_class {L : Tree P → Prop} {V : Type u} {R : Law P V}
    (hdet : Determinate R) (hpos : ∀ t, Possible R t ↔ L t) :
    ∃ q : { v : V // ∃ t, Builds R t v } → Class L,
      (∀ t (v : { v : V // ∃ t, Builds R t v }), Builds R t v.1 → q v = classOf L t) ∧
      (∀ q' : { v : V // ∃ t, Builds R t v } → Class L,
        (∀ t (v : { v : V // ∃ t, Builds R t v }), Builds R t v.1 → q' v = classOf L t) →
        q' = q) := by
  let q : { v : V // ∃ t, Builds R t v } → Class L :=
    fun v => classOf L (Classical.choose v.2)
  have hq : ∀ t (v : { v : V // ∃ t, Builds R t v }), Builds R t v.1 → q v = classOf L t := by
    intro t v ht
    have heqP : Equiv (Possible R) (Classical.choose v.2) t :=
      equiv_possible_of_same_value hdet (Classical.choose_spec v.2) ht
    exact classOf_eq_iff.mpr ((equiv_congr hpos).mp heqP)
  refine ⟨q, hq, ?_⟩
  intro q' hq'
  funext v
  rcases v.2 with ⟨t, ht⟩
  exact (hq' t v ht).trans (hq t v ht).symm

/-- The unique factor map from reachable values of `R` to `Class L` sends every
reachable formation step of `R` into `quotientLaw L`. -/
theorem factor_preserves_law {L : Tree P → Prop} {V : Type u} {R : Law P V}
    (hpos : ∀ t, Possible R t ↔ L t)
    {q : { v : V // ∃ t, Builds R t v } → Class L}
    (hq : ∀ t (v : { v : V // ∃ t, Builds R t v }), Builds R t v.1 → q v = classOf L t)
    {a : S} {g : P a → { v : V // ∃ t, Builds R t v }}
    {v : { v : V // ∃ t, Builds R t v }}
    (hR : R a (fun i => (g i).1) v.1) :
    quotientLaw L a (fun i => q (g i)) (q v) := by
  let f : P a → Tree P := fun i => Classical.choose (g i).2
  have hkids : ∀ i, Builds R (f i) (g i).1 := fun i => Classical.choose_spec (g i).2
  have hnode : Builds R (.node a f) v.1 :=
    (builds_node R a f v.1).mpr ⟨fun i => (g i).1, hR, hkids⟩
  exact ⟨f, (hpos (.node a f)).mp ⟨v.1, hnode⟩,
    funext fun i => hq (f i) (g i) (hkids i),
    hq (.node a f) v hnode⟩

end

end Intrinsic.Formation
