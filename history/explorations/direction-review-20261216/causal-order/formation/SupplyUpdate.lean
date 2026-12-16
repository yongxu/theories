import Offers
import UniformTests
import Fold

/-!
# SupplyUpdate: Step-by-Step Update of Minimal Substitutability Records

Given a port signature `P : S → Type u` and a local relational formation law
`R : Law P V` — allowing arbitrary (possibly empty or infinite) port types and
arbitrary nondeterministic laws, with no determinacy, finiteness, or computability
assumptions — this module defines a declarative bottom-up update rule
`supplyStep R` for the downward-closed substitutability record `lower R (Builds R t)`.

- `lower R X` is the downward closure of a value set `X : V → Prop` under
  `Relabels R`. By `transferOn_iff_lower`, directional replacement
  `TransferOn R X x y` across all well-founded open-input diagrams coincides with
  pointwise inclusion `lower R (X x) ⊆ lower R (X y)`.
- `supplyStep R a A` takes only the constructor `a` and port-indexed record
  predicates `A : P a → V → Prop` as dynamic arguments, and forms the union of
  `lower R (Image R a B)` over all tuples `B` of generated offers (`Offer R (B i)`)
  whose lower closures lie below `A`. Semantically, this step depends on the
  global family `Offer R` of generated offers and the `Relabels R`-downward
  closure `lower R` (quantifying over all well-founded downstream diagrams, and
  equivalently expressible via the existence of a local relation by
  `relabels_iff_simulates` in the separate `JointSimulation` module); it is a
  declarative transition specification, not a given finite executable procedure.
- `supplyStep_mono` establishes pointwise monotonicity of `supplyStep R a`,
  `supplyStep_sound` shows it upper-bounds `lower R (Builds R (.node a f))` on
  actual child records, and `lower_sub_fold_supply` lifts this unconditionally
  (even with infinite ports and without `PreservesInputs R`) to
  `lower R (Builds R t) ⊆ foldTree (supplyStep R) t`.
- `supplyStep_least` and `fold_supply_least` show that `supplyStep R` (and its
  bottom-up fold `foldTree (supplyStep R)`) is the least pointwise-monotone
  step rule (and fold) upper-bounding `lower R (Builds R (.node a f))` on all
  realizable child records.
- `fold_supply_iff` shows that folding `supplyStep R` bottom-up reproduces
  `lower R (Builds R t)` on every formation tree `t` if and only if `R` satisfies
  input-replacement congruence `PreservesInputs R`.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u v

section

variable {S V : Type u} {P : S → Type u}

/-- Downward closure of a value set `X : V → Prop` under source-value
substitutability `Relabels R`: `v` belongs to `lower R X` when some `w ∈ X` can
replace `v` across every well-founded open-input diagram. -/
def lower (R : Law P V) (X : V → Prop) (v : V) : Prop :=
  ∃ w, X w ∧ Relabels R v w

/-- Directional diagram transfer `TransferOn R X x y` holds if and only if the
substitutability lower closure of `X x` is contained in that of `X y`. -/
theorem transferOn_iff_lower {H : Type v} (R : Law P V) (X : H → V → Prop) (x y : H) :
    TransferOn R X x y ↔ ∀ v, lower R (X x) v → lower R (X y) v := by
  rw [transferOn_iff_relabels]
  constructor
  · intro h v ⟨u, hxu, hvu⟩
    rcases h u hxu with ⟨w, hyw, huw⟩
    exact ⟨w, hyw, relabels_trans hvu huw⟩
  · intro h v hv
    exact h v ⟨v, hv, relabels_refl R v⟩

/-- Declarative bottom-up update rule on substitutability records: taking only
constructor `a` and port-indexed record predicates `A : P a → V → Prop` as
dynamic arguments, it collects `lower R (Image R a B)` over every tuple `B` of
realizable offers (`Offer R (B i)`) whose lower closures are contained in `A`.
Semantically, it still depends on the global family `Offer R` and the
`Relabels R`-downward closure `lower R` (quantifying over all well-founded
downstream diagrams, and equivalently expressible via the existence of a local
relation by `relabels_iff_simulates` in the separate `JointSimulation` module);
it is not a given finite executable procedure. -/
def supplyStep (R : Law P V) (a : S) (A : P a → V → Prop) (v : V) : Prop :=
  ∃ B : P a → V → Prop, (∀ i, Offer R (B i)) ∧
    (∀ i u, lower R (B i) u → A i u) ∧ lower R (Image R a B) v

/-- Input-replacement congruence for `R` on formation trees: replacing each child
`f i` by a `TransferOn`-stronger child `g i` yields a `TransferOn`-stronger
assembled node. -/
def PreservesInputs (R : Law P V) : Prop :=
  ∀ (a : S) (f g : P a → Tree P), (∀ i, TransferOn R (Builds R) (f i) (g i)) →
    TransferOn R (Builds R) (.node a f) (.node a g)

/-- `supplyStep R a` is monotone in its port-indexed record family. -/
theorem supplyStep_mono (R : Law P V) (a : S) {A C : P a → V → Prop}
    (h : ∀ i u, A i u → C i u) : ∀ v, supplyStep R a A v → supplyStep R a C v := by
  intro v ⟨B, hB, hBA, hv⟩
  exact ⟨B, hB, fun i u hu => h i u (hBA i u hu), hv⟩

private theorem supplyStep_iff (R : Law P V) (a : S) (A : P a → V → Prop) (v : V) :
    supplyStep R a A v ↔
      ∃ f : P a → Tree P,
        (∀ i u, lower R (Builds R (f i)) u → A i u) ∧
        lower R (Builds R (.node a f)) v := by
  constructor
  · intro ⟨B, hB, hBA, hv⟩
    have hBt : ∀ i, ∃ t, Possible R t ∧ B i = Builds R t :=
      fun i => (offer_iff R (B i)).mp (hB i)
    rcases Classical.axiomOfChoice hBt with ⟨f, hf⟩
    have hEq : Image R a B = Builds R (.node a f) := by
      have hBf : B = (fun i => Builds R (f i)) := funext (fun i => (hf i).2)
      rw [hBf]
      rfl
    refine ⟨f, ?_, ?_⟩
    · intro i u hu
      rw [← (hf i).2] at hu
      exact hBA i u hu
    · rw [← hEq]
      exact hv
  · intro ⟨f, hfA, hv⟩
    have hEq : Image R a (fun i => Builds R (f i)) = Builds R (.node a f) := rfl
    rcases hv with ⟨w, hw, hvw⟩
    refine ⟨fun i => Builds R (f i),
      fun i => offer_builds (hereditary_possible R ⟨w, hw⟩ i), hfA, ?_⟩
    rw [hEq]
    exact ⟨w, hw, hvw⟩

/-- Soundness of `supplyStep`: every element of the actual node lower closure
`lower R (Builds R (.node a f))` is produced by `supplyStep R a` from the actual
child lower closures. -/
theorem supplyStep_sound (R : Law P V) (a : S) (f : P a → Tree P) (v : V)
    (h : lower R (Builds R (.node a f)) v) :
    supplyStep R a (fun i => lower R (Builds R (f i))) v :=
  (supplyStep_iff R a (fun i => lower R (Builds R (f i))) v).mpr ⟨f, fun _ _ hu => hu, h⟩

/-- Unconditional soundness of bottom-up folding: even with arbitrary (possibly
infinite) ports and without `PreservesInputs R`, folding `supplyStep R` never
loses any element of `lower R (Builds R t)`. -/
theorem lower_sub_fold_supply (R : Law P V) (t : Tree P) :
    ∀ v, lower R (Builds R t) v → foldTree (supplyStep R) t v := by
  induction t with
  | node a f ih =>
    intro v hv
    rw [foldTree_node]
    exact supplyStep_mono R a ih v (supplyStep_sound R a f v hv)

/-- Leastness of `supplyStep`: any pointwise-monotone transition rule `step`
that upper-bounds `lower R (Builds R (.node a f))` on every tuple of actual
child records `fun i => lower R (Builds R (f i))` must contain `supplyStep R`. -/
theorem supplyStep_least (R : Law P V) (step : ∀ a : S, (P a → V → Prop) → V → Prop)
    (hm : ∀ (a : S) (A C : P a → V → Prop), (∀ i u, A i u → C i u) → ∀ v, step a A v → step a C v)
    (hs : ∀ (a : S) (f : P a → Tree P) (v : V), lower R (Builds R (.node a f)) v →
      step a (fun i => lower R (Builds R (f i))) v)
    (a : S) (A : P a → V → Prop) (v : V) : supplyStep R a A v → step a A v := by
  intro h
  rcases (supplyStep_iff R a A v).mp h with ⟨f, hfA, hv⟩
  exact hm a (fun i => lower R (Builds R (f i))) A hfA v (hs a f v hv)

/-- Global leastness of bottom-up folding: for any pointwise-monotone step rule
`step` that upper-bounds `lower R (Builds R (.node a f))` on every tuple of
actual child records, `foldTree (supplyStep R) t` is contained in
`foldTree step t` for every formation tree `t`. -/
theorem fold_supply_least (R : Law P V) (step : ∀ a : S, (P a → V → Prop) → V → Prop)
    (hm : ∀ (a : S) (A C : P a → V → Prop), (∀ i u, A i u → C i u) → ∀ v, step a A v → step a C v)
    (hs : ∀ (a : S) (f : P a → Tree P) (v : V), lower R (Builds R (.node a f)) v →
      step a (fun i => lower R (Builds R (f i))) v)
    (t : Tree P) : ∀ v, foldTree (supplyStep R) t v → foldTree step t v := by
  induction t with
  | node a f ih =>
    intro v hv
    rw [foldTree_node] at hv
    rw [foldTree_node]
    exact hm a (fun i => foldTree (supplyStep R) (f i)) (fun i => foldTree step (f i)) ih v
      (supplyStep_least R step hm hs a (fun i => foldTree (supplyStep R) (f i)) v hv)

/-- Bottom-up folding of `supplyStep R` computes `lower R (Builds R t)` on every
formation tree `t` if and only if `R` preserves directional child replacement
(`PreservesInputs R`). -/
theorem fold_supply_iff (R : Law P V) :
    (∀ t, foldTree (supplyStep R) t = lower R (Builds R t)) ↔ PreservesInputs R := by
  constructor
  · intro hfold a f g hfg
    refine (transferOn_iff_lower R (Builds R) (.node a f) (.node a g)).mpr fun v hv => ?_
    have hstep : ∀ i u, foldTree (supplyStep R) (f i) u → foldTree (supplyStep R) (g i) u := by
      intro i u hu
      rw [hfold (f i)] at hu
      rw [hfold (g i)]
      exact (transferOn_iff_lower R (Builds R) (f i) (g i)).mp (hfg i) u hu
    rw [← hfold (.node a f), foldTree_node] at hv
    rw [← hfold (.node a g), foldTree_node]
    exact supplyStep_mono R a hstep v hv
  · intro hpres t
    induction t with
    | node a f ih =>
      rw [foldTree_node]
      have hih : (fun i => foldTree (supplyStep R) (f i)) = (fun i => lower R (Builds R (f i))) :=
        funext ih
      rw [hih]
      funext v
      apply propext
      rw [supplyStep_iff]
      constructor
      · intro ⟨g, hgf, hv⟩
        have hnode : TransferOn R (Builds R) (.node a g) (.node a f) :=
          hpres a g f fun i => (transferOn_iff_lower R (Builds R) (g i) (f i)).mpr (hgf i)
        exact (transferOn_iff_lower R (Builds R) (.node a g) (.node a f)).mp hnode v hv
      · intro hv
        exact ⟨f, fun _ _ h => h, hv⟩

end

end Intrinsic.Formation
