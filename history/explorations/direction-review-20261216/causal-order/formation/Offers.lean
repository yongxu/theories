import FirstUse

/-!
# Offers: Tree-Free Closure of Product Sets and Intrinsic Incompatibility

Given a port signature `P : S → Type u` and a local relational law `R : Law P V`, this module
inductively generates `Offer R : (V → Prop) → Prop` as the least family of nonempty product
sets closed under `Image R a`. It takes the existence or absence of some produced outcome
(`∃ v, Image R a B v`) as the criterion of feasibility and incompatibility (`Incompatible R`).

Main results:
- `offer_iff`: `Offer R` coincides with the realized value sets `Builds R t` of possible trees `t`.
- `incompatible_iff_not_free`, `incompatible_iff_distinction`, and
  `incompatible_iff_distinction_of_finitePorts`: intrinsic distinction on `Possible R` is
  characterized purely in terms of `R` and `Offer R` via `Incompatible R`.
- `localGap_of_incompatible` and `incompatible_iff_localGap`: `Incompatible R` always implies
  a value-level `LocalGap R` among `ReachableValue R` tuples, and the converse holds when
  `Determinate R` (via `builds_unique`). Under a nondeterministic law `R`, however, offers need
  not be singletons, so the failure of one hidden tuple of reachable values does not force the
  failure of the corresponding offer family.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

section

variable {S : Type u} {P : S → Type u} {V : Type u}

/-! ## 1. Offers Generated Directly from `R` -/

/-- The output value set produced by constructor `a` under `R` from port-indexed value sets `B`. -/
def Image (R : Law P V) (a : S) (B : P a → V → Prop) (v : V) : Prop :=
  ∃ f, R a f v ∧ ∀ i, B i (f i)

/-- The least family of nonempty value sets generated bottom-up by `R`, without mentioning
    formation trees, queries, or labels. -/
inductive Offer (R : Law P V) : (V → Prop) → Prop where
  | make {a : S} {B : P a → V → Prop} :
      (∀ i, Offer R (B i)) → (∃ v, Image R a B v) → Offer R (Image R a B)

/-- Every generated offer contains at least one value. -/
theorem offer_nonempty {R : Law P V} {B : V → Prop} (h : Offer R B) : ∃ v, B v := by
  cases h with
  | make _ hne => exact hne

private theorem image_eq_builds_node {R : Law P V} {a : S} {B : P a → V → Prop}
    {f : P a → Tree P} (h : ∀ i, B i = Builds R (f i)) :
    Image R a B = Builds R (.node a f) := by
  funext v
  apply propext
  unfold Image
  rw [builds_node]
  constructor
  · intro ⟨g, hR, hBg⟩
    refine ⟨g, hR, fun i => ?_⟩
    rw [← h i]
    exact hBg i
  · intro ⟨g, hR, hfg⟩
    refine ⟨g, hR, fun i => ?_⟩
    rw [h i]
    exact hfg i

/-- Every possible formation tree realizes an offer. -/
theorem offer_builds {R : Law P V} {t : Tree P} (h : Possible R t) : Offer R (Builds R t) := by
  induction t with
  | node a f ih =>
    have hEq : Image R a (fun i => Builds R (f i)) = Builds R (.node a f) :=
      image_eq_builds_node fun _ => rfl
    rw [← hEq]
    apply Offer.make
    · intro i
      exact ih i (hereditary_possible R h i)
    · rcases h with ⟨v, hv⟩
      rw [← hEq] at hv
      exact ⟨v, hv⟩

/-- A value set is an offer of `R` if and only if it is `Builds R t` for some possible tree `t`. -/
theorem offer_iff (R : Law P V) (B : V → Prop) :
    Offer R B ↔ ∃ t, Possible R t ∧ B = Builds R t := by
  constructor
  · intro h
    induction h with
    | @make a Bs _ hne ih =>
      rcases Classical.axiomOfChoice ih with ⟨f, hf⟩
      have hEq : Image R a Bs = Builds R (.node a f) :=
        image_eq_builds_node fun i => (hf i).2
      rcases hne with ⟨v, hv⟩
      rw [hEq] at hv
      exact ⟨.node a f, ⟨v, hv⟩, hEq⟩
  · intro ⟨t, ht, hB⟩
    rw [hB]
    exact offer_builds ht

/-! ## 2. Tree-Free Criterion for Intrinsic Distinction -/

/-- Purely law-level incompatibility: some constructor `a` succeeds on one tuple of offers `B`
    and produces nothing on another tuple of offers `C`. -/
def Incompatible (R : Law P V) : Prop :=
  ∃ (a : S) (B C : P a → V → Prop), (∀ i, Offer R (B i)) ∧ (∀ i, Offer R (C i)) ∧
    (∃ v, Image R a B v) ∧ ¬ ∃ v, Image R a C v

/-- Law-level incompatibility is equivalent to failure of free recombination on `Possible R`. -/
theorem incompatible_iff_not_free (R : Law P V) :
    Incompatible R ↔ ¬ FreeRecombination (Possible R) := by
  constructor
  · intro ⟨a, B, C, hB, hC, hBv, hCnv⟩ hfree
    have hBt : ∀ i, ∃ t, Possible R t ∧ B i = Builds R t :=
      fun i => (offer_iff R (B i)).mp (hB i)
    have hCt : ∀ i, ∃ t, Possible R t ∧ C i = Builds R t :=
      fun i => (offer_iff R (C i)).mp (hC i)
    rcases Classical.axiomOfChoice hBt with ⟨f, hf⟩
    rcases Classical.axiomOfChoice hCt with ⟨g, hg⟩
    have hBf : Image R a B = Builds R (.node a f) :=
      image_eq_builds_node fun i => (hf i).2
    have hCg : Image R a C = Builds R (.node a g) :=
      image_eq_builds_node fun i => (hg i).2
    have hposf : Possible R (.node a f) := by
      rcases hBv with ⟨v, hv⟩
      rw [hBf] at hv
      exact ⟨v, hv⟩
    have hposg : Possible R (.node a g) :=
      hfree a ⟨f, hposf⟩ g fun i => (hg i).1
    rcases hposg with ⟨v, hv⟩
    rw [← hCg] at hv
    exact hCnv ⟨v, hv⟩
  · intro hnot
    have hex : ∃ (a : S) (f g : P a → Tree P),
        Possible R (.node a f) ∧ (∀ i, Possible R (g i)) ∧ ¬ Possible R (.node a g) :=
      Classical.byContradiction fun hno =>
        hnot fun a ⟨f, hf⟩ g hg =>
          Classical.byContradiction fun hng => hno ⟨a, f, g, hf, hg, hng⟩
    rcases hex with ⟨a, f, g, hf, hg, hng⟩
    have hBf : Image R a (fun i => Builds R (f i)) = Builds R (.node a f) :=
      image_eq_builds_node fun _ => rfl
    have hCg : Image R a (fun i => Builds R (g i)) = Builds R (.node a g) :=
      image_eq_builds_node fun _ => rfl
    refine ⟨a, fun i => Builds R (f i), fun i => Builds R (g i),
      fun i => offer_builds (hereditary_possible R hf i),
      fun i => offer_builds (hg i), ?_, ?_⟩
    · rcases hf with ⟨v, hv⟩
      rw [← hBf] at hv
      exact ⟨v, hv⟩
    · intro ⟨v, hv⟩
      rw [hCg] at hv
      exact hng ⟨v, hv⟩

/-- When `Possible R` is compositional, two possible histories are contextually distinct
    if and only if `R` itself is incompatible on offers. -/
theorem incompatible_iff_distinction {R : Law P V} (h : Compositional (Possible R)) :
    Incompatible R ↔ ∃ x y, Possible R x ∧ Possible R y ∧ ¬ Equiv (Possible R) x y := by
  rw [incompatible_iff_not_free]
  have hall := allLiveEquiv_iff_freeRecombination (hereditary_possible R) h
  constructor
  · intro hnf
    have hna : ¬ ∀ x y, Possible R x → Possible R y → Equiv (Possible R) x y :=
      fun ha => hnf (hall.mp ha)
    exact Classical.byContradiction fun hno =>
      hna fun x y hx hy => Classical.byContradiction fun hne => hno ⟨x, y, hx, hy, hne⟩
  · intro ⟨x, y, hx, hy, hne⟩ hfree
    exact hne (hall.mpr hfree x y hx hy)

/-- Finite-port corollary: when every constructor has finitely many ports, `R` generates an
    intrinsic distinction on `Possible R` if and only if `Incompatible R` holds. -/
theorem incompatible_iff_distinction_of_finitePorts (R : Law P V) (hf : FinitePorts P) :
    Incompatible R ↔ ∃ x y, Possible R x ∧ Possible R y ∧ ¬ Equiv (Possible R) x y :=
  incompatible_iff_distinction (compositional_of_finitePorts hf)

/-! ## 3. Reachable Values, Local Gaps, and the Role of Determinacy

A local law `R` is relational and may be nondeterministic: an offer `C i` can contain multiple
distinct values. Consequently, `Image R a C` succeeds whenever *some* combination of values
drawn from `C` succeeds, so the failure of a single hidden tuple `g` of reachable values
(`LocalGap R`) does not in general force `¬ ∃ v, Image R a C v`. When `Determinate R` holds,
every offer collapses to a singleton (`offer_unique`), making `LocalGap R` equivalent to
`Incompatible R`. -/

/-- A value `v : V` is reachable under `R` when it belongs to some generated offer. -/
def ReachableValue (R : Law P V) (v : V) : Prop :=
  ∃ B, Offer R B ∧ B v

/-- A value is reachable under `R` if and only if some formation tree builds it. -/
theorem reachableValue_iff (R : Law P V) (v : V) :
    ReachableValue R v ↔ ∃ t, Builds R t v := by
  constructor
  · intro ⟨B, hB, hv⟩
    rcases (offer_iff R B).mp hB with ⟨t, _, hEq⟩
    rw [hEq] at hv
    exact ⟨t, hv⟩
  · intro ⟨t, hv⟩
    exact ⟨Builds R t, offer_builds ⟨v, hv⟩, hv⟩

/-- Value-level local gap: some constructor `a` succeeds on one tuple `f` of reachable values
    and fails on another tuple `g` of reachable values. -/
def LocalGap (R : Law P V) : Prop :=
  ∃ (a : S) (f g : P a → V),
    (∀ i, ReachableValue R (f i)) ∧ (∀ i, ReachableValue R (g i)) ∧
    (∃ v, R a f v) ∧ ¬ ∃ v, R a g v

/-- For any relational law `R` (nondeterministic or determinate), offer-level incompatibility
    implies a value-level local gap. -/
theorem localGap_of_incompatible {R : Law P V} (h : Incompatible R) : LocalGap R := by
  rcases h with ⟨a, B, C, hB, hC, ⟨v, hv⟩, hCnv⟩
  unfold Image at hv
  rcases hv with ⟨f, hRf, hBf⟩
  have hCne : ∀ i, ∃ w, C i w := fun i => offer_nonempty (hC i)
  rcases Classical.axiomOfChoice hCne with ⟨g, hg⟩
  refine ⟨a, f, g, fun i => ⟨B i, hB i, hBf i⟩, fun i => ⟨C i, hC i, hg i⟩, ⟨v, hRf⟩, ?_⟩
  intro ⟨w, hRg⟩
  exact hCnv ⟨w, ⟨g, hRg, hg⟩⟩

/-- Under a determinate law, every offer is a singleton; this fails in general when `R` is
    nondeterministic. -/
theorem offer_unique {R : Law P V} (hR : Determinate R) {B : V → Prop}
    (hB : Offer R B) {v w : V} (hv : B v) (hw : B w) : v = w := by
  rcases (offer_iff R B).mp hB with ⟨t, _, hEq⟩
  rw [hEq] at hv hw
  exact builds_unique hR hv hw

/-- Under a determinate law, a value-level local gap lifts back to offer-level incompatibility,
    since each witnessing offer contains only the chosen reachable value. -/
theorem incompatible_of_localGap {R : Law P V} (hR : Determinate R) (h : LocalGap R) :
    Incompatible R := by
  rcases h with ⟨a, f, g, hf, hg, ⟨v, hRf⟩, hgnv⟩
  have hf' : ∀ i, ∃ B, Offer R B ∧ B (f i) := hf
  have hg' : ∀ i, ∃ C, Offer R C ∧ C (g i) := hg
  rcases Classical.axiomOfChoice hf' with ⟨B, hB⟩
  rcases Classical.axiomOfChoice hg' with ⟨C, hC⟩
  refine ⟨a, B, C, fun i => (hB i).1, fun i => (hC i).1,
    ⟨v, ⟨f, hRf, fun i => (hB i).2⟩⟩, ?_⟩
  intro ⟨w, hw⟩
  unfold Image at hw
  rcases hw with ⟨g', hRg', hCg'⟩
  have hEq : g' = g := funext fun i => offer_unique hR (hC i).1 (hCg' i) (hC i).2
  rw [hEq] at hRg'
  exact hgnv ⟨w, hRg'⟩

/-- Under a determinate law, offer-level incompatibility and value-level local gaps coincide. -/
theorem incompatible_iff_localGap {R : Law P V} (hR : Determinate R) :
    Incompatible R ↔ LocalGap R :=
  ⟨localGap_of_incompatible, incompatible_of_localGap hR⟩

/-- Determinate + compositional corollary: checking whether `R` generates any intrinsic
    distinction reduces to checking single reachable-value combinations (`LocalGap R`). -/
theorem localGap_iff_distinction {R : Law P V} (hR : Determinate R)
    (hC : Compositional (Possible R)) :
    LocalGap R ↔ ∃ x y, Possible R x ∧ Possible R y ∧ ¬ Equiv (Possible R) x y :=
  (incompatible_iff_localGap hR).symm.trans (incompatible_iff_distinction hC)

/-- Determinate + finite-port corollary of `localGap_iff_distinction`. -/
theorem localGap_iff_distinction_of_finitePorts {R : Law P V} (hR : Determinate R)
    (hf : FinitePorts P) :
    LocalGap R ↔ ∃ x y, Possible R x ∧ Possible R y ∧ ¬ Equiv (Possible R) x y :=
  localGap_iff_distinction hR (compositional_of_finitePorts hf)

end

end Intrinsic.Formation
