import Offers

/-!
# SourceChange: Single-Source Replacement Gaps

When replacing one reachable source value `v` with another reachable source value `w`
simultaneously across any subset of ports of a constructor `a` changes whether `a` can
produce a next outcome (`SourceGap R`), directly from a local relational law `R` and its
inductively reachable values without presupposing graphs, order, clocks, or observers.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

private noncomputable def swapPair {A V : Type u} (f g : A → V) (v w : V) (i : A) : V :=
  open Classical in
  if f i = v ∧ g i = w then w else f i

private theorem swapPair_pos {A V : Type u} (f g : A → V) {v w : V} {i : A}
    (h : f i = v ∧ g i = w) : swapPair f g v w i = w := by
  unfold swapPair
  exact if_pos h

private theorem swapPair_neg {A V : Type u} (f g : A → V) {v w : V} {i : A}
    (h : ¬ (f i = v ∧ g i = w)) : swapPair f g v w i = f i := by
  unfold swapPair
  exact if_neg h

private theorem one_pair_of_pair_list {I W : Type u} (A : W → Prop) (T : (I → W) → Prop)
    {g : I → W} (hg : ∀ i, A (g i)) (hfail : ¬ T g)
    (l : List (W × W)) :
    ∀ {f : I → W},
      (∀ i, A (f i)) →
      T f →
      (∀ i, f i ≠ g i → (f i, g i) ∈ l) →
      ∃ (x y : I → W) (v w : W), (∀ i, A (x i)) ∧ (∀ i, A (y i)) ∧
        (∀ i, x i = y i ∨ (x i = v ∧ y i = w)) ∧ T x ∧ ¬ T y := by
  induction l with
  | nil =>
    intro f _ hok hl
    have hfg : f = g := funext fun i =>
      Classical.byContradiction fun hne => by
        cases hl i hne
    rw [hfg] at hok
    exact False.elim (hfail hok)
  | cons p ps ih =>
    rcases p with ⟨v, w⟩
    intro f hf hok hl
    let f' : I → W := swapPair f g v w
    have hf' : ∀ i, A (f' i) := by
      intro i
      by_cases h : f i = v ∧ g i = w
      · show A (swapPair f g v w i)
        rw [swapPair_pos f g h, ← h.2]
        exact hg i
      · show A (swapPair f g v w i)
        rw [swapPair_neg f g h]
        exact hf i
    by_cases hstep : T f'
    · apply ih hf' hstep
      intro i hne
      by_cases h : f i = v ∧ g i = w
      · have hfi : f' i = g i := by
          show swapPair f g v w i = g i
          rw [swapPair_pos f g h, h.2]
        exact False.elim (hne hfi)
      · have hfi : f' i = f i := swapPair_neg f g h
        rw [hfi] at hne ⊢
        rcases List.mem_cons.mp (hl i hne) with heq | hps
        · exact False.elim (h ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩)
        · exact hps
    · refine ⟨f, f', v, w, hf, hf', ?_, hok, hstep⟩
      intro i
      by_cases h : f i = v ∧ g i = w
      · right
        exact ⟨h.1, swapPair_pos f g h⟩
      · left
        exact (swapPair_neg f g h).symm

/-- If two `A`-valued tuples `f, g : I → W` separate a predicate `T` and their differing
    coordinates take only finitely many ordered pairs, then simultaneously replacing a single
    ordered pair `(v, w)` of `A`-values across some subset of coordinates already flips `T`. -/
theorem one_pair_of_finite_pairs {I W : Type u} (A : W → Prop) (T : (I → W) → Prop)
    {f g : I → W} (hf : ∀ i, A (f i)) (hg : ∀ i, A (g i)) (hok : T f) (hfail : ¬ T g)
    (l : List (W × W)) (hl : ∀ i, f i ≠ g i → (f i, g i) ∈ l) :
    ∃ (x y : I → W) (v w : W), (∀ i, A (x i)) ∧ (∀ i, A (y i)) ∧
      (∀ i, x i = y i ∨ (x i = v ∧ y i = w)) ∧ T x ∧ ¬ T y :=
  one_pair_of_pair_list A T hg hfail l hf hok hl

section

variable {S V : Type u} {P : S → Type u}

/-- A single-pair source replacement gap: at some constructor `a`, changing some subset of
    ports simultaneously from one reachable value `v` to another reachable value `w` flips
    whether `a` can form any output. -/
def SourceGap (R : Law P V) : Prop :=
  ∃ (a : S) (f g : P a → V) (v w : V),
    (∀ i, ReachableValue R (f i)) ∧ (∀ i, ReachableValue R (g i)) ∧
    (∀ i, f i = g i ∨ (f i = v ∧ g i = w)) ∧
    (∃ z, R a f z) ∧ ¬ ∃ z, R a g z

/-- Every single-pair source replacement gap is in particular a value-level local gap. -/
theorem SourceGap.localGap {R : Law P V} (h : SourceGap R) : LocalGap R := by
  rcases h with ⟨a, f, g, _, _, hf, hg, _, hok, hfail⟩
  exact ⟨a, f, g, hf, hg, hok, hfail⟩

/-- Any `SourceGap R` witness must actually differ on at least one port. -/
theorem sourceGap_witness {R : Law P V} (h : SourceGap R) :
    ∃ (a : S) (f g : P a → V) (v w : V),
      (∀ i, ReachableValue R (f i)) ∧ (∀ i, ReachableValue R (g i)) ∧
      (∀ i, f i = g i ∨ (f i = v ∧ g i = w)) ∧
      (∃ z, R a f z) ∧ (¬ ∃ z, R a g z) ∧ (∃ i, f i ≠ g i) := by
  rcases h with ⟨a, f, g, v, w, hf, hg, hpair, hok, hfail⟩
  have hne : ∃ i, f i ≠ g i :=
    Classical.byContradiction fun hno => by
      have hfg : f = g := funext fun i =>
        Classical.byContradiction fun hdiff => hno ⟨i, hdiff⟩
      rw [hfg] at hok
      exact hfail hok
  exact ⟨a, f, g, v, w, hf, hg, hpair, hok, hfail, hne⟩

/-- `SourceGap R` holds if and only if some constructor `a` has a succeeding and a failing
    tuple of reachable values whose differing ports take only finitely many ordered pairs. -/
theorem sourceGap_iff_finite_pairs (R : Law P V) :
    SourceGap R ↔
      ∃ (a : S) (f g : P a → V),
        (∀ i, ReachableValue R (f i)) ∧ (∀ i, ReachableValue R (g i)) ∧
        (∃ z, R a f z) ∧ (¬ ∃ z, R a g z) ∧
        ∃ l : List (V × V), ∀ i, f i ≠ g i → (f i, g i) ∈ l := by
  constructor
  · intro ⟨a, f, g, v, w, hf, hg, hpair, hok, hfail⟩
    refine ⟨a, f, g, hf, hg, hok, hfail, [(v, w)], ?_⟩
    intro i hne
    rcases hpair i with heq | ⟨hfv, hgw⟩
    · exact False.elim (hne heq)
    · rw [hfv, hgw]
      exact List.Mem.head []
  · intro ⟨a, f, g, hf, hg, hok, hfail, l, hl⟩
    exact ⟨a, one_pair_of_finite_pairs (ReachableValue R) (fun h => ∃ z, R a h z)
      hf hg hok hfail l hl⟩

/-- Under finite ports, single-pair source replacement gaps coincide with local gaps. -/
theorem sourceGap_iff_of_finitePorts (R : Law P V) (hp : FinitePorts P) :
    SourceGap R ↔ LocalGap R := by
  constructor
  · exact SourceGap.localGap
  · intro ⟨a, f, g, hf, hg, hok, hfail⟩
    rcases hp a with ⟨l, hl⟩
    refine (sourceGap_iff_finite_pairs R).mpr ⟨a, f, g, hf, hg, hok, hfail,
      l.map (fun i => (f i, g i)), ?_⟩
    intro i _
    exact List.mem_map.mpr ⟨i, hl i, rfl⟩

/-- When only finitely many values are reachable under `R`, single-pair source replacement
    gaps coincide with local gaps. -/
theorem sourceGap_iff_of_finite_values (R : Law P V)
    (hf : ∃ l : List V, ∀ v, ReachableValue R v → v ∈ l) :
    SourceGap R ↔ LocalGap R := by
  constructor
  · exact SourceGap.localGap
  · intro ⟨a, f, g, hrf, hrg, hok, hfail⟩
    rcases hf with ⟨l, hl⟩
    refine (sourceGap_iff_finite_pairs R).mpr ⟨a, f, g, hrf, hrg, hok, hfail,
      l.flatMap (fun v => l.map (fun w => (v, w))), ?_⟩
    intro i _
    exact List.mem_flatMap.mpr
      ⟨f i, hl (f i) (hrf i), List.mem_map.mpr ⟨g i, hl (g i) (hrg i), rfl⟩⟩

end

end Intrinsic.Formation
