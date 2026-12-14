set_option autoImplicit false

namespace Intrinsic

universe u v w

/-- An abstract inquiry framework over a space `H` of histories/states:
`ask` supplies atomic yes/no questions indexed by `C`, and `pre` supplies
predicate transformers (operations/modalities) indexed by `I`.
No clock, monotonicity, finite branching, or determinism is assumed. -/
structure Inquiry (H : Type u) (C : Type v) (I : Type w) where
  ask : C → H → Prop
  pre : I → (H → Prop) → H → Prop

/-- A predicate `p` on `H` is invariant under a relation `R` when `R`-related
points receive the same truth value under `p`. -/
def Invariant {H : Type u} (R : H → H → Prop) (p : H → Prop) : Prop :=
  ∀ ⦃x y⦄, R x y → (p x ↔ p y)

namespace Inquiry

variable {H : Type u} {C : Type v} {I : Type w}

/-- A relation `R` on `H` is `F`-stable when every atomic question of `F` is
`R`-invariant and every operation `F.pre i` preserves `R`-invariance. -/
def Stable (F : Inquiry H C I) (R : H → H → Prop) : Prop :=
  (∀ c, Invariant R (F.ask c)) ∧ ∀ i p, Invariant R p → Invariant R (F.pre i p)

/-- Predicates generated from the atomic questions of `F` by negation,
operations `F.pre`, and arbitrary intersections (`all`). -/
inductive Generated (F : Inquiry H C I) : (H → Prop) → Prop where
  | atom (c : C) : Generated F (F.ask c)
  | neg {p : H → Prop} : Generated F p → Generated F (fun x => ¬ p x)
  | pre (i : I) {p : H → Prop} : Generated F p → Generated F (F.pre i p)
  | all (B : (H → Prop) → Prop) :
      (∀ p, B p → Generated F p) → Generated F (fun x => ∀ p, B p → p x)

variable (F : Inquiry H C I)

/-- Indistinguishability under all `F`-generated predicates. -/
def Same (x y : H) : Prop :=
  ∀ p, F.Generated p → (p x ↔ p y)

/-- `F.Same` is an equivalence relation on `H`. -/
theorem same_equiv : Equivalence F.Same where
  refl _ _ _ := Iff.rfl
  symm h p hp := (h p hp).symm
  trans hxy hyz p hp := (hxy p hp).trans (hyz p hp)

/-- The setoid on `H` induced by `F.Same`. -/
def setoid : Setoid H := ⟨F.Same, F.same_equiv⟩

/-- Every `F`-generated predicate is invariant under any `F`-stable relation `R`. -/
theorem invariant_of_generated {R : H → H → Prop} (hR : F.Stable R)
    {p : H → Prop} (hp : F.Generated p) : Invariant R p := by
  induction hp with
  | atom c => exact hR.1 c
  | neg _ ih =>
    intro x y hxy
    exact ⟨fun hnx hy => hnx ((ih hxy).mpr hy), fun hny hx => hny ((ih hxy).mp hx)⟩
  | pre i _ ih => exact hR.2 i _ ih
  | all B _ ih =>
    intro x y hxy
    constructor
    · intro hx q hq
      exact (ih q hq hxy).mp (hx q hq)
    · intro hy q hq
      exact (ih q hq hxy).mpr (hy q hq)

/-- Every `F`-stable relation `R` is contained in `F.Same` (coarseness of `F.Same`). -/
theorem coarsest {R : H → H → Prop} (h : F.Stable R) {x y : H} (hxy : R x y) :
    F.Same x y :=
  fun _ hp => F.invariant_of_generated h hp hxy

/-- For any point `x : H`, its `F.Same`-equivalence class is `F`-generated,
realized as the conjunction of all `F`-generated predicates true at `x`. -/
theorem generated_class (x : H) : F.Generated (F.Same x) := by
  have hgen : F.Generated (fun y => ∀ q, (F.Generated q ∧ q x) → q y) :=
    Generated.all (fun q => F.Generated q ∧ q x) (fun _ hq => hq.1)
  have heq : (fun y => ∀ q, (F.Generated q ∧ q x) → q y) = F.Same x := by
    funext y
    apply propext
    constructor
    · intro h q hq
      constructor
      · intro hqx
        exact h q ⟨hq, hqx⟩
      · intro hqy
        exact Classical.byContradiction fun hnqx =>
          h (fun z => ¬ q z) ⟨Generated.neg hq, hnqx⟩ hqy
    · intro hxy q hq
      exact (hxy q hq.1).mp hq.2
  exact heq ▸ hgen

/-- A predicate on `H` is `F`-generated if and only if it is `F.Same`-invariant
(saturated by `F.Same`-equivalence classes). -/
theorem generated_iff (p : H → Prop) : F.Generated p ↔ Invariant F.Same p := by
  constructor
  · intro hp x y hxy
    exact hxy p hp
  · intro hp
    let B : (H → Prop) → Prop := fun q => ∃ x, p x ∧ q = (fun y => ¬ F.Same x y)
    have hgen : F.Generated (fun y => ¬ ∀ q, B q → q y) :=
      Generated.neg <| Generated.all B fun q hq => by
        let ⟨x, _, hqe⟩ := hq
        exact hqe ▸ Generated.neg (F.generated_class x)
    have heq : (fun y => ¬ ∀ q, B q → q y) = p := by
      funext y
      apply propext
      constructor
      · intro h
        exact Classical.byContradiction fun hnpy =>
          h fun q hq => by
            let ⟨x, hpx, hqe⟩ := hq
            rw [hqe]
            intro hxy
            exact hnpy ((hp hxy).mp hpx)
      · intro hpy hall
        exact hall (fun z => ¬ F.Same y z) ⟨y, hpy, rfl⟩ (F.same_equiv.refl y)
    exact heq ▸ hgen

/-- `F.Same` is itself `F`-stable (hence the coarsest `F`-stable relation). -/
theorem stable_same : F.Stable F.Same := by
  constructor
  · intro c x y hxy
    exact hxy (F.ask c) (Generated.atom c)
  · intro i p hp x y hxy
    have hgen : F.Generated p := (F.generated_iff p).mpr hp
    exact hxy (F.pre i p) (Generated.pre i hgen)

/-- Oriented separation: `x` and `y` are distinguishable iff some `F`-generated
predicate holds at `x` and fails at `y`. -/
theorem not_same_iff {x y : H} :
    ¬ F.Same x y ↔ ∃ p, F.Generated p ∧ p x ∧ ¬ p y := by
  constructor
  · intro h
    exact Classical.byContradiction fun hno =>
      h fun p hp =>
        ⟨fun hpx => Classical.byContradiction fun hnpy => hno ⟨p, hp, hpx, hnpy⟩,
         fun hpy => Classical.byContradiction fun hnpx =>
           hno ⟨fun z => ¬ p z, Generated.neg hp, hnpx, fun hny => hny hpy⟩⟩
  · intro ⟨p, hp, hpx, hnpy⟩ hxy
    exact hnpy ((hxy p hp).mp hpx)

section Comparison

universe v' w'

variable {C' : Type v'} {I' : Type w'}

/-- If every atomic question of `F` is `G`-generated and every operation of `F`
preserves `G`-generated predicates, then every `F`-generated predicate is `G`-generated. -/
theorem generated_mono {G : Inquiry H C' I'}
    (hask : ∀ c, G.Generated (F.ask c))
    (hpre : ∀ i p, G.Generated p → G.Generated (F.pre i p))
    {p : H → Prop} (hp : F.Generated p) : G.Generated p := by
  induction hp with
  | atom c => exact hask c
  | neg _ ih => exact Generated.neg ih
  | pre i _ ih => exact hpre i _ ih
  | all B _ ih => exact Generated.all B fun q hq => ih q hq

/-- Refinement direction: if `G` contains all atomic questions and all operations
of `F`, then `G.Same` refines `F.Same` (`∀ x y, G.Same x y → F.Same x y`). -/
theorem same_of_extends {G : Inquiry H C' I'}
    (hask : ∀ c, ∃ c', G.ask c' = F.ask c)
    (hpre : ∀ i, ∃ i', ∀ p, G.pre i' p = F.pre i p)
    {x y : H} (hxy : G.Same x y) : F.Same x y := by
  intro p hp
  exact hxy p (F.generated_mono
    (fun c => let ⟨c', hc⟩ := hask c; hc ▸ Generated.atom c')
    (fun i q hq => let ⟨i', hi⟩ := hpre i; hi q ▸ Generated.pre i' hq)
    hp)

/-- Assuming `G.Same` refines `F.Same` (`∀ x y, G.Same x y → F.Same x y`),
`G.Same` and `F.Same` coincide if and only if `F.Same` is `G`-stable. -/
theorem same_iff_of_refines {G : Inquiry H C' I'}
    (hsub : ∀ ⦃x y⦄, G.Same x y → F.Same x y) :
    (∀ x y, G.Same x y ↔ F.Same x y) ↔ G.Stable F.Same := by
  constructor
  · intro heq
    have hEq : G.Same = F.Same := by
      funext x y
      exact propext (heq x y)
    exact hEq ▸ G.stable_same
  · intro hstab x y
    exact ⟨fun hxy => hsub hxy, fun hxy => G.coarsest hstab hxy⟩

/-- Stationarity criterion when `G` extends `F` with additional questions/operations:
`G.Same` coincides with `F.Same` if and only if `G.Stable F.Same`. -/
theorem same_iff_of_extends {G : Inquiry H C' I'}
    (hask : ∀ c, ∃ c', G.ask c' = F.ask c)
    (hpre : ∀ i, ∃ i', ∀ p, G.pre i' p = F.pre i p) :
    (∀ x y, G.Same x y ↔ F.Same x y) ↔ G.Stable F.Same :=
  F.same_iff_of_refines (fun _ _ hxy => F.same_of_extends hask hpre hxy)

end Comparison

/-- If `F` and `G` over the same `H, C, I` share the same atomic questions and
agree on `pre` over all `F`-generated predicates (without assuming agreement on
non-generated predicates), then `F` and `G` generate the exact same predicates. -/
theorem generated_iff_of_agreement {G : Inquiry H C I}
    (hask : F.ask = G.ask)
    (hpre : ∀ i p, F.Generated p → F.pre i p = G.pre i p)
    (p : H → Prop) : F.Generated p ↔ G.Generated p := by
  constructor
  · intro hp
    induction hp with
    | atom c => rw [hask]; exact Generated.atom c
    | neg _ ih => exact Generated.neg ih
    | @pre i q hq ih => rw [hpre i q hq]; exact Generated.pre i ih
    | all B _ ih => exact Generated.all B fun q hq => ih q hq
  · intro hp
    induction hp with
    | atom c => rw [← hask]; exact Generated.atom c
    | neg _ ih => exact Generated.neg ih
    | @pre i q _ ih => rw [← hpre i q ih]; exact Generated.pre i ih
    | all B _ ih => exact Generated.all B fun q hq => ih q hq

/-- Under the same hypotheses as `generated_iff_of_agreement`, `F` and `G` induce
the exact same indistinguishability relation `Same` on `H`. -/
theorem same_iff_of_agreement {G : Inquiry H C I}
    (hask : F.ask = G.ask)
    (hpre : ∀ i p, F.Generated p → F.pre i p = G.pre i p)
    (x y : H) : F.Same x y ↔ G.Same x y := by
  have hgen := F.generated_iff_of_agreement hask hpre
  exact ⟨fun h p hp => h p ((hgen p).mpr hp),
         fun h p hp => h p ((hgen p).mp hp)⟩

end Inquiry

end Intrinsic
