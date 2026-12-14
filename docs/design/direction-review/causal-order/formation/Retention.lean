import HistoryUse
import UniformTests

/-!
# Retention: Exact Minimal History Records for Fixed Laws and Fixed Open Diagrams

This module characterizes which historical distinctions must be retained and which can be
quotiented away, without baking distinctions into the definition of a record:

- Layer 1 (`preorder_record_iff`): for any preorder `T` on `H : Type v`, `q : H → Q`
  refines `T` iff `T x` can be decoded from `q x` via some `d : Q → H → Prop`. Thus `T`
  itself is an exact coarsest sufficient record (`d := id`) with respect to equal-code
  interchangeability, with no uniqueness claim on unused values of `Q` outside the image
  of `q`.
- Layer 2a (`law_record_iff`, `represented_iff_covered_rows`): for a fixed law `R` and
  output family `X : H → V → Prop` (e.g., actual histories `Builds R` or upstream root
  outputs), `q` preserves `MayUse R (X _) E` across all well-founded open diagrams `E`
  iff `q` determines `TransferOn R X`. Moreover (allowing `H` to be empty), this coarsest
  sufficient record `TransferOn R X` takes finitely many values
  (`Covered (fun row => ∃ x, TransferOn R X x = row)`) iff `Represented R X`.
- Layer 2b (`Diagram.Retains`, `Diagram.retains_iff_fits`, `Diagram.graph_record_iff`,
  `Diagram.fits_retains`): for a fixed well-founded open diagram `E`, `E.Retains q`
  fixes a single `q : Tree P → Q` **before** all same-universe local laws `R`, asking
  what `q` must retain beyond `(inquiry (Possible R) (Possible R)).Same`. This holds iff
  `q` determines `E.Fits hw`, with `E.Fits hw` attaining the coarsest sufficient record.
- Layer 3 (`Diagram.rooted_record_iff`): on any well-founded rooted open diagram `E`
  (without assuming an open input), `E.Retains q` holds iff `E` has no open inputs
  (`∀ n, E.op n ≠ none`), `E` is sharing-free with at most one open input (in both cases
  even a constant summary `fun _ => c` suffices), or `q` is injective on `Tree P`.

## Scope Clarification

- **Coarsest record vs. incremental update:** Here "coarsest sufficient record" is solely
  with respect to equal-code interchangeability (`q x = q y` preserving downstream
  feasibility); a sufficient summary `q` need not be recursively updatable step-by-step
  as a history grows.
- **Uniformity cost:** In `Diagram.Retains` and `Diagram.rooted_record_iff`, injectivity
  on the right branch is the cost of a **single** `q` giving a uniform guarantee across
  **all** same-universe local laws `R` simultaneously (not a minimal record for one given
  `R`). It does **not** imply that an actual person or machine under a concrete law must
  memorize all history.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u v w

/-- Layer 1 (general preorder record lemma): `q : H → Q` refines a preorder `T` iff `T x`
decodes from `q x` via some `d : Q → H → Prop` (so `T` itself suffices with `d := id`;
no uniqueness is asserted on unused points of `Q`). -/
theorem preorder_record_iff {H : Type v} {Q : Type w} (T : H → H → Prop)
    (hr : ∀ x, T x x) (ht : ∀ x y z, T x y → T y z → T x z) (q : H → Q) :
    (∀ x y, q x = q y → T x y) ↔ ∃ d : Q → H → Prop, ∀ x, d (q x) = T x := by
  constructor
  · intro hq
    refine ⟨fun k y => ∃ z, q z = k ∧ T z y, fun x => ?_⟩
    funext y
    apply propext
    constructor
    · rintro ⟨z, hzx, hzy⟩
      exact ht x z y (hq x z hzx.symm) hzy
    · intro hxy
      exact ⟨x, rfl, hxy⟩
  · rintro ⟨d, hd⟩ x y hxy
    have hT : T x = T y := (hd x).symm.trans ((congrArg d hxy).trans (hd y))
    exact Eq.mpr (congrFun hT y) (hr y)

/-- Layer 2a (exact minimal record for a fixed law `R`): for any output family `X` (such as
actual histories `Builds R` or upstream root outputs), `q` preserves `MayUse R (X _) E`
across all well-founded open diagrams `E` iff `TransferOn R X x` decodes from `q x`. -/
theorem law_record_iff {S V : Type u} {P : S → Type u} {H : Type v} {Q : Type w}
    (R : Law P V) (X : H → V → Prop) (q : H → Q) :
    (∀ x y, q x = q y → ∀ (M : Type u) (E : Diagram (OpenPorts P) M),
        WellFounded E.Earlier → (MayUse R (X x) E ↔ MayUse R (X y) E)) ↔
      ∃ d : Q → H → Prop, ∀ x, d (q x) = TransferOn R X x := by
  refine Iff.trans ?_ (preorder_record_iff (TransferOn R X) (transferOn_refl R X)
    (fun _ _ _ hxy hyz => transferOn_trans hxy hyz) q)
  constructor
  · intro h x y hxy M E hw hx
    exact (h x y hxy M E hw).mp hx
  · intro h x y hxy M E hw
    exact ⟨h x y hxy M E hw, h y x hxy.symm M E hw⟩

/-- For a fixed law `R` and output family `X` (allowing `H` to be empty), finite
representability `Represented R X` holds iff the coarsest sufficient record `TransferOn R X`
(with respect to equal-code interchangeability; not necessarily step-updatable) takes
finitely many values. -/
theorem represented_iff_covered_rows {S V : Type u} {P : S → Type u} {H : Type v}
    (R : Law P V) (X : H → V → Prop) :
    Represented R X ↔ Covered (fun row => ∃ x, TransferOn R X x = row) := by
  constructor
  · rintro ⟨l, hl⟩
    refine ⟨l.map (TransferOn R X), ?_⟩
    rintro row ⟨x, rfl⟩
    rcases hl x with ⟨r, hrl, hxr, hrx⟩
    have heq : TransferOn R X r = TransferOn R X x := by
      funext z
      exact propext ⟨fun hrz => transferOn_trans hxr hrz, fun hxz => transferOn_trans hrx hxz⟩
    exact List.mem_map.mpr ⟨r, hrl, heq⟩
  · rintro ⟨rows, hrows⟩
    cases Classical.em (Nonempty H) with
    | inr hempty =>
      exact ⟨[], fun x => False.elim (hempty ⟨x⟩)⟩
    | inl hne =>
      rcases hne with ⟨x₀⟩
      let f : (H → Prop) → H := fun row =>
        open Classical in if h : ∃ y, TransferOn R X y = row then Classical.choose h else x₀
      refine ⟨rows.map f, fun x => ?_⟩
      have hex : ∃ y, TransferOn R X y = TransferOn R X x := ⟨x, rfl⟩
      have hfx : f (TransferOn R X x) = Classical.choose hex := by
        unfold f
        rw [dif_pos hex]
      have hrow : TransferOn R X (f (TransferOn R X x)) = TransferOn R X x := by
        rw [hfx]
        exact Classical.choose_spec hex
      refine ⟨f (TransferOn R X x),
        List.mem_map.mpr ⟨TransferOn R X x, hrows (TransferOn R X x) hex, rfl⟩, ?_, ?_⟩
      · exact Eq.mp (congrFun hrow (f (TransferOn R X x)))
          (transferOn_refl R X (f (TransferOn R X x)))
      · exact Eq.mpr (congrFun hrow x) (transferOn_refl R X x)

namespace Diagram

variable {S N : Type u} {P : S → Type u} {Q : Type w}

/-- On a fixed open diagram `E`, a single summary `q` chosen before all same-universe local
laws `R` retains what is needed beyond `(inquiry (Possible R) (Possible R)).Same` to
preserve `MayUse R (Builds R _) E` (not a minimal record for a single fixed `R`). -/
def Retains (E : Diagram (OpenPorts P) N) (q : Tree P → Q) : Prop :=
  ∀ (V : Type u) (R : Law P V) (a b : Made (Possible R)),
    (inquiry (Possible R) (Possible R)).Same a b → q a.val = q b.val →
      (MayUse R (Builds R a.val) E ↔ MayUse R (Builds R b.val) E)

/-- On a fixed well-founded open diagram `E`, `E.Retains q` holds iff `q` refines the
replacement preorder `E.Fits hw`. -/
theorem retains_iff_fits (E : Diagram (OpenPorts P) N) (hw : WellFounded E.Earlier)
    (q : Tree P → Q) :
    E.Retains q ↔ ∀ x y, q x = q y → E.Fits hw x y := by
  constructor
  · intro h x y hxy
    exact (E.same_replacement_iff hw x y).mp fun V R hx hy hsame hmx =>
      (h V R ⟨x, hx⟩ ⟨y, hy⟩ hsame hxy).mp hmx
  · rintro h V R ⟨x, hx⟩ ⟨y, hy⟩ hsame hxy
    have hsame' : (inquiry (Possible R) (Possible R)).Same ⟨y, hy⟩ ⟨x, hx⟩ :=
      (same_iff_equiv (hereditary_possible R) ⟨y, hy⟩ ⟨x, hx⟩).mpr
        (fun c => ((same_iff_equiv (hereditary_possible R) ⟨x, hx⟩ ⟨y, hy⟩).mp hsame c).symm)
    exact ⟨(E.same_replacement_iff hw x y).mpr (h x y hxy) V R hx hy hsame,
      (E.same_replacement_iff hw y x).mpr (h y x hxy.symm) V R hy hx hsame'⟩

/-- Layer 2b (exact minimal record for a fixed well-founded open diagram `E`): a summary
`q : Tree P → Q` satisfies `E.Retains q` iff `E.Fits hw x` is recoverable from `q x`. -/
theorem graph_record_iff (E : Diagram (OpenPorts P) N) (hw : WellFounded E.Earlier)
    (q : Tree P → Q) :
    E.Retains q ↔ ∃ d : Q → Tree P → Prop, ∀ x, d (q x) = E.Fits hw x :=
  (E.retains_iff_fits hw q).trans
    (preorder_record_iff (E.Fits hw) (E.fits_preorder hw).1 (E.fits_preorder hw).2 q)

/-- `E.Fits hw` itself attains the exact minimal record on a fixed well-founded open
diagram `E` (via `d := id`). -/
theorem fits_retains (E : Diagram (OpenPorts P) N) (hw : WellFounded E.Earlier) :
    E.Retains (E.Fits hw) :=
  (E.graph_record_iff hw (E.Fits hw)).mpr ⟨id, fun _ => rfl⟩

/-- Layer 3 (rooted open-diagram classification): on any well-founded rooted open diagram
`E` (without assuming an open input), `E.Retains q` holds iff `E` has no open inputs,
`E` is sharing-free with at most one open input (in both cases even a constant summary
`fun _ => c` suffices), or `q` is injective on `Tree P`. The right-branch injectivity
reflects a single `q` uniformly guaranteeing all same-universe local laws `R` (with respect
to equal-code interchangeability; not claiming `q` is step-updatable or that an actual
person or machine must memorize all history). -/
theorem rooted_record_iff (E : Diagram (OpenPorts P) N) (hw : WellFounded E.Earlier)
    (hr : E.Rooted) (q : Tree P → Q) :
    E.Retains q ↔
      (∀ n, E.op n ≠ none) ∨
        (E.NoSharing ∧ ∀ m n, E.op m = none → E.op n = none → m = n) ∨
        (∀ x y, q x = q y → x = y) := by
  have hfit : ∀ x y, E.Fits hw x y ↔
      x = y ∨ (∀ n, E.op n ≠ none) ∨
        (E.NoSharing ∧ ∀ m n, E.op m = none → E.op n = none → m = n) :=
    fun x y => (E.fixed_replacement_iff hw x y).symm.trans (E.fixed_rooted_iff hw hr x y)
  refine (E.retains_iff_fits hw q).trans ?_
  constructor
  · intro h
    cases Classical.em ((∀ n, E.op n ≠ none) ∨
        (E.NoSharing ∧ ∀ m n, E.op m = none → E.op n = none → m = n)) with
    | inl htriv =>
      rcases htriv with hno | hns
      · exact Or.inl hno
      · exact Or.inr (Or.inl hns)
    | inr hnot =>
      exact Or.inr (Or.inr fun x y hxy => ((hfit x y).mp (h x y hxy)).resolve_right hnot)
  · intro h x y hxy
    refine (hfit x y).mpr ?_
    rcases h with hno | hns | hinj
    · exact Or.inr (Or.inl hno)
    · exact Or.inr (Or.inr hns)
    · exact Or.inl (hinj x y hxy)

end Diagram

end Intrinsic.Formation
