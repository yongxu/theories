import FinitePart
import Novelty
import OrderBasis

/-!
# FirstLoss: Minimal Prerequisite-Closed Failure Sets and One-Step Barriers

This module characterizes the first failure of `FiniteTransfer` on shared open-input
diagrams by subset inclusion among prerequisite-closed finite node sets, without
presupposing any log order, unique first node, single terminal, or finite ports:

- `FirstLoss R X Y D A` packages a finitely covered, prerequisite-closed set `A` on `D`
  that still admits a run from `X` (`MayOn R X D A`), fails under `Y` (`¬ MayOn R Y D A`),
  and is inclusion-minimal with this property among closed subsets of `A`.
- `exists_firstLoss` applies `Novelty.minimize_uses` to extract a `FirstLoss` subset from
  any finitely covered closed failure set, and `finiteTransfer_iff_no_firstLoss` combines
  this with `finiteTransfer_iff` to characterize `FiniteTransfer R X Y` as the absence of
  any `FirstLoss` on `catalogue (Allows R v)` for every `v ∈ X`.
- When `Y` is empty (while `X` is nonempty), the empty node set itself is a `FirstLoss`.
  Neither minimal failure sets (`FirstLoss`) nor maximal nodes (`Last`) need be unique.
- For any `Last` node `n` of a `FirstLoss` set `A`, deleting `n` leaves a closed set
  `B := fun m => A m ∧ m ≠ n` (`closed_without_last`) supporting both `X` and `Y`, yet
  under `Y` no `y ∈ Y` and `B`-run `g` can be extended by any value `z` at `n`
  (`FirstLoss.last_no_extension`). Consequently `n` cannot be an open input slot
  (`FirstLoss.last_op_some`), whereas `X` supplies a `B`-run that does extend across `n`
  (`FirstLoss.last_before_has_extension`, bundled in `FirstLoss.last_barrier`).
- Under `WellFounded D.Earlier` and `∃ y, Y y`, every `FirstLoss` contains an open input
  node `o` (`FirstLoss.exists_open_input`) and a `Last` node `n` reachable from `o` along
  a positive-length dependency chain `Relation.TransGen D.Earlier o n`
  (`FirstLoss.exists_open_chain_to_last`), without claiming that every `Last` node lies
  downstream of an open input.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

private theorem not_transGen_self {α : Type u} {r : α → α → Prop}
    (hw : WellFounded r) (x : α) : ¬ Relation.TransGen r x x := by
  refine hw.transGen.induction (C := fun y => ¬ Relation.TransGen r y y) x ?_
  intro y ih hyy
  exact ih y hyy hyy

variable {S : Type u} {P : S → Type u} {V N : Type u}

/-- Restricting `MayOn` to any subset of nodes preserves feasibility. -/
theorem mayOn_subset {R : Law P V} {X : V → Prop} {D : Diagram (OpenPorts P) N}
    {A B : N → Prop} (hsub : ∀ n, B n → A n) (h : MayOn R X D A) :
    MayOn R X D B := by
  rcases h with ⟨v, hv, g, hg⟩
  exact ⟨v, hv, g, fun n hn => hg n (hsub n hn)⟩

/-- A minimal prerequisite-closed finite failure set from `X` to `Y` on `D`: `A` is closed
and finitely covered, feasible under `X` and infeasible under `Y`, while every proper
prerequisite-closed subset `B ⊂ A` remains feasible under `Y`. When `Y` is empty and `X`
is nonempty, `A` may be empty; minimal sets are not guaranteed to be unique. -/
structure FirstLoss (R : Law P V) (X Y : V → Prop) (D : Diagram (OpenPorts P) N)
    (A : N → Prop) : Prop where
  closed : D.Closed A
  finite : Covered A
  before : MayOn R X D A
  lost : ¬ MayOn R Y D A
  minimal : ∀ B : N → Prop, D.Closed B → (∀ n, B n → A n) → (∃ n, A n ∧ ¬ B n) → MayOn R Y D B

/-- Every finitely covered prerequisite-closed failure set contains a `FirstLoss` subset
(existence only; uniqueness is not guaranteed). -/
theorem exists_firstLoss {R : Law P V} {X Y : V → Prop} {D : Diagram (OpenPorts P) N}
    {A : N → Prop}
    (hc : D.Closed A) (hf : Covered A) (hx : MayOn R X D A) (hy : ¬ MayOn R Y D A) :
    ∃ B, (∀ n, B n → A n) ∧ FirstLoss R X Y D B := by
  let old : ULift.{u, 0} Prop → Prop := fun p => ¬ p.down
  let Q : (N → ULift.{u, 0} Prop) → Prop := fun g =>
    D.Closed (fun n => (g n).down) ∧ ¬ MayOn R Y D (fun n => (g n).down)
  have hfin : ∃ l : List N, ∀ n, ¬ old (ULift.up (A n)) → n ∈ l :=
    ⟨Classical.choose hf, fun n h => Classical.choose_spec hf n (Classical.byContradiction h)⟩
  rcases minimize_uses (A := old) (Q := Q) (f := fun n => ULift.up (A n)) ⟨hc, hy⟩ hfin with
    ⟨g, hfg, hg, hmin⟩
  have hsub : ∀ n, (g n).down → A n := by
    intro n hn
    rcases hfg n with heq | hnot
    · rw [heq] at hn
      exact hn
    · exact False.elim (hnot hn)
  refine ⟨fun n => (g n).down, hsub, hg.1, FinitePred.subset hf hsub, mayOn_subset hsub hx, hg.2, ?_⟩
  rintro C hC hCg ⟨n, hn, hCn⟩
  apply Classical.byContradiction
  intro hbad
  have hold : OlderOnly old g (fun j => ULift.up (C j)) := by
    intro j
    by_cases hcj : C j
    · left
      have heq := propext (show C j ↔ (g j).down from ⟨hCg j, fun _ => hcj⟩)
      exact congrArg ULift.up heq
    · exact Or.inr hcj
  exact hmin _ hold ⟨hC, hbad⟩ n hCn hn

/-- `FiniteTransfer R X Y` holds if and only if no `FirstLoss` occurs on
`catalogue (Allows R v)` for any `v ∈ X`. -/
theorem finiteTransfer_iff_no_firstLoss (R : Law P V) (X Y : V → Prop) :
    FiniteTransfer R X Y ↔
      ∀ v, X v → ∀ A, ¬ FirstLoss R X Y (catalogue (Allows R v)) A := by
  rw [finiteTransfer_iff R X Y]
  constructor
  · intro h v hv A hfl
    exact hfl.lost (h v hv A hfl.closed hfl.finite)
  · intro hno v hv A hc hf
    exact Classical.byContradiction fun hnotY => by
      rcases catalogue_feasible (Allows R v) with ⟨g, hg⟩
      have hx : MayOn R X (catalogue (Allows R v)) A :=
        ⟨v, hv, g, fun n _ => hg n⟩
      rcases exists_firstLoss hc hf hx hnotY with ⟨B, _, hfl⟩
      exact hno v hv B hfl

/-- `FiniteTransfer R X Y` holds if and only if no `FirstLoss` occurs on any
well-founded open-input diagram `E` in `Type u`. -/
theorem finiteTransfer_iff_no_loss_anywhere (R : Law P V) (X Y : V → Prop) :
    FiniteTransfer R X Y ↔
      ∀ (M : Type u) (E : Diagram (OpenPorts P) M),
        WellFounded E.Earlier → ∀ A, ¬ FirstLoss R X Y E A := by
  constructor
  · intro htr M E hw A hfl
    exact hfl.lost (htr.mayOn hw hfl.closed hfl.finite hfl.before)
  · intro hno
    exact (finiteTransfer_iff_no_firstLoss R X Y).mpr fun v _ A =>
      hno _ (catalogue (Allows R v)) (catalogue_wf (Allows R v)) A

/-- A maximal node of `A` in `D`: `n ∈ A` has no downstream dependent inside `A`. -/
def Last (D : Diagram P N) (A : N → Prop) (n : N) : Prop :=
  A n ∧ ∀ m, A m → ¬ D.Earlier n m

/-- On a rooted, well-founded diagram, `D.root` is the unique `Last` node of the full
node set `fun _ => True` (without assuming `N` finite), bridging root-deleted cuts
directly to `FirstLoss.last_barrier`. -/
theorem last_univ_iff_root {D : Diagram P N} (hroot : D.Rooted)
    (hw : WellFounded D.Earlier) (n : N) :
    Last D (fun _ => True) n ↔ n = D.root := by
  constructor
  · intro hlast
    rcases hroot n with ⟨p, hp⟩
    cases hp with
    | root => rfl
    | @down m _ _ i =>
      exact False.elim (hlast.2 m True.intro ⟨i, rfl⟩)
  · rintro rfl
    refine ⟨True.intro, fun m _ hrm => ?_⟩
    cases D.eq_root_or_transGen_earlier hroot m with
    | inl hmr =>
      cases hmr
      exact not_transGen_self hw D.root (Relation.TransGen.single hrm)
    | inr hlt =>
      exact not_transGen_self hw D.root
        (Relation.TransGen.trans (Relation.TransGen.single hrm) hlt)

/-- Removing any `Last` node from a prerequisite-closed set preserves closure. -/
theorem closed_without_last {D : Diagram P N} {A : N → Prop} {n : N}
    (hc : D.Closed A) (hlast : Last D A n) :
    D.Closed (fun m => A m ∧ m ≠ n) := by
  intro m hm i
  refine ⟨hc m hm.1 i, fun hEq => ?_⟩
  exact hlast.2 m hm.1 ⟨i, hEq⟩

/-- In a well-founded diagram, every node `o` in a finitely covered set `A` either is
already a `Last` node of `A` or reaches some `Last` node of `A` along a positive-length
dependency chain. -/
theorem exists_last_from {D : Diagram P N} (hw : WellFounded D.Earlier)
    {A : N → Prop} (hf : Covered A) {o : N} (ho : A o) :
    ∃ n, Last D A n ∧ (n = o ∨ Relation.TransGen D.Earlier o n) := by
  rcases hf with ⟨l, hl⟩
  let Sub : N → Prop := fun m => A m ∧ (m = o ∨ Relation.TransGen D.Earlier o m)
  have hfin : FinitePred Sub := ⟨l, fun m ⟨hAm, _⟩ => hl m hAm⟩
  have hne : ∃ m, Sub m := ⟨o, ho, Or.inl rfl⟩
  rcases hfin.exists_maximal (Relation.TransGen D.Earlier) hne
      (not_transGen_self hw) (fun h1 h2 => Relation.TransGen.trans h1 h2) with
    ⟨n, ⟨hAn, hreach⟩, hmax⟩
  refine ⟨n, ⟨hAn, fun m hAm hnm => ?_⟩, hreach⟩
  have hSubm : Sub m := by
    refine ⟨hAm, Or.inr ?_⟩
    cases hreach with
    | inl hno =>
      rw [hno] at hnm
      exact Relation.TransGen.single hnm
    | inr hon =>
      exact Relation.TransGen.tail hon hnm
  exact hmax m hSubm (Relation.TransGen.single hnm)

/-- Every nonempty finitely covered set in a well-founded diagram has at least one `Last`
node (not necessarily unique). -/
theorem exists_last_of_nonempty {D : Diagram P N} (hw : WellFounded D.Earlier)
    {A : N → Prop} (hf : Covered A) (hne : ∃ o, A o) :
    ∃ n, Last D A n := by
  rcases hne with ⟨o, ho⟩
  rcases exists_last_from hw hf ho with ⟨n, hlast, _⟩
  exact ⟨n, hlast⟩

/-- Removing any `Last` node from a `FirstLoss` still supports `X`. -/
theorem FirstLoss.before_without_last {R : Law P V} {X Y : V → Prop}
    {D : Diagram (OpenPorts P) N} {A : N → Prop}
    (hfl : FirstLoss R X Y D A) {n : N} (_hlast : Last D A n) :
    MayOn R X D (fun m => A m ∧ m ≠ n) :=
  mayOn_subset (fun _ hm => hm.1) hfl.before

/-- Removing any `Last` node from a `FirstLoss` restores feasibility under `Y`. -/
theorem FirstLoss.after_without_last {R : Law P V} {X Y : V → Prop}
    {D : Diagram (OpenPorts P) N} {A : N → Prop}
    (hfl : FirstLoss R X Y D A) {n : N} (hlast : Last D A n) :
    MayOn R Y D (fun m => A m ∧ m ≠ n) :=
  hfl.minimal (fun m => A m ∧ m ≠ n) (closed_without_last hfl.closed hlast)
    (fun _ hm => hm.1) ⟨n, hlast.1, fun h => h.2 rfl⟩

/-- One-step obstruction at any `Last` node `n` of a `FirstLoss`: for every `y ∈ Y` and
every `pin R y`-run `g` on `A \ {n}`, no value `z` satisfies the local step at `n`. -/
theorem FirstLoss.last_no_extension {R : Law P V} {X Y : V → Prop}
    {D : Diagram (OpenPorts P) N} {A : N → Prop}
    (hfl : FirstLoss R X Y D A) {n : N} (hlast : Last D A n)
    {y : V} (hy : Y y) {g : N → V} (hg : D.RunsOn (pin R y) (fun m => A m ∧ m ≠ n) g) :
    ¬ ∃ z, pin R y (D.op n) (fun i => g (D.src n i)) z := by
  rintro ⟨z, hz⟩
  refine hfl.lost ⟨y, hy, replace g n z, fun m hAm => ?_⟩
  have hsrc : (fun i => replace g n z (D.src m i)) = (fun i => g (D.src m i)) :=
    funext fun i => replace_other g z fun hEq => hlast.2 m hAm ⟨i, hEq⟩
  by_cases hmn : m = n
  · cases hmn
    rw [hsrc, replace_self]
    exact hz
  · rw [hsrc, replace_other g z hmn]
    exact hg m ⟨hAm, hmn⟩

private theorem pin_none_self {R : Law P V} {y : V} {op : Option S}
    (hop : op = none) (inp : OpenPorts P op → V) :
    pin R y op inp y := by
  cases hop
  rfl

/-- No `Last` node of a `FirstLoss` can be an open input slot `none`: it must apply a
real constructor `some a`. -/
theorem FirstLoss.last_op_some {R : Law P V} {X Y : V → Prop}
    {D : Diagram (OpenPorts P) N} {A : N → Prop}
    (hfl : FirstLoss R X Y D A) {n : N} (hlast : Last D A n) :
    ∃ a : S, D.op n = some a := by
  cases hop : D.op n with
  | none =>
    rcases hfl.after_without_last hlast with ⟨y, hy, g, hg⟩
    exact False.elim
      (hfl.last_no_extension hlast hy hg ⟨y, pin_none_self hop (fun i => g (D.src n i))⟩)
  | some a =>
    exact ⟨a, rfl⟩

/-- At any `Last` node `n` of a `FirstLoss`, `X` supplies a run on `A \ {n}` together
with a valid local step value at `n`. -/
theorem FirstLoss.last_before_has_extension {R : Law P V} {X Y : V → Prop}
    {D : Diagram (OpenPorts P) N} {A : N → Prop}
    (hfl : FirstLoss R X Y D A) {n : N} (hlast : Last D A n) :
    ∃ x, X x ∧ ∃ g, D.RunsOn (pin R x) (fun m => A m ∧ m ≠ n) g ∧
      ∃ z, pin R x (D.op n) (fun i => g (D.src n i)) z := by
  rcases hfl.before with ⟨x, hx, g, hg⟩
  exact ⟨x, hx, g, fun m hm => hg m hm.1, g n, hg n hlast.1⟩

/-- Combined one-step obstruction at any `Last` node `n` of a `FirstLoss`:
removing `n` yields a closed set `B := fun m => A m ∧ m ≠ n` supporting both `X` and `Y`;
`n` is a genuine constructor node `D.op n = some a`; under `X`, some `B`-run extends across
`n`; yet under `Y`, no `y ∈ Y` and `B`-run `g` can extend by any value `z` at `n`. -/
theorem FirstLoss.last_barrier {R : Law P V} {X Y : V → Prop}
    {D : Diagram (OpenPorts P) N} {A : N → Prop}
    (hfl : FirstLoss R X Y D A) {n : N} (hlast : Last D A n) :
    let B : N → Prop := fun m => A m ∧ m ≠ n
    D.Closed B ∧
    MayOn R X D B ∧
    MayOn R Y D B ∧
    (∃ a : S, D.op n = some a) ∧
    (∃ x, X x ∧ ∃ g, D.RunsOn (pin R x) B g ∧
      ∃ z, pin R x (D.op n) (fun i => g (D.src n i)) z) ∧
    (∀ y, Y y → ∀ g, D.RunsOn (pin R y) B g →
      ¬ ∃ z, pin R y (D.op n) (fun i => g (D.src n i)) z) :=
  ⟨closed_without_last hfl.closed hlast,
   hfl.before_without_last hlast,
   hfl.after_without_last hlast,
   hfl.last_op_some hlast,
   hfl.last_before_has_extension hlast,
   fun _ hy _ hg => hfl.last_no_extension hlast hy hg⟩

private theorem pin_change_of_ne_none {R : Law P V} {x y : V}
    {op : Option S} (hop : op ≠ none) {inp : OpenPorts P op → V} {v : V}
    (h : pin R x op inp v) : pin R y op inp v := by
  cases op with
  | none => exact False.elim (hop rfl)
  | some _ => exact h

/-- When `Y` is nonempty, every `FirstLoss` contains at least one open input node `none`
(otherwise any `X`-run on `A` would already be a valid `pin R y`-run for any `y ∈ Y`). -/
theorem FirstLoss.exists_open_input {R : Law P V} {X Y : V → Prop}
    {D : Diagram (OpenPorts P) N} {A : N → Prop}
    (hfl : FirstLoss R X Y D A) (hY : ∃ y, Y y) :
    ∃ o, A o ∧ D.op o = none :=
  Classical.byContradiction fun hno => by
    rcases hY with ⟨y, hy⟩
    rcases hfl.before with ⟨x, _, g, hg⟩
    refine hfl.lost ⟨y, hy, g, fun m hAm => ?_⟩
    have hne : D.op m ≠ none := fun hop => hno ⟨m, hAm, hop⟩
    exact pin_change_of_ne_none hne (hg m hAm)

/-- Under well-foundedness of `D.Earlier` and nonemptiness of `Y`, every `FirstLoss`
contains an open input `o` and a `Last` node `n` reachable from `o` along a positive-length
prerequisite chain `Relation.TransGen D.Earlier o n`. Neither `o` nor `n` need be unique,
and not every `Last` node need lie downstream of an open input. -/
theorem FirstLoss.exists_open_chain_to_last {R : Law P V} {X Y : V → Prop}
    {D : Diagram (OpenPorts P) N} {A : N → Prop}
    (hfl : FirstLoss R X Y D A) (hw : WellFounded D.Earlier) (hY : ∃ y, Y y) :
    ∃ o n, A o ∧ D.op o = none ∧ Last D A n ∧ Relation.TransGen D.Earlier o n := by
  rcases hfl.exists_open_input hY with ⟨o, hAo, hop⟩
  rcases exists_last_from hw hfl.finite hAo with ⟨n, hlast, hreach⟩
  refine ⟨o, n, hAo, hop, hlast, ?_⟩
  cases hreach with
  | inl hno =>
    rcases hfl.last_op_some hlast with ⟨a, hna⟩
    rw [hno, hop] at hna
    cases hna
  | inr hon =>
    exact hon

end Intrinsic.Formation
