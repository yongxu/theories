import JointSupply

/-!
# Frontier: Incremental Generation of Real Frontier Supplies on a Diagram

Rather than handing a downstream layer an abstract preset supply `X : (I → V) → Prop`,
this module derives how the real correlated boundary supply `D.atCut ha R` on a fixed
formation diagram `D : Diagram P N` is generated stage by stage along downward-closed
cuts `A ⊆ B`.

- `D.Frontier A` collects the source nodes in `A` that directly feed at least one node
  outside `A` (nodes rather than edges), and `D.atCut ha R` collects the correlated
  frontier tuples realized by local `R`-runs restricted to `{n // A n}` — without
  assuming `V`, the frontier, or any port type is nonempty or finite.
- For any strict expansion `A ⊆ B` witnessed by `r : Added A B`, `D.layer hb r` builds
  the incremental `NamedPorts P (D.Frontier A)` diagram over `Sum (D.Frontier A) (Added A B)`
  and `D.taps hab` selects the new frontier `D.Frontier B`. Well-foundedness of `D.Earlier`
  descends directly to `(D.layer hb r).Earlier` (`layer_wf`).
- `route_atCut` proves unconditionally (without well-foundedness) that routing the cut
  supply `D.atCut ha R` through `D.layer hb r` to `D.taps hab` recovers `D.atCut hb R`
  exactly. Combining `route_atCut`, `layer_wf`, and `Diagram.route_exact` yields the
  exact incremental invariant update `update_atCut` on `jointLower R (D.atCut · R)`.
- `empty_atCut` and `full_atCut` anchor the empty cut (admitting every vacuous tuple
  even when `V` is empty) and the full cut (equivalent to `D.Feasible R`).
-/

set_option autoImplicit false

namespace Intrinsic.Formation.Diagram

universe u

variable {S V N : Type u} {P : S → Type u}

/-- Source nodes in a cut `A` that feed directly into at least one node outside `A`. -/
abbrev Frontier (D : Diagram P N) (A : N → Prop) : Type u :=
  {n : N // A n ∧ ∃ m, ¬A m ∧ D.Earlier n m}

/-- Newly added nodes in a cut expansion from `A` to `B`. -/
abbrev Added (A B : N → Prop) : Type u :=
  {n : N // B n ∧ ¬A n}

/-- Correlated frontier tuples realized by valid `R`-assignments on a downward-closed
cut `A` of `D`. Values are assigned only on `{n // A n}`, so an empty cut admits the
vacuous tuple even when `V` is empty. -/
def atCut (D : Diagram P N) {A : N → Prop} (ha : D.Closed A) (R : Law P V)
    (x : D.Frontier A → V) : Prop :=
  ∃ f : {n // A n} → V,
    (∀ n : {n // A n}, R (D.op n.val) (fun i => f ⟨D.src n.val i, ha n.val n.property i⟩) (f n)) ∧
    ∀ j, x j = f ⟨j.val, j.property.1⟩

/-- Place a node `n` in `B` that reaches outside `A` whenever it lies in `A`: into the
old frontier `D.Frontier A` if `A n.val`, or into the added slice `Added A B` otherwise. -/
private noncomputable def pick (D : Diagram P N) {A B : N → Prop}
    (n : {n // B n}) (hfr : A n.val → ∃ m, ¬A m ∧ D.Earlier n.val m) :
    Sum (D.Frontier A) (Added A B) :=
  open Classical in
  if hs : A n.val then
    .inl ⟨n.val, hs, hfr hs⟩
  else
    .inr ⟨n.val, n.property, hs⟩

/-- Forgetful projection from nodes of an incremental layer back to nodes of `D`. -/
private def nodeVal (D : Diagram P N) {A B : N → Prop} :
    Sum (D.Frontier A) (Added A B) → N
  | .inl j => j.val
  | .inr n => n.val

private theorem nodeVal_pick (D : Diagram P N) {A B : N → Prop}
    (n : {n // B n}) (hfr : A n.val → ∃ m, ¬A m ∧ D.Earlier n.val m) :
    D.nodeVal (D.pick n hfr) = n.val := by
  unfold pick
  cases Classical.em (A n.val) with
  | inl hs =>
    rewrite [dif_pos hs]
    rfl
  | inr hs =>
    rewrite [dif_neg hs]
    rfl

/-- Incremental layer diagram for a strict expansion from `A` to a downward-closed `B`
containing `r : Added A B`. Old frontier nodes become zero-port named inputs `.inl j`,
while added nodes retain their constructors from `D` and wire each prerequisite via `pick`. -/
noncomputable def layer (D : Diagram P N) {A B : N → Prop}
    (hb : D.Closed B) (r : Added A B) :
    Diagram (NamedPorts P (D.Frontier A)) (Sum (D.Frontier A) (Added A B)) where
  root := .inr r
  op := fun
    | .inl j => .inl j
    | .inr n => .inr (D.op n.val)
  src := fun
    | .inl _ => fun e => PEmpty.elim e
    | .inr n => fun i =>
      D.pick ⟨D.src n.val i, hb n.val n.property.1 i⟩
        (fun _ => ⟨n.val, n.property.2, i, rfl⟩)

/-- Output taps selecting the new frontier `D.Frontier B` inside the incremental layer
`Sum (D.Frontier A) (Added A B)`. -/
noncomputable def taps (D : Diagram P N) {A B : N → Prop} (hab : ∀ n, A n → B n) :
    D.Frontier B → Sum (D.Frontier A) (Added A B) :=
  fun j =>
    D.pick ⟨j.val, j.property.1⟩ fun _ =>
      Exists.elim j.property.2 fun m h => ⟨m, fun hm => h.1 (hab m hm), h.2⟩

/-- Well-foundedness of `D.Earlier` descends along `nodeVal` to every incremental layer. -/
theorem layer_wf (D : Diagram P N) {A B : N → Prop}
    (hb : D.Closed B) (r : Added A B) (hw : WellFounded D.Earlier) :
    WellFounded (D.layer hb r).Earlier := by
  let proj : Sum (D.Frontier A) (Added A B) → N := D.nodeVal
  have hsub : Subrelation (D.layer hb r).Earlier (InvImage D.Earlier proj) := by
    intro u v huv
    cases v with
    | inl _ =>
      rcases huv with ⟨e, _⟩
      exact PEmpty.elim e
    | inr n =>
      rcases huv with ⟨i, rfl⟩
      change D.Earlier (D.nodeVal ((D.layer hb r).src (.inr n) i)) n.val
      exact ⟨i, (D.nodeVal_pick ⟨D.src n.val i, hb n.val n.property.1 i⟩
        (fun _ => ⟨n.val, n.property.2, i, rfl⟩)).symm⟩
  exact Subrelation.wf hsub (InvImage.wf proj hw)

/-- Splice a local run `f` on `A` with a layer run `g` on `Added A B` into an assignment
on `{n // B n}`. -/
private noncomputable def joinVal (D : Diagram P N) {A B : N → Prop}
    (f : {n // A n} → V) (g : Sum (D.Frontier A) (Added A B) → V)
    (n : {n // B n}) : V :=
  open Classical in
  if hA : A n.val then
    f ⟨n.val, hA⟩
  else
    g (.inr ⟨n.val, n.property, hA⟩)

private theorem joinVal_of_A (D : Diagram P N) {A B : N → Prop}
    (f : {n // A n} → V) (g : Sum (D.Frontier A) (Added A B) → V)
    (n : {n // B n}) (hA : A n.val) :
    D.joinVal f g n = f ⟨n.val, hA⟩ := by
  unfold joinVal
  rewrite [dif_pos hA]
  rfl

private theorem joinVal_of_not_A (D : Diagram P N) {A B : N → Prop}
    (f : {n // A n} → V) (g : Sum (D.Frontier A) (Added A B) → V)
    (n : {n // B n}) (hA : ¬A n.val) :
    D.joinVal f g n = g (.inr ⟨n.val, n.property, hA⟩) := by
  unfold joinVal
  rewrite [dif_neg hA]
  rfl

private theorem pick_lookup (D : Diagram P N) {A B : N → Prop}
    (f : {n // A n} → V) (g : Sum (D.Frontier A) (Added A B) → V)
    (hgl : ∀ j : D.Frontier A, g (.inl j) = f ⟨j.val, j.property.1⟩)
    (n : {n // B n}) (hfr : A n.val → ∃ m, ¬A m ∧ D.Earlier n.val m) :
    g (D.pick n hfr) = D.joinVal f g n := by
  unfold pick
  cases Classical.em (A n.val) with
  | inl hA =>
    rewrite [dif_pos hA, D.joinVal_of_A f g n hA]
    exact hgl ⟨n.val, hA, hfr hA⟩
  | inr hA =>
    rewrite [dif_neg hA, D.joinVal_of_not_A f g n hA]
    rfl

private theorem taps_lookup (D : Diagram P N) {A B : N → Prop} (hab : ∀ n, A n → B n)
    (f : {n // A n} → V) (g : Sum (D.Frontier A) (Added A B) → V)
    (hgl : ∀ j : D.Frontier A, g (.inl j) = f ⟨j.val, j.property.1⟩)
    (j : D.Frontier B) :
    g (D.taps hab j) = D.joinVal f g ⟨j.val, j.property.1⟩ :=
  D.pick_lookup f g hgl ⟨j.val, j.property.1⟩
    (fun _ => Exists.elim j.property.2 fun m h => ⟨m, fun hm => h.1 (hab m hm), h.2⟩)

/-- Project an assignment `f` on `{n // B n}` onto the incremental layer nodes. -/
private def projVal (D : Diagram P N) {A B : N → Prop} (hab : ∀ n, A n → B n)
    (f : {n // B n} → V) : Sum (D.Frontier A) (Added A B) → V
  | .inl j => f ⟨j.val, hab j.val j.property.1⟩
  | .inr n => f ⟨n.val, n.property.1⟩

private theorem projVal_pick (D : Diagram P N) {A B : N → Prop} (hab : ∀ n, A n → B n)
    (f : {n // B n} → V) (n : {n // B n})
    (hfr : A n.val → ∃ m, ¬A m ∧ D.Earlier n.val m) :
    D.projVal hab f (D.pick n hfr) = f n := by
  rcases n with ⟨n, _⟩
  unfold pick
  cases Classical.em (A n) with
  | inl hA =>
    rewrite [dif_pos hA]
    rfl
  | inr hA =>
    rewrite [dif_neg hA]
    rfl

/-- Routing the realized frontier supply at cut `A` through the incremental layer
`D.layer hb r` to the new frontier taps `D.taps hab` recovers the exact realized
frontier supply at cut `B` (with no well-foundedness, nonemptiness, or finiteness
assumptions). -/
theorem route_atCut (D : Diagram P N) {A B : N → Prop}
    (ha : D.Closed A) (hb : D.Closed B) (hab : ∀ n, A n → B n) (r : Added A B)
    (R : Law P V) :
    (D.layer hb r).route (D.taps hab) R (D.atCut ha R) = D.atCut hb R := by
  funext z
  apply propext
  constructor
  · rintro ⟨x, ⟨f, hf, hxf⟩, g, hg, hzg⟩
    have hgl : ∀ j : D.Frontier A, g (.inl j) = f ⟨j.val, j.property.1⟩ := fun j =>
      have hgx : g (.inl j) = x j := hg (.inl j)
      hgx.trans (hxf j)
    refine ⟨D.joinVal f g, ?_, fun j => (hzg j).trans (D.taps_lookup hab f g hgl j)⟩
    intro n
    cases Classical.em (A n.val) with
    | inl hA =>
      have hargs :
          (fun i => D.joinVal f g ⟨D.src n.val i, hb n.val n.property i⟩) =
            fun i => f ⟨D.src n.val i, ha n.val hA i⟩ :=
        funext fun i => D.joinVal_of_A f g ⟨D.src n.val i, hb n.val n.property i⟩ (ha n.val hA i)
      rw [hargs, D.joinVal_of_A f g n hA]
      exact hf ⟨n.val, hA⟩
    | inr hA =>
      let n' : Added A B := ⟨n.val, n.property, hA⟩
      have hargs :
          (fun i => D.joinVal f g ⟨D.src n.val i, hb n.val n.property i⟩) =
            fun i => g ((D.layer hb r).src (.inr n') i) :=
        funext fun i => (D.pick_lookup f g hgl ⟨D.src n.val i, hb n.val n.property i⟩
          (fun _ => ⟨n.val, hA, i, rfl⟩)).symm
      rw [hargs, D.joinVal_of_not_A f g n hA]
      exact hg (.inr n')
  · rintro ⟨f, hf, hzf⟩
    refine ⟨fun j => f ⟨j.val, hab j.val j.property.1⟩,
      ⟨fun n => f ⟨n.val, hab n.val n.property⟩,
        fun n => hf ⟨n.val, hab n.val n.property⟩,
        fun _ => rfl⟩,
      D.projVal hab f, ?_, ?_⟩
    · intro u
      cases u with
      | inl _ => exact rfl
      | inr n =>
        change R (D.op n.val)
          (fun i => D.projVal hab f ((D.layer hb r).src (.inr n) i))
          (f ⟨n.val, n.property.1⟩)
        have hargs :
            (fun i => D.projVal hab f ((D.layer hb r).src (.inr n) i)) =
              fun i => f ⟨D.src n.val i, hb n.val n.property.1 i⟩ :=
          funext fun i => D.projVal_pick hab f ⟨D.src n.val i, hb n.val n.property.1 i⟩
            (fun _ => ⟨n.val, n.property.2, i, rfl⟩)
        exact (congrArg (fun k : P (D.op n.val) → V =>
          R (D.op n.val) k (f ⟨n.val, n.property.1⟩)) hargs).mpr (hf ⟨n.val, n.property.1⟩)
    · intro j
      exact (hzf j).trans (D.projVal_pick hab f ⟨j.val, j.property.1⟩
        (fun _ => Exists.elim j.property.2 fun m h => ⟨m, fun hm => h.1 (hab m hm), h.2⟩)).symm

/-- Incremental invariant update on a well-founded diagram: routing the `jointLower`
closure at cut `A` through `D.layer hb r` to `D.taps hab` and re-closing reproduces
the exact `jointLower` closure at cut `B`. -/
theorem update_atCut (D : Diagram P N) {A B : N → Prop}
    (ha : D.Closed A) (hb : D.Closed B) (hab : ∀ n, A n → B n) (r : Added A B)
    (R : Law P V) (hw : WellFounded D.Earlier) :
    jointLower R ((D.layer hb r).route (D.taps hab) R (jointLower R (D.atCut ha R))) =
      jointLower R (D.atCut hb R) := by
  rw [(D.layer hb r).route_exact (D.taps hab) (D.layer_wf hb r hw) R (D.atCut ha R),
    D.route_atCut ha hb hab r R]

/-- Base case: at the empty cut, the frontier is empty and `atCut` admits every
(vacuous) frontier assignment, even when `V` is empty. -/
theorem empty_atCut (D : Diagram P N) (R : Law P V) :
    ∀ x, D.atCut (A := fun _ => False) (fun _ h _ => False.elim h) R x :=
  fun _ => ⟨fun n => False.elim n.property, fun n => False.elim n.property,
    fun j => False.elim j.property.1⟩

/-- Final case: at the full cut, existence of a realized frontier tuple coincides
with feasibility of the entire diagram `D` under `R`. -/
theorem full_atCut (D : Diagram P N) (R : Law P V) :
    (∃ x, D.atCut (A := fun _ => True) (fun _ _ _ => True.intro) R x) ↔ D.Feasible R := by
  constructor
  · rintro ⟨_, f, hf, _⟩
    exact ⟨fun n => f ⟨n, True.intro⟩, fun n => hf ⟨n, True.intro⟩⟩
  · rintro ⟨v, hv⟩
    exact ⟨fun j => v j.val, fun n => v n.val, fun n => hv n.val, fun _ => rfl⟩

end Intrinsic.Formation.Diagram
