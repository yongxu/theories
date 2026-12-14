import FirstLoss
import Splicing

/-!
# LastInputs: Single-Cone vs. Multi-Endpoint Boundaries of `FirstLoss`

This module analyzes the structural boundary of a minimal prerequisite-closed failure
set `FirstLoss R X Y D A`, distinguishing single-endpoint failures (converging to one
endpoint while still allowing internal branching and reconvergence) from multi-endpoint
joint conflicts without presupposing any linear log order, finite port types, finite
value carriers, `Rooted`, or decidable port equality:

- `Cone D n m := m = n ∨ Relation.TransGen D.Earlier m n` is the downward-closed
  prerequisite cone of `n` (`closed_cone`, `cone_subset_of_closed`).
- Empty-set boundary (`FirstLoss.nonempty_iff_target_nonempty`): `A` is nonempty iff
  `Y` is nonempty (when `Y` is empty, `A` is empty, so `A` has no `Last` nodes while
  `∀ n, A n → MayOn R Y D (Cone D n)` holds vacuously).
- Under `WellFounded D.Earlier` and nonemptiness of `A` (equivalently `∃ y, Y y`),
  `A` has two distinct `Last` nodes iff every individual cone `Cone D n` (`n ∈ A`)
  remains feasible under `Y` (`FirstLoss.two_last_iff_cones_feasible`,
  `FirstLoss.two_last_iff_cones_feasible_of_target`).
- For any distinct `Last` nodes `m ≠ n`, any `Y`-run `gm` on `A \ {m}` and any run `gn`
  on `A \ {n}` (as supplied by `FirstLoss.after_without_last`) must disagree at some
  **direct** input `D.src m i` of `m` lying in `A` and not being any `Last` node
  (`FirstLoss.runs_differ_at_direct_input`,
  `FirstLoss.exists_last_runs_differ_at_direct_input`). In general this forces distinct
  internal assignments rather than distinct source values in `Y`.
- Under `Determinate R` and `WellFounded D.Earlier`, runs from the same pinned source
  value agree on the shared closed non-`Last` interior (`runsOn_unique_of_determinate`),
  forcing distinct `Last` nodes to require distinct source values in `Y`
  (`FirstLoss.last_sources_ne_of_determinate`, `FirstLoss.exists_inj_last_to_target`).
- In particular, for a well-founded upstream replacement diagram `D'`, `D'.outputs R`
  contains at most one value (`Diagram.outputs_unique_of_determinate`); hence whenever
  `D'.outputs R` is nonempty (equivalently `D'.Feasible R`), any `FirstLoss` against
  `D'.outputs R` has a unique `Last` node `l`, coincides with `Cone D l`, and already
  fails on that single cone (`FirstLoss.unique_last_and_eq_cone_of_upstream`,
  `FirstLoss.single_cone_of_feasible_upstream`).
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

variable {S : Type u} {P : S → Type u} {V N M : Type u}

/-- The prerequisite cone of `n` in `D`: `n` itself together with all nodes that
transitively feed into `n` along `D.Earlier`. -/
def Cone (D : Diagram P N) (n m : N) : Prop :=
  m = n ∨ Relation.TransGen D.Earlier m n

/-- Every node belongs to its own prerequisite cone. -/
theorem mem_cone_self (D : Diagram P N) (n : N) : Cone D n n :=
  Or.inl rfl

/-- The prerequisite cone of any node `n` is downward-closed along `D.src`. -/
theorem closed_cone (D : Diagram P N) (n : N) : D.Closed (Cone D n) := by
  intro m hm i
  right
  cases hm with
  | inl hmn =>
    cases hmn
    exact Relation.TransGen.single ⟨i, rfl⟩
  | inr hmn =>
    exact Relation.TransGen.trans (Relation.TransGen.single ⟨i, rfl⟩) hmn

private theorem closed_of_earlier {D : Diagram P N} {A : N → Prop} (hc : D.Closed A)
    {m n : N} (hn : A n) (hmn : D.Earlier m n) : A m := by
  rcases hmn with ⟨i, rfl⟩
  exact hc n hn i

private theorem closed_of_transGen {D : Diagram P N} {A : N → Prop} (hc : D.Closed A)
    {m n : N} (hmn : Relation.TransGen D.Earlier m n) : A n → A m := by
  induction hmn with
  | single h =>
    intro hn
    exact closed_of_earlier hc hn h
  | tail _ hstep ih =>
    intro hn
    exact ih (closed_of_earlier hc hn hstep)

/-- Any prerequisite-closed set `A` containing `n` contains the entire cone `Cone D n`. -/
theorem cone_subset_of_closed {D : Diagram P N} {A : N → Prop}
    (hc : D.Closed A) {n : N} (hn : A n) :
    ∀ m, Cone D n m → A m := by
  intro m hm
  cases hm with
  | inl hmn =>
    cases hmn
    exact hn
  | inr hmn =>
    exact closed_of_transGen hc hmn hn

/-- In a prerequisite-closed set `A`, no `Last` node `l` can precede any node of `A`
along a positive-length dependency chain. -/
theorem Last.not_transGen {D : Diagram P N} {A : N → Prop}
    {l : N} (hlast : Last D A l) (hc : D.Closed A) {n : N} (hn : A n) :
    ¬ Relation.TransGen D.Earlier l n := by
  intro hln
  revert hn
  induction hln with
  | single h =>
    intro hb
    exact hlast.2 _ hb h
  | tail _ hstep ih =>
    intro hc'
    exact ih (closed_of_earlier hc hc' hstep)

/-- In a prerequisite-closed set `A`, a `Last` node `l` cannot lie in `Cone D m` for any
other node `m ∈ A` with `l ≠ m`. -/
theorem Last.not_mem_cone_of_ne {D : Diagram P N} {A : N → Prop}
    {l : N} (hlast : Last D A l) (hc : D.Closed A)
    {m : N} (hm : A m) (hne : l ≠ m) :
    ¬ Cone D m l := by
  intro h
  cases h with
  | inl hlm => exact hne hlm
  | inr hlm => exact hlast.not_transGen hc hm hlm

/-- Removing all `Last` nodes from a prerequisite-closed set `A` leaves a
prerequisite-closed interior `fun k => A k ∧ ¬ Last D A k`. -/
theorem closed_non_last {D : Diagram P N} {A : N → Prop} (hc : D.Closed A) :
    D.Closed (fun k => A k ∧ ¬ Last D A k) := by
  intro k hk i
  refine ⟨hc k hk.1 i, fun hlast => ?_⟩
  exact hlast.2 k hk.1 ⟨i, rfl⟩

/-- In a well-founded diagram, if a finitely covered prerequisite-closed set `A` has a
unique `Last` node `l`, then `A` coincides pointwise with `Cone D l`. -/
theorem eq_cone_of_unique_last {D : Diagram P N} (hw : WellFounded D.Earlier)
    {A : N → Prop} (hc : D.Closed A) (hf : Covered A)
    {l : N} (hl : Last D A l) (huniq : ∀ k, Last D A k → k = l) :
    ∀ m, A m ↔ Cone D l m := by
  intro m
  constructor
  · intro hm
    rcases exists_last_from hw hf hm with ⟨k, hk, hreach⟩
    have hkl : k = l := huniq k hk
    rw [hkl] at hreach
    cases hreach with
    | inl hlm => exact Or.inl hlm.symm
    | inr hml => exact Or.inr hml
  · exact cone_subset_of_closed hc hl.1 m

/-- Empty-set boundary of `FirstLoss`: a minimal failure set `A` is nonempty if and only
if the target set `Y` is nonempty. When `Y` is empty, `A` must be empty (so `A` has no
`Last` node at all, whereas `∀ n, A n → MayOn R Y D (Cone D n)` holds vacuously). -/
theorem FirstLoss.nonempty_iff_target_nonempty {R : Law P V} {X Y : V → Prop}
    {D : Diagram (OpenPorts P) N} {A : N → Prop}
    (hfl : FirstLoss R X Y D A) :
    (∃ n, A n) ↔ (∃ y, Y y) := by
  constructor
  · rintro ⟨n, hn⟩
    have hclosedEmpty : D.Closed (fun _ : N => False) := fun _ h => False.elim h
    rcases hfl.minimal (fun _ : N => False) hclosedEmpty (fun _ h => False.elim h)
        ⟨n, hn, fun h => h⟩ with ⟨y, hy, _, _⟩
    exact ⟨y, hy⟩
  · intro hY
    rcases hfl.exists_open_input hY with ⟨o, ho, _⟩
    exact ⟨o, ho⟩

/-- Structural dichotomy for a nonempty `FirstLoss` on a well-founded diagram:
`A` has two distinct `Last` nodes if and only if every node `n ∈ A` still has a feasible
individual prerequisite cone `MayOn R Y D (Cone D n)`.
This separates single-cone failures (all feeding into one endpoint while still allowing
internal branching and reconvergence) from multi-endpoint joint conflicts without
presupposing any linear log order. (The nonemptiness hypothesis
`∃ n, A n` — equivalently `∃ y, Y y` by `FirstLoss.nonempty_iff_target_nonempty` —
rules out the vacuous empty-`A` case when `Y` is empty.) -/
theorem FirstLoss.two_last_iff_cones_feasible {R : Law P V} {X Y : V → Prop}
    {D : Diagram (OpenPorts P) N} {A : N → Prop}
    (hfl : FirstLoss R X Y D A) (hw : WellFounded D.Earlier) (hne : ∃ n, A n) :
    (∃ m n, Last D A m ∧ Last D A n ∧ m ≠ n) ↔
      (∀ n, A n → MayOn R Y D (Cone D n)) := by
  constructor
  · rintro ⟨l₁, l₂, hl₁, hl₂, hne12⟩ n hn
    refine hfl.minimal (Cone D n) (closed_cone D n)
      (cone_subset_of_closed hfl.closed hn) ?_
    by_cases h1 : l₁ = n
    · have h2 : l₂ ≠ n := fun h2 => hne12 (h1.trans h2.symm)
      exact ⟨l₂, hl₂.1, hl₂.not_mem_cone_of_ne hfl.closed hn h2⟩
    · exact ⟨l₁, hl₁.1, hl₁.not_mem_cone_of_ne hfl.closed hn h1⟩
  · intro hcones
    exact Classical.byContradiction fun hnoTwo => by
      rcases exists_last_of_nonempty hw hfl.finite hne with ⟨l, hl⟩
      have huniq : ∀ k, Last D A k → k = l := fun k hk =>
        Classical.byContradiction fun hkl => hnoTwo ⟨k, l, hk, hl, hkl⟩
      have hsub : ∀ m, A m → Cone D l m := fun m hm =>
        (eq_cone_of_unique_last hw hfl.closed hfl.finite hl huniq m).mp hm
      exact hfl.lost (mayOn_subset hsub (hcones l hl.1))

/-- Target-nonempty form of `FirstLoss.two_last_iff_cones_feasible`. -/
theorem FirstLoss.two_last_iff_cones_feasible_of_target {R : Law P V} {X Y : V → Prop}
    {D : Diagram (OpenPorts P) N} {A : N → Prop}
    (hfl : FirstLoss R X Y D A) (hw : WellFounded D.Earlier) (hY : ∃ y, Y y) :
    (∃ m n, Last D A m ∧ Last D A n ∧ m ≠ n) ↔
      (∀ n, A n → MayOn R Y D (Cone D n)) :=
  hfl.two_last_iff_cones_feasible hw (hfl.nonempty_iff_target_nonempty.mpr hY)

private theorem pin_change_of_ne_none {R : Law P V} {x y : V}
    {op : Option S} (hop : op ≠ none) {inp : OpenPorts P op → V} {v : V}
    (h : pin R x op inp v) : pin R y op inp v := by
  cases op with
  | none => exact False.elim (hop rfl)
  | some _ => exact h

/-- Direct-input divergence for distinct `Last` nodes of a `FirstLoss`:
given any `Y`-run `gm` on `A \ {m}` (with `ym ∈ Y`) and any run `gn` on `A \ {n}`
(with `m ≠ n`, e.g. from `FirstLoss.after_without_last` at another `Last` node `n`),
`gm` and `gn` must disagree at some **direct** input port `i` of `m`. Moreover, that
disagreement node `D.src m i` lies in `A` and is not any `Last` node of `A`. -/
theorem FirstLoss.runs_differ_at_direct_input {R : Law P V} {X Y : V → Prop}
    {D : Diagram (OpenPorts P) N} {A : N → Prop}
    (hfl : FirstLoss R X Y D A)
    {m n : N} (hm : Last D A m) (hne : m ≠ n)
    {ym yn : V} (hym : Y ym)
    {gm gn : N → V}
    (hgm : D.RunsOn (pin R ym) (fun k => A k ∧ k ≠ m) gm)
    (hgn : D.RunsOn (pin R yn) (fun k => A k ∧ k ≠ n) gn) :
    ∃ i : OpenPorts P (D.op m),
      A (D.src m i) ∧ ¬ Last D A (D.src m i) ∧ gm (D.src m i) ≠ gn (D.src m i) := by
  have hdiff : ∃ i : OpenPorts P (D.op m), gm (D.src m i) ≠ gn (D.src m i) :=
    Classical.byContradiction fun hno => by
      have hsrc : (fun i => gn (D.src m i)) = (fun i => gm (D.src m i)) :=
        funext fun i => (Classical.byContradiction fun h => hno ⟨i, h⟩).symm
      rcases hfl.last_op_some hm with ⟨_, hop⟩
      have hneNone : D.op m ≠ none := fun h => by
        rw [h] at hop
        cases hop
      have hstep : pin R ym (D.op m) (fun i => gn (D.src m i)) (gn m) :=
        pin_change_of_ne_none hneNone (hgn m ⟨hm.1, hne⟩)
      rw [hsrc] at hstep
      exact hfl.last_no_extension hm hym hgm ⟨gn m, hstep⟩
  rcases hdiff with ⟨i, hi⟩
  refine ⟨i, hfl.closed m hm.1 i, ?_, hi⟩
  intro hlastSrc
  exact hlastSrc.2 m hm.1 ⟨i, rfl⟩

/-- Extracting one `Y`-run on `A \ {m}` for each `Last` node `m` via
`FirstLoss.after_without_last`, distinct `Last` nodes necessarily yield distinct
internal runs (disagreeing at a non-`Last` direct input in `A`). Without `Determinate R`,
this forces distinct internal assignments without forcing distinct source values in `Y`. -/
theorem FirstLoss.exists_last_runs_differ_at_direct_input {R : Law P V} {X Y : V → Prop}
    {D : Diagram (OpenPorts P) N} {A : N → Prop}
    (hfl : FirstLoss R X Y D A) :
    ∃ (y : {m // Last D A m} → V) (g : {m // Last D A m} → N → V),
      (∀ m, Y (y m) ∧ D.RunsOn (pin R (y m)) (fun k => A k ∧ k ≠ m.val) (g m)) ∧
      ∀ m n : {m // Last D A m}, m ≠ n →
        ∃ i : OpenPorts P (D.op m.val),
          A (D.src m.val i) ∧ ¬ Last D A (D.src m.val i) ∧
            g m (D.src m.val i) ≠ g n (D.src m.val i) := by
  let y : {m // Last D A m} → V := fun m => Classical.choose (hfl.after_without_last m.property)
  have hy : ∀ m : {m // Last D A m},
      Y (y m) ∧ ∃ g, D.RunsOn (pin R (y m)) (fun k => A k ∧ k ≠ m.val) g :=
    fun m => Classical.choose_spec (hfl.after_without_last m.property)
  let g : {m // Last D A m} → N → V := fun m => Classical.choose (hy m).2
  have hg : ∀ m : {m // Last D A m},
      D.RunsOn (pin R (y m)) (fun k => A k ∧ k ≠ m.val) (g m) :=
    fun m => Classical.choose_spec (hy m).2
  refine ⟨y, g, fun m => ⟨(hy m).1, hg m⟩, fun m n hmn => ?_⟩
  have hne : m.val ≠ n.val := by
    rcases m with ⟨m', hm'⟩
    rcases n with ⟨n', hn'⟩
    intro hEq
    cases hEq
    exact hmn rfl
  exact hfl.runs_differ_at_direct_input m.property hne (hy m).1 (hg m) (hg n)

/-- Under a determinate law on a well-founded diagram, any two local runs on the same
prerequisite-closed subset agree at every node of that subset. -/
theorem runsOn_unique_of_determinate {D : Diagram P N} (hw : WellFounded D.Earlier)
    {R : Law P V} (hd : Determinate R) {B : N → Prop} (hc : D.Closed B)
    {g₁ g₂ : N → V} (hg₁ : D.RunsOn R B g₁) (hg₂ : D.RunsOn R B g₂) :
    ∀ k, B k → g₁ k = g₂ k := by
  intro k
  refine hw.induction (C := fun x => B x → g₁ x = g₂ x) k ?_
  intro x ih hx
  have hsrc : (fun i => g₁ (D.src x i)) = (fun i => g₂ (D.src x i)) :=
    funext fun i => ih (D.src x i) ⟨i, rfl⟩ (hc x hx i)
  have h1 := hg₁ x hx
  rw [hsrc] at h1
  exact hd h1 (hg₂ x hx)

/-- Under a determinate law on a well-founded diagram, any two runs on `A \ {m}` and
`A \ {n}` for distinct `Last` nodes `m ≠ n` of a `FirstLoss` (with `ym ∈ Y`) must be
pinned to distinct source values `ym ≠ yn`. -/
theorem FirstLoss.last_sources_ne_of_determinate {R : Law P V} {X Y : V → Prop}
    {D : Diagram (OpenPorts P) N} {A : N → Prop}
    (hfl : FirstLoss R X Y D A) (hw : WellFounded D.Earlier) (hd : Determinate R)
    {m n : N} (hm : Last D A m) (hn : Last D A n) (hne : m ≠ n)
    {ym yn : V} (hym : Y ym)
    {gm gn : N → V}
    (hgm : D.RunsOn (pin R ym) (fun k => A k ∧ k ≠ m) gm)
    (hgn : D.RunsOn (pin R yn) (fun k => A k ∧ k ≠ n) gn) :
    ym ≠ yn := by
  intro hyEq
  rw [← hyEq] at hgn
  rcases hfl.runs_differ_at_direct_input hm hne hym hgm hgn with ⟨i, hAi, hnotLast, hdiff⟩
  have hgm' : D.RunsOn (pin R ym) (fun k => A k ∧ ¬ Last D A k) gm :=
    fun k hk => hgm k ⟨hk.1, fun hEq => by rw [hEq] at hk; exact hk.2 hm⟩
  have hgn' : D.RunsOn (pin R ym) (fun k => A k ∧ ¬ Last D A k) gn :=
    fun k hk => hgn k ⟨hk.1, fun hEq => by rw [hEq] at hk; exact hk.2 hn⟩
  exact hdiff (runsOn_unique_of_determinate hw (pin_determinate hd ym)
    (closed_non_last hfl.closed) hgm' hgn' (D.src m i) ⟨hAi, hnotLast⟩)

/-- Under a determinate law on a well-founded diagram, the `Last` nodes of a `FirstLoss`
inject into the target set `Y`. -/
theorem FirstLoss.exists_inj_last_to_target {R : Law P V} {X Y : V → Prop}
    {D : Diagram (OpenPorts P) N} {A : N → Prop}
    (hfl : FirstLoss R X Y D A) (hw : WellFounded D.Earlier) (hd : Determinate R) :
    ∃ f : {n // Last D A n} → V,
      (∀ n, Y (f n)) ∧ ∀ i j, f i = f j → i = j := by
  let f : {n // Last D A n} → V := fun m => Classical.choose (hfl.after_without_last m.property)
  have hf : ∀ m : {n // Last D A n},
      Y (f m) ∧ ∃ g, D.RunsOn (pin R (f m)) (fun k => A k ∧ k ≠ m.val) g :=
    fun m => Classical.choose_spec (hfl.after_without_last m.property)
  refine ⟨f, fun m => (hf m).1, ?_⟩
  rintro ⟨m, hm⟩ ⟨n, hn⟩ hij
  have hmn : m = n := Classical.byContradiction fun hne => by
    rcases (hf ⟨m, hm⟩).2 with ⟨gm, hgm⟩
    rcases (hf ⟨n, hn⟩).2 with ⟨gn, hgn⟩
    exact hfl.last_sources_ne_of_determinate hw hd hm hn hne
      (hf ⟨m, hm⟩).1 hgm hgn hij
  cases hmn
  rfl

/-- Under a determinate law on a well-founded diagram, if the target set `Y` is nonempty
and contains at most one value, then every `FirstLoss` has a unique `Last` node `l` and
`A` coincides with `Cone D l`. -/
theorem FirstLoss.unique_last_and_eq_cone_of_subsingleton {R : Law P V} {X Y : V → Prop}
    {D : Diagram (OpenPorts P) N} {A : N → Prop}
    (hfl : FirstLoss R X Y D A) (hw : WellFounded D.Earlier) (hd : Determinate R)
    (hsub : ∀ y₁ y₂, Y y₁ → Y y₂ → y₁ = y₂) (hY : ∃ y, Y y) :
    ∃ l, Last D A l ∧ (∀ k, Last D A k → k = l) ∧ A = Cone D l := by
  rcases hfl.exists_inj_last_to_target hw hd with ⟨f, hfY, hfinj⟩
  rcases exists_last_of_nonempty hw hfl.finite (hfl.nonempty_iff_target_nonempty.mpr hY) with
    ⟨l, hl⟩
  have huniq : ∀ k, Last D A k → k = l := fun k hk => by
    have heq : (⟨k, hk⟩ : {n // Last D A n}) = ⟨l, hl⟩ :=
      hfinj ⟨k, hk⟩ ⟨l, hl⟩ (hsub _ _ (hfY ⟨k, hk⟩) (hfY ⟨l, hl⟩))
    exact congrArg Subtype.val heq
  refine ⟨l, hl, huniq, funext fun m => propext ?_⟩
  exact eq_cone_of_unique_last hw hfl.closed hfl.finite hl huniq m

/-- Under a determinate law, a well-founded diagram produces at most one root output
(without assuming `Rooted`, finite inputs, or finite carriers). -/
theorem Diagram.outputs_unique_of_determinate (D' : Diagram P M)
    (hw' : WellFounded D'.Earlier) {R : Law P V} (hd : Determinate R)
    {y₁ y₂ : V} (h₁ : D'.outputs R y₁) (h₂ : D'.outputs R y₂) :
    y₁ = y₂ := by
  rcases D'.unfolds_iff.mpr hw' with ⟨t, ht⟩
  rcases h₁ with ⟨f₁, hf₁, rfl⟩
  rcases h₂ with ⟨f₂, hf₂, rfl⟩
  exact builds_unique hd (D'.runs_builds ht hf₁ D'.root) (D'.runs_builds ht hf₂ D'.root)

/-- For a determinate law and a well-founded upstream replacement diagram `D'` with
nonempty output set `Y = D'.outputs R`, any `FirstLoss` on a well-founded downstream
diagram `D` has a unique `Last` node `l`, and `A` coincides with `Cone D l`. -/
theorem FirstLoss.unique_last_and_eq_cone_of_upstream {R : Law P V} {X : V → Prop}
    {D' : Diagram P M} {D : Diagram (OpenPorts P) N} {A : N → Prop}
    (hfl : FirstLoss R X (D'.outputs R) D A)
    (hw : WellFounded D.Earlier) (hw' : WellFounded D'.Earlier)
    (hd : Determinate R) (hY : ∃ y, D'.outputs R y) :
    ∃ l, Last D A l ∧ (∀ k, Last D A k → k = l) ∧ A = Cone D l :=
  hfl.unique_last_and_eq_cone_of_subsingleton hw hd
    (fun _ _ h₁ h₂ => D'.outputs_unique_of_determinate hw' hd h₁ h₂) hY

/-- Direct corollary for a feasible well-founded upstream replacement diagram `D'` under
a determinate law: a `FirstLoss` against `D'.outputs R` cannot be a multi-endpoint joint
conflict; it already fails on the single prerequisite cone `Cone D l` of its unique
`Last` node `l`. -/
theorem FirstLoss.single_cone_of_feasible_upstream {R : Law P V} {X : V → Prop}
    {D' : Diagram P M} {D : Diagram (OpenPorts P) N} {A : N → Prop}
    (hfl : FirstLoss R X (D'.outputs R) D A)
    (hw : WellFounded D.Earlier) (hw' : WellFounded D'.Earlier)
    (hd : Determinate R) (hfeas : D'.Feasible R) :
    ∃ l, Last D A l ∧ (∀ k, Last D A k → k = l) ∧ A = Cone D l ∧
      ¬ MayOn R (D'.outputs R) D (Cone D l) := by
  rcases hfl.unique_last_and_eq_cone_of_upstream hw hw' hd
      ((D'.feasible_iff_exists_output R).mp hfeas) with ⟨l, hl, huniq, hEq⟩
  refine ⟨l, hl, huniq, hEq, ?_⟩
  rw [← hEq]
  exact hfl.lost

end Intrinsic.Formation
