import PastTransfer

/-!
# JointPast: Necessary Signature Boundary for Joint-Input Past Splits

Suppose two `R`-valid runs `x` and `y` on a fixed well-founded formation diagram `D : Diagram P M`
share the same value set on a closed base `A ⊆ B` and agree up to pointwise single-input
substitutability (`Relabels R`) on every node in `A` directly read by `B \ A`.

- `transfersPast_of_coherent` shows that whenever `R` is coherent (`Coherent R`), pointwise
  substitutability on `ReadsIn D A B` and lower-coverage of `Present x A` by `Present y A`
  already yield joint transfer `TransfersPast D R A B x y`.
- `affected_step_of_past_difference` locates an actually occurring step `m ∈ B \ A` strictly
  downstream of a changed base node `q ∈ A` (`x q ≠ y q`, `Relation.TransGen D.Earlier q m`)
  with `D.op m ≠ a` such that `P a × P (D.op m)` has at least two distinct pairs. This port-pair
  witness is only a capacity bound: it does not assert two distinct realized physical paths in the
  actual history, does not place `m` inside the cone of nodes read by `a` (side branches in `B \ A`
  are allowed), and does not assert that every difference in `A` is causally active.
- `port_pair_bound_of_past_difference` follows directly by taking `d = D.op m` together with
  `Nonempty (Tree P)` from well-foundedness of `D`. It only gives a product-capacity bound on
  `P a × P d` for an extension running on all of `B`, and the witnessing `d` may come from a side
  branch in `B \ A`.
- `PastSplit` packages the full same-diagram separation witness where both `x` and `y` run on
  all of `B`, agree in value set on `A`, are mutually pointwise `Relabels`-equivalent on `A`,
  and `a` is usable on `B` under `x` but not after `y` (from which `¬ CanUseValues R a (Present x A)`
  follows via `PastSplit.not_before`).
- `PastSplit.at_wiring` sharpens this for any concrete successful wiring `s` of `a` under `x`
  by restricting to `C = A ∪ ⋃ i, Cone D (s i)`: either `y|A` already fails on `C` (locating the
  port-pair capacity witness inside a cone feeding `s`), or `y|A` succeeds on `C` and every such
  local run `g` diverges from every full `B`-extension `z` of `y|A` at some non-`A` cone node
  directly read by `B \ C`.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

variable {S M V : Type u} {P : S → Type u} {R : Law P V} {D : Diagram P M}
  {A B : M → Prop} {x y : M → V} {a : S}

private theorem relabels_step_of_subsingleton {e : S} (hsub : ∀ i j : P e, i = j)
    {f g : P e → V} {v : V} (hR : R e f v) (hfg : ∀ i, Relabels R (f i) (g i)) :
    ∃ w, R e g w ∧ Relabels R v w := by
  cases Classical.em (Nonempty (P e)) with
  | inl hne =>
    rcases hne with ⟨i⟩
    rcases (relabels_iff_simulates R (f i) (g i)).mp (hfg i) with ⟨L, hL, hLfg⟩
    have hLall : ∀ j : P e, L (f j) (g j) := by
      intro j
      rw [hsub j i]
      exact hLfg
    rcases hL e f g v hR hLall with ⟨w, hRw, hLvw⟩
    exact ⟨w, hRw, (relabels_iff_simulates R v w).mpr ⟨L, hL, hLvw⟩⟩
  | inr hne =>
    have hEq : g = f := funext fun i => False.elim (hne ⟨i⟩)
    rw [hEq]
    exact ⟨v, hR, relabels_refl R v⟩

/-- Under a coherent law `R`, pointwise single-input substitutability on `ReadsIn D A B`
together with lower-coverage of `Present x A` by `Present y A` upgrades to joint past
transfer `TransfersPast D R A B x y`. -/
theorem transfersPast_of_coherent (hc : Coherent R)
    (hr : ∀ q : ReadsIn D A B, Relabels R (x q.val) (y q.val))
    (ho : ∀ v, Present x A v → ∃ w, Present y A w ∧ Relabels R v w) :
    TransfersPast D R A B x y :=
  (transfersChoices_iff R (fun q : ReadsIn D A B => x q.val) (Present x A)
    (fun q : ReadsIn D A B => y q.val) (Present y A)).mpr
    ⟨Relabels R, (coherent_iff R).mp hc, hr, ho⟩

/-- Necessary realized-step boundary for a past-only split on a fixed diagram: there exist a
changed past node `q ∈ A` (`x q ≠ y q`) and an occurring downstream node `m ∈ B \ A`
(`Relation.TransGen D.Earlier q m`) with `D.op m ≠ a` such that `P a × P (D.op m)` has at least
two distinct port pairs. The port-pair witness is only a capacity bound: it neither asserts two
distinct physical paths in the realized history nor places `m` inside the cone actually read by
`a` (side branches in `B \ A` are allowed), nor claims that every past difference has causal
effect. -/
theorem affected_step_of_past_difference (hw : WellFounded D.Earlier)
    (hA : D.Closed A) (hB : D.Closed B) (hAB : ∀ m, A m → B m)
    (hy : D.RunsOn R B y) (hp : ∀ v, Present x A v → Present y A v)
    (hr : ∀ q : ReadsIn D A B, Relabels R (x q.val) (y q.val))
    (hx : CanUseAfter D R A x a B) (hno : ¬ CanUseAfter D R A y a B) :
    ∃ (q m : M), A q ∧ x q ≠ y q ∧ B m ∧ ¬ A m ∧ Relation.TransGen D.Earlier q m ∧
      D.op m ≠ a ∧ ∃ i j : P a × P (D.op m), i ≠ j := by
  have hyA : D.RunsOn R A y := fun m hmA => hy m (hAB m hmA)
  have haPort : Nonempty (P a) := Classical.byContradiction fun hne => by
    rcases hx with ⟨_, _, _, hcan⟩
    rcases hcan with ⟨w, hw'⟩
    unfold Image at hw'
    rcases hw' with ⟨f, hR, _⟩
    exact hno ⟨y, hy, fun _ _ => rfl, ⟨w, ⟨f, hR, fun i => False.elim (hne ⟨i⟩)⟩⟩⟩
  have hnoA : ∀ m, B m → D.op m ≠ a := by
    intro m hmB hop
    have huse_op : CanUseValues R (D.op m) (Present y B) :=
      ⟨y m, ⟨fun i => y (D.src m i), hy m hmB, fun i => ⟨D.src m i, hB m hmB i, rfl⟩⟩⟩
    rw [hop] at huse_op
    exact hno ⟨y, hy, fun _ _ => rfl, huse_op⟩
  refine Classical.byContradiction fun hcontra => ?_
  rcases haPort with ⟨ia⟩
  have hsubA : ∀ i₁ i₂ : P a, i₁ = i₂ := by
    intro i₁ i₂
    refine Classical.byContradiction fun hneA => ?_
    have hsame : SameReads D A B x y := by
      intro m hmB hnAm j hAj
      exact Classical.byContradiction fun hxy =>
        hcontra ⟨D.src m j, m, hAj, hxy, hmB, hnAm, Relation.TransGen.single ⟨j, rfl⟩,
          hnoA m hmB, (i₁, j), (i₂, j), fun heq => hneA (congrArg Prod.fst heq)⟩
    exact hno (canUseAfter_transfer hA hAB hyA hsame hp hx)
  rcases hx with ⟨f, hf, hfx, hcan⟩
  let T : M → Prop := fun m => ∃ q, A q ∧ x q ≠ y q ∧ Cone D m q
  let W : M → V → Prop := fun m w => Relabels R (f m) w ∧ (¬ T m → w = f m)
  have hrW : ∀ q : ReadsIn D A B, W q.val (y q.val) := by
    intro q
    refine ⟨?_, ?_⟩
    · rw [hfx q.val q.property.1]
      exact hr q
    · intro hnT
      rw [hfx q.val q.property.1]
      exact Classical.byContradiction fun hne =>
        hnT ⟨q.val, q.property.1, fun hxy => hne hxy.symm, mem_cone_self D q.val⟩
  have hs : ∀ m, B m → ¬ A m → ∀ u : P (D.op m) → V,
      (∀ i, W (D.src m i) (u i)) → ∃ w, R (D.op m) u w ∧ W m w := by
    intro m hmB hnAm u huW
    by_cases hTm : T m
    · rcases hTm with ⟨q, hAq, hxy, hcone⟩
      have htr : Relation.TransGen D.Earlier q m := by
        cases hcone with
        | inl hqm =>
          rw [hqm] at hAq
          exact False.elim (hnAm hAq)
        | inr hqm => exact hqm
      have hsubM : ∀ j₁ j₂ : P (D.op m), j₁ = j₂ := fun j₁ j₂ =>
        Classical.byContradiction fun hneM =>
          hcontra ⟨q, m, hAq, hxy, hmB, hnAm, htr, hnoA m hmB,
            (ia, j₁), (ia, j₂), fun heq => hneM (congrArg Prod.snd heq)⟩
      rcases relabels_step_of_subsingleton hsubM (hf m hmB) (fun i => (huW i).1) with
        ⟨w, hRw, hrel⟩
      exact ⟨w, hRw, hrel, fun hnTm => False.elim (hnTm ⟨q, hAq, hxy, hcone⟩)⟩
    · have huEq : u = fun i => f (D.src m i) := by
        funext i
        refine (huW i).2 ?_
        intro hTi
        rcases hTi with ⟨q, hAq, hxy, hcone⟩
        exact hTm ⟨q, hAq, hxy,
          cone_subset_of_closed (closed_cone D m)
            ((closed_cone D m) m (mem_cone_self D m) i) q hcone⟩
      rw [huEq]
      exact ⟨f m, hf m hmB, relabels_refl R (f m), fun _ => rfl⟩
  rcases lift_after_on hw hA hB hyA W hrW hs with ⟨g, hg, hgA, hgW⟩
  have hrel : ∀ v, Present f B v → ∃ w, Present g B w ∧ Relabels R v w := by
    rintro v ⟨m, hmB, rfl⟩
    by_cases hmA : A m
    · rcases hp (f m) ⟨m, hmA, (hfx m hmA).symm⟩ with ⟨n, hnA, hyn⟩
      exact ⟨f m, ⟨n, hAB n hnA, (hgA n hnA).trans hyn⟩, relabels_refl R (f m)⟩
    · exact ⟨g m, ⟨m, hmB, rfl⟩, (hgW m hmB hmA).1⟩
  rcases hcan with ⟨v, hv⟩
  unfold Image at hv
  rcases hv with ⟨u, hRu, hu⟩
  rcases Classical.axiomOfChoice (fun i => hrel (u i) (hu i)) with ⟨u', hu'⟩
  rcases relabels_step_of_subsingleton hsubA hRu (fun i => (hu' i).2) with ⟨w, hRw, _⟩
  exact hno ⟨g, hg, hgA, ⟨w, ⟨u', hRw, fun i => (hu' i).1⟩⟩⟩

/-- Necessary product-capacity boundary for a past-only split on a fixed diagram: if `x` enables
`a` on an extension running on all of `B` after `A` while `y` (which runs on `B`, covers
`Present x A`, and pointwise relabels every node of `ReadsIn D A B`) cannot, then `Tree P` is
nonempty and some constructor `d ≠ a` admits two distinct port pairs in `P a × P d`. This only
bounds the product capacity `P a × P d`; the witnessing step `d = D.op m` on `B \ A` may lie on a
side branch rather than inside the cone read by `a`. -/
theorem port_pair_bound_of_past_difference (hw : WellFounded D.Earlier)
    (hA : D.Closed A) (hB : D.Closed B) (hAB : ∀ m, A m → B m)
    (hy : D.RunsOn R B y) (hp : ∀ v, Present x A v → Present y A v)
    (hr : ∀ q : ReadsIn D A B, Relabels R (x q.val) (y q.val))
    (hx : CanUseAfter D R A x a B) (hno : ¬ CanUseAfter D R A y a B) :
    Nonempty (Tree P) ∧ ∃ d, d ≠ a ∧ ∃ i j : P a × P d, i ≠ j := by
  have hTree : Nonempty (Tree P) := by
    rcases D.unfolds_iff.mpr hw with ⟨t, _⟩
    exact ⟨t D.root⟩
  rcases affected_step_of_past_difference hw hA hB hAB hy hp hr hx hno with
    ⟨_, m, _, _, _, _, _, hne, hpairs⟩
  exact ⟨hTree, D.op m, hne, hpairs⟩

-- Same D, A, actual x and y even on full B. `¬ CanUseValues R a (Present x A)` follows from the
-- remaining fields (`PastSplit.not_before`).
def PastSplit (D : Diagram P M) (R : Law P V) (a : S) (A B : M → Prop) (x y : M → V) : Prop :=
  WellFounded D.Earlier ∧ D.Closed A ∧ D.Closed B ∧ (∀ m, A m → B m) ∧
  D.RunsOn R B x ∧ D.RunsOn R B y ∧ Present x A = Present y A ∧
  (∀ q, A q → Relabels R (x q) (y q) ∧ Relabels R (y q) (x q)) ∧
  CanUseValues R a (Present x B) ∧
  ¬ CanUseAfter D R A y a B

/-- In a split the target must be new. Equal old pools and the run on the other side suffice. -/
theorem PastSplit.not_before (h : PastSplit D R a A B x y) :
    ¬ CanUseValues R a (Present x A) := by
  rcases h with ⟨_, _, _, hab, _, hy, hp, _, _, hno⟩
  intro ha
  rw [hp] at ha
  refine hno ⟨y, hy, fun _ _ => rfl, ha.mono ?_⟩
  rintro v ⟨q, hq, heq⟩
  exact ⟨q, hab q hq, heq⟩

/-- Wiring-relative dichotomy for a `PastSplit`: for any successful wiring `s` of `a` in `B`
under `x`, let `C` be `A` together with the prerequisite cones of all `s i`. Either `y` on `A`
already fails to enable `a` on `C` (placing the product-capacity witness inside `C \ A`), or `y`
on `A` can enable `a` on `C` and every such local run `g` disagrees with every `B`-run `z`
extending `y` on `A` at some node `r ∈ C \ A` directly read by a side-branch node `k ∈ B \ C`. -/
theorem PastSplit.at_wiring (h : PastSplit D R a A B x y) {s : P a → M}
    (hs : ∀ i, B (s i)) (hok : ∃ w, R a (fun i => x (s i)) w) :
    let C := fun r => A r ∨ ∃ i, Cone D (s i) r
    (¬ CanUseAfter D R A y a C ∧
      ∃ q m, A q ∧ x q ≠ y q ∧ ¬ A m ∧ (∃ i, Cone D (s i) m) ∧
        Relation.TransGen D.Earlier q m ∧ D.op m ≠ a ∧
        ∃ i j : P a × P (D.op m), i ≠ j) ∨
    (CanUseAfter D R A y a C ∧
      ∀ g, D.RunsOn R C g → (∀ m, A m → g m = y m) →
        CanUseValues R a (Present g C) →
        ∀ z, D.RunsOn R B z → (∀ m, A m → z m = y m) →
          ∃ r k, ¬ A r ∧ (∃ i, Cone D (s i) r) ∧ B k ∧ ¬ C k ∧
            D.Earlier r k ∧ g r ≠ z r) := by
  intro C
  rcases h with ⟨hw, hA, hB, hAB, hx, hy, hp, hr, _, hno⟩
  have hAC : ∀ m, A m → C m := fun _ hm => Or.inl hm
  have hCB : ∀ m, C m → B m := fun m hm => by
    rcases hm with hmA | ⟨i, hcone⟩
    · exact hAB m hmA
    · exact cone_subset_of_closed hB (hs i) m hcone
  have hC : D.Closed C := fun m hm j => by
    rcases hm with hmA | ⟨i, hcone⟩
    · exact Or.inl (hA m hmA j)
    · exact Or.inr ⟨i, closed_cone D (s i) m hcone j⟩
  have hsC : ∀ i, C (s i) := fun i => Or.inr ⟨i, mem_cone_self D (s i)⟩
  by_cases hu : CanUseAfter D R A y a C
  · refine Or.inr ⟨hu, fun g hg hgy huse z hz hzy => Classical.byContradiction fun hnoDiff => ?_⟩
    have hSame : SameReads D C B z g := by
      intro k hkB hnCk j hCsrc
      by_cases hAsrc : A (D.src k j)
      · exact (hzy (D.src k j) hAsrc).trans (hgy (D.src k j) hAsrc).symm
      · exact Classical.byContradiction fun hne =>
          hnoDiff ⟨D.src k j, k, hAsrc, Or.resolve_left hCsrc hAsrc, hkB, hnCk,
            ⟨j, rfl⟩, fun hEq => hne hEq.symm⟩
    rcases (canUseAfter_iff hC hCB hg).mpr
        ⟨z, hz, hSame, huse.mono fun _ hv => Or.inl hv⟩ with ⟨f, hf, hfg, hcan⟩
    exact hno ⟨f, hf, fun m hm => (hfg m (hAC m hm)).trans (hgy m hm), hcan⟩
  · rcases affected_step_of_past_difference hw hA hC hAC
        (fun m hm => hy m (hCB m hm))
        (fun v hv => Eq.mp (congrFun hp v) hv)
        (fun q => (hr q.val q.property.1).1)
        ⟨x, fun m hm => hx m (hCB m hm), fun _ _ => rfl,
          (canUseValues_present_iff R a x C).mpr ⟨s, hsC, hok⟩⟩
        hu with ⟨q, m, hAq, hxy, hmC, hnAm, htr, hop, hpairs⟩
    exact Or.inl ⟨hu, q, m, hAq, hxy, hnAm, Or.resolve_left hmC hnAm, htr, hop, hpairs⟩

end Intrinsic.Formation
