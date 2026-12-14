import SourceChoices

/-!
# PastTransfer: Uniform Simulation Transfer of Past Facts and Free Extensions

With past facts fixed on a downward-closed base `A`, nodes already wired in `B \ A` read specific
positions in `ReadsIn D A B`, whereas an individual external target at `C` can choose its inputs
freely from values present on `C`, including the pool on `A`. No intermediate step is added to `B`
or rewired.

- `TransfersPast D R A B x y` expresses via `TransfersChoices` (characterized by
  `transfersChoices_iff`) that a single local forward simulation `L` (`Simulates R R L`)
  simultaneously transfers both the pinned cross-boundary reads `ReadsIn D A B` and the unpinned
  value pool `Present x A` to `Present y A`.
- `TransfersPast.lift_extension` is stronger than per-target transfer: from a single `R`-run `f`
  on `B` extending `x` on `A`, it constructs one run `g` on `B` extending `y` on `A` that
  simultaneously preserves `CanUseValues R a` across every intermediate history `A ⊆ C ⊆ B` and
  every target activity `a : S`.
- This establishes separate individual enablement for each target activity `a` on the same lifted
  run `g`, not that multiple enabled targets can be added together and executed jointly; nor does
  transferring a single trigger on a fixed diagram `B` entail the converse existence of a
  simulation.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

variable {S M V : Type u} {P : S → Type u} {R : Law P V} {D : Diagram P M}
  {A B C E : M → Prop} {x y f : M → V} {L : V → V → Prop} {a : S}

/-- Only those `A` nodes already read directly by nodes of `B` outside `A`. -/
abbrev ReadsIn (D : Diagram P M) (A B : M → Prop) :=
  {q : M // A q ∧ ∃ m, B m ∧ ¬ A m ∧ D.Earlier q m}

/-- A single choice-transferring simulation carries both the pinned reads `ReadsIn D A B` and the
unpinned value pool `Present · A` from `x` to `y`. -/
def TransfersPast (D : Diagram P M) (R : Law P V) (A B : M → Prop) (x y : M → V) : Prop :=
  TransfersChoices R (fun q : ReadsIn D A B => x q.val) (Present x A)
    (fun q : ReadsIn D A B => y q.val) (Present y A)

/-- Construct an `R`-run on `B` agreeing with `y` on the closed base `A` and satisfying a nodewise
predicate `W` on `B \ A`, by well-founded recursion from local step closure. -/
theorem lift_after_on (hw : WellFounded D.Earlier) (hA : D.Closed A) (hB : D.Closed B)
    (hy : D.RunsOn R A y) (W : M → V → Prop)
    (hr : ∀ q : ReadsIn D A B, W q.val (y q.val))
    (hs : ∀ n, B n → ¬ A n → ∀ g : P (D.op n) → V,
      (∀ i, W (D.src n i) (g i)) → ∃ w, R (D.op n) g w ∧ W n w) :
    ∃ g, D.RunsOn R B g ∧ (∀ m, A m → g m = y m) ∧ ∀ m, B m → ¬ A m → W m (g m) := by
  let F : M → Type u := fun n =>
    { w : V // (A n → w = y n) ∧ (B n → ¬ A n → W n w) }
  have hstep : ∀ n (rec : ∀ m, D.Earlier m n → F m),
      ∃ w : F n, B n → R (D.op n) (fun i => (rec (D.src n i) ⟨i, rfl⟩).val) w.val := by
    intro n rec
    by_cases hnA : A n
    · refine ⟨⟨y n, fun _ => rfl, fun _ hna => False.elim (hna hnA)⟩, fun _ => ?_⟩
      have hsrc : (fun i => (rec (D.src n i) ⟨i, rfl⟩).val) = fun i => y (D.src n i) :=
        funext fun i => (rec (D.src n i) ⟨i, rfl⟩).property.1 (hA n hnA i)
      rw [hsrc]
      exact hy n hnA
    · by_cases hnB : B n
      · have hrel : ∀ i, W (D.src n i) (rec (D.src n i) ⟨i, rfl⟩).val := by
          intro i
          have hBi : B (D.src n i) := hB n hnB i
          by_cases hiA : A (D.src n i)
          · have hrec : (rec (D.src n i) ⟨i, rfl⟩).val = y (D.src n i) :=
              (rec (D.src n i) ⟨i, rfl⟩).property.1 hiA
            rw [hrec]
            exact hr ⟨D.src n i, hiA, n, hnB, hnA, ⟨i, rfl⟩⟩
          · exact (rec (D.src n i) ⟨i, rfl⟩).property.2 hBi hiA
        rcases hs n hnB hnA (fun i => (rec (D.src n i) ⟨i, rfl⟩).val) hrel with
          ⟨w, hRw, hWw⟩
        exact ⟨⟨w, fun hAn => False.elim (hnA hAn), fun _ _ => hWw⟩, fun _ => hRw⟩
      · exact ⟨⟨y n, fun hAn => False.elim (hnA hAn), fun hBn _ => False.elim (hnB hBn)⟩,
          fun hBn => False.elim (hnB hBn)⟩
  let step : ∀ n, (∀ m, D.Earlier m n → F m) → F n := fun n rec =>
    Classical.choose (hstep n rec)
  let val : ∀ n, F n := hw.fix step
  refine ⟨fun n => (val n).val, ?_, fun n hnA => (val n).property.1 hnA,
    fun n hnB hnA => (val n).property.2 hnB hnA⟩
  intro n hnB
  have hval : (val n).val = (Classical.choose (hstep n (fun m _ => val m))).val :=
    congrArg Subtype.val (WellFounded.fix_eq hw step n)
  exact (congrArg (R (D.op n) (fun i => (val (D.src n i)).val)) hval).mpr
    (Classical.choose_spec (hstep n (fun m _ => val m)) hnB)

/-- Lift an `R`-run `f` on `B` along a self-simulation `L` while keeping values fixed to `y` on
the closed base `A`, provided `L` relates `f` to `y` on every cross-boundary read in
`ReadsIn D A B`. -/
theorem Simulates.lift_after (hl : Simulates R R L) (hw : WellFounded D.Earlier)
    (hA : D.Closed A) (hB : D.Closed B) (hy : D.RunsOn R A y) (hf : D.RunsOn R B f)
    (hr : ∀ q : ReadsIn D A B, L (f q.val) (y q.val)) :
    ∃ g, D.RunsOn R B g ∧ (∀ m, A m → g m = y m) ∧ ∀ m, B m → ¬ A m → L (f m) (g m) :=
  lift_after_on hw hA hB hy (fun m v => L (f m) v) hr
    (fun n hnB _ g hrel => hl (D.op n) (fun i => f (D.src n i)) g (f n) (hf n hnB) hrel)

/-- `TransfersPast` is contravariant in the extension domain `B`. -/
theorem TransfersPast.subset (h : TransfersPast D R A B x y) (hCB : ∀ m, C m → B m) :
    TransfersPast D R A C x y := by
  rcases (transfersChoices_iff R (fun q : ReadsIn D A B => x q.val) (Present x A)
      (fun q : ReadsIn D A B => y q.val) (Present y A)).mp h with ⟨L, hL, hread, hpool⟩
  refine (transfersChoices_iff R (fun q : ReadsIn D A C => x q.val) (Present x A)
      (fun q : ReadsIn D A C => y q.val) (Present y A)).mpr ⟨L, hL, ?_, hpool⟩
  rintro ⟨q, hAq, m, hCm, hna, hq⟩
  exact hread ⟨q, hAq, m, hCB m hCm, hna, hq⟩

/-- Uniform extension lift: one lifted `R`-run `g` on `B` agreeing with `y` on `A` simultaneously
transfers `CanUseValues R a` for every intermediate cut `A ⊆ C ⊆ B` and every target `a : S`. -/
theorem TransfersPast.lift_extension (h : TransfersPast D R A B x y) (hw : WellFounded D.Earlier)
    (hA : D.Closed A) (hB : D.Closed B)
    (hy : D.RunsOn R A y) (hf : D.RunsOn R B f) (he : ∀ m, A m → f m = x m) :
    ∃ g, D.RunsOn R B g ∧ (∀ m, A m → g m = y m) ∧
      ∀ C, (∀ m, A m → C m) → (∀ m, C m → B m) → ∀ a,
        CanUseValues R a (Present f C) → CanUseValues R a (Present g C) := by
  rcases (transfersChoices_iff R (fun q : ReadsIn D A B => x q.val) (Present x A)
      (fun q : ReadsIn D A B => y q.val) (Present y A)).mp h with ⟨L, hL, hread, hpool⟩
  have hr : ∀ q : ReadsIn D A B, L (f q.val) (y q.val) := fun q => by
    rw [he q.val q.property.1]
    exact hread q
  rcases hL.lift_after hw hA hB hy hf hr with ⟨g, hg, hgA, hfg⟩
  refine ⟨g, hg, hgA, ?_⟩
  intro C hAC hCB a huse
  have hrel : ∀ v, Present f C v → ∃ w, Present g C w ∧ L v w := by
    rintro v ⟨m, hmC, rfl⟩
    by_cases hmA : A m
    · rcases hpool (f m) ⟨m, hmA, (he m hmA).symm⟩ with ⟨w, ⟨n, hnA, rfl⟩, hLw⟩
      exact ⟨y n, ⟨n, hAC n hnA, hgA n hnA⟩, hLw⟩
    · exact ⟨g m, ⟨m, hmC, rfl⟩, hfg m (hCB m hmC) hmA⟩
  rcases huse with ⟨v, hv⟩
  unfold Image at hv
  rcases hv with ⟨u, hRu, hu⟩
  rcases Classical.axiomOfChoice (fun i => hrel (u i) (hu i)) with ⟨u', hu'⟩
  rcases hL a u u' v hRu (fun i => (hu' i).2) with ⟨w, hRw, _⟩
  exact ⟨w, ⟨u', hRw, fun i => (hu' i).1⟩⟩

/-- Specializing `TransfersPast.lift_extension` to `B = C` transfers `CanUseAfter`. -/
theorem TransfersPast.use_after (h : TransfersPast D R A C x y) (hw : WellFounded D.Earlier)
    (hA : D.Closed A) (hC : D.Closed C) (hAC : ∀ m, A m → C m)
    (hy : D.RunsOn R A y) (huse : CanUseAfter D R A x a C) : CanUseAfter D R A y a C := by
  rcases huse with ⟨f, hf, hfx, hcan⟩
  rcases h.lift_extension hw hA hC hy hf hfx with ⟨g, hg, hgA, hlift⟩
  exact ⟨g, hg, hgA, hlift C hAC (fun _ hm => hm) a hcan⟩

end Intrinsic.Formation
