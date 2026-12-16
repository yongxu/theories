import FiniteHull

set_option autoImplicit false

/-!
Minimal positive closed witnesses ("first gains") between two closed sets `A` and `B`
in a well-founded diagram `D`.

* Neither `A` nor `B` is assumed finite, and a `FirstGain` is not claimed to be reached
  in finitely many single-step transitions from `A`; it is generated over `A` by finitely
  many predecessor cones (`Hull D A L`).
* No monotonicity of `Q` is assumed (extending a closed set may invalidate `Q`), and no
  global uniqueness is claimed (distinct incomparable minimal witnesses may exist).
* If `Q A` already holds, `A` itself (extensionally `Hull D A []`) satisfies `FirstGain`.
-/

namespace Intrinsic.Formation

universe u

variable {S M : Type u} {P : S → Type u}

/-- Every closed set `C` between `A` and `B` satisfying `Q` contains a finite list `L`
whose relative closure `Hull D A L` already satisfies `Q`. -/
def HasFiniteBasis (D : Diagram P M) (A B : M → Prop) (Q : (M → Prop) → Prop) : Prop :=
  ∀ C, D.Closed C → (∀ m, A m → C m) → (∀ m, C m → B m) → Q C →
    ∃ L : List M, (∀ m, m ∈ L → C m) ∧ Q (Hull D A L)

/-- `C` is an inclusion-minimal closed set above `A` satisfying `Q`:
no strictly smaller closed set `E` with `A ⊆ E ⊆ C` satisfies `Q`.
Neither monotonicity of `Q` nor uniqueness of `C` is assumed; when `Q A` holds,
`A` itself is a `FirstGain`. -/
structure FirstGain (D : Diagram P M) (A : M → Prop) (Q : (M → Prop) → Prop) (C : M → Prop) : Prop where
  closed : D.Closed C
  above : ∀ m, A m → C m
  holds : Q C
  minimal : ∀ E, D.Closed E → (∀ m, A m → E m) → (∀ m, E m → C m) → Q E →
    ∀ m, C m → E m

private theorem hasFiniteBasis_mono {D : Diagram P M} {A B C : M → Prop}
    {Q : (M → Prop) → Prop} (hf : HasFiniteBasis D A B Q) (hCB : ∀ m, C m → B m) :
    HasFiniteBasis D A C Q :=
  fun C' hC' hAC' hC'C hqC' =>
    hf C' hC' hAC' (fun m hm => hCB m (hC'C m hm)) hqC'

private theorem exists_firstGain_from_list
    {D : Diagram P M} {A B : M → Prop} {Q : (M → Prop) → Prop}
    (hw : WellFounded D.Earlier) (hA : D.Closed A) (hB : D.Closed B)
    (hAB : ∀ m, A m → B m) (hf : HasFiniteBasis D A B Q)
    (L₀ : List M) :
    (∀ m, m ∈ L₀ → B m) → Q (Hull D A L₀) →
      ∃ C, (∀ m, C m → B m) ∧ FirstGain D A Q C ∧ ∃ K : List M, C = Hull D A K :=
  (wf_shrinks hw hA).induction (C := fun L => (∀ m, m ∈ L → B m) → Q (Hull D A L) →
    ∃ C : M → Prop, (∀ m, C m → B m) ∧ FirstGain D A Q C ∧ ∃ K : List M, C = Hull D A K) L₀ fun L ih hLB hqL =>
    Classical.byContradiction fun hnone =>
      have hHullB : ∀ m, Hull D A L m → B m := hull_subset hB hAB hLB
      hnone ⟨Hull D A L, hHullB,
        { closed := hull_closed hA L
          above := fun _ hm => Or.inl hm
          holds := hqL
          minimal := fun E hE hAE hEL hqE m hm =>
            Classical.byContradiction fun hnE =>
              match hf E hE hAE (fun x hx => hHullB x (hEL x hx)) hqE with
              | ⟨K, hKE, hqK⟩ =>
                have hHullKE : ∀ x, Hull D A K x → E x := hull_subset hE hAE hKE
                hnone (ih K
                  ⟨fun x hx => hEL x (hHullKE x hx),
                   fun hLK => hnE (hHullKE m (hLK m hm))⟩
                  (fun x hx => hHullB x (hEL x (hKE x hx)))
                  hqK)
        },
        ⟨L, rfl⟩⟩

/-- If `Q` has a finite basis over `A` inside `B` and holds at `B`, then `B` contains
a `FirstGain` generated over `A` by finitely many predecessor cones. -/
theorem exists_firstGain {D : Diagram P M} {A B : M → Prop} {Q : (M → Prop) → Prop}
    (hw : WellFounded D.Earlier) (hA : D.Closed A) (hB : D.Closed B)
    (hAB : ∀ m, A m → B m) (hf : HasFiniteBasis D A B Q) (hq : Q B) :
    ∃ C, (∀ m, C m → B m) ∧ FirstGain D A Q C ∧ ∃ L : List M, C = Hull D A L :=
  match hf B hB hAB (fun _ h => h) hq with
  | ⟨L, hLB, hqL⟩ =>
    exists_firstGain_from_list hw hA hB hAB hf L hLB hqL

/-- Having a finite basis over `A` inside `B` is equivalent to every closed `Q`-witness
between `A` and `B` containing a finitely generated `FirstGain`. -/
theorem hasFiniteBasis_iff_firstGain {D : Diagram P M} {A B : M → Prop}
    (Q : (M → Prop) → Prop) (hw : WellFounded D.Earlier) (hA : D.Closed A) :
    HasFiniteBasis D A B Q ↔
      ∀ C, D.Closed C → (∀ m, A m → C m) → (∀ m, C m → B m) → Q C →
        ∃ E, (∀ m, E m → C m) ∧ FirstGain D A Q E ∧ ∃ L : List M, E = Hull D A L :=
  ⟨fun hf _ hC hAC hCB hqC =>
    exists_firstGain hw hA hC hAC (hasFiniteBasis_mono hf hCB) hqC,
   fun hfg C hC hAC hCB hqC =>
    match hfg C hC hAC hCB hqC with
    | ⟨_, hEC, hFG, ⟨L, hEq⟩⟩ =>
      ⟨L, fun m hm => hEC m (Eq.mpr (congrFun hEq m) (hull_mem D A hm)),
        Eq.mp (congrArg Q hEq) hFG.holds⟩⟩

end Intrinsic.Formation
