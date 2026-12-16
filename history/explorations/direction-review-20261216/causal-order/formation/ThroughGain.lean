import PastTransfer
import NewActivities

/-!
# ThroughGain: First Newly Enabled Activities Along Continuations Reaching `B`

Under a partial local law `R`, a valid run on an intermediate cut `C` between `A` and `B`
may dead-end before reaching `B`. Rather than assuming every intermediate local run extends
or presupposing a minimal history, `NewThrough D R A x B C` fixes the requirement that a
continuation `f` extending `x` on `A` remains valid all the way to `B`, and asks whether
some activity `a` unavailable from `Present x A` becomes available from `Present f C`.

- The target activity `a` is an external possibility outside the diagram (not assumed to occur
  in `D`, carrying no implication about resources, coexistence with `B`, or external decisions);
  only the realized values `x` on `A` and the target region `B` are fixed, without pre-fixing
  the outputs of `B`.
- `through_basis` derives `HasFiniteBasis D A B (NewThrough D R A x B)` whenever each
  intermediate witness admits some finitely-used newly enabled activity (without assuming
  `HasFiniteUse` for all unavailable activities).
- `through_iff_contains_first` characterizes `NewThrough D R A x B C` by containment of a
  `FirstGain` `F ⊆ C`: the reverse direction is precisely monotonicity in `C` once `B` is
  fixed — the witnessing continuation `f` on `F` already supports all of `B`, so enlarging `C`
  reuses that same `f`, whereas enlarging the target `B` carries no such guarantee.
- `exists_first_through` takes `HasFiniteBasis` directly and finds a minimal closed cut
  `C ⊆ B` with a new `Last` endpoint (without claiming uniqueness of `C` or persistence when
  extending `B`), and every witnessing continuation `f` and newly enabled `a` at `C` is
  itself a `FirstGain` at `C`.
- `FirstGain.through_eq_iff` characterizes when a closed `C` with `A ⊆ C ⊆ F` equals `F`:
  strictly shorter cuts can only produce local new activities via runs that fail to extend
  to `B`.
- `through_of_transfers` transfers `NewThrough D R A _ B C` between two past runs `x, y`
  on `A` under mutual `TransfersPast` for fixed `D, A, B` and intermediate `A ⊆ C ⊆ B`.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

variable {S M V : Type u} {P : S → Type u} {R : Law P V} {D : Diagram P M}
  {A B C F : M → Prop} {x y f : M → V}

/-- Some valid `R`-run `f` on `B` agrees with `x` on `A` and already enables on `C` an
activity `a` not available from `Present x A`. -/
def NewThrough (D : Diagram P M) (R : Law P V) (A : M → Prop) (x : M → V)
    (B C : M → Prop) : Prop :=
  ∃ f, D.RunsOn R B f ∧ (∀ m, A m → f m = x m) ∧
    ∃ a, ¬ CanUseValues R a (Present x A) ∧ CanUseValues R a (Present f C)

/-- If every intermediate closed cut `C` (`A ⊆ C ⊆ B`) satisfying `NewThrough D R A x B C`
admits some witnessing continuation `f` on `B` and newly enabled activity `a` with finite
value-use, then `NewThrough D R A x B` has a finite basis over `A` inside `B`. -/
theorem through_basis (hw : WellFounded D.Earlier)
    (hf : ∀ C, D.Closed C → (∀ m, A m → C m) → (∀ m, C m → B m) →
      NewThrough D R A x B C →
        ∃ f, D.RunsOn R B f ∧ (∀ m, A m → f m = x m) ∧
          ∃ a, ¬ CanUseValues R a (Present x A) ∧ CanUseValues R a (Present f C) ∧ HasFiniteUse R a) :
    HasFiniteBasis D A B (NewThrough D R A x B) := by
  intro C hC hAC hCB hnew
  rcases hf C hC hAC hCB hnew with ⟨f, hfB, hfx, a, hna, hfa, hfin⟩
  have hfC : D.RunsOn R C f := fun m hm => hfB m (hCB m hm)
  rcases hfin.basis_in_run hw hC hfC hfa A with ⟨L, hLC, hL⟩
  exact ⟨L, hLC, f, hfB, hfx, a, hna, hL⟩

/-- Under a finite basis for `NewThrough D R A x B`, an intermediate closed cut `C`
(`A ⊆ C ⊆ B`) satisfies `NewThrough D R A x B C` if and only if it contains a `FirstGain`
`F ⊆ C` for `NewThrough D R A x B`. -/
theorem through_iff_contains_first (hw : WellFounded D.Earlier) (hA : D.Closed A)
    (hC : D.Closed C) (hAC : ∀ m, A m → C m) (hCB : ∀ m, C m → B m)
    (hbasis : HasFiniteBasis D A B (NewThrough D R A x B)) :
    NewThrough D R A x B C ↔
      ∃ F, (∀ m, F m → C m) ∧ FirstGain D A (NewThrough D R A x B) F := by
  constructor
  · intro hnew
    rcases (hasFiniteBasis_iff_firstGain (B := B) (NewThrough D R A x B) hw hA).mp
      hbasis C hC hAC hCB hnew with ⟨F, hFC, hFG, _⟩
    exact ⟨F, hFC, hFG⟩
  · rintro ⟨F, hFC, hFG⟩
    rcases hFG.holds with ⟨f, hfB, hfx, a, hna, hfa⟩
    refine ⟨f, hfB, hfx, a, hna, CanUseValues.mono hfa fun v hv => ?_⟩
    rcases hv with ⟨m, hmF, rfl⟩
    exact ⟨m, hFC m hmF, rfl⟩

/-- If `NewThrough D R A x B` has a finite basis over `A` inside `B` and holds at `B`, then
there is a minimal closed cut `C ⊆ B` for `NewThrough D R A x B` with a new `Last` endpoint
outside `A`; moreover, every valid continuation `f` on `B` and newly enabled activity `a`
realized at `C` achieves `FirstGain` at that same cut `C`. -/
theorem exists_first_through (hw : WellFounded D.Earlier) (hA : D.Closed A) (hB : D.Closed B)
    (hAB : ∀ m, A m → B m)
    (hbasis : HasFiniteBasis D A B (NewThrough D R A x B))
    (hg : NewThrough D R A x B B) :
    ∃ C, (∀ m, C m → B m) ∧ FirstGain D A (NewThrough D R A x B) C ∧
      (∃ n, Last D C n ∧ ¬ A n) ∧
      ∀ f, D.RunsOn R B f → (∀ m, A m → f m = x m) →
        ∀ a, ¬ CanUseValues R a (Present x A) → CanUseValues R a (Present f C) →
          FirstGain D A (fun E => CanUseValues R a (Present f E)) C := by
  have hno : ¬ NewThrough D R A x B A := by
    rintro ⟨f, _, hfx, a, hna, hfa⟩
    refine hna (CanUseValues.mono hfa fun v hv => ?_)
    rcases hv with ⟨m, hmA, rfl⟩
    exact ⟨m, hmA, (hfx m hmA).symm⟩
  rcases exists_first_rise hw hA hB hAB hbasis hno hg with
    ⟨C, n₀, hCB, hfg, hn₀, hn₀A⟩
  refine ⟨C, hCB, hfg, ⟨n₀, hn₀, hn₀A⟩, fun f hfB hfx a hna hfa => ?_⟩
  exact
    { closed := hfg.closed
      above := hfg.above
      holds := hfa
      minimal := fun E hE hAE hEC hcanE =>
        hfg.minimal E hE hAE hEC ⟨f, hfB, hfx, a, hna, hcanE⟩ }

/-- Below a minimal cut `F` for `NewThrough D R A x B`, a closed cut `C` with `A ⊆ C ⊆ F`
equals `F` if and only if `C` admits a local `R`-run `y` agreeing with `x` on `A` that both
enables a new activity on `C` and extends to a valid `R`-run `g` on `B`. -/
theorem FirstGain.through_eq_iff (hf : FirstGain D A (NewThrough D R A x B) F)
    (hfb : ∀ m, F m → B m) (hc : D.Closed C) (hac : ∀ m, A m → C m)
    (hcf : ∀ m, C m → F m) :
    C = F ↔ ∃ y, D.RunsOn R C y ∧ (∀ m, A m → y m = x m) ∧
      (∃ a, ¬ CanUseValues R a (Present x A) ∧ CanUseValues R a (Present y C)) ∧
      ∃ g, D.RunsOn R B g ∧ ∀ m, C m → g m = y m := by
  constructor
  · intro hEq
    rcases hf.holds with ⟨f, hfB, hfx, a, hna, hfa⟩
    rw [← hEq] at hfa
    exact ⟨f, fun m hm => hfB m (hfb m (hcf m hm)), hfx, ⟨a, hna, hfa⟩,
      ⟨f, hfB, fun _ _ => rfl⟩⟩
  · rintro ⟨y, _, hyx, ⟨a, hna, hya⟩, g, hgB, hgy⟩
    have hga : CanUseValues R a (Present g C) := by
      refine CanUseValues.mono hya fun v hv => ?_
      rcases hv with ⟨m, hmC, rfl⟩
      exact ⟨m, hmC, hgy m hmC⟩
    have hfc : ∀ m, F m → C m :=
      hf.minimal C hc hac hcf
        ⟨g, hgB, fun m hm => (hgy m (hac m hm)).trans (hyx m hm), a, hna, hga⟩
    exact funext fun m => propext ⟨hcf m, hfc m⟩

private theorem newThrough_of_transfers_one_way
    (htt : TransfersPast D R A B x y) (hto : TransfersPast D R A B y x)
    (hw : WellFounded D.Earlier) (hA : D.Closed A) (hB : D.Closed B)
    (hAC : ∀ m, A m → C m) (hCB : ∀ m, C m → B m)
    (hx : D.RunsOn R A x) (hy : D.RunsOn R A y)
    (hnew : NewThrough D R A x B C) :
    NewThrough D R A y B C := by
  rcases hnew with ⟨f, hfB, hfx, a, hna, hfa⟩
  rcases htt.lift_extension hw hA hB hy hfB hfx with ⟨g, hgB, hgy, hlift⟩
  have htoA : TransfersPast D R A A y x :=
    hto.subset fun m hm => hCB m (hAC m hm)
  have hnay : ¬ CanUseValues R a (Present y A) := fun hya =>
    hna ((canUseAfter_base hx).mp
      (htoA.use_after hw hA hA (fun _ hm => hm) hx ((canUseAfter_base hy).mpr hya)))
  exact ⟨g, hgB, hgy, a, hnay, hlift C hAC hCB a hfa⟩

/-- Under mutual `TransfersPast` between `R`-runs `x` and `y` on `A` for fixed `D, A, B`
and intermediate `A ⊆ C ⊆ B`, `NewThrough` is invariant between `x` and `y`. -/
theorem through_of_transfers (htt : TransfersPast D R A B x y)
    (hto : TransfersPast D R A B y x) (hw : WellFounded D.Earlier)
    (hA : D.Closed A) (hB : D.Closed B) (hAC : ∀ m, A m → C m) (hCB : ∀ m, C m → B m)
    (hx : D.RunsOn R A x) (hy : D.RunsOn R A y) :
    NewThrough D R A x B C ↔ NewThrough D R A y B C :=
  ⟨newThrough_of_transfers_one_way htt hto hw hA hB hAC hCB hx hy,
   newThrough_of_transfers_one_way hto htt hw hA hB hAC hCB hy hx⟩

end Intrinsic.Formation
