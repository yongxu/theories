import GainInputs
import ActivityBeyond

/-!
# GainOpening: From Rising Cut Intervals to `ActivityBeyond`

Connects cut-level rising transitions of `CanUseOn D R a` to pre-occurrence unstartability
`ActivityBeyond R a X`:

- `activityBeyond_of_last`: from any maximal node `n` of a downward-closed cut `C` with a
  distinct earlier node `p ∈ C \ {n}`, if `CanUseOn D R a C` holds while no legal `R`-run
  `y` on `C \ {n}` allows `a` to fire from `X` together with values present in `y` on
  `C \ {n}`, restricting `D` to `C` yields `ActivityBeyond R a X`.
- `activityBeyond_of_interval`: under `HasFiniteUse R a`, extracts a minimal rising cut `C`
  and maximal node `n` (`Last D C n`, `¬ A n`) from any well-founded interval `A ⊆ B` with
  nonempty `A`, `¬ CanUseOn D R a A`, and `CanUseOn D R a B`; given `hpool` (which merges
  extra values `X` with any legal run `y` on intermediate cuts into a single legal run `z`),
  this yields `ActivityBeyond R a X`.
- `activityBeyond_empty_iff_interval`: for `X = fun _ => False` under `HasFiniteUse R a`,
  characterizes `ActivityBeyond R a (fun _ => False)` by the existence of such a rising
  interval `A ⊆ B` on some well-founded diagram.

Scope and limits:
- Tests on the earlier cut quantify over arbitrary legal local runs (`RunsOn`), permitting a
  different valid run on the earlier cut rather than fixing a single history.
- These results establish existence only: they do not assert a unique opening moment or
  minimal cut, nor do they authorize or prescribe any actual action.
- The equivalence `activityBeyond_empty_iff_interval` holds for the empty extra pool
  `X = fun _ => False`; necessity of `hpool` is not claimed for arbitrary `X`.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

variable {S M V : Type u} {P : S → Type u} {R : Law P V} {D : Diagram P M} {a : S}
  {A B C : M → Prop} {X : V → Prop} {n : M}

/-- Adjacent-cut blocking test at a maximal node `n` of a closed cut `C`: if `C \ {n}` is
nonempty, `CanUseOn D R a C` holds, and no legal `R`-run `y` on `C \ {n}` lets `a` fire from
`X` together with values present in `y` on `C \ {n}`, then `D.restrict hC` witnesses
`ActivityBeyond R a X`. Earlier-cut blocking allows choosing a different legal run on
`C \ {n}` and does not assert a unique opening moment or authorize actual action. -/
theorem activityBeyond_of_last (hw : WellFounded D.Earlier) (hC : D.Closed C)
    (hn : Last D C n) (hp : ∃ p, C p ∧ p ≠ n) (hyes : CanUseOn D R a C)
    (hno : ∀ y, D.RunsOn R (fun m => C m ∧ m ≠ n) y →
      ¬ CanUseValues R a (fun v => X v ∨ Present y (fun m => C m ∧ m ≠ n) v)) :
    ActivityBeyond R a X := by
  rcases hp with ⟨p₀, hpC, hpn₀⟩
  rcases hyes with ⟨x, hx, hcan⟩
  rcases (canUseValues_present_iff R a x C).mp hcan with ⟨s, hs, w₀, hw₀⟩
  have hsi : ∃ i, s i = n :=
    Classical.byContradiction fun hnone => by
      have hne : ∀ i, s i ≠ n := fun i hi => hnone ⟨i, hi⟩
      have hxSub : D.RunsOn R (fun m => C m ∧ m ≠ n) x := fun m hm => hx m hm.1
      exact hno x hxSub ⟨w₀, fun i => x (s i), hw₀, fun i =>
        Or.inr ⟨s i, ⟨hs i, hne i⟩, rfl⟩⟩
  let p' : {m : M // C m} := ⟨p₀, hpC⟩
  let n' : {m : M // C m} := ⟨n, hn.1⟩
  let U : Diagram P {m : M // C m} := D.restrict hC p'
  let s' : P a → {m : M // C m} := fun i => ⟨s i, hs i⟩
  have hwU : WellFounded U.Earlier := D.restrict_wf hC p' hw
  have hmax : ∀ m : {m : M // C m}, ¬ U.Earlier n' m := by
    rintro ⟨m, hmC⟩ ⟨j, hj⟩
    exact hn.2 m hmC ⟨j, congrArg Subtype.val hj⟩
  have hpn' : p' ≠ n' := fun hEq => hpn₀ (congrArg Subtype.val hEq)
  have hsi' : ∃ i, s' i = n' := by
    rcases hsi with ⟨i, hi⟩
    exact ⟨i, Subtype.ext hi⟩
  have hfeas : (U.extend a s').Feasible R :=
    (U.extend_feasible_iff a s' R).mpr ⟨fun m => x m.val, fun m => hx m.val m.property, w₀, hw₀⟩
  have hopens : OpensAfter U R n' p' a s' :=
    (opensAfter_iff U R n' p' a s' hwU).mpr ⟨hmax, hpn', hsi', hfeas⟩
  refine ⟨{m : M // C m}, U, n', p', s', hwU, hopens, ?_⟩
  rintro y hy g hg ⟨w, hwR⟩
  let y' : M → V := fun m =>
    open Classical in if hm : C m then y ⟨m, hm⟩ else y p'
  have hy'_eq : ∀ (m : M) (hm : C m), y' m = y ⟨m, hm⟩ := by
    intro m hm
    unfold y'
    rw [dif_pos hm]
  have hy'Runs : D.RunsOn R (fun m => C m ∧ m ≠ n) y' := by
    intro m hm
    have hmC : C m := hm.1
    have hmn : (⟨m, hmC⟩ : {m : M // C m}) ≠ n' := fun hEq =>
      hm.2 (congrArg Subtype.val hEq)
    have hym : y' m = y ⟨m, hmC⟩ := hy'_eq m hmC
    have hysrc : (fun i => y' (D.src m i)) = fun i => y (U.src ⟨m, hmC⟩ i) :=
      funext fun i => hy'_eq (D.src m i) (hC m hmC i)
    rw [hysrc, hym]
    exact hy ⟨m, hmC⟩ hmn
  refine hno y' hy'Runs ⟨w, g, hwR, fun i => ?_⟩
  rcases hg i with hX | ⟨⟨q, hqC⟩, hqn, hqg⟩
  · exact Or.inl hX
  · have hqn' : q ≠ n := fun hEq => hqn (Subtype.ext hEq)
    exact Or.inr ⟨q, ⟨hqC, hqn'⟩, (hy'_eq q hqC).trans hqg⟩

/-- Interval-to-opening extraction under `HasFiniteUse R a`: given a rising closed interval
`A ⊆ B` with nonempty `A`, `¬ CanUseOn D R a A`, and `CanUseOn D R a B`, together with
`hpool` supplying `X` alongside any legal run `y` on an intermediate closed cut `E` via some
possibly different legal run `z` on `E`, `ActivityBeyond R a X` holds. This yields existence
without asserting a unique opening moment or authorizing actual action. -/
theorem activityBeyond_of_interval (hw : WellFounded D.Earlier)
    (hA : D.Closed A) (hB : D.Closed B) (hAB : ∀ m, A m → B m) (hp : ∃ m, A m)
    (hf : HasFiniteUse R a) (hno : ¬ CanUseOn D R a A) (hyes : CanUseOn D R a B)
    (hpool : ∀ E, D.Closed E → (∀ m, A m → E m) → (∀ m, E m → B m) →
      ∀ y, D.RunsOn R E y → ∃ z, D.RunsOn R E z ∧ ∀ v, X v ∨ Present y E v → Present z E v) :
    ActivityBeyond R a X := by
  rcases exists_first_rise hw hA hB hAB (hf.basis hw A B) hno hyes with
    ⟨C, n, hCB, hfg, hnLast, hna⟩
  rcases hfg.without_last hnLast hna with ⟨hCsubClosed, _, hnoSub⟩
  rcases hp with ⟨p₀, hpA⟩
  have hp' : ∃ p, C p ∧ p ≠ n :=
    ⟨p₀, hfg.above p₀ hpA, fun hEq => by rw [hEq] at hpA; exact hna hpA⟩
  refine activityBeyond_of_last hw hfg.closed hnLast hp' hfg.holds ?_
  intro y hy hcan
  rcases hpool (fun m => C m ∧ m ≠ n) hCsubClosed
    (fun m hmA => ⟨hfg.above m hmA, fun hEq => by rw [hEq] at hmA; exact hna hmA⟩)
    (fun m hm => hCB m hm.1) y hy with ⟨z, hzRuns, hsub⟩
  exact hnoSub ⟨z, hzRuns, hcan.mono hsub⟩

/-- Empty-pool equivalence under `HasFiniteUse R a`: `ActivityBeyond R a (fun _ => False)`
holds if and only if some well-founded diagram has a closed interval `A ⊆ B` with nonempty
`A`, `¬ CanUseOn U R a A`, and `CanUseOn U R a B`. Earlier cuts allow different legal runs,
no unique opening moment or authorization of actual action is implied, and this equivalence
is stated only for `X = fun _ => False` (without claiming necessity of `hpool` for general `X`). -/
theorem activityBeyond_empty_iff_interval (R : Law P V) (a : S) (hf : HasFiniteUse R a) :
    ActivityBeyond R a (fun _ => False) ↔
      ∃ (N : Type u) (U : Diagram P N) (A B : N → Prop), WellFounded U.Earlier ∧
        U.Closed A ∧ U.Closed B ∧ (∀ m, A m → B m) ∧ (∃ m, A m) ∧
        ¬ CanUseOn U R a A ∧ CanUseOn U R a B := by
  constructor
  · rintro ⟨N, U, n, p, s, hw, ho, hno⟩
    rcases (opensAfter_iff U R n p a s hw).mp ho with ⟨hmax, hpn, _, hfeas⟩
    rcases (U.extend_feasible_iff a s R).mp hfeas with ⟨x, hx, w₀, hw₀⟩
    refine ⟨N, U, (fun m => m ≠ n), (fun _ => True), hw,
      (fun m _ i hEq => hmax m ⟨i, hEq⟩), (fun _ _ _ => True.intro),
      (fun _ _ => True.intro), ⟨p, hpn⟩, ?_, ?_⟩
    · rintro ⟨y, hy, hcan⟩
      rcases (canUseValues_present_iff R a y (fun m => m ≠ n)).mp hcan with ⟨t, ht, w, hwR⟩
      exact hno y hy (fun i => y (t i)) (fun i => Or.inr ⟨t i, ht i, rfl⟩) ⟨w, hwR⟩
    · exact ⟨x, (fun m _ => hx m),
        (canUseValues_present_iff R a x (fun _ => True)).mpr ⟨s, (fun _ => True.intro), w₀, hw₀⟩⟩
  · rintro ⟨N, U, A, B, hw, hA, hB, hAB, hp, hno, hyes⟩
    exact activityBeyond_of_interval hw hA hB hAB hp hf hno hyes fun _ _ _ _ y hy =>
      ⟨y, hy, fun _ hv => Or.elim hv False.elim fun h => h⟩

end Intrinsic.Formation
