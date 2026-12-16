import Matching
import FiniteTests
import Dao.Core.Continuation
import BranchingWindow

set_option autoImplicit false

namespace Intrinsic.Inquiry

universe u v w z

variable {H : Type u} {A : Type v} {C : Type w} {O : Type z}

/-!
# Specializations to Existing Repository Results

Specializes `Intrinsic.Inquiry` (`Matching`, `FiniteTests`) to `Dao.Core.JointKernel.FiberLift`,
`BranchingWindow`, and `Dao.Core.Continuation`.
-/

/-! ## 1. Process Fiber Stability and `FiberLift` -/

private theorem fiberEq_equiv (q : H → O) : Equivalence (fun s t => q s = q t) where
  refl _ := rfl
  symm h := h.symm
  trans h₁ h₂ := h₁.trans h₂

/-- For any process `P` and readout `q` (no finiteness assumed), matching every action
`P.step _ a _` along the fiber equivalence `q s = q t` is equivalent to
`Dao.Core.JointKernel.FiberLift P q`. -/
theorem matches_fiber_iff_fiberLift (P : Dao.Core.Unfolding.Process H A) (q : H → O) :
    (∀ a, Matches (fun x y => P.step x a y) (fun s t => q s = q t)) ↔
      Dao.Core.JointKernel.FiberLift P q := by
  constructor
  · intro hm s t hq a t' hstep
    rcases hm a hq.symm hstep with ⟨s', hs', hqs'⟩
    exact ⟨s', hs', hqs'.symm⟩
  · intro hl a x y hq z hstep
    rcases hl y x hq.symm a z hstep with ⟨w, hw, hqw⟩
    exact ⟨w, hw, hqw.symm⟩

/-- For any process `P`, atomic questions `ask`, and readout `q` (no finiteness assumed),
`(may ask (fun a x y => P.step x a y)).Stable (fun s t => q s = q t)` holds iff `q`
preserves all current answers of `ask` and satisfies `Dao.Core.JointKernel.FiberLift P q`. -/
theorem stable_may_fiber_iff (P : Dao.Core.Unfolding.Process H A)
    (ask : C → H → Prop) (q : H → O) :
    (may ask (fun a x y => P.step x a y)).Stable (fun s t => q s = q t) ↔
      (∀ s t, q s = q t → ∀ c, ask c s ↔ ask c t) ∧
        Dao.Core.JointKernel.FiberLift P q := by
  refine (stable_may_iff (fiberEq_equiv q)).trans ?_
  constructor
  · rintro ⟨hask, hm⟩
    exact ⟨fun _ _ hq c => hask c hq, (matches_fiber_iff_fiberLift P q).mp hm⟩
  · rintro ⟨hask, hl⟩
    exact ⟨fun c _ _ hq => hask _ _ hq c, (matches_fiber_iff_fiberLift P q).mpr hl⟩

/-! ## 2. Finitary Tests, `BranchingWindow`, and Image-Finite Adequacy -/

private theorem finitary_holds (P : Dao.Core.Unfolding.Process H A)
    (ask : C → H → Prop) (f : BranchingWindow.Test A C) :
    (may ask (fun a x y => P.step x a y)).Finitary (BranchingWindow.holds P ask f) := by
  induction f with
  | top => exact Finitary.top
  | atom c => exact Finitary.atom c
  | neg _ ih => exact Finitary.neg ih
  | conj _ _ ih₁ ih₂ => exact Finitary.conj ih₁ ih₂
  | may a _ ih => exact Finitary.pre a ih

private theorem exists_test_of_finitary (P : Dao.Core.Unfolding.Process H A)
    (ask : C → H → Prop) {p : H → Prop}
    (hp : (may ask (fun a x y => P.step x a y)).Finitary p) :
    ∃ f : BranchingWindow.Test A C, p = BranchingWindow.holds P ask f := by
  induction hp with
  | top => exact ⟨.top, rfl⟩
  | atom c => exact ⟨.atom c, rfl⟩
  | neg _ ih =>
    rcases ih with ⟨f, rfl⟩
    exact ⟨.neg f, rfl⟩
  | conj _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨f, rfl⟩
    rcases ih₂ with ⟨g, rfl⟩
    exact ⟨.conj f g, rfl⟩
  | pre a _ ih =>
    rcases ih with ⟨f, rfl⟩
    exact ⟨.may a f, rfl⟩

/-- For any process `P` and atomic questions `ask` (no image-finiteness assumed),
finitary indistinguishability `FinSame` coincides with equality of `BranchingWindow.window`. -/
theorem finSame_may_iff_window_eq (P : Dao.Core.Unfolding.Process H A)
    (ask : C → H → Prop) (x y : H) :
    (may ask (fun a u v => P.step u a v)).FinSame x y ↔
      BranchingWindow.window P ask x = BranchingWindow.window P ask y := by
  constructor
  · intro h
    funext f
    exact propext (h _ (finitary_holds P ask f))
  · intro h p hp
    rcases exists_test_of_finitary P ask hp with ⟨f, rfl⟩
    exact Iff.of_eq (congrFun h f)

/-- Image-finiteness of `P` implies finite local support (`Supported`) for its `may` inquiry. -/
theorem supported_may_of_imageFinite (P : Dao.Core.Unfolding.Process H A)
    (ask : C → H → Prop) (hfin : BranchingWindow.ImageFinite P) :
    (may ask (fun a u v => P.step u a v)).Supported := by
  intro a x
  rcases hfin x a with ⟨xs, hxs⟩
  refine ⟨xs, fun p q hpq => ⟨?_, ?_⟩⟩
  · rintro ⟨y, hxy, hpy⟩
    exact ⟨y, hxy, (hpq y ((hxs y).mp hxy)).mp hpy⟩
  · rintro ⟨y, hxy, hqy⟩
    exact ⟨y, hxy, (hpq y ((hxs y).mp hxy)).mpr hqy⟩

/-- Under `BranchingWindow.ImageFinite P`, full indistinguishability `Same` coincides
with equality of `BranchingWindow.window`. -/
theorem same_may_iff_window_eq_of_imageFinite (P : Dao.Core.Unfolding.Process H A)
    (ask : C → H → Prop) (hfin : BranchingWindow.ImageFinite P) (x y : H) :
    (may ask (fun a u v => P.step u a v)).Same x y ↔
      BranchingWindow.window P ask x = BranchingWindow.window P ask y :=
  ((may ask (fun a u v => P.step u a v)).finSame_eq_same_of_supported
    (supported_may_of_imageFinite P ask hfin) x y).symm.trans
    (finSame_may_iff_window_eq P ask x y)

/-- Recovering `BranchingWindow.windowFiberLift` from general stability and `Supported`:
under `BranchingWindow.ImageFinite P`, `BranchingWindow.window P ask` satisfies `FiberLift`. -/
theorem windowFiberLift_of_imageFinite (P : Dao.Core.Unfolding.Process H A)
    (ask : C → H → Prop) (hfin : BranchingWindow.ImageFinite P) :
    Dao.Core.JointKernel.FiberLift P (BranchingWindow.window P ask) := by
  let F := may ask (fun a u v => P.step u a v)
  have hF := F.stable_finSame_of_supported (supported_may_of_imageFinite P ask hfin)
  have heq := finSame_may_iff_window_eq P ask
  have hinv : ∀ p,
      Invariant (fun s t => BranchingWindow.window P ask s = BranchingWindow.window P ask t) p ↔
        Invariant F.FinSame p := fun p =>
    ⟨fun hp _ _ h => hp ((heq _ _).mp h), fun hp _ _ h => hp ((heq _ _).mpr h)⟩
  have hstab : F.Stable (fun s t => BranchingWindow.window P ask s = BranchingWindow.window P ask t) :=
    ⟨fun c => (hinv _).mpr (hF.1 c),
     fun a p hp => (hinv _).mpr (hF.2 a p ((hinv p).mp hp))⟩
  exact ((stable_may_fiber_iff P ask (BranchingWindow.window P ask)).mp hstab).2

/-! ## 3. Deterministic Total Updates and `Dao.Core.Continuation` -/

/-- For any deterministic total update `step : H → A → H` and atomic questions `ask`,
`(may ask (fun a u v => step u a = v)).Same` coincides with `Dao.Core.Continuation.Same`. -/
theorem same_may_det_iff_continuation (step : H → A → H)
    (ask : C → H → Prop) (x y : H) :
    (may ask (fun a u v => step u a = v)).Same x y ↔
      Dao.Core.Continuation.Same step ask x y := by
  let F := may ask (fun a u v => step u a = v)
  constructor
  · refine Dao.Core.Continuation.sameOfClosed F.Same
      (fun _ _ h c => F.stable_same.1 c h) ?_ x y
    intro s t h a
    rcases ((stable_may_iff F.same_equiv).mp F.stable_same).2 a h rfl with ⟨w, hw, hsame⟩
    exact hw ▸ hsame
  · intro h
    have hstab : F.Stable (Dao.Core.Continuation.Same step ask) := by
      refine ⟨fun c _ _ hst => Dao.Core.Continuation.sameNow hst c, ?_⟩
      intro a p hp s t hst
      have hstep := Dao.Core.Continuation.sameStep hst a
      constructor
      · rintro ⟨u, rfl, hpu⟩
        exact ⟨step t a, rfl, (hp hstep).mp hpu⟩
      · rintro ⟨v, rfl, hpv⟩
        exact ⟨step s a, rfl, (hp hstep).mpr hpv⟩
    exact F.coarsest hstab h

/-- Direct connection to `Dao.Core.Continuation.sameIffBestSound`: for any deterministic
total update `step : H → A → H`, `may.Same` coincides with `BestSound` on synchronous pairs. -/
theorem same_may_det_iff_bestSound (step : H → A → H)
    (ask : C → H → Prop) (x y : H) :
    (may ask (fun a u v => step u a = v)).Same x y ↔
      Dao.Core.Persistence.BestSound (Dao.Core.Continuation.sync step)
        (fun p => Dao.Core.Observation.ContextEq ask p.1 p.2) (x, y) :=
  (same_may_det_iff_continuation step ask x y).trans
    (Dao.Core.Continuation.sameIffBestSound step ask x y)

end Intrinsic.Inquiry
