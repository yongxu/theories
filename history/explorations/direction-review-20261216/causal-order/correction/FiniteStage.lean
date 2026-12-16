import RepairExecution

set_option autoImplicit false

namespace Intrinsic.Repair

open Intrinsic.System

universe u

variable {S E : Type u} {D : System S} {H : Presentation D E}

/-- Along any `D`-step chain, earlier stages reach later stages. -/
theorem chain_reach {f : Nat → S} (step : ∀ n, D.step (f n) (f (n + 1)))
    {i j : Nat} (h : i ≤ j) : D.Reach (f i) (f j) := by
  induction h with
  | refl => exact Reach.refl (f i)
  | @step k _ ih => exact Reach.tail ih (step k)

/-- Any finite set of events eventually seen along a `D`-step chain is seen together at some single stage. -/
theorem common_stage {f : Nat → S} (step : ∀ n, D.step (f n) (f (n + 1))) {A : E → Prop}
    (fin : FinitePred A) (hit : ∀ d, A d → ∃ n, H.seen (f n) d) :
    ∃ n, ∀ d, A d → H.seen (f n) d := by
  rcases fin with ⟨xs, hxs⟩
  have hlist : ∀ ys : List E, ∃ n, ∀ d, d ∈ ys → A d → H.seen (f n) d := by
    intro ys
    induction ys with
    | nil =>
      exact ⟨0, fun _ h => nomatch h⟩
    | cons a tl ih =>
      rcases ih with ⟨n, hn⟩
      by_cases ha : A a
      · rcases hit a ha with ⟨k, hk⟩
        refine ⟨Nat.max k n, fun d hd hAd => ?_⟩
        cases hd with
        | head =>
          exact (H.reach_iff (f k) (f (Nat.max k n))).mp
            (chain_reach step (Nat.le_max_left k n)) a hk
        | tail _ hdtl =>
          exact (H.reach_iff (f n) (f (Nat.max k n))).mp
            (chain_reach step (Nat.le_max_right k n)) d (hn d hdtl hAd)
      · refine ⟨n, fun d hd hAd => ?_⟩
        cases hd with
        | head => exact False.elim (ha hAd)
        | tail _ hdtl => exact hn d hdtl hAd
  rcases hlist xs with ⟨n, hn⟩
  exact ⟨n, fun d hAd => hn d (hxs d hAd) hAd⟩

/-- An infinite `D`-step chain sees infinitely many distinct events. -/
theorem chain_infinite (H : Presentation D E) {f : Nat → S}
    (step : ∀ n, D.step (f n) (f (n + 1))) : ¬ FinitePred (fun d => ∃ n, H.seen (f n) d) := by
  intro hfin
  rcases common_stage (H := H) step hfin (fun _ h => h) with ⟨n, hn⟩
  rcases (H.step_iff (f n) (f (n + 1))).mp (step n) with ⟨e, hne, hnext⟩
  have hseen : H.seen (f (n + 1)) e := (hnext e).mpr (Or.inr rfl)
  exact hne (hn e ⟨n + 1, hseen⟩)

/-- A `D`-step chain that never reaches `g` omits at least one event seen at `g` forever. -/
theorem chain_omits (H : Presentation D E) {f : Nat → S} {g : S}
    (step : ∀ n, D.step (f n) (f (n + 1))) (avoid : ∀ n, ¬ D.Reach g (f n)) :
    ∃ d, H.seen g d ∧ ∀ n, ¬ H.seen (f n) d := by
  apply Classical.byContradiction
  intro hno
  have hhit : ∀ d, H.seen g d → ∃ n, H.seen (f n) d := fun d hgd =>
    Classical.byContradiction fun hnd =>
      hno ⟨d, hgd, fun n hfn => hnd ⟨n, hfn⟩⟩
  rcases common_stage (H := H) step (H.finite g) hhit with ⟨n, hn⟩
  exact avoid n ((H.reach_iff g (f n)).mpr hn)

/-- No region whose states only see events from a finite predicate `A` can contain an endless `D`-step chain. -/
theorem no_endless_small {A : E → Prop} {Z : S → Prop} (fin : FinitePred A)
    (inside : ∀ y, Z y → ∀ d, H.seen y d → A d) : ¬ Endless D Z := by
  rintro ⟨f, hf⟩
  refine chain_infinite H (fun n => (hf n).2) (fin.subset ?_)
  rintro d ⟨n, hseen⟩
  exact inside (f n) (hf n).1 d hseen

end Intrinsic.Repair
