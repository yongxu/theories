import GainInputs

/-!
# PastFacts: Fixed Past Facts on a Closed Base vs. Free Subsequent Runs

Given a fixed diagram `D : Diagram P M` and local law `R : Law P V`, suppose the values of `x`
on a downward-closed base `A` have already occurred as past facts, while subsequent nodes in
`C \ A` remain free to take any valid `R`-run values, and the target activity `a : S` may wire
each of its ports arbitrarily to nodes in `C` (with wiring inside `C` fixed by `D`).

- `CanUseAfter D R A x a C` asks whether some `R`-run `y` on `C` agrees with `x` on `A` and
  enables `a` from `Present y C`.
- `SameReads D A C x y` records pointwise agreement between `x` and `y` on all nodes in `A`
  directly read by nodes in `C \ A`.
- `canUseAfter_iff`, `changed_past_of_failure`, and `canUseAfter_transfer` require only
  `D.Closed A` (neither well-foundedness of `D` nor `D.Closed C`). For the fixed diagram `D`,
  `SameReads D A C x y` together with `∀ v, Present x A v → Present y A v` suffices to transfer
  `CanUseAfter`, without claiming these conditions are coarsest or necessary in every case, and
  without implying that anyone can observe these values or actually execute the continuation.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

variable {S M V : Type u} {P : S → Type u} {D : Diagram P M} {R : Law P V} {a : S} {A B C : M → Prop} {x y : M → V}

/-- Some valid `R`-run on `C` agrees with `x` on `A` (leaving nodes outside `A` free) and
provides values enabling `a`. -/
def CanUseAfter (D : Diagram P M) (R : Law P V) (A : M → Prop) (x : M → V) (a : S) (C : M → Prop) : Prop :=
  ∃ y, D.RunsOn R C y ∧ (∀ m, A m → y m = x m) ∧ CanUseValues R a (Present y C)

/-- `x` and `y` agree on every node in `A` directly read by a port from `C \ A`. -/
def SameReads (D : Diagram P M) (A C : M → Prop) (x y : M → V) : Prop :=
  ∀ m, C m → ¬ A m → ∀ i, A (D.src m i) → x (D.src m i) = y (D.src m i)

/-- On the base `A` itself, fixing `x` on `A` leaves no free nodes, so `CanUseAfter` reduces to
enabling `a` from `Present x A`. -/
theorem canUseAfter_base (hx : D.RunsOn R A x) :
    CanUseAfter D R A x a A ↔ CanUseValues R a (Present x A) := by
  constructor
  · rintro ⟨y, _, hyx, hcan⟩
    refine CanUseValues.mono hcan fun v hv => ?_
    rcases hv with ⟨m, hmA, rfl⟩
    exact ⟨m, hmA, (hyx m hmA).symm⟩
  · intro hcan
    exact ⟨x, hx, fun _ _ => rfl, hcan⟩

/-- Over a closed base `A ⊆ C` with `D.RunsOn R A x`, `CanUseAfter D R A x a C` holds iff some
`R`-run `y` on `C` agrees with `x` on all ports crossing from `A` into `C \ A` and enables `a`
from values present under `x` on `A` or under `y` on `C \ A`. Neither well-foundedness of `D`
nor `D.Closed C` is needed. -/
theorem canUseAfter_iff (hA : D.Closed A) (hAC : ∀ m, A m → C m) (hx : D.RunsOn R A x) :
    CanUseAfter D R A x a C ↔
      ∃ y, D.RunsOn R C y ∧ SameReads D A C y x ∧
        CanUseValues R a (fun v => Present x A v ∨ Present y (fun m => C m ∧ ¬ A m) v) := by
  constructor
  · rintro ⟨y, hy, hyx, hcan⟩
    refine ⟨y, hy, fun m _ _ i hAi => hyx (D.src m i) hAi, ?_⟩
    refine CanUseValues.mono hcan fun v hv => ?_
    rcases hv with ⟨m, hmC, rfl⟩
    by_cases hmA : A m
    · exact Or.inl ⟨m, hmA, (hyx m hmA).symm⟩
    · exact Or.inr ⟨m, ⟨hmC, hmA⟩, rfl⟩
  · rintro ⟨y, hy, hsame, hcan⟩
    let z : M → V := fun m => open Classical in if A m then x m else y m
    have hzA : ∀ m, A m → z m = x m := fun m hm => by
      unfold z
      rw [if_pos hm]
    have hzNotA : ∀ m, ¬ A m → z m = y m := fun m hm => by
      unfold z
      rw [if_neg hm]
    refine ⟨z, ?_, hzA, ?_⟩
    · intro m hmC
      by_cases hmA : A m
      · have hsrc : (fun i => z (D.src m i)) = fun i => x (D.src m i) :=
          funext fun i => hzA (D.src m i) (hA m hmA i)
        rw [hsrc, hzA m hmA]
        exact hx m hmA
      · have hsrc : (fun i => z (D.src m i)) = fun i => y (D.src m i) := by
          funext i
          by_cases hiA : A (D.src m i)
          · exact (hzA (D.src m i) hiA).trans (hsame m hmC hmA i hiA).symm
          · exact hzNotA (D.src m i) hiA
        rw [hsrc, hzNotA m hmA]
        exact hy m hmC
    · refine CanUseValues.mono hcan fun v hv => ?_
      rcases hv with ⟨m, hmA, rfl⟩ | ⟨m, ⟨hmC, hmA⟩, rfl⟩
      · exact ⟨m, hAC m hmA, hzA m hmA⟩
      · exact ⟨m, hmC, hzNotA m hmA⟩

/-- If `a` cannot be enabled after the fixed past `x` on `A`, then any alternative `R`-run `y`
on `C` that succeeds for `a` via wiring `s` must either alter a node in `A` directly read by
`C \ A`, or supply `a` from a node in `A` with a value not present under `x` on `A`. -/
theorem changed_past_of_failure (hA : D.Closed A) (hAC : ∀ m, A m → C m) (hx : D.RunsOn R A x)
    (hno : ¬ CanUseAfter D R A x a C) (hy : D.RunsOn R C y)
    {s : P a → M} (hs : ∀ i, C (s i)) (hok : ∃ w, R a (fun i => y (s i)) w) :
    (∃ m, C m ∧ ¬ A m ∧ ∃ i, A (D.src m i) ∧ y (D.src m i) ≠ x (D.src m i)) ∨
      ∃ i, A (s i) ∧ ¬ Present x A (y (s i)) := by
  refine Classical.byContradiction fun h => hno ?_
  refine (canUseAfter_iff hA hAC hx).mpr ⟨y, hy, ?_, ?_⟩
  · intro m hmC hmA i hiA
    exact Classical.byContradiction fun hne =>
      h (Or.inl ⟨m, hmC, hmA, i, hiA, hne⟩)
  · rcases hok with ⟨w, hw⟩
    refine ⟨w, ⟨fun i => y (s i), hw, fun i => ?_⟩⟩
    by_cases hiA : A (s i)
    · exact Or.inl (Classical.byContradiction fun hnp =>
        h (Or.inr ⟨i, hiA, hnp⟩))
    · exact Or.inr ⟨s i, ⟨hs i, hiA⟩, rfl⟩

/-- For the fixed diagram `D`, success after `x` on `A` transfers to any `R`-run `y` on `A`
that agrees with `x` on all ports crossing from `A` into `C \ A` and preserves `Present x A`.
This gives a sufficient transfer criterion on `D`, not a claim that these data are coarsest or
necessary in every case, nor that they can be observed or physically realized. -/
theorem canUseAfter_transfer (hA : D.Closed A) (hAC : ∀ m, A m → C m) (hy : D.RunsOn R A y)
    (he : SameReads D A C x y) (hsub : ∀ v, Present x A v → Present y A v)
    (hcan : CanUseAfter D R A x a C) : CanUseAfter D R A y a C := by
  rcases hcan with ⟨z, hz, hzx, huse⟩
  refine (canUseAfter_iff hA hAC hy).mpr ⟨z, hz, ?_, ?_⟩
  · intro m hmC hmA i hiA
    exact (hzx (D.src m i) hiA).trans (he m hmC hmA i hiA)
  · refine CanUseValues.mono huse fun v hv => ?_
    rcases hv with ⟨m, hmC, rfl⟩
    by_cases hmA : A m
    · exact Or.inl (hsub (z m) ⟨m, hmA, (hzx m hmA).symm⟩)
    · exact Or.inr ⟨m, ⟨hmC, hmA⟩, rfl⟩

end Intrinsic.Formation
