import JointPast
import SourcePattern
import PortBoundary

/-!
# SourceBoundary: Exact Signature Boundary for Fixed-Past Splits Under Relabeling

This module characterizes exactly which port signatures `P : S → Type u` and target
constructors `a : S` admit a `PastSplit`: a single well-founded diagram `D`, downward-closed
cuts `A ⊆ B`, formation law `R`, and two full `R`-runs `x, y` on `B` with identical value
sets on `A`, pointwise bidirectional `Relabels R` on `A`, `a` enabled under `x` on
`B`, yet `¬ CanUseAfter D R A y a B`. The target is necessarily unavailable on the old
pool by `PastSplit.not_before`.

- Forward (`→`): directly from `port_pair_bound_of_past_difference` (a product-capacity bound on
  `P a × P d` for an extension running on all of `B`, which may come from a side branch in `B \ A`).
- Backward (`←`): given `Nonempty (Tree P)`, `d ≠ a`, and two distinct port pairs
  `(i₀, j₀) ≠ (i₁, j₁) : P a × P d`, we extract a portless constructor `b` and build a
  two-layer diagram over `Sum (Option Bit.{u}) (P a)` under `PastWitness.law P a d` where
  swapping raw bits on `A` keeps all `d`-inputs equal to `ULift.up false` under `y`.
  This is a signature-level counterexample construction (using `Classical`, without finite
  ports or decidable equality), not a general structural characterization of a fixed law.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

private def baseX : Option PastWitness.Bit.{u} → PastWitness.Bit.{u}
  | none => ULift.up false
  | some c => c

private def baseY : Option PastWitness.Bit.{u} → PastWitness.Bit.{u}
  | none => ULift.up false
  | some c => PastWitness.flipB c

private def witnessA {α β : Type u} : Sum α β → Prop
  | .inl _ => True
  | .inr _ => False

private noncomputable def witnessPick {I J : Type u}
    (i₀ : I) (j₀ : J) (i : I) (j : J) : Option PastWitness.Bit.{u} :=
  open Classical in
  if (i, j) = (i₀, j₀) then some (ULift.up true) else none

private theorem witnessPick_self {I J : Type u} (i₀ : I) (j₀ : J) :
    witnessPick i₀ j₀ i₀ j₀ = some (ULift.up true) := by
  unfold witnessPick
  rewrite [if_pos rfl]
  rfl

private theorem witnessPick_ne {I J : Type u} {i₀ i₁ : I} {j₀ j₁ : J}
    (hne : (i₁, j₁) ≠ (i₀, j₀)) :
    witnessPick i₀ j₀ i₁ j₁ = none := by
  unfold witnessPick
  rewrite [if_neg hne]
  rfl

private theorem baseY_witnessPick {I J : Type u} (i₀ : I) (j₀ : J) (i : I) (j : J) :
    baseY (witnessPick i₀ j₀ i j) = ULift.up false := by
  by_cases h : (i, j) = (i₀, j₀)
  · unfold witnessPick
    rewrite [if_pos h]
    rfl
  · unfold witnessPick
    rewrite [if_neg h]
    rfl

private noncomputable def witnessDiagram {S : Type u} (P : S → Type u) (a d b : S)
    (hb : P b → False) (i₀ : P a) (j₀ : P d) :
    Diagram P (Sum (Option PastWitness.Bit.{u}) (P a)) where
  root := .inl none
  op := fun
    | .inl _ => b
    | .inr _ => d
  src := fun
    | .inl _ => fun k => False.elim (hb k)
    | .inr i => fun j => .inl (witnessPick i₀ j₀ i j)

private theorem witnessDiagram_wf {S : Type u} (P : S → Type u) (a d b : S)
    (hb : P b → False) (i₀ : P a) (j₀ : P d) :
    WellFounded (witnessDiagram P a d b hb i₀ j₀).Earlier := by
  have hInl : ∀ o : Option PastWitness.Bit.{u},
      Acc (witnessDiagram P a d b hb i₀ j₀).Earlier (.inl o) := fun o =>
    Acc.intro (Sum.inl o) fun _ hm => by
      rcases hm with ⟨k, _⟩
      exact False.elim (hb k)
  refine WellFounded.intro fun n => ?_
  cases n with
  | inl o => exact hInl o
  | inr i =>
    exact Acc.intro (Sum.inr i) fun _ hm => by
      rcases hm with ⟨j, rfl⟩
      exact hInl (witnessPick i₀ j₀ i j)

private noncomputable def witnessLift {I J : Type u}
    (i₀ : I) (j₀ : J) (f : Option PastWitness.Bit.{u} → PastWitness.Bit.{u}) :
    Sum (Option PastWitness.Bit.{u}) I → PastWitness.Value.{u}
  | .inl o => Sum.inl (f o)
  | .inr i => Sum.inr (PastWitness.seen (fun j : J => Sum.inl (f (witnessPick i₀ j₀ i j))))

private theorem witnessLift_runs {S : Type u} (P : S → Type u) (a d b : S)
    (hb : P b → False) (i₀ : P a) (j₀ : P d)
    (f : Option PastWitness.Bit.{u} → PastWitness.Bit.{u}) :
    (witnessDiagram P a d b hb i₀ j₀).RunsOn (PastWitness.law P a d) (fun _ => True)
      (witnessLift i₀ j₀ f) := by
  intro n _
  cases n with
  | inl o => exact Or.inl ⟨hb, f o, rfl⟩
  | inr i => exact Or.inr (Or.inl ⟨rfl, rfl⟩)

/-- Exact signature boundary for `PastSplit`: a relabeling-equivalent past on `A` can separate
`CanUseAfter` for target `a` on a well-founded diagram `B ⊇ A` if and only if `Tree P` is
nonempty and some other constructor `d ≠ a` provides at least two distinct port pairs in
`P a × P d`. -/
theorem exists_pastSplit_iff {S : Type u} (P : S → Type u) (a : S) :
    (∃ (V M : Type u) (R : Law P V) (D : Diagram P M) (A B : M → Prop) (x y : M → V),
      PastSplit D R a A B x y) ↔
      Nonempty (Tree P) ∧ ∃ d, d ≠ a ∧ ∃ i j : P a × P d, i ≠ j := by
  constructor
  · rintro ⟨V, M, R, D, A, B, x, y,
      hw, hA, hB, hAB, hxRun, hyRun, hPresEq, hRel, hUseB, hNoAfterY⟩
    exact port_pair_bound_of_past_difference hw hA hB hAB hyRun
      (fun v hv => Eq.mp (congrFun hPresEq v) hv)
      (fun q => (hRel q.val q.property.1).1)
      ⟨x, hxRun, fun _ _ => rfl, hUseB⟩
      hNoAfterY
  · rintro ⟨ht, d, hda, ⟨i₀, j₀⟩, ⟨i₁, j₁⟩, hpne⟩
    rcases exists_leaf ht with ⟨b, hb⟩
    let D := witnessDiagram P a d b hb i₀ j₀
    let x := witnessLift i₀ j₀ baseX
    let y := witnessLift i₀ j₀ baseY
    have hA : D.Closed witnessA := by
      intro n hn k
      cases n with
      | inl _ => exact False.elim (hb k)
      | inr _ => exact False.elim hn
    have hPresEq : Present x witnessA = Present y witnessA := by
      funext v
      apply propext
      constructor
      · rintro ⟨m, hmA, rfl⟩
        cases m with
        | inl o =>
          refine ⟨.inl (some (PastWitness.flipB (baseX o))), True.intro, ?_⟩
          exact congrArg Sum.inl (PastWitness.flipB_flipB (baseX o))
        | inr _ => exact False.elim hmA
      · rintro ⟨m, hmA, rfl⟩
        cases m with
        | inl o => exact ⟨.inl (some (baseY o)), True.intro, rfl⟩
        | inr _ => exact False.elim hmA
    have hRel : ∀ q, witnessA q →
        Relabels (PastWitness.law P a d) (x q) (y q) ∧
        Relabels (PastWitness.law P a d) (y q) (x q) := by
      intro q hq
      cases q with
      | inl o =>
        exact ⟨PastWitness.raw_relabels P a d (baseX o) (baseY o),
               PastWitness.raw_relabels P a d (baseY o) (baseX o)⟩
      | inr _ => exact False.elim hq
    have hUseB : CanUseValues (PastWitness.law P a d) a (Present x (fun _ => True)) := by
      refine (canUseValues_present_iff (PastWitness.law P a d) a x (fun _ => True)).mpr ?_
      refine ⟨fun i => .inr i, fun _ => True.intro, Sum.inr (fun _ => True), ?_⟩
      refine Or.inr (Or.inr ⟨rfl, ?_, rfl⟩)
      intro c
      rcases c with ⟨cb⟩
      cases cb with
      | false =>
        refine ⟨i₁, PastWitness.seen (fun j : P d => Sum.inl (baseX (witnessPick i₀ j₀ i₁ j))),
          rfl, j₁, ?_⟩
        exact congrArg Sum.inl (congrArg baseX (witnessPick_ne hpne.symm))
      | true =>
        refine ⟨i₀, PastWitness.seen (fun j : P d => Sum.inl (baseX (witnessPick i₀ j₀ i₀ j))),
          rfl, j₀, ?_⟩
        exact congrArg Sum.inl (congrArg baseX (witnessPick_self i₀ j₀))
    have hNoAfterY :
        ¬ CanUseAfter D (PastWitness.law P a d) witnessA y a (fun _ => True) := by
      rintro ⟨z, hzRun, hzA, huse⟩
      rcases (canUseValues_present_iff (PastWitness.law P a d) a z (fun _ => True)).mp huse with
        ⟨s, _, _, hR⟩
      rcases hR with ⟨hPa, _⟩ | ⟨had, _⟩ | ⟨_, hbits, _⟩
      · exact hPa i₀
      · exact hda had.symm
      · rcases hbits (ULift.up true) with ⟨i, T, hzi, hTtrue⟩
        dsimp only at hzi
        cases hsi : s i with
        | inl o =>
          rw [hsi] at hzi
          have hzo : z (.inl o) = Sum.inl (baseY o) := hzA (.inl o) True.intro
          rw [hzo] at hzi
          cases hzi
        | inr k =>
          rw [hsi] at hzi
          have hstep :
              PastWitness.law P a d d
                (fun j : P d => z (.inl (witnessPick i₀ j₀ k j))) (z (.inr k)) :=
            hzRun (.inr k) True.intro
          rcases hstep with ⟨hPd, _⟩ | ⟨_, hzEq⟩ | ⟨hdaEq, _, _⟩
          · exact hPd j₀
          · have hTeq : T = PastWitness.seen (fun j : P d => z (.inl (witnessPick i₀ j₀ k j))) :=
              Sum.inr.inj (hzi.symm.trans hzEq)
            rw [hTeq] at hTtrue
            rcases hTtrue with ⟨j, hj⟩
            dsimp only at hj
            have hzj : z (.inl (witnessPick i₀ j₀ k j)) = Sum.inl (ULift.up false) :=
              (hzA (.inl (witnessPick i₀ j₀ k j)) True.intro).trans
                (congrArg Sum.inl (baseY_witnessPick i₀ j₀ k j))
            rw [hzj] at hj
            have hbool : false = true := congrArg ULift.down (Sum.inl.inj hj)
            cases hbool
          · exact hda hdaEq
    exact ⟨PastWitness.Value.{u}, Sum (Option PastWitness.Bit.{u}) (P a),
      PastWitness.law P a d, D, witnessA, (fun _ => True), x, y,
      witnessDiagram_wf P a d b hb i₀ j₀, hA, (fun _ _ _ => True.intro),
      (fun _ _ => True.intro), witnessLift_runs P a d b hb i₀ j₀ baseX,
      witnessLift_runs P a d b hb i₀ j₀ baseY, hPresEq, hRel, hUseB, hNoAfterY⟩

end Intrinsic.Formation
