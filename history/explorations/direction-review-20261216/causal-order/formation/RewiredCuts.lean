import PriorChange
import InputCuts

/-!
# RewiredCuts: Where Deleting vs. Keeping `n` Diverges in the Redirected Diagram

For a fixed well-founded past diagram `U : Diagram P N` with an opening `OpensAfter U R n p a s`,
let `t := Diagram.redirect s n p` and `E := U.extend a t` be the redirected extension. While
`PriorChange` shows that globally (quantifying over diagrams) `RobustChange R` coincides with
failing `PriorAvailable`, on a **fixed** witness `(U, n, p, a, s)` deleting `n` (`PriorAvailable`)
and keeping `n` (`E.Feasible R`) can separate whenever `R` is non-determinate:

- `priorAvailable_cuts` constructs the covering live-cut pair `A ⋖ B` in `cutOrder E R` where
  `B = U.before a t hf` holds on all old nodes `some m` (excluding `none`) and `A = B.withoutLast`
  removes the maximal node `some n`. `PriorAvailable U R n p a s` coincides with `CanStart A none`,
  whereas `E.Feasible R` coincides with `CanStart B none`.
- `priorAvailable_iff_redirected_of_determinate` shows that under `Determinate R`, deleting `n`
  and keeping `n` coincide on the fixed diagram `(U, n, p, a, s)` via
  `runsOn_unique_of_determinate`.
- `priorAvailable_and_not_redirected_iff_split` characterizes the fixed-witness gap
  `PriorAvailable U R n p a s ∧ ¬ E.Feasible R` inside `E`: at the cut `A`, both `some n` and
  `none` are individually startable (`CanStart A (some n)` and `CanStart A none`), yet no single
  joint frontier record in `jointLower R (E.atCut A.closed R)` simultaneously admits both.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

variable {S V N : Type u} {P : S → Type u}

private theorem redirect_ne_self {I : Type u} (s : I → N) {n p : N} (hpn : p ≠ n) (i : I) :
    Diagram.redirect s n p i ≠ n := by
  rcases Classical.em (s i = n) with hi | hi
  · rw [Diagram.redirect_eq s p hi]
    exact hpn
  · rw [Diagram.redirect_ne s p hi]
    exact hi

/-- On the redirected extension `E := U.extend a (Diagram.redirect s n p)` of a well-founded past
diagram `U` satisfying `OpensAfter U R n p a s`, there is a covering pair of live cuts `A ⋖ B` in
`cutOrder E R` where `B` holds on all old nodes `some m` (excluding `none`) and `A` removes the
maximal node `some n`, such that `PriorAvailable U R n p a s` is equivalent to `CanStart A none`
and `E.Feasible R` is equivalent to `CanStart B none`. -/
theorem priorAvailable_cuts {U : Diagram P N} {R : Law P V} {n p : N} {a : S} {s : P a → N}
    (hw : WellFounded U.Earlier) (h : OpensAfter U R n p a s) :
    ∃ A B : LiveCut (U.extend a (Diagram.redirect s n p)) R,
      (cutOrder (U.extend a (Diagram.redirect s n p)) R).Atom A B ∧
      (∀ m, A.holds (some m) ↔ m ≠ n) ∧
      ¬ A.holds none ∧
      (∀ m, B.holds (some m)) ∧
      ¬ B.holds none ∧
      (PriorAvailable U R n p a s ↔ CanStart A none) ∧
      ((U.extend a (Diagram.redirect s n p)).Feasible R ↔ CanStart B none) := by
  let t : P a → N := Diagram.redirect s n p
  let E : Diagram P (Option N) := U.extend a t
  have hwE : WellFounded E.Earlier := U.extend_wf a t hw
  rcases (opensAfter_iff U R n p a s hw).mp h with ⟨hmax, hpn, _, hfeas⟩
  rcases (U.extend_feasible_iff a s R).mp hfeas with ⟨x₀, hx₀, _⟩
  have hf : U.Feasible R := ⟨x₀, hx₀⟩
  let B : LiveCut E R := U.before a t hf
  have hB_some : ∀ m, B.holds (some m) := fun _ => True.intro
  have hB_none : ¬ B.holds none := fun hnone => hnone
  have hnLast : Last E B.holds (some n) := by
    refine ⟨True.intro, fun k hBk hnk => ?_⟩
    cases k with
    | none => exact hB_none hBk
    | some m =>
      rcases hnk with ⟨i, hi⟩
      have hi' : some (U.src m i) = some n := hi
      injection hi' with hEq
      exact hmax m ⟨i, hEq⟩
  let A : LiveCut E R := B.withoutLast hnLast
  rcases atom_withoutLast hwE B hnLast with ⟨hAB, _, _⟩
  have hA_some : ∀ m, A.holds (some m) ↔ m ≠ n := by
    intro m
    constructor
    · intro hAm hmn
      exact hAm.2 (congrArg Option.some hmn)
    · intro hmn
      refine ⟨True.intro, fun hEq => ?_⟩
      injection hEq with hmn'
      exact hmn hmn'
  have hA_none : ¬ A.holds none := fun hnone => hnone.1
  have hreadyA : E.Ready A.holds none :=
    ⟨hA_none, fun i => (hA_some (t i)).mpr (redirect_ne_self s hpn i)⟩
  have hprior : PriorAvailable U R n p a s ↔ CanStart A none := by
    rw [canStart_iff_added hwE A none]
    constructor
    · rintro ⟨x, hx, z, hz⟩
      have hc : E.Closed (fun o => A.holds o ∨ o = none) := by
        rintro o (hAo | rfl) i
        · exact Or.inl (A.closed o hAo i)
        · exact Or.inl (hreadyA.2 i)
      let f : {o : Option N // A.holds o ∨ o = none} → V :=
        fun o => Diagram.extendVal x z o.val
      refine ⟨hreadyA, hc, fun j => f ⟨j.val, j.property.1⟩, f, ?_, fun _ => rfl⟩
      rintro ⟨oval, ho⟩
      cases oval with
      | none => exact hz
      | some m =>
        have hmn : m ≠ n := by
          rcases ho with hAm | hEq
          · exact (hA_some m).mp hAm
          · cases hEq
        exact hx m hmn
    · rintro ⟨_, hc, _, f, hf', _⟩
      classical
      let z : V := f ⟨none, Or.inr rfl⟩
      let x : N → V := fun m =>
        if hmn : m ≠ n then f ⟨some m, Or.inl ((hA_some m).mpr hmn)⟩ else z
      have hx_eq : ∀ {m : N} (hmn : m ≠ n) (hm : A.holds (some m) ∨ some m = none),
          x m = f ⟨some m, hm⟩ := by
        intro m hmn hm
        dsimp only [x]
        rewrite [dif_pos hmn]
        rfl
      refine ⟨x, ?_, z, ?_⟩
      · intro m hmn
        have hAm : A.holds (some m) := (hA_some m).mpr hmn
        have hm : A.holds (some m) ∨ some m = none := Or.inl hAm
        have hsrc : (fun i => x (U.src m i)) =
            fun i => f ⟨E.src (some m) i, hc (some m) hm i⟩ := by
          funext i
          have hne : U.src m i ≠ n := (hA_some (U.src m i)).mp (A.closed (some m) hAm i)
          exact hx_eq hne (hc (some m) hm i)
        rw [hsrc, hx_eq hmn hm]
        exact hf' ⟨some m, hm⟩
      · have hnone : A.holds none ∨ (none : Option N) = none := Or.inr rfl
        have hsrc : (fun i => x (Diagram.redirect s n p i)) =
            fun i => f ⟨E.src none i, hc none hnone i⟩ := by
          funext i
          exact hx_eq (redirect_ne_self s hpn i) (hc none hnone i)
        rw [hsrc]
        exact hf' ⟨none, hnone⟩
  exact ⟨A, B, hAB, hA_some, hA_none, hB_some, hB_none, hprior,
    (canStart_before_iff U a t hf).symm⟩

/-- Under a determinate law on a well-founded past diagram `U` with `OpensAfter U R n p a s`,
`PriorAvailable U R n p a s` coincides with feasibility of the redirected extension
`U.extend a (Diagram.redirect s n p)`: by `runsOn_unique_of_determinate`, any run of `U` agrees
on `m ≠ n` with any local run on `m ≠ n`, hence agrees on every port of `Diagram.redirect s n p`. -/
theorem priorAvailable_iff_redirected_of_determinate {U : Diagram P N} {R : Law P V}
    {n p : N} {a : S} {s : P a → N}
    (hw : WellFounded U.Earlier) (h : OpensAfter U R n p a s) (hd : Determinate R) :
    PriorAvailable U R n p a s ↔ (U.extend a (Diagram.redirect s n p)).Feasible R := by
  rcases (opensAfter_iff U R n p a s hw).mp h with ⟨hmax, hpn, _, hfeas⟩
  rcases (U.extend_feasible_iff a s R).mp hfeas with ⟨x₀, hx₀, _⟩
  constructor
  · rintro ⟨x, hx, z, hz⟩
    have hclosed : U.Closed (fun m => m ≠ n) := fun m _ i hEq => hmax m ⟨i, hEq⟩
    have heq : ∀ m, m ≠ n → x₀ m = x m :=
      runsOn_unique_of_determinate hw hd hclosed (fun m _ => hx₀ m) hx
    have hargs : (fun i => x₀ (Diagram.redirect s n p i)) =
        fun i => x (Diagram.redirect s n p i) :=
      funext fun i => heq (Diagram.redirect s n p i) (redirect_ne_self s hpn i)
    refine (U.extend_feasible_iff a (Diagram.redirect s n p) R).mpr ⟨x₀, hx₀, z, ?_⟩
    rw [hargs]
    exact hz
  · intro hred
    rcases (U.extend_feasible_iff a (Diagram.redirect s n p) R).mp hred with ⟨x, hx, hz⟩
    exact ⟨x, fun m _ => hx m, hz⟩

/-- For a fixed witness `(U, n, p, a, s)` with `OpensAfter U R n p a s`, having `PriorAvailable`
succeed while keeping `n` in the redirected extension `E := U.extend a (Diagram.redirect s n p)`
fails is equivalent to the exact cut-level split at `A = B \ {some n}`: both `some n` and `none`
are individually startable at `A`, yet no single joint frontier record in
`jointLower R (E.atCut A.closed R)` simultaneously admits both. -/
theorem priorAvailable_and_not_redirected_iff_split {U : Diagram P N} {R : Law P V}
    {n p : N} {a : S} {s : P a → N}
    (hw : WellFounded U.Earlier) (h : OpensAfter U R n p a s) :
    (PriorAvailable U R n p a s ∧ ¬ (U.extend a (Diagram.redirect s n p)).Feasible R) ↔
      ∃ A B : LiveCut (U.extend a (Diagram.redirect s n p)) R,
        (cutOrder (U.extend a (Diagram.redirect s n p)) R).Atom A B ∧
        (∀ m, A.holds (some m) ↔ m ≠ n) ∧
        ¬ A.holds none ∧
        (∀ m, B.holds (some m)) ∧
        ¬ B.holds none ∧
        CanStart A (some n) ∧
        CanStart A none ∧
        ¬ ∃ x, jointLower R ((U.extend a (Diagram.redirect s n p)).atCut A.closed R) x ∧
          (U.extend a (Diagram.redirect s n p)).Admits R x (some n) ∧
          (U.extend a (Diagram.redirect s n p)).Admits R x none := by
  have hwE : WellFounded (U.extend a (Diagram.redirect s n p)).Earlier :=
    U.extend_wf a (Diagram.redirect s n p) hw
  have hne : (some n : Option N) ≠ none := fun hEq => by cases hEq
  rcases priorAvailable_cuts hw h with
    ⟨A, B, hAB, hA_some, hA_none, hB_some, hB_none, hprior, hfeas⟩
  have hBn : B.holds (some n) := hB_some n
  have hAn : ¬ A.holds (some n) := fun hAm => (hA_some n).mp hAm rfl
  constructor
  · rintro ⟨hpa, hnotfeas⟩
    have hCanN : CanStart A (some n) := ⟨hAn, B, hAB, hBn⟩
    have hCanNone : CanStart A none := hprior.mp hpa
    refine ⟨A, B, hAB, hA_some, hA_none, hB_some, hB_none, hCanN, hCanNone, fun hjoint => ?_⟩
    have hBnone : CanStart B none :=
      (still_possible_iff hwE hAB hBn hAn hCanNone hne).mpr hjoint
    exact hnotfeas (hfeas.mpr hBnone)
  · rintro ⟨A', _, _, hA'_some, hA'_none, _, _, _, hCanNone', hnoJoint⟩
    have hAA' : A' = A := by
      apply LiveCut.ext
      intro o
      cases o with
      | none => exact ⟨fun ho => False.elim (hA'_none ho), fun ho => False.elim (hA_none ho)⟩
      | some m => exact (hA'_some m).trans (hA_some m).symm
    cases hAA'
    refine ⟨hprior.mpr hCanNone', fun hred => ?_⟩
    have hBnone : CanStart B none := hfeas.mp hred
    exact hnoJoint ((still_possible_iff hwE hAB hBn hAn hCanNone' hne).mp hBnone)

end Intrinsic.Formation
