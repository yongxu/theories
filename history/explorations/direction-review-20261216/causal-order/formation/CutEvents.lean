import OpeningPaths
import Reachable
import SquareEvents

/-!
# CutEvents: Intrinsic Event Recovery on the Reachable Cut System

Working on an arbitrary well-founded formation diagram `D : Diagram P N` under a relational
formation law `R : Law P V` — without assuming finite cuts, `FinitePorts P`, whole-diagram
feasibility, event labels, value-based identity, or presupposing `Intrinsic.System.Laws` —
this module constructs a concrete `Intrinsic.System.Presentation` of the unlabeled reachable
one-step cut system `(cutOrder D R).steps.active` and applies the intrinsic reconstruction
theorems directly to it:

- `root_reach_iff_covered`: a live cut `A : LiveCut D R` is finitely reachable from the empty
  cut in `(cutOrder D R).steps` iff `Covered A.holds`.
- `SeenNode D R n`: node `n` occurs in at least one finitely reachable live cut.
  `seenNode_iff` characterizes `SeenNode D R n ↔ Occurs D R n ∧ Covered (Cone D n)`: nodes
  with infinite prerequisite cones are excluded rather than over-claimed. Under
  `FinitePorts P`, `seenNode_iff_of_finitePorts` reduces this to `Occurs D R n`.
- `cutPresentation D R hw`: a concrete `Intrinsic.System.Presentation` of
  `(cutOrder D R).steps.active` over `{n // SeenNode D R n}`, ordered by
  `Relation.TransGen D.Earlier`. As an immediate corollary (`cut_active_laws`),
  `(cutOrder D R).steps.active` satisfies `Intrinsic.System.Laws`.
- `cut_event_recovery`: applying `Presentation.event` and its bijectivity, presence, and
  strict-order theorems (`event_injective`, `event_surjective`, `seen_iff_present`,
  `prec_iff`) recovers `{n // SeenNode D R n}`, cut membership, and strict diagram precedence
  `Relation.TransGen D.Earlier` directly from the unlabeled reachable cut system.
- `active_cut_sameStep_iff`: via `Presentation.sameStep_iff_seen`, two actual one-step transitions
  in `(cutOrder D R).steps.active` are square-equivalent (`SameStep`) iff they freshly
  introduce the same `SeenNode`.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

variable {S V N : Type u} {P : S → Type u} {D : Diagram P N} {R : Law P V}

/-- A live cut is finitely reachable from the empty cut in `(cutOrder D R).steps`
if and only if its node set is finitely covered. -/
theorem root_reach_iff_covered (hw : WellFounded D.Earlier) (A : LiveCut D R) :
    (cutOrder D R).steps.Reach (cutOrder D R).root A ↔ Covered A.holds := by
  rw [cut_reach_iff hw]
  exact ⟨fun h => FinitePred.subset h.2 fun _ ha => ⟨ha, fun hf => hf⟩,
    fun h => ⟨(cutOrder D R).least _, FinitePred.subset h fun _ ha => ha.1⟩⟩

/-- A node of `D` is seen in the reachable cut system `(cutOrder D R).steps.active`
if it belongs to at least one finitely reachable live cut. -/
def SeenNode (D : Diagram P N) (R : Law P V) (n : N) : Prop :=
  ∃ X : (cutOrder D R).steps.Active, X.val.holds n

/-- Under `WellFounded D.Earlier`, a node is seen in the reachable cut system if and only if
it occurs in some realizable cut and its prerequisite cone is finitely covered. -/
theorem seenNode_iff (hw : WellFounded D.Earlier) (n : N) :
    SeenNode D R n ↔ Occurs D R n ∧ Covered (Cone D n) := by
  constructor
  · rintro ⟨X, hXn⟩
    refine ⟨⟨X.val, hXn⟩, ?_⟩
    have hcov : Covered X.val.holds := (root_reach_iff_covered hw X.val).mp X.property
    exact FinitePred.subset hcov (cone_subset_of_closed X.val.closed hXn)
  · rintro ⟨hocc, hcov⟩
    let C : LiveCut D R := {
      holds := Cone D n
      closed := closed_cone D n
      realized := hocc.cone
    }
    have hreach : (cutOrder D R).steps.Reach (cutOrder D R).steps.root C :=
      (root_reach_iff_covered hw C).mpr hcov
    exact ⟨⟨C, hreach⟩, mem_cone_self D n⟩

/-- Under `FinitePorts P` and `WellFounded D.Earlier`, every prerequisite cone is finitely
covered, so a node is seen in the reachable cut system iff it occurs in some realizable cut. -/
theorem seenNode_iff_of_finitePorts (hw : WellFounded D.Earlier) (hp : FinitePorts P) (n : N) :
    SeenNode D R n ↔ Occurs D R n := by
  rw [seenNode_iff hw n]
  refine ⟨fun h => h.1, fun hocc => ⟨hocc, ?_⟩⟩
  rcases finite_closed_cover_gen hp D hw [n] with ⟨A, hcl, hcov, hmem⟩
  exact FinitePred.subset hcov (cone_subset_of_closed hcl (hmem n (List.Mem.head [])))

/-- Concrete faithful presentation of the unlabeled reachable one-step cut system
`(cutOrder D R).steps.active` by finitely reachable occurring nodes `{n // SeenNode D R n}`
with strict prerequisite precedence `Relation.TransGen D.Earlier`. -/
def cutPresentation (D : Diagram P N) (R : Law P V) (hw : WellFounded D.Earlier) :
    Intrinsic.System.Presentation (cutOrder D R).steps.active {n // SeenNode D R n} where
  net := {
    prec := fun n k => Relation.TransGen D.Earlier n.val k.val
    precIrrefl := fun n => earlier_irrefl hw n.val
    precTrans := fun h1 h2 => Relation.TransGen.trans h1 h2
  }
  seen := fun X e => X.val.holds e.val
  empty := fun _ h => False.elim h
  finite := fun X => by
    have hcov : Covered X.val.holds := (root_reach_iff_covered hw X.val).mp X.property
    by_cases hne : ∃ n, X.val.holds n
    · rcases hne with ⟨n₀, hn₀⟩
      let g : {n // X.val.holds n} → {n // SeenNode D R n} := fun m => ⟨m.val, X, m.property⟩
      exact FinitePred.subset (covered_range (covered_subtype hcov ⟨n₀, hn₀⟩) g)
        (fun e hXe => ⟨⟨e.val, hXe⟩, Subtype.ext rfl⟩)
    · exact ⟨[], fun e hXe => False.elim (hne ⟨e.val, hXe⟩)⟩
  ext := fun {X Y} h =>
    Subtype.ext <| LiveCut.ext fun n =>
      ⟨fun hXn => (h ⟨n, X, hXn⟩).mp hXn,
       fun hYn => (h ⟨n, Y, hYn⟩).mpr hYn⟩
  visible := fun e => e.property
  down := fun X _ _ hpq hq =>
    cone_subset_of_closed X.val.closed hq _ (Or.inr hpq)
  realize := fun X U hsub hdown => by
    change ∀ ⦃p q : {m // SeenNode D R m}⦄,
      Relation.TransGen D.Earlier p.val q.val → U q → U p at hdown
    let A : N → Prop := fun n => ∃ h : SeenNode D R n, U ⟨n, h⟩
    have hAX : ∀ n, A n → X.val.holds n := by
      rintro n ⟨h, hU⟩
      exact hsub ⟨n, h⟩ hU
    have hclosed : D.Closed A := by
      rintro n ⟨hn, hUn⟩ i
      have hXsrc : X.val.holds (D.src n i) := X.val.closed n (hsub ⟨n, hn⟩ hUn) i
      have hsrcSeen : SeenNode D R (D.src n i) := ⟨X, hXsrc⟩
      exact ⟨hsrcSeen, @hdown ⟨D.src n i, hsrcSeen⟩ ⟨n, hn⟩ (Relation.TransGen.single ⟨i, rfl⟩) hUn⟩
    let Y₀ : LiveCut D R := {
      holds := A
      closed := hclosed
      realized := realized_of_subset X.val hclosed hAX
    }
    have hcov : Covered Y₀.holds :=
      FinitePred.subset ((root_reach_iff_covered hw X.val).mp X.property) hAX
    have hreach : (cutOrder D R).steps.Reach (cutOrder D R).steps.root Y₀ :=
      (root_reach_iff_covered hw Y₀).mpr hcov
    refine ⟨⟨Y₀, hreach⟩, fun ⟨n, hn⟩ => ?_⟩
    exact ⟨fun ⟨_, hU⟩ => hU, fun hU => ⟨hn, hU⟩⟩
  step_iff := fun X Y => by
    constructor
    · intro hstep
      rcases (cut_atom_iff hw X.val Y.val).mp hstep with ⟨n, hXn, _, hY⟩
      refine ⟨⟨n, Y, (hY n).mpr (Or.inr rfl)⟩, hXn, fun f => ?_⟩
      constructor
      · intro hYf
        rcases (hY f.val).mp hYf with hXf | hEq
        · exact Or.inl hXf
        · exact Or.inr (Subtype.ext hEq)
      · rintro (hXf | rfl)
        · exact (hY f.val).mpr (Or.inl hXf)
        · exact (hY n).mpr (Or.inr rfl)
    · rintro ⟨e, hXe, hY⟩
      have hYall : ∀ m, Y.val.holds m ↔ X.val.holds m ∨ m = e.val := by
        intro m
        constructor
        · intro hYm
          rcases (hY ⟨m, Y, hYm⟩).mp hYm with hXm | hEq
          · exact Or.inl hXm
          · exact Or.inr (congrArg Subtype.val hEq)
        · rintro (hXm | rfl)
          · exact (hY ⟨m, X, hXm⟩).mpr (Or.inl hXm)
          · exact (hY e).mpr (Or.inr rfl)
      have hYe : Y.val.holds e.val := (hYall e.val).mpr (Or.inr rfl)
      have hsrc : ∀ i, X.val.holds (D.src e.val i) := by
        intro i
        have hYsrc : Y.val.holds (D.src e.val i) := Y.val.closed e.val hYe i
        rcases (hYall (D.src e.val i)).mp hYsrc with hXsrc | hEq
        · exact hXsrc
        · exact False.elim (earlier_irrefl hw e.val (Relation.TransGen.single ⟨i, hEq⟩))
      exact (cut_atom_iff hw X.val Y.val).mpr ⟨e.val, hXe, hsrc, hYall⟩

/-- The reachable one-step cut system `(cutOrder D R).steps.active` satisfies the intrinsic
order-theoretic laws as a direct corollary of `cutPresentation`. -/
theorem cut_active_laws (D : Diagram P N) (R : Law P V) (hw : WellFounded D.Earlier) :
    (cutOrder D R).steps.active.Laws :=
  (cutPresentation D R hw).laws

/-- Intrinsic event recovery for the unlabeled reachable cut system `(cutOrder D R).steps.active`:
its intrinsic events (`Event`), presence (`Present`), and strict reachability order recover
precisely `{n // SeenNode D R n}`, cut membership, and strict diagram precedence
`Relation.TransGen D.Earlier`. -/
theorem cut_event_recovery (D : Diagram P N) (R : Law P V) (hw : WellFounded D.Earlier) :
    ∃ f : {n // SeenNode D R n} → (cutOrder D R).steps.active.Event,
      (∀ x y, f x = f y → x = y) ∧
      (∀ e, ∃ x, f x = e) ∧
      (∀ (X : (cutOrder D R).steps.Active) (x : {n // SeenNode D R n}),
        X.val.holds x.val ↔ (cutOrder D R).steps.active.Present X (f x)) ∧
      ∀ (x y : {n // SeenNode D R n}),
        Relation.TransGen D.Earlier x.val y.val ↔
          ((cutOrder D R).steps.active.Reach (f x).val (f y).val ∧ f x ≠ f y) := by
  let pres := cutPresentation D R hw
  exact ⟨pres.event,
    fun _ _ h => pres.event_injective h,
    fun e => pres.event_surjective e,
    fun X x => pres.seen_iff_present X x,
    fun x y => pres.prec_iff x y⟩

/-- Two actual one-step transitions in `(cutOrder D R).steps.active` are square-equivalent
(`SameStep`) if and only if they freshly introduce the same `SeenNode`. -/
theorem active_cut_sameStep_iff (hw : WellFounded D.Earlier)
    {X Y Z W : (cutOrder D R).steps.Active}
    (hXY : (cutOrder D R).steps.active.step X Y)
    (hZW : (cutOrder D R).steps.active.step Z W) :
    (cutOrder D R).steps.active.SameStep X Y Z W ↔
      ∃ e : {n // SeenNode D R n},
        (¬ X.val.holds e.val ∧ Y.val.holds e.val) ∧
        (¬ Z.val.holds e.val ∧ W.val.holds e.val) :=
  (cutPresentation D R hw).sameStep_iff_seen hXY hZW

end Intrinsic.Formation
