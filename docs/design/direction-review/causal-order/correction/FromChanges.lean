import Reconstruction
import WorkingRule
import ReviewRace

/-!
# FromChanges: Representation-Free Causal Choice from Unlabeled Transitions

Connects unlabeled transition laws (`D.Laws`) directly to anonymous local-feedback choice,
its finite-signal operational realization, the review race, and the maximal lasting gate:
- `cover_rename_iff`, `signals_rename`, and `observation_rename` show that `immediate`,
  uniform anonymous signal runs, and `observation (immediate _) (shared _)` are invariant
  under the canonical renaming `P.rename Q` between any two presentations of `D`, ruling out
  information smuggled through event names.
- `from_changes` starts from `laws : D.Laws` (with `H := laws.presentation`) and
  packages the finite causal basis `ys`, the exact view-separation criterion for a
  finite-signal `Follows` controller exhibiting both `Turn` and `Race`, and the finite-signal
  realization of `secure`.
- Scope limits:
  - `Realized` guarantees only a finite signal alphabet (at most `ys.length + 1` symbols), not
    bounded total history memory, learning of the update/decision tables, or guaranteed arrival
    of `q` or `s`.
  - `secure` guarantees `Sound ∧ Honored` without requiring responsiveness (`Reacts`).
  - The target predicate `disputed H q s` and `wanted a b (disputed H q s)` are externally
    supplied rather than derived from the causal order; the roles of `q` and `s` are
    interchangeable (`OpenPair` and `SharedInputs` are symmetric in `q` and `s`).
-/

set_option autoImplicit false

namespace Intrinsic.Repair

open Intrinsic.System

universe u

section Renaming

variable {S E F : Type u} {D : System S}

/-- Immediate (covering) causal edges are preserved and reflected by canonical renaming between
any two presentations of the same transition system `D`. -/
theorem cover_rename_iff (P : Presentation D E) (Q : Presentation D F) (d e : E) :
    (immediate P).input d e ↔ (immediate Q).input (P.rename Q d) (P.rename Q e) := by
  constructor
  · rintro ⟨hde, hcov⟩
    refine ⟨(P.prec_rename_iff Q d e).mp hde, fun f hpf hfe => ?_⟩
    rcases P.rename_surjective Q f with ⟨c, rfl⟩
    exact hcov c ((P.prec_rename_iff Q d c).mpr hpf) ((P.prec_rename_iff Q c e).mpr hfe)
  · rintro ⟨hde, hcov⟩
    refine ⟨(P.prec_rename_iff Q d e).mpr hde, fun c hdc hce => ?_⟩
    exact hcov (P.rename Q c) ((P.prec_rename_iff Q d c).mp hdc) ((P.prec_rename_iff Q c e).mp hce)

/-- Any uniform anonymous signal update produces identical signals along `immediate` across
arbitrary presentations of `D`, ruling out information smuggled through event names. -/
theorem signals_rename {M : Type u} (P : Presentation D E) (Q : Presentation D F)
    {up : (M → Prop) → M} {v : E → M} {w : F → M}
    (hv : Signals (immediate P) up v) (hw : Signals (immediate Q) up w) :
    ∀ e, v e = w (P.rename Q e) := by
  intro e
  refine (prec_wf P).induction (C := fun e => v e = w (P.rename Q e)) e ?_
  intro x ih
  rw [hv x, hw (P.rename Q x)]
  apply congrArg up
  funext m
  apply propext
  constructor
  · rintro ⟨d, hdx, rfl⟩
    exact ⟨P.rename Q d, (cover_rename_iff P Q d x).mp hdx, (ih d hdx.1).symm⟩
  · rintro ⟨f, hfx, rfl⟩
    rcases P.rename_surjective Q f with ⟨d, rfl⟩
    have hdx : (immediate P).input d x := (cover_rename_iff P Q d x).mpr hfx
    exact ⟨d, hdx, ih d hdx.1⟩

private theorem shared_rename_iff (P : Presentation D E) (Q : Presentation D F) (d e : E) :
    shared P d e ↔ shared Q (P.rename Q d) (P.rename Q e) := by
  constructor
  · rintro ⟨p, hpd, hpe⟩
    exact ⟨P.rename Q p, (cover_rename_iff P Q p d).mp hpd, (cover_rename_iff P Q p e).mp hpe⟩
  · rintro ⟨q, hqd, hqe⟩
    rcases P.rename_surjective Q q with ⟨p, rfl⟩
    exact ⟨p, (cover_rename_iff P Q p d).mpr hqd, (cover_rename_iff P Q p e).mpr hqe⟩

/-- Canonical local observations over `(immediate, shared)` depend only on the unlabeled system `D`
and are invariant under event renaming between presentations. -/
theorem observation_rename (P : Presentation D E) (Q : Presentation D F) (x : S) (e : E) :
    observation (immediate P) (shared P) x e =
      observation (immediate Q) (shared Q) x (P.rename Q e) := by
  have hview : ∀ d, (immediate P).view d = (immediate Q).view (P.rename Q d) :=
    signals_rename P Q (immediate P).view_signals (immediate Q).view_signals
  unfold observation
  rw [hview e]
  apply congrArg (Prod.mk ((immediate Q).view (P.rename Q e)))
  funext m
  apply propext
  constructor
  · rintro ⟨d, hde, hxd, rfl⟩
    exact ⟨P.rename Q d, (shared_rename_iff P Q d e).mp hde,
      (P.seen_rename_iff Q x d).mp hxd, (hview d).symm⟩
  · rintro ⟨f, hfe, hxf, rfl⟩
    rcases P.rename_surjective Q f with ⟨d, rfl⟩
    exact ⟨d, (shared_rename_iff P Q d e).mpr hfe,
      (P.seen_rename_iff Q x d).mpr hxf, hview d⟩

end Renaming

/-- Starting from unlabeled transition laws `laws : D.Laws` (with `H := laws.presentation`):
there is a finite causal basis `ys` for `(a, b, q, s)` such that:
1. A finite-signal local-feedback controller over `(immediate H, shared H)` following the explicit
   external target `disputed H q s` and exhibiting both `Turn` and `Race` exists iff `immediate H`
   separates `a` from `b` and `q` from `s`.
2. The maximal lasting gate `secure` (which does not require responsiveness) is likewise
   realizable with at most `ys.length + 1` signal values.
`Realized` bounds only the signal alphabet, not total stored history, learning, or event arrival;
`q` and `s` are geometrically interchangeable in the structural hypotheses, though swapping them changes the target meaning (`disputed H q s` vs. `disputed H s q`). -/
theorem from_changes {S : Type u} {D : System S} (laws : D.Laws) {a b q s : D.Event}
    (ex : Exclusive laws.presentation (EitherAct a b))
    (ne : a ≠ b)
    (o : OpenPair laws.presentation a b q s)
    (board : SharedInputs laws.presentation a b q s) :
    let H := laws.presentation
    ∃ ys, Basis H a b q s ys ∧
      (((∃ gate, Follows (immediate H) (shared H) a b (disputed H q s) gate ∧
           Realized (immediate H) (shared H) (fun d => ¬EitherAct a b d) gate (ys.length + 1) ∧
           ∃ x y v z i w t, Turn H gate a b q s x y v z ∧ Race H gate a b s y z i w t)
        ↔ (immediate H).view a ≠ (immediate H).view b ∧ (immediate H).view q ≠ (immediate H).view s)) ∧
      Realized (immediate H) (shared H) (fun d => ¬EitherAct a b d)
        (secure (immediate H) (shared H) (EitherAct a b) (wanted a b (disputed H q s)))
        (ys.length + 1) := by
  intro H
  rcases basis_exists H a b q s with ⟨ys, hys⟩
  refine ⟨ys, hys, ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨gate, run, _, _⟩
    exact (shared_choice_iff (immediate H) ex ne o board).mp ⟨gate, run⟩
  · intro hsep
    rcases (shared_choice_iff (immediate H) ex ne o board).mpr hsep with ⟨gate, run⟩
    rcases run.turn ex ne o with ⟨x, y, v, z, hturn⟩
    rcases run.race ex ne hturn with ⟨i, w, t, hrace⟩
    exact ⟨gate, run, realize_on_basis hys board run.1, x, y, v, z, i, w, t, hturn, hrace⟩
  · exact realize_on_basis hys board
      (secure_feedback (immediate H) (shared H) (EitherAct a b) (wanted a b (disputed H q s)))

end Intrinsic.Repair
