import ServiceNecessity
import ServiceSufficiency
import CorrectionPath

/-!
# ServiceCriterion: Necessary and Sufficient Coverage Criteria for Aftercare and Correction

Combines `ServiceNecessity`, `ServiceSufficiency`, and `CorrectionPath` into closed-form
characterizations of robust aftercare and joint local-feedback correction:
- `aftercare_iff`: a robust reading rule for `aftercare` exists iff `Coverage` holds for some
  commitment selection `pick`.
- `aftercare_unique_iff`: when at most one `good` action exists per state, `pick` is eliminated
  and `Coverage ... (fun _ _ => True)` is both necessary and sufficient.
- `joint_coverage_iff`: specializes `aftercare_unique_iff` to deterministic anonymous local
  feedback (`Snap I C`), characterizing `∃ gate, Joint I C act repair good fixed gate`.
- `corrected_coverage_iff`: replaces `Viable` in `corrected_iff` with `Coverage` under `Snap I C`.

Scope and limits:
- Assumes single-shot exclusivity for both `act` and `repair` with no extra waiting mechanism,
  disjointness `act d → ¬repair d`, and arbitrary independent per-`(x, e)` readings (`total`).
- Eliminating `pick` requires at most one `good` choice per state (`unique`).
- The extracted rules (`Acceptable` / local-feedback rules) are in general non-computable.
-/

set_option autoImplicit false

namespace Intrinsic.Repair

open Intrinsic.System

universe u

variable {S E O : Type u} {D : System S} {H : Presentation D E} {act repair : E → Prop}
  {good fixed : S → E → Prop} {R : S → E → O → Prop}

/-- A robust rule for `aftercare` under total uncertain readings `R` exists iff `Coverage` holds
for some commitment selection `pick`. -/
theorem aftercare_iff (ex : Exclusive H act) (once : Exclusive H repair)
    (sep : ∀ d, act d → ¬repair d) (total : ∀ x e, ∃ o, R x e o) :
    (∃ rule, Robust H (aftercare H act repair good fixed) R rule) ↔
      ∃ pick, Coverage H act repair good fixed pick R := by
  constructor
  · rintro ⟨rule, hrun⟩
    exact ⟨mayOpen (aftercare H act repair good fixed) R rule,
      hrun.coverage total ex once (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)⟩
  · rintro ⟨pick, hcov⟩
    exact ⟨Acceptable H act repair good fixed pick R, hcov.robust ex once sep⟩

/-- When each state admits at most one `good` action, a robust rule for `aftercare` exists iff
`Coverage` holds with `pick := fun _ _ => True`. -/
theorem aftercare_unique_iff (ex : Exclusive H act) (once : Exclusive H repair)
    (sep : ∀ d, act d → ¬repair d) (total : ∀ x e, ∃ o, R x e o)
    (unique : ∀ z d e, good z d → good z e → d = e) :
    (∃ rule, Robust H (aftercare H act repair good fixed) R rule) ↔
      Coverage H act repair good fixed (fun _ _ => True) R := by
  constructor
  · rintro ⟨rule, hrun⟩
    exact hrun.coverage_all total ex once unique
  · intro hcov
    exact ⟨Acceptable H act repair good fixed (fun _ _ => True) R, hcov.robust ex once sep⟩

/-- Deterministic reading relation pinning each `(x, d)` to its canonical local observation. -/
def Snap (I : Feed H) (C : E → E → Prop) (x : S) (d : E)
    (o : Report.{u} × (Report.{u} → Prop)) : Prop :=
  observation I C x d = o

/-- Existence of a `Joint` anonymous local-feedback controller for a unique-good `aftercare` task
coincides with `Coverage` under `Snap I C`. -/
theorem joint_coverage_iff (I : Feed H) (C : E → E → Prop)
    (ex : Exclusive H act) (once : Exclusive H repair)
    (sep : ∀ d, act d → ¬repair d)
    (unique : ∀ z d e, good z d → good z e → d = e) :
    (∃ gate, Joint I C act repair good fixed gate) ↔
      Coverage H act repair good fixed (fun _ _ => True) (Snap I C) := by
  have htotal : ∀ x e, ∃ o, Snap I C x e o := fun x e => ⟨observation I C x e, rfl⟩
  constructor
  · rintro ⟨gate, hjoint⟩
    rcases feedback_iff.mp hjoint.1 with ⟨rule, hrule⟩
    have hgate : gate = decideOn (aftercare H act repair good fixed) rule (observation I C) := by
      funext x e
      exact propext (hrule x e)
    refine (aftercare_unique_iff ex once sep htotal unique).mp ⟨rule, fun p hp => ?_⟩
    have hpeq : p = observation I C := by
      funext x e
      exact (hp x e).symm
    rw [hpeq, ← hgate]
    exact hjoint.2
  · intro hcov
    rcases (aftercare_unique_iff ex once sep htotal unique).mpr hcov with ⟨rule, hrob⟩
    exact ⟨decideOn (aftercare H act repair good fixed) rule (observation I C),
      feedback_iff.mpr ⟨rule, fun _ _ => Iff.rfl⟩,
      hrob (observation I C) (fun _ _ => rfl)⟩

variable {a b q s : E}

/-- Existence of a single `Joint` local-feedback controller exhibiting an end-to-end `Corrected`
path coincides with `Coverage` for `{a, b}` and `repair` under `Snap I C`. -/
theorem corrected_coverage_iff (I : Feed H) (C : E → E → Prop)
    (ex : Exclusive H (EitherAct a b)) (once : Exclusive H repair)
    (ne : a ≠ b) (o : OpenPair H a b q s)
    (separate : ∀ e, EitherAct a b e → ¬repair e)
    (clear : ∃ l, Both H a b l ∧ H.seen l q ∧ H.seen l s ∧ Unspent H repair l)
    (unpaid : ∀ l, Unspent H repair l → H.seen l b → H.seen l s → ¬fixed l b) :
    (∃ gate, Joint I C (EitherAct a b) repair (wanted a b (disputed H q s)) fixed gate ∧
      Corrected I C a b q s repair fixed gate) ↔
      Coverage H (EitherAct a b) repair (wanted a b (disputed H q s)) fixed
        (fun _ _ => True) (Snap I C) := by
  have hu : ∀ z d e, wanted a b (disputed H q s) z d → wanted a b (disputed H q s) z e → d = e :=
    fun _ _ _ hd he => wanted_unique hd he
  have hc := joint_coverage_iff (fixed := fixed) I C ex once separate hu
  constructor
  · rintro ⟨gate, hrun, _⟩
    exact hc.mp ⟨gate, hrun⟩
  · intro hcov
    rcases hc.mpr hcov with ⟨gate, hrun⟩
    exact ⟨gate, hrun, hrun.corrected ex ne o separate clear unpaid⟩

end Intrinsic.Repair
