import Becoming.Kernel.Modal
import Becoming.FinitePrefixFirewall
import TransitionGluingSplit.GluingSplit
import TransitionGluingSplit.IrreversibleMonoid
import TransitionGluingSplit.UnattainedOptimum
import TransitionGluingSplit.AntisymmetricProbe

/-!
# TransitionGluingSplit — Root Barrel & Dual Non-Entailment Boundaries (`验 ⊭` / `独 ⊭`, `L1-discrete`, `0` axioms)

AI-written (Row `TGS1`, 9 December 2026). Pure `0`-axiom, `Init`-only root package (`layer: L1-discrete`, `role: living-lens`) unifying four open-system mother-structure modules:
- `TransitionGluingSplit.GluingSplit` (`交胶裂`): state-bijective open systems with incompatible
  local transition gluing, blinding state-level readouts (`Becoming.Kernel.Modal.FiberSplit`)
  while flipping `Becoming.Kernel.Modal.Gfp` viability and forcing strictly positive seam debt
  (`Becoming.Kernel.DissipativeOpen`).
- `TransitionGluingSplit.IrreversibleMonoid` (`实身无逆 / 扩容掩障`): commutative defect monoid
  irreversibility vs. reversible group slice, and stabilization-extension masking leaving embodied
  obstructions intact.
- `TransitionGluingSplit.UnattainedOptimum` (`闭限无极 / 余量必存`): explicit non-negative defect
  decompositions, unattained zero-defect optimum over closed finite realizations, and squeeze
  pinch-off headroom breaches.
- `TransitionGluingSplit.AntisymmetricProbe` (`反偶破盲 / 维障绕墙`): paired opposite-orientation
  probes separating non-commutative transition gluing beyond abelian/linear readouts, coarse
  rigidity vs. local sensitivity (`Becoming.Kernel.Enriched.QuasiDist`), and the combinatorial
  codimension barrier (`codim ≤ 1` vs. `codim ≥ 3`, `Becoming.Kernel.FiniteCounting`).

Root boundary enforcements:
- **`验 ⊭` (`gluing_finite_prefix_non_certification`):** via `Becoming.FinitePrefixFirewall`, no sound
  finite-prefix monitor or `Agree`-closed certificate can certify tail/gluing viability from
  prefix/state-profile agreement alone.
- **`独 ⊭` (`gluing_external_stance_unentailed`):** via `Becoming.Kernel.Modal.ParamIndep.cannot_entail`,
  no dynamical gluing, defect, or rigidity law entails an external normative stance.

What is not proved (`AGENTS.md` Rule 2): whether empirical physical, biological, or learned
systems satisfy these premises, eternal safety from finite logs, or normative prescriptions
from dynamics.
-/

namespace TransitionGluingSplit

open Becoming
open Becoming.FinitePrefixFirewall
open Becoming.Kernel.Modal
open Becoming.Kernel.DissipativeOpen
open TransitionGluingSplit.GluingSplit

universe u v w z q

/-! ## 1. `验 ⊭` — Finite-Prefix & Indistinguishability Non-Certification (`Becoming.FinitePrefixFirewall`) -/

/-- **`验 ⊭` (`gluing_finite_prefix_non_certification`):**
Enforces `Becoming.FinitePrefixFirewall` directly:
1. Any sound finite-prefix Boolean refuter `refutes : Q → Bool` must pass `tBad` whenever
   `tGood` and `tBad` share `prefixOf T` and `TailProp tGood`;
2. Any `Agree`-closed certificate `cert : U → Prop` across an agreeing split pair `(u₁, u₂)`
   cannot be both sound and complete for `TailProp`. -/
theorem gluing_finite_prefix_non_certification {Tr : Type u} {Q : Type v} {U : Type w}
    (prefixOf : Nat → Tr → Q) (T : Nat) {TailPropTr : Tr → Prop}
    {tGood tBad : Tr} (hPrefixEq : prefixOf T tGood = prefixOf T tBad)
    (hYesTr : TailPropTr tGood)
    (refutes : Q → Bool) (hSoundTr : ∀ t, TailPropTr t → refutes (prefixOf T t) = false)
    {Agree : U → U → Prop} {TailPropU : U → Prop} {u₁ u₂ : U}
    (hAgree : Agree u₁ u₂) (hYesU : TailPropU u₁) (hNoU : ¬ TailPropU u₂)
    (cert : U → Prop) (hClosed : Closed Agree cert) :
    refutes (prefixOf T tBad) = false ∧
    ((∀ u, cert u → TailPropU u) → ¬ cert u₁) ∧
    ((∀ u, TailPropU u → cert u) → cert u₂) ∧
    ¬ ((∀ u, TailPropU u → cert u) ∧ (∀ u, cert u → TailPropU u)) := by
  have hMon := sound_prefix_monitor_passes_bad prefixOf T hPrefixEq hYesTr refutes hSoundTr
  have hClf := agree_refutes_exact_classifier hAgree hYesU hNoU cert hClosed
  exact ⟨hMon, hClf⟩

/-- Concrete instantiation of `验 ⊭` on the `ChartState` 2-chart witness (`fin4CompatibleSys`
vs. `fin4ObstructedSys`): no `stateLevelProfile`-closed monitor or prefix-factored classifier
can be both sound and complete for `GluedViable`. -/
theorem fin4_finite_prefix_non_certification_witness
    (cert : GluedOpenSystem.{0, 0, 0, 0, 0} Nat natOrderedScale Bool → Prop)
    (hClosed : Closed (fun A B => stateLevelProfile A = stateLevelProfile B) cert) :
    ¬ ((∀ S, GluedViable S → cert S) ∧ (∀ S, cert S → GluedViable S)) :=
  have hW := fin4_gluing_split_witness
  (agree_refutes_exact_classifier (Agree := fun A B => stateLevelProfile A = stateLevelProfile B)
    (TailProp := GluedViable) (u₁ := fin4CompatibleSys) (u₂ := fin4ObstructedSys)
    rfl hW.2.2.1 hW.2.2.2 cert hClosed).2.2

/-! ## 2. `独 ⊭` — External Stance Independence (`ParamIndep.cannot_entail`) -/

/-- Normative orientation standing strictly outside the dynamical gluing package. -/
inductive ExternalStance where
  | towardOpenGluing
  | againstOpenGluing

/-- **`独 ⊭` (`gluing_external_stance_unentailed`):**
Enforces `Becoming.Kernel.Modal.ParamIndep.cannot_entail` directly: any dynamical law
`dynLaw : D → Prop` is `ParamIndep` of `ExternalStance`, so whenever `dynLaw d` holds and some
stance `v₀` violates `Target`, NO inference can entail `Target` from `dynLaw`. -/
theorem gluing_external_stance_unentailed {D : Type u} (dynLaw : D → Prop)
    {Target : ExternalStance → Prop} {d : D} (hDyn : dynLaw d)
    {v₀ : ExternalStance} (hFails : ¬ Target v₀) :
    ¬ (∀ d' (v' : ExternalStance), dynLaw d' → Target v') :=
  (paramIndep_of_dynamics (V := ExternalStance) dynLaw).cannot_entail (v := v₀) hDyn hFails

/-- Concrete instantiation of `独 ⊭` on `fin4CompatibleSys`: even full `GluingCompatible`
viability on `fin4CompatibleSys` cannot entail `st = ExternalStance.towardOpenGluing`. -/
theorem fin4_stance_openness_witness :
    ¬ (∀ (S : GluedOpenSystem.{0, 0, 0, 0, 0} Nat natOrderedScale Bool) (st : ExternalStance),
      GluingCompatible S → st = ExternalStance.towardOpenGluing) :=
  gluing_external_stance_unentailed (GluingCompatible (V := Nat) (M := natOrderedScale) (I := Bool))
    (d := fin4CompatibleSys)
    { localNeutral := fun _ _ _ => Nat.le_refl 0
      zeroSeamDebt := fun _ _ _ => rfl
      sublevelWithinGuard := fun _ h => h
      baseInSublevel := Nat.zero_le 1 }
    (v₀ := ExternalStance.againstOpenGluing)
    (fun h => nomatch h)

end TransitionGluingSplit
