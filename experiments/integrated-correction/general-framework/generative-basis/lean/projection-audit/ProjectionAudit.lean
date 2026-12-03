import ProjectionAudit.Core
import ProjectionAudit.SeamAndTurn
import ProjectionAudit.TwoProjections
import ProjectionAudit.Instances

/-!
# ProjectionAudit — `0`-Axiom Lean 4 Formalization of Projection Loss, Turn Seams & Situationality

Row `PRC3` (3 December 2026). Strictly `0`-axiom (`[]`), `Init`-only package built directly atop
`Becoming.Kernel.{Modal,Enriched,Diagonal,DissipativeOpen}`, `Becoming.FinitePrefixFirewall`, and
`ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture`:

* `ProjectionAudit.Core`: `VerbalProjection`, `Situational`, `VerbalInvariant`,
  `verbalInvariant_iff_closed`, `situational_refutes_verbal_cert`, constructive dropped-coordinate
  localization (`situational_localizes_dropped_coord`), widening restoration, and premise ablation
  (`benign_drop_preserves_verbalInvariant`, `ablation_split_certifies_situational`).
* `ProjectionAudit.SeamAndTurn`: `ReasoningStep`, `ChainAligned`, `chain_sound`,
  `seamLeak_refutes_composition`, `StructuralTurn`, `unscoped_contradictory_turn_refuted`, and
  `orderedThresholdTurn`.
* `ProjectionAudit.TwoProjections`: `two_projection_attribution_dichotomy` (`Ker(π_lang)` vs
  `Ker(π_model)` Firewall 1), `model_fiber_split_refutes_every_verbal_refinement`,
  `finite_audit_never_certifies_global_invariance`, `verbal_catalog_diagonal_unsaid`, Type II
  crossed-context situationality, and Type III Firewall-2 turn smuggling refutation.
* `ProjectionAudit.Instances`: Concrete `0`-axiom kernel witnesses on `K1`, `K7`, `K2` seam leak,
  and Firewall 2 turn smuggling.
-/

namespace ProjectionAudit

/-- Master summary theorem joining all four concrete `0`-axiom witnesses (`K1` blindness & widening,
`K7` competing-clocks structural turn, `K2` concurrent seam leak, and Firewall-2 smuggling). -/
theorem projection_audit_master_witnesses :
    (Situational Instances.k1Projection.verbal Instances.k1Viable ∧
      ¬ VerbalInvariant Instances.k1Projection.verbal Instances.k1Viable) ∧
    (StructuralTurn Instances.k7VerbalMaxim
      (fun C => Becoming.Kernel.DissipativeOpen.natOrderedScale.le (C.τ_detect + C.τ_switch) 4)
      Instances.k7Escapes ∧
      ¬ VerbalInvariant Instances.k7VerbalMaxim Instances.k7Escapes) ∧
    (¬ SeamAligned Instances.k2StepLocalSafe Instances.k2StepCompositeSafe ∧
      ¬ ∀ s, Instances.k2StepLocalSafe.pre s → Instances.k2StepCompositeSafe.post s) ∧
    (¬ ∀ d v : Bool, (fun (d : Bool) (_ : Bool) => d = true) d v → v = true) :=
  ⟨⟨Instances.k1_verbal_blindness_and_widening.1, Instances.k1_verbal_blindness_and_widening.2.1⟩,
   Instances.k7_competing_clocks_structural_turn,
   ⟨Instances.k2_concurrent_seam_leak.2.1, Instances.k2_concurrent_seam_leak.2.2.1⟩,
   Instances.f2_value_smuggling_turn_witness.2⟩

end ProjectionAudit
