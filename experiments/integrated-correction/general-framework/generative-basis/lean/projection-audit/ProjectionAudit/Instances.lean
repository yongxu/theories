import ProjectionAudit.TwoProjections
import ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture

/-!
# ProjectionAudit.Instances — Concrete `0`-Axiom Kernel Witnesses (`K1`, `K7`, `K2 + Firewall 2`)

Row `PRC3` (3 December 2026). Strictly `0`-axiom (`[]`), `Init`-only concrete non-vacuity witnesses
showing every theorem of `ProjectionAudit` acting on real mechanisms from the becoming kernel:

1. **`K1` Quotient Blindness & Widening (`k1_verbal_blindness_and_widening`):**
   A 2-coordinate state `(metricOk, reserveOk) : Bool × Bool` projected to the verbal summary
   `metricOk` ("指标达标即安全") with dropped coordinate `reserveOk`; proves `Situational`,
   constructively localizes the differing dropped coordinate (`Fin 1`), and proves widening heals it.
2. **`K7` Competing Clocks Genuine Structural Turn (`k7_competing_clocks_structural_turn`):**
   Calls `ConstructiveSynthesis.ReflectiveCapture.reflective_competing_clocks_iff` directly on two
   concrete `CompetingClocks` regimes (`fastClocks` vs `slowClocks`) sharing the same verbal maxim,
   certifying an `orderedThresholdTurn` at `τ_detect + τ_switch < deadline`.
3. **`K2` Concurrent Seam Leak (`k2_concurrent_seam_leak`) & Firewall-2 Turn Smuggling (`f2_value_smuggling_turn_witness`):**
   Exhibits a 2-step verbal chain ("单体安全 → 组合安全") whose verbal labels match while dropping
   the post-commit serial reread premise (`SeamLeak`), and a concrete `S1 → S3` value-smuggling turn
   refuted by `evaluative_turn_smuggling_refuted`.
-/

namespace ProjectionAudit.Instances

open Becoming.Kernel.Modal
open Becoming.Kernel.DissipativeOpen
open ConstructiveSynthesis.ReflectiveCapture

/-! ## 1. `K1` Quotient Blindness, Dropped-Coordinate Localization & Widening -/

/-- Two-coordinate state `(metricOk, reserveOk)` projected verbally to `metricOk` while dropping
the unread reserve coordinate `reserveOk`. -/
def k1Projection : VerbalProjection (Bool × Bool) Bool Bool where
  verbal s := s.1
  dropped s := s.2

/-- Full viability requires both the visible metric and the unread reserve coordinate. -/
def k1Viable (s : Bool × Bool) : Prop :=
  s.1 = true ∧ s.2 = true

theorem k1_lossless : LosslessPairing k1Projection := by
  intro ⟨m₁, r₁⟩ ⟨m₂, r₂⟩ hV hD
  exact Prod.ext hV hD

/-- **Concrete `K1` Witness (`k1_verbal_blindness_and_widening`, `0` axioms):**
Under verbal projection `metricOk`, `(true, true)` and `(true, false)` share the exact same verbal
report yet split `k1Viable`: situationality holds, verbal invariance fails, constructive coordinate
localization points to dropped coordinate `0` (`reserveOk`), and widening by `dropped` restores
an exact closed certificate. -/
theorem k1_verbal_blindness_and_widening :
    Situational k1Projection.verbal k1Viable ∧
    (¬ VerbalInvariant k1Projection.verbal k1Viable) ∧
    (∃ i : Fin 1, (fun (_ : Fin 1) (s : Bool × Bool) => s.2) i (true, true) ≠
                  (fun (_ : Fin 1) (s : Bool × Bool) => s.2) i (true, false)) ∧
    (¬ VerbalEq (fun s => (k1Projection.verbal s, k1Projection.dropped s)) (true, true) (true, false)) :=
  have hYes : k1Viable (true, true) := ⟨rfl, rfl⟩
  have hNo : ¬ k1Viable (true, false) := fun h => nomatch h.2
  have hSit : Situational k1Projection.verbal k1Viable := ⟨(true, true), (true, false), rfl, hYes, hNo⟩
  have hLoc := situational_localizes_dropped_coord
    (verbal := k1Projection.verbal)
    (coord := fun (_ : Fin 1) (s : Bool × Bool) => s.2)
    (decEq := fun a b => decEq a b)
    (fun ⟨_, _⟩ ⟨_, _⟩ hV hC => Prod.ext hV (hC ⟨0, Nat.zero_lt_one⟩))
    (x₁ := (true, true)) (x₂ := (true, false)) rfl hYes hNo
  have hWide := widening_by_dropped_restores_exactness
    k1Projection k1_lossless (x₁ := (true, true)) (x₂ := (true, false)) rfl hYes hNo
  ⟨hSit, situational_not_verbalInvariant hSit, hLoc, hWide.2.2.2.1⟩

/-! ## 2. `K7` Competing Clocks Genuine Structural Turn -/

/-- Fast regime: `τ_detect + τ_switch = 2 < 5 = deadline`. -/
def k7FastClocks : CompetingClocks where
  τ_detect := 1
  τ_switch := 1
  τ_deplete := 5
  τ_lockout := 5
  τ_self_blind := 5

/-- Slow regime: `τ_detect + τ_switch = 6 ≥ 5 = deadline`. -/
def k7SlowClocks : CompetingClocks where
  τ_detect := 3
  τ_switch := 3
  τ_deplete := 5
  τ_lockout := 5
  τ_self_blind := 5

/-- Shared deadline-free verbal maxim ("及时察转可脱锁") collapses clock parameters to `Unit`. -/
def k7VerbalMaxim (_ : CompetingClocks) : Unit := ()

/-- Target dynamic property: existence of a nominally sound causal escape policy. -/
def k7Escapes (C : CompetingClocks) : Prop :=
  ∃ π : CausalPolicy, EscapesEveryDisturbance C π

/-- **Concrete `K7` Structural Turn Witness (`k7_competing_clocks_structural_turn`, `0` axioms):**
Calls `ConstructiveSynthesis.ReflectiveCapture.reflective_competing_clocks_iff` directly to certify
that `k7FastClocks` and `k7SlowClocks` share the exact same verbal maxim while crossing the
`natOrderedScale` threshold `θ = 4` on `τ_detect + τ_switch`, inducing a genuine `StructuralTurn`
and refuting verbal invariance. -/
theorem k7_competing_clocks_structural_turn :
    StructuralTurn k7VerbalMaxim
      (fun C => natOrderedScale.le (C.τ_detect + C.τ_switch) 4)
      k7Escapes ∧
    (¬ VerbalInvariant k7VerbalMaxim k7Escapes) :=
  have hFast : k7Escapes k7FastClocks :=
    (reflective_competing_clocks_iff k7FastClocks).mpr (by decide)
  have hSlow : ¬ k7Escapes k7SlowClocks := fun h =>
    have hLt : k7SlowClocks.τ_detect + k7SlowClocks.τ_switch <
        min k7SlowClocks.τ_deplete (min k7SlowClocks.τ_lockout k7SlowClocks.τ_self_blind) :=
      (reflective_competing_clocks_iff k7SlowClocks).mp h
    (by decide : ¬ (3 + 3 < min 5 (min 5 5))) hLt
  have hTurn : StructuralTurn k7VerbalMaxim
      (fun C => natOrderedScale.le (C.τ_detect + C.τ_switch) 4) k7Escapes :=
    orderedThresholdTurn natOrderedScale k7VerbalMaxim
      (fun C => C.τ_detect + C.τ_switch) 4 k7Escapes
      (x₁ := k7FastClocks) (x₂ := k7SlowClocks)
      rfl (by decide : 1 + 1 ≤ 4) (by decide : ¬ (3 + 3 ≤ 4)) hFast hSlow
  ⟨hTurn, (structuralTurn_implies_situational hTurn).2⟩

/-! ## 3. `K2` Concurrent Seam Leak & Firewall-2 Value-Smuggling Turn -/

/-- State of two concurrent actors sharing a single reserve with an optional post-commit serial
reread flag `(actorASafe, actorBSafe, serialReread)`. -/
def k2StepLocalSafe : ReasoningStep (Bool × Bool × Bool) where
  pre s := s.1 = true ∧ s.2.1 = true
  post s := s.1 = true ∧ s.2.1 = true
  sound _ h := h

/-- Compositional safety step additionally requires `serialReread = true` (dropped from the verbal
slogan "each component is safe, therefore their concurrent composition is safe"). -/
def k2StepCompositeSafe : ReasoningStep (Bool × Bool × Bool) where
  pre s := s.1 = true ∧ s.2.1 = true ∧ s.2.2 = true
  post s := s.1 = true ∧ s.2.1 = true ∧ s.2.2 = true
  sound _ h := h

/-- **Concrete `K2` Seam Leak Witness (`k2_concurrent_seam_leak`, `0` axioms):**
Even though both steps are individually sound and match on the verbal summary `"parts_safe"`,
the stale-snapshot state `(true, true, false)` witnesses `SeamLeak`, refuting end-to-end
composition and exhibiting the exact `SeamDeficit`. -/
theorem k2_concurrent_seam_leak :
    ("parts_safe" = "parts_safe") ∧
    (¬ SeamAligned k2StepLocalSafe k2StepCompositeSafe) ∧
    (¬ ∀ s, k2StepLocalSafe.pre s → k2StepCompositeSafe.post s) ∧
    (∃ s, SeamDeficit k2StepLocalSafe k2StepCompositeSafe s) :=
  have hLeak : SeamLeak k2StepLocalSafe k2StepCompositeSafe :=
    ⟨(true, true, false), ⟨rfl, rfl⟩, ⟨rfl, rfl⟩,
     (fun h => nomatch h.2.2), (fun h => nomatch h.2.2)⟩
  seamLeak_compatible_with_verbal_match
    (s₁ := k2StepLocalSafe) (s₂ := k2StepCompositeSafe) rfl hLeak

/-- **Concrete Firewall-2 Turn-Smuggling Witness (`f2_value_smuggling_turn_witness`, `0` axioms):**
A dynamic stability law `fun d _ => d = true` is `ParamIndep` of the evaluative orientation `v : Bool`,
so any verbal turn concluding an orientation-dependent target `fun _ v => v = true` from the
dynamic law alone is refuted by the rival orientation `v₀ = false`. -/
theorem f2_value_smuggling_turn_witness :
    ((fun (d : Bool) (_ : Bool) => d = true) true false ∧ ¬ (false = true)) ∧
    ¬ (∀ d v : Bool, (fun (d : Bool) (_ : Bool) => d = true) d v → v = true) :=
  evaluative_turn_smuggling_refuted
    (law := fun (d : Bool) (_ : Bool) => d = true)
    (Target := fun (_ : Bool) (v : Bool) => v = true)
    (paramIndep_of_dynamics (fun d : Bool => d = true))
    (d := true) (v := true) (v₀ := false)
    rfl (fun h => nomatch h)

end ProjectionAudit.Instances
