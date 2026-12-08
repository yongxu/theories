/-
Cognitive-Generative Grammar (CGG) — Priority #1: Deep Parametric Unity & Algebraic Fibers.
Init-only, 0 axioms ([]).
-/
import DaoliGrammar.Metatheory
import DaoliGrammar.Substrate
import DaoliGrammar.Alignment.Core

set_option genInjectivity false

namespace CognitiveGrammar

universe u v w z

/-! ## 1. Universal `ValueBase` Substrate (Aliases onto `CognitiveSubstrate.ValueBase`) -/

/-- Minimal preordered unital monotone combining substrate (`0` axioms). -/
abbrev ValueBase (V : Type u) := CognitiveSubstrate.ValueBase V

abbrev ValueBase.le_of_eq {V : Type u} (M : ValueBase V) {a b : V} (h : a = b) : M.le a b :=
  CognitiveSubstrate.ValueBase.le_of_eq M h

abbrev Idempotent {V : Type u} (M : ValueBase V) : Prop := CognitiveSubstrate.Idempotent M

abbrev RightCancellative {V : Type u} (M : ValueBase V) : Prop :=
  CognitiveSubstrate.RightCancellative M

abbrev Interchange {V : Type u} (M : ValueBase V) : Prop :=
  CognitiveSubstrate.Interchange M

abbrev Associative {V : Type u} (M : ValueBase V) : Prop := CognitiveSubstrate.Associative M

abbrev Commutative {V : Type u} (M : ValueBase V) : Prop := CognitiveSubstrate.Commutative M

abbrev TotalOrder {V : Type u} (M : ValueBase V) : Prop := CognitiveSubstrate.TotalOrder M

/-! ## 2. Core `ValueBase` Fibers (Aliases onto `CognitiveSubstrate`) -/

abbrev boolAndBase : ValueBase Bool := CognitiveSubstrate.boolAndBase

abbrev natAddBase : ValueBase Nat := CognitiveSubstrate.natAddBase

abbrev natMaxBase : ValueBase Nat := CognitiveSubstrate.natMaxBase

abbrev prodBase {V₁ : Type u} {V₂ : Type v} (M₁ : ValueBase V₁) (M₂ : ValueBase V₂) :
    ValueBase (V₁ × V₂) :=
  CognitiveSubstrate.prodBase M₁ M₂

/-! ## 3. New Fiber 1 (`CB1–4` Complexity): `WorkDepthFiber` (Additive Work × Max Depth) -/

/-- Complexity / computational resource point `(work, depth)` for `CB1–4`. -/
structure WorkDepthPoint where
  work : Nat
  depth : Nat

/-- `WorkDepthFiber`: additive sequential work × parallel max circuit depth (`0` axioms). -/
def WorkDepthFiber : ValueBase WorkDepthPoint where
  zero := ⟨0, 0⟩
  add a b := ⟨a.work + b.work, natMax a.depth b.depth⟩
  le a b := a.work ≤ b.work ∧ a.depth ≤ b.depth
  le_refl _ := ⟨Nat.le_refl _, Nat.le_refl _⟩
  le_trans h1 h2 := ⟨Nat.le_trans h1.1 h2.1, Nat.le_trans h1.2 h2.2⟩
  zero_add a := by
    cases a
    exact congr (congrArg WorkDepthPoint.mk (Nat.zero_add _)) (CognitiveSubstrate.nmax_zero_left _)
  add_zero a := by
    cases a
    exact congr (congrArg WorkDepthPoint.mk (Nat.add_zero _)) (CognitiveSubstrate.nmax_zero_right _)
  add_le_add h1 h2 :=
    ⟨Nat.add_le_add h1.1 h2.1,
     CognitiveSubstrate.nmax_le_of (Nat.le_trans h1.2 (CognitiveSubstrate.nmax_le_left _ _))
       (Nat.le_trans h2.2 (CognitiveSubstrate.nmax_le_right _ _))⟩

theorem workDepthFiber_valid :
    Associative WorkDepthFiber ∧ Commutative WorkDepthFiber ∧ Interchange WorkDepthFiber := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b c
    cases a; cases b; cases c
    dsimp [WorkDepthFiber]
    exact congr (congrArg WorkDepthPoint.mk (Nat.add_assoc _ _ _)) (CognitiveSubstrate.nmax_assoc _ _ _)
  · intro a b
    cases a; cases b
    dsimp [WorkDepthFiber]
    exact congr (congrArg WorkDepthPoint.mk (Nat.add_comm _ _)) (CognitiveSubstrate.nmax_comm _ _)
  · rintro ⟨wa, da⟩ ⟨wb, db⟩ ⟨wc, dc⟩ ⟨wd, dd⟩
    dsimp [WorkDepthFiber]
    refine congr (congrArg WorkDepthPoint.mk (Nat.add_add_add_comm wa wb wc wd)) ?_
    rw [CognitiveSubstrate.nmax_assoc da db (natMax dc dd), ← CognitiveSubstrate.nmax_assoc db dc dd,
        CognitiveSubstrate.nmax_comm db dc, CognitiveSubstrate.nmax_assoc dc db dd,
        ← CognitiveSubstrate.nmax_assoc da dc (natMax db dd)]

theorem workDepthFiber_not_idempotent : ¬ Idempotent WorkDepthFiber := by
  intro hIdem
  have h1 : (WorkDepthFiber.add ⟨1, 1⟩ ⟨1, 1⟩).work = (⟨1, 1⟩ : WorkDepthPoint).work :=
    congrArg WorkDepthPoint.work (hIdem ⟨1, 1⟩)
  exact Nat.noConfusion (Nat.succ.inj h1)

theorem workDepthFiber_not_total : ¬ TotalOrder WorkDepthFiber := by
  intro hTot
  cases hTot ⟨1, 2⟩ ⟨2, 1⟩ with
  | inl h => exact Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ h.2)
  | inr h => exact Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ h.1)

/-! ## 5. New Fiber 2 (`CFP4–6` Continuum Geometry): `QuasiMetricFiber` & `IsScaleDPI` -/

/-- Directed quasi-pseudometric fiber over any `ValueBase V` (asymmetry permitted). -/
abbrev QuasiMetricFiber {V : Type u} (M : ValueBase V) (S : Type v) :=
  Becoming.Kernel.Enriched.QuasiDist M S

/-- Non-expansive Data Processing Inequality (`coeff ≤ 1`) grounded onto `Becoming.Kernel.Enriched.IsScaleDPI`. -/
abbrev IsScaleDPI {V : Type u} {M : ValueBase V} {S : Type v} {T : Type w}
    (dS : QuasiMetricFiber M S) (dT : QuasiMetricFiber M T) (f : S → T) : Prop :=
  Becoming.Kernel.Enriched.IsScaleDPI dS dT f

theorem quasiMetric_dpi_id {V : Type u} {M : ValueBase V} {S : Type v}
    (dS : QuasiMetricFiber M S) :
    IsScaleDPI dS dS (fun x => x) :=
  Becoming.Kernel.Enriched.dpi_scale_id dS

theorem quasiMetric_dpi_comp {V : Type u} {M : ValueBase V}
    {S : Type v} {T : Type w} {W : Type z}
    {dS : QuasiMetricFiber M S} {dT : QuasiMetricFiber M T} {dW : QuasiMetricFiber M W}
    {g : T → W} {f : S → T}
    (hg : IsScaleDPI dT dW g) (hf : IsScaleDPI dS dT f) :
    IsScaleDPI dS dW (fun x => g (f x)) :=
  Becoming.Kernel.Enriched.dpi_scale_comp hg hf

/-- Pointwise evaluation quasi-metric lifted from `OrderTower n α` to `OrderTower (n + 1) α`. -/
def liftQuasiMetric {V : Type u} {M : ValueBase V} {n : Nat} {α : Type v}
    (dN : QuasiMetricFiber M (OrderTower n α)) (x₀ : OrderTower n α) :
    QuasiMetricFiber M (OrderTower (n + 1) α) where
  d obj₁ obj₂ := dN.d (unfoldStep obj₁ x₀) (unfoldStep obj₂ x₀)
  refl obj := dN.refl (unfoldStep obj x₀)
  tri obj₁ obj₂ obj₃ := dN.tri (unfoldStep obj₁ x₀) (unfoldStep obj₂ x₀) (unfoldStep obj₃ x₀)

/-- Higher-order lifting of an endomap on `OrderTower n α` to `OrderTower (n + 1) α`. -/
def liftEndo {n : Nat} {α : Type v} (f : OrderTower n α → OrderTower n α) :
    OrderTower (n + 1) α → OrderTower (n + 1) α :=
  fun obj => liftStep (fun x => f (unfoldStep obj x))

/-- Higher-order lifting along `OrderTower` preserves non-expansion (`IsScaleDPI`). -/
theorem orderTower_preserves_dpi {V : Type u} {M : ValueBase V} {n : Nat} {α : Type v}
    (dN : QuasiMetricFiber M (OrderTower n α))
    {f : OrderTower n α → OrderTower n α}
    (hf : IsScaleDPI dN dN f) (x₀ : OrderTower n α) :
    IsScaleDPI (liftQuasiMetric dN x₀) (liftQuasiMetric dN x₀) (liftEndo f) :=
  fun obj₁ obj₂ => hf (unfoldStep obj₁ x₀) (unfoldStep obj₂ x₀)

/-- Evaluation (`unfoldStep · x₀`) itself satisfies `IsScaleDPI` from the lifted tower. -/
theorem orderTower_unfold_dpi {V : Type u} {M : ValueBase V} {n : Nat} {α : Type v}
    (dN : QuasiMetricFiber M (OrderTower n α)) (x₀ : OrderTower n α) :
    IsScaleDPI (liftQuasiMetric dN x₀) dN (fun obj => unfoldStep obj x₀) :=
  fun obj₁ obj₂ => M.le_refl (dN.d (unfoldStep obj₁ x₀) (unfoldStep obj₂ x₀))

/-! ## 6. Bridges from `CGG1` (`LossTag`, `Stratum`, `OrderTower`) & `CGG3` (`ProjectionStage`) onto `ValueBase` -/

theorem lossTag_le_trans {a b c : LossTag}
    (h1 : LossTag.le a b = true) (h2 : LossTag.le b c = true) :
    LossTag.le a c = true := by
  cases a <;> cases b <;> cases c <;>
    first | rfl | exact h2 | cases h1 | cases h2 | exact CognitiveSubstrate.natLe_trans h2 h1

theorem lossTag_join_mono {a b c d : LossTag}
    (hab : LossTag.le a b = true) (hcd : LossTag.le c d = true) :
    LossTag.le (LossTag.join a c) (LossTag.join b d) = true := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    first | rfl | exact hab | exact hcd | cases hab | cases hcd
          | exact CognitiveSubstrate.natLe_trans (CognitiveSubstrate.natLe_min_right _ _) hcd
          | exact CognitiveSubstrate.natLe_trans (CognitiveSubstrate.natLe_min_left _ _) hab
          | exact CognitiveSubstrate.natMin_mono hab hcd

/-- Bridge `CGG1`'s `LossTag` onto `ValueBase LossTag` (`0` axioms). -/
def lossTagBase : ValueBase LossTag where
  zero := .exact
  add := LossTag.join
  le a b := LossTag.le a b = true
  le_refl := lossTag_le_refl
  le_trans := lossTag_le_trans
  zero_add _ := rfl
  add_zero a := by cases a <;> rfl
  add_le_add := lossTag_join_mono

private theorem stratum_join_mono {a b c d : Stratum}
    (hab : Stratum.le a b = true) (hcd : Stratum.le c d = true) :
    Stratum.le (Stratum.join a c) (Stratum.join b d) = true := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    first | rfl | exact Bool.noConfusion hab | exact Bool.noConfusion hcd

/-- Bridge `CGG1`'s `Stratum` onto `ValueBase Stratum` (`0` axioms). -/
def stratumBase : ValueBase Stratum where
  zero := .s1
  add := Stratum.join
  le a b := Stratum.le a b = true
  le_refl := stratum_le_refl
  le_trans := stratum_le_trans
  zero_add _ := rfl
  add_zero a := by cases a <;> rfl
  add_le_add := stratum_join_mono

/-- Unified 5-stage projection taxonomy aliased onto `CognitiveGrammarAlignment.ProjectionStage`. -/
abbrev ProjectionStage := CognitiveGrammarAlignment.ProjectionStage

def projectionStageJoin (a b : ProjectionStage) : ProjectionStage :=
  match natLe a.rank b.rank with
  | true => b
  | false => a

def projectionStageToLossTag : ProjectionStage → LossTag
  | .coordinate => .exact
  | .subsystem => .coarsened
  | .decoherence => .coarsened
  | .conditioning => .coarsened
  | .macroSummary => .coarsened

private theorem projectionStage_join_mono {a b c d : ProjectionStage}
    (hab : a.rank ≤ b.rank) (hcd : c.rank ≤ d.rank) :
    (projectionStageJoin a c).rank ≤ (projectionStageJoin b d).rank := by
  unfold projectionStageJoin
  cases hac : natLe a.rank c.rank <;> cases hbd : natLe b.rank d.rank <;> dsimp only
  · exact hab
  · exact Nat.le_trans hab ((CognitiveSubstrate.natLe_true_iff_le b.rank d.rank).mp hbd)
  · exact Nat.le_trans hcd (CognitiveSubstrate.natLe_false_le b.rank d.rank hbd)
  · exact hcd

/-- Bridge `CGG3`'s 5-stage `ProjectionStage` onto `ValueBase ProjectionStage` (`0` axioms). -/
def projectionStageBase : ValueBase ProjectionStage where
  zero := .coordinate
  add := projectionStageJoin
  le a b := a.rank ≤ b.rank
  le_refl _ := Nat.le_refl _
  le_trans := fun h1 h2 => Nat.le_trans h1 h2
  zero_add a := by cases a <;> rfl
  add_zero a := by cases a <;> rfl
  add_le_add := projectionStage_join_mono

theorem projectionStage_toLossTag_mono {a b : ProjectionStage} (h : projectionStageBase.le a b) :
    lossTagBase.le (projectionStageToLossTag a) (projectionStageToLossTag b) := by
  cases a <;> cases b <;> first | rfl | exact absurd h (Nat.not_succ_le_zero _)

/-! ## 7. Parametric Coarsening Blindness & Stage-1 Unitary vs. Lossy Stages -/

/-- A `V`-valued observable factors through quotient/summary `π`. -/
def VFactorsThrough {X : Type u} {S : Type v} {V : Type w}
    (π : X → S) (obs : X → V) : Prop :=
  ∃ qobs : S → V, ∀ x, obs x = qobs (π x)

/-- Any `V`-valued observable factoring through `π` cannot separate merged micro-states. -/
theorem parametric_coarsening_blindness {X : Type u} {S : Type v} {V : Type w}
    (M : ValueBase V) (π : X → S) (obs : X → V)
    (hfac : VFactorsThrough π obs) {x y : X} (hmerge : π x = π y) :
    obs x = obs y ∧ M.le (obs x) (obs y) ∧ M.le (obs y) (obs x) := by
  rcases hfac with ⟨qobs, hq⟩
  have hEq : obs x = obs y := by
    rw [hq x, hq y, hmerge]
  exact ⟨hEq, M.le_of_eq hEq, M.le_of_eq hEq.symm⟩

/-- Stage-1 coordinate unitary / lossless bijection aliased onto `CognitiveGrammarAlignment.Stage1Bijection`. -/
abbrev Stage1Unitary (X : Type u) (Y : Type v) :=
  CognitiveGrammarAlignment.Stage1Bijection X Y

/-- Stage-1 lossless unitary bijections preserve reachability in both directions. -/
theorem stage1_unitary_preserves_reach {X : Type u} {Y : Type v}
    (b : Stage1Unitary X Y) {relX : Rel X} {relY : Rel Y}
    (hConj : ∀ x₁ x₂, relX x₁ x₂ ↔ relY (b.fwd x₁) (b.fwd x₂))
    (x₁ x₂ : X) :
    Reach relX x₁ x₂ ↔ Reach relY (b.fwd x₁) (b.fwd x₂) :=
  CognitiveGrammarAlignment.stage1_bijection_preserves_reach b hConj x₁ x₂

/-- Lossy projection stage (`stage.isLosslessBase = false`) with section witnessing its quotient. -/
structure LossyStageProj (X : Type u) (S : Type v) where
  stage : ProjectionStage
  notLossless : stage.isLosslessBase = false
  proj : X → S

/-- At any lossy stage (`subsystem`, `decoherence`, `conditioning`, `macroSummary`),
a `V`-valued observable factors through the stage projection iff it is fiber-constant. -/
theorem lossy_stage_requires_fiber_constancy {X : Type u} {S : Type v} {V : Type w}
    (p : LossyStageProj X S) (sec : S → X) (hsec : HasSection p.proj sec)
    (obs : X → V) :
    VFactorsThrough p.proj obs ↔ (∀ x y, p.proj x = p.proj y → obs x = obs y) := by
  constructor
  · rintro ⟨qobs, hq⟩ x y hmerge
    rw [hq x, hq y, hmerge]
  · intro hconst
    refine ⟨fun s => obs (sec s), fun x => ?_⟩
    exact hconst x (sec (p.proj x)) (hsec x).symm

end CognitiveGrammar
