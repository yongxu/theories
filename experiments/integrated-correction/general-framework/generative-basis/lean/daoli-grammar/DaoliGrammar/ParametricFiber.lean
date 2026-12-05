/-
Cognitive-Generative Grammar (CGG) — Priority #1: Deep Parametric Unity & Algebraic Fibers.
Init-only, 0 axioms ([]).
-/
import DaoliGrammar.Metatheory
import DaoliGrammar.Substrate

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

/-! ## 2. Elementary `Nat` Order / `natMax` / `natMin` Helpers (Aliases onto `CognitiveSubstrate`) -/

abbrev natLe_true_iff_le : ∀ (m n : Nat), natLe m n = true ↔ m ≤ n :=
  CognitiveSubstrate.natLe_true_iff_le

abbrev natLe_false_le : ∀ (m n : Nat), natLe m n = false → n ≤ m :=
  CognitiveSubstrate.natLe_false_le

abbrev natLe_trans {a b c : Nat} (h1 : natLe a b = true) (h2 : natLe b c = true) :
    natLe a c = true :=
  CognitiveSubstrate.natLe_trans h1 h2

theorem natMax_zero_left (b : Nat) : natMax 0 b = b := rfl

abbrev natMax_zero_right : ∀ (a : Nat), natMax a 0 = a :=
  CognitiveSubstrate.nmax_zero_right

abbrev natMax_le_left (a b : Nat) : a ≤ natMax a b :=
  CognitiveSubstrate.nmax_le_left a b

abbrev natMax_le_right (a b : Nat) : b ≤ natMax a b :=
  CognitiveSubstrate.nmax_le_right a b

abbrev natMax_le_of {a b c : Nat} (ha : a ≤ c) (hb : b ≤ c) : natMax a b ≤ c :=
  CognitiveSubstrate.nmax_le_of ha hb

theorem natMax_mono {a b c d : Nat} (hab : a ≤ b) (hcd : c ≤ d) :
    natMax a c ≤ natMax b d :=
  natMax_le_of (Nat.le_trans hab (natMax_le_left b d)) (Nat.le_trans hcd (natMax_le_right b d))

abbrev natMax_comm (a b : Nat) : natMax a b = natMax b a :=
  CognitiveSubstrate.nmax_comm a b

abbrev natMax_assoc (a b c : Nat) : natMax (natMax a b) c = natMax a (natMax b c) :=
  CognitiveSubstrate.nmax_assoc a b c

abbrev natMin_mono {a b c d : Nat} (hab : natLe a b = true) (hcd : natLe c d = true) :
    natLe (natMin a c) (natMin b d) = true :=
  CognitiveSubstrate.natMin_mono hab hcd

/-! ## 3. Core `ValueBase` Fibers (Aliases onto `CognitiveSubstrate`) -/

abbrev boolAndBase : ValueBase Bool := CognitiveSubstrate.boolAndBase

abbrev natAddBase : ValueBase Nat := CognitiveSubstrate.natAddBase

abbrev natMaxBase : ValueBase Nat := CognitiveSubstrate.natMaxBase

abbrev prodBase {V₁ : Type u} {V₂ : Type v} (M₁ : ValueBase V₁) (M₂ : ValueBase V₂) :
    ValueBase (V₁ × V₂) :=
  CognitiveSubstrate.prodBase M₁ M₂

/-! ## 4. New Fiber 1 (`CB1–4` Complexity): `WorkDepthFiber` (Additive Work × Max Depth) -/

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
    exact congr (congrArg WorkDepthPoint.mk (Nat.zero_add _)) (natMax_zero_left _)
  add_zero a := by
    cases a
    exact congr (congrArg WorkDepthPoint.mk (Nat.add_zero _)) (natMax_zero_right _)
  add_le_add h1 h2 := ⟨Nat.add_le_add h1.1 h2.1, natMax_mono h1.2 h2.2⟩

theorem workDepthFiber_valid :
    Associative WorkDepthFiber ∧ Commutative WorkDepthFiber ∧ Interchange WorkDepthFiber := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b c
    cases a; cases b; cases c
    dsimp [WorkDepthFiber]
    exact congr (congrArg WorkDepthPoint.mk (Nat.add_assoc _ _ _)) (natMax_assoc _ _ _)
  · intro a b
    cases a; cases b
    dsimp [WorkDepthFiber]
    exact congr (congrArg WorkDepthPoint.mk (Nat.add_comm _ _)) (natMax_comm _ _)
  · rintro ⟨wa, da⟩ ⟨wb, db⟩ ⟨wc, dc⟩ ⟨wd, dd⟩
    dsimp [WorkDepthFiber]
    refine congr (congrArg WorkDepthPoint.mk (Nat.add_add_add_comm wa wb wc wd)) ?_
    rw [natMax_assoc da db (natMax dc dd), ← natMax_assoc db dc dd,
        natMax_comm db dc, natMax_assoc dc db dd, ← natMax_assoc da dc (natMax db dd)]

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
  cases a with
  | exact => rfl
  | coarsened =>
    cases b with
    | exact => cases h1
    | coarsened => exact h2
    | finiteWindow _ =>
      cases c with
      | exact => cases h2
      | coarsened => cases h2
      | finiteWindow _ => rfl
  | finiteWindow m =>
    cases b with
    | exact => cases h1
    | coarsened => cases h1
    | finiteWindow n =>
      cases c with
      | exact => cases h2
      | coarsened => cases h2
      | finiteWindow k => exact natLe_trans h2 h1

theorem lossTag_join_mono {a b c d : LossTag}
    (hab : LossTag.le a b = true) (hcd : LossTag.le c d = true) :
    LossTag.le (LossTag.join a c) (LossTag.join b d) = true := by
  cases a with
  | exact =>
    cases b with
    | exact =>
      cases c <;> cases d <;> first | exact hcd | cases hcd
    | coarsened =>
      cases c <;> cases d <;> first | rfl | exact hcd | cases hcd
    | finiteWindow hb =>
      cases c with
      | exact => cases d <;> rfl
      | coarsened =>
        cases d with
        | exact => cases hcd
        | coarsened => rfl
        | finiteWindow _ => rfl
      | finiteWindow hc =>
        cases d with
        | exact => cases hcd
        | coarsened => cases hcd
        | finiteWindow hd => exact natLe_trans (natLe_min_right hb hd) hcd
  | coarsened =>
    cases b with
    | exact => cases hab
    | coarsened =>
      cases c <;> cases d <;> first | rfl | exact hcd | cases hcd
    | finiteWindow hb =>
      cases c with
      | exact => cases d <;> rfl
      | coarsened =>
        cases d with
        | exact => cases hcd
        | coarsened => rfl
        | finiteWindow _ => rfl
      | finiteWindow hc =>
        cases d with
        | exact => cases hcd
        | coarsened => cases hcd
        | finiteWindow hd => exact natLe_trans (natLe_min_right hb hd) hcd
  | finiteWindow ha =>
    cases b with
    | exact => cases hab
    | coarsened => cases hab
    | finiteWindow hb =>
      cases c with
      | exact =>
        cases d with
        | exact => exact hab
        | coarsened => exact hab
        | finiteWindow hd => exact natLe_trans (natLe_min_left hb hd) hab
      | coarsened =>
        cases d with
        | exact => cases hcd
        | coarsened => exact hab
        | finiteWindow hd => exact natLe_trans (natLe_min_left hb hd) hab
      | finiteWindow hc =>
        cases d with
        | exact => cases hcd
        | coarsened => cases hcd
        | finiteWindow hd => exact natMin_mono hab hcd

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

/-- `CGG3`'s 5-stage projection taxonomy aligned 1:1 with `CognitiveGrammarAlignment.ProjectionStage`. -/
inductive ProjectionStage : Type where
  | coordinate
  | subsystem
  | decoherence
  | conditioning
  | macroSummary

def ProjectionStage.rank : ProjectionStage → Nat
  | .coordinate => 0
  | .subsystem => 1
  | .decoherence => 2
  | .conditioning => 3
  | .macroSummary => 4

def ProjectionStage.isLosslessBase : ProjectionStage → Bool
  | .coordinate => true
  | .subsystem => false
  | .decoherence => false
  | .conditioning => false
  | .macroSummary => false

def ProjectionStage.join (a b : ProjectionStage) : ProjectionStage :=
  if natLe a.rank b.rank then b else a

def ProjectionStage.toLossTag : ProjectionStage → LossTag
  | .coordinate => .exact
  | .subsystem => .coarsened
  | .decoherence => .coarsened
  | .conditioning => .coarsened
  | .macroSummary => .coarsened

private theorem projectionStage_zero_join (a : ProjectionStage) :
    ProjectionStage.join .coordinate a = a := by
  cases a <;> rfl

private theorem projectionStage_join_zero (a : ProjectionStage) :
    ProjectionStage.join a .coordinate = a := by
  cases a <;> rfl

private theorem projectionStage_join_mono {a b c d : ProjectionStage}
    (hab : a.rank ≤ b.rank) (hcd : c.rank ≤ d.rank) :
    (ProjectionStage.join a c).rank ≤ (ProjectionStage.join b d).rank := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    first
    | exact Nat.le_refl _
    | exact Nat.zero_le _
    | exact Nat.le_succ _
    | exact Nat.le_trans (Nat.le_succ _) (Nat.le_succ _)
    | exact Nat.le_trans (Nat.le_succ _) (Nat.le_trans (Nat.le_succ _) (Nat.le_succ _))
    | exact absurd hab (Nat.not_succ_le_zero _)
    | exact absurd hcd (Nat.not_succ_le_zero _)
    | exact absurd (Nat.le_of_succ_le_succ hab) (Nat.not_succ_le_zero _)
    | exact absurd (Nat.le_of_succ_le_succ hcd) (Nat.not_succ_le_zero _)
    | exact absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hab)) (Nat.not_succ_le_zero _)
    | exact absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hcd)) (Nat.not_succ_le_zero _)
    | exact absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hab))) (Nat.not_succ_le_zero _)
    | exact absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hcd))) (Nat.not_succ_le_zero _)

/-- Bridge `CGG3`'s 5-stage `ProjectionStage` onto `ValueBase ProjectionStage` (`0` axioms). -/
def projectionStageBase : ValueBase ProjectionStage where
  zero := .coordinate
  add := ProjectionStage.join
  le a b := a.rank ≤ b.rank
  le_refl _ := Nat.le_refl _
  le_trans := fun h1 h2 => Nat.le_trans h1 h2
  zero_add := projectionStage_zero_join
  add_zero := projectionStage_join_zero
  add_le_add := projectionStage_join_mono

theorem projectionStage_toLossTag_mono {a b : ProjectionStage} (h : projectionStageBase.le a b) :
    lossTagBase.le a.toLossTag b.toLossTag := by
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

/-- Stage-1 coordinate unitary / lossless bijection (`ProjectionStage.coordinate`). -/
structure Stage1Unitary (X : Type u) (Y : Type v) where
  fwd : X → Y
  inv : Y → X
  leftInv : ∀ x, inv (fwd x) = x
  rightInv : ∀ y, fwd (inv y) = y
  stage : ProjectionStage := .coordinate

private theorem stage1_fwd_reach {X : Type u} {Y : Type v}
    (b : Stage1Unitary X Y) {relX : Rel X} {relY : Rel Y}
    (hStep : ∀ x₁ x₂, relX x₁ x₂ → relY (b.fwd x₁) (b.fwd x₂))
    {x₁ x₂ : X} (hReach : Reach relX x₁ x₂) :
    Reach relY (b.fwd x₁) (b.fwd x₂) :=
  Reach.recOn (motive := fun a c => Reach relY (b.fwd a) (b.fwd c)) hReach
    (fun z => Reach.refl (b.fwd z))
    (fun hxy _ ih => Reach.step (hStep _ _ hxy) ih)

private theorem stage1_inv_reach {X : Type u} {Y : Type v}
    (b : Stage1Unitary X Y) {relX : Rel X} {relY : Rel Y}
    (hStepRev : ∀ y₁ y₂, relY y₁ y₂ → relX (b.inv y₁) (b.inv y₂))
    {y₁ y₂ : Y} (hReach : Reach relY y₁ y₂) :
    Reach relX (b.inv y₁) (b.inv y₂) :=
  Reach.recOn (motive := fun a c => Reach relX (b.inv a) (b.inv c)) hReach
    (fun z => Reach.refl (b.inv z))
    (fun hyz _ ih => Reach.step (hStepRev _ _ hyz) ih)

/-- Stage-1 lossless unitary bijections preserve reachability in both directions. -/
theorem stage1_unitary_preserves_reach {X : Type u} {Y : Type v}
    (b : Stage1Unitary X Y) {relX : Rel X} {relY : Rel Y}
    (hConj : ∀ x₁ x₂, relX x₁ x₂ ↔ relY (b.fwd x₁) (b.fwd x₂))
    (x₁ x₂ : X) :
    Reach relX x₁ x₂ ↔ Reach relY (b.fwd x₁) (b.fwd x₂) :=
  ⟨fun h => stage1_fwd_reach b (fun a c hac => (hConj a c).mp hac) h,
   fun h => by
     have hInv : ∀ y₁ y₂, relY y₁ y₂ → relX (b.inv y₁) (b.inv y₂) := by
       intro y₁ y₂ hy
       have hConjInv := (hConj (b.inv y₁) (b.inv y₂)).mpr
       rw [b.rightInv y₁, b.rightInv y₂] at hConjInv
       exact hConjInv hy
     have hr := stage1_inv_reach b hInv h
     rw [b.leftInv x₁, b.leftInv x₂] at hr
     exact hr⟩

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
