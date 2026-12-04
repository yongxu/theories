/-
Cognitive-Generative Grammar (CGG) — Priority #1: Deep Parametric Unity & Algebraic Fibers.
Init-only, 0 axioms ([]).
-/
import CognitiveGrammar.Metatheory

set_option genInjectivity false

namespace CognitiveGrammar

universe u v w z

/-! ## 1. Universal `ValueBase` Substrate (Aligned 1:1 with `CognitiveSubstrate.ValueBase`) -/

/-- Minimal preordered unital monotone combining substrate (`0` axioms). -/
structure ValueBase (V : Type u) where
  zero : V
  combine : V → V → V
  le : V → V → Prop
  le_refl : ∀ a, le a a
  le_trans : ∀ {a b c : V}, le a b → le b c → le a c
  zero_combine : ∀ a, combine zero a = a
  combine_zero : ∀ a, combine a zero = a
  combine_mono : ∀ {a b c d : V}, le a b → le c d → le (combine a c) (combine b d)

theorem ValueBase.le_of_eq {V : Type u} (M : ValueBase V) {a b : V} (h : a = b) : M.le a b :=
  Eq.subst (motive := fun x => M.le a x) h (M.le_refl a)

/-- Structural phase properties (`Prop` predicates, not extra fields). -/
def Idempotent {V : Type u} (M : ValueBase V) : Prop :=
  ∀ a : V, M.combine a a = a

def RightCancellative {V : Type u} (M : ValueBase V) : Prop :=
  ∀ {a b c : V}, M.le (M.combine a c) (M.combine b c) → M.le a b

def Interchange {V : Type u} (M : ValueBase V) : Prop :=
  ∀ a b c d : V, M.combine (M.combine a b) (M.combine c d) = M.combine (M.combine a c) (M.combine b d)

def Associative {V : Type u} (M : ValueBase V) : Prop :=
  ∀ a b c : V, M.combine (M.combine a b) c = M.combine a (M.combine b c)

def Commutative {V : Type u} (M : ValueBase V) : Prop :=
  ∀ a b : V, M.combine a b = M.combine b a

def TotalOrder {V : Type u} (M : ValueBase V) : Prop :=
  ∀ a b : V, M.le a b ∨ M.le b a

/-! ## 2. Elementary `Nat` Order / `natMax` / `natMin` Helpers (`0` Axioms) -/

theorem natLe_true_iff_le : ∀ (m n : Nat), natLe m n = true ↔ m ≤ n
  | 0, _ => ⟨fun _ => Nat.zero_le _, fun _ => rfl⟩
  | m + 1, 0 => ⟨fun h => Bool.noConfusion h, fun h => absurd h (Nat.not_succ_le_zero m)⟩
  | m + 1, n + 1 =>
    ⟨fun h => Nat.succ_le_succ ((natLe_true_iff_le m n).mp h),
     fun h => (natLe_true_iff_le m n).mpr (Nat.le_of_succ_le_succ h)⟩

theorem natLe_false_le : ∀ (m n : Nat), natLe m n = false → n ≤ m
  | 0, _, h => Bool.noConfusion h
  | _ + 1, 0, _ => Nat.zero_le _
  | m + 1, n + 1, h => Nat.succ_le_succ (natLe_false_le m n h)

theorem natLe_trans {a b c : Nat} (h1 : natLe a b = true) (h2 : natLe b c = true) :
    natLe a c = true :=
  (natLe_true_iff_le a c).mpr
    (Nat.le_trans ((natLe_true_iff_le a b).mp h1) ((natLe_true_iff_le b c).mp h2))

theorem natMax_zero_left (b : Nat) : natMax 0 b = b := rfl

theorem natMax_zero_right : ∀ (a : Nat), natMax a 0 = a
  | 0 => rfl
  | _ + 1 => rfl

theorem natMax_le_left (a b : Nat) : a ≤ natMax a b := by
  unfold natMax
  cases h : natLe a b with
  | true => exact (natLe_true_iff_le a b).mp h
  | false => exact Nat.le_refl a

theorem natMax_le_right (a b : Nat) : b ≤ natMax a b := by
  unfold natMax
  cases h : natLe a b with
  | true => exact Nat.le_refl b
  | false => exact natLe_false_le a b h

theorem natMax_le_of {a b c : Nat} (ha : a ≤ c) (hb : b ≤ c) : natMax a b ≤ c := by
  unfold natMax
  cases natLe a b with
  | true => exact hb
  | false => exact ha

theorem natMax_mono {a b c d : Nat} (hab : a ≤ b) (hcd : c ≤ d) :
    natMax a c ≤ natMax b d :=
  natMax_le_of (Nat.le_trans hab (natMax_le_left b d)) (Nat.le_trans hcd (natMax_le_right b d))

theorem natMax_comm (a b : Nat) : natMax a b = natMax b a :=
  Nat.le_antisymm
    (natMax_le_of (natMax_le_right b a) (natMax_le_left b a))
    (natMax_le_of (natMax_le_right a b) (natMax_le_left a b))

theorem natMax_assoc (a b c : Nat) : natMax (natMax a b) c = natMax a (natMax b c) :=
  Nat.le_antisymm
    (natMax_le_of
      (natMax_le_of (natMax_le_left a _) (Nat.le_trans (natMax_le_left b c) (natMax_le_right a _)))
      (Nat.le_trans (natMax_le_right b c) (natMax_le_right a _)))
    (natMax_le_of
      (Nat.le_trans (natMax_le_left a b) (natMax_le_left _ c))
      (natMax_le_of (Nat.le_trans (natMax_le_right a b) (natMax_le_left _ c)) (natMax_le_right _ c)))

theorem natMin_mono {a b c d : Nat} (hab : natLe a b = true) (hcd : natLe c d = true) :
    natLe (natMin a c) (natMin b d) = true := by
  have hab' : a ≤ b := (natLe_true_iff_le a b).mp hab
  have hcd' : c ≤ d := (natLe_true_iff_le c d).mp hcd
  have h1 : natMin a c ≤ a := (natLe_true_iff_le _ _).mp (natLe_min_left a c)
  have h2 : natMin a c ≤ c := (natLe_true_iff_le _ _).mp (natLe_min_right a c)
  have hb : natMin a c ≤ b := Nat.le_trans h1 hab'
  have hd : natMin a c ≤ d := Nat.le_trans h2 hcd'
  unfold natMin
  cases natLe b d with
  | true => exact (natLe_true_iff_le _ _).mpr hb
  | false => exact (natLe_true_iff_le _ _).mpr hd

/-! ## 3. Core `ValueBase` Fibers (`boolAndBase`, `natAddBase`, `natMaxBase`, `prodBase`) -/

def boolAndBase : ValueBase Bool where
  zero := true
  combine := Bool.and
  le a b := a = true → b = true
  le_refl _ h := h
  le_trans h₁ h₂ ha := h₂ (h₁ ha)
  zero_combine a := by cases a <;> rfl
  combine_zero a := by cases a <;> rfl
  combine_mono {a b c d} hab hcd h := by
    cases a <;> cases b <;> cases c <;> cases d <;>
      first | exact h | exact absurd (hab rfl) Bool.false_ne_true | exact absurd (hcd rfl) Bool.false_ne_true | cases h

def natAddBase : ValueBase Nat where
  zero := 0
  combine := Nat.add
  le := Nat.le
  le_refl := Nat.le_refl
  le_trans := fun h1 h2 => Nat.le_trans h1 h2
  zero_combine := Nat.zero_add
  combine_zero := Nat.add_zero
  combine_mono := @Nat.add_le_add

def natMaxBase : ValueBase Nat where
  zero := 0
  combine := natMax
  le := Nat.le
  le_refl := Nat.le_refl
  le_trans := fun h1 h2 => Nat.le_trans h1 h2
  zero_combine := natMax_zero_left
  combine_zero := natMax_zero_right
  combine_mono hab hcd := natMax_mono hab hcd

def prodBase {V₁ : Type u} {V₂ : Type v} (M₁ : ValueBase V₁) (M₂ : ValueBase V₂) :
    ValueBase (V₁ × V₂) where
  zero := (M₁.zero, M₂.zero)
  combine p q := (M₁.combine p.1 q.1, M₂.combine p.2 q.2)
  le p q := M₁.le p.1 q.1 ∧ M₂.le p.2 q.2
  le_refl p := ⟨M₁.le_refl p.1, M₂.le_refl p.2⟩
  le_trans h₁ h₂ := ⟨M₁.le_trans h₁.1 h₂.1, M₂.le_trans h₁.2 h₂.2⟩
  zero_combine p := by
    cases p
    exact congr (congrArg Prod.mk (M₁.zero_combine _)) (M₂.zero_combine _)
  combine_zero p := by
    cases p
    exact congr (congrArg Prod.mk (M₁.combine_zero _)) (M₂.combine_zero _)
  combine_mono h₁ h₂ := ⟨M₁.combine_mono h₁.1 h₂.1, M₂.combine_mono h₁.2 h₂.2⟩

/-! ## 4. New Fiber 1 (`CB1–4` Complexity): `CostFiber` (Additive Work × Max Depth) -/

/-- Complexity / computational resource point `(work, depth)` for `CB1–4`. -/
structure CostPoint where
  work : Nat
  depth : Nat

/-- `CostFiber`: additive sequential work × parallel max circuit depth (`0` axioms). -/
def CostFiber : ValueBase CostPoint where
  zero := ⟨0, 0⟩
  combine a b := ⟨a.work + b.work, natMax a.depth b.depth⟩
  le a b := a.work ≤ b.work ∧ a.depth ≤ b.depth
  le_refl _ := ⟨Nat.le_refl _, Nat.le_refl _⟩
  le_trans h1 h2 := ⟨Nat.le_trans h1.1 h2.1, Nat.le_trans h1.2 h2.2⟩
  zero_combine a := by
    cases a
    exact congr (congrArg CostPoint.mk (Nat.zero_add _)) (natMax_zero_left _)
  combine_zero a := by
    cases a
    exact congr (congrArg CostPoint.mk (Nat.add_zero _)) (natMax_zero_right _)
  combine_mono h1 h2 := ⟨Nat.add_le_add h1.1 h2.1, natMax_mono h1.2 h2.2⟩

theorem costFiber_valid :
    Associative CostFiber ∧ Commutative CostFiber ∧ Interchange CostFiber := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b c
    cases a; cases b; cases c
    dsimp [CostFiber]
    exact congr (congrArg CostPoint.mk (Nat.add_assoc _ _ _)) (natMax_assoc _ _ _)
  · intro a b
    cases a; cases b
    dsimp [CostFiber]
    exact congr (congrArg CostPoint.mk (Nat.add_comm _ _)) (natMax_comm _ _)
  · rintro ⟨wa, da⟩ ⟨wb, db⟩ ⟨wc, dc⟩ ⟨wd, dd⟩
    dsimp [CostFiber]
    refine congr (congrArg CostPoint.mk (Nat.add_add_add_comm wa wb wc wd)) ?_
    rw [natMax_assoc da db (natMax dc dd), ← natMax_assoc db dc dd,
        natMax_comm db dc, natMax_assoc dc db dd, ← natMax_assoc da dc (natMax db dd)]

theorem costFiber_not_idempotent : ¬ Idempotent CostFiber := by
  intro hIdem
  have h1 : (CostFiber.combine ⟨1, 1⟩ ⟨1, 1⟩).work = (⟨1, 1⟩ : CostPoint).work :=
    congrArg CostPoint.work (hIdem ⟨1, 1⟩)
  exact Nat.noConfusion (Nat.succ.inj h1)

theorem costFiber_not_total : ¬ TotalOrder CostFiber := by
  intro hTot
  cases hTot ⟨1, 2⟩ ⟨2, 1⟩ with
  | inl h => exact Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ h.2)
  | inr h => exact Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ h.1)

/-! ## 5. New Fiber 2 (`CFP4–6` Continuum Geometry): `QuasiMetricFiber` & `IsScaleDPI` -/

/-- Directed quasi-pseudometric fiber over any `ValueBase V` (asymmetry permitted). -/
structure QuasiMetricFiber {V : Type u} (M : ValueBase V) (S : Type v) where
  d : S → S → V
  refl : ∀ x, d x x = M.zero
  tri : ∀ x y z, M.le (d x z) (M.combine (d x y) (d y z))

/-- Non-expansive Data Processing Inequality (`coeff ≤ 1`) over any `ValueBase V`. -/
def IsScaleDPI {V : Type u} {M : ValueBase V} {S : Type v} {T : Type w}
    (dS : QuasiMetricFiber M S) (dT : QuasiMetricFiber M T) (f : S → T) : Prop :=
  ∀ x y, M.le (dT.d (f x) (f y)) (dS.d x y)

theorem quasiMetric_dpi_id {V : Type u} {M : ValueBase V} {S : Type v}
    (dS : QuasiMetricFiber M S) :
    IsScaleDPI dS dS (fun x => x) :=
  fun x y => M.le_refl (dS.d x y)

theorem quasiMetric_dpi_comp {V : Type u} {M : ValueBase V}
    {S : Type v} {T : Type w} {W : Type z}
    {dS : QuasiMetricFiber M S} {dT : QuasiMetricFiber M T} {dW : QuasiMetricFiber M W}
    {g : T → W} {f : S → T}
    (hg : IsScaleDPI dT dW g) (hf : IsScaleDPI dS dT f) :
    IsScaleDPI dS dW (fun x => g (f x)) :=
  fun x y => M.le_trans (hg (f x) (f y)) (hf x y)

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
  combine := LossTag.join
  le a b := LossTag.le a b = true
  le_refl := lossTag_le_refl
  le_trans := lossTag_le_trans
  zero_combine _ := rfl
  combine_zero a := by cases a <;> rfl
  combine_mono := lossTag_join_mono

private theorem stratum_join_mono {a b c d : Stratum}
    (hab : Stratum.le a b = true) (hcd : Stratum.le c d = true) :
    Stratum.le (Stratum.join a c) (Stratum.join b d) = true := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    first | rfl | exact Bool.noConfusion hab | exact Bool.noConfusion hcd

/-- Bridge `CGG1`'s `Stratum` onto `ValueBase Stratum` (`0` axioms). -/
def stratumBase : ValueBase Stratum where
  zero := .s1
  combine := Stratum.join
  le a b := Stratum.le a b = true
  le_refl := stratum_le_refl
  le_trans := stratum_le_trans
  zero_combine _ := rfl
  combine_zero a := by cases a <;> rfl
  combine_mono := stratum_join_mono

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
  combine := ProjectionStage.join
  le a b := a.rank ≤ b.rank
  le_refl _ := Nat.le_refl _
  le_trans := fun h1 h2 => Nat.le_trans h1 h2
  zero_combine := projectionStage_zero_join
  combine_zero := projectionStage_join_zero
  combine_mono := projectionStage_join_mono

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
    Reach relY (b.fwd x₁) (b.fwd x₂) := by
  induction hReach with
  | refl x => exact Reach.refl (b.fwd x)
  | step hxy _ ih => exact Reach.step (hStep _ _ hxy) ih

private theorem stage1_inv_reach {X : Type u} {Y : Type v}
    (b : Stage1Unitary X Y) {relX : Rel X} {relY : Rel Y}
    (hStepRev : ∀ y₁ y₂, relY y₁ y₂ → relX (b.inv y₁) (b.inv y₂))
    {y₁ y₂ : Y} (hReach : Reach relY y₁ y₂) :
    Reach relX (b.inv y₁) (b.inv y₂) := by
  induction hReach with
  | refl y => exact Reach.refl (b.inv y)
  | step hyz _ ih => exact Reach.step (hStepRev _ _ hyz) ih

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
