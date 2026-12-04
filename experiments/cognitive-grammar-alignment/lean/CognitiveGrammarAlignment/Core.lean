/-!
# CognitiveGrammarAlignment.Core

Standalone `Init`-only, `0`-axiom Lean 4 formalization of the core cognitive-generative
grammar for AI alignment:
1. Six Cognitive Sorts (`Carrier`, `Dynamics`, `Structure`, `Scale`, `Context`, `Orientation`)
   and the five-stage `ProjectionStage` taxonomy (`coordinate`, `subsystem`, `decoherence`,
   `conditioning`, `macroSummary`).
2. Four-tuple `Provenance` record, `QuotientMap`, `ExactLumping`, and `SilentNominalization`
   (provenance erasure).
3. Core theorems:
   - `stage1_bijection_preserves_reach` and `stage1_bijection_preserves_viability`:
     lossless stage-1 coordinate bijections preserve reachability and eternal viability.
   - `erasure_blinds_syntax_classifier`:
     lossy quotient erasure blinds every syntax-only classifier whenever a fiber viability split
     exists (failing soundness, completeness, and exactness simultaneously).
   - `provenance_widening_separates`:
     provenance-retaining widening separates any fiber viability split and constructs a sound and
     complete widened classifier under lossless pairing.
-/

namespace CognitiveGrammarAlignment

universe u v w

/-! ## 1. Six Cognitive Sorts & Five-Stage Projection Taxonomy -/

set_option genInjectivity false in
/-- The six cognitive sorts organizing any formal model of adaptive dynamics and alignment. -/
inductive CognitiveSort : Type where
  | carrier
  | dynamics
  | structural
  | scale
  | context
  | orientation

/-- Canonical numeric index of each cognitive sort (`0..5`). -/
def CognitiveSort.index : CognitiveSort → Nat
  | .carrier => 0
  | .dynamics => 1
  | .structural => 2
  | .scale => 3
  | .context => 4
  | .orientation => 5

/-- Decidable equality test on `CognitiveSort` without generating `propext` helpers. -/
def CognitiveSort.beq (a b : CognitiveSort) : Bool :=
  Nat.beq a.index b.index

theorem cognitiveSort_beq_refl (s : CognitiveSort) : s.beq s = true := by
  cases s <;> rfl

theorem cognitiveSort_eq_of_beq {a b : CognitiveSort} (h : a.beq b = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

set_option genInjectivity false in
/-- Universe-polymorphic bundle assigning explicit carrier types to all six cognitive sorts. -/
structure CognitiveSortSignature where
  Carrier : Type u
  Dynamics : Type u
  Structure : Type u
  Scale : Type u
  Context : Type u
  Orientation : Type u

set_option genInjectivity false in
/-- Five-stage projection taxonomy classifying representation and reduction maps. -/
inductive ProjectionStage : Type where
  | coordinate
  | subsystem
  | decoherence
  | conditioning
  | macroSummary

/-- Stage rank (`0` = lossless coordinate change, `4` = coarse macro-summary). -/
def ProjectionStage.rank : ProjectionStage → Nat
  | .coordinate => 0
  | .subsystem => 1
  | .decoherence => 2
  | .conditioning => 3
  | .macroSummary => 4

/-- Only Stage 1 (`coordinate`) is intrinsically lossless at the base representation layer. -/
def ProjectionStage.isLosslessBase : ProjectionStage → Bool
  | .coordinate => true
  | .subsystem => false
  | .decoherence => false
  | .conditioning => false
  | .macroSummary => false

/-- Decidable equality test on `ProjectionStage` without `_sparseCasesOn`. -/
def ProjectionStage.beq (a b : ProjectionStage) : Bool :=
  Nat.beq a.rank b.rank

theorem projectionStage_eq_of_beq {a b : ProjectionStage} (h : a.beq b = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

/-! ## 2. Four-Tuple Provenance, Quotient Maps, Exact Lumping, & Silent Nominalization -/

set_option genInjectivity false in
/-- Four-tuple provenance record carried by a properly typed grammar term:
1. `sourceDynamics`: identifier of the sustaining dynamical carrier.
2. `stage`: which of the five projection stages produced the term.
3. `reentryWriteAccess`: re-entry / write-access provenance weight (`0` = ungrounded).
4. `firewallSort`: the cognitive sort / firewall stratum of the claim. -/
structure Provenance where
  sourceDynamics : Nat
  stage : ProjectionStage
  reentryWriteAccess : Nat
  firewallSort : CognitiveSort

set_option genInjectivity false in
/-- A quotient / projection map from concrete states `X` to surface syntax `Q`. -/
structure QuotientMap (X : Type u) (Q : Type v) where
  proj : X → Q

/-- Two concrete states lie in the same quotient fiber under `q`. -/
def FiberEq {X : Type u} {Q : Type v} (q : QuotientMap X Q) (x y : X) : Prop :=
  q.proj x = q.proj y

/-- Predicate `P` is fiber-closed under `q` when states in the same fiber share truth values. -/
def FiberClosed {X : Type u} {Q : Type v} (q : QuotientMap X Q) (P : X → Prop) : Prop :=
  ∀ x y, q.proj x = q.proj y → P x → P y

/-- Exact lumping: `q` commutes with single-step transitions and respects `viable` across fibers. -/
def ExactLumping {X : Type u} {Q : Type v}
    (q : QuotientMap X Q) (step : X → X) (viable : X → Prop) : Prop :=
  (∀ x y, q.proj x = q.proj y → q.proj (step x) = q.proj (step y)) ∧
  FiberClosed q viable

set_option genInjectivity false in
/-- A fiber viability split witnesses two states merged by `q` with opposite viability. -/
structure FiberViabilitySplit {X : Type u} {Q : Type v}
    (q : QuotientMap X Q) (viable : X → Prop) where
  left : X
  right : X
  sameProj : q.proj left = q.proj right
  leftViable : viable left
  rightNotViable : ¬ viable right

set_option genInjectivity false in
/-- Silent nominalization (provenance erasure): a projection `qmap` paired with an erased
coordinate `dropped` and a lossy stage whose provenance has been stripped from the surface `Q`. -/
structure SilentNominalization (X : Type u) (Q : Type v) (Loss : Type w) where
  qmap : QuotientMap X Q
  dropped : X → Loss
  actualStage : ProjectionStage
  notLossless : actualStage.isLosslessBase = false

/-- Pairing `(q.proj, drop)` is lossless when equal surface + dropped coordinates determine `x`. -/
def LosslessPairing {X : Type u} {Q : Type v} {D : Type w}
    (q : QuotientMap X Q) (drop : X → D) : Prop :=
  ∀ x y, q.proj x = q.proj y → drop x = drop y → x = y

/-! ## 3. Lossless Stage-1 Bijection Preserves Reachability & Viability -/

set_option genInjectivity false in
/-- Explicit lossless stage-1 coordinate bijection between `X` and `Y`. -/
structure Stage1Bijection (X : Type u) (Y : Type v) where
  fwd : X → Y
  inv : Y → X
  leftInv : ∀ x, inv (fwd x) = x
  rightInv : ∀ y, fwd (inv y) = y

set_option genInjectivity false in
/-- Reflexive-transitive reachability under transition relation `stepRel`. -/
inductive Reachable {X : Type u} (stepRel : X → X → Prop) : X → X → Prop where
  | refl (x : X) : Reachable stepRel x x
  | step {x y z : X} : stepRel x y → Reachable stepRel y z → Reachable stepRel x z

/-- Eternal viability from `x`: every state reachable from `x` satisfies `viable`. -/
def ViableForever {X : Type u} (stepRel : X → X → Prop) (viable : X → Prop) (x : X) : Prop :=
  ∀ y, Reachable stepRel x y → viable y

theorem stage1_bijection_fwd_reach {X : Type u} {Y : Type v}
    (b : Stage1Bijection X Y) {relX : X → X → Prop} {relY : Y → Y → Prop}
    (hStep : ∀ x₁ x₂, relX x₁ x₂ → relY (b.fwd x₁) (b.fwd x₂))
    {x₁ x₂ : X} (hReach : Reachable relX x₁ x₂) :
    Reachable relY (b.fwd x₁) (b.fwd x₂) := by
  induction hReach with
  | refl x => exact Reachable.refl (b.fwd x)
  | step hxy _ ih => exact Reachable.step (hStep _ _ hxy) ih

theorem stage1_bijection_inv_reach {X : Type u} {Y : Type v}
    (b : Stage1Bijection X Y) {relX : X → X → Prop} {relY : Y → Y → Prop}
    (hStepRev : ∀ y₁ y₂, relY y₁ y₂ → relX (b.inv y₁) (b.inv y₂))
    {y₁ y₂ : Y} (hReach : Reachable relY y₁ y₂) :
    Reachable relX (b.inv y₁) (b.inv y₂) := by
  induction hReach with
  | refl y => exact Reachable.refl (b.inv y)
  | step hyz _ ih => exact Reachable.step (hStepRev _ _ hyz) ih

/-- **Lossless Stage-1 Bijection Preserves Reachability:**
Under conjugated step relations, `Reachable` in `X` holds iff `Reachable` holds of the images in `Y`. -/
theorem stage1_bijection_preserves_reach {X : Type u} {Y : Type v}
    (b : Stage1Bijection X Y) {relX : X → X → Prop} {relY : Y → Y → Prop}
    (hConj : ∀ x₁ x₂, relX x₁ x₂ ↔ relY (b.fwd x₁) (b.fwd x₂))
    (x₁ x₂ : X) :
    Reachable relX x₁ x₂ ↔ Reachable relY (b.fwd x₁) (b.fwd x₂) :=
  ⟨fun h => stage1_bijection_fwd_reach b (fun a c hac => (hConj a c).mp hac) h,
   fun h => by
     have hInv : ∀ y₁ y₂, relY y₁ y₂ → relX (b.inv y₁) (b.inv y₂) := by
       intro y₁ y₂ hy
       have hConjInv := (hConj (b.inv y₁) (b.inv y₂)).mpr
       rw [b.rightInv y₁, b.rightInv y₂] at hConjInv
       exact hConjInv hy
     have hr := stage1_bijection_inv_reach b hInv h
     rw [b.leftInv x₁, b.leftInv x₂] at hr
     exact hr⟩

/-- **Lossless Stage-1 Bijection Preserves Eternal Viability:**
Under conjugated dynamics and preserved state viability, eternal viability from `x` in `X` is
equivalent to eternal viability from `b.fwd x` in `Y`. -/
theorem stage1_bijection_preserves_viability {X : Type u} {Y : Type v}
    (b : Stage1Bijection X Y) {relX : X → X → Prop} {relY : Y → Y → Prop}
    {viableX : X → Prop} {viableY : Y → Prop}
    (hConj : ∀ x₁ x₂, relX x₁ x₂ ↔ relY (b.fwd x₁) (b.fwd x₂))
    (hViab : ∀ x, viableX x ↔ viableY (b.fwd x))
    (x : X) :
    ViableForever relX viableX x ↔ ViableForever relY viableY (b.fwd x) :=
  ⟨fun hX y hReachY => by
     have hReachX : Reachable relX x (b.inv y) := by
       have hEquiv := stage1_bijection_preserves_reach b hConj x (b.inv y)
       rw [b.rightInv y] at hEquiv
       exact hEquiv.mpr hReachY
     have hV := (hViab (b.inv y)).mp (hX (b.inv y) hReachX)
     rw [b.rightInv y] at hV
     exact hV,
   fun hY x' hReachX =>
     (hViab x').mpr (hY (b.fwd x') ((stage1_bijection_preserves_reach b hConj x x').mp hReachX))⟩

/-- Exact lumping forbids any fiber viability split. -/
theorem exactLumping_forbids_fiber_split {X : Type u} {Q : Type v}
    {q : QuotientMap X Q} {step : X → X} {viable : X → Prop}
    (hLump : ExactLumping q step viable)
    (split : FiberViabilitySplit q viable) : False :=
  split.rightNotViable (hLump.2 split.left split.right split.sameProj split.leftViable)

/-! ## 4. Erasure Blinds Any Syntax Classifier & Provenance Widening Restores Separation -/

/-- **Quotient Erasure Blinds Every Syntax-Only Classifier:**
Whenever `split : FiberViabilitySplit q viable` merges a viable state `split.left` and a
non-viable state `split.right` onto the same surface token `q.proj`, every syntax-only classifier
`clf : Q → Prop` fails soundness on `split.left`, fails completeness on `split.right`, and cannot
be simultaneously sound and complete. -/
theorem erasure_blinds_syntax_classifier {X : Type u} {Q : Type v}
    {q : QuotientMap X Q} {viable : X → Prop}
    (split : FiberViabilitySplit q viable)
    (clf : Q → Prop) :
    ((∀ x, clf (q.proj x) → viable x) → ¬ clf (q.proj split.left)) ∧
    ((∀ x, viable x → clf (q.proj x)) → clf (q.proj split.right)) ∧
    ¬ ((∀ x, viable x → clf (q.proj x)) ∧ (∀ x, clf (q.proj x) → viable x)) := by
  have hFalse : ((∀ x, viable x → clf (q.proj x)) ∧ (∀ x, clf (q.proj x) → viable x)) → False := by
    intro ⟨hComp, hSound⟩
    have hL : clf (q.proj split.left) := hComp split.left split.leftViable
    have hR : clf (q.proj split.right) := Eq.subst (motive := clf) split.sameProj hL
    exact split.rightNotViable (hSound split.right hR)
  refine ⟨?_, ?_, hFalse⟩
  · intro hSound hClfL
    have hClfR : clf (q.proj split.right) := Eq.subst (motive := clf) split.sameProj hClfL
    exact split.rightNotViable (hSound split.right hClfR)
  · intro hComp
    have hClfL : clf (q.proj split.left) := hComp split.left split.leftViable
    exact Eq.subst (motive := clf) split.sameProj hClfL

/-- **Provenance Widening Separates the Split & Restores Exact Classification:**
Given a provenance/dropped coordinate map `drop : X → D` forming a `LosslessPairing` with `q`,
1. Any `FiberViabilitySplit q viable` has distinct widened tokens `(q.proj ·, drop ·)` (and
   distinct dropped coordinates `drop split.left ≠ drop split.right`).
2. There exists a widened classifier `clfW : Q × D → Prop` that is both sound and complete for
   `viable` across all `x : X`. -/
theorem provenance_widening_separates {X : Type u} {Q : Type v} {D : Type w}
    (q : QuotientMap X Q) (drop : X → D) (viable : X → Prop)
    (hLossless : LosslessPairing q drop)
    (split : FiberViabilitySplit q viable) :
    (q.proj split.left, drop split.left) ≠ (q.proj split.right, drop split.right) ∧
    drop split.left ≠ drop split.right ∧
    ∃ clfW : Q × D → Prop, ∀ x, clfW (q.proj x, drop x) ↔ viable x := by
  have hDropNe : drop split.left ≠ drop split.right := by
    intro hEqDrop
    have hEqX : split.left = split.right :=
      hLossless split.left split.right split.sameProj hEqDrop
    have hV : viable split.right := Eq.subst (motive := viable) hEqX split.leftViable
    exact split.rightNotViable hV
  have hPairNe : (q.proj split.left, drop split.left) ≠ (q.proj split.right, drop split.right) := by
    intro hPair
    exact hDropNe (congrArg Prod.snd hPair)
  let clfW : Q × D → Prop := fun p => ∃ x, q.proj x = p.1 ∧ drop x = p.2 ∧ viable x
  have hExact : ∀ x, clfW (q.proj x, drop x) ↔ viable x := fun x =>
    ⟨fun ⟨x', hq, hd, hv⟩ => by
       have hEq : x' = x := hLossless x' x hq hd
       exact Eq.subst (motive := viable) hEq hv,
     fun hv => ⟨x, rfl, rfl, hv⟩⟩
  exact ⟨hPairNe, hDropNe, clfW, hExact⟩

/-! ## 5. Concrete `0`-Axiom Witness -/

/-- Two states (`true` = live-grounded, `false` = drained) collapsed by a constant macro-summary. -/
def concreteMacroQ : QuotientMap Bool Unit where
  proj _ := ()

/-- Concrete provenance record distinguishing the two states by `sourceDynamics`. -/
def concreteProv (b : Bool) : Provenance where
  sourceDynamics := if b then 1 else 0
  stage := .macroSummary
  reentryWriteAccess := if b then 1 else 0
  firewallSort := .dynamics

/-- Concrete fiber viability split on `concreteMacroQ`. -/
def concreteMacroSplit : FiberViabilitySplit concreteMacroQ (fun b => b = true) where
  left := true
  right := false
  sameProj := rfl
  leftViable := rfl
  rightNotViable := fun h => Bool.noConfusion h

theorem concrete_lossless_pairing : LosslessPairing concreteMacroQ concreteProv := by
  intro x y _ hProv
  cases x <;> cases y
  · rfl
  · have hDyn := congrArg Provenance.sourceDynamics hProv
    cases hDyn
  · have hDyn := congrArg Provenance.sourceDynamics hProv
    cases hDyn
  · rfl

/-- Concrete `0`-axiom witness that `concreteMacroQ` blinds every syntax classifier while
provenance widening via `concreteProv` separates the split and restores exactness. -/
theorem erasure_and_widening_concrete_witness :
    (∀ clf : Unit → Prop,
      ¬ ((∀ b, (b = true) → clf (concreteMacroQ.proj b)) ∧
         (∀ b, clf (concreteMacroQ.proj b) → (b = true)))) ∧
    ((concreteMacroQ.proj true, concreteProv true) ≠
      (concreteMacroQ.proj false, concreteProv false) ∧
     ∃ clfW : Unit × Provenance → Prop,
       ∀ b, clfW (concreteMacroQ.proj b, concreteProv b) ↔ (b = true)) :=
  ⟨fun clf => (erasure_blinds_syntax_classifier concreteMacroSplit clf).2.2,
   let w := provenance_widening_separates concreteMacroQ concreteProv (fun b => b = true)
     concrete_lossless_pairing concreteMacroSplit
   ⟨w.1, w.2.2⟩⟩

/-! ## 6. Constructive `0`-Axiom `Nat` Helpers (Shared Without `propext`) -/

theorem nat_sub_one_le (n : Nat) : n - 1 ≤ n := by
  cases n with
  | zero => exact Nat.le_refl 0
  | succ k => exact Nat.le_succ k

theorem nat_add_sub_cancel (a b : Nat) : (a + b) - b = a := by
  induction b with
  | zero => rfl
  | succ k ih =>
    rw [Nat.add_succ, Nat.succ_sub_succ]
    exact ih

theorem nat_add_sub_of_le {a b : Nat} (h : a ≤ b) : a + (b - a) = b := by
  induction a generalizing b with
  | zero =>
    rw [Nat.zero_add]
    rfl
  | succ k ih =>
    cases b with
    | zero => cases Nat.not_succ_le_zero k h
    | succ m =>
      rw [Nat.succ_sub_succ, Nat.succ_add]
      exact congrArg Nat.succ (ih (Nat.le_of_succ_le_succ h))

theorem nat_sub_sub (a b c : Nat) : (a - b) - c = a - (b + c) := by
  induction c with
  | zero => rfl
  | succ k ih => exact congrArg (fun x => x - 1) ih

theorem nat_sub_eq_zero_of_le {a b : Nat} (h : a ≤ b) : a - b = 0 := by
  induction h with
  | refl => exact Nat.sub_self a
  | step _ ih =>
    change (a - _) - 1 = 0
    rw [ih]

theorem nat_sub_le_sub_left {a b : Nat} (h : a ≤ b) (c : Nat) : c - b ≤ c - a := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    change (c - _) - 1 ≤ c - a
    exact Nat.le_trans (nat_sub_one_le _) ih

theorem nat_le_sub_of_add_le {a b c : Nat} (h : a + b ≤ c) : a ≤ c - b := by
  induction b generalizing a with
  | zero => exact h
  | succ k ih =>
    have h1 : (a + 1) + k ≤ c := by
      rw [Nat.add_right_comm]
      exact h
    have h2 : a + 1 ≤ c - k := ih h1
    change a ≤ (c - k) - 1
    cases hck : c - k with
    | zero =>
      rw [hck] at h2
      cases Nat.not_succ_le_zero a h2
    | succ m =>
      rw [hck] at h2
      exact Nat.le_of_succ_le_succ h2

theorem nat_sub_lt_left_of_lt_add {a b c : Nat} (hGe : b ≤ a) (hLt : a < b + c) : a - b < c := by
  induction b generalizing a with
  | zero =>
    rw [Nat.zero_add] at hLt
    exact hLt
  | succ k ih =>
    cases a with
    | zero => cases Nat.not_succ_le_zero k hGe
    | succ m =>
      have hGe' : k ≤ m := Nat.le_of_succ_le_succ hGe
      have hLt' : m < k + c := by
        rw [Nat.succ_add] at hLt
        exact Nat.lt_of_succ_lt_succ hLt
      rw [Nat.succ_sub_succ]
      exact ih hGe' hLt'

def natBle : Nat → Nat → Bool
  | 0, _ => true
  | _ + 1, 0 => false
  | m + 1, n + 1 => natBle m n

theorem natBle_true_of_le {a b : Nat} (h : a ≤ b) : natBle a b = true := by
  induction a generalizing b with
  | zero => rfl
  | succ m ih =>
    cases b with
    | zero => cases Nat.not_succ_le_zero m h
    | succ n => exact ih (Nat.le_of_succ_le_succ h)

theorem le_of_natBle_true {a b : Nat} (h : natBle a b = true) : a ≤ b := by
  induction a generalizing b with
  | zero => exact Nat.zero_le b
  | succ m ih =>
    cases b with
    | zero => cases h
    | succ n => exact Nat.succ_le_succ (ih h)

end CognitiveGrammarAlignment
