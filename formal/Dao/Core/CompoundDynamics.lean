import Dao.Core.Meta
import Dao.Core.Observation
import Dao.Core.Persistence
import Dao.Core.Composition
import Dao.Core.Openness
import Dao.Core.ScaleUnit
import Dao.Core.SituationOperator

/-!
# Binary Context-Portability & Compound Dynamics (`Dao.Core.CompoundDynamics`)

Pure, domain-agnostic `0`-axiom (`Init`-only) formalization of five structural principles
governing two-component composite carriers across shifted contexts:

1. **Minimal Binary Context-Portability (`n = 2`):**
   - `monadicShiftCollision` (`@[pillar P1 obstruction]`): a single lossy projection with a
     non-trivial fiber cannot support a context-invariant decoder across shifted contexts.
   - `binaryKernelIntersectionSeparates` (`@[pillar P1 construction]`): pairing two projections
     `(p₁, p₂)` whose kernels have trivial intersection uniquely separates every state across
     arbitrary context shifts.
   - `binaryMinimalityWitness`: concrete `0`-axiom finite witness on a 4-state carrier proving
     every 1-bit channel collides (pigeonhole) while an orthogonal 2-bit pair recovers every state.
2. **Non-Commutative Headed Fibered Composition (`AB ≠ BA`):**
   - `symmetricProductBlindToOrder` (`@[pillar P1 obstruction]`): any commutative projection
     `F(a, b) = F(b, a)` collapses distinct ordered/headed pairs `(a, b)` and `(b, a)`.
   - `headedCompositionSeparatesSwap` (`@[pillar P3 construction]`): concrete witnesses across
     three structural asymmetry axes (`baseSlice`, `processAttractor`, `interventionEmergence`).
3. **Conjugate Polarity Spanning vs. Narrowing & Constructive Negation:**
   - `narrowingAndSpanningDuality` (`@[pillar P4 construction]`): limit-like fiber intersection
     shrinks inside existing predicates, whereas two-pole spanning expands to a strictly larger
     carrier hull when predicates separate.
   - `monopolarFlowExhaustsWhileConjugateCycles` (`@[pillar P2 construction]`): one-sided positive
     drain exhausts in finite steps, while a balanced conjugate two-phase pair sustains `Gfp`
     viability indefinitely (and logical negation alone induces no constructive return step).
4. **Cross-Domain Conflict Re-Projection & Endogenous Axis Genesis:**
   - `conflictReprojectionSpawnsAxis` (`@[pillar P4 construction]`): lifting a coexistence conflict
     merged under a coarse projection via `Dao.Core.Openness.endogenousSigmaGenesis` produces a
     verified `OpenDimExtension` without altering unrelated states.
5. **Composite Black-Boxing & Asymmetric Redundancy Margin:**
   - `blackBoxSealBlindsInternalDrift` (`@[pillar P1 obstruction]`): opaque quotient sealing of
     composites hides internal drift until explicit unfolding.
   - `asymmetricCompanionPreservesRecovery` (`@[pillar P2 construction]`): a companion coordinate
     that is redundant in noiseless channels preserves exact recovery under single-slot corruption
     where the bare primary symbol collides.

All definitions and theorems are `Init`-only with strictly `#[]` axioms.
-/

namespace Dao.Core.CompoundDynamics

open Dao.Core.Observation
open Dao.Core.Persistence
open Dao.Core.Openness

universe u v w

/-! ## 1. Minimal Binary Context-Portability (`n = 2`) -/

/-- A context-free readout problem: states `S` are compressed via a portable encoding
`encode : S → Code` intended to determine `target : S → Val` across shifted contexts. -/
structure ShiftReadout (S : Type u) (Code : Type v) (Val : Type w) where
  encode : S → Code
  target : S → Val

/-- **Monadic Shift Collision (`monadicShiftCollision`, P1 obstruction, `0` axioms):**
any lossy encoding `encode` merging two states `s₁, s₂` that split `target` refutes every
context-free decoder `decode : Code → Val` and every `encode`-closed certificate. -/
@[pillar P1 obstruction, refines Dao.Core.Observation.agreeRefutesClosedCert]
theorem monadicShiftCollision {S : Type u} {Code : Type v} {Val : Type w}
    (R : ShiftReadout S Code Val) {s₁ s₂ : S}
    (hMerge : R.encode s₁ = R.encode s₂)
    (hSplit : R.target s₁ ≠ R.target s₂) :
    (∀ decode : Code → Val, ¬ (∀ s : S, decode (R.encode s) = R.target s)) ∧
    (∀ P : S → Prop, P s₁ → ¬ P s₂ →
      ∀ cert : S → Prop, Closed (fun x y => R.encode x = R.encode y) cert →
        ¬ ((∀ u, P u → cert u) ∧ (∀ u, cert u → P u))) := by
  refine ⟨fun decode hSound => ?_, fun P hp1 hnp2 cert hClosed => ?_⟩
  · have e1 : decode (R.encode s₁) = R.target s₁ := hSound s₁
    have e2 : decode (R.encode s₂) = R.target s₂ := hSound s₂
    exact hSplit (e1.symm.trans ((congrArg decode hMerge).trans e2))
  · exact (agreeRefutesClosedCert (Agree := fun x y => R.encode x = R.encode y)
      (PropU := P) hMerge hp1 hnp2 cert hClosed).2.2

/-- **Binary Kernel-Intersection Separation (`binaryKernelIntersectionSeparates`, P1 construction, `0` axioms):**
any two channels `(p₁, p₂)` whose kernel intersection is the diagonal (`p₁ x = p₁ y → p₂ x = p₂ y → x = y`)
jointly determine every target property via the product `(p₁ x, p₂ x)` (see `binaryMinimalityWitness`
for a finite witness where each individual channel is strictly non-injective). -/
@[pillar P1 construction, refines Dao.Core.Observation.wideningRefinesSeparates]
theorem binaryKernelIntersectionSeparates {S : Type u} {Q₁ : Type v} {Q₂ : Type w}
    (p₁ : S → Q₁) (p₂ : S → Q₂)
    (hTriv : ∀ x y : S, p₁ x = p₁ y → p₂ x = p₂ y → x = y) :
    (∀ x y : S, (p₁ x, p₂ x) = (p₁ y, p₂ y) → x = y) ∧
    (∀ (Val : Type u) (target : S → Val) (x y : S),
      (p₁ x, p₂ x) = (p₁ y, p₂ y) → target x = target y) := by
  have hPair : ∀ x y : S, (p₁ x, p₂ x) = (p₁ y, p₂ y) → x = y := by
    intro x y hEq
    exact hTriv x y (congrArg Prod.fst hEq) (congrArg Prod.snd hEq)
  refine ⟨hPair, fun Val target x y hEq => congrArg target (hPair x y hEq)⟩

/-- Four-element finite carrier for the `n = 2` binary minimality witness. -/
inductive QuadState where
  | q00
  | q01
  | q10
  | q11
  deriving BEq, DecidableEq

/-- First orthogonal binary channel on `QuadState`. -/
def quadChanA : QuadState → Bool
  | .q00 => false
  | .q01 => false
  | .q10 => true
  | .q11 => true

/-- Second orthogonal binary channel on `QuadState`. -/
def quadChanB : QuadState → Bool
  | .q00 => false
  | .q01 => true
  | .q10 => false
  | .q11 => true

/-- Exact paired readout `(quadChanA, quadChanB)` and its inverse decoder. -/
def quadDecode : Bool × Bool → QuadState
  | (false, false) => .q00
  | (false, true) => .q01
  | (true, false) => .q10
  | (true, true) => .q11

/-- **Minimal Binary Portability Witness (`binaryMinimalityWitness`, `0` axioms):**
on a 4-state carrier (`QuadState`), every single `Bool`-valued channel merges two distinct states
and fails faithful reconstruction, whereas the 2-channel pair `(quadChanA, quadChanB)` admits an
exact left inverse `quadDecode` even though each individual channel collapses 2-element fibers. -/
theorem binaryMinimalityWitness :
    (∀ f : QuadState → Bool, ∃ x y : QuadState, x ≠ y ∧ f x = f y) ∧
    (∀ f : QuadState → Bool, ∀ decode : Bool → QuadState, ¬ (∀ s, decode (f s) = s)) ∧
    ((∃ x y : QuadState, x ≠ y ∧ quadChanA x = quadChanA y) ∧
     (∃ x y : QuadState, x ≠ y ∧ quadChanB x = quadChanB y) ∧
     (∀ s : QuadState, quadDecode (quadChanA s, quadChanB s) = s)) := by
  have hColl : ∀ f : QuadState → Bool, ∃ x y : QuadState, x ≠ y ∧ f x = f y := by
    intro f
    cases h00 : f .q00 <;> cases h01 : f .q01 <;> cases h10 : f .q10
    · exact ⟨.q00, .q01, (fun h => QuadState.noConfusion h), h00.trans h01.symm⟩
    · exact ⟨.q00, .q01, (fun h => QuadState.noConfusion h), h00.trans h01.symm⟩
    · exact ⟨.q00, .q10, (fun h => QuadState.noConfusion h), h00.trans h10.symm⟩
    · exact ⟨.q01, .q10, (fun h => QuadState.noConfusion h), h01.trans h10.symm⟩
    · exact ⟨.q01, .q10, (fun h => QuadState.noConfusion h), h01.trans h10.symm⟩
    · exact ⟨.q00, .q10, (fun h => QuadState.noConfusion h), h00.trans h10.symm⟩
    · exact ⟨.q00, .q01, (fun h => QuadState.noConfusion h), h00.trans h01.symm⟩
    · exact ⟨.q00, .q01, (fun h => QuadState.noConfusion h), h00.trans h01.symm⟩
  refine ⟨hColl, fun f decode hInv => ?_, ?_⟩
  · rcases hColl f with ⟨x, y, hNe, hEq⟩
    exact hNe ((hInv x).symm.trans ((congrArg decode hEq).trans (hInv y)))
  · refine ⟨⟨.q00, .q01, (fun h => QuadState.noConfusion h), rfl⟩,
            ⟨.q00, .q10, (fun h => QuadState.noConfusion h), rfl⟩,
            fun s => ?_⟩
    cases s <;> rfl

/-! ## 2. Non-Commutative Headed Fibered Composition (`AB ≠ BA`) -/

/-- Three structural asymmetry axes distinguishing ordered pair `(a, b)` from `(b, a)`. -/
inductive AsymmetryKind where
  | baseSlice
  | processAttractor
  | interventionEmergence
  deriving BEq, DecidableEq

/-- Directed headed pair `(head, modifier)` tagged with its structural asymmetry kind. -/
structure HeadedPair (A : Type u) where
  kind : AsymmetryKind
  head : A
  modifier : A

/-- **Symmetric Product Blindness (`symmetricProductBlindToOrder`, P1 obstruction, `0` axioms):**
any commutative summary `sym` satisfying `sym x y = sym y x` merges swapped pairs and cannot
preserve any target distinguishing `(a, b)` from `(b, a)`. -/
@[pillar P1 obstruction, refines Dao.Core.Observation.agreeRefutesClosedCert]
theorem symmetricProductBlindToOrder {A : Type u} {Q : Type v} {Val : Type w}
    (sym : A → A → Q) (hComm : ∀ x y : A, sym x y = sym y x)
    (target : A × A → Val) {a b : A} (hDiff : target (a, b) ≠ target (b, a)) :
    ∀ decode : Q → Val, ¬ (∀ p : A × A, decode (sym p.1 p.2) = target p) := by
  intro decode hSound
  have h1 : decode (sym a b) = target (a, b) := hSound (a, b)
  have h2 : decode (sym b a) = target (b, a) := hSound (b, a)
  exact hDiff (h1.symm.trans ((congrArg decode (hComm a b)).trans h2))

/-- Concrete operational semantics for each structural asymmetry axis on `Bool × Bool`:
- `baseSlice`: projects onto the head/carrier base coordinate `b`;
- `processAttractor`: active transition (`a = true`) not yet absorbed at target (`b = false`), `a && !b`;
- `interventionEmergence`: projects onto the initiating/intervening agent `a`. -/
def evalHeadedAxis : AsymmetryKind → Bool → Bool → Bool
  | .baseSlice, _, b => b
  | .processAttractor, a, b => a && !b
  | .interventionEmergence, a, _ => a

/-- **Headed Composition Separates Swap (`headedCompositionSeparatesSwap`, P3 construction, `0` axioms):**
(1) All three axes (`baseSlice`, `processAttractor`, `interventionEmergence`) are pairwise
    operationally distinct on `Bool × Bool`;
(2) Each axis separates swapped inputs `(false, true)` from `(true, false)`;
(3) By contrast, any commutative summary `sym` collapses `(false, true)` and `(true, false)`. -/
@[pillar P3 construction]
theorem headedCompositionSeparatesSwap (k : AsymmetryKind) :
    (evalHeadedAxis .baseSlice false true ≠ evalHeadedAxis .interventionEmergence false true) ∧
    (evalHeadedAxis .processAttractor true true ≠ evalHeadedAxis .interventionEmergence true true) ∧
    (evalHeadedAxis .baseSlice true false ≠ evalHeadedAxis .processAttractor true false) ∧
    (evalHeadedAxis k false true ≠ evalHeadedAxis k true false) ∧
    (∀ sym : Bool → Bool → Bool, (∀ x y, sym x y = sym y x) →
      sym false true = sym true false) := by
  refine ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h,
    fun h => Bool.noConfusion h, ?_, fun sym hComm => hComm false true⟩
  cases k <;> exact fun h => Bool.noConfusion h

/-! ## 3. Conjugate Polarity Spanning vs. Narrowing & Constructive Negation -/

/-- **Narrowing and Spanning Duality (`narrowingAndSpanningDuality`, P4 construction, `0` axioms):**
for any two predicates `P, Q : S → Prop`, intersection-narrowing (`fun x => P x ∧ Q x`) is
contained in both `P` and `Q`, while union-spanning (`fun x => P x ∨ Q x`) contains both;
moreover, whenever `P` and `Q` each hold a witness excluded by the other, narrowing is strictly
smaller than `P` and strictly smaller than the spanned hull. -/
@[pillar P4 construction]
theorem narrowingAndSpanningDuality {S : Type u} (P Q : S → Prop) :
    (∀ x, (P x ∧ Q x) → P x) ∧
    (∀ x, (P x ∧ Q x) → Q x) ∧
    (∀ x, P x → (P x ∨ Q x)) ∧
    (∀ x, Q x → (P x ∨ Q x)) ∧
    (∀ a b : S, P a → ¬ Q a → Q b → ¬ P b →
      (∃ x, P x ∧ ¬ (P x ∧ Q x)) ∧
      (∃ y, (P y ∨ Q y) ∧ ¬ P y)) := by
  refine ⟨fun _ h => h.1, fun _ h => h.2, fun _ h => Or.inl h, fun _ h => Or.inr h, ?_⟩
  intro a b hPa hnQa hQb hnPb
  exact ⟨⟨a, hPa, fun hBoth => hnQa hBoth.2⟩, ⟨b, Or.inr hQb, hnPb⟩⟩

/-- Two-phase conjugate oscillation state: phase bit (`false`/`true`) plus conserved resource `Nat`. -/
structure ConjugatePhaseState where
  phase : Bool
  level : Nat
  deriving BEq, DecidableEq

/-- Monopolar step: drains 1 unit each step until 0, with no conjugate replenishment phase. -/
def monopolarStep : Nat → Nat
  | 0 => 0
  | n + 1 => n

/-- Conjugate two-phase step: phase `false` spends 1 unit and flips to `true`, while conjugate
phase `true` replenishes 1 unit and flips back to `false`. -/
def conjugateStep (s : ConjugatePhaseState) : ConjugatePhaseState :=
  if s.phase then ⟨false, s.level + 1⟩
  else match s.level with
    | 0 => ⟨false, 0⟩
    | k + 1 => ⟨true, k⟩

/-- Viability band for a balanced conjugate pair at baseline `r`: phase `false` holds `r + 1`,
conjugate phase `true` holds `r`. -/
def conjugateViableBand (r : Nat) (s : ConjugatePhaseState) : Prop :=
  (s.phase = false ∧ s.level = r + 1) ∨ (s.phase = true ∧ s.level = r)

/-- Iterated deterministic step. -/
def iterStep {S : Type u} (f : S → S) : Nat → S → S
  | 0, s => s
  | n + 1, s => iterStep f n (f s)

private theorem monopolarStep_iter (n : Nat) :
    ∀ k : Nat, k ≤ n → iterStep monopolarStep n k = 0 := by
  induction n with
  | zero =>
    intro k hk
    cases k with
    | zero => rfl
    | succ _ => exact False.elim (Nat.not_succ_le_zero _ hk)
  | succ m ih =>
    intro k hk
    cases k with
    | zero => exact ih 0 (Nat.zero_le m)
    | succ k' => exact ih k' (Nat.le_of_succ_le_succ hk)

/-- **Monopolar Exhaustion vs. Conjugate Viable Cycle (`monopolarFlowExhaustsWhileConjugateCycles`, P2 construction, `0` axioms):**
(1) A monopolar drain starting at `r + 1` reaches `0` within `r + 1` steps;
(2) By contrast, the conjugate two-phase pair preserves `conjugateViableBand r` in `Gfp` forever;
(3) Moreover, `level ≥ r` holds at every finite rollout step `t : Nat`. -/
@[pillar P2 construction, refines Dao.Core.Persistence.neutralPairGfpViability]
theorem monopolarFlowExhaustsWhileConjugateCycles (r : Nat) :
    (iterStep monopolarStep (r + 1) (r + 1) = 0) ∧
    (Gfp (guardBoxOp (fun s s' => s' = conjugateStep s) (fun s => r ≤ s.level))
      ⟨false, r + 1⟩) ∧
    (∀ t : Nat, r ≤ (iterStep conjugateStep t ⟨false, r + 1⟩).level) := by
  have hClosed : Closed (fun s s' => s' = conjugateStep s) (conjugateViableBand r) := by
    intro s hs s' hStep
    subst hStep
    rcases hs with ⟨hp, hl⟩ | ⟨hp, hl⟩
    · right
      cases s with
      | mk ph lv =>
        simp only at hp hl
        subst hp
        subst hl
        exact ⟨rfl, rfl⟩
    · left
      cases s with
      | mk ph lv =>
        simp only at hp hl
        subst hp
        subst hl
        exact ⟨rfl, rfl⟩
  have hSound : ∀ s, conjugateViableBand r s → r ≤ s.level := by
    intro s hs
    rcases hs with ⟨_, hl⟩ | ⟨_, hl⟩
    · exact hl ▸ Nat.le_succ r
    · exact hl ▸ Nat.le_refl r
  have hPost : PostFixed (guardBoxOp (fun s s' => s' = conjugateStep s) (fun s => r ≤ s.level))
      (conjugateViableBand r) :=
    (postFixedGuardBoxOpIff (fun s s' => s' = conjugateStep s) (fun s => r ≤ s.level)
      (conjugateViableBand r)).mpr ⟨hSound, hClosed⟩
  have hGfp : Gfp (guardBoxOp (fun s s' => s' = conjugateStep s) (fun s => r ≤ s.level))
      ⟨false, r + 1⟩ :=
    gfpGreatest hPost ⟨false, r + 1⟩ (Or.inl ⟨rfl, rfl⟩)
  have hIterBand : ∀ t : Nat, conjugateViableBand r (iterStep conjugateStep t ⟨false, r + 1⟩) := by
    intro t
    have hGen : ∀ s, conjugateViableBand r s → conjugateViableBand r (iterStep conjugateStep t s) := by
      induction t with
      | zero => intro s hs; exact hs
      | succ m ih =>
        intro s hs
        exact ih (conjugateStep s) (hClosed s hs (conjugateStep s) rfl)
    exact hGen ⟨false, r + 1⟩ (Or.inl ⟨rfl, rfl⟩)
  refine ⟨monopolarStep_iter (r + 1) (r + 1) (Nat.le_refl _),
    hGfp, fun t => hSound _ (hIterBand t)⟩

/-- Minimal two-phase transition system distinguishing a static polarity predicate `active`
from an operational return transition `returnStep` out of the inactive pole. -/
structure PhaseTransitionSystem where
  active : Bool → Prop
  returnStep : Bool → Bool → Prop

/-- System carrying the exact same `active`/`¬ active` split with zero return transition. -/
def deadNegSystem : PhaseTransitionSystem where
  active b := b = true
  returnStep _ _ := False

/-- Conjugate system with identical `active`/`¬ active` predicates plus a positive return step
from `false` back to `true`. -/
def liveConjugateSystem : PhaseTransitionSystem where
  active b := b = true
  returnStep s s' := s = false ∧ s' = true

/-- **Negation Does Not Spawn Conjugate Return (`negationDoesNotSpawnConjugate`, `0` axioms):**
`deadNegSystem` and `liveConjugateSystem` agree pointwise on both `active` and `¬ active`,
yet `liveConjugateSystem` realizes a positive return transition from `false` to an `active`
pole while `deadNegSystem` has none; hence no invariant `P` holding on `liveConjugateSystem`
and preserved under `(active, ¬ active)`-equivalence can entail conjugate return viability. -/
theorem negationDoesNotSpawnConjugate :
    (∀ b : Bool, deadNegSystem.active b ↔ liveConjugateSystem.active b) ∧
    (∀ b : Bool, (¬ deadNegSystem.active b) ↔ (¬ liveConjugateSystem.active b)) ∧
    (∃ s' : Bool, liveConjugateSystem.returnStep false s' ∧ liveConjugateSystem.active s') ∧
    (¬ ∃ s' : Bool, deadNegSystem.returnStep false s' ∧ deadNegSystem.active s') ∧
    (∀ P : PhaseTransitionSystem → Prop,
      P liveConjugateSystem →
      (∀ S₁ S₂ : PhaseTransitionSystem,
        (∀ b, S₁.active b ↔ S₂.active b) → P S₁ → P S₂) →
      ¬ (∀ S : PhaseTransitionSystem,
        P S → ∃ s' : Bool, S.returnStep false s' ∧ S.active s')) := by
  refine ⟨fun _ => Iff.rfl, fun _ => Iff.rfl, ⟨true, ⟨rfl, rfl⟩, rfl⟩, ?_, ?_⟩
  · rintro ⟨_, hFalse, _⟩
    exact hFalse
  · intro P hLive hInv hEntails
    have hDead : P deadNegSystem := hInv liveConjugateSystem deadNegSystem (fun _ => Iff.rfl) hLive
    rcases hEntails deadNegSystem hDead with ⟨_, hFalse, _⟩
    exact hFalse

/-! ## 4. Cross-Domain Conflict Re-Projection & Endogenous Axis Genesis -/

/-- A cross-domain conflict pair merged under a coarse stage `O`: `conflictA` and `conflictB`
share the same coarse observation `O.obs`, yet split `O.live conflictCtx` under a decidable probe. -/
structure ConflictReprojection (O : OntologyStage.{u}) : Type u where
  split : DynamicFiberSplit O
  inConflictClass : O.Obs → Bool
  flagged : inConflictClass (O.obs split.stateA) = true

/-- **Conflict Re-Projection Spawns Axis (`conflictReprojectionSpawnsAxis`, P4 construction, `0` axioms):**
lifting a `ConflictReprojection` through `Dao.Core.Openness.endogenousSigmaGenesis` generates a
verified `OpenDimExtension` that separates the conflict pair on a newly spawned coordinate while
conservatively preserving all existing invariants on `O`. -/
@[pillar P4 construction, refines Dao.Core.Openness.endogenousSigmaGenesis]
def conflictReprojectionSpawnsAxis {O : OntologyStage.{u}}
    (cr : ConflictReprojection O) :
    OpenDimExtension O (endogenousSigmaStage O cr.inConflictClass) :=
  endogenousSigmaGenesis cr.split cr.inConflictClass cr.flagged

/-- Finite `0`-axiom witness of conflict re-projection spawning a new axis without disturbing
unrelated states (`true` stays `PUnit` while the merged conflict class `false` spawns `ULift Bool`). -/
inductive ConflictCarriers where
  | poleSharp
  | poleShield
  | unrelatedStable
  deriving BEq, DecidableEq

private def conflictObs : ConflictCarriers → Bool
  | .poleSharp => false
  | .poleShield => false
  | .unrelatedStable => true

private def conflictProbe : ConflictCarriers → Bool
  | .poleSharp => true
  | .poleShield => false
  | .unrelatedStable => true

private def conflictStage : OntologyStage.{0} where
  State := ConflictCarriers
  Obs := Bool
  Ctx := PUnit
  obs := conflictObs
  live _ s := conflictProbe s = true

private def conflictFlagClass : Bool → Bool
  | false => true
  | true => false

private def conflictSplit : DynamicFiberSplit conflictStage where
  splitCtx := PUnit.unit
  probe := conflictProbe
  probeSound := fun _ => Iff.rfl
  stateA := ConflictCarriers.poleSharp
  stateB := ConflictCarriers.poleShield
  obsEq := rfl
  liveA := rfl
  notLiveB := fun h => Bool.noConfusion h

def conflictAxisWitness :
    OpenDimExtension conflictStage
      (endogenousSigmaStage conflictStage conflictFlagClass) :=
  conflictReprojectionSpawnsAxis
    { split := conflictSplit
      inConflictClass := conflictFlagClass
      flagged := rfl }

/-! ## 5. Composite Black-Boxing & Asymmetric Redundancy Margin -/

/-- A sealed composite collapses an internal pair `(primary, aux)` through an opaque quotient
`pack`, hiding internal divergence `(primary, aux₁)` vs `(primary, aux₂)` until unsealing. -/
structure CompositeSeal (A B Q : Type u) where
  pack : A × B → Q
  unpack : Q → Option (A × B)

/-- **Black-Box Seal Blinds Internal Drift (`blackBoxSealBlindsInternalDrift`, P1 obstruction, `0` axioms):**
whenever sealing merges two composites `(a, b₁)` and `(a, b₂)` that differ on an internal health
predicate `Healthy`, any `pack`-closed downstream certificate fails soundness/completeness, and
no `unpack` decoder can faithfully invert `pack` across both states. -/
@[pillar P1 obstruction, refines Dao.Core.Observation.agreeRefutesClosedCert]
theorem blackBoxSealBlindsInternalDrift {A B Q : Type u}
    (S : CompositeSeal A B Q) (Healthy : A × B → Prop)
    {a : A} {b₁ b₂ : B}
    (hSealEq : S.pack (a, b₁) = S.pack (a, b₂))
    (hH1 : Healthy (a, b₁)) (hnH2 : ¬ Healthy (a, b₂)) :
    (∀ cert : A × B → Prop,
      Closed (fun x y => S.pack x = S.pack y) cert →
      ¬ ((∀ u, Healthy u → cert u) ∧ (∀ u, cert u → Healthy u))) ∧
    (¬ ∀ p : A × B, S.unpack (S.pack p) = some p) := by
  refine ⟨fun cert hClosed =>
    (agreeRefutesClosedCert (Agree := fun x y => S.pack x = S.pack y)
      (PropU := Healthy) hSealEq hH1 hnH2 cert hClosed).2.2, fun hInv => ?_⟩
  have hEq : (some (a, b₁) : Option (A × B)) = some (a, b₂) :=
    (hInv (a, b₁)).symm.trans ((congrArg S.unpack hSealEq).trans (hInv (a, b₂)))
  cases hEq
  exact hnH2 hH1

/-- Three-state carrier modeling an intended target item, a homophonous/noisy distractor outside
the domain frame, and a third distinct item inside the same coarse distractor frame. -/
inductive FrameItem where
  | targetA
  | distractorB
  | neutralC
  deriving BEq, DecidableEq

inductive PrimarySignal where
  | sig0
  | sig1
  | sig2
  deriving BEq, DecidableEq

/-- Exact noiseless primary signal (`sig0, sig1, sig2`): separates all three items without companion framing. -/
def exactPrimary : FrameItem → PrimarySignal
  | .targetA => .sig0
  | .distractorB => .sig1
  | .neutralC => .sig2

/-- Degraded/homophonous primary signal: collapses `targetA` and `distractorB` onto `sig0`. -/
def noisyPrimary : FrameItem → PrimarySignal
  | .targetA => .sig0
  | .distractorB => .sig0
  | .neutralC => .sig1

/-- Strictly coarser asymmetric companion frame (`true` for target domain, `false` otherwise):
adds zero separation when `exactPrimary` is intact and collapses `distractorB` with `neutralC`
on its own, yet rescues `targetA` when paired with `noisyPrimary`. -/
def domainFrame : FrameItem → Bool
  | .targetA => true
  | .distractorB => false
  | .neutralC => false

def framedDecode : PrimarySignal × Bool → Option FrameItem
  | (.sig0, true) => some .targetA
  | (.sig0, false) => some .distractorB
  | (.sig1, false) => some .neutralC
  | (.sig1, true) => none
  | (.sig2, _) => none

/-- **Asymmetric Companion Margin (`asymmetricCompanionPreservesRecovery`, P2 construction, `0` axioms):**
(1) In noiseless mode, `exactPrimary` already separates `targetA`, `distractorB`, and `neutralC`;
(2) Under degradation, `noisyPrimary` collides `targetA` with `distractorB`, while the coarse
    companion `domainFrame` alone collides `distractorB` with `neutralC`;
(3) Pairing the degraded primary signal with the coarser asymmetric companion `(noisyPrimary s, domainFrame s)`
    recovers every `s : FrameItem` losslessly (`framedDecode (...) = some s`). -/
@[pillar P2 construction]
theorem asymmetricCompanionPreservesRecovery :
    (∀ x y : FrameItem, exactPrimary x = exactPrimary y → x = y) ∧
    (noisyPrimary .targetA = noisyPrimary .distractorB) ∧
    (domainFrame .distractorB = domainFrame .neutralC) ∧
    (∀ s : FrameItem, framedDecode (noisyPrimary s, domainFrame s) = some s) := by
  refine ⟨fun x y h => ?_, rfl, rfl, fun s => ?_⟩
  · cases x <;> cases y <;> first | rfl | exact PrimarySignal.noConfusion h
  · cases s <;> rfl

end Dao.Core.CompoundDynamics
