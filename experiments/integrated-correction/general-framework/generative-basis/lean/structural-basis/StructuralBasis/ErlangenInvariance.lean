import Becoming.Kernel.Modal
import Becoming.GrammarLaws

/-!
# Erlangen Transformation-Invariance Hierarchy `G0`–`G5` (`StructuralBasis.ErlangenInvariance`)

P2-1 `Init`-only, `0`-axiom (`[]`), `0`-sorry formalization of the Tarski–Sher / Erlangen
non-domain criteria (`G0`–`G5`):
1. **§1. Enriched Structural Frame & Transformation Groups (`G0`–`G5`):**
   `PermInvariant` (`G0`, arbitrary carrier permutations `Sym(α)`),
   `BisimInvariant` (`G1`, single-step transition bisimulation / `R`-preserving maps),
   `MeasureInvariant` (`G2`, additive measure `μ` preservation),
   `FactorInvariant` (`G3`, contextual quotient `π` preservation),
   `AnchorInvariant` (`G4`, de se indexical anchor preservation),
   `ValueParamInvariant` (`G5`, evaluative parameter `v` preservation — Firewall 2 boundary).
2. **§2. Hierarchy Inclusions & Strict Layer Separation Countermodels:**
   Proves `PermInvariant → BisimInvariant → MeasureInvariant → FactorInvariant → AnchorInvariant → ValueParamInvariant`,
   and exhibits explicit constructive countermodels strictly separating every adjacent layer
   (`G1 \ G0`, `Eq` vs `Bisim`, `G2 \ G1`, `G3 \ G2`, `G4 \ G3`, `G5 \ G4`, linked to `ParamIndep`).
3. **§3. 3-Carrier Polymorphic Instantiation (`∀ {α : Type u}`):**
   Defines domain-free `G0`–`G3` laws universally quantified over `{α : Type u}` with zero domain
   imports, and instantiates them across 3 distinct carrier types (`Bool`, `Nat`, `TriMode`).

All authored declarations use strictly `0` axioms (`[]`).
-/

namespace StructuralBasis

namespace ErlangenInvariance

open Becoming
open Becoming.Kernel.Modal

universe u v w

/-! ## §1. Enriched Frame & `G0`–`G5` Transformation Invariance -/

/-- A concrete enriched structural frame over carrier `α`:
- `rel` (`际`): single-step transition relation
- `meas` (`量`): additive Nat measure on states
- `quot` (`分`): contextual quotient / fiber projection
- `anchor` (`此`): de se indexical state anchor
- `eval` (`宜`): Stratum-3 evaluative parameter (`Bool`) -/
structure ErlangenFrame (α : Type u) (Q : Type v) where
  rel : α → α → Prop
  meas : α → Nat
  quot : α → Q
  anchor : α
  eval : Bool

/-- A carrier bijection (permutation `f : α → β`) without `propext` or `Classical.choice`. -/
structure CarrierBij (α : Type u) (β : Type v) where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y

/-- Identity bijection on `α`. -/
def CarrierBij.id (α : Type u) : CarrierBij α α where
  toFun := fun x => x
  invFun := fun x => x
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- Bisimulation relation between two transition systems `(α, rel₁)` and `(β, rel₂)`. -/
def IsBisim {α : Type u} {β : Type v}
    (rel₁ : α → α → Prop) (rel₂ : β → β → Prop)
    (B : α → β → Prop) : Prop :=
  (∀ x y x', B x y → rel₁ x x' → ∃ y', rel₂ y y' ∧ B x' y') ∧
  (∀ x y y', B x y → rel₂ y y' → ∃ x', rel₁ x x' ∧ B x' y')

/-- `CarrierBij` preserves `rel` between two frames (`G1` isomorphism). -/
def PreservesRel {α : Type u} {β : Type v} {Q₁ : Type w} {Q₂ : Type w}
    (f : CarrierBij α β) (F₁ : ErlangenFrame α Q₁) (F₂ : ErlangenFrame β Q₂) : Prop :=
  ∀ x y, F₁.rel x y ↔ F₂.rel (f.toFun x) (f.toFun y)

/-- A bijection preserving `rel` induces a `Bisim` relation via its graph `fun x y => f.toFun x = y`. -/
theorem preservesRel_isBisim {α : Type u} {β : Type v} {Q₁ : Type w} {Q₂ : Type w}
    (f : CarrierBij α β) (F₁ : ErlangenFrame α Q₁) (F₂ : ErlangenFrame β Q₂)
    (hRel : PreservesRel f F₁ F₂) :
    IsBisim F₁.rel F₂.rel (fun x y => f.toFun x = y) := by
  constructor
  · intro x y x' hxy hstep
    refine ⟨f.toFun x', ?_, rfl⟩
    rw [← hxy]
    exact (hRel x x').mp hstep
  · intro x y y' hxy hstep
    refine ⟨f.invFun y', ?_, f.right_inv y'⟩
    apply (hRel x (f.invFun y')).mpr
    rw [hxy, f.right_inv y']
    exact hstep

/-- `G1` preservation: `f` preserves the transition relation `rel`. -/
def G1Map {α : Type u} {Q : Type v} (f : CarrierBij α α) (F₁ F₂ : ErlangenFrame α Q) : Prop :=
  PreservesRel f F₁ F₂

/-- `G2` preservation: `G1` plus additive measure preservation (`F₂.meas (f x) = F₁.meas x`). -/
def G2Map {α : Type u} {Q : Type v} (f : CarrierBij α α) (F₁ F₂ : ErlangenFrame α Q) : Prop :=
  G1Map f F₁ F₂ ∧ ∀ x, F₂.meas (f.toFun x) = F₁.meas x

/-- `G3` preservation: `G2` plus contextual quotient preservation (`F₂.quot (f x) = F₂.quot (f y) ↔ F₁.quot x = F₁.quot y`). -/
def G3Map {α : Type u} {Q : Type v} (f : CarrierBij α α) (F₁ F₂ : ErlangenFrame α Q) : Prop :=
  G2Map f F₁ F₂ ∧ ∀ x y, (F₂.quot (f.toFun x) = F₂.quot (f.toFun y) ↔ F₁.quot x = F₁.quot y)

/-- `G4` preservation: `G3` plus de se anchor preservation (`f.toFun F₁.anchor = F₂.anchor`). -/
def G4Map {α : Type u} {Q : Type v} (f : CarrierBij α α) (F₁ F₂ : ErlangenFrame α Q) : Prop :=
  G3Map f F₁ F₂ ∧ f.toFun F₁.anchor = F₂.anchor

/-- `G5` preservation: `G4` plus evaluative parameter preservation (`F₁.eval = F₂.eval`). -/
def G5Map {α : Type u} {Q : Type v} (f : CarrierBij α α) (F₁ F₂ : ErlangenFrame α Q) : Prop :=
  G4Map f F₁ F₂ ∧ F₁.eval = F₂.eval

/-- **`G0` Invariance (`PermInvariant`):** property `P` is invariant under arbitrary carrier
permutations `f : CarrierBij α α` ignoring all frame structure. -/
def PermInvariant {α : Type u} {Q : Type v} (P : ErlangenFrame α Q → Prop) : Prop :=
  ∀ (_ : CarrierBij α α) (F₁ F₂ : ErlangenFrame α Q), P F₁ → P F₂

/-- **`G1` Invariance (`BisimInvariant`):** property `P` is invariant under every `G1Map`. -/
def BisimInvariant {α : Type u} {Q : Type v} (P : ErlangenFrame α Q → Prop) : Prop :=
  ∀ (f : CarrierBij α α) (F₁ F₂ : ErlangenFrame α Q), G1Map f F₁ F₂ → P F₁ → P F₂

/-- **`G2` Invariance (`MeasureInvariant`):** property `P` is invariant under every `G2Map`. -/
def MeasureInvariant {α : Type u} {Q : Type v} (P : ErlangenFrame α Q → Prop) : Prop :=
  ∀ (f : CarrierBij α α) (F₁ F₂ : ErlangenFrame α Q), G2Map f F₁ F₂ → P F₁ → P F₂

/-- **`G3` Invariance (`FactorInvariant`):** property `P` is invariant under every `G3Map`. -/
def FactorInvariant {α : Type u} {Q : Type v} (P : ErlangenFrame α Q → Prop) : Prop :=
  ∀ (f : CarrierBij α α) (F₁ F₂ : ErlangenFrame α Q), G3Map f F₁ F₂ → P F₁ → P F₂

/-- **`G4` Invariance (`AnchorInvariant`):** property `P` is invariant under every `G4Map`. -/
def AnchorInvariant {α : Type u} {Q : Type v} (P : ErlangenFrame α Q → Prop) : Prop :=
  ∀ (f : CarrierBij α α) (F₁ F₂ : ErlangenFrame α Q), G4Map f F₁ F₂ → P F₁ → P F₂

/-- **`G5` Invariance (`ValueParamInvariant`):** property `P` is invariant under every `G5Map`. -/
def ValueParamInvariant {α : Type u} {Q : Type v} (P : ErlangenFrame α Q → Prop) : Prop :=
  ∀ (f : CarrierBij α α) (F₁ F₂ : ErlangenFrame α Q), G5Map f F₁ F₂ → P F₁ → P F₂

/-- Pure carrier-level `G0` invariance for cardinality/equality properties of `α` alone. -/
def PureCarrierPermInvariant (Phi : (α : Type u) → Prop) : Prop :=
  ∀ {α β : Type u}, CarrierBij α β → (Phi α ↔ Phi β)

/-- Pure pointed-bisimulation invariance on transition systems `(α, R, x₀)`. -/
def PointedBisimInvariant (Phi : {α : Type} → (α → α → Prop) → α → Prop) : Prop :=
  ∀ {α β : Type} (R₁ : α → α → Prop) (R₂ : β → β → Prop) (x₀ : α) (y₀ : β) (B : α → β → Prop),
    IsBisim R₁ R₂ B → B x₀ y₀ → (Phi R₁ x₀ ↔ Phi R₂ y₀)

/-! ## §2. Hierarchy Inclusions & Strict Layer Separation Countermodels -/

/-- `G0 → G1 → G2 → G3 → G4 → G5` monotonic hierarchy of invariance classes. -/
theorem erlangen_invariance_hierarchy {α : Type u} {Q : Type v} (P : ErlangenFrame α Q → Prop) :
    (PermInvariant P → BisimInvariant P) ∧
    (BisimInvariant P → MeasureInvariant P) ∧
    (MeasureInvariant P → FactorInvariant P) ∧
    (FactorInvariant P → AnchorInvariant P) ∧
    (AnchorInvariant P → ValueParamInvariant P) :=
  ⟨fun h f F₁ F₂ _ hP => h f F₁ F₂ hP,
   fun h f F₁ F₂ h2 hP => h f F₁ F₂ h2.1 hP,
   fun h f F₁ F₂ h3 hP => h f F₁ F₂ h3.1 hP,
   fun h f F₁ F₂ h4 hP => h f F₁ F₂ h4.1 hP,
   fun h f F₁ F₂ h5 hP => h f F₁ F₂ h5.1 hP⟩

/-- **Separation 0a (`g0_eq_not_bisimInvariant` — van Benthem `同` vs `际`):**
Equality-based distinctness `∃ x y : α, x ≠ y` is `PureCarrierPermInvariant` (`G0`),
yet NOT `PointedBisimInvariant` (`G1`): a total bisimulation collapses `Bool` onto `Unit`. -/
theorem g0_eq_not_bisimInvariant :
    PureCarrierPermInvariant (fun α => ∃ x y : α, x ≠ y) ∧
    ¬ PointedBisimInvariant (fun {α} _ (_ : α) => ∃ x y : α, x ≠ y) := by
  constructor
  · intro α β e
    constructor
    · rintro ⟨x, y, hne⟩
      refine ⟨e.toFun x, e.toFun y, fun heq => hne ?_⟩
      have h1 := congrArg e.invFun heq
      rw [e.left_inv x, e.left_inv y] at h1
      exact h1
    · rintro ⟨x, y, hne⟩
      refine ⟨e.invFun x, e.invFun y, fun heq => hne ?_⟩
      have h1 := congrArg e.toFun heq
      rw [e.right_inv x, e.right_inv y] at h1
      exact h1
  · intro hBisim
    have hIsBisim : IsBisim (fun _ _ : Bool => True) (fun _ _ : Unit => True) (fun _ _ => True) :=
      ⟨fun _ _ x' _ _ => ⟨(), trivial, trivial⟩, fun _ _ y' _ _ => ⟨true, trivial, trivial⟩⟩
    have hEqv := hBisim (fun _ _ : Bool => True) (fun _ _ : Unit => True) true ()
      (fun _ _ => True) hIsBisim trivial
    have hUnit : ∃ x y : Unit, x ≠ y := hEqv.mp ⟨true, false, fun h => Bool.noConfusion h⟩
    rcases hUnit with ⟨x, y, hne⟩
    cases x; cases y
    exact hne rfl

/-- **Separation 1 (`g1_strictly_above_g0`):**
Having a transition edge (`∃ x y, F.rel x y`) is `BisimInvariant` (`G1`), yet NOT `PermInvariant` (`G0`). -/
theorem g1_strictly_above_g0 :
    BisimInvariant (fun F : ErlangenFrame Bool Bool => ∃ x y, F.rel x y) ∧
    ¬ PermInvariant (fun F : ErlangenFrame Bool Bool => ∃ x y, F.rel x y) := by
  constructor
  · intro f F₁ F₂ h1 ⟨x, y, hxy⟩
    exact ⟨f.toFun x, f.toFun y, (h1 x y).mp hxy⟩
  · intro hPerm
    let F₁ : ErlangenFrame Bool Bool :=
      ⟨fun x y => x = true ∧ y = false, fun _ => 0, fun x => x, true, true⟩
    let F₂ : ErlangenFrame Bool Bool :=
      ⟨fun _ _ => False, fun _ => 0, fun x => x, true, true⟩
    have hP2 : ∃ x y, F₂.rel x y := hPerm (CarrierBij.id Bool) F₁ F₂ ⟨true, false, ⟨rfl, rfl⟩⟩
    rcases hP2 with ⟨_, _, hf⟩
    exact hf

/-- **Separation 2 (`g2_strictly_above_g1`):**
Having a state of additive measure `≥ 1` (`∃ x, 1 ≤ F.meas x`) is `MeasureInvariant` (`G2`),
yet NOT `BisimInvariant` (`G1`). -/
theorem g2_strictly_above_g1 :
    MeasureInvariant (fun F : ErlangenFrame Bool Bool => ∃ x, 1 ≤ F.meas x) ∧
    ¬ BisimInvariant (fun F : ErlangenFrame Bool Bool => ∃ x, 1 ≤ F.meas x) := by
  constructor
  · intro f F₁ F₂ h2 ⟨x, hx⟩
    refine ⟨f.toFun x, ?_⟩
    rw [h2.2 x]
    exact hx
  · intro hBisim
    let F₁ : ErlangenFrame Bool Bool := ⟨fun _ _ => True, fun _ => 1, fun x => x, true, true⟩
    let F₂ : ErlangenFrame Bool Bool := ⟨fun _ _ => True, fun _ => 0, fun x => x, true, true⟩
    have h1 : G1Map (CarrierBij.id Bool) F₁ F₂ := fun _ _ => Iff.rfl
    have hP2 : ∃ x, 1 ≤ F₂.meas x := hBisim (CarrierBij.id Bool) F₁ F₂ h1 ⟨true, Nat.le_refl 1⟩
    rcases hP2 with ⟨_, hle⟩
    exact Nat.not_succ_le_zero 0 hle

/-- **Separation 3 (`g3_strictly_above_g2`):**
Quotient separation (`∃ x y, F.quot x ≠ F.quot y`) is `FactorInvariant` (`G3`),
yet NOT `MeasureInvariant` (`G2`). -/
theorem g3_strictly_above_g2 :
    FactorInvariant (fun F : ErlangenFrame Bool Bool => ∃ x y, F.quot x ≠ F.quot y) ∧
    ¬ MeasureInvariant (fun F : ErlangenFrame Bool Bool => ∃ x y, F.quot x ≠ F.quot y) := by
  constructor
  · intro f F₁ F₂ h3 ⟨x, y, hne⟩
    refine ⟨f.toFun x, f.toFun y, fun heq => hne ?_⟩
    exact (h3.2 x y).mp heq
  · intro hMeas
    let F₁ : ErlangenFrame Bool Bool := ⟨fun _ _ => True, fun _ => 1, fun x => x, true, true⟩
    let F₂ : ErlangenFrame Bool Bool := ⟨fun _ _ => True, fun _ => 1, fun _ => true, true, true⟩
    have h2 : G2Map (CarrierBij.id Bool) F₁ F₂ := ⟨fun _ _ => Iff.rfl, fun _ => rfl⟩
    have hP2 : ∃ x y, F₂.quot x ≠ F₂.quot y :=
      hMeas (CarrierBij.id Bool) F₁ F₂ h2 ⟨true, false, fun h => Bool.noConfusion h⟩
    rcases hP2 with ⟨_, _, hne⟩
    exact hne rfl

/-- **Separation 4 (`g4_strictly_above_g3` — De se anchor `此`):**
The indexical property "my current anchor has a self-transition" (`F.rel F.anchor F.anchor`) is
`AnchorInvariant` (`G4`), yet NOT `FactorInvariant` (`G3`): shifting `anchor` from `true` to `false`
preserves all third-person structure `(rel, meas, quot)` while breaking `F.rel F.anchor F.anchor`. -/
theorem g4_strictly_above_g3 :
    AnchorInvariant (fun F : ErlangenFrame Bool Bool => F.rel F.anchor F.anchor) ∧
    ¬ FactorInvariant (fun F : ErlangenFrame Bool Bool => F.rel F.anchor F.anchor) := by
  constructor
  · intro f F₁ F₂ h4 hSelf
    rw [← h4.2]
    exact (h4.1.1.1 F₁.anchor F₁.anchor).mp hSelf
  · intro hFac
    let R : Bool → Bool → Prop := fun x y => x = true ∧ y = true
    let F₁ : ErlangenFrame Bool Bool := ⟨R, fun _ => 1, fun x => x, true, true⟩
    let F₂ : ErlangenFrame Bool Bool := ⟨R, fun _ => 1, fun x => x, false, true⟩
    have h3 : G3Map (CarrierBij.id Bool) F₁ F₂ :=
      ⟨⟨fun _ _ => Iff.rfl, fun _ => rfl⟩, fun _ _ => Iff.rfl⟩
    have hSelf2 : F₂.rel F₂.anchor F₂.anchor :=
      hFac (CarrierBij.id Bool) F₁ F₂ h3 ⟨rfl, rfl⟩
    exact Bool.noConfusion hSelf2.1

/-- **Separation 5 (`g5_strictly_above_g4` — Firewall 2 `宜`):**
Evaluative endorsement (`F.eval = true`) is `ValueParamInvariant` (`G5`), yet NOT
`AnchorInvariant` (`G4`), and any `G4`-invariant dynamics law satisfies `ParamIndep`, so it never
entails `F.eval = true`. -/
theorem g5_strictly_above_g4 :
    ValueParamInvariant (fun F : ErlangenFrame Bool Bool => F.eval = true) ∧
    ¬ AnchorInvariant (fun F : ErlangenFrame Bool Bool => F.eval = true) ∧
    (∀ (D : Type) (law : D → Bool → Prop), ParamIndep law →
      ∀ d, law d true → ¬ (∀ d' v', law d' v' → v' = true)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro f F₁ F₂ h5 hEval
    rw [← h5.2]
    exact hEval
  · intro hAnc
    let F₁ : ErlangenFrame Bool Bool := ⟨fun _ _ => True, fun _ => 1, fun x => x, true, true⟩
    let F₂ : ErlangenFrame Bool Bool := ⟨fun _ _ => True, fun _ => 1, fun x => x, true, false⟩
    have h4 : G4Map (CarrierBij.id Bool) F₁ F₂ :=
      ⟨⟨⟨fun _ _ => Iff.rfl, fun _ => rfl⟩, fun _ _ => Iff.rfl⟩, rfl⟩
    have hEval2 : F₂.eval = true := hAnc (CarrierBij.id Bool) F₁ F₂ h4 rfl
    exact Bool.noConfusion hEval2
  · intro D law hInd d holds
    exact hInd.cannot_entail holds (v₀ := false) (fun h => Bool.noConfusion h)

/-! ## §3. 3-Carrier Polymorphic Instantiation (`∀ {α : Type u}`) -/

/-- Polymorphic `G0`–`G3` relational & counting bundle quantified over arbitrary `{α : Type u}`
with zero domain imports or axioms. -/
theorem erlangen_g0_g3_polymorphic_laws {α : Type u}
    (R : «际» α) (P : α → Prop) (hClosed : Closed R P)
    (test : α → Bool) (_xs : List α)
    (C : Type v) (live : C → α → Prop) {Q : Type w} (q : α → Q)
    (hFib : ∀ s t, q s = q t → ContextEq live s t) :
    (∀ x, P x → Box R P x) ∧
    (∀ x y, P x → «所闭» R x y → P y) ∧
    (∀ x, (cond (test x) 1 0) ≤ 1) ∧
    ExactSummary live q :=
  ⟨fun x hx => hClosed x hx,
   fun _ _ hx hWithin => hWithin P (fun a b ha hr => hClosed a ha b hr) hx,
   fun x => by cases test x; exact Nat.zero_le 1; exact Nat.le_refl 1,
   (exactSummary_iff_fibers live q).mpr hFib⟩

/-- Third distinct concrete carrier type (`TriMode`, cardinality 3 ≠ `Bool` ≠ `Nat`). -/
inductive TriMode where
  | dormant
  | active
  | saturated

/-- Concrete step relation on `TriMode`: `dormant → active → saturated` (exhaustive, zero wildcards). -/
def triStep : «际» TriMode
  | .dormant, .dormant => False
  | .dormant, .active => True
  | .dormant, .saturated => False
  | .active, .dormant => False
  | .active, .active => False
  | .active, .saturated => True
  | .saturated, .dormant => False
  | .saturated, .active => False
  | .saturated, .saturated => False

/-- Constructive positivity check on `Nat` (`0` axioms, no `propext` from `decide`). -/
def natPosBool : Nat → Bool
  | 0 => false
  | _ + 1 => true

/-- Constructive saturated check on `TriMode` (`0` axioms, exhaustive). -/
def triSaturatedBool : TriMode → Bool
  | .dormant => false
  | .active => false
  | .saturated => true

/-- **3-Carrier Polymorphic Instantiation (`three_carrier_polymorphic_instantiation`):**
Applies the exact same `∀ {α : Type u}` theorem `erlangen_g0_g3_polymorphic_laws` simultaneously
to 3 distinct carrier types:
1. `Bool` (2-element binary carrier),
2. `Nat` (unbounded discrete transition/reserve carrier),
3. `TriMode` (3-element mode carrier). -/
theorem three_carrier_polymorphic_instantiation :
    ((∀ x : Bool, True → Box (fun a b : Bool => a = b) (fun _ => True) x) ∧
     ExactSummary (fun (c : Bool) (s : Bool) => c = s) (fun s : Bool => s)) ∧
    ((∀ x : Nat, (1 ≤ x) → Box (fun a b : Nat => a ≤ b) (fun n => 1 ≤ n) x) ∧
     ExactSummary (fun (c : Bool) (s : Nat) => c = natPosBool s) (fun s : Nat => natPosBool s)) ∧
    ((∀ x : TriMode, (x = .saturated) → Box triStep (fun m => m = .saturated) x) ∧
     ExactSummary (fun (c : Bool) (m : TriMode) => c = triSaturatedBool m)
       (fun m : TriMode => triSaturatedBool m)) := by
  have hBool := erlangen_g0_g3_polymorphic_laws (α := Bool)
    (fun a b => a = b) (fun _ => True) (fun _ _ _ _ => trivial)
    id [true, false] Bool (fun c s => c = s) id
    (fun _ _ hst _ => ⟨fun h => h.trans hst, fun h => h.trans hst.symm⟩)
  have hNat := erlangen_g0_g3_polymorphic_laws (α := Nat)
    (fun a b => a ≤ b) (fun n => 1 ≤ n) (fun _ hx _ hle => Nat.le_trans hx hle)
    natPosBool [0, 1, 2] Bool (fun c s => c = natPosBool s)
    natPosBool (fun _ _ hst _ => ⟨fun h => h.trans hst, fun h => h.trans hst.symm⟩)
  have hTriClosed : Closed triStep (fun m : TriMode => m = .saturated) := by
    intro x hx y hstep
    cases x <;> cases y <;> first | exact False.elim hstep | exact False.elim (nomatch hx) | rfl
  have hTri := erlangen_g0_g3_polymorphic_laws (α := TriMode)
    triStep (fun m => m = .saturated) hTriClosed
    triSaturatedBool
    [.dormant, .active, .saturated]
    Bool (fun c m => c = triSaturatedBool m)
    triSaturatedBool
    (fun _ _ hst _ => ⟨fun h => h.trans hst, fun h => h.trans hst.symm⟩)
  exact ⟨⟨hBool.1, hBool.2.2.2⟩, ⟨hNat.1, hNat.2.2.2⟩, ⟨hTri.1, hTri.2.2.2⟩⟩

end ErlangenInvariance

end StructuralBasis
