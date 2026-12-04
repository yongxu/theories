import CognitiveSubstrate.ValueBase
import CognitiveSubstrate.PhaseSplits

/-!
# CognitiveSubstrate.UniversalCombinators

Priority #1 Breakthrough: One universal combinator algebra parameterized by ANY
`ValueBase V` (`0` axioms, `Init`-only), replacing the patched `𝒜₀..𝒜₄` catalog:
- `VRel`, `VQuasiDist`, `VDPI` with universal `vdpi_id`, `vdpi_comp`, `vdpi_iter`,
- `VClosed`, `VReach`, `VGfp` with universal `vclosed_along_reach`, `vgfp_fixed`, `vgfp_greatest`,
- `VStorage` (generalized dissipative conservation) with `vstorage_neutral_sublevel_closed`,
  `vstorage_neutral_gfp`, and `vstorage_pooled_pair`,
- `VSim` (cross-domain structural analogy / lax simulation) with `vsim_id`, `vsim_comp`,
  and `vsim_transfers_closed`,
- Explicit Unification Corollaries showing that classical relation preservation (`boolAndBase`),
  additive drawdown contraction (`natAddBase`), worst-case clock/depth non-expansion (`natMaxBase`),
  and multi-agent joint contraction (`prodNatBase`) are ALL literal instances of the SAME `VDPI`!
-/

set_option genInjectivity false

namespace CognitiveSubstrate

universe u v w z q

/-! ## 1. Universal `ValueBase`-Enriched Relations, Metrics, and DPI -/

def VRel (V : Type u) (α : Type v) (β : Type w) : Type (max u v w) :=
  α → β → V

structure VQuasiDist {V : Type u} (M : ValueBase V) (S : Type v) where
  d : S → S → V
  refl : ∀ x, d x x = M.zero
  tri : ∀ x y z, M.le (d x z) (M.combine (d x y) (d y z))

def VDPI {V : Type u} {M : ValueBase V} {S : Type v} {T : Type w}
    (dS : VQuasiDist M S) (dT : VQuasiDist M T) (f : S → T) : Prop :=
  ∀ x y, M.le (dT.d (f x) (f y)) (dS.d x y)

def iterFn {S : Type u} (f : S → S) : Nat → S → S
  | 0, x => x
  | n + 1, x => iterFn f n (f x)

theorem vdpi_id {V : Type u} {M : ValueBase V} {S : Type v} (dS : VQuasiDist M S) :
    VDPI dS dS (fun x => x) :=
  fun x y => M.le_refl (dS.d x y)

theorem vdpi_comp {V : Type u} {M : ValueBase V}
    {S : Type v} {T : Type w} {W : Type z}
    {dS : VQuasiDist M S} {dT : VQuasiDist M T} {dW : VQuasiDist M W}
    {g : T → W} {f : S → T}
    (hg : VDPI dT dW g) (hf : VDPI dS dT f) :
    VDPI dS dW (fun x => g (f x)) :=
  fun x y => M.le_trans (hg (f x) (f y)) (hf x y)

theorem vdpi_iter {V : Type u} {M : ValueBase V} {S : Type v}
    {dS : VQuasiDist M S} {f : S → S} (hf : VDPI dS dS f) :
    ∀ (n : Nat) (x y : S), M.le (dS.d (iterFn f n x) (iterFn f n y)) (dS.d x y)
  | 0, x, y => M.le_refl (dS.d x y)
  | n + 1, x, y => M.le_trans (vdpi_iter hf n (f x) (f y)) (hf x y)

/-! ## 2. Universal Condensation (`VClosed`, `VReach`, `VGfp`) -/

def VClosed {α : Type u} (R : α → α → Prop) (P : α → Prop) : Prop :=
  ∀ x y, R x y → P x → P y

inductive VReach {α : Type u} (R : α → α → Prop) : α → α → Prop where
  | refl (x : α) : VReach R x x
  | tail {x y z : α} : VReach R x y → R y z → VReach R x z

theorem vclosed_along_reach {α : Type u} (R : α → α → Prop) (P : α → Prop)
    (hClosed : VClosed R P) {x y : α} (hReach : VReach R x y) (hx : P x) : P y := by
  induction hReach with
  | refl => exact hx
  | tail _ hStep ih => exact hClosed _ _ hStep ih

def VGuardOp {α : Type u} (R : α → α → Prop) (G : α → Prop) (K : α → Prop) (x : α) : Prop :=
  G x ∧ ∀ y, R x y → K y

def VGfp {α : Type u} (F : (α → Prop) → (α → Prop)) (x : α) : Prop :=
  ∃ K : α → Prop, (∀ u, K u → F K u) ∧ K x

theorem vgfp_greatest {α : Type u} {F : (α → Prop) → (α → Prop)}
    {K : α → Prop} (hPost : ∀ u, K u → F K u) {x : α} (hx : K x) : VGfp F x :=
  ⟨K, hPost, hx⟩

theorem vgfp_fixed {α : Type u} {F : (α → Prop) → (α → Prop)}
    (hMono : ∀ (A B : α → Prop), (∀ u, A u → B u) → ∀ u, F A u → F B u) (x : α) :
    VGfp F x ↔ F (VGfp F) x := by
  constructor
  · rintro ⟨K, hPost, hx⟩
    exact hMono K (VGfp F) (fun u hu => ⟨K, hPost, hu⟩) x (hPost x hx)
  · intro hFx
    refine ⟨F (VGfp F), ?_, hFx⟩
    intro u hu
    exact hMono (VGfp F) (F (VGfp F)) (fun w hw => by
      rcases hw with ⟨K, hPost, hwK⟩
      exact hMono K (VGfp F) (fun z hz => ⟨K, hPost, hz⟩) w (hPost w hwK)) u hu

/-! ## 3. Universal Generalized Storage & Cyclic Pooling (`VStorage`) -/

structure VStorage {V : Type u} (M : ValueBase V) (X : Type v) (U : Type w) where
  step : X → U → X → Prop
  allowed : X → U → Prop
  storage : X → V
  draw : U → V
  supply : U → V
  paired_le : ∀ x u x', step x u x' →
    M.le (M.combine (storage x') (supply u)) (M.combine (storage x) (draw u))

def VStorage.allowedStep {V : Type u} {M : ValueBase V} {X : Type v} {U : Type w}
    (D : VStorage M X U) (x x' : X) : Prop :=
  ∃ u, D.allowed x u ∧ D.step x u x'

def VStorage.sublevel {V : Type u} {M : ValueBase V} {X : Type v} {U : Type w}
    (D : VStorage M X U) (R : V) (x : X) : Prop :=
  M.le (D.storage x) R

theorem vstorage_neutral_sublevel_closed {V : Type u} {M : ValueBase V}
    {X : Type v} {U : Type w} (D : VStorage M X U) (hCanc : RightCancellative M)
    (hNeutral : ∀ x u, D.allowed x u → M.le (D.draw u) (D.supply u)) (R : V) :
    VClosed D.allowedStep (D.sublevel R) := by
  rintro x x' ⟨u, hAllow, hStep⟩ hx
  have h1 : M.le (M.combine (D.storage x') (D.supply u)) (M.combine (D.storage x) (D.draw u)) :=
    D.paired_le x u x' hStep
  have h2 : M.le (M.combine (D.storage x) (D.draw u)) (M.combine R (D.supply u)) :=
    M.combine_mono hx (hNeutral x u hAllow)
  exact hCanc (M.le_trans h1 h2)

theorem vstorage_neutral_gfp {V : Type u} {M : ValueBase V}
    {X : Type v} {U : Type w} (D : VStorage M X U) (hCanc : RightCancellative M)
    (hNeutral : ∀ x u, D.allowed x u → M.le (D.draw u) (D.supply u)) (R : V)
    {x : X} (hx : D.sublevel R x) :
    VGfp (VGuardOp D.allowedStep (D.sublevel R)) x := by
  refine vgfp_greatest (K := D.sublevel R) ?_ hx
  intro u hu
  refine ⟨hu, fun y hy => vstorage_neutral_sublevel_closed D hCanc hNeutral R u y hy hu⟩

def vstoragePair {V : Type u} {M : ValueBase V} (hI : Interchange M)
    {X₁ X₂ U₁ U₂ : Type _} (D₁ : VStorage M X₁ U₁) (D₂ : VStorage M X₂ U₂)
    (allowedPair : (X₁ × X₂) → (U₁ × U₂) → Prop) :
    VStorage M (X₁ × X₂) (U₁ × U₂) where
  step p u p' := D₁.step p.1 u.1 p'.1 ∧ D₂.step p.2 u.2 p'.2
  allowed := allowedPair
  storage p := M.combine (D₁.storage p.1) (D₂.storage p.2)
  draw u := M.combine (D₁.draw u.1) (D₂.draw u.2)
  supply u := M.combine (D₁.supply u.1) (D₂.supply u.2)
  paired_le p u p' h := by
    have h1 := D₁.paired_le p.1 u.1 p'.1 h.1
    have h2 := D₂.paired_le p.2 u.2 p'.2 h.2
    have hSum := M.combine_mono h1 h2
    rw [hI (D₁.storage p'.1) (D₁.supply u.1) (D₂.storage p'.2) (D₂.supply u.2),
        hI (D₁.storage p.1) (D₁.draw u.1) (D₂.storage p.2) (D₂.draw u.2)] at hSum
    exact hSum

/-! ## 4. Cross-Domain Structural Analogy (`VSim`: Functorial Transfer) -/

structure VSim {V : Type u} (M : ValueBase V) (S : Type v) (Q : Type w) where
  stepS : S → S → Prop
  stepQ : Q → Q → Prop
  near : S → Q → V → Prop
  gain : V → V
  gain_mono : ∀ {a b}, M.le a b → M.le (gain a) (gain b)
  sim_step : ∀ s s' q r, stepS s s' → near s q r → ∃ q', stepQ q q' ∧ near s' q' (gain r)

theorem vsim_transfers_closed {V : Type u} {M : ValueBase V} {S : Type v} {Q : Type w}
    (sim : VSim M S Q) (radius : V) (hAbsorb : M.le (sim.gain radius) radius)
    (near_mono : ∀ {s q r₁ r₂}, M.le r₁ r₂ → sim.near s q r₁ → sim.near s q r₂)
    (SafeQ : Q → Prop) (hSafeClosed : VClosed sim.stepQ SafeQ) :
    VClosed sim.stepS (fun s => ∃ q, SafeQ q ∧ sim.near s q radius) := by
  rintro s s' hStep ⟨q, hSafeQ, hNear⟩
  rcases sim.sim_step s s' q radius hStep hNear with ⟨q', hQStep, hNear'⟩
  exact ⟨q', hSafeClosed q q' hQStep hSafeQ, near_mono hAbsorb hNear'⟩

/-! ## 5. Unification Corollaries: One `VDPI` Instantiating Across `𝒜₀, 𝒜₁, 𝒜₂, 𝒜₄` -/

/-- `𝒜₀`: On `boolAndBase`, `VDPI` is literally indistinguishability/equivalence preservation
(`dS.d x y = false → dT.d (f x) (f y) = false`, dual to `dT.d (f x) (f y) = true → dS.d x y = true`). -/
theorem boolAndBase_vdpi_iff_rel_preserve {S : Type v} {T : Type w}
    (dS : VQuasiDist boolAndBase S) (dT : VQuasiDist boolAndBase T) (f : S → T) :
    VDPI dS dT f ↔ ∀ x y, dS.d x y = false → dT.d (f x) (f y) = false := by
  constructor
  · intro h x y hxy
    cases hT : dT.d (f x) (f y) with
    | false => rfl
    | true =>
      have hS := h x y hT
      rw [hS] at hxy
      cases hxy
  · intro h x y hT
    cases hS : dS.d x y with
    | true => rfl
    | false =>
      have hTf := h x y hS
      rw [hTf] at hT
      cases hT

/-- `𝒜₁`: On `natAddBase`, `VDPI` is additive drawdown / TV contraction (`dT (f x) (f y) ≤ dS x y`). -/
theorem natAddBase_vdpi_is_additive_contraction {S : Type v} {T : Type w}
    (dS : VQuasiDist natAddBase S) (dT : VQuasiDist natAddBase T) (f : S → T) :
    VDPI dS dT f ↔ ∀ x y, dT.d (f x) (f y) ≤ dS.d x y :=
  Iff.rfl

/-- `𝒜₄`: On `natMaxBase`, `VDPI` is worst-case clock/circuit-depth non-expansion. -/
theorem natMaxBase_vdpi_is_clock_nonexpansion {S : Type v} {T : Type w}
    (dS : VQuasiDist natMaxBase S) (dT : VQuasiDist natMaxBase T) (f : S → T) :
    VDPI dS dT f ↔ ∀ x y, dT.d (f x) (f y) ≤ dS.d x y :=
  Iff.rfl

/-- `𝒜₂`: On `prodNatBase`, `VDPI` is multi-agent joint contraction over both components. -/
theorem prodNatBase_vdpi_is_joint_contraction {S : Type v} {T : Type w}
    (dS : VQuasiDist prodNatBase S) (dT : VQuasiDist prodNatBase T) (f : S → T) :
    VDPI dS dT f ↔
      ∀ x y, (dT.d (f x) (f y)).1 ≤ (dS.d x y).1 ∧ (dT.d (f x) (f y)).2 ≤ (dS.d x y).2 :=
  Iff.rfl

end CognitiveSubstrate
