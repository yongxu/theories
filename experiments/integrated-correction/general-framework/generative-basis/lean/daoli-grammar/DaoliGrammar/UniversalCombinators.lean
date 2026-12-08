import DaoliGrammar.Substrate
import DaoliGrammar.PhaseSplits
import Becoming.Kernel.FiniteCounting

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

abbrev VQuasiDist {V : Type u} (M : ValueBase V) (S : Type v) :=
  Becoming.Kernel.Enriched.QuasiDist M S

abbrev VDPI {V : Type u} {M : ValueBase V} {S : Type v} {T : Type w}
    (dS : VQuasiDist M S) (dT : VQuasiDist M T) (f : S → T) : Prop :=
  Becoming.Kernel.Enriched.IsScaleDPI dS dT f

abbrev iterFn {S : Type u} (f : S → S) : Nat → S → S :=
  Becoming.Kernel.Enriched.iterMap f

abbrev vdpi_id {V : Type u} {M : ValueBase V} {S : Type v} (dS : VQuasiDist M S) :
    VDPI dS dS (fun x => x) :=
  Becoming.Kernel.Enriched.dpi_scale_id dS

abbrev vdpi_comp {V : Type u} {M : ValueBase V}
    {S : Type v} {T : Type w} {W : Type z}
    {dS : VQuasiDist M S} {dT : VQuasiDist M T} {dW : VQuasiDist M W}
    {g : T → W} {f : S → T}
    (hg : VDPI dT dW g) (hf : VDPI dS dT f) :
    VDPI dS dW (fun x => g (f x)) :=
  Becoming.Kernel.Enriched.dpi_scale_comp hg hf

abbrev vdpi_iter {V : Type u} {M : ValueBase V} {S : Type v}
    {dS : VQuasiDist M S} {f : S → S} (hf : VDPI dS dS f) :
    ∀ (n : Nat) (x y : S), M.le (dS.d (iterFn f n x) (iterFn f n y)) (dS.d x y) :=
  Becoming.Kernel.Enriched.dpi_scale_iter hf

/-! ## 2. Universal Condensation (`VClosed`, `VReach`, `VGfp`) -/

abbrev VClosed {α : Type u} (R : α → α → Prop) (P : α → Prop) : Prop :=
  Becoming.Kernel.Modal.Closed R P

abbrev VReach {α : Type u} (R : α → α → Prop) (x y : α) : Prop :=
  x = y ∨ Becoming.Kernel.FiniteCounting.Reach R x y

def VReach.refl {α : Type u} {R : α → α → Prop} (x : α) : VReach R x x :=
  Or.inl rfl

def VReach.tail {α : Type u} {R : α → α → Prop} {x y z : α} :
    VReach R x y → R y z → VReach R x z
  | .inl hEq, hStep => Or.inr (Becoming.Kernel.FiniteCounting.Reach.one (hEq ▸ hStep))
  | .inr hReach, hStep =>
    Or.inr (Becoming.Kernel.FiniteCounting.Reach.trans hReach (Becoming.Kernel.FiniteCounting.Reach.one hStep))

def VReach.step {α : Type u} {R : α → α → Prop} {x y z : α} :
    R x y → VReach R y z → VReach R x z
  | hStep, .inl hEq => Or.inr (Becoming.Kernel.FiniteCounting.Reach.one (hEq ▸ hStep))
  | hStep, .inr hReach => Or.inr (Becoming.Kernel.FiniteCounting.Reach.more hStep hReach)

def VReach.single {α : Type u} {R : α → α → Prop} {x y : α} (h : R x y) : VReach R x y :=
  Or.inr (Becoming.Kernel.FiniteCounting.Reach.one h)

def VReach.trans {α : Type u} {R : α → α → Prop} {x y z : α} :
    VReach R x y → VReach R y z → VReach R x z
  | .inl hEq, h2 => hEq ▸ h2
  | h1, .inl hEq => hEq ▸ h1
  | .inr h1, .inr h2 => Or.inr (Becoming.Kernel.FiniteCounting.Reach.trans h1 h2)

theorem VReach.recOn {α : Type u} {R : α → α → Prop} {motive : α → α → Prop}
    {x y : α} (h : VReach R x y)
    (hrefl : ∀ z, motive z z)
    (hstep : ∀ {a b c : α}, R a b → VReach R b c → motive b c → motive a c) :
    motive x y := by
  cases h with
  | inl hEq => exact hEq ▸ hrefl x
  | inr hr =>
    induction hr with
    | one rab => exact hstep rab (VReach.refl _) (hrefl _)
    | more rab rbc ih => exact hstep rab (Or.inr rbc) ih

theorem VReach.map {α : Type u} {β : Type v} {R : α → α → Prop} {S : β → β → Prop}
    (f : α → β) (hf : ∀ x y, R x y → S (f x) (f y)) {x y : α} (h : VReach R x y) :
    VReach S (f x) (f y) :=
  VReach.recOn (motive := fun a c => VReach S (f a) (f c)) h
    (fun z => VReach.refl (f z))
    (fun hab _ ih => VReach.step (hf _ _ hab) ih)

theorem vclosed_along_reach {α : Type u} (R : α → α → Prop) (P : α → Prop)
    (hClosed : VClosed R P) {x y : α} (hReach : VReach R x y) (hx : P x) : P y :=
  VReach.recOn (motive := fun a b => P a → P b) hReach (fun _ h => h)
    (fun hab _ ih ha => ih (hClosed _ ha _ hab)) hx

abbrev VGuardOp {α : Type u} (R : α → α → Prop) (G : α → Prop)
    (K : α → Prop) (x : α) : Prop :=
  Becoming.Kernel.Modal.guardBoxOp R G K x

abbrev VGfp {α : Type u} (F : (α → Prop) → (α → Prop)) (x : α) : Prop :=
  Becoming.Kernel.Modal.Gfp F x

abbrev vgfp_greatest := @Becoming.Kernel.Modal.gfp_greatest

abbrev vgfp_fixed := @Becoming.Kernel.Modal.gfp_fixed

/-! ## 3. Universal Generalized Storage & Cyclic Pooling (`VStorage` → `DiscreteDissipative`) -/

structure VStorage {V : Type u} (M : ValueBase V) (X : Type v) (U : Type w) where
  step : X → U → X → Prop
  allowed : X → U → Prop
  storage : X → V
  draw : U → V
  supply : U → V
  paired_le : ∀ x u x', step x u x' →
    M.le (M.add (storage x') (supply u)) (M.add (storage x) (draw u))

def VStorage.toDiscreteDissipative {V : Type u} {M : ValueBase V} {X : Type v} {U : Type w}
    (D : VStorage M X U) : Becoming.Kernel.DissipativeOpen.DiscreteDissipative V M X U Unit where
  step := D.step
  out _ _ := ()
  storage := D.storage
  inRate u _ := D.draw u
  outRate u _ := D.supply u
  dissipative := D.paired_le

abbrev VStorage.allowedStep {V : Type u} {M : ValueBase V} {X : Type v} {U : Type w}
    (D : VStorage M X U) : X → X → Prop :=
  D.toDiscreteDissipative.allowedStepRel D.allowed

abbrev VStorage.sublevel {V : Type u} {M : ValueBase V} {X : Type v} {U : Type w}
    (D : VStorage M X U) (R : V) (x : X) : Prop :=
  D.toDiscreteDissipative.sublevel R x

theorem vstorage_neutral_sublevel_closed {V : Type u} {M : ValueBase V}
    {X : Type v} {U : Type w} (D : VStorage M X U) (hCanc : RightCancellative M)
    (hNeutral : ∀ x u, D.allowed x u → M.le (D.draw u) (D.supply u)) (R : V) :
    VClosed D.allowedStep (D.sublevel R) :=
  Becoming.Kernel.DissipativeOpen.neutral_pair_invariant
    D.toDiscreteDissipative R hCanc hNeutral

theorem vstorage_neutral_gfp {V : Type u} {M : ValueBase V}
    {X : Type v} {U : Type w} (D : VStorage M X U) (hCanc : RightCancellative M)
    (hNeutral : ∀ x u, D.allowed x u → M.le (D.draw u) (D.supply u)) (R : V)
    {x : X} (hx : D.sublevel R x) :
    VGfp (VGuardOp D.allowedStep (D.sublevel R)) x :=
  (Becoming.Kernel.DissipativeOpen.neutral_pair_gfp_viability
    D.toDiscreteDissipative R hCanc hNeutral (fun _ h => h) hx).1

def vstoragePair {V : Type u} {M : ValueBase V} (hI : Interchange M)
    {X₁ X₂ U₁ U₂ : Type _} (D₁ : VStorage M X₁ U₁) (D₂ : VStorage M X₂ U₂)
    (allowedPair : (X₁ × X₂) → (U₁ × U₂) → Prop) :
    VStorage M (X₁ × X₂) (U₁ × U₂) where
  step p u p' := D₁.step p.1 u.1 p'.1 ∧ D₂.step p.2 u.2 p'.2
  allowed := allowedPair
  storage p := M.add (D₁.storage p.1) (D₂.storage p.2)
  draw u := M.add (D₁.draw u.1) (D₂.draw u.2)
  supply u := M.add (D₁.supply u.1) (D₂.supply u.2)
  paired_le _ _ _ h :=
    Becoming.Kernel.DissipativeOpen.coupledScalePair_le hI
      D₁.toDiscreteDissipative D₂.toDiscreteDissipative h

/-! ## 4. Cross-Domain Structural Analogy (`VSim` → `Becoming.Kernel.Enriched.VSimulation`) -/

structure VSim {V : Type u} (M : ValueBase V) (S : Type v) (Q : Type w) where
  stepS : S → S → Prop
  stepQ : Q → Q → Prop
  near : S → Q → V → Prop
  gain : V → V
  gain_mono : ∀ {a b}, M.le a b → M.le (gain a) (gain b)
  sim_step : ∀ s s' q r, stepS s s' → near s q r → ∃ q', stepQ q q' ∧ near s' q' (gain r)

def VSim.toKernel {V : Type u} {M : ValueBase V} {S : Type v} {Q : Type w}
    (sim : VSim M S Q)
    (near_mono : ∀ {s q r₁ r₂}, M.le r₁ r₂ → sim.near s q r₁ → sim.near s q r₂) :
    Becoming.Kernel.Enriched.VSimulation M
      (⟨fun s (_ : Unit) s' => sim.stepS s s'⟩ : Generative.Process S Unit)
      (⟨fun q (_ : Unit) q' => sim.stepQ q q'⟩ : Generative.Process Q Unit) where
  near := sim.near
  gain := sim.gain
  near_mono := near_mono
  gain_mono := sim.gain_mono
  step_sim hStep hNear :=
    match sim.sim_step _ _ _ _ hStep hNear with
    | ⟨q', hQStep, hNear'⟩ => ⟨(), q', hQStep, hNear'⟩

theorem vsim_transfers_closed {V : Type u} {M : ValueBase V} {S : Type v} {Q : Type w}
    (sim : VSim M S Q) (radius : V) (hAbsorb : M.le (sim.gain radius) radius)
    (near_mono : ∀ {s q r₁ r₂}, M.le r₁ r₂ → sim.near s q r₁ → sim.near s q r₂)
    (SafeQ : Q → Prop) (hSafeClosed : VClosed sim.stepQ SafeQ) :
    VClosed sim.stepS (fun s => ∃ q, SafeQ q ∧ sim.near s q radius) :=
  fun s hs s' hStep =>
    (sim.toKernel near_mono).absorbing_closed
      (fun hr => M.le_trans (sim.gain_mono hr) hAbsorb)
      (fun q hq q' ⟨_, hQ⟩ => hSafeClosed q hq q' hQ)
      s hs s' ⟨(), hStep⟩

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
