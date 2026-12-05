import Becoming.Kernel.Modal

/-!
# CatClosure.PassThroughLens — Bidirectional Causal Pass-Through Lenses (`FPC4` Piece 3)

Pure `0`-axiom (`[]`), `Init`-only minimal bidirectional lens / optic skeleton depending ONLY on
`Becoming.Kernel.Modal` (zero Mathlib, zero `propext`, zero `Classical.choice`, zero `Quot.sound`,
zero `funext`).

Unifies forward causal propagation + backward audit/correction back-edges across `Becoming.SeamLoop`,
`Becoming.OpenComposition`, and `Becoming.PassThroughDiscovery`:
1. **`CausalLens S₁ U₁ S₂ U₂`:** forward map `fwd : S₁ → S₂` and backward correction back-edge
   `bwd : S₁ → U₂ → U₁`, forming a strict monoidal category pointwise (`id`, `comp`, `tensor`,
   `comp_id_left`, `comp_id_right`, `comp_assoc`, `tensor_comp_interchange`) with zero `funext`.
2. **Closed-Loop Pass-Through & Compositional Closure (`closeLoop`, `AdmitsCorrection`,
   `comp_admitsCorrection`, `tensor_admitsCorrection`, `composeLensStack`):**
   Closing a lens with a downstream auditor `M : S₂ → U₂` produces `closeLoop L M s := L.bwd s (M (L.fwd s))`.
   Sequential composition, parallel tensor, and arbitrary finite stacks preserve pass-through
   admissibility (`AdmitsCorrection`).
3. **Exact Two-Sided Decoupling / Severing Walls:**
   - **Backward Severing (`BwdSevered`):** when `L.bwd` ignores its backward signal, `L` absorbs
     every downstream lens `L₂` (`bwd_severed_comp_left`, `bwd_severed_comp_right`), making
     `closeLoop (L₂.comp L₁) M` completely independent of the auditor `M` and refuting every
     auditor on any state-incompatible or action-conflicting task (`bwd_severed_refutes_auditor`).
   - **Forward Severing (`FwdMerges`):** when `L₁.fwd x = L₁.fwd y`, every downstream composition
     `L₂.comp L₁` merges `x` and `y` (`fwd_merge_propagates_comp`) and refutes every auditor when
     the backward channel is uniform on `(x, y)` (`fwd_severed_refutes_auditor`).
4. **Redundant Copy vs. Bypass Restoration (`withCopy`, `withBypass`):**
   Adding a derived copy `relabel (L.fwd s)` never heals a forward merge (`copy_cannot_heal_merge`),
   whereas adjoining a genuinely coupled bypass coordinate separates conflicting fibers iff a
   uniform auditor exists (`bypass_separates_conflict`, plus concrete witness separation).
-/

namespace CatClosure.PassThroughLens

open Becoming.Kernel.Modal

universe u₁ v₁ u₂ v₂ u₃ v₃ u₄ v₄

/-! ## 1. Bidirectional Causal Lens Category & Monoidal Product -/

set_option genInjectivity false in
/-- **Bidirectional Causal Lens (`CausalLens S₁ U₁ S₂ U₂`):**
Forward causal exposure `fwd : S₁ → S₂` paired with backward audit/correction back-edge
`bwd : S₁ → U₂ → U₁`. -/
structure CausalLens (S₁ : Type u₁) (U₁ : Type v₁) (S₂ : Type u₂) (U₂ : Type v₂) :
    Type (max u₁ v₁ u₂ v₂) where
  fwd : S₁ → S₂
  bwd : S₁ → U₂ → U₁

/-- Identity causal lens. -/
def CausalLens.id (S : Type u₁) (U : Type v₁) : CausalLens S U S U where
  fwd s := s
  bwd _ u := u

/-- Sequential composition `L₂ ∘ L₁` of bidirectional causal lenses. -/
def CausalLens.comp {S₁ : Type u₁} {U₁ : Type v₁} {S₂ : Type u₂} {U₂ : Type v₂}
    {S₃ : Type u₃} {U₃ : Type v₃}
    (L₂ : CausalLens S₂ U₂ S₃ U₃) (L₁ : CausalLens S₁ U₁ S₂ U₂) :
    CausalLens S₁ U₁ S₃ U₃ where
  fwd s₁ := L₂.fwd (L₁.fwd s₁)
  bwd s₁ u₃ := L₁.bwd s₁ (L₂.bwd (L₁.fwd s₁) u₃)

/-- Parallel monoidal product `L₁ ⊗ L₂` of bidirectional causal lenses. -/
def CausalLens.tensor {S₁ : Type u₁} {U₁ : Type v₁} {T₁ : Type u₂} {V₁ : Type v₂}
    {S₂ : Type u₃} {U₂ : Type v₃} {T₂ : Type u₄} {V₂ : Type v₄}
    (L₁ : CausalLens S₁ U₁ T₁ V₁) (L₂ : CausalLens S₂ U₂ T₂ V₂) :
    CausalLens (S₁ × S₂) (U₁ × U₂) (T₁ × T₂) (V₁ × V₂) where
  fwd p := (L₁.fwd p.1, L₂.fwd p.2)
  bwd p v := (L₁.bwd p.1 v.1, L₂.bwd p.2 v.2)

/-- Pointwise equivalence of causal lenses (avoids `funext`). -/
def CausalLens.PointwiseEq {S₁ : Type u₁} {U₁ : Type v₁} {S₂ : Type u₂} {U₂ : Type v₂}
    (L M : CausalLens S₁ U₁ S₂ U₂) : Prop :=
  (∀ s, L.fwd s = M.fwd s) ∧ (∀ s u, L.bwd s u = M.bwd s u)

/-- Left unit law (`id ∘ L = L`). -/
theorem CausalLens.comp_id_left {S₁ : Type u₁} {U₁ : Type v₁} {S₂ : Type u₂} {U₂ : Type v₂}
    (L : CausalLens S₁ U₁ S₂ U₂) :
    CausalLens.PointwiseEq (CausalLens.comp (CausalLens.id S₂ U₂) L) L :=
  ⟨fun _ => rfl, fun _ _ => rfl⟩

/-- Right unit law (`L ∘ id = L`). -/
theorem CausalLens.comp_id_right {S₁ : Type u₁} {U₁ : Type v₁} {S₂ : Type u₂} {U₂ : Type v₂}
    (L : CausalLens S₁ U₁ S₂ U₂) :
    CausalLens.PointwiseEq (CausalLens.comp L (CausalLens.id S₁ U₁)) L :=
  ⟨fun _ => rfl, fun _ _ => rfl⟩

/-- Strict associativity law (`(L₃ ∘ L₂) ∘ L₁ = L₃ ∘ (L₂ ∘ L₁)`). -/
theorem CausalLens.comp_assoc {S₁ : Type u₁} {U₁ : Type v₁} {S₂ : Type u₂} {U₂ : Type v₂}
    {S₃ : Type u₃} {U₃ : Type v₃} {S₄ : Type u₄} {U₄ : Type v₄}
    (L₃ : CausalLens S₃ U₃ S₄ U₄) (L₂ : CausalLens S₂ U₂ S₃ U₃) (L₁ : CausalLens S₁ U₁ S₂ U₂) :
    CausalLens.PointwiseEq
      (CausalLens.comp (CausalLens.comp L₃ L₂) L₁)
      (CausalLens.comp L₃ (CausalLens.comp L₂ L₁)) :=
  ⟨fun _ => rfl, fun _ _ => rfl⟩

/-- Strict middle-four interchange law (`(L₂ ⊗ M₂) ∘ (L₁ ⊗ M₁) = (L₂ ∘ L₁) ⊗ (M₂ ∘ M₁)`). -/
theorem CausalLens.tensor_comp_interchange
    {S₁ : Type u₁} {U₁ : Type v₁} {T₁ : Type u₂} {V₁ : Type v₂} {W₁ : Type u₃} {X₁ : Type v₃}
    {S₂ : Type u₁} {U₂ : Type v₁} {T₂ : Type u₂} {V₂ : Type v₂} {W₂ : Type u₃} {X₂ : Type v₃}
    (L₂ : CausalLens T₁ V₁ W₁ X₁) (M₂ : CausalLens T₂ V₂ W₂ X₂)
    (L₁ : CausalLens S₁ U₁ T₁ V₁) (M₁ : CausalLens S₂ U₂ T₂ V₂) :
    CausalLens.PointwiseEq
      (CausalLens.comp (CausalLens.tensor L₂ M₂) (CausalLens.tensor L₁ M₁))
      (CausalLens.tensor (CausalLens.comp L₂ L₁) (CausalLens.comp M₂ M₁)) :=
  ⟨fun _ => rfl, fun _ _ => rfl⟩

/-- Sequential composition of a finite list of endolenses `CausalLens S U S U` (applied left-to-right). -/
def composeLensStack {S : Type u₁} {U : Type v₁}
    (layers : List (CausalLens S U S U)) : CausalLens S U S U :=
  layers.foldr (fun L acc => CausalLens.comp acc L) (CausalLens.id S U)

/-- Appending two lens stacks factors as `comp` (pointwise, `0` axioms). -/
theorem composeLensStack_append {S : Type u₁} {U : Type v₁} :
    ∀ (pre suf : List (CausalLens S U S U)),
      CausalLens.PointwiseEq
        (composeLensStack (pre ++ suf))
        (CausalLens.comp (composeLensStack suf) (composeLensStack pre))
  | [], _ => ⟨fun _ => rfl, fun _ _ => rfl⟩
  | L :: rest, suf =>
    let ih := composeLensStack_append rest suf
    ⟨fun s => ih.1 (L.fwd s),
     fun s u => congrArg (L.bwd s) (ih.2 (L.fwd s) u)⟩

/-! ## 2. Closed-Loop Audit Pass-Through & Compositional Closure -/

/-- Close a causal lens with a downstream auditor/policy `M : S₂ → U₂`. -/
def closeLoop {S₁ : Type u₁} {U₁ : Type v₁} {S₂ : Type u₂} {U₂ : Type v₂}
    (L : CausalLens S₁ U₁ S₂ U₂) (M : S₂ → U₂) (s : S₁) : U₁ :=
  L.bwd s (M (L.fwd s))

/-- **Admissible Pass-Through Contract (`AdmitsCorrection`):**
Whenever the upstream state satisfies `G₁`, its forward projection satisfies `G₂`, and any
downstream backward correction satisfying `Safe₂ (L.fwd s)` pulls back through `L.bwd` to an
upstream correction satisfying `Safe₁ s`. -/
def AdmitsCorrection {S₁ : Type u₁} {U₁ : Type v₁} {S₂ : Type u₂} {U₂ : Type v₂}
    (L : CausalLens S₁ U₁ S₂ U₂)
    (G₁ : S₁ → Prop) (Safe₁ : S₁ → U₁ → Prop)
    (G₂ : S₂ → Prop) (Safe₂ : S₂ → U₂ → Prop) : Prop :=
  (∀ s, G₁ s → G₂ (L.fwd s)) ∧
  (∀ s u₂, G₁ s → Safe₂ (L.fwd s) u₂ → Safe₁ s (L.bwd s u₂))

/-- Identity lens satisfies `AdmitsCorrection` for any guard/safety pair. -/
theorem id_admitsCorrection {S : Type u₁} {U : Type v₁}
    (G : S → Prop) (Safe : S → U → Prop) :
    AdmitsCorrection (CausalLens.id S U) G Safe G Safe :=
  ⟨fun _ h => h, fun _ _ _ h => h⟩

/-- **Compositional Closure of Pass-Through Lenses (`comp_admitsCorrection`):**
Sequential composition of admissible pass-through lenses preserves `AdmitsCorrection`. -/
theorem comp_admitsCorrection {S₁ : Type u₁} {U₁ : Type v₁} {S₂ : Type u₂} {U₂ : Type v₂}
    {S₃ : Type u₃} {U₃ : Type v₃}
    {L₁ : CausalLens S₁ U₁ S₂ U₂} {L₂ : CausalLens S₂ U₂ S₃ U₃}
    {G₁ : S₁ → Prop} {Safe₁ : S₁ → U₁ → Prop}
    {G₂ : S₂ → Prop} {Safe₂ : S₂ → U₂ → Prop}
    {G₃ : S₃ → Prop} {Safe₃ : S₃ → U₃ → Prop}
    (h₁ : AdmitsCorrection L₁ G₁ Safe₁ G₂ Safe₂)
    (h₂ : AdmitsCorrection L₂ G₂ Safe₂ G₃ Safe₃) :
    AdmitsCorrection (CausalLens.comp L₂ L₁) G₁ Safe₁ G₃ Safe₃ :=
  ⟨fun s hs => h₂.1 (L₁.fwd s) (h₁.1 s hs),
   fun s u₃ hs hu₃ => h₁.2 s _ hs (h₂.2 (L₁.fwd s) u₃ (h₁.1 s hs) hu₃)⟩

/-- **Parallel Closure of Pass-Through Lenses (`tensor_admitsCorrection`):**
Monoidal tensor of admissible pass-through lenses preserves joint guard and joint safety. -/
theorem tensor_admitsCorrection
    {S₁ : Type u₁} {U₁ : Type v₁} {T₁ : Type u₂} {V₁ : Type v₂}
    {S₂ : Type u₃} {U₂ : Type v₃} {T₂ : Type u₄} {V₂ : Type v₄}
    {L₁ : CausalLens S₁ U₁ T₁ V₁} {L₂ : CausalLens S₂ U₂ T₂ V₂}
    {G₁ : S₁ → Prop} {Safe₁ : S₁ → U₁ → Prop} {H₁ : T₁ → Prop} {SafeT₁ : T₁ → V₁ → Prop}
    {G₂ : S₂ → Prop} {Safe₂ : S₂ → U₂ → Prop} {H₂ : T₂ → Prop} {SafeT₂ : T₂ → V₂ → Prop}
    (h₁ : AdmitsCorrection L₁ G₁ Safe₁ H₁ SafeT₁)
    (h₂ : AdmitsCorrection L₂ G₂ Safe₂ H₂ SafeT₂) :
    AdmitsCorrection (CausalLens.tensor L₁ L₂)
      (fun p => G₁ p.1 ∧ G₂ p.2) (fun p u => Safe₁ p.1 u.1 ∧ Safe₂ p.2 u.2)
      (fun q => H₁ q.1 ∧ H₂ q.2) (fun q v => SafeT₁ q.1 v.1 ∧ SafeT₂ q.2 v.2) :=
  ⟨fun p hp => ⟨h₁.1 p.1 hp.1, h₂.1 p.2 hp.2⟩,
   fun p v hp hv => ⟨h₁.2 p.1 v.1 hp.1 hv.1, h₂.2 p.2 v.2 hp.2 hv.2⟩⟩

/-- **Closed-Loop Safety Transfer (`closeLoop_safe_of_admits`):**
Any auditor `M` safe on `(G₂, Safe₂)` induces a safe closed-loop update `closeLoop L M` on `(G₁, Safe₁)`. -/
theorem closeLoop_safe_of_admits {S₁ : Type u₁} {U₁ : Type v₁} {S₂ : Type u₂} {U₂ : Type v₂}
    {L : CausalLens S₁ U₁ S₂ U₂}
    {G₁ : S₁ → Prop} {Safe₁ : S₁ → U₁ → Prop}
    {G₂ : S₂ → Prop} {Safe₂ : S₂ → U₂ → Prop}
    (hAdm : AdmitsCorrection L G₁ Safe₁ G₂ Safe₂)
    (M : S₂ → U₂) (hM : ∀ t, G₂ t → Safe₂ t (M t)) :
    ∀ s, G₁ s → Safe₁ s (closeLoop L M s) :=
  fun s hs => hAdm.2 s (M (L.fwd s)) hs (hM (L.fwd s) (hAdm.1 s hs))

/-- Any finite stack of endolenses each satisfying `AdmitsCorrection _ G Safe G Safe` preserves `(G, Safe)`. -/
theorem composeLensStack_admitsCorrection {S : Type u₁} {U : Type v₁}
    {G : S → Prop} {Safe : S → U → Prop} :
    ∀ (layers : List (CausalLens S U S U)),
      (∀ L, L ∈ layers → AdmitsCorrection L G Safe G Safe) →
      AdmitsCorrection (composeLensStack layers) G Safe G Safe
  | [], _ => id_admitsCorrection G Safe
  | L :: rest, hAll =>
    comp_admitsCorrection (hAll L (.head rest))
      (composeLensStack_admitsCorrection rest (fun L' hMem => hAll L' (.tail L hMem)))

/-! ## 3. Exact Two-Sided Decoupling / Severing Walls -/

/-- **Backward Severing (`BwdSevered L`):**
`L.bwd` is completely insensitive to its backward audit/correction input `u₂`. -/
def BwdSevered {S₁ : Type u₁} {U₁ : Type v₁} {S₂ : Type u₂} {U₂ : Type v₂}
    (L : CausalLens S₁ U₁ S₂ U₂) : Prop :=
  ∀ s u u', L.bwd s u = L.bwd s u'

/-- **Left Absorption of Backward Severing (`bwd_severed_comp_left`):**
If `L₁` severs the backward channel, NO downstream lens `L₂` can restore responsiveness. -/
theorem bwd_severed_comp_left {S₁ : Type u₁} {U₁ : Type v₁} {S₂ : Type u₂} {U₂ : Type v₂}
    {S₃ : Type u₃} {U₃ : Type v₃}
    (L₂ : CausalLens S₂ U₂ S₃ U₃) {L₁ : CausalLens S₁ U₁ S₂ U₂}
    (hSev : BwdSevered L₁) : BwdSevered (CausalLens.comp L₂ L₁) :=
  fun s u u' => hSev s (L₂.bwd (L₁.fwd s) u) (L₂.bwd (L₁.fwd s) u')

/-- **Right Absorption of Backward Severing (`bwd_severed_comp_right`):**
If `L₂` severs the backward channel, `L₂ ∘ L₁` is backward-severed regardless of `L₁`. -/
theorem bwd_severed_comp_right {S₁ : Type u₁} {U₁ : Type v₁} {S₂ : Type u₂} {U₂ : Type v₂}
    {S₃ : Type u₃} {U₃ : Type v₃}
    {L₂ : CausalLens S₂ U₂ S₃ U₃} (L₁ : CausalLens S₁ U₁ S₂ U₂)
    (hSev : BwdSevered L₂) : BwdSevered (CausalLens.comp L₂ L₁) :=
  fun s u u' => congrArg (L₁.bwd s) (hSev (L₁.fwd s) u u')

/-- **Exact Backward Decoupling Wall (`bwd_severed_refutes_auditor`):**
When `L` is backward-severed, `closeLoop L M s` is identical for EVERY auditor `M`; hence if
some reference auditor `M₀` fails `Safe s` (or if two states share the fixed severed output
while requiring disjoint safe updates), NO auditor `M` can succeed. -/
theorem bwd_severed_refutes_auditor {S₁ : Type u₁} {U₁ : Type v₁} {S₂ : Type u₂} {U₂ : Type v₂}
    {L : CausalLens S₁ U₁ S₂ U₂} (hSev : BwdSevered L) :
    (∀ (M₁ M₂ : S₂ → U₂) (s : S₁), closeLoop L M₁ s = closeLoop L M₂ s) ∧
    (∀ {Safe : S₁ → U₁ → Prop} {s : S₁} (M₀ : S₂ → U₂),
      ¬ Safe s (closeLoop L M₀ s) → ∀ M : S₂ → U₂, ¬ Safe s (closeLoop L M s)) :=
  ⟨fun M₁ M₂ s => hSev s (M₁ (L.fwd s)) (M₂ (L.fwd s)),
   fun {Safe} {s} M₀ hBad M hGood =>
     hBad (Eq.subst (motive := Safe s) (hSev s (M (L.fwd s)) (M₀ (L.fwd s))) hGood)⟩

/-- **Forward Severing / Merge (`FwdMerges L x y`):**
Two distinct states `x, y` collapse to the same forward observation `L.fwd x = L.fwd y`. -/
def FwdMerges {S₁ : Type u₁} {U₁ : Type v₁} {S₂ : Type u₂} {U₂ : Type v₂}
    (L : CausalLens S₁ U₁ S₂ U₂) (x y : S₁) : Prop :=
  L.fwd x = L.fwd y

/-- **Forward Merge Propagation (`fwd_merge_propagates_comp`):**
A forward merge in `L₁` propagates through ANY downstream lens `L₂`. -/
theorem fwd_merge_propagates_comp {S₁ : Type u₁} {U₁ : Type v₁} {S₂ : Type u₂} {U₂ : Type v₂}
    {S₃ : Type u₃} {U₃ : Type v₃}
    (L₂ : CausalLens S₂ U₂ S₃ U₃) {L₁ : CausalLens S₁ U₁ S₂ U₂} {x y : S₁}
    (hMerge : FwdMerges L₁ x y) : FwdMerges (CausalLens.comp L₂ L₁) x y :=
  congrArg L₂.fwd hMerge

/-- **Forward Merge Propagation Across a Deep Stack (`fwd_merge_propagates_stack`):**
If an intermediate lens `mid` merges the prefix outputs of `(x, y)`, the entire stack
`pre ++ mid :: suf` merges `(x, y)`. -/
theorem fwd_merge_propagates_stack {S : Type u₁} {U : Type v₁}
    (pre : List (CausalLens S U S U)) (mid : CausalLens S U S U)
    (suf : List (CausalLens S U S U)) {x y : S}
    (hMerge : mid.fwd ((composeLensStack pre).fwd x) = mid.fwd ((composeLensStack pre).fwd y)) :
    FwdMerges (composeLensStack (pre ++ mid :: suf)) x y := by
  have hApp := composeLensStack_append pre (mid :: suf)
  have h1 : (composeLensStack (pre ++ mid :: suf)).fwd x =
      (composeLensStack suf).fwd (mid.fwd ((composeLensStack pre).fwd x)) := hApp.1 x
  have h2 : (composeLensStack (pre ++ mid :: suf)).fwd y =
      (composeLensStack suf).fwd (mid.fwd ((composeLensStack pre).fwd y)) := hApp.1 y
  exact h1.trans ((congrArg (composeLensStack suf).fwd hMerge).trans h2.symm)

/-- **Exact Forward Decoupling Wall (`fwd_severed_refutes_auditor`):**
If `L` merges `(x, y)` forward and responds identically backward on `(x, y)` (`∀ u, L.bwd x u = L.bwd y u`),
while `x` and `y` require disjoint safe updates (`∀ u, Safe x u → ¬ Safe y u`), then NO auditor
`M : S₂ → U₂` satisfies `Safe` on both `x` and `y`. -/
theorem fwd_severed_refutes_auditor {S₁ : Type u₁} {U₁ : Type v₁} {S₂ : Type u₂} {U₂ : Type v₂}
    {L : CausalLens S₁ U₁ S₂ U₂} {x y : S₁} {Safe : S₁ → U₁ → Prop}
    (hMerge : FwdMerges L x y)
    (hUnifBwd : ∀ u, L.bwd x u = L.bwd y u)
    (hConflict : ∀ u₁, Safe x u₁ → ¬ Safe y u₁)
    (M : S₂ → U₂) :
    ¬ (Safe x (closeLoop L M x) ∧ Safe y (closeLoop L M y)) := by
  intro ⟨hx, hy⟩
  have hSame : closeLoop L M x = closeLoop L M y := by
    unfold closeLoop
    rw [hMerge]
    exact hUnifBwd (M (L.fwd y))
  exact hConflict (closeLoop L M x) hx (hSame ▸ hy)

/-! ## 4. Redundant Copy Impossibility vs. Bypass Restoration & Concrete Witness -/

/-- Augment a lens's forward channel with a redundant copy `relabel (L.fwd s)`. -/
def CausalLens.withCopy {S₁ : Type u₁} {U₁ : Type v₁} {S₂ : Type u₂} {U₂ : Type v₂}
    {R : Type u₃} (L : CausalLens S₁ U₁ S₂ U₂) (relabel : S₂ → R) :
    CausalLens S₁ U₁ (S₂ × R) U₂ where
  fwd s := (L.fwd s, relabel (L.fwd s))
  bwd := L.bwd

/-- Augment a lens's forward channel with an independent bypass coordinate `bypass : S₁ → B`. -/
def CausalLens.withBypass {S₁ : Type u₁} {U₁ : Type v₁} {S₂ : Type u₂} {U₂ : Type v₂}
    {B : Type u₃} (L : CausalLens S₁ U₁ S₂ U₂) (bypass : S₁ → B) :
    CausalLens S₁ U₁ (S₂ × B) U₂ where
  fwd s := (L.fwd s, bypass s)
  bwd := L.bwd

/-- **Redundant Copy Cannot Heal Forward Severing (`copy_cannot_heal_merge`):**
Appending `relabel (L.fwd s)` preserves every forward merge and refutes every auditor on a
conflicting pair. -/
theorem copy_cannot_heal_merge {S₁ : Type u₁} {U₁ : Type v₁} {S₂ : Type u₂} {U₂ : Type v₂}
    {R : Type u₃} (L : CausalLens S₁ U₁ S₂ U₂) (relabel : S₂ → R)
    {x y : S₁} {Safe : S₁ → U₁ → Prop}
    (hMerge : FwdMerges L x y) (hUnifBwd : ∀ u, L.bwd x u = L.bwd y u)
    (hConflict : ∀ u₁, Safe x u₁ → ¬ Safe y u₁) :
    FwdMerges (L.withCopy relabel) x y ∧
    ∀ M : S₂ × R → U₂, ¬ (Safe x (closeLoop (L.withCopy relabel) M x) ∧
                          Safe y (closeLoop (L.withCopy relabel) M y)) := by
  have hCopyMerge : FwdMerges (L.withCopy relabel) x y := by
    show (L.fwd x, relabel (L.fwd x)) = (L.fwd y, relabel (L.fwd y))
    rw [hMerge]
  exact ⟨hCopyMerge, fun M => fwd_severed_refutes_auditor hCopyMerge hUnifBwd hConflict M⟩

/-- **Bypass Necessity (`bypass_separates_conflict`):**
If `L` merges `(x, y)` with uniform backward response on a conflicting pair, any bypass `bypass`
that admits a joint safe auditor MUST separate `bypass x ≠ bypass y`. -/
theorem bypass_separates_conflict {S₁ : Type u₁} {U₁ : Type v₁} {S₂ : Type u₂} {U₂ : Type v₂}
    {B : Type u₃} (L : CausalLens S₁ U₁ S₂ U₂) (bypass : S₁ → B)
    {x y : S₁} {Safe : S₁ → U₁ → Prop}
    (hMerge : FwdMerges L x y) (hUnifBwd : ∀ u, L.bwd x u = L.bwd y u)
    (hConflict : ∀ u₁, Safe x u₁ → ¬ Safe y u₁)
    (M : S₂ × B → U₂)
    (hOk : Safe x (closeLoop (L.withBypass bypass) M x) ∧
           Safe y (closeLoop (L.withBypass bypass) M y)) :
    bypass x ≠ bypass y := by
  intro hByp
  have hPairMerge : FwdMerges (L.withBypass bypass) x y := by
    show (L.fwd x, bypass x) = (L.fwd y, bypass y)
    rw [hMerge, hByp]
  exact fwd_severed_refutes_auditor hPairMerge hUnifBwd hConflict M hOk

/-- **Concrete 3-Way Lens Separation Witness (`lens_passThrough_vs_severed_witness`):**
On `S := Bool`, `U := Bool`, `Safe s u := (u = s)`:
1. The intact pass-through lens `CausalLens.id Bool Bool` admits a safe auditor `M := id`.
2. The backward-severed lens (`fwd := id`, `bwd _ _ := false`) fails at `true` for EVERY auditor.
3. The forward-severed lens (`fwd _ := ()`, `bwd _ u := u`) fails to cover both `true` and `false`
   for EVERY auditor, and adding a bypass `id` immediately restores `M p := p.2`. -/
theorem lens_passThrough_vs_severed_witness :
    let Safe : Bool → Bool → Prop := fun s u => u = s
    let intact : CausalLens Bool Bool Bool Bool := CausalLens.id Bool Bool
    let bwdCut : CausalLens Bool Bool Bool Bool := ⟨fun s => s, fun _ _ => false⟩
    let fwdCut : CausalLens Bool Bool Unit Bool := ⟨fun _ => (), fun _ u => u⟩
    (∃ M : Bool → Bool, ∀ s, Safe s (closeLoop intact M s)) ∧
    (BwdSevered bwdCut ∧ ∀ M : Bool → Bool, ¬ Safe true (closeLoop bwdCut M true)) ∧
    (FwdMerges fwdCut true false ∧
      (∀ M : Unit → Bool, ¬ (Safe true (closeLoop fwdCut M true) ∧ Safe false (closeLoop fwdCut M false))) ∧
      (∃ M : Unit × Bool → Bool, ∀ s, Safe s (closeLoop (fwdCut.withBypass id) M s))) := by
  refine ⟨⟨id, fun _ => rfl⟩,
    ⟨fun _ _ _ => rfl,
     (bwd_severed_refutes_auditor (L := ⟨fun s => s, fun _ _ => false⟩) (fun _ _ _ => rfl)).2
       (Safe := fun s u => u = s) (s := true) id (fun h => Bool.noConfusion h)⟩,
    ⟨rfl,
     fun M => fwd_severed_refutes_auditor (L := ⟨fun _ => (), fun _ u => u⟩)
       (x := true) (y := false) (Safe := fun s u => u = s) rfl (fun _ => rfl)
       (fun u h1 h2 => Bool.noConfusion (h1.symm.trans h2)) M,
     ⟨fun p => p.2, fun _ => rfl⟩⟩⟩

end CatClosure.PassThroughLens
