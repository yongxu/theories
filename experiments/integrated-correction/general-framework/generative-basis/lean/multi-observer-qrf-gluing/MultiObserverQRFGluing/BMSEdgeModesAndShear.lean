import MultiObserverQRFGluing.NonAbelianQRFHolonomy
import Becoming.Kernel.DissipativeOpen
import Becoming.Kernel.Modal
import OperationalSpace.Base
import Mathlib.Tactic

/-!
# 4D BMS Corner Edge Modes & Radiative Spin-2 Shear (`MultiObserverQRFGluing.BMSEdgeModesAndShear`)

Deepens Route 3A + SW2 into 4D asymptotic / corner BMS symmetry and radiative gravitational-wave
energy balance:

1. **Pure `0`-Axiom (`Init`-Only) BMS Semidirect Corner Algebra (`[]` axioms):**
   - `BMSCornerGroup H V`: general semidirect product `H ⋉ V` of a non-Abelian Lorentz /
     superrotation group `L : NonAbelianQRFGroup H` acting on an Abelian supertranslation
     group `T : QRFGroup V` via `act : H → V → V` distributing over `T.add` (no finite-dim
     restriction).
   - Exact group laws (`sw3_bms_mul_assoc`, `sw3_bms_one_mul`, `sw3_bms_inv`), non-Abelian
     3-observer Čech holonomy decomposition (`sw3_bms_triangle_holonomy`), balanced zero-flux
     supertranslation obstruction (`sw3_bms_balanced_supertranslation_nonzero_holonomy`: nonzero
     holonomy whenever the Lorentz action does not fix the edge element `act h α ≠ α`),
     `FiberSplit` blindness of both supertranslation-only observers and general Abelianizations
     (`sw3_bms_abelianization_fiber_split`), and concrete `0`-axiom sign-flip dihedral semidirect witness
     `ℤ/2ℤ ⋉ ℤ/3ℤ` (`sw3_bms_sign_flip_concrete_witness`).
2. **Radiative Shear Flux & Bondi Mass-Loss Balance (`Mathlib Std 3`):**
   - Radiative shear news flux `sw3ShearNewsFluxSq N = ∑ i, (N i)^2 ≥ 0`, Bondi mass-loss
     balance `M_B' + (Δu / (4π G)) ∑ (N i)^2 = M_B` derived directly from shear news (without
     assuming monotonicity in the step), and bridge into `Becoming.Kernel.DissipativeOpen`:
     `sw3_bondi_mass_monotone_under_shear_news`, `sw3_zero_news_recovers_stationary_bondi_mass`,
     and `sw3_nonzero_shear_strict_mass_loss`.
   - Non-overclaim `ParamIndep` lock `sw3_bms_corner_cannot_entail_4d_nonperturbative_qg`.

**Explicit Scope & Limitations (`Not proved`):**
- Models algebraic BMS semidirect covers and finite-mode truncated radiative shear flux balance;
  does not prove full 4D non-perturbative quantum gravity, diffeomorphism-invariant continuum
  asymptotic quantization, or nonlinear black-hole memory asymptotics.
-/

namespace MultiObserverQRFGluing

open Becoming
open Becoming.Kernel.Modal
open Becoming.Kernel.DissipativeOpen
open Generative
open OperationalSpace

universe u v

/-! ## Section 1: Pure `0`-Axiom Semidirect BMS Corner Group & Obstruction Core -/

set_option genSizeOfSpec false in
/-- General semidirect product corner symmetry group `H ⋉ V` pairing a non-Abelian Lorentz /
superrotation group `L` with an Abelian supertranslation group `T` and group action `act`. -/
structure BMSCornerGroup (H : Type u) (V : Type u) where
  L : NonAbelianQRFGroup H
  T : QRFGroup V
  act : H → V → V
  act_one : ∀ v, act L.one v = v
  act_mul : ∀ h₁ h₂ v, act (L.mul h₁ h₂) v = act h₁ (act h₂ v)
  act_add : ∀ h v₁ v₂, act h (T.add v₁ v₂) = T.add (act h v₁) (act h v₂)

set_option genSizeOfSpec false in
/-- Element `(rot, trans)` of a semidirect BMS corner symmetry group `H ⋉ V`. -/
structure BMSCornerElem (H : Type u) (V : Type v) where
  rot : H
  trans : V

theorem sw3_bms_elem_ext {H : Type u} {V : Type v} {x y : BMSCornerElem H V}
    (hR : x.rot = y.rot) (hT : x.trans = y.trans) : x = y := by
  cases x
  cases y
  cases hR
  cases hT
  rfl

/-- Identity element `(1, 0)` of `BMSCornerGroup`. -/
def BMSCornerGroup.one {H V : Type u} (B : BMSCornerGroup H V) : BMSCornerElem H V :=
  ⟨B.L.one, B.T.zero⟩

/-- Semidirect product composition `(h₁, v₁) * (h₂, v₂) := (h₁ h₂, v₁ + h₁ · v₂)`. -/
def BMSCornerGroup.mul {H V : Type u} (B : BMSCornerGroup H V)
    (x y : BMSCornerElem H V) : BMSCornerElem H V :=
  ⟨B.L.mul x.rot y.rot, B.T.add x.trans (B.act x.rot y.trans)⟩

/-- Semidirect product inverse `(h, v)⁻¹ := (h⁻¹, h⁻¹ · (-v))`. -/
def BMSCornerGroup.inv {H V : Type u} (B : BMSCornerGroup H V)
    (x : BMSCornerElem H V) : BMSCornerElem H V :=
  ⟨B.L.inv x.rot, B.act (B.L.inv x.rot) (B.T.neg x.trans)⟩

/-- Every group action fixes the additive identity (`0`-axiom). -/
theorem sw3_bms_act_zero {H V : Type u} (B : BMSCornerGroup H V) (h : H) :
    B.act h B.T.zero = B.T.zero :=
  calc B.act h B.T.zero
      = B.T.add (B.act h B.T.zero) B.T.zero := (B.T.add_zero _).symm
    _ = B.T.add (B.act h B.T.zero) (B.T.add (B.act h B.T.zero) (B.T.neg (B.act h B.T.zero))) :=
        congrArg (B.T.add (B.act h B.T.zero)) (B.T.add_neg_cancel _).symm
    _ = B.T.add (B.T.add (B.act h B.T.zero) (B.act h B.T.zero)) (B.T.neg (B.act h B.T.zero)) :=
        (B.T.add_assoc _ _ _).symm
    _ = B.T.add (B.act h (B.T.add B.T.zero B.T.zero)) (B.T.neg (B.act h B.T.zero)) :=
        congrArg (fun z => B.T.add z (B.T.neg (B.act h B.T.zero)))
          (B.act_add h B.T.zero B.T.zero).symm
    _ = B.T.add (B.act h B.T.zero) (B.T.neg (B.act h B.T.zero)) :=
        congrArg (fun z => B.T.add (B.act h z) (B.T.neg (B.act h B.T.zero))) (B.T.zero_add B.T.zero)
    _ = B.T.zero := B.T.add_neg_cancel _

/-- Group action commutes with additive negation (`0`-axiom). -/
theorem sw3_bms_act_neg {H V : Type u} (B : BMSCornerGroup H V) (h : H) (v : V) :
    B.act h (B.T.neg v) = B.T.neg (B.act h v) :=
  B.T.eq_neg_of_add_eq_zero
    (calc B.T.add (B.act h (B.T.neg v)) (B.act h v)
        = B.act h (B.T.add (B.T.neg v) v) := (B.act_add h (B.T.neg v) v).symm
      _ = B.act h B.T.zero := congrArg (B.act h) (B.T.neg_add_cancel v)
      _ = B.T.zero := sw3_bms_act_zero B h)

/-- **BMS Semidirect Associativity (`sw3_bms_mul_assoc`, `0`-axiom):** -/
theorem sw3_bms_mul_assoc {H V : Type u} (B : BMSCornerGroup H V)
    (x y z : BMSCornerElem H V) :
    B.mul (B.mul x y) z = B.mul x (B.mul y z) :=
  sw3_bms_elem_ext
    (B.L.mul_assoc x.rot y.rot z.rot)
    (calc B.T.add (B.T.add x.trans (B.act x.rot y.trans)) (B.act (B.L.mul x.rot y.rot) z.trans)
        = B.T.add (B.T.add x.trans (B.act x.rot y.trans)) (B.act x.rot (B.act y.rot z.trans)) :=
          congrArg (B.T.add (B.T.add x.trans (B.act x.rot y.trans))) (B.act_mul x.rot y.rot z.trans)
      _ = B.T.add x.trans (B.T.add (B.act x.rot y.trans) (B.act x.rot (B.act y.rot z.trans))) :=
          B.T.add_assoc _ _ _
      _ = B.T.add x.trans (B.act x.rot (B.T.add y.trans (B.act y.rot z.trans))) :=
          congrArg (B.T.add x.trans) (B.act_add x.rot y.trans (B.act y.rot z.trans)).symm)

/-- Left-identity law for `BMSCornerGroup` (`0`-axiom). -/
theorem sw3_bms_one_mul {H V : Type u} (B : BMSCornerGroup H V) (x : BMSCornerElem H V) :
    B.mul B.one x = x :=
  sw3_bms_elem_ext
    (B.L.one_mul x.rot)
    (calc B.T.add B.T.zero (B.act B.L.one x.trans)
        = B.act B.L.one x.trans := B.T.zero_add _
      _ = x.trans := B.act_one x.trans)

/-- **BMS Semidirect Two-Sided Inverse Law (`sw3_bms_inv`, `0`-axiom):** -/
theorem sw3_bms_inv {H V : Type u} (B : BMSCornerGroup H V) (x : BMSCornerElem H V) :
    B.mul (B.inv x) x = B.one ∧ B.mul x (B.inv x) = B.one := by
  have hLeft : B.mul (B.inv x) x = B.one :=
    sw3_bms_elem_ext
      (B.L.inv_mul_cancel x.rot)
      (calc B.T.add (B.act (B.L.inv x.rot) (B.T.neg x.trans)) (B.act (B.L.inv x.rot) x.trans)
          = B.act (B.L.inv x.rot) (B.T.add (B.T.neg x.trans) x.trans) :=
            (B.act_add (B.L.inv x.rot) (B.T.neg x.trans) x.trans).symm
        _ = B.act (B.L.inv x.rot) B.T.zero :=
            congrArg (B.act (B.L.inv x.rot)) (B.T.neg_add_cancel x.trans)
        _ = B.T.zero := sw3_bms_act_zero B (B.L.inv x.rot))
  have hRight : B.mul x (B.inv x) = B.one :=
    sw3_bms_elem_ext
      (B.L.mul_inv_cancel x.rot)
      (calc B.T.add x.trans (B.act x.rot (B.act (B.L.inv x.rot) (B.T.neg x.trans)))
          = B.T.add x.trans (B.act (B.L.mul x.rot (B.L.inv x.rot)) (B.T.neg x.trans)) :=
            congrArg (B.T.add x.trans) (B.act_mul x.rot (B.L.inv x.rot) (B.T.neg x.trans)).symm
        _ = B.T.add x.trans (B.act B.L.one (B.T.neg x.trans)) :=
            congrArg (fun z => B.T.add x.trans (B.act z (B.T.neg x.trans)))
              (B.L.mul_inv_cancel x.rot)
        _ = B.T.add x.trans (B.T.neg x.trans) :=
            congrArg (B.T.add x.trans) (B.act_one (B.T.neg x.trans))
        _ = B.T.zero := B.T.add_neg_cancel x.trans)
  exact ⟨hLeft, hRight⟩

/-- Embed any `BMSCornerGroup H V` into `NonAbelianQRFGroup (BMSCornerElem H V)` (`0`-axiom). -/
def BMSCornerGroup.toNonAbelianQRFGroup {H V : Type u}
    (B : BMSCornerGroup H V) : NonAbelianQRFGroup (BMSCornerElem H V) where
  one := B.one
  mul := B.mul
  inv := B.inv
  mul_assoc := sw3_bms_mul_assoc B
  one_mul := sw3_bms_one_mul B
  inv_mul_cancel x := (sw3_bms_inv B x).1

/-- **Non-Abelian 3-Observer BMS Čech Triangle Holonomy (`sw3_bms_triangle_holonomy`, `0`-axiom):**
Decomposes the path-ordered 3-edge BMS holonomy `gCA * (gBC * gAB)` into Lorentz rotation
holonomy and Lorentz-transported supertranslation holonomy. -/
theorem sw3_bms_triangle_holonomy {H V : Type} (B : BMSCornerGroup H V)
    (s : NonAbelianTriPatch (BMSCornerElem H V)) :
    nonAbelianTriHolonomy B.toNonAbelianQRFGroup s =
      ⟨B.L.mul s.gCA.rot (B.L.mul s.gBC.rot s.gAB.rot),
       B.T.add s.gCA.trans
         (B.T.add (B.act s.gCA.rot s.gBC.trans)
           (B.act (B.L.mul s.gCA.rot s.gBC.rot) s.gAB.trans))⟩ :=
  sw3_bms_elem_ext rfl
    (calc B.T.add s.gCA.trans (B.act s.gCA.rot (B.T.add s.gBC.trans (B.act s.gBC.rot s.gAB.trans)))
        = B.T.add s.gCA.trans
            (B.T.add (B.act s.gCA.rot s.gBC.trans) (B.act s.gCA.rot (B.act s.gBC.rot s.gAB.trans))) :=
          congrArg (B.T.add s.gCA.trans) (B.act_add s.gCA.rot s.gBC.trans (B.act s.gBC.rot s.gAB.trans))
      _ = B.T.add s.gCA.trans
            (B.T.add (B.act s.gCA.rot s.gBC.trans) (B.act (B.L.mul s.gCA.rot s.gBC.rot) s.gAB.trans)) :=
          congrArg (fun z => B.T.add s.gCA.trans (B.T.add (B.act s.gCA.rot s.gBC.trans) z))
            (B.act_mul s.gCA.rot s.gBC.rot s.gAB.trans).symm)

/-- Balanced zero-flux supertranslation triangle `((1, α), (h⁻¹, -α), (h, 0))`: total
supertranslation flux is `0` and total Lorentz holonomy is `1`. -/
def bmsBalancedTriPatch {H V : Type} (B : BMSCornerGroup H V) (h : H) (α : V) :
    NonAbelianTriPatch (BMSCornerElem H V) :=
  ⟨⟨B.L.one, α⟩, ⟨B.L.inv h, B.T.neg α⟩, ⟨h, B.T.zero⟩⟩

/-- Flat zero-rotation reference triangle `((1, α), (1, -α), (1, 0))` sharing identical
supertranslation edge shifts `(α, -α, 0)`. -/
def bmsFlatZeroRotTriPatch {H V : Type} (B : BMSCornerGroup H V) (α : V) :
    NonAbelianTriPatch (BMSCornerElem H V) :=
  ⟨⟨B.L.one, α⟩, ⟨B.L.one, B.T.neg α⟩, ⟨B.L.one, B.T.zero⟩⟩

/-- Flat Lorentz-compensated reference triangle `((1, α), (h⁻¹, -(h⁻¹ · α)), (h, 0))` sharing
identical Abelianization under every Abelian homomorphism `hom`. -/
def bmsFlatCompensatedTriPatch {H V : Type} (B : BMSCornerGroup H V) (h : H) (α : V) :
    NonAbelianTriPatch (BMSCornerElem H V) :=
  ⟨⟨B.L.one, α⟩, ⟨B.L.inv h, B.T.neg (B.act (B.L.inv h) α)⟩, ⟨h, B.T.zero⟩⟩

/-- Projection keeping only the three supertranslation edge modes `(α_AB, α_BC, α_CA)`. -/
def bmsSupertransEdgeProj {H V : Type} (s : NonAbelianTriPatch (BMSCornerElem H V)) :
    V × V × V :=
  (s.gAB.trans, s.gBC.trans, s.gCA.trans)

/-- Total Abelian supertranslation flux `α_CA + α_BC + α_AB` around the triangle. -/
def bmsSupertransFluxSum {H V : Type} (B : BMSCornerGroup H V)
    (s : NonAbelianTriPatch (BMSCornerElem H V)) : V :=
  B.T.add s.gCA.trans (B.T.add s.gBC.trans s.gAB.trans)

theorem sw3_bms_flatZeroRot_glues {H V : Type} (B : BMSCornerGroup H V) (α : V) :
    nonAbelianTriGlues B.toNonAbelianQRFGroup (bmsFlatZeroRotTriPatch B α) :=
  sw3_bms_elem_ext
    (calc B.L.mul B.L.one (B.L.mul B.L.one B.L.one)
        = B.L.mul B.L.one B.L.one := congrArg (B.L.mul B.L.one) (B.L.one_mul B.L.one)
      _ = B.L.one := B.L.one_mul B.L.one)
    (calc B.T.add B.T.zero (B.act B.L.one (B.T.add (B.T.neg α) (B.act B.L.one α)))
        = B.act B.L.one (B.T.add (B.T.neg α) (B.act B.L.one α)) := B.T.zero_add _
      _ = B.T.add (B.T.neg α) (B.act B.L.one α) := B.act_one _
      _ = B.T.add (B.T.neg α) α := congrArg (B.T.add (B.T.neg α)) (B.act_one α)
      _ = B.T.zero := B.T.neg_add_cancel α)

theorem sw3_bms_flatCompensated_glues {H V : Type} (B : BMSCornerGroup H V) (h : H) (α : V) :
    nonAbelianTriGlues B.toNonAbelianQRFGroup (bmsFlatCompensatedTriPatch B h α) :=
  let hStep1 : B.mul ⟨B.L.inv h, B.T.neg (B.act (B.L.inv h) α)⟩ ⟨B.L.one, α⟩ =
      ⟨B.L.inv h, B.T.zero⟩ :=
    sw3_bms_elem_ext
      (B.L.mul_one (B.L.inv h))
      (B.T.neg_add_cancel (B.act (B.L.inv h) α))
  calc nonAbelianTriHolonomy B.toNonAbelianQRFGroup (bmsFlatCompensatedTriPatch B h α)
      = B.mul ⟨h, B.T.zero⟩ ⟨B.L.inv h, B.T.zero⟩ :=
        congrArg (B.mul ⟨h, B.T.zero⟩) hStep1
    _ = ⟨B.L.mul h (B.L.inv h), B.T.add B.T.zero (B.act h B.T.zero)⟩ := rfl
    _ = ⟨B.L.one, B.T.zero⟩ :=
        sw3_bms_elem_ext (B.L.mul_inv_cancel h)
          ((B.T.zero_add (B.act h B.T.zero)).trans (sw3_bms_act_zero B h))

theorem sw3_bms_balanced_holonomy_eq {H V : Type} (B : BMSCornerGroup H V) (h : H) (α : V) :
    nonAbelianTriHolonomy B.toNonAbelianQRFGroup (bmsBalancedTriPatch B h α) =
      ⟨B.L.one, B.T.sub α (B.act h α)⟩ :=
  let hRot : B.L.mul h (B.L.mul (B.L.inv h) B.L.one) = B.L.one :=
    calc B.L.mul h (B.L.mul (B.L.inv h) B.L.one)
        = B.L.mul h (B.L.inv h) := congrArg (B.L.mul h) (B.L.mul_one (B.L.inv h))
      _ = B.L.one := B.L.mul_inv_cancel h
  let hTrans : B.T.add B.T.zero
      (B.T.add (B.act h (B.T.neg α)) (B.act (B.L.mul h (B.L.inv h)) α)) =
      B.T.sub α (B.act h α) :=
    calc B.T.add B.T.zero (B.T.add (B.act h (B.T.neg α)) (B.act (B.L.mul h (B.L.inv h)) α))
        = B.T.add (B.act h (B.T.neg α)) (B.act (B.L.mul h (B.L.inv h)) α) := B.T.zero_add _
      _ = B.T.add (B.T.neg (B.act h α)) (B.act B.L.one α) :=
          congr (congrArg B.T.add (sw3_bms_act_neg B h α))
            (congrArg (fun z => B.act z α) (B.L.mul_inv_cancel h))
      _ = B.T.add (B.T.neg (B.act h α)) α := congrArg (B.T.add (B.T.neg (B.act h α))) (B.act_one α)
      _ = B.T.sub α (B.act h α) := B.T.add_comm (B.T.neg (B.act h α)) α
  (sw3_bms_triangle_holonomy B (bmsBalancedTriPatch B h α)).trans (sw3_bms_elem_ext hRot hTrans)

set_option genSizeOfSpec false in
/-- Named `Prop`-valued summary for `sw3_bms_balanced_supertranslation_nonzero_holonomy`
(`0`-axiom, Gate 3b compliant). -/
structure BMSBalancedObstructionSummary {H V : Type} (B : BMSCornerGroup H V) (h : H) (α : V) :
    Prop where
  lorentzHolonomyOne :
    (nonAbelianTriHolonomy B.toNonAbelianQRFGroup (bmsBalancedTriPatch B h α)).rot = B.L.one
  supertransFluxZero : bmsSupertransFluxSum B (bmsBalancedTriPatch B h α) = B.T.zero
  holonomyFormula :
    nonAbelianTriHolonomy B.toNonAbelianQRFGroup (bmsBalancedTriPatch B h α) =
      ⟨B.L.one, B.T.sub α (B.act h α)⟩
  nonzeroHolonomy :
    nonAbelianTriHolonomy B.toNonAbelianQRFGroup (bmsBalancedTriPatch B h α) ≠ B.one
  failsToGlue : ¬ nonAbelianTriGlues B.toNonAbelianQRFGroup (bmsBalancedTriPatch B h α)
  supertransEdgeBlind :
    FiberSplit (bmsSupertransEdgeProj (H := H) (V := V)) (nonAbelianTriGlues B.toNonAbelianQRFGroup)
  supertransFluxBlind :
    FiberSplit (bmsSupertransFluxSum B) (nonAbelianTriGlues B.toNonAbelianQRFGroup)
  supertransCertRefuted :
    ∀ cert : NonAbelianTriPatch (BMSCornerElem H V) → Prop,
      Closed (fun x y => bmsSupertransEdgeProj x = bmsSupertransEdgeProj y) cert →
      ¬ ((∀ s, nonAbelianTriGlues B.toNonAbelianQRFGroup s → cert s) ∧
         (∀ s, cert s → nonAbelianTriGlues B.toNonAbelianQRFGroup s))

/-- **Balanced Zero-Flux BMS Obstruction & Supertranslation-Only `FiberSplit`
(`sw3_bms_balanced_supertranslation_nonzero_holonomy`, `0`-axiom):**
Whenever `B.act h α ≠ α` (a Lorentz / superrotation transformation `h` moves edge mode `α`), the
balanced zero-flux triangle `((1, α), (h⁻¹, -α), (h, 0))` has zero total supertranslation flux
and trivial Lorentz holonomy, yet strictly nonzero BMS holonomy `(1, α - h·α)`, creating a
`FiberSplit` against every supertranslation-only observer and refuting every supertranslation-closed
gluing certificate. -/
theorem sw3_bms_balanced_supertranslation_nonzero_holonomy {H V : Type}
    (B : BMSCornerGroup H V) (h : H) (α : V) (hFix : B.act h α ≠ α) :
    BMSBalancedObstructionSummary B h α :=
  let hHolEq := sw3_bms_balanced_holonomy_eq B h α
  let hDiffNe : B.T.sub α (B.act h α) ≠ B.T.zero := fun hZero =>
    hFix
      (calc B.act h α
          = B.T.add (B.act h α) B.T.zero := (B.T.add_zero _).symm
        _ = B.T.add (B.act h α) (B.T.add α (B.T.neg (B.act h α))) :=
            congrArg (B.T.add (B.act h α)) hZero.symm
        _ = B.T.add (B.act h α) (B.T.add (B.T.neg (B.act h α)) α) :=
            congrArg (B.T.add (B.act h α)) (B.T.add_comm α (B.T.neg (B.act h α)))
        _ = B.T.add (B.T.add (B.act h α) (B.T.neg (B.act h α))) α :=
            (B.T.add_assoc _ _ _).symm
        _ = B.T.add B.T.zero α := congrArg (fun z => B.T.add z α) (B.T.add_neg_cancel _)
        _ = α := B.T.zero_add α)
  let hNonzero : nonAbelianTriHolonomy B.toNonAbelianQRFGroup (bmsBalancedTriPatch B h α) ≠ B.one :=
    fun hOne =>
      hDiffNe (congrArg BMSCornerElem.trans (hHolEq.symm.trans hOne))
  let hFlatGlues := sw3_bms_flatZeroRot_glues B α
  { lorentzHolonomyOne := congrArg BMSCornerElem.rot hHolEq
    supertransFluxZero :=
      calc B.T.add B.T.zero (B.T.add (B.T.neg α) α)
          = B.T.add (B.T.neg α) α := B.T.zero_add _
        _ = B.T.zero := B.T.neg_add_cancel α
    holonomyFormula := hHolEq
    nonzeroHolonomy := hNonzero
    failsToGlue := hNonzero
    supertransEdgeBlind :=
      ⟨bmsFlatZeroRotTriPatch B α, bmsBalancedTriPatch B h α, rfl, hFlatGlues, hNonzero⟩
    supertransFluxBlind :=
      ⟨bmsFlatZeroRotTriPatch B α, bmsBalancedTriPatch B h α, rfl, hFlatGlues, hNonzero⟩
    supertransCertRefuted := fun cert hClosed =>
      (agree_refutes_closed_cert
        (Agree := fun x y => bmsSupertransEdgeProj x = bmsSupertransEdgeProj y)
        (PropU := nonAbelianTriGlues B.toNonAbelianQRFGroup)
        (u₁ := bmsFlatZeroRotTriPatch B α) (u₂ := bmsBalancedTriPatch B h α)
        rfl hFlatGlues hNonzero cert hClosed).2.2 }

set_option genSizeOfSpec false in
/-- Named `Prop`-valued summary for `sw3_bms_abelianization_fiber_split` (`0`-axiom). -/
structure BMSAbelianizationBlindnessSummary {H V A : Type} (B : BMSCornerGroup H V)
    {F : QRFGroup A} (hom : NonAbelianQRFHom B.toNonAbelianQRFGroup F.toNonAbelian)
    (h : H) (α : V) : Prop where
  edgeProjEqual :
    abelianEdgeProj hom (bmsFlatCompensatedTriPatch B h α) =
      abelianEdgeProj hom (bmsBalancedTriPatch B h α)
  fluxZero : abelianFluxSum hom (bmsBalancedTriPatch B h α) = F.zero
  flatGlues : nonAbelianTriGlues B.toNonAbelianQRFGroup (bmsFlatCompensatedTriPatch B h α)
  twistedFails : ¬ nonAbelianTriGlues B.toNonAbelianQRFGroup (bmsBalancedTriPatch B h α)
  edgeFiberSplit :
    FiberSplit (abelianEdgeProj hom) (nonAbelianTriGlues B.toNonAbelianQRFGroup)
  fluxFiberSplit :
    FiberSplit (abelianFluxSum hom) (nonAbelianTriGlues B.toNonAbelianQRFGroup)
  edgeCertRefuted :
    ∀ cert : NonAbelianTriPatch (BMSCornerElem H V) → Prop,
      Closed (fun x y => abelianEdgeProj hom x = abelianEdgeProj hom y) cert →
      ¬ ((∀ s, nonAbelianTriGlues B.toNonAbelianQRFGroup s → cert s) ∧
         (∀ s, cert s → nonAbelianTriGlues B.toNonAbelianQRFGroup s))

/-- **Abelianization Blindness on BMS Corner Covers (`sw3_bms_abelianization_fiber_split`, `0`-axiom):**
For ANY Abelianization `hom : B ⋉ → F` whenever `B.act h α ≠ α`, the flat Lorentz-compensated
triangle and the balanced zero-flux triangle produce identical Abelianized edges and zero scalar
flux sum, splitting `FiberSplit` and refuting every Abelianized-edge-closed certificate. -/
theorem sw3_bms_abelianization_fiber_split {H V A : Type} (B : BMSCornerGroup H V)
    {F : QRFGroup A} (hom : NonAbelianQRFHom B.toNonAbelianQRFGroup F.toNonAbelian)
    (h : H) (α : V) (hFix : B.act h α ≠ α) :
    BMSAbelianizationBlindnessSummary B hom h α :=
  let hConjTrans :
      B.mul (B.inv ⟨h, B.T.zero⟩) (B.mul ⟨B.L.one, α⟩ ⟨h, B.T.zero⟩) =
        ⟨B.L.one, B.act (B.L.inv h) α⟩ :=
    sw3_bms_elem_ext
      (calc B.L.mul (B.L.inv h) (B.L.mul B.L.one h)
          = B.L.mul (B.L.inv h) h := congrArg (B.L.mul (B.L.inv h)) (B.L.one_mul h)
        _ = B.L.one := B.L.inv_mul_cancel h)
      (calc B.T.add (B.act (B.L.inv h) (B.T.neg B.T.zero))
              (B.act (B.L.inv h) (B.T.add α (B.act B.L.one B.T.zero)))
          = B.T.add (B.T.neg (B.act (B.L.inv h) B.T.zero))
              (B.act (B.L.inv h) (B.T.add α B.T.zero)) :=
            congr (congrArg B.T.add (sw3_bms_act_neg B (B.L.inv h) B.T.zero))
              (congrArg (fun z => B.act (B.L.inv h) (B.T.add α z)) (sw3_bms_act_zero B B.L.one))
        _ = B.T.add (B.T.neg B.T.zero) (B.act (B.L.inv h) α) :=
            congr (congrArg B.T.add (congrArg B.T.neg (sw3_bms_act_zero B (B.L.inv h))))
              (congrArg (B.act (B.L.inv h)) (B.T.add_zero α))
        _ = B.T.add B.T.zero (B.act (B.L.inv h) α) :=
            congrArg (fun z => B.T.add z (B.act (B.L.inv h) α))
              (B.T.eq_neg_of_add_eq_zero (B.T.zero_add B.T.zero)).symm
        _ = B.act (B.L.inv h) α := B.T.zero_add _)
  let hHomAct : hom.map ⟨B.L.one, B.act (B.L.inv h) α⟩ = hom.map ⟨B.L.one, α⟩ :=
    calc hom.map ⟨B.L.one, B.act (B.L.inv h) α⟩
        = hom.map (B.mul (B.inv ⟨h, B.T.zero⟩) (B.mul ⟨B.L.one, α⟩ ⟨h, B.T.zero⟩)) :=
          congrArg hom.map hConjTrans.symm
      _ = F.add (hom.map (B.inv ⟨h, B.T.zero⟩))
            (F.add (hom.map ⟨B.L.one, α⟩) (hom.map ⟨h, B.T.zero⟩)) :=
          (hom.map_mul _ _).trans (congrArg (F.add _) (hom.map_mul _ _))
      _ = F.add (F.neg (hom.map ⟨h, B.T.zero⟩))
            (F.add (hom.map ⟨h, B.T.zero⟩) (hom.map ⟨B.L.one, α⟩)) :=
          congr (congrArg F.add (hom.map_inv ⟨h, B.T.zero⟩)) (F.add_comm _ _)
      _ = F.add (F.add (F.neg (hom.map ⟨h, B.T.zero⟩)) (hom.map ⟨h, B.T.zero⟩))
            (hom.map ⟨B.L.one, α⟩) :=
          (F.add_assoc _ _ _).symm
      _ = F.add F.zero (hom.map ⟨B.L.one, α⟩) :=
          congrArg (fun z => F.add z (hom.map ⟨B.L.one, α⟩)) (F.neg_add_cancel _)
      _ = hom.map ⟨B.L.one, α⟩ := F.zero_add _
  let hDecomp1 : B.mul ⟨B.L.one, B.T.neg (B.act (B.L.inv h) α)⟩ ⟨B.L.inv h, B.T.zero⟩ =
      ⟨B.L.inv h, B.T.neg (B.act (B.L.inv h) α)⟩ :=
    sw3_bms_elem_ext (B.L.one_mul (B.L.inv h))
      ((congrArg (B.T.add _) (sw3_bms_act_zero B B.L.one)).trans (B.T.add_zero _))
  let hDecomp2 : B.mul ⟨B.L.one, B.T.neg α⟩ ⟨B.L.inv h, B.T.zero⟩ = ⟨B.L.inv h, B.T.neg α⟩ :=
    sw3_bms_elem_ext (B.L.one_mul (B.L.inv h))
      ((congrArg (B.T.add _) (sw3_bms_act_zero B B.L.one)).trans (B.T.add_zero _))
  let hInvOne : B.L.inv B.L.one = B.L.one :=
    (B.L.qrf_eq_inv_of_mul_eq_one (B.L.one_mul B.L.one)).symm
  let hNeg1 : B.toNonAbelianQRFGroup.inv ⟨B.L.one, B.act (B.L.inv h) α⟩ =
      ⟨B.L.one, B.T.neg (B.act (B.L.inv h) α)⟩ :=
    sw3_bms_elem_ext hInvOne
      ((congrArg (fun z => B.act z (B.T.neg (B.act (B.L.inv h) α))) hInvOne).trans
        (B.act_one _))
  let hNeg2 : B.toNonAbelianQRFGroup.inv ⟨B.L.one, α⟩ = ⟨B.L.one, B.T.neg α⟩ :=
    sw3_bms_elem_ext hInvOne
      ((congrArg (fun z => B.act z (B.T.neg α)) hInvOne).trans (B.act_one _))
  let hBCEq : hom.map ⟨B.L.inv h, B.T.neg (B.act (B.L.inv h) α)⟩ =
      hom.map ⟨B.L.inv h, B.T.neg α⟩ :=
    calc hom.map ⟨B.L.inv h, B.T.neg (B.act (B.L.inv h) α)⟩
        = hom.map (B.mul ⟨B.L.one, B.T.neg (B.act (B.L.inv h) α)⟩ ⟨B.L.inv h, B.T.zero⟩) :=
          congrArg hom.map hDecomp1.symm
      _ = F.add (hom.map (B.toNonAbelianQRFGroup.inv ⟨B.L.one, B.act (B.L.inv h) α⟩))
            (hom.map ⟨B.L.inv h, B.T.zero⟩) :=
          (hom.map_mul _ _).trans (congrArg (fun z => F.add (hom.map z) _) hNeg1.symm)
      _ = F.add (F.neg (hom.map ⟨B.L.one, B.act (B.L.inv h) α⟩)) (hom.map ⟨B.L.inv h, B.T.zero⟩) :=
          congrArg (fun z => F.add z _) (hom.map_inv _)
      _ = F.add (F.neg (hom.map ⟨B.L.one, α⟩)) (hom.map ⟨B.L.inv h, B.T.zero⟩) :=
          congrArg (fun z => F.add (F.neg z) _) hHomAct
      _ = F.add (hom.map (B.toNonAbelianQRFGroup.inv ⟨B.L.one, α⟩)) (hom.map ⟨B.L.inv h, B.T.zero⟩) :=
          congrArg (fun z => F.add z _) (hom.map_inv _).symm
      _ = hom.map (B.mul ⟨B.L.one, B.T.neg α⟩ ⟨B.L.inv h, B.T.zero⟩) :=
          (congrArg (fun z => F.add (hom.map z) _) hNeg2).trans (hom.map_mul _ _).symm
      _ = hom.map ⟨B.L.inv h, B.T.neg α⟩ := congrArg hom.map hDecomp2
  let hEdgeEq :
      abelianEdgeProj hom (bmsFlatCompensatedTriPatch B h α) =
        abelianEdgeProj hom (bmsBalancedTriPatch B h α) :=
    congrArg (fun z => (hom.map ⟨B.L.one, α⟩, z, hom.map ⟨h, B.T.zero⟩)) hBCEq
  let hFluxEq :
      abelianFluxSum hom (bmsFlatCompensatedTriPatch B h α) =
        abelianFluxSum hom (bmsBalancedTriPatch B h α) :=
    congrArg (fun z => F.add (hom.map ⟨h, B.T.zero⟩) (F.add z (hom.map ⟨B.L.one, α⟩))) hBCEq
  let hFlatGlues : nonAbelianTriGlues B.toNonAbelianQRFGroup (bmsFlatCompensatedTriPatch B h α) :=
    sw3_bms_flatCompensated_glues B h α
  let hFluxZero : abelianFluxSum hom (bmsBalancedTriPatch B h α) = F.zero :=
    calc abelianFluxSum hom (bmsBalancedTriPatch B h α)
        = abelianFluxSum hom (bmsFlatCompensatedTriPatch B h α) := hFluxEq.symm
      _ = F.add (hom.map ⟨h, B.T.zero⟩)
            (F.add (hom.map ⟨B.L.inv h, B.T.neg (B.act (B.L.inv h) α)⟩)
              (hom.map ⟨B.L.one, α⟩)) := rfl
      _ = hom.map (nonAbelianTriHolonomy B.toNonAbelianQRFGroup
            (bmsFlatCompensatedTriPatch B h α)) :=
          (congrArg (F.add _) (hom.map_mul _ _).symm).trans (hom.map_mul _ _).symm
      _ = hom.map B.toNonAbelianQRFGroup.one := congrArg hom.map hFlatGlues
      _ = F.zero := hom.map_one
  let hTwistedFails :
      ¬ nonAbelianTriGlues B.toNonAbelianQRFGroup (bmsBalancedTriPatch B h α) :=
    (sw3_bms_balanced_supertranslation_nonzero_holonomy B h α hFix).failsToGlue
  { edgeProjEqual := hEdgeEq
    fluxZero := hFluxZero
    flatGlues := hFlatGlues
    twistedFails := hTwistedFails
    edgeFiberSplit :=
      ⟨bmsFlatCompensatedTriPatch B h α, bmsBalancedTriPatch B h α,
       hEdgeEq, hFlatGlues, hTwistedFails⟩
    fluxFiberSplit :=
      ⟨bmsFlatCompensatedTriPatch B h α, bmsBalancedTriPatch B h α,
       hFluxEq, hFlatGlues, hTwistedFails⟩
    edgeCertRefuted := fun cert hClosed =>
      (agree_refutes_closed_cert
        (Agree := fun x y => abelianEdgeProj hom x = abelianEdgeProj hom y)
        (PropU := nonAbelianTriGlues B.toNonAbelianQRFGroup)
        hEdgeEq hFlatGlues hTwistedFails cert hClosed).2.2 }

/-- Finite cyclic 3-element supertranslation charge carrier `ℤ/3ℤ` (`0`-axiom, `Init`-only). -/
inductive BMSSignFlipTriad : Type
  | z0
  | z1
  | z2

def bmsTriadAdd : BMSSignFlipTriad → BMSSignFlipTriad → BMSSignFlipTriad
  | .z0, y => y
  | x, .z0 => x
  | .z1, .z1 => .z2
  | .z1, .z2 => .z0
  | .z2, .z1 => .z0
  | .z2, .z2 => .z1

def bmsTriadNeg : BMSSignFlipTriad → BMSSignFlipTriad
  | .z0 => .z0
  | .z1 => .z2
  | .z2 => .z1

def bmsTriadQRFGroup : QRFGroup BMSSignFlipTriad where
  zero := .z0
  add := bmsTriadAdd
  neg := bmsTriadNeg
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  add_comm a b := by cases a <;> cases b <;> rfl
  zero_add a := by cases a <;> rfl
  neg_add_cancel a := by cases a <;> rfl

/-- Sign-flip action of `ℤ/2ℤ` (`Bool`) on `ℤ/3ℤ` (`BMSSignFlipTriad`): `true` negates,
`false` acts trivially (`0`-axiom). -/
def bmsSignFlipAct (b : Bool) (v : BMSSignFlipTriad) : BMSSignFlipTriad :=
  match b with
  | false => v
  | true => bmsTriadNeg v

/-- Concrete `0`-axiom dihedral semidirect group `ℤ/2ℤ ⋉ ℤ/3ℤ` (`D₃`). -/
def bmsSignFlipGroup : BMSCornerGroup Bool BMSSignFlipTriad where
  L := boolQRFGroup.toNonAbelian
  T := bmsTriadQRFGroup
  act := bmsSignFlipAct
  act_one _ := rfl
  act_mul b₁ b₂ v := by
    cases b₁ <;> cases b₂ <;> cases v <;> rfl
  act_add b v₁ v₂ := by
    cases b <;> cases v₁ <;> cases v₂ <;> rfl

/-- Parity Abelianization homomorphism `ℤ/2ℤ ⋉ ℤ/3ℤ → ℤ/2ℤ` (`0`-axiom). -/
def bmsSignFlipParityHom :
    NonAbelianQRFHom bmsSignFlipGroup.toNonAbelianQRFGroup boolQRFGroup.toNonAbelian where
  map x := x.rot
  map_mul _ _ := rfl

/-- **Concrete `0`-Axiom Sign-Flip Semidirect Witness (`sw3_bms_sign_flip_concrete_witness`, `0`-axiom):**
Instantiates `ℤ/2ℤ ⋉ ℤ/3ℤ` with `h = true` (sign flip) and `α = .z1`, proving `act true .z1 = .z2 ≠ .z1`
and witnessing both supertranslation-only and Abelianization `FiberSplit`. -/
theorem sw3_bms_sign_flip_concrete_witness :
    BMSBalancedObstructionSummary bmsSignFlipGroup true BMSSignFlipTriad.z1 ∧
    BMSAbelianizationBlindnessSummary bmsSignFlipGroup bmsSignFlipParityHom true BMSSignFlipTriad.z1 := by
  have hFix : bmsSignFlipGroup.act true BMSSignFlipTriad.z1 ≠ BMSSignFlipTriad.z1 := by
    intro hEq
    cases hEq
  exact ⟨sw3_bms_balanced_supertranslation_nonzero_holonomy bmsSignFlipGroup true BMSSignFlipTriad.z1 hFix,
    sw3_bms_abelianization_fiber_split bmsSignFlipGroup bmsSignFlipParityHom true BMSSignFlipTriad.z1 hFix⟩

/-! ## Section 2: Radiative Spin-2 Shear Flux & Bondi Mass-Loss Balance (`Mathlib Std 3`) -/

section BondiShearBalance

open scoped BigOperators

noncomputable section

/-- Total outgoing radiative shear news flux squared `σ_sq = ∑ i, (N i)^2` across spherical
harmonic modes `i : ι`. -/
def sw3ShearNewsFluxSq {ι : Type*} [Fintype ι] (N : ι → ℝ) : ℝ :=
  ∑ i : ι, (N i) ^ 2

theorem sw3_shearNewsFluxSq_nonneg {ι : Type*} [Fintype ι] (N : ι → ℝ) :
    0 ≤ sw3ShearNewsFluxSq N :=
  Finset.sum_nonneg fun i _ => sq_nonneg (N i)

theorem sw3_shearNewsFluxSq_eq_zero_iff {ι : Type*} [Fintype ι] (N : ι → ℝ) :
    sw3ShearNewsFluxSq N = 0 ↔ ∀ i : ι, N i = 0 := by
  unfold sw3ShearNewsFluxSq
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (N i))]
  refine ⟨fun h i => sq_eq_zero_iff.mp (h i (Finset.mem_univ i)),
    fun h i _ => by rw [h i, sq, mul_zero]⟩

theorem sw3_shearNewsFluxSq_pos_iff {ι : Type*} [Fintype ι] (N : ι → ℝ) :
    0 < sw3ShearNewsFluxSq N ↔ ∃ i : ι, N i ≠ 0 := by
  rw [lt_iff_le_and_ne]
  constructor
  · rintro ⟨_, hNe⟩
    by_contra hAll
    push Not at hAll
    exact hNe.symm ((sw3_shearNewsFluxSq_eq_zero_iff N).mpr hAll)
  · rintro ⟨i, hi⟩
    refine ⟨sw3_shearNewsFluxSq_nonneg N, fun hZero => ?_⟩
    exact hi ((sw3_shearNewsFluxSq_eq_zero_iff N).mp hZero.symm i)

set_option genSizeOfSpec false in
/-- Nonnegative Bondi mass state `M_B ≥ 0` on a corner cross-section. -/
structure SW3BondiMassState where
  mass : ℝ
  hMass : 0 ≤ mass

set_option genSizeOfSpec false in
/-- Outgoing gravitational-wave radiative shear news input over retarded time step `du ≥ 0`. -/
structure SW3RadiativeNewsInput (ι : Type*) where
  news : ι → ℝ
  du : ℝ
  hDu : 0 ≤ du

/-- Radiated gravitational-wave energy flux `(du / (4π G)) ∑ (N i)^2` across the step. -/
def sw3BondiFluxRate {ι : Type*} [Fintype ι] (G : ℝ) (u : SW3RadiativeNewsInput ι) : ℝ :=
  (u.du / (4 * Real.pi * G)) * sw3ShearNewsFluxSq u.news

theorem sw3_bondiFluxRate_nonneg {ι : Type*} [Fintype ι] {G : ℝ} (hG : 0 < G)
    (u : SW3RadiativeNewsInput ι) : 0 ≤ sw3BondiFluxRate G u := by
  unfold sw3BondiFluxRate
  have hDen : 0 < 4 * Real.pi * G := by positivity
  exact mul_nonneg (div_nonneg u.hDu (le_of_lt hDen)) (sw3_shearNewsFluxSq_nonneg u.news)

/-- Bondi mass-loss / Raychaudhuri focusing balance transition: `M_B' + ΔE_rad = M_B`,
derived directly from shear news `u.news` without assuming `M_B' ≤ M_B` in the predicate. -/
def sw3BondiMassLossStep {ι : Type*} [Fintype ι] (G : ℝ)
    (s : SW3BondiMassState) (u : SW3RadiativeNewsInput ι) (s' : SW3BondiMassState) : Prop :=
  s'.mass + sw3BondiFluxRate G u = s.mass

/-- Bridges radiative Bondi mass-loss balance into `Becoming.Kernel.DissipativeOpen.DiscreteDissipative`
over `OperationalSpace.realOrderedScale`, with `inRate = 0` and `outRate = ΔE_rad ≥ 0`. -/
def sw3BondiDissipative {ι : Type*} [Fintype ι] (G : ℝ) :
    DiscreteDissipative ℝ realOrderedScale SW3BondiMassState (SW3RadiativeNewsInput ι) ℝ where
  step := sw3BondiMassLossStep G
  out _ u := sw3BondiFluxRate G u
  storage s := s.mass
  inRate _ _ := 0
  outRate _ y := y
  dissipative s u s' hStep := by
    change s'.mass + sw3BondiFluxRate G u ≤ s.mass + 0
    rw [add_zero]
    exact le_of_eq hStep

set_option genSizeOfSpec false in
/-- Named `Prop`-valued summary for `sw3_bondi_mass_monotone_under_shear_news`. -/
structure SW3BondiMonotoneSummary {ι : Type*} [Fintype ι] (G : ℝ) (hG : 0 < G) : Prop where
  stepMonotone : ∀ (s : SW3BondiMassState) (u : SW3RadiativeNewsInput ι) (s' : SW3BondiMassState),
    sw3BondiMassLossStep G s u s' → s'.mass ≤ s.mass
  sublevelClosed :
    ∀ R : ℝ, Closed ((sw3BondiDissipative (ι := ι) G).allowedStepRel (fun _ _ => True))
      ((sw3BondiDissipative (ι := ι) G).sublevel R)
  sublevelGfp :
    ∀ (R : ℝ) (s₀ : SW3BondiMassState), s₀.mass ≤ R →
      Gfp (guardBoxOp ((sw3BondiDissipative (ι := ι) G).allowedStepRel (fun _ _ => True))
        ((sw3BondiDissipative (ι := ι) G).sublevel R)) s₀
  traceMonotone :
    ∀ (s₀ sₙ : SW3BondiMassState) (us : List (SW3RadiativeNewsInput ι)),
      Trace ((sw3BondiDissipative (ι := ι) G).toProcess (fun _ _ => True)) s₀ us sₙ →
      sₙ.mass ≤ s₀.mass
  tracePooledBalance :
    ∀ (s₀ sₙ : SW3BondiMassState) (us : List (SW3RadiativeNewsInput ι)),
      Trace ((sw3BondiDissipative (ι := ι) G).toProcess (fun _ _ => True)) s₀ us sₙ →
      sₙ.mass + realOrderedScale.sum us (fun u => sw3BondiFluxRate G u) ≤ s₀.mass

/-- **Bondi Mass-Loss Monotonicity Under Radiative Shear News
(`sw3_bondi_mass_monotone_under_shear_news`):**
Derives `M_B' ≤ M_B`, `Modal.Closed` sublevel invariance, `Modal.Gfp` viability certificates,
`Generative.Trace` monotonicity, and pooled radiated-energy balance directly from
`sw3BondiMassLossStep` and `DiscreteDissipative.trace_paired_le`. -/
theorem sw3_bondi_mass_monotone_under_shear_news {ι : Type*} [Fintype ι] (G : ℝ) (hG : 0 < G) :
    SW3BondiMonotoneSummary (ι := ι) G hG := by
  let D := sw3BondiDissipative (ι := ι) G
  let Allowed : SW3BondiMassState → SW3RadiativeNewsInput ι → Prop := fun _ _ => True
  have hNeu : ∀ s u, Allowed s u → realOrderedScale.le (D.inRate u (D.out s u)) (D.outRate u (D.out s u)) :=
    fun s u _ => sw3_bondiFluxRate_nonneg hG u
  have hStepMono : ∀ (s : SW3BondiMassState) (u : SW3RadiativeNewsInput ι) (s' : SW3BondiMassState),
      sw3BondiMassLossStep G s u s' → s'.mass ≤ s.mass := by
    intro s u s' hStep
    unfold sw3BondiMassLossStep at hStep
    have hFlux := sw3_bondiFluxRate_nonneg hG u
    linarith [hStep]
  have hPooled : ∀ s₀ sₙ us, Trace (D.toProcess Allowed) s₀ us sₙ →
      sₙ.mass + realOrderedScale.sum us (fun u => sw3BondiFluxRate G u) ≤ s₀.mass := by
    intro s₀ sₙ us hTr
    have hInt : Interchange realOrderedScale := fun a b c d => add_add_add_comm a b c d
    have hPair := D.trace_paired_le hInt
      (P := D.toProcess Allowed)
      (fun u => sw3BondiFluxRate G u) (fun _ => (0 : ℝ))
      (fun _ _ _ h => h.2) (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl) hTr
    have hZeroIn : realOrderedScale.sum us (fun _ => (0 : ℝ)) = 0 := by
      clear hPair hTr
      induction us with
      | nil => rfl
      | cons hd tl ih =>
        change (0 : ℝ) + realOrderedScale.sum tl (fun _ => (0 : ℝ)) = 0
        rw [ih, add_zero]
    change sₙ.mass + realOrderedScale.sum us (fun u => sw3BondiFluxRate G u) ≤
        s₀.mass + realOrderedScale.sum us (fun _ => (0 : ℝ)) at hPair
    rwa [hZeroIn, add_zero] at hPair
  exact
    { stepMonotone := hStepMono
      sublevelClosed := fun R => neutral_pair_invariant D R realOrderedScale_rightCancellative hNeu
      sublevelGfp := fun R s₀ hSub =>
        (neutral_pair_gfp_viability D R realOrderedScale_rightCancellative hNeu
          (fun _ h => h) hSub).1
      traceMonotone := fun s₀ sₙ us hTr => D.storage_trace_le realOrderedScale_rightCancellative hNeu hTr
      tracePooledBalance := hPooled }

/-- **Zero-News Stationary Bondi Mass Recovery (`sw3_zero_news_recovers_stationary_bondi_mass`):**
When all shear news modes vanish (`∀ i, u.news i = 0`), radiated flux vanishes (`ΔE_rad = 0`)
and Bondi mass is strictly stationary (`M_B' = M_B`). -/
theorem sw3_zero_news_recovers_stationary_bondi_mass {ι : Type*} [Fintype ι] (G : ℝ)
    (u : SW3RadiativeNewsInput ι) (hZero : ∀ i : ι, u.news i = 0) :
    sw3ShearNewsFluxSq u.news = 0 ∧
    sw3BondiFluxRate G u = 0 ∧
    (∀ s s' : SW3BondiMassState, sw3BondiMassLossStep G s u s' → s'.mass = s.mass) := by
  have hSq : sw3ShearNewsFluxSq u.news = 0 := (sw3_shearNewsFluxSq_eq_zero_iff u.news).mpr hZero
  have hRate : sw3BondiFluxRate G u = 0 := by
    unfold sw3BondiFluxRate
    rw [hSq, mul_zero]
  refine ⟨hSq, hRate, fun s s' hStep => ?_⟩
  unfold sw3BondiMassLossStep at hStep
  rw [hRate, add_zero] at hStep
  exact hStep

/-- **Nonzero Shear Strict Bondi Mass Loss (`sw3_nonzero_shear_strict_mass_loss`):**
Whenever `G > 0`, `du > 0`, and at least one shear news mode is nonzero (`∃ i, u.news i ≠ 0`),
radiated flux is strictly positive (`0 < ΔE_rad`) and Bondi mass strictly decreases (`M_B' < M_B`),
with an inhabited concrete dynamical step witness. -/
theorem sw3_nonzero_shear_strict_mass_loss {ι : Type*} [Fintype ι] (G : ℝ) (hG : 0 < G)
    (u : SW3RadiativeNewsInput ι) (hDu : 0 < u.du) (hNews : ∃ i : ι, u.news i ≠ 0) :
    0 < sw3ShearNewsFluxSq u.news ∧
    0 < sw3BondiFluxRate G u ∧
    (∀ s s' : SW3BondiMassState, sw3BondiMassLossStep G s u s' → s'.mass < s.mass) ∧
    (∃ s s' : SW3BondiMassState, sw3BondiMassLossStep G s u s' ∧ s'.mass < s.mass) := by
  have hSqPos : 0 < sw3ShearNewsFluxSq u.news := (sw3_shearNewsFluxSq_pos_iff u.news).mpr hNews
  have hDen : 0 < 4 * Real.pi * G := by positivity
  have hRatePos : 0 < sw3BondiFluxRate G u := by
    unfold sw3BondiFluxRate
    exact mul_pos (div_pos hDu hDen) hSqPos
  have hLoss : ∀ s s' : SW3BondiMassState, sw3BondiMassLossStep G s u s' → s'.mass < s.mass := by
    intro s s' hStep
    unfold sw3BondiMassLossStep at hStep
    linarith [hStep, hRatePos]
  let s₀ : SW3BondiMassState := ⟨sw3BondiFluxRate G u + 1, by linarith [hRatePos]⟩
  let s₁ : SW3BondiMassState := ⟨1, zero_le_one⟩
  have hStep01 : sw3BondiMassLossStep G s₀ u s₁ := by
    unfold sw3BondiMassLossStep
    dsimp [s₀, s₁]
    ring
  exact ⟨hSqPos, hRatePos, hLoss, ⟨s₀, s₁, hStep01, hLoss s₀ s₁ hStep01⟩⟩

set_option genSizeOfSpec false in
/-- Configuration bundling 4D BMS corner symmetry and truncated radiative spin-2 shear modes. -/
structure SW3BMSEdgeShearConfig where
  G : ℝ
  hG : 0 < G
  nModes : ℕ
  hnModes : 0 < nModes

def sw3CanonicalBMSEdgeShearConfig : SW3BMSEdgeShearConfig where
  G := 1
  hG := zero_lt_one
  nModes := 3
  hnModes := by norm_num

/-- Joint SW3 BMS corner & radiative shear law. -/
def SW3BMSEdgeModesAndShearLaw (cfg : SW3BMSEdgeShearConfig) : Prop :=
  (BMSBalancedObstructionSummary bmsSignFlipGroup true BMSSignFlipTriad.z1 ∧
    BMSAbelianizationBlindnessSummary bmsSignFlipGroup bmsSignFlipParityHom true BMSSignFlipTriad.z1) ∧
  SW3BondiMonotoneSummary (ι := Fin cfg.nModes) cfg.G cfg.hG ∧
  (∃ u : SW3RadiativeNewsInput (Fin cfg.nModes),
    0 < sw3BondiFluxRate cfg.G u ∧
    ∃ s s' : SW3BondiMassState, sw3BondiMassLossStep cfg.G s u s' ∧ s'.mass < s.mass)

theorem sw3_bmsEdgeModesAndShearLaw_holds (cfg : SW3BMSEdgeShearConfig) :
    SW3BMSEdgeModesAndShearLaw cfg := by
  let idx0 : Fin cfg.nModes := ⟨0, cfg.hnModes⟩
  let u : SW3RadiativeNewsInput (Fin cfg.nModes) :=
    { news := fun i => if i = idx0 then 1 else 0
      du := 1
      hDu := zero_le_one }
  have hNews : ∃ i : Fin cfg.nModes, u.news i ≠ 0 := ⟨idx0, by simp [u]⟩
  have hStrict := sw3_nonzero_shear_strict_mass_loss cfg.G cfg.hG u one_pos hNews
  exact ⟨sw3_bms_sign_flip_concrete_witness,
    sw3_bondi_mass_monotone_under_shear_news (ι := Fin cfg.nModes) cfg.G cfg.hG,
    ⟨u, hStrict.2.1, hStrict.2.2.2⟩⟩

theorem sw3_bmsEdgeModesAndShearLaw_inhabited :
    SW3BMSEdgeModesAndShearLaw sw3CanonicalBMSEdgeShearConfig :=
  sw3_bmsEdgeModesAndShearLaw_holds sw3CanonicalBMSEdgeShearConfig

set_option genSizeOfSpec false in
/-- External specification for full 4D non-perturbative quantum gravity (Strong Wall 2). -/
structure SW3FourDNonperturbativeQGSpec where
  planckScale : ℝ
  nonperturbative4DQGCertified : Prop

def sw3Unproved4DNonperturbativeQG : SW3FourDNonperturbativeQGSpec where
  planckScale := 1
  nonperturbative4DQGCertified := False

def SW3BMSLawWith4DQG (cfg : SW3BMSEdgeShearConfig)
    (_ : SW3FourDNonperturbativeQGSpec) : Prop :=
  SW3BMSEdgeModesAndShearLaw cfg

def SW3FourDNonperturbativeQGCertified (spec : SW3FourDNonperturbativeQGSpec) : Prop :=
  spec.nonperturbative4DQGCertified

/-- **Non-Overclaim `ParamIndep` Lock (`sw3_bms_corner_cannot_entail_4d_nonperturbative_qg`):**
Via `Becoming.Kernel.Modal.ParamIndep`, semidirect BMS corner edge-mode holonomy and finite-mode
Bondi shear balance never entail full 4D non-perturbative quantum gravity. -/
theorem sw3_bms_corner_cannot_entail_4d_nonperturbative_qg
    (spec : SW3FourDNonperturbativeQGSpec) :
    ParamIndep SW3BMSLawWith4DQG ∧
    ¬ ∀ cfg s, SW3BMSLawWith4DQG cfg s → SW3FourDNonperturbativeQGCertified s := by
  have hInd : ParamIndep SW3BMSLawWith4DQG := fun _ _ _ h => h
  have hWit : SW3BMSLawWith4DQG sw3CanonicalBMSEdgeShearConfig spec :=
    sw3_bmsEdgeModesAndShearLaw_inhabited
  have hFail : ¬ SW3FourDNonperturbativeQGCertified sw3Unproved4DNonperturbativeQG := id
  exact ⟨hInd, hInd.cannot_entail
    (d := sw3CanonicalBMSEdgeShearConfig) (v := spec) (v₀ := sw3Unproved4DNonperturbativeQG)
    hWit hFail⟩

end

end BondiShearBalance

end MultiObserverQRFGluing
