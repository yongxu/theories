import MultiObserverQRFGluing.RelationalGluingCore
import Becoming.Kernel.Modal
import Becoming.FinitePrefixFirewall
import OperationalSpace.Base
import QuantumFrontierFoundations.ObserverCrossedProductAndCausalSets
import TypeIIIQNEC.HalfSidedModularInclusion
import TypeIIIQNEC.ArakiQNECAndCLPWBridge
import CFP9AnalyticFrontiers.UnifiedMotherLaw
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# Non-Abelian $SU(2)$ QRF Holonomy & Abelianization `FiberSplit` (`MultiObserverQRFGluing.NonAbelianQRFHolonomy`)

Deepens Route 3A (`MultiObserverQRFGluing`) from Abelian shift covers to non-Abelian gauge-covariant
QRF holonomy and concrete $SU(2)$ / Pauli Gauss-law gravitational dressing:

1. **Pure `0`-Axiom Non-Abelian 1-Cocycle & Abelianization Blindness Core (`[]` axioms):**
   - `NonAbelianQRFGroup`, `NonAbelianQRFPatchCover`, `nonabelian_qrf_gauge_covariance`,
     `nonabelian_qrf_cycle_holonomy_conj_invariant`, and `nonabelian_qrf_cech_cocycle_gluing_iff`:
     local observer gauge transformations conjugate closed-loop holonomies while preserving the
     vanishing-holonomy gluing criterion.
   - `nonabelian_commutator_abelianization_fiber_split` & `d3_abelianization_blind_to_commutator_holonomy`:
     any homomorphism into an Abelian `QRFGroup` collapses commutators (`map [b, a] = 0`), creating a
     `Becoming.Kernel.Modal.FiberSplit` where a flat loop and a commutator-twisted loop share identical
     Abelianized edges and zero scalar flux sum (admitting a global solution in
     `RelationalGluingCore.triangleLinearSystem`), refuting every scalar-flux-closed certificate via
     `Becoming.Kernel.Modal.agree_refutes_closed_cert`.
2. **Concrete $SU(2)$ / Pauli Gauss-Law Dressing on `ℂ^2` (`Matrix (Fin 2) (Fin 2) ℂ`):**
   - Exact $SU(2)$ exponential formula `su2_exp_formula` (`exp(i t (n·σ)) = cos t • 1 + (i sin t) • (n·σ)`)
     proved via `HasDerivAt` and `is_const_of_deriv_eq_zero`, together with unitarity `su2Exp_isUnitary`.
   - Strong-coupling unitary saturation ceiling `su2_unitary_saturation_ceiling`: for any unitary
     `U`, `‖qubitOp U - 1‖ ≤ 2`, forcing `‖qubitOp U - 1‖ / |G * Φ| < 9 / 10` whenever `20 / 9 < |G * Φ|`
     (formally explaining `P_QRF_2`).
   - Gauge-covariant frame cancellation `su2_dressed_loop_gauge_covariance` and exact `G = 0` / aligned
     flat recovery `su2_dressed_loop_flat_recovery`.
   - Irreducible quadratic $O(G^2 |\phi_1 \phi_2|)$ BCH curvature obstruction via `HasDerivAt`
     (`su2_bch_quadratic_curvature_hasDerivAt`) proving `(8 / π^2) * G^2 * |φ₁ * φ₂| ≤ ‖qubitOp U_comm - 1‖`
     on the zero-linear-flux commutator loop, and non-Abelian `(σ_x, σ_y, σ_z)` triangle obstruction
     under zero scalar flux `φ₁ + φ₂ + φ₃ = 0` (`pauli_triangle_zero_flux_nonabelian_obstruction`,
     formally explaining `P_QRF_6`).
3. **`MotherSystem` Fold & Open-Frontier / Epistemic `ParamIndep` Locks:**
   - `nonAbelianQRFMotherSystem` & `nonabelian_qrf_mother_system_fiber_split` (`MotherLawProperties` +
     `FiberSplit` + `mother_fiber_split_refutes_global_cert` + CLPW `cShift` `ParamIndep`).
   - Wall 1 (`nonabelian_qrf_cannot_entail_4d_continuum_qft`), Strong Wall 2
     (`nonabelian_qrf_cannot_entail_nonperturbative_strong_qg`), Boundary 1 `验 ⊭`
     (`nonabelian_qrf_finite_window_cannot_certify_global_gluing`), and Boundary 2 `独 ⊭`
     (`nonabelian_qrf_evaluative_non_entails`).

**Explicit Scope, Limitations & Non-Overclaim Boundaries (`Not proved`):**
- Does not establish existence of continuum 4D interacting QFT (Wall 1) or full non-perturbative
  quantum gravity beyond finite-dimensional $SU(2)$ Pauli dressing and CLPW clocks (Strong Wall 2).
- Finite-horizon holonomy verification never certifies global zero holonomy (`验 ⊭`), and descriptive
  QRF gluing laws never entail normative orientation (`独 ⊭`).
-/

namespace MultiObserverQRFGluing

open Becoming
open Becoming.Kernel.Modal
open Becoming.FinitePrefixFirewall
open OperationalSpace
open QuantumOperatorLayer
open QuantumMultiBody
open CausalFlowPhysics
open ScaleRenormalization.RenormalizationCore
open QuantumFrontierFoundations
open TypeIIIQNEC
open CFP9AnalyticFrontiers
open scoped Matrix

universe u

/-! ## Section 1: Pure `0`-Axiom Non-Abelian 1-Cocycle & Abelianization `FiberSplit` Core -/

set_option genSizeOfSpec false in
/-- Multiplicative group of non-Abelian relative QRF frame transitions. -/
structure NonAbelianQRFGroup (G : Type u) where
  one : G
  mul : G → G → G
  inv : G → G
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  inv_mul_cancel : ∀ a, mul (inv a) a = one

def NonAbelianQRFGroup.div {G : Type u} (N : NonAbelianQRFGroup G) (a b : G) : G :=
  N.mul a (N.inv b)

def NonAbelianQRFGroup.conj {G : Type u} (N : NonAbelianQRFGroup G) (g x : G) : G :=
  N.mul (N.mul g x) (N.inv g)

def NonAbelianQRFGroup.commutator {G : Type u} (N : NonAbelianQRFGroup G) (a b : G) : G :=
  N.mul (N.mul a b) (N.mul (N.inv a) (N.inv b))

theorem NonAbelianQRFGroup.mul_inv_cancel {G : Type u} (N : NonAbelianQRFGroup G) (a : G) :
    N.mul a (N.inv a) = N.one :=
  let b := N.mul a (N.inv a)
  calc N.mul a (N.inv a)
      = N.mul N.one b := (N.one_mul b).symm
    _ = N.mul (N.mul (N.inv b) b) b :=
        congrArg (fun z => N.mul z b) (N.inv_mul_cancel b).symm
    _ = N.mul (N.inv b) (N.mul b b) := N.mul_assoc (N.inv b) b b
    _ = N.mul (N.inv b) (N.mul (N.mul a (N.inv a)) (N.mul a (N.inv a))) := rfl
    _ = N.mul (N.inv b) (N.mul a (N.mul (N.inv a) (N.mul a (N.inv a)))) :=
        congrArg (N.mul (N.inv b)) (N.mul_assoc a (N.inv a) (N.mul a (N.inv a)))
    _ = N.mul (N.inv b) (N.mul a (N.mul (N.mul (N.inv a) a) (N.inv a))) :=
        congrArg (fun z => N.mul (N.inv b) (N.mul a z)) (N.mul_assoc (N.inv a) a (N.inv a)).symm
    _ = N.mul (N.inv b) (N.mul a (N.mul N.one (N.inv a))) :=
        congrArg (fun z => N.mul (N.inv b) (N.mul a (N.mul z (N.inv a)))) (N.inv_mul_cancel a)
    _ = N.mul (N.inv b) (N.mul a (N.inv a)) :=
        congrArg (fun z => N.mul (N.inv b) (N.mul a z)) (N.one_mul (N.inv a))
    _ = N.one := N.inv_mul_cancel b

theorem NonAbelianQRFGroup.mul_one {G : Type u} (N : NonAbelianQRFGroup G) (a : G) :
    N.mul a N.one = a :=
  calc N.mul a N.one
      = N.mul a (N.mul (N.inv a) a) := congrArg (N.mul a) (N.inv_mul_cancel a).symm
    _ = N.mul (N.mul a (N.inv a)) a := (N.mul_assoc a (N.inv a) a).symm
    _ = N.mul N.one a := congrArg (fun z => N.mul z a) (N.mul_inv_cancel a)
    _ = a := N.one_mul a

theorem NonAbelianQRFGroup.qrf_inv_inv {G : Type u} (N : NonAbelianQRFGroup G) (a : G) :
    N.inv (N.inv a) = a :=
  calc N.inv (N.inv a)
      = N.mul (N.inv (N.inv a)) N.one := (N.mul_one _).symm
    _ = N.mul (N.inv (N.inv a)) (N.mul (N.inv a) a) :=
        congrArg (N.mul (N.inv (N.inv a))) (N.inv_mul_cancel a).symm
    _ = N.mul (N.mul (N.inv (N.inv a)) (N.inv a)) a :=
        (N.mul_assoc (N.inv (N.inv a)) (N.inv a) a).symm
    _ = N.mul N.one a := congrArg (fun z => N.mul z a) (N.inv_mul_cancel (N.inv a))
    _ = a := N.one_mul a

theorem NonAbelianQRFGroup.inv_mul_rev {G : Type u} (N : NonAbelianQRFGroup G) (a b : G) :
    N.inv (N.mul a b) = N.mul (N.inv b) (N.inv a) :=
  calc N.inv (N.mul a b)
      = N.mul (N.inv (N.mul a b)) N.one := (N.mul_one _).symm
    _ = N.mul (N.inv (N.mul a b)) (N.mul (N.mul a b) (N.mul (N.inv b) (N.inv a))) :=
        congrArg (N.mul (N.inv (N.mul a b)))
          (calc N.one
              = N.mul a (N.inv a) := (N.mul_inv_cancel a).symm
            _ = N.mul a (N.mul N.one (N.inv a)) :=
                congrArg (N.mul a) (N.one_mul (N.inv a)).symm
            _ = N.mul a (N.mul (N.mul b (N.inv b)) (N.inv a)) :=
                congrArg (fun z => N.mul a (N.mul z (N.inv a))) (N.mul_inv_cancel b).symm
            _ = N.mul a (N.mul b (N.mul (N.inv b) (N.inv a))) :=
                congrArg (N.mul a) (N.mul_assoc b (N.inv b) (N.inv a))
            _ = N.mul (N.mul a b) (N.mul (N.inv b) (N.inv a)) :=
                (N.mul_assoc a b (N.mul (N.inv b) (N.inv a))).symm)
    _ = N.mul (N.mul (N.inv (N.mul a b)) (N.mul a b)) (N.mul (N.inv b) (N.inv a)) :=
        (N.mul_assoc _ _ _).symm
    _ = N.mul N.one (N.mul (N.inv b) (N.inv a)) :=
        congrArg (fun z => N.mul z (N.mul (N.inv b) (N.inv a))) (N.inv_mul_cancel (N.mul a b))
    _ = N.mul (N.inv b) (N.inv a) := N.one_mul _

theorem NonAbelianQRFGroup.div_mul_div {G : Type u} (N : NonAbelianQRFGroup G) (a b c : G) :
    N.mul (N.div c b) (N.div b a) = N.div c a :=
  calc N.mul (N.mul c (N.inv b)) (N.mul b (N.inv a))
      = N.mul c (N.mul (N.inv b) (N.mul b (N.inv a))) := N.mul_assoc _ _ _
    _ = N.mul c (N.mul (N.mul (N.inv b) b) (N.inv a)) :=
        congrArg (N.mul c) (N.mul_assoc (N.inv b) b (N.inv a)).symm
    _ = N.mul c (N.mul N.one (N.inv a)) :=
        congrArg (fun z => N.mul c (N.mul z (N.inv a))) (N.inv_mul_cancel b)
    _ = N.mul c (N.inv a) := congrArg (N.mul c) (N.one_mul (N.inv a))

theorem NonAbelianQRFGroup.eq_div_of_mul_eq {G : Type u} (N : NonAbelianQRFGroup G) {x a b : G}
    (h : N.mul x a = b) : x = N.div b a :=
  calc x = N.mul x N.one := (N.mul_one x).symm
    _ = N.mul x (N.mul a (N.inv a)) := congrArg (N.mul x) (N.mul_inv_cancel a).symm
    _ = N.mul (N.mul x a) (N.inv a) := (N.mul_assoc x a (N.inv a)).symm
    _ = N.mul b (N.inv a) := congrArg (fun z => N.mul z (N.inv a)) h

theorem NonAbelianQRFGroup.qrf_eq_inv_of_mul_eq_one {G : Type u} (N : NonAbelianQRFGroup G) {a b : G}
    (h : N.mul a b = N.one) : a = N.inv b :=
  calc a = N.mul a N.one := (N.mul_one a).symm
    _ = N.mul a (N.mul b (N.inv b)) := congrArg (N.mul a) (N.mul_inv_cancel b).symm
    _ = N.mul (N.mul a b) (N.inv b) := (N.mul_assoc a b (N.inv b)).symm
    _ = N.mul N.one (N.inv b) := congrArg (fun z => N.mul z (N.inv b)) h
    _ = N.inv b := N.one_mul (N.inv b)

theorem NonAbelianQRFGroup.conj_eq_one_iff {G : Type u} (N : NonAbelianQRFGroup G) (g x : G) :
    N.conj g x = N.one ↔ x = N.one :=
  ⟨fun h =>
     calc x = N.mul x N.one := (N.mul_one x).symm
       _ = N.mul (N.mul (N.inv g) (N.mul g x)) (N.mul (N.inv g) g) :=
             congr (congrArg N.mul
               (calc x = N.mul N.one x := (N.one_mul x).symm
                  _ = N.mul (N.mul (N.inv g) g) x :=
                      congrArg (fun z => N.mul z x) (N.inv_mul_cancel g).symm
                  _ = N.mul (N.inv g) (N.mul g x) := N.mul_assoc _ _ _))
               (N.inv_mul_cancel g).symm
       _ = N.mul (N.inv g) (N.mul (N.mul (N.mul g x) (N.inv g)) g) :=
             calc N.mul (N.mul (N.inv g) (N.mul g x)) (N.mul (N.inv g) g)
                 = N.mul (N.inv g) (N.mul (N.mul g x) (N.mul (N.inv g) g)) := N.mul_assoc _ _ _
               _ = N.mul (N.inv g) (N.mul (N.mul (N.mul g x) (N.inv g)) g) :=
                   congrArg (N.mul (N.inv g)) (N.mul_assoc (N.mul g x) (N.inv g) g).symm
       _ = N.mul (N.inv g) (N.mul N.one g) :=
             congrArg (fun z => N.mul (N.inv g) (N.mul z g)) h
       _ = N.mul (N.inv g) g := congrArg (N.mul (N.inv g)) (N.one_mul g)
       _ = N.one := N.inv_mul_cancel g,
   fun h =>
     calc N.conj g x
         = N.mul (N.mul g N.one) (N.inv g) := congrArg (fun z => N.mul (N.mul g z) (N.inv g)) h
       _ = N.mul g (N.inv g) := congrArg (fun z => N.mul z (N.inv g)) (N.mul_one g)
       _ = N.one := N.mul_inv_cancel g⟩

/-- Embed any Abelian `QRFGroup` into `NonAbelianQRFGroup`. -/
def QRFGroup.toNonAbelian {G : Type u} (F : QRFGroup G) : NonAbelianQRFGroup G where
  one := F.zero
  mul := F.add
  inv := F.neg
  mul_assoc := F.add_assoc
  one_mul := F.zero_add
  inv_mul_cancel := F.neg_add_cancel

/-- Concrete Abelian `ℤ/2ℤ` group on `Bool` (`0`-axiom). -/
def boolQRFGroup : QRFGroup Bool where
  zero := false
  add := Bool.xor
  neg := id
  add_assoc := Bool.xor_assoc
  add_comm := Bool.xor_comm
  zero_add := Bool.false_xor
  neg_add_cancel := Bool.xor_self

set_option genSizeOfSpec false in
/-- Group homomorphism between QRF transition groups. -/
structure NonAbelianQRFHom {G H : Type u} (N : NonAbelianQRFGroup G) (M : NonAbelianQRFGroup H) where
  map : G → H
  map_mul : ∀ a b, map (N.mul a b) = M.mul (map a) (map b)

theorem NonAbelianQRFHom.map_one {G H : Type u} {N : NonAbelianQRFGroup G}
    {M : NonAbelianQRFGroup H} (hom : NonAbelianQRFHom N M) : hom.map N.one = M.one :=
  calc hom.map N.one
      = M.mul M.one (hom.map N.one) := (M.one_mul _).symm
    _ = M.mul (M.mul (M.inv (hom.map N.one)) (hom.map N.one)) (hom.map N.one) :=
        congrArg (fun z => M.mul z (hom.map N.one)) (M.inv_mul_cancel _).symm
    _ = M.mul (M.inv (hom.map N.one)) (M.mul (hom.map N.one) (hom.map N.one)) :=
        M.mul_assoc _ _ _
    _ = M.mul (M.inv (hom.map N.one)) (hom.map (N.mul N.one N.one)) :=
        congrArg (M.mul (M.inv (hom.map N.one))) (hom.map_mul N.one N.one).symm
    _ = M.mul (M.inv (hom.map N.one)) (hom.map N.one) :=
        congrArg (M.mul (M.inv (hom.map N.one))) (congrArg hom.map (N.one_mul N.one))
    _ = M.one := M.inv_mul_cancel _

theorem NonAbelianQRFHom.map_inv {G H : Type u} {N : NonAbelianQRFGroup G}
    {M : NonAbelianQRFGroup H} (hom : NonAbelianQRFHom N M) (a : G) :
    hom.map (N.inv a) = M.inv (hom.map a) :=
  M.qrf_eq_inv_of_mul_eq_one
    (calc M.mul (hom.map (N.inv a)) (hom.map a)
        = hom.map (N.mul (N.inv a) a) := (hom.map_mul (N.inv a) a).symm
      _ = hom.map N.one := congrArg hom.map (N.inv_mul_cancel a)
      _ = M.one := hom.map_one)

theorem NonAbelianQRFHom.map_commutator_zero {G H : Type u} {N : NonAbelianQRFGroup G}
    {F : QRFGroup H} (hom : NonAbelianQRFHom N F.toNonAbelian) (a b : G) :
    hom.map (N.commutator a b) = F.zero :=
  calc hom.map (N.mul (N.mul a b) (N.mul (N.inv a) (N.inv b)))
      = F.add (F.add (hom.map a) (hom.map b)) (F.add (hom.map (N.inv a)) (hom.map (N.inv b))) :=
        (hom.map_mul _ _).trans (congr (congrArg F.add (hom.map_mul a b)) (hom.map_mul (N.inv a) (N.inv b)))
    _ = F.add (F.add (hom.map a) (hom.map b)) (F.add (F.neg (hom.map a)) (F.neg (hom.map b))) :=
        congrArg (F.add (F.add (hom.map a) (hom.map b)))
          (congr (congrArg F.add (hom.map_inv a)) (hom.map_inv b))
    _ = F.add (F.add (hom.map a) (hom.map b)) (F.neg (F.add (hom.map a) (hom.map b))) :=
        congrArg (F.add (F.add (hom.map a) (hom.map b))) (F.neg_add (hom.map a) (hom.map b)).symm
    _ = F.zero := F.add_neg_cancel _

set_option genSizeOfSpec false in
/-- Non-Abelian multi-observer QRF patch cover assigning group-valued transition `transition i j : G`. -/
structure NonAbelianQRFPatchCover (Obs : Type) (G : Type) (N : NonAbelianQRFGroup G) where
  transition : Obs → Obs → G

def NonAbelianQRFPatchCover.GluesToGlobalFrame {Obs G : Type} {N : NonAbelianQRFGroup G}
    (cover : NonAbelianQRFPatchCover Obs G N) : Prop :=
  ∃ frame : Obs → G, ∀ i j : Obs, cover.transition i j = N.div (frame j) (frame i)

def NonAbelianQRFPatchCover.TriangleCocycleOne {Obs G : Type} {N : NonAbelianQRFGroup G}
    (cover : NonAbelianQRFPatchCover Obs G N) : Prop :=
  ∀ i j k : Obs, N.mul (cover.transition j k) (cover.transition i j) = cover.transition i k

/-- Path-ordered non-Abelian walk holonomy (operator-composition order `U_last * ... * U_first`). -/
def NonAbelianQRFPatchCover.walkHolonomy {Obs G : Type} {N : NonAbelianQRFGroup G}
    (cover : NonAbelianQRFPatchCover Obs G N) : Obs → List Obs → G
  | _, [] => N.one
  | u, v :: vs => N.mul (NonAbelianQRFPatchCover.walkHolonomy cover v vs) (cover.transition u v)

def NonAbelianQRFPatchCover.CycleHolonomyVanishes {Obs G : Type} {N : NonAbelianQRFGroup G}
    (cover : NonAbelianQRFPatchCover Obs G N) : Prop :=
  ∀ (o : Obs) (path : List Obs), cover.walkHolonomy o (path ++ [o]) = N.one

/-- Local observer frame gauge transformation `g_ij ↦ gauge j * g_ij * (gauge i)⁻¹`. -/
def NonAbelianQRFPatchCover.gaugeTransform {Obs G : Type} {N : NonAbelianQRFGroup G}
    (cover : NonAbelianQRFPatchCover Obs G N) (gauge : Obs → G) :
    NonAbelianQRFPatchCover Obs G N where
  transition i j := N.mul (gauge j) (N.mul (cover.transition i j) (N.inv (gauge i)))

/-- **Non-Abelian Walk Gauge Covariance (`nonabelian_qrf_gauge_covariance`, `0` axioms):**
Under local observer reparametrization `gauge : Obs → G`, path holonomy transforms covariantly by
endpoint conjugation `gauge (last) * H * (gauge start)⁻¹`. -/
theorem nonabelian_qrf_gauge_covariance {Obs G : Type} {N : NonAbelianQRFGroup G}
    (cover : NonAbelianQRFPatchCover Obs G N) (gauge : Obs → G) :
    ∀ (u : Obs) (path : List Obs),
      (cover.gaugeTransform gauge).walkHolonomy u path =
        N.mul (gauge (QRFPatchCover.walkLast u path))
          (N.mul (cover.walkHolonomy u path) (N.inv (gauge u)))
  | u, [] =>
      calc N.one
          = N.mul (gauge u) (N.inv (gauge u)) := (N.mul_inv_cancel (gauge u)).symm
        _ = N.mul (gauge u) (N.mul N.one (N.inv (gauge u))) :=
            congrArg (N.mul (gauge u)) (N.one_mul (N.inv (gauge u))).symm
  | u, v :: vs =>
      let w := QRFPatchCover.walkLast v vs
      let hTail := nonabelian_qrf_gauge_covariance cover gauge v vs
      calc N.mul ((cover.gaugeTransform gauge).walkHolonomy v vs)
              (N.mul (gauge v) (N.mul (cover.transition u v) (N.inv (gauge u))))
          = N.mul (N.mul (gauge w) (N.mul (cover.walkHolonomy v vs) (N.inv (gauge v))))
              (N.mul (gauge v) (N.mul (cover.transition u v) (N.inv (gauge u)))) :=
            congrArg (fun z => N.mul z (N.mul (gauge v) (N.mul (cover.transition u v) (N.inv (gauge u))))) hTail
        _ = N.mul (gauge w) (N.mul (N.mul (cover.walkHolonomy v vs) (N.inv (gauge v)))
              (N.mul (gauge v) (N.mul (cover.transition u v) (N.inv (gauge u))))) :=
            N.mul_assoc _ _ _
        _ = N.mul (gauge w) (N.mul (cover.walkHolonomy v vs)
              (N.mul (N.inv (gauge v)) (N.mul (gauge v) (N.mul (cover.transition u v) (N.inv (gauge u)))))) :=
            congrArg (N.mul (gauge w)) (N.mul_assoc _ _ _)
        _ = N.mul (gauge w) (N.mul (cover.walkHolonomy v vs)
              (N.mul (N.mul (N.inv (gauge v)) (gauge v)) (N.mul (cover.transition u v) (N.inv (gauge u))))) :=
            congrArg (fun z => N.mul (gauge w) (N.mul (cover.walkHolonomy v vs) z))
              (N.mul_assoc (N.inv (gauge v)) (gauge v) _).symm
        _ = N.mul (gauge w) (N.mul (cover.walkHolonomy v vs)
              (N.mul N.one (N.mul (cover.transition u v) (N.inv (gauge u))))) :=
            congrArg (fun z => N.mul (gauge w) (N.mul (cover.walkHolonomy v vs) (N.mul z _)))
              (N.inv_mul_cancel (gauge v))
        _ = N.mul (gauge w) (N.mul (cover.walkHolonomy v vs)
              (N.mul (cover.transition u v) (N.inv (gauge u)))) :=
            congrArg (fun z => N.mul (gauge w) (N.mul (cover.walkHolonomy v vs) z))
              (N.one_mul _)
        _ = N.mul (gauge w) (N.mul (N.mul (cover.walkHolonomy v vs) (cover.transition u v))
              (N.inv (gauge u))) :=
            congrArg (N.mul (gauge w)) (N.mul_assoc _ _ _).symm

/-- **Closed-Loop Conjugation Covariance & Triviality Invariance (`0` axioms):**
Closed-loop holonomy transforms by basepoint conjugation `N.conj (gauge o) H`, leaving
`CycleHolonomyVanishes` strictly gauge-invariant. -/
theorem nonabelian_qrf_cycle_holonomy_conj_invariant {Obs G : Type} {N : NonAbelianQRFGroup G}
    (cover : NonAbelianQRFPatchCover Obs G N) (gauge : Obs → G) :
    (∀ (o : Obs) (path : List Obs),
      (cover.gaugeTransform gauge).walkHolonomy o (path ++ [o]) =
        N.conj (gauge o) (cover.walkHolonomy o (path ++ [o]))) ∧
    ((cover.gaugeTransform gauge).CycleHolonomyVanishes ↔ cover.CycleHolonomyVanishes) :=
  have hConj : ∀ (o : Obs) (path : List Obs),
      (cover.gaugeTransform gauge).walkHolonomy o (path ++ [o]) =
        N.conj (gauge o) (cover.walkHolonomy o (path ++ [o])) := fun o path =>
    calc (cover.gaugeTransform gauge).walkHolonomy o (path ++ [o])
        = N.mul (gauge (QRFPatchCover.walkLast o (path ++ [o])))
            (N.mul (cover.walkHolonomy o (path ++ [o])) (N.inv (gauge o))) :=
          nonabelian_qrf_gauge_covariance cover gauge o (path ++ [o])
      _ = N.mul (gauge o) (N.mul (cover.walkHolonomy o (path ++ [o])) (N.inv (gauge o))) :=
          congrArg (fun z => N.mul (gauge z) (N.mul (cover.walkHolonomy o (path ++ [o])) (N.inv (gauge o))))
            (QRFPatchCover.walkLast_append_singleton o o path)
      _ = N.conj (gauge o) (cover.walkHolonomy o (path ++ [o])) :=
          (N.mul_assoc (gauge o) (cover.walkHolonomy o (path ++ [o])) (N.inv (gauge o))).symm
  ⟨hConj,
   ⟨fun hG o path => (N.conj_eq_one_iff (gauge o) _).mp ((hConj o path).symm.trans (hG o path)),
    fun hC o path => (hConj o path).trans ((N.conj_eq_one_iff (gauge o) _).mpr (hC o path))⟩⟩

theorem NonAbelianQRFPatchCover.walkHolonomy_coboundary {Obs G : Type} {N : NonAbelianQRFGroup G}
    (cover : NonAbelianQRFPatchCover Obs G N) (frame : Obs → G)
    (hCob : ∀ i j : Obs, cover.transition i j = N.div (frame j) (frame i)) :
    ∀ (u : Obs) (path : List Obs),
      cover.walkHolonomy u path = N.div (frame (QRFPatchCover.walkLast u path)) (frame u)
  | u, [] => (N.mul_inv_cancel (frame u)).symm
  | u, v :: vs =>
      calc cover.walkHolonomy u (v :: vs)
          = N.mul (cover.walkHolonomy v vs) (cover.transition u v) := rfl
        _ = N.mul (N.div (frame (QRFPatchCover.walkLast v vs)) (frame v)) (N.div (frame v) (frame u)) :=
            congr (congrArg N.mul (NonAbelianQRFPatchCover.walkHolonomy_coboundary cover frame hCob v vs))
              (hCob u v)
        _ = N.div (frame (QRFPatchCover.walkLast v vs)) (frame u) :=
            N.div_mul_div (frame u) (frame v) (frame (QRFPatchCover.walkLast v vs))

theorem nonabelian_qrf_gluing_iff_triangle_cocycle {Obs G : Type} {N : NonAbelianQRFGroup G}
    (base : Obs) (cover : NonAbelianQRFPatchCover Obs G N) :
    cover.GluesToGlobalFrame ↔ cover.TriangleCocycleOne :=
  ⟨fun ⟨frame, hCob⟩ i j k =>
     calc N.mul (cover.transition j k) (cover.transition i j)
         = N.mul (N.div (frame k) (frame j)) (N.div (frame j) (frame i)) :=
           congr (congrArg N.mul (hCob j k)) (hCob i j)
       _ = N.div (frame k) (frame i) := N.div_mul_div (frame i) (frame j) (frame k)
       _ = cover.transition i k := (hCob i k).symm,
   fun hTri =>
     ⟨fun o => cover.transition base o, fun i j =>
       N.eq_div_of_mul_eq (hTri base i j)⟩⟩

theorem nonabelian_qrf_triangle_cocycle_iff_cycle_holonomy {Obs G : Type} {N : NonAbelianQRFGroup G}
    (cover : NonAbelianQRFPatchCover Obs G N) :
    cover.TriangleCocycleOne ↔ cover.CycleHolonomyVanishes :=
  ⟨fun hTri o path =>
     let ⟨frame, hCob⟩ := (nonabelian_qrf_gluing_iff_triangle_cocycle o cover).mpr hTri
     calc cover.walkHolonomy o (path ++ [o])
         = N.div (frame (QRFPatchCover.walkLast o (path ++ [o]))) (frame o) :=
           cover.walkHolonomy_coboundary frame hCob o (path ++ [o])
       _ = N.div (frame o) (frame o) :=
           congrArg (fun z => N.div (frame z) (frame o))
             (QRFPatchCover.walkLast_append_singleton o o path)
       _ = N.one := N.mul_inv_cancel (frame o),
   fun hCyc i j k =>
     have h2 : N.mul (cover.transition k i) (cover.transition i k) = N.one :=
       calc N.mul (cover.transition k i) (cover.transition i k)
           = N.mul (N.mul N.one (cover.transition k i)) (cover.transition i k) :=
             congrArg (fun z => N.mul z (cover.transition i k)) (N.one_mul _).symm
         _ = cover.walkHolonomy i ([k] ++ [i]) := rfl
         _ = N.one := hCyc i [k]
     have h3 : N.mul (cover.transition k i) (N.mul (cover.transition j k) (cover.transition i j)) = N.one :=
       calc N.mul (cover.transition k i) (N.mul (cover.transition j k) (cover.transition i j))
           = N.mul (N.mul (cover.transition k i) (cover.transition j k)) (cover.transition i j) :=
             (N.mul_assoc _ _ _).symm
         _ = N.mul (N.mul (N.mul N.one (cover.transition k i)) (cover.transition j k)) (cover.transition i j) :=
             congrArg (fun z => N.mul (N.mul z (cover.transition j k)) (cover.transition i j)) (N.one_mul _).symm
         _ = cover.walkHolonomy i ([j, k] ++ [i]) := rfl
         _ = N.one := hCyc i [j, k]
     calc N.mul (cover.transition j k) (cover.transition i j)
         = N.mul N.one (N.mul (cover.transition j k) (cover.transition i j)) := (N.one_mul _).symm
       _ = N.mul (N.mul (cover.transition i k) (N.inv (cover.transition i k)))
             (N.mul (cover.transition j k) (cover.transition i j)) :=
           congrArg (fun z => N.mul z (N.mul (cover.transition j k) (cover.transition i j)))
             (N.mul_inv_cancel (cover.transition i k)).symm
       _ = N.mul (N.mul (cover.transition i k) (cover.transition k i))
             (N.mul (cover.transition j k) (cover.transition i j)) :=
           congrArg (fun z => N.mul (N.mul (cover.transition i k) z)
             (N.mul (cover.transition j k) (cover.transition i j)))
             (N.qrf_eq_inv_of_mul_eq_one h2).symm
       _ = N.mul (cover.transition i k)
             (N.mul (cover.transition k i) (N.mul (cover.transition j k) (cover.transition i j))) :=
           N.mul_assoc _ _ _
       _ = N.mul (cover.transition i k) N.one :=
           congrArg (N.mul (cover.transition i k)) h3
       _ = cover.transition i k := N.mul_one _⟩

/-- **Non-Abelian Čech 1-Cocycle Gluing Equivalence (`0` axioms):** -/
theorem nonabelian_qrf_cech_cocycle_gluing_iff {Obs G : Type} {N : NonAbelianQRFGroup G}
    (base : Obs) (cover : NonAbelianQRFPatchCover Obs G N) :
    cover.GluesToGlobalFrame ↔ cover.CycleHolonomyVanishes :=
  (nonabelian_qrf_gluing_iff_triangle_cocycle base cover).trans
    (nonabelian_qrf_triangle_cocycle_iff_cycle_holonomy cover)

def NonAbelianQRFPatchCover.abelianize {Obs G H : Type} {N : NonAbelianQRFGroup G}
    {F : QRFGroup H} (hom : NonAbelianQRFHom N F.toNonAbelian)
    (cover : NonAbelianQRFPatchCover Obs G N) : QRFPatchCover Obs H F where
  transition i j := hom.map (cover.transition i j)

theorem nonabelian_abelianize_preserves_gluing {Obs G H : Type} {N : NonAbelianQRFGroup G}
    {F : QRFGroup H} (hom : NonAbelianQRFHom N F.toNonAbelian)
    (cover : NonAbelianQRFPatchCover Obs G N)
    (hGlue : cover.GluesToGlobalFrame) :
    (cover.abelianize hom).GluesToGlobalFrame :=
  let ⟨frame, hCob⟩ := hGlue
  ⟨fun o => hom.map (frame o), fun i j =>
    calc (cover.abelianize hom).transition i j
        = hom.map (N.mul (frame j) (N.inv (frame i))) := congrArg hom.map (hCob i j)
      _ = F.add (hom.map (frame j)) (hom.map (N.inv (frame i))) := hom.map_mul (frame j) (N.inv (frame i))
      _ = F.sub (hom.map (frame j)) (hom.map (frame i)) :=
          congrArg (F.add (hom.map (frame j))) (hom.map_inv (frame i))⟩

set_option genSizeOfSpec false in
structure NonAbelianTriPatch (G : Type) where
  gAB : G
  gBC : G
  gCA : G

def nonAbelianTriHolonomy {G : Type} (N : NonAbelianQRFGroup G) (s : NonAbelianTriPatch G) : G :=
  N.mul s.gCA (N.mul s.gBC s.gAB)

def nonAbelianTriGlues {G : Type} (N : NonAbelianQRFGroup G) (s : NonAbelianTriPatch G) : Prop :=
  nonAbelianTriHolonomy N s = N.one

def abelianEdgeProj {G H : Type} {N : NonAbelianQRFGroup G} {F : QRFGroup H}
    (hom : NonAbelianQRFHom N F.toNonAbelian) (s : NonAbelianTriPatch G) : H × H × H :=
  (hom.map s.gAB, hom.map s.gBC, hom.map s.gCA)

def abelianFluxSum {G H : Type} {N : NonAbelianQRFGroup G} {F : QRFGroup H}
    (hom : NonAbelianQRFHom N F.toNonAbelian) (s : NonAbelianTriPatch G) : H :=
  F.add (hom.map s.gCA) (F.add (hom.map s.gBC) (hom.map s.gAB))

def triPatchToAbelianCover {G H : Type} {N : NonAbelianQRFGroup G} {F : QRFGroup H}
    (hom : NonAbelianQRFHom N F.toNonAbelian) (s : NonAbelianTriPatch G) :
    QRFPatchCover TriObs H F where
  transition i j := match i, j with
    | .a, .a => F.zero
    | .a, .b => hom.map s.gAB
    | .a, .c => F.zero
    | .b, .a => F.zero
    | .b, .b => F.zero
    | .b, .c => hom.map s.gBC
    | .c, .a => hom.map s.gCA
    | .c, .b => F.zero
    | .c, .c => F.zero

def flatCommutatorTriPatch {G : Type} (N : NonAbelianQRFGroup G) (a b : G) :
    NonAbelianTriPatch G :=
  ⟨N.inv a, N.inv b, N.mul a b⟩

def twistedCommutatorTriPatch {G : Type} (N : NonAbelianQRFGroup G) (a b : G) :
    NonAbelianTriPatch G :=
  ⟨N.inv a, N.inv b, N.mul b a⟩

set_option genSizeOfSpec false in
/-- Named `Prop`-valued summary for `nonabelian_commutator_abelianization_fiber_split` (`0` axioms,
Gate 3b compliant). -/
structure AbelianizationBlindnessSummary {G H : Type} {N : NonAbelianQRFGroup G}
    {F : QRFGroup H} (hom : NonAbelianQRFHom N F.toNonAbelian) (a b : G) : Prop where
  edgeProjEqual :
    abelianEdgeProj hom (flatCommutatorTriPatch N a b) =
      abelianEdgeProj hom (twistedCommutatorTriPatch N a b)
  twistedFluxZero :
    abelianFluxSum hom (twistedCommutatorTriPatch N a b) = F.zero
  flatGlues : nonAbelianTriGlues N (flatCommutatorTriPatch N a b)
  twistedFails : ¬ nonAbelianTriGlues N (twistedCommutatorTriPatch N a b)
  edgeFiberSplit : FiberSplit (abelianEdgeProj hom) (nonAbelianTriGlues N)
  fluxFiberSplit : FiberSplit (abelianFluxSum hom) (nonAbelianTriGlues N)
  abelianLinearSolutionExists :
    ∃ v : TriObs → H,
      ∀ k : TriEdge,
        (triangleLinearSystem F (triPatchToAbelianCover hom (twistedCommutatorTriPatch N a b))
          .a .b .c).support k v
  fluxCertRefuted :
    ∀ cert : NonAbelianTriPatch G → Prop,
      Closed (fun x y => abelianFluxSum hom x = abelianFluxSum hom y) cert →
      ¬ ((∀ s, nonAbelianTriGlues N s → cert s) ∧ (∀ s, cert s → nonAbelianTriGlues N s))

/-- **Abelianization Blindness (`nonabelian_commutator_abelianization_fiber_split`, `0` axioms):**
Whenever `N.commutator b a ≠ N.one`, any Abelianization `hom` maps both the flat triple
`(a⁻¹, b⁻¹, ab)` and the commutator-twisted triple `(a⁻¹, b⁻¹, ba)` to the exact same edge tuple
and zero scalar flux sum (`F.zero`), splitting `FiberSplit`, admitting a global Abelian frame in
`RelationalGluingCore.triangleLinearSystem`, and refuting every scalar-flux-closed certificate via
`Becoming.Kernel.Modal.agree_refutes_closed_cert`. -/
theorem nonabelian_commutator_abelianization_fiber_split {G H : Type}
    {N : NonAbelianQRFGroup G} {F : QRFGroup H}
    (hom : NonAbelianQRFHom N F.toNonAbelian)
    (a b : G) (hComm : N.commutator b a ≠ N.one) :
    AbelianizationBlindnessSummary hom a b where
  edgeProjEqual :=
    congrArg (fun z => (hom.map (N.inv a), hom.map (N.inv b), z))
      (calc hom.map (N.mul a b)
          = F.add (hom.map a) (hom.map b) := hom.map_mul a b
        _ = F.add (hom.map b) (hom.map a) := F.add_comm (hom.map a) (hom.map b)
        _ = hom.map (N.mul b a) := (hom.map_mul b a).symm)
  twistedFluxZero :=
    calc abelianFluxSum hom (twistedCommutatorTriPatch N a b)
        = hom.map (N.mul (N.mul b a) (N.mul (N.inv b) (N.inv a))) :=
          (congrArg (F.add (hom.map (N.mul b a))) (hom.map_mul (N.inv b) (N.inv a)).symm).trans
            (hom.map_mul (N.mul b a) (N.mul (N.inv b) (N.inv a))).symm
      _ = F.zero := hom.map_commutator_zero b a
  flatGlues :=
    calc N.mul (N.mul a b) (N.mul (N.inv b) (N.inv a))
        = N.mul a (N.mul b (N.mul (N.inv b) (N.inv a))) := N.mul_assoc a b _
      _ = N.mul a (N.mul (N.mul b (N.inv b)) (N.inv a)) :=
          congrArg (N.mul a) (N.mul_assoc b (N.inv b) (N.inv a)).symm
      _ = N.mul a (N.mul N.one (N.inv a)) :=
          congrArg (fun z => N.mul a (N.mul z (N.inv a))) (N.mul_inv_cancel b)
      _ = N.mul a (N.inv a) := congrArg (N.mul a) (N.one_mul (N.inv a))
      _ = N.one := N.mul_inv_cancel a
  twistedFails := hComm
  edgeFiberSplit :=
    ⟨flatCommutatorTriPatch N a b, twistedCommutatorTriPatch N a b,
     congrArg (fun z => (hom.map (N.inv a), hom.map (N.inv b), z))
       ((hom.map_mul a b).trans ((F.add_comm _ _).trans (hom.map_mul b a).symm)),
     (N.mul_assoc a b _).trans ((congrArg (N.mul a) (N.mul_assoc b (N.inv b) (N.inv a)).symm).trans
       ((congrArg (fun z => N.mul a (N.mul z (N.inv a))) (N.mul_inv_cancel b)).trans
         ((congrArg (N.mul a) (N.one_mul (N.inv a))).trans (N.mul_inv_cancel a)))),
     hComm⟩
  fluxFiberSplit :=
    ⟨flatCommutatorTriPatch N a b, twistedCommutatorTriPatch N a b,
     congrArg (fun z => F.add z (F.add (hom.map (N.inv b)) (hom.map (N.inv a))))
       ((hom.map_mul a b).trans ((F.add_comm _ _).trans (hom.map_mul b a).symm)),
     (N.mul_assoc a b _).trans ((congrArg (N.mul a) (N.mul_assoc b (N.inv b) (N.inv a)).symm).trans
       ((congrArg (fun z => N.mul a (N.mul z (N.inv a))) (N.mul_inv_cancel b)).trans
         ((congrArg (N.mul a) (N.one_mul (N.inv a))).trans (N.mul_inv_cancel a)))),
     hComm⟩
  abelianLinearSolutionExists :=
    let hFluxZero : abelianFluxSum hom (twistedCommutatorTriPatch N a b) = F.zero :=
      (congrArg (F.add (hom.map (N.mul b a))) (hom.map_mul (N.inv b) (N.inv a)).symm).trans
        ((hom.map_mul (N.mul b a) (N.mul (N.inv b) (N.inv a))).symm.trans (hom.map_commutator_zero b a))
    let hCoverZero :
        (triPatchToAbelianCover hom (twistedCommutatorTriPatch N a b)).walkHolonomy .a [.b, .c, .a] =
          F.zero :=
      calc F.add (hom.map (N.inv a)) (F.add (hom.map (N.inv b)) (F.add (hom.map (N.mul b a)) F.zero))
          = F.add (hom.map (N.inv a)) (F.add (hom.map (N.inv b)) (hom.map (N.mul b a))) :=
            congrArg (fun z => F.add (hom.map (N.inv a)) (F.add (hom.map (N.inv b)) z)) (F.add_zero _)
        _ = F.add (F.add (hom.map (N.inv b)) (hom.map (N.mul b a))) (hom.map (N.inv a)) :=
            F.add_comm _ _
        _ = F.add (F.add (hom.map (N.mul b a)) (hom.map (N.inv b))) (hom.map (N.inv a)) :=
            congrArg (fun z => F.add z (hom.map (N.inv a))) (F.add_comm _ _)
        _ = F.add (hom.map (N.mul b a)) (F.add (hom.map (N.inv b)) (hom.map (N.inv a))) :=
            F.add_assoc _ _ _
        _ = F.zero := hFluxZero
    (qrf_triangle_linear_gluing_iff F
      (triPatchToAbelianCover hom (twistedCommutatorTriPatch N a b)) .a .b .c).mpr hCoverZero
  fluxCertRefuted := fun cert hClosed =>
    let hFluxEq : abelianFluxSum hom (flatCommutatorTriPatch N a b) =
        abelianFluxSum hom (twistedCommutatorTriPatch N a b) :=
      congrArg (fun z => F.add z (F.add (hom.map (N.inv b)) (hom.map (N.inv a))))
        ((hom.map_mul a b).trans ((F.add_comm _ _).trans (hom.map_mul b a).symm))
    let hFlatHol : nonAbelianTriGlues N (flatCommutatorTriPatch N a b) :=
      (N.mul_assoc a b _).trans ((congrArg (N.mul a) (N.mul_assoc b (N.inv b) (N.inv a)).symm).trans
        ((congrArg (fun z => N.mul a (N.mul z (N.inv a))) (N.mul_inv_cancel b)).trans
          ((congrArg (N.mul a) (N.one_mul (N.inv a))).trans (N.mul_inv_cancel a))))
    (agree_refutes_closed_cert
      (Agree := fun x y => abelianFluxSum hom x = abelianFluxSum hom y)
      (PropU := nonAbelianTriGlues N)
      hFluxEq hFlatHol hComm cert hClosed).2.2

/-- Dihedral group `D₃` (`6` elements) as an inhabited `0`-axiom non-Abelian QRF group witness. -/
inductive D3 where
  | e | r | r2 | s | sr | sr2

def D3.mul : D3 → D3 → D3
  | .e, x => x
  | x, .e => x
  | .r, .r => .r2
  | .r, .r2 => .e
  | .r, .s => .sr
  | .r, .sr => .sr2
  | .r, .sr2 => .s
  | .r2, .r => .e
  | .r2, .r2 => .r
  | .r2, .s => .sr2
  | .r2, .sr => .s
  | .r2, .sr2 => .sr
  | .s, .r => .sr2
  | .s, .r2 => .sr
  | .s, .s => .e
  | .s, .sr => .r2
  | .s, .sr2 => .r
  | .sr, .r => .s
  | .sr, .r2 => .sr2
  | .sr, .s => .r
  | .sr, .sr => .e
  | .sr, .sr2 => .r2
  | .sr2, .r => .sr
  | .sr2, .r2 => .s
  | .sr2, .s => .r2
  | .sr2, .sr => .r
  | .sr2, .sr2 => .e

def D3.inv : D3 → D3
  | .e => .e
  | .r => .r2
  | .r2 => .r
  | .s => .s
  | .sr => .sr
  | .sr2 => .sr2

def d3QRFGroup : NonAbelianQRFGroup D3 where
  one := .e
  mul := D3.mul
  inv := D3.inv
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  inv_mul_cancel a := by cases a <;> rfl

def D3.parity : D3 → Bool
  | .e | .r | .r2 => false
  | .s | .sr | .sr2 => true

def d3AbelianHom : NonAbelianQRFHom d3QRFGroup boolQRFGroup.toNonAbelian where
  map := D3.parity
  map_mul a b := by cases a <;> cases b <;> rfl

/-- **Concrete `0`-Axiom `D₃` Abelianization Blindness (`d3_abelianization_blind_to_commutator_holonomy`):**
Over `D₃`, `boolQRFGroup` parity collapses the nontrivial commutator `[s, r] = r² ≠ e`, creating a
`FiberSplit` refuting every scalar-flux decoder and closed certificate. -/
theorem d3_abelianization_blind_to_commutator_holonomy :
    FiberSplit (abelianFluxSum d3AbelianHom) (nonAbelianTriGlues d3QRFGroup) ∧
    (¬ ∃ d : Bool → Prop, ∀ st, nonAbelianTriGlues d3QRFGroup st ↔ d (abelianFluxSum d3AbelianHom st)) ∧
    (∀ cert : NonAbelianTriPatch D3 → Prop,
      Closed (fun x y => abelianFluxSum d3AbelianHom x = abelianFluxSum d3AbelianHom y) cert →
      ¬ ((∀ st, nonAbelianTriGlues d3QRFGroup st → cert st) ∧
         (∀ st, cert st → nonAbelianTriGlues d3QRFGroup st))) :=
  have hComm : d3QRFGroup.commutator .s .r ≠ d3QRFGroup.one := fun h => D3.noConfusion h
  have hMain := nonabelian_commutator_abelianization_fiber_split d3AbelianHom .r .s hComm
  ⟨hMain.fluxFiberSplit, fiberSplit_refutes_reads_off hMain.fluxFiberSplit, hMain.fluxCertRefuted⟩

set_option genSizeOfSpec false in
/-- Named `Prop`-valued `0`-axiom summary bundling gauge covariance, Čech equivalence, and `D₃`
abelianization `FiberSplit` (Gate 3b). -/
structure NonAbelianCoreBundle : Prop where
  gaugeCovariance :
    ∀ {Obs G : Type} (N : NonAbelianQRFGroup G) (cover : NonAbelianQRFPatchCover Obs G N)
      (gauge : Obs → G) (o : Obs) (path : List Obs),
      (cover.gaugeTransform gauge).walkHolonomy o (path ++ [o]) =
        N.conj (gauge o) (cover.walkHolonomy o (path ++ [o]))
  cechGluingIff :
    ∀ {Obs G : Type} (N : NonAbelianQRFGroup G) (cover : NonAbelianQRFPatchCover Obs G N),
      Obs → (cover.GluesToGlobalFrame ↔ cover.CycleHolonomyVanishes)
  d3FluxSplit : FiberSplit (abelianFluxSum d3AbelianHom) (nonAbelianTriGlues d3QRFGroup)

theorem nonAbelianCoreBundle_holds : NonAbelianCoreBundle where
  gaugeCovariance _ cover gauge := (nonabelian_qrf_cycle_holonomy_conj_invariant cover gauge).1
  cechGluingIff _ cover base := nonabelian_qrf_cech_cocycle_gluing_iff base cover
  d3FluxSplit := d3_abelianization_blind_to_commutator_holonomy.1

/-! ## Section 2: Concrete $SU(2)$ / Pauli Algebra & Exact Exponential Formula via `HasDerivAt` -/

noncomputable section

/-- Star-algebra isomorphism lifting `Matrix (Fin 2) (Fin 2) ℂ` to bounded operators on `ℂ²`
(`EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)`). -/
noncomputable def qubitOp (A : Matrix (Fin 2) (Fin 2) ℂ) :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  matrixToEuclideanCLMStarAlgEquiv 2 A

theorem qubitOp_one : qubitOp 1 = 1 :=
  (matrixToEuclideanCLMStarAlgEquiv 2).map_one

theorem qubitOp_mul (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    qubitOp (A * B) = qubitOp A * qubitOp B :=
  (matrixToEuclideanCLMStarAlgEquiv 2).map_mul A B

theorem qubitOp_add (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    qubitOp (A + B) = qubitOp A + qubitOp B :=
  (matrixToEuclideanCLMStarAlgEquiv 2).map_add A B

theorem qubitOp_sub (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    qubitOp (A - B) = qubitOp A - qubitOp B :=
  (matrixToEuclideanCLMStarAlgEquiv 2).map_sub A B

theorem qubitOp_smul (c : ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    qubitOp (c • A) = c • qubitOp A :=
  map_smul (matrixToEuclideanCLMStarAlgEquiv 2) c A

theorem qubitOp_star (A : Matrix (Fin 2) (Fin 2) ℂ) :
    qubitOp Aᴴ = star (qubitOp A) :=
  map_star (matrixToEuclideanCLMStarAlgEquiv 2) A

theorem qubitOp_injective : Function.Injective qubitOp :=
  (matrixToEuclideanCLMStarAlgEquiv 2).injective

theorem qubitOp_exp (A : Matrix (Fin 2) (Fin 2) ℂ) :
    qubitOp (NormedSpace.exp A) = NormedSpace.exp (qubitOp A) := by
  let invEquiv := (matrixToEuclideanCLMStarAlgEquiv 2).symm
  have hCont : Continuous invEquiv := invEquiv.toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
  have hInv : invEquiv (NormedSpace.exp (qubitOp A)) = NormedSpace.exp A := by
    rw [NormedSpace.exp_eq_tsum ℂ, NormedSpace.exp_eq_tsum ℂ]
    have hMem : qubitOp A ∈ Metric.eball (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
        (NormedSpace.expSeries ℂ (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))).radius := by
      rw [NormedSpace.expSeries_radius_eq_top]
      exact edist_lt_top _ _
    have hSum := (NormedSpace.expSeries_summable_of_mem_ball' _ hMem).hasSum.map
      ({ toFun := invEquiv, map_zero' := map_zero invEquiv, map_add' := map_add invEquiv } :
        (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) →+ Matrix (Fin 2) (Fin 2) ℂ) hCont
    refine hSum.tsum_eq.symm.trans ?_
    congr 1
    funext n
    change invEquiv ((Nat.factorial n : ℂ)⁻¹ • qubitOp A ^ n) =
      (Nat.factorial n : ℂ)⁻¹ • A ^ n
    dsimp only [invEquiv, qubitOp]
    rw [map_smul, map_pow, (matrixToEuclideanCLMStarAlgEquiv 2).symm_apply_apply A]
  rw [← hInv]
  exact (matrixToEuclideanCLMStarAlgEquiv 2).apply_symm_apply _

theorem qubitOp_norm_le_one_of_unitary {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : IsUnitary U) : ‖qubitOp U‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  have hSq : ‖qubitOp U x‖ ^ 2 = ‖x‖ ^ 2 := by
    have hProd : star (qubitOp U) * qubitOp U = 1 := by
      rw [← qubitOp_star, ← qubitOp_mul, hU.1, qubitOp_one]
    have hInn : inner ℂ (qubitOp U x) (qubitOp U x) = inner ℂ x x := by
      calc inner ℂ (qubitOp U x) (qubitOp U x)
          = inner ℂ x ((ContinuousLinearMap.adjoint (qubitOp U)) (qubitOp U x)) :=
            (ContinuousLinearMap.adjoint_inner_right (qubitOp U) x (qubitOp U x)).symm
        _ = inner ℂ x ((star (qubitOp U) * qubitOp U) x) := by
            rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_apply]
        _ = inner ℂ x x := by rw [hProd, ContinuousLinearMap.one_apply]
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hInn
    exact_mod_cast hInn
  nlinarith [norm_nonneg (qubitOp U x), norm_nonneg x]

theorem qubitOp_entry_norm_le {M : Matrix (Fin 2) (Fin 2) ℂ} (i j : Fin 2) :
    ‖M i j‖ ≤ ‖qubitOp M‖ := by
  let b := EuclideanSpace.basisFun (Fin 2) ℂ
  have hBi : ‖b i‖ = 1 := b.orthonormal.1 i
  have hBj : ‖b j‖ = 1 := b.orthonormal.1 j
  have hEntry : inner ℂ (b i) (qubitOp M (b j)) = M i j := by
    have hToLin : qubitOp M (b j) = ∑ k : Fin 2, M k j • b k := by
      change (Matrix.toLin b.toBasis b.toBasis M) (b j) = _
      exact Matrix.toLin_self b.toBasis b.toBasis M j
    rw [hToLin, inner_sum]
    rw [Finset.sum_eq_single i]
    · rw [inner_smul_right, (orthonormal_iff_ite.mp b.orthonormal) i i, if_pos rfl, mul_one]
    · intro k _ hki
      rw [inner_smul_right, (orthonormal_iff_ite.mp b.orthonormal) i k, if_neg hki.symm, mul_zero]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  calc ‖M i j‖
      = ‖inner ℂ (b i) (qubitOp M (b j))‖ := by rw [hEntry]
    _ ≤ ‖b i‖ * ‖qubitOp M (b j)‖ := norm_inner_le_norm (b i) (qubitOp M (b j))
    _ = ‖qubitOp M (b j)‖ := by rw [hBi, one_mul]
    _ ≤ ‖qubitOp M‖ * ‖b j‖ := (qubitOp M).le_opNorm (b j)
    _ = ‖qubitOp M‖ := by rw [hBj, mul_one]

theorem half_abs_trace_le_qubitOp_norm (M : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖M.trace‖ / 2 ≤ ‖qubitOp M‖ := by
  have hTr : M.trace = M 0 0 + M 1 1 := by
    simp [Matrix.trace, Fin.sum_univ_two]
  have h00 : ‖M 0 0‖ ≤ ‖qubitOp M‖ := qubitOp_entry_norm_le 0 0
  have h11 : ‖M 1 1‖ ≤ ‖qubitOp M‖ := qubitOp_entry_norm_le 1 1
  have hSum : ‖M.trace‖ ≤ 2 * ‖qubitOp M‖ := by
    rw [hTr]
    exact (norm_add_le (M 0 0) (M 1 1)).trans (by linarith)
  linarith

theorem pauliX_mul_pauliY : pauliX * pauliY = Complex.I • pauliZ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

theorem pauliY_mul_pauliX : pauliY * pauliX = (-Complex.I) • pauliZ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

theorem pauliY_mul_pauliZ : pauliY * pauliZ = Complex.I • pauliX := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

theorem pauliZ_mul_pauliY : pauliZ * pauliY = (-Complex.I) • pauliX := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

theorem pauliZ_mul_pauliX : pauliZ * pauliX = Complex.I • pauliY := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

theorem pauliX_mul_pauliZ : pauliX * pauliZ = (-Complex.I) • pauliY := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

/-- Unit-axis Pauli linear combination `n₁ σ_x + n₂ σ_y + n₃ σ_z`. -/
def pauliAxis (n₁ n₂ n₃ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (n₁ : ℂ) • pauliX + (n₂ : ℂ) • pauliY + (n₃ : ℂ) • pauliZ

theorem pauliAxis_isHermitian (n₁ n₂ n₃ : ℝ) : IsHermitian (pauliAxis n₁ n₂ n₃) := by
  unfold pauliAxis IsHermitian
  simp [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, pauliX_isHermitian.eq,
    pauliY_isHermitian.eq, pauliZ_isHermitian.eq]

theorem pauliAxis_sq_eq_one {n₁ n₂ n₃ : ℝ} (hUnit : n₁ ^ 2 + n₂ ^ 2 + n₃ ^ 2 = 1) :
    pauliAxis n₁ n₂ n₃ * pauliAxis n₁ n₂ n₃ = 1 := by
  unfold pauliAxis
  have hSq : ((n₁ : ℂ) • pauliX + (n₂ : ℂ) • pauliY + (n₃ : ℂ) • pauliZ) *
      ((n₁ : ℂ) • pauliX + (n₂ : ℂ) • pauliY + (n₃ : ℂ) • pauliZ) =
      (((n₁ ^ 2 + n₂ ^ 2 + n₃ ^ 2 : ℝ) : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
    rw [pauliX_sq, pauliY_sq, pauliZ_sq, pauliX_mul_pauliY, pauliY_mul_pauliX,
      pauliX_mul_pauliZ, pauliZ_mul_pauliX, pauliY_mul_pauliZ, pauliZ_mul_pauliY]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pauliX, pauliY, pauliZ] <;> ring
  rw [hSq, hUnit, Complex.ofReal_one, one_smul]

/-- Concrete $SU(2)$ exponential unitary `exp(i t Q)` on `Matrix (Fin 2) (Fin 2) ℂ`. -/
noncomputable def su2Exp (Q : Matrix (Fin 2) (Fin 2) ℂ) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  NormedSpace.exp ((Complex.I * (t : ℂ)) • Q)

/-- **Exact $SU(2)$ Exponential Formula via `HasDerivAt` (`su2_exp_formula`):**
For any Pauli involution `Q : Matrix (Fin 2) (Fin 2) ℂ` (`Q * Q = 1`), differentiating
`t ↦ exp(-i t Q) * (cos t • 1 + i sin t • Q)` proves
`exp(i t Q) = cos t • 1 + (i sin t) • Q`. -/
theorem su2_exp_formula {Q : Matrix (Fin 2) (Fin 2) ℂ} (hQ : Q * Q = 1) (t : ℝ) :
    su2Exp Q t = (Real.cos t : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      (Complex.I * (Real.sin t : ℂ)) • Q := by
  let opQ := qubitOp Q
  have hopQ : opQ * opQ = 1 := by
    rw [← qubitOp_mul, hQ, qubitOp_one]
  let g₁ : ℝ → (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    fun u => NormedSpace.exp (u • (-(Complex.I • opQ)))
  let g₂ : ℝ → (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    fun u => (Real.cos u : ℂ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) +
      (Complex.I * (Real.sin u : ℂ)) • opQ
  have hg₁ : ∀ u : ℝ, HasDerivAt g₁ (g₁ u * (-(Complex.I • opQ))) u := fun u =>
    hasDerivAt_exp_smul_const (-(Complex.I • opQ)) u
  have hg₂ : ∀ u : ℝ, HasDerivAt g₂ ((Complex.I • opQ) * g₂ u) u := by
    intro u
    have hCos : HasDerivAt (fun x : ℝ => (Real.cos x : ℂ)) ((-Real.sin u : ℝ) : ℂ) u := by
      have hc := (Complex.ofRealCLM.hasDerivAt (x := Real.cos u)).scomp u (Real.hasDerivAt_cos u)
      simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.real_smul,
        Complex.ofReal_one, smul_eq_mul, mul_one] using hc
    have hSin : HasDerivAt (fun x : ℝ => Complex.I * (Real.sin x : ℂ))
        (Complex.I * ((Real.cos u : ℝ) : ℂ)) u := by
      have hs := (Complex.ofRealCLM.hasDerivAt (x := Real.sin u)).scomp u (Real.hasDerivAt_sin u)
      simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.real_smul,
        Complex.ofReal_one, smul_eq_mul, mul_one] using hs.const_mul Complex.I
    have hSum : HasDerivAt g₂
        ((((-Real.sin u : ℝ) : ℂ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) +
          (Complex.I * ((Real.cos u : ℝ) : ℂ)) • opQ) u :=
      (hCos.smul_const (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))).add
        (hSin.smul_const opQ)
    have hEqAlg : (((-Real.sin u : ℝ) : ℂ) •
        (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) +
        (Complex.I * ((Real.cos u : ℝ) : ℂ)) • opQ) = (Complex.I • opQ) * g₂ u := by
      dsimp only [g₂]
      simp only [mul_add, smul_mul_assoc, mul_smul_comm, mul_one, hopQ, smul_smul]
      have hI2 : Complex.I * (Real.sin u : ℂ) * Complex.I = ((-Real.sin u : ℝ) : ℂ) := by
        calc Complex.I * (Real.sin u : ℂ) * Complex.I
            = (Complex.I * Complex.I) * (Real.sin u : ℂ) := by ring
          _ = (-1) * (Real.sin u : ℂ) := by rw [Complex.I_mul_I]
          _ = ((-Real.sin u : ℝ) : ℂ) := by push_cast; ring
      rw [hI2, mul_comm (Real.cos u : ℂ) Complex.I, add_comm]
    simpa only [hEqAlg] using hSum
  have hProd : ∀ u : ℝ, HasDerivAt (fun x => g₁ x * g₂ x) 0 u := by
    intro u
    have hD := (hg₁ u).mul (hg₂ u)
    have hZero : g₁ u * (-(Complex.I • opQ)) * g₂ u + g₁ u * ((Complex.I • opQ) * g₂ u) = 0 := by
      simp only [mul_assoc]
      rw [← mul_add, ← add_mul, neg_add_cancel, zero_mul, mul_zero]
    simpa only [hZero] using hD
  have hDiff : Differentiable ℝ (fun x => g₁ x * g₂ x) := fun u => (hProd u).differentiableAt
  have hDerivZero : ∀ u : ℝ, deriv (fun x => g₁ x * g₂ x) u = 0 := fun u => (hProd u).deriv
  have hConst : g₁ t * g₂ t = g₁ 0 * g₂ 0 := is_const_of_deriv_eq_zero hDiff hDerivZero t 0
  have hAtZero : g₁ 0 * g₂ 0 = 1 := by
    have hg10 : g₁ 0 = 1 := by
      change NormedSpace.exp ((0 : ℝ) • -(Complex.I • opQ)) = 1
      rw [show (0 : ℝ) • -(Complex.I • opQ) = 0 by ext v; simp, NormedSpace.exp_zero]
    have hg20 : g₂ 0 = 1 := by
      change (Real.cos 0 : ℂ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) +
        (Complex.I * (Real.sin 0 : ℂ)) • opQ = 1
      rw [Real.cos_zero, Real.sin_zero, Complex.ofReal_one, Complex.ofReal_zero, mul_zero]
      ext v; simp
    rw [hg10, hg20, one_mul]
  have hProdOne : g₁ t * g₂ t = 1 := hConst.trans hAtZero
  have hSmulNeg : (t : ℝ) • (-(Complex.I • opQ)) = -((Complex.I * (t : ℂ)) • opQ) := by
    ext v i; simp [Complex.real_smul]; ring
  have hLeftInv : NormedSpace.exp ((Complex.I * (t : ℂ)) • opQ) * g₁ t = 1 := by
    change NormedSpace.exp ((Complex.I * (t : ℂ)) • opQ) *
        NormedSpace.exp ((t : ℝ) • (-(Complex.I • opQ))) = 1
    rw [hSmulNeg]
    have hMatInv : NormedSpace.exp ((Complex.I * (t : ℂ)) • Q) *
        NormedSpace.exp (-((Complex.I * (t : ℂ)) • Q)) = 1 := by
      have hC : Commute ((Complex.I * (t : ℂ)) • Q) (-((Complex.I * (t : ℂ)) • Q)) :=
        (Commute.refl ((Complex.I * (t : ℂ)) • Q)).neg_right
      rw [← Matrix.exp_add_of_commute _ _ hC, add_neg_cancel, NormedSpace.exp_zero]
    have hLift := congrArg qubitOp hMatInv
    have hNegQ : qubitOp (-((Complex.I * (t : ℂ)) • Q)) = -qubitOp ((Complex.I * (t : ℂ)) • Q) :=
      (matrixToEuclideanCLMStarAlgEquiv 2).map_neg _
    rw [qubitOp_mul, qubitOp_one, qubitOp_exp, qubitOp_exp, hNegQ, qubitOp_smul] at hLift
    exact hLift
  have hOpEq : NormedSpace.exp ((Complex.I * (t : ℂ)) • opQ) = g₂ t := by
    calc NormedSpace.exp ((Complex.I * (t : ℂ)) • opQ)
        = NormedSpace.exp ((Complex.I * (t : ℂ)) • opQ) * (g₁ t * g₂ t) := by
            rw [hProdOne, mul_one]
      _ = (NormedSpace.exp ((Complex.I * (t : ℂ)) • opQ) * g₁ t) * g₂ t := by
            rw [mul_assoc]
      _ = g₂ t := by rw [hLeftInv, one_mul]
  apply qubitOp_injective
  unfold su2Exp
  rw [qubitOp_exp, qubitOp_smul, hOpEq]
  dsimp only [g₂]
  rw [qubitOp_add, qubitOp_smul, qubitOp_smul, qubitOp_one]

theorem su2Exp_isUnitary {Q : Matrix (Fin 2) (Fin 2) ℂ} (hHerm : IsHermitian Q)
    (hQ : Q * Q = 1) (t : ℝ) : IsUnitary (su2Exp Q t) := by
  have hFormula := su2_exp_formula hQ t
  have hConj : (su2Exp Q t)ᴴ = (Real.cos t : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      (Complex.I * (Real.sin t : ℂ)) • Q := by
    rw [hFormula, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, hHerm.eq, Complex.star_def, map_mul, Complex.conj_I,
      Complex.conj_ofReal, Complex.conj_ofReal]
    simp [neg_smul, sub_eq_add_neg]
  have hProd : (Real.cos t : ℂ) ^ 2 + (Real.sin t : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq t
  refine ⟨?_, ?_⟩
  · rw [hConj, hFormula]
    simp only [sub_eq_add_neg, ← neg_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
      one_mul, mul_one, smul_add, hQ, smul_smul]
    have hCalc : ((Real.cos t : ℂ) * (Real.cos t : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        ((Real.cos t : ℂ) * -(Complex.I * (Real.sin t : ℂ))) • Q +
        ((((Complex.I * (Real.sin t : ℂ)) * (Real.cos t : ℂ)) • Q) +
        (((Complex.I * (Real.sin t : ℂ)) * -(Complex.I * (Real.sin t : ℂ))) •
          (1 : Matrix (Fin 2) (Fin 2) ℂ))) =
        ((Real.cos t : ℂ) ^ 2 + (Real.sin t : ℂ) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [hCalc, hProd, one_smul]
  · rw [hConj, hFormula]
    simp only [sub_eq_add_neg, ← neg_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
      one_mul, mul_one, smul_add, hQ, smul_smul]
    have hCalc : ((Real.cos t : ℂ) * (Real.cos t : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        ((Real.cos t : ℂ) * (Complex.I * (Real.sin t : ℂ))) • Q +
        (((-(Complex.I * (Real.sin t : ℂ)) * (Real.cos t : ℂ)) • Q) +
        ((-(Complex.I * (Real.sin t : ℂ)) * (Complex.I * (Real.sin t : ℂ))) •
          (1 : Matrix (Fin 2) (Fin 2) ℂ))) =
        ((Real.cos t : ℂ) ^ 2 + (Real.sin t : ℂ) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [hCalc, hProd, one_smul]

/-- **Strong-Coupling Unitary Saturation Ceiling (`su2_unitary_saturation_ceiling`, explains `P_QRF_2`):**
Any unitary `U` on `ℂ²` satisfies `‖qubitOp U - 1‖ ≤ 2`, forcing the linear-extrapolation ratio
`‖qubitOp U - 1‖ / |G * Φ| < 9 / 10` (`0.90`) across the entire strong-coupling regime
`20 / 9 < |G * Φ|`. -/
theorem su2_unitary_saturation_ceiling {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : IsUnitary U) :
    ‖qubitOp U - 1‖ ≤ 2 ∧
    ∀ {G Phi : ℝ}, (20 : ℝ) / 9 < |G * Phi| → ‖qubitOp U - 1‖ / |G * Phi| < (9 : ℝ) / 10 := by
  have hNorm1 : ‖(1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))‖ ≤ 1 :=
    ContinuousLinearMap.norm_id_le
  have hLe2 : ‖qubitOp U - 1‖ ≤ 2 := by
    have hSub := norm_sub_le (qubitOp U) 1
    have hU1 := qubitOp_norm_le_one_of_unitary hU
    linarith
  refine ⟨hLe2, fun {G Phi} hStrong => ?_⟩
  have hPos : 0 < |G * Phi| := by linarith
  rw [div_lt_iff₀ hPos]
  linarith

/-! ## Section 3: Gauge-Covariant Dressed Loops, Flat Recovery, BCH Quadratic Curvature & `P_QRF_6` -/

/-- Observer-frame-dressed 3-edge $SU(2)$ triangle holonomy loop:
`(V_A exp(i G φ₃ Q₃) V_Cᴴ) * (V_C exp(i G φ₂ Q₂) V_Bᴴ) * (V_B exp(i G φ₁ Q₁) V_Aᴴ)`. -/
noncomputable def su2DressedTriangleLoop (V_A V_B V_C Q₁ Q₂ Q₃ : Matrix (Fin 2) (Fin 2) ℂ)
    (G φ₁ φ₂ φ₃ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (V_A * su2Exp Q₃ (G * φ₃) * V_Cᴴ) *
    (V_C * su2Exp Q₂ (G * φ₂) * V_Bᴴ) *
    (V_B * su2Exp Q₁ (G * φ₁) * V_Aᴴ)

/-- Basepoint-reduced core triangle holonomy loop `exp(i G φ₃ Q₃) * exp(i G φ₂ Q₂) * exp(i G φ₁ Q₁)`. -/
noncomputable def su2CoreTriangleLoop (Q₁ Q₂ Q₃ : Matrix (Fin 2) (Fin 2) ℂ)
    (G φ₁ φ₂ φ₃ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  su2Exp Q₃ (G * φ₃) * su2Exp Q₂ (G * φ₂) * su2Exp Q₁ (G * φ₁)

/-- **Frame-Unitary Gauge Covariance (`su2_dressed_loop_gauge_covariance`):**
Intermediate frame unitaries `V_B, V_C` cancel identically, conjugating the core loop by `V_A` and
leaving `‖qubitOp U_loop - 1‖` strictly gauge-invariant. -/
theorem su2_dressed_loop_gauge_covariance
    (V_A V_B V_C Q₁ Q₂ Q₃ : Matrix (Fin 2) (Fin 2) ℂ)
    (hVA : IsUnitary V_A) (hVB : IsUnitary V_B) (hVC : IsUnitary V_C)
    (G φ₁ φ₂ φ₃ : ℝ) :
    su2DressedTriangleLoop V_A V_B V_C Q₁ Q₂ Q₃ G φ₁ φ₂ φ₃ =
      V_A * su2CoreTriangleLoop Q₁ Q₂ Q₃ G φ₁ φ₂ φ₃ * V_Aᴴ ∧
    ‖qubitOp (su2DressedTriangleLoop V_A V_B V_C Q₁ Q₂ Q₃ G φ₁ φ₂ φ₃) - 1‖ =
      ‖qubitOp (su2CoreTriangleLoop Q₁ Q₂ Q₃ G φ₁ φ₂ φ₃) - 1‖ := by
  have hEq : su2DressedTriangleLoop V_A V_B V_C Q₁ Q₂ Q₃ G φ₁ φ₂ φ₃ =
      V_A * su2CoreTriangleLoop Q₁ Q₂ Q₃ G φ₁ φ₂ φ₃ * V_Aᴴ := by
    unfold su2DressedTriangleLoop su2CoreTriangleLoop
    calc (V_A * su2Exp Q₃ (G * φ₃) * V_Cᴴ) * (V_C * su2Exp Q₂ (G * φ₂) * V_Bᴴ) *
          (V_B * su2Exp Q₁ (G * φ₁) * V_Aᴴ)
        = V_A * su2Exp Q₃ (G * φ₃) * (V_Cᴴ * V_C) * su2Exp Q₂ (G * φ₂) *
            (V_Bᴴ * V_B) * su2Exp Q₁ (G * φ₁) * V_Aᴴ := by
          simp only [Matrix.mul_assoc]
      _ = V_A * (su2Exp Q₃ (G * φ₃) * su2Exp Q₂ (G * φ₂) * su2Exp Q₁ (G * φ₁)) * V_Aᴴ := by
          rw [hVC.1, Matrix.mul_one, hVB.1, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
  refine ⟨hEq, ?_⟩
  rw [hEq]
  have hDiffConj : V_A * su2CoreTriangleLoop Q₁ Q₂ Q₃ G φ₁ φ₂ φ₃ * V_Aᴴ - 1 =
      V_A * (su2CoreTriangleLoop Q₁ Q₂ Q₃ G φ₁ φ₂ φ₃ - 1) * V_Aᴴ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hVA.2]
  rw [← qubitOp_one, ← qubitOp_sub, ← qubitOp_sub, hDiffConj, qubitOp_mul, qubitOp_mul]
  let uA := qubitOp V_A
  let uAH := qubitOp V_Aᴴ
  let opC := qubitOp (su2CoreTriangleLoop Q₁ Q₂ Q₃ G φ₁ φ₂ φ₃ - 1)
  have hNormA : ‖uA‖ ≤ 1 := qubitOp_norm_le_one_of_unitary hVA
  have hNormAH : ‖uAH‖ ≤ 1 := by
    have hVAH : IsUnitary V_Aᴴ := ⟨by rw [Matrix.conjTranspose_conjTranspose]; exact hVA.2,
      by rw [Matrix.conjTranspose_conjTranspose]; exact hVA.1⟩
    exact qubitOp_norm_le_one_of_unitary hVAH
  have hUpper : ‖uA * opC * uAH‖ ≤ ‖opC‖ := by
    calc ‖uA * opC * uAH‖
        ≤ ‖uA * opC‖ * ‖uAH‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (‖uA‖ * ‖opC‖) * ‖uAH‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ ≤ (1 * ‖opC‖) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hNormA (norm_nonneg _)) hNormAH
            (norm_nonneg _) (mul_nonneg zero_le_one (norm_nonneg _))
      _ = ‖opC‖ := by ring
  have hRecover : opC = uAH * (uA * opC * uAH) * uA := by
    have hL : uAH * uA = 1 := by
      change qubitOp V_Aᴴ * qubitOp V_A = 1
      rw [← qubitOp_mul, hVA.1, qubitOp_one]
    have hR : uAH * uA = 1 := hL
    calc opC = 1 * opC * 1 := by rw [one_mul, mul_one]
      _ = (uAH * uA) * opC * (uAH * uA) := by rw [hL]
      _ = uAH * (uA * opC * uAH) * uA := by simp only [mul_assoc]
  have hLower : ‖opC‖ ≤ ‖uA * opC * uAH‖ := by
    calc ‖opC‖
        = ‖uAH * (uA * opC * uAH) * uA‖ := by rw [← hRecover]
      _ ≤ ‖uAH * (uA * opC * uAH)‖ * ‖uA‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (‖uAH‖ * ‖uA * opC * uAH‖) * ‖uA‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ ≤ (1 * ‖uA * opC * uAH‖) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hNormAH (norm_nonneg _)) hNormA
            (norm_nonneg _) (mul_nonneg zero_le_one (norm_nonneg _))
      _ = ‖uA * opC * uAH‖ := by ring
  exact le_antisymm hUpper hLower

/-- **Exact `G = 0` & Aligned Abelian Flat Recovery (`su2_dressed_loop_flat_recovery`):**
At `G = 0` (for arbitrary generators) OR for aligned commuting generators `(Q, Q, Q)` under scalar
flux balance `φ₁ + φ₂ + φ₃ = 0`, the dressed triangle loop collapses identically to `1`. -/
theorem su2_dressed_loop_flat_recovery
    (V_A V_B V_C Q₁ Q₂ Q₃ : Matrix (Fin 2) (Fin 2) ℂ)
    (hVA : IsUnitary V_A) (hVB : IsUnitary V_B) (hVC : IsUnitary V_C)
    (G φ₁ φ₂ φ₃ : ℝ) :
    (G = 0 →
      su2DressedTriangleLoop V_A V_B V_C Q₁ Q₂ Q₃ G φ₁ φ₂ φ₃ = 1 ∧
      ‖qubitOp (su2DressedTriangleLoop V_A V_B V_C Q₁ Q₂ Q₃ G φ₁ φ₂ φ₃) - 1‖ = 0) ∧
    (Q₂ = Q₁ → Q₃ = Q₁ → φ₁ + φ₂ + φ₃ = 0 →
      su2DressedTriangleLoop V_A V_B V_C Q₁ Q₂ Q₃ G φ₁ φ₂ φ₃ = 1 ∧
      ‖qubitOp (su2DressedTriangleLoop V_A V_B V_C Q₁ Q₂ Q₃ G φ₁ φ₂ φ₃) - 1‖ = 0) := by
  have hCov := su2_dressed_loop_gauge_covariance V_A V_B V_C Q₁ Q₂ Q₃ hVA hVB hVC G φ₁ φ₂ φ₃
  refine ⟨fun hG0 => ?_, fun hQ2 hQ3 hFlux => ?_⟩
  · have hCore : su2CoreTriangleLoop Q₁ Q₂ Q₃ G φ₁ φ₂ φ₃ = 1 := by
      unfold su2CoreTriangleLoop su2Exp
      simp [hG0, NormedSpace.exp_zero]
    have hLoop : su2DressedTriangleLoop V_A V_B V_C Q₁ Q₂ Q₃ G φ₁ φ₂ φ₃ = 1 := by
      rw [hCov.1, hCore, Matrix.mul_one, hVA.2]
    refine ⟨hLoop, ?_⟩
    rw [hLoop, qubitOp_one, sub_self, norm_zero]
  · have hCore : su2CoreTriangleLoop Q₁ Q₂ Q₃ G φ₁ φ₂ φ₃ = 1 := by
      unfold su2CoreTriangleLoop su2Exp
      rw [hQ2, hQ3]
      have hC32 : Commute ((Complex.I * ((G * φ₃ : ℝ) : ℂ)) • Q₁)
          ((Complex.I * ((G * φ₂ : ℝ) : ℂ)) • Q₁) :=
        ((Commute.refl Q₁).smul_left _).smul_right _
      have hSum23 : ((Complex.I * ((G * φ₃ : ℝ) : ℂ)) • Q₁) +
          ((Complex.I * ((G * φ₂ : ℝ) : ℂ)) • Q₁) =
          (Complex.I * (((G * (φ₃ + φ₂) : ℝ) : ℂ))) • Q₁ := by
        rw [← add_smul]
        congr 1
        push_cast
        ring
      have hC231 : Commute ((Complex.I * (((G * (φ₃ + φ₂) : ℝ) : ℂ))) • Q₁)
          ((Complex.I * ((G * φ₁ : ℝ) : ℂ)) • Q₁) :=
        ((Commute.refl Q₁).smul_left _).smul_right _
      rw [← Matrix.exp_add_of_commute _ _ hC32, hSum23, ← Matrix.exp_add_of_commute _ _ hC231]
      have hZero : (Complex.I * (((G * (φ₃ + φ₂) : ℝ) : ℂ))) • Q₁ +
          ((Complex.I * ((G * φ₁ : ℝ) : ℂ)) • Q₁) = 0 := by
        rw [← add_smul]
        have hSc : Complex.I * (((G * (φ₃ + φ₂) : ℝ) : ℂ)) +
            Complex.I * ((G * φ₁ : ℝ) : ℂ) = 0 := by
          have hR : G * (φ₃ + φ₂) + G * φ₁ = 0 := by
            calc G * (φ₃ + φ₂) + G * φ₁ = G * (φ₁ + φ₂ + φ₃) := by ring
              _ = G * 0 := by rw [hFlux]
              _ = 0 := mul_zero G
          calc Complex.I * (((G * (φ₃ + φ₂) : ℝ) : ℂ)) + Complex.I * ((G * φ₁ : ℝ) : ℂ)
              = Complex.I * (((G * (φ₃ + φ₂) + G * φ₁ : ℝ) : ℂ)) := by push_cast; ring
            _ = 0 := by rw [hR, Complex.ofReal_zero, mul_zero]
        rw [hSc, zero_smul]
      rw [hZero, NormedSpace.exp_zero]
    have hLoop : su2DressedTriangleLoop V_A V_B V_C Q₁ Q₂ Q₃ G φ₁ φ₂ φ₃ = 1 := by
      rw [hCov.1, hCore, Matrix.mul_one, hVA.2]
    refine ⟨hLoop, ?_⟩
    rw [hLoop, qubitOp_one, sub_self, norm_zero]

/-- Four-edge $SU(2)$ commutator dressing loop `exp(-i G φ₂ σ_y) exp(-i G φ₁ σ_x) exp(i G φ₂ σ_y) exp(i G φ₁ σ_x)`
having zero net scalar flux `φ₁ + φ₂ - φ₁ - φ₂ = 0` and vanishing `O(G)` linear term. -/
noncomputable def su2CommutatorLoop (G φ₁ φ₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  su2Exp pauliY (-(G * φ₂)) * su2Exp pauliX (-(G * φ₁)) *
    su2Exp pauliY (G * φ₂) * su2Exp pauliX (G * φ₁)

theorem su2CommutatorLoop_pauli_expansion (G φ₁ φ₂ : ℝ) :
    let a := G * φ₁
    let b := G * φ₂
    let ca := Real.cos a
    let sa := Real.sin a
    let cb := Real.cos b
    let sb := Real.sin b
    su2CommutatorLoop G φ₁ φ₂ =
      ((1 - 2 * sa ^ 2 * sb ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      (Complex.I * ((2 * ca * sa * sb ^ 2 : ℝ) : ℂ)) • pauliX +
      (Complex.I * ((-2 * cb * sa ^ 2 * sb : ℝ) : ℂ)) • pauliY +
      (Complex.I * ((2 * ca * cb * sa * sb : ℝ) : ℂ)) • pauliZ := by
  have hPair : ∀ (c₁ s₁ c₂ s₂ : ℂ),
      (c₂ • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (Complex.I * s₂) • pauliY) *
        (c₁ • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (Complex.I * s₁) • pauliX) =
      (c₂ * c₁) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (Complex.I * (c₂ * s₁)) • pauliX +
        (Complex.I * (s₂ * c₁)) • pauliY +
        (Complex.I * (s₂ * s₁)) • pauliZ := by
    intro c₁ s₁ c₂ s₂
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      pauliY_mul_pauliX, smul_smul]
    have hI3 : Complex.I ^ 3 = -Complex.I := by
      calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
        _ = (-1) * Complex.I := by rw [Complex.I_sq]
        _ = -Complex.I := by ring
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring_nf
    rw [hI3]
    ring
  have hBasisMul : ∀ (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℂ),
      (a₀ • (1 : Matrix (Fin 2) (Fin 2) ℂ) + a₁ • pauliX + a₂ • pauliY + a₃ • pauliZ) *
        (b₀ • (1 : Matrix (Fin 2) (Fin 2) ℂ) + b₁ • pauliX + b₂ • pauliY + b₃ • pauliZ) =
      (a₀ * b₀ + a₁ * b₁ + a₂ * b₂ + a₃ * b₃) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (a₀ * b₁ + a₁ * b₀ + Complex.I * (a₂ * b₃ - a₃ * b₂)) • pauliX +
        (a₀ * b₂ + a₂ * b₀ + Complex.I * (a₃ * b₁ - a₁ * b₃)) • pauliY +
        (a₀ * b₃ + a₃ * b₀ + Complex.I * (a₁ * b₂ - a₂ * b₁)) • pauliZ := by
    intro a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      pauliX_sq, pauliY_sq, pauliZ_sq, pauliX_mul_pauliY, pauliY_mul_pauliX,
      pauliX_mul_pauliZ, pauliZ_mul_pauliX, pauliY_mul_pauliZ, pauliZ_mul_pauliY, smul_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring_nf
  have hC1 : (Real.cos (G * φ₁) : ℂ) ^ 2 = 1 - (Real.sin (G * φ₁) : ℂ) ^ 2 := by
    have h : ((Real.cos (G * φ₁) ^ 2 : ℝ) : ℂ) = ((1 - Real.sin (G * φ₁) ^ 2 : ℝ) : ℂ) := by
      congr 1; linarith [Real.cos_sq_add_sin_sq (G * φ₁)]
    exact_mod_cast h
  have hC2 : (Real.cos (G * φ₂) : ℂ) ^ 2 = 1 - (Real.sin (G * φ₂) : ℂ) ^ 2 := by
    have h : ((Real.cos (G * φ₂) ^ 2 : ℝ) : ℂ) = ((1 - Real.sin (G * φ₂) ^ 2 : ℝ) : ℂ) := by
      congr 1; linarith [Real.cos_sq_add_sin_sq (G * φ₂)]
    exact_mod_cast h
  unfold su2CommutatorLoop
  rw [su2_exp_formula pauliX_sq, su2_exp_formula pauliY_sq,
    su2_exp_formula pauliX_sq, su2_exp_formula pauliY_sq,
    Real.cos_neg, Real.sin_neg, Real.cos_neg, Real.sin_neg]
  simp only [Complex.ofReal_neg]
  rw [Matrix.mul_assoc (_ * _) _ _, hPair, hPair, hBasisMul]
  have hP0 :
      ((Real.cos (G * φ₂) : ℂ) * (Real.cos (G * φ₁) : ℂ) * ((Real.cos (G * φ₂) : ℂ) * (Real.cos (G * φ₁) : ℂ)) +
        Complex.I * ((Real.cos (G * φ₂) : ℂ) * -(Real.sin (G * φ₁) : ℂ)) *
          (Complex.I * ((Real.cos (G * φ₂) : ℂ) * (Real.sin (G * φ₁) : ℂ))) +
        Complex.I * (-(Real.sin (G * φ₂) : ℂ) * (Real.cos (G * φ₁) : ℂ)) *
          (Complex.I * ((Real.sin (G * φ₂) : ℂ) * (Real.cos (G * φ₁) : ℂ))) +
        Complex.I * (-(Real.sin (G * φ₂) : ℂ) * -(Real.sin (G * φ₁) : ℂ)) *
          (Complex.I * ((Real.sin (G * φ₂) : ℂ) * (Real.sin (G * φ₁) : ℂ)))) =
      ((1 - 2 * (Real.sin (G * φ₁)) ^ 2 * (Real.sin (G * φ₂)) ^ 2 : ℝ) : ℂ) := by
    simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_one, Complex.ofReal_ofNat]
    calc ((Real.cos (G * φ₂) : ℂ) * (Real.cos (G * φ₁) : ℂ) * ((Real.cos (G * φ₂) : ℂ) * (Real.cos (G * φ₁) : ℂ)) +
          Complex.I * ((Real.cos (G * φ₂) : ℂ) * -(Real.sin (G * φ₁) : ℂ)) *
            (Complex.I * ((Real.cos (G * φ₂) : ℂ) * (Real.sin (G * φ₁) : ℂ))) +
          Complex.I * (-(Real.sin (G * φ₂) : ℂ) * (Real.cos (G * φ₁) : ℂ)) *
            (Complex.I * ((Real.sin (G * φ₂) : ℂ) * (Real.cos (G * φ₁) : ℂ))) +
          Complex.I * (-(Real.sin (G * φ₂) : ℂ) * -(Real.sin (G * φ₁) : ℂ)) *
            (Complex.I * ((Real.sin (G * φ₂) : ℂ) * (Real.sin (G * φ₁) : ℂ))))
        = (Real.cos (G * φ₂) : ℂ) ^ 2 * (Real.cos (G * φ₁) : ℂ) ^ 2 -
            Complex.I ^ 2 * (Real.cos (G * φ₂) : ℂ) ^ 2 * (Real.sin (G * φ₁) : ℂ) ^ 2 -
            Complex.I ^ 2 * (Real.sin (G * φ₂) : ℂ) ^ 2 * (Real.cos (G * φ₁) : ℂ) ^ 2 +
            Complex.I ^ 2 * (Real.sin (G * φ₂) : ℂ) ^ 2 * (Real.sin (G * φ₁) : ℂ) ^ 2 := by ring
      _ = (1 - 2 * (Real.sin (G * φ₁) : ℂ) ^ 2 * (Real.sin (G * φ₂) : ℂ) ^ 2) := by
            rw [Complex.I_sq, hC1, hC2]; ring
  have hP1 :
      ((Real.cos (G * φ₂) : ℂ) * (Real.cos (G * φ₁) : ℂ) * (Complex.I * ((Real.cos (G * φ₂) : ℂ) * (Real.sin (G * φ₁) : ℂ))) +
        Complex.I * ((Real.cos (G * φ₂) : ℂ) * -(Real.sin (G * φ₁) : ℂ)) * ((Real.cos (G * φ₂) : ℂ) * (Real.cos (G * φ₁) : ℂ)) +
        Complex.I * (Complex.I * (-(Real.sin (G * φ₂) : ℂ) * (Real.cos (G * φ₁) : ℂ)) *
            (Complex.I * ((Real.sin (G * φ₂) : ℂ) * (Real.sin (G * φ₁) : ℂ))) -
          Complex.I * (-(Real.sin (G * φ₂) : ℂ) * -(Real.sin (G * φ₁) : ℂ)) *
            (Complex.I * ((Real.sin (G * φ₂) : ℂ) * (Real.cos (G * φ₁) : ℂ))))) =
      Complex.I * ((2 * Real.cos (G * φ₁) * Real.sin (G * φ₁) * Real.sin (G * φ₂) ^ 2 : ℝ) : ℂ) := by
    simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
    ring_nf
    have hI3 : Complex.I ^ 3 = -Complex.I := by
      calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
        _ = (-1) * Complex.I := by rw [Complex.I_sq]
        _ = -Complex.I := by ring
    rw [hI3]
    ring
  have hP2 :
      ((Real.cos (G * φ₂) : ℂ) * (Real.cos (G * φ₁) : ℂ) * (Complex.I * ((Real.sin (G * φ₂) : ℂ) * (Real.cos (G * φ₁) : ℂ))) +
        Complex.I * (-(Real.sin (G * φ₂) : ℂ) * (Real.cos (G * φ₁) : ℂ)) * ((Real.cos (G * φ₂) : ℂ) * (Real.cos (G * φ₁) : ℂ)) +
        Complex.I * (Complex.I * (-(Real.sin (G * φ₂) : ℂ) * -(Real.sin (G * φ₁) : ℂ)) *
            (Complex.I * ((Real.cos (G * φ₂) : ℂ) * (Real.sin (G * φ₁) : ℂ))) -
          Complex.I * ((Real.cos (G * φ₂) : ℂ) * -(Real.sin (G * φ₁) : ℂ)) *
            (Complex.I * ((Real.sin (G * φ₂) : ℂ) * (Real.sin (G * φ₁) : ℂ))))) =
      Complex.I * ((-2 * Real.cos (G * φ₂) * Real.sin (G * φ₁) ^ 2 * Real.sin (G * φ₂) : ℝ) : ℂ) := by
    simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_ofNat]
    ring_nf
    have hI3 : Complex.I ^ 3 = -Complex.I := by
      calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
        _ = (-1) * Complex.I := by rw [Complex.I_sq]
        _ = -Complex.I := by ring
    rw [hI3]
    ring
  have hP3 :
      ((Real.cos (G * φ₂) : ℂ) * (Real.cos (G * φ₁) : ℂ) * (Complex.I * ((Real.sin (G * φ₂) : ℂ) * (Real.sin (G * φ₁) : ℂ))) +
        Complex.I * (-(Real.sin (G * φ₂) : ℂ) * -(Real.sin (G * φ₁) : ℂ)) * ((Real.cos (G * φ₂) : ℂ) * (Real.cos (G * φ₁) : ℂ)) +
        Complex.I * (Complex.I * ((Real.cos (G * φ₂) : ℂ) * -(Real.sin (G * φ₁) : ℂ)) *
            (Complex.I * ((Real.sin (G * φ₂) : ℂ) * (Real.cos (G * φ₁) : ℂ))) -
          Complex.I * (-(Real.sin (G * φ₂) : ℂ) * (Real.cos (G * φ₁) : ℂ)) *
            (Complex.I * ((Real.cos (G * φ₂) : ℂ) * (Real.sin (G * φ₁) : ℂ))))) =
      Complex.I * ((2 * Real.cos (G * φ₁) * Real.cos (G * φ₂) * Real.sin (G * φ₁) * Real.sin (G * φ₂) : ℝ) : ℂ) := by
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  rw [hP0, hP1, hP2, hP3]

theorem su2CommutatorLoop_pauliZ_trace (G φ₁ φ₂ : ℝ) :
    (pauliZ * (su2CommutatorLoop G φ₁ φ₂ - 1)).trace =
      Complex.I * (Real.sin (2 * G * φ₁) : ℂ) * (Real.sin (2 * G * φ₂) : ℂ) := by
  rw [su2CommutatorLoop_pauli_expansion G φ₁ φ₂]
  have hSin1 : Real.sin (2 * G * φ₁) = 2 * Real.sin (G * φ₁) * Real.cos (G * φ₁) := by
    rw [show 2 * G * φ₁ = 2 * (G * φ₁) by ring, Real.sin_two_mul]
  have hSin2 : Real.sin (2 * G * φ₂) = 2 * Real.sin (G * φ₂) * Real.cos (G * φ₂) := by
    rw [show 2 * G * φ₂ = 2 * (G * φ₂) by ring, Real.sin_two_mul]
  rw [hSin1, hSin2]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.one_apply, Fin.sum_univ_two, Fin.isValue, smul_eq_mul,
    pauliX, pauliY, pauliZ, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Fin.reduceEq, ↓reduceIte]
  push_cast
  ring

set_option genSizeOfSpec false in
/-- Named `Prop`-valued summary for `su2_bch_quadratic_curvature_hasDerivAt` (Gate 3b). -/
structure SU2BCHCurvatureSummary (φ₁ φ₂ : ℝ) : Prop where
  flatRecoveryAtZero : su2CommutatorLoop 0 φ₁ φ₂ = 1
  vanishingFirstDerivAtZero :
    HasDerivAt (fun G : ℝ => qubitOp (su2CommutatorLoop G φ₁ φ₂)) 0 0
  quadraticCurvatureSecondDerivAtZero :
    HasDerivAt
      (fun G : ℝ => deriv (fun x : ℝ => (pauliZ * (su2CommutatorLoop x φ₁ φ₂ - 1)).trace) G)
      (8 * Complex.I * (φ₁ * φ₂ : ℂ)) 0
  quadraticLowerBound :
    ∀ {G : ℝ}, |G * φ₁| ≤ Real.pi / 4 → |G * φ₂| ≤ Real.pi / 4 →
      (8 / Real.pi ^ 2) * G ^ 2 * |φ₁ * φ₂| ≤ ‖qubitOp (su2CommutatorLoop G φ₁ φ₂) - 1‖
  nonTrivialOfNonzero :
    ∀ {G : ℝ}, G ≠ 0 → φ₁ ≠ 0 → φ₂ ≠ 0 → |G * φ₁| ≤ Real.pi / 4 → |G * φ₂| ≤ Real.pi / 4 →
      su2CommutatorLoop G φ₁ φ₂ ≠ 1 ∧ 0 < ‖qubitOp (su2CommutatorLoop G φ₁ φ₂) - 1‖

/-- **Irreducible Quadratic $O(G^2 |\phi_1 \phi_2|)$ BCH Curvature via `HasDerivAt`
(`su2_bch_quadratic_curvature_hasDerivAt`):**
Even though scalar flux sums to zero and the first `G`-derivative at `0` vanishes identically, the
`[σ_x, σ_y] = 2i σ_z` BCH curvature produces second derivative `8 i φ₁ φ₂` on `tr(σ_z (U_comm - 1))`
and forces the lower bound `(8 / π^2) * G^2 * |φ₁ φ₂| ≤ ‖qubitOp U_comm - 1‖`. -/
theorem su2_bch_quadratic_curvature_hasDerivAt (φ₁ φ₂ : ℝ) :
    SU2BCHCurvatureSummary φ₁ φ₂ := by
  have hAt0 : su2CommutatorLoop 0 φ₁ φ₂ = 1 := by
    unfold su2CommutatorLoop su2Exp
    simp [NormedSpace.exp_zero]
  have hDeriv1 : HasDerivAt (fun G : ℝ => qubitOp (su2CommutatorLoop G φ₁ φ₂)) 0 0 := by
    let qX := qubitOp pauliX
    let qY := qubitOp pauliY
    have hExpDeriv (Q : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) (c : ℝ) :
        HasDerivAt (fun G : ℝ => NormedSpace.exp ((Complex.I * ((G * c : ℝ) : ℂ)) • Q))
          (((Complex.I * (c : ℂ)) • Q)) 0 := by
      have hEq : (fun G : ℝ => NormedSpace.exp ((Complex.I * ((G * c : ℝ) : ℂ)) • Q)) =
          fun G : ℝ => NormedSpace.exp (G • ((Complex.I * (c : ℂ)) • Q)) := by
        funext G
        congr 1
        rw [← smul_assoc]
        congr 1
        rw [Complex.real_smul, Complex.ofReal_mul]
        ring
      rw [hEq]
      have hd := hasDerivAt_exp_smul_const ((Complex.I * (c : ℂ)) • Q) (0 : ℝ)
      have h0 : (0 : ℝ) • ((Complex.I * (c : ℂ)) • Q) = 0 := by ext v; simp
      rw [h0, NormedSpace.exp_zero, one_mul] at hd
      exact hd
    have h1 := hExpDeriv qX φ₁
    have h2 := hExpDeriv qY φ₂
    have h3 := hExpDeriv qX (-φ₁)
    have h4 := hExpDeriv qY (-φ₂)
    have hOpEq : (fun G : ℝ => qubitOp (su2CommutatorLoop G φ₁ φ₂)) =
        fun G : ℝ =>
          NormedSpace.exp ((Complex.I * ((G * (-φ₂) : ℝ) : ℂ)) • qY) *
          NormedSpace.exp ((Complex.I * ((G * (-φ₁) : ℝ) : ℂ)) • qX) *
          NormedSpace.exp ((Complex.I * ((G * φ₂ : ℝ) : ℂ)) • qY) *
          NormedSpace.exp ((Complex.I * ((G * φ₁ : ℝ) : ℂ)) • qX) := by
      funext G
      unfold su2CommutatorLoop su2Exp
      simp only [qubitOp_mul, qubitOp_exp, qubitOp_smul]
      have hNeg1 : -(G * φ₁) = G * (-φ₁) := by ring
      have hNeg2 : -(G * φ₂) = G * (-φ₂) := by ring
      rw [hNeg1, hNeg2]
    rw [hOpEq]
    refine (((h4.mul h3).mul h2).mul h1).congr_deriv ?_
    simp only [Pi.mul_apply, Complex.ofReal_neg]
    have hE0 : ∀ (X : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) (c : ℝ),
        NormedSpace.exp ((Complex.I * (((0 : ℝ) * c : ℝ) : ℂ)) • X) = 1 := by
      intro X c
      have hZ : (Complex.I * (((0 : ℝ) * c : ℝ) : ℂ)) • X = 0 := by ext v; simp
      rw [hZ, NormedSpace.exp_zero]
    rw [hE0 qX φ₁, hE0 qY φ₂, hE0 qX (-φ₁), hE0 qY (-φ₂)]
    simp only [one_mul, mul_one]
    ext x
    simp [neg_smul]
  have hDeriv2 : HasDerivAt
      (fun G : ℝ => deriv (fun x : ℝ => (pauliZ * (su2CommutatorLoop x φ₁ φ₂ - 1)).trace) G)
      (8 * Complex.I * (φ₁ * φ₂ : ℂ)) 0 := by
    have hTrEq : (fun x : ℝ => (pauliZ * (su2CommutatorLoop x φ₁ φ₂ - 1)).trace) =
        fun x : ℝ => Complex.I * (Real.sin (2 * x * φ₁) : ℂ) * (Real.sin (2 * x * φ₂) : ℂ) := by
      funext x
      exact su2CommutatorLoop_pauliZ_trace x φ₁ φ₂
    have hFirstDeriv : ∀ G : ℝ,
        deriv (fun x : ℝ => (pauliZ * (su2CommutatorLoop x φ₁ φ₂ - 1)).trace) G =
          Complex.I * (((2 * φ₁ : ℝ) : ℂ) * (Real.cos (2 * G * φ₁) : ℂ) * (Real.sin (2 * G * φ₂) : ℂ) +
            ((2 * φ₂ : ℝ) : ℂ) * (Real.sin (2 * G * φ₁) : ℂ) * (Real.cos (2 * G * φ₂) : ℂ)) := by
      intro G
      rw [hTrEq]
      have hS1 : HasDerivAt (fun x : ℝ => (Real.sin (2 * x * φ₁) : ℂ))
          (((2 * φ₁ : ℝ) : ℂ) * (Real.cos (2 * G * φ₁) : ℂ)) G := by
        have hArg : HasDerivAt (fun x : ℝ => 2 * x * φ₁) (2 * φ₁) G := by
          simpa using ((hasDerivAt_id G).const_mul 2).mul_const φ₁
        have hReal := (Real.hasDerivAt_sin (2 * G * φ₁)).comp G hArg
        have hC := (Complex.ofRealCLM.hasDerivAt (x := Real.sin (2 * G * φ₁))).scomp G hReal
        simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.real_smul,
          Complex.ofReal_one, smul_eq_mul, one_mul, mul_one, Complex.ofReal_mul,
          mul_comm, mul_left_comm, mul_assoc] using hC
      have hS2 : HasDerivAt (fun x : ℝ => (Real.sin (2 * x * φ₂) : ℂ))
          (((2 * φ₂ : ℝ) : ℂ) * (Real.cos (2 * G * φ₂) : ℂ)) G := by
        have hArg : HasDerivAt (fun x : ℝ => 2 * x * φ₂) (2 * φ₂) G := by
          simpa using ((hasDerivAt_id G).const_mul 2).mul_const φ₂
        have hReal := (Real.hasDerivAt_sin (2 * G * φ₂)).comp G hArg
        have hC := (Complex.ofRealCLM.hasDerivAt (x := Real.sin (2 * G * φ₂))).scomp G hReal
        simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.real_smul,
          Complex.ofReal_one, smul_eq_mul, one_mul, mul_one, Complex.ofReal_mul,
          mul_comm, mul_left_comm, mul_assoc] using hC
      have hMul := (hS1.const_mul Complex.I).mul hS2
      have hMulFn : (fun x : ℝ => Complex.I * (Real.sin (2 * x * φ₁) : ℂ) * (Real.sin (2 * x * φ₂) : ℂ)) =
          (fun x : ℝ => Complex.I * (Real.sin (2 * x * φ₁) : ℂ)) * (fun x : ℝ => (Real.sin (2 * x * φ₂) : ℂ)) := rfl
      rw [hMulFn, hMul.deriv]
      ring
    have hFunEq : (fun G : ℝ => deriv (fun x : ℝ => (pauliZ * (su2CommutatorLoop x φ₁ φ₂ - 1)).trace) G) =
        fun G : ℝ =>
          Complex.I * (((2 * φ₁ : ℝ) : ℂ) * (Real.cos (2 * G * φ₁) : ℂ) * (Real.sin (2 * G * φ₂) : ℂ) +
            ((2 * φ₂ : ℝ) : ℂ) * (Real.sin (2 * G * φ₁) : ℂ) * (Real.cos (2 * G * φ₂) : ℂ)) :=
      funext hFirstDeriv
    rw [hFunEq]
    have hCos1 : HasDerivAt (fun x : ℝ => (Real.cos (2 * x * φ₁) : ℂ)) 0 0 := by
      have hArg : HasDerivAt (fun x : ℝ => 2 * x * φ₁) (2 * φ₁) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const φ₁
      have hReal := (Real.hasDerivAt_cos (2 * (0 : ℝ) * φ₁)).comp 0 hArg
      have hC := (Complex.ofRealCLM.hasDerivAt (x := Real.cos (2 * (0 : ℝ) * φ₁))).scomp 0 hReal
      simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.real_smul,
        Complex.ofReal_one, smul_eq_mul, mul_one, mul_zero, zero_mul,
        Real.sin_zero, Complex.ofReal_zero, neg_zero] using hC
    have hCos2 : HasDerivAt (fun x : ℝ => (Real.cos (2 * x * φ₂) : ℂ)) 0 0 := by
      have hArg : HasDerivAt (fun x : ℝ => 2 * x * φ₂) (2 * φ₂) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const φ₂
      have hReal := (Real.hasDerivAt_cos (2 * (0 : ℝ) * φ₂)).comp 0 hArg
      have hC := (Complex.ofRealCLM.hasDerivAt (x := Real.cos (2 * (0 : ℝ) * φ₂))).scomp 0 hReal
      simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.real_smul,
        Complex.ofReal_one, smul_eq_mul, mul_one, mul_zero, zero_mul,
        Real.sin_zero, Complex.ofReal_zero, neg_zero] using hC
    have hSin1 : HasDerivAt (fun x : ℝ => (Real.sin (2 * x * φ₁) : ℂ)) ((2 * φ₁ : ℝ) : ℂ) 0 := by
      have hArg : HasDerivAt (fun x : ℝ => 2 * x * φ₁) (2 * φ₁) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const φ₁
      have hReal := (Real.hasDerivAt_sin (2 * (0 : ℝ) * φ₁)).comp 0 hArg
      have hC := (Complex.ofRealCLM.hasDerivAt (x := Real.sin (2 * (0 : ℝ) * φ₁))).scomp 0 hReal
      simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.real_smul,
        Complex.ofReal_one, smul_eq_mul, mul_one, mul_zero, zero_mul,
        Real.cos_zero, one_mul] using hC
    have hSin2 : HasDerivAt (fun x : ℝ => (Real.sin (2 * x * φ₂) : ℂ)) ((2 * φ₂ : ℝ) : ℂ) 0 := by
      have hArg : HasDerivAt (fun x : ℝ => 2 * x * φ₂) (2 * φ₂) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const φ₂
      have hReal := (Real.hasDerivAt_sin (2 * (0 : ℝ) * φ₂)).comp 0 hArg
      have hC := (Complex.ofRealCLM.hasDerivAt (x := Real.sin (2 * (0 : ℝ) * φ₂))).scomp 0 hReal
      simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.real_smul,
        Complex.ofReal_one, smul_eq_mul, mul_one, mul_zero, zero_mul,
        Real.cos_zero, one_mul] using hC
    have hTerm1 := (hCos1.const_mul ((2 * φ₁ : ℝ) : ℂ)).mul hSin2
    have hTerm2 := (hSin1.const_mul ((2 * φ₂ : ℝ) : ℂ)).mul hCos2
    have hAll := (hTerm1.add hTerm2).const_mul Complex.I
    have hVal : Complex.I *
        ((((2 * φ₁ : ℝ) : ℂ) * 0 * (Real.sin (2 * (0 : ℝ) * φ₂) : ℂ) +
          ((2 * φ₁ : ℝ) : ℂ) * (Real.cos (2 * (0 : ℝ) * φ₁) : ℂ) * ((2 * φ₂ : ℝ) : ℂ)) +
         (((2 * φ₂ : ℝ) : ℂ) * ((2 * φ₁ : ℝ) : ℂ) * (Real.cos (2 * (0 : ℝ) * φ₂) : ℂ) +
          ((2 * φ₂ : ℝ) : ℂ) * (Real.sin (2 * (0 : ℝ) * φ₁) : ℂ) * 0)) =
        8 * Complex.I * (φ₁ * φ₂ : ℂ) := by
      simp
      ring
    simpa only [hVal] using hAll
  have hQuad : ∀ {G : ℝ}, |G * φ₁| ≤ Real.pi / 4 → |G * φ₂| ≤ Real.pi / 4 →
      (8 / Real.pi ^ 2) * G ^ 2 * |φ₁ * φ₂| ≤ ‖qubitOp (su2CommutatorLoop G φ₁ φ₂) - 1‖ := by
    intro G hB1 hB2
    have hTrNorm : ‖(pauliZ * (su2CommutatorLoop G φ₁ φ₂ - 1)).trace‖ / 2 ≤
        ‖qubitOp (su2CommutatorLoop G φ₁ φ₂) - 1‖ := by
      have h1 := half_abs_trace_le_qubitOp_norm (pauliZ * (su2CommutatorLoop G φ₁ φ₂ - 1))
      have h2 : ‖qubitOp (pauliZ * (su2CommutatorLoop G φ₁ φ₂ - 1))‖ ≤
          ‖qubitOp (su2CommutatorLoop G φ₁ φ₂) - 1‖ := by
        rw [qubitOp_mul, qubitOp_sub, qubitOp_one]
        calc ‖qubitOp pauliZ * (qubitOp (su2CommutatorLoop G φ₁ φ₂) - 1)‖
            ≤ ‖qubitOp pauliZ‖ * ‖qubitOp (su2CommutatorLoop G φ₁ φ₂) - 1‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ 1 * ‖qubitOp (su2CommutatorLoop G φ₁ φ₂) - 1‖ :=
              mul_le_mul_of_nonneg_right (qubitOp_norm_le_one_of_unitary pauliZ_isUnitary)
                (norm_nonneg _)
          _ = ‖qubitOp (su2CommutatorLoop G φ₁ φ₂) - 1‖ := one_mul _
      exact h1.trans h2
    have hTrVal : ‖(pauliZ * (su2CommutatorLoop G φ₁ φ₂ - 1)).trace‖ =
        |Real.sin (2 * G * φ₁)| * |Real.sin (2 * G * φ₂)| := by
      rw [su2CommutatorLoop_pauliZ_trace, norm_mul, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have hJordan (x : ℝ) (hx : |x| ≤ Real.pi / 2) : 2 / Real.pi * |x| ≤ |Real.sin x| := by
      have h0 := Real.mul_le_sin (abs_nonneg x) hx
      rcases le_total 0 x with hPos | hNeg
      · rw [abs_of_nonneg hPos] at h0 ⊢
        exact h0.trans (le_abs_self _)
      · rw [abs_of_nonpos hNeg] at h0 ⊢
        rw [← abs_neg (Real.sin x), ← Real.sin_neg]
        exact h0.trans (le_abs_self _)
    have hJ1 : 2 / Real.pi * |2 * G * φ₁| ≤ |Real.sin (2 * G * φ₁)| := by
      refine hJordan (2 * G * φ₁) ?_
      rw [show 2 * G * φ₁ = 2 * (G * φ₁) by ring, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
      linarith
    have hJ2 : 2 / Real.pi * |2 * G * φ₂| ≤ |Real.sin (2 * G * φ₂)| := by
      refine hJordan (2 * G * φ₂) ?_
      rw [show 2 * G * φ₂ = 2 * (G * φ₂) by ring, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
      linarith
    have hProdJordan : (2 / Real.pi * |2 * G * φ₁|) * (2 / Real.pi * |2 * G * φ₂|) ≤
        |Real.sin (2 * G * φ₁)| * |Real.sin (2 * G * φ₂)| :=
      mul_le_mul hJ1 hJ2 (mul_nonneg (by positivity) (abs_nonneg _)) (abs_nonneg _)
    have hSimp : ((2 / Real.pi * |2 * G * φ₁|) * (2 / Real.pi * |2 * G * φ₂|)) / 2 =
        (8 / Real.pi ^ 2) * G ^ 2 * |φ₁ * φ₂| := by
      have hA1 : |2 * G * φ₁| = 2 * |G| * |φ₁| := by
        rw [abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
      have hA2 : |2 * G * φ₂| = 2 * |G| * |φ₂| := by
        rw [abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
      rw [hA1, hA2, abs_mul]
      have hGSq : |G| * |G| = G ^ 2 := by rw [← abs_mul, ← sq, abs_sq]
      calc ((2 / Real.pi * (2 * |G| * |φ₁|)) * (2 / Real.pi * (2 * |G| * |φ₂|))) / 2
          = (8 / Real.pi ^ 2) * (|G| * |G|) * (|φ₁| * |φ₂|) := by ring
        _ = (8 / Real.pi ^ 2) * G ^ 2 * (|φ₁| * |φ₂|) := by rw [hGSq]
    rw [← hSimp]
    have hDiv : ((2 / Real.pi * |2 * G * φ₁|) * (2 / Real.pi * |2 * G * φ₂|)) / 2 ≤
        (|Real.sin (2 * G * φ₁)| * |Real.sin (2 * G * φ₂)|) / 2 := by
      linarith
    rw [← hTrVal] at hDiv
    exact hDiv.trans hTrNorm
  refine ⟨hAt0, hDeriv1, hDeriv2, @hQuad, fun {G} hG h1 h2 hB1 hB2 => ?_⟩
  have hLow := hQuad hB1 hB2
  have hPos : 0 < (8 / Real.pi ^ 2) * G ^ 2 * |φ₁ * φ₂| := by
    have hPi : 0 < Real.pi := Real.pi_pos
    have hG2 : 0 < G ^ 2 := sq_pos_of_ne_zero hG
    have hPhi : 0 < |φ₁ * φ₂| := abs_pos.mpr (mul_ne_zero h1 h2)
    positivity
  have hNormPos : 0 < ‖qubitOp (su2CommutatorLoop G φ₁ φ₂) - 1‖ := lt_of_lt_of_le hPos hLow
  refine ⟨fun hEq1 => ?_, hNormPos⟩
  rw [hEq1, qubitOp_one, sub_self, norm_zero] at hNormPos
  exact lt_irrefl 0 hNormPos

/-- Core 3-edge `(σ_x, σ_y, σ_z)` Pauli triangle loop `exp(i G φ₃ σ_z) exp(i G φ₂ σ_y) exp(i G φ₁ σ_x)`. -/
noncomputable def su2CorePauliTriangle (G φ₁ φ₂ φ₃ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  su2CoreTriangleLoop pauliX pauliY pauliZ G φ₁ φ₂ φ₃

/-- Observer-dressed 3-edge `(σ_x, σ_y, σ_z)` triangle loop matching `P_QRF_6`. -/
noncomputable def su2PauliTriangleLoop (V_A V_B V_C : Matrix (Fin 2) (Fin 2) ℂ)
    (G φ₁ φ₂ φ₃ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  su2DressedTriangleLoop V_A V_B V_C pauliX pauliY pauliZ G φ₁ φ₂ φ₃

theorem su2CorePauliTriangle_expansion (G φ₁ φ₂ φ₃ : ℝ) :
    let c₁ := Real.cos (G * φ₁)
    let s₁ := Real.sin (G * φ₁)
    let c₂ := Real.cos (G * φ₂)
    let s₂ := Real.sin (G * φ₂)
    let c₃ := Real.cos (G * φ₃)
    let s₃ := Real.sin (G * φ₃)
    su2CorePauliTriangle G φ₁ φ₂ φ₃ =
      ((c₁ * c₂ * c₃ - s₁ * s₂ * s₃ : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      (Complex.I * ((c₃ * c₂ * s₁ + c₁ * s₂ * s₃ : ℝ) : ℂ)) • pauliX +
      (Complex.I * ((c₃ * s₂ * c₁ - s₁ * c₂ * s₃ : ℝ) : ℂ)) • pauliY +
      (Complex.I * ((c₁ * c₂ * s₃ + c₃ * s₁ * s₂ : ℝ) : ℂ)) • pauliZ := by
  have hI3 : Complex.I ^ 3 = -Complex.I := by
    calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
      _ = (-1) * Complex.I := by rw [Complex.I_sq]
      _ = -Complex.I := by ring
  have hI4 : Complex.I ^ 4 = 1 := by
    calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [Complex.I_sq]
      _ = 1 := by norm_num
  unfold su2CorePauliTriangle su2CoreTriangleLoop
  rw [su2_exp_formula pauliX_sq, su2_exp_formula pauliY_sq, su2_exp_formula pauliZ_sq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;> simp only [hI4, hI3, Complex.I_sq] <;> ring

set_option genSizeOfSpec false in
/-- Named `Prop`-valued summary for `pauli_triangle_zero_flux_nonabelian_obstruction` (Gate 3b). -/
structure PauliTriangleObstructionSummary (V_A V_B V_C : Matrix (Fin 2) (Fin 2) ℂ)
    (φ₁ φ₂ φ₃ : ℝ) : Prop where
  zeroNetScalarFlux : φ₁ + φ₂ + φ₃ = 0
  flatRecoveryAtZero : su2PauliTriangleLoop V_A V_B V_C 0 φ₁ φ₂ φ₃ = 1
  bchSecondDerivCurvatureAtZero :
    HasDerivAt
      (fun G : ℝ => deriv (fun x : ℝ => qubitOp (su2CorePauliTriangle x φ₁ φ₂ φ₃)) G)
      (-(((φ₁ ^ 2 + φ₂ ^ 2 + φ₃ ^ 2 : ℝ) : ℂ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) +
        (2 * Complex.I * ((φ₂ * φ₃ : ℝ) : ℂ)) • qubitOp pauliX +
        (-2 * Complex.I * ((φ₁ * φ₃ : ℝ) : ℂ)) • qubitOp pauliY +
        (2 * Complex.I * ((φ₁ * φ₂ : ℝ) : ℂ)) • qubitOp pauliZ) 0
  loopNontrivialInPrincipalWindow :
    ∀ {G : ℝ}, 0 < |G * φ₂| → |G * φ₂| < Real.pi / 2 → |G * φ₃| < Real.pi / 2 →
      su2PauliTriangleLoop V_A V_B V_C G φ₁ φ₂ φ₃ ≠ 1 ∧
      0 < ‖qubitOp (su2PauliTriangleLoop V_A V_B V_C G φ₁ φ₂ φ₃) - 1‖

/-- **Non-Abelian `(σ_x, σ_y, σ_z)` Triangle Obstruction under Zero Scalar Flux
(`pauli_triangle_zero_flux_nonabelian_obstruction`, explains `P_QRF_6`):**
Whenever `φ₁ + φ₂ + φ₃ = 0` and observer frames `V_A, V_B, V_C` are unitary:
1. `G = 0` recovers exact gluing (`U_loop = 1`),
2. `HasDerivAt` yields the exact `O(G²)` BCH commutator curvature
   `2i(φ₂ φ₃ σ_x - φ₁ φ₃ σ_y + φ₁ φ₂ σ_z)` in the second `G`-derivative at `0`,
3. for any coupling `G` in the principal window `0 < |G φ₂| < π/2, |G φ₃| < π/2`,
   `U_loop ≠ 1` and `0 < ‖qubitOp U_loop - 1‖`, refuting scalar flux-balance sufficiency (`P_QRF_6`). -/
theorem pauli_triangle_zero_flux_nonabelian_obstruction
    (V_A V_B V_C : Matrix (Fin 2) (Fin 2) ℂ)
    (hVA : IsUnitary V_A) (hVB : IsUnitary V_B) (hVC : IsUnitary V_C)
    {φ₁ φ₂ φ₃ : ℝ} (hFlux : φ₁ + φ₂ + φ₃ = 0) :
    PauliTriangleObstructionSummary V_A V_B V_C φ₁ φ₂ φ₃ := by
  have hFlat0 := (su2_dressed_loop_flat_recovery V_A V_B V_C pauliX pauliY pauliZ hVA hVB hVC 0 φ₁ φ₂ φ₃).1 rfl
  have hDeriv2 : HasDerivAt
      (fun G : ℝ => deriv (fun x : ℝ => qubitOp (su2CorePauliTriangle x φ₁ φ₂ φ₃)) G)
      (-(((φ₁ ^ 2 + φ₂ ^ 2 + φ₃ ^ 2 : ℝ) : ℂ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) +
        (2 * Complex.I * ((φ₂ * φ₃ : ℝ) : ℂ)) • qubitOp pauliX +
        (-2 * Complex.I * ((φ₁ * φ₃ : ℝ) : ℂ)) • qubitOp pauliY +
        (2 * Complex.I * ((φ₁ * φ₂ : ℝ) : ℂ)) • qubitOp pauliZ) 0 := by
    let qX := qubitOp pauliX
    let qY := qubitOp pauliY
    let qZ := qubitOp pauliZ
    let E₁ : ℝ → (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
      fun G => NormedSpace.exp (G • ((Complex.I * (φ₁ : ℂ)) • qX))
    let E₂ : ℝ → (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
      fun G => NormedSpace.exp (G • ((Complex.I * (φ₂ : ℂ)) • qY))
    let E₃ : ℝ → (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
      fun G => NormedSpace.exp (G • ((Complex.I * (φ₃ : ℂ)) • qZ))
    have hE₁ : ∀ G, HasDerivAt E₁ (E₁ G * ((Complex.I * (φ₁ : ℂ)) • qX)) G :=
      hasDerivAt_exp_smul_const ((Complex.I * (φ₁ : ℂ)) • qX)
    have hE₂ : ∀ G, HasDerivAt E₂ (E₂ G * ((Complex.I * (φ₂ : ℂ)) • qY)) G :=
      hasDerivAt_exp_smul_const ((Complex.I * (φ₂ : ℂ)) • qY)
    have hE₃ : ∀ G, HasDerivAt E₃ (E₃ G * ((Complex.I * (φ₃ : ℂ)) • qZ)) G :=
      hasDerivAt_exp_smul_const ((Complex.I * (φ₃ : ℂ)) • qZ)
    have hCoreEq : (fun x : ℝ => qubitOp (su2CorePauliTriangle x φ₁ φ₂ φ₃)) =
        fun x : ℝ => E₃ x * E₂ x * E₁ x := by
      funext x
      unfold su2CorePauliTriangle su2CoreTriangleLoop su2Exp
      simp only [qubitOp_mul, qubitOp_exp, qubitOp_smul]
      congr 1
      · congr 1
        · congr 1; rw [← smul_assoc]; congr 1; rw [Complex.real_smul, Complex.ofReal_mul]; ring
        · congr 1; rw [← smul_assoc]; congr 1; rw [Complex.real_smul, Complex.ofReal_mul]; ring
      · congr 1; rw [← smul_assoc]; congr 1; rw [Complex.real_smul, Complex.ofReal_mul]; ring
    have hFirst : ∀ G : ℝ,
        deriv (fun x : ℝ => qubitOp (su2CorePauliTriangle x φ₁ φ₂ φ₃)) G =
          (E₃ G * ((Complex.I * (φ₃ : ℂ)) • qZ)) * E₂ G * E₁ G +
          E₃ G * (E₂ G * ((Complex.I * (φ₂ : ℂ)) • qY)) * E₁ G +
          E₃ G * E₂ G * (E₁ G * ((Complex.I * (φ₁ : ℂ)) • qX)) := by
      intro G
      rw [hCoreEq]
      have hP := ((hE₃ G).mul (hE₂ G)).mul (hE₁ G)
      have hMulFn : (fun x : ℝ => E₃ x * E₂ x * E₁ x) = (E₃ * E₂) * E₁ := rfl
      rw [hMulFn, hP.deriv]
      simp only [Pi.mul_apply, add_mul, mul_assoc]
    have hFunEq : (fun G : ℝ => deriv (fun x : ℝ => qubitOp (su2CorePauliTriangle x φ₁ φ₂ φ₃)) G) =
        fun G : ℝ =>
          (E₃ G * ((Complex.I * (φ₃ : ℂ)) • qZ)) * E₂ G * E₁ G +
          E₃ G * (E₂ G * ((Complex.I * (φ₂ : ℂ)) • qY)) * E₁ G +
          E₃ G * E₂ G * (E₁ G * ((Complex.I * (φ₁ : ℂ)) • qX)) :=
      funext hFirst
    rw [hFunEq]
    let A₁ := (Complex.I * (φ₁ : ℂ)) • qX
    let A₂ := (Complex.I * (φ₂ : ℂ)) • qY
    let A₃ := (Complex.I * (φ₃ : ℂ)) • qZ
    have hT3 := (((hE₃ 0).mul_const A₃).mul (hE₂ 0)).mul (hE₁ 0)
    have hT2 := ((hE₃ 0).mul ((hE₂ 0).mul_const A₂)).mul (hE₁ 0)
    have hT1 := ((hE₃ 0).mul (hE₂ 0)).mul ((hE₁ 0).mul_const A₁)
    refine ((hT3.add hT2).add hT1).congr_deriv ?_
    have h0₁ : E₁ 0 = 1 := by
      dsimp only [E₁]
      have hZ : (0 : ℝ) • ((Complex.I * (φ₁ : ℂ)) • qX) = 0 := by ext v; simp
      rw [hZ, NormedSpace.exp_zero]
    have h0₂ : E₂ 0 = 1 := by
      dsimp only [E₂]
      have hZ : (0 : ℝ) • ((Complex.I * (φ₂ : ℂ)) • qY) = 0 := by ext v; simp
      rw [hZ, NormedSpace.exp_zero]
    have h0₃ : E₃ 0 = 1 := by
      dsimp only [E₃]
      have hZ : (0 : ℝ) • ((Complex.I * (φ₃ : ℂ)) • qZ) = 0 := by ext v; simp
      rw [hZ, NormedSpace.exp_zero]
    simp only [Pi.mul_apply, h0₁, h0₂, h0₃, one_mul, mul_one]
    have hI3 : Complex.I ^ 3 = -Complex.I := by
      calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
        _ = (-1) * Complex.I := by rw [Complex.I_sq]
        _ = -Complex.I := by ring
    have hAlgMat :
        let M₁ := (Complex.I * (φ₁ : ℂ)) • pauliX
        let M₂ := (Complex.I * (φ₂ : ℂ)) • pauliY
        let M₃ := (Complex.I * (φ₃ : ℂ)) • pauliZ
        ((M₃ * M₃ + M₃ * M₂) + M₃ * M₁) +
          ((M₃ * M₂ + M₂ * M₂) + M₂ * M₁) +
          ((M₃ * M₁ + M₂ * M₁) + M₁ * M₁) =
        -(((φ₁ ^ 2 + φ₂ ^ 2 + φ₃ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) +
          (2 * Complex.I * ((φ₂ * φ₃ : ℝ) : ℂ)) • pauliX +
          (-2 * Complex.I * ((φ₁ * φ₃ : ℝ) : ℂ)) • pauliY +
          (2 * Complex.I * ((φ₁ * φ₂ : ℝ) : ℂ)) • pauliZ := by
      dsimp only
      simp only [smul_mul_assoc, mul_smul_comm, pauliX_sq, pauliY_sq, pauliZ_sq,
        pauliY_mul_pauliX, pauliZ_mul_pauliX, pauliZ_mul_pauliY, smul_smul]
      ext i j
      simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast
      ring_nf
      simp only [hI3, Complex.I_sq]
      ring
    have qubitOp_neg : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, qubitOp (-M) = -qubitOp M :=
      fun M => (matrixToEuclideanCLMStarAlgEquiv 2).map_neg M
    have hLift := congrArg qubitOp hAlgMat
    dsimp only [A₁, A₂, A₃, qX, qY, qZ]
    simpa only [add_mul, qubitOp_add, qubitOp_mul, qubitOp_smul, qubitOp_one, qubitOp_neg] using hLift
  refine ⟨hFlux, hFlat0.1, hDeriv2, fun {G} hPos2 hLt2 hLt3 => ?_⟩
  have hCov := su2_dressed_loop_gauge_covariance V_A V_B V_C pauliX pauliY pauliZ hVA hVB hVC G φ₁ φ₂ φ₃
  have hNeCore : su2CorePauliTriangle G φ₁ φ₂ φ₃ ≠ 1 := by
    intro hOne
    have hExp23 : su2Exp pauliZ (G * φ₃) * su2Exp pauliY (G * φ₂) = su2Exp pauliX (-(G * φ₁)) := by
      have hMul := congrArg (fun M => M * su2Exp pauliX (-(G * φ₁))) hOne
      dsimp only at hMul
      have hInv : su2Exp pauliX (G * φ₁) * su2Exp pauliX (-(G * φ₁)) = 1 := by
        unfold su2Exp
        have hC : Commute ((Complex.I * ((G * φ₁ : ℝ) : ℂ)) • pauliX)
            ((Complex.I * ((-(G * φ₁) : ℝ) : ℂ)) • pauliX) :=
          ((Commute.refl pauliX).smul_left _).smul_right _
        rw [← Matrix.exp_add_of_commute _ _ hC, ← add_smul]
        have hSc : Complex.I * ((G * φ₁ : ℝ) : ℂ) + Complex.I * ((-(G * φ₁) : ℝ) : ℂ) = 0 := by
          push_cast; ring
        rw [hSc, zero_smul, NormedSpace.exp_zero]
      calc su2Exp pauliZ (G * φ₃) * su2Exp pauliY (G * φ₂)
          = su2Exp pauliZ (G * φ₃) * su2Exp pauliY (G * φ₂) *
              (su2Exp pauliX (G * φ₁) * su2Exp pauliX (-(G * φ₁))) := by
            rw [hInv, Matrix.mul_one]
        _ = (su2Exp pauliZ (G * φ₃) * su2Exp pauliY (G * φ₂) * su2Exp pauliX (G * φ₁)) *
              su2Exp pauliX (-(G * φ₁)) := by simp only [Matrix.mul_assoc]
        _ = 1 * su2Exp pauliX (-(G * φ₁)) := hMul
        _ = su2Exp pauliX (-(G * φ₁)) := Matrix.one_mul _
    rw [su2_exp_formula pauliZ_sq, su2_exp_formula pauliY_sq, su2_exp_formula pauliX_sq] at hExp23
    have hTrEq := congrArg (fun M => (pauliY * M).trace) hExp23
    dsimp only at hTrEq
    have hLHS : (pauliY *
        (((Real.cos (G * φ₃) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
            (Complex.I * (Real.sin (G * φ₃) : ℂ)) • pauliZ) *
          ((Real.cos (G * φ₂) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
            (Complex.I * (Real.sin (G * φ₂) : ℂ)) • pauliY))).trace =
        2 * Complex.I * (Real.cos (G * φ₃) : ℂ) * (Real.sin (G * φ₂) : ℂ) := by
      simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
        pauliY_mul_pauliZ, pauliZ_mul_pauliY, pauliY_sq, pauliY_mul_pauliX,
        smul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
      have hTr1 : (1 : Matrix (Fin 2) (Fin 2) ℂ).trace = 2 := by simp [Matrix.trace_one]
      have hTrY : pauliY.trace = 0 := by simp [Matrix.trace, Fin.sum_univ_two, pauliY]
      have hTrZ : pauliZ.trace = 0 := by simp [Matrix.trace, Fin.sum_univ_two, pauliZ]
      have hTrX : pauliX.trace = 0 := by simp [Matrix.trace, Fin.sum_univ_two, pauliX]
      rw [hTr1, hTrY, hTrZ, hTrX]
      ring_nf
    have hRHS : (pauliY *
        ((Real.cos (-(G * φ₁)) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
          (Complex.I * (Real.sin (-(G * φ₁)) : ℂ)) • pauliX)).trace = 0 := by
      simp only [mul_add, mul_smul_comm, mul_one, pauliY_mul_pauliX, smul_smul,
        Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
      have hTrY : pauliY.trace = 0 := by simp [Matrix.trace, Fin.sum_univ_two, pauliY]
      have hTrZ : pauliZ.trace = 0 := by simp [Matrix.trace, Fin.sum_univ_two, pauliZ]
      rw [hTrY, hTrZ]
      ring
    rw [hLHS, hRHS] at hTrEq
    have hCos3Pos : 0 < Real.cos (G * φ₃) := by
      apply Real.cos_pos_of_mem_Ioo
      have hAbs := abs_lt.mp hLt3
      exact ⟨hAbs.1, hAbs.2⟩
    have hSin2Ne : Real.sin (G * φ₂) ≠ 0 := by
      rcases lt_or_gt_of_ne (abs_pos.mp hPos2) with hNeg | hPos
      · have hLow : -(Real.pi / 2) < G * φ₂ := (abs_lt.mp hLt2).1
        have hPi : -Real.pi < G * φ₂ := by linarith [Real.pi_pos]
        exact (Real.sin_neg_of_neg_of_neg_pi_lt hNeg hPi).ne
      · have hHigh : G * φ₂ < Real.pi / 2 := (abs_lt.mp hLt2).2
        have hPi : G * φ₂ < Real.pi := by linarith [Real.pi_pos]
        exact (Real.sin_pos_of_pos_of_lt_pi hPos hPi).ne'
    have hProdNe : (2 * Complex.I * (Real.cos (G * φ₃) : ℂ) * (Real.sin (G * φ₂) : ℂ)) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) ?_) ?_
      · exact Complex.ofReal_ne_zero.mpr hCos3Pos.ne'
      · exact Complex.ofReal_ne_zero.mpr hSin2Ne
    exact hProdNe hTrEq
  have hNeLoop : su2PauliTriangleLoop V_A V_B V_C G φ₁ φ₂ φ₃ ≠ 1 := by
    intro hOne
    apply hNeCore
    unfold su2PauliTriangleLoop at hOne
    unfold su2CorePauliTriangle
    rw [hCov.1] at hOne
    have hConj := congrArg (fun M => V_Aᴴ * M * V_A) hOne
    dsimp only at hConj
    calc su2CorePauliTriangle G φ₁ φ₂ φ₃
        = (V_Aᴴ * V_A) * su2CorePauliTriangle G φ₁ φ₂ φ₃ * (V_Aᴴ * V_A) := by
          rw [hVA.1, Matrix.one_mul, Matrix.mul_one]
      _ = V_Aᴴ * (V_A * su2CorePauliTriangle G φ₁ φ₂ φ₃ * V_Aᴴ) * V_A := by
          simp only [Matrix.mul_assoc]
      _ = V_Aᴴ * 1 * V_A := hConj
      _ = 1 := by rw [Matrix.mul_one, hVA.1]
  have hNormPos : 0 < ‖qubitOp (su2PauliTriangleLoop V_A V_B V_C G φ₁ φ₂ φ₃) - 1‖ := by
    refine lt_of_le_of_ne (norm_nonneg _) (fun hZero => ?_)
    have hSub0 : qubitOp (su2PauliTriangleLoop V_A V_B V_C G φ₁ φ₂ φ₃) - 1 = 0 :=
      norm_eq_zero.mp hZero.symm
    have hOp1 : qubitOp (su2PauliTriangleLoop V_A V_B V_C G φ₁ φ₂ φ₃) = 1 := sub_eq_zero.mp hSub0
    apply hNeLoop
    apply qubitOp_injective
    rwa [qubitOp_one]
  exact ⟨hNeLoop, hNormPos⟩

/-- Concrete `P_QRF_6` falsification witness (`φ₁ = 4/5, φ₂ = 3/5, φ₃ = -7/5`, `φ₁ + φ₂ + φ₃ = 0`):
for `G = 1 / 20`, `G = 1 / 5`, and `G = 1 / 2`, the dressed `(σ_x, σ_y, σ_z)` triangle loop
never glues (`U_loop ≠ 1` and `0 < ‖qubitOp U_loop - 1‖`) despite exact scalar flux cancellation. -/
theorem pqrf6_concrete_balanced_flux_defeat
    (V_A V_B V_C : Matrix (Fin 2) (Fin 2) ℂ)
    (hVA : IsUnitary V_A) (hVB : IsUnitary V_B) (hVC : IsUnitary V_C) :
    (4 / 5 : ℝ) + (3 / 5 : ℝ) + (-7 / 5 : ℝ) = 0 ∧
    (su2PauliTriangleLoop V_A V_B V_C (1 / 20) (4 / 5) (3 / 5) (-7 / 5) ≠ 1 ∧
      0 < ‖qubitOp (su2PauliTriangleLoop V_A V_B V_C (1 / 20) (4 / 5) (3 / 5) (-7 / 5)) - 1‖) ∧
    (su2PauliTriangleLoop V_A V_B V_C (1 / 2) (4 / 5) (3 / 5) (-7 / 5) ≠ 1 ∧
      0 < ‖qubitOp (su2PauliTriangleLoop V_A V_B V_C (1 / 2) (4 / 5) (3 / 5) (-7 / 5)) - 1‖) := by
  have hSum : (4 / 5 : ℝ) + (3 / 5 : ℝ) + (-7 / 5 : ℝ) = 0 := by norm_num
  have hObs := pauli_triangle_zero_flux_nonabelian_obstruction V_A V_B V_C hVA hVB hVC hSum
  have hPi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  refine ⟨hSum, ?_, ?_⟩
  · refine hObs.loopNontrivialInPrincipalWindow ?_ ?_ ?_
    · norm_num
    · rw [abs_of_pos (by norm_num)]; linarith
    · rw [abs_of_neg (by norm_num)]; linarith
  · refine hObs.loopNontrivialInPrincipalWindow ?_ ?_ ?_
    · norm_num
    · rw [abs_of_pos (by norm_num)]; linarith
    · rw [abs_of_neg (by norm_num)]; linarith

/-! ## Section 4: `MotherSystem` Fold & Non-Overclaim `ParamIndep` Boundaries -/

set_option genSizeOfSpec false in
/-- Configuration for the non-Abelian $SU(2)$ QRF `MotherSystem` pairing gravitational coupling
`G ≥ 0`, observer-clock data, and CLPW crossed-product data. -/
structure NonAbelianSU2QRFConfig where
  G : ℝ
  hG : 0 ≤ G
  alg : ObserverClockAlgebra (Fin 2)
  crossedData : CrossedProductStateData
  cShift : ℝ

set_option genSizeOfSpec false in
/-- Triangle $SU(2)$ edge-dressing state comparing aligned commuting axes (`useNonAbelianAxes = false`,
all `σ_z`) against non-Abelian `(σ_x, σ_y, σ_z)` axes (`useNonAbelianAxes = true`). -/
structure SU2EdgeTriple where
  useNonAbelianAxes : Bool
  φ₁ : ℝ
  φ₂ : ℝ
  φ₃ : ℝ

def su2EdgeScalarFlux (s : SU2EdgeTriple) : ℝ :=
  s.φ₁ + s.φ₂ + s.φ₃

def su2EdgeLoopUnitary (G : ℝ) (s : SU2EdgeTriple) : Matrix (Fin 2) (Fin 2) ℂ :=
  if s.useNonAbelianAxes then su2CorePauliTriangle G s.φ₁ s.φ₂ s.φ₃
  else su2CoreTriangleLoop pauliZ pauliZ pauliZ G s.φ₁ s.φ₂ s.φ₃

def su2EdgeGlues (G : ℝ) (s : SU2EdgeTriple) : Prop :=
  su2EdgeLoopUnitary G s = 1

/-- Folded `CFP9AnalyticFrontiers.UnifiedMotherLaw.MotherSystem` projecting `(ρ, edgeTriple)` onto
`(vonNeumannEnt ρ, su2EdgeScalarFlux edgeTriple)` — the Abelianized scalar flux summary. -/
def nonAbelianQRFMotherSystem (cfg : NonAbelianSU2QRFConfig) : MotherSystem where
  State := DensityState (Fin 2) × SU2EdgeTriple
  Summary := ℝ × ℝ
  Anchor := ℝ
  proj s := (vonNeumannEnt s.1, su2EdgeScalarFlux s.2)
  microStep s₁ s₂ :=
    (∃ p : ℝ,
      s₂.1 = (unitaryKrausChannel
        (modularDressingUnitary (SpectralWitness.ofHermitian cfg.alg.hH_mod) p)
        (modularDressingUnitary_isUnitary (SpectralWitness.ofHermitian cfg.alg.hH_mod) p).1).applyDensity s₁.1) ∧
    su2EdgeScalarFlux s₁.2 = su2EdgeScalarFlux s₂.2
  macroStep q₁ q₂ := q₁ = q₂
  live s := 0 ≤ vonNeumannEnt s.1 ∧ su2EdgeGlues cfg.G s.2
  forward_sound := by
    intro s₁ s₂ ⟨⟨p, hp⟩, hFlux⟩
    ext
    · rw [hp]
      exact (vonNeumannEnt_unitary_invariant _
        (modularDressingUnitary_isUnitary (SpectralWitness.ofHermitian cfg.alg.hH_mod) p) s₁.1).symm
    · exact hFlux
  backward_lift := by
    intro s₁ q' hEq
    let w := SpectralWitness.ofHermitian cfg.alg.hH_mod
    let U := modularDressingUnitary w 0
    let hU := modularDressingUnitary_isUnitary w 0
    refine ⟨((unitaryKrausChannel U hU.1).applyDensity s₁.1, s₁.2), ⟨⟨0, rfl⟩, rfl⟩, ?_⟩
    rw [← hEq]
    ext
    · exact vonNeumannEnt_unitary_invariant U hU s₁.1
    · rfl
  deltaInvariant s₁ s₂ c :=
    typeIIRenormalizedEntropy c s₂.1 cfg.alg.clockTerm -
      typeIIRenormalizedEntropy c s₁.1 cfg.alg.clockTerm
  anchor_invariant s₁ s₂ c₁ c₂ :=
    typeIIRenormalizedEntropy_diff_invariant c₁ c₂ s₁.1 s₂.1 cfg.alg.clockTerm cfg.alg.clockTerm
  anchorLaw _ c := CrossedProductDynamicsLaw cfg.crossedData c
  anchor_law_indep _ c₁ c₂ h := crossed_product_law_paramIndep cfg.crossedData c₁ c₂ h

set_option genSizeOfSpec false in
/-- Named `Prop`-valued summary for `nonabelian_qrf_mother_system_fiber_split` (Gate 3b). -/
structure NonAbelianQRFMotherSummary (cfg : NonAbelianSU2QRFConfig) : Prop where
  motherHolds : MotherLawProperties (nonAbelianQRFMotherSystem cfg)
  abelianizedScalarFiberSplit :
    0 < cfg.G →
    FiberSplit (nonAbelianQRFMotherSystem cfg).proj (nonAbelianQRFMotherSystem cfg).live
  scalarFluxCertRefuted :
    0 < cfg.G →
    ∀ cert : (DensityState (Fin 2) × SU2EdgeTriple) → Prop,
      Closed (FiberRel (nonAbelianQRFMotherSystem cfg).proj) cert →
      ¬ ((∀ s, (nonAbelianQRFMotherSystem cfg).live s → cert s) ∧
         (∀ s, cert s → (nonAbelianQRFMotherSystem cfg).live s))
  anchorNonEntails :
    ∀ c₀ : ℝ, ¬ (∀ s c, (nonAbelianQRFMotherSystem cfg).anchorLaw s c → c = c₀)

/-- **`MotherSystem` Non-Abelian Abelianization `FiberSplit` (`nonabelian_qrf_mother_system_fiber_split`):**
For every `cfg` with `0 < cfg.G`, `nonAbelianQRFMotherSystem cfg` satisfies all 5 `MotherLawProperties`
laws, exhibits a concrete `FiberSplit` at zero net scalar flux (`φ₁ = π/(4G), φ₂ = π/(4G), φ₃ = -π/(2G)`,
where aligned `σ_z` glues to `1` while non-Abelian `(σ_x, σ_y, σ_z)` has `tr(U_loop) = 1 ≠ 2`), and
refutes every scalar-flux-closed gluing certificate via `mother_fiber_split_refutes_global_cert`. -/
theorem nonabelian_qrf_mother_system_fiber_split (cfg : NonAbelianSU2QRFConfig) :
    NonAbelianQRFMotherSummary cfg := by
  have hSplitOfG : 0 < cfg.G →
      FiberSplit (nonAbelianQRFMotherSystem cfg).proj (nonAbelianQRFMotherSystem cfg).live := by
    intro hGPos
    let φ₁ := (Real.pi / 4) / cfg.G
    let φ₂ := (Real.pi / 4) / cfg.G
    let φ₃ := -(Real.pi / 2) / cfg.G
    let sFlat : DensityState (Fin 2) × SU2EdgeTriple :=
      (DensityState.maxMixed (Fin 2), ⟨false, φ₁, φ₂, φ₃⟩)
    let sCurved : DensityState (Fin 2) × SU2EdgeTriple :=
      (DensityState.maxMixed (Fin 2), ⟨true, φ₁, φ₂, φ₃⟩)
    have hFluxZero : φ₁ + φ₂ + φ₃ = 0 := by
      dsimp only [φ₁, φ₂, φ₃]
      have hGNe : cfg.G ≠ 0 := hGPos.ne'
      field_simp [hGNe]
      ring
    have hProjEq : (nonAbelianQRFMotherSystem cfg).proj sFlat =
        (nonAbelianQRFMotherSystem cfg).proj sCurved := rfl
    have hFlatLive : (nonAbelianQRFMotherSystem cfg).live sFlat := by
      refine ⟨vonNeumannEnt_nonneg _, ?_⟩
      change su2EdgeLoopUnitary cfg.G ⟨false, φ₁, φ₂, φ₃⟩ = 1
      unfold su2EdgeLoopUnitary
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hRec := (su2_dressed_loop_flat_recovery 1 1 1 pauliZ pauliZ pauliZ
        isUnitary_one isUnitary_one isUnitary_one cfg.G φ₁ φ₂ φ₃).2 rfl rfl hFluxZero
      have hCov := (su2_dressed_loop_gauge_covariance 1 1 1 pauliZ pauliZ pauliZ
        isUnitary_one isUnitary_one isUnitary_one cfg.G φ₁ φ₂ φ₃).1
      simpa [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one] using hCov.symm.trans hRec.1
    have hCurvedNotLive : ¬ (nonAbelianQRFMotherSystem cfg).live sCurved := by
      rintro ⟨_, hGlue⟩
      change su2EdgeLoopUnitary cfg.G ⟨true, φ₁, φ₂, φ₃⟩ = 1 at hGlue
      unfold su2EdgeLoopUnitary at hGlue
      simp only [↓reduceIte] at hGlue
      have hTr := congrArg Matrix.trace hGlue
      rw [su2CorePauliTriangle_expansion] at hTr
      have hA1 : cfg.G * φ₁ = Real.pi / 4 := by
        dsimp only [φ₁]; field_simp [hGPos.ne']
      have hA3 : cfg.G * φ₃ = -(Real.pi / 2) := by
        dsimp only [φ₃]; field_simp [hGPos.ne']
      rw [hA1, hA3] at hTr
      simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul] at hTr
      have hTr1 : (1 : Matrix (Fin 2) (Fin 2) ℂ).trace = (2 : ℂ) := by
        simp [Matrix.trace_one]
      have hTrX : pauliX.trace = 0 := by simp [Matrix.trace, Fin.sum_univ_two, pauliX]
      have hTrY : pauliY.trace = 0 := by simp [Matrix.trace, Fin.sum_univ_two, pauliY]
      have hTrZ : pauliZ.trace = 0 := by simp [Matrix.trace, Fin.sum_univ_two, pauliZ]
      rw [hTr1, hTrX, hTrY, hTrZ] at hTr
      simp only [mul_zero, add_zero, Real.cos_neg, Real.sin_neg,
        Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi_div_four, Real.sin_pi_div_four] at hTr
      have hSq2 : (Real.sqrt 2 / 2 : ℂ) * (Real.sqrt 2 / 2 : ℂ) = (1 / 2 : ℂ) := by
        have hR : ((Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) : ℝ) = 1 / 2 := by
          have h := Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
          linarith
        have hC := congrArg (fun r : ℝ => (r : ℂ)) hR
        simpa [Complex.ofReal_mul, Complex.ofReal_div] using hC
      norm_num at hTr
      rw [hSq2] at hTr
      norm_num at hTr
    exact ⟨sFlat, sCurved, hProjEq, hFlatLive, hCurvedNotLive⟩
  refine
    { motherHolds := motherLawProperties_holds (nonAbelianQRFMotherSystem cfg)
      abelianizedScalarFiberSplit := hSplitOfG
      scalarFluxCertRefuted := fun hGPos cert hClosed =>
        mother_fiber_split_refutes_global_cert (nonAbelianQRFMotherSystem cfg) (hSplitOfG hGPos)
          cert hClosed
      anchorNonEntails := fun c₀ =>
        (mother_anchor_non_entails_target (nonAbelianQRFMotherSystem cfg)
          (s₀ := (DensityState.maxMixed (Fin 2), ⟨false, 0, 0, 0⟩)) (a₀ := cfg.cShift)
          (crossed_product_law_holds cfg.crossedData cfg.cShift)
          (fun c : ℝ => c = c₀) (a₁ := c₀ + 1)
          (fun h => one_ne_zero
            ((add_sub_cancel_left c₀ 1).symm.trans ((congrArg (· - c₀) h).trans (sub_self c₀))))).2 }

def canonicalNonAbelianSU2QRFConfig : NonAbelianSU2QRFConfig where
  G := 1
  hG := zero_le_one
  alg := canonicalObserverClockAlgebra
  crossedData := canonicalCrossedProductData
  cShift := 0

def NonAbelianSU2Law (cfg : NonAbelianSU2QRFConfig) : Prop :=
  NonAbelianCoreBundle ∧ NonAbelianQRFMotherSummary cfg

theorem nonAbelianSU2Law_holds (cfg : NonAbelianSU2QRFConfig) : NonAbelianSU2Law cfg :=
  ⟨nonAbelianCoreBundle_holds, nonabelian_qrf_mother_system_fiber_split cfg⟩

theorem nonAbelianSU2Law_inhabited : NonAbelianSU2Law canonicalNonAbelianSU2QRFConfig :=
  nonAbelianSU2Law_holds canonicalNonAbelianSU2QRFConfig

section NonAbelianOpenFrontierLocks

set_option genSizeOfSpec false in
structure NonAbelianQRFContinuumSpec where
  coupling : ℝ
  continuumLimitExists : Prop

def unprovedNonAbelianContinuumQFT : NonAbelianQRFContinuumSpec where
  coupling := 1
  continuumLimitExists := False

def NonAbelianLawWith4DContinuum (cfg : NonAbelianSU2QRFConfig)
    (_ : NonAbelianQRFContinuumSpec) : Prop :=
  NonAbelianSU2Law cfg

def NonAbelianContinuumCertified (spec : NonAbelianQRFContinuumSpec) : Prop :=
  spec.continuumLimitExists

/-- **Wall 1 Non-Overclaim (`nonabelian_qrf_cannot_entail_4d_continuum_qft`):** -/
theorem nonabelian_qrf_cannot_entail_4d_continuum_qft
    (spec : NonAbelianQRFContinuumSpec) :
    ParamIndep NonAbelianLawWith4DContinuum ∧
    ¬ ∀ cfg s, NonAbelianLawWith4DContinuum cfg s → NonAbelianContinuumCertified s := by
  have hInd : ParamIndep NonAbelianLawWith4DContinuum := fun _ _ _ h => h
  have hWit : NonAbelianLawWith4DContinuum canonicalNonAbelianSU2QRFConfig spec :=
    nonAbelianSU2Law_inhabited
  have hFail : ¬ NonAbelianContinuumCertified unprovedNonAbelianContinuumQFT := id
  exact ⟨hInd, hInd.cannot_entail
    (d := canonicalNonAbelianSU2QRFConfig) (v := spec) (v₀ := unprovedNonAbelianContinuumQFT)
    hWit hFail⟩

set_option genSizeOfSpec false in
structure NonAbelianStrongQGSpec where
  nonperturbativeScale : ℝ
  strongQGCertified : Prop

def unprovedNonAbelianStrongQG : NonAbelianStrongQGSpec where
  nonperturbativeScale := 1
  strongQGCertified := False

def NonAbelianLawWithStrongQG (cfg : NonAbelianSU2QRFConfig)
    (_ : NonAbelianStrongQGSpec) : Prop :=
  NonAbelianSU2Law cfg

def NonAbelianStrongQGCertified (spec : NonAbelianStrongQGSpec) : Prop :=
  spec.strongQGCertified

/-- **Strong Wall 2 Non-Overclaim (`nonabelian_qrf_cannot_entail_nonperturbative_strong_qg`):** -/
theorem nonabelian_qrf_cannot_entail_nonperturbative_strong_qg
    (spec : NonAbelianStrongQGSpec) :
    ParamIndep NonAbelianLawWithStrongQG ∧
    ¬ ∀ cfg s, NonAbelianLawWithStrongQG cfg s → NonAbelianStrongQGCertified s := by
  have hInd : ParamIndep NonAbelianLawWithStrongQG := fun _ _ _ h => h
  have hWit : NonAbelianLawWithStrongQG canonicalNonAbelianSU2QRFConfig spec :=
    nonAbelianSU2Law_inhabited
  have hFail : ¬ NonAbelianStrongQGCertified unprovedNonAbelianStrongQG := id
  exact ⟨hInd, hInd.cannot_entail
    (d := canonicalNonAbelianSU2QRFConfig) (v := spec) (v₀ := unprovedNonAbelianStrongQG)
    hWit hFail⟩

def nonAbelianPrefixAgree (N : ℕ) (a b : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, n ≤ N → a n = b n

def nonAbelianBoundedForever (seq : ℕ → ℝ) (tol : ℝ) : Prop :=
  ∀ n : ℕ, seq n ≤ tol

/-- **Boundary 1 (`验 ⊭` — `nonabelian_qrf_finite_window_cannot_certify_global_gluing`):** -/
theorem nonabelian_qrf_finite_window_cannot_certify_global_gluing (N : ℕ) (tol : ℝ)
    (cert : (ℕ → ℝ) → Prop) (hClosed : Closed (nonAbelianPrefixAgree N) cert) :
    ¬ ((∀ s, nonAbelianBoundedForever s tol → cert s) ∧
       (∀ s, cert s → nonAbelianBoundedForever s tol)) := by
  let a : ℕ → ℝ := fun _ => tol
  let b : ℕ → ℝ := fun n => if n ≤ N then tol else tol + 1
  have hAgree : nonAbelianPrefixAgree N a b := fun n hn => by
    change tol = if n ≤ N then tol else tol + 1
    rw [if_pos hn]
  have hYes : nonAbelianBoundedForever a tol := fun _ => le_rfl
  have hNo : ¬ nonAbelianBoundedForever b tol := by
    intro hAll
    have hBad := hAll (N + 1)
    change (if N + 1 ≤ N then tol else tol + 1) ≤ tol at hBad
    rw [if_neg (Nat.not_succ_le_self N)] at hBad
    linarith
  exact (agree_refutes_exact_classifier hAgree hYes hNo cert hClosed).2.2

def nonAbelianBoundaryWitness {Pos F : Type} (p : Pos) (f : F) :
    OperationalSpace.MetaethicalFirewallWitness Pos F NonAbelianSU2QRFConfig where
  Law := NonAbelianSU2Law
  d := canonicalNonAbelianSU2QRFConfig
  holds := nonAbelianSU2Law_inhabited
  p := p
  f := f
  adverseEval := fun _ t _ => t ≠ 0
  notUnrestricted := fun hall => hall (p, 0, f) rfl

/-- **Boundary 2 (`独 ⊭` — `nonabelian_qrf_evaluative_non_entails`):** -/
theorem nonabelian_qrf_evaluative_non_entails {Pos F : Type} (p : Pos) (f : F)
    {Eval : Type} (target : Eval → Prop) (v v₀ : Eval) (hFail : ¬ target v₀) :
    let w := nonAbelianBoundaryWitness p f
    ¬ (∀ cfg' (sig : Pos → Nat → F → Prop), w.Law cfg' → Becoming.Unrestricted sig) ∧
    (ParamIndep (fun (cfg : NonAbelianSU2QRFConfig) (_ : Eval) => NonAbelianSU2Law cfg) ∧
      ¬ ∀ cfg e, NonAbelianSU2Law cfg → target e) := by
  have hUniv := OperationalSpace.metaethical_firewall_universal (nonAbelianBoundaryWitness p f)
  let indLaw : NonAbelianSU2QRFConfig → Eval → Prop := fun cfg _ => NonAbelianSU2Law cfg
  have hInd : ParamIndep indLaw := fun _ _ _ h => h
  have hWit : indLaw canonicalNonAbelianSU2QRFConfig v := nonAbelianSU2Law_inhabited
  exact ⟨hUniv.1, hInd, hInd.cannot_entail
    (d := canonicalNonAbelianSU2QRFConfig) (v := v) (v₀ := v₀) hWit hFail⟩

end NonAbelianOpenFrontierLocks

end

end MultiObserverQRFGluing
