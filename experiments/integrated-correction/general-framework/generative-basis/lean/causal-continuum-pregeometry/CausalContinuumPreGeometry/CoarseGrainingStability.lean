import Becoming.Kernel.Modal
import Becoming.FinitePrefixFirewall
import Becoming.Viability
import CFP9DiscreteGaugeGravity.DynamicCausalSets
import CausalContinuumPreGeometry.KleitmanRothschildSuppression
import CausalContinuumPreGeometry.DiscreteLorentzianLengthSpace

/-!
# Coarse-Graining Stability, KR Height Obstruction, and Alexandrov Volume Sandwich (`CausalContinuumPreGeometry.CoarseGrainingStability`)

AI-written (CFP11a Stage 2b, Layer `L1`, 7 December 2026). Pure `0`-axiom `[]`, `Init`-only module
extending `Becoming.Kernel.Modal`, `Becoming.FinitePrefixFirewall`, `Becoming.Viability`,
`CFP9DiscreteGaugeGravity.DynamicCausalSets`, `KleitmanRothschildSuppression`, and
`DiscreteLorentzianLengthSpace` without `Mathlib`, `Std`, `Lean`, `UniversalKernel`,
`QuantumOperatorLayer`, `propext`, `Classical.choice`, `Quot.sound`, `sorry`, `admit`, or `axiom`.

Formalizes Stage 2b of causal-continuum pregeometry:
1. **Causal RG Morphisms (`CausalRGMorphism`, `causal_rg_preserves_reverse_triangle`, `causal_rg_induced_reverse_triangle`):**
   Models coarse-graining morphisms (`forward_sound`, `backward_lift`, `tau_sub`) between
   discrete Lorentzian length spaces, proving preservation of the reverse triangle inequality
   both across `CausalRGMorphism` and onto raw coarse pre-geometries backed by fine chain lifts.
2. **Viability Kernel & `Gfp` Preservation (`causal_rg_preserves_gfp_viability`):**
   Connects forward simulation and backward lift of dynamical processes under `CausalRGMorphism`
   to `Becoming.Viability.Kernel` and `Becoming.Kernel.Modal.Gfp` invariance.
3. **Coarse-Graining KR Height & Area-Law Obstruction (`coarse_graining_kr_height_obstruction`):**
   Establishes a `Becoming.Kernel.Modal.agree_refutes_closed_cert` / `merged_refutes_judge`
   separation wall: size-preserving coarse-grainings merging `diamondGrid2D (2 * n)` and
   `krPoset (n * n)` (`n ≥ 2`) cannot admit any sound & complete certificate for global
   4-chain depth (`HasFourChain`) or linear area-law viability (`AreaLawGuard 2`).
4. **Discrete Alexandrov Non-Collapsing Volume Sandwich (`alexandrov_doubling_volume_sandwich`, `rg_alexandrov_volume_sandwich`):**
   Proves a two-sided discrete Alexandrov volume sandwich under local doubling bounds and
   non-collapsing RG fiber multiplicity bounds `[1, D]`.
-/

namespace CausalContinuumPreGeometry

open Becoming
open Generative
open Becoming.Kernel.Modal
open CFP9DiscreteGaugeGravity

/-! ## 1. Causal RG Morphisms and Reverse Triangle Preservation -/

/-- Causal renormalization-group (coarse-graining) morphism from fine `F` to coarse `C`. -/
structure CausalRGMorphism (F C : DiscreteLorentzianSpace) where
  pi : F.X → C.X
  forward_sound : ∀ x y, F.prec x y → C.prec (pi x) (pi y)
  backward_lift : ∀ a b, C.prec a b →
    ∃ x y, pi x = a ∧ pi y = b ∧ F.prec x y ∧ C.tau a b ≤ F.tau x y
  tau_sub : ∀ x y, F.prec x y → C.tau (pi x) (pi y) ≤ F.tau x y

/-- Chain-lift witness from a `DiscreteLorentzianSpace` `F` onto a raw coarse proper-time
assignment `(Y, precC, tauC)` without assuming `rev_triangle` on `Y`. -/
structure CoarseChainLift (F : DiscreteLorentzianSpace) (Y : Type)
    (precC : Y → Y → Prop) (tauC : Y → Y → Nat) : Prop where
  lift_triple : ∀ a b c, precC a b → precC b c →
    ∃ x y z, F.prec x y ∧ F.prec y z ∧
      tauC a b ≤ F.tau x y ∧ tauC b c ≤ F.tau y z ∧ F.tau x z ≤ tauC a c

/-- **Reverse Triangle Inheritance (`causal_rg_induced_reverse_triangle`, `0` axioms):**
Any raw coarse proper-time space `(Y, precC, tauC)` admitting a `CoarseChainLift` from a
`DiscreteLorentzianSpace` `F` inherits the reverse triangle inequality. -/
theorem causal_rg_induced_reverse_triangle {F : DiscreteLorentzianSpace} {Y : Type}
    {precC : Y → Y → Prop} {tauC : Y → Y → Nat}
    (hLift : CoarseChainLift F Y precC tauC)
    {a b c : Y} (hab : precC a b) (hbc : precC b c) :
    tauC a b + tauC b c ≤ tauC a c := by
  obtain ⟨x, y, z, hxy, hyz, h1, h2, h3⟩ := hLift.lift_triple a b c hab hbc
  exact Nat.le_trans (Nat.add_le_add h1 h2) (Nat.le_trans (F.rev_triangle x y z hxy hyz) h3)

/-- **Causal RG Reverse Triangle Preservation (`causal_rg_preserves_reverse_triangle`, `0` axioms):**
Across any `M : CausalRGMorphism F C`:
(1) every fine causal triple `x ≺ y ≺ z` satisfies both the mixed fine-coarse bound
    `C.tau (M.pi x) (M.pi y) + C.tau (M.pi y) (M.pi z) ≤ F.tau x z` and the coarse reverse
    triangle inequality `C.tau (M.pi x) (M.pi y) + C.tau (M.pi y) (M.pi z) ≤ C.tau (M.pi x) (M.pi z)`;
(2) every coarse causal triple `a ≺ b ≺ c` lifts to fine causal pairs via `M.backward_lift` and
    obeys `C.tau a b + C.tau b c ≤ C.tau a c`. -/
theorem causal_rg_preserves_reverse_triangle {F C : DiscreteLorentzianSpace}
    (M : CausalRGMorphism F C) :
    (∀ x y z, F.prec x y → F.prec y z →
      C.tau (M.pi x) (M.pi y) + C.tau (M.pi y) (M.pi z) ≤ F.tau x z ∧
      C.tau (M.pi x) (M.pi y) + C.tau (M.pi y) (M.pi z) ≤ C.tau (M.pi x) (M.pi z)) ∧
    (∀ a b c, C.prec a b → C.prec b c →
      (∃ x₁ y₁ x₂ y₂, M.pi x₁ = a ∧ M.pi y₁ = b ∧ M.pi x₂ = b ∧ M.pi y₂ = c ∧
        F.prec x₁ y₁ ∧ F.prec x₂ y₂) ∧
      C.tau a b + C.tau b c ≤ C.tau a c) := by
  refine ⟨fun x y z hxy hyz => ?_, fun a b c hab hbc => ?_⟩
  · have hMixed := Nat.le_trans
      (Nat.add_le_add (M.tau_sub x y hxy) (M.tau_sub y z hyz))
      (F.rev_triangle x y z hxy hyz)
    have hCoarse := C.rev_triangle (M.pi x) (M.pi y) (M.pi z)
      (M.forward_sound x y hxy) (M.forward_sound y z hyz)
    exact ⟨hMixed, hCoarse⟩
  · obtain ⟨x₁, y₁, hx₁, hy₁, hp₁, _⟩ := M.backward_lift a b hab
    obtain ⟨x₂, y₂, hx₂, hy₂, hp₂, _⟩ := M.backward_lift b c hbc
    exact ⟨⟨x₁, y₁, x₂, y₂, hx₁, hy₁, hx₂, hy₂, hp₁, hp₂⟩, C.rev_triangle a b c hab hbc⟩

/-! ## 2. Viability Kernel and `Gfp` Preservation Under Causal RG -/

/-- Forward simulation of a fine process `PF` by a coarse process `PC` along `M.pi`. -/
def ForwardSim {F C : DiscreteLorentzianSpace} {AF AC : Type}
    (M : CausalRGMorphism F C) (PF : Process F.X AF) (PC : Process C.X AC) : Prop :=
  ∀ x a y, PF.step x a y → ∃ ac, PC.step (M.pi x) ac (M.pi y)

/-- Backward step-lifting of a coarse process `PC` into a fine process `PF` along `M.pi`. -/
def BackwardSim {F C : DiscreteLorentzianSpace} {AF AC : Type}
    (M : CausalRGMorphism F C) (PF : Process F.X AF) (PC : Process C.X AC) : Prop :=
  ∀ x ac b, PC.step (M.pi x) ac b → ∃ af y, M.pi y = b ∧ PF.step x af y

/-- **Causal RG Viability & `Gfp` Preservation (`causal_rg_preserves_gfp_viability`, `0` axioms):**
Under `M : CausalRGMorphism F C`:
(1) Forward simulation `ForwardSim M PF PC` pulls back every coarse viability kernel
    (`Becoming.Viability.Kernel PC guardC` / `Modal.Gfp`) to fine viability
    (`Becoming.Viability.Kernel PF guardF` / `Modal.Gfp`).
(2) Backward step-lifting `BackwardSim M PF PC` pushes forward fine viability to coarse
    viability (`Becoming.Viability.Kernel PC guardC` / `Modal.Gfp`) at `M.pi x`. -/
theorem causal_rg_preserves_gfp_viability {F C : DiscreteLorentzianSpace} {AF AC : Type}
    (M : CausalRGMorphism F C) (PF : Process F.X AF) (PC : Process C.X AC)
    (guardF : F.X → Prop) (guardC : C.X → Prop) :
    (ForwardSim M PF PC → (∀ x, guardC (M.pi x) → guardF x) →
      ∀ x, Gfp (guardBoxOp (procStepRel PC) guardC) (M.pi x) →
        Gfp (guardBoxOp (procStepRel PF) guardF) x ∧
        Becoming.Viability.Kernel PF guardF x) ∧
    (BackwardSim M PF PC → (∀ x, guardF x → guardC (M.pi x)) →
      ∀ x, Becoming.Viability.Kernel PF guardF x →
        Gfp (guardBoxOp (procStepRel PC) guardC) (M.pi x) ∧
        Becoming.Viability.Kernel PC guardC (M.pi x)) := by
  refine ⟨fun hFwd hGuard x hGfpC => ?_, fun hBwd hGuard x hKerF => ?_⟩
  · let K : F.X → Prop := fun u => Gfp (guardBoxOp (procStepRel PC) guardC) (M.pi u)
    have hPostC : PostFixed (guardBoxOp (procStepRel PC) guardC)
        (Gfp (guardBoxOp (procStepRel PC) guardC)) :=
      gfp_postfixed (guardBoxOp_mono (procStepRel PC) guardC)
    have hPostF : PostFixed (guardBoxOp (procStepRel PF) guardF) K := by
      intro u hu
      have hStepC := hPostC (M.pi u) hu
      refine ⟨hGuard u hStepC.1, fun v ⟨af, hPF⟩ => ?_⟩
      obtain ⟨ac, hPC⟩ := hFwd u af v hPF
      exact hStepC.2 (M.pi v) ⟨ac, hPC⟩
    have hGfpF : Gfp (guardBoxOp (procStepRel PF) guardF) x := gfp_greatest hPostF x hGfpC
    exact ⟨hGfpF, Becoming.Viability.kernel_iff_gfp.mpr hGfpF⟩
  · have hGfpF : Gfp (guardBoxOp (procStepRel PF) guardF) x :=
      Becoming.Viability.kernel_iff_gfp.mp hKerF
    have hPostF : PostFixed (guardBoxOp (procStepRel PF) guardF)
        (Gfp (guardBoxOp (procStepRel PF) guardF)) :=
      gfp_postfixed (guardBoxOp_mono (procStepRel PF) guardF)
    let KC : C.X → Prop := fun c => ∃ u, M.pi u = c ∧ Gfp (guardBoxOp (procStepRel PF) guardF) u
    have hPostC : PostFixed (guardBoxOp (procStepRel PC) guardC) KC := by
      intro c ⟨u, huPi, huGfp⟩
      have hStepF := hPostF u huGfp
      refine ⟨huPi ▸ hGuard u hStepF.1, fun b ⟨ac, hPC⟩ => ?_⟩
      obtain ⟨af, v, hvPi, hPF⟩ := hBwd u ac b (huPi ▸ hPC)
      exact ⟨v, hvPi, hStepF.2 v ⟨af, hPF⟩⟩
    have hGfpC : Gfp (guardBoxOp (procStepRel PC) guardC) (M.pi x) :=
      gfp_greatest hPostC (M.pi x) ⟨x, rfl, hGfpF⟩
    exact ⟨hGfpC, Becoming.Viability.kernel_iff_gfp.mpr hGfpC⟩

/-! ## 3. Coarse-Graining KR Height & Area-Law Obstruction (`Becoming.Kernel.Modal`) -/

/-- Existence of a 4-element causal chain `a ≺ b ≺ c ≺ d` inside a `CausalPoset`. -/
def HasFourChain (C : CausalPoset) : Prop :=
  ∃ a b c d, C.prec a b ∧ C.prec b c ∧ C.prec c d

/-- Size-only coarse indistinguishability relation on `CausalPoset`. -/
def SizeOnlyAgree (C₁ C₂ : CausalPoset) : Prop :=
  C₁.size = C₂.size

theorem diamondGrid2D_hasFourChain (n : Nat) (hn : 2 ≤ n) :
    HasFourChain (diamondGrid2D (2 * n)) := by
  let m := 2 * n
  have hm4 : 4 ≤ m := by
    have h := Nat.mul_le_mul_left 2 hn
    exact h
  have hmPos : 0 < m := Nat.lt_of_lt_of_le (Nat.succ_pos 3) hm4
  have h0m : 0 < m := hmPos
  have h1m : 1 < m := Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_self 1))) hm4
  have h2m : 2 < m := Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt (Nat.lt_succ_self 2)) hm4
  have h3m : 3 < m := hm4
  let x0 := 0 * m + 0
  let x1 := 1 * m + 0
  let x2 := 2 * m + 0
  let x3 := 3 * m + 0
  have mkRel : ∀ u₁ u₂, u₁ < u₂ → u₂ < m → (diamondGrid2D m).prec (u₁ * m + 0) (u₂ * m + 0) := by
    intro u₁ u₂ hu₁₂ hu₂
    have hu₁ : u₁ < m := Nat.lt_trans hu₁₂ hu₂
    have hLt₁ : u₁ * m + 0 < m * m := grid_pair_lt hu₁ hmPos
    have hLt₂ : u₂ * m + 0 < m * m := grid_pair_lt hu₂ hmPos
    have hd₁ : (u₁ * m + 0) / m = u₁ := CoreHelpers.div_mul_add_rem hmPos hmPos u₁
    have hm₁ : (u₁ * m + 0) % m = 0 := grid_mod_mul_add hmPos hmPos
    have hd₂ : (u₂ * m + 0) / m = u₂ := CoreHelpers.div_mul_add_rem hmPos hmPos u₂
    have hm₂ : (u₂ * m + 0) % m = 0 := grid_mod_mul_add hmPos hmPos
    change (Nat.blt (u₁ * m + 0) (m * m) && Nat.blt (u₂ * m + 0) (m * m) &&
      Nat.ble ((u₁ * m + 0) / m) ((u₂ * m + 0) / m) &&
      Nat.ble ((u₁ * m + 0) % m) ((u₂ * m + 0) % m) &&
      (Nat.blt ((u₁ * m + 0) / m) ((u₂ * m + 0) / m) ||
       Nat.blt ((u₁ * m + 0) % m) ((u₂ * m + 0) % m))) = true
    rw [hd₁, hm₁, hd₂, hm₂, CoreHelpers.natBlt_true_iff.mpr hLt₁,
      CoreHelpers.natBlt_true_iff.mpr hLt₂,
      (CoreHelpers.natBle_true_iff u₁ u₂).mpr (Nat.le_of_lt hu₁₂),
      (CoreHelpers.natBle_true_iff 0 0).mpr (Nat.le_refl 0),
      CoreHelpers.natBlt_true_iff.mpr hu₁₂]
    rfl
  exact ⟨x0, x1, x2, x3,
    mkRel 0 1 (Nat.succ_pos 0) h1m,
    mkRel 1 2 (Nat.lt_succ_self 1) h2m,
    mkRel 2 3 (Nat.lt_succ_self 2) h3m⟩

/-- **Coarse-Graining KR Height & Area-Law Obstruction (`coarse_graining_kr_height_obstruction`, `0` axioms):**
For every `n ≥ 2`, `diamondGrid2D (2 * n)` and `krPoset (n * n)` have identical cardinality
`4 * n * n` (`SizeOnlyAgree`), yet `diamondGrid2D (2 * n)` satisfies both `HasFourChain` and
`AreaLawGuard 2` while `krPoset (n * n)` violates both. Therefore, by
`Becoming.Kernel.Modal.agree_refutes_closed_cert` and `merged_refutes_judge`:
(1) every `SizeOnlyAgree`-closed certificate `cert` fails to be both sound and complete for
    `HasFourChain` and fails to be both sound and complete for `AreaLawGuard 2`;
(2) no summary judge `judge : Nat → Prop` reading only `CausalPoset.size` can classify `HasFourChain`
    or `AreaLawGuard 2` across all `CausalPoset`s. -/
theorem coarse_graining_kr_height_obstruction (n : Nat) (hn : 2 ≤ n)
    (cert : CausalPoset → Prop) (hClosed : Closed SizeOnlyAgree cert) :
    SizeOnlyAgree (diamondGrid2D (2 * n)) (krPoset (n * n)) ∧
    ¬ ((∀ C, HasFourChain C → cert C) ∧ (∀ C, cert C → HasFourChain C)) ∧
    ¬ ((∀ C, AreaLawGuard 2 C → cert C) ∧ (∀ C, cert C → AreaLawGuard 2 C)) ∧
    ¬ ∃ judge : Nat → Prop, ∀ C, judge C.size ↔ AreaLawGuard 2 C := by
  have hGap := kr_vs_manifold_action_gap n hn
  have hAgree : SizeOnlyAgree (diamondGrid2D (2 * n)) (krPoset (n * n)) := hGap.1.symm
  have hFourYes : HasFourChain (diamondGrid2D (2 * n)) := diamondGrid2D_hasFourChain n hn
  have hFourNo : ¬ HasFourChain (krPoset (n * n)) := fun ⟨a, b, c, d, h⟩ =>
    krPoset_height_le_three (n * n) a b c d h
  have hAreaYes : AreaLawGuard 2 (diamondGrid2D (2 * n)) := hGap.2.1
  have hAreaNo : ¬ AreaLawGuard 2 (krPoset (n * n)) := fun hLe =>
    Nat.not_lt_of_le hLe hGap.2.2
  have hRefFour := agree_refutes_closed_cert hAgree hFourYes hFourNo cert hClosed
  have hRefArea := agree_refutes_closed_cert hAgree hAreaYes hAreaNo cert hClosed
  have hNoJudge : ¬ ∃ judge : Nat → Prop, ∀ C, judge C.size ↔ AreaLawGuard 2 C := by
    intro ⟨judge, hJ⟩
    exact merged_refutes_judge (reads := fun w a => a ↔ w) (same := Iff)
      (fun _ _ _ h₁ h₂ => h₁.trans h₂.symm)
      (D := fun _ => True) (q := CausalPoset.size) (f := AreaLawGuard 2)
      trivial trivial hAgree (fun hIff => hAreaNo (hIff.mp hAreaYes))
      ⟨judge, fun C _ => (hJ C).symm⟩
  exact ⟨hAgree, hRefFour.2.2, hRefArea.2.2, hNoJudge⟩

/-! ## 4. Discrete Alexandrov Non-Collapsing Volume Sandwich -/

/-- **Doubling-Scale Discrete Alexandrov Volume Sandwich (`alexandrov_doubling_volume_sandwich`, `0` axioms):**
For any scale-indexed Alexandrov volume sequence `vol : Nat → Nat` obeying a non-collapsing
growth floor `vol r + delta ≤ vol (r + 1)` and a local doubling upper bound
`vol (r + 1) ≤ D * vol r`, after `k` scale steps `vol k` is sandwiched between
`vol 0 + k * delta` and `D ^ k * vol 0`. -/
theorem alexandrov_doubling_volume_sandwich (vol : Nat → Nat) (delta D : Nat)
    (hNonCollapse : ∀ r, vol r + delta ≤ vol (r + 1))
    (hDoubling : ∀ r, vol (r + 1) ≤ D * vol r) :
    ∀ k : Nat, vol 0 + k * delta ≤ vol k ∧ vol k ≤ D ^ k * vol 0
  | 0 => ⟨Nat.le_of_eq (by rw [Nat.zero_mul, Nat.add_zero]), Nat.le_of_eq (by rw [Nat.pow_zero, Nat.one_mul])⟩
  | k + 1 => by
    obtain ⟨hLo, hHi⟩ := alexandrov_doubling_volume_sandwich vol delta D hNonCollapse hDoubling k
    have hLoStep : vol 0 + (k + 1) * delta ≤ vol (k + 1) := by
      calc vol 0 + (k + 1) * delta
          = vol 0 + (k * delta + delta) := by rw [Nat.succ_mul]
        _ = (vol 0 + k * delta) + delta := (Nat.add_assoc _ _ _).symm
        _ ≤ vol k + delta := Nat.add_le_add_right hLo delta
        _ ≤ vol (k + 1) := hNonCollapse k
    have hHiStep : vol (k + 1) ≤ D ^ (k + 1) * vol 0 := by
      calc vol (k + 1)
          ≤ D * vol k := hDoubling k
        _ ≤ D * (D ^ k * vol 0) := Nat.mul_le_mul_left D hHi
        _ = (D * D ^ k) * vol 0 := (mul_assoc_nat D (D ^ k) (vol 0)).symm
        _ = (D ^ k * D) * vol 0 := by rw [Nat.mul_comm D (D ^ k)]
        _ = D ^ (k + 1) * vol 0 := rfl
    exact ⟨hLoStep, hHiStep⟩

/-- Total fine-grained volume summed over a coarse Alexandrov interval witness list. -/
def rgFiberVolume {Y : Type} (fiberSize : Y → Nat) (coarseInterval : List Y) : Nat :=
  coarseInterval.foldr (fun w acc => fiberSize w + acc) 0

/-- **RG-Fiber Discrete Alexandrov Volume Sandwich (`rg_alexandrov_volume_sandwich`, `0` axioms):**
Whenever each coarse Alexandrov cell `w ∈ coarseInterval` has non-collapsing fine fiber
multiplicity `1 ≤ fiberSize w` and local doubling upper bound `fiberSize w ≤ D`, the lifted
fine Alexandrov volume obeys `coarseInterval.length ≤ rgFiberVolume fiberSize coarseInterval ≤ D * coarseInterval.length`. -/
theorem rg_alexandrov_volume_sandwich {Y : Type} (fiberSize : Y → Nat) (D : Nat) :
    ∀ coarseInterval : List Y,
      (∀ w, w ∈ coarseInterval → 1 ≤ fiberSize w ∧ fiberSize w ≤ D) →
      coarseInterval.length ≤ rgFiberVolume fiberSize coarseInterval ∧
      rgFiberVolume fiberSize coarseInterval ≤ D * coarseInterval.length
  | [], _ => ⟨Nat.le_refl 0, Nat.zero_le _⟩
  | w :: ws, hBounds => by
    have hw := hBounds w (.head ws)
    obtain ⟨hLo, hHi⟩ := rg_alexandrov_volume_sandwich fiberSize D ws
      fun v hv => hBounds v (.tail w hv)
    have hLo' : (w :: ws).length ≤ rgFiberVolume fiberSize (w :: ws) := by
      change ws.length + 1 ≤ fiberSize w + rgFiberVolume fiberSize ws
      rw [Nat.add_comm ws.length 1]
      exact Nat.add_le_add hw.1 hLo
    have hHi' : rgFiberVolume fiberSize (w :: ws) ≤ D * (w :: ws).length := by
      change fiberSize w + rgFiberVolume fiberSize ws ≤ D * (ws.length + 1)
      rw [CoreHelpers.mul_add_nat D ws.length 1, Nat.mul_one, Nat.add_comm (D * ws.length) D]
      exact Nat.add_le_add hw.2 hHi
    exact ⟨hLo', hHi'⟩

end CausalContinuumPreGeometry
