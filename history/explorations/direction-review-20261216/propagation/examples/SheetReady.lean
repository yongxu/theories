import ChargedLaunch
import HiddenPairs

/-! Existence of the force experiments on the specific
self-gravitating pulse and on every repeated extension. -/
namespace Radar.Optics.Extra
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff

variable {V Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] {g : Metric V} {h : Metric Z}
local notation "W" => ℝ × V
local notation "L" => ℝ × Z
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
local notation "OpL" => (ℝ × Z) →ₗ[ℝ] (ℝ × Z)
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

namespace Model
variable [FiniteDimensional ℝ V] {x : ℝ × V}

theorem field_ready (S : Sheet g) (m : Potential) (i : x ∈ S.zone) (u : W) :
    ContDiffAt ℝ 1 (fun y : W × W => S.Ω m y.1 y.2 y.2) (x,u) := by
  let Q : (W) →ₗ[ℝ] (W) →L[ℝ] ℝ := {
    toFun := fun y => (S.H y).toContinuousLinearMap
    map_add' := fun j k => ContinuousLinearMap.ext fun l => LinearMap.congr_fun (map_add S.H j k) l
    map_smul' := fun j k => ContinuousLinearMap.ext fun l => LinearMap.congr_fun (map_smul S.H j k) l }
  have b : ContDiffAt ℝ ∞ (fun y : W × W => S.b m y.1) (x,u) :=
    (S.b_smooth m i).comp (f := Prod.fst) (x,u) contDiffAt_fst
  have c : ContDiffAt ℝ ∞ (fun y : W × W => S.c m y.1) (x,u) :=
    (S.c_smooth m i).comp (f := Prod.fst) (x,u) contDiffAt_fst
  have d : ContDiffAt ℝ ∞ (fun y : W × W => S.δ y.1) (x,u) :=
    (S.delta_smooth i).comp (f := Prod.fst) (x,u) contDiffAt_fst
  have a : ContDiffAt ℝ ∞ (fun y : W × W => S.α y.2) (x,u) :=
    S.alpha_smooth.contDiffAt.comp (f := Prod.snd) (x,u) contDiffAt_snd
  have l : ContDiffAt ℝ ∞ (fun y : W × W => S.β y.2) (x,u) :=
    S.beta_smooth.contDiffAt.comp (f := Prod.snd) (x,u) contDiffAt_snd
  have t : ContDiffAt ℝ ∞ (fun y : W × W => S.turn y.2) (x,u) :=
    S.turn.toContinuousLinearMap.contDiff.contDiffAt.comp (f := Prod.snd) (x,u) contDiffAt_snd
  have p : ContDiffAt ℝ ∞ (fun y : W × W => S.P y.2) (x,u) :=
    S.P.toContinuousLinearMap.contDiff.contDiffAt.comp (f := Prod.snd) (x,u) contDiffAt_snd
  have H : ContDiffAt ℝ ∞ (fun y : W × W => S.H y.2 y.2) (x,u) :=
    (Q.toContinuousLinearMap.contDiff.contDiffAt.comp (f := Prod.snd) (x,u) contDiffAt_snd).clm_apply contDiffAt_snd
  have z : ContDiffAt ℝ ∞ (fun y : W × W => S.Z m y.1) (x,u) :=
    (d.smul contDiffAt_const).add (c.smul contDiffAt_const)
  simp only [Sheet.Ω,S.R_apply]
  exact ((((b.mul a).smul t).add (((d.mul l).add (c.mul a)).smul p)).sub
    (H.smul z)).of_le (by simp)

theorem sheet_ready (S : Sheet g) (m : Potential) (q : W → ℝ)
    (a : ∀ x ∈ S.zone, ContDiffAt ℝ 1 q x) : (fromSheet S m q).Ready := by
  intro x i u
  refine ⟨?_,field_ready S m i u⟩
  have f : ContDiffAt ℝ 1 (fun y : W × W => q y.1) (x,u) := (a _ i).comp (f := Prod.fst) (x,u) contDiffAt_fst
  have b : ContDiffAt ℝ 1 (fun y : W × W => polar g S.k S.a y.2) (x,u) :=
    (polar g S.k S.a).toContinuousLinearMap.contDiff.contDiffAt.comp (f := Prod.snd) (x,u) contDiffAt_snd
  simp only [fromSheet,S.amplitude,LinearMap.smul_apply]
  exact f.smul b

end Model

namespace Split
variable (P : Split g h) {M : Model U V}

theorem ready (m : M.Ready) (μ B : ℝ) : (P.extend M μ B).Ready := by
  intro x i u
  obtain ⟨a,b⟩ := m _ i.1 (P.base u)
  have r : ContDiffAt ℝ 1 (fun y : (U × Plane) × L => P.read y.2) (x,u) :=
    P.read.toContinuousLinearMap.contDiff.contDiffAt.comp (f := Prod.snd) (x,u) contDiffAt_snd
  have d : ContDiffAt ℝ 1 (fun y : (U × Plane) × L => (y.1.1,P.base y.2)) (x,u) :=
    contDiffAt_fst.fst.prodMk r.fst
  have j : ContDiffAt ℝ 1 (fun y : (U × Plane) × L => J (P.side y.2)) (x,u) :=
    J.toContinuousLinearMap.contDiff.contDiffAt.comp (f := fun y : (U × Plane) × L => P.side y.2) (x,u) r.snd
  have h : ContDiffAt ℝ 1 (fun y : (U × Plane) × L => area y.1.2 (P.side y.2)) (x,u) :=
    (contDiffAt_fst.snd.fst.mul r.snd.snd).sub (contDiffAt_fst.snd.snd.mul r.snd.fst)
  constructor
  · exact P.read.symm.toContinuousLinearMap.contDiff.contDiffAt.comp (x,u)
      ((a.comp (x,u) d).prodMk ((contDiffAt_const (c := B)).smul j))
  exact P.read.symm.toContinuousLinearMap.contDiff.contDiffAt.comp (x,u)
    ((b.comp (x,u) d).prodMk (((contDiffAt_const (c := μ/2)).mul h).smul j))

end Split

namespace World
open Relay.Lattice Sheet

theorem actual_ready : ∃ A : World, A.Pulse ∧ A.model.Ready := by
  obtain ⟨S,p⟩ := lit_sheet
  refine ⟨seed S,p,Model.sheet_ready S _ _ ?_⟩
  intro x i
  exact (((smooth_flashes.comp S.alpha_smooth).contDiffAt).mul
    (S.delta_smooth i)).of_le (by simp)

theorem pairs_ready {A : World} (m : A.model.Ready) (μ B : ℝ) (n : ℕ) :
    (A.pairs μ B n).model.Ready := by
  induction n with
  | zero => exact m
  | succ n ih => exact (extraPair (A.pairs μ B n).Space).ready ih μ B

end World
end
end Radar.Optics.Extra
