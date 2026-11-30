import Becoming.SealedLaxComposition

/-!
# Strided lax composition: what the closings give with stride bound `Mstride ≥ 2`

`Becoming.PolyComposition` (`closed_lax_kernel_with`, `closed_lax_kernel`,
`coupled_closed_lax_kernel`), `Becoming.OpenLaxComposition` (`composeList_closed_lax_kernel`) and
`Becoming.SealedLaxComposition` (`hide_closed_lax_kernel`) close open parts over a substrate with
an excursion bound of `Mstride - 1` iterates of a one-step gain. Every instance there has block
stride `1`, where the excursion iterate is never exercised. This module states what a closing with
stride bound `Mstride ≥ 2` (whatever `σ`) gives.

* **One drawn substrate step, under any draw, lies within the margin radius:**
  `SubstrateLaxSim.drawn_step_le_of_excursion`. `SubstrateLaxSim.step_excursion` holds for every
  macro draw `hQ`, in particular for `hQ := h`, the draw actually taken; so an excursion bound of
  one or more iterates puts the substrate's step from the start, under any draw `h` and admissible
  environment, within the radius of the start's macro value.
* **The margin's predicate there, for each closing form:** `closed_margin_drawn_step` (the margin
  of `closed_lax_kernel_with`, hence of `closed_lax_kernel` and `coupled_closed_lax_kernel`),
  `composeList_floor_drawn_step` (`composeList_closed_lax_kernel`, without its absorption),
  `hide_margin_drawn_step` (outer level) and `hide_margin_hidden_drawn_step` (hidden level) of
  `hide_closed_lax_kernel`.
* **Over a rising substrate the certified floor is at most the least step value:**
  `full_draw_step_le_of_rises` (if every site's next level rises with what is left, the step under a
  draw that takes everything is the least step), `halfRestore_mono`, and witness
  `StrideBoundWitness`: the composite of `three_part_lax_kernel`, kept at or above `188` with
  `Mstride = 1`, has no certified floor above `120` with stride bound `2 ≤ Mstride`
  (`three_part_floor_le_of_stride_bound`), and every step of `G240` keeps `120`
  (`g240_step_ge`).

No coupled instance at stride `2` or more is built. A fix would measure the excursion against a
within-block macro path instead of the block-start macro state, which changes `LaxSim.excursion`
(`Becoming.MultiScaleViability`).

All declarations have empty axiom reports.
-/

namespace Becoming.PolyComposition

open Generative
open CoreHelpers (div_mono_nat)

/-! ## One drawn substrate step, under any draw, within the radius -/

/-- **With an excursion bound of at least one iterate, one drawn substrate step from the
start, under any draw, lies within the bound's radius.** If `f` dominates the substrate's
one-step excursion, `simX.β r (D r) + simX.η ≤ f r`, and `iterMap f (Mstride - 1) Δ ≤ ρ` with
`2 ≤ Mstride`, then for every `x₀` in the epoch at `σ 0`, every draw `h` and every admissible
`env`, the substrate's step from `x₀` is within `ρ` of `πX x₀`. Proved by `step_excursion` with
the macro draw equal to `h`. -/
theorem SubstrateLaxSim.drawn_step_le_of_excursion
    {Ext Env QX BX : Type} {G : Ext → (Ext → Nat) → Nat} {envDraw : Env → Ext → Nat}
    {jointAdm : Env → Prop} {RX : Process QX ((Ext → Nat) × BX)} {πX : (Ext → Nat) → QX}
    {σ : Nat → Nat} {MX : SlackDist QX}
    (simX : SubstrateLaxSim G envDraw jointAdm RX πX σ MX)
    (f D : Nat → Nat) (hf : ∀ r, simX.β r (D r) + simX.η ≤ f r)
    {Mstride : Nat} (two_le : 2 ≤ Mstride) {Δ ρ : Nat}
    (exc : Viability.iterMap f (Mstride - 1) Δ ≤ ρ)
    {x₀ : Ext → Nat} (epX₀ : simX.EpochX (σ 0) x₀) (h : Ext → Nat) {env : Env}
    (adm : jointAdm env) :
    MX.d (πX (RegimeMargin.Coupled.Indexed.step RegimeMargin.Drawn.whole G
      (fun j => h j + envDraw env j) x₀)) (πX x₀) ≤ ρ := by
  have infl : ∀ r, r ≤ f r := fun r =>
    Nat.le_trans (Nat.le_trans (simX.β_ge_left r (D r)) (Nat.le_add_right _ simX.η)) (hf r)
  have hstep := simX.step_excursion 0 x₀ (πX x₀) h Δ (D Δ) (σ 0) h env
    (RegimeMargin.Coupled.Indexed.step RegimeMargin.Drawn.whole G
      (fun j => h j + envDraw env j) x₀)
    epX₀ (simX.epoch_proj 0 x₀ epX₀) (Nat.le_trans (Nat.le_of_eq (MX.refl _)) (Nat.zero_le Δ))
    (fun j => Nat.le_trans (Nat.le_of_eq (distNat_self (h j))) (Nat.zero_le _)) ⟨adm, rfl⟩
  have one_le : 1 ≤ Mstride - 1 := Naturals.le_sub_of_add_le two_le
  have hiter : Viability.iterMap f 1 Δ ≤ Viability.iterMap f (Mstride - 1) Δ :=
    iterMap_le_of_steps_le infl Δ one_le
  exact Nat.le_trans hstep (Nat.le_trans (hf Δ) (Nat.le_trans hiter exc))

/-! ## The margin's predicate there, for each closing form -/

/-- With stride bound `2 ≤ Mstride` (whatever `σ`), the certificate, margin and initial data of
`closed_lax_kernel_with` give the margin's predicate `P` at the state whose substrate is one step
from `x₀` under any draw `h` and admissible `env`, and whose component is still at `init`. -/
theorem closed_margin_drawn_step
    {Ext Env QX BX S Obs Dist Int QC BC : Type}
    {G : Ext → (Ext → Nat) → Nat} {envDraw : Env → Ext → Nat} {jointAdm : Env → Prop}
    {RX : Process QX ((Ext → Nat) × BX)} {πX : (Ext → Nat) → QX} {σ : Nat → Nat}
    (strict_σ : Strict σ) (Mstride : Nat) (stride_le : ∀ k, σ (k + 1) - σ k ≤ Mstride)
    (two_le : 2 ≤ Mstride) {MX : SlackDist QX}
    {C : OpenComposition.OpenComponent S Obs Dist Int Ext} {init : S}
    (c : OpenComposition.InterfaceContract C init) (obs : (Ext → Nat) → Obs)
    {RC : Process QC (QX × BC)} {πC : S → QC} {drawQ : QC → Ext → Nat} {MC : SlackDist QC}
    (channel : Bool → Nat → Env → Bool)
    (simX : SubstrateLaxSim G envDraw jointAdm RX πX σ MX)
    (simC : OpenSubLaxSim C c.tol obs RC πC drawQ σ MC MX πX simX.EpochX simX.EpochQX)
    {guardQ KQ : QX × QC → Prop}
    (certQ : Viability.Certificate (closedMacroProcess RX RC drawQ) guardQ KQ)
    (P : (Ext → Nat) × S → Prop) (Δ : Nat)
    (margin : ∀ (q : QX × QC) (u : (Ext → Nat) × S), guardQ q →
      (OpenComposition.SlackDist.max MX MC).d (πX u.1, πC u.2) q ≤
        (closed_laxSim strict_σ Mstride stride_le c obs channel simX simC).β Δ +
        (closed_laxSim strict_σ Mstride stride_le c obs channel simX simC).η → P u)
    {x₀ : Ext → Nat} (epX₀ : simX.EpochX (σ 0) x₀) (initQ : KQ (πX x₀, πC init))
    (h : Ext → Nat) {env : Env} (adm : jointAdm env) :
    P (RegimeMargin.Coupled.Indexed.step RegimeMargin.Drawn.whole G
        (fun j => h j + envDraw env j) x₀, init) := by
  have exc : Viability.iterMap (closeOneStepGain simX simC) (Mstride - 1) Δ ≤
      (closed_laxSim strict_σ Mstride stride_le c obs channel simX simC).β Δ :=
    Nat.le_refl _
  have e := simX.drawn_step_le_of_excursion (closeOneStepGain simX simC) simC.drawMod
    (fun r => CoreHelpers.le_natMax_left (simX.β r (simC.drawMod r) + simX.η)
      (simC.β r r + simC.η))
    two_le exc epX₀ h adm
  have hd : CoreHelpers.natMax
      (MX.d (πX (RegimeMargin.Coupled.Indexed.step RegimeMargin.Drawn.whole G
        (fun j => h j + envDraw env j) x₀)) (πX x₀)) (MC.d (πC init) (πC init)) ≤
      (closed_laxSim strict_σ Mstride stride_le c obs channel simX simC).β Δ +
        (closed_laxSim strict_σ Mstride stride_le c obs channel simX simC).η :=
    CoreHelpers.natMax_le (Nat.le_trans e (Nat.le_add_right _ _))
      (Nat.le_trans (Nat.le_of_eq (MC.refl _)) (Nat.zero_le _))
  exact margin (πX x₀, πC init)
    (RegimeMargin.Coupled.Indexed.step RegimeMargin.Drawn.whole G
      (fun j => h j + envDraw env j) x₀, init) (certQ.within _ initQ) hd

/-- With `2 ≤ Mstride`, the certificate, accumulated excursion bound, margin and initial data of
`composeList_closed_lax_kernel` (absorption and the parts' initial epochs are not used) give
`x_crit i ≤` the substrate's step from `x₀` under any draw `h` and admissible `env`, for every
site `i`. -/
theorem composeList_floor_drawn_step
    {α S Obs Dist Int Ext Env QX BX Q BQ : Type}
    {G : Ext → (Ext → Nat) → Nat} {envDraw : Env → Ext → Nat} {jointAdm : Env → Prop}
    {RX : Process QX ((Ext → Nat) × BX)} {πX : (Ext → Nat) → QX} {σ : Nat → Nat}
    {MX : SlackDist QX}
    {comp : α → OpenComposition.OpenComponent S Obs Dist Int Ext} {init : α → S}
    (contract : (i : α) → OpenComposition.InterfaceContract (comp i) (init i))
    (obsFn : (Ext → Nat) → Obs)
    {R : α → Process Q (QX × BQ)} {π : α → S → Q} {drawQ : α → Q → Ext → Nat}
    {M : α → SlackDist Q}
    (simX : SubstrateLaxSim G envDraw jointAdm RX πX σ MX)
    (sim : (i : α) → OpenSubLaxSim (comp i) (contract i).tol obsFn (R i) (π i) (drawQ i)
      σ (M i) MX πX simX.EpochX simX.EpochQX)
    (head : α) (tail : List α)
    {guardQ KQ : QX × OpenComposition.ListCarrier Q tail → Prop}
    (certQ : Viability.Certificate
      (closedMacroProcess RX (listPortProcess R head tail) (composeListDrawQ drawQ head tail))
      guardQ KQ)
    (x_crit : Ext → Nat) {Mstride : Nat} (two_le : 2 ≤ Mstride) (Δ ρ : Nat)
    (excursion : Viability.iterMap
      (fun r => CoreHelpers.natMax
        (simX.β r (OpenComposition.listSum (fun i => (sim i).drawMod r) head tail) + simX.η)
        (OpenComposition.listMax (fun i => (sim i).β r r + (sim i).η) head tail))
      (Mstride - 1) Δ ≤ ρ)
    (margin : ∀ (q : QX × OpenComposition.ListCarrier Q tail) (x : Ext → Nat)
        (p : OpenComposition.ListCarrier Q tail), guardQ q →
      (OpenComposition.SlackDist.max MX (composeListMetric M head tail)).d (πX x, p) q ≤ ρ →
      ∀ k, x_crit k ≤ x k)
    {x₀ : Ext → Nat} (epX₀ : simX.EpochX (σ 0) x₀)
    (initQ : KQ (πX x₀,
      composeListProj π head tail (OpenComposition.composeListInit init head tail)))
    (h : Ext → Nat) {env : Env} (adm : jointAdm env) :
    ∀ i, x_crit i ≤ RegimeMargin.Coupled.Indexed.step RegimeMargin.Drawn.whole G
      (fun j => h j + envDraw env j) x₀ i := by
  have e := simX.drawn_step_le_of_excursion
    (fun r => CoreHelpers.natMax
      (simX.β r (OpenComposition.listSum (fun i => (sim i).drawMod r) head tail) + simX.η)
      (OpenComposition.listMax (fun i => (sim i).β r r + (sim i).η) head tail))
    (fun r => OpenComposition.listSum (fun i => (sim i).drawMod r) head tail)
    (fun r => CoreHelpers.le_natMax_left _ _) two_le excursion epX₀ h adm
  have hd : CoreHelpers.natMax
      (MX.d (πX (RegimeMargin.Coupled.Indexed.step RegimeMargin.Drawn.whole G
        (fun j => h j + envDraw env j) x₀)) (πX x₀))
      ((composeListMetric M head tail).d
        (composeListProj π head tail (OpenComposition.composeListInit init head tail))
        (composeListProj π head tail (OpenComposition.composeListInit init head tail))) ≤ ρ :=
    CoreHelpers.natMax_le e
      (Nat.le_trans (Nat.le_of_eq ((composeListMetric M head tail).refl _)) (Nat.zero_le ρ))
  exact margin
    (πX x₀, composeListProj π head tail (OpenComposition.composeListInit init head tail))
    (RegimeMargin.Coupled.Indexed.step RegimeMargin.Drawn.whole G
      (fun j => h j + envDraw env j) x₀)
    (composeListProj π head tail (OpenComposition.composeListInit init head tail))
    (certQ.within _ initQ) hd

/-- With `2 ≤ Mstride`, the certificate, outer excursion bound, margin and initial data of
`hide_closed_lax_kernel` give `P` at the state whose outer substrate is one step from `y₀` under
any draw `h` and admissible `env`, with the cluster, hidden substrate and `D` at their initial
states. -/
theorem hide_margin_drawn_step
    {S Obs Dist Int ExtKeep ExtHide QC BC QY QH BH Env BX SD ObsD DistD IntD QD BD : Type}
    {G : ExtKeep → (ExtKeep → Nat) → Nat} {envDraw : Env → ExtKeep → Nat}
    {jointAdm : Env → Prop} {RX : Process QY ((ExtKeep → Nat) × BX)}
    {C : OpenComposition.OpenComponent S Obs Dist Int (Sum ExtKeep ExtHide)}
    {tolC : Obs × Bool → Dist → Prop} {obsC : (Sum ExtKeep ExtHide → Nat) → Obs}
    {G_hide : ExtHide → (ExtHide → Nat) → Nat} {σ : Nat → Nat}
    {RC : Process QC ((QY × QH) × BC)} {πC : S → QC}
    {drawQC : QC → Sum ExtKeep ExtHide → Nat} {MC : SlackDist QC} {MY : SlackDist QY}
    {MH : SlackDist QH} {πY : (ExtKeep → Nat) → QY} {πH : (ExtHide → Nat) → QH}
    {RH : Process QH ((ExtHide → Nat) × BH)}
    (simX : SubstrateLaxSim G envDraw jointAdm RX πY σ MY)
    (simH : SubstrateLaxSim G_hide (fun (_ : Unit) (_ : ExtHide) => 0) (fun (_ : Unit) => True)
      RH πH σ MH)
    (simC : OpenSubLaxSim C tolC obsC RC πC drawQC σ MC (OpenComposition.SlackDist.max MY MH)
      (splitProj πY πH) (splitEpoch simX.EpochX simH.EpochX)
      (splitEpochQ simX.EpochQX simH.EpochQX))
    {D : OpenComposition.OpenComponent SD ObsD DistD IntD ExtKeep} {initD : SD}
    (cD : OpenComposition.InterfaceContract D initD) (obsD : (ExtKeep → Nat) → ObsD)
    {RD : Process QD (QY × BD)} {πD : SD → QD} {drawQD : QD → ExtKeep → Nat} {MD : SlackDist QD}
    (simD : OpenSubLaxSim D cD.tol obsD RD πD drawQD σ MD MY πY simX.EpochX simX.EpochQX)
    (drawModKeep : Nat → Nat)
    {guardQ KQ : QY × ((QC × QH) × QD) → Prop}
    (certQ : Viability.Certificate
      (closedMacroProcess RX (pairPortProcess (sealedMacroProcess RC RH drawQC) RD)
        (fun q k => drawQC q.1.1 (Sum.inl k) + drawQD q.2 k)) guardQ KQ)
    (P : (ExtKeep → Nat) × ((S × (ExtHide → Nat)) × SD) → Prop)
    {Mstride : Nat} (two_le : 2 ≤ Mstride) (Δ ρ : Nat)
    (excursionOuter : Viability.iterMap
      (fun r => CoreHelpers.natMax (simX.β r (drawModKeep r + simD.drawMod r) + simX.η)
        (CoreHelpers.natMax (hideOneStepGain simH simC r r) (simD.β r r + simD.η)))
      (Mstride - 1) Δ ≤ ρ)
    (margin : ∀ (q : QY × ((QC × QH) × QD)) (u : (ExtKeep → Nat) × ((S × (ExtHide → Nat)) × SD)),
      guardQ q →
      (OpenComposition.SlackDist.max MY
        (OpenComposition.SlackDist.max (OpenComposition.SlackDist.max MC MH) MD)).d
        (πY u.1, ((πC u.2.1.1, πH u.2.1.2), πD u.2.2)) q ≤ ρ → P u)
    {y₀ : ExtKeep → Nat} (epY₀ : simX.EpochX (σ 0) y₀) {initC : S} {xh₀ : ExtHide → Nat}
    (initQ : KQ (πY y₀, ((πC initC, πH xh₀), πD initD)))
    (h : ExtKeep → Nat) {env : Env} (adm : jointAdm env) :
    P (RegimeMargin.Coupled.Indexed.step RegimeMargin.Drawn.whole G
        (fun j => h j + envDraw env j) y₀, ((initC, xh₀), initD)) := by
  have e := simX.drawn_step_le_of_excursion
    (fun r => CoreHelpers.natMax (simX.β r (drawModKeep r + simD.drawMod r) + simX.η)
      (CoreHelpers.natMax (hideOneStepGain simH simC r r) (simD.β r r + simD.η)))
    (fun r => drawModKeep r + simD.drawMod r)
    (fun r => CoreHelpers.le_natMax_left _ _) two_le excursionOuter epY₀ h adm
  have hd : CoreHelpers.natMax
      (MY.d (πY (RegimeMargin.Coupled.Indexed.step RegimeMargin.Drawn.whole G
        (fun j => h j + envDraw env j) y₀)) (πY y₀))
      (CoreHelpers.natMax
        (CoreHelpers.natMax (MC.d (πC initC) (πC initC)) (MH.d (πH xh₀) (πH xh₀)))
        (MD.d (πD initD) (πD initD))) ≤ ρ :=
    CoreHelpers.natMax_le e
      (CoreHelpers.natMax_le
        (CoreHelpers.natMax_le
          (Nat.le_trans (Nat.le_of_eq (MC.refl _)) (Nat.zero_le ρ))
          (Nat.le_trans (Nat.le_of_eq (MH.refl _)) (Nat.zero_le ρ)))
        (Nat.le_trans (Nat.le_of_eq (MD.refl _)) (Nat.zero_le ρ)))
  exact margin (πY y₀, ((πC initC, πH xh₀), πD initD))
    (RegimeMargin.Coupled.Indexed.step RegimeMargin.Drawn.whole G
      (fun j => h j + envDraw env j) y₀, ((initC, xh₀), initD)) (certQ.within _ initQ) hd

/-- With `2 ≤ Mstride`, the certificate, inner excursion bound, margin and initial data of
`hide_closed_lax_kernel` give `P` at the state whose hidden substrate is one step from `xh₀` under
any draw `h`, with the outer substrate at `y₀` and the cluster and `D` at their initial states. -/
theorem hide_margin_hidden_drawn_step
    {S Obs Dist Int ExtKeep ExtHide QC BC QY QH BH Env BX SD QD BD : Type}
    {G : ExtKeep → (ExtKeep → Nat) → Nat} {envDraw : Env → ExtKeep → Nat}
    {jointAdm : Env → Prop} {RX : Process QY ((ExtKeep → Nat) × BX)}
    {C : OpenComposition.OpenComponent S Obs Dist Int (Sum ExtKeep ExtHide)}
    {tolC : Obs × Bool → Dist → Prop} {obsC : (Sum ExtKeep ExtHide → Nat) → Obs}
    {G_hide : ExtHide → (ExtHide → Nat) → Nat} {σ : Nat → Nat}
    {RC : Process QC ((QY × QH) × BC)} {πC : S → QC}
    {drawQC : QC → Sum ExtKeep ExtHide → Nat} {MC : SlackDist QC} {MY : SlackDist QY}
    {MH : SlackDist QH} {πY : (ExtKeep → Nat) → QY} {πH : (ExtHide → Nat) → QH}
    {RH : Process QH ((ExtHide → Nat) × BH)}
    (simX : SubstrateLaxSim G envDraw jointAdm RX πY σ MY)
    (simH : SubstrateLaxSim G_hide (fun (_ : Unit) (_ : ExtHide) => 0) (fun (_ : Unit) => True)
      RH πH σ MH)
    (simC : OpenSubLaxSim C tolC obsC RC πC drawQC σ MC (OpenComposition.SlackDist.max MY MH)
      (splitProj πY πH) (splitEpoch simX.EpochX simH.EpochX)
      (splitEpochQ simX.EpochQX simH.EpochQX))
    {initD : SD} {RD : Process QD (QY × BD)} {πD : SD → QD} {drawQD : QD → ExtKeep → Nat}
    {MD : SlackDist QD}
    {guardQ KQ : QY × ((QC × QH) × QD) → Prop}
    (certQ : Viability.Certificate
      (closedMacroProcess RX (pairPortProcess (sealedMacroProcess RC RH drawQC) RD)
        (fun q k => drawQC q.1.1 (Sum.inl k) + drawQD q.2 k)) guardQ KQ)
    (P : (ExtKeep → Nat) × ((S × (ExtHide → Nat)) × SD) → Prop)
    {Mstride : Nat} (two_le : 2 ≤ Mstride) (Δ ρ : Nat)
    (excursionInner : Viability.iterMap (hideOneStepGain simH simC ρ) (Mstride - 1) Δ ≤ ρ)
    (margin : ∀ (q : QY × ((QC × QH) × QD)) (u : (ExtKeep → Nat) × ((S × (ExtHide → Nat)) × SD)),
      guardQ q →
      (OpenComposition.SlackDist.max MY
        (OpenComposition.SlackDist.max (OpenComposition.SlackDist.max MC MH) MD)).d
        (πY u.1, ((πC u.2.1.1, πH u.2.1.2), πD u.2.2)) q ≤ ρ → P u)
    {y₀ : ExtKeep → Nat} {initC : S} {xh₀ : ExtHide → Nat} (epH₀ : simH.EpochX (σ 0) xh₀)
    (initQ : KQ (πY y₀, ((πC initC, πH xh₀), πD initD))) (h : ExtHide → Nat) :
    P (y₀, ((initC, RegimeMargin.Coupled.Indexed.step RegimeMargin.Drawn.whole G_hide
        (fun j => h j + 0) xh₀), initD)) := by
  have e := simH.drawn_step_le_of_excursion (hideOneStepGain simH simC ρ) simC.drawMod
    (fun r => CoreHelpers.le_natMax_right _ _) two_le excursionInner epH₀ h (env := ()) trivial
  have hd : CoreHelpers.natMax (MY.d (πY y₀) (πY y₀))
      (CoreHelpers.natMax
        (CoreHelpers.natMax (MC.d (πC initC) (πC initC))
          (MH.d (πH (RegimeMargin.Coupled.Indexed.step RegimeMargin.Drawn.whole G_hide
            (fun j => h j + 0) xh₀)) (πH xh₀)))
        (MD.d (πD initD) (πD initD))) ≤ ρ :=
    CoreHelpers.natMax_le (Nat.le_trans (Nat.le_of_eq (MY.refl _)) (Nat.zero_le ρ))
      (CoreHelpers.natMax_le
        (CoreHelpers.natMax_le
          (Nat.le_trans (Nat.le_of_eq (MC.refl _)) (Nat.zero_le ρ)) e)
        (Nat.le_trans (Nat.le_of_eq (MD.refl _)) (Nat.zero_le ρ)))
  exact margin (πY y₀, ((πC initC, πH xh₀), πD initD))
    (y₀, ((initC, RegimeMargin.Coupled.Indexed.step RegimeMargin.Drawn.whole G_hide
      (fun j => h j + 0) xh₀), initD)) (certQ.within _ initQ) hd

/-! ## A rising substrate's least step -/

/-- If every site's next level `e i + G i e` rises with what is left `e` (pointwise), the step
under a draw that takes everything from `x₀` is at most every step from every state under every
draw. -/
theorem full_draw_step_le_of_rises {ι : Type} {G : ι → (ι → Nat) → Nat}
    (rises : ∀ (i : ι) (e e' : ι → Nat), (∀ j, e j ≤ e' j) → e i + G i e ≤ e' i + G i e')
    {x₀ H₀ : ι → Nat} (full : ∀ j, x₀ j ≤ H₀ j) (H x : ι → Nat) (i : ι) :
    RegimeMargin.Coupled.Indexed.step RegimeMargin.Drawn.whole G H₀ x₀ i ≤
      RegimeMargin.Coupled.Indexed.step RegimeMargin.Drawn.whole G H x i := by
  show (x₀ i - H₀ i) + G i (fun j => x₀ j - H₀ j) ≤ (x i - H i) + G i (fun j => x j - H j)
  exact Nat.le_trans
    (rises i (fun j => x₀ j - H₀ j) (fun _ => 0)
      (fun j => Nat.le_of_eq (sub_eq_zero_of_le (full j))))
    (rises i (fun _ => 0) (fun j => x j - H j) (fun _ => Nat.zero_le _))

/-- Adding half of what is left below a cap `C` is monotone: `a ≤ b` gives
`a + (C - a) / 2 ≤ b + (C - b) / 2`. -/
theorem halfRestore_mono (C : Nat) {a b : Nat} (hab : a ≤ b) :
    a + (C - a) / 2 ≤ b + (C - b) / 2 := by
  cases Nat.le_total b C with
  | inl hbC =>
    have key : ∀ x y : Nat, (y + x) / 2 ≤ y + x / 2 := by
      intro x y
      induction y with
      | zero =>
        exact Nat.le_trans (Nat.le_of_eq (congrArg (· / 2) (Nat.zero_add x)))
          (Nat.le_of_eq (Nat.zero_add (x / 2)).symm)
      | succ y ih =>
        have hle : y + 1 + x ≤ y + x + 2 :=
          Nat.le_trans (Nat.le_of_eq (Nat.add_right_comm y 1 x))
            (Nat.add_le_add_left (by decide : (1 : Nat) ≤ 2) (y + x))
        calc (y + 1 + x) / 2 ≤ (y + x + 2) / 2 := div_mono_nat hle 2
          _ = (y + x) / 2 + 1 := CoreHelpers.div_add_self 2 (by decide) (y + x)
          _ ≤ y + x / 2 + 1 := Nat.add_le_add_right ih 1
          _ = y + 1 + x / 2 := Nat.add_right_comm y (x / 2) 1
    have hsum : a + ((b - a) + (C - b)) = C :=
      (Nat.add_assoc a (b - a) (C - b)).symm.trans
        ((congrArg (· + (C - b)) (Naturals.add_sub_of_le hab)).trans (Naturals.add_sub_of_le hbC))
    have hCa : C - a = (b - a) + (C - b) :=
      (congrArg (· - a) hsum).symm.trans (Naturals.add_sub_cancel_left a ((b - a) + (C - b)))
    calc a + (C - a) / 2 = a + ((b - a) + (C - b)) / 2 := congrArg (fun z => a + z / 2) hCa
      _ ≤ a + ((b - a) + (C - b) / 2) := Nat.add_le_add_left (key (C - b) (b - a)) a
      _ = a + (b - a) + (C - b) / 2 := (Nat.add_assoc a (b - a) ((C - b) / 2)).symm
      _ = b + (C - b) / 2 := congrArg (· + (C - b) / 2) (Naturals.add_sub_of_le hab)
  | inr hCb =>
    cases Nat.le_total a C with
    | inl haC =>
      exact Nat.le_trans (CoupledSmallGainWitness.halfStep_le C a 0 haC : a + (C - a) / 2 ≤ C)
        (Nat.le_trans hCb (Nat.le_add_right b _))
    | inr hCa =>
      have h0 : (C - a) / 2 = 0 :=
        (congrArg (· / 2) (sub_eq_zero_of_le hCa)).trans rfl
      exact Nat.le_trans (Nat.le_of_eq (congrArg (a + ·) h0))
        (Nat.le_trans hab (Nat.le_add_right b _))

/-! ## Witness `StrideBoundWitness` -/

namespace StrideBoundWitness

open CoupledSmallGainWitness ThreePartWitness

/-- The next level of `G240`'s site, `e () + (240 - e ()) / 2`, rises with what is left. -/
theorem g240_rises : ∀ (i : Unit) (e e' : Unit → Nat), (∀ j, e j ≤ e' j) →
    e i + G240 i e ≤ e' i + G240 i e' := by
  intro i e e' le
  cases i
  show e () + (240 - e ()) / 2 ≤ e' () + (240 - e' ()) / 2
  exact halfRestore_mono 240 (le ())

/-- The full draw from any state of `G240` leaves `120`. -/
theorem g240_full_draw (x₀ : Unit → Nat) :
    RegimeMargin.Coupled.Indexed.step RegimeMargin.Drawn.whole G240
      (fun j => x₀ j + sgEnvDraw () j) x₀ () = 120 := by
  show (x₀ () - (x₀ () + 0)) + (240 - (x₀ () - (x₀ () + 0))) / 2 = 120
  exact (congrArg (fun z => z + (240 - z) / 2)
    (sub_eq_zero_of_le (Nat.le_add_right (x₀ ()) 0))).trans rfl

/-- Every step of `G240`, from every state under every draw, is at least `120`. -/
theorem g240_step_ge (H x : Unit → Nat) :
    120 ≤ RegimeMargin.Coupled.Indexed.step RegimeMargin.Drawn.whole G240 H x () :=
  Nat.le_trans (Nat.le_of_eq (g240_full_draw x).symm)
    (full_draw_step_le_of_rises (x₀ := x) (H₀ := fun j => x j + sgEnvDraw () j) g240_rises
      (fun _ => Nat.le_add_right _ _) H x ())

/-- **The three-part composite that `three_part_lax_kernel` keeps at `188` with `Mstride = 1`
has no certified floor above `120` with stride bound `2 ≤ Mstride`**, whatever `σ`, substrate
simulation over `G240`, part simulations, certificate, radii and start: the accumulated excursion
bound and margin of `composeList_closed_lax_kernel` force `x_crit () ≤ 120`, the value of the
fully drawn step, and every step of `G240` is at least `120` (`g240_step_ge`). The value `120`
comes from `G240` alone; the proof also uses `certQ` and `initQ` to reach a guarded macro
state. -/
theorem three_part_floor_le_of_stride_bound
    {QX BX Q BQ : Type} {RX : Process QX ((Unit → Nat) × BX)} {πX : (Unit → Nat) → QX}
    {σ : Nat → Nat} {MX : SlackDist QX}
    {R : Nat × Bool → Process Q (QX × BQ)} {π : Nat × Bool → Nat × Bool → Q}
    {drawQ : Nat × Bool → Q → Unit → Nat} {M : Nat × Bool → SlackDist Q}
    (simX : SubstrateLaxSim G240 sgEnvDraw sgJointAdm RX πX σ MX)
    (sim : (i : Nat × Bool) → OpenSubLaxSim (partsComp i) (partsContract 99 (by decide) i).tol
      sgObs (R i) (π i) (drawQ i) σ (M i) MX πX simX.EpochX simX.EpochQX)
    {guardQ KQ : QX × OpenComposition.ListCarrier Q [(10, false), (10, false)] → Prop}
    (certQ : Viability.Certificate
      (closedMacroProcess RX (listPortProcess R (4, true) [(10, false), (10, false)])
        (composeListDrawQ drawQ (4, true) [(10, false), (10, false)])) guardQ KQ)
    (x_crit : Unit → Nat) {Mstride : Nat} (two_le : 2 ≤ Mstride) (Δ ρ : Nat)
    (excursion : Viability.iterMap
      (fun r => CoreHelpers.natMax
        (simX.β r (OpenComposition.listSum (fun i => (sim i).drawMod r) (4, true)
          [(10, false), (10, false)]) + simX.η)
        (OpenComposition.listMax (fun i => (sim i).β r r + (sim i).η) (4, true)
          [(10, false), (10, false)]))
      (Mstride - 1) Δ ≤ ρ)
    (margin : ∀ (q : QX × OpenComposition.ListCarrier Q [(10, false), (10, false)])
        (x : Unit → Nat) (p : OpenComposition.ListCarrier Q [(10, false), (10, false)]),
      guardQ q →
      (OpenComposition.SlackDist.max MX
        (composeListMetric M (4, true) [(10, false), (10, false)])).d (πX x, p) q ≤ ρ →
      ∀ k, x_crit k ≤ x k)
    {x₀ : Unit → Nat} (epX₀ : simX.EpochX (σ 0) x₀)
    (initQ : KQ (πX x₀, composeListProj π (4, true) [(10, false), (10, false)]
      (OpenComposition.composeListInit (fun _ => (99, false)) (4, true)
        [(10, false), (10, false)]))) :
    x_crit () ≤ 120 :=
  Nat.le_trans
    (composeList_floor_drawn_step (partsContract 99 (by decide)) sgObs simX sim (4, true)
      [(10, false), (10, false)] certQ x_crit two_le Δ ρ excursion margin epX₀ initQ x₀
      (env := ()) trivial ())
    (Nat.le_of_eq (g240_full_draw x₀))

end StrideBoundWitness

end Becoming.PolyComposition
