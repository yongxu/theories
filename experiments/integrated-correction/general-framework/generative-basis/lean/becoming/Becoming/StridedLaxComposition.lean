import Becoming.SealedLaxComposition
import Becoming.LaxCoarsening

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
* **Over a rising substrate, under `SubstrateLaxSim`'s block-start excursion, the certified
  floor is at most the least step value:**
  `full_draw_step_le_of_rises` (if every site's next level rises with what is left, the step under a
  draw that takes everything is the least step), `halfRestore_mono`, and witness
  `StrideBoundWitness`: the composite of `three_part_lax_kernel`, kept at or above `188` with
  `Mstride = 1`, has no certified floor above `120` with stride bound `2 ≤ Mstride`
  (`three_part_floor_le_of_stride_bound`), and every step of `G240` keeps `120`
  (`g240_step_ge`).

All of the above is about the excursion measured against the block-start macro state. Measured
against a macro path inside the block (`PathLaxSim`, `path_lax_kernel_of_certificate` in
`Becoming.MultiScaleViability`; `SubstratePathSim`, `OpenSubPathSim`, `closed_path_lax_kernel` in
`Becoming.PolyComposition`; `composeListPathSim` in `Becoming.OpenLaxComposition`), a drawn step
is near the path under its own draw (`SubstratePathSim.drawn_step_near_path`, which
`drawn_step_le_of_excursion` calls at the constant path), and the margin is asked only along the
paths of guarded macro states.

* **A stride-1 simulation gives a path simulation at every positive constant block length.**
  `SubstrateLaxSim.coarsenPath` and `OpenSubLaxSim.coarsenPath` take a lax simulation at unit
  stride whose macro transitions agree with a step (`det`) that keeps the macro epoch (`epochQ_step`), and
  whose macro epochs (and, for an open component, the substrate's fine epoch) do not read time,
  and give a path
  simulation at block stride `n + 1` onto that step held under one draw (`heldMacro`) or at one
  substrate macro value (`heldMacroOpen`) for `n + 1` steps: the path is the step iterated, a block
  is within the `n + 1`-th iterate of `r ↦ gain r _ + ε` (`SubstrateLaxSim.held_chain`,
  `OpenSubLaxSim.held_chain`), one step along the path within `max r (gain r _ + ε)`: the slack sits
  inside the excursion max (`β r _ = max r (gain r _ + ε)`, `η = 0`). At block length
  `1` the gain is the fine gain (`SubstrateLaxSim.coarsenPath_gain_one`). In the open construction,
  `epochX_free` moves a letter's fine substrate epoch witness to the current step time, and
  `epochQX_free` moves the held substrate macro epoch witness between times.
* **The block step as a relation, clock-exact:** `heldRel RX L` is `L` steps of `RX` under one
  held draw (`heldDraw`), with no determinism asked. Along a fine trace whose draws stay near
  `hQ`, a substrate simulation at unit stride reaches, by one `heldRel` step, a macro state in the
  macro epoch at the exact end time and within the iterated gain (`SubstrateLaxSim.block_chain`;
  neither a deterministic macro step nor a time-free epoch is a premise). Under `det` a `heldRel` step is a `heldMacro` step
  (`heldDraw_trace_det`, `heldRel_step_heldMacro`), and `SubstrateLaxSim.held_chain` is the case
  of `block_chain` with a time-free macro epoch.
* **Absorption of a coarsening.** Per part, a coarsened simulation absorbs at `Δ` exactly when its
  source does (`SubstrateLaxSim.coarsenPath_absorb_iff`, `OpenSubLaxSim.coarsenPath_absorb_iff`),
  and with a slack `c ≤ 1` the coarse form gives the fine one (`…coarsenPath_absorb_slack`): cases
  of `iterMap_absorb_iff` and `iterMap_absorb_slack` (`Becoming.LaxCoarsening`). At the closing,
  if the closing slack `max εX εC` is within `1` of each part's own slack, the coarse block
  absorption of the two coarsened parts gives the stride-`1` absorption at the same `Δ`
  (`coarsened_closed_absorb_unit`); at a gap of `2` the threshold law behind it fails
  (`slack_two_contrast`). These are about absorption only.
* **The slack inside the excursion max: the peak law and the closing data.** For any path
  simulations, each part's `η` is added to every one-step path radius of the closing
  (`add_eta_le_closePathStepGain`), and where one step of the closing's path gain keeps `Δ`,
  every iterate from `Δ` is `Δ` (`closePathStepGain_iterMap_eq_of_le`). For two coarsened parts
  the iterates of the closing's path gain are exactly `LaxCoarsening`'s peak of the iterates of
  the parts' one-step gains with their slacks (`closePathStepGain_coarsenPath_eq_peakIter`, a call
  of `iterMap_eq_peakIter`). The stride-`1` closing at `Δ`, with coupling inputs raised by the
  drift `δ`, gives the closing of the coarsened parts at `Δ` with in-block radius `Δ`, with no
  slack-gap premise (`coarsened_closing_of_unit`, the case of `coarsened_closing_of_coarseLe` at the
  part's own coarsening). At drift `0` with slack gaps at most `1`: the
  closing of the coarsened parts absorbs at `Δ` exactly when the unit closing does
  (`coarsened_closing_absorb_iff`), and exactly when the closed unit simulation read in blocks
  (`LaxSim.coarsen` of `closed_laxSim` at stride bound `1`) does; under absorption both in-block
  radii are `Δ` (`close_coarsen_absorb_iff`). These are about closing data: the macro certificates
  are not compared (held inputs against the iterated closed step). At drift `0` the parts-first
  data feed `closed_path_lax_kernel` only when, for each state in the certificate set and each
  `i < Mstride`, both held path values have directed distance zero to their respective block-start
  values. At every drift and with both slack gaps at most one, parts-first absorption is equivalent
  to unit absorption with coupling inputs raised by the drift (`coarsened_closing_absorb_iff_drift`).
  The three-part witness refutes an unrestricted extension of the closed-first equivalence to
  positive drift. At `Δ = 7`, `three_part_close_coarsen_seven` gives the closed-first bound.
  At the same radius and `δ = 120`, `uniform_drift_absorb_fails` and `three_part_routes_absorb_iff`
  together rule out the parts-first bound for `tripleCoarse`.
* **Domination by the coarsening formula.** An open path simulation is within the coarsening of a
  unit-stride part (`OpenSubPathSim.CoarseLe`) when its gain, slack, one-step path bound and draw
  modulus are at most those `OpenSubLaxSim.coarsenPath` gives that part at block length `n + 1`
  (the stride of the dominated simulation is free in the relation; the closing law takes it at
  `(n + 1) k`);
  the comparison is to the formula, so the part needs no deterministic macro step or time-free
  epoch. A coarsening meets its own formula (`OpenSubLaxSim.coarsenPath_coarseLe`), and the
  relation passes to products and list composites (`OpenSubPathSim.CoarseLe.compose`,
  `composeListPathSim_coarseLe`): parts read in blocks one by one and then composed are within the
  coarsening formula of their stride-`1` composite. The stride-`1` closing at `Δ`, with coupling
  inputs raised by `δ`, gives the closing at `Δ` with in-block radius `Δ` of the substrate's
  coarsening with any part within that formula (`coarsened_closing_of_coarseLe`). For a nonempty list whose paths
  also bound their own coarsening formulas from below in gain, slack and draw modulus
  (`OpenSubPathSim.CoarseGe`), the reverse implication holds when the closing slack exceeds the
  substrate and each unit member slack by at most one (`composeList_coarsened_closing_absorb_iff`).
  With declared moduli raised on a concrete pair, a member gap of two permits parts-first
  absorption at ten while the unit and composite-first bounds fail (`SlackGapWitness`).
* **Witness `StrideTwoWitness`:** the same closed three-part system and start as
  `three_part_floor_le_of_stride_bound`, at block stride `2` (`σ k = 2k`) with two-step macros
  (`RX240x2`, `partMacro2`) and path simulations (`simX240x2`, `partPathSim`, the coarsenings at
  `n = 1` of the stride-1 simulations `simX240` and `partSim`, by their proof terms), has the certified
  floor `191` (`three_part_stride_two_lax_kernel`, one-point certificate at the fixed point
  `tripleFix`, drift `δ = 0`, `Δ = 7`, absorption and radius `7` by `triple2_closing`, one call of
  `coarsened_closing_of_coarseLe` on `tripleSim2_coarseLe` and the stride-`1` evaluation
  `triple_absorb_seven`). From the start
  `(200; 99, 99, 99)` the two-point certificate `{(200; 99, 99, 99), tripleFix}` has a substrate
  path that moves inside the block (`200` to `199`), drift `δ = 1`, `Δ = 7`, and the certified
  floor `191` (`three_part_drift_one_lax_kernel`; absorption and radius by `pair2_closing`, the
  same law at `δ = 1` on the stride-`1` evaluation `triple_absorb_seven_drift_one`). With drift `δ = 120` (the whole-epoch drift,
  outside Lean) absorption fails at every `Δ ≤ 122` (`uniform_drift_absorb_fails`); this
  sufficient condition fails. The instance shows that the closing applies at stride `2`; it does
  not show that stride `2` is needed: at `Δ = 7` the stride-`1` closing certifies `191`
  (`three_part_stride_one_seven`), as does the stride-`2` path closing; below `7` neither
  condition holds (`triple_absorb_fails_six`, `StrideTwoWitness.triple2_absorb_fails_six`). That
  no other radius does better with this certificate is an argument outside Lean. The closed
  stride-`1` simulation `tripleClosedSim` read in blocks of two (`LaxSim.coarsen` at `n = 1`, onto
  the deterministic, live macro step `tripleStep` iterated twice) also closes at `Δ = 7` with the
  floor `191` (`three_part_coarsened_certifies_191`, one call of `LaxSim.coarsen_certifiesAt_iff`).
  `three_part_close_coarsen_seven` evaluates `close_coarsen_absorb_iff` at `Δ = 7` on
  `tripleCoarse`, the composite of the three parts read in blocks of two as one part; it is a
  different simulation from `tripleSim2`, the composite of the per-part coarsenings on which
  `three_part_stride_two_lax_kernel` is built. Both are within the coarsening formula of the
  stride-`1` composite (`tripleSim2_coarseLe`; `coarsenPath_coarseLe` for `tripleCoarse`), and both
  closings at `7` are calls of `coarsened_closing_of_coarseLe` on the one stride-`1` evaluation
  `triple_absorb_seven`, which is where the evaluation of each now sits.

* **A sealed level read in blocks.** At stride bound `1` a tree of products and sealings has its
  inner conditions on and above the diagonal (`SealTree.inner_at_unit`), and its recorded gain bound
  is exact on the diagonal (`SealTree.gain_eq_at_unit`). For a substrate and a unit-stride tree
  root meeting `coarsenPath`'s premises, with slack gaps at most `1`, the coarse closing's
  absorption at `Δ` gives the tree's absorption premise at `ρ = Δ` at every block length and every
  drift (`sealTree_coarsened_absorb_unit`); the tree's absorption at `ρ ≥ Δ + δ` gives the coarse
  closing at drift `δ` with in-block radius `Δ` (`sealTree_coarsened_closing`); at drift `0` the two
  are an iff (`sealTree_coarsened_absorb_iff`). The part-side held-step block composes through products and sealing
  (`OpenSubLaxSim.HeldStep.compose`, `.hideEnv`, `.hideWith`). The outer substrate's fine and
  macro epochs supply their own time-freedom premises for `coarsenPath`. In `SealedStrideWitness`,
  at phase weight `2`, the root closing absorbs at `11` for `δ ≤ 8` and fails there at `δ = 9`.
  The tree’s absorption premise at `11` fails for every `ρ ≥ 13` (`sealed_pair_drift_closing`).
  At drift zero the in-block radius is `11`, and at threshold `10` absorption fails at every drift
  (`sealed_pair_coarse_closing`). With hidden phase weight `30` the root closing fails at every
  `Δ ≤ 77` at every drift and absorbs at `78` with radius `78` at drift `0`
  (`heavy_phase_coarse_threshold`), at every block length. These are
  failures and successes of the absorption premise, not statements about the system; no kernel at
  any block length is built.

All declarations have empty axiom reports.
-/

namespace Becoming.PolyComposition

open Generative
open CoreHelpers (div_mono_nat)

/-! ## One drawn substrate step, under any draw, within the radius -/

/-- **The term `drawn_step_le_of_excursion` calls.** With an excursion bound of at least one
iterate, one drawn substrate step from the start, under a draw `h`, lies within the bound's
radius of the substrate's macro path from the start's macro value under that same draw `h`, one
step in: if `f` dominates the one-step path bound, `simX.β r (D r) + simX.η ≤ f r`, and
`iterMap f (Mstride - 1) Δ ≤ ρ` with `2 ≤ Mstride`, then for every `x₀` in the epoch at `σ 0`,
every draw `h` and every admissible `env`, the substrate's step from `x₀` is within `ρ` of
`simX.pathX (πX x₀) h 1`. Proved by `path_step` at offset `0` with the macro draw equal to `h`. -/
theorem SubstratePathSim.drawn_step_near_path
    {Ext Env QX BX : Type} {G : Ext → (Ext → Nat) → Nat} {envDraw : Env → Ext → Nat}
    {jointAdm : Env → Prop} {RX : Process QX ((Ext → Nat) × BX)} {πX : (Ext → Nat) → QX}
    {σ : Nat → Nat} {MX : SlackDist QX}
    (simX : SubstratePathSim G envDraw jointAdm RX πX σ MX)
    (f D : Nat → Nat) (hf : ∀ r, simX.β r (D r) + simX.η ≤ f r)
    {Mstride : Nat} (two_le : 2 ≤ Mstride) {Δ ρ : Nat}
    (exc : Viability.iterMap f (Mstride - 1) Δ ≤ ρ)
    {x₀ : Ext → Nat} (epX₀ : simX.EpochX (σ 0) x₀) (h : Ext → Nat) {env : Env}
    (adm : jointAdm env) :
    MX.d (πX (RegimeMargin.Coupled.Indexed.step RegimeMargin.Drawn.whole G
      (fun j => h j + envDraw env j) x₀)) (simX.pathX (πX x₀) h 1) ≤ ρ := by
  have infl : ∀ r, r ≤ f r := fun r =>
    Nat.le_trans (Nat.le_trans (simX.β_ge_left r (D r)) (Nat.le_add_right _ simX.η)) (hf r)
  have d0 : MX.d (πX x₀) (simX.pathX (πX x₀) h 0) ≤ Δ := by
    rw [simX.path_zero]
    exact Nat.le_trans (Nat.le_of_eq (MX.refl _)) (Nat.zero_le Δ)
  have hstep := simX.path_step 0 x₀ (πX x₀) h Δ (D Δ) 0 (σ 0) h env
    (RegimeMargin.Coupled.Indexed.step RegimeMargin.Drawn.whole G
      (fun j => h j + envDraw env j) x₀)
    epX₀ (simX.epoch_proj 0 x₀ epX₀) d0
    (fun j => Nat.le_trans (Nat.le_of_eq (distNat_self (h j))) (Nat.zero_le _)) ⟨adm, rfl⟩
  have one_le : 1 ≤ Mstride - 1 := Naturals.le_sub_of_add_le two_le
  have hiter : Viability.iterMap f 1 Δ ≤ Viability.iterMap f (Mstride - 1) Δ :=
    iterMap_le_of_steps_le infl Δ one_le
  exact Nat.le_trans hstep (Nat.le_trans (hf Δ) (Nat.le_trans hiter exc))

/-- **With an excursion bound of at least one iterate, one drawn substrate step from the
start, under any draw, lies within the bound's radius.** If `f` dominates the substrate's
one-step excursion, `simX.β r (D r) + simX.η ≤ f r`, and `iterMap f (Mstride - 1) Δ ≤ ρ` with
`2 ≤ Mstride`, then for every `x₀` in the epoch at `σ 0`, every draw `h` and every admissible
`env`, the substrate's step from `x₀` is within `ρ` of `πX x₀`. Proved as
`SubstratePathSim.drawn_step_near_path` at the constant path `simX.toPath`, where
`pathX (πX x₀) h 1 = πX x₀`: `step_excursion` with the macro draw equal to `h`. -/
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
      (fun j => h j + envDraw env j) x₀)) (πX x₀) ≤ ρ :=
  simX.toPath.drawn_step_near_path f D hf two_le exc epX₀ h adm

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
has no certified floor above `120` with stride bound `2 ≤ Mstride` under `SubstrateLaxSim`'s
block-start excursion**, whatever `σ`, substrate
simulation over `G240`, part simulations, certificate, radii and start: the accumulated excursion
bound and margin of `composeList_closed_lax_kernel` force `x_crit () ≤ 120`, the value of the
fully drawn step, and every step of `G240` is at least `120` (`g240_step_ge`). The value `120`
comes from `G240` alone; the proof also uses `certQ` and `initQ` to reach a guarded macro
state. Under the excursion measured against macro paths the same closed system and start have
the certified floor `191` at stride `2` (`StrideTwoWitness.three_part_stride_two_lax_kernel`). -/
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

/-! ## A stride-1 substrate simulation gives a path simulation at every positive constant block length -/

/-- A deterministic macro step `stepQ` held under one draw for `L` steps, as one macro step. -/
def heldMacro {QX Ext : Type} (stepQ : QX → (Ext → Nat) → QX) (L : Nat) :
    Process QX ((Ext → Nat) × Unit) where
  step q a q' := q' = Viability.iterMap (fun y => stepQ y a.1) L q

/-- A substrate macro process `RX` with its draw held at `hQ`: a step of `RX` under the draw
`hQ`, with `RX`'s own label. -/
def heldDraw {QX Ext BX : Type} (RX : Process QX ((Ext → Nat) × BX)) (hQ : Ext → Nat) :
    Process QX BX where
  step q b q' := RX.step q (hQ, b) q'

/-- **`L` steps of `RX` under one held draw, as one macro step** (`heldRel`): a step from `q` to
`q'` under the draw `a.1` is a trace of `heldDraw RX a.1` of length `L` from `q` to `q'`. It is
relational and reads no clock: `RX` need not be deterministic and no epoch enters. Every `heldRel`
step is a `heldMacro` step under `det` (an inclusion, `heldRel_step_heldMacro`). Equality is not
claimed: when `RX` has no step, `heldRel RX (L + 1)` has none, while `heldMacro` has a step from
every state (read off the definitions). -/
def heldRel {QX Ext BX : Type} (RX : Process QX ((Ext → Nat) × BX)) (L : Nat) :
    Process QX ((Ext → Nat) × Unit) where
  step q a q' := ∃ bs : List BX, bs.length = L ∧ Trace (heldDraw RX a.1) q bs q'

/-- **Under `det`, a trace under one held draw ends where the macro step iterated does**
(`heldDraw_trace_det`): for `RX` whose step under the draw `h` is `stepQ q h` (`det`), a trace of
`heldDraw RX hQ` of length `bs.length` from `q` ends at `stepQ · hQ` iterated `bs.length` times
from `q`. -/
theorem heldDraw_trace_det {QX Ext BX : Type} {RX : Process QX ((Ext → Nat) × BX)}
    (stepQ : QX → (Ext → Nat) → QX)
    (det : ∀ q h b q', RX.step q (h, b) q' → q' = stepQ q h) (hQ : Ext → Nat) :
    ∀ {q q' : QX} {bs : List BX}, Trace (heldDraw RX hQ) q bs q' →
      q' = Viability.iterMap (fun y => stepQ y hQ) bs.length q := by
  intro q q' bs tr
  induction tr with
  | nil _ => rfl
  | @cons q₀ q₁ _ b rest hstep _ ih =>
    exact ih.trans
      (congrArg (Viability.iterMap (fun y => stepQ y hQ) rest.length) (det q₀ hQ b q₁ hstep))

/-- **Every `heldRel` step is a `heldMacro` step under `det`** (`heldRel_step_heldMacro`):
`heldDraw_trace_det` at a trace of length `L`. -/
theorem heldRel_step_heldMacro {QX Ext BX : Type} {RX : Process QX ((Ext → Nat) × BX)}
    (stepQ : QX → (Ext → Nat) → QX)
    (det : ∀ q h b q', RX.step q (h, b) q' → q' = stepQ q h) {L : Nat} {q q' : QX}
    {a : (Ext → Nat) × Unit} (h : (heldRel RX L).step q a q') : (heldMacro stepQ L).step q a q' :=
  match h with
  | ⟨_, hlen, tr⟩ =>
    (heldDraw_trace_det stepQ det a.1 tr).trans
      (congrArg (fun m => Viability.iterMap (fun y => stepQ y a.1) m q) hlen)

/-- **Fine steps chained into one relational block step, clock-exact**
(`SubstrateLaxSim.block_chain`): for a substrate simulation at unit stride (`σ = id`), along a
fine trace `w` from `x` (in the fine epoch at `t`, within `rX` of `qX`, in the macro epoch at `t`)
whose draws stay within `rH` of one macro draw `hQ`, there is a macro state `qX'` reached from `qX`
by one `heldRel RX w.length` step under `hQ`, in the macro epoch at `t + w.length`, with the end
of `w` within the `w.length`-th iterate of `r ↦ gain r rH + ε` of `qX'`. One call of `sim_block`
per step. Neither a deterministic macro step nor a time-free epoch is a premise. -/
theorem SubstrateLaxSim.block_chain {Ext Env QX BX : Type} {G : Ext → (Ext → Nat) → Nat}
    {envDraw : Env → Ext → Nat} {jointAdm : Env → Prop} {RX : Process QX ((Ext → Nat) × BX)}
    {πX : (Ext → Nat) → QX} {MX : SlackDist QX}
    (simX : SubstrateLaxSim G envDraw jointAdm RX πX id MX) (hQ : Ext → Nat) (rH : Nat) :
    ∀ {t : Nat} {x x' : Ext → Nat} {w : List ((Ext → Nat) × Env)} {qX : QX} {rX : Nat},
      simX.EpochX t x → simX.EpochQX t qX → MX.d (πX x) qX ≤ rX →
      (∀ a, a ∈ w → ∀ j, distNat (a.1 j) (hQ j) ≤ rH) →
      Trace (SubstratePortProcess G envDraw jointAdm) x w x' →
      ∃ qX', (heldRel RX w.length).step qX (hQ, ()) qX' ∧ simX.EpochQX (t + w.length) qX' ∧
        MX.d (πX x') qX' ≤ Viability.iterMap (fun r => simX.gain r rH + simX.ε) w.length rX := by
  intro t x x' w qX rX epX epQ dX hw tr
  induction tr generalizing t qX rX with
  | nil _ => exact ⟨qX, ⟨[], rfl, .nil qX⟩, epQ, dX⟩
  | @cons x₀ x₁ _ a rest hstep _ ih =>
    have hHead : ∀ a', a' ∈ [a] → ∀ j, distNat (a'.1 j) (hQ j) ≤ rH := fun a' ha' j => by
      cases ListTests.mem_cons_iff.mp ha' with
      | inl h => rw [h]; exact hw a (ListTests.mem_cons_iff.mpr (Or.inl rfl)) j
      | inr h => exact False.elim (ListTests.not_mem_nil h)
    obtain ⟨b, q₁, st₁, epQ₁, d₁⟩ := simX.sim_block t x₀ qX hQ rX rH [a] x₁ epX epQ dX hHead
      (succ_sub_self t).symm (.cons hstep (.nil x₁))
    obtain ⟨qX', ⟨bs, hbs, trQ⟩, epQ', d'⟩ := ih (t := t + 1) (qX := q₁)
      (rX := simX.gain rX rH + simX.ε) (simX.epoch_step t x₀ a x₁ epX hstep) epQ₁ d₁
      (fun a' ha' => hw a' (ListTests.mem_cons_iff.mpr (Or.inr ha')))
    exact ⟨qX', ⟨b :: bs, congrArg (· + 1) hbs, .cons st₁ trQ⟩,
      Eq.subst (motive := fun s => simX.EpochQX s qX') (Nat.succ_add t rest.length) epQ', d'⟩

/-- **Fine blocks chained under one held draw** (`SubstrateLaxSim.held_chain`): for a substrate
simulation at unit stride (`σ = id`) whose macro is the deterministic step `stepQ` and whose macro
epoch does not read time, along a fine trace whose draws stay within `rH` of one macro draw `hQ`,
the fine state stays within the `w.length`-th iterate of `r ↦ gain r rH + ε` of the macro state
`stepQ` reaches under `hQ` in as many steps, and that macro state is in the epoch. The case of
`SubstrateLaxSim.block_chain`: under `det` its `heldRel` step is the iterated step
(`heldRel_step_heldMacro`, through `heldDraw_trace_det`), and `epochQX_free` moves its epoch from
`t + w.length` back to `t`. -/
theorem SubstrateLaxSim.held_chain {Ext Env QX BX : Type} {G : Ext → (Ext → Nat) → Nat}
    {envDraw : Env → Ext → Nat} {jointAdm : Env → Prop} {RX : Process QX ((Ext → Nat) × BX)}
    {πX : (Ext → Nat) → QX} {MX : SlackDist QX}
    (simX : SubstrateLaxSim G envDraw jointAdm RX πX id MX)
    (stepQ : QX → (Ext → Nat) → QX)
    (det : ∀ q h b q', RX.step q (h, b) q' → q' = stepQ q h)
    (epochQX_free : ∀ k k' q, simX.EpochQX k q → simX.EpochQX k' q)
    (hQ : Ext → Nat) (rH : Nat) :
    ∀ {t : Nat} {x x' : Ext → Nat} {w : List ((Ext → Nat) × Env)} {qX : QX} {rX : Nat},
      simX.EpochX t x → simX.EpochQX t qX → MX.d (πX x) qX ≤ rX →
      (∀ a, a ∈ w → ∀ j, distNat (a.1 j) (hQ j) ≤ rH) →
      Trace (SubstratePortProcess G envDraw jointAdm) x w x' →
      simX.EpochQX t (Viability.iterMap (fun y => stepQ y hQ) w.length qX) ∧
        MX.d (πX x') (Viability.iterMap (fun y => stepQ y hQ) w.length qX) ≤
          Viability.iterMap (fun r => simX.gain r rH + simX.ε) w.length rX :=
  fun epX epQ dX hw tr =>
    match simX.block_chain hQ rH epX epQ dX hw tr with
    | ⟨_, hrel, epQ', d'⟩ =>
      have e := heldRel_step_heldMacro stepQ det hrel
      ⟨epochQX_free _ _ _ (Eq.subst (motive := simX.EpochQX _) e epQ'),
        Eq.subst (motive := fun z => MX.d (πX _) z ≤ _) e d'⟩

/-- An open part meets the held-step block when every macro transition takes the given step and its
macro epoch is time-free and preserved by that step. -/
structure OpenSubLaxSim.HeldStep {S Obs Dist Int Ext QX QA BA : Type}
    {C : OpenComposition.OpenComponent S Obs Dist Int Ext}
    {tol : Obs × Bool → Dist → Prop} {obs : (Ext → Nat) → Obs} {RA : Process QA (QX × BA)}
    {πA : S → QA} {drawQA : QA → Ext → Nat} {σ : Nat → Nat} {MA : SlackDist QA}
    {MX : SlackDist QX} {πX : (Ext → Nat) → QX} {EpochX : Nat → (Ext → Nat) → Prop}
    {EpochQX : Nat → QX → Prop}
    (simA : OpenSubLaxSim C tol obs RA πA drawQA σ MA MX πX EpochX EpochQX)
    (stepA : QA → QX → QA) : Prop where
  det : ∀ q qX b q', RA.step q (qX, b) q' → q' = stepA q qX
  epochQ_free : ∀ k k' q, simA.EpochQ k q → simA.EpochQ k' q
  epochQ_step : ∀ k q qX, simA.EpochQ k q → simA.EpochQ k (stepA q qX)

/-- A substrate meets the held-step block when every macro transition takes the given step under
its draw and its macro epoch is time-free and preserved by that step. -/
structure SubstrateLaxSim.HeldStep {Ext Env QX BX : Type} {G : Ext → (Ext → Nat) → Nat}
    {envDraw : Env → Ext → Nat} {jointAdm : Env → Prop} {RX : Process QX ((Ext → Nat) × BX)}
    {πX : (Ext → Nat) → QX} {σ : Nat → Nat} {MX : SlackDist QX}
    (simX : SubstrateLaxSim G envDraw jointAdm RX πX σ MX)
    (stepQ : QX → (Ext → Nat) → QX) : Prop where
  det : ∀ q h b q', RX.step q (h, b) q' → q' = stepQ q h
  epochQX_free : ∀ k k' q, simX.EpochQX k q → simX.EpochQX k' q
  epochQ_step : ∀ k q h, simX.EpochQX k q → simX.EpochQX k (stepQ q h)

/-- For a unit-stride substrate with a held step, iterating that step under one draw gives a
substrate path simulation in blocks of `n + 1`. -/
def SubstrateLaxSim.HeldStep.coarsenPath {Ext Env QX BX : Type} {G : Ext → (Ext → Nat) → Nat}
    {envDraw : Env → Ext → Nat} {jointAdm : Env → Prop} {RX : Process QX ((Ext → Nat) × BX)}
    {πX : (Ext → Nat) → QX} {MX : SlackDist QX}
    {simX : SubstrateLaxSim G envDraw jointAdm RX πX id MX}
    {stepQ : QX → (Ext → Nat) → QX}
    (held : simX.HeldStep stepQ)
    (n : Nat) :
    SubstratePathSim G envDraw jointAdm (heldMacro stepQ (n + 1)) πX (fun k => (n + 1) * k) MX where
  EpochX := simX.EpochX
  EpochQX := simX.EpochQX
  epoch_step := simX.epoch_step
  epoch_proj k x ep := held.epochQX_free _ k _ (simX.epoch_proj ((n + 1) * k) x ep)
  gain rX rH := simX.gain (Viability.iterMap (fun r => simX.gain r rH + simX.ε) n rX) rH
  gain_mono {rX₁ rX₂ rH₁ rH₂} hX hH :=
    simX.gain_mono
      (iterMap_le_iterMap (f := fun r => simX.gain r rH₁ + simX.ε)
        (g := fun r => simX.gain r rH₂ + simX.ε)
        (fun r => Nat.add_le_add_right (simX.gain_mono (Nat.le_refl r) hH) simX.ε)
        (fun h => Nat.add_le_add_right (simX.gain_mono h (Nat.le_refl rH₂)) simX.ε) n hX) hH
  ε := simX.ε
  β rX rH := CoreHelpers.natMax rX (simX.gain rX rH + simX.ε)
  β_mono hX hH :=
    CoreHelpers.natMax_le (Nat.le_trans hX (CoreHelpers.le_natMax_left _ _))
      (Nat.le_trans (Nat.add_le_add_right (simX.gain_mono hX hH) simX.ε)
        (CoreHelpers.le_natMax_right _ _))
  β_ge_left _ _ := CoreHelpers.le_natMax_left _ _
  η := 0
  sim_block k x qX hQ rX rH wX x' epX epQX dX hwX hlen trX := by
    have hL : wX.length = n + 1 :=
      hlen.trans ((congrArg (· - (n + 1) * k) (Nat.mul_succ (n + 1) k)).trans
        (Naturals.add_sub_cancel_left ((n + 1) * k) (n + 1)))
    have c := simX.held_chain stepQ held.det held.epochQX_free hQ rH (t := (n + 1) * k) epX
      (held.epochQX_free _ _ _ epQX) dX hwX trX
    rw [hL] at c
    refine ⟨(), Viability.iterMap (fun y => stepQ y hQ) (n + 1) qX, rfl,
      held.epochQX_free _ (k + 1) _ c.1, ?_⟩
    exact Nat.le_trans c.2
      (Nat.le_of_eq (Viability.iterMap_succ_apply (fun r => simX.gain r rH + simX.ε) n rX))
  pathX qX hQ i := Viability.iterMap (fun y => stepQ y hQ) i qX
  path_zero _ _ := rfl
  path_step _ x qX hQ rX rH i t h env x' epX epQX dX dH hstep := by
    have epP : ∀ (i : Nat) (q : QX), simX.EpochQX t q →
        simX.EpochQX t (Viability.iterMap (fun y => stepQ y hQ) i q) := by
      intro i
      induction i with
      | zero => intro q hq; exact hq
      | succ i ih => intro q hq; exact ih (stepQ q hQ) (held.epochQ_step t q hQ hq)
    obtain ⟨b, q₁, st₁, _, d₁⟩ := simX.sim_block t x
      (Viability.iterMap (fun y => stepQ y hQ) i qX) hQ rX rH [(h, env)] x' epX
      (epP i qX (held.epochQX_free _ t _ epQX)) dX
      (fun a ha j => by
        cases ListTests.mem_cons_iff.mp ha with
        | inl e => rw [e]; exact dH j
        | inr e => exact False.elim (ListTests.not_mem_nil e))
      (succ_sub_self t).symm (.cons hstep (.nil x'))
    have e₁ : q₁ = Viability.iterMap (fun y => stepQ y hQ) (i + 1) qX :=
      (held.det _ hQ b q₁ st₁).trans
        (Viability.iterMap_succ_apply (fun y => stepQ y hQ) i qX).symm
    rw [e₁] at d₁
    exact Nat.le_trans d₁ (Nat.le_trans (CoreHelpers.le_natMax_right _ _) (Nat.le_add_right _ 0))

/-- **A stride-1 substrate simulation read in blocks of `n + 1` steps** (`SubstrateLaxSim.coarsenPath`):
from a lax simulation `simX` of a substrate at unit stride (`σ = id`) whose macro transitions agree
with `stepQ` (`det`), whose macro epoch does not read time (`epochQX_free`) and whose macro
step keeps the macro epoch (`epochQ_step`), the substrate has a path simulation at block stride
`n + 1` (`σ k = (n + 1) k`) onto `stepQ` held under one draw for `n + 1` steps (`heldMacro`): the
path is `stepQ` iterated under the held draw; one step along it is within `max rX (gain rX rH + ε)`
(one call of `sim_block`: the slack sits inside the excursion max, `η = 0`); a block is within the
`n + 1`-th iterate of `r ↦ gain r rH + ε` (`held_chain`). At offset `i`, `path_step` bounds the
distance from the projected fine successor to the held-draw path at offset `i + 1`. The block-start
margin result for `2 ≤ Mstride` is `closed_margin_drawn_step`. `StrideTwoWitness.simX240x2`
is the coarsening of `simX240` at `n = 1`. -/
def SubstrateLaxSim.coarsenPath {Ext Env QX BX : Type} {G : Ext → (Ext → Nat) → Nat}
    {envDraw : Env → Ext → Nat} {jointAdm : Env → Prop} {RX : Process QX ((Ext → Nat) × BX)}
    {πX : (Ext → Nat) → QX} {MX : SlackDist QX}
    (simX : SubstrateLaxSim G envDraw jointAdm RX πX id MX)
    (stepQ : QX → (Ext → Nat) → QX)
    (det : ∀ q h b q', RX.step q (h, b) q' → q' = stepQ q h)
    (epochQX_free : ∀ k k' q, simX.EpochQX k q → simX.EpochQX k' q)
    (epochQ_step : ∀ k q h, simX.EpochQX k q → simX.EpochQX k (stepQ q h))
    (n : Nat) :
    SubstratePathSim G envDraw jointAdm (heldMacro stepQ (n + 1)) πX (fun k => (n + 1) * k) MX :=
  (⟨det, epochQX_free, epochQ_step⟩ : simX.HeldStep stepQ).coarsenPath n

/-- **At block length `1` the coarsened gain is the fine gain** (`coarsenPath_gain_one`), by `rfl`. -/
theorem SubstrateLaxSim.coarsenPath_gain_one {Ext Env QX BX : Type} {G : Ext → (Ext → Nat) → Nat}
    {envDraw : Env → Ext → Nat} {jointAdm : Env → Prop} {RX : Process QX ((Ext → Nat) × BX)}
    {πX : (Ext → Nat) → QX} {MX : SlackDist QX}
    (simX : SubstrateLaxSim G envDraw jointAdm RX πX id MX)
    (stepQ : QX → (Ext → Nat) → QX)
    (det : ∀ q h b q', RX.step q (h, b) q' → q' = stepQ q h)
    (epochQX_free : ∀ k k' q, simX.EpochQX k q → simX.EpochQX k' q)
    (epochQ_step : ∀ k q h, simX.EpochQX k q → simX.EpochQX k (stepQ q h)) (rX rH : Nat) :
    (simX.coarsenPath stepQ det epochQX_free epochQ_step 0).gain rX rH =
      simX.gain rX rH := rfl

/-- A deterministic component macro step `stepA` held at one substrate macro value for `L` steps,
as one macro step. -/
def heldMacroOpen {QA QX : Type} (stepA : QA → QX → QA) (L : Nat) : Process QA (QX × Unit) where
  step q a q' := q' = Viability.iterMap (fun y => stepA y a.1) L q

/-- **Fine blocks of an open component chained under one substrate macro value**
(`OpenSubLaxSim.held_chain`): for an open lax simulation at unit stride whose macro is the
deterministic step `stepA` and whose epochs (its own macro epoch and the substrate's fine and macro
epochs) do not read time, along a port trace whose substrate values stay in the epoch and within
`rX` of one substrate macro value `qX`, the state stays within the `w.length`-th iterate of
`r ↦ gain r rX + ε` of the macro state `stepA` reaches at `qX` in as many steps. One call of
`sim_block` per step; the substrate epoch read at the exact time is what time-free epochs supply. -/
theorem OpenSubLaxSim.held_chain {S Obs Dist Int Ext QX QA BA : Type}
    {C : OpenComposition.OpenComponent S Obs Dist Int Ext}
    {tol : Obs × Bool → Dist → Prop} {obs : (Ext → Nat) → Obs} {RA : Process QA (QX × BA)}
    {πA : S → QA} {drawQA : QA → Ext → Nat} {MA : SlackDist QA} {MX : SlackDist QX}
    {πX : (Ext → Nat) → QX} {EpochX : Nat → (Ext → Nat) → Prop} {EpochQX : Nat → QX → Prop}
    (simA : OpenSubLaxSim C tol obs RA πA drawQA id MA MX πX EpochX EpochQX)
    (stepA : QA → QX → QA)
    (det : ∀ q qX b q', RA.step q (qX, b) q' → q' = stepA q qX)
    (epochX_free : ∀ t t' x, EpochX t x → EpochX t' x)
    (epochQX_free : ∀ k k' q, EpochQX k q → EpochQX k' q)
    (epochQ_free : ∀ k k' q, simA.EpochQ k q → simA.EpochQ k' q)
    (qX : QX) (rX : Nat) :
    ∀ {t : Nat} {s s' : S} {w : List ((Ext → Nat) × Bool × Dist)} {q : QA} {r : Nat},
      simA.Epoch t s → simA.EpochQ t q → EpochQX t qX → MA.d (πA s) q ≤ r →
      (∀ a, a ∈ w → (∃ t', EpochX t' a.1) ∧ MX.d (πX a.1) qX ≤ rX) →
      Trace (OpenPortProcess C tol obs) s w s' →
      simA.EpochQ t (Viability.iterMap (fun y => stepA y qX) w.length q) ∧
        MA.d (πA s') (Viability.iterMap (fun y => stepA y qX) w.length q) ≤
          Viability.iterMap (fun r => simA.gain r rX + simA.ε) w.length r := by
  intro t s s' w q r ep epQ epQX d hw tr
  induction tr generalizing t q r with
  | nil _ => exact ⟨epQ, d⟩
  | @cons s₀ s₁ _ a rest hstep _ ih =>
    have hA := hw a (ListTests.mem_cons_iff.mpr (Or.inl rfl))
    have hHead : ∀ a', a' ∈ [a] → (∃ t', EpochX t' a'.1) ∧ MX.d (πX a'.1) qX ≤ rX :=
      fun a' ha' => by
        cases ListTests.mem_cons_iff.mp ha' with
        | inl h => rw [h]; exact hA
        | inr h => exact False.elim (ListTests.not_mem_nil h)
    obtain ⟨b, q₁, st₁, epQ₁, d₁⟩ := simA.sim_block t s₀ q qX r rX [a] s₁ ep epQ epQX d hHead
      (succ_sub_self t).symm (.cons hstep (.nil s₁))
    have e₁ : q₁ = stepA q qX := det q qX b q₁ st₁
    rw [e₁] at epQ₁ d₁
    obtain ⟨t', epX'⟩ := hA.1
    have r' := ih (t := t + 1) (q := stepA q qX) (r := simA.gain r rX + simA.ε)
      (simA.epoch_step t s₀ a s₁ ep (epochX_free t' t _ epX') hstep) epQ₁
      (epochQX_free _ _ _ epQX) d₁
      (fun a' ha' => hw a' (ListTests.mem_cons_iff.mpr (Or.inr ha')))
    exact ⟨epochQ_free _ t _ r'.1, r'.2⟩

/-- For a unit-stride open part with a held step, if both substrate epochs are time-independent,
iterating the step at one substrate macro value gives an open path simulation in blocks of `n + 1`. -/
def OpenSubLaxSim.HeldStep.coarsenPath {S Obs Dist Int Ext QX QA BA : Type}
    {C : OpenComposition.OpenComponent S Obs Dist Int Ext}
    {tol : Obs × Bool → Dist → Prop} {obs : (Ext → Nat) → Obs} {RA : Process QA (QX × BA)}
    {πA : S → QA} {drawQA : QA → Ext → Nat} {MA : SlackDist QA} {MX : SlackDist QX}
    {πX : (Ext → Nat) → QX} {EpochX : Nat → (Ext → Nat) → Prop} {EpochQX : Nat → QX → Prop}
    {simA : OpenSubLaxSim C tol obs RA πA drawQA id MA MX πX EpochX EpochQX}
    {stepA : QA → QX → QA}
    (held : simA.HeldStep stepA)
    (epochX_free : ∀ t t' x, EpochX t x → EpochX t' x)
    (epochQX_free : ∀ k k' q, EpochQX k q → EpochQX k' q)
    (n : Nat) :
    OpenSubPathSim C tol obs (heldMacroOpen stepA (n + 1)) πA drawQA (fun k => (n + 1) * k) MA MX
      πX EpochX EpochQX where
  Epoch := simA.Epoch
  EpochQ := simA.EpochQ
  epoch_step := simA.epoch_step
  epoch_proj k s ep := held.epochQ_free _ k _ (simA.epoch_proj ((n + 1) * k) s ep)
  gain r rX := simA.gain (Viability.iterMap (fun r => simA.gain r rX + simA.ε) n r) rX
  gain_mono {r₁ r₂ rX₁ rX₂} hr hX :=
    simA.gain_mono
      (iterMap_le_iterMap (f := fun r => simA.gain r rX₁ + simA.ε)
        (g := fun r => simA.gain r rX₂ + simA.ε)
        (fun r => Nat.add_le_add_right (simA.gain_mono (Nat.le_refl r) hX) simA.ε)
        (fun h => Nat.add_le_add_right (simA.gain_mono h (Nat.le_refl rX₂)) simA.ε) n hr) hX
  ε := simA.ε
  β r rX := CoreHelpers.natMax r (simA.gain r rX + simA.ε)
  β_mono hr hX :=
    CoreHelpers.natMax_le (Nat.le_trans hr (CoreHelpers.le_natMax_left _ _))
      (Nat.le_trans (Nat.add_le_add_right (simA.gain_mono hr hX) simA.ε)
        (CoreHelpers.le_natMax_right _ _))
  β_ge_left _ _ := CoreHelpers.le_natMax_left _ _
  η := 0
  drawMod := simA.drawMod
  drawMod_mono := simA.drawMod_mono
  draw_lip := simA.draw_lip
  sim_block k s q qX r rX w s' ep epQ epQX d hw hlen tr := by
    have hL : w.length = n + 1 :=
      hlen.trans ((congrArg (· - (n + 1) * k) (Nat.mul_succ (n + 1) k)).trans
        (Naturals.add_sub_cancel_left ((n + 1) * k) (n + 1)))
    have c := simA.held_chain stepA held.det epochX_free epochQX_free held.epochQ_free qX rX
      (t := (n + 1) * k) ep (held.epochQ_free _ _ _ epQ) (epochQX_free _ _ _ epQX) d hw tr
    rw [hL] at c
    refine ⟨(), Viability.iterMap (fun y => stepA y qX) (n + 1) q, rfl,
      held.epochQ_free _ (k + 1) _ c.1, ?_⟩
    exact Nat.le_trans c.2
      (Nat.le_of_eq (Viability.iterMap_succ_apply (fun r => simA.gain r rX + simA.ε) n r))
  pathA q qX i := Viability.iterMap (fun y => stepA y qX) i q
  path_zero _ _ := rfl
  path_step _ s q qX r rX i t xSub al d s' ep epX epQ epQX dA dX hstep := by
    have epP : ∀ (i : Nat) (q : QA), simA.EpochQ t q →
        simA.EpochQ t (Viability.iterMap (fun y => stepA y qX) i q) := by
      intro i
      induction i with
      | zero => intro q hq; exact hq
      | succ i ih => intro q hq; exact ih (stepA q qX) (held.epochQ_step t q qX hq)
    obtain ⟨b, q₁, st₁, _, d₁⟩ := simA.sim_block t s
      (Viability.iterMap (fun y => stepA y qX) i q) qX r rX [(xSub, al, d)] s' ep
      (epP i q (held.epochQ_free _ t _ epQ)) (epochQX_free _ t _ epQX) dA
      (fun a ha => by
        cases ListTests.mem_cons_iff.mp ha with
        | inl e => rw [e]; exact ⟨⟨t, epX⟩, dX⟩
        | inr e => exact False.elim (ListTests.not_mem_nil e))
      (succ_sub_self t).symm (.cons hstep (.nil s'))
    have e₁ : q₁ = Viability.iterMap (fun y => stepA y qX) (i + 1) q :=
      (held.det _ qX b q₁ st₁).trans
        (Viability.iterMap_succ_apply (fun y => stepA y qX) i q).symm
    rw [e₁] at d₁
    exact Nat.le_trans d₁ (Nat.le_trans (CoreHelpers.le_natMax_right _ _) (Nat.le_add_right _ 0))

/-- **A stride-1 open lax simulation read in blocks of `n + 1` steps** (`OpenSubLaxSim.coarsenPath`):
from an open lax simulation `simA` at unit stride whose macro transitions agree with `stepA`
(`det`), whose macro epoch and the substrate's fine and macro epochs do not read time, and whose
macro step keeps its macro epoch (`epochQ_step`), the component has an open path simulation at
block stride `n + 1` onto `stepA` held at the block-start substrate macro value for `n + 1` steps
(`heldMacroOpen`): the path is `stepA` iterated at that value; one step along it is within
`max r (gain r rX + ε)` (one call of `sim_block`: the slack sits inside the excursion max,
`η = 0`); a block is within the `n + 1`-th iterate of
`r ↦ gain r rX + ε` (`OpenSubLaxSim.held_chain`). Epochs, draw modulus and its Lipschitz bound are
`simA`'s. In `held_chain`, `epochX_free` moves a letter's fine substrate epoch witness to the
current step time, and `epochQX_free` moves the held substrate macro epoch witness between times.
`StrideTwoWitness.partPathSim` is its case at `partSim`, `n = 1`. -/
def OpenSubLaxSim.coarsenPath {S Obs Dist Int Ext QX QA BA : Type}
    {C : OpenComposition.OpenComponent S Obs Dist Int Ext}
    {tol : Obs × Bool → Dist → Prop} {obs : (Ext → Nat) → Obs} {RA : Process QA (QX × BA)}
    {πA : S → QA} {drawQA : QA → Ext → Nat} {MA : SlackDist QA} {MX : SlackDist QX}
    {πX : (Ext → Nat) → QX} {EpochX : Nat → (Ext → Nat) → Prop} {EpochQX : Nat → QX → Prop}
    (simA : OpenSubLaxSim C tol obs RA πA drawQA id MA MX πX EpochX EpochQX)
    (stepA : QA → QX → QA)
    (det : ∀ q qX b q', RA.step q (qX, b) q' → q' = stepA q qX)
    (epochX_free : ∀ t t' x, EpochX t x → EpochX t' x)
    (epochQX_free : ∀ k k' q, EpochQX k q → EpochQX k' q)
    (epochQ_free : ∀ k k' q, simA.EpochQ k q → simA.EpochQ k' q)
    (epochQ_step : ∀ k q qX, simA.EpochQ k q → simA.EpochQ k (stepA q qX))
    (n : Nat) :
    OpenSubPathSim C tol obs (heldMacroOpen stepA (n + 1)) πA drawQA (fun k => (n + 1) * k) MA MX
      πX EpochX EpochQX :=
  (⟨det, epochQ_free, epochQ_step⟩ : simA.HeldStep stepA).coarsenPath epochX_free epochQX_free n

/-! ## Absorption of a coarsening: per part and at the closing -/

/-- **A coarsened substrate simulation absorbs at `Δ` exactly when its source does**
(`SubstrateLaxSim.coarsenPath_absorb_iff`): at every draw radius `rH`, the block gain of
`SubstrateLaxSim.coarsenPath` at `n` plus its slack is at most `Δ` exactly when the fine gain plus
slack is. The coarsened `gain Δ rH + ε` is the `n + 1`-th iterate of `r ↦ gain r rH + ε` from `Δ`
(`Viability.iterMap_succ_apply`), so this is `iterMap_absorb_iff` at that monotone map. It is about
absorption only. -/
theorem SubstrateLaxSim.coarsenPath_absorb_iff {Ext Env QX BX : Type}
    {G : Ext → (Ext → Nat) → Nat} {envDraw : Env → Ext → Nat}
    {jointAdm : Env → Prop} {RX : Process QX ((Ext → Nat) × BX)} {πX : (Ext → Nat) → QX}
    {MX : SlackDist QX}
    (simX : SubstrateLaxSim G envDraw jointAdm RX πX id MX) (stepQ : QX → (Ext → Nat) → QX)
    (det : ∀ q h b q', RX.step q (h, b) q' → q' = stepQ q h)
    (epochQX_free : ∀ k k' q, simX.EpochQX k q → simX.EpochQX k' q)
    (epochQ_step : ∀ k q h, simX.EpochQX k q → simX.EpochQX k (stepQ q h)) (n Δ rH : Nat) :
    (simX.coarsenPath stepQ det epochQX_free epochQ_step n).gain Δ rH +
        (simX.coarsenPath stepQ det epochQX_free epochQ_step n).ε ≤ Δ ↔
      simX.gain Δ rH + simX.ε ≤ Δ :=
  have mono : ∀ {a b : Nat}, a ≤ b → simX.gain a rH + simX.ε ≤ simX.gain b rH + simX.ε :=
    fun le => Nat.add_le_add_right (simX.gain_mono le (Nat.le_refl rH)) simX.ε
  have e := Viability.iterMap_succ_apply (fun r => simX.gain r rH + simX.ε) n Δ
  ⟨fun h => (iterMap_absorb_iff (g := fun r => simX.gain r rH + simX.ε) mono n Δ).mp
      (Nat.le_trans (Nat.le_of_eq e) h),
   fun h => Nat.le_trans (Nat.le_of_eq e.symm)
      ((iterMap_absorb_iff (g := fun r => simX.gain r rH + simX.ε) mono n Δ).mpr h)⟩

/-- **With a slack `c ≤ 1`, a coarsened substrate simulation absorbing at `Δ` gives its source
absorbing at `Δ`** (`SubstrateLaxSim.coarsenPath_absorb_slack`): `iterMap_absorb_slack` at the
map `r ↦ gain r rH + ε`. At `c = 2` the law behind it fails (`slack_two_contrast`). -/
theorem SubstrateLaxSim.coarsenPath_absorb_slack {Ext Env QX BX : Type}
    {G : Ext → (Ext → Nat) → Nat} {envDraw : Env → Ext → Nat}
    {jointAdm : Env → Prop} {RX : Process QX ((Ext → Nat) × BX)} {πX : (Ext → Nat) → QX}
    {MX : SlackDist QX}
    (simX : SubstrateLaxSim G envDraw jointAdm RX πX id MX) (stepQ : QX → (Ext → Nat) → QX)
    (det : ∀ q h b q', RX.step q (h, b) q' → q' = stepQ q h)
    (epochQX_free : ∀ k k' q, simX.EpochQX k q → simX.EpochQX k' q)
    (epochQ_step : ∀ k q h, simX.EpochQX k q → simX.EpochQX k (stepQ q h)) (n Δ rH : Nat)
    (c : Nat) (hc : c ≤ 1) :
    (simX.coarsenPath stepQ det epochQX_free epochQ_step n).gain Δ rH + simX.ε + c ≤ Δ →
      simX.gain Δ rH + simX.ε + c ≤ Δ := fun h =>
  iterMap_absorb_slack (g := fun r => simX.gain r rH + simX.ε)
    (fun le => Nat.add_le_add_right (simX.gain_mono le (Nat.le_refl rH)) simX.ε) n Δ c hc
    (Nat.le_trans
      (Nat.add_le_add_right
        (Nat.le_of_eq (Viability.iterMap_succ_apply (fun r => simX.gain r rH + simX.ε) n Δ)) c)
      h)

/-- **A coarsened open part absorbs at `Δ` exactly when its source does**
(`OpenSubLaxSim.coarsenPath_absorb_iff`): at every substrate radius `rX`, the block gain of
`OpenSubLaxSim.coarsenPath` at `n` plus its slack is at most `Δ` exactly when the fine gain plus
slack is; `iterMap_absorb_iff` at the monotone map `r ↦ gain r rX + ε`. It is about absorption
only. -/
theorem OpenSubLaxSim.coarsenPath_absorb_iff {S Obs Dist Int Ext QX QA BA : Type}
    {C : OpenComposition.OpenComponent S Obs Dist Int Ext}
    {tol : Obs × Bool → Dist → Prop} {obs : (Ext → Nat) → Obs} {RA : Process QA (QX × BA)}
    {πA : S → QA} {drawQA : QA → Ext → Nat} {MA : SlackDist QA} {MX : SlackDist QX}
    {πX : (Ext → Nat) → QX} {EpochX : Nat → (Ext → Nat) → Prop} {EpochQX : Nat → QX → Prop}
    (simA : OpenSubLaxSim C tol obs RA πA drawQA id MA MX πX EpochX EpochQX)
    (stepA : QA → QX → QA)
    (det : ∀ q qX b q', RA.step q (qX, b) q' → q' = stepA q qX)
    (epochX_free : ∀ t t' x, EpochX t x → EpochX t' x)
    (epochQX_free : ∀ k k' q, EpochQX k q → EpochQX k' q)
    (epochQ_free : ∀ k k' q, simA.EpochQ k q → simA.EpochQ k' q)
    (epochQ_step : ∀ k q qX, simA.EpochQ k q → simA.EpochQ k (stepA q qX)) (n Δ rX : Nat) :
    (simA.coarsenPath stepA det epochX_free epochQX_free epochQ_free epochQ_step n).gain Δ rX +
        (simA.coarsenPath stepA det epochX_free epochQX_free epochQ_free epochQ_step n).ε ≤ Δ ↔
      simA.gain Δ rX + simA.ε ≤ Δ :=
  have mono : ∀ {a b : Nat}, a ≤ b → simA.gain a rX + simA.ε ≤ simA.gain b rX + simA.ε :=
    fun le => Nat.add_le_add_right (simA.gain_mono le (Nat.le_refl rX)) simA.ε
  have e := Viability.iterMap_succ_apply (fun r => simA.gain r rX + simA.ε) n Δ
  ⟨fun h => (iterMap_absorb_iff (g := fun r => simA.gain r rX + simA.ε) mono n Δ).mp
      (Nat.le_trans (Nat.le_of_eq e) h),
   fun h => Nat.le_trans (Nat.le_of_eq e.symm)
      ((iterMap_absorb_iff (g := fun r => simA.gain r rX + simA.ε) mono n Δ).mpr h)⟩

/-- **With a slack `c ≤ 1`, a coarsened open part absorbing at `Δ` gives its source absorbing at
`Δ`** (`OpenSubLaxSim.coarsenPath_absorb_slack`): `iterMap_absorb_slack` at the map
`r ↦ gain r rX + ε`. -/
theorem OpenSubLaxSim.coarsenPath_absorb_slack {S Obs Dist Int Ext QX QA BA : Type}
    {C : OpenComposition.OpenComponent S Obs Dist Int Ext}
    {tol : Obs × Bool → Dist → Prop} {obs : (Ext → Nat) → Obs} {RA : Process QA (QX × BA)}
    {πA : S → QA} {drawQA : QA → Ext → Nat} {MA : SlackDist QA} {MX : SlackDist QX}
    {πX : (Ext → Nat) → QX} {EpochX : Nat → (Ext → Nat) → Prop} {EpochQX : Nat → QX → Prop}
    (simA : OpenSubLaxSim C tol obs RA πA drawQA id MA MX πX EpochX EpochQX)
    (stepA : QA → QX → QA)
    (det : ∀ q qX b q', RA.step q (qX, b) q' → q' = stepA q qX)
    (epochX_free : ∀ t t' x, EpochX t x → EpochX t' x)
    (epochQX_free : ∀ k k' q, EpochQX k q → EpochQX k' q)
    (epochQ_free : ∀ k k' q, simA.EpochQ k q → simA.EpochQ k' q)
    (epochQ_step : ∀ k q qX, simA.EpochQ k q → simA.EpochQ k (stepA q qX)) (n Δ rX : Nat)
    (c : Nat) (hc : c ≤ 1) :
    (simA.coarsenPath stepA det epochX_free epochQX_free epochQ_free epochQ_step n).gain Δ rX +
        simA.ε + c ≤ Δ →
      simA.gain Δ rX + simA.ε + c ≤ Δ := fun h =>
  iterMap_absorb_slack (g := fun r => simA.gain r rX + simA.ε)
    (fun le => Nat.add_le_add_right (simA.gain_mono le (Nat.le_refl rX)) simA.ε) n Δ c hc
    (Nat.le_trans
      (Nat.add_le_add_right
        (Nat.le_of_eq (Viability.iterMap_succ_apply (fun r => simA.gain r rX + simA.ε) n Δ)) c)
      h)

/-! ## Domination by the coarsening formula -/

/-- **An open path simulation within the coarsening of a unit-stride part**
(`OpenSubPathSim.CoarseLe`): `sim'` (an open path simulation of the same component, with any macro
process, projection, macro draw, metric and stride) has every modulus a closing reads at most the
modulus `OpenSubLaxSim.coarsenPath` gives the unit-stride part `sim` at block length `n + 1`:
gain at most `gain (iterMap (r ↦ gain r rX + ε) n r) rX`, slack at most `ε`, one-step path bound
`β r rX + η` at most `max r (gain r rX + ε)`, draw modulus at most `drawMod`. The comparison is to
the coarsening's formula, not to a coarsened simulation, so no deterministic macro step or
time-free epoch of `sim` is asked. The fields are about moduli only. -/
structure OpenSubPathSim.CoarseLe {S Obs Dist Int Ext QX QA QA' BA BA' : Type}
    {C : OpenComposition.OpenComponent S Obs Dist Int Ext}
    {tol : Obs × Bool → Dist → Prop} {obs : (Ext → Nat) → Obs}
    {RA : Process QA (QX × BA)} {RA' : Process QA' (QX × BA')}
    {πA : S → QA} {πA' : S → QA'} {drawQA : QA → Ext → Nat} {drawQA' : QA' → Ext → Nat}
    {σ' : Nat → Nat} {MA : SlackDist QA} {MA' : SlackDist QA'} {MX : SlackDist QX}
    {πX : (Ext → Nat) → QX} {EpochX : Nat → (Ext → Nat) → Prop} {EpochQX : Nat → QX → Prop}
    (sim' : OpenSubPathSim C tol obs RA' πA' drawQA' σ' MA' MX πX EpochX EpochQX)
    (sim : OpenSubLaxSim C tol obs RA πA drawQA id MA MX πX EpochX EpochQX) (n : Nat) : Prop where
  gain_le : ∀ r rX, sim'.gain r rX ≤
    sim.gain (Viability.iterMap (fun r => sim.gain r rX + sim.ε) n r) rX
  ε_le : sim'.ε ≤ sim.ε
  excursion_le : ∀ r rX, sim'.β r rX + sim'.η ≤ CoreHelpers.natMax r (sim.gain r rX + sim.ε)
  drawMod_le : ∀ r, sim'.drawMod r ≤ sim.drawMod r

/-- The path gain bounds the unit coarsening formula from above at block length n + 1.
The path slack and draw modulus also bound their unit counterparts from above. -/
structure OpenSubPathSim.CoarseGe {S Obs Dist Int Ext QX QA QA' BA BA' : Type}
    {C : OpenComposition.OpenComponent S Obs Dist Int Ext}
    {tol : Obs × Bool → Dist → Prop} {obs : (Ext → Nat) → Obs}
    {RA : Process QA (QX × BA)} {RA' : Process QA' (QX × BA')}
    {πA : S → QA} {πA' : S → QA'} {drawQA : QA → Ext → Nat} {drawQA' : QA' → Ext → Nat}
    {σ' : Nat → Nat} {MA : SlackDist QA} {MA' : SlackDist QA'} {MX : SlackDist QX}
    {πX : (Ext → Nat) → QX} {EpochX : Nat → (Ext → Nat) → Prop} {EpochQX : Nat → QX → Prop}
    (sim' : OpenSubPathSim C tol obs RA' πA' drawQA' σ' MA' MX πX EpochX EpochQX)
    (sim : OpenSubLaxSim C tol obs RA πA drawQA id MA MX πX EpochX EpochQX) (n : Nat) : Prop where
  gain_ge : ∀ r rX,
    sim.gain (Viability.iterMap (fun r => sim.gain r rX + sim.ε) n r) rX ≤ sim'.gain r rX
  ε_ge : sim.ε ≤ sim'.ε
  drawMod_ge : ∀ r, sim.drawMod r ≤ sim'.drawMod r

/-- With time-independent substrate epochs, the held-step path satisfies the lower coarsening
comparison at every block length `n + 1`. -/
theorem OpenSubLaxSim.HeldStep.coarseGe {S Obs Dist Int Ext QX QA BA : Type}
    {C : OpenComposition.OpenComponent S Obs Dist Int Ext}
    {tol : Obs × Bool → Dist → Prop} {obs : (Ext → Nat) → Obs} {RA : Process QA (QX × BA)}
    {πA : S → QA} {drawQA : QA → Ext → Nat} {MA : SlackDist QA} {MX : SlackDist QX}
    {πX : (Ext → Nat) → QX} {EpochX : Nat → (Ext → Nat) → Prop} {EpochQX : Nat → QX → Prop}
    {simA : OpenSubLaxSim C tol obs RA πA drawQA id MA MX πX EpochX EpochQX}
    {stepA : QA → QX → QA}
    (held : simA.HeldStep stepA)
    (epochX_free : ∀ t t' x, EpochX t x → EpochX t' x)
    (epochQX_free : ∀ k k' q, EpochQX k q → EpochQX k' q)
    (n : Nat) :
    OpenSubPathSim.CoarseGe (held.coarsenPath epochX_free epochQX_free n) simA n :=
  ⟨fun _ _ => Nat.le_refl _, Nat.le_refl _, fun _ => Nat.le_refl _⟩

/-- A unit simulation read in blocks satisfies its own lower comparison by reflexivity. -/
theorem OpenSubLaxSim.coarsenPath_coarseGe {S Obs Dist Int Ext QX QA BA : Type}
    {C : OpenComposition.OpenComponent S Obs Dist Int Ext}
    {tol : Obs × Bool → Dist → Prop} {obs : (Ext → Nat) → Obs} {RA : Process QA (QX × BA)}
    {πA : S → QA} {drawQA : QA → Ext → Nat} {MA : SlackDist QA} {MX : SlackDist QX}
    {πX : (Ext → Nat) → QX} {EpochX : Nat → (Ext → Nat) → Prop} {EpochQX : Nat → QX → Prop}
    (simA : OpenSubLaxSim C tol obs RA πA drawQA id MA MX πX EpochX EpochQX)
    (stepA : QA → QX → QA)
    (det : ∀ q qX b q', RA.step q (qX, b) q' → q' = stepA q qX)
    (epochX_free : ∀ t t' x, EpochX t x → EpochX t' x)
    (epochQX_free : ∀ k k' q, EpochQX k q → EpochQX k' q)
    (epochQ_free : ∀ k k' q, simA.EpochQ k q → simA.EpochQ k' q)
    (epochQ_step : ∀ k q qX, simA.EpochQ k q → simA.EpochQ k (stepA q qX)) (n : Nat) :
    OpenSubPathSim.CoarseGe
      (simA.coarsenPath stepA det epochX_free epochQX_free epochQ_free epochQ_step n) simA n :=
  (⟨det, epochQ_free, epochQ_step⟩ : simA.HeldStep stepA).coarseGe epochX_free epochQX_free n

/-- At any input radius ρ, a path gain satisfying CoarseGe reflects absorption
with closing slack E between the unit slack and its successor. -/
theorem OpenSubPathSim.CoarseGe.absorb_unit {S Obs Dist Int Ext QX QA QA' BA BA' : Type}
    {C : OpenComposition.OpenComponent S Obs Dist Int Ext}
    {tol : Obs × Bool → Dist → Prop} {obs : (Ext → Nat) → Obs}
    {RA : Process QA (QX × BA)} {RA' : Process QA' (QX × BA')}
    {πA : S → QA} {πA' : S → QA'} {drawQA : QA → Ext → Nat} {drawQA' : QA' → Ext → Nat}
    {σ' : Nat → Nat} {MA : SlackDist QA} {MA' : SlackDist QA'} {MX : SlackDist QX}
    {πX : (Ext → Nat) → QX} {EpochX : Nat → (Ext → Nat) → Prop} {EpochQX : Nat → QX → Prop}
    {sim' : OpenSubPathSim C tol obs RA' πA' drawQA' σ' MA' MX πX EpochX EpochQX}
    {sim : OpenSubLaxSim C tol obs RA πA drawQA id MA MX πX EpochX EpochQX} {n : Nat}
    (ge : sim'.CoarseGe sim n) {Δ ρ E : Nat} (lo : sim.ε ≤ E)
    (gap : E ≤ sim.ε + 1) (absorb : sim'.gain Δ ρ + E ≤ Δ) :
    sim.gain Δ ρ + E ≤ Δ := by
  let g := fun r => sim.gain r ρ + sim.ε
  have split (a : Nat) : a + sim.ε + (E - sim.ε) = a + E :=
    (Nat.add_assoc ..).trans (congrArg (a + ·) (Naturals.add_sub_of_le lo))
  have block : Viability.iterMap g (n + 1) Δ + (E - sim.ε) ≤ Δ := calc
    _ = g (Viability.iterMap g n Δ) + (E - sim.ε) :=
      congrArg (· + (E - sim.ε)) (Viability.iterMap_succ_apply g n Δ)
    _ = sim.gain (Viability.iterMap g n Δ) ρ + E := split _
    _ ≤ sim'.gain Δ ρ + E := Nat.add_le_add_right (ge.gain_ge Δ ρ) E
    _ ≤ Δ := absorb
  exact Nat.le_trans (Nat.le_of_eq (split _).symm)
    (iterMap_absorb_slack (g := g)
      (fun le => Nat.add_le_add_right (sim.gain_mono le (Nat.le_refl ρ)) sim.ε)
      n Δ (E - sim.ε) (Naturals.sub_le_of_le_add gap) block)

/-- With time-independent substrate epochs, the held-step path satisfies the upper coarsening
comparison at every block length `n + 1`. -/
theorem OpenSubLaxSim.HeldStep.coarseLe {S Obs Dist Int Ext QX QA BA : Type}
    {C : OpenComposition.OpenComponent S Obs Dist Int Ext}
    {tol : Obs × Bool → Dist → Prop} {obs : (Ext → Nat) → Obs} {RA : Process QA (QX × BA)}
    {πA : S → QA} {drawQA : QA → Ext → Nat} {MA : SlackDist QA} {MX : SlackDist QX}
    {πX : (Ext → Nat) → QX} {EpochX : Nat → (Ext → Nat) → Prop} {EpochQX : Nat → QX → Prop}
    {simA : OpenSubLaxSim C tol obs RA πA drawQA id MA MX πX EpochX EpochQX}
    {stepA : QA → QX → QA}
    (held : simA.HeldStep stepA)
    (epochX_free : ∀ t t' x, EpochX t x → EpochX t' x)
    (epochQX_free : ∀ k k' q, EpochQX k q → EpochQX k' q)
    (n : Nat) :
    OpenSubPathSim.CoarseLe (held.coarsenPath epochX_free epochQX_free n) simA n :=
  ⟨fun _ _ => Nat.le_refl _, Nat.le_refl _, fun _ _ => Nat.le_refl _, fun _ => Nat.le_refl _⟩

/-- **A coarsened part meets its own formula** (`OpenSubLaxSim.coarsenPath_coarseLe`): the
coarsening of a unit-stride part `simA` at block length `n + 1` (`OpenSubLaxSim.coarsenPath`) is
within that coarsening's formula: its fields are the formula by definition (`η = 0`), and the
relation is proved by reflexivity. -/
theorem OpenSubLaxSim.coarsenPath_coarseLe {S Obs Dist Int Ext QX QA BA : Type}
    {C : OpenComposition.OpenComponent S Obs Dist Int Ext}
    {tol : Obs × Bool → Dist → Prop} {obs : (Ext → Nat) → Obs} {RA : Process QA (QX × BA)}
    {πA : S → QA} {drawQA : QA → Ext → Nat} {MA : SlackDist QA} {MX : SlackDist QX}
    {πX : (Ext → Nat) → QX} {EpochX : Nat → (Ext → Nat) → Prop} {EpochQX : Nat → QX → Prop}
    (simA : OpenSubLaxSim C tol obs RA πA drawQA id MA MX πX EpochX EpochQX)
    (stepA : QA → QX → QA)
    (det : ∀ q qX b q', RA.step q (qX, b) q' → q' = stepA q qX)
    (epochX_free : ∀ t t' x, EpochX t x → EpochX t' x)
    (epochQX_free : ∀ k k' q, EpochQX k q → EpochQX k' q)
    (epochQ_free : ∀ k k' q, simA.EpochQ k q → simA.EpochQ k' q)
    (epochQ_step : ∀ k q qX, simA.EpochQ k q → simA.EpochQ k (stepA q qX)) (n : Nat) :
    OpenSubPathSim.CoarseLe
      (simA.coarsenPath stepA det epochX_free epochQX_free epochQ_free epochQ_step n) simA n :=
  (⟨det, epochQ_free, epochQ_step⟩ : simA.HeldStep stepA).coarseLe epochX_free epochQX_free n

/-- **Domination composes** (`OpenSubPathSim.CoarseLe.compose`): if `simA'` is within the
coarsening formula of `simA` and `simB'` within that of `simB`, at one block length `n + 1`, the
product `simA'.compose simB'` (`OpenSubPathSim.compose`) is within the coarsening formula of the
product `simA.compose simB` (`OpenSubLaxSim.compose`). Each part's iterate runs under its own gain
and slack, the product's under the max gain and the max slack, so each part's iterate is at most
the product's (`iterMap_le_iterMap`); the slack, path bound and draw modulus compare field by
field. -/
theorem OpenSubPathSim.CoarseLe.compose
    {SA ObsA DistA IntA SB ObsB DistB IntB Ext QX QA QB QA' QB' BA BB BA' BB' : Type}
    {A : OpenComposition.OpenComponent SA ObsA DistA IntA Ext}
    {B : OpenComposition.OpenComponent SB ObsB DistB IntB Ext}
    {tolA : ObsA × Bool → DistA → Prop} {tolB : ObsB × Bool → DistB → Prop}
    {obsA : (Ext → Nat) → ObsA} {obsB : (Ext → Nat) → ObsB}
    {RA : Process QA (QX × BA)} {RB : Process QB (QX × BB)}
    {RA' : Process QA' (QX × BA')} {RB' : Process QB' (QX × BB')}
    {πA : SA → QA} {πB : SB → QB} {πA' : SA → QA'} {πB' : SB → QB'}
    {drawQA : QA → Ext → Nat} {drawQB : QB → Ext → Nat}
    {drawQA' : QA' → Ext → Nat} {drawQB' : QB' → Ext → Nat}
    {σ' : Nat → Nat} {MA : SlackDist QA} {MB : SlackDist QB} {MA' : SlackDist QA'}
    {MB' : SlackDist QB'} {MX : SlackDist QX} {πX : (Ext → Nat) → QX}
    {EpochX : Nat → (Ext → Nat) → Prop} {EpochQX : Nat → QX → Prop}
    {simA' : OpenSubPathSim A tolA obsA RA' πA' drawQA' σ' MA' MX πX EpochX EpochQX}
    {simB' : OpenSubPathSim B tolB obsB RB' πB' drawQB' σ' MB' MX πX EpochX EpochQX}
    {simA : OpenSubLaxSim A tolA obsA RA πA drawQA id MA MX πX EpochX EpochQX}
    {simB : OpenSubLaxSim B tolB obsB RB πB drawQB id MB MX πX EpochX EpochQX} {n : Nat}
    (leA : simA'.CoarseLe simA n) (leB : simB'.CoarseLe simB n) :
    (simA'.compose simB').CoarseLe (simA.compose simB) n where
  gain_le r rX :=
    have mono : ∀ {a b : Nat}, a ≤ b →
        CoreHelpers.natMax (simA.gain a rX) (simB.gain a rX) + CoreHelpers.natMax simA.ε simB.ε ≤
          CoreHelpers.natMax (simA.gain b rX) (simB.gain b rX) +
            CoreHelpers.natMax simA.ε simB.ε :=
      fun le => Nat.add_le_add_right ((simA.compose simB).gain_mono le (Nat.le_refl rX)) _
    have hA : Viability.iterMap (fun x => simA.gain x rX + simA.ε) n r ≤
        Viability.iterMap (fun x => CoreHelpers.natMax (simA.gain x rX) (simB.gain x rX) +
          CoreHelpers.natMax simA.ε simB.ε) n r :=
      iterMap_le_iterMap (fun _ => Nat.add_le_add (CoreHelpers.le_natMax_left _ _)
        (CoreHelpers.le_natMax_left _ _)) mono n (Nat.le_refl r)
    have hB : Viability.iterMap (fun x => simB.gain x rX + simB.ε) n r ≤
        Viability.iterMap (fun x => CoreHelpers.natMax (simA.gain x rX) (simB.gain x rX) +
          CoreHelpers.natMax simA.ε simB.ε) n r :=
      iterMap_le_iterMap (fun _ => Nat.add_le_add (CoreHelpers.le_natMax_right _ _)
        (CoreHelpers.le_natMax_right _ _)) mono n (Nat.le_refl r)
    CoreHelpers.natMax_le
      (Nat.le_trans (leA.gain_le r rX)
        (Nat.le_trans (simA.gain_mono hA (Nat.le_refl rX)) (CoreHelpers.le_natMax_left _ _)))
      (Nat.le_trans (leB.gain_le r rX)
        (Nat.le_trans (simB.gain_mono hB (Nat.le_refl rX)) (CoreHelpers.le_natMax_right _ _)))
  ε_le :=
    CoreHelpers.natMax_le
      (Nat.le_trans leA.ε_le (CoreHelpers.le_natMax_left _ _))
      (Nat.le_trans leB.ε_le (CoreHelpers.le_natMax_right _ _))
  excursion_le r rX :=
    CoreHelpers.natMax_le
      (Nat.le_trans (leA.excursion_le r rX)
        (CoreHelpers.natMax_le (CoreHelpers.le_natMax_left r _)
          (Nat.le_trans
            (Nat.add_le_add (CoreHelpers.le_natMax_left _ _) (CoreHelpers.le_natMax_left _ _))
            (CoreHelpers.le_natMax_right _ _))))
      (Nat.le_trans (leB.excursion_le r rX)
        (CoreHelpers.natMax_le (CoreHelpers.le_natMax_left r _)
          (Nat.le_trans
            (Nat.add_le_add (CoreHelpers.le_natMax_right _ _) (CoreHelpers.le_natMax_right _ _))
            (CoreHelpers.le_natMax_right _ _))))
  drawMod_le r := Nat.add_le_add (leA.drawMod_le r) (leB.drawMod_le r)

/-- **The domination law over a list of parts** (`composeListPathSim_coarseLe`): if each part's
open path simulation `sim' i` is within the coarsening formula (block length `n + 1`) of its
unit-stride simulation `sim i`, the composite `composeListPathSim contract sim' head tail` is within
the coarsening formula of the composite `composeListSim contract sim head tail`. In particular,
reading each part in blocks on its own (`coarsenPath` of each part, `coarsenPath_coarseLe`) and then
composing gives moduli at most those of the composite's coarsening formula, which
`coarsenPath` of the composite meets by definition wherever it exists. Structural recursion on the
list; each step is `OpenSubPathSim.CoarseLe.compose`. -/
theorem composeListPathSim_coarseLe {α S Obs Dist Int Ext QX Q Q' BQ BQ' : Type}
    {comp : α → OpenComposition.OpenComponent S Obs Dist Int Ext} {init : α → S}
    (contract : (i : α) → OpenComposition.InterfaceContract (comp i) (init i))
    {obsFn : (Ext → Nat) → Obs}
    {R : α → Process Q (QX × BQ)} {R' : α → Process Q' (QX × BQ')}
    {π : α → S → Q} {π' : α → S → Q'} {drawQ : α → Q → Ext → Nat} {drawQ' : α → Q' → Ext → Nat}
    {σ' : Nat → Nat} {M : α → SlackDist Q} {M' : α → SlackDist Q'} {MX : SlackDist QX}
    {πX : (Ext → Nat) → QX} {EpochX : Nat → (Ext → Nat) → Prop} {EpochQX : Nat → QX → Prop}
    (sim' : (i : α) → OpenSubPathSim (comp i) (contract i).tol obsFn (R' i) (π' i) (drawQ' i)
      σ' (M' i) MX πX EpochX EpochQX)
    (sim : (i : α) → OpenSubLaxSim (comp i) (contract i).tol obsFn (R i) (π i) (drawQ i)
      id (M i) MX πX EpochX EpochQX)
    (n : Nat) : ∀ (tail : List α) (head : α),
      (∀ i, i = head ∨ i ∈ tail → (sim' i).CoarseLe (sim i) n) →
      (composeListPathSim contract sim' head tail).CoarseLe (composeListSim contract sim head tail) n
  | [], head, h => h head (Or.inl rfl)
  | next :: rest, head, h =>
    (h head (Or.inl rfl)).compose
      (composeListPathSim_coarseLe contract sim' sim n rest next
        (fun i hi => h i (Or.inr (ListTests.mem_cons_iff.mpr hi))))

/-! ## Absorption of the coarsened parts at the closing -/

/-- `max a b + c ≤ d` from `a + c ≤ d` and `b + c ≤ d`. A generic `Nat` fact kept here for
`coarsened_closed_absorb_unit`; its home is `CoreHelpers` (distinct from
`CoreHelpers.natMax_add_le`, which bounds `max (a + c) (b + d)`). -/
theorem natMax_add_le_of_add_le {a b c d : Nat} (ha : a + c ≤ d) (hb : b + c ≤ d) :
    CoreHelpers.natMax a b + c ≤ d :=
  match Nat.decLe a b with
  | isTrue le => Nat.le_trans (Nat.add_le_add_right (Nat.le_of_eq (if_pos le)) c) hb
  | isFalse notLe => Nat.le_trans (Nat.add_le_add_right (Nat.le_of_eq (if_neg notLe)) c) ha

/-- Each member projects below the nonempty list maximum. Merge with the CoreHelpers foldNatMax family at its next edit. -/
theorem le_listMax_of_mem {α : Type} (proj : α → Nat) :
    ∀ (tail : List α) (head i : α), i = head ∨ i ∈ tail →
      proj i ≤ OpenComposition.listMax proj head tail := by
  intro tail
  induction tail with
  | nil =>
    intro head i hi
    exact hi.elim (fun eq => eq ▸ Nat.le_refl _) (fun m => absurd m ListTests.not_mem_nil)
  | cons next rest ih =>
    intro head i hi
    cases hi with
    | inl eq => exact eq ▸ CoreHelpers.le_natMax_left _ _
    | inr m =>
      exact Nat.le_trans (ih next i (ListTests.mem_cons_iff.mp m)) (CoreHelpers.le_natMax_right _ _)

/-- The list maximum plus c is at most d iff each member plus c is at most d. Merge with the CoreHelpers foldNatMax family at its next edit. -/
theorem listMax_add_le_iff {α : Type} (proj : α → Nat) (c d : Nat) :
    ∀ (tail : List α) (head : α),
      OpenComposition.listMax proj head tail + c ≤ d ↔
        ∀ i, i = head ∨ i ∈ tail → proj i + c ≤ d := by
  intro tail head
  constructor
  · exact fun h i hi => Nat.le_trans (Nat.add_le_add_right (le_listMax_of_mem proj tail head i hi) c) h
  · induction tail generalizing head with
    | nil => exact fun h => h head (Or.inl rfl)
    | cons next rest ih =>
      exact fun h => natMax_add_le_of_add_le (h head (Or.inl rfl))
        (ih next (fun i hi => h i (Or.inr (ListTests.mem_cons_iff.mpr hi))))

/-- Memberwise bounds give the same bound between the two nonempty list sums. Merge with the CoreHelpers foldNatMax family at its next edit. -/
theorem listSum_le_listSum {α : Type} {f g : α → Nat} :
    ∀ (tail : List α) (head : α), (∀ i, i = head ∨ i ∈ tail → f i ≤ g i) →
      OpenComposition.listSum f head tail ≤ OpenComposition.listSum g head tail := by
  intro tail
  induction tail with
  | nil => exact fun head h => h head (Or.inl rfl)
  | cons next rest ih =>
    exact fun head h => Nat.add_le_add (h head (Or.inl rfl))
      (ih next (fun i hi => h i (Or.inr (ListTests.mem_cons_iff.mpr hi))))

/-- The path composite's gain is the maximum member gain. Home at the next edit of OpenLaxComposition. -/
theorem composeListPathSim_gain_eq_max {α S Obs Dist Int Ext QX Q BQ : Type}
    {comp : α → OpenComposition.OpenComponent S Obs Dist Int Ext} {init : α → S}
    (contract : (i : α) → OpenComposition.InterfaceContract (comp i) (init i))
    {obsFn : (Ext → Nat) → Obs} {R : α → Process Q (QX × BQ)} {π : α → S → Q}
    {drawQ : α → Q → Ext → Nat} {σ : Nat → Nat} {M : α → SlackDist Q} {MX : SlackDist QX}
    {πX : (Ext → Nat) → QX} {EpochX : Nat → (Ext → Nat) → Prop} {EpochQX : Nat → QX → Prop}
    (sim : (i : α) → OpenSubPathSim (comp i) (contract i).tol obsFn (R i) (π i) (drawQ i)
      σ (M i) MX πX EpochX EpochQX)
    (r rX : Nat) : ∀ (tail : List α) (head : α),
      (composeListPathSim contract sim head tail).gain r rX =
        OpenComposition.listMax (fun i => (sim i).gain r rX) head tail := by
  intro tail
  induction tail with
  | nil => exact fun _ => rfl
  | cons next rest ih => exact fun head => congrArg (CoreHelpers.natMax ((sim head).gain r rX)) (ih next)

/-- The path composite's slack is the maximum member slack. Home at the next edit of OpenLaxComposition. -/
theorem composeListPathSim_ε_eq_max {α S Obs Dist Int Ext QX Q BQ : Type}
    {comp : α → OpenComposition.OpenComponent S Obs Dist Int Ext} {init : α → S}
    (contract : (i : α) → OpenComposition.InterfaceContract (comp i) (init i))
    {obsFn : (Ext → Nat) → Obs} {R : α → Process Q (QX × BQ)} {π : α → S → Q}
    {drawQ : α → Q → Ext → Nat} {σ : Nat → Nat} {M : α → SlackDist Q} {MX : SlackDist QX}
    {πX : (Ext → Nat) → QX} {EpochX : Nat → (Ext → Nat) → Prop} {EpochQX : Nat → QX → Prop}
    (sim : (i : α) → OpenSubPathSim (comp i) (contract i).tol obsFn (R i) (π i) (drawQ i)
      σ (M i) MX πX EpochX EpochQX) : ∀ (tail : List α) (head : α),
      (composeListPathSim contract sim head tail).ε =
        OpenComposition.listMax (fun i => (sim i).ε) head tail := by
  intro tail
  induction tail with
  | nil => exact fun _ => rfl
  | cons next rest ih => exact fun head => congrArg (CoreHelpers.natMax (sim head).ε) (ih next)

/-- The path composite's draw modulus is the sum of the member draw moduli. Home at the next edit of OpenLaxComposition. -/
theorem composeListPathSim_drawMod_eq_sum {α S Obs Dist Int Ext QX Q BQ : Type}
    {comp : α → OpenComposition.OpenComponent S Obs Dist Int Ext} {init : α → S}
    (contract : (i : α) → OpenComposition.InterfaceContract (comp i) (init i))
    {obsFn : (Ext → Nat) → Obs} {R : α → Process Q (QX × BQ)} {π : α → S → Q}
    {drawQ : α → Q → Ext → Nat} {σ : Nat → Nat} {M : α → SlackDist Q} {MX : SlackDist QX}
    {πX : (Ext → Nat) → QX} {EpochX : Nat → (Ext → Nat) → Prop} {EpochQX : Nat → QX → Prop}
    (sim : (i : α) → OpenSubPathSim (comp i) (contract i).tol obsFn (R i) (π i) (drawQ i)
      σ (M i) MX πX EpochX EpochQX)
    (r : Nat) : ∀ (tail : List α) (head : α),
      (composeListPathSim contract sim head tail).drawMod r =
        OpenComposition.listSum (fun i => (sim i).drawMod r) head tail := by
  intro tail
  induction tail with
  | nil => exact fun _ => rfl
  | cons next rest ih => exact fun head => congrArg ((sim head).drawMod r + ·) (ih next)

/-- Let `E = max simX.ε simC'.ε`. For a substrate read in blocks of `n + 1` and a part path at
that stride, suppose the path draw modulus dominates the unit draw modulus, the path gain reflects
absorption with slack `E` at every input radius, and `E ≤ simX.ε + 1`. Coarse absorption at `Δ`,
drift `δ`, and any `Mstride` then bounds the maximum of the two unit gains at coupling radius
`Δ + δ`, plus the same `E`, by `Δ`. -/
theorem coarsened_closed_absorb_unit_of_reflect {Ext Env QX BX S Obs Dist Int QC BC QC' BC' : Type}
    {G : Ext → (Ext → Nat) → Nat} {envDraw : Env → Ext → Nat} {jointAdm : Env → Prop}
    {RX : Process QX ((Ext → Nat) × BX)} {πX : (Ext → Nat) → QX} {MX : SlackDist QX}
    {C : OpenComposition.OpenComponent S Obs Dist Int Ext} {tol : Obs × Bool → Dist → Prop}
    {obs : (Ext → Nat) → Obs}
    {RC : Process QC (QX × BC)} {πC : S → QC} {drawQ : QC → Ext → Nat} {MC : SlackDist QC}
    {RC' : Process QC' (QX × BC')} {πC' : S → QC'} {drawQ' : QC' → Ext → Nat} {MC' : SlackDist QC'}
    (simX : SubstrateLaxSim G envDraw jointAdm RX πX id MX) (stepQ : QX → (Ext → Nat) → QX)
    (detX : ∀ q h b q', RX.step q (h, b) q' → q' = stepQ q h)
    (freeQX : ∀ k k' q, simX.EpochQX k q → simX.EpochQX k' q)
    (stepQX : ∀ k q h, simX.EpochQX k q → simX.EpochQX k (stepQ q h))
    (simC : OpenSubLaxSim C tol obs RC πC drawQ id MC MX πX simX.EpochX simX.EpochQX)
    (n : Nat)
    (simC' : OpenSubPathSim C tol obs RC' πC' drawQ' (fun k => (n + 1) * k) MC' MX πX
      simX.EpochX simX.EpochQX)
    (Mstride δ Δ : Nat)
    (drawMod_ge : ∀ r, simC.drawMod r ≤ simC'.drawMod r)
    (reflect : ∀ ρ, simC'.gain Δ ρ + CoreHelpers.natMax simX.ε simC'.ε ≤ Δ →
      simC.gain Δ ρ + CoreHelpers.natMax simX.ε simC'.ε ≤ Δ)
    (gapX : CoreHelpers.natMax simX.ε simC'.ε ≤ simX.ε + 1)
    (absorb : closePathBlockGain (simX.coarsenPath stepQ detX freeQX stepQX n) simC' δ Mstride Δ +
        CoreHelpers.natMax simX.ε simC'.ε ≤ Δ) :
    CoreHelpers.natMax (simX.gain Δ (simC.drawMod (Δ + δ))) (simC.gain Δ (Δ + δ)) +
      CoreHelpers.natMax simX.ε simC'.ε ≤ Δ := by
  let X' := (⟨detX, freeQX, stepQX⟩ : simX.HeldStep stepQ).coarsenPath n
  let E := CoreHelpers.natMax simX.ε simC'.ε
  let ρ := Viability.iterMap (closePathStepGain X' simC' δ) (Mstride - 1) Δ + δ
  have lower : Δ + δ ≤ ρ := Nat.add_le_add_right
    (le_iterMap_of_le (le_closePathStepGain X' simC' δ) (Mstride - 1) Δ) δ
  have blockX : X'.gain Δ (simC'.drawMod ρ) + E ≤ Δ :=
    Nat.le_trans (Nat.add_le_add_right (CoreHelpers.le_natMax_left _ (simC'.gain Δ ρ)) E) absorb
  have blockC : simC'.gain Δ ρ + E ≤ Δ :=
    Nat.le_trans (Nat.add_le_add_right (CoreHelpers.le_natMax_right (X'.gain Δ (simC'.drawMod ρ)) _) E)
      absorb
  have split (a : Nat) : a + simX.ε + (E - simX.ε) = a + E :=
    (Nat.add_assoc ..).trans (congrArg (a + ·) (Naturals.add_sub_of_le (CoreHelpers.le_natMax_left _ _)))
  have unitX := simX.coarsenPath_absorb_slack stepQ detX freeQX stepQX n Δ (simC'.drawMod ρ)
    (E - simX.ε) (Naturals.sub_le_of_le_add gapX) (Nat.le_trans (Nat.le_of_eq (split _)) blockX)
  exact natMax_add_le_of_add_le
    (Nat.le_trans (Nat.add_le_add_right (simX.gain_mono (Nat.le_refl Δ)
      (Nat.le_trans (simC.drawMod_mono lower) (drawMod_ge ρ))) E)
      (Nat.le_trans (Nat.le_of_eq (split _).symm) unitX))
    (Nat.le_trans (Nat.add_le_add_right (simC.gain_mono (Nat.le_refl Δ) lower) E) (reflect ρ blockC))

/-- For two unit simulations read in blocks, coarse absorption with both slack gaps at most
one implies unit absorption with coupling inputs raised by the drift. -/
theorem coarsened_closed_absorb_unit_drift {Ext Env QX BX S Obs Dist Int QC BC : Type}
    {G : Ext → (Ext → Nat) → Nat} {envDraw : Env → Ext → Nat} {jointAdm : Env → Prop}
    {RX : Process QX ((Ext → Nat) × BX)} {πX : (Ext → Nat) → QX} {MX : SlackDist QX}
    {C : OpenComposition.OpenComponent S Obs Dist Int Ext} {tol : Obs × Bool → Dist → Prop}
    {obs : (Ext → Nat) → Obs}
    {RC : Process QC (QX × BC)} {πC : S → QC} {drawQ : QC → Ext → Nat} {MC : SlackDist QC}
    (simX : SubstrateLaxSim G envDraw jointAdm RX πX id MX) (stepQ : QX → (Ext → Nat) → QX)
    (detX : ∀ q h b q', RX.step q (h, b) q' → q' = stepQ q h)
    (freeQX : ∀ k k' q, simX.EpochQX k q → simX.EpochQX k' q)
    (stepQX : ∀ k q h, simX.EpochQX k q → simX.EpochQX k (stepQ q h))
    (simC : OpenSubLaxSim C tol obs RC πC drawQ id MC MX πX simX.EpochX simX.EpochQX)
    (stepA : QC → QX → QC)
    (detC : ∀ q qX b q', RC.step q (qX, b) q' → q' = stepA q qX)
    (freeX : ∀ t t' x, simX.EpochX t x → simX.EpochX t' x)
    (freeQ : ∀ k k' q, simC.EpochQ k q → simC.EpochQ k' q)
    (stepQC : ∀ k q qX, simC.EpochQ k q → simC.EpochQ k (stepA q qX))
    (n δ Δ : Nat)
    (gapX : CoreHelpers.natMax simX.ε simC.ε ≤ simX.ε + 1)
    (gapC : CoreHelpers.natMax simX.ε simC.ε ≤ simC.ε + 1)
    (absorb : closePathBlockGain (simX.coarsenPath stepQ detX freeQX stepQX n)
        (simC.coarsenPath stepA detC freeX freeQX freeQ stepQC n) δ (n + 1) Δ +
        CoreHelpers.natMax simX.ε simC.ε ≤ Δ) :
    CoreHelpers.natMax (simX.gain Δ (simC.drawMod (Δ + δ))) (simC.gain Δ (Δ + δ)) +
      CoreHelpers.natMax simX.ε simC.ε ≤ Δ :=
  let held : simC.HeldStep stepA := ⟨detC, freeQ, stepQC⟩
  have ge := held.coarseGe freeX freeQX n
  coarsened_closed_absorb_unit_of_reflect simX stepQ detX freeQX stepQX simC n
    (held.coarsenPath freeX freeQX n) (n + 1) δ Δ ge.drawMod_ge
    (fun _ h => ge.absorb_unit (CoreHelpers.le_natMax_right _ _) gapC h) gapX absorb

/-- For two unit simulations read in blocks, coarse absorption at drift δ with both slack
gaps at most one implies unit absorption at the undrifted coupling radius Δ. -/
theorem coarsened_closed_absorb_unit {Ext Env QX BX S Obs Dist Int QC BC : Type}
    {G : Ext → (Ext → Nat) → Nat} {envDraw : Env → Ext → Nat} {jointAdm : Env → Prop}
    {RX : Process QX ((Ext → Nat) × BX)} {πX : (Ext → Nat) → QX} {MX : SlackDist QX}
    {C : OpenComposition.OpenComponent S Obs Dist Int Ext} {tol : Obs × Bool → Dist → Prop}
    {obs : (Ext → Nat) → Obs}
    {RC : Process QC (QX × BC)} {πC : S → QC} {drawQ : QC → Ext → Nat} {MC : SlackDist QC}
    (simX : SubstrateLaxSim G envDraw jointAdm RX πX id MX) (stepQ : QX → (Ext → Nat) → QX)
    (detX : ∀ q h b q', RX.step q (h, b) q' → q' = stepQ q h)
    (freeQX : ∀ k k' q, simX.EpochQX k q → simX.EpochQX k' q)
    (stepQX : ∀ k q h, simX.EpochQX k q → simX.EpochQX k (stepQ q h))
    (simC : OpenSubLaxSim C tol obs RC πC drawQ id MC MX πX simX.EpochX simX.EpochQX)
    (stepA : QC → QX → QC)
    (detC : ∀ q qX b q', RC.step q (qX, b) q' → q' = stepA q qX)
    (freeX : ∀ t t' x, simX.EpochX t x → simX.EpochX t' x)
    (freeQ : ∀ k k' q, simC.EpochQ k q → simC.EpochQ k' q)
    (stepQC : ∀ k q qX, simC.EpochQ k q → simC.EpochQ k (stepA q qX))
    (n δ Δ : Nat)
    (gapX : CoreHelpers.natMax simX.ε simC.ε ≤ simX.ε + 1)
    (gapC : CoreHelpers.natMax simX.ε simC.ε ≤ simC.ε + 1)
    (absorb : closePathBlockGain (simX.coarsenPath stepQ detX freeQX stepQX n)
        (simC.coarsenPath stepA detC freeX freeQX freeQ stepQC n) δ (n + 1) Δ +
        CoreHelpers.natMax simX.ε simC.ε ≤ Δ) :
    CoreHelpers.natMax (simX.gain Δ (simC.drawMod Δ)) (simC.gain Δ Δ) +
      CoreHelpers.natMax simX.ε simC.ε ≤ Δ := by
  have drift := coarsened_closed_absorb_unit_drift simX stepQ detX freeQX stepQX simC stepA detC
    freeX freeQ stepQC n δ Δ gapX gapC absorb
  have lower := Nat.le_add_right Δ δ
  exact Nat.le_trans (Nat.add_le_add_right (CoreHelpers.natMax_le
    (Nat.le_trans (simX.gain_mono (Nat.le_refl Δ) (simC.drawMod_mono lower))
      (CoreHelpers.le_natMax_left _ _))
    (Nat.le_trans (simC.gain_mono (Nat.le_refl Δ) lower) (CoreHelpers.le_natMax_right _ _))) _) drift

/-! ## The slack inside the excursion max: the peak law and the closing of coarsened parts -/

/-- **Each part's excursion slack is added to every one-step path radius**
(`add_eta_le_closePathStepGain`): for any substrate path simulation `simX` and open path
simulation `simC`, at every drift `δ` and radius `r`, `r + simX.η` and `r + simC.η` are at most
`closePathStepGain simX simC δ r`. From the two `β_ge_left` fields. So where a part has `η > 0`,
the one-step path radius from `Δ` is at least `Δ + η`: one step never keeps `Δ`, and the radius law
`closePathStepGain_iterMap_eq_of_le` has no `Δ` to apply at. -/
theorem add_eta_le_closePathStepGain
    {Ext Env QX BX S Obs Dist Int QC BC : Type}
    {G : Ext → (Ext → Nat) → Nat} {envDraw : Env → Ext → Nat} {jointAdm : Env → Prop}
    {RX : Process QX ((Ext → Nat) × BX)} {πX : (Ext → Nat) → QX} {σ : Nat → Nat}
    {MX : SlackDist QX}
    {C : OpenComposition.OpenComponent S Obs Dist Int Ext} {tol : Obs × Bool → Dist → Prop}
    {obs : (Ext → Nat) → Obs} {RC : Process QC (QX × BC)} {πC : S → QC}
    {drawQ : QC → Ext → Nat} {MC : SlackDist QC}
    (simX : SubstratePathSim G envDraw jointAdm RX πX σ MX)
    (simC : OpenSubPathSim C tol obs RC πC drawQ σ MC MX πX simX.EpochX simX.EpochQX) (δ r : Nat) :
    r + simX.η ≤ closePathStepGain simX simC δ r ∧ r + simC.η ≤ closePathStepGain simX simC δ r :=
  ⟨Nat.le_trans (Nat.add_le_add_right (simX.β_ge_left r (simC.drawMod (r + δ))) simX.η)
      (CoreHelpers.le_natMax_left _ _),
    Nat.le_trans (Nat.add_le_add_right (simC.β_ge_left r (r + δ)) simC.η)
      (CoreHelpers.le_natMax_right _ _)⟩

/-- **The general radius law** (`closePathStepGain_iterMap_eq_of_le`): for any substrate path
simulation `simX` and open path simulation `simC`, if one step of the closing's path gain at drift
`δ` keeps `Δ` (`closePathStepGain simX simC δ Δ ≤ Δ`), every iterate of it from `Δ` is `Δ`. At most
`Δ` by `Viability.natOrderedScale.iterMap_le_of_absorb` (the gain is monotone,
`closePathStepGain_mono`); at least `Δ` since the gain is inflationary (`le_closePathStepGain`). -/
theorem closePathStepGain_iterMap_eq_of_le
    {Ext Env QX BX S Obs Dist Int QC BC : Type}
    {G : Ext → (Ext → Nat) → Nat} {envDraw : Env → Ext → Nat} {jointAdm : Env → Prop}
    {RX : Process QX ((Ext → Nat) × BX)} {πX : (Ext → Nat) → QX} {σ : Nat → Nat}
    {MX : SlackDist QX}
    {C : OpenComposition.OpenComponent S Obs Dist Int Ext} {tol : Obs × Bool → Dist → Prop}
    {obs : (Ext → Nat) → Obs} {RC : Process QC (QX × BC)} {πC : S → QC}
    {drawQ : QC → Ext → Nat} {MC : SlackDist QC}
    (simX : SubstratePathSim G envDraw jointAdm RX πX σ MX)
    (simC : OpenSubPathSim C tol obs RC πC drawQ σ MC MX πX simX.EpochX simX.EpochQX) (δ : Nat)
    {Δ : Nat} (step : closePathStepGain simX simC δ Δ ≤ Δ) :
    ∀ m, Viability.iterMap (closePathStepGain simX simC δ) m Δ = Δ := fun m =>
  Nat.le_antisymm
    (Viability.natOrderedScale.iterMap_le_of_absorb
      (fun le => Nat.le_trans (closePathStepGain_mono simX simC δ le) step) m (Nat.le_refl Δ))
    (le_iterMap_of_le (le_closePathStepGain simX simC δ) m Δ)

/-- **The peak law at the closing of two coarsened parts**
(`closePathStepGain_coarsenPath_eq_peakIter`): for a substrate simulation `simX` and an open part
`simC` at unit stride, both read in blocks of `n + 1` (`SubstrateLaxSim.coarsenPath`,
`OpenSubLaxSim.coarsenPath`), the `m`-th iterate of the closing's one-step path gain at drift `δ`
from `r` is `peakIter F m r`, the largest of `r, F r, …, F^[m] r`, where `F` is the larger of the
parts' fine one-step gains with their slacks,
`F x = max (simX.gain x (simC.drawMod (x + δ)) + simX.ε) (simC.gain x (x + δ) + simC.ε)`. The
coarsened parts carry their slack inside the excursion max (`β r _ = max r (gain r _ + ε)`,
`η = 0`), so the closing's step gain is `max x (F x)` pointwise; one call of
`iterMap_eq_peakIter`. -/
theorem closePathStepGain_coarsenPath_eq_peakIter {Ext Env QX BX S Obs Dist Int QC BC : Type}
    {G : Ext → (Ext → Nat) → Nat} {envDraw : Env → Ext → Nat} {jointAdm : Env → Prop}
    {RX : Process QX ((Ext → Nat) × BX)} {πX : (Ext → Nat) → QX} {MX : SlackDist QX}
    {C : OpenComposition.OpenComponent S Obs Dist Int Ext} {tol : Obs × Bool → Dist → Prop}
    {obs : (Ext → Nat) → Obs}
    {RC : Process QC (QX × BC)} {πC : S → QC} {drawQ : QC → Ext → Nat} {MC : SlackDist QC}
    (simX : SubstrateLaxSim G envDraw jointAdm RX πX id MX) (stepQ : QX → (Ext → Nat) → QX)
    (detX : ∀ q h b q', RX.step q (h, b) q' → q' = stepQ q h)
    (freeQX : ∀ k k' q, simX.EpochQX k q → simX.EpochQX k' q)
    (stepQX : ∀ k q h, simX.EpochQX k q → simX.EpochQX k (stepQ q h))
    (simC : OpenSubLaxSim C tol obs RC πC drawQ id MC MX πX simX.EpochX simX.EpochQX)
    (stepA : QC → QX → QC)
    (detC : ∀ q qX b q', RC.step q (qX, b) q' → q' = stepA q qX)
    (freeX : ∀ t t' x, simX.EpochX t x → simX.EpochX t' x)
    (freeQ : ∀ k k' q, simC.EpochQ k q → simC.EpochQ k' q)
    (stepQC : ∀ k q qX, simC.EpochQ k q → simC.EpochQ k (stepA q qX))
    (n δ : Nat) :
    ∀ m r, Viability.iterMap (closePathStepGain (simX.coarsenPath stepQ detX freeQX stepQX n)
        (simC.coarsenPath stepA detC freeX freeQX freeQ stepQC n) δ) m r =
      peakIter (fun x => CoreHelpers.natMax (simX.gain x (simC.drawMod (x + δ)) + simX.ε)
        (simC.gain x (x + δ) + simC.ε)) m r :=
  iterMap_eq_peakIter
    (f := fun x => CoreHelpers.natMax (simX.gain x (simC.drawMod (x + δ)) + simX.ε)
      (simC.gain x (x + δ) + simC.ε))
    (fun le => CoreHelpers.natMax_le
      (Nat.le_trans
        (Nat.add_le_add_right
          (simX.gain_mono le (simC.drawMod_mono (Nat.add_le_add_right le δ))) simX.ε)
        (CoreHelpers.le_natMax_left _ _))
      (Nat.le_trans
        (Nat.add_le_add_right (simC.gain_mono le (Nat.add_le_add_right le δ)) simC.ε)
        (CoreHelpers.le_natMax_right _ _)))
    (fun x =>
      show CoreHelpers.natMax
          (CoreHelpers.natMax x (simX.gain x (simC.drawMod (x + δ)) + simX.ε))
          (CoreHelpers.natMax x (simC.gain x (x + δ) + simC.ε)) =
        CoreHelpers.natMax x
          (CoreHelpers.natMax (simX.gain x (simC.drawMod (x + δ)) + simX.ε)
            (simC.gain x (x + δ) + simC.ε)) from
      Nat.le_antisymm
        (CoreHelpers.natMax_le
          (CoreHelpers.natMax_le (CoreHelpers.le_natMax_left _ _)
            (Nat.le_trans (CoreHelpers.le_natMax_left _ _) (CoreHelpers.le_natMax_right _ _)))
          (CoreHelpers.natMax_le (CoreHelpers.le_natMax_left _ _)
            (Nat.le_trans (CoreHelpers.le_natMax_right _ _) (CoreHelpers.le_natMax_right _ _))))
        (CoreHelpers.natMax_le
          (Nat.le_trans (CoreHelpers.le_natMax_left _ _) (CoreHelpers.le_natMax_left _ _))
          (CoreHelpers.natMax_le
            (Nat.le_trans (CoreHelpers.le_natMax_right _ _) (CoreHelpers.le_natMax_left _ _))
            (Nat.le_trans (CoreHelpers.le_natMax_right _ _) (CoreHelpers.le_natMax_right _ _)))))

/-- **Closing data are monotone along domination** (`coarsened_closing_of_coarseLe`): for a
substrate simulation `simX` at unit stride read in blocks of `n + 1`
(`SubstrateLaxSim.coarsenPath`), an open part `simC` at unit stride, and any open path simulation
`simC'` of the same component at block stride `n + 1` within the coarsening formula of `simC`
(`le : simC'.CoarseLe simC n`), at drift `δ`: if the stride-`1` gains of `simX` and `simC` with
the coupling inputs raised by `δ`, plus the closing slack `max εX εC`, are at most `Δ` (`absorb`),
then the coarse block gain of the closing of `simX`'s coarsening with `simC'` (`closePathBlockGain`
at stride bound `n + 1`) plus `simC'`'s closing slack `max εX εC'` is at most `Δ`, and the `n`-th
iterate of the closing's one-step path gain from `Δ` is `Δ`. No slack-gap premise; of `simC` only
its moduli enter (no deterministic step, no time-free epoch). One step keeps `Δ` (`excursion_le`
and `drawMod_le` bring `simC'`'s step to `simC`'s formula, whose slack sits inside the excursion
max); the radius is `closePathStepGain_iterMap_eq_of_le`; each coarse gain is at most the
`n + 1`-th iterate of a part's one-step gain (`gain_le`, `drawMod_le`), kept within `Δ` with the
extra slack `max εX εC - ε` (`iterMap_absorb_slack_of_step`); `ε_le` lowers the slack.
`coarsened_closing_of_unit` is its case at `simC' := simC.coarsenPath`. -/
theorem coarsened_closing_of_coarseLe {Ext Env QX BX S Obs Dist Int QC BC QC' BC' : Type}
    {G : Ext → (Ext → Nat) → Nat} {envDraw : Env → Ext → Nat} {jointAdm : Env → Prop}
    {RX : Process QX ((Ext → Nat) × BX)} {πX : (Ext → Nat) → QX} {MX : SlackDist QX}
    {C : OpenComposition.OpenComponent S Obs Dist Int Ext} {tol : Obs × Bool → Dist → Prop}
    {obs : (Ext → Nat) → Obs}
    {RC : Process QC (QX × BC)} {πC : S → QC} {drawQ : QC → Ext → Nat} {MC : SlackDist QC}
    {RC' : Process QC' (QX × BC')} {πC' : S → QC'} {drawQ' : QC' → Ext → Nat} {MC' : SlackDist QC'}
    (simX : SubstrateLaxSim G envDraw jointAdm RX πX id MX) (stepQ : QX → (Ext → Nat) → QX)
    (detX : ∀ q h b q', RX.step q (h, b) q' → q' = stepQ q h)
    (freeQX : ∀ k k' q, simX.EpochQX k q → simX.EpochQX k' q)
    (stepQX : ∀ k q h, simX.EpochQX k q → simX.EpochQX k (stepQ q h))
    (simC : OpenSubLaxSim C tol obs RC πC drawQ id MC MX πX simX.EpochX simX.EpochQX)
    (n : Nat)
    (simC' : OpenSubPathSim C tol obs RC' πC' drawQ' (fun k => (n + 1) * k) MC' MX πX
      simX.EpochX simX.EpochQX)
    (le : simC'.CoarseLe simC n) (δ Δ : Nat)
    (absorb : CoreHelpers.natMax (simX.gain Δ (simC.drawMod (Δ + δ))) (simC.gain Δ (Δ + δ)) +
        CoreHelpers.natMax simX.ε simC.ε ≤ Δ) :
    closePathBlockGain (simX.coarsenPath stepQ detX freeQX stepQX n) simC' δ (n + 1) Δ +
        CoreHelpers.natMax simX.ε simC'.ε ≤ Δ ∧
      Viability.iterMap (closePathStepGain (simX.coarsenPath stepQ detX freeQX stepQX n) simC' δ)
        n Δ = Δ := by
  let X' := (⟨detX, freeQX, stepQX⟩ : simX.HeldStep stepQ).coarsenPath n
  let E := CoreHelpers.natMax simX.ε simC.ε
  let hX0 := simC.drawMod (Δ + δ)
  let IC := Viability.iterMap (fun r => simC.gain r (Δ + δ) + simC.ε) n Δ
  have gX : simX.gain Δ hX0 + E ≤ Δ :=
    Nat.le_trans (Nat.add_le_add_right (CoreHelpers.le_natMax_left _ (simC.gain Δ (Δ + δ))) E)
      absorb
  have gC : simC.gain Δ (Δ + δ) + E ≤ Δ :=
    Nat.le_trans (Nat.add_le_add_right (CoreHelpers.le_natMax_right (simX.gain Δ hX0) _) E) absorb
  have hX : simX.gain Δ hX0 + simX.ε ≤ Δ :=
    Nat.le_trans (Nat.add_le_add_left (CoreHelpers.le_natMax_left _ _) _) gX
  have hC : simC.gain Δ (Δ + δ) + simC.ε ≤ Δ :=
    Nat.le_trans (Nat.add_le_add_left (CoreHelpers.le_natMax_right _ _) _) gC
  have hstep : closePathStepGain X' simC' δ Δ ≤ Δ :=
    CoreHelpers.natMax_le
      (show CoreHelpers.natMax Δ (simX.gain Δ (simC'.drawMod (Δ + δ)) + simX.ε) + 0 ≤ Δ from
        CoreHelpers.natMax_le (Nat.le_refl Δ)
          (Nat.le_trans
            (Nat.add_le_add_right (simX.gain_mono (Nat.le_refl Δ) (le.drawMod_le (Δ + δ)))
              simX.ε) hX))
      (Nat.le_trans (le.excursion_le Δ (Δ + δ)) (CoreHelpers.natMax_le (Nat.le_refl Δ) hC))
  have radius := closePathStepGain_iterMap_eq_of_le X' simC' δ hstep n
  have eX : simX.ε + (E - simX.ε) = E := Naturals.add_sub_of_le (CoreHelpers.le_natMax_left _ _)
  have eC : simC.ε + (E - simC.ε) = E := Naturals.add_sub_of_le (CoreHelpers.le_natMax_right _ _)
  have sX := iterMap_absorb_slack_of_step (g := fun r => simX.gain r hX0 + simX.ε)
    (fun le => Nat.add_le_add_right (simX.gain_mono le (Nat.le_refl hX0)) simX.ε) n Δ
    (E - simX.ε)
    (Nat.le_trans
      (Nat.le_of_eq ((Nat.add_assoc (simX.gain Δ hX0) simX.ε (E - simX.ε)).trans
        (congrArg (simX.gain Δ hX0 + ·) eX))) gX)
  have sC := iterMap_absorb_slack_of_step (g := fun r => simC.gain r (Δ + δ) + simC.ε)
    (fun le => Nat.add_le_add_right (simC.gain_mono le (Nat.le_refl (Δ + δ))) simC.ε) n Δ
    (E - simC.ε)
    (Nat.le_trans
      (Nat.le_of_eq ((Nat.add_assoc (simC.gain Δ (Δ + δ)) simC.ε (E - simC.ε)).trans
        (congrArg (simC.gain Δ (Δ + δ) + ·) eC))) gC)
  have aX : X'.gain Δ hX0 + E ≤ Δ :=
    Nat.le_trans
      (Nat.le_of_eq (((congrArg (X'.gain Δ hX0 + ·) eX).symm.trans
          (Nat.add_assoc (X'.gain Δ hX0) simX.ε (E - simX.ε)).symm).trans
        (congrArg (· + (E - simX.ε))
          (Viability.iterMap_succ_apply (fun r => simX.gain r hX0 + simX.ε) n Δ).symm))) sX
  have aC : simC.gain IC (Δ + δ) + E ≤ Δ :=
    Nat.le_trans
      (Nat.le_of_eq (((congrArg (simC.gain IC (Δ + δ) + ·) eC).symm.trans
          (Nat.add_assoc (simC.gain IC (Δ + δ)) simC.ε (E - simC.ε)).symm).trans
        (congrArg (· + (E - simC.ε))
          (Viability.iterMap_succ_apply (fun r => simC.gain r (Δ + δ) + simC.ε) n Δ).symm))) sC
  have aX' : X'.gain Δ (simC'.drawMod (Δ + δ)) + E ≤ Δ :=
    Nat.le_trans
      (Nat.add_le_add_right (X'.gain_mono (Nat.le_refl Δ) (le.drawMod_le (Δ + δ))) E) aX
  have aC' : simC'.gain Δ (Δ + δ) + E ≤ Δ :=
    Nat.le_trans (Nat.add_le_add_right (le.gain_le Δ (Δ + δ)) E) aC
  have blk : closePathBlockGain X' simC' δ (n + 1) Δ =
      CoreHelpers.natMax (X'.gain Δ (simC'.drawMod (Δ + δ))) (simC'.gain Δ (Δ + δ)) :=
    congrArg (fun ρ => CoreHelpers.natMax (X'.gain Δ (simC'.drawMod (ρ + δ))) (simC'.gain Δ (ρ + δ)))
      radius
  have slack : CoreHelpers.natMax simX.ε simC'.ε ≤ E :=
    CoreHelpers.natMax_le (CoreHelpers.le_natMax_left _ _)
      (Nat.le_trans le.ε_le (CoreHelpers.le_natMax_right _ _))
  exact ⟨Nat.le_trans (Nat.add_le_add (Nat.le_of_eq blk) slack) (natMax_add_le_of_add_le aX' aC'),
    radius⟩

/-- **The stride-`1` closing at `Δ` gives the closing of the coarsened parts at `Δ`, with in-block
radius `Δ`** (`coarsened_closing_of_unit`): for a substrate simulation `simX` and an open part
`simC` at unit stride, both read in blocks of `n + 1` (`coarsenPath`), at drift `δ`, if the
stride-`1` gains with the coupling inputs raised by `δ`, plus the closing slack `max εX εC`, are at
most `Δ` (`absorb`), then the coarse block gain of the closing (`closePathBlockGain` at stride bound
`n + 1`) plus that slack is at most `Δ`, and the `n`-th iterate of the closing's one-step path gain
from `Δ` is `Δ`. No slack-gap premise. It is the case of `coarsened_closing_of_coarseLe` at the
part's own coarsening (`held.coarsenPath freeX freeQX n`, with comparison
`held.coarseLe freeX freeQX n`). At `δ = 0` the premise is the stride-`1` closing absorption
itself. -/
theorem coarsened_closing_of_unit {Ext Env QX BX S Obs Dist Int QC BC : Type}
    {G : Ext → (Ext → Nat) → Nat} {envDraw : Env → Ext → Nat} {jointAdm : Env → Prop}
    {RX : Process QX ((Ext → Nat) × BX)} {πX : (Ext → Nat) → QX} {MX : SlackDist QX}
    {C : OpenComposition.OpenComponent S Obs Dist Int Ext} {tol : Obs × Bool → Dist → Prop}
    {obs : (Ext → Nat) → Obs}
    {RC : Process QC (QX × BC)} {πC : S → QC} {drawQ : QC → Ext → Nat} {MC : SlackDist QC}
    (simX : SubstrateLaxSim G envDraw jointAdm RX πX id MX) (stepQ : QX → (Ext → Nat) → QX)
    (detX : ∀ q h b q', RX.step q (h, b) q' → q' = stepQ q h)
    (freeQX : ∀ k k' q, simX.EpochQX k q → simX.EpochQX k' q)
    (stepQX : ∀ k q h, simX.EpochQX k q → simX.EpochQX k (stepQ q h))
    (simC : OpenSubLaxSim C tol obs RC πC drawQ id MC MX πX simX.EpochX simX.EpochQX)
    (stepA : QC → QX → QC)
    (detC : ∀ q qX b q', RC.step q (qX, b) q' → q' = stepA q qX)
    (freeX : ∀ t t' x, simX.EpochX t x → simX.EpochX t' x)
    (freeQ : ∀ k k' q, simC.EpochQ k q → simC.EpochQ k' q)
    (stepQC : ∀ k q qX, simC.EpochQ k q → simC.EpochQ k (stepA q qX))
    (n δ Δ : Nat)
    (absorb : CoreHelpers.natMax (simX.gain Δ (simC.drawMod (Δ + δ))) (simC.gain Δ (Δ + δ)) +
        CoreHelpers.natMax simX.ε simC.ε ≤ Δ) :
    closePathBlockGain (simX.coarsenPath stepQ detX freeQX stepQX n)
        (simC.coarsenPath stepA detC freeX freeQX freeQ stepQC n) δ (n + 1) Δ +
        CoreHelpers.natMax simX.ε simC.ε ≤ Δ ∧
      Viability.iterMap (closePathStepGain (simX.coarsenPath stepQ detX freeQX stepQX n)
        (simC.coarsenPath stepA detC freeX freeQX freeQ stepQC n) δ) n Δ = Δ :=
  let held : simC.HeldStep stepA := ⟨detC, freeQ, stepQC⟩
  coarsened_closing_of_coarseLe simX stepQ detX freeQX stepQX simC n
    (held.coarsenPath freeX freeQX n) (held.coarseLe freeX freeQX n) δ Δ absorb

/-- For two unit simulations read in blocks with both slack gaps at most one, coarse absorption
at drift δ is equivalent to unit absorption at coupling radius Δ + δ. -/
theorem coarsened_closing_absorb_iff_drift {Ext Env QX BX S Obs Dist Int QC BC : Type}
    {G : Ext → (Ext → Nat) → Nat} {envDraw : Env → Ext → Nat} {jointAdm : Env → Prop}
    {RX : Process QX ((Ext → Nat) × BX)} {πX : (Ext → Nat) → QX} {MX : SlackDist QX}
    {C : OpenComposition.OpenComponent S Obs Dist Int Ext} {tol : Obs × Bool → Dist → Prop}
    {obs : (Ext → Nat) → Obs}
    {RC : Process QC (QX × BC)} {πC : S → QC} {drawQ : QC → Ext → Nat} {MC : SlackDist QC}
    (simX : SubstrateLaxSim G envDraw jointAdm RX πX id MX) (stepQ : QX → (Ext → Nat) → QX)
    (detX : ∀ q h b q', RX.step q (h, b) q' → q' = stepQ q h)
    (freeQX : ∀ k k' q, simX.EpochQX k q → simX.EpochQX k' q)
    (stepQX : ∀ k q h, simX.EpochQX k q → simX.EpochQX k (stepQ q h))
    (simC : OpenSubLaxSim C tol obs RC πC drawQ id MC MX πX simX.EpochX simX.EpochQX)
    (stepA : QC → QX → QC)
    (detC : ∀ q qX b q', RC.step q (qX, b) q' → q' = stepA q qX)
    (freeX : ∀ t t' x, simX.EpochX t x → simX.EpochX t' x)
    (freeQ : ∀ k k' q, simC.EpochQ k q → simC.EpochQ k' q)
    (stepQC : ∀ k q qX, simC.EpochQ k q → simC.EpochQ k (stepA q qX))
    (n δ Δ : Nat)
    (gapX : CoreHelpers.natMax simX.ε simC.ε ≤ simX.ε + 1)
    (gapC : CoreHelpers.natMax simX.ε simC.ε ≤ simC.ε + 1) :
    closePathBlockGain (simX.coarsenPath stepQ detX freeQX stepQX n)
        (simC.coarsenPath stepA detC freeX freeQX freeQ stepQC n) δ (n + 1) Δ +
        CoreHelpers.natMax simX.ε simC.ε ≤ Δ ↔
      CoreHelpers.natMax (simX.gain Δ (simC.drawMod (Δ + δ))) (simC.gain Δ (Δ + δ)) +
        CoreHelpers.natMax simX.ε simC.ε ≤ Δ :=
  ⟨coarsened_closed_absorb_unit_drift simX stepQ detX freeQX stepQX simC stepA detC freeX freeQ
      stepQC n δ Δ gapX gapC,
    fun h => (coarsened_closing_of_unit simX stepQ detX freeQX stepQX simC stepA detC freeX freeQ
      stepQC n δ Δ h).1⟩

/-- With both slack gaps at most one, zero-drift absorption of the two coarsenings at block
length n + 1 is equivalent to unit absorption at the same radius. -/
theorem coarsened_closing_absorb_iff {Ext Env QX BX S Obs Dist Int QC BC : Type}
    {G : Ext → (Ext → Nat) → Nat} {envDraw : Env → Ext → Nat} {jointAdm : Env → Prop}
    {RX : Process QX ((Ext → Nat) × BX)} {πX : (Ext → Nat) → QX} {MX : SlackDist QX}
    {C : OpenComposition.OpenComponent S Obs Dist Int Ext} {tol : Obs × Bool → Dist → Prop}
    {obs : (Ext → Nat) → Obs}
    {RC : Process QC (QX × BC)} {πC : S → QC} {drawQ : QC → Ext → Nat} {MC : SlackDist QC}
    (simX : SubstrateLaxSim G envDraw jointAdm RX πX id MX) (stepQ : QX → (Ext → Nat) → QX)
    (detX : ∀ q h b q', RX.step q (h, b) q' → q' = stepQ q h)
    (freeQX : ∀ k k' q, simX.EpochQX k q → simX.EpochQX k' q)
    (stepQX : ∀ k q h, simX.EpochQX k q → simX.EpochQX k (stepQ q h))
    (simC : OpenSubLaxSim C tol obs RC πC drawQ id MC MX πX simX.EpochX simX.EpochQX)
    (stepA : QC → QX → QC)
    (detC : ∀ q qX b q', RC.step q (qX, b) q' → q' = stepA q qX)
    (freeX : ∀ t t' x, simX.EpochX t x → simX.EpochX t' x)
    (freeQ : ∀ k k' q, simC.EpochQ k q → simC.EpochQ k' q)
    (stepQC : ∀ k q qX, simC.EpochQ k q → simC.EpochQ k (stepA q qX))
    (n Δ : Nat)
    (gapX : CoreHelpers.natMax simX.ε simC.ε ≤ simX.ε + 1)
    (gapC : CoreHelpers.natMax simX.ε simC.ε ≤ simC.ε + 1) :
    closePathBlockGain (simX.coarsenPath stepQ detX freeQX stepQX n)
        (simC.coarsenPath stepA detC freeX freeQX freeQ stepQC n) 0 (n + 1) Δ +
        CoreHelpers.natMax simX.ε simC.ε ≤ Δ ↔
      CoreHelpers.natMax (simX.gain Δ (simC.drawMod Δ)) (simC.gain Δ Δ) +
        CoreHelpers.natMax simX.ε simC.ε ≤ Δ :=
  coarsened_closing_absorb_iff_drift simX stepQ detX freeQX stepQX simC stepA detC freeX freeQ
    stepQC n 0 Δ gapX gapC

/-- For a nonempty list of paths above their unit coarsening formulas, coarse absorption at
any stride bound gives the unit list bound at coupling radius Δ + δ when the closing slack
exceeds the substrate slack and each member slack by at most one. -/
theorem composeList_coarsened_closed_absorb_unit
    {α S Obs Dist Int Ext Env QX BX Q Q' BQ BQ' : Type}
    {G : Ext → (Ext → Nat) → Nat} {envDraw : Env → Ext → Nat} {jointAdm : Env → Prop}
    {RX : Process QX ((Ext → Nat) × BX)} {πX : (Ext → Nat) → QX} {MX : SlackDist QX}
    {comp : α → OpenComposition.OpenComponent S Obs Dist Int Ext} {init : α → S}
    (contract : (i : α) → OpenComposition.InterfaceContract (comp i) (init i))
    {obsFn : (Ext → Nat) → Obs}
    {R : α → Process Q (QX × BQ)} {R' : α → Process Q' (QX × BQ')}
    {π : α → S → Q} {π' : α → S → Q'} {drawQ : α → Q → Ext → Nat} {drawQ' : α → Q' → Ext → Nat}
    {M : α → SlackDist Q} {M' : α → SlackDist Q'}
    (simX : SubstrateLaxSim G envDraw jointAdm RX πX id MX) (stepQ : QX → (Ext → Nat) → QX)
    (detX : ∀ q h b q', RX.step q (h, b) q' → q' = stepQ q h)
    (freeQX : ∀ k k' q, simX.EpochQX k q → simX.EpochQX k' q)
    (stepQX : ∀ k q h, simX.EpochQX k q → simX.EpochQX k (stepQ q h))
    (sim : (i : α) → OpenSubLaxSim (comp i) (contract i).tol obsFn (R i) (π i) (drawQ i)
      id (M i) MX πX simX.EpochX simX.EpochQX)
    (n : Nat)
    (sim' : (i : α) → OpenSubPathSim (comp i) (contract i).tol obsFn (R' i) (π' i) (drawQ' i)
      (fun k => (n + 1) * k) (M' i) MX πX simX.EpochX simX.EpochQX)
    (head : α) (tail : List α)
    (ge : ∀ i, i = head ∨ i ∈ tail → (sim' i).CoarseGe (sim i) n) (Mstride δ Δ : Nat)
    (gapX : CoreHelpers.natMax simX.ε (composeListPathSim contract sim' head tail).ε ≤ simX.ε + 1)
    (gap : ∀ i, i = head ∨ i ∈ tail →
      CoreHelpers.natMax simX.ε (composeListPathSim contract sim' head tail).ε ≤ (sim i).ε + 1)
    (absorb : closePathBlockGain (simX.coarsenPath stepQ detX freeQX stepQX n)
        (composeListPathSim contract sim' head tail) δ Mstride Δ +
        CoreHelpers.natMax simX.ε (composeListPathSim contract sim' head tail).ε ≤ Δ) :
    CoreHelpers.natMax
        (simX.gain Δ (OpenComposition.listSum (fun i => (sim i).drawMod (Δ + δ)) head tail))
        (OpenComposition.listMax (fun i => (sim i).gain Δ (Δ + δ)) head tail) +
      CoreHelpers.natMax simX.ε (OpenComposition.listMax (fun i => (sim i).ε) head tail) ≤ Δ := by
  let E := CoreHelpers.natMax simX.ε (composeListPathSim contract sim' head tail).ε
  have memberSlack (i) (hi : i = head ∨ i ∈ tail) : (sim i).ε ≤ E := calc
    _ ≤ (sim' i).ε := (ge i hi).ε_ge
    _ ≤ OpenComposition.listMax (fun j => (sim' j).ε) head tail :=
      le_listMax_of_mem (fun j => (sim' j).ε) tail head i hi
    _ = (composeListPathSim contract sim' head tail).ε :=
      (composeListPathSim_ε_eq_max contract sim' tail head).symm
    _ ≤ E := CoreHelpers.le_natMax_right _ _
  have slack : CoreHelpers.natMax simX.ε (OpenComposition.listMax (fun i => (sim i).ε) head tail) ≤ E :=
    CoreHelpers.natMax_le (CoreHelpers.le_natMax_left _ _)
      ((listMax_add_le_iff _ 0 E tail head).mpr memberSlack)
  have bound := coarsened_closed_absorb_unit_of_reflect simX stepQ detX freeQX stepQX
    (composeListSim contract sim head tail) n (composeListPathSim contract sim' head tail) Mstride δ Δ
    (fun r => calc
      _ = _ := composeListSim_drawMod_eq_sum contract sim r tail head
      _ ≤ _ := listSum_le_listSum tail head (fun i hi => (ge i hi).drawMod_ge r)
      _ = _ := (composeListPathSim_drawMod_eq_sum contract sim' r tail head).symm)
    (fun ρ h => by
      rw [composeListSim_gain_eq_max]
      rw [composeListPathSim_gain_eq_max] at h
      exact (listMax_add_le_iff _ E Δ tail head).mpr (fun i hi =>
        (ge i hi).absorb_unit (memberSlack i hi) (gap i hi)
          ((listMax_add_le_iff _ E Δ tail head).mp h i hi))) gapX absorb
  rw [composeListSim_drawMod_eq_sum, composeListSim_gain_eq_max] at bound
  exact Nat.le_trans (Nat.add_le_add_left slack _) bound

/-- With both member comparisons and the unit slack-gap bounds for substrate and members,
the parts-first closing at stride bound n + 1 absorbs iff the drifted unit list bound holds. -/
theorem composeList_coarsened_closing_absorb_iff
    {α S Obs Dist Int Ext Env QX BX Q Q' BQ BQ' : Type}
    {G : Ext → (Ext → Nat) → Nat} {envDraw : Env → Ext → Nat} {jointAdm : Env → Prop}
    {RX : Process QX ((Ext → Nat) × BX)} {πX : (Ext → Nat) → QX} {MX : SlackDist QX}
    {comp : α → OpenComposition.OpenComponent S Obs Dist Int Ext} {init : α → S}
    (contract : (i : α) → OpenComposition.InterfaceContract (comp i) (init i))
    {obsFn : (Ext → Nat) → Obs}
    {R : α → Process Q (QX × BQ)} {R' : α → Process Q' (QX × BQ')}
    {π : α → S → Q} {π' : α → S → Q'} {drawQ : α → Q → Ext → Nat} {drawQ' : α → Q' → Ext → Nat}
    {M : α → SlackDist Q} {M' : α → SlackDist Q'}
    (simX : SubstrateLaxSim G envDraw jointAdm RX πX id MX) (stepQ : QX → (Ext → Nat) → QX)
    (detX : ∀ q h b q', RX.step q (h, b) q' → q' = stepQ q h)
    (freeQX : ∀ k k' q, simX.EpochQX k q → simX.EpochQX k' q)
    (stepQX : ∀ k q h, simX.EpochQX k q → simX.EpochQX k (stepQ q h))
    (sim : (i : α) → OpenSubLaxSim (comp i) (contract i).tol obsFn (R i) (π i) (drawQ i)
      id (M i) MX πX simX.EpochX simX.EpochQX)
    (n : Nat)
    (sim' : (i : α) → OpenSubPathSim (comp i) (contract i).tol obsFn (R' i) (π' i) (drawQ' i)
      (fun k => (n + 1) * k) (M' i) MX πX simX.EpochX simX.EpochQX)
    (head : α) (tail : List α)
    (le : ∀ i, i = head ∨ i ∈ tail → (sim' i).CoarseLe (sim i) n)
    (ge : ∀ i, i = head ∨ i ∈ tail → (sim' i).CoarseGe (sim i) n) (δ Δ : Nat)
    (gapX : CoreHelpers.natMax simX.ε (composeListPathSim contract sim' head tail).ε ≤ simX.ε + 1)
    (gap : ∀ i, i = head ∨ i ∈ tail →
      CoreHelpers.natMax simX.ε (composeListPathSim contract sim' head tail).ε ≤ (sim i).ε + 1) :
    closePathBlockGain (simX.coarsenPath stepQ detX freeQX stepQX n)
        (composeListPathSim contract sim' head tail) δ (n + 1) Δ +
        CoreHelpers.natMax simX.ε (composeListPathSim contract sim' head tail).ε ≤ Δ ↔
    CoreHelpers.natMax
        (simX.gain Δ (OpenComposition.listSum (fun i => (sim i).drawMod (Δ + δ)) head tail))
        (OpenComposition.listMax (fun i => (sim i).gain Δ (Δ + δ)) head tail) +
      CoreHelpers.natMax simX.ε (OpenComposition.listMax (fun i => (sim i).ε) head tail) ≤ Δ := by
  refine ⟨composeList_coarsened_closed_absorb_unit contract simX stepQ detX freeQX stepQX sim n
    sim' head tail ge (n + 1) δ Δ gapX gap, ?_⟩
  intro h
  apply (coarsened_closing_of_coarseLe simX stepQ detX freeQX stepQX (composeListSim contract sim head tail)
    n (composeListPathSim contract sim' head tail) (composeListPathSim_coarseLe contract sim' sim n
      tail head le) δ Δ ?_).1
  rw [composeListSim_drawMod_eq_sum, composeListSim_gain_eq_max, composeListSim_ε_eq_max]
  exact h

/-- **At drift `0`, with slack gaps at most `1`, the closing of the coarsened parts and the closed
unit simulation read in blocks absorb at the same `Δ`** (`close_coarsen_absorb_iff`): for a
substrate simulation `simX` and an open part `simC` at unit stride, assume their macro transitions
agree with `stepQ` and `stepA` respectively, each step preserves its own macro epoch, and the
substrate fine epoch and both macro epochs are independent of time. If every closed macro
transition agrees with `stepCl` (`detCl`), the following are equivalent at every `Δ`:
the closing of the two parts each read in blocks of `n + 1` absorbs at `Δ` (drift `0`) with
in-block radius `Δ`; and the closed stride-`1` simulation (`closed_laxSim` at stride bound `1`)
read in blocks of `n + 1` (`LaxSim.coarsen`) absorbs at `Δ` with in-block radius `Δ`. Both are
equivalent to the stride-`1` closing absorption at `Δ`: on the left by
`coarsened_closing_absorb_iff` and `coarsened_closing_of_unit`; on the right by `iterMap_absorb_iff`, `peakIter_le_of_absorb` and
`le_peakIter`. Under absorption both in-block radii are `Δ`. This is about closing data only: the
macro certificates are not compared (the parts-first route certifies against held inputs, the
closed-first route against the iterated closed step); the certificate is a separate premise of each
kernel, and at drift `0` the parts-first data feed `closed_path_lax_kernel` only when, for each
state in the certificate set and each `i < Mstride`, both held path values have directed distance
zero to their respective block-start values. The three-part witness gives a counterexample to
extending this equivalence to arbitrary positive drift. At `Δ = 7`, the closed-first bound follows
from `three_part_close_coarsen_seven`. At that radius and `δ = 120`, failure of the parts-first
bound for `tripleCoarse` follows from `three_part_routes_absorb_iff` and `uniform_drift_absorb_fails`. -/
theorem close_coarsen_absorb_iff {Ext Env QX BX S Obs Dist Int QC BC : Type}
    {G : Ext → (Ext → Nat) → Nat} {envDraw : Env → Ext → Nat} {jointAdm : Env → Prop}
    {RX : Process QX ((Ext → Nat) × BX)} {πX : (Ext → Nat) → QX} {MX : SlackDist QX}
    {C : OpenComposition.OpenComponent S Obs Dist Int Ext} {init : S}
    (c : OpenComposition.InterfaceContract C init) (obs : (Ext → Nat) → Obs)
    {RC : Process QC (QX × BC)} {πC : S → QC} {drawQ : QC → Ext → Nat} {MC : SlackDist QC}
    (channel : Bool → Nat → Env → Bool)
    (simX : SubstrateLaxSim G envDraw jointAdm RX πX id MX) (stepQ : QX → (Ext → Nat) → QX)
    (detX : ∀ q h b q', RX.step q (h, b) q' → q' = stepQ q h)
    (freeQX : ∀ k k' q, simX.EpochQX k q → simX.EpochQX k' q)
    (stepQX : ∀ k q h, simX.EpochQX k q → simX.EpochQX k (stepQ q h))
    (simC : OpenSubLaxSim C c.tol obs RC πC drawQ id MC MX πX simX.EpochX simX.EpochQX)
    (stepA : QC → QX → QC)
    (detC : ∀ q qX b q', RC.step q (qX, b) q' → q' = stepA q qX)
    (freeX : ∀ t t' x, simX.EpochX t x → simX.EpochX t' x)
    (freeQ : ∀ k k' q, simC.EpochQ k q → simC.EpochQ k' q)
    (stepQC : ∀ k q qX, simC.EpochQ k q → simC.EpochQ k (stepA q qX))
    (stepCl : QX × QC → QX × QC)
    (detCl : ∀ q b q', (closedMacroProcess RX RC drawQ).step q b q' → q' = stepCl q)
    (n Δ : Nat)
    (gapX : CoreHelpers.natMax simX.ε simC.ε ≤ simX.ε + 1)
    (gapC : CoreHelpers.natMax simX.ε simC.ε ≤ simC.ε + 1) :
    (closePathBlockGain (simX.coarsenPath stepQ detX freeQX stepQX n)
          (simC.coarsenPath stepA detC freeX freeQX freeQ stepQC n) 0 (n + 1) Δ +
          CoreHelpers.natMax simX.ε simC.ε ≤ Δ ∧
        Viability.iterMap (closePathStepGain (simX.coarsenPath stepQ detX freeQX stepQX n)
          (simC.coarsenPath stepA detC freeX freeQX freeQ stepQC n) 0) n Δ = Δ) ↔
      (((closed_laxSim ThreePartWitness.strict_id 1 ThreePartWitness.stride_id_le_one c obs channel
            simX simC).coarsen stepCl detCl n).α Δ +
          ((closed_laxSim ThreePartWitness.strict_id 1 ThreePartWitness.stride_id_le_one c obs
            channel simX simC).coarsen stepCl detCl n).ε ≤ Δ ∧
        ((closed_laxSim ThreePartWitness.strict_id 1 ThreePartWitness.stride_id_le_one c obs channel
            simX simC).coarsen stepCl detCl n).β Δ = Δ) :=
  let U := closed_laxSim ThreePartWitness.strict_id 1 ThreePartWitness.stride_id_le_one c obs
    channel simX simC
  have mono : ∀ {a b : Nat}, a ≤ b → U.α a + U.ε ≤ U.α b + U.ε :=
    fun le => Nat.add_le_add_right (U.α_mono le) U.ε
  have e := Viability.iterMap_succ_apply (fun x => U.α x + U.ε) n Δ
  let X' := (⟨detX, freeQX, stepQX⟩ : simX.HeldStep stepQ).coarsenPath n
  let C' := (⟨detC, freeQ, stepQC⟩ : simC.HeldStep stepA).coarsenPath freeX freeQX n
  have left : (closePathBlockGain X' C' 0 (n + 1) Δ + CoreHelpers.natMax simX.ε simC.ε ≤ Δ ∧
        Viability.iterMap (closePathStepGain X' C' 0) n Δ = Δ) ↔ U.α Δ + U.ε ≤ Δ :=
    ⟨fun h => (coarsened_closing_absorb_iff simX stepQ detX freeQX stepQX simC stepA detC freeX
        freeQ stepQC n Δ gapX gapC).mp h.1,
      coarsened_closing_of_unit simX stepQ detX freeQX stepQX simC stepA detC freeX freeQ
        stepQC n 0 Δ⟩
  have right : ((U.coarsen stepCl detCl n).α Δ + (U.coarsen stepCl detCl n).ε ≤ Δ ∧
        (U.coarsen stepCl detCl n).β Δ = Δ) ↔ U.α Δ + U.ε ≤ Δ :=
    ⟨fun h => (iterMap_absorb_iff mono n Δ).mp (Nat.le_trans (Nat.le_of_eq e) h.1),
      fun h => ⟨Nat.le_trans (Nat.le_of_eq e.symm) ((iterMap_absorb_iff mono n Δ).mpr h),
        Nat.le_antisymm (peakIter_le_of_absorb mono h n (Nat.le_refl Δ))
          (le_peakIter (fun x => U.α x + U.ε) n Δ)⟩⟩
  left.trans right.symm

/-! ## A sealed level read in blocks: trees of products and sealings at unit stride -/

/-- **At stride bound `1` a tree's inner conditions hold on and above the diagonal**
(`SealTree.inner_at_unit`): for a tree `SealTree 1 stride_le sim g inner` of products and sealings
(any `σ` with `σ (k + 1) - σ k ≤ 1`), `inner Δ ρ` holds whenever `Δ ≤ ρ`. By induction over the
tree: a leaf's condition is `True`, a product's is the conjunction of its parts', and a sealing
adds that `1 - 1 = 0` iterates of its one-step gain from `Δ` stay within `ρ`, which is `Δ ≤ ρ`
by definition. So at unit stride the premise `hInner` of `sealTree_closed_absorb` and
`sealTree_closed_lax_kernel` at `ρ ≥ Δ` is automatic. -/
theorem SealTree.inner_at_unit {σ : Nat → Nat} {stride_le : ∀ k, σ (k + 1) - σ k ≤ 1}
    {S Obs Dist Int Ext QX QA BA : Type}
    {C : OpenComposition.OpenComponent S Obs Dist Int Ext}
    {tol : Obs × Bool → Dist → Prop} {obs : (Ext → Nat) → Obs} {RA : Process QA (QX × BA)}
    {πA : S → QA} {drawQA : QA → Ext → Nat} {MA : SlackDist QA} {MX : SlackDist QX}
    {πX : (Ext → Nat) → QX} {EpochX : Nat → (Ext → Nat) → Prop} {EpochQX : Nat → QX → Prop}
    {sim : OpenSubLaxSim C tol obs RA πA drawQA σ MA MX πX EpochX EpochQX}
    {g : Nat → Nat → Nat} {inner : Nat → Nat → Prop} (h : SealTree 1 stride_le sim g inner) :
    ∀ {Δ ρ : Nat}, Δ ≤ ρ → inner Δ ρ := by
  induction h with
  | leaf _ =>
    intro _ _ _
    exact trivial
  | pair _ _ ihA ihB =>
    intro _ _ hΔ
    exact ⟨ihA hΔ, ihB hΔ⟩
  | sealEnv _ _ _ _ _ _ _ _ _ _ _ ih =>
    intro _ _ hΔ
    exact ⟨ih hΔ, hΔ⟩

/-- **At stride bound `1` a tree's gain bound is exact on the diagonal**
(`SealTree.gain_eq_at_unit`): for a tree `SealTree 1 stride_le sim g inner` of products and
sealings (any `σ` with `σ (k + 1) - σ k ≤ 1`), `sim.gain Δ Δ = g Δ Δ` for every `Δ`.
`SealTree.gain_le` at `rY = ρ = Δ`, with the inner condition from `SealTree.inner_at_unit`,
gives `≤`; `≥` is by induction over the tree (a leaf is equality, a product `natMax_le_natMax`,
and a sealing reads the sealed part's gain at outer radius `max Δ Δ`, since its hidden excursion
iterate is `1 - 1 = 0` steps, so `gain_mono` and `le_natMax_left` give it). So at unit stride the
bound the tree records adds nothing over `sim.gain` on the diagonal: the absorption premise of
`sealTree_closed_absorb` at `ρ = Δ` is the plain closing absorption in `sim.gain`. Off the
diagonal no equality is stated (the sealing's hidden term reads its modulus at `Δ` in `sim.gain`
and at `ρ` in `g`). -/
theorem SealTree.gain_eq_at_unit {σ : Nat → Nat} {stride_le : ∀ k, σ (k + 1) - σ k ≤ 1}
    {S Obs Dist Int Ext QX QA BA : Type}
    {C : OpenComposition.OpenComponent S Obs Dist Int Ext}
    {tol : Obs × Bool → Dist → Prop} {obs : (Ext → Nat) → Obs} {RA : Process QA (QX × BA)}
    {πA : S → QA} {drawQA : QA → Ext → Nat} {MA : SlackDist QA} {MX : SlackDist QX}
    {πX : (Ext → Nat) → QX} {EpochX : Nat → (Ext → Nat) → Prop} {EpochQX : Nat → QX → Prop}
    {sim : OpenSubLaxSim C tol obs RA πA drawQA σ MA MX πX EpochX EpochQX}
    {g : Nat → Nat → Nat} {inner : Nat → Nat → Prop} (h : SealTree 1 stride_le sim g inner) :
    ∀ Δ, sim.gain Δ Δ = g Δ Δ := by
  have ge : ∀ Δ, g Δ Δ ≤ sim.gain Δ Δ := by
    induction h with
    | leaf _ => exact fun _ => Nat.le_refl _
    | pair _ _ ihA ihB => exact fun Δ => natMax_le_natMax (ihA Δ) (ihB Δ)
    | sealEnv _ _ _ _ _ _ _ _ _ _ _ ih =>
      exact fun Δ => natMax_le_natMax
        (Nat.le_trans (ih Δ)
          (OpenSubLaxSim.gain_mono _ (Nat.le_refl Δ) (CoreHelpers.le_natMax_left Δ Δ)))
        (Nat.le_refl _)
  exact fun Δ =>
    Nat.le_antisymm (h.gain_le (Nat.le_refl Δ) (h.inner_at_unit (Nat.le_refl Δ))) (ge Δ)

/-- **The coarse closing of a tree's root gives the tree's own absorption at `ρ = Δ`, at every
drift** (`sealTree_coarsened_absorb_unit`): for a substrate simulation `simX` and an open part
`simC` at unit stride with the premises of `coarsenPath` (deterministic macro steps, time-free
epochs, epochs kept by the step), where `simC` is a tree of products and sealings at stride bound
`1` (`hT`), and with the closing slack `max εX εC` within `1` of each part's own slack (`gapX`,
`gapC`): at every block length `n + 1` and every drift `δ`, if the closing of the two read in
blocks absorbs at `Δ`, then the tree's absorption premise of `sealTree_closed_absorb` holds at
`ρ = Δ` (its inner condition there is `SealTree.inner_at_unit`). It is
`coarsened_closed_absorb_unit` read in the tree's bound by `SealTree.gain_eq_at_unit`. So a
failure of the tree's absorption premise at `ρ = Δ` is a failure of the coarse closing's
absorption at `Δ` at every block length and every drift. It is about absorption only. -/
theorem sealTree_coarsened_absorb_unit {Ext Env QX BX S Obs Dist Int QC BC : Type}
    {G : Ext → (Ext → Nat) → Nat} {envDraw : Env → Ext → Nat} {jointAdm : Env → Prop}
    {RX : Process QX ((Ext → Nat) × BX)} {πX : (Ext → Nat) → QX} {MX : SlackDist QX}
    {C : OpenComposition.OpenComponent S Obs Dist Int Ext} {tol : Obs × Bool → Dist → Prop}
    {obs : (Ext → Nat) → Obs}
    {RC : Process QC (QX × BC)} {πC : S → QC} {drawQ : QC → Ext → Nat} {MC : SlackDist QC}
    {stride_le : ∀ k, id (k + 1) - id k ≤ 1}
    (simX : SubstrateLaxSim G envDraw jointAdm RX πX id MX) (stepQ : QX → (Ext → Nat) → QX)
    (detX : ∀ q h b q', RX.step q (h, b) q' → q' = stepQ q h)
    (freeQX : ∀ k k' q, simX.EpochQX k q → simX.EpochQX k' q)
    (stepQX : ∀ k q h, simX.EpochQX k q → simX.EpochQX k (stepQ q h))
    (simC : OpenSubLaxSim C tol obs RC πC drawQ id MC MX πX simX.EpochX simX.EpochQX)
    {g : Nat → Nat → Nat} {inner : Nat → Nat → Prop} (hT : SealTree 1 stride_le simC g inner)
    (stepA : QC → QX → QC)
    (detC : ∀ q qX b q', RC.step q (qX, b) q' → q' = stepA q qX)
    (freeX : ∀ t t' x, simX.EpochX t x → simX.EpochX t' x)
    (freeQ : ∀ k k' q, simC.EpochQ k q → simC.EpochQ k' q)
    (stepQC : ∀ k q qX, simC.EpochQ k q → simC.EpochQ k (stepA q qX))
    (n δ Δ : Nat)
    (gapX : CoreHelpers.natMax simX.ε simC.ε ≤ simX.ε + 1)
    (gapC : CoreHelpers.natMax simX.ε simC.ε ≤ simC.ε + 1)
    (absorb : closePathBlockGain (simX.coarsenPath stepQ detX freeQX stepQX n)
        (simC.coarsenPath stepA detC freeX freeQX freeQ stepQC n) δ (n + 1) Δ +
        CoreHelpers.natMax simX.ε simC.ε ≤ Δ) :
    CoreHelpers.natMax (simX.gain Δ (simC.drawMod Δ)) (g Δ Δ) +
      CoreHelpers.natMax simX.ε simC.ε ≤ Δ :=
  Nat.le_trans
    (Nat.add_le_add_right
      (natMax_le_natMax (Nat.le_refl _) (Nat.le_of_eq (hT.gain_eq_at_unit Δ).symm)) _)
    (coarsened_closed_absorb_unit simX stepQ detX freeQX stepQX simC stepA detC freeX freeQ
      stepQC n δ Δ gapX gapC absorb)

/-- **A tree's absorption at an outer radius `ρ ≥ Δ + δ` gives the coarse closing of its root at
drift `δ`, with in-block radius `Δ`** (`sealTree_coarsened_closing`): for a substrate simulation
`simX` and an open part `simC` at unit stride with the premises of `coarsenPath`, where `simC` is
a tree of products and sealings (`hT`, recorded at a stride bound `Mstride`), if the tree's
absorption premise of `sealTree_closed_absorb` holds at `Δ` and an outer radius `ρ ≥ Δ + δ`
(`hρ`, `absorb`) with the tree's inner conditions there (`hInner`), then at every block length
`n + 1` the closing of the two read in blocks absorbs at `Δ` at drift `δ`, and the `n`-th iterate
of its one-step path gain from `Δ` is `Δ`. No slack-gap premise. It is `coarsened_closing_of_unit`
fed by `SealTree.gain_le` at `rY = Δ + δ ≤ ρ` and by `drawMod_mono`. It is about closing data:
no certificate or kernel at block length `n + 1` is built from it here. -/
theorem sealTree_coarsened_closing {Ext Env QX BX S Obs Dist Int QC BC : Type}
    {G : Ext → (Ext → Nat) → Nat} {envDraw : Env → Ext → Nat} {jointAdm : Env → Prop}
    {RX : Process QX ((Ext → Nat) × BX)} {πX : (Ext → Nat) → QX} {MX : SlackDist QX}
    {C : OpenComposition.OpenComponent S Obs Dist Int Ext} {tol : Obs × Bool → Dist → Prop}
    {obs : (Ext → Nat) → Obs}
    {RC : Process QC (QX × BC)} {πC : S → QC} {drawQ : QC → Ext → Nat} {MC : SlackDist QC}
    {Mstride : Nat} {stride_le : ∀ k, id (k + 1) - id k ≤ Mstride}
    (simX : SubstrateLaxSim G envDraw jointAdm RX πX id MX) (stepQ : QX → (Ext → Nat) → QX)
    (detX : ∀ q h b q', RX.step q (h, b) q' → q' = stepQ q h)
    (freeQX : ∀ k k' q, simX.EpochQX k q → simX.EpochQX k' q)
    (stepQX : ∀ k q h, simX.EpochQX k q → simX.EpochQX k (stepQ q h))
    (simC : OpenSubLaxSim C tol obs RC πC drawQ id MC MX πX simX.EpochX simX.EpochQX)
    {g : Nat → Nat → Nat} {inner : Nat → Nat → Prop} (hT : SealTree Mstride stride_le simC g inner)
    (stepA : QC → QX → QC)
    (detC : ∀ q qX b q', RC.step q (qX, b) q' → q' = stepA q qX)
    (freeX : ∀ t t' x, simX.EpochX t x → simX.EpochX t' x)
    (freeQ : ∀ k k' q, simC.EpochQ k q → simC.EpochQ k' q)
    (stepQC : ∀ k q qX, simC.EpochQ k q → simC.EpochQ k (stepA q qX))
    (n δ Δ ρ : Nat) (hρ : Δ + δ ≤ ρ) (hInner : inner Δ ρ)
    (absorb : CoreHelpers.natMax (simX.gain Δ (simC.drawMod ρ)) (g Δ ρ) +
        CoreHelpers.natMax simX.ε simC.ε ≤ Δ) :
    closePathBlockGain (simX.coarsenPath stepQ detX freeQX stepQX n)
        (simC.coarsenPath stepA detC freeX freeQX freeQ stepQC n) δ (n + 1) Δ +
        CoreHelpers.natMax simX.ε simC.ε ≤ Δ ∧
      Viability.iterMap (closePathStepGain (simX.coarsenPath stepQ detX freeQX stepQX n)
        (simC.coarsenPath stepA detC freeX freeQX freeQ stepQC n) δ) n Δ = Δ :=
  coarsened_closing_of_unit simX stepQ detX freeQX stepQX simC stepA detC freeX freeQ stepQC n δ Δ
    (Nat.le_trans
      (Nat.add_le_add_right
        (natMax_le_natMax (simX.gain_mono (Nat.le_refl Δ) (simC.drawMod_mono hρ))
          (hT.gain_le hρ hInner))
        (CoreHelpers.natMax simX.ε simC.ε))
      absorb)

/-- **At drift `0`, with slack gaps at most `1`, a unit-stride tree's root read in blocks absorbs
at `Δ` exactly when the tree's own absorption premise holds at `ρ = Δ`**
(`sealTree_coarsened_absorb_iff`): for a substrate simulation `simX` and an open part `simC` at
unit stride with the premises of `coarsenPath`, where `simC` is a tree of products and sealings at
stride bound `1` (`hT`), and with the closing slack within `1` of each part's own slack (`gapX`,
`gapC`): at every block length `n + 1`, the closing of the two read in blocks absorbs at `Δ` at
drift `0` exactly when `max (simX.gain Δ (simC.drawMod Δ)) (g Δ Δ)` plus that slack is at most
`Δ`. At unit stride and `ρ = Δ`, the other premises of `sealTree_closed_absorb` hold: its
outer excursion premise is `Δ ≤ Δ`, and its inner conditions are `SealTree.inner_at_unit`; so the
right side is the one premise left there. It is `coarsened_closing_absorb_iff` read in
the tree's bound: `mp` is `sealTree_coarsened_absorb_unit` at `δ = 0`, `mpr` the absorption half
of `sealTree_coarsened_closing` at `δ = 0`, `ρ = Δ`. At positive drift, coarse absorption implies
the recorded tree bound at `ρ = Δ`. The recorded bound at `ρ ≥ Δ + δ` suffices for coarse
absorption. Under the same slack gaps, `coarsened_closing_absorb_iff_drift` gives an iff using
the root’s own gain at `(Δ, Δ + δ)`. -/
theorem sealTree_coarsened_absorb_iff {Ext Env QX BX S Obs Dist Int QC BC : Type}
    {G : Ext → (Ext → Nat) → Nat} {envDraw : Env → Ext → Nat} {jointAdm : Env → Prop}
    {RX : Process QX ((Ext → Nat) × BX)} {πX : (Ext → Nat) → QX} {MX : SlackDist QX}
    {C : OpenComposition.OpenComponent S Obs Dist Int Ext} {tol : Obs × Bool → Dist → Prop}
    {obs : (Ext → Nat) → Obs}
    {RC : Process QC (QX × BC)} {πC : S → QC} {drawQ : QC → Ext → Nat} {MC : SlackDist QC}
    {stride_le : ∀ k, id (k + 1) - id k ≤ 1}
    (simX : SubstrateLaxSim G envDraw jointAdm RX πX id MX) (stepQ : QX → (Ext → Nat) → QX)
    (detX : ∀ q h b q', RX.step q (h, b) q' → q' = stepQ q h)
    (freeQX : ∀ k k' q, simX.EpochQX k q → simX.EpochQX k' q)
    (stepQX : ∀ k q h, simX.EpochQX k q → simX.EpochQX k (stepQ q h))
    (simC : OpenSubLaxSim C tol obs RC πC drawQ id MC MX πX simX.EpochX simX.EpochQX)
    {g : Nat → Nat → Nat} {inner : Nat → Nat → Prop} (hT : SealTree 1 stride_le simC g inner)
    (stepA : QC → QX → QC)
    (detC : ∀ q qX b q', RC.step q (qX, b) q' → q' = stepA q qX)
    (freeX : ∀ t t' x, simX.EpochX t x → simX.EpochX t' x)
    (freeQ : ∀ k k' q, simC.EpochQ k q → simC.EpochQ k' q)
    (stepQC : ∀ k q qX, simC.EpochQ k q → simC.EpochQ k (stepA q qX))
    (n Δ : Nat)
    (gapX : CoreHelpers.natMax simX.ε simC.ε ≤ simX.ε + 1)
    (gapC : CoreHelpers.natMax simX.ε simC.ε ≤ simC.ε + 1) :
    closePathBlockGain (simX.coarsenPath stepQ detX freeQX stepQX n)
        (simC.coarsenPath stepA detC freeX freeQX freeQ stepQC n) 0 (n + 1) Δ +
        CoreHelpers.natMax simX.ε simC.ε ≤ Δ ↔
      CoreHelpers.natMax (simX.gain Δ (simC.drawMod Δ)) (g Δ Δ) +
        CoreHelpers.natMax simX.ε simC.ε ≤ Δ :=
  ⟨sealTree_coarsened_absorb_unit simX stepQ detX freeQX stepQX simC hT stepA detC freeX freeQ
      stepQC n 0 Δ gapX gapC,
    fun h => (sealTree_coarsened_closing simX stepQ detX freeQX stepQX simC hT stepA detC freeX
      freeQ stepQC n 0 Δ Δ (Nat.le_refl Δ) (hT.inner_at_unit (Nat.le_refl Δ)) h).1⟩

/-- The step of a sealed level's macro (`sealedStep`): the cluster steps by `stepC` at the outer
macro value paired with the hidden macro value, and the hidden substrate steps by `stepH` under the
cluster's macro draw on the hidden sites (`Sum.inr`). -/
def sealedStep {ExtKeep ExtHide QC QY QH : Type} (stepC : QC → QY × QH → QC)
    (stepH : QH → (ExtHide → Nat) → QH) (drawQC : QC → Sum ExtKeep ExtHide → Nat)
    (q : QC × QH) (qY : QY) : QC × QH :=
  (stepC q.1 (qY, q.2), stepH q.2 (fun k => drawQC q.1 (Sum.inr k)))

/-- **A sealed level's macro is deterministic when its cluster's and its hidden substrate's are**
(`sealedMacroProcess_det`): if the cluster's macro process `RC` is the step `stepC` (`detC`) and
the hidden substrate's `RH` is the step `stepH` (`detH`), every step of
`sealedMacroProcess RC RH drawQC` at the outer macro value `qY` is `sealedStep stepC stepH drawQC`.
It concerns determinism only: the time-free and step-closed epochs that `coarsenPath` also asks
are not composed by it. -/
theorem sealedMacroProcess_det {ExtKeep ExtHide QC QY QH BC BH : Type}
    {RC : Process QC ((QY × QH) × BC)} {RH : Process QH ((ExtHide → Nat) × BH)}
    (drawQC : QC → Sum ExtKeep ExtHide → Nat)
    (stepC : QC → QY × QH → QC) (detC : ∀ q qYH b q', RC.step q (qYH, b) q' → q' = stepC q qYH)
    (stepH : QH → (ExtHide → Nat) → QH) (detH : ∀ q h b q', RH.step q (h, b) q' → q' = stepH q h) :
    ∀ q qY b q', (sealedMacroProcess RC RH drawQC).step q (qY, b) q' →
      q' = sealedStep stepC stepH drawQC q qY :=
  fun q qY b q' st =>
    (congr (congrArg Prod.mk (detC q.1 (qY, q.2) b.1 q'.1 st.1))
        (detH q.2 (fun k => drawQC q.1 (Sum.inr k)) b.2 q'.2 st.2) :
      (q'.1, q'.2) = sealedStep stepC stepH drawQC q qY)

/-- **A product of two deterministic macros is deterministic** (`pairPortProcess_det`): if `RA`
and `RB` are the steps `stepA` and `stepB` at the substrate macro value (`detA`, `detB`), every
step of `pairPortProcess RA RB` at `qX` is `(stepA q.1 qX, stepB q.2 qX)`. With
`sealedMacroProcess_det` it gives the macro step of a tree's root from its leaves' and hidden
substrates' steps; the epoch premises of `coarsenPath` are not composed by either. -/
theorem pairPortProcess_det {QX QA QB BA BB : Type}
    {RA : Process QA (QX × BA)} {RB : Process QB (QX × BB)}
    (stepA : QA → QX → QA) (detA : ∀ q qX b q', RA.step q (qX, b) q' → q' = stepA q qX)
    (stepB : QB → QX → QB) (detB : ∀ q qX b q', RB.step q (qX, b) q' → q' = stepB q qX) :
    ∀ q qX b q', (pairPortProcess RA RB).step q (qX, b) q' → q' = (stepA q.1 qX, stepB q.2 qX) :=
  fun q qX b q' st =>
    (congr (congrArg Prod.mk (detA q.1 qX b.1 q'.1 st.1)) (detB q.2 qX b.2 q'.2 st.2) :
      (q'.1, q'.2) = (stepA q.1 qX, stepB q.2 qX))

/-- The paired step applies each part's step at the same substrate macro value. -/
def pairPortStep {QX QA QB : Type} (stepA : QA → QX → QA) (stepB : QB → QX → QB)
    (q : QA × QB) (qX : QX) : QA × QB :=
  (stepA q.1 qX, stepB q.2 qX)

/-- If both parts meet their held-step blocks, their product meets the block for the paired step.
-/
theorem OpenSubLaxSim.HeldStep.compose
    {SA ObsA DistA IntA SB ObsB DistB IntB Ext QX QA BA QB BB : Type}
    {A : OpenComposition.OpenComponent SA ObsA DistA IntA Ext}
    {B : OpenComposition.OpenComponent SB ObsB DistB IntB Ext}
    {tolA : ObsA × Bool → DistA → Prop} {tolB : ObsB × Bool → DistB → Prop}
    {obsA : (Ext → Nat) → ObsA} {obsB : (Ext → Nat) → ObsB}
    {RA : Process QA (QX × BA)} {RB : Process QB (QX × BB)}
    {πA : SA → QA} {πB : SB → QB} {drawQA : QA → Ext → Nat} {drawQB : QB → Ext → Nat}
    {σ : Nat → Nat} {MA : SlackDist QA} {MB : SlackDist QB} {MX : SlackDist QX}
    {πX : (Ext → Nat) → QX} {EpochX : Nat → (Ext → Nat) → Prop} {EpochQX : Nat → QX → Prop}
    {simA : OpenSubLaxSim A tolA obsA RA πA drawQA σ MA MX πX EpochX EpochQX}
    {simB : OpenSubLaxSim B tolB obsB RB πB drawQB σ MB MX πX EpochX EpochQX}
    {stepA : QA → QX → QA} {stepB : QB → QX → QB}
    (hA : simA.HeldStep stepA) (hB : simB.HeldStep stepB) :
    (simA.compose simB).HeldStep (pairPortStep stepA stepB) :=
  ⟨pairPortProcess_det (RA := RA) (RB := RB) stepA hA.det stepB hB.det,
    fun k k' q ep => ⟨hA.epochQ_free k k' q.1 ep.1, hB.epochQ_free k k' q.2 ep.2⟩,
    fun k q qX ep => ⟨hA.epochQ_step k q.1 qX ep.1, hB.epochQ_step k q.2 qX ep.2⟩⟩

/-- If a substrate simulation with environment `Unit`, zero environment draw and admission
`fun _ => True` meets the held-step block for `stepQ`, then `drawShift` preserves that block for
the same `stepQ` whenever the new environment draw is at most `E` at every site in every
admitted environment. -/
theorem SubstrateLaxSim.HeldStep.drawShift {Ext Env QX BX : Type}
    {G : Ext → (Ext → Nat) → Nat} {RX : Process QX ((Ext → Nat) × BX)}
    {πX : (Ext → Nat) → QX} {σ : Nat → Nat} {MX : SlackDist QX}
    {sim : SubstrateLaxSim G (fun (_ : Unit) (_ : Ext) => 0) (fun (_ : Unit) => True) RX πX σ MX}
    {stepQ : QX → (Ext → Nat) → QX} (h : sim.HeldStep stepQ)
    {envDraw : Env → Ext → Nat} {jointAdm : Env → Prop} (E : Nat)
    (env_le : ∀ e, jointAdm e → ∀ j, envDraw e j ≤ E) :
    (sim.drawShift E env_le).HeldStep stepQ :=
  ⟨h.det, h.epochQX_free, h.epochQ_step⟩

/-- A cluster and hidden substrate meeting their held-step blocks give the sealed part the block
for `sealedStep`, under the observation, tolerance, stride and draw bounds of `hideEnv`. -/
theorem OpenSubLaxSim.HeldStep.hideEnv
    {S Obs ObsOuter Dist Int ExtKeep ExtHide QC BC QY QH BH : Type}
    {C : OpenComposition.OpenComponent S Obs Dist Int (Sum ExtKeep ExtHide)}
    {tolC : Obs × Bool → Dist → Prop} {obsC : (Sum ExtKeep ExtHide → Nat) → Obs}
    {obsOuter : (ExtKeep → Nat) → ObsOuter} {tolOuter : ObsOuter × Bool → Dist → Prop}
    {G_hide : ExtHide → (ExtHide → Nat) → Nat} {wireObs : ObsOuter → (ExtHide → Nat) → Obs}
    {envHide : Dist → ExtHide → Nat} {admH : Dist → Prop}
    (obs_split : ∀ y xh, obsC (Sum.elim y xh) = wireObs (obsOuter y) xh)
    (tol_lifts : ∀ o xh al b d, tolOuter (o, al) d → tolC (wireObs o xh, b) d)
    (tol_admH : ∀ o al d, tolOuter (o, al) d → admH d)
    {σ : Nat → Nat} (Mstride : Nat) (stride_le : ∀ k, σ (k + 1) - σ k ≤ Mstride)
    {RC : Process QC ((QY × QH) × BC)} {πC : S → QC}
    {drawQC : QC → Sum ExtKeep ExtHide → Nat} {MC : SlackDist QC} {MY : SlackDist QY}
    {MH : SlackDist QH} {πY : (ExtKeep → Nat) → QY} {πH : (ExtHide → Nat) → QH}
    {EpochY : Nat → (ExtKeep → Nat) → Prop} {EpochQY : Nat → QY → Prop}
    {RH : Process QH ((ExtHide → Nat) × BH)}
    (simH : SubstrateLaxSim G_hide envHide admH RH πH σ MH)
    (simC : OpenSubLaxSim C tolC obsC RC πC drawQC σ MC (OpenComposition.SlackDist.max MY MH)
      (splitProj πY πH) (splitEpoch EpochY simH.EpochX) (splitEpochQ EpochQY simH.EpochQX))
    (drawModKeep : Nat → Nat)
    (drawModKeep_mono : ∀ {r₁ r₂ : Nat}, r₁ ≤ r₂ → drawModKeep r₁ ≤ drawModKeep r₂)
    (draw_lip_keep : ∀ t s q r k, simC.Epoch t s → MC.d (πC s) q ≤ r →
      distNat (C.drawExt s (Sum.inl k)) (drawQC q (Sum.inl k)) ≤ drawModKeep r)
    (drawModHide : Nat → Nat)
    (drawModHide_mono : ∀ {r₁ r₂ : Nat}, r₁ ≤ r₂ → drawModHide r₁ ≤ drawModHide r₂)
    (draw_lip_hide : ∀ t s q r j, simC.Epoch t s → MC.d (πC s) q ≤ r →
      distNat (C.drawExt s (Sum.inr j)) (drawQC q (Sum.inr j)) ≤ drawModHide r)
    {stepC : QC → QY × QH → QC} {stepH : QH → (ExtHide → Nat) → QH}
    (hC : simC.HeldStep stepC) (hH : simH.HeldStep stepH) :
    (OpenSubLaxSim.hideEnv obs_split tol_lifts tol_admH Mstride stride_le simH simC drawModKeep
        drawModKeep_mono draw_lip_keep drawModHide drawModHide_mono draw_lip_hide).HeldStep
      (sealedStep stepC stepH drawQC) :=
  ⟨sealedMacroProcess_det (RC := RC) (RH := RH) drawQC stepC hC.det stepH hH.det,
    fun k k' q ep => ⟨hC.epochQ_free k k' q.1 ep.1, hH.epochQX_free k k' q.2 ep.2⟩,
    fun k q qY ep => ⟨hC.epochQ_step k q.1 (qY, q.2) ep.1,
      hH.epochQ_step k q.2 (fun j => drawQC q.1 (Sum.inr j)) ep.2⟩⟩

/-- Under the premises of `hideWith`, the cluster and hidden substrate's held-step blocks give the
sealed part the block for `sealedStep`. -/
theorem OpenSubLaxSim.HeldStep.hideWith
    {S Obs ObsOuter Dist Int ExtKeep ExtHide QC BC QY QH BH : Type}
    {C : OpenComposition.OpenComponent S Obs Dist Int (Sum ExtKeep ExtHide)}
    {tolC : Obs × Bool → Dist → Prop} {obsC : (Sum ExtKeep ExtHide → Nat) → Obs}
    {obsOuter : (ExtKeep → Nat) → ObsOuter} {tolOuter : ObsOuter × Bool → Dist → Prop}
    {G_hide : ExtHide → (ExtHide → Nat) → Nat} {wireObs : ObsOuter → (ExtHide → Nat) → Obs}
    (obs_split : ∀ y xh, obsC (Sum.elim y xh) = wireObs (obsOuter y) xh)
    (tol_lifts : ∀ o xh al b d, tolOuter (o, al) d → tolC (wireObs o xh, b) d)
    {σ : Nat → Nat} (Mstride : Nat) (stride_le : ∀ k, σ (k + 1) - σ k ≤ Mstride)
    {RC : Process QC ((QY × QH) × BC)} {πC : S → QC}
    {drawQC : QC → Sum ExtKeep ExtHide → Nat} {MC : SlackDist QC} {MY : SlackDist QY}
    {MH : SlackDist QH} {πY : (ExtKeep → Nat) → QY} {πH : (ExtHide → Nat) → QH}
    {EpochY : Nat → (ExtKeep → Nat) → Prop} {EpochQY : Nat → QY → Prop}
    {RH : Process QH ((ExtHide → Nat) × BH)}
    (simH : SubstrateLaxSim G_hide (fun (_ : Unit) (_ : ExtHide) => 0) (fun (_ : Unit) => True)
      RH πH σ MH)
    (simC : OpenSubLaxSim C tolC obsC RC πC drawQC σ MC (OpenComposition.SlackDist.max MY MH)
      (splitProj πY πH) (splitEpoch EpochY simH.EpochX) (splitEpochQ EpochQY simH.EpochQX))
    (drawModKeep : Nat → Nat)
    (drawModKeep_mono : ∀ {r₁ r₂ : Nat}, r₁ ≤ r₂ → drawModKeep r₁ ≤ drawModKeep r₂)
    (draw_lip_keep : ∀ t s q r k, simC.Epoch t s → MC.d (πC s) q ≤ r →
      distNat (C.drawExt s (Sum.inl k)) (drawQC q (Sum.inl k)) ≤ drawModKeep r)
    (drawModHide : Nat → Nat)
    (drawModHide_mono : ∀ {r₁ r₂ : Nat}, r₁ ≤ r₂ → drawModHide r₁ ≤ drawModHide r₂)
    (draw_lip_hide : ∀ t s q r j, simC.Epoch t s → MC.d (πC s) q ≤ r →
      distNat (C.drawExt s (Sum.inr j)) (drawQC q (Sum.inr j)) ≤ drawModHide r)
    {stepC : QC → QY × QH → QC} {stepH : QH → (ExtHide → Nat) → QH}
    (hC : simC.HeldStep stepC) (hH : simH.HeldStep stepH) :
    (OpenSubLaxSim.hideWith obs_split tol_lifts Mstride stride_le simH simC drawModKeep
        drawModKeep_mono draw_lip_keep drawModHide drawModHide_mono draw_lip_hide).HeldStep
      (sealedStep stepC stepH drawQC) :=
  OpenSubLaxSim.HeldStep.hideEnv (envHide := fun _ _ => 0) (admH := fun _ => True)
    obs_split tol_lifts (fun _ _ _ _ => trivial) Mstride stride_le
    (simH.drawShift 0 (fun _ _ _ => Nat.le_refl 0)) simC drawModKeep drawModKeep_mono
    draw_lip_keep drawModHide drawModHide_mono draw_lip_hide hC
    (hH.drawShift 0 (fun _ _ _ => Nat.le_refl 0))

/-- Raise the block gain to a monotone upper bound and the slack to an upper bound. -/
def OpenSubLaxSim.raise {S Obs Dist Int Ext QX QA BA : Type}
    {C : OpenComposition.OpenComponent S Obs Dist Int Ext} {tol : Obs × Bool → Dist → Prop}
    {obs : (Ext → Nat) → Obs} {RA : Process QA (QX × BA)} {πA : S → QA}
    {drawQA : QA → Ext → Nat} {σ : Nat → Nat} {MA : SlackDist QA} {MX : SlackDist QX}
    {πX : (Ext → Nat) → QX} {EpochX : Nat → (Ext → Nat) → Prop} {EpochQX : Nat → QX → Prop}
    (sim : OpenSubLaxSim C tol obs RA πA drawQA σ MA MX πX EpochX EpochQX)
    (g : Nat → Nat → Nat)
    (g_mono : ∀ {r₁ r₂ rX₁ rX₂}, r₁ ≤ r₂ → rX₁ ≤ rX₂ → g r₁ rX₁ ≤ g r₂ rX₂)
    (g_ge : ∀ r rX, sim.gain r rX ≤ g r rX) (e : Nat) (e_ge : sim.ε ≤ e) :
    OpenSubLaxSim C tol obs RA πA drawQA σ MA MX πX EpochX EpochQX := { sim with
  gain := g
  gain_mono := g_mono
  ε := e
  sim_block := fun k s q qX r rX w s' ep epQ epQX d hw hl tr => by
    obtain ⟨b, q', st, epQ', d'⟩ := sim.sim_block k s q qX r rX w s' ep epQ epQX d hw hl tr
    exact ⟨b, q', st, epQ', Nat.le_trans d' (Nat.add_le_add (g_ge r rX) e_ge)⟩ }

/-- Raise the substrate block gain to a monotone upper bound and the slack to an upper bound. -/
def SubstrateLaxSim.raise {Ext Env QX BX : Type}
    {G : Ext → (Ext → Nat) → Nat} {envDraw : Env → Ext → Nat} {jointAdm : Env → Prop}
    {RX : Process QX ((Ext → Nat) × BX)} {πX : (Ext → Nat) → QX} {σ : Nat → Nat} {MX : SlackDist QX}
    (sim : SubstrateLaxSim G envDraw jointAdm RX πX σ MX)
    (g : Nat → Nat → Nat)
    (g_mono : ∀ {r₁ r₂ h₁ h₂}, r₁ ≤ r₂ → h₁ ≤ h₂ → g r₁ h₁ ≤ g r₂ h₂)
    (g_ge : ∀ r h, sim.gain r h ≤ g r h) (e : Nat) (e_ge : sim.ε ≤ e) :
    SubstrateLaxSim G envDraw jointAdm RX πX σ MX := { sim with
  gain := g
  gain_mono := g_mono
  ε := e
  sim_block := fun k x q h rX rH w x' ep epQ d hw hl tr => by
    obtain ⟨b, q', st, epQ', d'⟩ := sim.sim_block k x q h rX rH w x' ep epQ d hw hl tr
    exact ⟨b, q', st, epQ', Nat.le_trans d' (Nat.add_le_add (g_ge rX rH) e_ge)⟩ }

/-! ## Witness `StrideTwoWitness` -/

namespace StrideTwoWitness

open CoupledSmallGainWitness ThreePartWitness

/-! ### Blocks of two fine steps -/

/-- Block start times `2k`: every block has two fine steps. -/
def sigma2 (k : Nat) : Nat := 2 * k

theorem sigma2_succ (k : Nat) : sigma2 (k + 1) = sigma2 k + 2 := Nat.mul_succ 2 k

theorem strict_sigma2 : Strict sigma2 := fun k =>
  Nat.lt_of_lt_of_le (Nat.lt_succ_self (sigma2 k))
    (Nat.le_trans (Nat.le_succ (sigma2 k + 1)) (Nat.le_of_eq (sigma2_succ k).symm))

theorem sigma2_stride (k : Nat) : sigma2 (k + 1) - sigma2 k = 2 :=
  (congrArg (· - sigma2 k) (sigma2_succ k)).trans (Naturals.add_sub_cancel_left (sigma2 k) 2)

theorem stride_sigma2_le_two : ∀ k, sigma2 (k + 1) - sigma2 k ≤ 2 := fun k =>
  Nat.le_of_eq (sigma2_stride k)

/-- A self-map fixing `a` fixes `a` under every iterate. -/
theorem iterMap_fixed {g : Nat → Nat} {a : Nat} (h : g a = a) :
    ∀ n, Viability.iterMap g n a = a
  | 0 => rfl
  | n + 1 => (congrArg (Viability.iterMap g n) h).trans (iterMap_fixed h n)

/-- A self-map keeping the values at most `C` keeps them under every iterate. -/
theorem iterMap_le_of_maps {g : Nat → Nat} {C : Nat} (hg : ∀ y, y ≤ C → g y ≤ C) :
    ∀ (n : Nat) {y : Nat}, y ≤ C → Viability.iterMap g n y ≤ C
  | 0, _, hy => hy
  | n + 1, y, hy => iterMap_le_of_maps hg n (hg y hy)

/-- From `distNat x p ≤ ρ`, `c ≤ p` and `ρ ≤ c`: `c - ρ ≤ x`. -/
theorem floor_of_near {x p ρ c : Nat} (hc : c ≤ p) (hρ : ρ ≤ c) (h : distNat x p ≤ ρ) :
    c - ρ ≤ x :=
  Nat.le_trans (Nat.sub_le_sub_right hc ρ) (le_sub_of_distNat_le (Nat.le_trans hρ hc) h)

/-! ### The substrate in blocks of two -/

/-- One step of `G240` from two values at most `240` under two draws: the distance after is at
most half of the distance before plus the draws' distance, rounded up. -/
theorem sub240_lip {x y h hQ rX rH : Nat} (hx : x ≤ 240) (hy : y ≤ 240)
    (dx : distNat x y ≤ rX) (dh : distNat h hQ ≤ rH) :
    distNat (x - h + (240 - (x - h)) / 2) (y - hQ + (240 - (y - hQ)) / 2) ≤ (rX + rH + 1) / 2 :=
  Nat.le_trans
    (half_step_lip 240 (x - h) (y - hQ) (Nat.le_trans (Nat.sub_le x h) hx)
      (Nat.le_trans (Nat.sub_le y hQ) hy))
    (div_mono_nat
      (Nat.add_le_add_right (Nat.le_trans (distNat_sub_le x y h hQ) (Nat.add_le_add dx dh)) 1) 2)

/-- One macro step of `G240` under the macro draw `hQ`. -/
def path240 (hQ : Unit → Nat) (y : Nat) : Nat := subStep240 (fun _ => y) hQ ()

/-- The substrate's macro step over a block of two: two steps of `G240` under one macro draw. -/
def RX240x2 : Process Nat ((Unit → Nat) × Unit) where
  step qX a qX' := qX' = subStep240 (fun _ => subStep240 (fun _ => qX) a.1 ()) a.1 ()

/-- Substrate path simulation of `G240` onto `RX240x2` at block stride `2`: path
`iterMap (path240 hQ) i qX`, one-step path bound `max(rX, (rX + rH + 1) / 2 + 0)` with `η := 0`,
block gain `((rX + rH + 1) / 2 + rH + 1) / 2` with `ε := 0`. It is `simX240` read in blocks of two
(`SubstrateLaxSim.coarsenPath` at `n = 1`), by its proof term: the macro `RX240x2` is the step of
`RX240` held for two steps, and the fields are the coarsening's. -/
def simX240x2 :
    SubstratePathSim G240 sgEnvDraw sgJointAdm RX240x2 (fun x => x ()) sigma2 SlackDist.nat :=
  simX240.coarsenPath (fun y h => subStep240 (fun _ => y) h ()) (fun _ _ _ _ st => st)
    (fun _ _ _ ep => ep) (fun _ q h ep => halfStep_le 240 q (h ()) ep) 1

/-! ### The parts in blocks of two -/

/-- One part macro step under the substrate macro value `qX`. -/
def partPath (qX : Nat) (u : Nat) : Nat := (u + CoreHelpers.natMin 240 qX) / 3

/-- The parts' macro step over a block of two: two part steps under one substrate macro value. -/
def partMacro2 : Process Nat (Nat × Unit) where
  step q a q' := q' = ((q + CoreHelpers.natMin 240 a.1) / 3 + CoreHelpers.natMin 240 a.1) / 3

/-- One part step against one macro part step: from `distNat s q ≤ r` and `distNat x qX ≤ rX`,
the distance after, under either disturbance, is at most `(r + rX + 2) / 3 + 1`. -/
theorem part_step_lip {s q x qX r rX : Nat} (dsq : distNat s q ≤ r) (dx : distNat x qX ≤ rX)
    (d : Bool) :
    distNat ((s + CoreHelpers.natMin 240 x) / 3 + (if d then 1 else 0))
      ((q + CoreHelpers.natMin 240 qX) / 3) ≤ (r + rX + 2) / 3 + 1 := by
  have hmin : distNat (CoreHelpers.natMin 240 x) (CoreHelpers.natMin 240 qX) ≤ rX :=
    Nat.le_trans (distNat_natMin_const_le 240 _ _) dx
  have hsum : distNat (s + CoreHelpers.natMin 240 x) (q + CoreHelpers.natMin 240 qX) ≤ r + rX :=
    Nat.le_trans (distNat_add_le _ _ _ _) (Nat.add_le_add dsq hmin)
  have hdiv : distNat ((s + CoreHelpers.natMin 240 x) / 3) ((q + CoreHelpers.natMin 240 qX) / 3) ≤
      (r + rX + 2) / 3 :=
    Nat.le_trans (distNat_div_le _ _ 3) (div_mono_nat (Nat.add_le_add_right hsum 2) 3)
  cases d with
  | false => exact Nat.le_trans hdiv (Nat.le_add_right _ 1)
  | true => exact Nat.le_trans (distNat_add_one _ _) (Nat.add_le_add_right hdiv 1)

/-- Open path simulation of a part onto `partMacro2` at block stride `2`: path
`iterMap (partPath qX) i q`, one-step path bound `max(r, (r + rX + 2) / 3 + 1)` with `η := 0`, block
gain `((r + rX + 2) / 3 + 1 + rX + 2) / 3` with `ε := 1`; epochs, draw modulus and its Lipschitz
bound are `partSim`'s. It is `partSim` read in blocks of two (`OpenSubLaxSim.coarsenPath` at
`n = 1`), by its proof term: `partMacro2` is `partMacro` held at one substrate macro value for two
steps. -/
def partPathSim (k : Nat) (bit : Bool) (init : Nat × Bool) (hInit : init.1 ≤ 121) :
    OpenSubPathSim (partComp k bit) (partContract k bit init hInit).tol sgObs partMacro2 Prod.fst
      (partDrawQ k) sigma2 SlackDist.nat SlackDist.nat (fun x => x ()) epochX240 epochQX240 :=
  (partSim k bit init hInit).coarsenPath (fun y qX => (y + CoreHelpers.natMin 240 qX) / 3)
    (fun _ _ _ _ st => st) (fun _ _ _ ep => ep) (fun _ _ _ ep => ep) (fun _ _ _ ep => ep)
    (fun _ q _ ep => Nat.le_trans (div_mono_nat
      (Nat.add_le_add ep (CoreHelpers.natMin_le_left 240 _)) 3) (by decide)) 1

/-- For simX240 and one partSim with initial first coordinate at most 121, stride-two absorption
at drift δ implies unit absorption at the same radius with undrifted coupling inputs. -/
theorem part_coarsened_closed_absorb_unit (k : Nat) (bit : Bool) (init : Nat × Bool)
    (hInit : init.1 ≤ 121) (δ Δ : Nat)
    (absorb : closePathBlockGain simX240x2 (partPathSim k bit init hInit) δ 2 Δ +
        CoreHelpers.natMax simX240.ε (partSim k bit init hInit).ε ≤ Δ) :
    CoreHelpers.natMax (simX240.gain Δ ((partSim k bit init hInit).drawMod Δ))
        ((partSim k bit init hInit).gain Δ Δ) +
      CoreHelpers.natMax simX240.ε (partSim k bit init hInit).ε ≤ Δ :=
  coarsened_closed_absorb_unit simX240 (fun y h => subStep240 (fun _ => y) h ())
    (fun _ _ _ _ st => st) (fun _ _ _ ep => ep) (fun _ q h ep => halfStep_le 240 q (h ()) ep)
    (partSim k bit init hInit) (fun y qX => (y + CoreHelpers.natMin 240 qX) / 3)
    (fun _ _ _ _ st => st) (fun _ _ _ ep => ep) (fun _ _ _ ep => ep)
    (fun _ q _ ep => Nat.le_trans (div_mono_nat
      (Nat.add_le_add ep (CoreHelpers.natMin_le_left 240 _)) 3) (by decide)) 1 δ Δ
    (Nat.le_refl 1) (Nat.le_succ 1) absorb

/-- The parts indexed by `(k, bit)`, all started at `(u, false)`, as path simulations. -/
def partsPathSim (u : Nat) (hu : u ≤ 121) (p : Nat × Bool) :
    OpenSubPathSim (partsComp p) (partsContract u hu p).tol sgObs partMacro2 Prod.fst
      (partDrawQ p.1) sigma2 SlackDist.nat SlackDist.nat (fun x => x ()) epochX240 epochQX240 :=
  partPathSim p.1 p.2 (u, false) hu

/-- The three parts `(4, true)`, `(10, false)`, `(10, false)` started at `(99, false)`, composed
as one path simulation (`composeListPathSim`). -/
def tripleSim2 :=
  composeListPathSim (partsContract 99 (by decide)) (partsPathSim 99 (by decide)) (4, true)
    [(10, false), (10, false)]

/-- **The parts-first composite is within the composite's coarsening formula**
(`tripleSim2_coarseLe`): `tripleSim2`, the composite of the three per-part coarsenings at `n = 1`,
is within the coarsening formula (`OpenSubPathSim.CoarseLe` at `n = 1`) of the stride-`1`
composite `composeListSim` of the three parts. One call of `composeListPathSim_coarseLe`; each
member premise is `OpenSubLaxSim.coarsenPath_coarseLe` at that part's macro step, the step
`partPathSim` is built with. `tripleCoarse` is the coarsening of that composite itself, which meets
the formula by definition (`coarsenPath_coarseLe`). -/
theorem tripleSim2_coarseLe :
    OpenSubPathSim.CoarseLe tripleSim2
      (composeListSim (partsContract 99 (by decide)) (partsSim 99 (by decide)) (4, true)
        [(10, false), (10, false)]) 1 :=
  composeListPathSim_coarseLe (partsContract 99 (by decide)) (partsPathSim 99 (by decide))
    (partsSim 99 (by decide)) 1 [(10, false), (10, false)] (4, true)
    (fun p _ => OpenSubLaxSim.coarsenPath_coarseLe (partsSim 99 (by decide) p)
      (fun y qX => (y + CoreHelpers.natMin 240 qX) / 3) (fun _ _ _ _ st => st)
      (fun _ _ _ ep => ep) (fun _ _ _ ep => ep) (fun _ _ _ ep => ep)
      (fun _ q _ ep => Nat.le_trans (div_mono_nat
        (Nat.add_le_add ep (CoreHelpers.natMin_le_left 240 _)) 3) (by decide)) 1)

/-! ### The fixed point `tripleFix` and the one-point certificate -/

/-- The three parts' macro draw at `tripleFix`. -/
def drawFix : Unit → Nat :=
  composeListDrawQ (fun p => partDrawQ p.1) (4, true) [(10, false), (10, false)] tripleFix.2

/-- The draw at `tripleFix` is `99 / 4 + 99 / 10 + 99 / 10 = 42`. -/
theorem drawFix_eq : drawFix () = 42 := by decide

theorem path240_fix : path240 drawFix 198 = 198 := by decide

theorem partPath_fix : partPath 198 99 = 99 := by decide

/-- The substrate path from `198` under the draw at `tripleFix` stays at `198`. -/
theorem pathX_fix (i : Nat) : simX240x2.pathX 198 drawFix i = 198 :=
  iterMap_fixed path240_fix i

/-- The parts' path at `tripleFix` stays at `(99, 99, 99)`. -/
theorem pathA_fix (i : Nat) : tripleSim2.pathA tripleFix.2 tripleFix.1 i = tripleFix.2 := by
  show (Viability.iterMap (partPath 198) i 99,
      (Viability.iterMap (partPath 198) i 99, Viability.iterMap (partPath 198) i 99)) =
    ((99 : Nat), ((99 : Nat), (99 : Nat)))
  rw [iterMap_fixed (g := partPath 198) (a := 99) partPath_fix i]

/-- One two-step macro step from `tripleFix` lands at `tripleFix`. -/
theorem tripleFix_step2 {act : Unit × OpenComposition.ListCarrier Unit [(10, false), (10, false)]}
    {q' : Nat × OpenComposition.ListCarrier Nat [(10, false), (10, false)]}
    (step : (closedMacroProcess RX240x2
      (listPortProcess (fun _ => partMacro2) (4, true) [(10, false), (10, false)])
      (composeListDrawQ (fun p => partDrawQ p.1) (4, true) [(10, false), (10, false)])).step
        tripleFix act q') :
    q' = tripleFix := by
  obtain ⟨hqX, hqA, hqB, hqC⟩ := step
  change q'.1 = subStep240 (fun _ => subStep240 (fun _ => 198) drawFix ()) drawFix () at hqX
  change q'.2.1 = partPath 198 (partPath 198 99) at hqA
  change q'.2.2.1 = partPath 198 (partPath 198 99) at hqB
  change q'.2.2.2 = partPath 198 (partPath 198 99) at hqC
  have eqX : q'.1 = 198 := Eq.trans hqX (by decide)
  have eqA : q'.2.1 = 99 := Eq.trans hqA (by decide)
  have eqB : q'.2.2.1 = 99 := Eq.trans hqB (by decide)
  have eqC : q'.2.2.2 = (99 : Nat) :=
    Eq.trans hqC (by decide : partPath 198 (partPath 198 99) = (99 : Nat))
  exact quad_eq q' eqX eqA eqB eqC

/-- One-point certificate of the three-part two-step macro process at `tripleFix`, a fixed point
of both two-step macros. -/
def tripleCert2 : Viability.Certificate
    (closedMacroProcess RX240x2
      (listPortProcess (fun _ => partMacro2) (4, true) [(10, false), (10, false)])
      (composeListDrawQ (fun p => partDrawQ p.1) (4, true) [(10, false), (10, false)]))
    (fun q => q = tripleFix) (fun q => q = tripleFix) where
  within _ hK := hK
  closed q _ _ step hK := by
    subst hK
    exact tripleFix_step2 step

/-- The stride-`1` closing condition of `three_part_lax_kernel` at `Δ = ρ = 7`: draw moduli
`3, 1, 1` (sum `5`), substrate gain `(7 + 5 + 1) / 2 = 6`, part gains `(7 + 7 + 2) / 3 = 5`, slack
`1`; `6 + 1 ≤ 7`. -/
theorem triple_absorb_seven :
    CoreHelpers.natMax
        (simX240.gain 7 (OpenComposition.listSum (fun i => (partsSim 99 (by decide) i).drawMod 7)
          (4, true) [(10, false), (10, false)]))
        (OpenComposition.listMax (fun i => (partsSim 99 (by decide) i).gain 7 7)
          (4, true) [(10, false), (10, false)]) +
      CoreHelpers.natMax simX240.ε
        (OpenComposition.listMax (fun i => (partsSim 99 (by decide) i).ε)
          (4, true) [(10, false), (10, false)]) ≤ 7 := by
  dsimp only [OpenComposition.listSum, OpenComposition.listMax, partsSim, partSim, simX240,
    CoreHelpers.natMax]
  decide

/-- **The parts-first stride-`2` closing at `δ = 0`, `Δ = 7`** (`triple2_closing`): the closing of
`simX240x2` with `tripleSim2` absorbs at `7` and its in-block radius from `7` is `7`. One call of
`coarsened_closing_of_coarseLe` on `tripleSim2_coarseLe` and the stride-`1` absorption
`triple_absorb_seven`; the evaluation it rests on is that one stride-`1` evaluation, shared with
`three_part_stride_one_seven` and `three_part_close_coarsen_seven`. -/
theorem triple2_closing :
    closePathBlockGain simX240x2 tripleSim2 0 2 7 +
        CoreHelpers.natMax simX240x2.ε tripleSim2.ε ≤ 7 ∧
      Viability.iterMap (closePathStepGain simX240x2 tripleSim2 0) (2 - 1) 7 = 7 :=
  coarsened_closing_of_coarseLe simX240 (fun y h => subStep240 (fun _ => y) h ())
    (fun _ _ _ _ st => st) (fun _ _ _ ep => ep) (fun _ q h ep => halfStep_le 240 q (h ()) ep)
    (composeListSim (partsContract 99 (by decide)) (partsSim 99 (by decide)) (4, true)
      [(10, false), (10, false)])
    1 tripleSim2 tripleSim2_coarseLe 0 7 triple_absorb_seven

/-- Absorption at `δ = 0`, `Δ = 7`: the first half of `triple2_closing`, a call of
`coarsened_closing_of_coarseLe` on the stride-`1` evaluation `triple_absorb_seven`.
(`triple2_radius` states that the excursion radius is `7`. The draw modulus evaluates to `5`,
the block gain to `max(6, 5) = 6`, and the closing slack to `1`, giving `6 + 1 ≤ 7`.) -/
theorem triple2_absorb :
    closePathBlockGain simX240x2 tripleSim2 0 2 7 +
      CoreHelpers.natMax simX240x2.ε tripleSim2.ε ≤ 7 :=
  triple2_closing.1

/-- **Below `7` the stride-`1` condition fails** (`triple_absorb_fails_six`): for every `Δ ≤ 6`
and `ρ ≥ Δ`, the substrate's gain at the parts' summed draw modulus, plus the slack `1`, exceeds
`Δ`; by monotonicity in `ρ` and a table of the `7` values `Δ < 7` at `ρ = Δ`, by `decide`. So with
the certificate at `(198; 99, 99, 99)` the stride-`1` closing certifies no floor above `191`
(an argument outside Lean: any admissible `ρ` is at least `Δ`, so the margin at
`tripleFix` must hold at substrate `198` minus the margin radius with every part at `99`). -/
theorem triple_absorb_fails_six :
    ∀ Δ ρ : Nat, Δ ≤ ρ → Δ ≤ 6 →
      ¬ (CoreHelpers.natMax
        (simX240.gain Δ (OpenComposition.listSum (fun i => (partsSim 99 (by decide) i).drawMod ρ)
          (4, true) [(10, false), (10, false)]))
        (OpenComposition.listMax (fun i => (partsSim 99 (by decide) i).gain Δ ρ)
          (4, true) [(10, false), (10, false)]) +
      CoreHelpers.natMax simX240.ε
        (OpenComposition.listMax (fun i => (partsSim 99 (by decide) i).ε)
          (4, true) [(10, false), (10, false)]) ≤ Δ) := by
  intro Δ ρ hΔρ hΔ hle
  have hε : 1 ≤ CoreHelpers.natMax simX240.ε
      (OpenComposition.listMax (fun i => (partsSim 99 (by decide) i).ε)
        (4, true) [(10, false), (10, false)]) := by
    dsimp only [OpenComposition.listMax, partsSim, partSim, simX240, CoreHelpers.natMax]
    decide
  have hX := Nat.le_trans (Nat.add_le_add (CoreHelpers.le_natMax_left _ _) hε) hle
  have hMono : OpenComposition.listSum (fun i => (partsSim 99 (by decide) i).drawMod Δ)
        (4, true) [(10, false), (10, false)] ≤
      OpenComposition.listSum (fun i => (partsSim 99 (by decide) i).drawMod ρ)
        (4, true) [(10, false), (10, false)] :=
    Nat.add_le_add ((partsSim 99 (by decide) (4, true)).drawMod_mono hΔρ)
      (Nat.add_le_add ((partsSim 99 (by decide) (10, false)).drawMod_mono hΔρ)
        ((partsSim 99 (by decide) (10, false)).drawMod_mono hΔρ))
  have table : ∀ Δ, Δ < 7 → Δ < simX240.gain Δ (OpenComposition.listSum
      (fun i => (partsSim 99 (by decide) i).drawMod Δ) (4, true) [(10, false), (10, false)]) + 1 := by
    decide
  exact Nat.lt_irrefl Δ (Nat.lt_of_lt_of_le (table Δ (Nat.lt_succ_of_le hΔ))
    (Nat.le_trans (Nat.add_le_add_right (simX240.gain_mono (Nat.le_refl Δ) hMono) 1) hX))

/-- At every drift the stride-two three-part closing fails to absorb at each radius below seven. -/
theorem triple2_absorb_fails_below_seven :
    ∀ δ Δ, Δ < 7 →
      Δ < closePathBlockGain simX240x2 tripleSim2 δ 2 Δ +
        CoreHelpers.natMax simX240x2.ε tripleSim2.ε :=
  fun δ Δ hΔ => Nat.gt_of_not_le (fun h =>
    triple_absorb_fails_six Δ (Δ + δ) (Nat.le_add_right Δ δ) (Nat.le_of_lt_succ hΔ)
      (composeList_coarsened_closed_absorb_unit (partsContract 99 (by decide)) simX240
        (fun y h => subStep240 (fun _ => y) h ()) (fun _ _ _ _ st => st) (fun _ _ _ ep => ep)
        (fun _ q h ep => halfStep_le 240 q (h ()) ep) (partsSim 99 (by decide)) 1
        (partsPathSim 99 (by decide)) (4, true) [(10, false), (10, false)]
        (fun p _ => OpenSubLaxSim.coarsenPath_coarseGe (partsSim 99 (by decide) p)
          (fun y qX => (y + CoreHelpers.natMin 240 qX) / 3) (fun _ _ _ _ st => st)
          (fun _ _ _ ep => ep) (fun _ _ _ ep => ep) (fun _ _ _ ep => ep)
          (fun _ q _ ep => Nat.le_trans (div_mono_nat
            (Nat.add_le_add ep (CoreHelpers.natMin_le_left 240 _)) 3) (by decide)) 1)
        2 δ Δ (by decide)
        (fun _ _ => (by decide : CoreHelpers.natMax simX240.ε tripleSim2.ε ≤ 1 + 1)) h))

/-- The stride-two three-part closing at zero drift fails to absorb at each radius below seven. -/
theorem triple2_absorb_fails_six :
    ∀ Δ, Δ < 7 →
      Δ < closePathBlockGain simX240x2 tripleSim2 0 2 Δ +
        CoreHelpers.natMax simX240x2.ε tripleSim2.ε :=
  triple2_absorb_fails_below_seven 0

/-- **The excursion radius at `δ = 0`, `Δ = 7` is `7`** (`triple2_radius`): the second half of
`triple2_closing`; inside `coarsened_closing_of_coarseLe` one step of the closing's path gain keeps
`7`, so every iterate from `7` is `7`, by the general radius law
`closePathStepGain_iterMap_eq_of_le`. (With a part's `η > 0` no step could keep `Δ`,
by `add_eta_le_closePathStepGain`; `coarsenPath` now has `η = 0`.) -/
theorem triple2_radius :
    Viability.iterMap (closePathStepGain simX240x2 tripleSim2 0) (2 - 1) 7 = 7 :=
  triple2_closing.2

/-- Drift `0` on the one-point certificate: both paths stay at `tripleFix`. -/
theorem triple2_drift :
    ∀ q : Nat × OpenComposition.ListCarrier Nat [(10, false), (10, false)], q = tripleFix →
      ∀ i, i < 2 →
        SlackDist.nat.d (simX240x2.pathX q.1
            (composeListDrawQ (fun p => partDrawQ p.1) (4, true) [(10, false), (10, false)] q.2) i)
          q.1 ≤ 0 ∧
        (composeListMetric (fun _ : Nat × Bool => SlackDist.nat) (4, true)
          [(10, false), (10, false)]).d (tripleSim2.pathA q.2 q.1 i) q.2 ≤ 0 := by
  intro q hq i _
  subst hq
  refine ⟨Nat.le_of_eq ((congrArg (fun z => distNat z 198) (pathX_fix i)).trans (distNat_self 198)),
    ?_⟩
  rw [pathA_fix i]
  exact Nat.le_of_eq ((composeListMetric (fun _ : Nat × Bool => SlackDist.nat) (4, true)
    [(10, false), (10, false)]).refl _)

/-- Margin at radius `7` around the paths of `tripleFix` (both at `tripleFix` at every offset):
the substrate is at least `198 - 7 = 191`. -/
theorem triple2_margin :
    ∀ (q : Nat × OpenComposition.ListCarrier Nat [(10, false), (10, false)]) (i : Nat)
      (u : (Unit → Nat) × OpenComposition.ListCarrier (Nat × Bool) [(10, false), (10, false)]),
      q = tripleFix → i < 2 →
      (OpenComposition.SlackDist.max SlackDist.nat
        (composeListMetric (fun _ : Nat × Bool => SlackDist.nat) (4, true)
          [(10, false), (10, false)])).d
        (u.1 (), composeListProj (fun _ : Nat × Bool => Prod.fst) (4, true)
          [(10, false), (10, false)] u.2)
        (simX240x2.pathX q.1
            (composeListDrawQ (fun p => partDrawQ p.1) (4, true) [(10, false), (10, false)] q.2) i,
          tripleSim2.pathA q.2 q.1 i) ≤
        Viability.iterMap (closePathStepGain simX240x2 tripleSim2 0) (2 - 1) 7 →
      ∀ k, 191 ≤ u.1 k := by
  intro q i u hq _ hd k
  subst hq
  cases k
  have hX : distNat (u.1 ()) (simX240x2.pathX 198 drawFix i) ≤ 7 :=
    Nat.le_trans (CoreHelpers.le_natMax_left _ _) (Nat.le_trans hd (Nat.le_of_eq triple2_radius))
  exact floor_of_near (Nat.le_of_eq (pathX_fix i).symm) (by decide : 7 ≤ 198) hX

/-- **The three-part composite of `three_part_lax_kernel`, at block stride `2` with the
excursion measured against macro paths, keeps the substrate at or above `191` forever**
(`three_part_stride_two_lax_kernel`): `closed_path_lax_kernel` at `σ k = 2k`, `Mstride = 2`,
`δ = 0`, `Δ = 7`, the one-point certificate `tripleCert2`, on `tripleSim2` (the composite of the
per-part coarsenings). Its absorption `triple2_absorb` and margin radius `7` (`triple2_radius`)
are the two halves of `triple2_closing`, one call of `coarsened_closing_of_coarseLe` on
`tripleSim2_coarseLe`; the evaluation it rests on is the stride-`1` evaluation
`triple_absorb_seven`, shared with `three_part_stride_one_seven` and
`three_part_close_coarsen_seven`. The
closed system and the start are those of `three_part_lax_kernel` and of
`three_part_floor_le_of_stride_bound`, which caps every closing at stride bound `2` or more under
`SubstrateLaxSim`'s block-start excursion at `120`. The instance shows that the closing applies at
stride `2`; it does not show that stride `2` is needed (at radius `7` the stride-`1` closing also
certifies `191`, `three_part_stride_one_seven`). Outside Lean: the reachable states from the
start number `165`, with least substrate value `195`. -/
theorem three_part_stride_two_lax_kernel :
    Viability.Kernel
      (OpenComposition.closedProcess
        (OpenComposition.composeListComponent partsComp (4, true) [(10, false), (10, false)])
        (OpenComposition.composeListContract (partsContract 99 (by decide)) (4, true)
          [(10, false), (10, false)])
        (OpenComposition.composeListObs sgObs [(10, false), (10, false)])
        sgChannel G240 sgEnvDraw sgJointAdm)
      (OpenComposition.closedGuard
        (OpenComposition.composeListComponent partsComp (4, true) [(10, false), (10, false)])
        (OpenComposition.composeListContract (partsContract 99 (by decide)) (4, true)
          [(10, false), (10, false)])
        (fun _ => 191))
      (fun _ => 198, OpenComposition.composeListInit (fun _ => (99, false)) (4, true)
        [(10, false), (10, false)]) :=
  closed_path_lax_kernel strict_sigma2 2 stride_sigma2_le_two
    (OpenComposition.composeListContract (partsContract 99 (by decide)) (4, true)
      [(10, false), (10, false)])
    (OpenComposition.composeListObs sgObs [(10, false), (10, false)]) sgChannel simX240x2
    tripleSim2 tripleCert2 0 triple2_drift (fun _ => 191) 7 triple2_absorb triple2_margin
    (by decide : (198 : Nat) ≤ 240)
    (by decide : (99 : Nat) ≤ 121 ∧ ((99 : Nat) ≤ 121 ∧ (99 : Nat) ≤ 121)) rfl

/-! ### A two-point certificate whose substrate path moves inside the block -/

/-- The macro state `(200; 99, 99, 99)`. -/
def tripleStart : Nat × OpenComposition.ListCarrier Nat [(10, false), (10, false)] :=
  ((200, (99, (99, 99))) : Nat × (Nat × (Nat × Nat)))

/-- The two macro states `tripleStart` and `tripleFix`. -/
def pairKQ (q : Nat × OpenComposition.ListCarrier Nat [(10, false), (10, false)]) : Prop :=
  q = tripleStart ∨ q = tripleFix

theorem partPath_start : partPath 200 99 = 99 := by decide

/-- One two-step macro step from `tripleStart` lands at `tripleFix`: the substrate goes
`200, 199, 198` under the draw `42`, every part stays at `99`. -/
theorem tripleStart_step2
    {act : Unit × OpenComposition.ListCarrier Unit [(10, false), (10, false)]}
    {q' : Nat × OpenComposition.ListCarrier Nat [(10, false), (10, false)]}
    (step : (closedMacroProcess RX240x2
      (listPortProcess (fun _ => partMacro2) (4, true) [(10, false), (10, false)])
      (composeListDrawQ (fun p => partDrawQ p.1) (4, true) [(10, false), (10, false)])).step
        tripleStart act q') :
    q' = tripleFix := by
  obtain ⟨hqX, hqA, hqB, hqC⟩ := step
  change q'.1 = subStep240 (fun _ => subStep240 (fun _ => 200) drawFix ()) drawFix () at hqX
  change q'.2.1 = partPath 200 (partPath 200 99) at hqA
  change q'.2.2.1 = partPath 200 (partPath 200 99) at hqB
  change q'.2.2.2 = partPath 200 (partPath 200 99) at hqC
  have eqX : q'.1 = 198 := Eq.trans hqX (by decide)
  have eqA : q'.2.1 = 99 := Eq.trans hqA (by decide)
  have eqB : q'.2.2.1 = 99 := Eq.trans hqB (by decide)
  have eqC : q'.2.2.2 = (99 : Nat) :=
    Eq.trans hqC (by decide : partPath 200 (partPath 200 99) = (99 : Nat))
  exact quad_eq q' eqX eqA eqB eqC

/-- The two-point certificate `{tripleStart, tripleFix}` of the three-part two-step macro
process. -/
def pairCert2 : Viability.Certificate
    (closedMacroProcess RX240x2
      (listPortProcess (fun _ => partMacro2) (4, true) [(10, false), (10, false)])
      (composeListDrawQ (fun p => partDrawQ p.1) (4, true) [(10, false), (10, false)]))
    pairKQ pairKQ where
  within _ hK := hK
  closed q _ _ step hK := by
    show _ = tripleStart ∨ _ = tripleFix
    cases hK with
    | inl h =>
      subst h
      exact Or.inr (tripleStart_step2 step)
    | inr h =>
      subst h
      exact Or.inr (tripleFix_step2 step)

/-- The parts' path at `tripleStart` stays at `(99, 99, 99)`. -/
theorem pathA_start (i : Nat) :
    tripleSim2.pathA tripleStart.2 tripleStart.1 i = tripleStart.2 := by
  show (Viability.iterMap (partPath 200) i 99,
      (Viability.iterMap (partPath 200) i 99, Viability.iterMap (partPath 200) i 99)) =
    ((99 : Nat), ((99 : Nat), (99 : Nat)))
  rw [iterMap_fixed (g := partPath 200) (a := 99) partPath_start i]

/-- The stride-`1` closing condition of the three-part system at `Δ = 7` with the coupling inputs
raised by the drift `1` (read at `7 + 1`): draw moduli `3, 1, 1` (sum `5`), substrate gain
`(7 + 5 + 1) / 2 = 6`, part gains `(7 + 8 + 2) / 3 = 5`, slack `1`; `6 + 1 ≤ 7`, by `decide`. -/
theorem triple_absorb_seven_drift_one :
    CoreHelpers.natMax
        (simX240.gain 7 (OpenComposition.listSum (fun i => (partsSim 99 (by decide) i).drawMod (7 + 1))
          (4, true) [(10, false), (10, false)]))
        (OpenComposition.listMax (fun i => (partsSim 99 (by decide) i).gain 7 (7 + 1))
          (4, true) [(10, false), (10, false)]) +
      CoreHelpers.natMax simX240.ε
        (OpenComposition.listMax (fun i => (partsSim 99 (by decide) i).ε)
          (4, true) [(10, false), (10, false)]) ≤ 7 := by
  dsimp only [OpenComposition.listSum, OpenComposition.listMax, partsSim, partSim, simX240,
    CoreHelpers.natMax]
  decide

/-- **The parts-first stride-`2` closing at `δ = 1`, `Δ = 7`** (`pair2_closing`): the closing of
`simX240x2` with `tripleSim2` at drift `1` absorbs at `7` and its in-block radius from `7` is `7`.
One call of `coarsened_closing_of_coarseLe` on `tripleSim2_coarseLe` and the stride-`1` condition
with coupling inputs raised by `1`, `triple_absorb_seven_drift_one`. -/
theorem pair2_closing :
    closePathBlockGain simX240x2 tripleSim2 1 2 7 +
        CoreHelpers.natMax simX240x2.ε tripleSim2.ε ≤ 7 ∧
      Viability.iterMap (closePathStepGain simX240x2 tripleSim2 1) (2 - 1) 7 = 7 :=
  coarsened_closing_of_coarseLe simX240 (fun y h => subStep240 (fun _ => y) h ())
    (fun _ _ _ _ st => st) (fun _ _ _ ep => ep) (fun _ q h ep => halfStep_le 240 q (h ()) ep)
    (composeListSim (partsContract 99 (by decide)) (partsSim 99 (by decide)) (4, true)
      [(10, false), (10, false)])
    1 tripleSim2 tripleSim2_coarseLe 1 7 triple_absorb_seven_drift_one

/-- Absorption at `δ = 1`, `Δ = 7`: the first half of `pair2_closing`, a call of
`coarsened_closing_of_coarseLe` on the stride-`1` evaluation `triple_absorb_seven_drift_one`. (The
values, not stated in Lean: block gain `6`, slack `1`, `6 + 1 ≤ 7`.) -/
theorem pair2_absorb :
    closePathBlockGain simX240x2 tripleSim2 1 2 7 +
      CoreHelpers.natMax simX240x2.ε tripleSim2.ε ≤ 7 :=
  pair2_closing.1

/-- **The excursion radius at `δ = 1`, `Δ = 7` is `7`** (`pair2_radius`): the second half of
`pair2_closing`; inside `coarsened_closing_of_coarseLe` one step of the closing's path gain at drift
`1` keeps `7`, so every iterate from `7` is `7`, by the general radius law
`closePathStepGain_iterMap_eq_of_le`. -/
theorem pair2_radius :
    Viability.iterMap (closePathStepGain simX240x2 tripleSim2 1) (2 - 1) 7 = 7 :=
  pair2_closing.2

/-- Drift `1` on `{tripleStart, tripleFix}` at offsets `0` and `1`: the substrate path from
`tripleStart` is `200` then `199`; every other path point is its block-start value. -/
theorem pair2_drift :
    ∀ q : Nat × OpenComposition.ListCarrier Nat [(10, false), (10, false)], pairKQ q →
      ∀ i, i < 2 →
        SlackDist.nat.d (simX240x2.pathX q.1
            (composeListDrawQ (fun p => partDrawQ p.1) (4, true) [(10, false), (10, false)] q.2) i)
          q.1 ≤ 1 ∧
        (composeListMetric (fun _ : Nat × Bool => SlackDist.nat) (4, true)
          [(10, false), (10, false)]).d (tripleSim2.pathA q.2 q.1 i) q.2 ≤ 1 := by
  intro q hq i hi
  cases hq with
  | inl h =>
    subst h
    refine ⟨?_, ?_⟩
    · cases i with
      | zero => decide
      | succ i =>
        cases i with
        | zero => decide
        | succ i =>
          exact absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hi))
            (Nat.not_succ_le_zero i)
    · rw [pathA_start i]
      exact Nat.le_trans (Nat.le_of_eq ((composeListMetric (fun _ : Nat × Bool => SlackDist.nat)
        (4, true) [(10, false), (10, false)]).refl _)) (Nat.zero_le 1)
  | inr h =>
    have h0 := triple2_drift q h i hi
    exact ⟨Nat.le_trans h0.1 (Nat.zero_le 1), Nat.le_trans h0.2 (Nat.zero_le 1)⟩

/-- Margin at radius `7` around the substrate paths of `{tripleStart, tripleFix}` at offsets `0`
and `1` (`200`, `199`, `198`, `198`): the substrate is at least `198 - 7 = 191`. -/
theorem pair2_margin :
    ∀ (q : Nat × OpenComposition.ListCarrier Nat [(10, false), (10, false)]) (i : Nat)
      (u : (Unit → Nat) × OpenComposition.ListCarrier (Nat × Bool) [(10, false), (10, false)]),
      pairKQ q → i < 2 →
      (OpenComposition.SlackDist.max SlackDist.nat
        (composeListMetric (fun _ : Nat × Bool => SlackDist.nat) (4, true)
          [(10, false), (10, false)])).d
        (u.1 (), composeListProj (fun _ : Nat × Bool => Prod.fst) (4, true)
          [(10, false), (10, false)] u.2)
        (simX240x2.pathX q.1
            (composeListDrawQ (fun p => partDrawQ p.1) (4, true) [(10, false), (10, false)] q.2) i,
          tripleSim2.pathA q.2 q.1 i) ≤
        Viability.iterMap (closePathStepGain simX240x2 tripleSim2 1) (2 - 1) 7 →
      ∀ k, 191 ≤ u.1 k := by
  intro q i u hq hi hd k
  cases k
  have hX : distNat (u.1 ())
      (simX240x2.pathX q.1
        (composeListDrawQ (fun p => partDrawQ p.1) (4, true) [(10, false), (10, false)] q.2) i) ≤
      7 :=
    Nat.le_trans (CoreHelpers.le_natMax_left _ _) (Nat.le_trans hd (Nat.le_of_eq pair2_radius))
  have hge : 198 ≤ simX240x2.pathX q.1
      (composeListDrawQ (fun p => partDrawQ p.1) (4, true) [(10, false), (10, false)] q.2) i := by
    cases hq with
    | inl h =>
      subst h
      cases i with
      | zero => decide
      | succ i =>
        cases i with
        | zero => decide
        | succ i =>
          exact absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hi))
            (Nat.not_succ_le_zero i)
    | inr h =>
      subst h
      exact Nat.le_of_eq (pathX_fix i).symm
  exact floor_of_near hge (by decide : 7 ≤ 198) hX

/-- **From `(200; 99, 99, 99)` the three-part composite at block stride `2` keeps the substrate
at or above `191` forever, through a certificate whose substrate path moves inside the block**
(`three_part_drift_one_lax_kernel`): `closed_path_lax_kernel` at `σ k = 2k`, `Mstride = 2`,
`δ = 1`, `Δ = 7`, the two-point certificate `pairCert2` (the substrate path from `tripleStart`
goes `200`, `199`); absorption `pair2_absorb` and radius `pair2_radius` are the two halves of
`pair2_closing`, one call of `coarsened_closing_of_coarseLe` on the stride-`1` evaluation
`triple_absorb_seven_drift_one`. Here the drift `δ` and the certificate's set in the macro epoch do work: the
one-point certificate `tripleFix` does not contain the start. Outside Lean: the reachable states
from the start number `195`, with least substrate value `195`. -/
theorem three_part_drift_one_lax_kernel :
    Viability.Kernel
      (OpenComposition.closedProcess
        (OpenComposition.composeListComponent partsComp (4, true) [(10, false), (10, false)])
        (OpenComposition.composeListContract (partsContract 99 (by decide)) (4, true)
          [(10, false), (10, false)])
        (OpenComposition.composeListObs sgObs [(10, false), (10, false)])
        sgChannel G240 sgEnvDraw sgJointAdm)
      (OpenComposition.closedGuard
        (OpenComposition.composeListComponent partsComp (4, true) [(10, false), (10, false)])
        (OpenComposition.composeListContract (partsContract 99 (by decide)) (4, true)
          [(10, false), (10, false)])
        (fun _ => 191))
      (fun _ => 200, OpenComposition.composeListInit (fun _ => (99, false)) (4, true)
        [(10, false), (10, false)]) :=
  closed_path_lax_kernel strict_sigma2 2 stride_sigma2_le_two
    (OpenComposition.composeListContract (partsContract 99 (by decide)) (4, true)
      [(10, false), (10, false)])
    (OpenComposition.composeListObs sgObs [(10, false), (10, false)]) sgChannel simX240x2
    tripleSim2 pairCert2 1 pair2_drift (fun _ => 191) 7 pair2_absorb pair2_margin
    (by decide : (200 : Nat) ≤ 240)
    (by decide : (99 : Nat) ≤ 121 ∧ ((99 : Nat) ≤ 121 ∧ (99 : Nat) ≤ 121)) (Or.inl rfl)

/-! ### Drift over the whole macro epoch -/

set_option maxRecDepth 100000 in
/-- **With drift `δ = 120` the absorption premise of `closed_path_lax_kernel` for `simX240x2`
and `tripleSim2` at stride bound `2` fails at every `Δ ≤ 122`** (`uniform_drift_absorb_fails`):
this sufficient condition fails there; it is not an obstruction. `120` is the largest drift of the
substrate path over the whole macro epoch `qX ≤ 240` (outside Lean: at `qX = 0`, over the
composite's draws up to `54`), the burden a drift asked over the whole epoch instead of a
certificate's set would carry. Proved by `decide` over `Δ < 123`. -/
theorem uniform_drift_absorb_fails :
    ∀ Δ, Δ ≤ 122 →
      ¬ (closePathBlockGain simX240x2 tripleSim2 120 2 Δ +
          CoreHelpers.natMax simX240x2.ε tripleSim2.ε ≤ Δ) := by
  have h : ∀ Δ, Δ < 123 →
      ¬ (closePathBlockGain simX240x2 tripleSim2 120 2 Δ +
          CoreHelpers.natMax simX240x2.ε tripleSim2.ε ≤ Δ) := by
    decide
  exact fun Δ hΔ => h Δ (Nat.lt_succ_of_le hΔ)

/-! ### The same system at stride `1`, at its least radius

Its closing condition at `7`, `triple_absorb_seven`, stands above, before `triple2_closing`, which
calls it. -/

/-- Within `7` of `(198; 99, 99, 99)` the substrate is at least `191`. -/
theorem triple_margin_seven :
    ∀ (q : Nat × OpenComposition.ListCarrier Nat [(10, false), (10, false)]) (x : Unit → Nat)
      (p : OpenComposition.ListCarrier Nat [(10, false), (10, false)]),
      q = tripleFix →
      (OpenComposition.SlackDist.max SlackDist.nat
        (composeListMetric (fun _ : Nat × Bool => SlackDist.nat) (4, true)
          [(10, false), (10, false)])).d (x (), p) q ≤ 7 →
      ∀ k, 191 ≤ x k := by
  intro q x p hq hd k
  subst hq
  cases k
  have hX : distNat (x ()) 198 ≤ 7 := Nat.le_trans (CoreHelpers.le_natMax_left _ _) hd
  exact le_sub_of_distNat_le (by decide : 7 ≤ 198) hX

/-- **At stride `1` the three-part system keeps the substrate at or above `191`**
(`three_part_stride_one_seven`): `composeList_closed_lax_kernel` at `Δ = ρ = 7`, the least radius
at which the stride-`1` condition holds (`triple_absorb_fails_six`), with the one-point
certificate `tripleCert`. `three_part_lax_kernel` uses radius `10` and certifies `188`. The
stride-`2` closing of `three_part_stride_two_lax_kernel` (the stride-`1` simulations coarsened, then
closed) also certifies `191` at `Δ = 7`, its path radius being `7` (`triple2_radius`), the
stride-`1` margin radius; below `7` neither condition holds (`triple_absorb_fails_six`,
`StrideTwoWitness.triple2_absorb_fails_six`). That no larger radius does better with this
certificate is an argument outside Lean (the margin radius grows with `Δ`). -/
theorem three_part_stride_one_seven :
    Viability.Kernel
      (OpenComposition.closedProcess
        (OpenComposition.composeListComponent partsComp (4, true) [(10, false), (10, false)])
        (OpenComposition.composeListContract (partsContract 99 (by decide)) (4, true)
          [(10, false), (10, false)])
        (OpenComposition.composeListObs sgObs [(10, false), (10, false)])
        sgChannel G240 sgEnvDraw sgJointAdm)
      (OpenComposition.closedGuard
        (OpenComposition.composeListComponent partsComp (4, true) [(10, false), (10, false)])
        (OpenComposition.composeListContract (partsContract 99 (by decide)) (4, true)
          [(10, false), (10, false)])
        (fun _ => 191))
      (fun _ => 198, OpenComposition.composeListInit (fun _ => (99, false)) (4, true)
        [(10, false), (10, false)]) :=
  composeList_closed_lax_kernel strict_id 1 stride_id_le_one (partsContract 99 (by decide)) sgObs
    sgChannel simX240 (partsSim 99 (by decide)) (4, true) [(10, false), (10, false)] tripleCert
    (fun _ => 191) 7 7 (Nat.le_refl 7) triple_absorb_seven triple_margin_seven
    (by decide : (198 : Nat) ≤ 240) (fun _ _ => (by decide : (99 : Nat) ≤ 121)) rfl

/-! ### The closed stride-`1` simulation read in blocks of two -/

/-- The macro step of the closed three-part system: the substrate takes one step of `G240` under
the parts' macro draw, every part one step of `partPath` at the substrate's macro value. -/
def tripleStep (q : Nat × OpenComposition.ListCarrier Nat [(10, false), (10, false)]) :
    Nat × OpenComposition.ListCarrier Nat [(10, false), (10, false)] :=
  ((subStep240 (fun _ => q.1)
      (composeListDrawQ (fun p => partDrawQ p.1) (4, true) [(10, false), (10, false)] q.2) (),
    (partPath q.1 q.2.1, (partPath q.1 q.2.2.1, partPath q.1 q.2.2.2))) :
    Nat × (Nat × (Nat × Nat)))

/-- The closed three-part macro process is the deterministic step `tripleStep`. -/
theorem tripleStep_det : ∀ q b q', (closedMacroProcess RX240
    (listPortProcess (fun _ => partMacro) (4, true) [(10, false), (10, false)])
    (composeListDrawQ (fun p => partDrawQ p.1) (4, true) [(10, false), (10, false)])).step q b q' →
    q' = tripleStep q := by
  intro q b q' step
  obtain ⟨hqX, hqA, hqB, hqC⟩ := step
  exact quad_eq q' hqX hqA hqB hqC

/-- `tripleStep` is a step of the closed three-part macro process from every state. -/
theorem tripleStep_live : ∀ q, ∃ b, (closedMacroProcess RX240
    (listPortProcess (fun _ => partMacro) (4, true) [(10, false), (10, false)])
    (composeListDrawQ (fun p => partDrawQ p.1) (4, true) [(10, false), (10, false)])).step
    q b (tripleStep q) := fun _ =>
  ⟨(((), ((), ((), ()))) : Unit × (Unit × (Unit × Unit))),
    And.intro rfl (And.intro rfl (And.intro rfl rfl))⟩

/-- **The closed stride-`1` simulation read in blocks of two certifies `191`**
(`three_part_coarsened_certifies_191`): the closed stride-`1`
simulation of the three-part system (`tripleClosedSim`), read in blocks of two
(`LaxSim.coarsen` at `n = 1`, a path simulation at `σ k = 2k` onto `tripleStep` iterated twice),
closes at `Δ = 7` from `(198; (99, false)³)` with the floor `191`
(`PathLaxSim.CertifiesAt`, which gives the kernel by `PathLaxSim.CertifiesAt.kernel`). One call of
`LaxSim.coarsen_certifiesAt_iff` on the stride-`1` closing at `7` of `three_part_stride_one_seven`
(certificate `tripleCert`, absorption `triple_absorb_seven` through `composeList_closed_absorb`,
margin `triple_margin_seven`). The stride-`2` closing of `three_part_stride_two_lax_kernel`, which
coarsens the parts before closing them, certifies `191` at the same `Δ` too; the two use different
macro processes and certificates (`tripleCert2` against held inputs, `tripleCert` against the
iterated closed step). -/
theorem three_part_coarsened_certifies_191 :
    (tripleClosedSim.coarsen tripleStep tripleStep_det 1).CertifiesAt (fun u => ∀ k, 191 ≤ u.1 k)
      (fun _ => 198, OpenComposition.composeListInit (fun _ => (99, false)) (4, true)
        [(10, false), (10, false)]) 7 :=
  have hab := composeList_closed_absorb strict_id 1 stride_id_le_one
    (partsContract 99 (by decide)) sgObs sgChannel simX240 (partsSim 99 (by decide))
    (4, true) [(10, false), (10, false)] 7 7 (Nat.le_refl 7) triple_absorb_seven
  (LaxSim.coarsen_certifiesAt_iff tripleClosedSim tripleStep tripleStep_det tripleStep_live 1).mpr
    (LaxSim.unitCertifiesAt_of_closing tripleClosedSim tripleCert 7 hab.1
      (fun q u hq hd => triple_margin_seven q u.1
        (composeListProj (fun _ : Nat × Bool => Prod.fst) (4, true) [(10, false), (10, false)] u.2)
        hq (Nat.le_trans hd hab.2))
      ⟨(by decide : (198 : Nat) ≤ 240),
        composeListSim_epoch_init (partsContract 99 (by decide)) (partsSim 99 (by decide)) 0
          [(10, false), (10, false)] (4, true) (fun _ _ => (by decide : (99 : Nat) ≤ 121)),
        (OpenComposition.composeListContract (partsContract 99 (by decide)) (4, true)
          [(10, false), (10, false)]).init_in⟩
      rfl)

/-! ### The composite of the parts read in blocks of two, closed: the evaluated case of the iff -/

/-- The three parts' macro step at one substrate macro value: each part one step of `partPath`. -/
def listPartStep (q : OpenComposition.ListCarrier Nat [(10, false), (10, false)]) (qX : Nat) :
    OpenComposition.ListCarrier Nat [(10, false), (10, false)] :=
  ((partPath qX q.1, (partPath qX q.2.1, partPath qX q.2.2)) : Nat × (Nat × Nat))

/-- The three parts' macro process is the deterministic step `listPartStep`. -/
theorem listPart_det : ∀ q qX b q', (listPortProcess (fun _ => partMacro) (4, true)
    [(10, false), (10, false)]).step q (qX, b) q' → q' = listPartStep q qX := by
  intro q qX b q' step
  obtain ⟨hA, hB, hC⟩ := step
  change q'.1 = partPath qX q.1 at hA
  change q'.2.1 = partPath qX q.2.1 at hB
  change q'.2.2 = partPath qX q.2.2 at hC
  exact (congr (congrArg Prod.mk hA) (congr (congrArg Prod.mk hB) hC) :
    ((q'.1, (q'.2.1, q'.2.2)) : Nat × (Nat × Nat)) =
      (partPath qX q.1, (partPath qX q.2.1, partPath qX q.2.2)))

/-- `listPartStep` keeps the composite's macro epoch (every part at most `121`). -/
theorem listPart_epochStep : ∀ k q qX,
    (composeListSim (partsContract 99 (by decide)) (partsSim 99 (by decide)) (4, true)
      [(10, false), (10, false)]).EpochQ k q →
    (composeListSim (partsContract 99 (by decide)) (partsSim 99 (by decide)) (4, true)
      [(10, false), (10, false)]).EpochQ k (listPartStep q qX) := by
  intro _ q qX ep
  obtain ⟨e₁, e₂, e₃⟩ := ep
  have bound : ∀ u : Nat, u ≤ 121 → partPath qX u ≤ 121 := fun u eu =>
    Nat.le_trans (div_mono_nat (Nat.add_le_add eu (CoreHelpers.natMin_le_left 240 qX)) 3)
      (by decide)
  exact And.intro (bound q.1 e₁) (And.intro (bound q.2.1 e₂) (bound q.2.2 e₃))

/-- The composite of the three parts (`composeListSim`, the open part of `tripleClosedSim`) read
in blocks of two as one open part (`OpenSubLaxSim.coarsenPath` at `n = 1`, onto `listPartStep`
held at one substrate macro value for two steps). It is a different simulation from `tripleSim2`,
the composite of the per-part coarsenings, with a different macro process. -/
def tripleCoarse :=
  (composeListSim (partsContract 99 (by decide)) (partsSim 99 (by decide)) (4, true)
    [(10, false), (10, false)]).coarsenPath listPartStep listPart_det (fun _ _ _ ep => ep)
    (fun _ _ _ ep => ep) (fun _ _ _ ep => ep) listPart_epochStep 1

/-- At every drift and radius, composing the three coarsened parts and coarsening their open
composite give equivalent stride-two absorption conditions with the same substrate. -/
theorem three_part_routes_absorb_iff (δ Δ : Nat) :
    closePathBlockGain simX240x2 tripleSim2 δ 2 Δ +
        CoreHelpers.natMax simX240x2.ε tripleSim2.ε ≤ Δ ↔
      closePathBlockGain simX240x2 tripleCoarse δ 2 Δ +
        CoreHelpers.natMax simX240.ε
          (composeListSim (partsContract 99 (by decide)) (partsSim 99 (by decide)) (4, true)
            [(10, false), (10, false)]).ε ≤ Δ := by
  have parts := composeList_coarsened_closing_absorb_iff (partsContract 99 (by decide)) simX240
    (fun y h => subStep240 (fun _ => y) h ()) (fun _ _ _ _ st => st) (fun _ _ _ ep => ep)
    (fun _ q h ep => halfStep_le 240 q (h ()) ep) (partsSim 99 (by decide)) 1
    (partsPathSim 99 (by decide)) (4, true) [(10, false), (10, false)]
    (fun _ _ => ⟨fun _ _ => Nat.le_refl _, Nat.le_refl _, fun _ _ => Nat.le_refl _, fun _ => Nat.le_refl _⟩)
    (fun _ _ => ⟨fun _ _ => Nat.le_refl _, Nat.le_refl _, fun _ => Nat.le_refl _⟩)
    δ Δ (by decide) (fun _ _ => (by decide : CoreHelpers.natMax simX240.ε tripleSim2.ε ≤ 1 + 1))
  exact parts.trans (coarsened_closing_absorb_iff_drift simX240
    (fun y h => subStep240 (fun _ => y) h ()) (fun _ _ _ _ st => st) (fun _ _ _ ep => ep)
    (fun _ q h ep => halfStep_le 240 q (h ()) ep)
    (composeListSim (partsContract 99 (by decide)) (partsSim 99 (by decide)) (4, true)
      [(10, false), (10, false)]) listPartStep listPart_det (fun _ _ _ ep => ep)
    (fun _ _ _ ep => ep) listPart_epochStep 1 δ Δ (by decide) (by decide)).symm

/-- **On the three-part system at `Δ = 7`, both readings in blocks of two absorb with radius `7`**
(`three_part_close_coarsen_seven`): the substrate and the composite of the three parts, each read
in blocks of two (`simX240x2`, `tripleCoarse`) and closed at drift `0`, absorb at `7` with
in-block radius `7`; and the closed stride-`1` simulation `tripleClosedSim` read in blocks of two
(`LaxSim.coarsen` at `n = 1` onto `tripleStep`) absorbs at `7` with in-block radius `7`. The first
is `coarsened_closing_of_unit` on the stride-`1` absorption `triple_absorb_seven`; the second is
`close_coarsen_absorb_iff.mp` of the first. It is about `tripleCoarse`, not about `tripleSim2`
(on which `three_part_stride_two_lax_kernel` is built); the closing of `tripleSim2` at `7`
(`triple2_closing`) is a call of the same law, `coarsened_closing_of_coarseLe`, on the same
premise. It is about closing data: the macro certificates of the two readings are not compared. -/
theorem three_part_close_coarsen_seven :
    (closePathBlockGain simX240x2 tripleCoarse 0 2 7 +
        CoreHelpers.natMax simX240.ε
          (composeListSim (partsContract 99 (by decide)) (partsSim 99 (by decide)) (4, true)
            [(10, false), (10, false)]).ε ≤ 7 ∧
      Viability.iterMap (closePathStepGain simX240x2 tripleCoarse 0) 1 7 = 7) ∧
    ((tripleClosedSim.coarsen tripleStep tripleStep_det 1).α 7 +
        (tripleClosedSim.coarsen tripleStep tripleStep_det 1).ε ≤ 7 ∧
      (tripleClosedSim.coarsen tripleStep tripleStep_det 1).β 7 = 7) :=
  have parts := coarsened_closing_of_unit simX240 (fun y h => subStep240 (fun _ => y) h ())
    (fun _ _ _ _ st => st) (fun _ _ _ ep => ep) (fun _ q h ep => halfStep_le 240 q (h ()) ep)
    (composeListSim (partsContract 99 (by decide)) (partsSim 99 (by decide)) (4, true)
      [(10, false), (10, false)]) listPartStep listPart_det (fun _ _ _ ep => ep)
    (fun _ _ _ ep => ep) listPart_epochStep 1 0 7 triple_absorb_seven
  ⟨parts,
    (close_coarsen_absorb_iff
      (OpenComposition.composeListContract (partsContract 99 (by decide)) (4, true)
        [(10, false), (10, false)])
      (OpenComposition.composeListObs sgObs [(10, false), (10, false)]) sgChannel simX240
      (fun y h => subStep240 (fun _ => y) h ()) (fun _ _ _ _ st => st) (fun _ _ _ ep => ep)
      (fun _ q h ep => halfStep_le 240 q (h ()) ep)
      (composeListSim (partsContract 99 (by decide)) (partsSim 99 (by decide)) (4, true)
        [(10, false), (10, false)]) listPartStep listPart_det (fun _ _ _ ep => ep)
      (fun _ _ _ ep => ep) listPart_epochStep tripleStep tripleStep_det 1 7
      (Nat.le_refl 1) (Nat.le_succ 1)).mp parts⟩

end StrideTwoWitness

namespace SlackGapWitness

open CoupledSmallGainWitness ThreePartWitness StrideTwoWitness

/-- The substrate with declared slack two. -/
def simXslack2 := simX240.raise simX240.gain simX240.gain_mono (fun _ _ => Nat.le_refl _) 2 (Nat.zero_le 2)

/-- The false-tagged part also charges the truncated difference r − 2. -/
def gapGain (p : Nat × Bool) (r rX : Nat) : Nat :=
  if p.2 then (r + rX + 2) / 3 else CoreHelpers.natMax ((r + rX + 2) / 3) (r - 2)

/-- The true-tagged part declares slack three and the false-tagged part slack one. -/
def gapEps (p : Nat × Bool) : Nat := if p.2 then 3 else 1

/-- The indexed part with the declared gain and slack above. -/
def gapPartSim (p : Nat × Bool) :=
  (partsSim 99 (by decide) p).raise (gapGain p)
    (by
      intro a b x y ab xy
      have base := div_mono_nat (Nat.add_le_add_right (Nat.add_le_add ab xy) 2) 3
      cases p with
      | mk k bit =>
        cases bit with
        | true => exact base
        | false =>
          exact CoreHelpers.natMax_le (Nat.le_trans base (CoreHelpers.le_natMax_left _ _))
            (Nat.le_trans (Naturals.sub_le_of_le_add (Nat.le_trans ab (CoreHelpers.le_add_sub_self_nat b 2)))
              (CoreHelpers.le_natMax_right _ _)))
    (by
      intro r rX
      cases p with
      | mk k bit => cases bit with
        | true => exact Nat.le_refl _
        | false => exact CoreHelpers.le_natMax_left _ _)
    (gapEps p) (by
      cases p with
      | mk k bit => cases bit with
        | false => exact Nat.le_refl 1
        | true => exact (by decide : 1 ≤ 3))

/-- The raised part read in blocks of two at a held substrate value. -/
def gapPartPath (p : Nat × Bool) :=
  (gapPartSim p).coarsenPath (fun y qX => partPath qX y) (fun _ _ _ _ st => st)
    (fun _ _ _ ep => ep) (fun _ _ _ ep => ep) (fun _ _ _ ep => ep)
    (fun _ q qX ep => Nat.le_trans (div_mono_nat
      (Nat.add_le_add ep (CoreHelpers.natMin_le_left 240 qX)) 3) (by decide)) 1

/-- The substrate with slack two read in blocks of two under a held draw. -/
def simXslack2x2 :=
  simXslack2.coarsenPath (fun y h => subStep240 (fun _ => y) h ()) (fun _ _ _ _ st => st)
    (fun _ _ _ ep => ep) (fun _ q h ep => halfStep_le 240 q (h ()) ep) 1

/-- The two raised parts coarsened separately and then composed. -/
def gapPairPath := composeListPathSim (partsContract 99 (by decide)) gapPartPath (10, false) [(10, true)]

/-- One macro step of each part at the same substrate value. -/
def gapPairStep (q : OpenComposition.ListCarrier Nat [(10, true)]) (qX : Nat) :
    OpenComposition.ListCarrier Nat [(10, true)] := ((partPath qX q.1, partPath qX q.2) : Nat × Nat)

/-- Every macro transition of the pair follows its two component steps. -/
theorem gapPair_det : ∀ q qX b q', (listPortProcess (fun _ => partMacro) (10, false) [(10, true)]).step
    q (qX, b) q' → q' = gapPairStep q qX :=
  pairPortProcess_det (RA := partMacro) (RB := partMacro)
    (fun y qX => partPath qX y) (fun _ _ _ _ st => st)
    (fun y qX => partPath qX y) (fun _ _ _ _ st => st)

/-- The pair step preserves the macro epoch of the unit composite. -/
theorem gapPair_epochStep : ∀ k q qX,
    (composeListSim (partsContract 99 (by decide)) gapPartSim (10, false) [(10, true)]).EpochQ k q →
    (composeListSim (partsContract 99 (by decide)) gapPartSim (10, false) [(10, true)]).EpochQ k
      (gapPairStep q qX) := by
  intro _ q qX ep
  have bound (u : Nat) (hu : u ≤ 121) : partPath qX u ≤ 121 :=
    Nat.le_trans (div_mono_nat (Nat.add_le_add hu (CoreHelpers.natMin_le_left 240 qX)) 3) (by decide)
  exact ⟨bound q.1 ep.1, bound q.2 ep.2⟩

/-- The two raised parts composed at unit stride and then coarsened together. -/
def gapCoarse :=
  (composeListSim (partsContract 99 (by decide)) gapPartSim (10, false) [(10, true)]).coarsenPath
    gapPairStep gapPair_det (fun _ _ _ ep => ep) (fun _ _ _ ep => ep) (fun _ _ _ ep => ep)
    gapPair_epochStep 1

/-- At radius ten and zero drift the declared parts-first moduli absorb and the unit moduli
fail. The substrate and true-tagged slack gaps are at most one, the false-tagged gap exceeds
one, and the parts-first gain is strictly below the composite coarsening formula at (10, 10). -/
theorem parts_first_strict_at_gap_two :
    closePathBlockGain simXslack2x2 gapPairPath 0 2 10 + CoreHelpers.natMax simXslack2.ε gapPairPath.ε ≤ 10 ∧
    ¬ (CoreHelpers.natMax
          (simXslack2.gain 10 (OpenComposition.listSum (fun i => (gapPartSim i).drawMod 10) (10, false) [(10, true)]))
          (OpenComposition.listMax (fun i => (gapPartSim i).gain 10 10) (10, false) [(10, true)]) +
        CoreHelpers.natMax simXslack2.ε (OpenComposition.listMax (fun i => (gapPartSim i).ε) (10, false) [(10, true)]) ≤ 10) ∧
    CoreHelpers.natMax simXslack2.ε gapPairPath.ε ≤ simXslack2.ε + 1 ∧
    CoreHelpers.natMax simXslack2.ε gapPairPath.ε ≤ (gapPartSim (10, true)).ε + 1 ∧
    ¬ (CoreHelpers.natMax simXslack2.ε gapPairPath.ε ≤ (gapPartSim (10, false)).ε + 1) ∧
    gapPairPath.gain 10 10 <
      (composeListSim (partsContract 99 (by decide)) gapPartSim (10, false) [(10, true)]).gain
        (Viability.iterMap (fun r => (composeListSim (partsContract 99 (by decide)) gapPartSim (10, false) [(10, true)]).gain r 10 +
          (composeListSim (partsContract 99 (by decide)) gapPartSim (10, false) [(10, true)]).ε) 1 10) 10 := by
  decide

/-- Coarsening the open composite of this pair fails absorption at radius ten and zero drift. -/
theorem composite_first_fails_at_ten :
    ¬ (closePathBlockGain simXslack2x2 gapCoarse 0 2 10 +
      CoreHelpers.natMax simXslack2.ε
        (composeListSim (partsContract 99 (by decide)) gapPartSim (10, false) [(10, true)]).ε ≤ 10) :=
  fun h => parts_first_strict_at_gap_two.2.1
    (coarsened_closed_absorb_unit simXslack2 (fun y h => subStep240 (fun _ => y) h ())
      (fun _ _ _ _ st => st) (fun _ _ _ ep => ep) (fun _ q h ep => halfStep_le 240 q (h ()) ep)
      (composeListSim (partsContract 99 (by decide)) gapPartSim (10, false) [(10, true)])
      gapPairStep gapPair_det (fun _ _ _ ep => ep) (fun _ _ _ ep => ep)
      gapPair_epochStep 1 0 10 (by decide) (by decide) h)

end SlackGapWitness

/-! ## Witness `SealedStrideWitness`: the sealed pair read in blocks -/

namespace SealedStrideWitness

open CoupledSmallGainWitness ThreePartWitness SealedPairWitness StrideTwoWitness

/-- One step of a cell's macro (`cellMacro`) at the pair `qYH` of outer and hidden macro values:
the cell reads the hidden value if `readsHidden`, the outer value otherwise. -/
def cellStep (readsHidden : Bool) (u : Nat) (qYH : Nat × Nat) : Nat :=
  (u + CoreHelpers.natMin 240 (if readsHidden then qYH.2 else qYH.1)) / 3

/-- The macro step of the sealed pair's root at the outer macro value `qY`: the sealed cluster
steps by `sealedStep` (both cells by `cellStep`, the hidden substrate by one step of `G240` under
the cluster's hidden draw `clusterDrawQ`), the outer part by `partPath`. It does not depend on the
phase weight. -/
def sealedRootStep (q : ((Nat × Nat) × Nat) × Nat) (qY : Nat) : ((Nat × Nat) × Nat) × Nat :=
  (sealedStep
      (fun (c : Nat × Nat) (qYH : Nat × Nat) => (cellStep true c.1 qYH, cellStep false c.2 qYH))
      (fun (y : Nat) (h : Unit → Nat) => subStep240 (fun _ => y) h ()) clusterDrawQ q.1 qY,
    partPath qY q.2)

/-- The sealed pair's root macro (`sealedPairCert`'s, without the substrate) is the deterministic
step `sealedRootStep`: `pairPortProcess_det` of `sealedMacroProcess_det` (cells by
`pairPortProcess_det`, hidden substrate `RX240`) and the outer part. -/
theorem sealedRoot_det : ∀ q qY b q',
    (pairPortProcess (sealedMacroProcess (pairPortProcess (cellMacro true) (cellMacro false)) RX240
      clusterDrawQ) partMacro).step q (qY, b) q' → q' = sealedRootStep q qY :=
  pairPortProcess_det
    (RA := sealedMacroProcess (pairPortProcess (cellMacro true) (cellMacro false)) RX240
      clusterDrawQ)
    (RB := partMacro)
    (sealedStep
      (fun (c : Nat × Nat) (qYH : Nat × Nat) => (cellStep true c.1 qYH, cellStep false c.2 qYH))
      (fun (y : Nat) (h : Unit → Nat) => subStep240 (fun _ => y) h ()) clusterDrawQ)
    (sealedMacroProcess_det (RC := pairPortProcess (cellMacro true) (cellMacro false))
      (RH := RX240) clusterDrawQ
      (fun (c : Nat × Nat) (qYH : Nat × Nat) => (cellStep true c.1 qYH, cellStep false c.2 qYH))
      (pairPortProcess_det (RA := cellMacro true) (RB := cellMacro false)
        (cellStep true) (fun _ _ _ _ h => h) (cellStep false) (fun _ _ _ _ h => h))
      (fun (y : Nat) (h : Unit → Nat) => subStep240 (fun _ => y) h ()) (fun _ _ _ _ st => st))
    (fun (q qY : Nat) => partPath qY q) (fun _ _ _ _ h => h)

/-- The depth-2 sealed root of `SealedPairWitness` at `σ = id`, stride bound `1`: the cluster
`clusterSim w` sealed with its hidden substrate `simX240` (`OpenSubLaxSim.hide`, kept modulus
`clusterKeepMod`), beside the outer part `partSim 10 false`. At `w = 2` it is the open part that
`hide_closed_lax_kernel` closes in `sealed_pair_lax_kernel`; at `w = 30` its absorption premise is
the one `heavy_phase_absorb_fails` refutes for `Δ ≤ 17`. -/
def sealedRootSim (w : Nat) :=
  (OpenSubLaxSim.hide (tolOuter := (hiddenContract w).tol) cluster_obs_split
      (fun _ _ _ _ _ _ => ⟨trivial, trivial⟩) 1 stride_id_le_one simX240 (clusterSim w)
      clusterKeepMod clusterKeepMod_mono (clusterKeep_lip w)).compose
    (partSim 10 false (99, false) (by decide))

/-- A part value at most `121` stays at most `121` after one step at any substrate value. -/
private theorem partPath_le_121 (x u : Nat) (hu : u ≤ 121) : partPath x u ≤ 121 :=
  Nat.le_trans (div_mono_nat (Nat.add_le_add hu (CoreHelpers.natMin_le_left 240 x)) 3)
    (by decide)

/-- The range-240 substrate meets the held-step block for one `subStep240` under the given draw. -/
theorem simX240Held : simX240.HeldStep (fun y h => subStep240 (fun _ => y) h ()) :=
  ⟨fun _ _ _ _ st => st, fun _ _ _ ep => ep, fun _ q h ep => halfStep_le 240 q (h ()) ep⟩

/-- For an initial cell value at most `121`, the cell meets the held-step block for its selected
input. -/
theorem cellHeld (readsHidden drawsKept : Bool) (k w : Nat) (init : Nat × Bool) (hInit : init.1 ≤ 121) :
    (cellSim readsHidden drawsKept k w init hInit).HeldStep (cellStep readsHidden) :=
  ⟨fun _ _ _ _ st => st, fun _ _ _ ep => ep, fun _ q qYH ep =>
    partPath_le_121 (if readsHidden then qYH.2 else qYH.1) q ep⟩

/-- For an initial part value at most `121`, the part meets the held-step block for `partPath`. -/
theorem partHeld (k : Nat) (bit : Bool) (init : Nat × Bool) (hInit : init.1 ≤ 121) :
    (partSim k bit init hInit).HeldStep (fun (q qY : Nat) => partPath qY q) :=
  ⟨fun _ _ _ _ st => st, fun _ _ _ ep => ep, fun _ q qY ep => partPath_le_121 qY q ep⟩

/-- At every phase weight the composed sealed pair meets the held-step block for `sealedRootStep`.
-/
theorem sealedRootHeld (w : Nat) : (sealedRootSim w).HeldStep sealedRootStep :=
  OpenSubLaxSim.HeldStep.compose
    (OpenSubLaxSim.HeldStep.hideWith (tolOuter := (hiddenContract w).tol) cluster_obs_split
      (fun _ _ _ _ _ _ => ⟨trivial, trivial⟩) 1 stride_id_le_one simX240 (clusterSim w)
      clusterKeepMod clusterKeepMod_mono (clusterKeep_lip w) (clusterSim w).drawMod
      (clusterSim w).drawMod_mono (fun t s q r j ep hd => (clusterSim w).draw_lip t s q r (Sum.inr j) ep hd)
      (OpenSubLaxSim.HeldStep.compose (cellHeld true true 3 w (92, false) (by decide))
        (cellHeld false false 4 0 (99, false) (by decide))) simX240Held)
    (partHeld 10 false (99, false) (by decide))

/-- At every phase weight, `sealedRootStep` preserves the sealed pair's macro epoch. -/
theorem sealedRoot_epochStep (w : Nat) : ∀ k q qY, (sealedRootSim w).EpochQ k q →
    (sealedRootSim w).EpochQ k (sealedRootStep q qY) :=
  (sealedRootHeld w).epochQ_step

/-- The outer substrate `simX240` read in blocks of `n + 1` by
`SubstrateLaxSim.HeldStep.coarsenPath` on `simX240Held`. -/
def simX240Path (n : Nat) :=
  simX240Held.coarsenPath n

/-- The sealed root at weight `w` read in blocks of `n + 1` using its held step and the
time-independent outer substrate epochs. -/
def sealedRootPath (w n : Nat) :=
  (sealedRootHeld w).coarsenPath (fun _ _ _ ep => ep) (fun _ _ _ ep => ep) n

/-- **The sealed pair read in blocks: absorption at `11` with radius `11`, and no absorption at
`10` at any drift** (`sealed_pair_coarse_closing`): for every block length `n + 1`, the closing of
`simX240` and the sealed root `sealedRootSim 2`, each read in blocks (`simX240Path`,
`sealedRootPath`), absorbs at `11` at drift `0` with in-block radius `11`; and at every drift `δ`
it does not absorb at `10`. The first is `sealTree_coarsened_closing` at `ρ = Δ = 11` on the
stride-`1` absorption `sealed_pair_absorb` (the absorption premise of `sealed_pair_lax_kernel`);
the second is `sealTree_coarsened_absorb_unit` (gaps: `εX = 0`, root slack `1`) refuted by
`sealed_pair_absorb_fails_at_ten`: a failure of the absorption premise at every block length and
drift, not a statement about the system. The tree is the one of `hide_closed_absorb`. About
closing data only: no kernel or certificate at block length `n + 1` is built. -/
theorem sealed_pair_coarse_closing (n : Nat) :
    (closePathBlockGain (simX240Path n) (sealedRootPath 2 n) 0 (n + 1) 11 +
        CoreHelpers.natMax simX240.ε (sealedRootSim 2).ε ≤ 11 ∧
      Viability.iterMap (closePathStepGain (simX240Path n) (sealedRootPath 2 n) 0) n 11 = 11) ∧
    ∀ δ : Nat, ¬ (closePathBlockGain (simX240Path n) (sealedRootPath 2 n) δ (n + 1) 10 +
        CoreHelpers.natMax simX240.ε (sealedRootSim 2).ε ≤ 10) := by
  have hT : SealTree 1 stride_id_le_one (sealedRootSim 2) _ _ :=
    .pair
      (.seal (tolOuter := (hiddenContract 2).tol) cluster_obs_split
        (fun _ _ _ _ _ _ => ⟨trivial, trivial⟩) simX240
        (.leaf (stride_le := stride_id_le_one) (clusterSim 2)) clusterKeepMod clusterKeepMod_mono
        (clusterKeep_lip 2))
      (.leaf (stride_le := stride_id_le_one) (partSim 10 false (99, false) (by decide)))
  exact ⟨sealTree_coarsened_closing simX240 (fun y h => subStep240 (fun _ => y) h ())
      (fun _ _ _ _ st => st) (fun _ _ _ ep => ep) (fun _ q h ep => halfStep_le 240 q (h ()) ep)
      (sealedRootSim 2) hT sealedRootStep sealedRoot_det (fun _ _ _ ep => ep) (fun _ _ _ ep => ep)
      (sealedRoot_epochStep 2) n 0 11 11 (Nat.le_refl 11) ⟨⟨trivial, Nat.le_refl 11⟩, trivial⟩
      sealed_pair_absorb,
    fun δ h => sealed_pair_absorb_fails_at_ten
      (sealTree_coarsened_absorb_unit simX240 (fun y h => subStep240 (fun _ => y) h ())
        (fun _ _ _ _ st => st) (fun _ _ _ ep => ep) (fun _ q h ep => halfStep_le 240 q (h ()) ep)
        (sealedRootSim 2) hT sealedRootStep sealedRoot_det (fun _ _ _ ep => ep)
        (fun _ _ _ ep => ep) (sealedRoot_epochStep 2) n δ 10 (Nat.le_refl 1) (Nat.le_succ 1) h)⟩

set_option maxRecDepth 100000 in
/-- **With the hidden phase weight `30`, the sealed pair read in blocks fails to absorb at every
`Δ ≤ 77` at every drift, and absorbs at `78` with radius `78`** (`heavy_phase_coarse_threshold`):
for every block length `n + 1`, the closing of `simX240Path n` and `sealedRootPath 30 n` does not
absorb at any `Δ ≤ 77` at any drift `δ`; at drift `0` it absorbs at `78` with in-block radius
`78`. Both are evaluations of the tree's stride-`1` absorption premise at `ρ = Δ` by `decide`
(a table of the `78` values `Δ < 78`, and the value at `78`: hidden term
`(78 + 76 + 1) / 2 + 1 = 78`, at `77` it is `(77 + 76 + 1) / 2 + 1 = 78 > 77`), carried to every
block length by `sealTree_coarsened_absorb_unit` (failures, at every drift) and
`sealTree_coarsened_closing` (absorption at `78`). So the threshold `78` of the stride-`1` premise
at `ρ = Δ` (named in the docstring of `heavy_phase_absorb_fails`) is evaluated inside this proof
and follows from the statement at drift `0` by `sealTree_coarsened_absorb_iff`; it is not stated as
a separate theorem. The failures are
failures of the absorption premise, not statements about the system (`heavy_phase_leaves` is what
the system does). Absorption above `78` is not stated; no kernel at any block length is built. -/
theorem heavy_phase_coarse_threshold (n : Nat) :
    (∀ δ Δ : Nat, Δ ≤ 77 →
      ¬ (closePathBlockGain (simX240Path n) (sealedRootPath 30 n) δ (n + 1) Δ +
        CoreHelpers.natMax simX240.ε (sealedRootSim 30).ε ≤ Δ)) ∧
    (closePathBlockGain (simX240Path n) (sealedRootPath 30 n) 0 (n + 1) 78 +
        CoreHelpers.natMax simX240.ε (sealedRootSim 30).ε ≤ 78 ∧
      Viability.iterMap (closePathStepGain (simX240Path n) (sealedRootPath 30 n) 0) n 78 = 78) := by
  have hT : SealTree 1 stride_id_le_one (sealedRootSim 30) _ _ :=
    .pair
      (.seal (tolOuter := (hiddenContract 30).tol) cluster_obs_split
        (fun _ _ _ _ _ _ => ⟨trivial, trivial⟩) simX240
        (.leaf (stride_le := stride_id_le_one) (clusterSim 30)) clusterKeepMod clusterKeepMod_mono
        (clusterKeep_lip 30))
      (.leaf (stride_le := stride_id_le_one) (partSim 10 false (99, false) (by decide)))
  have table : ∀ Δ, Δ < 78 →
      ¬ (CoreHelpers.natMax
          (simX240.gain Δ (clusterKeepMod Δ + (partSim 10 false (99, false) (by decide)).drawMod Δ))
          (CoreHelpers.natMax
            (CoreHelpers.natMax ((clusterSim 30).gain Δ Δ)
              (simX240.gain Δ ((clusterSim 30).drawMod Δ)))
            ((partSim 10 false (99, false) (by decide)).gain Δ Δ)) +
        CoreHelpers.natMax simX240.ε
          (CoreHelpers.natMax (CoreHelpers.natMax (clusterSim 30).ε simX240.ε)
            (partSim 10 false (99, false) (by decide)).ε) ≤ Δ) := by
    decide
  have at78 :
      CoreHelpers.natMax
          (simX240.gain 78 (clusterKeepMod 78 + (partSim 10 false (99, false) (by decide)).drawMod 78))
          (CoreHelpers.natMax
            (CoreHelpers.natMax ((clusterSim 30).gain 78 78)
              (simX240.gain 78 ((clusterSim 30).drawMod 78)))
            ((partSim 10 false (99, false) (by decide)).gain 78 78)) +
        CoreHelpers.natMax simX240.ε
          (CoreHelpers.natMax (CoreHelpers.natMax (clusterSim 30).ε simX240.ε)
            (partSim 10 false (99, false) (by decide)).ε) ≤ 78 := by
    decide
  exact ⟨fun δ Δ hΔ h => table Δ (Nat.lt_succ_of_le hΔ)
      (sealTree_coarsened_absorb_unit simX240 (fun y h => subStep240 (fun _ => y) h ())
        (fun _ _ _ _ st => st) (fun _ _ _ ep => ep) (fun _ q h ep => halfStep_le 240 q (h ()) ep)
        (sealedRootSim 30) hT sealedRootStep sealedRoot_det (fun _ _ _ ep => ep)
        (fun _ _ _ ep => ep) (sealedRoot_epochStep 30) n δ Δ (Nat.le_refl 1) (Nat.le_succ 1) h),
    sealTree_coarsened_closing simX240 (fun y h => subStep240 (fun _ => y) h ())
      (fun _ _ _ _ st => st) (fun _ _ _ ep => ep) (fun _ q h ep => halfStep_le 240 q (h ()) ep)
      (sealedRootSim 30) hT sealedRootStep sealedRoot_det (fun _ _ _ ep => ep) (fun _ _ _ ep => ep)
      (sealedRoot_epochStep 30) n 0 78 78 (Nat.le_refl 78) ⟨⟨trivial, Nat.le_refl 78⟩, trivial⟩
      at78⟩

/-- At threshold `11` and outer radius `ρ`, the sealed pair tree’s absorption premise unfolds
to the outer, cluster, hidden and part gain bounds with their shared slack. -/
private theorem sealedPair_tree_premise_form (ρ : Nat) :
    (let premise {g inner} (_ : SealTree 1 stride_id_le_one (sealedRootSim 2) g inner) :=
       CoreHelpers.natMax (simX240.gain 11 ((sealedRootSim 2).drawMod ρ)) (g 11 ρ) +
         CoreHelpers.natMax simX240.ε (sealedRootSim 2).ε ≤ 11
     premise (.pair
       (.seal (tolOuter := (hiddenContract 2).tol) cluster_obs_split
         (fun _ _ _ _ _ _ => ⟨trivial, trivial⟩) simX240
         (.leaf (stride_le := stride_id_le_one) (clusterSim 2)) clusterKeepMod clusterKeepMod_mono
         (clusterKeep_lip 2))
       (.leaf (stride_le := stride_id_le_one) (partSim 10 false (99, false) (by decide))))) ↔
      CoreHelpers.natMax
          (simX240.gain 11 (clusterKeepMod ρ + (partSim 10 false (99, false) (by decide)).drawMod ρ))
          (CoreHelpers.natMax
            (CoreHelpers.natMax ((clusterSim 2).gain 11 ρ)
              (simX240.gain 11 ((clusterSim 2).drawMod ρ)))
            ((partSim 10 false (99, false) (by decide)).gain 11 ρ)) +
        CoreHelpers.natMax simX240.ε
          (CoreHelpers.natMax (CoreHelpers.natMax (clusterSim 2).ε simX240.ε)
            (partSim 10 false (99, false) (by decide)).ε) ≤ 11 :=
  Iff.rfl

/-- At every block length the closing of `simX240Path n` with `sealedRootPath 2 n` absorbs at
`11` for drift at most `8` and fails to absorb there at drift `9`. Its tree absorption premise at
`11` fails for every outer radius at least `13`. -/
theorem sealed_pair_drift_closing (n : Nat) :
    (∀ δ : Nat, δ ≤ 8 →
      closePathBlockGain (simX240Path n) (sealedRootPath 2 n) δ (n + 1) 11 +
        CoreHelpers.natMax simX240.ε (sealedRootSim 2).ε ≤ 11) ∧
    ¬ (closePathBlockGain (simX240Path n) (sealedRootPath 2 n) 9 (n + 1) 11 +
        CoreHelpers.natMax simX240.ε (sealedRootSim 2).ε ≤ 11) ∧
    ∀ ρ : Nat, 13 ≤ ρ →
      ¬ (CoreHelpers.natMax
          (simX240.gain 11 (clusterKeepMod ρ + (partSim 10 false (99, false) (by decide)).drawMod ρ))
          (CoreHelpers.natMax
            (CoreHelpers.natMax ((clusterSim 2).gain 11 ρ)
              (simX240.gain 11 ((clusterSim 2).drawMod ρ)))
            ((partSim 10 false (99, false) (by decide)).gain 11 ρ)) +
        CoreHelpers.natMax simX240.ε
          (CoreHelpers.natMax (CoreHelpers.natMax (clusterSim 2).ε simX240.ε)
            (partSim 10 false (99, false) (by decide)).ε) ≤ 11) := by
  let root := sealedRootSim 2
  let iffAt := fun δ =>
    coarsened_closing_absorb_iff_drift simX240 (fun y h => subStep240 (fun _ => y) h ())
      simX240Held.det simX240Held.epochQX_free simX240Held.epochQ_step
      (sealedRootSim 2) sealedRootStep sealedRoot_det (fun _ _ _ ep => ep)
      (sealedRootHeld 2).epochQ_free (sealedRoot_epochStep 2) n δ 11 (Nat.le_refl 1) (Nat.le_succ 1)
  constructor
  · intro δ hδ
    apply (iffAt δ).mpr
    have hρ := Nat.add_le_add_left hδ 11
    exact Nat.le_trans (Nat.add_le_add_right
      (natMax_le_natMax (simX240.gain_mono (Nat.le_refl 11) (root.drawMod_mono hρ))
        (root.gain_mono (Nat.le_refl 11) hρ)) (CoreHelpers.natMax simX240.ε root.ε))
      (by decide)
  constructor
  · intro h
    exact (by decide : ¬ (CoreHelpers.natMax (simX240.gain 11 (root.drawMod (11 + 9)))
      (root.gain 11 (11 + 9)) + CoreHelpers.natMax simX240.ε root.ε ≤ 11)) ((iffAt 9).mp h)
  · intro ρ hρ h
    have hTree := (sealedPair_tree_premise_form ρ).mpr h
    have hHidden : simX240.gain 11 ((clusterSim 2).drawMod ρ) + 1 ≤ 11 :=
      Nat.le_trans (Nat.add_le_add_right
        (Nat.le_trans (CoreHelpers.le_natMax_right _ _)
          (Nat.le_trans (CoreHelpers.le_natMax_left _ _) (CoreHelpers.le_natMax_right _ _))) 1)
        hTree
    exact (by decide : ¬ (simX240.gain 11 ((clusterSim 2).drawMod 13) + 1 ≤ 11))
      (Nat.le_trans (Nat.add_le_add_right
        (simX240.gain_mono (Nat.le_refl 11) ((clusterSim 2).drawMod_mono hρ)) 1) hHidden)

end SealedStrideWitness

namespace NestedStrideWitness

open CoupledSmallGainWitness ThreePartWitness NestedCellsWitness SealedStrideWitness StrideTwoWitness

/-- The leaf reads its parent value. At successor depth the sealed inner nest steps beside the next
cell. -/
def nestStep (m : Nat) {F : Type} (QYF : Type) (parQ : QYF → Nat) :
    NestQ m → QYF × Nat → NestQ m :=
  match m with
  | 0 => fun (u : Nat) qYH => (u + CoreHelpers.natMin 240 (parQ qYH.1)) / 3
  | m + 1 =>
    pairPortStep
      (sealedStep (nestStep m (F := Sum F Unit) (QYF × Nat) Prod.snd)
        (fun (y : Nat) (h : Unit → Nat) => subStep240 (fun _ => y) h ())
        (nestDrawQ m (F := Sum F Unit) nestInnerPar))
      (fun (u : Nat) (qYH : QYF × Nat) => (u + CoreHelpers.natMin 240 (parQ qYH.1)) / 3)

/-- Each nested cell meets the held-step block for the step that reads its parent value. -/
theorem nestCellHeld (a leaf : Bool) {F : Type} (parF : F) (isPar : F → Bool) (O : NestOuter F parF) :
    (nestCellSim a leaf parF isPar O).HeldStep
      (fun (u : Nat) (qYH : O.QYF × Nat) => (u + CoreHelpers.natMin 240 (O.parQ qYH.1)) / 3) :=
  ⟨fun _ _ _ _ st => st, fun _ _ _ ep => ep, fun _ q qYH ep => partPath_le_121 (O.parQ qYH.1) q ep⟩

/-- For either leak setting, at every depth the nest meets the held-step block for its recursively
defined step. -/
theorem nestHeld (a : Bool) (m : Nat) :
    ∀ {F : Type} (parF : F) (isPar : F → Bool) (O : NestOuter F parF),
      (nestSim a m parF isPar O).HeldStep (nestStep m (F := F) O.QYF O.parQ) := by
  induction m with
  | zero => exact fun parF isPar O => nestCellHeld a true parF isPar O
  | succ m ih =>
    intro F parF isPar O
    exact OpenSubLaxSim.HeldStep.compose
      (OpenSubLaxSim.HeldStep.hideWith
        (tolOuter := fun oa d => ∀ xh b,
          (nestContract a m (F := Sum F Unit) nestInnerPar).tol (nestWire m oa.1 xh, b) d)
        (nestObs_split m (Sum.inr ())) (fun _ _ _ _ _ h => h _ _) 1 stride_id_le_one simX240
        (nestSim a m (Sum.inr ()) nestInnerPar O.inner) (nestKeepMod a m) (nestKeepMod_mono a m)
        (fun _ s q r k _ hd => nestKeep_lip_mod a m nestInnerPar s q r k hd)
        (nestHideMod a m) (nestHideMod_mono a m)
        (fun _ s q r j _ hd => nestHide_lip a m nestInnerPar s q r j hd)
        (ih (Sum.inr ()) nestInnerPar O.inner) simX240Held)
      (nestCellHeld a false parF isPar O)

/-- One top-level step pairs the sealed nest with the outer part. -/
def nestTopStep (d : Nat) : (NestQ d × Nat) × Nat → Nat → (NestQ d × Nat) × Nat :=
  pairPortStep
    (sealedStep (nestStep d (F := Unit) Nat id) (fun (y : Nat) (h : Unit → Nat) => subStep240 (fun _ => y) h ())
      (nestDrawQ d (F := Unit) (fun _ => true)))
    (fun (q qY : Nat) => partPath qY q)

/-- The nest sealed beside the outer part meets the held-step block for `nestTopStep` at every
depth. -/
theorem nestTopHeld (a : Bool) (d : Nat) : (nestTopSim a d).HeldStep (nestTopStep d) :=
  OpenSubLaxSim.HeldStep.compose
    (OpenSubLaxSim.HeldStep.hideWith
      (tolOuter := fun oa dist => ∀ xh b,
        (nestContract a d (F := Unit) (fun _ => true)).tol (nestWire d oa.1 xh, b) dist)
      (nestObs_split d ()) (fun _ _ _ _ _ h => h _ _) 1 stride_id_le_one simX240
      (nestSim a d () (fun _ => true) nestTopOuter) (nestKeepMod a d) (nestKeepMod_mono a d)
      (fun _ s q r k _ hd => nestKeep_lip_mod a d (fun _ => true) s q r k hd)
      (nestHideMod a d) (nestHideMod_mono a d)
      (fun _ s q r j _ hd => nestHide_lip a d (fun _ => true) s q r j hd)
      (nestHeld a d () (fun _ => true) nestTopOuter) simX240Held)
    (partHeld 3 false (100, false) (by decide))

/-- The top simulation at depth `d` read in blocks of `n + 1` with the outer substrate's time-free
epochs. -/
def nestTopPath (a : Bool) (d n : Nat) :=
  (nestTopHeld a d).coarsenPath (fun _ _ _ ep => ep) (fun _ _ _ ep => ep) n

/-- At every depth and block length, the nest without leaks absorbs at `20` with in-block radius
`20` at drift zero. -/
theorem nest_coarse_closing (d n : Nat) :
    closePathBlockGain (simX240Path n) (nestTopPath false d n) 0 (n + 1) 20 +
        CoreHelpers.natMax simX240.ε (nestTopSim false d).ε ≤ 20 ∧
      Viability.iterMap (closePathStepGain (simX240Path n) (nestTopPath false d n) 0) n 20 = 20 :=
  sealTree_coarsened_closing simX240 (fun y h => subStep240 (fun _ => y) h ())
    simX240Held.det simX240Held.epochQX_free simX240Held.epochQ_step
    (nestTopSim false d) (nestTopTree false d) (nestTopStep d) (nestTopHeld false d).det
    (fun _ _ _ ep => ep) (nestTopHeld false d).epochQ_free (nestTopHeld false d).epochQ_step
    n 0 20 20 (Nat.le_refl 20)
    ⟨⟨nestInner_of_le false d () nestTopOuter (Nat.le_refl 20), Nat.le_refl 20⟩, trivial⟩
    (nest_absorb d)

/-- At every block length and drift the five-cell leaking nest fails to absorb at every radius at
most `51`. -/
theorem leak_coarse_absorb_fails (n : Nat) :
    ∀ δ Δ : Nat, Δ ≤ 51 →
      ¬ (closePathBlockGain (simX240Path n) (nestTopPath true 4 n) δ (n + 1) Δ +
        CoreHelpers.natMax simX240.ε (nestTopSim true 4).ε ≤ Δ) := by
  intro δ Δ hΔ h
  exact leak_absorb_fails Δ Δ ((nestTopSim true 4).gain Δ Δ) hΔ
    (coarsened_closed_absorb_unit simX240 (fun y h => subStep240 (fun _ => y) h ())
      simX240Held.det simX240Held.epochQX_free simX240Held.epochQ_step
      (nestTopSim true 4) (nestTopStep 4) (nestTopHeld true 4).det (fun _ _ _ ep => ep)
      (nestTopHeld true 4).epochQ_free (nestTopHeld true 4).epochQ_step
      n δ Δ (Nat.le_refl 1) (Nat.le_succ 1) h)

end NestedStrideWitness

namespace SealedStrideWitness

open CoupledSmallGainWitness ThreePartWitness SealedPairWitness HiddenDrawWitness

/-- The sealed cluster with environment draw bounded by `12` on the hidden site, paired with the
outer part. -/
def envRootSim := (envSealSim 12).compose (partSim 10 false (99, false) (by decide))

/-- The pair with environment draw bounded by `12` on the hidden site meets the held-step block
for `sealedRootStep`. -/
theorem envRootHeld : envRootSim.HeldStep sealedRootStep :=
  OpenSubLaxSim.HeldStep.compose
    (OpenSubLaxSim.HeldStep.hideEnv (tolOuter := (envHiddenContract 12).tol) cluster_obs_split
      (fun _ _ _ _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ _ => trivial) 1 stride_id_le_one
      (drawnSimH 12) (clusterSim 2) clusterKeepMod clusterKeepMod_mono (clusterKeep_lip 2)
      (clusterSim 2).drawMod (clusterSim 2).drawMod_mono
      (fun t s q r j ep hd => (clusterSim 2).draw_lip t s q r (Sum.inr j) ep hd)
      (OpenSubLaxSim.HeldStep.compose (cellHeld true true 3 2 (92, false) (by decide))
        (cellHeld false false 4 0 (99, false) (by decide))) (simX240Held.drawShift 12 (envHideAt_le 12)))
    (partHeld 10 false (99, false) (by decide))

/-- The pair with environment draw bounded by `12` on the hidden site read in blocks of `n + 1`. -/
def envRootPath (n : Nat) :=
  envRootHeld.coarsenPath (fun _ _ _ ep => ep) (fun _ _ _ ep => ep) n

/-- At every block length the pair with environment draw bounded by `12` on the hidden site absorbs
at `39` with radius `39` at drift zero. Absorption fails at every radius at most `38` for every
drift. -/
theorem env_pair_coarse_closing (n : Nat) :
    (closePathBlockGain (simX240Path n) (envRootPath n) 0 (n + 1) 39 +
        CoreHelpers.natMax simX240.ε envRootSim.ε ≤ 39 ∧
      Viability.iterMap (closePathStepGain (simX240Path n) (envRootPath n) 0) n 39 = 39) ∧
    ∀ δ Δ : Nat, Δ ≤ 38 →
      ¬ (closePathBlockGain (simX240Path n) (envRootPath n) δ (n + 1) Δ +
        CoreHelpers.natMax simX240.ε envRootSim.ε ≤ Δ) := by
  have hT : SealTree 1 stride_id_le_one envRootSim _ _ :=
    .pair
      (.sealEnv (tolOuter := (envHiddenContract 12).tol) cluster_obs_split
        (fun _ _ _ _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ _ => trivial) (drawnSimH 12)
        (.leaf (stride_le := stride_id_le_one) (clusterSim 2)) clusterKeepMod clusterKeepMod_mono
        (clusterKeep_lip 2) (clusterSim 2).drawMod (clusterSim 2).drawMod_mono
        (fun t s q r j ep hd => (clusterSim 2).draw_lip t s q r (Sum.inr j) ep hd))
      (.leaf (stride_le := stride_id_le_one) (partSim 10 false (99, false) (by decide)))
  exact ⟨sealTree_coarsened_closing simX240 (fun y h => subStep240 (fun _ => y) h ())
      simX240Held.det simX240Held.epochQX_free simX240Held.epochQ_step
      envRootSim hT sealedRootStep envRootHeld.det (fun _ _ _ ep => ep)
      envRootHeld.epochQ_free envRootHeld.epochQ_step n 0 39 39 (Nat.le_refl 39)
      ⟨⟨trivial, Nat.le_refl 39⟩, trivial⟩ env_pair_absorb,
    fun δ Δ hΔ h => env_pair_absorb_fails Δ Δ (Nat.le_refl Δ) hΔ
      (sealTree_coarsened_absorb_unit simX240 (fun y h => subStep240 (fun _ => y) h ())
        simX240Held.det simX240Held.epochQX_free simX240Held.epochQ_step
        envRootSim hT sealedRootStep envRootHeld.det (fun _ _ _ ep => ep)
        envRootHeld.epochQ_free envRootHeld.epochQ_step n δ Δ (Nat.le_refl 1) (Nat.le_succ 1) h)⟩

end SealedStrideWitness

end Becoming.PolyComposition
