import Becoming.OpenLaxComposition

/-!
# Sealed lax composition: a cluster with its own hidden substrate as one open component

`Becoming.PolyComposition` closes one open component over a substrate (`closed_laxSim`,
`closed_lax_kernel_with`) and makes the product of two open lax simulations over one substrate one
component (`OpenSubLaxSim.compose`); `Becoming.OpenLaxComposition` folds that product over N
parts. This module adds depth: a component `C` over `Sum ExtKeep ExtHide` whose slice `ExtHide`
is a hidden substrate sealed inside it by `OpenComposition.OpenComponent.hide` is again an open
component of the outer substrate over `ExtKeep`, with an open lax simulation whose slack is an
explicit function of the inner data.

* **A world draw on a substrate:** `drawn_trace_undrawn` and `SubstrateLaxSim.drawShift`: a lax
  simulation of the undrawn substrate and a world draw at most `E` give a lax simulation of the
  drawn substrate whose gain and one-step excursion take the draw radius shifted by `E`
  (`SubstrateLaxSim.drawShift_gain_β`, by `rfl`). It is generic in the sites, so it serves hidden
  sites and also kept (outer) sites of every existing closing.
* **Split data:** `splitProj`, `splitEpoch`, `splitEpochQ` (the inner simulation reads the kept and
  the hidden half of its boundary separately) and `sealedMacroProcess` (the inner macro process
  stepped with the hidden substrate's macro process through the macro draw on `Sum.inr`).
* **One step and its trace:** `hideOneStepGain` with `hideOneStepGain_mono` and
  `le_hideOneStepGain` (for a hidden substrate with any environment), `hide_port_step_split`, and
  `hide_excursion_bound`: a trace of the sealed component `OpenComponent.hideEnv` splits into a
  trace of `C` and a trace of the hidden substrate, whose environment is the disturbance, of the
  same length, with the distance to the block-start macro state after `n` steps at most the `n`-th
  iterate of `hideOneStepGainWith` at the hidden-site modulus. These two lemmas and `hide_gain_le` are stated for `hideEnv`; they
  replace the earlier statements over `hide`, which are not kept as cases.
* **The sealed simulation:** `OpenSubLaxSim.hideEnv`, an open lax simulation of
  `OpenComponent.hideEnv C G_hide wireObs envHide` onto `sealedMacroProcess RC RH drawQC` relative
  to the outer substrate, from an open lax simulation `simC` of `C` and a substrate simulation
  `simH` of the hidden substrate with the world's draw `envHide`, given that every tolerated
  disturbance is admitted on the hidden substrate (`tol_admH`). The world reaches a hidden site
  only through the disturbance. `OpenSubLaxSim.hide` (no world draw) is `hideEnv` at
  `simH.drawShift 0`, by its proof term. One sampling schedule `σ` serves every level; the kept
  half of the inner epoch is existential in time. The hidden substrate is charged a supplied
  modulus `drawModHide` of the cluster's draws on the hidden sites (`draw_lip_hide`):
  `hideOneStepGainWith`, with `hideOneStepGain` its case at the whole draw modulus `simC.drawMod`.
  `OpenSubLaxSim.hideWith` is `hideEnv` at no world draw with that modulus, and `OpenSubLaxSim.hide`
  is `hideWith` at `simC.drawMod`, by its proof term.
* **The per-level bound:** `hide_gain_le` bounds the sealed simulation's gain in the inner moduli.
* **Every depth:** `SealTree` records an open lax simulation built from leaves by
  `OpenSubLaxSim.compose` (`pair`) and `OpenSubLaxSim.hideEnv` (`sealEnv`) together with the gain
  bound and the inner excursion conditions it computes; the theorem `SealTree.seal`, with the
  earlier constructor's signature, is `SealTree.sealWith` at the whole draw modulus, and
  `sealWith` is `sealEnv` at no world draw, by their proof terms, so every earlier tree and the
  depth-2 theorems are its case; `SealTree.gain_le` (by induction over the tree,
  its sealing step `hide_gain_le`), `sealTree_closed_absorb` and `sealTree_closed_lax_kernel`
  (closing through `closed_lax_kernel_with`) cover every finite tree of products and sealings. The
  kept draw modulus of each sealing is an input of the tree; gains and `ε` combine by max; draw
  moduli add only within one level.
* **Depth 2:** `hide_closed_absorb` and `hide_closed_lax_kernel` compose the sealed cluster with
  any open lax simulation `simD` over the outer substrate and close it under one absorption
  condition and two excursion bounds, giving a floor kernel on the outer and the hidden levels
  together. They are the case of `sealTree_closed_absorb` and `sealTree_closed_lax_kernel` at the
  tree `pair (seal (leaf simC)) (leaf simD)`, by their proof terms.
* **Witness `SealedPairWitness`:** two cells sealed with a hidden substrate of range 240, beside
  one part of `ThreePartWitness` over an outer substrate of range 240: the depth-2 kernel keeps the
  outer level at or above 189 and the hidden level at or above 174 under every disturbance
  (`sealed_pair_lax_kernel`), the hidden level moves (`hidden_site_moves`), and with the hidden
  phase weight raised from 2 to 30 the absorption fails at every radius `Δ ≤ 17`
  (`heavy_phase_absorb_fails`) while the hidden level falls to 167 with the outer level at 201
  (`heavy_phase_leaves`).
* **Witness `HiddenDrawWitness`:** the same pair with the world drawing `12` on the hidden site
  whenever it sets cell `A`'s disturbance, hidden simulation `simX240.drawShift 12`, the macro and
  `sealedPairCert` unchanged: `sealTree_closed_lax_kernel` at `Δ = ρ = 39` keeps the outer level at
  or above 161 and the hidden level at or above 146 (`env_pair_lax_kernel`); the condition fails at
  every `Δ ≤ 38` (`env_pair_absorb_fails`); after four steps the hidden level is 173 with the outer
  level at 201 (`env_hidden_leaves`), so the zero-draw floor 174 is not a kernel
  (`env_breaks_zero_floor`).
* **Witness `NestedCellsWitness`:** `n + 1` cells in a chain, each reading its parent's level and
  drawing on its parent's site and its own, each own site sealed one level up with a hidden
  substrate of range 240, the top cell's parent the outer site, beside one part of
  `ThreePartWitness` over an outer substrate of range 240. Each sealing charges its hidden
  substrate the nest's draw on the sealed site only (`nestHideMod`, `nestHide_lip`, through
  `SealTree.sealWith`). For every depth `n`, one application of `sealTree_closed_lax_kernel` at
  `Δ = ρ = 20`, with the tree `nestTopTree` and one certificate `nestCert n`, keeps the outer level
  and every sealed level at or above 181 under every disturbance (`nest_lax_kernel`). Charged the
  whole draw modulus, as `SealTree.seal` charges it, the top hidden term fails at every `Δ ≤ 38`
  from 2 cells (`whole_hidden_absorb_fails`). With every cell drawing a constant 10 on every kept
  site, which the macro omits, the absorption condition fails at 5 cells for every `Δ ≤ 51`
  (`leak_absorb_fails`) and the outer level falls to 160 (`leak_leaves`).

Every instance has block stride `1`, so the excursion iterates are proved and not exercised by an
instance: at stride `1` both excursion bounds reduce to `Δ ≤ ρ`; the per-seal excursion's `+ E`
and `tol_admH` (every instance admits every disturbance) are likewise proved, not exercised. One
sampling schedule `σ` serves every level. `hideContract`, whose invariant carries a hidden floor,
is not widened to world draws. The depth-2 theorems are the case of the theorems over trees at
`pair (seal (leaf simC)) (leaf simD)`, by their proof terms.

All declarations have empty axiom reports except the generated `NestOuter.mk.injEq`, which
depends on `propext`, as the core's audit of generated `.injEq` constants admits.
-/

namespace Becoming.PolyComposition

open Generative
open CoreHelpers (div_mono_nat)

/-! ## A world draw on a substrate, charged to its draw radius -/

/-- **A drawn trace is an undrawn trace with shifted draws** (`drawn_trace_undrawn`): a trace of
the substrate `G` whose world draw `envDraw e` is at most `E` on every admitted environment
(`env_le`), with every letter's draw within `rH` of `hQ`, is a trace of the same length of the
undrawn substrate (environment `Unit`, draw `0`, every environment admitted) from the same start
to the same end, with every letter's draw within `rH + E` of `hQ`. (The proof builds each such
letter as the drawn letter's draw plus the world draw; the statement does not say so.) -/
theorem drawn_trace_undrawn {Ext Env : Type} {G : Ext → (Ext → Nat) → Nat}
    {envDraw : Env → Ext → Nat} {jointAdm : Env → Prop} {E : Nat}
    (env_le : ∀ e, jointAdm e → ∀ j, envDraw e j ≤ E) {hQ : Ext → Nat} {rH : Nat} :
    ∀ {x x' : Ext → Nat} {w : List ((Ext → Nat) × Env)},
      (∀ a, a ∈ w → ∀ j, distNat (a.1 j) (hQ j) ≤ rH) →
      Trace (SubstratePortProcess G envDraw jointAdm) x w x' →
      ∃ w₀ : List ((Ext → Nat) × Unit), w₀.length = w.length ∧
        (∀ b, b ∈ w₀ → ∀ j, distNat (b.1 j) (hQ j) ≤ rH + E) ∧
        Trace (SubstratePortProcess G (fun (_ : Unit) (_ : Ext) => 0) (fun (_ : Unit) => True))
          x w₀ x' := by
  intro x x' w hw tr
  induction tr with
  | nil s =>
    exact ⟨[], rfl, fun b hb => False.elim (ListTests.not_mem_nil hb), .nil s⟩
  | @cons s m t a as hstep _ ih =>
    obtain ⟨w₀, l₀, hw₀, tr₀⟩ := ih (fun b hb => hw b (ListTests.mem_cons_iff.mpr (Or.inr hb)))
    have hHead := hw a (ListTests.mem_cons_iff.mpr (Or.inl rfl))
    have hWorld : ∀ j, distNat (envDraw a.2 j) 0 ≤ E := fun j =>
      Nat.le_trans
        (Nat.le_of_eq (show envDraw a.2 j - 0 + (0 - envDraw a.2 j) = envDraw a.2 j from
          congrArg (envDraw a.2 j - 0 + ·) (sub_eq_zero_of_le (Nat.zero_le (envDraw a.2 j)))))
        (env_le a.2 hstep.1 j)
    refine ⟨(fun j => a.1 j + envDraw a.2 j, ()) :: w₀, congrArg Nat.succ l₀, ?_,
      .cons ⟨trivial, hstep.2⟩ tr₀⟩
    intro b hb j
    cases ListTests.mem_cons_iff.mp hb with
    | inl hHd =>
      rw [hHd]
      exact Nat.le_trans (distNat_add_le (a.1 j) (hQ j) (envDraw a.2 j) 0)
        (Nat.add_le_add (hHead j) (hWorld j))
    | inr hTl => exact hw₀ b hTl j

/-- **A world draw bounded by `E` shifts the hidden draw radius by `E`**
(`SubstrateLaxSim.drawShift`): a lax simulation `sim` of the undrawn substrate `G` (environment
`Unit`, draw `0`) and a world draw `envDraw` at most `E` on every admitted environment (`env_le`)
give a lax simulation of the drawn substrate onto the same macro process `RX`, with the same
epochs, `ε` and `η`, gain `sim.gain rX (rH + E)` and one-step excursion `sim.β rX (rH + E)`. A
drawn step at `(h, e)` is the undrawn step at `h + envDraw e` (`drawn_trace_undrawn` for blocks),
which is within `rH + E` of the macro draw. The whole of `E` is charged as tracking error in every
block; the macro does not see the draw. `drawShift` is generic in the site type, so it also gives
bounded world draws on kept (outer) sites for every existing closing that takes a substrate
simulation of the undrawn outer substrate. Contrast, from computation outside Lean on the pair of
`HiddenDrawWitness` with the world's hidden draw `E` in place of `12`: the certificate grows with
`E` and is vacuous at `E = 240` (least closing `Δ = 587`), while the hidden substrate `G240` itself
keeps `120`; `drawShift` cannot see that floor. -/
def SubstrateLaxSim.drawShift {Ext Env QX BX : Type}
    {G : Ext → (Ext → Nat) → Nat} {RX : Process QX ((Ext → Nat) × BX)}
    {πX : (Ext → Nat) → QX} {σ : Nat → Nat} {MX : SlackDist QX}
    (sim : SubstrateLaxSim G (fun (_ : Unit) (_ : Ext) => 0) (fun (_ : Unit) => True) RX πX σ MX)
    {envDraw : Env → Ext → Nat} {jointAdm : Env → Prop} (E : Nat)
    (env_le : ∀ e, jointAdm e → ∀ j, envDraw e j ≤ E) :
    SubstrateLaxSim G envDraw jointAdm RX πX σ MX where
  EpochX := sim.EpochX
  EpochQX := sim.EpochQX
  epoch_step t x a x' ep hstep :=
    sim.epoch_step t x (fun j => a.1 j + envDraw a.2 j, ()) x' ep ⟨trivial, hstep.2⟩
  epoch_proj := sim.epoch_proj
  gain rX rH := sim.gain rX (rH + E)
  gain_mono hX hH := sim.gain_mono hX (Nat.add_le_add_right hH E)
  ε := sim.ε
  β rX rH := sim.β rX (rH + E)
  β_mono hX hH := sim.β_mono hX (Nat.add_le_add_right hH E)
  β_ge_left rX rH := sim.β_ge_left rX (rH + E)
  η := sim.η
  sim_block k x qX hQ rX rH wX x' ep epQ dX hw hlen tr := by
    obtain ⟨w₀, l₀, hw₀, tr₀⟩ := drawn_trace_undrawn env_le hw tr
    exact sim.sim_block k x qX hQ rX (rH + E) w₀ x' ep epQ dX hw₀ (l₀.trans hlen) tr₀
  step_excursion k x qX hQ rX rH t h env x' ep epQ dX hh hstep :=
    sim.step_excursion k x qX hQ rX (rH + E) t (fun j => h j + envDraw env j) () x' ep epQ dX
      (fun j => Nat.le_trans (distNat_add_le (h j) (hQ j) (envDraw env j) 0)
        (Nat.add_le_add (hh j)
          (Nat.le_trans
            (Nat.le_of_eq (show envDraw env j - 0 + (0 - envDraw env j) = envDraw env j from
              congrArg (envDraw env j - 0 + ·) (sub_eq_zero_of_le (Nat.zero_le (envDraw env j)))))
            (env_le env hstep.1 j))))
      ⟨trivial, hstep.2⟩

/-- The gain and the one-step excursion of `drawShift` are the undrawn simulation's at the hidden
radius shifted by `E`, by `rfl`. In `SealTree.sealEnv` with `simH := simH₀.drawShift E env_le`,
the sealing's gain term `simH.gain Δ (drawModHide ρ)` is `simH₀.gain Δ (drawModHide ρ + E)`, and
the hidden term of `hideOneStepGainWith` is `simH₀.β r (drawModHide r + E) + simH₀.η`. -/
theorem SubstrateLaxSim.drawShift_gain_β {Ext Env QX BX : Type} {G : Ext → (Ext → Nat) → Nat}
    {RX : Process QX ((Ext → Nat) × BX)} {πX : (Ext → Nat) → QX} {σ : Nat → Nat}
    {MX : SlackDist QX}
    (sim : SubstrateLaxSim G (fun (_ : Unit) (_ : Ext) => 0) (fun (_ : Unit) => True) RX πX σ MX)
    {envDraw : Env → Ext → Nat} {jointAdm : Env → Prop} (E : Nat)
    (env_le : ∀ e, jointAdm e → ∀ j, envDraw e j ≤ E) (rX rH : Nat) :
    (sim.drawShift E env_le).gain rX rH = sim.gain rX (rH + E) ∧
      (sim.drawShift E env_le).β rX rH = sim.β rX (rH + E) :=
  ⟨rfl, rfl⟩

/-! ## Split data -/

/-- Macro projection of a boundary over `Sum ExtKeep ExtHide`: the kept half through `πY`, the
hidden half through `πH`. -/
def splitProj {ExtKeep ExtHide QY QH : Type}
    (πY : (ExtKeep → Nat) → QY) (πH : (ExtHide → Nat) → QH) :
    (Sum ExtKeep ExtHide → Nat) → QY × QH :=
  fun x => (πY (fun k => x (Sum.inl k)), πH (fun k => x (Sum.inr k)))

/-- Epoch of a boundary over `Sum ExtKeep ExtHide`: the kept half in `EpochY` at some time, the
hidden half in `EpochH` at time `t`. -/
def splitEpoch {ExtKeep ExtHide : Type}
    (EpochY : Nat → (ExtKeep → Nat) → Prop) (EpochH : Nat → (ExtHide → Nat) → Prop) :
    Nat → (Sum ExtKeep ExtHide → Nat) → Prop :=
  fun t x => (∃ t', EpochY t' (fun k => x (Sum.inl k))) ∧ EpochH t (fun k => x (Sum.inr k))

/-- Macro epoch of a pair `(qY, qH)`: both halves at block `k`. -/
def splitEpochQ {QY QH : Type} (EpochQY : Nat → QY → Prop) (EpochQH : Nat → QH → Prop) :
    Nat → QY × QH → Prop :=
  fun k q => EpochQY k q.1 ∧ EpochQH k q.2

/-- Macro process of a sealed cluster: the cluster's macro process `RC` reads the outer macro
value with the hidden macro value `q.2`, and the hidden macro process `RH` is drawn by the
cluster's macro draw on `Sum.inr`. -/
def sealedMacroProcess {ExtKeep ExtHide QC QY QH BC BH : Type}
    (RC : Process QC ((QY × QH) × BC)) (RH : Process QH ((ExtHide → Nat) × BH))
    (drawQC : QC → Sum ExtKeep ExtHide → Nat) : Process (QC × QH) (QY × (BC × BH)) where
  step q a q' :=
    RC.step q.1 ((a.1, q.2), a.2.1) q'.1 ∧
    RH.step q.2 (fun k => drawQC q.1 (Sum.inr k), a.2.2) q'.2

/-- Two pairs of bounds give a bound of their maxima. -/
theorem natMax_le_natMax {a b c d : Nat} (hac : a ≤ c) (hbd : b ≤ d) :
    CoreHelpers.natMax a b ≤ CoreHelpers.natMax c d :=
  CoreHelpers.natMax_le (Nat.le_trans hac (CoreHelpers.le_natMax_left c d))
    (Nat.le_trans hbd (CoreHelpers.le_natMax_right c d))

/-! ## One step of the sealed component -/

/-- One micro-step excursion of a sealed cluster, with the outer boundary within `rY` and the
cluster and hidden levels within `r` of the block-start macro state: the max of the cluster's
excursion at outer radius `max rY r` and the hidden substrate's excursion at the cluster's draw
modulus. The hidden substrate's environment `HEnv` is any type: `Unit` with no world draw, or the
disturbance with a world draw (`OpenSubLaxSim.hideEnv`). -/
def hideOneStepGainWith
    {S Obs Dist Int ExtKeep ExtHide QC BC QY QH BH : Type}
    {C : OpenComposition.OpenComponent S Obs Dist Int (Sum ExtKeep ExtHide)}
    {tolC : Obs × Bool → Dist → Prop} {obsC : (Sum ExtKeep ExtHide → Nat) → Obs}
    {G_hide : ExtHide → (ExtHide → Nat) → Nat}
    {HEnv : Type} {envHide : HEnv → ExtHide → Nat} {admH : HEnv → Prop}
    {σ : Nat → Nat} {RC : Process QC ((QY × QH) × BC)} {πC : S → QC}
    {drawQC : QC → Sum ExtKeep ExtHide → Nat} {MC : SlackDist QC} {MY : SlackDist QY}
    {MH : SlackDist QH} {πY : (ExtKeep → Nat) → QY} {πH : (ExtHide → Nat) → QH}
    {EpochY : Nat → (ExtKeep → Nat) → Prop} {EpochQY : Nat → QY → Prop}
    {RH : Process QH ((ExtHide → Nat) × BH)}
    (simH : SubstrateLaxSim G_hide envHide admH RH πH σ MH)
    (simC : OpenSubLaxSim C tolC obsC RC πC drawQC σ MC (OpenComposition.SlackDist.max MY MH)
      (splitProj πY πH) (splitEpoch EpochY simH.EpochX) (splitEpochQ EpochQY simH.EpochQX))
    (drawModHide : Nat → Nat) (rY r : Nat) : Nat :=
  CoreHelpers.natMax (simC.β r (CoreHelpers.natMax rY r) + simC.η)
    (simH.β r (drawModHide r) + simH.η)

/-- The one-step excursion with the hidden substrate charged the cluster's whole draw modulus
`simC.drawMod`: `hideOneStepGainWith` at `simC.drawMod`. -/
def hideOneStepGain
    {S Obs Dist Int ExtKeep ExtHide QC BC QY QH BH : Type}
    {C : OpenComposition.OpenComponent S Obs Dist Int (Sum ExtKeep ExtHide)}
    {tolC : Obs × Bool → Dist → Prop} {obsC : (Sum ExtKeep ExtHide → Nat) → Obs}
    {G_hide : ExtHide → (ExtHide → Nat) → Nat}
    {HEnv : Type} {envHide : HEnv → ExtHide → Nat} {admH : HEnv → Prop}
    {σ : Nat → Nat} {RC : Process QC ((QY × QH) × BC)} {πC : S → QC}
    {drawQC : QC → Sum ExtKeep ExtHide → Nat} {MC : SlackDist QC} {MY : SlackDist QY}
    {MH : SlackDist QH} {πY : (ExtKeep → Nat) → QY} {πH : (ExtHide → Nat) → QH}
    {EpochY : Nat → (ExtKeep → Nat) → Prop} {EpochQY : Nat → QY → Prop}
    {RH : Process QH ((ExtHide → Nat) × BH)}
    (simH : SubstrateLaxSim G_hide envHide admH RH πH σ MH)
    (simC : OpenSubLaxSim C tolC obsC RC πC drawQC σ MC (OpenComposition.SlackDist.max MY MH)
      (splitProj πY πH) (splitEpoch EpochY simH.EpochX) (splitEpochQ EpochQY simH.EpochQX))
    (rY r : Nat) : Nat :=
  hideOneStepGainWith simH simC simC.drawMod rY r

theorem hideOneStepGainWith_mono
    {S Obs Dist Int ExtKeep ExtHide QC BC QY QH BH : Type}
    {C : OpenComposition.OpenComponent S Obs Dist Int (Sum ExtKeep ExtHide)}
    {tolC : Obs × Bool → Dist → Prop} {obsC : (Sum ExtKeep ExtHide → Nat) → Obs}
    {G_hide : ExtHide → (ExtHide → Nat) → Nat}
    {HEnv : Type} {envHide : HEnv → ExtHide → Nat} {admH : HEnv → Prop}
    {σ : Nat → Nat} {RC : Process QC ((QY × QH) × BC)} {πC : S → QC}
    {drawQC : QC → Sum ExtKeep ExtHide → Nat} {MC : SlackDist QC} {MY : SlackDist QY}
    {MH : SlackDist QH} {πY : (ExtKeep → Nat) → QY} {πH : (ExtHide → Nat) → QH}
    {EpochY : Nat → (ExtKeep → Nat) → Prop} {EpochQY : Nat → QY → Prop}
    {RH : Process QH ((ExtHide → Nat) × BH)}
    (simH : SubstrateLaxSim G_hide envHide admH RH πH σ MH)
    (simC : OpenSubLaxSim C tolC obsC RC πC drawQC σ MC (OpenComposition.SlackDist.max MY MH)
      (splitProj πY πH) (splitEpoch EpochY simH.EpochX) (splitEpochQ EpochQY simH.EpochQX))
    {drawModHide : Nat → Nat}
    (drawModHide_mono : ∀ {r₁ r₂ : Nat}, r₁ ≤ r₂ → drawModHide r₁ ≤ drawModHide r₂)
    {rY₁ rY₂ r₁ r₂ : Nat} (hY : rY₁ ≤ rY₂) (hr : r₁ ≤ r₂) :
    hideOneStepGainWith simH simC drawModHide rY₁ r₁ ≤
      hideOneStepGainWith simH simC drawModHide rY₂ r₂ :=
  CoreHelpers.natMax_le
    (Nat.le_trans
      (Nat.add_le_add_right (simC.β_mono hr (natMax_le_natMax hY hr)) simC.η)
      (CoreHelpers.le_natMax_left _ _))
    (Nat.le_trans
      (Nat.add_le_add_right (simH.β_mono hr (drawModHide_mono hr)) simH.η)
      (CoreHelpers.le_natMax_right _ _))

theorem le_hideOneStepGainWith
    {S Obs Dist Int ExtKeep ExtHide QC BC QY QH BH : Type}
    {C : OpenComposition.OpenComponent S Obs Dist Int (Sum ExtKeep ExtHide)}
    {tolC : Obs × Bool → Dist → Prop} {obsC : (Sum ExtKeep ExtHide → Nat) → Obs}
    {G_hide : ExtHide → (ExtHide → Nat) → Nat}
    {HEnv : Type} {envHide : HEnv → ExtHide → Nat} {admH : HEnv → Prop}
    {σ : Nat → Nat} {RC : Process QC ((QY × QH) × BC)} {πC : S → QC}
    {drawQC : QC → Sum ExtKeep ExtHide → Nat} {MC : SlackDist QC} {MY : SlackDist QY}
    {MH : SlackDist QH} {πY : (ExtKeep → Nat) → QY} {πH : (ExtHide → Nat) → QH}
    {EpochY : Nat → (ExtKeep → Nat) → Prop} {EpochQY : Nat → QY → Prop}
    {RH : Process QH ((ExtHide → Nat) × BH)}
    (simH : SubstrateLaxSim G_hide envHide admH RH πH σ MH)
    (simC : OpenSubLaxSim C tolC obsC RC πC drawQC σ MC (OpenComposition.SlackDist.max MY MH)
      (splitProj πY πH) (splitEpoch EpochY simH.EpochX) (splitEpochQ EpochQY simH.EpochQX))
    (drawModHide : Nat → Nat) (rY r : Nat) :
    r ≤ hideOneStepGainWith simH simC drawModHide rY r :=
  Nat.le_trans (simH.β_ge_left r (drawModHide r))
    (Nat.le_trans (Nat.le_add_right _ simH.η) (CoreHelpers.le_natMax_right _ _))

theorem hideOneStepGain_mono
    {S Obs Dist Int ExtKeep ExtHide QC BC QY QH BH : Type}
    {C : OpenComposition.OpenComponent S Obs Dist Int (Sum ExtKeep ExtHide)}
    {tolC : Obs × Bool → Dist → Prop} {obsC : (Sum ExtKeep ExtHide → Nat) → Obs}
    {G_hide : ExtHide → (ExtHide → Nat) → Nat}
    {HEnv : Type} {envHide : HEnv → ExtHide → Nat} {admH : HEnv → Prop}
    {σ : Nat → Nat} {RC : Process QC ((QY × QH) × BC)} {πC : S → QC}
    {drawQC : QC → Sum ExtKeep ExtHide → Nat} {MC : SlackDist QC} {MY : SlackDist QY}
    {MH : SlackDist QH} {πY : (ExtKeep → Nat) → QY} {πH : (ExtHide → Nat) → QH}
    {EpochY : Nat → (ExtKeep → Nat) → Prop} {EpochQY : Nat → QY → Prop}
    {RH : Process QH ((ExtHide → Nat) × BH)}
    (simH : SubstrateLaxSim G_hide envHide admH RH πH σ MH)
    (simC : OpenSubLaxSim C tolC obsC RC πC drawQC σ MC (OpenComposition.SlackDist.max MY MH)
      (splitProj πY πH) (splitEpoch EpochY simH.EpochX) (splitEpochQ EpochQY simH.EpochQX))
    {rY₁ rY₂ r₁ r₂ : Nat} (hY : rY₁ ≤ rY₂) (hr : r₁ ≤ r₂) :
    hideOneStepGain simH simC rY₁ r₁ ≤ hideOneStepGain simH simC rY₂ r₂ :=
  hideOneStepGainWith_mono simH simC simC.drawMod_mono hY hr

theorem le_hideOneStepGain
    {S Obs Dist Int ExtKeep ExtHide QC BC QY QH BH : Type}
    {C : OpenComposition.OpenComponent S Obs Dist Int (Sum ExtKeep ExtHide)}
    {tolC : Obs × Bool → Dist → Prop} {obsC : (Sum ExtKeep ExtHide → Nat) → Obs}
    {G_hide : ExtHide → (ExtHide → Nat) → Nat}
    {HEnv : Type} {envHide : HEnv → ExtHide → Nat} {admH : HEnv → Prop}
    {σ : Nat → Nat} {RC : Process QC ((QY × QH) × BC)} {πC : S → QC}
    {drawQC : QC → Sum ExtKeep ExtHide → Nat} {MC : SlackDist QC} {MY : SlackDist QY}
    {MH : SlackDist QH} {πY : (ExtKeep → Nat) → QY} {πH : (ExtHide → Nat) → QH}
    {EpochY : Nat → (ExtKeep → Nat) → Prop} {EpochQY : Nat → QY → Prop}
    {RH : Process QH ((ExtHide → Nat) × BH)}
    (simH : SubstrateLaxSim G_hide envHide admH RH πH σ MH)
    (simC : OpenSubLaxSim C tolC obsC RC πC drawQC σ MC (OpenComposition.SlackDist.max MY MH)
      (splitProj πY πH) (splitEpoch EpochY simH.EpochX) (splitEpochQ EpochQY simH.EpochQX))
    (rY r : Nat) :
    r ≤ hideOneStepGain simH simC rY r :=
  le_hideOneStepGainWith simH simC simC.drawMod rY r

/-- One port step of the sealed component `OpenComponent.hideEnv C G_hide wireObs envHide` splits
into a port step of `C`, read through `wireObs` and with the alarm `C` raises itself added, and a
step of the hidden substrate drawn by `C`'s draw on `Sum.inr`, with the step's disturbance as the
hidden substrate's environment (its world draw `envHide`), admitted by `admH` because every
tolerated disturbance is admitted (`tol_admH`). This statement replaces the earlier one over
`OpenComponent.hide` with environment `Unit`; that statement is not kept as a case. -/
theorem hide_port_step_split
    {S Obs ObsOuter Dist Int ExtKeep ExtHide : Type}
    {C : OpenComposition.OpenComponent S Obs Dist Int (Sum ExtKeep ExtHide)}
    {tolC : Obs × Bool → Dist → Prop} {obsC : (Sum ExtKeep ExtHide → Nat) → Obs}
    {obsOuter : (ExtKeep → Nat) → ObsOuter} {tolOuter : ObsOuter × Bool → Dist → Prop}
    {G_hide : ExtHide → (ExtHide → Nat) → Nat} {wireObs : ObsOuter → (ExtHide → Nat) → Obs}
    {envHide : Dist → ExtHide → Nat} {admH : Dist → Prop}
    (obs_split : ∀ y xh, obsC (Sum.elim y xh) = wireObs (obsOuter y) xh)
    (tol_lifts : ∀ o xh al b d, tolOuter (o, al) d → tolC (wireObs o xh, b) d)
    (tol_admH : ∀ o al d, tolOuter (o, al) d → admH d)
    {p p' : S × (ExtHide → Nat)} {a : (ExtKeep → Nat) × Bool × Dist}
    (hstep : (OpenPortProcess (OpenComposition.OpenComponent.hideEnv C G_hide wireObs envHide)
      tolOuter obsOuter).step p a p') :
    (OpenPortProcess C tolC obsC).step p.1
        (Sum.elim a.1 p.2, a.2.1 || C.emitAlarm p.1 (wireObs (obsOuter a.1) p.2), a.2.2) p'.1 ∧
      (SubstratePortProcess G_hide envHide admH).step
        p.2 (fun j => C.drawExt p.1 (Sum.inr j), a.2.2) p'.2 :=
  ⟨⟨Eq.subst
      (motive := fun o => tolC (o, a.2.1 || C.emitAlarm p.1 (wireObs (obsOuter a.1) p.2)) a.2.2)
      (obs_split a.1 p.2).symm
      (tol_lifts (obsOuter a.1) p.2 a.2.1 _ a.2.2 hstep.1),
    Eq.subst
      (motive := fun o =>
        p'.1 = C.next p.1 (o, a.2.1 || C.emitAlarm p.1 (wireObs (obsOuter a.1) p.2)) a.2.2)
      (obs_split a.1 p.2).symm (congrArg Prod.fst hstep.2)⟩,
   ⟨tol_admH (obsOuter a.1) a.2.1 a.2.2 hstep.1, congrArg Prod.snd hstep.2⟩⟩

/-- **Excursion of a sealed cluster along a trace** (`hide_excursion_bound`): a port trace of
`OpenComponent.hideEnv C G_hide wireObs envHide` whose outer boundary values stay in the outer
epoch and within `rY` of `qY` splits into a port trace of `C` and a trace of the hidden substrate,
whose environment is the disturbance (`tol_admH`), of the same length; after the trace the cluster
and hidden levels are within the `w.length`-th iterate of `hideOneStepGainWith simH simC
drawModHide rY` from `r`, every hidden draw of `C` along the trace, the last included, is within
`drawModHide` of the iterate before it
(the cluster's draws on the hidden sites are within `drawModHide` by `draw_lip_hide`),
and every boundary value `C` reads is in the split epoch and within `max rY` (previous iterate) of
`(qY, q.2)`. This statement replaces the earlier one over `OpenComponent.hide` with environment
`Unit`; that statement is not kept as a case. -/
theorem hide_excursion_bound
    {S Obs ObsOuter Dist Int ExtKeep ExtHide QC BC QY QH BH : Type}
    {C : OpenComposition.OpenComponent S Obs Dist Int (Sum ExtKeep ExtHide)}
    {tolC : Obs × Bool → Dist → Prop} {obsC : (Sum ExtKeep ExtHide → Nat) → Obs}
    {obsOuter : (ExtKeep → Nat) → ObsOuter} {tolOuter : ObsOuter × Bool → Dist → Prop}
    {G_hide : ExtHide → (ExtHide → Nat) → Nat} {wireObs : ObsOuter → (ExtHide → Nat) → Obs}
    {envHide : Dist → ExtHide → Nat} {admH : Dist → Prop}
    (obs_split : ∀ y xh, obsC (Sum.elim y xh) = wireObs (obsOuter y) xh)
    (tol_lifts : ∀ o xh al b d, tolOuter (o, al) d → tolC (wireObs o xh, b) d)
    (tol_admH : ∀ o al d, tolOuter (o, al) d → admH d)
    {σ : Nat → Nat} {RC : Process QC ((QY × QH) × BC)} {πC : S → QC}
    {drawQC : QC → Sum ExtKeep ExtHide → Nat} {MC : SlackDist QC} {MY : SlackDist QY}
    {MH : SlackDist QH} {πY : (ExtKeep → Nat) → QY} {πH : (ExtHide → Nat) → QH}
    {EpochY : Nat → (ExtKeep → Nat) → Prop} {EpochQY : Nat → QY → Prop}
    {RH : Process QH ((ExtHide → Nat) × BH)}
    (simH : SubstrateLaxSim G_hide envHide admH RH πH σ MH)
    (simC : OpenSubLaxSim C tolC obsC RC πC drawQC σ MC (OpenComposition.SlackDist.max MY MH)
      (splitProj πY πH) (splitEpoch EpochY simH.EpochX) (splitEpochQ EpochQY simH.EpochQX))
    (drawModHide : Nat → Nat)
    (drawModHide_mono : ∀ {r₁ r₂ : Nat}, r₁ ≤ r₂ → drawModHide r₁ ≤ drawModHide r₂)
    (draw_lip_hide : ∀ t s q r j, simC.Epoch t s → MC.d (πC s) q ≤ r →
      distNat (C.drawExt s (Sum.inr j)) (drawQC q (Sum.inr j)) ≤ drawModHide r)
    {k : Nat} {qY : QY} {q : QC × QH} {rY : Nat}
    (epQY : EpochQY k qY) (epQC : simC.EpochQ k q.1) (epQH : simH.EpochQX k q.2) :
    ∀ {t : Nat} {p p' : S × (ExtHide → Nat)} {w : List ((ExtKeep → Nat) × Bool × Dist)}
      {r : Nat},
      simC.Epoch t p.1 → simH.EpochX t p.2 →
      (OpenComposition.SlackDist.max MC MH).d (πC p.1, πH p.2) q ≤ r →
      (∀ a, a ∈ w → (∃ t', EpochY t' a.1) ∧ MY.d (πY a.1) qY ≤ rY) →
      Trace (OpenPortProcess (OpenComposition.OpenComponent.hideEnv C G_hide wireObs envHide)
        tolOuter obsOuter) p w p' →
      ∃ wC wH, wC.length = w.length ∧ wH.length = w.length ∧
        Trace (OpenPortProcess C tolC obsC) p.1 wC p'.1 ∧
        Trace (SubstratePortProcess G_hide envHide admH) p.2 wH p'.2 ∧
        let rMax := Viability.iterMap (hideOneStepGainWith simH simC drawModHide rY) w.length r
        let rPrev := match w.length with
          | 0 => r
          | l + 1 => Viability.iterMap (hideOneStepGainWith simH simC drawModHide rY) l r
        (OpenComposition.SlackDist.max MC MH).d (πC p'.1, πH p'.2) q ≤ rMax ∧
        (∀ a, a ∈ wH → ∀ j, distNat (a.1 j) (drawQC q.1 (Sum.inr j)) ≤ drawModHide rPrev) ∧
        (∀ a, a ∈ wC → (∃ t', splitEpoch EpochY simH.EpochX t' a.1) ∧
          (OpenComposition.SlackDist.max MY MH).d (splitProj πY πH a.1) (qY, q.2) ≤
            CoreHelpers.natMax rY rPrev) := by
  intro t p p' w r epC epH d_le hw tr
  induction tr generalizing t r with
  | nil p =>
    refine ⟨[], [], rfl, rfl, .nil p.1, .nil p.2, d_le, ?_, ?_⟩
    · intro a ha; exact False.elim (ListTests.not_mem_nil ha)
    · intro a ha; exact False.elim (ListTests.not_mem_nil ha)
  | @cons p₁ p₂ _ a wTail hstep htr ih =>
    have hs := hide_port_step_split obs_split tol_lifts tol_admH hstep
    let al' := a.2.1 || C.emitAlarm p₁.1 (wireObs (obsOuter a.1) p₁.2)
    let aC : (Sum ExtKeep ExtHide → Nat) × Bool × Dist := (Sum.elim a.1 p₁.2, al', a.2.2)
    let aH : (ExtHide → Nat) × Dist := (fun j => C.drawExt p₁.1 (Sum.inr j), a.2.2)
    have hsC : (OpenPortProcess C tolC obsC).step p₁.1 aC p₂.1 := hs.1
    have hsH : (SubstratePortProcess G_hide envHide admH).step p₁.2 aH p₂.2 := hs.2
    have dC : MC.d (πC p₁.1) q.1 ≤ r := Nat.le_trans (CoreHelpers.le_natMax_left _ _) d_le
    have dH : MH.d (πH p₁.2) q.2 ≤ r := Nat.le_trans (CoreHelpers.le_natMax_right _ _) d_le
    have hHead := hw a (ListTests.mem_cons_iff.mpr (Or.inl rfl))
    have epSplit : splitEpoch EpochY simH.EpochX t aC.1 := ⟨hHead.1, epH⟩
    have dXC : (OpenComposition.SlackDist.max MY MH).d (splitProj πY πH aC.1) (qY, q.2) ≤
        CoreHelpers.natMax rY r :=
      natMax_le_natMax hHead.2 dH
    have haH : ∀ j, distNat (aH.1 j) (drawQC q.1 (Sum.inr j)) ≤ drawModHide r := fun j =>
      draw_lip_hide t p₁.1 q.1 r j epC dC
    have dH₁ : MH.d (πH p₂.2) q.2 ≤ simH.β r (drawModHide r) + simH.η :=
      simH.step_excursion k p₁.2 q.2 (fun j => drawQC q.1 (Sum.inr j)) r (drawModHide r) t
        aH.1 a.2.2 p₂.2 epH epQH dH haH hsH
    have dC₁ : MC.d (πC p₂.1) q.1 ≤ simC.β r (CoreHelpers.natMax rY r) + simC.η :=
      simC.step_excursion k p₁.1 q.1 (qY, q.2) r (CoreHelpers.natMax rY r) t aC.1 al' a.2.2 p₂.1
        epC epSplit epQC ⟨epQY, epQH⟩ dC dXC hsC
    have d₁ : (OpenComposition.SlackDist.max MC MH).d (πC p₂.1, πH p₂.2) q ≤
        hideOneStepGainWith simH simC drawModHide rY r :=
      CoreHelpers.natMax_le
        (Nat.le_trans dC₁ (CoreHelpers.le_natMax_left _ _))
        (Nat.le_trans dH₁ (CoreHelpers.le_natMax_right _ _))
    have epC₁ := simC.epoch_step t p₁.1 aC p₂.1 epC epSplit hsC
    have epH₁ := simH.epoch_step t p₁.2 aH p₂.2 epH hsH
    have hwTail : ∀ b, b ∈ wTail → (∃ t', EpochY t' b.1) ∧ MY.d (πY b.1) qY ≤ rY :=
      fun b hb => hw b (ListTests.mem_cons_iff.mpr (Or.inr hb))
    obtain ⟨wC, wH, lC, lH, trC, trH, dEnd, hwH, hwC⟩ :=
      ih (t := t + 1) (r := hideOneStepGainWith simH simC drawModHide rY r) epC₁ epH₁ d₁ hwTail
    have r_le : r ≤ Viability.iterMap (hideOneStepGainWith simH simC drawModHide rY) wTail.length r :=
      le_iterMap_of_le (le_hideOneStepGainWith simH simC drawModHide rY) wTail.length r
    refine ⟨aC :: wC, aH :: wH, congrArg Nat.succ lC, congrArg Nat.succ lH,
      .cons hsC trC, .cons hsH trH, dEnd, ?_, ?_⟩
    · intro b hb j
      cases ListTests.mem_cons_iff.mp hb with
      | inl hHd =>
        rw [hHd]
        exact Nat.le_trans (haH j) (drawModHide_mono r_le)
      | inr hTl =>
        cases hlen : wTail.length with
        | zero =>
          have hlenH : wH.length = 0 := lH.trans hlen
          cases wH with
          | nil => exact False.elim (ListTests.not_mem_nil hTl)
          | cons _ _ => exact absurd hlenH (Naturals.succ_ne_zero _)
        | succ l =>
          have h := hwH b hTl j
          rw [hlen] at h
          change distNat (b.1 j) (drawQC q.1 (Sum.inr j)) ≤
            drawModHide (Viability.iterMap (hideOneStepGainWith simH simC drawModHide rY) l
              (hideOneStepGainWith simH simC drawModHide rY r)) at h
          change distNat (b.1 j) (drawQC q.1 (Sum.inr j)) ≤
            drawModHide (Viability.iterMap (hideOneStepGainWith simH simC drawModHide rY) wTail.length r)
          rw [hlen]
          exact h
    · intro b hb
      cases ListTests.mem_cons_iff.mp hb with
      | inl hHd =>
        rw [hHd]
        exact ⟨⟨t, epSplit⟩, natMax_le_natMax hHead.2 (Nat.le_trans dH r_le)⟩
      | inr hTl =>
        cases hlen : wTail.length with
        | zero =>
          have hlenC : wC.length = 0 := lC.trans hlen
          cases wC with
          | nil => exact False.elim (ListTests.not_mem_nil hTl)
          | cons _ _ => exact absurd hlenC (Naturals.succ_ne_zero _)
        | succ l =>
          have h := hwC b hTl
          rw [hlen] at h
          change (∃ t', splitEpoch EpochY simH.EpochX t' b.1) ∧
            (OpenComposition.SlackDist.max MY MH).d (splitProj πY πH b.1) (qY, q.2) ≤
              CoreHelpers.natMax rY (Viability.iterMap (hideOneStepGainWith simH simC drawModHide rY) l
                (hideOneStepGainWith simH simC drawModHide rY r)) at h
          change (∃ t', splitEpoch EpochY simH.EpochX t' b.1) ∧
            (OpenComposition.SlackDist.max MY MH).d (splitProj πY πH b.1) (qY, q.2) ≤
              CoreHelpers.natMax rY
                (Viability.iterMap (hideOneStepGainWith simH simC drawModHide rY) wTail.length r)
          rw [hlen]
          exact h

/-! ## The sealed cluster as one open component -/

/-- **A sealed cluster with world draws on its hidden sites is an open component of the outer
substrate** (`OpenSubLaxSim.hideEnv`): from an open lax simulation `simC` of `C` over
`Sum ExtKeep ExtHide` (its boundary read in halves through `splitProj`, `splitEpoch`,
`splitEpochQ`), a lax simulation `simH` of the hidden substrate `G_hide` whose environment is the
disturbance, with world draw `envHide` and admission `admH`, observations that split
(`obs_split`), tolerances that lift (`tol_lifts`), every tolerated disturbance admitted on the
hidden substrate (`tol_admH`), a stride bound `Mstride` and a kept-site draw modulus
`drawModKeep`, the sealed component `OpenComponent.hideEnv C G_hide wireObs envHide` has an open
lax simulation onto `sealedMacroProcess RC RH drawQC` relative to the outer substrate's `MY`,
`πY`, `EpochY`, `EpochQY`. Its slack is that of `OpenSubLaxSim.hide`, read with this `simH`:
one-step excursion `hideOneStepGainWith simH simC drawModHide rY r` with `η := 0`; block gain the
max of `simC.gain` at outer radius `max rY rExc` and `simH.gain` at `drawModHide rExc`, where
`drawModHide` bounds the cluster's draws on the hidden sites (`draw_lip_hide`);
`ε := max simC.ε simH.ε`; draw modulus `drawModKeep`. The world reaches a hidden site only
through the disturbance, so its hidden draw is bounded by whatever `simH` assumes of
`envHide` on admitted disturbances; `SubstrateLaxSim.drawShift` builds such a `simH` from a
simulation of the undrawn substrate and a bound `E`, and `OpenSubLaxSim.hide` is the case
`envHide := fun _ _ => 0` at `drawShift 0` and `drawModHide := simC.drawMod`, through
`OpenSubLaxSim.hideWith`, by their proof terms. Limits as for `hide`: one sampling schedule `σ`,
the kept half of the inner epoch existential in time. -/
def OpenSubLaxSim.hideEnv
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
      distNat (C.drawExt s (Sum.inr j)) (drawQC q (Sum.inr j)) ≤ drawModHide r) :
    OpenSubLaxSim (OpenComposition.OpenComponent.hideEnv C G_hide wireObs envHide) tolOuter obsOuter
      (sealedMacroProcess RC RH drawQC) (fun p => (πC p.1, πH p.2))
      (fun q k => drawQC q.1 (Sum.inl k)) σ (OpenComposition.SlackDist.max MC MH) MY πY
      EpochY EpochQY where
  Epoch t p := simC.Epoch t p.1 ∧ simH.EpochX t p.2
  EpochQ k q := simC.EpochQ k q.1 ∧ simH.EpochQX k q.2
  epoch_step t p a p' ep epY hstep :=
    let hs := hide_port_step_split obs_split tol_lifts tol_admH hstep
    ⟨simC.epoch_step t p.1
        (Sum.elim a.1 p.2, a.2.1 || C.emitAlarm p.1 (wireObs (obsOuter a.1) p.2), a.2.2) p'.1
        ep.1 ⟨⟨t, epY⟩, ep.2⟩ hs.1,
     simH.epoch_step t p.2 (fun j => C.drawExt p.1 (Sum.inr j), a.2.2) p'.2 ep.2 hs.2⟩
  epoch_proj k p ep := ⟨simC.epoch_proj k p.1 ep.1, simH.epoch_proj k p.2 ep.2⟩
  gain r rY :=
    let rExc := Viability.iterMap (hideOneStepGainWith simH simC drawModHide rY) (Mstride - 1) r
    CoreHelpers.natMax (simC.gain r (CoreHelpers.natMax rY rExc))
      (simH.gain r (drawModHide rExc))
  gain_mono {r₁ r₂ rY₁ rY₂} hr hY := by
    have hExc : Viability.iterMap (hideOneStepGainWith simH simC drawModHide rY₁) (Mstride - 1) r₁ ≤
        Viability.iterMap (hideOneStepGainWith simH simC drawModHide rY₂) (Mstride - 1) r₂ :=
      iterMap_le_iterMap (fun x => hideOneStepGainWith_mono simH simC drawModHide_mono hY (Nat.le_refl x))
        (fun h => hideOneStepGainWith_mono simH simC drawModHide_mono (Nat.le_refl rY₂) h) (Mstride - 1) hr
    exact natMax_le_natMax (simC.gain_mono hr (natMax_le_natMax hY hExc))
      (simH.gain_mono hr (drawModHide_mono hExc))
  ε := CoreHelpers.natMax simC.ε simH.ε
  β r rY := hideOneStepGainWith simH simC drawModHide rY r
  β_mono hr hY := hideOneStepGainWith_mono simH simC drawModHide_mono hY hr
  β_ge_left r rY := le_hideOneStepGainWith simH simC drawModHide rY r
  η := 0
  drawMod := drawModKeep
  drawMod_mono h := drawModKeep_mono h
  draw_lip t p q r k ep hd :=
    draw_lip_keep t p.1 q.1 r k ep.1 (Nat.le_trans (CoreHelpers.le_natMax_left _ _) hd)
  sim_block k p q qY r rY w p' ep epQ epQY d_le hw w_len tr := by
    obtain ⟨wC, wH, lC, lH, trC, trH, _, hwH, hwC⟩ :=
      hide_excursion_bound obs_split tol_lifts tol_admH simH simC drawModHide drawModHide_mono draw_lip_hide epQY epQ.1 epQ.2 ep.1 ep.2 d_le hw tr
    let rExc := Viability.iterMap (hideOneStepGainWith simH simC drawModHide rY) (Mstride - 1) r
    have hwH' : ∀ b, b ∈ wH → ∀ j, distNat (b.1 j) (drawQC q.1 (Sum.inr j)) ≤
        drawModHide rExc := by
      intro b hb j
      cases hwl : w.length with
      | zero =>
        have h0 : wH.length = 0 := lH.trans hwl
        cases wH with
        | nil => exact False.elim (ListTests.not_mem_nil hb)
        | cons _ _ => exact absurd h0 (Naturals.succ_ne_zero _)
      | succ l =>
        have hl_le : l ≤ Mstride - 1 := by
          have h1 : 1 + l ≤ Mstride :=
            Nat.add_comm l 1 ▸ (hwl ▸ (w_len ▸ stride_le k))
          exact Naturals.le_sub_of_add_le h1
        have h := hwH b hb j
        rw [hwl] at h
        exact Nat.le_trans h
          (drawModHide_mono (iterMap_le_of_steps_le (le_hideOneStepGainWith simH simC drawModHide rY) r hl_le))
    have hwC' : ∀ b, b ∈ wC → (∃ t', splitEpoch EpochY simH.EpochX t' b.1) ∧
        (OpenComposition.SlackDist.max MY MH).d (splitProj πY πH b.1) (qY, q.2) ≤
          CoreHelpers.natMax rY rExc := by
      intro b hb
      cases hwl : w.length with
      | zero =>
        have h0 : wC.length = 0 := lC.trans hwl
        cases wC with
        | nil => exact False.elim (ListTests.not_mem_nil hb)
        | cons _ _ => exact absurd h0 (Naturals.succ_ne_zero _)
      | succ l =>
        have hl_le : l ≤ Mstride - 1 := by
          have h1 : 1 + l ≤ Mstride :=
            Nat.add_comm l 1 ▸ (hwl ▸ (w_len ▸ stride_le k))
          exact Naturals.le_sub_of_add_le h1
        have h := hwC b hb
        rw [hwl] at h
        exact ⟨h.1, Nat.le_trans h.2 (natMax_le_natMax (Nat.le_refl rY)
          (iterMap_le_of_steps_le (le_hideOneStepGainWith simH simC drawModHide rY) r hl_le))⟩
    obtain ⟨bH, qH', stepH, epQH', dH'⟩ :=
      simH.sim_block k p.2 q.2 (fun j => drawQC q.1 (Sum.inr j)) r (drawModHide rExc) wH p'.2
        ep.2 epQ.2 (Nat.le_trans (CoreHelpers.le_natMax_right _ _) d_le) hwH' (lH.trans w_len) trH
    obtain ⟨bC, qC', stepC, epQC', dC'⟩ :=
      simC.sim_block k p.1 q.1 (qY, q.2) r (CoreHelpers.natMax rY rExc) wC p'.1
        ep.1 epQ.1 ⟨epQY, epQ.2⟩ (Nat.le_trans (CoreHelpers.le_natMax_left _ _) d_le) hwC'
        (lC.trans w_len) trC
    exact ⟨(bC, bH), (qC', qH'), ⟨stepC, stepH⟩, ⟨epQC', epQH'⟩,
      CoreHelpers.natMax_le
        (Nat.le_trans dC'
          (Nat.add_le_add (CoreHelpers.le_natMax_left _ _) (CoreHelpers.le_natMax_left _ _)))
        (Nat.le_trans dH'
          (Nat.add_le_add (CoreHelpers.le_natMax_right _ _) (CoreHelpers.le_natMax_right _ _)))⟩
  step_excursion k p q qY r rY t y al d p' ep epY epQ epQY d_le dY hstep := by
    have hs := hide_port_step_split obs_split tol_lifts tol_admH hstep
    have dC : MC.d (πC p.1) q.1 ≤ r := Nat.le_trans (CoreHelpers.le_natMax_left _ _) d_le
    have dH : MH.d (πH p.2) q.2 ≤ r := Nat.le_trans (CoreHelpers.le_natMax_right _ _) d_le
    have dC₁ := simC.step_excursion k p.1 q.1 (qY, q.2) r (CoreHelpers.natMax rY r) t
      (Sum.elim y p.2) (al || C.emitAlarm p.1 (wireObs (obsOuter y) p.2)) d p'.1 ep.1
      ⟨⟨t, epY⟩, ep.2⟩ epQ.1 ⟨epQY, epQ.2⟩ dC
      (natMax_le_natMax dY dH) hs.1
    have dH₁ := simH.step_excursion k p.2 q.2 (fun j => drawQC q.1 (Sum.inr j)) r
      (drawModHide r) t (fun j => C.drawExt p.1 (Sum.inr j)) d p'.2 ep.2 epQ.2 dH
      (fun j => draw_lip_hide t p.1 q.1 r j ep.1 dC) hs.2
    exact CoreHelpers.natMax_le
      (Nat.le_trans dC₁
        (Nat.le_trans (CoreHelpers.le_natMax_left _ _) (Nat.le_add_right _ 0)))
      (Nat.le_trans dH₁
        (Nat.le_trans (CoreHelpers.le_natMax_right _ _) (Nat.le_add_right _ 0)))

/-- **A sealed cluster charged at its hidden sites only** (`OpenSubLaxSim.hideWith`): `OpenSubLaxSim.hide`
with the hidden substrate charged a supplied modulus `drawModHide` of the cluster's draws on the
hidden sites `Sum.inr j` (`draw_lip_hide`), instead of the whole draw modulus `simC.drawMod`, which
also counts the kept sites. It is `OpenSubLaxSim.hideEnv` at no world draw with that modulus, and
`OpenSubLaxSim.hide` is its case at `drawModHide := simC.drawMod`, by its proof term. -/
def OpenSubLaxSim.hideWith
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
      distNat (C.drawExt s (Sum.inr j)) (drawQC q (Sum.inr j)) ≤ drawModHide r) :
    OpenSubLaxSim (OpenComposition.OpenComponent.hide C G_hide wireObs) tolOuter obsOuter
      (sealedMacroProcess RC RH drawQC) (fun p => (πC p.1, πH p.2))
      (fun q k => drawQC q.1 (Sum.inl k)) σ (OpenComposition.SlackDist.max MC MH) MY πY
      EpochY EpochQY :=
  OpenSubLaxSim.hideEnv (envHide := fun (_ : Dist) (_ : ExtHide) => 0)
    (admH := fun (_ : Dist) => True) obs_split tol_lifts (fun _ _ _ _ => trivial) Mstride stride_le
    (simH.drawShift (envDraw := fun (_ : Dist) (_ : ExtHide) => 0)
      (jointAdm := fun (_ : Dist) => True) 0 (fun _ _ _ => Nat.le_refl 0))
    simC drawModKeep drawModKeep_mono draw_lip_keep
    drawModHide drawModHide_mono draw_lip_hide


/-- **A sealed cluster is an open component of the outer substrate** (`OpenSubLaxSim.hide`):
from an open lax simulation `simC` of `C` over `Sum ExtKeep ExtHide` (its boundary read in halves
through `splitProj`, `splitEpoch`, `splitEpochQ`), a lax simulation `simH` of the hidden substrate
`G_hide`, observations that split (`obs_split`), tolerances that lift (`tol_lifts`), a stride bound
`Mstride` and a kept-site draw modulus `drawModKeep`, the sealed component
`OpenComponent.hide C G_hide wireObs` has an open lax simulation onto
`sealedMacroProcess RC RH drawQC` relative to the outer substrate's `MY`, `πY`, `EpochY`,
`EpochQY`. Its slack is explicit in the inner data: one-step excursion
`β r rY := hideOneStepGain simH simC rY r` with `η := 0`; block gain the max of `simC.gain` at
outer radius `max rY rExc` and `simH.gain` at `simC.drawMod rExc`, where `rExc` is the
`Mstride - 1`-th iterate of `hideOneStepGain simH simC rY` from `r`; `ε := max simC.ε simH.ε`;
draw modulus `drawModKeep`. It does not take `Strict σ`: a block of length `0` has no letters.
Limits: one sampling schedule `σ` serves the outer substrate, the cluster and the hidden
substrate; the kept half of the inner epoch is existential in time (`splitEpoch`), the hidden half
exact; the hidden sites receive no environment draw (`SubstrateLaxSim` at `fun _ _ => 0`), as
`hide` gives them none; the hidden substrate is charged `simC.drawMod`, the whole draw modulus of
`simC`. The inner iterate is proved for every stride; every instance built has stride `1`. It is
`OpenSubLaxSim.hideEnv` at no world draw, with `simH.drawShift 0`, by its proof term; world draws
on the hidden sites are `hideEnv`. -/
def OpenSubLaxSim.hide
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
      distNat (C.drawExt s (Sum.inl k)) (drawQC q (Sum.inl k)) ≤ drawModKeep r) :
    OpenSubLaxSim (OpenComposition.OpenComponent.hide C G_hide wireObs) tolOuter obsOuter
      (sealedMacroProcess RC RH drawQC) (fun p => (πC p.1, πH p.2))
      (fun q k => drawQC q.1 (Sum.inl k)) σ (OpenComposition.SlackDist.max MC MH) MY πY
      EpochY EpochQY :=
  OpenSubLaxSim.hideWith obs_split tol_lifts Mstride stride_le simH simC drawModKeep
    drawModKeep_mono draw_lip_keep simC.drawMod simC.drawMod_mono
    (fun t s q r j ep hd => simC.draw_lip t s q r (Sum.inr j) ep hd)
/-- **The per-level bound** (`hide_gain_le`): with the outer radius `rY ≤ ρ` and the inner
excursion `Mstride - 1` iterates of `hideOneStepGainWith simH simC drawModHide ρ` from `r` at most
`ρ`, the sealed simulation's gain at `(r, rY)` is at most
`max (simC.gain r ρ) (simH.gain r (drawModHide ρ))`;
its `β`, `η`, `ε` and `drawMod` are its definitions. This bounds the closing condition at one level
in the moduli of the level inside it; it is the sealing step of `SealTree.gain_le`, which applies
it at every level of a tree. Stated for `OpenSubLaxSim.hideEnv`, whose hidden substrate may carry
a world draw; this replaces the earlier statement for `OpenSubLaxSim.hide`, which is not kept as a
case. -/
theorem hide_gain_le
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
    {r rY ρ : Nat} (hY : rY ≤ ρ)
    (hExc : Viability.iterMap (hideOneStepGainWith simH simC drawModHide ρ) (Mstride - 1) r ≤ ρ) :
    (OpenSubLaxSim.hideEnv obs_split tol_lifts tol_admH Mstride stride_le simH simC drawModKeep
        drawModKeep_mono draw_lip_keep drawModHide drawModHide_mono draw_lip_hide).gain r rY ≤
      CoreHelpers.natMax (simC.gain r ρ) (simH.gain r (drawModHide ρ)) := by
  have h1 : Viability.iterMap (hideOneStepGainWith simH simC drawModHide rY) (Mstride - 1) r ≤
      Viability.iterMap (hideOneStepGainWith simH simC drawModHide ρ) (Mstride - 1) r :=
    iterMap_le_iterMap (fun x => hideOneStepGainWith_mono simH simC drawModHide_mono hY (Nat.le_refl x))
      (fun h => hideOneStepGainWith_mono simH simC drawModHide_mono (Nat.le_refl ρ) h) (Mstride - 1) (Nat.le_refl r)
  have h2 := Nat.le_trans h1 hExc
  exact natMax_le_natMax
    (simC.gain_mono (Nat.le_refl r) (CoreHelpers.natMax_le hY h2))
    (simH.gain_mono (Nat.le_refl r) (drawModHide_mono h2))

/-! ## Every depth: trees of products and sealings -/

/-- **Finite trees of products and sealings** (`SealTree`): `SealTree Mstride stride_le sim g inner`
says that the open lax simulation `sim` is built from open lax simulations at the leaves by
`OpenSubLaxSim.compose` (`pair`) and `OpenSubLaxSim.hideEnv` (`sealEnv`), and computes alongside
a gain bound `g` and an inner excursion condition `inner`, both functions of a radius `Δ` and an
outer radius `ρ`:
* `leaf sim`: `g := sim.gain`, `inner := True`;
* `pair`: `g` is the max of the two parts' bounds, `inner` the conjunction of theirs;
* `sealEnv`: `g` is the max of the sealed part's bound and the hidden substrate's gain at the
  supplied modulus `drawModHide ρ` of the sealed part's draws on the hidden sites; `inner` adds
  that `Mstride - 1` iterates of `hideOneStepGainWith simH simC drawModHide ρ` from `Δ` stay within
  `ρ`. `SealTree.seal` records the whole draw modulus `simC.drawMod ρ` there.

The hidden substrate of a `sealEnv` may carry a world draw through the disturbance; with
`simH := simH₀.drawShift E env_le` its gain term is `simH₀.gain Δ (drawModHide ρ + E)`
(`SubstrateLaxSim.drawShift_gain_β`). The theorem `SealTree.seal` is the earlier constructor, with
its signature, at no world draw (`OpenSubLaxSim.hide`). One sampling schedule `σ` and one stride
bound `Mstride` serve every level. Gains and `ε` combine by max. Draw moduli add
only within one level (`compose`) and pass a level only through the kept modulus `drawModKeep`
supplied to each sealing, which is an input of the tree. `OpenSubLaxSim.drawMod` is one modulus for
every site, so the tree does not follow which inner draws reach which outer sites; a kept modulus
that stays small at every depth is a separate argument about an instance. With
`drawModKeep := simC.drawMod` at every seal, the moduli add level by level. -/
inductive SealTree {σ : Nat → Nat} (Mstride : Nat) (stride_le : ∀ k, σ (k + 1) - σ k ≤ Mstride) :
    {S Obs Dist Int Ext QX QA BA : Type} →
    {C : OpenComposition.OpenComponent S Obs Dist Int Ext} →
    {tol : Obs × Bool → Dist → Prop} → {obs : (Ext → Nat) → Obs} → {RA : Process QA (QX × BA)} →
    {πA : S → QA} → {drawQA : QA → Ext → Nat} → {MA : SlackDist QA} → {MX : SlackDist QX} →
    {πX : (Ext → Nat) → QX} → {EpochX : Nat → (Ext → Nat) → Prop} →
    {EpochQX : Nat → QX → Prop} →
    OpenSubLaxSim C tol obs RA πA drawQA σ MA MX πX EpochX EpochQX →
    (Nat → Nat → Nat) → (Nat → Nat → Prop) → Prop
  | leaf {S Obs Dist Int Ext QX QA BA : Type}
      {C : OpenComposition.OpenComponent S Obs Dist Int Ext}
      {tol : Obs × Bool → Dist → Prop} {obs : (Ext → Nat) → Obs} {RA : Process QA (QX × BA)}
      {πA : S → QA} {drawQA : QA → Ext → Nat} {MA : SlackDist QA} {MX : SlackDist QX}
      {πX : (Ext → Nat) → QX} {EpochX : Nat → (Ext → Nat) → Prop} {EpochQX : Nat → QX → Prop}
      (sim : OpenSubLaxSim C tol obs RA πA drawQA σ MA MX πX EpochX EpochQX) :
      SealTree Mstride stride_le sim sim.gain (fun _ _ => True)
  | pair {SA ObsA DistA IntA SB ObsB DistB IntB Ext QX QA BA QB BB : Type}
      {A : OpenComposition.OpenComponent SA ObsA DistA IntA Ext}
      {B : OpenComposition.OpenComponent SB ObsB DistB IntB Ext}
      {tolA : ObsA × Bool → DistA → Prop} {tolB : ObsB × Bool → DistB → Prop}
      {obsA : (Ext → Nat) → ObsA} {obsB : (Ext → Nat) → ObsB}
      {RA : Process QA (QX × BA)} {RB : Process QB (QX × BB)}
      {πA : SA → QA} {πB : SB → QB} {drawQA : QA → Ext → Nat} {drawQB : QB → Ext → Nat}
      {MA : SlackDist QA} {MB : SlackDist QB} {MX : SlackDist QX}
      {πX : (Ext → Nat) → QX} {EpochX : Nat → (Ext → Nat) → Prop} {EpochQX : Nat → QX → Prop}
      {simA : OpenSubLaxSim A tolA obsA RA πA drawQA σ MA MX πX EpochX EpochQX}
      {simB : OpenSubLaxSim B tolB obsB RB πB drawQB σ MB MX πX EpochX EpochQX}
      {gA gB : Nat → Nat → Nat} {iA iB : Nat → Nat → Prop} :
      SealTree Mstride stride_le simA gA iA → SealTree Mstride stride_le simB gB iB →
      SealTree Mstride stride_le (simA.compose simB)
        (fun Δ ρ => CoreHelpers.natMax (gA Δ ρ) (gB Δ ρ)) (fun Δ ρ => iA Δ ρ ∧ iB Δ ρ)
  | sealEnv {S Obs ObsOuter Dist Int ExtKeep ExtHide QC BC QY QH BH : Type}
      {C : OpenComposition.OpenComponent S Obs Dist Int (Sum ExtKeep ExtHide)}
      {tolC : Obs × Bool → Dist → Prop} {obsC : (Sum ExtKeep ExtHide → Nat) → Obs}
      {obsOuter : (ExtKeep → Nat) → ObsOuter} {tolOuter : ObsOuter × Bool → Dist → Prop}
      {G_hide : ExtHide → (ExtHide → Nat) → Nat} {wireObs : ObsOuter → (ExtHide → Nat) → Obs}
      {envHide : Dist → ExtHide → Nat} {admH : Dist → Prop}
      {RC : Process QC ((QY × QH) × BC)} {πC : S → QC}
      {drawQC : QC → Sum ExtKeep ExtHide → Nat} {MC : SlackDist QC} {MY : SlackDist QY}
      {MH : SlackDist QH} {πY : (ExtKeep → Nat) → QY} {πH : (ExtHide → Nat) → QH}
      {EpochY : Nat → (ExtKeep → Nat) → Prop} {EpochQY : Nat → QY → Prop}
      {RH : Process QH ((ExtHide → Nat) × BH)}
      (obs_split : ∀ y xh, obsC (Sum.elim y xh) = wireObs (obsOuter y) xh)
      (tol_lifts : ∀ o xh al b d, tolOuter (o, al) d → tolC (wireObs o xh, b) d)
      (tol_admH : ∀ o al d, tolOuter (o, al) d → admH d)
      (simH : SubstrateLaxSim G_hide envHide admH RH πH σ MH)
      {simC : OpenSubLaxSim C tolC obsC RC πC drawQC σ MC (OpenComposition.SlackDist.max MY MH)
        (splitProj πY πH) (splitEpoch EpochY simH.EpochX) (splitEpochQ EpochQY simH.EpochQX)}
      {g : Nat → Nat → Nat} {i : Nat → Nat → Prop}
      (sub : SealTree Mstride stride_le simC g i)
      (drawModKeep : Nat → Nat)
      (drawModKeep_mono : ∀ {r₁ r₂ : Nat}, r₁ ≤ r₂ → drawModKeep r₁ ≤ drawModKeep r₂)
      (draw_lip_keep : ∀ t s q r k, simC.Epoch t s → MC.d (πC s) q ≤ r →
        distNat (C.drawExt s (Sum.inl k)) (drawQC q (Sum.inl k)) ≤ drawModKeep r)
      (drawModHide : Nat → Nat)
      (drawModHide_mono : ∀ {r₁ r₂ : Nat}, r₁ ≤ r₂ → drawModHide r₁ ≤ drawModHide r₂)
      (draw_lip_hide : ∀ t s q r j, simC.Epoch t s → MC.d (πC s) q ≤ r →
        distNat (C.drawExt s (Sum.inr j)) (drawQC q (Sum.inr j)) ≤ drawModHide r) :
      SealTree Mstride stride_le
        (OpenSubLaxSim.hideEnv obs_split tol_lifts tol_admH Mstride stride_le simH simC
          drawModKeep drawModKeep_mono draw_lip_keep drawModHide drawModHide_mono draw_lip_hide)
        (fun Δ ρ => CoreHelpers.natMax (g Δ ρ) (simH.gain Δ (drawModHide ρ)))
        (fun Δ ρ => i Δ ρ ∧
          Viability.iterMap (hideOneStepGainWith simH simC drawModHide ρ) (Mstride - 1) Δ ≤ ρ)

/-- **A sealing charged at its hidden sites only** (`SealTree.sealWith`): the sealing step of
`SealTree` for `OpenSubLaxSim.hideWith`, the hidden substrate charged `drawModHide`, at no world
draw. It is `SealTree.sealEnv` at `envHide := fun _ _ => 0` with that modulus, by its proof term;
`SealTree.seal` is its case at `drawModHide := simC.drawMod`. -/
theorem SealTree.sealWith {σ : Nat → Nat} {Mstride : Nat} {stride_le : ∀ k, σ (k + 1) - σ k ≤ Mstride}
    {S Obs ObsOuter Dist Int ExtKeep ExtHide QC BC QY QH BH : Type}
    {C : OpenComposition.OpenComponent S Obs Dist Int (Sum ExtKeep ExtHide)}
    {tolC : Obs × Bool → Dist → Prop} {obsC : (Sum ExtKeep ExtHide → Nat) → Obs}
    {obsOuter : (ExtKeep → Nat) → ObsOuter} {tolOuter : ObsOuter × Bool → Dist → Prop}
    {G_hide : ExtHide → (ExtHide → Nat) → Nat} {wireObs : ObsOuter → (ExtHide → Nat) → Obs}
    {RC : Process QC ((QY × QH) × BC)} {πC : S → QC}
    {drawQC : QC → Sum ExtKeep ExtHide → Nat} {MC : SlackDist QC} {MY : SlackDist QY}
    {MH : SlackDist QH} {πY : (ExtKeep → Nat) → QY} {πH : (ExtHide → Nat) → QH}
    {EpochY : Nat → (ExtKeep → Nat) → Prop} {EpochQY : Nat → QY → Prop}
    {RH : Process QH ((ExtHide → Nat) × BH)}
    (obs_split : ∀ y xh, obsC (Sum.elim y xh) = wireObs (obsOuter y) xh)
    (tol_lifts : ∀ o xh al b d, tolOuter (o, al) d → tolC (wireObs o xh, b) d)
    (simH : SubstrateLaxSim G_hide (fun (_ : Unit) (_ : ExtHide) => 0) (fun (_ : Unit) => True)
      RH πH σ MH)
    {simC : OpenSubLaxSim C tolC obsC RC πC drawQC σ MC (OpenComposition.SlackDist.max MY MH)
      (splitProj πY πH) (splitEpoch EpochY simH.EpochX) (splitEpochQ EpochQY simH.EpochQX)}
    {g : Nat → Nat → Nat} {i : Nat → Nat → Prop}
    (sub : SealTree Mstride stride_le simC g i)
    (drawModKeep : Nat → Nat)
    (drawModKeep_mono : ∀ {r₁ r₂ : Nat}, r₁ ≤ r₂ → drawModKeep r₁ ≤ drawModKeep r₂)
    (draw_lip_keep : ∀ t s q r k, simC.Epoch t s → MC.d (πC s) q ≤ r →
      distNat (C.drawExt s (Sum.inl k)) (drawQC q (Sum.inl k)) ≤ drawModKeep r)
    (drawModHide : Nat → Nat)
    (drawModHide_mono : ∀ {r₁ r₂ : Nat}, r₁ ≤ r₂ → drawModHide r₁ ≤ drawModHide r₂)
    (draw_lip_hide : ∀ t s q r j, simC.Epoch t s → MC.d (πC s) q ≤ r →
      distNat (C.drawExt s (Sum.inr j)) (drawQC q (Sum.inr j)) ≤ drawModHide r) :
    SealTree Mstride stride_le
      (OpenSubLaxSim.hideWith obs_split tol_lifts Mstride stride_le simH simC drawModKeep
        drawModKeep_mono draw_lip_keep drawModHide drawModHide_mono draw_lip_hide)
      (fun Δ ρ => CoreHelpers.natMax (g Δ ρ) (simH.gain Δ (drawModHide ρ)))
      (fun Δ ρ => i Δ ρ ∧
        Viability.iterMap (hideOneStepGainWith simH simC drawModHide ρ) (Mstride - 1) Δ ≤ ρ) :=
  .sealEnv (envHide := fun (_ : Dist) (_ : ExtHide) => 0) (admH := fun (_ : Dist) => True)
    obs_split tol_lifts (fun _ _ _ _ => trivial)
    (simH.drawShift (envDraw := fun (_ : Dist) (_ : ExtHide) => 0)
      (jointAdm := fun (_ : Dist) => True) 0 (fun _ _ _ => Nat.le_refl 0))
    sub drawModKeep drawModKeep_mono draw_lip_keep
    drawModHide drawModHide_mono draw_lip_hide


/-- **A sealing with no world draw on the hidden sites** (`SealTree.seal`): the earlier `seal`
constructor, now a theorem with its exact signature. It is `SealTree.sealEnv` at
`envHide := fun _ _ => 0`, with `simH.drawShift 0` and `tol_admH` trivial, by its proof term; its
sealed simulation `OpenSubLaxSim.hide` is that `hideEnv` by `hide`'s proof term, and the gain bound
and inner condition it records are `sealEnv`'s at `drawShift 0` up to `+ 0`. -/
theorem SealTree.seal {σ : Nat → Nat} {Mstride : Nat} {stride_le : ∀ k, σ (k + 1) - σ k ≤ Mstride}
    {S Obs ObsOuter Dist Int ExtKeep ExtHide QC BC QY QH BH : Type}
    {C : OpenComposition.OpenComponent S Obs Dist Int (Sum ExtKeep ExtHide)}
    {tolC : Obs × Bool → Dist → Prop} {obsC : (Sum ExtKeep ExtHide → Nat) → Obs}
    {obsOuter : (ExtKeep → Nat) → ObsOuter} {tolOuter : ObsOuter × Bool → Dist → Prop}
    {G_hide : ExtHide → (ExtHide → Nat) → Nat} {wireObs : ObsOuter → (ExtHide → Nat) → Obs}
    {RC : Process QC ((QY × QH) × BC)} {πC : S → QC}
    {drawQC : QC → Sum ExtKeep ExtHide → Nat} {MC : SlackDist QC} {MY : SlackDist QY}
    {MH : SlackDist QH} {πY : (ExtKeep → Nat) → QY} {πH : (ExtHide → Nat) → QH}
    {EpochY : Nat → (ExtKeep → Nat) → Prop} {EpochQY : Nat → QY → Prop}
    {RH : Process QH ((ExtHide → Nat) × BH)}
    (obs_split : ∀ y xh, obsC (Sum.elim y xh) = wireObs (obsOuter y) xh)
    (tol_lifts : ∀ o xh al b d, tolOuter (o, al) d → tolC (wireObs o xh, b) d)
    (simH : SubstrateLaxSim G_hide (fun (_ : Unit) (_ : ExtHide) => 0) (fun (_ : Unit) => True)
      RH πH σ MH)
    {simC : OpenSubLaxSim C tolC obsC RC πC drawQC σ MC (OpenComposition.SlackDist.max MY MH)
      (splitProj πY πH) (splitEpoch EpochY simH.EpochX) (splitEpochQ EpochQY simH.EpochQX)}
    {g : Nat → Nat → Nat} {i : Nat → Nat → Prop}
    (sub : SealTree Mstride stride_le simC g i)
    (drawModKeep : Nat → Nat)
    (drawModKeep_mono : ∀ {r₁ r₂ : Nat}, r₁ ≤ r₂ → drawModKeep r₁ ≤ drawModKeep r₂)
    (draw_lip_keep : ∀ t s q r k, simC.Epoch t s → MC.d (πC s) q ≤ r →
      distNat (C.drawExt s (Sum.inl k)) (drawQC q (Sum.inl k)) ≤ drawModKeep r) :
    SealTree Mstride stride_le
      (OpenSubLaxSim.hide obs_split tol_lifts Mstride stride_le simH simC drawModKeep
        drawModKeep_mono draw_lip_keep)
      (fun Δ ρ => CoreHelpers.natMax (g Δ ρ) (simH.gain Δ (simC.drawMod ρ)))
      (fun Δ ρ => i Δ ρ ∧ Viability.iterMap (hideOneStepGain simH simC ρ) (Mstride - 1) Δ ≤ ρ) :=
  SealTree.sealWith obs_split tol_lifts simH sub drawModKeep drawModKeep_mono draw_lip_keep
    simC.drawMod simC.drawMod_mono (fun t s q r j ep hd => simC.draw_lip t s q r (Sum.inr j) ep hd)
/-- **The gain bound of a tree** (`SealTree.gain_le`): for a tree `SealTree Mstride stride_le sim g
inner`, an outer radius `rY ≤ ρ` and the inner excursion condition `inner Δ ρ`, the gain of `sim`
at `(Δ, rY)` is at most `g Δ ρ`. Proved by induction over the tree: a leaf is `gain_mono`, a
product is `natMax_le_natMax`, and a sealing is `hide_gain_le` followed by the bound of the sealed
part at `ρ`. -/
theorem SealTree.gain_le {σ : Nat → Nat} {Mstride : Nat}
    {stride_le : ∀ k, σ (k + 1) - σ k ≤ Mstride} {S Obs Dist Int Ext QX QA BA : Type}
    {C : OpenComposition.OpenComponent S Obs Dist Int Ext}
    {tol : Obs × Bool → Dist → Prop} {obs : (Ext → Nat) → Obs} {RA : Process QA (QX × BA)}
    {πA : S → QA} {drawQA : QA → Ext → Nat} {MA : SlackDist QA} {MX : SlackDist QX}
    {πX : (Ext → Nat) → QX} {EpochX : Nat → (Ext → Nat) → Prop} {EpochQX : Nat → QX → Prop}
    {sim : OpenSubLaxSim C tol obs RA πA drawQA σ MA MX πX EpochX EpochQX}
    {g : Nat → Nat → Nat} {inner : Nat → Nat → Prop} (h : SealTree Mstride stride_le sim g inner) :
    ∀ {Δ ρ rY : Nat}, rY ≤ ρ → inner Δ ρ → sim.gain Δ rY ≤ g Δ ρ := by
  induction h with
  | leaf sim =>
    intro Δ ρ rY hY _
    exact sim.gain_mono (Nat.le_refl Δ) hY
  | pair _ _ ihA ihB =>
    intro Δ ρ rY hY hi
    exact natMax_le_natMax (ihA hY hi.1) (ihB hY hi.2)
  | sealEnv obs_split tol_lifts tol_admH simH _ drawModKeep drawModKeep_mono draw_lip_keep
      drawModHide drawModHide_mono draw_lip_hide ih =>
    intro Δ ρ rY hY hi
    exact Nat.le_trans
      (hide_gain_le obs_split tol_lifts tol_admH Mstride stride_le simH _ drawModKeep
        drawModKeep_mono draw_lip_keep drawModHide drawModHide_mono draw_lip_hide hY hi.2)
      (natMax_le_natMax (ih (Nat.le_refl ρ) hi.1) (Nat.le_refl _))

/-- **The closing condition at every depth** (`sealTree_closed_absorb`): for an open lax simulation
`simC` over the substrate simulation `simX` that is a tree of products and sealings
(`SealTree Mstride stride_le simC g inner`), the outer excursion bound (`excursion`: `Mstride - 1`
iterates of `closeOneStepGain simX simC` from `Δ` stay within `ρ`), the inner excursion conditions
of the tree (`hInner`) and one absorption condition in the tree's gain bound `g` (`absorb`) give
`α Δ + ε ≤ Δ` and `β Δ + η ≤ ρ` for the closed simulation `closed_laxSim`. Proved by
`SealTree.gain_le` for the component's gain and `gain_mono`, `drawMod_mono` for the substrate's. -/
theorem sealTree_closed_absorb {Ext Env QX BX S Obs Dist Int QC BC : Type}
    {G : Ext → (Ext → Nat) → Nat} {envDraw : Env → Ext → Nat} {jointAdm : Env → Prop}
    {RX : Process QX ((Ext → Nat) × BX)} {πX : (Ext → Nat) → QX} {σ : Nat → Nat}
    (strict_σ : Strict σ) (Mstride : Nat) (stride_le : ∀ k, σ (k + 1) - σ k ≤ Mstride)
    {MX : SlackDist QX}
    {C : OpenComposition.OpenComponent S Obs Dist Int Ext} {init : S}
    (c : OpenComposition.InterfaceContract C init) (obs : (Ext → Nat) → Obs)
    {RC : Process QC (QX × BC)} {πC : S → QC} {drawQ : QC → Ext → Nat} {MC : SlackDist QC}
    (channel : Bool → Nat → Env → Bool)
    (simX : SubstrateLaxSim G envDraw jointAdm RX πX σ MX)
    (simC : OpenSubLaxSim C c.tol obs RC πC drawQ σ MC MX πX simX.EpochX simX.EpochQX)
    {g : Nat → Nat → Nat} {inner : Nat → Nat → Prop} (hT : SealTree Mstride stride_le simC g inner)
    (Δ ρ : Nat)
    (excursion : Viability.iterMap (closeOneStepGain simX simC) (Mstride - 1) Δ ≤ ρ)
    (hInner : inner Δ ρ)
    (absorb : CoreHelpers.natMax (simX.gain Δ (simC.drawMod ρ)) (g Δ ρ) +
      CoreHelpers.natMax simX.ε simC.ε ≤ Δ) :
    let sim := closed_laxSim strict_σ Mstride stride_le c obs channel simX simC
    sim.α Δ + sim.ε ≤ Δ ∧ sim.β Δ + sim.η ≤ ρ := by
  intro sim
  have hBlock : closeBlockGain simX simC Mstride Δ ≤
      CoreHelpers.natMax (simX.gain Δ (simC.drawMod ρ)) (g Δ ρ) :=
    natMax_le_natMax (simX.gain_mono (Nat.le_refl Δ) (simC.drawMod_mono excursion))
      (hT.gain_le excursion hInner)
  exact ⟨Nat.le_trans (Nat.add_le_add_right hBlock _) absorb, Nat.add_le_add_right excursion 0⟩

/-- **A floor kernel at every depth** (`sealTree_closed_lax_kernel`): a component `C` with contract
`c` whose open lax simulation `simC` over the substrate simulation `simX` is a finite tree of
products and sealings (`hT`), closed over the substrate, has `Viability.Kernel` of
`P u ∧ c.K u.2` from `(x₀, init)`, given a macro certificate `certQ` of
`closedMacroProcess RX RC drawQ`, the outer excursion bound, the tree's inner excursion
conditions, one absorption condition in the gain bound `g` the tree computes, a margin giving
`P u` at every fine state whose macro value is within `ρ` of a guarded macro state, initial epochs
and `initQ`. `P` may read the state of every level, the hidden levels included, so one kernel
gives floors on all levels at once. Proved by `sealTree_closed_absorb`, which uses
`SealTree.gain_le` (proved by induction over the tree, with seal step `hide_gain_le`), followed by
`closed_lax_kernel_with`. At stride `1` both excursion conditions
reduce to `Δ ≤ ρ`. -/
theorem sealTree_closed_lax_kernel {Ext Env QX BX S Obs Dist Int QC BC : Type}
    {G : Ext → (Ext → Nat) → Nat} {envDraw : Env → Ext → Nat} {jointAdm : Env → Prop}
    {RX : Process QX ((Ext → Nat) × BX)} {πX : (Ext → Nat) → QX} {σ : Nat → Nat}
    (strict_σ : Strict σ) (Mstride : Nat) (stride_le : ∀ k, σ (k + 1) - σ k ≤ Mstride)
    {MX : SlackDist QX}
    {C : OpenComposition.OpenComponent S Obs Dist Int Ext} {init : S}
    (c : OpenComposition.InterfaceContract C init) (obs : (Ext → Nat) → Obs)
    {RC : Process QC (QX × BC)} {πC : S → QC} {drawQ : QC → Ext → Nat} {MC : SlackDist QC}
    (channel : Bool → Nat → Env → Bool)
    (simX : SubstrateLaxSim G envDraw jointAdm RX πX σ MX)
    (simC : OpenSubLaxSim C c.tol obs RC πC drawQ σ MC MX πX simX.EpochX simX.EpochQX)
    {g : Nat → Nat → Nat} {inner : Nat → Nat → Prop} (hT : SealTree Mstride stride_le simC g inner)
    {guardQ KQ : QX × QC → Prop}
    (certQ : Viability.Certificate (closedMacroProcess RX RC drawQ) guardQ KQ)
    (P : (Ext → Nat) × S → Prop) (Δ ρ : Nat)
    (excursion : Viability.iterMap (closeOneStepGain simX simC) (Mstride - 1) Δ ≤ ρ)
    (hInner : inner Δ ρ)
    (absorb : CoreHelpers.natMax (simX.gain Δ (simC.drawMod ρ)) (g Δ ρ) +
      CoreHelpers.natMax simX.ε simC.ε ≤ Δ)
    (margin : ∀ (q : QX × QC) (u : (Ext → Nat) × S), guardQ q →
      (OpenComposition.SlackDist.max MX MC).d (πX u.1, πC u.2) q ≤ ρ → P u)
    {x₀ : Ext → Nat} (epX₀ : simX.EpochX (σ 0) x₀) (epC₀ : simC.Epoch (σ 0) init)
    (initQ : KQ (πX x₀, πC init)) :
    Viability.Kernel (OpenComposition.closedProcess C c obs channel G envDraw jointAdm)
      (fun u => P u ∧ c.K u.2) (x₀, init) := by
  have hab := sealTree_closed_absorb strict_σ Mstride stride_le c obs channel simX simC hT Δ ρ
    excursion hInner absorb
  exact closed_lax_kernel_with strict_σ Mstride stride_le c obs channel simX simC certQ P Δ hab.1
    (fun q u hq hd => margin q u hq (Nat.le_trans hd hab.2)) epX₀ epC₀ initQ

/-! ## Depth 2: the sealed cluster beside an outer part, closed over the outer substrate -/

/-- **The closing condition at depth 2, in the inner moduli** (`hide_closed_absorb`): for the
sealed cluster `OpenSubLaxSim.hide .. simH simC ..` composed with any open lax simulation `simD`
over the outer substrate `simX` and closed by `closed_laxSim`, an outer excursion bound
(`excursionOuter`), an inner excursion bound (`excursionInner`; at stride `1` both reduce to
`Δ ≤ ρ`, since the `0`-th iterate is the identity) and one absorption condition in the moduli of
`simX`, `simC`, `simH` and `simD` (`absorb`) give `α Δ + ε ≤ Δ` and `β Δ + η ≤ ρ` for the closed
simulation `closed_laxSim`. Proved as `sealTree_closed_absorb` at the tree
`pair (seal (leaf simC)) (leaf simD)`. -/
theorem hide_closed_absorb
    {S Obs ObsOuter Dist Int ExtKeep ExtHide QC BC QY QH BH Env BX SD ObsD DistD IntD QD BD : Type}
    {G : ExtKeep → (ExtKeep → Nat) → Nat} {envDraw : Env → ExtKeep → Nat}
    {jointAdm : Env → Prop} {RX : Process QY ((ExtKeep → Nat) × BX)}
    {C : OpenComposition.OpenComponent S Obs Dist Int (Sum ExtKeep ExtHide)}
    {tolC : Obs × Bool → Dist → Prop} {obsC : (Sum ExtKeep ExtHide → Nat) → Obs}
    {obsOuter : (ExtKeep → Nat) → ObsOuter}
    {G_hide : ExtHide → (ExtHide → Nat) → Nat} {wireObs : ObsOuter → (ExtHide → Nat) → Obs}
    {σ : Nat → Nat} (strict_σ : Strict σ) (Mstride : Nat)
    (stride_le : ∀ k, σ (k + 1) - σ k ≤ Mstride)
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
    {initC : S} {xh₀ : ExtHide → Nat}
    (cH : OpenComposition.InterfaceContract (OpenComposition.OpenComponent.hide C G_hide wireObs)
      (initC, xh₀))
    (obs_split : ∀ y xh, obsC (Sum.elim y xh) = wireObs (obsOuter y) xh)
    (tol_lifts : ∀ o xh al b d, cH.tol (o, al) d → tolC (wireObs o xh, b) d)
    {D : OpenComposition.OpenComponent SD ObsD DistD IntD ExtKeep} {initD : SD}
    (cD : OpenComposition.InterfaceContract D initD) (obsD : (ExtKeep → Nat) → ObsD)
    {RD : Process QD (QY × BD)} {πD : SD → QD} {drawQD : QD → ExtKeep → Nat} {MD : SlackDist QD}
    (simD : OpenSubLaxSim D cD.tol obsD RD πD drawQD σ MD MY πY simX.EpochX simX.EpochQX)
    (channel : Bool → Nat → Env → Bool)
    (drawModKeep : Nat → Nat)
    (drawModKeep_mono : ∀ {r₁ r₂ : Nat}, r₁ ≤ r₂ → drawModKeep r₁ ≤ drawModKeep r₂)
    (draw_lip_keep : ∀ t s q r k, simC.Epoch t s → MC.d (πC s) q ≤ r →
      distNat (C.drawExt s (Sum.inl k)) (drawQC q (Sum.inl k)) ≤ drawModKeep r)
    (Δ ρ : Nat)
    (excursionOuter : Viability.iterMap
      (fun r => CoreHelpers.natMax (simX.β r (drawModKeep r + simD.drawMod r) + simX.η)
        (CoreHelpers.natMax (hideOneStepGain simH simC r r) (simD.β r r + simD.η)))
      (Mstride - 1) Δ ≤ ρ)
    (excursionInner : Viability.iterMap (hideOneStepGain simH simC ρ) (Mstride - 1) Δ ≤ ρ)
    (absorb :
      CoreHelpers.natMax (simX.gain Δ (drawModKeep ρ + simD.drawMod ρ))
        (CoreHelpers.natMax
          (CoreHelpers.natMax (simC.gain Δ ρ) (simH.gain Δ (simC.drawMod ρ)))
          (simD.gain Δ ρ)) +
      CoreHelpers.natMax simX.ε
        (CoreHelpers.natMax (CoreHelpers.natMax simC.ε simH.ε) simD.ε) ≤ Δ) :
    let sim := closed_laxSim strict_σ Mstride stride_le (OpenComposition.composeContract cH cD)
      (fun y => (obsOuter y, obsD y)) channel simX
      ((OpenSubLaxSim.hide obs_split tol_lifts Mstride stride_le simH simC drawModKeep
        drawModKeep_mono draw_lip_keep).compose simD)
    sim.α Δ + sim.ε ≤ Δ ∧ sim.β Δ + sim.η ≤ ρ := by
  intro sim
  let simO := OpenSubLaxSim.hide obs_split tol_lifts Mstride stride_le simH simC drawModKeep
    drawModKeep_mono draw_lip_keep
  have hOne : ∀ r, closeOneStepGain simX (simO.compose simD) r =
      CoreHelpers.natMax (simX.β r (drawModKeep r + simD.drawMod r) + simX.η)
        (CoreHelpers.natMax (hideOneStepGain simH simC r r) (simD.β r r + simD.η)) :=
    fun _ => rfl
  have hO : Viability.iterMap (closeOneStepGain simX (simO.compose simD)) (Mstride - 1) Δ ≤ ρ :=
    Nat.le_trans (Nat.le_of_eq (iterMap_congr hOne (Mstride - 1) Δ)) excursionOuter
  have hT : SealTree Mstride stride_le (simO.compose simD) _ _ :=
    .pair (.seal obs_split tol_lifts simH (.leaf simC) drawModKeep drawModKeep_mono draw_lip_keep)
      (.leaf simD)
  exact sealTree_closed_absorb strict_σ Mstride stride_le (OpenComposition.composeContract cH cD)
    (fun y => (obsOuter y, obsD y)) channel simX (simO.compose simD) hT Δ ρ hO
    ⟨⟨trivial, excursionInner⟩, trivial⟩ absorb

/-- **A floor kernel at depth 2** (`hide_closed_lax_kernel`): a cluster `C` with its own hidden
substrate `G_hide`, sealed by `OpenComponent.hide` and carrying a contract `cH`, composed with any
component `D` with contract `cD` and closed over the outer substrate `G`, has `Viability.Kernel`
of `P u ∧ (composeContract cH cD).K u.2` from `(y₀, ((initC, xh₀), initD))`, given the
lax simulations `simX` (outer substrate), `simH` (hidden substrate, with no environment draw),
`simC` (the cluster over both, read in halves) and `simD`, observations that split, tolerances
that lift, a macro certificate `certQ` of the depth-2 macro process, the two excursion bounds and
the absorption of `hide_closed_absorb`, a margin giving `P u` at every fine state whose macro value
is within `ρ` of a guarded macro state, initial epochs and `initQ`. `P` may read the hidden levels
`u.2.1.2`: the hidden floor comes from the margin, not from `cH`. `simD` may be a fold
`composeListSim`, so N outer parts are covered. One `σ` serves every level. Proved as
`sealTree_closed_lax_kernel` at `pair (seal (leaf simC)) (leaf simD)`; deeper trees are
`sealTree_closed_lax_kernel` itself. At stride `1` the two excursion bounds reduce to `Δ ≤ ρ`. -/
theorem hide_closed_lax_kernel
    {S Obs ObsOuter Dist Int ExtKeep ExtHide QC BC QY QH BH Env BX SD ObsD DistD IntD QD BD : Type}
    {G : ExtKeep → (ExtKeep → Nat) → Nat} {envDraw : Env → ExtKeep → Nat}
    {jointAdm : Env → Prop} {RX : Process QY ((ExtKeep → Nat) × BX)}
    {C : OpenComposition.OpenComponent S Obs Dist Int (Sum ExtKeep ExtHide)}
    {tolC : Obs × Bool → Dist → Prop} {obsC : (Sum ExtKeep ExtHide → Nat) → Obs}
    {obsOuter : (ExtKeep → Nat) → ObsOuter}
    {G_hide : ExtHide → (ExtHide → Nat) → Nat} {wireObs : ObsOuter → (ExtHide → Nat) → Obs}
    {σ : Nat → Nat} (strict_σ : Strict σ) (Mstride : Nat)
    (stride_le : ∀ k, σ (k + 1) - σ k ≤ Mstride)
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
    {initC : S} {xh₀ : ExtHide → Nat}
    (cH : OpenComposition.InterfaceContract (OpenComposition.OpenComponent.hide C G_hide wireObs)
      (initC, xh₀))
    (obs_split : ∀ y xh, obsC (Sum.elim y xh) = wireObs (obsOuter y) xh)
    (tol_lifts : ∀ o xh al b d, cH.tol (o, al) d → tolC (wireObs o xh, b) d)
    {D : OpenComposition.OpenComponent SD ObsD DistD IntD ExtKeep} {initD : SD}
    (cD : OpenComposition.InterfaceContract D initD) (obsD : (ExtKeep → Nat) → ObsD)
    {RD : Process QD (QY × BD)} {πD : SD → QD} {drawQD : QD → ExtKeep → Nat} {MD : SlackDist QD}
    (simD : OpenSubLaxSim D cD.tol obsD RD πD drawQD σ MD MY πY simX.EpochX simX.EpochQX)
    (channel : Bool → Nat → Env → Bool)
    (drawModKeep : Nat → Nat)
    (drawModKeep_mono : ∀ {r₁ r₂ : Nat}, r₁ ≤ r₂ → drawModKeep r₁ ≤ drawModKeep r₂)
    (draw_lip_keep : ∀ t s q r k, simC.Epoch t s → MC.d (πC s) q ≤ r →
      distNat (C.drawExt s (Sum.inl k)) (drawQC q (Sum.inl k)) ≤ drawModKeep r)
    {guardQ KQ : QY × ((QC × QH) × QD) → Prop}
    (certQ : Viability.Certificate
      (closedMacroProcess RX (pairPortProcess (sealedMacroProcess RC RH drawQC) RD)
        (fun q k => drawQC q.1.1 (Sum.inl k) + drawQD q.2 k)) guardQ KQ)
    (P : (ExtKeep → Nat) × ((S × (ExtHide → Nat)) × SD) → Prop)
    (Δ ρ : Nat)
    (excursionOuter : Viability.iterMap
      (fun r => CoreHelpers.natMax (simX.β r (drawModKeep r + simD.drawMod r) + simX.η)
        (CoreHelpers.natMax (hideOneStepGain simH simC r r) (simD.β r r + simD.η)))
      (Mstride - 1) Δ ≤ ρ)
    (excursionInner : Viability.iterMap (hideOneStepGain simH simC ρ) (Mstride - 1) Δ ≤ ρ)
    (absorb :
      CoreHelpers.natMax (simX.gain Δ (drawModKeep ρ + simD.drawMod ρ))
        (CoreHelpers.natMax
          (CoreHelpers.natMax (simC.gain Δ ρ) (simH.gain Δ (simC.drawMod ρ)))
          (simD.gain Δ ρ)) +
      CoreHelpers.natMax simX.ε
        (CoreHelpers.natMax (CoreHelpers.natMax simC.ε simH.ε) simD.ε) ≤ Δ)
    (margin : ∀ (q : QY × ((QC × QH) × QD)) (u : (ExtKeep → Nat) × ((S × (ExtHide → Nat)) × SD)),
      guardQ q →
      (OpenComposition.SlackDist.max MY
        (OpenComposition.SlackDist.max (OpenComposition.SlackDist.max MC MH) MD)).d
        (πY u.1, ((πC u.2.1.1, πH u.2.1.2), πD u.2.2)) q ≤ ρ →
      P u)
    {y₀ : ExtKeep → Nat} (epY₀ : simX.EpochX (σ 0) y₀) (epC₀ : simC.Epoch (σ 0) initC)
    (epH₀ : simH.EpochX (σ 0) xh₀) (epD₀ : simD.Epoch (σ 0) initD)
    (initQ : KQ (πY y₀, ((πC initC, πH xh₀), πD initD))) :
    Viability.Kernel
      (OpenComposition.closedProcess
        (OpenComposition.OpenComponent.compose (OpenComposition.OpenComponent.hide C G_hide wireObs) D)
        (OpenComposition.composeContract cH cD) (fun y => (obsOuter y, obsD y))
        channel G envDraw jointAdm)
      (fun u => P u ∧ (OpenComposition.composeContract cH cD).K u.2)
      (y₀, ((initC, xh₀), initD)) := by
  let simO := OpenSubLaxSim.hide obs_split tol_lifts Mstride stride_le simH simC drawModKeep
    drawModKeep_mono draw_lip_keep
  have hOne : ∀ r, closeOneStepGain simX (simO.compose simD) r =
      CoreHelpers.natMax (simX.β r (drawModKeep r + simD.drawMod r) + simX.η)
        (CoreHelpers.natMax (hideOneStepGain simH simC r r) (simD.β r r + simD.η)) :=
    fun _ => rfl
  have hO : Viability.iterMap (closeOneStepGain simX (simO.compose simD)) (Mstride - 1) Δ ≤ ρ :=
    Nat.le_trans (Nat.le_of_eq (iterMap_congr hOne (Mstride - 1) Δ)) excursionOuter
  have hT : SealTree Mstride stride_le (simO.compose simD) _ _ :=
    .pair (.seal obs_split tol_lifts simH (.leaf simC) drawModKeep drawModKeep_mono draw_lip_keep)
      (.leaf simD)
  exact sealTree_closed_lax_kernel strict_σ Mstride stride_le
    (OpenComposition.composeContract cH cD) (fun y => (obsOuter y, obsD y)) channel simX
    (simO.compose simD) hT certQ P Δ ρ hO ⟨⟨trivial, excursionInner⟩, trivial⟩ absorb margin epY₀
    ⟨⟨epC₀, epH₀⟩, epD₀⟩ initQ

/-! ## Witness `SealedPairWitness` -/

namespace SealedPairWitness

open CoupledSmallGainWitness ThreePartWitness

/-! ### Cells over a kept and a hidden site -/

/-- A cell with state `(u, phase)` over the sites `Sum.inl ()` (kept) and `Sum.inr ()` (hidden):
it reads the hidden level when `readsHidden`, else the kept level, moves to
`(u + min 240 read) / 3`, plus `1` under the disturbance `true`, and flips its phase; it draws
`u / k` on the kept site when `drawsKept` (else nothing), and `u / k`, plus `w` when the phase is
set, on the hidden site. -/
def cellComp (readsHidden drawsKept : Bool) (k w : Nat) :
    OpenComposition.OpenComponent (Nat × Bool) (Nat × Nat) Bool Empty (Sum Unit Unit) where
  next st oa d :=
    ((st.1 + CoreHelpers.natMin 240 (if readsHidden then oa.1.2 else oa.1.1)) / 3 +
      (if d then 1 else 0), !st.2)
  drawInt _ e := Empty.elim e
  drawExt st
    | .inl _ => if drawsKept then st.1 / k else 0
    | .inr _ => st.1 / k + (if st.2 then w else 0)
  emitAlarm _ _ := false
  silenceLoad _ := 0
  favours _ := False

theorem cellNext_le (readsHidden drawsKept : Bool) (k w : Nat) (st : Nat × Bool)
    (oa : (Nat × Nat) × Bool) (d : Bool) (hK : st.1 ≤ 121) :
    ((cellComp readsHidden drawsKept k w).next st oa d).1 ≤ 121 := by
  show (st.1 + CoreHelpers.natMin 240 (if readsHidden then oa.1.2 else oa.1.1)) / 3 +
    (if d then 1 else 0) ≤ 121
  have hsum : st.1 + CoreHelpers.natMin 240 (if readsHidden then oa.1.2 else oa.1.1) ≤ 361 :=
    Nat.add_le_add hK (CoreHelpers.natMin_le_left 240 _)
  have hq : (st.1 + CoreHelpers.natMin 240 (if readsHidden then oa.1.2 else oa.1.1)) / 3 ≤ 120 :=
    div_mono_nat hsum 3
  have hd : (if d then 1 else 0) ≤ 1 := by cases d <;> decide
  exact Nat.le_trans (Nat.add_le_add hq hd) (by decide)

/-- Draw caps of a cell inside `u ≤ 121`. -/
def cellCap (drawsKept : Bool) (k w : Nat) : Sum Unit Unit → Nat
  | .inl _ => if drawsKept then 121 / k else 0
  | .inr _ => 121 / k + w

theorem cellDraw_le_cap (readsHidden drawsKept : Bool) (k w : Nat) (st : Nat × Bool)
    (hK : st.1 ≤ 121) :
    ∀ s, (cellComp readsHidden drawsKept k w).drawExt st s ≤ cellCap drawsKept k w s
  | .inl _ => by
    cases drawsKept with
    | false => exact Nat.le_refl 0
    | true => exact div_mono_nat hK k
  | .inr _ => by
    show st.1 / k + (if st.2 then w else 0) ≤ 121 / k + w
    cases st.2 with
    | false => exact Nat.le_trans (div_mono_nat hK k) (Nat.le_add_right _ w)
    | true => exact Nat.add_le_add_right (div_mono_nat hK k) w

/-- Contract of a cell: every disturbance admitted, invariant `u ≤ 121`, draw caps `cellCap`. -/
def cellContract (readsHidden drawsKept : Bool) (k w : Nat) (init : Nat × Bool)
    (hInit : init.1 ≤ 121) :
    OpenComposition.InterfaceContract (cellComp readsHidden drawsKept k w) init where
  tol _ _ := True
  warnObs _ := False
  preCapInt e := Empty.elim e
  preCapExt := cellCap drawsKept k w
  postBudgetInt e := Empty.elim e
  postBudgetExt := cellCap drawsKept k w
  maxSilence := 0
  maxLag := 0
  K st := st.1 ≤ 121
  eta _ := 0
  init_in := hInit
  cert := Viability.certificate_disturbed_iff.mpr
    ⟨fun st hK =>
      ⟨fun e => Empty.elim e,
       cellDraw_le_cap readsHidden drawsKept k w st hK,
       Nat.le_refl 0,
       fun _ => ⟨False.elim, fun e => Empty.elim e,
         cellDraw_le_cap readsHidden drawsKept k w st hK⟩⟩,
     fun st m _ hK => cellNext_le readsHidden drawsKept k w st m.1 m.2 hK⟩
  eta_bound _ _ := Nat.le_refl 0
  emits_on_warn _ _ _ hw := False.elim hw
  eta_alarm_step _ _ _ _ _ pos := absurd pos (Nat.lt_irrefl 0)
  eta_alarm_zero _ _ _ _ _ _ := rfl

/-- A cell reads the kept and the hidden level. -/
def cellObs (z : Sum Unit Unit → Nat) : Nat × Nat := (z (Sum.inl ()), z (Sum.inr ()))

/-- Macro process of a cell: the phase and the disturbance are hidden. -/
def cellMacro (readsHidden : Bool) : Process Nat ((Nat × Nat) × Unit) where
  step q a q' := q' = (q + CoreHelpers.natMin 240 (if readsHidden then a.1.2 else a.1.1)) / 3

/-- Macro draw of a cell. -/
def cellDrawQ (drawsKept : Bool) (k : Nat) : Nat → Sum Unit Unit → Nat
  | q, .inl _ => if drawsKept then q / k else 0
  | q, .inr _ => q / k

theorem distNat_zero_right_le (w : Nat) : distNat w 0 ≤ w :=
  Nat.le_of_eq (show w - 0 + (0 - w) = w from
    congrArg (w - 0 + ·) (sub_eq_zero_of_le (Nat.zero_le w)))

/-- The coordinate a cell reads is within the split max metric's radius. -/
theorem cellRead_le (readsHidden : Bool) (z : Sum Unit Unit → Nat) (qX : Nat × Nat) (rX : Nat)
    (h : CoreHelpers.natMax (distNat (z (Sum.inl ())) qX.1) (distNat (z (Sum.inr ())) qX.2) ≤ rX) :
    distNat (if readsHidden then (cellObs z).2 else (cellObs z).1)
      (if readsHidden then qX.2 else qX.1) ≤ rX := by
  cases readsHidden with
  | false => exact Nat.le_trans (CoreHelpers.le_natMax_left _ _) h
  | true => exact Nat.le_trans (CoreHelpers.le_natMax_right _ _) h

/-- Open lax simulation of a cell onto `cellMacro` relative to a boundary read in halves:
gain `(r + rX + 2) / 3`, slack `ε := 1` from the disturbance, draw modulus
`(r + (k - 1)) / k + w`; every block has length `1`. -/
def cellSim (readsHidden drawsKept : Bool) (k w : Nat) (init : Nat × Bool) (hInit : init.1 ≤ 121) :
    OpenSubLaxSim (cellComp readsHidden drawsKept k w)
      (cellContract readsHidden drawsKept k w init hInit).tol cellObs (cellMacro readsHidden)
      Prod.fst (cellDrawQ drawsKept k) id SlackDist.nat
      (OpenComposition.SlackDist.max SlackDist.nat SlackDist.nat)
      (splitProj (fun x => x ()) (fun x => x ())) (splitEpoch epochX240 simX240.EpochX)
      (splitEpochQ epochQX240 simX240.EpochQX) where
  Epoch _ st := st.1 ≤ 121
  EpochQ _ q := q ≤ 121
  epoch_step _ st a s' ep _ hstep := by
    obtain ⟨_, rfl⟩ := hstep
    exact cellNext_le readsHidden drawsKept k w st (cellObs a.1, a.2.1) a.2.2 ep
  epoch_proj _ _ ep := ep
  gain r rX := (r + rX + 2) / 3
  gain_mono hr hrX := div_mono_nat (Nat.add_le_add_right (Nat.add_le_add hr hrX) 2) 3
  ε := 1
  β r rX := r + rX + 121
  β_mono hr hrX := Nat.add_le_add_right (Nat.add_le_add hr hrX) 121
  β_ge_left r rX := Nat.le_trans (Nat.le_add_right r rX) (Nat.le_add_right _ 121)
  η := 0
  drawMod r := (r + (k - 1)) / k + w
  drawMod_mono hr := Nat.add_le_add_right (div_mono_nat (Nat.add_le_add_right hr (k - 1)) k) _
  draw_lip _ st q r s _ hdist := by
    have hdm : distNat (st.1 / k) (q / k) ≤ (r + (k - 1)) / k :=
      Nat.le_trans (distNat_div_le st.1 q k)
        (div_mono_nat (Nat.add_le_add_right hdist (k - 1)) k)
    cases s with
    | inl _ =>
      show distNat (if drawsKept then st.1 / k else 0) (if drawsKept then q / k else 0) ≤
        (r + (k - 1)) / k + w
      cases drawsKept with
      | false => exact Nat.le_trans (Nat.le_of_eq (distNat_self 0)) (Nat.zero_le _)
      | true => exact Nat.le_trans hdm (Nat.le_add_right _ w)
    | inr _ =>
      show distNat (st.1 / k + (if st.2 then w else 0)) (q / k) ≤ (r + (k - 1)) / k + w
      cases st.2 with
      | false => exact Nat.le_trans hdm (Nat.le_add_right _ w)
      | true =>
        exact Nat.le_trans (distNat_add_le (st.1 / k) (q / k) w 0)
          (Nat.add_le_add hdm (distNat_zero_right_le w))
  sim_block k' st q qX r rX wd s' _ epQ _ d_le hw hlen tr := by
    have hw1 : wd.length = 1 := hlen.trans (succ_sub_self k')
    cases wd with
    | nil => exact absurd hw1.symm (Naturals.succ_ne_zero 0)
    | cons a rest =>
      cases rest with
      | cons _ _ => exact absurd (Nat.succ.inj hw1) (Naturals.succ_ne_zero _)
      | nil =>
        cases tr with
        | cons hstep htr =>
          cases htr with
          | nil =>
            obtain ⟨_, rfl⟩ := hstep
            have haX := (hw a (ListTests.mem_cons_iff.mpr (Or.inl rfl))).2
            have hmin : distNat
                (CoreHelpers.natMin 240 (if readsHidden then (cellObs a.1).2 else (cellObs a.1).1))
                (CoreHelpers.natMin 240 (if readsHidden then qX.2 else qX.1)) ≤ rX :=
              Nat.le_trans (distNat_natMin_const_le 240 _ _) (cellRead_le readsHidden a.1 qX rX haX)
            have hsum : distNat
                (st.1 + CoreHelpers.natMin 240
                  (if readsHidden then (cellObs a.1).2 else (cellObs a.1).1))
                (q + CoreHelpers.natMin 240 (if readsHidden then qX.2 else qX.1)) ≤ r + rX :=
              Nat.le_trans (distNat_add_le _ _ _ _) (Nat.add_le_add d_le hmin)
            have hdiv : distNat
                ((st.1 + CoreHelpers.natMin 240
                  (if readsHidden then (cellObs a.1).2 else (cellObs a.1).1)) / 3)
                ((q + CoreHelpers.natMin 240 (if readsHidden then qX.2 else qX.1)) / 3) ≤
                (r + rX + 2) / 3 :=
              Nat.le_trans (distNat_div_le _ _ 3) (div_mono_nat (Nat.add_le_add_right hsum 2) 3)
            have hQ' : (q + CoreHelpers.natMin 240 (if readsHidden then qX.2 else qX.1)) / 3 ≤ 121 :=
              Nat.le_trans
                (div_mono_nat (Nat.add_le_add epQ (CoreHelpers.natMin_le_left 240 _)) 3)
                (by decide)
            refine ⟨(), (q + CoreHelpers.natMin 240 (if readsHidden then qX.2 else qX.1)) / 3, rfl,
              hQ', ?_⟩
            show distNat
              ((st.1 + CoreHelpers.natMin 240
                (if readsHidden then (cellObs a.1).2 else (cellObs a.1).1)) / 3 +
                (if a.2.2 then 1 else 0))
              ((q + CoreHelpers.natMin 240 (if readsHidden then qX.2 else qX.1)) / 3) ≤
              (r + rX + 2) / 3 + 1
            cases a.2.2 with
            | false => exact Nat.le_trans hdiv (Nat.le_add_right _ 1)
            | true => exact Nat.le_trans (distNat_add_one _ _) (Nat.add_le_add_right hdiv 1)
  step_excursion _ st q _ r rX _ xSub al d s' ep _ epQ _ _ _ hstep := by
    obtain ⟨_, rfl⟩ := hstep
    exact Nat.le_trans
      (distNat_le_of_le (cellNext_le readsHidden drawsKept k w st (cellObs xSub, al) d ep) epQ)
      (Nat.le_trans (Nat.le_add_left 121 (r + rX)) (Nat.le_add_right _ 0))

/-- Kept-site draw modulus of a cell. -/
def cellKeepMod (drawsKept : Bool) (k r : Nat) : Nat := if drawsKept then (r + (k - 1)) / k else 0

theorem cellKeepMod_mono (drawsKept : Bool) (k : Nat) {r₁ r₂ : Nat} (h : r₁ ≤ r₂) :
    cellKeepMod drawsKept k r₁ ≤ cellKeepMod drawsKept k r₂ := by
  cases drawsKept with
  | false => exact Nat.le_refl 0
  | true => exact div_mono_nat (Nat.add_le_add_right h (k - 1)) k

theorem cellKeep_lip (readsHidden drawsKept : Bool) (k w : Nat) (st : Nat × Bool) (q r : Nat)
    (u : Unit) (hd : distNat st.1 q ≤ r) :
    distNat ((cellComp readsHidden drawsKept k w).drawExt st (Sum.inl u))
      (cellDrawQ drawsKept k q (Sum.inl u)) ≤ cellKeepMod drawsKept k r := by
  cases drawsKept with
  | false => exact Nat.le_of_eq (distNat_self 0)
  | true =>
    exact Nat.le_trans (distNat_div_le st.1 q k)
      (div_mono_nat (Nat.add_le_add_right hd (k - 1)) k)

/-! ### The cluster: two cells sealed with a hidden substrate of range 240 -/

/-- The cluster's two cells: `A` reads the hidden level and draws `u / 3` on both sites, plus the
phase weight `w` on the hidden site when its phase is set; `B` reads the kept level and draws
`u / 4` on the hidden site only. -/
def clusterComp (w : Nat) :
    OpenComposition.OpenComponent ((Nat × Bool) × (Nat × Bool)) ((Nat × Nat) × (Nat × Nat))
      (Bool × Bool) (Sum Empty Empty) (Sum Unit Unit) :=
  OpenComposition.OpenComponent.compose (cellComp true true 3 w) (cellComp false false 4 0)

def clusterContract (w : Nat) :
    OpenComposition.InterfaceContract (clusterComp w) ((92, false), (99, false)) :=
  OpenComposition.composeContract (cellContract true true 3 w (92, false) (by decide))
    (cellContract false false 4 0 (99, false) (by decide))

def clusterSim (w : Nat) :=
  (cellSim true true 3 w (92, false) (by decide)).compose
    (cellSim false false 4 0 (99, false) (by decide))

def clusterDrawQ (c : Nat × Nat) (s : Sum Unit Unit) : Nat :=
  cellDrawQ true 3 c.1 s + cellDrawQ false 4 c.2 s

def clusterKeepMod (r : Nat) : Nat := cellKeepMod true 3 r + cellKeepMod false 4 r

theorem clusterKeepMod_mono {r₁ r₂ : Nat} (h : r₁ ≤ r₂) : clusterKeepMod r₁ ≤ clusterKeepMod r₂ :=
  Nat.add_le_add (cellKeepMod_mono true 3 h) (cellKeepMod_mono false 4 h)

theorem clusterKeep_lip (w : Nat) :
    ∀ (t : Nat) (s : (Nat × Bool) × (Nat × Bool)) (q : Nat × Nat) (r : Nat) (k : Unit),
      (clusterSim w).Epoch t s →
      (OpenComposition.SlackDist.max SlackDist.nat SlackDist.nat).d (s.1.1, s.2.1) q ≤ r →
      distNat ((clusterComp w).drawExt s (Sum.inl k)) (clusterDrawQ q (Sum.inl k)) ≤
        clusterKeepMod r :=
  fun _ s q r k _ hd =>
    Nat.le_trans
      (distNat_add_le ((cellComp true true 3 w).drawExt s.1 (Sum.inl k))
        (cellDrawQ true 3 q.1 (Sum.inl k)) ((cellComp false false 4 0).drawExt s.2 (Sum.inl k))
        (cellDrawQ false 4 q.2 (Sum.inl k)))
      (Nat.add_le_add
        (cellKeep_lip true true 3 w s.1 q.1 r k
          (Nat.le_trans (CoreHelpers.le_natMax_left _ _) hd))
        (cellKeep_lip false false 4 0 s.2 q.2 r k
          (Nat.le_trans (CoreHelpers.le_natMax_right _ _) hd)))

/-- Both cells read the outer level and the hidden level. -/
def cellPairWire (o : Nat) (xh : Unit → Nat) : (Nat × Nat) × (Nat × Nat) :=
  ((o, xh ()), (o, xh ()))

theorem cluster_obs_split :
    ∀ (y xh : Unit → Nat),
      (fun x => (cellObs x, cellObs x)) (Sum.elim y xh) = cellPairWire (sgObs y) xh :=
  fun _ _ => rfl

/-- The sealed cluster's contract: invariant and caps only (`InterfaceContract.hide`). -/
def hiddenContract (w : Nat) :
    OpenComposition.InterfaceContract
      (OpenComposition.OpenComponent.hide (clusterComp w) G240 cellPairWire)
      (((92, false), (99, false)), fun _ => 185) :=
  OpenComposition.InterfaceContract.hide (clusterContract w) G240 cellPairWire (fun _ _ => True)
    (fun _ => False) (fun _ _ _ _ _ _ => ⟨trivial, trivial⟩) (fun _ _ h => h.elim) (fun _ => 185)

/-- The sealed cluster beside the part `partComp 10 false` of `ThreePartWitness`. -/
def sealedPairComp (w : Nat) :=
  OpenComposition.OpenComponent.compose
    (OpenComposition.OpenComponent.hide (clusterComp w) G240 cellPairWire) (partComp 10 false)

def sealedPairContract (w : Nat) :
    OpenComposition.InterfaceContract (sealedPairComp w)
      ((((92, false), (99, false)), fun _ => 185), (99, false)) :=
  OpenComposition.composeContract (hiddenContract w) (partContract 10 false (99, false) (by decide))

/-- The closed depth-2 system over the outer substrate of range 240. -/
def sealedPairProcess (w : Nat) :=
  OpenComposition.closedProcess (sealedPairComp w) (sealedPairContract w)
    (fun x => (sgObs x, sgObs x)) sgChannel G240 sgEnvDraw sgJointAdm

/-- The start: outer level `200`, cells `(92, false)` and `(99, false)`, hidden level `185`, the
outer part `(99, false)`. -/
def sealedStart : (Unit → Nat) × ((((Nat × Bool) × (Nat × Bool)) × (Unit → Nat)) × (Nat × Bool)) :=
  (fun _ => 200, ((((92, false), (99, false)), fun _ => 185), (99, false)))

/-- The depth-2 macro fixed point `(200; ((92, 99), 185), 99)`. -/
def sealedFix : Nat × (((Nat × Nat) × Nat) × Nat) := (200, (((92, 99), 185), 99))

theorem quint_eq {a b c d e : Nat} :
    ∀ (p : Nat × (((Nat × Nat) × Nat) × Nat)), p.1 = a → p.2.1.1.1 = b → p.2.1.1.2 = c →
      p.2.1.2 = d → p.2.2 = e → p = (a, (((b, c), d), e))
  | (_, (((_, _), _), _)), h1, h2, h3, h4, h5 => by subst h1 h2 h3 h4 h5; rfl

/-- One-point certificate of the depth-2 macro process at `sealedFix`: outer draw
`92 / 3 + 0 + 99 / 10 = 39` and `161 + 79 / 2 = 200`; hidden draw `92 / 3 + 99 / 4 = 54` and
`131 + 109 / 2 = 185`; `(92 + 185) / 3 = 92`; `(99 + 200) / 3 = 99`. The macro does not depend on
the phase weight. -/
def sealedPairCert : Viability.Certificate
    (closedMacroProcess RX240
      (pairPortProcess
        (sealedMacroProcess (pairPortProcess (cellMacro true) (cellMacro false)) RX240 clusterDrawQ)
        partMacro)
      (fun q k => clusterDrawQ q.1.1 (Sum.inl k) + partDrawQ 10 q.2 k))
    (fun q => q = sealedFix) (fun q => q = sealedFix) where
  within _ hK := hK
  closed q act q' step hK := by
    subst hK
    obtain ⟨hqX, ⟨⟨hqA, hqB⟩, hqH⟩, hqD⟩ := step
    change q'.1 = subStep240 (fun _ => 200)
      (fun k => clusterDrawQ (92, 99) (Sum.inl k) + partDrawQ 10 99 k) () at hqX
    change q'.2.1.1.1 = (92 + CoreHelpers.natMin 240 185) / 3 at hqA
    change q'.2.1.1.2 = (99 + CoreHelpers.natMin 240 200) / 3 at hqB
    change q'.2.1.2 = subStep240 (fun _ => 185) (fun k => clusterDrawQ (92, 99) (Sum.inr k)) ()
      at hqH
    change q'.2.2 = (99 + CoreHelpers.natMin 240 200) / 3 at hqD
    have eqX : q'.1 = 200 := Eq.trans hqX (by decide)
    have eqA : q'.2.1.1.1 = 92 := Eq.trans hqA (by decide)
    have eqB : q'.2.1.1.2 = 99 := Eq.trans hqB (by decide)
    have eqH : q'.2.1.2 = 185 := Eq.trans hqH (by decide)
    have eqD : q'.2.2 = 99 := Eq.trans hqD (by decide)
    exact quint_eq q' eqX eqA eqB eqH eqD

/-- The depth-2 closing condition at `Δ = ρ = 11` with stride `1`: kept draw modulus
`13 / 3 + 0 = 4`, outer part's `20 / 10 = 2`, outer gain `(11 + 6 + 1) / 2 = 9`; cluster draw
modulus `(13 / 3 + 2) + 14 / 4 = 9`, hidden gain `(11 + 9 + 1) / 2 = 10`; cell and part gains
`(11 + 11 + 2) / 3 = 8`; slack `1`; `10 + 1 ≤ 11`. The binding term is the hidden one. -/
theorem sealed_pair_absorb :
    CoreHelpers.natMax
        (simX240.gain 11 (clusterKeepMod 11 + (partSim 10 false (99, false) (by decide)).drawMod 11))
        (CoreHelpers.natMax
          (CoreHelpers.natMax ((clusterSim 2).gain 11 11)
            (simX240.gain 11 ((clusterSim 2).drawMod 11)))
          ((partSim 10 false (99, false) (by decide)).gain 11 11)) +
      CoreHelpers.natMax simX240.ε
        (CoreHelpers.natMax (CoreHelpers.natMax (clusterSim 2).ε simX240.ε)
          (partSim 10 false (99, false) (by decide)).ε) ≤ 11 := by
  decide

/-- The same condition at `Δ = ρ = 10` fails: the hidden term is `(10 + 9 + 1) / 2 + 1 = 11`. -/
theorem sealed_pair_absorb_fails_at_ten :
    ¬ (CoreHelpers.natMax
        (simX240.gain 10 (clusterKeepMod 10 + (partSim 10 false (99, false) (by decide)).drawMod 10))
        (CoreHelpers.natMax
          (CoreHelpers.natMax ((clusterSim 2).gain 10 10)
            (simX240.gain 10 ((clusterSim 2).drawMod 10)))
          ((partSim 10 false (99, false) (by decide)).gain 10 10)) +
      CoreHelpers.natMax simX240.ε
        (CoreHelpers.natMax (CoreHelpers.natMax (clusterSim 2).ε simX240.ε)
          (partSim 10 false (99, false) (by decide)).ε) ≤ 10) := by
  decide

/-- **A sealed pair of cells with its own hidden substrate, beside an outer part, keeps the outer
level at or above 189 and the hidden level at or above 174 forever** (`sealed_pair_lax_kernel`):
`hide_closed_lax_kernel` at `Δ = ρ = 11`, stride `1`, from `sealedStart` under every
disturbance of the two cells and the outer part. Both excursion premises are `Nat.le_refl 11`;
the hidden floor comes from the margin, since `hiddenContract` (`InterfaceContract.hide`) has none.
The theorem
applies here and is not needed: enumeration outside Lean finds 257 reachable states with least
outer level 199 and least hidden level 182. -/
theorem sealed_pair_lax_kernel :
    Viability.Kernel (sealedPairProcess 2)
      (fun u => OpenComposition.closedGuard (sealedPairComp 2) (sealedPairContract 2)
        (fun _ => 189) u ∧ ∀ k, 174 ≤ u.2.1.2 k) sealedStart :=
  fun u hu =>
    let h := hide_closed_lax_kernel strict_id 1 stride_id_le_one simX240 simX240 (clusterSim 2)
      (hiddenContract 2) cluster_obs_split (fun _ _ _ _ _ _ => ⟨trivial, trivial⟩)
      (partContract 10 false (99, false) (by decide)) sgObs
      (partSim 10 false (99, false) (by decide)) sgChannel clusterKeepMod
      clusterKeepMod_mono (clusterKeep_lip 2) sealedPairCert
      (fun u => (∀ k, 189 ≤ u.1 k) ∧ ∀ k, 174 ≤ u.2.1.2 k) 11 11
      (Nat.le_refl 11) (Nat.le_refl 11) sealed_pair_absorb
      (fun q u hq hd => by
        subst hq
        have hX : distNat (u.1 ()) 200 ≤ 11 := Nat.le_trans (CoreHelpers.le_natMax_left _ _) hd
        have hH : distNat (u.2.1.2 ()) 185 ≤ 11 :=
          Nat.le_trans (CoreHelpers.le_natMax_right _ _)
            (Nat.le_trans (CoreHelpers.le_natMax_left _ _)
              (Nat.le_trans (CoreHelpers.le_natMax_right _ _) hd))
        exact ⟨fun k => by cases k; exact le_sub_of_distNat_le (by decide : 11 ≤ 200) hX,
          fun k => by cases k; exact le_sub_of_distNat_le (by decide : 11 ≤ 185) hH⟩)
      (y₀ := fun _ => 200) (by decide : (200 : Nat) ≤ 240)
      ⟨(by decide : (92 : Nat) ≤ 121), (by decide : (99 : Nat) ≤ 121)⟩
      (by decide : (185 : Nat) ≤ 240) (by decide : (99 : Nat) ≤ 121) rfl u hu
    ⟨⟨h.1.1, (sealedPairContract 2).cert.within u.2 h.2⟩, h.1.2⟩

/-- The states after one and two undisturbed steps from `sealedStart` at phase weight `2`. -/
def sealedCourse₁ : (Unit → Nat) × ((((Nat × Bool) × (Nat × Bool)) × (Unit → Nat)) × (Nat × Bool)) :=
  (fun _ => 200, ((((92, true), (99, true)), fun _ => 185), (99, true)))

def sealedCourse₂ : (Unit → Nat) × ((((Nat × Bool) × (Nat × Bool)) × (Unit → Nat)) × (Nat × Bool)) :=
  (fun _ => 200, ((((92, false), (99, false)), fun _ => 184), (99, false)))

/-- **The hidden level moves**: from `sealedStart` with every disturbance off, the hidden level is
`184` after two steps (hidden draw `56` with the phase set), and the outer level is `200`. -/
theorem hidden_site_moves :
    ∃ u, Reach (sealedPairProcess 2) sealedStart u ∧ u.2.1.2 () = 184 ∧ u.1 () = 200 := by
  have adm : OpenComposition.closedAdm (sealedPairContract 2) sgJointAdm
      ((), ((false, false), false)) :=
    ⟨trivial, fun _ => ⟨trivial, trivial⟩⟩
  have e₁ : (sealedPairProcess 2).step sealedStart ((), ((false, false), false)) sealedCourse₁ :=
    ⟨adm, rfl⟩
  have e₂ : (sealedPairProcess 2).step sealedCourse₁ ((), ((false, false), false))
      sealedCourse₂ :=
    ⟨adm, rfl⟩
  exact ⟨sealedCourse₂, ⟨_, .cons e₁ (.cons e₂ (.nil _))⟩, rfl, rfl⟩

/-! ### Contrast: the hidden phase weight raised from 2 to 30 -/

/-- **With the hidden phase weight 30 the depth-2 condition fails at every radius `Δ ≤ 17`**
(`heavy_phase_absorb_fails`): for `clusterSim 30`, the same outer substrate, hidden substrate,
kept modulus and outer part, no `ρ` satisfies `hide_closed_lax_kernel`'s `absorb` at any
`Δ ≤ 17`. The hidden term alone, `(Δ + clusterSim 30 .drawMod ρ + 1) / 2` with the cluster's draw
modulus at least `30`, plus the slack `1`, exceeds `Δ`. The macro process and `sealedPairCert`
are unchanged: they do not depend on the phase weight. The condition at `ρ = Δ` fails at every
`Δ ≤ 77` and holds at `78`: `SealedStrideWitness.heavy_phase_coarse_threshold` in
`StridedLaxComposition` states this for the closing read in blocks at every block length, which at
drift `0` is the same condition by `sealTree_coarsened_absorb_iff`. From computation, not Lean: the
hidden floor `185 - Δ` there would be `107`; no kernel at weight `30` is built. -/
theorem heavy_phase_absorb_fails :
    ∀ Δ ρ : Nat, Δ ≤ 17 →
      ¬ (CoreHelpers.natMax
          (simX240.gain Δ (clusterKeepMod ρ + (partSim 10 false (99, false) (by decide)).drawMod ρ))
          (CoreHelpers.natMax
            (CoreHelpers.natMax ((clusterSim 30).gain Δ ρ)
              (simX240.gain Δ ((clusterSim 30).drawMod ρ)))
            ((partSim 10 false (99, false) (by decide)).gain Δ ρ)) +
        CoreHelpers.natMax simX240.ε
          (CoreHelpers.natMax (CoreHelpers.natMax (clusterSim 30).ε simX240.ε)
            (partSim 10 false (99, false) (by decide)).ε) ≤ Δ) := by
  intro Δ ρ hΔ hle
  have hε : 1 ≤ CoreHelpers.natMax simX240.ε
      (CoreHelpers.natMax (CoreHelpers.natMax (clusterSim 30).ε simX240.ε)
        (partSim 10 false (99, false) (by decide)).ε) := by
    decide
  have hH : simX240.gain Δ ((clusterSim 30).drawMod ρ) + 1 ≤ Δ :=
    Nat.le_trans
      (Nat.add_le_add
        (Nat.le_trans (CoreHelpers.le_natMax_right _ _)
          (Nat.le_trans (CoreHelpers.le_natMax_left _ _) (CoreHelpers.le_natMax_right _ _)))
        hε)
      hle
  change (Δ + (clusterSim 30).drawMod ρ + 1) / 2 + 1 ≤ Δ at hH
  have h30 : 30 ≤ (clusterSim 30).drawMod ρ := by
    show 30 ≤ ((ρ + (3 - 1)) / 3 + 30) + ((ρ + (4 - 1)) / 4 + 0)
    exact Nat.le_trans (Nat.le_add_left 30 _) (Nat.le_add_right _ _)
  have hD : Δ ≤ (clusterSim 30).drawMod ρ + 1 :=
    Nat.le_trans hΔ (Nat.le_trans (by decide : 17 ≤ 30 + 1) (Nat.add_le_add_right h30 1))
  have hlow : Δ * 2 ≤ Δ + (clusterSim 30).drawMod ρ + 1 := by
    calc Δ * 2 = 2 * Δ := (two_mul_eq_mul_two Δ).symm
      _ = Δ + Δ := Naturals.two_mul Δ
      _ ≤ Δ + ((clusterSim 30).drawMod ρ + 1) := Nat.add_le_add_left hD Δ
      _ = Δ + (clusterSim 30).drawMod ρ + 1 := (Nat.add_assoc _ _ 1).symm
  have hdiv : Δ ≤ (Δ + (clusterSim 30).drawMod ρ + 1) / 2 :=
    Nat.le_trans
      (Nat.le_of_eq (CoreHelpers.div_mul_add_rem (by decide : 0 < 2) (by decide : 0 < 2) Δ).symm)
      (div_mono_nat hlow 2)
  exact Nat.lt_irrefl Δ (Nat.le_trans (Nat.add_le_add_right hdiv 1) hH)

/-- The states after one to four undisturbed steps from `sealedStart` at phase weight `30`. -/
def heavyCourse₁ : (Unit → Nat) × ((((Nat × Bool) × (Nat × Bool)) × (Unit → Nat)) × (Nat × Bool)) :=
  (fun _ => 200, ((((92, true), (99, true)), fun _ => 185), (99, true)))

def heavyCourse₂ : (Unit → Nat) × ((((Nat × Bool) × (Nat × Bool)) × (Unit → Nat)) × (Nat × Bool)) :=
  (fun _ => 200, ((((92, false), (99, false)), fun _ => 170), (99, false)))

def heavyCourse₃ : (Unit → Nat) × ((((Nat × Bool) × (Nat × Bool)) × (Unit → Nat)) × (Nat × Bool)) :=
  (fun _ => 200, ((((87, true), (99, true)), fun _ => 178), (99, true)))

def heavyCourse₄ : (Unit → Nat) × ((((Nat × Bool) × (Nat × Bool)) × (Unit → Nat)) × (Nat × Bool)) :=
  (fun _ => 201, ((((88, false), (99, false)), fun _ => 167), (99, false)))

/-- **With the hidden phase weight 30 the hidden level leaves while the outer level rises**
(`heavy_phase_leaves`): from `sealedStart` with every disturbance off, after four steps the hidden
level is `167` and the outer level `201` (hidden draws `84` and `83` with the phase set). Since
`167 < 185 - Δ` for every `Δ ≤ 17` and the outer level stays at or above `200` on this course, the
failure is not visible from the outer floor. -/
theorem heavy_phase_leaves :
    ∃ u, Reach (sealedPairProcess 30) sealedStart u ∧ u.2.1.2 () = 167 ∧ u.1 () = 201 := by
  have adm : OpenComposition.closedAdm (sealedPairContract 30) sgJointAdm
      ((), ((false, false), false)) :=
    ⟨trivial, fun _ => ⟨trivial, trivial⟩⟩
  have e₁ : (sealedPairProcess 30).step sealedStart ((), ((false, false), false)) heavyCourse₁ :=
    ⟨adm, rfl⟩
  have e₂ : (sealedPairProcess 30).step heavyCourse₁ ((), ((false, false), false))
      heavyCourse₂ :=
    ⟨adm, rfl⟩
  have e₃ : (sealedPairProcess 30).step heavyCourse₂ ((), ((false, false), false))
      heavyCourse₃ :=
    ⟨adm, rfl⟩
  have e₄ : (sealedPairProcess 30).step heavyCourse₃ ((), ((false, false), false))
      heavyCourse₄ :=
    ⟨adm, rfl⟩
  exact ⟨heavyCourse₄, ⟨_, .cons e₁ (.cons e₂ (.cons e₃ (.cons e₄ (.nil _))))⟩, rfl, rfl⟩

end SealedPairWitness

/-! ## Witness `HiddenDrawWitness` -/

namespace HiddenDrawWitness

open CoupledSmallGainWitness ThreePartWitness SealedPairWitness

/-- The world's draw on the hidden site of the sealed cluster: `E` whenever cell `A`'s
disturbance is set, else `0`. The world sets that disturbance freely: the cluster's tolerance
admits every disturbance. -/
def envHideAt (E : Nat) (d : Bool × Bool) (_ : Unit) : Nat := if d.1 then E else 0

theorem envHideAt_le (E : Nat) :
    ∀ d, (fun (_ : Bool × Bool) => True) d → ∀ j, envHideAt E d j ≤ E
  | (true, _), _, _ => Nat.le_refl E
  | (false, _), _, _ => Nat.zero_le E

/-- The hidden substrate of range 240 with the world's draw `envHideAt E`: `simX240.drawShift E`,
gain `(rX + rH + E + 1) / 2`, `ε = 0`, the epochs of `simX240`. -/
def drawnSimH (E : Nat) :
    SubstrateLaxSim G240 (envHideAt E) (fun _ => True) RX240 (fun x => x ()) id SlackDist.nat :=
  simX240.drawShift E (envHideAt_le E)

/-- The sealed cluster's contract with the world's hidden draw: invariant and caps only
(`InterfaceContract.hideEnv`). -/
def envHiddenContract (E : Nat) :
    OpenComposition.InterfaceContract
      (OpenComposition.OpenComponent.hideEnv (clusterComp 2) G240 cellPairWire (envHideAt E))
      (((92, false), (99, false)), fun _ => 185) :=
  OpenComposition.InterfaceContract.hideEnv (clusterContract 2) G240 cellPairWire (envHideAt E)
    (fun _ _ => True) (fun _ => False) (fun _ _ _ _ _ _ => ⟨trivial, trivial⟩)
    (fun _ _ h => h.elim) (fun _ => 185)

/-- The sealed cluster with the world's hidden draw, beside the part `partComp 10 false`. -/
def envPairComp (E : Nat) :=
  OpenComposition.OpenComponent.compose
    (OpenComposition.OpenComponent.hideEnv (clusterComp 2) G240 cellPairWire (envHideAt E))
    (partComp 10 false)

def envPairContract (E : Nat) :
    OpenComposition.InterfaceContract (envPairComp E)
      ((((92, false), (99, false)), fun _ => 185), (99, false)) :=
  OpenComposition.composeContract (envHiddenContract E)
    (partContract 10 false (99, false) (by decide))

/-- The closed depth-2 system over the outer substrate of range 240, with the world's hidden
draw. -/
def envPairProcess (E : Nat) :=
  OpenComposition.closedProcess (envPairComp E) (envPairContract E)
    (fun x => (sgObs x, sgObs x)) sgChannel G240 sgEnvDraw sgJointAdm

/-- The sealed simulation of the cluster with the world's hidden draw (`OpenSubLaxSim.hideEnv`),
stride `1`; `tol_admH` is trivial since every disturbance is admitted. -/
def envSealSim (E : Nat) :=
  OpenSubLaxSim.hideEnv (tolOuter := (envHiddenContract E).tol) cluster_obs_split
    (fun _ _ _ _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ _ => trivial) 1 stride_id_le_one
    (drawnSimH E) (clusterSim 2) clusterKeepMod clusterKeepMod_mono (clusterKeep_lip 2)
    (clusterSim 2).drawMod (clusterSim 2).drawMod_mono
    (fun t s q r j ep hd => (clusterSim 2).draw_lip t s q r (Sum.inr j) ep hd)

/-- The depth-2 closing condition with the world's hidden draw `E = 12`, at `Δ = ρ = 39`, stride
`1`: outer gain `(39 + (13 + 4) + 1) / 2 = 28`; cell and part gains `(39 + 39 + 2) / 3 = 26`;
cluster draw modulus `(41 / 3 + 2) + 42 / 4 = 25`, hidden gain `(39 + (25 + 12) + 1) / 2 = 38`;
slack `1`; `38 + 1 ≤ 39`. The form is `sealed_pair_absorb`'s with `+ 12` in the hidden slot. -/
theorem env_pair_absorb :
    CoreHelpers.natMax
        (simX240.gain 39 (clusterKeepMod 39 + (partSim 10 false (99, false) (by decide)).drawMod 39))
        (CoreHelpers.natMax
          (CoreHelpers.natMax ((clusterSim 2).gain 39 39)
            (simX240.gain 39 ((clusterSim 2).drawMod 39 + 12)))
          ((partSim 10 false (99, false) (by decide)).gain 39 39)) +
      CoreHelpers.natMax simX240.ε
        (CoreHelpers.natMax (CoreHelpers.natMax (clusterSim 2).ε simX240.ε)
          (partSim 10 false (99, false) (by decide)).ε) ≤ 39 := by
  decide

/-- **A sealed pair whose hidden site the world draws on keeps the outer level at or above 161 and
the hidden level at or above 146 forever** (`env_pair_lax_kernel`): `sealTree_closed_lax_kernel`
at the tree `pair (sealEnv (leaf (clusterSim 2))) (leaf partSim)` with the hidden simulation
`drawnSimH 12 = simX240.drawShift 12`, at `Δ = ρ = 39`, stride `1`, from `sealedStart` under
every disturbance. The macro certificate is `sealedPairCert`, unchanged: the macro of `hideEnv` is
`sealedMacroProcess`, as for `hide`, and does not see the draw. Both excursion premises are
`Nat.le_refl 39`. The instance has stride `1` and every disturbance admitted, so the per-seal
excursion `+ E` inside `hideOneStepGain` and the premise `tol_admH` are proved, not exercised.
The theorem applies here and is not needed: enumeration outside Lean finds 1813 reachable states
with least outer level 199 and least hidden level 172. -/
theorem env_pair_lax_kernel :
    Viability.Kernel (envPairProcess 12)
      (fun u => OpenComposition.closedGuard (envPairComp 12) (envPairContract 12)
        (fun _ => 161) u ∧ ∀ k, 146 ≤ u.2.1.2 k) sealedStart :=
  fun u hu =>
    let simO := envSealSim 12
    let simD := partSim 10 false (99, false) (by decide)
    have hT : SealTree 1 stride_id_le_one (simO.compose simD) _ _ :=
      .pair
        (.sealEnv cluster_obs_split (fun _ _ _ _ _ _ => ⟨trivial, trivial⟩)
          (fun _ _ _ _ => trivial) (drawnSimH 12) (.leaf (clusterSim 2)) clusterKeepMod
          clusterKeepMod_mono (clusterKeep_lip 2) (clusterSim 2).drawMod (clusterSim 2).drawMod_mono
          (fun t s q r j ep hd => (clusterSim 2).draw_lip t s q r (Sum.inr j) ep hd))
        (.leaf simD)
    let h := sealTree_closed_lax_kernel strict_id 1 stride_id_le_one (envPairContract 12)
      (fun y => (sgObs y, sgObs y)) sgChannel simX240 (simO.compose simD) hT sealedPairCert
      (fun u => (∀ k, 161 ≤ u.1 k) ∧ ∀ k, 146 ≤ u.2.1.2 k) 39 39
      (Nat.le_refl 39) ⟨⟨trivial, Nat.le_refl 39⟩, trivial⟩ env_pair_absorb
      (fun q u hq hd => by
        subst hq
        have hX : distNat (u.1 ()) 200 ≤ 39 := Nat.le_trans (CoreHelpers.le_natMax_left _ _) hd
        have hH : distNat (u.2.1.2 ()) 185 ≤ 39 :=
          Nat.le_trans (CoreHelpers.le_natMax_right _ _)
            (Nat.le_trans (CoreHelpers.le_natMax_left _ _)
              (Nat.le_trans (CoreHelpers.le_natMax_right _ _) hd))
        exact ⟨fun k => by cases k; exact le_sub_of_distNat_le (by decide : 39 ≤ 200) hX,
          fun k => by cases k; exact le_sub_of_distNat_le (by decide : 39 ≤ 185) hH⟩)
      (x₀ := fun _ => 200) (by decide : (200 : Nat) ≤ 240)
      ⟨⟨⟨(by decide : (92 : Nat) ≤ 121), (by decide : (99 : Nat) ≤ 121)⟩,
        (by decide : (185 : Nat) ≤ 240)⟩, (by decide : (99 : Nat) ≤ 121)⟩ rfl u hu
    ⟨⟨h.1.1, (envPairContract 12).cert.within u.2 h.2⟩, h.1.2⟩

/-! ### Contrasts -/

/-- **With the world's hidden draw `E = 12` the depth-2 condition fails at every radius
`Δ ≤ 38`** (`env_pair_absorb_fails`): for every `ρ ≥ Δ`, the hidden term alone,
`(Δ + (clusterSim 2).drawMod ρ + 12 + 1) / 2`, plus the slack `1`, exceeds `Δ`; proved by the
monotonicity of the gain and the draw modulus in `ρ` and a table of the `39` values
`Δ < 39` at `ρ = Δ`, by `decide`. With `env_pair_absorb`, `39` is the least radius at which this
condition holds; without the draw `sealed_pair_absorb` holds at `11`. The certified floors drop
from `189` and `174` to `161` and `146`. -/
theorem env_pair_absorb_fails :
    ∀ Δ ρ : Nat, Δ ≤ ρ → Δ ≤ 38 →
      ¬ (CoreHelpers.natMax
          (simX240.gain Δ (clusterKeepMod ρ + (partSim 10 false (99, false) (by decide)).drawMod ρ))
          (CoreHelpers.natMax
            (CoreHelpers.natMax ((clusterSim 2).gain Δ ρ)
              (simX240.gain Δ ((clusterSim 2).drawMod ρ + 12)))
            ((partSim 10 false (99, false) (by decide)).gain Δ ρ)) +
        CoreHelpers.natMax simX240.ε
          (CoreHelpers.natMax (CoreHelpers.natMax (clusterSim 2).ε simX240.ε)
            (partSim 10 false (99, false) (by decide)).ε) ≤ Δ) := by
  intro Δ ρ hΔρ hΔ hle
  have hε : 1 ≤ CoreHelpers.natMax simX240.ε
      (CoreHelpers.natMax (CoreHelpers.natMax (clusterSim 2).ε simX240.ε)
        (partSim 10 false (99, false) (by decide)).ε) := by
    decide
  have hH : simX240.gain Δ ((clusterSim 2).drawMod ρ + 12) + 1 ≤ Δ :=
    Nat.le_trans
      (Nat.add_le_add
        (Nat.le_trans (CoreHelpers.le_natMax_right _ _)
          (Nat.le_trans (CoreHelpers.le_natMax_left _ _) (CoreHelpers.le_natMax_right _ _)))
        hε)
      hle
  have hMono : simX240.gain Δ ((clusterSim 2).drawMod Δ + 12) ≤
      simX240.gain Δ ((clusterSim 2).drawMod ρ + 12) :=
    simX240.gain_mono (Nat.le_refl Δ) (Nat.add_le_add_right ((clusterSim 2).drawMod_mono hΔρ) 12)
  have table : ∀ Δ, Δ < 39 → Δ < simX240.gain Δ ((clusterSim 2).drawMod Δ + 12) + 1 := by
    decide
  exact Nat.lt_irrefl Δ
    (Nat.lt_of_lt_of_le (table Δ (Nat.lt_succ_of_le hΔ))
      (Nat.le_trans (Nat.add_le_add_right hMono 1) hH))

/-- The states after one to four steps from `sealedStart` with the world's hidden draw `12`,
under the disturbance `((true, false), false)` at every step. -/
def envCourse₁ : (Unit → Nat) × ((((Nat × Bool) × (Nat × Bool)) × (Unit → Nat)) × (Nat × Bool)) :=
  (fun _ => 200, ((((93, true), (99, true)), fun _ => 179), (99, true)))

def envCourse₂ : (Unit → Nat) × ((((Nat × Bool) × (Nat × Bool)) × (Unit → Nat)) × (Nat × Bool)) :=
  (fun _ => 200, ((((91, false), (99, false)), fun _ => 175), (99, false)))

def envCourse₃ : (Unit → Nat) × ((((Nat × Bool) × (Nat × Bool)) × (Unit → Nat)) × (Nat × Bool)) :=
  (fun _ => 200, ((((89, true), (99, true)), fun _ => 174), (99, true)))

def envCourse₄ : (Unit → Nat) × ((((Nat × Bool) × (Nat × Bool)) × (Unit → Nat)) × (Nat × Bool)) :=
  (fun _ => 201, ((((88, false), (99, false)), fun _ => 173), (99, false)))

/-- **With the world's hidden draw the hidden level leaves while the outer level rises**
(`env_hidden_leaves`): from `sealedStart`, under the disturbance `((true, false), false)` at every
step, four steps reach a state whose hidden level is `173` and outer level `201`. The proof
passes through `envCourse₁` to `envCourse₃` (hidden levels `179`, `175`, `174`; outer level `200`
at each), each step checked by `rfl`; the statement gives only the end state. The hidden draws
`66`, `69`, `66`, `67`, each including the world's `12`, are computed by hand, outside Lean.
-/
theorem env_hidden_leaves :
    ∃ u, Reach (envPairProcess 12) sealedStart u ∧ u.2.1.2 () = 173 ∧ u.1 () = 201 := by
  have adm : OpenComposition.closedAdm (envPairContract 12) sgJointAdm
      ((), ((true, false), false)) :=
    ⟨trivial, fun _ => ⟨trivial, trivial⟩⟩
  have e₁ : (envPairProcess 12).step sealedStart ((), ((true, false), false)) envCourse₁ :=
    ⟨adm, rfl⟩
  have e₂ : (envPairProcess 12).step envCourse₁ ((), ((true, false), false)) envCourse₂ :=
    ⟨adm, rfl⟩
  have e₃ : (envPairProcess 12).step envCourse₂ ((), ((true, false), false)) envCourse₃ :=
    ⟨adm, rfl⟩
  have e₄ : (envPairProcess 12).step envCourse₃ ((), ((true, false), false)) envCourse₄ :=
    ⟨adm, rfl⟩
  exact ⟨envCourse₄, ⟨_, .cons e₁ (.cons e₂ (.cons e₃ (.cons e₄ (.nil _))))⟩, rfl, rfl⟩

/-- **The zero-draw hidden floor fails once the world draws** (`env_breaks_zero_floor`): the
hidden floor `174` that `sealed_pair_lax_kernel` certifies for the cluster without the world's
draw is not a kernel of the system with the draw `12`, by `env_hidden_leaves`; on that course the
outer level is `201`, so the loss is not visible from outside the seal. Outside Lean, `173` is
also below `182`, the least hidden level an enumeration finds for the undrawn system. -/
theorem env_breaks_zero_floor :
    ¬ Viability.Kernel (envPairProcess 12) (fun u => ∀ k, 174 ≤ u.2.1.2 k) sealedStart :=
  fun hK =>
    match env_hidden_leaves with
    | ⟨u, hr, hh, _⟩ =>
      absurd (hK u hr ()) (fun h174 => (by decide : ¬ (174 : Nat) ≤ 173) (hh ▸ h174))

end HiddenDrawWitness

/-! ## Witness `NestedCellsWitness` -/

namespace NestedCellsWitness

open CoupledSmallGainWitness ThreePartWitness

/-! ### One cell over its parent site and its own site -/

/-- The parent marker one level in: no site of the outer type `F` is the parent; the new site
`Sum.inr ()` is. -/
def nestInnerPar {F : Type} : Sum F Unit → Bool := Sum.elim (fun _ => false) (fun _ => true)

/-- A cell with state `u` over the sites `Sum F Unit` (the kept sites `F`, among them its parent
site, and its own site `Sum.inr ()`): it moves to `(u + min 240 read) / 3`, plus `1` under the
disturbance `true`, where `read` is its observation; on a kept site `e` it draws `u / 20` when `e`
is its parent (`isPar e`) and a constant `10` when `a` is set or `e` is its parent; on its own site
it draws `u / 3`, plus `u / 20` when `leaf`. -/
def nestCell (a leaf : Bool) {F : Type} (isPar : F → Bool) :
    OpenComposition.OpenComponent Nat Nat Bool Empty (Sum F Unit) where
  next u oa d := (u + CoreHelpers.natMin 240 oa.1) / 3 + (if d then 1 else 0)
  drawInt _ e := Empty.elim e
  drawExt u
    | .inl e => cond (isPar e) (u / 20) 0 + cond (a || isPar e) 10 0
    | .inr _ => u / 3 + cond leaf (u / 20) 0
  emitAlarm _ _ := false
  silenceLoad _ := 0
  favours _ := False

/-- A cell reads its parent site. -/
def nestCellObs {F : Type} (parF : F) (x : Sum F Unit → Nat) : Nat := x (Sum.inl parF)

theorem cond_le_cond (b : Bool) {x y : Nat} (h : x ≤ y) : cond b x 0 ≤ cond b y 0 := by
  cases b with
  | false => exact Nat.le_refl 0
  | true => exact h

theorem cond_le_self (b : Bool) (x : Nat) : cond b x 0 ≤ x := by
  cases b with
  | false => exact Nat.zero_le x
  | true => exact Nat.le_refl x

theorem cond_div_lip (b : Bool) (u q r k : Nat) (hd : distNat u q ≤ r) :
    distNat (cond b (u / k) 0) (cond b (q / k) 0) ≤ cond b ((r + (k - 1)) / k) 0 := by
  cases b with
  | false => exact Nat.le_of_eq (distNat_self 0)
  | true =>
    exact Nat.le_trans (distNat_div_le u q k) (div_mono_nat (Nat.add_le_add_right hd (k - 1)) k)

theorem nestCellNext_le (a leaf : Bool) {F : Type} (isPar : F → Bool) (u : Nat)
    (oa : Nat × Bool) (d : Bool) (hK : u ≤ 121) : (nestCell a leaf isPar).next u oa d ≤ 121 := by
  show (u + CoreHelpers.natMin 240 oa.1) / 3 + (if d then 1 else 0) ≤ 121
  have hsum : u + CoreHelpers.natMin 240 oa.1 ≤ 361 :=
    Nat.add_le_add hK (CoreHelpers.natMin_le_left 240 oa.1)
  have hq : (u + CoreHelpers.natMin 240 oa.1) / 3 ≤ 120 := div_mono_nat hsum 3
  have hd : (if d then 1 else 0) ≤ 1 := by cases d <;> decide
  exact Nat.le_trans (Nat.add_le_add hq hd) (by decide)

/-- Draw caps of a cell inside `u ≤ 121`. -/
def nestCellCap (a leaf : Bool) {F : Type} (isPar : F → Bool) : Sum F Unit → Nat
  | .inl e => cond (isPar e) (121 / 20) 0 + cond (a || isPar e) 10 0
  | .inr _ => 121 / 3 + cond leaf (121 / 20) 0

theorem nestCellDraw_le_cap (a leaf : Bool) {F : Type} (isPar : F → Bool) (u : Nat)
    (hK : u ≤ 121) : ∀ s, (nestCell a leaf isPar).drawExt u s ≤ nestCellCap a leaf isPar s
  | .inl e => by
    show cond (isPar e) (u / 20) 0 + cond (a || isPar e) 10 0 ≤
      cond (isPar e) (121 / 20) 0 + cond (a || isPar e) 10 0
    exact Nat.add_le_add_right (cond_le_cond (isPar e) (div_mono_nat hK 20)) _
  | .inr _ => by
    show u / 3 + cond leaf (u / 20) 0 ≤ 121 / 3 + cond leaf (121 / 20) 0
    exact Nat.add_le_add (div_mono_nat hK 3) (cond_le_cond leaf (div_mono_nat hK 20))

/-- Contract of a cell: every disturbance admitted, invariant `u ≤ 121`, caps `nestCellCap`. -/
def nestCellContract (a leaf : Bool) {F : Type} (isPar : F → Bool) (init : Nat)
    (hInit : init ≤ 121) : OpenComposition.InterfaceContract (nestCell a leaf isPar) init where
  tol _ _ := True
  warnObs _ := False
  preCapInt e := Empty.elim e
  preCapExt := nestCellCap a leaf isPar
  postBudgetInt e := Empty.elim e
  postBudgetExt := nestCellCap a leaf isPar
  maxSilence := 0
  maxLag := 0
  K u := u ≤ 121
  eta _ := 0
  init_in := hInit
  cert := Viability.certificate_disturbed_iff.mpr
    ⟨fun u hK =>
      ⟨fun e => Empty.elim e,
       nestCellDraw_le_cap a leaf isPar u hK,
       Nat.le_refl 0,
       fun _ => ⟨False.elim, fun e => Empty.elim e, nestCellDraw_le_cap a leaf isPar u hK⟩⟩,
     fun u m _ hK => nestCellNext_le a leaf isPar u m.1 m.2 hK⟩
  eta_bound _ _ := Nat.le_refl 0
  emits_on_warn _ _ _ hw := False.elim hw
  eta_alarm_step _ _ _ _ _ pos := absurd pos (Nat.lt_irrefl 0)
  eta_alarm_zero _ _ _ _ _ _ := rfl

/-- Macro process of a cell over an outer macro state `QYF × Nat` (the outer levels and its own
site): it reads its parent's macro value `parQ`; the disturbance and the constant draws are not
modelled. -/
def nestCellMacro (QYF : Type) (parQ : QYF → Nat) : Process Nat ((QYF × Nat) × Unit) where
  step q a q' := q' = (q + CoreHelpers.natMin 240 (parQ a.1.1)) / 3

/-- Macro draw of a cell: `q / 20` on its parent, `q / 3` (plus `q / 20` when `leaf`) on its own
site; the constant `10` is not in it. -/
def nestCellDrawQ (leaf : Bool) {F : Type} (isPar : F → Bool) : Nat → Sum F Unit → Nat
  | q, .inl e => cond (isPar e) (q / 20) 0
  | q, .inr _ => q / 3 + cond leaf (q / 20) 0

/-- Draw modulus of a cell. -/
def nestCellMod (r : Nat) : Nat := (r + 2) / 3 + (r + 19) / 20 + 10

theorem nestCellMod_mono {r₁ r₂ : Nat} (h : r₁ ≤ r₂) : nestCellMod r₁ ≤ nestCellMod r₂ :=
  Nat.add_le_add_right
    (Nat.add_le_add (div_mono_nat (Nat.add_le_add_right h 2) 3)
      (div_mono_nat (Nat.add_le_add_right h 19) 20)) 10

/-- The kept-site draw of a cell against its macro draw: `(r + 19) / 20` on its parent, plus the
constant `10` the macro omits. -/
theorem nestCellKeep_lip (a leaf : Bool) {F : Type} (isPar : F → Bool) (u q r : Nat) (e : F)
    (hd : distNat u q ≤ r) :
    distNat ((nestCell a leaf isPar).drawExt u (Sum.inl e)) (nestCellDrawQ leaf isPar q (Sum.inl e)) ≤
      cond (isPar e) ((r + 19) / 20) 0 + cond (a || isPar e) 10 0 :=
  Nat.le_trans
    (distNat_add_le (cond (isPar e) (u / 20) 0) (cond (isPar e) (q / 20) 0)
      (cond (a || isPar e) 10 0) 0)
    (Nat.add_le_add (cond_div_lip (isPar e) u q r 20 hd)
      (SealedPairWitness.distNat_zero_right_le _))

/-! ### The outer levels a cell reads -/

/-- The outer levels of a cell whose parent is the site `parF : F`: a macro state `QYF` with its
metric, projection and epochs, and the parent's macro value `parQ`, `1`-Lipschitz and read off
the projection. -/
structure NestOuter (F : Type) (parF : F) : Type 1 where
  QYF : Type
  MYF : SlackDist QYF
  πYF : (F → Nat) → QYF
  EpochYF : Nat → (F → Nat) → Prop
  EpochQYF : Nat → QYF → Prop
  parQ : QYF → Nat
  parQ_lip : ∀ x y, distNat (parQ x) (parQ y) ≤ MYF.d x y
  parQ_proj : ∀ y : F → Nat, parQ (πYF y) = y parF

/-- One level in: the outer levels together with the new site `Sum.inr ()`, which is the parent. -/
def NestOuter.inner {F : Type} {parF : F} (O : NestOuter F parF) :
    NestOuter (Sum F Unit) (Sum.inr ()) where
  QYF := O.QYF × Nat
  MYF := OpenComposition.SlackDist.max O.MYF SlackDist.nat
  πYF := splitProj O.πYF (fun z => z ())
  EpochYF := splitEpoch O.EpochYF epochX240
  EpochQYF := splitEpochQ O.EpochQYF epochQX240
  parQ := Prod.snd
  parQ_lip _ _ := CoreHelpers.le_natMax_right _ _
  parQ_proj _ := rfl

/-- The outermost level: the outer substrate of range 240 over `Unit`. -/
def nestTopOuter : NestOuter Unit () where
  QYF := Nat
  MYF := SlackDist.nat
  πYF := fun x => x ()
  EpochYF := epochX240
  EpochQYF := epochQX240
  parQ := id
  parQ_lip x y := Nat.le_refl (distNat x y)
  parQ_proj _ := rfl

/-- The parent's level is within the split metric's radius. -/
theorem NestOuter.read_le {F : Type} {parF : F} (O : NestOuter F parF) (x : Sum F Unit → Nat)
    (qX : O.QYF × Nat) (rX : Nat)
    (h : (OpenComposition.SlackDist.max O.MYF SlackDist.nat).d (splitProj O.πYF (fun z => z ()) x)
      qX ≤ rX) :
    distNat (x (Sum.inl parF)) (O.parQ qX.1) ≤ rX := by
  have h1 : distNat (O.parQ (O.πYF (fun k => x (Sum.inl k)))) (O.parQ qX.1) ≤ rX :=
    Nat.le_trans (O.parQ_lip _ _) (Nat.le_trans (CoreHelpers.le_natMax_left _ _) h)
  rw [O.parQ_proj] at h1
  exact h1

/-- Open lax simulation of a cell onto `nestCellMacro` relative to its outer levels: gain
`(r + rX + 2) / 3`, slack `ε := 1` from the disturbance, draw modulus `nestCellMod`; every block
has length `1`. -/
def nestCellSim (a leaf : Bool) {F : Type} (parF : F) (isPar : F → Bool) (O : NestOuter F parF) :
    OpenSubLaxSim (nestCell a leaf isPar) (nestCellContract a leaf isPar 100 (by decide)).tol
      (nestCellObs parF) (nestCellMacro O.QYF O.parQ) id (nestCellDrawQ leaf isPar) id SlackDist.nat
      (OpenComposition.SlackDist.max O.MYF SlackDist.nat) (splitProj O.πYF (fun z => z ()))
      (splitEpoch O.EpochYF epochX240) (splitEpochQ O.EpochQYF epochQX240) where
  Epoch _ u := u ≤ 121
  EpochQ _ q := q ≤ 121
  epoch_step _ u x u' ep _ hstep := by
    obtain ⟨_, rfl⟩ := hstep
    exact nestCellNext_le a leaf isPar u (nestCellObs parF x.1, x.2.1) x.2.2 ep
  epoch_proj _ _ ep := ep
  gain r rX := (r + rX + 2) / 3
  gain_mono hr hrX := div_mono_nat (Nat.add_le_add_right (Nat.add_le_add hr hrX) 2) 3
  ε := 1
  β r rX := r + rX + 121
  β_mono hr hrX := Nat.add_le_add_right (Nat.add_le_add hr hrX) 121
  β_ge_left r rX := Nat.le_trans (Nat.le_add_right r rX) (Nat.le_add_right _ 121)
  η := 0
  drawMod := nestCellMod
  drawMod_mono h := nestCellMod_mono h
  draw_lip _ u q r k _ hd := by
    cases k with
    | inl e =>
      exact Nat.le_trans (nestCellKeep_lip a leaf isPar u q r e hd)
        (Nat.add_le_add
          (Nat.le_trans (cond_le_self (isPar e) _) (Nat.le_add_left _ _))
          (cond_le_self _ 10))
    | inr _ =>
      show distNat (u / 3 + cond leaf (u / 20) 0) (q / 3 + cond leaf (q / 20) 0) ≤ nestCellMod r
      exact Nat.le_trans (distNat_add_le _ _ _ _)
        (Nat.le_trans (Nat.add_le_add (cond_div_lip true u q r 3 hd) (cond_div_lip leaf u q r 20 hd))
          (Nat.le_trans (Nat.add_le_add_left (cond_le_self leaf _) _) (Nat.le_add_right _ 10)))
  sim_block k' u q qX r rX w u' _ epQ _ d_le hw hlen tr := by
    have hw1 : w.length = 1 := hlen.trans (succ_sub_self k')
    cases w with
    | nil => exact absurd hw1.symm (Naturals.succ_ne_zero 0)
    | cons x rest =>
      cases rest with
      | cons _ _ => exact absurd (Nat.succ.inj hw1) (Naturals.succ_ne_zero _)
      | nil =>
        cases tr with
        | cons hstep htr =>
          cases htr with
          | nil =>
            obtain ⟨_, rfl⟩ := hstep
            have haX := (hw x (ListTests.mem_cons_iff.mpr (Or.inl rfl))).2
            have hread : distNat (nestCellObs parF x.1) (O.parQ qX.1) ≤ rX :=
              O.read_le x.1 qX rX haX
            have hmin : distNat (CoreHelpers.natMin 240 (nestCellObs parF x.1))
                (CoreHelpers.natMin 240 (O.parQ qX.1)) ≤ rX :=
              Nat.le_trans (distNat_natMin_const_le 240 _ _) hread
            have hsum : distNat (u + CoreHelpers.natMin 240 (nestCellObs parF x.1))
                (q + CoreHelpers.natMin 240 (O.parQ qX.1)) ≤ r + rX :=
              Nat.le_trans (distNat_add_le _ _ _ _) (Nat.add_le_add d_le hmin)
            have hdiv : distNat ((u + CoreHelpers.natMin 240 (nestCellObs parF x.1)) / 3)
                ((q + CoreHelpers.natMin 240 (O.parQ qX.1)) / 3) ≤ (r + rX + 2) / 3 :=
              Nat.le_trans (distNat_div_le _ _ 3) (div_mono_nat (Nat.add_le_add_right hsum 2) 3)
            have hQ' : (q + CoreHelpers.natMin 240 (O.parQ qX.1)) / 3 ≤ 121 :=
              Nat.le_trans
                (div_mono_nat (Nat.add_le_add epQ (CoreHelpers.natMin_le_left 240 _)) 3)
                (by decide)
            refine ⟨(), (q + CoreHelpers.natMin 240 (O.parQ qX.1)) / 3, rfl, hQ', ?_⟩
            show distNat ((u + CoreHelpers.natMin 240 (nestCellObs parF x.1)) / 3 +
                (if x.2.2 then 1 else 0))
              ((q + CoreHelpers.natMin 240 (O.parQ qX.1)) / 3) ≤ (r + rX + 2) / 3 + 1
            cases x.2.2 with
            | false => exact Nat.le_trans hdiv (Nat.le_add_right _ 1)
            | true => exact Nat.le_trans (distNat_add_one _ _) (Nat.add_le_add_right hdiv 1)
  step_excursion _ u q _ r rX _ xSub al d u' ep _ epQ _ _ _ hstep := by
    obtain ⟨_, rfl⟩ := hstep
    exact Nat.le_trans
      (distNat_le_of_le (nestCellNext_le a leaf isPar u (nestCellObs parF xSub, al) d ep) epQ)
      (Nat.le_trans (Nat.le_add_left 121 (r + rX)) (Nat.le_add_right _ 0))

/-! ### The nest: `m + 1` cells, each sealed with its own site one level up -/

/-- State of a nest of depth `m`: one cell at depth `0`; at depth `m + 1`, the nest of depth `m`
with its own site sealed beside one more cell. -/
def NestS : Nat → Type
  | 0 => Nat
  | m + 1 => (NestS m × (Unit → Nat)) × Nat

def NestObs : Nat → Type
  | 0 => Nat
  | _ + 1 => Nat × Nat

def NestDist : Nat → Type
  | 0 => Bool
  | m + 1 => NestDist m × Bool

def NestInt : Nat → Type
  | 0 => Empty
  | m + 1 => Sum (Sum (NestInt m) Unit) Empty

def NestQ : Nat → Type
  | 0 => Nat
  | m + 1 => (NestQ m × Nat) × Nat

def NestB : Nat → Type
  | 0 => Unit
  | m + 1 => (NestB m × Unit) × Unit

/-- What the nest of depth `m` reads, given its parent's level `o` and its own sealed level `xh`. -/
def nestWire (m : Nat) (o : Nat) (xh : Unit → Nat) : NestObs m :=
  match m with
  | 0 => o
  | _ + 1 => ((xh (), o) : Nat × Nat)

/-- What the nest of depth `m` reads of its boundary `Sum F Unit`. -/
def nestObs (m : Nat) {F : Type} (parF : F) (x : Sum F Unit → Nat) : NestObs m :=
  match m with
  | 0 => x (Sum.inl parF)
  | _ + 1 => ((x (Sum.inr ()), x (Sum.inl parF)) : Nat × Nat)

/-- The nest of depth `m` over the kept sites `F` and its own site: at depth `m + 1`, the nest of
depth `m` over `Sum F Unit` (its parent the new site `Sum.inr ()`) with its own site sealed by
`OpenComponent.hide` under `G240`, beside the cell whose own site is that new site. -/
def nestComp (a : Bool) (m : Nat) {F : Type} (isPar : F → Bool) :
    OpenComposition.OpenComponent (NestS m) (NestObs m) (NestDist m) (NestInt m) (Sum F Unit) :=
  match m with
  | 0 => nestCell a true isPar
  | m + 1 =>
    OpenComposition.OpenComponent.compose
      (OpenComposition.OpenComponent.hide (nestComp a m (F := Sum F Unit) nestInnerPar) G240
        (nestWire m))
      (nestCell a false isPar)

/-- The start: every cell at `100`, every sealed level at `201`. -/
def nestStart (m : Nat) : NestS m :=
  match m with
  | 0 => (100 : Nat)
  | m + 1 => (((nestStart m, fun _ => 201), (100 : Nat)) : (NestS m × (Unit → Nat)) × Nat)

/-- Contract of the nest: each sealing is `InterfaceContract.hide` with the tolerance that lifts
for every hidden level; every disturbance is admitted (`nestContract_tol`). -/
def nestContract (a : Bool) (m : Nat) {F : Type} (isPar : F → Bool) :
    OpenComposition.InterfaceContract (nestComp a m isPar) (nestStart m) :=
  match m with
  | 0 => nestCellContract a true isPar 100 (by decide)
  | m + 1 =>
    OpenComposition.composeContract
      (OpenComposition.InterfaceContract.hide (nestContract a m (F := Sum F Unit) nestInnerPar) G240
        (nestWire m)
        (fun oa d => ∀ xh b,
          (nestContract a m (F := Sum F Unit) nestInnerPar).tol (nestWire m oa.1 xh, b) d)
        (fun _ => False) (fun _ _ _ _ _ h => h _ _) (fun _ _ h => h.elim) (fun _ => 201))
      (nestCellContract a false isPar 100 (by decide))

theorem nestContract_tol (a : Bool) (m : Nat) :
    ∀ {F : Type} (isPar : F → Bool) (o : NestObs m × Bool) (d : NestDist m),
      (nestContract a m isPar).tol o d := by
  induction m with
  | zero => intro _ _ _ _; exact trivial
  | succ m ih => intro _ _ _ _; exact ⟨fun _ _ => ih nestInnerPar _ _, trivial⟩

/-- Macro draw of the nest. -/
def nestDrawQ (m : Nat) {F : Type} (isPar : F → Bool) : NestQ m → Sum F Unit → Nat :=
  match m with
  | 0 => nestCellDrawQ true isPar
  | m + 1 => fun (q : (NestQ m × Nat) × Nat) k =>
    nestDrawQ m (F := Sum F Unit) nestInnerPar q.1.1 (Sum.inl k) + nestCellDrawQ false isPar q.2 k

/-- Macro process of the nest over outer macro states `QYF × Nat`. -/
def nestMacro (m : Nat) {F : Type} (QYF : Type) (parQ : QYF → Nat) :
    Process (NestQ m) ((QYF × Nat) × NestB m) :=
  match m with
  | 0 => nestCellMacro QYF parQ
  | m + 1 =>
    pairPortProcess
      (sealedMacroProcess (nestMacro m (F := Sum F Unit) (QYF × Nat) Prod.snd) RX240
        (nestDrawQ m (F := Sum F Unit) nestInnerPar))
      (nestCellMacro QYF parQ)

def nestProj (m : Nat) : NestS m → NestQ m :=
  match m with
  | 0 => fun (u : Nat) => u
  | m + 1 => fun (s : (NestS m × (Unit → Nat)) × Nat) =>
    (((nestProj m s.1.1, s.1.2 ()), s.2) : (NestQ m × Nat) × Nat)

def nestMetric (m : Nat) : SlackDist (NestQ m) :=
  match m with
  | 0 => SlackDist.nat
  | m + 1 =>
    OpenComposition.SlackDist.max (OpenComposition.SlackDist.max (nestMetric m) SlackDist.nat)
      SlackDist.nat

/-- The macro fixed point: every cell at `100`, every sealed level at `201`. -/
def nestFix (m : Nat) : NestQ m :=
  match m with
  | 0 => (100 : Nat)
  | m + 1 => (((nestFix m, 201), 100) : (NestQ m × Nat) × Nat)

/-- Bound on the constant draws the nest of depth `m` leaves on a kept site, which its macro draw
omits: with `a` set each of its `m + 1` cells draws `10` on every kept site, `(m + 1) * 10`; without
it only its top cell draws `10`, on its parent (`b`). -/
def leakAt : Bool → Nat → Bool → Nat
  | true, m, _ => (m + 1) * 10
  | false, _, true => 10
  | false, _, false => 0

/-- The kept modulus supplied to each sealing. -/
def nestKeepMod (a : Bool) (m r : Nat) : Nat := (r + 19) / 20 + leakAt a m true

theorem nestKeepMod_mono (a : Bool) (m : Nat) {r₁ r₂ : Nat} (h : r₁ ≤ r₂) :
    nestKeepMod a m r₁ ≤ nestKeepMod a m r₂ :=
  Nat.add_le_add_right (div_mono_nat (Nat.add_le_add_right h 19) 20) _

theorem leakAt_zero_ge (a b : Bool) : cond (a || b) 10 0 ≤ leakAt a 0 b := by
  cases a <;> cases b <;> decide

theorem leakAt_step (a : Bool) (m : Nat) (b : Bool) (R : Nat) :
    (cond false R 0 + leakAt a m false) + (cond b R 0 + cond (a || b) 10 0) ≤
      cond b R 0 + leakAt a (m + 1) b := by
  cases a with
  | true =>
    have e1 : (m + 1 + 1) * 10 = (m + 1) * 10 + 10 := Nat.succ_mul (m + 1) 10
    show (0 + (m + 1) * 10) + (cond b R 0 + 10) ≤ cond b R 0 + (m + 1 + 1) * 10
    exact Nat.le_of_eq
      (((congrArg (· + (cond b R 0 + 10)) (Nat.zero_add ((m + 1) * 10))).trans
        (Nat.add_left_comm ((m + 1) * 10) (cond b R 0) 10)).trans
        (congrArg (cond b R 0 + ·) e1.symm))
  | false =>
    cases b with
    | true => exact Nat.le_of_eq (Nat.zero_add (R + 10))
    | false => exact Nat.le_refl 0

theorem leakAt_false_le_true (a : Bool) (m : Nat) : leakAt a m false ≤ leakAt a m true := by
  cases a with
  | true => exact Nat.le_refl _
  | false => exact Nat.zero_le 10

theorem keep_bound (a : Bool) (m : Nat) (b : Bool) (R : Nat) :
    cond b R 0 + leakAt a m b ≤ R + leakAt a m true := by
  cases b with
  | true => exact Nat.le_refl _
  | false => exact Nat.add_le_add (Nat.zero_le R) (leakAt_false_le_true a m)

/-- **The kept draw of the nest** (`nestKeep_lip`): on a kept site `e`, the nest of depth `m`
draws within `(r + 19) / 20` (when `e` is its parent) plus `leakAt a m (isPar e)` of its macro
draw, with its macro state within `r`. Proved by induction on the depth: the sealing passes kept
draws outward unchanged, the inner nest sees `e` as a kept site that is not its parent, and the
draws add (`distNat_add_le`). -/
theorem nestKeep_lip (a : Bool) (m : Nat) :
    ∀ {F : Type} (isPar : F → Bool) (s : NestS m) (q : NestQ m) (r : Nat) (e : F),
      (nestMetric m).d (nestProj m s) q ≤ r →
      distNat ((nestComp a m isPar).drawExt s (Sum.inl e)) (nestDrawQ m isPar q (Sum.inl e)) ≤
        cond (isPar e) ((r + 19) / 20) 0 + leakAt a m (isPar e) := by
  induction m with
  | zero =>
    intro _ isPar s q r e hd
    exact Nat.le_trans (nestCellKeep_lip a true isPar s q r e hd)
      (Nat.add_le_add_left (leakAt_zero_ge a (isPar e)) _)
  | succ m ih =>
    intro _ isPar s q r e hd
    have hIn := ih nestInnerPar s.1.1 q.1.1 r (Sum.inl e)
      (Nat.le_trans (CoreHelpers.le_natMax_left _ _)
        (Nat.le_trans (CoreHelpers.le_natMax_left _ _) hd))
    have hCell := nestCellKeep_lip a false isPar s.2 q.2 r e
      (Nat.le_trans (CoreHelpers.le_natMax_right _ _) hd)
    exact Nat.le_trans (distNat_add_le _ _ _ _)
      (Nat.le_trans (Nat.add_le_add hIn hCell) (leakAt_step a m (isPar e) ((r + 19) / 20)))

theorem nestKeep_lip_mod (a : Bool) (m : Nat) {F : Type} (isPar : F → Bool) (s : NestS m)
    (q : NestQ m) (r : Nat) (e : F) (hd : (nestMetric m).d (nestProj m s) q ≤ r) :
    distNat ((nestComp a m isPar).drawExt s (Sum.inl e)) (nestDrawQ m isPar q (Sum.inl e)) ≤
      nestKeepMod a m r :=
  Nat.le_trans (nestKeep_lip a m isPar s q r e hd) (keep_bound a m (isPar e) _)

/-- **The hidden-site modulus of the nest** (`nestHideMod`): what the nest of depth `m` draws on
its own site `Sum.inr ()` against its macro draw there. At depth `0` the leaf cell draws `u / 3 + u / 20`;
at depth `m + 1` the inner nest draws on that site, its parent, within `nestKeepMod a m r`, and
the top cell draws `u / 3`. The whole modulus `drawMod` also counts the kept sites, where the
cells draw their constant `10`. -/
def nestHideMod (a : Bool) (m r : Nat) : Nat :=
  match m with
  | 0 => (r + 2) / 3 + (r + 19) / 20
  | m + 1 => nestKeepMod a m r + (r + 2) / 3

theorem nestHideMod_mono (a : Bool) (m : Nat) {r₁ r₂ : Nat} (h : r₁ ≤ r₂) :
    nestHideMod a m r₁ ≤ nestHideMod a m r₂ := by
  cases m with
  | zero =>
    exact Nat.add_le_add (div_mono_nat (Nat.add_le_add_right h 2) 3)
      (div_mono_nat (Nat.add_le_add_right h 19) 20)
  | succ m =>
    exact Nat.add_le_add (nestKeepMod_mono a m h) (div_mono_nat (Nat.add_le_add_right h 2) 3)

/-- The leaf cell's draw on its own site: `u / 3 + u / 20` against `q / 3 + q / 20`. -/
theorem nestCellHide_lip (a : Bool) {F : Type} (isPar : F → Bool) (u q r : Nat) (j : Unit)
    (hd : distNat u q ≤ r) :
    distNat ((nestCell a true isPar).drawExt u (Sum.inr j)) (nestCellDrawQ true isPar q (Sum.inr j)) ≤
      (r + 2) / 3 + (r + 19) / 20 :=
  Nat.le_trans (distNat_add_le _ _ _ _)
    (Nat.add_le_add (cond_div_lip true u q r 3 hd) (cond_div_lip true u q r 20 hd))

/-- **The nest's draw on its own site** (`nestHide_lip`): within `nestHideMod a m r` of its macro
draw there, with its macro state within `r`. At depth `0` the leaf cell draws `u / 3 + u / 20`,
within `(r + 2) / 3 + (r + 19) / 20` (`nestCellHide_lip`). At depth `m + 1` the inner nest's kept
draw on its parent is within `nestKeepMod a m r` (`nestKeep_lip_mod`) and the top cell's draw
`u / 3` within `(r + 2) / 3`. -/
theorem nestHide_lip (a : Bool) (m : Nat) :
    ∀ {F : Type} (isPar : F → Bool) (s : NestS m) (q : NestQ m) (r : Nat) (j : Unit),
      (nestMetric m).d (nestProj m s) q ≤ r →
      distNat ((nestComp a m isPar).drawExt s (Sum.inr j)) (nestDrawQ m isPar q (Sum.inr j)) ≤
        nestHideMod a m r := by
  cases m with
  | zero =>
    intro _ isPar s q r _ hd
    exact nestCellHide_lip a isPar s q r _ hd
  | succ m =>
    intro F isPar s q r j hd
    have hIn := nestKeep_lip_mod a m (F := Sum F Unit) (nestInnerPar (F := F)) s.1.1 q.1.1 r
      (Sum.inr j)
      (Nat.le_trans (CoreHelpers.le_natMax_left _ _)
        (Nat.le_trans (CoreHelpers.le_natMax_left _ _) hd))
    have hd2 : distNat s.2 q.2 ≤ r := Nat.le_trans (CoreHelpers.le_natMax_right _ _) hd
    have hCell : distNat (s.2 / 3 + cond false (s.2 / 20) 0) (q.2 / 3 + cond false (q.2 / 20) 0) ≤
        (r + 2) / 3 :=
      Nat.le_trans (distNat_add_le _ _ _ _)
        (Nat.add_le_add (cond_div_lip true s.2 q.2 r 3 hd2) (cond_div_lip false s.2 q.2 r 20 hd2))
    exact Nat.le_trans (distNat_add_le _ _ _ _) (Nat.add_le_add hIn hCell)

/-- Without the leak, the hidden-site modulus at every depth is at most `(r + 19) / 20 + 10 + (r + 2) / 3`. -/
theorem nestHideMod_le (m : Nat) (r : Nat) :
    nestHideMod false m r ≤ nestKeepMod false 0 r + (r + 2) / 3 := by
  cases m with
  | zero =>
    show (r + 2) / 3 + (r + 19) / 20 ≤ ((r + 19) / 20 + 10) + (r + 2) / 3
    exact Nat.le_trans (Nat.le_of_eq (Nat.add_comm _ _))
      (Nat.add_le_add_right (Nat.le_add_right _ 10) _)
  | succ m => exact Nat.le_refl _

theorem nestObs_split (m : Nat) {F : Type} (parF : F) (y : F → Nat) (xh : Unit → Nat) :
    nestObs m parF (Sum.elim y xh) = nestWire m (y parF) xh := by
  cases m <;> rfl

/-- **The nest's open lax simulation** (`nestSim`): at depth `0` the cell's, at depth `m + 1` the
sealing `OpenSubLaxSim.hideWith` of the inner nest's simulation, charging the hidden substrate
`nestHideMod a m`, with the hidden substrate `simX240`,
stride `1` and kept modulus `nestKeepMod a m`, composed with the top cell's. -/
def nestSim (a : Bool) (m : Nat) {F : Type} (parF : F) (isPar : F → Bool) (O : NestOuter F parF) :
    OpenSubLaxSim (nestComp a m isPar) (nestContract a m isPar).tol (nestObs m parF)
      (nestMacro m (F := F) O.QYF O.parQ) (nestProj m) (nestDrawQ m isPar) id (nestMetric m)
      (OpenComposition.SlackDist.max O.MYF SlackDist.nat) (splitProj O.πYF (fun z => z ()))
      (splitEpoch O.EpochYF epochX240) (splitEpochQ O.EpochQYF epochQX240) :=
  match m with
  | 0 => nestCellSim a true parF isPar O
  | m + 1 =>
    (OpenSubLaxSim.hideWith
      (tolOuter := fun oa d => ∀ xh b,
        (nestContract a m (F := Sum F Unit) nestInnerPar).tol (nestWire m oa.1 xh, b) d)
      (nestObs_split m (Sum.inr ())) (fun _ _ _ _ _ h => h _ _) 1 stride_id_le_one simX240
      (nestSim a m (Sum.inr ()) nestInnerPar O.inner) (nestKeepMod a m) (nestKeepMod_mono a m)
      (fun _ s q r k _ hd => nestKeep_lip_mod a m nestInnerPar s q r k hd)
      (nestHideMod a m) (nestHideMod_mono a m)
      (fun _ s q r j _ hd => nestHide_lip a m nestInnerPar s q r j hd)).compose
      (nestCellSim a false parF isPar O)

/-- The gain bound of the nest's tree: the recursion of `SealTree` at `pair (sealWith ..) (leaf ..)`. -/
def nestG (a : Bool) (m : Nat) {F : Type} (parF : F) (isPar : F → Bool) (O : NestOuter F parF) :
    Nat → Nat → Nat :=
  match m with
  | 0 => (nestCellSim a true parF isPar O).gain
  | m + 1 => fun Δ ρ =>
    CoreHelpers.natMax
      (CoreHelpers.natMax (nestG a m (Sum.inr ()) nestInnerPar O.inner Δ ρ)
        (simX240.gain Δ (nestHideMod a m ρ)))
      ((nestCellSim a false parF isPar O).gain Δ ρ)

/-- The inner excursion conditions of the nest's tree. -/
def nestInner (a : Bool) (m : Nat) {F : Type} (parF : F) (O : NestOuter F parF) :
    Nat → Nat → Prop :=
  match m with
  | 0 => fun _ _ => True
  | m + 1 => fun Δ ρ =>
    (nestInner a m (Sum.inr ()) O.inner Δ ρ ∧
      Viability.iterMap
        (hideOneStepGainWith simX240 (nestSim a m (Sum.inr ()) nestInnerPar O.inner)
          (nestHideMod a m) ρ) (1 - 1) Δ ≤ ρ) ∧ True

/-- **The nest is a tree of products and sealings** (`nest_tree`): `SealTree` of `nestSim a m`
with gain bound `nestG a m` and inner conditions `nestInner a m`, by recursion on the depth,
`pair (sealWith .. (nest_tree a m ..) ..) (leaf _)`. -/
theorem nest_tree (a : Bool) (m : Nat) :
    ∀ {F : Type} (parF : F) (isPar : F → Bool) (O : NestOuter F parF),
      SealTree 1 stride_id_le_one (nestSim a m parF isPar O) (nestG a m parF isPar O)
        (nestInner a m parF O) := by
  induction m with
  | zero => intro _ _ _ _; exact .leaf _
  | succ m ih =>
    intro _ _ _ O
    exact .pair
      (.sealWith (nestObs_split m (Sum.inr ())) (fun _ _ _ _ _ h => h _ _) simX240
        (ih (Sum.inr ()) nestInnerPar O.inner) (nestKeepMod a m) (nestKeepMod_mono a m)
        (fun _ s q r k _ hd => nestKeep_lip_mod a m nestInnerPar s q r k hd)
        (nestHideMod a m) (nestHideMod_mono a m)
        (fun _ s q r j _ hd => nestHide_lip a m nestInnerPar s q r j hd))
      (.leaf _)

theorem nestSim_drawMod_le (m : Nat) :
    ∀ {F : Type} (parF : F) (isPar : F → Bool) (O : NestOuter F parF) (ρ : Nat),
      (nestSim false m parF isPar O).drawMod ρ ≤ nestKeepMod false 0 ρ + nestCellMod ρ := by
  cases m with
  | zero => intro _ _ _ _ ρ; exact Nat.le_add_left (nestCellMod ρ) _
  | succ m => intro _ _ _ _ _; exact Nat.le_refl _

theorem nestG_le (m : Nat) :
    ∀ {F : Type} (parF : F) (isPar : F → Bool) (O : NestOuter F parF) (Δ ρ : Nat),
      nestG false m parF isPar O Δ ρ ≤
        CoreHelpers.natMax ((Δ + ρ + 2) / 3)
          ((Δ + (nestKeepMod false 0 ρ + (ρ + 2) / 3) + 1) / 2) := by
  induction m with
  | zero => intro _ _ _ _ _ _; exact CoreHelpers.le_natMax_left _ _
  | succ m ih =>
    intro _ _ _ O Δ ρ
    exact CoreHelpers.natMax_le
      (CoreHelpers.natMax_le (ih (Sum.inr ()) nestInnerPar O.inner Δ ρ)
        (Nat.le_trans
          (div_mono_nat (Nat.add_le_add_right (Nat.add_le_add_left (nestHideMod_le m ρ) Δ) 1) 2)
          (CoreHelpers.le_natMax_right _ _)))
      (CoreHelpers.le_natMax_left _ _)

theorem nestInner_of_le (a : Bool) (m : Nat) :
    ∀ {F : Type} (parF : F) (O : NestOuter F parF) {Δ ρ : Nat},
      Δ ≤ ρ → nestInner a m parF O Δ ρ := by
  induction m with
  | zero => intro _ _ _ _ _ _; exact trivial
  | succ m ih =>
    intro _ _ O _ _ h
    exact ⟨⟨ih (Sum.inr ()) O.inner h, h⟩, trivial⟩

theorem nestSim_ε_le (a : Bool) (m : Nat) :
    ∀ {F : Type} (parF : F) (isPar : F → Bool) (O : NestOuter F parF),
      (nestSim a m parF isPar O).ε ≤ 1 := by
  induction m with
  | zero => intro _ _ _ _; exact Nat.le_refl 1
  | succ m ih =>
    intro _ _ _ O
    exact CoreHelpers.natMax_le
      (CoreHelpers.natMax_le (ih (Sum.inr ()) nestInnerPar O.inner) (Nat.zero_le 1))
      (Nat.le_refl 1)

theorem nestStart_epoch (a : Bool) (m : Nat) :
    ∀ {F : Type} (parF : F) (isPar : F → Bool) (O : NestOuter F parF) (t : Nat),
      (nestSim a m parF isPar O).Epoch t (nestStart m) := by
  induction m with
  | zero => intro _ _ _ _ _; exact (by decide : (100 : Nat) ≤ 121)
  | succ m ih =>
    intro _ _ _ O t
    exact ⟨⟨ih (Sum.inr ()) nestInnerPar O.inner t, (by decide : (201 : Nat) ≤ 240)⟩,
      (by decide : (100 : Nat) ≤ 121)⟩

theorem nestProj_start (m : Nat) : nestProj m (nestStart m) = nestFix m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    exact congrArg (fun z => (((z, (201 : Nat)), (100 : Nat)) : (NestQ m × Nat) × Nat)) ih

theorem nestDrawQ_kept (m : Nat) :
    ∀ {F : Type} (isPar : F → Bool) (e : F),
      nestDrawQ m isPar (nestFix m) (Sum.inl e) = cond (isPar e) 5 0 := by
  induction m with
  | zero => intro _ _ _; rfl
  | succ m ih =>
    intro _ isPar e
    exact (congrArg (· + cond (isPar e) ((100 : Nat) / 20) 0) (ih nestInnerPar (Sum.inl e))).trans
      (Nat.zero_add _)

theorem nestDrawQ_own (m : Nat) :
    ∀ {F : Type} (isPar : F → Bool), nestDrawQ m isPar (nestFix m) (Sum.inr ()) = 38 := by
  cases m with
  | zero => intro _ _; rfl
  | succ m =>
    intro _ isPar
    exact (congrArg (· + nestCellDrawQ false isPar (100 : Nat) (Sum.inr ()))
      (nestDrawQ_kept m nestInnerPar (Sum.inr ()))).trans rfl

/-- One step of the substrate of range 240 at the one site reads the level and the draw there. -/
theorem subStep240_congr {x x' h h' : Unit → Nat} (hx : x () = x' ()) (hh : h () = h' ()) :
    subStep240 x h () = subStep240 x' h' () := by
  show x () - h () + (240 - (x () - h ())) / 2 = x' () - h' () + (240 - (x' () - h' ())) / 2
  rw [hx, hh]

theorem triple_eq {A : Type} {a : A} {b c : Nat} :
    ∀ (p : (A × Nat) × Nat), p.1.1 = a → p.1.2 = b → p.2 = c → p = ((a, b), c)
  | ((_, _), _), h1, h2, h3 => by subst h1 h2 h3; rfl

theorem top_eq {A : Type} {x : Nat} {a : A} {b c : Nat} :
    ∀ (p : Nat × ((A × Nat) × Nat)), p.1 = x → p.2.1.1 = a → p.2.1.2 = b → p.2.2 = c →
      p = (x, ((a, b), c))
  | (_, ((_, _), _)), h1, h2, h3, h4 => by subst h1 h2 h3 h4; rfl

/-- The nest's macro process keeps its fixed point while its parent's macro value is `201`: each
cell `(100 + 201) / 3 = 100`, each sealed level `201` under the draw `38`. -/
theorem nestMacro_fix (m : Nat) :
    ∀ {F : Type} (QYF : Type) (parQ : QYF → Nat) (qY : QYF) (b : NestB m) (q' : NestQ m),
      parQ qY = 201 → (nestMacro m (F := F) QYF parQ).step (nestFix m) ((qY, 201), b) q' →
        q' = nestFix m := by
  have h100 : (100 + CoreHelpers.natMin 240 201) / 3 = (100 : Nat) := by decide
  induction m with
  | zero =>
    intro _ _ parQ qY _ q' hp hstep
    change q' = (100 + CoreHelpers.natMin 240 (parQ qY)) / 3 at hstep
    rw [hp] at hstep
    exact hstep.trans h100
  | succ m ih =>
    intro F QYF parQ qY b q' hp hstep
    obtain ⟨⟨hN, hH⟩, hC⟩ := hstep
    have e1 : q'.1.1 = nestFix m :=
      ih (F := Sum F Unit) (QYF × Nat) Prod.snd (qY, 201) b.1.1 q'.1.1 rfl hN
    change q'.1.2 = subStep240 (fun _ => 201)
      (fun k => nestDrawQ m (F := Sum F Unit) nestInnerPar (nestFix m) (Sum.inr k)) () at hH
    have e2 : q'.1.2 = 201 :=
      hH.trans ((subStep240_congr (x := fun _ => 201) (x' := fun _ => 201)
        (h := fun k => nestDrawQ m (F := Sum F Unit) nestInnerPar (nestFix m) (Sum.inr k))
        (h' := fun _ => 38) rfl (nestDrawQ_own m nestInnerPar)).trans (by decide))
    change q'.2 = (100 + CoreHelpers.natMin 240 (parQ qY)) / 3 at hC
    rw [hp] at hC
    exact triple_eq q' e1 e2 (hC.trans h100)

/-! ### The top: the sealed nest beside a part, closed over the outer substrate -/

def nestTopComp (a : Bool) (n : Nat) :=
  OpenComposition.OpenComponent.compose
    (OpenComposition.OpenComponent.hide (nestComp a n (F := Unit) (fun _ => true)) G240
      (nestWire n))
    (partComp 3 false)

def nestTopContract (a : Bool) (n : Nat) :
    OpenComposition.InterfaceContract (nestTopComp a n)
      ((nestStart n, fun _ => 201), (100, false)) :=
  OpenComposition.composeContract
    (OpenComposition.InterfaceContract.hide (nestContract a n (F := Unit) (fun _ => true)) G240
      (nestWire n)
      (fun oa d => ∀ xh b,
        (nestContract a n (F := Unit) (fun _ => true)).tol (nestWire n oa.1 xh, b) d)
      (fun _ => False) (fun _ _ _ _ _ h => h _ _) (fun _ _ h => h.elim) (fun _ => 201))
    (partContract 3 false (100, false) (by decide))

/-- The closed system: `n + 1` cells, each with its own site sealed one level up, the top cell's
parent the outer site, beside `partComp 3 false`, over the outer substrate of range 240. -/
def nestProcess (a : Bool) (n : Nat) :=
  OpenComposition.closedProcess (nestTopComp a n) (nestTopContract a n)
    (fun y => (sgObs y, sgObs y)) sgChannel G240 sgEnvDraw sgJointAdm

def nestTopStart (n : Nat) : (Unit → Nat) × ((NestS n × (Unit → Nat)) × (Nat × Bool)) :=
  (fun _ => 201, ((nestStart n, fun _ => 201), (100, false)))

def nestTopSim (a : Bool) (n : Nat) :=
  (OpenSubLaxSim.hideWith
    (tolOuter := fun oa d => ∀ xh b,
      (nestContract a n (F := Unit) (fun _ => true)).tol (nestWire n oa.1 xh, b) d)
    (nestObs_split n ()) (fun _ _ _ _ _ h => h _ _) 1 stride_id_le_one simX240
    (nestSim a n () (fun _ => true) nestTopOuter) (nestKeepMod a n) (nestKeepMod_mono a n)
    (fun _ s q r k _ hd => nestKeep_lip_mod a n (fun _ => true) s q r k hd)
    (nestHideMod a n) (nestHideMod_mono a n)
    (fun _ s q r j _ hd => nestHide_lip a n (fun _ => true) s q r j hd)).compose
    (partSim 3 false (100, false) (by decide))

/-- The gain bound of the top tree. -/
def nestTopG (a : Bool) (n : Nat) : Nat → Nat → Nat := fun Δ ρ =>
  CoreHelpers.natMax
    (CoreHelpers.natMax (nestG a n () (fun _ => true) nestTopOuter Δ ρ)
      (simX240.gain Δ (nestHideMod a n ρ)))
    ((partSim 3 false (100, false) (by decide)).gain Δ ρ)

/-- The inner excursion conditions of the top tree. -/
def nestTopInner (a : Bool) (n : Nat) : Nat → Nat → Prop := fun Δ ρ =>
  (nestInner a n () nestTopOuter Δ ρ ∧
    Viability.iterMap
      (hideOneStepGainWith simX240 (nestSim a n () (fun _ => true) nestTopOuter) (nestHideMod a n) ρ)
      (1 - 1) Δ ≤ ρ) ∧ True

/-- The top is a tree of products and sealings of depth `n + 1`. -/
theorem nestTopTree (a : Bool) (n : Nat) :
    SealTree 1 stride_id_le_one (nestTopSim a n) (nestTopG a n) (nestTopInner a n) :=
  .pair
    (.sealWith (nestObs_split n ()) (fun _ _ _ _ _ h => h _ _) simX240
      (nest_tree a n () (fun _ => true) nestTopOuter) (nestKeepMod a n) (nestKeepMod_mono a n)
      (fun _ s q r k _ hd => nestKeep_lip_mod a n (fun _ => true) s q r k hd)
      (nestHideMod a n) (nestHideMod_mono a n)
      (fun _ s q r j _ hd => nestHide_lip a n (fun _ => true) s q r j hd))
    (.leaf _)

/-- Every sealed level of the nest at or above `181`. -/
def nestHiddenGe (m : Nat) (s : NestS m) : Prop :=
  match m with
  | 0 => True
  | m + 1 => nestHiddenGe m (s : (NestS m × (Unit → Nat)) × Nat).1.1 ∧
      181 ≤ (s : (NestS m × (Unit → Nat)) × Nat).1.2 ()

theorem nestHiddenGe_of_dist (m : Nat) :
    ∀ (s : NestS m), (nestMetric m).d (nestProj m s) (nestFix m) ≤ 20 → nestHiddenGe m s := by
  induction m with
  | zero => intro _ _; exact trivial
  | succ m ih =>
    intro s h
    have hL := Nat.le_trans (CoreHelpers.le_natMax_left _ _) h
    exact ⟨ih s.1.1 (Nat.le_trans (CoreHelpers.le_natMax_left _ _) hL),
      le_sub_of_distNat_le (by decide : 20 ≤ 201) (Nat.le_trans (CoreHelpers.le_natMax_right _ _) hL)⟩

/-- The macro fixed point of the top: outer level `201`, the nest at `nestFix n`, its own sealed
level `201`, the part `100`. -/
def nestTopFix (n : Nat) : Nat × ((NestQ n × Nat) × Nat) := (201, ((nestFix n, 201), 100))

/-- **One certificate for every depth** (`nestCert`): the one-point certificate of the top macro
process at `nestTopFix n`. Every site's macro draw is `38` (`5 + 33` on the outer site, `33 + 5` on
each sealed level) and `(201 - 38) + (240 - 163) / 2 = 201`; every cell `(100 + 201) / 3 = 100`.
The macro process does not take the flag `a`. -/
def nestCert (n : Nat) : Viability.Certificate
    (closedMacroProcess RX240
      (pairPortProcess
        (sealedMacroProcess (nestMacro n (F := Unit) Nat id) RX240
          (nestDrawQ n (F := Unit) (fun _ => true)))
        partMacro)
      (fun q k => nestDrawQ n (F := Unit) (fun _ => true) q.1.1 (Sum.inl k) + partDrawQ 3 q.2 k))
    (fun q => q = nestTopFix n) (fun q => q = nestTopFix n) where
  within _ hK := hK
  closed q act q' step hK := by
    subst hK
    obtain ⟨hqX, ⟨hqN, hqH⟩, hqP⟩ := step
    have hd : nestDrawQ n (fun _ => true) (nestFix n) (Sum.inl ()) + partDrawQ 3 100 () = 38 :=
      (congrArg (· + partDrawQ 3 100 ()) (nestDrawQ_kept n (fun _ => true) ())).trans rfl
    change q'.1 = subStep240 (fun _ => 201)
      (fun k => nestDrawQ n (fun _ => true) (nestFix n) (Sum.inl k) + partDrawQ 3 100 k) () at hqX
    have eX : q'.1 = 201 :=
      hqX.trans ((subStep240_congr (x := fun _ => 201) (x' := fun _ => 201)
        (h := fun k => nestDrawQ n (fun _ => true) (nestFix n) (Sum.inl k) + partDrawQ 3 100 k)
        (h' := fun _ => 38) rfl hd).trans (by decide))
    have eN : q'.2.1.1 = nestFix n :=
      nestMacro_fix n (F := Unit) Nat id 201 act.2.1.1 q'.2.1.1 rfl hqN
    change q'.2.1.2 = subStep240 (fun _ => 201)
      (fun k => nestDrawQ n (fun _ => true) (nestFix n) (Sum.inr k)) () at hqH
    have eH : q'.2.1.2 = 201 :=
      hqH.trans ((subStep240_congr (x := fun _ => 201) (x' := fun _ => 201)
        (h := fun k => nestDrawQ n (fun _ => true) (nestFix n) (Sum.inr k))
        (h' := fun _ => 38) rfl (nestDrawQ_own n (fun _ => true))).trans (by decide))
    change q'.2.2 = (100 + CoreHelpers.natMin 240 201) / 3 at hqP
    exact top_eq q' eX eN eH (hqP.trans (by decide))

/-- The closing condition at `Δ = ρ = 20` for every depth `n`, each sealing charging its hidden
substrate the nest's draw on the sealed site only (`nestHideMod`): outer substrate
`(20 + (11 + 7) + 1) / 2 = 19` (`nestKeepMod false n 20 = 11` for every `n`), the nest's gain bound
at most `19` (`nestG_le`), the top hidden substrate's gain at most `(20 + (11 + 7) + 1) / 2 = 19`
(`nestHideMod_le`), the part `(20 + 20 + 2) / 3 = 14`, slack at most `1`: `19 + 1 ≤ 20`. -/
theorem nest_absorb (n : Nat) :
    CoreHelpers.natMax (simX240.gain 20 ((nestTopSim false n).drawMod 20)) (nestTopG false n 20 20) +
      CoreHelpers.natMax simX240.ε (nestTopSim false n).ε ≤ 20 := by
  have hX : simX240.gain 20 ((nestTopSim false n).drawMod 20) ≤ 19 :=
    (by decide : (20 + ((20 + 19) / 20 + 10 + ((20 + 2) / 3 + 0)) + 1) / 2 ≤ 19)
  have hG : nestG false n () (fun _ => true) nestTopOuter 20 20 ≤ 19 :=
    Nat.le_trans (nestG_le n () (fun _ => true) nestTopOuter 20 20) (by decide)
  have hH : simX240.gain 20 (nestHideMod false n 20) ≤ 19 :=
    Nat.le_trans
      (div_mono_nat (Nat.add_le_add_right (Nat.add_le_add_left (nestHideMod_le n 20) 20) 1) 2)
      (by decide)
  have hP : (partSim 3 false (100, false) (by decide)).gain 20 20 ≤ 14 := by decide
  have hε : (nestTopSim false n).ε ≤ 1 :=
    CoreHelpers.natMax_le
      (CoreHelpers.natMax_le (nestSim_ε_le false n () (fun _ => true) nestTopOuter) (Nat.zero_le 1))
      (Nat.le_refl 1)
  exact Nat.le_trans
    (Nat.add_le_add (natMax_le_natMax hX (natMax_le_natMax (natMax_le_natMax hG hH) hP))
      (natMax_le_natMax (Nat.le_refl 0) hε))
    (by decide)

/-- **`n + 1` nested cells keep every level at or above `181` forever, for every depth `n`**
(`nest_lax_kernel`): on every state reachable in `nestProcess false n` from `nestTopStart n`,
under every disturbance of the cells and the part, the outer level, the top sealed level and every
sealed level of the nest (`nestHiddenGe n`) are at or above `181`. It is one application of
`sealTree_closed_lax_kernel` at `Δ = ρ = 20`, stride `1`, `σ = id`, with one certificate
`nestCert n`, over the tree `nestTopTree` of depth `n + 1` whose sealings are `SealTree.sealWith`:
each charges its hidden substrate the nest's draw on the sealed site only (`nestHideMod`,
`nestHide_lip`), not the whole draw modulus. The kept modulus `nestKeepMod false` of each sealing
is the instance's own bound (`nestKeep_lip`), not computed by the tree. Charged the whole modulus,
as `SealTree.seal` charges it, the same nest's top hidden term fails at every `Δ ≤ 38` for
`n ≥ 1` (`whole_hidden_absorb_fails`); from computation outside Lean the least radius that
closes is then `39` (floor `162`) from 2 cells, against `20` here; at 1 cell both close at `20`.
For 1 to 5 cells the theorem applies and is not needed: from computation outside Lean, they reach 62, 264, 1206, 5672 and 27118 states (45, 183, 817,
3791 and 17969 up to the part's phase bit), and the least level over all sites is 193 against the
certified 181. -/
theorem nest_lax_kernel (n : Nat) :
    Viability.Kernel (nestProcess false n)
      (fun u => (181 ≤ u.1 () ∧ 181 ≤ u.2.1.2 () ∧ nestHiddenGe n u.2.1.1) ∧
        (nestTopContract false n).K u.2) (nestTopStart n) :=
  sealTree_closed_lax_kernel strict_id 1 stride_id_le_one (nestTopContract false n)
    (fun y => (sgObs y, sgObs y)) sgChannel simX240 (nestTopSim false n) (nestTopTree false n)
    (nestCert n) (fun u => 181 ≤ u.1 () ∧ 181 ≤ u.2.1.2 () ∧ nestHiddenGe n u.2.1.1) 20 20
    (Nat.le_refl 20)
    ⟨⟨nestInner_of_le false n () nestTopOuter (Nat.le_refl 20), Nat.le_refl 20⟩,
      trivial⟩
    (nest_absorb n)
    (fun q u hq hd => by
      subst hq
      have hX : distNat (u.1 ()) 201 ≤ 20 := Nat.le_trans (CoreHelpers.le_natMax_left _ _) hd
      have hR := Nat.le_trans (CoreHelpers.le_natMax_right _ _) hd
      have hL := Nat.le_trans (CoreHelpers.le_natMax_left _ _) hR
      have hH : distNat (u.2.1.2 ()) 201 ≤ 20 := Nat.le_trans (CoreHelpers.le_natMax_right _ _) hL
      have hN : (nestMetric n).d (nestProj n u.2.1.1) (nestFix n) ≤ 20 :=
        Nat.le_trans (CoreHelpers.le_natMax_left _ _) hL
      exact ⟨le_sub_of_distNat_le (by decide : 20 ≤ 201) hX,
        le_sub_of_distNat_le (by decide : 20 ≤ 201) hH, nestHiddenGe_of_dist n u.2.1.1 hN⟩)
    (x₀ := fun _ => 201) (by decide : (201 : Nat) ≤ 240)
    ⟨⟨nestStart_epoch false n () (fun _ => true) nestTopOuter (id 0),
      (by decide : (201 : Nat) ≤ 240)⟩, (by decide : (100 : Nat) ≤ 121)⟩
    (congrArg (fun z => ((201 : Nat), ((z, (201 : Nat)), (100 : Nat)))) (nestProj_start n))

/-! ### Contrast: the hidden substrate charged the whole draw modulus -/

/-- **Charged the whole draw modulus, the nest's top hidden term fails at every radius `Δ ≤ 38`**
(`whole_hidden_absorb_fails`): for every depth `m + 1`, every `ρ ≥ Δ` and `Δ ≤ 38`, the hidden
substrate's gain at the sealed cluster's whole draw modulus, plus the slack `1`, exceeds `Δ`. That
gain is the term `SealTree.seal` (that is, `SealTree.sealWith` at `simC.drawMod`) records inside its
gain bound at the top sealing of the nest, to which the closing condition adds the slack; `nest_absorb` closes at `20` because `SealTree.sealWith` there charges only the
draw on the sealed site (`nestHideMod false (m + 1) ρ = nestKeepMod false m ρ + (ρ + 2) / 3`, while the
whole modulus adds the top cell's `nestCellMod ρ`, which counts its constant `10` on its parent).
Proved by the monotonicity of the gain and the draw modulus in `ρ` and a table of the `39` values
`Δ < 39` at `ρ = Δ`, by `decide`. -/
theorem whole_hidden_absorb_fails (m : Nat) :
    ∀ Δ ρ : Nat, Δ ≤ ρ → Δ ≤ 38 →
      Δ < simX240.gain Δ ((nestSim false (m + 1) () (fun _ => true) nestTopOuter).drawMod ρ) + 1 := by
  intro Δ ρ hΔρ hΔ
  have hMono : simX240.gain Δ ((nestSim false (m + 1) () (fun _ => true) nestTopOuter).drawMod Δ) ≤
      simX240.gain Δ ((nestSim false (m + 1) () (fun _ => true) nestTopOuter).drawMod ρ) :=
    simX240.gain_mono (Nat.le_refl Δ)
      ((nestSim false (m + 1) () (fun _ => true) nestTopOuter).drawMod_mono hΔρ)
  have hEq : ∀ r, (nestSim false (m + 1) () (fun _ => true) nestTopOuter).drawMod r =
      ((r + 19) / 20 + 10) + ((r + 2) / 3 + (r + 19) / 20 + 10) := fun _ => rfl
  have table : ∀ Δ, Δ < 39 →
      Δ < simX240.gain Δ (((Δ + 19) / 20 + 10) + ((Δ + 2) / 3 + (Δ + 19) / 20 + 10)) + 1 := by
    decide
  exact Nat.lt_of_lt_of_le (hEq Δ ▸ table Δ (Nat.lt_succ_of_le hΔ)) (Nat.add_le_add_right hMono 1)

/-! ### Contrast: every cell leaks onto every kept site -/

/-- **With every cell leaking `10` onto every kept site, the closing condition fails at 5 cells for
every radius `Δ ≤ 51`** (`leak_absorb_fails`): for `nestTopSim true 4`, every `ρ` and every gain
bound `g`, the absorption premise of `sealTree_closed_absorb` fails at every `Δ ≤ 51`. The failing
term is the outer substrate's: the top's draw modulus is at least `50`, so its gain
`(Δ + drawMod ρ + 1) / 2` plus the part's slack `1` exceeds `Δ`. The theorem is about this
simulation and its kept modulus `nestKeepMod true 4`; that a kept modulus must be at least `50`
here is an argument outside Lean (at the macro fixed point the unmodelled outer draw is
`5 * 10`). Also argued, not proved: with the one-point guard at `201` of `nestCert`, certifying
`181` needs `ρ ≤ 20`, and at stride `1` the excursion condition is `Δ ≤ ρ`, so `Δ ≤ 51` covers
every radius at which that certificate could give `181`. From computation outside Lean, with each
sealing charging the sealed site only: at `ρ = Δ` the least radius that closes is
`20, 36, 53, 69, 86, 102, 117` for `n = 0` to `6`; at `n = 4` it is `86`, where the theorem would
certify `201 - 86 = 115` (no kernel of the leaking nest is proved here), and that floor holds (least outer level 158 over 6329 reachable states, 4017 up
to the part's phase bit); the condition at `20` fails from 2 cells. -/
theorem leak_absorb_fails :
    ∀ Δ ρ g : Nat, Δ ≤ 51 →
      ¬ (CoreHelpers.natMax (simX240.gain Δ ((nestTopSim true 4).drawMod ρ)) g +
        CoreHelpers.natMax simX240.ε (nestTopSim true 4).ε ≤ Δ) := by
  intro Δ ρ g hΔ hle
  have h1 : 1 ≤ (nestTopSim true 4).ε := by
    show 1 ≤ CoreHelpers.natMax
      (CoreHelpers.natMax (nestSim true 4 () (fun _ => true) nestTopOuter).ε simX240.ε) 1
    exact CoreHelpers.le_natMax_right _ 1
  have hε : 1 ≤ CoreHelpers.natMax simX240.ε (nestTopSim true 4).ε :=
    Nat.le_trans h1 (CoreHelpers.le_natMax_right _ _)
  have hH : simX240.gain Δ ((nestTopSim true 4).drawMod ρ) + 1 ≤ Δ :=
    Nat.le_trans (Nat.add_le_add (CoreHelpers.le_natMax_left _ _) hε) hle
  change (Δ + (nestTopSim true 4).drawMod ρ + 1) / 2 + 1 ≤ Δ at hH
  have h50 : 50 ≤ (nestTopSim true 4).drawMod ρ := by
    show 50 ≤ ((ρ + 19) / 20 + (4 + 1) * 10) + ((ρ + (3 - 1)) / 3 + (if false then 1 else 0))
    exact Nat.le_trans (Nat.le_add_left 50 ((ρ + 19) / 20)) (Nat.le_add_right _ _)
  have hD : Δ ≤ (nestTopSim true 4).drawMod ρ + 1 :=
    Nat.le_trans hΔ (Nat.le_trans (by decide : 51 ≤ 50 + 1) (Nat.add_le_add_right h50 1))
  have hlow : Δ * 2 ≤ Δ + (nestTopSim true 4).drawMod ρ + 1 := by
    calc Δ * 2 = 2 * Δ := (two_mul_eq_mul_two Δ).symm
      _ = Δ + Δ := Naturals.two_mul Δ
      _ ≤ Δ + ((nestTopSim true 4).drawMod ρ + 1) := Nat.add_le_add_left hD Δ
      _ = Δ + (nestTopSim true 4).drawMod ρ + 1 := (Nat.add_assoc _ _ 1).symm
  have hdiv : Δ ≤ (Δ + (nestTopSim true 4).drawMod ρ + 1) / 2 :=
    Nat.le_trans
      (Nat.le_of_eq (CoreHelpers.div_mul_add_rem (by decide : 0 < 2) (by decide : 0 < 2) Δ).symm)
      (div_mono_nat hlow 2)
  exact Nat.lt_irrefl Δ (Nat.le_trans (Nat.add_le_add_right hdiv 1) hH)

/-- No cell disturbed. -/
def nestFalse (m : Nat) : NestDist m :=
  match m with
  | 0 => false
  | m + 1 => ((nestFalse m, false) : NestDist m × Bool)

/-- The states after one to three undisturbed steps of `nestProcess true 4` from `nestTopStart 4`
(from computation outside Lean): the outer level, then cell `0` (innermost) and its own sealed
level, up to cell `4` and its own sealed level, then the part. -/
def leakCourse₁ : (Unit → Nat) × ((NestS 4 × (Unit → Nat)) × (Nat × Bool)) :=
  (fun _ => 176, (((((((((((100 : Nat), fun _ => 201), 100), fun _ => 196), 100), fun _ => 191),
    100), fun _ => 186), 100), fun _ => 181), (100, true)))

def leakCourse₂ : (Unit → Nat) × ((NestS 4 × (Unit → Nat)) × (Nat × Bool)) :=
  (fun _ => 164, (((((((((((98 : Nat), fun _ => 201), 97), fun _ => 194), 95), fun _ => 186),
    93), fun _ => 179), 92), fun _ => 171), (92, false)))

def leakCourse₃ : (Unit → Nat) × ((NestS 4 × (Unit → Nat)) × (Nat × Bool)) :=
  (fun _ => 160, (((((((((((97 : Nat), fun _ => 202), 94), fun _ => 194), 91), fun _ => 185),
    88), fun _ => 177), 85), fun _ => 168), (85, true)))

/-- **The per-cell leak, passed through the sealings, leaves the certified floor**
(`leak_leaves`): from `nestTopStart 4` with every disturbance off, `nestProcess true 4` reaches in
three steps a state whose outer level is `160`, below the floor `181` that `nest_lax_kernel`
certifies without the leak. Each of the 5 cells draws `10` on every kept
site, which the macro omits, and `OpenComponent.hide` passes kept draws outward unchanged, so `50`
reaches the outer site; the outer level falls `201, 176, 164, 160`, while the certificate
`nestCert 4` is the same as for `a = false`. From computation outside Lean: on the undisturbed
course over 40 steps the outer level is the same as when the cells do not leak and one cell leaks
`50` onto the outer site only, and so are the outer levels reachable under disturbance; depth
enters as the number of leaking cells whose draws are passed through the sealings. -/
theorem leak_leaves : ∃ u, Reach (nestProcess true 4) (nestTopStart 4) u ∧ u.1 () = 160 := by
  have adm : OpenComposition.closedAdm (nestTopContract true 4) sgJointAdm
      ((), (nestFalse 4, false)) :=
    ⟨trivial, fun _ => ⟨fun _ _ => nestContract_tol true 4 (fun _ => true) _ _, trivial⟩⟩
  have e₁ : (nestProcess true 4).step (nestTopStart 4) ((), (nestFalse 4, false)) leakCourse₁ :=
    ⟨adm, rfl⟩
  have e₂ : (nestProcess true 4).step leakCourse₁ ((), (nestFalse 4, false)) leakCourse₂ :=
    ⟨adm, rfl⟩
  have e₃ : (nestProcess true 4).step leakCourse₂ ((), (nestFalse 4, false)) leakCourse₃ :=
    ⟨adm, rfl⟩
  exact ⟨leakCourse₃, ⟨_, .cons e₁ (.cons e₂ (.cons e₃ (.nil _)))⟩, rfl⟩

end NestedCellsWitness

end Becoming.PolyComposition
