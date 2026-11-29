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

* **Split data:** `splitProj`, `splitEpoch`, `splitEpochQ` (the inner simulation reads the kept and
  the hidden half of its boundary separately) and `sealedMacroProcess` (the inner macro process
  stepped with the hidden substrate's macro process through the macro draw on `Sum.inr`).
* **One step and its trace:** `hideOneStepGain` with `hideOneStepGain_mono` and
  `le_hideOneStepGain`, `hide_port_step_split`, and `hide_excursion_bound`: a trace of the sealed
  component splits into a trace of `C` and a trace of the hidden substrate of the same length, with
  the distance to the block-start macro state after `n` steps at most the `n`-th iterate of
  `hideOneStepGain`.
* **The sealed simulation:** `OpenSubLaxSim.hide`, an open lax simulation of
  `OpenComponent.hide C G_hide wireObs` onto `sealedMacroProcess RC RH drawQC` relative to the outer
  substrate, from an open lax simulation `simC` of `C` and a substrate simulation `simH` of the
  hidden substrate. One sampling schedule `σ` serves every level; the kept half of the inner
  epoch is existential in time; the hidden sites receive no environment draw (`hide` gives them
  none); the hidden substrate is charged `simC.drawMod`.
* **The per-level bound and depth 2:** `hide_gain_le` bounds the sealed simulation's gain in the
  inner moduli; `hide_closed_absorb` and `hide_closed_lax_kernel` compose the sealed cluster with
  any open lax simulation `simD` over the outer substrate (`OpenSubLaxSim.compose`) and close it
  (`closed_lax_kernel_with`) under one absorption condition and two excursion bounds, giving a
  floor kernel on the outer and the hidden levels together. The kernel is stated at depth 2;
  deeper levels re-apply `OpenSubLaxSim.hide` and `hide_gain_le`, and no theorem quantifies over
  depth.
* **Witness `SealedPairWitness`:** two cells sealed with a hidden substrate of range 240, beside
  one part of `ThreePartWitness` over an outer substrate of range 240: the depth-2 kernel keeps the
  outer level at or above 189 and the hidden level at or above 174 under every disturbance
  (`sealed_pair_lax_kernel`), the hidden level moves (`hidden_site_moves`), and with the hidden
  phase weight raised from 2 to 30 the absorption fails at every radius `Δ ≤ 17`
  (`heavy_phase_absorb_fails`) while the hidden level falls to 167 with the outer level at 201
  (`heavy_phase_leaves`).

Every instance has block stride `1`, so the excursion iterates are proved and not exercised by an
instance: at stride `1` both excursion bounds reduce to `Δ ≤ ρ`. The sealing is a theorem beside
the closing theorems: no earlier sealing result becomes a case of it.

All declarations have empty axiom reports.
-/

namespace Becoming.PolyComposition

open Generative
open CoreHelpers (div_mono_nat)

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
modulus. -/
def hideOneStepGain
    {S Obs Dist Int ExtKeep ExtHide QC BC QY QH BH : Type}
    {C : OpenComposition.OpenComponent S Obs Dist Int (Sum ExtKeep ExtHide)}
    {tolC : Obs × Bool → Dist → Prop} {obsC : (Sum ExtKeep ExtHide → Nat) → Obs}
    {G_hide : ExtHide → (ExtHide → Nat) → Nat}
    {σ : Nat → Nat} {RC : Process QC ((QY × QH) × BC)} {πC : S → QC}
    {drawQC : QC → Sum ExtKeep ExtHide → Nat} {MC : SlackDist QC} {MY : SlackDist QY}
    {MH : SlackDist QH} {πY : (ExtKeep → Nat) → QY} {πH : (ExtHide → Nat) → QH}
    {EpochY : Nat → (ExtKeep → Nat) → Prop} {EpochQY : Nat → QY → Prop}
    {RH : Process QH ((ExtHide → Nat) × BH)}
    (simH : SubstrateLaxSim G_hide (fun (_ : Unit) (_ : ExtHide) => 0) (fun (_ : Unit) => True)
      RH πH σ MH)
    (simC : OpenSubLaxSim C tolC obsC RC πC drawQC σ MC (OpenComposition.SlackDist.max MY MH)
      (splitProj πY πH) (splitEpoch EpochY simH.EpochX) (splitEpochQ EpochQY simH.EpochQX))
    (rY r : Nat) : Nat :=
  CoreHelpers.natMax (simC.β r (CoreHelpers.natMax rY r) + simC.η)
    (simH.β r (simC.drawMod r) + simH.η)

theorem hideOneStepGain_mono
    {S Obs Dist Int ExtKeep ExtHide QC BC QY QH BH : Type}
    {C : OpenComposition.OpenComponent S Obs Dist Int (Sum ExtKeep ExtHide)}
    {tolC : Obs × Bool → Dist → Prop} {obsC : (Sum ExtKeep ExtHide → Nat) → Obs}
    {G_hide : ExtHide → (ExtHide → Nat) → Nat}
    {σ : Nat → Nat} {RC : Process QC ((QY × QH) × BC)} {πC : S → QC}
    {drawQC : QC → Sum ExtKeep ExtHide → Nat} {MC : SlackDist QC} {MY : SlackDist QY}
    {MH : SlackDist QH} {πY : (ExtKeep → Nat) → QY} {πH : (ExtHide → Nat) → QH}
    {EpochY : Nat → (ExtKeep → Nat) → Prop} {EpochQY : Nat → QY → Prop}
    {RH : Process QH ((ExtHide → Nat) × BH)}
    (simH : SubstrateLaxSim G_hide (fun (_ : Unit) (_ : ExtHide) => 0) (fun (_ : Unit) => True)
      RH πH σ MH)
    (simC : OpenSubLaxSim C tolC obsC RC πC drawQC σ MC (OpenComposition.SlackDist.max MY MH)
      (splitProj πY πH) (splitEpoch EpochY simH.EpochX) (splitEpochQ EpochQY simH.EpochQX))
    {rY₁ rY₂ r₁ r₂ : Nat} (hY : rY₁ ≤ rY₂) (hr : r₁ ≤ r₂) :
    hideOneStepGain simH simC rY₁ r₁ ≤ hideOneStepGain simH simC rY₂ r₂ :=
  CoreHelpers.natMax_le
    (Nat.le_trans
      (Nat.add_le_add_right (simC.β_mono hr (natMax_le_natMax hY hr)) simC.η)
      (CoreHelpers.le_natMax_left _ _))
    (Nat.le_trans
      (Nat.add_le_add_right (simH.β_mono hr (simC.drawMod_mono hr)) simH.η)
      (CoreHelpers.le_natMax_right _ _))

theorem le_hideOneStepGain
    {S Obs Dist Int ExtKeep ExtHide QC BC QY QH BH : Type}
    {C : OpenComposition.OpenComponent S Obs Dist Int (Sum ExtKeep ExtHide)}
    {tolC : Obs × Bool → Dist → Prop} {obsC : (Sum ExtKeep ExtHide → Nat) → Obs}
    {G_hide : ExtHide → (ExtHide → Nat) → Nat}
    {σ : Nat → Nat} {RC : Process QC ((QY × QH) × BC)} {πC : S → QC}
    {drawQC : QC → Sum ExtKeep ExtHide → Nat} {MC : SlackDist QC} {MY : SlackDist QY}
    {MH : SlackDist QH} {πY : (ExtKeep → Nat) → QY} {πH : (ExtHide → Nat) → QH}
    {EpochY : Nat → (ExtKeep → Nat) → Prop} {EpochQY : Nat → QY → Prop}
    {RH : Process QH ((ExtHide → Nat) × BH)}
    (simH : SubstrateLaxSim G_hide (fun (_ : Unit) (_ : ExtHide) => 0) (fun (_ : Unit) => True)
      RH πH σ MH)
    (simC : OpenSubLaxSim C tolC obsC RC πC drawQC σ MC (OpenComposition.SlackDist.max MY MH)
      (splitProj πY πH) (splitEpoch EpochY simH.EpochX) (splitEpochQ EpochQY simH.EpochQX))
    (rY r : Nat) :
    r ≤ hideOneStepGain simH simC rY r :=
  Nat.le_trans (simH.β_ge_left r (simC.drawMod r))
    (Nat.le_trans (Nat.le_add_right _ simH.η) (CoreHelpers.le_natMax_right _ _))

/-- One port step of the sealed component splits into a port step of `C`, read through `wireObs`
and with the alarm `C` raises itself added, and a step of the hidden substrate drawn by `C`'s
draw on `Sum.inr`, with no environment draw. -/
theorem hide_port_step_split
    {S Obs ObsOuter Dist Int ExtKeep ExtHide : Type}
    {C : OpenComposition.OpenComponent S Obs Dist Int (Sum ExtKeep ExtHide)}
    {tolC : Obs × Bool → Dist → Prop} {obsC : (Sum ExtKeep ExtHide → Nat) → Obs}
    {obsOuter : (ExtKeep → Nat) → ObsOuter} {tolOuter : ObsOuter × Bool → Dist → Prop}
    {G_hide : ExtHide → (ExtHide → Nat) → Nat} {wireObs : ObsOuter → (ExtHide → Nat) → Obs}
    (obs_split : ∀ y xh, obsC (Sum.elim y xh) = wireObs (obsOuter y) xh)
    (tol_lifts : ∀ o xh al b d, tolOuter (o, al) d → tolC (wireObs o xh, b) d)
    {p p' : S × (ExtHide → Nat)} {a : (ExtKeep → Nat) × Bool × Dist}
    (hstep : (OpenPortProcess (OpenComposition.OpenComponent.hide C G_hide wireObs) tolOuter
      obsOuter).step p a p') :
    (OpenPortProcess C tolC obsC).step p.1
        (Sum.elim a.1 p.2, a.2.1 || C.emitAlarm p.1 (wireObs (obsOuter a.1) p.2), a.2.2) p'.1 ∧
      (SubstratePortProcess G_hide (fun (_ : Unit) (_ : ExtHide) => 0) (fun (_ : Unit) => True)).step
        p.2 (fun j => C.drawExt p.1 (Sum.inr j), ()) p'.2 :=
  ⟨⟨Eq.subst
      (motive := fun o => tolC (o, a.2.1 || C.emitAlarm p.1 (wireObs (obsOuter a.1) p.2)) a.2.2)
      (obs_split a.1 p.2).symm
      (tol_lifts (obsOuter a.1) p.2 a.2.1 _ a.2.2 hstep.1),
    Eq.subst
      (motive := fun o =>
        p'.1 = C.next p.1 (o, a.2.1 || C.emitAlarm p.1 (wireObs (obsOuter a.1) p.2)) a.2.2)
      (obs_split a.1 p.2).symm (congrArg Prod.fst hstep.2)⟩,
   ⟨trivial, congrArg Prod.snd hstep.2⟩⟩

/-- **Excursion of a sealed cluster along a trace** (`hide_excursion_bound`): a port trace of
`OpenComponent.hide C G_hide wireObs` whose outer boundary values stay in the outer epoch and
within `rY` of `qY` splits into a port trace of `C` and a trace of the hidden substrate of the same
length; after the trace the cluster and hidden levels are within the `w.length`-th iterate of
`hideOneStepGain simH simC rY` from `r`, every hidden draw before the last step is within
`simC.drawMod` of the previous iterate, and every boundary value `C` reads is in the split epoch
and within `max rY` (previous iterate) of `(qY, q.2)`. -/
theorem hide_excursion_bound
    {S Obs ObsOuter Dist Int ExtKeep ExtHide QC BC QY QH BH : Type}
    {C : OpenComposition.OpenComponent S Obs Dist Int (Sum ExtKeep ExtHide)}
    {tolC : Obs × Bool → Dist → Prop} {obsC : (Sum ExtKeep ExtHide → Nat) → Obs}
    {obsOuter : (ExtKeep → Nat) → ObsOuter} {tolOuter : ObsOuter × Bool → Dist → Prop}
    {G_hide : ExtHide → (ExtHide → Nat) → Nat} {wireObs : ObsOuter → (ExtHide → Nat) → Obs}
    (obs_split : ∀ y xh, obsC (Sum.elim y xh) = wireObs (obsOuter y) xh)
    (tol_lifts : ∀ o xh al b d, tolOuter (o, al) d → tolC (wireObs o xh, b) d)
    {σ : Nat → Nat} {RC : Process QC ((QY × QH) × BC)} {πC : S → QC}
    {drawQC : QC → Sum ExtKeep ExtHide → Nat} {MC : SlackDist QC} {MY : SlackDist QY}
    {MH : SlackDist QH} {πY : (ExtKeep → Nat) → QY} {πH : (ExtHide → Nat) → QH}
    {EpochY : Nat → (ExtKeep → Nat) → Prop} {EpochQY : Nat → QY → Prop}
    {RH : Process QH ((ExtHide → Nat) × BH)}
    (simH : SubstrateLaxSim G_hide (fun (_ : Unit) (_ : ExtHide) => 0) (fun (_ : Unit) => True)
      RH πH σ MH)
    (simC : OpenSubLaxSim C tolC obsC RC πC drawQC σ MC (OpenComposition.SlackDist.max MY MH)
      (splitProj πY πH) (splitEpoch EpochY simH.EpochX) (splitEpochQ EpochQY simH.EpochQX))
    {k : Nat} {qY : QY} {q : QC × QH} {rY : Nat}
    (epQY : EpochQY k qY) (epQC : simC.EpochQ k q.1) (epQH : simH.EpochQX k q.2) :
    ∀ {t : Nat} {p p' : S × (ExtHide → Nat)} {w : List ((ExtKeep → Nat) × Bool × Dist)}
      {r : Nat},
      simC.Epoch t p.1 → simH.EpochX t p.2 →
      (OpenComposition.SlackDist.max MC MH).d (πC p.1, πH p.2) q ≤ r →
      (∀ a, a ∈ w → (∃ t', EpochY t' a.1) ∧ MY.d (πY a.1) qY ≤ rY) →
      Trace (OpenPortProcess (OpenComposition.OpenComponent.hide C G_hide wireObs) tolOuter
        obsOuter) p w p' →
      ∃ wC wH, wC.length = w.length ∧ wH.length = w.length ∧
        Trace (OpenPortProcess C tolC obsC) p.1 wC p'.1 ∧
        Trace (SubstratePortProcess G_hide (fun (_ : Unit) (_ : ExtHide) => 0)
          (fun (_ : Unit) => True)) p.2 wH p'.2 ∧
        let rMax := Viability.iterMap (hideOneStepGain simH simC rY) w.length r
        let rPrev := match w.length with
          | 0 => r
          | l + 1 => Viability.iterMap (hideOneStepGain simH simC rY) l r
        (OpenComposition.SlackDist.max MC MH).d (πC p'.1, πH p'.2) q ≤ rMax ∧
        (∀ a, a ∈ wH → ∀ j, distNat (a.1 j) (drawQC q.1 (Sum.inr j)) ≤ simC.drawMod rPrev) ∧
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
    have hs := hide_port_step_split obs_split tol_lifts hstep
    let al' := a.2.1 || C.emitAlarm p₁.1 (wireObs (obsOuter a.1) p₁.2)
    let aC : (Sum ExtKeep ExtHide → Nat) × Bool × Dist := (Sum.elim a.1 p₁.2, al', a.2.2)
    let aH : (ExtHide → Nat) × Unit := (fun j => C.drawExt p₁.1 (Sum.inr j), ())
    have hsC : (OpenPortProcess C tolC obsC).step p₁.1 aC p₂.1 := hs.1
    have hsH : (SubstratePortProcess G_hide (fun (_ : Unit) (_ : ExtHide) => 0)
        (fun (_ : Unit) => True)).step p₁.2 aH p₂.2 := hs.2
    have dC : MC.d (πC p₁.1) q.1 ≤ r := Nat.le_trans (CoreHelpers.le_natMax_left _ _) d_le
    have dH : MH.d (πH p₁.2) q.2 ≤ r := Nat.le_trans (CoreHelpers.le_natMax_right _ _) d_le
    have hHead := hw a (ListTests.mem_cons_iff.mpr (Or.inl rfl))
    have epSplit : splitEpoch EpochY simH.EpochX t aC.1 := ⟨hHead.1, epH⟩
    have dXC : (OpenComposition.SlackDist.max MY MH).d (splitProj πY πH aC.1) (qY, q.2) ≤
        CoreHelpers.natMax rY r :=
      natMax_le_natMax hHead.2 dH
    have haH : ∀ j, distNat (aH.1 j) (drawQC q.1 (Sum.inr j)) ≤ simC.drawMod r := fun j =>
      simC.draw_lip t p₁.1 q.1 r (Sum.inr j) epC dC
    have dH₁ : MH.d (πH p₂.2) q.2 ≤ simH.β r (simC.drawMod r) + simH.η :=
      simH.step_excursion k p₁.2 q.2 (fun j => drawQC q.1 (Sum.inr j)) r (simC.drawMod r) t
        aH.1 () p₂.2 epH epQH dH haH hsH
    have dC₁ : MC.d (πC p₂.1) q.1 ≤ simC.β r (CoreHelpers.natMax rY r) + simC.η :=
      simC.step_excursion k p₁.1 q.1 (qY, q.2) r (CoreHelpers.natMax rY r) t aC.1 al' a.2.2 p₂.1
        epC epSplit epQC ⟨epQY, epQH⟩ dC dXC hsC
    have d₁ : (OpenComposition.SlackDist.max MC MH).d (πC p₂.1, πH p₂.2) q ≤
        hideOneStepGain simH simC rY r :=
      CoreHelpers.natMax_le
        (Nat.le_trans dC₁ (CoreHelpers.le_natMax_left _ _))
        (Nat.le_trans dH₁ (CoreHelpers.le_natMax_right _ _))
    have epC₁ := simC.epoch_step t p₁.1 aC p₂.1 epC epSplit hsC
    have epH₁ := simH.epoch_step t p₁.2 aH p₂.2 epH hsH
    have hwTail : ∀ b, b ∈ wTail → (∃ t', EpochY t' b.1) ∧ MY.d (πY b.1) qY ≤ rY :=
      fun b hb => hw b (ListTests.mem_cons_iff.mpr (Or.inr hb))
    obtain ⟨wC, wH, lC, lH, trC, trH, dEnd, hwH, hwC⟩ :=
      ih (t := t + 1) (r := hideOneStepGain simH simC rY r) epC₁ epH₁ d₁ hwTail
    have r_le : r ≤ Viability.iterMap (hideOneStepGain simH simC rY) wTail.length r :=
      le_iterMap_of_le (le_hideOneStepGain simH simC rY) wTail.length r
    refine ⟨aC :: wC, aH :: wH, congrArg Nat.succ lC, congrArg Nat.succ lH,
      .cons hsC trC, .cons hsH trH, dEnd, ?_, ?_⟩
    · intro b hb j
      cases ListTests.mem_cons_iff.mp hb with
      | inl hHd =>
        rw [hHd]
        exact Nat.le_trans (haH j) (simC.drawMod_mono r_le)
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
            simC.drawMod (Viability.iterMap (hideOneStepGain simH simC rY) l
              (hideOneStepGain simH simC rY r)) at h
          change distNat (b.1 j) (drawQC q.1 (Sum.inr j)) ≤
            simC.drawMod (Viability.iterMap (hideOneStepGain simH simC rY) wTail.length r)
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
              CoreHelpers.natMax rY (Viability.iterMap (hideOneStepGain simH simC rY) l
                (hideOneStepGain simH simC rY r)) at h
          change (∃ t', splitEpoch EpochY simH.EpochX t' b.1) ∧
            (OpenComposition.SlackDist.max MY MH).d (splitProj πY πH b.1) (qY, q.2) ≤
              CoreHelpers.natMax rY
                (Viability.iterMap (hideOneStepGain simH simC rY) wTail.length r)
          rw [hlen]
          exact h

/-! ## The sealed cluster as one open component -/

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
`simC`. The inner iterate is proved for every stride; every instance built has stride `1`. -/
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
      EpochY EpochQY where
  Epoch t p := simC.Epoch t p.1 ∧ simH.EpochX t p.2
  EpochQ k q := simC.EpochQ k q.1 ∧ simH.EpochQX k q.2
  epoch_step t p a p' ep epY hstep :=
    let hs := hide_port_step_split obs_split tol_lifts hstep
    ⟨simC.epoch_step t p.1
        (Sum.elim a.1 p.2, a.2.1 || C.emitAlarm p.1 (wireObs (obsOuter a.1) p.2), a.2.2) p'.1
        ep.1 ⟨⟨t, epY⟩, ep.2⟩ hs.1,
     simH.epoch_step t p.2 (fun j => C.drawExt p.1 (Sum.inr j), ()) p'.2 ep.2 hs.2⟩
  epoch_proj k p ep := ⟨simC.epoch_proj k p.1 ep.1, simH.epoch_proj k p.2 ep.2⟩
  gain r rY :=
    let rExc := Viability.iterMap (hideOneStepGain simH simC rY) (Mstride - 1) r
    CoreHelpers.natMax (simC.gain r (CoreHelpers.natMax rY rExc))
      (simH.gain r (simC.drawMod rExc))
  gain_mono {r₁ r₂ rY₁ rY₂} hr hY := by
    have hExc : Viability.iterMap (hideOneStepGain simH simC rY₁) (Mstride - 1) r₁ ≤
        Viability.iterMap (hideOneStepGain simH simC rY₂) (Mstride - 1) r₂ :=
      iterMap_le_iterMap (fun x => hideOneStepGain_mono simH simC hY (Nat.le_refl x))
        (fun h => hideOneStepGain_mono simH simC (Nat.le_refl rY₂) h) (Mstride - 1) hr
    exact natMax_le_natMax (simC.gain_mono hr (natMax_le_natMax hY hExc))
      (simH.gain_mono hr (simC.drawMod_mono hExc))
  ε := CoreHelpers.natMax simC.ε simH.ε
  β r rY := hideOneStepGain simH simC rY r
  β_mono hr hY := hideOneStepGain_mono simH simC hY hr
  β_ge_left r rY := le_hideOneStepGain simH simC rY r
  η := 0
  drawMod := drawModKeep
  drawMod_mono h := drawModKeep_mono h
  draw_lip t p q r k ep hd :=
    draw_lip_keep t p.1 q.1 r k ep.1 (Nat.le_trans (CoreHelpers.le_natMax_left _ _) hd)
  sim_block k p q qY r rY w p' ep epQ epQY d_le hw w_len tr := by
    obtain ⟨wC, wH, lC, lH, trC, trH, _, hwH, hwC⟩ :=
      hide_excursion_bound obs_split tol_lifts simH simC epQY epQ.1 epQ.2 ep.1 ep.2 d_le hw tr
    let rExc := Viability.iterMap (hideOneStepGain simH simC rY) (Mstride - 1) r
    have hwH' : ∀ b, b ∈ wH → ∀ j, distNat (b.1 j) (drawQC q.1 (Sum.inr j)) ≤
        simC.drawMod rExc := by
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
          (simC.drawMod_mono (iterMap_le_of_steps_le (le_hideOneStepGain simH simC rY) r hl_le))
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
          (iterMap_le_of_steps_le (le_hideOneStepGain simH simC rY) r hl_le))⟩
    obtain ⟨bH, qH', stepH, epQH', dH'⟩ :=
      simH.sim_block k p.2 q.2 (fun j => drawQC q.1 (Sum.inr j)) r (simC.drawMod rExc) wH p'.2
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
    have hs := hide_port_step_split obs_split tol_lifts hstep
    have dC : MC.d (πC p.1) q.1 ≤ r := Nat.le_trans (CoreHelpers.le_natMax_left _ _) d_le
    have dH : MH.d (πH p.2) q.2 ≤ r := Nat.le_trans (CoreHelpers.le_natMax_right _ _) d_le
    have dC₁ := simC.step_excursion k p.1 q.1 (qY, q.2) r (CoreHelpers.natMax rY r) t
      (Sum.elim y p.2) (al || C.emitAlarm p.1 (wireObs (obsOuter y) p.2)) d p'.1 ep.1
      ⟨⟨t, epY⟩, ep.2⟩ epQ.1 ⟨epQY, epQ.2⟩ dC
      (natMax_le_natMax dY dH) hs.1
    have dH₁ := simH.step_excursion k p.2 q.2 (fun j => drawQC q.1 (Sum.inr j)) r
      (simC.drawMod r) t (fun j => C.drawExt p.1 (Sum.inr j)) () p'.2 ep.2 epQ.2 dH
      (fun j => simC.draw_lip t p.1 q.1 r (Sum.inr j) ep.1 dC) hs.2
    exact CoreHelpers.natMax_le
      (Nat.le_trans dC₁
        (Nat.le_trans (CoreHelpers.le_natMax_left _ _) (Nat.le_add_right _ 0)))
      (Nat.le_trans dH₁
        (Nat.le_trans (CoreHelpers.le_natMax_right _ _) (Nat.le_add_right _ 0)))

/-- **The per-level bound** (`hide_gain_le`): with the outer radius `rY ≤ ρ` and the inner
excursion `Mstride - 1` iterates of `hideOneStepGain simH simC ρ` from `r` at most `ρ`, the sealed
simulation's gain at `(r, rY)` is at most `max (simC.gain r ρ) (simH.gain r (simC.drawMod ρ))`;
its `β`, `η`, `ε` and `drawMod` are its definitions. This bounds the closing condition at one level
in the moduli of the level inside it; applied once per level it gives the condition at any depth.
No theorem quantifies over depth. -/
theorem hide_gain_le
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
    {r rY ρ : Nat} (hY : rY ≤ ρ)
    (hExc : Viability.iterMap (hideOneStepGain simH simC ρ) (Mstride - 1) r ≤ ρ) :
    (OpenSubLaxSim.hide obs_split tol_lifts Mstride stride_le simH simC drawModKeep
        drawModKeep_mono draw_lip_keep).gain r rY ≤
      CoreHelpers.natMax (simC.gain r ρ) (simH.gain r (simC.drawMod ρ)) := by
  have h1 : Viability.iterMap (hideOneStepGain simH simC rY) (Mstride - 1) r ≤
      Viability.iterMap (hideOneStepGain simH simC ρ) (Mstride - 1) r :=
    iterMap_le_iterMap (fun x => hideOneStepGain_mono simH simC hY (Nat.le_refl x))
      (fun h => hideOneStepGain_mono simH simC (Nat.le_refl ρ) h) (Mstride - 1) (Nat.le_refl r)
  have h2 := Nat.le_trans h1 hExc
  exact natMax_le_natMax
    (simC.gain_mono (Nat.le_refl r) (CoreHelpers.natMax_le hY h2))
    (simH.gain_mono (Nat.le_refl r) (simC.drawMod_mono h2))

/-! ## Depth 2: the sealed cluster beside an outer part, closed over the outer substrate -/

/-- **The closing condition at depth 2, in the inner moduli** (`hide_closed_absorb`): for the
sealed cluster `OpenSubLaxSim.hide .. simH simC ..` composed with any open lax simulation `simD`
over the outer substrate `simX` and closed by `closed_laxSim`, an outer excursion bound
(`excursionOuter`), an inner excursion bound (`excursionInner`; at stride `1` both reduce to
`Δ ≤ ρ`, since the `0`-th iterate is the identity) and one absorption condition in the moduli of
`simX`, `simC`, `simH` and `simD` (`absorb`) give `α Δ + ε ≤ Δ` and `β Δ + η ≤ ρ` for the closed
simulation `closed_laxSim`. Proved through `hide_gain_le`. -/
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
  have hBlock : closeBlockGain simX (simO.compose simD) Mstride Δ ≤
      CoreHelpers.natMax (simX.gain Δ (drawModKeep ρ + simD.drawMod ρ))
        (CoreHelpers.natMax
          (CoreHelpers.natMax (simC.gain Δ ρ) (simH.gain Δ (simC.drawMod ρ)))
          (simD.gain Δ ρ)) :=
    natMax_le_natMax
      (simX.gain_mono (Nat.le_refl Δ) (Nat.add_le_add (drawModKeep_mono hO) (simD.drawMod_mono hO)))
      (natMax_le_natMax
        (hide_gain_le obs_split tol_lifts Mstride stride_le simH simC drawModKeep
          drawModKeep_mono draw_lip_keep hO excursionInner)
        (simD.gain_mono (Nat.le_refl Δ) hO))
  exact ⟨Nat.le_trans (Nat.add_le_add_right hBlock _) absorb, Nat.add_le_add_right hO 0⟩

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
`composeListSim`, so N outer parts are covered. The kernel is stated at depth 2; deeper levels
re-apply `OpenSubLaxSim.hide` and `hide_gain_le`. One `σ` serves every level. Proved by
`closed_lax_kernel_with` with `hide_closed_absorb`. At stride `1` the two excursion bounds reduce
to `Δ ≤ ρ`. -/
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
  have hab := hide_closed_absorb strict_σ Mstride stride_le simX simH simC cH obs_split tol_lifts
    cD obsD simD channel drawModKeep drawModKeep_mono draw_lip_keep Δ ρ excursionOuter
    excursionInner absorb
  exact closed_lax_kernel_with strict_σ Mstride stride_le (OpenComposition.composeContract cH cD)
    (fun y => (obsOuter y, obsD y)) channel simX
    ((OpenSubLaxSim.hide obs_split tol_lifts Mstride stride_le simH simC drawModKeep
      drawModKeep_mono draw_lip_keep).compose simD)
    certQ P Δ hab.1 (fun q u hq hd => margin q u hq (Nat.le_trans hd hab.2))
    epY₀ ⟨⟨epC₀, epH₀⟩, epD₀⟩ initQ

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
are unchanged: they do not depend on the phase weight. From computation, not Lean: the condition
at `ρ = Δ` first holds at `Δ = 78`, where the hidden floor `185 - Δ` is `107`. -/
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

end Becoming.PolyComposition
