import Becoming.PolyComposition

/-!
# Open lax composition over one substrate: N parts, replacement of a part, and a witness

`Becoming.PolyComposition` builds the product of two open lax simulations over one shared
substrate (`OpenSubLaxSim.compose`) and one closing law for a single open component
(`closed_laxSim`, `closed_lax_kernel`). This module uses the fact that the product is again an
open lax simulation:

* **Iterates:** `iterMap_congr`, `iterMap_le_iterMap`.
* **Smaller moduli:** `OpenSubLaxSim.SlackLe`, `OpenSubLaxSim.SlackLe.compose_left`, and
  `closed_lax_kernel_of_slackLe`: a part replaced, before the run, by one with pointwise smaller
  moduli keeps the kernel under the original certificate, radius and absorption.
* **N parts over one substrate:** `listPortProcess`, `composeListProj`, `composeListDrawQ`,
  `composeListMetric`, `composeListSim` (the right-associated fold of `OpenSubLaxSim.compose`),
  its moduli as sums and maxima of the parts' (`composeListSim_drawMod_eq_sum`,
  `composeListSim_gain_eq_max`, `composeListSim_ε_eq_max`, `composeListSim_excursion_eq_max`),
  `composeListSim_epoch_init`, `composeList_closed_absorb` and `composeList_closed_lax_kernel`.
* **Parts with the excursion measured against macro paths:** `OpenSubPathSim.compose` and
  `composeListPathSim`, the path forms of `OpenSubLaxSim.compose` and `composeListSim`, for
  `closed_path_lax_kernel` (`Becoming.PolyComposition`).
* **Witness `ThreePartWitness`:** three parts with different draw laws and a disturbance on every
  part over one substrate (`three_part_lax_kernel`), its floor `188` as the floor of an explicit
  fine certificate (`tripleClosedSim`, `three_part_fine_certificate`), a state at the floor showing the floor is not
  inductive under the contracts' caps (`floor_not_inductive_under_caps`), the head replaced
  (`replaced_head_lax_kernel`), a pair of one part kind through the binary theorem
  (`pair_lax_kernel`), a third identical part breaking that pair's floor
  (`third_part_contrast`), and the list law's hypotheses failing for those three parts at every
  radius `Δ ≤ 10` (`three_equal_parts_absorb_fails`).

This is breadth over one substrate and one sampling schedule. A sealed cluster with its own
hidden substrate used as a component of an outer substrate (depth) is in
`Becoming.SealedLaxComposition`. Every instance here has block stride `1`, so the excursion
accumulation (`β`, `η`, the iterate) is not exercised by them.

All declarations have empty axiom reports.
-/

namespace Becoming.PolyComposition

open Generative
open CoreHelpers (div_mono_nat sub_add_le_add_sub_nat sub_sub_le_add_sub_nat)

/-! ## Iterate comparison -/

/-- Pointwise equal self-maps have pointwise equal iterates. -/
theorem iterMap_congr {f g : Nat → Nat} (h : ∀ r, f r = g r) :
    ∀ (n r : Nat), Viability.iterMap f n r = Viability.iterMap g n r
  | 0, _ => rfl
  | n + 1, r => (iterMap_congr h n (f r)).trans (congrArg (Viability.iterMap g n) (h r))

/-- A pointwise smaller self-map below a monotone one has smaller iterates from smaller starts. -/
theorem iterMap_le_iterMap {f g : Nat → Nat} (h : ∀ r, f r ≤ g r)
    (g_mono : ∀ {a b : Nat}, a ≤ b → g a ≤ g b) :
    ∀ (n : Nat) {x y : Nat}, x ≤ y → Viability.iterMap f n x ≤ Viability.iterMap g n y
  | 0, _, _, hxy => hxy
  | n + 1, x, _, hxy => iterMap_le_iterMap h g_mono n (Nat.le_trans (h x) (g_mono hxy))

/-! ## Smaller moduli -/

/-- `sim'` simulates onto the same macro process, macro draw and metric as `sim`, with pointwise
smaller moduli. Fields are about moduli only. -/
structure OpenSubLaxSim.SlackLe
    {S S' Obs Obs' Dist Dist' Int Int' Ext QX QA BA : Type}
    {C : OpenComposition.OpenComponent S Obs Dist Int Ext}
    {C' : OpenComposition.OpenComponent S' Obs' Dist' Int' Ext}
    {tol : Obs × Bool → Dist → Prop} {tol' : Obs' × Bool → Dist' → Prop}
    {obs : (Ext → Nat) → Obs} {obs' : (Ext → Nat) → Obs'}
    {RA : Process QA (QX × BA)} {πA : S → QA} {πA' : S' → QA} {drawQA : QA → Ext → Nat}
    {σ : Nat → Nat} {MA : SlackDist QA} {MX : SlackDist QX} {πX : (Ext → Nat) → QX}
    {EpochX : Nat → (Ext → Nat) → Prop} {EpochQX : Nat → QX → Prop}
    (sim' : OpenSubLaxSim C' tol' obs' RA πA' drawQA σ MA MX πX EpochX EpochQX)
    (sim : OpenSubLaxSim C tol obs RA πA drawQA σ MA MX πX EpochX EpochQX) : Prop where
  gain_le : ∀ r rX, sim'.gain r rX ≤ sim.gain r rX
  ε_le : sim'.ε ≤ sim.ε
  excursion_le : ∀ r rX, sim'.β r rX + sim'.η ≤ sim.β r rX + sim.η
  drawMod_le : ∀ r, sim'.drawMod r ≤ sim.drawMod r

/-- Smaller moduli of the left part give smaller moduli of the product with any right part. -/
theorem OpenSubLaxSim.SlackLe.compose_left
    {SA SA' ObsA ObsA' DistA DistA' IntA IntA' SB ObsB DistB IntB Ext QX QA BA QB BB : Type}
    {A : OpenComposition.OpenComponent SA ObsA DistA IntA Ext}
    {A' : OpenComposition.OpenComponent SA' ObsA' DistA' IntA' Ext}
    {B : OpenComposition.OpenComponent SB ObsB DistB IntB Ext}
    {tolA : ObsA × Bool → DistA → Prop} {tolA' : ObsA' × Bool → DistA' → Prop}
    {tolB : ObsB × Bool → DistB → Prop}
    {obsA : (Ext → Nat) → ObsA} {obsA' : (Ext → Nat) → ObsA'} {obsB : (Ext → Nat) → ObsB}
    {RA : Process QA (QX × BA)} {RB : Process QB (QX × BB)}
    {πA : SA → QA} {πA' : SA' → QA} {πB : SB → QB}
    {drawQA : QA → Ext → Nat} {drawQB : QB → Ext → Nat}
    {σ : Nat → Nat} {MA : SlackDist QA} {MB : SlackDist QB} {MX : SlackDist QX}
    {πX : (Ext → Nat) → QX} {EpochX : Nat → (Ext → Nat) → Prop} {EpochQX : Nat → QX → Prop}
    {simA' : OpenSubLaxSim A' tolA' obsA' RA πA' drawQA σ MA MX πX EpochX EpochQX}
    {simA : OpenSubLaxSim A tolA obsA RA πA drawQA σ MA MX πX EpochX EpochQX}
    (le : OpenSubLaxSim.SlackLe simA' simA)
    (simB : OpenSubLaxSim B tolB obsB RB πB drawQB σ MB MX πX EpochX EpochQX) :
    OpenSubLaxSim.SlackLe (simA'.compose simB) (simA.compose simB) where
  gain_le r rX :=
    CoreHelpers.natMax_le
      (Nat.le_trans (le.gain_le r rX) (CoreHelpers.le_natMax_left _ _))
      (CoreHelpers.le_natMax_right _ _)
  ε_le :=
    CoreHelpers.natMax_le
      (Nat.le_trans le.ε_le (CoreHelpers.le_natMax_left _ _))
      (CoreHelpers.le_natMax_right _ _)
  excursion_le r rX :=
    Nat.add_le_add_right
      (CoreHelpers.natMax_le
        (Nat.le_trans (le.excursion_le r rX) (CoreHelpers.le_natMax_left _ _))
        (CoreHelpers.le_natMax_right _ _)) 0
  drawMod_le r := Nat.add_le_add_right (le.drawMod_le r) _

/-- Monotonicity of the absorption in the moduli: the certificate, Δ and absorption of the
original simulation `simC` give the kernel of the system with the replacement `C'`. The
replacement brings its own full simulation `simC'` onto the same macro process, macro draw and
metric, with smaller moduli (`le`); no relation between `C'` and `C` is used. Of the original
system only `simC`'s moduli enter; `C`, `c` and `obs` are not otherwise used. The margin is
stated on macro values `(πX x, p)`, a stronger premise than `closed_lax_kernel`'s fine-state
margin. -/
theorem closed_lax_kernel_of_slackLe
    {Ext Env QX BX S S' Obs Obs' Dist Dist' Int Int' QC BC : Type}
    {G : Ext → (Ext → Nat) → Nat} {envDraw : Env → Ext → Nat} {jointAdm : Env → Prop}
    {RX : Process QX ((Ext → Nat) × BX)} {πX : (Ext → Nat) → QX} {σ : Nat → Nat}
    (strict_σ : Strict σ) (Mstride : Nat) (stride_le : ∀ k, σ (k + 1) - σ k ≤ Mstride)
    {MX : SlackDist QX}
    {C : OpenComposition.OpenComponent S Obs Dist Int Ext} {init : S}
    (c : OpenComposition.InterfaceContract C init) (obs : (Ext → Nat) → Obs)
    {C' : OpenComposition.OpenComponent S' Obs' Dist' Int' Ext} {init' : S'}
    (c' : OpenComposition.InterfaceContract C' init') (obs' : (Ext → Nat) → Obs')
    {RC : Process QC (QX × BC)} {πC : S → QC} {πC' : S' → QC}
    {drawQ : QC → Ext → Nat} {MC : SlackDist QC}
    (channel : Bool → Nat → Env → Bool)
    (simX : SubstrateLaxSim G envDraw jointAdm RX πX σ MX)
    (simC : OpenSubLaxSim C c.tol obs RC πC drawQ σ MC MX πX simX.EpochX simX.EpochQX)
    (simC' : OpenSubLaxSim C' c'.tol obs' RC πC' drawQ σ MC MX πX simX.EpochX simX.EpochQX)
    (le : OpenSubLaxSim.SlackLe simC' simC)
    {guardQ KQ : QX × QC → Prop}
    (certQ : Viability.Certificate (closedMacroProcess RX RC drawQ) guardQ KQ)
    (x_crit : Ext → Nat) (Δ : Nat)
    (absorb :
      (closed_laxSim strict_σ Mstride stride_le c obs channel simX simC).α Δ +
      (closed_laxSim strict_σ Mstride stride_le c obs channel simX simC).ε ≤ Δ)
    (margin : ∀ (q : QX × QC) (x : Ext → Nat) (p : QC), guardQ q →
      (OpenComposition.SlackDist.max MX MC).d (πX x, p) q ≤
        (closed_laxSim strict_σ Mstride stride_le c obs channel simX simC).β Δ +
        (closed_laxSim strict_σ Mstride stride_le c obs channel simX simC).η →
      ∀ k, x_crit k ≤ x k)
    {x₀ : Ext → Nat} (epX₀ : simX.EpochX (σ 0) x₀) (epC₀' : simC'.Epoch (σ 0) init')
    (initQ : KQ (πX x₀, πC' init')) :
    Viability.Kernel (OpenComposition.closedProcess C' c' obs' channel G envDraw jointAdm)
      (OpenComposition.closedGuard C' c' x_crit) (x₀, init') := by
  have hOne : ∀ r, closeOneStepGain simX simC' r ≤ closeOneStepGain simX simC r := fun r =>
    CoreHelpers.natMax_le
      (Nat.le_trans
        (Nat.add_le_add_right (simX.β_mono (Nat.le_refl r) (le.drawMod_le r)) simX.η)
        (CoreHelpers.le_natMax_left _ _))
      (Nat.le_trans (le.excursion_le r r) (CoreHelpers.le_natMax_right _ _))
  have hExc : Viability.iterMap (closeOneStepGain simX simC') (Mstride - 1) Δ ≤
      Viability.iterMap (closeOneStepGain simX simC) (Mstride - 1) Δ :=
    iterMap_le_iterMap hOne (fun h => closeOneStepGain_mono simX simC h) (Mstride - 1)
      (Nat.le_refl Δ)
  have hBlock : closeBlockGain simX simC' Mstride Δ ≤ closeBlockGain simX simC Mstride Δ :=
    CoreHelpers.natMax_le
      (Nat.le_trans
        (simX.gain_mono (Nat.le_refl Δ)
          (Nat.le_trans (le.drawMod_le _) (simC.drawMod_mono hExc)))
        (CoreHelpers.le_natMax_left _ _))
      (Nat.le_trans
        (Nat.le_trans (le.gain_le Δ _) (simC.gain_mono (Nat.le_refl Δ) hExc))
        (CoreHelpers.le_natMax_right _ _))
  have hε : CoreHelpers.natMax simX.ε simC'.ε ≤ CoreHelpers.natMax simX.ε simC.ε :=
    CoreHelpers.natMax_le (CoreHelpers.le_natMax_left _ _)
      (Nat.le_trans le.ε_le (CoreHelpers.le_natMax_right _ _))
  have absorb' :
      (closed_laxSim strict_σ Mstride stride_le c' obs' channel simX simC').α Δ +
      (closed_laxSim strict_σ Mstride stride_le c' obs' channel simX simC').ε ≤ Δ :=
    Nat.le_trans (Nat.add_le_add hBlock hε) absorb
  exact closed_lax_kernel strict_σ Mstride stride_le c' obs' channel simX simC' certQ x_crit Δ
    absorb'
    (fun q u hq hd => margin q u.1 (πC' u.2) hq (Nat.le_trans hd (Nat.add_le_add_right hExc 0)))
    epX₀ epC₀' initQ

/-! ## N parts over one substrate -/

/-- Right-associated product of the parts' macro processes over a non-empty list. -/
def listPortProcess {α Q QX BQ : Type} (R : α → Process Q (QX × BQ)) (head : α) :
    (tail : List α) →
    Process (OpenComposition.ListCarrier Q tail) (QX × OpenComposition.ListCarrier BQ tail)
  | [] => R head
  | next :: rest => pairPortProcess (R head) (listPortProcess R next rest)

/-- Right-associated product of the parts' macro projections over a non-empty list. -/
def composeListProj {α S Q : Type} (π : α → S → Q) (head : α) :
    (tail : List α) → OpenComposition.ListCarrier S tail → OpenComposition.ListCarrier Q tail
  | [] => π head
  | next :: rest => fun s => (π head s.1, composeListProj π next rest s.2)

/-- Sum of the parts' macro boundary draws over a non-empty list. -/
def composeListDrawQ {α Q Ext : Type} (drawQ : α → Q → Ext → Nat) (head : α) :
    (tail : List α) → OpenComposition.ListCarrier Q tail → Ext → Nat
  | [] => drawQ head
  | next :: rest => fun q k => drawQ head q.1 k + composeListDrawQ drawQ next rest q.2 k

/-- Right-associated max metric over the parts' macro states. -/
def composeListMetric {α Q : Type} (M : α → SlackDist Q) (head : α) :
    (tail : List α) → SlackDist (OpenComposition.ListCarrier Q tail)
  | [] => M head
  | next :: rest => OpenComposition.SlackDist.max (M head) (composeListMetric M next rest)

/-- Right-associated fold of `OpenSubLaxSim.compose` over a non-empty list of parts on one
substrate: an open lax simulation of `composeListComponent comp head tail`. -/
def composeListSim {α S Obs Dist Int Ext QX Q BQ : Type}
    {comp : α → OpenComposition.OpenComponent S Obs Dist Int Ext} {init : α → S}
    (contract : (i : α) → OpenComposition.InterfaceContract (comp i) (init i))
    {obsFn : (Ext → Nat) → Obs}
    {R : α → Process Q (QX × BQ)} {π : α → S → Q} {drawQ : α → Q → Ext → Nat}
    {σ : Nat → Nat} {M : α → SlackDist Q} {MX : SlackDist QX} {πX : (Ext → Nat) → QX}
    {EpochX : Nat → (Ext → Nat) → Prop} {EpochQX : Nat → QX → Prop}
    (sim : (i : α) → OpenSubLaxSim (comp i) (contract i).tol obsFn (R i) (π i) (drawQ i)
      σ (M i) MX πX EpochX EpochQX)
    (head : α) : (tail : List α) →
    OpenSubLaxSim (OpenComposition.composeListComponent comp head tail)
      (OpenComposition.composeListContract contract head tail).tol
      (OpenComposition.composeListObs obsFn tail)
      (listPortProcess R head tail) (composeListProj π head tail)
      (composeListDrawQ drawQ head tail) σ (composeListMetric M head tail) MX πX EpochX EpochQX
  | [] => sim head
  | next :: rest => (sim head).compose (composeListSim contract sim next rest)

/-- The list composite's draw modulus is the sum of the parts' draw moduli. -/
theorem composeListSim_drawMod_eq_sum {α S Obs Dist Int Ext QX Q BQ : Type}
    {comp : α → OpenComposition.OpenComponent S Obs Dist Int Ext} {init : α → S}
    (contract : (i : α) → OpenComposition.InterfaceContract (comp i) (init i))
    {obsFn : (Ext → Nat) → Obs}
    {R : α → Process Q (QX × BQ)} {π : α → S → Q} {drawQ : α → Q → Ext → Nat}
    {σ : Nat → Nat} {M : α → SlackDist Q} {MX : SlackDist QX} {πX : (Ext → Nat) → QX}
    {EpochX : Nat → (Ext → Nat) → Prop} {EpochQX : Nat → QX → Prop}
    (sim : (i : α) → OpenSubLaxSim (comp i) (contract i).tol obsFn (R i) (π i) (drawQ i)
      σ (M i) MX πX EpochX EpochQX)
    (r : Nat) : ∀ (tail : List α) (head : α),
      (composeListSim contract sim head tail).drawMod r =
        OpenComposition.listSum (fun i => (sim i).drawMod r) head tail
  | [], _ => rfl
  | next :: rest, head => by
    show (sim head).drawMod r + (composeListSim contract sim next rest).drawMod r =
      (sim head).drawMod r + OpenComposition.listSum (fun i => (sim i).drawMod r) next rest
    rw [composeListSim_drawMod_eq_sum contract sim r rest next]

/-- The list composite's gain is the max of the parts' gains. -/
theorem composeListSim_gain_eq_max {α S Obs Dist Int Ext QX Q BQ : Type}
    {comp : α → OpenComposition.OpenComponent S Obs Dist Int Ext} {init : α → S}
    (contract : (i : α) → OpenComposition.InterfaceContract (comp i) (init i))
    {obsFn : (Ext → Nat) → Obs}
    {R : α → Process Q (QX × BQ)} {π : α → S → Q} {drawQ : α → Q → Ext → Nat}
    {σ : Nat → Nat} {M : α → SlackDist Q} {MX : SlackDist QX} {πX : (Ext → Nat) → QX}
    {EpochX : Nat → (Ext → Nat) → Prop} {EpochQX : Nat → QX → Prop}
    (sim : (i : α) → OpenSubLaxSim (comp i) (contract i).tol obsFn (R i) (π i) (drawQ i)
      σ (M i) MX πX EpochX EpochQX)
    (r rX : Nat) : ∀ (tail : List α) (head : α),
      (composeListSim contract sim head tail).gain r rX =
        OpenComposition.listMax (fun i => (sim i).gain r rX) head tail
  | [], _ => rfl
  | next :: rest, head => by
    show CoreHelpers.natMax ((sim head).gain r rX) ((composeListSim contract sim next rest).gain r rX) =
      CoreHelpers.natMax ((sim head).gain r rX)
        (OpenComposition.listMax (fun i => (sim i).gain r rX) next rest)
    rw [composeListSim_gain_eq_max contract sim r rX rest next]

/-- The list composite's slack `ε` is the max of the parts' slacks. -/
theorem composeListSim_ε_eq_max {α S Obs Dist Int Ext QX Q BQ : Type}
    {comp : α → OpenComposition.OpenComponent S Obs Dist Int Ext} {init : α → S}
    (contract : (i : α) → OpenComposition.InterfaceContract (comp i) (init i))
    {obsFn : (Ext → Nat) → Obs}
    {R : α → Process Q (QX × BQ)} {π : α → S → Q} {drawQ : α → Q → Ext → Nat}
    {σ : Nat → Nat} {M : α → SlackDist Q} {MX : SlackDist QX} {πX : (Ext → Nat) → QX}
    {EpochX : Nat → (Ext → Nat) → Prop} {EpochQX : Nat → QX → Prop}
    (sim : (i : α) → OpenSubLaxSim (comp i) (contract i).tol obsFn (R i) (π i) (drawQ i)
      σ (M i) MX πX EpochX EpochQX) :
    ∀ (tail : List α) (head : α),
      (composeListSim contract sim head tail).ε =
        OpenComposition.listMax (fun i => (sim i).ε) head tail
  | [], _ => rfl
  | next :: rest, head => by
    show CoreHelpers.natMax (sim head).ε (composeListSim contract sim next rest).ε =
      CoreHelpers.natMax (sim head).ε (OpenComposition.listMax (fun i => (sim i).ε) next rest)
    rw [composeListSim_ε_eq_max contract sim rest next]

/-- The list composite's one-step excursion bound `β r rX + η` is the max of the parts'. -/
theorem composeListSim_excursion_eq_max {α S Obs Dist Int Ext QX Q BQ : Type}
    {comp : α → OpenComposition.OpenComponent S Obs Dist Int Ext} {init : α → S}
    (contract : (i : α) → OpenComposition.InterfaceContract (comp i) (init i))
    {obsFn : (Ext → Nat) → Obs}
    {R : α → Process Q (QX × BQ)} {π : α → S → Q} {drawQ : α → Q → Ext → Nat}
    {σ : Nat → Nat} {M : α → SlackDist Q} {MX : SlackDist QX} {πX : (Ext → Nat) → QX}
    {EpochX : Nat → (Ext → Nat) → Prop} {EpochQX : Nat → QX → Prop}
    (sim : (i : α) → OpenSubLaxSim (comp i) (contract i).tol obsFn (R i) (π i) (drawQ i)
      σ (M i) MX πX EpochX EpochQX)
    (r rX : Nat) : ∀ (tail : List α) (head : α),
      (composeListSim contract sim head tail).β r rX + (composeListSim contract sim head tail).η =
        OpenComposition.listMax (fun i => (sim i).β r rX + (sim i).η) head tail
  | [], _ => rfl
  | next :: rest, head => by
    show CoreHelpers.natMax ((sim head).β r rX + (sim head).η)
        ((composeListSim contract sim next rest).β r rX +
          (composeListSim contract sim next rest).η) =
      CoreHelpers.natMax ((sim head).β r rX + (sim head).η)
        (OpenComposition.listMax (fun i => (sim i).β r rX + (sim i).η) next rest)
    rw [composeListSim_excursion_eq_max contract sim r rX rest next]

/-- The list composite is in its epoch at the composed initial state when every part is. -/
theorem composeListSim_epoch_init {α S Obs Dist Int Ext QX Q BQ : Type}
    {comp : α → OpenComposition.OpenComponent S Obs Dist Int Ext} {init : α → S}
    (contract : (i : α) → OpenComposition.InterfaceContract (comp i) (init i))
    {obsFn : (Ext → Nat) → Obs}
    {R : α → Process Q (QX × BQ)} {π : α → S → Q} {drawQ : α → Q → Ext → Nat}
    {σ : Nat → Nat} {M : α → SlackDist Q} {MX : SlackDist QX} {πX : (Ext → Nat) → QX}
    {EpochX : Nat → (Ext → Nat) → Prop} {EpochQX : Nat → QX → Prop}
    (sim : (i : α) → OpenSubLaxSim (comp i) (contract i).tol obsFn (R i) (π i) (drawQ i)
      σ (M i) MX πX EpochX EpochQX)
    (t : Nat) : ∀ (tail : List α) (head : α),
      (∀ i, i = head ∨ i ∈ tail → (sim i).Epoch t (init i)) →
      (composeListSim contract sim head tail).Epoch t
        (OpenComposition.composeListInit init head tail)
  | [], head, h => h head (Or.inl rfl)
  | next :: rest, head, h =>
    And.intro (h head (Or.inl rfl))
      (composeListSim_epoch_init contract sim t rest next
        (fun i hi => h i (Or.inr (ListTests.mem_cons_iff.mpr hi))))

/-- The closing law's absorption and margin radius for the list composite, in the parts' own
moduli: with excursion radius `ρ` bounding `Mstride - 1` iterates of the summed one-step map
from `Δ`, the condition `max(substrate gain at (Δ, sum of draw moduli at ρ), max of part gains
at (Δ, ρ)) + max(substrate ε, part ε) ≤ Δ` gives `α Δ + ε ≤ Δ` and `β Δ + η ≤ ρ` of
`closed_laxSim` applied to `composeListSim`. -/
theorem composeList_closed_absorb
    {α S Obs Dist Int Ext Env QX BX Q BQ : Type}
    {G : Ext → (Ext → Nat) → Nat} {envDraw : Env → Ext → Nat} {jointAdm : Env → Prop}
    {RX : Process QX ((Ext → Nat) × BX)} {πX : (Ext → Nat) → QX} {σ : Nat → Nat}
    (strict_σ : Strict σ) (Mstride : Nat) (stride_le : ∀ k, σ (k + 1) - σ k ≤ Mstride)
    {MX : SlackDist QX}
    {comp : α → OpenComposition.OpenComponent S Obs Dist Int Ext} {init : α → S}
    (contract : (i : α) → OpenComposition.InterfaceContract (comp i) (init i))
    (obsFn : (Ext → Nat) → Obs)
    {R : α → Process Q (QX × BQ)} {π : α → S → Q} {drawQ : α → Q → Ext → Nat}
    {M : α → SlackDist Q} (channel : Bool → Nat → Env → Bool)
    (simX : SubstrateLaxSim G envDraw jointAdm RX πX σ MX)
    (sim : (i : α) → OpenSubLaxSim (comp i) (contract i).tol obsFn (R i) (π i) (drawQ i)
      σ (M i) MX πX simX.EpochX simX.EpochQX)
    (head : α) (tail : List α) (Δ ρ : Nat)
    (excursion : Viability.iterMap
      (fun r => CoreHelpers.natMax
        (simX.β r (OpenComposition.listSum (fun i => (sim i).drawMod r) head tail) + simX.η)
        (OpenComposition.listMax (fun i => (sim i).β r r + (sim i).η) head tail))
      (Mstride - 1) Δ ≤ ρ)
    (absorb : CoreHelpers.natMax
        (simX.gain Δ (OpenComposition.listSum (fun i => (sim i).drawMod ρ) head tail))
        (OpenComposition.listMax (fun i => (sim i).gain Δ ρ) head tail) +
      CoreHelpers.natMax simX.ε (OpenComposition.listMax (fun i => (sim i).ε) head tail) ≤ Δ) :
    ((closed_laxSim strict_σ Mstride stride_le
        (OpenComposition.composeListContract contract head tail)
        (OpenComposition.composeListObs obsFn tail) channel simX
        (composeListSim contract sim head tail)).α Δ +
     (closed_laxSim strict_σ Mstride stride_le
        (OpenComposition.composeListContract contract head tail)
        (OpenComposition.composeListObs obsFn tail) channel simX
        (composeListSim contract sim head tail)).ε ≤ Δ) ∧
    ((closed_laxSim strict_σ Mstride stride_le
        (OpenComposition.composeListContract contract head tail)
        (OpenComposition.composeListObs obsFn tail) channel simX
        (composeListSim contract sim head tail)).β Δ +
     (closed_laxSim strict_σ Mstride stride_le
        (OpenComposition.composeListContract contract head tail)
        (OpenComposition.composeListObs obsFn tail) channel simX
        (composeListSim contract sim head tail)).η ≤ ρ) := by
  have hOne : ∀ r, closeOneStepGain simX (composeListSim contract sim head tail) r =
      CoreHelpers.natMax
        (simX.β r (OpenComposition.listSum (fun i => (sim i).drawMod r) head tail) + simX.η)
        (OpenComposition.listMax (fun i => (sim i).β r r + (sim i).η) head tail) := fun r => by
    show CoreHelpers.natMax
        (simX.β r ((composeListSim contract sim head tail).drawMod r) + simX.η)
        ((composeListSim contract sim head tail).β r r +
          (composeListSim contract sim head tail).η) = _
    rw [composeListSim_drawMod_eq_sum contract sim r tail head,
      composeListSim_excursion_eq_max contract sim r r tail head]
  have hExc : Viability.iterMap (closeOneStepGain simX (composeListSim contract sim head tail))
      (Mstride - 1) Δ ≤ ρ :=
    Nat.le_trans (Nat.le_of_eq (iterMap_congr hOne (Mstride - 1) Δ)) excursion
  have hBlock : closeBlockGain simX (composeListSim contract sim head tail) Mstride Δ ≤
      CoreHelpers.natMax
        (simX.gain Δ (OpenComposition.listSum (fun i => (sim i).drawMod ρ) head tail))
        (OpenComposition.listMax (fun i => (sim i).gain Δ ρ) head tail) :=
    CoreHelpers.natMax_le
      (Nat.le_trans
        (simX.gain_mono (Nat.le_refl Δ)
          (Nat.le_trans ((composeListSim contract sim head tail).drawMod_mono hExc)
            (Nat.le_of_eq (composeListSim_drawMod_eq_sum contract sim ρ tail head))))
        (CoreHelpers.le_natMax_left _ _))
      (Nat.le_trans
        (Nat.le_trans ((composeListSim contract sim head tail).gain_mono (Nat.le_refl Δ) hExc)
          (Nat.le_of_eq (composeListSim_gain_eq_max contract sim Δ ρ tail head)))
        (CoreHelpers.le_natMax_right _ _))
  have hε : CoreHelpers.natMax simX.ε (composeListSim contract sim head tail).ε =
      CoreHelpers.natMax simX.ε (OpenComposition.listMax (fun i => (sim i).ε) head tail) :=
    congrArg (CoreHelpers.natMax simX.ε) (composeListSim_ε_eq_max contract sim tail head)
  exact ⟨Nat.le_trans (Nat.add_le_add hBlock (Nat.le_of_eq hε)) absorb,
    Nat.add_le_add_right hExc 0⟩

/-- **N components coupled through one substrate have the kernel under one accumulated
condition in the parts' own moduli** (`composeList_closed_lax_kernel`): with excursion radius ρ
(ρ = Δ at stride 1), `max(substrate gain at (Δ, sum of draw moduli at ρ), max of part gains at
(Δ, ρ)) + max(substrate ε, part ε) ≤ Δ`, a macro certificate of the list's macro process, a
macro-value margin at radius ρ and initial epochs of the substrate and of every part give
`Viability.Kernel` of the closed list composite from `(x₀, composeListInit init head tail)`. -/
theorem composeList_closed_lax_kernel
    {α S Obs Dist Int Ext Env QX BX Q BQ : Type}
    {G : Ext → (Ext → Nat) → Nat} {envDraw : Env → Ext → Nat} {jointAdm : Env → Prop}
    {RX : Process QX ((Ext → Nat) × BX)} {πX : (Ext → Nat) → QX} {σ : Nat → Nat}
    (strict_σ : Strict σ) (Mstride : Nat) (stride_le : ∀ k, σ (k + 1) - σ k ≤ Mstride)
    {MX : SlackDist QX}
    {comp : α → OpenComposition.OpenComponent S Obs Dist Int Ext} {init : α → S}
    (contract : (i : α) → OpenComposition.InterfaceContract (comp i) (init i))
    (obsFn : (Ext → Nat) → Obs)
    {R : α → Process Q (QX × BQ)} {π : α → S → Q} {drawQ : α → Q → Ext → Nat}
    {M : α → SlackDist Q} (channel : Bool → Nat → Env → Bool)
    (simX : SubstrateLaxSim G envDraw jointAdm RX πX σ MX)
    (sim : (i : α) → OpenSubLaxSim (comp i) (contract i).tol obsFn (R i) (π i) (drawQ i)
      σ (M i) MX πX simX.EpochX simX.EpochQX)
    (head : α) (tail : List α)
    {guardQ KQ : QX × OpenComposition.ListCarrier Q tail → Prop}
    (certQ : Viability.Certificate
      (closedMacroProcess RX (listPortProcess R head tail) (composeListDrawQ drawQ head tail))
      guardQ KQ)
    (x_crit : Ext → Nat) (Δ ρ : Nat)
    (excursion : Viability.iterMap
      (fun r => CoreHelpers.natMax
        (simX.β r (OpenComposition.listSum (fun i => (sim i).drawMod r) head tail) + simX.η)
        (OpenComposition.listMax (fun i => (sim i).β r r + (sim i).η) head tail))
      (Mstride - 1) Δ ≤ ρ)
    (absorb : CoreHelpers.natMax
        (simX.gain Δ (OpenComposition.listSum (fun i => (sim i).drawMod ρ) head tail))
        (OpenComposition.listMax (fun i => (sim i).gain Δ ρ) head tail) +
      CoreHelpers.natMax simX.ε (OpenComposition.listMax (fun i => (sim i).ε) head tail) ≤ Δ)
    (margin : ∀ (q : QX × OpenComposition.ListCarrier Q tail) (x : Ext → Nat)
        (p : OpenComposition.ListCarrier Q tail), guardQ q →
      (OpenComposition.SlackDist.max MX (composeListMetric M head tail)).d (πX x, p) q ≤ ρ →
      ∀ k, x_crit k ≤ x k)
    {x₀ : Ext → Nat} (epX₀ : simX.EpochX (σ 0) x₀)
    (ep₀ : ∀ i, i = head ∨ i ∈ tail → (sim i).Epoch (σ 0) (init i))
    (initQ : KQ (πX x₀,
      composeListProj π head tail (OpenComposition.composeListInit init head tail))) :
    Viability.Kernel
      (OpenComposition.closedProcess (OpenComposition.composeListComponent comp head tail)
        (OpenComposition.composeListContract contract head tail)
        (OpenComposition.composeListObs obsFn tail) channel G envDraw jointAdm)
      (OpenComposition.closedGuard (OpenComposition.composeListComponent comp head tail)
        (OpenComposition.composeListContract contract head tail) x_crit)
      (x₀, OpenComposition.composeListInit init head tail) := by
  have hab := composeList_closed_absorb strict_σ Mstride stride_le contract obsFn channel simX sim
    head tail Δ ρ excursion absorb
  exact closed_lax_kernel strict_σ Mstride stride_le
    (OpenComposition.composeListContract contract head tail)
    (OpenComposition.composeListObs obsFn tail) channel simX
    (composeListSim contract sim head tail) certQ x_crit Δ hab.1
    (fun q u hq hd => margin q u.1 (composeListProj π head tail u.2) hq (Nat.le_trans hd hab.2))
    epX₀ (composeListSim_epoch_init contract sim (σ 0) tail head ep₀) initQ

/-! ## Parts with the excursion measured against macro paths -/

/-- Product of two open path simulations over one shared, still-open substrate: the fields of
`OpenSubLaxSim.compose`, with the path the pair of the parts' paths and the one-step path bound
the max of the parts' `β r rX + η`, carried inside `β` with `η := 0`. -/
def OpenSubPathSim.compose
    {SA ObsA DistA IntA SB ObsB DistB IntB Ext QX QA BA QB BB : Type}
    {A : OpenComposition.OpenComponent SA ObsA DistA IntA Ext}
    {B : OpenComposition.OpenComponent SB ObsB DistB IntB Ext}
    {tolA : ObsA × Bool → DistA → Prop} {tolB : ObsB × Bool → DistB → Prop}
    {obsA : (Ext → Nat) → ObsA} {obsB : (Ext → Nat) → ObsB}
    {RA : Process QA (QX × BA)} {RB : Process QB (QX × BB)}
    {πA : SA → QA} {πB : SB → QB} {drawQA : QA → Ext → Nat} {drawQB : QB → Ext → Nat}
    {σ : Nat → Nat} {MA : SlackDist QA} {MB : SlackDist QB} {MX : SlackDist QX}
    {πX : (Ext → Nat) → QX} {EpochX : Nat → (Ext → Nat) → Prop} {EpochQX : Nat → QX → Prop}
    (simA : OpenSubPathSim A tolA obsA RA πA drawQA σ MA MX πX EpochX EpochQX)
    (simB : OpenSubPathSim B tolB obsB RB πB drawQB σ MB MX πX EpochX EpochQX) :
    OpenSubPathSim (OpenComposition.OpenComponent.compose A B) (composeTol tolA tolB)
      (fun x => (obsA x, obsB x)) (pairPortProcess RA RB)
      (fun s => (πA s.1, πB s.2)) (fun q k => drawQA q.1 k + drawQB q.2 k)
      σ (OpenComposition.SlackDist.max MA MB) MX πX EpochX EpochQX where
  Epoch t s := simA.Epoch t s.1 ∧ simB.Epoch t s.2
  EpochQ k q := simA.EpochQ k q.1 ∧ simB.EpochQ k q.2
  epoch_step t s a s' ep epX hstep :=
    ⟨simA.epoch_step t s.1 (a.1, a.2.1, a.2.2.1) s'.1 ep.1 epX
      ⟨hstep.1.1, congrArg Prod.fst hstep.2⟩,
     simB.epoch_step t s.2 (a.1, a.2.1, a.2.2.2) s'.2 ep.2 epX
      ⟨hstep.1.2, congrArg Prod.snd hstep.2⟩⟩
  epoch_proj k s ep := ⟨simA.epoch_proj k s.1 ep.1, simB.epoch_proj k s.2 ep.2⟩
  gain r rX := CoreHelpers.natMax (simA.gain r rX) (simB.gain r rX)
  gain_mono h₁ h₂ :=
    CoreHelpers.natMax_le
      (Nat.le_trans (simA.gain_mono h₁ h₂) (CoreHelpers.le_natMax_left _ _))
      (Nat.le_trans (simB.gain_mono h₁ h₂) (CoreHelpers.le_natMax_right _ _))
  ε := CoreHelpers.natMax simA.ε simB.ε
  β r rX := CoreHelpers.natMax (simA.β r rX + simA.η) (simB.β r rX + simB.η)
  β_mono h₁ h₂ :=
    CoreHelpers.natMax_le
      (Nat.le_trans (Nat.add_le_add_right (simA.β_mono h₁ h₂) simA.η)
        (CoreHelpers.le_natMax_left _ _))
      (Nat.le_trans (Nat.add_le_add_right (simB.β_mono h₁ h₂) simB.η)
        (CoreHelpers.le_natMax_right _ _))
  β_ge_left r rX :=
    Nat.le_trans (simA.β_ge_left r rX)
      (Nat.le_trans (Nat.le_add_right _ simA.η) (CoreHelpers.le_natMax_left _ _))
  η := 0
  drawMod r := simA.drawMod r + simB.drawMod r
  drawMod_mono h := Nat.add_le_add (simA.drawMod_mono h) (simB.drawMod_mono h)
  draw_lip t s q r k ep hd :=
    Nat.le_trans (distNat_add_le (A.drawExt s.1 k) (drawQA q.1 k) (B.drawExt s.2 k) (drawQB q.2 k))
      (Nat.add_le_add
        (simA.draw_lip t s.1 q.1 r k ep.1 (Nat.le_trans (CoreHelpers.le_natMax_left _ _) hd))
        (simB.draw_lip t s.2 q.2 r k ep.2 (Nat.le_trans (CoreHelpers.le_natMax_right _ _) hd)))
  sim_block k s q qX r rX w s' ep epQ epQX d_le hw w_len tr := by
    obtain ⟨wA, wB, lA, lB, trA, trB, hwA, hwB⟩ :=
      openPort_compose_trace (fun x => (∃ t, EpochX t x) ∧ MX.d (πX x) qX ≤ rX) tr hw
    obtain ⟨bA, qA', stepA, epA', dA'⟩ :=
      simA.sim_block k s.1 q.1 qX r rX wA s'.1 ep.1 epQ.1 epQX
        (Nat.le_trans (CoreHelpers.le_natMax_left _ _) d_le) hwA (lA.trans w_len) trA
    obtain ⟨bB, qB', stepB, epB', dB'⟩ :=
      simB.sim_block k s.2 q.2 qX r rX wB s'.2 ep.2 epQ.2 epQX
        (Nat.le_trans (CoreHelpers.le_natMax_right _ _) d_le) hwB (lB.trans w_len) trB
    exact ⟨(bA, bB), (qA', qB'), ⟨stepA, stepB⟩, ⟨epA', epB'⟩,
      CoreHelpers.natMax_le
        (Nat.le_trans dA'
          (Nat.add_le_add (CoreHelpers.le_natMax_left _ _) (CoreHelpers.le_natMax_left _ _)))
        (Nat.le_trans dB'
          (Nat.add_le_add (CoreHelpers.le_natMax_right _ _) (CoreHelpers.le_natMax_right _ _)))⟩
  pathA q qX i := (simA.pathA q.1 qX i, simB.pathA q.2 qX i)
  path_zero q qX := by
    show (simA.pathA q.1 qX 0, simB.pathA q.2 qX 0) = q
    rw [simA.path_zero, simB.path_zero]
  path_step k s q qX r rX i t xSub al d s' ep epX epQ epQX d_le dX hstep :=
    CoreHelpers.natMax_le
      (Nat.le_trans
        (simA.path_step k s.1 q.1 qX r rX i t xSub al d.1 s'.1 ep.1 epX epQ.1 epQX
          (Nat.le_trans (CoreHelpers.le_natMax_left _ _) d_le) dX
          ⟨hstep.1.1, congrArg Prod.fst hstep.2⟩)
        (Nat.le_trans (CoreHelpers.le_natMax_left _ _) (Nat.le_add_right _ 0)))
      (Nat.le_trans
        (simB.path_step k s.2 q.2 qX r rX i t xSub al d.2 s'.2 ep.2 epX epQ.2 epQX
          (Nat.le_trans (CoreHelpers.le_natMax_right _ _) d_le) dX
          ⟨hstep.1.2, congrArg Prod.snd hstep.2⟩)
        (Nat.le_trans (CoreHelpers.le_natMax_right _ _) (Nat.le_add_right _ 0)))

/-- Right-associated fold of `OpenSubPathSim.compose` over a non-empty list of parts on one
substrate: an open path simulation of `composeListComponent comp head tail`. -/
def composeListPathSim {α S Obs Dist Int Ext QX Q BQ : Type}
    {comp : α → OpenComposition.OpenComponent S Obs Dist Int Ext} {init : α → S}
    (contract : (i : α) → OpenComposition.InterfaceContract (comp i) (init i))
    {obsFn : (Ext → Nat) → Obs}
    {R : α → Process Q (QX × BQ)} {π : α → S → Q} {drawQ : α → Q → Ext → Nat}
    {σ : Nat → Nat} {M : α → SlackDist Q} {MX : SlackDist QX} {πX : (Ext → Nat) → QX}
    {EpochX : Nat → (Ext → Nat) → Prop} {EpochQX : Nat → QX → Prop}
    (sim : (i : α) → OpenSubPathSim (comp i) (contract i).tol obsFn (R i) (π i) (drawQ i)
      σ (M i) MX πX EpochX EpochQX)
    (head : α) : (tail : List α) →
    OpenSubPathSim (OpenComposition.composeListComponent comp head tail)
      (OpenComposition.composeListContract contract head tail).tol
      (OpenComposition.composeListObs obsFn tail)
      (listPortProcess R head tail) (composeListProj π head tail)
      (composeListDrawQ drawQ head tail) σ (composeListMetric M head tail) MX πX EpochX EpochQX
  | [] => sim head
  | next :: rest => (sim head).compose (composeListPathSim contract sim next rest)

/-! ## Witness `ThreePartWitness` -/

namespace ThreePartWitness

open CoupledSmallGainWitness

/-! ### Substrate of range 240 -/

def G240 (_ : Unit) (e : Unit → Nat) : Nat := (240 - e ()) / 2

def subStep240 (x h : Unit → Nat) : Unit → Nat :=
  RegimeMargin.Coupled.Indexed.step RegimeMargin.Drawn.whole G240 h x

def RX240 : Process Nat ((Unit → Nat) × Unit) where
  step qX a qX' := qX' = subStep240 (fun _ => qX) a.1 ()

def epochX240 (_ : Nat) (x : Unit → Nat) : Prop := x () ≤ 240
def epochQX240 (_ : Nat) (qX : Nat) : Prop := qX ≤ 240

def simX240 : SubstrateLaxSim G240 sgEnvDraw sgJointAdm RX240 (fun x => x ()) id SlackDist.nat where
  EpochX := epochX240
  EpochQX := epochQX240
  epoch_step _ x a x' epX hstep := by
    obtain ⟨_, rfl⟩ := hstep
    exact halfStep_le 240 (x ()) (a.1 () + sgEnvDraw a.2 ()) epX
  epoch_proj _ _ epX := epX
  gain rX rH := (rX + rH + 1) / 2
  gain_mono hX hH := div_mono_nat (Nat.add_le_add_right (Nat.add_le_add hX hH) 1) 2
  ε := 0
  β rX rH := rX + rH + 240
  β_mono hX hH := Nat.add_le_add_right (Nat.add_le_add hX hH) 240
  β_ge_left rX rH := Nat.le_trans (Nat.le_add_right rX rH) (Nat.le_add_right _ 240)
  η := 0
  sim_block k x qX hQ rX rH wX x' epX epQX dX hwX hlen trX := by
    have hw1 : wX.length = 1 := hlen.trans (succ_sub_self k)
    cases wX with
    | nil => exact absurd hw1.symm (Naturals.succ_ne_zero 0)
    | cons a rest =>
      cases rest with
      | cons _ _ => exact absurd (Nat.succ.inj hw1) (Naturals.succ_ne_zero _)
      | nil =>
        cases trX with
        | cons hstep htr =>
          cases htr with
          | nil =>
            obtain ⟨_, rfl⟩ := hstep
            have hH := hwX a (ListTests.mem_cons_iff.mpr (Or.inl rfl)) ()
            have hde : distNat (x () - (a.1 () + sgEnvDraw a.2 ())) (qX - hQ ()) ≤ rX + rH := by
              show distNat (x () - (a.1 () + 0)) (qX - hQ ()) ≤ rX + rH
              exact Nat.le_trans (distNat_sub_le (x ()) qX (a.1 ()) (hQ ())) (Nat.add_le_add dX hH)
            have hl := half_step_lip 240 (x () - (a.1 () + 0)) (qX - hQ ())
              (Nat.le_trans (Nat.sub_le _ _) epX) (Nat.le_trans (Nat.sub_le _ _) epQX)
            have hdRes : distNat (subStep240 x (fun j => a.1 j + sgEnvDraw a.2 j) ())
                (subStep240 (fun _ => qX) hQ ()) ≤ (rX + rH + 1) / 2 + 0 :=
              Nat.le_trans hl
                (Nat.le_trans (div_mono_nat (Nat.add_le_add_right hde 1) 2) (Nat.le_refl _))
            have heqQ' : epochQX240 (k + 1) (subStep240 (fun _ => qX) hQ ()) :=
              halfStep_le 240 qX (hQ ()) epQX
            exact ⟨(), subStep240 (fun _ => qX) hQ (), rfl, heqQ', hdRes⟩
  step_excursion k x qX _ rX rH _ h env x' epX epQX _ _ hstep := by
    obtain ⟨_, rfl⟩ := hstep
    have hq : qX ≤ 240 := epQX
    have hx : subStep240 x (fun k => h k + sgEnvDraw env k) () ≤ 240 :=
      halfStep_le 240 (x ()) (h () + 0) epX
    show distNat (subStep240 x (fun k => h k + sgEnvDraw env k) ()) qX ≤ rX + rH + 240 + 0
    exact Nat.le_trans (distNat_le_of_le hx hq)
      (Nat.le_trans (Nat.le_add_left 240 (rX + rH)) (Nat.le_add_right _ 0))

/-! ### Parts: divisor `k` in the draw, a phase bit in the draw when `bit`, a disturbance -/

/-- A part with state `(u, phase)`: it moves to `(u + min 240 x) / 3`, plus `1` under the
disturbance `true`, and flips its phase; it draws `u / k`, plus `1` when `bit` and the phase are
both set. -/
def partComp (k : Nat) (bit : Bool) :
    OpenComposition.OpenComponent (Nat × Bool) Nat Bool Empty Unit where
  next st oa d := ((st.1 + CoreHelpers.natMin 240 oa.1) / 3 + (if d then 1 else 0), !st.2)
  drawInt _ e := Empty.elim e
  drawExt st _ := st.1 / k + (if bit && st.2 then 1 else 0)
  emitAlarm _ _ := false
  silenceLoad _ := 0
  favours _ := False

theorem phase_draw_le (b c : Bool) : (if b && c then 1 else 0) ≤ (if b then 1 else 0) := by
  cases b <;> cases c <;> decide

theorem partDraw_le_cap (k : Nat) (bit : Bool) (st : Nat × Bool) (hK : st.1 ≤ 121) :
    (partComp k bit).drawExt st () ≤ 121 / k + (if bit then 1 else 0) :=
  Nat.add_le_add (div_mono_nat hK k) (phase_draw_le bit st.2)

theorem partNext_le (k : Nat) (bit : Bool) (st : Nat × Bool) (oa : Nat × Bool) (d : Bool)
    (hK : st.1 ≤ 121) : ((partComp k bit).next st oa d).1 ≤ 121 := by
  show (st.1 + CoreHelpers.natMin 240 oa.1) / 3 + (if d then 1 else 0) ≤ 121
  have hsum : st.1 + CoreHelpers.natMin 240 oa.1 ≤ 361 :=
    Nat.add_le_add hK (CoreHelpers.natMin_le_left 240 oa.1)
  have hq : (st.1 + CoreHelpers.natMin 240 oa.1) / 3 ≤ 120 := div_mono_nat hsum 3
  have hd : (if d then 1 else 0) ≤ 1 := by cases d <;> decide
  exact Nat.le_trans (Nat.add_le_add hq hd) (by decide)

/-- Contract of a part: every disturbance admitted, invariant `u ≤ 121`, draw cap
`121 / k + [bit]`. -/
def partContract (k : Nat) (bit : Bool) (init : Nat × Bool) (hInit : init.1 ≤ 121) :
    OpenComposition.InterfaceContract (partComp k bit) init where
  tol _ _ := True
  warnObs _ := False
  preCapInt e := Empty.elim e
  preCapExt _ := 121 / k + (if bit then 1 else 0)
  postBudgetInt e := Empty.elim e
  postBudgetExt _ := 121 / k + (if bit then 1 else 0)
  maxSilence := 0
  maxLag := 0
  K st := st.1 ≤ 121
  eta _ := 0
  init_in := hInit
  cert := Viability.certificate_disturbed_iff.mpr
    ⟨fun st hK =>
      ⟨fun e => Empty.elim e,
       fun () => partDraw_le_cap k bit st hK,
       Nat.le_refl 0,
       fun _ => ⟨False.elim, fun e => Empty.elim e, fun () => partDraw_le_cap k bit st hK⟩⟩,
     fun st m _ hK => partNext_le k bit st m.1 m.2 hK⟩
  eta_bound _ _ := Nat.le_refl 0
  emits_on_warn _ _ _ hw := False.elim hw
  eta_alarm_step _ _ _ _ _ pos := absurd pos (Nat.lt_irrefl 0)
  eta_alarm_zero _ _ _ _ _ _ := rfl

def partMacro : Process Nat (Nat × Unit) where
  step q a q' := q' = (q + CoreHelpers.natMin 240 a.1) / 3

def partDrawQ (k : Nat) (q : Nat) (_ : Unit) : Nat := q / k

/-- Open lax simulation of a part onto `partMacro` (the phase and the disturbance are hidden):
gain `(r + rX + 2) / 3`, slack `ε := 1` from the disturbance, draw modulus
`(r + (k - 1)) / k + [bit]`. -/
def partSim (k : Nat) (bit : Bool) (init : Nat × Bool) (hInit : init.1 ≤ 121) :
    OpenSubLaxSim (partComp k bit) (partContract k bit init hInit).tol sgObs partMacro Prod.fst
      (partDrawQ k) id SlackDist.nat SlackDist.nat (fun x => x ()) epochX240 epochQX240 where
  Epoch _ st := st.1 ≤ 121
  EpochQ _ q := q ≤ 121
  epoch_step _ st a s' ep _ hstep := by
    obtain ⟨_, rfl⟩ := hstep
    exact partNext_le k bit st (sgObs a.1, a.2.1) a.2.2 ep
  epoch_proj _ _ ep := ep
  gain r rX := (r + rX + 2) / 3
  gain_mono hr hrX := div_mono_nat (Nat.add_le_add_right (Nat.add_le_add hr hrX) 2) 3
  ε := 1
  β r rX := r + rX + 121
  β_mono hr hrX := Nat.add_le_add_right (Nat.add_le_add hr hrX) 121
  β_ge_left r rX := Nat.le_trans (Nat.le_add_right r rX) (Nat.le_add_right _ 121)
  η := 0
  drawMod r := (r + (k - 1)) / k + (if bit then 1 else 0)
  drawMod_mono hr := Nat.add_le_add_right (div_mono_nat (Nat.add_le_add_right hr (k - 1)) k) _
  draw_lip _ st q r _ _ hdist := by
    have hdm : distNat (st.1 / k) (q / k) ≤ (r + (k - 1)) / k :=
      Nat.le_trans (distNat_div_le st.1 q k)
        (div_mono_nat (Nat.add_le_add_right hdist (k - 1)) k)
    show distNat (st.1 / k + (if bit && st.2 then 1 else 0)) (q / k) ≤
      (r + (k - 1)) / k + (if bit then 1 else 0)
    cases bit with
    | false => exact Nat.le_trans hdm (Nat.le_add_right _ 0)
    | true =>
      cases st.2 with
      | false => exact Nat.le_trans hdm (Nat.le_add_right _ 1)
      | true =>
        exact Nat.le_trans (distNat_add_one (st.1 / k) (q / k)) (Nat.add_le_add_right hdm 1)
  sim_block k' st q qX r rX w s' _ epQ _ d_le hw hlen tr := by
    have hw1 : w.length = 1 := hlen.trans (succ_sub_self k')
    cases w with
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
            have hmin : distNat (CoreHelpers.natMin 240 (a.1 ())) (CoreHelpers.natMin 240 qX) ≤ rX :=
              Nat.le_trans (distNat_natMin_const_le 240 _ _) haX
            have hsum : distNat (st.1 + CoreHelpers.natMin 240 (a.1 ()))
                (q + CoreHelpers.natMin 240 qX) ≤ r + rX :=
              Nat.le_trans (distNat_add_le _ _ _ _) (Nat.add_le_add d_le hmin)
            have hdiv : distNat ((st.1 + CoreHelpers.natMin 240 (a.1 ())) / 3)
                ((q + CoreHelpers.natMin 240 qX) / 3) ≤ (r + rX + 2) / 3 :=
              Nat.le_trans (distNat_div_le _ _ 3) (div_mono_nat (Nat.add_le_add_right hsum 2) 3)
            have hQ' : (q + CoreHelpers.natMin 240 qX) / 3 ≤ 121 :=
              Nat.le_trans
                (div_mono_nat (Nat.add_le_add epQ (CoreHelpers.natMin_le_left 240 qX)) 3)
                (by decide)
            refine ⟨(), (q + CoreHelpers.natMin 240 qX) / 3, rfl, hQ', ?_⟩
            show distNat ((st.1 + CoreHelpers.natMin 240 (a.1 ())) / 3 + (if a.2.2 then 1 else 0))
              ((q + CoreHelpers.natMin 240 qX) / 3) ≤ (r + rX + 2) / 3 + 1
            cases a.2.2 with
            | false => exact Nat.le_trans hdiv (Nat.le_add_right _ 1)
            | true => exact Nat.le_trans (distNat_add_one _ _) (Nat.add_le_add_right hdiv 1)
  step_excursion _ st q _ r rX _ xSub al d s' ep _ epQ _ _ _ hstep := by
    obtain ⟨_, rfl⟩ := hstep
    exact Nat.le_trans (distNat_le_of_le (partNext_le k bit st (sgObs xSub, al) d ep) epQ)
      (Nat.le_trans (Nat.le_add_left 121 (r + rX)) (Nat.le_add_right _ 0))

/-- The parts indexed by `(k, bit)`, all started at `(u, false)`. -/
def partsComp (p : Nat × Bool) : OpenComposition.OpenComponent (Nat × Bool) Nat Bool Empty Unit :=
  partComp p.1 p.2

def partsContract (u : Nat) (hu : u ≤ 121) (p : Nat × Bool) :
    OpenComposition.InterfaceContract (partsComp p) (u, false) :=
  partContract p.1 p.2 (u, false) hu

def partsSim (u : Nat) (hu : u ≤ 121) (p : Nat × Bool) :
    OpenSubLaxSim (partsComp p) (partsContract u hu p).tol sgObs partMacro Prod.fst
      (partDrawQ p.1) id SlackDist.nat SlackDist.nat (fun x => x ()) epochX240 epochQX240 :=
  partSim p.1 p.2 (u, false) hu

theorem strict_id : Strict id := fun _ => Nat.lt_succ_self _

theorem stride_id_le_one : ∀ k, id (k + 1) - id k ≤ 1 := fun k => Nat.le_of_eq (succ_sub_self k)

/-! ### Three parts with different draw laws over one substrate -/

theorem quad_eq {a b c d : Nat} :
    ∀ (p : Nat × (Nat × (Nat × Nat))), p.1 = a → p.2.1 = b → p.2.2.1 = c → p.2.2.2 = d →
      p = (a, (b, (c, d)))
  | (_, (_, (_, _))), h1, h2, h3, h4 => by subst h1 h2 h3 h4; rfl

/-- The three-part macro fixed point `(198; 99, 99, 99)`. -/
def tripleFix : Nat × OpenComposition.ListCarrier Nat [(10, false), (10, false)] :=
  ((198, (99, (99, 99))) : Nat × (Nat × (Nat × Nat)))

/-- One-point certificate of the three-part macro process at `tripleFix`. -/
def tripleCert : Viability.Certificate
    (closedMacroProcess RX240
      (listPortProcess (fun _ => partMacro) (4, true) [(10, false), (10, false)])
      (composeListDrawQ (fun p => partDrawQ p.1) (4, true) [(10, false), (10, false)]))
    (fun q => q = tripleFix) (fun q => q = tripleFix) where
  within _ hK := hK
  closed q act q' step hK := by
    subst hK
    obtain ⟨hqX, hqA, hqB, hqC⟩ := step
    change q'.1 = subStep240 (fun _ => 198)
      (composeListDrawQ (fun p => partDrawQ p.1) (4, true) [(10, false), (10, false)] tripleFix.2)
      () at hqX
    change q'.2.1 = (99 + CoreHelpers.natMin 240 198) / 3 at hqA
    change q'.2.2.1 = (99 + CoreHelpers.natMin 240 198) / 3 at hqB
    change q'.2.2.2 = (99 + CoreHelpers.natMin 240 198) / 3 at hqC
    have eqX : q'.1 = 198 := Eq.trans hqX (by decide)
    have eqA : q'.2.1 = 99 := Eq.trans hqA (by decide)
    have eqB : q'.2.2.1 = 99 := Eq.trans hqB (by decide)
    have eqC : q'.2.2.2 = (99 : Nat) :=
      Eq.trans hqC (by decide : (99 + CoreHelpers.natMin 240 198) / 3 = (99 : Nat))
    exact quad_eq q' eqX eqA eqB eqC

/-- The accumulated condition of the three parts at `Δ = ρ = 10`: draw moduli `4, 1, 1` (sum
`6`), substrate gain `8`, part gains `7, 7, 7`, slack `1`; `8 + 1 ≤ 10`. -/
theorem triple_absorb :
    CoreHelpers.natMax
        (simX240.gain 10 (OpenComposition.listSum (fun i => (partsSim 99 (by decide) i).drawMod 10)
          (4, true) [(10, false), (10, false)]))
        (OpenComposition.listMax (fun i => (partsSim 99 (by decide) i).gain 10 10)
          (4, true) [(10, false), (10, false)]) +
      CoreHelpers.natMax simX240.ε
        (OpenComposition.listMax (fun i => (partsSim 99 (by decide) i).ε)
          (4, true) [(10, false), (10, false)]) ≤ 10 := by
  dsimp only [OpenComposition.listSum, OpenComposition.listMax, partsSim, partSim, simX240,
    CoreHelpers.natMax]
  decide

/-- Macro-value margin of the three-part instance: within `10` of `(198; 99, 99, 99)` the
substrate is at least `188`. -/
theorem triple_margin :
    ∀ (q : Nat × OpenComposition.ListCarrier Nat [(10, false), (10, false)]) (x : Unit → Nat)
      (p : OpenComposition.ListCarrier Nat [(10, false), (10, false)]),
      q = tripleFix →
      (OpenComposition.SlackDist.max SlackDist.nat
        (composeListMetric (fun _ : Nat × Bool => SlackDist.nat) (4, true)
          [(10, false), (10, false)])).d (x (), p) q ≤ 10 →
      ∀ k, 188 ≤ x k := by
  intro q x p hq hd k
  subst hq
  cases k
  have hX : distNat (x ()) 198 ≤ 10 := Nat.le_trans (CoreHelpers.le_natMax_left _ _) hd
  exact le_sub_of_distNat_le (by decide : 10 ≤ 198) hX

/-- **Three parts with different draw laws and a disturbance on every part, coupled through one
substrate of range 240, keep the substrate at or above 188 forever** (`three_part_lax_kernel`):
`composeList_closed_lax_kernel` at `Δ = ρ = 10` with the parts `(4, true)`, `(10, false)`,
`(10, false)` started at `(99, false)` and the substrate at `198`. -/
theorem three_part_lax_kernel :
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
        (fun _ => 188))
      (fun _ => 198, OpenComposition.composeListInit (fun _ => (99, false)) (4, true)
        [(10, false), (10, false)]) :=
  composeList_closed_lax_kernel strict_id 1 stride_id_le_one (partsContract 99 (by decide)) sgObs
    sgChannel simX240 (partsSim 99 (by decide)) (4, true) [(10, false), (10, false)] tripleCert
    (fun _ => 188) 10 10 (Nat.le_refl 10) triple_absorb triple_margin
    (by decide : (198 : Nat) ≤ 240) (fun _ _ => (by decide : (99 : Nat) ≤ 121)) rfl

/-- The closed three-part lax simulation of `three_part_lax_kernel`: `closed_laxSim` at stride one
of `composeListSim` over the parts `(4, true)`, `(10, false)`, `(10, false)`. -/
def tripleClosedSim := closed_laxSim strict_id 1 stride_id_le_one
    (OpenComposition.composeListContract (partsContract 99 (by decide)) (4, true)
      [(10, false), (10, false)])
    (OpenComposition.composeListObs sgObs [(10, false), (10, false)]) sgChannel simX240
    (composeListSim (partsContract 99 (by decide)) (partsSim 99 (by decide)) (4, true)
      [(10, false), (10, false)])

/-- **The three-part floor 188 is the floor of a fine certificate** (`three_part_fine_certificate`):
the fine closed states in the epoch of `closed_laxSim` (substrate epoch, part epochs and the
contracts' invariant `u_i ≤ 121`) whose reading `(x, u₁, u₂, u₃)` is within `10` of
`tripleFix = (198; 99, 99, 99)`, itself in its macro epoch, are closed under the fine step and keep the substrate at or above `188`, and
the start `(198; (99, false)³)` is among them. `LaxSim.unit_stride_certificate` of
`tripleClosedSim` with `tripleCert`. -/
theorem three_part_fine_certificate :
    Viability.Certificate
      (OpenComposition.closedProcess
        (OpenComposition.composeListComponent partsComp (4, true) [(10, false), (10, false)])
        (OpenComposition.composeListContract (partsContract 99 (by decide)) (4, true)
          [(10, false), (10, false)])
        (OpenComposition.composeListObs sgObs [(10, false), (10, false)])
        sgChannel G240 sgEnvDraw sgJointAdm)
      (fun u => ∀ k, 188 ≤ u.1 k)
      (tripleClosedSim.certifiedSet (fun q => q = tripleFix) 10) ∧
    tripleClosedSim.certifiedSet (fun q => q = tripleFix) 10
      (fun _ => 198, OpenComposition.composeListInit (fun _ => (99, false)) (4, true)
        [(10, false), (10, false)]) :=
  have hab := composeList_closed_absorb strict_id 1 stride_id_le_one
    (partsContract 99 (by decide)) sgObs sgChannel simX240 (partsSim 99 (by decide))
    (4, true) [(10, false), (10, false)] 10 10 (Nat.le_refl 10) triple_absorb
  ⟨LaxSim.unit_stride_certificate tripleClosedSim (fun _ => rfl) tripleCert 10 hab.1
      (fun q u hq hd => triple_margin q u.1
        (composeListProj (fun _ : Nat × Bool => Prod.fst) (4, true) [(10, false), (10, false)] u.2)
        hq (Nat.le_trans hd hab.2)),
    LaxSim.certifiedSet_start tripleClosedSim 10
      ⟨(by decide : (198 : Nat) ≤ 240),
        composeListSim_epoch_init (partsContract 99 (by decide)) (partsSim 99 (by decide)) 0
          [(10, false), (10, false)] (4, true) (fun _ _ => (by decide : (99 : Nat) ≤ 121)),
        (OpenComposition.composeListContract (partsContract 99 (by decide)) (4, true)
          [(10, false), (10, false)]).init_in⟩
      rfl⟩

/-- A state at the floor, inside the contracts' invariant and within their draw caps (total 55),
whose successor under the disturbance-free step is below the floor (`186 < 188`): the floor is
not inductive under the contracts' caps alone. -/
theorem floor_not_inductive_under_caps :
    let C := OpenComposition.composeListComponent partsComp (4, true) [(10, false), (10, false)]
    let c := OpenComposition.composeListContract (partsContract 99 (by decide)) (4, true)
      [(10, false), (10, false)]
    let st : (Unit → Nat) × ((Nat × Bool) × ((Nat × Bool) × (Nat × Bool))) :=
      (fun _ => 188, ((121, true), ((121, false), (121, false))))
    188 ≤ st.1 () ∧ c.K st.2 ∧ C.drawExt st.2 () ≤ c.preCapExt () ∧ c.preCapExt () = 55 ∧
    (OpenComposition.closedStep C (OpenComposition.composeListObs sgObs [(10, false), (10, false)])
      sgChannel G240 sgEnvDraw st ((), (false, (false, false)))).1 () = 186 :=
  ⟨Nat.le_refl 188, ⟨Nat.le_refl 121, Nat.le_refl 121, Nat.le_refl 121⟩,
   by decide, by decide, by decide⟩

/-- Coupling in both directions: the part's next state depends on the substrate value, and its
draw depends on its own state and phase. -/
theorem partComp_coupling :
    ((partComp 4 true).next (99, false) (120, false) false).1 = 73 ∧
    ((partComp 4 true).next (99, false) (240, false) false).1 = 113 ∧
    (partComp 4 true).drawExt (96, false) () = 24 ∧ (partComp 4 true).drawExt (100, false) () = 25 ∧
    (partComp 4 true).drawExt (96, true) () = 25 ∧
    (partComp 10 false).drawExt (99, false) () = 9 ∧ (partComp 10 false).drawExt (100, false) () = 10 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The head part `(4, true)` replaced by `(4, false)` (the same law without the phase draw) has
pointwise smaller moduli: the draw modulus drops by `1`, the others are equal. -/
theorem head_slackLe :
    OpenSubLaxSim.SlackLe (partsSim 99 (by decide) (4, false)) (partsSim 99 (by decide) (4, true)) where
  gain_le _ _ := Nat.le_refl _
  ε_le := Nat.le_refl _
  excursion_le _ _ := Nat.le_refl _
  drawMod_le r := by
    show (r + 3) / 4 + 0 ≤ (r + 3) / 4 + 1
    exact Nat.add_le_add_left (by decide) _

/-- **The head replaced, with the original list's absorption** (`replaced_head_lax_kernel`):
`closed_lax_kernel_of_slackLe` with the original simulation of `(4, true), (10, false),
(10, false)`, the replacement simulation of `(4, false), (10, false), (10, false)` and
`head_slackLe.compose_left`; the certificate, radius and absorption are the original's
(`tripleCert`, `composeList_closed_absorb`, `triple_absorb`). -/
theorem replaced_head_lax_kernel :
    Viability.Kernel
      (OpenComposition.closedProcess
        (OpenComposition.composeListComponent partsComp (4, false) [(10, false), (10, false)])
        (OpenComposition.composeListContract (partsContract 99 (by decide)) (4, false)
          [(10, false), (10, false)])
        (OpenComposition.composeListObs sgObs [(10, false), (10, false)])
        sgChannel G240 sgEnvDraw sgJointAdm)
      (OpenComposition.closedGuard
        (OpenComposition.composeListComponent partsComp (4, false) [(10, false), (10, false)])
        (OpenComposition.composeListContract (partsContract 99 (by decide)) (4, false)
          [(10, false), (10, false)])
        (fun _ => 188))
      (fun _ => 198, OpenComposition.composeListInit (fun _ => (99, false)) (4, false)
        [(10, false), (10, false)]) := by
  have hab := composeList_closed_absorb strict_id 1 stride_id_le_one
    (partsContract 99 (by decide)) sgObs sgChannel simX240 (partsSim 99 (by decide))
    (4, true) [(10, false), (10, false)] 10 10 (Nat.le_refl 10) triple_absorb
  exact closed_lax_kernel_of_slackLe strict_id 1 stride_id_le_one
    (OpenComposition.composeListContract (partsContract 99 (by decide)) (4, true)
      [(10, false), (10, false)])
    (OpenComposition.composeListObs sgObs [(10, false), (10, false)])
    (OpenComposition.composeListContract (partsContract 99 (by decide)) (4, false)
      [(10, false), (10, false)])
    (OpenComposition.composeListObs sgObs [(10, false), (10, false)])
    sgChannel simX240
    (composeListSim (partsContract 99 (by decide)) (partsSim 99 (by decide)) (4, true)
      [(10, false), (10, false)])
    (composeListSim (partsContract 99 (by decide)) (partsSim 99 (by decide)) (4, false)
      [(10, false), (10, false)])
    (head_slackLe.compose_left
      (composeListSim (partsContract 99 (by decide)) (partsSim 99 (by decide)) (10, false)
        [(10, false)]))
    tripleCert (fun _ => 188) 10 hab.1
    (fun q x p hq hd => triple_margin q x p hq (Nat.le_trans hd hab.2))
    (by decide : (198 : Nat) ≤ 240)
    (composeListSim_epoch_init (partsContract 99 (by decide)) (partsSim 99 (by decide)) (id 0)
      [(10, false), (10, false)] (4, false) (fun _ _ => (by decide : (99 : Nat) ≤ 121)))
    rfl

/-! ### A pair through the binary theorem, and a third identical part -/

/-- One-point certificate of the pair's macro process at `(192; 96, 96)`. -/
def pairCert : Viability.Certificate
    (coupledMacroProcess RX240 partMacro partMacro (partDrawQ 4) (partDrawQ 4))
    (fun q => q = (192, (96, 96))) (fun q => q = (192, (96, 96))) where
  within _ hK := hK
  closed q act q' step hK := by
    subst hK
    obtain ⟨hqX, hqA, hqB⟩ := step
    change q'.1 = subStep240 (fun _ => 192) (fun k => partDrawQ 4 96 k + partDrawQ 4 96 k) () at hqX
    change q'.2.1 = (96 + CoreHelpers.natMin 240 192) / 3 at hqA
    change q'.2.2 = (96 + CoreHelpers.natMin 240 192) / 3 at hqB
    have eqX : q'.1 = 192 := Eq.trans hqX (by decide)
    have eqA : q'.2.1 = 96 := Eq.trans hqA (by decide)
    have eqB : q'.2.2 = 96 := Eq.trans hqB (by decide)
    cases q' with | mk x ab =>
    cases ab with | mk a b =>
    change x = 192 at eqX
    change a = 96 at eqA
    change b = 96 at eqB
    subst eqX eqA eqB
    rfl

/-- **Two parts of kind `(4, true)` keep the substrate at or above 184 forever**
(`pair_lax_kernel`): the binary theorem `coupled_closed_lax_kernel` at `Δ = 8` with draw
moduli `3 + 3`, substrate gain `7`, part gain `6`, slack `1`; `7 + 1 ≤ 8`. -/
theorem pair_lax_kernel :
    Viability.Kernel
      (OpenComposition.closedProcess
        (OpenComposition.OpenComponent.compose (partComp 4 true) (partComp 4 true))
        (OpenComposition.composeContract (partContract 4 true (96, false) (by decide))
          (partContract 4 true (96, false) (by decide)))
        (fun x => (sgObs x, sgObs x)) sgChannel G240 sgEnvDraw sgJointAdm)
      (OpenComposition.closedGuard
        (OpenComposition.OpenComponent.compose (partComp 4 true) (partComp 4 true))
        (OpenComposition.composeContract (partContract 4 true (96, false) (by decide))
          (partContract 4 true (96, false) (by decide)))
        (fun _ => 184))
      (fun _ => 192, ((96, false), (96, false))) :=
  coupled_closed_lax_kernel strict_id 1 stride_id_le_one
    (partContract 4 true (96, false) (by decide)) sgObs
    (partContract 4 true (96, false) (by decide)) sgObs sgChannel simX240
    (partSim 4 true (96, false) (by decide)) (partSim 4 true (96, false) (by decide))
    pairCert (fun _ => 184) 8
    (by
      dsimp only [coupled_closed_laxSim, closed_laxSim, closeBlockGain, closeOneStepGain,
        OpenSubLaxSim.compose, Viability.iterMap, simX240, partSim, CoreHelpers.natMax]
      decide)
    (fun q u hq hd k => by
      subst hq
      cases k
      have hX : distNat (u.1 ()) 192 ≤ 8 := Nat.le_trans (CoreHelpers.le_natMax_left _ _) hd
      exact le_sub_of_distNat_le (by decide : 8 ≤ 192) hX)
    (by decide : (192 : Nat) ≤ 240) (by decide : (96 : Nat) ≤ 121) (by decide : (96 : Nat) ≤ 121)
    rfl

/-- Orbit of three parts of kind `(4, true)` from `(192; 96, 96, 96)` with every disturbance off. -/
def thirdPartOrbit : Nat → (Unit → Nat) × ((Nat × Bool) × ((Nat × Bool) × (Nat × Bool)))
  | 0 => (fun _ => 192, ((96, false), ((96, false), (96, false))))
  | t + 1 => OpenComposition.closedStep
      (OpenComposition.composeListComponent partsComp (4, true) [(4, true), (4, true)])
      (OpenComposition.composeListObs sgObs [(4, true), (4, true)]) sgChannel G240 sgEnvDraw
      (thirdPartOrbit t) ((), (false, (false, false)))

/-- **A third identical part breaks the pair's floor** (`third_part_contrast`): every pair of
parts of kind `(4, true)` keeps 184 (`pair_lax_kernel`), while three of them from
`(192; 96, 96, 96)` reach `180` in one step, so the closed three-part process has no kernel of
`184 ≤ x`; and for every monotone draw modulus `d` of that part kind valid on `u ≤ 121`, the
substrate-gain term of the accumulated condition with slack fixed at `1`,
`simX240.gain Δ (d Δ + (d Δ + d Δ)) + 1 ≤ Δ`, fails at every radius `Δ ≤ 10`. The slack `1` is
`partSim`'s `ε`; the clause says nothing about simulations with `ε = 0`. Its consequence for the
hypotheses of `composeList_closed_absorb` is `three_equal_parts_absorb_fails`. It does not say
the three parts have no kernel at any floor: the statement is about the floor 184 and the radii
`Δ ≤ 10` only. -/
theorem third_part_contrast :
    (thirdPartOrbit 1).1 () = 180 ∧
    ¬ Viability.Kernel
      (OpenComposition.closedProcess
        (OpenComposition.composeListComponent partsComp (4, true) [(4, true), (4, true)])
        (OpenComposition.composeListContract (partsContract 96 (by decide)) (4, true)
          [(4, true), (4, true)])
        (OpenComposition.composeListObs sgObs [(4, true), (4, true)]) sgChannel G240 sgEnvDraw
        sgJointAdm)
      (fun st => 184 ≤ st.1 ()) (thirdPartOrbit 0) ∧
    (∀ d : Nat → Nat, (∀ {r₁ r₂ : Nat}, r₁ ≤ r₂ → d r₁ ≤ d r₂) →
      (∀ (s : Nat × Bool) (q r : Nat), s.1 ≤ 121 → distNat s.1 q ≤ r →
        distNat ((partComp 4 true).drawExt s ()) (partDrawQ 4 q ()) ≤ d r) →
      ∀ Δ : Nat, Δ ≤ 10 → ¬ (simX240.gain Δ (d Δ + (d Δ + d Δ)) + 1 ≤ Δ)) := by
  have h180 : (thirdPartOrbit 1).1 () = 180 := rfl
  refine ⟨h180, ?_, ?_⟩
  · intro hK
    have htr : Trace
        (OpenComposition.closedProcess
          (OpenComposition.composeListComponent partsComp (4, true) [(4, true), (4, true)])
          (OpenComposition.composeListContract (partsContract 96 (by decide)) (4, true)
            [(4, true), (4, true)])
          (OpenComposition.composeListObs sgObs [(4, true), (4, true)]) sgChannel G240 sgEnvDraw
          sgJointAdm)
        (thirdPartOrbit 0) [((), (false, (false, false)))] (thirdPartOrbit 1) :=
      .cons ⟨⟨trivial, fun _ => ⟨trivial, trivial, trivial⟩⟩, rfl⟩ (.nil _)
    have h := hK (thirdPartOrbit 1) ⟨_, htr⟩
    have h' : 184 ≤ 180 := Nat.le_trans h (Nat.le_of_eq h180)
    exact absurd h' (by decide)
  · intro d mono lip Δ hΔ hle
    have h0 : 1 ≤ d 0 :=
      Nat.le_trans
        (by decide : 1 ≤ distNat ((partComp 4 true).drawExt (0, true) ()) (partDrawQ 4 0 ()))
        (lip (0, true) 0 0 (by decide) (by decide))
    have h5 : 3 ≤ d 5 :=
      Nat.le_trans
        (by decide : 3 ≤ distNat ((partComp 4 true).drawExt (8, true) ()) (partDrawQ 4 3 ()))
        (lip (8, true) 3 5 (by decide) (by decide))
    change (Δ + (d Δ + (d Δ + d Δ)) + 1) / 2 + 1 ≤ Δ at hle
    have hD : Δ ≤ d Δ + (d Δ + d Δ) + 1 := by
      cases Nat.lt_or_ge Δ 5 with
      | inl hlt =>
        have h1 : 1 ≤ d Δ := Nat.le_trans h0 (mono (Nat.zero_le Δ))
        exact Nat.le_trans (Nat.le_of_lt_succ hlt)
          (Nat.le_trans (by decide : 4 ≤ 1 + (1 + 1) + 1)
            (Nat.add_le_add_right (Nat.add_le_add h1 (Nat.add_le_add h1 h1)) 1))
      | inr hge =>
        have h3 : 3 ≤ d Δ := Nat.le_trans h5 (mono hge)
        exact Nat.le_trans hΔ
          (Nat.le_trans (by decide : 10 ≤ 3 + (3 + 3) + 1)
            (Nat.add_le_add_right (Nat.add_le_add h3 (Nat.add_le_add h3 h3)) 1))
    have hlow : Δ * 2 ≤ Δ + (d Δ + (d Δ + d Δ)) + 1 := by
      calc Δ * 2 = 2 * Δ := (two_mul_eq_mul_two Δ).symm
        _ = Δ + Δ := Naturals.two_mul Δ
        _ ≤ Δ + (d Δ + (d Δ + d Δ) + 1) := Nat.add_le_add_left hD Δ
        _ = Δ + (d Δ + (d Δ + d Δ)) + 1 := (Nat.add_assoc _ _ 1).symm
    have hdiv : Δ ≤ (Δ + (d Δ + (d Δ + d Δ)) + 1) / 2 :=
      Nat.le_trans
        (Nat.le_of_eq (CoreHelpers.div_mul_add_rem (by decide : 0 < 2) (by decide : 0 < 2) Δ).symm)
        (div_mono_nat hlow 2)
    exact Nat.lt_irrefl Δ (Nat.le_trans (Nat.add_le_add_right hdiv 1) hle)

/-- **The list law's two hypotheses cannot hold together for three parts of kind `(4, true)` at
any radius `Δ ≤ 10`, at any block stride** (`three_equal_parts_absorb_fails`): for `partsSim 96`
on `(4, true), [(4, true), (4, true)]` over `simX240`, no `Mstride`, `Δ ≤ 10` and `ρ` satisfy both
the `excursion` and the `absorb` hypothesis of `composeList_closed_absorb` (hence of
`composeList_closed_lax_kernel`). Proved from the third clause of `third_part_contrast` with
`d := drawMod` of `partSim 4 true`, the excursion giving `Δ ≤ ρ`, and the slack term equal to
`1`. -/
theorem three_equal_parts_absorb_fails :
    ∀ (Mstride Δ ρ : Nat), Δ ≤ 10 →
      Viability.iterMap
        (fun r => CoreHelpers.natMax
          (simX240.β r (OpenComposition.listSum (fun i => (partsSim 96 (by decide) i).drawMod r)
            (4, true) [(4, true), (4, true)]) + simX240.η)
          (OpenComposition.listMax
            (fun i => (partsSim 96 (by decide) i).β r r + (partsSim 96 (by decide) i).η)
            (4, true) [(4, true), (4, true)]))
        (Mstride - 1) Δ ≤ ρ →
      ¬ (CoreHelpers.natMax
            (simX240.gain Δ (OpenComposition.listSum
              (fun i => (partsSim 96 (by decide) i).drawMod ρ) (4, true) [(4, true), (4, true)]))
            (OpenComposition.listMax (fun i => (partsSim 96 (by decide) i).gain Δ ρ)
              (4, true) [(4, true), (4, true)]) +
          CoreHelpers.natMax simX240.ε
            (OpenComposition.listMax (fun i => (partsSim 96 (by decide) i).ε)
              (4, true) [(4, true), (4, true)]) ≤ Δ) := by
  intro Mstride Δ ρ hΔ hexc hle
  have hρ : Δ ≤ ρ :=
    Nat.le_trans
      (le_iterMap_of_le
        (fun r => Nat.le_trans (simX240.β_ge_left r _)
          (Nat.le_trans (Nat.le_add_right _ simX240.η) (CoreHelpers.le_natMax_left _ _)))
        (Mstride - 1) Δ)
      hexc
  let sim := partsSim 96 (by decide) (4, true)
  have hmono : ∀ {r₁ r₂ : Nat}, r₁ ≤ r₂ → sim.drawMod r₁ ≤ sim.drawMod r₂ :=
    fun h => sim.drawMod_mono h
  have hlip : ∀ (s : Nat × Bool) (q r : Nat), s.1 ≤ 121 → distNat s.1 q ≤ r →
      distNat ((partComp 4 true).drawExt s ()) (partDrawQ 4 q ()) ≤ sim.drawMod r :=
    fun s q r hs hd => sim.draw_lip 0 s q r () hs hd
  have hnot := third_part_contrast.2.2 sim.drawMod hmono hlip Δ hΔ
  have hsum : sim.drawMod Δ + (sim.drawMod Δ + sim.drawMod Δ) ≤
      OpenComposition.listSum (fun i => (partsSim 96 (by decide) i).drawMod ρ)
        (4, true) [(4, true), (4, true)] :=
    Nat.add_le_add (hmono hρ) (Nat.add_le_add (hmono hρ) (hmono hρ))
  have hε : 1 ≤ CoreHelpers.natMax simX240.ε
      (OpenComposition.listMax (fun i => (partsSim 96 (by decide) i).ε)
        (4, true) [(4, true), (4, true)]) := by
    show 1 ≤ CoreHelpers.natMax 0 (CoreHelpers.natMax 1 (CoreHelpers.natMax 1 1))
    decide
  exact hnot
    (Nat.le_trans
      (Nat.add_le_add
        (Nat.le_trans (simX240.gain_mono (Nat.le_refl Δ) hsum) (CoreHelpers.le_natMax_left _ _))
        hε)
      hle)

end ThreePartWitness

end Becoming.PolyComposition
