import WenLi.Laws
import Becoming.Kernel.DissipativeOpen
import Becoming.Kernel.Diagonal

set_option genInjectivity false

/-!
# WenLi.Naming — 3-Stage Internal `名` & 2-Edge Anti-Cyc Schema (`StructEdge [S1]` vs `CalibratedEdge [S2]`) (`0` axioms)

Formalizes the unified naming architecture of `WenLi`:
1. **3-Stage Internal `名`:**
   - **Stage 1 (`InternalName` — `称/解`):** internal code/handle with exact roundtrip
     `unfold (quote e) = e`, paired with `ExactName := LueV` (`exactName_iff_exactSummary`,
     `coarseName_splits_fiber`).
   - **Stage 2 (`PublicLabel` — Surface Label Invariance):** renaming external public labels
     via any bijection preserves `DingV`, `FalseV`, `QueV`, and `LueV` / `ExactName`
     (`label_swap_preserves_truth`).
   - **Stage 3 (Open Stratum Boundary):** naming never exhausts the unfolding at a fixed stratum
     (`ming_ke_ming_diagonal_gap`).
2. **2-Edge Anti-Cyc Schema:**
   - **`StructNode` + proof-carrying `StructEdge` (`S1` analytic, `ModeBase.li n`):**
     transitive via `StructEdge.comp`. Models `LifeNode` (`生命`, open dissipative carrier strictly
     **neutral** on anchoring/load), `FlyingNode → UnanchoredNode`,
     `LightUnanchoredNode → NotLoadBearingAnchor`, and `RigidBoundedVessel → DiscreteDissipative`.
   - **`CalibratedEdge` (`S2` empirical, `ModeBase.yan`, outside `DCERT\x01`):**
     local `LueV(境)` over a calibrated `subScope`, never promotable to `S1`, with
     `calibratedEdge_shift_reopens_que` proving that counterexamples outside `subScope` split
     `S2` via `shift_reopens_que` with **zero `S1` `StructEdge` breakage**.
-/

namespace WenLi

open Becoming.Kernel.Modal
open Becoming.Kernel.DissipativeOpen
open Becoming.Kernel.Diagonal

universe u v w z

/-! ## 1. 3-Stage Internal `名` (`InternalName` × `ExactName` × `PublicLabel`) -/

/-- Naming projection mapping inner objects `Inner` to symbolic handles `Name`. -/
abbrev NameView (Inner : Type u) (Name : Type v) := View Inner Name

/-- Exact name for predicate `A`: every inner state sharing the same name agrees on `A` (`LueV`). -/
def ExactName {Inner : Type u} {Name : Type v} (nm : NameView Inner Name)
    (A : Inner → Prop) : Prop :=
  LueV nm A

/-- Stage 1 (`InternalName` — `称/解`): internal code representation with exact roundtrip
`unfold (quote e) = e`. -/
structure InternalName (Expr : Type u) (Code : Type v) where
  quote : Expr → Code
  unfold : Code → Expr
  roundtrip : ∀ e : Expr, unfold (quote e) = e

theorem internalName_quote_injective {Expr : Type u} {Code : Type v}
    (nm : InternalName Expr Code) {e₁ e₂ : Expr} (h : nm.quote e₁ = nm.quote e₂) :
    e₁ = e₂ :=
  (nm.roundtrip e₁).symm.trans ((congrArg nm.unfold h).trans (nm.roundtrip e₂))

/-- Every `InternalName` quote view is automatically an `ExactName` for every predicate `A`
on `Expr` (zero information erasure across lossless `称/解`). -/
theorem internalName_exact_for_all {Expr : Type u} {Code : Type v}
    (nm : InternalName Expr Code) (A : Expr → Prop) :
    ExactName ⟨nm.quote⟩ A :=
  fun _ hx _ hEq =>
    Eq.subst (motive := fun e => A e) (internalName_quote_injective nm hEq) hx

theorem exactName_iff_exactSummary {Inner : Type u} {Name : Type v}
    (nm : NameView Inner Name) (A : Inner → Prop) :
    ExactName nm A ↔ ExactSummary (fun (_ : Unit) e => A e) nm.proj :=
  ⟨fun hCl => (exactSummary_iff_closed_fibers (fun (_ : Unit) e => A e) nm.proj).mpr
    (fun _ => hCl),
   fun hEx => (exactSummary_iff_closed_fibers (fun (_ : Unit) e => A e) nm.proj).mp hEx ()⟩

theorem coarseName_splits_fiber {Inner : Type u} {Name : Type v}
    (nm : NameView Inner Name) (A : Inner → Prop) {n : Name} {e₁ e₂ : Inner}
    (h1 : nm.proj e₁ = n) (h2 : nm.proj e₂ = n) (hA1 : A e₁) (hNot2 : ¬ A e₂) :
    QueV nm A n ∧ ¬ ExactName nm A :=
  have hQ : QueV nm A n := ⟨⟨e₁, h1, hA1⟩, ⟨e₂, h2, hNot2⟩⟩
  ⟨hQ, fun hEx => lueV_not_queV hEx hQ⟩

/-- Stage 2 (`PublicLabel`): external surface labeling over `Inner` together with a bijective
label swap `swap` / `inv`. -/
structure PublicLabel (Inner : Type u) (Label : Type v) where
  view : NameView Inner Label

structure LabelBijection (Label : Type v) (Label' : Type w) where
  toFun : Label → Label'
  invFun : Label' → Label
  leftInv : ∀ l, invFun (toFun l) = l
  rightInv : ∀ l', toFun (invFun l') = l'

def PublicLabel.relabel {Inner : Type u} {Label : Type v} {Label' : Type w}
    (pl : PublicLabel Inner Label) (bij : LabelBijection Label Label') :
    PublicLabel Inner Label' where
  view := ⟨fun e => bij.toFun (pl.view.proj e)⟩

theorem label_swap_preserves_viewAgree {Inner : Type u} {Label : Type v} {Label' : Type w}
    (pl : PublicLabel Inner Label) (bij : LabelBijection Label Label') (x y : Inner) :
    ViewAgree (pl.relabel bij).view x y ↔ ViewAgree pl.view x y :=
  ⟨fun h => (bij.leftInv _).symm.trans ((congrArg bij.invFun h).trans (bij.leftInv _)),
   fun h => congrArg bij.toFun h⟩

/-- **`label_swap_preserves_truth` (`0` axioms):**
Swapping external public labels via any bijection preserves `DingV`, `FalseV`, `QueV`, and
`ExactName` (`LueV`) identically — truth resides in inner coherence, never in surface spellings. -/
theorem label_swap_preserves_truth {Inner : Type u} {Label : Type v} {Label' : Type w}
    (pl : PublicLabel Inner Label) (bij : LabelBijection Label Label')
    (A : Inner → Prop) (l : Label) :
    (DingV (pl.relabel bij).view A (bij.toFun l) ↔ DingV pl.view A l) ∧
    (FalseV (pl.relabel bij).view A (bij.toFun l) ↔ FalseV pl.view A l) ∧
    (QueV (pl.relabel bij).view A (bij.toFun l) ↔ QueV pl.view A l) ∧
    (ExactName (pl.relabel bij).view A ↔ ExactName pl.view A) := by
  have eqIff : ∀ e : Inner, bij.toFun (pl.view.proj e) = bij.toFun l ↔ pl.view.proj e = l :=
    fun e =>
      ⟨fun h => (bij.leftInv _).symm.trans ((congrArg bij.invFun h).trans (bij.leftInv _)),
       fun h => congrArg bij.toFun h⟩
  have inhIff : ViewInhabited (pl.relabel bij).view (bij.toFun l) ↔ ViewInhabited pl.view l :=
    ⟨fun ⟨e, he, ht⟩ => ⟨e, (eqIff e).mp he, ht⟩,
     fun ⟨e, he, ht⟩ => ⟨e, (eqIff e).mpr he, ht⟩⟩
  have sigIff : ∀ P : Inner → Prop,
      SigmaV (pl.relabel bij).view P (bij.toFun l) ↔ SigmaV pl.view P l :=
    fun P =>
      ⟨fun ⟨e, he, hp⟩ => ⟨e, (eqIff e).mp he, hp⟩,
       fun ⟨e, he, hp⟩ => ⟨e, (eqIff e).mpr he, hp⟩⟩
  have piIff : PiV (pl.relabel bij).view A (bij.toFun l) ↔ PiV pl.view A l :=
    ⟨fun h e he => h e ((eqIff e).mpr he),
     fun h e he => h e ((eqIff e).mp he)⟩
  refine ⟨⟨fun ⟨hI, hP⟩ => ⟨inhIff.mp hI, piIff.mp hP⟩,
           fun ⟨hI, hP⟩ => ⟨inhIff.mpr hI, piIff.mpr hP⟩⟩,
          ⟨fun ⟨hI, hNS⟩ => ⟨inhIff.mp hI, fun hS => hNS ((sigIff A).mpr hS)⟩,
           fun ⟨hI, hNS⟩ => ⟨inhIff.mpr hI, fun hS => hNS ((sigIff A).mp hS)⟩⟩,
          ⟨fun ⟨h1, h2⟩ => ⟨(sigIff A).mp h1, (sigIff (fun e => ¬ A e)).mp h2⟩,
           fun ⟨h1, h2⟩ => ⟨(sigIff A).mpr h1, (sigIff (fun e => ¬ A e)).mpr h2⟩⟩,
          ⟨fun hL x hx y hAg => hL x hx y ((label_swap_preserves_viewAgree pl bij x y).mpr hAg),
           fun hL x hx y hAg => hL x hx y ((label_swap_preserves_viewAgree pl bij x y).mp hAg)⟩⟩

/-! ## 2. 2-Edge Anti-Cyc Schema (`StructNode`/`StructEdge [S1]` vs `CalibratedEdge [S2]`) -/

/-- Analytic structural node (`S1`, `ModeBase.li stratum`) specifying a carrier property. -/
structure StructNode (Carrier : Type u) where
  stratum : Nat
  spec : Carrier → Prop

def StructNode.mode {Carrier : Type u} (N : StructNode Carrier) : ModeBase :=
  .li N.stratum

/-- Proof-carrying `S1` analytic edge (`Child ⊑ Parent`) inside the structural ontology.

Note on Lean semantic entailment vs Python syntactic acyclicity:
At the Lean semantic level, `StructEdge` models logical entailment (`Child.spec x → Parent.spec x`),
which forms a preorder (`StructEdge.refl`, `StructEdge.comp`) where mutually equivalent predicates
can entail each other symmetrically. Strict syntactic DAG acyclicity (`E_CIRCULAR_DISCHARGE`,
forbidding definitional cycles across named `S1` nodes) is enforced on the serialized naming graph
in Python by `NamingTree.verify_acyclic_struct_dag` (`daoli/semantic_compiler/wenli_kernel.py`). -/
structure StructEdge {Carrier : Type u} (Child Parent : StructNode Carrier) : Prop where
  entails : ∀ x : Carrier, Child.spec x → Parent.spec x

def StructEdge.refl {Carrier : Type u} (N : StructNode Carrier) : StructEdge N N :=
  ⟨fun _ h => h⟩

def StructEdge.comp {Carrier : Type u} {A B C : StructNode Carrier}
    (e₁ : StructEdge A B) (e₂ : StructEdge B C) : StructEdge A C :=
  ⟨fun x hA => e₂.entails x (e₁.entails x hA)⟩

/-- Core structural traits over any physical/living carrier `C`, encoding the four analytic
`S1` laws while keeping `LifeNode` strictly **neutral** on anchoring and load-bearing. -/
structure AntiCycOntology (C : Type u) where
  openDissipative : C → Prop
  flying : C → Prop
  anchored : C → Prop
  lightWeight : C → Prop
  loadBearingAnchor : C → Prop
  rigidBounded : C → Prop
  discreteDissipative : C → Prop
  /-- Analytic law 1: `飞` (`迁_空`) entails `¬ Anchored`. -/
  flying_unanchored : ∀ x, flying x → ¬ anchored x
  /-- Analytic law 2: light unanchored body cannot serve as a load-bearing anchor. -/
  lightUnanchored_not_loadBearing : ∀ x, lightWeight x → ¬ anchored x → ¬ loadBearingAnchor x
  /-- Analytic law 3: every rigid bounded vessel is a discrete dissipative carrier (`器必有毁`). -/
  rigidBounded_dissipative : ∀ x, rigidBounded x → discreteDissipative x

def LifeNode {C : Type u} (O : AntiCycOntology C) : StructNode C :=
  ⟨0, O.openDissipative⟩

def FlyingNode {C : Type u} (O : AntiCycOntology C) : StructNode C :=
  ⟨0, O.flying⟩

def UnanchoredNode {C : Type u} (O : AntiCycOntology C) : StructNode C :=
  ⟨0, fun x => ¬ O.anchored x⟩

def LightUnanchoredNode {C : Type u} (O : AntiCycOntology C) : StructNode C :=
  ⟨0, fun x => O.lightWeight x ∧ ¬ O.anchored x⟩

def NotLoadBearingAnchor {C : Type u} (O : AntiCycOntology C) : StructNode C :=
  ⟨0, fun x => ¬ O.loadBearingAnchor x⟩

def RigidBoundedVessel {C : Type u} (O : AntiCycOntology C) : StructNode C :=
  ⟨0, O.rigidBounded⟩

def DiscreteDissipativeNode {C : Type u} (O : AntiCycOntology C) : StructNode C :=
  ⟨0, O.discreteDissipative⟩

def LightFlyingNode {C : Type u} (O : AntiCycOntology C) : StructNode C :=
  ⟨0, fun x => O.lightWeight x ∧ O.flying x⟩

theorem structEdge_flying_to_unanchored {C : Type u} (O : AntiCycOntology C) :
    StructEdge (FlyingNode O) (UnanchoredNode O) :=
  ⟨O.flying_unanchored⟩

theorem structEdge_lightUnanchored_to_notLoadBearing {C : Type u} (O : AntiCycOntology C) :
    StructEdge (LightUnanchoredNode O) (NotLoadBearingAnchor O) :=
  ⟨fun x ⟨hL, hU⟩ => O.lightUnanchored_not_loadBearing x hL hU⟩

theorem structEdge_rigidBounded_to_discreteDissipative {C : Type u} (O : AntiCycOntology C) :
    StructEdge (RigidBoundedVessel O) (DiscreteDissipativeNode O) :=
  ⟨O.rigidBounded_dissipative⟩

/-- Transitive `S1` composition (`StructEdge.comp`): any light flying body is not a load-bearing anchor. -/
theorem structEdge_lightFlying_to_notLoadBearing {C : Type u} (O : AntiCycOntology C) :
    StructEdge (LightFlyingNode O) (NotLoadBearingAnchor O) :=
  StructEdge.comp
    (⟨fun x ⟨hL, hF⟩ => ⟨hL, (structEdge_flying_to_unanchored O).entails x hF⟩⟩ :
      StructEdge (LightFlyingNode O) (LightUnanchoredNode O))
    (structEdge_lightUnanchored_to_notLoadBearing O)

/-- **Anti-Cyc Neutrality of `LifeNode` (`生命`):**
Being alive (`LifeNode`) does NOT analytically entail being unanchored or non-load-bearing,
nor does it entail being anchored — witnessed concretely by a 2-carrier model (ancient pine vs
flying bird) satisfying all 3 `AntiCycOntology` laws. -/
theorem lifeNode_neutral_on_anchoring_and_load :
    ∃ (C : Type) (O : AntiCycOntology C) (pine bird : C),
      (LifeNode O).spec pine ∧ O.anchored pine ∧ O.loadBearingAnchor pine ∧
      (LifeNode O).spec bird ∧ ¬ O.anchored bird ∧ ¬ O.loadBearingAnchor bird := by
  let O : AntiCycOntology Bool :=
    { openDissipative := fun _ => True
      flying := fun b => b = false
      anchored := fun b => b = true
      lightWeight := fun b => b = false
      loadBearingAnchor := fun b => b = true
      rigidBounded := fun b => b = true
      discreteDissipative := fun b => b = true
      flying_unanchored := fun b hF hA => Bool.noConfusion (hF.symm.trans hA)
      lightUnanchored_not_loadBearing := fun b _ hNA hLB => hNA hLB
      rigidBounded_dissipative := fun _ h => h }
  exact ⟨Bool, O, true, false, trivial, rfl, rfl, trivial, Bool.noConfusion, Bool.noConfusion⟩

/-- **Empirical `S2` Edge (`CalibratedEdge`):**
Packages an observation `view`, a calibrated `subScope`, and a local `LueV` (`略(境)`) proof
on `{ c : Carrier // subScope c }`. Strictly tagged `ModeBase.yan` (`S2`), never an unconditional
`S1` `StructEdge` and never sealed into `DCERT\x01`. -/
structure CalibratedEdge (Carrier : Type u) (Obs : Type v) (Target : Carrier → Prop) where
  view : View Carrier Obs
  subScope : Carrier → Prop
  mode : ModeBase
  isYan : mode = .yan
  calibratedLue :
    LueV (⟨fun s : { c : Carrier // subScope c } => view.proj s.val⟩ :
          View { c : Carrier // subScope c } Obs)
         (fun s => Target s.val)

theorem calibratedEdge_not_s1 {Carrier : Type u} {Obs : Type v} {Target : Carrier → Prop}
    (edge : CalibratedEdge Carrier Obs Target) (n : Nat) :
    ¬ ModeHom edge.mode (.li n) := by
  rw [edge.isYan]
  exact no_yan_to_li n

/-- **`calibratedEdge_shift_reopens_que` (`0` axioms):**
When an empirical counterexample `eNeg` breaks the full-carrier `Target` inside the same
observation fiber `b` as a calibrated positive instance `ePos` inside `edge.subScope`,
`edge.calibratedLue` forces `¬ edge.subScope eNeg`, while `shift_reopens_que` refutes
unconditional `LueV` on `edge.view` and reopens `QueV` — leaving every `S1` `StructEdge` intact. -/
theorem calibratedEdge_shift_reopens_que {Carrier : Type u} {Obs : Type v}
    {Target : Carrier → Prop} (edge : CalibratedEdge Carrier Obs Target)
    {b : Obs} {ePos eNeg : Carrier}
    (hPosSub : edge.subScope ePos)
    (hPosObs : edge.view.proj ePos = b) (hNegObs : edge.view.proj eNeg = b)
    (hPosT : Target ePos) (hNegT : ¬ Target eNeg) :
    ¬ edge.subScope eNeg ∧ ¬ LueV edge.view Target ∧ QueV edge.view Target b := by
  have hOutOfScope : ¬ edge.subScope eNeg := fun hNegSub =>
    hNegT (edge.calibratedLue ⟨ePos, hPosSub⟩ hPosT ⟨eNeg, hNegSub⟩ (hPosObs.trans hNegObs.symm))
  have hShift := shift_reopens_que ⟨ePos, eNeg, hPosObs, hNegObs, hPosT, hNegT⟩
  exact ⟨hOutOfScope, hShift.1, hShift.2⟩

/-- Refining an `S2` `CalibratedEdge` by restricting to a tighter `subScope'` preserves `LueV`
without mutating any `S1` `StructEdge`. -/
def CalibratedEdge.restrictScope {Carrier : Type u} {Obs : Type v} {Target : Carrier → Prop}
    (edge : CalibratedEdge Carrier Obs Target) (subScope' : Carrier → Prop)
    (hSub : ∀ c, subScope' c → edge.subScope c) :
    CalibratedEdge Carrier Obs Target where
  view := edge.view
  subScope := subScope'
  mode := .yan
  isYan := rfl
  calibratedLue := fun x hx y hEq =>
    edge.calibratedLue ⟨x.val, hSub x.val x.property⟩ hx ⟨y.val, hSub y.val y.property⟩ hEq

end WenLi
