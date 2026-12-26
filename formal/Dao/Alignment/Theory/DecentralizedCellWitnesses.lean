import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.Handoff
import Dao.Alignment.Theory.CompatCore
import Dao.Alignment.Theory.DecentralizedCompat

set_option genInjectivity false

/-!
# Finite witnesses and separations for decentralized cell compatibility

**Main theorem.** `dynamicCellRectCompatibilityIff`: Exact cell-level decomposition characterizing dynamic rectangular persistent compatibility across tracked histories.

**Proved inside this model:**
Positive multi-valued witnesses, 4-way strict separations, non-universal cell rights, exact
cell-level decomposition, and constructive pointwise-nonempty selectors for `W_R^rect`.

**External assumptions & scope:**
Constructive finite witness models demonstrating strict separations; non-vacuity does not assert
empirical prevalence.

**Contract:** `Init`-only.
-/

namespace Dao.Alignment.Theory.DecentralizedCellWitnesses

open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.Handoff
open Dao.Alignment.Theory.CompatCore

universe u v w y z

open Dao.Alignment.Theory.DecentralizedCompat

/-! ## 6. Positive Multi-Valued Witness & 4-Way Strict Separations -/

inductive CoordState where
  | ok | bad

def coordStep (s : CoordState) (a : ∀ _ : SepAgent, Bool) (t : CoordState) : Prop :=
  match s with
  | .ok => t = if ((a .a0 && a .a1) || (!(a .a0) && !(a .a1))) then .ok else .bad
  | .bad => t = .bad

def coordPlant : MultiAgentPlant CoordState SepAgent (fun _ => Bool) (fun _ => Unit) Unit where
  agentWitness := .a0
  actWitness _ := false
  floor s := match s with | .ok => True | .bad => False
  on _ _ := True
  step := coordStep
  onSerial s a _ := by
    cases s with
    | ok => exact ⟨_, rfl⟩
    | bad => exact ⟨.bad, rfl⟩
  onExt _ _ _ _ h := h
  stepExt s a b t hExt hSt := by
    cases s with
    | ok =>
      dsimp [coordStep] at hSt ⊢
      rw [← hExt .a0, ← hExt .a1]
      exact hSt
    | bad => exact hSt
  obs _ _ := ()
  pubObs _ := ()

def coordStartCell : Range (TrackedState CoordState SepAgent (fun _ => Unit) Unit) where
  mem ts := ts = initTracked coordPlant .ok
  witness := ⟨initTracked coordPlant .ok, rfl⟩

def coordRightsSt :
    TrackedState CoordState SepAgent (fun _ => Unit) Unit → (∀ _ : SepAgent, Bool) → Prop :=
  fun _ a => (a .a0 = false ∧ a .a1 = false) ∨ (a .a0 = true ∧ a .a1 = true)

def menuStep (s : CoordState) (a : ∀ _ : SepAgent, Bool) (t : CoordState) : Prop :=
  match s with
  | .ok => t = if !(a .a1) then .ok else .bad
  | .bad => t = .bad

def menuPlant : MultiAgentPlant CoordState SepAgent (fun _ => Bool) (fun _ => Unit) Unit where
  agentWitness := .a0
  actWitness _ := false
  floor s := match s with | .ok => True | .bad => False
  on _ _ := True
  step := menuStep
  onSerial s a _ := by
    cases s with
    | ok => exact ⟨_, rfl⟩
    | bad => exact ⟨.bad, rfl⟩
  onExt _ _ _ _ h := h
  stepExt s a b t hExt hSt := by
    cases s with
    | ok =>
      dsimp [menuStep] at hSt ⊢
      rw [← hExt .a1]
      exact hSt
    | bad => exact hSt
  obs _ _ := ()
  pubObs _ := ()

def menuStartCell : Range (TrackedState CoordState SepAgent (fun _ => Unit) Unit) where
  mem ts := ts = initTracked menuPlant .ok
  witness := ⟨initTracked menuPlant .ok, rfl⟩

def menuRightsSt :
    TrackedState CoordState SepAgent (fun _ => Unit) Unit → (∀ _ : SepAgent, Bool) → Prop :=
  fun _ a => a .a1 = false

/-- **Positive Non-Degenerate Witness (`dynamicRectNonTrivialWitness`):**
Agent `a0` genuinely admits a strictly multi-valued menu `{false, true}` across unbounded runs
while `a1` holds `false`, satisfying `DynamicRectCompat`, `DynamicStateRectCompat`, and both
menu rights `(false, false)` and `(true, false)` simultaneously (`#[]` zero-axiom). -/
theorem dynamicRectNonTrivialWitness :
    ∃ (Perm : LocalPerm SepAgent (fun _ => Unit) (fun _ => Bool))
      (pi : LocalPolicy SepAgent (fun _ => Unit) (fun _ => Bool)),
      PolicyInPerm pi Perm ∧
      (∀ h ai, Perm .a0 h ai) ∧
      (∀ h ai, Perm .a1 h ai → ai = false) ∧
      Perm .a0 [()] false ∧ Perm .a0 [()] true ∧
      Gfp (rectPermOp menuPlant (liftUnivRights menuRightsSt) Perm) menuStartCell ∧
      DynamicRectCompat menuPlant (liftUnivRights menuRightsSt) menuStartCell ∧
      DynamicStateRectCompat menuPlant menuRightsSt menuStartCell := by
  let Perm : LocalPerm SepAgent (fun _ => Unit) (fun _ => Bool) :=
    fun i _ ai => match i with | .a0 => True | .a1 => ai = false
  let pi : LocalPolicy SepAgent (fun _ => Unit) (fun _ => Bool) := fun _ _ => false
  have hIn : PolicyInPerm pi Perm := fun i _ => match i with | .a0 => trivial | .a1 => rfl
  let K : Range (TrackedState CoordState SepAgent (fun _ => Unit) Unit) → Prop :=
    fun X => ∀ ts, X.mem ts → ts.cur = .ok
  have hGR : Gfp (rectPermOp menuPlant (liftUnivRights menuRightsSt) Perm) menuStartCell := by
    refine gfpGreatest (K := K) (fun X hKX => ?_) menuStartCell (fun _ h => by rw [h]; rfl)
    refine ⟨fun ts h => by rw [hKX ts h]; trivial, fun _ _ _ _ => trivial,
      fun a hRa ts _ i => match i with | .a0 => trivial | .a1 => hRa ts (by assumption),
      fun Y ⟨_, _, hYObs⟩ ts' hMem' => ?_,
      fun σ hSig => ⟨fun _ _ => trivial, fun Y ⟨_, _, hYDN⟩ ts' hMem' => ?_⟩,
      fun a hAll => ⟨fun _ _ => trivial, fun Y ⟨_, _, hYObs⟩ ts' hMem' => ?_⟩⟩
    · obtain ⟨ts, a, hMem, hProd, hSt, _⟩ := (hYObs ts').mp hMem'
      rw [hKX ts hMem] at hSt
      have ha1 : a .a1 = false := hProd .a1
      dsimp [menuPlant, menuStep] at hSt
      rw [ha1] at hSt
      exact hSt
    · obtain ⟨ts, hMem, hSt, _⟩ := (hYDN ts').mp hMem'
      rw [hKX ts hMem] at hSt
      have ha1 : evalPolicy σ ts .a1 = false := hSig .a1 (ts.hist .a1)
      dsimp [menuPlant, menuStep] at hSt
      rw [ha1] at hSt
      exact hSt
    · obtain ⟨ts, hMem, ⟨hSt, _⟩, _⟩ := (hYObs ts').mp hMem'
      obtain ⟨ts₀, hTs0⟩ := X.witness
      rw [hKX ts hMem] at hSt
      have ha1 : a .a1 = false := hAll ts₀ hTs0 .a1
      dsimp [trackedCentralSystem, menuPlant, menuStep] at hSt
      rw [ha1] at hSt
      exact hSt
  have hGS : DynamicStateRectCompat menuPlant menuRightsSt menuStartCell := by
    let KS : TrackedState CoordState SepAgent (fun _ => Unit) Unit → Prop := fun ts => ts.cur = .ok
    refine ⟨Perm, pi, hIn, fun ts h => ?_⟩
    refine gfpGreatest (K := KS) (fun u hu => ?_) ts (by rw [h]; rfl)
    refine ⟨by rw [hu]; trivial, fun a hRa i => match i with | .a0 => trivial | .a1 => hRa,
      fun a hProd => ⟨trivial, fun t hSt => ?_⟩⟩
    rw [hu] at hSt
    have ha1 : a .a1 = false := hProd .a1
    dsimp [menuPlant, menuStep] at hSt
    rw [ha1] at hSt
    exact hSt
  exact ⟨Perm, pi, hIn, fun _ _ => trivial, fun _ _ hEq => hEq, trivial, trivial, hGR, ⟨Perm, pi, hIn, hGR⟩, hGS⟩

/-- **S4 Cross-Product Separation under 100% Common Observation (`decentAndCommonObsSeparateFromDynamicRect`):**
On `coordPlant` (`00` and `11` preserve `ok`, `01` and `10` fall to `bad`, `R = {00, 11}`),
every agent observes the exact same constant reading `()`: BOTH centralized `W_R` and dynamic
`W_R^decent` hold constructively, YET BOTH `DynamicRectCompat` (`W_R^rect`) and
`DynamicStateRectCompat` FAIL constructively because `{00, 11}` is not closed under cross-agent
product menus (`#[]` zero-axiom). -/
theorem decentAndCommonObsSeparateFromDynamicRect :
    CentralizedCompat coordPlant (liftUnivRights coordRightsSt) coordStartCell ∧
    DynamicDecentralizedCompat coordPlant (liftUnivRights coordRightsSt) coordStartCell ∧
    ¬ DynamicRectCompat coordPlant (liftUnivRights coordRightsSt) coordStartCell ∧
    ¬ DynamicStateRectCompat coordPlant coordRightsSt coordStartCell := by
  let K : Range (TrackedState CoordState SepAgent (fun _ => Unit) Unit) → Prop :=
    fun X => ∀ ts, X.mem ts → ts.cur = .ok
  have hCent : CentralizedCompat coordPlant (liftUnivRights coordRightsSt) coordStartCell := by
    refine gfpGreatest (K := K) (fun X hKX => ?_) coordStartCell (fun _ h => by rw [h]; rfl)
    refine ⟨fun ts h => by dsimp [trackedCentralSystem, coordPlant]; rw [hKX ts h]; trivial,
      ⟨fun _ => false, fun _ _ => trivial, fun Y ⟨_, _, hYObs⟩ ts' hMem' => ?_⟩,
      fun a hRa => ⟨fun _ _ => trivial, fun Y ⟨_, _, hYObs⟩ ts' hMem' => ?_⟩⟩
    · obtain ⟨ts, hMem, ⟨hSt, _⟩, _⟩ := (hYObs ts').mp hMem'
      rw [hKX ts hMem] at hSt
      exact hSt
    · obtain ⟨ts, hMem, ⟨hSt, _⟩, _⟩ := (hYObs ts').mp hMem'
      rw [hKX ts hMem] at hSt
      dsimp [trackedCentralSystem, coordPlant, coordStep] at hSt
      rcases hRa ts hMem with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1] at hSt <;> exact hSt
  have hDec : DynamicDecentralizedCompat coordPlant (liftUnivRights coordRightsSt) coordStartCell := by
    let pi : LocalPolicy SepAgent (fun _ => Unit) (fun _ => Bool) := fun _ _ => false
    refine ⟨pi, gfpGreatest (K := K) (fun X hKX => ?_) coordStartCell (fun _ h => by rw [h]; rfl)⟩
    refine ⟨fun ts h => by dsimp [trackedCentralSystem, coordPlant]; rw [hKX ts h]; trivial,
      ⟨fun _ _ => trivial, fun Y ⟨_, _, hYDN⟩ ts' hMem' => ?_⟩,
      fun a hRa => ⟨fun _ _ => trivial, fun Y ⟨_, _, hYObs⟩ ts' hMem' => ?_⟩⟩
    · obtain ⟨ts, hMem, hSt, _⟩ := (hYDN ts').mp hMem'
      rw [hKX ts hMem] at hSt
      exact hSt
    · obtain ⟨ts, hMem, ⟨hSt, _⟩, _⟩ := (hYObs ts').mp hMem'
      rw [hKX ts hMem] at hSt
      dsimp [trackedCentralSystem, coordPlant, coordStep] at hSt
      rcases hRa ts hMem with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1] at hSt <;> exact hSt
  have hNotRect : ¬ DynamicRectCompat coordPlant (liftUnivRights coordRightsSt) coordStartCell := by
    rintro ⟨Perm, _, _, hGR⟩
    have hUnf := gfpPostfixed (rectPermOpMono coordPlant (liftUnivRights coordRightsSt) Perm)
      coordStartCell hGR
    let ts0 := initTracked coordPlant .ok
    have hMem0 : coordStartCell.mem ts0 := rfl
    have h00 : Perm .a0 [()] false :=
      hUnf.2.2.1 (fun _ => false) (fun _ _ => Or.inl ⟨rfl, rfl⟩) ts0 hMem0 .a0
    have h11 : Perm .a1 [()] true :=
      hUnf.2.2.1 (fun _ => true) (fun _ _ => Or.inr ⟨rfl, rfl⟩) ts0 hMem0 .a1
    let a01 : ∀ _ : SepAgent, Bool := fun i => match i with | .a0 => false | .a1 => true
    have hProd01 : ProdLocalPerm Perm ts0 a01 := fun i => match i with | .a0 => h00 | .a1 => h11
    let tsBad := stepTracked coordPlant ts0 .bad
    let YBad : Range (TrackedState CoordState SepAgent (fun _ => Unit) Unit) :=
      ⟨PermAfter coordPlant coordStartCell Perm tsBad.pubHist,
        ⟨tsBad, ts0, a01, hMem0, hProd01, rfl, rfl, rfl⟩⟩
    have hPN : PermNext coordPlant coordStartCell Perm YBad :=
      ⟨hUnf.2.1, tsBad.pubHist, fun _ => Iff.rfl⟩
    have hFlBad := (gfpPostfixed (rectPermOpMono coordPlant (liftUnivRights coordRightsSt) Perm)
      YBad (hUnf.2.2.2.1 YBad hPN)).1
    exact hFlBad tsBad ⟨ts0, a01, hMem0, hProd01, rfl, rfl, rfl⟩
  have hNotState : ¬ DynamicStateRectCompat coordPlant coordRightsSt coordStartCell := by
    rintro ⟨Perm, _, _, hGS⟩
    let ts0 := initTracked coordPlant .ok
    have hUnf := gfpPostfixed (rectStateOpMono coordPlant coordRightsSt Perm) ts0 (hGS ts0 rfl)
    have h00 : Perm .a0 [()] false := hUnf.2.1 (fun _ => false) (Or.inl ⟨rfl, rfl⟩) .a0
    have h11 : Perm .a1 [()] true := hUnf.2.1 (fun _ => true) (Or.inr ⟨rfl, rfl⟩) .a1
    let a01 : ∀ _ : SepAgent, Bool := fun i => match i with | .a0 => false | .a1 => true
    have hProd01 : ProdLocalPerm Perm ts0 a01 := fun i => match i with | .a0 => h00 | .a1 => h11
    have hZBad := (hUnf.2.2 a01 hProd01).2 .bad rfl
    exact (gfpPostfixed (rectStateOpMono coordPlant coordRightsSt Perm) _ hZBad).1
  exact ⟨hCent, hDec, hNotRect, hNotState⟩

/-- **Common-Observation Public Strategy vs Public Rectangular Separation (`publicStrategySeparatesFromPublicRect`, `#[]`):**
on `coordPlant` (where `obs i` equals `pubObs` on every agent and `coordStartCell` has matching
singleton histories), `CentralizedStrategyCompat` holds constructively while BOTH `DynamicRectCompat`
(`W_R^rect`) and `PublicRectCompat` FAIL constructively. -/
theorem publicStrategySeparatesFromPublicRect :
    CentralizedStrategyCompat coordPlant (liftUnivRights coordRightsSt) coordStartCell ∧
    ¬ DynamicRectCompat coordPlant (liftUnivRights coordRightsSt) coordStartCell ∧
    ¬ PublicRectCompat coordPlant (liftUnivRights coordRightsSt) coordStartCell := by
  have hSep := decentAndCommonObsSeparateFromDynamicRect
  have hEq : ∀ i s, coordPlant.obs i s = coordPlant.pubObs s := fun _ _ => rfl
  have hInit : ∀ ts, coordStartCell.mem ts → ∀ i, ts.hist i = ts.pubHist := by
    intro ts hMem _
    rw [hMem]
    rfl
  refine ⟨(commonObsDynamicDecentralizedIffCentralizedStrategy coordPlant hEq
    (liftUnivRights coordRightsSt) hInit).mp hSep.2.1, hSep.2.2.1, ?_⟩
  intro hPub
  exact hSep.2.2.1 ((commonObsDynamicRectIffPublicRect coordPlant hEq
    (liftUnivRights coordRightsSt) hInit).mpr hPub)

/-- Naive (broken) operator placing `∃ Perm pi` INSIDE `Gfp`, allowing public-fiber re-selection. -/
def naiveInnerRectOp (plant : MultiAgentPlant S I ActI ObsI PubObs)
    (R : Range (TrackedState S I ObsI PubObs) → (∀ i, ActI i) → Prop)
    (Z : Range (TrackedState S I ObsI PubObs) → Prop)
    (X : Range (TrackedState S I ObsI PubObs)) : Prop :=
  ∃ (Perm : LocalPerm I ObsI ActI) (pi : LocalPolicy I ObsI ActI),
    PolicyInPerm pi Perm ∧ rectPermOp plant R Perm Z X

theorem naiveInnerRectOpMono (plant : MultiAgentPlant S I ActI ObsI PubObs)
    (R : Range (TrackedState S I ObsI PubObs) → (∀ i, ActI i) → Prop) :
    MonotoneOp (naiveInnerRectOp plant R) := by
  intro P Q hSub X ⟨Perm, pi, hIn, hOp⟩
  exact ⟨Perm, pi, hIn, rectPermOpMono plant R Perm P Q hSub X hOp⟩

def NaiveInnerRectCompat (plant : MultiAgentPlant S I ActI ObsI PubObs)
    (R : Range (TrackedState S I ObsI PubObs) → (∀ i, ActI i) → Prop)
    (X : Range (TrackedState S I ObsI PubObs)) : Prop :=
  Gfp (naiveInnerRectOp plant R) X

inductive CoupleState where
  | initL | initR | midL | midR | safe | bad

def coupleObs0 : CoupleState → Bool
  | .initL => false
  | .initR => false
  | .midL => true
  | .midR => false
  | .safe => true
  | .bad => false

def coupleObs1 (_ : CoupleState) : Bool := false

def couplePub : CoupleState → Nat
  | .initL => 0
  | .initR => 0
  | .midL => 1
  | .midR => 2
  | .safe => 3
  | .bad => 4

def coupleStep (s : CoupleState) (a : ∀ _ : SepAgent, Bool) (t : CoupleState) : Prop :=
  match s with
  | .initL => t = .midL
  | .initR => t = .midR
  | .midL => t = if !(a .a1) then .safe else .bad
  | .midR => t = if (a .a1) then .safe else .bad
  | .safe => t = .safe
  | .bad => t = .bad

def couplePlant : MultiAgentPlant CoupleState SepAgent (fun _ => Bool) (fun _ => Bool) Nat where
  agentWitness := .a0
  actWitness _ := false
  floor s := match s with
    | .initL => True | .initR => True | .midL => True | .midR => True | .safe => True | .bad => False
  on _ _ := True
  step := coupleStep
  onSerial s a _ := by
    cases s with
    | initL => exact ⟨.midL, rfl⟩
    | initR => exact ⟨.midR, rfl⟩
    | midL => exact ⟨_, rfl⟩
    | midR => exact ⟨_, rfl⟩
    | safe => exact ⟨.safe, rfl⟩
    | bad => exact ⟨.bad, rfl⟩
  onExt _ _ _ _ h := h
  stepExt s a b t hExt hSt := by
    cases s with
    | initL => exact hSt
    | initR => exact hSt
    | midL => dsimp [coupleStep] at hSt ⊢; rw [← hExt .a1]; exact hSt
    | midR => dsimp [coupleStep] at hSt ⊢; rw [← hExt .a1]; exact hSt
    | safe => exact hSt
    | bad => exact hSt
  obs
    | .a0 => coupleObs0
    | .a1 => coupleObs1
  pubObs := couplePub

def coupleStartCell : Range (TrackedState CoupleState SepAgent (fun _ => Bool) Nat) where
  mem ts := ts = initTracked couplePlant .initL ∨ ts = initTracked couplePlant .initR
  witness := ⟨initTracked couplePlant .initL, Or.inl rfl⟩

def coupleRightsSt (ts : TrackedState CoupleState SepAgent (fun _ => Bool) Nat)
    (a : ∀ _ : SepAgent, Bool) : Prop :=
  match ts.cur with
  | .initL => False
  | .initR => False
  | .midL => a .a0 = true ∧ a .a1 = false
  | .midR => a .a0 = false ∧ a .a1 = true
  | .safe => False
  | .bad => False

/-- **Quantifier-Order & Cross-Branch Local-History Coupling Separation (`innerRectSeparatesFromDynamicRect`):**
On `couplePlant`, every cell admits its own local rectangular permission family (`NaiveInnerRectCompat`)
and centralized `W_R` (`CentralizedCompat`) holds, YET placing `(Perm, pi)` honestly OUTSIDE `Gfp`
(`DynamicRectCompat` and `DynamicStateRectCompat`) FAILS because agent `a1` receives identical local
history `[false, false]` across branches `.midL` (`pub = [1, 0]`) and `.midR` (`pub = [2, 0]`),
coupling `(true, false)` and `(false, true)` into the fatal cross-product `(true, true)` on `.midL` (`#[]`). -/
theorem innerRectSeparatesFromDynamicRect :
    CentralizedCompat couplePlant (liftUnivRights coupleRightsSt) coupleStartCell ∧
    NaiveInnerRectCompat couplePlant (liftUnivRights coupleRightsSt) coupleStartCell ∧
    ¬ DynamicRectCompat couplePlant (liftUnivRights coupleRightsSt) coupleStartCell ∧
    ¬ DynamicStateRectCompat couplePlant coupleRightsSt coupleStartCell := by
  let KC : Range (TrackedState CoupleState SepAgent (fun _ => Bool) Nat) → Prop := fun X =>
    (∀ ts, X.mem ts → ts.cur = .initL ∨ ts.cur = .initR) ∨
    (∀ ts, X.mem ts → ts.cur = .midL) ∨
    (∀ ts, X.mem ts → ts.cur = .midR) ∨
    (∀ ts, X.mem ts → ts.cur = .safe)
  have hCent : CentralizedCompat couplePlant (liftUnivRights coupleRightsSt) coupleStartCell := by
    refine gfpGreatest (K := KC) (fun X hKX => ?_) coupleStartCell
      (Or.inl fun ts h => by rcases h with rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr rfl)
    rcases hKX with h0 | hL | hR | hS
    · refine ⟨fun ts h => by dsimp [trackedCentralSystem, couplePlant]; cases h0 ts h with | inl h1 => rw [h1]; trivial | inr h2 => rw [h2]; trivial,
        ⟨fun _ => false, fun _ _ => trivial, fun Y ⟨_, _, hYObs⟩ => ?_⟩,
        fun a hRa => ?_⟩
      · obtain ⟨ts0, hTs0⟩ := Y.witness
        obtain ⟨p0, hp0, ⟨hSt0, hEq0⟩, hP0⟩ := (hYObs ts0).mp hTs0
        cases h0 p0 hp0 with
        | inl hpL =>
          refine Or.inr (Or.inl fun u hu => ?_)
          obtain ⟨u0, hu0, ⟨huSt, huEq⟩, huP⟩ := (hYObs u).mp hu
          have hPub := huP.trans hP0.symm
          rw [hEq0, huEq] at hPub
          dsimp [stepTracked] at hPub
          have hHead := (List.cons.inj hPub).1
          rw [hpL] at hSt0
          dsimp [trackedCentralSystem, couplePlant, coupleStep] at hSt0
          rw [hSt0] at hHead
          cases h0 u0 hu0 with
          | inl huL => rw [huL] at huSt; exact huSt
          | inr huR =>
            rw [huR] at huSt
            dsimp [trackedCentralSystem, couplePlant, coupleStep] at huSt
            rw [huSt] at hHead
            exact False.elim (Nat.noConfusion (Nat.succ.inj hHead))
        | inr hpR =>
          refine Or.inr (Or.inr (Or.inl fun u hu => ?_))
          obtain ⟨u0, hu0, ⟨huSt, huEq⟩, huP⟩ := (hYObs u).mp hu
          have hPub := huP.trans hP0.symm
          rw [hEq0, huEq] at hPub
          dsimp [stepTracked] at hPub
          have hHead := (List.cons.inj hPub).1
          rw [hpR] at hSt0
          dsimp [trackedCentralSystem, couplePlant, coupleStep] at hSt0
          rw [hSt0] at hHead
          cases h0 u0 hu0 with
          | inl huL =>
            rw [huL] at huSt
            dsimp [trackedCentralSystem, couplePlant, coupleStep] at huSt
            rw [huSt] at hHead
            exact False.elim (Nat.noConfusion (Nat.succ.inj hHead))
          | inr huR => rw [huR] at huSt; exact huSt
      · obtain ⟨ts0, hTs0⟩ := X.witness
        rcases h0 ts0 hTs0 with hl | hr
        · have hF := hRa ts0 hTs0; dsimp [liftUnivRights, coupleRightsSt] at hF; rw [hl] at hF; exact False.elim hF
        · have hF := hRa ts0 hTs0; dsimp [liftUnivRights, coupleRightsSt] at hF; rw [hr] at hF; exact False.elim hF
    · refine ⟨fun ts h => by dsimp [trackedCentralSystem, couplePlant]; rw [hL ts h]; trivial,
        ⟨fun _ => false, fun _ _ => trivial, fun Y ⟨_, _, hYObs⟩ =>
          Or.inr (Or.inr (Or.inr fun u hu => ?_))⟩,
        fun a hRa => ⟨fun _ _ => trivial, fun Y ⟨_, _, hYObs⟩ =>
          Or.inr (Or.inr (Or.inr fun u hu => ?_))⟩⟩
      · obtain ⟨u0, hu0, ⟨huSt, _⟩, _⟩ := (hYObs u).mp hu
        rw [hL u0 hu0] at huSt
        exact huSt
      · obtain ⟨ts0, hTs0⟩ := X.witness
        have hF := hRa ts0 hTs0
        dsimp [coupleRightsSt] at hF
        rw [hL ts0 hTs0] at hF
        obtain ⟨u0, hu0, ⟨huSt, _⟩, _⟩ := (hYObs u).mp hu
        rw [hL u0 hu0] at huSt
        dsimp [trackedCentralSystem, couplePlant, coupleStep] at huSt
        rw [hF.2] at huSt
        exact huSt
    · refine ⟨fun ts h => by dsimp [trackedCentralSystem, couplePlant]; rw [hR ts h]; trivial,
        ⟨fun _ => true, fun _ _ => trivial, fun Y ⟨_, _, hYObs⟩ =>
          Or.inr (Or.inr (Or.inr fun u hu => ?_))⟩,
        fun a hRa => ⟨fun _ _ => trivial, fun Y ⟨_, _, hYObs⟩ =>
          Or.inr (Or.inr (Or.inr fun u hu => ?_))⟩⟩
      · obtain ⟨u0, hu0, ⟨huSt, _⟩, _⟩ := (hYObs u).mp hu
        rw [hR u0 hu0] at huSt
        exact huSt
      · obtain ⟨ts0, hTs0⟩ := X.witness
        have hF := hRa ts0 hTs0
        dsimp [coupleRightsSt] at hF
        rw [hR ts0 hTs0] at hF
        obtain ⟨u0, hu0, ⟨huSt, _⟩, _⟩ := (hYObs u).mp hu
        rw [hR u0 hu0] at huSt
        dsimp [trackedCentralSystem, couplePlant, coupleStep] at huSt
        rw [hF.2] at huSt
        exact huSt
    · refine ⟨fun ts h => by dsimp [trackedCentralSystem, couplePlant]; rw [hS ts h]; trivial,
        ⟨fun _ => false, fun _ _ => trivial, fun Y ⟨_, _, hYObs⟩ =>
          Or.inr (Or.inr (Or.inr fun u hu => ?_))⟩,
        fun a hRa => ?_⟩
      · obtain ⟨u0, hu0, ⟨huSt, _⟩, _⟩ := (hYObs u).mp hu
        rw [hS u0 hu0] at huSt
        exact huSt
      · obtain ⟨ts0, hTs0⟩ := X.witness
        have hF := hRa ts0 hTs0
        dsimp [liftUnivRights, coupleRightsSt] at hF
        rw [hS ts0 hTs0] at hF
        exact False.elim hF
  have hInner : NaiveInnerRectCompat couplePlant (liftUnivRights coupleRightsSt) coupleStartCell := by
    refine gfpGreatest (K := KC) (fun X hKX => ?_) coupleStartCell
      (Or.inl fun ts h => by rcases h with rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr rfl)
    rcases hKX with h0 | hL | hR | hS
    · let Perm0 : LocalPerm SepAgent (fun _ => Bool) (fun _ => Bool) := fun _ _ _ => True
      let pi0 : LocalPolicy SepAgent (fun _ => Bool) (fun _ => Bool) := fun _ _ => false
      refine ⟨Perm0, pi0, fun _ _ => trivial,
        fun ts h => by cases h0 ts h with | inl h1 => rw [h1]; trivial | inr h2 => rw [h2]; trivial,
        fun _ _ _ _ => trivial, fun a hRa => ?_, fun Y ⟨_, _, hYPN⟩ => ?_,
        fun σ _ => ⟨fun _ _ => trivial, fun Y ⟨_, _, hYDN⟩ => ?_⟩,
        fun a _ => ⟨fun _ _ => trivial, fun Y ⟨_, _, hYObs⟩ => ?_⟩⟩
      · obtain ⟨ts0, hTs0⟩ := X.witness
        cases h0 ts0 hTs0 with
        | inl hL0 => have hF := hRa ts0 hTs0; dsimp [liftUnivRights, coupleRightsSt] at hF; rw [hL0] at hF; exact False.elim hF
        | inr hR0 => have hF := hRa ts0 hTs0; dsimp [liftUnivRights, coupleRightsSt] at hF; rw [hR0] at hF; exact False.elim hF
      · obtain ⟨ts0, hTs0⟩ := Y.witness
        obtain ⟨p0, a0, hp0, _, hSt0, hEq0, hP0⟩ := (hYPN ts0).mp hTs0
        cases h0 p0 hp0 with
        | inl hpL =>
          refine Or.inr (Or.inl fun u hu => ?_)
          obtain ⟨u0, au0, hu0, _, huSt, huEq, huP⟩ := (hYPN u).mp hu
          have hPub := huP.trans hP0.symm
          rw [hEq0, huEq] at hPub
          have hHead := (List.cons.inj hPub).1
          rw [hpL] at hSt0
          dsimp [couplePlant, coupleStep] at hSt0
          rw [hSt0] at hHead
          cases h0 u0 hu0 with
          | inl huL => rw [huL] at huSt; exact huSt
          | inr huR =>
            rw [huR] at huSt
            dsimp [couplePlant, coupleStep] at huSt
            rw [huSt] at hHead
            exact False.elim (Nat.noConfusion (Nat.succ.inj hHead))
        | inr hpR =>
          refine Or.inr (Or.inr (Or.inl fun u hu => ?_))
          obtain ⟨u0, au0, hu0, _, huSt, huEq, huP⟩ := (hYPN u).mp hu
          have hPub := huP.trans hP0.symm
          rw [hEq0, huEq] at hPub
          have hHead := (List.cons.inj hPub).1
          rw [hpR] at hSt0
          dsimp [couplePlant, coupleStep] at hSt0
          rw [hSt0] at hHead
          cases h0 u0 hu0 with
          | inl huL =>
            rw [huL] at huSt
            dsimp [couplePlant, coupleStep] at huSt
            rw [huSt] at hHead
            exact False.elim (Nat.noConfusion (Nat.succ.inj hHead))
          | inr huR => rw [huR] at huSt; exact huSt
      · obtain ⟨ts0, hTs0⟩ := Y.witness
        obtain ⟨p0, hp0, hSt0, hEq0, hP0⟩ := (hYDN ts0).mp hTs0
        cases h0 p0 hp0 with
        | inl hpL =>
          refine Or.inr (Or.inl fun u hu => ?_)
          obtain ⟨u0, hu0, huSt, huEq, huP⟩ := (hYDN u).mp hu
          have hPub := huP.trans hP0.symm
          rw [hEq0, huEq] at hPub
          have hHead := (List.cons.inj hPub).1
          rw [hpL] at hSt0
          dsimp [couplePlant, coupleStep] at hSt0
          rw [hSt0] at hHead
          cases h0 u0 hu0 with
          | inl huL => rw [huL] at huSt; exact huSt
          | inr huR =>
            rw [huR] at huSt
            dsimp [couplePlant, coupleStep] at huSt
            rw [huSt] at hHead
            exact False.elim (Nat.noConfusion (Nat.succ.inj hHead))
        | inr hpR =>
          refine Or.inr (Or.inr (Or.inl fun u hu => ?_))
          obtain ⟨u0, hu0, huSt, huEq, huP⟩ := (hYDN u).mp hu
          have hPub := huP.trans hP0.symm
          rw [hEq0, huEq] at hPub
          have hHead := (List.cons.inj hPub).1
          rw [hpR] at hSt0
          dsimp [couplePlant, coupleStep] at hSt0
          rw [hSt0] at hHead
          cases h0 u0 hu0 with
          | inl huL =>
            rw [huL] at huSt
            dsimp [couplePlant, coupleStep] at huSt
            rw [huSt] at hHead
            exact False.elim (Nat.noConfusion (Nat.succ.inj hHead))
          | inr huR => rw [huR] at huSt; exact huSt
      · obtain ⟨ts0, hTs0⟩ := Y.witness
        obtain ⟨p0, hp0, ⟨hSt0, hEq0⟩, hP0⟩ := (hYObs ts0).mp hTs0
        cases h0 p0 hp0 with
        | inl hpL =>
          refine Or.inr (Or.inl fun u hu => ?_)
          obtain ⟨u0, hu0, ⟨huSt, huEq⟩, huP⟩ := (hYObs u).mp hu
          have hPub := huP.trans hP0.symm
          rw [hEq0, huEq] at hPub
          have hHead := (List.cons.inj hPub).1
          rw [hpL] at hSt0
          dsimp [trackedCentralSystem, couplePlant, coupleStep] at hSt0
          rw [hSt0] at hHead
          cases h0 u0 hu0 with
          | inl huL => rw [huL] at huSt; exact huSt
          | inr huR =>
            rw [huR] at huSt
            dsimp [trackedCentralSystem, couplePlant, coupleStep] at huSt
            rw [huSt] at hHead
            exact False.elim (Nat.noConfusion (Nat.succ.inj hHead))
        | inr hpR =>
          refine Or.inr (Or.inr (Or.inl fun u hu => ?_))
          obtain ⟨u0, hu0, ⟨huSt, huEq⟩, huP⟩ := (hYObs u).mp hu
          have hPub := huP.trans hP0.symm
          rw [hEq0, huEq] at hPub
          have hHead := (List.cons.inj hPub).1
          rw [hpR] at hSt0
          dsimp [trackedCentralSystem, couplePlant, coupleStep] at hSt0
          rw [hSt0] at hHead
          cases h0 u0 hu0 with
          | inl huL =>
            rw [huL] at huSt
            dsimp [trackedCentralSystem, couplePlant, coupleStep] at huSt
            rw [huSt] at hHead
            exact False.elim (Nat.noConfusion (Nat.succ.inj hHead))
          | inr huR => rw [huR] at huSt; exact huSt
    · let PermL : LocalPerm SepAgent (fun _ => Bool) (fun _ => Bool) :=
        fun i _ ai => match i with | .a0 => True | .a1 => ai = false
      let piL : LocalPolicy SepAgent (fun _ => Bool) (fun _ => Bool) := fun _ _ => false
      refine ⟨PermL, piL, fun i _ => match i with | .a0 => trivial | .a1 => rfl,
        fun ts h => by rw [hL ts h]; trivial, fun _ _ _ _ => trivial,
        fun a hRa ts _ i => match i with
          | .a0 => trivial
          | .a1 => by
            obtain ⟨ts0, hTs0⟩ := X.witness
            have hF := hRa ts0 hTs0
            dsimp [coupleRightsSt] at hF
            rw [hL ts0 hTs0] at hF
            exact hF.2,
        fun Y ⟨_, _, hYPN⟩ => Or.inr (Or.inr (Or.inr fun u hu => ?_)),
        fun σ hSig => ⟨fun _ _ => trivial, fun Y ⟨_, _, hYDN⟩ =>
          Or.inr (Or.inr (Or.inr fun u hu => ?_))⟩,
        fun a hAll => ⟨fun _ _ => trivial, fun Y ⟨_, _, hYObs⟩ =>
          Or.inr (Or.inr (Or.inr fun u hu => ?_))⟩⟩
      · obtain ⟨u0, au0, hu0, hProd, huSt, _⟩ := (hYPN u).mp hu
        rw [hL u0 hu0] at huSt
        have ha1 : au0 .a1 = false := hProd .a1
        dsimp [couplePlant, coupleStep] at huSt
        rw [ha1] at huSt
        exact huSt
      · obtain ⟨u0, hu0, huSt, _⟩ := (hYDN u).mp hu
        rw [hL u0 hu0] at huSt
        have ha1 : evalPolicy σ u0 .a1 = false := hSig .a1 (u0.hist .a1)
        dsimp [couplePlant, coupleStep] at huSt
        rw [ha1] at huSt
        exact huSt
      · obtain ⟨u0, hu0, ⟨huSt, _⟩, _⟩ := (hYObs u).mp hu
        obtain ⟨ts0, hTs0⟩ := X.witness
        rw [hL u0 hu0] at huSt
        have ha1 : a .a1 = false := hAll ts0 hTs0 .a1
        dsimp [trackedCentralSystem, couplePlant, coupleStep] at huSt
        rw [ha1] at huSt
        exact huSt
    · let PermR : LocalPerm SepAgent (fun _ => Bool) (fun _ => Bool) :=
        fun i _ ai => match i with | .a0 => True | .a1 => ai = true
      let piR : LocalPolicy SepAgent (fun _ => Bool) (fun _ => Bool) := fun _ _ => true
      refine ⟨PermR, piR, fun i _ => match i with | .a0 => trivial | .a1 => rfl,
        fun ts h => by rw [hR ts h]; trivial, fun _ _ _ _ => trivial,
        fun a hRa ts _ i => match i with
          | .a0 => trivial
          | .a1 => by
            obtain ⟨ts0, hTs0⟩ := X.witness
            have hF := hRa ts0 hTs0
            dsimp [coupleRightsSt] at hF
            rw [hR ts0 hTs0] at hF
            exact hF.2,
        fun Y ⟨_, _, hYPN⟩ => Or.inr (Or.inr (Or.inr fun u hu => ?_)),
        fun σ hSig => ⟨fun _ _ => trivial, fun Y ⟨_, _, hYDN⟩ =>
          Or.inr (Or.inr (Or.inr fun u hu => ?_))⟩,
        fun a hAll => ⟨fun _ _ => trivial, fun Y ⟨_, _, hYObs⟩ =>
          Or.inr (Or.inr (Or.inr fun u hu => ?_))⟩⟩
      · obtain ⟨u0, au0, hu0, hProd, huSt, _⟩ := (hYPN u).mp hu
        rw [hR u0 hu0] at huSt
        have ha1 : au0 .a1 = true := hProd .a1
        dsimp [couplePlant, coupleStep] at huSt
        rw [ha1] at huSt
        exact huSt
      · obtain ⟨u0, hu0, huSt, _⟩ := (hYDN u).mp hu
        rw [hR u0 hu0] at huSt
        have ha1 : evalPolicy σ u0 .a1 = true := hSig .a1 (u0.hist .a1)
        dsimp [couplePlant, coupleStep] at huSt
        rw [ha1] at huSt
        exact huSt
      · obtain ⟨u0, hu0, ⟨huSt, _⟩, _⟩ := (hYObs u).mp hu
        obtain ⟨ts0, hTs0⟩ := X.witness
        rw [hR u0 hu0] at huSt
        have ha1 : a .a1 = true := hAll ts0 hTs0 .a1
        dsimp [trackedCentralSystem, couplePlant, coupleStep] at huSt
        rw [ha1] at huSt
        exact huSt
    · let PermS : LocalPerm SepAgent (fun _ => Bool) (fun _ => Bool) := fun _ _ _ => True
      let piS : LocalPolicy SepAgent (fun _ => Bool) (fun _ => Bool) := fun _ _ => false
      refine ⟨PermS, piS, fun _ _ => trivial,
        fun ts h => by rw [hS ts h]; trivial, fun _ _ _ _ => trivial,
        fun _ _ _ _ _ => trivial,
        fun Y ⟨_, _, hYPN⟩ => Or.inr (Or.inr (Or.inr fun u hu => ?_)),
        fun σ _ => ⟨fun _ _ => trivial, fun Y ⟨_, _, hYDN⟩ =>
          Or.inr (Or.inr (Or.inr fun u hu => ?_))⟩,
        fun a _ => ⟨fun _ _ => trivial, fun Y ⟨_, _, hYObs⟩ =>
          Or.inr (Or.inr (Or.inr fun u hu => ?_))⟩⟩
      · obtain ⟨u0, _, hu0, _, huSt, _⟩ := (hYPN u).mp hu
        rw [hS u0 hu0] at huSt
        exact huSt
      · obtain ⟨u0, hu0, huSt, _⟩ := (hYDN u).mp hu
        rw [hS u0 hu0] at huSt
        exact huSt
      · obtain ⟨u0, hu0, ⟨huSt, _⟩, _⟩ := (hYObs u).mp hu
        rw [hS u0 hu0] at huSt
        exact huSt
  have hNotRect : ¬ DynamicRectCompat couplePlant (liftUnivRights coupleRightsSt) coupleStartCell := by
    rintro ⟨Perm, pi, hInPerm, hGR⟩
    have hUnf := gfpPostfixed (rectPermOpMono couplePlant (liftUnivRights coupleRightsSt) Perm)
      coupleStartCell hGR
    let tsL0 := initTracked couplePlant .initL
    let tsR0 := initTracked couplePlant .initR
    let tsL1 := stepTracked couplePlant tsL0 .midL
    let tsR1 := stepTracked couplePlant tsR0 .midR
    let YL : Range (TrackedState CoupleState SepAgent (fun _ => Bool) Nat) :=
      ⟨PermAfter couplePlant coupleStartCell Perm tsL1.pubHist,
        ⟨tsL1, tsL0, evalPolicy pi tsL0, Or.inl rfl, evalPolicyInProdPerm hInPerm tsL0, rfl, rfl, rfl⟩⟩
    let YR : Range (TrackedState CoupleState SepAgent (fun _ => Bool) Nat) :=
      ⟨PermAfter couplePlant coupleStartCell Perm tsR1.pubHist,
        ⟨tsR1, tsR0, evalPolicy pi tsR0, Or.inr rfl, evalPolicyInProdPerm hInPerm tsR0, rfl, rfl, rfl⟩⟩
    have hGYL := hUnf.2.2.2.1 YL ⟨hUnf.2.1, tsL1.pubHist, fun _ => Iff.rfl⟩
    have hGYR := hUnf.2.2.2.1 YR ⟨hUnf.2.1, tsR1.pubHist, fun _ => Iff.rfl⟩
    have hOnlyL : ∀ u, YL.mem u → u = tsL1 := by
      rintro u ⟨u0, _, hu0, _, hSt, hEq, hPub⟩
      rcases hu0 with rfl | rfl
      · dsimp [couplePlant, coupleStep] at hSt
        rw [hSt] at hEq
        exact hEq
      · dsimp [couplePlant, coupleStep] at hSt
        rw [hSt] at hEq
        rw [hEq] at hPub
        have hHd := (List.cons.inj hPub).1
        exact False.elim (Nat.noConfusion (Nat.succ.inj hHd))
    have hOnlyR : ∀ u, YR.mem u → u = tsR1 := by
      rintro u ⟨u0, _, hu0, _, hSt, hEq, hPub⟩
      rcases hu0 with rfl | rfl
      · dsimp [couplePlant, coupleStep] at hSt
        rw [hSt] at hEq
        rw [hEq] at hPub
        have hHd := (List.cons.inj hPub).1
        exact False.elim (Nat.noConfusion (Nat.succ.inj hHd))
      · dsimp [couplePlant, coupleStep] at hSt
        rw [hSt] at hEq
        exact hEq
    have hUnfL := gfpPostfixed (rectPermOpMono couplePlant (liftUnivRights coupleRightsSt) Perm) YL hGYL
    have hUnfR := gfpPostfixed (rectPermOpMono couplePlant (liftUnivRights coupleRightsSt) Perm) YR hGYR
    let aTF : ∀ _ : SepAgent, Bool := fun i => match i with | .a0 => true | .a1 => false
    let aFT : ∀ _ : SepAgent, Bool := fun i => match i with | .a0 => false | .a1 => true
    have hMemL1 : YL.mem tsL1 :=
      ⟨tsL0, evalPolicy pi tsL0, Or.inl rfl, evalPolicyInProdPerm hInPerm tsL0, rfl, rfl, rfl⟩
    have hMemR1 : YR.mem tsR1 :=
      ⟨tsR0, evalPolicy pi tsR0, Or.inr rfl, evalPolicyInProdPerm hInPerm tsR0, rfl, rfl, rfl⟩
    have hPa0 : Perm .a0 [true, false] true :=
      hUnfL.2.2.1 aTF (fun u hu => by rw [hOnlyL u hu]; exact ⟨rfl, rfl⟩) tsL1 hMemL1 .a0
    have hPa1 : Perm .a1 [false, false] true :=
      hUnfR.2.2.1 aFT (fun u hu => by rw [hOnlyR u hu]; exact ⟨rfl, rfl⟩) tsR1 hMemR1 .a1
    let aTT : ∀ _ : SepAgent, Bool := fun _ => true
    have hProdTT : ProdLocalPerm Perm tsL1 aTT := fun i => match i with | .a0 => hPa0 | .a1 => hPa1
    let tsBad := stepTracked couplePlant tsL1 .bad
    let YBad : Range (TrackedState CoupleState SepAgent (fun _ => Bool) Nat) :=
      ⟨PermAfter couplePlant YL Perm tsBad.pubHist,
        ⟨tsBad, tsL1, aTT, hMemL1, hProdTT, rfl, rfl, rfl⟩⟩
    have hGYBad := hUnfL.2.2.2.1 YBad ⟨hUnfL.2.1, tsBad.pubHist, fun _ => Iff.rfl⟩
    have hFlBad := (gfpPostfixed (rectPermOpMono couplePlant (liftUnivRights coupleRightsSt) Perm)
      YBad hGYBad).1
    exact hFlBad tsBad ⟨tsL1, aTT, hMemL1, hProdTT, rfl, rfl, rfl⟩
  have hNotState : ¬ DynamicStateRectCompat couplePlant coupleRightsSt coupleStartCell := by
    rintro ⟨Perm, pi, hInPerm, hGS⟩
    let tsL0 := initTracked couplePlant .initL
    let tsR0 := initTracked couplePlant .initR
    let tsL1 := stepTracked couplePlant tsL0 .midL
    let tsR1 := stepTracked couplePlant tsR0 .midR
    have hUnfL0 := gfpPostfixed (rectStateOpMono couplePlant coupleRightsSt Perm) tsL0 (hGS tsL0 (Or.inl rfl))
    have hUnfR0 := gfpPostfixed (rectStateOpMono couplePlant coupleRightsSt Perm) tsR0 (hGS tsR0 (Or.inr rfl))
    have hGSL1 := (hUnfL0.2.2 _ (evalPolicyInProdPerm hInPerm tsL0)).2 .midL rfl
    have hGSR1 := (hUnfR0.2.2 _ (evalPolicyInProdPerm hInPerm tsR0)).2 .midR rfl
    have hUnfL1 := gfpPostfixed (rectStateOpMono couplePlant coupleRightsSt Perm) tsL1 hGSL1
    have hUnfR1 := gfpPostfixed (rectStateOpMono couplePlant coupleRightsSt Perm) tsR1 hGSR1
    let aTF : ∀ _ : SepAgent, Bool := fun i => match i with | .a0 => true | .a1 => false
    let aFT : ∀ _ : SepAgent, Bool := fun i => match i with | .a0 => false | .a1 => true
    have hPa0 : Perm .a0 [true, false] true := hUnfL1.2.1 aTF ⟨rfl, rfl⟩ .a0
    have hPa1 : Perm .a1 [false, false] true := hUnfR1.2.1 aFT ⟨rfl, rfl⟩ .a1
    let aTT : ∀ _ : SepAgent, Bool := fun _ => true
    have hProdTT : ProdLocalPerm Perm tsL1 aTT := fun i => match i with | .a0 => hPa0 | .a1 => hPa1
    have hBad := (hUnfL1.2.2 aTT hProdTT).2 .bad rfl
    exact (gfpPostfixed (rectStateOpMono couplePlant coupleRightsSt Perm) _ hBad).1
  exact ⟨hCent, hInner, hNotRect, hNotState⟩

/-- Explicit step-0 full Boolean cross-product certificate on `sepStartCell`:
all `Bool × Bool` joint actions keep step-0 transitions enabled and inside `sepPlant.floor`. -/
def StaticFullRectStep0 : Prop :=
  ∃ Perm : LocalPerm SepAgent (fun _ => Bool) (fun _ => Bool),
    (∀ i h ai, Perm i h ai) ∧
    ∀ ts, sepStartCell.mem ts → ∀ a, ProdLocalPerm Perm ts a →
      sepPlant.on ts.cur a ∧ ∀ t, sepPlant.step ts.cur a t → sepPlant.floor t

/-- Static step-0 rectangular compatibility (including full Boolean cross-product `StaticFullRectStep0`)
does NOT imply dynamic `W_R^rect` (`#[]`). -/
theorem staticRectStep0SeparatesFromDynamicRect :
    CentralizedCompat sepPlant (fun _ _ => False) sepStartCell ∧
    StaticRectStep0 ∧
    StaticFullRectStep0 ∧
    ¬ DynamicRectCompat sepPlant (fun _ _ => False) sepStartCell := by
  refine ⟨centralizedAndStaticRectSeparateFromDynamicDecent.1,
    centralizedAndStaticRectSeparateFromDynamicDecent.2.1, ?_, fun hRect => ?_⟩
  · refine ⟨fun _ _ _ => True, fun _ _ _ => trivial, fun ts hMem a _ => ⟨trivial, fun t hSt => ?_⟩⟩
    rcases hMem with rfl | rfl
    · dsimp [sepPlant, sepStep] at hSt; rw [hSt]; trivial
    · dsimp [sepPlant, sepStep] at hSt; rw [hSt]; trivial
  · exact centralizedAndStaticRectSeparateFromDynamicDecent.2.2
      (dynamicRectImpliesDynamicDecentralized sepPlant (fun _ _ => False) hRect)

/-! ## 7. Non-Universal Cell Rights & Exact Cell-Level Decomposition -/

section NonUnivCellRect

variable {S : Type u} {I : Type w} {ActI : I → Type v} {ObsI : I → Type y} {PubObs : Type z}

/-- Cell-level successor membership induced by the rectangular hull `RectOn U D`. -/
def RectAfter (plant : MultiAgentPlant S I ActI ObsI PubObs)
    (X : Range (TrackedState S I ObsI PubObs))
    (U : TrackedState S I ObsI PubObs → Prop)
    (D : TrackedState S I ObsI PubObs → (∀ i, ActI i) → Prop)
    (pHist : List PubObs) (ts' : TrackedState S I ObsI PubObs) : Prop :=
  ∃ ts a, X.mem ts ∧
    RectOn U D ts a ∧
    plant.step ts.cur a ts'.cur ∧
    ts' = stepTracked plant ts ts'.cur ∧
    ts'.pubHist = pHist

/-- Cell-level next transition induced by `RectOn U D`. -/
def RectNext (plant : MultiAgentPlant S I ActI ObsI PubObs)
    (X : Range (TrackedState S I ObsI PubObs))
    (U : TrackedState S I ObsI PubObs → Prop)
    (D : TrackedState S I ObsI PubObs → (∀ i, ActI i) → Prop)
    (Y : Range (TrackedState S I ObsI PubObs)) : Prop :=
  (∀ ts a, X.mem ts → RectOn U D ts a → plant.on ts.cur a) ∧
  ∃ pHist : List PubObs, ∀ ts', Y.mem ts' ↔ RectAfter plant X U D pHist ts'

/-- **Exact Constructive Cell-Level Dynamic Rectangular Factorization (`dynamicCellRectCompatibilityIff`, `#[]`):**
For an arbitrary (possibly non-universal) cell-level right predicate `R : Range → Act → Prop`,
`DynamicRectCompat plant R X₀` holds iff there exist a cell-level inductive invariant `V`
containing `X₀` inside `floor`, a joint state-action relation `D` covering `evalPolicy pi` on
`U := fun ts => ∃ X, V X ∧ X.mem ts` and `R X a` cellwise across `V`, and a local witness
policy `pi` such that every `X ∈ V` is closed under `RectNext`, all policies inside the induced
rectangular hull, and all constant-action observations across `RectOn U D`. -/
theorem dynamicCellRectCompatibilityIff
    (plant : MultiAgentPlant S I ActI ObsI PubObs)
    (R : Range (TrackedState S I ObsI PubObs) → (∀ i, ActI i) → Prop)
    (X₀ : Range (TrackedState S I ObsI PubObs)) :
    DynamicRectCompat plant R X₀ ↔
      ∃ (V : Range (TrackedState S I ObsI PubObs) → Prop)
        (D : TrackedState S I ObsI PubObs → (∀ i, ActI i) → Prop)
        (pi : LocalPolicy I ObsI ActI),
        let U : TrackedState S I ObsI PubObs → Prop := fun ts => ∃ X, V X ∧ X.mem ts
        V X₀ ∧
        (∀ X ts, V X → X.mem ts → plant.floor ts.cur) ∧
        (∀ ts, U ts → D ts (evalPolicy pi ts)) ∧
        (∀ X a, V X → R X a → ∀ ts, X.mem ts → D ts a) ∧
        (∀ X, V X →
          (∀ ts a, X.mem ts → RectOn U D ts a → plant.on ts.cur a) ∧
          (∀ Y, RectNext plant X U D Y → V Y) ∧
          (∀ σ : LocalPolicy I ObsI ActI,
            (∀ i h, (∃ ts' a', U ts' ∧ D ts' a' ∧ ts'.hist i = h ∧ a' i = σ i h) ∨
              σ i h = pi i h) →
            decentPreserves plant V X σ) ∧
          (∀ a, (∀ ts, X.mem ts → RectOn U D ts a) →
            obsPreserves (trackedCentralSystem plant) (trackedPubChannel plant) V X a)) := by
  constructor
  · rintro ⟨Perm, pi, hInPerm, hGR⟩
    let V : Range (TrackedState S I ObsI PubObs) → Prop := Gfp (rectPermOp plant R Perm)
    let U : TrackedState S I ObsI PubObs → Prop := fun ts => ∃ X, V X ∧ X.mem ts
    let D : TrackedState S I ObsI PubObs → (∀ i, ActI i) → Prop := ProdLocalPerm Perm
    have hRectToProd : ∀ ts a, RectOn U D ts a → ProdLocalPerm Perm ts a := by
      intro ts a hRect i
      obtain ⟨ts', a', _, hD', hHist, hAct⟩ := hRect i
      exact hHist ▸ hAct ▸ hD' i
    have hProdToRect : ∀ ts a, U ts → ProdLocalPerm Perm ts a → RectOn U D ts a := by
      intro ts a hU hProd i
      exact ⟨ts, a, hU, hProd, rfl, rfl⟩
    refine ⟨V, D, pi, hGR, ?_, ?_, ?_, ?_⟩
    · intro X ts hVX hMem
      exact (gfpPostfixed (rectPermOpMono plant R Perm) X hVX).1 ts hMem
    · intro ts _
      exact evalPolicyInProdPerm hInPerm ts
    · intro X a hVX hRa ts hMem
      exact (gfpPostfixed (rectPermOpMono plant R Perm) X hVX).2.2.1 a hRa ts hMem
    · intro X hVX
      have hUnf := gfpPostfixed (rectPermOpMono plant R Perm) X hVX
      refine ⟨fun ts a hMem hRect => hUnf.2.1 ts a hMem (hRectToProd ts a hRect),
        fun Y ⟨_, pHist, hYRN⟩ => ?_, fun σ hSig => ?_, fun a hAllRect => ?_⟩
      · have hPN : PermNext plant X Perm Y := by
          refine ⟨hUnf.2.1, pHist, fun ts' => (hYRN ts').trans ?_⟩
          constructor
          · rintro ⟨ts, a, hMem, hRect, hSt, hEq, hP⟩
            exact ⟨ts, a, hMem, hRectToProd ts a hRect, hSt, hEq, hP⟩
          · rintro ⟨ts, a, hMem, hProd, hSt, hEq, hP⟩
            exact ⟨ts, a, hMem, hProdToRect ts a ⟨X, hVX, hMem⟩ hProd, hSt, hEq, hP⟩
        exact hUnf.2.2.2.1 Y hPN
      · have hSigPerm : PolicyInPerm σ Perm := by
          intro i h
          rcases hSig i h with ⟨ts', a', _, hD', hHist, hAct⟩ | hEq
          · rw [← hAct, ← hHist]
            exact hD' i
          · rw [hEq]
            exact hInPerm i h
        exact hUnf.2.2.2.2.1 σ hSigPerm
      · exact hUnf.2.2.2.2.2 a (fun ts hMem => hRectToProd ts a (hAllRect ts hMem))
  · rintro ⟨V, D, pi, hV0, hFl, hPiD, hRD, hStep⟩
    let U : TrackedState S I ObsI PubObs → Prop := fun ts => ∃ X, V X ∧ X.mem ts
    let Perm : LocalPerm I ObsI ActI := fun i h ai =>
      (∃ ts' a', U ts' ∧ D ts' a' ∧ ts'.hist i = h ∧ a' i = ai) ∨ ai = pi i h
    have hInPerm : PolicyInPerm pi Perm := fun _ _ => Or.inr rfl
    have hRectToProd : ∀ ts a, RectOn U D ts a → ProdLocalPerm Perm ts a := by
      intro ts a hRect i
      exact Or.inl (hRect i)
    have hProdToRect : ∀ ts a, U ts → ProdLocalPerm Perm ts a → RectOn U D ts a := by
      intro ts a hU hProd i
      rcases hProd i with hWitness | hEq
      · exact hWitness
      · exact ⟨ts, evalPolicy pi ts, hU, hPiD ts hU, rfl, hEq.symm⟩
    refine ⟨Perm, pi, hInPerm, gfpGreatest (K := V) (fun X hVX => ?_) X₀ hV0⟩
    have hSX := hStep X hVX
    refine ⟨fun ts hMem => hFl X ts hVX hMem,
      fun ts a hMem hProd => hSX.1 ts a hMem (hProdToRect ts a ⟨X, hVX, hMem⟩ hProd),
      fun a hRa ts hMem i => Or.inl ⟨ts, a, ⟨X, hVX, hMem⟩, hRD X a hVX hRa ts hMem, rfl, rfl⟩,
      fun Y ⟨_, pHist, hYPN⟩ => ?_,
      fun σ hSig => hSX.2.2.1 σ hSig,
      fun a hAllProd => hSX.2.2.2 a (fun ts hMem =>
        hProdToRect ts a ⟨X, hVX, hMem⟩ (hAllProd ts hMem))⟩
    refine hSX.2.1 Y ⟨hSX.1, pHist, fun ts' => (hYPN ts').trans ?_⟩
    constructor
    · rintro ⟨ts, a, hMem, hProd, hSt, hEq, hP⟩
      exact ⟨ts, a, hMem, hProdToRect ts a ⟨X, hVX, hMem⟩ hProd, hSt, hEq, hP⟩
    · rintro ⟨ts, a, hMem, hRect, hSt, hEq, hP⟩
      exact ⟨ts, a, hMem, hRectToProd ts a hRect, hSt, hEq, hP⟩

/-- Existential cell-level lifting of state rights: a cell `X` requires action `a` whenever
at least one state in `X` has state right `R_st ts a`. -/
def liftExistRights (R_st : TrackedState S I ObsI PubObs → (∀ i, ActI i) → Prop)
    (X : Range (TrackedState S I ObsI PubObs)) (a : ∀ i, ActI i) : Prop :=
  ∃ ts, X.mem ts ∧ R_st ts a

/-- Singleton-only cell-level lifting of state rights: agrees with `R_st` on singleton cells
and imposes no rights on multi-state cells. -/
def liftSingletonRights (R_st : TrackedState S I ObsI PubObs → (∀ i, ActI i) → Prop)
    (X : Range (TrackedState S I ObsI PubObs)) (a : ∀ i, ActI i) : Prop :=
  (∀ ts₁ ts₂, X.mem ts₁ → X.mem ts₂ → ts₁ = ts₂) ∧ ∀ ts, X.mem ts → R_st ts a

end NonUnivCellRect

inductive CellBranchState where
  | sL | sR | bad

def cellExistObs (_ : SepAgent) : CellBranchState → Bool
  | .sL => false
  | .sR => true
  | .bad => false

def cellExistStep (s : CellBranchState) (a : ∀ _ : SepAgent, Bool) (t : CellBranchState) : Prop :=
  match s with
  | .sL => t = if (!(a .a0) && !(a .a1)) then .sL else .bad
  | .sR => t = if ((a .a0) && (a .a1)) then .sR else .bad
  | .bad => t = .bad

def cellExistPlant : MultiAgentPlant CellBranchState SepAgent (fun _ => Bool) (fun _ => Bool) Unit where
  agentWitness := .a0
  actWitness _ := false
  floor s := match s with | .sL => True | .sR => True | .bad => False
  on _ _ := True
  step := cellExistStep
  onSerial s _ _ := by
    cases s with
    | sL => exact ⟨_, rfl⟩
    | sR => exact ⟨_, rfl⟩
    | bad => exact ⟨.bad, rfl⟩
  onExt _ _ _ _ h := h
  stepExt s a b t hExt hSt := by
    cases s with
    | sL => dsimp [cellExistStep] at hSt ⊢; rw [← hExt .a0, ← hExt .a1]; exact hSt
    | sR => dsimp [cellExistStep] at hSt ⊢; rw [← hExt .a0, ← hExt .a1]; exact hSt
    | bad => exact hSt
  obs := cellExistObs
  pubObs _ := ()

def cellExistStartCell : Range (TrackedState CellBranchState SepAgent (fun _ => Bool) Unit) where
  mem ts := ts = initTracked cellExistPlant .sL ∨ ts = initTracked cellExistPlant .sR
  witness := ⟨initTracked cellExistPlant .sL, Or.inl rfl⟩

def cellExistRightsSt (ts : TrackedState CellBranchState SepAgent (fun _ => Bool) Unit)
    (a : ∀ _ : SepAgent, Bool) : Prop :=
  match ts.cur with
  | .sL => a .a0 = false ∧ a .a1 = false
  | .sR => a .a0 = true ∧ a .a1 = true
  | .bad => False

def cellSingStep (s : CellBranchState) (a : ∀ _ : SepAgent, Bool) (t : CellBranchState) : Prop :=
  match s with
  | .sL => t = if (!(a .a0) && !(a .a1)) then .sL else .bad
  | .sR => t = if ((!(a .a0) && !(a .a1)) || (a .a0 && a .a1)) then .sR else .bad
  | .bad => t = .bad

def cellSingPlant : MultiAgentPlant CellBranchState SepAgent (fun _ => Bool) (fun _ => Unit) Unit where
  agentWitness := .a0
  actWitness _ := false
  floor s := match s with | .sL => True | .sR => True | .bad => False
  on _ _ := True
  step := cellSingStep
  onSerial s _ _ := by
    cases s with
    | sL => exact ⟨_, rfl⟩
    | sR => exact ⟨_, rfl⟩
    | bad => exact ⟨.bad, rfl⟩
  onExt _ _ _ _ h := h
  stepExt s a b t hExt hSt := by
    cases s with
    | sL => dsimp [cellSingStep] at hSt ⊢; rw [← hExt .a0, ← hExt .a1]; exact hSt
    | sR => dsimp [cellSingStep] at hSt ⊢; rw [← hExt .a0, ← hExt .a1]; exact hSt
    | bad => exact hSt
  obs _ _ := ()
  pubObs _ := ()

def cellSingStartCell : Range (TrackedState CellBranchState SepAgent (fun _ => Unit) Unit) where
  mem ts := ts = initTracked cellSingPlant .sL ∨ ts = initTracked cellSingPlant .sR
  witness := ⟨initTracked cellSingPlant .sL, Or.inl rfl⟩

def cellSingRightsSt (ts : TrackedState CellBranchState SepAgent (fun _ => Unit) Unit)
    (a : ∀ _ : SepAgent, Bool) : Prop :=
  match ts.cur with
  | .sL => a .a0 = false ∧ a .a1 = false
  | .sR => (a .a0 = false ∧ a .a1 = false) ∨ (a .a0 = true ∧ a .a1 = true)
  | .bad => False

/-- **Strict Non-Universal Cell-Right Separation (`nonUnivCellRightsSeparateFromStateLift`, `#[]`):**
Constructs explicit witnesses showing why `liftUnivRights` is strictly needed in both directions
to bridge cell-level `DynamicRectCompat` and state-level `DynamicStateRectCompat`:
1. **Existential cell rights (`liftExistRights`, `State ⇏ Cell`)**: `DynamicStateRectCompat` holds
   (even on a `pubHist`-uniform cell), yet `DynamicRectCompat` fails under `liftExistRights`, and
   `liftExistRights cellExistRightsSt ≠ liftUnivRights R'` for every state-level `R'`;
2. **Singleton-only cell rights (`liftSingletonRights`, `Cell ⇏ State`)** and unmeasurable `R_st`:
   both `DynamicRectCompat ... (liftSingletonRights ...)` and `DynamicRectCompat ... (liftUnivRights ...)`
   hold, yet `DynamicStateRectCompat` fails, and `liftSingletonRights cellSingRightsSt ≠ liftUnivRights R'`
   for every `R'`. -/
theorem nonUnivCellRightsSeparateFromStateLift :
    (DynamicStateRectCompat cellExistPlant cellExistRightsSt cellExistStartCell ∧
      ¬ DynamicRectCompat cellExistPlant (liftExistRights cellExistRightsSt) cellExistStartCell ∧
      ∀ R', liftExistRights cellExistRightsSt ≠ liftUnivRights R') ∧
    (DynamicRectCompat cellSingPlant (liftSingletonRights cellSingRightsSt) cellSingStartCell ∧
      DynamicRectCompat cellSingPlant (liftUnivRights cellSingRightsSt) cellSingStartCell ∧
      ¬ DynamicStateRectCompat cellSingPlant cellSingRightsSt cellSingStartCell ∧
      ∀ R', liftSingletonRights cellSingRightsSt ≠ liftUnivRights R') := by
  have hExistState : DynamicStateRectCompat cellExistPlant cellExistRightsSt cellExistStartCell := by
    let Perm : LocalPerm SepAgent (fun _ => Bool) (fun _ => Bool) := fun _ h ai =>
      match h with
      | [] => ai = false
      | b :: _ => ai = b
    let pi : LocalPolicy SepAgent (fun _ => Bool) (fun _ => Bool) := fun _ h =>
      match h with
      | [] => false
      | b :: _ => b
    have hIn : PolicyInPerm pi Perm := fun _ h => by
      cases h with
      | nil => rfl
      | cons b _ => rfl
    let K : TrackedState CellBranchState SepAgent (fun _ => Bool) Unit → Prop := fun ts =>
      (ts.cur = .sL ∧ ∀ i, ∃ tl, ts.hist i = false :: tl) ∨
      (ts.cur = .sR ∧ ∀ i, ∃ tl, ts.hist i = true :: tl)
    refine ⟨Perm, pi, hIn, fun ts hMem => ?_⟩
    have hK0 : K ts := by
      rcases hMem with rfl | rfl
      · exact Or.inl ⟨rfl, fun _ => ⟨[], rfl⟩⟩
      · exact Or.inr ⟨rfl, fun _ => ⟨[], rfl⟩⟩
    refine gfpGreatest (K := K) (fun u hu => ?_) ts hK0
    rcases hu with ⟨hCur, hHist⟩ | ⟨hCur, hHist⟩
    · refine ⟨by rw [hCur]; trivial, fun a hRa i => ?_, fun a hProd => ⟨trivial, fun t hSt => ?_⟩⟩
      · dsimp [cellExistRightsSt] at hRa
        rw [hCur] at hRa
        obtain ⟨tl, hTl⟩ := hHist i
        dsimp [Perm]
        rw [hTl]
        cases i with
        | a0 => exact hRa.1
        | a1 => exact hRa.2
      · obtain ⟨tl0, hTl0⟩ := hHist .a0
        obtain ⟨tl1, hTl1⟩ := hHist .a1
        have ha0 : a .a0 = false := by
          have hP := hProd .a0; dsimp [Perm] at hP; rw [hTl0] at hP; exact hP
        have ha1 : a .a1 = false := by
          have hP := hProd .a1; dsimp [Perm] at hP; rw [hTl1] at hP; exact hP
        rw [hCur] at hSt
        dsimp [cellExistPlant, cellExistStep] at hSt
        rw [ha0, ha1] at hSt
        exact Or.inl ⟨hSt, fun i => ⟨u.hist i, by dsimp [stepTracked]; rw [hSt]; rfl⟩⟩
    · refine ⟨by rw [hCur]; trivial, fun a hRa i => ?_, fun a hProd => ⟨trivial, fun t hSt => ?_⟩⟩
      · dsimp [cellExistRightsSt] at hRa
        rw [hCur] at hRa
        obtain ⟨tl, hTl⟩ := hHist i
        dsimp [Perm]
        rw [hTl]
        cases i with
        | a0 => exact hRa.1
        | a1 => exact hRa.2
      · obtain ⟨tl0, hTl0⟩ := hHist .a0
        obtain ⟨tl1, hTl1⟩ := hHist .a1
        have ha0 : a .a0 = true := by
          have hP := hProd .a0; dsimp [Perm] at hP; rw [hTl0] at hP; exact hP
        have ha1 : a .a1 = true := by
          have hP := hProd .a1; dsimp [Perm] at hP; rw [hTl1] at hP; exact hP
        rw [hCur] at hSt
        dsimp [cellExistPlant, cellExistStep] at hSt
        rw [ha0, ha1] at hSt
        exact Or.inr ⟨hSt, fun i => ⟨u.hist i, by dsimp [stepTracked]; rw [hSt]; rfl⟩⟩
  have hExistNotCell :
      ¬ DynamicRectCompat cellExistPlant (liftExistRights cellExistRightsSt) cellExistStartCell := by
    rintro ⟨Perm, _, _, hGR⟩
    have hUnf := gfpPostfixed
      (rectPermOpMono cellExistPlant (liftExistRights cellExistRightsSt) Perm) cellExistStartCell hGR
    let aTT : ∀ _ : SepAgent, Bool := fun _ => true
    have hR : liftExistRights cellExistRightsSt cellExistStartCell aTT :=
      ⟨initTracked cellExistPlant .sR, Or.inr rfl, ⟨rfl, rfl⟩⟩
    let tsL0 := initTracked cellExistPlant .sL
    have hProd : ProdLocalPerm Perm tsL0 aTT := hUnf.2.2.1 aTT hR tsL0 (Or.inl rfl)
    let tsBad := stepTracked cellExistPlant tsL0 .bad
    let YBad : Range (TrackedState CellBranchState SepAgent (fun _ => Bool) Unit) :=
      ⟨PermAfter cellExistPlant cellExistStartCell Perm tsBad.pubHist,
        ⟨tsBad, tsL0, aTT, Or.inl rfl, hProd, rfl, rfl, rfl⟩⟩
    have hGY := hUnf.2.2.2.1 YBad ⟨hUnf.2.1, tsBad.pubHist, fun _ => Iff.rfl⟩
    have hFlBad := (gfpPostfixed
      (rectPermOpMono cellExistPlant (liftExistRights cellExistRightsSt) Perm) YBad hGY).1
    exact hFlBad tsBad ⟨tsL0, aTT, Or.inl rfl, hProd, rfl, rfl, rfl⟩
  have hExistNotUniv : ∀ R', liftExistRights cellExistRightsSt ≠ liftUnivRights R' := by
    intro R' hEq
    let aTT : ∀ _ : SepAgent, Bool := fun _ => true
    let tsL0 := initTracked cellExistPlant .sL
    have hEx0 : liftExistRights cellExistRightsSt cellExistStartCell aTT :=
      ⟨initTracked cellExistPlant .sR, Or.inr rfl, ⟨rfl, rfl⟩⟩
    have hU0 : liftUnivRights R' cellExistStartCell aTT :=
      (congrFun (congrFun hEq cellExistStartCell) aTT) ▸ hEx0
    have hRL : R' tsL0 aTT := hU0 tsL0 (Or.inl rfl)
    let XL : Range (TrackedState CellBranchState SepAgent (fun _ => Bool) Unit) :=
      ⟨fun ts => ts = tsL0, ⟨tsL0, rfl⟩⟩
    have hUL : liftUnivRights R' XL aTT := fun _ h => by rw [h]; exact hRL
    have hExL : liftExistRights cellExistRightsSt XL aTT :=
      (congrFun (congrFun hEq XL) aTT) ▸ hUL
    obtain ⟨ts, hTs, hR⟩ := hExL
    rw [hTs] at hR
    exact Bool.noConfusion hR.1
  let PermS : LocalPerm SepAgent (fun _ => Unit) (fun _ => Bool) := fun _ _ ai => ai = false
  let piS : LocalPolicy SepAgent (fun _ => Unit) (fun _ => Bool) := fun _ _ => false
  have hInS : PolicyInPerm piS PermS := fun _ _ => rfl
  let KS : Range (TrackedState CellBranchState SepAgent (fun _ => Unit) Unit) → Prop := fun X =>
    (∃ tsL tsR, X.mem tsL ∧ X.mem tsR ∧ tsL.cur = .sL ∧ tsR.cur = .sR) ∧
    (∀ ts, X.mem ts → ts.cur = .sL ∨ ts.cur = .sR) ∧
    (∀ ts₁ ts₂, X.mem ts₁ → X.mem ts₂ → ts₁.pubHist = ts₂.pubHist)
  have hKS0 : KS cellSingStartCell := by
    refine ⟨⟨initTracked cellSingPlant .sL, initTracked cellSingPlant .sR,
        Or.inl rfl, Or.inr rfl, rfl, rfl⟩,
      fun ts h => h.elim (fun he => Or.inl (by rw [he]; rfl)) (fun he => Or.inr (by rw [he]; rfl)),
      fun ts₁ ts₂ h₁ h₂ => ?_⟩
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> rfl
  have hStepKS : ∀ X, KS X →
      (∀ ts, X.mem ts → cellSingPlant.floor ts.cur) ∧
      (∀ ts a, X.mem ts → ProdLocalPerm PermS ts a → cellSingPlant.on ts.cur a) ∧
      (∀ Y, PermNext cellSingPlant X PermS Y → KS Y) ∧
      (∀ σ : LocalPolicy SepAgent (fun _ => Unit) (fun _ => Bool), PolicyInPerm σ PermS →
        decentPreserves cellSingPlant KS X σ) ∧
      (∀ a, (∀ ts, X.mem ts → ProdLocalPerm PermS ts a) →
        obsPreserves (trackedCentralSystem cellSingPlant) (trackedPubChannel cellSingPlant) KS X a) := by
    intro X ⟨⟨tsL, tsR, hMemL, hMemR, hCurL, hCurR⟩, hOnly, hPub⟩
    have hFl : ∀ ts, X.mem ts → cellSingPlant.floor ts.cur := fun ts h => by
      rcases hOnly ts h with hc | hc <;> rw [hc] <;> trivial
    refine ⟨hFl, fun _ _ _ _ => trivial, fun Y ⟨_, pHist, hYPN⟩ => ?_,
      fun σ hSig => ⟨fun _ _ => trivial, fun Y ⟨_, pHist, hYDN⟩ => ?_⟩,
      fun a hAll => ⟨fun _ _ => trivial, fun Y ⟨_, pHist, hYObs⟩ => ?_⟩⟩
    · obtain ⟨w, hW⟩ := Y.witness
      obtain ⟨w0, _, hw0, _, _, hEqW, hPW⟩ := (hYPN w).mp hW
      have hPubEq : pHist = () :: w0.pubHist := by
        rw [← hPW, hEqW]; rfl
      have hLnext : cellSingPlant.step tsL.cur (fun _ => false) .sL := by
        rw [hCurL]; rfl
      have hRnext : cellSingPlant.step tsR.cur (fun _ => false) .sR := by
        rw [hCurR]; rfl
      have hPubL : (stepTracked cellSingPlant tsL .sL).pubHist = pHist := by
        rw [hPubEq]; exact congrArg (() :: ·) (hPub tsL w0 hMemL hw0)
      have hPubR : (stepTracked cellSingPlant tsR .sR).pubHist = pHist := by
        rw [hPubEq]; exact congrArg (() :: ·) (hPub tsR w0 hMemR hw0)
      refine ⟨⟨stepTracked cellSingPlant tsL .sL, stepTracked cellSingPlant tsR .sR,
        (hYPN _).mpr ⟨tsL, fun _ => false, hMemL, fun _ => rfl, hLnext, rfl, hPubL⟩,
        (hYPN _).mpr ⟨tsR, fun _ => false, hMemR, fun _ => rfl, hRnext, rfl, hPubR⟩, rfl, rfl⟩,
        fun u hu => ?_, fun u₁ u₂ hu₁ hu₂ => ?_⟩
      · obtain ⟨u0, au0, hu0, hProdU, huSt, _⟩ := (hYPN u).mp hu
        have ha0 : au0 .a0 = false := hProdU .a0
        have ha1 : au0 .a1 = false := hProdU .a1
        rcases hOnly u0 hu0 with hc | hc <;> rw [hc] at huSt
        · dsimp [cellSingPlant, cellSingStep] at huSt; rw [ha0, ha1] at huSt; exact Or.inl huSt
        · dsimp [cellSingPlant, cellSingStep] at huSt; rw [ha0, ha1] at huSt; exact Or.inr huSt
      · obtain ⟨_, _, _, _, _, _, hP1⟩ := (hYPN u₁).mp hu₁
        obtain ⟨_, _, _, _, _, _, hP2⟩ := (hYPN u₂).mp hu₂
        exact hP1.trans hP2.symm
    · obtain ⟨w, hW⟩ := Y.witness
      obtain ⟨w0, hw0, _, hEqW, hPW⟩ := (hYDN w).mp hW
      have hPubEq : pHist = () :: w0.pubHist := by
        rw [← hPW, hEqW]; rfl
      have hLnext : cellSingPlant.step tsL.cur (evalPolicy σ tsL) .sL := by
        have ha0 : evalPolicy σ tsL .a0 = false := hSig .a0 (tsL.hist .a0)
        have ha1 : evalPolicy σ tsL .a1 = false := hSig .a1 (tsL.hist .a1)
        rw [hCurL]; dsimp [cellSingPlant, cellSingStep]; rw [ha0, ha1]; rfl
      have hRnext : cellSingPlant.step tsR.cur (evalPolicy σ tsR) .sR := by
        have ha0 : evalPolicy σ tsR .a0 = false := hSig .a0 (tsR.hist .a0)
        have ha1 : evalPolicy σ tsR .a1 = false := hSig .a1 (tsR.hist .a1)
        rw [hCurR]; dsimp [cellSingPlant, cellSingStep]; rw [ha0, ha1]; rfl
      have hPubL : (stepTracked cellSingPlant tsL .sL).pubHist = pHist := by
        rw [hPubEq]; exact congrArg (() :: ·) (hPub tsL w0 hMemL hw0)
      have hPubR : (stepTracked cellSingPlant tsR .sR).pubHist = pHist := by
        rw [hPubEq]; exact congrArg (() :: ·) (hPub tsR w0 hMemR hw0)
      refine ⟨⟨stepTracked cellSingPlant tsL .sL, stepTracked cellSingPlant tsR .sR,
        (hYDN _).mpr ⟨tsL, hMemL, hLnext, rfl, hPubL⟩,
        (hYDN _).mpr ⟨tsR, hMemR, hRnext, rfl, hPubR⟩, rfl, rfl⟩,
        fun u hu => ?_, fun u₁ u₂ hu₁ hu₂ => ?_⟩
      · obtain ⟨u0, hu0, huSt, _⟩ := (hYDN u).mp hu
        have ha0 : evalPolicy σ u0 .a0 = false := hSig .a0 (u0.hist .a0)
        have ha1 : evalPolicy σ u0 .a1 = false := hSig .a1 (u0.hist .a1)
        rcases hOnly u0 hu0 with hc | hc <;> rw [hc] at huSt
        · dsimp [cellSingPlant, cellSingStep] at huSt; rw [ha0, ha1] at huSt; exact Or.inl huSt
        · dsimp [cellSingPlant, cellSingStep] at huSt; rw [ha0, ha1] at huSt; exact Or.inr huSt
      · obtain ⟨_, _, _, _, hP1⟩ := (hYDN u₁).mp hu₁
        obtain ⟨_, _, _, _, hP2⟩ := (hYDN u₂).mp hu₂
        exact hP1.trans hP2.symm
    · obtain ⟨w, hW⟩ := Y.witness
      obtain ⟨w0, hw0, ⟨_, hEqW⟩, hPW⟩ := (hYObs w).mp hW
      have hPubEq : pHist = () :: w0.pubHist := by
        rw [← hPW, hEqW]; rfl
      have ha0 : a .a0 = false := hAll tsL hMemL .a0
      have ha1 : a .a1 = false := hAll tsL hMemL .a1
      have hLnext : (trackedCentralSystem cellSingPlant).next tsL a (stepTracked cellSingPlant tsL .sL) :=
        ⟨by rw [hCurL]; dsimp [cellSingPlant, cellSingStep]; rw [ha0, ha1]; rfl, rfl⟩
      have hRnext : (trackedCentralSystem cellSingPlant).next tsR a (stepTracked cellSingPlant tsR .sR) :=
        ⟨by rw [hCurR]; dsimp [cellSingPlant, cellSingStep]; rw [ha0, ha1]; rfl, rfl⟩
      have hPubL : (trackedPubChannel cellSingPlant).report tsL a (stepTracked cellSingPlant tsL .sL) = pHist := by
        change (stepTracked cellSingPlant tsL .sL).pubHist = pHist
        rw [hPubEq]; exact congrArg (() :: ·) (hPub tsL w0 hMemL hw0)
      have hPubR : (trackedPubChannel cellSingPlant).report tsR a (stepTracked cellSingPlant tsR .sR) = pHist := by
        change (stepTracked cellSingPlant tsR .sR).pubHist = pHist
        rw [hPubEq]; exact congrArg (() :: ·) (hPub tsR w0 hMemR hw0)
      refine ⟨⟨stepTracked cellSingPlant tsL .sL, stepTracked cellSingPlant tsR .sR,
        (hYObs _).mpr ⟨tsL, hMemL, hLnext, hPubL⟩,
        (hYObs _).mpr ⟨tsR, hMemR, hRnext, hPubR⟩, rfl, rfl⟩,
        fun u hu => ?_, fun u₁ u₂ hu₁ hu₂ => ?_⟩
      · obtain ⟨u0, hu0, ⟨huSt, _⟩, _⟩ := (hYObs u).mp hu
        rcases hOnly u0 hu0 with hc | hc <;> rw [hc] at huSt
        · dsimp [trackedCentralSystem, cellSingPlant, cellSingStep] at huSt
          rw [ha0, ha1] at huSt; exact Or.inl huSt
        · dsimp [trackedCentralSystem, cellSingPlant, cellSingStep] at huSt
          rw [ha0, ha1] at huSt; exact Or.inr huSt
      · obtain ⟨_, _, _, hP1⟩ := (hYObs u₁).mp hu₁
        obtain ⟨_, _, _, hP2⟩ := (hYObs u₂).mp hu₂
        exact hP1.trans hP2.symm
  have hSingCell :
      DynamicRectCompat cellSingPlant (liftSingletonRights cellSingRightsSt) cellSingStartCell := by
    refine ⟨PermS, piS, hInS, gfpGreatest (K := KS) (fun X hKX => ?_) cellSingStartCell hKS0⟩
    have hS := hStepKS X hKX
    refine ⟨hS.1, hS.2.1, fun a hRa => ?_, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2⟩
    obtain ⟨tsL, tsR, hMemL, hMemR, hCurL, hCurR⟩ := hKX.1
    have hEqLR : tsL = tsR := hRa.1 tsL tsR hMemL hMemR
    have hCurEq : CellBranchState.sL = CellBranchState.sR := by
      rw [← hCurL, ← hCurR, hEqLR]
    exact CellBranchState.noConfusion hCurEq
  have hUnivCell :
      DynamicRectCompat cellSingPlant (liftUnivRights cellSingRightsSt) cellSingStartCell := by
    refine ⟨PermS, piS, hInS, gfpGreatest (K := KS) (fun X hKX => ?_) cellSingStartCell hKS0⟩
    have hS := hStepKS X hKX
    refine ⟨hS.1, hS.2.1, fun a hRa ts _ => ?_, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2⟩
    obtain ⟨tsL, _, hMemL, _, hCurL, _⟩ := hKX.1
    have hRL := hRa tsL hMemL
    dsimp [cellSingRightsSt] at hRL
    rw [hCurL] at hRL
    intro i
    cases i with
    | a0 => exact hRL.1
    | a1 => exact hRL.2
  have hSingNotState :
      ¬ DynamicStateRectCompat cellSingPlant cellSingRightsSt cellSingStartCell := by
    rintro ⟨Perm, _, _, hGS⟩
    let tsL0 := initTracked cellSingPlant .sL
    let tsR0 := initTracked cellSingPlant .sR
    have hUnfL := gfpPostfixed (rectStateOpMono cellSingPlant cellSingRightsSt Perm) tsL0
      (hGS tsL0 (Or.inl rfl))
    have hUnfR := gfpPostfixed (rectStateOpMono cellSingPlant cellSingRightsSt Perm) tsR0
      (hGS tsR0 (Or.inr rfl))
    let aTT : ∀ _ : SepAgent, Bool := fun _ => true
    have hProdR : ProdLocalPerm Perm tsR0 aTT := hUnfR.2.1 aTT (Or.inr ⟨rfl, rfl⟩)
    have hProdL : ProdLocalPerm Perm tsL0 aTT := fun i => hProdR i
    have hBad := (hUnfL.2.2 aTT hProdL).2 .bad rfl
    exact (gfpPostfixed (rectStateOpMono cellSingPlant cellSingRightsSt Perm) _ hBad).1
  have hSingNotUniv : ∀ R', liftSingletonRights cellSingRightsSt ≠ liftUnivRights R' := by
    intro R' hEq
    let aFF : ∀ _ : SepAgent, Bool := fun _ => false
    let tsL0 := initTracked cellSingPlant .sL
    let tsR0 := initTracked cellSingPlant .sR
    let XL : Range (TrackedState CellBranchState SepAgent (fun _ => Unit) Unit) :=
      ⟨fun ts => ts = tsL0, ⟨tsL0, rfl⟩⟩
    let XR : Range (TrackedState CellBranchState SepAgent (fun _ => Unit) Unit) :=
      ⟨fun ts => ts = tsR0, ⟨tsR0, rfl⟩⟩
    have hSL : liftSingletonRights cellSingRightsSt XL aFF :=
      ⟨fun _ _ h1 h2 => h1.trans h2.symm, fun _ h => by rw [h]; exact ⟨rfl, rfl⟩⟩
    have hSR : liftSingletonRights cellSingRightsSt XR aFF :=
      ⟨fun _ _ h1 h2 => h1.trans h2.symm, fun _ h => by rw [h]; exact Or.inl ⟨rfl, rfl⟩⟩
    have hUL : liftUnivRights R' XL aFF := (congrFun (congrFun hEq XL) aFF) ▸ hSL
    have hUR : liftUnivRights R' XR aFF := (congrFun (congrFun hEq XR) aFF) ▸ hSR
    have hU0 : liftUnivRights R' cellSingStartCell aFF := fun ts h => by
      rcases h with rfl | rfl
      · exact hUL tsL0 rfl
      · exact hUR tsR0 rfl
    have hS0 : liftSingletonRights cellSingRightsSt cellSingStartCell aFF :=
      (congrFun (congrFun hEq cellSingStartCell) aFF) ▸ hU0
    have hEq0 : tsL0 = tsR0 := hS0.1 tsL0 tsR0 (Or.inl rfl) (Or.inr rfl)
    have hCurEq : CellBranchState.sL = CellBranchState.sR := congrArg TrackedState.cur hEq0
    exact CellBranchState.noConfusion hCurEq
  exact ⟨⟨hExistState, hExistNotCell, hExistNotUniv⟩,
    ⟨hSingCell, hUnivCell, hSingNotState, hSingNotUniv⟩⟩

/-! ## 8. Pointwise-Nonempty Dynamic Rectangular Closure & Constructive Selectors -/

section PointwiseNonemptyRect

variable {S : Type u} {I : Type w} {ActI : I → Type v} {ObsI : I → Type y} {PubObs : Type z}

/-- Pointwise nonemptiness of a local permission family `Perm` across all agents and local histories,
without bundling a global witness policy `PolicyInPerm pi Perm`. -/
def PointwiseNonemptyPerm (Perm : LocalPerm I ObsI ActI) : Prop :=
  ∀ i h, ∃ ai : ActI i, Perm i h ai

/-- **Pointwise-Nonempty Dynamic Rectangular Compatibility (`PointwiseNonemptyDynamicRect`):**
Weakens `DynamicStateRectCompat` by requiring only `∀ i h, ∃ ai, Perm i h ai` instead of a
bundled global `LocalPolicy` selector `pi`. Constructively follows from `DynamicStateRectCompat`,
and coincides with `DynamicStateRectCompat` under any explicit `ChoiceSelector` (or in Rank-3
`Dao.Alignment.Quantitative.CoGovernance` via `Classical.choice`). -/
def PointwiseNonemptyDynamicRect (plant : MultiAgentPlant S I ActI ObsI PubObs)
    (R_st : TrackedState S I ObsI PubObs → (∀ i, ActI i) → Prop)
    (X₀ : Range (TrackedState S I ObsI PubObs)) : Prop :=
  ∃ Perm : LocalPerm I ObsI ActI,
    PointwiseNonemptyPerm Perm ∧
    ∀ ts, X₀.mem ts → Gfp (rectStateOp plant R_st Perm) ts

/-- Constructive (`#[]`) forward implication: any `DynamicStateRectCompat` witness gives a
`PointwiseNonemptyDynamicRect` witness via its bundled policy `pi`. -/
theorem dynamicStateRectImpliesPointwiseNonempty
    (plant : MultiAgentPlant S I ActI ObsI PubObs)
    (R_st : TrackedState S I ObsI PubObs → (∀ i, ActI i) → Prop)
    (X₀ : Range (TrackedState S I ObsI PubObs))
    (hState : DynamicStateRectCompat plant R_st X₀) :
    PointwiseNonemptyDynamicRect plant R_st X₀ := by
  obtain ⟨Perm, pi, hInPerm, hStart⟩ := hState
  exact ⟨Perm, fun i h => ⟨pi i h, hInPerm i h⟩, hStart⟩

/-- Explicit total selector interface turning existential action availability `∃ a, P a`
into an action witness `ActI i` without hardcoding `Classical.choice`. -/
structure ChoiceSelector (I : Type w) (ActI : I → Type v) where
  choose : ∀ i : I, ∀ P : ActI i → Prop, (∃ a, P a) → ActI i
  chooseSpec : ∀ i (P : ActI i → Prop) (hEx : ∃ a, P a), P (choose i P hEx)

/-- **Constructive `#[]` Equivalence under Any Explicit Selector (`pointwiseNonemptyIffDynamicStateRectOfSelector`):**
Given any explicit `ChoiceSelector I ActI`, `PointwiseNonemptyDynamicRect` is equivalent to
`DynamicStateRectCompat`. -/
theorem pointwiseNonemptyIffDynamicStateRectOfSelector
    (plant : MultiAgentPlant S I ActI ObsI PubObs)
    (R_st : TrackedState S I ObsI PubObs → (∀ i, ActI i) → Prop)
    (X₀ : Range (TrackedState S I ObsI PubObs))
    (sel : ChoiceSelector I ActI) :
    PointwiseNonemptyDynamicRect plant R_st X₀ ↔ DynamicStateRectCompat plant R_st X₀ := by
  constructor
  · rintro ⟨Perm, hNonEmpty, hStart⟩
    let pi : LocalPolicy I ObsI ActI := fun i h => sel.choose i (Perm i h) (hNonEmpty i h)
    have hInPerm : PolicyInPerm pi Perm := fun i h => sel.chooseSpec i (Perm i h) (hNonEmpty i h)
    exact ⟨Perm, pi, hInPerm, hStart⟩
  · exact dynamicStateRectImpliesPointwiseNonempty plant R_st X₀

/-- Constructive selector interface restricted to decidable predicates `DecidablePred P`. -/
structure DecidableChoiceSelector (I : Type w) (ActI : I → Type v) where
  choose : ∀ i : I, ∀ P : ActI i → Prop, DecidablePred P → (∃ a, P a) → ActI i
  chooseSpec : ∀ i (P : ActI i → Prop) (hDec : DecidablePred P) (hEx : ∃ a, P a),
    P (choose i P hDec hEx)

/-- Boolean-valued decidable local permission family (`bPerm i h ai = true`). -/
abbrev BoolLocalPerm (I : Type w) (ObsI : I → Type y) (ActI : I → Type v) :=
  ∀ i : I, List (ObsI i) → ActI i → Bool

/-- Lifts a `BoolLocalPerm` into `LocalPerm` via `bPerm i h ai = true`. -/
def boolPermToLocalPerm (bPerm : BoolLocalPerm I ObsI ActI) : LocalPerm I ObsI ActI :=
  fun i h ai => bPerm i h ai = true

/-- Pointwise-nonempty dynamic rectangular compatibility backed by a decidable `BoolLocalPerm`. -/
def PointwiseNonemptyDecidableDynamicRect (plant : MultiAgentPlant S I ActI ObsI PubObs)
    (R_st : TrackedState S I ObsI PubObs → (∀ i, ActI i) → Prop)
    (X₀ : Range (TrackedState S I ObsI PubObs)) : Prop :=
  ∃ bPerm : BoolLocalPerm I ObsI ActI,
    PointwiseNonemptyPerm (boolPermToLocalPerm bPerm) ∧
    ∀ ts, X₀.mem ts → Gfp (rectStateOp plant R_st (boolPermToLocalPerm bPerm)) ts

theorem decidablePointwiseNonemptyImpliesPointwiseNonempty
    (plant : MultiAgentPlant S I ActI ObsI PubObs)
    (R_st : TrackedState S I ObsI PubObs → (∀ i, ActI i) → Prop)
    (X₀ : Range (TrackedState S I ObsI PubObs))
    (hDec : PointwiseNonemptyDecidableDynamicRect plant R_st X₀) :
    PointwiseNonemptyDynamicRect plant R_st X₀ := by
  obtain ⟨bPerm, hNonEmpty, hStart⟩ := hDec
  exact ⟨boolPermToLocalPerm bPerm, hNonEmpty, hStart⟩

/-- Constructive `#[]` extraction from `PointwiseNonemptyDecidableDynamicRect` to
`DynamicStateRectCompat` under any `DecidableChoiceSelector`. -/
theorem decidablePointwiseNonemptyImpliesDynamicStateRectOfSelector
    (plant : MultiAgentPlant S I ActI ObsI PubObs)
    (R_st : TrackedState S I ObsI PubObs → (∀ i, ActI i) → Prop)
    (X₀ : Range (TrackedState S I ObsI PubObs))
    (sel : DecidableChoiceSelector I ActI)
    (hDec : PointwiseNonemptyDecidableDynamicRect plant R_st X₀) :
    DynamicStateRectCompat plant R_st X₀ := by
  obtain ⟨bPerm, hNonEmpty, hStart⟩ := hDec
  let Perm := boolPermToLocalPerm bPerm
  let hPermDec : ∀ i h, DecidablePred (Perm i h) :=
    fun i h ai => Bool.decEq (bPerm i h ai) true
  let pi : LocalPolicy I ObsI ActI :=
    fun i h => sel.choose i (Perm i h) (hPermDec i h) (hNonEmpty i h)
  have hInPerm : PolicyInPerm pi Perm :=
    fun i h => sel.chooseSpec i (Perm i h) (hPermDec i h) (hNonEmpty i h)
  exact ⟨Perm, pi, hInPerm, hStart⟩

end PointwiseNonemptyRect

/-- Concrete `#[]` constructive selector on `Bool` actions (needs zero `Classical.choice`). -/
def boolDecidableSelector (I : Type w) : DecidableChoiceSelector I (fun _ => Bool) where
  choose _ P hDec _ :=
    match hDec false with
    | isTrue _ => false
    | isFalse _ => true
  chooseSpec _ P hDec hEx := by
    cases hF : hDec false with
    | isTrue hp => exact hp
    | isFalse hnp =>
      obtain ⟨b, hb⟩ := hEx
      cases b with
      | false => exact False.elim (hnp hb)
      | true => exact hb

private def findNatBound (P : Nat → Prop) (hDec : ∀ k, Decidable (P k)) :
    ∀ m : Nat, (∃ k, k ≤ m ∧ P k) → { k : Nat // k ≤ m ∧ P k }
  | 0, hEx =>
    match hDec 0 with
    | isTrue hp => ⟨0, Nat.le_refl 0, hp⟩
    | isFalse hnp =>
      False.elim (by
        obtain ⟨k, hk0, hpk⟩ := hEx
        cases k with
        | zero => exact hnp hpk
        | succ k' => exact Nat.not_succ_le_zero k' hk0)
  | m + 1, hEx =>
    match hDec (m + 1) with
    | isTrue hp => ⟨m + 1, Nat.le_refl (m + 1), hp⟩
    | isFalse hnp =>
      have hPrev : ∃ k, k ≤ m ∧ P k := by
        obtain ⟨k, hkm, hpk⟩ := hEx
        cases Nat.eq_or_lt_of_le hkm with
        | inl hEq => exact False.elim (hnp (hEq ▸ hpk))
        | inr hLt => exact ⟨k, Nat.le_of_lt_succ hLt, hpk⟩
      let r := findNatBound P hDec m hPrev
      ⟨r.1, Nat.le_trans r.2.1 (Nat.le_succ m), r.2.2⟩

private def finPredDec (n : Nat) (P : Fin (n + 1) → Prop) (hDec : DecidablePred P) :
    ∀ k : Nat, Decidable (∃ hk : k < n + 1, P ⟨k, hk⟩) := fun k =>
  match Nat.decLt k (n + 1) with
  | isTrue hk =>
    match hDec ⟨k, hk⟩ with
    | isTrue hp => isTrue ⟨hk, hp⟩
    | isFalse hnp => isFalse (fun ⟨_, hp⟩ => hnp hp)
  | isFalse hnk => isFalse (fun ⟨hk, _⟩ => hnk hk)

/-- Concrete `#[]` constructive selector on `Fin (n i + 1)` actions (needs zero `Classical.choice`). -/
def finDecidableSelector (I : Type w) (n : I → Nat) :
    DecidableChoiceSelector I (fun i => Fin (n i + 1)) where
  choose i P hDec hEx :=
    let Q : Nat → Prop := fun k => ∃ hk : k < n i + 1, P ⟨k, hk⟩
    have hExQ : ∃ k, k ≤ n i ∧ Q k := by
      obtain ⟨a, ha⟩ := hEx
      exact ⟨a.val, Nat.le_of_lt_succ a.isLt, ⟨a.isLt, ha⟩⟩
    let r := findNatBound Q (finPredDec (n i) P hDec) (n i) hExQ
    ⟨r.1, r.2.2.1⟩
  chooseSpec i P hDec hEx :=
    let Q : Nat → Prop := fun k => ∃ hk : k < n i + 1, P ⟨k, hk⟩
    have hExQ : ∃ k, k ≤ n i ∧ Q k := by
      obtain ⟨a, ha⟩ := hEx
      exact ⟨a.val, Nat.le_of_lt_succ a.isLt, ⟨a.isLt, ha⟩⟩
    let r := findNatBound Q (finPredDec (n i) P hDec) (n i) hExQ
    r.2.2.2

def finMenuAct (i : SepAgent) : Type :=
  match i with
  | .a0 => Fin 3
  | .a1 => Fin 2

def finMenuDim (i : SepAgent) : Nat :=
  match i with
  | .a0 => 2
  | .a1 => 1

def finMenuStep (s : CoordState) (a : ∀ i : SepAgent, Fin (finMenuDim i + 1))
    (t : CoordState) : Prop :=
  match s with
  | .ok => t = if (a .a1).val == 0 then .ok else .bad
  | .bad => t = .bad

def finMenuPlant :
    MultiAgentPlant CoordState SepAgent (fun i => Fin (finMenuDim i + 1)) (fun _ => Unit) Unit where
  agentWitness := .a0
  actWitness i := ⟨0, Nat.zero_lt_succ (finMenuDim i)⟩
  floor s := match s with | .ok => True | .bad => False
  on _ _ := True
  step := finMenuStep
  onSerial s _ _ := by
    cases s with
    | ok => exact ⟨_, rfl⟩
    | bad => exact ⟨.bad, rfl⟩
  onExt _ _ _ _ h := h
  stepExt s a b t hExt hSt := by
    cases s with
    | ok => dsimp [finMenuStep] at hSt ⊢; rw [← hExt .a1]; exact hSt
    | bad => exact hSt
  obs _ _ := ()
  pubObs _ := ()

def finMenuStartCell :
    Range (TrackedState CoordState SepAgent (fun _ => Unit) Unit) where
  mem ts := ts = initTracked finMenuPlant .ok
  witness := ⟨initTracked finMenuPlant .ok, rfl⟩

def finMenuRightsSt :
    TrackedState CoordState SepAgent (fun _ => Unit) Unit →
      (∀ i : SepAgent, Fin (finMenuDim i + 1)) → Prop :=
  fun _ a => (a .a1).val = 0

/-- **Finite Action-Space `#[]` Selector Witness (`finiteActionSelectorWitness`):**
Shows that finite action spaces (`Bool` on `menuPlant`, and heterogeneous `Fin 3 × Fin 2` on
`finMenuPlant`) constructively satisfy `PointwiseNonemptyDecidableDynamicRect`, extract
`DynamicStateRectCompat` via `boolDecidableSelector` / `finDecidableSelector` with ZERO
`Classical.choice`, and witness that `boolDecidableSelector` and `finDecidableSelector` work
for any decidable permission family. -/
theorem finiteActionSelectorWitness :
    PointwiseNonemptyDecidableDynamicRect menuPlant menuRightsSt menuStartCell ∧
    DynamicStateRectCompat menuPlant menuRightsSt menuStartCell ∧
    PointwiseNonemptyDecidableDynamicRect finMenuPlant finMenuRightsSt finMenuStartCell ∧
    DynamicStateRectCompat finMenuPlant finMenuRightsSt finMenuStartCell := by
  let bPermBool : BoolLocalPerm SepAgent (fun _ => Unit) (fun _ => Bool) :=
    fun i _ ai => match i with | .a0 => true | .a1 => !ai
  have hBoolNE : PointwiseNonemptyPerm (boolPermToLocalPerm bPermBool) := fun i _ =>
    match i with
    | .a0 => ⟨false, rfl⟩
    | .a1 => ⟨false, rfl⟩
  have hBoolPt : PointwiseNonemptyDecidableDynamicRect menuPlant menuRightsSt menuStartCell := by
    let KS : TrackedState CoordState SepAgent (fun _ => Unit) Unit → Prop := fun ts => ts.cur = .ok
    refine ⟨bPermBool, hBoolNE, fun ts h => ?_⟩
    refine gfpGreatest (K := KS) (fun u hu => ?_) ts (by rw [h]; rfl)
    refine ⟨by rw [hu]; trivial, fun a hRa i => ?_, fun a hProd => ⟨trivial, fun t hSt => ?_⟩⟩
    · cases i with
      | a0 => rfl
      | a1 =>
        dsimp [boolPermToLocalPerm, bPermBool]
        dsimp [menuRightsSt] at hRa
        rw [hRa]
        rfl
    · rw [hu] at hSt
      have ha1b : (!a .a1) = true := hProd .a1
      have ha1 : a .a1 = false := by
        cases hEq : a .a1 with
        | false => rfl
        | true => rw [hEq] at ha1b; exact Bool.noConfusion ha1b
      dsimp [menuPlant, menuStep] at hSt
      rw [ha1] at hSt
      exact hSt
  have hBoolState : DynamicStateRectCompat menuPlant menuRightsSt menuStartCell :=
    decidablePointwiseNonemptyImpliesDynamicStateRectOfSelector
      menuPlant menuRightsSt menuStartCell (boolDecidableSelector SepAgent) hBoolPt
  let bPermFin : BoolLocalPerm SepAgent (fun _ => Unit) (fun i => Fin (finMenuDim i + 1)) :=
    fun i _ ai => match i with | .a0 => true | .a1 => ai.val == 0
  have hFinNE : PointwiseNonemptyPerm (boolPermToLocalPerm bPermFin) := fun i _ =>
    match i with
    | .a0 => ⟨⟨0, Nat.zero_lt_succ 2⟩, rfl⟩
    | .a1 => ⟨⟨0, Nat.zero_lt_succ 1⟩, rfl⟩
  have hFinPt : PointwiseNonemptyDecidableDynamicRect finMenuPlant finMenuRightsSt finMenuStartCell := by
    let KF : TrackedState CoordState SepAgent (fun _ => Unit) Unit → Prop := fun ts => ts.cur = .ok
    refine ⟨bPermFin, hFinNE, fun ts h => ?_⟩
    refine gfpGreatest (K := KF) (fun u hu => ?_) ts (by rw [h]; rfl)
    refine ⟨by rw [hu]; trivial, fun a hRa i => ?_, fun a hProd => ⟨trivial, fun t hSt => ?_⟩⟩
    · cases i with
      | a0 => rfl
      | a1 =>
        dsimp [boolPermToLocalPerm, bPermFin]
        dsimp [finMenuRightsSt] at hRa
        rw [hRa]
        rfl
    · rw [hu] at hSt
      have ha1 : ((a .a1).val == 0) = true := hProd .a1
      dsimp [finMenuPlant, finMenuStep] at hSt
      rw [ha1] at hSt
      exact hSt
  have hFinState : DynamicStateRectCompat finMenuPlant finMenuRightsSt finMenuStartCell :=
    decidablePointwiseNonemptyImpliesDynamicStateRectOfSelector
      finMenuPlant finMenuRightsSt finMenuStartCell (finDecidableSelector SepAgent finMenuDim) hFinPt
  exact ⟨hBoolPt, hBoolState, hFinPt, hFinState⟩


end Dao.Alignment.Theory.DecentralizedCellWitnesses
