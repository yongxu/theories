import WenBridges.General.Common
import Dao.Core.Structure.EncounterSediment

/-!
# General Bridges: `canon/09_encounter_sediment.gwen` ↔ `Dao.Core.Structure.EncounterSediment`

Six zero-axiom (`#[]`), bidirectionally transported (`direction: both`) bridges covering all four
layers of the `EncounterSediment` crystal:

1. `端口耦合保同余|es_port_coupling_preserves_all_congruence` ↔ `Dao.Core.Structure.EncounterSediment.portCouplingPreservesAllCongruence`
2. `行为结合坍阶|es_behavioral_assoc_collapses_stages` ↔ `Dao.Core.Structure.EncounterSediment.behavioralAssocCollapsesStages`
3. `自滤极点两难|es_self_filter_lfp_gfp_dilemma` ↔ `Dao.Core.Structure.EncounterSediment.selfFilterLfpGfpDilemma`
4. `全重置复原充要外锚|es_total_reset_recovery_iff_external_anchor` ↔ `Dao.Core.Structure.EncounterSediment.totalResetRecoveryIffExternalAnchor`
5. `外寄生同构铁墙|es_external_parasite_isomorphism_wall` ↔ `Dao.Core.Structure.EncounterSediment.externalParasiteIsomorphismWall`
6. `扩尺破局部寄生|es_scale_expansion_breaks_local_parasite` ↔ `Dao.Core.Structure.EncounterSediment.scaleExpansionBreaksLocalParasite`

Strictly `#[]` zero axioms, zero `propext`/`funext`/`Classical`/`simp`, zero outside theorem
dependencies in glue or helpers.
-/

namespace WenBridges.General.EncounterSediment

open WenBridges.General

universe u v w x

/-! ## Shared pure-constructor helpers (zero Init theorem imports) -/

theorem iffSymm {a b : Prop} (h : a ↔ b) : b ↔ a :=
  ⟨h.mpr, h.mp⟩

theorem notIffOfIff {a b : Prop} (h : a ↔ b) : (¬ a) ↔ (¬ b) :=
  ⟨fun na hb => na (h.mpr hb), fun nb ha => nb (h.mp ha)⟩

theorem andCongr {a b c d : Prop} (h1 : a ↔ c) (h2 : b ↔ d) : (a ∧ b) ↔ (c ∧ d) :=
  ⟨fun h => And.rec (motive := fun _ => c ∧ d) (fun ha hb => And.intro (h1.mp ha) (h2.mp hb)) h,
   fun h => And.rec (motive := fun _ => a ∧ b) (fun hc hd => And.intro (h1.mpr hc) (h2.mpr hd)) h⟩

theorem orCongr {a b c d : Prop} (h1 : a ↔ c) (h2 : b ↔ d) : (a ∨ b) ↔ (c ∨ d) :=
  ⟨fun h => Or.rec (motive := fun _ => c ∨ d) (fun ha => Or.inl (h1.mp ha)) (fun hb => Or.inr (h2.mp hb)) h,
   fun h => Or.rec (motive := fun _ => a ∨ b) (fun hc => Or.inl (h1.mpr hc)) (fun hd => Or.inr (h2.mpr hd)) h⟩

theorem existsCongr {α : Sort u} {P Q : α → Prop} (h : ∀ a, P a ↔ Q a) :
    (Exists P) ↔ (Exists Q) :=
  ⟨fun ex => Exists.rec (motive := fun _ => Exists Q) (fun a pa => Exists.intro a ((h a).mp pa)) ex,
   fun ex => Exists.rec (motive := fun _ => Exists P) (fun a qa => Exists.intro a ((h a).mpr qa)) ex⟩

theorem prodEq {α : Type u} {β : Type v} {a₁ a₂ : α} {b₁ b₂ : β}
    (ha : a₁ = a₂) (hb : b₁ = b₂) : (a₁, b₁) = (a₂, b₂) :=
  eqCongr2 Prod.mk ha hb

/-! ## 1. `端口耦合保同余|es_port_coupling_preserves_all_congruence` ↔ `EncounterSediment.portCouplingPreservesAllCongruence` -/

namespace PortCoupling

open WenCone.es_port_coupling_preserves_all_congruence

theorem eqIff {α : Sort u} (a b : α) : DaoliKernelV2Export.Eq α a b ↔ a = b :=
  ⟨fun h => DaoliKernelV2Export.Eq.rec (motive := fun x _ => a = x) (Eq.refl a) h,
   fun h => Eq.rec (motive := fun x _ => DaoliKernelV2Export.Eq α a x)
     (DaoliKernelV2Export.Eq.refl α a) h⟩

theorem andIff {A B A' B' : Prop} (hA : A ↔ A') (hB : B ↔ B') :
    DaoliKernelV2Export.And A B ↔ A' ∧ B' :=
  ⟨fun h => DaoliKernelV2Export.And.rec (motive := fun _ => A' ∧ B')
     (fun a b => And.intro (hA.mp a) (hB.mp b)) h,
   fun h => And.rec (motive := fun _ => DaoliKernelV2Export.And A B)
     (fun a b => DaoliKernelV2Export.And.intro A B (hA.mpr a) (hB.mpr b)) h⟩

theorem wenIff {A B A' B' : Prop} (hA : A ↔ A') (hB : B ↔ B') :
    DaoliKernelV2Export.And (A → B) (B → A) ↔ (A' ↔ B') :=
  ⟨fun h => DaoliKernelV2Export.And.rec (motive := fun _ => A' ↔ B')
     (fun f g => Iff.intro (fun a' => hB.mp (f (hA.mpr a'))) (fun b' => hA.mp (g (hB.mpr b')))) h,
   fun h => DaoliKernelV2Export.And.intro (A → B) (B → A)
     (fun a => hB.mpr (h.mp (hA.mp a))) (fun b => hA.mpr (h.mpr (hB.mp b)))⟩

noncomputable def prodToDao {α : Type u} {β : Type v} (p : DaoliKernelV2Export.Prod α β) : α × β :=
  (DaoliKernelV2Export.prod_fst α β p, DaoliKernelV2Export.prod_snd α β p)

def prodFromDao {α : Type u} {β : Type v} (p : α × β) : DaoliKernelV2Export.Prod α β :=
  DaoliKernelV2Export.Prod.mk α β p.1 p.2

theorem prodLeftInv {α : Type u} {β : Type v} (p : DaoliKernelV2Export.Prod α β) :
    prodFromDao (prodToDao p) = p :=
  DaoliKernelV2Export.Prod.rec (motive := fun x => prodFromDao (prodToDao x) = x)
    (fun a b => Eq.refl (DaoliKernelV2Export.Prod.mk α β a b)) p

def listToDao {α : Type u} : DaoliKernelV2Export.es_List α → List α
  | .nil _ => []
  | .cons _ hd tl => hd :: listToDao tl

def listFromDao {α : Type u} : List α → DaoliKernelV2Export.es_List α
  | [] => .nil α
  | hd :: tl => .cons α hd (listFromDao tl)

theorem listLeftInv {α : Type u} : ∀ l : DaoliKernelV2Export.es_List α, listFromDao (listToDao l) = l
  | .nil _ => Eq.refl _
  | .cons _ hd tl => eqCongrArg (DaoliKernelV2Export.es_List.cons α hd) (listLeftInv tl)

theorem listRightInv {α : Type u} : ∀ l : List α, listToDao (listFromDao l) = l
  | [] => Eq.refl []
  | hd :: tl => eqCongrArg (List.cons hd) (listRightInv tl)

theorem foldlToDao {S : Type u} {A : Type v} (step : S → A → S) :
    ∀ (ws : DaoliKernelV2Export.es_List A) (s : S),
      DaoliKernelV2Export.es_foldl S A step ws s = (listToDao ws).foldl step s
  | .nil _, s => Eq.refl s
  | .cons _ a rest, s => foldlToDao step rest (step s a)

theorem foldlFromDao {S : Type u} {A : Type v} (step : S → A → S) :
    ∀ (ws : List A) (s : S),
      DaoliKernelV2Export.es_foldl S A step (listFromDao ws) s = ws.foldl step s
  | [], s => Eq.refl s
  | a :: rest, s => foldlFromDao step rest (step s a)

noncomputable def pmToDao {S : Type u} {I : Type v} {O : Type w} (M : DaoliKernelV2Export.es_PortMachine S I O) :
    Dao.Core.Structure.EncounterSediment.PortMachine S I O :=
  { step := DaoliKernelV2Export.es_pm_step S I O M
    out := DaoliKernelV2Export.es_pm_out S I O M }

def pmFromDao {S : Type u} {I : Type v} {O : Type w}
    (M : Dao.Core.Structure.EncounterSediment.PortMachine S I O) :
    DaoliKernelV2Export.es_PortMachine S I O :=
  DaoliKernelV2Export.es_PortMachine.mk S I O M.step M.out

theorem sameObsIff {S : Type u} {A : Type v} {O : Type w}
    (step : S → A → S) (out : S → O) (s t : S) :
    DaoliKernelV2Export.es_Same S A O step (DaoliKernelV2Export.es_obsAsk S O out) s t ↔
      Dao.Core.Kernel.Continuation.Same step (Dao.Core.Structure.EncounterSediment.obsAsk out) s t :=
  ⟨fun h k =>
    let hk := h (DaoliKernelV2Export.Prod.mk _ O (listFromDao k.1) k.2)
    let h1 := foldlFromDao step k.1 s
    let h2 := foldlFromDao step k.1 t
    let hIff := (wenIff (eqIff _ _) (eqIff _ _)).mp hk
    ⟨fun hs => eqSubst (p := fun z => out z = k.2) h2 (hIff.mp (eqSubst (p := fun z => out z = k.2) (eqSymm h1) hs)),
     fun ht => eqSubst (p := fun z => out z = k.2) h1 (hIff.mpr (eqSubst (p := fun z => out z = k.2) (eqSymm h2) ht))⟩,
   fun h k =>
    DaoliKernelV2Export.Prod.rec
      (motive := fun k0 => DaoliKernelV2Export.And
        (DaoliKernelV2Export.es_after S A O step (DaoliKernelV2Export.es_obsAsk S O out) k0 s →
         DaoliKernelV2Export.es_after S A O step (DaoliKernelV2Export.es_obsAsk S O out) k0 t)
        (DaoliKernelV2Export.es_after S A O step (DaoliKernelV2Export.es_obsAsk S O out) k0 t →
         DaoliKernelV2Export.es_after S A O step (DaoliKernelV2Export.es_obsAsk S O out) k0 s))
      (fun ws o =>
        let hk := h (listToDao ws, o)
        let h1 := foldlToDao step ws s
        let h2 := foldlToDao step ws t
        (wenIff (eqIff _ _) (eqIff _ _)).mpr
          ⟨fun hs => eqSubst (p := fun z => out z = o) (eqSymm h2) (hk.mp (eqSubst (p := fun z => out z = o) h1 hs)),
           fun ht => eqSubst (p := fun z => out z = o) (eqSymm h1) (hk.mpr (eqSubst (p := fun z => out z = o) h2 ht))⟩) k⟩

theorem coupleStepToDao {SX IX OX SY IY OY E : Type u}
    (MX : DaoliKernelV2Export.es_PortMachine SX IX OX)
    (MY : DaoliKernelV2Export.es_PortMachine SY IY OY)
    (wireX : E → OY → IX) (wireY : E → OX → IY)
    (p : DaoliKernelV2Export.Prod SX SY) (e : E) :
    prodToDao (DaoliKernelV2Export.es_coupleStep SX IX OX SY IY OY E MX MY wireX wireY p e) =
      Dao.Core.Structure.EncounterSediment.coupleStep (pmToDao MX) (pmToDao MY) wireX wireY (prodToDao p) e :=
  Eq.refl _

theorem coupleFoldToDao {SX IX OX SY IY OY E : Type u}
    (MX : DaoliKernelV2Export.es_PortMachine SX IX OX)
    (MY : DaoliKernelV2Export.es_PortMachine SY IY OY)
    (wireX : E → OY → IX) (wireY : E → OX → IY) :
    ∀ (ws : DaoliKernelV2Export.es_List E) (p : DaoliKernelV2Export.Prod SX SY),
      prodToDao (DaoliKernelV2Export.es_foldl _ E
        (DaoliKernelV2Export.es_coupleStep SX IX OX SY IY OY E MX MY wireX wireY) ws p) =
      (listToDao ws).foldl
        (Dao.Core.Structure.EncounterSediment.coupleStep (pmToDao MX) (pmToDao MY) wireX wireY)
        (prodToDao p)
  | .nil _, _ => Eq.refl _
  | .cons _ e rest, p =>
      eqTrans (coupleFoldToDao MX MY wireX wireY rest _)
        (eqCongrArg (fun z => (listToDao rest).foldl
          (Dao.Core.Structure.EncounterSediment.coupleStep (pmToDao MX) (pmToDao MY) wireX wireY) z)
          (coupleStepToDao MX MY wireX wireY p e))

theorem coupleSameToDao {SX IX OX SY IY OY E : Type u}
    (MX : DaoliKernelV2Export.es_PortMachine SX IX OX)
    (MY : DaoliKernelV2Export.es_PortMachine SY IY OY)
    (wireX : E → OY → IX) (wireY : E → OX → IY) (x₁ x₂ : SX) (y₁ y₂ : SY) :
    DaoliKernelV2Export.es_Same (DaoliKernelV2Export.Prod SX SY) E (DaoliKernelV2Export.Prod OX OY)
      (DaoliKernelV2Export.es_coupleStep SX IX OX SY IY OY E MX MY wireX wireY)
      (DaoliKernelV2Export.es_obsAsk _ _ (DaoliKernelV2Export.es_coupleOut SX IX OX SY IY OY MX MY))
      (DaoliKernelV2Export.Prod.mk SX SY x₁ y₁) (DaoliKernelV2Export.Prod.mk SX SY x₂ y₂) ↔
    Dao.Core.Kernel.Continuation.Same
      (Dao.Core.Structure.EncounterSediment.coupleStep (pmToDao MX) (pmToDao MY) wireX wireY)
      (Dao.Core.Structure.EncounterSediment.obsAsk
        (Dao.Core.Structure.EncounterSediment.coupleOut (pmToDao MX) (pmToDao MY)))
      (x₁, y₁) (x₂, y₂) :=
  let cOutEq : ∀ (p : DaoliKernelV2Export.Prod SX SY) (o : DaoliKernelV2Export.Prod OX OY),
      DaoliKernelV2Export.Eq (DaoliKernelV2Export.Prod OX OY)
        (DaoliKernelV2Export.es_coupleOut SX IX OX SY IY OY MX MY p) o ↔
      Dao.Core.Structure.EncounterSediment.coupleOut (pmToDao MX) (pmToDao MY) (prodToDao p) = prodToDao o :=
    fun _ o =>
      ⟨fun h => eqCongrArg prodToDao ((eqIff _ _).mp h),
       fun h => (eqIff _ _).mpr (eqTrans (eqSymm (prodLeftInv _)) (eqTrans (eqCongrArg prodFromDao h) (prodLeftInv o)))⟩
  ⟨fun h k =>
    let hk := h (DaoliKernelV2Export.Prod.mk _ _ (listFromDao k.1) (prodFromDao k.2))
    let hIff := (wenIff (cOutEq _ _) (cOutEq _ _)).mp hk
    let hf1 := eqTrans (coupleFoldToDao MX MY wireX wireY (listFromDao k.1) (DaoliKernelV2Export.Prod.mk SX SY x₁ y₁))
      (eqCongrArg (fun ws => ws.foldl (Dao.Core.Structure.EncounterSediment.coupleStep (pmToDao MX) (pmToDao MY) wireX wireY) (x₁, y₁))
        (listRightInv k.1))
    let hf2 := eqTrans (coupleFoldToDao MX MY wireX wireY (listFromDao k.1) (DaoliKernelV2Export.Prod.mk SX SY x₂ y₂))
      (eqCongrArg (fun ws => ws.foldl (Dao.Core.Structure.EncounterSediment.coupleStep (pmToDao MX) (pmToDao MY) wireX wireY) (x₂, y₂))
        (listRightInv k.1))
    ⟨fun hs => eqSubst (p := fun z => Dao.Core.Structure.EncounterSediment.coupleOut (pmToDao MX) (pmToDao MY) z = k.2) hf2
       (hIff.mp (eqSubst (p := fun z => Dao.Core.Structure.EncounterSediment.coupleOut (pmToDao MX) (pmToDao MY) z = k.2) (eqSymm hf1) hs)),
     fun ht => eqSubst (p := fun z => Dao.Core.Structure.EncounterSediment.coupleOut (pmToDao MX) (pmToDao MY) z = k.2) hf1
       (hIff.mpr (eqSubst (p := fun z => Dao.Core.Structure.EncounterSediment.coupleOut (pmToDao MX) (pmToDao MY) z = k.2) (eqSymm hf2) ht))⟩,
   fun h k =>
    DaoliKernelV2Export.Prod.rec
      (motive := fun k0 => DaoliKernelV2Export.And
        (DaoliKernelV2Export.es_after _ E _
          (DaoliKernelV2Export.es_coupleStep SX IX OX SY IY OY E MX MY wireX wireY)
          (DaoliKernelV2Export.es_obsAsk _ _ (DaoliKernelV2Export.es_coupleOut SX IX OX SY IY OY MX MY)) k0
          (DaoliKernelV2Export.Prod.mk SX SY x₁ y₁) →
         DaoliKernelV2Export.es_after _ E _
          (DaoliKernelV2Export.es_coupleStep SX IX OX SY IY OY E MX MY wireX wireY)
          (DaoliKernelV2Export.es_obsAsk _ _ (DaoliKernelV2Export.es_coupleOut SX IX OX SY IY OY MX MY)) k0
          (DaoliKernelV2Export.Prod.mk SX SY x₂ y₂))
        (DaoliKernelV2Export.es_after _ E _
          (DaoliKernelV2Export.es_coupleStep SX IX OX SY IY OY E MX MY wireX wireY)
          (DaoliKernelV2Export.es_obsAsk _ _ (DaoliKernelV2Export.es_coupleOut SX IX OX SY IY OY MX MY)) k0
          (DaoliKernelV2Export.Prod.mk SX SY x₂ y₂) →
         DaoliKernelV2Export.es_after _ E _
          (DaoliKernelV2Export.es_coupleStep SX IX OX SY IY OY E MX MY wireX wireY)
          (DaoliKernelV2Export.es_obsAsk _ _ (DaoliKernelV2Export.es_coupleOut SX IX OX SY IY OY MX MY)) k0
          (DaoliKernelV2Export.Prod.mk SX SY x₁ y₁)))
      (fun ws o =>
        let hk := h (listToDao ws, prodToDao o)
        let hf1 := coupleFoldToDao MX MY wireX wireY ws (DaoliKernelV2Export.Prod.mk SX SY x₁ y₁)
        let hf2 := coupleFoldToDao MX MY wireX wireY ws (DaoliKernelV2Export.Prod.mk SX SY x₂ y₂)
        (wenIff (cOutEq _ o) (cOutEq _ o)).mpr
          ⟨fun hs => eqSubst (p := fun z => Dao.Core.Structure.EncounterSediment.coupleOut (pmToDao MX) (pmToDao MY) z = prodToDao o) (eqSymm hf2)
             (hk.mp (eqSubst (p := fun z => Dao.Core.Structure.EncounterSediment.coupleOut (pmToDao MX) (pmToDao MY) z = prodToDao o) hf1 hs)),
           fun ht => eqSubst (p := fun z => Dao.Core.Structure.EncounterSediment.coupleOut (pmToDao MX) (pmToDao MY) z = prodToDao o) (eqSymm hf1)
             (hk.mpr (eqSubst (p := fun z => Dao.Core.Structure.EncounterSediment.coupleOut (pmToDao MX) (pmToDao MY) z = prodToDao o) hf2 ht))⟩) k⟩

def dataBridges : List (Lean.Name × Lean.Name × Lean.Name) := [
  (``DaoliKernelV2Export.Eq, ``Eq, ``eqIff),
  (``DaoliKernelV2Export.And, ``And, ``andIff),
  (``DaoliKernelV2Export.Prod, ``Prod, ``prodLeftInv),
  (``DaoliKernelV2Export.es_List, ``List, ``listLeftInv),
  (``DaoliKernelV2Export.es_Same, ``Dao.Core.Kernel.Continuation.Same, ``sameObsIff)]

end PortCoupling

namespace PortCouplingBridge

open WenBridges.General.EncounterSediment.PortCoupling
open WenCone.es_port_coupling_preserves_all_congruence

namespace WenEntry

def hx {SX IX OX : Type u} (MX : DaoliKernelV2Export.es_PortMachine SX IX OX) (x₁ x₂ : SX) : Prop :=
  DaoliKernelV2Export.es_Same SX IX OX (DaoliKernelV2Export.es_pm_step SX IX OX MX)
    (DaoliKernelV2Export.es_obsAsk SX OX (DaoliKernelV2Export.es_pm_out SX IX OX MX)) x₁ x₂

def hy {SY IY OY : Type u} (MY : DaoliKernelV2Export.es_PortMachine SY IY OY) (y₁ y₂ : SY) : Prop :=
  DaoliKernelV2Export.es_Same SY IY OY (DaoliKernelV2Export.es_pm_step SY IY OY MY)
    (DaoliKernelV2Export.es_obsAsk SY OY (DaoliKernelV2Export.es_pm_out SY IY OY MY)) y₁ y₂

def conclusion {SX IX OX SY IY OY E : Type u}
    (MX : DaoliKernelV2Export.es_PortMachine SX IX OX)
    (MY : DaoliKernelV2Export.es_PortMachine SY IY OY)
    (wireX : E → OY → IX) (wireY : E → OX → IY) (x₁ x₂ : SX) (y₁ y₂ : SY) : Prop :=
  DaoliKernelV2Export.es_Same (DaoliKernelV2Export.Prod SX SY) E (DaoliKernelV2Export.Prod OX OY)
    (DaoliKernelV2Export.es_coupleStep SX IX OX SY IY OY E MX MY wireX wireY)
    (DaoliKernelV2Export.es_obsAsk (DaoliKernelV2Export.Prod SX SY) (DaoliKernelV2Export.Prod OX OY)
      (DaoliKernelV2Export.es_coupleOut SX IX OX SY IY OY MX MY))
    (DaoliKernelV2Export.Prod.mk SX SY x₁ y₁) (DaoliKernelV2Export.Prod.mk SX SY x₂ y₂)

end WenEntry

set_option linter.unusedVariables false in
def WenStatement.{w1} : Prop :=
  ∀ (SX IX OX SY IY OY E : Type w1)
    (MX : DaoliKernelV2Export.es_PortMachine SX IX OX)
    (MY : DaoliKernelV2Export.es_PortMachine SY IY OY)
    (wireX : E → OY → IX) (wireY : E → OX → IY)
    (x1 x2 : SX) (y1 y2 : SY)
    (hx : WenEntry.hx MX x1 x2)
    (hy : WenEntry.hy MY y1 y2),
    WenEntry.conclusion MX MY wireX wireY x1 x2 y1 y2

theorem wenStatementIsExport : WenStatement.{u} :=
  @DaoliKernelV2Export.es_port_coupling_preserves_all_congruence

namespace DaoEntry

def hx {SX IX OX : Type u} (MX : Dao.Core.Structure.EncounterSediment.PortMachine SX IX OX) (x₁ x₂ : SX) : Prop :=
  Dao.Core.Kernel.Continuation.Same MX.step (Dao.Core.Structure.EncounterSediment.obsAsk MX.out) x₁ x₂

def hy {SY IY OY : Type u} (MY : Dao.Core.Structure.EncounterSediment.PortMachine SY IY OY) (y₁ y₂ : SY) : Prop :=
  Dao.Core.Kernel.Continuation.Same MY.step (Dao.Core.Structure.EncounterSediment.obsAsk MY.out) y₁ y₂

def conclusion {SX IX OX SY IY OY E : Type u}
    (MX : Dao.Core.Structure.EncounterSediment.PortMachine SX IX OX)
    (MY : Dao.Core.Structure.EncounterSediment.PortMachine SY IY OY)
    (wireX : E → OY → IX) (wireY : E → OX → IY) (x₁ x₂ : SX) (y₁ y₂ : SY) : Prop :=
  Dao.Core.Kernel.Continuation.Same
    (Dao.Core.Structure.EncounterSediment.coupleStep MX MY wireX wireY)
    (Dao.Core.Structure.EncounterSediment.obsAsk (Dao.Core.Structure.EncounterSediment.coupleOut MX MY))
    (x₁, y₁) (x₂, y₂)

end DaoEntry

def DaoStatement.{w1} : Prop :=
  ∀ {SX IX OX SY IY OY E : Type w1}
    (MX : Dao.Core.Structure.EncounterSediment.PortMachine SX IX OX)
    (MY : Dao.Core.Structure.EncounterSediment.PortMachine SY IY OY)
    (wireX : E → OY → IX) (wireY : E → OX → IY)
    {x₁ x₂ : SX} {y₁ y₂ : SY},
    DaoEntry.hx MX x₁ x₂ →
    DaoEntry.hy MY y₁ y₂ →
    DaoEntry.conclusion MX MY wireX wireY x₁ x₂ y₁ y₂

theorem daoStatementIsDao : DaoStatement.{u} :=
  @Dao.Core.Structure.EncounterSediment.portCouplingPreservesAllCongruence

section Substitutions
set_option linter.unusedVariables false

def sigmaSX (SX IX OX SY IY OY E : Type u) (MX : DaoliKernelV2Export.es_PortMachine SX IX OX)
    (MY : DaoliKernelV2Export.es_PortMachine SY IY OY) (wireX : E → OY → IX) (wireY : E → OX → IY)
    (x1 x2 : SX) (y1 y2 : SY) (hx : WenEntry.hx MX x1 x2) (hy : WenEntry.hy MY y1 y2) : Type u := SX
def sigmaIX (SX IX OX SY IY OY E : Type u) (MX : DaoliKernelV2Export.es_PortMachine SX IX OX)
    (MY : DaoliKernelV2Export.es_PortMachine SY IY OY) (wireX : E → OY → IX) (wireY : E → OX → IY)
    (x1 x2 : SX) (y1 y2 : SY) (hx : WenEntry.hx MX x1 x2) (hy : WenEntry.hy MY y1 y2) : Type u := IX
def sigmaOX (SX IX OX SY IY OY E : Type u) (MX : DaoliKernelV2Export.es_PortMachine SX IX OX)
    (MY : DaoliKernelV2Export.es_PortMachine SY IY OY) (wireX : E → OY → IX) (wireY : E → OX → IY)
    (x1 x2 : SX) (y1 y2 : SY) (hx : WenEntry.hx MX x1 x2) (hy : WenEntry.hy MY y1 y2) : Type u := OX
def sigmaSY (SX IX OX SY IY OY E : Type u) (MX : DaoliKernelV2Export.es_PortMachine SX IX OX)
    (MY : DaoliKernelV2Export.es_PortMachine SY IY OY) (wireX : E → OY → IX) (wireY : E → OX → IY)
    (x1 x2 : SX) (y1 y2 : SY) (hx : WenEntry.hx MX x1 x2) (hy : WenEntry.hy MY y1 y2) : Type u := SY
def sigmaIY (SX IX OX SY IY OY E : Type u) (MX : DaoliKernelV2Export.es_PortMachine SX IX OX)
    (MY : DaoliKernelV2Export.es_PortMachine SY IY OY) (wireX : E → OY → IX) (wireY : E → OX → IY)
    (x1 x2 : SX) (y1 y2 : SY) (hx : WenEntry.hx MX x1 x2) (hy : WenEntry.hy MY y1 y2) : Type u := IY
def sigmaOY (SX IX OX SY IY OY E : Type u) (MX : DaoliKernelV2Export.es_PortMachine SX IX OX)
    (MY : DaoliKernelV2Export.es_PortMachine SY IY OY) (wireX : E → OY → IX) (wireY : E → OX → IY)
    (x1 x2 : SX) (y1 y2 : SY) (hx : WenEntry.hx MX x1 x2) (hy : WenEntry.hy MY y1 y2) : Type u := OY
def sigmaE (SX IX OX SY IY OY E : Type u) (MX : DaoliKernelV2Export.es_PortMachine SX IX OX)
    (MY : DaoliKernelV2Export.es_PortMachine SY IY OY) (wireX : E → OY → IX) (wireY : E → OX → IY)
    (x1 x2 : SX) (y1 y2 : SY) (hx : WenEntry.hx MX x1 x2) (hy : WenEntry.hy MY y1 y2) : Type u := E
noncomputable def sigmaMX (SX IX OX SY IY OY E : Type u) (MX : DaoliKernelV2Export.es_PortMachine SX IX OX)
    (MY : DaoliKernelV2Export.es_PortMachine SY IY OY) (wireX : E → OY → IX) (wireY : E → OX → IY)
    (x1 x2 : SX) (y1 y2 : SY) (hx : WenEntry.hx MX x1 x2) (hy : WenEntry.hy MY y1 y2) :
    Dao.Core.Structure.EncounterSediment.PortMachine SX IX OX := pmToDao MX
noncomputable def sigmaMY (SX IX OX SY IY OY E : Type u) (MX : DaoliKernelV2Export.es_PortMachine SX IX OX)
    (MY : DaoliKernelV2Export.es_PortMachine SY IY OY) (wireX : E → OY → IX) (wireY : E → OX → IY)
    (x1 x2 : SX) (y1 y2 : SY) (hx : WenEntry.hx MX x1 x2) (hy : WenEntry.hy MY y1 y2) :
    Dao.Core.Structure.EncounterSediment.PortMachine SY IY OY := pmToDao MY
def sigmaWireX (SX IX OX SY IY OY E : Type u) (MX : DaoliKernelV2Export.es_PortMachine SX IX OX)
    (MY : DaoliKernelV2Export.es_PortMachine SY IY OY) (wireX : E → OY → IX) (wireY : E → OX → IY)
    (x1 x2 : SX) (y1 y2 : SY) (hx : WenEntry.hx MX x1 x2) (hy : WenEntry.hy MY y1 y2) : E → OY → IX := wireX
def sigmaWireY (SX IX OX SY IY OY E : Type u) (MX : DaoliKernelV2Export.es_PortMachine SX IX OX)
    (MY : DaoliKernelV2Export.es_PortMachine SY IY OY) (wireX : E → OY → IX) (wireY : E → OX → IY)
    (x1 x2 : SX) (y1 y2 : SY) (hx : WenEntry.hx MX x1 x2) (hy : WenEntry.hy MY y1 y2) : E → OX → IY := wireY
def sigmaX1 (SX IX OX SY IY OY E : Type u) (MX : DaoliKernelV2Export.es_PortMachine SX IX OX)
    (MY : DaoliKernelV2Export.es_PortMachine SY IY OY) (wireX : E → OY → IX) (wireY : E → OX → IY)
    (x1 x2 : SX) (y1 y2 : SY) (hx : WenEntry.hx MX x1 x2) (hy : WenEntry.hy MY y1 y2) : SX := x1
def sigmaX2 (SX IX OX SY IY OY E : Type u) (MX : DaoliKernelV2Export.es_PortMachine SX IX OX)
    (MY : DaoliKernelV2Export.es_PortMachine SY IY OY) (wireX : E → OY → IX) (wireY : E → OX → IY)
    (x1 x2 : SX) (y1 y2 : SY) (hx : WenEntry.hx MX x1 x2) (hy : WenEntry.hy MY y1 y2) : SX := x2
def sigmaY1 (SX IX OX SY IY OY E : Type u) (MX : DaoliKernelV2Export.es_PortMachine SX IX OX)
    (MY : DaoliKernelV2Export.es_PortMachine SY IY OY) (wireX : E → OY → IX) (wireY : E → OX → IY)
    (x1 x2 : SX) (y1 y2 : SY) (hx : WenEntry.hx MX x1 x2) (hy : WenEntry.hy MY y1 y2) : SY := y1
def sigmaY2 (SX IX OX SY IY OY E : Type u) (MX : DaoliKernelV2Export.es_PortMachine SX IX OX)
    (MY : DaoliKernelV2Export.es_PortMachine SY IY OY) (wireX : E → OY → IX) (wireY : E → OX → IY)
    (x1 x2 : SX) (y1 y2 : SY) (hx : WenEntry.hx MX x1 x2) (hy : WenEntry.hy MY y1 y2) : SY := y2

theorem hxGlue (SX IX OX SY IY OY E : Type u) (MX : DaoliKernelV2Export.es_PortMachine SX IX OX)
    (MY : DaoliKernelV2Export.es_PortMachine SY IY OY) (wireX : E → OY → IX) (wireY : E → OX → IY)
    (x1 x2 : SX) (y1 y2 : SY) (hx : WenEntry.hx MX x1 x2) (hy : WenEntry.hy MY y1 y2) :
    DaoEntry.hx (sigmaMX SX IX OX SY IY OY E MX MY wireX wireY x1 x2 y1 y2 hx hy)
      (sigmaX1 SX IX OX SY IY OY E MX MY wireX wireY x1 x2 y1 y2 hx hy)
      (sigmaX2 SX IX OX SY IY OY E MX MY wireX wireY x1 x2 y1 y2 hx hy) :=
  (sameObsIff (DaoliKernelV2Export.es_pm_step SX IX OX MX) (DaoliKernelV2Export.es_pm_out SX IX OX MX) x1 x2).mp hx

theorem hyGlue (SX IX OX SY IY OY E : Type u) (MX : DaoliKernelV2Export.es_PortMachine SX IX OX)
    (MY : DaoliKernelV2Export.es_PortMachine SY IY OY) (wireX : E → OY → IX) (wireY : E → OX → IY)
    (x1 x2 : SX) (y1 y2 : SY) (hx : WenEntry.hx MX x1 x2) (hy : WenEntry.hy MY y1 y2) :
    DaoEntry.hy (sigmaMY SX IX OX SY IY OY E MX MY wireX wireY x1 x2 y1 y2 hx hy)
      (sigmaY1 SX IX OX SY IY OY E MX MY wireX wireY x1 x2 y1 y2 hx hy)
      (sigmaY2 SX IX OX SY IY OY E MX MY wireX wireY x1 x2 y1 y2 hx hy) :=
  (sameObsIff (DaoliKernelV2Export.es_pm_step SY IY OY MY) (DaoliKernelV2Export.es_pm_out SY IY OY MY) y1 y2).mp hy

theorem conclusionGlue (SX IX OX SY IY OY E : Type u) (MX : DaoliKernelV2Export.es_PortMachine SX IX OX)
    (MY : DaoliKernelV2Export.es_PortMachine SY IY OY) (wireX : E → OY → IX) (wireY : E → OX → IY)
    (x1 x2 : SX) (y1 y2 : SY) (hx : WenEntry.hx MX x1 x2) (hy : WenEntry.hy MY y1 y2)
    (hDao : DaoEntry.conclusion
      (sigmaMX SX IX OX SY IY OY E MX MY wireX wireY x1 x2 y1 y2 hx hy)
      (sigmaMY SX IX OX SY IY OY E MX MY wireX wireY x1 x2 y1 y2 hx hy)
      (sigmaWireX SX IX OX SY IY OY E MX MY wireX wireY x1 x2 y1 y2 hx hy)
      (sigmaWireY SX IX OX SY IY OY E MX MY wireX wireY x1 x2 y1 y2 hx hy)
      (sigmaX1 SX IX OX SY IY OY E MX MY wireX wireY x1 x2 y1 y2 hx hy)
      (sigmaX2 SX IX OX SY IY OY E MX MY wireX wireY x1 x2 y1 y2 hx hy)
      (sigmaY1 SX IX OX SY IY OY E MX MY wireX wireY x1 x2 y1 y2 hx hy)
      (sigmaY2 SX IX OX SY IY OY E MX MY wireX wireY x1 x2 y1 y2 hx hy)) :
    WenEntry.conclusion MX MY wireX wireY x1 x2 y1 y2 :=
  (coupleSameToDao MX MY wireX wireY x1 x2 y1 y2).mpr hDao

end Substitutions

theorem wenFromDao : WenStatement.{u} :=
  fun SX IX OX SY IY OY E MX MY wireX wireY x1 x2 y1 y2 hx hy =>
    conclusionGlue SX IX OX SY IY OY E MX MY wireX wireY x1 x2 y1 y2 hx hy
      (@Dao.Core.Structure.EncounterSediment.portCouplingPreservesAllCongruence
        (sigmaSX SX IX OX SY IY OY E MX MY wireX wireY x1 x2 y1 y2 hx hy)
        (sigmaIX SX IX OX SY IY OY E MX MY wireX wireY x1 x2 y1 y2 hx hy)
        (sigmaOX SX IX OX SY IY OY E MX MY wireX wireY x1 x2 y1 y2 hx hy)
        (sigmaSY SX IX OX SY IY OY E MX MY wireX wireY x1 x2 y1 y2 hx hy)
        (sigmaIY SX IX OX SY IY OY E MX MY wireX wireY x1 x2 y1 y2 hx hy)
        (sigmaOY SX IX OX SY IY OY E MX MY wireX wireY x1 x2 y1 y2 hx hy)
        (sigmaE SX IX OX SY IY OY E MX MY wireX wireY x1 x2 y1 y2 hx hy)
        (sigmaMX SX IX OX SY IY OY E MX MY wireX wireY x1 x2 y1 y2 hx hy)
        (sigmaMY SX IX OX SY IY OY E MX MY wireX wireY x1 x2 y1 y2 hx hy)
        (sigmaWireX SX IX OX SY IY OY E MX MY wireX wireY x1 x2 y1 y2 hx hy)
        (sigmaWireY SX IX OX SY IY OY E MX MY wireX wireY x1 x2 y1 y2 hx hy)
        (sigmaX1 SX IX OX SY IY OY E MX MY wireX wireY x1 x2 y1 y2 hx hy)
        (sigmaX2 SX IX OX SY IY OY E MX MY wireX wireY x1 x2 y1 y2 hx hy)
        (sigmaY1 SX IX OX SY IY OY E MX MY wireX wireY x1 x2 y1 y2 hx hy)
        (sigmaY2 SX IX OX SY IY OY E MX MY wireX wireY x1 x2 y1 y2 hx hy)
        (hxGlue SX IX OX SY IY OY E MX MY wireX wireY x1 x2 y1 y2 hx hy)
        (hyGlue SX IX OX SY IY OY E MX MY wireX wireY x1 x2 y1 y2 hx hy))

theorem daoFromWen : DaoStatement.{u} :=
  fun {SX IX OX SY IY OY E} MX MY wireX wireY {x₁ x₂ y₁ y₂} hx hy =>
    (coupleSameToDao (pmFromDao MX) (pmFromDao MY) wireX wireY x₁ x₂ y₁ y₂).mp
      (DaoliKernelV2Export.es_port_coupling_preserves_all_congruence
        SX IX OX SY IY OY E (pmFromDao MX) (pmFromDao MY) wireX wireY x₁ x₂ y₁ y₂
        ((sameObsIff MX.step MX.out x₁ x₂).mpr hx)
        ((sameObsIff MY.step MY.out y₁ y₂).mpr hy))

def spec : Guard.Spec where
  id := "es_port_coupling_preserves_all_congruence"
  wenZh := "端口耦合保同余"
  wenEn := "es_port_coupling_preserves_all_congruence"
  wenUnit := "DAO-ENCOUNTER-SEDIMENT-A"
  wenFile := "wen/examples/general/canon/09_encounter_sediment.gwen"
  wenThm := ``DaoliKernelV2Export.es_port_coupling_preserves_all_congruence
  daoThm := ``Dao.Core.Structure.EncounterSediment.portCouplingPreservesAllCongruence
  daoFile := "formal/Dao/Core/Structure/EncounterSediment.lean"
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  dataBridges := PortCoupling.dataBridges
  helpers := [``iffSymm, ``eqSymm, ``eqTrans, ``eqCongrArg, ``eqSubst,
    ``wenIff, ``prodToDao, ``prodFromDao, ``listToDao, ``listFromDao, ``listRightInv,
    ``foldlToDao, ``foldlFromDao, ``pmToDao, ``pmFromDao, ``coupleStepToDao, ``coupleFoldToDao, ``coupleSameToDao]
  wenFromDao := ``wenFromDao
  daoFromWen := ``daoFromWen
  grade := "c"
  relation := "instance"
  specialised := "exact bidirectional EncounterSediment.portCouplingPreservesAllCongruence over pointwise PortMachine and List/Prod bijections (zero funext)"
  wenSide := [
    { sort := "carrier", index := 0, name := "SX" },
    { sort := "carrier", index := 1, name := "IX" },
    { sort := "carrier", index := 2, name := "OX" },
    { sort := "carrier", index := 3, name := "SY" },
    { sort := "carrier", index := 4, name := "IY" },
    { sort := "carrier", index := 5, name := "OY" },
    { sort := "carrier", index := 6, name := "E" },
    { sort := "carrier", index := 7, name := "MX" },
    { sort := "carrier", index := 8, name := "MY" },
    { sort := "carrier", index := 9, name := "wireX" },
    { sort := "carrier", index := 10, name := "wireY" },
    { sort := "carrier", index := 11, name := "x1" },
    { sort := "carrier", index := 12, name := "x2" },
    { sort := "carrier", index := 13, name := "y1" },
    { sort := "carrier", index := 14, name := "y2" },
    { sort := "premise", index := 15, name := "hx", entry := ``WenEntry.hx },
    { sort := "premise", index := 16, name := "hy", entry := ``WenEntry.hy },
    { sort := "conclusion", index := 17, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "carrier", index := 0, name := "SX", glue := ``sigmaSX },
    { sort := "carrier", index := 1, name := "IX", glue := ``sigmaIX },
    { sort := "carrier", index := 2, name := "OX", glue := ``sigmaOX },
    { sort := "carrier", index := 3, name := "SY", glue := ``sigmaSY },
    { sort := "carrier", index := 4, name := "IY", glue := ``sigmaIY },
    { sort := "carrier", index := 5, name := "OY", glue := ``sigmaOY },
    { sort := "carrier", index := 6, name := "E", glue := ``sigmaE },
    { sort := "carrier", index := 7, name := "MX", glue := ``sigmaMX },
    { sort := "carrier", index := 8, name := "MY", glue := ``sigmaMY },
    { sort := "carrier", index := 9, name := "wireX", glue := ``sigmaWireX },
    { sort := "carrier", index := 10, name := "wireY", glue := ``sigmaWireY },
    { sort := "carrier", index := 11, name := "x₁", glue := ``sigmaX1 },
    { sort := "carrier", index := 12, name := "x₂", glue := ``sigmaX2 },
    { sort := "carrier", index := 13, name := "y₁", glue := ``sigmaY1 },
    { sort := "carrier", index := 14, name := "y₂", glue := ``sigmaY2 },
    { sort := "premise", index := 15, name := "hx", entry := ``DaoEntry.hx, glue := ``hxGlue },
    { sort := "premise", index := 16, name := "hy", entry := ``DaoEntry.hy, glue := ``hyGlue },
    { sort := "conclusion", index := 17, name := "conclusion", entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]

#eval Guard.run spec `WenBridges.General.EncounterSediment.PortCouplingBridge
#print axioms wenFromDao
#print axioms daoFromWen

end PortCouplingBridge

/-! ## 2. `行为结合坍阶|es_behavioral_assoc_collapses_stages` ↔ `EncounterSediment.behavioralAssocCollapsesStages` -/

namespace BehavioralAssoc

open WenCone.es_behavioral_assoc_collapses_stages

theorem eqIff {α : Sort u} (a b : α) : DaoliKernelV2Export.Eq α a b ↔ a = b :=
  ⟨fun h => DaoliKernelV2Export.Eq.rec (motive := fun x _ => a = x) (Eq.refl a) h,
   fun h => Eq.rec (motive := fun x _ => DaoliKernelV2Export.Eq α a x)
     (DaoliKernelV2Export.Eq.refl α a) h⟩

theorem andIff {A B A' B' : Prop} (hA : A ↔ A') (hB : B ↔ B') :
    DaoliKernelV2Export.And A B ↔ A' ∧ B' :=
  ⟨fun h => DaoliKernelV2Export.And.rec (motive := fun _ => A' ∧ B')
     (fun a b => And.intro (hA.mp a) (hB.mp b)) h,
   fun h => And.rec (motive := fun _ => DaoliKernelV2Export.And A B)
     (fun a b => DaoliKernelV2Export.And.intro A B (hA.mpr a) (hB.mpr b)) h⟩

theorem orIff {A B A' B' : Prop} (hA : A ↔ A') (hB : B ↔ B') :
    DaoliKernelV2Export.Or A B ↔ A' ∨ B' :=
  ⟨fun h => DaoliKernelV2Export.Or.rec (motive := fun _ => A' ∨ B')
     (fun a => Or.inl (hA.mp a)) (fun b => Or.inr (hB.mp b)) h,
   fun h => Or.rec (motive := fun _ => DaoliKernelV2Export.Or A B)
     (fun a => DaoliKernelV2Export.Or.inl A B (hA.mpr a))
     (fun b => DaoliKernelV2Export.Or.inr A B (hB.mpr b)) h⟩

theorem existsIff {α : Sort u} {P Q : α → Prop} (h : ∀ a, P a ↔ Q a) :
    DaoliKernelV2Export.Exists α P ↔ ∃ a, Q a :=
  ⟨fun ex => DaoliKernelV2Export.Exists.rec (motive := fun _ => ∃ a, Q a)
     (fun a pa => Exists.intro a ((h a).mp pa)) ex,
   fun ex => Exists.rec (motive := fun _ => DaoliKernelV2Export.Exists α P)
     (fun a qa => DaoliKernelV2Export.Exists.intro α P a ((h a).mpr qa)) ex⟩

theorem wenIff {A B A' B' : Prop} (hA : A ↔ A') (hB : B ↔ B') :
    DaoliKernelV2Export.And (A → B) (B → A) ↔ (A' ↔ B') :=
  ⟨fun h => DaoliKernelV2Export.And.rec (motive := fun _ => A' ↔ B')
     (fun f g => Iff.intro (fun a' => hB.mp (f (hA.mpr a'))) (fun b' => hA.mp (g (hB.mpr b')))) h,
   fun h => DaoliKernelV2Export.And.intro (A → B) (B → A)
     (fun a => hB.mpr (h.mp (hA.mp a))) (fun b => hA.mpr (h.mpr (hB.mp b)))⟩

def natToDao : DaoliKernelV2Export.Nat → Nat
  | .zero => Nat.zero
  | .succ n => Nat.succ (natToDao n)

def natFromDao : Nat → DaoliKernelV2Export.Nat
  | Nat.zero => .zero
  | Nat.succ n => .succ (natFromDao n)

theorem natLeftInv : ∀ n, natFromDao (natToDao n) = n
  | .zero => Eq.refl _
  | .succ n => eqCongrArg DaoliKernelV2Export.Nat.succ (natLeftInv n)

theorem natRightInv : ∀ n, natToDao (natFromDao n) = n
  | Nat.zero => Eq.refl Nat.zero
  | Nat.succ n => eqCongrArg Nat.succ (natRightInv n)

theorem genIff {U : Type u} (meet : U → U → U) (G₀ : U → Prop) :
    ∀ (n : DaoliKernelV2Export.Nat) (u : U),
      DaoliKernelV2Export.es_Gen U meet G₀ n u ↔
        Dao.Core.Structure.EncounterSediment.Gen meet G₀ (natToDao n) u
  | .zero, _ => iffRefl _
  | .succ k, _ =>
      orIff (genIff meet G₀ k _)
        (existsIff fun a => existsIff fun b =>
          andIff (genIff meet G₀ k a) (andIff (genIff meet G₀ k b) (eqIff _ _)))

def actToDao {U : Type u} (meet : U → U → U) (G₀ : U → Prop) (n : DaoliKernelV2Export.Nat) :
    DaoliKernelV2Export.es_Sum
      (DaoliKernelV2Export.es_Subtype U (DaoliKernelV2Export.es_Gen U meet G₀ n))
      (DaoliKernelV2Export.es_Subtype U (DaoliKernelV2Export.es_Gen U meet G₀ n)) →
    { u // Dao.Core.Structure.EncounterSediment.Gen meet G₀ (natToDao n) u } ⊕
    { u // Dao.Core.Structure.EncounterSediment.Gen meet G₀ (natToDao n) u }
  | .inl _ _ (.mk _ _ uv hu) => Sum.inl ⟨uv, (genIff meet G₀ n uv).mp hu⟩
  | .inr _ _ (.mk _ _ uv hu) => Sum.inr ⟨uv, (genIff meet G₀ n uv).mp hu⟩

def actFromDao {U : Type u} (meet : U → U → U) (G₀ : U → Prop) (n : DaoliKernelV2Export.Nat) :
    { u // Dao.Core.Structure.EncounterSediment.Gen meet G₀ (natToDao n) u } ⊕
    { u // Dao.Core.Structure.EncounterSediment.Gen meet G₀ (natToDao n) u } →
    DaoliKernelV2Export.es_Sum
      (DaoliKernelV2Export.es_Subtype U (DaoliKernelV2Export.es_Gen U meet G₀ n))
      (DaoliKernelV2Export.es_Subtype U (DaoliKernelV2Export.es_Gen U meet G₀ n))
  | .inl ⟨uv, hu⟩ => DaoliKernelV2Export.es_Sum.inl _ _ (DaoliKernelV2Export.es_Subtype.mk _ _ uv ((genIff meet G₀ n uv).mpr hu))
  | .inr ⟨uv, hu⟩ => DaoliKernelV2Export.es_Sum.inr _ _ (DaoliKernelV2Export.es_Subtype.mk _ _ uv ((genIff meet G₀ n uv).mpr hu))

def actListToDao {U : Type u} (meet : U → U → U) (G₀ : U → Prop) (n : DaoliKernelV2Export.Nat) :
    DaoliKernelV2Export.es_List
      (DaoliKernelV2Export.es_Sum
        (DaoliKernelV2Export.es_Subtype U (DaoliKernelV2Export.es_Gen U meet G₀ n))
        (DaoliKernelV2Export.es_Subtype U (DaoliKernelV2Export.es_Gen U meet G₀ n))) →
    List ({ u // Dao.Core.Structure.EncounterSediment.Gen meet G₀ (natToDao n) u } ⊕
          { u // Dao.Core.Structure.EncounterSediment.Gen meet G₀ (natToDao n) u })
  | .nil _ => []
  | .cons _ a rest => actToDao meet G₀ n a :: actListToDao meet G₀ n rest

def actListFromDao {U : Type u} (meet : U → U → U) (G₀ : U → Prop) (n : DaoliKernelV2Export.Nat) :
    List ({ u // Dao.Core.Structure.EncounterSediment.Gen meet G₀ (natToDao n) u } ⊕
          { u // Dao.Core.Structure.EncounterSediment.Gen meet G₀ (natToDao n) u }) →
    DaoliKernelV2Export.es_List
      (DaoliKernelV2Export.es_Sum
        (DaoliKernelV2Export.es_Subtype U (DaoliKernelV2Export.es_Gen U meet G₀ n))
        (DaoliKernelV2Export.es_Subtype U (DaoliKernelV2Export.es_Gen U meet G₀ n)))
  | [] => .nil _
  | a :: rest => .cons _ (actFromDao meet G₀ n a) (actListFromDao meet G₀ n rest)

theorem stageStepToDao {U : Type u} (meet : U → U → U) (G₀ : U → Prop) (n : DaoliKernelV2Export.Nat)
    (s : U) :
    ∀ a, DaoliKernelV2Export.es_stageStep U meet G₀ n s a =
      Dao.Core.Structure.EncounterSediment.stageStep meet G₀ (natToDao n) s (actToDao meet G₀ n a)
  | .inl _ _ (.mk _ _ _ _) => Eq.refl _
  | .inr _ _ (.mk _ _ _ _) => Eq.refl _

theorem stageStepFromDao {U : Type u} (meet : U → U → U) (G₀ : U → Prop) (n : DaoliKernelV2Export.Nat)
    (s : U) :
    ∀ a, DaoliKernelV2Export.es_stageStep U meet G₀ n s (actFromDao meet G₀ n a) =
      Dao.Core.Structure.EncounterSediment.stageStep meet G₀ (natToDao n) s a
  | .inl ⟨_, _⟩ => Eq.refl _
  | .inr ⟨_, _⟩ => Eq.refl _

theorem stageFoldToDao {U : Type u} (meet : U → U → U) (G₀ : U → Prop) (n : DaoliKernelV2Export.Nat) :
    ∀ ws (s : U),
      DaoliKernelV2Export.es_foldl U _ (DaoliKernelV2Export.es_stageStep U meet G₀ n) ws s =
        (actListToDao meet G₀ n ws).foldl
          (Dao.Core.Structure.EncounterSediment.stageStep meet G₀ (natToDao n)) s
  | .nil _, s => Eq.refl s
  | .cons _ a rest, s =>
      eqTrans (stageFoldToDao meet G₀ n rest _)
        (eqCongrArg (fun z => (actListToDao meet G₀ n rest).foldl
          (Dao.Core.Structure.EncounterSediment.stageStep meet G₀ (natToDao n)) z)
          (stageStepToDao meet G₀ n s a))

theorem stageFoldFromDao {U : Type u} (meet : U → U → U) (G₀ : U → Prop) (n : DaoliKernelV2Export.Nat) :
    ∀ ws (s : U),
      DaoliKernelV2Export.es_foldl U _ (DaoliKernelV2Export.es_stageStep U meet G₀ n) (actListFromDao meet G₀ n ws) s =
        ws.foldl (Dao.Core.Structure.EncounterSediment.stageStep meet G₀ (natToDao n)) s
  | [], s => Eq.refl s
  | a :: rest, s =>
      eqTrans (stageFoldFromDao meet G₀ n rest _)
        (eqCongrArg (fun z => rest.foldl
          (Dao.Core.Structure.EncounterSediment.stageStep meet G₀ (natToDao n)) z)
          (stageStepFromDao meet G₀ n s a))

theorem stageSameIff {U : Type u} {O : Type v} (meet : U → U → U) (obs : U → O) (G₀ : U → Prop)
    (n : DaoliKernelV2Export.Nat) (s t : U) :
    DaoliKernelV2Export.es_StageSame U O meet obs G₀ n s t ↔
      Dao.Core.Structure.EncounterSediment.StageSame meet obs G₀ (natToDao n) s t :=
  ⟨fun h k =>
    let hk := h (DaoliKernelV2Export.Prod.mk _ O (actListFromDao meet G₀ n k.1) k.2)
    let hIff := (wenIff (eqIff _ _) (eqIff _ _)).mp hk
    let h1 := stageFoldFromDao meet G₀ n k.1 s
    let h2 := stageFoldFromDao meet G₀ n k.1 t
    ⟨fun hs => eqSubst (p := fun z => obs z = k.2) h2 (hIff.mp (eqSubst (p := fun z => obs z = k.2) (eqSymm h1) hs)),
     fun ht => eqSubst (p := fun z => obs z = k.2) h1 (hIff.mpr (eqSubst (p := fun z => obs z = k.2) (eqSymm h2) ht))⟩,
   fun h k =>
    DaoliKernelV2Export.Prod.rec
      (motive := fun k0 => DaoliKernelV2Export.And
        (DaoliKernelV2Export.es_after U _ O (DaoliKernelV2Export.es_stageStep U meet G₀ n)
          (DaoliKernelV2Export.es_obsAsk U O obs) k0 s →
         DaoliKernelV2Export.es_after U _ O (DaoliKernelV2Export.es_stageStep U meet G₀ n)
          (DaoliKernelV2Export.es_obsAsk U O obs) k0 t)
        (DaoliKernelV2Export.es_after U _ O (DaoliKernelV2Export.es_stageStep U meet G₀ n)
          (DaoliKernelV2Export.es_obsAsk U O obs) k0 t →
         DaoliKernelV2Export.es_after U _ O (DaoliKernelV2Export.es_stageStep U meet G₀ n)
          (DaoliKernelV2Export.es_obsAsk U O obs) k0 s))
      (fun ws o =>
        let hk := h (actListToDao meet G₀ n ws, o)
        let h1 := stageFoldToDao meet G₀ n ws s
        let h2 := stageFoldToDao meet G₀ n ws t
        (wenIff (eqIff _ _) (eqIff _ _)).mpr
          ⟨fun hs => eqSubst (p := fun z => obs z = o) (eqSymm h2) (hk.mp (eqSubst (p := fun z => obs z = o) h1 hs)),
           fun ht => eqSubst (p := fun z => obs z = o) (eqSymm h1) (hk.mpr (eqSubst (p := fun z => obs z = o) h2 ht))⟩) k⟩

theorem behavioralAssocIff {U : Type u} {O : Type v} (meet : U → U → U) (obs : U → O) (G₀ : U → Prop) :
    DaoliKernelV2Export.es_BehavioralAssoc U O meet obs G₀ ↔
      Dao.Core.Structure.EncounterSediment.BehavioralAssoc meet obs G₀ :=
  ⟨fun h a b c => (stageSameIff meet obs G₀ .zero _ _).mp (h a b c),
   fun h a b c => (stageSameIff meet obs G₀ .zero _ _).mpr (h a b c)⟩

def dataBridges : List (Lean.Name × Lean.Name × Lean.Name) := [
  (``DaoliKernelV2Export.Eq, ``Eq, ``eqIff),
  (``DaoliKernelV2Export.And, ``And, ``andIff),
  (``DaoliKernelV2Export.Or, ``Or, ``orIff),
  (``DaoliKernelV2Export.Exists, ``Exists, ``existsIff),
  (``DaoliKernelV2Export.Nat, ``Nat, ``natLeftInv),
  (``DaoliKernelV2Export.es_Gen, ``Dao.Core.Structure.EncounterSediment.Gen, ``genIff),
  (``DaoliKernelV2Export.es_StageSame, ``Dao.Core.Structure.EncounterSediment.StageSame, ``stageSameIff)]

end BehavioralAssoc

namespace BehavioralAssocBridge

open WenBridges.General.EncounterSediment.BehavioralAssoc
open WenCone.es_behavioral_assoc_collapses_stages

namespace WenEntry

def hBA {U : Type u} {O : Type v} (meet : U → U → U) (obs : U → O) (G0 : U → Prop) : Prop :=
  DaoliKernelV2Export.es_BehavioralAssoc U O meet obs G0

def conclusion {U : Type u} {O : Type v} (meet : U → U → U) (obs : U → O) (G0 : U → Prop)
    (n : DaoliKernelV2Export.Nat) (s t : U) : Prop :=
  DaoliKernelV2Export.And
    (DaoliKernelV2Export.es_StageSame U O meet obs G0 n s t →
     DaoliKernelV2Export.es_StageSame U O meet obs G0 .zero s t)
    (DaoliKernelV2Export.es_StageSame U O meet obs G0 .zero s t →
     DaoliKernelV2Export.es_StageSame U O meet obs G0 n s t)

end WenEntry

set_option linter.unusedVariables false in
def WenStatement.{w1, w2} : Prop :=
  ∀ (U : Type w1) (O : Type w2) (meet : U → U → U) (obs : U → O) (G0 : U → Prop)
    (hBA : WenEntry.hBA meet obs G0)
    (n : DaoliKernelV2Export.Nat) (s t : U),
      WenEntry.conclusion meet obs G0 n s t

theorem wenStatementIsExport : WenStatement.{u, v} :=
  @DaoliKernelV2Export.es_behavioral_assoc_collapses_stages

namespace DaoEntry

def hBA {U : Type u} {O : Type v} (meet : U → U → U) (obs : U → O) (G₀ : U → Prop) : Prop :=
  Dao.Core.Structure.EncounterSediment.BehavioralAssoc meet obs G₀

def conclusion {U : Type u} {O : Type v} (meet : U → U → U) (obs : U → O) (G₀ : U → Prop)
    (n : Nat) (s t : U) : Prop :=
  Dao.Core.Structure.EncounterSediment.StageSame meet obs G₀ n s t ↔
    Dao.Core.Structure.EncounterSediment.StageSame meet obs G₀ 0 s t

end DaoEntry

def DaoStatement.{w1, w2} : Prop :=
  ∀ {U : Type w1} {O : Type w2} (meet : U → U → U) (obs : U → O) (G₀ : U → Prop),
    DaoEntry.hBA meet obs G₀ →
    ∀ (n : Nat) (s t : U),
      DaoEntry.conclusion meet obs G₀ n s t

theorem daoStatementIsDao : DaoStatement.{u, v} :=
  @Dao.Core.Structure.EncounterSediment.behavioralAssocCollapsesStages

section Substitutions
set_option linter.unusedVariables false

def sigmaU (U : Type u) (O : Type v) (meet : U → U → U) (obs : U → O) (G0 : U → Prop)
    (hBA : WenEntry.hBA meet obs G0) (n : DaoliKernelV2Export.Nat) (s t : U) : Type u := U
def sigmaO (U : Type u) (O : Type v) (meet : U → U → U) (obs : U → O) (G0 : U → Prop)
    (hBA : WenEntry.hBA meet obs G0) (n : DaoliKernelV2Export.Nat) (s t : U) : Type v := O
def sigmaMeet (U : Type u) (O : Type v) (meet : U → U → U) (obs : U → O) (G0 : U → Prop)
    (hBA : WenEntry.hBA meet obs G0) (n : DaoliKernelV2Export.Nat) (s t : U) : U → U → U := meet
def sigmaObs (U : Type u) (O : Type v) (meet : U → U → U) (obs : U → O) (G0 : U → Prop)
    (hBA : WenEntry.hBA meet obs G0) (n : DaoliKernelV2Export.Nat) (s t : U) : U → O := obs
def sigmaG0 (U : Type u) (O : Type v) (meet : U → U → U) (obs : U → O) (G0 : U → Prop)
    (hBA : WenEntry.hBA meet obs G0) (n : DaoliKernelV2Export.Nat) (s t : U) : U → Prop := G0
def sigmaN (U : Type u) (O : Type v) (meet : U → U → U) (obs : U → O) (G0 : U → Prop)
    (hBA : WenEntry.hBA meet obs G0) (n : DaoliKernelV2Export.Nat) (s t : U) : Nat := natToDao n
def sigmaS (U : Type u) (O : Type v) (meet : U → U → U) (obs : U → O) (G0 : U → Prop)
    (hBA : WenEntry.hBA meet obs G0) (n : DaoliKernelV2Export.Nat) (s t : U) : U := s
def sigmaT (U : Type u) (O : Type v) (meet : U → U → U) (obs : U → O) (G0 : U → Prop)
    (hBA : WenEntry.hBA meet obs G0) (n : DaoliKernelV2Export.Nat) (s t : U) : U := t

theorem hBAGlue (U : Type u) (O : Type v) (meet : U → U → U) (obs : U → O) (G0 : U → Prop)
    (hBA : WenEntry.hBA meet obs G0) (n : DaoliKernelV2Export.Nat) (s t : U) :
    DaoEntry.hBA (sigmaMeet U O meet obs G0 hBA n s t) (sigmaObs U O meet obs G0 hBA n s t)
      (sigmaG0 U O meet obs G0 hBA n s t) :=
  (behavioralAssocIff meet obs G0).mp hBA

theorem conclusionGlue (U : Type u) (O : Type v) (meet : U → U → U) (obs : U → O) (G0 : U → Prop)
    (hBA : WenEntry.hBA meet obs G0) (n : DaoliKernelV2Export.Nat) (s t : U)
    (hDao : DaoEntry.conclusion (sigmaMeet U O meet obs G0 hBA n s t)
      (sigmaObs U O meet obs G0 hBA n s t) (sigmaG0 U O meet obs G0 hBA n s t)
      (sigmaN U O meet obs G0 hBA n s t) (sigmaS U O meet obs G0 hBA n s t)
      (sigmaT U O meet obs G0 hBA n s t)) :
    WenEntry.conclusion meet obs G0 n s t :=
  (wenIff (stageSameIff meet obs G0 n s t) (stageSameIff meet obs G0 .zero s t)).mpr hDao

end Substitutions

theorem wenFromDao : WenStatement.{u, v} :=
  fun U O meet obs G0 hBA n s t =>
    conclusionGlue U O meet obs G0 hBA n s t
      (@Dao.Core.Structure.EncounterSediment.behavioralAssocCollapsesStages
        (sigmaU U O meet obs G0 hBA n s t) (sigmaO U O meet obs G0 hBA n s t)
        (sigmaMeet U O meet obs G0 hBA n s t) (sigmaObs U O meet obs G0 hBA n s t)
        (sigmaG0 U O meet obs G0 hBA n s t) (hBAGlue U O meet obs G0 hBA n s t)
        (sigmaN U O meet obs G0 hBA n s t) (sigmaS U O meet obs G0 hBA n s t)
        (sigmaT U O meet obs G0 hBA n s t))

theorem daoFromWen : DaoStatement.{u, v} :=
  fun {U O} meet obs G₀ hBA n s t =>
    let hW := (wenIff (stageSameIff meet obs G₀ (natFromDao n) s t)
      (stageSameIff meet obs G₀ .zero s t)).mp
      (DaoliKernelV2Export.es_behavioral_assoc_collapses_stages U O meet obs G₀
        ((behavioralAssocIff meet obs G₀).mpr hBA) (natFromDao n) s t)
    eqSubst (p := fun k => Dao.Core.Structure.EncounterSediment.StageSame meet obs G₀ k s t ↔
      Dao.Core.Structure.EncounterSediment.StageSame meet obs G₀ 0 s t) (natRightInv n) hW

def spec : Guard.Spec where
  id := "es_behavioral_assoc_collapses_stages"
  wenZh := "行为结合坍阶"
  wenEn := "es_behavioral_assoc_collapses_stages"
  wenUnit := "DAO-ENCOUNTER-SEDIMENT-A"
  wenFile := "wen/examples/general/canon/09_encounter_sediment.gwen"
  wenThm := ``DaoliKernelV2Export.es_behavioral_assoc_collapses_stages
  daoThm := ``Dao.Core.Structure.EncounterSediment.behavioralAssocCollapsesStages
  daoFile := "formal/Dao/Core/Structure/EncounterSediment.lean"
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  dataBridges := BehavioralAssoc.dataBridges
  helpers := [``iffRefl, ``eqSymm, ``eqTrans, ``eqCongrArg, ``eqSubst,
    ``wenIff, ``natToDao, ``natFromDao, ``natRightInv,
    ``actToDao, ``actFromDao, ``actListToDao, ``actListFromDao,
    ``stageStepToDao, ``stageStepFromDao, ``stageFoldToDao, ``stageFoldFromDao, ``behavioralAssocIff]
  wenFromDao := ``wenFromDao
  daoFromWen := ``daoFromWen
  grade := "c"
  relation := "instance"
  specialised := "exact bidirectional EncounterSediment.behavioralAssocCollapsesStages over Nat/Gen/Subtype/Sum action bijections"
  wenSide := [
    { sort := "carrier", index := 0, name := "U" },
    { sort := "carrier", index := 1, name := "O" },
    { sort := "carrier", index := 2, name := "meet" },
    { sort := "carrier", index := 3, name := "obs" },
    { sort := "carrier", index := 4, name := "G0" },
    { sort := "premise", index := 5, name := "hBA", entry := ``WenEntry.hBA },
    { sort := "carrier", index := 6, name := "n" },
    { sort := "carrier", index := 7, name := "s" },
    { sort := "carrier", index := 8, name := "t" },
    { sort := "conclusion", index := 9, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "carrier", index := 0, name := "U", glue := ``sigmaU },
    { sort := "carrier", index := 1, name := "O", glue := ``sigmaO },
    { sort := "carrier", index := 2, name := "meet", glue := ``sigmaMeet },
    { sort := "carrier", index := 3, name := "obs", glue := ``sigmaObs },
    { sort := "carrier", index := 4, name := "G₀", glue := ``sigmaG0 },
    { sort := "premise", index := 5, name := "hBA", entry := ``DaoEntry.hBA, glue := ``hBAGlue },
    { sort := "carrier", index := 6, name := "n", glue := ``sigmaN },
    { sort := "carrier", index := 7, name := "s", glue := ``sigmaS },
    { sort := "carrier", index := 8, name := "t", glue := ``sigmaT },
    { sort := "conclusion", index := 9, name := "conclusion", entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]

#eval Guard.run spec `WenBridges.General.EncounterSediment.BehavioralAssocBridge
#print axioms wenFromDao
#print axioms daoFromWen

end BehavioralAssocBridge

/-! ## 3. `自滤极点两难|es_self_filter_lfp_gfp_dilemma` ↔ `EncounterSediment.selfFilterLfpGfpDilemma` -/

namespace SelfFilterDilemma

open WenCone.es_self_filter_lfp_gfp_dilemma

theorem falseIff : DaoliKernelV2Export.False ↔ False :=
  ⟨fun h => DaoliKernelV2Export.False.rec (motive := fun _ => False) h,
   fun h => False.rec (motive := fun _ => DaoliKernelV2Export.False) h⟩

theorem notIff {P Q : Prop} (h : P ↔ Q) : DaoliKernelV2Export.Not P ↔ ¬ Q :=
  ⟨fun np q => falseIff.mp (np (h.mpr q)),
   fun nq p => falseIff.mpr (nq (h.mp p))⟩

theorem eqIff {α : Sort u} (a b : α) : DaoliKernelV2Export.Eq α a b ↔ a = b :=
  ⟨fun h => DaoliKernelV2Export.Eq.rec (motive := fun x _ => a = x) (Eq.refl a) h,
   fun h => Eq.rec (motive := fun x _ => DaoliKernelV2Export.Eq α a x)
     (DaoliKernelV2Export.Eq.refl α a) h⟩

theorem andIff {A B A' B' : Prop} (hA : A ↔ A') (hB : B ↔ B') :
    DaoliKernelV2Export.And A B ↔ A' ∧ B' :=
  ⟨fun h => DaoliKernelV2Export.And.rec (motive := fun _ => A' ∧ B')
     (fun a b => And.intro (hA.mp a) (hB.mp b)) h,
   fun h => And.rec (motive := fun _ => DaoliKernelV2Export.And A B)
     (fun a b => DaoliKernelV2Export.And.intro A B (hA.mpr a) (hB.mpr b)) h⟩

theorem orIff {A B A' B' : Prop} (hA : A ↔ A') (hB : B ↔ B') :
    DaoliKernelV2Export.Or A B ↔ A' ∨ B' :=
  ⟨fun h => DaoliKernelV2Export.Or.rec (motive := fun _ => A' ∨ B')
     (fun a => Or.inl (hA.mp a)) (fun b => Or.inr (hB.mp b)) h,
   fun h => Or.rec (motive := fun _ => DaoliKernelV2Export.Or A B)
     (fun a => DaoliKernelV2Export.Or.inl A B (hA.mpr a))
     (fun b => DaoliKernelV2Export.Or.inr A B (hB.mpr b)) h⟩

theorem existsIff {α : Sort u} {P Q : α → Prop} (h : ∀ a, P a ↔ Q a) :
    DaoliKernelV2Export.Exists α P ↔ ∃ a, Q a :=
  ⟨fun ex => DaoliKernelV2Export.Exists.rec (motive := fun _ => ∃ a, Q a)
     (fun a pa => Exists.intro a ((h a).mp pa)) ex,
   fun ex => Exists.rec (motive := fun _ => DaoliKernelV2Export.Exists α P)
     (fun a qa => DaoliKernelV2Export.Exists.intro α P a ((h a).mpr qa)) ex⟩

theorem wenIff {A B A' B' : Prop} (hA : A ↔ A') (hB : B ↔ B') :
    DaoliKernelV2Export.And (A → B) (B → A) ↔ (A' ↔ B') :=
  ⟨fun h => DaoliKernelV2Export.And.rec (motive := fun _ => A' ↔ B')
     (fun f g => Iff.intro (fun a' => hB.mp (f (hA.mpr a'))) (fun b' => hA.mp (g (hB.mpr b')))) h,
   fun h => DaoliKernelV2Export.And.intro (A → B) (B → A)
     (fun a => hB.mpr (h.mp (hA.mp a))) (fun b => hA.mpr (h.mpr (hB.mp b)))⟩

noncomputable def pairToDao {U : Type u} (p : DaoliKernelV2Export.Prod U U) : U × U :=
  (DaoliKernelV2Export.prod_fst U U p, DaoliKernelV2Export.prod_snd U U p)

def pairFromDao {U : Type u} (p : U × U) : DaoliKernelV2Export.Prod U U :=
  DaoliKernelV2Export.Prod.mk U U p.1 p.2

theorem pairLeftInv {U : Type u} (p : DaoliKernelV2Export.Prod U U) : pairFromDao (pairToDao p) = p :=
  DaoliKernelV2Export.Prod.rec (motive := fun x => pairFromDao (pairToDao x) = x)
    (fun a b => Eq.refl (DaoliKernelV2Export.Prod.mk U U a b)) p

theorem opIff {U : Type u} {O : Type v} (meet : U → U → U) (obs : U → O) (blank : U)
    (A : DaoliKernelV2Export.Prod U U → Prop) (B : U × U → Prop)
    (hAB : ∀ p, A p ↔ B (pairToDao p)) (p : DaoliKernelV2Export.Prod U U) :
    DaoliKernelV2Export.es_selfFilterApartOp U O meet obs blank A p ↔
      Dao.Core.Structure.EncounterSediment.selfFilterApartOp meet obs blank B (pairToDao p) :=
  orIff (notIff (eqIff _ _))
    (existsIff fun u =>
      andIff (hAB (DaoliKernelV2Export.Prod.mk U U u blank))
        (orIff (hAB (DaoliKernelV2Export.Prod.mk U U _ _))
               (hAB (DaoliKernelV2Export.Prod.mk U U _ _))))

theorem gfpIff {U : Type u} {O : Type v} (meet : U → U → U) (obs : U → O) (blank : U)
    (p : DaoliKernelV2Export.Prod U U) :
    DaoliKernelV2Export.es_Gfp (DaoliKernelV2Export.Prod U U)
      (DaoliKernelV2Export.es_selfFilterApartOp U O meet obs blank) p ↔
    Dao.Core.Kernel.Fixpoint.Gfp
      (Dao.Core.Structure.EncounterSediment.selfFilterApartOp meet obs blank) (pairToDao p) :=
  ⟨fun h =>
    DaoliKernelV2Export.Exists.rec (motive := fun _ => Dao.Core.Kernel.Fixpoint.Gfp _ (pairToDao p))
      (fun (K : DaoliKernelV2Export.Prod U U → Prop) hK =>
        DaoliKernelV2Export.And.rec (motive := fun _ => Dao.Core.Kernel.Fixpoint.Gfp _ (pairToDao p))
          (fun (hPost : ∀ q, K q → DaoliKernelV2Export.es_selfFilterApartOp U O meet obs blank K q) (hKp : K p) =>
            Exists.intro (fun q => K (pairFromDao q))
              (And.intro
                (show Dao.Core.Kernel.Fixpoint.PostFixed _ (fun q => K (pairFromDao q)) from
                  fun q hq =>
                    (opIff meet obs blank K (fun r => K (pairFromDao r))
                      (fun r => eqSubst (p := fun z => K r ↔ K z) (eqSymm (pairLeftInv r)) (iffRefl _))
                      (pairFromDao q)).mp (hPost (pairFromDao q) hq))
                (eqSubst (p := K) (eqSymm (pairLeftInv p)) hKp))) hK) h,
   fun h =>
    Exists.rec (motive := fun _ => DaoliKernelV2Export.es_Gfp _ _ p)
      (fun (K : U × U → Prop) hK =>
        And.rec (motive := fun _ => DaoliKernelV2Export.es_Gfp _ _ p)
          (fun (hPost : ∀ q, K q → Dao.Core.Structure.EncounterSediment.selfFilterApartOp meet obs blank K q) (hKp : K (pairToDao p)) =>
            DaoliKernelV2Export.Exists.intro _ _ (fun q => K (pairToDao q))
              (DaoliKernelV2Export.And.intro _ _
                (show DaoliKernelV2Export.es_PostFixed _ _ (fun q => K (pairToDao q)) from
                  fun q hq =>
                    (opIff meet obs blank (fun r => K (pairToDao r)) K (fun _ => iffRefl _) q).mpr
                      (hPost (pairToDao q) hq))
                hKp)) hK) h⟩

theorem lfpIff {U : Type u} {O : Type v} (meet : U → U → U) (obs : U → O) (blank : U)
    (p : DaoliKernelV2Export.Prod U U) :
    DaoliKernelV2Export.es_Lfp (DaoliKernelV2Export.Prod U U)
      (DaoliKernelV2Export.es_selfFilterApartOp U O meet obs blank) p ↔
    Dao.Core.Kernel.Fixpoint.Lfp
      (Dao.Core.Structure.EncounterSediment.selfFilterApartOp meet obs blank) (pairToDao p) :=
  ⟨fun h K hPre =>
    h (fun q => K (pairToDao q))
      (fun q hq => hPre (pairToDao q)
        ((opIff meet obs blank (fun r => K (pairToDao r)) K (fun _ => iffRefl _) q).mp hq)),
   fun h K hPre =>
    eqSubst (p := K) (pairLeftInv p)
      (h (fun q => K (pairFromDao q))
        (fun q hq => hPre (pairFromDao q)
          ((opIff meet obs blank K (fun r => K (pairFromDao r))
            (fun r => eqSubst (p := fun z => K r ↔ K z) (eqSymm (pairLeftInv r)) (iffRefl _))
            (pairFromDao q)).mpr hq)))⟩

def dataBridges : List (Lean.Name × Lean.Name × Lean.Name) := [
  (``DaoliKernelV2Export.False, ``False, ``falseIff),
  (``DaoliKernelV2Export.Not, ``Not, ``notIff),
  (``DaoliKernelV2Export.Eq, ``Eq, ``eqIff),
  (``DaoliKernelV2Export.And, ``And, ``andIff),
  (``DaoliKernelV2Export.Or, ``Or, ``orIff),
  (``DaoliKernelV2Export.Exists, ``Exists, ``existsIff),
  (``DaoliKernelV2Export.Prod, ``Prod, ``pairLeftInv),
  (``DaoliKernelV2Export.es_selfFilterApartOp, ``Dao.Core.Structure.EncounterSediment.selfFilterApartOp, ``opIff)]

end SelfFilterDilemma

namespace SelfFilterDilemmaBridge

open WenBridges.General.EncounterSediment.SelfFilterDilemma
open WenCone.es_self_filter_lfp_gfp_dilemma

namespace WenEntry

def conclusion {U : Type u} {O : Type v} (meet : U → U → U) (obs : U → O) (blank : U) : Prop :=
  DaoliKernelV2Export.And
    (DaoliKernelV2Export.es_MonotoneOp (DaoliKernelV2Export.Prod U U)
      (DaoliKernelV2Export.es_selfFilterApartOp U O meet obs blank))
    (DaoliKernelV2Export.And
      (∀ (C : DaoliKernelV2Export.Prod U U → Prop),
        (∀ (p : DaoliKernelV2Export.Prod U U), C p →
          DaoliKernelV2Export.Exists U (fun u =>
            DaoliKernelV2Export.And (C (DaoliKernelV2Export.Prod.mk U U u blank))
              (DaoliKernelV2Export.Or
                (C (DaoliKernelV2Export.Prod.mk U U
                  (meet (DaoliKernelV2Export.prod_fst U U p) u)
                  (meet (DaoliKernelV2Export.prod_snd U U p) u)))
                (C (DaoliKernelV2Export.Prod.mk U U
                  (meet u (DaoliKernelV2Export.prod_fst U U p))
                  (meet u (DaoliKernelV2Export.prod_snd U U p))))))) →
        ∀ (p : DaoliKernelV2Export.Prod U U), C p →
          DaoliKernelV2Export.es_Gfp (DaoliKernelV2Export.Prod U U)
            (DaoliKernelV2Export.es_selfFilterApartOp U O meet obs blank) p)
      ((∀ (u : U), DaoliKernelV2Export.Not (DaoliKernelV2Export.Eq O (obs u) (obs blank)) →
          ∀ (s t : U), DaoliKernelV2Export.And
            (DaoliKernelV2Export.Eq U (meet s u) (meet t u))
            (DaoliKernelV2Export.Eq U (meet u s) (meet u t))) →
        ∀ (p : DaoliKernelV2Export.Prod U U),
          DaoliKernelV2Export.And
            (DaoliKernelV2Export.es_Lfp (DaoliKernelV2Export.Prod U U)
              (DaoliKernelV2Export.es_selfFilterApartOp U O meet obs blank) p →
             DaoliKernelV2Export.Not (DaoliKernelV2Export.Eq O
               (obs (DaoliKernelV2Export.prod_fst U U p))
               (obs (DaoliKernelV2Export.prod_snd U U p))))
            (DaoliKernelV2Export.Not (DaoliKernelV2Export.Eq O
               (obs (DaoliKernelV2Export.prod_fst U U p))
               (obs (DaoliKernelV2Export.prod_snd U U p))) →
             DaoliKernelV2Export.es_Lfp (DaoliKernelV2Export.Prod U U)
              (DaoliKernelV2Export.es_selfFilterApartOp U O meet obs blank) p)))

end WenEntry

def WenStatement.{w1, w2} : Prop :=
  ∀ (U : Type w1) (O : Type w2) (meet : U → U → U) (obs : U → O) (blank : U),
    WenEntry.conclusion meet obs blank

theorem wenStatementIsExport : WenStatement.{u, v} :=
  @DaoliKernelV2Export.es_self_filter_lfp_gfp_dilemma

namespace DaoEntry

def conclusion {U : Type u} {O : Type v} (meet : U → U → U) (obs : U → O) (blank : U) : Prop :=
  Dao.Core.Kernel.Fixpoint.MonotoneOp (Dao.Core.Structure.EncounterSediment.selfFilterApartOp meet obs blank) ∧
  (∀ C : U × U → Prop,
    (∀ p, C p → Exists fun u => C (u, blank) ∧ (C (meet p.1 u, meet p.2 u) ∨ C (meet u p.1, meet u p.2))) →
    ∀ p, C p → Dao.Core.Kernel.Fixpoint.Gfp (Dao.Core.Structure.EncounterSediment.selfFilterApartOp meet obs blank) p) ∧
  ((∀ u, obs u ≠ obs blank → ∀ s t, meet s u = meet t u ∧ meet u s = meet u t) →
    ∀ p, Dao.Core.Kernel.Fixpoint.Lfp (Dao.Core.Structure.EncounterSediment.selfFilterApartOp meet obs blank) p ↔
      obs p.1 ≠ obs p.2)

end DaoEntry

def DaoStatement.{w1, w2} : Prop :=
  ∀ {U : Type w1} {O : Type w2} (meet : U → U → U) (obs : U → O) (blank : U),
    DaoEntry.conclusion meet obs blank

theorem daoStatementIsDao : DaoStatement.{u, v} :=
  @Dao.Core.Structure.EncounterSediment.selfFilterLfpGfpDilemma

section Substitutions
set_option linter.unusedVariables false

def sigmaU (U : Type u) (O : Type v) (meet : U → U → U) (obs : U → O) (blank : U) : Type u := U
def sigmaO (U : Type u) (O : Type v) (meet : U → U → U) (obs : U → O) (blank : U) : Type v := O
def sigmaMeet (U : Type u) (O : Type v) (meet : U → U → U) (obs : U → O) (blank : U) : U → U → U := meet
def sigmaObs (U : Type u) (O : Type v) (meet : U → U → U) (obs : U → O) (blank : U) : U → O := obs
def sigmaBlank (U : Type u) (O : Type v) (meet : U → U → U) (obs : U → O) (blank : U) : U := blank

theorem conclusionGlue (U : Type u) (O : Type v) (meet : U → U → U) (obs : U → O) (blank : U)
    (hDao : DaoEntry.conclusion (sigmaMeet U O meet obs blank) (sigmaObs U O meet obs blank)
      (sigmaBlank U O meet obs blank)) :
    WenEntry.conclusion meet obs blank :=
  DaoliKernelV2Export.And.intro _ _
    (fun P Q hSub p hp =>
      let hP := (opIff meet obs blank P (fun r => P (pairFromDao r))
        (fun r => eqSubst (p := fun z => P r ↔ P z) (eqSymm (pairLeftInv r)) (iffRefl _)) p).mp hp
      let hQ := hDao.1 (fun r => P (pairFromDao r)) (fun r => Q (pairFromDao r))
        (fun r hr => hSub (pairFromDao r) hr) (pairToDao p) hP
      (opIff meet obs blank Q (fun r => Q (pairFromDao r))
        (fun r => eqSubst (p := fun z => Q r ↔ Q z) (eqSymm (pairLeftInv r)) (iffRefl _)) p).mpr hQ)
    (DaoliKernelV2Export.And.intro _ _
      (fun C hCl p hp =>
        (gfpIff meet obs blank p).mpr
          (hDao.2.1 (fun r => C (pairFromDao r))
            (fun r hr =>
              (existsIff fun u => andIff (iffRefl _) (orIff (iffRefl _) (iffRefl _))).mp
                (hCl (pairFromDao r) hr))
            (pairToDao p) (eqSubst (p := C) (eqSymm (pairLeftInv p)) hp)))
      (fun hAbs p =>
        (wenIff (lfpIff meet obs blank p) (notIff (eqIff _ _))).mpr
          (hDao.2.2
            (fun u hu s t => (andIff (eqIff _ _) (eqIff _ _)).mp
              (hAbs u ((notIff (eqIff _ _)).mpr hu) s t))
            (pairToDao p))))

end Substitutions

theorem wenFromDao : WenStatement.{u, v} :=
  fun U O meet obs blank =>
    conclusionGlue U O meet obs blank
      (@Dao.Core.Structure.EncounterSediment.selfFilterLfpGfpDilemma
        (sigmaU U O meet obs blank) (sigmaO U O meet obs blank)
        (sigmaMeet U O meet obs blank) (sigmaObs U O meet obs blank)
        (sigmaBlank U O meet obs blank))

theorem daoFromWen : DaoStatement.{u, v} :=
  fun {U O} meet obs blank =>
    let hW := (andIff (iffRefl _) (andIff (iffRefl _) (iffRefl _))).mp
      (DaoliKernelV2Export.es_self_filter_lfp_gfp_dilemma U O meet obs blank)
    ⟨fun P Q hSub p hp =>
      let hP := (opIff meet obs blank (fun r => P (pairToDao r)) P (fun _ => iffRefl _) (pairFromDao p)).mpr hp
      let hQ := hW.1 (fun r => P (pairToDao r)) (fun r => Q (pairToDao r))
        (fun r hr => hSub (pairToDao r) hr) (pairFromDao p) hP
      (opIff meet obs blank (fun r => Q (pairToDao r)) Q (fun _ => iffRefl _) (pairFromDao p)).mp hQ,
     fun C hCl p hp =>
      (gfpIff meet obs blank (pairFromDao p)).mp
        (hW.2.1 (fun r => C (pairToDao r))
          (fun r hr =>
            (existsIff fun _ => andIff (iffRefl _) (orIff (iffRefl _) (iffRefl _))).mpr
              (hCl (pairToDao r) hr))
          (pairFromDao p) hp),
     fun hAbs p =>
      (wenIff (lfpIff meet obs blank (pairFromDao p)) (notIff (eqIff _ _))).mp
        (hW.2.2
          (fun u hu s t => (andIff (eqIff _ _) (eqIff _ _)).mpr
            (hAbs u ((notIff (eqIff _ _)).mp hu) s t))
          (pairFromDao p))⟩

def spec : Guard.Spec where
  id := "es_self_filter_lfp_gfp_dilemma"
  wenZh := "自滤极点两难"
  wenEn := "es_self_filter_lfp_gfp_dilemma"
  wenUnit := "DAO-ENCOUNTER-SEDIMENT-B"
  wenFile := "wen/examples/general/canon/09_encounter_sediment.gwen"
  wenThm := ``DaoliKernelV2Export.es_self_filter_lfp_gfp_dilemma
  daoThm := ``Dao.Core.Structure.EncounterSediment.selfFilterLfpGfpDilemma
  daoFile := "formal/Dao/Core/Structure/EncounterSediment.lean"
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  dataBridges := SelfFilterDilemma.dataBridges
  helpers := [``iffRefl, ``eqSymm, ``eqSubst, ``wenIff, ``pairToDao, ``pairFromDao, ``gfpIff, ``lfpIff]
  wenFromDao := ``wenFromDao
  daoFromWen := ``daoFromWen
  grade := "c"
  relation := "instance"
  specialised := "exact bidirectional EncounterSediment.selfFilterLfpGfpDilemma (Iron Wall I-b) over Prod/Gfp/Lfp bijections"
  wenSide := [
    { sort := "carrier", index := 0, name := "U" },
    { sort := "carrier", index := 1, name := "O" },
    { sort := "carrier", index := 2, name := "meet" },
    { sort := "carrier", index := 3, name := "obs" },
    { sort := "carrier", index := 4, name := "blank" },
    { sort := "conclusion", index := 5, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "carrier", index := 0, name := "U", glue := ``sigmaU },
    { sort := "carrier", index := 1, name := "O", glue := ``sigmaO },
    { sort := "carrier", index := 2, name := "meet", glue := ``sigmaMeet },
    { sort := "carrier", index := 3, name := "obs", glue := ``sigmaObs },
    { sort := "carrier", index := 4, name := "blank", glue := ``sigmaBlank },
    { sort := "conclusion", index := 5, name := "conclusion", entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]

#eval Guard.run spec `WenBridges.General.EncounterSediment.SelfFilterDilemmaBridge
#print axioms wenFromDao
#print axioms daoFromWen

end SelfFilterDilemmaBridge

/-! ## 4. `全重置复原充要外锚|es_total_reset_recovery_iff_external_anchor` ↔ `EncounterSediment.totalResetRecoveryIffExternalAnchor` -/

namespace TotalResetAnchor

open WenCone.es_total_reset_recovery_iff_external_anchor

theorem falseIff : DaoliKernelV2Export.False ↔ False :=
  ⟨fun h => DaoliKernelV2Export.False.rec (motive := fun _ => False) h,
   fun h => False.rec (motive := fun _ => DaoliKernelV2Export.False) h⟩

theorem notIff {P Q : Prop} (h : P ↔ Q) : DaoliKernelV2Export.Not P ↔ ¬ Q :=
  ⟨fun np q => falseIff.mp (np (h.mpr q)),
   fun nq p => falseIff.mpr (nq (h.mp p))⟩

theorem eqIff {α : Sort u} (a b : α) : DaoliKernelV2Export.Eq α a b ↔ a = b :=
  ⟨fun h => DaoliKernelV2Export.Eq.rec (motive := fun x _ => a = x) (Eq.refl a) h,
   fun h => Eq.rec (motive := fun x _ => DaoliKernelV2Export.Eq α a x)
     (DaoliKernelV2Export.Eq.refl α a) h⟩

theorem andIff {A B A' B' : Prop} (hA : A ↔ A') (hB : B ↔ B') :
    DaoliKernelV2Export.And A B ↔ A' ∧ B' :=
  ⟨fun h => DaoliKernelV2Export.And.rec (motive := fun _ => A' ∧ B')
     (fun a b => And.intro (hA.mp a) (hB.mp b)) h,
   fun h => And.rec (motive := fun _ => DaoliKernelV2Export.And A B)
     (fun a b => DaoliKernelV2Export.And.intro A B (hA.mpr a) (hB.mpr b)) h⟩

theorem existsIff {α : Sort u} {P Q : α → Prop} (h : ∀ a, P a ↔ Q a) :
    DaoliKernelV2Export.Exists α P ↔ ∃ a, Q a :=
  ⟨fun ex => DaoliKernelV2Export.Exists.rec (motive := fun _ => ∃ a, Q a)
     (fun a pa => Exists.intro a ((h a).mp pa)) ex,
   fun ex => Exists.rec (motive := fun _ => DaoliKernelV2Export.Exists α P)
     (fun a qa => DaoliKernelV2Export.Exists.intro α P a ((h a).mpr qa)) ex⟩

theorem wenIff {A B A' B' : Prop} (hA : A ↔ A') (hB : B ↔ B') :
    DaoliKernelV2Export.And (A → B) (B → A) ↔ (A' ↔ B') :=
  ⟨fun h => DaoliKernelV2Export.And.rec (motive := fun _ => A' ↔ B')
     (fun f g => Iff.intro (fun a' => hB.mp (f (hA.mpr a'))) (fun b' => hA.mp (g (hB.mpr b')))) h,
   fun h => DaoliKernelV2Export.And.intro (A → B) (B → A)
     (fun a => hB.mpr (h.mp (hA.mp a))) (fun b => hA.mpr (h.mpr (hB.mp b)))⟩

noncomputable def prodToDao {α : Type u} {β : Type v} (p : DaoliKernelV2Export.Prod α β) : α × β :=
  (DaoliKernelV2Export.prod_fst α β p, DaoliKernelV2Export.prod_snd α β p)

def prodFromDao {α : Type u} {β : Type v} (p : α × β) : DaoliKernelV2Export.Prod α β :=
  DaoliKernelV2Export.Prod.mk α β p.1 p.2

theorem prodLeftInv {α : Type u} {β : Type v} (p : DaoliKernelV2Export.Prod α β) :
    prodFromDao (prodToDao p) = p :=
  DaoliKernelV2Export.Prod.rec (motive := fun x => prodFromDao (prodToDao x) = x)
    (fun a b => Eq.refl (DaoliKernelV2Export.Prod.mk α β a b)) p

noncomputable def pair2ToDao {A : Type u} {E : Type v}
    (p : DaoliKernelV2Export.Prod (DaoliKernelV2Export.Prod A E) (DaoliKernelV2Export.Prod A E)) :
    (A × E) × (A × E) :=
  (prodToDao (DaoliKernelV2Export.prod_fst _ _ p), prodToDao (DaoliKernelV2Export.prod_snd _ _ p))

def pair2FromDao {A : Type u} {E : Type v} (p : (A × E) × (A × E)) :
    DaoliKernelV2Export.Prod (DaoliKernelV2Export.Prod A E) (DaoliKernelV2Export.Prod A E) :=
  DaoliKernelV2Export.Prod.mk _ _ (prodFromDao p.1) (prodFromDao p.2)

theorem pair2LeftInv {A : Type u} {E : Type v}
    (p : DaoliKernelV2Export.Prod (DaoliKernelV2Export.Prod A E) (DaoliKernelV2Export.Prod A E)) :
    pair2FromDao (pair2ToDao p) = p :=
  DaoliKernelV2Export.Prod.rec (motive := fun x => pair2FromDao (pair2ToDao x) = x)
    (fun p1 p2 =>
      eqCongr2 (DaoliKernelV2Export.Prod.mk (DaoliKernelV2Export.Prod A E) (DaoliKernelV2Export.Prod A E))
        (prodLeftInv p1) (prodLeftInv p2)) p

def recToDao {A : Type u} {E : Type v}
    (recover : DaoliKernelV2Export.Prod A E → DaoliKernelV2Export.Prod A E → Prop) :
    A × E → A × E → Prop :=
  fun s t => recover (prodFromDao s) (prodFromDao t)

noncomputable def recFromDao {A : Type u} {E : Type v} (recover : A × E → A × E → Prop) :
    DaoliKernelV2Export.Prod A E → DaoliKernelV2Export.Prod A E → Prop :=
  fun s t => recover (prodToDao s) (prodToDao t)

theorem extImprintIff {A : Type u} {E : Type v} (blank : A)
    (recover : DaoliKernelV2Export.Prod A E → DaoliKernelV2Export.Prod A E → Prop)
    (p : DaoliKernelV2Export.Prod E E) :
    DaoliKernelV2Export.es_ExtImprintApart A E blank recover p ↔
      Dao.Core.Structure.EncounterSediment.ExtImprintApart blank (recToDao recover) (prodToDao p) :=
  andIff
    ⟨fun h => DaoliKernelV2Export.Exists.rec (motive := fun _ => ∃ t₁, recToDao recover (blank, (prodToDao p).1) t₁)
       (fun t₁ ht₁ => Exists.intro (prodToDao t₁) (eqSubst (p := fun z => recover _ z) (eqSymm (prodLeftInv t₁)) ht₁)) h,
     fun h => Exists.rec (motive := fun _ => DaoliKernelV2Export.Exists _ _)
       (fun t₁ ht₁ => DaoliKernelV2Export.Exists.intro _ _ (prodFromDao t₁) ht₁) h⟩
    (andIff
      ⟨fun h => DaoliKernelV2Export.Exists.rec (motive := fun _ => ∃ t₂, recToDao recover (blank, (prodToDao p).2) t₂)
         (fun t₂ ht₂ => Exists.intro (prodToDao t₂) (eqSubst (p := fun z => recover _ z) (eqSymm (prodLeftInv t₂)) ht₂)) h,
       fun h => Exists.rec (motive := fun _ => DaoliKernelV2Export.Exists _ _)
         (fun t₂ ht₂ => DaoliKernelV2Export.Exists.intro _ _ (prodFromDao t₂) ht₂) h⟩
      ⟨fun h t₁ t₂ ht₁ ht₂ => (notIff (eqIff _ _)).mp (h (prodFromDao t₁) (prodFromDao t₂) ht₁ ht₂),
       fun h t₁ t₂ ht₁ ht₂ => (notIff (eqIff _ _)).mpr
         (h (prodToDao t₁) (prodToDao t₂)
           (eqSubst (p := fun z => recover _ z) (eqSymm (prodLeftInv t₁)) ht₁)
           (eqSubst (p := fun z => recover _ z) (eqSymm (prodLeftInv t₂)) ht₂))⟩)

theorem extAnchorStepIff {A : Type u} {E : Type v} (blank : A)
    (recover : DaoliKernelV2Export.Prod A E → DaoliKernelV2Export.Prod A E → Prop)
    (p q : DaoliKernelV2Export.Prod E E) :
    DaoliKernelV2Export.es_ExtAnchorStep A E blank recover p q ↔
      Dao.Core.Structure.EncounterSediment.ExtAnchorStep blank (recToDao recover) (prodToDao p) (prodToDao q) :=
  andIff (existsIff fun _ => iffRefl _) (existsIff fun _ => iffRefl _)

theorem extAnchoredIff {A : Type u} {E : Type v} (blank : A)
    (recover : DaoliKernelV2Export.Prod A E → DaoliKernelV2Export.Prod A E → Prop) (e₁ e₂ : E) :
    DaoliKernelV2Export.es_ExternalAnchored A E blank recover e₁ e₂ ↔
      Dao.Core.Structure.EncounterSediment.ExternalAnchored blank (recToDao recover) e₁ e₂ :=
  ⟨fun h =>
    DaoliKernelV2Export.Exists.rec (motive := fun _ => Dao.Core.Structure.EncounterSediment.ExternalAnchored blank (recToDao recover) e₁ e₂)
      (fun (K : DaoliKernelV2Export.Prod E E → Prop) hK =>
        DaoliKernelV2Export.And.rec (motive := fun _ => Dao.Core.Structure.EncounterSediment.ExternalAnchored blank (recToDao recover) e₁ e₂)
          (fun (hPost : ∀ p, K p → DaoliKernelV2Export.And (DaoliKernelV2Export.es_ExtImprintApart A E blank recover p)
                  (∀ q, DaoliKernelV2Export.es_ExtAnchorStep A E blank recover p q → K q))
               (hKe : K (DaoliKernelV2Export.Prod.mk E E e₁ e₂)) =>
            Exists.intro (fun p => K (prodFromDao p))
              (And.intro
                (show Dao.Core.Kernel.Fixpoint.PostFixed _ (fun p => K (prodFromDao p)) from
                  fun p hp =>
                    let hG := (andIff (extImprintIff blank recover (prodFromDao p)) (iffRefl _)).mp (hPost (prodFromDao p) hp)
                    ⟨hG.1, fun q hq => hG.2 (prodFromDao q) ((extAnchorStepIff blank recover (prodFromDao p) (prodFromDao q)).mpr hq)⟩)
                hKe)) hK) h,
   fun h =>
    Exists.rec (motive := fun _ => DaoliKernelV2Export.es_ExternalAnchored A E blank recover e₁ e₂)
      (fun (K : E × E → Prop) hK =>
        And.rec (motive := fun _ => DaoliKernelV2Export.es_ExternalAnchored A E blank recover e₁ e₂)
          (fun (hPost : ∀ p, K p → Dao.Core.Structure.EncounterSediment.ExtImprintApart blank (recToDao recover) p ∧
                  ∀ q, Dao.Core.Structure.EncounterSediment.ExtAnchorStep blank (recToDao recover) p q → K q)
               (hKe : K (e₁, e₂)) =>
            DaoliKernelV2Export.Exists.intro _ _ (fun p => K (prodToDao p))
              (DaoliKernelV2Export.And.intro _ _
                (show DaoliKernelV2Export.es_PostFixed _ _ (fun p => K (prodToDao p)) from
                  fun p hp =>
                    let hG := hPost (prodToDao p) hp
                    DaoliKernelV2Export.And.intro _ _
                      ((extImprintIff blank recover p).mpr hG.1)
                      (fun q hq => hG.2 (prodToDao q) ((extAnchorStepIff blank recover p q).mp hq)))
                hKe)) hK) h⟩

theorem totalResetIff {A : Type u} {E : Type v} (blank : A)
    (recover : DaoliKernelV2Export.Prod A E → DaoliKernelV2Export.Prod A E → Prop)
    (s₁ s₂ : DaoliKernelV2Export.Prod A E) :
    DaoliKernelV2Export.es_TotalResetSediment A E blank recover s₁ s₂ ↔
      Dao.Core.Structure.EncounterSediment.TotalResetSediment blank (recToDao recover) (prodToDao s₁) (prodToDao s₂) :=
  ⟨fun h =>
    DaoliKernelV2Export.Exists.rec (motive := fun _ => Dao.Core.Structure.EncounterSediment.TotalResetSediment blank (recToDao recover) (prodToDao s₁) (prodToDao s₂))
      (fun (K : DaoliKernelV2Export.Prod (DaoliKernelV2Export.Prod A E) (DaoliKernelV2Export.Prod A E) → Prop) hK =>
        DaoliKernelV2Export.And.rec (motive := fun _ => Dao.Core.Structure.EncounterSediment.TotalResetSediment blank (recToDao recover) (prodToDao s₁) (prodToDao s₂))
          (fun (hPost : ∀ p, K p → DaoliKernelV2Export.And
                  (DaoliKernelV2Export.And
                    (DaoliKernelV2Export.Not (DaoliKernelV2Export.Eq A (DaoliKernelV2Export.prod_fst A E (DaoliKernelV2Export.prod_fst _ _ p))
                      (DaoliKernelV2Export.prod_fst A E (DaoliKernelV2Export.prod_snd _ _ p))))
                    (DaoliKernelV2Export.es_ExtImprintApart A E blank recover
                      (DaoliKernelV2Export.Prod.mk E E (DaoliKernelV2Export.prod_snd A E (DaoliKernelV2Export.prod_fst _ _ p))
                        (DaoliKernelV2Export.prod_snd A E (DaoliKernelV2Export.prod_snd _ _ p)))))
                  (∀ q, DaoliKernelV2Export.es_resetSync A E blank recover p q → K q))
               (hKs : K (DaoliKernelV2Export.Prod.mk _ _ s₁ s₂)) =>
            Exists.intro (fun p => K (pair2FromDao p))
              (And.intro
                (show Dao.Core.Kernel.Fixpoint.PostFixed _ (fun p => K (pair2FromDao p)) from
                  fun p hp =>
                    let hG := (andIff (andIff (notIff (eqIff _ _)) (extImprintIff blank recover _)) (iffRefl _)).mp
                      (hPost (pair2FromDao p) hp)
                    ⟨hG.1, fun q hq => hG.2 (pair2FromDao q) (DaoliKernelV2Export.And.intro _ _ hq.1 hq.2)⟩)
                (eqSubst (p := K) (eqSymm (pair2LeftInv (DaoliKernelV2Export.Prod.mk _ _ s₁ s₂))) hKs))) hK) h,
   fun h =>
    Exists.rec (motive := fun _ => DaoliKernelV2Export.es_TotalResetSediment A E blank recover s₁ s₂)
      (fun (K : (A × E) × (A × E) → Prop) hK =>
        And.rec (motive := fun _ => DaoliKernelV2Export.es_TotalResetSediment A E blank recover s₁ s₂)
          (fun (hPost : ∀ p, K p → (p.1.1 ≠ p.2.1 ∧ Dao.Core.Structure.EncounterSediment.ExtImprintApart blank (recToDao recover) (p.1.2, p.2.2)) ∧
                  ∀ q, Dao.Core.Structure.EncounterSediment.resetSync blank (recToDao recover) p q → K q)
               (hKs : K (prodToDao s₁, prodToDao s₂)) =>
            DaoliKernelV2Export.Exists.intro _ _ (fun p => K (pair2ToDao p))
              (DaoliKernelV2Export.And.intro _ _
                (show DaoliKernelV2Export.es_PostFixed _ _ (fun p => K (pair2ToDao p)) from
                  fun p hp =>
                    let hG := hPost (pair2ToDao p) hp
                    DaoliKernelV2Export.And.intro _ _
                      (DaoliKernelV2Export.And.intro _ _ ((notIff (eqIff _ _)).mpr hG.1.1)
                        ((extImprintIff blank recover _).mpr hG.1.2))
                      (fun q hq =>
                        DaoliKernelV2Export.And.rec (motive := fun _ => K (pair2ToDao q))
                          (fun hq1 hq2 => hG.2 (pair2ToDao q)
                            ⟨eqSubst (p := fun z => recover _ z) (eqSymm (prodLeftInv _)) hq1,
                             eqSubst (p := fun z => recover _ z) (eqSymm (prodLeftInv _)) hq2⟩) hq))
                hKs)) hK) h⟩

def dataBridges : List (Lean.Name × Lean.Name × Lean.Name) := [
  (``DaoliKernelV2Export.False, ``False, ``falseIff),
  (``DaoliKernelV2Export.Not, ``Not, ``notIff),
  (``DaoliKernelV2Export.Eq, ``Eq, ``eqIff),
  (``DaoliKernelV2Export.And, ``And, ``andIff),
  (``DaoliKernelV2Export.Exists, ``Exists, ``existsIff),
  (``DaoliKernelV2Export.Prod, ``Prod, ``prodLeftInv),
  (``DaoliKernelV2Export.es_ExternalAnchored, ``Dao.Core.Structure.EncounterSediment.ExternalAnchored, ``extAnchoredIff),
  (``DaoliKernelV2Export.es_TotalResetSediment, ``Dao.Core.Structure.EncounterSediment.TotalResetSediment, ``totalResetIff)]

end TotalResetAnchor

namespace TotalResetAnchorBridge

open WenBridges.General.EncounterSediment.TotalResetAnchor
open WenCone.es_total_reset_recovery_iff_external_anchor

namespace WenEntry

def conclusion {A : Type u} {E : Type v} (blank : A)
    (recover : DaoliKernelV2Export.Prod A E → DaoliKernelV2Export.Prod A E → Prop)
    (a1 a2 : A) (e1 e2 : E) : Prop :=
  DaoliKernelV2Export.And
    (DaoliKernelV2Export.And
      (DaoliKernelV2Export.es_TotalResetSediment A E blank recover
        (DaoliKernelV2Export.Prod.mk A E a1 e1) (DaoliKernelV2Export.Prod.mk A E a2 e2) →
       DaoliKernelV2Export.And (DaoliKernelV2Export.Not (DaoliKernelV2Export.Eq A a1 a2))
         (DaoliKernelV2Export.es_ExternalAnchored A E blank recover e1 e2))
      (DaoliKernelV2Export.And (DaoliKernelV2Export.Not (DaoliKernelV2Export.Eq A a1 a2))
         (DaoliKernelV2Export.es_ExternalAnchored A E blank recover e1 e2) →
       DaoliKernelV2Export.es_TotalResetSediment A E blank recover
        (DaoliKernelV2Export.Prod.mk A E a1 e1) (DaoliKernelV2Export.Prod.mk A E a2 e2)))
    (DaoliKernelV2Export.es_ExternalAnchored A E blank recover e1 e2 →
     DaoliKernelV2Export.Not (DaoliKernelV2Export.Eq E e1 e2))

end WenEntry

def WenStatement.{w1, w2} : Prop :=
  ∀ (A : Type w1) (E : Type w2) (blank : A)
    (recover : DaoliKernelV2Export.Prod A E → DaoliKernelV2Export.Prod A E → Prop)
    (a1 a2 : A) (e1 e2 : E),
    WenEntry.conclusion blank recover a1 a2 e1 e2

theorem wenStatementIsExport : WenStatement.{u, v} :=
  @DaoliKernelV2Export.es_total_reset_recovery_iff_external_anchor

namespace DaoEntry

def conclusion {A : Type u} {E : Type v} (blank : A) (recover : A × E → A × E → Prop)
    (a₁ a₂ : A) (e₁ e₂ : E) : Prop :=
  (Dao.Core.Structure.EncounterSediment.TotalResetSediment blank recover (a₁, e₁) (a₂, e₂) ↔
    a₁ ≠ a₂ ∧ Dao.Core.Structure.EncounterSediment.ExternalAnchored blank recover e₁ e₂) ∧
  (Dao.Core.Structure.EncounterSediment.ExternalAnchored blank recover e₁ e₂ → e₁ ≠ e₂)

end DaoEntry

def DaoStatement.{w1, w2} : Prop :=
  ∀ {A : Type w1} {E : Type w2} (blank : A) (recover : A × E → A × E → Prop)
    (a₁ a₂ : A) (e₁ e₂ : E),
    DaoEntry.conclusion blank recover a₁ a₂ e₁ e₂

theorem daoStatementIsDao : DaoStatement.{u, v} :=
  @Dao.Core.Structure.EncounterSediment.totalResetRecoveryIffExternalAnchor

section Substitutions
set_option linter.unusedVariables false

def sigmaA (A : Type u) (E : Type v) (blank : A)
    (recover : DaoliKernelV2Export.Prod A E → DaoliKernelV2Export.Prod A E → Prop)
    (a1 a2 : A) (e1 e2 : E) : Type u := A
def sigmaE (A : Type u) (E : Type v) (blank : A)
    (recover : DaoliKernelV2Export.Prod A E → DaoliKernelV2Export.Prod A E → Prop)
    (a1 a2 : A) (e1 e2 : E) : Type v := E
def sigmaBlank (A : Type u) (E : Type v) (blank : A)
    (recover : DaoliKernelV2Export.Prod A E → DaoliKernelV2Export.Prod A E → Prop)
    (a1 a2 : A) (e1 e2 : E) : A := blank
def sigmaRecover (A : Type u) (E : Type v) (blank : A)
    (recover : DaoliKernelV2Export.Prod A E → DaoliKernelV2Export.Prod A E → Prop)
    (a1 a2 : A) (e1 e2 : E) : A × E → A × E → Prop := recToDao recover
def sigmaA1 (A : Type u) (E : Type v) (blank : A)
    (recover : DaoliKernelV2Export.Prod A E → DaoliKernelV2Export.Prod A E → Prop)
    (a1 a2 : A) (e1 e2 : E) : A := a1
def sigmaA2 (A : Type u) (E : Type v) (blank : A)
    (recover : DaoliKernelV2Export.Prod A E → DaoliKernelV2Export.Prod A E → Prop)
    (a1 a2 : A) (e1 e2 : E) : A := a2
def sigmaE1 (A : Type u) (E : Type v) (blank : A)
    (recover : DaoliKernelV2Export.Prod A E → DaoliKernelV2Export.Prod A E → Prop)
    (a1 a2 : A) (e1 e2 : E) : E := e1
def sigmaE2 (A : Type u) (E : Type v) (blank : A)
    (recover : DaoliKernelV2Export.Prod A E → DaoliKernelV2Export.Prod A E → Prop)
    (a1 a2 : A) (e1 e2 : E) : E := e2

theorem conclusionGlue (A : Type u) (E : Type v) (blank : A)
    (recover : DaoliKernelV2Export.Prod A E → DaoliKernelV2Export.Prod A E → Prop)
    (a1 a2 : A) (e1 e2 : E)
    (hDao : DaoEntry.conclusion (sigmaBlank A E blank recover a1 a2 e1 e2)
      (sigmaRecover A E blank recover a1 a2 e1 e2)
      (sigmaA1 A E blank recover a1 a2 e1 e2) (sigmaA2 A E blank recover a1 a2 e1 e2)
      (sigmaE1 A E blank recover a1 a2 e1 e2) (sigmaE2 A E blank recover a1 a2 e1 e2)) :
    WenEntry.conclusion blank recover a1 a2 e1 e2 :=
  DaoliKernelV2Export.And.intro _ _
    ((wenIff (totalResetIff blank recover (DaoliKernelV2Export.Prod.mk A E a1 e1) (DaoliKernelV2Export.Prod.mk A E a2 e2))
       (andIff (notIff (eqIff a1 a2)) (extAnchoredIff blank recover e1 e2))).mpr hDao.1)
    (fun h => (notIff (eqIff e1 e2)).mpr (hDao.2 ((extAnchoredIff blank recover e1 e2).mp h)))

end Substitutions

theorem wenFromDao : WenStatement.{u, v} :=
  fun A E blank recover a1 a2 e1 e2 =>
    conclusionGlue A E blank recover a1 a2 e1 e2
      (@Dao.Core.Structure.EncounterSediment.totalResetRecoveryIffExternalAnchor
        (sigmaA A E blank recover a1 a2 e1 e2) (sigmaE A E blank recover a1 a2 e1 e2)
        (sigmaBlank A E blank recover a1 a2 e1 e2) (sigmaRecover A E blank recover a1 a2 e1 e2)
        (sigmaA1 A E blank recover a1 a2 e1 e2) (sigmaA2 A E blank recover a1 a2 e1 e2)
        (sigmaE1 A E blank recover a1 a2 e1 e2) (sigmaE2 A E blank recover a1 a2 e1 e2))

theorem daoFromWen : DaoStatement.{u, v} :=
  fun {A E} blank recover a₁ a₂ e₁ e₂ =>
    let hW := (andIff (iffRefl _) (iffRefl _)).mp
      (DaoliKernelV2Export.es_total_reset_recovery_iff_external_anchor A E blank (recFromDao recover) a₁ a₂ e₁ e₂)
    ⟨(wenIff (totalResetIff blank (recFromDao recover) (DaoliKernelV2Export.Prod.mk A E a₁ e₁) (DaoliKernelV2Export.Prod.mk A E a₂ e₂))
       (andIff (notIff (eqIff a₁ a₂)) (extAnchoredIff blank (recFromDao recover) e₁ e₂))).mp hW.1,
     fun h => (notIff (eqIff e₁ e₂)).mp (hW.2 ((extAnchoredIff blank (recFromDao recover) e₁ e₂).mpr h))⟩

def spec : Guard.Spec where
  id := "es_total_reset_recovery_iff_external_anchor"
  wenZh := "全重置复原充要外锚"
  wenEn := "es_total_reset_recovery_iff_external_anchor"
  wenUnit := "DAO-ENCOUNTER-SEDIMENT-C"
  wenFile := "wen/examples/general/canon/09_encounter_sediment.gwen"
  wenThm := ``DaoliKernelV2Export.es_total_reset_recovery_iff_external_anchor
  daoThm := ``Dao.Core.Structure.EncounterSediment.totalResetRecoveryIffExternalAnchor
  daoFile := "formal/Dao/Core/Structure/EncounterSediment.lean"
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  dataBridges := TotalResetAnchor.dataBridges
  helpers := [``iffRefl, ``eqSymm, ``eqCongr2, ``eqSubst, ``wenIff,
    ``prodToDao, ``prodFromDao, ``pair2ToDao, ``pair2FromDao, ``pair2LeftInv,
    ``recToDao, ``recFromDao, ``extImprintIff, ``extAnchorStepIff]
  wenFromDao := ``wenFromDao
  daoFromWen := ``daoFromWen
  grade := "c"
  relation := "instance"
  specialised := "exact bidirectional EncounterSediment.totalResetRecoveryIffExternalAnchor over A×E / E×E product and BestSound bijections"
  wenSide := [
    { sort := "carrier", index := 0, name := "A" },
    { sort := "carrier", index := 1, name := "E" },
    { sort := "carrier", index := 2, name := "blank" },
    { sort := "carrier", index := 3, name := "recover" },
    { sort := "carrier", index := 4, name := "a1" },
    { sort := "carrier", index := 5, name := "a2" },
    { sort := "carrier", index := 6, name := "e1" },
    { sort := "carrier", index := 7, name := "e2" },
    { sort := "conclusion", index := 8, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "carrier", index := 0, name := "A", glue := ``sigmaA },
    { sort := "carrier", index := 1, name := "E", glue := ``sigmaE },
    { sort := "carrier", index := 2, name := "blank", glue := ``sigmaBlank },
    { sort := "carrier", index := 3, name := "recover", glue := ``sigmaRecover },
    { sort := "carrier", index := 4, name := "a₁", glue := ``sigmaA1 },
    { sort := "carrier", index := 5, name := "a₂", glue := ``sigmaA2 },
    { sort := "carrier", index := 6, name := "e₁", glue := ``sigmaE1 },
    { sort := "carrier", index := 7, name := "e₂", glue := ``sigmaE2 },
    { sort := "conclusion", index := 8, name := "conclusion", entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]

#eval Guard.run spec `WenBridges.General.EncounterSediment.TotalResetAnchorBridge
#print axioms wenFromDao
#print axioms daoFromWen

end TotalResetAnchorBridge

/-! ## 5. `外寄生同构铁墙|es_external_parasite_isomorphism_wall` ↔ `EncounterSediment.externalParasiteIsomorphismWall` -/

namespace ExternalParasiteWall

open WenCone.es_external_parasite_isomorphism_wall

theorem falseIff : DaoliKernelV2Export.False ↔ False :=
  ⟨fun h => DaoliKernelV2Export.False.rec (motive := fun _ => False) h,
   fun h => False.rec (motive := fun _ => DaoliKernelV2Export.False) h⟩

theorem notIff {P Q : Prop} (h : P ↔ Q) : DaoliKernelV2Export.Not P ↔ ¬ Q :=
  ⟨fun np q => falseIff.mp (np (h.mpr q)),
   fun nq p => falseIff.mpr (nq (h.mp p))⟩

theorem eqIff {α : Sort u} (a b : α) : DaoliKernelV2Export.Eq α a b ↔ a = b :=
  ⟨fun h => DaoliKernelV2Export.Eq.rec (motive := fun x _ => a = x) (Eq.refl a) h,
   fun h => Eq.rec (motive := fun x _ => DaoliKernelV2Export.Eq α a x)
     (DaoliKernelV2Export.Eq.refl α a) h⟩

theorem andIff {A B A' B' : Prop} (hA : A ↔ A') (hB : B ↔ B') :
    DaoliKernelV2Export.And A B ↔ A' ∧ B' :=
  ⟨fun h => DaoliKernelV2Export.And.rec (motive := fun _ => A' ∧ B')
     (fun a b => And.intro (hA.mp a) (hB.mp b)) h,
   fun h => And.rec (motive := fun _ => DaoliKernelV2Export.And A B)
     (fun a b => DaoliKernelV2Export.And.intro A B (hA.mpr a) (hB.mpr b)) h⟩

theorem existsIff {α : Sort u} {P Q : α → Prop} (h : ∀ a, P a ↔ Q a) :
    DaoliKernelV2Export.Exists α P ↔ ∃ a, Q a :=
  ⟨fun ex => DaoliKernelV2Export.Exists.rec (motive := fun _ => ∃ a, Q a)
     (fun a pa => Exists.intro a ((h a).mp pa)) ex,
   fun ex => Exists.rec (motive := fun _ => DaoliKernelV2Export.Exists α P)
     (fun a qa => DaoliKernelV2Export.Exists.intro α P a ((h a).mpr qa)) ex⟩

theorem wenIff {A B A' B' : Prop} (hA : A ↔ A') (hB : B ↔ B') :
    DaoliKernelV2Export.And (A → B) (B → A) ↔ (A' ↔ B') :=
  ⟨fun h => DaoliKernelV2Export.And.rec (motive := fun _ => A' ↔ B')
     (fun f g => Iff.intro (fun a' => hB.mp (f (hA.mpr a'))) (fun b' => hA.mp (g (hB.mpr b')))) h,
   fun h => DaoliKernelV2Export.And.intro (A → B) (B → A)
     (fun a => hB.mpr (h.mp (hA.mp a))) (fun b => hA.mpr (h.mpr (hB.mp b)))⟩

noncomputable def prodToDao {α : Type u} {β : Type v} (p : DaoliKernelV2Export.Prod α β) : α × β :=
  (DaoliKernelV2Export.prod_fst α β p, DaoliKernelV2Export.prod_snd α β p)

def prodFromDao {α : Type u} {β : Type v} (p : α × β) : DaoliKernelV2Export.Prod α β :=
  DaoliKernelV2Export.Prod.mk α β p.1 p.2

theorem prodLeftInv {α : Type u} {β : Type v} (p : DaoliKernelV2Export.Prod α β) :
    prodFromDao (prodToDao p) = p :=
  DaoliKernelV2Export.Prod.rec (motive := fun x => prodFromDao (prodToDao x) = x)
    (fun a b => Eq.refl (DaoliKernelV2Export.Prod.mk α β a b)) p

noncomputable def stateToDao {A : Type u} {E : Type v} (s : DaoliKernelV2Export.es_DualState A E) : A × E × E :=
  (DaoliKernelV2Export.prod_fst A (DaoliKernelV2Export.Prod E E) s,
   DaoliKernelV2Export.prod_fst E E (DaoliKernelV2Export.prod_snd A (DaoliKernelV2Export.Prod E E) s),
   DaoliKernelV2Export.prod_snd E E (DaoliKernelV2Export.prod_snd A (DaoliKernelV2Export.Prod E E) s))

def stateFromDao {A : Type u} {E : Type v} (s : A × E × E) : DaoliKernelV2Export.es_DualState A E :=
  DaoliKernelV2Export.Prod.mk A (DaoliKernelV2Export.Prod E E) s.1
    (DaoliKernelV2Export.Prod.mk E E s.2.1 s.2.2)

theorem stateLeftInv {A : Type u} {E : Type v} (s : DaoliKernelV2Export.es_DualState A E) :
    stateFromDao (stateToDao s) = s :=
  DaoliKernelV2Export.Prod.rec (motive := fun x => stateFromDao (stateToDao x) = x)
    (fun a ee =>
      DaoliKernelV2Export.Prod.rec
        (motive := fun ee0 => stateFromDao (stateToDao (DaoliKernelV2Export.Prod.mk A (DaoliKernelV2Export.Prod E E) a ee0)) =
          DaoliKernelV2Export.Prod.mk A (DaoliKernelV2Export.Prod E E) a ee0)
        (fun _ _ => Eq.refl _) ee) s

theorem swapExtInvol {A : Type u} {E : Type v} (s : DaoliKernelV2Export.es_DualState A E) :
    DaoliKernelV2Export.es_swapExt A E (DaoliKernelV2Export.es_swapExt A E s) = s :=
  DaoliKernelV2Export.Prod.rec (motive := fun x => DaoliKernelV2Export.es_swapExt A E (DaoliKernelV2Export.es_swapExt A E x) = x)
    (fun a ee =>
      DaoliKernelV2Export.Prod.rec
        (motive := fun ee0 =>
          DaoliKernelV2Export.es_swapExt A E (DaoliKernelV2Export.es_swapExt A E (DaoliKernelV2Export.Prod.mk A (DaoliKernelV2Export.Prod E E) a ee0)) =
            DaoliKernelV2Export.Prod.mk A (DaoliKernelV2Export.Prod E E) a ee0)
        (fun _ _ => Eq.refl _) ee) s

noncomputable def actToDao {Act : Type w} (a : DaoliKernelV2Export.es_DualAct Act) : Act × Act :=
  (DaoliKernelV2Export.prod_fst Act Act a, DaoliKernelV2Export.prod_snd Act Act a)

def actFromDao {Act : Type w} (a : Act × Act) : DaoliKernelV2Export.es_DualAct Act :=
  DaoliKernelV2Export.Prod.mk Act Act a.1 a.2

theorem actLeftInv {Act : Type w} (a : DaoliKernelV2Export.es_DualAct Act) :
    actFromDao (actToDao a) = a :=
  prodLeftInv a

theorem swapActInvol {Act : Type w} (a : DaoliKernelV2Export.es_DualAct Act) :
    DaoliKernelV2Export.es_swapAct Act (DaoliKernelV2Export.es_swapAct Act a) = a :=
  DaoliKernelV2Export.Prod.rec (motive := fun x => DaoliKernelV2Export.es_swapAct Act (DaoliKernelV2Export.es_swapAct Act x) = x)
    (fun _ _ => Eq.refl _) a

noncomputable def sysToDao {A : Type u} {E : Type v} {Act : Type w}
    (M : DaoliKernelV2Export.es_DualExteriorSys A E Act) :
    Dao.Core.Structure.EncounterSediment.DualExteriorSys A E Act :=
  { stepA := DaoliKernelV2Export.es_des_stepA A E Act M
    stepE₁ := DaoliKernelV2Export.es_des_stepE1 A E Act M
    stepE₂ := DaoliKernelV2Export.es_des_stepE2 A E Act M }

def sysFromDao {A : Type u} {E : Type v} {Act : Type w}
    (M : Dao.Core.Structure.EncounterSediment.DualExteriorSys A E Act) :
    DaoliKernelV2Export.es_DualExteriorSys A E Act :=
  DaoliKernelV2Export.es_DualExteriorSys.mk A E Act M.stepA M.stepE₁ M.stepE₂

theorem symToDao {A : Type u} {E : Type v} {Act : Type w}
    (M : DaoliKernelV2Export.es_DualExteriorSys A E Act) :
    DaoliKernelV2Export.es_SymmetricExterior A E Act M ↔ (sysToDao M).SymmetricExterior :=
  andIff
    ⟨fun h a e1 e2 c1 c2 a' => (wenIff (iffRefl _) (iffRefl _)).mp (h a e1 e2 c1 c2 a'),
     fun h a e1 e2 c1 c2 a' => (wenIff (iffRefl _) (iffRefl _)).mpr (h a e1 e2 c1 c2 a')⟩
    ⟨fun h e a c e' => (wenIff (iffRefl _) (iffRefl _)).mp (h e a c e'),
     fun h e a c e' => (wenIff (iffRefl _) (iffRefl _)).mpr (h e a c e')⟩

theorem procStepIff {A : Type u} {E : Type v} {Act : Type w}
    (M : DaoliKernelV2Export.es_DualExteriorSys A E Act)
    (s : DaoliKernelV2Export.es_DualState A E)
    (act : DaoliKernelV2Export.es_DualAct Act)
    (t : DaoliKernelV2Export.es_DualState A E) :
    DaoliKernelV2Export.es_pstep _ _ (DaoliKernelV2Export.es_toProcess A E Act M) s act t ↔
      (sysToDao M).toProcess.step (stateToDao s) (actToDao act) (stateToDao t) :=
  andIff (iffRefl _) (andIff (iffRefl _) (iffRefl _))

theorem stepRelIff {A : Type u} {E : Type v} {Act : Type w}
    (M : DaoliKernelV2Export.es_DualExteriorSys A E Act)
    (s t : DaoliKernelV2Export.es_DualState A E) :
    DaoliKernelV2Export.es_stepRel _ _ (DaoliKernelV2Export.es_toProcess A E Act M) s t ↔
      Dao.Core.Kernel.Unfolding.stepRel (sysToDao M).toProcess (stateToDao s) (stateToDao t) :=
  ⟨fun h => DaoliKernelV2Export.Exists.rec (motive := fun _ => Dao.Core.Kernel.Unfolding.stepRel (sysToDao M).toProcess (stateToDao s) (stateToDao t))
     (fun a hs => Exists.intro (actToDao a) ((procStepIff M s a t).mp hs)) h,
   fun h => Exists.rec (motive := fun _ => DaoliKernelV2Export.es_stepRel _ _ (DaoliKernelV2Export.es_toProcess A E Act M) s t)
     (fun a hs => DaoliKernelV2Export.Exists.intro _ _ (actFromDao a) ((procStepIff M s (actFromDao a) t).mpr hs)) h⟩

theorem canStepIff {A : Type u} {E : Type v} {Act : Type w}
    (M : DaoliKernelV2Export.es_DualExteriorSys A E Act)
    (s : DaoliKernelV2Export.es_DualState A E) :
    DaoliKernelV2Export.es_CanStep _ _ (DaoliKernelV2Export.es_toProcess A E Act M) s ↔
      Dao.Core.Kernel.JointKernel.CanStep (sysToDao M).toProcess (stateToDao s) :=
  ⟨fun h => DaoliKernelV2Export.Exists.rec (motive := fun _ => Dao.Core.Kernel.JointKernel.CanStep (sysToDao M).toProcess (stateToDao s))
     (fun a ha => DaoliKernelV2Export.Exists.rec (motive := fun _ => Dao.Core.Kernel.JointKernel.CanStep (sysToDao M).toProcess (stateToDao s))
       (fun t hs => Exists.intro (actToDao a) (Exists.intro (stateToDao t) ((procStepIff M s a t).mp hs))) ha) h,
   fun h => Exists.rec (motive := fun _ => DaoliKernelV2Export.es_CanStep _ _ (DaoliKernelV2Export.es_toProcess A E Act M) s)
     (fun a ha => Exists.rec (motive := fun _ => DaoliKernelV2Export.es_CanStep _ _ (DaoliKernelV2Export.es_toProcess A E Act M) s)
       (fun t hs => DaoliKernelV2Export.Exists.intro _ _ (actFromDao a)
         (DaoliKernelV2Export.Exists.intro _ _ (stateFromDao t) ((procStepIff M s (actFromDao a) (stateFromDao t)).mpr hs))) ha) h⟩

theorem canKeepMToDao {A : Type u} {E : Type v} {Act : Type w} {O : Type u}
    (M : DaoliKernelV2Export.es_DualExteriorSys A E Act)
    (win : DaoliKernelV2Export.es_DualState A E → O)
    (guard : DaoliKernelV2Export.es_DualState A E → Prop)
    (s : DaoliKernelV2Export.es_DualState A E) :
    let Tw := DaoliKernelV2Export.es_Triple.mk _ _ O (DaoliKernelV2Export.es_toProcess A E Act M) win guard
    let Td : Dao.Core.Kernel.Unit.Triple (A × E × E) (Act × Act) O :=
      { proc := (sysToDao M).toProcess, window := fun z => win (stateFromDao z), guard := fun z => guard (stateFromDao z) }
    DaoliKernelV2Export.es_CanKeep _ _ O Tw s ↔
      Dao.Core.Kernel.OneOperator.CanKeep Td (stateToDao s) :=
  let Tw := DaoliKernelV2Export.es_Triple.mk _ _ O (DaoliKernelV2Export.es_toProcess A E Act M) win guard
  let Td : Dao.Core.Kernel.Unit.Triple (A × E × E) (Act × Act) O :=
    { proc := (sysToDao M).toProcess, window := fun z => win (stateFromDao z), guard := fun z => guard (stateFromDao z) }
  ⟨fun h =>
    DaoliKernelV2Export.Exists.rec (motive := fun _ => Dao.Core.Kernel.OneOperator.CanKeep Td (stateToDao s))
      (fun (K : DaoliKernelV2Export.es_DualState A E → Prop) hK =>
        DaoliKernelV2Export.And.rec (motive := fun _ => Dao.Core.Kernel.OneOperator.CanKeep Td (stateToDao s))
          (fun (hPost : ∀ r, K r → DaoliKernelV2Export.es_chooseOp _ _ O Tw K r) (hKs : K s) =>
            Exists.intro (fun z => K (stateFromDao z))
              (And.intro
                (show Dao.Core.Kernel.Fixpoint.PostFixed (Dao.Core.Kernel.OneOperator.chooseOp Td) (fun z => K (stateFromDao z)) from
                  fun r hr =>
                    DaoliKernelV2Export.Exists.rec (motive := fun _ => Dao.Core.Kernel.OneOperator.chooseOp Td (fun z => K (stateFromDao z)) r)
                      (fun (act : DaoliKernelV2Export.es_DualAct Act)
                           (ok : ∀ z, DaoliKernelV2Export.Eq O (win (stateFromDao r)) (win z) →
                             DaoliKernelV2Export.And (guard z)
                               (DaoliKernelV2Export.And
                                 (DaoliKernelV2Export.Exists (DaoliKernelV2Export.es_DualState A E) (fun t =>
                                   DaoliKernelV2Export.es_pstep _ _ (DaoliKernelV2Export.es_toProcess A E Act M) z act t))
                                 (∀ t, DaoliKernelV2Export.es_pstep _ _ (DaoliKernelV2Export.es_toProcess A E Act M) z act t → K t))) =>
                        Exists.intro (actToDao act) fun z ez =>
                          let hox := (andIff (iffRefl _) (andIff (iffRefl _) (iffRefl _))).mp
                            (ok (stateFromDao z) ((eqIff _ _).mpr ez))
                          ⟨hox.1,
                           DaoliKernelV2Export.Exists.rec (motive := fun _ => ∃ t, Td.proc.step z (actToDao act) t)
                             (fun t hst => Exists.intro (stateToDao t) ((procStepIff M (stateFromDao z) act t).mp hst)) hox.2.1,
                           fun t hst => hox.2.2 (stateFromDao t)
                             ((procStepIff M (stateFromDao z) act (stateFromDao t)).mpr hst)⟩)
                      (hPost (stateFromDao r) hr))
                (eqSubst (p := K) (eqSymm (stateLeftInv s)) hKs))) hK) h,
   fun h =>
    Exists.rec (motive := fun _ => DaoliKernelV2Export.es_CanKeep _ _ O Tw s)
      (fun (K : A × E × E → Prop) hK =>
        And.rec (motive := fun _ => DaoliKernelV2Export.es_CanKeep _ _ O Tw s)
          (fun (hPost : ∀ r, K r → Dao.Core.Kernel.OneOperator.chooseOp Td K r) (hKs : K (stateToDao s)) =>
            DaoliKernelV2Export.Exists.intro _ _ (fun z => K (stateToDao z))
              (DaoliKernelV2Export.And.intro _ _
                (show DaoliKernelV2Export.es_PostFixed _ (DaoliKernelV2Export.es_chooseOp _ _ O Tw) (fun z => K (stateToDao z)) from
                  fun r hr =>
                    Exists.rec (motive := fun _ => DaoliKernelV2Export.es_chooseOp _ _ O Tw (fun z => K (stateToDao z)) r)
                      (fun act ok =>
                        DaoliKernelV2Export.Exists.intro _ _ (actFromDao act) fun z ez =>
                          let ez' : win (stateFromDao (stateToDao r)) = win (stateFromDao (stateToDao z)) :=
                            eqTrans (eqCongrArg win (stateLeftInv r))
                              (eqTrans ((eqIff _ _).mp ez) (eqSymm (eqCongrArg win (stateLeftInv z))))
                          let hox := ok (stateToDao z) ez'
                          DaoliKernelV2Export.And.intro _ _
                            (eqSubst (p := guard) (stateLeftInv z) hox.1)
                            (DaoliKernelV2Export.And.intro _ _
                              (Exists.rec (motive := fun _ => DaoliKernelV2Export.Exists _ _)
                                (fun t hst => DaoliKernelV2Export.Exists.intro _ _ (stateFromDao t)
                                  ((procStepIff M z (actFromDao act) (stateFromDao t)).mpr hst)) hox.2.1)
                              (fun t hst => hox.2.2 (stateToDao t)
                                ((procStepIff M z (actFromDao act) t).mp hst))))
                      (hPost (stateToDao r) hr))
                hKs)) hK) h⟩

theorem canKeepMFromDao {A : Type u} {E : Type v} {Act : Type w} {O : Type u}
    (M : Dao.Core.Structure.EncounterSediment.DualExteriorSys A E Act)
    (win : A × E × E → O) (guard : A × E × E → Prop) (s : A × E × E) :
    let Td : Dao.Core.Kernel.Unit.Triple (A × E × E) (Act × Act) O :=
      { proc := M.toProcess, window := win, guard := guard }
    let Tw := DaoliKernelV2Export.es_Triple.mk _ _ O (DaoliKernelV2Export.es_toProcess A E Act (sysFromDao M))
      (fun z => win (stateToDao z)) (fun z => guard (stateToDao z))
    DaoliKernelV2Export.es_CanKeep _ _ O Tw (stateFromDao s) ↔
      Dao.Core.Kernel.OneOperator.CanKeep Td s :=
  canKeepMToDao (sysFromDao M) (fun z => win (stateToDao z)) (fun z => guard (stateToDao z)) (stateFromDao s)

noncomputable def pair2StateToDao {A : Type u} {E : Type v}
    (p : DaoliKernelV2Export.Prod (DaoliKernelV2Export.es_DualState A E) (DaoliKernelV2Export.es_DualState A E)) :
    (A × E × E) × (A × E × E) :=
  (stateToDao (DaoliKernelV2Export.prod_fst _ _ p), stateToDao (DaoliKernelV2Export.prod_snd _ _ p))

def pair2StateFromDao {A : Type u} {E : Type v} (p : (A × E × E) × (A × E × E)) :
    DaoliKernelV2Export.Prod (DaoliKernelV2Export.es_DualState A E) (DaoliKernelV2Export.es_DualState A E) :=
  DaoliKernelV2Export.Prod.mk _ _ (stateFromDao p.1) (stateFromDao p.2)

theorem pair2StateLeftInv {A : Type u} {E : Type v}
    (p : DaoliKernelV2Export.Prod (DaoliKernelV2Export.es_DualState A E) (DaoliKernelV2Export.es_DualState A E)) :
    pair2StateFromDao (pair2StateToDao p) = p :=
  DaoliKernelV2Export.Prod.rec (motive := fun x => pair2StateFromDao (pair2StateToDao x) = x)
    (fun p1 p2 =>
      eqCongr2 (DaoliKernelV2Export.Prod.mk _ _) (stateLeftInv p1) (stateLeftInv p2)) p

theorem extImprintMIff {A : Type u} {E : Type v} {Act : Type w}
    (M : DaoliKernelV2Export.es_DualExteriorSys A E Act) (blank : A)
    (p : DaoliKernelV2Export.Prod (DaoliKernelV2Export.Prod E E) (DaoliKernelV2Export.Prod E E)) :
    DaoliKernelV2Export.es_ExtImprintApart A (DaoliKernelV2Export.Prod E E) blank
      (DaoliKernelV2Export.es_stepRel _ _ (DaoliKernelV2Export.es_toProcess A E Act M)) p ↔
    Dao.Core.Structure.EncounterSediment.ExtImprintApart blank
      (Dao.Core.Kernel.Unfolding.stepRel (sysToDao M).toProcess)
      (prodToDao (DaoliKernelV2Export.prod_fst _ _ p), prodToDao (DaoliKernelV2Export.prod_snd _ _ p)) :=
  let s1 := DaoliKernelV2Export.Prod.mk A (DaoliKernelV2Export.Prod E E) blank (DaoliKernelV2Export.prod_fst _ _ p)
  let s2 := DaoliKernelV2Export.Prod.mk A (DaoliKernelV2Export.Prod E E) blank (DaoliKernelV2Export.prod_snd _ _ p)
  andIff
    ⟨fun h => DaoliKernelV2Export.Exists.rec (motive := fun _ => ∃ t₁, Dao.Core.Kernel.Unfolding.stepRel (sysToDao M).toProcess (stateToDao s1) t₁)
       (fun t₁ ht₁ => Exists.intro (stateToDao t₁) ((stepRelIff M s1 t₁).mp ht₁)) h,
     fun h => Exists.rec (motive := fun _ => DaoliKernelV2Export.Exists _ _)
       (fun t₁ ht₁ => DaoliKernelV2Export.Exists.intro _ _ (stateFromDao t₁) ((stepRelIff M s1 (stateFromDao t₁)).mpr ht₁)) h⟩
    (andIff
      ⟨fun h => DaoliKernelV2Export.Exists.rec (motive := fun _ => ∃ t₂, Dao.Core.Kernel.Unfolding.stepRel (sysToDao M).toProcess (stateToDao s2) t₂)
         (fun t₂ ht₂ => Exists.intro (stateToDao t₂) ((stepRelIff M s2 t₂).mp ht₂)) h,
       fun h => Exists.rec (motive := fun _ => DaoliKernelV2Export.Exists _ _)
         (fun t₂ ht₂ => DaoliKernelV2Export.Exists.intro _ _ (stateFromDao t₂) ((stepRelIff M s2 (stateFromDao t₂)).mpr ht₂)) h⟩
      ⟨fun h t₁ t₂ ht₁ ht₂ => (notIff (eqIff _ _)).mp
         (h (stateFromDao t₁) (stateFromDao t₂)
           ((stepRelIff M s1 (stateFromDao t₁)).mpr ht₁) ((stepRelIff M s2 (stateFromDao t₂)).mpr ht₂)),
       fun h t₁ t₂ ht₁ ht₂ => (notIff (eqIff _ _)).mpr
         (h (stateToDao t₁) (stateToDao t₂) ((stepRelIff M s1 t₁).mp ht₁) ((stepRelIff M s2 t₂).mp ht₂))⟩)

theorem totalResetMIff {A : Type u} {E : Type v} {Act : Type w}
    (M : DaoliKernelV2Export.es_DualExteriorSys A E Act) (blank : A)
    (s₁ s₂ : DaoliKernelV2Export.es_DualState A E) :
    DaoliKernelV2Export.es_TotalResetSediment A (DaoliKernelV2Export.Prod E E) blank
      (DaoliKernelV2Export.es_stepRel _ _ (DaoliKernelV2Export.es_toProcess A E Act M)) s₁ s₂ ↔
    Dao.Core.Structure.EncounterSediment.TotalResetSediment blank
      (Dao.Core.Kernel.Unfolding.stepRel (sysToDao M).toProcess) (stateToDao s₁) (stateToDao s₂) :=
  ⟨fun h =>
    DaoliKernelV2Export.Exists.rec (motive := fun _ => Dao.Core.Structure.EncounterSediment.TotalResetSediment blank _ (stateToDao s₁) (stateToDao s₂))
      (fun (K : DaoliKernelV2Export.Prod (DaoliKernelV2Export.es_DualState A E) (DaoliKernelV2Export.es_DualState A E) → Prop) hK =>
        DaoliKernelV2Export.And.rec (motive := fun _ => Dao.Core.Structure.EncounterSediment.TotalResetSediment blank _ (stateToDao s₁) (stateToDao s₂))
          (fun (hPost : ∀ p, K p → DaoliKernelV2Export.And
                  (DaoliKernelV2Export.And
                    (DaoliKernelV2Export.Not (DaoliKernelV2Export.Eq A
                      (DaoliKernelV2Export.prod_fst A (DaoliKernelV2Export.Prod E E) (DaoliKernelV2Export.prod_fst _ _ p))
                      (DaoliKernelV2Export.prod_fst A (DaoliKernelV2Export.Prod E E) (DaoliKernelV2Export.prod_snd _ _ p))))
                    (DaoliKernelV2Export.es_ExtImprintApart A (DaoliKernelV2Export.Prod E E) blank
                      (DaoliKernelV2Export.es_stepRel _ _ (DaoliKernelV2Export.es_toProcess A E Act M))
                      (DaoliKernelV2Export.Prod.mk _ _
                        (DaoliKernelV2Export.prod_snd A (DaoliKernelV2Export.Prod E E) (DaoliKernelV2Export.prod_fst _ _ p))
                        (DaoliKernelV2Export.prod_snd A (DaoliKernelV2Export.Prod E E) (DaoliKernelV2Export.prod_snd _ _ p)))))
                  (∀ q, DaoliKernelV2Export.es_resetSync A (DaoliKernelV2Export.Prod E E) blank
                    (DaoliKernelV2Export.es_stepRel _ _ (DaoliKernelV2Export.es_toProcess A E Act M)) p q → K q))
               (hKs : K (DaoliKernelV2Export.Prod.mk _ _ s₁ s₂)) =>
            Exists.intro (fun p => K (pair2StateFromDao p))
              (And.intro
                (show Dao.Core.Kernel.Fixpoint.PostFixed _ (fun p => K (pair2StateFromDao p)) from
                  fun p hp =>
                    let hG := (andIff (andIff (notIff (eqIff _ _)) (extImprintMIff M blank _)) (iffRefl _)).mp
                      (hPost (pair2StateFromDao p) hp)
                    ⟨hG.1, fun q hq => hG.2 (pair2StateFromDao q)
                      (DaoliKernelV2Export.And.intro _ _
                        ((stepRelIff M (DaoliKernelV2Export.es_wipeAgent A (DaoliKernelV2Export.Prod E E) blank (stateFromDao p.1)) (stateFromDao q.1)).mpr hq.1)
                        ((stepRelIff M (DaoliKernelV2Export.es_wipeAgent A (DaoliKernelV2Export.Prod E E) blank (stateFromDao p.2)) (stateFromDao q.2)).mpr hq.2))⟩)
                (eqSubst (p := K) (eqSymm (pair2StateLeftInv (DaoliKernelV2Export.Prod.mk _ _ s₁ s₂))) hKs))) hK) h,
   fun h =>
    Exists.rec (motive := fun _ => DaoliKernelV2Export.es_TotalResetSediment A (DaoliKernelV2Export.Prod E E) blank _ s₁ s₂)
      (fun (K : (A × E × E) × (A × E × E) → Prop) hK =>
        And.rec (motive := fun _ => DaoliKernelV2Export.es_TotalResetSediment A (DaoliKernelV2Export.Prod E E) blank _ s₁ s₂)
          (fun (hPost : ∀ p, K p → (p.1.1 ≠ p.2.1 ∧
                    Dao.Core.Structure.EncounterSediment.ExtImprintApart blank
                      (Dao.Core.Kernel.Unfolding.stepRel (sysToDao M).toProcess) (p.1.2, p.2.2)) ∧
                  ∀ q, Dao.Core.Structure.EncounterSediment.resetSync blank
                    (Dao.Core.Kernel.Unfolding.stepRel (sysToDao M).toProcess) p q → K q)
               (hKs : K (stateToDao s₁, stateToDao s₂)) =>
            DaoliKernelV2Export.Exists.intro _ _ (fun p => K (pair2StateToDao p))
              (DaoliKernelV2Export.And.intro _ _
                (show DaoliKernelV2Export.es_PostFixed _ _ (fun p => K (pair2StateToDao p)) from
                  fun p hp =>
                    let hG := hPost (pair2StateToDao p) hp
                    DaoliKernelV2Export.And.intro _ _
                      (DaoliKernelV2Export.And.intro _ _ ((notIff (eqIff _ _)).mpr hG.1.1)
                        ((extImprintMIff M blank _).mpr hG.1.2))
                      (fun q hq =>
                        DaoliKernelV2Export.And.rec (motive := fun _ => K (pair2StateToDao q))
                          (fun hq1 hq2 => hG.2 (pair2StateToDao q)
                            ⟨(stepRelIff M (DaoliKernelV2Export.es_wipeAgent A (DaoliKernelV2Export.Prod E E) blank (DaoliKernelV2Export.prod_fst _ _ p))
                                (DaoliKernelV2Export.prod_fst _ _ q)).mp hq1,
                             (stepRelIff M (DaoliKernelV2Export.es_wipeAgent A (DaoliKernelV2Export.Prod E E) blank (DaoliKernelV2Export.prod_snd _ _ p))
                                (DaoliKernelV2Export.prod_snd _ _ q)).mp hq2⟩) hq))
                hKs)) hK) h⟩

theorem gfpFromDaoIff {A : Type u} {E : Type v}
    (F : (A × E × E → Prop) → (A × E × E → Prop)) (s : A × E × E) :
    DaoliKernelV2Export.es_Gfp (DaoliKernelV2Export.es_DualState A E)
      (fun P z => F (fun y => P (stateFromDao y)) (stateToDao z)) (stateFromDao s) ↔
    Dao.Core.Kernel.Fixpoint.Gfp F s :=
  ⟨fun h =>
    DaoliKernelV2Export.Exists.rec (motive := fun _ => Dao.Core.Kernel.Fixpoint.Gfp F s)
      (fun (K : DaoliKernelV2Export.es_DualState A E → Prop) hK =>
        DaoliKernelV2Export.And.rec (motive := fun _ => Dao.Core.Kernel.Fixpoint.Gfp F s)
          (fun (hPost : ∀ z, K z → F (fun y => K (stateFromDao y)) (stateToDao z)) (hKs : K (stateFromDao s)) =>
            Exists.intro (fun y => K (stateFromDao y))
              (And.intro
                (show Dao.Core.Kernel.Fixpoint.PostFixed F (fun y => K (stateFromDao y)) from
                  fun y hy => hPost (stateFromDao y) hy)
                hKs)) hK) h,
   fun h =>
    Exists.rec (motive := fun _ => DaoliKernelV2Export.es_Gfp _ _ (stateFromDao s))
      (fun (K : A × E × E → Prop) hK =>
        And.rec (motive := fun _ => DaoliKernelV2Export.es_Gfp _ _ (stateFromDao s))
          (fun (hPost : ∀ y, K y → F K y) (hKs : K s) =>
            DaoliKernelV2Export.Exists.intro _ _ (fun z => K (stateToDao z))
              (DaoliKernelV2Export.And.intro _ _
                (show DaoliKernelV2Export.es_PostFixed _ _ (fun z => K (stateToDao z)) from
                  fun z hz => hPost (stateToDao z) hz)
                hKs)) hK) h⟩

theorem lfpFromDaoIff {A : Type u} {E : Type v}
    (F : (A × E × E → Prop) → (A × E × E → Prop)) (s : A × E × E) :
    DaoliKernelV2Export.es_Lfp (DaoliKernelV2Export.es_DualState A E)
      (fun P z => F (fun y => P (stateFromDao y)) (stateToDao z)) (stateFromDao s) ↔
    Dao.Core.Kernel.Fixpoint.Lfp F s :=
  ⟨fun h K hPre => h (fun z => K (stateToDao z)) (fun z hf => hPre (stateToDao z) hf),
   fun h K hPre => h (fun y => K (stateFromDao y)) (fun y hf => hPre (stateFromDao y) hf)⟩

def dataBridges : List (Lean.Name × Lean.Name × Lean.Name) := [
  (``DaoliKernelV2Export.False, ``False, ``falseIff),
  (``DaoliKernelV2Export.Not, ``Not, ``notIff),
  (``DaoliKernelV2Export.Eq, ``Eq, ``eqIff),
  (``DaoliKernelV2Export.And, ``And, ``andIff),
  (``DaoliKernelV2Export.Exists, ``Exists, ``existsIff),
  (``DaoliKernelV2Export.Prod, ``Prod, ``prodLeftInv),
  (``DaoliKernelV2Export.es_DualExteriorSys, ``Dao.Core.Structure.EncounterSediment.DualExteriorSys, ``symToDao),
  (``DaoliKernelV2Export.es_CanStep, ``Dao.Core.Kernel.JointKernel.CanStep, ``canStepIff),
  (``DaoliKernelV2Export.es_TotalResetSediment, ``Dao.Core.Structure.EncounterSediment.TotalResetSediment, ``totalResetMIff)]

end ExternalParasiteWall

namespace ExternalParasiteWallBridge

open WenBridges.General.EncounterSediment.ExternalParasiteWall
open WenCone.es_external_parasite_isomorphism_wall

namespace WenEntry

def hSym {A : Type u} {E : Type v} {Act : Type w}
    (M : DaoliKernelV2Export.es_DualExteriorSys A E Act) : Prop :=
  DaoliKernelV2Export.es_SymmetricExterior A E Act M

def conclusion {A : Type u} {E : Type v} {Act : Type w}
    (M : DaoliKernelV2Export.es_DualExteriorSys.{u, v, w} A E Act) (blank : A) : Prop :=
  DaoliKernelV2Export.And
    (∀ (s : DaoliKernelV2Export.es_DualState.{u, v} A E) (act : DaoliKernelV2Export.es_DualAct.{w} Act)
       (t : DaoliKernelV2Export.es_DualState.{u, v} A E),
      DaoliKernelV2Export.And
        (@DaoliKernelV2Export.es_pstep.{max u v, w} (DaoliKernelV2Export.es_DualState.{u, v} A E) (DaoliKernelV2Export.es_DualAct.{w} Act)
          (DaoliKernelV2Export.es_toProcess.{u, v, w} A E Act M)
          (DaoliKernelV2Export.es_swapExt.{u, v} A E s) (DaoliKernelV2Export.es_swapAct.{w} Act act) (DaoliKernelV2Export.es_swapExt.{u, v} A E t) →
         @DaoliKernelV2Export.es_pstep.{max u v, w} (DaoliKernelV2Export.es_DualState.{u, v} A E) (DaoliKernelV2Export.es_DualAct.{w} Act)
          (DaoliKernelV2Export.es_toProcess.{u, v, w} A E Act M) s act t)
        (@DaoliKernelV2Export.es_pstep.{max u v, w} (DaoliKernelV2Export.es_DualState.{u, v} A E) (DaoliKernelV2Export.es_DualAct.{w} Act)
          (DaoliKernelV2Export.es_toProcess.{u, v, w} A E Act M) s act t →
         @DaoliKernelV2Export.es_pstep.{max u v, w} (DaoliKernelV2Export.es_DualState.{u, v} A E) (DaoliKernelV2Export.es_DualAct.{w} Act)
          (DaoliKernelV2Export.es_toProcess.{u, v, w} A E Act M)
          (DaoliKernelV2Export.es_swapExt.{u, v} A E s) (DaoliKernelV2Export.es_swapAct.{w} Act act) (DaoliKernelV2Export.es_swapExt.{u, v} A E t)))
    (DaoliKernelV2Export.And
      (∀ (s : DaoliKernelV2Export.es_DualState.{u, v} A E),
        DaoliKernelV2Export.And
          (@DaoliKernelV2Export.es_CanStep.{max u v, w} (DaoliKernelV2Export.es_DualState.{u, v} A E) (DaoliKernelV2Export.es_DualAct.{w} Act)
            (DaoliKernelV2Export.es_toProcess.{u, v, w} A E Act M) (DaoliKernelV2Export.es_swapExt.{u, v} A E s) →
           @DaoliKernelV2Export.es_CanStep.{max u v, w} (DaoliKernelV2Export.es_DualState.{u, v} A E) (DaoliKernelV2Export.es_DualAct.{w} Act)
            (DaoliKernelV2Export.es_toProcess.{u, v, w} A E Act M) s)
          (@DaoliKernelV2Export.es_CanStep.{max u v, w} (DaoliKernelV2Export.es_DualState.{u, v} A E) (DaoliKernelV2Export.es_DualAct.{w} Act)
            (DaoliKernelV2Export.es_toProcess.{u, v, w} A E Act M) s →
           @DaoliKernelV2Export.es_CanStep.{max u v, w} (DaoliKernelV2Export.es_DualState.{u, v} A E) (DaoliKernelV2Export.es_DualAct.{w} Act)
            (DaoliKernelV2Export.es_toProcess.{u, v, w} A E Act M) (DaoliKernelV2Export.es_swapExt.{u, v} A E s)))
      (DaoliKernelV2Export.And
        (∀ (O : Type u) (T : @DaoliKernelV2Export.es_Triple.{max u v, w, u} (DaoliKernelV2Export.es_DualState.{u, v} A E) (DaoliKernelV2Export.es_DualAct.{w} Act) O),
          @DaoliKernelV2Export.Eq.{(max (max u v) w) + 1}
            (@DaoliKernelV2Export.es_Process.{max u v, w} (DaoliKernelV2Export.es_DualState.{u, v} A E) (DaoliKernelV2Export.es_DualAct.{w} Act))
            (@DaoliKernelV2Export.es_triple_proc.{max u v, w, u} (DaoliKernelV2Export.es_DualState.{u, v} A E) (DaoliKernelV2Export.es_DualAct.{w} Act) O T)
            (DaoliKernelV2Export.es_toProcess.{u, v, w} A E Act M) →
          (∀ (s : DaoliKernelV2Export.es_DualState.{u, v} A E),
            DaoliKernelV2Export.And
              (@DaoliKernelV2Export.es_triple_guard.{max u v, w, u} (DaoliKernelV2Export.es_DualState.{u, v} A E) (DaoliKernelV2Export.es_DualAct.{w} Act) O T (DaoliKernelV2Export.es_swapExt.{u, v} A E s) →
               @DaoliKernelV2Export.es_triple_guard.{max u v, w, u} (DaoliKernelV2Export.es_DualState.{u, v} A E) (DaoliKernelV2Export.es_DualAct.{w} Act) O T s)
              (@DaoliKernelV2Export.es_triple_guard.{max u v, w, u} (DaoliKernelV2Export.es_DualState.{u, v} A E) (DaoliKernelV2Export.es_DualAct.{w} Act) O T s →
               @DaoliKernelV2Export.es_triple_guard.{max u v, w, u} (DaoliKernelV2Export.es_DualState.{u, v} A E) (DaoliKernelV2Export.es_DualAct.{w} Act) O T (DaoliKernelV2Export.es_swapExt.{u, v} A E s))) →
          (∀ (s r : DaoliKernelV2Export.es_DualState.{u, v} A E),
            DaoliKernelV2Export.And
              (@DaoliKernelV2Export.Eq.{u + 1} O
                (@DaoliKernelV2Export.es_triple_window.{max u v, w, u} (DaoliKernelV2Export.es_DualState.{u, v} A E) (DaoliKernelV2Export.es_DualAct.{w} Act) O T (DaoliKernelV2Export.es_swapExt.{u, v} A E s))
                (@DaoliKernelV2Export.es_triple_window.{max u v, w, u} (DaoliKernelV2Export.es_DualState.{u, v} A E) (DaoliKernelV2Export.es_DualAct.{w} Act) O T (DaoliKernelV2Export.es_swapExt.{u, v} A E r)) →
               @DaoliKernelV2Export.Eq.{u + 1} O
                (@DaoliKernelV2Export.es_triple_window.{max u v, w, u} (DaoliKernelV2Export.es_DualState.{u, v} A E) (DaoliKernelV2Export.es_DualAct.{w} Act) O T s)
                (@DaoliKernelV2Export.es_triple_window.{max u v, w, u} (DaoliKernelV2Export.es_DualState.{u, v} A E) (DaoliKernelV2Export.es_DualAct.{w} Act) O T r))
              (@DaoliKernelV2Export.Eq.{u + 1} O
                (@DaoliKernelV2Export.es_triple_window.{max u v, w, u} (DaoliKernelV2Export.es_DualState.{u, v} A E) (DaoliKernelV2Export.es_DualAct.{w} Act) O T s)
                (@DaoliKernelV2Export.es_triple_window.{max u v, w, u} (DaoliKernelV2Export.es_DualState.{u, v} A E) (DaoliKernelV2Export.es_DualAct.{w} Act) O T r) →
               @DaoliKernelV2Export.Eq.{u + 1} O
                (@DaoliKernelV2Export.es_triple_window.{max u v, w, u} (DaoliKernelV2Export.es_DualState.{u, v} A E) (DaoliKernelV2Export.es_DualAct.{w} Act) O T (DaoliKernelV2Export.es_swapExt.{u, v} A E s))
                (@DaoliKernelV2Export.es_triple_window.{max u v, w, u} (DaoliKernelV2Export.es_DualState.{u, v} A E) (DaoliKernelV2Export.es_DualAct.{w} Act) O T (DaoliKernelV2Export.es_swapExt.{u, v} A E r)))) →
          ∀ (s : DaoliKernelV2Export.es_DualState.{u, v} A E),
            DaoliKernelV2Export.And
              (@DaoliKernelV2Export.es_CanKeep.{max u v, w, u} (DaoliKernelV2Export.es_DualState.{u, v} A E) (DaoliKernelV2Export.es_DualAct.{w} Act) O T (DaoliKernelV2Export.es_swapExt.{u, v} A E s) →
               @DaoliKernelV2Export.es_CanKeep.{max u v, w, u} (DaoliKernelV2Export.es_DualState.{u, v} A E) (DaoliKernelV2Export.es_DualAct.{w} Act) O T s)
              (@DaoliKernelV2Export.es_CanKeep.{max u v, w, u} (DaoliKernelV2Export.es_DualState.{u, v} A E) (DaoliKernelV2Export.es_DualAct.{w} Act) O T s →
               @DaoliKernelV2Export.es_CanKeep.{max u v, w, u} (DaoliKernelV2Export.es_DualState.{u, v} A E) (DaoliKernelV2Export.es_DualAct.{w} Act) O T (DaoliKernelV2Export.es_swapExt.{u, v} A E s)))
        (DaoliKernelV2Export.And
          (∀ (s : DaoliKernelV2Export.es_DualState.{u, v} A E),
            @DaoliKernelV2Export.Eq.{(max u v) + 1} (@DaoliKernelV2Export.Prod.{u, v} A (@DaoliKernelV2Export.Prod.{v, v} E E))
              (@DaoliKernelV2Export.es_wipeAgent.{u, v} A (@DaoliKernelV2Export.Prod.{v, v} E E) blank (DaoliKernelV2Export.es_swapExt.{u, v} A E s))
              (DaoliKernelV2Export.es_swapExt.{u, v} A E (@DaoliKernelV2Export.es_wipeAgent.{u, v} A (@DaoliKernelV2Export.Prod.{v, v} E E) blank s)))
          (DaoliKernelV2Export.And
            (∀ (s1 s2 : DaoliKernelV2Export.es_DualState.{u, v} A E),
              DaoliKernelV2Export.And
                (@DaoliKernelV2Export.es_TotalResetSediment.{u, v} A (@DaoliKernelV2Export.Prod.{v, v} E E) blank
                  (@DaoliKernelV2Export.es_stepRel.{max u v, w} (DaoliKernelV2Export.es_DualState.{u, v} A E) (DaoliKernelV2Export.es_DualAct.{w} Act) (DaoliKernelV2Export.es_toProcess.{u, v, w} A E Act M))
                  (DaoliKernelV2Export.es_swapExt.{u, v} A E s1) (DaoliKernelV2Export.es_swapExt.{u, v} A E s2) →
                 @DaoliKernelV2Export.es_TotalResetSediment.{u, v} A (@DaoliKernelV2Export.Prod.{v, v} E E) blank
                  (@DaoliKernelV2Export.es_stepRel.{max u v, w} (DaoliKernelV2Export.es_DualState.{u, v} A E) (DaoliKernelV2Export.es_DualAct.{w} Act) (DaoliKernelV2Export.es_toProcess.{u, v, w} A E Act M)) s1 s2)
                (@DaoliKernelV2Export.es_TotalResetSediment.{u, v} A (@DaoliKernelV2Export.Prod.{v, v} E E) blank
                  (@DaoliKernelV2Export.es_stepRel.{max u v, w} (DaoliKernelV2Export.es_DualState.{u, v} A E) (DaoliKernelV2Export.es_DualAct.{w} Act) (DaoliKernelV2Export.es_toProcess.{u, v, w} A E Act M)) s1 s2 →
                 @DaoliKernelV2Export.es_TotalResetSediment.{u, v} A (@DaoliKernelV2Export.Prod.{v, v} E E) blank
                  (@DaoliKernelV2Export.es_stepRel.{max u v, w} (DaoliKernelV2Export.es_DualState.{u, v} A E) (DaoliKernelV2Export.es_DualAct.{w} Act) (DaoliKernelV2Export.es_toProcess.{u, v, w} A E Act M))
                  (DaoliKernelV2Export.es_swapExt.{u, v} A E s1) (DaoliKernelV2Export.es_swapExt.{u, v} A E s2)))
            (DaoliKernelV2Export.And
              (∀ (F : (DaoliKernelV2Export.es_DualState.{u, v} A E → Prop) → (DaoliKernelV2Export.es_DualState.{u, v} A E → Prop)),
                (∀ (P : DaoliKernelV2Export.es_DualState.{u, v} A E → Prop) (s : DaoliKernelV2Export.es_DualState.{u, v} A E),
                  DaoliKernelV2Export.And
                    (F (fun z => P (DaoliKernelV2Export.es_swapExt.{u, v} A E z)) (DaoliKernelV2Export.es_swapExt.{u, v} A E s) → F P s)
                    (F P s → F (fun z => P (DaoliKernelV2Export.es_swapExt.{u, v} A E z)) (DaoliKernelV2Export.es_swapExt.{u, v} A E s))) →
                DaoliKernelV2Export.And
                  (∀ (s : DaoliKernelV2Export.es_DualState.{u, v} A E),
                    DaoliKernelV2Export.And
                      (@DaoliKernelV2Export.es_Gfp.{max u v} (DaoliKernelV2Export.es_DualState.{u, v} A E) F (DaoliKernelV2Export.es_swapExt.{u, v} A E s) →
                       @DaoliKernelV2Export.es_Gfp.{max u v} (DaoliKernelV2Export.es_DualState.{u, v} A E) F s)
                      (@DaoliKernelV2Export.es_Gfp.{max u v} (DaoliKernelV2Export.es_DualState.{u, v} A E) F s →
                       @DaoliKernelV2Export.es_Gfp.{max u v} (DaoliKernelV2Export.es_DualState.{u, v} A E) F (DaoliKernelV2Export.es_swapExt.{u, v} A E s)))
                  (∀ (s : DaoliKernelV2Export.es_DualState.{u, v} A E),
                    DaoliKernelV2Export.And
                      (@DaoliKernelV2Export.es_Lfp.{max u v} (DaoliKernelV2Export.es_DualState.{u, v} A E) F (DaoliKernelV2Export.es_swapExt.{u, v} A E s) →
                       @DaoliKernelV2Export.es_Lfp.{max u v} (DaoliKernelV2Export.es_DualState.{u, v} A E) F s)
                      (@DaoliKernelV2Export.es_Lfp.{max u v} (DaoliKernelV2Export.es_DualState.{u, v} A E) F s →
                       @DaoliKernelV2Export.es_Lfp.{max u v} (DaoliKernelV2Export.es_DualState.{u, v} A E) F (DaoliKernelV2Export.es_swapExt.{u, v} A E s))))
              (∀ (Sed : (DaoliKernelV2Export.es_DualState.{u, v} A E → DaoliKernelV2Export.es_DualState.{u, v} A E → Prop) → Prop),
                (∀ (phi : @DaoliKernelV2Export.es_ProcessAuto.{max u v, w} (DaoliKernelV2Export.es_DualState.{u, v} A E) (DaoliKernelV2Export.es_DualAct.{w} Act) (DaoliKernelV2Export.es_toProcess.{u, v, w} A E Act M))
                   (D : DaoliKernelV2Export.es_DualState.{u, v} A E → DaoliKernelV2Export.es_DualState.{u, v} A E → Prop),
                  DaoliKernelV2Export.And
                    (Sed (fun s s2 => D (@DaoliKernelV2Export.es_pa_fwd.{max u v, w} (DaoliKernelV2Export.es_DualState.{u, v} A E) (DaoliKernelV2Export.es_DualAct.{w} Act) (DaoliKernelV2Export.es_toProcess.{u, v, w} A E Act M) phi s)
                                        (@DaoliKernelV2Export.es_pa_fwd.{max u v, w} (DaoliKernelV2Export.es_DualState.{u, v} A E) (DaoliKernelV2Export.es_DualAct.{w} Act) (DaoliKernelV2Export.es_toProcess.{u, v, w} A E Act M) phi s2)) → Sed D)
                    (Sed D → Sed (fun s s2 => D (@DaoliKernelV2Export.es_pa_fwd.{max u v, w} (DaoliKernelV2Export.es_DualState.{u, v} A E) (DaoliKernelV2Export.es_DualAct.{w} Act) (DaoliKernelV2Export.es_toProcess.{u, v, w} A E Act M) phi s)
                                                (@DaoliKernelV2Export.es_pa_fwd.{max u v, w} (DaoliKernelV2Export.es_DualState.{u, v} A E) (DaoliKernelV2Export.es_DualAct.{w} Act) (DaoliKernelV2Export.es_toProcess.{u, v, w} A E Act M) phi s2)))) →
                DaoliKernelV2Export.And
                  (Sed (DaoliKernelV2Export.es_extDist1.{u, v} A E) → Sed (DaoliKernelV2Export.es_extDist2.{u, v} A E))
                  (Sed (DaoliKernelV2Export.es_extDist2.{u, v} A E) → Sed (DaoliKernelV2Export.es_extDist1.{u, v} A E))))))))

end WenEntry

set_option linter.unusedVariables false in
def WenStatement.{w1, w2, w3} : Prop :=
  ∀ (A : Type w1) (E : Type w2) (Act : Type w3)
    (M : DaoliKernelV2Export.es_DualExteriorSys A E Act)
    (hSym : WenEntry.hSym M)
    (blank : A),
      WenEntry.conclusion M blank

theorem wenStatementIsExport : WenStatement.{u, v, w} :=
  @DaoliKernelV2Export.es_external_parasite_isomorphism_wall

namespace DaoEntry

def hSym {A : Type u} {E : Type v} {Act : Type w}
    (M : Dao.Core.Structure.EncounterSediment.DualExteriorSys A E Act) : Prop :=
  M.SymmetricExterior

def conclusion {A : Type u} {E : Type v} {Act : Type w}
    (M : Dao.Core.Structure.EncounterSediment.DualExteriorSys A E Act) (blank : A) : Prop :=
  (∀ s act t, M.toProcess.step (Dao.Core.Structure.EncounterSediment.swapExt s)
    (Dao.Core.Structure.EncounterSediment.swapAct act)
    (Dao.Core.Structure.EncounterSediment.swapExt t) ↔ M.toProcess.step s act t) ∧
  (∀ s, Dao.Core.Kernel.JointKernel.CanStep M.toProcess (Dao.Core.Structure.EncounterSediment.swapExt s) ↔
    Dao.Core.Kernel.JointKernel.CanStep M.toProcess s) ∧
  (∀ {O : Type u} (T : Dao.Core.Kernel.Unit.Triple (A × E × E) (Act × Act) O), T.proc = M.toProcess →
    (∀ s, T.guard (Dao.Core.Structure.EncounterSediment.swapExt s) ↔ T.guard s) →
    (∀ s r, T.window (Dao.Core.Structure.EncounterSediment.swapExt s) =
      T.window (Dao.Core.Structure.EncounterSediment.swapExt r) ↔ T.window s = T.window r) →
    ∀ s, Dao.Core.Kernel.OneOperator.CanKeep T (Dao.Core.Structure.EncounterSediment.swapExt s) ↔
      Dao.Core.Kernel.OneOperator.CanKeep T s) ∧
  (∀ s : A × E × E, Dao.Core.Structure.EncounterSediment.wipeAgent blank (Dao.Core.Structure.EncounterSediment.swapExt s) =
    Dao.Core.Structure.EncounterSediment.swapExt (Dao.Core.Structure.EncounterSediment.wipeAgent blank s)) ∧
  (∀ s₁ s₂, Dao.Core.Structure.EncounterSediment.TotalResetSediment blank (Dao.Core.Kernel.Unfolding.stepRel M.toProcess)
      (Dao.Core.Structure.EncounterSediment.swapExt s₁) (Dao.Core.Structure.EncounterSediment.swapExt s₂) ↔
    Dao.Core.Structure.EncounterSediment.TotalResetSediment blank (Dao.Core.Kernel.Unfolding.stepRel M.toProcess) s₁ s₂) ∧
  (∀ (F : ((A × E × E) → Prop) → ((A × E × E) → Prop)),
    (∀ P s, F (fun z => P (Dao.Core.Structure.EncounterSediment.swapExt z)) (Dao.Core.Structure.EncounterSediment.swapExt s) ↔ F P s) →
    (∀ s, Dao.Core.Kernel.Fixpoint.Gfp F (Dao.Core.Structure.EncounterSediment.swapExt s) ↔ Dao.Core.Kernel.Fixpoint.Gfp F s) ∧
    (∀ s, Dao.Core.Kernel.Fixpoint.Lfp F (Dao.Core.Structure.EncounterSediment.swapExt s) ↔ Dao.Core.Kernel.Fixpoint.Lfp F s)) ∧
  (∀ (Sed : ((A × E × E) → (A × E × E) → Prop) → Prop),
    (∀ (φ : Dao.Core.Structure.EncounterSediment.ProcessAuto M.toProcess) D,
      Sed (fun s s' => D (φ.fwd s) (φ.fwd s')) ↔ Sed D) →
    (Sed Dao.Core.Structure.EncounterSediment.extDist₁ ↔ Sed Dao.Core.Structure.EncounterSediment.extDist₂))

end DaoEntry

def DaoStatement.{w1, w2, w3} : Prop :=
  ∀ {A : Type w1} {E : Type w2} {Act : Type w3}
    (M : Dao.Core.Structure.EncounterSediment.DualExteriorSys A E Act),
    DaoEntry.hSym M →
    ∀ (blank : A),
      DaoEntry.conclusion M blank

theorem daoStatementIsDao : DaoStatement.{u, v, w} :=
  @Dao.Core.Structure.EncounterSediment.externalParasiteIsomorphismWall

section Substitutions
set_option linter.unusedVariables false

def sigmaA (A : Type u) (E : Type v) (Act : Type w) (M : DaoliKernelV2Export.es_DualExteriorSys A E Act)
    (hSym : WenEntry.hSym M) (blank : A) : Type u := A
def sigmaE (A : Type u) (E : Type v) (Act : Type w) (M : DaoliKernelV2Export.es_DualExteriorSys A E Act)
    (hSym : WenEntry.hSym M) (blank : A) : Type v := E
def sigmaAct (A : Type u) (E : Type v) (Act : Type w) (M : DaoliKernelV2Export.es_DualExteriorSys A E Act)
    (hSym : WenEntry.hSym M) (blank : A) : Type w := Act
noncomputable def sigmaM (A : Type u) (E : Type v) (Act : Type w) (M : DaoliKernelV2Export.es_DualExteriorSys A E Act)
    (hSym : WenEntry.hSym M) (blank : A) : Dao.Core.Structure.EncounterSediment.DualExteriorSys A E Act := sysToDao M
def sigmaBlank (A : Type u) (E : Type v) (Act : Type w) (M : DaoliKernelV2Export.es_DualExteriorSys A E Act)
    (hSym : WenEntry.hSym M) (blank : A) : A := blank

theorem hSymGlue (A : Type u) (E : Type v) (Act : Type w) (M : DaoliKernelV2Export.es_DualExteriorSys A E Act)
    (hSym : WenEntry.hSym M) (blank : A) :
    DaoEntry.hSym (sigmaM A E Act M hSym blank) :=
  (symToDao M).mp hSym

theorem conclusionGlue (A : Type u) (E : Type v) (Act : Type w) (M : DaoliKernelV2Export.es_DualExteriorSys A E Act)
    (hSym : WenEntry.hSym M) (blank : A)
    (hDao : DaoEntry.conclusion (sigmaM A E Act M hSym blank) (sigmaBlank A E Act M hSym blank)) :
    WenEntry.conclusion M blank :=
  let hStepW : ∀ s act t,
      DaoliKernelV2Export.And
        (DaoliKernelV2Export.es_pstep _ _ (DaoliKernelV2Export.es_toProcess A E Act M)
          (DaoliKernelV2Export.es_swapExt A E s) (DaoliKernelV2Export.es_swapAct Act act) (DaoliKernelV2Export.es_swapExt A E t) →
         DaoliKernelV2Export.es_pstep _ _ (DaoliKernelV2Export.es_toProcess A E Act M) s act t)
        (DaoliKernelV2Export.es_pstep _ _ (DaoliKernelV2Export.es_toProcess A E Act M) s act t →
         DaoliKernelV2Export.es_pstep _ _ (DaoliKernelV2Export.es_toProcess A E Act M)
          (DaoliKernelV2Export.es_swapExt A E s) (DaoliKernelV2Export.es_swapAct Act act) (DaoliKernelV2Export.es_swapExt A E t)) :=
    fun s act t =>
      (wenIff (procStepIff M (DaoliKernelV2Export.es_swapExt A E s) (DaoliKernelV2Export.es_swapAct Act act) (DaoliKernelV2Export.es_swapExt A E t))
              (procStepIff M s act t)).mpr (hDao.1 (stateToDao s) (actToDao act) (stateToDao t))
  let hCanStepW : ∀ s, DaoliKernelV2Export.And
      (DaoliKernelV2Export.es_CanStep _ _ (DaoliKernelV2Export.es_toProcess A E Act M) (DaoliKernelV2Export.es_swapExt A E s) →
       DaoliKernelV2Export.es_CanStep _ _ (DaoliKernelV2Export.es_toProcess A E Act M) s)
      (DaoliKernelV2Export.es_CanStep _ _ (DaoliKernelV2Export.es_toProcess A E Act M) s →
       DaoliKernelV2Export.es_CanStep _ _ (DaoliKernelV2Export.es_toProcess A E Act M) (DaoliKernelV2Export.es_swapExt A E s)) :=
    fun s => (wenIff (canStepIff M (DaoliKernelV2Export.es_swapExt A E s)) (canStepIff M s)).mpr (hDao.2.1 (stateToDao s))
  let hCanKeepW : ∀ (O : Type u) (T : DaoliKernelV2Export.es_Triple (DaoliKernelV2Export.es_DualState A E) (DaoliKernelV2Export.es_DualAct Act) O),
      DaoliKernelV2Export.Eq _ (DaoliKernelV2Export.es_triple_proc _ _ O T) (DaoliKernelV2Export.es_toProcess A E Act M) →
      (∀ s, DaoliKernelV2Export.And (DaoliKernelV2Export.es_triple_guard _ _ O T (DaoliKernelV2Export.es_swapExt A E s) → DaoliKernelV2Export.es_triple_guard _ _ O T s)
        (DaoliKernelV2Export.es_triple_guard _ _ O T s → DaoliKernelV2Export.es_triple_guard _ _ O T (DaoliKernelV2Export.es_swapExt A E s))) →
      (∀ s r, DaoliKernelV2Export.And
        (DaoliKernelV2Export.Eq O (DaoliKernelV2Export.es_triple_window _ _ O T (DaoliKernelV2Export.es_swapExt A E s)) (DaoliKernelV2Export.es_triple_window _ _ O T (DaoliKernelV2Export.es_swapExt A E r)) →
         DaoliKernelV2Export.Eq O (DaoliKernelV2Export.es_triple_window _ _ O T s) (DaoliKernelV2Export.es_triple_window _ _ O T r))
        (DaoliKernelV2Export.Eq O (DaoliKernelV2Export.es_triple_window _ _ O T s) (DaoliKernelV2Export.es_triple_window _ _ O T r) →
         DaoliKernelV2Export.Eq O (DaoliKernelV2Export.es_triple_window _ _ O T (DaoliKernelV2Export.es_swapExt A E s)) (DaoliKernelV2Export.es_triple_window _ _ O T (DaoliKernelV2Export.es_swapExt A E r)))) →
      ∀ s, DaoliKernelV2Export.And (DaoliKernelV2Export.es_CanKeep _ _ O T (DaoliKernelV2Export.es_swapExt A E s) → DaoliKernelV2Export.es_CanKeep _ _ O T s)
        (DaoliKernelV2Export.es_CanKeep _ _ O T s → DaoliKernelV2Export.es_CanKeep _ _ O T (DaoliKernelV2Export.es_swapExt A E s)) :=
    fun O T =>
      DaoliKernelV2Export.es_Triple.rec
        (motive := fun T0 =>
          DaoliKernelV2Export.Eq _ (DaoliKernelV2Export.es_triple_proc _ _ O T0) (DaoliKernelV2Export.es_toProcess A E Act M) →
          (∀ s, DaoliKernelV2Export.And (DaoliKernelV2Export.es_triple_guard _ _ O T0 (DaoliKernelV2Export.es_swapExt A E s) → DaoliKernelV2Export.es_triple_guard _ _ O T0 s)
            (DaoliKernelV2Export.es_triple_guard _ _ O T0 s → DaoliKernelV2Export.es_triple_guard _ _ O T0 (DaoliKernelV2Export.es_swapExt A E s))) →
          (∀ s r, DaoliKernelV2Export.And
            (DaoliKernelV2Export.Eq O (DaoliKernelV2Export.es_triple_window _ _ O T0 (DaoliKernelV2Export.es_swapExt A E s)) (DaoliKernelV2Export.es_triple_window _ _ O T0 (DaoliKernelV2Export.es_swapExt A E r)) →
             DaoliKernelV2Export.Eq O (DaoliKernelV2Export.es_triple_window _ _ O T0 s) (DaoliKernelV2Export.es_triple_window _ _ O T0 r))
            (DaoliKernelV2Export.Eq O (DaoliKernelV2Export.es_triple_window _ _ O T0 s) (DaoliKernelV2Export.es_triple_window _ _ O T0 r) →
             DaoliKernelV2Export.Eq O (DaoliKernelV2Export.es_triple_window _ _ O T0 (DaoliKernelV2Export.es_swapExt A E s)) (DaoliKernelV2Export.es_triple_window _ _ O T0 (DaoliKernelV2Export.es_swapExt A E r)))) →
          ∀ s, DaoliKernelV2Export.And (DaoliKernelV2Export.es_CanKeep _ _ O T0 (DaoliKernelV2Export.es_swapExt A E s) → DaoliKernelV2Export.es_CanKeep _ _ O T0 s)
            (DaoliKernelV2Export.es_CanKeep _ _ O T0 s → DaoliKernelV2Export.es_CanKeep _ _ O T0 (DaoliKernelV2Export.es_swapExt A E s)))
        (fun pr win gd hP =>
          Eq.rec (motive := fun pr0 _ =>
            (∀ s, DaoliKernelV2Export.And (gd (DaoliKernelV2Export.es_swapExt A E s) → gd s) (gd s → gd (DaoliKernelV2Export.es_swapExt A E s))) →
            (∀ s r, DaoliKernelV2Export.And
              (DaoliKernelV2Export.Eq O (win (DaoliKernelV2Export.es_swapExt A E s)) (win (DaoliKernelV2Export.es_swapExt A E r)) → DaoliKernelV2Export.Eq O (win s) (win r))
              (DaoliKernelV2Export.Eq O (win s) (win r) → DaoliKernelV2Export.Eq O (win (DaoliKernelV2Export.es_swapExt A E s)) (win (DaoliKernelV2Export.es_swapExt A E r)))) →
            ∀ s, DaoliKernelV2Export.And
              (DaoliKernelV2Export.es_CanKeep _ _ O (DaoliKernelV2Export.es_Triple.mk _ _ O pr0 win gd) (DaoliKernelV2Export.es_swapExt A E s) →
               DaoliKernelV2Export.es_CanKeep _ _ O (DaoliKernelV2Export.es_Triple.mk _ _ O pr0 win gd) s)
              (DaoliKernelV2Export.es_CanKeep _ _ O (DaoliKernelV2Export.es_Triple.mk _ _ O pr0 win gd) s →
               DaoliKernelV2Export.es_CanKeep _ _ O (DaoliKernelV2Export.es_Triple.mk _ _ O pr0 win gd) (DaoliKernelV2Export.es_swapExt A E s)))
            (fun hG hW s =>
              let Td : Dao.Core.Kernel.Unit.Triple (A × E × E) (Act × Act) O :=
                { proc := (sysToDao M).toProcess, window := fun z => win (stateFromDao z), guard := fun z => gd (stateFromDao z) }
              let hTd := hDao.2.2.1 Td (Eq.refl _)
                (fun z => (wenIff (iffRefl _) (iffRefl _)).mp (hG (stateFromDao z)))
                (fun z r => (wenIff (eqIff _ _) (eqIff _ _)).mp (hW (stateFromDao z) (stateFromDao r)))
                (stateToDao s)
              (wenIff (canKeepMToDao M win gd (DaoliKernelV2Export.es_swapExt A E s)) (canKeepMToDao M win gd s)).mpr hTd)
            (eqSymm ((eqIff _ _).mp hP))) T
  let hWipeW : ∀ s, DaoliKernelV2Export.Eq _
      (DaoliKernelV2Export.es_wipeAgent A (DaoliKernelV2Export.Prod E E) blank (DaoliKernelV2Export.es_swapExt A E s))
      (DaoliKernelV2Export.es_swapExt A E (DaoliKernelV2Export.es_wipeAgent A (DaoliKernelV2Export.Prod E E) blank s)) :=
    fun s =>
      (eqIff _ _).mpr
        (eqTrans
          (eqSymm (stateLeftInv (DaoliKernelV2Export.es_wipeAgent A (DaoliKernelV2Export.Prod E E) blank (DaoliKernelV2Export.es_swapExt A E s))))
          (eqTrans (eqCongrArg stateFromDao (hDao.2.2.2.1 (stateToDao s)))
            (stateLeftInv (DaoliKernelV2Export.es_swapExt A E (DaoliKernelV2Export.es_wipeAgent A (DaoliKernelV2Export.Prod E E) blank s)))))
  let hTotW : ∀ s1 s2, DaoliKernelV2Export.And
      (DaoliKernelV2Export.es_TotalResetSediment A (DaoliKernelV2Export.Prod E E) blank
        (DaoliKernelV2Export.es_stepRel _ _ (DaoliKernelV2Export.es_toProcess A E Act M))
        (DaoliKernelV2Export.es_swapExt A E s1) (DaoliKernelV2Export.es_swapExt A E s2) →
       DaoliKernelV2Export.es_TotalResetSediment A (DaoliKernelV2Export.Prod E E) blank
        (DaoliKernelV2Export.es_stepRel _ _ (DaoliKernelV2Export.es_toProcess A E Act M)) s1 s2)
      (DaoliKernelV2Export.es_TotalResetSediment A (DaoliKernelV2Export.Prod E E) blank
        (DaoliKernelV2Export.es_stepRel _ _ (DaoliKernelV2Export.es_toProcess A E Act M)) s1 s2 →
       DaoliKernelV2Export.es_TotalResetSediment A (DaoliKernelV2Export.Prod E E) blank
        (DaoliKernelV2Export.es_stepRel _ _ (DaoliKernelV2Export.es_toProcess A E Act M))
        (DaoliKernelV2Export.es_swapExt A E s1) (DaoliKernelV2Export.es_swapExt A E s2)) :=
    fun s1 s2 =>
      (wenIff (totalResetMIff M blank (DaoliKernelV2Export.es_swapExt A E s1) (DaoliKernelV2Export.es_swapExt A E s2))
              (totalResetMIff M blank s1 s2)).mpr (hDao.2.2.2.2.1 (stateToDao s1) (stateToDao s2))
  let hFixW : ∀ (F : (DaoliKernelV2Export.es_DualState A E → Prop) → (DaoliKernelV2Export.es_DualState A E → Prop)),
      (∀ (P : DaoliKernelV2Export.es_DualState A E → Prop) (s : DaoliKernelV2Export.es_DualState A E),
        DaoliKernelV2Export.And
          (F (fun z => P (DaoliKernelV2Export.es_swapExt A E z)) (DaoliKernelV2Export.es_swapExt A E s) → F P s)
          (F P s → F (fun z => P (DaoliKernelV2Export.es_swapExt A E z)) (DaoliKernelV2Export.es_swapExt A E s))) →
      DaoliKernelV2Export.And
        (∀ s, DaoliKernelV2Export.And
          (DaoliKernelV2Export.es_Gfp _ F (DaoliKernelV2Export.es_swapExt A E s) → DaoliKernelV2Export.es_Gfp _ F s)
          (DaoliKernelV2Export.es_Gfp _ F s → DaoliKernelV2Export.es_Gfp _ F (DaoliKernelV2Export.es_swapExt A E s)))
        (∀ s, DaoliKernelV2Export.And
          (DaoliKernelV2Export.es_Lfp _ F (DaoliKernelV2Export.es_swapExt A E s) → DaoliKernelV2Export.es_Lfp _ F s)
          (DaoliKernelV2Export.es_Lfp _ F s → DaoliKernelV2Export.es_Lfp _ F (DaoliKernelV2Export.es_swapExt A E s))) :=
    fun F hEq =>
      let hGfpShift : ∀ s, DaoliKernelV2Export.es_Gfp _ F (DaoliKernelV2Export.es_swapExt A E s) → DaoliKernelV2Export.es_Gfp _ F s :=
        fun s hG =>
          DaoliKernelV2Export.Exists.rec (motive := fun _ => DaoliKernelV2Export.es_Gfp _ F s)
            (fun (K : DaoliKernelV2Export.es_DualState A E → Prop) hK =>
              DaoliKernelV2Export.And.rec (motive := fun _ => DaoliKernelV2Export.es_Gfp _ F s)
                (fun (hP : ∀ z, K z → F K z) (hKs : K (DaoliKernelV2Export.es_swapExt A E s)) =>
                  DaoliKernelV2Export.Exists.intro _ _ (fun z => K (DaoliKernelV2Export.es_swapExt A E z))
                    (DaoliKernelV2Export.And.intro _ _
                      (show DaoliKernelV2Export.es_PostFixed _ F (fun z => K (DaoliKernelV2Export.es_swapExt A E z)) from
                        fun z hz =>
                          let he2 := ((wenIff (iffRefl _) (iffRefl _)).mp (hEq K (DaoliKernelV2Export.es_swapExt A E z))).mpr
                          eqSubst (p := fun y => F (fun w => K (DaoliKernelV2Export.es_swapExt A E w)) y) (swapExtInvol z)
                            (he2 (hP (DaoliKernelV2Export.es_swapExt A E z) hz)))
                      hKs)) hK) hG
      let hLfpShift : ∀ s, DaoliKernelV2Export.es_Lfp _ F s → DaoliKernelV2Export.es_Lfp _ F (DaoliKernelV2Export.es_swapExt A E s) :=
        fun s hL K hPre =>
          hL (fun z => K (DaoliKernelV2Export.es_swapExt A E z))
            (fun z hf =>
              let he1 := ((wenIff (iffRefl _) (iffRefl _)).mp (hEq K (DaoliKernelV2Export.es_swapExt A E z))).mp
              hPre (DaoliKernelV2Export.es_swapExt A E z)
                (he1 (eqSubst (p := fun y => F (fun w => K (DaoliKernelV2Export.es_swapExt A E w)) y) (eqSymm (swapExtInvol z)) hf)))
      DaoliKernelV2Export.And.intro _ _
        (fun s => DaoliKernelV2Export.And.intro _ _ (hGfpShift s)
          (fun hG => hGfpShift (DaoliKernelV2Export.es_swapExt A E s)
            (eqSubst (p := fun y => DaoliKernelV2Export.es_Gfp _ F y) (eqSymm (swapExtInvol s)) hG)))
        (fun s => DaoliKernelV2Export.And.intro _ _
          (fun hL => eqSubst (p := fun y => DaoliKernelV2Export.es_Lfp _ F y) (swapExtInvol s)
            (hLfpShift (DaoliKernelV2Export.es_swapExt A E s) hL))
          (hLfpShift s))
  let phiW : DaoliKernelV2Export.es_ProcessAuto _ _ (DaoliKernelV2Export.es_toProcess A E Act M) :=
    DaoliKernelV2Export.es_ProcessAuto.mk _ _ (DaoliKernelV2Export.es_toProcess A E Act M)
      (DaoliKernelV2Export.es_swapExt A E) (DaoliKernelV2Export.es_swapExt A E)
      (DaoliKernelV2Export.es_swapAct Act) (DaoliKernelV2Export.es_swapAct Act)
      (fun s => (eqIff _ _).mpr (swapExtInvol s)) (fun s => (eqIff _ _).mpr (swapExtInvol s))
      (fun a => (eqIff _ _).mpr (swapActInvol a)) (fun a => (eqIff _ _).mpr (swapActInvol a))
      hStepW
  let hSedW : ∀ (Sed : (DaoliKernelV2Export.es_DualState A E → DaoliKernelV2Export.es_DualState A E → Prop) → Prop),
      (∀ (phi : DaoliKernelV2Export.es_ProcessAuto _ _ (DaoliKernelV2Export.es_toProcess A E Act M))
         (D : DaoliKernelV2Export.es_DualState A E → DaoliKernelV2Export.es_DualState A E → Prop),
        DaoliKernelV2Export.And
          (Sed (fun s s2 => D (DaoliKernelV2Export.es_pa_fwd _ _ _ phi s) (DaoliKernelV2Export.es_pa_fwd _ _ _ phi s2)) → Sed D)
          (Sed D → Sed (fun s s2 => D (DaoliKernelV2Export.es_pa_fwd _ _ _ phi s) (DaoliKernelV2Export.es_pa_fwd _ _ _ phi s2)))) →
      DaoliKernelV2Export.And
        (Sed (DaoliKernelV2Export.es_extDist1 A E) → Sed (DaoliKernelV2Export.es_extDist2 A E))
        (Sed (DaoliKernelV2Export.es_extDist2 A E) → Sed (DaoliKernelV2Export.es_extDist1 A E)) :=
    fun _ hInv =>
      DaoliKernelV2Export.And.rec (motive := fun _ => DaoliKernelV2Export.And _ _)
        (fun h1 h2 => DaoliKernelV2Export.And.intro _ _ h2 h1)
        (hInv phiW (DaoliKernelV2Export.es_extDist1 A E))
  DaoliKernelV2Export.And.intro _ _ hStepW
    (DaoliKernelV2Export.And.intro _ _ hCanStepW
      (DaoliKernelV2Export.And.intro _ _ hCanKeepW
        (DaoliKernelV2Export.And.intro _ _ hWipeW
          (DaoliKernelV2Export.And.intro _ _ hTotW
            (DaoliKernelV2Export.And.intro _ _ hFixW hSedW)))))

end Substitutions

theorem wenFromDao : WenStatement.{u, v, w} :=
  fun A E Act M hSym blank =>
    conclusionGlue A E Act M hSym blank
      (@Dao.Core.Structure.EncounterSediment.externalParasiteIsomorphismWall
        (sigmaA A E Act M hSym blank) (sigmaE A E Act M hSym blank) (sigmaAct A E Act M hSym blank)
        (sigmaM A E Act M hSym blank) (hSymGlue A E Act M hSym blank) (sigmaBlank A E Act M hSym blank))

theorem daoFromWen : DaoStatement.{u, v, w} :=
  fun {A E Act} M hSym blank =>
    let Mw := sysFromDao M
    let hW := (andIff (iffRefl _) (andIff (iffRefl _) (andIff (iffRefl _)
      (andIff (iffRefl _) (andIff (iffRefl _) (andIff (iffRefl _) (iffRefl _))))))).mp
      (DaoliKernelV2Export.es_external_parasite_isomorphism_wall A E Act Mw ((symToDao Mw).mpr hSym) blank)
    let hStepD : ∀ s act t,
        M.toProcess.step (Dao.Core.Structure.EncounterSediment.swapExt s)
          (Dao.Core.Structure.EncounterSediment.swapAct act)
          (Dao.Core.Structure.EncounterSediment.swapExt t) ↔ M.toProcess.step s act t :=
      fun s act t =>
        (wenIff (procStepIff Mw (stateFromDao (Dao.Core.Structure.EncounterSediment.swapExt s))
                  (actFromDao (Dao.Core.Structure.EncounterSediment.swapAct act))
                  (stateFromDao (Dao.Core.Structure.EncounterSediment.swapExt t)))
                (procStepIff Mw (stateFromDao s) (actFromDao act) (stateFromDao t))).mp
          (hW.1 (stateFromDao s) (actFromDao act) (stateFromDao t))
    let hCanStepD : ∀ s, Dao.Core.Kernel.JointKernel.CanStep M.toProcess (Dao.Core.Structure.EncounterSediment.swapExt s) ↔
        Dao.Core.Kernel.JointKernel.CanStep M.toProcess s :=
      fun s =>
        (wenIff (canStepIff Mw (stateFromDao (Dao.Core.Structure.EncounterSediment.swapExt s)))
                (canStepIff Mw (stateFromDao s))).mp (hW.2.1 (stateFromDao s))
    let hCanKeepD : ∀ {O : Type u} (T : Dao.Core.Kernel.Unit.Triple (A × E × E) (Act × Act) O), T.proc = M.toProcess →
        (∀ s, T.guard (Dao.Core.Structure.EncounterSediment.swapExt s) ↔ T.guard s) →
        (∀ s r, T.window (Dao.Core.Structure.EncounterSediment.swapExt s) =
          T.window (Dao.Core.Structure.EncounterSediment.swapExt r) ↔ T.window s = T.window r) →
        ∀ s, Dao.Core.Kernel.OneOperator.CanKeep T (Dao.Core.Structure.EncounterSediment.swapExt s) ↔
          Dao.Core.Kernel.OneOperator.CanKeep T s :=
      fun {O} T =>
        Dao.Core.Kernel.Unit.Triple.rec
          (motive := fun T0 => T0.proc = M.toProcess →
            (∀ s, T0.guard (Dao.Core.Structure.EncounterSediment.swapExt s) ↔ T0.guard s) →
            (∀ s r, T0.window (Dao.Core.Structure.EncounterSediment.swapExt s) =
              T0.window (Dao.Core.Structure.EncounterSediment.swapExt r) ↔ T0.window s = T0.window r) →
            ∀ s, Dao.Core.Kernel.OneOperator.CanKeep T0 (Dao.Core.Structure.EncounterSediment.swapExt s) ↔
              Dao.Core.Kernel.OneOperator.CanKeep T0 s)
          (fun _pr win gd hP =>
            Eq.rec (motive := fun pr0 _ =>
              (∀ s, gd (Dao.Core.Structure.EncounterSediment.swapExt s) ↔ gd s) →
              (∀ s r, win (Dao.Core.Structure.EncounterSediment.swapExt s) =
                win (Dao.Core.Structure.EncounterSediment.swapExt r) ↔ win s = win r) →
              ∀ s, Dao.Core.Kernel.OneOperator.CanKeep { proc := pr0, window := win, guard := gd }
                  (Dao.Core.Structure.EncounterSediment.swapExt s) ↔
                Dao.Core.Kernel.OneOperator.CanKeep { proc := pr0, window := win, guard := gd } s)
              (fun hG hW' s =>
                let Tw := DaoliKernelV2Export.es_Triple.mk _ _ O (DaoliKernelV2Export.es_toProcess A E Act Mw)
                  (fun z => win (stateToDao z)) (fun z => gd (stateToDao z))
                let hTw := hW.2.2.1 O Tw (DaoliKernelV2Export.Eq.refl _ _)
                  (fun z => (wenIff (iffRefl _) (iffRefl _)).mpr (hG (stateToDao z)))
                  (fun z r => (wenIff (eqIff _ _) (eqIff _ _)).mpr (hW' (stateToDao z) (stateToDao r)))
                  (stateFromDao s)
                (wenIff (canKeepMFromDao M win gd (Dao.Core.Structure.EncounterSediment.swapExt s))
                        (canKeepMFromDao M win gd s)).mp hTw)
              (eqSymm hP)) T
    let hWipeD : ∀ s : A × E × E, Dao.Core.Structure.EncounterSediment.wipeAgent blank (Dao.Core.Structure.EncounterSediment.swapExt s) =
        Dao.Core.Structure.EncounterSediment.swapExt (Dao.Core.Structure.EncounterSediment.wipeAgent blank s) :=
      fun s => eqCongrArg stateToDao ((eqIff _ _).mp (hW.2.2.2.1 (stateFromDao s)))
    let hTotD : ∀ s₁ s₂, Dao.Core.Structure.EncounterSediment.TotalResetSediment blank (Dao.Core.Kernel.Unfolding.stepRel M.toProcess)
          (Dao.Core.Structure.EncounterSediment.swapExt s₁) (Dao.Core.Structure.EncounterSediment.swapExt s₂) ↔
        Dao.Core.Structure.EncounterSediment.TotalResetSediment blank (Dao.Core.Kernel.Unfolding.stepRel M.toProcess) s₁ s₂ :=
      fun s₁ s₂ =>
        (wenIff (totalResetMIff Mw blank (stateFromDao (Dao.Core.Structure.EncounterSediment.swapExt s₁))
                  (stateFromDao (Dao.Core.Structure.EncounterSediment.swapExt s₂)))
                (totalResetMIff Mw blank (stateFromDao s₁) (stateFromDao s₂))).mp
          (hW.2.2.2.2.1 (stateFromDao s₁) (stateFromDao s₂))
    let hFixD : ∀ (F : ((A × E × E) → Prop) → ((A × E × E) → Prop)),
        (∀ P s, F (fun z => P (Dao.Core.Structure.EncounterSediment.swapExt z)) (Dao.Core.Structure.EncounterSediment.swapExt s) ↔ F P s) →
        (∀ s, Dao.Core.Kernel.Fixpoint.Gfp F (Dao.Core.Structure.EncounterSediment.swapExt s) ↔ Dao.Core.Kernel.Fixpoint.Gfp F s) ∧
        (∀ s, Dao.Core.Kernel.Fixpoint.Lfp F (Dao.Core.Structure.EncounterSediment.swapExt s) ↔ Dao.Core.Kernel.Fixpoint.Lfp F s) :=
      fun F hEq =>
        let Fw : (DaoliKernelV2Export.es_DualState A E → Prop) → (DaoliKernelV2Export.es_DualState A E → Prop) :=
          fun P z => F (fun y => P (stateFromDao y)) (stateToDao z)
        let hFw := (andIff (iffRefl _) (iffRefl _)).mp
          (hW.2.2.2.2.2.1 Fw (fun P z => (wenIff (iffRefl _) (iffRefl _)).mpr (hEq (fun y => P (stateFromDao y)) (stateToDao z))))
        ⟨fun s => (wenIff (gfpFromDaoIff F (Dao.Core.Structure.EncounterSediment.swapExt s)) (gfpFromDaoIff F s)).mp (hFw.1 (stateFromDao s)),
         fun s => (wenIff (lfpFromDaoIff F (Dao.Core.Structure.EncounterSediment.swapExt s)) (lfpFromDaoIff F s)).mp (hFw.2 (stateFromDao s))⟩
    let phiD : Dao.Core.Structure.EncounterSediment.ProcessAuto M.toProcess :=
      { fwd := Dao.Core.Structure.EncounterSediment.swapExt
        inv := Dao.Core.Structure.EncounterSediment.swapExt
        actFwd := Dao.Core.Structure.EncounterSediment.swapAct
        actInv := Dao.Core.Structure.EncounterSediment.swapAct
        leftInv := fun _ => Eq.refl _
        rightInv := fun _ => Eq.refl _
        actLeft := fun _ => Eq.refl _
        actRight := fun _ => Eq.refl _
        stepIff := hStepD }
    let hSedD : ∀ (Sed : ((A × E × E) → (A × E × E) → Prop) → Prop),
        (∀ (φ : Dao.Core.Structure.EncounterSediment.ProcessAuto M.toProcess) D,
          Sed (fun s s' => D (φ.fwd s) (φ.fwd s')) ↔ Sed D) →
        (Sed Dao.Core.Structure.EncounterSediment.extDist₁ ↔ Sed Dao.Core.Structure.EncounterSediment.extDist₂) :=
      fun _ hInv => iffSymm (hInv phiD Dao.Core.Structure.EncounterSediment.extDist₁)
    ⟨hStepD, hCanStepD, hCanKeepD, hWipeD, hTotD, hFixD, hSedD⟩

def spec : Guard.Spec where
  id := "es_external_parasite_isomorphism_wall"
  wenZh := "外寄生同构铁墙"
  wenEn := "es_external_parasite_isomorphism_wall"
  wenUnit := "DAO-ENCOUNTER-SEDIMENT-D"
  wenFile := "wen/examples/general/canon/09_encounter_sediment.gwen"
  wenThm := ``DaoliKernelV2Export.es_external_parasite_isomorphism_wall
  daoThm := ``Dao.Core.Structure.EncounterSediment.externalParasiteIsomorphismWall
  daoFile := "formal/Dao/Core/Structure/EncounterSediment.lean"
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  dataBridges := ExternalParasiteWall.dataBridges
  helpers := [``iffRefl, ``iffSymm, ``eqSymm, ``eqTrans, ``eqCongrArg, ``eqCongr2, ``eqSubst, ``wenIff,
    ``prodToDao, ``prodFromDao, ``stateToDao, ``stateFromDao, ``stateLeftInv, ``swapExtInvol,
    ``actToDao, ``actFromDao, ``actLeftInv, ``swapActInvol, ``sysToDao, ``sysFromDao,
    ``procStepIff, ``stepRelIff, ``canKeepMToDao, ``canKeepMFromDao,
    ``pair2StateToDao, ``pair2StateFromDao, ``pair2StateLeftInv, ``extImprintMIff,
    ``gfpFromDaoIff, ``lfpFromDaoIff]
  wenFromDao := ``wenFromDao
  daoFromWen := ``daoFromWen
  grade := "c"
  relation := "instance"
  specialised := "exact bidirectional EncounterSediment.externalParasiteIsomorphismWall (all 7 conjuncts; zero funext/propext via Eq.rec on T.proc and swapAuto from stepIff)"
  wenSide := [
    { sort := "carrier", index := 0, name := "A" },
    { sort := "carrier", index := 1, name := "E" },
    { sort := "carrier", index := 2, name := "Act" },
    { sort := "carrier", index := 3, name := "M" },
    { sort := "premise", index := 4, name := "hSym", entry := ``WenEntry.hSym },
    { sort := "carrier", index := 5, name := "blank" },
    { sort := "conclusion", index := 6, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "carrier", index := 0, name := "A", glue := ``sigmaA },
    { sort := "carrier", index := 1, name := "E", glue := ``sigmaE },
    { sort := "carrier", index := 2, name := "Act", glue := ``sigmaAct },
    { sort := "carrier", index := 3, name := "M", glue := ``sigmaM },
    { sort := "premise", index := 4, name := "hSym", entry := ``DaoEntry.hSym, glue := ``hSymGlue },
    { sort := "carrier", index := 5, name := "blank", glue := ``sigmaBlank },
    { sort := "conclusion", index := 6, name := "conclusion", entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]

#eval Guard.run spec `WenBridges.General.EncounterSediment.ExternalParasiteWallBridge
#print axioms wenFromDao
#print axioms daoFromWen

end ExternalParasiteWallBridge

/-! ## 6. `扩尺破局部寄生|es_scale_expansion_breaks_local_parasite` ↔ `EncounterSediment.scaleExpansionBreaksLocalParasite` -/

namespace ScaleExpansion

open WenCone.es_scale_expansion_breaks_local_parasite

theorem falseIff : DaoliKernelV2Export.False ↔ False :=
  ⟨fun h => DaoliKernelV2Export.False.rec (motive := fun _ => False) h,
   fun h => False.rec (motive := fun _ => DaoliKernelV2Export.False) h⟩

theorem notIff {P Q : Prop} (h : P ↔ Q) : DaoliKernelV2Export.Not P ↔ ¬ Q :=
  ⟨fun np q => falseIff.mp (np (h.mpr q)),
   fun nq p => falseIff.mpr (nq (h.mp p))⟩

theorem eqIff {α : Sort u} (a b : α) : DaoliKernelV2Export.Eq α a b ↔ a = b :=
  ⟨fun h => DaoliKernelV2Export.Eq.rec (motive := fun x _ => a = x) (Eq.refl a) h,
   fun h => Eq.rec (motive := fun x _ => DaoliKernelV2Export.Eq α a x)
     (DaoliKernelV2Export.Eq.refl α a) h⟩

theorem andIff {A B A' B' : Prop} (hA : A ↔ A') (hB : B ↔ B') :
    DaoliKernelV2Export.And A B ↔ A' ∧ B' :=
  ⟨fun h => DaoliKernelV2Export.And.rec (motive := fun _ => A' ∧ B')
     (fun a b => And.intro (hA.mp a) (hB.mp b)) h,
   fun h => And.rec (motive := fun _ => DaoliKernelV2Export.And A B)
     (fun a b => DaoliKernelV2Export.And.intro A B (hA.mpr a) (hB.mpr b)) h⟩

theorem orIff {A B A' B' : Prop} (hA : A ↔ A') (hB : B ↔ B') :
    DaoliKernelV2Export.Or A B ↔ A' ∨ B' :=
  ⟨fun h => DaoliKernelV2Export.Or.rec (motive := fun _ => A' ∨ B')
     (fun a => Or.inl (hA.mp a)) (fun b => Or.inr (hB.mp b)) h,
   fun h => Or.rec (motive := fun _ => DaoliKernelV2Export.Or A B)
     (fun a => DaoliKernelV2Export.Or.inl A B (hA.mpr a))
     (fun b => DaoliKernelV2Export.Or.inr A B (hB.mpr b)) h⟩

theorem wenIff {A B A' B' : Prop} (hA : A ↔ A') (hB : B ↔ B') :
    DaoliKernelV2Export.And (A → B) (B → A) ↔ (A' ↔ B') :=
  ⟨fun h => DaoliKernelV2Export.And.rec (motive := fun _ => A' ↔ B')
     (fun f g => Iff.intro (fun a' => hB.mp (f (hA.mpr a'))) (fun b' => hA.mp (g (hB.mpr b')))) h,
   fun h => DaoliKernelV2Export.And.intro (A → B) (B → A)
     (fun a => hB.mpr (h.mp (hA.mp a))) (fun b => hA.mpr (h.mpr (hB.mp b)))⟩

def listToDao {α : Type u} : DaoliKernelV2Export.es_List α → List α
  | .nil _ => []
  | .cons _ hd tl => hd :: listToDao tl

def listFromDao {α : Type u} : List α → DaoliKernelV2Export.es_List α
  | [] => .nil α
  | hd :: tl => .cons α hd (listFromDao tl)

noncomputable def expToDao {A : Type u} {E : Type v} {Env : Type w}
    (z : DaoliKernelV2Export.es_ExpState A E Env) : (A × E × E) × Env :=
  let s := DaoliKernelV2Export.prod_fst _ Env z
  ((DaoliKernelV2Export.prod_fst A (DaoliKernelV2Export.Prod E E) s,
    DaoliKernelV2Export.prod_fst E E (DaoliKernelV2Export.prod_snd A (DaoliKernelV2Export.Prod E E) s),
    DaoliKernelV2Export.prod_snd E E (DaoliKernelV2Export.prod_snd A (DaoliKernelV2Export.Prod E E) s)),
   DaoliKernelV2Export.prod_snd _ Env z)

def expFromDao {A : Type u} {E : Type v} {Env : Type w}
    (z : (A × E × E) × Env) : DaoliKernelV2Export.es_ExpState A E Env :=
  DaoliKernelV2Export.Prod.mk _ Env
    (DaoliKernelV2Export.Prod.mk A (DaoliKernelV2Export.Prod E E) z.1.1
      (DaoliKernelV2Export.Prod.mk E E z.1.2.1 z.1.2.2))
    z.2

theorem expLeftInv {A : Type u} {E : Type v} {Env : Type w}
    (z : DaoliKernelV2Export.es_ExpState A E Env) : expFromDao (expToDao z) = z :=
  DaoliKernelV2Export.Prod.rec (motive := fun z0 => expFromDao (expToDao z0) = z0)
    (fun s env =>
      DaoliKernelV2Export.Prod.rec
        (motive := fun s0 => expFromDao (expToDao (DaoliKernelV2Export.Prod.mk _ Env s0 env)) =
          DaoliKernelV2Export.Prod.mk _ Env s0 env)
        (fun a ee =>
          DaoliKernelV2Export.Prod.rec
            (motive := fun ee0 =>
              expFromDao (expToDao (DaoliKernelV2Export.Prod.mk _ Env
                (DaoliKernelV2Export.Prod.mk A (DaoliKernelV2Export.Prod E E) a ee0) env)) =
              DaoliKernelV2Export.Prod.mk _ Env
                (DaoliKernelV2Export.Prod.mk A (DaoliKernelV2Export.Prod E E) a ee0) env)
            (fun _ _ => Eq.refl _) ee) s) z

theorem swapLiftInvol {A : Type u} {E : Type v} {Env : Type w}
    (z : DaoliKernelV2Export.es_ExpState A E Env) :
    DaoliKernelV2Export.es_swapLift A E Env (DaoliKernelV2Export.es_swapLift A E Env z) = z :=
  DaoliKernelV2Export.Prod.rec (motive := fun z0 => DaoliKernelV2Export.es_swapLift A E Env (DaoliKernelV2Export.es_swapLift A E Env z0) = z0)
    (fun s env =>
      DaoliKernelV2Export.Prod.rec
        (motive := fun s0 =>
          DaoliKernelV2Export.es_swapLift A E Env (DaoliKernelV2Export.es_swapLift A E Env (DaoliKernelV2Export.Prod.mk _ Env s0 env)) =
            DaoliKernelV2Export.Prod.mk _ Env s0 env)
        (fun a ee =>
          DaoliKernelV2Export.Prod.rec
            (motive := fun ee0 =>
              DaoliKernelV2Export.es_swapLift A E Env (DaoliKernelV2Export.es_swapLift A E Env
                (DaoliKernelV2Export.Prod.mk _ Env (DaoliKernelV2Export.Prod.mk A (DaoliKernelV2Export.Prod E E) a ee0) env)) =
                DaoliKernelV2Export.Prod.mk _ Env (DaoliKernelV2Export.Prod.mk A (DaoliKernelV2Export.Prod E E) a ee0) env)
            (fun _ _ => Eq.refl _) ee) s) z

noncomputable def procToDao {A : Type u} {E : Type v} {Env : Type w} {ActE : Type x}
    (P : DaoliKernelV2Export.es_Process (DaoliKernelV2Export.es_ExpState A E Env) ActE) :
    Dao.Core.Kernel.Unfolding.Process ((A × E × E) × Env) ActE :=
  { step := fun s a t => DaoliKernelV2Export.es_pstep _ ActE P (expFromDao s) a (expFromDao t) }

noncomputable def procFromDao {A : Type u} {E : Type v} {Env : Type w} {ActE : Type x}
    (P : Dao.Core.Kernel.Unfolding.Process ((A × E × E) × Env) ActE) :
    DaoliKernelV2Export.es_Process (DaoliKernelV2Export.es_ExpState A E Env) ActE :=
  DaoliKernelV2Export.es_Process.mk _ ActE (fun s a t => P.step (expToDao s) a (expToDao t))

theorem canStepIff {A : Type u} {E : Type v} {Env : Type w} {ActE : Type x}
    (P : DaoliKernelV2Export.es_Process (DaoliKernelV2Export.es_ExpState A E Env) ActE)
    (s : DaoliKernelV2Export.es_ExpState A E Env) :
    DaoliKernelV2Export.es_CanStep _ ActE P s ↔
      Dao.Core.Kernel.JointKernel.CanStep (procToDao P) (expToDao s) :=
  ⟨fun h => DaoliKernelV2Export.Exists.rec (motive := fun _ => Dao.Core.Kernel.JointKernel.CanStep (procToDao P) (expToDao s))
     (fun a ha => DaoliKernelV2Export.Exists.rec (motive := fun _ => Dao.Core.Kernel.JointKernel.CanStep (procToDao P) (expToDao s))
       (fun t hs => Exists.intro a (Exists.intro (expToDao t)
         (eqSubst (p := fun y => DaoliKernelV2Export.es_pstep _ ActE P (expFromDao (expToDao s)) a y) (eqSymm (expLeftInv t))
           (eqSubst (p := fun y => DaoliKernelV2Export.es_pstep _ ActE P y a t) (eqSymm (expLeftInv s)) hs)))) ha) h,
   fun h => Exists.rec (motive := fun _ => DaoliKernelV2Export.es_CanStep _ ActE P s)
     (fun a ha => Exists.rec (motive := fun _ => DaoliKernelV2Export.es_CanStep _ ActE P s)
       (fun t hs => DaoliKernelV2Export.Exists.intro _ _ a
         (DaoliKernelV2Export.Exists.intro _ _ (expFromDao t)
           (eqSubst (p := fun y => DaoliKernelV2Export.es_pstep _ ActE P y a (expFromDao t)) (expLeftInv s) hs))) ha) h⟩

theorem traceToDao {A : Type u} {E : Type v} {Env : Type w} {ActE : Type x}
    (P : DaoliKernelV2Export.es_Process (DaoliKernelV2Export.es_ExpState A E Env) ActE)
    {s t : DaoliKernelV2Export.es_ExpState A E Env} {as : DaoliKernelV2Export.es_List ActE}
    (h : DaoliKernelV2Export.es_Trace _ ActE P s as t) :
    Dao.Core.Kernel.Unfolding.Trace (procToDao P) (expToDao s) (listToDao as) (expToDao t) :=
  DaoliKernelV2Export.es_Trace.rec
    (motive := fun s0 as0 t0 _ => Dao.Core.Kernel.Unfolding.Trace (procToDao P) (expToDao s0) (listToDao as0) (expToDao t0))
    (fun s0 => Dao.Core.Kernel.Unfolding.Trace.nil (expToDao s0))
    (fun s0 m0 _ a0 _ hs0 _ ih =>
      Dao.Core.Kernel.Unfolding.Trace.cons
        (eqSubst (p := fun y => DaoliKernelV2Export.es_pstep _ ActE P (expFromDao (expToDao s0)) a0 y) (eqSymm (expLeftInv m0))
          (eqSubst (p := fun y => DaoliKernelV2Export.es_pstep _ ActE P y a0 m0) (eqSymm (expLeftInv s0)) hs0))
        ih) h

theorem traceFromDao {A : Type u} {E : Type v} {Env : Type w} {ActE : Type x}
    (P : DaoliKernelV2Export.es_Process (DaoliKernelV2Export.es_ExpState A E Env) ActE)
    {s t : (A × E × E) × Env} {as : List ActE}
    (h : Dao.Core.Kernel.Unfolding.Trace (procToDao P) s as t) :
    DaoliKernelV2Export.es_Trace _ ActE P (expFromDao s) (listFromDao as) (expFromDao t) :=
  Dao.Core.Kernel.Unfolding.Trace.rec
    (motive := fun s0 as0 t0 _ => DaoliKernelV2Export.es_Trace _ ActE P (expFromDao s0) (listFromDao as0) (expFromDao t0))
    (fun s0 => DaoliKernelV2Export.es_Trace.nil _ ActE P (expFromDao s0))
    (fun {s0 m0 t0 a0 as0} hs0 _ ih =>
      DaoliKernelV2Export.es_Trace.cons _ ActE P (expFromDao s0) (expFromDao m0) (expFromDao t0) a0 (listFromDao as0) hs0 ih) h

theorem reachIff {A : Type u} {E : Type v} {Env : Type w} {ActE : Type x}
    (P : DaoliKernelV2Export.es_Process (DaoliKernelV2Export.es_ExpState A E Env) ActE)
    (s t : DaoliKernelV2Export.es_ExpState A E Env) :
    DaoliKernelV2Export.es_Reach _ ActE P s t ↔
      Dao.Core.Kernel.Unfolding.Reach (procToDao P) (expToDao s) (expToDao t) :=
  ⟨fun h => DaoliKernelV2Export.Exists.rec (motive := fun _ => Dao.Core.Kernel.Unfolding.Reach (procToDao P) (expToDao s) (expToDao t))
     (fun as htr => Exists.intro (listToDao as) (traceToDao P htr)) h,
   fun h => Exists.rec (motive := fun _ => DaoliKernelV2Export.es_Reach _ ActE P s t)
     (fun as htr =>
       DaoliKernelV2Export.Exists.intro _ _ (listFromDao as)
         (eqSubst (p := fun y => DaoliKernelV2Export.es_Trace _ ActE P s (listFromDao as) y) (expLeftInv t)
           (eqSubst (p := fun y => DaoliKernelV2Export.es_Trace _ ActE P y (listFromDao as) (expFromDao (expToDao t)))
             (expLeftInv s) (traceFromDao P htr)))) h⟩

theorem autoSwapIff {A : Type u} {E : Type v} {Env : Type w} {ActE : Type x}
    (P : DaoliKernelV2Export.es_Process (DaoliKernelV2Export.es_ExpState A E Env) ActE) :
    DaoliKernelV2Export.Exists (DaoliKernelV2Export.es_ProcessAuto _ ActE P)
      (fun phi => DaoliKernelV2Export.Eq _ (DaoliKernelV2Export.es_pa_fwd _ ActE P phi)
        (DaoliKernelV2Export.es_swapLift A E Env)) ↔
    Exists (fun φ : Dao.Core.Structure.EncounterSediment.ProcessAuto (procToDao P) =>
      φ.fwd = Dao.Core.Structure.EncounterSediment.swapLift) :=
  ⟨fun h =>
    DaoliKernelV2Export.Exists.rec (motive := fun _ => ∃ φ : Dao.Core.Structure.EncounterSediment.ProcessAuto (procToDao P), φ.fwd = Dao.Core.Structure.EncounterSediment.swapLift)
      (fun phi hfwd =>
        DaoliKernelV2Export.es_ProcessAuto.rec
          (motive := fun phi0 =>
            DaoliKernelV2Export.Eq _ (DaoliKernelV2Export.es_pa_fwd _ ActE P phi0) (DaoliKernelV2Export.es_swapLift A E Env) →
            ∃ φ : Dao.Core.Structure.EncounterSediment.ProcessAuto (procToDao P), φ.fwd = Dao.Core.Structure.EncounterSediment.swapLift)
          (fun _fwd _inv actFwd actInv _li _ri al ar stepIff hf =>
            let hSt : ∀ s a t,
                DaoliKernelV2Export.And
                  (DaoliKernelV2Export.es_pstep _ ActE P (DaoliKernelV2Export.es_swapLift A E Env s) (actFwd a) (DaoliKernelV2Export.es_swapLift A E Env t) →
                   DaoliKernelV2Export.es_pstep _ ActE P s a t)
                  (DaoliKernelV2Export.es_pstep _ ActE P s a t →
                   DaoliKernelV2Export.es_pstep _ ActE P (DaoliKernelV2Export.es_swapLift A E Env s) (actFwd a) (DaoliKernelV2Export.es_swapLift A E Env t)) :=
              Eq.rec (motive := fun f0 _ =>
                ∀ s a t,
                  DaoliKernelV2Export.And
                    (DaoliKernelV2Export.es_pstep _ ActE P (f0 s) (actFwd a) (f0 t) → DaoliKernelV2Export.es_pstep _ ActE P s a t)
                    (DaoliKernelV2Export.es_pstep _ ActE P s a t → DaoliKernelV2Export.es_pstep _ ActE P (f0 s) (actFwd a) (f0 t)))
                stepIff ((eqIff _ _).mp hf)
            Exists.intro
              { fwd := Dao.Core.Structure.EncounterSediment.swapLift
                inv := Dao.Core.Structure.EncounterSediment.swapLift
                actFwd := actFwd
                actInv := actInv
                leftInv := fun _ => Eq.refl _
                rightInv := fun _ => Eq.refl _
                actLeft := fun a => (eqIff _ _).mp (al a)
                actRight := fun a => (eqIff _ _).mp (ar a)
                stepIff := fun s a t => (wenIff (iffRefl _) (iffRefl _)).mp (hSt (expFromDao s) a (expFromDao t)) }
              (Eq.refl _)) phi hfwd) h,
   fun h =>
    Exists.rec (motive := fun _ => DaoliKernelV2Export.Exists _ _)
      (fun φ hfwd =>
        Dao.Core.Structure.EncounterSediment.ProcessAuto.rec
          (motive := fun φ0 => φ0.fwd = Dao.Core.Structure.EncounterSediment.swapLift → DaoliKernelV2Export.Exists _ _)
          (fun _fwd _inv actFwd actInv _li _ri al ar stepIff hf =>
            let hSt : ∀ s a t,
                (procToDao P).step (Dao.Core.Structure.EncounterSediment.swapLift s) (actFwd a)
                  (Dao.Core.Structure.EncounterSediment.swapLift t) ↔ (procToDao P).step s a t :=
              Eq.rec (motive := fun f0 _ =>
                ∀ s a t, (procToDao P).step (f0 s) (actFwd a) (f0 t) ↔ (procToDao P).step s a t)
                stepIff hf
            DaoliKernelV2Export.Exists.intro _ _
              (DaoliKernelV2Export.es_ProcessAuto.mk _ ActE P
                (DaoliKernelV2Export.es_swapLift A E Env) (DaoliKernelV2Export.es_swapLift A E Env)
                actFwd actInv
                (fun s => (eqIff _ _).mpr (swapLiftInvol s)) (fun s => (eqIff _ _).mpr (swapLiftInvol s))
                (fun a => (eqIff _ _).mpr (al a)) (fun a => (eqIff _ _).mpr (ar a))
                (fun s a t =>
                  let h1 := hSt (expToDao s) a (expToDao t)
                  let hsL : DaoliKernelV2Export.es_pstep _ ActE P (expFromDao (Dao.Core.Structure.EncounterSediment.swapLift (expToDao s))) (actFwd a)
                      (expFromDao (Dao.Core.Structure.EncounterSediment.swapLift (expToDao t))) ↔
                      DaoliKernelV2Export.es_pstep _ ActE P (DaoliKernelV2Export.es_swapLift A E Env s) (actFwd a) (DaoliKernelV2Export.es_swapLift A E Env t) :=
                    ⟨fun x => eqSubst (p := fun y => DaoliKernelV2Export.es_pstep _ ActE P (DaoliKernelV2Export.es_swapLift A E Env s) (actFwd a) y)
                       (eqCongrArg (DaoliKernelV2Export.es_swapLift A E Env) (expLeftInv t))
                       (eqSubst (p := fun y => DaoliKernelV2Export.es_pstep _ ActE P y (actFwd a) (DaoliKernelV2Export.es_swapLift A E Env (expFromDao (expToDao t))))
                         (eqCongrArg (DaoliKernelV2Export.es_swapLift A E Env) (expLeftInv s)) x),
                     fun x => eqSubst (p := fun y => DaoliKernelV2Export.es_pstep _ ActE P (DaoliKernelV2Export.es_swapLift A E Env (expFromDao (expToDao s))) (actFwd a) y)
                       (eqSymm (eqCongrArg (DaoliKernelV2Export.es_swapLift A E Env) (expLeftInv t)))
                       (eqSubst (p := fun y => DaoliKernelV2Export.es_pstep _ ActE P y (actFwd a) (DaoliKernelV2Export.es_swapLift A E Env t))
                         (eqSymm (eqCongrArg (DaoliKernelV2Export.es_swapLift A E Env) (expLeftInv s))) x)⟩
                  let hsR : DaoliKernelV2Export.es_pstep _ ActE P (expFromDao (expToDao s)) a (expFromDao (expToDao t)) ↔
                      DaoliKernelV2Export.es_pstep _ ActE P s a t :=
                    ⟨fun x => eqSubst (p := fun y => DaoliKernelV2Export.es_pstep _ ActE P s a y) (expLeftInv t)
                       (eqSubst (p := fun y => DaoliKernelV2Export.es_pstep _ ActE P y a (expFromDao (expToDao t))) (expLeftInv s) x),
                     fun x => eqSubst (p := fun y => DaoliKernelV2Export.es_pstep _ ActE P (expFromDao (expToDao s)) a y) (eqSymm (expLeftInv t))
                       (eqSubst (p := fun y => DaoliKernelV2Export.es_pstep _ ActE P y a t) (eqSymm (expLeftInv s)) x)⟩
                  (wenIff hsL hsR).mpr h1))
              (DaoliKernelV2Export.Eq.refl _ _)) φ hfwd) h⟩

def dataBridges : List (Lean.Name × Lean.Name × Lean.Name) := [
  (``DaoliKernelV2Export.False, ``False, ``falseIff),
  (``DaoliKernelV2Export.Not, ``Not, ``notIff),
  (``DaoliKernelV2Export.Eq, ``Eq, ``eqIff),
  (``DaoliKernelV2Export.And, ``And, ``andIff),
  (``DaoliKernelV2Export.Or, ``Or, ``orIff),
  (``DaoliKernelV2Export.es_CanStep, ``Dao.Core.Kernel.JointKernel.CanStep, ``canStepIff),
  (``DaoliKernelV2Export.es_Reach, ``Dao.Core.Kernel.Unfolding.Reach, ``reachIff),
  (``DaoliKernelV2Export.es_ProcessAuto, ``Dao.Core.Structure.EncounterSediment.ProcessAuto, ``autoSwapIff)]

end ScaleExpansion

namespace ScaleExpansionBridge

open WenBridges.General.EncounterSediment.ScaleExpansion
open WenCone.es_scale_expansion_breaks_local_parasite

namespace WenEntry

def hSep {A : Type u} {E : Type v} {Env : Type w} {ActE : Type x}
    (P_exp : @DaoliKernelV2Export.es_Process.{max (max u v) w, x} (DaoliKernelV2Export.es_ExpState.{u, v, w} A E Env) ActE)
    (w0 : DaoliKernelV2Export.es_ExpState.{u, v, w} A E Env) : Prop :=
  DaoliKernelV2Export.Or
    (DaoliKernelV2Export.And
      (@DaoliKernelV2Export.es_CanStep.{max (max u v) w, x} (DaoliKernelV2Export.es_ExpState.{u, v, w} A E Env) ActE P_exp w0)
      (DaoliKernelV2Export.Not (@DaoliKernelV2Export.es_CanStep.{max (max u v) w, x} (DaoliKernelV2Export.es_ExpState.{u, v, w} A E Env) ActE P_exp (DaoliKernelV2Export.es_swapLift.{u, v, w} A E Env w0))))
    (@DaoliKernelV2Export.Exists.{max ((max (max u v) w) + 1) 1} (DaoliKernelV2Export.es_ExpState.{u, v, w} A E Env → Prop) (fun T =>
      DaoliKernelV2Export.And
        (∀ s, DaoliKernelV2Export.And
          (T (DaoliKernelV2Export.es_swapLift.{u, v, w} A E Env s) → T s)
          (T s → T (DaoliKernelV2Export.es_swapLift.{u, v, w} A E Env s)))
        (DaoliKernelV2Export.And
          (@DaoliKernelV2Export.Exists.{(max (max u v) w) + 1} (DaoliKernelV2Export.es_ExpState.{u, v, w} A E Env) (fun s' =>
            DaoliKernelV2Export.And (@DaoliKernelV2Export.es_Reach.{max (max u v) w, x} (DaoliKernelV2Export.es_ExpState.{u, v, w} A E Env) ActE P_exp w0 s') (T s')))
          (DaoliKernelV2Export.Not (@DaoliKernelV2Export.Exists.{(max (max u v) w) + 1} (DaoliKernelV2Export.es_ExpState.{u, v, w} A E Env) (fun s' =>
            DaoliKernelV2Export.And
              (@DaoliKernelV2Export.es_Reach.{max (max u v) w, x} (DaoliKernelV2Export.es_ExpState.{u, v, w} A E Env) ActE P_exp (DaoliKernelV2Export.es_swapLift.{u, v, w} A E Env w0) s') (T s')))))))

def conclusion {A : Type u} {E : Type v} {Env : Type w} {ActE : Type x}
    (P_exp : @DaoliKernelV2Export.es_Process.{max (max u v) w, x} (DaoliKernelV2Export.es_ExpState.{u, v, w} A E Env) ActE) : Prop :=
  DaoliKernelV2Export.Not (@DaoliKernelV2Export.Exists.{(max (max (max u v) w) x) + 1}
    (@DaoliKernelV2Export.es_ProcessAuto.{max (max u v) w, x} (DaoliKernelV2Export.es_ExpState.{u, v, w} A E Env) ActE P_exp)
    (fun phi => @DaoliKernelV2Export.Eq.{(max (max u v) w) + 1}
      (DaoliKernelV2Export.es_ExpState.{u, v, w} A E Env → DaoliKernelV2Export.es_ExpState.{u, v, w} A E Env)
      (@DaoliKernelV2Export.es_pa_fwd.{max (max u v) w, x} (DaoliKernelV2Export.es_ExpState.{u, v, w} A E Env) ActE P_exp phi)
      (DaoliKernelV2Export.es_swapLift.{u, v, w} A E Env)))

end WenEntry

set_option linter.unusedVariables false in
def WenStatement.{w1, w2, w3, w4} : Prop :=
  ∀ (A : Type w1) (E : Type w2) (Env : Type w3) (ActE : Type w4)
    (P_exp : @DaoliKernelV2Export.es_Process.{max (max w1 w2) w3, w4} (DaoliKernelV2Export.es_ExpState.{w1, w2, w3} A E Env) ActE)
    (w0 : DaoliKernelV2Export.es_ExpState.{w1, w2, w3} A E Env)
    (hSep : WenEntry.hSep P_exp w0),
    WenEntry.conclusion P_exp

theorem wenStatementIsExport : WenStatement.{u, v, w, x} :=
  @DaoliKernelV2Export.es_scale_expansion_breaks_local_parasite

namespace DaoEntry

def hSep {A : Type u} {E : Type v} {Env : Type w} {ActE : Type x}
    (P_exp : Dao.Core.Kernel.Unfolding.Process ((A × E × E) × Env) ActE)
    (w0 : (A × E × E) × Env) : Prop :=
  (Dao.Core.Kernel.JointKernel.CanStep P_exp w0 ∧
   ¬ Dao.Core.Kernel.JointKernel.CanStep P_exp (Dao.Core.Structure.EncounterSediment.swapLift w0)) ∨
  Exists fun T : ((A × E × E) × Env) → Prop =>
    (∀ s, T (Dao.Core.Structure.EncounterSediment.swapLift s) ↔ T s) ∧
    (Exists fun s' => Dao.Core.Kernel.Unfolding.Reach P_exp w0 s' ∧ T s') ∧
    ¬ (Exists fun s' => Dao.Core.Kernel.Unfolding.Reach P_exp (Dao.Core.Structure.EncounterSediment.swapLift w0) s' ∧ T s')

def conclusion {A : Type u} {E : Type v} {Env : Type w} {ActE : Type x}
    (P_exp : Dao.Core.Kernel.Unfolding.Process ((A × E × E) × Env) ActE) : Prop :=
  ¬ Exists fun φ : Dao.Core.Structure.EncounterSediment.ProcessAuto P_exp =>
    φ.fwd = Dao.Core.Structure.EncounterSediment.swapLift

end DaoEntry

def DaoStatement.{w1, w2, w3, w4} : Prop :=
  ∀ {A : Type w1} {E : Type w2} {Env : Type w3} {ActE : Type w4}
    (P_exp : Dao.Core.Kernel.Unfolding.Process ((A × E × E) × Env) ActE)
    (w : (A × E × E) × Env),
    DaoEntry.hSep P_exp w →
    DaoEntry.conclusion P_exp

theorem daoStatementIsDao : DaoStatement.{u, v, w, x} :=
  @Dao.Core.Structure.EncounterSediment.scaleExpansionBreaksLocalParasite

section Substitutions
set_option linter.unusedVariables false

def sigmaA (A : Type u) (E : Type v) (Env : Type w) (ActE : Type x)
    (P_exp : @DaoliKernelV2Export.es_Process.{max (max u v) w, x} (DaoliKernelV2Export.es_ExpState.{u, v, w} A E Env) ActE)
    (w0 : DaoliKernelV2Export.es_ExpState.{u, v, w} A E Env) (hSep : WenEntry.hSep P_exp w0) : Type u := A
def sigmaE (A : Type u) (E : Type v) (Env : Type w) (ActE : Type x)
    (P_exp : @DaoliKernelV2Export.es_Process.{max (max u v) w, x} (DaoliKernelV2Export.es_ExpState.{u, v, w} A E Env) ActE)
    (w0 : DaoliKernelV2Export.es_ExpState.{u, v, w} A E Env) (hSep : WenEntry.hSep P_exp w0) : Type v := E
def sigmaEnv (A : Type u) (E : Type v) (Env : Type w) (ActE : Type x)
    (P_exp : @DaoliKernelV2Export.es_Process.{max (max u v) w, x} (DaoliKernelV2Export.es_ExpState.{u, v, w} A E Env) ActE)
    (w0 : DaoliKernelV2Export.es_ExpState.{u, v, w} A E Env) (hSep : WenEntry.hSep P_exp w0) : Type w := Env
def sigmaActE (A : Type u) (E : Type v) (Env : Type w) (ActE : Type x)
    (P_exp : @DaoliKernelV2Export.es_Process.{max (max u v) w, x} (DaoliKernelV2Export.es_ExpState.{u, v, w} A E Env) ActE)
    (w0 : DaoliKernelV2Export.es_ExpState.{u, v, w} A E Env) (hSep : WenEntry.hSep P_exp w0) : Type x := ActE
noncomputable def sigmaP (A : Type u) (E : Type v) (Env : Type w) (ActE : Type x)
    (P_exp : @DaoliKernelV2Export.es_Process.{max (max u v) w, x} (DaoliKernelV2Export.es_ExpState.{u, v, w} A E Env) ActE)
    (w0 : DaoliKernelV2Export.es_ExpState.{u, v, w} A E Env) (hSep : WenEntry.hSep P_exp w0) :
    Dao.Core.Kernel.Unfolding.Process ((A × E × E) × Env) ActE := procToDao P_exp
noncomputable def sigmaW (A : Type u) (E : Type v) (Env : Type w) (ActE : Type x)
    (P_exp : @DaoliKernelV2Export.es_Process.{max (max u v) w, x} (DaoliKernelV2Export.es_ExpState.{u, v, w} A E Env) ActE)
    (w0 : DaoliKernelV2Export.es_ExpState.{u, v, w} A E Env) (hSep : WenEntry.hSep P_exp w0) :
    (A × E × E) × Env := expToDao w0

theorem hSepGlue (A : Type u) (E : Type v) (Env : Type w) (ActE : Type x)
    (P_exp : @DaoliKernelV2Export.es_Process.{max (max u v) w, x} (DaoliKernelV2Export.es_ExpState.{u, v, w} A E Env) ActE)
    (w0 : DaoliKernelV2Export.es_ExpState.{u, v, w} A E Env) (hSep : WenEntry.hSep P_exp w0) :
    DaoEntry.hSep (sigmaP A E Env ActE P_exp w0 hSep) (sigmaW A E Env ActE P_exp w0 hSep) :=
  DaoliKernelV2Export.Or.rec (motive := fun _ => DaoEntry.hSep (procToDao P_exp) (expToDao w0))
    (fun hCS =>
      Or.inl ((andIff (canStepIff P_exp w0)
        (notIff (canStepIff P_exp (DaoliKernelV2Export.es_swapLift A E Env w0)))).mp hCS))
    (fun hR =>
      Or.inr (DaoliKernelV2Export.Exists.rec (motive := fun _ => Exists _)
        (fun T hT =>
          let hT' := (andIff (iffRefl _) (andIff (iffRefl _) (iffRefl _))).mp hT
          Exists.intro (fun s => T (expFromDao s))
            ⟨fun s => (wenIff (iffRefl _) (iffRefl _)).mp (hT'.1 (expFromDao s)),
             DaoliKernelV2Export.Exists.rec (motive := fun _ => ∃ s', Dao.Core.Kernel.Unfolding.Reach (procToDao P_exp) (expToDao w0) s' ∧ T (expFromDao s'))
               (fun s' hs' =>
                 let hp := (andIff (reachIff P_exp w0 s') (iffRefl _)).mp hs'
                 Exists.intro (expToDao s') ⟨hp.1, eqSubst (p := T) (eqSymm (expLeftInv s')) hp.2⟩) hT'.2.1,
             fun hBad =>
               Exists.rec (motive := fun _ => False)
                 (fun s' hs' =>
                   falseIff.mp (hT'.2.2 (DaoliKernelV2Export.Exists.intro _ _ (expFromDao s')
                     (DaoliKernelV2Export.And.intro _ _
                       ((reachIff P_exp (DaoliKernelV2Export.es_swapLift A E Env w0) (expFromDao s')).mpr hs'.1)
                       hs'.2)))) hBad⟩) hR)) hSep

theorem conclusionGlue (A : Type u) (E : Type v) (Env : Type w) (ActE : Type x)
    (P_exp : @DaoliKernelV2Export.es_Process.{max (max u v) w, x} (DaoliKernelV2Export.es_ExpState.{u, v, w} A E Env) ActE)
    (w0 : DaoliKernelV2Export.es_ExpState.{u, v, w} A E Env) (hSep : WenEntry.hSep P_exp w0)
    (hDao : DaoEntry.conclusion (sigmaP A E Env ActE P_exp w0 hSep)) :
    WenEntry.conclusion P_exp :=
  (notIff (autoSwapIff P_exp)).mpr hDao

end Substitutions

theorem wenFromDao : WenStatement.{u, v, w, x} :=
  fun A E Env ActE P_exp w0 hSep =>
    conclusionGlue A E Env ActE P_exp w0 hSep
      (@Dao.Core.Structure.EncounterSediment.scaleExpansionBreaksLocalParasite
        (sigmaA A E Env ActE P_exp w0 hSep) (sigmaE A E Env ActE P_exp w0 hSep)
        (sigmaEnv A E Env ActE P_exp w0 hSep) (sigmaActE A E Env ActE P_exp w0 hSep)
        (sigmaP A E Env ActE P_exp w0 hSep) (sigmaW A E Env ActE P_exp w0 hSep)
        (hSepGlue A E Env ActE P_exp w0 hSep))

theorem daoFromWen : DaoStatement.{u, v, w, x} :=
  fun {A E Env ActE} P_exp w hSep =>
    let Pw := procFromDao P_exp
    let hSepW : WenEntry.hSep Pw (expFromDao w) :=
      Or.rec (motive := fun _ => WenEntry.hSep Pw (expFromDao w))
        (fun hCS =>
          DaoliKernelV2Export.Or.inl _ _
            ((andIff (canStepIff Pw (expFromDao w))
              (notIff (canStepIff Pw (DaoliKernelV2Export.es_swapLift A E Env (expFromDao w))))).mpr hCS))
        (fun hR =>
          DaoliKernelV2Export.Or.inr _ _
            (Exists.rec (motive := fun _ => DaoliKernelV2Export.Exists _ _)
              (fun T hT =>
                DaoliKernelV2Export.Exists.intro _ _ (fun s => T (expToDao s))
                  (DaoliKernelV2Export.And.intro _ _
                    (fun s => (wenIff (iffRefl _) (iffRefl _)).mpr (hT.1 (expToDao s)))
                    (DaoliKernelV2Export.And.intro _ _
                      (Exists.rec (motive := fun _ => DaoliKernelV2Export.Exists _ _)
                        (fun s' hs' =>
                          DaoliKernelV2Export.Exists.intro _ _ (expFromDao s')
                            (DaoliKernelV2Export.And.intro _ _
                              ((reachIff Pw (expFromDao w) (expFromDao s')).mpr hs'.1) hs'.2)) hT.2.1)
                      (fun hBad =>
                        falseIff.mpr (hT.2.2
                          (DaoliKernelV2Export.Exists.rec (motive := fun _ => ∃ s', Dao.Core.Kernel.Unfolding.Reach P_exp (Dao.Core.Structure.EncounterSediment.swapLift w) s' ∧ T s')
                            (fun s' hs' =>
                              let hp := (andIff (reachIff Pw (DaoliKernelV2Export.es_swapLift A E Env (expFromDao w)) s') (iffRefl _)).mp hs'
                              Exists.intro (expToDao s') hp) hBad)))))) hR)) hSep
    (notIff (autoSwapIff Pw)).mp
      (DaoliKernelV2Export.es_scale_expansion_breaks_local_parasite A E Env ActE Pw (expFromDao w) hSepW)

def spec : Guard.Spec where
  id := "es_scale_expansion_breaks_local_parasite"
  wenZh := "扩尺破局部寄生"
  wenEn := "es_scale_expansion_breaks_local_parasite"
  wenUnit := "DAO-ENCOUNTER-SEDIMENT-D"
  wenFile := "wen/examples/general/canon/09_encounter_sediment.gwen"
  wenThm := ``DaoliKernelV2Export.es_scale_expansion_breaks_local_parasite
  daoThm := ``Dao.Core.Structure.EncounterSediment.scaleExpansionBreaksLocalParasite
  daoFile := "formal/Dao/Core/Structure/EncounterSediment.lean"
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  dataBridges := ScaleExpansion.dataBridges
  helpers := [``iffRefl, ``eqSymm, ``eqSubst, ``wenIff,
    ``listToDao, ``listFromDao, ``expToDao, ``expFromDao, ``expLeftInv, ``swapLiftInvol,
    ``procToDao, ``procFromDao, ``traceToDao, ``traceFromDao]
  wenFromDao := ``wenFromDao
  daoFromWen := ``daoFromWen
  grade := "c"
  relation := "instance"
  specialised := "exact bidirectional EncounterSediment.scaleExpansionBreaksLocalParasite over Process/Trace/Reach/ProcessAuto bijections (Eq.rec on φ.fwd avoids funext)"
  wenSide := [
    { sort := "carrier", index := 0, name := "A" },
    { sort := "carrier", index := 1, name := "E" },
    { sort := "carrier", index := 2, name := "Env" },
    { sort := "carrier", index := 3, name := "ActE" },
    { sort := "carrier", index := 4, name := "P_exp" },
    { sort := "carrier", index := 5, name := "w0" },
    { sort := "premise", index := 6, name := "hSep", entry := ``WenEntry.hSep },
    { sort := "conclusion", index := 7, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "carrier", index := 0, name := "A", glue := ``sigmaA },
    { sort := "carrier", index := 1, name := "E", glue := ``sigmaE },
    { sort := "carrier", index := 2, name := "Env", glue := ``sigmaEnv },
    { sort := "carrier", index := 3, name := "ActE", glue := ``sigmaActE },
    { sort := "carrier", index := 4, name := "P_exp", glue := ``sigmaP },
    { sort := "carrier", index := 5, name := "w", glue := ``sigmaW },
    { sort := "premise", index := 6, name := "hSep", entry := ``DaoEntry.hSep, glue := ``hSepGlue },
    { sort := "conclusion", index := 7, name := "conclusion", entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]

#eval Guard.run spec `WenBridges.General.EncounterSediment.ScaleExpansionBridge
#print axioms wenFromDao
#print axioms daoFromWen

end ScaleExpansionBridge

end WenBridges.General.EncounterSediment
