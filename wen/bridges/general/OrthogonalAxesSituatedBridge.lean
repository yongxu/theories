import WenBridges.General.Common
import Dao.Core.Communication.AsyncInterleaving
import Dao.Core.Extensions.StrategicMultiAgent
import Dao.Core.Extensions.SituatedProjection

/-!
# General Bridges: `canon/10_orthogonal_axes_and_situated.gwen` ↔ Class 7 / Class 8 / `SituatedProjection`

Seven zero-axiom (`#[]`), bidirectionally transported (`direction: both`) bridges covering
both orthogonal obstruction axes (Class 7 `AsyncInterleaving`, Class 8 `StrategicMultiAgent`)
and `SituatedProjection`:

1. `马迹保终态|oa7_trace_equiv_preserves_final_state` ↔ `Dao.Core.Communication.AsyncInterleaving.traceEquivPreservesFinalState`
2. `马迹保永活|oa7_trace_equiv_preserves_viability` ↔ `Dao.Core.Communication.AsyncInterleaving.traceEquivPreservesViability`
3. `强均单调|oa8_k_coalition_strong_eq_mono` ↔ `Dao.Core.Extensions.StrategicMultiAgent.kCoalitionStrongEqMono`
4. `一盟强均充要纳什|oa8_k_coalition_strong_eq_one_iff_pure_nash` ↔ `Dao.Core.Extensions.StrategicMultiAgent.kCoalitionStrongEqOneIffPureNash`
5. `承证充要极大钻|oa9_bearer_witness_iff_gfp_diamond` ↔ `Dao.Core.Extensions.SituatedProjection.bearerWitnessIffGfpDiamond`
6. `定续承证充要永活|oa9_bearer_witness_iff_viable_of_det_serial` ↔ `Dao.Core.Extensions.SituatedProjection.bearerWitnessIffViableOfDetSerial`
7. `独世前分盲真警|oa9_monist_prefix_split_blinds_sound_alarm` ↔ `Dao.Core.Extensions.SituatedProjection.monistPrefixSplitBlindsSoundAlarm`

Strictly `#[]` zero axioms, zero `propext`/`funext`/`Classical`/`simp`, zero outside theorem
dependencies in glue or helpers.
-/

namespace WenBridges.General.OrthogonalAxesSituated

open WenBridges.General

universe u v w

/-! ## Shared pure-constructor helpers (zero Init theorem imports) -/

theorem notIffOfIff {a b : Prop} (h : a ↔ b) : (¬ a) ↔ (¬ b) :=
  ⟨fun na hb => na (h.mpr hb), fun nb ha => nb (h.mp ha)⟩

theorem andCongr {a b c d : Prop} (h1 : a ↔ c) (h2 : b ↔ d) : (a ∧ b) ↔ (c ∧ d) :=
  ⟨fun h => And.rec (motive := fun _ => c ∧ d) (fun ha hb => And.intro (h1.mp ha) (h2.mp hb)) h,
   fun h => And.rec (motive := fun _ => a ∧ b) (fun hc hd => And.intro (h1.mpr hc) (h2.mpr hd)) h⟩

theorem existsCongr {α : Sort u} {P Q : α → Prop} (h : ∀ a, P a ↔ Q a) :
    (Exists P) ↔ (Exists Q) :=
  ⟨fun ex => Exists.rec (motive := fun _ => Exists Q) (fun a pa => Exists.intro a ((h a).mp pa)) ex,
   fun ex => Exists.rec (motive := fun _ => Exists P) (fun a qa => Exists.intro a ((h a).mpr qa)) ex⟩

theorem natZeroAdd : ∀ b, Nat.add Nat.zero b = b
  | Nat.zero => Eq.refl Nat.zero
  | Nat.succ b => eqCongrArg Nat.succ (natZeroAdd b)

theorem natSuccAdd (a : Nat) : ∀ b, Nat.add (Nat.succ a) b = Nat.succ (Nat.add a b)
  | Nat.zero => Eq.refl (Nat.succ a)
  | Nat.succ b => eqCongrArg Nat.succ (natSuccAdd a b)

theorem leAddRight (m : Nat) : ∀ k : Nat, Nat.le m (Nat.add m k)
  | Nat.zero => Nat.le.refl
  | Nat.succ k => Nat.le.step (leAddRight m k)

theorem leSubExists {a b : Nat} (h : Nat.le a b) : ∃ k, Nat.add a k = b :=
  Nat.le.rec (motive := fun b0 _ => ∃ k, Nat.add a k = b0)
    (Exists.intro Nat.zero (Eq.refl a))
    (fun _ ih =>
      Exists.rec (motive := fun _ => ∃ k, Nat.add a k = Nat.succ _)
        (fun k hk => Exists.intro (Nat.succ k) (eqCongrArg Nat.succ hk)) ih) h

/-! ## 1. `马迹保终态|oa7_trace_equiv_preserves_final_state` ↔ `AsyncInterleaving.traceEquivPreservesFinalState` -/

namespace TraceEquivFinalState

open WenCone.oa7_trace_equiv_preserves_final_state

theorem falseIff : DaoliKernelV2Export.False ↔ False :=
  ⟨fun h => DaoliKernelV2Export.False.rec (motive := fun _ => False) h,
   fun h => False.rec (motive := fun _ => DaoliKernelV2Export.False) h⟩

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

def boolToDao : DaoliKernelV2Export.Bool → Bool
  | .true => true
  | .false => false

def boolFromDao : Bool → DaoliKernelV2Export.Bool
  | true => .true
  | false => .false

theorem boolLeftInv : ∀ b, boolFromDao (boolToDao b) = b
  | .true => Eq.refl _
  | .false => Eq.refl _

theorem boolRightInv : ∀ b, boolToDao (boolFromDao b) = b
  | true => Eq.refl _
  | false => Eq.refl _

theorem boolEqTrueIff (b : DaoliKernelV2Export.Bool) :
    DaoliKernelV2Export.Eq DaoliKernelV2Export.Bool b .true ↔ boolToDao b = true :=
  ⟨fun h => eqCongrArg boolToDao ((eqIff b .true).mp h),
   fun h => (eqIff b .true).mpr (eqTrans (eqSymm (boolLeftInv b)) (eqCongrArg boolFromDao h))⟩

theorem boolEqFalseIff (b : DaoliKernelV2Export.Bool) :
    DaoliKernelV2Export.Eq DaoliKernelV2Export.Bool b .false ↔ boolToDao b = false :=
  ⟨fun h => eqCongrArg boolToDao ((eqIff b .false).mp h),
   fun h => (eqIff b .false).mpr (eqTrans (eqSymm (boolLeftInv b)) (eqCongrArg boolFromDao h))⟩

def listToDao {α : Type u} : DaoliKernelV2Export.oa7_List α → List α
  | .nil _ => []
  | .cons _ hd tl => hd :: listToDao tl

def listFromDao {α : Type u} : List α → DaoliKernelV2Export.oa7_List α
  | [] => .nil α
  | hd :: tl => .cons α hd (listFromDao tl)

theorem listLeftInv {α : Type u} : ∀ l : DaoliKernelV2Export.oa7_List α, listFromDao (listToDao l) = l
  | .nil _ => Eq.refl _
  | .cons _ hd tl => eqCongrArg (DaoliKernelV2Export.oa7_List.cons α hd) (listLeftInv tl)

theorem listRightInv {α : Type u} : ∀ l : List α, listToDao (listFromDao l) = l
  | [] => Eq.refl []
  | hd :: tl => eqCongrArg (List.cons hd) (listRightInv tl)

theorem appendToDao {α : Type u} : ∀ (xs ys : DaoliKernelV2Export.oa7_List α),
    listToDao (DaoliKernelV2Export.oa7_append α xs ys) = listToDao xs ++ listToDao ys
  | .nil _, _ => Eq.refl _
  | .cons _ hd tl, ys => eqCongrArg (List.cons hd) (appendToDao tl ys)

theorem appendFromDao {α : Type u} : ∀ (xs ys : List α),
    listFromDao (xs ++ ys) = DaoliKernelV2Export.oa7_append α (listFromDao xs) (listFromDao ys)
  | [], _ => Eq.refl _
  | hd :: tl, ys => eqCongrArg (DaoliKernelV2Export.oa7_List.cons α hd) (appendFromDao tl ys)

noncomputable def faToDao {Chan : Type u} {Val : Type v}
    (a : DaoliKernelV2Export.oa7_FramedAction Chan Val) :
    Dao.Core.Structure.CausalPoset.FramedAction Chan Val :=
  DaoliKernelV2Export.oa7_FramedAction.rec
    (motive := fun _ => Dao.Core.Structure.CausalPoset.FramedAction Chan Val)
    (fun rm wm ex wo ro =>
      { readMem := fun c => boolToDao (rm c)
        writeMem := fun c => boolToDao (wm c)
        exec := ex
        writesOnly := fun σ c hw => (eqIff _ _).mp (wo σ c ((boolEqFalseIff (wm c)).mpr hw))
        readsOnly := fun σ₁ σ₂ hr c hw =>
          (eqIff _ _).mp (ro σ₁ σ₂
            (fun r hrr => (eqIff _ _).mpr (hr r ((boolEqTrueIff (rm r)).mp hrr)))
            c ((boolEqTrueIff (wm c)).mpr hw)) })
    a

def faFromDao {Chan : Type u} {Val : Type v}
    (a : Dao.Core.Structure.CausalPoset.FramedAction Chan Val) :
    DaoliKernelV2Export.oa7_FramedAction Chan Val :=
  DaoliKernelV2Export.oa7_FramedAction.mk Chan Val
    (fun c => boolFromDao (a.readMem c))
    (fun c => boolFromDao (a.writeMem c))
    a.exec
    (fun σ c hw => (eqIff _ _).mpr (a.writesOnly σ c (eqTrans (eqSymm (boolRightInv _)) ((boolEqFalseIff _).mp hw))))
    (fun σ₁ σ₂ hr c hw =>
      (eqIff _ _).mpr (a.readsOnly σ₁ σ₂
        (fun r hrr => (eqIff _ _).mp (hr r ((boolEqTrueIff _).mpr (eqTrans (boolRightInv _) hrr))))
        c (eqTrans (eqSymm (boolRightInv _)) ((boolEqTrueIff _).mp hw))))

theorem faReadMemToDao {Chan : Type u} {Val : Type v}
    (a : DaoliKernelV2Export.oa7_FramedAction Chan Val) (c : Chan) :
    (faToDao a).readMem c = boolToDao (DaoliKernelV2Export.oa7_fa_readMem Chan Val a c) :=
  DaoliKernelV2Export.oa7_FramedAction.rec
    (motive := fun x => (faToDao x).readMem c = boolToDao (DaoliKernelV2Export.oa7_fa_readMem Chan Val x c))
    (fun _ _ _ _ _ => Eq.refl _) a

theorem faWriteMemToDao {Chan : Type u} {Val : Type v}
    (a : DaoliKernelV2Export.oa7_FramedAction Chan Val) (c : Chan) :
    (faToDao a).writeMem c = boolToDao (DaoliKernelV2Export.oa7_fa_writeMem Chan Val a c) :=
  DaoliKernelV2Export.oa7_FramedAction.rec
    (motive := fun x => (faToDao x).writeMem c = boolToDao (DaoliKernelV2Export.oa7_fa_writeMem Chan Val x c))
    (fun _ _ _ _ _ => Eq.refl _) a

theorem faExecToDao {Chan : Type u} {Val : Type v}
    (a : DaoliKernelV2Export.oa7_FramedAction Chan Val) (σ : Chan → Val) (c : Chan) :
    (faToDao a).exec σ c = DaoliKernelV2Export.oa7_fa_exec Chan Val a σ c :=
  DaoliKernelV2Export.oa7_FramedAction.rec
    (motive := fun x => (faToDao x).exec σ c = DaoliKernelV2Export.oa7_fa_exec Chan Val x σ c)
    (fun _ _ _ _ _ => Eq.refl _) a

theorem faReadMemFromDao {Chan : Type u} {Val : Type v}
    (a : Dao.Core.Structure.CausalPoset.FramedAction Chan Val) (c : Chan) :
    boolToDao (DaoliKernelV2Export.oa7_fa_readMem Chan Val (faFromDao a) c) = a.readMem c :=
  boolRightInv (a.readMem c)

theorem faWriteMemFromDao {Chan : Type u} {Val : Type v}
    (a : Dao.Core.Structure.CausalPoset.FramedAction Chan Val) (c : Chan) :
    boolToDao (DaoliKernelV2Export.oa7_fa_writeMem Chan Val (faFromDao a) c) = a.writeMem c :=
  boolRightInv (a.writeMem c)

theorem faExecFromDao {Chan : Type u} {Val : Type v}
    (a : Dao.Core.Structure.CausalPoset.FramedAction Chan Val) (σ : Chan → Val) (c : Chan) :
    DaoliKernelV2Export.oa7_fa_exec Chan Val (faFromDao a) σ c = a.exec σ c :=
  Eq.refl _

theorem stateEqIff {Chan : Type u} {Val : Type v} (σ₁ σ₂ : Chan → Val) :
    DaoliKernelV2Export.oa7_StateEq Chan Val σ₁ σ₂ ↔
      Dao.Core.Communication.AsyncInterleaving.StateEq σ₁ σ₂ :=
  ⟨fun h c => (eqIff _ _).mp (h c), fun h c => (eqIff _ _).mpr (h c)⟩

theorem spacelikeToDao {Chan : Type u} {Val : Type v}
    (a₁ a₂ : DaoliKernelV2Export.oa7_FramedAction Chan Val) :
    DaoliKernelV2Export.oa7_SpacelikeActions Chan Val a₁ a₂ →
      Dao.Core.Structure.CausalPoset.SpacelikeActions (faToDao a₁) (faToDao a₂) :=
  fun h =>
    DaoliKernelV2Export.And.rec
      (motive := fun _ => Dao.Core.Structure.CausalPoset.SpacelikeActions (faToDao a₁) (faToDao a₂))
      (fun h1 h23 =>
        DaoliKernelV2Export.And.rec
          (motive := fun _ => Dao.Core.Structure.CausalPoset.SpacelikeActions (faToDao a₁) (faToDao a₂))
          (fun h2 h3 =>
            ⟨fun c hw1 hw2 => falseIff.mp (h1 c
               ((boolEqTrueIff _).mpr (eqTrans (eqSymm (faWriteMemToDao a₁ c)) hw1))
               ((boolEqTrueIff _).mpr (eqTrans (eqSymm (faWriteMemToDao a₂ c)) hw2))),
             fun c hw1 hr2 => falseIff.mp (h2 c
               ((boolEqTrueIff _).mpr (eqTrans (eqSymm (faWriteMemToDao a₁ c)) hw1))
               ((boolEqTrueIff _).mpr (eqTrans (eqSymm (faReadMemToDao a₂ c)) hr2))),
             fun c hw2 hr1 => falseIff.mp (h3 c
               ((boolEqTrueIff _).mpr (eqTrans (eqSymm (faWriteMemToDao a₂ c)) hw2))
               ((boolEqTrueIff _).mpr (eqTrans (eqSymm (faReadMemToDao a₁ c)) hr1)))⟩)
          h23)
      h

theorem spacelikeFromDao {Chan : Type u} {Val : Type v}
    (a₁ a₂ : Dao.Core.Structure.CausalPoset.FramedAction Chan Val) :
    Dao.Core.Structure.CausalPoset.SpacelikeActions a₁ a₂ →
      DaoliKernelV2Export.oa7_SpacelikeActions Chan Val (faFromDao a₁) (faFromDao a₂) :=
  fun h =>
    DaoliKernelV2Export.And.intro _ _
      (fun c hw1 hw2 => falseIff.mpr (h.1 c
        (eqTrans (eqSymm (faWriteMemFromDao a₁ c)) ((boolEqTrueIff _).mp hw1))
        (eqTrans (eqSymm (faWriteMemFromDao a₂ c)) ((boolEqTrueIff _).mp hw2))))
      (DaoliKernelV2Export.And.intro _ _
        (fun c hw1 hr2 => falseIff.mpr (h.2.1 c
          (eqTrans (eqSymm (faWriteMemFromDao a₁ c)) ((boolEqTrueIff _).mp hw1))
          (eqTrans (eqSymm (faReadMemFromDao a₂ c)) ((boolEqTrueIff _).mp hr2))))
        (fun c hw2 hr1 => falseIff.mpr (h.2.2 c
          (eqTrans (eqSymm (faWriteMemFromDao a₂ c)) ((boolEqTrueIff _).mp hw2))
          (eqTrans (eqSymm (faReadMemFromDao a₁ c)) ((boolEqTrueIff _).mp hr1)))))

theorem traceToDao {Chan : Type u} {Val : Type v} {Ev : Type w}
    (act : Ev → DaoliKernelV2Export.oa7_FramedAction Chan Val)
    {s t : Chan → Val} {ws : DaoliKernelV2Export.oa7_List Ev}
    (hT : DaoliKernelV2Export.oa7_Trace (Chan → Val) Ev
      (DaoliKernelV2Export.oa7_framedProcess Chan Val Ev act) s ws t) :
    Dao.Core.Kernel.Unfolding.Trace
      (Dao.Core.Communication.AsyncInterleaving.framedProcess (fun e => faToDao (act e)))
      s (listToDao ws) t :=
  @DaoliKernelV2Export.oa7_Trace.rec (Chan → Val) Ev
    (DaoliKernelV2Export.oa7_framedProcess Chan Val Ev act)
    (fun s0 ws0 t0 _ =>
      Dao.Core.Kernel.Unfolding.Trace
        (Dao.Core.Communication.AsyncInterleaving.framedProcess (fun e => faToDao (act e)))
        s0 (listToDao ws0) t0)
    (fun s0 => Dao.Core.Kernel.Unfolding.Trace.nil s0)
    (fun s0 _m0 _t0 e _es hs _hr ih =>
      Dao.Core.Kernel.Unfolding.Trace.cons
        (fun c => eqTrans ((eqIff _ _).mp (hs c)) (eqSymm (faExecToDao (act e) s0 c)))
        ih)
    s ws t hT

theorem traceFromDao {Chan : Type u} {Val : Type v} {Ev : Type w}
    (act : Ev → Dao.Core.Structure.CausalPoset.FramedAction Chan Val)
    {s t : Chan → Val} {ws : List Ev}
    (hT : Dao.Core.Kernel.Unfolding.Trace
      (Dao.Core.Communication.AsyncInterleaving.framedProcess act) s ws t) :
    DaoliKernelV2Export.oa7_Trace (Chan → Val) Ev
      (DaoliKernelV2Export.oa7_framedProcess Chan Val Ev (fun e => faFromDao (act e)))
      s (listFromDao ws) t :=
  @Dao.Core.Kernel.Unfolding.Trace.rec (Chan → Val) Ev
    (Dao.Core.Communication.AsyncInterleaving.framedProcess act)
    (fun s0 ws0 t0 _ =>
      DaoliKernelV2Export.oa7_Trace (Chan → Val) Ev
        (DaoliKernelV2Export.oa7_framedProcess Chan Val Ev (fun e => faFromDao (act e)))
        s0 (listFromDao ws0) t0)
    (fun s0 => DaoliKernelV2Export.oa7_Trace.nil _ _ _ s0)
    (fun {s0 m0 t0 e es} hs _hr ih =>
      DaoliKernelV2Export.oa7_Trace.cons _ _ _ s0 m0 t0 e (listFromDao es)
        (fun c => (eqIff _ _).mpr (eqTrans (hs c) (eqSymm (faExecFromDao (act e) s0 c))))
        ih)
    s ws t hT

theorem traceEquivToDao {Chan : Type u} {Val : Type v} {Ev : Type w}
    (act : Ev → DaoliKernelV2Export.oa7_FramedAction Chan Val)
    {w₁ w₂ : DaoliKernelV2Export.oa7_List Ev}
    (hEqv : DaoliKernelV2Export.oa7_TraceEquiv Ev
      (fun a b => DaoliKernelV2Export.oa7_SpacelikeActions Chan Val (act a) (act b)) w₁ w₂) :
    Dao.Core.Communication.AsyncInterleaving.TraceEquiv
      (fun a b => Dao.Core.Structure.CausalPoset.SpacelikeActions (faToDao (act a)) (faToDao (act b)))
      (listToDao w₁) (listToDao w₂) :=
  DaoliKernelV2Export.oa7_TraceEquiv.rec
    (motive := fun l1 l2 _ =>
      Dao.Core.Communication.AsyncInterleaving.TraceEquiv
        (fun a b => Dao.Core.Structure.CausalPoset.SpacelikeActions (faToDao (act a)) (faToDao (act b)))
        (listToDao l1) (listToDao l2))
    (fun l0 => Dao.Core.Communication.AsyncInterleaving.TraceEquiv.refl (listToDao l0))
    (fun _ _ _ ih => Dao.Core.Communication.AsyncInterleaving.TraceEquiv.symm ih)
    (fun _ _ _ _ _ ih1 ih2 => Dao.Core.Communication.AsyncInterleaving.TraceEquiv.trans ih1 ih2)
    (fun u0 v0 a b hSp =>
      let hL : listToDao (DaoliKernelV2Export.oa7_append Ev (DaoliKernelV2Export.oa7_append Ev u0
          (.cons Ev a (.cons Ev b (.nil Ev)))) v0) = listToDao u0 ++ [a, b] ++ listToDao v0 :=
        eqTrans (appendToDao _ v0) (eqCongrArg (fun z => z ++ listToDao v0) (appendToDao u0 _))
      let hR : listToDao (DaoliKernelV2Export.oa7_append Ev (DaoliKernelV2Export.oa7_append Ev u0
          (.cons Ev b (.cons Ev a (.nil Ev)))) v0) = listToDao u0 ++ [b, a] ++ listToDao v0 :=
        eqTrans (appendToDao _ v0) (eqCongrArg (fun z => z ++ listToDao v0) (appendToDao u0 _))
      eqSubst (p := fun z => Dao.Core.Communication.AsyncInterleaving.TraceEquiv _ z _) (eqSymm hL)
        (eqSubst (p := fun z => Dao.Core.Communication.AsyncInterleaving.TraceEquiv _ _ z) (eqSymm hR)
          (Dao.Core.Communication.AsyncInterleaving.TraceEquiv.swap (listToDao u0) (listToDao v0) a b
            (spacelikeToDao (act a) (act b) hSp))))
    hEqv

theorem traceEquivFromDao {Chan : Type u} {Val : Type v} {Ev : Type w}
    (act : Ev → Dao.Core.Structure.CausalPoset.FramedAction Chan Val)
    {w₁ w₂ : List Ev}
    (hEqv : Dao.Core.Communication.AsyncInterleaving.TraceEquiv
      (fun a b => Dao.Core.Structure.CausalPoset.SpacelikeActions (act a) (act b)) w₁ w₂) :
    DaoliKernelV2Export.oa7_TraceEquiv Ev
      (fun a b => DaoliKernelV2Export.oa7_SpacelikeActions Chan Val (faFromDao (act a)) (faFromDao (act b)))
      (listFromDao w₁) (listFromDao w₂) :=
  Dao.Core.Communication.AsyncInterleaving.TraceEquiv.rec
    (motive := fun l1 l2 _ =>
      DaoliKernelV2Export.oa7_TraceEquiv Ev
        (fun a b => DaoliKernelV2Export.oa7_SpacelikeActions Chan Val (faFromDao (act a)) (faFromDao (act b)))
        (listFromDao l1) (listFromDao l2))
    (fun l0 => DaoliKernelV2Export.oa7_TraceEquiv.refl Ev _ (listFromDao l0))
    (fun _ ih => DaoliKernelV2Export.oa7_TraceEquiv.symm Ev _ _ _ ih)
    (fun _ _ ih1 ih2 => DaoliKernelV2Export.oa7_TraceEquiv.trans Ev _ _ _ _ ih1 ih2)
    (fun u0 v0 a b hSp =>
      let hL : listFromDao (u0 ++ [a, b] ++ v0) =
          DaoliKernelV2Export.oa7_append Ev (DaoliKernelV2Export.oa7_append Ev (listFromDao u0)
            (.cons Ev a (.cons Ev b (.nil Ev)))) (listFromDao v0) :=
        eqTrans (appendFromDao _ v0)
          (eqCongrArg (fun z => DaoliKernelV2Export.oa7_append Ev z (listFromDao v0)) (appendFromDao u0 _))
      let hR : listFromDao (u0 ++ [b, a] ++ v0) =
          DaoliKernelV2Export.oa7_append Ev (DaoliKernelV2Export.oa7_append Ev (listFromDao u0)
            (.cons Ev b (.cons Ev a (.nil Ev)))) (listFromDao v0) :=
        eqTrans (appendFromDao _ v0)
          (eqCongrArg (fun z => DaoliKernelV2Export.oa7_append Ev z (listFromDao v0)) (appendFromDao u0 _))
      eqSubst (p := fun z => DaoliKernelV2Export.oa7_TraceEquiv Ev _ z _) (eqSymm hL)
        (eqSubst (p := fun z => DaoliKernelV2Export.oa7_TraceEquiv Ev _ _ z) (eqSymm hR)
          (DaoliKernelV2Export.oa7_TraceEquiv.swap Ev _ (listFromDao u0) (listFromDao v0) a b
            (spacelikeFromDao (act a) (act b) hSp))))
    hEqv

namespace WenEntry

def hEqv (Chan : Type u) (Val : Type v) (Ev : Type w)
    (act : Ev → DaoliKernelV2Export.oa7_FramedAction Chan Val)
    (w1 w2 : DaoliKernelV2Export.oa7_List Ev) : Prop :=
  DaoliKernelV2Export.oa7_TraceEquiv Ev
    (fun a b => DaoliKernelV2Export.oa7_SpacelikeActions Chan Val (act a) (act b)) w1 w2

def hT1 (Chan : Type u) (Val : Type v) (Ev : Type w)
    (act : Ev → DaoliKernelV2Export.oa7_FramedAction Chan Val)
    (w1 : DaoliKernelV2Export.oa7_List Ev) (s t1 : Chan → Val) : Prop :=
  DaoliKernelV2Export.oa7_Trace (Chan → Val) Ev
    (DaoliKernelV2Export.oa7_framedProcess Chan Val Ev act) s w1 t1

def hT2 (Chan : Type u) (Val : Type v) (Ev : Type w)
    (act : Ev → DaoliKernelV2Export.oa7_FramedAction Chan Val)
    (w2 : DaoliKernelV2Export.oa7_List Ev) (s t2 : Chan → Val) : Prop :=
  DaoliKernelV2Export.oa7_Trace (Chan → Val) Ev
    (DaoliKernelV2Export.oa7_framedProcess Chan Val Ev act) s w2 t2

def conclusion (Chan : Type u) (Val : Type v) (t1 t2 : Chan → Val) : Prop :=
  DaoliKernelV2Export.oa7_StateEq Chan Val t1 t2

end WenEntry

set_option linter.unusedVariables false in
def WenStatement : Prop :=
  ∀ (Chan : Type u) (Val : Type v) (Ev : Type w)
    (act : Ev → DaoliKernelV2Export.oa7_FramedAction Chan Val)
    (w1 w2 : DaoliKernelV2Export.oa7_List Ev)
    (hEqv : WenEntry.hEqv Chan Val Ev act w1 w2)
    (s t1 t2 : Chan → Val)
    (hT1 : WenEntry.hT1 Chan Val Ev act w1 s t1)
    (hT2 : WenEntry.hT2 Chan Val Ev act w2 s t2),
    WenEntry.conclusion Chan Val t1 t2

theorem wenStatementIsExport : WenStatement.{u, v, w} :=
  @DaoliKernelV2Export.oa7_trace_equiv_preserves_final_state.{u, v, w}

namespace DaoEntry

def hEqv (Chan : Type u) (Val : Type v) (Ev : Type w)
    (act : Ev → Dao.Core.Structure.CausalPoset.FramedAction Chan Val)
    (w₁ w₂ : List Ev) : Prop :=
  Dao.Core.Communication.AsyncInterleaving.TraceEquiv
    (fun a b => Dao.Core.Structure.CausalPoset.SpacelikeActions (act a) (act b)) w₁ w₂

def hT1 (Chan : Type u) (Val : Type v) (Ev : Type w)
    (act : Ev → Dao.Core.Structure.CausalPoset.FramedAction Chan Val)
    (w₁ : List Ev) (σ τ₁ : Chan → Val) : Prop :=
  Dao.Core.Kernel.Unfolding.Trace
    (Dao.Core.Communication.AsyncInterleaving.framedProcess act) σ w₁ τ₁

def hT2 (Chan : Type u) (Val : Type v) (Ev : Type w)
    (act : Ev → Dao.Core.Structure.CausalPoset.FramedAction Chan Val)
    (w₂ : List Ev) (σ τ₂ : Chan → Val) : Prop :=
  Dao.Core.Kernel.Unfolding.Trace
    (Dao.Core.Communication.AsyncInterleaving.framedProcess act) σ w₂ τ₂

def conclusion (Chan : Type u) (Val : Type v) (τ₁ τ₂ : Chan → Val) : Prop :=
  Dao.Core.Communication.AsyncInterleaving.StateEq τ₁ τ₂

end DaoEntry

set_option linter.unusedVariables false in
def DaoStatement : Prop :=
  ∀ {Chan : Type u} {Val : Type v} {Ev : Type w}
    (act : Ev → Dao.Core.Structure.CausalPoset.FramedAction Chan Val)
    {w₁ w₂ : List Ev}
    (hEqv : DaoEntry.hEqv Chan Val Ev act w₁ w₂)
    {σ τ₁ τ₂ : Chan → Val}
    (hT1 : DaoEntry.hT1 Chan Val Ev act w₁ σ τ₁)
    (hT2 : DaoEntry.hT2 Chan Val Ev act w₂ σ τ₂),
    DaoEntry.conclusion Chan Val τ₁ τ₂

theorem daoStatementIsDao : DaoStatement.{u, v, w} :=
  @Dao.Core.Communication.AsyncInterleaving.traceEquivPreservesFinalState.{u, v, w}

section Substitutions
set_option linter.unusedVariables false

def sigmaChan (Chan : Type u) (Val : Type v) (Ev : Type w)
    (act : Ev → DaoliKernelV2Export.oa7_FramedAction Chan Val)
    (w1 w2 : DaoliKernelV2Export.oa7_List Ev)
    (hEqv : WenEntry.hEqv Chan Val Ev act w1 w2)
    (s t1 t2 : Chan → Val)
    (hT1 : WenEntry.hT1 Chan Val Ev act w1 s t1)
    (hT2 : WenEntry.hT2 Chan Val Ev act w2 s t2) : Type u := Chan

def sigmaVal (Chan : Type u) (Val : Type v) (Ev : Type w)
    (act : Ev → DaoliKernelV2Export.oa7_FramedAction Chan Val)
    (w1 w2 : DaoliKernelV2Export.oa7_List Ev)
    (hEqv : WenEntry.hEqv Chan Val Ev act w1 w2)
    (s t1 t2 : Chan → Val)
    (hT1 : WenEntry.hT1 Chan Val Ev act w1 s t1)
    (hT2 : WenEntry.hT2 Chan Val Ev act w2 s t2) : Type v := Val

def sigmaEv (Chan : Type u) (Val : Type v) (Ev : Type w)
    (act : Ev → DaoliKernelV2Export.oa7_FramedAction Chan Val)
    (w1 w2 : DaoliKernelV2Export.oa7_List Ev)
    (hEqv : WenEntry.hEqv Chan Val Ev act w1 w2)
    (s t1 t2 : Chan → Val)
    (hT1 : WenEntry.hT1 Chan Val Ev act w1 s t1)
    (hT2 : WenEntry.hT2 Chan Val Ev act w2 s t2) : Type w := Ev

noncomputable def sigmaAct (Chan : Type u) (Val : Type v) (Ev : Type w)
    (act : Ev → DaoliKernelV2Export.oa7_FramedAction Chan Val)
    (w1 w2 : DaoliKernelV2Export.oa7_List Ev)
    (hEqv : WenEntry.hEqv Chan Val Ev act w1 w2)
    (s t1 t2 : Chan → Val)
    (hT1 : WenEntry.hT1 Chan Val Ev act w1 s t1)
    (hT2 : WenEntry.hT2 Chan Val Ev act w2 s t2) :
    Ev → Dao.Core.Structure.CausalPoset.FramedAction Chan Val :=
  fun e => faToDao (act e)

def sigmaW1 (Chan : Type u) (Val : Type v) (Ev : Type w)
    (act : Ev → DaoliKernelV2Export.oa7_FramedAction Chan Val)
    (w1 w2 : DaoliKernelV2Export.oa7_List Ev)
    (hEqv : WenEntry.hEqv Chan Val Ev act w1 w2)
    (s t1 t2 : Chan → Val)
    (hT1 : WenEntry.hT1 Chan Val Ev act w1 s t1)
    (hT2 : WenEntry.hT2 Chan Val Ev act w2 s t2) : List Ev := listToDao w1

def sigmaW2 (Chan : Type u) (Val : Type v) (Ev : Type w)
    (act : Ev → DaoliKernelV2Export.oa7_FramedAction Chan Val)
    (w1 w2 : DaoliKernelV2Export.oa7_List Ev)
    (hEqv : WenEntry.hEqv Chan Val Ev act w1 w2)
    (s t1 t2 : Chan → Val)
    (hT1 : WenEntry.hT1 Chan Val Ev act w1 s t1)
    (hT2 : WenEntry.hT2 Chan Val Ev act w2 s t2) : List Ev := listToDao w2

def sigmaS (Chan : Type u) (Val : Type v) (Ev : Type w)
    (act : Ev → DaoliKernelV2Export.oa7_FramedAction Chan Val)
    (w1 w2 : DaoliKernelV2Export.oa7_List Ev)
    (hEqv : WenEntry.hEqv Chan Val Ev act w1 w2)
    (s t1 t2 : Chan → Val)
    (hT1 : WenEntry.hT1 Chan Val Ev act w1 s t1)
    (hT2 : WenEntry.hT2 Chan Val Ev act w2 s t2) : Chan → Val := s

def sigmaT1 (Chan : Type u) (Val : Type v) (Ev : Type w)
    (act : Ev → DaoliKernelV2Export.oa7_FramedAction Chan Val)
    (w1 w2 : DaoliKernelV2Export.oa7_List Ev)
    (hEqv : WenEntry.hEqv Chan Val Ev act w1 w2)
    (s t1 t2 : Chan → Val)
    (hT1 : WenEntry.hT1 Chan Val Ev act w1 s t1)
    (hT2 : WenEntry.hT2 Chan Val Ev act w2 s t2) : Chan → Val := t1

def sigmaT2 (Chan : Type u) (Val : Type v) (Ev : Type w)
    (act : Ev → DaoliKernelV2Export.oa7_FramedAction Chan Val)
    (w1 w2 : DaoliKernelV2Export.oa7_List Ev)
    (hEqv : WenEntry.hEqv Chan Val Ev act w1 w2)
    (s t1 t2 : Chan → Val)
    (hT1 : WenEntry.hT1 Chan Val Ev act w1 s t1)
    (hT2 : WenEntry.hT2 Chan Val Ev act w2 s t2) : Chan → Val := t2

theorem hEqvGlue (Chan : Type u) (Val : Type v) (Ev : Type w)
    (act : Ev → DaoliKernelV2Export.oa7_FramedAction Chan Val)
    (w1 w2 : DaoliKernelV2Export.oa7_List Ev)
    (hEqv : WenEntry.hEqv Chan Val Ev act w1 w2)
    (s t1 t2 : Chan → Val)
    (hT1 : WenEntry.hT1 Chan Val Ev act w1 s t1)
    (hT2 : WenEntry.hT2 Chan Val Ev act w2 s t2) :
    DaoEntry.hEqv
      (sigmaChan Chan Val Ev act w1 w2 hEqv s t1 t2 hT1 hT2)
      (sigmaVal Chan Val Ev act w1 w2 hEqv s t1 t2 hT1 hT2)
      (sigmaEv Chan Val Ev act w1 w2 hEqv s t1 t2 hT1 hT2)
      (sigmaAct Chan Val Ev act w1 w2 hEqv s t1 t2 hT1 hT2)
      (sigmaW1 Chan Val Ev act w1 w2 hEqv s t1 t2 hT1 hT2)
      (sigmaW2 Chan Val Ev act w1 w2 hEqv s t1 t2 hT1 hT2) :=
  traceEquivToDao act hEqv

theorem hT1Glue (Chan : Type u) (Val : Type v) (Ev : Type w)
    (act : Ev → DaoliKernelV2Export.oa7_FramedAction Chan Val)
    (w1 w2 : DaoliKernelV2Export.oa7_List Ev)
    (hEqv : WenEntry.hEqv Chan Val Ev act w1 w2)
    (s t1 t2 : Chan → Val)
    (hT1 : WenEntry.hT1 Chan Val Ev act w1 s t1)
    (hT2 : WenEntry.hT2 Chan Val Ev act w2 s t2) :
    DaoEntry.hT1
      (sigmaChan Chan Val Ev act w1 w2 hEqv s t1 t2 hT1 hT2)
      (sigmaVal Chan Val Ev act w1 w2 hEqv s t1 t2 hT1 hT2)
      (sigmaEv Chan Val Ev act w1 w2 hEqv s t1 t2 hT1 hT2)
      (sigmaAct Chan Val Ev act w1 w2 hEqv s t1 t2 hT1 hT2)
      (sigmaW1 Chan Val Ev act w1 w2 hEqv s t1 t2 hT1 hT2)
      (sigmaS Chan Val Ev act w1 w2 hEqv s t1 t2 hT1 hT2)
      (sigmaT1 Chan Val Ev act w1 w2 hEqv s t1 t2 hT1 hT2) :=
  traceToDao act hT1

theorem hT2Glue (Chan : Type u) (Val : Type v) (Ev : Type w)
    (act : Ev → DaoliKernelV2Export.oa7_FramedAction Chan Val)
    (w1 w2 : DaoliKernelV2Export.oa7_List Ev)
    (hEqv : WenEntry.hEqv Chan Val Ev act w1 w2)
    (s t1 t2 : Chan → Val)
    (hT1 : WenEntry.hT1 Chan Val Ev act w1 s t1)
    (hT2 : WenEntry.hT2 Chan Val Ev act w2 s t2) :
    DaoEntry.hT2
      (sigmaChan Chan Val Ev act w1 w2 hEqv s t1 t2 hT1 hT2)
      (sigmaVal Chan Val Ev act w1 w2 hEqv s t1 t2 hT1 hT2)
      (sigmaEv Chan Val Ev act w1 w2 hEqv s t1 t2 hT1 hT2)
      (sigmaAct Chan Val Ev act w1 w2 hEqv s t1 t2 hT1 hT2)
      (sigmaW2 Chan Val Ev act w1 w2 hEqv s t1 t2 hT1 hT2)
      (sigmaS Chan Val Ev act w1 w2 hEqv s t1 t2 hT1 hT2)
      (sigmaT2 Chan Val Ev act w1 w2 hEqv s t1 t2 hT1 hT2) :=
  traceToDao act hT2

theorem conclusionGlue (Chan : Type u) (Val : Type v) (Ev : Type w)
    (act : Ev → DaoliKernelV2Export.oa7_FramedAction Chan Val)
    (w1 w2 : DaoliKernelV2Export.oa7_List Ev)
    (hEqv : WenEntry.hEqv Chan Val Ev act w1 w2)
    (s t1 t2 : Chan → Val)
    (hT1 : WenEntry.hT1 Chan Val Ev act w1 s t1)
    (hT2 : WenEntry.hT2 Chan Val Ev act w2 s t2)
    (hDao : DaoEntry.conclusion
      (sigmaChan Chan Val Ev act w1 w2 hEqv s t1 t2 hT1 hT2)
      (sigmaVal Chan Val Ev act w1 w2 hEqv s t1 t2 hT1 hT2)
      (sigmaT1 Chan Val Ev act w1 w2 hEqv s t1 t2 hT1 hT2)
      (sigmaT2 Chan Val Ev act w1 w2 hEqv s t1 t2 hT1 hT2)) :
    WenEntry.conclusion Chan Val t1 t2 :=
  (stateEqIff t1 t2).mpr hDao

end Substitutions

theorem wenFromDao : WenStatement.{u, v, w} :=
  fun Chan Val Ev act w1 w2 hEqv s t1 t2 hT1 hT2 =>
    conclusionGlue Chan Val Ev act w1 w2 hEqv s t1 t2 hT1 hT2
      (@Dao.Core.Communication.AsyncInterleaving.traceEquivPreservesFinalState.{u, v, w}
        (sigmaChan Chan Val Ev act w1 w2 hEqv s t1 t2 hT1 hT2)
        (sigmaVal Chan Val Ev act w1 w2 hEqv s t1 t2 hT1 hT2)
        (sigmaEv Chan Val Ev act w1 w2 hEqv s t1 t2 hT1 hT2)
        (sigmaAct Chan Val Ev act w1 w2 hEqv s t1 t2 hT1 hT2)
        (sigmaW1 Chan Val Ev act w1 w2 hEqv s t1 t2 hT1 hT2)
        (sigmaW2 Chan Val Ev act w1 w2 hEqv s t1 t2 hT1 hT2)
        (hEqvGlue Chan Val Ev act w1 w2 hEqv s t1 t2 hT1 hT2)
        (sigmaS Chan Val Ev act w1 w2 hEqv s t1 t2 hT1 hT2)
        (sigmaT1 Chan Val Ev act w1 w2 hEqv s t1 t2 hT1 hT2)
        (sigmaT2 Chan Val Ev act w1 w2 hEqv s t1 t2 hT1 hT2)
        (hT1Glue Chan Val Ev act w1 w2 hEqv s t1 t2 hT1 hT2)
        (hT2Glue Chan Val Ev act w1 w2 hEqv s t1 t2 hT1 hT2))

theorem daoFromWen : DaoStatement.{u, v, w} :=
  fun {Chan Val Ev} act {w₁ w₂} hEqv {σ τ₁ τ₂} hT₁ hT₂ =>
    (stateEqIff τ₁ τ₂).mp
      (@DaoliKernelV2Export.oa7_trace_equiv_preserves_final_state.{u, v, w}
        Chan Val Ev (fun e => faFromDao (act e))
        (listFromDao w₁) (listFromDao w₂)
        (traceEquivFromDao act hEqv)
        σ τ₁ τ₂
        (traceFromDao act hT₁)
        (traceFromDao act hT₂))

def spec : Guard.Spec where
  id := "oa7_trace_equiv_preserves_final_state"
  wenZh := "马迹保终态"
  wenEn := "oa7_trace_equiv_preserves_final_state"
  wenUnit := "DAO-ORTHOGONAL-AXES-A"
  wenFile := "wen/examples/general/canon/10_orthogonal_axes_and_situated.gwen"
  wenThm := ``DaoliKernelV2Export.oa7_trace_equiv_preserves_final_state
  daoThm := ``Dao.Core.Communication.AsyncInterleaving.traceEquivPreservesFinalState
  daoFile := "formal/Dao/Core/Communication/AsyncInterleaving.lean"
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  dataBridges := [
    (``DaoliKernelV2Export.False, ``False, ``falseIff),
    (``DaoliKernelV2Export.Eq, ``Eq, ``eqIff),
    (``DaoliKernelV2Export.And, ``And, ``andIff),
    (``DaoliKernelV2Export.Bool, ``Bool, ``boolLeftInv),
    (``DaoliKernelV2Export.oa7_List, ``List, ``listLeftInv),
    (``DaoliKernelV2Export.oa7_FramedAction, ``Dao.Core.Structure.CausalPoset.FramedAction, ``faExecToDao),
    (``DaoliKernelV2Export.oa7_Trace, ``Dao.Core.Kernel.Unfolding.Trace, ``traceToDao),
    (``DaoliKernelV2Export.oa7_TraceEquiv, ``Dao.Core.Communication.AsyncInterleaving.TraceEquiv, ``traceEquivToDao)]
  helpers := [
    ``boolToDao, ``boolFromDao, ``boolRightInv, ``boolEqTrueIff, ``boolEqFalseIff,
    ``listToDao, ``listFromDao, ``listRightInv, ``appendToDao, ``appendFromDao,
    ``faToDao, ``faFromDao, ``faReadMemToDao, ``faWriteMemToDao,
    ``faReadMemFromDao, ``faWriteMemFromDao, ``faExecFromDao,
    ``stateEqIff, ``spacelikeToDao, ``spacelikeFromDao, ``traceFromDao, ``traceEquivFromDao]
  wenFromDao := ``wenFromDao
  daoFromWen := ``daoFromWen
  grade := "c"
  relation := "instance"
  specialised := "universe-polymorphic Class 7 Mazurkiewicz TraceEquiv final-state invariance across FramedAction/SpacelikeActions/Trace (zero carrier restriction)"
  wenSide := [
    { sort := "carrier", index := 0, name := "Chan" },
    { sort := "carrier", index := 1, name := "Val" },
    { sort := "carrier", index := 2, name := "Ev" },
    { sort := "carrier", index := 3, name := "act" },
    { sort := "carrier", index := 4, name := "w1" },
    { sort := "carrier", index := 5, name := "w2" },
    { sort := "premise", index := 6, name := "hEqv", entry := ``WenEntry.hEqv },
    { sort := "carrier", index := 7, name := "s" },
    { sort := "carrier", index := 8, name := "t1" },
    { sort := "carrier", index := 9, name := "t2" },
    { sort := "premise", index := 10, name := "hT1", entry := ``WenEntry.hT1 },
    { sort := "premise", index := 11, name := "hT2", entry := ``WenEntry.hT2 },
    { sort := "conclusion", index := 12, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "carrier", index := 0, name := "Chan", glue := ``sigmaChan },
    { sort := "carrier", index := 1, name := "Val", glue := ``sigmaVal },
    { sort := "carrier", index := 2, name := "Ev", glue := ``sigmaEv },
    { sort := "carrier", index := 3, name := "act", glue := ``sigmaAct },
    { sort := "carrier", index := 4, name := "w₁", glue := ``sigmaW1 },
    { sort := "carrier", index := 5, name := "w₂", glue := ``sigmaW2 },
    { sort := "premise", index := 6, name := "hEqv", entry := ``DaoEntry.hEqv, glue := ``hEqvGlue },
    { sort := "carrier", index := 7, name := "σ", glue := ``sigmaS },
    { sort := "carrier", index := 8, name := "τ₁", glue := ``sigmaT1 },
    { sort := "carrier", index := 9, name := "τ₂", glue := ``sigmaT2 },
    { sort := "premise", index := 10, name := "a._@._internal._hyg.0", entry := ``DaoEntry.hT1, glue := ``hT1Glue },
    { sort := "premise", index := 11, name := "a._@._internal._hyg.0", entry := ``DaoEntry.hT2, glue := ``hT2Glue },
    { sort := "conclusion", index := 12, name := "conclusion", entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]

#eval Guard.run spec `WenBridges.General.OrthogonalAxesSituated.TraceEquivFinalState

#print axioms wenStatementIsExport
#print axioms daoStatementIsDao
#print axioms hEqvGlue
#print axioms hT1Glue
#print axioms hT2Glue
#print axioms conclusionGlue
#print axioms wenFromDao
#print axioms daoFromWen

end TraceEquivFinalState

/-! ## 2. `马迹保永活|oa7_trace_equiv_preserves_viability` ↔ `AsyncInterleaving.traceEquivPreservesViability` -/

namespace TraceEquivViability

open WenCone.oa7_trace_equiv_preserves_viability

theorem falseIff : DaoliKernelV2Export.False ↔ False :=
  ⟨fun h => DaoliKernelV2Export.False.rec (motive := fun _ => False) h,
   fun h => False.rec (motive := fun _ => DaoliKernelV2Export.False) h⟩

theorem eqIff {α : Sort u} (a b : α) : DaoliKernelV2Export.Eq α a b ↔ a = b :=
  ⟨fun h => DaoliKernelV2Export.Eq.rec (motive := fun x _ => a = x) (Eq.refl a) h,
   fun h => Eq.rec (motive := fun x _ => DaoliKernelV2Export.Eq α a x)
     (DaoliKernelV2Export.Eq.refl α a) h⟩

theorem existsIff {α : Sort u} (p : α → Prop) : DaoliKernelV2Export.Exists α p ↔ ∃ x, p x :=
  ⟨fun h => DaoliKernelV2Export.Exists.rec (motive := fun _ => ∃ x, p x)
     (fun x hx => Exists.intro x hx) h,
   fun h => Exists.rec (motive := fun _ => DaoliKernelV2Export.Exists α p)
     (fun x hx => DaoliKernelV2Export.Exists.intro α p x hx) h⟩

def boolToDao : DaoliKernelV2Export.Bool → Bool
  | .true => true
  | .false => false

def boolFromDao : Bool → DaoliKernelV2Export.Bool
  | true => .true
  | false => .false

theorem boolLeftInv : ∀ b, boolFromDao (boolToDao b) = b
  | .true => Eq.refl _
  | .false => Eq.refl _

theorem boolRightInv : ∀ b, boolToDao (boolFromDao b) = b
  | true => Eq.refl _
  | false => Eq.refl _

theorem boolEqTrueIff (b : DaoliKernelV2Export.Bool) :
    DaoliKernelV2Export.Eq DaoliKernelV2Export.Bool b .true ↔ boolToDao b = true :=
  ⟨fun h => eqCongrArg boolToDao ((eqIff b .true).mp h),
   fun h => (eqIff b .true).mpr (eqTrans (eqSymm (boolLeftInv b)) (eqCongrArg boolFromDao h))⟩

theorem boolEqFalseIff (b : DaoliKernelV2Export.Bool) :
    DaoliKernelV2Export.Eq DaoliKernelV2Export.Bool b .false ↔ boolToDao b = false :=
  ⟨fun h => eqCongrArg boolToDao ((eqIff b .false).mp h),
   fun h => (eqIff b .false).mpr (eqTrans (eqSymm (boolLeftInv b)) (eqCongrArg boolFromDao h))⟩

def listToDao {α : Type u} : DaoliKernelV2Export.oa7_List α → List α
  | .nil _ => []
  | .cons _ hd tl => hd :: listToDao tl

def listFromDao {α : Type u} : List α → DaoliKernelV2Export.oa7_List α
  | [] => .nil α
  | hd :: tl => .cons α hd (listFromDao tl)

theorem listLeftInv {α : Type u} : ∀ l : DaoliKernelV2Export.oa7_List α, listFromDao (listToDao l) = l
  | .nil _ => Eq.refl _
  | .cons _ hd tl => eqCongrArg (DaoliKernelV2Export.oa7_List.cons α hd) (listLeftInv tl)

theorem listRightInv {α : Type u} : ∀ l : List α, listToDao (listFromDao l) = l
  | [] => Eq.refl []
  | hd :: tl => eqCongrArg (List.cons hd) (listRightInv tl)

theorem appendToDao {α : Type u} : ∀ (xs ys : DaoliKernelV2Export.oa7_List α),
    listToDao (DaoliKernelV2Export.oa7_append α xs ys) = listToDao xs ++ listToDao ys
  | .nil _, _ => Eq.refl _
  | .cons _ hd tl, ys => eqCongrArg (List.cons hd) (appendToDao tl ys)

theorem appendFromDao {α : Type u} : ∀ (xs ys : List α),
    listFromDao (xs ++ ys) = DaoliKernelV2Export.oa7_append α (listFromDao xs) (listFromDao ys)
  | [], _ => Eq.refl _
  | hd :: tl, ys => eqCongrArg (DaoliKernelV2Export.oa7_List.cons α hd) (appendFromDao tl ys)

noncomputable def faToDao {Chan : Type u} {Val : Type v}
    (a : DaoliKernelV2Export.oa7_FramedAction Chan Val) :
    Dao.Core.Structure.CausalPoset.FramedAction Chan Val :=
  DaoliKernelV2Export.oa7_FramedAction.rec
    (motive := fun _ => Dao.Core.Structure.CausalPoset.FramedAction Chan Val)
    (fun rm wm ex wo ro =>
      { readMem := fun c => boolToDao (rm c)
        writeMem := fun c => boolToDao (wm c)
        exec := ex
        writesOnly := fun σ c hw => (eqIff _ _).mp (wo σ c ((boolEqFalseIff (wm c)).mpr hw))
        readsOnly := fun σ₁ σ₂ hr c hw =>
          (eqIff _ _).mp (ro σ₁ σ₂
            (fun r hrr => (eqIff _ _).mpr (hr r ((boolEqTrueIff (rm r)).mp hrr)))
            c ((boolEqTrueIff (wm c)).mpr hw)) })
    a

def faFromDao {Chan : Type u} {Val : Type v}
    (a : Dao.Core.Structure.CausalPoset.FramedAction Chan Val) :
    DaoliKernelV2Export.oa7_FramedAction Chan Val :=
  DaoliKernelV2Export.oa7_FramedAction.mk Chan Val
    (fun c => boolFromDao (a.readMem c))
    (fun c => boolFromDao (a.writeMem c))
    a.exec
    (fun σ c hw => (eqIff _ _).mpr (a.writesOnly σ c (eqTrans (eqSymm (boolRightInv _)) ((boolEqFalseIff _).mp hw))))
    (fun σ₁ σ₂ hr c hw =>
      (eqIff _ _).mpr (a.readsOnly σ₁ σ₂
        (fun r hrr => (eqIff _ _).mp (hr r ((boolEqTrueIff _).mpr (eqTrans (boolRightInv _) hrr))))
        c (eqTrans (eqSymm (boolRightInv _)) ((boolEqTrueIff _).mp hw))))

theorem faReadMemToDao {Chan : Type u} {Val : Type v}
    (a : DaoliKernelV2Export.oa7_FramedAction Chan Val) (c : Chan) :
    (faToDao a).readMem c = boolToDao (DaoliKernelV2Export.oa7_fa_readMem Chan Val a c) :=
  DaoliKernelV2Export.oa7_FramedAction.rec
    (motive := fun x => (faToDao x).readMem c = boolToDao (DaoliKernelV2Export.oa7_fa_readMem Chan Val x c))
    (fun _ _ _ _ _ => Eq.refl _) a

theorem faWriteMemToDao {Chan : Type u} {Val : Type v}
    (a : DaoliKernelV2Export.oa7_FramedAction Chan Val) (c : Chan) :
    (faToDao a).writeMem c = boolToDao (DaoliKernelV2Export.oa7_fa_writeMem Chan Val a c) :=
  DaoliKernelV2Export.oa7_FramedAction.rec
    (motive := fun x => (faToDao x).writeMem c = boolToDao (DaoliKernelV2Export.oa7_fa_writeMem Chan Val x c))
    (fun _ _ _ _ _ => Eq.refl _) a

theorem faExecToDao {Chan : Type u} {Val : Type v}
    (a : DaoliKernelV2Export.oa7_FramedAction Chan Val) (σ : Chan → Val) (c : Chan) :
    (faToDao a).exec σ c = DaoliKernelV2Export.oa7_fa_exec Chan Val a σ c :=
  DaoliKernelV2Export.oa7_FramedAction.rec
    (motive := fun x => (faToDao x).exec σ c = DaoliKernelV2Export.oa7_fa_exec Chan Val x σ c)
    (fun _ _ _ _ _ => Eq.refl _) a

theorem faReadMemFromDao {Chan : Type u} {Val : Type v}
    (a : Dao.Core.Structure.CausalPoset.FramedAction Chan Val) (c : Chan) :
    boolToDao (DaoliKernelV2Export.oa7_fa_readMem Chan Val (faFromDao a) c) = a.readMem c :=
  boolRightInv (a.readMem c)

theorem faWriteMemFromDao {Chan : Type u} {Val : Type v}
    (a : Dao.Core.Structure.CausalPoset.FramedAction Chan Val) (c : Chan) :
    boolToDao (DaoliKernelV2Export.oa7_fa_writeMem Chan Val (faFromDao a) c) = a.writeMem c :=
  boolRightInv (a.writeMem c)

theorem faExecFromDao {Chan : Type u} {Val : Type v}
    (a : Dao.Core.Structure.CausalPoset.FramedAction Chan Val) (σ : Chan → Val) (c : Chan) :
    DaoliKernelV2Export.oa7_fa_exec Chan Val (faFromDao a) σ c = a.exec σ c :=
  Eq.refl _

theorem stateEqIff {Chan : Type u} {Val : Type v} (σ₁ σ₂ : Chan → Val) :
    DaoliKernelV2Export.oa7_StateEq Chan Val σ₁ σ₂ ↔
      Dao.Core.Communication.AsyncInterleaving.StateEq σ₁ σ₂ :=
  ⟨fun h c => (eqIff _ _).mp (h c), fun h c => (eqIff _ _).mpr (h c)⟩

theorem spacelikeToDao {Chan : Type u} {Val : Type v}
    (a₁ a₂ : DaoliKernelV2Export.oa7_FramedAction Chan Val) :
    DaoliKernelV2Export.oa7_SpacelikeActions Chan Val a₁ a₂ →
      Dao.Core.Structure.CausalPoset.SpacelikeActions (faToDao a₁) (faToDao a₂) :=
  fun h =>
    DaoliKernelV2Export.And.rec
      (motive := fun _ => Dao.Core.Structure.CausalPoset.SpacelikeActions (faToDao a₁) (faToDao a₂))
      (fun h1 h23 =>
        DaoliKernelV2Export.And.rec
          (motive := fun _ => Dao.Core.Structure.CausalPoset.SpacelikeActions (faToDao a₁) (faToDao a₂))
          (fun h2 h3 =>
            ⟨fun c hw1 hw2 => falseIff.mp (h1 c
               ((boolEqTrueIff _).mpr (eqTrans (eqSymm (faWriteMemToDao a₁ c)) hw1))
               ((boolEqTrueIff _).mpr (eqTrans (eqSymm (faWriteMemToDao a₂ c)) hw2))),
             fun c hw1 hr2 => falseIff.mp (h2 c
               ((boolEqTrueIff _).mpr (eqTrans (eqSymm (faWriteMemToDao a₁ c)) hw1))
               ((boolEqTrueIff _).mpr (eqTrans (eqSymm (faReadMemToDao a₂ c)) hr2))),
             fun c hw2 hr1 => falseIff.mp (h3 c
               ((boolEqTrueIff _).mpr (eqTrans (eqSymm (faWriteMemToDao a₂ c)) hw2))
               ((boolEqTrueIff _).mpr (eqTrans (eqSymm (faReadMemToDao a₁ c)) hr1)))⟩)
          h23)
      h

theorem spacelikeFromDao {Chan : Type u} {Val : Type v}
    (a₁ a₂ : Dao.Core.Structure.CausalPoset.FramedAction Chan Val) :
    Dao.Core.Structure.CausalPoset.SpacelikeActions a₁ a₂ →
      DaoliKernelV2Export.oa7_SpacelikeActions Chan Val (faFromDao a₁) (faFromDao a₂) :=
  fun h =>
    DaoliKernelV2Export.And.intro _ _
      (fun c hw1 hw2 => falseIff.mpr (h.1 c
        (eqTrans (eqSymm (faWriteMemFromDao a₁ c)) ((boolEqTrueIff _).mp hw1))
        (eqTrans (eqSymm (faWriteMemFromDao a₂ c)) ((boolEqTrueIff _).mp hw2))))
      (DaoliKernelV2Export.And.intro _ _
        (fun c hw1 hr2 => falseIff.mpr (h.2.1 c
          (eqTrans (eqSymm (faWriteMemFromDao a₁ c)) ((boolEqTrueIff _).mp hw1))
          (eqTrans (eqSymm (faReadMemFromDao a₂ c)) ((boolEqTrueIff _).mp hr2))))
        (fun c hw2 hr1 => falseIff.mpr (h.2.2 c
          (eqTrans (eqSymm (faWriteMemFromDao a₂ c)) ((boolEqTrueIff _).mp hw2))
          (eqTrans (eqSymm (faReadMemFromDao a₁ c)) ((boolEqTrueIff _).mp hr1)))))

theorem traceToDao {Chan : Type u} {Val : Type v} {Ev : Type w}
    (act : Ev → DaoliKernelV2Export.oa7_FramedAction Chan Val)
    {s t : Chan → Val} {ws : DaoliKernelV2Export.oa7_List Ev}
    (hT : DaoliKernelV2Export.oa7_Trace (Chan → Val) Ev
      (DaoliKernelV2Export.oa7_framedProcess Chan Val Ev act) s ws t) :
    Dao.Core.Kernel.Unfolding.Trace
      (Dao.Core.Communication.AsyncInterleaving.framedProcess (fun e => faToDao (act e)))
      s (listToDao ws) t :=
  @DaoliKernelV2Export.oa7_Trace.rec (Chan → Val) Ev
    (DaoliKernelV2Export.oa7_framedProcess Chan Val Ev act)
    (fun s0 ws0 t0 _ =>
      Dao.Core.Kernel.Unfolding.Trace
        (Dao.Core.Communication.AsyncInterleaving.framedProcess (fun e => faToDao (act e)))
        s0 (listToDao ws0) t0)
    (fun s0 => Dao.Core.Kernel.Unfolding.Trace.nil s0)
    (fun s0 _m0 _t0 e _es hs _hr ih =>
      Dao.Core.Kernel.Unfolding.Trace.cons
        (fun c => eqTrans ((eqIff _ _).mp (hs c)) (eqSymm (faExecToDao (act e) s0 c)))
        ih)
    s ws t hT

theorem traceFromDao {Chan : Type u} {Val : Type v} {Ev : Type w}
    (act : Ev → Dao.Core.Structure.CausalPoset.FramedAction Chan Val)
    {s t : Chan → Val} {ws : List Ev}
    (hT : Dao.Core.Kernel.Unfolding.Trace
      (Dao.Core.Communication.AsyncInterleaving.framedProcess act) s ws t) :
    DaoliKernelV2Export.oa7_Trace (Chan → Val) Ev
      (DaoliKernelV2Export.oa7_framedProcess Chan Val Ev (fun e => faFromDao (act e)))
      s (listFromDao ws) t :=
  @Dao.Core.Kernel.Unfolding.Trace.rec (Chan → Val) Ev
    (Dao.Core.Communication.AsyncInterleaving.framedProcess act)
    (fun s0 ws0 t0 _ =>
      DaoliKernelV2Export.oa7_Trace (Chan → Val) Ev
        (DaoliKernelV2Export.oa7_framedProcess Chan Val Ev (fun e => faFromDao (act e)))
        s0 (listFromDao ws0) t0)
    (fun s0 => DaoliKernelV2Export.oa7_Trace.nil _ _ _ s0)
    (fun {s0 m0 t0 e es} hs _hr ih =>
      DaoliKernelV2Export.oa7_Trace.cons _ _ _ s0 m0 t0 e (listFromDao es)
        (fun c => (eqIff _ _).mpr (eqTrans (hs c) (eqSymm (faExecFromDao (act e) s0 c))))
        ih)
    s ws t hT

theorem traceToWenOfFaToDao {Chan : Type u} {Val : Type v} {Ev : Type w}
    (act : Ev → DaoliKernelV2Export.oa7_FramedAction Chan Val)
    {s t : Chan → Val} {ws : List Ev}
    (hT : Dao.Core.Kernel.Unfolding.Trace
      (Dao.Core.Communication.AsyncInterleaving.framedProcess (fun e => faToDao (act e))) s ws t) :
    DaoliKernelV2Export.oa7_Trace (Chan → Val) Ev
      (DaoliKernelV2Export.oa7_framedProcess Chan Val Ev act) s (listFromDao ws) t :=
  @Dao.Core.Kernel.Unfolding.Trace.rec (Chan → Val) Ev
    (Dao.Core.Communication.AsyncInterleaving.framedProcess (fun e => faToDao (act e)))
    (fun s0 ws0 t0 _ =>
      DaoliKernelV2Export.oa7_Trace (Chan → Val) Ev
        (DaoliKernelV2Export.oa7_framedProcess Chan Val Ev act) s0 (listFromDao ws0) t0)
    (fun s0 => DaoliKernelV2Export.oa7_Trace.nil _ _ _ s0)
    (fun {s0 m0 t0 e es} hs _hr ih =>
      DaoliKernelV2Export.oa7_Trace.cons _ _ _ s0 m0 t0 e (listFromDao es)
        (fun c => (eqIff _ _).mpr (eqTrans (hs c) (faExecToDao (act e) s0 c)))
        ih)
    s ws t hT

theorem traceToDaoOfFaFromDao {Chan : Type u} {Val : Type v} {Ev : Type w}
    (act : Ev → Dao.Core.Structure.CausalPoset.FramedAction Chan Val)
    {s t : Chan → Val} {ws : DaoliKernelV2Export.oa7_List Ev}
    (hT : DaoliKernelV2Export.oa7_Trace (Chan → Val) Ev
      (DaoliKernelV2Export.oa7_framedProcess Chan Val Ev (fun e => faFromDao (act e))) s ws t) :
    Dao.Core.Kernel.Unfolding.Trace
      (Dao.Core.Communication.AsyncInterleaving.framedProcess act) s (listToDao ws) t :=
  @DaoliKernelV2Export.oa7_Trace.rec (Chan → Val) Ev
    (DaoliKernelV2Export.oa7_framedProcess Chan Val Ev (fun e => faFromDao (act e)))
    (fun s0 ws0 t0 _ =>
      Dao.Core.Kernel.Unfolding.Trace
        (Dao.Core.Communication.AsyncInterleaving.framedProcess act) s0 (listToDao ws0) t0)
    (fun s0 => Dao.Core.Kernel.Unfolding.Trace.nil s0)
    (fun s0 _m0 _t0 e _es hs _hr ih =>
      Dao.Core.Kernel.Unfolding.Trace.cons
        (fun c => eqTrans ((eqIff _ _).mp (hs c)) (faExecFromDao (act e) s0 c))
        ih)
    s ws t hT

theorem traceEquivToDao {Chan : Type u} {Val : Type v} {Ev : Type w}
    (act : Ev → DaoliKernelV2Export.oa7_FramedAction Chan Val)
    {w₁ w₂ : DaoliKernelV2Export.oa7_List Ev}
    (hEqv : DaoliKernelV2Export.oa7_TraceEquiv Ev
      (fun a b => DaoliKernelV2Export.oa7_SpacelikeActions Chan Val (act a) (act b)) w₁ w₂) :
    Dao.Core.Communication.AsyncInterleaving.TraceEquiv
      (fun a b => Dao.Core.Structure.CausalPoset.SpacelikeActions (faToDao (act a)) (faToDao (act b)))
      (listToDao w₁) (listToDao w₂) :=
  DaoliKernelV2Export.oa7_TraceEquiv.rec
    (motive := fun l1 l2 _ =>
      Dao.Core.Communication.AsyncInterleaving.TraceEquiv
        (fun a b => Dao.Core.Structure.CausalPoset.SpacelikeActions (faToDao (act a)) (faToDao (act b)))
        (listToDao l1) (listToDao l2))
    (fun l0 => Dao.Core.Communication.AsyncInterleaving.TraceEquiv.refl (listToDao l0))
    (fun _ _ _ ih => Dao.Core.Communication.AsyncInterleaving.TraceEquiv.symm ih)
    (fun _ _ _ _ _ ih1 ih2 => Dao.Core.Communication.AsyncInterleaving.TraceEquiv.trans ih1 ih2)
    (fun u0 v0 a b hSp =>
      let hL : listToDao (DaoliKernelV2Export.oa7_append Ev (DaoliKernelV2Export.oa7_append Ev u0
          (.cons Ev a (.cons Ev b (.nil Ev)))) v0) = listToDao u0 ++ [a, b] ++ listToDao v0 :=
        eqTrans (appendToDao _ v0) (eqCongrArg (fun z => z ++ listToDao v0) (appendToDao u0 _))
      let hR : listToDao (DaoliKernelV2Export.oa7_append Ev (DaoliKernelV2Export.oa7_append Ev u0
          (.cons Ev b (.cons Ev a (.nil Ev)))) v0) = listToDao u0 ++ [b, a] ++ listToDao v0 :=
        eqTrans (appendToDao _ v0) (eqCongrArg (fun z => z ++ listToDao v0) (appendToDao u0 _))
      eqSubst (p := fun z => Dao.Core.Communication.AsyncInterleaving.TraceEquiv _ z _) (eqSymm hL)
        (eqSubst (p := fun z => Dao.Core.Communication.AsyncInterleaving.TraceEquiv _ _ z) (eqSymm hR)
          (Dao.Core.Communication.AsyncInterleaving.TraceEquiv.swap (listToDao u0) (listToDao v0) a b
            (spacelikeToDao (act a) (act b) hSp))))
    hEqv

theorem traceEquivFromDao {Chan : Type u} {Val : Type v} {Ev : Type w}
    (act : Ev → Dao.Core.Structure.CausalPoset.FramedAction Chan Val)
    {w₁ w₂ : List Ev}
    (hEqv : Dao.Core.Communication.AsyncInterleaving.TraceEquiv
      (fun a b => Dao.Core.Structure.CausalPoset.SpacelikeActions (act a) (act b)) w₁ w₂) :
    DaoliKernelV2Export.oa7_TraceEquiv Ev
      (fun a b => DaoliKernelV2Export.oa7_SpacelikeActions Chan Val (faFromDao (act a)) (faFromDao (act b)))
      (listFromDao w₁) (listFromDao w₂) :=
  Dao.Core.Communication.AsyncInterleaving.TraceEquiv.rec
    (motive := fun l1 l2 _ =>
      DaoliKernelV2Export.oa7_TraceEquiv Ev
        (fun a b => DaoliKernelV2Export.oa7_SpacelikeActions Chan Val (faFromDao (act a)) (faFromDao (act b)))
        (listFromDao l1) (listFromDao l2))
    (fun l0 => DaoliKernelV2Export.oa7_TraceEquiv.refl Ev _ (listFromDao l0))
    (fun _ ih => DaoliKernelV2Export.oa7_TraceEquiv.symm Ev _ _ _ ih)
    (fun _ _ ih1 ih2 => DaoliKernelV2Export.oa7_TraceEquiv.trans Ev _ _ _ _ ih1 ih2)
    (fun u0 v0 a b hSp =>
      let hL : listFromDao (u0 ++ [a, b] ++ v0) =
          DaoliKernelV2Export.oa7_append Ev (DaoliKernelV2Export.oa7_append Ev (listFromDao u0)
            (.cons Ev a (.cons Ev b (.nil Ev)))) (listFromDao v0) :=
        eqTrans (appendFromDao _ v0)
          (eqCongrArg (fun z => DaoliKernelV2Export.oa7_append Ev z (listFromDao v0)) (appendFromDao u0 _))
      let hR : listFromDao (u0 ++ [b, a] ++ v0) =
          DaoliKernelV2Export.oa7_append Ev (DaoliKernelV2Export.oa7_append Ev (listFromDao u0)
            (.cons Ev b (.cons Ev a (.nil Ev)))) (listFromDao v0) :=
        eqTrans (appendFromDao _ v0)
          (eqCongrArg (fun z => DaoliKernelV2Export.oa7_append Ev z (listFromDao v0)) (appendFromDao u0 _))
      eqSubst (p := fun z => DaoliKernelV2Export.oa7_TraceEquiv Ev _ z _) (eqSymm hL)
        (eqSubst (p := fun z => DaoliKernelV2Export.oa7_TraceEquiv Ev _ _ z) (eqSymm hR)
          (DaoliKernelV2Export.oa7_TraceEquiv.swap Ev _ (listFromDao u0) (listFromDao v0) a b
            (spacelikeFromDao (act a) (act b) hSp))))
    hEqv

theorem viabilityIffOfWenAct {Chan : Type u} {Val : Type v} {Ev : Type w}
    (act : Ev → DaoliKernelV2Export.oa7_FramedAction Chan Val) (G : (Chan → Val) → Prop) (s : Chan → Val) :
    DaoliKernelV2Export.oa7_ViabilityKernel (Chan → Val) Ev
      (DaoliKernelV2Export.oa7_framedProcess Chan Val Ev act) G s ↔
      Dao.Core.Kernel.Fixpoint.ViabilityKernel
        (Dao.Core.Communication.AsyncInterleaving.framedProcess (fun e => faToDao (act e))) G s :=
  ⟨fun hV u hR =>
    Exists.rec (motive := fun _ => G u)
      (fun ws hTr => hV u ((existsIff _).mpr ⟨listFromDao ws, traceToWenOfFaToDao act hTr⟩)) hR,
   fun hV u hR =>
    Exists.rec (motive := fun _ => G u)
      (fun ws hTr => hV u ⟨listToDao ws, traceToDao act hTr⟩) ((existsIff _).mp hR)⟩

theorem viabilityIffOfDaoAct {Chan : Type u} {Val : Type v} {Ev : Type w}
    (act : Ev → Dao.Core.Structure.CausalPoset.FramedAction Chan Val) (G : (Chan → Val) → Prop) (s : Chan → Val) :
    DaoliKernelV2Export.oa7_ViabilityKernel (Chan → Val) Ev
      (DaoliKernelV2Export.oa7_framedProcess Chan Val Ev (fun e => faFromDao (act e))) G s ↔
      Dao.Core.Kernel.Fixpoint.ViabilityKernel
        (Dao.Core.Communication.AsyncInterleaving.framedProcess act) G s :=
  ⟨fun hV u hR =>
    Exists.rec (motive := fun _ => G u)
      (fun ws hTr => hV u ((existsIff _).mpr ⟨listFromDao ws, traceFromDao act hTr⟩)) hR,
   fun hV u hR =>
    Exists.rec (motive := fun _ => G u)
      (fun ws hTr => hV u ⟨listToDao ws, traceToDaoOfFaFromDao act hTr⟩) ((existsIff _).mp hR)⟩

namespace WenEntry

def hExt (Chan : Type u) (Val : Type v) (G : (Chan → Val) → Prop) : Prop :=
  ∀ σ₁ σ₂, DaoliKernelV2Export.oa7_StateEq Chan Val σ₁ σ₂ → G σ₁ → G σ₂

def hEqv (Chan : Type u) (Val : Type v) (Ev : Type w)
    (act : Ev → DaoliKernelV2Export.oa7_FramedAction Chan Val)
    (w1 w2 : DaoliKernelV2Export.oa7_List Ev) : Prop :=
  DaoliKernelV2Export.oa7_TraceEquiv Ev
    (fun a b => DaoliKernelV2Export.oa7_SpacelikeActions Chan Val (act a) (act b)) w1 w2

def hT1 (Chan : Type u) (Val : Type v) (Ev : Type w)
    (act : Ev → DaoliKernelV2Export.oa7_FramedAction Chan Val)
    (w1 : DaoliKernelV2Export.oa7_List Ev) (s t1 : Chan → Val) : Prop :=
  DaoliKernelV2Export.oa7_Trace (Chan → Val) Ev
    (DaoliKernelV2Export.oa7_framedProcess Chan Val Ev act) s w1 t1

def hT2 (Chan : Type u) (Val : Type v) (Ev : Type w)
    (act : Ev → DaoliKernelV2Export.oa7_FramedAction Chan Val)
    (w2 : DaoliKernelV2Export.oa7_List Ev) (s t2 : Chan → Val) : Prop :=
  DaoliKernelV2Export.oa7_Trace (Chan → Val) Ev
    (DaoliKernelV2Export.oa7_framedProcess Chan Val Ev act) s w2 t2

def hViab (Chan : Type u) (Val : Type v) (Ev : Type w)
    (act : Ev → DaoliKernelV2Export.oa7_FramedAction Chan Val)
    (G : (Chan → Val) → Prop) (t1 : Chan → Val) : Prop :=
  DaoliKernelV2Export.oa7_ViabilityKernel (Chan → Val) Ev
    (DaoliKernelV2Export.oa7_framedProcess Chan Val Ev act) G t1

def conclusion (Chan : Type u) (Val : Type v) (Ev : Type w)
    (act : Ev → DaoliKernelV2Export.oa7_FramedAction Chan Val)
    (G : (Chan → Val) → Prop) (t2 : Chan → Val) : Prop :=
  DaoliKernelV2Export.oa7_ViabilityKernel (Chan → Val) Ev
    (DaoliKernelV2Export.oa7_framedProcess Chan Val Ev act) G t2

end WenEntry

set_option linter.unusedVariables false in
def WenStatement : Prop :=
  ∀ (Chan : Type u) (Val : Type v) (Ev : Type w)
    (act : Ev → DaoliKernelV2Export.oa7_FramedAction Chan Val)
    (G : (Chan → Val) → Prop)
    (hExt : WenEntry.hExt Chan Val G)
    (w1 w2 : DaoliKernelV2Export.oa7_List Ev)
    (hEqv : WenEntry.hEqv Chan Val Ev act w1 w2)
    (s t1 t2 : Chan → Val)
    (hT1 : WenEntry.hT1 Chan Val Ev act w1 s t1)
    (hT2 : WenEntry.hT2 Chan Val Ev act w2 s t2)
    (hViab : WenEntry.hViab Chan Val Ev act G t1),
    WenEntry.conclusion Chan Val Ev act G t2

theorem wenStatementIsExport : WenStatement.{u, v, w} :=
  @DaoliKernelV2Export.oa7_trace_equiv_preserves_viability.{u, v, w}

namespace DaoEntry

def hExt (Chan : Type u) (Val : Type v) (G : (Chan → Val) → Prop) : Prop :=
  ∀ σ₁ σ₂, Dao.Core.Communication.AsyncInterleaving.StateEq σ₁ σ₂ → G σ₁ → G σ₂

def hEqv (Chan : Type u) (Val : Type v) (Ev : Type w)
    (act : Ev → Dao.Core.Structure.CausalPoset.FramedAction Chan Val)
    (w₁ w₂ : List Ev) : Prop :=
  Dao.Core.Communication.AsyncInterleaving.TraceEquiv
    (fun a b => Dao.Core.Structure.CausalPoset.SpacelikeActions (act a) (act b)) w₁ w₂

def hT1 (Chan : Type u) (Val : Type v) (Ev : Type w)
    (act : Ev → Dao.Core.Structure.CausalPoset.FramedAction Chan Val)
    (w₁ : List Ev) (σ τ₁ : Chan → Val) : Prop :=
  Dao.Core.Kernel.Unfolding.Trace
    (Dao.Core.Communication.AsyncInterleaving.framedProcess act) σ w₁ τ₁

def hT2 (Chan : Type u) (Val : Type v) (Ev : Type w)
    (act : Ev → Dao.Core.Structure.CausalPoset.FramedAction Chan Val)
    (w₂ : List Ev) (σ τ₂ : Chan → Val) : Prop :=
  Dao.Core.Kernel.Unfolding.Trace
    (Dao.Core.Communication.AsyncInterleaving.framedProcess act) σ w₂ τ₂

def hViab (Chan : Type u) (Val : Type v) (Ev : Type w)
    (act : Ev → Dao.Core.Structure.CausalPoset.FramedAction Chan Val)
    (G : (Chan → Val) → Prop) (τ₁ : Chan → Val) : Prop :=
  Dao.Core.Kernel.Fixpoint.ViabilityKernel
    (Dao.Core.Communication.AsyncInterleaving.framedProcess act) G τ₁

def conclusion (Chan : Type u) (Val : Type v) (Ev : Type w)
    (act : Ev → Dao.Core.Structure.CausalPoset.FramedAction Chan Val)
    (G : (Chan → Val) → Prop) (τ₂ : Chan → Val) : Prop :=
  Dao.Core.Kernel.Fixpoint.ViabilityKernel
    (Dao.Core.Communication.AsyncInterleaving.framedProcess act) G τ₂

end DaoEntry

set_option linter.unusedVariables false in
def DaoStatement : Prop :=
  ∀ {Chan : Type u} {Val : Type v} {Ev : Type w}
    (act : Ev → Dao.Core.Structure.CausalPoset.FramedAction Chan Val)
    {G : (Chan → Val) → Prop}
    (hExt : DaoEntry.hExt Chan Val G)
    {w₁ w₂ : List Ev}
    (hEqv : DaoEntry.hEqv Chan Val Ev act w₁ w₂)
    {σ τ₁ τ₂ : Chan → Val}
    (hT₁ : DaoEntry.hT1 Chan Val Ev act w₁ σ τ₁)
    (hT₂ : DaoEntry.hT2 Chan Val Ev act w₂ σ τ₂)
    (hViab : DaoEntry.hViab Chan Val Ev act G τ₁),
    DaoEntry.conclusion Chan Val Ev act G τ₂

theorem daoStatementIsDao : DaoStatement.{u, v, w} :=
  @Dao.Core.Communication.AsyncInterleaving.traceEquivPreservesViability.{u, v, w}

section Substitutions
set_option linter.unusedVariables false

def sigmaChan (Chan : Type u) (Val : Type v) (Ev : Type w)
    (act : Ev → DaoliKernelV2Export.oa7_FramedAction Chan Val)
    (G : (Chan → Val) → Prop) (hExt : WenEntry.hExt Chan Val G)
    (w1 w2 : DaoliKernelV2Export.oa7_List Ev) (hEqv : WenEntry.hEqv Chan Val Ev act w1 w2)
    (s t1 t2 : Chan → Val) (hT1 : WenEntry.hT1 Chan Val Ev act w1 s t1)
    (hT2 : WenEntry.hT2 Chan Val Ev act w2 s t2)
    (hViab : WenEntry.hViab Chan Val Ev act G t1) : Type u := Chan

def sigmaVal (Chan : Type u) (Val : Type v) (Ev : Type w)
    (act : Ev → DaoliKernelV2Export.oa7_FramedAction Chan Val)
    (G : (Chan → Val) → Prop) (hExt : WenEntry.hExt Chan Val G)
    (w1 w2 : DaoliKernelV2Export.oa7_List Ev) (hEqv : WenEntry.hEqv Chan Val Ev act w1 w2)
    (s t1 t2 : Chan → Val) (hT1 : WenEntry.hT1 Chan Val Ev act w1 s t1)
    (hT2 : WenEntry.hT2 Chan Val Ev act w2 s t2)
    (hViab : WenEntry.hViab Chan Val Ev act G t1) : Type v := Val

def sigmaEv (Chan : Type u) (Val : Type v) (Ev : Type w)
    (act : Ev → DaoliKernelV2Export.oa7_FramedAction Chan Val)
    (G : (Chan → Val) → Prop) (hExt : WenEntry.hExt Chan Val G)
    (w1 w2 : DaoliKernelV2Export.oa7_List Ev) (hEqv : WenEntry.hEqv Chan Val Ev act w1 w2)
    (s t1 t2 : Chan → Val) (hT1 : WenEntry.hT1 Chan Val Ev act w1 s t1)
    (hT2 : WenEntry.hT2 Chan Val Ev act w2 s t2)
    (hViab : WenEntry.hViab Chan Val Ev act G t1) : Type w := Ev

noncomputable def sigmaAct (Chan : Type u) (Val : Type v) (Ev : Type w)
    (act : Ev → DaoliKernelV2Export.oa7_FramedAction Chan Val)
    (G : (Chan → Val) → Prop) (hExt : WenEntry.hExt Chan Val G)
    (w1 w2 : DaoliKernelV2Export.oa7_List Ev) (hEqv : WenEntry.hEqv Chan Val Ev act w1 w2)
    (s t1 t2 : Chan → Val) (hT1 : WenEntry.hT1 Chan Val Ev act w1 s t1)
    (hT2 : WenEntry.hT2 Chan Val Ev act w2 s t2)
    (hViab : WenEntry.hViab Chan Val Ev act G t1) :
    Ev → Dao.Core.Structure.CausalPoset.FramedAction Chan Val :=
  fun e => faToDao (act e)

def sigmaG (Chan : Type u) (Val : Type v) (Ev : Type w)
    (act : Ev → DaoliKernelV2Export.oa7_FramedAction Chan Val)
    (G : (Chan → Val) → Prop) (hExt : WenEntry.hExt Chan Val G)
    (w1 w2 : DaoliKernelV2Export.oa7_List Ev) (hEqv : WenEntry.hEqv Chan Val Ev act w1 w2)
    (s t1 t2 : Chan → Val) (hT1 : WenEntry.hT1 Chan Val Ev act w1 s t1)
    (hT2 : WenEntry.hT2 Chan Val Ev act w2 s t2)
    (hViab : WenEntry.hViab Chan Val Ev act G t1) : (Chan → Val) → Prop := G

def sigmaW1 (Chan : Type u) (Val : Type v) (Ev : Type w)
    (act : Ev → DaoliKernelV2Export.oa7_FramedAction Chan Val)
    (G : (Chan → Val) → Prop) (hExt : WenEntry.hExt Chan Val G)
    (w1 w2 : DaoliKernelV2Export.oa7_List Ev) (hEqv : WenEntry.hEqv Chan Val Ev act w1 w2)
    (s t1 t2 : Chan → Val) (hT1 : WenEntry.hT1 Chan Val Ev act w1 s t1)
    (hT2 : WenEntry.hT2 Chan Val Ev act w2 s t2)
    (hViab : WenEntry.hViab Chan Val Ev act G t1) : List Ev := listToDao w1

def sigmaW2 (Chan : Type u) (Val : Type v) (Ev : Type w)
    (act : Ev → DaoliKernelV2Export.oa7_FramedAction Chan Val)
    (G : (Chan → Val) → Prop) (hExt : WenEntry.hExt Chan Val G)
    (w1 w2 : DaoliKernelV2Export.oa7_List Ev) (hEqv : WenEntry.hEqv Chan Val Ev act w1 w2)
    (s t1 t2 : Chan → Val) (hT1 : WenEntry.hT1 Chan Val Ev act w1 s t1)
    (hT2 : WenEntry.hT2 Chan Val Ev act w2 s t2)
    (hViab : WenEntry.hViab Chan Val Ev act G t1) : List Ev := listToDao w2

def sigmaS (Chan : Type u) (Val : Type v) (Ev : Type w)
    (act : Ev → DaoliKernelV2Export.oa7_FramedAction Chan Val)
    (G : (Chan → Val) → Prop) (hExt : WenEntry.hExt Chan Val G)
    (w1 w2 : DaoliKernelV2Export.oa7_List Ev) (hEqv : WenEntry.hEqv Chan Val Ev act w1 w2)
    (s t1 t2 : Chan → Val) (hT1 : WenEntry.hT1 Chan Val Ev act w1 s t1)
    (hT2 : WenEntry.hT2 Chan Val Ev act w2 s t2)
    (hViab : WenEntry.hViab Chan Val Ev act G t1) : Chan → Val := s

def sigmaT1 (Chan : Type u) (Val : Type v) (Ev : Type w)
    (act : Ev → DaoliKernelV2Export.oa7_FramedAction Chan Val)
    (G : (Chan → Val) → Prop) (hExt : WenEntry.hExt Chan Val G)
    (w1 w2 : DaoliKernelV2Export.oa7_List Ev) (hEqv : WenEntry.hEqv Chan Val Ev act w1 w2)
    (s t1 t2 : Chan → Val) (hT1 : WenEntry.hT1 Chan Val Ev act w1 s t1)
    (hT2 : WenEntry.hT2 Chan Val Ev act w2 s t2)
    (hViab : WenEntry.hViab Chan Val Ev act G t1) : Chan → Val := t1

def sigmaT2 (Chan : Type u) (Val : Type v) (Ev : Type w)
    (act : Ev → DaoliKernelV2Export.oa7_FramedAction Chan Val)
    (G : (Chan → Val) → Prop) (hExt : WenEntry.hExt Chan Val G)
    (w1 w2 : DaoliKernelV2Export.oa7_List Ev) (hEqv : WenEntry.hEqv Chan Val Ev act w1 w2)
    (s t1 t2 : Chan → Val) (hT1 : WenEntry.hT1 Chan Val Ev act w1 s t1)
    (hT2 : WenEntry.hT2 Chan Val Ev act w2 s t2)
    (hViab : WenEntry.hViab Chan Val Ev act G t1) : Chan → Val := t2

theorem hExtGlue (Chan : Type u) (Val : Type v) (Ev : Type w)
    (act : Ev → DaoliKernelV2Export.oa7_FramedAction Chan Val)
    (G : (Chan → Val) → Prop) (hExt : WenEntry.hExt Chan Val G)
    (w1 w2 : DaoliKernelV2Export.oa7_List Ev) (hEqv : WenEntry.hEqv Chan Val Ev act w1 w2)
    (s t1 t2 : Chan → Val) (hT1 : WenEntry.hT1 Chan Val Ev act w1 s t1)
    (hT2 : WenEntry.hT2 Chan Val Ev act w2 s t2)
    (hViab : WenEntry.hViab Chan Val Ev act G t1) :
    DaoEntry.hExt
      (sigmaChan Chan Val Ev act G hExt w1 w2 hEqv s t1 t2 hT1 hT2 hViab)
      (sigmaVal Chan Val Ev act G hExt w1 w2 hEqv s t1 t2 hT1 hT2 hViab)
      (sigmaG Chan Val Ev act G hExt w1 w2 hEqv s t1 t2 hT1 hT2 hViab) :=
  fun σ₁ σ₂ hEq => hExt σ₁ σ₂ ((stateEqIff σ₁ σ₂).mpr hEq)

theorem hEqvGlue (Chan : Type u) (Val : Type v) (Ev : Type w)
    (act : Ev → DaoliKernelV2Export.oa7_FramedAction Chan Val)
    (G : (Chan → Val) → Prop) (hExt : WenEntry.hExt Chan Val G)
    (w1 w2 : DaoliKernelV2Export.oa7_List Ev) (hEqv : WenEntry.hEqv Chan Val Ev act w1 w2)
    (s t1 t2 : Chan → Val) (hT1 : WenEntry.hT1 Chan Val Ev act w1 s t1)
    (hT2 : WenEntry.hT2 Chan Val Ev act w2 s t2)
    (hViab : WenEntry.hViab Chan Val Ev act G t1) :
    DaoEntry.hEqv
      (sigmaChan Chan Val Ev act G hExt w1 w2 hEqv s t1 t2 hT1 hT2 hViab)
      (sigmaVal Chan Val Ev act G hExt w1 w2 hEqv s t1 t2 hT1 hT2 hViab)
      (sigmaEv Chan Val Ev act G hExt w1 w2 hEqv s t1 t2 hT1 hT2 hViab)
      (sigmaAct Chan Val Ev act G hExt w1 w2 hEqv s t1 t2 hT1 hT2 hViab)
      (sigmaW1 Chan Val Ev act G hExt w1 w2 hEqv s t1 t2 hT1 hT2 hViab)
      (sigmaW2 Chan Val Ev act G hExt w1 w2 hEqv s t1 t2 hT1 hT2 hViab) :=
  traceEquivToDao act hEqv

theorem hT1Glue (Chan : Type u) (Val : Type v) (Ev : Type w)
    (act : Ev → DaoliKernelV2Export.oa7_FramedAction Chan Val)
    (G : (Chan → Val) → Prop) (hExt : WenEntry.hExt Chan Val G)
    (w1 w2 : DaoliKernelV2Export.oa7_List Ev) (hEqv : WenEntry.hEqv Chan Val Ev act w1 w2)
    (s t1 t2 : Chan → Val) (hT1 : WenEntry.hT1 Chan Val Ev act w1 s t1)
    (hT2 : WenEntry.hT2 Chan Val Ev act w2 s t2)
    (hViab : WenEntry.hViab Chan Val Ev act G t1) :
    DaoEntry.hT1
      (sigmaChan Chan Val Ev act G hExt w1 w2 hEqv s t1 t2 hT1 hT2 hViab)
      (sigmaVal Chan Val Ev act G hExt w1 w2 hEqv s t1 t2 hT1 hT2 hViab)
      (sigmaEv Chan Val Ev act G hExt w1 w2 hEqv s t1 t2 hT1 hT2 hViab)
      (sigmaAct Chan Val Ev act G hExt w1 w2 hEqv s t1 t2 hT1 hT2 hViab)
      (sigmaW1 Chan Val Ev act G hExt w1 w2 hEqv s t1 t2 hT1 hT2 hViab)
      (sigmaS Chan Val Ev act G hExt w1 w2 hEqv s t1 t2 hT1 hT2 hViab)
      (sigmaT1 Chan Val Ev act G hExt w1 w2 hEqv s t1 t2 hT1 hT2 hViab) :=
  traceToDao act hT1

theorem hT2Glue (Chan : Type u) (Val : Type v) (Ev : Type w)
    (act : Ev → DaoliKernelV2Export.oa7_FramedAction Chan Val)
    (G : (Chan → Val) → Prop) (hExt : WenEntry.hExt Chan Val G)
    (w1 w2 : DaoliKernelV2Export.oa7_List Ev) (hEqv : WenEntry.hEqv Chan Val Ev act w1 w2)
    (s t1 t2 : Chan → Val) (hT1 : WenEntry.hT1 Chan Val Ev act w1 s t1)
    (hT2 : WenEntry.hT2 Chan Val Ev act w2 s t2)
    (hViab : WenEntry.hViab Chan Val Ev act G t1) :
    DaoEntry.hT2
      (sigmaChan Chan Val Ev act G hExt w1 w2 hEqv s t1 t2 hT1 hT2 hViab)
      (sigmaVal Chan Val Ev act G hExt w1 w2 hEqv s t1 t2 hT1 hT2 hViab)
      (sigmaEv Chan Val Ev act G hExt w1 w2 hEqv s t1 t2 hT1 hT2 hViab)
      (sigmaAct Chan Val Ev act G hExt w1 w2 hEqv s t1 t2 hT1 hT2 hViab)
      (sigmaW2 Chan Val Ev act G hExt w1 w2 hEqv s t1 t2 hT1 hT2 hViab)
      (sigmaS Chan Val Ev act G hExt w1 w2 hEqv s t1 t2 hT1 hT2 hViab)
      (sigmaT2 Chan Val Ev act G hExt w1 w2 hEqv s t1 t2 hT1 hT2 hViab) :=
  traceToDao act hT2

theorem hViabGlue (Chan : Type u) (Val : Type v) (Ev : Type w)
    (act : Ev → DaoliKernelV2Export.oa7_FramedAction Chan Val)
    (G : (Chan → Val) → Prop) (hExt : WenEntry.hExt Chan Val G)
    (w1 w2 : DaoliKernelV2Export.oa7_List Ev) (hEqv : WenEntry.hEqv Chan Val Ev act w1 w2)
    (s t1 t2 : Chan → Val) (hT1 : WenEntry.hT1 Chan Val Ev act w1 s t1)
    (hT2 : WenEntry.hT2 Chan Val Ev act w2 s t2)
    (hViab : WenEntry.hViab Chan Val Ev act G t1) :
    DaoEntry.hViab
      (sigmaChan Chan Val Ev act G hExt w1 w2 hEqv s t1 t2 hT1 hT2 hViab)
      (sigmaVal Chan Val Ev act G hExt w1 w2 hEqv s t1 t2 hT1 hT2 hViab)
      (sigmaEv Chan Val Ev act G hExt w1 w2 hEqv s t1 t2 hT1 hT2 hViab)
      (sigmaAct Chan Val Ev act G hExt w1 w2 hEqv s t1 t2 hT1 hT2 hViab)
      (sigmaG Chan Val Ev act G hExt w1 w2 hEqv s t1 t2 hT1 hT2 hViab)
      (sigmaT1 Chan Val Ev act G hExt w1 w2 hEqv s t1 t2 hT1 hT2 hViab) :=
  (viabilityIffOfWenAct act G t1).mp hViab

theorem conclusionGlue (Chan : Type u) (Val : Type v) (Ev : Type w)
    (act : Ev → DaoliKernelV2Export.oa7_FramedAction Chan Val)
    (G : (Chan → Val) → Prop) (hExt : WenEntry.hExt Chan Val G)
    (w1 w2 : DaoliKernelV2Export.oa7_List Ev) (hEqv : WenEntry.hEqv Chan Val Ev act w1 w2)
    (s t1 t2 : Chan → Val) (hT1 : WenEntry.hT1 Chan Val Ev act w1 s t1)
    (hT2 : WenEntry.hT2 Chan Val Ev act w2 s t2)
    (hViab : WenEntry.hViab Chan Val Ev act G t1)
    (hDao : DaoEntry.conclusion
      (sigmaChan Chan Val Ev act G hExt w1 w2 hEqv s t1 t2 hT1 hT2 hViab)
      (sigmaVal Chan Val Ev act G hExt w1 w2 hEqv s t1 t2 hT1 hT2 hViab)
      (sigmaEv Chan Val Ev act G hExt w1 w2 hEqv s t1 t2 hT1 hT2 hViab)
      (sigmaAct Chan Val Ev act G hExt w1 w2 hEqv s t1 t2 hT1 hT2 hViab)
      (sigmaG Chan Val Ev act G hExt w1 w2 hEqv s t1 t2 hT1 hT2 hViab)
      (sigmaT2 Chan Val Ev act G hExt w1 w2 hEqv s t1 t2 hT1 hT2 hViab)) :
    WenEntry.conclusion Chan Val Ev act G t2 :=
  (viabilityIffOfWenAct act G t2).mpr hDao

end Substitutions

theorem wenFromDao : WenStatement.{u, v, w} :=
  fun Chan Val Ev act G hExt w1 w2 hEqv s t1 t2 hT1 hT2 hViab =>
    conclusionGlue Chan Val Ev act G hExt w1 w2 hEqv s t1 t2 hT1 hT2 hViab
      (@Dao.Core.Communication.AsyncInterleaving.traceEquivPreservesViability.{u, v, w}
        (sigmaChan Chan Val Ev act G hExt w1 w2 hEqv s t1 t2 hT1 hT2 hViab)
        (sigmaVal Chan Val Ev act G hExt w1 w2 hEqv s t1 t2 hT1 hT2 hViab)
        (sigmaEv Chan Val Ev act G hExt w1 w2 hEqv s t1 t2 hT1 hT2 hViab)
        (sigmaAct Chan Val Ev act G hExt w1 w2 hEqv s t1 t2 hT1 hT2 hViab)
        (sigmaG Chan Val Ev act G hExt w1 w2 hEqv s t1 t2 hT1 hT2 hViab)
        (hExtGlue Chan Val Ev act G hExt w1 w2 hEqv s t1 t2 hT1 hT2 hViab)
        (sigmaW1 Chan Val Ev act G hExt w1 w2 hEqv s t1 t2 hT1 hT2 hViab)
        (sigmaW2 Chan Val Ev act G hExt w1 w2 hEqv s t1 t2 hT1 hT2 hViab)
        (hEqvGlue Chan Val Ev act G hExt w1 w2 hEqv s t1 t2 hT1 hT2 hViab)
        (sigmaS Chan Val Ev act G hExt w1 w2 hEqv s t1 t2 hT1 hT2 hViab)
        (sigmaT1 Chan Val Ev act G hExt w1 w2 hEqv s t1 t2 hT1 hT2 hViab)
        (sigmaT2 Chan Val Ev act G hExt w1 w2 hEqv s t1 t2 hT1 hT2 hViab)
        (hT1Glue Chan Val Ev act G hExt w1 w2 hEqv s t1 t2 hT1 hT2 hViab)
        (hT2Glue Chan Val Ev act G hExt w1 w2 hEqv s t1 t2 hT1 hT2 hViab)
        (hViabGlue Chan Val Ev act G hExt w1 w2 hEqv s t1 t2 hT1 hT2 hViab))

theorem daoFromWen : DaoStatement.{u, v, w} :=
  fun {Chan Val Ev} act {G} hExt {w₁ w₂} hEqv {σ τ₁ τ₂} hT₁ hT₂ hViab =>
    (viabilityIffOfDaoAct act G τ₂).mp
      (@DaoliKernelV2Export.oa7_trace_equiv_preserves_viability.{u, v, w}
        Chan Val Ev (fun e => faFromDao (act e)) G
        (fun σ₁ σ₂ hEq => hExt σ₁ σ₂ ((stateEqIff σ₁ σ₂).mp hEq))
        (listFromDao w₁) (listFromDao w₂)
        (traceEquivFromDao act hEqv)
        σ τ₁ τ₂
        (traceFromDao act hT₁)
        (traceFromDao act hT₂)
        ((viabilityIffOfDaoAct act G τ₁).mpr hViab))

def spec : Guard.Spec where
  id := "oa7_trace_equiv_preserves_viability"
  wenZh := "马迹保永活"
  wenEn := "oa7_trace_equiv_preserves_viability"
  wenUnit := "DAO-ORTHOGONAL-AXES-A"
  wenFile := "wen/examples/general/canon/10_orthogonal_axes_and_situated.gwen"
  wenThm := ``DaoliKernelV2Export.oa7_trace_equiv_preserves_viability
  daoThm := ``Dao.Core.Communication.AsyncInterleaving.traceEquivPreservesViability
  daoFile := "formal/Dao/Core/Communication/AsyncInterleaving.lean"
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  dataBridges := [
    (``DaoliKernelV2Export.False, ``False, ``falseIff),
    (``DaoliKernelV2Export.Eq, ``Eq, ``eqIff),
    (``DaoliKernelV2Export.Exists, ``Exists, ``existsIff),
    (``DaoliKernelV2Export.Bool, ``Bool, ``boolLeftInv),
    (``DaoliKernelV2Export.oa7_List, ``List, ``listLeftInv),
    (``DaoliKernelV2Export.oa7_FramedAction, ``Dao.Core.Structure.CausalPoset.FramedAction, ``faExecToDao),
    (``DaoliKernelV2Export.oa7_Trace, ``Dao.Core.Kernel.Unfolding.Trace, ``traceToDao),
    (``DaoliKernelV2Export.oa7_TraceEquiv, ``Dao.Core.Communication.AsyncInterleaving.TraceEquiv, ``traceEquivToDao)]
  helpers := [
    ``boolToDao, ``boolFromDao, ``boolRightInv, ``boolEqTrueIff, ``boolEqFalseIff,
    ``listToDao, ``listFromDao, ``listRightInv, ``appendToDao, ``appendFromDao,
    ``faToDao, ``faFromDao, ``faReadMemToDao, ``faWriteMemToDao,
    ``faReadMemFromDao, ``faWriteMemFromDao, ``faExecFromDao,
    ``stateEqIff, ``spacelikeToDao, ``spacelikeFromDao,
    ``traceFromDao, ``traceToWenOfFaToDao, ``traceToDaoOfFaFromDao,
    ``traceEquivFromDao, ``viabilityIffOfWenAct, ``viabilityIffOfDaoAct]
  wenFromDao := ``wenFromDao
  daoFromWen := ``daoFromWen
  grade := "c"
  relation := "instance"
  specialised := "universe-polymorphic Class 7 Mazurkiewicz TraceEquiv preservation of ViabilityKernel across FramedAction/SpacelikeActions/Trace (zero carrier restriction)"
  wenSide := [
    { sort := "carrier", index := 0, name := "Chan" },
    { sort := "carrier", index := 1, name := "Val" },
    { sort := "carrier", index := 2, name := "Ev" },
    { sort := "carrier", index := 3, name := "act" },
    { sort := "carrier", index := 4, name := "G" },
    { sort := "premise", index := 5, name := "hExt", entry := ``WenEntry.hExt },
    { sort := "carrier", index := 6, name := "w1" },
    { sort := "carrier", index := 7, name := "w2" },
    { sort := "premise", index := 8, name := "hEqv", entry := ``WenEntry.hEqv },
    { sort := "carrier", index := 9, name := "s" },
    { sort := "carrier", index := 10, name := "t1" },
    { sort := "carrier", index := 11, name := "t2" },
    { sort := "premise", index := 12, name := "hT1", entry := ``WenEntry.hT1 },
    { sort := "premise", index := 13, name := "hT2", entry := ``WenEntry.hT2 },
    { sort := "premise", index := 14, name := "hViab", entry := ``WenEntry.hViab },
    { sort := "conclusion", index := 15, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "carrier", index := 0, name := "Chan", glue := ``sigmaChan },
    { sort := "carrier", index := 1, name := "Val", glue := ``sigmaVal },
    { sort := "carrier", index := 2, name := "Ev", glue := ``sigmaEv },
    { sort := "carrier", index := 3, name := "act", glue := ``sigmaAct },
    { sort := "carrier", index := 4, name := "G", glue := ``sigmaG },
    { sort := "premise", index := 5, name := "hExt", entry := ``DaoEntry.hExt, glue := ``hExtGlue },
    { sort := "carrier", index := 6, name := "w₁", glue := ``sigmaW1 },
    { sort := "carrier", index := 7, name := "w₂", glue := ``sigmaW2 },
    { sort := "premise", index := 8, name := "hEqv", entry := ``DaoEntry.hEqv, glue := ``hEqvGlue },
    { sort := "carrier", index := 9, name := "σ", glue := ``sigmaS },
    { sort := "carrier", index := 10, name := "τ₁", glue := ``sigmaT1 },
    { sort := "carrier", index := 11, name := "τ₂", glue := ``sigmaT2 },
    { sort := "premise", index := 12, name := "hT₁", entry := ``DaoEntry.hT1, glue := ``hT1Glue },
    { sort := "premise", index := 13, name := "hT₂", entry := ``DaoEntry.hT2, glue := ``hT2Glue },
    { sort := "premise", index := 14, name := "hViab", entry := ``DaoEntry.hViab, glue := ``hViabGlue },
    { sort := "conclusion", index := 15, name := "conclusion", entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]

#eval Guard.run spec `WenBridges.General.OrthogonalAxesSituated.TraceEquivViability

#print axioms wenStatementIsExport
#print axioms daoStatementIsDao
#print axioms hExtGlue
#print axioms hEqvGlue
#print axioms hT1Glue
#print axioms hT2Glue
#print axioms hViabGlue
#print axioms conclusionGlue
#print axioms wenFromDao
#print axioms daoFromWen

end TraceEquivViability

/-! ## 3. `强均单调|oa8_k_coalition_strong_eq_mono` ↔ `StrategicMultiAgent.kCoalitionStrongEqMono` -/

namespace KCoalitionMono

open WenCone.oa8_k_coalition_strong_eq_mono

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

theorem natAddToDao : ∀ a b, natToDao (DaoliKernelV2Export.add a b) = Nat.add (natToDao a) (natToDao b)
  | .zero, b => eqSymm (natZeroAdd (natToDao b))
  | .succ a, b =>
      eqTrans (eqCongrArg Nat.succ (natAddToDao a b)) (eqSymm (natSuccAdd (natToDao a) (natToDao b)))

theorem natAddFromDao : ∀ a b, natFromDao (Nat.add a b) = DaoliKernelV2Export.add (natFromDao a) (natFromDao b)
  | Nat.zero, b => eqCongrArg natFromDao (natZeroAdd b)
  | Nat.succ a, b =>
      eqTrans (eqCongrArg natFromDao (natSuccAdd a b))
        (eqCongrArg DaoliKernelV2Export.Nat.succ (natAddFromDao a b))

theorem natLeIff (a b : DaoliKernelV2Export.Nat) :
    DaoliKernelV2Export.DLe a b ↔ Nat.le (natToDao a) (natToDao b) :=
  ⟨fun h =>
    DaoliKernelV2Export.Exists.rec (motive := fun _ => Nat.le (natToDao a) (natToDao b))
      (fun k hk =>
        eqSubst (p := fun z => Nat.le (natToDao a) z)
          (eqTrans (eqSymm (natAddToDao a k)) (eqCongrArg natToDao ((eqIff _ _).mp hk)))
          (leAddRight (natToDao a) (natToDao k))) h,
   fun h =>
    Exists.rec (motive := fun _ => DaoliKernelV2Export.DLe a b)
      (fun k hk =>
        DaoliKernelV2Export.Exists.intro _ _ (natFromDao k)
          ((eqIff _ _).mpr
            (eqTrans
              (eqSymm (eqTrans (natAddFromDao (natToDao a) k)
                (eqCongrArg (fun z => DaoliKernelV2Export.add z (natFromDao k)) (natLeftInv a))))
              (eqTrans (eqCongrArg natFromDao hk) (natLeftInv b)))))
      (leSubExists h)⟩

def listToDao {α : Type u} : DaoliKernelV2Export.oa8_List α → List α
  | .nil _ => []
  | .cons _ hd tl => hd :: listToDao tl

def listFromDao {α : Type u} : List α → DaoliKernelV2Export.oa8_List α
  | [] => .nil α
  | hd :: tl => .cons α hd (listFromDao tl)

theorem listLeftInv {α : Type u} : ∀ l : DaoliKernelV2Export.oa8_List α, listFromDao (listToDao l) = l
  | .nil _ => Eq.refl _
  | .cons _ hd tl => eqCongrArg (DaoliKernelV2Export.oa8_List.cons α hd) (listLeftInv tl)

theorem listRightInv {α : Type u} : ∀ l : List α, listToDao (listFromDao l) = l
  | [] => Eq.refl []
  | hd :: tl => eqCongrArg (List.cons hd) (listRightInv tl)

theorem lengthToDao {α : Type u} : ∀ l : DaoliKernelV2Export.oa8_List α,
    natToDao (DaoliKernelV2Export.oa8_length α l) = (listToDao l).length
  | .nil _ => Eq.refl Nat.zero
  | .cons _ _ tl => eqCongrArg Nat.succ (lengthToDao tl)

theorem lengthFromDao {α : Type u} : ∀ l : List α,
    natToDao (DaoliKernelV2Export.oa8_length α (listFromDao l)) = l.length
  | [] => Eq.refl Nat.zero
  | _ :: tl => eqCongrArg Nat.succ (lengthFromDao tl)

theorem memToDao {α : Type u} {x : α} {l : DaoliKernelV2Export.oa8_List α}
    (h : DaoliKernelV2Export.oa8_Mem α x l) : x ∈ listToDao l :=
  DaoliKernelV2Export.oa8_Mem.rec (motive := fun l0 _ => x ∈ listToDao l0)
    (fun as => List.Mem.head (listToDao as))
    (fun b _ _ ih => List.Mem.tail b ih) h

theorem memFromDao {α : Type u} {x : α} {l : List α} (h : x ∈ l) :
    DaoliKernelV2Export.oa8_Mem α x (listFromDao l) :=
  List.Mem.rec (motive := fun l0 _ => DaoliKernelV2Export.oa8_Mem α x (listFromDao l0))
    (fun as => DaoliKernelV2Export.oa8_Mem.head α x (listFromDao as))
    (fun b {tl} _ ih => DaoliKernelV2Export.oa8_Mem.tail α x b (listFromDao tl) ih)
    h

theorem memIff {α : Type u} (x : α) (l : DaoliKernelV2Export.oa8_List α) :
    DaoliKernelV2Export.oa8_Mem α x l ↔ x ∈ listToDao l :=
  ⟨memToDao, fun h => eqSubst (p := fun z => DaoliKernelV2Export.oa8_Mem α x z) (listLeftInv l) (memFromDao h)⟩

theorem memIffFrom {α : Type u} (x : α) (l : List α) :
    DaoliKernelV2Export.oa8_Mem α x (listFromDao l) ↔ x ∈ l :=
  ⟨fun h => eqSubst (p := fun z => x ∈ z) (listRightInv l) (memToDao h), memFromDao⟩

theorem memToListPairwiseNe {α : Type u} {a : α} {l : List α}
    (hall : ∀ b, b ∈ l → a ≠ b) (h : a ∈ l) : False :=
  hall a h (Eq.refl a)

theorem notMemToAllNe {α : Type u} {a : α} {l : List α}
    (hnot : ¬ (a ∈ l)) (b : α) (hb : b ∈ l) : a ≠ b :=
  fun hEq => hnot (eqSubst (p := fun z => z ∈ l) (eqSymm hEq) hb)

theorem nodupToDao {α : Type u} {l : DaoliKernelV2Export.oa8_List α}
    (h : DaoliKernelV2Export.oa8_Nodup α l) : (listToDao l).Nodup :=
  DaoliKernelV2Export.oa8_Nodup.rec (motive := fun l0 _ => (listToDao l0).Nodup)
    List.Pairwise.nil
    (fun a tl hNot _ ih =>
      List.Pairwise.cons (notMemToAllNe (fun hm => falseIff.mp (hNot ((memIff a tl).mpr hm)))) ih)
    h

theorem nodupFromDao {α : Type u} {l : List α} (h : l.Nodup) :
    DaoliKernelV2Export.oa8_Nodup α (listFromDao l) :=
  List.Pairwise.rec (motive := fun l0 _ => DaoliKernelV2Export.oa8_Nodup α (listFromDao l0))
    (DaoliKernelV2Export.oa8_Nodup.nil α)
    (fun {a tl} hAll _ ih =>
      DaoliKernelV2Export.oa8_Nodup.cons α a (listFromDao tl)
        (fun hm => falseIff.mpr (memToListPairwiseNe hAll ((memIffFrom a tl).mp hm)))
        ih)
    h

theorem nodupIff {α : Type u} (l : DaoliKernelV2Export.oa8_List α) :
    DaoliKernelV2Export.oa8_Nodup α l ↔ (listToDao l).Nodup :=
  ⟨nodupToDao, fun h => eqSubst (p := fun z => DaoliKernelV2Export.oa8_Nodup α z) (listLeftInv l) (nodupFromDao h)⟩

noncomputable def gameToDao {I : Type u} {Act : I → Type v} {Out : Type w}
    (G : DaoliKernelV2Export.oa8_StrategicGame I Act Out) :
    Dao.Core.Extensions.StrategicMultiAgent.StrategicGame I Act Out :=
  DaoliKernelV2Export.oa8_StrategicGame.rec
    (motive := fun _ => Dao.Core.Extensions.StrategicMultiAgent.StrategicGame I Act Out)
    (fun out pr pe =>
      { outcome := out
        pref := pr
        prefExt := fun i a₁ a₂ b₁ b₂ ha hb =>
          pe i a₁ a₂ b₁ b₂ (fun j => (eqIff _ _).mpr (ha j)) (fun j => (eqIff _ _).mpr (hb j)) })
    G

def gameFromDao {I : Type u} {Act : I → Type v} {Out : Type w}
    (G : Dao.Core.Extensions.StrategicMultiAgent.StrategicGame I Act Out) :
    DaoliKernelV2Export.oa8_StrategicGame I Act Out :=
  DaoliKernelV2Export.oa8_StrategicGame.mk I Act Out G.outcome G.pref
    (fun i a₁ a₂ b₁ b₂ ha hb =>
      G.prefExt i a₁ a₂ b₁ b₂ (fun j => (eqIff _ _).mp (ha j)) (fun j => (eqIff _ _).mp (hb j)))

theorem gameOutcomeToDao {I : Type u} {Act : I → Type v} {Out : Type w}
    (G : DaoliKernelV2Export.oa8_StrategicGame I Act Out) (a : ∀ i, Act i) :
    (gameToDao G).outcome a = DaoliKernelV2Export.oa8_sg_outcome I Act Out G a :=
  DaoliKernelV2Export.oa8_StrategicGame.rec
    (motive := fun x => (gameToDao x).outcome a = DaoliKernelV2Export.oa8_sg_outcome I Act Out x a)
    (fun _ _ _ => Eq.refl _) G

theorem gamePrefToDao {I : Type u} {Act : I → Type v} {Out : Type w}
    (G : DaoliKernelV2Export.oa8_StrategicGame I Act Out) (i : I) (o₁ o₂ : Out) :
    (gameToDao G).pref i o₁ o₂ ↔ DaoliKernelV2Export.oa8_sg_pref I Act Out G i o₁ o₂ :=
  DaoliKernelV2Export.oa8_StrategicGame.rec
    (motive := fun x => (gameToDao x).pref i o₁ o₂ ↔ DaoliKernelV2Export.oa8_sg_pref I Act Out x i o₁ o₂)
    (fun _ _ _ => iffRefl _) G

theorem coalitionDevIff {I : Type u} {Act : I → Type v}
    (C : DaoliKernelV2Export.oa8_List I) (a a' : ∀ i, Act i) :
    DaoliKernelV2Export.oa8_CoalitionDev I Act C a a' ↔
      Dao.Core.Extensions.StrategicMultiAgent.CoalitionDev (listToDao C) a a' :=
  ⟨fun h j hj => (eqIff _ _).mp (h j ((notIff (memIff j C)).mpr hj)),
   fun h j hj => (eqIff _ _).mpr (h j ((notIff (memIff j C)).mp hj))⟩

theorem kStrongIffOfWenGame {I : Type u} {Act : I → Type v} {Out : Type w}
    (G : DaoliKernelV2Export.oa8_StrategicGame I Act Out)
    (k : DaoliKernelV2Export.Nat) (a : ∀ i, Act i) :
    DaoliKernelV2Export.oa8_KCoalitionStrongEq I Act Out G k a ↔
      Dao.Core.Extensions.StrategicMultiAgent.KCoalitionStrongEq (gameToDao G) (natToDao k) a :=
  ⟨fun h C hNd h1 hLe a' hDev hAll =>
    falseIff.mp
      (h (listFromDao C) (nodupFromDao hNd)
        ((natLeIff (.succ .zero) _).mpr (eqSubst (p := fun z => Nat.le 1 z) (eqSymm (lengthFromDao C)) h1))
        ((natLeIff _ k).mpr (eqSubst (p := fun z => Nat.le z (natToDao k)) (eqSymm (lengthFromDao C)) hLe))
        a'
        (fun j hj => (eqIff _ _).mpr (hDev j (fun hm => falseIff.mp (hj ((memIffFrom j C).mpr hm)))))
        (fun i hi =>
          (gamePrefToDao G i _ _).mp
            (eqSubst (p := fun z => (gameToDao G).pref i z _) (gameOutcomeToDao G a)
              (eqSubst (p := fun z => (gameToDao G).pref i _ z) (gameOutcomeToDao G a')
                (hAll i ((memIffFrom i C).mp hi)))))),
   fun h C hNd h1 hLe a' hDev hAll =>
    falseIff.mpr
      (h (listToDao C) (nodupToDao hNd)
        (eqSubst (p := fun z => Nat.le 1 z) (lengthToDao C) ((natLeIff (.succ .zero) _).mp h1))
        (eqSubst (p := fun z => Nat.le z (natToDao k)) (lengthToDao C) ((natLeIff _ k).mp hLe))
        a' ((coalitionDevIff C a a').mp hDev)
        (fun i hi =>
          eqSubst (p := fun z => (gameToDao G).pref i z _) (eqSymm (gameOutcomeToDao G a))
            (eqSubst (p := fun z => (gameToDao G).pref i _ z) (eqSymm (gameOutcomeToDao G a'))
              ((gamePrefToDao G i _ _).mpr (hAll i ((memIff i C).mpr hi))))))⟩

theorem kStrongIffOfDaoGame {I : Type u} {Act : I → Type v} {Out : Type w}
    (G : Dao.Core.Extensions.StrategicMultiAgent.StrategicGame I Act Out)
    (k : Nat) (a : ∀ i, Act i) :
    DaoliKernelV2Export.oa8_KCoalitionStrongEq I Act Out (gameFromDao G) (natFromDao k) a ↔
      Dao.Core.Extensions.StrategicMultiAgent.KCoalitionStrongEq G k a :=
  ⟨fun h C hNd h1 hLe a' hDev hAll =>
    falseIff.mp
      (h (listFromDao C) (nodupFromDao hNd)
        ((natLeIff (.succ .zero) _).mpr (eqSubst (p := fun z => Nat.le 1 z) (eqSymm (lengthFromDao C)) h1))
        ((natLeIff _ (natFromDao k)).mpr
          (eqSubst (p := fun z => Nat.le _ z) (eqSymm (natRightInv k))
            (eqSubst (p := fun z => Nat.le z k) (eqSymm (lengthFromDao C)) hLe)))
        a'
        (fun j hj => (eqIff _ _).mpr (hDev j (fun hm => falseIff.mp (hj ((memIffFrom j C).mpr hm)))))
        (fun i hi => hAll i ((memIffFrom i C).mp hi))),
   fun h C hNd h1 hLe a' hDev hAll =>
    falseIff.mpr
      (h (listToDao C) (nodupToDao hNd)
        (eqSubst (p := fun z => Nat.le 1 z) (lengthToDao C) ((natLeIff (.succ .zero) _).mp h1))
        (eqSubst (p := fun z => Nat.le (listToDao C).length z) (natRightInv k)
          (eqSubst (p := fun z => Nat.le z (natToDao (natFromDao k))) (lengthToDao C)
            ((natLeIff _ (natFromDao k)).mp hLe)))
        a' ((coalitionDevIff C a a').mp hDev)
        (fun i hi => hAll i ((memIff i C).mpr hi)))⟩

namespace WenEntry

def hk (k1 k2 : DaoliKernelV2Export.Nat) : Prop :=
  DaoliKernelV2Export.DLe k1 k2

def h (I : Type u) (Act : I → Type v) (Out : Type w)
    (G : DaoliKernelV2Export.oa8_StrategicGame I Act Out)
    (k2 : DaoliKernelV2Export.Nat) (a : ∀ i, Act i) : Prop :=
  DaoliKernelV2Export.oa8_KCoalitionStrongEq I Act Out G k2 a

def conclusion (I : Type u) (Act : I → Type v) (Out : Type w)
    (G : DaoliKernelV2Export.oa8_StrategicGame I Act Out)
    (k1 : DaoliKernelV2Export.Nat) (a : ∀ i, Act i) : Prop :=
  DaoliKernelV2Export.oa8_KCoalitionStrongEq I Act Out G k1 a

end WenEntry

set_option linter.unusedVariables false in
def WenStatement : Prop :=
  ∀ (I : Type u) (Act : I → Type v) (Out : Type w)
    (G : DaoliKernelV2Export.oa8_StrategicGame I Act Out)
    (k1 k2 : DaoliKernelV2Export.Nat)
    (hk : WenEntry.hk k1 k2)
    (a : ∀ i, Act i)
    (h : WenEntry.h I Act Out G k2 a),
    WenEntry.conclusion I Act Out G k1 a

theorem wenStatementIsExport : WenStatement.{u, v, w} :=
  @DaoliKernelV2Export.oa8_k_coalition_strong_eq_mono.{u, v, w}

namespace DaoEntry

def hk (k₁ k₂ : Nat) : Prop := k₁ ≤ k₂

def h (I : Type u) (Act : I → Type v) (Out : Type w)
    (G : Dao.Core.Extensions.StrategicMultiAgent.StrategicGame I Act Out)
    (k₂ : Nat) (a : ∀ i, Act i) : Prop :=
  Dao.Core.Extensions.StrategicMultiAgent.KCoalitionStrongEq G k₂ a

def conclusion (I : Type u) (Act : I → Type v) (Out : Type w)
    (G : Dao.Core.Extensions.StrategicMultiAgent.StrategicGame I Act Out)
    (k₁ : Nat) (a : ∀ i, Act i) : Prop :=
  Dao.Core.Extensions.StrategicMultiAgent.KCoalitionStrongEq G k₁ a

end DaoEntry

set_option linter.unusedVariables false in
def DaoStatement : Prop :=
  ∀ {I : Type u} {Act : I → Type v} {Out : Type w}
    {G : Dao.Core.Extensions.StrategicMultiAgent.StrategicGame I Act Out}
    {k₁ k₂ : Nat} (hk : DaoEntry.hk k₁ k₂) {a : ∀ i, Act i}
    (h : DaoEntry.h I Act Out G k₂ a),
    DaoEntry.conclusion I Act Out G k₁ a

theorem daoStatementIsDao : DaoStatement.{u, v, w} :=
  @Dao.Core.Extensions.StrategicMultiAgent.kCoalitionStrongEqMono.{u, v, w}

section Substitutions
set_option linter.unusedVariables false

def sigmaI (I : Type u) (Act : I → Type v) (Out : Type w)
    (G : DaoliKernelV2Export.oa8_StrategicGame I Act Out)
    (k1 k2 : DaoliKernelV2Export.Nat) (hk : WenEntry.hk k1 k2)
    (a : ∀ i, Act i) (h : WenEntry.h I Act Out G k2 a) : Type u := I

def sigmaAct (I : Type u) (Act : I → Type v) (Out : Type w)
    (G : DaoliKernelV2Export.oa8_StrategicGame I Act Out)
    (k1 k2 : DaoliKernelV2Export.Nat) (hk : WenEntry.hk k1 k2)
    (a : ∀ i, Act i) (h : WenEntry.h I Act Out G k2 a) : I → Type v := Act

def sigmaOut (I : Type u) (Act : I → Type v) (Out : Type w)
    (G : DaoliKernelV2Export.oa8_StrategicGame I Act Out)
    (k1 k2 : DaoliKernelV2Export.Nat) (hk : WenEntry.hk k1 k2)
    (a : ∀ i, Act i) (h : WenEntry.h I Act Out G k2 a) : Type w := Out

noncomputable def sigmaG (I : Type u) (Act : I → Type v) (Out : Type w)
    (G : DaoliKernelV2Export.oa8_StrategicGame I Act Out)
    (k1 k2 : DaoliKernelV2Export.Nat) (hk : WenEntry.hk k1 k2)
    (a : ∀ i, Act i) (h : WenEntry.h I Act Out G k2 a) :
    Dao.Core.Extensions.StrategicMultiAgent.StrategicGame I Act Out := gameToDao G

def sigmaK1 (I : Type u) (Act : I → Type v) (Out : Type w)
    (G : DaoliKernelV2Export.oa8_StrategicGame I Act Out)
    (k1 k2 : DaoliKernelV2Export.Nat) (hk : WenEntry.hk k1 k2)
    (a : ∀ i, Act i) (h : WenEntry.h I Act Out G k2 a) : Nat := natToDao k1

def sigmaK2 (I : Type u) (Act : I → Type v) (Out : Type w)
    (G : DaoliKernelV2Export.oa8_StrategicGame I Act Out)
    (k1 k2 : DaoliKernelV2Export.Nat) (hk : WenEntry.hk k1 k2)
    (a : ∀ i, Act i) (h : WenEntry.h I Act Out G k2 a) : Nat := natToDao k2

def sigmaA (I : Type u) (Act : I → Type v) (Out : Type w)
    (G : DaoliKernelV2Export.oa8_StrategicGame I Act Out)
    (k1 k2 : DaoliKernelV2Export.Nat) (hk : WenEntry.hk k1 k2)
    (a : ∀ i, Act i) (h : WenEntry.h I Act Out G k2 a) : ∀ i, Act i := a

theorem hkGlue (I : Type u) (Act : I → Type v) (Out : Type w)
    (G : DaoliKernelV2Export.oa8_StrategicGame I Act Out)
    (k1 k2 : DaoliKernelV2Export.Nat) (hk : WenEntry.hk k1 k2)
    (a : ∀ i, Act i) (h : WenEntry.h I Act Out G k2 a) :
    DaoEntry.hk
      (sigmaK1 I Act Out G k1 k2 hk a h)
      (sigmaK2 I Act Out G k1 k2 hk a h) :=
  (natLeIff k1 k2).mp hk

theorem hGlue (I : Type u) (Act : I → Type v) (Out : Type w)
    (G : DaoliKernelV2Export.oa8_StrategicGame I Act Out)
    (k1 k2 : DaoliKernelV2Export.Nat) (hk : WenEntry.hk k1 k2)
    (a : ∀ i, Act i) (h : WenEntry.h I Act Out G k2 a) :
    DaoEntry.h
      (sigmaI I Act Out G k1 k2 hk a h)
      (sigmaAct I Act Out G k1 k2 hk a h)
      (sigmaOut I Act Out G k1 k2 hk a h)
      (sigmaG I Act Out G k1 k2 hk a h)
      (sigmaK2 I Act Out G k1 k2 hk a h)
      (sigmaA I Act Out G k1 k2 hk a h) :=
  (kStrongIffOfWenGame G k2 a).mp h

theorem conclusionGlue (I : Type u) (Act : I → Type v) (Out : Type w)
    (G : DaoliKernelV2Export.oa8_StrategicGame I Act Out)
    (k1 k2 : DaoliKernelV2Export.Nat) (hk : WenEntry.hk k1 k2)
    (a : ∀ i, Act i) (h : WenEntry.h I Act Out G k2 a)
    (hDao : DaoEntry.conclusion
      (sigmaI I Act Out G k1 k2 hk a h)
      (sigmaAct I Act Out G k1 k2 hk a h)
      (sigmaOut I Act Out G k1 k2 hk a h)
      (sigmaG I Act Out G k1 k2 hk a h)
      (sigmaK1 I Act Out G k1 k2 hk a h)
      (sigmaA I Act Out G k1 k2 hk a h)) :
    WenEntry.conclusion I Act Out G k1 a :=
  (kStrongIffOfWenGame G k1 a).mpr hDao

end Substitutions

theorem wenFromDao : WenStatement.{u, v, w} :=
  fun I Act Out G k1 k2 hk a h =>
    conclusionGlue I Act Out G k1 k2 hk a h
      (@Dao.Core.Extensions.StrategicMultiAgent.kCoalitionStrongEqMono.{u, v, w}
        (sigmaI I Act Out G k1 k2 hk a h)
        (sigmaAct I Act Out G k1 k2 hk a h)
        (sigmaOut I Act Out G k1 k2 hk a h)
        (sigmaG I Act Out G k1 k2 hk a h)
        (sigmaK1 I Act Out G k1 k2 hk a h)
        (sigmaK2 I Act Out G k1 k2 hk a h)
        (hkGlue I Act Out G k1 k2 hk a h)
        (sigmaA I Act Out G k1 k2 hk a h)
        (hGlue I Act Out G k1 k2 hk a h))

theorem daoFromWen : DaoStatement.{u, v, w} :=
  fun {I Act Out G k₁ k₂} hk {a} h =>
    (kStrongIffOfDaoGame G k₁ a).mp
      (@DaoliKernelV2Export.oa8_k_coalition_strong_eq_mono.{u, v, w}
        I Act Out (gameFromDao G) (natFromDao k₁) (natFromDao k₂)
        ((natLeIff (natFromDao k₁) (natFromDao k₂)).mpr
          (eqSubst (p := fun z => Nat.le z (natToDao (natFromDao k₂))) (eqSymm (natRightInv k₁))
            (eqSubst (p := fun z => Nat.le k₁ z) (eqSymm (natRightInv k₂)) hk)))
        a
        ((kStrongIffOfDaoGame G k₂ a).mpr h))

def spec : Guard.Spec where
  id := "oa8_k_coalition_strong_eq_mono"
  wenZh := "强均单调"
  wenEn := "oa8_k_coalition_strong_eq_mono"
  wenUnit := "DAO-ORTHOGONAL-AXES-B"
  wenFile := "wen/examples/general/canon/10_orthogonal_axes_and_situated.gwen"
  wenThm := ``DaoliKernelV2Export.oa8_k_coalition_strong_eq_mono
  daoThm := ``Dao.Core.Extensions.StrategicMultiAgent.kCoalitionStrongEqMono
  daoFile := "formal/Dao/Core/Extensions/StrategicMultiAgent.lean"
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  dataBridges := [
    (``DaoliKernelV2Export.False, ``False, ``falseIff),
    (``DaoliKernelV2Export.Not, ``Not, ``notIff),
    (``DaoliKernelV2Export.Eq, ``Eq, ``eqIff),
    (``DaoliKernelV2Export.Nat, ``Nat, ``natLeftInv),
    (``DaoliKernelV2Export.oa8_List, ``List, ``listLeftInv),
    (``DaoliKernelV2Export.oa8_Mem, ``List.Mem, ``memIff),
    (``DaoliKernelV2Export.oa8_Nodup, ``List.Nodup, ``nodupIff),
    (``DaoliKernelV2Export.oa8_StrategicGame, ``Dao.Core.Extensions.StrategicMultiAgent.StrategicGame, ``gameOutcomeToDao)]
  helpers := [
    ``natToDao, ``natFromDao, ``natRightInv, ``natAddToDao, ``natAddFromDao, ``natLeIff,
    ``listToDao, ``listFromDao, ``listRightInv, ``lengthToDao, ``lengthFromDao,
    ``memToDao, ``memFromDao, ``memIffFrom, ``memToListPairwiseNe, ``notMemToAllNe,
    ``nodupToDao, ``nodupFromDao, ``gameToDao, ``gameFromDao, ``gamePrefToDao,
    ``coalitionDevIff, ``kStrongIffOfWenGame, ``kStrongIffOfDaoGame]
  wenFromDao := ``wenFromDao
  daoFromWen := ``daoFromWen
  grade := "c"
  relation := "instance"
  specialised := "universe-polymorphic Class 8 k-coalition strong equilibrium monotonicity across StrategicGame/Nodup/CoalitionDev (zero carrier restriction)"
  wenSide := [
    { sort := "carrier", index := 0, name := "I" },
    { sort := "carrier", index := 1, name := "Act" },
    { sort := "carrier", index := 2, name := "Out" },
    { sort := "carrier", index := 3, name := "G" },
    { sort := "carrier", index := 4, name := "k1" },
    { sort := "carrier", index := 5, name := "k2" },
    { sort := "premise", index := 6, name := "hk", entry := ``WenEntry.hk },
    { sort := "carrier", index := 7, name := "a" },
    { sort := "premise", index := 8, name := "h", entry := ``WenEntry.h },
    { sort := "conclusion", index := 9, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "carrier", index := 0, name := "I", glue := ``sigmaI },
    { sort := "carrier", index := 1, name := "Act", glue := ``sigmaAct },
    { sort := "carrier", index := 2, name := "Out", glue := ``sigmaOut },
    { sort := "carrier", index := 3, name := "G", glue := ``sigmaG },
    { sort := "carrier", index := 4, name := "k₁", glue := ``sigmaK1 },
    { sort := "carrier", index := 5, name := "k₂", glue := ``sigmaK2 },
    { sort := "premise", index := 6, name := "hk", entry := ``DaoEntry.hk, glue := ``hkGlue },
    { sort := "carrier", index := 7, name := "a", glue := ``sigmaA },
    { sort := "premise", index := 8, name := "h", entry := ``DaoEntry.h, glue := ``hGlue },
    { sort := "conclusion", index := 9, name := "conclusion", entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]

#eval Guard.run spec `WenBridges.General.OrthogonalAxesSituated.KCoalitionMono

#print axioms wenStatementIsExport
#print axioms daoStatementIsDao
#print axioms hkGlue
#print axioms hGlue
#print axioms conclusionGlue
#print axioms wenFromDao
#print axioms daoFromWen

end KCoalitionMono

/-! ## 4. `一盟强均充要纳什|oa8_k_coalition_strong_eq_one_iff_pure_nash` ↔ `StrategicMultiAgent.kCoalitionStrongEqOneIffPureNash` -/

namespace KCoalitionOneIffNash

open WenCone.oa8_k_coalition_strong_eq_one_iff_pure_nash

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

theorem natAddToDao : ∀ a b, natToDao (DaoliKernelV2Export.add a b) = Nat.add (natToDao a) (natToDao b)
  | .zero, b => eqSymm (natZeroAdd (natToDao b))
  | .succ a, b =>
      eqTrans (eqCongrArg Nat.succ (natAddToDao a b)) (eqSymm (natSuccAdd (natToDao a) (natToDao b)))

theorem natAddFromDao : ∀ a b, natFromDao (Nat.add a b) = DaoliKernelV2Export.add (natFromDao a) (natFromDao b)
  | Nat.zero, b => eqCongrArg natFromDao (natZeroAdd b)
  | Nat.succ a, b =>
      eqTrans (eqCongrArg natFromDao (natSuccAdd a b))
        (eqCongrArg DaoliKernelV2Export.Nat.succ (natAddFromDao a b))

theorem natLeIff (a b : DaoliKernelV2Export.Nat) :
    DaoliKernelV2Export.DLe a b ↔ Nat.le (natToDao a) (natToDao b) :=
  ⟨fun h =>
    DaoliKernelV2Export.Exists.rec (motive := fun _ => Nat.le (natToDao a) (natToDao b))
      (fun k hk =>
        eqSubst (p := fun z => Nat.le (natToDao a) z)
          (eqTrans (eqSymm (natAddToDao a k)) (eqCongrArg natToDao ((eqIff _ _).mp hk)))
          (leAddRight (natToDao a) (natToDao k))) h,
   fun h =>
    Exists.rec (motive := fun _ => DaoliKernelV2Export.DLe a b)
      (fun k hk =>
        DaoliKernelV2Export.Exists.intro _ _ (natFromDao k)
          ((eqIff _ _).mpr
            (eqTrans
              (eqSymm (eqTrans (natAddFromDao (natToDao a) k)
                (eqCongrArg (fun z => DaoliKernelV2Export.add z (natFromDao k)) (natLeftInv a))))
              (eqTrans (eqCongrArg natFromDao hk) (natLeftInv b)))))
      (leSubExists h)⟩

def listToDao {α : Type u} : DaoliKernelV2Export.oa8_List α → List α
  | .nil _ => []
  | .cons _ hd tl => hd :: listToDao tl

def listFromDao {α : Type u} : List α → DaoliKernelV2Export.oa8_List α
  | [] => .nil α
  | hd :: tl => .cons α hd (listFromDao tl)

theorem listLeftInv {α : Type u} : ∀ l : DaoliKernelV2Export.oa8_List α, listFromDao (listToDao l) = l
  | .nil _ => Eq.refl _
  | .cons _ hd tl => eqCongrArg (DaoliKernelV2Export.oa8_List.cons α hd) (listLeftInv tl)

theorem listRightInv {α : Type u} : ∀ l : List α, listToDao (listFromDao l) = l
  | [] => Eq.refl []
  | hd :: tl => eqCongrArg (List.cons hd) (listRightInv tl)

theorem lengthToDao {α : Type u} : ∀ l : DaoliKernelV2Export.oa8_List α,
    natToDao (DaoliKernelV2Export.oa8_length α l) = (listToDao l).length
  | .nil _ => Eq.refl Nat.zero
  | .cons _ _ tl => eqCongrArg Nat.succ (lengthToDao tl)

theorem lengthFromDao {α : Type u} : ∀ l : List α,
    natToDao (DaoliKernelV2Export.oa8_length α (listFromDao l)) = l.length
  | [] => Eq.refl Nat.zero
  | _ :: tl => eqCongrArg Nat.succ (lengthFromDao tl)

theorem memToDao {α : Type u} {x : α} {l : DaoliKernelV2Export.oa8_List α}
    (h : DaoliKernelV2Export.oa8_Mem α x l) : x ∈ listToDao l :=
  DaoliKernelV2Export.oa8_Mem.rec (motive := fun l0 _ => x ∈ listToDao l0)
    (fun as => List.Mem.head (listToDao as))
    (fun b _ _ ih => List.Mem.tail b ih) h

theorem memFromDao {α : Type u} {x : α} {l : List α} (h : x ∈ l) :
    DaoliKernelV2Export.oa8_Mem α x (listFromDao l) :=
  List.Mem.rec (motive := fun l0 _ => DaoliKernelV2Export.oa8_Mem α x (listFromDao l0))
    (fun as => DaoliKernelV2Export.oa8_Mem.head α x (listFromDao as))
    (fun b {tl} _ ih => DaoliKernelV2Export.oa8_Mem.tail α x b (listFromDao tl) ih)
    h

theorem memIff {α : Type u} (x : α) (l : DaoliKernelV2Export.oa8_List α) :
    DaoliKernelV2Export.oa8_Mem α x l ↔ x ∈ listToDao l :=
  ⟨memToDao, fun h => eqSubst (p := fun z => DaoliKernelV2Export.oa8_Mem α x z) (listLeftInv l) (memFromDao h)⟩

theorem memIffFrom {α : Type u} (x : α) (l : List α) :
    DaoliKernelV2Export.oa8_Mem α x (listFromDao l) ↔ x ∈ l :=
  ⟨fun h => eqSubst (p := fun z => x ∈ z) (listRightInv l) (memToDao h), memFromDao⟩

theorem memToListPairwiseNe {α : Type u} {a : α} {l : List α}
    (hall : ∀ b, b ∈ l → a ≠ b) (h : a ∈ l) : False :=
  hall a h (Eq.refl a)

theorem notMemToAllNe {α : Type u} {a : α} {l : List α}
    (hnot : ¬ (a ∈ l)) (b : α) (hb : b ∈ l) : a ≠ b :=
  fun hEq => hnot (eqSubst (p := fun z => z ∈ l) (eqSymm hEq) hb)

theorem nodupToDao {α : Type u} {l : DaoliKernelV2Export.oa8_List α}
    (h : DaoliKernelV2Export.oa8_Nodup α l) : (listToDao l).Nodup :=
  DaoliKernelV2Export.oa8_Nodup.rec (motive := fun l0 _ => (listToDao l0).Nodup)
    List.Pairwise.nil
    (fun a tl hNot _ ih =>
      List.Pairwise.cons (notMemToAllNe (fun hm => falseIff.mp (hNot ((memIff a tl).mpr hm)))) ih)
    h

theorem nodupFromDao {α : Type u} {l : List α} (h : l.Nodup) :
    DaoliKernelV2Export.oa8_Nodup α (listFromDao l) :=
  List.Pairwise.rec (motive := fun l0 _ => DaoliKernelV2Export.oa8_Nodup α (listFromDao l0))
    (DaoliKernelV2Export.oa8_Nodup.nil α)
    (fun {a tl} hAll _ ih =>
      DaoliKernelV2Export.oa8_Nodup.cons α a (listFromDao tl)
        (fun hm => falseIff.mpr (memToListPairwiseNe hAll ((memIffFrom a tl).mp hm)))
        ih)
    h

theorem nodupIff {α : Type u} (l : DaoliKernelV2Export.oa8_List α) :
    DaoliKernelV2Export.oa8_Nodup α l ↔ (listToDao l).Nodup :=
  ⟨nodupToDao, fun h => eqSubst (p := fun z => DaoliKernelV2Export.oa8_Nodup α z) (listLeftInv l) (nodupFromDao h)⟩

noncomputable def decEqToDao {I : Type u} (dec : DaoliKernelV2Export.oa8_DecidableEq I) : DecidableEq I :=
  fun x y =>
    DaoliKernelV2Export.Decidable.rec (motive := fun _ => Decidable (x = y))
      (fun hNo => Decidable.isFalse (fun hEq => falseIff.mp (hNo ((eqIff x y).mpr hEq))))
      (fun hYes => Decidable.isTrue ((eqIff x y).mp hYes))
      (dec x y)

noncomputable def decEqFromDao {I : Type u} (dec : DecidableEq I) : DaoliKernelV2Export.oa8_DecidableEq I :=
  fun x y =>
    Decidable.rec (motive := fun _ => DaoliKernelV2Export.Decidable (DaoliKernelV2Export.Eq I x y))
      (fun hNo => DaoliKernelV2Export.Decidable.isFalse _ (fun hEq => falseIff.mpr (hNo ((eqIff x y).mp hEq))))
      (fun hYes => DaoliKernelV2Export.Decidable.isTrue _ ((eqIff x y).mpr hYes))
      (dec x y)

theorem transpEq {I : Type u} {Act : I → Type v} {i j : I}
    (h1 : DaoliKernelV2Export.Eq I j i) (h2 : j = i) (ai' : Act i) :
    DaoliKernelV2Export.oa8_transp I Act i j (DaoliKernelV2Export.oa8_symm I j i h1) ai' =
      Eq.rec (motive := fun x _ => Act x) ai' (eqSymm h2) :=
  DaoliKernelV2Export.Eq.rec
    (motive := fun z hz => ∀ (h2' : j = z) (v : Act z),
      DaoliKernelV2Export.oa8_transp I Act z j (DaoliKernelV2Export.oa8_symm I j z hz) v =
        Eq.rec (motive := fun x _ => Act x) v (eqSymm h2'))
    (fun _ v => Eq.refl v)
    h1 h2 ai'

theorem updateActPointwiseToDao {I : Type u} {Act : I → Type v}
    (dec : DaoliKernelV2Export.oa8_DecidableEq I)
    (a : ∀ i, Act i) (i : I) (ai' : Act i) (j : I) :
    DaoliKernelV2Export.oa8_updateAct I Act dec a i ai' j =
      @Dao.Core.Extensions.StrategicMultiAgent.updateAct I Act (decEqToDao dec) a i ai' j :=
  DaoliKernelV2Export.Decidable.rec
    (motive := fun d =>
      DaoliKernelV2Export.Decidable.rec (motive := fun _ => Act j)
        (fun _ => a j)
        (fun hEq => DaoliKernelV2Export.oa8_transp I Act i j (DaoliKernelV2Export.oa8_symm I j i hEq) ai') d =
      @dite (Act j) (j = i)
        (DaoliKernelV2Export.Decidable.rec (motive := fun _ => Decidable (j = i))
          (fun hNo => Decidable.isFalse (fun hEq => falseIff.mp (hNo ((eqIff j i).mpr hEq))))
          (fun hYes => Decidable.isTrue ((eqIff j i).mp hYes)) d)
        (fun h => Eq.rec (motive := fun x _ => Act x) ai' (eqSymm h)) (fun _ => a j))
    (fun _ => Eq.refl (a j))
    (fun hYes => transpEq hYes ((eqIff j i).mp hYes) ai')
    (dec j i)

theorem updateActPointwiseFromDao {I : Type u} {Act : I → Type v}
    (dec : DecidableEq I) (a : ∀ i, Act i) (i : I) (ai' : Act i) (j : I) :
    DaoliKernelV2Export.oa8_updateAct I Act (decEqFromDao dec) a i ai' j =
      @Dao.Core.Extensions.StrategicMultiAgent.updateAct I Act dec a i ai' j :=
  Decidable.rec
    (motive := fun d =>
      DaoliKernelV2Export.Decidable.rec (motive := fun _ => Act j)
        (fun _ => a j)
        (fun hEq => DaoliKernelV2Export.oa8_transp I Act i j (DaoliKernelV2Export.oa8_symm I j i hEq) ai')
        (Decidable.rec (motive := fun _ => DaoliKernelV2Export.Decidable (DaoliKernelV2Export.Eq I j i))
          (fun hNo => DaoliKernelV2Export.Decidable.isFalse _ (fun hEq => falseIff.mpr (hNo ((eqIff j i).mp hEq))))
          (fun hYes => DaoliKernelV2Export.Decidable.isTrue _ ((eqIff j i).mpr hYes))
          d) =
      @dite (Act j) (j = i) d (fun h => Eq.rec (motive := fun x _ => Act x) ai' (eqSymm h)) (fun _ => a j))
    (fun _ => Eq.refl (a j))
    (fun hYes => transpEq ((eqIff j i).mpr hYes) hYes ai')
    (dec j i)

noncomputable def gameToDao {I : Type u} {Act : I → Type v} {Out : Type w}
    (G : DaoliKernelV2Export.oa8_StrategicGame I Act Out) :
    Dao.Core.Extensions.StrategicMultiAgent.StrategicGame I Act Out :=
  DaoliKernelV2Export.oa8_StrategicGame.rec
    (motive := fun _ => Dao.Core.Extensions.StrategicMultiAgent.StrategicGame I Act Out)
    (fun out pr pe =>
      { outcome := out
        pref := pr
        prefExt := fun i a₁ a₂ b₁ b₂ ha hb =>
          pe i a₁ a₂ b₁ b₂ (fun j => (eqIff _ _).mpr (ha j)) (fun j => (eqIff _ _).mpr (hb j)) })
    G

def gameFromDao {I : Type u} {Act : I → Type v} {Out : Type w}
    (G : Dao.Core.Extensions.StrategicMultiAgent.StrategicGame I Act Out) :
    DaoliKernelV2Export.oa8_StrategicGame I Act Out :=
  DaoliKernelV2Export.oa8_StrategicGame.mk I Act Out G.outcome G.pref
    (fun i a₁ a₂ b₁ b₂ ha hb =>
      G.prefExt i a₁ a₂ b₁ b₂ (fun j => (eqIff _ _).mp (ha j)) (fun j => (eqIff _ _).mp (hb j)))

theorem gameOutcomeToDao {I : Type u} {Act : I → Type v} {Out : Type w}
    (G : DaoliKernelV2Export.oa8_StrategicGame I Act Out) (a : ∀ i, Act i) :
    (gameToDao G).outcome a = DaoliKernelV2Export.oa8_sg_outcome I Act Out G a :=
  DaoliKernelV2Export.oa8_StrategicGame.rec
    (motive := fun x => (gameToDao x).outcome a = DaoliKernelV2Export.oa8_sg_outcome I Act Out x a)
    (fun _ _ _ => Eq.refl _) G

theorem gamePrefToDao {I : Type u} {Act : I → Type v} {Out : Type w}
    (G : DaoliKernelV2Export.oa8_StrategicGame I Act Out) (i : I) (o₁ o₂ : Out) :
    (gameToDao G).pref i o₁ o₂ ↔ DaoliKernelV2Export.oa8_sg_pref I Act Out G i o₁ o₂ :=
  DaoliKernelV2Export.oa8_StrategicGame.rec
    (motive := fun x => (gameToDao x).pref i o₁ o₂ ↔ DaoliKernelV2Export.oa8_sg_pref I Act Out x i o₁ o₂)
    (fun _ _ _ => iffRefl _) G

theorem coalitionDevIff {I : Type u} {Act : I → Type v}
    (C : DaoliKernelV2Export.oa8_List I) (a a' : ∀ i, Act i) :
    DaoliKernelV2Export.oa8_CoalitionDev I Act C a a' ↔
      Dao.Core.Extensions.StrategicMultiAgent.CoalitionDev (listToDao C) a a' :=
  ⟨fun h j hj => (eqIff _ _).mp (h j ((notIff (memIff j C)).mpr hj)),
   fun h j hj => (eqIff _ _).mpr (h j ((notIff (memIff j C)).mp hj))⟩

theorem kStrongOneIffOfWenGame {I : Type u} {Act : I → Type v} {Out : Type w}
    (G : DaoliKernelV2Export.oa8_StrategicGame I Act Out) (a : ∀ i, Act i) :
    DaoliKernelV2Export.oa8_KCoalitionStrongEq I Act Out G (.succ .zero) a ↔
      Dao.Core.Extensions.StrategicMultiAgent.KCoalitionStrongEq (gameToDao G) 1 a :=
  ⟨fun h C hNd h1 hLe a' hDev hAll =>
    falseIff.mp
      (h (listFromDao C) (nodupFromDao hNd)
        ((natLeIff (.succ .zero) _).mpr (eqSubst (p := fun z => Nat.le 1 z) (eqSymm (lengthFromDao C)) h1))
        ((natLeIff _ (.succ .zero)).mpr (eqSubst (p := fun z => Nat.le z 1) (eqSymm (lengthFromDao C)) hLe))
        a'
        (fun j hj => (eqIff _ _).mpr (hDev j (fun hm => falseIff.mp (hj ((memIffFrom j C).mpr hm)))))
        (fun i hi =>
          (gamePrefToDao G i _ _).mp
            (eqSubst (p := fun z => (gameToDao G).pref i z _) (gameOutcomeToDao G a)
              (eqSubst (p := fun z => (gameToDao G).pref i _ z) (gameOutcomeToDao G a')
                (hAll i ((memIffFrom i C).mp hi)))))),
   fun h C hNd h1 hLe a' hDev hAll =>
    falseIff.mpr
      (h (listToDao C) (nodupToDao hNd)
        (eqSubst (p := fun z => Nat.le 1 z) (lengthToDao C) ((natLeIff (.succ .zero) _).mp h1))
        (eqSubst (p := fun z => Nat.le z 1) (lengthToDao C) ((natLeIff _ (.succ .zero)).mp hLe))
        a' ((coalitionDevIff C a a').mp hDev)
        (fun i hi =>
          eqSubst (p := fun z => (gameToDao G).pref i z _) (eqSymm (gameOutcomeToDao G a))
            (eqSubst (p := fun z => (gameToDao G).pref i _ z) (eqSymm (gameOutcomeToDao G a'))
              ((gamePrefToDao G i _ _).mpr (hAll i ((memIff i C).mpr hi))))))⟩

theorem kStrongOneIffOfDaoGame {I : Type u} {Act : I → Type v} {Out : Type w}
    (G : Dao.Core.Extensions.StrategicMultiAgent.StrategicGame I Act Out) (a : ∀ i, Act i) :
    DaoliKernelV2Export.oa8_KCoalitionStrongEq I Act Out (gameFromDao G) (.succ .zero) a ↔
      Dao.Core.Extensions.StrategicMultiAgent.KCoalitionStrongEq G 1 a :=
  ⟨fun h C hNd h1 hLe a' hDev hAll =>
    falseIff.mp
      (h (listFromDao C) (nodupFromDao hNd)
        ((natLeIff (.succ .zero) _).mpr (eqSubst (p := fun z => Nat.le 1 z) (eqSymm (lengthFromDao C)) h1))
        ((natLeIff _ (.succ .zero)).mpr (eqSubst (p := fun z => Nat.le z 1) (eqSymm (lengthFromDao C)) hLe))
        a'
        (fun j hj => (eqIff _ _).mpr (hDev j (fun hm => falseIff.mp (hj ((memIffFrom j C).mpr hm)))))
        (fun i hi => hAll i ((memIffFrom i C).mp hi))),
   fun h C hNd h1 hLe a' hDev hAll =>
    falseIff.mpr
      (h (listToDao C) (nodupToDao hNd)
        (eqSubst (p := fun z => Nat.le 1 z) (lengthToDao C) ((natLeIff (.succ .zero) _).mp h1))
        (eqSubst (p := fun z => Nat.le z 1) (lengthToDao C) ((natLeIff _ (.succ .zero)).mp hLe))
        a' ((coalitionDevIff C a a').mp hDev)
        (fun i hi => hAll i ((memIff i C).mpr hi)))⟩

theorem pureNashIffOfWenGame {I : Type u} {Act : I → Type v} {Out : Type w}
    (dec : DaoliKernelV2Export.oa8_DecidableEq I)
    (G : DaoliKernelV2Export.oa8_StrategicGame I Act Out) (a : ∀ i, Act i) :
    DaoliKernelV2Export.oa8_PureNashProfile I Act Out dec G a ↔
      @Dao.Core.Extensions.StrategicMultiAgent.PureNashProfile I Act Out (decEqToDao dec) (gameToDao G) a :=
  ⟨fun h i ai' hGain =>
    let hGain' := (gameToDao G).prefExt i a a _ _ (fun _ => Eq.refl _)
      (fun j => eqSymm (updateActPointwiseToDao dec a i ai' j)) hGain
    falseIff.mp (h i ai'
      ((gamePrefToDao G i _ _).mp
        (eqSubst (p := fun z => (gameToDao G).pref i z _) (gameOutcomeToDao G a)
          (eqSubst (p := fun z => (gameToDao G).pref i _ z) (gameOutcomeToDao G _) hGain')))),
   fun h i ai' hGain =>
    let hDaoGain :=
      eqSubst (p := fun z => (gameToDao G).pref i z _) (eqSymm (gameOutcomeToDao G a))
        (eqSubst (p := fun z => (gameToDao G).pref i _ z) (eqSymm (gameOutcomeToDao G _))
          ((gamePrefToDao G i _ _).mpr hGain))
    falseIff.mpr (h i ai'
      ((gameToDao G).prefExt i a a _ _ (fun _ => Eq.refl _)
        (fun j => updateActPointwiseToDao dec a i ai' j) hDaoGain))⟩

theorem pureNashIffOfDaoGame {I : Type u} {Act : I → Type v} {Out : Type w}
    (dec : DecidableEq I)
    (G : Dao.Core.Extensions.StrategicMultiAgent.StrategicGame I Act Out) (a : ∀ i, Act i) :
    DaoliKernelV2Export.oa8_PureNashProfile I Act Out (decEqFromDao dec) (gameFromDao G) a ↔
      @Dao.Core.Extensions.StrategicMultiAgent.PureNashProfile I Act Out dec G a :=
  ⟨fun h i ai' hGain =>
    falseIff.mp (h i ai'
      (G.prefExt i a a _ _ (fun _ => Eq.refl _)
        (fun j => eqSymm (updateActPointwiseFromDao dec a i ai' j)) hGain)),
   fun h i ai' hGain =>
    falseIff.mpr (h i ai'
      (G.prefExt i a a _ _ (fun _ => Eq.refl _)
        (fun j => updateActPointwiseFromDao dec a i ai' j) hGain))⟩

namespace WenEntry

def conclusion (I : Type u) (Act : I → Type v) (Out : Type w)
    (dec : DaoliKernelV2Export.oa8_DecidableEq I)
    (G : DaoliKernelV2Export.oa8_StrategicGame I Act Out) (a : ∀ i, Act i) : Prop :=
  DaoliKernelV2Export.And
    (DaoliKernelV2Export.oa8_KCoalitionStrongEq I Act Out G (.succ .zero) a →
      DaoliKernelV2Export.oa8_PureNashProfile I Act Out dec G a)
    (DaoliKernelV2Export.oa8_PureNashProfile I Act Out dec G a →
      DaoliKernelV2Export.oa8_KCoalitionStrongEq I Act Out G (.succ .zero) a)

end WenEntry

set_option linter.unusedVariables false in
def WenStatement : Prop :=
  ∀ (I : Type u) (Act : I → Type v) (Out : Type w)
    (dec : DaoliKernelV2Export.oa8_DecidableEq I)
    (G : DaoliKernelV2Export.oa8_StrategicGame I Act Out)
    (a : ∀ i, Act i),
    WenEntry.conclusion I Act Out dec G a

theorem wenStatementIsExport : WenStatement.{u, v, w} :=
  @DaoliKernelV2Export.oa8_k_coalition_strong_eq_one_iff_pure_nash.{u, v, w}

namespace DaoEntry

def conclusion (I : Type u) (Act : I → Type v) (Out : Type w)
    (dec : DecidableEq I)
    (G : Dao.Core.Extensions.StrategicMultiAgent.StrategicGame I Act Out) (a : ∀ i, Act i) : Prop :=
  Dao.Core.Extensions.StrategicMultiAgent.KCoalitionStrongEq G 1 a ↔
    @Dao.Core.Extensions.StrategicMultiAgent.PureNashProfile I Act Out dec G a

end DaoEntry

set_option linter.unusedVariables false in
def DaoStatement : Prop :=
  ∀ {I : Type u} {Act : I → Type v} {Out : Type w}
    [inst : DecidableEq I]
    (G : Dao.Core.Extensions.StrategicMultiAgent.StrategicGame I Act Out)
    (a : ∀ i, Act i),
    DaoEntry.conclusion I Act Out inst G a

theorem daoStatementIsDao : DaoStatement.{u, v, w} :=
  @Dao.Core.Extensions.StrategicMultiAgent.kCoalitionStrongEqOneIffPureNash.{u, v, w}

section Substitutions
set_option linter.unusedVariables false

def sigmaI (I : Type u) (Act : I → Type v) (Out : Type w)
    (dec : DaoliKernelV2Export.oa8_DecidableEq I)
    (G : DaoliKernelV2Export.oa8_StrategicGame I Act Out) (a : ∀ i, Act i) : Type u := I

def sigmaAct (I : Type u) (Act : I → Type v) (Out : Type w)
    (dec : DaoliKernelV2Export.oa8_DecidableEq I)
    (G : DaoliKernelV2Export.oa8_StrategicGame I Act Out) (a : ∀ i, Act i) : I → Type v := Act

def sigmaOut (I : Type u) (Act : I → Type v) (Out : Type w)
    (dec : DaoliKernelV2Export.oa8_DecidableEq I)
    (G : DaoliKernelV2Export.oa8_StrategicGame I Act Out) (a : ∀ i, Act i) : Type w := Out

noncomputable def sigmaDec (I : Type u) (Act : I → Type v) (Out : Type w)
    (dec : DaoliKernelV2Export.oa8_DecidableEq I)
    (G : DaoliKernelV2Export.oa8_StrategicGame I Act Out) (a : ∀ i, Act i) : DecidableEq I :=
  decEqToDao dec

noncomputable def sigmaG (I : Type u) (Act : I → Type v) (Out : Type w)
    (dec : DaoliKernelV2Export.oa8_DecidableEq I)
    (G : DaoliKernelV2Export.oa8_StrategicGame I Act Out) (a : ∀ i, Act i) :
    Dao.Core.Extensions.StrategicMultiAgent.StrategicGame I Act Out := gameToDao G

def sigmaA (I : Type u) (Act : I → Type v) (Out : Type w)
    (dec : DaoliKernelV2Export.oa8_DecidableEq I)
    (G : DaoliKernelV2Export.oa8_StrategicGame I Act Out) (a : ∀ i, Act i) : ∀ i, Act i := a

theorem conclusionGlue (I : Type u) (Act : I → Type v) (Out : Type w)
    (dec : DaoliKernelV2Export.oa8_DecidableEq I)
    (G : DaoliKernelV2Export.oa8_StrategicGame I Act Out) (a : ∀ i, Act i)
    (hDao : DaoEntry.conclusion
      (sigmaI I Act Out dec G a)
      (sigmaAct I Act Out dec G a)
      (sigmaOut I Act Out dec G a)
      (sigmaDec I Act Out dec G a)
      (sigmaG I Act Out dec G a)
      (sigmaA I Act Out dec G a)) :
    WenEntry.conclusion I Act Out dec G a :=
  (wenIff (kStrongOneIffOfWenGame G a) (pureNashIffOfWenGame dec G a)).mpr hDao

end Substitutions

theorem wenFromDao : WenStatement.{u, v, w} :=
  fun I Act Out dec G a =>
    conclusionGlue I Act Out dec G a
      (@Dao.Core.Extensions.StrategicMultiAgent.kCoalitionStrongEqOneIffPureNash.{u, v, w}
        (sigmaI I Act Out dec G a)
        (sigmaAct I Act Out dec G a)
        (sigmaOut I Act Out dec G a)
        (sigmaDec I Act Out dec G a)
        (sigmaG I Act Out dec G a)
        (sigmaA I Act Out dec G a))

theorem daoFromWen : DaoStatement.{u, v, w} :=
  fun {I Act Out} dec G a =>
    (wenIff (kStrongOneIffOfDaoGame G a) (pureNashIffOfDaoGame dec G a)).mp
      (@DaoliKernelV2Export.oa8_k_coalition_strong_eq_one_iff_pure_nash.{u, v, w}
        I Act Out (decEqFromDao dec) (gameFromDao G) a)

def spec : Guard.Spec where
  id := "oa8_k_coalition_strong_eq_one_iff_pure_nash"
  wenZh := "一盟强均充要纳什"
  wenEn := "oa8_k_coalition_strong_eq_one_iff_pure_nash"
  wenUnit := "DAO-ORTHOGONAL-AXES-B"
  wenFile := "wen/examples/general/canon/10_orthogonal_axes_and_situated.gwen"
  wenThm := ``DaoliKernelV2Export.oa8_k_coalition_strong_eq_one_iff_pure_nash
  daoThm := ``Dao.Core.Extensions.StrategicMultiAgent.kCoalitionStrongEqOneIffPureNash
  daoFile := "formal/Dao/Core/Extensions/StrategicMultiAgent.lean"
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  dataBridges := [
    (``DaoliKernelV2Export.False, ``False, ``falseIff),
    (``DaoliKernelV2Export.Not, ``Not, ``notIff),
    (``DaoliKernelV2Export.Eq, ``Eq, ``eqIff),
    (``DaoliKernelV2Export.And, ``Iff, ``wenIff),
    (``DaoliKernelV2Export.Nat, ``Nat, ``natLeftInv),
    (``DaoliKernelV2Export.oa8_List, ``List, ``listLeftInv),
    (``DaoliKernelV2Export.oa8_Mem, ``List.Mem, ``memIff),
    (``DaoliKernelV2Export.oa8_Nodup, ``List.Nodup, ``nodupIff),
    (``DaoliKernelV2Export.oa8_DecidableEq, ``DecidableEq, ``updateActPointwiseToDao),
    (``DaoliKernelV2Export.oa8_StrategicGame, ``Dao.Core.Extensions.StrategicMultiAgent.StrategicGame, ``gameOutcomeToDao)]
  helpers := [
    ``natToDao, ``natFromDao, ``natRightInv, ``natAddToDao, ``natAddFromDao, ``natLeIff,
    ``listToDao, ``listFromDao, ``listRightInv, ``lengthToDao, ``lengthFromDao,
    ``memToDao, ``memFromDao, ``memIffFrom, ``memToListPairwiseNe, ``notMemToAllNe,
    ``nodupToDao, ``nodupFromDao, ``decEqToDao, ``decEqFromDao, ``transpEq,
    ``updateActPointwiseFromDao, ``gameToDao, ``gameFromDao, ``gamePrefToDao,
    ``coalitionDevIff, ``kStrongOneIffOfWenGame, ``kStrongOneIffOfDaoGame,
    ``pureNashIffOfWenGame, ``pureNashIffOfDaoGame]
  wenFromDao := ``wenFromDao
  daoFromWen := ``daoFromWen
  grade := "c"
  relation := "instance"
  specialised := "universe-polymorphic Class 8 exact equivalence KCoalitionStrongEq G 1 a <-> PureNashProfile G a with constructive Hedberg transport in Wen (zero carrier restriction)"
  wenSide := [
    { sort := "carrier", index := 0, name := "I" },
    { sort := "carrier", index := 1, name := "Act" },
    { sort := "carrier", index := 2, name := "Out" },
    { sort := "carrier", index := 3, name := "dec" },
    { sort := "carrier", index := 4, name := "G" },
    { sort := "carrier", index := 5, name := "a" },
    { sort := "conclusion", index := 6, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "carrier", index := 0, name := "I", glue := ``sigmaI },
    { sort := "carrier", index := 1, name := "Act", glue := ``sigmaAct },
    { sort := "carrier", index := 2, name := "Out", glue := ``sigmaOut },
    { sort := "carrier", index := 3, name := "inst._@.Dao.Core.Extensions.StrategicMultiAgent.2419415464._hygCtx._hyg.7", glue := ``sigmaDec },
    { sort := "carrier", index := 4, name := "G", glue := ``sigmaG },
    { sort := "carrier", index := 5, name := "a", glue := ``sigmaA },
    { sort := "conclusion", index := 6, name := "conclusion", entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]

#eval Guard.run spec `WenBridges.General.OrthogonalAxesSituated.KCoalitionOneIffNash

#print axioms wenStatementIsExport
#print axioms daoStatementIsDao
#print axioms conclusionGlue
#print axioms wenFromDao
#print axioms daoFromWen

end KCoalitionOneIffNash

/-! ## 5. `承证充要极大钻|oa9_bearer_witness_iff_gfp_diamond` ↔ `SituatedProjection.bearerWitnessIffGfpDiamond` -/

namespace BearerWitnessGfpDiamond

open WenCone.oa9_bearer_witness_iff_gfp_diamond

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

theorem existsIff {α : Sort u} (p : α → Prop) : DaoliKernelV2Export.Exists α p ↔ ∃ x, p x :=
  ⟨fun h => DaoliKernelV2Export.Exists.rec (motive := fun _ => ∃ x, p x)
     (fun x hx => Exists.intro x hx) h,
   fun h => Exists.rec (motive := fun _ => DaoliKernelV2Export.Exists α p)
     (fun x hx => DaoliKernelV2Export.Exists.intro α p x hx) h⟩

noncomputable def worldToDao {S : Type u} (W : DaoliKernelV2Export.oa9_MonistWorld S) :
    Dao.Core.Extensions.SituatedProjection.MonistWorld S :=
  { step := DaoliKernelV2Export.oa9_mw_step S W }

def worldFromDao {S : Type u} (W : Dao.Core.Extensions.SituatedProjection.MonistWorld S) :
    DaoliKernelV2Export.oa9_MonistWorld S :=
  DaoliKernelV2Export.oa9_MonistWorld.mk S W.step

theorem worldLeftInv {S : Type u} (W : DaoliKernelV2Export.oa9_MonistWorld S) :
    worldFromDao (worldToDao W) = W :=
  DaoliKernelV2Export.oa9_MonistWorld.rec (motive := fun x => worldFromDao (worldToDao x) = x)
    (fun _ => Eq.refl _) W

theorem bearerNonemptyIff {S : Type u} (W : DaoliKernelV2Export.oa9_MonistWorld S)
    (G : S → Prop) (s : S) :
    DaoliKernelV2Export.oa9_Nonempty (DaoliKernelV2Export.oa9_BearerWitness S W G s) ↔
      Nonempty (Dao.Core.Extensions.SituatedProjection.BearerWitness (worldToDao W) G s) :=
  ⟨fun h =>
    DaoliKernelV2Export.oa9_Nonempty.rec
      (motive := fun _ => Nonempty (Dao.Core.Extensions.SituatedProjection.BearerWitness (worldToDao W) G s))
      (fun B =>
        DaoliKernelV2Export.oa9_BearerWitness.rec
          (motive := fun _ => Nonempty (Dao.Core.Extensions.SituatedProjection.BearerWitness (worldToDao W) G s))
          (fun inv hn ig sm =>
            Nonempty.intro
              { inv := inv
                holdsNow := hn
                insideGuard := ig
                selfMaintained := fun x hx =>
                  Exists.rec (motive := fun _ => ∃ y, (worldToDao W).step x y ∧ inv y)
                    (fun y hy => Exists.intro y ((andIff (iffRefl _) (iffRefl _)).mp hy))
                    ((existsIff _).mp (sm x hx)) })
          B)
      h,
   fun h =>
    Nonempty.rec
      (motive := fun _ => DaoliKernelV2Export.oa9_Nonempty (DaoliKernelV2Export.oa9_BearerWitness S W G s))
      (fun B =>
        DaoliKernelV2Export.oa9_Nonempty.intro _
          (DaoliKernelV2Export.oa9_BearerWitness.mk S W G s B.inv B.holdsNow B.insideGuard
            (fun x hx =>
              (existsIff _).mpr
                (Exists.rec (motive := fun _ => ∃ y, DaoliKernelV2Export.And (DaoliKernelV2Export.oa9_mw_step S W x y) (B.inv y))
                  (fun y hy => Exists.intro y ((andIff (iffRefl _) (iffRefl _)).mpr hy))
                  (B.selfMaintained x hx)))))
      h⟩

theorem gfpDiamondIff {S : Type u} (W : DaoliKernelV2Export.oa9_MonistWorld S)
    (G : S → Prop) (s : S) :
    DaoliKernelV2Export.oa9_Gfp S
      (fun K x => DaoliKernelV2Export.And (G x) (DaoliKernelV2Export.oa9_Diamond S (DaoliKernelV2Export.oa9_mw_step S W) K x)) s ↔
      Dao.Core.Kernel.Fixpoint.Gfp
        (fun K x => G x ∧ Dao.Core.Kernel.Fixpoint.Diamond (worldToDao W).step K x) s :=
  ⟨fun h =>
    match (existsIff _).mp h with
    | ⟨K, hK⟩ =>
      DaoliKernelV2Export.And.rec
        (motive := fun _ => Dao.Core.Kernel.Fixpoint.Gfp
          (fun K x => G x ∧ Dao.Core.Kernel.Fixpoint.Diamond (worldToDao W).step K x) s)
        (fun hPost hKs =>
          Exists.intro K
            (And.intro
              (fun y hy =>
                DaoliKernelV2Export.And.rec
                  (motive := fun _ => G y ∧ Dao.Core.Kernel.Fixpoint.Diamond (worldToDao W).step K y)
                  (fun hGy hDia =>
                    And.intro hGy
                      (match (existsIff _).mp hDia with
                       | ⟨z, hz⟩ =>
                         DaoliKernelV2Export.And.rec
                           (motive := fun _ => Dao.Core.Kernel.Fixpoint.Diamond (worldToDao W).step K y)
                           (fun hSt hKz => Exists.intro z (And.intro hSt hKz)) hz))
                  (hPost y hy))
              hKs))
        hK,
   fun h =>
    match h with
    | ⟨K, hPost, hKs⟩ =>
      DaoliKernelV2Export.Exists.intro (S → Prop) _ K
        (DaoliKernelV2Export.And.intro _ _
          (fun y hy =>
            match hPost y hy with
            | ⟨hGy, hDia⟩ =>
              DaoliKernelV2Export.And.intro _ _ hGy
                (match hDia with
                 | ⟨z, hSt, hKz⟩ =>
                   DaoliKernelV2Export.Exists.intro S _ z
                     (DaoliKernelV2Export.And.intro _ _ hSt hKz)))
          hKs)⟩

namespace WenEntry

def conclusion (S : Type u) (W : DaoliKernelV2Export.oa9_MonistWorld S) (G : S → Prop) (s : S) : Prop :=
  DaoliKernelV2Export.And
    (DaoliKernelV2Export.oa9_Nonempty (DaoliKernelV2Export.oa9_BearerWitness S W G s) →
      DaoliKernelV2Export.oa9_Gfp S
        (fun K x => DaoliKernelV2Export.And (G x) (DaoliKernelV2Export.oa9_Diamond S (DaoliKernelV2Export.oa9_mw_step S W) K x)) s)
    (DaoliKernelV2Export.oa9_Gfp S
        (fun K x => DaoliKernelV2Export.And (G x) (DaoliKernelV2Export.oa9_Diamond S (DaoliKernelV2Export.oa9_mw_step S W) K x)) s →
      DaoliKernelV2Export.oa9_Nonempty (DaoliKernelV2Export.oa9_BearerWitness S W G s))

end WenEntry

set_option linter.unusedVariables false in
def WenStatement : Prop :=
  ∀ (S : Type u) (W : DaoliKernelV2Export.oa9_MonistWorld S) (G : S → Prop) (s : S),
    WenEntry.conclusion S W G s

theorem wenStatementIsExport : WenStatement.{u} :=
  @DaoliKernelV2Export.oa9_bearer_witness_iff_gfp_diamond.{u}

namespace DaoEntry

def conclusion (S : Type u) (W : Dao.Core.Extensions.SituatedProjection.MonistWorld S)
    (G : S → Prop) (s : S) : Prop :=
  Nonempty (Dao.Core.Extensions.SituatedProjection.BearerWitness W G s) ↔
    Dao.Core.Kernel.Fixpoint.Gfp (fun K x => G x ∧ Dao.Core.Kernel.Fixpoint.Diamond W.step K x) s

end DaoEntry

set_option linter.unusedVariables false in
def DaoStatement : Prop :=
  ∀ {S : Type u} (W : Dao.Core.Extensions.SituatedProjection.MonistWorld S) (G : S → Prop) (s : S),
    DaoEntry.conclusion S W G s

theorem daoStatementIsDao : DaoStatement.{u} :=
  @Dao.Core.Extensions.SituatedProjection.bearerWitnessIffGfpDiamond.{u}

section Substitutions
set_option linter.unusedVariables false

def sigmaS (S : Type u) (W : DaoliKernelV2Export.oa9_MonistWorld S) (G : S → Prop) (s : S) : Type u := S
noncomputable def sigmaW (S : Type u) (W : DaoliKernelV2Export.oa9_MonistWorld S) (G : S → Prop) (s : S) :
    Dao.Core.Extensions.SituatedProjection.MonistWorld S := worldToDao W
def sigmaG (S : Type u) (W : DaoliKernelV2Export.oa9_MonistWorld S) (G : S → Prop) (s : S) : S → Prop := G
def sigmaState (S : Type u) (W : DaoliKernelV2Export.oa9_MonistWorld S) (G : S → Prop) (s : S) : S := s

theorem conclusionGlue (S : Type u) (W : DaoliKernelV2Export.oa9_MonistWorld S) (G : S → Prop) (s : S)
    (hDao : DaoEntry.conclusion (sigmaS S W G s) (sigmaW S W G s) (sigmaG S W G s) (sigmaState S W G s)) :
    WenEntry.conclusion S W G s :=
  (wenIff (bearerNonemptyIff W G s) (gfpDiamondIff W G s)).mpr hDao

end Substitutions

theorem wenFromDao : WenStatement.{u} :=
  fun S W G s =>
    conclusionGlue S W G s
      (@Dao.Core.Extensions.SituatedProjection.bearerWitnessIffGfpDiamond.{u}
        (sigmaS S W G s) (sigmaW S W G s) (sigmaG S W G s) (sigmaState S W G s))

theorem daoFromWen : DaoStatement.{u} :=
  fun {S} W G s =>
    (wenIff (bearerNonemptyIff (worldFromDao W) G s) (gfpDiamondIff (worldFromDao W) G s)).mp
      (@DaoliKernelV2Export.oa9_bearer_witness_iff_gfp_diamond.{u} S (worldFromDao W) G s)

def spec : Guard.Spec where
  id := "oa9_bearer_witness_iff_gfp_diamond"
  wenZh := "承证充要极大钻"
  wenEn := "oa9_bearer_witness_iff_gfp_diamond"
  wenUnit := "DAO-ORTHOGONAL-AXES-C"
  wenFile := "wen/examples/general/canon/10_orthogonal_axes_and_situated.gwen"
  wenThm := ``DaoliKernelV2Export.oa9_bearer_witness_iff_gfp_diamond
  daoThm := ``Dao.Core.Extensions.SituatedProjection.bearerWitnessIffGfpDiamond
  daoFile := "formal/Dao/Core/Extensions/SituatedProjection.lean"
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  dataBridges := [
    (``DaoliKernelV2Export.And, ``Iff, ``wenIff),
    (``DaoliKernelV2Export.Exists, ``Exists, ``existsIff),
    (``DaoliKernelV2Export.oa9_MonistWorld, ``Dao.Core.Extensions.SituatedProjection.MonistWorld, ``worldLeftInv),
    (``DaoliKernelV2Export.oa9_BearerWitness, ``Dao.Core.Extensions.SituatedProjection.BearerWitness, ``bearerNonemptyIff)]
  helpers := [``andIff, ``worldToDao, ``worldFromDao, ``gfpDiamondIff]
  wenFromDao := ``wenFromDao
  daoFromWen := ``daoFromWen
  grade := "c"
  relation := "instance"
  specialised := "universe-polymorphic SituatedProjection exact coinductive characterization Nonempty (BearerWitness W G s) <-> Gfp (G ∧ Diamond W.step) s (zero carrier restriction)"
  wenSide := [
    { sort := "carrier", index := 0, name := "S" },
    { sort := "carrier", index := 1, name := "W" },
    { sort := "carrier", index := 2, name := "G" },
    { sort := "carrier", index := 3, name := "s" },
    { sort := "conclusion", index := 4, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "carrier", index := 0, name := "S", glue := ``sigmaS },
    { sort := "carrier", index := 1, name := "W", glue := ``sigmaW },
    { sort := "carrier", index := 2, name := "G", glue := ``sigmaG },
    { sort := "carrier", index := 3, name := "s", glue := ``sigmaState },
    { sort := "conclusion", index := 4, name := "conclusion", entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]

#eval Guard.run spec `WenBridges.General.OrthogonalAxesSituated.BearerWitnessGfpDiamond

#print axioms wenStatementIsExport
#print axioms daoStatementIsDao
#print axioms conclusionGlue
#print axioms wenFromDao
#print axioms daoFromWen

end BearerWitnessGfpDiamond

/-! ## 6. `定续承证充要永活|oa9_bearer_witness_iff_viable_of_det_serial` ↔ `SituatedProjection.bearerWitnessIffViableOfDetSerial` -/

namespace BearerWitnessDetSerial

open WenCone.oa9_bearer_witness_iff_viable_of_det_serial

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

theorem existsIff {α : Sort u} (p : α → Prop) : DaoliKernelV2Export.Exists α p ↔ ∃ x, p x :=
  ⟨fun h => DaoliKernelV2Export.Exists.rec (motive := fun _ => ∃ x, p x)
     (fun x hx => Exists.intro x hx) h,
   fun h => Exists.rec (motive := fun _ => DaoliKernelV2Export.Exists α p)
     (fun x hx => DaoliKernelV2Export.Exists.intro α p x hx) h⟩

def unitListToDao : DaoliKernelV2Export.oa9_UnitList → List PUnit.{1}
  | .nil => []
  | .cons _ tl => PUnit.unit :: unitListToDao tl

def unitListFromDao : List PUnit.{1} → DaoliKernelV2Export.oa9_UnitList
  | [] => .nil
  | _ :: tl => .cons .unit (unitListFromDao tl)

theorem unitListLeftInv : ∀ l, unitListFromDao (unitListToDao l) = l
  | .nil => Eq.refl _
  | .cons .unit tl => eqCongrArg (DaoliKernelV2Export.oa9_UnitList.cons .unit) (unitListLeftInv tl)

noncomputable def worldToDao {S : Type u} (W : DaoliKernelV2Export.oa9_MonistWorld S) :
    Dao.Core.Extensions.SituatedProjection.MonistWorld S :=
  { step := DaoliKernelV2Export.oa9_mw_step S W }

def worldFromDao {S : Type u} (W : Dao.Core.Extensions.SituatedProjection.MonistWorld S) :
    DaoliKernelV2Export.oa9_MonistWorld S :=
  DaoliKernelV2Export.oa9_MonistWorld.mk S W.step

theorem worldLeftInv {S : Type u} (W : DaoliKernelV2Export.oa9_MonistWorld S) :
    worldFromDao (worldToDao W) = W :=
  DaoliKernelV2Export.oa9_MonistWorld.rec (motive := fun x => worldFromDao (worldToDao x) = x)
    (fun _ => Eq.refl _) W

theorem detIff {S : Type u} (W : DaoliKernelV2Export.oa9_MonistWorld S) :
    DaoliKernelV2Export.oa9_DeterministicWorld S W ↔
      Dao.Core.Extensions.SituatedProjection.DeterministicWorld (worldToDao W) :=
  ⟨fun h x y₁ y₂ h1 h2 => (eqIff y₁ y₂).mp (h x y₁ y₂ h1 h2),
   fun h x y₁ y₂ h1 h2 => (eqIff y₁ y₂).mpr (h x y₁ y₂ h1 h2)⟩

theorem serialIff {S : Type u} (W : DaoliKernelV2Export.oa9_MonistWorld S) :
    DaoliKernelV2Export.oa9_SerialWorld S W ↔
      Dao.Core.Extensions.SituatedProjection.SerialWorld (worldToDao W) :=
  ⟨fun h x => (existsIff _).mp (h x), fun h x => (existsIff _).mpr (h x)⟩

theorem bearerNonemptyIff {S : Type u} (W : DaoliKernelV2Export.oa9_MonistWorld S)
    (G : S → Prop) (s : S) :
    DaoliKernelV2Export.oa9_Nonempty (DaoliKernelV2Export.oa9_BearerWitness S W G s) ↔
      Nonempty (Dao.Core.Extensions.SituatedProjection.BearerWitness (worldToDao W) G s) :=
  ⟨fun h =>
    DaoliKernelV2Export.oa9_Nonempty.rec
      (motive := fun _ => Nonempty (Dao.Core.Extensions.SituatedProjection.BearerWitness (worldToDao W) G s))
      (fun B =>
        DaoliKernelV2Export.oa9_BearerWitness.rec
          (motive := fun _ => Nonempty (Dao.Core.Extensions.SituatedProjection.BearerWitness (worldToDao W) G s))
          (fun inv hn ig sm =>
            Nonempty.intro
              { inv := inv
                holdsNow := hn
                insideGuard := ig
                selfMaintained := fun x hx =>
                  Exists.rec (motive := fun _ => ∃ y, (worldToDao W).step x y ∧ inv y)
                    (fun y hy => Exists.intro y ((andIff (iffRefl _) (iffRefl _)).mp hy))
                    ((existsIff _).mp (sm x hx)) })
          B)
      h,
   fun h =>
    Nonempty.rec
      (motive := fun _ => DaoliKernelV2Export.oa9_Nonempty (DaoliKernelV2Export.oa9_BearerWitness S W G s))
      (fun B =>
        DaoliKernelV2Export.oa9_Nonempty.intro _
          (DaoliKernelV2Export.oa9_BearerWitness.mk S W G s B.inv B.holdsNow B.insideGuard
            (fun x hx =>
              (existsIff _).mpr
                (Exists.rec (motive := fun _ => ∃ y, DaoliKernelV2Export.And (DaoliKernelV2Export.oa9_mw_step S W x y) (B.inv y))
                  (fun y hy => Exists.intro y ((andIff (iffRefl _) (iffRefl _)).mpr hy))
                  (B.selfMaintained x hx)))))
      h⟩

theorem traceToDao {S : Type u} (W : DaoliKernelV2Export.oa9_MonistWorld S)
    {s t : S} {ws : DaoliKernelV2Export.oa9_UnitList}
    (hTr : DaoliKernelV2Export.oa9_MonistTrace S W s ws t) :
    Dao.Core.Kernel.Unfolding.Trace (worldToDao W).toProcess s (unitListToDao ws) t :=
  DaoliKernelV2Export.oa9_MonistTrace.rec
    (motive := fun s0 ws0 t0 _ =>
      Dao.Core.Kernel.Unfolding.Trace (worldToDao W).toProcess s0 (unitListToDao ws0) t0)
    (fun s0 => Dao.Core.Kernel.Unfolding.Trace.nil s0)
    (fun _ _ _ _ _ hs _ ih => Dao.Core.Kernel.Unfolding.Trace.cons hs ih)
    hTr

theorem traceFromDao {S : Type u} (W : DaoliKernelV2Export.oa9_MonistWorld S)
    {s t : S} {ws : List PUnit.{1}}
    (hTr : Dao.Core.Kernel.Unfolding.Trace (worldToDao W).toProcess s ws t) :
    DaoliKernelV2Export.oa9_MonistTrace S W s (unitListFromDao ws) t :=
  Dao.Core.Kernel.Unfolding.Trace.rec
    (motive := fun s0 ws0 t0 _ =>
      DaoliKernelV2Export.oa9_MonistTrace S W s0 (unitListFromDao ws0) t0)
    (fun s0 => DaoliKernelV2Export.oa9_MonistTrace.nil S W s0)
    (fun {s0 m0 t0 _ ws0} hs _ ih =>
      DaoliKernelV2Export.oa9_MonistTrace.cons S W s0 m0 t0 .unit (unitListFromDao ws0) hs ih)
    hTr

theorem viabilityIff {S : Type u} (W : DaoliKernelV2Export.oa9_MonistWorld S)
    (G : S → Prop) (s : S) :
    DaoliKernelV2Export.oa9_MonistViabilityKernel S W G s ↔
      Dao.Core.Kernel.Fixpoint.ViabilityKernel (worldToDao W).toProcess G s :=
  ⟨fun hV t hR =>
    Exists.rec (motive := fun _ => G t)
      (fun ws hTr => hV t ((existsIff _).mpr ⟨unitListFromDao ws, traceFromDao W hTr⟩)) hR,
   fun hV t hR =>
    Exists.rec (motive := fun _ => G t)
      (fun ws hTr => hV t ⟨unitListToDao ws, traceToDao W hTr⟩) ((existsIff _).mp hR)⟩

namespace WenEntry

def hDet (S : Type u) (W : DaoliKernelV2Export.oa9_MonistWorld S) : Prop :=
  DaoliKernelV2Export.oa9_DeterministicWorld S W

def hSer (S : Type u) (W : DaoliKernelV2Export.oa9_MonistWorld S) : Prop :=
  DaoliKernelV2Export.oa9_SerialWorld S W

def conclusion (S : Type u) (W : DaoliKernelV2Export.oa9_MonistWorld S) (G : S → Prop) (s : S) : Prop :=
  DaoliKernelV2Export.And
    (DaoliKernelV2Export.oa9_Nonempty (DaoliKernelV2Export.oa9_BearerWitness S W G s) →
      DaoliKernelV2Export.oa9_MonistViabilityKernel S W G s)
    (DaoliKernelV2Export.oa9_MonistViabilityKernel S W G s →
      DaoliKernelV2Export.oa9_Nonempty (DaoliKernelV2Export.oa9_BearerWitness S W G s))

end WenEntry

set_option linter.unusedVariables false in
def WenStatement : Prop :=
  ∀ (S : Type u) (W : DaoliKernelV2Export.oa9_MonistWorld S) (G : S → Prop)
    (hDet : WenEntry.hDet S W) (hSer : WenEntry.hSer S W) (s : S),
    WenEntry.conclusion S W G s

theorem wenStatementIsExport : WenStatement.{u} :=
  @DaoliKernelV2Export.oa9_bearer_witness_iff_viable_of_det_serial.{u}

namespace DaoEntry

def hDet (S : Type u) (W : Dao.Core.Extensions.SituatedProjection.MonistWorld S) : Prop :=
  Dao.Core.Extensions.SituatedProjection.DeterministicWorld W

def hSer (S : Type u) (W : Dao.Core.Extensions.SituatedProjection.MonistWorld S) : Prop :=
  Dao.Core.Extensions.SituatedProjection.SerialWorld W

def conclusion (S : Type u) (W : Dao.Core.Extensions.SituatedProjection.MonistWorld S)
    (G : S → Prop) (s : S) : Prop :=
  Nonempty (Dao.Core.Extensions.SituatedProjection.BearerWitness W G s) ↔
    Dao.Core.Kernel.Fixpoint.ViabilityKernel W.toProcess G s

end DaoEntry

set_option linter.unusedVariables false in
def DaoStatement : Prop :=
  ∀ {S : Type u} (W : Dao.Core.Extensions.SituatedProjection.MonistWorld S) (G : S → Prop)
    (hDet : DaoEntry.hDet S W) (hSer : DaoEntry.hSer S W) (s : S),
    DaoEntry.conclusion S W G s

theorem daoStatementIsDao : DaoStatement.{u} :=
  @Dao.Core.Extensions.SituatedProjection.bearerWitnessIffViableOfDetSerial.{u}

section Substitutions
set_option linter.unusedVariables false

def sigmaS (S : Type u) (W : DaoliKernelV2Export.oa9_MonistWorld S) (G : S → Prop)
    (hDet : WenEntry.hDet S W) (hSer : WenEntry.hSer S W) (s : S) : Type u := S
noncomputable def sigmaW (S : Type u) (W : DaoliKernelV2Export.oa9_MonistWorld S) (G : S → Prop)
    (hDet : WenEntry.hDet S W) (hSer : WenEntry.hSer S W) (s : S) :
    Dao.Core.Extensions.SituatedProjection.MonistWorld S := worldToDao W
def sigmaG (S : Type u) (W : DaoliKernelV2Export.oa9_MonistWorld S) (G : S → Prop)
    (hDet : WenEntry.hDet S W) (hSer : WenEntry.hSer S W) (s : S) : S → Prop := G
def sigmaState (S : Type u) (W : DaoliKernelV2Export.oa9_MonistWorld S) (G : S → Prop)
    (hDet : WenEntry.hDet S W) (hSer : WenEntry.hSer S W) (s : S) : S := s

theorem hDetGlue (S : Type u) (W : DaoliKernelV2Export.oa9_MonistWorld S) (G : S → Prop)
    (hDet : WenEntry.hDet S W) (hSer : WenEntry.hSer S W) (s : S) :
    DaoEntry.hDet (sigmaS S W G hDet hSer s) (sigmaW S W G hDet hSer s) :=
  (detIff W).mp hDet

theorem hSerGlue (S : Type u) (W : DaoliKernelV2Export.oa9_MonistWorld S) (G : S → Prop)
    (hDet : WenEntry.hDet S W) (hSer : WenEntry.hSer S W) (s : S) :
    DaoEntry.hSer (sigmaS S W G hDet hSer s) (sigmaW S W G hDet hSer s) :=
  (serialIff W).mp hSer

theorem conclusionGlue (S : Type u) (W : DaoliKernelV2Export.oa9_MonistWorld S) (G : S → Prop)
    (hDet : WenEntry.hDet S W) (hSer : WenEntry.hSer S W) (s : S)
    (hDao : DaoEntry.conclusion
      (sigmaS S W G hDet hSer s) (sigmaW S W G hDet hSer s)
      (sigmaG S W G hDet hSer s) (sigmaState S W G hDet hSer s)) :
    WenEntry.conclusion S W G s :=
  (wenIff (bearerNonemptyIff W G s) (viabilityIff W G s)).mpr hDao

end Substitutions

theorem wenFromDao : WenStatement.{u} :=
  fun S W G hDet hSer s =>
    conclusionGlue S W G hDet hSer s
      (@Dao.Core.Extensions.SituatedProjection.bearerWitnessIffViableOfDetSerial.{u}
        (sigmaS S W G hDet hSer s) (sigmaW S W G hDet hSer s)
        (sigmaG S W G hDet hSer s)
        (hDetGlue S W G hDet hSer s) (hSerGlue S W G hDet hSer s)
        (sigmaState S W G hDet hSer s))

theorem daoFromWen : DaoStatement.{u} :=
  fun {S} W G hDet hSer s =>
    (wenIff (bearerNonemptyIff (worldFromDao W) G s) (viabilityIff (worldFromDao W) G s)).mp
      (@DaoliKernelV2Export.oa9_bearer_witness_iff_viable_of_det_serial.{u}
        S (worldFromDao W) G ((detIff (worldFromDao W)).mpr hDet)
        ((serialIff (worldFromDao W)).mpr hSer) s)

def spec : Guard.Spec where
  id := "oa9_bearer_witness_iff_viable_of_det_serial"
  wenZh := "定续承证充要永活"
  wenEn := "oa9_bearer_witness_iff_viable_of_det_serial"
  wenUnit := "DAO-ORTHOGONAL-AXES-C"
  wenFile := "wen/examples/general/canon/10_orthogonal_axes_and_situated.gwen"
  wenThm := ``DaoliKernelV2Export.oa9_bearer_witness_iff_viable_of_det_serial
  daoThm := ``Dao.Core.Extensions.SituatedProjection.bearerWitnessIffViableOfDetSerial
  daoFile := "formal/Dao/Core/Extensions/SituatedProjection.lean"
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  dataBridges := [
    (``DaoliKernelV2Export.Eq, ``Eq, ``eqIff),
    (``DaoliKernelV2Export.And, ``Iff, ``wenIff),
    (``DaoliKernelV2Export.Exists, ``Exists, ``existsIff),
    (``DaoliKernelV2Export.oa9_UnitList, ``List, ``unitListLeftInv),
    (``DaoliKernelV2Export.oa9_MonistWorld, ``Dao.Core.Extensions.SituatedProjection.MonistWorld, ``worldLeftInv),
    (``DaoliKernelV2Export.oa9_BearerWitness, ``Dao.Core.Extensions.SituatedProjection.BearerWitness, ``bearerNonemptyIff),
    (``DaoliKernelV2Export.oa9_MonistTrace, ``Dao.Core.Kernel.Unfolding.Trace, ``traceToDao)]
  helpers := [
    ``andIff, ``unitListToDao, ``unitListFromDao, ``worldToDao, ``worldFromDao,
    ``detIff, ``serialIff, ``traceFromDao, ``viabilityIff]
  wenFromDao := ``wenFromDao
  daoFromWen := ``daoFromWen
  grade := "c"
  relation := "instance"
  specialised := "universe-polymorphic SituatedProjection equivalence Nonempty (BearerWitness W G s) <-> ViabilityKernel W.toProcess G s under determinism and seriality (zero carrier restriction)"
  wenSide := [
    { sort := "carrier", index := 0, name := "S" },
    { sort := "carrier", index := 1, name := "W" },
    { sort := "carrier", index := 2, name := "G" },
    { sort := "premise", index := 3, name := "hDet", entry := ``WenEntry.hDet },
    { sort := "premise", index := 4, name := "hSer", entry := ``WenEntry.hSer },
    { sort := "carrier", index := 5, name := "s" },
    { sort := "conclusion", index := 6, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "carrier", index := 0, name := "S", glue := ``sigmaS },
    { sort := "carrier", index := 1, name := "W", glue := ``sigmaW },
    { sort := "carrier", index := 2, name := "G", glue := ``sigmaG },
    { sort := "premise", index := 3, name := "hDet", entry := ``DaoEntry.hDet, glue := ``hDetGlue },
    { sort := "premise", index := 4, name := "hSer", entry := ``DaoEntry.hSer, glue := ``hSerGlue },
    { sort := "carrier", index := 5, name := "s", glue := ``sigmaState },
    { sort := "conclusion", index := 6, name := "conclusion", entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]

#eval Guard.run spec `WenBridges.General.OrthogonalAxesSituated.BearerWitnessDetSerial

#print axioms wenStatementIsExport
#print axioms daoStatementIsDao
#print axioms hDetGlue
#print axioms hSerGlue
#print axioms conclusionGlue
#print axioms wenFromDao
#print axioms daoFromWen

end BearerWitnessDetSerial

/-! ## 7. `独世前分盲真警|oa9_monist_prefix_split_blinds_sound_alarm` ↔ `SituatedProjection.monistPrefixSplitBlindsSoundAlarm` -/

namespace MonistPrefixSplitAlarm

open WenCone.oa9_monist_prefix_split_blinds_sound_alarm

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

theorem existsIff {α : Sort u} (p : α → Prop) : DaoliKernelV2Export.Exists α p ↔ ∃ x, p x :=
  ⟨fun h => DaoliKernelV2Export.Exists.rec (motive := fun _ => ∃ x, p x)
     (fun x hx => Exists.intro x hx) h,
   fun h => Exists.rec (motive := fun _ => DaoliKernelV2Export.Exists α p)
     (fun x hx => DaoliKernelV2Export.Exists.intro α p x hx) h⟩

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

def boolToDao : DaoliKernelV2Export.Bool → Bool
  | .true => true
  | .false => false

def boolFromDao : Bool → DaoliKernelV2Export.Bool
  | true => .true
  | false => .false

theorem boolLeftInv : ∀ b, boolFromDao (boolToDao b) = b
  | .true => Eq.refl _
  | .false => Eq.refl _

theorem boolRightInv : ∀ b, boolToDao (boolFromDao b) = b
  | true => Eq.refl _
  | false => Eq.refl _

theorem boolEqFalseIff (b : DaoliKernelV2Export.Bool) :
    DaoliKernelV2Export.Eq DaoliKernelV2Export.Bool b .false ↔ boolToDao b = false :=
  ⟨fun h => eqCongrArg boolToDao ((eqIff b .false).mp h),
   fun h => (eqIff b .false).mpr (eqTrans (eqSymm (boolLeftInv b)) (eqCongrArg boolFromDao h))⟩

noncomputable def worldToDao {S : Type w} (W : DaoliKernelV2Export.oa9_MonistWorld S) :
    Dao.Core.Extensions.SituatedProjection.MonistWorld S :=
  { step := DaoliKernelV2Export.oa9_mw_step S W }

def worldFromDao {S : Type w} (W : Dao.Core.Extensions.SituatedProjection.MonistWorld S) :
    DaoliKernelV2Export.oa9_MonistWorld S :=
  DaoliKernelV2Export.oa9_MonistWorld.mk S W.step

theorem worldLeftInv {S : Type w} (W : DaoliKernelV2Export.oa9_MonistWorld S) :
    worldFromDao (worldToDao W) = W :=
  DaoliKernelV2Export.oa9_MonistWorld.rec (motive := fun x => worldFromDao (worldToDao x) = x)
    (fun _ => Eq.refl _) W

theorem bearerNonemptyIff {S : Type w} (W : DaoliKernelV2Export.oa9_MonistWorld S)
    (G : S → Prop) (s : S) :
    DaoliKernelV2Export.oa9_Nonempty (DaoliKernelV2Export.oa9_BearerWitness S W G s) ↔
      Nonempty (Dao.Core.Extensions.SituatedProjection.BearerWitness (worldToDao W) G s) :=
  ⟨fun h =>
    DaoliKernelV2Export.oa9_Nonempty.rec
      (motive := fun _ => Nonempty (Dao.Core.Extensions.SituatedProjection.BearerWitness (worldToDao W) G s))
      (fun B =>
        DaoliKernelV2Export.oa9_BearerWitness.rec
          (motive := fun _ => Nonempty (Dao.Core.Extensions.SituatedProjection.BearerWitness (worldToDao W) G s))
          (fun inv hn ig sm =>
            Nonempty.intro
              { inv := inv
                holdsNow := hn
                insideGuard := ig
                selfMaintained := fun x hx =>
                  Exists.rec (motive := fun _ => ∃ y, (worldToDao W).step x y ∧ inv y)
                    (fun y hy => Exists.intro y ((andIff (iffRefl _) (iffRefl _)).mp hy))
                    ((existsIff _).mp (sm x hx)) })
          B)
      h,
   fun h =>
    Nonempty.rec
      (motive := fun _ => DaoliKernelV2Export.oa9_Nonempty (DaoliKernelV2Export.oa9_BearerWitness S W G s))
      (fun B =>
        DaoliKernelV2Export.oa9_Nonempty.intro _
          (DaoliKernelV2Export.oa9_BearerWitness.mk S W G s B.inv B.holdsNow B.insideGuard
            (fun x hx =>
              (existsIff _).mpr
                (Exists.rec (motive := fun _ => ∃ y, DaoliKernelV2Export.And (DaoliKernelV2Export.oa9_mw_step S W x y) (B.inv y))
                  (fun y hy => Exists.intro y ((andIff (iffRefl _) (iffRefl _)).mpr hy))
                  (B.selfMaintained x hx)))))
      h⟩

theorem prefixSplitIff {Tr : Type u} {Q : Type v} {S : Type w}
    (W : DaoliKernelV2Export.oa9_MonistWorld S) (G : S → Prop) (init : Tr → S)
    (prefixOf : DaoliKernelV2Export.Nat → Tr → Q) (D : Tr → Prop) (T : DaoliKernelV2Export.Nat) :
    DaoliKernelV2Export.oa9_PrefixSplit Tr Q prefixOf D
      (fun tr => DaoliKernelV2Export.oa9_Nonempty (DaoliKernelV2Export.oa9_BearerWitness S W G (init tr))) T ↔
      Dao.Core.Kernel.FiniteLog.PrefixSplit (fun n tr => prefixOf (natFromDao n) tr) D
        (fun tr => Nonempty (Dao.Core.Extensions.SituatedProjection.BearerWitness (worldToDao W) G (init tr)))
        (natToDao T) :=
  ⟨fun h =>
    match (existsIff _).mp h with
    | ⟨g, hg⟩ =>
      match (existsIff _).mp hg with
      | ⟨b, hb⟩ =>
        DaoliKernelV2Export.And.rec
          (motive := fun _ => Dao.Core.Kernel.FiniteLog.PrefixSplit (fun n tr => prefixOf (natFromDao n) tr) D
            (fun tr => Nonempty (Dao.Core.Extensions.SituatedProjection.BearerWitness (worldToDao W) G (init tr)))
            (natToDao T))
          (fun hDg hb1 =>
            DaoliKernelV2Export.And.rec
              (motive := fun _ => Dao.Core.Kernel.FiniteLog.PrefixSplit (fun n tr => prefixOf (natFromDao n) tr) D
                (fun tr => Nonempty (Dao.Core.Extensions.SituatedProjection.BearerWitness (worldToDao W) G (init tr)))
                (natToDao T))
              (fun hDb hb2 =>
                DaoliKernelV2Export.And.rec
                  (motive := fun _ => Dao.Core.Kernel.FiniteLog.PrefixSplit (fun n tr => prefixOf (natFromDao n) tr) D
                    (fun tr => Nonempty (Dao.Core.Extensions.SituatedProjection.BearerWitness (worldToDao W) G (init tr)))
                    (natToDao T))
                  (fun hPreEq hb3 =>
                    DaoliKernelV2Export.And.rec
                      (motive := fun _ => Dao.Core.Kernel.FiniteLog.PrefixSplit (fun n tr => prefixOf (natFromDao n) tr) D
                        (fun tr => Nonempty (Dao.Core.Extensions.SituatedProjection.BearerWitness (worldToDao W) G (init tr)))
                        (natToDao T))
                      (fun hSg hNb =>
                        ⟨g, b, hDg, hDb,
                         eqTrans (eqCongrArg (fun t => prefixOf t g) (natLeftInv T))
                           (eqTrans ((eqIff _ _).mp hPreEq)
                             (eqSymm (eqCongrArg (fun t => prefixOf t b) (natLeftInv T)))),
                         (bearerNonemptyIff W G (init g)).mp hSg,
                         (notIff (bearerNonemptyIff W G (init b))).mp hNb⟩)
                      hb3)
                  hb2)
              hb1)
          hb,
   fun h =>
    match h with
    | ⟨g, b, hDg, hDb, hPreEq, hSg, hNb⟩ =>
      let hEq := eqTrans (eqSymm (eqCongrArg (fun t => prefixOf t g) (natLeftInv T)))
        (eqTrans hPreEq (eqCongrArg (fun t => prefixOf t b) (natLeftInv T)))
      DaoliKernelV2Export.Exists.intro Tr _ g
        (DaoliKernelV2Export.Exists.intro Tr _ b
          (DaoliKernelV2Export.And.intro _ _ hDg
            (DaoliKernelV2Export.And.intro _ _ hDb
              (DaoliKernelV2Export.And.intro _ _ ((eqIff _ _).mpr hEq)
                (DaoliKernelV2Export.And.intro _ _
                  ((bearerNonemptyIff W G (init g)).mpr hSg)
                  ((notIff (bearerNonemptyIff W G (init b))).mpr hNb))))))⟩

theorem soundAlarmIff {Tr : Type u} {Q : Type v} {S : Type w}
    (W : DaoliKernelV2Export.oa9_MonistWorld S) (G : S → Prop) (init : Tr → S)
    (prefixOf : DaoliKernelV2Export.Nat → Tr → Q) (D : Tr → Prop) (T : DaoliKernelV2Export.Nat)
    (alarm : Q → DaoliKernelV2Export.Bool) :
    DaoliKernelV2Export.oa9_SoundAlarm Tr Q prefixOf D
      (fun tr => DaoliKernelV2Export.oa9_Nonempty (DaoliKernelV2Export.oa9_BearerWitness S W G (init tr))) T alarm ↔
      Dao.Core.Kernel.FiniteLog.SoundAlarm (fun n tr => prefixOf (natFromDao n) tr) D
        (fun tr => Nonempty (Dao.Core.Extensions.SituatedProjection.BearerWitness (worldToDao W) G (init tr)))
        (natToDao T) (fun q => boolToDao (alarm q)) :=
  ⟨fun h x hx hS =>
    eqTrans
      (eqCongrArg (fun t => boolToDao (alarm (prefixOf t x))) (natLeftInv T))
      ((boolEqFalseIff _).mp (h x hx ((bearerNonemptyIff W G (init x)).mpr hS))),
   fun h x hx hS =>
    (boolEqFalseIff _).mpr
      (eqTrans
        (eqSymm (eqCongrArg (fun t => boolToDao (alarm (prefixOf t x))) (natLeftInv T)))
        (h x hx ((bearerNonemptyIff W G (init x)).mp hS)))⟩

namespace WenEntry

def hSplit (Tr : Type u) (Q : Type v) (S : Type w)
    (W : DaoliKernelV2Export.oa9_MonistWorld S) (G : S → Prop) (init : Tr → S)
    (prefixOf : DaoliKernelV2Export.Nat → Tr → Q) (D : Tr → Prop) (T : DaoliKernelV2Export.Nat) : Prop :=
  DaoliKernelV2Export.oa9_PrefixSplit Tr Q prefixOf D
    (fun tr => DaoliKernelV2Export.oa9_Nonempty (DaoliKernelV2Export.oa9_BearerWitness S W G (init tr))) T

def hSound (Tr : Type u) (Q : Type v) (S : Type w)
    (W : DaoliKernelV2Export.oa9_MonistWorld S) (G : S → Prop) (init : Tr → S)
    (prefixOf : DaoliKernelV2Export.Nat → Tr → Q) (D : Tr → Prop) (T : DaoliKernelV2Export.Nat)
    (alarm : Q → DaoliKernelV2Export.Bool) : Prop :=
  DaoliKernelV2Export.oa9_SoundAlarm Tr Q prefixOf D
    (fun tr => DaoliKernelV2Export.oa9_Nonempty (DaoliKernelV2Export.oa9_BearerWitness S W G (init tr))) T alarm

def conclusion (Tr : Type u) (Q : Type v) (S : Type w)
    (W : DaoliKernelV2Export.oa9_MonistWorld S) (G : S → Prop) (init : Tr → S)
    (prefixOf : DaoliKernelV2Export.Nat → Tr → Q) (D : Tr → Prop) (T : DaoliKernelV2Export.Nat)
    (alarm : Q → DaoliKernelV2Export.Bool) : Prop :=
  DaoliKernelV2Export.Exists Tr fun b =>
    DaoliKernelV2Export.And (D b)
      (DaoliKernelV2Export.And
        (DaoliKernelV2Export.Not (DaoliKernelV2Export.oa9_Nonempty (DaoliKernelV2Export.oa9_BearerWitness S W G (init b))))
        (DaoliKernelV2Export.Eq DaoliKernelV2Export.Bool (alarm (prefixOf T b)) .false))

end WenEntry

set_option linter.unusedVariables false in
def WenStatement : Prop :=
  ∀ (Tr : Type u) (Q : Type v) (S : Type w)
    (W : DaoliKernelV2Export.oa9_MonistWorld S) (G : S → Prop) (init : Tr → S)
    (prefixOf : DaoliKernelV2Export.Nat → Tr → Q) (D : Tr → Prop) (T : DaoliKernelV2Export.Nat)
    (hSplit : WenEntry.hSplit Tr Q S W G init prefixOf D T)
    (alarm : Q → DaoliKernelV2Export.Bool)
    (hSound : WenEntry.hSound Tr Q S W G init prefixOf D T alarm),
    WenEntry.conclusion Tr Q S W G init prefixOf D T alarm

theorem wenStatementIsExport : WenStatement.{u, v, w} :=
  @DaoliKernelV2Export.oa9_monist_prefix_split_blinds_sound_alarm.{u, v, w}

namespace DaoEntry

def hSplit (Tr : Type u) (Q : Type v) (S : Type w)
    (W : Dao.Core.Extensions.SituatedProjection.MonistWorld S) (G : S → Prop) (init : Tr → S)
    (prefixOf : Nat → Tr → Q) (D : Tr → Prop) (T : Nat) : Prop :=
  Dao.Core.Kernel.FiniteLog.PrefixSplit prefixOf D
    (fun tr => Nonempty (Dao.Core.Extensions.SituatedProjection.BearerWitness W G (init tr))) T

def hSound (Tr : Type u) (Q : Type v) (S : Type w)
    (W : Dao.Core.Extensions.SituatedProjection.MonistWorld S) (G : S → Prop) (init : Tr → S)
    (prefixOf : Nat → Tr → Q) (D : Tr → Prop) (T : Nat) (alarm : Q → Bool) : Prop :=
  Dao.Core.Kernel.FiniteLog.SoundAlarm prefixOf D
    (fun tr => Nonempty (Dao.Core.Extensions.SituatedProjection.BearerWitness W G (init tr))) T alarm

def conclusion (Tr : Type u) (Q : Type v) (S : Type w)
    (W : Dao.Core.Extensions.SituatedProjection.MonistWorld S) (G : S → Prop) (init : Tr → S)
    (prefixOf : Nat → Tr → Q) (D : Tr → Prop) (T : Nat) (alarm : Q → Bool) : Prop :=
  ∃ b, D b ∧
    ¬ Nonempty (Dao.Core.Extensions.SituatedProjection.BearerWitness W G (init b)) ∧
    alarm (prefixOf T b) = false

end DaoEntry

set_option linter.unusedVariables false in
def DaoStatement : Prop :=
  ∀ {Tr : Type u} {Q : Type v} {S : Type w}
    (W : Dao.Core.Extensions.SituatedProjection.MonistWorld S) (G : S → Prop) (init : Tr → S)
    (prefixOf : Nat → Tr → Q) (D : Tr → Prop) (T : Nat)
    (hSplit : DaoEntry.hSplit Tr Q S W G init prefixOf D T)
    (alarm : Q → Bool)
    (hSound : DaoEntry.hSound Tr Q S W G init prefixOf D T alarm),
    DaoEntry.conclusion Tr Q S W G init prefixOf D T alarm

theorem daoStatementIsDao : DaoStatement.{u, v, w} :=
  @Dao.Core.Extensions.SituatedProjection.monistPrefixSplitBlindsSoundAlarm.{u, v, w}

section Substitutions
set_option linter.unusedVariables false

def sigmaTr (Tr : Type u) (Q : Type v) (S : Type w)
    (W : DaoliKernelV2Export.oa9_MonistWorld S) (G : S → Prop) (init : Tr → S)
    (prefixOf : DaoliKernelV2Export.Nat → Tr → Q) (D : Tr → Prop) (T : DaoliKernelV2Export.Nat)
    (hSplit : WenEntry.hSplit Tr Q S W G init prefixOf D T)
    (alarm : Q → DaoliKernelV2Export.Bool)
    (hSound : WenEntry.hSound Tr Q S W G init prefixOf D T alarm) : Type u := Tr

def sigmaQ (Tr : Type u) (Q : Type v) (S : Type w)
    (W : DaoliKernelV2Export.oa9_MonistWorld S) (G : S → Prop) (init : Tr → S)
    (prefixOf : DaoliKernelV2Export.Nat → Tr → Q) (D : Tr → Prop) (T : DaoliKernelV2Export.Nat)
    (hSplit : WenEntry.hSplit Tr Q S W G init prefixOf D T)
    (alarm : Q → DaoliKernelV2Export.Bool)
    (hSound : WenEntry.hSound Tr Q S W G init prefixOf D T alarm) : Type v := Q

def sigmaS (Tr : Type u) (Q : Type v) (S : Type w)
    (W : DaoliKernelV2Export.oa9_MonistWorld S) (G : S → Prop) (init : Tr → S)
    (prefixOf : DaoliKernelV2Export.Nat → Tr → Q) (D : Tr → Prop) (T : DaoliKernelV2Export.Nat)
    (hSplit : WenEntry.hSplit Tr Q S W G init prefixOf D T)
    (alarm : Q → DaoliKernelV2Export.Bool)
    (hSound : WenEntry.hSound Tr Q S W G init prefixOf D T alarm) : Type w := S

noncomputable def sigmaW (Tr : Type u) (Q : Type v) (S : Type w)
    (W : DaoliKernelV2Export.oa9_MonistWorld S) (G : S → Prop) (init : Tr → S)
    (prefixOf : DaoliKernelV2Export.Nat → Tr → Q) (D : Tr → Prop) (T : DaoliKernelV2Export.Nat)
    (hSplit : WenEntry.hSplit Tr Q S W G init prefixOf D T)
    (alarm : Q → DaoliKernelV2Export.Bool)
    (hSound : WenEntry.hSound Tr Q S W G init prefixOf D T alarm) :
    Dao.Core.Extensions.SituatedProjection.MonistWorld S := worldToDao W

def sigmaG (Tr : Type u) (Q : Type v) (S : Type w)
    (W : DaoliKernelV2Export.oa9_MonistWorld S) (G : S → Prop) (init : Tr → S)
    (prefixOf : DaoliKernelV2Export.Nat → Tr → Q) (D : Tr → Prop) (T : DaoliKernelV2Export.Nat)
    (hSplit : WenEntry.hSplit Tr Q S W G init prefixOf D T)
    (alarm : Q → DaoliKernelV2Export.Bool)
    (hSound : WenEntry.hSound Tr Q S W G init prefixOf D T alarm) : S → Prop := G

def sigmaInit (Tr : Type u) (Q : Type v) (S : Type w)
    (W : DaoliKernelV2Export.oa9_MonistWorld S) (G : S → Prop) (init : Tr → S)
    (prefixOf : DaoliKernelV2Export.Nat → Tr → Q) (D : Tr → Prop) (T : DaoliKernelV2Export.Nat)
    (hSplit : WenEntry.hSplit Tr Q S W G init prefixOf D T)
    (alarm : Q → DaoliKernelV2Export.Bool)
    (hSound : WenEntry.hSound Tr Q S W G init prefixOf D T alarm) : Tr → S := init

def sigmaPrefixOf (Tr : Type u) (Q : Type v) (S : Type w)
    (W : DaoliKernelV2Export.oa9_MonistWorld S) (G : S → Prop) (init : Tr → S)
    (prefixOf : DaoliKernelV2Export.Nat → Tr → Q) (D : Tr → Prop) (T : DaoliKernelV2Export.Nat)
    (hSplit : WenEntry.hSplit Tr Q S W G init prefixOf D T)
    (alarm : Q → DaoliKernelV2Export.Bool)
    (hSound : WenEntry.hSound Tr Q S W G init prefixOf D T alarm) : Nat → Tr → Q :=
  fun n tr => prefixOf (natFromDao n) tr

def sigmaD (Tr : Type u) (Q : Type v) (S : Type w)
    (W : DaoliKernelV2Export.oa9_MonistWorld S) (G : S → Prop) (init : Tr → S)
    (prefixOf : DaoliKernelV2Export.Nat → Tr → Q) (D : Tr → Prop) (T : DaoliKernelV2Export.Nat)
    (hSplit : WenEntry.hSplit Tr Q S W G init prefixOf D T)
    (alarm : Q → DaoliKernelV2Export.Bool)
    (hSound : WenEntry.hSound Tr Q S W G init prefixOf D T alarm) : Tr → Prop := D

def sigmaT (Tr : Type u) (Q : Type v) (S : Type w)
    (W : DaoliKernelV2Export.oa9_MonistWorld S) (G : S → Prop) (init : Tr → S)
    (prefixOf : DaoliKernelV2Export.Nat → Tr → Q) (D : Tr → Prop) (T : DaoliKernelV2Export.Nat)
    (hSplit : WenEntry.hSplit Tr Q S W G init prefixOf D T)
    (alarm : Q → DaoliKernelV2Export.Bool)
    (hSound : WenEntry.hSound Tr Q S W G init prefixOf D T alarm) : Nat := natToDao T

def sigmaAlarm (Tr : Type u) (Q : Type v) (S : Type w)
    (W : DaoliKernelV2Export.oa9_MonistWorld S) (G : S → Prop) (init : Tr → S)
    (prefixOf : DaoliKernelV2Export.Nat → Tr → Q) (D : Tr → Prop) (T : DaoliKernelV2Export.Nat)
    (hSplit : WenEntry.hSplit Tr Q S W G init prefixOf D T)
    (alarm : Q → DaoliKernelV2Export.Bool)
    (hSound : WenEntry.hSound Tr Q S W G init prefixOf D T alarm) : Q → Bool :=
  fun q => boolToDao (alarm q)

theorem hSplitGlue (Tr : Type u) (Q : Type v) (S : Type w)
    (W : DaoliKernelV2Export.oa9_MonistWorld S) (G : S → Prop) (init : Tr → S)
    (prefixOf : DaoliKernelV2Export.Nat → Tr → Q) (D : Tr → Prop) (T : DaoliKernelV2Export.Nat)
    (hSplit : WenEntry.hSplit Tr Q S W G init prefixOf D T)
    (alarm : Q → DaoliKernelV2Export.Bool)
    (hSound : WenEntry.hSound Tr Q S W G init prefixOf D T alarm) :
    DaoEntry.hSplit
      (sigmaTr Tr Q S W G init prefixOf D T hSplit alarm hSound)
      (sigmaQ Tr Q S W G init prefixOf D T hSplit alarm hSound)
      (sigmaS Tr Q S W G init prefixOf D T hSplit alarm hSound)
      (sigmaW Tr Q S W G init prefixOf D T hSplit alarm hSound)
      (sigmaG Tr Q S W G init prefixOf D T hSplit alarm hSound)
      (sigmaInit Tr Q S W G init prefixOf D T hSplit alarm hSound)
      (sigmaPrefixOf Tr Q S W G init prefixOf D T hSplit alarm hSound)
      (sigmaD Tr Q S W G init prefixOf D T hSplit alarm hSound)
      (sigmaT Tr Q S W G init prefixOf D T hSplit alarm hSound) :=
  (prefixSplitIff W G init prefixOf D T).mp hSplit

theorem hSoundGlue (Tr : Type u) (Q : Type v) (S : Type w)
    (W : DaoliKernelV2Export.oa9_MonistWorld S) (G : S → Prop) (init : Tr → S)
    (prefixOf : DaoliKernelV2Export.Nat → Tr → Q) (D : Tr → Prop) (T : DaoliKernelV2Export.Nat)
    (hSplit : WenEntry.hSplit Tr Q S W G init prefixOf D T)
    (alarm : Q → DaoliKernelV2Export.Bool)
    (hSound : WenEntry.hSound Tr Q S W G init prefixOf D T alarm) :
    DaoEntry.hSound
      (sigmaTr Tr Q S W G init prefixOf D T hSplit alarm hSound)
      (sigmaQ Tr Q S W G init prefixOf D T hSplit alarm hSound)
      (sigmaS Tr Q S W G init prefixOf D T hSplit alarm hSound)
      (sigmaW Tr Q S W G init prefixOf D T hSplit alarm hSound)
      (sigmaG Tr Q S W G init prefixOf D T hSplit alarm hSound)
      (sigmaInit Tr Q S W G init prefixOf D T hSplit alarm hSound)
      (sigmaPrefixOf Tr Q S W G init prefixOf D T hSplit alarm hSound)
      (sigmaD Tr Q S W G init prefixOf D T hSplit alarm hSound)
      (sigmaT Tr Q S W G init prefixOf D T hSplit alarm hSound)
      (sigmaAlarm Tr Q S W G init prefixOf D T hSplit alarm hSound) :=
  (soundAlarmIff W G init prefixOf D T alarm).mp hSound

theorem conclusionGlue (Tr : Type u) (Q : Type v) (S : Type w)
    (W : DaoliKernelV2Export.oa9_MonistWorld S) (G : S → Prop) (init : Tr → S)
    (prefixOf : DaoliKernelV2Export.Nat → Tr → Q) (D : Tr → Prop) (T : DaoliKernelV2Export.Nat)
    (hSplit : WenEntry.hSplit Tr Q S W G init prefixOf D T)
    (alarm : Q → DaoliKernelV2Export.Bool)
    (hSound : WenEntry.hSound Tr Q S W G init prefixOf D T alarm)
    (hDao : DaoEntry.conclusion
      (sigmaTr Tr Q S W G init prefixOf D T hSplit alarm hSound)
      (sigmaQ Tr Q S W G init prefixOf D T hSplit alarm hSound)
      (sigmaS Tr Q S W G init prefixOf D T hSplit alarm hSound)
      (sigmaW Tr Q S W G init prefixOf D T hSplit alarm hSound)
      (sigmaG Tr Q S W G init prefixOf D T hSplit alarm hSound)
      (sigmaInit Tr Q S W G init prefixOf D T hSplit alarm hSound)
      (sigmaPrefixOf Tr Q S W G init prefixOf D T hSplit alarm hSound)
      (sigmaD Tr Q S W G init prefixOf D T hSplit alarm hSound)
      (sigmaT Tr Q S W G init prefixOf D T hSplit alarm hSound)
      (sigmaAlarm Tr Q S W G init prefixOf D T hSplit alarm hSound)) :
    WenEntry.conclusion Tr Q S W G init prefixOf D T alarm :=
  match hDao with
  | ⟨b, hDb, hNb, hAl⟩ =>
    DaoliKernelV2Export.Exists.intro Tr _ b
      (DaoliKernelV2Export.And.intro _ _ hDb
        (DaoliKernelV2Export.And.intro _ _
          ((notIff (bearerNonemptyIff W G (init b))).mpr hNb)
          ((boolEqFalseIff _).mpr
            (eqTrans (eqSymm (eqCongrArg (fun t => boolToDao (alarm (prefixOf t b))) (natLeftInv T))) hAl))))

end Substitutions

theorem wenFromDao : WenStatement.{u, v, w} :=
  fun Tr Q S W G init prefixOf D T hSplit alarm hSound =>
    conclusionGlue Tr Q S W G init prefixOf D T hSplit alarm hSound
      (@Dao.Core.Extensions.SituatedProjection.monistPrefixSplitBlindsSoundAlarm.{u, v, w}
        (sigmaTr Tr Q S W G init prefixOf D T hSplit alarm hSound)
        (sigmaQ Tr Q S W G init prefixOf D T hSplit alarm hSound)
        (sigmaS Tr Q S W G init prefixOf D T hSplit alarm hSound)
        (sigmaW Tr Q S W G init prefixOf D T hSplit alarm hSound)
        (sigmaG Tr Q S W G init prefixOf D T hSplit alarm hSound)
        (sigmaInit Tr Q S W G init prefixOf D T hSplit alarm hSound)
        (sigmaPrefixOf Tr Q S W G init prefixOf D T hSplit alarm hSound)
        (sigmaD Tr Q S W G init prefixOf D T hSplit alarm hSound)
        (sigmaT Tr Q S W G init prefixOf D T hSplit alarm hSound)
        (hSplitGlue Tr Q S W G init prefixOf D T hSplit alarm hSound)
        (sigmaAlarm Tr Q S W G init prefixOf D T hSplit alarm hSound)
        (hSoundGlue Tr Q S W G init prefixOf D T hSplit alarm hSound))

theorem daoFromWen : DaoStatement.{u, v, w} :=
  fun {Tr Q S} W G init prefixOf D T hSplit alarm hSound =>
    let wPre : DaoliKernelV2Export.Nat → Tr → Q := fun n tr => prefixOf (natToDao n) tr
    let wAl : Q → DaoliKernelV2Export.Bool := fun q => boolFromDao (alarm q)
    let hSpW : DaoliKernelV2Export.oa9_PrefixSplit Tr Q wPre D
        (fun tr => DaoliKernelV2Export.oa9_Nonempty (DaoliKernelV2Export.oa9_BearerWitness S (worldFromDao W) G (init tr)))
        (natFromDao T) :=
      match hSplit with
      | ⟨g, b, hDg, hDb, hPreEq, hSg, hNb⟩ =>
        let hEq : wPre (natFromDao T) g = wPre (natFromDao T) b :=
          eqTrans (eqCongrArg (fun t => prefixOf t g) (natRightInv T))
            (eqTrans hPreEq (eqSymm (eqCongrArg (fun t => prefixOf t b) (natRightInv T))))
        DaoliKernelV2Export.Exists.intro Tr _ g
          (DaoliKernelV2Export.Exists.intro Tr _ b
            (DaoliKernelV2Export.And.intro _ _ hDg
              (DaoliKernelV2Export.And.intro _ _ hDb
                (DaoliKernelV2Export.And.intro _ _ ((eqIff _ _).mpr hEq)
                  (DaoliKernelV2Export.And.intro _ _
                    ((bearerNonemptyIff (worldFromDao W) G (init g)).mpr hSg)
                    ((notIff (bearerNonemptyIff (worldFromDao W) G (init b))).mpr hNb))))))
    let hSoW : DaoliKernelV2Export.oa9_SoundAlarm Tr Q wPre D
        (fun tr => DaoliKernelV2Export.oa9_Nonempty (DaoliKernelV2Export.oa9_BearerWitness S (worldFromDao W) G (init tr)))
        (natFromDao T) wAl :=
      fun x hx hS =>
        (boolEqFalseIff _).mpr
          (eqTrans (boolRightInv _)
            (eqTrans (eqCongrArg (fun t => alarm (prefixOf t x)) (natRightInv T))
              (hSound x hx ((bearerNonemptyIff (worldFromDao W) G (init x)).mp hS))))
    let hRes := @DaoliKernelV2Export.oa9_monist_prefix_split_blinds_sound_alarm.{u, v, w}
      Tr Q S (worldFromDao W) G init wPre D (natFromDao T) hSpW wAl hSoW
    match (existsIff _).mp hRes with
    | ⟨b, hb⟩ =>
      DaoliKernelV2Export.And.rec
        (motive := fun _ => DaoEntry.conclusion Tr Q S W G init prefixOf D T alarm)
        (fun hDb hb1 =>
          DaoliKernelV2Export.And.rec
            (motive := fun _ => DaoEntry.conclusion Tr Q S W G init prefixOf D T alarm)
            (fun hNb hAl =>
              ⟨b, hDb, (notIff (bearerNonemptyIff (worldFromDao W) G (init b))).mp hNb,
               eqTrans (eqSymm (eqCongrArg (fun t => alarm (prefixOf t b)) (natRightInv T)))
                 (eqTrans (eqSymm (boolRightInv _)) ((boolEqFalseIff _).mp hAl))⟩)
            hb1)
        hb

def spec : Guard.Spec where
  id := "oa9_monist_prefix_split_blinds_sound_alarm"
  wenZh := "独世前分盲真警"
  wenEn := "oa9_monist_prefix_split_blinds_sound_alarm"
  wenUnit := "DAO-ORTHOGONAL-AXES-C"
  wenFile := "wen/examples/general/canon/10_orthogonal_axes_and_situated.gwen"
  wenThm := ``DaoliKernelV2Export.oa9_monist_prefix_split_blinds_sound_alarm
  daoThm := ``Dao.Core.Extensions.SituatedProjection.monistPrefixSplitBlindsSoundAlarm
  daoFile := "formal/Dao/Core/Extensions/SituatedProjection.lean"
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  dataBridges := [
    (``DaoliKernelV2Export.False, ``False, ``falseIff),
    (``DaoliKernelV2Export.Not, ``Not, ``notIff),
    (``DaoliKernelV2Export.Eq, ``Eq, ``eqIff),
    (``DaoliKernelV2Export.And, ``And, ``andIff),
    (``DaoliKernelV2Export.Exists, ``Exists, ``existsIff),
    (``DaoliKernelV2Export.Nat, ``Nat, ``natLeftInv),
    (``DaoliKernelV2Export.Bool, ``Bool, ``boolLeftInv),
    (``DaoliKernelV2Export.oa9_MonistWorld, ``Dao.Core.Extensions.SituatedProjection.MonistWorld, ``worldLeftInv),
    (``DaoliKernelV2Export.oa9_BearerWitness, ``Dao.Core.Extensions.SituatedProjection.BearerWitness, ``bearerNonemptyIff)]
  helpers := [
    ``natToDao, ``natFromDao, ``natRightInv, ``boolToDao, ``boolFromDao, ``boolRightInv,
    ``boolEqFalseIff, ``worldToDao, ``worldFromDao, ``prefixSplitIff, ``soundAlarmIff]
  wenFromDao := ``wenFromDao
  daoFromWen := ``daoFromWen
  grade := "c"
  relation := "instance"
  specialised := "universe-polymorphic SituatedProjection finite-prefix split blindness (验 ⊭) on BearerWitness trajectories (zero carrier restriction)"
  wenSide := [
    { sort := "carrier", index := 0, name := "Tr" },
    { sort := "carrier", index := 1, name := "Q" },
    { sort := "carrier", index := 2, name := "S" },
    { sort := "carrier", index := 3, name := "W" },
    { sort := "carrier", index := 4, name := "G" },
    { sort := "carrier", index := 5, name := "init" },
    { sort := "carrier", index := 6, name := "prefixOf" },
    { sort := "carrier", index := 7, name := "D" },
    { sort := "carrier", index := 8, name := "T" },
    { sort := "premise", index := 9, name := "hSplit", entry := ``WenEntry.hSplit },
    { sort := "carrier", index := 10, name := "alarm" },
    { sort := "premise", index := 11, name := "hSound", entry := ``WenEntry.hSound },
    { sort := "conclusion", index := 12, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "carrier", index := 0, name := "Tr", glue := ``sigmaTr },
    { sort := "carrier", index := 1, name := "Q", glue := ``sigmaQ },
    { sort := "carrier", index := 2, name := "S", glue := ``sigmaS },
    { sort := "carrier", index := 3, name := "W", glue := ``sigmaW },
    { sort := "carrier", index := 4, name := "G", glue := ``sigmaG },
    { sort := "carrier", index := 5, name := "init", glue := ``sigmaInit },
    { sort := "carrier", index := 6, name := "prefixOf", glue := ``sigmaPrefixOf },
    { sort := "carrier", index := 7, name := "D", glue := ``sigmaD },
    { sort := "carrier", index := 8, name := "T", glue := ``sigmaT },
    { sort := "premise", index := 9, name := "hSplit", entry := ``DaoEntry.hSplit, glue := ``hSplitGlue },
    { sort := "carrier", index := 10, name := "alarm", glue := ``sigmaAlarm },
    { sort := "premise", index := 11, name := "hSound", entry := ``DaoEntry.hSound, glue := ``hSoundGlue },
    { sort := "conclusion", index := 12, name := "conclusion", entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]

#eval Guard.run spec `WenBridges.General.OrthogonalAxesSituated.MonistPrefixSplitAlarm

#print axioms wenStatementIsExport
#print axioms daoStatementIsDao
#print axioms hSplitGlue
#print axioms hSoundGlue
#print axioms conclusionGlue
#print axioms wenFromDao
#print axioms daoFromWen

end MonistPrefixSplitAlarm

end WenBridges.General.OrthogonalAxesSituated
