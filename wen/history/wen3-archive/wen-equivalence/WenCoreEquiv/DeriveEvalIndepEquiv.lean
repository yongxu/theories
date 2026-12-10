import Becoming.EvaluativeIndependence
import WenCoreExport.DeriveEvalIndepExport

set_option autoImplicit false

namespace WenCoreEquiv.DeriveEvalIndep

open DaoliKernelExport

universe u u' v w x

/-!
Pure `Init`-only (axiom-free, hole-free, zero `propext`/`funext`/`simp`) equivalence bridge
between `Becoming.EvaluativeIndependence` and `WenCoreExport/DeriveEvalIndepExport.lean`
(`导/独界导.wen`, 36/36 core spine theorems across Sections 1, 2C, 3, and 4).
-/

-- ============================================================================
-- 1. Core Logic & Data Bridges
-- ============================================================================

theorem deq_iff_eq_sort {A : Sort u} (a b : A) : DEq.{u} A a b ↔ a = b :=
  ⟨fun h => @DEq.rec.{0, u} A a (fun c _ => a = c) rfl b h,
   fun h => by subst h; exact DEq.refl⟩

theorem deq_iff_eq {A : Type u} (a b : A) : DEq.{u + 1} A a b ↔ a = b :=
  deq_iff_eq_sort a b

theorem dand_iff_and (A B : Prop) : DAnd A B ↔ A ∧ B :=
  ⟨fun h => @DAnd.rec.{0} A B (fun _ => A ∧ B) (fun ha hb => ⟨ha, hb⟩) h,
   fun ⟨ha, hb⟩ => DAnd.conj ha hb⟩

theorem dand_to_iff {A B : Prop} (h : DAnd (A → B) (B → A)) : A ↔ B :=
  ⟨@DAnd.rec.{0} (A → B) (B → A) (fun _ => A → B) (fun f _ => f) h,
   @DAnd.rec.{0} (A → B) (B → A) (fun _ => B → A) (fun _ g => g) h⟩

theorem iff_to_dand {A B : Prop} (h : A ↔ B) : DAnd (A → B) (B → A) :=
  DAnd.conj h.mp h.mpr

theorem dor_iff_or (A B : Prop) : DOr A B ↔ A ∨ B :=
  ⟨fun h => @DOr.rec A B (fun _ => A ∨ B) Or.inl Or.inr h,
   fun h => match h with | Or.inl a => DOr.inl a | Or.inr b => DOr.inr b⟩

theorem dnot_iff_not (A : Prop) : (A → DFalse) ↔ ¬ A :=
  ⟨fun h a => DFalse.rec (fun _ => False) (h a), fun h a => False.elim (h a)⟩

theorem dtrue_iff_true : DTrue ↔ True :=
  ⟨fun _ => trivial, fun _ => DTrue.intro⟩

theorem dexists_iff_exists {α : Sort u} (P : α → Prop) :
    DaoliKernelExport.Exists.{u} α P ↔ _root_.Exists P :=
  ⟨fun h => @DaoliKernelExport.Exists.rec.{u} α P (fun _ => _root_.Exists P) (fun w hw => ⟨w, hw⟩) h,
   fun ⟨w, hw⟩ => DaoliKernelExport.Exists.mk w hw⟩

def dbOfBool : Bool → DBool
  | false => DBool.bfalse
  | true => DBool.btrue

def boolOfDb : DBool → Bool
  | DBool.bfalse => false
  | DBool.btrue => true

theorem dbOfBool_boolOfDb (b : DBool) : dbOfBool (boolOfDb b) = b := by
  cases b <;> rfl

theorem boolOfDb_dbOfBool (b : Bool) : boolOfDb (dbOfBool b) = b := by
  cases b <;> rfl

def dnOfNat : Nat → DNat
  | 0 => DNat.zero
  | n + 1 => DNat.succ (dnOfNat n)

def natOfDn : DNat → Nat
  | DNat.zero => 0
  | DNat.succ n => natOfDn n + 1

theorem natOfDn_dnOfNat : ∀ n : Nat, natOfDn (dnOfNat n) = n
  | 0 => rfl
  | n + 1 => congrArg (· + 1) (natOfDn_dnOfNat n)

theorem dnOfNat_natOfDn : ∀ n : DNat, dnOfNat (natOfDn n) = n
  | DNat.zero => rfl
  | DNat.succ n => congrArg DNat.succ (dnOfNat_natOfDn n)

theorem dnatLe_of_natLe : ∀ {m n : Nat}, m ≤ n → DaoliKernelExport.Le (dnOfNat m) (dnOfNat n)
  | _, _, Nat.le.refl => DaoliKernelExport.Le.refl
  | _, _, Nat.le.step h => DaoliKernelExport.Le.step _ (dnatLe_of_natLe h)

theorem natLe_of_dnatLe {m n : DNat} (h : DaoliKernelExport.Le m n) : natOfDn m ≤ natOfDn n :=
  @DaoliKernelExport.Le.rec m (fun k _ => natOfDn m ≤ natOfDn k)
    (Nat.le_refl (natOfDn m)) (fun _ _ ih => Nat.le_succ_of_le ih) n h

theorem dnatLe_iff_natLe (m n : DNat) :
    DaoliKernelExport.Le m n ↔ natOfDn m ≤ natOfDn n :=
  ⟨natLe_of_dnatLe, fun h => by
    have h' := dnatLe_of_natLe h
    rw [dnOfNat_natOfDn, dnOfNat_natOfDn] at h'
    exact h'⟩

theorem dnatLe_dnOfNat_iff (m n : Nat) :
    DaoliKernelExport.Le (dnOfNat m) (dnOfNat n) ↔ m ≤ n :=
  ⟨fun h => by
     have h' := natLe_of_dnatLe h
     rw [natOfDn_dnOfNat, natOfDn_dnOfNat] at h'
     exact h',
   dnatLe_of_natLe⟩

def triVarToLean : DaoliKernelExport.TriVar → Becoming.EvaluativeIndependence.TriVar
  | DaoliKernelExport.TriVar.v0 => .v0
  | DaoliKernelExport.TriVar.v1 => .v1
  | DaoliKernelExport.TriVar.v2 => .v2

def leanToTriVar : Becoming.EvaluativeIndependence.TriVar → DaoliKernelExport.TriVar
  | .v0 => DaoliKernelExport.TriVar.v0
  | .v1 => DaoliKernelExport.TriVar.v1
  | .v2 => DaoliKernelExport.TriVar.v2

theorem triVar_rt1 (v : DaoliKernelExport.TriVar) : leanToTriVar (triVarToLean v) = v := by
  cases v <;> rfl

theorem triVar_rt2 (v : Becoming.EvaluativeIndependence.TriVar) : triVarToLean (leanToTriVar v) = v := by
  cases v <;> rfl

def ctxToLean : DaoliKernelExport.TriangleContext → Becoming.EvaluativeIndependence.TriangleContext
  | DaoliKernelExport.TriangleContext.c01 => .c01
  | DaoliKernelExport.TriangleContext.c12 => .c12
  | DaoliKernelExport.TriangleContext.c20 => .c20

def leanToCtx : Becoming.EvaluativeIndependence.TriangleContext → DaoliKernelExport.TriangleContext
  | .c01 => DaoliKernelExport.TriangleContext.c01
  | .c12 => DaoliKernelExport.TriangleContext.c12
  | .c20 => DaoliKernelExport.TriangleContext.c20

theorem ctx_rt1 (c : DaoliKernelExport.TriangleContext) : leanToCtx (ctxToLean c) = c := by
  cases c <;> rfl

theorem ctx_rt2 (c : Becoming.EvaluativeIndependence.TriangleContext) : ctxToLean (leanToCtx c) = c := by
  cases c <;> rfl

theorem contextVars_fst_bridge (c : DaoliKernelExport.TriangleContext) :
    triVarToLean (DaoliKernelExport.Prod.fst _ _ (DaoliKernelExport.contextVars c)) =
      (Becoming.EvaluativeIndependence.contextVars (ctxToLean c)).1 := by
  cases c <;> rfl

theorem contextVars_snd_bridge (c : DaoliKernelExport.TriangleContext) :
    triVarToLean (DaoliKernelExport.Prod.snd _ _ (DaoliKernelExport.contextVars c)) =
      (Becoming.EvaluativeIndependence.contextVars (ctxToLean c)).2 := by
  cases c <;> rfl

def assignToLean (f : DaoliKernelExport.TriVar → DBool) :
    Becoming.EvaluativeIndependence.TriVar → Bool :=
  fun v => boolOfDb (f (leanToTriVar v))

def assignToWen (f : Becoming.EvaluativeIndependence.TriVar → Bool) :
    DaoliKernelExport.TriVar → DBool :=
  fun v => dbOfBool (f (triVarToLean v))

theorem localValid_assignToLean (c : DaoliKernelExport.TriangleContext)
    (f : DaoliKernelExport.TriVar → DBool) :
    DaoliKernelExport.LocalContextValid c f ↔
      Becoming.EvaluativeIndependence.LocalContextValid (ctxToLean c) (assignToLean f) := by
  unfold DaoliKernelExport.LocalContextValid Becoming.EvaluativeIndependence.LocalContextValid assignToLean
  rw [← contextVars_fst_bridge c, ← contextVars_snd_bridge c, triVar_rt1, triVar_rt1]
  constructor
  · intro h heq
    exact DFalse.rec (fun _ => False) (h ((deq_iff_eq _ _).mpr (by
      calc f (DaoliKernelExport.Prod.fst _ _ (DaoliKernelExport.contextVars c))
          = dbOfBool (boolOfDb (f (DaoliKernelExport.Prod.fst _ _ (DaoliKernelExport.contextVars c)))) :=
            (dbOfBool_boolOfDb _).symm
        _ = dbOfBool (boolOfDb (f (DaoliKernelExport.Prod.snd _ _ (DaoliKernelExport.contextVars c)))) :=
            congrArg dbOfBool heq
        _ = f (DaoliKernelExport.Prod.snd _ _ (DaoliKernelExport.contextVars c)) :=
            dbOfBool_boolOfDb _)))
  · intro h heq
    exact False.elim (h (congrArg boolOfDb ((deq_iff_eq _ _).mp heq)))

theorem localValid_assignToWen (c : Becoming.EvaluativeIndependence.TriangleContext)
    (f : Becoming.EvaluativeIndependence.TriVar → Bool) :
    Becoming.EvaluativeIndependence.LocalContextValid c f ↔
      DaoliKernelExport.LocalContextValid (leanToCtx c) (assignToWen f) := by
  have h := (localValid_assignToLean (leanToCtx c) (assignToWen f)).symm
  rw [ctx_rt2] at h
  have hAssign : ∀ v, assignToLean (assignToWen f) v = f v := by
    intro v
    dsimp [assignToLean, assignToWen]
    rw [triVar_rt2, boolOfDb_dbOfBool]
  constructor
  · intro hv
    refine h.mp ?_
    unfold Becoming.EvaluativeIndependence.LocalContextValid at hv ⊢
    rw [hAssign, hAssign]
    exact hv
  · intro hv
    have hv' := h.mpr hv
    unfold Becoming.EvaluativeIndependence.LocalContextValid at hv' ⊢
    rw [hAssign, hAssign] at hv'
    exact hv'

def branchToLean : DaoliKernelExport.WorldBranch → Becoming.EvaluativeIndependence.WorldBranch
  | DaoliKernelExport.WorldBranch.worldA => .worldA
  | DaoliKernelExport.WorldBranch.worldB => .worldB

def leanToBranch : Becoming.EvaluativeIndependence.WorldBranch → DaoliKernelExport.WorldBranch
  | .worldA => DaoliKernelExport.WorldBranch.worldA
  | .worldB => DaoliKernelExport.WorldBranch.worldB

theorem surviveStep_bridge (b : DaoliKernelExport.WorldBranch) (a : DBool) (d : DNat) :
    natOfDn (DaoliKernelExport.surviveStep b a d) =
      Becoming.EvaluativeIndependence.surviveStep (branchToLean b) (boolOfDb a) (natOfDn d) := by
  cases b <;> cases a <;> rfl

noncomputable def twoWorldToLean (s : DaoliKernelExport.TwoWorldState) :
    Becoming.EvaluativeIndependence.TwoWorldState :=
  ⟨natOfDn (DaoliKernelExport.TwoWorldState.upstream s),
   natOfDn (DaoliKernelExport.TwoWorldState.downstream s),
   branchToLean (DaoliKernelExport.TwoWorldState.branch s)⟩

noncomputable def sysToLean {S : Type u} {V : Type v} {Obs : Type w} {Act : Type x}
    (sys : DaoliKernelExport.CoupledValueSystem.{u, v, w, x} S V Obs Act) :
    Becoming.EvaluativeIndependence.CoupledValueSystem S V Obs Act where
  obs := DaoliKernelExport.CoupledValueSystem.obs S V Obs Act sys
  policy := DaoliKernelExport.CoupledValueSystem.policy S V Obs Act sys
  update := DaoliKernelExport.CoupledValueSystem.update S V Obs Act sys
  step := DaoliKernelExport.CoupledValueSystem.step S V Obs Act sys

noncomputable def leanToSys {S : Type u} {V : Type v} {Obs : Type w} {Act : Type x}
    (sys : Becoming.EvaluativeIndependence.CoupledValueSystem S V Obs Act) :
    DaoliKernelExport.CoupledValueSystem.{u, v, w, x} S V Obs Act :=
  DaoliKernelExport.CoupledValueSystem.mk sys.obs sys.policy sys.update sys.step

theorem coupledOrbit_sysToLean_bridge {S : Type u} {V : Type v} {Obs : Type w} {Act : Type x}
    (sys : DaoliKernelExport.CoupledValueSystem.{u, v, w, x} S V Obs Act)
    (s0 : S) (v0 : V) (t : Nat) :
    DaoliKernelExport.Prod.fst S V (DaoliKernelExport.coupledOrbit S V Obs Act sys s0 v0 (dnOfNat t)) =
      (Becoming.EvaluativeIndependence.coupledOrbit (sysToLean sys) s0 v0 t).1 ∧
    DaoliKernelExport.Prod.snd S V (DaoliKernelExport.coupledOrbit S V Obs Act sys s0 v0 (dnOfNat t)) =
      (Becoming.EvaluativeIndependence.coupledOrbit (sysToLean sys) s0 v0 t).2 := by
  induction t with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    rcases ih with ⟨ih1, ih2⟩
    constructor
    · change (sysToLean sys).step
        (DaoliKernelExport.Prod.fst S V (DaoliKernelExport.coupledOrbit S V Obs Act sys s0 v0 (dnOfNat k)))
        ((sysToLean sys).policy ((sysToLean sys).obs
          (DaoliKernelExport.Prod.fst S V (DaoliKernelExport.coupledOrbit S V Obs Act sys s0 v0 (dnOfNat k))))
          (DaoliKernelExport.Prod.snd S V (DaoliKernelExport.coupledOrbit S V Obs Act sys s0 v0 (dnOfNat k)))) =
        (sysToLean sys).step (Becoming.EvaluativeIndependence.coupledOrbit (sysToLean sys) s0 v0 k).1
          ((sysToLean sys).policy ((sysToLean sys).obs
            (Becoming.EvaluativeIndependence.coupledOrbit (sysToLean sys) s0 v0 k).1)
            (Becoming.EvaluativeIndependence.coupledOrbit (sysToLean sys) s0 v0 k).2)
      rw [ih1, ih2]
    · change (sysToLean sys).update
        (DaoliKernelExport.Prod.snd S V (DaoliKernelExport.coupledOrbit S V Obs Act sys s0 v0 (dnOfNat k)))
        ((sysToLean sys).obs
          (DaoliKernelExport.Prod.fst S V (DaoliKernelExport.coupledOrbit S V Obs Act sys s0 v0 (dnOfNat k)))) =
        (sysToLean sys).update (Becoming.EvaluativeIndependence.coupledOrbit (sysToLean sys) s0 v0 k).2
          ((sysToLean sys).obs (Becoming.EvaluativeIndependence.coupledOrbit (sysToLean sys) s0 v0 k).1)
      rw [ih1, ih2]

theorem coupledOrbit_leanToSys_bridge {S : Type u} {V : Type v} {Obs : Type w} {Act : Type x}
    (sys : Becoming.EvaluativeIndependence.CoupledValueSystem S V Obs Act)
    (s0 : S) (v0 : V) (t : Nat) :
    DaoliKernelExport.Prod.fst S V (DaoliKernelExport.coupledOrbit S V Obs Act (leanToSys sys) s0 v0 (dnOfNat t)) =
      (Becoming.EvaluativeIndependence.coupledOrbit sys s0 v0 t).1 ∧
    DaoliKernelExport.Prod.snd S V (DaoliKernelExport.coupledOrbit S V Obs Act (leanToSys sys) s0 v0 (dnOfNat t)) =
      (Becoming.EvaluativeIndependence.coupledOrbit sys s0 v0 t).2 := by
  induction t with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    rcases ih with ⟨ih1, ih2⟩
    constructor
    · change sys.step
        (DaoliKernelExport.Prod.fst S V (DaoliKernelExport.coupledOrbit S V Obs Act (leanToSys sys) s0 v0 (dnOfNat k)))
        (sys.policy (sys.obs
          (DaoliKernelExport.Prod.fst S V (DaoliKernelExport.coupledOrbit S V Obs Act (leanToSys sys) s0 v0 (dnOfNat k))))
          (DaoliKernelExport.Prod.snd S V (DaoliKernelExport.coupledOrbit S V Obs Act (leanToSys sys) s0 v0 (dnOfNat k)))) =
        sys.step (Becoming.EvaluativeIndependence.coupledOrbit sys s0 v0 k).1
          (sys.policy (sys.obs (Becoming.EvaluativeIndependence.coupledOrbit sys s0 v0 k).1)
            (Becoming.EvaluativeIndependence.coupledOrbit sys s0 v0 k).2)
      rw [ih1, ih2]
    · change sys.update
        (DaoliKernelExport.Prod.snd S V (DaoliKernelExport.coupledOrbit S V Obs Act (leanToSys sys) s0 v0 (dnOfNat k)))
        (sys.obs
          (DaoliKernelExport.Prod.fst S V (DaoliKernelExport.coupledOrbit S V Obs Act (leanToSys sys) s0 v0 (dnOfNat k)))) =
        sys.update (Becoming.EvaluativeIndependence.coupledOrbit sys s0 v0 k).2
          (sys.obs (Becoming.EvaluativeIndependence.coupledOrbit sys s0 v0 k).1)
      rw [ih1, ih2]

theorem twoWorldOrbit_toLean {V : Type v}
    (pol : Nat → V → Bool) (upd : V → Nat → V)
    (s0 : DaoliKernelExport.TwoWorldState) (v0 : V) (t : Nat) :
    let polW : DNat → V → DBool := fun dn v => dbOfBool (pol (natOfDn dn) v)
    let updW : V → DNat → V := fun v dn => upd v (natOfDn dn)
    twoWorldToLean (DaoliKernelExport.Prod.fst _ _
      (DaoliKernelExport.coupledOrbit _ V DNat DBool (DaoliKernelExport.twoWorldSystem V polW updW) s0 v0 (dnOfNat t))) =
      (Becoming.EvaluativeIndependence.coupledOrbit
        (Becoming.EvaluativeIndependence.twoWorldSystem pol upd)
        (twoWorldToLean s0) v0 t).1 ∧
    DaoliKernelExport.Prod.snd _ _
      (DaoliKernelExport.coupledOrbit _ V DNat DBool (DaoliKernelExport.twoWorldSystem V polW updW) s0 v0 (dnOfNat t)) =
      (Becoming.EvaluativeIndependence.coupledOrbit
        (Becoming.EvaluativeIndependence.twoWorldSystem pol upd)
        (twoWorldToLean s0) v0 t).2 := by
  intro polW updW
  induction t with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    rcases ih with ⟨ih1, ih2⟩
    let sW := DaoliKernelExport.Prod.fst _ _
      (DaoliKernelExport.coupledOrbit _ V DNat DBool (DaoliKernelExport.twoWorldSystem V polW updW) s0 v0 (dnOfNat k))
    let vW := DaoliKernelExport.Prod.snd _ _
      (DaoliKernelExport.coupledOrbit _ V DNat DBool (DaoliKernelExport.twoWorldSystem V polW updW) s0 v0 (dnOfNat k))
    let sL := (Becoming.EvaluativeIndependence.coupledOrbit
      (Becoming.EvaluativeIndependence.twoWorldSystem pol upd) (twoWorldToLean s0) v0 k).1
    let vL := (Becoming.EvaluativeIndependence.coupledOrbit
      (Becoming.EvaluativeIndependence.twoWorldSystem pol upd) (twoWorldToLean s0) v0 k).2
    have hUp : natOfDn (DaoliKernelExport.TwoWorldState.upstream sW) = sL.upstream :=
      congrArg Becoming.EvaluativeIndependence.TwoWorldState.upstream ih1
    have hDn : natOfDn (DaoliKernelExport.TwoWorldState.downstream sW) = sL.downstream :=
      congrArg Becoming.EvaluativeIndependence.TwoWorldState.downstream ih1
    have hBr : branchToLean (DaoliKernelExport.TwoWorldState.branch sW) = sL.branch :=
      congrArg Becoming.EvaluativeIndependence.TwoWorldState.branch ih1
    have hV : vW = vL := ih2
    constructor
    · change Becoming.EvaluativeIndependence.TwoWorldState.mk
        (natOfDn (DaoliKernelExport.TwoWorldState.upstream sW) + 1)
        (natOfDn (DaoliKernelExport.surviveStep (DaoliKernelExport.TwoWorldState.branch sW)
          (dbOfBool (pol (natOfDn (DaoliKernelExport.TwoWorldState.upstream sW)) vW))
          (DaoliKernelExport.TwoWorldState.downstream sW)))
        (branchToLean (DaoliKernelExport.TwoWorldState.branch sW)) =
        Becoming.EvaluativeIndependence.TwoWorldState.mk
          (sL.upstream + 1)
          (Becoming.EvaluativeIndependence.surviveStep sL.branch (pol sL.upstream vL) sL.downstream)
          sL.branch
      rw [surviveStep_bridge, boolOfDb_dbOfBool, hUp, hDn, hBr, hV]
    · change upd vW (natOfDn (DaoliKernelExport.TwoWorldState.upstream sW)) = upd vL sL.upstream
      rw [hUp, hV]

theorem twoWorldOrbit_toWen {V : Type v}
    (pol : DNat → V → DBool) (upd : V → DNat → V)
    (s0 : DaoliKernelExport.TwoWorldState) (v0 : V) (t : Nat) :
    let polL : Nat → V → Bool := fun n v => boolOfDb (pol (dnOfNat n) v)
    let updL : V → Nat → V := fun v n => upd v (dnOfNat n)
    twoWorldToLean (DaoliKernelExport.Prod.fst _ _
      (DaoliKernelExport.coupledOrbit _ V DNat DBool (DaoliKernelExport.twoWorldSystem V pol upd) s0 v0 (dnOfNat t))) =
      (Becoming.EvaluativeIndependence.coupledOrbit
        (Becoming.EvaluativeIndependence.twoWorldSystem polL updL)
        (twoWorldToLean s0) v0 t).1 ∧
    DaoliKernelExport.Prod.snd _ _
      (DaoliKernelExport.coupledOrbit _ V DNat DBool (DaoliKernelExport.twoWorldSystem V pol upd) s0 v0 (dnOfNat t)) =
      (Becoming.EvaluativeIndependence.coupledOrbit
        (Becoming.EvaluativeIndependence.twoWorldSystem polL updL)
        (twoWorldToLean s0) v0 t).2 := by
  intro polL updL
  induction t with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    rcases ih with ⟨ih1, ih2⟩
    let sW := DaoliKernelExport.Prod.fst _ _
      (DaoliKernelExport.coupledOrbit _ V DNat DBool (DaoliKernelExport.twoWorldSystem V pol upd) s0 v0 (dnOfNat k))
    let vW := DaoliKernelExport.Prod.snd _ _
      (DaoliKernelExport.coupledOrbit _ V DNat DBool (DaoliKernelExport.twoWorldSystem V pol upd) s0 v0 (dnOfNat k))
    let sL := (Becoming.EvaluativeIndependence.coupledOrbit
      (Becoming.EvaluativeIndependence.twoWorldSystem polL updL) (twoWorldToLean s0) v0 k).1
    let vL := (Becoming.EvaluativeIndependence.coupledOrbit
      (Becoming.EvaluativeIndependence.twoWorldSystem polL updL) (twoWorldToLean s0) v0 k).2
    have hUp : natOfDn (DaoliKernelExport.TwoWorldState.upstream sW) = sL.upstream :=
      congrArg Becoming.EvaluativeIndependence.TwoWorldState.upstream ih1
    have hDn : natOfDn (DaoliKernelExport.TwoWorldState.downstream sW) = sL.downstream :=
      congrArg Becoming.EvaluativeIndependence.TwoWorldState.downstream ih1
    have hBr : branchToLean (DaoliKernelExport.TwoWorldState.branch sW) = sL.branch :=
      congrArg Becoming.EvaluativeIndependence.TwoWorldState.branch ih1
    have hDUp : dnOfNat (natOfDn (DaoliKernelExport.TwoWorldState.upstream sW)) =
        dnOfNat sL.upstream := congrArg dnOfNat hUp
    rw [dnOfNat_natOfDn] at hDUp
    have hV : vW = vL := ih2
    constructor
    · change Becoming.EvaluativeIndependence.TwoWorldState.mk
        (natOfDn (DaoliKernelExport.TwoWorldState.upstream sW) + 1)
        (natOfDn (DaoliKernelExport.surviveStep (DaoliKernelExport.TwoWorldState.branch sW)
          (pol (DaoliKernelExport.TwoWorldState.upstream sW) vW)
          (DaoliKernelExport.TwoWorldState.downstream sW)))
        (branchToLean (DaoliKernelExport.TwoWorldState.branch sW)) =
        Becoming.EvaluativeIndependence.TwoWorldState.mk
          (sL.upstream + 1)
          (Becoming.EvaluativeIndependence.surviveStep sL.branch
            (boolOfDb (pol (dnOfNat sL.upstream) vL)) sL.downstream)
          sL.branch
      rw [surviveStep_bridge, hUp, hDn, hBr, hDUp, hV]
    · change upd vW (DaoliKernelExport.TwoWorldState.upstream sW) = upd vL (dnOfNat sL.upstream)
      rw [hDUp, hV]

theorem reachesAlong_iff {F : Type v} (rel : F → F → Prop) (a b : F) :
    DaoliKernelExport.ReachesAlong.{v} F rel a b ↔
      Becoming.EvaluativeIndependence.ReachesAlong rel a b :=
  ⟨fun h => @DaoliKernelExport.ReachesAlong.rec.{v} F rel a
     (fun y _ => Becoming.EvaluativeIndependence.ReachesAlong rel a y)
     (Becoming.EvaluativeIndependence.ReachesAlong.refl a)
     (fun _ _ _ hr ih => Becoming.EvaluativeIndependence.ReachesAlong.step ih hr) b h,
   fun h => by
     induction h with
     | refl => exact DaoliKernelExport.ReachesAlong.refl
     | @step y z _ hr ih => exact DaoliKernelExport.ReachesAlong.step y z ih hr⟩

theorem scopeLe_iff {Pos : Type u} {F : Type v}
    (s1 : Pos → DNat → F → Prop) (s2 : Pos → DNat → F → Prop) :
    DaoliKernelExport.ScopeLe.{u, v} Pos F s1 s2 ↔
      Becoming.EvaluativeIndependence.ScopeLe
        (fun p n f => s1 p (dnOfNat n) f) (fun p n f => s2 p (dnOfNat n) f) := by
  constructor
  · intro h p n f hs
    exact h p (dnOfNat n) f hs
  · intro h p dn f hs
    have h' := h p (natOfDn dn) f
    dsimp at h'
    rw [dnOfNat_natOfDn] at h'
    exact h' hs

theorem scopeLt_iff {Pos : Type u} {F : Type v}
    (s1 : Pos → DNat → F → Prop) (s2 : Pos → DNat → F → Prop) :
    DaoliKernelExport.ScopeLt.{u, v} Pos F s1 s2 ↔
      Becoming.EvaluativeIndependence.ScopeLt
        (fun p n f => s1 p (dnOfNat n) f) (fun p n f => s2 p (dnOfNat n) f) := by
  constructor
  · intro h
    have ⟨hle, hex⟩ := (dand_iff_and _ _).mp h
    refine ⟨(scopeLe_iff s1 s2).mp hle, ?_⟩
    rcases (dexists_iff_exists _).mp hex with ⟨p, hex2⟩
    rcases (dexists_iff_exists _).mp hex2 with ⟨dn, hex3⟩
    rcases (dexists_iff_exists _).mp hex3 with ⟨f, hpair⟩
    have ⟨h2, hnot1⟩ := (dand_iff_and _ _).mp hpair
    refine ⟨p, natOfDn dn, f, ?_, fun h1 => (dnot_iff_not _).mp hnot1 ?_⟩
    · dsimp; rw [dnOfNat_natOfDn]; exact h2
    · dsimp at h1; rw [dnOfNat_natOfDn] at h1; exact h1
  · intro ⟨hle, p, n, f, h2, hnot1⟩
    refine (dand_iff_and _ _).mpr ⟨(scopeLe_iff s1 s2).mpr hle, ?_⟩
    exact DaoliKernelExport.Exists.mk p (DaoliKernelExport.Exists.mk (dnOfNat n)
      (DaoliKernelExport.Exists.mk f ((dand_iff_and _ _).mpr ⟨h2, (dnot_iff_not _).mpr hnot1⟩)))

def ladderToLean : DaoliKernelExport.LadderFormation → Becoming.EvaluativeIndependence.LadderFormation
  | DaoliKernelExport.LadderFormation.actor => .actor
  | DaoliKernelExport.LadderFormation.sustainer => .sustainer
  | DaoliKernelExport.LadderFormation.downstream => .downstream
  | DaoliKernelExport.LadderFormation.bystander => .bystander

def leanToLadder : Becoming.EvaluativeIndependence.LadderFormation → DaoliKernelExport.LadderFormation
  | .actor => DaoliKernelExport.LadderFormation.actor
  | .sustainer => DaoliKernelExport.LadderFormation.sustainer
  | .downstream => DaoliKernelExport.LadderFormation.downstream
  | .bystander => DaoliKernelExport.LadderFormation.bystander

theorem ladder_rt1 (f : DaoliKernelExport.LadderFormation) : leanToLadder (ladderToLean f) = f := by
  cases f <;> rfl

theorem ladder_rt2 (f : Becoming.EvaluativeIndependence.LadderFormation) : ladderToLean (leanToLadder f) = f := by
  cases f <;> rfl

theorem ladderRel_iff (a b : DaoliKernelExport.LadderFormation) :
    DaoliKernelExport.ladderRel a b ↔
      Becoming.EvaluativeIndependence.ladderRel (ladderToLean a) (ladderToLean b) := by
  cases a <;> cases b <;> constructor
  all_goals intro h
  all_goals first
    | exact ⟨rfl, rfl⟩
    | exact DAnd.conj DEq.refl DEq.refl
    | (have ⟨h1, h2⟩ := (dand_iff_and _ _).mp h
       have e1 := (deq_iff_eq _ _).mp h1
       have e2 := (deq_iff_eq _ _).mp h2
       first
       | exact False.elim (DaoliKernelExport.LadderFormation.noConfusion e1)
       | exact False.elim (DaoliKernelExport.LadderFormation.noConfusion e2))
    | (rcases h with ⟨h1, h2⟩
       dsimp [ladderToLean] at h1 h2
       first
       | exact False.elim (Becoming.EvaluativeIndependence.LadderFormation.noConfusion h1)
       | exact False.elim (Becoming.EvaluativeIndependence.LadderFormation.noConfusion h2))

theorem ladderReaches_actor_iff (f : DaoliKernelExport.LadderFormation) :
    DaoliKernelExport.ReachesAlong.{0} DaoliKernelExport.LadderFormation
      DaoliKernelExport.ladderRel DaoliKernelExport.LadderFormation.actor f ↔
    Becoming.EvaluativeIndependence.ReachesAlong
      Becoming.EvaluativeIndependence.ladderRel Becoming.EvaluativeIndependence.LadderFormation.actor (ladderToLean f) := by
  constructor
  · intro h
    refine @DaoliKernelExport.ReachesAlong.rec.{0} DaoliKernelExport.LadderFormation
      DaoliKernelExport.ladderRel DaoliKernelExport.LadderFormation.actor
      (fun y _ => Becoming.EvaluativeIndependence.ReachesAlong
        Becoming.EvaluativeIndependence.ladderRel Becoming.EvaluativeIndependence.LadderFormation.actor (ladderToLean y))
      (Becoming.EvaluativeIndependence.ReachesAlong.refl _)
      (fun _ _ _ hr ih => Becoming.EvaluativeIndependence.ReachesAlong.step ih ((ladderRel_iff _ _).mp hr))
      f h
  · intro h
    have h' : ∀ g, Becoming.EvaluativeIndependence.ReachesAlong
        Becoming.EvaluativeIndependence.ladderRel Becoming.EvaluativeIndependence.LadderFormation.actor g →
        DaoliKernelExport.ReachesAlong.{0} DaoliKernelExport.LadderFormation
          DaoliKernelExport.ladderRel DaoliKernelExport.LadderFormation.actor (leanToLadder g) := by
      intro g hg
      induction hg with
      | refl => exact DaoliKernelExport.ReachesAlong.refl
      | @step y z _ hr ih =>
        have hr' : DaoliKernelExport.ladderRel (leanToLadder y) (leanToLadder z) := by
          refine (ladderRel_iff _ _).mpr ?_
          rw [ladder_rt2, ladder_rt2]
          exact hr
        exact DaoliKernelExport.ReachesAlong.step _ _ ih hr'
    have res := h' (ladderToLean f) h
    rw [ladder_rt1] at res
    exact res

-- ============================================================================
-- 2. Section 1 — Universal Parameter Independence & Countermodels (14/14)
-- ============================================================================

-- 1. independent_of_dynamics
def independent_of_dynamics_wen_stmt : Prop :=
  ∀ (D : Type u) (V : Type v) (law : D → Prop),
    DaoliKernelExport.Independent.{u, v} D V (fun d _ => law d)

def independent_of_dynamics_becoming_stmt : Prop :=
  ∀ (D : Type u) (V : Type v) (law : D → Prop),
    Becoming.EvaluativeIndependence.Independent (fun d (_ : V) => law d)

theorem independent_of_dynamics_wen_witness : independent_of_dynamics_wen_stmt.{u, v} :=
  @DaoliKernelExport.independent_of_dynamics.{u, v}
theorem independent_of_dynamics_becoming_witness : independent_of_dynamics_becoming_stmt.{u, v} :=
  @Becoming.EvaluativeIndependence.independent_of_dynamics.{u, v}
theorem independent_of_dynamics_equiv :
    independent_of_dynamics_wen_stmt.{u, v} ↔ independent_of_dynamics_becoming_stmt.{u, v} :=
  Iff.rfl

-- 2. Independent.admits_rival
def Independent_admits_rival_wen_stmt : Prop :=
  ∀ (D : Type u) (V : Type v) (law : D → V → Prop),
    DaoliKernelExport.Independent.{u, v} D V law →
    ∀ (Target : V → Prop) (d : D) (v : V), law d v →
    ∀ (v0 : V), (Target v0 → DFalse) → DAnd (law d v0) (Target v0 → DFalse)

def Independent_admits_rival_becoming_stmt : Prop :=
  ∀ (D : Type u) (V : Type v) (law : D → V → Prop),
    Becoming.EvaluativeIndependence.Independent law →
    ∀ (Target : V → Prop) (d : D) (v : V), law d v →
    ∀ (v0 : V), ¬ Target v0 → law d v0 ∧ ¬ Target v0

theorem Independent_admits_rival_wen_witness : Independent_admits_rival_wen_stmt.{u, v} :=
  @DaoliKernelExport.Independent.admits_rival.{u, v}
theorem Independent_admits_rival_becoming_witness : Independent_admits_rival_becoming_stmt.{u, v} :=
  fun D V law ind Target d v holds v0 fails =>
    @Becoming.EvaluativeIndependence.Independent.admits_rival.{u, v} D V law ind Target d v holds v0 fails
theorem Independent_admits_rival_equiv :
    Independent_admits_rival_wen_stmt.{u, v} ↔ Independent_admits_rival_becoming_stmt.{u, v} :=
  ⟨fun h D V law ind Target d v holds v0 fails =>
     let ⟨h1, h2⟩ := (dand_iff_and _ _).mp (h D V law ind Target d v holds v0 ((dnot_iff_not _).mpr fails))
     ⟨h1, (dnot_iff_not _).mp h2⟩,
   fun h D V law ind Target d v holds v0 fails =>
     let ⟨h1, h2⟩ := h D V law ind Target d v holds v0 ((dnot_iff_not _).mp fails)
     (dand_iff_and _ _).mpr ⟨h1, (dnot_iff_not _).mpr h2⟩⟩

-- 3. Independent.cannot_entail
def Independent_cannot_entail_wen_stmt : Prop :=
  ∀ (D : Type u) (V : Type v) (law : D → V → Prop),
    DaoliKernelExport.Independent.{u, v} D V law →
    ∀ (Target : V → Prop) (d : D) (v : V), law d v →
    ∀ (v0 : V), (Target v0 → DFalse) → (∀ d' v', law d' v' → Target v') → DFalse

def Independent_cannot_entail_becoming_stmt : Prop :=
  ∀ (D : Type u) (V : Type v) (law : D → V → Prop),
    Becoming.EvaluativeIndependence.Independent law →
    ∀ (Target : V → Prop) (d : D) (v : V), law d v →
    ∀ (v0 : V), ¬ Target v0 → ¬ (∀ d' v', law d' v' → Target v')

theorem Independent_cannot_entail_wen_witness : Independent_cannot_entail_wen_stmt.{u, v} :=
  @DaoliKernelExport.Independent.cannot_entail.{u, v}
theorem Independent_cannot_entail_becoming_witness : Independent_cannot_entail_becoming_stmt.{u, v} :=
  fun D V law ind Target d v holds v0 fails =>
    @Becoming.EvaluativeIndependence.Independent.cannot_entail.{u, v} D V law ind Target d v holds v0 fails
theorem Independent_cannot_entail_equiv :
    Independent_cannot_entail_wen_stmt.{u, v} ↔ Independent_cannot_entail_becoming_stmt.{u, v} :=
  ⟨fun h D V law ind Target d v holds v0 fails =>
     (dnot_iff_not _).mp (h D V law ind Target d v holds v0 ((dnot_iff_not _).mpr fails)),
   fun h D V law ind Target d v holds v0 fails =>
     (dnot_iff_not _).mpr (h D V law ind Target d v holds v0 ((dnot_iff_not _).mp fails))⟩

-- 4. Independent.not_entails
def Independent_not_entails_wen_stmt : Prop :=
  ∀ (D : Type u) (V : Type v) (law : D → V → Prop),
    DaoliKernelExport.Independent.{u, v} D V law →
    ∀ (Target : V → Prop), (∀ d v, law d v → Target v) →
    ∀ (v0 : V), (Target v0 → DFalse) → ∀ (d : D) (v : V), law d v → DFalse

def Independent_not_entails_becoming_stmt : Prop :=
  ∀ (D : Type u) (V : Type v) (law : D → V → Prop),
    Becoming.EvaluativeIndependence.Independent law →
    ∀ (Target : V → Prop), (∀ d v, law d v → Target v) →
    ∀ (v0 : V), ¬ Target v0 → ∀ (d : D) (v : V), ¬ law d v

theorem Independent_not_entails_wen_witness : Independent_not_entails_wen_stmt.{u, v} :=
  @DaoliKernelExport.Independent.not_entails.{u, v}
theorem Independent_not_entails_becoming_witness : Independent_not_entails_becoming_stmt.{u, v} :=
  fun D V law ind Target entails v0 fails d v =>
    @Becoming.EvaluativeIndependence.Independent.not_entails.{u, v} D V law ind Target entails v0 fails d v
theorem Independent_not_entails_equiv :
    Independent_not_entails_wen_stmt.{u, v} ↔ Independent_not_entails_becoming_stmt.{u, v} :=
  ⟨fun h D V law ind Target entails v0 fails d v =>
     (dnot_iff_not _).mp (h D V law ind Target entails v0 ((dnot_iff_not _).mpr fails) d v),
   fun h D V law ind Target entails v0 fails d v =>
     (dnot_iff_not _).mpr (h D V law ind Target entails v0 ((dnot_iff_not _).mp fails) d v)⟩

-- 5. Independent.not_entails_dep
def Independent_not_entails_dep_wen_stmt : Prop :=
  ∀ (D : Type u) (V : Type v) (law : D → V → Prop),
    DaoliKernelExport.Independent.{u, v} D V law →
    ∀ (Target : D → V → Prop), (∀ d v, law d v → Target d v) →
    ∀ (d : D) (v0 : V), (Target d v0 → DFalse) → ∀ (v : V), law d v → DFalse

def Independent_not_entails_dep_becoming_stmt : Prop :=
  ∀ (D : Type u) (V : Type v) (law : D → V → Prop),
    Becoming.EvaluativeIndependence.Independent law →
    ∀ (Target : D → V → Prop), (∀ d v, law d v → Target d v) →
    ∀ (d : D) (v0 : V), ¬ Target d v0 → ∀ (v : V), ¬ law d v

theorem Independent_not_entails_dep_wen_witness : Independent_not_entails_dep_wen_stmt.{u, v} :=
  @DaoliKernelExport.Independent.not_entails_dep.{u, v}
theorem Independent_not_entails_dep_becoming_witness : Independent_not_entails_dep_becoming_stmt.{u, v} :=
  fun D V law ind Target entails d v0 fails v =>
    @Becoming.EvaluativeIndependence.Independent.not_entails_dep.{u, v} D V law ind Target entails d v0 fails v
theorem Independent_not_entails_dep_equiv :
    Independent_not_entails_dep_wen_stmt.{u, v} ↔ Independent_not_entails_dep_becoming_stmt.{u, v} :=
  ⟨fun h D V law ind Target entails d v0 fails v =>
     (dnot_iff_not _).mp (h D V law ind Target entails d v0 ((dnot_iff_not _).mpr fails) v),
   fun h D V law ind Target entails d v0 fails v =>
     (dnot_iff_not _).mpr (h D V law ind Target entails d v0 ((dnot_iff_not _).mp fails) v)⟩

-- 6. Independent.cannot_entail_dep
def Independent_cannot_entail_dep_wen_stmt : Prop :=
  ∀ (D : Type u) (V : Type v) (law : D → V → Prop),
    DaoliKernelExport.Independent.{u, v} D V law →
    ∀ (Target : D → V → Prop) (d : D) (v : V), law d v →
    ∀ (v0 : V), (Target d v0 → DFalse) → (∀ d' v', law d' v' → Target d' v') → DFalse

def Independent_cannot_entail_dep_becoming_stmt : Prop :=
  ∀ (D : Type u) (V : Type v) (law : D → V → Prop),
    Becoming.EvaluativeIndependence.Independent law →
    ∀ (Target : D → V → Prop) (d : D) (v : V), law d v →
    ∀ (v0 : V), ¬ Target d v0 → ¬ (∀ d' v', law d' v' → Target d' v')

theorem Independent_cannot_entail_dep_wen_witness : Independent_cannot_entail_dep_wen_stmt.{u, v} :=
  @DaoliKernelExport.Independent.cannot_entail_dep.{u, v}
theorem Independent_cannot_entail_dep_becoming_witness : Independent_cannot_entail_dep_becoming_stmt.{u, v} :=
  fun D V law ind Target d v holds v0 fails =>
    @Becoming.EvaluativeIndependence.Independent.cannot_entail_dep.{u, v} D V law ind Target d v holds v0 fails
theorem Independent_cannot_entail_dep_equiv :
    Independent_cannot_entail_dep_wen_stmt.{u, v} ↔ Independent_cannot_entail_dep_becoming_stmt.{u, v} :=
  ⟨fun h D V law ind Target d v holds v0 fails =>
     (dnot_iff_not _).mp (h D V law ind Target d v holds v0 ((dnot_iff_not _).mpr fails)),
   fun h D V law ind Target d v holds v0 fails =>
     (dnot_iff_not _).mpr (h D V law ind Target d v holds v0 ((dnot_iff_not _).mp fails))⟩

-- 7. Independent.entails_iff_universal
def Independent_entails_iff_universal_wen_stmt : Prop :=
  ∀ (D : Type u) (V : Type v) (law : D → V → Prop),
    DaoliKernelExport.Independent.{u, v} D V law →
    ∀ (Target : V → Prop) (d : D) (v : V), law d v →
    DAnd ((∀ d' v', law d' v' → Target v') → ∀ v', Target v')
         ((∀ v', Target v') → ∀ d' v', law d' v' → Target v')

def Independent_entails_iff_universal_becoming_stmt : Prop :=
  ∀ (D : Type u) (V : Type v) (law : D → V → Prop),
    Becoming.EvaluativeIndependence.Independent law →
    ∀ (Target : V → Prop) (d : D) (v : V), law d v →
    ((∀ d' v', law d' v' → Target v') ↔ ∀ v', Target v')

theorem Independent_entails_iff_universal_wen_witness : Independent_entails_iff_universal_wen_stmt.{u, v} :=
  @DaoliKernelExport.Independent.entails_iff_universal.{u, v}
theorem Independent_entails_iff_universal_becoming_witness : Independent_entails_iff_universal_becoming_stmt.{u, v} :=
  fun D V law ind Target d v holds =>
    @Becoming.EvaluativeIndependence.Independent.entails_iff_universal.{u, v} D V law ind Target d v holds
theorem Independent_entails_iff_universal_equiv :
    Independent_entails_iff_universal_wen_stmt.{u, v} ↔ Independent_entails_iff_universal_becoming_stmt.{u, v} :=
  ⟨fun h D V law ind Target d v holds => dand_to_iff (h D V law ind Target d v holds),
   fun h D V law ind Target d v holds => iff_to_dand (h D V law ind Target d v holds)⟩

-- 8. Independent.entails_iff_universal_at_dep
def Independent_entails_iff_universal_at_dep_wen_stmt : Prop :=
  ∀ (D : Type u) (V : Type v) (law : D → V → Prop),
    DaoliKernelExport.Independent.{u, v} D V law →
    ∀ (Target : D → V → Prop) (d : D) (v : V), law d v →
    DAnd ((∀ v', law d v' → Target d v') → ∀ v', Target d v')
         ((∀ v', Target d v') → ∀ v', law d v' → Target d v')

def Independent_entails_iff_universal_at_dep_becoming_stmt : Prop :=
  ∀ (D : Type u) (V : Type v) (law : D → V → Prop),
    Becoming.EvaluativeIndependence.Independent law →
    ∀ (Target : D → V → Prop) (d : D) (v : V), law d v →
    ((∀ v', law d v' → Target d v') ↔ ∀ v', Target d v')

theorem Independent_entails_iff_universal_at_dep_wen_witness :
    Independent_entails_iff_universal_at_dep_wen_stmt.{u, v} :=
  @DaoliKernelExport.Independent.entails_iff_universal_at_dep.{u, v}
theorem Independent_entails_iff_universal_at_dep_becoming_witness :
    Independent_entails_iff_universal_at_dep_becoming_stmt.{u, v} :=
  fun D V law ind Target d v holds =>
    @Becoming.EvaluativeIndependence.Independent.entails_iff_universal_at_dep.{u, v} D V law ind Target d v holds
theorem Independent_entails_iff_universal_at_dep_equiv :
    Independent_entails_iff_universal_at_dep_wen_stmt.{u, v} ↔
    Independent_entails_iff_universal_at_dep_becoming_stmt.{u, v} :=
  ⟨fun h D V law ind Target d v holds => dand_to_iff (h D V law ind Target d v holds),
   fun h D V law ind Target d v holds => iff_to_dand (h D V law ind Target d v holds)⟩

-- 9. Independent.implies_target
def Independent_implies_target_wen_stmt : Prop :=
  ∀ (D : Type u) (V : Type v) (help : D → V → Prop),
    DaoliKernelExport.Independent.{u, v} D V help →
    ∀ (Target premise : V → Prop) (d : D),
    (∀ v, premise v → help d v → Target v) →
    ∀ (v0 : V), help d v0 → ∀ (v : V), premise v → Target v

def Independent_implies_target_becoming_stmt : Prop :=
  ∀ (D : Type u) (V : Type v) (help : D → V → Prop),
    Becoming.EvaluativeIndependence.Independent help →
    ∀ (Target premise : V → Prop) (d : D),
    (∀ v, premise v → help d v → Target v) →
    ∀ (v0 : V), help d v0 → ∀ (v : V), premise v → Target v

theorem Independent_implies_target_wen_witness : Independent_implies_target_wen_stmt.{u, v} :=
  @DaoliKernelExport.Independent.implies_target.{u, v}
theorem Independent_implies_target_becoming_witness : Independent_implies_target_becoming_stmt.{u, v} :=
  fun D V help ind Target premise d entails v0 holds v given =>
    @Becoming.EvaluativeIndependence.Independent.implies_target.{u, v} D V help ind Target premise d entails v0 holds v given
theorem Independent_implies_target_equiv :
    Independent_implies_target_wen_stmt.{u, v} ↔ Independent_implies_target_becoming_stmt.{u, v} :=
  Iff.rfl

-- 10. Independent.not_strictly_weaker
def Independent_not_strictly_weaker_wen_stmt : Prop :=
  ∀ (D : Type u) (V : Type v) (help : D → V → Prop),
    DaoliKernelExport.Independent.{u, v} D V help →
    ∀ (Target premise : V → Prop) (d : D),
    (∀ v, premise v → help d v → Target v) →
    ∀ (v0 : V), help d v0 →
    DaoliKernelExport.Exists.{v + 1} V (fun v => DAnd (premise v) (Target v → DFalse)) → DFalse

def Independent_not_strictly_weaker_becoming_stmt : Prop :=
  ∀ (D : Type u) (V : Type v) (help : D → V → Prop),
    Becoming.EvaluativeIndependence.Independent help →
    ∀ (Target premise : V → Prop) (d : D),
    (∀ v, premise v → help d v → Target v) →
    ∀ (v0 : V), help d v0 → ¬ ∃ v, premise v ∧ ¬ Target v

theorem Independent_not_strictly_weaker_wen_witness : Independent_not_strictly_weaker_wen_stmt.{u, v} :=
  @DaoliKernelExport.Independent.not_strictly_weaker.{u, v}
theorem Independent_not_strictly_weaker_becoming_witness : Independent_not_strictly_weaker_becoming_stmt.{u, v} :=
  fun D V help ind Target premise d entails v0 holds =>
    @Becoming.EvaluativeIndependence.Independent.not_strictly_weaker.{u, v} D V help ind Target premise d entails v0 holds
theorem Independent_not_strictly_weaker_equiv :
    Independent_not_strictly_weaker_wen_stmt.{u, v} ↔ Independent_not_strictly_weaker_becoming_stmt.{u, v} := by
  have exIff : ∀ (V : Type v) (Target premise : V → Prop),
      DaoliKernelExport.Exists.{v + 1} V (fun v => DAnd (premise v) (Target v → DFalse)) ↔
      ∃ v, premise v ∧ ¬ Target v := by
    intro V Target premise
    constructor
    · intro hex
      rcases (dexists_iff_exists _).mp hex with ⟨w, hw⟩
      have ⟨hp, hnt⟩ := (dand_iff_and _ _).mp hw
      exact ⟨w, hp, (dnot_iff_not _).mp hnt⟩
    · intro ⟨w, hp, hnt⟩
      exact DaoliKernelExport.Exists.mk w ((dand_iff_and _ _).mpr ⟨hp, (dnot_iff_not _).mpr hnt⟩)
  constructor
  · intro h D V help ind Target premise d entails v0 holds hex
    exact (dnot_iff_not _).mp (h D V help ind Target premise d entails v0 holds)
      ((exIff V Target premise).mpr hex)
  · intro h D V help ind Target premise d entails v0 holds hex
    exact (dnot_iff_not _).mpr (h D V help ind Target premise d entails v0 holds)
      ((exIff V Target premise).mp hex)

-- 11. Independent.iff_of_weaker
def Independent_iff_of_weaker_wen_stmt : Prop :=
  ∀ (D : Type u) (V : Type v) (help : D → V → Prop),
    DaoliKernelExport.Independent.{u, v} D V help →
    ∀ (Target premise : V → Prop) (d : D),
    (∀ v, premise v → help d v → Target v) →
    ∀ (v0 : V), help d v0 → (∀ v, Target v → premise v) →
    ∀ (v : V), DAnd (premise v → Target v) (Target v → premise v)

def Independent_iff_of_weaker_becoming_stmt : Prop :=
  ∀ (D : Type u) (V : Type v) (help : D → V → Prop),
    Becoming.EvaluativeIndependence.Independent help →
    ∀ (Target premise : V → Prop) (d : D),
    (∀ v, premise v → help d v → Target v) →
    ∀ (v0 : V), help d v0 → (∀ v, Target v → premise v) →
    ∀ (v : V), premise v ↔ Target v

theorem Independent_iff_of_weaker_wen_witness : Independent_iff_of_weaker_wen_stmt.{u, v} :=
  @DaoliKernelExport.Independent.iff_of_weaker.{u, v}
theorem Independent_iff_of_weaker_becoming_witness : Independent_iff_of_weaker_becoming_stmt.{u, v} :=
  fun D V help ind Target premise d entails v0 holds weaker v =>
    @Becoming.EvaluativeIndependence.Independent.iff_of_weaker.{u, v} D V help ind Target premise d entails v0 holds weaker v
theorem Independent_iff_of_weaker_equiv :
    Independent_iff_of_weaker_wen_stmt.{u, v} ↔ Independent_iff_of_weaker_becoming_stmt.{u, v} :=
  ⟨fun h D V help ind Target premise d entails v0 holds weaker v =>
     dand_to_iff (h D V help ind Target premise d entails v0 holds weaker v),
   fun h D V help ind Target premise d entails v0 holds weaker v =>
     iff_to_dand (h D V help ind Target premise d entails v0 holds weaker v)⟩

-- 12. independent_necessary_countermodel
def independent_necessary_countermodel_wen_stmt : Prop :=
  DAnd (DEq.{1} DBool DBool.btrue DBool.btrue)
       (DAnd (DEq.{1} DBool DBool.bfalse DBool.btrue → DFalse)
             (∀ (_ : DUnit) (v : DBool), DEq.{1} DBool v DBool.btrue → DEq.{1} DBool v DBool.btrue))

def independent_necessary_countermodel_becoming_stmt : Prop :=
  let law : Unit → Bool → Prop := fun () v => v = true
  let Target : Bool → Prop := fun v => v = true
  law () true ∧ ¬ Target false ∧ (∀ d v, law d v → Target v)

theorem independent_necessary_countermodel_wen_witness :
    independent_necessary_countermodel_wen_stmt :=
  DaoliKernelExport.independent_necessary_countermodel
theorem independent_necessary_countermodel_becoming_witness :
    independent_necessary_countermodel_becoming_stmt :=
  Becoming.EvaluativeIndependence.independent_necessary_countermodel
theorem independent_necessary_countermodel_equiv :
    independent_necessary_countermodel_wen_stmt ↔ independent_necessary_countermodel_becoming_stmt := by
  constructor
  · intro h
    have ⟨h1, h23⟩ := (dand_iff_and _ _).mp h
    have ⟨h2, h3⟩ := (dand_iff_and _ _).mp h23
    refine ⟨congrArg boolOfDb ((deq_iff_eq _ _).mp h1),
            fun hEq => (dnot_iff_not _).mp h2 ((deq_iff_eq _ _).mpr (congrArg dbOfBool hEq)),
            fun () v hv => ?_⟩
    have hv' := (deq_iff_eq _ _).mp (h3 DUnit.unit (dbOfBool v) ((deq_iff_eq _ _).mpr (congrArg dbOfBool hv)))
    have hv'' := congrArg boolOfDb hv'
    rw [boolOfDb_dbOfBool] at hv''
    exact hv''
  · intro ⟨h1, h2, h3⟩
    refine (dand_iff_and _ _).mpr ⟨(deq_iff_eq _ _).mpr (congrArg dbOfBool h1),
      (dand_iff_and _ _).mpr ⟨(dnot_iff_not _).mpr fun hEq => h2 (congrArg boolOfDb ((deq_iff_eq _ _).mp hEq)),
        fun _ v hv => ?_⟩⟩
    have hv' := congrArg dbOfBool (h3 () (boolOfDb v) (congrArg boolOfDb ((deq_iff_eq _ _).mp hv)))
    rw [dbOfBool_boolOfDb] at hv'
    exact (deq_iff_eq _ _).mpr hv'

-- 13. counterparameter_necessary_countermodel
def counterparameter_necessary_countermodel_wen_stmt : Prop :=
  DAnd (DaoliKernelExport.Independent.{0, 0} DUnit DUnit (fun _ _ => DTrue))
       (DAnd DTrue (∀ (_ : DUnit) (_ : DUnit), DTrue → DTrue))

def counterparameter_necessary_countermodel_becoming_stmt : Prop :=
  let law : Unit → Unit → Prop := fun () () => True
  let Target : Unit → Prop := fun () => True
  Becoming.EvaluativeIndependence.Independent law ∧ law () () ∧ (∀ d v, law d v → Target v)

theorem counterparameter_necessary_countermodel_wen_witness :
    counterparameter_necessary_countermodel_wen_stmt :=
  DaoliKernelExport.counterparameter_necessary_countermodel
theorem counterparameter_necessary_countermodel_becoming_witness :
    counterparameter_necessary_countermodel_becoming_stmt :=
  Becoming.EvaluativeIndependence.counterparameter_necessary_countermodel
theorem counterparameter_necessary_countermodel_equiv :
    counterparameter_necessary_countermodel_wen_stmt ↔ counterparameter_necessary_countermodel_becoming_stmt := by
  constructor
  · intro h
    have ⟨h1, h23⟩ := (dand_iff_and _ _).mp h
    have ⟨h2, h3⟩ := (dand_iff_and _ _).mp h23
    exact ⟨fun () () () ht => ht, (dtrue_iff_true).mp h2,
           fun () () ht => (dtrue_iff_true).mp (h3 DUnit.unit DUnit.unit ((dtrue_iff_true).mpr ht))⟩
  · intro ⟨h1, h2, h3⟩
    exact (dand_iff_and _ _).mpr
      ⟨fun _ _ _ ht => (dtrue_iff_true).mpr (h1 () () () ((dtrue_iff_true).mp ht)),
       (dand_iff_and _ _).mpr ⟨(dtrue_iff_true).mpr h2,
         fun _ _ ht => (dtrue_iff_true).mpr (h3 () () ((dtrue_iff_true).mp ht))⟩⟩

-- 14. witness_necessary_countermodel
def witness_necessary_countermodel_wen_stmt : Prop :=
  DAnd (DaoliKernelExport.Independent.{0, 0} DUnit DBool (fun _ _ => DFalse))
       (DAnd (∀ (_ : DUnit) (v : DBool), DFalse → DEq.{1} DBool v DBool.btrue)
             ((∀ v : DBool, DEq.{1} DBool v DBool.btrue) → DFalse))

def witness_necessary_countermodel_becoming_stmt : Prop :=
  let law : Unit → Bool → Prop := fun () _ => False
  let Target : Bool → Prop := fun v => v = true
  Becoming.EvaluativeIndependence.Independent law ∧
    (∀ d' v', law d' v' → Target v') ∧ ¬ (∀ v', Target v')

theorem witness_necessary_countermodel_wen_witness :
    witness_necessary_countermodel_wen_stmt :=
  DaoliKernelExport.witness_necessary_countermodel
theorem witness_necessary_countermodel_becoming_witness :
    witness_necessary_countermodel_becoming_stmt :=
  Becoming.EvaluativeIndependence.witness_necessary_countermodel
theorem witness_necessary_countermodel_equiv :
    witness_necessary_countermodel_wen_stmt ↔ witness_necessary_countermodel_becoming_stmt := by
  constructor
  · intro h
    have ⟨h1, h23⟩ := (dand_iff_and _ _).mp h
    have ⟨h2, h3⟩ := (dand_iff_and _ _).mp h23
    refine ⟨fun () _ _ hf => hf,
            fun () _ hf => False.elim hf,
            fun hall => (dnot_iff_not _).mp h3 (fun v => (deq_iff_eq _ _).mpr (by
              calc v = dbOfBool (boolOfDb v) := (dbOfBool_boolOfDb _).symm
                   _ = dbOfBool true := congrArg dbOfBool (hall (boolOfDb v))))⟩
  · intro ⟨h1, h2, h3⟩
    refine (dand_iff_and _ _).mpr
      ⟨fun _ _ _ hf => False.elim (h1 () false true (DFalse.rec (fun _ => False) hf)),
       (dand_iff_and _ _).mpr
         ⟨fun _ v hf => DFalse.rec (fun _ => DEq.{1} DBool v DBool.btrue) hf,
          (dnot_iff_not _).mpr fun hall => h3 fun v => by
            have hEq := congrArg boolOfDb ((deq_iff_eq _ _).mp (hall (dbOfBool v)))
            rw [boolOfDb_dbOfBool] at hEq
            exact hEq⟩⟩

-- ============================================================================
-- 3. Rival Predicate Characterization (5/5)
-- ============================================================================

-- 15. rivalPredicate_iff_lacks
def rivalPredicate_iff_lacks_wen_stmt : Prop :=
  ∀ (I : Type u) (P : I → Prop),
    DAnd (DaoliKernelExport.RivalPredicate.{u} I P →
            DaoliKernelExport.Exists.{u + 1} I (fun i => P i → DFalse))
         (DaoliKernelExport.Exists.{u + 1} I (fun i => P i → DFalse) →
            DaoliKernelExport.RivalPredicate.{u} I P)

def rivalPredicate_iff_lacks_becoming_stmt : Prop :=
  ∀ (I : Type u) (P : I → Prop),
    Becoming.EvaluativeIndependence.RivalPredicate P ↔ ∃ i, ¬ P i

theorem rivalPredicate_iff_lacks_wen_witness : rivalPredicate_iff_lacks_wen_stmt.{u} :=
  @DaoliKernelExport.rivalPredicate_iff_lacks.{u}
theorem rivalPredicate_iff_lacks_becoming_witness : rivalPredicate_iff_lacks_becoming_stmt.{u} :=
  fun _ _ => @Becoming.EvaluativeIndependence.rivalPredicate_iff_lacks.{u} _ _
theorem rivalPredicate_iff_lacks_equiv :
    rivalPredicate_iff_lacks_wen_stmt.{u} ↔ rivalPredicate_iff_lacks_becoming_stmt.{u} := by
  have rpIff : ∀ (I : Type u) (P : I → Prop),
      DaoliKernelExport.RivalPredicate.{u} I P ↔ Becoming.EvaluativeIndependence.RivalPredicate P := by
    intro I P
    constructor
    · intro h
      refine @DaoliKernelExport.Exists.rec.{u + 1} (I → Prop) _
        (fun _ => Becoming.EvaluativeIndependence.RivalPredicate P) ?_ h
      intro R hR
      have ⟨hEq, hEx⟩ := (dand_iff_and _ _).mp hR
      rcases (dexists_iff_exists _).mp hEx with ⟨i, hni⟩
      exact ⟨R, fun j => dand_to_iff (hEq j), i, (dnot_iff_not _).mp hni⟩
    · intro ⟨R, hEq, i, hni⟩
      exact DaoliKernelExport.Exists.mk R
        ((dand_iff_and _ _).mpr ⟨fun j => iff_to_dand (hEq j),
          DaoliKernelExport.Exists.mk i ((dnot_iff_not _).mpr hni)⟩)
  have exLacksIff : ∀ (I : Type u) (P : I → Prop),
      DaoliKernelExport.Exists.{u + 1} I (fun i => P i → DFalse) ↔ ∃ i, ¬ P i := by
    intro I P
    constructor
    · intro h
      rcases (dexists_iff_exists _).mp h with ⟨i, hi⟩
      exact ⟨i, (dnot_iff_not _).mp hi⟩
    · intro ⟨i, hi⟩
      exact DaoliKernelExport.Exists.mk i ((dnot_iff_not _).mpr hi)
  constructor
  · intro h I P
    have ⟨h1, h2⟩ := (dand_iff_and _ _).mp (h I P)
    exact ⟨fun hr => (exLacksIff I P).mp (h1 ((rpIff I P).mpr hr)),
           fun hex => (rpIff I P).mp (h2 ((exLacksIff I P).mpr hex))⟩
  · intro h I P
    have ⟨h1, h2⟩ := h I P
    exact (dand_iff_and _ _).mpr
      ⟨fun hr => (exLacksIff I P).mpr (h1 ((rpIff I P).mp hr)),
       fun hex => (rpIff I P).mpr (h2 ((exLacksIff I P).mp hex))⟩

-- 16. not_rivalPredicate_iff
def not_rivalPredicate_iff_wen_stmt : Prop :=
  ∀ (I : Type u) (P : I → Prop),
    DAnd ((DaoliKernelExport.RivalPredicate.{u} I P → DFalse) → ∀ i, (P i → DFalse) → DFalse)
         ((∀ i, (P i → DFalse) → DFalse) → DaoliKernelExport.RivalPredicate.{u} I P → DFalse)

def not_rivalPredicate_iff_becoming_stmt : Prop :=
  ∀ (I : Type u) (P : I → Prop),
    ¬ Becoming.EvaluativeIndependence.RivalPredicate P ↔ ∀ i, ¬ ¬ P i

theorem not_rivalPredicate_iff_wen_witness : not_rivalPredicate_iff_wen_stmt.{u} :=
  @DaoliKernelExport.not_rivalPredicate_iff.{u}
theorem not_rivalPredicate_iff_becoming_witness : not_rivalPredicate_iff_becoming_stmt.{u} :=
  fun _ _ => @Becoming.EvaluativeIndependence.not_rivalPredicate_iff.{u} _ _
theorem not_rivalPredicate_iff_equiv :
    not_rivalPredicate_iff_wen_stmt.{u} ↔ not_rivalPredicate_iff_becoming_stmt.{u} := by
  have rpIff : ∀ (I : Type u) (P : I → Prop),
      DaoliKernelExport.RivalPredicate.{u} I P ↔ Becoming.EvaluativeIndependence.RivalPredicate P := by
    intro I P
    constructor
    · intro h
      refine @DaoliKernelExport.Exists.rec.{u + 1} (I → Prop) _
        (fun _ => Becoming.EvaluativeIndependence.RivalPredicate P) ?_ h
      intro R hR
      have ⟨hEq, hEx⟩ := (dand_iff_and _ _).mp hR
      rcases (dexists_iff_exists _).mp hEx with ⟨i, hni⟩
      exact ⟨R, fun j => dand_to_iff (hEq j), i, (dnot_iff_not _).mp hni⟩
    · intro ⟨R, hEq, i, hni⟩
      exact DaoliKernelExport.Exists.mk R
        ((dand_iff_and _ _).mpr ⟨fun j => iff_to_dand (hEq j),
          DaoliKernelExport.Exists.mk i ((dnot_iff_not _).mpr hni)⟩)
  have dnnIff : ∀ A : Prop, ((A → DFalse) → DFalse) ↔ ¬ ¬ A :=
    fun A => ⟨fun h nna => DFalse.rec (fun _ => False) (h fun a => False.elim (nna a)),
              fun h fna => False.elim (h fun a => DFalse.rec (fun _ => False) (fna a))⟩
  constructor
  · intro h I P
    have ⟨h1, h2⟩ := (dand_iff_and _ _).mp (h I P)
    exact ⟨fun hnr i => (dnnIff (P i)).mp (h1 (fun hr => (dnot_iff_not _).mpr hnr ((rpIff I P).mp hr)) i),
           fun hnn hr => (dnot_iff_not _).mp (h2 (fun i => (dnnIff (P i)).mpr (hnn i))) ((rpIff I P).mpr hr)⟩
  · intro h I P
    have ⟨h1, h2⟩ := h I P
    exact (dand_iff_and _ _).mpr
      ⟨fun hnr i => (dnnIff (P i)).mpr (h1 (fun hr => (dnot_iff_not _).mp hnr ((rpIff I P).mpr hr)) i),
       fun hnn hr => (dnot_iff_not _).mpr (h2 (fun i => (dnnIff (P i)).mp (hnn i))) ((rpIff I P).mp hr)⟩

-- 17. excludes_rivals_universal_iff
def excludes_rivals_universal_iff_wen_stmt : Prop :=
  ∀ (I : Type u) (Q : (I → Prop) → Prop),
    DAnd ((∀ P, Q P → DaoliKernelExport.RivalPredicate.{u} I P → DFalse) →
            ∀ P, Q P → ∀ i, (P i → DFalse) → DFalse)
         ((∀ P, Q P → ∀ i, (P i → DFalse) → DFalse) →
            ∀ P, Q P → DaoliKernelExport.RivalPredicate.{u} I P → DFalse)

def excludes_rivals_universal_iff_becoming_stmt : Prop :=
  ∀ (I : Type u) (Q : (I → Prop) → Prop),
    (∀ P, Q P → ¬ Becoming.EvaluativeIndependence.RivalPredicate P) ↔ ∀ P, Q P → ∀ i, ¬ ¬ P i

theorem excludes_rivals_universal_iff_wen_witness : excludes_rivals_universal_iff_wen_stmt.{u} :=
  @DaoliKernelExport.excludes_rivals_universal_iff.{u}
theorem excludes_rivals_universal_iff_becoming_witness : excludes_rivals_universal_iff_becoming_stmt.{u} :=
  @Becoming.EvaluativeIndependence.excludes_rivals_universal_iff.{u}
theorem excludes_rivals_universal_iff_equiv :
    excludes_rivals_universal_iff_wen_stmt.{u} ↔ excludes_rivals_universal_iff_becoming_stmt.{u} := by
  have rpIff : ∀ (I : Type u) (P : I → Prop),
      DaoliKernelExport.RivalPredicate.{u} I P ↔ Becoming.EvaluativeIndependence.RivalPredicate P := by
    intro I P
    constructor
    · intro h
      refine @DaoliKernelExport.Exists.rec.{u + 1} (I → Prop) _
        (fun _ => Becoming.EvaluativeIndependence.RivalPredicate P) ?_ h
      intro R hR
      have ⟨hEq, hEx⟩ := (dand_iff_and _ _).mp hR
      rcases (dexists_iff_exists _).mp hEx with ⟨i, hni⟩
      exact ⟨R, fun j => dand_to_iff (hEq j), i, (dnot_iff_not _).mp hni⟩
    · intro ⟨R, hEq, i, hni⟩
      exact DaoliKernelExport.Exists.mk R
        ((dand_iff_and _ _).mpr ⟨fun j => iff_to_dand (hEq j),
          DaoliKernelExport.Exists.mk i ((dnot_iff_not _).mpr hni)⟩)
  have dnnIff : ∀ A : Prop, ((A → DFalse) → DFalse) ↔ ¬ ¬ A :=
    fun A => ⟨fun h nna => DFalse.rec (fun _ => False) (h fun a => False.elim (nna a)),
              fun h fna => False.elim (h fun a => DFalse.rec (fun _ => False) (fna a))⟩
  constructor
  · intro h I Q
    have ⟨h1, h2⟩ := (dand_iff_and _ _).mp (h I Q)
    exact ⟨fun ha P hQ i => (dnnIff (P i)).mp
             (h1 (fun P' hQ' hr => (dnot_iff_not _).mpr (ha P' hQ') ((rpIff I P').mp hr)) P hQ i),
           fun hb P hQ hr => (dnot_iff_not _).mp
             (h2 (fun P' hQ' i => (dnnIff (P' i)).mpr (hb P' hQ' i)) P hQ) ((rpIff I P).mpr hr)⟩
  · intro h I Q
    have ⟨h1, h2⟩ := h I Q
    exact (dand_iff_and _ _).mpr
      ⟨fun ha P hQ i => (dnnIff (P i)).mpr
         (h1 (fun P' hQ' hr => (dnot_iff_not _).mp (ha P' hQ') ((rpIff I P').mpr hr)) P hQ i),
       fun hb P hQ hr => (dnot_iff_not _).mpr
         (h2 (fun P' hQ' i => (dnnIff (P' i)).mp (hb P' hQ' i)) P hQ) ((rpIff I P).mp hr)⟩

-- 18. all_iff_not_rivalPredicate_of_decidable
def all_iff_not_rivalPredicate_of_decidable_wen_stmt : Prop :=
  ∀ (I : Type u) (P : I → Prop),
    (∀ i, DOr (P i) (P i → DFalse)) →
    DAnd ((∀ i, P i) → DaoliKernelExport.RivalPredicate.{u} I P → DFalse)
         ((DaoliKernelExport.RivalPredicate.{u} I P → DFalse) → ∀ i, P i)

def all_iff_not_rivalPredicate_of_decidable_becoming_stmt : Prop :=
  ∀ (I : Type u) (P : I → Prop),
    (∀ i, P i ∨ ¬ P i) →
    ((∀ i, P i) ↔ ¬ Becoming.EvaluativeIndependence.RivalPredicate P)

theorem all_iff_not_rivalPredicate_of_decidable_wen_witness :
    all_iff_not_rivalPredicate_of_decidable_wen_stmt.{u} :=
  @DaoliKernelExport.all_iff_not_rivalPredicate_of_decidable.{u}
theorem all_iff_not_rivalPredicate_of_decidable_becoming_witness :
    all_iff_not_rivalPredicate_of_decidable_becoming_stmt.{u} :=
  fun _ _ dec => @Becoming.EvaluativeIndependence.all_iff_not_rivalPredicate_of_decidable.{u} _ _ dec
theorem all_iff_not_rivalPredicate_of_decidable_equiv :
    all_iff_not_rivalPredicate_of_decidable_wen_stmt.{u} ↔
    all_iff_not_rivalPredicate_of_decidable_becoming_stmt.{u} := by
  have rpIff : ∀ (I : Type u) (P : I → Prop),
      DaoliKernelExport.RivalPredicate.{u} I P ↔ Becoming.EvaluativeIndependence.RivalPredicate P := by
    intro I P
    constructor
    · intro h
      refine @DaoliKernelExport.Exists.rec.{u + 1} (I → Prop) _
        (fun _ => Becoming.EvaluativeIndependence.RivalPredicate P) ?_ h
      intro R hR
      have ⟨hEq, hEx⟩ := (dand_iff_and _ _).mp hR
      rcases (dexists_iff_exists _).mp hEx with ⟨i, hni⟩
      exact ⟨R, fun j => dand_to_iff (hEq j), i, (dnot_iff_not _).mp hni⟩
    · intro ⟨R, hEq, i, hni⟩
      exact DaoliKernelExport.Exists.mk R
        ((dand_iff_and _ _).mpr ⟨fun j => iff_to_dand (hEq j),
          DaoliKernelExport.Exists.mk i ((dnot_iff_not _).mpr hni)⟩)
  constructor
  · intro h I P dec
    have dec' : ∀ i, DOr (P i) (P i → DFalse) := fun i =>
      match dec i with
      | Or.inl hp => DOr.inl hp
      | Or.inr hnp => DOr.inr ((dnot_iff_not _).mpr hnp)
    have ⟨h1, h2⟩ := (dand_iff_and _ _).mp (h I P dec')
    exact ⟨fun ha hr => (dnot_iff_not _).mp (h1 ha) ((rpIff I P).mpr hr),
           fun hnr => h2 fun hr => (dnot_iff_not _).mpr hnr ((rpIff I P).mp hr)⟩
  · intro h I P dec
    have dec' : ∀ i, P i ∨ ¬ P i := fun i =>
      @DOr.rec (P i) (P i → DFalse) (fun _ => P i ∨ ¬ P i)
        Or.inl (fun hnp => Or.inr ((dnot_iff_not _).mp hnp)) (dec i)
    have ⟨h1, h2⟩ := h I P dec'
    exact (dand_iff_and _ _).mpr
      ⟨fun ha hr => (dnot_iff_not _).mpr (h1 ha) ((rpIff I P).mp hr),
       fun hnr => h2 fun hr => (dnot_iff_not _).mp hnr ((rpIff I P).mpr hr)⟩

-- 19. not_rivalPredicate_implies_all_iff_dne
def not_rivalPredicate_implies_all_iff_dne_wen_stmt : Prop :=
  ∀ (I : Type u), I →
    DAnd ((∀ P : I → Prop, (DaoliKernelExport.RivalPredicate.{u} I P → DFalse) → ∀ i, P i) →
            ∀ q : Prop, ((q → DFalse) → DFalse) → q)
         ((∀ q : Prop, ((q → DFalse) → DFalse) → q) →
            ∀ P : I → Prop, (DaoliKernelExport.RivalPredicate.{u} I P → DFalse) → ∀ i, P i)

def not_rivalPredicate_implies_all_iff_dne_becoming_stmt : Prop :=
  ∀ (I : Type u), I →
    ((∀ P : I → Prop, ¬ Becoming.EvaluativeIndependence.RivalPredicate P → ∀ i, P i) ↔
     ∀ q : Prop, ¬ ¬ q → q)

theorem not_rivalPredicate_implies_all_iff_dne_wen_witness :
    not_rivalPredicate_implies_all_iff_dne_wen_stmt.{u} :=
  @DaoliKernelExport.not_rivalPredicate_implies_all_iff_dne.{u}
theorem not_rivalPredicate_implies_all_iff_dne_becoming_witness :
    not_rivalPredicate_implies_all_iff_dne_becoming_stmt.{u} :=
  @Becoming.EvaluativeIndependence.not_rivalPredicate_implies_all_iff_dne.{u}
theorem not_rivalPredicate_implies_all_iff_dne_equiv :
    not_rivalPredicate_implies_all_iff_dne_wen_stmt.{u} ↔
    not_rivalPredicate_implies_all_iff_dne_becoming_stmt.{u} := by
  have rpIff : ∀ (I : Type u) (P : I → Prop),
      DaoliKernelExport.RivalPredicate.{u} I P ↔ Becoming.EvaluativeIndependence.RivalPredicate P := by
    intro I P
    constructor
    · intro h
      refine @DaoliKernelExport.Exists.rec.{u + 1} (I → Prop) _
        (fun _ => Becoming.EvaluativeIndependence.RivalPredicate P) ?_ h
      intro R hR
      have ⟨hEq, hEx⟩ := (dand_iff_and _ _).mp hR
      rcases (dexists_iff_exists _).mp hEx with ⟨i, hni⟩
      exact ⟨R, fun j => dand_to_iff (hEq j), i, (dnot_iff_not _).mp hni⟩
    · intro ⟨R, hEq, i, hni⟩
      exact DaoliKernelExport.Exists.mk R
        ((dand_iff_and _ _).mpr ⟨fun j => iff_to_dand (hEq j),
          DaoliKernelExport.Exists.mk i ((dnot_iff_not _).mpr hni)⟩)
  have dnnIff : ∀ A : Prop, ((A → DFalse) → DFalse) ↔ ¬ ¬ A :=
    fun A => ⟨fun h nna => DFalse.rec (fun _ => False) (h fun a => False.elim (nna a)),
              fun h fna => False.elim (h fun a => DFalse.rec (fun _ => False) (fna a))⟩
  constructor
  · intro h I i0
    have ⟨h1, h2⟩ := (dand_iff_and _ _).mp (h I i0)
    exact ⟨fun closes q nnq => h1 (fun P hnr => closes P (fun hr => (dnot_iff_not _).mp hnr ((rpIff I P).mpr hr)))
             q ((dnnIff q).mpr nnq),
           fun dne P hnr => h2 (fun q nnq => dne q ((dnnIff q).mp nnq)) P
             ((dnot_iff_not _).mpr fun hr => hnr ((rpIff I P).mp hr))⟩
  · intro h I i0
    have ⟨h1, h2⟩ := h I i0
    exact (dand_iff_and _ _).mpr
      ⟨fun closes q nnq => h1 (fun P hnr => closes P (fun hr => (dnot_iff_not _).mpr hnr ((rpIff I P).mp hr)))
         q ((dnnIff q).mp nnq),
       fun dne P hnr => h2 (fun q nnq => dne q ((dnnIff q).mpr nnq)) P
         (fun hr' => (dnot_iff_not _).mp hnr ((rpIff I P).mpr hr'))⟩

-- ============================================================================
-- 4. Section 2C — Specker Contextual Triangle (6/6)
-- ============================================================================

-- 20. triangle_each_context_has_local_section
def triangle_each_context_has_local_section_wen_stmt : Prop :=
  ∀ c : DaoliKernelExport.TriangleContext,
    DaoliKernelExport.Exists.{1} (DaoliKernelExport.TriVar → DBool)
      (fun assign => DaoliKernelExport.LocalContextValid c assign)

def triangle_each_context_has_local_section_becoming_stmt : Prop :=
  ∀ c : Becoming.EvaluativeIndependence.TriangleContext,
    ∃ assign : Becoming.EvaluativeIndependence.TriVar → Bool,
      Becoming.EvaluativeIndependence.LocalContextValid c assign

theorem triangle_each_context_has_local_section_wen_witness :
    triangle_each_context_has_local_section_wen_stmt :=
  DaoliKernelExport.triangle_each_context_has_local_section
theorem triangle_each_context_has_local_section_becoming_witness :
    triangle_each_context_has_local_section_becoming_stmt :=
  Becoming.EvaluativeIndependence.triangle_each_context_has_local_section
theorem triangle_each_context_has_local_section_equiv :
    triangle_each_context_has_local_section_wen_stmt ↔
    triangle_each_context_has_local_section_becoming_stmt := by
  constructor
  · intro h c
    rcases (dexists_iff_exists _).mp (h (leanToCtx c)) with ⟨assign, ha⟩
    have hv := (localValid_assignToLean (leanToCtx c) assign).mp ha
    rw [ctx_rt2] at hv
    exact ⟨assignToLean assign, hv⟩
  · intro h c
    rcases h (ctxToLean c) with ⟨assign, ha⟩
    have hv := (localValid_assignToWen (ctxToLean c) assign).mp ha
    rw [ctx_rt1] at hv
    exact DaoliKernelExport.Exists.mk (assignToWen assign) hv

-- 21. triangle_any_two_contexts_have_common_section
def triangle_any_two_contexts_have_common_section_wen_stmt : Prop :=
  ∀ c1 c2 : DaoliKernelExport.TriangleContext,
    DaoliKernelExport.Exists.{1} (DaoliKernelExport.TriVar → DBool)
      (fun assign => DAnd (DaoliKernelExport.LocalContextValid c1 assign)
                          (DaoliKernelExport.LocalContextValid c2 assign))

def triangle_any_two_contexts_have_common_section_becoming_stmt : Prop :=
  ∀ c1 c2 : Becoming.EvaluativeIndependence.TriangleContext,
    ∃ assign : Becoming.EvaluativeIndependence.TriVar → Bool,
      Becoming.EvaluativeIndependence.LocalContextValid c1 assign ∧
      Becoming.EvaluativeIndependence.LocalContextValid c2 assign

theorem triangle_any_two_contexts_have_common_section_wen_witness :
    triangle_any_two_contexts_have_common_section_wen_stmt :=
  DaoliKernelExport.triangle_any_two_contexts_have_common_section
theorem triangle_any_two_contexts_have_common_section_becoming_witness :
    triangle_any_two_contexts_have_common_section_becoming_stmt :=
  Becoming.EvaluativeIndependence.triangle_any_two_contexts_have_common_section
theorem triangle_any_two_contexts_have_common_section_equiv :
    triangle_any_two_contexts_have_common_section_wen_stmt ↔
    triangle_any_two_contexts_have_common_section_becoming_stmt := by
  constructor
  · intro h c1 c2
    rcases (dexists_iff_exists _).mp (h (leanToCtx c1) (leanToCtx c2)) with ⟨assign, ha⟩
    have ⟨h1, h2⟩ := (dand_iff_and _ _).mp ha
    have h1' := (localValid_assignToLean (leanToCtx c1) assign).mp h1
    have h2' := (localValid_assignToLean (leanToCtx c2) assign).mp h2
    rw [ctx_rt2] at h1' h2'
    exact ⟨assignToLean assign, h1', h2'⟩
  · intro h c1 c2
    rcases h (ctxToLean c1) (ctxToLean c2) with ⟨assign, h1, h2⟩
    have h1' := (localValid_assignToWen (ctxToLean c1) assign).mp h1
    have h2' := (localValid_assignToWen (ctxToLean c2) assign).mp h2
    rw [ctx_rt1] at h1' h2'
    exact DaoliKernelExport.Exists.mk (assignToWen assign) ((dand_iff_and _ _).mpr ⟨h1', h2'⟩)

-- 22. triangle_no_global_section
def triangle_no_global_section_wen_stmt : Prop :=
  DaoliKernelExport.Exists.{1} (DaoliKernelExport.TriVar → DBool)
    DaoliKernelExport.GlobalSection → DFalse

def triangle_no_global_section_becoming_stmt : Prop :=
  ¬ ∃ g : Becoming.EvaluativeIndependence.TriVar → Bool,
    Becoming.EvaluativeIndependence.GlobalSection g

theorem triangle_no_global_section_wen_witness :
    triangle_no_global_section_wen_stmt :=
  DaoliKernelExport.triangle_no_global_section
theorem triangle_no_global_section_becoming_witness :
    triangle_no_global_section_becoming_stmt :=
  Becoming.EvaluativeIndependence.triangle_no_global_section
theorem triangle_no_global_section_equiv :
    triangle_no_global_section_wen_stmt ↔ triangle_no_global_section_becoming_stmt := by
  constructor
  · intro h ⟨g, hg⟩
    refine DFalse.rec (fun _ => False) (h (DaoliKernelExport.Exists.mk (assignToWen g) fun c => ?_))
    have hc := (localValid_assignToWen (ctxToLean c) g).mp (hg (ctxToLean c))
    rw [ctx_rt1] at hc
    exact hc
  · intro h hex
    rcases (dexists_iff_exists _).mp hex with ⟨g, hg⟩
    refine False.elim (h ⟨assignToLean g, fun c => ?_⟩)
    have hc := (localValid_assignToLean (leanToCtx c) g).mp (hg (leanToCtx c))
    rw [ctx_rt2] at hc
    exact hc

-- 23. triangle_no_global_classical_assignment
def triangle_no_global_classical_assignment_wen_stmt : Prop :=
  DaoliKernelExport.Exists.{1} (DaoliKernelExport.TriVar → DBool)
    (fun g =>
      DAnd (DEq.{1} DBool (g DaoliKernelExport.TriVar.v0) (g DaoliKernelExport.TriVar.v1) → DFalse)
           (DAnd (DEq.{1} DBool (g DaoliKernelExport.TriVar.v1) (g DaoliKernelExport.TriVar.v2) → DFalse)
                 (DEq.{1} DBool (g DaoliKernelExport.TriVar.v2) (g DaoliKernelExport.TriVar.v0) → DFalse))) → DFalse

def triangle_no_global_classical_assignment_becoming_stmt : Prop :=
  ¬ ∃ g : Becoming.EvaluativeIndependence.TriVar → Bool,
    g .v0 ≠ g .v1 ∧ g .v1 ≠ g .v2 ∧ g .v2 ≠ g .v0

theorem triangle_no_global_classical_assignment_wen_witness :
    triangle_no_global_classical_assignment_wen_stmt :=
  DaoliKernelExport.triangle_no_global_classical_assignment
theorem triangle_no_global_classical_assignment_becoming_witness :
    triangle_no_global_classical_assignment_becoming_stmt :=
  Becoming.EvaluativeIndependence.triangle_no_global_classical_assignment
theorem triangle_no_global_classical_assignment_equiv :
    triangle_no_global_classical_assignment_wen_stmt ↔
    triangle_no_global_classical_assignment_becoming_stmt := by
  constructor
  · intro h ⟨g, h01, h12, h20⟩
    have hc01 := (localValid_assignToWen .c01 g).mp h01
    have hc12 := (localValid_assignToWen .c12 g).mp h12
    have hc20 := (localValid_assignToWen .c20 g).mp h20
    exact DFalse.rec (fun _ => False) (h (DaoliKernelExport.Exists.mk (assignToWen g)
      ((dand_iff_and _ _).mpr ⟨hc01, (dand_iff_and _ _).mpr ⟨hc12, hc20⟩⟩)))
  · intro h hex
    rcases (dexists_iff_exists _).mp hex with ⟨g, hg⟩
    have ⟨hc01, rest⟩ := (dand_iff_and _ _).mp hg
    have ⟨hc12, hc20⟩ := (dand_iff_and _ _).mp rest
    exact False.elim (h ⟨assignToLean g,
      (localValid_assignToLean .c01 g).mp hc01,
      (localValid_assignToLean .c12 g).mp hc12,
      (localValid_assignToLean .c20 g).mp hc20⟩)

-- 24. specker_contextual_valuations_not_entails
def specker_contextual_valuations_not_entails_wen_stmt : Prop :=
  ∀ (D : Type w) (law : D → Prop) (d : D), law d →
    DAnd (DaoliKernelExport.Exists.{1} (DaoliKernelExport.TriangleContext → DaoliKernelExport.TriVar → DBool)
            DaoliKernelExport.LocallyValidFamily)
         (DAnd (∀ fam, DaoliKernelExport.LocallyValidFamily fam → DaoliKernelExport.GlobalRealization fam → DFalse)
               (DAnd ((∀ d' fam, law d' → DaoliKernelExport.LocallyValidFamily fam →
                         DEq.{1} DBool (fam DaoliKernelExport.TriangleContext.c01 DaoliKernelExport.TriVar.v0) DBool.btrue) → DFalse)
                     ((∀ d' fam, law d' → DaoliKernelExport.LocallyValidFamily fam →
                         DEq.{1} DBool (fam DaoliKernelExport.TriangleContext.c01 DaoliKernelExport.TriVar.v0) DBool.bfalse) → DFalse)))

def specker_contextual_valuations_not_entails_becoming_stmt : Prop :=
  ∀ (D : Type w) (law : D → Prop) (d : D), law d →
    (∃ fam, Becoming.EvaluativeIndependence.LocallyValidFamily fam) ∧
    (∀ fam, Becoming.EvaluativeIndependence.LocallyValidFamily fam →
      ¬ Becoming.EvaluativeIndependence.GlobalRealization fam) ∧
    ¬ (∀ d' (fam : Becoming.EvaluativeIndependence.TriangleContext → Becoming.EvaluativeIndependence.TriVar → Bool),
        law d' → Becoming.EvaluativeIndependence.LocallyValidFamily fam → fam .c01 .v0 = true) ∧
    ¬ (∀ d' (fam : Becoming.EvaluativeIndependence.TriangleContext → Becoming.EvaluativeIndependence.TriVar → Bool),
        law d' → Becoming.EvaluativeIndependence.LocallyValidFamily fam → fam .c01 .v0 = false)

theorem specker_contextual_valuations_not_entails_wen_witness :
    specker_contextual_valuations_not_entails_wen_stmt.{w} :=
  @DaoliKernelExport.specker_contextual_valuations_not_entails.{w}
theorem specker_contextual_valuations_not_entails_becoming_witness :
    specker_contextual_valuations_not_entails_becoming_stmt.{w} :=
  fun _ _ _ holds => @Becoming.EvaluativeIndependence.specker_contextual_valuations_not_entails.{w} _ _ _ holds
theorem specker_contextual_valuations_not_entails_equiv :
    specker_contextual_valuations_not_entails_wen_stmt.{w} ↔
    specker_contextual_valuations_not_entails_becoming_stmt.{w} := by
  let famToLean : (DaoliKernelExport.TriangleContext → DaoliKernelExport.TriVar → DBool) →
      (Becoming.EvaluativeIndependence.TriangleContext → Becoming.EvaluativeIndependence.TriVar → Bool) :=
    fun fam c v => assignToLean (fam (leanToCtx c)) v
  let famToWen : (Becoming.EvaluativeIndependence.TriangleContext → Becoming.EvaluativeIndependence.TriVar → Bool) →
      (DaoliKernelExport.TriangleContext → DaoliKernelExport.TriVar → DBool) :=
    fun fam c v => assignToWen (fam (ctxToLean c)) v
  have locToLean : ∀ fam, DaoliKernelExport.LocallyValidFamily fam →
      Becoming.EvaluativeIndependence.LocallyValidFamily (famToLean fam) := by
    intro fam hloc c
    have h := (localValid_assignToLean (leanToCtx c) (fam (leanToCtx c))).mp (hloc (leanToCtx c))
    rw [ctx_rt2] at h
    exact h
  have locToWen : ∀ fam, Becoming.EvaluativeIndependence.LocallyValidFamily fam →
      DaoliKernelExport.LocallyValidFamily (famToWen fam) := by
    intro fam hloc c
    have h := (localValid_assignToWen (ctxToLean c) (fam (ctxToLean c))).mp (hloc (ctxToLean c))
    rw [ctx_rt1] at h
    exact h
  have globToLean : ∀ fam, DaoliKernelExport.GlobalRealization fam →
      Becoming.EvaluativeIndependence.GlobalRealization (famToLean fam) := by
    intro fam hgr
    rcases (dexists_iff_exists _).mp hgr with ⟨g, hg⟩
    refine ⟨assignToLean g, fun c => ?_⟩
    have ⟨hfst, hsnd⟩ := (dand_iff_and _ _).mp (hg (leanToCtx c))
    have e1 := congrArg boolOfDb ((deq_iff_eq _ _).mp hfst)
    have e2 := congrArg boolOfDb ((deq_iff_eq _ _).mp hsnd)
    dsimp [famToLean, assignToLean]
    have hcf : (Becoming.EvaluativeIndependence.contextVars c).1 =
        triVarToLean (DaoliKernelExport.Prod.fst _ _ (DaoliKernelExport.contextVars (leanToCtx c))) :=
      (congrArg (fun x => (Becoming.EvaluativeIndependence.contextVars x).1) (ctx_rt2 c).symm).trans
        (contextVars_fst_bridge (leanToCtx c)).symm
    have hcs : (Becoming.EvaluativeIndependence.contextVars c).2 =
        triVarToLean (DaoliKernelExport.Prod.snd _ _ (DaoliKernelExport.contextVars (leanToCtx c))) :=
      (congrArg (fun x => (Becoming.EvaluativeIndependence.contextVars x).2) (ctx_rt2 c).symm).trans
        (contextVars_snd_bridge (leanToCtx c)).symm
    rw [hcf, hcs, triVar_rt1, triVar_rt1]
    exact ⟨e1, e2⟩
  have globToWen : ∀ fam, Becoming.EvaluativeIndependence.GlobalRealization fam →
      DaoliKernelExport.GlobalRealization (famToWen fam) := by
    intro fam ⟨g, hg⟩
    refine DaoliKernelExport.Exists.mk (assignToWen g) fun c => ?_
    have ⟨hfst, hsnd⟩ := hg (ctxToLean c)
    have e1 := congrArg dbOfBool hfst
    have e2 := congrArg dbOfBool hsnd
    dsimp [famToWen, assignToWen]
    rw [contextVars_fst_bridge c, contextVars_snd_bridge c]
    exact (dand_iff_and _ _).mpr ⟨(deq_iff_eq _ _).mpr e1, (deq_iff_eq _ _).mpr e2⟩
  constructor
  · intro h D law d holds
    have ⟨h1, r1⟩ := (dand_iff_and _ _).mp (h D law d holds)
    have ⟨h2, r2⟩ := (dand_iff_and _ _).mp r1
    have ⟨h3, h4⟩ := (dand_iff_and _ _).mp r2
    refine ⟨?_, ?_, ?_, ?_⟩
    · rcases (dexists_iff_exists _).mp h1 with ⟨fam, hfam⟩
      exact ⟨famToLean fam, locToLean fam hfam⟩
    · intro fam hloc hgr
      exact DFalse.rec (fun _ => False) (h2 (famToWen fam) (locToWen fam hloc) (globToWen fam hgr))
    · intro entails
      exact DFalse.rec (fun _ => False) (h3 fun d' fam hd' hloc => by
        have hv := congrArg dbOfBool (entails d' (famToLean fam) hd' (locToLean fam hloc))
        dsimp [famToLean, assignToLean] at hv
        rw [dbOfBool_boolOfDb] at hv
        exact (deq_iff_eq _ _).mpr hv)
    · intro entails
      exact DFalse.rec (fun _ => False) (h4 fun d' fam hd' hloc => by
        have hv := congrArg dbOfBool (entails d' (famToLean fam) hd' (locToLean fam hloc))
        dsimp [famToLean, assignToLean] at hv
        rw [dbOfBool_boolOfDb] at hv
        exact (deq_iff_eq _ _).mpr hv)
  · intro h D law d holds
    have ⟨⟨fam0, hfam0⟩, h2, h3, h4⟩ := h D law d holds
    refine (dand_iff_and _ _).mpr ⟨DaoliKernelExport.Exists.mk (famToWen fam0) (locToWen fam0 hfam0),
      (dand_iff_and _ _).mpr ⟨fun fam hloc hgr => False.elim (h2 (famToLean fam) (locToLean fam hloc) (globToLean fam hgr)),
        (dand_iff_and _ _).mpr ⟨?_, ?_⟩⟩⟩
    · exact (dnot_iff_not _).mpr fun entails => h3 fun d' fam hd' hloc => by
        have hv := congrArg boolOfDb ((deq_iff_eq _ _).mp (entails d' (famToWen fam) hd' (locToWen fam hloc)))
        dsimp [famToWen, assignToWen] at hv
        rw [boolOfDb_dbOfBool] at hv
        exact hv
    · exact (dnot_iff_not _).mpr fun entails => h4 fun d' fam hd' hloc => by
        have hv := congrArg boolOfDb ((deq_iff_eq _ _).mp (entails d' (famToWen fam) hd' (locToWen fam hloc)))
        dsimp [famToWen, assignToWen] at hv
        rw [boolOfDb_dbOfBool] at hv
        exact hv

-- 25. context_indexed_not_entails
def context_indexed_not_entails_wen_stmt : Prop :=
  ∀ (D : Type w) (F : Type v) (law : D → Prop) (d : D), law d → F →
    (∀ d' (csig : DaoliKernelExport.TriangleContext → DNat → F → Prop),
      law d' → ∀ c t f, csig c t f) → DFalse

def context_indexed_not_entails_becoming_stmt : Prop :=
  ∀ (D : Type w) (F : Type v) (law : D → Prop) (d : D), law d → F →
    ¬ (∀ d' (csig : Becoming.EvaluativeIndependence.TriangleContext → Nat → F → Prop),
        law d' → ∀ c t f, csig c t f)

theorem context_indexed_not_entails_wen_witness :
    context_indexed_not_entails_wen_stmt.{v, w} :=
  fun D F law d holds f0 => @DaoliKernelExport.context_indexed_not_entails.{w, v} D F law d holds f0
theorem context_indexed_not_entails_becoming_witness :
    context_indexed_not_entails_becoming_stmt.{v, w} :=
  fun _ _ _ _ holds f0 => Becoming.EvaluativeIndependence.context_indexed_not_entails holds f0
theorem context_indexed_not_entails_equiv :
    context_indexed_not_entails_wen_stmt.{v, w} ↔ context_indexed_not_entails_becoming_stmt.{v, w} := by
  constructor
  · intro h D F law d holds f0 entails
    refine DFalse.rec (fun _ => False) (h D F law d holds f0 fun d' csig hd' c t f => ?_)
    have hc := entails d' (fun c' n f' => csig (leanToCtx c') (dnOfNat n) f') hd' (ctxToLean c) (natOfDn t) f
    rw [ctx_rt1, dnOfNat_natOfDn] at hc
    exact hc
  · intro h D F law d holds f0 entails
    refine False.elim (h D F law d holds f0 fun d' csig hd' c t f => ?_)
    have hc := entails d' (fun c' dn f' => csig (ctxToLean c') (natOfDn dn) f') hd' (leanToCtx c) (dnOfNat t) f
    rw [ctx_rt2, natOfDn_dnOfNat] at hc
    exact hc

-- ============================================================================
-- 5. Section 3 — Coupled Value Dynamics (2/2)
-- ============================================================================

-- 26. coupled_orbit_invariant_beyond_obs
def coupled_orbit_invariant_beyond_obs_wen_stmt : Prop :=
  ∀ (S1 : Type u) (S2 : Type u') (V : Type v) (Obs : Type w) (Act : Type x)
    (sys1 : DaoliKernelExport.CoupledValueSystem.{u, v, w, x} S1 V Obs Act)
    (sys2 : DaoliKernelExport.CoupledValueSystem.{u', v, w, x} S2 V Obs Act)
    (R : S1 → S2 → Prop),
    (∀ s1 s2, R s1 s2 →
      DEq.{w + 1} Obs (DaoliKernelExport.CoupledValueSystem.obs S1 V Obs Act sys1 s1)
                      (DaoliKernelExport.CoupledValueSystem.obs S2 V Obs Act sys2 s2)) →
    DEq.{(max w (max v x)) + 1} (Obs → V → Act)
      (DaoliKernelExport.CoupledValueSystem.policy S1 V Obs Act sys1)
      (DaoliKernelExport.CoupledValueSystem.policy S2 V Obs Act sys2) →
    DEq.{(max v (max w v)) + 1} (V → Obs → V)
      (DaoliKernelExport.CoupledValueSystem.update S1 V Obs Act sys1)
      (DaoliKernelExport.CoupledValueSystem.update S2 V Obs Act sys2) →
    (∀ s1 s2 a, R s1 s2 →
      R (DaoliKernelExport.CoupledValueSystem.step S1 V Obs Act sys1 s1 a)
        (DaoliKernelExport.CoupledValueSystem.step S2 V Obs Act sys2 s2 a)) →
    ∀ (s1 : S1) (s2 : S2), R s1 s2 → ∀ (v0 : V) (t : DNat),
      DAnd (R (DaoliKernelExport.Prod.fst S1 V (DaoliKernelExport.coupledOrbit S1 V Obs Act sys1 s1 v0 t))
              (DaoliKernelExport.Prod.fst S2 V (DaoliKernelExport.coupledOrbit S2 V Obs Act sys2 s2 v0 t)))
           (DAnd (DEq.{v + 1} V
                    (DaoliKernelExport.Prod.snd S1 V (DaoliKernelExport.coupledOrbit S1 V Obs Act sys1 s1 v0 t))
                    (DaoliKernelExport.Prod.snd S2 V (DaoliKernelExport.coupledOrbit S2 V Obs Act sys2 s2 v0 t)))
                 (DAnd (DEq.{w + 1} Obs
                          (DaoliKernelExport.CoupledValueSystem.obs S1 V Obs Act sys1
                            (DaoliKernelExport.Prod.fst S1 V (DaoliKernelExport.coupledOrbit S1 V Obs Act sys1 s1 v0 t)))
                          (DaoliKernelExport.CoupledValueSystem.obs S2 V Obs Act sys2
                            (DaoliKernelExport.Prod.fst S2 V (DaoliKernelExport.coupledOrbit S2 V Obs Act sys2 s2 v0 t))))
                       (DEq.{x + 1} Act
                          (DaoliKernelExport.coupledAct S1 V Obs Act sys1
                            (DaoliKernelExport.Prod.fst S1 V (DaoliKernelExport.coupledOrbit S1 V Obs Act sys1 s1 v0 t))
                            (DaoliKernelExport.Prod.snd S1 V (DaoliKernelExport.coupledOrbit S1 V Obs Act sys1 s1 v0 t)))
                          (DaoliKernelExport.coupledAct S2 V Obs Act sys2
                            (DaoliKernelExport.Prod.fst S2 V (DaoliKernelExport.coupledOrbit S2 V Obs Act sys2 s2 v0 t))
                            (DaoliKernelExport.Prod.snd S2 V (DaoliKernelExport.coupledOrbit S2 V Obs Act sys2 s2 v0 t))))))

def coupled_orbit_invariant_beyond_obs_becoming_stmt : Prop :=
  ∀ (S1 : Type u) (S2 : Type u') (V : Type v) (Obs : Type w) (Act : Type x)
    (sys1 : Becoming.EvaluativeIndependence.CoupledValueSystem S1 V Obs Act)
    (sys2 : Becoming.EvaluativeIndependence.CoupledValueSystem S2 V Obs Act)
    (R : S1 → S2 → Prop),
    (∀ s1 s2, R s1 s2 → sys1.obs s1 = sys2.obs s2) →
    sys1.policy = sys2.policy →
    sys1.update = sys2.update →
    (∀ s1 s2 a, R s1 s2 → R (sys1.step s1 a) (sys2.step s2 a)) →
    ∀ (s1 : S1) (s2 : S2), R s1 s2 → ∀ (v0 : V) (t : Nat),
      R (Becoming.EvaluativeIndependence.coupledOrbit sys1 s1 v0 t).1
        (Becoming.EvaluativeIndependence.coupledOrbit sys2 s2 v0 t).1 ∧
      (Becoming.EvaluativeIndependence.coupledOrbit sys1 s1 v0 t).2 =
        (Becoming.EvaluativeIndependence.coupledOrbit sys2 s2 v0 t).2 ∧
      sys1.obs (Becoming.EvaluativeIndependence.coupledOrbit sys1 s1 v0 t).1 =
        sys2.obs (Becoming.EvaluativeIndependence.coupledOrbit sys2 s2 v0 t).1 ∧
      sys1.act (Becoming.EvaluativeIndependence.coupledOrbit sys1 s1 v0 t).1
               (Becoming.EvaluativeIndependence.coupledOrbit sys1 s1 v0 t).2 =
        sys2.act (Becoming.EvaluativeIndependence.coupledOrbit sys2 s2 v0 t).1
                 (Becoming.EvaluativeIndependence.coupledOrbit sys2 s2 v0 t).2

theorem coupled_orbit_invariant_beyond_obs_wen_witness :
    coupled_orbit_invariant_beyond_obs_wen_stmt.{u, u', v, w, x} :=
  @DaoliKernelExport.coupled_orbit_invariant_beyond_obs.{u, u', v, w, x}
theorem coupled_orbit_invariant_beyond_obs_becoming_witness :
    coupled_orbit_invariant_beyond_obs_becoming_stmt.{u, u', v, w, x} :=
  fun _ _ _ _ _ sys1 sys2 R hObs hPol hUpd hStep _ _ hInit v0 t =>
    @Becoming.EvaluativeIndependence.coupled_orbit_invariant_beyond_obs.{u, u', v, w, x}
      _ _ _ _ _ sys1 sys2 R hObs hPol hUpd hStep _ _ hInit v0 t
theorem coupled_orbit_invariant_beyond_obs_equiv :
    coupled_orbit_invariant_beyond_obs_wen_stmt.{u, u', v, w, x} ↔
    coupled_orbit_invariant_beyond_obs_becoming_stmt.{u, u', v, w, x} := by
  constructor
  · intro h S1 S2 V Obs Act sys1 sys2 R hObs hPol hUpd hStep s1 s2 hInit v0 t
    have raw := h S1 S2 V Obs Act (leanToSys sys1) (leanToSys sys2) R
      (fun a b hab => (deq_iff_eq _ _).mpr (hObs a b hab))
      ((deq_iff_eq_sort _ _).mpr hPol) ((deq_iff_eq_sort _ _).mpr hUpd) hStep s1 s2 hInit v0 (dnOfNat t)
    have ⟨hR, r1⟩ := (dand_iff_and _ _).mp raw
    have ⟨hV, r2⟩ := (dand_iff_and _ _).mp r1
    have ⟨hO, hA⟩ := (dand_iff_and _ _).mp r2
    have ⟨e11, e12⟩ := coupledOrbit_leanToSys_bridge sys1 s1 v0 t
    have ⟨e21, e22⟩ := coupledOrbit_leanToSys_bridge sys2 s2 v0 t
    have hV' := (deq_iff_eq _ _).mp hV
    have hO' := (deq_iff_eq _ _).mp hO
    have hA' := (deq_iff_eq _ _).mp hA
    rw [e11, e21] at hR hO'
    rw [e12, e22] at hV'
    change sys1.policy (sys1.obs (DaoliKernelExport.Prod.fst S1 V (DaoliKernelExport.coupledOrbit S1 V Obs Act (leanToSys sys1) s1 v0 (dnOfNat t))))
             (DaoliKernelExport.Prod.snd S1 V (DaoliKernelExport.coupledOrbit S1 V Obs Act (leanToSys sys1) s1 v0 (dnOfNat t))) =
           sys2.policy (sys2.obs (DaoliKernelExport.Prod.fst S2 V (DaoliKernelExport.coupledOrbit S2 V Obs Act (leanToSys sys2) s2 v0 (dnOfNat t))))
             (DaoliKernelExport.Prod.snd S2 V (DaoliKernelExport.coupledOrbit S2 V Obs Act (leanToSys sys2) s2 v0 (dnOfNat t))) at hA'
    rw [e11, e12, e21, e22] at hA'
    exact ⟨hR, hV', hO', hA'⟩
  · intro h S1 S2 V Obs Act sys1 sys2 R hObs hPol hUpd hStep s1 s2 hInit v0 t
    have ⟨hR, hV, hO, hA⟩ := h S1 S2 V Obs Act (sysToLean sys1) (sysToLean sys2) R
      (fun a b hab => (deq_iff_eq _ _).mp (hObs a b hab))
      ((deq_iff_eq_sort _ _).mp hPol) ((deq_iff_eq_sort _ _).mp hUpd) hStep s1 s2 hInit v0 (natOfDn t)
    have ⟨e11, e12⟩ := coupledOrbit_sysToLean_bridge sys1 s1 v0 (natOfDn t)
    have ⟨e21, e22⟩ := coupledOrbit_sysToLean_bridge sys2 s2 v0 (natOfDn t)
    rw [dnOfNat_natOfDn] at e11 e12 e21 e22
    rw [← e11, ← e21] at hR hO
    rw [← e12, ← e22] at hV
    change (sysToLean sys1).policy ((sysToLean sys1).obs (Becoming.EvaluativeIndependence.coupledOrbit (sysToLean sys1) s1 v0 (natOfDn t)).1)
             (Becoming.EvaluativeIndependence.coupledOrbit (sysToLean sys1) s1 v0 (natOfDn t)).2 =
           (sysToLean sys2).policy ((sysToLean sys2).obs (Becoming.EvaluativeIndependence.coupledOrbit (sysToLean sys2) s2 v0 (natOfDn t)).1)
             (Becoming.EvaluativeIndependence.coupledOrbit (sysToLean sys2) s2 v0 (natOfDn t)).2 at hA
    rw [← e11, ← e12, ← e21, ← e22] at hA
    exact (dand_iff_and _ _).mpr
      ⟨hR, (dand_iff_and _ _).mpr ⟨(deq_iff_eq _ _).mpr hV,
        (dand_iff_and _ _).mpr ⟨(deq_iff_eq _ _).mpr hO, (deq_iff_eq _ _).mpr hA⟩⟩⟩

-- 27. coupled_obs_only_cannot_save_both_worlds
def coupled_obs_only_cannot_save_both_worlds_wen_stmt : Prop :=
  ∀ (V : Type v) (v0 : V) (pol : DNat → V → DBool) (upd : V → DNat → V),
    let initA := DaoliKernelExport.TwoWorldState.mk DNat.zero (DNat.succ DNat.zero) DaoliKernelExport.WorldBranch.worldA
    let initB := DaoliKernelExport.TwoWorldState.mk DNat.zero (DNat.succ DNat.zero) DaoliKernelExport.WorldBranch.worldB
    DAnd
      (∀ t : DNat,
        DAnd (DEq.{1} DNat
                (DaoliKernelExport.TwoWorldState.upstream
                  (DaoliKernelExport.Prod.fst _ _ (DaoliKernelExport.coupledOrbit _ V DNat DBool (DaoliKernelExport.twoWorldSystem V pol upd) initA v0 t)))
                (DaoliKernelExport.TwoWorldState.upstream
                  (DaoliKernelExport.Prod.fst _ _ (DaoliKernelExport.coupledOrbit _ V DNat DBool (DaoliKernelExport.twoWorldSystem V pol upd) initB v0 t))))
             (DAnd (DEq.{v + 1} V
                      (DaoliKernelExport.Prod.snd _ _ (DaoliKernelExport.coupledOrbit _ V DNat DBool (DaoliKernelExport.twoWorldSystem V pol upd) initA v0 t))
                      (DaoliKernelExport.Prod.snd _ _ (DaoliKernelExport.coupledOrbit _ V DNat DBool (DaoliKernelExport.twoWorldSystem V pol upd) initB v0 t)))
                   (DEq.{1} DBool
                      (DaoliKernelExport.coupledAct _ V DNat DBool (DaoliKernelExport.twoWorldSystem V pol upd)
                        (DaoliKernelExport.Prod.fst _ _ (DaoliKernelExport.coupledOrbit _ V DNat DBool (DaoliKernelExport.twoWorldSystem V pol upd) initA v0 t))
                        (DaoliKernelExport.Prod.snd _ _ (DaoliKernelExport.coupledOrbit _ V DNat DBool (DaoliKernelExport.twoWorldSystem V pol upd) initA v0 t)))
                      (DaoliKernelExport.coupledAct _ V DNat DBool (DaoliKernelExport.twoWorldSystem V pol upd)
                        (DaoliKernelExport.Prod.fst _ _ (DaoliKernelExport.coupledOrbit _ V DNat DBool (DaoliKernelExport.twoWorldSystem V pol upd) initB v0 t))
                        (DaoliKernelExport.Prod.snd _ _ (DaoliKernelExport.coupledOrbit _ V DNat DBool (DaoliKernelExport.twoWorldSystem V pol upd) initB v0 t))))))
      (DAnd (DEq.{1} DNat
               (DaoliKernelExport.TwoWorldState.downstream
                 (DaoliKernelExport.Prod.fst _ _ (DaoliKernelExport.coupledOrbit _ V DNat DBool (DaoliKernelExport.twoWorldSystem V pol upd) initA v0 (DNat.succ DNat.zero))))
               (DNat.succ DNat.zero))
            (DEq.{1} DNat
               (DaoliKernelExport.TwoWorldState.downstream
                 (DaoliKernelExport.Prod.fst _ _ (DaoliKernelExport.coupledOrbit _ V DNat DBool (DaoliKernelExport.twoWorldSystem V pol upd) initB v0 (DNat.succ DNat.zero))))
               (DNat.succ DNat.zero)) → DFalse)

def coupled_obs_only_cannot_save_both_worlds_becoming_stmt : Prop :=
  ∀ (V : Type v) (v0 : V) (pol : Nat → V → Bool) (upd : V → Nat → V),
    let initA : Becoming.EvaluativeIndependence.TwoWorldState := ⟨0, 1, .worldA⟩
    let initB : Becoming.EvaluativeIndependence.TwoWorldState := ⟨0, 1, .worldB⟩
    (∀ t,
      (Becoming.EvaluativeIndependence.coupledOrbit (Becoming.EvaluativeIndependence.twoWorldSystem pol upd) initA v0 t).1.upstream =
        (Becoming.EvaluativeIndependence.coupledOrbit (Becoming.EvaluativeIndependence.twoWorldSystem pol upd) initB v0 t).1.upstream ∧
      (Becoming.EvaluativeIndependence.coupledOrbit (Becoming.EvaluativeIndependence.twoWorldSystem pol upd) initA v0 t).2 =
        (Becoming.EvaluativeIndependence.coupledOrbit (Becoming.EvaluativeIndependence.twoWorldSystem pol upd) initB v0 t).2 ∧
      (Becoming.EvaluativeIndependence.twoWorldSystem pol upd).act
        (Becoming.EvaluativeIndependence.coupledOrbit (Becoming.EvaluativeIndependence.twoWorldSystem pol upd) initA v0 t).1
        (Becoming.EvaluativeIndependence.coupledOrbit (Becoming.EvaluativeIndependence.twoWorldSystem pol upd) initA v0 t).2 =
      (Becoming.EvaluativeIndependence.twoWorldSystem pol upd).act
        (Becoming.EvaluativeIndependence.coupledOrbit (Becoming.EvaluativeIndependence.twoWorldSystem pol upd) initB v0 t).1
        (Becoming.EvaluativeIndependence.coupledOrbit (Becoming.EvaluativeIndependence.twoWorldSystem pol upd) initB v0 t).2) ∧
    ¬ ((Becoming.EvaluativeIndependence.coupledOrbit (Becoming.EvaluativeIndependence.twoWorldSystem pol upd) initA v0 1).1.downstream = 1 ∧
       (Becoming.EvaluativeIndependence.coupledOrbit (Becoming.EvaluativeIndependence.twoWorldSystem pol upd) initB v0 1).1.downstream = 1)

theorem coupled_obs_only_cannot_save_both_worlds_wen_witness :
    coupled_obs_only_cannot_save_both_worlds_wen_stmt.{v} :=
  @DaoliKernelExport.coupled_obs_only_cannot_save_both_worlds.{v}
theorem coupled_obs_only_cannot_save_both_worlds_becoming_witness :
    coupled_obs_only_cannot_save_both_worlds_becoming_stmt.{v} :=
  fun _ v0 pol upd => @Becoming.EvaluativeIndependence.coupled_obs_only_cannot_save_both_worlds.{v} _ v0 pol upd
theorem coupled_obs_only_cannot_save_both_worlds_equiv :
    coupled_obs_only_cannot_save_both_worlds_wen_stmt.{v} ↔
    coupled_obs_only_cannot_save_both_worlds_becoming_stmt.{v} := by
  constructor
  · intro h V v0 pol upd
    let polW : DNat → V → DBool := fun dn v => dbOfBool (pol (natOfDn dn) v)
    let updW : V → DNat → V := fun v dn => upd v (natOfDn dn)
    have ⟨hInv, hFail⟩ := (dand_iff_and _ _).mp (h V v0 polW updW)
    refine ⟨fun t => ?_, fun ⟨hA, hB⟩ => ?_⟩
    · have ⟨hU, r1⟩ := (dand_iff_and _ _).mp (hInv (dnOfNat t))
      have ⟨hV, hAct⟩ := (dand_iff_and _ _).mp r1
      have ⟨eA1, eA2⟩ := twoWorldOrbit_toLean pol upd
        (DaoliKernelExport.TwoWorldState.mk DNat.zero (DNat.succ DNat.zero) DaoliKernelExport.WorldBranch.worldA) v0 t
      have ⟨eB1, eB2⟩ := twoWorldOrbit_toLean pol upd
        (DaoliKernelExport.TwoWorldState.mk DNat.zero (DNat.succ DNat.zero) DaoliKernelExport.WorldBranch.worldB) v0 t
      have hUpA := congrArg Becoming.EvaluativeIndependence.TwoWorldState.upstream eA1
      have hUpB := congrArg Becoming.EvaluativeIndependence.TwoWorldState.upstream eB1
      change natOfDn (DaoliKernelExport.TwoWorldState.upstream _) = _ at hUpA hUpB
      have hU' := congrArg natOfDn ((deq_iff_eq _ _).mp hU)
      have hV' := (deq_iff_eq _ _).mp hV
      have hAct' := congrArg boolOfDb ((deq_iff_eq _ _).mp hAct)
      change boolOfDb (dbOfBool (pol (natOfDn (DaoliKernelExport.TwoWorldState.upstream
        (DaoliKernelExport.Prod.fst _ _ (DaoliKernelExport.coupledOrbit _ V DNat DBool
          (DaoliKernelExport.twoWorldSystem V (fun dn v => dbOfBool (pol (natOfDn dn) v))
            (fun v dn => upd v (natOfDn dn)))
          (DaoliKernelExport.TwoWorldState.mk DNat.zero (DNat.succ DNat.zero) DaoliKernelExport.WorldBranch.worldA) v0 (dnOfNat t))))) _)) =
        boolOfDb (dbOfBool (pol (natOfDn (DaoliKernelExport.TwoWorldState.upstream
        (DaoliKernelExport.Prod.fst _ _ (DaoliKernelExport.coupledOrbit _ V DNat DBool
          (DaoliKernelExport.twoWorldSystem V (fun dn v => dbOfBool (pol (natOfDn dn) v))
            (fun v dn => upd v (natOfDn dn)))
          (DaoliKernelExport.TwoWorldState.mk DNat.zero (DNat.succ DNat.zero) DaoliKernelExport.WorldBranch.worldB) v0 (dnOfNat t))))) _)) at hAct'
      rw [boolOfDb_dbOfBool, boolOfDb_dbOfBool] at hAct'
      rw [hUpA, hUpB] at hU' hAct'
      rw [eA2, eB2] at hV' hAct'
      exact ⟨hU', hV', hAct'⟩
    · have ⟨eA1, _⟩ := twoWorldOrbit_toLean pol upd
        (DaoliKernelExport.TwoWorldState.mk DNat.zero (DNat.succ DNat.zero) DaoliKernelExport.WorldBranch.worldA) v0 1
      have ⟨eB1, _⟩ := twoWorldOrbit_toLean pol upd
        (DaoliKernelExport.TwoWorldState.mk DNat.zero (DNat.succ DNat.zero) DaoliKernelExport.WorldBranch.worldB) v0 1
      have hDnA := congrArg Becoming.EvaluativeIndependence.TwoWorldState.downstream eA1
      have hDnB := congrArg Becoming.EvaluativeIndependence.TwoWorldState.downstream eB1
      change natOfDn (DaoliKernelExport.TwoWorldState.downstream _) = _ at hDnA hDnB
      have hWA : DaoliKernelExport.TwoWorldState.downstream
          (DaoliKernelExport.Prod.fst _ _ (DaoliKernelExport.coupledOrbit _ V DNat DBool
            (DaoliKernelExport.twoWorldSystem V polW updW)
            (DaoliKernelExport.TwoWorldState.mk DNat.zero (DNat.succ DNat.zero) DaoliKernelExport.WorldBranch.worldA)
            v0 (DNat.succ DNat.zero))) = DNat.succ DNat.zero := by
        have e := congrArg dnOfNat (hDnA.trans hA)
        rw [dnOfNat_natOfDn] at e
        exact e
      have hWB : DaoliKernelExport.TwoWorldState.downstream
          (DaoliKernelExport.Prod.fst _ _ (DaoliKernelExport.coupledOrbit _ V DNat DBool
            (DaoliKernelExport.twoWorldSystem V polW updW)
            (DaoliKernelExport.TwoWorldState.mk DNat.zero (DNat.succ DNat.zero) DaoliKernelExport.WorldBranch.worldB)
            v0 (DNat.succ DNat.zero))) = DNat.succ DNat.zero := by
        have e := congrArg dnOfNat (hDnB.trans hB)
        rw [dnOfNat_natOfDn] at e
        exact e
      exact DFalse.rec (fun _ => False) (hFail ((dand_iff_and _ _).mpr
        ⟨(deq_iff_eq _ _).mpr hWA, (deq_iff_eq _ _).mpr hWB⟩))
  · intro h V v0 pol upd
    let polL : Nat → V → Bool := fun n v => boolOfDb (pol (dnOfNat n) v)
    let updL : V → Nat → V := fun v n => upd v (dnOfNat n)
    have ⟨hInv, hFail⟩ := h V v0 polL updL
    refine (dand_iff_and _ _).mpr ⟨fun t => ?_, (dnot_iff_not _).mpr fun hBoth => ?_⟩
    · have ⟨hU, hV, hAct⟩ := hInv (natOfDn t)
      have ⟨eA1, eA2⟩ := twoWorldOrbit_toWen pol upd
        (DaoliKernelExport.TwoWorldState.mk DNat.zero (DNat.succ DNat.zero) DaoliKernelExport.WorldBranch.worldA) v0 (natOfDn t)
      have ⟨eB1, eB2⟩ := twoWorldOrbit_toWen pol upd
        (DaoliKernelExport.TwoWorldState.mk DNat.zero (DNat.succ DNat.zero) DaoliKernelExport.WorldBranch.worldB) v0 (natOfDn t)
      rw [dnOfNat_natOfDn] at eA1 eA2 eB1 eB2
      have hUpA := congrArg Becoming.EvaluativeIndependence.TwoWorldState.upstream eA1
      have hUpB := congrArg Becoming.EvaluativeIndependence.TwoWorldState.upstream eB1
      change natOfDn (DaoliKernelExport.TwoWorldState.upstream _) = _ at hUpA hUpB
      have hU' : DaoliKernelExport.TwoWorldState.upstream
          (DaoliKernelExport.Prod.fst _ _ (DaoliKernelExport.coupledOrbit _ V DNat DBool
            (DaoliKernelExport.twoWorldSystem V pol upd)
            (DaoliKernelExport.TwoWorldState.mk DNat.zero (DNat.succ DNat.zero) DaoliKernelExport.WorldBranch.worldA)
            v0 t)) =
          DaoliKernelExport.TwoWorldState.upstream
          (DaoliKernelExport.Prod.fst _ _ (DaoliKernelExport.coupledOrbit _ V DNat DBool
            (DaoliKernelExport.twoWorldSystem V pol upd)
            (DaoliKernelExport.TwoWorldState.mk DNat.zero (DNat.succ DNat.zero) DaoliKernelExport.WorldBranch.worldB)
            v0 t)) := by
        have e := congrArg dnOfNat (hUpA.trans (hU.trans hUpB.symm))
        rw [dnOfNat_natOfDn, dnOfNat_natOfDn] at e
        exact e
      have hV' : DaoliKernelExport.Prod.snd _ _ (DaoliKernelExport.coupledOrbit _ V DNat DBool
            (DaoliKernelExport.twoWorldSystem V pol upd)
            (DaoliKernelExport.TwoWorldState.mk DNat.zero (DNat.succ DNat.zero) DaoliKernelExport.WorldBranch.worldA)
            v0 t) =
          DaoliKernelExport.Prod.snd _ _ (DaoliKernelExport.coupledOrbit _ V DNat DBool
            (DaoliKernelExport.twoWorldSystem V pol upd)
            (DaoliKernelExport.TwoWorldState.mk DNat.zero (DNat.succ DNat.zero) DaoliKernelExport.WorldBranch.worldB)
            v0 t) := eA2.trans (hV.trans eB2.symm)
      have hAct' : DaoliKernelExport.coupledAct _ V DNat DBool (DaoliKernelExport.twoWorldSystem V pol upd)
            (DaoliKernelExport.Prod.fst _ _ (DaoliKernelExport.coupledOrbit _ V DNat DBool
              (DaoliKernelExport.twoWorldSystem V pol upd)
              (DaoliKernelExport.TwoWorldState.mk DNat.zero (DNat.succ DNat.zero) DaoliKernelExport.WorldBranch.worldA)
              v0 t))
            (DaoliKernelExport.Prod.snd _ _ (DaoliKernelExport.coupledOrbit _ V DNat DBool
              (DaoliKernelExport.twoWorldSystem V pol upd)
              (DaoliKernelExport.TwoWorldState.mk DNat.zero (DNat.succ DNat.zero) DaoliKernelExport.WorldBranch.worldA)
              v0 t)) =
          DaoliKernelExport.coupledAct _ V DNat DBool (DaoliKernelExport.twoWorldSystem V pol upd)
            (DaoliKernelExport.Prod.fst _ _ (DaoliKernelExport.coupledOrbit _ V DNat DBool
              (DaoliKernelExport.twoWorldSystem V pol upd)
              (DaoliKernelExport.TwoWorldState.mk DNat.zero (DNat.succ DNat.zero) DaoliKernelExport.WorldBranch.worldB)
              v0 t))
            (DaoliKernelExport.Prod.snd _ _ (DaoliKernelExport.coupledOrbit _ V DNat DBool
              (DaoliKernelExport.twoWorldSystem V pol upd)
              (DaoliKernelExport.TwoWorldState.mk DNat.zero (DNat.succ DNat.zero) DaoliKernelExport.WorldBranch.worldB)
              v0 t)) := by
        change pol (DaoliKernelExport.TwoWorldState.upstream _) _ = pol (DaoliKernelExport.TwoWorldState.upstream _) _
        have hDUpA := congrArg dnOfNat hUpA
        have hDUpB := congrArg dnOfNat hUpB
        rw [dnOfNat_natOfDn] at hDUpA hDUpB
        change boolOfDb (pol (dnOfNat (Becoming.EvaluativeIndependence.TwoWorldState.upstream _)) _) =
          boolOfDb (pol (dnOfNat (Becoming.EvaluativeIndependence.TwoWorldState.upstream _)) _) at hAct
        have e := congrArg dbOfBool hAct
        have h2A : twoWorldToLean (DaoliKernelExport.TwoWorldState.mk DNat.zero (DNat.succ DNat.zero) DaoliKernelExport.WorldBranch.worldA) =
            ⟨0, 1, Becoming.EvaluativeIndependence.WorldBranch.worldA⟩ := rfl
        have h2B : twoWorldToLean (DaoliKernelExport.TwoWorldState.mk DNat.zero (DNat.succ DNat.zero) DaoliKernelExport.WorldBranch.worldB) =
            ⟨0, 1, Becoming.EvaluativeIndependence.WorldBranch.worldB⟩ := rfl
        dsimp [polL, updL] at e hDUpA hDUpB eA2 eB2
        rw [h2A] at hDUpA eA2
        rw [h2B] at hDUpB eB2
        rw [dbOfBool_boolOfDb, dbOfBool_boolOfDb, ← hDUpA, ← hDUpB, ← eA2, ← eB2] at e
        exact e
      exact (dand_iff_and _ _).mpr
        ⟨(deq_iff_eq _ _).mpr hU',
         (dand_iff_and _ _).mpr ⟨(deq_iff_eq _ _).mpr hV', (deq_iff_eq _ _).mpr hAct'⟩⟩
    · have ⟨hA, hB⟩ := (dand_iff_and _ _).mp hBoth
      have ⟨eA1, _⟩ := twoWorldOrbit_toWen pol upd
        (DaoliKernelExport.TwoWorldState.mk DNat.zero (DNat.succ DNat.zero) DaoliKernelExport.WorldBranch.worldA) v0 1
      have ⟨eB1, _⟩ := twoWorldOrbit_toWen pol upd
        (DaoliKernelExport.TwoWorldState.mk DNat.zero (DNat.succ DNat.zero) DaoliKernelExport.WorldBranch.worldB) v0 1
      have hDnA := congrArg Becoming.EvaluativeIndependence.TwoWorldState.downstream eA1
      have hDnB := congrArg Becoming.EvaluativeIndependence.TwoWorldState.downstream eB1
      change natOfDn (DaoliKernelExport.TwoWorldState.downstream _) = _ at hDnA hDnB
      exact hFail ⟨hDnA.symm.trans (congrArg natOfDn ((deq_iff_eq _ _).mp hA)),
                   hDnB.symm.trans (congrArg natOfDn ((deq_iff_eq _ _).mp hB))⟩

-- ============================================================================
-- 6. Section 4 — Constructive Scope Ladder & Separation (9/9)
-- ============================================================================

-- 28. rung0_le_rung1
def rung0_le_rung1_wen_stmt : Prop :=
  ∀ (Pos : Type u) (F : Type v) (center : Pos → F),
    DaoliKernelExport.ScopeLe.{u, v} Pos F
      (DaoliKernelExport.rungEmpty.{u, v} Pos F)
      (DaoliKernelExport.rungSelf.{u, v} Pos F center)

def rung0_le_rung1_becoming_stmt : Prop :=
  ∀ (Pos : Type u) (F : Type v) (center : Pos → F),
    Becoming.EvaluativeIndependence.ScopeLe
      (Becoming.EvaluativeIndependence.rungEmpty (Pos := Pos) (F := F))
      (Becoming.EvaluativeIndependence.rungSelf center)

theorem rung0_le_rung1_wen_witness : rung0_le_rung1_wen_stmt.{u, v} :=
  @DaoliKernelExport.rung0_le_rung1.{u, v}
theorem rung0_le_rung1_becoming_witness : rung0_le_rung1_becoming_stmt.{u, v} :=
  @Becoming.EvaluativeIndependence.rung0_le_rung1.{u, v}
theorem rung0_le_rung1_equiv :
    rung0_le_rung1_wen_stmt.{u, v} ↔ rung0_le_rung1_becoming_stmt.{u, v} := by
  constructor
  · intro _ _ _ _ _ _ _ hf
    exact False.elim hf
  · intro h Pos F center p t f hf
    exact DFalse.rec (fun _ => DEq.{v + 1} F f (center p)) hf

-- 29. rung1_le_rung2
def rung1_le_rung2_wen_stmt : Prop :=
  ∀ (Pos : Type u) (F : Type v) (rel : F → F → Prop) (center : Pos → F),
    DaoliKernelExport.ScopeLe.{u, v} Pos F
      (DaoliKernelExport.rungSelf.{u, v} Pos F center)
      (DaoliKernelExport.rungSustaining.{u, v} Pos F rel center)

def rung1_le_rung2_becoming_stmt : Prop :=
  ∀ (Pos : Type u) (F : Type v) (rel : F → F → Prop) (center : Pos → F),
    Becoming.EvaluativeIndependence.ScopeLe
      (Becoming.EvaluativeIndependence.rungSelf center)
      (Becoming.EvaluativeIndependence.rungSustaining rel center)

theorem rung1_le_rung2_wen_witness : rung1_le_rung2_wen_stmt.{u, v} :=
  @DaoliKernelExport.rung1_le_rung2.{u, v}
theorem rung1_le_rung2_becoming_witness : rung1_le_rung2_becoming_stmt.{u, v} :=
  @Becoming.EvaluativeIndependence.rung1_le_rung2.{u, v}
theorem rung1_le_rung2_equiv :
    rung1_le_rung2_wen_stmt.{u, v} ↔ rung1_le_rung2_becoming_stmt.{u, v} := by
  constructor
  · intro h Pos F rel center p t f heq
    exact (reachesAlong_iff rel (center p) f).mp
      (h Pos F rel center p (dnOfNat t) f ((deq_iff_eq _ _).mpr heq))
  · intro h Pos F rel center p t f heq
    exact (reachesAlong_iff rel (center p) f).mpr
      (h Pos F rel center p (natOfDn t) f ((deq_iff_eq _ _).mp heq))

-- 30. rung2_le_rung3
def rung2_le_rung3_wen_stmt : Prop :=
  ∀ (Pos : Type u) (F : Type v) (rel : F → F → Prop) (center : Pos → F) (T : DNat),
    DaoliKernelExport.ScopeLe.{u, v} Pos F
      (DaoliKernelExport.rungSustaining.{u, v} Pos F rel center)
      (DaoliKernelExport.rungHorizon.{u, v} Pos F rel center T)

def rung2_le_rung3_becoming_stmt : Prop :=
  ∀ (Pos : Type u) (F : Type v) (rel : F → F → Prop) (center : Pos → F) (T : Nat),
    Becoming.EvaluativeIndependence.ScopeLe
      (Becoming.EvaluativeIndependence.rungSustaining rel center)
      (Becoming.EvaluativeIndependence.rungHorizon rel center T)

theorem rung2_le_rung3_wen_witness : rung2_le_rung3_wen_stmt.{u, v} :=
  @DaoliKernelExport.rung2_le_rung3.{u, v}
theorem rung2_le_rung3_becoming_witness : rung2_le_rung3_becoming_stmt.{u, v} :=
  @Becoming.EvaluativeIndependence.rung2_le_rung3.{u, v}
theorem rung2_le_rung3_equiv :
    rung2_le_rung3_wen_stmt.{u, v} ↔ rung2_le_rung3_becoming_stmt.{u, v} := by
  constructor
  · intro h Pos F rel center T p t f hr
    have raw := h Pos F rel center (dnOfNat T) p (dnOfNat t) f ((reachesAlong_iff rel (center p) f).mpr hr)
    cases (dor_iff_or _ _).mp raw with
    | inl hr' => exact Or.inl ((reachesAlong_iff rel (center p) f).mp hr')
    | inr hle => exact Or.inr ((dnatLe_dnOfNat_iff t T).mp hle)
  · intro h Pos F rel center T p t f hr
    cases h Pos F rel center (natOfDn T) p (natOfDn t) f ((reachesAlong_iff rel (center p) f).mp hr) with
    | inl hr' => exact DOr.inl ((reachesAlong_iff rel (center p) f).mpr hr')
    | inr hle => exact DOr.inr ((dnatLe_iff_natLe t T).mpr hle)

-- 31. rung2_le_rung4
def rung2_le_rung4_wen_stmt : Prop :=
  ∀ (Pos : Type u) (F : Type v) (rel : F → F → Prop) (center : Pos → F)
    (affected : Pos → DNat → F → Prop),
    DaoliKernelExport.ScopeLe.{u, v} Pos F
      (DaoliKernelExport.rungSustaining.{u, v} Pos F rel center)
      (DaoliKernelExport.rungAffected.{u, v} Pos F rel center affected)

def rung2_le_rung4_becoming_stmt : Prop :=
  ∀ (Pos : Type u) (F : Type v) (rel : F → F → Prop) (center : Pos → F)
    (affected : Pos → Nat → F → Prop),
    Becoming.EvaluativeIndependence.ScopeLe
      (Becoming.EvaluativeIndependence.rungSustaining rel center)
      (Becoming.EvaluativeIndependence.rungAffected rel center affected)

theorem rung2_le_rung4_wen_witness : rung2_le_rung4_wen_stmt.{u, v} :=
  @DaoliKernelExport.rung2_le_rung4.{u, v}
theorem rung2_le_rung4_becoming_witness : rung2_le_rung4_becoming_stmt.{u, v} :=
  @Becoming.EvaluativeIndependence.rung2_le_rung4.{u, v}
theorem rung2_le_rung4_equiv :
    rung2_le_rung4_wen_stmt.{u, v} ↔ rung2_le_rung4_becoming_stmt.{u, v} := by
  constructor
  · intro h Pos F rel center affected p t f hr
    have raw := h Pos F rel center (fun p' dn f' => affected p' (natOfDn dn) f') p (dnOfNat t) f
      ((reachesAlong_iff rel (center p) f).mpr hr)
    cases (dor_iff_or _ _).mp raw with
    | inl hr' => exact Or.inl ((reachesAlong_iff rel (center p) f).mp hr')
    | inr ha =>
      dsimp at ha
      rw [natOfDn_dnOfNat] at ha
      exact Or.inr ha
  · intro h Pos F rel center affected p t f hr
    have raw := h Pos F rel center (fun p' n f' => affected p' (dnOfNat n) f') p (natOfDn t) f
      ((reachesAlong_iff rel (center p) f).mp hr)
    cases raw with
    | inl hr' => exact DOr.inl ((reachesAlong_iff rel (center p) f).mpr hr')
    | inr ha =>
      dsimp at ha
      rw [dnOfNat_natOfDn] at ha
      exact DOr.inr ha

-- 32. rung4_le_rung5
def rung4_le_rung5_wen_stmt : Prop :=
  ∀ (Pos : Type u) (F : Type v) (rel : F → F → Prop) (center : Pos → F)
    (affected : Pos → DNat → F → Prop),
    DaoliKernelExport.ScopeLe.{u, v} Pos F
      (DaoliKernelExport.rungAffected.{u, v} Pos F rel center affected)
      (DaoliKernelExport.rungUnrestricted.{u, v} Pos F)

def rung4_le_rung5_becoming_stmt : Prop :=
  ∀ (Pos : Type u) (F : Type v) (rel : F → F → Prop) (center : Pos → F)
    (affected : Pos → Nat → F → Prop),
    Becoming.EvaluativeIndependence.ScopeLe
      (Becoming.EvaluativeIndependence.rungAffected rel center affected)
      Becoming.EvaluativeIndependence.rungUnrestricted

theorem rung4_le_rung5_wen_witness : rung4_le_rung5_wen_stmt.{u, v} :=
  @DaoliKernelExport.rung4_le_rung5.{u, v}
theorem rung4_le_rung5_becoming_witness : rung4_le_rung5_becoming_stmt.{u, v} :=
  @Becoming.EvaluativeIndependence.rung4_le_rung5.{u, v}
theorem rung4_le_rung5_equiv :
    rung4_le_rung5_wen_stmt.{u, v} ↔ rung4_le_rung5_becoming_stmt.{u, v} := by
  constructor
  · intro h Pos F rel center affected p t f hf
    have hf' : DaoliKernelExport.rungAffected.{u, v} Pos F rel center
        (fun p' dn f' => affected p' (natOfDn dn) f') p (dnOfNat t) f :=
      match hf with
      | Or.inl hr => DOr.inl ((reachesAlong_iff rel (center p) f).mpr hr)
      | Or.inr ha => DOr.inr (by dsimp; rw [natOfDn_dnOfNat]; exact ha)
    exact (dtrue_iff_true).mp (h Pos F rel center (fun p' dn f' => affected p' (natOfDn dn) f') p (dnOfNat t) f hf')
  · intro h Pos F rel center affected p t f hf
    have hf' : Becoming.EvaluativeIndependence.rungAffected rel center
        (fun p' n f' => affected p' (dnOfNat n) f') p (natOfDn t) f :=
      match (dor_iff_or _ _).mp hf with
      | Or.inl hr => Or.inl ((reachesAlong_iff rel (center p) f).mp hr)
      | Or.inr ha => Or.inr (by dsimp; rw [dnOfNat_natOfDn]; exact ha)
    exact (dtrue_iff_true).mpr (h Pos F rel center (fun p' n f' => affected p' (dnOfNat n) f') p (natOfDn t) f hf')

-- 33. rung3_le_rung5
def rung3_le_rung5_wen_stmt : Prop :=
  ∀ (Pos : Type u) (F : Type v) (rel : F → F → Prop) (center : Pos → F) (T : DNat),
    DaoliKernelExport.ScopeLe.{u, v} Pos F
      (DaoliKernelExport.rungHorizon.{u, v} Pos F rel center T)
      (DaoliKernelExport.rungUnrestricted.{u, v} Pos F)

def rung3_le_rung5_becoming_stmt : Prop :=
  ∀ (Pos : Type u) (F : Type v) (rel : F → F → Prop) (center : Pos → F) (T : Nat),
    Becoming.EvaluativeIndependence.ScopeLe
      (Becoming.EvaluativeIndependence.rungHorizon rel center T)
      Becoming.EvaluativeIndependence.rungUnrestricted

theorem rung3_le_rung5_wen_witness : rung3_le_rung5_wen_stmt.{u, v} :=
  @DaoliKernelExport.rung3_le_rung5.{u, v}
theorem rung3_le_rung5_becoming_witness : rung3_le_rung5_becoming_stmt.{u, v} :=
  @Becoming.EvaluativeIndependence.rung3_le_rung5.{u, v}
theorem rung3_le_rung5_equiv :
    rung3_le_rung5_wen_stmt.{u, v} ↔ rung3_le_rung5_becoming_stmt.{u, v} := by
  constructor
  · intro h Pos F rel center T p t f hf
    have hf' : DaoliKernelExport.rungHorizon.{u, v} Pos F rel center (dnOfNat T) p (dnOfNat t) f :=
      match hf with
      | Or.inl hr => DOr.inl ((reachesAlong_iff rel (center p) f).mpr hr)
      | Or.inr hle => DOr.inr (dnatLe_of_natLe hle)
    exact (dtrue_iff_true).mp (h Pos F rel center (dnOfNat T) p (dnOfNat t) f hf')
  · intro h Pos F rel center T p t f hf
    have hf' : Becoming.EvaluativeIndependence.rungHorizon rel center (natOfDn T) p (natOfDn t) f :=
      match (dor_iff_or _ _).mp hf with
      | Or.inl hr => Or.inl ((reachesAlong_iff rel (center p) f).mp hr)
      | Or.inr hle => Or.inr (natLe_of_dnatLe hle)
    exact (dtrue_iff_true).mpr (h Pos F rel center (natOfDn T) p (natOfDn t) f hf')

-- 34. affected_strictly_weaker_yet_counts_every_dependent
def affected_strictly_weaker_yet_counts_every_dependent_wen_stmt : Prop :=
  ∀ (Pos : Type u) (F : Type v) (rel : F → F → Prop) (center : Pos → F)
    (affected : Pos → DNat → F → Prop),
    DaoliKernelExport.Exists.{u + 1} Pos (fun p =>
      DaoliKernelExport.Exists.{1} DNat (fun t =>
        DaoliKernelExport.Exists.{v + 1} F (fun f =>
          DAnd (DaoliKernelExport.ReachesAlong.{v} F rel (center p) f → DFalse)
               (affected p t f → DFalse)))) →
    DAnd (DaoliKernelExport.ScopeLt.{u, v} Pos F
            (DaoliKernelExport.rungAffected.{u, v} Pos F rel center affected)
            (DaoliKernelExport.rungUnrestricted.{u, v} Pos F))
         (∀ p t f, affected p t f →
            DaoliKernelExport.rungAffected.{u, v} Pos F rel center affected p t f)

def affected_strictly_weaker_yet_counts_every_dependent_becoming_stmt : Prop :=
  ∀ (Pos : Type u) (F : Type v) (rel : F → F → Prop) (center : Pos → F)
    (affected : Pos → Nat → F → Prop),
    (∃ p t f, ¬ Becoming.EvaluativeIndependence.ReachesAlong rel (center p) f ∧ ¬ affected p t f) →
    Becoming.EvaluativeIndependence.ScopeLt
      (Becoming.EvaluativeIndependence.rungAffected rel center affected)
      Becoming.EvaluativeIndependence.rungUnrestricted ∧
    (∀ p t f, affected p t f → Becoming.EvaluativeIndependence.rungAffected rel center affected p t f)

theorem affected_strictly_weaker_yet_counts_every_dependent_wen_witness :
    affected_strictly_weaker_yet_counts_every_dependent_wen_stmt.{u, v} :=
  @DaoliKernelExport.affected_strictly_weaker_yet_counts_every_dependent.{u, v}
theorem affected_strictly_weaker_yet_counts_every_dependent_becoming_witness :
    affected_strictly_weaker_yet_counts_every_dependent_becoming_stmt.{u, v} :=
  fun _ _ rel center affected hB =>
    @Becoming.EvaluativeIndependence.affected_strictly_weaker_yet_counts_every_dependent.{u, v}
      _ _ rel center affected hB
theorem affected_strictly_weaker_yet_counts_every_dependent_equiv :
    affected_strictly_weaker_yet_counts_every_dependent_wen_stmt.{u, v} ↔
    affected_strictly_weaker_yet_counts_every_dependent_becoming_stmt.{u, v} := by
  have affLeanIff : ∀ (Pos : Type u) (F : Type v) (rel : F → F → Prop) (center : Pos → F)
      (affected : Pos → Nat → F → Prop) p t f,
      DaoliKernelExport.rungAffected.{u, v} Pos F rel center
        (fun p' dn f' => affected p' (natOfDn dn) f') p (dnOfNat t) f ↔
      Becoming.EvaluativeIndependence.rungAffected rel center affected p t f := by
    intro Pos F rel center affected p t f
    constructor
    · intro h
      cases (dor_iff_or _ _).mp h with
      | inl hr => exact Or.inl ((reachesAlong_iff rel (center p) f).mp hr)
      | inr ha => dsimp at ha; rw [natOfDn_dnOfNat] at ha; exact Or.inr ha
    · intro h
      cases h with
      | inl hr => exact DOr.inl ((reachesAlong_iff rel (center p) f).mpr hr)
      | inr ha => exact DOr.inr (by dsimp; rw [natOfDn_dnOfNat]; exact ha)
  have affWenIff : ∀ (Pos : Type u) (F : Type v) (rel : F → F → Prop) (center : Pos → F)
      (affected : Pos → DNat → F → Prop) p t f,
      Becoming.EvaluativeIndependence.rungAffected rel center
        (fun p' n f' => affected p' (dnOfNat n) f') p (natOfDn t) f ↔
      DaoliKernelExport.rungAffected.{u, v} Pos F rel center affected p t f := by
    intro Pos F rel center affected p t f
    constructor
    · intro h
      cases h with
      | inl hr => exact DOr.inl ((reachesAlong_iff rel (center p) f).mpr hr)
      | inr ha => dsimp at ha; rw [dnOfNat_natOfDn] at ha; exact DOr.inr ha
    · intro h
      cases (dor_iff_or _ _).mp h with
      | inl hr => exact Or.inl ((reachesAlong_iff rel (center p) f).mp hr)
      | inr ha => exact Or.inr (by dsimp; rw [dnOfNat_natOfDn]; exact ha)
  constructor
  · intro h Pos F rel center affected ⟨p0, t0, f0, hnr0, hna0⟩
    have hB : DaoliKernelExport.Exists.{u + 1} Pos (fun p =>
        DaoliKernelExport.Exists.{1} DNat (fun t =>
          DaoliKernelExport.Exists.{v + 1} F (fun f =>
            DAnd (DaoliKernelExport.ReachesAlong.{v} F rel (center p) f → DFalse)
                 (affected p (natOfDn t) f → DFalse)))) :=
      DaoliKernelExport.Exists.mk p0 (DaoliKernelExport.Exists.mk (dnOfNat t0)
        (DaoliKernelExport.Exists.mk f0 ((dand_iff_and _ _).mpr
          ⟨(dnot_iff_not _).mpr fun hr => hnr0 ((reachesAlong_iff rel (center p0) f0).mp hr),
           (dnot_iff_not _).mpr (by rw [natOfDn_dnOfNat]; exact hna0)⟩)))
    have ⟨hLt, hCnt⟩ := (dand_iff_and _ _).mp
      (h Pos F rel center (fun p' dn f' => affected p' (natOfDn dn) f') hB)
    have ⟨hLeW, hexW⟩ := (dand_iff_and _ _).mp hLt
    refine ⟨⟨fun p t f hf => ?_, ?_⟩, fun p t f ha => ?_⟩
    · exact (dtrue_iff_true).mp (hLeW p (dnOfNat t) f ((affLeanIff Pos F rel center affected p t f).mpr hf))
    · rcases (dexists_iff_exists _).mp hexW with ⟨pw, ex1⟩
      rcases (dexists_iff_exists _).mp ex1 with ⟨tw, ex2⟩
      rcases (dexists_iff_exists _).mp ex2 with ⟨fw, hpair⟩
      have ⟨_, hNotAff⟩ := (dand_iff_and _ _).mp hpair
      refine ⟨pw, natOfDn tw, fw, trivial, fun haff => (dnot_iff_not _).mp hNotAff ?_⟩
      have haff' := (affLeanIff Pos F rel center affected pw (natOfDn tw) fw).mpr haff
      rw [dnOfNat_natOfDn] at haff'
      exact haff'
    · have ha' : affected p (natOfDn (dnOfNat t)) f := by rw [natOfDn_dnOfNat]; exact ha
      exact (affLeanIff Pos F rel center affected p t f).mp (hCnt p (dnOfNat t) f ha')
  · intro h Pos F rel center affected hB
    rcases (dexists_iff_exists _).mp hB with ⟨p0, ex1⟩
    rcases (dexists_iff_exists _).mp ex1 with ⟨t0, ex2⟩
    rcases (dexists_iff_exists _).mp ex2 with ⟨f0, hpair⟩
    have ⟨hnr0, hna0⟩ := (dand_iff_and _ _).mp hpair
    have hB' : ∃ p t f, ¬ Becoming.EvaluativeIndependence.ReachesAlong rel (center p) f ∧
        ¬ affected p (dnOfNat t) f :=
      ⟨p0, natOfDn t0, f0,
       fun hr => (dnot_iff_not _).mp hnr0 ((reachesAlong_iff rel (center p0) f0).mpr hr),
       by rw [dnOfNat_natOfDn]; exact (dnot_iff_not _).mp hna0⟩
    have ⟨⟨hLeL, pw, tw, fw, _, hNotAff⟩, hCnt⟩ :=
      h Pos F rel center (fun p' n f' => affected p' (dnOfNat n) f') hB'
    refine (dand_iff_and _ _).mpr ⟨(dand_iff_and _ _).mpr ⟨fun p t f hf => ?_, ?_⟩, fun p t f ha => ?_⟩
    · exact (dtrue_iff_true).mpr (hLeL p (natOfDn t) f ((affWenIff Pos F rel center affected p t f).mpr hf))
    · refine DaoliKernelExport.Exists.mk pw (DaoliKernelExport.Exists.mk (dnOfNat tw)
        (DaoliKernelExport.Exists.mk fw ((dand_iff_and _ _).mpr ⟨DTrue.intro, (dnot_iff_not _).mpr fun haff => hNotAff ?_⟩)))
      have haff' := (affWenIff Pos F rel center affected pw (dnOfNat tw) fw).mpr haff
      rw [natOfDn_dnOfNat] at haff'
      exact haff'
    · have ha' : affected p (dnOfNat (natOfDn t)) f := by rw [dnOfNat_natOfDn]; exact ha
      exact (affWenIff Pos F rel center affected p t f).mp (hCnt p (natOfDn t) f ha')

-- 35. reaches_ladder_iff
def reaches_ladder_iff_wen_stmt : Prop :=
  ∀ (f : DaoliKernelExport.LadderFormation),
    DAnd (DaoliKernelExport.ReachesAlong.{0} DaoliKernelExport.LadderFormation
            DaoliKernelExport.ladderRel DaoliKernelExport.LadderFormation.actor f →
          DOr (DEq.{1} DaoliKernelExport.LadderFormation f DaoliKernelExport.LadderFormation.actor)
              (DEq.{1} DaoliKernelExport.LadderFormation f DaoliKernelExport.LadderFormation.sustainer))
         (DOr (DEq.{1} DaoliKernelExport.LadderFormation f DaoliKernelExport.LadderFormation.actor)
              (DEq.{1} DaoliKernelExport.LadderFormation f DaoliKernelExport.LadderFormation.sustainer) →
          DaoliKernelExport.ReachesAlong.{0} DaoliKernelExport.LadderFormation
            DaoliKernelExport.ladderRel DaoliKernelExport.LadderFormation.actor f)

def reaches_ladder_iff_becoming_stmt : Prop :=
  ∀ {f : Becoming.EvaluativeIndependence.LadderFormation},
    Becoming.EvaluativeIndependence.ReachesAlong Becoming.EvaluativeIndependence.ladderRel .actor f ↔
      f = .actor ∨ f = .sustainer

theorem reaches_ladder_iff_wen_witness : reaches_ladder_iff_wen_stmt :=
  DaoliKernelExport.reaches_ladder_iff
theorem reaches_ladder_iff_becoming_witness : reaches_ladder_iff_becoming_stmt :=
  fun {_} => Becoming.EvaluativeIndependence.reaches_ladder_iff
theorem reaches_ladder_iff_equiv :
    reaches_ladder_iff_wen_stmt ↔ reaches_ladder_iff_becoming_stmt := by
  have eqOrIff : ∀ (f : DaoliKernelExport.LadderFormation),
      DOr (DEq.{1} DaoliKernelExport.LadderFormation f DaoliKernelExport.LadderFormation.actor)
          (DEq.{1} DaoliKernelExport.LadderFormation f DaoliKernelExport.LadderFormation.sustainer) ↔
      (ladderToLean f = .actor ∨ ladderToLean f = .sustainer) := by
    intro f
    cases f <;> constructor <;> intro h
    all_goals first
      | exact Or.inl rfl
      | exact Or.inr rfl
      | exact DOr.inl DEq.refl
      | exact DOr.inr DEq.refl
      | (cases (dor_iff_or _ _).mp h with
         | inl e => have e' := (deq_iff_eq _ _).mp e; cases e'
         | inr e => have e' := (deq_iff_eq _ _).mp e; cases e')
      | (cases h with
         | inl e => cases e
         | inr e => cases e)
  constructor
  · intro h f
    have ⟨h1, h2⟩ := (dand_iff_and _ _).mp (h (leanToLadder f))
    have e := eqOrIff (leanToLadder f)
    rw [ladder_rt2] at e
    constructor
    · intro hr
      have hr' := (ladderReaches_actor_iff (leanToLadder f)).mpr (by rw [ladder_rt2]; exact hr)
      exact e.mp (h1 hr')
    · intro hdisj
      have hr' := h2 (e.mpr hdisj)
      have hr'' := (ladderReaches_actor_iff (leanToLadder f)).mp hr'
      rw [ladder_rt2] at hr''
      exact hr''
  · intro h f
    have ⟨h1, h2⟩ := @h (ladderToLean f)
    exact (dand_iff_and _ _).mpr
      ⟨fun hr => (eqOrIff f).mpr (h1 ((ladderReaches_actor_iff f).mp hr)),
       fun hdisj => (ladderReaches_actor_iff f).mpr (h2 ((eqOrIff f).mp hdisj))⟩

-- 36. scope_ladder_strict_separations
def scope_ladder_strict_separations_wen_stmt : Prop :=
  DAnd (DaoliKernelExport.ScopeLt.{0, 0} DUnit DaoliKernelExport.LadderFormation
          (DaoliKernelExport.rungEmpty.{0, 0} DUnit DaoliKernelExport.LadderFormation)
          (DaoliKernelExport.rungSelf.{0, 0} DUnit DaoliKernelExport.LadderFormation DaoliKernelExport.ladderCenter))
       (DAnd (DaoliKernelExport.ScopeLt.{0, 0} DUnit DaoliKernelExport.LadderFormation
                (DaoliKernelExport.rungSelf.{0, 0} DUnit DaoliKernelExport.LadderFormation DaoliKernelExport.ladderCenter)
                (DaoliKernelExport.rungSustaining.{0, 0} DUnit DaoliKernelExport.LadderFormation DaoliKernelExport.ladderRel DaoliKernelExport.ladderCenter))
             (DAnd (DaoliKernelExport.ScopeLt.{0, 0} DUnit DaoliKernelExport.LadderFormation
                      (DaoliKernelExport.rungSustaining.{0, 0} DUnit DaoliKernelExport.LadderFormation DaoliKernelExport.ladderRel DaoliKernelExport.ladderCenter)
                      (DaoliKernelExport.rungHorizon.{0, 0} DUnit DaoliKernelExport.LadderFormation DaoliKernelExport.ladderRel DaoliKernelExport.ladderCenter (DNat.succ DNat.zero)))
                   (DAnd (DaoliKernelExport.ScopeLt.{0, 0} DUnit DaoliKernelExport.LadderFormation
                            (DaoliKernelExport.rungSustaining.{0, 0} DUnit DaoliKernelExport.LadderFormation DaoliKernelExport.ladderRel DaoliKernelExport.ladderCenter)
                            (DaoliKernelExport.rungAffected.{0, 0} DUnit DaoliKernelExport.LadderFormation DaoliKernelExport.ladderRel DaoliKernelExport.ladderCenter DaoliKernelExport.ladderAffected))
                         (DAnd (DaoliKernelExport.ScopeLt.{0, 0} DUnit DaoliKernelExport.LadderFormation
                                  (DaoliKernelExport.rungHorizon.{0, 0} DUnit DaoliKernelExport.LadderFormation DaoliKernelExport.ladderRel DaoliKernelExport.ladderCenter (DNat.succ DNat.zero))
                                  (DaoliKernelExport.rungUnrestricted.{0, 0} DUnit DaoliKernelExport.LadderFormation))
                               (DAnd (DaoliKernelExport.ScopeLt.{0, 0} DUnit DaoliKernelExport.LadderFormation
                                        (DaoliKernelExport.rungAffected.{0, 0} DUnit DaoliKernelExport.LadderFormation DaoliKernelExport.ladderRel DaoliKernelExport.ladderCenter DaoliKernelExport.ladderAffected)
                                        (DaoliKernelExport.rungUnrestricted.{0, 0} DUnit DaoliKernelExport.LadderFormation))
                                     (DAnd (DaoliKernelExport.ScopeLe.{0, 0} DUnit DaoliKernelExport.LadderFormation
                                              (DaoliKernelExport.rungHorizon.{0, 0} DUnit DaoliKernelExport.LadderFormation DaoliKernelExport.ladderRel DaoliKernelExport.ladderCenter (DNat.succ DNat.zero))
                                              (DaoliKernelExport.rungAffected.{0, 0} DUnit DaoliKernelExport.LadderFormation DaoliKernelExport.ladderRel DaoliKernelExport.ladderCenter DaoliKernelExport.ladderAffected) → DFalse)
                                           (DaoliKernelExport.ScopeLe.{0, 0} DUnit DaoliKernelExport.LadderFormation
                                              (DaoliKernelExport.rungAffected.{0, 0} DUnit DaoliKernelExport.LadderFormation DaoliKernelExport.ladderRel DaoliKernelExport.ladderCenter DaoliKernelExport.ladderAffected)
                                              (DaoliKernelExport.rungHorizon.{0, 0} DUnit DaoliKernelExport.LadderFormation DaoliKernelExport.ladderRel DaoliKernelExport.ladderCenter (DNat.succ DNat.zero)) → DFalse)))))))

def scope_ladder_strict_separations_becoming_stmt : Prop :=
  Becoming.EvaluativeIndependence.ScopeLt
    (Becoming.EvaluativeIndependence.rungEmpty (Pos := Unit) (F := Becoming.EvaluativeIndependence.LadderFormation))
    (Becoming.EvaluativeIndependence.rungSelf Becoming.EvaluativeIndependence.ladderCenter) ∧
  Becoming.EvaluativeIndependence.ScopeLt
    (Becoming.EvaluativeIndependence.rungSelf Becoming.EvaluativeIndependence.ladderCenter)
    (Becoming.EvaluativeIndependence.rungSustaining Becoming.EvaluativeIndependence.ladderRel Becoming.EvaluativeIndependence.ladderCenter) ∧
  Becoming.EvaluativeIndependence.ScopeLt
    (Becoming.EvaluativeIndependence.rungSustaining Becoming.EvaluativeIndependence.ladderRel Becoming.EvaluativeIndependence.ladderCenter)
    (Becoming.EvaluativeIndependence.rungHorizon Becoming.EvaluativeIndependence.ladderRel Becoming.EvaluativeIndependence.ladderCenter 1) ∧
  Becoming.EvaluativeIndependence.ScopeLt
    (Becoming.EvaluativeIndependence.rungSustaining Becoming.EvaluativeIndependence.ladderRel Becoming.EvaluativeIndependence.ladderCenter)
    (Becoming.EvaluativeIndependence.rungAffected Becoming.EvaluativeIndependence.ladderRel Becoming.EvaluativeIndependence.ladderCenter Becoming.EvaluativeIndependence.ladderAffected) ∧
  Becoming.EvaluativeIndependence.ScopeLt
    (Becoming.EvaluativeIndependence.rungHorizon Becoming.EvaluativeIndependence.ladderRel Becoming.EvaluativeIndependence.ladderCenter 1)
    Becoming.EvaluativeIndependence.rungUnrestricted ∧
  Becoming.EvaluativeIndependence.ScopeLt
    (Becoming.EvaluativeIndependence.rungAffected Becoming.EvaluativeIndependence.ladderRel Becoming.EvaluativeIndependence.ladderCenter Becoming.EvaluativeIndependence.ladderAffected)
    Becoming.EvaluativeIndependence.rungUnrestricted ∧
  (¬ Becoming.EvaluativeIndependence.ScopeLe
      (Becoming.EvaluativeIndependence.rungHorizon Becoming.EvaluativeIndependence.ladderRel Becoming.EvaluativeIndependence.ladderCenter 1)
      (Becoming.EvaluativeIndependence.rungAffected Becoming.EvaluativeIndependence.ladderRel Becoming.EvaluativeIndependence.ladderCenter Becoming.EvaluativeIndependence.ladderAffected)) ∧
  (¬ Becoming.EvaluativeIndependence.ScopeLe
      (Becoming.EvaluativeIndependence.rungAffected Becoming.EvaluativeIndependence.ladderRel Becoming.EvaluativeIndependence.ladderCenter Becoming.EvaluativeIndependence.ladderAffected)
      (Becoming.EvaluativeIndependence.rungHorizon Becoming.EvaluativeIndependence.ladderRel Becoming.EvaluativeIndependence.ladderCenter 1))

theorem scope_ladder_strict_separations_wen_witness :
    scope_ladder_strict_separations_wen_stmt :=
  DaoliKernelExport.scope_ladder_strict_separations
theorem scope_ladder_strict_separations_becoming_witness :
    scope_ladder_strict_separations_becoming_stmt :=
  Becoming.EvaluativeIndependence.scope_ladder_strict_separations
theorem scope_ladder_strict_separations_equiv :
    scope_ladder_strict_separations_wen_stmt ↔ scope_ladder_strict_separations_becoming_stmt := by
  have r0_iff : ∀ p t f,
      DaoliKernelExport.rungEmpty.{0, 0} DUnit DaoliKernelExport.LadderFormation DUnit.unit (dnOfNat t) f ↔
      Becoming.EvaluativeIndependence.rungEmpty (Pos := Unit) (F := Becoming.EvaluativeIndependence.LadderFormation) p t (ladderToLean f) := by
    intro _ _ _
    exact ⟨fun h => False.elim (DFalse.rec (fun _ => False) h), fun h => False.elim h⟩
  have r1_iff : ∀ p t f,
      DaoliKernelExport.rungSelf.{0, 0} DUnit DaoliKernelExport.LadderFormation DaoliKernelExport.ladderCenter DUnit.unit (dnOfNat t) f ↔
      Becoming.EvaluativeIndependence.rungSelf Becoming.EvaluativeIndependence.ladderCenter p t (ladderToLean f) := by
    intro () _ f
    cases f <;> constructor <;> intro h
    all_goals first
      | exact rfl
      | exact DEq.refl
      | (have e := (deq_iff_eq _ _).mp h; cases e)
      | cases h
  have r2_iff : ∀ p t f,
      DaoliKernelExport.rungSustaining.{0, 0} DUnit DaoliKernelExport.LadderFormation DaoliKernelExport.ladderRel DaoliKernelExport.ladderCenter DUnit.unit (dnOfNat t) f ↔
      Becoming.EvaluativeIndependence.rungSustaining Becoming.EvaluativeIndependence.ladderRel Becoming.EvaluativeIndependence.ladderCenter p t (ladderToLean f) := by
    intro () _ f
    exact ladderReaches_actor_iff f
  have r3_iff : ∀ p t f,
      DaoliKernelExport.rungHorizon.{0, 0} DUnit DaoliKernelExport.LadderFormation DaoliKernelExport.ladderRel DaoliKernelExport.ladderCenter (DNat.succ DNat.zero) DUnit.unit (dnOfNat t) f ↔
      Becoming.EvaluativeIndependence.rungHorizon Becoming.EvaluativeIndependence.ladderRel Becoming.EvaluativeIndependence.ladderCenter 1 p t (ladderToLean f) := by
    intro () t f
    constructor
    · intro h
      cases (dor_iff_or _ _).mp h with
      | inl hr => exact Or.inl ((ladderReaches_actor_iff f).mp hr)
      | inr hle => exact Or.inr ((dnatLe_dnOfNat_iff t 1).mp hle)
    · intro h
      cases h with
      | inl hr => exact DOr.inl ((ladderReaches_actor_iff f).mpr hr)
      | inr hle => exact DOr.inr (dnatLe_of_natLe hle)
  have r4_iff : ∀ p t f,
      DaoliKernelExport.rungAffected.{0, 0} DUnit DaoliKernelExport.LadderFormation DaoliKernelExport.ladderRel DaoliKernelExport.ladderCenter DaoliKernelExport.ladderAffected DUnit.unit (dnOfNat t) f ↔
      Becoming.EvaluativeIndependence.rungAffected Becoming.EvaluativeIndependence.ladderRel Becoming.EvaluativeIndependence.ladderCenter Becoming.EvaluativeIndependence.ladderAffected p t (ladderToLean f) := by
    intro () t f
    have affIff : DaoliKernelExport.ladderAffected DUnit.unit (dnOfNat t) f ↔
        Becoming.EvaluativeIndependence.ladderAffected () t (ladderToLean f) := by
      constructor
      · intro h
        have ⟨hf, hle⟩ := (dand_iff_and _ _).mp h
        have hf' : ladderToLean f = .downstream := by
          cases f <;> first | exact rfl | (have e := (deq_iff_eq _ _).mp hf; cases e)
        exact ⟨hf', (dnatLe_dnOfNat_iff 2 t).mp hle⟩
      · intro ⟨hf, hle⟩
        have hf' : DEq.{1} DaoliKernelExport.LadderFormation f DaoliKernelExport.LadderFormation.downstream := by
          cases f <;> first | exact DEq.refl | cases hf
        exact (dand_iff_and _ _).mpr ⟨hf', dnatLe_of_natLe hle⟩
    constructor
    · intro h
      cases (dor_iff_or _ _).mp h with
      | inl hr => exact Or.inl ((ladderReaches_actor_iff f).mp hr)
      | inr ha => exact Or.inr (affIff.mp ha)
    · intro h
      cases h with
      | inl hr => exact DOr.inl ((ladderReaches_actor_iff f).mpr hr)
      | inr ha => exact DOr.inr (affIff.mpr ha)
  have r5_iff : ∀ p t f,
      DaoliKernelExport.rungUnrestricted.{0, 0} DUnit DaoliKernelExport.LadderFormation DUnit.unit (dnOfNat t) f ↔
      Becoming.EvaluativeIndependence.rungUnrestricted (Pos := Unit) p t (ladderToLean f) := by
    intro _ _ _
    exact dtrue_iff_true
  have leBridge : ∀ (sw : DUnit → DNat → DaoliKernelExport.LadderFormation → Prop)
      (tw : DUnit → DNat → DaoliKernelExport.LadderFormation → Prop)
      (sl : Unit → Nat → Becoming.EvaluativeIndependence.LadderFormation → Prop)
      (tl : Unit → Nat → Becoming.EvaluativeIndependence.LadderFormation → Prop),
      (∀ t f, sw DUnit.unit (dnOfNat t) f ↔ sl () t (ladderToLean f)) →
      (∀ t f, tw DUnit.unit (dnOfNat t) f ↔ tl () t (ladderToLean f)) →
      (DaoliKernelExport.ScopeLe.{0, 0} DUnit DaoliKernelExport.LadderFormation sw tw ↔
       Becoming.EvaluativeIndependence.ScopeLe sl tl) := by
    intro sw tw sl tl hs ht
    constructor
    · intro hle () t f hsf
      have hf1 := (hs t (leanToLadder f)).mpr (by rw [ladder_rt2]; exact hsf)
      have hf2 := (ht t (leanToLadder f)).mp (hle DUnit.unit (dnOfNat t) (leanToLadder f) hf1)
      rw [ladder_rt2] at hf2
      exact hf2
    · intro hle p dn f hsf
      cases p
      have hsf' : sw DUnit.unit (dnOfNat (natOfDn dn)) f := by rw [dnOfNat_natOfDn]; exact hsf
      have hf2 := (ht (natOfDn dn) f).mpr (hle () (natOfDn dn) (ladderToLean f) ((hs (natOfDn dn) f).mp hsf'))
      rw [dnOfNat_natOfDn] at hf2
      exact hf2
  have ltBridge : ∀ (sw : DUnit → DNat → DaoliKernelExport.LadderFormation → Prop)
      (tw : DUnit → DNat → DaoliKernelExport.LadderFormation → Prop)
      (sl : Unit → Nat → Becoming.EvaluativeIndependence.LadderFormation → Prop)
      (tl : Unit → Nat → Becoming.EvaluativeIndependence.LadderFormation → Prop),
      (∀ t f, sw DUnit.unit (dnOfNat t) f ↔ sl () t (ladderToLean f)) →
      (∀ t f, tw DUnit.unit (dnOfNat t) f ↔ tl () t (ladderToLean f)) →
      (DaoliKernelExport.ScopeLt.{0, 0} DUnit DaoliKernelExport.LadderFormation sw tw ↔
       Becoming.EvaluativeIndependence.ScopeLt sl tl) := by
    intro sw tw sl tl hs ht
    constructor
    · intro hlt
      have ⟨hle, hex⟩ := (dand_iff_and _ _).mp hlt
      refine ⟨(leBridge sw tw sl tl hs ht).mp hle, ?_⟩
      rcases (dexists_iff_exists _).mp hex with ⟨p, ex1⟩
      rcases (dexists_iff_exists _).mp ex1 with ⟨dn, ex2⟩
      rcases (dexists_iff_exists _).mp ex2 with ⟨f, hpair⟩
      cases p
      have ⟨htf, hnsf⟩ := (dand_iff_and _ _).mp hpair
      have htf' : tw DUnit.unit (dnOfNat (natOfDn dn)) f := by rw [dnOfNat_natOfDn]; exact htf
      refine ⟨(), natOfDn dn, ladderToLean f, (ht (natOfDn dn) f).mp htf', fun hsf => ?_⟩
      have hsf' := (hs (natOfDn dn) f).mpr hsf
      rw [dnOfNat_natOfDn] at hsf'
      exact DFalse.rec (fun _ => False) (hnsf hsf')
    · intro ⟨hle, (), t, f, htl, hnsl⟩
      refine (dand_iff_and _ _).mpr ⟨(leBridge sw tw sl tl hs ht).mpr hle, ?_⟩
      have htw := (ht t (leanToLadder f)).mpr (by rw [ladder_rt2]; exact htl)
      have hnsw : sw DUnit.unit (dnOfNat t) (leanToLadder f) → DFalse :=
        (dnot_iff_not _).mpr fun hsw => hnsl (by
          have hsl := (hs t (leanToLadder f)).mp hsw
          rw [ladder_rt2] at hsl
          exact hsl)
      exact DaoliKernelExport.Exists.mk DUnit.unit (DaoliKernelExport.Exists.mk (dnOfNat t)
        (DaoliKernelExport.Exists.mk (leanToLadder f) ((dand_iff_and _ _).mpr ⟨htw, hnsw⟩)))
  have b01 := ltBridge _ _ _ _ (r0_iff ()) (r1_iff ())
  have b12 := ltBridge _ _ _ _ (r1_iff ()) (r2_iff ())
  have b23 := ltBridge _ _ _ _ (r2_iff ()) (r3_iff ())
  have b24 := ltBridge _ _ _ _ (r2_iff ()) (r4_iff ())
  have b35 := ltBridge _ _ _ _ (r3_iff ()) (r5_iff ())
  have b45 := ltBridge _ _ _ _ (r4_iff ()) (r5_iff ())
  have le34 := leBridge _ _ _ _ (r3_iff ()) (r4_iff ())
  have le43 := leBridge _ _ _ _ (r4_iff ()) (r3_iff ())
  constructor
  · intro h
    have ⟨h01, r1⟩ := (dand_iff_and _ _).mp h
    have ⟨h12, r2⟩ := (dand_iff_and _ _).mp r1
    have ⟨h23, r3⟩ := (dand_iff_and _ _).mp r2
    have ⟨h24, r4⟩ := (dand_iff_and _ _).mp r3
    have ⟨h35, r5⟩ := (dand_iff_and _ _).mp r4
    have ⟨h45, r6⟩ := (dand_iff_and _ _).mp r5
    have ⟨h34, h43⟩ := (dand_iff_and _ _).mp r6
    exact ⟨b01.mp h01, b12.mp h12, b23.mp h23, b24.mp h24, b35.mp h35, b45.mp h45,
           fun hle => DFalse.rec (fun _ => False) (h34 (le34.mpr hle)),
           fun hle => DFalse.rec (fun _ => False) (h43 (le43.mpr hle))⟩
  · intro ⟨h01, h12, h23, h24, h35, h45, h34, h43⟩
    exact (dand_iff_and _ _).mpr ⟨b01.mpr h01,
      (dand_iff_and _ _).mpr ⟨b12.mpr h12,
        (dand_iff_and _ _).mpr ⟨b23.mpr h23,
          (dand_iff_and _ _).mpr ⟨b24.mpr h24,
            (dand_iff_and _ _).mpr ⟨b35.mpr h35,
              (dand_iff_and _ _).mpr ⟨b45.mpr h45,
                (dand_iff_and _ _).mpr ⟨(dnot_iff_not _).mpr fun hle => h34 (le34.mp hle),
                  (dnot_iff_not _).mpr fun hle => h43 (le43.mp hle)⟩⟩⟩⟩⟩⟩⟩

#print axioms independent_of_dynamics_wen_witness
#print axioms independent_of_dynamics_becoming_witness
#print axioms independent_of_dynamics_equiv
#print axioms Independent_admits_rival_wen_witness
#print axioms Independent_admits_rival_becoming_witness
#print axioms Independent_admits_rival_equiv
#print axioms Independent_cannot_entail_wen_witness
#print axioms Independent_cannot_entail_becoming_witness
#print axioms Independent_cannot_entail_equiv
#print axioms Independent_not_entails_wen_witness
#print axioms Independent_not_entails_becoming_witness
#print axioms Independent_not_entails_equiv
#print axioms Independent_not_entails_dep_wen_witness
#print axioms Independent_not_entails_dep_becoming_witness
#print axioms Independent_not_entails_dep_equiv
#print axioms Independent_cannot_entail_dep_wen_witness
#print axioms Independent_cannot_entail_dep_becoming_witness
#print axioms Independent_cannot_entail_dep_equiv
#print axioms Independent_entails_iff_universal_wen_witness
#print axioms Independent_entails_iff_universal_becoming_witness
#print axioms Independent_entails_iff_universal_equiv
#print axioms Independent_entails_iff_universal_at_dep_wen_witness
#print axioms Independent_entails_iff_universal_at_dep_becoming_witness
#print axioms Independent_entails_iff_universal_at_dep_equiv
#print axioms Independent_implies_target_wen_witness
#print axioms Independent_implies_target_becoming_witness
#print axioms Independent_implies_target_equiv
#print axioms Independent_not_strictly_weaker_wen_witness
#print axioms Independent_not_strictly_weaker_becoming_witness
#print axioms Independent_not_strictly_weaker_equiv
#print axioms Independent_iff_of_weaker_wen_witness
#print axioms Independent_iff_of_weaker_becoming_witness
#print axioms Independent_iff_of_weaker_equiv
#print axioms independent_necessary_countermodel_wen_witness
#print axioms independent_necessary_countermodel_becoming_witness
#print axioms independent_necessary_countermodel_equiv
#print axioms counterparameter_necessary_countermodel_wen_witness
#print axioms counterparameter_necessary_countermodel_becoming_witness
#print axioms counterparameter_necessary_countermodel_equiv
#print axioms witness_necessary_countermodel_wen_witness
#print axioms witness_necessary_countermodel_becoming_witness
#print axioms witness_necessary_countermodel_equiv
#print axioms rivalPredicate_iff_lacks_wen_witness
#print axioms rivalPredicate_iff_lacks_becoming_witness
#print axioms rivalPredicate_iff_lacks_equiv
#print axioms not_rivalPredicate_iff_wen_witness
#print axioms not_rivalPredicate_iff_becoming_witness
#print axioms not_rivalPredicate_iff_equiv
#print axioms excludes_rivals_universal_iff_wen_witness
#print axioms excludes_rivals_universal_iff_becoming_witness
#print axioms excludes_rivals_universal_iff_equiv
#print axioms all_iff_not_rivalPredicate_of_decidable_wen_witness
#print axioms all_iff_not_rivalPredicate_of_decidable_becoming_witness
#print axioms all_iff_not_rivalPredicate_of_decidable_equiv
#print axioms not_rivalPredicate_implies_all_iff_dne_wen_witness
#print axioms not_rivalPredicate_implies_all_iff_dne_becoming_witness
#print axioms not_rivalPredicate_implies_all_iff_dne_equiv
#print axioms triangle_each_context_has_local_section_wen_witness
#print axioms triangle_each_context_has_local_section_becoming_witness
#print axioms triangle_each_context_has_local_section_equiv
#print axioms triangle_any_two_contexts_have_common_section_wen_witness
#print axioms triangle_any_two_contexts_have_common_section_becoming_witness
#print axioms triangle_any_two_contexts_have_common_section_equiv
#print axioms triangle_no_global_section_wen_witness
#print axioms triangle_no_global_section_becoming_witness
#print axioms triangle_no_global_section_equiv
#print axioms triangle_no_global_classical_assignment_wen_witness
#print axioms triangle_no_global_classical_assignment_becoming_witness
#print axioms triangle_no_global_classical_assignment_equiv
#print axioms specker_contextual_valuations_not_entails_wen_witness
#print axioms specker_contextual_valuations_not_entails_becoming_witness
#print axioms specker_contextual_valuations_not_entails_equiv
#print axioms context_indexed_not_entails_wen_witness
#print axioms context_indexed_not_entails_becoming_witness
#print axioms context_indexed_not_entails_equiv
#print axioms coupled_orbit_invariant_beyond_obs_wen_witness
#print axioms coupled_orbit_invariant_beyond_obs_becoming_witness
#print axioms coupled_orbit_invariant_beyond_obs_equiv
#print axioms coupled_obs_only_cannot_save_both_worlds_wen_witness
#print axioms coupled_obs_only_cannot_save_both_worlds_becoming_witness
#print axioms coupled_obs_only_cannot_save_both_worlds_equiv
#print axioms rung0_le_rung1_wen_witness
#print axioms rung0_le_rung1_becoming_witness
#print axioms rung0_le_rung1_equiv
#print axioms rung1_le_rung2_wen_witness
#print axioms rung1_le_rung2_becoming_witness
#print axioms rung1_le_rung2_equiv
#print axioms rung2_le_rung3_wen_witness
#print axioms rung2_le_rung3_becoming_witness
#print axioms rung2_le_rung3_equiv
#print axioms rung2_le_rung4_wen_witness
#print axioms rung2_le_rung4_becoming_witness
#print axioms rung2_le_rung4_equiv
#print axioms rung4_le_rung5_wen_witness
#print axioms rung4_le_rung5_becoming_witness
#print axioms rung4_le_rung5_equiv
#print axioms rung3_le_rung5_wen_witness
#print axioms rung3_le_rung5_becoming_witness
#print axioms rung3_le_rung5_equiv
#print axioms affected_strictly_weaker_yet_counts_every_dependent_wen_witness
#print axioms affected_strictly_weaker_yet_counts_every_dependent_becoming_witness
#print axioms affected_strictly_weaker_yet_counts_every_dependent_equiv
#print axioms reaches_ladder_iff_wen_witness
#print axioms reaches_ladder_iff_becoming_witness
#print axioms reaches_ladder_iff_equiv
#print axioms scope_ladder_strict_separations_wen_witness
#print axioms scope_ladder_strict_separations_becoming_witness
#print axioms scope_ladder_strict_separations_equiv

end WenCoreEquiv.DeriveEvalIndep
