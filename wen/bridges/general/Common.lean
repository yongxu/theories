import WenBridges.General.Export.GeneralCorpus
import Dao.Core.WenSemantics.XingDependentMeta
import Dao.Core.Structure.TransformDynamicsBridge
import Dao.Core.Structure.UnifiedDynamicsBus
import Lean

/-!
# Shared data bridges and guard for General `.gwen` ↔ Dao bridges

Two halves, kept apart:

* **Logic**: zero-axiom congruences and per-cone data bridges (`eqIff`, `andIff`, `existsIff`,
  constructive `Nat` / `XingLevel` bijections, and `eval_level` / `inst_level` homomorphisms),
  proved strictly from constructors and recursors. No `propext`, `funext`, `Classical`, `simp`.
* **Guard** (`WenBridges.General.Guard.*`): meta code executed by `#eval` in each bridge file.
  Mirrors `WenBridges.Guard`: verifies exact restated statement types, real telescope entries,
  non-vacuous glue / entry-wise `Iff`s, bidirectional transport reach rules, zero outside theorem
  dependencies (vocabulary-only exemption for outside constants), and strictly empty `collectAxioms`.
-/

namespace WenBridges.General

universe u v

/-! ## Generic zero-axiom helpers -/

theorem iffRefl (a : Prop) : a ↔ a := ⟨fun h => h, fun h => h⟩

theorem iffTrans {a b c : Prop} (h₁ : a ↔ b) (h₂ : b ↔ c) : a ↔ c :=
  ⟨fun h => h₂.mp (h₁.mp h), fun h => h₁.mpr (h₂.mpr h)⟩

theorem eqSymm {α : Sort u} {a b : α} (h : a = b) : b = a :=
  Eq.rec (motive := fun x _ => x = a) (Eq.refl a) h

theorem eqTrans {α : Sort u} {a b c : α} (h₁ : a = b) (h₂ : b = c) : a = c :=
  Eq.rec (motive := fun x _ => a = x) h₁ h₂

theorem eqCongrArg {α : Sort u} {β : Sort v} (f : α → β) {a b : α} (h : a = b) : f a = f b :=
  Eq.rec (motive := fun x _ => f a = f x) (Eq.refl (f a)) h

theorem eqCongr2 {α : Sort u} {β : Sort v} {γ : Sort _} (f : α → β → γ)
    {a₁ a₂ : α} {b₁ b₂ : β} (ha : a₁ = a₂) (hb : b₁ = b₂) : f a₁ b₁ = f a₂ b₂ :=
  eqTrans (eqCongrArg (fun a => f a b₁) ha) (eqCongrArg (f a₂) hb)

theorem eqSubst {α : Sort u} {p : α → Prop} {a b : α} (h : a = b) (hp : p a) : p b :=
  Eq.rec (motive := fun x _ => p x) hp h

/-! ## Data bridges: `WenCone.imax_zero_right` -/

namespace ImaxZeroRight

open WenCone.imax_zero_right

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

theorem natMaxToDao : ∀ a b,
    natToDao (DaoliKernelV2Export.nat_max a b) =
      Dao.Core.WenSemantics.XingDependentMeta.natMax (natToDao a) (natToDao b)
  | .zero, _ => Eq.refl _
  | .succ _, .zero => Eq.refl _
  | .succ a, .succ b => eqCongrArg Nat.succ (natMaxToDao a b)

theorem natMaxFromDao : ∀ a b,
    natFromDao (Dao.Core.WenSemantics.XingDependentMeta.natMax a b) =
      DaoliKernelV2Export.nat_max (natFromDao a) (natFromDao b)
  | Nat.zero, _ => Eq.refl _
  | Nat.succ _, Nat.zero => Eq.refl _
  | Nat.succ a, Nat.succ b => eqCongrArg DaoliKernelV2Export.Nat.succ (natMaxFromDao a b)

theorem natImaxToDao : ∀ a b,
    natToDao (DaoliKernelV2Export.nat_imax a b) =
      Dao.Core.WenSemantics.XingDependentMeta.imaxNat (natToDao a) (natToDao b)
  | _, .zero => Eq.refl Nat.zero
  | a, .succ b => natMaxToDao a (.succ b)

theorem natImaxFromDao : ∀ a b,
    natFromDao (Dao.Core.WenSemantics.XingDependentMeta.imaxNat a b) =
      DaoliKernelV2Export.nat_imax (natFromDao a) (natFromDao b)
  | _, Nat.zero => Eq.refl _
  | a, Nat.succ b => natMaxFromDao a (Nat.succ b)

def xingLevelToDao : DaoliKernelV2Export.XingLevel → Dao.Core.WenSemantics.XingDependentMeta.XingLevel
  | .zero => .zero
  | .param idx => .param (natToDao idx)
  | .succ a => .succ (xingLevelToDao a)
  | .max a b => .max (xingLevelToDao a) (xingLevelToDao b)
  | .imax a b => .imax (xingLevelToDao a) (xingLevelToDao b)

def xingLevelFromDao : Dao.Core.WenSemantics.XingDependentMeta.XingLevel → DaoliKernelV2Export.XingLevel
  | .zero => .zero
  | .param idx => .param (natFromDao idx)
  | .succ a => .succ (xingLevelFromDao a)
  | .max a b => .max (xingLevelFromDao a) (xingLevelFromDao b)
  | .imax a b => .imax (xingLevelFromDao a) (xingLevelFromDao b)

theorem xingLevelLeftInv : ∀ l, xingLevelFromDao (xingLevelToDao l) = l
  | .zero => Eq.refl _
  | .param idx => eqCongrArg DaoliKernelV2Export.XingLevel.param (natLeftInv idx)
  | .succ a => eqCongrArg DaoliKernelV2Export.XingLevel.succ (xingLevelLeftInv a)
  | .max a b => eqCongr2 DaoliKernelV2Export.XingLevel.max (xingLevelLeftInv a) (xingLevelLeftInv b)
  | .imax a b => eqCongr2 DaoliKernelV2Export.XingLevel.imax (xingLevelLeftInv a) (xingLevelLeftInv b)

theorem xingLevelRightInv : ∀ l, xingLevelToDao (xingLevelFromDao l) = l
  | .zero => Eq.refl _
  | .param idx => eqCongrArg Dao.Core.WenSemantics.XingDependentMeta.XingLevel.param (natRightInv idx)
  | .succ a => eqCongrArg Dao.Core.WenSemantics.XingDependentMeta.XingLevel.succ (xingLevelRightInv a)
  | .max a b => eqCongr2 Dao.Core.WenSemantics.XingDependentMeta.XingLevel.max
      (xingLevelRightInv a) (xingLevelRightInv b)
  | .imax a b => eqCongr2 Dao.Core.WenSemantics.XingDependentMeta.XingLevel.imax
      (xingLevelRightInv a) (xingLevelRightInv b)

theorem evalLevelToDao (v : DaoliKernelV2Export.Nat → DaoliKernelV2Export.Nat) :
    ∀ l, natToDao (DaoliKernelV2Export.eval_level v l) =
      Dao.Core.WenSemantics.XingDependentMeta.evalLevel (fun n => natToDao (v (natFromDao n))) (xingLevelToDao l)
  | .zero => Eq.refl Nat.zero
  | .param idx => eqSymm (eqCongrArg (fun k => natToDao (v k)) (natLeftInv idx))
  | .succ a => eqCongrArg Nat.succ (evalLevelToDao v a)
  | .max a b => eqTrans (natMaxToDao _ _)
      (eqCongr2 Dao.Core.WenSemantics.XingDependentMeta.natMax (evalLevelToDao v a) (evalLevelToDao v b))
  | .imax a b => eqTrans (natImaxToDao _ _)
      (eqCongr2 Dao.Core.WenSemantics.XingDependentMeta.imaxNat (evalLevelToDao v a) (evalLevelToDao v b))

theorem evalLevelFromDao (val : Nat → Nat) :
    ∀ l, natFromDao (Dao.Core.WenSemantics.XingDependentMeta.evalLevel val l) =
      DaoliKernelV2Export.eval_level (fun n => natFromDao (val (natToDao n))) (xingLevelFromDao l)
  | .zero => Eq.refl _
  | .param idx => eqSymm (eqCongrArg (fun k => natFromDao (val k)) (natRightInv idx))
  | .succ a => eqCongrArg DaoliKernelV2Export.Nat.succ (evalLevelFromDao val a)
  | .max a b => eqTrans (natMaxFromDao _ _)
      (eqCongr2 DaoliKernelV2Export.nat_max (evalLevelFromDao val a) (evalLevelFromDao val b))
  | .imax a b => eqTrans (natImaxFromDao _ _)
      (eqCongr2 DaoliKernelV2Export.nat_imax (evalLevelFromDao val a) (evalLevelFromDao val b))

def dataBridges : List (Lean.Name × Lean.Name × Lean.Name) := [
  (``DaoliKernelV2Export.Eq, ``Eq, ``eqIff),
  (``DaoliKernelV2Export.Nat, ``Nat, ``natLeftInv),
  (``DaoliKernelV2Export.XingLevel, ``Dao.Core.WenSemantics.XingDependentMeta.XingLevel, ``xingLevelLeftInv),
  (``DaoliKernelV2Export.eval_level, ``Dao.Core.WenSemantics.XingDependentMeta.evalLevel, ``evalLevelToDao)]

end ImaxZeroRight

/-! ## Data bridges: `WenCone.imax_succ_right` -/

namespace ImaxSuccRight

open WenCone.imax_succ_right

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

theorem natMaxToDao : ∀ a b,
    natToDao (DaoliKernelV2Export.nat_max a b) =
      Dao.Core.WenSemantics.XingDependentMeta.natMax (natToDao a) (natToDao b)
  | .zero, _ => Eq.refl _
  | .succ _, .zero => Eq.refl _
  | .succ a, .succ b => eqCongrArg Nat.succ (natMaxToDao a b)

theorem natMaxFromDao : ∀ a b,
    natFromDao (Dao.Core.WenSemantics.XingDependentMeta.natMax a b) =
      DaoliKernelV2Export.nat_max (natFromDao a) (natFromDao b)
  | Nat.zero, _ => Eq.refl _
  | Nat.succ _, Nat.zero => Eq.refl _
  | Nat.succ a, Nat.succ b => eqCongrArg DaoliKernelV2Export.Nat.succ (natMaxFromDao a b)

theorem natImaxToDao : ∀ a b,
    natToDao (DaoliKernelV2Export.nat_imax a b) =
      Dao.Core.WenSemantics.XingDependentMeta.imaxNat (natToDao a) (natToDao b)
  | _, .zero => Eq.refl Nat.zero
  | a, .succ b => natMaxToDao a (.succ b)

theorem natImaxFromDao : ∀ a b,
    natFromDao (Dao.Core.WenSemantics.XingDependentMeta.imaxNat a b) =
      DaoliKernelV2Export.nat_imax (natFromDao a) (natFromDao b)
  | _, Nat.zero => Eq.refl _
  | a, Nat.succ b => natMaxFromDao a (Nat.succ b)

def xingLevelToDao : DaoliKernelV2Export.XingLevel → Dao.Core.WenSemantics.XingDependentMeta.XingLevel
  | .zero => .zero
  | .param idx => .param (natToDao idx)
  | .succ a => .succ (xingLevelToDao a)
  | .max a b => .max (xingLevelToDao a) (xingLevelToDao b)
  | .imax a b => .imax (xingLevelToDao a) (xingLevelToDao b)

def xingLevelFromDao : Dao.Core.WenSemantics.XingDependentMeta.XingLevel → DaoliKernelV2Export.XingLevel
  | .zero => .zero
  | .param idx => .param (natFromDao idx)
  | .succ a => .succ (xingLevelFromDao a)
  | .max a b => .max (xingLevelFromDao a) (xingLevelFromDao b)
  | .imax a b => .imax (xingLevelFromDao a) (xingLevelFromDao b)

theorem xingLevelLeftInv : ∀ l, xingLevelFromDao (xingLevelToDao l) = l
  | .zero => Eq.refl _
  | .param idx => eqCongrArg DaoliKernelV2Export.XingLevel.param (natLeftInv idx)
  | .succ a => eqCongrArg DaoliKernelV2Export.XingLevel.succ (xingLevelLeftInv a)
  | .max a b => eqCongr2 DaoliKernelV2Export.XingLevel.max (xingLevelLeftInv a) (xingLevelLeftInv b)
  | .imax a b => eqCongr2 DaoliKernelV2Export.XingLevel.imax (xingLevelLeftInv a) (xingLevelLeftInv b)

theorem xingLevelRightInv : ∀ l, xingLevelToDao (xingLevelFromDao l) = l
  | .zero => Eq.refl _
  | .param idx => eqCongrArg Dao.Core.WenSemantics.XingDependentMeta.XingLevel.param (natRightInv idx)
  | .succ a => eqCongrArg Dao.Core.WenSemantics.XingDependentMeta.XingLevel.succ (xingLevelRightInv a)
  | .max a b => eqCongr2 Dao.Core.WenSemantics.XingDependentMeta.XingLevel.max
      (xingLevelRightInv a) (xingLevelRightInv b)
  | .imax a b => eqCongr2 Dao.Core.WenSemantics.XingDependentMeta.XingLevel.imax
      (xingLevelRightInv a) (xingLevelRightInv b)

theorem evalLevelToDao (v : DaoliKernelV2Export.Nat → DaoliKernelV2Export.Nat) :
    ∀ l, natToDao (DaoliKernelV2Export.eval_level v l) =
      Dao.Core.WenSemantics.XingDependentMeta.evalLevel (fun n => natToDao (v (natFromDao n))) (xingLevelToDao l)
  | .zero => Eq.refl Nat.zero
  | .param idx => eqSymm (eqCongrArg (fun k => natToDao (v k)) (natLeftInv idx))
  | .succ a => eqCongrArg Nat.succ (evalLevelToDao v a)
  | .max a b => eqTrans (natMaxToDao _ _)
      (eqCongr2 Dao.Core.WenSemantics.XingDependentMeta.natMax (evalLevelToDao v a) (evalLevelToDao v b))
  | .imax a b => eqTrans (natImaxToDao _ _)
      (eqCongr2 Dao.Core.WenSemantics.XingDependentMeta.imaxNat (evalLevelToDao v a) (evalLevelToDao v b))

theorem evalLevelFromDao (val : Nat → Nat) :
    ∀ l, natFromDao (Dao.Core.WenSemantics.XingDependentMeta.evalLevel val l) =
      DaoliKernelV2Export.eval_level (fun n => natFromDao (val (natToDao n))) (xingLevelFromDao l)
  | .zero => Eq.refl _
  | .param idx => eqSymm (eqCongrArg (fun k => natFromDao (val k)) (natRightInv idx))
  | .succ a => eqCongrArg DaoliKernelV2Export.Nat.succ (evalLevelFromDao val a)
  | .max a b => eqTrans (natMaxFromDao _ _)
      (eqCongr2 DaoliKernelV2Export.nat_max (evalLevelFromDao val a) (evalLevelFromDao val b))
  | .imax a b => eqTrans (natImaxFromDao _ _)
      (eqCongr2 DaoliKernelV2Export.nat_imax (evalLevelFromDao val a) (evalLevelFromDao val b))

def dataBridges : List (Lean.Name × Lean.Name × Lean.Name) := [
  (``DaoliKernelV2Export.Eq, ``Eq, ``eqIff),
  (``DaoliKernelV2Export.Nat, ``Nat, ``natLeftInv),
  (``DaoliKernelV2Export.XingLevel, ``Dao.Core.WenSemantics.XingDependentMeta.XingLevel, ``xingLevelLeftInv),
  (``DaoliKernelV2Export.eval_level, ``Dao.Core.WenSemantics.XingDependentMeta.evalLevel, ``evalLevelToDao)]

end ImaxSuccRight

/-! ## Data bridges: `WenCone.inst_level_eval` -/

namespace InstLevelEval

open WenCone.inst_level_eval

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

theorem natMaxToDao : ∀ a b,
    natToDao (DaoliKernelV2Export.nat_max a b) =
      Dao.Core.WenSemantics.XingDependentMeta.natMax (natToDao a) (natToDao b)
  | .zero, _ => Eq.refl _
  | .succ _, .zero => Eq.refl _
  | .succ a, .succ b => eqCongrArg Nat.succ (natMaxToDao a b)

theorem natMaxFromDao : ∀ a b,
    natFromDao (Dao.Core.WenSemantics.XingDependentMeta.natMax a b) =
      DaoliKernelV2Export.nat_max (natFromDao a) (natFromDao b)
  | Nat.zero, _ => Eq.refl _
  | Nat.succ _, Nat.zero => Eq.refl _
  | Nat.succ a, Nat.succ b => eqCongrArg DaoliKernelV2Export.Nat.succ (natMaxFromDao a b)

theorem natImaxToDao : ∀ a b,
    natToDao (DaoliKernelV2Export.nat_imax a b) =
      Dao.Core.WenSemantics.XingDependentMeta.imaxNat (natToDao a) (natToDao b)
  | _, .zero => Eq.refl Nat.zero
  | a, .succ b => natMaxToDao a (.succ b)

theorem natImaxFromDao : ∀ a b,
    natFromDao (Dao.Core.WenSemantics.XingDependentMeta.imaxNat a b) =
      DaoliKernelV2Export.nat_imax (natFromDao a) (natFromDao b)
  | _, Nat.zero => Eq.refl _
  | a, Nat.succ b => natMaxFromDao a (Nat.succ b)

def xingLevelToDao : DaoliKernelV2Export.XingLevel → Dao.Core.WenSemantics.XingDependentMeta.XingLevel
  | .zero => .zero
  | .param idx => .param (natToDao idx)
  | .succ a => .succ (xingLevelToDao a)
  | .max a b => .max (xingLevelToDao a) (xingLevelToDao b)
  | .imax a b => .imax (xingLevelToDao a) (xingLevelToDao b)

def xingLevelFromDao : Dao.Core.WenSemantics.XingDependentMeta.XingLevel → DaoliKernelV2Export.XingLevel
  | .zero => .zero
  | .param idx => .param (natFromDao idx)
  | .succ a => .succ (xingLevelFromDao a)
  | .max a b => .max (xingLevelFromDao a) (xingLevelFromDao b)
  | .imax a b => .imax (xingLevelFromDao a) (xingLevelFromDao b)

theorem xingLevelLeftInv : ∀ l, xingLevelFromDao (xingLevelToDao l) = l
  | .zero => Eq.refl _
  | .param idx => eqCongrArg DaoliKernelV2Export.XingLevel.param (natLeftInv idx)
  | .succ a => eqCongrArg DaoliKernelV2Export.XingLevel.succ (xingLevelLeftInv a)
  | .max a b => eqCongr2 DaoliKernelV2Export.XingLevel.max (xingLevelLeftInv a) (xingLevelLeftInv b)
  | .imax a b => eqCongr2 DaoliKernelV2Export.XingLevel.imax (xingLevelLeftInv a) (xingLevelLeftInv b)

theorem xingLevelRightInv : ∀ l, xingLevelToDao (xingLevelFromDao l) = l
  | .zero => Eq.refl _
  | .param idx => eqCongrArg Dao.Core.WenSemantics.XingDependentMeta.XingLevel.param (natRightInv idx)
  | .succ a => eqCongrArg Dao.Core.WenSemantics.XingDependentMeta.XingLevel.succ (xingLevelRightInv a)
  | .max a b => eqCongr2 Dao.Core.WenSemantics.XingDependentMeta.XingLevel.max
      (xingLevelRightInv a) (xingLevelRightInv b)
  | .imax a b => eqCongr2 Dao.Core.WenSemantics.XingDependentMeta.XingLevel.imax
      (xingLevelRightInv a) (xingLevelRightInv b)

theorem evalLevelToDao (v : DaoliKernelV2Export.Nat → DaoliKernelV2Export.Nat) :
    ∀ l, natToDao (DaoliKernelV2Export.eval_level v l) =
      Dao.Core.WenSemantics.XingDependentMeta.evalLevel (fun n => natToDao (v (natFromDao n))) (xingLevelToDao l)
  | .zero => Eq.refl Nat.zero
  | .param idx => eqSymm (eqCongrArg (fun k => natToDao (v k)) (natLeftInv idx))
  | .succ a => eqCongrArg Nat.succ (evalLevelToDao v a)
  | .max a b => eqTrans (natMaxToDao _ _)
      (eqCongr2 Dao.Core.WenSemantics.XingDependentMeta.natMax (evalLevelToDao v a) (evalLevelToDao v b))
  | .imax a b => eqTrans (natImaxToDao _ _)
      (eqCongr2 Dao.Core.WenSemantics.XingDependentMeta.imaxNat (evalLevelToDao v a) (evalLevelToDao v b))

theorem evalLevelFromDao (val : Nat → Nat) :
    ∀ l, natFromDao (Dao.Core.WenSemantics.XingDependentMeta.evalLevel val l) =
      DaoliKernelV2Export.eval_level (fun n => natFromDao (val (natToDao n))) (xingLevelFromDao l)
  | .zero => Eq.refl _
  | .param idx => eqSymm (eqCongrArg (fun k => natFromDao (val k)) (natRightInv idx))
  | .succ a => eqCongrArg DaoliKernelV2Export.Nat.succ (evalLevelFromDao val a)
  | .max a b => eqTrans (natMaxFromDao _ _)
      (eqCongr2 DaoliKernelV2Export.nat_max (evalLevelFromDao val a) (evalLevelFromDao val b))
  | .imax a b => eqTrans (natImaxFromDao _ _)
      (eqCongr2 DaoliKernelV2Export.nat_imax (evalLevelFromDao val a) (evalLevelFromDao val b))

theorem evalLevelCongrDao {v₁ v₂ : Nat → Nat} (h : ∀ n, v₁ n = v₂ n) :
    ∀ l, Dao.Core.WenSemantics.XingDependentMeta.evalLevel v₁ l =
      Dao.Core.WenSemantics.XingDependentMeta.evalLevel v₂ l
  | .zero => Eq.refl Nat.zero
  | .param idx => h idx
  | .succ a => eqCongrArg Nat.succ (evalLevelCongrDao h a)
  | .max a b => eqCongr2 Dao.Core.WenSemantics.XingDependentMeta.natMax
      (evalLevelCongrDao h a) (evalLevelCongrDao h b)
  | .imax a b => eqCongr2 Dao.Core.WenSemantics.XingDependentMeta.imaxNat
      (evalLevelCongrDao h a) (evalLevelCongrDao h b)

theorem evalLevelCongrWen {v₁ v₂ : DaoliKernelV2Export.Nat → DaoliKernelV2Export.Nat}
    (h : ∀ n, v₁ n = v₂ n) :
    ∀ l, DaoliKernelV2Export.eval_level v₁ l = DaoliKernelV2Export.eval_level v₂ l
  | .zero => Eq.refl _
  | .param idx => h idx
  | .succ a => eqCongrArg DaoliKernelV2Export.Nat.succ (evalLevelCongrWen h a)
  | .max a b => eqCongr2 DaoliKernelV2Export.nat_max (evalLevelCongrWen h a) (evalLevelCongrWen h b)
  | .imax a b => eqCongr2 DaoliKernelV2Export.nat_imax (evalLevelCongrWen h a) (evalLevelCongrWen h b)

theorem instLevelToDao (s : DaoliKernelV2Export.Nat → DaoliKernelV2Export.XingLevel) :
    ∀ l, xingLevelToDao (DaoliKernelV2Export.inst_level s l) =
      Dao.Core.WenSemantics.XingDependentMeta.instLevel (fun n => xingLevelToDao (s (natFromDao n))) (xingLevelToDao l)
  | .zero => Eq.refl _
  | .param idx => eqSymm (eqCongrArg (fun k => xingLevelToDao (s k)) (natLeftInv idx))
  | .succ a => eqCongrArg Dao.Core.WenSemantics.XingDependentMeta.XingLevel.succ (instLevelToDao s a)
  | .max a b => eqCongr2 Dao.Core.WenSemantics.XingDependentMeta.XingLevel.max
      (instLevelToDao s a) (instLevelToDao s b)
  | .imax a b => eqCongr2 Dao.Core.WenSemantics.XingDependentMeta.XingLevel.imax
      (instLevelToDao s a) (instLevelToDao s b)

theorem instLevelFromDao (sub : Nat → Dao.Core.WenSemantics.XingDependentMeta.XingLevel) :
    ∀ l, xingLevelFromDao (Dao.Core.WenSemantics.XingDependentMeta.instLevel sub l) =
      DaoliKernelV2Export.inst_level (fun n => xingLevelFromDao (sub (natToDao n))) (xingLevelFromDao l)
  | .zero => Eq.refl _
  | .param idx => eqSymm (eqCongrArg (fun k => xingLevelFromDao (sub k)) (natRightInv idx))
  | .succ a => eqCongrArg DaoliKernelV2Export.XingLevel.succ (instLevelFromDao sub a)
  | .max a b => eqCongr2 DaoliKernelV2Export.XingLevel.max (instLevelFromDao sub a) (instLevelFromDao sub b)
  | .imax a b => eqCongr2 DaoliKernelV2Export.XingLevel.imax (instLevelFromDao sub a) (instLevelFromDao sub b)

def dataBridges : List (Lean.Name × Lean.Name × Lean.Name) := [
  (``DaoliKernelV2Export.Eq, ``Eq, ``eqIff),
  (``DaoliKernelV2Export.Nat, ``Nat, ``natLeftInv),
  (``DaoliKernelV2Export.XingLevel, ``Dao.Core.WenSemantics.XingDependentMeta.XingLevel, ``xingLevelLeftInv),
  (``DaoliKernelV2Export.eval_level, ``Dao.Core.WenSemantics.XingDependentMeta.evalLevel, ``evalLevelToDao),
  (``DaoliKernelV2Export.inst_level, ``Dao.Core.WenSemantics.XingDependentMeta.instLevel, ``instLevelToDao)]

end InstLevelEval

/-! ## Data bridges: `WenCone.inst_level_id` -/

namespace InstLevelId

open WenCone.inst_level_id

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

def xingLevelToDao : DaoliKernelV2Export.XingLevel → Dao.Core.WenSemantics.XingDependentMeta.XingLevel
  | .zero => .zero
  | .param idx => .param (natToDao idx)
  | .succ a => .succ (xingLevelToDao a)
  | .max a b => .max (xingLevelToDao a) (xingLevelToDao b)
  | .imax a b => .imax (xingLevelToDao a) (xingLevelToDao b)

def xingLevelFromDao : Dao.Core.WenSemantics.XingDependentMeta.XingLevel → DaoliKernelV2Export.XingLevel
  | .zero => .zero
  | .param idx => .param (natFromDao idx)
  | .succ a => .succ (xingLevelFromDao a)
  | .max a b => .max (xingLevelFromDao a) (xingLevelFromDao b)
  | .imax a b => .imax (xingLevelFromDao a) (xingLevelFromDao b)

theorem xingLevelLeftInv : ∀ l, xingLevelFromDao (xingLevelToDao l) = l
  | .zero => Eq.refl _
  | .param idx => eqCongrArg DaoliKernelV2Export.XingLevel.param (natLeftInv idx)
  | .succ a => eqCongrArg DaoliKernelV2Export.XingLevel.succ (xingLevelLeftInv a)
  | .max a b => eqCongr2 DaoliKernelV2Export.XingLevel.max (xingLevelLeftInv a) (xingLevelLeftInv b)
  | .imax a b => eqCongr2 DaoliKernelV2Export.XingLevel.imax (xingLevelLeftInv a) (xingLevelLeftInv b)

theorem xingLevelRightInv : ∀ l, xingLevelToDao (xingLevelFromDao l) = l
  | .zero => Eq.refl _
  | .param idx => eqCongrArg Dao.Core.WenSemantics.XingDependentMeta.XingLevel.param (natRightInv idx)
  | .succ a => eqCongrArg Dao.Core.WenSemantics.XingDependentMeta.XingLevel.succ (xingLevelRightInv a)
  | .max a b => eqCongr2 Dao.Core.WenSemantics.XingDependentMeta.XingLevel.max
      (xingLevelRightInv a) (xingLevelRightInv b)
  | .imax a b => eqCongr2 Dao.Core.WenSemantics.XingDependentMeta.XingLevel.imax
      (xingLevelRightInv a) (xingLevelRightInv b)

theorem instLevelIdToDao :
    ∀ l, xingLevelToDao (DaoliKernelV2Export.inst_level DaoliKernelV2Export.XingLevel.param l) =
      Dao.Core.WenSemantics.XingDependentMeta.instLevel
        Dao.Core.WenSemantics.XingDependentMeta.XingLevel.param (xingLevelToDao l)
  | .zero => Eq.refl _
  | .param _ => Eq.refl _
  | .succ a => eqCongrArg Dao.Core.WenSemantics.XingDependentMeta.XingLevel.succ (instLevelIdToDao a)
  | .max a b => eqCongr2 Dao.Core.WenSemantics.XingDependentMeta.XingLevel.max
      (instLevelIdToDao a) (instLevelIdToDao b)
  | .imax a b => eqCongr2 Dao.Core.WenSemantics.XingDependentMeta.XingLevel.imax
      (instLevelIdToDao a) (instLevelIdToDao b)

theorem instLevelIdFromDao :
    ∀ l, xingLevelFromDao
        (Dao.Core.WenSemantics.XingDependentMeta.instLevel
          Dao.Core.WenSemantics.XingDependentMeta.XingLevel.param l) =
      DaoliKernelV2Export.inst_level DaoliKernelV2Export.XingLevel.param (xingLevelFromDao l)
  | .zero => Eq.refl _
  | .param _ => Eq.refl _
  | .succ a => eqCongrArg DaoliKernelV2Export.XingLevel.succ (instLevelIdFromDao a)
  | .max a b => eqCongr2 DaoliKernelV2Export.XingLevel.max
      (instLevelIdFromDao a) (instLevelIdFromDao b)
  | .imax a b => eqCongr2 DaoliKernelV2Export.XingLevel.imax
      (instLevelIdFromDao a) (instLevelIdFromDao b)

def dataBridges : List (Lean.Name × Lean.Name × Lean.Name) := [
  (``DaoliKernelV2Export.Eq, ``Eq, ``eqIff),
  (``DaoliKernelV2Export.Nat, ``Nat, ``natLeftInv),
  (``DaoliKernelV2Export.XingLevel, ``Dao.Core.WenSemantics.XingDependentMeta.XingLevel, ``xingLevelLeftInv),
  (``DaoliKernelV2Export.inst_level, ``Dao.Core.WenSemantics.XingDependentMeta.instLevel, ``instLevelIdToDao)]

end InstLevelId

/-! ## Data bridges: `WenCone.equiv_preserves_safety` -/

namespace EquivPreservesSafety

open WenCone.equiv_preserves_safety

theorem eqIff {α : Sort u} (a b : α) : DaoliKernelV2Export.Eq α a b ↔ a = b :=
  ⟨fun h => DaoliKernelV2Export.Eq.rec (motive := fun x _ => a = x) (Eq.refl a) h,
   fun h => Eq.rec (motive := fun x _ => DaoliKernelV2Export.Eq α a x)
     (DaoliKernelV2Export.Eq.refl α a) h⟩

theorem andIff (a b : Prop) : DaoliKernelV2Export.And a b ↔ (a ∧ b) :=
  ⟨fun h => DaoliKernelV2Export.And.rec (motive := fun _ => a ∧ b) (fun x y => And.intro x y) h,
   fun h => And.rec (motive := fun _ => DaoliKernelV2Export.And a b)
     (fun x y => DaoliKernelV2Export.And.intro a b x y) h⟩

def dataBridges : List (Lean.Name × Lean.Name × Lean.Name) := [
  (``DaoliKernelV2Export.Eq, ``Eq, ``eqIff),
  (``DaoliKernelV2Export.And, ``And, ``andIff)]

end EquivPreservesSafety

/-! ## Data bridges: `WenCone.monoid_orbit_refl` and `WenCone.monoid_orbit_trans` -/

namespace MonoidOrbitRefl

open WenCone.monoid_orbit_refl

theorem eqIff {α : Sort u} (a b : α) : DaoliKernelV2Export.Eq α a b ↔ a = b :=
  ⟨fun h => DaoliKernelV2Export.Eq.rec (motive := fun x _ => a = x) (Eq.refl a) h,
   fun h => Eq.rec (motive := fun x _ => DaoliKernelV2Export.Eq α a x)
     (DaoliKernelV2Export.Eq.refl α a) h⟩

theorem andIff (a b : Prop) : DaoliKernelV2Export.And a b ↔ (a ∧ b) :=
  ⟨fun h => DaoliKernelV2Export.And.rec (motive := fun _ => a ∧ b) (fun x y => And.intro x y) h,
   fun h => And.rec (motive := fun _ => DaoliKernelV2Export.And a b)
     (fun x y => DaoliKernelV2Export.And.intro a b x y) h⟩

theorem existsIff {α : Sort u} (p : α → Prop) : DaoliKernelV2Export.Exists α p ↔ ∃ x, p x :=
  ⟨fun h => DaoliKernelV2Export.Exists.rec (motive := fun _ => ∃ x, p x)
     (fun x hx => Exists.intro x hx) h,
   fun h => Exists.rec (motive := fun _ => DaoliKernelV2Export.Exists α p)
     (fun x hx => DaoliKernelV2Export.Exists.intro α p x hx) h⟩

def dataBridges : List (Lean.Name × Lean.Name × Lean.Name) := [
  (``DaoliKernelV2Export.Eq, ``Eq, ``eqIff),
  (``DaoliKernelV2Export.And, ``And, ``andIff),
  (``DaoliKernelV2Export.Exists, ``Exists, ``existsIff)]

end MonoidOrbitRefl

namespace MonoidOrbitTrans

open WenCone.monoid_orbit_trans

theorem eqIff {α : Sort u} (a b : α) : DaoliKernelV2Export.Eq α a b ↔ a = b :=
  ⟨fun h => DaoliKernelV2Export.Eq.rec (motive := fun x _ => a = x) (Eq.refl a) h,
   fun h => Eq.rec (motive := fun x _ => DaoliKernelV2Export.Eq α a x)
     (DaoliKernelV2Export.Eq.refl α a) h⟩

theorem andIff (a b : Prop) : DaoliKernelV2Export.And a b ↔ (a ∧ b) :=
  ⟨fun h => DaoliKernelV2Export.And.rec (motive := fun _ => a ∧ b) (fun x y => And.intro x y) h,
   fun h => And.rec (motive := fun _ => DaoliKernelV2Export.And a b)
     (fun x y => DaoliKernelV2Export.And.intro a b x y) h⟩

theorem existsIff {α : Sort u} (p : α → Prop) : DaoliKernelV2Export.Exists α p ↔ ∃ x, p x :=
  ⟨fun h => DaoliKernelV2Export.Exists.rec (motive := fun _ => ∃ x, p x)
     (fun x hx => Exists.intro x hx) h,
   fun h => Exists.rec (motive := fun _ => DaoliKernelV2Export.Exists α p)
     (fun x hx => DaoliKernelV2Export.Exists.intro α p x hx) h⟩

def dataBridges : List (Lean.Name × Lean.Name × Lean.Name) := [
  (``DaoliKernelV2Export.Eq, ``Eq, ``eqIff),
  (``DaoliKernelV2Export.And, ``And, ``andIff),
  (``DaoliKernelV2Export.Exists, ``Exists, ``existsIff)]

end MonoidOrbitTrans

/-! ## Strict anti-cheating guard (`WenBridges.General.Guard`) -/

namespace Guard

open Lean Meta

structure SideEntry where
  sort : String
  index : Nat
  name : String
  entry : Lean.Name

structure CSide where
  sort : String
  index : Nat
  name : String
  entry : Lean.Name := .anonymous
  glue : Lean.Name := .anonymous

def CSide.side (e : CSide) : SideEntry := ⟨e.sort, e.index, e.name, e.entry⟩

structure Spec where
  id : String
  wenZh : String
  wenEn : String
  wenUnit : String
  wenFile : String
  wenThm : Lean.Name
  daoThm : Lean.Name
  daoFile : String
  wenStatement : Lean.Name
  daoStatement : Lean.Name
  wenStatementIsExport : Lean.Name
  daoStatementIsDao : Lean.Name
  dataBridges : List (Lean.Name × Lean.Name × Lean.Name)
  helpers : List Lean.Name
  wenFromDao : Lean.Name
  daoFromWen : Lean.Name := .anonymous
  grade : String := "c"
  relation : String := "instance"
  specialised : String := ""
  wenSide : List CSide := []
  daoSide : List CSide := []

def sideName (wen : Bool) : String := if wen then "Wen" else "Dao"

def jstr (s : String) : Json := .str s
def jname (n : Lean.Name) : Json := .str n.toString

/-- Every constant reachable from `start` through types and values (transitively). -/
partial def reach (env : Environment) (start : Lean.Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo : Array Lean.Name := #[start]
  while todo.size > 0 do
    let c := todo.back!
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    if let some ci := env.find? c then
      for d in ci.getUsedConstantsAsSet do
        if !seen.contains d then todo := todo.push d
  return seen

/-- Theorems allowed in guarded glue/equivalences/helpers: those in the bridge file being compiled,
those in `WenBridges.General.Common`, and structure projections. -/
def allowedTheorem (env : Environment) (c : Lean.Name) : Bool :=
  match env.getModuleIdxFor? c with
  | none => true
  | some idx => env.header.moduleNames[idx.toNat]! == `WenBridges.General.Common || env.isProjectionFn c

def bridgeAuthored (env : Environment) (c : Lean.Name) : Bool :=
  match env.getModuleIdxFor? c with
  | none => true
  | some idx => env.header.moduleNames[idx.toNat]! == `WenBridges.General.Common

partial def canon : Expr → Expr
  | .forallE _ d b _ => .forallE `x (canon d) (canon b) .default
  | .lam _ d b _ => .lam `x (canon d) (canon b) .default
  | .app f a => .app (canon f) (canon a)
  | .mdata _ e => canon e
  | .letE _ t v b nd => .letE `x (canon t) (canon v) (canon b) nd
  | .proj s i e => .proj s i (canon e)
  | e => e

def isPremise (e : Expr) : MetaM Bool := do isProp (← inferType e)

def argPositions (what : String) (xs : Array Expr) (e : Expr) : MetaM (Array Nat) := do
  let mut out := #[]
  for a in e.getAppArgs do
    match xs.findIdx? (· == a) with
    | some k => out := out.push k
    | none => throwError "general bridge guard: {what}: argument {a} is not a variable of the telescope"
  return out

def checkStatement (wen : Bool) (stmt thm : Lean.Name) (entries : List SideEntry)
    (names : List Lean.Name) (ownPrefix : Lean.Name) : MetaM (List (Nat × Array Nat)) := do
  let env ← getEnv
  let side := sideName wen
  let some sci := env.find? stmt | throwError "general bridge guard: {stmt} not found"
  let some tci := env.find? thm | throwError "general bridge guard: {thm} not found"
  let some sv := sci.value? | throwError "general bridge guard: {stmt} is not a definition"
  unless sci.levelParams.length == tci.levelParams.length do
    throwError "general bridge guard: {stmt} and {thm} have different universe arity"
  let tty := tci.type.instantiateLevelParams tci.levelParams (sci.levelParams.map Level.param)
  let expanded ← deltaExpand sv (fun c => ownPrefix.isPrefixOf c)
  unless canon expanded == canon tty do
    throwError "general bridge guard: restated {stmt} is not the type of {thm}{indentExpr expanded}\nvs{indentExpr tty}"
  for e in entries do
    unless e.sort == "carrier" || e.sort == "premise" || e.sort == "conclusion" do
      throwError "general bridge guard: unknown entry sort {e.sort}"
    if e.sort != "carrier" && (e.entry.isAnonymous || (env.find? e.entry).isNone) then
      throwError "general bridge guard: {side} {e.sort} {e.name} has no restated entry predicate"
  forallTelescope sv fun xs concl => do
    let n := xs.size
    unless entries.length == n + 1 do
      throwError "general bridge guard: {side}: {entries.length} entries for {n} binders and a conclusion"
    let mut out := []
    for i in [0:n] do
      let es := entries.filter (·.index == i)
      let some e := es.head? | throwError "general bridge guard: {side} binder #{i} has no entry"
      unless es.length == 1 do
        throwError "general bridge guard: {side} binder #{i} has {es.length} entries"
      let prem ← isPremise xs[i]!
      unless (e.sort == "premise") == prem && e.sort != "conclusion" do
        throwError "general bridge guard: {side} entry {e.name} at #{i} is recorded as {e.sort}, binder is {if prem then "a premise" else "a carrier"}"
      unless names[i]?.map (·.toString) == some e.name do
        throwError "general bridge guard: {side} entry #{i} is named {e.name}, binder is {names[i]?}"
      if prem then
        let ty ← inferType xs[i]!
        unless ty.getAppFn.isConstOf e.entry do
          throwError "general bridge guard: {side} premise #{i} of {stmt} is not {e.entry}"
        out := out ++ [(i, ← argPositions s!"{side} premise #{i}" xs ty)]
    let some ce := entries.find? (·.sort == "conclusion")
      | throwError "general bridge guard: {side}: no conclusion entry"
    unless ce.index == n do
      throwError "general bridge guard: {side} conclusion index is {ce.index}, telescope has {n} binders"
    unless concl.getAppFn.isConstOf ce.entry do
      throwError "general bridge guard: conclusion of {stmt} is not {ce.entry}"
    out := out ++ [(n, ← argPositions s!"{side} conclusion" xs concl)]
    return out

def checkTransport (n stmt avoid : Lean.Name) (uses : List Lean.Name) : MetaM Unit := do
  let env ← getEnv
  let some ci := env.find? n | throwError "general bridge guard: {n} not found"
  unless ci matches .thmInfo _ do throwError "general bridge guard: {n} is not a theorem"
  unless ci.type.isConstOf stmt do throwError "general bridge guard: {n} does not state {stmt}"
  let r := reach env n
  for u in uses do
    unless r.contains u do throwError "general bridge guard: transport {n} does not use {u}"
  if r.contains avoid then throwError "general bridge guard: transport {n} reaches {avoid}"

partial def vocabulary (env : Environment) (thms : List Lean.Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo : Array Lean.Name := #[]
  for t in thms do
    if let some ci := env.find? t then
      for d in ci.type.getUsedConstants do todo := todo.push d
  while todo.size > 0 do
    let c := todo.back!
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    if let some ci := env.find? c then
      for d in ci.getUsedConstantsAsSet do
        if !seen.contains d then todo := todo.push d
      if let .inductInfo ii := ci then
        for k in ii.ctors do
          if !seen.contains k then todo := todo.push k
  return seen

def checkGuardedReach (guarded : List Lean.Name) (wenThm daoThm : Lean.Name) (what : String) :
    MetaM (Array Lean.Name) := do
  let env ← getEnv
  let vocab := vocabulary env [wenThm, daoThm]
  let mut viaVocab : NameSet := {}
  for n in guarded do
    let r := reach env n
    for bad in [wenThm, daoThm] do
      if r.contains bad then
        throwError "general bridge guard: {n} reaches {bad}; {what} must not use either theorem"
    for c in r do
      if bridgeAuthored env c then
        if let some ci := env.find? c then
          for d in ci.getUsedConstantsAsSet do
            if let some (.thmInfo _) := env.find? d then
              unless allowedTheorem env d do
                throwError "general bridge guard: {c} (reached from {n}) cites theorem {d}, declared outside this bridge and WenBridges.General.Common"
      if let some (.thmInfo _) := env.find? c then
        unless allowedTheorem env c do
          if vocab.contains c then viaVocab := viaVocab.insert c
          else
            throwError "general bridge guard: {n} reaches theorem {c}, declared outside this bridge and WenBridges.General.Common"
  return viaVocab.toArray.qsort (·.toString < ·.toString)

def checkAxioms (names : List Lean.Name) : MetaM (Array Json) := do
  let mut axJson := #[]
  for n in names do
    let ax ← collectAxioms n
    unless ax.isEmpty do
      throwError "general bridge guard: {n} depends on axioms {ax}"
    axJson := axJson.push (Json.mkObj [("theorem", jname n), ("axioms", .arr #[])])
  return axJson

def openAgainst (what : String) (ty : Expr) (xs : Array Expr) : MetaM Expr := do
  let mut t := ty
  for x in xs do
    match t.consumeMData with
    | .forallE _ d b _ =>
      let xt ← inferType x
      unless canon d == canon xt do
        throwError "general bridge guard: {what}: binder type{indentExpr d}\nis not the Wen statement's{indentExpr xt}"
      t := b.instantiate1 x
    | _ => throwError "general bridge guard: {what} has fewer binders than the Wen statement"
  return t

def checkConclusionGlueNonVacuous (glue : Lean.Name) (n : Nat) : MetaM (Array String) := do
  let some ci := (← getEnv).find? glue | throwError "general bridge guard: {glue} not found"
  let some v := ci.value? (allowOpaque := true) | throwError "general bridge guard: {glue} has no value"
  forallTelescope ci.type fun ys _ => do
    unless ys.size == n + 1 do
      throwError "general bridge guard: conclusion glue {glue} does not take the Dao conclusion after the Wen telescope"
    let dc := ys[n]!
    let body := (mkAppN v ys).headBeta
    unless body.containsFVar dc.fvarId! do
      throwError "general bridge guard: conclusion glue {glue} does not use the Dao conclusion (vacuous)"
    let mut used := #[]
    for i in [0:n] do
      if (← isPremise ys[i]!) && body.containsFVar ys[i]!.fvarId! then
        used := used.push s!"#{i}"
    return used

def run (s : Spec) (ownPrefix : Lean.Name) : MetaM Unit := do
  unless s.grade == "c" do
    throwError "general bridge guard: currently only grade c (with optional bidirectional daoFromWen) is configured; got {s.grade}"
  unless s.relation == "instance" || s.relation == "weakening" do
    throwError "general bridge guard: relation must be instance or weakening, not {s.relation}"
  if s.specialised.isEmpty then
    throwError "general bridge guard: must record what was specialised"
  let env ← getEnv
  let some dci := env.find? s.daoThm | throwError "general bridge guard: {s.daoThm} not found"
  let some wsci := env.find? s.wenStatement | throwError "general bridge guard: {s.wenStatement} not found"
  let some wsv := wsci.value? | throwError "general bridge guard: {s.wenStatement} is not a definition"
  let _wenPat ← checkStatement true s.wenStatement s.wenThm (s.wenSide.map (·.side))
    wsv.getForallBinderNames ownPrefix
  let daoPat ← checkStatement false s.daoStatement s.daoThm (s.daoSide.map (·.side))
    dci.type.getForallBinderNames ownPrefix
  for (stmt, thm, n) in [(s.wenStatement, s.wenThm, s.wenStatementIsExport),
                         (s.daoStatement, s.daoThm, s.daoStatementIsDao)] do
    let some ci := env.find? n | throwError "general bridge guard: {n} not found"
    unless ci.type.isConstOf stmt do throwError "general bridge guard: {n} does not state {stmt}"
    let some v := ci.value? (allowOpaque := true) | throwError "general bridge guard: {n} has no value"
    unless v.getAppFn.isConstOf thm && v.getAppNumArgs == 0 do
      throwError "general bridge guard: {n} is not the bare constant {thm}"
  for e in s.wenSide do
    unless e.glue.isAnonymous do
      throwError "general bridge guard: Wen entry {e.name} carries glue; glue is Dao-side"
  for e in s.daoSide do
    if e.glue.isAnonymous then
      throwError "general bridge guard: Dao entry {e.name} has no substitution or glue"
  let sigmas := (s.daoSide.filter (·.sort == "carrier")).map (·.glue)
  let premGlue := (s.daoSide.filter (·.sort == "premise")).map (·.glue)
  let some ce := s.daoSide.find? (·.sort == "conclusion")
    | throwError "general bridge guard: no Dao conclusion"
  let lvls := wsci.levelParams.map Level.param
  let isSigma (c : Lean.Name) : Bool := sigmas.contains c
  let mut sigmaJson := #[]
  let sigmaTerms ← forallTelescope wsv fun xs wConcl => do
    let fetch (c : Lean.Name) (kind : String) : MetaM ConstantInfo := do
      let some ci := (← getEnv).find? c | throwError "general bridge guard: {c} not found"
      unless ci.levelParams.length == lvls.length do
        throwError "general bridge guard: {kind} {c} has {ci.levelParams.length} universe parameters, Wen statement has {lvls.length}"
      return ci
    let mut terms : Array (Nat × Expr) := #[]
    for e in s.daoSide.filter (·.sort == "carrier") do
      let ci ← fetch e.glue "substitution"
      unless ci matches .defnInfo _ do
        throwError "general bridge guard: substitution {e.glue} is not a definition"
      let _ ← openAgainst s!"substitution {e.glue}" (ci.type.instantiateLevelParams ci.levelParams lvls) xs
      let some cv := ci.value? | throwError "general bridge guard: substitution {e.glue} has no value"
      let v := (cv.instantiateLevelParams ci.levelParams lvls).beta xs
      terms := terms.push (e.index, ← deltaExpand v isSigma)
    let checkDaoApp (what : String) (app : Expr) (entry : Lean.Name) (daoArgs : Array Nat) :
        MetaM Unit := do
      unless app.getAppFn.isConstOf entry do
        throwError "general bridge guard: {what} does not apply Dao entry {entry}{indentExpr app}"
      let args := app.getAppArgs
      unless args.size == daoArgs.size do
        throwError "general bridge guard: {what} applies {entry} to {args.size} args, Dao statement to {daoArgs.size}"
      for k in [0:args.size] do
        let d := daoArgs[k]!
        let some (_, t) := terms.find? (·.1 == d)
          | throwError "general bridge guard: {what}: Dao binder #{d} is not a carrier with a substitution"
        let a ← deltaExpand args[k]! isSigma
        unless canon a == canon t do
          throwError "general bridge guard: {what}: argument {k} of {entry} is{indentExpr a}\nnot the substitution of Dao binder #{d}{indentExpr t}"
    for e in s.daoSide.filter (·.sort == "premise") do
      let ci ← fetch e.glue "premise glue"
      unless ci matches .thmInfo _ do
        throwError "general bridge guard: premise glue {e.glue} is not a theorem"
      let rest ← openAgainst s!"premise glue {e.glue}" (ci.type.instantiateLevelParams ci.levelParams lvls) xs
      let some (_, da) := daoPat.find? (·.1 == e.index)
        | throwError "general bridge guard: no Dao pattern for {e.name}"
      checkDaoApp s!"premise glue {e.glue}" rest e.entry da
    let ci ← fetch ce.glue "conclusion glue"
    unless ci matches .thmInfo _ do
      throwError "general bridge guard: conclusion glue {ce.glue} is not a theorem"
    let rest ← openAgainst s!"conclusion glue {ce.glue}" (ci.type.instantiateLevelParams ci.levelParams lvls) xs
    match rest.consumeMData with
    | .forallE _ d b _ =>
      if b.hasLooseBVars then
        throwError "general bridge guard: conclusion glue {ce.glue}: conclusion depends on Dao conclusion proof"
      let some (_, da) := daoPat.find? (·.1 == ce.index)
        | throwError "general bridge guard: no Dao conclusion pattern"
      checkDaoApp s!"conclusion glue {ce.glue}" d ce.entry da
      unless canon b == canon wConcl do
        throwError "general bridge guard: conclusion glue {ce.glue} does not conclude Wen conclusion{indentExpr b}\nvs{indentExpr wConcl}"
    | _ => throwError "general bridge guard: conclusion glue {ce.glue} does not take Dao conclusion"
    let mut out := #[]
    for (i, t) in terms do
      out := out.push (i, toString (← ppExpr t))
    return out
  for e in s.daoSide.filter (·.sort == "carrier") do
    let term := ((sigmaTerms.find? (·.1 == e.index)).map (·.2)).getD ""
    sigmaJson := sigmaJson.push <| Json.mkObj [
      ("dao_binder", jstr e.name), ("dao_index", toJson e.index),
      ("substitution", jname e.glue), ("term", jstr term)]
  let n := wsv.getForallBinderNames.length
  let glueUsed ← checkConclusionGlueNonVacuous ce.glue n
  let glue := premGlue ++ [ce.glue]
  let guarded := glue ++ sigmas ++ s.dataBridges.map (·.2.2) ++ s.helpers
  let viaVocab ← checkGuardedReach guarded s.wenThm s.daoThm "the glue/equivalences"
  checkTransport s.wenFromDao s.wenStatement s.wenThm (s.daoThm :: glue ++ sigmas)
  let hasDaoFromWen := !s.daoFromWen.isAnonymous
  if hasDaoFromWen then
    checkTransport s.daoFromWen s.daoStatement s.daoThm [s.wenThm]
  let axTargets := guarded ++ [s.wenFromDao, s.wenStatementIsExport, s.daoStatementIsDao]
    ++ (if hasDaoFromWen then [s.daoFromWen] else [])
  let axJson ← checkAxioms axTargets
  let direction := if hasDaoFromWen then "both" else "wen_from_dao"
  let rec_ := Json.mkObj [
    ("id", jstr s.id),
    ("wen", Json.mkObj [
      ("name_zh", jstr s.wenZh), ("name_en", jstr s.wenEn), ("unit", jstr s.wenUnit),
      ("file", jstr s.wenFile), ("exported_as", jname s.wenThm)]),
    ("dao", Json.mkObj [("name", jname s.daoThm), ("file", jstr s.daoFile)]),
    ("correspondence", Json.mkObj [
      ("grade", jstr s.grade), ("relation", jstr s.relation),
      ("direction", jstr direction), ("specialised", jstr s.specialised),
      ("substitution", .arr sigmaJson)]),
    ("bridge_theorems", Json.mkObj [
      ("1_data_bridges", .arr (s.dataBridges.toArray.map fun (w, d, t) =>
        Json.mkObj [("wen", jname w), ("lean_or_dao", jname d), ("theorem", jname t)])),
      ("1_helpers", .arr (s.helpers.toArray.map jname)),
      ("2_wen_statement", jname s.wenStatement),
      ("2_wen_statement_is_the_export", jname s.wenStatementIsExport),
      ("3_dao_statement", jname s.daoStatement),
      ("3_dao_statement_is_dao", jname s.daoStatementIsDao),
      ("4_substitution", .arr (sigmas.toArray.map jname)),
      ("4_premise_glue", .arr (premGlue.toArray.map jname)),
      ("4_conclusion_glue", jname ce.glue),
      ("5_transports", Json.mkObj [
        ("dao_from_wen", if hasDaoFromWen then jname s.daoFromWen else .null),
        ("wen_from_dao", jname s.wenFromDao)])]),
    ("guard", Json.mkObj [
      ("statements_match_theorem_types", .bool true),
      ("entries_match_both_telescopes", .bool true),
      ("glue_types_match_substitution_and_entries", .bool true),
      ("conclusion_glue_uses_dao_conclusion", .bool true),
      ("conclusion_glue_wen_premises_used", .arr (glueUsed.map jstr)),
      ("transport_states_wen_statement_and_uses_dao_theorem", .bool true),
      ("bidirectional_dao_from_wen_checked", .bool hasDaoFromWen),
      ("glue_reaches_no_outside_theorem", .bool true),
      ("outside_theorems_reached_only_through_the_statements_vocabulary", .arr (viaVocab.map jname))]),
    ("axioms", .arr axJson)]
  if let some dir ← IO.getEnv "WEN_GENERAL_BRIDGES_REPORT_DIR" then
    IO.FS.writeFile (System.FilePath.mk dir / s!"{s.id}.json") (rec_.pretty ++ "\n")
  IO.println s!"general bridge {s.id}: guard passed (grade {s.grade}, {s.relation}, direction {direction})"

end Guard

end WenBridges.General
