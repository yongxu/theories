import WenBridges.General.Common

/-!
# General Bridge: `group_dynamics_bridge.gwen` ↔ `Dao.Core.Structure.TransformDynamicsBridge`

Bridges `等变保活|equiv_preserves_safety` to
`Dao.Core.Structure.TransformDynamicsBridge.viabilityKernelInvariant` (grade `c`, instance:
deterministic one-action `Process X Unit` with `step s () t := t = step s` and trivial action map
`actA _ _ := ()`).

Non-vacuity: `conclusionGlue` derives `Safe (iter_step X step n (act g x))` directly from
`ViabilityKernel P Safe (sys.act g x)` by proving `Reach P (act g x) (iter_step X step n (act g x))`
by structural induction on `WenCone.equiv_preserves_safety.DaoliKernelV2Export.Nat`.
-/

namespace WenBridges.General.TransformInfoBridge

open WenBridges.General
open WenBridges.General.EquivPreservesSafety
open WenCone.equiv_preserves_safety

universe u v w

namespace EquivPreservesSafetyBridge

namespace WenEntry

def hGA (G : Type u) (X : Type v) (mul : G → G → G) (e : G) (inv : G → G)
    (act : G → X → X) : Prop :=
  DaoliKernelV2Export.GroupAction G X mul e inv act

def hEqv (G : Type u) (X : Type v) (act : G → X → X) (step : X → X) : Prop :=
  DaoliKernelV2Export.Equivariant G X X act act step

def hInv (G : Type u) (X : Type v) (act : G → X → X) (Safe : X → Prop) : Prop :=
  DaoliKernelV2Export.GInvariant G X act Safe

def hPres (X : Type v) (step : X → X) (Safe : X → Prop) : Prop :=
  DaoliKernelV2Export.StepPreserves X step Safe

def hSafeX (Safe : X → Prop) (x : X) : Prop :=
  Safe x

def conclusion (X : Type v) (act : G → X → X) (step : X → X) (Safe : X → Prop)
    (x : X) (g : G) (n : DaoliKernelV2Export.Nat) : Prop :=
  Safe (DaoliKernelV2Export.iter_step X step n (act g x))

end WenEntry

set_option linter.unusedVariables false in
def WenStatement.{w1, w2} : Prop :=
  ∀ (G : Type w1) (X : Type w2)
    (mul : G → G → G) (e : G) (inv : G → G) (act : G → X → X)
    (hGA : WenEntry.hGA G X mul e inv act)
    (step : X → X) (Safe : X → Prop)
    (hEqv : WenEntry.hEqv G X act step)
    (hInv : WenEntry.hInv G X act Safe)
    (hPres : WenEntry.hPres X step Safe)
    (x : X) (hx : WenEntry.hSafeX Safe x) (g : G) (n : DaoliKernelV2Export.Nat),
    WenEntry.conclusion X act step Safe x g n

theorem wenStatementIsExport : WenStatement.{u, v} :=
  @DaoliKernelV2Export.equiv_preserves_safety

namespace DaoEntry

def hEqv {G : Type u} {S : Type v} {A : Type w}
    (sys : Dao.Core.Structure.GroupFactorization.CarrierGroupSys G S)
    (actA : G → A → A) (P : Dao.Core.Kernel.Unfolding.Process S A) : Prop :=
  Dao.Core.Structure.TransformDynamicsBridge.StepEquivariant sys actA P

def hGuard {G : Type u} {S : Type v}
    (sys : Dao.Core.Structure.GroupFactorization.CarrierGroupSys G S)
    (guard : S → Prop) : Prop :=
  Dao.Core.Structure.TransformDynamicsBridge.GuardInvariant sys guard

def conclusion {G : Type u} {S : Type v} {A : Type w}
    (sys : Dao.Core.Structure.GroupFactorization.CarrierGroupSys G S)
    (P : Dao.Core.Kernel.Unfolding.Process S A) (guard : S → Prop) : Prop :=
  Dao.Core.Structure.TransformDynamicsBridge.GuardInvariant sys
    (Dao.Core.Kernel.Fixpoint.ViabilityKernel P guard)

end DaoEntry

def DaoStatement.{w1, w2, w3} : Prop :=
  ∀ {G : Type w1} {S : Type w2} {A : Type w3}
    {sys : Dao.Core.Structure.GroupFactorization.CarrierGroupSys G S}
    {actA : G → A → A} {P : Dao.Core.Kernel.Unfolding.Process S A}
    {guard : S → Prop},
    DaoEntry.hEqv sys actA P →
    DaoEntry.hGuard sys guard →
    DaoEntry.conclusion sys P guard

theorem daoStatementIsDao : DaoStatement.{u, v, w} :=
  @Dao.Core.Structure.TransformDynamicsBridge.viabilityKernelInvariant.{u, v, w}

/-! ### Helper: unpack `Wen.GroupAction` into `CarrierGroupSys` and lift `iter_step` to `Reach` -/

def detProc (X : Type v) (step : X → X) : Dao.Core.Kernel.Unfolding.Process X Unit where
  step s _ t := t = step s

def mkSys (G : Type u) (X : Type v)
    (mul : G → G → G) (e : G) (inv : G → G) (act : G → X → X)
    (hGA : WenEntry.hGA G X mul e inv act) :
    Dao.Core.Structure.GroupFactorization.CarrierGroupSys G X :=
  let hPair := (andIff _ _).mp hGA
  let hG1 := (andIff _ _).mp hPair.1
  let hG2 := (andIff _ _).mp hG1.2
  let hG3 := (andIff _ _).mp hG2.2
  let hG4 := (andIff _ _).mp hG3.2
  let hA := (andIff _ _).mp hPair.2
  { grp := {
      mul := mul
      one := e
      inv := inv
      mulAssoc := fun a b c => (eqIff _ _).mp (hG1.1 a b c)
      oneMul := fun a => (eqIff _ _).mp (hG2.1 a)
      mulOne := fun a => (eqIff _ _).mp (hG3.1 a)
      invMul := fun a => (eqIff _ _).mp (hG4.1 a)
      mulInv := fun a => (eqIff _ _).mp (hG4.2 a) }
    act := act
    actOne := fun s => (eqIff _ _).mp (hA.1 s)
    actMul := fun g h s => (eqIff _ _).mp (hA.2 g h s) }

theorem traceSnoc (X : Type v) (step : X → X) {s m t : X} {as : List Unit}
    (hTr : Dao.Core.Kernel.Unfolding.Trace (detProc X step) s as m)
    (hLast : (detProc X step).step m () t) :
    ∃ bs, Dao.Core.Kernel.Unfolding.Trace (detProc X step) s bs t :=
  Dao.Core.Kernel.Unfolding.Trace.rec
    (motive := fun a _ b _ =>
      ∀ z, (detProc X step).step b () z →
        ∃ bs, Dao.Core.Kernel.Unfolding.Trace (detProc X step) a bs z)
    (fun _s0 z hS => Exists.intro [()] (.cons hS (.nil z)))
    (fun hStep _ ih z hS =>
      Exists.rec (motive := fun _ => _)
        (fun bs hbs => Exists.intro (() :: bs) (.cons hStep hbs))
        (ih z hS))
    hTr t hLast

theorem iterStepReach (X : Type v) (step : X → X) (s : X) :
    ∀ n : DaoliKernelV2Export.Nat,
      Dao.Core.Kernel.Unfolding.Reach (detProc X step) s (DaoliKernelV2Export.iter_step X step n s)
  | .zero => Exists.intro [] (.nil s)
  | .succ k =>
    Exists.rec
      (motive := fun _ => _)
      (fun _as hTr => traceSnoc X step hTr (Eq.refl _))
      (iterStepReach X step s k)

theorem stepPreservesViability (X : Type v) (step : X → X) (Safe : X → Prop)
    (hPres : WenEntry.hPres X step Safe) {x : X} (hx : Safe x) :
    Dao.Core.Kernel.Fixpoint.ViabilityKernel (detProc X step) Safe x :=
  fun _t hReach =>
    Exists.rec
      (motive := fun _ => Safe _t)
      (fun _as hTr =>
        Dao.Core.Kernel.Unfolding.Trace.rec
          (motive := fun a _ b _ => Safe a → Safe b)
          (fun _ hS => hS)
          (fun {_a _m _b _act _rest} hStep _ ih hS =>
            ih (eqSubst (eqSymm hStep) (hPres _ hS)))
          hTr hx)
      hReach

/-! ### Substitutions `σ` and glue theorems -/

section Substitutions
set_option linter.unusedVariables false

def sigmaG (G : Type u) (X : Type v)
    (mul : G → G → G) (e : G) (inv : G → G) (act : G → X → X)
    (hGA : WenEntry.hGA G X mul e inv act)
    (step : X → X) (Safe : X → Prop)
    (hEqv : WenEntry.hEqv G X act step)
    (hInv : WenEntry.hInv G X act Safe)
    (hPres : WenEntry.hPres X step Safe)
    (x : X) (hx : WenEntry.hSafeX Safe x) (g : G) (n : DaoliKernelV2Export.Nat) : Type u := G

def sigmaS (G : Type u) (X : Type v)
    (mul : G → G → G) (e : G) (inv : G → G) (act : G → X → X)
    (hGA : WenEntry.hGA G X mul e inv act)
    (step : X → X) (Safe : X → Prop)
    (hEqv : WenEntry.hEqv G X act step)
    (hInv : WenEntry.hInv G X act Safe)
    (hPres : WenEntry.hPres X step Safe)
    (x : X) (hx : WenEntry.hSafeX Safe x) (g : G) (n : DaoliKernelV2Export.Nat) : Type v := X

def sigmaA (G : Type u) (X : Type v)
    (mul : G → G → G) (e : G) (inv : G → G) (act : G → X → X)
    (hGA : WenEntry.hGA G X mul e inv act)
    (step : X → X) (Safe : X → Prop)
    (hEqv : WenEntry.hEqv G X act step)
    (hInv : WenEntry.hInv G X act Safe)
    (hPres : WenEntry.hPres X step Safe)
    (x : X) (hx : WenEntry.hSafeX Safe x) (g : G) (n : DaoliKernelV2Export.Nat) : Type 0 := Unit

def sigmaSys (G : Type u) (X : Type v)
    (mul : G → G → G) (e : G) (inv : G → G) (act : G → X → X)
    (hGA : WenEntry.hGA G X mul e inv act)
    (step : X → X) (Safe : X → Prop)
    (hEqv : WenEntry.hEqv G X act step)
    (hInv : WenEntry.hInv G X act Safe)
    (hPres : WenEntry.hPres X step Safe)
    (x : X) (hx : WenEntry.hSafeX Safe x) (g : G) (n : DaoliKernelV2Export.Nat) :
    Dao.Core.Structure.GroupFactorization.CarrierGroupSys G X :=
  mkSys G X mul e inv act hGA

def sigmaActA (G : Type u) (X : Type v)
    (mul : G → G → G) (e : G) (inv : G → G) (act : G → X → X)
    (hGA : WenEntry.hGA G X mul e inv act)
    (step : X → X) (Safe : X → Prop)
    (hEqv : WenEntry.hEqv G X act step)
    (hInv : WenEntry.hInv G X act Safe)
    (hPres : WenEntry.hPres X step Safe)
    (x : X) (hx : WenEntry.hSafeX Safe x) (g : G) (n : DaoliKernelV2Export.Nat) :
    G → Unit → Unit :=
  fun _ _ => ()

def sigmaP (G : Type u) (X : Type v)
    (mul : G → G → G) (e : G) (inv : G → G) (act : G → X → X)
    (hGA : WenEntry.hGA G X mul e inv act)
    (step : X → X) (Safe : X → Prop)
    (hEqv : WenEntry.hEqv G X act step)
    (hInv : WenEntry.hInv G X act Safe)
    (hPres : WenEntry.hPres X step Safe)
    (x : X) (hx : WenEntry.hSafeX Safe x) (g : G) (n : DaoliKernelV2Export.Nat) :
    Dao.Core.Kernel.Unfolding.Process X Unit :=
  detProc X step

def sigmaGuard (G : Type u) (X : Type v)
    (mul : G → G → G) (e : G) (inv : G → G) (act : G → X → X)
    (hGA : WenEntry.hGA G X mul e inv act)
    (step : X → X) (Safe : X → Prop)
    (hEqv : WenEntry.hEqv G X act step)
    (hInv : WenEntry.hInv G X act Safe)
    (hPres : WenEntry.hPres X step Safe)
    (x : X) (hx : WenEntry.hSafeX Safe x) (g : G) (n : DaoliKernelV2Export.Nat) : X → Prop :=
  Safe

theorem hEqvGlue (G : Type u) (X : Type v)
    (mul : G → G → G) (e : G) (inv : G → G) (act : G → X → X)
    (hGA : WenEntry.hGA G X mul e inv act)
    (step : X → X) (Safe : X → Prop)
    (hEqv : WenEntry.hEqv G X act step)
    (hInv : WenEntry.hInv G X act Safe)
    (hPres : WenEntry.hPres X step Safe)
    (x : X) (hx : WenEntry.hSafeX Safe x) (g : G) (n : DaoliKernelV2Export.Nat) :
    DaoEntry.hEqv
      (sigmaSys G X mul e inv act hGA step Safe hEqv hInv hPres x hx g n)
      (sigmaActA G X mul e inv act hGA step Safe hEqv hInv hPres x hx g n)
      (sigmaP G X mul e inv act hGA step Safe hEqv hInv hPres x hx g n) :=
  fun g' s _a t hStep =>
    eqTrans (eqCongrArg (act g') hStep) (eqSymm ((eqIff _ _).mp (hEqv g' s)))

theorem hGuardGlue (G : Type u) (X : Type v)
    (mul : G → G → G) (e : G) (inv : G → G) (act : G → X → X)
    (hGA : WenEntry.hGA G X mul e inv act)
    (step : X → X) (Safe : X → Prop)
    (hEqv : WenEntry.hEqv G X act step)
    (hInv : WenEntry.hInv G X act Safe)
    (hPres : WenEntry.hPres X step Safe)
    (x : X) (hx : WenEntry.hSafeX Safe x) (g : G) (n : DaoliKernelV2Export.Nat) :
    DaoEntry.hGuard
      (sigmaSys G X mul e inv act hGA step Safe hEqv hInv hPres x hx g n)
      (sigmaGuard G X mul e inv act hGA step Safe hEqv hInv hPres x hx g n) :=
  fun g' s hs => hInv g' s hs

theorem conclusionGlue (G : Type u) (X : Type v)
    (mul : G → G → G) (e : G) (inv : G → G) (act : G → X → X)
    (hGA : WenEntry.hGA G X mul e inv act)
    (step : X → X) (Safe : X → Prop)
    (hEqv : WenEntry.hEqv G X act step)
    (hInv : WenEntry.hInv G X act Safe)
    (hPres : WenEntry.hPres X step Safe)
    (x : X) (hx : WenEntry.hSafeX Safe x) (g : G) (n : DaoliKernelV2Export.Nat)
    (hDao : DaoEntry.conclusion
      (sigmaSys G X mul e inv act hGA step Safe hEqv hInv hPres x hx g n)
      (sigmaP G X mul e inv act hGA step Safe hEqv hInv hPres x hx g n)
      (sigmaGuard G X mul e inv act hGA step Safe hEqv hInv hPres x hx g n)) :
    WenEntry.conclusion X act step Safe x g n :=
  let hViabX := stepPreservesViability X step Safe hPres hx
  let hViabGX := hDao g x hViabX
  hViabGX _ (iterStepReach X step (act g x) n)

end Substitutions

theorem wenFromDao : WenStatement.{u, v} :=
  fun G X mul e inv act hGA step Safe hEqv hInv hPres x hx g n =>
    conclusionGlue G X mul e inv act hGA step Safe hEqv hInv hPres x hx g n
      (@Dao.Core.Structure.TransformDynamicsBridge.viabilityKernelInvariant
        (sigmaG G X mul e inv act hGA step Safe hEqv hInv hPres x hx g n)
        (sigmaS G X mul e inv act hGA step Safe hEqv hInv hPres x hx g n)
        (sigmaA G X mul e inv act hGA step Safe hEqv hInv hPres x hx g n)
        (sigmaSys G X mul e inv act hGA step Safe hEqv hInv hPres x hx g n)
        (sigmaActA G X mul e inv act hGA step Safe hEqv hInv hPres x hx g n)
        (sigmaP G X mul e inv act hGA step Safe hEqv hInv hPres x hx g n)
        (sigmaGuard G X mul e inv act hGA step Safe hEqv hInv hPres x hx g n)
        (hEqvGlue G X mul e inv act hGA step Safe hEqv hInv hPres x hx g n)
        (hGuardGlue G X mul e inv act hGA step Safe hEqv hInv hPres x hx g n))

def spec : Guard.Spec where
  id := "equiv_preserves_safety"
  wenZh := "等变保活"
  wenEn := "equiv_preserves_safety"
  wenUnit := "DAO-GROUP-DYNAMICS-BRIDGE"
  wenFile := "wen/examples/general/group_dynamics_bridge.gwen"
  wenThm := ``DaoliKernelV2Export.equiv_preserves_safety
  daoThm := ``Dao.Core.Structure.TransformDynamicsBridge.viabilityKernelInvariant
  daoFile := "formal/Dao/Core/Structure/TransformDynamicsBridge.lean"
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  dataBridges := EquivPreservesSafety.dataBridges
  helpers := [``eqSymm, ``eqTrans, ``eqCongrArg, ``eqSubst,
    ``detProc, ``mkSys, ``traceSnoc, ``iterStepReach, ``stepPreservesViability]
  wenFromDao := ``wenFromDao
  grade := "c"
  relation := "instance"
  specialised := "deterministic one-action Process X Unit from step, CarrierGroupSys from GroupAction; iter_step embedded as Reach"
  wenSide := [
    { sort := "carrier", index := 0, name := "G" },
    { sort := "carrier", index := 1, name := "X" },
    { sort := "carrier", index := 2, name := "mul" },
    { sort := "carrier", index := 3, name := "e" },
    { sort := "carrier", index := 4, name := "inv" },
    { sort := "carrier", index := 5, name := "act" },
    { sort := "premise", index := 6, name := "hGA", entry := ``WenEntry.hGA },
    { sort := "carrier", index := 7, name := "step" },
    { sort := "carrier", index := 8, name := "Safe" },
    { sort := "premise", index := 9, name := "hEqv", entry := ``WenEntry.hEqv },
    { sort := "premise", index := 10, name := "hInv", entry := ``WenEntry.hInv },
    { sort := "premise", index := 11, name := "hPres", entry := ``WenEntry.hPres },
    { sort := "carrier", index := 12, name := "x" },
    { sort := "premise", index := 13, name := "hx", entry := ``WenEntry.hSafeX },
    { sort := "carrier", index := 14, name := "g" },
    { sort := "carrier", index := 15, name := "n" },
    { sort := "conclusion", index := 16, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "carrier", index := 0, name := "G", glue := ``sigmaG },
    { sort := "carrier", index := 1, name := "S", glue := ``sigmaS },
    { sort := "carrier", index := 2, name := "A", glue := ``sigmaA },
    { sort := "carrier", index := 3, name := "sys", glue := ``sigmaSys },
    { sort := "carrier", index := 4, name := "actA", glue := ``sigmaActA },
    { sort := "carrier", index := 5, name := "P", glue := ``sigmaP },
    { sort := "carrier", index := 6, name := "guard", glue := ``sigmaGuard },
    { sort := "premise", index := 7, name := "hEqv", entry := ``DaoEntry.hEqv, glue := ``hEqvGlue },
    { sort := "premise", index := 8, name := "hGuard", entry := ``DaoEntry.hGuard, glue := ``hGuardGlue },
    { sort := "conclusion", index := 9, name := "conclusion",
      entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]

#eval Guard.run spec `WenBridges.General.TransformInfoBridge.EquivPreservesSafetyBridge

#print axioms wenStatementIsExport
#print axioms daoStatementIsDao
#print axioms hEqvGlue
#print axioms hGuardGlue
#print axioms conclusionGlue
#print axioms wenFromDao

end EquivPreservesSafetyBridge

end WenBridges.General.TransformInfoBridge
