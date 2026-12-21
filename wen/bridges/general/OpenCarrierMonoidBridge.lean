import WenBridges.General.Common

/-!
# General Bridges: `open_carrier_and_monoid.gwen` ↔ `Dao.Core.Structure.UnifiedDynamicsBus`

Two zero-axiom (`#[]`), bidirectionally transported bridges between the exported pure-`理`
monoid orbit laws and `Dao.Core.Structure.UnifiedDynamicsBus`:
1. `幺轨自反|monoid_orbit_refl` ↔ `Dao.Core.Structure.UnifiedDynamicsBus.monoidReachRefl`
2. `幺轨传递|monoid_orbit_trans` ↔ `Dao.Core.Structure.UnifiedDynamicsBus.monoidReachTrans`
-/

namespace WenBridges.General.OpenCarrierMonoidBridge

open WenBridges.General

universe u v

/-! ## 1. `幺轨自反|monoid_orbit_refl` ↔ `monoidReachRefl` -/

namespace MonoidOrbitReflBridge

open WenBridges.General.MonoidOrbitRefl
open WenCone.monoid_orbit_refl

namespace WenEntry

def hMA (M : Type u) (X : Type v) (mul : M → M → M) (e : M) (act : M → X → X) : Prop :=
  DaoliKernelV2Export.MonoidAction M X mul e act

def conclusion (M : Type u) (X : Type v) (act : M → X → X) (x : X) : Prop :=
  DaoliKernelV2Export.SameOrbit M X act x x

end WenEntry

set_option linter.unusedVariables false in
def WenStatement.{w1, w2} : Prop :=
  ∀ (M : Type w1) (X : Type w2)
    (mul : M → M → M) (e : M) (act : M → X → X)
    (hMA : WenEntry.hMA M X mul e act)
    (x : X),
    WenEntry.conclusion M X act x

theorem wenStatementIsExport : WenStatement.{u, v} :=
  @DaoliKernelV2Export.monoid_orbit_refl

namespace DaoEntry

def conclusion {M : Type u} {S : Type v}
    (ma : Dao.Core.Structure.UnifiedDynamicsBus.MonoidAction M S) (s : S) : Prop :=
  Dao.Core.Structure.UnifiedDynamicsBus.MonoidReach ma s s

end DaoEntry

def DaoStatement.{w1, w2} : Prop :=
  ∀ {M : Type w1} {S : Type w2}
    (ma : Dao.Core.Structure.UnifiedDynamicsBus.MonoidAction M S) (s : S),
    DaoEntry.conclusion ma s

theorem daoStatementIsDao : DaoStatement.{u, v} :=
  @Dao.Core.Structure.UnifiedDynamicsBus.monoidReachRefl

def mkMonoidAction (M : Type u) (X : Type v)
    (mul : M → M → M) (e : M) (act : M → X → X)
    (hMA : WenEntry.hMA M X mul e act) :
    Dao.Core.Structure.UnifiedDynamicsBus.MonoidAction M X :=
  let hPair := (andIff _ _).mp hMA
  let hM1 := (andIff _ _).mp hPair.1
  let hM2 := (andIff _ _).mp hM1.2
  let hA := (andIff _ _).mp hPair.2
  { mon := {
      mul := mul
      one := e
      mulAssoc := fun a b c => (eqIff _ _).mp (hM1.1 a b c)
      oneMul := fun a => (eqIff _ _).mp (hM2.1 a)
      mulOne := fun a => (eqIff _ _).mp (hM2.2 a) }
    act := act
    actOne := fun s => (eqIff _ _).mp (hA.1 s)
    actMul := fun m n s => (eqIff _ _).mp (hA.2 m n s) }

def unpackMonoidAction {M : Type u} {S : Type v}
    (ma : Dao.Core.Structure.UnifiedDynamicsBus.MonoidAction M S) :
    WenEntry.hMA M S ma.mon.mul ma.mon.one ma.act :=
  (andIff _ _).mpr
    ⟨(andIff _ _).mpr
      ⟨fun a b c => (eqIff _ _).mpr (ma.mon.mulAssoc a b c),
       (andIff _ _).mpr
         ⟨fun a => (eqIff _ _).mpr (ma.mon.oneMul a),
          fun a => (eqIff _ _).mpr (ma.mon.mulOne a)⟩⟩,
     (andIff _ _).mpr
      ⟨fun s => (eqIff _ _).mpr (ma.actOne s),
       fun m n s => (eqIff _ _).mpr (ma.actMul m n s)⟩⟩

section Substitutions
set_option linter.unusedVariables false

def sigmaM (M : Type u) (X : Type v) (mul : M → M → M) (e : M) (act : M → X → X)
    (hMA : WenEntry.hMA M X mul e act) (x : X) : Type u := M

def sigmaS (M : Type u) (X : Type v) (mul : M → M → M) (e : M) (act : M → X → X)
    (hMA : WenEntry.hMA M X mul e act) (x : X) : Type v := X

def sigmaMA (M : Type u) (X : Type v) (mul : M → M → M) (e : M) (act : M → X → X)
    (hMA : WenEntry.hMA M X mul e act) (x : X) :
    Dao.Core.Structure.UnifiedDynamicsBus.MonoidAction M X :=
  mkMonoidAction M X mul e act hMA

def sigmaX (M : Type u) (X : Type v) (mul : M → M → M) (e : M) (act : M → X → X)
    (hMA : WenEntry.hMA M X mul e act) (x : X) : X := x

theorem conclusionGlue (M : Type u) (X : Type v) (mul : M → M → M) (e : M) (act : M → X → X)
    (hMA : WenEntry.hMA M X mul e act) (x : X)
    (hDao : DaoEntry.conclusion
      (sigmaMA M X mul e act hMA x)
      (sigmaX M X mul e act hMA x)) :
    WenEntry.conclusion M X act x :=
  Exists.rec
    (motive := fun _ => WenEntry.conclusion M X act x)
    (fun m hm => DaoliKernelV2Export.Exists.intro M _ m ((eqIff _ _).mpr hm))
    hDao

end Substitutions

theorem wenFromDao : WenStatement.{u, v} :=
  fun M X mul e act hMA x =>
    conclusionGlue M X mul e act hMA x
      (@Dao.Core.Structure.UnifiedDynamicsBus.monoidReachRefl
        (sigmaM M X mul e act hMA x)
        (sigmaS M X mul e act hMA x)
        (sigmaMA M X mul e act hMA x)
        (sigmaX M X mul e act hMA x))

theorem daoFromWen : DaoStatement.{u, v} :=
  fun ma s =>
    let hWen := DaoliKernelV2Export.monoid_orbit_refl
      _ _ ma.mon.mul ma.mon.one ma.act (unpackMonoidAction ma) s
    DaoliKernelV2Export.Exists.rec
      (motive := fun _ => DaoEntry.conclusion ma s)
      (fun m hm => Exists.intro m ((eqIff _ _).mp hm))
      hWen

def spec : Guard.Spec where
  id := "monoid_orbit_refl"
  wenZh := "幺轨自反"
  wenEn := "monoid_orbit_refl"
  wenUnit := "DAO-OPEN-CARRIER-AND-MONOID"
  wenFile := "wen/examples/general/open_carrier_and_monoid.gwen"
  wenThm := ``DaoliKernelV2Export.monoid_orbit_refl
  daoThm := ``Dao.Core.Structure.UnifiedDynamicsBus.monoidReachRefl
  daoFile := "formal/Dao/Core/Structure/UnifiedDynamicsBus.lean"
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  dataBridges := MonoidOrbitRefl.dataBridges
  helpers := [``mkMonoidAction, ``unpackMonoidAction]
  wenFromDao := ``wenFromDao
  daoFromWen := ``daoFromWen
  grade := "c"
  relation := "instance"
  specialised := "unpacked Wen MonoidAction hypothesis packaged into Dao MonoidAction structure (bidirectional)"
  wenSide := [
    { sort := "carrier", index := 0, name := "M" },
    { sort := "carrier", index := 1, name := "X" },
    { sort := "carrier", index := 2, name := "mul" },
    { sort := "carrier", index := 3, name := "e" },
    { sort := "carrier", index := 4, name := "act" },
    { sort := "premise", index := 5, name := "hMA", entry := ``WenEntry.hMA },
    { sort := "carrier", index := 6, name := "x" },
    { sort := "conclusion", index := 7, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "carrier", index := 0, name := "M", glue := ``sigmaM },
    { sort := "carrier", index := 1, name := "S", glue := ``sigmaS },
    { sort := "carrier", index := 2, name := "ma", glue := ``sigmaMA },
    { sort := "carrier", index := 3, name := "s", glue := ``sigmaX },
    { sort := "conclusion", index := 4, name := "conclusion",
      entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]

#eval Guard.run spec `WenBridges.General.OpenCarrierMonoidBridge.MonoidOrbitReflBridge

#print axioms wenStatementIsExport
#print axioms daoStatementIsDao
#print axioms conclusionGlue
#print axioms wenFromDao
#print axioms daoFromWen

end MonoidOrbitReflBridge

/-! ## 2. `幺轨传递|monoid_orbit_trans` ↔ `monoidReachTrans` -/

namespace MonoidOrbitTransBridge

open WenBridges.General.MonoidOrbitTrans
open WenCone.monoid_orbit_trans

namespace WenEntry

def hMA (M : Type u) (X : Type v) (mul : M → M → M) (e : M) (act : M → X → X) : Prop :=
  DaoliKernelV2Export.MonoidAction M X mul e act

def hxy (M : Type u) (X : Type v) (act : M → X → X) (x y : X) : Prop :=
  DaoliKernelV2Export.SameOrbit M X act x y

def hyz (M : Type u) (X : Type v) (act : M → X → X) (y z : X) : Prop :=
  DaoliKernelV2Export.SameOrbit M X act y z

def conclusion (M : Type u) (X : Type v) (act : M → X → X) (x z : X) : Prop :=
  DaoliKernelV2Export.SameOrbit M X act x z

end WenEntry

set_option linter.unusedVariables false in
def WenStatement.{w1, w2} : Prop :=
  ∀ (M : Type w1) (X : Type w2)
    (mul : M → M → M) (e : M) (act : M → X → X)
    (hMA : WenEntry.hMA M X mul e act)
    (x y z : X)
    (hxy : WenEntry.hxy M X act x y)
    (hyz : WenEntry.hyz M X act y z),
    WenEntry.conclusion M X act x z

theorem wenStatementIsExport : WenStatement.{u, v} :=
  @DaoliKernelV2Export.monoid_orbit_trans

namespace DaoEntry

def h1 {M : Type u} {S : Type v}
    (ma : Dao.Core.Structure.UnifiedDynamicsBus.MonoidAction M S) (s t : S) : Prop :=
  Dao.Core.Structure.UnifiedDynamicsBus.MonoidReach ma s t

def h2 {M : Type u} {S : Type v}
    (ma : Dao.Core.Structure.UnifiedDynamicsBus.MonoidAction M S) (t u : S) : Prop :=
  Dao.Core.Structure.UnifiedDynamicsBus.MonoidReach ma t u

def conclusion {M : Type u} {S : Type v}
    (ma : Dao.Core.Structure.UnifiedDynamicsBus.MonoidAction M S) (s u : S) : Prop :=
  Dao.Core.Structure.UnifiedDynamicsBus.MonoidReach ma s u

end DaoEntry

def DaoStatement.{w1, w2} : Prop :=
  ∀ {M : Type w1} {S : Type w2}
    (ma : Dao.Core.Structure.UnifiedDynamicsBus.MonoidAction M S)
    {s t u : S},
    DaoEntry.h1 ma s t →
    DaoEntry.h2 ma t u →
    DaoEntry.conclusion ma s u

theorem daoStatementIsDao : DaoStatement.{u, v} :=
  @Dao.Core.Structure.UnifiedDynamicsBus.monoidReachTrans

def mkMonoidAction (M : Type u) (X : Type v)
    (mul : M → M → M) (e : M) (act : M → X → X)
    (hMA : WenEntry.hMA M X mul e act) :
    Dao.Core.Structure.UnifiedDynamicsBus.MonoidAction M X :=
  let hPair := (andIff _ _).mp hMA
  let hM1 := (andIff _ _).mp hPair.1
  let hM2 := (andIff _ _).mp hM1.2
  let hA := (andIff _ _).mp hPair.2
  { mon := {
      mul := mul
      one := e
      mulAssoc := fun a b c => (eqIff _ _).mp (hM1.1 a b c)
      oneMul := fun a => (eqIff _ _).mp (hM2.1 a)
      mulOne := fun a => (eqIff _ _).mp (hM2.2 a) }
    act := act
    actOne := fun s => (eqIff _ _).mp (hA.1 s)
    actMul := fun m n s => (eqIff _ _).mp (hA.2 m n s) }

def unpackMonoidAction {M : Type u} {S : Type v}
    (ma : Dao.Core.Structure.UnifiedDynamicsBus.MonoidAction M S) :
    WenEntry.hMA M S ma.mon.mul ma.mon.one ma.act :=
  (andIff _ _).mpr
    ⟨(andIff _ _).mpr
      ⟨fun a b c => (eqIff _ _).mpr (ma.mon.mulAssoc a b c),
       (andIff _ _).mpr
         ⟨fun a => (eqIff _ _).mpr (ma.mon.oneMul a),
          fun a => (eqIff _ _).mpr (ma.mon.mulOne a)⟩⟩,
     (andIff _ _).mpr
      ⟨fun s => (eqIff _ _).mpr (ma.actOne s),
       fun m n s => (eqIff _ _).mpr (ma.actMul m n s)⟩⟩

section Substitutions
set_option linter.unusedVariables false

def sigmaM (M : Type u) (X : Type v) (mul : M → M → M) (e : M) (act : M → X → X)
    (hMA : WenEntry.hMA M X mul e act) (x y z : X)
    (hxy : WenEntry.hxy M X act x y) (hyz : WenEntry.hyz M X act y z) : Type u := M

def sigmaS (M : Type u) (X : Type v) (mul : M → M → M) (e : M) (act : M → X → X)
    (hMA : WenEntry.hMA M X mul e act) (x y z : X)
    (hxy : WenEntry.hxy M X act x y) (hyz : WenEntry.hyz M X act y z) : Type v := X

def sigmaMA (M : Type u) (X : Type v) (mul : M → M → M) (e : M) (act : M → X → X)
    (hMA : WenEntry.hMA M X mul e act) (x y z : X)
    (hxy : WenEntry.hxy M X act x y) (hyz : WenEntry.hyz M X act y z) :
    Dao.Core.Structure.UnifiedDynamicsBus.MonoidAction M X :=
  mkMonoidAction M X mul e act hMA

def sigmaX (M : Type u) (X : Type v) (mul : M → M → M) (e : M) (act : M → X → X)
    (hMA : WenEntry.hMA M X mul e act) (x y z : X)
    (hxy : WenEntry.hxy M X act x y) (hyz : WenEntry.hyz M X act y z) : X := x

def sigmaY (M : Type u) (X : Type v) (mul : M → M → M) (e : M) (act : M → X → X)
    (hMA : WenEntry.hMA M X mul e act) (x y z : X)
    (hxy : WenEntry.hxy M X act x y) (hyz : WenEntry.hyz M X act y z) : X := y

def sigmaZ (M : Type u) (X : Type v) (mul : M → M → M) (e : M) (act : M → X → X)
    (hMA : WenEntry.hMA M X mul e act) (x y z : X)
    (hxy : WenEntry.hxy M X act x y) (hyz : WenEntry.hyz M X act y z) : X := z

theorem h1Glue (M : Type u) (X : Type v) (mul : M → M → M) (e : M) (act : M → X → X)
    (hMA : WenEntry.hMA M X mul e act) (x y z : X)
    (hxy : WenEntry.hxy M X act x y) (hyz : WenEntry.hyz M X act y z) :
    DaoEntry.h1
      (sigmaMA M X mul e act hMA x y z hxy hyz)
      (sigmaX M X mul e act hMA x y z hxy hyz)
      (sigmaY M X mul e act hMA x y z hxy hyz) :=
  DaoliKernelV2Export.Exists.rec
    (motive := fun _ => DaoEntry.h1 _ x y)
    (fun m hm => Exists.intro m ((eqIff _ _).mp hm))
    hxy

theorem h2Glue (M : Type u) (X : Type v) (mul : M → M → M) (e : M) (act : M → X → X)
    (hMA : WenEntry.hMA M X mul e act) (x y z : X)
    (hxy : WenEntry.hxy M X act x y) (hyz : WenEntry.hyz M X act y z) :
    DaoEntry.h2
      (sigmaMA M X mul e act hMA x y z hxy hyz)
      (sigmaY M X mul e act hMA x y z hxy hyz)
      (sigmaZ M X mul e act hMA x y z hxy hyz) :=
  DaoliKernelV2Export.Exists.rec
    (motive := fun _ => DaoEntry.h2 _ y z)
    (fun m hm => Exists.intro m ((eqIff _ _).mp hm))
    hyz

theorem conclusionGlue (M : Type u) (X : Type v) (mul : M → M → M) (e : M) (act : M → X → X)
    (hMA : WenEntry.hMA M X mul e act) (x y z : X)
    (hxy : WenEntry.hxy M X act x y) (hyz : WenEntry.hyz M X act y z)
    (hDao : DaoEntry.conclusion
      (sigmaMA M X mul e act hMA x y z hxy hyz)
      (sigmaX M X mul e act hMA x y z hxy hyz)
      (sigmaZ M X mul e act hMA x y z hxy hyz)) :
    WenEntry.conclusion M X act x z :=
  Exists.rec
    (motive := fun _ => WenEntry.conclusion M X act x z)
    (fun m hm => DaoliKernelV2Export.Exists.intro M _ m ((eqIff _ _).mpr hm))
    hDao

end Substitutions

theorem wenFromDao : WenStatement.{u, v} :=
  fun M X mul e act hMA x y z hxy hyz =>
    conclusionGlue M X mul e act hMA x y z hxy hyz
      (@Dao.Core.Structure.UnifiedDynamicsBus.monoidReachTrans
        (sigmaM M X mul e act hMA x y z hxy hyz)
        (sigmaS M X mul e act hMA x y z hxy hyz)
        (sigmaMA M X mul e act hMA x y z hxy hyz)
        (sigmaX M X mul e act hMA x y z hxy hyz)
        (sigmaY M X mul e act hMA x y z hxy hyz)
        (sigmaZ M X mul e act hMA x y z hxy hyz)
        (h1Glue M X mul e act hMA x y z hxy hyz)
        (h2Glue M X mul e act hMA x y z hxy hyz))

theorem daoFromWen : DaoStatement.{u, v} :=
  fun {M S} ma {s t u} h1 h2 =>
    let w1 := Exists.rec
      (motive := fun _ => WenEntry.hxy M S ma.act s t)
      (fun m hm => DaoliKernelV2Export.Exists.intro M _ m ((eqIff _ _).mpr hm))
      h1
    let w2 := Exists.rec
      (motive := fun _ => WenEntry.hyz M S ma.act t u)
      (fun m hm => DaoliKernelV2Export.Exists.intro M _ m ((eqIff _ _).mpr hm))
      h2
    let hWen := DaoliKernelV2Export.monoid_orbit_trans
      M S ma.mon.mul ma.mon.one ma.act (unpackMonoidAction ma) s t u w1 w2
    DaoliKernelV2Export.Exists.rec
      (motive := fun _ => DaoEntry.conclusion ma s u)
      (fun m hm => Exists.intro m ((eqIff _ _).mp hm))
      hWen

def spec : Guard.Spec where
  id := "monoid_orbit_trans"
  wenZh := "幺轨传递"
  wenEn := "monoid_orbit_trans"
  wenUnit := "DAO-OPEN-CARRIER-AND-MONOID"
  wenFile := "wen/examples/general/open_carrier_and_monoid.gwen"
  wenThm := ``DaoliKernelV2Export.monoid_orbit_trans
  daoThm := ``Dao.Core.Structure.UnifiedDynamicsBus.monoidReachTrans
  daoFile := "formal/Dao/Core/Structure/UnifiedDynamicsBus.lean"
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  dataBridges := MonoidOrbitTrans.dataBridges
  helpers := [``mkMonoidAction, ``unpackMonoidAction]
  wenFromDao := ``wenFromDao
  daoFromWen := ``daoFromWen
  grade := "c"
  relation := "instance"
  specialised := "unpacked Wen MonoidAction hypothesis packaged into Dao MonoidAction structure (bidirectional)"
  wenSide := [
    { sort := "carrier", index := 0, name := "M" },
    { sort := "carrier", index := 1, name := "X" },
    { sort := "carrier", index := 2, name := "mul" },
    { sort := "carrier", index := 3, name := "e" },
    { sort := "carrier", index := 4, name := "act" },
    { sort := "premise", index := 5, name := "hMA", entry := ``WenEntry.hMA },
    { sort := "carrier", index := 6, name := "x" },
    { sort := "carrier", index := 7, name := "y" },
    { sort := "carrier", index := 8, name := "z" },
    { sort := "premise", index := 9, name := "hxy", entry := ``WenEntry.hxy },
    { sort := "premise", index := 10, name := "hyz", entry := ``WenEntry.hyz },
    { sort := "conclusion", index := 11, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "carrier", index := 0, name := "M", glue := ``sigmaM },
    { sort := "carrier", index := 1, name := "S", glue := ``sigmaS },
    { sort := "carrier", index := 2, name := "ma", glue := ``sigmaMA },
    { sort := "carrier", index := 3, name := "s", glue := ``sigmaX },
    { sort := "carrier", index := 4, name := "t", glue := ``sigmaY },
    { sort := "carrier", index := 5, name := "u", glue := ``sigmaZ },
    { sort := "premise", index := 6, name := "h1", entry := ``DaoEntry.h1, glue := ``h1Glue },
    { sort := "premise", index := 7, name := "h2", entry := ``DaoEntry.h2, glue := ``h2Glue },
    { sort := "conclusion", index := 8, name := "conclusion",
      entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]

#eval Guard.run spec `WenBridges.General.OpenCarrierMonoidBridge.MonoidOrbitTransBridge

#print axioms wenStatementIsExport
#print axioms daoStatementIsDao
#print axioms h1Glue
#print axioms h2Glue
#print axioms conclusionGlue
#print axioms wenFromDao
#print axioms daoFromWen

end MonoidOrbitTransBridge

end WenBridges.General.OpenCarrierMonoidBridge
