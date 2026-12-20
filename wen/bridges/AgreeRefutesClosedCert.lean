import WenBridges.Common

/-!
# Bridge: 闭蕴破证 `agree_refutes_closed_cert` ↔ `Dao.Core.Kernel.Observation.agreeRefutesClosedCert`

Wen side: `wen/wen-native/01_c1_four_laws.wenz`, unit `C2-HORIZON` (same law in
`wen/wen-core/01_c1_four_laws.wenc`), as exported by the native referee into
`WenCone.agree_refutes_closed_cert.DaoliKernelV2Export.agree_refutes_closed_cert`.
Dao side: `formal/Dao/Core/Kernel/Observation.lean`.

Telescope (both sides, same order): `U Agree PropU u1 u2 hAgree hYes hNo cert hClosed`;
conclusion: three conjuncts (sound ⇒ ¬ cert u1; complete ⇒ cert u2; not both).

The five parts of the bridge (numbered as in `wen/bridges/README.md`):
1. data bridges `WenBridges.C1ObsP1.{falseIff, notIff, andIff, boxIff, closedIff}` (in `Common`);
2. `WenStatement` restated entry by entry, `wenStatementIsExport`;
3. `DaoStatement` restated entry by entry, `daoStatementIsDao`;
4. `hAgreeIff`, `hYesIff`, `hNoIff`, `hClosedIff`, `conclusionIff` — none uses either theorem;
5. `daoFromWen`, `wenFromDao`;
then the guard (`#eval`) and `#print axioms`.
-/

namespace WenBridges.AgreeRefutesClosedCert

open WenBridges WenBridges.C1ObsP1

universe u

/-! ## 2. The Wen statement, entry by entry (written with the exported Wen definitions) -/

namespace WenEntry

def hAgree (U : Type u) (Agree : U → U → Prop) (_PropU : U → Prop) (u1 u2 : U) : Prop :=
  Agree u1 u2

def hYes (U : Type u) (_Agree : U → U → Prop) (PropU : U → Prop) (u1 _u2 : U) : Prop :=
  PropU u1

def hNo (U : Type u) (_Agree : U → U → Prop) (PropU : U → Prop) (_u1 u2 : U) : Prop :=
  WenCone.agree_refutes_closed_cert.DaoliKernelV2Export.Not (PropU u2)

def hClosed (U : Type u) (Agree : U → U → Prop) (_PropU : U → Prop) (_u1 _u2 : U)
    (cert : U → Prop) : Prop :=
  WenCone.agree_refutes_closed_cert.DaoliKernelV2Export.Closed U Agree cert

def conclusion (U : Type u) (_Agree : U → U → Prop) (PropU : U → Prop) (u1 u2 : U)
    (cert : U → Prop) : Prop :=
  WenCone.agree_refutes_closed_cert.DaoliKernelV2Export.And
    ((∀ w : U, cert w → PropU w) → WenCone.agree_refutes_closed_cert.DaoliKernelV2Export.Not (cert u1))
    (WenCone.agree_refutes_closed_cert.DaoliKernelV2Export.And
      ((∀ w : U, PropU w → cert w) → cert u2)
      (WenCone.agree_refutes_closed_cert.DaoliKernelV2Export.Not
        (WenCone.agree_refutes_closed_cert.DaoliKernelV2Export.And (∀ w : U, PropU w → cert w)
          (∀ w : U, cert w → PropU w))))

end WenEntry

set_option linter.unusedVariables false in
/-- The binder names are the Wen source's (the export's are `x0, x1, …`); the guard checks the
recorded Wen names against them and the verifier checks them against `wenFile`. -/
def WenStatement.{w} : Prop :=
  ∀ (U : Type w) (Agree : U → U → Prop) (PropU : U → Prop) (u1 u2 : U)
    (hAgree : WenEntry.hAgree U Agree PropU u1 u2)
    (hYes : WenEntry.hYes U Agree PropU u1 u2)
    (hNo : WenEntry.hNo U Agree PropU u1 u2)
    (cert : U → Prop)
    (hClosed : WenEntry.hClosed U Agree PropU u1 u2 cert),
    WenEntry.conclusion U Agree PropU u1 u2 cert

example : WenStatement.{u} := @WenCone.agree_refutes_closed_cert.DaoliKernelV2Export.agree_refutes_closed_cert.{u}

theorem wenStatementIsExport : WenStatement.{u} :=
  @WenCone.agree_refutes_closed_cert.DaoliKernelV2Export.agree_refutes_closed_cert

/-! ## 3. The Dao statement, entry by entry -/

namespace DaoEntry

def hAgree (U : Type u) (Agree : U → U → Prop) (_PropU : U → Prop) (u1 u2 : U) : Prop :=
  Agree u1 u2

def hYes (U : Type u) (_Agree : U → U → Prop) (PropU : U → Prop) (u1 _u2 : U) : Prop :=
  PropU u1

def hNo (U : Type u) (_Agree : U → U → Prop) (PropU : U → Prop) (_u1 u2 : U) : Prop :=
  ¬ PropU u2

def hClosed (U : Type u) (Agree : U → U → Prop) (_PropU : U → Prop) (_u1 _u2 : U)
    (cert : U → Prop) : Prop :=
  Dao.Core.Kernel.Observation.Closed Agree cert

def conclusion (U : Type u) (_Agree : U → U → Prop) (PropU : U → Prop) (u1 u2 : U)
    (cert : U → Prop) : Prop :=
  ((∀ u, cert u → PropU u) → ¬ cert u1) ∧
  ((∀ u, PropU u → cert u) → cert u2) ∧
  ¬ ((∀ u, PropU u → cert u) ∧ (∀ u, cert u → PropU u))

end DaoEntry

def DaoStatement.{w} : Prop :=
  ∀ (U : Type w) (Agree : U → U → Prop) (PropU : U → Prop) (u1 u2 : U),
    DaoEntry.hAgree U Agree PropU u1 u2 →
    DaoEntry.hYes U Agree PropU u1 u2 →
    DaoEntry.hNo U Agree PropU u1 u2 →
    ∀ (cert : U → Prop),
    DaoEntry.hClosed U Agree PropU u1 u2 cert →
    DaoEntry.conclusion U Agree PropU u1 u2 cert

example : DaoStatement.{u} := @Dao.Core.Kernel.Observation.agreeRefutesClosedCert.{u}

theorem daoStatementIsDao : DaoStatement.{u} :=
  @Dao.Core.Kernel.Observation.agreeRefutesClosedCert

/-! ## 4. Entry-wise equivalence (uses neither theorem; checked by the guard below) -/

section
variable (U : Type u) (Agree : U → U → Prop) (PropU : U → Prop) (u1 u2 : U) (cert : U → Prop)

theorem hAgreeIff :
    WenEntry.hAgree U Agree PropU u1 u2 ↔ DaoEntry.hAgree U Agree PropU u1 u2 :=
  iffRefl (Agree u1 u2)

theorem hYesIff :
    WenEntry.hYes U Agree PropU u1 u2 ↔ DaoEntry.hYes U Agree PropU u1 u2 :=
  iffRefl (PropU u1)

theorem hNoIff :
    WenEntry.hNo U Agree PropU u1 u2 ↔ DaoEntry.hNo U Agree PropU u1 u2 :=
  notIff (PropU u2)

theorem hClosedIff :
    WenEntry.hClosed U Agree PropU u1 u2 cert ↔ DaoEntry.hClosed U Agree PropU u1 u2 cert :=
  closedIff Agree cert

theorem conclusionIff :
    WenEntry.conclusion U Agree PropU u1 u2 cert ↔ DaoEntry.conclusion U Agree PropU u1 u2 cert :=
  andBridge
    (impCongr (iffRefl (∀ w : U, cert w → PropU w)) (notIff (cert u1)))
    (andBridge
      (impCongr (iffRefl (∀ w : U, PropU w → cert w)) (iffRefl (cert u2)))
      (notBridge (andIff (∀ w : U, PropU w → cert w) (∀ w : U, cert w → PropU w))))

end

/-! ## 5. Transport in both directions -/

theorem daoFromWen : DaoStatement.{u} :=
  fun U Agree PropU u1 u2 hAgree hYes hNo cert hClosed =>
    (conclusionIff U Agree PropU u1 u2 cert).mp
      (WenCone.agree_refutes_closed_cert.DaoliKernelV2Export.agree_refutes_closed_cert U Agree PropU u1 u2
        ((hAgreeIff U Agree PropU u1 u2).mpr hAgree)
        ((hYesIff U Agree PropU u1 u2).mpr hYes)
        ((hNoIff U Agree PropU u1 u2).mpr hNo)
        cert
        ((hClosedIff U Agree PropU u1 u2 cert).mpr hClosed))

theorem wenFromDao : WenStatement.{u} :=
  fun U Agree PropU u1 u2 hAgree hYes hNo cert hClosed =>
    (conclusionIff U Agree PropU u1 u2 cert).mpr
      (Dao.Core.Kernel.Observation.agreeRefutesClosedCert
        ((hAgreeIff U Agree PropU u1 u2).mp hAgree)
        ((hYesIff U Agree PropU u1 u2).mp hYes)
        ((hNoIff U Agree PropU u1 u2).mp hNo)
        cert
        ((hClosedIff U Agree PropU u1 u2 cert).mp hClosed))

/-! ## 7. The entry correspondence, as data -/

open WenBridges.Guard in
def spec : Spec where
  id := "agree_refutes_closed_cert"
  wenZh := "闭蕴破证"
  wenEn := "agree_refutes_closed_cert"
  wenUnit := "C2-HORIZON"
  wenFile := "wen/wen-native/01_c1_four_laws.wenz"
  wenCoreFile := "wen/wen-core/01_c1_four_laws.wenc"
  wenThm := ``WenCone.agree_refutes_closed_cert.DaoliKernelV2Export.agree_refutes_closed_cert
  daoThm := ``Dao.Core.Kernel.Observation.agreeRefutesClosedCert
  daoFile := "formal/Dao/Core/Kernel/Observation.lean"
  wenAnd := ``WenCone.agree_refutes_closed_cert.DaoliKernelV2Export.And
  wenAndIntro := ``WenCone.agree_refutes_closed_cert.DaoliKernelV2Export.And.intro
  wenAndLeft := ``WenCone.agree_refutes_closed_cert.DaoliKernelV2Export.and_left
  wenAndRight := ``WenCone.agree_refutes_closed_cert.DaoliKernelV2Export.and_right
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  entries := [
    { sort := "carrier", wenIndex := 0, wenName := "U", daoIndex := 0, daoName := "U" },
    { sort := "carrier", wenIndex := 1, wenName := "Agree", daoIndex := 1, daoName := "Agree" },
    { sort := "carrier", wenIndex := 2, wenName := "PropU", daoIndex := 2, daoName := "PropU" },
    { sort := "carrier", wenIndex := 3, wenName := "u1", daoIndex := 3, daoName := "u₁" },
    { sort := "carrier", wenIndex := 4, wenName := "u2", daoIndex := 4, daoName := "u₂" },
    { sort := "premise", wenIndex := 5, wenName := "hAgree", daoIndex := 5, daoName := "hAgree",
      wenEntry := ``WenEntry.hAgree, daoEntry := ``DaoEntry.hAgree, equiv := ``hAgreeIff },
    { sort := "premise", wenIndex := 6, wenName := "hYes", daoIndex := 6, daoName := "hYes",
      wenEntry := ``WenEntry.hYes, daoEntry := ``DaoEntry.hYes, equiv := ``hYesIff },
    { sort := "premise", wenIndex := 7, wenName := "hNo", daoIndex := 7, daoName := "hNo",
      wenEntry := ``WenEntry.hNo, daoEntry := ``DaoEntry.hNo, equiv := ``hNoIff },
    { sort := "carrier", wenIndex := 8, wenName := "cert", daoIndex := 8, daoName := "cert" },
    { sort := "premise", wenIndex := 9, wenName := "hClosed", daoIndex := 9, daoName := "hClosed",
      wenEntry := ``WenEntry.hClosed, daoEntry := ``DaoEntry.hClosed, equiv := ``hClosedIff },
    { sort := "conclusion", wenIndex := 10, wenName := "conclusion", daoIndex := 10,
      daoName := "conclusion", wenEntry := ``WenEntry.conclusion,
      daoEntry := ``DaoEntry.conclusion, equiv := ``conclusionIff }]
  dataBridges := C1ObsP1.dataBridges
  helpers := C1ObsP1.helpers ++ [``iffRefl, ``iffTrans, ``impCongr, ``andCongr, ``notCongr]
  daoFromWen := ``daoFromWen
  wenFromDao := ``wenFromDao

/-! ## 6. Guard and axioms -/

#eval WenBridges.Guard.run spec `WenBridges.AgreeRefutesClosedCert

#print axioms C1ObsP1.falseIff
#print axioms C1ObsP1.notIff
#print axioms C1ObsP1.andIff
#print axioms C1ObsP1.boxIff
#print axioms C1ObsP1.closedIff
#print axioms C1ObsP1.notBridge
#print axioms C1ObsP1.andBridge
#print axioms wenStatementIsExport
#print axioms daoStatementIsDao
#print axioms hAgreeIff
#print axioms hYesIff
#print axioms hNoIff
#print axioms hClosedIff
#print axioms conclusionIff
#print axioms daoFromWen
#print axioms wenFromDao

end WenBridges.AgreeRefutesClosedCert
