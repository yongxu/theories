import WenBridges.General.Common
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Fixpoint

/-!
# General Bridge: `canon_01_kernel_laws.gwen` ↔ `Dao.Core.Kernel.{Observation,Fixpoint}`

Bridges two flagship kernel laws from `DAO-CANON-01-KERNEL-LAWS`
(`wen/examples/general/canon_01_kernel_laws.gwen`) to `Dao.Core.Kernel`
(grade `c`, `instance`, direction `wen_from_dao` — exact structural match modulo
`And`/`Not`/`Exists` export constructors):

1. `闭蕴破证|ck_agree_refutes_closed_cert` ↔ `Dao.Core.Kernel.Observation.agreeRefutesClosedCert`
2. `大极展敛|ck_gfp_unfold_fold` ↔ `Dao.Core.Kernel.Fixpoint.gfpFixed`

All declarations are pure camelCase with strictly `#[]` axioms.
-/

namespace WenBridges.General.KernelCanonBridge

open WenBridges.General

universe u

/-! ## Bridge 1: `闭蕴破证|ck_agree_refutes_closed_cert` ↔ `Observation.agreeRefutesClosedCert` -/

namespace AgreeRefutesClosedCertBridge

open WenCone.ck_agree_refutes_closed_cert

theorem notToDao {p : Prop} (h : DaoliKernelV2Export.Not p) : ¬ p :=
  fun hp => DaoliKernelV2Export.False.rec (motive := fun _ => False) (h hp)

theorem notFromDao {p : Prop} (h : ¬ p) : DaoliKernelV2Export.Not p :=
  fun hp => False.rec (motive := fun _ => DaoliKernelV2Export.False) (h hp)

theorem andFromDao {a b : Prop} (h : a ∧ b) : DaoliKernelV2Export.And a b :=
  DaoliKernelV2Export.And.intro a b h.1 h.2

theorem andToDao {a b : Prop} (h : DaoliKernelV2Export.And a b) : a ∧ b :=
  DaoliKernelV2Export.And.rec (motive := fun _ => a ∧ b) (fun ha hb => ⟨ha, hb⟩) h

namespace WenEntry

def hAgree {U : Type u} (Agree : U → U → Prop) (u1 u2 : U) : Prop :=
  Agree u1 u2

def hYes {U : Type u} (PropU : U → Prop) (u1 : U) : Prop :=
  PropU u1

def hNo {U : Type u} (PropU : U → Prop) (u2 : U) : Prop :=
  DaoliKernelV2Export.Not (PropU u2)

def hClosed {U : Type u} (Agree : U → U → Prop) (cert : U → Prop) : Prop :=
  DaoliKernelV2Export.CkClosed U Agree cert

def conclusion {U : Type u} (PropU : U → Prop) (u1 u2 : U) (cert : U → Prop) : Prop :=
  DaoliKernelV2Export.And
    ((∀ w : U, cert w → PropU w) → DaoliKernelV2Export.Not (cert u1))
    (DaoliKernelV2Export.And
      ((∀ w : U, PropU w → cert w) → cert u2)
      (DaoliKernelV2Export.Not
        (DaoliKernelV2Export.And
          (∀ w : U, PropU w → cert w)
          (∀ w : U, cert w → PropU w))))

end WenEntry

set_option linter.unusedVariables false in
def WenStatement.{w} : Prop :=
  ∀ (U : Type w) (Agree : U → U → Prop) (PropU : U → Prop)
    (u1 u2 : U)
    (hAgree : WenEntry.hAgree Agree u1 u2)
    (hYes : WenEntry.hYes PropU u1)
    (hNo : WenEntry.hNo PropU u2)
    (cert : U → Prop)
    (hClosed : WenEntry.hClosed Agree cert),
    WenEntry.conclusion PropU u1 u2 cert

theorem wenStatementIsExport : WenStatement.{u} :=
  @DaoliKernelV2Export.ck_agree_refutes_closed_cert.{u}

namespace DaoEntry

def hAgree {U : Type u} (Agree : U → U → Prop) (u₁ u₂ : U) : Prop :=
  Agree u₁ u₂

def hYes {U : Type u} (PropU : U → Prop) (u₁ : U) : Prop :=
  PropU u₁

def hNo {U : Type u} (PropU : U → Prop) (u₂ : U) : Prop :=
  ¬ PropU u₂

def hClosed {U : Type u} (Agree : U → U → Prop) (cert : U → Prop) : Prop :=
  Dao.Core.Kernel.Observation.Closed Agree cert

def conclusion {U : Type u} (PropU : U → Prop) (u₁ u₂ : U) (cert : U → Prop) : Prop :=
  ((∀ u, cert u → PropU u) → ¬ cert u₁) ∧
  ((∀ u, PropU u → cert u) → cert u₂) ∧
  ¬ ((∀ u, PropU u → cert u) ∧ (∀ u, cert u → PropU u))

end DaoEntry

set_option linter.unusedVariables false in
def DaoStatement.{w} : Prop :=
  ∀ {U : Type w} {Agree : U → U → Prop} {PropU : U → Prop}
    {u₁ u₂ : U}
    (hAgree : DaoEntry.hAgree Agree u₁ u₂)
    (hYes : DaoEntry.hYes PropU u₁)
    (hNo : DaoEntry.hNo PropU u₂)
    (cert : U → Prop)
    (hClosed : DaoEntry.hClosed Agree cert),
    DaoEntry.conclusion PropU u₁ u₂ cert

theorem daoStatementIsDao : DaoStatement.{u} :=
  @Dao.Core.Kernel.Observation.agreeRefutesClosedCert.{u}

section Substitutions
set_option linter.unusedVariables false

def sigmaU (U : Type u) (Agree : U → U → Prop) (PropU : U → Prop) (u1 u2 : U)
    (hAgree : WenEntry.hAgree Agree u1 u2) (hYes : WenEntry.hYes PropU u1)
    (hNo : WenEntry.hNo PropU u2) (cert : U → Prop) (hClosed : WenEntry.hClosed Agree cert) :
    Type u := U

def sigmaAgree (U : Type u) (Agree : U → U → Prop) (PropU : U → Prop) (u1 u2 : U)
    (hAgree : WenEntry.hAgree Agree u1 u2) (hYes : WenEntry.hYes PropU u1)
    (hNo : WenEntry.hNo PropU u2) (cert : U → Prop) (hClosed : WenEntry.hClosed Agree cert) :
    U → U → Prop := Agree

def sigmaPropU (U : Type u) (Agree : U → U → Prop) (PropU : U → Prop) (u1 u2 : U)
    (hAgree : WenEntry.hAgree Agree u1 u2) (hYes : WenEntry.hYes PropU u1)
    (hNo : WenEntry.hNo PropU u2) (cert : U → Prop) (hClosed : WenEntry.hClosed Agree cert) :
    U → Prop := PropU

def sigmaU1 (U : Type u) (Agree : U → U → Prop) (PropU : U → Prop) (u1 u2 : U)
    (hAgree : WenEntry.hAgree Agree u1 u2) (hYes : WenEntry.hYes PropU u1)
    (hNo : WenEntry.hNo PropU u2) (cert : U → Prop) (hClosed : WenEntry.hClosed Agree cert) :
    U := u1

def sigmaU2 (U : Type u) (Agree : U → U → Prop) (PropU : U → Prop) (u1 u2 : U)
    (hAgree : WenEntry.hAgree Agree u1 u2) (hYes : WenEntry.hYes PropU u1)
    (hNo : WenEntry.hNo PropU u2) (cert : U → Prop) (hClosed : WenEntry.hClosed Agree cert) :
    U := u2

def sigmaCert (U : Type u) (Agree : U → U → Prop) (PropU : U → Prop) (u1 u2 : U)
    (hAgree : WenEntry.hAgree Agree u1 u2) (hYes : WenEntry.hYes PropU u1)
    (hNo : WenEntry.hNo PropU u2) (cert : U → Prop) (hClosed : WenEntry.hClosed Agree cert) :
    U → Prop := cert

theorem hAgreeGlue (U : Type u) (Agree : U → U → Prop) (PropU : U → Prop) (u1 u2 : U)
    (hAgree : WenEntry.hAgree Agree u1 u2) (hYes : WenEntry.hYes PropU u1)
    (hNo : WenEntry.hNo PropU u2) (cert : U → Prop) (hClosed : WenEntry.hClosed Agree cert) :
    DaoEntry.hAgree
      (sigmaAgree U Agree PropU u1 u2 hAgree hYes hNo cert hClosed)
      (sigmaU1 U Agree PropU u1 u2 hAgree hYes hNo cert hClosed)
      (sigmaU2 U Agree PropU u1 u2 hAgree hYes hNo cert hClosed) :=
  hAgree

theorem hYesGlue (U : Type u) (Agree : U → U → Prop) (PropU : U → Prop) (u1 u2 : U)
    (hAgree : WenEntry.hAgree Agree u1 u2) (hYes : WenEntry.hYes PropU u1)
    (hNo : WenEntry.hNo PropU u2) (cert : U → Prop) (hClosed : WenEntry.hClosed Agree cert) :
    DaoEntry.hYes
      (sigmaPropU U Agree PropU u1 u2 hAgree hYes hNo cert hClosed)
      (sigmaU1 U Agree PropU u1 u2 hAgree hYes hNo cert hClosed) :=
  hYes

theorem hNoGlue (U : Type u) (Agree : U → U → Prop) (PropU : U → Prop) (u1 u2 : U)
    (hAgree : WenEntry.hAgree Agree u1 u2) (hYes : WenEntry.hYes PropU u1)
    (hNo : WenEntry.hNo PropU u2) (cert : U → Prop) (hClosed : WenEntry.hClosed Agree cert) :
    DaoEntry.hNo
      (sigmaPropU U Agree PropU u1 u2 hAgree hYes hNo cert hClosed)
      (sigmaU2 U Agree PropU u1 u2 hAgree hYes hNo cert hClosed) :=
  notToDao hNo

theorem hClosedGlue (U : Type u) (Agree : U → U → Prop) (PropU : U → Prop) (u1 u2 : U)
    (hAgree : WenEntry.hAgree Agree u1 u2) (hYes : WenEntry.hYes PropU u1)
    (hNo : WenEntry.hNo PropU u2) (cert : U → Prop) (hClosed : WenEntry.hClosed Agree cert) :
    DaoEntry.hClosed
      (sigmaAgree U Agree PropU u1 u2 hAgree hYes hNo cert hClosed)
      (sigmaCert U Agree PropU u1 u2 hAgree hYes hNo cert hClosed) :=
  hClosed

theorem conclusionGlue (U : Type u) (Agree : U → U → Prop) (PropU : U → Prop) (u1 u2 : U)
    (hAgree : WenEntry.hAgree Agree u1 u2) (hYes : WenEntry.hYes PropU u1)
    (hNo : WenEntry.hNo PropU u2) (cert : U → Prop) (hClosed : WenEntry.hClosed Agree cert)
    (hDao : DaoEntry.conclusion
      (sigmaPropU U Agree PropU u1 u2 hAgree hYes hNo cert hClosed)
      (sigmaU1 U Agree PropU u1 u2 hAgree hYes hNo cert hClosed)
      (sigmaU2 U Agree PropU u1 u2 hAgree hYes hNo cert hClosed)
      (sigmaCert U Agree PropU u1 u2 hAgree hYes hNo cert hClosed)) :
    WenEntry.conclusion PropU u1 u2 cert :=
  andFromDao
    ⟨fun hSound => notFromDao (hDao.1 hSound),
     andFromDao
       ⟨hDao.2.1,
        notFromDao (fun hPair => hDao.2.2 (andToDao hPair))⟩⟩

end Substitutions

theorem wenFromDao : WenStatement.{u} :=
  fun U Agree PropU u1 u2 hAgree hYes hNo cert hClosed =>
    conclusionGlue U Agree PropU u1 u2 hAgree hYes hNo cert hClosed
      (@Dao.Core.Kernel.Observation.agreeRefutesClosedCert.{u}
        (sigmaU U Agree PropU u1 u2 hAgree hYes hNo cert hClosed)
        (sigmaAgree U Agree PropU u1 u2 hAgree hYes hNo cert hClosed)
        (sigmaPropU U Agree PropU u1 u2 hAgree hYes hNo cert hClosed)
        (sigmaU1 U Agree PropU u1 u2 hAgree hYes hNo cert hClosed)
        (sigmaU2 U Agree PropU u1 u2 hAgree hYes hNo cert hClosed)
        (hAgreeGlue U Agree PropU u1 u2 hAgree hYes hNo cert hClosed)
        (hYesGlue U Agree PropU u1 u2 hAgree hYes hNo cert hClosed)
        (hNoGlue U Agree PropU u1 u2 hAgree hYes hNo cert hClosed)
        (sigmaCert U Agree PropU u1 u2 hAgree hYes hNo cert hClosed)
        (hClosedGlue U Agree PropU u1 u2 hAgree hYes hNo cert hClosed))

def spec : Guard.Spec where
  id := "ck_agree_refutes_closed_cert"
  wenZh := "闭蕴破证"
  wenEn := "ck_agree_refutes_closed_cert"
  wenUnit := "DAO-CANON-01-KERNEL-LAWS"
  wenFile := "wen/examples/general/canon_01_kernel_laws.gwen"
  wenThm := ``DaoliKernelV2Export.ck_agree_refutes_closed_cert
  daoThm := ``Dao.Core.Kernel.Observation.agreeRefutesClosedCert
  daoFile := "formal/Dao/Core/Kernel/Observation.lean"
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  dataBridges := []
  helpers := [``notToDao, ``notFromDao, ``andFromDao, ``andToDao]
  wenFromDao := ``wenFromDao
  grade := "c"
  relation := "instance"
  specialised := "direct universe-polymorphic correspondence across And/Not/CkClosed ↔ Observation.Closed (zero carrier restriction)"
  wenSide := [
    { sort := "carrier", index := 0, name := "U" },
    { sort := "carrier", index := 1, name := "Agree" },
    { sort := "carrier", index := 2, name := "PropU" },
    { sort := "carrier", index := 3, name := "u1" },
    { sort := "carrier", index := 4, name := "u2" },
    { sort := "premise", index := 5, name := "hAgree", entry := ``WenEntry.hAgree },
    { sort := "premise", index := 6, name := "hYes", entry := ``WenEntry.hYes },
    { sort := "premise", index := 7, name := "hNo", entry := ``WenEntry.hNo },
    { sort := "carrier", index := 8, name := "cert" },
    { sort := "premise", index := 9, name := "hClosed", entry := ``WenEntry.hClosed },
    { sort := "conclusion", index := 10, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "carrier", index := 0, name := "U", glue := ``sigmaU },
    { sort := "carrier", index := 1, name := "Agree", glue := ``sigmaAgree },
    { sort := "carrier", index := 2, name := "PropU", glue := ``sigmaPropU },
    { sort := "carrier", index := 3, name := "u₁", glue := ``sigmaU1 },
    { sort := "carrier", index := 4, name := "u₂", glue := ``sigmaU2 },
    { sort := "premise", index := 5, name := "hAgree", entry := ``DaoEntry.hAgree, glue := ``hAgreeGlue },
    { sort := "premise", index := 6, name := "hYes", entry := ``DaoEntry.hYes, glue := ``hYesGlue },
    { sort := "premise", index := 7, name := "hNo", entry := ``DaoEntry.hNo, glue := ``hNoGlue },
    { sort := "carrier", index := 8, name := "cert", glue := ``sigmaCert },
    { sort := "premise", index := 9, name := "hClosed", entry := ``DaoEntry.hClosed, glue := ``hClosedGlue },
    { sort := "conclusion", index := 10, name := "conclusion",
      entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]

#eval Guard.run spec `WenBridges.General.KernelCanonBridge.AgreeRefutesClosedCertBridge

#print axioms wenStatementIsExport
#print axioms daoStatementIsDao
#print axioms hAgreeGlue
#print axioms hYesGlue
#print axioms hNoGlue
#print axioms hClosedGlue
#print axioms conclusionGlue
#print axioms wenFromDao

end AgreeRefutesClosedCertBridge

/-! ## Bridge 2: `大极展敛|ck_gfp_unfold_fold` ↔ `Fixpoint.gfpFixed` -/

namespace GfpUnfoldFoldBridge

open WenCone.ck_gfp_unfold_fold

theorem gfpToDao {S : Type u} {F : (S → Prop) → (S → Prop)} {x : S}
    (h : DaoliKernelV2Export.CkGfp S F x) : Dao.Core.Kernel.Fixpoint.Gfp F x :=
  DaoliKernelV2Export.Exists.rec
    (motive := fun _ => Dao.Core.Kernel.Fixpoint.Gfp F x)
    (fun K hPair =>
      DaoliKernelV2Export.And.rec
        (motive := fun _ => Dao.Core.Kernel.Fixpoint.Gfp F x)
        (fun hPost hKx => Exists.intro K ⟨hPost, hKx⟩)
        hPair)
    h

theorem gfpFromDao {S : Type u} {F : (S → Prop) → (S → Prop)} {x : S}
    (h : Dao.Core.Kernel.Fixpoint.Gfp F x) : DaoliKernelV2Export.CkGfp S F x :=
  Exists.rec
    (motive := fun _ => DaoliKernelV2Export.CkGfp S F x)
    (fun K hPair =>
      DaoliKernelV2Export.Exists.intro (S → Prop) _ K
        (DaoliKernelV2Export.And.intro _ _ hPair.1 hPair.2))
    h

theorem gfpEqDao {S : Type u} {F : (S → Prop) → (S → Prop)} {y : S}
    (h : Dao.Core.Kernel.Fixpoint.Gfp F y) : DaoliKernelV2Export.CkGfp S F y :=
  gfpFromDao h

theorem gfpEqWen {S : Type u} {F : (S → Prop) → (S → Prop)} {y : S}
    (h : DaoliKernelV2Export.CkGfp S F y) : Dao.Core.Kernel.Fixpoint.Gfp F y :=
  gfpToDao h

namespace WenEntry

def hMono {S : Type u} (F : (S → Prop) → (S → Prop)) : Prop :=
  DaoliKernelV2Export.CkMonotoneOp S F

def conclusion {S : Type u} (F : (S → Prop) → (S → Prop)) (x : S) : Prop :=
  DaoliKernelV2Export.And
    (DaoliKernelV2Export.CkGfp S F x → F (DaoliKernelV2Export.CkGfp S F) x)
    (F (DaoliKernelV2Export.CkGfp S F) x → DaoliKernelV2Export.CkGfp S F x)

end WenEntry

set_option linter.unusedVariables false in
def WenStatement.{w} : Prop :=
  ∀ (S : Type w) (F : (S → Prop) → (S → Prop))
    (hMono : WenEntry.hMono F) (x : S),
    WenEntry.conclusion F x

theorem wenStatementIsExport : WenStatement.{u} :=
  @DaoliKernelV2Export.ck_gfp_unfold_fold.{u}

namespace DaoEntry

def hMono {S : Type u} (F : (S → Prop) → (S → Prop)) : Prop :=
  Dao.Core.Kernel.Fixpoint.MonotoneOp F

def conclusion {S : Type u} (F : (S → Prop) → (S → Prop)) : Prop :=
  ∀ x, Dao.Core.Kernel.Fixpoint.Gfp F x ↔ F (Dao.Core.Kernel.Fixpoint.Gfp F) x

end DaoEntry

set_option linter.unusedVariables false in
def DaoStatement.{w} : Prop :=
  ∀ {S : Type w} {F : (S → Prop) → (S → Prop)}
    (hMono : DaoEntry.hMono F),
    DaoEntry.conclusion F

theorem daoStatementIsDao : DaoStatement.{u} :=
  @Dao.Core.Kernel.Fixpoint.gfpFixed.{u}

section Substitutions
set_option linter.unusedVariables false

def sigmaS (S : Type u) (F : (S → Prop) → (S → Prop))
    (hMono : WenEntry.hMono F) (x : S) : Type u := S

def sigmaF (S : Type u) (F : (S → Prop) → (S → Prop))
    (hMono : WenEntry.hMono F) (x : S) : (S → Prop) → (S → Prop) := F

theorem hMonoGlue (S : Type u) (F : (S → Prop) → (S → Prop))
    (hMono : WenEntry.hMono F) (x : S) :
    DaoEntry.hMono (sigmaF S F hMono x) :=
  hMono

theorem conclusionGlue (S : Type u) (F : (S → Prop) → (S → Prop))
    (hMono : WenEntry.hMono F) (x : S)
    (hDao : DaoEntry.conclusion (sigmaF S F hMono x)) :
    WenEntry.conclusion F x :=
  DaoliKernelV2Export.And.intro _ _
    (fun hWx =>
      hMono (Dao.Core.Kernel.Fixpoint.Gfp F) (DaoliKernelV2Export.CkGfp S F)
        (fun _ => gfpEqDao) x ((hDao x).mp (gfpEqWen hWx)))
    (fun hFx =>
      gfpEqDao ((hDao x).mpr
        (hMono (DaoliKernelV2Export.CkGfp S F) (Dao.Core.Kernel.Fixpoint.Gfp F)
          (fun _ => gfpEqWen) x hFx)))

end Substitutions

theorem wenFromDao : WenStatement.{u} :=
  fun S F hMono x =>
    conclusionGlue S F hMono x
      (@Dao.Core.Kernel.Fixpoint.gfpFixed.{u}
        (sigmaS S F hMono x)
        (sigmaF S F hMono x)
        (hMonoGlue S F hMono x))

def spec : Guard.Spec where
  id := "ck_gfp_unfold_fold"
  wenZh := "大极展敛"
  wenEn := "ck_gfp_unfold_fold"
  wenUnit := "DAO-CANON-01-KERNEL-LAWS"
  wenFile := "wen/examples/general/canon_01_kernel_laws.gwen"
  wenThm := ``DaoliKernelV2Export.ck_gfp_unfold_fold
  daoThm := ``Dao.Core.Kernel.Fixpoint.gfpFixed
  daoFile := "formal/Dao/Core/Kernel/Fixpoint.lean"
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  dataBridges := []
  helpers := [``gfpToDao, ``gfpFromDao, ``gfpEqDao, ``gfpEqWen]
  wenFromDao := ``wenFromDao
  grade := "c"
  relation := "instance"
  specialised := "direct universe-polymorphic Knaster-Tarski Gfp correspondence across CkGfp ↔ Fixpoint.Gfp (zero carrier restriction)"
  wenSide := [
    { sort := "carrier", index := 0, name := "S" },
    { sort := "carrier", index := 1, name := "F" },
    { sort := "premise", index := 2, name := "hMono", entry := ``WenEntry.hMono },
    { sort := "carrier", index := 3, name := "x" },
    { sort := "conclusion", index := 4, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "carrier", index := 0, name := "S", glue := ``sigmaS },
    { sort := "carrier", index := 1, name := "F", glue := ``sigmaF },
    { sort := "premise", index := 2, name := "hMono", entry := ``DaoEntry.hMono, glue := ``hMonoGlue },
    { sort := "conclusion", index := 3, name := "conclusion",
      entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]

#eval Guard.run spec `WenBridges.General.KernelCanonBridge.GfpUnfoldFoldBridge

#print axioms wenStatementIsExport
#print axioms daoStatementIsDao
#print axioms hMonoGlue
#print axioms conclusionGlue
#print axioms wenFromDao

end GfpUnfoldFoldBridge

end WenBridges.General.KernelCanonBridge
