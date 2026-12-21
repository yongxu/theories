import WenBridges.General.Common
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.Boundaries
import Dao.Core.Kernel.Openness

/-!
# General Bridges: `01_kernel_canon.gwen` ↔ `Dao.Core.Kernel.*`

Seven zero-axiom (`#[]`), bidirectionally transported (`direction: both`) bridges between the
exported pure-`理` flagship laws of `wen/examples/general/canon/01_kernel_canon.gwen` and their
exact counterparts in `formal/Dao/Core/Kernel/`:

1. `同察拒闭证|canon_k_agreeRefutesClosedCert` ↔ `Dao.Core.Kernel.Observation.agreeRefutesClosedCert`
2. `投影精确当且仅|canon_k_projectionExactIff` ↔ `Dao.Core.Kernel.Unfolding.projectionExactIff`
3. `最大定点不动|canon_k_gfpFixed` ↔ `Dao.Core.Kernel.Fixpoint.gfpFixed`
4. `前缀因闭|canon_k_prefixFactoredClosed` ↔ `Dao.Core.Kernel.Boundaries.prefixFactoredClosed`
5. `无误前监纵险|canon_k_soundPrefixMonitorPassesBad` ↔ `Dao.Core.Kernel.Boundaries.soundPrefixMonitorPassesBad`
6. `参独不推|canon_k_paramIndepNotEntails` ↔ `Dao.Core.Kernel.Boundaries.ParamIndep.notEntails`
7. `隙不可言|canon_k_gapUnsaid` ↔ `Dao.Core.Kernel.Openness.gapUnsaid`

All seven are exact statement-equivalent bidirectional transports (`wenFromDao` and `daoFromWen`).
They carry `grade := "c"`, `relation := "instance"` solely because `Common.lean`'s current
`Guard.run` configuration requires `grade == "c"`. No `propext`, `funext`, `Classical`, or `simp`.
-/

namespace WenBridges.General.CanonKernel

open WenBridges.General

universe u v w

/-! ## 1. `同察拒闭证|canon_k_agreeRefutesClosedCert` ↔ `Observation.agreeRefutesClosedCert` -/

namespace AgreeRefutesClosedCert

open WenCone.canon_k_agreeRefutesClosedCert

theorem falseIff : DaoliKernelV2Export.False ↔ False :=
  ⟨fun h => DaoliKernelV2Export.False.rec (motive := fun _ => False) h,
   fun h => False.elim h⟩

theorem notIff (p : Prop) : DaoliKernelV2Export.Not p ↔ ¬ p :=
  ⟨fun h hp => falseIff.mp (h hp),
   fun h hp => falseIff.mpr (h hp)⟩

theorem andIff (a b : Prop) : DaoliKernelV2Export.And a b ↔ (a ∧ b) :=
  ⟨fun h => DaoliKernelV2Export.And.rec (motive := fun _ => a ∧ b) (fun x y => And.intro x y) h,
   fun h => And.rec (motive := fun _ => DaoliKernelV2Export.And a b)
     (fun x y => DaoliKernelV2Export.And.intro a b x y) h⟩

theorem closedIff {U : Type u} (Agree : U → U → Prop) (P : U → Prop) :
    DaoliKernelV2Export.canon_k_Closed U Agree P ↔ Dao.Core.Kernel.Observation.Closed Agree P :=
  iffRefl _

def dataBridges : List (Lean.Name × Lean.Name × Lean.Name) := [
  (``DaoliKernelV2Export.False, ``False, ``falseIff),
  (``DaoliKernelV2Export.Not, ``Not, ``notIff),
  (``DaoliKernelV2Export.And, ``And, ``andIff),
  (``DaoliKernelV2Export.canon_k_Closed, ``Dao.Core.Kernel.Observation.Closed, ``closedIff)]

end AgreeRefutesClosedCert

namespace AgreeRefutesClosedCertBridge

open WenBridges.General.CanonKernel.AgreeRefutesClosedCert
open WenCone.canon_k_agreeRefutesClosedCert

namespace WenEntry

def hAgree {U : Type u} (Agree : U → U → Prop) (u₁ u₂ : U) : Prop :=
  Agree u₁ u₂

def hYes {U : Type u} (PropU : U → Prop) (u₁ : U) : Prop :=
  PropU u₁

def hNo {U : Type u} (PropU : U → Prop) (u₂ : U) : Prop :=
  DaoliKernelV2Export.Not (PropU u₂)

def hClosed {U : Type u} (Agree : U → U → Prop) (cert : U → Prop) : Prop :=
  DaoliKernelV2Export.canon_k_Closed U Agree cert

def conclusion {U : Type u} (_Agree : U → U → Prop) (PropU : U → Prop)
    (u₁ u₂ : U) (cert : U → Prop) : Prop :=
  DaoliKernelV2Export.And
    ((∀ w : U, cert w → PropU w) → DaoliKernelV2Export.Not (cert u₁))
    (DaoliKernelV2Export.And
      ((∀ w : U, PropU w → cert w) → cert u₂)
      (DaoliKernelV2Export.Not
        (DaoliKernelV2Export.And
          (∀ w : U, PropU w → cert w)
          (∀ w : U, cert w → PropU w))))

end WenEntry

set_option linter.unusedVariables false in
def WenStatement.{w1} : Prop :=
  ∀ (U : Type w1) (Agree : U → U → Prop) (PropU : U → Prop)
    (u₁ u₂ : U)
    (hAgree : WenEntry.hAgree Agree u₁ u₂)
    (hYes : WenEntry.hYes PropU u₁)
    (hNo : WenEntry.hNo PropU u₂)
    (cert : U → Prop)
    (hClosed : WenEntry.hClosed Agree cert),
    WenEntry.conclusion Agree PropU u₁ u₂ cert

theorem wenStatementIsExport : WenStatement.{u} :=
  @DaoliKernelV2Export.canon_k_agreeRefutesClosedCert

namespace DaoEntry

def hAgree {U : Type u} (Agree : U → U → Prop) (u₁ u₂ : U) : Prop :=
  Agree u₁ u₂

def hYes {U : Type u} (PropU : U → Prop) (u₁ : U) : Prop :=
  PropU u₁

def hNo {U : Type u} (PropU : U → Prop) (u₂ : U) : Prop :=
  ¬ PropU u₂

def hClosed {U : Type u} (Agree : U → U → Prop) (cert : U → Prop) : Prop :=
  Dao.Core.Kernel.Observation.Closed Agree cert

def conclusion {U : Type u} (_Agree : U → U → Prop) (PropU : U → Prop)
    (u₁ u₂ : U) (cert : U → Prop) : Prop :=
  ((∀ u : U, cert u → PropU u) → ¬ cert u₁) ∧
  ((∀ u : U, PropU u → cert u) → cert u₂) ∧
  ¬ ((∀ u : U, PropU u → cert u) ∧ (∀ u : U, cert u → PropU u))

end DaoEntry

def DaoStatement.{w1} : Prop :=
  ∀ {U : Type w1} {Agree : U → U → Prop} {PropU : U → Prop}
    {u₁ u₂ : U},
    DaoEntry.hAgree Agree u₁ u₂ →
    DaoEntry.hYes PropU u₁ →
    DaoEntry.hNo PropU u₂ →
    ∀ (cert : U → Prop),
      DaoEntry.hClosed Agree cert →
      DaoEntry.conclusion Agree PropU u₁ u₂ cert

theorem daoStatementIsDao : DaoStatement.{u} :=
  @Dao.Core.Kernel.Observation.agreeRefutesClosedCert

section Substitutions
set_option linter.unusedVariables false

def sigmaU (U : Type u) (Agree : U → U → Prop) (PropU : U → Prop) (u₁ u₂ : U)
    (hAgree : WenEntry.hAgree Agree u₁ u₂) (hYes : WenEntry.hYes PropU u₁)
    (hNo : WenEntry.hNo PropU u₂) (cert : U → Prop)
    (hClosed : WenEntry.hClosed Agree cert) : Type u := U

def sigmaAgree (U : Type u) (Agree : U → U → Prop) (PropU : U → Prop) (u₁ u₂ : U)
    (hAgree : WenEntry.hAgree Agree u₁ u₂) (hYes : WenEntry.hYes PropU u₁)
    (hNo : WenEntry.hNo PropU u₂) (cert : U → Prop)
    (hClosed : WenEntry.hClosed Agree cert) : U → U → Prop := Agree

def sigmaPropU (U : Type u) (Agree : U → U → Prop) (PropU : U → Prop) (u₁ u₂ : U)
    (hAgree : WenEntry.hAgree Agree u₁ u₂) (hYes : WenEntry.hYes PropU u₁)
    (hNo : WenEntry.hNo PropU u₂) (cert : U → Prop)
    (hClosed : WenEntry.hClosed Agree cert) : U → Prop := PropU

def sigmaU1 (U : Type u) (Agree : U → U → Prop) (PropU : U → Prop) (u₁ u₂ : U)
    (hAgree : WenEntry.hAgree Agree u₁ u₂) (hYes : WenEntry.hYes PropU u₁)
    (hNo : WenEntry.hNo PropU u₂) (cert : U → Prop)
    (hClosed : WenEntry.hClosed Agree cert) : U := u₁

def sigmaU2 (U : Type u) (Agree : U → U → Prop) (PropU : U → Prop) (u₁ u₂ : U)
    (hAgree : WenEntry.hAgree Agree u₁ u₂) (hYes : WenEntry.hYes PropU u₁)
    (hNo : WenEntry.hNo PropU u₂) (cert : U → Prop)
    (hClosed : WenEntry.hClosed Agree cert) : U := u₂

def sigmaCert (U : Type u) (Agree : U → U → Prop) (PropU : U → Prop) (u₁ u₂ : U)
    (hAgree : WenEntry.hAgree Agree u₁ u₂) (hYes : WenEntry.hYes PropU u₁)
    (hNo : WenEntry.hNo PropU u₂) (cert : U → Prop)
    (hClosed : WenEntry.hClosed Agree cert) : U → Prop := cert

theorem hAgreeGlue (U : Type u) (Agree : U → U → Prop) (PropU : U → Prop) (u₁ u₂ : U)
    (hAgree : WenEntry.hAgree Agree u₁ u₂) (hYes : WenEntry.hYes PropU u₁)
    (hNo : WenEntry.hNo PropU u₂) (cert : U → Prop)
    (hClosed : WenEntry.hClosed Agree cert) :
    DaoEntry.hAgree
      (sigmaAgree U Agree PropU u₁ u₂ hAgree hYes hNo cert hClosed)
      (sigmaU1 U Agree PropU u₁ u₂ hAgree hYes hNo cert hClosed)
      (sigmaU2 U Agree PropU u₁ u₂ hAgree hYes hNo cert hClosed) :=
  hAgree

theorem hYesGlue (U : Type u) (Agree : U → U → Prop) (PropU : U → Prop) (u₁ u₂ : U)
    (hAgree : WenEntry.hAgree Agree u₁ u₂) (hYes : WenEntry.hYes PropU u₁)
    (hNo : WenEntry.hNo PropU u₂) (cert : U → Prop)
    (hClosed : WenEntry.hClosed Agree cert) :
    DaoEntry.hYes
      (sigmaPropU U Agree PropU u₁ u₂ hAgree hYes hNo cert hClosed)
      (sigmaU1 U Agree PropU u₁ u₂ hAgree hYes hNo cert hClosed) :=
  hYes

theorem hNoGlue (U : Type u) (Agree : U → U → Prop) (PropU : U → Prop) (u₁ u₂ : U)
    (hAgree : WenEntry.hAgree Agree u₁ u₂) (hYes : WenEntry.hYes PropU u₁)
    (hNo : WenEntry.hNo PropU u₂) (cert : U → Prop)
    (hClosed : WenEntry.hClosed Agree cert) :
    DaoEntry.hNo
      (sigmaPropU U Agree PropU u₁ u₂ hAgree hYes hNo cert hClosed)
      (sigmaU2 U Agree PropU u₁ u₂ hAgree hYes hNo cert hClosed) :=
  (notIff (PropU u₂)).mp hNo

theorem hClosedGlue (U : Type u) (Agree : U → U → Prop) (PropU : U → Prop) (u₁ u₂ : U)
    (hAgree : WenEntry.hAgree Agree u₁ u₂) (hYes : WenEntry.hYes PropU u₁)
    (hNo : WenEntry.hNo PropU u₂) (cert : U → Prop)
    (hClosed : WenEntry.hClosed Agree cert) :
    DaoEntry.hClosed
      (sigmaAgree U Agree PropU u₁ u₂ hAgree hYes hNo cert hClosed)
      (sigmaCert U Agree PropU u₁ u₂ hAgree hYes hNo cert hClosed) :=
  (closedIff Agree cert).mp hClosed

theorem conclusionGlue (U : Type u) (Agree : U → U → Prop) (PropU : U → Prop) (u₁ u₂ : U)
    (hAgree : WenEntry.hAgree Agree u₁ u₂) (hYes : WenEntry.hYes PropU u₁)
    (hNo : WenEntry.hNo PropU u₂) (cert : U → Prop)
    (hClosed : WenEntry.hClosed Agree cert)
    (hDao : DaoEntry.conclusion
      (sigmaAgree U Agree PropU u₁ u₂ hAgree hYes hNo cert hClosed)
      (sigmaPropU U Agree PropU u₁ u₂ hAgree hYes hNo cert hClosed)
      (sigmaU1 U Agree PropU u₁ u₂ hAgree hYes hNo cert hClosed)
      (sigmaU2 U Agree PropU u₁ u₂ hAgree hYes hNo cert hClosed)
      (sigmaCert U Agree PropU u₁ u₂ hAgree hYes hNo cert hClosed)) :
    WenEntry.conclusion Agree PropU u₁ u₂ cert :=
  (andIff _ _).mpr
    ⟨fun hSound => (notIff (cert u₁)).mpr (hDao.1 hSound),
     (andIff _ _).mpr
       ⟨hDao.2.1,
        (notIff _).mpr (fun hBoth => hDao.2.2 ((andIff _ _).mp hBoth))⟩⟩

end Substitutions

theorem wenFromDao : WenStatement.{u} :=
  fun U Agree PropU u₁ u₂ hAgree hYes hNo cert hClosed =>
    conclusionGlue U Agree PropU u₁ u₂ hAgree hYes hNo cert hClosed
      (@Dao.Core.Kernel.Observation.agreeRefutesClosedCert
        (sigmaU U Agree PropU u₁ u₂ hAgree hYes hNo cert hClosed)
        (sigmaAgree U Agree PropU u₁ u₂ hAgree hYes hNo cert hClosed)
        (sigmaPropU U Agree PropU u₁ u₂ hAgree hYes hNo cert hClosed)
        (sigmaU1 U Agree PropU u₁ u₂ hAgree hYes hNo cert hClosed)
        (sigmaU2 U Agree PropU u₁ u₂ hAgree hYes hNo cert hClosed)
        (hAgreeGlue U Agree PropU u₁ u₂ hAgree hYes hNo cert hClosed)
        (hYesGlue U Agree PropU u₁ u₂ hAgree hYes hNo cert hClosed)
        (hNoGlue U Agree PropU u₁ u₂ hAgree hYes hNo cert hClosed)
        (sigmaCert U Agree PropU u₁ u₂ hAgree hYes hNo cert hClosed)
        (hClosedGlue U Agree PropU u₁ u₂ hAgree hYes hNo cert hClosed))

theorem daoFromWen : DaoStatement.{u} :=
  fun {U Agree PropU u₁ u₂} hAgree hYes hNo cert hClosed =>
    let hWen := DaoliKernelV2Export.canon_k_agreeRefutesClosedCert
      U Agree PropU u₁ u₂ hAgree hYes ((notIff _).mpr hNo) cert ((closedIff _ _).mpr hClosed)
    let hPair := (andIff _ _).mp hWen
    let hRest := (andIff _ _).mp hPair.2
    ⟨fun hSound => (notIff _).mp (hPair.1 hSound),
     hRest.1,
     fun hBoth => ((notIff _).mp hRest.2) ((andIff _ _).mpr hBoth)⟩

def spec : Guard.Spec where
  id := "canon_k_agreeRefutesClosedCert"
  wenZh := "同察拒闭证"
  wenEn := "canon_k_agreeRefutesClosedCert"
  wenUnit := "CANON-K-OBS"
  wenFile := "wen/examples/general/canon/01_kernel_canon.gwen"
  wenThm := ``DaoliKernelV2Export.canon_k_agreeRefutesClosedCert
  daoThm := ``Dao.Core.Kernel.Observation.agreeRefutesClosedCert
  daoFile := "formal/Dao/Core/Kernel/Observation.lean"
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  dataBridges := AgreeRefutesClosedCert.dataBridges
  helpers := []
  wenFromDao := ``wenFromDao
  daoFromWen := ``daoFromWen
  grade := "c"
  relation := "instance"
  specialised := "exact bidirectional equivalence over False/Not/And/Closed bijections (no domain specialization)"
  wenSide := [
    { sort := "carrier", index := 0, name := "U" },
    { sort := "carrier", index := 1, name := "Agree" },
    { sort := "carrier", index := 2, name := "PropU" },
    { sort := "carrier", index := 3, name := "u₁" },
    { sort := "carrier", index := 4, name := "u₂" },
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

#eval Guard.run spec `WenBridges.General.CanonKernel.AgreeRefutesClosedCertBridge

#print axioms wenStatementIsExport
#print axioms daoStatementIsDao
#print axioms hAgreeGlue
#print axioms hYesGlue
#print axioms hNoGlue
#print axioms hClosedGlue
#print axioms conclusionGlue
#print axioms wenFromDao
#print axioms daoFromWen

end AgreeRefutesClosedCertBridge

/-! ## 2. `投影精确当且仅|canon_k_projectionExactIff` ↔ `Unfolding.projectionExactIff` -/

namespace ProjectionExactIff

open WenCone.canon_k_projectionExactIff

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

def listToDao {α : Type u} : DaoliKernelV2Export.canon_k_List α → List α
  | .nil _ => []
  | .cons _ a rest => a :: listToDao rest

def listFromDao {α : Type u} : List α → DaoliKernelV2Export.canon_k_List α
  | [] => .nil α
  | a :: rest => .cons α a (listFromDao rest)

theorem listLeftInv {α : Type u} : ∀ xs : DaoliKernelV2Export.canon_k_List α,
    listFromDao (listToDao xs) = xs
  | .nil _ => Eq.refl _
  | .cons _ a rest => eqCongrArg (DaoliKernelV2Export.canon_k_List.cons α a) (listLeftInv rest)

theorem listRightInv {α : Type u} : ∀ xs : List α, listToDao (listFromDao xs) = xs
  | [] => Eq.refl _
  | a :: rest => eqCongrArg (List.cons a) (listRightInv rest)

def procToDao {S : Type u} {A : Type v}
    (P : DaoliKernelV2Export.canon_k_Process S A) : Dao.Core.Kernel.Unfolding.Process S A where
  step := DaoliKernelV2Export.canon_k_step S A P

def procFromDao {S : Type u} {A : Type v}
    (P : Dao.Core.Kernel.Unfolding.Process S A) : DaoliKernelV2Export.canon_k_Process S A :=
  .mk S A P.step

theorem procStepToDao {S : Type u} {A : Type v}
    (P : DaoliKernelV2Export.canon_k_Process S A) (s : S) (a : A) (t : S) :
    DaoliKernelV2Export.canon_k_step S A P s a t ↔ (procToDao P).step s a t :=
  iffRefl _

theorem procStepFromDao {S : Type u} {A : Type v}
    (P : Dao.Core.Kernel.Unfolding.Process S A) (s : S) (a : A) (t : S) :
    DaoliKernelV2Export.canon_k_step S A (procFromDao P) s a t ↔ P.step s a t :=
  iffRefl _

theorem consInj {α : Type u} {a b : α} {xs ys : List α} (h : a :: xs = b :: ys) :
    a = b ∧ xs = ys :=
  Eq.rec (motive := fun l _ => match l with | [] => True | c :: cs => a = c ∧ xs = cs)
    ⟨Eq.refl a, Eq.refl xs⟩ h

theorem nilNeCons {α : Type u} {a : α} {xs : List α} (h : ([] : List α) = a :: xs) : False :=
  Eq.rec (motive := fun l _ => match l with | [] => True | _ :: _ => False) True.intro h

theorem consNeNil {α : Type u} {a : α} {xs : List α} (h : a :: xs = ([] : List α)) : False :=
  Eq.rec (motive := fun l _ => match l with | [] => False | _ :: _ => True) True.intro h

theorem traceToDaoIff {S : Type u} {A : Type v}
    (P : DaoliKernelV2Export.canon_k_Process S A) :
    ∀ (as : DaoliKernelV2Export.canon_k_List A) (s t : S),
      DaoliKernelV2Export.canon_k_Trace S A P as s t ↔
      Dao.Core.Kernel.Unfolding.Trace (procToDao P) s (listToDao as) t
  | .nil _, s, t =>
    ⟨fun h => Eq.rec (motive := fun z _ => Dao.Core.Kernel.Unfolding.Trace (procToDao P) s [] z)
       (.nil s) ((eqIff s t).mp h),
     fun h =>
       Dao.Core.Kernel.Unfolding.Trace.rec
         (motive := fun a xs b _ =>
           xs = [] → DaoliKernelV2Export.Eq S a b)
         (fun a _ => DaoliKernelV2Export.Eq.refl S a)
         (fun _ _ _ hEq => False.elim (consNeNil hEq))
         h (Eq.refl [])⟩
  | .cons _ a rest, _s, t =>
    let ih := traceToDaoIff P rest
    ⟨fun h =>
       Exists.rec (motive := fun _ => _)
         (fun m hm =>
           let hp := (andIff _ _).mp hm
           .cons hp.1 ((ih m t).mp hp.2))
         ((existsIff _).mp h),
     fun h =>
       Dao.Core.Kernel.Unfolding.Trace.rec
         (motive := fun s0 xs t0 _ =>
           xs = a :: listToDao rest →
           DaoliKernelV2Export.Exists S fun m =>
             DaoliKernelV2Export.And
               (DaoliKernelV2Export.canon_k_step S A P s0 a m)
               (DaoliKernelV2Export.canon_k_Trace S A P rest m t0))
         (fun _ hEq => False.elim (nilNeCons hEq))
         (fun {s0 m0 t0 _hd _tl} hStep hTail _ hEq =>
           let hPair := consInj hEq
           DaoliKernelV2Export.Exists.intro S _ m0
             ((andIff _ _).mpr
               ⟨eqSubst (p := fun x => DaoliKernelV2Export.canon_k_step S A P s0 x m0) hPair.1 hStep,
                (ih m0 t0).mpr
                  (eqSubst (p := fun xs => Dao.Core.Kernel.Unfolding.Trace (procToDao P) m0 xs t0)
                    hPair.2 hTail)⟩))
         h (Eq.refl _)⟩

theorem traceFromDaoIff {S : Type u} {A : Type v}
    (P : Dao.Core.Kernel.Unfolding.Process S A) :
    ∀ (as : List A) (s t : S),
      DaoliKernelV2Export.canon_k_Trace S A (procFromDao P) (listFromDao as) s t ↔
      Dao.Core.Kernel.Unfolding.Trace P s as t
  | [], s, t =>
    ⟨fun h => Eq.rec (motive := fun z _ => Dao.Core.Kernel.Unfolding.Trace P s [] z)
       (.nil s) ((eqIff s t).mp h),
     fun h =>
       Dao.Core.Kernel.Unfolding.Trace.rec
         (motive := fun a xs b _ =>
           xs = [] → DaoliKernelV2Export.Eq S a b)
         (fun a _ => DaoliKernelV2Export.Eq.refl S a)
         (fun _ _ _ hEq => False.elim (consNeNil hEq))
         h (Eq.refl [])⟩
  | a :: rest, _s, t =>
    let ih := traceFromDaoIff P rest
    ⟨fun h =>
       Exists.rec (motive := fun _ => _)
         (fun m hm =>
           let hp := (andIff _ _).mp hm
           .cons hp.1 ((ih m t).mp hp.2))
         ((existsIff _).mp h),
     fun h =>
       Dao.Core.Kernel.Unfolding.Trace.rec
         (motive := fun s0 xs t0 _ =>
           xs = a :: rest →
           DaoliKernelV2Export.Exists S fun m =>
             DaoliKernelV2Export.And
               (P.step s0 a m)
               (DaoliKernelV2Export.canon_k_Trace S A (procFromDao P) (listFromDao rest) m t0))
         (fun _ hEq => False.elim (nilNeCons hEq))
         (fun {s0 m0 t0 _hd _tl} hStep hTail _ hEq =>
           let hPair := consInj hEq
           DaoliKernelV2Export.Exists.intro S _ m0
             ((andIff _ _).mpr
               ⟨eqSubst (p := fun x => P.step s0 x m0) hPair.1 hStep,
                (ih m0 t0).mpr
                  (eqSubst (p := fun xs => Dao.Core.Kernel.Unfolding.Trace P m0 xs t0)
                    hPair.2 hTail)⟩))
         h (Eq.refl _)⟩

def dataBridges : List (Lean.Name × Lean.Name × Lean.Name) := [
  (``DaoliKernelV2Export.Eq, ``Eq, ``eqIff),
  (``DaoliKernelV2Export.And, ``And, ``andIff),
  (``DaoliKernelV2Export.Exists, ``Exists, ``existsIff),
  (``DaoliKernelV2Export.canon_k_List, ``List, ``listLeftInv),
  (``DaoliKernelV2Export.canon_k_Process, ``Dao.Core.Kernel.Unfolding.Process, ``procStepToDao),
  (``DaoliKernelV2Export.canon_k_Trace, ``Dao.Core.Kernel.Unfolding.Trace, ``traceToDaoIff)]

end ProjectionExactIff

namespace ProjectionExactIffBridge

open WenBridges.General.CanonKernel.ProjectionExactIff
open WenCone.canon_k_projectionExactIff

namespace WenEntry

def conclusion (S : Type u) (A : Type v) (O : Type w)
    (P : DaoliKernelV2Export.canon_k_Process S A)
    (Q : DaoliKernelV2Export.canon_k_Process O A)
    (q : S → O) : Prop :=
  DaoliKernelV2Export.And
    (DaoliKernelV2Export.And
      (∀ (s : S) (a : A) (t : S),
        DaoliKernelV2Export.canon_k_step S A P s a t →
        DaoliKernelV2Export.canon_k_step O A Q (q s) a (q t))
      (∀ (s : S) (a : A) (r : O),
        DaoliKernelV2Export.canon_k_step O A Q (q s) a r →
        DaoliKernelV2Export.Exists S fun t =>
          DaoliKernelV2Export.And
            (DaoliKernelV2Export.canon_k_step S A P s a t)
            (DaoliKernelV2Export.Eq O (q t) r)) →
      ∀ (s : S) (as : DaoliKernelV2Export.canon_k_List A) (r : O),
        DaoliKernelV2Export.And
          (DaoliKernelV2Export.canon_k_Trace O A Q as (q s) r →
            DaoliKernelV2Export.Exists S fun t =>
              DaoliKernelV2Export.And
                (DaoliKernelV2Export.canon_k_Trace S A P as s t)
                (DaoliKernelV2Export.Eq O (q t) r))
          ((DaoliKernelV2Export.Exists S fun t =>
              DaoliKernelV2Export.And
                (DaoliKernelV2Export.canon_k_Trace S A P as s t)
                (DaoliKernelV2Export.Eq O (q t) r)) →
            DaoliKernelV2Export.canon_k_Trace O A Q as (q s) r))
    ((∀ (s : S) (as : DaoliKernelV2Export.canon_k_List A) (r : O),
        DaoliKernelV2Export.And
          (DaoliKernelV2Export.canon_k_Trace O A Q as (q s) r →
            DaoliKernelV2Export.Exists S fun t =>
              DaoliKernelV2Export.And
                (DaoliKernelV2Export.canon_k_Trace S A P as s t)
                (DaoliKernelV2Export.Eq O (q t) r))
          ((DaoliKernelV2Export.Exists S fun t =>
              DaoliKernelV2Export.And
                (DaoliKernelV2Export.canon_k_Trace S A P as s t)
                (DaoliKernelV2Export.Eq O (q t) r)) →
            DaoliKernelV2Export.canon_k_Trace O A Q as (q s) r)) →
      DaoliKernelV2Export.And
        (∀ (s : S) (a : A) (t : S),
          DaoliKernelV2Export.canon_k_step S A P s a t →
          DaoliKernelV2Export.canon_k_step O A Q (q s) a (q t))
        (∀ (s : S) (a : A) (r : O),
          DaoliKernelV2Export.canon_k_step O A Q (q s) a r →
          DaoliKernelV2Export.Exists S fun t =>
            DaoliKernelV2Export.And
              (DaoliKernelV2Export.canon_k_step S A P s a t)
              (DaoliKernelV2Export.Eq O (q t) r)))

end WenEntry

set_option linter.unusedVariables false in
def WenStatement.{w1, w2, w3} : Prop :=
  ∀ (S : Type w1) (A : Type w2) (O : Type w3)
    (P : DaoliKernelV2Export.canon_k_Process S A)
    (Q : DaoliKernelV2Export.canon_k_Process O A)
    (q : S → O),
    WenEntry.conclusion S A O P Q q

theorem wenStatementIsExport : WenStatement.{u, v, w} :=
  @DaoliKernelV2Export.canon_k_projectionExactIff

namespace DaoEntry

def conclusion {State : Type u} {Action : Type v} {Other : Type w}
    (P : Dao.Core.Kernel.Unfolding.Process State Action)
    (Q : Dao.Core.Kernel.Unfolding.Process Other Action)
    (q : State → Other) : Prop :=
  ((∀ s a t, P.step s a t → Q.step (q s) a (q t)) ∧
    (∀ s a r, Q.step (q s) a r → ∃ t, P.step s a t ∧ q t = r)) ↔
  (∀ s as r, Dao.Core.Kernel.Unfolding.Trace Q (q s) as r ↔
    ∃ t, Dao.Core.Kernel.Unfolding.Trace P s as t ∧ q t = r)

end DaoEntry

def DaoStatement.{w1, w2, w3} : Prop :=
  ∀ {State : Type w1} {Action : Type w2} {Other : Type w3}
    {P : Dao.Core.Kernel.Unfolding.Process State Action}
    {Q : Dao.Core.Kernel.Unfolding.Process Other Action}
    {q : State → Other},
    DaoEntry.conclusion P Q q

theorem daoStatementIsDao : DaoStatement.{u, v, w} :=
  @Dao.Core.Kernel.Unfolding.projectionExactIff

section Substitutions
set_option linter.unusedVariables false

def sigmaState (S : Type u) (A : Type v) (O : Type w)
    (P : DaoliKernelV2Export.canon_k_Process S A)
    (Q : DaoliKernelV2Export.canon_k_Process O A) (q : S → O) : Type u := S

def sigmaAction (S : Type u) (A : Type v) (O : Type w)
    (P : DaoliKernelV2Export.canon_k_Process S A)
    (Q : DaoliKernelV2Export.canon_k_Process O A) (q : S → O) : Type v := A

def sigmaOther (S : Type u) (A : Type v) (O : Type w)
    (P : DaoliKernelV2Export.canon_k_Process S A)
    (Q : DaoliKernelV2Export.canon_k_Process O A) (q : S → O) : Type w := O

def sigmaP (S : Type u) (A : Type v) (O : Type w)
    (P : DaoliKernelV2Export.canon_k_Process S A)
    (Q : DaoliKernelV2Export.canon_k_Process O A) (q : S → O) :
    Dao.Core.Kernel.Unfolding.Process S A := procToDao P

def sigmaQ (S : Type u) (A : Type v) (O : Type w)
    (P : DaoliKernelV2Export.canon_k_Process S A)
    (Q : DaoliKernelV2Export.canon_k_Process O A) (q : S → O) :
    Dao.Core.Kernel.Unfolding.Process O A := procToDao Q

def sigmaMap (S : Type u) (A : Type v) (O : Type w)
    (P : DaoliKernelV2Export.canon_k_Process S A)
    (Q : DaoliKernelV2Export.canon_k_Process O A) (q : S → O) : S → O := q

theorem conclusionGlue (S : Type u) (A : Type v) (O : Type w)
    (P : DaoliKernelV2Export.canon_k_Process S A)
    (Q : DaoliKernelV2Export.canon_k_Process O A) (q : S → O)
    (hDao : DaoEntry.conclusion
      (sigmaP S A O P Q q) (sigmaQ S A O P Q q) (sigmaMap S A O P Q q)) :
    WenEntry.conclusion S A O P Q q :=
  (andIff _ _).mpr
    ⟨fun hPL s as r =>
       let hPair := (andIff _ _).mp hPL
       let hDaoTr := hDao.mp
         ⟨hPair.1,
          fun s0 a r0 hStep =>
            Exists.rec (motive := fun _ => _)
              (fun t ht =>
                let hp := (andIff _ _).mp ht
                Exists.intro t ⟨hp.1, (eqIff _ _).mp hp.2⟩)
              ((existsIff _).mp (hPair.2 s0 a r0 hStep))⟩
         s (listToDao as) r
       (andIff _ _).mpr
         ⟨fun hQ =>
            Exists.rec (motive := fun _ => _)
              (fun t ht =>
                (existsIff _).mpr
                  (Exists.intro t
                    ((andIff _ _).mpr
                      ⟨(traceToDaoIff P as s t).mpr ht.1, (eqIff _ _).mpr ht.2⟩)))
              (hDaoTr.mp ((traceToDaoIff Q as (q s) r).mp hQ)),
          fun hEx =>
            (traceToDaoIff Q as (q s) r).mpr
              (hDaoTr.mpr
                (Exists.rec (motive := fun _ => _)
                  (fun t ht =>
                    let hp := (andIff _ _).mp ht
                    Exists.intro t ⟨(traceToDaoIff P as s t).mp hp.1, (eqIff _ _).mp hp.2⟩)
                  ((existsIff _).mp hEx)))⟩,
     fun hTr =>
       let hDaoPL := hDao.mpr fun s as r =>
         let hW := (andIff _ _).mp (hTr s (listFromDao as) r)
         have hEqAs : listToDao (listFromDao as) = as := listRightInv as
         ⟨fun hQ =>
            Exists.rec (motive := fun _ => _)
              (fun t ht =>
                let hp := (andIff _ _).mp ht
                Exists.intro t
                  ⟨eqSubst
                     (p := fun xs => Dao.Core.Kernel.Unfolding.Trace (procToDao P) s xs t)
                     hEqAs ((traceToDaoIff P (listFromDao as) s t).mp hp.1),
                   (eqIff _ _).mp hp.2⟩)
              ((existsIff _).mp
                (hW.1 ((traceToDaoIff Q (listFromDao as) (q s) r).mpr
                  (eqSubst
                    (p := fun xs => Dao.Core.Kernel.Unfolding.Trace (procToDao Q) (q s) xs r)
                    (eqSymm hEqAs) hQ)))),
          fun hEx =>
            eqSubst
              (p := fun xs => Dao.Core.Kernel.Unfolding.Trace (procToDao Q) (q s) xs r)
              hEqAs
              ((traceToDaoIff Q (listFromDao as) (q s) r).mp
                (hW.2
                  (Exists.rec (motive := fun _ => _)
                    (fun t ht =>
                      (existsIff _).mpr
                        (Exists.intro t
                          ((andIff _ _).mpr
                            ⟨(traceToDaoIff P (listFromDao as) s t).mpr
                               (eqSubst
                                 (p := fun xs => Dao.Core.Kernel.Unfolding.Trace (procToDao P) s xs t)
                                 (eqSymm hEqAs) ht.1),
                             (eqIff _ _).mpr ht.2⟩)))
                    hEx)))⟩
       (andIff _ _).mpr
         ⟨hDaoPL.1,
          fun s a r hStep =>
            Exists.rec (motive := fun _ => _)
              (fun t ht =>
                (existsIff _).mpr
                  (Exists.intro t ((andIff _ _).mpr ⟨ht.1, (eqIff _ _).mpr ht.2⟩)))
              (hDaoPL.2 s a r hStep)⟩⟩

end Substitutions

theorem wenFromDao : WenStatement.{u, v, w} :=
  fun S A O P Q q =>
    conclusionGlue S A O P Q q
      (@Dao.Core.Kernel.Unfolding.projectionExactIff
        (sigmaState S A O P Q q) (sigmaAction S A O P Q q) (sigmaOther S A O P Q q)
        (sigmaP S A O P Q q) (sigmaQ S A O P Q q) (sigmaMap S A O P Q q))

theorem daoFromWen : DaoStatement.{u, v, w} :=
  fun {State Action Other P Q q} =>
    let hWen := (andIff _ _).mp
      (DaoliKernelV2Export.canon_k_projectionExactIff
        State Action Other (procFromDao P) (procFromDao Q) q)
    ⟨fun ⟨hPres, hLift⟩ s as r =>
       let hW := (andIff _ _).mp
         (hWen.1
           ((andIff _ _).mpr
             ⟨hPres,
              fun s0 a r0 hStep =>
                Exists.rec (motive := fun _ => _)
                  (fun t ht =>
                    (existsIff _).mpr
                      (Exists.intro t ((andIff _ _).mpr ⟨ht.1, (eqIff _ _).mpr ht.2⟩)))
                  (hLift s0 a r0 hStep)⟩)
           s (listFromDao as) r)
       ⟨fun hQ =>
          Exists.rec (motive := fun _ => _)
            (fun t ht =>
              let hp := (andIff _ _).mp ht
              Exists.intro t ⟨(traceFromDaoIff P as s t).mp hp.1, (eqIff _ _).mp hp.2⟩)
            ((existsIff _).mp (hW.1 ((traceFromDaoIff Q as (q s) r).mpr hQ))),
        fun hEx =>
          (traceFromDaoIff Q as (q s) r).mp
            (hW.2
              (Exists.rec (motive := fun _ => _)
                (fun t ht =>
                  (existsIff _).mpr
                    (Exists.intro t
                      ((andIff _ _).mpr
                        ⟨(traceFromDaoIff P as s t).mpr ht.1, (eqIff _ _).mpr ht.2⟩)))
                hEx))⟩,
     fun hTr =>
       let hW := (andIff _ _).mp
         (hWen.2 fun s as r =>
           let hD := hTr s (listToDao as) r
           have hEqAs : listFromDao (listToDao as) = as := listLeftInv as
           (andIff _ _).mpr
             ⟨fun hQ =>
                Exists.rec (motive := fun _ => _)
                  (fun t ht =>
                    (existsIff _).mpr
                      (Exists.intro t
                        ((andIff _ _).mpr
                          ⟨eqSubst
                             (p := fun xs =>
                               DaoliKernelV2Export.canon_k_Trace State Action (procFromDao P) xs s t)
                             hEqAs
                             ((traceFromDaoIff P (listToDao as) s t).mpr ht.1),
                           (eqIff _ _).mpr ht.2⟩)))
                  (hD.mp ((traceFromDaoIff Q (listToDao as) (q s) r).mp
                    (eqSubst
                      (p := fun xs =>
                        DaoliKernelV2Export.canon_k_Trace Other Action (procFromDao Q) xs (q s) r)
                      (eqSymm hEqAs) hQ))),
              fun hEx =>
                eqSubst
                  (p := fun xs =>
                    DaoliKernelV2Export.canon_k_Trace Other Action (procFromDao Q) xs (q s) r)
                  hEqAs
                  ((traceFromDaoIff Q (listToDao as) (q s) r).mpr
                    (hD.mpr
                      (Exists.rec (motive := fun _ => _)
                        (fun t ht =>
                          let hp := (andIff _ _).mp ht
                          Exists.intro t
                            ⟨(traceFromDaoIff P (listToDao as) s t).mp
                               (eqSubst
                                 (p := fun xs =>
                                   DaoliKernelV2Export.canon_k_Trace State Action (procFromDao P) xs s t)
                                 (eqSymm hEqAs) hp.1),
                             (eqIff _ _).mp hp.2⟩)
                        ((existsIff _).mp hEx))))⟩)
       ⟨hW.1,
        fun s a r hStep =>
          Exists.rec (motive := fun _ => _)
            (fun t ht =>
              let hp := (andIff _ _).mp ht
              Exists.intro t ⟨hp.1, (eqIff _ _).mp hp.2⟩)
            ((existsIff _).mp (hW.2 s a r hStep))⟩⟩

def spec : Guard.Spec where
  id := "canon_k_projectionExactIff"
  wenZh := "投影精确当且仅"
  wenEn := "canon_k_projectionExactIff"
  wenUnit := "CANON-K-UNFOLD"
  wenFile := "wen/examples/general/canon/01_kernel_canon.gwen"
  wenThm := ``DaoliKernelV2Export.canon_k_projectionExactIff
  daoThm := ``Dao.Core.Kernel.Unfolding.projectionExactIff
  daoFile := "formal/Dao/Core/Kernel/Unfolding.lean"
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  dataBridges := ProjectionExactIff.dataBridges
  helpers := [``eqSymm, ``eqSubst, ``consInj, ``nilNeCons, ``consNeNil, ``listToDao, ``listFromDao, ``listLeftInv, ``listRightInv,
    ``procToDao, ``procFromDao, ``traceToDaoIff, ``traceFromDaoIff]
  wenFromDao := ``wenFromDao
  daoFromWen := ``daoFromWen
  grade := "c"
  relation := "instance"
  specialised := "exact bidirectional equivalence over constructive List/Process/Trace bijections (no domain specialization)"
  wenSide := [
    { sort := "carrier", index := 0, name := "S" },
    { sort := "carrier", index := 1, name := "A" },
    { sort := "carrier", index := 2, name := "O" },
    { sort := "carrier", index := 3, name := "P" },
    { sort := "carrier", index := 4, name := "Q" },
    { sort := "carrier", index := 5, name := "q" },
    { sort := "conclusion", index := 6, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "carrier", index := 0, name := "State", glue := ``sigmaState },
    { sort := "carrier", index := 1, name := "Action", glue := ``sigmaAction },
    { sort := "carrier", index := 2, name := "Other", glue := ``sigmaOther },
    { sort := "carrier", index := 3, name := "P", glue := ``sigmaP },
    { sort := "carrier", index := 4, name := "Q", glue := ``sigmaQ },
    { sort := "carrier", index := 5, name := "q", glue := ``sigmaMap },
    { sort := "conclusion", index := 6, name := "conclusion",
      entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]

#eval Guard.run spec `WenBridges.General.CanonKernel.ProjectionExactIffBridge

#print axioms wenStatementIsExport
#print axioms daoStatementIsDao
#print axioms conclusionGlue
#print axioms wenFromDao
#print axioms daoFromWen

end ProjectionExactIffBridge

/-! ## 3. `最大定点不动|canon_k_gfpFixed` ↔ `Fixpoint.gfpFixed` -/

namespace GfpFixed

open WenCone.canon_k_gfpFixed

theorem andIff (a b : Prop) : DaoliKernelV2Export.And a b ↔ (a ∧ b) :=
  ⟨fun h => DaoliKernelV2Export.And.rec (motive := fun _ => a ∧ b) (fun x y => And.intro x y) h,
   fun h => And.rec (motive := fun _ => DaoliKernelV2Export.And a b)
     (fun x y => DaoliKernelV2Export.And.intro a b x y) h⟩

theorem existsIff {α : Sort u} (p : α → Prop) : DaoliKernelV2Export.Exists α p ↔ ∃ x, p x :=
  ⟨fun h => DaoliKernelV2Export.Exists.rec (motive := fun _ => ∃ x, p x)
     (fun x hx => Exists.intro x hx) h,
   fun h => Exists.rec (motive := fun _ => DaoliKernelV2Export.Exists α p)
     (fun x hx => DaoliKernelV2Export.Exists.intro α p x hx) h⟩

theorem monotoneOpIff {S : Type u} (F : (S → Prop) → (S → Prop)) :
    DaoliKernelV2Export.canon_k_MonotoneOp S F ↔ Dao.Core.Kernel.Fixpoint.MonotoneOp F :=
  iffRefl _

theorem gfpIff {S : Type u} (F : (S → Prop) → (S → Prop)) (x : S) :
    DaoliKernelV2Export.canon_k_Gfp S F x ↔ Dao.Core.Kernel.Fixpoint.Gfp F x :=
  ⟨fun h =>
     Exists.rec (motive := fun _ => _)
       (fun K hK => Exists.intro K ((andIff _ _).mp hK))
       ((existsIff _).mp h),
   fun h =>
     Exists.rec (motive := fun _ => _)
       (fun K hK => (existsIff _).mpr (Exists.intro K ((andIff _ _).mpr hK)))
       h⟩

def dataBridges : List (Lean.Name × Lean.Name × Lean.Name) := [
  (``DaoliKernelV2Export.And, ``And, ``andIff),
  (``DaoliKernelV2Export.Exists, ``Exists, ``existsIff),
  (``DaoliKernelV2Export.canon_k_MonotoneOp, ``Dao.Core.Kernel.Fixpoint.MonotoneOp, ``monotoneOpIff),
  (``DaoliKernelV2Export.canon_k_Gfp, ``Dao.Core.Kernel.Fixpoint.Gfp, ``gfpIff)]

end GfpFixed

namespace GfpFixedBridge

open WenBridges.General.CanonKernel.GfpFixed
open WenCone.canon_k_gfpFixed

namespace WenEntry

def hMono (S : Type u) (F : (S → Prop) → (S → Prop)) : Prop :=
  DaoliKernelV2Export.canon_k_MonotoneOp S F

def conclusion (S : Type u) (F : (S → Prop) → (S → Prop)) (x : S) : Prop :=
  DaoliKernelV2Export.And
    (DaoliKernelV2Export.canon_k_Gfp S F x → F (DaoliKernelV2Export.canon_k_Gfp S F) x)
    (F (DaoliKernelV2Export.canon_k_Gfp S F) x → DaoliKernelV2Export.canon_k_Gfp S F x)

end WenEntry

set_option linter.unusedVariables false in
def WenStatement.{w1} : Prop :=
  ∀ (S : Type w1) (F : (S → Prop) → (S → Prop))
    (hMono : WenEntry.hMono S F) (x : S),
    WenEntry.conclusion S F x

theorem wenStatementIsExport : WenStatement.{u} :=
  @DaoliKernelV2Export.canon_k_gfpFixed

namespace DaoEntry

def hMono {S : Type u} (F : (S → Prop) → (S → Prop)) : Prop :=
  Dao.Core.Kernel.Fixpoint.MonotoneOp F

def conclusion {S : Type u} (F : (S → Prop) → (S → Prop)) (x : S) : Prop :=
  Dao.Core.Kernel.Fixpoint.Gfp F x ↔ F (Dao.Core.Kernel.Fixpoint.Gfp F) x

end DaoEntry

def DaoStatement.{w1} : Prop :=
  ∀ {S : Type w1} {F : (S → Prop) → (S → Prop)},
    DaoEntry.hMono F → ∀ x : S, DaoEntry.conclusion F x

theorem daoStatementIsDao : DaoStatement.{u} :=
  @Dao.Core.Kernel.Fixpoint.gfpFixed

section Substitutions
set_option linter.unusedVariables false

def sigmaS (S : Type u) (F : (S → Prop) → (S → Prop))
    (hMono : WenEntry.hMono S F) (x : S) : Type u := S

def sigmaF (S : Type u) (F : (S → Prop) → (S → Prop))
    (hMono : WenEntry.hMono S F) (x : S) : (S → Prop) → (S → Prop) := F

def sigmaX (S : Type u) (F : (S → Prop) → (S → Prop))
    (hMono : WenEntry.hMono S F) (x : S) : S := x

theorem hMonoGlue (S : Type u) (F : (S → Prop) → (S → Prop))
    (hMono : WenEntry.hMono S F) (x : S) :
    DaoEntry.hMono (sigmaF S F hMono x) :=
  (monotoneOpIff F).mp hMono

theorem conclusionGlue (S : Type u) (F : (S → Prop) → (S → Prop))
    (hMono : WenEntry.hMono S F) (x : S)
    (hDao : DaoEntry.conclusion (sigmaF S F hMono x) (sigmaX S F hMono x)) :
    WenEntry.conclusion S F x :=
  (andIff _ _).mpr
    ⟨fun hW =>
       hMono (Dao.Core.Kernel.Fixpoint.Gfp F) (DaoliKernelV2Export.canon_k_Gfp S F)
         (fun y hy => (gfpIff F y).mpr hy) x (hDao.mp ((gfpIff F x).mp hW)),
     fun hFW =>
       (gfpIff F x).mpr
         (hDao.mpr
           (hMono (DaoliKernelV2Export.canon_k_Gfp S F) (Dao.Core.Kernel.Fixpoint.Gfp F)
             (fun y hy => (gfpIff F y).mp hy) x hFW))⟩

end Substitutions

theorem wenFromDao : WenStatement.{u} :=
  fun S F hMono x =>
    conclusionGlue S F hMono x
      (@Dao.Core.Kernel.Fixpoint.gfpFixed
        (sigmaS S F hMono x)
        (sigmaF S F hMono x)
        (hMonoGlue S F hMono x)
        (sigmaX S F hMono x))

theorem daoFromWen : DaoStatement.{u} :=
  fun {S F} hMono x =>
    let hWen := (andIff _ _).mp
      (DaoliKernelV2Export.canon_k_gfpFixed S F ((monotoneOpIff F).mpr hMono) x)
    ⟨fun hD =>
       hMono (DaoliKernelV2Export.canon_k_Gfp S F) (Dao.Core.Kernel.Fixpoint.Gfp F)
         (fun y hy => (gfpIff F y).mp hy) x (hWen.1 ((gfpIff F x).mpr hD)),
     fun hFD =>
       (gfpIff F x).mp
         (hWen.2
           (hMono (Dao.Core.Kernel.Fixpoint.Gfp F) (DaoliKernelV2Export.canon_k_Gfp S F)
             (fun y hy => (gfpIff F y).mpr hy) x hFD))⟩

def spec : Guard.Spec where
  id := "canon_k_gfpFixed"
  wenZh := "最大定点不动"
  wenEn := "canon_k_gfpFixed"
  wenUnit := "CANON-K-FIX"
  wenFile := "wen/examples/general/canon/01_kernel_canon.gwen"
  wenThm := ``DaoliKernelV2Export.canon_k_gfpFixed
  daoThm := ``Dao.Core.Kernel.Fixpoint.gfpFixed
  daoFile := "formal/Dao/Core/Kernel/Fixpoint.lean"
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  dataBridges := GfpFixed.dataBridges
  helpers := []
  wenFromDao := ``wenFromDao
  daoFromWen := ``daoFromWen
  grade := "c"
  relation := "instance"
  specialised := "exact bidirectional equivalence over And/Exists/MonotoneOp/Gfp bijections (no domain specialization, zero funext/propext)"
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
    { sort := "carrier", index := 3, name := "x", glue := ``sigmaX },
    { sort := "conclusion", index := 4, name := "conclusion",
      entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]

#eval Guard.run spec `WenBridges.General.CanonKernel.GfpFixedBridge

#print axioms wenStatementIsExport
#print axioms daoStatementIsDao
#print axioms hMonoGlue
#print axioms conclusionGlue
#print axioms wenFromDao
#print axioms daoFromWen

end GfpFixedBridge

/-! ## 4. `前缀因闭|canon_k_prefixFactoredClosed` ↔ `Boundaries.prefixFactoredClosed` -/

namespace PrefixFactoredClosed

open WenCone.canon_k_prefixFactoredClosed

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

theorem closedIff {S : Type u} (R : S → S → Prop) (P : S → Prop) :
    DaoliKernelV2Export.canon_k_Closed S R P ↔ Dao.Core.Kernel.Observation.Closed R P :=
  iffRefl _

def dataBridges : List (Lean.Name × Lean.Name × Lean.Name) := [
  (``DaoliKernelV2Export.Eq, ``Eq, ``eqIff),
  (``DaoliKernelV2Export.Nat, ``Nat, ``natLeftInv),
  (``DaoliKernelV2Export.canon_k_Closed, ``Dao.Core.Kernel.Observation.Closed, ``closedIff)]

end PrefixFactoredClosed

namespace PrefixFactoredClosedBridge

open WenBridges.General.CanonKernel.PrefixFactoredClosed
open WenCone.canon_k_prefixFactoredClosed

namespace WenEntry

def conclusion (Tr : Type u) (Q : Type v)
    (prefixOf : DaoliKernelV2Export.Nat → Tr → Q)
    (T : DaoliKernelV2Export.Nat) (clf : Q → Prop) : Prop :=
  DaoliKernelV2Export.canon_k_Closed Tr
    (fun a b => DaoliKernelV2Export.Eq Q (prefixOf T a) (prefixOf T b))
    (fun t => clf (prefixOf T t))

end WenEntry

set_option linter.unusedVariables false in
def WenStatement.{w1, w2} : Prop :=
  ∀ (Tr : Type w1) (Q : Type w2)
    (prefixOf : DaoliKernelV2Export.Nat → Tr → Q)
    (T : DaoliKernelV2Export.Nat) (clf : Q → Prop),
    WenEntry.conclusion Tr Q prefixOf T clf

theorem wenStatementIsExport : WenStatement.{u, v} :=
  @DaoliKernelV2Export.canon_k_prefixFactoredClosed

namespace DaoEntry

def conclusion {Tr : Type u} {Q : Type v}
    (prefixOf : Nat → Tr → Q) (T : Nat) (clf : Q → Prop) : Prop :=
  Dao.Core.Kernel.Observation.Closed
    (fun a b => prefixOf T a = prefixOf T b)
    (fun t => clf (prefixOf T t))

end DaoEntry

def DaoStatement.{w1, w2} : Prop :=
  ∀ {Tr : Type w1} {Q : Type w2}
    (prefixOf : Nat → Tr → Q) (T : Nat) (clf : Q → Prop),
    DaoEntry.conclusion prefixOf T clf

theorem daoStatementIsDao : DaoStatement.{u, v} :=
  @Dao.Core.Kernel.Boundaries.prefixFactoredClosed

section Substitutions
set_option linter.unusedVariables false

def sigmaTr (Tr : Type u) (Q : Type v) (prefixOf : DaoliKernelV2Export.Nat → Tr → Q)
    (T : DaoliKernelV2Export.Nat) (clf : Q → Prop) : Type u := Tr

def sigmaQ (Tr : Type u) (Q : Type v) (prefixOf : DaoliKernelV2Export.Nat → Tr → Q)
    (T : DaoliKernelV2Export.Nat) (clf : Q → Prop) : Type v := Q

def sigmaPrefixOf (Tr : Type u) (Q : Type v) (prefixOf : DaoliKernelV2Export.Nat → Tr → Q)
    (T : DaoliKernelV2Export.Nat) (clf : Q → Prop) : Nat → Tr → Q :=
  fun n t => prefixOf (natFromDao n) t

def sigmaT (Tr : Type u) (Q : Type v) (prefixOf : DaoliKernelV2Export.Nat → Tr → Q)
    (T : DaoliKernelV2Export.Nat) (clf : Q → Prop) : Nat := natToDao T

def sigmaClf (Tr : Type u) (Q : Type v) (prefixOf : DaoliKernelV2Export.Nat → Tr → Q)
    (T : DaoliKernelV2Export.Nat) (clf : Q → Prop) : Q → Prop := clf

theorem conclusionGlue (Tr : Type u) (Q : Type v)
    (prefixOf : DaoliKernelV2Export.Nat → Tr → Q)
    (T : DaoliKernelV2Export.Nat) (clf : Q → Prop)
    (hDao : DaoEntry.conclusion
      (sigmaPrefixOf Tr Q prefixOf T clf)
      (sigmaT Tr Q prefixOf T clf)
      (sigmaClf Tr Q prefixOf T clf)) :
    WenEntry.conclusion Tr Q prefixOf T clf :=
  fun a ha b hEq =>
    have hK : natFromDao (natToDao T) = T := natLeftInv T
    let hEqDao : prefixOf (natFromDao (natToDao T)) a = prefixOf (natFromDao (natToDao T)) b :=
      eqSubst (p := fun k => prefixOf k a = prefixOf k b) (eqSymm hK) ((eqIff _ _).mp hEq)
    let hADao : clf (prefixOf (natFromDao (natToDao T)) a) :=
      eqSubst (p := fun k => clf (prefixOf k a)) (eqSymm hK) ha
    eqSubst (p := fun k => clf (prefixOf k b)) hK (hDao a hADao b hEqDao)

end Substitutions

theorem wenFromDao : WenStatement.{u, v} :=
  fun Tr Q prefixOf T clf =>
    conclusionGlue Tr Q prefixOf T clf
      (@Dao.Core.Kernel.Boundaries.prefixFactoredClosed
        (sigmaTr Tr Q prefixOf T clf) (sigmaQ Tr Q prefixOf T clf)
        (sigmaPrefixOf Tr Q prefixOf T clf) (sigmaT Tr Q prefixOf T clf)
        (sigmaClf Tr Q prefixOf T clf))

theorem daoFromWen : DaoStatement.{u, v} :=
  fun {Tr Q} prefixOf T clf a ha b hEq =>
    have hK : natToDao (natFromDao T) = T := natRightInv T
    let hWen := DaoliKernelV2Export.canon_k_prefixFactoredClosed
      Tr Q (fun n t => prefixOf (natToDao n) t) (natFromDao T) clf
    let hEqWen : DaoliKernelV2Export.Eq Q
        (prefixOf (natToDao (natFromDao T)) a)
        (prefixOf (natToDao (natFromDao T)) b) :=
      (eqIff _ _).mpr (eqSubst (p := fun k => prefixOf k a = prefixOf k b) (eqSymm hK) hEq)
    let hAWen : clf (prefixOf (natToDao (natFromDao T)) a) :=
      eqSubst (p := fun k => clf (prefixOf k a)) (eqSymm hK) ha
    eqSubst (p := fun k => clf (prefixOf k b)) hK (hWen a hAWen b hEqWen)

def spec : Guard.Spec where
  id := "canon_k_prefixFactoredClosed"
  wenZh := "前缀因闭"
  wenEn := "canon_k_prefixFactoredClosed"
  wenUnit := "CANON-K-BOUND"
  wenFile := "wen/examples/general/canon/01_kernel_canon.gwen"
  wenThm := ``DaoliKernelV2Export.canon_k_prefixFactoredClosed
  daoThm := ``Dao.Core.Kernel.Boundaries.prefixFactoredClosed
  daoFile := "formal/Dao/Core/Kernel/Boundaries.lean"
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  dataBridges := PrefixFactoredClosed.dataBridges
  helpers := [``eqSymm, ``eqSubst, ``natToDao, ``natFromDao, ``natRightInv]
  wenFromDao := ``wenFromDao
  daoFromWen := ``daoFromWen
  grade := "c"
  relation := "instance"
  specialised := "exact bidirectional equivalence over Eq/Nat/Closed bijections (no domain specialization)"
  wenSide := [
    { sort := "carrier", index := 0, name := "Tr" },
    { sort := "carrier", index := 1, name := "Q" },
    { sort := "carrier", index := 2, name := "prefixOf" },
    { sort := "carrier", index := 3, name := "T" },
    { sort := "carrier", index := 4, name := "clf" },
    { sort := "conclusion", index := 5, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "carrier", index := 0, name := "Tr", glue := ``sigmaTr },
    { sort := "carrier", index := 1, name := "Q", glue := ``sigmaQ },
    { sort := "carrier", index := 2, name := "prefixOf", glue := ``sigmaPrefixOf },
    { sort := "carrier", index := 3, name := "T", glue := ``sigmaT },
    { sort := "carrier", index := 4, name := "clf", glue := ``sigmaClf },
    { sort := "conclusion", index := 5, name := "conclusion",
      entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]

#eval Guard.run spec `WenBridges.General.CanonKernel.PrefixFactoredClosedBridge

#print axioms wenStatementIsExport
#print axioms daoStatementIsDao
#print axioms conclusionGlue
#print axioms wenFromDao
#print axioms daoFromWen

end PrefixFactoredClosedBridge

/-! ## 5. `无误前监纵险|canon_k_soundPrefixMonitorPassesBad` ↔ `Boundaries.soundPrefixMonitorPassesBad` -/

namespace SoundPrefixMonitorPassesBad

open WenCone.canon_k_soundPrefixMonitorPassesBad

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

def dataBridges : List (Lean.Name × Lean.Name × Lean.Name) := [
  (``DaoliKernelV2Export.Eq, ``Eq, ``eqIff),
  (``DaoliKernelV2Export.Nat, ``Nat, ``natLeftInv),
  (``DaoliKernelV2Export.Bool, ``Bool, ``boolLeftInv)]

end SoundPrefixMonitorPassesBad

namespace SoundPrefixMonitorPassesBadBridge

open WenBridges.General.CanonKernel.SoundPrefixMonitorPassesBad
open WenCone.canon_k_soundPrefixMonitorPassesBad

namespace WenEntry

def hAgree {Tr : Type u} {Q : Type v}
    (prefixOf : DaoliKernelV2Export.Nat → Tr → Q)
    (T : DaoliKernelV2Export.Nat) (tGood tBad : Tr) : Prop :=
  DaoliKernelV2Export.Eq Q (prefixOf T tGood) (prefixOf T tBad)

def hYes {Tr : Type u} (TailProp : Tr → Prop) (tGood : Tr) : Prop :=
  TailProp tGood

def hSound {Tr : Type u} {Q : Type v}
    (prefixOf : DaoliKernelV2Export.Nat → Tr → Q)
    (T : DaoliKernelV2Export.Nat) (TailProp : Tr → Prop)
    (refutes : Q → DaoliKernelV2Export.Bool) : Prop :=
  ∀ t : Tr, TailProp t →
    DaoliKernelV2Export.Eq DaoliKernelV2Export.Bool (refutes (prefixOf T t)) .false

def conclusion {Tr : Type u} {Q : Type v}
    (prefixOf : DaoliKernelV2Export.Nat → Tr → Q)
    (T : DaoliKernelV2Export.Nat) (tBad : Tr)
    (refutes : Q → DaoliKernelV2Export.Bool) : Prop :=
  DaoliKernelV2Export.Eq DaoliKernelV2Export.Bool (refutes (prefixOf T tBad)) .false

end WenEntry

set_option linter.unusedVariables false in
def WenStatement.{w1, w2} : Prop :=
  ∀ (Tr : Type w1) (Q : Type w2)
    (prefixOf : DaoliKernelV2Export.Nat → Tr → Q)
    (T : DaoliKernelV2Export.Nat) (TailProp : Tr → Prop)
    (tGood tBad : Tr)
    (hAgree : WenEntry.hAgree prefixOf T tGood tBad)
    (hYes : WenEntry.hYes TailProp tGood)
    (refutes : Q → DaoliKernelV2Export.Bool)
    (hSound : WenEntry.hSound prefixOf T TailProp refutes),
    WenEntry.conclusion prefixOf T tBad refutes

theorem wenStatementIsExport : WenStatement.{u, v} :=
  @DaoliKernelV2Export.canon_k_soundPrefixMonitorPassesBad

namespace DaoEntry

def hAgree {Tr : Type u} {Q : Type v}
    (prefixOf : Nat → Tr → Q) (T : Nat) (tGood tBad : Tr) : Prop :=
  prefixOf T tGood = prefixOf T tBad

def hYes {Tr : Type u} (TailProp : Tr → Prop) (tGood : Tr) : Prop :=
  TailProp tGood

def hSound {Tr : Type u} {Q : Type v}
    (prefixOf : Nat → Tr → Q) (T : Nat) (TailProp : Tr → Prop)
    (refutes : Q → Bool) : Prop :=
  ∀ t : Tr, TailProp t → refutes (prefixOf T t) = false

def conclusion {Tr : Type u} {Q : Type v}
    (prefixOf : Nat → Tr → Q) (T : Nat) (tBad : Tr) (refutes : Q → Bool) : Prop :=
  refutes (prefixOf T tBad) = false

end DaoEntry

def DaoStatement.{w1, w2} : Prop :=
  ∀ {Tr : Type w1} {Q : Type w2}
    (prefixOf : Nat → Tr → Q) (T : Nat)
    {TailProp : Tr → Prop} {tGood tBad : Tr},
    DaoEntry.hAgree prefixOf T tGood tBad →
    DaoEntry.hYes TailProp tGood →
    ∀ (refutes : Q → Bool),
      DaoEntry.hSound prefixOf T TailProp refutes →
      DaoEntry.conclusion prefixOf T tBad refutes

theorem daoStatementIsDao : DaoStatement.{u, v} :=
  @Dao.Core.Kernel.Boundaries.soundPrefixMonitorPassesBad

section Substitutions
set_option linter.unusedVariables false

def sigmaTr (Tr : Type u) (Q : Type v) (prefixOf : DaoliKernelV2Export.Nat → Tr → Q)
    (T : DaoliKernelV2Export.Nat) (TailProp : Tr → Prop) (tGood tBad : Tr)
    (hAgree : WenEntry.hAgree prefixOf T tGood tBad) (hYes : WenEntry.hYes TailProp tGood)
    (refutes : Q → DaoliKernelV2Export.Bool)
    (hSound : WenEntry.hSound prefixOf T TailProp refutes) : Type u := Tr

def sigmaQ (Tr : Type u) (Q : Type v) (prefixOf : DaoliKernelV2Export.Nat → Tr → Q)
    (T : DaoliKernelV2Export.Nat) (TailProp : Tr → Prop) (tGood tBad : Tr)
    (hAgree : WenEntry.hAgree prefixOf T tGood tBad) (hYes : WenEntry.hYes TailProp tGood)
    (refutes : Q → DaoliKernelV2Export.Bool)
    (hSound : WenEntry.hSound prefixOf T TailProp refutes) : Type v := Q

def sigmaPrefixOf (Tr : Type u) (Q : Type v) (prefixOf : DaoliKernelV2Export.Nat → Tr → Q)
    (T : DaoliKernelV2Export.Nat) (TailProp : Tr → Prop) (tGood tBad : Tr)
    (hAgree : WenEntry.hAgree prefixOf T tGood tBad) (hYes : WenEntry.hYes TailProp tGood)
    (refutes : Q → DaoliKernelV2Export.Bool)
    (hSound : WenEntry.hSound prefixOf T TailProp refutes) : Nat → Tr → Q :=
  fun n t => prefixOf (natFromDao n) t

def sigmaT (Tr : Type u) (Q : Type v) (prefixOf : DaoliKernelV2Export.Nat → Tr → Q)
    (T : DaoliKernelV2Export.Nat) (TailProp : Tr → Prop) (tGood tBad : Tr)
    (hAgree : WenEntry.hAgree prefixOf T tGood tBad) (hYes : WenEntry.hYes TailProp tGood)
    (refutes : Q → DaoliKernelV2Export.Bool)
    (hSound : WenEntry.hSound prefixOf T TailProp refutes) : Nat := natToDao T

def sigmaTailProp (Tr : Type u) (Q : Type v) (prefixOf : DaoliKernelV2Export.Nat → Tr → Q)
    (T : DaoliKernelV2Export.Nat) (TailProp : Tr → Prop) (tGood tBad : Tr)
    (hAgree : WenEntry.hAgree prefixOf T tGood tBad) (hYes : WenEntry.hYes TailProp tGood)
    (refutes : Q → DaoliKernelV2Export.Bool)
    (hSound : WenEntry.hSound prefixOf T TailProp refutes) : Tr → Prop := TailProp

def sigmaTGood (Tr : Type u) (Q : Type v) (prefixOf : DaoliKernelV2Export.Nat → Tr → Q)
    (T : DaoliKernelV2Export.Nat) (TailProp : Tr → Prop) (tGood tBad : Tr)
    (hAgree : WenEntry.hAgree prefixOf T tGood tBad) (hYes : WenEntry.hYes TailProp tGood)
    (refutes : Q → DaoliKernelV2Export.Bool)
    (hSound : WenEntry.hSound prefixOf T TailProp refutes) : Tr := tGood

def sigmaTBad (Tr : Type u) (Q : Type v) (prefixOf : DaoliKernelV2Export.Nat → Tr → Q)
    (T : DaoliKernelV2Export.Nat) (TailProp : Tr → Prop) (tGood tBad : Tr)
    (hAgree : WenEntry.hAgree prefixOf T tGood tBad) (hYes : WenEntry.hYes TailProp tGood)
    (refutes : Q → DaoliKernelV2Export.Bool)
    (hSound : WenEntry.hSound prefixOf T TailProp refutes) : Tr := tBad

def sigmaRefutes (Tr : Type u) (Q : Type v) (prefixOf : DaoliKernelV2Export.Nat → Tr → Q)
    (T : DaoliKernelV2Export.Nat) (TailProp : Tr → Prop) (tGood tBad : Tr)
    (hAgree : WenEntry.hAgree prefixOf T tGood tBad) (hYes : WenEntry.hYes TailProp tGood)
    (refutes : Q → DaoliKernelV2Export.Bool)
    (hSound : WenEntry.hSound prefixOf T TailProp refutes) : Q → Bool :=
  fun q => boolToDao (refutes q)

theorem hAgreeGlue (Tr : Type u) (Q : Type v) (prefixOf : DaoliKernelV2Export.Nat → Tr → Q)
    (T : DaoliKernelV2Export.Nat) (TailProp : Tr → Prop) (tGood tBad : Tr)
    (hAgree : WenEntry.hAgree prefixOf T tGood tBad) (hYes : WenEntry.hYes TailProp tGood)
    (refutes : Q → DaoliKernelV2Export.Bool)
    (hSound : WenEntry.hSound prefixOf T TailProp refutes) :
    DaoEntry.hAgree
      (sigmaPrefixOf Tr Q prefixOf T TailProp tGood tBad hAgree hYes refutes hSound)
      (sigmaT Tr Q prefixOf T TailProp tGood tBad hAgree hYes refutes hSound)
      (sigmaTGood Tr Q prefixOf T TailProp tGood tBad hAgree hYes refutes hSound)
      (sigmaTBad Tr Q prefixOf T TailProp tGood tBad hAgree hYes refutes hSound) :=
  eqSubst (p := fun k => prefixOf k tGood = prefixOf k tBad) (eqSymm (natLeftInv T))
    ((eqIff _ _).mp hAgree)

theorem hYesGlue (Tr : Type u) (Q : Type v) (prefixOf : DaoliKernelV2Export.Nat → Tr → Q)
    (T : DaoliKernelV2Export.Nat) (TailProp : Tr → Prop) (tGood tBad : Tr)
    (hAgree : WenEntry.hAgree prefixOf T tGood tBad) (hYes : WenEntry.hYes TailProp tGood)
    (refutes : Q → DaoliKernelV2Export.Bool)
    (hSound : WenEntry.hSound prefixOf T TailProp refutes) :
    DaoEntry.hYes
      (sigmaTailProp Tr Q prefixOf T TailProp tGood tBad hAgree hYes refutes hSound)
      (sigmaTGood Tr Q prefixOf T TailProp tGood tBad hAgree hYes refutes hSound) :=
  hYes

theorem hSoundGlue (Tr : Type u) (Q : Type v) (prefixOf : DaoliKernelV2Export.Nat → Tr → Q)
    (T : DaoliKernelV2Export.Nat) (TailProp : Tr → Prop) (tGood tBad : Tr)
    (hAgree : WenEntry.hAgree prefixOf T tGood tBad) (hYes : WenEntry.hYes TailProp tGood)
    (refutes : Q → DaoliKernelV2Export.Bool)
    (hSound : WenEntry.hSound prefixOf T TailProp refutes) :
    DaoEntry.hSound
      (sigmaPrefixOf Tr Q prefixOf T TailProp tGood tBad hAgree hYes refutes hSound)
      (sigmaT Tr Q prefixOf T TailProp tGood tBad hAgree hYes refutes hSound)
      (sigmaTailProp Tr Q prefixOf T TailProp tGood tBad hAgree hYes refutes hSound)
      (sigmaRefutes Tr Q prefixOf T TailProp tGood tBad hAgree hYes refutes hSound) :=
  fun t ht =>
    eqCongrArg boolToDao
      (eqSubst (p := fun k => refutes (prefixOf k t) = .false) (eqSymm (natLeftInv T))
        ((eqIff _ _).mp (hSound t ht)))

theorem conclusionGlue (Tr : Type u) (Q : Type v) (prefixOf : DaoliKernelV2Export.Nat → Tr → Q)
    (T : DaoliKernelV2Export.Nat) (TailProp : Tr → Prop) (tGood tBad : Tr)
    (hAgree : WenEntry.hAgree prefixOf T tGood tBad) (hYes : WenEntry.hYes TailProp tGood)
    (refutes : Q → DaoliKernelV2Export.Bool)
    (hSound : WenEntry.hSound prefixOf T TailProp refutes)
    (hDao : DaoEntry.conclusion
      (sigmaPrefixOf Tr Q prefixOf T TailProp tGood tBad hAgree hYes refutes hSound)
      (sigmaT Tr Q prefixOf T TailProp tGood tBad hAgree hYes refutes hSound)
      (sigmaTBad Tr Q prefixOf T TailProp tGood tBad hAgree hYes refutes hSound)
      (sigmaRefutes Tr Q prefixOf T TailProp tGood tBad hAgree hYes refutes hSound)) :
    WenEntry.conclusion prefixOf T tBad refutes :=
  have h1 : boolFromDao (boolToDao (refutes (prefixOf (natFromDao (natToDao T)) tBad))) =
      boolFromDao false := eqCongrArg boolFromDao hDao
  have h2 : refutes (prefixOf (natFromDao (natToDao T)) tBad) = .false :=
    eqTrans (eqSymm (boolLeftInv _)) h1
  (eqIff _ _).mpr (eqSubst (p := fun k => refutes (prefixOf k tBad) = .false) (natLeftInv T) h2)

end Substitutions

theorem wenFromDao : WenStatement.{u, v} :=
  fun Tr Q prefixOf T TailProp tGood tBad hAgree hYes refutes hSound =>
    conclusionGlue Tr Q prefixOf T TailProp tGood tBad hAgree hYes refutes hSound
      (@Dao.Core.Kernel.Boundaries.soundPrefixMonitorPassesBad
        (sigmaTr Tr Q prefixOf T TailProp tGood tBad hAgree hYes refutes hSound)
        (sigmaQ Tr Q prefixOf T TailProp tGood tBad hAgree hYes refutes hSound)
        (sigmaPrefixOf Tr Q prefixOf T TailProp tGood tBad hAgree hYes refutes hSound)
        (sigmaT Tr Q prefixOf T TailProp tGood tBad hAgree hYes refutes hSound)
        (sigmaTailProp Tr Q prefixOf T TailProp tGood tBad hAgree hYes refutes hSound)
        (sigmaTGood Tr Q prefixOf T TailProp tGood tBad hAgree hYes refutes hSound)
        (sigmaTBad Tr Q prefixOf T TailProp tGood tBad hAgree hYes refutes hSound)
        (hAgreeGlue Tr Q prefixOf T TailProp tGood tBad hAgree hYes refutes hSound)
        (hYesGlue Tr Q prefixOf T TailProp tGood tBad hAgree hYes refutes hSound)
        (sigmaRefutes Tr Q prefixOf T TailProp tGood tBad hAgree hYes refutes hSound)
        (hSoundGlue Tr Q prefixOf T TailProp tGood tBad hAgree hYes refutes hSound))

theorem daoFromWen : DaoStatement.{u, v} :=
  fun {Tr Q} prefixOf T {TailProp tGood tBad} hAgree hYes refutes hSound =>
    let hWen := DaoliKernelV2Export.canon_k_soundPrefixMonitorPassesBad
      Tr Q (fun n t => prefixOf (natToDao n) t) (natFromDao T) TailProp tGood tBad
      ((eqIff _ _).mpr
        (eqSubst (p := fun k => prefixOf k tGood = prefixOf k tBad) (eqSymm (natRightInv T)) hAgree))
      hYes
      (fun q => boolFromDao (refutes q))
      (fun t ht =>
        (eqIff _ _).mpr
          (eqCongrArg boolFromDao
            (eqSubst (p := fun k => refutes (prefixOf k t) = false) (eqSymm (natRightInv T))
              (hSound t ht))))
    have h1 : boolToDao (boolFromDao (refutes (prefixOf (natToDao (natFromDao T)) tBad))) =
        boolToDao .false := eqCongrArg boolToDao ((eqIff _ _).mp hWen)
    have h2 : refutes (prefixOf (natToDao (natFromDao T)) tBad) = false :=
      eqTrans (eqSymm (boolRightInv _)) h1
    eqSubst (p := fun k => refutes (prefixOf k tBad) = false) (natRightInv T) h2

def spec : Guard.Spec where
  id := "canon_k_soundPrefixMonitorPassesBad"
  wenZh := "无误前监纵险"
  wenEn := "canon_k_soundPrefixMonitorPassesBad"
  wenUnit := "CANON-K-BOUND"
  wenFile := "wen/examples/general/canon/01_kernel_canon.gwen"
  wenThm := ``DaoliKernelV2Export.canon_k_soundPrefixMonitorPassesBad
  daoThm := ``Dao.Core.Kernel.Boundaries.soundPrefixMonitorPassesBad
  daoFile := "formal/Dao/Core/Kernel/Boundaries.lean"
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  dataBridges := SoundPrefixMonitorPassesBad.dataBridges
  helpers := [``eqSymm, ``eqTrans, ``eqCongrArg, ``eqSubst,
    ``natToDao, ``natFromDao, ``natRightInv, ``boolToDao, ``boolFromDao, ``boolRightInv]
  wenFromDao := ``wenFromDao
  daoFromWen := ``daoFromWen
  grade := "c"
  relation := "instance"
  specialised := "exact bidirectional equivalence over Eq/Nat/Bool bijections (no domain specialization)"
  wenSide := [
    { sort := "carrier", index := 0, name := "Tr" },
    { sort := "carrier", index := 1, name := "Q" },
    { sort := "carrier", index := 2, name := "prefixOf" },
    { sort := "carrier", index := 3, name := "T" },
    { sort := "carrier", index := 4, name := "TailProp" },
    { sort := "carrier", index := 5, name := "tGood" },
    { sort := "carrier", index := 6, name := "tBad" },
    { sort := "premise", index := 7, name := "hAgree", entry := ``WenEntry.hAgree },
    { sort := "premise", index := 8, name := "hYes", entry := ``WenEntry.hYes },
    { sort := "carrier", index := 9, name := "refutes" },
    { sort := "premise", index := 10, name := "hSound", entry := ``WenEntry.hSound },
    { sort := "conclusion", index := 11, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "carrier", index := 0, name := "Tr", glue := ``sigmaTr },
    { sort := "carrier", index := 1, name := "Q", glue := ``sigmaQ },
    { sort := "carrier", index := 2, name := "prefixOf", glue := ``sigmaPrefixOf },
    { sort := "carrier", index := 3, name := "T", glue := ``sigmaT },
    { sort := "carrier", index := 4, name := "TailProp", glue := ``sigmaTailProp },
    { sort := "carrier", index := 5, name := "tGood", glue := ``sigmaTGood },
    { sort := "carrier", index := 6, name := "tBad", glue := ``sigmaTBad },
    { sort := "premise", index := 7, name := "hAgree", entry := ``DaoEntry.hAgree, glue := ``hAgreeGlue },
    { sort := "premise", index := 8, name := "hYes", entry := ``DaoEntry.hYes, glue := ``hYesGlue },
    { sort := "carrier", index := 9, name := "refutes", glue := ``sigmaRefutes },
    { sort := "premise", index := 10, name := "hSound", entry := ``DaoEntry.hSound, glue := ``hSoundGlue },
    { sort := "conclusion", index := 11, name := "conclusion",
      entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]

#eval Guard.run spec `WenBridges.General.CanonKernel.SoundPrefixMonitorPassesBadBridge

#print axioms wenStatementIsExport
#print axioms daoStatementIsDao
#print axioms hAgreeGlue
#print axioms hYesGlue
#print axioms hSoundGlue
#print axioms conclusionGlue
#print axioms wenFromDao
#print axioms daoFromWen

end SoundPrefixMonitorPassesBadBridge

/-! ## 6. `参独不推|canon_k_paramIndepNotEntails` ↔ `Boundaries.ParamIndep.notEntails` -/

namespace ParamIndepNotEntails

open WenCone.canon_k_paramIndepNotEntails

theorem falseIff : DaoliKernelV2Export.False ↔ False :=
  ⟨fun h => DaoliKernelV2Export.False.rec (motive := fun _ => False) h,
   fun h => False.elim h⟩

theorem notIff (p : Prop) : DaoliKernelV2Export.Not p ↔ ¬ p :=
  ⟨fun h hp => falseIff.mp (h hp),
   fun h hp => falseIff.mpr (h hp)⟩

theorem paramIndepIff {D : Type u} {V : Type v} (law : D → V → Prop) :
    DaoliKernelV2Export.canon_k_ParamIndep D V law ↔ Dao.Core.Kernel.Boundaries.ParamIndep law :=
  iffRefl _

def dataBridges : List (Lean.Name × Lean.Name × Lean.Name) := [
  (``DaoliKernelV2Export.False, ``False, ``falseIff),
  (``DaoliKernelV2Export.Not, ``Not, ``notIff),
  (``DaoliKernelV2Export.canon_k_ParamIndep, ``Dao.Core.Kernel.Boundaries.ParamIndep, ``paramIndepIff)]

end ParamIndepNotEntails

namespace ParamIndepNotEntailsBridge

open WenBridges.General.CanonKernel.ParamIndepNotEntails
open WenCone.canon_k_paramIndepNotEntails

namespace WenEntry

def hInd {D : Type u} {V : Type v} (law : D → V → Prop) : Prop :=
  DaoliKernelV2Export.canon_k_ParamIndep D V law

def hEntails {D : Type u} {V : Type v} (law : D → V → Prop) (Target : V → Prop) : Prop :=
  ∀ (d : D) (v : V), law d v → Target v

def hFails {V : Type v} (Target : V → Prop) (v₀ : V) : Prop :=
  DaoliKernelV2Export.Not (Target v₀)

def conclusion {D : Type u} {V : Type v} (law : D → V → Prop) (d : D) (v : V) : Prop :=
  DaoliKernelV2Export.Not (law d v)

end WenEntry

set_option linter.unusedVariables false in
def WenStatement.{w1, w2} : Prop :=
  ∀ (D : Type w1) (V : Type w2) (law : D → V → Prop)
    (ind : WenEntry.hInd law)
    (Target : V → Prop)
    (entails : WenEntry.hEntails law Target)
    (v₀ : V) (fails : WenEntry.hFails Target v₀)
    (d : D) (v : V),
    WenEntry.conclusion law d v

theorem wenStatementIsExport : WenStatement.{u, v} :=
  @DaoliKernelV2Export.canon_k_paramIndepNotEntails

namespace DaoEntry

def hInd {D : Type u} {V : Type v} (law : D → V → Prop) : Prop :=
  Dao.Core.Kernel.Boundaries.ParamIndep law

def hEntails {D : Type u} {V : Type v} (law : D → V → Prop) (Target : V → Prop) : Prop :=
  ∀ (d : D) (v : V), law d v → Target v

def hFails {V : Type v} (Target : V → Prop) (v₀ : V) : Prop :=
  ¬ Target v₀

def conclusion {D : Type u} {V : Type v} (law : D → V → Prop) (d : D) (v : V) : Prop :=
  ¬ law d v

end DaoEntry

def DaoStatement.{w1, w2} : Prop :=
  ∀ {D : Type w1} {V : Type w2} {law : D → V → Prop},
    DaoEntry.hInd law →
    ∀ {Target : V → Prop},
      DaoEntry.hEntails law Target →
      ∀ {v₀ : V},
        DaoEntry.hFails Target v₀ →
        ∀ {d : D} {v : V},
          DaoEntry.conclusion law d v

theorem daoStatementIsDao : DaoStatement.{u, v} :=
  @Dao.Core.Kernel.Boundaries.ParamIndep.notEntails

section Substitutions
set_option linter.unusedVariables false

def sigmaD (D : Type u) (V : Type v) (law : D → V → Prop)
    (ind : WenEntry.hInd law) (Target : V → Prop)
    (entails : WenEntry.hEntails law Target) (v₀ : V)
    (fails : WenEntry.hFails Target v₀) (d : D) (v : V) : Type u := D

def sigmaV (D : Type u) (V : Type v) (law : D → V → Prop)
    (ind : WenEntry.hInd law) (Target : V → Prop)
    (entails : WenEntry.hEntails law Target) (v₀ : V)
    (fails : WenEntry.hFails Target v₀) (d : D) (v : V) : Type v := V

def sigmaLaw (D : Type u) (V : Type v) (law : D → V → Prop)
    (ind : WenEntry.hInd law) (Target : V → Prop)
    (entails : WenEntry.hEntails law Target) (v₀ : V)
    (fails : WenEntry.hFails Target v₀) (d : D) (v : V) : D → V → Prop := law

def sigmaTarget (D : Type u) (V : Type v) (law : D → V → Prop)
    (ind : WenEntry.hInd law) (Target : V → Prop)
    (entails : WenEntry.hEntails law Target) (v₀ : V)
    (fails : WenEntry.hFails Target v₀) (d : D) (v : V) : V → Prop := Target

def sigmaV0 (D : Type u) (V : Type v) (law : D → V → Prop)
    (ind : WenEntry.hInd law) (Target : V → Prop)
    (entails : WenEntry.hEntails law Target) (v₀ : V)
    (fails : WenEntry.hFails Target v₀) (d : D) (v : V) : V := v₀

def sigmaDd (D : Type u) (V : Type v) (law : D → V → Prop)
    (ind : WenEntry.hInd law) (Target : V → Prop)
    (entails : WenEntry.hEntails law Target) (v₀ : V)
    (fails : WenEntry.hFails Target v₀) (d : D) (v : V) : D := d

def sigmaVv (D : Type u) (V : Type v) (law : D → V → Prop)
    (ind : WenEntry.hInd law) (Target : V → Prop)
    (entails : WenEntry.hEntails law Target) (v₀ : V)
    (fails : WenEntry.hFails Target v₀) (d : D) (v : V) : V := v

theorem indGlue (D : Type u) (V : Type v) (law : D → V → Prop)
    (ind : WenEntry.hInd law) (Target : V → Prop)
    (entails : WenEntry.hEntails law Target) (v₀ : V)
    (fails : WenEntry.hFails Target v₀) (d : D) (v : V) :
    DaoEntry.hInd (sigmaLaw D V law ind Target entails v₀ fails d v) :=
  (paramIndepIff law).mp ind

theorem entailsGlue (D : Type u) (V : Type v) (law : D → V → Prop)
    (ind : WenEntry.hInd law) (Target : V → Prop)
    (entails : WenEntry.hEntails law Target) (v₀ : V)
    (fails : WenEntry.hFails Target v₀) (d : D) (v : V) :
    DaoEntry.hEntails
      (sigmaLaw D V law ind Target entails v₀ fails d v)
      (sigmaTarget D V law ind Target entails v₀ fails d v) :=
  entails

theorem failsGlue (D : Type u) (V : Type v) (law : D → V → Prop)
    (ind : WenEntry.hInd law) (Target : V → Prop)
    (entails : WenEntry.hEntails law Target) (v₀ : V)
    (fails : WenEntry.hFails Target v₀) (d : D) (v : V) :
    DaoEntry.hFails
      (sigmaTarget D V law ind Target entails v₀ fails d v)
      (sigmaV0 D V law ind Target entails v₀ fails d v) :=
  (notIff (Target v₀)).mp fails

theorem conclusionGlue (D : Type u) (V : Type v) (law : D → V → Prop)
    (ind : WenEntry.hInd law) (Target : V → Prop)
    (entails : WenEntry.hEntails law Target) (v₀ : V)
    (fails : WenEntry.hFails Target v₀) (d : D) (v : V)
    (hDao : DaoEntry.conclusion
      (sigmaLaw D V law ind Target entails v₀ fails d v)
      (sigmaDd D V law ind Target entails v₀ fails d v)
      (sigmaVv D V law ind Target entails v₀ fails d v)) :
    WenEntry.conclusion law d v :=
  (notIff (law d v)).mpr hDao

end Substitutions

theorem wenFromDao : WenStatement.{u, v} :=
  fun D V law ind Target entails v₀ fails d v =>
    conclusionGlue D V law ind Target entails v₀ fails d v
      (@Dao.Core.Kernel.Boundaries.ParamIndep.notEntails
        (sigmaD D V law ind Target entails v₀ fails d v)
        (sigmaV D V law ind Target entails v₀ fails d v)
        (sigmaLaw D V law ind Target entails v₀ fails d v)
        (indGlue D V law ind Target entails v₀ fails d v)
        (sigmaTarget D V law ind Target entails v₀ fails d v)
        (entailsGlue D V law ind Target entails v₀ fails d v)
        (sigmaV0 D V law ind Target entails v₀ fails d v)
        (failsGlue D V law ind Target entails v₀ fails d v)
        (sigmaDd D V law ind Target entails v₀ fails d v)
        (sigmaVv D V law ind Target entails v₀ fails d v))

theorem daoFromWen : DaoStatement.{u, v} :=
  fun {D V law} ind {Target} entails {v₀} fails {d v} =>
    (notIff (law d v)).mp
      (DaoliKernelV2Export.canon_k_paramIndepNotEntails
        D V law ((paramIndepIff law).mpr ind)
        Target entails v₀ ((notIff (Target v₀)).mpr fails) d v)

def spec : Guard.Spec where
  id := "canon_k_paramIndepNotEntails"
  wenZh := "参独不推"
  wenEn := "canon_k_paramIndepNotEntails"
  wenUnit := "CANON-K-BOUND"
  wenFile := "wen/examples/general/canon/01_kernel_canon.gwen"
  wenThm := ``DaoliKernelV2Export.canon_k_paramIndepNotEntails
  daoThm := ``Dao.Core.Kernel.Boundaries.ParamIndep.notEntails
  daoFile := "formal/Dao/Core/Kernel/Boundaries.lean"
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  dataBridges := ParamIndepNotEntails.dataBridges
  helpers := []
  wenFromDao := ``wenFromDao
  daoFromWen := ``daoFromWen
  grade := "c"
  relation := "instance"
  specialised := "exact bidirectional equivalence over False/Not/ParamIndep bijections (no domain specialization)"
  wenSide := [
    { sort := "carrier", index := 0, name := "D" },
    { sort := "carrier", index := 1, name := "V" },
    { sort := "carrier", index := 2, name := "law" },
    { sort := "premise", index := 3, name := "ind", entry := ``WenEntry.hInd },
    { sort := "carrier", index := 4, name := "Target" },
    { sort := "premise", index := 5, name := "entails", entry := ``WenEntry.hEntails },
    { sort := "carrier", index := 6, name := "v₀" },
    { sort := "premise", index := 7, name := "fails", entry := ``WenEntry.hFails },
    { sort := "carrier", index := 8, name := "d" },
    { sort := "carrier", index := 9, name := "v" },
    { sort := "conclusion", index := 10, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "carrier", index := 0, name := "D", glue := ``sigmaD },
    { sort := "carrier", index := 1, name := "V", glue := ``sigmaV },
    { sort := "carrier", index := 2, name := "law", glue := ``sigmaLaw },
    { sort := "premise", index := 3, name := "ind", entry := ``DaoEntry.hInd, glue := ``indGlue },
    { sort := "carrier", index := 4, name := "Target", glue := ``sigmaTarget },
    { sort := "premise", index := 5, name := "entails", entry := ``DaoEntry.hEntails, glue := ``entailsGlue },
    { sort := "carrier", index := 6, name := "v₀", glue := ``sigmaV0 },
    { sort := "premise", index := 7, name := "fails", entry := ``DaoEntry.hFails, glue := ``failsGlue },
    { sort := "carrier", index := 8, name := "d", glue := ``sigmaDd },
    { sort := "carrier", index := 9, name := "v", glue := ``sigmaVv },
    { sort := "conclusion", index := 10, name := "conclusion",
      entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]

#eval Guard.run spec `WenBridges.General.CanonKernel.ParamIndepNotEntailsBridge

#print axioms wenStatementIsExport
#print axioms daoStatementIsDao
#print axioms indGlue
#print axioms entailsGlue
#print axioms failsGlue
#print axioms conclusionGlue
#print axioms wenFromDao
#print axioms daoFromWen

end ParamIndepNotEntailsBridge

/-! ## 7. `隙不可言|canon_k_gapUnsaid` ↔ `Openness.gapUnsaid` -/

namespace GapUnsaid

open WenCone.canon_k_gapUnsaid

theorem falseIff : DaoliKernelV2Export.False ↔ False :=
  ⟨fun h => DaoliKernelV2Export.False.rec (motive := fun _ => False) h,
   fun h => False.elim h⟩

theorem notIff (p : Prop) : DaoliKernelV2Export.Not p ↔ ¬ p :=
  ⟨fun h hp => falseIff.mp (h hp),
   fun h hp => falseIff.mpr (h hp)⟩

theorem existsIff {α : Sort u} (p : α → Prop) : DaoliKernelV2Export.Exists α p ↔ ∃ x, p x :=
  ⟨fun h => DaoliKernelV2Export.Exists.rec (motive := fun _ => ∃ x, p x)
     (fun x hx => Exists.intro x hx) h,
   fun h => Exists.rec (motive := fun _ => DaoliKernelV2Export.Exists α p)
     (fun x hx => DaoliKernelV2Export.Exists.intro α p x hx) h⟩

theorem movesIff {B : Type v} (same : B → B → Prop) (f : B → B) :
    DaoliKernelV2Export.canon_k_Moves B same f ↔ Dao.Core.Kernel.Openness.Moves same f :=
  ⟨fun h b => (notIff _).mp (h b),
   fun h b => (notIff _).mpr (h b)⟩

theorem saysIff {A : Type u} {B : Type v} (same : B → B → Prop) (ψ : A → A → B) (g : A → B) :
    DaoliKernelV2Export.canon_k_Says A B same ψ g ↔ Dao.Core.Kernel.Openness.Says same ψ g :=
  existsIff (fun a => ∀ x, same (ψ a x) (g x))

def dataBridges : List (Lean.Name × Lean.Name × Lean.Name) := [
  (``DaoliKernelV2Export.False, ``False, ``falseIff),
  (``DaoliKernelV2Export.Not, ``Not, ``notIff),
  (``DaoliKernelV2Export.Exists, ``Exists, ``existsIff),
  (``DaoliKernelV2Export.canon_k_Moves, ``Dao.Core.Kernel.Openness.Moves, ``movesIff),
  (``DaoliKernelV2Export.canon_k_Says, ``Dao.Core.Kernel.Openness.Says, ``saysIff)]

end GapUnsaid

namespace GapUnsaidBridge

open WenBridges.General.CanonKernel.GapUnsaid
open WenCone.canon_k_gapUnsaid

namespace WenEntry

def hMoves {B : Type v} (same : B → B → Prop) (f : B → B) : Prop :=
  DaoliKernelV2Export.canon_k_Moves B same f

def conclusion {A : Type u} {B : Type v}
    (same : B → B → Prop) (f : B → B) (ψ : A → A → B) : Prop :=
  DaoliKernelV2Export.Not
    (DaoliKernelV2Export.canon_k_Says A B same ψ (DaoliKernelV2Export.canon_k_gap A B f ψ))

end WenEntry

set_option linter.unusedVariables false in
def WenStatement.{w1, w2} : Prop :=
  ∀ (A : Type w1) (B : Type w2)
    (same : B → B → Prop) (f : B → B)
    (moves : WenEntry.hMoves same f)
    (ψ : A → A → B),
    WenEntry.conclusion same f ψ

theorem wenStatementIsExport : WenStatement.{u, v} :=
  @DaoliKernelV2Export.canon_k_gapUnsaid

namespace DaoEntry

def hMoves {B : Type v} (same : B → B → Prop) (f : B → B) : Prop :=
  Dao.Core.Kernel.Openness.Moves same f

def conclusion {A : Type u} {B : Type v}
    (same : B → B → Prop) (f : B → B) (ψ : A → A → B) : Prop :=
  ¬ Dao.Core.Kernel.Openness.Says same ψ (Dao.Core.Kernel.Openness.gap f ψ)

end DaoEntry

def DaoStatement.{w1, w2} : Prop :=
  ∀ {A : Type w1} {B : Type w2} {same : B → B → Prop} {f : B → B},
    DaoEntry.hMoves same f → ∀ (ψ : A → A → B), DaoEntry.conclusion same f ψ

theorem daoStatementIsDao : DaoStatement.{u, v} :=
  @Dao.Core.Kernel.Openness.gapUnsaid

section Substitutions
set_option linter.unusedVariables false

def sigmaA (A : Type u) (B : Type v) (same : B → B → Prop) (f : B → B)
    (moves : WenEntry.hMoves same f) (ψ : A → A → B) : Type u := A

def sigmaB (A : Type u) (B : Type v) (same : B → B → Prop) (f : B → B)
    (moves : WenEntry.hMoves same f) (ψ : A → A → B) : Type v := B

def sigmaSame (A : Type u) (B : Type v) (same : B → B → Prop) (f : B → B)
    (moves : WenEntry.hMoves same f) (ψ : A → A → B) : B → B → Prop := same

def sigmaF (A : Type u) (B : Type v) (same : B → B → Prop) (f : B → B)
    (moves : WenEntry.hMoves same f) (ψ : A → A → B) : B → B := f

def sigmaPsi (A : Type u) (B : Type v) (same : B → B → Prop) (f : B → B)
    (moves : WenEntry.hMoves same f) (ψ : A → A → B) : A → A → B := ψ

theorem movesGlue (A : Type u) (B : Type v) (same : B → B → Prop) (f : B → B)
    (moves : WenEntry.hMoves same f) (ψ : A → A → B) :
    DaoEntry.hMoves
      (sigmaSame A B same f moves ψ)
      (sigmaF A B same f moves ψ) :=
  (movesIff same f).mp moves

theorem conclusionGlue (A : Type u) (B : Type v) (same : B → B → Prop) (f : B → B)
    (moves : WenEntry.hMoves same f) (ψ : A → A → B)
    (hDao : DaoEntry.conclusion
      (sigmaSame A B same f moves ψ)
      (sigmaF A B same f moves ψ)
      (sigmaPsi A B same f moves ψ)) :
    WenEntry.conclusion same f ψ :=
  (notIff _).mpr fun hS =>
    hDao ((saysIff same ψ (Dao.Core.Kernel.Openness.gap f ψ)).mp hS)

end Substitutions

theorem wenFromDao : WenStatement.{u, v} :=
  fun A B same f moves ψ =>
    conclusionGlue A B same f moves ψ
      (@Dao.Core.Kernel.Openness.gapUnsaid
        (sigmaA A B same f moves ψ)
        (sigmaB A B same f moves ψ)
        (sigmaSame A B same f moves ψ)
        (sigmaF A B same f moves ψ)
        (movesGlue A B same f moves ψ)
        (sigmaPsi A B same f moves ψ))

theorem daoFromWen : DaoStatement.{u, v} :=
  fun {A B same f} moves ψ =>
    fun hS =>
      (notIff _).mp
        (DaoliKernelV2Export.canon_k_gapUnsaid A B same f ((movesIff same f).mpr moves) ψ)
        ((saysIff same ψ (Dao.Core.Kernel.Openness.gap f ψ)).mpr hS)

def spec : Guard.Spec where
  id := "canon_k_gapUnsaid"
  wenZh := "隙不可言"
  wenEn := "canon_k_gapUnsaid"
  wenUnit := "CANON-K-OPEN"
  wenFile := "wen/examples/general/canon/01_kernel_canon.gwen"
  wenThm := ``DaoliKernelV2Export.canon_k_gapUnsaid
  daoThm := ``Dao.Core.Kernel.Openness.gapUnsaid
  daoFile := "formal/Dao/Core/Kernel/Openness.lean"
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  dataBridges := GapUnsaid.dataBridges
  helpers := []
  wenFromDao := ``wenFromDao
  daoFromWen := ``daoFromWen
  grade := "c"
  relation := "instance"
  specialised := "exact bidirectional equivalence over False/Not/Exists/Moves/Says bijections (no domain specialization)"
  wenSide := [
    { sort := "carrier", index := 0, name := "A" },
    { sort := "carrier", index := 1, name := "B" },
    { sort := "carrier", index := 2, name := "same" },
    { sort := "carrier", index := 3, name := "f" },
    { sort := "premise", index := 4, name := "moves", entry := ``WenEntry.hMoves },
    { sort := "carrier", index := 5, name := "ψ" },
    { sort := "conclusion", index := 6, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "carrier", index := 0, name := "A", glue := ``sigmaA },
    { sort := "carrier", index := 1, name := "B", glue := ``sigmaB },
    { sort := "carrier", index := 2, name := "same", glue := ``sigmaSame },
    { sort := "carrier", index := 3, name := "f", glue := ``sigmaF },
    { sort := "premise", index := 4, name := "moves", entry := ``DaoEntry.hMoves, glue := ``movesGlue },
    { sort := "carrier", index := 5, name := "ψ", glue := ``sigmaPsi },
    { sort := "conclusion", index := 6, name := "conclusion",
      entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]

#eval Guard.run spec `WenBridges.General.CanonKernel.GapUnsaidBridge

#print axioms wenStatementIsExport
#print axioms daoStatementIsDao
#print axioms movesGlue
#print axioms conclusionGlue
#print axioms wenFromDao
#print axioms daoFromWen

end GapUnsaidBridge

end WenBridges.General.CanonKernel
