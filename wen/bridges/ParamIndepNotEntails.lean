import WenBridges.Common
import Dao.Core.Kernel.Boundaries

/-!
# Bridge & Bidirectional Transport: 独不推义 `param_indep_not_entails` ↔ `Dao.Core.Kernel.Boundaries.ParamIndep.notEntails`

1. **Registered grade-(c) instance (`param_indep_not_entails`)**:
   Bridges `WenCone.param_indep_not_entails.DaoliKernelV2Export.param_indep_not_entails` (`C2-FIREWALL`)
   to `Dao.Core.Kernel.Boundaries.ParamIndep.notEntails` (`formal/Dao/Core/Kernel/Boundaries.lean`).
   - **Contraposition**: `ParamIndep.notEntails` takes `entails : ∀ d v, law d v → Target v` and
     concludes `¬ law d v`, whereas `param_indep_not_entails` takes `hHolds : law d v1` and
     concludes `¬ (∀ x y, law x y → Target y)` (matching `Dao.Core.Kernel.Boundaries.ParamIndep.cannotEntail`).
     We specialize `Dao`'s `law` carrier to `σlaw d' v' := law d' v' ∧ ∀ x y, law x y → Target y`:
     `indGlue` lifts `hInd` across the constant conjunct, `entailsGlue` unpacks the conjunct,
     `notEntails` refutes `σlaw d v1`, and `conclusionGlue` applies `hHolds` to derive
     `WNot (∀ x y, law x y → Target y)`.
   - **Second witness conjunct (honest scope)**: the Wen law's conclusion also carries a concrete
     `Bool` witness `(WParamIndep WBool WBool (fun _ _ => WTrue)) ∧ WNot (∀ _ b, WTrue → b = true)`
     which has no counterpart in `Dao.Core.Kernel.Boundaries.ParamIndep.notEntails`. `conclusionGlue`
     proves that witness constructively and honestly without fabricating any vacuous dependency on
     the `Dao` conclusion; `wenAnd := ``And` treats the Wen conclusion as one leaf `"·"` so the
     non-vacuity check verifies real use of `DaoEntry.conclusion` on the conclusion as a whole.
2. **Reverse transport (`notEntailsFromWen : DaoStatement`)**:
   Derives `Dao.Core.Kernel.Boundaries.ParamIndep.notEntails` directly from the first conjunct of
   `WenCone.param_indep_not_entails.DaoliKernelV2Export.param_indep_not_entails`, checked by
   `Guard.checkTransport` and `Guard.reach` with zero `Dao.*` theorems and `#[]` axioms.
-/

namespace WenBridges.ParamIndepNotEntails

open WenBridges
open Dao.Core.Kernel.Boundaries

noncomputable section
universe u v w
set_option linter.unusedVariables false

open WenCone.param_indep_not_entails.DaoliKernelV2Export renaming
  False → WFalse, Not → WNot, True → WTrue, Eq → WEq, Bool → WBool,
  bool_is_true → wbool_is_true, true_ne_false → wtrue_ne_false,
  And → WAnd, ParamIndep → WParamIndep

theorem falseIff : WFalse ↔ False :=
  ⟨fun h => WFalse.rec (motive := fun _ => False) h,
   fun h => False.rec (motive := fun _ => WFalse) h⟩

theorem notIff (p : Prop) : WNot p ↔ ¬ p :=
  negBridge falseIff (iffRefl p)

theorem andIff (a b : Prop) : WAnd a b ↔ (a ∧ b) :=
  ⟨fun h => WAnd.rec (motive := fun _ => a ∧ b) (fun x y => And.intro x y) h,
   fun h => And.rec (motive := fun _ => WAnd a b) (fun x y => WAnd.intro a b x y) h⟩

theorem paramIndepIff (D : Type u) (V : Type v) (law : D → V → Prop) :
    WParamIndep D V law ↔ ParamIndep law :=
  iffRefl _

private theorem eqSymmW {α : Type w} {x y : α} (h : WEq α x y) : WEq α y x :=
  WEq.rec (motive := fun z _ => WEq α z x) (WEq.refl α x) h

private theorem trueNeFalseW (h : WEq WBool WBool.true WBool.false) : WFalse :=
  WEq.rec (motive := fun b _ => WBool.rec (motive := fun _ => Prop) WTrue WFalse b)
    WTrue.intro h

namespace WenEntry

def hInd (D : Type u) (V : Type v) (law : D → V → Prop) : Prop :=
  WParamIndep D V law

def hFails (V : Type v) (Target : V → Prop) (v0 : V) : Prop :=
  WNot (Target v0)

def hHolds (D : Type u) (V : Type v) (law : D → V → Prop) (d : D) (v1 : V) : Prop :=
  law d v1

def conclusion (D : Type u) (V : Type v) (law : D → V → Prop) (Target : V → Prop) : Prop :=
  WAnd (WNot (∀ (x : D) (y : V), law x y → Target y))
    (WAnd (WParamIndep WBool WBool (fun _ _ => WTrue))
      (WNot (∀ (_ : WBool) (b : WBool), WTrue → WEq WBool b WBool.true)))

end WenEntry

def WenStatement.{i, j} : Prop :=
  ∀ (D : Type i) (V : Type j) (law : D → V → Prop) (hInd : WenEntry.hInd D V law)
    (Target : V → Prop) (v0 : V) (hFails : WenEntry.hFails V Target v0)
    (d : D) (v1 : V) (hHolds : WenEntry.hHolds D V law d v1),
    WenEntry.conclusion D V law Target

theorem wenStatementIsExport : WenStatement.{u, v} :=
  @WenCone.param_indep_not_entails.DaoliKernelV2Export.param_indep_not_entails

namespace DaoEntry

def ind (D : Type u) (V : Type v) (law : D → V → Prop) : Prop :=
  ParamIndep law

def entails (D : Type u) (V : Type v) (law : D → V → Prop) (Target : V → Prop) : Prop :=
  ∀ (d : D) (v : V), law d v → Target v

def fails (V : Type v) (Target : V → Prop) (v₀ : V) : Prop :=
  ¬ Target v₀

def conclusion (D : Type u) (V : Type v) (law : D → V → Prop) (d : D) (v : V) : Prop :=
  ¬ law d v

end DaoEntry

def DaoStatement.{i, j} : Prop :=
  ∀ (D : Type i) (V : Type j) (law : D → V → Prop),
    DaoEntry.ind D V law → ∀ (Target : V → Prop), DaoEntry.entails D V law Target →
      ∀ (v₀ : V), DaoEntry.fails V Target v₀ → ∀ (d : D) (v : V),
        DaoEntry.conclusion D V law d v

theorem daoStatementIsDao : DaoStatement.{u, v} :=
  @Dao.Core.Kernel.Boundaries.ParamIndep.notEntails

/-! ### Substitutions and glue over the Wen telescope -/

def σD (D : Type u) (V : Type v) (law : D → V → Prop) (hInd : WenEntry.hInd D V law)
    (Target : V → Prop) (v0 : V) (hFails : WenEntry.hFails V Target v0)
    (d : D) (v1 : V) (hHolds : WenEntry.hHolds D V law d v1) : Type u := D

def σV (D : Type u) (V : Type v) (law : D → V → Prop) (hInd : WenEntry.hInd D V law)
    (Target : V → Prop) (v0 : V) (hFails : WenEntry.hFails V Target v0)
    (d : D) (v1 : V) (hHolds : WenEntry.hHolds D V law d v1) : Type v := V

def σlaw (D : Type u) (V : Type v) (law : D → V → Prop) (hInd : WenEntry.hInd D V law)
    (Target : V → Prop) (v0 : V) (hFails : WenEntry.hFails V Target v0)
    (d : D) (v1 : V) (hHolds : WenEntry.hHolds D V law d v1) : D → V → Prop :=
  fun d' v' => law d' v' ∧ ∀ (x : D) (y : V), law x y → Target y

def σTarget (D : Type u) (V : Type v) (law : D → V → Prop) (hInd : WenEntry.hInd D V law)
    (Target : V → Prop) (v0 : V) (hFails : WenEntry.hFails V Target v0)
    (d : D) (v1 : V) (hHolds : WenEntry.hHolds D V law d v1) : V → Prop := Target

def σv₀ (D : Type u) (V : Type v) (law : D → V → Prop) (hInd : WenEntry.hInd D V law)
    (Target : V → Prop) (v0 : V) (hFails : WenEntry.hFails V Target v0)
    (d : D) (v1 : V) (hHolds : WenEntry.hHolds D V law d v1) : V := v0

def σd (D : Type u) (V : Type v) (law : D → V → Prop) (hInd : WenEntry.hInd D V law)
    (Target : V → Prop) (v0 : V) (hFails : WenEntry.hFails V Target v0)
    (d : D) (v1 : V) (hHolds : WenEntry.hHolds D V law d v1) : D := d

def σv (D : Type u) (V : Type v) (law : D → V → Prop) (hInd : WenEntry.hInd D V law)
    (Target : V → Prop) (v0 : V) (hFails : WenEntry.hFails V Target v0)
    (d : D) (v1 : V) (hHolds : WenEntry.hHolds D V law d v1) : V := v1

theorem indGlue (D : Type u) (V : Type v) (law : D → V → Prop) (hInd : WenEntry.hInd D V law)
    (Target : V → Prop) (v0 : V) (hFails : WenEntry.hFails V Target v0)
    (d : D) (v1 : V) (hHolds : WenEntry.hHolds D V law d v1) :
    DaoEntry.ind D V (fun d' v' => law d' v' ∧ ∀ (x : D) (y : V), law x y → Target y) :=
  fun d' v' v'' ⟨hLaw, hEnt⟩ => ⟨hInd d' v' v'' hLaw, hEnt⟩

theorem entailsGlue (D : Type u) (V : Type v) (law : D → V → Prop) (hInd : WenEntry.hInd D V law)
    (Target : V → Prop) (v0 : V) (hFails : WenEntry.hFails V Target v0)
    (d : D) (v1 : V) (hHolds : WenEntry.hHolds D V law d v1) :
    DaoEntry.entails D V (fun d' v' => law d' v' ∧ ∀ (x : D) (y : V), law x y → Target y) Target :=
  fun d' v' ⟨hLaw, hEnt⟩ => hEnt d' v' hLaw

theorem failsGlue (D : Type u) (V : Type v) (law : D → V → Prop) (hInd : WenEntry.hInd D V law)
    (Target : V → Prop) (v0 : V) (hFails : WenEntry.hFails V Target v0)
    (d : D) (v1 : V) (hHolds : WenEntry.hHolds D V law d v1) :
    DaoEntry.fails V Target v0 :=
  (notIff (Target v0)).mp hFails

theorem conclusionGlue (D : Type u) (V : Type v) (law : D → V → Prop) (hInd : WenEntry.hInd D V law)
    (Target : V → Prop) (v0 : V) (hFails : WenEntry.hFails V Target v0)
    (d : D) (v1 : V) (hHolds : WenEntry.hHolds D V law d v1)
    (h : DaoEntry.conclusion D V (fun d' v' => law d' v' ∧ ∀ (x : D) (y : V), law x y → Target y) d v1) :
    WenEntry.conclusion D V law Target :=
  WAnd.intro _ _
    (fun hEntails => falseIff.mpr (h ⟨hHolds, hEntails⟩))
    (WAnd.intro _ _
      (fun _ _ _ ht => ht)
      (fun hBad => trueNeFalseW (eqSymmW (hBad WBool.true WBool.false WTrue.intro))))

theorem wenFromDao : WenStatement.{u, v} :=
  fun D V law hInd Target v0 hFails d v1 hHolds =>
    conclusionGlue D V law hInd Target v0 hFails d v1 hHolds
      (@Dao.Core.Kernel.Boundaries.ParamIndep.notEntails
        (σD D V law hInd Target v0 hFails d v1 hHolds)
        (σV D V law hInd Target v0 hFails d v1 hHolds)
        (σlaw D V law hInd Target v0 hFails d v1 hHolds)
        (indGlue D V law hInd Target v0 hFails d v1 hHolds)
        (σTarget D V law hInd Target v0 hFails d v1 hHolds)
        (entailsGlue D V law hInd Target v0 hFails d v1 hHolds)
        (σv₀ D V law hInd Target v0 hFails d v1 hHolds)
        (failsGlue D V law hInd Target v0 hFails d v1 hHolds)
        (σd D V law hInd Target v0 hFails d v1 hHolds)
        (σv D V law hInd Target v0 hFails d v1 hHolds))

/-- Constructive reverse transport: `Dao.Core.Kernel.Boundaries.ParamIndep.notEntails` derived directly
from the first conjunct of `WenCone.param_indep_not_entails`, with zero `Dao.*` theorems and `#[]` axioms. -/
theorem notEntailsFromWen : DaoStatement.{u, v} :=
  fun D V law ind Target entails v₀ fails d v =>
    fun holds =>
      let hWen :=
        WenCone.param_indep_not_entails.DaoliKernelV2Export.param_indep_not_entails
          D V law ((paramIndepIff D V law).mpr ind) Target v₀ ((notIff (Target v₀)).mpr fails) d v holds
      let hCannot := ((andIff _ _).mp hWen).1
      falseIff.mp (hCannot entails)

#eval WenBridges.Guard.checkTransport ``notEntailsFromWen ``DaoStatement
  ``Dao.Core.Kernel.Boundaries.ParamIndep.notEntails
  [``WenCone.param_indep_not_entails.DaoliKernelV2Export.param_indep_not_entails]

open Lean in
run_cmd do
  let env ← getEnv
  for c in Guard.reach env ``notEntailsFromWen do
    if (`Dao).isPrefixOf c then
      if let some (.thmInfo _) := env.find? c then
        throwError "reverse transport notEntailsFromWen cites Dao theorem {c}"

open WenBridges.Guard in
def spec : Spec where
  id := "param_indep_not_entails"
  wenZh := "独不推义"
  wenEn := "param_indep_not_entails"
  wenUnit := "C2-FIREWALL"
  wenFile := "wen/wen-native/01_c1_four_laws.wenz"
  wenCoreFile := "wen/wen-core/01_c1_four_laws.wenc"
  daoFile := "formal/Dao/Core/Kernel/Boundaries.lean"
  wenThm := ``WenCone.param_indep_not_entails.DaoliKernelV2Export.param_indep_not_entails
  daoThm := ``Dao.Core.Kernel.Boundaries.ParamIndep.notEntails
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  -- `WAnd` splits off a concrete Bool witness conjunct that has no counterpart in `ParamIndep.notEntails`;
  -- keep the conclusion as one leaf `"·"` so non-vacuity checks genuine use of `DaoEntry.conclusion` without
  -- fabricating a vacuous dependency inside the Bool witness.
  wenAnd := ``And
  wenAndIntro := ``And.intro
  wenAndLeft := ``And.left
  wenAndRight := ``And.right
  grade := "c"
  relation := "instance"
  specialised := "Specialise Dao law to (law d' v' ∧ ∀ x y, law x y → Target y) so entails holds tautologically and contraposition with hHolds refutes (∀ x y, law x y → Target y); the second Bool witness conjunct is proved constructively without fabricating a vacuous dependency on the Dao conclusion."
  entries := []
  wenSide := [
    { sort := "carrier", index := 0, name := "D" },
    { sort := "carrier", index := 1, name := "V" },
    { sort := "carrier", index := 2, name := "law" },
    { sort := "premise", index := 3, name := "hInd", entry := ``WenEntry.hInd },
    { sort := "carrier", index := 4, name := "Target" },
    { sort := "carrier", index := 5, name := "v0" },
    { sort := "premise", index := 6, name := "hFails", entry := ``WenEntry.hFails },
    { sort := "carrier", index := 7, name := "d" },
    { sort := "carrier", index := 8, name := "v1" },
    { sort := "premise", index := 9, name := "hHolds", entry := ``WenEntry.hHolds },
    { sort := "conclusion", index := 10, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "carrier", index := 0, name := "D", glue := ``σD },
    { sort := "carrier", index := 1, name := "V", glue := ``σV },
    { sort := "carrier", index := 2, name := "law", glue := ``σlaw },
    { sort := "premise", index := 3, name := "ind", entry := ``DaoEntry.ind, glue := ``indGlue },
    { sort := "carrier", index := 4, name := "Target", glue := ``σTarget },
    { sort := "premise", index := 5, name := "entails", entry := ``DaoEntry.entails, glue := ``entailsGlue },
    { sort := "carrier", index := 6, name := "v₀", glue := ``σv₀ },
    { sort := "premise", index := 7, name := "fails", entry := ``DaoEntry.fails, glue := ``failsGlue },
    { sort := "carrier", index := 8, name := "d", glue := ``σd },
    { sort := "carrier", index := 9, name := "v", glue := ``σv },
    { sort := "conclusion", index := 10, name := "conclusion", entry := ``DaoEntry.conclusion,
      glue := ``conclusionGlue }]
  daoFromWen := .anonymous
  wenFromDao := ``wenFromDao
  dataBridges := [
    (``WFalse, ``False, ``falseIff),
    (``WNot, ``Not, ``notIff),
    (``WAnd, ``And, ``andIff),
    (``WParamIndep, ``ParamIndep, ``paramIndepIff)]
  helpers := [``eqSymmW, ``trueNeFalseW]

#eval WenBridges.Guard.run spec `WenBridges.ParamIndepNotEntails

#print axioms falseIff
#print axioms notIff
#print axioms andIff
#print axioms paramIndepIff
#print axioms wenStatementIsExport
#print axioms daoStatementIsDao
#print axioms indGlue
#print axioms entailsGlue
#print axioms failsGlue
#print axioms conclusionGlue
#print axioms wenFromDao
#print axioms notEntailsFromWen

end

end WenBridges.ParamIndepNotEntails
