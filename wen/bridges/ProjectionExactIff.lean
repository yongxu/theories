import WenBridges.Common
import Dao.Core.Kernel.Unfolding

/-!
投精判 and `Dao.Core.Kernel.Unfolding.projectionExactIff`. Use the two labelled step functions as process
records. Conversion preserves the whole action list and both endpoints.
-/

namespace WenBridges.ProjectionExactIff

open WenBridges Dao.Core.Kernel.Unfolding

noncomputable section
universe u v w
set_option linter.unusedVariables false

open WenCone.projection_exact_iff.DaoliKernelV2Export renaming
  And → WAnd, Eq → WEq, Exists → WExists,
  LTrace → WLTrace, List → WList, and_left → WAndLeft,
  and_right → WAndRight

/-- Wen encodes the two implications as a pair. -/
local notation:25 a:26 " ⇔ᵂ " b:26 => WAnd (a → b) (b → a)

theorem eqIff {α : Type w} (x y : α) : WEq α x y ↔ x = y :=
  ⟨fun h => WEq.rec (motive := fun z _ => x = z) rfl h,
   fun h => Eq.rec (motive := fun z _ => WEq α x z) (WEq.refl α x) h⟩

private def wordTo {A : Type v} (xs : WList A) : List A :=
  WList.rec (motive := fun _ => List A) [] (fun a _ rest => a :: rest) xs

private def wordFrom {A : Type v} (xs : List A) : WList A :=
  List.rec (motive := fun _ => WList A) (WList.nil A) (fun a _ rest => WList.cons A a rest) xs

theorem wordBack {A : Type v} (xs : WList A) : wordFrom (wordTo xs) = xs :=
  WList.rec (motive := fun xs => wordFrom (wordTo xs) = xs) rfl
    (fun a rest ih => Eq.rec (motive := fun z _ =>
      WList.cons A a (wordFrom (wordTo rest)) = WList.cons A a z) rfl ih) xs

private theorem wordForward {A : Type v} (xs : List A) : wordTo (wordFrom xs) = xs :=
  List.rec (motive := fun xs => wordTo (wordFrom xs) = xs) rfl
    (fun a rest ih => Eq.rec (motive := fun z _ => a :: wordTo (wordFrom rest) = a :: z) rfl ih) xs

private theorem allWords {A : Type v} {p : WList A → Prop} {q : List A → Prop}
    (e : ∀ xs, p xs ↔ q (wordTo xs)) : (∀ xs, p xs) ↔ ∀ ys, q ys :=
  ⟨fun h ys => Eq.rec (motive := fun z _ => q z) ((e _).mp (h (wordFrom ys))) (wordForward ys),
   fun h xs => (e xs).mpr (h (wordTo xs))⟩

theorem traceIff {S : Type u} {A : Type v} (step : S → A → S → Prop)
    (s : S) (xs : WList A) (t : S) :
    WLTrace S A step s xs t ↔ Trace (Process.mk step) s (wordTo xs) t := by
  constructor
  · intro h
    induction h with
    | nil => exact .nil _
    | cons _ _ _ _ _ e _ ih => exact .cons e ih
  · intro h
    have back {x y : S} {ys : List A} (tr : Trace (Process.mk step) x ys y) :
        WLTrace S A step x (wordFrom ys) y := by
      induction tr with
      | nil => exact WLTrace.nil S A step _
      | cons e _ ih => exact WLTrace.cons S A step _ _ _ _ _ e ih
    exact Eq.rec (motive := fun w _ => WLTrace S A step s w t) (back h) (wordBack xs)

private theorem biIff {a b c d : Prop} (ac : a ↔ c) (bd : b ↔ d) :
    WAnd (a → b) (b → a) ↔ (c ↔ d) :=
  ⟨fun h => WAnd.rec (motive := fun _ => c ↔ d)
    (fun f g => ⟨fun x => bd.mp (f (ac.mpr x)), fun y => ac.mp (g (bd.mpr y))⟩) h,
   fun h => WAnd.intro _ _ (fun x => bd.mpr (h.mp (ac.mp x))) (fun y => ac.mpr (h.mpr (bd.mp y)))⟩

private theorem pairIff {a b c d : Prop} (ac : a ↔ c) (bd : b ↔ d) :
    WAnd a b ↔ c ∧ d :=
  ⟨fun h => WAnd.rec (motive := fun _ => c ∧ d) (fun x y => ⟨ac.mp x, bd.mp y⟩) h,
   fun h => WAnd.intro _ _ (ac.mpr h.1) (bd.mpr h.2)⟩

private theorem existsIff {α : Type u} {p q : α → Prop} (e : ∀ x, p x ↔ q x) :
    WExists α p ↔ ∃ x, q x :=
  ⟨fun h => WExists.rec (motive := fun _ => ∃ x, q x) (fun x hx => ⟨x, (e x).mp hx⟩) h,
   fun ⟨x, hx⟩ => WExists.intro α p x ((e x).mpr hx)⟩

def wenLocal (S : Type u) (A : Type v) (O : Type w) (LP : S → A → S → Prop) (LQ : O → A → O → Prop)
    (q : S → O) : Prop :=
  WAnd (∀ s a t, LP s a t → LQ (q s) a (q t)) (∀ s a r, LQ (q s) a r → WExists S (fun z => WAnd (LP s a z) (WEq O (q z) r)))
def daoLocal (State : Type u) (Action : Type v) (Other : Type w) (P : Process State Action)
    (Q : Process Other Action) (q : State → Other) : Prop :=
  (∀ s a t, P.step s a t → Q.step (q s) a (q t)) ∧ (∀ s a r, Q.step (q s) a r → ∃ z, P.step s a z ∧ q z = r)
def wenTraceExact (S : Type u) (A : Type v) (O : Type w) (LP : S → A → S → Prop) (LQ : O → A → O → Prop)
    (q : S → O) : Prop :=
  ∀ s (xs : WList A) r, (WLTrace O A LQ (q s) xs r) ⇔ᵂ
    (WExists S (fun z => WAnd (WLTrace S A LP s xs z) (WEq O (q z) r)))
def daoTraceExact (State : Type u) (Action : Type v) (Other : Type w) (P : Process State Action)
    (Q : Process Other Action) (q : State → Other) : Prop :=
  ∀ s xs r, Trace Q (q s) xs r ↔ ∃ t, Trace P s xs t ∧ q t = r

namespace WenEntry

def conclusion (S : Type u) (A : Type v) (O : Type w) (LP : S → A → S → Prop) (LQ : O → A → O → Prop)
    (q : S → O) : Prop :=
  (wenLocal S A O LP LQ q) ⇔ᵂ
    (wenTraceExact S A O LP LQ q)

end WenEntry

def WenStatement.{i, j, k} : Prop :=
  ∀ (S : Type i) (A : Type j) (O : Type k) (LP : S → A → S → Prop) (LQ : O → A → O → Prop) (q : S → O),
    WenEntry.conclusion S A O LP LQ q

theorem wenStatementIsExport : WenStatement.{u, v, w} :=
  @WenCone.projection_exact_iff.DaoliKernelV2Export.projection_exact_iff

namespace DaoEntry

def conclusion (State : Type u) (Action : Type v) (Other : Type w) (P : Process State Action)
    (Q : Process Other Action) (q : State → Other) : Prop :=
  daoLocal State Action Other P Q q ↔ daoTraceExact State Action Other P Q q

end DaoEntry

def DaoStatement.{i, j, k} : Prop :=
  ∀ (State : Type i) (Action : Type j) (Other : Type k) (P : Process State Action)
    (Q : Process Other Action) (q : State → Other),
    DaoEntry.conclusion State Action Other P Q q

theorem daoStatementIsDao : DaoStatement.{u, v, w} :=
  @Dao.Core.Kernel.Unfolding.projectionExactIff

/-! The substitutions and glue take the full Wen telescope. -/

def σState (S : Type u) (A : Type v) (O : Type w) (LP : S → A → S → Prop) (LQ : O → A → O → Prop)
    (q : S → O) : Type u := S

def σAction (S : Type u) (A : Type v) (O : Type w) (LP : S → A → S → Prop) (LQ : O → A → O → Prop)
    (q : S → O) : Type v := A

def σOther (S : Type u) (A : Type v) (O : Type w) (LP : S → A → S → Prop) (LQ : O → A → O → Prop)
    (q : S → O) : Type w := O

def σP (S : Type u) (A : Type v) (O : Type w) (LP : S → A → S → Prop) (LQ : O → A → O → Prop)
    (q : S → O) : Process S A := Process.mk LP

def σQ (S : Type u) (A : Type v) (O : Type w) (LP : S → A → S → Prop) (LQ : O → A → O → Prop)
    (q : S → O) : Process O A := Process.mk LQ

def σq (S : Type u) (A : Type v) (O : Type w) (LP : S → A → S → Prop) (LQ : O → A → O → Prop)
    (q : S → O) : S → O := q

theorem conclusionGlue (S : Type u) (A : Type v) (O : Type w) (LP : S → A → S → Prop) (LQ : O → A → O → Prop)
    (q : S → O)
    (h : DaoEntry.conclusion S A O (Process.mk LP) (Process.mk LQ) q) :
    WenEntry.conclusion S A O LP LQ q := by
  have edges : wenLocal S A O LP LQ q ↔ daoLocal S A O (Process.mk LP) (Process.mk LQ) q :=
    pairIff (iffRefl _) (forallCongr fun s => forallCongr fun a => forallCongr fun r =>
      impCongr (iffRefl _) (existsIff fun z => pairIff (iffRefl _) (eqIff _ _)))
  have traces : wenTraceExact S A O LP LQ q ↔ daoTraceExact S A O (Process.mk LP) (Process.mk LQ) q :=
    forallCongr fun s => allWords fun xs => forallCongr fun r =>
      biIff (traceIff LQ (q s) xs r) (existsIff fun z => pairIff (traceIff LP s xs z) (eqIff _ _))
  exact WAnd.intro _ _ (fun localLaw => traces.mpr (h.mp (edges.mp localLaw)))
    (fun traceLaw => edges.mpr (h.mpr (traces.mp traceLaw)))

theorem wenFromDao : WenStatement.{u, v, w} :=
  fun S A O LP LQ q => conclusionGlue S A O LP LQ q
    (@Dao.Core.Kernel.Unfolding.projectionExactIff (σState S A O LP LQ q) (σAction S A O LP LQ q) (σOther S A O LP LQ q) (σP S A O LP LQ q)
    (σQ S A O LP LQ q) (σq S A O LP LQ q))

open WenBridges.Guard in
def spec : Spec where
  id := "projection_exact_iff"
  wenZh := "投精判"
  wenEn := "projection_exact_iff"
  wenUnit := "C2-HORIZON"
  wenFile := "wen/wen-native/01_c1_four_laws.wenz"
  wenCoreFile := "wen/wen-core/01_c1_four_laws.wenc"
  daoFile := "formal/Dao/Core/Kernel/Unfolding.lean"
  wenThm := ``WenCone.projection_exact_iff.DaoliKernelV2Export.projection_exact_iff
  daoThm := ``Dao.Core.Kernel.Unfolding.projectionExactIff
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  wenAnd := ``WAnd
  wenAndIntro := ``WAnd.intro
  wenAndLeft := ``WAndLeft
  wenAndRight := ``WAndRight
  grade := "c"
  relation := "instance"
  specialised := "Use the two labelled step functions as process records. Conversion preserves the whole action list and both endpoints."
  entries := []
  wenSide := [
    { sort := "carrier", index := 0, name := "S" },
    { sort := "carrier", index := 1, name := "A" },
    { sort := "carrier", index := 2, name := "O" },
    { sort := "carrier", index := 3, name := "LP" },
    { sort := "carrier", index := 4, name := "LQ" },
    { sort := "carrier", index := 5, name := "q" },
    { sort := "conclusion", index := 6, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "carrier", index := 0, name := "State", glue := ``σState },
    { sort := "carrier", index := 1, name := "Action", glue := ``σAction },
    { sort := "carrier", index := 2, name := "Other", glue := ``σOther },
    { sort := "carrier", index := 3, name := "P", glue := ``σP },
    { sort := "carrier", index := 4, name := "Q", glue := ``σQ },
    { sort := "carrier", index := 5, name := "q", glue := ``σq },
    { sort := "conclusion", index := 6, name := "conclusion", entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]
  daoFromWen := .anonymous
  wenFromDao := ``wenFromDao
  dataBridges := [
    (``WLTrace, ``Trace, ``traceIff),
    (``WList, ``List, ``wordBack),
    (``WEq, ``Eq, ``eqIff)]
  helpers := []

#eval WenBridges.Guard.run spec `WenBridges.ProjectionExactIff

#print axioms wenStatementIsExport
#print axioms daoStatementIsDao
#print axioms conclusionGlue
#print axioms wenFromDao

end

end WenBridges.ProjectionExactIff
