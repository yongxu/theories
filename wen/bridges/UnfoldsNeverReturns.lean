import WenBridges.Common

/-!
# Bridge: 展不归 `unfolds_never_returns` ← `Dao.Core.Kernel.Openness.Unfolds.neverReturns`

Grade (c), **instance** (see `wen/bridges/README.md`). Translates the stage index `WNat` ↔ `Nat`
by constructors (`toNat`/`fromNat`) and reconciles the Wen stage expression `k + (n + 1)` with
Dao's `n + 1 + k` constructively via `WNat.rec` and `Eq.rec`.

Wen side: `wen/wen-native/01_c1_four_laws.wenz`, unit `C2-OPEN` (`wen/wen-core/01_c1_four_laws.wenc`),
exported into `WenCone.unfolds_never_returns.DaoliKernelV2Export.unfolds_never_returns`.
Dao side: `formal/Dao/Core/Kernel/Openness.lean`.
-/

namespace WenBridges.UnfoldsNeverReturns

open WenBridges
open Dao.Core.Kernel.Openness

noncomputable section
universe u v
set_option linter.unusedVariables false

open WenCone.unfolds_never_returns.DaoliKernelV2Export renaming
  False → WFalse, Not → WNot, And → WAnd, and_left → wand_left, and_right → wand_right,
  Exists → WExists, Nat → WNat, add → WAdd, diag_gap → WDiagGap, Says → WSays, Unfolds → WUnfolds

theorem falseIff : WFalse ↔ False :=
  ⟨fun h => WFalse.rec (motive := fun _ => False) h,
   fun h => False.rec (motive := fun _ => WFalse) h⟩

theorem notIff (p : Prop) : WNot p ↔ ¬ p :=
  negBridge falseIff (iffRefl p)

theorem andIff (a b : Prop) : WAnd a b ↔ (a ∧ b) :=
  ⟨fun h => WAnd.rec (motive := fun _ => a ∧ b) (fun x y => And.intro x y) h,
   fun h => And.rec (motive := fun _ => WAnd a b) (fun x y => WAnd.intro a b x y) h⟩

theorem existsIff {α : Sort u} (p : α → Prop) : WExists α p ↔ ∃ x, p x :=
  ⟨fun h => WExists.rec (motive := fun _ => ∃ x, p x) (fun x hx => Exists.intro x hx) h,
   fun h => Exists.rec (motive := fun _ => WExists α p) (fun x hx => WExists.intro α p x hx) h⟩

private def toNat (n : WNat) : Nat :=
  WNat.rec (motive := fun _ => Nat) 0 (fun _ acc => Nat.succ acc) n

private def fromNat (n : Nat) : WNat :=
  Nat.rec (motive := fun _ => WNat) WNat.zero (fun _ acc => WNat.succ acc) n

theorem timeBack (n : WNat) : fromNat (toNat n) = n :=
  WNat.rec (motive := fun n => fromNat (toNat n) = n) (Eq.refl (fromNat (toNat WNat.zero)))
    (fun n ih =>
      Eq.rec (motive := fun x _ => WNat.succ (fromNat (toNat n)) = WNat.succ x)
        (Eq.refl (WNat.succ (fromNat (toNat n)))) ih)
    n

private theorem natBack (n : Nat) : toNat (fromNat n) = n :=
  Nat.rec (motive := fun n => toNat (fromNat n) = n) (Eq.refl 0)
    (fun n ih =>
      Eq.rec (motive := fun x _ => Nat.succ (toNat (fromNat n)) = Nat.succ x)
        (Eq.refl (Nat.succ (toNat (fromNat n)))) ih)
    n

private theorem wAddToNat (k n : WNat) : toNat (WAdd k (WNat.succ n)) = toNat n + 1 + toNat k :=
  WNat.rec (motive := fun k => toNat (WAdd k (WNat.succ n)) = toNat n + 1 + toNat k)
    (Eq.refl (Nat.succ (toNat n)))
    (fun k ih =>
      Eq.rec (motive := fun x _ => Nat.succ (toNat (WAdd k (WNat.succ n))) = Nat.succ x)
        (Eq.refl (Nat.succ (toNat (WAdd k (WNat.succ n))))) ih)
    k

private theorem fromNatAdd (n k : WNat) : fromNat (toNat n + 1 + toNat k) = WAdd k (WNat.succ n) :=
  Eq.rec (motive := fun x _ => fromNat x = WAdd k (WNat.succ n))
    (timeBack (WAdd k (WNat.succ n)))
    (wAddToNat k n)

theorem saysIff (A : Type u) (B : Type v) (same : B → B → Prop) (ψ : A → A → B) (g : A → B) :
    WSays A B same ψ g ↔ Says same ψ g :=
  existsIff (α := A) (fun a => ∀ x : A, same (ψ a x) (g x))

theorem diagGapEq (A : Type u) (B : Type v) (f : B → B) (ψ : A → A → B) :
    WDiagGap A B f ψ = gap f ψ :=
  Eq.refl (fun x => f (ψ x x))

namespace WenEntry

def hMoves (A : Type u) (B : Type v) (same : B → B → Prop) (f : B → B) : Prop :=
  ∀ b : B, WNot (same b (f b))

def U (A : Type u) (B : Type v) (same : B → B → Prop) (f : B → B) (phi : WNat → A → A → B) : Prop :=
  WUnfolds A B same f phi

def conclusion (A : Type u) (B : Type v) (same : B → B → Prop) (phi : WNat → A → A → B)
    (n k : WNat) : Prop :=
  WNot (∀ (g : A → B), WSays A B same (phi (WAdd k (WNat.succ n))) g → WSays A B same (phi n) g)

end WenEntry

def WenStatement.{i, j} : Prop :=
  ∀ (A : Type i) (B : Type j) (same : B → B → Prop) (f : B → B)
    (hMoves : WenEntry.hMoves A B same f) (phi : WNat → A → A → B)
    (U : WenEntry.U A B same f phi) (n k : WNat),
    WenEntry.conclusion A B same phi n k

theorem wenStatementIsExport : WenStatement.{u, v} :=
  @WenCone.unfolds_never_returns.DaoliKernelV2Export.unfolds_never_returns

namespace DaoEntry

def U (A : Type u) (B : Type v) (same : B → B → Prop) (f : B → B) (φ : Nat → A → A → B) : Prop :=
  Unfolds same f φ

def moves (A : Type u) (B : Type v) (same : B → B → Prop) (f : B → B) : Prop :=
  Moves same f

def conclusion (A : Type u) (B : Type v) (same : B → B → Prop) (φ : Nat → A → A → B)
    (n k : Nat) : Prop :=
  ¬ ∀ (g : A → B), Says same (φ (n + 1 + k)) g → Says same (φ n) g

end DaoEntry

def DaoStatement.{i, j} : Prop :=
  ∀ (A : Type i) (B : Type j) (same : B → B → Prop) (f : B → B) (φ : Nat → A → A → B),
    DaoEntry.U A B same f φ → DaoEntry.moves A B same f →
      ∀ (n k : Nat), DaoEntry.conclusion A B same φ n k

theorem daoStatementIsDao : DaoStatement.{u, v} :=
  @Dao.Core.Kernel.Openness.Unfolds.neverReturns

/-! ### Substitutions and glue over the Wen telescope -/

def σA (A : Type u) (B : Type v) (same : B → B → Prop) (f : B → B)
    (hMoves : WenEntry.hMoves A B same f) (phi : WNat → A → A → B)
    (U : WenEntry.U A B same f phi) (n k : WNat) : Type u := A

def σB (A : Type u) (B : Type v) (same : B → B → Prop) (f : B → B)
    (hMoves : WenEntry.hMoves A B same f) (phi : WNat → A → A → B)
    (U : WenEntry.U A B same f phi) (n k : WNat) : Type v := B

def σsame (A : Type u) (B : Type v) (same : B → B → Prop) (f : B → B)
    (hMoves : WenEntry.hMoves A B same f) (phi : WNat → A → A → B)
    (U : WenEntry.U A B same f phi) (n k : WNat) : B → B → Prop := same

def σf (A : Type u) (B : Type v) (same : B → B → Prop) (f : B → B)
    (hMoves : WenEntry.hMoves A B same f) (phi : WNat → A → A → B)
    (U : WenEntry.U A B same f phi) (n k : WNat) : B → B := f

def σφ (A : Type u) (B : Type v) (same : B → B → Prop) (f : B → B)
    (hMoves : WenEntry.hMoves A B same f) (phi : WNat → A → A → B)
    (U : WenEntry.U A B same f phi) (n k : WNat) : Nat → A → A → B :=
  fun m => phi (fromNat m)

def σn (A : Type u) (B : Type v) (same : B → B → Prop) (f : B → B)
    (hMoves : WenEntry.hMoves A B same f) (phi : WNat → A → A → B)
    (U : WenEntry.U A B same f phi) (n k : WNat) : Nat := toNat n

def σk (A : Type u) (B : Type v) (same : B → B → Prop) (f : B → B)
    (hMoves : WenEntry.hMoves A B same f) (phi : WNat → A → A → B)
    (U : WenEntry.U A B same f phi) (n k : WNat) : Nat := toNat k

theorem UGlue (A : Type u) (B : Type v) (same : B → B → Prop) (f : B → B)
    (hMoves : WenEntry.hMoves A B same f) (phi : WNat → A → A → B)
    (U : WenEntry.U A B same f phi) (n k : WNat) :
    DaoEntry.U A B same f (fun m => phi (fromNat m)) :=
  WAnd.rec
    (motive := fun _ => Unfolds same f (fun m => phi (fromNat m)))
    (fun hKeeps hChases =>
      { keeps := fun m g hg =>
          (saysIff A B same (phi (WNat.succ (fromNat m))) g).mp
            (hKeeps (fromNat m) g ((saysIff A B same (phi (fromNat m)) g).mpr hg))
        chases := fun m =>
          (saysIff A B same (phi (WNat.succ (fromNat m))) (gap f (phi (fromNat m)))).mp
            (hChases (fromNat m)) })
    U

theorem movesGlue (A : Type u) (B : Type v) (same : B → B → Prop) (f : B → B)
    (hMoves : WenEntry.hMoves A B same f) (phi : WNat → A → A → B)
    (U : WenEntry.U A B same f phi) (n k : WNat) :
    DaoEntry.moves A B same f :=
  fun b => (notIff (same b (f b))).mp (hMoves b)

theorem conclusionGlue (A : Type u) (B : Type v) (same : B → B → Prop) (f : B → B)
    (hMoves : WenEntry.hMoves A B same f) (phi : WNat → A → A → B)
    (U : WenEntry.U A B same f phi) (n k : WNat)
    (h : DaoEntry.conclusion A B same (fun m => phi (fromNat m)) (toNat n) (toNat k)) :
    WenEntry.conclusion A B same phi n k :=
  (notIff _).mpr fun back =>
    h fun g hg =>
      let hgW : WSays A B same (phi (WAdd k (WNat.succ n))) g :=
        Eq.rec (motive := fun t _ => WSays A B same (phi t) g)
          ((saysIff A B same (phi (fromNat (toNat n + 1 + toNat k))) g).mpr hg)
          (fromNatAdd n k)
      let hnW : WSays A B same (phi n) g := back g hgW
      Eq.rec (motive := fun t _ => Says same (phi t) g)
        ((saysIff A B same (phi n) g).mp hnW)
        (Eq.rec (motive := fun x _ => x = fromNat (toNat n)) (Eq.refl (fromNat (toNat n))) (timeBack n))

theorem wenFromDao : WenStatement.{u, v} :=
  fun A B same f hMoves phi U n k =>
    conclusionGlue A B same f hMoves phi U n k
      (@Dao.Core.Kernel.Openness.Unfolds.neverReturns
        (σA A B same f hMoves phi U n k)
        (σB A B same f hMoves phi U n k)
        (σsame A B same f hMoves phi U n k)
        (σf A B same f hMoves phi U n k)
        (σφ A B same f hMoves phi U n k)
        (UGlue A B same f hMoves phi U n k)
        (movesGlue A B same f hMoves phi U n k)
        (σn A B same f hMoves phi U n k)
        (σk A B same f hMoves phi U n k))

/-- Constructive reverse transport: `Dao.Core.Kernel.Openness.Unfolds.neverReturns` derived directly
from `WenCone.unfolds_never_returns` with zero `Dao.*` theorems and `#[]` axioms. -/
theorem neverReturnsFromWen : DaoStatement.{u, v} :=
  fun A B same f φ U moves n k =>
    fun back =>
      let ⟨hKeeps, hChases⟩ := U
      let phiW : WNat → A → A → B := fun m => φ (toNat m)
      let uW : WenEntry.U A B same f phiW :=
        WAnd.intro _ _
          (fun m g hg =>
            (saysIff A B same (φ (toNat m + 1)) g).mpr
              (hKeeps (toNat m) g ((saysIff A B same (φ (toNat m)) g).mp hg)))
          (fun m =>
            (saysIff A B same (φ (toNat m + 1)) (gap f (φ (toNat m)))).mpr
              (hChases (toNat m)))
      let hMovesW : WenEntry.hMoves A B same f := fun b => (notIff (same b (f b))).mpr (moves b)
      let hWen :=
        WenCone.unfolds_never_returns.DaoliKernelV2Export.unfolds_never_returns
          A B same f hMovesW phiW uW (fromNat n) (fromNat k)
      (notIff _).mp hWen fun g hg =>
        let hg' : Says same (φ (n + 1 + k)) g :=
          Eq.rec (motive := fun m _ => Says same (φ m) g)
            ((saysIff A B same (φ (toNat (WAdd (fromNat k) (WNat.succ (fromNat n))))) g).mp hg)
            (Eq.rec (motive := fun x _ => toNat (WAdd (fromNat k) (WNat.succ (fromNat n))) = n + 1 + x)
              (Eq.rec (motive := fun y _ => toNat (WAdd (fromNat k) (WNat.succ (fromNat n))) = y + 1 + toNat (fromNat k))
                (wAddToNat (fromNat k) (fromNat n))
                (natBack n))
              (natBack k))
        let hn : Says same (φ n) g := back g hg'
        (saysIff A B same (φ (toNat (fromNat n))) g).mpr
          (Eq.rec (motive := fun m _ => Says same (φ m) g) hn
            (Eq.rec (motive := fun x _ => x = toNat (fromNat n)) (Eq.refl (toNat (fromNat n))) (natBack n)))

#eval WenBridges.Guard.checkTransport ``neverReturnsFromWen ``DaoStatement
  ``Dao.Core.Kernel.Openness.Unfolds.neverReturns
  [``WenCone.unfolds_never_returns.DaoliKernelV2Export.unfolds_never_returns]

open Lean in
run_cmd do
  let env ← getEnv
  for c in Guard.reach env ``neverReturnsFromWen do
    if (`Dao).isPrefixOf c then
      if let some (.thmInfo _) := env.find? c then
        throwError "reverse transport neverReturnsFromWen cites Dao theorem {c}"

open WenBridges.Guard in
def spec : Spec where
  id := "unfolds_never_returns"
  wenZh := "展不归"
  wenEn := "unfolds_never_returns"
  wenUnit := "C2-OPEN"
  wenFile := "wen/wen-native/01_c1_four_laws.wenz"
  wenCoreFile := "wen/wen-core/01_c1_four_laws.wenc"
  daoFile := "formal/Dao/Core/Kernel/Openness.lean"
  wenThm := ``WenCone.unfolds_never_returns.DaoliKernelV2Export.unfolds_never_returns
  daoThm := ``Dao.Core.Kernel.Openness.Unfolds.neverReturns
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  wenAnd := ``WAnd
  wenAndIntro := ``WAnd.intro
  wenAndLeft := ``wand_left
  wenAndRight := ``wand_right
  grade := "c"
  relation := "instance"
  specialised := "Translate the stage index WNat ↔ Nat by constructors (toNat/fromNat) and reconcile k + (n + 1) with n + 1 + k constructively via WNat.rec and Eq.rec."
  entries := []
  wenSide := [
    { sort := "carrier", index := 0, name := "A" },
    { sort := "carrier", index := 1, name := "B" },
    { sort := "carrier", index := 2, name := "same" },
    { sort := "carrier", index := 3, name := "f" },
    { sort := "premise", index := 4, name := "hMoves", entry := ``WenEntry.hMoves },
    { sort := "carrier", index := 5, name := "phi" },
    { sort := "premise", index := 6, name := "U", entry := ``WenEntry.U },
    { sort := "carrier", index := 7, name := "n" },
    { sort := "carrier", index := 8, name := "k" },
    { sort := "conclusion", index := 9, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "carrier", index := 0, name := "A", glue := ``σA },
    { sort := "carrier", index := 1, name := "B", glue := ``σB },
    { sort := "carrier", index := 2, name := "same", glue := ``σsame },
    { sort := "carrier", index := 3, name := "f", glue := ``σf },
    { sort := "carrier", index := 4, name := "φ", glue := ``σφ },
    { sort := "premise", index := 5, name := "U", entry := ``DaoEntry.U, glue := ``UGlue },
    { sort := "premise", index := 6, name := "moves", entry := ``DaoEntry.moves, glue := ``movesGlue },
    { sort := "carrier", index := 7, name := "n", glue := ``σn },
    { sort := "carrier", index := 8, name := "k", glue := ``σk },
    { sort := "conclusion", index := 9, name := "conclusion", entry := ``DaoEntry.conclusion,
      glue := ``conclusionGlue }]
  daoFromWen := .anonymous
  wenFromDao := ``wenFromDao
  dataBridges := [
    (``WFalse, ``False, ``falseIff),
    (``WNot, ``Not, ``notIff),
    (``WAnd, ``And, ``andIff),
    (``WExists, ``Exists, ``existsIff),
    (``WNat, ``Nat, ``timeBack),
    (``WSays, ``Says, ``saysIff),
    (``WDiagGap, ``gap, ``diagGapEq)]
  helpers := [``natBack, ``wAddToNat, ``fromNatAdd]

#eval WenBridges.Guard.run spec `WenBridges.UnfoldsNeverReturns

#print axioms falseIff
#print axioms notIff
#print axioms andIff
#print axioms existsIff
#print axioms timeBack
#print axioms saysIff
#print axioms diagGapEq
#print axioms wenStatementIsExport
#print axioms daoStatementIsDao
#print axioms UGlue
#print axioms movesGlue
#print axioms conclusionGlue
#print axioms wenFromDao
#print axioms neverReturnsFromWen

end

end WenBridges.UnfoldsNeverReturns
