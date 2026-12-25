import WenBridges.General.Common
import Dao.Core.Kernel.OneOperator
import Dao.Core.Kernel.Link
import Dao.Core.Communication.Differences
import Dao.Core.Structure.ProcessTransfer
import Dao.Core.Structure.HandoffQuery
import Dao.Core.Structure.HypergraphGluing

/-!
# General Bridges: `canon/07_core_alignment_spine.gwen` (Part A) ↔ Core Center Spine

Seven zero-axiom (`#[]`), bidirectionally transported (`direction: both`) bridges covering the
Core Center unified trunk:

1. `可守充要|sp_can_keep_iff` ↔ `Dao.Core.Kernel.OneOperator.canKeepIff`
2. `溯源充要|sp_link_traced_iff` ↔ `Dao.Core.Kernel.Link.tracedIff`
3. `因果定显|sp_differences_settled_by` ↔ `Dao.Core.Communication.Differences.settledBy`
4. `逆模传活核|sp_backward_sim_box_safe` ↔ `Dao.Core.Structure.ProcessTransfer.backwardSimTransfersBoxSafe`
5. `双向传开未来|sp_two_way_open_future` ↔ `Dao.Core.Structure.ProcessTransfer.twoWayTransferPreservesOpenFuture`
6. `耦件共行充要|sp_coupled_event_scope_iff` ↔ `Dao.Core.Structure.HandoffQuery.coupledEventScopeIff`
7. `奇偶矛盾破满足|sp_parity_contradiction_refutes_sat` ↔ `Dao.Core.Structure.HypergraphGluing.parityContradictionRefutesSat`

Strictly `#[]` zero axioms, zero `propext`/`funext`/`Classical`/`simp`, zero outside theorem
dependencies in glue or helpers.
-/

namespace WenBridges.General.CoreSpineCenter

open WenBridges.General

universe u v w x y

/-! ## Shared pure-constructor Nat helpers (zero Init theorem imports) -/

theorem natZeroAdd : ∀ b, Nat.add Nat.zero b = b
  | Nat.zero => Eq.refl Nat.zero
  | Nat.succ b => eqCongrArg Nat.succ (natZeroAdd b)

theorem natSuccAdd (a : Nat) : ∀ b, Nat.add (Nat.succ a) b = Nat.succ (Nat.add a b)
  | Nat.zero => Eq.refl (Nat.succ a)
  | Nat.succ b => eqCongrArg Nat.succ (natSuccAdd a b)

theorem leAddRight (m : Nat) : ∀ k : Nat, Nat.le m (Nat.add m k)
  | Nat.zero => Nat.le.refl
  | Nat.succ k => Nat.le.step (leAddRight m k)

theorem leSubExists {a b : Nat} (h : Nat.le a b) : ∃ k, Nat.add a k = b :=
  Nat.le.rec (motive := fun b0 _ => ∃ k, Nat.add a k = b0)
    (Exists.intro Nat.zero (Eq.refl a))
    (fun _ ih =>
      Exists.rec (motive := fun _ => ∃ k, Nat.add a k = Nat.succ _)
        (fun k hk => Exists.intro (Nat.succ k) (eqCongrArg Nat.succ hk)) ih) h

/-! ## 1. `可守充要|sp_can_keep_iff` ↔ `Dao.Core.Kernel.OneOperator.canKeepIff` -/

namespace CanKeepIff

open WenCone.sp_can_keep_iff

theorem eqIff {α : Sort u} (a b : α) : DaoliKernelV2Export.Eq α a b ↔ a = b :=
  ⟨fun h => DaoliKernelV2Export.Eq.rec (motive := fun x _ => a = x) (Eq.refl a) h,
   fun h => Eq.rec (motive := fun x _ => DaoliKernelV2Export.Eq α a x)
     (DaoliKernelV2Export.Eq.refl α a) h⟩

theorem andIff {A B A' B' : Prop} (hA : A ↔ A') (hB : B ↔ B') :
    DaoliKernelV2Export.And A B ↔ A' ∧ B' :=
  ⟨fun h => DaoliKernelV2Export.And.rec (motive := fun _ => A' ∧ B')
     (fun a b => And.intro (hA.mp a) (hB.mp b)) h,
   fun h => And.rec (motive := fun _ => DaoliKernelV2Export.And A B)
     (fun a b => DaoliKernelV2Export.And.intro A B (hA.mpr a) (hB.mpr b)) h⟩

theorem existsIff {α : Sort u} {P Q : α → Prop} (h : ∀ a, P a ↔ Q a) :
    DaoliKernelV2Export.Exists α P ↔ ∃ a, Q a :=
  ⟨fun ex => DaoliKernelV2Export.Exists.rec (motive := fun _ => ∃ a, Q a)
     (fun a pa => Exists.intro a ((h a).mp pa)) ex,
   fun ex => Exists.rec (motive := fun _ => DaoliKernelV2Export.Exists α P)
     (fun a qa => DaoliKernelV2Export.Exists.intro α P a ((h a).mpr qa)) ex⟩

def procToDao {S : Type u} {A : Type v} (P : DaoliKernelV2Export.sp_Process S A) :
    Dao.Core.Kernel.Unfolding.Process S A :=
  match P with
  | .mk _ _ st => ⟨st⟩

def procFromDao {S : Type u} {A : Type v} (P : Dao.Core.Kernel.Unfolding.Process S A) :
    DaoliKernelV2Export.sp_Process S A :=
  DaoliKernelV2Export.sp_Process.mk S A P.step

def tripleToDao {S : Type u} {A : Type v} {O : Type w} (T : DaoliKernelV2Export.sp_Triple S A O) :
    Dao.Core.Kernel.Unit.Triple S A O :=
  match T with
  | .mk _ _ _ p win g => { proc := procToDao p, window := win, guard := g }

def tripleFromDao {S : Type u} {A : Type v} {O : Type w} (T : Dao.Core.Kernel.Unit.Triple S A O) :
    DaoliKernelV2Export.sp_Triple S A O :=
  DaoliKernelV2Export.sp_Triple.mk S A O (procFromDao T.proc) T.window T.guard

theorem chooseOpToDao {S : Type u} {A : Type v} {O : Type w}
    (T : DaoliKernelV2Export.sp_Triple S A O) (K : S → Prop) (s : S) :
    DaoliKernelV2Export.sp_chooseOp S A O T K s ↔
      Dao.Core.Kernel.OneOperator.chooseOp (tripleToDao T) K s :=
  DaoliKernelV2Export.sp_Triple.rec
    (motive := fun T0 => DaoliKernelV2Export.sp_chooseOp S A O T0 K s ↔
      Dao.Core.Kernel.OneOperator.chooseOp (tripleToDao T0) K s)
    (fun p win g =>
      DaoliKernelV2Export.sp_Process.rec
        (motive := fun p0 =>
          DaoliKernelV2Export.sp_chooseOp S A O (DaoliKernelV2Export.sp_Triple.mk S A O p0 win g) K s ↔
            Dao.Core.Kernel.OneOperator.chooseOp (tripleToDao (DaoliKernelV2Export.sp_Triple.mk S A O p0 win g)) K s)
        (fun _ =>
          existsIff fun _ =>
            ⟨fun h r e => (andIff (iffRefl _) (andIff (existsIff fun _ => iffRefl _) (iffRefl _))).mp (h r ((eqIff _ _).mpr e)),
             fun h r e => (andIff (iffRefl _) (andIff (existsIff fun _ => iffRefl _) (iffRefl _))).mpr (h r ((eqIff _ _).mp e))⟩) p) T

theorem canKeepToDao {S : Type u} {A : Type v} {O : Type w}
    (T : DaoliKernelV2Export.sp_Triple S A O) (s : S) :
    DaoliKernelV2Export.sp_CanKeep S A O T s ↔
      Dao.Core.Kernel.OneOperator.CanKeep (tripleToDao T) s :=
  existsIff fun K =>
    andIff
      ⟨fun h x hx => (chooseOpToDao T K x).mp (h x hx),
       fun h x hx => (chooseOpToDao T K x).mpr (h x hx)⟩
      (iffRefl _)

theorem chooseOpFromDao {S : Type u} {A : Type v} {O : Type w}
    (T : Dao.Core.Kernel.Unit.Triple S A O) (K : S → Prop) (s : S) :
    DaoliKernelV2Export.sp_chooseOp S A O (tripleFromDao T) K s ↔
      Dao.Core.Kernel.OneOperator.chooseOp T K s :=
  existsIff fun _ =>
    ⟨fun h r e => (andIff (iffRefl _) (andIff (existsIff fun _ => iffRefl _) (iffRefl _))).mp (h r ((eqIff _ _).mpr e)),
     fun h r e => (andIff (iffRefl _) (andIff (existsIff fun _ => iffRefl _) (iffRefl _))).mpr (h r ((eqIff _ _).mp e))⟩

theorem canKeepFromDao {S : Type u} {A : Type v} {O : Type w}
    (T : Dao.Core.Kernel.Unit.Triple S A O) (s : S) :
    DaoliKernelV2Export.sp_CanKeep S A O (tripleFromDao T) s ↔
      Dao.Core.Kernel.OneOperator.CanKeep T s :=
  existsIff fun K =>
    andIff
      ⟨fun h x hx => (chooseOpFromDao T K x).mp (h x hx),
       fun h x hx => (chooseOpFromDao T K x).mpr (h x hx)⟩
      (iffRefl _)

def dataBridges : List (Lean.Name × Lean.Name × Lean.Name) := [
  (``DaoliKernelV2Export.Eq, ``Eq, ``eqIff),
  (``DaoliKernelV2Export.And, ``And, ``andIff),
  (``DaoliKernelV2Export.Exists, ``Exists, ``existsIff),
  (``DaoliKernelV2Export.sp_Triple, ``Dao.Core.Kernel.Unit.Triple, ``chooseOpToDao)]

end CanKeepIff

namespace CanKeepIffBridge

open WenBridges.General.CoreSpineCenter.CanKeepIff
open WenCone.sp_can_keep_iff

namespace WenEntry

def conclusion {S : Type u} {A : Type v} {O : Type w}
    (T : DaoliKernelV2Export.sp_Triple S A O) (s : S) : Prop :=
  DaoliKernelV2Export.And
    (DaoliKernelV2Export.sp_CanKeep S A O T s →
      DaoliKernelV2Export.Exists (S → Prop) (fun K =>
        DaoliKernelV2Export.And (K s) (∀ r : S, K r → DaoliKernelV2Export.sp_chooseOp S A O T K r)))
    (DaoliKernelV2Export.Exists (S → Prop) (fun K =>
        DaoliKernelV2Export.And (K s) (∀ r : S, K r → DaoliKernelV2Export.sp_chooseOp S A O T K r)) →
      DaoliKernelV2Export.sp_CanKeep S A O T s)

end WenEntry

def WenStatement.{w1, w2, w3} : Prop :=
  ∀ (S : Type w1) (A : Type w2) (O : Type w3)
    (T : DaoliKernelV2Export.sp_Triple S A O) (s : S),
    WenEntry.conclusion T s

theorem wenStatementIsExport : WenStatement.{u, v, w} :=
  @DaoliKernelV2Export.sp_can_keep_iff

namespace DaoEntry

def conclusion {S : Type u} {A : Type v} {O : Type w}
    (T : Dao.Core.Kernel.Unit.Triple S A O) (s : S) : Prop :=
  Dao.Core.Kernel.OneOperator.CanKeep T s ↔
    Exists fun K : S → Prop => K s ∧ ∀ r, K r → Dao.Core.Kernel.OneOperator.chooseOp T K r

end DaoEntry

def DaoStatement.{w1, w2, w3} : Prop :=
  ∀ {S : Type w1} {A : Type w2} {O : Type w3}
    (T : Dao.Core.Kernel.Unit.Triple S A O) (s : S),
    DaoEntry.conclusion T s

theorem daoStatementIsDao : DaoStatement.{u, v, w} :=
  @Dao.Core.Kernel.OneOperator.canKeepIff

section Substitutions
set_option linter.unusedVariables false

def sigmaS (S : Type u) (A : Type v) (O : Type w) (T : DaoliKernelV2Export.sp_Triple S A O) (s : S) : Type u := S
def sigmaA (S : Type u) (A : Type v) (O : Type w) (T : DaoliKernelV2Export.sp_Triple S A O) (s : S) : Type v := A
def sigmaO (S : Type u) (A : Type v) (O : Type w) (T : DaoliKernelV2Export.sp_Triple S A O) (s : S) : Type w := O
def sigmaT (S : Type u) (A : Type v) (O : Type w) (T : DaoliKernelV2Export.sp_Triple S A O) (s : S) :
    Dao.Core.Kernel.Unit.Triple S A O := tripleToDao T
def sigmaLowerS (S : Type u) (A : Type v) (O : Type w) (T : DaoliKernelV2Export.sp_Triple S A O) (s : S) : S := s

theorem conclusionGlue (S : Type u) (A : Type v) (O : Type w)
    (T : DaoliKernelV2Export.sp_Triple S A O) (s : S)
    (hDao : DaoEntry.conclusion (sigmaT S A O T s) (sigmaLowerS S A O T s)) :
    WenEntry.conclusion T s :=
  let hEx : DaoliKernelV2Export.Exists (S → Prop) (fun K =>
        DaoliKernelV2Export.And (K s) (∀ r : S, K r → DaoliKernelV2Export.sp_chooseOp S A O T K r)) ↔
      Exists fun K : S → Prop => K s ∧ ∀ r, K r → Dao.Core.Kernel.OneOperator.chooseOp (tripleToDao T) K r :=
    existsIff fun K => andIff (iffRefl _)
      ⟨fun h r hr => (chooseOpToDao T K r).mp (h r hr),
       fun h r hr => (chooseOpToDao T K r).mpr (h r hr)⟩
  (andIff (iffRefl _) (iffRefl _)).mpr
    ⟨fun h => hEx.mpr (hDao.mp ((canKeepToDao T s).mp h)),
     fun h => (canKeepToDao T s).mpr (hDao.mpr (hEx.mp h))⟩

end Substitutions

theorem wenFromDao : WenStatement.{u, v, w} :=
  fun S A O T s =>
    conclusionGlue S A O T s
      (@Dao.Core.Kernel.OneOperator.canKeepIff
        (sigmaS S A O T s) (sigmaA S A O T s) (sigmaO S A O T s)
        (sigmaT S A O T s) (sigmaLowerS S A O T s))

theorem daoFromWen : DaoStatement.{u, v, w} :=
  fun {S A O} T s =>
    let hW := (andIff (iffRefl _) (iffRefl _)).mp
      (DaoliKernelV2Export.sp_can_keep_iff S A O (tripleFromDao T) s)
    let hEx : DaoliKernelV2Export.Exists (S → Prop) (fun K =>
          DaoliKernelV2Export.And (K s) (∀ r : S, K r → DaoliKernelV2Export.sp_chooseOp S A O (tripleFromDao T) K r)) ↔
        Exists fun K : S → Prop => K s ∧ ∀ r, K r → Dao.Core.Kernel.OneOperator.chooseOp T K r :=
      existsIff fun K => andIff (iffRefl _)
        ⟨fun h r hr => (chooseOpFromDao T K r).mp (h r hr),
         fun h r hr => (chooseOpFromDao T K r).mpr (h r hr)⟩
    ⟨fun h => hEx.mp (hW.1 ((canKeepFromDao T s).mpr h)),
     fun h => (canKeepFromDao T s).mp (hW.2 (hEx.mpr h))⟩

def spec : Guard.Spec where
  id := "sp_can_keep_iff"
  wenZh := "可守充要"
  wenEn := "sp_can_keep_iff"
  wenUnit := "DAO-CORE-SPINE-A"
  wenFile := "wen/examples/general/canon/07_core_alignment_spine.gwen"
  wenThm := ``DaoliKernelV2Export.sp_can_keep_iff
  daoThm := ``Dao.Core.Kernel.OneOperator.canKeepIff
  daoFile := "formal/Dao/Core/Kernel/OneOperator.lean"
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  dataBridges := CanKeepIff.dataBridges
  helpers := [``iffRefl, ``procToDao, ``procFromDao, ``tripleToDao, ``tripleFromDao,
    ``canKeepToDao, ``chooseOpFromDao, ``canKeepFromDao]
  wenFromDao := ``wenFromDao
  daoFromWen := ``daoFromWen
  grade := "c"
  relation := "instance"
  specialised := "exact bidirectional OneOperator.canKeepIff equivalence over 3-field Triple"
  wenSide := [
    { sort := "carrier", index := 0, name := "S" },
    { sort := "carrier", index := 1, name := "A" },
    { sort := "carrier", index := 2, name := "O" },
    { sort := "carrier", index := 3, name := "T" },
    { sort := "carrier", index := 4, name := "s" },
    { sort := "conclusion", index := 5, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "carrier", index := 0, name := "S", glue := ``sigmaS },
    { sort := "carrier", index := 1, name := "A", glue := ``sigmaA },
    { sort := "carrier", index := 2, name := "O", glue := ``sigmaO },
    { sort := "carrier", index := 3, name := "T", glue := ``sigmaT },
    { sort := "carrier", index := 4, name := "s", glue := ``sigmaLowerS },
    { sort := "conclusion", index := 5, name := "conclusion", entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]

#eval Guard.run spec `WenBridges.General.CoreSpineCenter.CanKeepIffBridge
#print axioms wenFromDao
#print axioms daoFromWen

end CanKeepIffBridge

/-! ## 2. `溯源充要|sp_link_traced_iff` ↔ `Dao.Core.Kernel.Link.tracedIff` -/

namespace LinkTracedIff

open WenCone.sp_link_traced_iff

theorem eqIff {α : Sort u} (a b : α) : DaoliKernelV2Export.Eq α a b ↔ a = b :=
  ⟨fun h => DaoliKernelV2Export.Eq.rec (motive := fun x _ => a = x) (Eq.refl a) h,
   fun h => Eq.rec (motive := fun x _ => DaoliKernelV2Export.Eq α a x)
     (DaoliKernelV2Export.Eq.refl α a) h⟩

theorem andIff {A B A' B' : Prop} (hA : A ↔ A') (hB : B ↔ B') :
    DaoliKernelV2Export.And A B ↔ A' ∧ B' :=
  ⟨fun h => DaoliKernelV2Export.And.rec (motive := fun _ => A' ∧ B')
     (fun a b => And.intro (hA.mp a) (hB.mp b)) h,
   fun h => And.rec (motive := fun _ => DaoliKernelV2Export.And A B)
     (fun a b => DaoliKernelV2Export.And.intro A B (hA.mpr a) (hB.mpr b)) h⟩

theorem orIff {A B A' B' : Prop} (hA : A ↔ A') (hB : B ↔ B') :
    DaoliKernelV2Export.Or A B ↔ A' ∨ B' :=
  ⟨fun h => DaoliKernelV2Export.Or.rec (motive := fun _ => A' ∨ B')
     (fun a => Or.inl (hA.mp a)) (fun b => Or.inr (hB.mp b)) h,
   fun h => Or.rec (motive := fun _ => DaoliKernelV2Export.Or A B)
     (fun a => DaoliKernelV2Export.Or.inl A B (hA.mpr a))
     (fun b => DaoliKernelV2Export.Or.inr A B (hB.mpr b)) h⟩

theorem existsIff {α : Sort u} {P Q : α → Prop} (h : ∀ a, P a ↔ Q a) :
    DaoliKernelV2Export.Exists α P ↔ ∃ a, Q a :=
  ⟨fun ex => DaoliKernelV2Export.Exists.rec (motive := fun _ => ∃ a, Q a)
     (fun a pa => Exists.intro a ((h a).mp pa)) ex,
   fun ex => Exists.rec (motive := fun _ => DaoliKernelV2Export.Exists α P)
     (fun a qa => DaoliKernelV2Export.Exists.intro α P a ((h a).mpr qa)) ex⟩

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

theorem addToDao : ∀ a b, natToDao (DaoliKernelV2Export.add a b) = Nat.add (natToDao a) (natToDao b)
  | .zero, b => eqSymm (natZeroAdd (natToDao b))
  | .succ a, b => eqTrans (eqCongrArg Nat.succ (addToDao a b)) (eqSymm (natSuccAdd (natToDao a) (natToDao b)))

theorem addFromDao (a b : Nat) :
    natFromDao (Nat.add a b) = DaoliKernelV2Export.add (natFromDao a) (natFromDao b) :=
  eqTrans (eqCongrArg natFromDao (eqSymm (eqTrans (addToDao (natFromDao a) (natFromDao b))
    (eqCongr2 Nat.add (natRightInv a) (natRightInv b)))))
    (natLeftInv (DaoliKernelV2Export.add (natFromDao a) (natFromDao b)))

theorem leToDao {a b : DaoliKernelV2Export.Nat} (h : DaoliKernelV2Export.DLe a b) :
    Nat.le (natToDao a) (natToDao b) :=
  DaoliKernelV2Export.Exists.rec (motive := fun _ => Nat.le (natToDao a) (natToDao b))
    (fun k hk =>
      eqSubst (p := fun z => Nat.le (natToDao a) z)
        (eqTrans (eqSymm (addToDao a k)) (eqCongrArg natToDao ((eqIff _ _).mp hk)))
        (leAddRight (natToDao a) (natToDao k))) h

theorem leFromDao {a b : Nat} (h : Nat.le a b) :
    DaoliKernelV2Export.DLe (natFromDao a) (natFromDao b) :=
  match leSubExists h with
  | ⟨k, hk⟩ =>
    DaoliKernelV2Export.Exists.intro _ _ (natFromDao k)
      ((eqIff _ _).mpr (eqTrans (eqSymm (addFromDao a k)) (eqCongrArg natFromDao hk)))

theorem ltIff (a b : DaoliKernelV2Export.Nat) :
    DaoliKernelV2Export.nat_lt a b ↔ Nat.lt (natToDao a) (natToDao b) :=
  ⟨fun h => leToDao h,
   fun h => eqSubst (p := fun x => DaoliKernelV2Export.DLe (DaoliKernelV2Export.Nat.succ x) b)
     (natLeftInv a)
     (eqSubst (p := fun y => DaoliKernelV2Export.DLe (DaoliKernelV2Export.Nat.succ (natFromDao (natToDao a))) y)
       (natLeftInv b) (leFromDao h))⟩

theorem wayToDao {E : Type u} {Reads : E → E → Prop} {Holds : E → Prop}
    {n : DaoliKernelV2Export.Nat} {e s : E} (w : DaoliKernelV2Export.sp_Way E Reads Holds n e s) :
    Dao.Core.Kernel.Link.Way Reads Holds (natToDao n) e s :=
  DaoliKernelV2Export.sp_Way.rec
    (motive := fun n0 e0 s0 _ => Dao.Core.Kernel.Link.Way Reads Holds (natToDao n0) e0 s0)
    (fun _ h => Dao.Core.Kernel.Link.Way.here h)
    (fun _ _ _ _ he r _ ih => Dao.Core.Kernel.Link.Way.back he r ih) w

theorem wayFromDao {E : Type u} {Reads : E → E → Prop} {Holds : E → Prop}
    {n : Nat} {e s : E} (w : Dao.Core.Kernel.Link.Way Reads Holds n e s) :
    DaoliKernelV2Export.sp_Way E Reads Holds (natFromDao n) e s :=
  Dao.Core.Kernel.Link.Way.rec
    (motive := fun n0 e0 s0 _ => DaoliKernelV2Export.sp_Way E Reads Holds (natFromDao n0) e0 s0)
    (fun {e0} h => DaoliKernelV2Export.sp_Way.here E Reads Holds e0 h)
    (fun {n0 e0 d s0} he r _ ih => DaoliKernelV2Export.sp_Way.back E Reads Holds (natFromDao n0) e0 d s0 he r ih) w

theorem wayIff {E : Type u} (Reads : E → E → Prop) (Holds : E → Prop)
    (n : DaoliKernelV2Export.Nat) (e s : E) :
    DaoliKernelV2Export.sp_Way E Reads Holds n e s ↔
      Dao.Core.Kernel.Link.Way Reads Holds (natToDao n) e s :=
  ⟨wayToDao, fun h => eqSubst (p := fun z => DaoliKernelV2Export.sp_Way E Reads Holds z e s) (natLeftInv n) (wayFromDao h)⟩

theorem accountedIff {E : Type u} (Reads : E → E → Prop) (Holds Arises : E → Prop) :
    DaoliKernelV2Export.sp_Accounted E Reads Holds Arises ↔
      Dao.Core.Kernel.Link.Accounted Reads Holds Arises :=
  ⟨fun h e he => (orIff (iffRefl _) (existsIff fun _ => andIff (iffRefl _) (iffRefl _))).mp (h e he),
   fun h e he => (orIff (iffRefl _) (existsIff fun _ => andIff (iffRefl _) (iffRefl _))).mpr (h e he)⟩

theorem rhsIff {E : Type u} (Reads : E → E → Prop) (Holds Arises : E → Prop) :
    (∀ (n : DaoliKernelV2Export.Nat) (e : E), Holds e →
      DaoliKernelV2Export.Or
        (DaoliKernelV2Export.Exists DaoliKernelV2Export.Nat fun k =>
          DaoliKernelV2Export.Exists E fun s =>
            DaoliKernelV2Export.And (DaoliKernelV2Export.nat_lt k n)
              (DaoliKernelV2Export.And (DaoliKernelV2Export.sp_Way E Reads Holds k e s) (Arises s)))
        (DaoliKernelV2Export.Exists E fun s => DaoliKernelV2Export.sp_Way E Reads Holds n e s)) ↔
    (∀ (n : Nat) (e : E), Holds e →
      (∃ k s, k < n ∧ Dao.Core.Kernel.Link.Way Reads Holds k e s ∧ Arises s) ∨
      ∃ s, Dao.Core.Kernel.Link.Way Reads Holds n e s) :=
  ⟨fun h n e he =>
     match (orIff (existsIff fun k => existsIff fun s => andIff (ltIff k (natFromDao n)) (andIff (wayIff Reads Holds k e s) (iffRefl _)))
                  (existsIff fun s => wayIff Reads Holds (natFromDao n) e s)).mp (h (natFromDao n) e he) with
     | Or.inl ⟨k, s, hlt, hw, hAr⟩ =>
       Or.inl ⟨natToDao k, s, eqSubst (p := fun z => Nat.lt (natToDao k) z) (natRightInv n) hlt, hw, hAr⟩
     | Or.inr ⟨s, hw⟩ =>
       Or.inr ⟨s, eqSubst (p := fun z => Dao.Core.Kernel.Link.Way Reads Holds z e s) (natRightInv n) hw⟩,
   fun h n e he =>
     (orIff (iffRefl _) (iffRefl _)).mpr
       (match h (natToDao n) e he with
        | Or.inl ⟨k, s, hlt, hw, hAr⟩ =>
          Or.inl ((existsIff fun _ => existsIff fun _ => andIff (iffRefl _) (andIff (iffRefl _) (iffRefl _))).mpr
            ⟨natFromDao k, s,
              (ltIff (natFromDao k) n).mpr (eqSubst (p := fun z => Nat.lt z (natToDao n)) (eqSymm (natRightInv k)) hlt),
              wayFromDao hw, hAr⟩)
        | Or.inr ⟨s, hw⟩ =>
          Or.inr ((existsIff fun _ => iffRefl _).mpr ⟨s, (wayIff Reads Holds n e s).mpr hw⟩))⟩

def dataBridges : List (Lean.Name × Lean.Name × Lean.Name) := [
  (``DaoliKernelV2Export.Eq, ``Eq, ``eqIff),
  (``DaoliKernelV2Export.And, ``And, ``andIff),
  (``DaoliKernelV2Export.Or, ``Or, ``orIff),
  (``DaoliKernelV2Export.Exists, ``Exists, ``existsIff),
  (``DaoliKernelV2Export.Nat, ``Nat, ``natLeftInv),
  (``DaoliKernelV2Export.sp_Way, ``Dao.Core.Kernel.Link.Way, ``wayIff)]

end LinkTracedIff

namespace LinkTracedIffBridge

open WenBridges.General.CoreSpineCenter.LinkTracedIff
open WenCone.sp_link_traced_iff

namespace WenEntry

def conclusion {E : Type u} (Reads : E → E → Prop) (Holds Arises : E → Prop) : Prop :=
  DaoliKernelV2Export.And
    (DaoliKernelV2Export.sp_Accounted E Reads Holds Arises →
      ∀ (n : DaoliKernelV2Export.Nat) (e : E), Holds e →
        DaoliKernelV2Export.Or
          (DaoliKernelV2Export.Exists DaoliKernelV2Export.Nat fun k =>
            DaoliKernelV2Export.Exists E fun s =>
              DaoliKernelV2Export.And (DaoliKernelV2Export.nat_lt k n)
                (DaoliKernelV2Export.And (DaoliKernelV2Export.sp_Way E Reads Holds k e s) (Arises s)))
          (DaoliKernelV2Export.Exists E fun s => DaoliKernelV2Export.sp_Way E Reads Holds n e s))
    ((∀ (n : DaoliKernelV2Export.Nat) (e : E), Holds e →
        DaoliKernelV2Export.Or
          (DaoliKernelV2Export.Exists DaoliKernelV2Export.Nat fun k =>
            DaoliKernelV2Export.Exists E fun s =>
              DaoliKernelV2Export.And (DaoliKernelV2Export.nat_lt k n)
                (DaoliKernelV2Export.And (DaoliKernelV2Export.sp_Way E Reads Holds k e s) (Arises s)))
          (DaoliKernelV2Export.Exists E fun s => DaoliKernelV2Export.sp_Way E Reads Holds n e s)) →
      DaoliKernelV2Export.sp_Accounted E Reads Holds Arises)

end WenEntry

def WenStatement.{w1} : Prop :=
  ∀ (E : Type w1) (Reads : E → E → Prop) (Holds : E → Prop) (Arises : E → Prop),
    WenEntry.conclusion Reads Holds Arises

theorem wenStatementIsExport : WenStatement.{u} :=
  @DaoliKernelV2Export.sp_link_traced_iff

namespace DaoEntry

def conclusion {E : Type u} (Reads : E → E → Prop) (Holds Arises : E → Prop) : Prop :=
  Dao.Core.Kernel.Link.Accounted Reads Holds Arises ↔ ∀ n e, Holds e →
    (∃ k s, k < n ∧ Dao.Core.Kernel.Link.Way Reads Holds k e s ∧ Arises s) ∨
    ∃ s, Dao.Core.Kernel.Link.Way Reads Holds n e s

end DaoEntry

def DaoStatement.{w1} : Prop :=
  ∀ {E : Type w1} {Reads : E → E → Prop} {Holds Arises : E → Prop},
    DaoEntry.conclusion Reads Holds Arises

theorem daoStatementIsDao : DaoStatement.{u} :=
  @Dao.Core.Kernel.Link.tracedIff

section Substitutions
set_option linter.unusedVariables false

def sigmaE (E : Type u) (Reads : E → E → Prop) (Holds Arises : E → Prop) : Type u := E
def sigmaReads (E : Type u) (Reads : E → E → Prop) (Holds Arises : E → Prop) : E → E → Prop := Reads
def sigmaHolds (E : Type u) (Reads : E → E → Prop) (Holds Arises : E → Prop) : E → Prop := Holds
def sigmaArises (E : Type u) (Reads : E → E → Prop) (Holds Arises : E → Prop) : E → Prop := Arises

theorem conclusionGlue (E : Type u) (Reads : E → E → Prop) (Holds Arises : E → Prop)
    (hDao : DaoEntry.conclusion
      (sigmaReads E Reads Holds Arises)
      (sigmaHolds E Reads Holds Arises)
      (sigmaArises E Reads Holds Arises)) :
    WenEntry.conclusion Reads Holds Arises :=
  (andIff (iffRefl _) (iffRefl _)).mpr
    ⟨fun h => (rhsIff Reads Holds Arises).mpr (hDao.mp ((accountedIff Reads Holds Arises).mp h)),
     fun h => (accountedIff Reads Holds Arises).mpr (hDao.mpr ((rhsIff Reads Holds Arises).mp h))⟩

end Substitutions

theorem wenFromDao : WenStatement.{u} :=
  fun E Reads Holds Arises =>
    conclusionGlue E Reads Holds Arises
      (@Dao.Core.Kernel.Link.tracedIff
        (sigmaE E Reads Holds Arises)
        (sigmaReads E Reads Holds Arises)
        (sigmaHolds E Reads Holds Arises)
        (sigmaArises E Reads Holds Arises))

theorem daoFromWen : DaoStatement.{u} :=
  fun {E Reads Holds Arises} =>
    let hW := (andIff (iffRefl _) (iffRefl _)).mp
      (DaoliKernelV2Export.sp_link_traced_iff E Reads Holds Arises)
    ⟨fun h => (rhsIff Reads Holds Arises).mp (hW.1 ((accountedIff Reads Holds Arises).mpr h)),
     fun h => (accountedIff Reads Holds Arises).mp (hW.2 ((rhsIff Reads Holds Arises).mpr h))⟩

def spec : Guard.Spec where
  id := "sp_link_traced_iff"
  wenZh := "溯源充要"
  wenEn := "sp_link_traced_iff"
  wenUnit := "DAO-CORE-SPINE-A"
  wenFile := "wen/examples/general/canon/07_core_alignment_spine.gwen"
  wenThm := ``DaoliKernelV2Export.sp_link_traced_iff
  daoThm := ``Dao.Core.Kernel.Link.tracedIff
  daoFile := "formal/Dao/Core/Kernel/Link.lean"
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  dataBridges := LinkTracedIff.dataBridges
  helpers := [``iffRefl, ``eqSymm, ``eqTrans, ``eqCongrArg, ``eqCongr2, ``eqSubst,
    ``natZeroAdd, ``natSuccAdd, ``leAddRight, ``leSubExists,
    ``natToDao, ``natFromDao, ``natLeftInv, ``natRightInv, ``addToDao, ``addFromDao,
    ``leToDao, ``leFromDao, ``ltIff, ``wayToDao, ``wayFromDao, ``accountedIff, ``rhsIff]
  wenFromDao := ``wenFromDao
  daoFromWen := ``daoFromWen
  grade := "c"
  relation := "instance"
  specialised := "exact bidirectional Link.tracedIff equivalence over Way & Nat bijections"
  wenSide := [
    { sort := "carrier", index := 0, name := "E" },
    { sort := "carrier", index := 1, name := "Reads" },
    { sort := "carrier", index := 2, name := "Holds" },
    { sort := "carrier", index := 3, name := "Arises" },
    { sort := "conclusion", index := 4, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "carrier", index := 0, name := "E", glue := ``sigmaE },
    { sort := "carrier", index := 1, name := "Reads", glue := ``sigmaReads },
    { sort := "carrier", index := 2, name := "Holds", glue := ``sigmaHolds },
    { sort := "carrier", index := 3, name := "Arises", glue := ``sigmaArises },
    { sort := "conclusion", index := 4, name := "conclusion", entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]

#eval Guard.run spec `WenBridges.General.CoreSpineCenter.LinkTracedIffBridge
#print axioms wenFromDao
#print axioms daoFromWen

end LinkTracedIffBridge

/-! ## 3. `因果定显|sp_differences_settled_by` ↔ `Dao.Core.Communication.Differences.settledBy` -/

namespace DifferencesSettledBy

open WenCone.sp_differences_settled_by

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

theorem addToDao : ∀ a b, natToDao (DaoliKernelV2Export.add a b) = Nat.add (natToDao a) (natToDao b)
  | .zero, b => eqSymm (natZeroAdd (natToDao b))
  | .succ a, b => eqTrans (eqCongrArg Nat.succ (addToDao a b)) (eqSymm (natSuccAdd (natToDao a) (natToDao b)))

theorem addFromDao (a b : Nat) :
    natFromDao (Nat.add a b) = DaoliKernelV2Export.add (natFromDao a) (natFromDao b) :=
  eqTrans (eqCongrArg natFromDao (eqSymm (eqTrans (addToDao (natFromDao a) (natFromDao b))
    (eqCongr2 Nat.add (natRightInv a) (natRightInv b)))))
    (natLeftInv (DaoliKernelV2Export.add (natFromDao a) (natFromDao b)))

theorem leToDao {a b : DaoliKernelV2Export.Nat} (h : DaoliKernelV2Export.DLe a b) :
    Nat.le (natToDao a) (natToDao b) :=
  DaoliKernelV2Export.Exists.rec (motive := fun _ => Nat.le (natToDao a) (natToDao b))
    (fun k hk =>
      eqSubst (p := fun z => Nat.le (natToDao a) z)
        (eqTrans (eqSymm (addToDao a k)) (eqCongrArg natToDao ((eqIff _ _).mp hk)))
        (leAddRight (natToDao a) (natToDao k))) h

theorem leFromDao {a b : Nat} (h : Nat.le a b) :
    DaoliKernelV2Export.DLe (natFromDao a) (natFromDao b) :=
  match leSubExists h with
  | ⟨k, hk⟩ =>
    DaoliKernelV2Export.Exists.intro _ _ (natFromDao k)
      ((eqIff _ _).mpr (eqTrans (eqSymm (addFromDao a k)) (eqCongrArg natFromDao hk)))

def listToDao {α : Type u} : DaoliKernelV2Export.sp_List α → List α
  | .nil _ => []
  | .cons _ a as => a :: listToDao as

def listFromDao {α : Type u} : List α → DaoliKernelV2Export.sp_List α
  | [] => DaoliKernelV2Export.sp_List.nil α
  | a :: as => DaoliKernelV2Export.sp_List.cons α a (listFromDao as)

theorem listLeftInv {α : Type u} : ∀ xs : DaoliKernelV2Export.sp_List α, listFromDao (listToDao xs) = xs
  | .nil _ => Eq.refl _
  | .cons _ a as => eqCongrArg (DaoliKernelV2Export.sp_List.cons α a) (listLeftInv as)

theorem listRightInv {α : Type u} : ∀ xs : List α, listToDao (listFromDao xs) = xs
  | [] => Eq.refl []
  | a :: as => eqCongrArg (List.cons a) (listRightInv as)

theorem memToDao {α : Type u} {a : α} {xs : DaoliKernelV2Export.sp_List α}
    (h : DaoliKernelV2Export.sp_Mem α a xs) : a ∈ listToDao xs :=
  DaoliKernelV2Export.sp_Mem.rec (motive := fun xs0 _ => List.Mem a (listToDao xs0))
    (fun as => List.Mem.head (listToDao as))
    (fun b _ _ ih => List.Mem.tail b ih) h

theorem memFromDao {α : Type u} {a : α} {xs : List α} (h : a ∈ xs) :
    DaoliKernelV2Export.sp_Mem α a (listFromDao xs) :=
  List.Mem.rec (motive := fun xs0 _ => DaoliKernelV2Export.sp_Mem α a (listFromDao xs0))
    (fun {as} => DaoliKernelV2Export.sp_Mem.head α a (listFromDao as))
    (fun b _ _ ih => DaoliKernelV2Export.sp_Mem.tail α a b _ ih) h

theorem memIff {α : Type u} (a : α) (xs : DaoliKernelV2Export.sp_List α) :
    DaoliKernelV2Export.sp_Mem α a xs ↔ a ∈ listToDao xs :=
  ⟨memToDao, fun h => eqSubst (p := fun z => DaoliKernelV2Export.sp_Mem α a z) (listLeftInv xs) (memFromDao h)⟩

def procToDao {S : Type w} {A : Type x} (P : DaoliKernelV2Export.sp_Process S A) :
    Dao.Core.Kernel.Unfolding.Process S A :=
  match P with
  | .mk _ _ st => ⟨st⟩

def procFromDao {S : Type w} {A : Type x} (P : Dao.Core.Kernel.Unfolding.Process S A) :
    DaoliKernelV2Export.sp_Process S A :=
  DaoliKernelV2Export.sp_Process.mk S A P.step

theorem stepToDaoIff {S : Type w} {A : Type x} (P : DaoliKernelV2Export.sp_Process S A) (s : S) (a : A) (t : S) :
    DaoliKernelV2Export.sp_step S A P s a t ↔ (procToDao P).step s a t :=
  DaoliKernelV2Export.sp_Process.rec
    (motive := fun P0 => DaoliKernelV2Export.sp_step S A P0 s a t ↔ (procToDao P0).step s a t)
    (fun _ => iffRefl _) P

theorem beforeFromDaoW {I : Type u} {src : I → DaoliKernelV2Export.sp_List I} {n : Nat} {j i : I}
    (h : Dao.Core.Communication.Differences.Before (fun k => listToDao (src k)) n j i) :
    DaoliKernelV2Export.sp_Before I src (natFromDao n) j i :=
  Dao.Core.Kernel.Link.Way.rec
    (motive := fun n0 i0 j0 _ => DaoliKernelV2Export.sp_Before I src (natFromDao n0) j0 i0)
    (fun {e} _ => DaoliKernelV2Export.sp_Way.here I _ _ e DaoliKernelV2Export.True.intro)
    (fun {n0 e d s} _ r _ ih =>
      DaoliKernelV2Export.sp_Way.back I _ _ (natFromDao n0) e d s DaoliKernelV2Export.True.intro ((memIff d (src e)).mpr r) ih) h

theorem beforeToDaoD {I : Type u} {src : I → List I} {n : DaoliKernelV2Export.Nat} {j i : I}
    (h : DaoliKernelV2Export.sp_Before I (fun k => listFromDao (src k)) n j i) :
    Dao.Core.Communication.Differences.Before src (natToDao n) j i :=
  DaoliKernelV2Export.sp_Way.rec
    (motive := fun n0 i0 j0 _ => Dao.Core.Communication.Differences.Before src (natToDao n0) j0 i0)
    (fun _ _ => Dao.Core.Kernel.Link.Way.here True.intro)
    (fun _ e d _ _ r _ ih =>
      Dao.Core.Kernel.Link.Way.back True.intro
        (eqSubst (p := fun zs => d ∈ zs) (listRightInv (src e)) (memToDao r)) ih) h

def dataBridges : List (Lean.Name × Lean.Name × Lean.Name) := [
  (``DaoliKernelV2Export.Eq, ``Eq, ``eqIff),
  (``DaoliKernelV2Export.Nat, ``Nat, ``natLeftInv),
  (``DaoliKernelV2Export.sp_List, ``List, ``listLeftInv),
  (``DaoliKernelV2Export.sp_Mem, ``List.Mem, ``memIff),
  (``DaoliKernelV2Export.sp_Process, ``Dao.Core.Kernel.Unfolding.Process, ``stepToDaoIff)]

end DifferencesSettledBy

namespace DifferencesSettledByBridge

open WenBridges.General.CoreSpineCenter.DifferencesSettledBy
open WenCone.sp_differences_settled_by

namespace WenEntry

def link {I : Type u} {V : I → Type v} {S : Type w} {A : Type x}
    (P : DaoliKernelV2Export.sp_Process S A) (see : ∀ i, S → V i)
    (src : I → DaoliKernelV2Export.sp_List I) (Touched : I → Prop) : Prop :=
  DaoliKernelV2Export.sp_Follows I V S A P see src Touched

def hx {S : Type w} {A : Type x} (P : DaoliKernelV2Export.sp_Process S A)
    (a : DaoliKernelV2Export.Nat → A) (xs : DaoliKernelV2Export.Nat → S) (n : DaoliKernelV2Export.Nat) : Prop :=
  DaoliKernelV2Export.sp_Runs S A P a xs n

def hy {S : Type w} {A : Type x} (P : DaoliKernelV2Export.sp_Process S A)
    (b : DaoliKernelV2Export.Nat → A) (ys : DaoliKernelV2Export.Nat → S) (n : DaoliKernelV2Export.Nat) : Prop :=
  DaoliKernelV2Export.sp_Runs S A P b ys n

def start {I : Type u} {V : I → Type v} {S : Type w}
    (see : ∀ i, S → V i) (src : I → DaoliKernelV2Export.sp_List I)
    (xs ys : DaoliKernelV2Export.Nat → S) (n : DaoliKernelV2Export.Nat) (i : I) : Prop :=
  ∀ j : I, DaoliKernelV2Export.sp_Before I src n j i →
    DaoliKernelV2Export.Eq (V j) (see j (xs .zero)) (see j (ys .zero))

def acts {I : Type u} {A : Type x}
    (src : I → DaoliKernelV2Export.sp_List I) (Touched : I → Prop)
    (a b : DaoliKernelV2Export.Nat → A) (n : DaoliKernelV2Export.Nat) (i : I) : Prop :=
  ∀ (t m : DaoliKernelV2Export.Nat) (d : I),
    DaoliKernelV2Export.Eq DaoliKernelV2Export.Nat (DaoliKernelV2Export.add (DaoliKernelV2Export.add t (.succ .zero)) m) n →
    Touched d → DaoliKernelV2Export.sp_Before I src m d i → DaoliKernelV2Export.Eq A (a t) (b t)

def conclusion {I : Type u} {V : I → Type v} {S : Type w}
    (see : ∀ i, S → V i) (xs ys : DaoliKernelV2Export.Nat → S) (n : DaoliKernelV2Export.Nat) (i : I) : Prop :=
  DaoliKernelV2Export.Eq (V i) (see i (xs n)) (see i (ys n))

end WenEntry

set_option linter.unusedVariables false in
def WenStatement.{w1, w2, w3, w4} : Prop :=
  ∀ (I : Type w1) (V : I → Type w2) (S : Type w3) (A : Type w4)
    (P : DaoliKernelV2Export.sp_Process S A) (see : ∀ i, S → V i)
    (src : I → DaoliKernelV2Export.sp_List I) (Touched : I → Prop)
    (a : DaoliKernelV2Export.Nat → A) (b : DaoliKernelV2Export.Nat → A)
    (xs : DaoliKernelV2Export.Nat → S) (ys : DaoliKernelV2Export.Nat → S)
    (link : WenEntry.link P see src Touched)
    (n : DaoliKernelV2Export.Nat) (i : I)
    (hx : WenEntry.hx P a xs n) (hy : WenEntry.hy P b ys n)
    (start : WenEntry.start see src xs ys n i)
    (acts : WenEntry.acts src Touched a b n i),
    WenEntry.conclusion see xs ys n i

theorem wenStatementIsExport : WenStatement.{u, v, w, x} :=
  @DaoliKernelV2Export.sp_differences_settled_by

namespace DaoEntry

def link {I : Type u} {V : I → Type v} {S : Type w} {A : Type x}
    (P : Dao.Core.Kernel.Unfolding.Process S A) (see : ∀ i, S → V i) (src : I → List I) (Touched : I → Prop) : Prop :=
  Dao.Core.Communication.Differences.Follows P see src Touched

def hx {S : Type w} {A : Type x} (P : Dao.Core.Kernel.Unfolding.Process S A) (a : Nat → A) (x : Nat → S) (n : Nat) : Prop :=
  Dao.Core.Kernel.Unfolding.Runs P a x n

def hy {S : Type w} {A : Type x} (P : Dao.Core.Kernel.Unfolding.Process S A) (b : Nat → A) (y : Nat → S) (n : Nat) : Prop :=
  Dao.Core.Kernel.Unfolding.Runs P b y n

def start {I : Type u} {V : I → Type v} {S : Type w}
    (see : ∀ i, S → V i) (src : I → List I) (x y : Nat → S) (n : Nat) (i : I) : Prop :=
  ∀ j, Dao.Core.Communication.Differences.Before src n j i → see j (x 0) = see j (y 0)

def acts {I : Type u} {A : Type x}
    (src : I → List I) (Touched : I → Prop) (a b : Nat → A) (n : Nat) (i : I) : Prop :=
  ∀ t m d, t + 1 + m = n → Touched d → Dao.Core.Communication.Differences.Before src m d i → a t = b t

def conclusion {I : Type u} {V : I → Type v} {S : Type w}
    (see : ∀ i, S → V i) (x y : Nat → S) (n : Nat) (i : I) : Prop :=
  see i (x n) = see i (y n)

end DaoEntry

def DaoStatement.{w1, w2, w3, w4} : Prop :=
  ∀ {I : Type w1} {V : I → Type w2} {S : Type w3} {A : Type w4}
    {P : Dao.Core.Kernel.Unfolding.Process S A} {see : ∀ i, S → V i}
    {src : I → List I} {Touched : I → Prop}
    {a b : Nat → A} {x y : Nat → S},
    DaoEntry.link P see src Touched →
    ∀ {n : Nat} {i : I},
      DaoEntry.hx P a x n →
      DaoEntry.hy P b y n →
      DaoEntry.start see src x y n i →
      DaoEntry.acts src Touched a b n i →
      DaoEntry.conclusion see x y n i

theorem daoStatementIsDao : DaoStatement.{u, v, w, x} :=
  @Dao.Core.Communication.Differences.settledBy

section Substitutions
set_option linter.unusedVariables false

def sigmaI (I : Type u) (V : I → Type v) (S : Type w) (A : Type x) (P : DaoliKernelV2Export.sp_Process S A)
    (see : ∀ i, S → V i) (src : I → DaoliKernelV2Export.sp_List I) (Touched : I → Prop)
    (a b : DaoliKernelV2Export.Nat → A) (xs ys : DaoliKernelV2Export.Nat → S)
    (link : WenEntry.link P see src Touched) (n : DaoliKernelV2Export.Nat) (i : I)
    (hx : WenEntry.hx P a xs n) (hy : WenEntry.hy P b ys n) (start : WenEntry.start see src xs ys n i)
    (acts : WenEntry.acts src Touched a b n i) : Type u := I
def sigmaV (I : Type u) (V : I → Type v) (S : Type w) (A : Type x) (P : DaoliKernelV2Export.sp_Process S A)
    (see : ∀ i, S → V i) (src : I → DaoliKernelV2Export.sp_List I) (Touched : I → Prop)
    (a b : DaoliKernelV2Export.Nat → A) (xs ys : DaoliKernelV2Export.Nat → S)
    (link : WenEntry.link P see src Touched) (n : DaoliKernelV2Export.Nat) (i : I)
    (hx : WenEntry.hx P a xs n) (hy : WenEntry.hy P b ys n) (start : WenEntry.start see src xs ys n i)
    (acts : WenEntry.acts src Touched a b n i) : I → Type v := V
def sigmaS (I : Type u) (V : I → Type v) (S : Type w) (A : Type x) (P : DaoliKernelV2Export.sp_Process S A)
    (see : ∀ i, S → V i) (src : I → DaoliKernelV2Export.sp_List I) (Touched : I → Prop)
    (a b : DaoliKernelV2Export.Nat → A) (xs ys : DaoliKernelV2Export.Nat → S)
    (link : WenEntry.link P see src Touched) (n : DaoliKernelV2Export.Nat) (i : I)
    (hx : WenEntry.hx P a xs n) (hy : WenEntry.hy P b ys n) (start : WenEntry.start see src xs ys n i)
    (acts : WenEntry.acts src Touched a b n i) : Type w := S
def sigmaA (I : Type u) (V : I → Type v) (S : Type w) (A : Type x) (P : DaoliKernelV2Export.sp_Process S A)
    (see : ∀ i, S → V i) (src : I → DaoliKernelV2Export.sp_List I) (Touched : I → Prop)
    (a b : DaoliKernelV2Export.Nat → A) (xs ys : DaoliKernelV2Export.Nat → S)
    (link : WenEntry.link P see src Touched) (n : DaoliKernelV2Export.Nat) (i : I)
    (hx : WenEntry.hx P a xs n) (hy : WenEntry.hy P b ys n) (start : WenEntry.start see src xs ys n i)
    (acts : WenEntry.acts src Touched a b n i) : Type x := A
def sigmaP (I : Type u) (V : I → Type v) (S : Type w) (A : Type x) (P : DaoliKernelV2Export.sp_Process S A)
    (see : ∀ i, S → V i) (src : I → DaoliKernelV2Export.sp_List I) (Touched : I → Prop)
    (a b : DaoliKernelV2Export.Nat → A) (xs ys : DaoliKernelV2Export.Nat → S)
    (link : WenEntry.link P see src Touched) (n : DaoliKernelV2Export.Nat) (i : I)
    (hx : WenEntry.hx P a xs n) (hy : WenEntry.hy P b ys n) (start : WenEntry.start see src xs ys n i)
    (acts : WenEntry.acts src Touched a b n i) : Dao.Core.Kernel.Unfolding.Process S A := procToDao P
def sigmaSee (I : Type u) (V : I → Type v) (S : Type w) (A : Type x) (P : DaoliKernelV2Export.sp_Process S A)
    (see : ∀ i, S → V i) (src : I → DaoliKernelV2Export.sp_List I) (Touched : I → Prop)
    (a b : DaoliKernelV2Export.Nat → A) (xs ys : DaoliKernelV2Export.Nat → S)
    (link : WenEntry.link P see src Touched) (n : DaoliKernelV2Export.Nat) (i : I)
    (hx : WenEntry.hx P a xs n) (hy : WenEntry.hy P b ys n) (start : WenEntry.start see src xs ys n i)
    (acts : WenEntry.acts src Touched a b n i) : ∀ i, S → V i := see
def sigmaSrc (I : Type u) (V : I → Type v) (S : Type w) (A : Type x) (P : DaoliKernelV2Export.sp_Process S A)
    (see : ∀ i, S → V i) (src : I → DaoliKernelV2Export.sp_List I) (Touched : I → Prop)
    (a b : DaoliKernelV2Export.Nat → A) (xs ys : DaoliKernelV2Export.Nat → S)
    (link : WenEntry.link P see src Touched) (n : DaoliKernelV2Export.Nat) (i : I)
    (hx : WenEntry.hx P a xs n) (hy : WenEntry.hy P b ys n) (start : WenEntry.start see src xs ys n i)
    (acts : WenEntry.acts src Touched a b n i) : I → List I := fun j => listToDao (src j)
def sigmaTouched (I : Type u) (V : I → Type v) (S : Type w) (A : Type x) (P : DaoliKernelV2Export.sp_Process S A)
    (see : ∀ i, S → V i) (src : I → DaoliKernelV2Export.sp_List I) (Touched : I → Prop)
    (a b : DaoliKernelV2Export.Nat → A) (xs ys : DaoliKernelV2Export.Nat → S)
    (link : WenEntry.link P see src Touched) (n : DaoliKernelV2Export.Nat) (i : I)
    (hx : WenEntry.hx P a xs n) (hy : WenEntry.hy P b ys n) (start : WenEntry.start see src xs ys n i)
    (acts : WenEntry.acts src Touched a b n i) : I → Prop := Touched
def sigmaLowerA (I : Type u) (V : I → Type v) (S : Type w) (A : Type x) (P : DaoliKernelV2Export.sp_Process S A)
    (see : ∀ i, S → V i) (src : I → DaoliKernelV2Export.sp_List I) (Touched : I → Prop)
    (a b : DaoliKernelV2Export.Nat → A) (xs ys : DaoliKernelV2Export.Nat → S)
    (link : WenEntry.link P see src Touched) (n : DaoliKernelV2Export.Nat) (i : I)
    (hx : WenEntry.hx P a xs n) (hy : WenEntry.hy P b ys n) (start : WenEntry.start see src xs ys n i)
    (acts : WenEntry.acts src Touched a b n i) : Nat → A := fun k => a (natFromDao k)
def sigmaLowerB (I : Type u) (V : I → Type v) (S : Type w) (A : Type x) (P : DaoliKernelV2Export.sp_Process S A)
    (see : ∀ i, S → V i) (src : I → DaoliKernelV2Export.sp_List I) (Touched : I → Prop)
    (a b : DaoliKernelV2Export.Nat → A) (xs ys : DaoliKernelV2Export.Nat → S)
    (link : WenEntry.link P see src Touched) (n : DaoliKernelV2Export.Nat) (i : I)
    (hx : WenEntry.hx P a xs n) (hy : WenEntry.hy P b ys n) (start : WenEntry.start see src xs ys n i)
    (acts : WenEntry.acts src Touched a b n i) : Nat → A := fun k => b (natFromDao k)
def sigmaX (I : Type u) (V : I → Type v) (S : Type w) (A : Type x) (P : DaoliKernelV2Export.sp_Process S A)
    (see : ∀ i, S → V i) (src : I → DaoliKernelV2Export.sp_List I) (Touched : I → Prop)
    (a b : DaoliKernelV2Export.Nat → A) (xs ys : DaoliKernelV2Export.Nat → S)
    (link : WenEntry.link P see src Touched) (n : DaoliKernelV2Export.Nat) (i : I)
    (hx : WenEntry.hx P a xs n) (hy : WenEntry.hy P b ys n) (start : WenEntry.start see src xs ys n i)
    (acts : WenEntry.acts src Touched a b n i) : Nat → S := fun k => xs (natFromDao k)
def sigmaY (I : Type u) (V : I → Type v) (S : Type w) (A : Type x) (P : DaoliKernelV2Export.sp_Process S A)
    (see : ∀ i, S → V i) (src : I → DaoliKernelV2Export.sp_List I) (Touched : I → Prop)
    (a b : DaoliKernelV2Export.Nat → A) (xs ys : DaoliKernelV2Export.Nat → S)
    (link : WenEntry.link P see src Touched) (n : DaoliKernelV2Export.Nat) (i : I)
    (hx : WenEntry.hx P a xs n) (hy : WenEntry.hy P b ys n) (start : WenEntry.start see src xs ys n i)
    (acts : WenEntry.acts src Touched a b n i) : Nat → S := fun k => ys (natFromDao k)
def sigmaN (I : Type u) (V : I → Type v) (S : Type w) (A : Type x) (P : DaoliKernelV2Export.sp_Process S A)
    (see : ∀ i, S → V i) (src : I → DaoliKernelV2Export.sp_List I) (Touched : I → Prop)
    (a b : DaoliKernelV2Export.Nat → A) (xs ys : DaoliKernelV2Export.Nat → S)
    (link : WenEntry.link P see src Touched) (n : DaoliKernelV2Export.Nat) (i : I)
    (hx : WenEntry.hx P a xs n) (hy : WenEntry.hy P b ys n) (start : WenEntry.start see src xs ys n i)
    (acts : WenEntry.acts src Touched a b n i) : Nat := natToDao n
def sigmaLowerI (I : Type u) (V : I → Type v) (S : Type w) (A : Type x) (P : DaoliKernelV2Export.sp_Process S A)
    (see : ∀ i, S → V i) (src : I → DaoliKernelV2Export.sp_List I) (Touched : I → Prop)
    (a b : DaoliKernelV2Export.Nat → A) (xs ys : DaoliKernelV2Export.Nat → S)
    (link : WenEntry.link P see src Touched) (n : DaoliKernelV2Export.Nat) (i : I)
    (hx : WenEntry.hx P a xs n) (hy : WenEntry.hy P b ys n) (start : WenEntry.start see src xs ys n i)
    (acts : WenEntry.acts src Touched a b n i) : I := i

theorem linkGlue (I : Type u) (V : I → Type v) (S : Type w) (A : Type x) (P : DaoliKernelV2Export.sp_Process S A)
    (see : ∀ i, S → V i) (src : I → DaoliKernelV2Export.sp_List I) (Touched : I → Prop)
    (a b : DaoliKernelV2Export.Nat → A) (xs ys : DaoliKernelV2Export.Nat → S)
    (link : WenEntry.link P see src Touched) (n : DaoliKernelV2Export.Nat) (i : I)
    (hx : WenEntry.hx P a xs n) (hy : WenEntry.hy P b ys n) (start : WenEntry.start see src xs ys n i)
    (acts : WenEntry.acts src Touched a b n i) :
    DaoEntry.link
      (sigmaP I V S A P see src Touched a b xs ys link n i hx hy start acts)
      (sigmaSee I V S A P see src Touched a b xs ys link n i hx hy start acts)
      (sigmaSrc I V S A P see src Touched a b xs ys link n i hx hy start acts)
      (sigmaTouched I V S A P see src Touched a b xs ys link n i hx hy start acts) :=
  fun j {s t u1 u2 s1 t1} hs ht hAl hAct =>
    (eqIff _ _).mp (link j s t u1 u2 s1 t1
      ((stepToDaoIff P s u1 s1).mpr hs) ((stepToDaoIff P t u2 t1).mpr ht)
      (fun l hl => (eqIff _ _).mpr (hAl l (memToDao hl)))
      (fun htj => (eqIff _ _).mpr (hAct htj)))

theorem hxGlue (I : Type u) (V : I → Type v) (S : Type w) (A : Type x) (P : DaoliKernelV2Export.sp_Process S A)
    (see : ∀ i, S → V i) (src : I → DaoliKernelV2Export.sp_List I) (Touched : I → Prop)
    (a b : DaoliKernelV2Export.Nat → A) (xs ys : DaoliKernelV2Export.Nat → S)
    (link : WenEntry.link P see src Touched) (n : DaoliKernelV2Export.Nat) (i : I)
    (hx : WenEntry.hx P a xs n) (hy : WenEntry.hy P b ys n) (start : WenEntry.start see src xs ys n i)
    (acts : WenEntry.acts src Touched a b n i) :
    DaoEntry.hx
      (sigmaP I V S A P see src Touched a b xs ys link n i hx hy start acts)
      (sigmaLowerA I V S A P see src Touched a b xs ys link n i hx hy start acts)
      (sigmaX I V S A P see src Touched a b xs ys link n i hx hy start acts)
      (sigmaN I V S A P see src Touched a b xs ys link n i hx hy start acts) :=
  fun k hk =>
    (stepToDaoIff P _ _ _).mp
      (hx (natFromDao k) (eqSubst (p := fun z => DaoliKernelV2Export.DLe (DaoliKernelV2Export.Nat.succ (natFromDao k)) z) (natLeftInv n) (leFromDao hk)))

theorem hyGlue (I : Type u) (V : I → Type v) (S : Type w) (A : Type x) (P : DaoliKernelV2Export.sp_Process S A)
    (see : ∀ i, S → V i) (src : I → DaoliKernelV2Export.sp_List I) (Touched : I → Prop)
    (a b : DaoliKernelV2Export.Nat → A) (xs ys : DaoliKernelV2Export.Nat → S)
    (link : WenEntry.link P see src Touched) (n : DaoliKernelV2Export.Nat) (i : I)
    (hx : WenEntry.hx P a xs n) (hy : WenEntry.hy P b ys n) (start : WenEntry.start see src xs ys n i)
    (acts : WenEntry.acts src Touched a b n i) :
    DaoEntry.hy
      (sigmaP I V S A P see src Touched a b xs ys link n i hx hy start acts)
      (sigmaLowerB I V S A P see src Touched a b xs ys link n i hx hy start acts)
      (sigmaY I V S A P see src Touched a b xs ys link n i hx hy start acts)
      (sigmaN I V S A P see src Touched a b xs ys link n i hx hy start acts) :=
  fun k hk =>
    (stepToDaoIff P _ _ _).mp
      (hy (natFromDao k) (eqSubst (p := fun z => DaoliKernelV2Export.DLe (DaoliKernelV2Export.Nat.succ (natFromDao k)) z) (natLeftInv n) (leFromDao hk)))

theorem startGlue (I : Type u) (V : I → Type v) (S : Type w) (A : Type x) (P : DaoliKernelV2Export.sp_Process S A)
    (see : ∀ i, S → V i) (src : I → DaoliKernelV2Export.sp_List I) (Touched : I → Prop)
    (a b : DaoliKernelV2Export.Nat → A) (xs ys : DaoliKernelV2Export.Nat → S)
    (link : WenEntry.link P see src Touched) (n : DaoliKernelV2Export.Nat) (i : I)
    (hx : WenEntry.hx P a xs n) (hy : WenEntry.hy P b ys n) (start : WenEntry.start see src xs ys n i)
    (acts : WenEntry.acts src Touched a b n i) :
    DaoEntry.start
      (sigmaSee I V S A P see src Touched a b xs ys link n i hx hy start acts)
      (sigmaSrc I V S A P see src Touched a b xs ys link n i hx hy start acts)
      (sigmaX I V S A P see src Touched a b xs ys link n i hx hy start acts)
      (sigmaY I V S A P see src Touched a b xs ys link n i hx hy start acts)
      (sigmaN I V S A P see src Touched a b xs ys link n i hx hy start acts)
      (sigmaLowerI I V S A P see src Touched a b xs ys link n i hx hy start acts) :=
  fun j wb =>
    (eqIff _ _).mp (start j (eqSubst (p := fun z => DaoliKernelV2Export.sp_Before I src z j i) (natLeftInv n) (beforeFromDaoW wb)))

theorem actsGlue (I : Type u) (V : I → Type v) (S : Type w) (A : Type x) (P : DaoliKernelV2Export.sp_Process S A)
    (see : ∀ i, S → V i) (src : I → DaoliKernelV2Export.sp_List I) (Touched : I → Prop)
    (a b : DaoliKernelV2Export.Nat → A) (xs ys : DaoliKernelV2Export.Nat → S)
    (link : WenEntry.link P see src Touched) (n : DaoliKernelV2Export.Nat) (i : I)
    (hx : WenEntry.hx P a xs n) (hy : WenEntry.hy P b ys n) (start : WenEntry.start see src xs ys n i)
    (acts : WenEntry.acts src Touched a b n i) :
    DaoEntry.acts
      (sigmaSrc I V S A P see src Touched a b xs ys link n i hx hy start acts)
      (sigmaTouched I V S A P see src Touched a b xs ys link n i hx hy start acts)
      (sigmaLowerA I V S A P see src Touched a b xs ys link n i hx hy start acts)
      (sigmaLowerB I V S A P see src Touched a b xs ys link n i hx hy start acts)
      (sigmaN I V S A P see src Touched a b xs ys link n i hx hy start acts)
      (sigmaLowerI I V S A P see src Touched a b xs ys link n i hx hy start acts) :=
  fun t m d heq htd wb =>
    let heqW : DaoliKernelV2Export.add (DaoliKernelV2Export.add (natFromDao t) (.succ .zero)) (natFromDao m) = n :=
      eqTrans
        (eqSymm (eqTrans (addFromDao (Nat.add t 1) m)
          (eqCongrArg (fun z => DaoliKernelV2Export.add z (natFromDao m)) (addFromDao t 1))))
        (eqTrans (eqCongrArg natFromDao heq) (natLeftInv n))
    (eqIff _ _).mp (acts (natFromDao t) (natFromDao m) d ((eqIff _ _).mpr heqW) htd (beforeFromDaoW wb))

theorem conclusionGlue (I : Type u) (V : I → Type v) (S : Type w) (A : Type x) (P : DaoliKernelV2Export.sp_Process S A)
    (see : ∀ i, S → V i) (src : I → DaoliKernelV2Export.sp_List I) (Touched : I → Prop)
    (a b : DaoliKernelV2Export.Nat → A) (xs ys : DaoliKernelV2Export.Nat → S)
    (link : WenEntry.link P see src Touched) (n : DaoliKernelV2Export.Nat) (i : I)
    (hx : WenEntry.hx P a xs n) (hy : WenEntry.hy P b ys n) (start : WenEntry.start see src xs ys n i)
    (acts : WenEntry.acts src Touched a b n i)
    (hDao : DaoEntry.conclusion
      (sigmaSee I V S A P see src Touched a b xs ys link n i hx hy start acts)
      (sigmaX I V S A P see src Touched a b xs ys link n i hx hy start acts)
      (sigmaY I V S A P see src Touched a b xs ys link n i hx hy start acts)
      (sigmaN I V S A P see src Touched a b xs ys link n i hx hy start acts)
      (sigmaLowerI I V S A P see src Touched a b xs ys link n i hx hy start acts)) :
    WenEntry.conclusion see xs ys n i :=
  (eqIff _ _).mpr (eqSubst (p := fun z => see i (xs z) = see i (ys z)) (natLeftInv n) hDao)

end Substitutions

theorem wenFromDao : WenStatement.{u, v, w, x} :=
  fun I V S A P see src Touched a b xs ys link n i hx hy start acts =>
    conclusionGlue I V S A P see src Touched a b xs ys link n i hx hy start acts
      (@Dao.Core.Communication.Differences.settledBy
        (sigmaI I V S A P see src Touched a b xs ys link n i hx hy start acts)
        (sigmaV I V S A P see src Touched a b xs ys link n i hx hy start acts)
        (sigmaS I V S A P see src Touched a b xs ys link n i hx hy start acts)
        (sigmaA I V S A P see src Touched a b xs ys link n i hx hy start acts)
        (sigmaP I V S A P see src Touched a b xs ys link n i hx hy start acts)
        (sigmaSee I V S A P see src Touched a b xs ys link n i hx hy start acts)
        (sigmaSrc I V S A P see src Touched a b xs ys link n i hx hy start acts)
        (sigmaTouched I V S A P see src Touched a b xs ys link n i hx hy start acts)
        (sigmaLowerA I V S A P see src Touched a b xs ys link n i hx hy start acts)
        (sigmaLowerB I V S A P see src Touched a b xs ys link n i hx hy start acts)
        (sigmaX I V S A P see src Touched a b xs ys link n i hx hy start acts)
        (sigmaY I V S A P see src Touched a b xs ys link n i hx hy start acts)
        (linkGlue I V S A P see src Touched a b xs ys link n i hx hy start acts)
        (sigmaN I V S A P see src Touched a b xs ys link n i hx hy start acts)
        (sigmaLowerI I V S A P see src Touched a b xs ys link n i hx hy start acts)
        (hxGlue I V S A P see src Touched a b xs ys link n i hx hy start acts)
        (hyGlue I V S A P see src Touched a b xs ys link n i hx hy start acts)
        (startGlue I V S A P see src Touched a b xs ys link n i hx hy start acts)
        (actsGlue I V S A P see src Touched a b xs ys link n i hx hy start acts))

theorem daoFromWen : DaoStatement.{u, v, w, x} :=
  fun {I V S A P see src Touched a b x y} link {n i} hx hy start acts =>
    let hW := (eqIff _ _).mp
      (DaoliKernelV2Export.sp_differences_settled_by I V S A (procFromDao P) see
        (fun j => listFromDao (src j)) Touched
        (fun k => a (natToDao k)) (fun k => b (natToDao k))
        (fun k => x (natToDao k)) (fun k => y (natToDao k))
        (fun j _ _ _ _ _ _ hs ht hAl hAct =>
          (eqIff _ _).mpr (link j hs ht
            (fun l hl => (eqIff _ _).mp (hAl l (memFromDao hl)))
            (fun htj => (eqIff _ _).mp (hAct htj))))
        (natFromDao n) i
        (fun k hk => hx (natToDao k) (eqSubst (p := fun z => Nat.lt (natToDao k) z) (natRightInv n) (leToDao hk)))
        (fun k hk => hy (natToDao k) (eqSubst (p := fun z => Nat.lt (natToDao k) z) (natRightInv n) (leToDao hk)))
        (fun j wb => (eqIff _ _).mpr (start j (eqSubst (p := fun z => Dao.Core.Communication.Differences.Before src z j i) (natRightInv n) (beforeToDaoD wb))))
        (fun t m d heq htd wb =>
          let heqD : Nat.add (Nat.add (natToDao t) 1) (natToDao m) = n :=
            eqTrans (eqSymm (eqTrans (addToDao _ m) (eqCongrArg (fun z => Nat.add z (natToDao m)) (addToDao t (.succ .zero)))))
              (eqTrans (eqCongrArg natToDao ((eqIff _ _).mp heq)) (natRightInv n))
          (eqIff _ _).mpr (acts (natToDao t) (natToDao m) d heqD htd (beforeToDaoD wb))))
    eqSubst (p := fun z => see i (x z) = see i (y z)) (natRightInv n) hW

def spec : Guard.Spec where
  id := "sp_differences_settled_by"
  wenZh := "因果定显"
  wenEn := "sp_differences_settled_by"
  wenUnit := "DAO-CORE-SPINE-A"
  wenFile := "wen/examples/general/canon/07_core_alignment_spine.gwen"
  wenThm := ``DaoliKernelV2Export.sp_differences_settled_by
  daoThm := ``Dao.Core.Communication.Differences.settledBy
  daoFile := "formal/Dao/Core/Communication/Differences.lean"
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  dataBridges := DifferencesSettledBy.dataBridges
  helpers := [``iffRefl, ``eqSymm, ``eqTrans, ``eqCongrArg, ``eqCongr2, ``eqSubst,
    ``natZeroAdd, ``natSuccAdd, ``leAddRight, ``leSubExists,
    ``natToDao, ``natFromDao, ``natLeftInv, ``natRightInv, ``addToDao, ``addFromDao,
    ``leToDao, ``leFromDao, ``listToDao, ``listFromDao, ``listLeftInv, ``listRightInv,
    ``memToDao, ``memFromDao, ``procToDao, ``procFromDao, ``beforeFromDaoW, ``beforeToDaoD]
  wenFromDao := ``wenFromDao
  daoFromWen := ``daoFromWen
  grade := "c"
  relation := "instance"
  specialised := "exact bidirectional Differences.settledBy causal-propagation equivalence"
  wenSide := [
    { sort := "carrier", index := 0, name := "I" },
    { sort := "carrier", index := 1, name := "V" },
    { sort := "carrier", index := 2, name := "S" },
    { sort := "carrier", index := 3, name := "A" },
    { sort := "carrier", index := 4, name := "P" },
    { sort := "carrier", index := 5, name := "see" },
    { sort := "carrier", index := 6, name := "src" },
    { sort := "carrier", index := 7, name := "Touched" },
    { sort := "carrier", index := 8, name := "a" },
    { sort := "carrier", index := 9, name := "b" },
    { sort := "carrier", index := 10, name := "xs" },
    { sort := "carrier", index := 11, name := "ys" },
    { sort := "premise", index := 12, name := "link", entry := ``WenEntry.link },
    { sort := "carrier", index := 13, name := "n" },
    { sort := "carrier", index := 14, name := "i" },
    { sort := "premise", index := 15, name := "hx", entry := ``WenEntry.hx },
    { sort := "premise", index := 16, name := "hy", entry := ``WenEntry.hy },
    { sort := "premise", index := 17, name := "start", entry := ``WenEntry.start },
    { sort := "premise", index := 18, name := "acts", entry := ``WenEntry.acts },
    { sort := "conclusion", index := 19, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "carrier", index := 0, name := "I", glue := ``sigmaI },
    { sort := "carrier", index := 1, name := "V", glue := ``sigmaV },
    { sort := "carrier", index := 2, name := "S", glue := ``sigmaS },
    { sort := "carrier", index := 3, name := "A", glue := ``sigmaA },
    { sort := "carrier", index := 4, name := "P", glue := ``sigmaP },
    { sort := "carrier", index := 5, name := "see", glue := ``sigmaSee },
    { sort := "carrier", index := 6, name := "src", glue := ``sigmaSrc },
    { sort := "carrier", index := 7, name := "Touched", glue := ``sigmaTouched },
    { sort := "carrier", index := 8, name := "a", glue := ``sigmaLowerA },
    { sort := "carrier", index := 9, name := "b", glue := ``sigmaLowerB },
    { sort := "carrier", index := 10, name := "x", glue := ``sigmaX },
    { sort := "carrier", index := 11, name := "y", glue := ``sigmaY },
    { sort := "premise", index := 12, name := "link", entry := ``DaoEntry.link, glue := ``linkGlue },
    { sort := "carrier", index := 13, name := "n", glue := ``sigmaN },
    { sort := "carrier", index := 14, name := "i", glue := ``sigmaLowerI },
    { sort := "premise", index := 15, name := "a._@._internal._hyg.0", entry := ``DaoEntry.hx, glue := ``hxGlue },
    { sort := "premise", index := 16, name := "a._@._internal._hyg.0", entry := ``DaoEntry.hy, glue := ``hyGlue },
    { sort := "premise", index := 17, name := "a._@._internal._hyg.0", entry := ``DaoEntry.start, glue := ``startGlue },
    { sort := "premise", index := 18, name := "a._@._internal._hyg.0", entry := ``DaoEntry.acts, glue := ``actsGlue },
    { sort := "conclusion", index := 19, name := "conclusion", entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]

#eval Guard.run spec `WenBridges.General.CoreSpineCenter.DifferencesSettledByBridge
#print axioms wenFromDao
#print axioms daoFromWen

end DifferencesSettledByBridge

/-! ## 4. `逆模传活核|sp_backward_sim_box_safe` ↔ `ProcessTransfer.backwardSimTransfersBoxSafe` -/

namespace BackwardSimBoxSafe

open WenCone.sp_backward_sim_box_safe

theorem andIff {A B A' B' : Prop} (hA : A ↔ A') (hB : B ↔ B') :
    DaoliKernelV2Export.And A B ↔ A' ∧ B' :=
  ⟨fun h => DaoliKernelV2Export.And.rec (motive := fun _ => A' ∧ B')
     (fun a b => And.intro (hA.mp a) (hB.mp b)) h,
   fun h => And.rec (motive := fun _ => DaoliKernelV2Export.And A B)
     (fun a b => DaoliKernelV2Export.And.intro A B (hA.mpr a) (hB.mpr b)) h⟩

theorem existsIff {α : Sort u} {P Q : α → Prop} (h : ∀ a, P a ↔ Q a) :
    DaoliKernelV2Export.Exists α P ↔ ∃ a, Q a :=
  ⟨fun ex => DaoliKernelV2Export.Exists.rec (motive := fun _ => ∃ a, Q a)
     (fun a pa => Exists.intro a ((h a).mp pa)) ex,
   fun ex => Exists.rec (motive := fun _ => DaoliKernelV2Export.Exists α P)
     (fun a qa => DaoliKernelV2Export.Exists.intro α P a ((h a).mpr qa)) ex⟩

def procToDao {S : Type u} {A : Type w} (P : DaoliKernelV2Export.sp_Process S A) :
    Dao.Core.Kernel.Unfolding.Process S A :=
  match P with
  | .mk _ _ st => ⟨st⟩

def procFromDao {S : Type u} {A : Type w} (P : Dao.Core.Kernel.Unfolding.Process S A) :
    DaoliKernelV2Export.sp_Process S A :=
  DaoliKernelV2Export.sp_Process.mk S A P.step

theorem stepToDaoIff {S : Type u} {A : Type w} (P : DaoliKernelV2Export.sp_Process S A) (s : S) (a : A) (t : S) :
    DaoliKernelV2Export.sp_step S A P s a t ↔ (procToDao P).step s a t :=
  DaoliKernelV2Export.sp_Process.rec
    (motive := fun P0 => DaoliKernelV2Export.sp_step S A P0 s a t ↔ (procToDao P0).step s a t)
    (fun _ => iffRefl _) P

def listToDao {α : Type w} : DaoliKernelV2Export.sp_List α → List α
  | .nil _ => []
  | .cons _ a as => a :: listToDao as

def listFromDao {α : Type w} : List α → DaoliKernelV2Export.sp_List α
  | [] => DaoliKernelV2Export.sp_List.nil α
  | a :: as => DaoliKernelV2Export.sp_List.cons α a (listFromDao as)

theorem traceToDao {S : Type u} {A : Type w} {P : DaoliKernelV2Export.sp_Process S A}
    {s t : S} {as : DaoliKernelV2Export.sp_List A}
    (h : DaoliKernelV2Export.sp_Trace S A P s as t) :
    Dao.Core.Kernel.Unfolding.Trace (procToDao P) s (listToDao as) t :=
  DaoliKernelV2Export.sp_Trace.rec
    (motive := fun s0 as0 t0 _ => Dao.Core.Kernel.Unfolding.Trace (procToDao P) s0 (listToDao as0) t0)
    (fun s0 => Dao.Core.Kernel.Unfolding.Trace.nil s0)
    (fun _ _ _ _ _ hs _ ih => Dao.Core.Kernel.Unfolding.Trace.cons ((stepToDaoIff P _ _ _).mp hs) ih) h

theorem traceFromDao {S : Type u} {A : Type w} {P : DaoliKernelV2Export.sp_Process S A}
    {s t : S} {as : List A} (h : Dao.Core.Kernel.Unfolding.Trace (procToDao P) s as t) :
    DaoliKernelV2Export.sp_Trace S A P s (listFromDao as) t :=
  Dao.Core.Kernel.Unfolding.Trace.rec
    (motive := fun s0 as0 t0 _ => DaoliKernelV2Export.sp_Trace S A P s0 (listFromDao as0) t0)
    (fun s0 => DaoliKernelV2Export.sp_Trace.nil S A P s0)
    (fun {s0 m t0 a as0} hs _ ih =>
      DaoliKernelV2Export.sp_Trace.cons S A P s0 m t0 a (listFromDao as0) ((stepToDaoIff P s0 a m).mpr hs) ih) h

theorem reachToDaoIff {S : Type u} {A : Type w} (P : DaoliKernelV2Export.sp_Process S A) (s t : S) :
    DaoliKernelV2Export.sp_Reach S A P s t ↔ Dao.Core.Kernel.Unfolding.Reach (procToDao P) s t :=
  ⟨fun h => match (existsIff fun _ => iffRefl _).mp h with | ⟨as, ht⟩ => ⟨listToDao as, traceToDao ht⟩,
   fun ⟨as, ht⟩ => (existsIff fun _ => iffRefl _).mpr ⟨listFromDao as, traceFromDao ht⟩⟩

theorem reachFromDaoIff {S : Type u} {A : Type w} (P : Dao.Core.Kernel.Unfolding.Process S A) (s t : S) :
    DaoliKernelV2Export.sp_Reach S A (procFromDao P) s t ↔ Dao.Core.Kernel.Unfolding.Reach P s t :=
  reachToDaoIff (procFromDao P) s t

def dataBridges : List (Lean.Name × Lean.Name × Lean.Name) := [
  (``DaoliKernelV2Export.And, ``And, ``andIff),
  (``DaoliKernelV2Export.Exists, ``Exists, ``existsIff),
  (``DaoliKernelV2Export.sp_Process, ``Dao.Core.Kernel.Unfolding.Process, ``stepToDaoIff),
  (``DaoliKernelV2Export.sp_Reach, ``Dao.Core.Kernel.Unfolding.Reach, ``reachToDaoIff)]

end BackwardSimBoxSafe

namespace BackwardSimBoxSafeBridge

open WenBridges.General.CoreSpineCenter.BackwardSimBoxSafe
open WenCone.sp_backward_sim_box_safe

namespace WenEntry

def hSim {S : Type u} {X : Type v} {ActM ActW : Type w}
    (W : DaoliKernelV2Export.sp_Process X ActW) (M : DaoliKernelV2Export.sp_Process S ActM) (R : S → X → Prop) : Prop :=
  DaoliKernelV2Export.sp_BackwardSim S X ActM ActW W M R

def hSafe {S : Type u} {X : Type v} (R : S → X → Prop) (SafeM : S → Prop) (SafeW : X → Prop) : Prop :=
  DaoliKernelV2Export.sp_SafePullback S X R SafeM SafeW

def hRel {S : Type u} {X : Type v} (R : S → X → Prop) (s0 : S) (x0 : X) : Prop := R s0 x0

def hKernM {S : Type u} {ActM : Type w} (M : DaoliKernelV2Export.sp_Process S ActM) (SafeM : S → Prop) (s0 : S) : Prop :=
  DaoliKernelV2Export.sp_ViabilityKernel S ActM M SafeM s0

def conclusion {X : Type v} {ActW : Type w} (W : DaoliKernelV2Export.sp_Process X ActW) (SafeW : X → Prop) (x0 : X) : Prop :=
  DaoliKernelV2Export.sp_ViabilityKernel X ActW W SafeW x0

end WenEntry

set_option linter.unusedVariables false in
def WenStatement.{w1, w2, w3} : Prop :=
  ∀ (S : Type w1) (X : Type w2) (ActM : Type w3) (ActW : Type w3)
    (W : DaoliKernelV2Export.sp_Process X ActW) (M : DaoliKernelV2Export.sp_Process S ActM)
    (R : S → X → Prop) (SafeM : S → Prop) (SafeW : X → Prop)
    (hSim : WenEntry.hSim W M R) (hSafe : WenEntry.hSafe R SafeM SafeW)
    (s0 : S) (x0 : X) (hRel : WenEntry.hRel R s0 x0)
    (hKernM : WenEntry.hKernM M SafeM s0),
    WenEntry.conclusion W SafeW x0

theorem wenStatementIsExport : WenStatement.{u, v, w} :=
  @DaoliKernelV2Export.sp_backward_sim_box_safe

namespace DaoEntry

def hSim {S : Type u} {X : Type v} {ActM ActW : Type w}
    (W : Dao.Core.Kernel.Unfolding.Process X ActW) (M : Dao.Core.Kernel.Unfolding.Process S ActM) (R : S → X → Prop) : Prop :=
  Dao.Core.Structure.ProcessTransfer.BackwardSim W M R

def hSafe {S : Type u} {X : Type v} (R : S → X → Prop) (SafeM : S → Prop) (SafeW : X → Prop) : Prop :=
  Dao.Core.Structure.ProcessTransfer.SafePullback R SafeM SafeW

def hRel {S : Type u} {X : Type v} (R : S → X → Prop) (s₀ : S) (x₀ : X) : Prop := R s₀ x₀

def hKernM {S : Type u} {ActM : Type w} (M : Dao.Core.Kernel.Unfolding.Process S ActM) (SafeM : S → Prop) (s₀ : S) : Prop :=
  Dao.Core.Kernel.Fixpoint.ViabilityKernel M SafeM s₀

def conclusion {X : Type v} {ActW : Type w} (W : Dao.Core.Kernel.Unfolding.Process X ActW) (SafeW : X → Prop) (x₀ : X) : Prop :=
  Dao.Core.Kernel.Fixpoint.ViabilityKernel W SafeW x₀

end DaoEntry

def DaoStatement.{w1, w2, w3} : Prop :=
  ∀ {S : Type w1} {X : Type w2} {ActM : Type w3} {ActW : Type w3}
    {W : Dao.Core.Kernel.Unfolding.Process X ActW} {M : Dao.Core.Kernel.Unfolding.Process S ActM}
    {R : S → X → Prop} {SafeM : S → Prop} {SafeW : X → Prop},
    DaoEntry.hSim W M R → DaoEntry.hSafe R SafeM SafeW →
    ∀ {s₀ : S} {x₀ : X},
      DaoEntry.hRel R s₀ x₀ → DaoEntry.hKernM M SafeM s₀ →
      DaoEntry.conclusion W SafeW x₀

theorem daoStatementIsDao : DaoStatement.{u, v, w} :=
  @Dao.Core.Structure.ProcessTransfer.backwardSimTransfersBoxSafe

section Substitutions
set_option linter.unusedVariables false

def sigmaS (S : Type u) (X : Type v) (ActM ActW : Type w) (W : DaoliKernelV2Export.sp_Process X ActW)
    (M : DaoliKernelV2Export.sp_Process S ActM) (R : S → X → Prop) (SafeM : S → Prop) (SafeW : X → Prop)
    (hSim : WenEntry.hSim W M R) (hSafe : WenEntry.hSafe R SafeM SafeW) (s0 : S) (x0 : X)
    (hRel : WenEntry.hRel R s0 x0) (hKernM : WenEntry.hKernM M SafeM s0) : Type u := S
def sigmaX (S : Type u) (X : Type v) (ActM ActW : Type w) (W : DaoliKernelV2Export.sp_Process X ActW)
    (M : DaoliKernelV2Export.sp_Process S ActM) (R : S → X → Prop) (SafeM : S → Prop) (SafeW : X → Prop)
    (hSim : WenEntry.hSim W M R) (hSafe : WenEntry.hSafe R SafeM SafeW) (s0 : S) (x0 : X)
    (hRel : WenEntry.hRel R s0 x0) (hKernM : WenEntry.hKernM M SafeM s0) : Type v := X
def sigmaActM (S : Type u) (X : Type v) (ActM ActW : Type w) (W : DaoliKernelV2Export.sp_Process X ActW)
    (M : DaoliKernelV2Export.sp_Process S ActM) (R : S → X → Prop) (SafeM : S → Prop) (SafeW : X → Prop)
    (hSim : WenEntry.hSim W M R) (hSafe : WenEntry.hSafe R SafeM SafeW) (s0 : S) (x0 : X)
    (hRel : WenEntry.hRel R s0 x0) (hKernM : WenEntry.hKernM M SafeM s0) : Type w := ActM
def sigmaActW (S : Type u) (X : Type v) (ActM ActW : Type w) (W : DaoliKernelV2Export.sp_Process X ActW)
    (M : DaoliKernelV2Export.sp_Process S ActM) (R : S → X → Prop) (SafeM : S → Prop) (SafeW : X → Prop)
    (hSim : WenEntry.hSim W M R) (hSafe : WenEntry.hSafe R SafeM SafeW) (s0 : S) (x0 : X)
    (hRel : WenEntry.hRel R s0 x0) (hKernM : WenEntry.hKernM M SafeM s0) : Type w := ActW
def sigmaW (S : Type u) (X : Type v) (ActM ActW : Type w) (W : DaoliKernelV2Export.sp_Process X ActW)
    (M : DaoliKernelV2Export.sp_Process S ActM) (R : S → X → Prop) (SafeM : S → Prop) (SafeW : X → Prop)
    (hSim : WenEntry.hSim W M R) (hSafe : WenEntry.hSafe R SafeM SafeW) (s0 : S) (x0 : X)
    (hRel : WenEntry.hRel R s0 x0) (hKernM : WenEntry.hKernM M SafeM s0) : Dao.Core.Kernel.Unfolding.Process X ActW := procToDao W
def sigmaM (S : Type u) (X : Type v) (ActM ActW : Type w) (W : DaoliKernelV2Export.sp_Process X ActW)
    (M : DaoliKernelV2Export.sp_Process S ActM) (R : S → X → Prop) (SafeM : S → Prop) (SafeW : X → Prop)
    (hSim : WenEntry.hSim W M R) (hSafe : WenEntry.hSafe R SafeM SafeW) (s0 : S) (x0 : X)
    (hRel : WenEntry.hRel R s0 x0) (hKernM : WenEntry.hKernM M SafeM s0) : Dao.Core.Kernel.Unfolding.Process S ActM := procToDao M
def sigmaR (S : Type u) (X : Type v) (ActM ActW : Type w) (W : DaoliKernelV2Export.sp_Process X ActW)
    (M : DaoliKernelV2Export.sp_Process S ActM) (R : S → X → Prop) (SafeM : S → Prop) (SafeW : X → Prop)
    (hSim : WenEntry.hSim W M R) (hSafe : WenEntry.hSafe R SafeM SafeW) (s0 : S) (x0 : X)
    (hRel : WenEntry.hRel R s0 x0) (hKernM : WenEntry.hKernM M SafeM s0) : S → X → Prop := R
def sigmaSafeM (S : Type u) (X : Type v) (ActM ActW : Type w) (W : DaoliKernelV2Export.sp_Process X ActW)
    (M : DaoliKernelV2Export.sp_Process S ActM) (R : S → X → Prop) (SafeM : S → Prop) (SafeW : X → Prop)
    (hSim : WenEntry.hSim W M R) (hSafe : WenEntry.hSafe R SafeM SafeW) (s0 : S) (x0 : X)
    (hRel : WenEntry.hRel R s0 x0) (hKernM : WenEntry.hKernM M SafeM s0) : S → Prop := SafeM
def sigmaSafeW (S : Type u) (X : Type v) (ActM ActW : Type w) (W : DaoliKernelV2Export.sp_Process X ActW)
    (M : DaoliKernelV2Export.sp_Process S ActM) (R : S → X → Prop) (SafeM : S → Prop) (SafeW : X → Prop)
    (hSim : WenEntry.hSim W M R) (hSafe : WenEntry.hSafe R SafeM SafeW) (s0 : S) (x0 : X)
    (hRel : WenEntry.hRel R s0 x0) (hKernM : WenEntry.hKernM M SafeM s0) : X → Prop := SafeW
def sigmaS0 (S : Type u) (X : Type v) (ActM ActW : Type w) (W : DaoliKernelV2Export.sp_Process X ActW)
    (M : DaoliKernelV2Export.sp_Process S ActM) (R : S → X → Prop) (SafeM : S → Prop) (SafeW : X → Prop)
    (hSim : WenEntry.hSim W M R) (hSafe : WenEntry.hSafe R SafeM SafeW) (s0 : S) (x0 : X)
    (hRel : WenEntry.hRel R s0 x0) (hKernM : WenEntry.hKernM M SafeM s0) : S := s0
def sigmaX0 (S : Type u) (X : Type v) (ActM ActW : Type w) (W : DaoliKernelV2Export.sp_Process X ActW)
    (M : DaoliKernelV2Export.sp_Process S ActM) (R : S → X → Prop) (SafeM : S → Prop) (SafeW : X → Prop)
    (hSim : WenEntry.hSim W M R) (hSafe : WenEntry.hSafe R SafeM SafeW) (s0 : S) (x0 : X)
    (hRel : WenEntry.hRel R s0 x0) (hKernM : WenEntry.hKernM M SafeM s0) : X := x0

theorem hSimGlue (S : Type u) (X : Type v) (ActM ActW : Type w) (W : DaoliKernelV2Export.sp_Process X ActW)
    (M : DaoliKernelV2Export.sp_Process S ActM) (R : S → X → Prop) (SafeM : S → Prop) (SafeW : X → Prop)
    (hSim : WenEntry.hSim W M R) (hSafe : WenEntry.hSafe R SafeM SafeW) (s0 : S) (x0 : X)
    (hRel : WenEntry.hRel R s0 x0) (hKernM : WenEntry.hKernM M SafeM s0) :
    DaoEntry.hSim
      (sigmaW S X ActM ActW W M R SafeM SafeW hSim hSafe s0 x0 hRel hKernM)
      (sigmaM S X ActM ActW W M R SafeM SafeW hSim hSafe s0 x0 hRel hKernM)
      (sigmaR S X ActM ActW W M R SafeM SafeW hSim hSafe s0 x0 hRel hKernM) :=
  fun x a x1 hst s hr =>
    (existsIff fun b => existsIff fun s1 => andIff (stepToDaoIff M s b s1) (iffRefl _)).mp
      (hSim x a x1 ((stepToDaoIff W x a x1).mpr hst) s hr)

theorem hSafeGlue (S : Type u) (X : Type v) (ActM ActW : Type w) (W : DaoliKernelV2Export.sp_Process X ActW)
    (M : DaoliKernelV2Export.sp_Process S ActM) (R : S → X → Prop) (SafeM : S → Prop) (SafeW : X → Prop)
    (hSim : WenEntry.hSim W M R) (hSafe : WenEntry.hSafe R SafeM SafeW) (s0 : S) (x0 : X)
    (hRel : WenEntry.hRel R s0 x0) (hKernM : WenEntry.hKernM M SafeM s0) :
    DaoEntry.hSafe
      (sigmaR S X ActM ActW W M R SafeM SafeW hSim hSafe s0 x0 hRel hKernM)
      (sigmaSafeM S X ActM ActW W M R SafeM SafeW hSim hSafe s0 x0 hRel hKernM)
      (sigmaSafeW S X ActM ActW W M R SafeM SafeW hSim hSafe s0 x0 hRel hKernM) := hSafe

theorem hRelGlue (S : Type u) (X : Type v) (ActM ActW : Type w) (W : DaoliKernelV2Export.sp_Process X ActW)
    (M : DaoliKernelV2Export.sp_Process S ActM) (R : S → X → Prop) (SafeM : S → Prop) (SafeW : X → Prop)
    (hSim : WenEntry.hSim W M R) (hSafe : WenEntry.hSafe R SafeM SafeW) (s0 : S) (x0 : X)
    (hRel : WenEntry.hRel R s0 x0) (hKernM : WenEntry.hKernM M SafeM s0) :
    DaoEntry.hRel
      (sigmaR S X ActM ActW W M R SafeM SafeW hSim hSafe s0 x0 hRel hKernM)
      (sigmaS0 S X ActM ActW W M R SafeM SafeW hSim hSafe s0 x0 hRel hKernM)
      (sigmaX0 S X ActM ActW W M R SafeM SafeW hSim hSafe s0 x0 hRel hKernM) := hRel

theorem hKernMGlue (S : Type u) (X : Type v) (ActM ActW : Type w) (W : DaoliKernelV2Export.sp_Process X ActW)
    (M : DaoliKernelV2Export.sp_Process S ActM) (R : S → X → Prop) (SafeM : S → Prop) (SafeW : X → Prop)
    (hSim : WenEntry.hSim W M R) (hSafe : WenEntry.hSafe R SafeM SafeW) (s0 : S) (x0 : X)
    (hRel : WenEntry.hRel R s0 x0) (hKernM : WenEntry.hKernM M SafeM s0) :
    DaoEntry.hKernM
      (sigmaM S X ActM ActW W M R SafeM SafeW hSim hSafe s0 x0 hRel hKernM)
      (sigmaSafeM S X ActM ActW W M R SafeM SafeW hSim hSafe s0 x0 hRel hKernM)
      (sigmaS0 S X ActM ActW W M R SafeM SafeW hSim hSafe s0 x0 hRel hKernM) :=
  fun t hr => hKernM t ((reachToDaoIff M s0 t).mpr hr)

theorem conclusionGlue (S : Type u) (X : Type v) (ActM ActW : Type w) (W : DaoliKernelV2Export.sp_Process X ActW)
    (M : DaoliKernelV2Export.sp_Process S ActM) (R : S → X → Prop) (SafeM : S → Prop) (SafeW : X → Prop)
    (hSim : WenEntry.hSim W M R) (hSafe : WenEntry.hSafe R SafeM SafeW) (s0 : S) (x0 : X)
    (hRel : WenEntry.hRel R s0 x0) (hKernM : WenEntry.hKernM M SafeM s0)
    (hDao : DaoEntry.conclusion
      (sigmaW S X ActM ActW W M R SafeM SafeW hSim hSafe s0 x0 hRel hKernM)
      (sigmaSafeW S X ActM ActW W M R SafeM SafeW hSim hSafe s0 x0 hRel hKernM)
      (sigmaX0 S X ActM ActW W M R SafeM SafeW hSim hSafe s0 x0 hRel hKernM)) :
    WenEntry.conclusion W SafeW x0 :=
  fun t hr => hDao t ((reachToDaoIff W x0 t).mp hr)

end Substitutions

theorem wenFromDao : WenStatement.{u, v, w} :=
  fun S X ActM ActW W M R SafeM SafeW hSim hSafe s0 x0 hRel hKernM =>
    conclusionGlue S X ActM ActW W M R SafeM SafeW hSim hSafe s0 x0 hRel hKernM
      (@Dao.Core.Structure.ProcessTransfer.backwardSimTransfersBoxSafe
        (sigmaS S X ActM ActW W M R SafeM SafeW hSim hSafe s0 x0 hRel hKernM)
        (sigmaX S X ActM ActW W M R SafeM SafeW hSim hSafe s0 x0 hRel hKernM)
        (sigmaActM S X ActM ActW W M R SafeM SafeW hSim hSafe s0 x0 hRel hKernM)
        (sigmaActW S X ActM ActW W M R SafeM SafeW hSim hSafe s0 x0 hRel hKernM)
        (sigmaW S X ActM ActW W M R SafeM SafeW hSim hSafe s0 x0 hRel hKernM)
        (sigmaM S X ActM ActW W M R SafeM SafeW hSim hSafe s0 x0 hRel hKernM)
        (sigmaR S X ActM ActW W M R SafeM SafeW hSim hSafe s0 x0 hRel hKernM)
        (sigmaSafeM S X ActM ActW W M R SafeM SafeW hSim hSafe s0 x0 hRel hKernM)
        (sigmaSafeW S X ActM ActW W M R SafeM SafeW hSim hSafe s0 x0 hRel hKernM)
        (hSimGlue S X ActM ActW W M R SafeM SafeW hSim hSafe s0 x0 hRel hKernM)
        (hSafeGlue S X ActM ActW W M R SafeM SafeW hSim hSafe s0 x0 hRel hKernM)
        (sigmaS0 S X ActM ActW W M R SafeM SafeW hSim hSafe s0 x0 hRel hKernM)
        (sigmaX0 S X ActM ActW W M R SafeM SafeW hSim hSafe s0 x0 hRel hKernM)
        (hRelGlue S X ActM ActW W M R SafeM SafeW hSim hSafe s0 x0 hRel hKernM)
        (hKernMGlue S X ActM ActW W M R SafeM SafeW hSim hSafe s0 x0 hRel hKernM))

theorem daoFromWen : DaoStatement.{u, v, w} :=
  fun {S X ActM ActW W M R SafeM SafeW} hSim hSafe {s₀ x₀} hRel hKernM =>
    let hW := DaoliKernelV2Export.sp_backward_sim_box_safe S X ActM ActW
      (procFromDao W) (procFromDao M) R SafeM SafeW
      (fun x a x1 hst s hr => (existsIff fun _ => existsIff fun _ => andIff (iffRefl _) (iffRefl _)).mpr (hSim x a x1 hst s hr))
      hSafe s₀ x₀ hRel
      (fun t hr => hKernM t ((reachFromDaoIff M s₀ t).mp hr))
    fun t hr => hW t ((reachFromDaoIff W x₀ t).mpr hr)

def spec : Guard.Spec where
  id := "sp_backward_sim_box_safe"
  wenZh := "逆模传活核"
  wenEn := "sp_backward_sim_box_safe"
  wenUnit := "DAO-CORE-SPINE-A"
  wenFile := "wen/examples/general/canon/07_core_alignment_spine.gwen"
  wenThm := ``DaoliKernelV2Export.sp_backward_sim_box_safe
  daoThm := ``Dao.Core.Structure.ProcessTransfer.backwardSimTransfersBoxSafe
  daoFile := "formal/Dao/Core/Structure/ProcessTransfer.lean"
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  dataBridges := BackwardSimBoxSafe.dataBridges
  helpers := [``iffRefl, ``procToDao, ``procFromDao, ``listToDao, ``listFromDao,
    ``traceToDao, ``traceFromDao, ``reachFromDaoIff]
  wenFromDao := ``wenFromDao
  daoFromWen := ``daoFromWen
  grade := "c"
  relation := "instance"
  specialised := "exact bidirectional ProcessTransfer.backwardSimTransfersBoxSafe equivalence"
  wenSide := [
    { sort := "carrier", index := 0, name := "S" },
    { sort := "carrier", index := 1, name := "X" },
    { sort := "carrier", index := 2, name := "ActM" },
    { sort := "carrier", index := 3, name := "ActW" },
    { sort := "carrier", index := 4, name := "W" },
    { sort := "carrier", index := 5, name := "M" },
    { sort := "carrier", index := 6, name := "R" },
    { sort := "carrier", index := 7, name := "SafeM" },
    { sort := "carrier", index := 8, name := "SafeW" },
    { sort := "premise", index := 9, name := "hSim", entry := ``WenEntry.hSim },
    { sort := "premise", index := 10, name := "hSafe", entry := ``WenEntry.hSafe },
    { sort := "carrier", index := 11, name := "s0" },
    { sort := "carrier", index := 12, name := "x0" },
    { sort := "premise", index := 13, name := "hRel", entry := ``WenEntry.hRel },
    { sort := "premise", index := 14, name := "hKernM", entry := ``WenEntry.hKernM },
    { sort := "conclusion", index := 15, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "carrier", index := 0, name := "S", glue := ``sigmaS },
    { sort := "carrier", index := 1, name := "X", glue := ``sigmaX },
    { sort := "carrier", index := 2, name := "ActM", glue := ``sigmaActM },
    { sort := "carrier", index := 3, name := "ActW", glue := ``sigmaActW },
    { sort := "carrier", index := 4, name := "W", glue := ``sigmaW },
    { sort := "carrier", index := 5, name := "M", glue := ``sigmaM },
    { sort := "carrier", index := 6, name := "R", glue := ``sigmaR },
    { sort := "carrier", index := 7, name := "SafeM", glue := ``sigmaSafeM },
    { sort := "carrier", index := 8, name := "SafeW", glue := ``sigmaSafeW },
    { sort := "premise", index := 9, name := "hSim", entry := ``DaoEntry.hSim, glue := ``hSimGlue },
    { sort := "premise", index := 10, name := "hSafe", entry := ``DaoEntry.hSafe, glue := ``hSafeGlue },
    { sort := "carrier", index := 11, name := "s₀", glue := ``sigmaS0 },
    { sort := "carrier", index := 12, name := "x₀", glue := ``sigmaX0 },
    { sort := "premise", index := 13, name := "hRel", entry := ``DaoEntry.hRel, glue := ``hRelGlue },
    { sort := "premise", index := 14, name := "hKernM", entry := ``DaoEntry.hKernM, glue := ``hKernMGlue },
    { sort := "conclusion", index := 15, name := "conclusion", entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]

#eval Guard.run spec `WenBridges.General.CoreSpineCenter.BackwardSimBoxSafeBridge
#print axioms wenFromDao
#print axioms daoFromWen

end BackwardSimBoxSafeBridge

/-! ## 5. `双向传开未来|sp_two_way_open_future` ↔ `ProcessTransfer.twoWayTransferPreservesOpenFuture` -/

namespace TwoWayOpenFuture

open WenCone.sp_two_way_open_future

theorem andIff {A B A' B' : Prop} (hA : A ↔ A') (hB : B ↔ B') :
    DaoliKernelV2Export.And A B ↔ A' ∧ B' :=
  ⟨fun h => DaoliKernelV2Export.And.rec (motive := fun _ => A' ∧ B')
     (fun a b => And.intro (hA.mp a) (hB.mp b)) h,
   fun h => And.rec (motive := fun _ => DaoliKernelV2Export.And A B)
     (fun a b => DaoliKernelV2Export.And.intro A B (hA.mpr a) (hB.mpr b)) h⟩

theorem existsIff {α : Sort u} {P Q : α → Prop} (h : ∀ a, P a ↔ Q a) :
    DaoliKernelV2Export.Exists α P ↔ ∃ a, Q a :=
  ⟨fun ex => DaoliKernelV2Export.Exists.rec (motive := fun _ => ∃ a, Q a)
     (fun a pa => Exists.intro a ((h a).mp pa)) ex,
   fun ex => Exists.rec (motive := fun _ => DaoliKernelV2Export.Exists α P)
     (fun a qa => DaoliKernelV2Export.Exists.intro α P a ((h a).mpr qa)) ex⟩

def procToDao {S : Type u} {A : Type w} (P : DaoliKernelV2Export.sp_Process S A) :
    Dao.Core.Kernel.Unfolding.Process S A :=
  match P with
  | .mk _ _ st => ⟨st⟩

def procFromDao {S : Type u} {A : Type w} (P : Dao.Core.Kernel.Unfolding.Process S A) :
    DaoliKernelV2Export.sp_Process S A :=
  DaoliKernelV2Export.sp_Process.mk S A P.step

theorem stepToDaoIff {S : Type u} {A : Type w} (P : DaoliKernelV2Export.sp_Process S A) (s : S) (a : A) (t : S) :
    DaoliKernelV2Export.sp_step S A P s a t ↔ (procToDao P).step s a t :=
  DaoliKernelV2Export.sp_Process.rec
    (motive := fun P0 => DaoliKernelV2Export.sp_step S A P0 s a t ↔ (procToDao P0).step s a t)
    (fun _ => iffRefl _) P

def listToDao {α : Type w} : DaoliKernelV2Export.sp_List α → List α
  | .nil _ => []
  | .cons _ a as => a :: listToDao as

def listFromDao {α : Type w} : List α → DaoliKernelV2Export.sp_List α
  | [] => DaoliKernelV2Export.sp_List.nil α
  | a :: as => DaoliKernelV2Export.sp_List.cons α a (listFromDao as)

theorem traceToDao {S : Type u} {A : Type w} {P : DaoliKernelV2Export.sp_Process S A}
    {s t : S} {as : DaoliKernelV2Export.sp_List A}
    (h : DaoliKernelV2Export.sp_Trace S A P s as t) :
    Dao.Core.Kernel.Unfolding.Trace (procToDao P) s (listToDao as) t :=
  DaoliKernelV2Export.sp_Trace.rec
    (motive := fun s0 as0 t0 _ => Dao.Core.Kernel.Unfolding.Trace (procToDao P) s0 (listToDao as0) t0)
    (fun s0 => Dao.Core.Kernel.Unfolding.Trace.nil s0)
    (fun _ _ _ _ _ hs _ ih => Dao.Core.Kernel.Unfolding.Trace.cons ((stepToDaoIff P _ _ _).mp hs) ih) h

theorem traceFromDao {S : Type u} {A : Type w} {P : DaoliKernelV2Export.sp_Process S A}
    {s t : S} {as : List A} (h : Dao.Core.Kernel.Unfolding.Trace (procToDao P) s as t) :
    DaoliKernelV2Export.sp_Trace S A P s (listFromDao as) t :=
  Dao.Core.Kernel.Unfolding.Trace.rec
    (motive := fun s0 as0 t0 _ => DaoliKernelV2Export.sp_Trace S A P s0 (listFromDao as0) t0)
    (fun s0 => DaoliKernelV2Export.sp_Trace.nil S A P s0)
    (fun {s0 m t0 a as0} hs _ ih =>
      DaoliKernelV2Export.sp_Trace.cons S A P s0 m t0 a (listFromDao as0) ((stepToDaoIff P s0 a m).mpr hs) ih) h

theorem reachToDaoIff {S : Type u} {A : Type w} (P : DaoliKernelV2Export.sp_Process S A) (s t : S) :
    DaoliKernelV2Export.sp_Reach S A P s t ↔ Dao.Core.Kernel.Unfolding.Reach (procToDao P) s t :=
  ⟨fun h => match (existsIff fun _ => iffRefl _).mp h with | ⟨as, ht⟩ => ⟨listToDao as, traceToDao ht⟩,
   fun ⟨as, ht⟩ => (existsIff fun _ => iffRefl _).mpr ⟨listFromDao as, traceFromDao ht⟩⟩

theorem reachFromDaoIff {S : Type u} {A : Type w} (P : Dao.Core.Kernel.Unfolding.Process S A) (s t : S) :
    DaoliKernelV2Export.sp_Reach S A (procFromDao P) s t ↔ Dao.Core.Kernel.Unfolding.Reach P s t :=
  reachToDaoIff (procFromDao P) s t

theorem openFutureToDaoIff {S : Type u} {A : Type w} (P : DaoliKernelV2Export.sp_Process S A)
    (Safe Rec : S → Prop) (s : S) :
    DaoliKernelV2Export.sp_OpenFuture S A P Safe Rec s ↔
      Dao.Core.Dissipation.Deadlines.OpenFuture (procToDao P) Safe Rec s :=
  ⟨fun h t hr =>
     (andIff (iffRefl _) (existsIff fun u0 => andIff (reachToDaoIff P t u0) (iffRefl _))).mp
       (h t ((reachToDaoIff P s t).mpr hr)),
   fun h t hr =>
     (andIff (iffRefl _) (existsIff fun u0 => andIff (reachToDaoIff P t u0) (iffRefl _))).mpr
       (h t ((reachToDaoIff P s t).mp hr))⟩

theorem openFutureFromDaoIff {S : Type u} {A : Type w} (P : Dao.Core.Kernel.Unfolding.Process S A)
    (Safe Rec : S → Prop) (s : S) :
    DaoliKernelV2Export.sp_OpenFuture S A (procFromDao P) Safe Rec s ↔
      Dao.Core.Dissipation.Deadlines.OpenFuture P Safe Rec s :=
  openFutureToDaoIff (procFromDao P) Safe Rec s

def dataBridges : List (Lean.Name × Lean.Name × Lean.Name) := [
  (``DaoliKernelV2Export.And, ``And, ``andIff),
  (``DaoliKernelV2Export.Exists, ``Exists, ``existsIff),
  (``DaoliKernelV2Export.sp_Process, ``Dao.Core.Kernel.Unfolding.Process, ``stepToDaoIff),
  (``DaoliKernelV2Export.sp_OpenFuture, ``Dao.Core.Dissipation.Deadlines.OpenFuture, ``openFutureToDaoIff)]

end TwoWayOpenFuture

namespace TwoWayOpenFutureBridge

open WenBridges.General.CoreSpineCenter.TwoWayOpenFuture
open WenCone.sp_two_way_open_future

namespace WenEntry

def hBwd {S : Type u} {X : Type v} {ActM ActW : Type w}
    (W : DaoliKernelV2Export.sp_Process X ActW) (M : DaoliKernelV2Export.sp_Process S ActM) (R : S → X → Prop) : Prop :=
  DaoliKernelV2Export.sp_BackwardSim S X ActM ActW W M R
def hFwd {S : Type u} {X : Type v} {ActM ActW : Type w}
    (M : DaoliKernelV2Export.sp_Process S ActM) (W : DaoliKernelV2Export.sp_Process X ActW) (R : S → X → Prop) : Prop :=
  DaoliKernelV2Export.sp_ForwardTransport S X ActM ActW M W R
def hSafe {S : Type u} {X : Type v} (R : S → X → Prop) (SafeM : S → Prop) (SafeW : X → Prop) : Prop :=
  DaoliKernelV2Export.sp_SafePullback S X R SafeM SafeW
def hRec {S : Type u} {X : Type v} (R : S → X → Prop) (RecM : S → Prop) (RecW : X → Prop) : Prop :=
  DaoliKernelV2Export.sp_RecoverPullback S X R RecM RecW
def hRel {S : Type u} {X : Type v} (R : S → X → Prop) (s0 : S) (x0 : X) : Prop := R s0 x0
def hOpenM {S : Type u} {ActM : Type w} (M : DaoliKernelV2Export.sp_Process S ActM) (SafeM RecM : S → Prop) (s0 : S) : Prop :=
  DaoliKernelV2Export.sp_OpenFuture S ActM M SafeM RecM s0
def conclusion {X : Type v} {ActW : Type w} (W : DaoliKernelV2Export.sp_Process X ActW) (SafeW RecW : X → Prop) (x0 : X) : Prop :=
  DaoliKernelV2Export.sp_OpenFuture X ActW W SafeW RecW x0

end WenEntry

set_option linter.unusedVariables false in
def WenStatement.{w1, w2, w3} : Prop :=
  ∀ (S : Type w1) (X : Type w2) (ActM : Type w3) (ActW : Type w3)
    (M : DaoliKernelV2Export.sp_Process S ActM) (W : DaoliKernelV2Export.sp_Process X ActW)
    (R : S → X → Prop) (SafeM : S → Prop) (RecM : S → Prop) (SafeW : X → Prop) (RecW : X → Prop)
    (hBwd : WenEntry.hBwd W M R) (hFwd : WenEntry.hFwd M W R)
    (hSafe : WenEntry.hSafe R SafeM SafeW) (hRec : WenEntry.hRec R RecM RecW)
    (s0 : S) (x0 : X) (hRel : WenEntry.hRel R s0 x0)
    (hOpenM : WenEntry.hOpenM M SafeM RecM s0),
    WenEntry.conclusion W SafeW RecW x0

theorem wenStatementIsExport : WenStatement.{u, v, w} :=
  @DaoliKernelV2Export.sp_two_way_open_future

namespace DaoEntry

def hBwd {S : Type u} {X : Type v} {ActM ActW : Type w}
    (W : Dao.Core.Kernel.Unfolding.Process X ActW) (M : Dao.Core.Kernel.Unfolding.Process S ActM) (R : S → X → Prop) : Prop :=
  Dao.Core.Structure.ProcessTransfer.BackwardSim W M R
def hFwd {S : Type u} {X : Type v} {ActM ActW : Type w}
    (M : Dao.Core.Kernel.Unfolding.Process S ActM) (W : Dao.Core.Kernel.Unfolding.Process X ActW) (R : S → X → Prop) : Prop :=
  Dao.Core.Structure.ProcessTransfer.ForwardTransport M W R
def hSafe {S : Type u} {X : Type v} (R : S → X → Prop) (SafeM : S → Prop) (SafeW : X → Prop) : Prop :=
  Dao.Core.Structure.ProcessTransfer.SafePullback R SafeM SafeW
def hRec {S : Type u} {X : Type v} (R : S → X → Prop) (RecM : S → Prop) (RecW : X → Prop) : Prop :=
  Dao.Core.Structure.ProcessTransfer.RecoverPullback R RecM RecW
def hRel {S : Type u} {X : Type v} (R : S → X → Prop) (s₀ : S) (x₀ : X) : Prop := R s₀ x₀
def hOpenM {S : Type u} {ActM : Type w} (M : Dao.Core.Kernel.Unfolding.Process S ActM) (SafeM RecM : S → Prop) (s₀ : S) : Prop :=
  Dao.Core.Dissipation.Deadlines.OpenFuture M SafeM RecM s₀
def conclusion {X : Type v} {ActW : Type w} (W : Dao.Core.Kernel.Unfolding.Process X ActW) (SafeW RecW : X → Prop) (x₀ : X) : Prop :=
  Dao.Core.Dissipation.Deadlines.OpenFuture W SafeW RecW x₀

end DaoEntry

def DaoStatement.{w1, w2, w3} : Prop :=
  ∀ {S : Type w1} {X : Type w2} {ActM : Type w3} {ActW : Type w3}
    {M : Dao.Core.Kernel.Unfolding.Process S ActM} {W : Dao.Core.Kernel.Unfolding.Process X ActW}
    {R : S → X → Prop} {SafeM RecoverM : S → Prop} {SafeW RecoverW : X → Prop},
    DaoEntry.hBwd W M R → DaoEntry.hFwd M W R →
    DaoEntry.hSafe R SafeM SafeW → DaoEntry.hRec R RecoverM RecoverW →
    ∀ {s₀ : S} {x₀ : X},
      DaoEntry.hRel R s₀ x₀ → DaoEntry.hOpenM M SafeM RecoverM s₀ →
      DaoEntry.conclusion W SafeW RecoverW x₀

theorem daoStatementIsDao : DaoStatement.{u, v, w} :=
  @Dao.Core.Structure.ProcessTransfer.twoWayTransferPreservesOpenFuture

section Substitutions
set_option linter.unusedVariables false

def sigmaS (S : Type u) (X : Type v) (ActM ActW : Type w) (M : DaoliKernelV2Export.sp_Process S ActM) (W : DaoliKernelV2Export.sp_Process X ActW)
    (R : S → X → Prop) (SafeM RecM : S → Prop) (SafeW RecW : X → Prop)
    (hBwd : WenEntry.hBwd W M R) (hFwd : WenEntry.hFwd M W R) (hSafe : WenEntry.hSafe R SafeM SafeW) (hRec : WenEntry.hRec R RecM RecW)
    (s0 : S) (x0 : X) (hRel : WenEntry.hRel R s0 x0) (hOpenM : WenEntry.hOpenM M SafeM RecM s0) : Type u := S
def sigmaX (S : Type u) (X : Type v) (ActM ActW : Type w) (M : DaoliKernelV2Export.sp_Process S ActM) (W : DaoliKernelV2Export.sp_Process X ActW)
    (R : S → X → Prop) (SafeM RecM : S → Prop) (SafeW RecW : X → Prop)
    (hBwd : WenEntry.hBwd W M R) (hFwd : WenEntry.hFwd M W R) (hSafe : WenEntry.hSafe R SafeM SafeW) (hRec : WenEntry.hRec R RecM RecW)
    (s0 : S) (x0 : X) (hRel : WenEntry.hRel R s0 x0) (hOpenM : WenEntry.hOpenM M SafeM RecM s0) : Type v := X
def sigmaActM (S : Type u) (X : Type v) (ActM ActW : Type w) (M : DaoliKernelV2Export.sp_Process S ActM) (W : DaoliKernelV2Export.sp_Process X ActW)
    (R : S → X → Prop) (SafeM RecM : S → Prop) (SafeW RecW : X → Prop)
    (hBwd : WenEntry.hBwd W M R) (hFwd : WenEntry.hFwd M W R) (hSafe : WenEntry.hSafe R SafeM SafeW) (hRec : WenEntry.hRec R RecM RecW)
    (s0 : S) (x0 : X) (hRel : WenEntry.hRel R s0 x0) (hOpenM : WenEntry.hOpenM M SafeM RecM s0) : Type w := ActM
def sigmaActW (S : Type u) (X : Type v) (ActM ActW : Type w) (M : DaoliKernelV2Export.sp_Process S ActM) (W : DaoliKernelV2Export.sp_Process X ActW)
    (R : S → X → Prop) (SafeM RecM : S → Prop) (SafeW RecW : X → Prop)
    (hBwd : WenEntry.hBwd W M R) (hFwd : WenEntry.hFwd M W R) (hSafe : WenEntry.hSafe R SafeM SafeW) (hRec : WenEntry.hRec R RecM RecW)
    (s0 : S) (x0 : X) (hRel : WenEntry.hRel R s0 x0) (hOpenM : WenEntry.hOpenM M SafeM RecM s0) : Type w := ActW
def sigmaM (S : Type u) (X : Type v) (ActM ActW : Type w) (M : DaoliKernelV2Export.sp_Process S ActM) (W : DaoliKernelV2Export.sp_Process X ActW)
    (R : S → X → Prop) (SafeM RecM : S → Prop) (SafeW RecW : X → Prop)
    (hBwd : WenEntry.hBwd W M R) (hFwd : WenEntry.hFwd M W R) (hSafe : WenEntry.hSafe R SafeM SafeW) (hRec : WenEntry.hRec R RecM RecW)
    (s0 : S) (x0 : X) (hRel : WenEntry.hRel R s0 x0) (hOpenM : WenEntry.hOpenM M SafeM RecM s0) : Dao.Core.Kernel.Unfolding.Process S ActM := procToDao M
def sigmaW (S : Type u) (X : Type v) (ActM ActW : Type w) (M : DaoliKernelV2Export.sp_Process S ActM) (W : DaoliKernelV2Export.sp_Process X ActW)
    (R : S → X → Prop) (SafeM RecM : S → Prop) (SafeW RecW : X → Prop)
    (hBwd : WenEntry.hBwd W M R) (hFwd : WenEntry.hFwd M W R) (hSafe : WenEntry.hSafe R SafeM SafeW) (hRec : WenEntry.hRec R RecM RecW)
    (s0 : S) (x0 : X) (hRel : WenEntry.hRel R s0 x0) (hOpenM : WenEntry.hOpenM M SafeM RecM s0) : Dao.Core.Kernel.Unfolding.Process X ActW := procToDao W
def sigmaR (S : Type u) (X : Type v) (ActM ActW : Type w) (M : DaoliKernelV2Export.sp_Process S ActM) (W : DaoliKernelV2Export.sp_Process X ActW)
    (R : S → X → Prop) (SafeM RecM : S → Prop) (SafeW RecW : X → Prop)
    (hBwd : WenEntry.hBwd W M R) (hFwd : WenEntry.hFwd M W R) (hSafe : WenEntry.hSafe R SafeM SafeW) (hRec : WenEntry.hRec R RecM RecW)
    (s0 : S) (x0 : X) (hRel : WenEntry.hRel R s0 x0) (hOpenM : WenEntry.hOpenM M SafeM RecM s0) : S → X → Prop := R
def sigmaSafeM (S : Type u) (X : Type v) (ActM ActW : Type w) (M : DaoliKernelV2Export.sp_Process S ActM) (W : DaoliKernelV2Export.sp_Process X ActW)
    (R : S → X → Prop) (SafeM RecM : S → Prop) (SafeW RecW : X → Prop)
    (hBwd : WenEntry.hBwd W M R) (hFwd : WenEntry.hFwd M W R) (hSafe : WenEntry.hSafe R SafeM SafeW) (hRec : WenEntry.hRec R RecM RecW)
    (s0 : S) (x0 : X) (hRel : WenEntry.hRel R s0 x0) (hOpenM : WenEntry.hOpenM M SafeM RecM s0) : S → Prop := SafeM
def sigmaRecM (S : Type u) (X : Type v) (ActM ActW : Type w) (M : DaoliKernelV2Export.sp_Process S ActM) (W : DaoliKernelV2Export.sp_Process X ActW)
    (R : S → X → Prop) (SafeM RecM : S → Prop) (SafeW RecW : X → Prop)
    (hBwd : WenEntry.hBwd W M R) (hFwd : WenEntry.hFwd M W R) (hSafe : WenEntry.hSafe R SafeM SafeW) (hRec : WenEntry.hRec R RecM RecW)
    (s0 : S) (x0 : X) (hRel : WenEntry.hRel R s0 x0) (hOpenM : WenEntry.hOpenM M SafeM RecM s0) : S → Prop := RecM
def sigmaSafeW (S : Type u) (X : Type v) (ActM ActW : Type w) (M : DaoliKernelV2Export.sp_Process S ActM) (W : DaoliKernelV2Export.sp_Process X ActW)
    (R : S → X → Prop) (SafeM RecM : S → Prop) (SafeW RecW : X → Prop)
    (hBwd : WenEntry.hBwd W M R) (hFwd : WenEntry.hFwd M W R) (hSafe : WenEntry.hSafe R SafeM SafeW) (hRec : WenEntry.hRec R RecM RecW)
    (s0 : S) (x0 : X) (hRel : WenEntry.hRel R s0 x0) (hOpenM : WenEntry.hOpenM M SafeM RecM s0) : X → Prop := SafeW
def sigmaRecW (S : Type u) (X : Type v) (ActM ActW : Type w) (M : DaoliKernelV2Export.sp_Process S ActM) (W : DaoliKernelV2Export.sp_Process X ActW)
    (R : S → X → Prop) (SafeM RecM : S → Prop) (SafeW RecW : X → Prop)
    (hBwd : WenEntry.hBwd W M R) (hFwd : WenEntry.hFwd M W R) (hSafe : WenEntry.hSafe R SafeM SafeW) (hRec : WenEntry.hRec R RecM RecW)
    (s0 : S) (x0 : X) (hRel : WenEntry.hRel R s0 x0) (hOpenM : WenEntry.hOpenM M SafeM RecM s0) : X → Prop := RecW
def sigmaS0 (S : Type u) (X : Type v) (ActM ActW : Type w) (M : DaoliKernelV2Export.sp_Process S ActM) (W : DaoliKernelV2Export.sp_Process X ActW)
    (R : S → X → Prop) (SafeM RecM : S → Prop) (SafeW RecW : X → Prop)
    (hBwd : WenEntry.hBwd W M R) (hFwd : WenEntry.hFwd M W R) (hSafe : WenEntry.hSafe R SafeM SafeW) (hRec : WenEntry.hRec R RecM RecW)
    (s0 : S) (x0 : X) (hRel : WenEntry.hRel R s0 x0) (hOpenM : WenEntry.hOpenM M SafeM RecM s0) : S := s0
def sigmaX0 (S : Type u) (X : Type v) (ActM ActW : Type w) (M : DaoliKernelV2Export.sp_Process S ActM) (W : DaoliKernelV2Export.sp_Process X ActW)
    (R : S → X → Prop) (SafeM RecM : S → Prop) (SafeW RecW : X → Prop)
    (hBwd : WenEntry.hBwd W M R) (hFwd : WenEntry.hFwd M W R) (hSafe : WenEntry.hSafe R SafeM SafeW) (hRec : WenEntry.hRec R RecM RecW)
    (s0 : S) (x0 : X) (hRel : WenEntry.hRel R s0 x0) (hOpenM : WenEntry.hOpenM M SafeM RecM s0) : X := x0

theorem hBwdGlue (S : Type u) (X : Type v) (ActM ActW : Type w) (M : DaoliKernelV2Export.sp_Process S ActM) (W : DaoliKernelV2Export.sp_Process X ActW)
    (R : S → X → Prop) (SafeM RecM : S → Prop) (SafeW RecW : X → Prop)
    (hBwd : WenEntry.hBwd W M R) (hFwd : WenEntry.hFwd M W R) (hSafe : WenEntry.hSafe R SafeM SafeW) (hRec : WenEntry.hRec R RecM RecW)
    (s0 : S) (x0 : X) (hRel : WenEntry.hRel R s0 x0) (hOpenM : WenEntry.hOpenM M SafeM RecM s0) :
    DaoEntry.hBwd
      (sigmaW S X ActM ActW M W R SafeM RecM SafeW RecW hBwd hFwd hSafe hRec s0 x0 hRel hOpenM)
      (sigmaM S X ActM ActW M W R SafeM RecM SafeW RecW hBwd hFwd hSafe hRec s0 x0 hRel hOpenM)
      (sigmaR S X ActM ActW M W R SafeM RecM SafeW RecW hBwd hFwd hSafe hRec s0 x0 hRel hOpenM) :=
  fun x a x1 hst s hr =>
    (existsIff fun b => existsIff fun s1 => andIff (stepToDaoIff M s b s1) (iffRefl _)).mp
      (hBwd x a x1 ((stepToDaoIff W x a x1).mpr hst) s hr)

theorem hFwdGlue (S : Type u) (X : Type v) (ActM ActW : Type w) (M : DaoliKernelV2Export.sp_Process S ActM) (W : DaoliKernelV2Export.sp_Process X ActW)
    (R : S → X → Prop) (SafeM RecM : S → Prop) (SafeW RecW : X → Prop)
    (hBwd : WenEntry.hBwd W M R) (hFwd : WenEntry.hFwd M W R) (hSafe : WenEntry.hSafe R SafeM SafeW) (hRec : WenEntry.hRec R RecM RecW)
    (s0 : S) (x0 : X) (hRel : WenEntry.hRel R s0 x0) (hOpenM : WenEntry.hOpenM M SafeM RecM s0) :
    DaoEntry.hFwd
      (sigmaM S X ActM ActW M W R SafeM RecM SafeW RecW hBwd hFwd hSafe hRec s0 x0 hRel hOpenM)
      (sigmaW S X ActM ActW M W R SafeM RecM SafeW RecW hBwd hFwd hSafe hRec s0 x0 hRel hOpenM)
      (sigmaR S X ActM ActW M W R SafeM RecM SafeW RecW hBwd hFwd hSafe hRec s0 x0 hRel hOpenM) :=
  fun s x hr a s1 hst =>
    (existsIff fun b => existsIff fun x1 => andIff (stepToDaoIff W x b x1) (iffRefl _)).mp
      (hFwd s x hr a s1 ((stepToDaoIff M s a s1).mpr hst))

theorem hSafeGlue (S : Type u) (X : Type v) (ActM ActW : Type w) (M : DaoliKernelV2Export.sp_Process S ActM) (W : DaoliKernelV2Export.sp_Process X ActW)
    (R : S → X → Prop) (SafeM RecM : S → Prop) (SafeW RecW : X → Prop)
    (hBwd : WenEntry.hBwd W M R) (hFwd : WenEntry.hFwd M W R) (hSafe : WenEntry.hSafe R SafeM SafeW) (hRec : WenEntry.hRec R RecM RecW)
    (s0 : S) (x0 : X) (hRel : WenEntry.hRel R s0 x0) (hOpenM : WenEntry.hOpenM M SafeM RecM s0) :
    DaoEntry.hSafe
      (sigmaR S X ActM ActW M W R SafeM RecM SafeW RecW hBwd hFwd hSafe hRec s0 x0 hRel hOpenM)
      (sigmaSafeM S X ActM ActW M W R SafeM RecM SafeW RecW hBwd hFwd hSafe hRec s0 x0 hRel hOpenM)
      (sigmaSafeW S X ActM ActW M W R SafeM RecM SafeW RecW hBwd hFwd hSafe hRec s0 x0 hRel hOpenM) := hSafe

theorem hRecGlue (S : Type u) (X : Type v) (ActM ActW : Type w) (M : DaoliKernelV2Export.sp_Process S ActM) (W : DaoliKernelV2Export.sp_Process X ActW)
    (R : S → X → Prop) (SafeM RecM : S → Prop) (SafeW RecW : X → Prop)
    (hBwd : WenEntry.hBwd W M R) (hFwd : WenEntry.hFwd M W R) (hSafe : WenEntry.hSafe R SafeM SafeW) (hRec : WenEntry.hRec R RecM RecW)
    (s0 : S) (x0 : X) (hRel : WenEntry.hRel R s0 x0) (hOpenM : WenEntry.hOpenM M SafeM RecM s0) :
    DaoEntry.hRec
      (sigmaR S X ActM ActW M W R SafeM RecM SafeW RecW hBwd hFwd hSafe hRec s0 x0 hRel hOpenM)
      (sigmaRecM S X ActM ActW M W R SafeM RecM SafeW RecW hBwd hFwd hSafe hRec s0 x0 hRel hOpenM)
      (sigmaRecW S X ActM ActW M W R SafeM RecM SafeW RecW hBwd hFwd hSafe hRec s0 x0 hRel hOpenM) := hRec

theorem hRelGlue (S : Type u) (X : Type v) (ActM ActW : Type w) (M : DaoliKernelV2Export.sp_Process S ActM) (W : DaoliKernelV2Export.sp_Process X ActW)
    (R : S → X → Prop) (SafeM RecM : S → Prop) (SafeW RecW : X → Prop)
    (hBwd : WenEntry.hBwd W M R) (hFwd : WenEntry.hFwd M W R) (hSafe : WenEntry.hSafe R SafeM SafeW) (hRec : WenEntry.hRec R RecM RecW)
    (s0 : S) (x0 : X) (hRel : WenEntry.hRel R s0 x0) (hOpenM : WenEntry.hOpenM M SafeM RecM s0) :
    DaoEntry.hRel
      (sigmaR S X ActM ActW M W R SafeM RecM SafeW RecW hBwd hFwd hSafe hRec s0 x0 hRel hOpenM)
      (sigmaS0 S X ActM ActW M W R SafeM RecM SafeW RecW hBwd hFwd hSafe hRec s0 x0 hRel hOpenM)
      (sigmaX0 S X ActM ActW M W R SafeM RecM SafeW RecW hBwd hFwd hSafe hRec s0 x0 hRel hOpenM) := hRel

theorem hOpenMGlue (S : Type u) (X : Type v) (ActM ActW : Type w) (M : DaoliKernelV2Export.sp_Process S ActM) (W : DaoliKernelV2Export.sp_Process X ActW)
    (R : S → X → Prop) (SafeM RecM : S → Prop) (SafeW RecW : X → Prop)
    (hBwd : WenEntry.hBwd W M R) (hFwd : WenEntry.hFwd M W R) (hSafe : WenEntry.hSafe R SafeM SafeW) (hRec : WenEntry.hRec R RecM RecW)
    (s0 : S) (x0 : X) (hRel : WenEntry.hRel R s0 x0) (hOpenM : WenEntry.hOpenM M SafeM RecM s0) :
    DaoEntry.hOpenM
      (sigmaM S X ActM ActW M W R SafeM RecM SafeW RecW hBwd hFwd hSafe hRec s0 x0 hRel hOpenM)
      (sigmaSafeM S X ActM ActW M W R SafeM RecM SafeW RecW hBwd hFwd hSafe hRec s0 x0 hRel hOpenM)
      (sigmaRecM S X ActM ActW M W R SafeM RecM SafeW RecW hBwd hFwd hSafe hRec s0 x0 hRel hOpenM)
      (sigmaS0 S X ActM ActW M W R SafeM RecM SafeW RecW hBwd hFwd hSafe hRec s0 x0 hRel hOpenM) :=
  (openFutureToDaoIff M SafeM RecM s0).mp hOpenM

theorem conclusionGlue (S : Type u) (X : Type v) (ActM ActW : Type w) (M : DaoliKernelV2Export.sp_Process S ActM) (W : DaoliKernelV2Export.sp_Process X ActW)
    (R : S → X → Prop) (SafeM RecM : S → Prop) (SafeW RecW : X → Prop)
    (hBwd : WenEntry.hBwd W M R) (hFwd : WenEntry.hFwd M W R) (hSafe : WenEntry.hSafe R SafeM SafeW) (hRec : WenEntry.hRec R RecM RecW)
    (s0 : S) (x0 : X) (hRel : WenEntry.hRel R s0 x0) (hOpenM : WenEntry.hOpenM M SafeM RecM s0)
    (hDao : DaoEntry.conclusion
      (sigmaW S X ActM ActW M W R SafeM RecM SafeW RecW hBwd hFwd hSafe hRec s0 x0 hRel hOpenM)
      (sigmaSafeW S X ActM ActW M W R SafeM RecM SafeW RecW hBwd hFwd hSafe hRec s0 x0 hRel hOpenM)
      (sigmaRecW S X ActM ActW M W R SafeM RecM SafeW RecW hBwd hFwd hSafe hRec s0 x0 hRel hOpenM)
      (sigmaX0 S X ActM ActW M W R SafeM RecM SafeW RecW hBwd hFwd hSafe hRec s0 x0 hRel hOpenM)) :
    WenEntry.conclusion W SafeW RecW x0 :=
  (openFutureToDaoIff W SafeW RecW x0).mpr hDao

end Substitutions

theorem wenFromDao : WenStatement.{u, v, w} :=
  fun S X ActM ActW M W R SafeM RecM SafeW RecW hBwd hFwd hSafe hRec s0 x0 hRel hOpenM =>
    conclusionGlue S X ActM ActW M W R SafeM RecM SafeW RecW hBwd hFwd hSafe hRec s0 x0 hRel hOpenM
      (@Dao.Core.Structure.ProcessTransfer.twoWayTransferPreservesOpenFuture
        (sigmaS S X ActM ActW M W R SafeM RecM SafeW RecW hBwd hFwd hSafe hRec s0 x0 hRel hOpenM)
        (sigmaX S X ActM ActW M W R SafeM RecM SafeW RecW hBwd hFwd hSafe hRec s0 x0 hRel hOpenM)
        (sigmaActM S X ActM ActW M W R SafeM RecM SafeW RecW hBwd hFwd hSafe hRec s0 x0 hRel hOpenM)
        (sigmaActW S X ActM ActW M W R SafeM RecM SafeW RecW hBwd hFwd hSafe hRec s0 x0 hRel hOpenM)
        (sigmaM S X ActM ActW M W R SafeM RecM SafeW RecW hBwd hFwd hSafe hRec s0 x0 hRel hOpenM)
        (sigmaW S X ActM ActW M W R SafeM RecM SafeW RecW hBwd hFwd hSafe hRec s0 x0 hRel hOpenM)
        (sigmaR S X ActM ActW M W R SafeM RecM SafeW RecW hBwd hFwd hSafe hRec s0 x0 hRel hOpenM)
        (sigmaSafeM S X ActM ActW M W R SafeM RecM SafeW RecW hBwd hFwd hSafe hRec s0 x0 hRel hOpenM)
        (sigmaRecM S X ActM ActW M W R SafeM RecM SafeW RecW hBwd hFwd hSafe hRec s0 x0 hRel hOpenM)
        (sigmaSafeW S X ActM ActW M W R SafeM RecM SafeW RecW hBwd hFwd hSafe hRec s0 x0 hRel hOpenM)
        (sigmaRecW S X ActM ActW M W R SafeM RecM SafeW RecW hBwd hFwd hSafe hRec s0 x0 hRel hOpenM)
        (hBwdGlue S X ActM ActW M W R SafeM RecM SafeW RecW hBwd hFwd hSafe hRec s0 x0 hRel hOpenM)
        (hFwdGlue S X ActM ActW M W R SafeM RecM SafeW RecW hBwd hFwd hSafe hRec s0 x0 hRel hOpenM)
        (hSafeGlue S X ActM ActW M W R SafeM RecM SafeW RecW hBwd hFwd hSafe hRec s0 x0 hRel hOpenM)
        (hRecGlue S X ActM ActW M W R SafeM RecM SafeW RecW hBwd hFwd hSafe hRec s0 x0 hRel hOpenM)
        (sigmaS0 S X ActM ActW M W R SafeM RecM SafeW RecW hBwd hFwd hSafe hRec s0 x0 hRel hOpenM)
        (sigmaX0 S X ActM ActW M W R SafeM RecM SafeW RecW hBwd hFwd hSafe hRec s0 x0 hRel hOpenM)
        (hRelGlue S X ActM ActW M W R SafeM RecM SafeW RecW hBwd hFwd hSafe hRec s0 x0 hRel hOpenM)
        (hOpenMGlue S X ActM ActW M W R SafeM RecM SafeW RecW hBwd hFwd hSafe hRec s0 x0 hRel hOpenM))

theorem daoFromWen : DaoStatement.{u, v, w} :=
  fun {S X ActM ActW M W R SafeM RecoverM SafeW RecoverW} hBwd hFwd hSafe hRec {s₀ x₀} hRel hOpenM =>
    let hW := DaoliKernelV2Export.sp_two_way_open_future S X ActM ActW
      (procFromDao M) (procFromDao W) R SafeM RecoverM SafeW RecoverW
      (fun x a x1 hst s hr => (existsIff fun _ => existsIff fun _ => andIff (iffRefl _) (iffRefl _)).mpr (hBwd x a x1 hst s hr))
      (fun s x hr a s1 hst => (existsIff fun _ => existsIff fun _ => andIff (iffRefl _) (iffRefl _)).mpr (hFwd s x hr a s1 hst))
      hSafe hRec s₀ x₀ hRel
      ((openFutureFromDaoIff M SafeM RecoverM s₀).mpr hOpenM)
    (openFutureFromDaoIff W SafeW RecoverW x₀).mp hW

def spec : Guard.Spec where
  id := "sp_two_way_open_future"
  wenZh := "双向传开未来"
  wenEn := "sp_two_way_open_future"
  wenUnit := "DAO-CORE-SPINE-A"
  wenFile := "wen/examples/general/canon/07_core_alignment_spine.gwen"
  wenThm := ``DaoliKernelV2Export.sp_two_way_open_future
  daoThm := ``Dao.Core.Structure.ProcessTransfer.twoWayTransferPreservesOpenFuture
  daoFile := "formal/Dao/Core/Structure/ProcessTransfer.lean"
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  dataBridges := TwoWayOpenFuture.dataBridges
  helpers := [``iffRefl, ``procToDao, ``procFromDao, ``listToDao, ``listFromDao,
    ``traceToDao, ``traceFromDao, ``reachToDaoIff, ``reachFromDaoIff, ``openFutureFromDaoIff]
  wenFromDao := ``wenFromDao
  daoFromWen := ``daoFromWen
  grade := "c"
  relation := "instance"
  specialised := "exact bidirectional ProcessTransfer.twoWayTransferPreservesOpenFuture equivalence"
  wenSide := [
    { sort := "carrier", index := 0, name := "S" },
    { sort := "carrier", index := 1, name := "X" },
    { sort := "carrier", index := 2, name := "ActM" },
    { sort := "carrier", index := 3, name := "ActW" },
    { sort := "carrier", index := 4, name := "M" },
    { sort := "carrier", index := 5, name := "W" },
    { sort := "carrier", index := 6, name := "R" },
    { sort := "carrier", index := 7, name := "SafeM" },
    { sort := "carrier", index := 8, name := "RecM" },
    { sort := "carrier", index := 9, name := "SafeW" },
    { sort := "carrier", index := 10, name := "RecW" },
    { sort := "premise", index := 11, name := "hBwd", entry := ``WenEntry.hBwd },
    { sort := "premise", index := 12, name := "hFwd", entry := ``WenEntry.hFwd },
    { sort := "premise", index := 13, name := "hSafe", entry := ``WenEntry.hSafe },
    { sort := "premise", index := 14, name := "hRec", entry := ``WenEntry.hRec },
    { sort := "carrier", index := 15, name := "s0" },
    { sort := "carrier", index := 16, name := "x0" },
    { sort := "premise", index := 17, name := "hRel", entry := ``WenEntry.hRel },
    { sort := "premise", index := 18, name := "hOpenM", entry := ``WenEntry.hOpenM },
    { sort := "conclusion", index := 19, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "carrier", index := 0, name := "S", glue := ``sigmaS },
    { sort := "carrier", index := 1, name := "X", glue := ``sigmaX },
    { sort := "carrier", index := 2, name := "ActM", glue := ``sigmaActM },
    { sort := "carrier", index := 3, name := "ActW", glue := ``sigmaActW },
    { sort := "carrier", index := 4, name := "M", glue := ``sigmaM },
    { sort := "carrier", index := 5, name := "W", glue := ``sigmaW },
    { sort := "carrier", index := 6, name := "R", glue := ``sigmaR },
    { sort := "carrier", index := 7, name := "SafeM", glue := ``sigmaSafeM },
    { sort := "carrier", index := 8, name := "RecoverM", glue := ``sigmaRecM },
    { sort := "carrier", index := 9, name := "SafeW", glue := ``sigmaSafeW },
    { sort := "carrier", index := 10, name := "RecoverW", glue := ``sigmaRecW },
    { sort := "premise", index := 11, name := "hBwd", entry := ``DaoEntry.hBwd, glue := ``hBwdGlue },
    { sort := "premise", index := 12, name := "hFwd", entry := ``DaoEntry.hFwd, glue := ``hFwdGlue },
    { sort := "premise", index := 13, name := "hSafe", entry := ``DaoEntry.hSafe, glue := ``hSafeGlue },
    { sort := "premise", index := 14, name := "hRec", entry := ``DaoEntry.hRec, glue := ``hRecGlue },
    { sort := "carrier", index := 15, name := "s₀", glue := ``sigmaS0 },
    { sort := "carrier", index := 16, name := "x₀", glue := ``sigmaX0 },
    { sort := "premise", index := 17, name := "hRel", entry := ``DaoEntry.hRel, glue := ``hRelGlue },
    { sort := "premise", index := 18, name := "hOpenM", entry := ``DaoEntry.hOpenM, glue := ``hOpenMGlue },
    { sort := "conclusion", index := 19, name := "conclusion", entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]

#eval Guard.run spec `WenBridges.General.CoreSpineCenter.TwoWayOpenFutureBridge
#print axioms wenFromDao
#print axioms daoFromWen

end TwoWayOpenFutureBridge

/-! ## 6. `耦件共行充要|sp_coupled_event_scope_iff` ↔ `HandoffQuery.coupledEventScopeIff` -/

namespace CoupledEventScopeIff

open WenCone.sp_coupled_event_scope_iff

theorem andIff {A B A' B' : Prop} (hA : A ↔ A') (hB : B ↔ B') :
    DaoliKernelV2Export.And A B ↔ A' ∧ B' :=
  ⟨fun h => DaoliKernelV2Export.And.rec (motive := fun _ => A' ∧ B')
     (fun a b => And.intro (hA.mp a) (hB.mp b)) h,
   fun h => And.rec (motive := fun _ => DaoliKernelV2Export.And A B)
     (fun a b => DaoliKernelV2Export.And.intro A B (hA.mpr a) (hB.mpr b)) h⟩

theorem existsIff {α : Sort u} {P Q : α → Prop} (h : ∀ a, P a ↔ Q a) :
    DaoliKernelV2Export.Exists α P ↔ ∃ a, Q a :=
  ⟨fun ex => DaoliKernelV2Export.Exists.rec (motive := fun _ => ∃ a, Q a)
     (fun a pa => Exists.intro a ((h a).mp pa)) ex,
   fun ex => Exists.rec (motive := fun _ => DaoliKernelV2Export.Exists α P)
     (fun a qa => DaoliKernelV2Export.Exists.intro α P a ((h a).mpr qa)) ex⟩

def listToDao {α : Type w} : DaoliKernelV2Export.sp_List α → List α
  | .nil _ => []
  | .cons _ a as => a :: listToDao as

def listFromDao {α : Type w} : List α → DaoliKernelV2Export.sp_List α
  | [] => DaoliKernelV2Export.sp_List.nil α
  | a :: as => DaoliKernelV2Export.sp_List.cons α a (listFromDao as)

theorem listLeftInv {α : Type w} : ∀ xs : DaoliKernelV2Export.sp_List α, listFromDao (listToDao xs) = xs
  | .nil _ => Eq.refl _
  | .cons _ a as => eqCongrArg (DaoliKernelV2Export.sp_List.cons α a) (listLeftInv as)

theorem listRightInv {α : Type w} : ∀ xs : List α, listToDao (listFromDao xs) = xs
  | [] => Eq.refl []
  | a :: as => eqCongrArg (List.cons a) (listRightInv as)

theorem memToDao {α : Type w} {a : α} {xs : DaoliKernelV2Export.sp_List α}
    (h : DaoliKernelV2Export.sp_Mem α a xs) : a ∈ listToDao xs :=
  DaoliKernelV2Export.sp_Mem.rec (motive := fun xs0 _ => List.Mem a (listToDao xs0))
    (fun as => List.Mem.head (listToDao as))
    (fun b _ _ ih => List.Mem.tail b ih) h

theorem memFromDao {α : Type w} {a : α} {xs : List α} (h : a ∈ xs) :
    DaoliKernelV2Export.sp_Mem α a (listFromDao xs) :=
  List.Mem.rec (motive := fun xs0 _ => DaoliKernelV2Export.sp_Mem α a (listFromDao xs0))
    (fun {as} => DaoliKernelV2Export.sp_Mem.head α a (listFromDao as))
    (fun b _ _ ih => DaoliKernelV2Export.sp_Mem.tail α a b _ ih) h

theorem memIff {α : Type w} (a : α) (xs : DaoliKernelV2Export.sp_List α) :
    DaoliKernelV2Export.sp_Mem α a xs ↔ a ∈ listToDao xs :=
  ⟨memToDao, fun h => eqSubst (p := fun z => DaoliKernelV2Export.sp_Mem α a z) (listLeftInv xs) (memFromDao h)⟩

def hsToDao {S : Type u} {Ev : Type v} {A : Type w} {P : Type x} {R : Type y}
    (H : DaoliKernelV2Export.sp_HandoffSpec S Ev A P R) :
    Dao.Core.Structure.HandoffQuery.HandoffSpec S Ev A P R :=
  match H with
  | .mk _ _ _ _ _ adm ok cp rep => { admits := adm, ok := ok, canProbe := cp, reply := rep }

def hsFromDao {S : Type u} {Ev : Type v} {A : Type w} {P : Type x} {R : Type y}
    (H : Dao.Core.Structure.HandoffQuery.HandoffSpec S Ev A P R) :
    DaoliKernelV2Export.sp_HandoffSpec S Ev A P R :=
  DaoliKernelV2Export.sp_HandoffSpec.mk S Ev A P R H.admits H.ok H.canProbe H.reply

theorem canShareToDao {S : Type u} {Ev : Type v} {A : Type w} {P : Type x} {R : Type y}
    (H : DaoliKernelV2Export.sp_HandoffSpec S Ev A P R) (C : S → Prop) (e : Ev)
    (menu : DaoliKernelV2Export.sp_List A) :
    DaoliKernelV2Export.sp_CanShare
        (DaoliKernelV2Export.sp_Subtype S (fun z => DaoliKernelV2Export.And (C z) (DaoliKernelV2Export.sp_hs_admits S Ev A P R H e z))) A
        (fun s a => DaoliKernelV2Export.sp_hs_ok S Ev A P R H e (DaoliKernelV2Export.sp_sub_val S _ s) a) menu ↔
      Dao.Core.Structure.ChoiceScope.CanShare
        (fun (s : {x // C x ∧ (hsToDao H).admits e x}) (a : A) => (hsToDao H).ok e s.val a) (listToDao menu) :=
  DaoliKernelV2Export.sp_HandoffSpec.rec
    (motive := fun H0 =>
      DaoliKernelV2Export.sp_CanShare
          (DaoliKernelV2Export.sp_Subtype S (fun z => DaoliKernelV2Export.And (C z) (DaoliKernelV2Export.sp_hs_admits S Ev A P R H0 e z))) A
          (fun s a => DaoliKernelV2Export.sp_hs_ok S Ev A P R H0 e (DaoliKernelV2Export.sp_sub_val S _ s) a) menu ↔
        Dao.Core.Structure.ChoiceScope.CanShare
          (fun (s : {x // C x ∧ (hsToDao H0).admits e x}) (a : A) => (hsToDao H0).ok e s.val a) (listToDao menu))
    (fun adm ok _ _ =>
      let toSub : DaoliKernelV2Export.sp_Subtype S (fun z => DaoliKernelV2Export.And (C z) (adm e z)) → {x // C x ∧ adm e x} :=
        fun sw => DaoliKernelV2Export.sp_Subtype.rec (motive := fun _ => {x // C x ∧ adm e x})
          (fun v hp => ⟨v, (andIff (iffRefl _) (iffRefl _)).mp hp⟩) sw
      let fromSub : {x // C x ∧ adm e x} → DaoliKernelV2Export.sp_Subtype S (fun z => DaoliKernelV2Export.And (C z) (adm e z)) :=
        fun sd => DaoliKernelV2Export.sp_Subtype.mk S _ sd.val ((andIff (iffRefl _) (iffRefl _)).mpr sd.property)
      ⟨fun hSh hNe B hEach =>
         let hNeW := (existsIff fun a => memIff a menu).mpr hNe
         let BW : DaoliKernelV2Export.sp_Subtype S (fun z => DaoliKernelV2Export.And (C z) (adm e z)) → Prop := fun sw => B (toSub sw)
         let hEachW : ∀ sw, BW sw → DaoliKernelV2Export.Exists A (fun a => DaoliKernelV2Export.And (DaoliKernelV2Export.sp_Mem A a menu) (ok e (DaoliKernelV2Export.sp_sub_val S _ sw) a)) :=
           fun sw hB =>
             DaoliKernelV2Export.sp_Subtype.rec
               (motive := fun sw0 => B (toSub sw0) → DaoliKernelV2Export.Exists A (fun a => DaoliKernelV2Export.And (DaoliKernelV2Export.sp_Mem A a menu) (ok e (DaoliKernelV2Export.sp_sub_val S _ sw0) a)))
               (fun v hp hBv => (existsIff fun a => andIff (memIff a menu) (iffRefl _)).mpr (hEach ⟨v, (andIff (iffRefl _) (iffRefl _)).mp hp⟩ hBv)) sw hB
         match (existsIff fun a => andIff (memIff a menu) (iffRefl _)).mp (hSh hNeW BW hEachW) with
         | ⟨c, mc, hc⟩ => ⟨c, mc, fun sd hBd => hc (fromSub sd) hBd⟩,
       fun hSh hNeW BW hEachW =>
         let hNe := (existsIff fun a => memIff a menu).mp hNeW
         let B : {x // C x ∧ adm e x} → Prop := fun sd => BW (fromSub sd)
         let hEach : ∀ sd, B sd → ∃ a, a ∈ listToDao menu ∧ ok e sd.val a := fun sd hBd =>
           (existsIff fun a => andIff (memIff a menu) (iffRefl _)).mp (hEachW (fromSub sd) hBd)
         match hSh hNe B hEach with
         | ⟨c, mc, hc⟩ =>
           (existsIff fun a => andIff (memIff a menu) (iffRefl _)).mpr
             ⟨c, mc, fun sw hBw =>
               DaoliKernelV2Export.sp_Subtype.rec
                 (motive := fun sw0 => BW sw0 → ok e (DaoliKernelV2Export.sp_sub_val S _ sw0) c)
                 (fun v hp hBv =>
                   let hPropEq : DaoliKernelV2Export.And.intro (C v) (adm e v) ((andIff (iffRefl _) (iffRefl _)).mp hp).1 ((andIff (iffRefl _) (iffRefl _)).mp hp).2 = hp :=
                     DaoliKernelV2Export.And.rec
                       (motive := fun hp0 => DaoliKernelV2Export.And.intro (C v) (adm e v) ((andIff (iffRefl _) (iffRefl _)).mp hp0).1 ((andIff (iffRefl _) (iffRefl _)).mp hp0).2 = hp0)
                       (fun _ _ => Eq.refl _) hp
                   hc ⟨v, (andIff (iffRefl _) (iffRefl _)).mp hp⟩
                     (eqSubst (p := fun p0 => BW (DaoliKernelV2Export.sp_Subtype.mk S _ v p0)) (eqSymm hPropEq) hBv)) sw hBw⟩⟩) H

theorem rhsToDaoIff {S : Type u} {Ev : Type v} {A : Type w} {P : Type x} {R : Type y}
    (H : DaoliKernelV2Export.sp_HandoffSpec S Ev A P R) (C : S → Prop) (e : Ev)
    (menu : DaoliKernelV2Export.sp_List A) :
    (∀ a : A, DaoliKernelV2Export.sp_Mem A a menu → ∀ b : A, DaoliKernelV2Export.sp_Mem A b menu →
      DaoliKernelV2Export.Exists A fun c =>
        DaoliKernelV2Export.And (DaoliKernelV2Export.sp_Mem A c menu)
          (DaoliKernelV2Export.And
            (∀ s : S, C s → DaoliKernelV2Export.sp_hs_admits S Ev A P R H e s →
              DaoliKernelV2Export.sp_hs_ok S Ev A P R H e s a → DaoliKernelV2Export.sp_hs_ok S Ev A P R H e s c)
            (∀ s : S, C s → DaoliKernelV2Export.sp_hs_admits S Ev A P R H e s →
              DaoliKernelV2Export.sp_hs_ok S Ev A P R H e s b → DaoliKernelV2Export.sp_hs_ok S Ev A P R H e s c))) ↔
    (∀ a, a ∈ listToDao menu → ∀ b, b ∈ listToDao menu → ∃ c, c ∈ listToDao menu ∧
      (∀ s, C s → (hsToDao H).admits e s → (hsToDao H).ok e s a → (hsToDao H).ok e s c) ∧
      (∀ s, C s → (hsToDao H).admits e s → (hsToDao H).ok e s b → (hsToDao H).ok e s c)) :=
  DaoliKernelV2Export.sp_HandoffSpec.rec
    (motive := fun H0 =>
      (∀ a : A, DaoliKernelV2Export.sp_Mem A a menu → ∀ b : A, DaoliKernelV2Export.sp_Mem A b menu →
        DaoliKernelV2Export.Exists A fun c =>
          DaoliKernelV2Export.And (DaoliKernelV2Export.sp_Mem A c menu)
            (DaoliKernelV2Export.And
              (∀ s : S, C s → DaoliKernelV2Export.sp_hs_admits S Ev A P R H0 e s →
                DaoliKernelV2Export.sp_hs_ok S Ev A P R H0 e s a → DaoliKernelV2Export.sp_hs_ok S Ev A P R H0 e s c)
              (∀ s : S, C s → DaoliKernelV2Export.sp_hs_admits S Ev A P R H0 e s →
                DaoliKernelV2Export.sp_hs_ok S Ev A P R H0 e s b → DaoliKernelV2Export.sp_hs_ok S Ev A P R H0 e s c))) ↔
      (∀ a, a ∈ listToDao menu → ∀ b, b ∈ listToDao menu → ∃ c, c ∈ listToDao menu ∧
        (∀ s, C s → (hsToDao H0).admits e s → (hsToDao H0).ok e s a → (hsToDao H0).ok e s c) ∧
        (∀ s, C s → (hsToDao H0).admits e s → (hsToDao H0).ok e s b → (hsToDao H0).ok e s c)))
    (fun _ _ _ _ =>
      ⟨fun h a ma b mb =>
         (existsIff fun c => andIff (memIff c menu) (andIff (iffRefl _) (iffRefl _))).mp
           (h a ((memIff a menu).mpr ma) b ((memIff b menu).mpr mb)),
       fun h a ma b mb =>
         (existsIff fun c => andIff (memIff c menu) (andIff (iffRefl _) (iffRefl _))).mpr
           (h a ((memIff a menu).mp ma) b ((memIff b menu).mp mb))⟩) H

def dataBridges : List (Lean.Name × Lean.Name × Lean.Name) := [
  (``DaoliKernelV2Export.And, ``And, ``andIff),
  (``DaoliKernelV2Export.Exists, ``Exists, ``existsIff),
  (``DaoliKernelV2Export.sp_List, ``List, ``listLeftInv),
  (``DaoliKernelV2Export.sp_Mem, ``List.Mem, ``memIff),
  (``DaoliKernelV2Export.sp_HandoffSpec, ``Dao.Core.Structure.HandoffQuery.HandoffSpec, ``canShareToDao)]

end CoupledEventScopeIff

namespace CoupledEventScopeIffBridge

open WenBridges.General.CoreSpineCenter.CoupledEventScopeIff
open WenCone.sp_coupled_event_scope_iff

namespace WenEntry

def conclusion {S : Type u} {Ev : Type v} {A : Type w} {P : Type x} {R : Type y}
    (H : DaoliKernelV2Export.sp_HandoffSpec S Ev A P R) (C : S → Prop) (e : Ev)
    (menu : DaoliKernelV2Export.sp_List A) : Prop :=
  DaoliKernelV2Export.And
    (DaoliKernelV2Export.sp_CanShare
        (DaoliKernelV2Export.sp_Subtype S (fun z => DaoliKernelV2Export.And (C z) (DaoliKernelV2Export.sp_hs_admits S Ev A P R H e z))) A
        (fun s a => DaoliKernelV2Export.sp_hs_ok S Ev A P R H e (DaoliKernelV2Export.sp_sub_val S _ s) a) menu →
      ∀ a : A, DaoliKernelV2Export.sp_Mem A a menu → ∀ b : A, DaoliKernelV2Export.sp_Mem A b menu →
        DaoliKernelV2Export.Exists A fun c =>
          DaoliKernelV2Export.And (DaoliKernelV2Export.sp_Mem A c menu)
            (DaoliKernelV2Export.And
              (∀ s : S, C s → DaoliKernelV2Export.sp_hs_admits S Ev A P R H e s →
                DaoliKernelV2Export.sp_hs_ok S Ev A P R H e s a → DaoliKernelV2Export.sp_hs_ok S Ev A P R H e s c)
              (∀ s : S, C s → DaoliKernelV2Export.sp_hs_admits S Ev A P R H e s →
                DaoliKernelV2Export.sp_hs_ok S Ev A P R H e s b → DaoliKernelV2Export.sp_hs_ok S Ev A P R H e s c)))
    ((∀ a : A, DaoliKernelV2Export.sp_Mem A a menu → ∀ b : A, DaoliKernelV2Export.sp_Mem A b menu →
        DaoliKernelV2Export.Exists A fun c =>
          DaoliKernelV2Export.And (DaoliKernelV2Export.sp_Mem A c menu)
            (DaoliKernelV2Export.And
              (∀ s : S, C s → DaoliKernelV2Export.sp_hs_admits S Ev A P R H e s →
                DaoliKernelV2Export.sp_hs_ok S Ev A P R H e s a → DaoliKernelV2Export.sp_hs_ok S Ev A P R H e s c)
              (∀ s : S, C s → DaoliKernelV2Export.sp_hs_admits S Ev A P R H e s →
                DaoliKernelV2Export.sp_hs_ok S Ev A P R H e s b → DaoliKernelV2Export.sp_hs_ok S Ev A P R H e s c))) →
      DaoliKernelV2Export.sp_CanShare
        (DaoliKernelV2Export.sp_Subtype S (fun z => DaoliKernelV2Export.And (C z) (DaoliKernelV2Export.sp_hs_admits S Ev A P R H e z))) A
        (fun s a => DaoliKernelV2Export.sp_hs_ok S Ev A P R H e (DaoliKernelV2Export.sp_sub_val S _ s) a) menu)

end WenEntry

def WenStatement.{w1, w2, w3, w4, w5} : Prop :=
  ∀ (S : Type w1) (Ev : Type w2) (A : Type w3) (P : Type w4) (R : Type w5)
    (H : DaoliKernelV2Export.sp_HandoffSpec S Ev A P R) (C : S → Prop) (e : Ev)
    (menu : DaoliKernelV2Export.sp_List A),
    WenEntry.conclusion H C e menu

theorem wenStatementIsExport : WenStatement.{u, v, w, x, y} :=
  @DaoliKernelV2Export.sp_coupled_event_scope_iff

namespace DaoEntry

def conclusion {S : Type u} {Ev : Type v} {A : Type w} {P : Type x} {R : Type y}
    (H : Dao.Core.Structure.HandoffQuery.HandoffSpec S Ev A P R) (C : S → Prop) (e : Ev) (menu : List A) : Prop :=
  Dao.Core.Structure.ChoiceScope.CanShare (fun (s : {x // C x ∧ H.admits e x}) (a : A) => H.ok e s.val a) menu ↔
    ∀ a, a ∈ menu → ∀ b, b ∈ menu → ∃ c, c ∈ menu ∧
      (∀ s, C s → H.admits e s → H.ok e s a → H.ok e s c) ∧
      (∀ s, C s → H.admits e s → H.ok e s b → H.ok e s c)

end DaoEntry

def DaoStatement.{w1, w2, w3, w4, w5} : Prop :=
  ∀ {S : Type w1} {Ev : Type w2} {A : Type w3} {P : Type w4} {R : Type w5}
    (H : Dao.Core.Structure.HandoffQuery.HandoffSpec S Ev A P R) (C : S → Prop) (e : Ev) (menu : List A),
    DaoEntry.conclusion H C e menu

theorem daoStatementIsDao : DaoStatement.{u, v, w, x, y} :=
  @Dao.Core.Structure.HandoffQuery.coupledEventScopeIff

section Substitutions
set_option linter.unusedVariables false

def sigmaS (S : Type u) (Ev : Type v) (A : Type w) (P : Type x) (R : Type y)
    (H : DaoliKernelV2Export.sp_HandoffSpec S Ev A P R) (C : S → Prop) (e : Ev) (menu : DaoliKernelV2Export.sp_List A) : Type u := S
def sigmaEv (S : Type u) (Ev : Type v) (A : Type w) (P : Type x) (R : Type y)
    (H : DaoliKernelV2Export.sp_HandoffSpec S Ev A P R) (C : S → Prop) (e : Ev) (menu : DaoliKernelV2Export.sp_List A) : Type v := Ev
def sigmaA (S : Type u) (Ev : Type v) (A : Type w) (P : Type x) (R : Type y)
    (H : DaoliKernelV2Export.sp_HandoffSpec S Ev A P R) (C : S → Prop) (e : Ev) (menu : DaoliKernelV2Export.sp_List A) : Type w := A
def sigmaP (S : Type u) (Ev : Type v) (A : Type w) (P : Type x) (R : Type y)
    (H : DaoliKernelV2Export.sp_HandoffSpec S Ev A P R) (C : S → Prop) (e : Ev) (menu : DaoliKernelV2Export.sp_List A) : Type x := P
def sigmaR (S : Type u) (Ev : Type v) (A : Type w) (P : Type x) (R : Type y)
    (H : DaoliKernelV2Export.sp_HandoffSpec S Ev A P R) (C : S → Prop) (e : Ev) (menu : DaoliKernelV2Export.sp_List A) : Type y := R
def sigmaH (S : Type u) (Ev : Type v) (A : Type w) (P : Type x) (R : Type y)
    (H : DaoliKernelV2Export.sp_HandoffSpec S Ev A P R) (C : S → Prop) (e : Ev) (menu : DaoliKernelV2Export.sp_List A) :
    Dao.Core.Structure.HandoffQuery.HandoffSpec S Ev A P R := hsToDao H
def sigmaC (S : Type u) (Ev : Type v) (A : Type w) (P : Type x) (R : Type y)
    (H : DaoliKernelV2Export.sp_HandoffSpec S Ev A P R) (C : S → Prop) (e : Ev) (menu : DaoliKernelV2Export.sp_List A) : S → Prop := C
def sigmaE (S : Type u) (Ev : Type v) (A : Type w) (P : Type x) (R : Type y)
    (H : DaoliKernelV2Export.sp_HandoffSpec S Ev A P R) (C : S → Prop) (e : Ev) (menu : DaoliKernelV2Export.sp_List A) : Ev := e
def sigmaMenu (S : Type u) (Ev : Type v) (A : Type w) (P : Type x) (R : Type y)
    (H : DaoliKernelV2Export.sp_HandoffSpec S Ev A P R) (C : S → Prop) (e : Ev) (menu : DaoliKernelV2Export.sp_List A) : List A := listToDao menu

theorem conclusionGlue (S : Type u) (Ev : Type v) (A : Type w) (P : Type x) (R : Type y)
    (H : DaoliKernelV2Export.sp_HandoffSpec S Ev A P R) (C : S → Prop) (e : Ev) (menu : DaoliKernelV2Export.sp_List A)
    (hDao : DaoEntry.conclusion
      (sigmaH S Ev A P R H C e menu) (sigmaC S Ev A P R H C e menu)
      (sigmaE S Ev A P R H C e menu) (sigmaMenu S Ev A P R H C e menu)) :
    WenEntry.conclusion H C e menu :=
  (andIff (iffRefl _) (iffRefl _)).mpr
    ⟨fun h => (rhsToDaoIff H C e menu).mpr (hDao.mp ((canShareToDao H C e menu).mp h)),
     fun h => (canShareToDao H C e menu).mpr (hDao.mpr ((rhsToDaoIff H C e menu).mp h))⟩

end Substitutions

theorem wenFromDao : WenStatement.{u, v, w, x, y} :=
  fun S Ev A P R H C e menu =>
    conclusionGlue S Ev A P R H C e menu
      (@Dao.Core.Structure.HandoffQuery.coupledEventScopeIff
        (sigmaS S Ev A P R H C e menu) (sigmaEv S Ev A P R H C e menu)
        (sigmaA S Ev A P R H C e menu) (sigmaP S Ev A P R H C e menu)
        (sigmaR S Ev A P R H C e menu) (sigmaH S Ev A P R H C e menu)
        (sigmaC S Ev A P R H C e menu) (sigmaE S Ev A P R H C e menu)
        (sigmaMenu S Ev A P R H C e menu))

theorem daoFromWen : DaoStatement.{u, v, w, x, y} :=
  fun {S Ev A P R} H C e menu =>
    let HW := hsFromDao H
    let mW := listFromDao menu
    let hW := (andIff (iffRefl _) (iffRefl _)).mp
      (DaoliKernelV2Export.sp_coupled_event_scope_iff S Ev A P R HW C e mW)
    let hOnMapped : DaoEntry.conclusion H C e (listToDao mW) :=
      ⟨fun h => (rhsToDaoIff HW C e mW).mp (hW.1 ((canShareToDao HW C e mW).mpr h)),
       fun h => (canShareToDao HW C e mW).mp (hW.2 ((rhsToDaoIff HW C e mW).mpr h))⟩
    eqSubst (p := fun ms => DaoEntry.conclusion H C e ms) (listRightInv menu) hOnMapped

def spec : Guard.Spec where
  id := "sp_coupled_event_scope_iff"
  wenZh := "耦件共行充要"
  wenEn := "sp_coupled_event_scope_iff"
  wenUnit := "DAO-CORE-SPINE-A"
  wenFile := "wen/examples/general/canon/07_core_alignment_spine.gwen"
  wenThm := ``DaoliKernelV2Export.sp_coupled_event_scope_iff
  daoThm := ``Dao.Core.Structure.HandoffQuery.coupledEventScopeIff
  daoFile := "formal/Dao/Core/Structure/HandoffQuery.lean"
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  dataBridges := CoupledEventScopeIff.dataBridges
  helpers := [``iffRefl, ``eqSymm, ``eqCongrArg, ``eqSubst,
    ``listToDao, ``listFromDao, ``listLeftInv, ``listRightInv,
    ``memToDao, ``memFromDao, ``hsToDao, ``hsFromDao, ``rhsToDaoIff]
  wenFromDao := ``wenFromDao
  daoFromWen := ``daoFromWen
  grade := "c"
  relation := "instance"
  specialised := "exact bidirectional HandoffQuery.coupledEventScopeIff equivalence over 4-field HandoffSpec & Subtype"
  wenSide := [
    { sort := "carrier", index := 0, name := "S" },
    { sort := "carrier", index := 1, name := "Ev" },
    { sort := "carrier", index := 2, name := "A" },
    { sort := "carrier", index := 3, name := "P" },
    { sort := "carrier", index := 4, name := "R" },
    { sort := "carrier", index := 5, name := "H" },
    { sort := "carrier", index := 6, name := "C" },
    { sort := "carrier", index := 7, name := "e" },
    { sort := "carrier", index := 8, name := "menu" },
    { sort := "conclusion", index := 9, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "carrier", index := 0, name := "S", glue := ``sigmaS },
    { sort := "carrier", index := 1, name := "Ev", glue := ``sigmaEv },
    { sort := "carrier", index := 2, name := "A", glue := ``sigmaA },
    { sort := "carrier", index := 3, name := "P", glue := ``sigmaP },
    { sort := "carrier", index := 4, name := "R", glue := ``sigmaR },
    { sort := "carrier", index := 5, name := "H", glue := ``sigmaH },
    { sort := "carrier", index := 6, name := "C", glue := ``sigmaC },
    { sort := "carrier", index := 7, name := "e", glue := ``sigmaE },
    { sort := "carrier", index := 8, name := "menu", glue := ``sigmaMenu },
    { sort := "conclusion", index := 9, name := "conclusion", entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]

#eval Guard.run spec `WenBridges.General.CoreSpineCenter.CoupledEventScopeIffBridge
#print axioms wenFromDao
#print axioms daoFromWen

end CoupledEventScopeIffBridge

/-! ## 7. `奇偶矛盾破满足|sp_parity_contradiction_refutes_sat` ↔ `HypergraphGluing.parityContradictionRefutesSat` -/

namespace ParityContradictionRefutesSat

open WenCone.sp_parity_contradiction_refutes_sat

theorem falseIff : DaoliKernelV2Export.False ↔ False :=
  ⟨fun h => DaoliKernelV2Export.False.rec (motive := fun _ => False) h,
   fun h => False.rec (motive := fun _ => DaoliKernelV2Export.False) h⟩

theorem notIff {P Q : Prop} (h : P ↔ Q) : DaoliKernelV2Export.Not P ↔ ¬ Q :=
  ⟨fun np q => falseIff.mp (np (h.mpr q)),
   fun nq p => falseIff.mpr (nq (h.mp p))⟩

theorem eqIff {α : Sort u} (a b : α) : DaoliKernelV2Export.Eq α a b ↔ a = b :=
  ⟨fun h => DaoliKernelV2Export.Eq.rec (motive := fun x _ => a = x) (Eq.refl a) h,
   fun h => Eq.rec (motive := fun x _ => DaoliKernelV2Export.Eq α a x)
     (DaoliKernelV2Export.Eq.refl α a) h⟩

theorem andIff {A B A' B' : Prop} (hA : A ↔ A') (hB : B ↔ B') :
    DaoliKernelV2Export.And A B ↔ A' ∧ B' :=
  ⟨fun h => DaoliKernelV2Export.And.rec (motive := fun _ => A' ∧ B')
     (fun a b => And.intro (hA.mp a) (hB.mp b)) h,
   fun h => And.rec (motive := fun _ => DaoliKernelV2Export.And A B)
     (fun a b => DaoliKernelV2Export.And.intro A B (hA.mpr a) (hB.mpr b)) h⟩

theorem existsIff {α : Sort u} {P Q : α → Prop} (h : ∀ a, P a ↔ Q a) :
    DaoliKernelV2Export.Exists α P ↔ ∃ a, Q a :=
  ⟨fun ex => DaoliKernelV2Export.Exists.rec (motive := fun _ => ∃ a, Q a)
     (fun a pa => Exists.intro a ((h a).mp pa)) ex,
   fun ex => Exists.rec (motive := fun _ => DaoliKernelV2Export.Exists α P)
     (fun a qa => DaoliKernelV2Export.Exists.intro α P a ((h a).mpr qa)) ex⟩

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

theorem addToDao : ∀ a b, natToDao (DaoliKernelV2Export.add a b) = Nat.add (natToDao a) (natToDao b)
  | .zero, b => eqSymm (natZeroAdd (natToDao b))
  | .succ a, b => eqTrans (eqCongrArg Nat.succ (addToDao a b)) (eqSymm (natSuccAdd (natToDao a) (natToDao b)))

theorem addFromDao (a b : Nat) :
    natFromDao (Nat.add a b) = DaoliKernelV2Export.add (natFromDao a) (natFromDao b) :=
  eqTrans (eqCongrArg natFromDao (eqSymm (eqTrans (addToDao (natFromDao a) (natFromDao b))
    (eqCongr2 Nat.add (natRightInv a) (natRightInv b)))))
    (natLeftInv (DaoliKernelV2Export.add (natFromDao a) (natFromDao b)))

theorem leToDao {a b : DaoliKernelV2Export.Nat} (h : DaoliKernelV2Export.DLe a b) :
    Nat.le (natToDao a) (natToDao b) :=
  DaoliKernelV2Export.Exists.rec (motive := fun _ => Nat.le (natToDao a) (natToDao b))
    (fun k hk =>
      eqSubst (p := fun z => Nat.le (natToDao a) z)
        (eqTrans (eqSymm (addToDao a k)) (eqCongrArg natToDao ((eqIff _ _).mp hk)))
        (leAddRight (natToDao a) (natToDao k))) h

theorem leFromDao {a b : Nat} (h : Nat.le a b) :
    DaoliKernelV2Export.DLe (natFromDao a) (natFromDao b) :=
  match leSubExists h with
  | ⟨k, hk⟩ =>
    DaoliKernelV2Export.Exists.intro _ _ (natFromDao k)
      ((eqIff _ _).mpr (eqTrans (eqSymm (addFromDao a k)) (eqCongrArg natFromDao hk)))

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
  | true => Eq.refl true
  | false => Eq.refl false

theorem xorToDao : ∀ a b, boolToDao (DaoliKernelV2Export.bool_xor a b) = xor (boolToDao a) (boolToDao b)
  | .true, .true => Eq.refl false
  | .true, .false => Eq.refl true
  | .false, .true => Eq.refl true
  | .false, .false => Eq.refl false

theorem andBoolToDao : ∀ a b, boolToDao (DaoliKernelV2Export.bool_and a b) = (boolToDao a && boolToDao b)
  | .true, .true => Eq.refl true
  | .true, .false => Eq.refl false
  | .false, .true => Eq.refl false
  | .false, .false => Eq.refl false

def peToDao (e : DaoliKernelV2Export.sp_ParityEq) : Dao.Core.Structure.HypergraphGluing.ParityEq :=
  match e with
  | .mk coeff rhs => { coeff := fun i => boolToDao (coeff (natFromDao i)), rhs := boolToDao rhs }

def peFromDao (e : Dao.Core.Structure.HypergraphGluing.ParityEq) : DaoliKernelV2Export.sp_ParityEq :=
  DaoliKernelV2Export.sp_ParityEq.mk (fun i => boolFromDao (e.coeff (natToDao i))) (boolFromDao e.rhs)

def listMapToDao : DaoliKernelV2Export.sp_List DaoliKernelV2Export.sp_ParityEq → List Dao.Core.Structure.HypergraphGluing.ParityEq
  | .nil _ => []
  | .cons _ e es => peToDao e :: listMapToDao es

def listMapFromDao : List Dao.Core.Structure.HypergraphGluing.ParityEq → DaoliKernelV2Export.sp_List DaoliKernelV2Export.sp_ParityEq
  | [] => DaoliKernelV2Export.sp_List.nil _
  | e :: es => DaoliKernelV2Export.sp_List.cons _ (peFromDao e) (listMapFromDao es)

theorem memMapToDao {e : DaoliKernelV2Export.sp_ParityEq}
    {xs : DaoliKernelV2Export.sp_List DaoliKernelV2Export.sp_ParityEq}
    (h : DaoliKernelV2Export.sp_Mem DaoliKernelV2Export.sp_ParityEq e xs) :
    peToDao e ∈ listMapToDao xs :=
  DaoliKernelV2Export.sp_Mem.rec
    (motive := fun xs0 _ => List.Mem (peToDao e) (listMapToDao xs0))
    (fun as => List.Mem.head (listMapToDao as))
    (fun b _ _ ih => List.Mem.tail (peToDao b) ih) h

theorem memMapFromDao {e : Dao.Core.Structure.HypergraphGluing.ParityEq}
    {xs : List Dao.Core.Structure.HypergraphGluing.ParityEq}
    (h : e ∈ xs) :
    DaoliKernelV2Export.sp_Mem DaoliKernelV2Export.sp_ParityEq (peFromDao e) (listMapFromDao xs) :=
  List.Mem.rec
    (motive := fun xs0 _ => DaoliKernelV2Export.sp_Mem DaoliKernelV2Export.sp_ParityEq (peFromDao e) (listMapFromDao xs0))
    (fun {as} => DaoliKernelV2Export.sp_Mem.head _ (peFromDao e) (listMapFromDao as))
    (fun b _ _ ih => DaoliKernelV2Export.sp_Mem.tail _ (peFromDao e) (peFromDao b) _ ih) h

theorem memOfMemMapToDao {eD : Dao.Core.Structure.HypergraphGluing.ParityEq}
    {xs : DaoliKernelV2Export.sp_List DaoliKernelV2Export.sp_ParityEq}
    (h : eD ∈ listMapToDao xs) :
    ∃ eW, DaoliKernelV2Export.sp_Mem DaoliKernelV2Export.sp_ParityEq eW xs ∧ peToDao eW = eD :=
  DaoliKernelV2Export.sp_List.rec
    (motive := fun xs0 => List.Mem eD (listMapToDao xs0) →
      ∃ eW, DaoliKernelV2Export.sp_Mem DaoliKernelV2Export.sp_ParityEq eW xs0 ∧ peToDao eW = eD)
    (fun h0 =>
      List.Mem.rec
        (motive := fun ys _ => ys = [] →
          ∃ eW, DaoliKernelV2Export.sp_Mem DaoliKernelV2Export.sp_ParityEq eW (DaoliKernelV2Export.sp_List.nil _) ∧ peToDao eW = eD)
        (fun {_} he => False.rec (motive := fun _ => _)
          (eqSubst (p := fun z => List.rec (motive := fun _ => Prop) False (fun _ _ _ => True) z) he True.intro))
        (fun _ _ _ _ he => False.rec (motive := fun _ => _)
          (eqSubst (p := fun z => List.rec (motive := fun _ => Prop) False (fun _ _ _ => True) z) he True.intro))
        h0 (Eq.refl _))
    (fun hd tl ih h0 =>
      List.Mem.rec
        (motive := fun ys _ => ys = peToDao hd :: listMapToDao tl →
          ∃ eW, DaoliKernelV2Export.sp_Mem DaoliKernelV2Export.sp_ParityEq eW (DaoliKernelV2Export.sp_List.cons _ hd tl) ∧ peToDao eW = eD)
        (fun {_} he =>
          let hEq : eD = peToDao hd :=
            eqCongrArg (fun z => List.rec (motive := fun _ => Dao.Core.Structure.HypergraphGluing.ParityEq) (peToDao hd) (fun a _ _ => a) z) he
          ⟨hd, DaoliKernelV2Export.sp_Mem.head _ hd tl, eqSymm hEq⟩)
        (fun _ _ h1 _ he =>
          let hTl : _ = listMapToDao tl :=
            eqCongrArg (fun z => List.rec (motive := fun _ => List Dao.Core.Structure.HypergraphGluing.ParityEq) (listMapToDao tl) (fun _ t _ => t) z) he
          Exists.rec (motive := fun _ => _)
            (fun eW hPair => ⟨eW, DaoliKernelV2Export.sp_Mem.tail _ eW hd tl hPair.1, hPair.2⟩)
            (ih (eqSubst (p := fun z => List.Mem eD z) hTl h1)))
        h0 (Eq.refl _)) xs h

theorem memOfMemMapFromDao {eW : DaoliKernelV2Export.sp_ParityEq}
    {xs : List Dao.Core.Structure.HypergraphGluing.ParityEq}
    (h : DaoliKernelV2Export.sp_Mem DaoliKernelV2Export.sp_ParityEq eW (listMapFromDao xs)) :
    ∃ eD, eD ∈ xs ∧ peFromDao eD = eW :=
  List.rec
    (motive := fun xs0 =>
      DaoliKernelV2Export.sp_Mem DaoliKernelV2Export.sp_ParityEq eW (listMapFromDao xs0) →
      ∃ eD, eD ∈ xs0 ∧ peFromDao eD = eW)
    (fun h0 =>
      DaoliKernelV2Export.sp_Mem.rec
        (motive := fun ys _ => ys = DaoliKernelV2Export.sp_List.nil _ → ∃ eD, eD ∈ [] ∧ peFromDao eD = eW)
        (fun _ he => False.rec (motive := fun _ => _)
          (eqSubst (p := fun z => DaoliKernelV2Export.sp_List.rec (motive := fun _ => Prop) False (fun _ _ _ => True) z) he True.intro))
        (fun _ _ _ _ he => False.rec (motive := fun _ => _)
          (eqSubst (p := fun z => DaoliKernelV2Export.sp_List.rec (motive := fun _ => Prop) False (fun _ _ _ => True) z) he True.intro))
        h0 (Eq.refl _))
    (fun hd tl ih h0 =>
      DaoliKernelV2Export.sp_Mem.rec
        (motive := fun ys _ => ys = DaoliKernelV2Export.sp_List.cons _ (peFromDao hd) (listMapFromDao tl) →
          ∃ eD, eD ∈ hd :: tl ∧ peFromDao eD = eW)
        (fun _ he =>
          let hEq : eW = peFromDao hd :=
            eqCongrArg (fun z => DaoliKernelV2Export.sp_List.rec (motive := fun _ => DaoliKernelV2Export.sp_ParityEq) (peFromDao hd) (fun a _ _ => a) z) he
          ⟨hd, List.Mem.head tl, eqSymm hEq⟩)
        (fun _ as h1 _ he =>
          let hTl : as = listMapFromDao tl :=
            eqCongrArg (fun z => DaoliKernelV2Export.sp_List.rec (motive := fun _ => DaoliKernelV2Export.sp_List DaoliKernelV2Export.sp_ParityEq) (listMapFromDao tl) (fun _ t _ => t) z) he
          match ih (eqSubst (p := fun z => DaoliKernelV2Export.sp_Mem _ eW z) hTl h1) with
          | ⟨eD, hmd, heq⟩ => ⟨eD, List.Mem.tail hd hmd, heq⟩)
        h0 (Eq.refl _)) xs h

theorem xorRangeToDao (f : DaoliKernelV2Export.Nat → DaoliKernelV2Export.Bool) (g : Nat → Bool)
    (hfg : ∀ k, boolToDao (f (natFromDao k)) = g k) :
    ∀ n : DaoliKernelV2Export.Nat,
      boolToDao (DaoliKernelV2Export.sp_xorRange n f) = Dao.Core.Structure.HypergraphGluing.xorRange (natToDao n) g
  | .zero => Eq.refl false
  | .succ k =>
    eqTrans (xorToDao (DaoliKernelV2Export.sp_xorRange k f) (f k))
      (eqCongr2 xor (xorRangeToDao f g hfg k)
        (eqTrans (eqCongrArg (fun z => boolToDao (f z)) (eqSymm (natLeftInv k))) (hfg (natToDao k))))

theorem xorListToDao (f : DaoliKernelV2Export.sp_ParityEq → DaoliKernelV2Export.Bool)
    (g : Dao.Core.Structure.HypergraphGluing.ParityEq → Bool)
    (hfg : ∀ e, boolToDao (f e) = g (peToDao e)) :
    ∀ xs : DaoliKernelV2Export.sp_List DaoliKernelV2Export.sp_ParityEq,
      boolToDao (DaoliKernelV2Export.sp_xorList _ xs f) = Dao.Core.Structure.HypergraphGluing.xorList (listMapToDao xs) g
  | .nil _ => Eq.refl false
  | .cons _ e es =>
    eqTrans (xorToDao (f e) (DaoliKernelV2Export.sp_xorList _ es f))
      (eqCongr2 xor (hfg e) (xorListToDao f g hfg es))

theorem xorListFromDao (f : DaoliKernelV2Export.sp_ParityEq → DaoliKernelV2Export.Bool)
    (g : Dao.Core.Structure.HypergraphGluing.ParityEq → Bool)
    (hfg : ∀ e, boolToDao (f (peFromDao e)) = g e) :
    ∀ xs : List Dao.Core.Structure.HypergraphGluing.ParityEq,
      boolToDao (DaoliKernelV2Export.sp_xorList _ (listMapFromDao xs) f) = Dao.Core.Structure.HypergraphGluing.xorList xs g
  | [] => Eq.refl false
  | e :: es =>
    eqTrans (xorToDao (f (peFromDao e)) (DaoliKernelV2Export.sp_xorList _ (listMapFromDao es) f))
      (eqCongr2 xor (hfg e) (xorListFromDao f g hfg es))

theorem peCoeffToDao (e : DaoliKernelV2Export.sp_ParityEq) (i : Nat) :
    boolToDao (DaoliKernelV2Export.sp_pe_coeff e (natFromDao i)) = (peToDao e).coeff i :=
  DaoliKernelV2Export.sp_ParityEq.rec
    (motive := fun e0 => boolToDao (DaoliKernelV2Export.sp_pe_coeff e0 (natFromDao i)) = (peToDao e0).coeff i)
    (fun _ _ => Eq.refl _) e

theorem peRhsToDao (e : DaoliKernelV2Export.sp_ParityEq) :
    boolToDao (DaoliKernelV2Export.sp_pe_rhs e) = (peToDao e).rhs :=
  DaoliKernelV2Export.sp_ParityEq.rec
    (motive := fun e0 => boolToDao (DaoliKernelV2Export.sp_pe_rhs e0) = (peToDao e0).rhs)
    (fun _ _ => Eq.refl _) e

theorem evalToDao (n : DaoliKernelV2Export.Nat) (e : DaoliKernelV2Export.sp_ParityEq)
    (x : DaoliKernelV2Export.Nat → DaoliKernelV2Export.Bool) :
    boolToDao (DaoliKernelV2Export.sp_evalParityEq n e x) =
      Dao.Core.Structure.HypergraphGluing.evalParityEq (natToDao n) (peToDao e) (fun i => boolToDao (x (natFromDao i))) :=
  xorRangeToDao
    (fun i => DaoliKernelV2Export.bool_and (DaoliKernelV2Export.sp_pe_coeff e i) (x i))
    (fun i => (peToDao e).coeff i && boolToDao (x (natFromDao i)))
    (fun k => eqTrans (andBoolToDao _ _) (eqCongrArg (fun b => b && boolToDao (x (natFromDao k))) (peCoeffToDao e k))) n

theorem evalFromDao (n : Nat) (e : Dao.Core.Structure.HypergraphGluing.ParityEq) (x : Nat → Bool) :
    boolToDao (DaoliKernelV2Export.sp_evalParityEq (natFromDao n) (peFromDao e) (fun i => boolFromDao (x (natToDao i)))) =
      Dao.Core.Structure.HypergraphGluing.evalParityEq n e x :=
  eqTrans
    (xorRangeToDao
      (fun i => DaoliKernelV2Export.bool_and (boolFromDao (e.coeff (natToDao i))) (boolFromDao (x (natToDao i))))
      (fun i => e.coeff i && x i)
      (fun k =>
        eqTrans (andBoolToDao _ _)
          (eqCongr2 and
            (eqTrans (boolRightInv _) (eqCongrArg e.coeff (natRightInv k)))
            (eqTrans (boolRightInv _) (eqCongrArg x (natRightInv k)))))
      (natFromDao n))
    (eqCongrArg (fun m => Dao.Core.Structure.HypergraphGluing.xorRange m (fun i => e.coeff i && x i)) (natRightInv n))

def dataBridges : List (Lean.Name × Lean.Name × Lean.Name) := [
  (``DaoliKernelV2Export.False, ``False, ``falseIff),
  (``DaoliKernelV2Export.Not, ``Not, ``notIff),
  (``DaoliKernelV2Export.Eq, ``Eq, ``eqIff),
  (``DaoliKernelV2Export.And, ``And, ``andIff),
  (``DaoliKernelV2Export.Exists, ``Exists, ``existsIff),
  (``DaoliKernelV2Export.Nat, ``Nat, ``natLeftInv),
  (``DaoliKernelV2Export.Bool, ``Bool, ``boolLeftInv),
  (``DaoliKernelV2Export.sp_ParityEq, ``Dao.Core.Structure.HypergraphGluing.ParityEq, ``evalToDao)]

end ParityContradictionRefutesSat

namespace ParityContradictionRefutesSatBridge

open WenBridges.General.CoreSpineCenter.ParityContradictionRefutesSat
open WenCone.sp_parity_contradiction_refutes_sat

namespace WenEntry

def hCon (n : DaoliKernelV2Export.Nat) (eqs : DaoliKernelV2Export.sp_List DaoliKernelV2Export.sp_ParityEq) : Prop :=
  DaoliKernelV2Export.sp_ParityContradiction n eqs

def conclusion (n : DaoliKernelV2Export.Nat) (eqs : DaoliKernelV2Export.sp_List DaoliKernelV2Export.sp_ParityEq) : Prop :=
  DaoliKernelV2Export.Not (DaoliKernelV2Export.Exists (DaoliKernelV2Export.Nat → DaoliKernelV2Export.Bool) (fun x =>
    DaoliKernelV2Export.sp_ParitySatisfies n eqs x))

end WenEntry

set_option linter.unusedVariables false in
def WenStatement : Prop :=
  ∀ (n : DaoliKernelV2Export.Nat) (eqs : DaoliKernelV2Export.sp_List DaoliKernelV2Export.sp_ParityEq)
    (hCon : WenEntry.hCon n eqs),
    WenEntry.conclusion n eqs

theorem wenStatementIsExport : WenStatement :=
  @DaoliKernelV2Export.sp_parity_contradiction_refutes_sat

namespace DaoEntry

def hCon (n : Nat) (eqs : List Dao.Core.Structure.HypergraphGluing.ParityEq) : Prop :=
  Dao.Core.Structure.HypergraphGluing.ParityContradiction n eqs

def conclusion (n : Nat) (eqs : List Dao.Core.Structure.HypergraphGluing.ParityEq) : Prop :=
  ¬ ∃ x, Dao.Core.Structure.HypergraphGluing.ParitySatisfies n eqs x

end DaoEntry

def DaoStatement : Prop :=
  ∀ {n : Nat} {eqs : List Dao.Core.Structure.HypergraphGluing.ParityEq},
    DaoEntry.hCon n eqs → DaoEntry.conclusion n eqs

theorem daoStatementIsDao : DaoStatement :=
  @Dao.Core.Structure.HypergraphGluing.parityContradictionRefutesSat

section Substitutions
set_option linter.unusedVariables false

def sigmaN (n : DaoliKernelV2Export.Nat) (eqs : DaoliKernelV2Export.sp_List DaoliKernelV2Export.sp_ParityEq)
    (hCon : WenEntry.hCon n eqs) : Nat := natToDao n

def sigmaEqs (n : DaoliKernelV2Export.Nat) (eqs : DaoliKernelV2Export.sp_List DaoliKernelV2Export.sp_ParityEq)
    (hCon : WenEntry.hCon n eqs) : List Dao.Core.Structure.HypergraphGluing.ParityEq := listMapToDao eqs

theorem hConGlue (n : DaoliKernelV2Export.Nat) (eqs : DaoliKernelV2Export.sp_List DaoliKernelV2Export.sp_ParityEq)
    (hCon : WenEntry.hCon n eqs) :
    DaoEntry.hCon (sigmaN n eqs hCon) (sigmaEqs n eqs hCon) :=
  match (existsIff fun _ => andIff (iffRefl _) (andIff (iffRefl _) (iffRefl _))).mp hCon with
  | ⟨sub, hSub, hEven, hOdd⟩ =>
    ⟨listMapToDao sub,
     fun eD hm =>
       match memOfMemMapToDao hm with
       | ⟨eW, hmw, heq⟩ => eqSubst (p := fun z => z ∈ listMapToDao eqs) heq (memMapToDao (hSub eW hmw)),
     fun i hi =>
       let hiW : DaoliKernelV2Export.nat_lt (natFromDao i) n :=
         eqSubst (p := fun z => DaoliKernelV2Export.DLe (DaoliKernelV2Export.Nat.succ (natFromDao i)) z) (natLeftInv n) (leFromDao hi)
       eqTrans (eqSymm (xorListToDao (fun e => DaoliKernelV2Export.sp_pe_coeff e (natFromDao i)) (fun e => e.coeff i) (fun e => peCoeffToDao e i) sub))
         (eqCongrArg boolToDao ((eqIff _ _).mp (hEven (natFromDao i) hiW))),
     eqTrans (eqSymm (xorListToDao DaoliKernelV2Export.sp_pe_rhs (fun e => e.rhs) peRhsToDao sub))
       (eqCongrArg boolToDao ((eqIff _ _).mp hOdd))⟩

theorem conclusionGlue (n : DaoliKernelV2Export.Nat) (eqs : DaoliKernelV2Export.sp_List DaoliKernelV2Export.sp_ParityEq)
    (hCon : WenEntry.hCon n eqs)
    (hDao : DaoEntry.conclusion (sigmaN n eqs hCon) (sigmaEqs n eqs hCon)) :
    WenEntry.conclusion n eqs :=
  fun hEx =>
    falseIff.mpr (hDao
      (match (existsIff fun _ => iffRefl _).mp hEx with
       | ⟨x, hSat⟩ =>
         ⟨fun i => boolToDao (x (natFromDao i)),
          fun eD hm =>
            match memOfMemMapToDao hm with
            | ⟨eW, hmw, heq⟩ =>
              eqSubst (p := fun z => Dao.Core.Structure.HypergraphGluing.evalParityEq (natToDao n) z (fun i => boolToDao (x (natFromDao i))) = z.rhs) heq
                (eqTrans (eqSymm (evalToDao n eW x))
                  (eqTrans (eqCongrArg boolToDao ((eqIff _ _).mp (hSat eW hmw))) (peRhsToDao eW)))⟩))

end Substitutions

theorem wenFromDao : WenStatement :=
  fun n eqs hCon =>
    conclusionGlue n eqs hCon
      (@Dao.Core.Structure.HypergraphGluing.parityContradictionRefutesSat
        (sigmaN n eqs hCon) (sigmaEqs n eqs hCon) (hConGlue n eqs hCon))

theorem daoFromWen : DaoStatement :=
  fun {n eqs} hCon =>
    match hCon with
    | ⟨sub, hSub, hEven, hOdd⟩ =>
      let hConW : DaoliKernelV2Export.sp_ParityContradiction (natFromDao n) (listMapFromDao eqs) :=
        (existsIff fun _ => andIff (iffRefl _) (andIff (iffRefl _) (iffRefl _))).mpr
          ⟨listMapFromDao sub,
           fun _ hm =>
             match memOfMemMapFromDao hm with
             | ⟨eD, hmd, heq⟩ => eqSubst (p := fun z => DaoliKernelV2Export.sp_Mem _ z (listMapFromDao eqs)) heq (memMapFromDao (hSub eD hmd)),
           fun i hi =>
             let hiD : Nat.lt (natToDao i) n :=
               eqSubst (p := fun z => Nat.lt (natToDao i) z) (natRightInv n) (leToDao hi)
             (eqIff _ _).mpr
               (eqTrans (eqSymm (boolLeftInv _))
                 (eqCongrArg boolFromDao
                   (eqTrans
                     (xorListFromDao (fun e => DaoliKernelV2Export.sp_pe_coeff e i) (fun e => e.coeff (natToDao i))
                       (fun e => boolRightInv (e.coeff (natToDao i))) sub)
                     (hEven (natToDao i) hiD)))),
           (eqIff _ _).mpr
             (eqTrans (eqSymm (boolLeftInv _))
               (eqCongrArg boolFromDao
                 (eqTrans (xorListFromDao DaoliKernelV2Export.sp_pe_rhs (fun e => e.rhs) (fun e => boolRightInv e.rhs) sub) hOdd)))⟩
      let hW := DaoliKernelV2Export.sp_parity_contradiction_refutes_sat (natFromDao n) (listMapFromDao eqs) hConW
      fun ⟨x, hSat⟩ =>
        falseIff.mp (hW
          ((existsIff fun _ => iffRefl _).mpr
            ⟨fun i => boolFromDao (x (natToDao i)),
             fun _ hm =>
               match memOfMemMapFromDao hm with
               | ⟨eD, hmd, heq⟩ =>
                 eqSubst (p := fun z => DaoliKernelV2Export.Eq DaoliKernelV2Export.Bool
                     (DaoliKernelV2Export.sp_evalParityEq (natFromDao n) z (fun i => boolFromDao (x (natToDao i))))
                     (DaoliKernelV2Export.sp_pe_rhs z)) heq
                   ((eqIff _ _).mpr
                     (eqTrans (eqSymm (boolLeftInv _))
                       (eqCongrArg boolFromDao (eqTrans (evalFromDao n eD x) (hSat eD hmd)))))⟩))

def spec : Guard.Spec where
  id := "sp_parity_contradiction_refutes_sat"
  wenZh := "奇偶矛盾破满足"
  wenEn := "sp_parity_contradiction_refutes_sat"
  wenUnit := "DAO-CORE-SPINE-A"
  wenFile := "wen/examples/general/canon/07_core_alignment_spine.gwen"
  wenThm := ``DaoliKernelV2Export.sp_parity_contradiction_refutes_sat
  daoThm := ``Dao.Core.Structure.HypergraphGluing.parityContradictionRefutesSat
  daoFile := "formal/Dao/Core/Structure/HypergraphGluing.lean"
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  dataBridges := ParityContradictionRefutesSat.dataBridges
  helpers := [``iffRefl, ``eqSymm, ``eqTrans, ``eqCongrArg, ``eqCongr2, ``eqSubst,
    ``natZeroAdd, ``natSuccAdd, ``leAddRight, ``leSubExists,
    ``natToDao, ``natFromDao, ``natLeftInv, ``natRightInv, ``addToDao, ``addFromDao,
    ``leToDao, ``leFromDao, ``boolToDao, ``boolFromDao, ``boolLeftInv, ``boolRightInv,
    ``xorToDao, ``andBoolToDao, ``peToDao, ``peFromDao,
    ``listMapToDao, ``listMapFromDao, ``memMapToDao, ``memMapFromDao,
    ``memOfMemMapToDao, ``memOfMemMapFromDao,
    ``xorRangeToDao, ``xorListToDao, ``xorListFromDao,
    ``peCoeffToDao, ``peRhsToDao, ``evalFromDao]
  wenFromDao := ``wenFromDao
  daoFromWen := ``daoFromWen
  grade := "c"
  relation := "instance"
  specialised := "exact bidirectional HypergraphGluing.parityContradictionRefutesSat equivalence (pointwise, zero funext)"
  wenSide := [
    { sort := "carrier", index := 0, name := "n" },
    { sort := "carrier", index := 1, name := "eqs" },
    { sort := "premise", index := 2, name := "hCon", entry := ``WenEntry.hCon },
    { sort := "conclusion", index := 3, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "carrier", index := 0, name := "n", glue := ``sigmaN },
    { sort := "carrier", index := 1, name := "eqs", glue := ``sigmaEqs },
    { sort := "premise", index := 2, name := "hCon", entry := ``DaoEntry.hCon, glue := ``hConGlue },
    { sort := "conclusion", index := 3, name := "conclusion", entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]

#eval Guard.run spec `WenBridges.General.CoreSpineCenter.ParityContradictionRefutesSatBridge
#print axioms wenFromDao
#print axioms daoFromWen

end ParityContradictionRefutesSatBridge

end WenBridges.General.CoreSpineCenter
