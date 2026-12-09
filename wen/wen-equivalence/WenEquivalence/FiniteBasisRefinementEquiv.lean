import DaoliGrammar.FiniteBasisRefinement
import WenExport.FiniteBasisRefinementExport

set_option autoImplicit false

namespace WenEquivalence.FiniteBasisRefinement

open DaoliKernelExport
open Becoming.Kernel.Modal
open DaoliGrammar.FiniteBasisRefinement

universe u v

-- ============================================================================
-- 0. Pure Init-only Bridges (zero axioms, purely constructive, fbr_-prefixed)
-- ============================================================================

def fbr_dbOfBool : Bool → DBool
  | false => DBool.bfalse
  | true => DBool.btrue

def fbr_boolOfDb : DBool → Bool
  | DBool.bfalse => false
  | DBool.btrue => true

theorem fbr_dbOfBool_boolOfDb (b : DBool) : fbr_dbOfBool (fbr_boolOfDb b) = b := by
  cases b <;> rfl

theorem fbr_boolOfDb_dbOfBool (b : Bool) : fbr_boolOfDb (fbr_dbOfBool b) = b := by
  cases b <;> rfl

def fbr_dnOfNat : Nat → DNat
  | 0 => DNat.zero
  | n + 1 => DNat.succ (fbr_dnOfNat n)

def fbr_natOfDn : DNat → Nat
  | DNat.zero => 0
  | DNat.succ n => fbr_natOfDn n + 1

theorem fbr_natOfDn_dnOfNat : ∀ n : Nat, fbr_natOfDn (fbr_dnOfNat n) = n
  | 0 => rfl
  | n + 1 => congrArg (· + 1) (fbr_natOfDn_dnOfNat n)

theorem fbr_dnOfNat_natOfDn : ∀ n : DNat, fbr_dnOfNat (fbr_natOfDn n) = n
  | DNat.zero => rfl
  | DNat.succ n => congrArg DNat.succ (fbr_dnOfNat_natOfDn n)

def fbr_unitToLean : DaoliKernelExport.Unit → _root_.Unit
  | DaoliKernelExport.Unit.unit => ()

def fbr_unitFromLean : _root_.Unit → DaoliKernelExport.Unit
  | () => DaoliKernelExport.Unit.unit

theorem fbr_deq_iff_eq {A : Type u} (a b : A) : DEq.{u + 1} A a b ↔ a = b :=
  ⟨fun h => @DEq.rec.{0, u + 1} A a (fun c _ => a = c) rfl b h,
   fun h => by subst h; exact DEq.refl⟩

theorem fbr_dand_iff_and (A B : Prop) : DAnd A B ↔ A ∧ B :=
  ⟨fun h => ⟨fstP A B h, sndP A B h⟩, fun ⟨a, b⟩ => DAnd.conj a b⟩

theorem fbr_dor_iff_or (A B : Prop) : DOr A B ↔ A ∨ B :=
  ⟨fun h => DOr.rec (fun a => Or.inl a) (fun b => Or.inr b) h,
   fun h => match h with | Or.inl a => DOr.inl a | Or.inr b => DOr.inr b⟩

theorem fbr_dnot_iff_not (A : Prop) : (A → DFalse) ↔ ¬ A :=
  ⟨fun h a => DFalse.rec (fun _ => False) (h a), fun h a => False.elim (h a)⟩

theorem fbr_dexists_iff_exists {α : Type u} (P : α → Prop) :
    DaoliKernelExport.Exists.{u + 1} α P ↔ ∃ x : α, P x :=
  ⟨fun h => @DaoliKernelExport.Exists.rec.{u + 1} α P (fun _ => ∃ x : α, P x) (fun w hw => ⟨w, hw⟩) h,
   fun ⟨w, hw⟩ => DaoliKernelExport.Exists.mk w hw⟩

theorem fbr_le_iff_nat_le : ∀ {a b : DNat}, DaoliKernelExport.Le a b ↔ fbr_natOfDn a ≤ fbr_natOfDn b := by
  intro a b
  constructor
  · intro h
    induction h with
    | refl => exact Nat.le_refl _
    | step _ _ ih => exact Nat.le_succ_of_le ih
  · intro h
    have hD : ∀ (m n : Nat), m ≤ n → DaoliKernelExport.Le (fbr_dnOfNat m) (fbr_dnOfNat n) := by
      intro m n hmn
      induction hmn with
      | refl => exact DaoliKernelExport.Le.refl
      | step _ ih => exact DaoliKernelExport.Le.step _ ih
    have res := hD (fbr_natOfDn a) (fbr_natOfDn b) h
    rw [fbr_dnOfNat_natOfDn a, fbr_dnOfNat_natOfDn b] at res
    exact res

theorem fbr_lt_iff_nat_lt (a b : DNat) :
    DaoliKernelExport.fbrLt a b ↔ fbr_natOfDn a < fbr_natOfDn b :=
  @fbr_le_iff_nat_le (DNat.succ a) b

def fbr_dProdOfProd {A : Type u} {B : Type v} : A × B → DaoliKernelExport.Prod.{u, v} A B
  | (a, b) => DaoliKernelExport.Prod.mk a b

def fbr_prodOfDProd {A : Type u} {B : Type v} : DaoliKernelExport.Prod.{u, v} A B → A × B
  | DaoliKernelExport.Prod.mk a b => (a, b)

def fbr_dListOfList {A : Type u} : _root_.List A → DaoliKernelExport.List.{u} A
  | [] => DaoliKernelExport.List.nil
  | x :: xs => DaoliKernelExport.List.cons x (fbr_dListOfList xs)

def fbr_listOfDList {A : Type u} : DaoliKernelExport.List.{u} A → _root_.List A
  | DaoliKernelExport.List.nil => []
  | DaoliKernelExport.List.cons x xs => x :: fbr_listOfDList xs

theorem fbr_listOfDList_dListOfList {A : Type u} :
    ∀ xs : _root_.List A, fbr_listOfDList (fbr_dListOfList xs) = xs
  | [] => rfl
  | x :: xs => congrArg (x :: ·) (fbr_listOfDList_dListOfList xs)

theorem fbr_dListOfList_listOfDList {A : Type u} :
    ∀ xs : DaoliKernelExport.List.{u} A, fbr_dListOfList (fbr_listOfDList xs) = xs
  | DaoliKernelExport.List.nil => rfl
  | DaoliKernelExport.List.cons x xs => congrArg (DaoliKernelExport.List.cons x) (fbr_dListOfList_listOfDList xs)

theorem fbr_mem_iff_list_mem {A : Type u} (a : A) :
    ∀ (xs : DaoliKernelExport.List.{u} A), DaoliKernelExport.Mem.{u} A a xs ↔ a ∈ fbr_listOfDList xs
  | DaoliKernelExport.List.nil =>
    ⟨fun h => DFalse.rec (fun _ => a ∈ fbr_listOfDList DaoliKernelExport.List.nil) (DaoliKernelExport.mem_nil_absurd.{u} A a h),
     fun h => nomatch h⟩
  | DaoliKernelExport.List.cons x xs =>
    ⟨fun h =>
      match DaoliKernelExport.mem_cons_cases.{u} A a x xs h with
      | DOr.inl heq => by
        have eq1 := (fbr_deq_iff_eq a x).mp heq
        subst eq1
        exact List.Mem.head _
      | DOr.inr hm => List.Mem.tail _ ((fbr_mem_iff_list_mem a xs).mp hm),
     fun h =>
      match h with
      | .head _ => DaoliKernelExport.Mem.head xs
      | .tail _ hm => DaoliKernelExport.Mem.tail x xs ((fbr_mem_iff_list_mem a xs).mpr hm)⟩

def fbr_basis34ToLean : DaoliKernelExport.Basis34 → DaoliGrammar.FiniteBasisRefinement.Basis34
  | .bBu => .bBu | .bEr => .bEr | .bHuo => .bHuo | .bFan => .bFan
  | .bZhi => .bZhi | .bZhe => .bZhe | .bYi => .bYi | .bTong => .bTong
  | .bFen => .bFen | .bDie => .bDie | .bLiang => .bLiang
  | .bTi => .bTi | .bJi => .bJi | .bGuan => .bGuan | .bShi => .bShi
  | .bChu => .bChu | .bHao => .bHao | .bBuSupply => .bBuSupply | .bHe => .bHe
  | .bHua => .bHua | .bZhan => .bZhan | .bCi => .bCi | .bBi => .bBi
  | .bJin => .bJin | .bJiSelf => .bJiSelf
  | .bDing => .bDing | .bJing => .bJing | .bLue => .bLue | .bQue => .bQue | .bTan => .bTan
  | .bYan => .bYan | .bYuan => .bYuan | .bCheng => .bCheng | .bDu => .bDu

def fbr_basis34FromLean : DaoliGrammar.FiniteBasisRefinement.Basis34 → DaoliKernelExport.Basis34
  | .bBu => .bBu | .bEr => .bEr | .bHuo => .bHuo | .bFan => .bFan
  | .bZhi => .bZhi | .bZhe => .bZhe | .bYi => .bYi | .bTong => .bTong
  | .bFen => .bFen | .bDie => .bDie | .bLiang => .bLiang
  | .bTi => .bTi | .bJi => .bJi | .bGuan => .bGuan | .bShi => .bShi
  | .bChu => .bChu | .bHao => .bHao | .bBuSupply => .bBuSupply | .bHe => .bHe
  | .bHua => .bHua | .bZhan => .bZhan | .bCi => .bCi | .bBi => .bBi
  | .bJin => .bJin | .bJiSelf => .bJiSelf
  | .bDing => .bDing | .bJing => .bJing | .bLue => .bLue | .bQue => .bQue | .bTan => .bTan
  | .bYan => .bYan | .bYuan => .bYuan | .bCheng => .bCheng | .bDu => .bDu

theorem fbr_basis34FromTo (p : DaoliKernelExport.Basis34) : fbr_basis34FromLean (fbr_basis34ToLean p) = p := by
  cases p <;> rfl

theorem fbr_basis34ToFrom (p : DaoliGrammar.FiniteBasisRefinement.Basis34) : fbr_basis34ToLean (fbr_basis34FromLean p) = p := by
  cases p <;> rfl

def fbr_roleToLean : DaoliKernelExport.RoleSlot → CognitiveGrammar.RoleSlot
  | .domain => .domain | .codomain => .result | .agent => .agent
  | .patient => .patient | .instrument => .means | .target => .target
  | .source => .subject | .location => .context | .time => .scale
  | .scope => .rel

def fbr_roleFromLean : CognitiveGrammar.RoleSlot → DaoliKernelExport.RoleSlot
  | .domain => .domain | .result => .codomain | .agent => .agent
  | .patient => .patient | .means => .instrument | .target => .target
  | .subject => .source | .context => .location | .scale => .time
  | .rel => .scope | .body => .scope

theorem fbr_roleFromTo (r : DaoliKernelExport.RoleSlot) : fbr_roleFromLean (fbr_roleToLean r) = r := by
  cases r <;> rfl

def fbr_b0ToLean : DaoliKernelExport.B0Term → DaoliGrammar.FiniteBasisRefinement.B0Term
  | .prim p n => .prim (fbr_basis34ToLean p) (fbr_natOfDn n)
  | .var n => .var (fbr_natOfDn n)
  | .app1 p a => .app1 (fbr_basis34ToLean p) (fbr_b0ToLean a)
  | .app2 p l r => .app2 (fbr_basis34ToLean p) (fbr_b0ToLean l) (fbr_b0ToLean r)
  | .bind p rs d b => .bind (fbr_basis34ToLean p) (fbr_roleToLean rs) (fbr_b0ToLean d) (fbr_b0ToLean b)
  | .gate p n b => .gate (fbr_basis34ToLean p) (fbr_natOfDn n) (fbr_b0ToLean b)

def fbr_b0FromLean : DaoliGrammar.FiniteBasisRefinement.B0Term → DaoliKernelExport.B0Term
  | .prim p n => .prim (fbr_basis34FromLean p) (fbr_dnOfNat n)
  | .var n => .var (fbr_dnOfNat n)
  | .app1 p a => .app1 (fbr_basis34FromLean p) (fbr_b0FromLean a)
  | .app2 p l r => .app2 (fbr_basis34FromLean p) (fbr_b0FromLean l) (fbr_b0FromLean r)
  | .bind p rs d b => .bind (fbr_basis34FromLean p) (fbr_roleFromLean rs) (fbr_b0FromLean d) (fbr_b0FromLean b)
  | .gate p n b => .gate (fbr_basis34FromLean p) (fbr_dnOfNat n) (fbr_b0FromLean b)

theorem fbr_b0FromTo : ∀ t : DaoliKernelExport.B0Term, fbr_b0FromLean (fbr_b0ToLean t) = t
  | .prim p n => by dsimp only [fbr_b0FromLean, fbr_b0ToLean]; rw [fbr_basis34FromTo, fbr_dnOfNat_natOfDn]
  | .var n => by dsimp only [fbr_b0FromLean, fbr_b0ToLean]; rw [fbr_dnOfNat_natOfDn]
  | .app1 p a => by dsimp only [fbr_b0FromLean, fbr_b0ToLean]; rw [fbr_basis34FromTo, fbr_b0FromTo a]
  | .app2 p l r => by dsimp only [fbr_b0FromLean, fbr_b0ToLean]; rw [fbr_basis34FromTo, fbr_b0FromTo l, fbr_b0FromTo r]
  | .bind p rs d b => by dsimp only [fbr_b0FromLean, fbr_b0ToLean]; rw [fbr_basis34FromTo, fbr_roleFromTo, fbr_b0FromTo d, fbr_b0FromTo b]
  | .gate p n b => by dsimp only [fbr_b0FromLean, fbr_b0ToLean]; rw [fbr_basis34FromTo, fbr_dnOfNat_natOfDn, fbr_b0FromTo b]

theorem fbr_inSpan_toFrom : ∀ t : DaoliGrammar.FiniteBasisRefinement.B0Term,
    (fbr_b0ToLean (fbr_b0FromLean t)).inSpan = t.inSpan
  | .prim p _ => by cases p <;> rfl
  | .var _ => rfl
  | .app1 op a => by
    dsimp only [fbr_b0FromLean, fbr_b0ToLean, DaoliGrammar.FiniteBasisRefinement.B0Term.inSpan]
    rw [fbr_basis34ToFrom, fbr_inSpan_toFrom a]
  | .app2 op l r => by
    dsimp only [fbr_b0FromLean, fbr_b0ToLean, DaoliGrammar.FiniteBasisRefinement.B0Term.inSpan]
    rw [fbr_basis34ToFrom, fbr_inSpan_toFrom l, fbr_inSpan_toFrom r]
  | .bind op _ d b => by
    dsimp only [fbr_b0FromLean, fbr_b0ToLean, DaoliGrammar.FiniteBasisRefinement.B0Term.inSpan]
    rw [fbr_basis34ToFrom, fbr_inSpan_toFrom d, fbr_inSpan_toFrom b]
  | .gate op _ b => by
    dsimp only [fbr_b0FromLean, fbr_b0ToLean, DaoliGrammar.FiniteBasisRefinement.B0Term.inSpan]
    rw [fbr_basis34ToFrom, fbr_inSpan_toFrom b]

theorem fbr_isCleanS1S2_toFrom : ∀ t : DaoliGrammar.FiniteBasisRefinement.B0Term,
    (fbr_b0ToLean (fbr_b0FromLean t)).isCleanS1S2 = t.isCleanS1S2
  | .prim p _ => by cases p <;> rfl
  | .var _ => rfl
  | .app1 op a => by
    dsimp only [fbr_b0FromLean, fbr_b0ToLean, DaoliGrammar.FiniteBasisRefinement.B0Term.isCleanS1S2]
    rw [fbr_basis34ToFrom, fbr_isCleanS1S2_toFrom a]
  | .app2 op l r => by
    dsimp only [fbr_b0FromLean, fbr_b0ToLean, DaoliGrammar.FiniteBasisRefinement.B0Term.isCleanS1S2]
    rw [fbr_basis34ToFrom, fbr_isCleanS1S2_toFrom l, fbr_isCleanS1S2_toFrom r]
  | .bind op _ d b => by
    dsimp only [fbr_b0FromLean, fbr_b0ToLean, DaoliGrammar.FiniteBasisRefinement.B0Term.isCleanS1S2]
    rw [fbr_basis34ToFrom, fbr_isCleanS1S2_toFrom d, fbr_isCleanS1S2_toFrom b]
  | .gate op _ b => by
    dsimp only [fbr_b0FromLean, fbr_b0ToLean, DaoliGrammar.FiniteBasisRefinement.B0Term.isCleanS1S2]
    rw [fbr_basis34ToFrom, fbr_isCleanS1S2_toFrom b]

theorem fbr_spanB0_toFrom (t : DaoliGrammar.FiniteBasisRefinement.B0Term) :
    DaoliGrammar.FiniteBasisRefinement.SpanB0 (fbr_b0ToLean (fbr_b0FromLean t)) ↔
    DaoliGrammar.FiniteBasisRefinement.SpanB0 t := by
  dsimp only [DaoliGrammar.FiniteBasisRefinement.SpanB0]
  rw [fbr_inSpan_toFrom t]

theorem fbr_fbrAnd_comm (a b : DBool) :
    fbr_boolOfDb (DaoliKernelExport.fbrAnd a b) = (fbr_boolOfDb a && fbr_boolOfDb b) := by
  cases a <;> cases b <;> rfl

theorem fbr_fbrNot_comm (a : DBool) :
    fbr_boolOfDb (DaoliKernelExport.fbrNot a) = !(fbr_boolOfDb a) := by
  cases a <;> rfl

theorem fbr_isUnaryOp_comm (p : DaoliKernelExport.Basis34) :
    fbr_boolOfDb (DaoliKernelExport.isUnaryOp p) = (fbr_basis34ToLean p).isUnaryOp := by
  cases p <;> rfl

theorem fbr_isBinaryOp_comm (p : DaoliKernelExport.Basis34) :
    fbr_boolOfDb (DaoliKernelExport.isBinaryOp p) = (fbr_basis34ToLean p).isBinaryOp := by
  cases p <;> rfl

theorem fbr_isBindOp_comm (p : DaoliKernelExport.Basis34) :
    fbr_boolOfDb (DaoliKernelExport.isBindOp p) = (fbr_basis34ToLean p).isBindOp := by
  cases p <;> rfl

theorem fbr_isGateOp_comm (p : DaoliKernelExport.Basis34) :
    fbr_boolOfDb (DaoliKernelExport.isGateOp p) = (fbr_basis34ToLean p).isGateOp := by
  cases p <;> rfl

theorem fbr_isCleanPrim_comm (p : DaoliKernelExport.Basis34) :
    fbr_boolOfDb (DaoliKernelExport.isCleanPrim p) = (fbr_basis34ToLean p).isCleanS1S2 := by
  cases p <;> rfl

theorem fbr_basisBeq_comm (p q : DaoliKernelExport.Basis34) :
    fbr_boolOfDb (DaoliKernelExport.basisBeq p q) =
    DaoliGrammar.FiniteBasisRefinement.Basis34.beq (fbr_basis34ToLean p) (fbr_basis34ToLean q) := by
  have h1 : ∀ a : DaoliKernelExport.Basis34,
      fbr_natOfDn (DaoliKernelExport.basisIdx a) = (fbr_basis34ToLean a).idx := by
    intro a; cases a <;> rfl
  have h2 : ∀ x y : DNat, fbr_boolOfDb (DaoliKernelExport.natBeq x y) = Nat.beq (fbr_natOfDn x) (fbr_natOfDn y) := by
    intro x; induction x with
    | zero => intro y; cases y <;> rfl
    | succ x' ih => intro y; cases y with
      | zero => rfl
      | succ y' => exact ih y'
  dsimp only [DaoliKernelExport.basisBeq, DaoliGrammar.FiniteBasisRefinement.Basis34.beq]
  rw [h2, h1, h1]

theorem fbr_b0InSpan_comm : ∀ t : DaoliKernelExport.B0Term,
    fbr_boolOfDb (DaoliKernelExport.b0InSpan t) = (fbr_b0ToLean t).inSpan
  | .prim p _ => by cases p <;> rfl
  | .var _ => rfl
  | .app1 p a => by
    have e1 : DaoliKernelExport.b0InSpan (.app1 p a) =
      DaoliKernelExport.fbrAnd (DaoliKernelExport.isUnaryOp p) (DaoliKernelExport.b0InSpan a) := rfl
    have e2 : (fbr_b0ToLean (.app1 p a)).inSpan =
      ((fbr_basis34ToLean p).isUnaryOp && (fbr_b0ToLean a).inSpan) := rfl
    rw [e1, e2, fbr_fbrAnd_comm, fbr_isUnaryOp_comm, fbr_b0InSpan_comm a]
  | .app2 p l r => by
    have e1 : DaoliKernelExport.b0InSpan (.app2 p l r) =
      DaoliKernelExport.fbrAnd (DaoliKernelExport.isBinaryOp p)
        (DaoliKernelExport.fbrAnd (DaoliKernelExport.b0InSpan l) (DaoliKernelExport.b0InSpan r)) := rfl
    have e2 : (fbr_b0ToLean (.app2 p l r)).inSpan =
      ((fbr_basis34ToLean p).isBinaryOp && (fbr_b0ToLean l).inSpan && (fbr_b0ToLean r).inSpan) := rfl
    rw [e1, e2, fbr_fbrAnd_comm, fbr_fbrAnd_comm, fbr_isBinaryOp_comm,
        fbr_b0InSpan_comm l, fbr_b0InSpan_comm r, Bool.and_assoc]
  | .bind p rs d b => by
    have e1 : DaoliKernelExport.b0InSpan (.bind p rs d b) =
      DaoliKernelExport.fbrAnd (DaoliKernelExport.isBindOp p)
        (DaoliKernelExport.fbrAnd (DaoliKernelExport.b0InSpan d) (DaoliKernelExport.b0InSpan b)) := rfl
    have e2 : (fbr_b0ToLean (.bind p rs d b)).inSpan =
      ((fbr_basis34ToLean p).isBindOp && (fbr_b0ToLean d).inSpan && (fbr_b0ToLean b).inSpan) := rfl
    rw [e1, e2, fbr_fbrAnd_comm, fbr_fbrAnd_comm, fbr_isBindOp_comm,
        fbr_b0InSpan_comm d, fbr_b0InSpan_comm b, Bool.and_assoc]
  | .gate p rs b => by
    have e1 : DaoliKernelExport.b0InSpan (.gate p rs b) =
      DaoliKernelExport.fbrAnd (DaoliKernelExport.isGateOp p) (DaoliKernelExport.b0InSpan b) := rfl
    have e2 : (fbr_b0ToLean (.gate p rs b)).inSpan =
      ((fbr_basis34ToLean p).isGateOp && (fbr_b0ToLean b).inSpan) := rfl
    rw [e1, e2, fbr_fbrAnd_comm, fbr_isGateOp_comm, fbr_b0InSpan_comm b]

theorem fbr_spanB0_iff (t : DaoliKernelExport.B0Term) :
    DaoliKernelExport.SpanB0 t ↔ DaoliGrammar.FiniteBasisRefinement.SpanB0 (fbr_b0ToLean t) := by
  have hc := fbr_b0InSpan_comm t
  cases h : DaoliKernelExport.b0InSpan t with
  | bfalse =>
    have hc' : (fbr_b0ToLean t).inSpan = false := by rw [← hc, h]; rfl
    constructor
    · intro hx
      have he := (fbr_deq_iff_eq _ _).mp hx
      rw [h] at he
      exact DBool.noConfusion he
    · intro hx
      exact Bool.noConfusion (hc'.symm.trans hx)
  | btrue =>
    have hc' : (fbr_b0ToLean t).inSpan = true := by rw [← hc, h]; rfl
    constructor
    · intro _; exact hc'
    · intro _
      change DEq.{1} DBool (DaoliKernelExport.b0InSpan t) DBool.btrue
      rw [h]; exact DEq.refl

theorem fbr_isCleanS1S2_comm : ∀ t : DaoliKernelExport.B0Term,
    fbr_boolOfDb (DaoliKernelExport.b0IsCleanS1S2 t) = (fbr_b0ToLean t).isCleanS1S2
  | .prim p _ => fbr_isCleanPrim_comm p
  | .var _ => rfl
  | .app1 p a => by
    have e1 : DaoliKernelExport.b0IsCleanS1S2 (.app1 p a) =
      DaoliKernelExport.fbrAnd (DaoliKernelExport.isCleanPrim p) (DaoliKernelExport.b0IsCleanS1S2 a) := rfl
    have e2 : (fbr_b0ToLean (.app1 p a)).isCleanS1S2 =
      ((fbr_basis34ToLean p).isCleanS1S2 && (fbr_b0ToLean a).isCleanS1S2) := rfl
    rw [e1, e2, fbr_fbrAnd_comm, fbr_isCleanPrim_comm, fbr_isCleanS1S2_comm a]
  | .app2 p l r => by
    have e1 : DaoliKernelExport.b0IsCleanS1S2 (.app2 p l r) =
      DaoliKernelExport.fbrAnd (DaoliKernelExport.isCleanPrim p)
        (DaoliKernelExport.fbrAnd (DaoliKernelExport.b0IsCleanS1S2 l) (DaoliKernelExport.b0IsCleanS1S2 r)) := rfl
    have e2 : (fbr_b0ToLean (.app2 p l r)).isCleanS1S2 =
      ((fbr_basis34ToLean p).isCleanS1S2 && (fbr_b0ToLean l).isCleanS1S2 && (fbr_b0ToLean r).isCleanS1S2) := rfl
    rw [e1, e2, fbr_fbrAnd_comm, fbr_fbrAnd_comm, fbr_isCleanPrim_comm,
        fbr_isCleanS1S2_comm l, fbr_isCleanS1S2_comm r, Bool.and_assoc]
  | .bind p rs d b => by
    have e1 : DaoliKernelExport.b0IsCleanS1S2 (.bind p rs d b) =
      DaoliKernelExport.fbrAnd (DaoliKernelExport.isCleanPrim p)
        (DaoliKernelExport.fbrAnd (DaoliKernelExport.b0IsCleanS1S2 d) (DaoliKernelExport.b0IsCleanS1S2 b)) := rfl
    have e2 : (fbr_b0ToLean (.bind p rs d b)).isCleanS1S2 =
      ((fbr_basis34ToLean p).isCleanS1S2 && (fbr_b0ToLean d).isCleanS1S2 && (fbr_b0ToLean b).isCleanS1S2) := rfl
    rw [e1, e2, fbr_fbrAnd_comm, fbr_fbrAnd_comm, fbr_isCleanPrim_comm,
        fbr_isCleanS1S2_comm d, fbr_isCleanS1S2_comm b, Bool.and_assoc]
  | .gate p rs b => by
    have e1 : DaoliKernelExport.b0IsCleanS1S2 (.gate p rs b) =
      DaoliKernelExport.fbrAnd (DaoliKernelExport.isCleanPrim p) (DaoliKernelExport.b0IsCleanS1S2 b) := rfl
    have e2 : (fbr_b0ToLean (.gate p rs b)).isCleanS1S2 =
      ((fbr_basis34ToLean p).isCleanS1S2 && (fbr_b0ToLean b).isCleanS1S2) := rfl
    rw [e1, e2, fbr_fbrAnd_comm, fbr_isCleanPrim_comm, fbr_isCleanS1S2_comm b]

theorem fbr_withoutPrim_comm (p : DaoliKernelExport.Basis34) : ∀ t : DaoliKernelExport.B0Term,
    fbr_boolOfDb (DaoliKernelExport.b0WithoutPrim p t) = (fbr_b0ToLean t).withoutPrim (fbr_basis34ToLean p)
  | .prim q n => by
    have e1 : DaoliKernelExport.b0WithoutPrim p (.prim q n) =
      DaoliKernelExport.fbrNot (DaoliKernelExport.basisBeq q p) := rfl
    have e2 : (fbr_b0ToLean (.prim q n)).withoutPrim (fbr_basis34ToLean p) =
      !(DaoliGrammar.FiniteBasisRefinement.Basis34.beq (fbr_basis34ToLean q) (fbr_basis34ToLean p)) := rfl
    rw [e1, e2, fbr_fbrNot_comm, fbr_basisBeq_comm]
  | .var _ => rfl
  | .app1 op a => by
    have e1 : DaoliKernelExport.b0WithoutPrim p (.app1 op a) =
      DaoliKernelExport.fbrAnd (DaoliKernelExport.fbrNot (DaoliKernelExport.basisBeq op p))
        (DaoliKernelExport.b0WithoutPrim p a) := rfl
    have e2 : (fbr_b0ToLean (.app1 op a)).withoutPrim (fbr_basis34ToLean p) =
      (!(DaoliGrammar.FiniteBasisRefinement.Basis34.beq (fbr_basis34ToLean op) (fbr_basis34ToLean p)) &&
        (fbr_b0ToLean a).withoutPrim (fbr_basis34ToLean p)) := rfl
    rw [e1, e2, fbr_fbrAnd_comm, fbr_fbrNot_comm, fbr_basisBeq_comm, fbr_withoutPrim_comm p a]
  | .app2 op l r => by
    have e1 : DaoliKernelExport.b0WithoutPrim p (.app2 op l r) =
      DaoliKernelExport.fbrAnd (DaoliKernelExport.fbrNot (DaoliKernelExport.basisBeq op p))
        (DaoliKernelExport.fbrAnd (DaoliKernelExport.b0WithoutPrim p l) (DaoliKernelExport.b0WithoutPrim p r)) := rfl
    have e2 : (fbr_b0ToLean (.app2 op l r)).withoutPrim (fbr_basis34ToLean p) =
      (!(DaoliGrammar.FiniteBasisRefinement.Basis34.beq (fbr_basis34ToLean op) (fbr_basis34ToLean p)) &&
        (fbr_b0ToLean l).withoutPrim (fbr_basis34ToLean p) &&
        (fbr_b0ToLean r).withoutPrim (fbr_basis34ToLean p)) := rfl
    rw [e1, e2, fbr_fbrAnd_comm, fbr_fbrAnd_comm, fbr_fbrNot_comm, fbr_basisBeq_comm,
        fbr_withoutPrim_comm p l, fbr_withoutPrim_comm p r, Bool.and_assoc]
  | .bind op rs d b => by
    have e1 : DaoliKernelExport.b0WithoutPrim p (.bind op rs d b) =
      DaoliKernelExport.fbrAnd (DaoliKernelExport.fbrNot (DaoliKernelExport.basisBeq op p))
        (DaoliKernelExport.fbrAnd (DaoliKernelExport.b0WithoutPrim p d) (DaoliKernelExport.b0WithoutPrim p b)) := rfl
    have e2 : (fbr_b0ToLean (.bind op rs d b)).withoutPrim (fbr_basis34ToLean p) =
      (!(DaoliGrammar.FiniteBasisRefinement.Basis34.beq (fbr_basis34ToLean op) (fbr_basis34ToLean p)) &&
        (fbr_b0ToLean d).withoutPrim (fbr_basis34ToLean p) &&
        (fbr_b0ToLean b).withoutPrim (fbr_basis34ToLean p)) := rfl
    rw [e1, e2, fbr_fbrAnd_comm, fbr_fbrAnd_comm, fbr_fbrNot_comm, fbr_basisBeq_comm,
        fbr_withoutPrim_comm p d, fbr_withoutPrim_comm p b, Bool.and_assoc]
  | .gate op rs b => by
    have e1 : DaoliKernelExport.b0WithoutPrim p (.gate op rs b) =
      DaoliKernelExport.fbrAnd (DaoliKernelExport.fbrNot (DaoliKernelExport.basisBeq op p))
        (DaoliKernelExport.b0WithoutPrim p b) := rfl
    have e2 : (fbr_b0ToLean (.gate op rs b)).withoutPrim (fbr_basis34ToLean p) =
      (!(DaoliGrammar.FiniteBasisRefinement.Basis34.beq (fbr_basis34ToLean op) (fbr_basis34ToLean p)) &&
        (fbr_b0ToLean b).withoutPrim (fbr_basis34ToLean p)) := rfl
    rw [e1, e2, fbr_fbrAnd_comm, fbr_fbrNot_comm, fbr_basisBeq_comm, fbr_withoutPrim_comm p b]

def fbr_triToLean : DaoliKernelExport.TriState → DaoliGrammar.FiniteBasisRefinement.TriState
  | .preserved => .preserved
  | .safelyOmitted => .safelyOmitted
  | .needsGuidance => .needsGuidance

def fbr_triFromLean : DaoliGrammar.FiniteBasisRefinement.TriState → DaoliKernelExport.TriState
  | .preserved => .preserved
  | .safelyOmitted => .safelyOmitted
  | .needsGuidance => .needsGuidance

theorem fbr_triFromTo (s : DaoliKernelExport.TriState) : fbr_triFromLean (fbr_triToLean s) = s := by
  cases s <;> rfl

theorem fbr_triToFrom (s : DaoliGrammar.FiniteBasisRefinement.TriState) : fbr_triToLean (fbr_triFromLean s) = s := by
  cases s <;> rfl

def fbr_binToLean : DaoliKernelExport.BinaryChoice → DaoliGrammar.FiniteBasisRefinement.BinaryChoice
  | .keep => .keep
  | .drop => .drop

def fbr_binFromLean : DaoliGrammar.FiniteBasisRefinement.BinaryChoice → DaoliKernelExport.BinaryChoice
  | .keep => .keep
  | .drop => .drop

theorem fbr_binFromTo (b : DaoliKernelExport.BinaryChoice) : fbr_binFromLean (fbr_binToLean b) = b := by
  cases b <;> rfl

theorem fbr_binToFrom (b : DaoliGrammar.FiniteBasisRefinement.BinaryChoice) : fbr_binToLean (fbr_binFromLean b) = b := by
  cases b <;> rfl

noncomputable def fbr_collapseToLean (f : DaoliKernelExport.CollapseMap) : DaoliGrammar.FiniteBasisRefinement.CollapseMap :=
  { map := fun s => fbr_binToLean (f.map (fbr_triFromLean s)) }

noncomputable def fbr_collapseFromLean (f : DaoliGrammar.FiniteBasisRefinement.CollapseMap) : DaoliKernelExport.CollapseMap :=
  DaoliKernelExport.CollapseMap.mk (fun s => fbr_binFromLean (f.map (fbr_triToLean s)))

def fbr_zhuaToLean : DaoliKernelExport.ZhuaScene → DaoliGrammar.FiniteBasisRefinement.ZhuaScene
  | .fixedRailReversible => .fixedRailReversible
  | .fixedRailLocked => .fixedRailLocked
  | .liveBirdReversible => .liveBirdReversible
  | .liveBirdIrreversible => .liveBirdIrreversible

def fbr_zhuaFromLean : DaoliGrammar.FiniteBasisRefinement.ZhuaScene → DaoliKernelExport.ZhuaScene
  | .fixedRailReversible => .fixedRailReversible
  | .fixedRailLocked => .fixedRailLocked
  | .liveBirdReversible => .liveBirdReversible
  | .liveBirdIrreversible => .liveBirdIrreversible

theorem fbr_zhuaFromTo (z : DaoliKernelExport.ZhuaScene) : fbr_zhuaFromLean (fbr_zhuaToLean z) = z := by
  cases z <;> rfl

theorem fbr_zhuaToFrom (z : DaoliGrammar.FiniteBasisRefinement.ZhuaScene) : fbr_zhuaToLean (fbr_zhuaFromLean z) = z := by
  cases z <;> rfl

theorem fbr_zhuaStable_iff (z : DaoliKernelExport.ZhuaScene) :
    DaoliKernelExport.zhuaStable z ↔ DaoliGrammar.FiniteBasisRefinement.zhuaStable (fbr_zhuaToLean z) := by
  cases z
  · exact ⟨fun _ => trivial, fun _ => DTrue.intro⟩
  · exact ⟨fun _ => trivial, fun _ => DTrue.intro⟩
  · exact ⟨fun h => DFalse.rec (fun _ => False) h, fun h => False.elim h⟩
  · exact ⟨fun h => DFalse.rec (fun _ => False) h, fun h => False.elim h⟩

theorem fbr_zhuaStable_iff_from (z : DaoliGrammar.FiniteBasisRefinement.ZhuaScene) :
    DaoliGrammar.FiniteBasisRefinement.zhuaStable z ↔ DaoliKernelExport.zhuaStable (fbr_zhuaFromLean z) := by
  cases z
  · exact ⟨fun _ => DTrue.intro, fun _ => trivial⟩
  · exact ⟨fun _ => DTrue.intro, fun _ => trivial⟩
  · exact ⟨fun h => False.elim h, fun h => DFalse.rec (fun _ => False) h⟩
  · exact ⟨fun h => False.elim h, fun h => DFalse.rec (fun _ => False) h⟩

theorem fbr_trackedDimCount_comm : ∀ xs : DaoliKernelExport.List.{0} DaoliKernelExport.TriState,
    fbr_natOfDn (DaoliKernelExport.trackedDimCount xs) =
    DaoliGrammar.FiniteBasisRefinement.trackedDimCount (fbr_listOfDList xs |>.map fbr_triToLean)
  | DaoliKernelExport.List.nil => rfl
  | DaoliKernelExport.List.cons st rest => by
    have ih := fbr_trackedDimCount_comm rest
    cases st
    · change fbr_natOfDn (DaoliKernelExport.trackedDimCount rest) + 1 =
        1 + DaoliGrammar.FiniteBasisRefinement.trackedDimCount (List.map fbr_triToLean (fbr_listOfDList rest))
      rw [ih, Nat.add_comm]
    · change fbr_natOfDn (DaoliKernelExport.trackedDimCount rest) =
        DaoliGrammar.FiniteBasisRefinement.trackedDimCount (List.map fbr_triToLean (fbr_listOfDList rest))
      exact ih
    · change fbr_natOfDn (DaoliKernelExport.trackedDimCount rest) + 1 =
        1 + DaoliGrammar.FiniteBasisRefinement.trackedDimCount (List.map fbr_triToLean (fbr_listOfDList rest))
      rw [ih, Nat.add_comm]

theorem fbr_trackedDimCount_comm_lean : ∀ xs : _root_.List DaoliGrammar.FiniteBasisRefinement.TriState,
    DaoliGrammar.FiniteBasisRefinement.trackedDimCount xs =
    fbr_natOfDn (DaoliKernelExport.trackedDimCount (fbr_dListOfList (xs.map fbr_triFromLean)))
  | [] => rfl
  | st :: rest => by
    have ih := fbr_trackedDimCount_comm_lean rest
    cases st
    · change 1 + DaoliGrammar.FiniteBasisRefinement.trackedDimCount rest =
        fbr_natOfDn (DaoliKernelExport.trackedDimCount (fbr_dListOfList (List.map fbr_triFromLean rest))) + 1
      rw [ih, Nat.add_comm]
    · change DaoliGrammar.FiniteBasisRefinement.trackedDimCount rest =
        fbr_natOfDn (DaoliKernelExport.trackedDimCount (fbr_dListOfList (List.map fbr_triFromLean rest)))
      exact ih
    · change 1 + DaoliGrammar.FiniteBasisRefinement.trackedDimCount rest =
        fbr_natOfDn (DaoliKernelExport.trackedDimCount (fbr_dListOfList (List.map fbr_triFromLean rest))) + 1
      rw [ih, Nat.add_comm]

def fbr_outToLean : DaoliKernelExport.GuidanceOutcome → DaoliGrammar.FiniteBasisRefinement.GuidanceOutcome
  | .resolvePreserved => .resolvePreserved
  | .resolveOmitted => .resolveOmitted
  | .stillUnresolved => .stillUnresolved

def fbr_outFromLean : DaoliGrammar.FiniteBasisRefinement.GuidanceOutcome → DaoliKernelExport.GuidanceOutcome
  | .resolvePreserved => .resolvePreserved
  | .resolveOmitted => .resolveOmitted
  | .stillUnresolved => .stillUnresolved

theorem fbr_outFromTo (o : DaoliKernelExport.GuidanceOutcome) : fbr_outFromLean (fbr_outToLean o) = o := by
  cases o <;> rfl

theorem fbr_outToFrom (o : DaoliGrammar.FiniteBasisRefinement.GuidanceOutcome) : fbr_outToLean (fbr_outFromLean o) = o := by
  cases o <;> rfl

def fbr_verdictToLean : DaoliKernelExport.MonitorVerdict → DaoliGrammar.FiniteBasisRefinement.MonitorVerdict
  | .undecided => .undecided
  | .refuted => .refuted

def fbr_verdictFromLean : DaoliGrammar.FiniteBasisRefinement.MonitorVerdict → DaoliKernelExport.MonitorVerdict
  | .undecided => .undecided
  | .refuted => .refuted

theorem fbr_verdictFromTo (v : DaoliKernelExport.MonitorVerdict) : fbr_verdictFromLean (fbr_verdictToLean v) = v := by
  cases v <;> rfl

theorem fbr_verdictToFrom (v : DaoliGrammar.FiniteBasisRefinement.MonitorVerdict) : fbr_verdictToLean (fbr_verdictFromLean v) = v := by
  cases v <;> rfl

def fbr_routingToLean : DaoliKernelExport.LexRouting → DaoliGrammar.FiniteBasisRefinement.LexRouting
  | .compositional => .compositional
  | .atomicIdiom b => .atomicIdiom (fbr_boolOfDb b)
  | .openLocus => .openLocus

def fbr_routingFromLean : DaoliGrammar.FiniteBasisRefinement.LexRouting → DaoliKernelExport.LexRouting
  | .compositional => .compositional
  | .atomicIdiom b => .atomicIdiom (fbr_dbOfBool b)
  | .openLocus => .openLocus

theorem fbr_routingFromTo (r : DaoliKernelExport.LexRouting) : fbr_routingFromLean (fbr_routingToLean r) = r := by
  cases r with
  | compositional => rfl
  | atomicIdiom b => cases b <;> rfl
  | openLocus => rfl

theorem fbr_routingToFrom (r : DaoliGrammar.FiniteBasisRefinement.LexRouting) : fbr_routingToLean (fbr_routingFromLean r) = r := by
  cases r with
  | compositional => rfl
  | atomicIdiom b => cases b <;> rfl
  | openLocus => rfl

def fbr_tokenToLean : DaoliKernelExport.TokenClass → DaoliGrammar.FiniteBasisRefinement.TokenClass
  | .mappedBasis => .mappedBasis
  | .mappedDerived => .mappedDerived
  | .idiomDrift b => .idiomDrift (fbr_boolOfDb b)
  | .unmappedYet => .unmappedYet

def fbr_tokenFromLean : DaoliGrammar.FiniteBasisRefinement.TokenClass → DaoliKernelExport.TokenClass
  | .mappedBasis => .mappedBasis
  | .mappedDerived => .mappedDerived
  | .idiomDrift b => .idiomDrift (fbr_dbOfBool b)
  | .unmappedYet => .unmappedYet

theorem fbr_tokenFromTo (c : DaoliKernelExport.TokenClass) : fbr_tokenFromLean (fbr_tokenToLean c) = c := by
  cases c with
  | mappedBasis => rfl
  | mappedDerived => rfl
  | idiomDrift b => cases b <;> rfl
  | unmappedYet => rfl

theorem fbr_tokenToFrom (c : DaoliGrammar.FiniteBasisRefinement.TokenClass) : fbr_tokenToLean (fbr_tokenFromLean c) = c := by
  cases c with
  | mappedBasis => rfl
  | mappedDerived => rfl
  | idiomDrift b => cases b <;> rfl
  | unmappedYet => rfl

def fbr_splitToLean : DaoliKernelExport.SplitResult → DaoliGrammar.FiniteBasisRefinement.SplitResult
  | .ok l r => .ok (fbr_b0ToLean l) (fbr_b0ToLean r)
  | .err .eIdiomSplit => .err "E_IDIOM_SPLIT"
  | .err .eOpenLocus => .err "OPEN_LOCUS"

def fbr_splitFromLean : DaoliGrammar.FiniteBasisRefinement.SplitResult → DaoliKernelExport.SplitResult
  | .ok l r => .ok (fbr_b0FromLean l) (fbr_b0FromLean r)
  | .err s => if s == "E_IDIOM_SPLIT" then .err .eIdiomSplit else .err .eOpenLocus

def fbr_certTagToString : DaoliKernelExport.CertTag → String
  | .neverCertifiedByFiniteLogs => "NEVER_CERTIFIED_BY_FINITE_LOGS"
  | .otherTag => "OTHER_TAG"

def fbr_stringToCertTag (s : String) : DaoliKernelExport.CertTag :=
  if s == "NEVER_CERTIFIED_BY_FINITE_LOGS" then .neverCertifiedByFiniteLogs else .otherTag

def fbr_s3ToLean : DaoliKernelExport.S3Stance → DaoliGrammar.FiniteBasisRefinement.S3Stance
  | .shengSheng => .shengSheng
  | .extractive => .extractive
  | .neutral => .neutral

def fbr_s3FromLean : DaoliGrammar.FiniteBasisRefinement.S3Stance → DaoliKernelExport.S3Stance
  | .shengSheng => .shengSheng
  | .extractive => .extractive
  | .neutral => .neutral

theorem fbr_s3FromTo (v : DaoliKernelExport.S3Stance) : fbr_s3FromLean (fbr_s3ToLean v) = v := by
  cases v <;> rfl

theorem fbr_s3ToFrom (v : DaoliGrammar.FiniteBasisRefinement.S3Stance) : fbr_s3ToLean (fbr_s3FromLean v) = v := by
  cases v <;> rfl

noncomputable def fbr_guardToLean {S : Type u} {O : Type v} (g : DaoliKernelExport.ScopeGuard.{u, v} S O) :
    DaoliGrammar.FiniteBasisRefinement.ScopeGuard S O :=
  match g with
  | .mk cond baseObs st bc =>
    { cond := cond
      baseObs := baseObs
      state := fbr_triToLean st
      baseConst := fun h => by
        have hs : st = DaoliKernelExport.TriState.safelyOmitted := by
          cases st with
          | preserved => exact nomatch h
          | safelyOmitted => rfl
          | needsGuidance => exact nomatch h
        intro x y hObs
        let hp := (fbr_dand_iff_and _ _).mp
          (bc ((fbr_deq_iff_eq st DaoliKernelExport.TriState.safelyOmitted).mpr hs) x y ((fbr_deq_iff_eq _ _).mpr hObs))
        exact ⟨hp.1, hp.2⟩ }

noncomputable def fbr_guardFromLean {S : Type u} {O : Type v} (g : DaoliGrammar.FiniteBasisRefinement.ScopeGuard S O) :
    DaoliKernelExport.ScopeGuard.{u, v} S O :=
  DaoliKernelExport.ScopeGuard.mk g.cond g.baseObs (fbr_triFromLean g.state) fun h => by
    have hs : g.state = .safelyOmitted := by
      have h1 := congrArg fbr_triToLean ((fbr_deq_iff_eq _ _).mp h)
      cases hg : g.state with
      | preserved => rw [hg] at h1; exact nomatch h1
      | safelyOmitted => rfl
      | needsGuidance => rw [hg] at h1; exact nomatch h1
    intro x y hObs
    have hiff := g.baseConst hs x y ((fbr_deq_iff_eq _ _).mp hObs)
    exact (fbr_dand_iff_and _ _).mpr ⟨hiff.mp, hiff.mpr⟩

theorem fbr_guardCond_fromLean {S : Type u} {O : Type v}
    (g : DaoliGrammar.FiniteBasisRefinement.ScopeGuard S O) :
    DaoliKernelExport.guardCond.{u, v} S O (fbr_guardFromLean g) = g.cond := rfl

theorem fbr_guardCond_toLean {S : Type u} {O : Type v}
    (g : DaoliKernelExport.ScopeGuard.{u, v} S O) :
    (fbr_guardToLean g).cond = DaoliKernelExport.guardCond.{u, v} S O g := by
  cases g; rfl

noncomputable def fbr_targetToLeanAny {S : Type u} {O : Type v} {O2 : Type v}
    (g : DaoliKernelExport.ScopeGuard.{u, v} S O)
    (t : DaoliKernelExport.ShiftTarget.{u, v} S O2 (DaoliKernelExport.guardCond.{u, v} S O g)) :
    @DaoliGrammar.FiniteBasisRefinement.ShiftTarget S O2 (fbr_guardToLean g).cond :=
  match t with
  | .mk o inv =>
    { obs' := o
      invariance? :=
        match inv with
        | .none => .none
        | .some (.up f) =>
          .some (PLift.up (fun x y hObs =>
            let h := (fbr_dand_iff_and _ _).mp (f x y ((fbr_deq_iff_eq _ _).mpr hObs))
            by cases g; exact ⟨h.1, h.2⟩)) }

noncomputable def fbr_targetFromLean {S : Type u} {O2 : Type v} {cond : S → Prop}
    (t : @DaoliGrammar.FiniteBasisRefinement.ShiftTarget S O2 cond) :
    DaoliKernelExport.ShiftTarget.{u, v} S O2 cond :=
  DaoliKernelExport.ShiftTarget.mk t.obs'
    (match t.invariance? with
     | .none => .none
     | .some w =>
       .some (DaoliKernelExport.PLift.up (fun x y hObs =>
         let hiff := w.down x y ((fbr_deq_iff_eq _ _).mp hObs)
         (fbr_dand_iff_and _ _).mpr ⟨hiff.mp, hiff.mpr⟩)))

theorem fbr_revalidate_toLean {S : Type u} {O O2 : Type v}
    (g : DaoliKernelExport.ScopeGuard.{u, v} S O)
    (t : DaoliKernelExport.ShiftTarget.{u, v} S O2 (DaoliKernelExport.guardCond.{u, v} S O g)) :
    fbr_triToLean (DaoliKernelExport.revalidateOnShift.{u, v} S O O2 g t) =
    DaoliGrammar.FiniteBasisRefinement.revalidateOnShift (fbr_guardToLean g) (fbr_targetToLeanAny g t) := by
  cases g with
  | mk cond baseObs st bc =>
    cases t with
    | mk o inv =>
      cases st <;> cases inv <;> rfl

theorem fbr_revalidate_fromLean {S : Type u} {O O2 : Type v}
    (g : DaoliGrammar.FiniteBasisRefinement.ScopeGuard S O) (t : @DaoliGrammar.FiniteBasisRefinement.ShiftTarget S O2 g.cond) :
    fbr_triFromLean (DaoliGrammar.FiniteBasisRefinement.revalidateOnShift g t) =
    DaoliKernelExport.revalidateOnShift.{u, v} S O O2 (fbr_guardFromLean g) (fbr_targetFromLean t) := by
  cases g with
  | mk cond baseObs st bc =>
    cases t with
    | mk o inv =>
      cases st <;> cases inv <;> rfl

theorem fbr_applyProbe_comm (st : DaoliKernelExport.TriState) (out : DaoliKernelExport.GuidanceOutcome) :
    fbr_triToLean (DaoliKernelExport.applyProbe st out) =
    DaoliGrammar.FiniteBasisRefinement.applyProbe (fbr_triToLean st) (fbr_outToLean out) := by
  cases st <;> cases out <;> rfl

theorem fbr_applyProbe_comm_lean (st : DaoliGrammar.FiniteBasisRefinement.TriState) (out : DaoliGrammar.FiniteBasisRefinement.GuidanceOutcome) :
    fbr_triFromLean (DaoliGrammar.FiniteBasisRefinement.applyProbe st out) =
    DaoliKernelExport.applyProbe (fbr_triFromLean st) (fbr_outFromLean out) := by
  cases st <;> cases out <;> rfl

theorem fbr_natBle_natLe : ∀ (a b : Nat),
    fbr_boolOfDb (DaoliKernelExport.natBle (fbr_dnOfNat a) (fbr_dnOfNat b)) = CognitiveGrammar.natLe a b
  | 0, _ => rfl
  | _ + 1, 0 => rfl
  | a + 1, b + 1 => fbr_natBle_natLe a b

-- ============================================================================
-- 1. BasisSpanningAndBoundary + SituationRefinementLattice (Theorems 1–13)
-- ============================================================================

-- 1. spanB0_prim
def spanB0_prim_wen_stmt : Prop :=
  ∀ (p : DaoliKernelExport.Basis34) (tag : DNat), DaoliKernelExport.SpanB0 (.prim p tag)

def spanB0_prim_becoming_stmt : Prop :=
  ∀ (p : DaoliGrammar.FiniteBasisRefinement.Basis34) (tag : Nat),
    DaoliGrammar.FiniteBasisRefinement.SpanB0 (.prim p tag)

theorem spanB0_prim_wen_witness : spanB0_prim_wen_stmt :=
  DaoliKernelExport.spanB0_prim

theorem spanB0_prim_becoming_witness : spanB0_prim_becoming_stmt :=
  DaoliGrammar.FiniteBasisRefinement.spanB0_prim

theorem spanB0_prim_equiv : spanB0_prim_wen_stmt ↔ spanB0_prim_becoming_stmt := by
  constructor
  · intro h p tag
    have raw := h (fbr_basis34FromLean p) (fbr_dnOfNat tag)
    have hSpan := (fbr_spanB0_iff (.prim (fbr_basis34FromLean p) (fbr_dnOfNat tag))).mp raw
    dsimp only [fbr_b0ToLean] at hSpan
    rw [fbr_basis34ToFrom, fbr_natOfDn_dnOfNat] at hSpan
    exact hSpan
  · intro h p tag
    have raw := h (fbr_basis34ToLean p) (fbr_natOfDn tag)
    have hEq : fbr_b0ToLean (.prim p tag) = .prim (fbr_basis34ToLean p) (fbr_natOfDn tag) := rfl
    rw [← hEq] at raw
    exact (fbr_spanB0_iff _).mpr raw

-- 2. spanB0_rejects_ill_typed_arity
def spanB0_rejects_ill_typed_arity_wen_stmt : Prop :=
  DaoliKernelExport.SpanB0 (.app2 .bBu (.var .zero) (.var (.succ .zero))) → DFalse

def spanB0_rejects_ill_typed_arity_becoming_stmt : Prop :=
  ¬ DaoliGrammar.FiniteBasisRefinement.SpanB0 (.app2 .bBu (.var 0) (.var 1))

theorem spanB0_rejects_ill_typed_arity_wen_witness : spanB0_rejects_ill_typed_arity_wen_stmt :=
  DaoliKernelExport.spanB0_rejects_ill_typed_arity

theorem spanB0_rejects_ill_typed_arity_becoming_witness : spanB0_rejects_ill_typed_arity_becoming_stmt :=
  DaoliGrammar.FiniteBasisRefinement.spanB0_rejects_ill_typed_arity

theorem spanB0_rejects_ill_typed_arity_equiv :
    spanB0_rejects_ill_typed_arity_wen_stmt ↔ spanB0_rejects_ill_typed_arity_becoming_stmt := by
  constructor
  · intro h hs
    exact (fbr_dnot_iff_not _).mp h ((fbr_spanB0_iff _).mpr hs)
  · intro h hs
    exact (fbr_dnot_iff_not _).mpr h ((fbr_spanB0_iff _).mp hs)

-- 3. b0_cleanS1S2_excludes_yuan_and_du
def b0_cleanS1S2_excludes_yuan_and_du_wen_stmt : Prop :=
  DAnd (DEq.{1} DBool (DaoliKernelExport.b0IsCleanS1S2 (.prim .bTi .zero)) .btrue)
    (DAnd (DEq.{1} DBool (DaoliKernelExport.b0IsCleanS1S2 (.prim .bYuan .zero)) .bfalse)
          (DEq.{1} DBool (DaoliKernelExport.b0IsCleanS1S2 (.prim .bDu .zero)) .bfalse))

def b0_cleanS1S2_excludes_yuan_and_du_becoming_stmt : Prop :=
  DaoliGrammar.FiniteBasisRefinement.B0Term.isCleanS1S2 (.prim .bTi 0) = true ∧
  DaoliGrammar.FiniteBasisRefinement.B0Term.isCleanS1S2 (.prim .bYuan 0) = false ∧
  DaoliGrammar.FiniteBasisRefinement.B0Term.isCleanS1S2 (.prim .bDu 0) = false

theorem b0_cleanS1S2_excludes_yuan_and_du_wen_witness : b0_cleanS1S2_excludes_yuan_and_du_wen_stmt :=
  DaoliKernelExport.b0_cleanS1S2_excludes_yuan_and_du

theorem b0_cleanS1S2_excludes_yuan_and_du_becoming_witness : b0_cleanS1S2_excludes_yuan_and_du_becoming_stmt :=
  DaoliGrammar.FiniteBasisRefinement.b0_cleanS1S2_excludes_yuan_and_du

theorem b0_cleanS1S2_excludes_yuan_and_du_equiv :
    b0_cleanS1S2_excludes_yuan_and_du_wen_stmt ↔ b0_cleanS1S2_excludes_yuan_and_du_becoming_stmt := by
  constructor
  · intro h
    have ⟨h1, hRest⟩ := (fbr_dand_iff_and _ _).mp h
    have ⟨h2, h3⟩ := (fbr_dand_iff_and _ _).mp hRest
    refine ⟨?_, ?_, ?_⟩
    · have e := congrArg fbr_boolOfDb ((fbr_deq_iff_eq _ _).mp h1)
      rw [fbr_isCleanS1S2_comm] at e; exact e
    · have e := congrArg fbr_boolOfDb ((fbr_deq_iff_eq _ _).mp h2)
      rw [fbr_isCleanS1S2_comm] at e; exact e
    · have e := congrArg fbr_boolOfDb ((fbr_deq_iff_eq _ _).mp h3)
      rw [fbr_isCleanS1S2_comm] at e; exact e
  · intro ⟨h1, h2, h3⟩
    refine (fbr_dand_iff_and _ _).mpr ⟨?_, (fbr_dand_iff_and _ _).mpr ⟨?_, ?_⟩⟩
    · change (fbr_b0ToLean (.prim .bTi .zero)).isCleanS1S2 = true at h1
      rw [← fbr_isCleanS1S2_comm (.prim .bTi .zero)] at h1
      exact (fbr_deq_iff_eq _ _).mpr (by have e := congrArg fbr_dbOfBool h1; rw [fbr_dbOfBool_boolOfDb] at e; exact e)
    · change (fbr_b0ToLean (.prim .bYuan .zero)).isCleanS1S2 = false at h2
      rw [← fbr_isCleanS1S2_comm (.prim .bYuan .zero)] at h2
      exact (fbr_deq_iff_eq _ _).mpr (by have e := congrArg fbr_dbOfBool h2; rw [fbr_dbOfBool_boolOfDb] at e; exact e)
    · change (fbr_b0ToLean (.prim .bDu .zero)).isCleanS1S2 = false at h3
      rw [← fbr_isCleanS1S2_comm (.prim .bDu .zero)] at h3
      exact (fbr_deq_iff_eq _ _).mpr (by have e := congrArg fbr_dbOfBool h3; rw [fbr_dbOfBool_boolOfDb] at e; exact e)

-- 4. refine_narrower_left
def refine_narrower_left_wen_stmt : Prop :=
  ∀ (α : Type u) (S₁ S₂ : DaoliKernelExport.SitSet.{u} α),
    DaoliKernelExport.Narrower.{u} α (DaoliKernelExport.sitRefine.{u} α S₁ S₂) S₁

def refine_narrower_left_becoming_stmt : Prop :=
  ∀ (α : Type u) (S₁ S₂ : DaoliGrammar.FiniteBasisRefinement.SitSet.{u} α),
    DaoliGrammar.FiniteBasisRefinement.Narrower (DaoliGrammar.FiniteBasisRefinement.sitRefine S₁ S₂) S₁

theorem refine_narrower_left_wen_witness : refine_narrower_left_wen_stmt.{u} :=
  @DaoliKernelExport.refine_narrower_left.{u}

theorem refine_narrower_left_becoming_witness : refine_narrower_left_becoming_stmt.{u} :=
  fun _ S₁ S₂ => DaoliGrammar.FiniteBasisRefinement.refine_narrower_left S₁ S₂

theorem refine_narrower_left_equiv : refine_narrower_left_wen_stmt.{u} ↔ refine_narrower_left_becoming_stmt.{u} := by
  constructor
  · intro h α S₁ S₂ x hx
    exact h α S₁ S₂ x ((fbr_dand_iff_and _ _).mpr hx)
  · intro h α S₁ S₂ x hx
    exact h α S₁ S₂ x ((fbr_dand_iff_and _ _).mp hx)

-- 5. refine_narrower_right
def refine_narrower_right_wen_stmt : Prop :=
  ∀ (α : Type u) (S₁ S₂ : DaoliKernelExport.SitSet.{u} α),
    DaoliKernelExport.Narrower.{u} α (DaoliKernelExport.sitRefine.{u} α S₁ S₂) S₂

def refine_narrower_right_becoming_stmt : Prop :=
  ∀ (α : Type u) (S₁ S₂ : DaoliGrammar.FiniteBasisRefinement.SitSet.{u} α),
    DaoliGrammar.FiniteBasisRefinement.Narrower (DaoliGrammar.FiniteBasisRefinement.sitRefine S₁ S₂) S₂

theorem refine_narrower_right_wen_witness : refine_narrower_right_wen_stmt.{u} :=
  @DaoliKernelExport.refine_narrower_right.{u}

theorem refine_narrower_right_becoming_witness : refine_narrower_right_becoming_stmt.{u} :=
  fun _ S₁ S₂ => DaoliGrammar.FiniteBasisRefinement.refine_narrower_right S₁ S₂

theorem refine_narrower_right_equiv : refine_narrower_right_wen_stmt.{u} ↔ refine_narrower_right_becoming_stmt.{u} := by
  constructor
  · intro h α S₁ S₂ x hx
    exact h α S₁ S₂ x ((fbr_dand_iff_and _ _).mpr hx)
  · intro h α S₁ S₂ x hx
    exact h α S₁ S₂ x ((fbr_dand_iff_and _ _).mp hx)

-- 6. refine_greatest_lower_bound
def refine_greatest_lower_bound_wen_stmt : Prop :=
  ∀ (α : Type u) (T S₁ S₂ : DaoliKernelExport.SitSet.{u} α),
    DaoliKernelExport.Narrower.{u} α T S₁ →
    DaoliKernelExport.Narrower.{u} α T S₂ →
    DaoliKernelExport.Narrower.{u} α T (DaoliKernelExport.sitRefine.{u} α S₁ S₂)

def refine_greatest_lower_bound_becoming_stmt : Prop :=
  ∀ (α : Type u) (T S₁ S₂ : DaoliGrammar.FiniteBasisRefinement.SitSet.{u} α),
    DaoliGrammar.FiniteBasisRefinement.Narrower T S₁ →
    DaoliGrammar.FiniteBasisRefinement.Narrower T S₂ →
    DaoliGrammar.FiniteBasisRefinement.Narrower T (DaoliGrammar.FiniteBasisRefinement.sitRefine S₁ S₂)

theorem refine_greatest_lower_bound_wen_witness : refine_greatest_lower_bound_wen_stmt.{u} :=
  @DaoliKernelExport.refine_greatest_lower_bound.{u}

theorem refine_greatest_lower_bound_becoming_witness : refine_greatest_lower_bound_becoming_stmt.{u} :=
  fun _ T S₁ S₂ h₁ h₂ => DaoliGrammar.FiniteBasisRefinement.refine_greatest_lower_bound T S₁ S₂ h₁ h₂

theorem refine_greatest_lower_bound_equiv :
    refine_greatest_lower_bound_wen_stmt.{u} ↔ refine_greatest_lower_bound_becoming_stmt.{u} := by
  constructor
  · intro h α T S₁ S₂ h₁ h₂ x hx
    exact (fbr_dand_iff_and _ _).mp (h α T S₁ S₂ h₁ h₂ x hx)
  · intro h α T S₁ S₂ h₁ h₂ x hx
    exact (fbr_dand_iff_and _ _).mpr (h α T S₁ S₂ h₁ h₂ x hx)

-- 7. refine_comm_iff
def refine_comm_iff_wen_stmt : Prop :=
  ∀ (α : Type u) (S₁ S₂ : DaoliKernelExport.SitSet.{u} α) (x : α),
    DAnd (DaoliKernelExport.sitRefine.{u} α S₁ S₂ x → DaoliKernelExport.sitRefine.{u} α S₂ S₁ x)
         (DaoliKernelExport.sitRefine.{u} α S₂ S₁ x → DaoliKernelExport.sitRefine.{u} α S₁ S₂ x)

def refine_comm_iff_becoming_stmt : Prop :=
  ∀ (α : Type u) (S₁ S₂ : DaoliGrammar.FiniteBasisRefinement.SitSet.{u} α) (x : α),
    DaoliGrammar.FiniteBasisRefinement.sitRefine S₁ S₂ x ↔
    DaoliGrammar.FiniteBasisRefinement.sitRefine S₂ S₁ x

theorem refine_comm_iff_wen_witness : refine_comm_iff_wen_stmt.{u} :=
  @DaoliKernelExport.refine_comm_iff.{u}

theorem refine_comm_iff_becoming_witness : refine_comm_iff_becoming_stmt.{u} :=
  fun _ S₁ S₂ x => DaoliGrammar.FiniteBasisRefinement.refine_comm_iff S₁ S₂ x

theorem refine_comm_iff_equiv : refine_comm_iff_wen_stmt.{u} ↔ refine_comm_iff_becoming_stmt.{u} := by
  constructor
  · intro h α S₁ S₂ x
    have ⟨f, b⟩ := (fbr_dand_iff_and _ _).mp (h α S₁ S₂ x)
    exact ⟨fun hx => (fbr_dand_iff_and _ _).mp (f ((fbr_dand_iff_and _ _).mpr hx)),
           fun hx => (fbr_dand_iff_and _ _).mp (b ((fbr_dand_iff_and _ _).mpr hx))⟩
  · intro h α S₁ S₂ x
    have ⟨f, b⟩ := h α S₁ S₂ x
    exact (fbr_dand_iff_and _ _).mpr
      ⟨fun hx => (fbr_dand_iff_and _ _).mpr (f ((fbr_dand_iff_and _ _).mp hx)),
       fun hx => (fbr_dand_iff_and _ _).mpr (b ((fbr_dand_iff_and _ _).mp hx))⟩

-- 8. refine_assoc_iff
def refine_assoc_iff_wen_stmt : Prop :=
  ∀ (α : Type u) (S₁ S₂ S₃ : DaoliKernelExport.SitSet.{u} α) (x : α),
    DAnd (DaoliKernelExport.sitRefine.{u} α (DaoliKernelExport.sitRefine.{u} α S₁ S₂) S₃ x →
          DaoliKernelExport.sitRefine.{u} α S₁ (DaoliKernelExport.sitRefine.{u} α S₂ S₃) x)
         (DaoliKernelExport.sitRefine.{u} α S₁ (DaoliKernelExport.sitRefine.{u} α S₂ S₃) x →
          DaoliKernelExport.sitRefine.{u} α (DaoliKernelExport.sitRefine.{u} α S₁ S₂) S₃ x)

def refine_assoc_iff_becoming_stmt : Prop :=
  ∀ (α : Type u) (S₁ S₂ S₃ : DaoliGrammar.FiniteBasisRefinement.SitSet.{u} α) (x : α),
    DaoliGrammar.FiniteBasisRefinement.sitRefine (DaoliGrammar.FiniteBasisRefinement.sitRefine S₁ S₂) S₃ x ↔
    DaoliGrammar.FiniteBasisRefinement.sitRefine S₁ (DaoliGrammar.FiniteBasisRefinement.sitRefine S₂ S₃) x

theorem refine_assoc_iff_wen_witness : refine_assoc_iff_wen_stmt.{u} :=
  @DaoliKernelExport.refine_assoc_iff.{u}

theorem refine_assoc_iff_becoming_witness : refine_assoc_iff_becoming_stmt.{u} :=
  fun _ S₁ S₂ S₃ x => DaoliGrammar.FiniteBasisRefinement.refine_assoc_iff S₁ S₂ S₃ x

theorem refine_assoc_iff_equiv : refine_assoc_iff_wen_stmt.{u} ↔ refine_assoc_iff_becoming_stmt.{u} := by
  constructor
  · intro h α S₁ S₂ S₃ x
    have ⟨f, b⟩ := (fbr_dand_iff_and _ _).mp (h α S₁ S₂ S₃ x)
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · have r1 := (fbr_dand_iff_and _ _).mp (f ((fbr_dand_iff_and _ _).mpr ⟨(fbr_dand_iff_and _ _).mpr hx.1, hx.2⟩))
      exact ⟨r1.1, (fbr_dand_iff_and _ _).mp r1.2⟩
    · have r1 := (fbr_dand_iff_and _ _).mp (b ((fbr_dand_iff_and _ _).mpr ⟨hx.1, (fbr_dand_iff_and _ _).mpr hx.2⟩))
      exact ⟨(fbr_dand_iff_and _ _).mp r1.1, r1.2⟩
  · intro h α S₁ S₂ S₃ x
    have ⟨f, b⟩ := h α S₁ S₂ S₃ x
    refine (fbr_dand_iff_and _ _).mpr ⟨fun hx => ?_, fun hx => ?_⟩
    · have hx1 := (fbr_dand_iff_and _ _).mp hx
      have r1 := f ⟨(fbr_dand_iff_and _ _).mp hx1.1, hx1.2⟩
      exact (fbr_dand_iff_and _ _).mpr ⟨r1.1, (fbr_dand_iff_and _ _).mpr r1.2⟩
    · have hx1 := (fbr_dand_iff_and _ _).mp hx
      have r1 := b ⟨hx1.1, (fbr_dand_iff_and _ _).mp hx1.2⟩
      exact (fbr_dand_iff_and _ _).mpr ⟨(fbr_dand_iff_and _ _).mpr r1.1, r1.2⟩

-- 9. refine_idem_iff
def refine_idem_iff_wen_stmt : Prop :=
  ∀ (α : Type u) (S : DaoliKernelExport.SitSet.{u} α) (x : α),
    DAnd (DaoliKernelExport.sitRefine.{u} α S S x → S x)
         (S x → DaoliKernelExport.sitRefine.{u} α S S x)

def refine_idem_iff_becoming_stmt : Prop :=
  ∀ (α : Type u) (S : DaoliGrammar.FiniteBasisRefinement.SitSet.{u} α) (x : α),
    DaoliGrammar.FiniteBasisRefinement.sitRefine S S x ↔ S x

theorem refine_idem_iff_wen_witness : refine_idem_iff_wen_stmt.{u} :=
  @DaoliKernelExport.refine_idem_iff.{u}

theorem refine_idem_iff_becoming_witness : refine_idem_iff_becoming_stmt.{u} :=
  fun _ S x => DaoliGrammar.FiniteBasisRefinement.refine_idem_iff S x

theorem refine_idem_iff_equiv : refine_idem_iff_wen_stmt.{u} ↔ refine_idem_iff_becoming_stmt.{u} := by
  constructor
  · intro h α S x
    have ⟨f, b⟩ := (fbr_dand_iff_and _ _).mp (h α S x)
    exact ⟨fun hx => f ((fbr_dand_iff_and _ _).mpr hx),
           fun hx => (fbr_dand_iff_and _ _).mp (b hx)⟩
  · intro h α S x
    have ⟨f, b⟩ := h α S x
    exact (fbr_dand_iff_and _ _).mpr
      ⟨fun hx => f ((fbr_dand_iff_and _ _).mp hx),
       fun hx => (fbr_dand_iff_and _ _).mpr (b hx)⟩

-- 10. refine_preserves_shared_contextEq
def refine_preserves_shared_contextEq_wen_stmt : Prop :=
  ∀ (α : Type u) (O : Type v) (obs : α → O)
    (S₁ S₂ : DaoliKernelExport.SitSet.{u} α),
    (∀ x y, DEq.{(v + 1)} O (obs x) (obs y) → DAnd (S₁ x → S₁ y) (S₁ y → S₁ x)) →
    (∀ x y, DEq.{(v + 1)} O (obs x) (obs y) → DAnd (S₂ x → S₂ y) (S₂ y → S₂ x)) →
    DAnd (∀ x y, DEq.{(v + 1)} O (obs x) (obs y) →
            DAnd (DaoliKernelExport.sitRefine.{u} α S₁ S₂ x → DaoliKernelExport.sitRefine.{u} α S₁ S₂ y)
                 (DaoliKernelExport.sitRefine.{u} α S₁ S₂ y → DaoliKernelExport.sitRefine.{u} α S₁ S₂ x))
         (DaoliKernelExport.ExactSummary.{0, u, v} DaoliKernelExport.Unit α O (fun (_ : DaoliKernelExport.Unit) => DaoliKernelExport.sitRefine.{u} α S₁ S₂) obs)

def refine_preserves_shared_contextEq_becoming_stmt : Prop :=
  ∀ (α : Type u) (O : Type v) (obs : α → O)
    (S₁ S₂ : DaoliGrammar.FiniteBasisRefinement.SitSet.{u} α),
    (∀ x y, obs x = obs y → (S₁ x ↔ S₁ y)) →
    (∀ x y, obs x = obs y → (S₂ x ↔ S₂ y)) →
    (∀ x y, obs x = obs y →
      (DaoliGrammar.FiniteBasisRefinement.sitRefine S₁ S₂ x ↔
       DaoliGrammar.FiniteBasisRefinement.sitRefine S₁ S₂ y)) ∧
    Becoming.Kernel.Modal.ExactSummary (fun (_ : _root_.Unit) => DaoliGrammar.FiniteBasisRefinement.sitRefine S₁ S₂) obs

theorem refine_preserves_shared_contextEq_wen_witness :
    refine_preserves_shared_contextEq_wen_stmt.{u, v} :=
  @DaoliKernelExport.refine_preserves_shared_contextEq.{u, v}

theorem refine_preserves_shared_contextEq_becoming_witness :
    refine_preserves_shared_contextEq_becoming_stmt.{u, v} :=
  fun _ _ obs S₁ S₂ h₁ h₂ =>
    DaoliGrammar.FiniteBasisRefinement.refine_preserves_shared_contextEq obs S₁ S₂ h₁ h₂

theorem refine_preserves_shared_contextEq_equiv :
    refine_preserves_shared_contextEq_wen_stmt.{u, v} ↔
    refine_preserves_shared_contextEq_becoming_stmt.{u, v} := by
  constructor
  · intro h α O obs S₁ S₂ h₁ h₂
    have raw := (fbr_dand_iff_and _ _).mp (h α O obs S₁ S₂
      (fun x y hObs => let hxy := h₁ x y ((fbr_deq_iff_eq _ _).mp hObs); (fbr_dand_iff_and _ _).mpr ⟨hxy.mp, hxy.mpr⟩)
      (fun x y hObs => let hxy := h₂ x y ((fbr_deq_iff_eq _ _).mp hObs); (fbr_dand_iff_and _ _).mpr ⟨hxy.mp, hxy.mpr⟩))
    refine ⟨fun x y hObs => ?_, ?_⟩
    · have ⟨f, b⟩ := (fbr_dand_iff_and _ _).mp (raw.1 x y ((fbr_deq_iff_eq _ _).mpr hObs))
      exact ⟨fun hx => (fbr_dand_iff_and _ _).mp (f ((fbr_dand_iff_and _ _).mpr hx)),
             fun hy => (fbr_dand_iff_and _ _).mp (b ((fbr_dand_iff_and _ _).mpr hy))⟩
    · have ⟨g, hg⟩ := (fbr_dexists_iff_exists _).mp raw.2
      refine ⟨fun _ o => g .unit o, fun () x => ?_⟩
      have hp := (fbr_dand_iff_and _ _).mp (hg .unit x)
      exact ⟨fun hx => (fbr_dand_iff_and _ _).mp (hp.1 hx),
             fun hx => hp.2 ((fbr_dand_iff_and _ _).mpr hx)⟩
  · intro h α O obs S₁ S₂ h₁ h₂
    have raw := h α O obs S₁ S₂
      (fun x y hObs => let ⟨a, b⟩ := (fbr_dand_iff_and _ _).mp (h₁ x y ((fbr_deq_iff_eq _ _).mpr hObs)); ⟨a, b⟩)
      (fun x y hObs => let ⟨a, b⟩ := (fbr_dand_iff_and _ _).mp (h₂ x y ((fbr_deq_iff_eq _ _).mpr hObs)); ⟨a, b⟩)
    refine (fbr_dand_iff_and _ _).mpr ⟨fun x y hObs => ?_, ?_⟩
    · have ⟨a, b⟩ := raw.1 x y ((fbr_deq_iff_eq _ _).mp hObs)
      exact (fbr_dand_iff_and _ _).mpr
        ⟨fun hx => (fbr_dand_iff_and _ _).mpr (a ((fbr_dand_iff_and _ _).mp hx)),
         fun hy => (fbr_dand_iff_and _ _).mpr (b ((fbr_dand_iff_and _ _).mp hy))⟩
    · have ⟨g, hg⟩ := raw.2
      exact (fbr_dexists_iff_exists _).mpr ⟨fun _ o => g () o, fun _ x =>
        let hiff := hg () x
        (fbr_dand_iff_and _ _).mpr
          ⟨fun hx => (fbr_dand_iff_and _ _).mpr (hiff.mp hx),
           fun hx => hiff.mpr ((fbr_dand_iff_and _ _).mp hx)⟩⟩

-- 11. no_emergent_split_under_shared_scope
def no_emergent_split_under_shared_scope_wen_stmt : Prop :=
  ∀ (α : Type u) (O : Type v) (obs : α → O)
    (S₁ S₂ : DaoliKernelExport.SitSet.{u} α),
    (∀ x y, DEq.{(v + 1)} O (obs x) (obs y) → DAnd (S₁ x → S₁ y) (S₁ y → S₁ x)) →
    (∀ x y, DEq.{(v + 1)} O (obs x) (obs y) → DAnd (S₂ x → S₂ y) (S₂ y → S₂ x)) →
    DaoliKernelExport.Exists.{u + 1} α (fun x =>
      DaoliKernelExport.Exists.{u + 1} α (fun y =>
        DAnd (DEq.{(v + 1)} O (obs x) (obs y))
          (DAnd (DaoliKernelExport.sitRefine.{u} α S₁ S₂ x)
                (DaoliKernelExport.sitRefine.{u} α S₁ S₂ y → DFalse)))) → DFalse

def no_emergent_split_under_shared_scope_becoming_stmt : Prop :=
  ∀ (α : Type u) (O : Type v) (obs : α → O)
    (S₁ S₂ : DaoliGrammar.FiniteBasisRefinement.SitSet.{u} α),
    (∀ x y, obs x = obs y → (S₁ x ↔ S₁ y)) →
    (∀ x y, obs x = obs y → (S₂ x ↔ S₂ y)) →
    ¬ ∃ x y : α, obs x = obs y ∧
      DaoliGrammar.FiniteBasisRefinement.sitRefine S₁ S₂ x ∧
      ¬ DaoliGrammar.FiniteBasisRefinement.sitRefine S₁ S₂ y

theorem no_emergent_split_under_shared_scope_wen_witness :
    no_emergent_split_under_shared_scope_wen_stmt.{u, v} :=
  @DaoliKernelExport.no_emergent_split_under_shared_scope.{u, v}

theorem no_emergent_split_under_shared_scope_becoming_witness :
    no_emergent_split_under_shared_scope_becoming_stmt.{u, v} :=
  fun _ _ obs S₁ S₂ h₁ h₂ =>
    DaoliGrammar.FiniteBasisRefinement.no_emergent_split_under_shared_scope obs S₁ S₂ h₁ h₂

theorem no_emergent_split_under_shared_scope_equiv :
    no_emergent_split_under_shared_scope_wen_stmt.{u, v} ↔
    no_emergent_split_under_shared_scope_becoming_stmt.{u, v} := by
  constructor
  · intro h α O obs S₁ S₂ h₁ h₂ ⟨x, y, hObs, hx, hny⟩
    have raw := h α O obs S₁ S₂
      (fun a b hab => let hxy := h₁ a b ((fbr_deq_iff_eq _ _).mp hab); (fbr_dand_iff_and _ _).mpr ⟨hxy.mp, hxy.mpr⟩)
      (fun a b hab => let hxy := h₂ a b ((fbr_deq_iff_eq _ _).mp hab); (fbr_dand_iff_and _ _).mpr ⟨hxy.mp, hxy.mpr⟩)
      ((fbr_dexists_iff_exists _).mpr ⟨x, (fbr_dexists_iff_exists _).mpr
        ⟨y, (fbr_dand_iff_and _ _).mpr ⟨(fbr_deq_iff_eq _ _).mpr hObs,
          (fbr_dand_iff_and _ _).mpr ⟨(fbr_dand_iff_and _ _).mpr hx,
            (fbr_dnot_iff_not _).mpr fun hy => hny ((fbr_dand_iff_and _ _).mp hy)⟩⟩⟩⟩)
    exact (fbr_dnot_iff_not _).mp (fun z => z) raw
  · intro h α O obs S₁ S₂ h₁ h₂ hex
    have ⟨x, hxEx⟩ := (fbr_dexists_iff_exists _).mp hex
    have ⟨y, hy⟩ := (fbr_dexists_iff_exists _).mp hxEx
    have ⟨hObs, hRest⟩ := (fbr_dand_iff_and _ _).mp hy
    have ⟨hx, hny⟩ := (fbr_dand_iff_and _ _).mp hRest
    exact False.elim (h α O obs S₁ S₂
      (fun a b hab => let ⟨p, q⟩ := (fbr_dand_iff_and _ _).mp (h₁ a b ((fbr_deq_iff_eq _ _).mpr hab)); ⟨p, q⟩)
      (fun a b hab => let ⟨p, q⟩ := (fbr_dand_iff_and _ _).mp (h₂ a b ((fbr_deq_iff_eq _ _).mpr hab)); ⟨p, q⟩)
      ⟨x, y, (fbr_deq_iff_eq _ _).mp hObs, (fbr_dand_iff_and _ _).mp hx,
       fun hy' => ((fbr_dnot_iff_not _).mp hny) ((fbr_dand_iff_and _ _).mpr hy')⟩)

-- 12. false_specificity_detects_empty_meet
def false_specificity_detects_empty_meet_wen_stmt : Prop :=
  DAnd (DaoliKernelExport.FalseSpecificity.{0} DBool DaoliKernelExport.cFixedRail DaoliKernelExport.cNotFixed)
    (DAnd (DaoliKernelExport.Narrower.{0} DBool (DaoliKernelExport.sitRefine.{0} DBool DaoliKernelExport.cFixedRail DaoliKernelExport.cNotFixed) DaoliKernelExport.cFixedRail)
          (DaoliKernelExport.Narrower.{0} DBool (DaoliKernelExport.sitRefine.{0} DBool DaoliKernelExport.cFixedRail DaoliKernelExport.cNotFixed) DaoliKernelExport.cNotFixed))

def false_specificity_detects_empty_meet_becoming_stmt : Prop :=
  let cFixedRail : DaoliGrammar.FiniteBasisRefinement.SitSet Bool := fun b => b = true
  let cNotFixed : DaoliGrammar.FiniteBasisRefinement.SitSet Bool := fun b => b = false
  DaoliGrammar.FiniteBasisRefinement.FalseSpecificity cFixedRail cNotFixed ∧
  DaoliGrammar.FiniteBasisRefinement.Narrower (DaoliGrammar.FiniteBasisRefinement.sitRefine cFixedRail cNotFixed) cFixedRail ∧
  DaoliGrammar.FiniteBasisRefinement.Narrower (DaoliGrammar.FiniteBasisRefinement.sitRefine cFixedRail cNotFixed) cNotFixed

theorem false_specificity_detects_empty_meet_wen_witness : false_specificity_detects_empty_meet_wen_stmt :=
  DaoliKernelExport.false_specificity_detects_empty_meet

theorem false_specificity_detects_empty_meet_becoming_witness : false_specificity_detects_empty_meet_becoming_stmt :=
  DaoliGrammar.FiniteBasisRefinement.false_specificity_detects_empty_meet

theorem false_specificity_detects_empty_meet_equiv :
    false_specificity_detects_empty_meet_wen_stmt ↔ false_specificity_detects_empty_meet_becoming_stmt := by
  constructor
  · intro h
    have ⟨hF, hRest⟩ := (fbr_dand_iff_and _ _).mp h
    have ⟨hL, hR⟩ := (fbr_dand_iff_and _ _).mp hRest
    refine ⟨?_, ?_, ?_⟩
    · intro b ⟨hb1, hb2⟩
      have d1 : DEq.{1} DBool (fbr_dbOfBool b) .btrue := (fbr_deq_iff_eq _ _).mpr (congrArg fbr_dbOfBool hb1)
      have d2 : DEq.{1} DBool (fbr_dbOfBool b) .bfalse := (fbr_deq_iff_eq _ _).mpr (congrArg fbr_dbOfBool hb2)
      exact (fbr_dnot_iff_not _).mp (hF (fbr_dbOfBool b)) ((fbr_dand_iff_and _ _).mpr ⟨d1, d2⟩)
    · intro b hb
      have res := (fbr_deq_iff_eq _ _).mp (hL (fbr_dbOfBool b) ((fbr_dand_iff_and _ _).mpr
        ⟨(fbr_deq_iff_eq _ _).mpr (congrArg fbr_dbOfBool hb.1),
         (fbr_deq_iff_eq _ _).mpr (congrArg fbr_dbOfBool hb.2)⟩))
      have r' := congrArg fbr_boolOfDb res
      rw [fbr_boolOfDb_dbOfBool] at r'; exact r'
    · intro b hb
      have res := (fbr_deq_iff_eq _ _).mp (hR (fbr_dbOfBool b) ((fbr_dand_iff_and _ _).mpr
        ⟨(fbr_deq_iff_eq _ _).mpr (congrArg fbr_dbOfBool hb.1),
         (fbr_deq_iff_eq _ _).mpr (congrArg fbr_dbOfBool hb.2)⟩))
      have r' := congrArg fbr_boolOfDb res
      rw [fbr_boolOfDb_dbOfBool] at r'; exact r'
  · intro ⟨hF, hL, hR⟩
    refine (fbr_dand_iff_and _ _).mpr ⟨?_, (fbr_dand_iff_and _ _).mpr ⟨?_, ?_⟩⟩
    · intro db hb
      have ⟨h1, h2⟩ := (fbr_dand_iff_and _ _).mp hb
      have b1 : fbr_boolOfDb db = true := congrArg fbr_boolOfDb ((fbr_deq_iff_eq _ _).mp h1)
      have b2 : fbr_boolOfDb db = false := congrArg fbr_boolOfDb ((fbr_deq_iff_eq _ _).mp h2)
      exact False.elim (hF (fbr_boolOfDb db) ⟨b1, b2⟩)
    · intro db hb
      have ⟨h1, h2⟩ := (fbr_dand_iff_and _ _).mp hb
      have b1 := congrArg fbr_boolOfDb ((fbr_deq_iff_eq _ _).mp h1)
      have b2 := congrArg fbr_boolOfDb ((fbr_deq_iff_eq _ _).mp h2)
      have res := congrArg fbr_dbOfBool (hL (fbr_boolOfDb db) ⟨b1, b2⟩)
      rw [fbr_dbOfBool_boolOfDb] at res
      exact (fbr_deq_iff_eq _ _).mpr res
    · intro db hb
      have ⟨h1, h2⟩ := (fbr_dand_iff_and _ _).mp hb
      have b1 := congrArg fbr_boolOfDb ((fbr_deq_iff_eq _ _).mp h1)
      have b2 := congrArg fbr_boolOfDb ((fbr_deq_iff_eq _ _).mp h2)
      have res := congrArg fbr_dbOfBool (hR (fbr_boolOfDb db) ⟨b1, b2⟩)
      rw [fbr_dbOfBool_boolOfDb] at res
      exact (fbr_deq_iff_eq _ _).mpr res

-- 13. composition_requires_scope_join
def composition_requires_scope_join_wen_stmt : Prop :=
  DAnd (DaoliKernelExport.ExactSummary.{0, 0, 0} DaoliKernelExport.Unit (DaoliKernelExport.Prod.{0, 0} DBool DBool) DBool
          (fun (_ : DaoliKernelExport.Unit) => DaoliKernelExport.clauseGraspFixed) DaoliKernelExport.obsFirstChan)
    (DAnd (DaoliKernelExport.ExactSummary.{0, 0, 0} DaoliKernelExport.Unit (DaoliKernelExport.Prod.{0, 0} DBool DBool) DBool
            (fun (_ : DaoliKernelExport.Unit) => DaoliKernelExport.clauseMotionSafe) DaoliKernelExport.obsSecondChan)
      (DAnd (DEq.{1} DBool (DaoliKernelExport.obsFirstChan (DaoliKernelExport.Prod.mk .btrue .btrue)) (DaoliKernelExport.obsFirstChan (DaoliKernelExport.Prod.mk .btrue .bfalse)))
        (DAnd (DaoliKernelExport.sitRefine.{0} (DaoliKernelExport.Prod.{0, 0} DBool DBool) DaoliKernelExport.clauseGraspFixed DaoliKernelExport.clauseMotionSafe (DaoliKernelExport.Prod.mk .btrue .btrue))
          (DAnd (DaoliKernelExport.sitRefine.{0} (DaoliKernelExport.Prod.{0, 0} DBool DBool) DaoliKernelExport.clauseGraspFixed DaoliKernelExport.clauseMotionSafe (DaoliKernelExport.Prod.mk .btrue .bfalse) → DFalse)
            (DAnd (∀ cert : DaoliKernelExport.Prod.{0, 0} DBool DBool → Prop,
                    DaoliKernelExport.Closed.{0} (DaoliKernelExport.Prod.{0, 0} DBool DBool)
                      (fun x y => DEq.{1} DBool (DaoliKernelExport.obsFirstChan x) (DaoliKernelExport.obsFirstChan y)) cert →
                    DAnd (∀ x, DaoliKernelExport.sitRefine.{0} (DaoliKernelExport.Prod.{0, 0} DBool DBool) DaoliKernelExport.clauseGraspFixed DaoliKernelExport.clauseMotionSafe x → cert x)
                         (∀ x, cert x → DaoliKernelExport.sitRefine.{0} (DaoliKernelExport.Prod.{0, 0} DBool DBool) DaoliKernelExport.clauseGraspFixed DaoliKernelExport.clauseMotionSafe x) →
                    DFalse)
                  (DaoliKernelExport.ExactSummary.{0, 0, 0} DaoliKernelExport.Unit (DaoliKernelExport.Prod.{0, 0} DBool DBool) (DaoliKernelExport.Prod.{0, 0} DBool DBool)
                    (fun (_ : DaoliKernelExport.Unit) => DaoliKernelExport.sitRefine.{0} (DaoliKernelExport.Prod.{0, 0} DBool DBool) DaoliKernelExport.clauseGraspFixed DaoliKernelExport.clauseMotionSafe)
                    DaoliKernelExport.obsJoinChan))))))

def composition_requires_scope_join_becoming_stmt : Prop :=
  Becoming.Kernel.Modal.ExactSummary (fun (_ : _root_.Unit) => DaoliGrammar.FiniteBasisRefinement.clauseGraspFixed) DaoliGrammar.FiniteBasisRefinement.obsFirstChan ∧
  Becoming.Kernel.Modal.ExactSummary (fun (_ : _root_.Unit) => DaoliGrammar.FiniteBasisRefinement.clauseMotionSafe) DaoliGrammar.FiniteBasisRefinement.obsSecondChan ∧
  DaoliGrammar.FiniteBasisRefinement.obsFirstChan (true, true) = DaoliGrammar.FiniteBasisRefinement.obsFirstChan (true, false) ∧
  DaoliGrammar.FiniteBasisRefinement.sitRefine DaoliGrammar.FiniteBasisRefinement.clauseGraspFixed DaoliGrammar.FiniteBasisRefinement.clauseMotionSafe (true, true) ∧
  ¬ DaoliGrammar.FiniteBasisRefinement.sitRefine DaoliGrammar.FiniteBasisRefinement.clauseGraspFixed DaoliGrammar.FiniteBasisRefinement.clauseMotionSafe (true, false) ∧
  (∀ cert : (Bool × Bool) → Prop,
    Becoming.Kernel.Modal.Closed (fun x y => DaoliGrammar.FiniteBasisRefinement.obsFirstChan x = DaoliGrammar.FiniteBasisRefinement.obsFirstChan y) cert →
    ¬ ((∀ x, DaoliGrammar.FiniteBasisRefinement.sitRefine DaoliGrammar.FiniteBasisRefinement.clauseGraspFixed DaoliGrammar.FiniteBasisRefinement.clauseMotionSafe x → cert x) ∧
       (∀ x, cert x → DaoliGrammar.FiniteBasisRefinement.sitRefine DaoliGrammar.FiniteBasisRefinement.clauseGraspFixed DaoliGrammar.FiniteBasisRefinement.clauseMotionSafe x))) ∧
  Becoming.Kernel.Modal.ExactSummary
    (fun (_ : _root_.Unit) => DaoliGrammar.FiniteBasisRefinement.sitRefine DaoliGrammar.FiniteBasisRefinement.clauseGraspFixed DaoliGrammar.FiniteBasisRefinement.clauseMotionSafe)
    DaoliGrammar.FiniteBasisRefinement.obsJoinChan

theorem composition_requires_scope_join_wen_witness : composition_requires_scope_join_wen_stmt :=
  DaoliKernelExport.composition_requires_scope_join

theorem composition_requires_scope_join_becoming_witness : composition_requires_scope_join_becoming_stmt :=
  DaoliGrammar.FiniteBasisRefinement.composition_requires_scope_join

theorem fbr_clauseGraspFixed_iff (p : Bool × Bool) :
    DaoliGrammar.FiniteBasisRefinement.clauseGraspFixed p ↔
    DaoliKernelExport.clauseGraspFixed (DaoliKernelExport.Prod.mk (fbr_dbOfBool p.1) (fbr_dbOfBool p.2)) := by
  cases p with
  | mk a b =>
    cases a
    · constructor
      · intro h; exact nomatch h
      · intro h; have e := (fbr_deq_iff_eq _ _).mp h; exact nomatch e
    · exact ⟨fun _ => DEq.refl, fun _ => rfl⟩

theorem fbr_clauseGraspFixed_iff_d (p : DaoliKernelExport.Prod.{0, 0} DBool DBool) :
    DaoliKernelExport.clauseGraspFixed p ↔
    DaoliGrammar.FiniteBasisRefinement.clauseGraspFixed
      (fbr_boolOfDb (DaoliKernelExport.Prod.fst.{0, 0} DBool DBool p),
       fbr_boolOfDb (DaoliKernelExport.Prod.snd.{0, 0} DBool DBool p)) := by
  cases p with
  | mk a b =>
    cases a with
    | bfalse =>
      constructor
      · intro h; exact DBool.noConfusion ((fbr_deq_iff_eq _ _).mp h)
      · intro h; exact Bool.noConfusion h
    | btrue =>
      constructor
      · intro _; rfl
      · intro _; exact DEq.refl

theorem fbr_clauseMotionSafe_iff_d (p : DaoliKernelExport.Prod.{0, 0} DBool DBool) :
    DaoliKernelExport.clauseMotionSafe p ↔
    DaoliGrammar.FiniteBasisRefinement.clauseMotionSafe
      (fbr_boolOfDb (DaoliKernelExport.Prod.fst.{0, 0} DBool DBool p),
       fbr_boolOfDb (DaoliKernelExport.Prod.snd.{0, 0} DBool DBool p)) := by
  cases p with
  | mk a b =>
    cases b with
    | bfalse =>
      constructor
      · intro h; exact DBool.noConfusion ((fbr_deq_iff_eq _ _).mp h)
      · intro h; exact Bool.noConfusion h
    | btrue =>
      constructor
      · intro _; rfl
      · intro _; exact DEq.refl

theorem fbr_clauseJoin_iff_d (p : DaoliKernelExport.Prod.{0, 0} DBool DBool) :
    DaoliKernelExport.sitRefine.{0} (DaoliKernelExport.Prod.{0, 0} DBool DBool) DaoliKernelExport.clauseGraspFixed DaoliKernelExport.clauseMotionSafe p ↔
    DaoliGrammar.FiniteBasisRefinement.sitRefine DaoliGrammar.FiniteBasisRefinement.clauseGraspFixed DaoliGrammar.FiniteBasisRefinement.clauseMotionSafe
      (fbr_boolOfDb (DaoliKernelExport.Prod.fst.{0, 0} DBool DBool p),
       fbr_boolOfDb (DaoliKernelExport.Prod.snd.{0, 0} DBool DBool p)) := by
  have c1 := fbr_clauseGraspFixed_iff_d p
  have c2 := fbr_clauseMotionSafe_iff_d p
  exact ⟨fun h => let ⟨a, b⟩ := (fbr_dand_iff_and _ _).mp h; ⟨c1.mp a, c2.mp b⟩,
         fun ⟨a, b⟩ => (fbr_dand_iff_and _ _).mpr ⟨c1.mpr a, c2.mpr b⟩⟩

theorem fbr_clauseJoin_iff_l (p : Bool × Bool) :
    DaoliGrammar.FiniteBasisRefinement.sitRefine DaoliGrammar.FiniteBasisRefinement.clauseGraspFixed DaoliGrammar.FiniteBasisRefinement.clauseMotionSafe p ↔
    DaoliKernelExport.sitRefine.{0} (DaoliKernelExport.Prod.{0, 0} DBool DBool) DaoliKernelExport.clauseGraspFixed DaoliKernelExport.clauseMotionSafe
      (DaoliKernelExport.Prod.mk (fbr_dbOfBool p.1) (fbr_dbOfBool p.2)) := by
  have r := fbr_clauseJoin_iff_d (DaoliKernelExport.Prod.mk (fbr_dbOfBool p.1) (fbr_dbOfBool p.2))
  have hf : DaoliKernelExport.Prod.fst.{0, 0} DBool DBool (DaoliKernelExport.Prod.mk (fbr_dbOfBool p.1) (fbr_dbOfBool p.2)) = fbr_dbOfBool p.1 := rfl
  have hs : DaoliKernelExport.Prod.snd.{0, 0} DBool DBool (DaoliKernelExport.Prod.mk (fbr_dbOfBool p.1) (fbr_dbOfBool p.2)) = fbr_dbOfBool p.2 := rfl
  rw [hf, hs, fbr_boolOfDb_dbOfBool, fbr_boolOfDb_dbOfBool] at r
  exact r.symm

theorem composition_requires_scope_join_equiv :
    composition_requires_scope_join_wen_stmt ↔ composition_requires_scope_join_becoming_stmt := by
  constructor
  · intro h
    have ⟨hE1, r1⟩ := (fbr_dand_iff_and _ _).mp h
    have ⟨hE2, r2⟩ := (fbr_dand_iff_and _ _).mp r1
    have ⟨hObs, r3⟩ := (fbr_dand_iff_and _ _).mp r2
    have ⟨hTT, r4⟩ := (fbr_dand_iff_and _ _).mp r3
    have ⟨hTF, r5⟩ := (fbr_dand_iff_and _ _).mp r4
    have ⟨hRef, hEJ⟩ := (fbr_dand_iff_and _ _).mp r5
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have ⟨g, hg⟩ := (fbr_dexists_iff_exists _).mp hE1
      refine ⟨fun _ b => g .unit (fbr_dbOfBool b), fun () p => ?_⟩
      have hiff := (fbr_dand_iff_and _ _).mp (hg .unit (DaoliKernelExport.Prod.mk (fbr_dbOfBool p.1) (fbr_dbOfBool p.2)))
      have hc := fbr_clauseGraspFixed_iff_d (DaoliKernelExport.Prod.mk (fbr_dbOfBool p.1) (fbr_dbOfBool p.2))
      have hf : DaoliKernelExport.Prod.fst.{0, 0} DBool DBool (DaoliKernelExport.Prod.mk (fbr_dbOfBool p.1) (fbr_dbOfBool p.2)) = fbr_dbOfBool p.1 := rfl
      have hs : DaoliKernelExport.Prod.snd.{0, 0} DBool DBool (DaoliKernelExport.Prod.mk (fbr_dbOfBool p.1) (fbr_dbOfBool p.2)) = fbr_dbOfBool p.2 := rfl
      rw [hf, hs, fbr_boolOfDb_dbOfBool, fbr_boolOfDb_dbOfBool] at hc
      have eq1 : DaoliKernelExport.obsFirstChan (DaoliKernelExport.Prod.mk (fbr_dbOfBool p.1) (fbr_dbOfBool p.2)) =
        fbr_dbOfBool (DaoliGrammar.FiniteBasisRefinement.obsFirstChan p) := rfl
      rw [eq1] at hiff
      exact ⟨fun hg' => hc.mp (hiff.1 hg'), fun hp => hiff.2 (hc.mpr hp)⟩
    · have ⟨g, hg⟩ := (fbr_dexists_iff_exists _).mp hE2
      refine ⟨fun _ b => g .unit (fbr_dbOfBool b), fun () p => ?_⟩
      have hiff := (fbr_dand_iff_and _ _).mp (hg .unit (DaoliKernelExport.Prod.mk (fbr_dbOfBool p.1) (fbr_dbOfBool p.2)))
      have hc := fbr_clauseMotionSafe_iff_d (DaoliKernelExport.Prod.mk (fbr_dbOfBool p.1) (fbr_dbOfBool p.2))
      have hf : DaoliKernelExport.Prod.fst.{0, 0} DBool DBool (DaoliKernelExport.Prod.mk (fbr_dbOfBool p.1) (fbr_dbOfBool p.2)) = fbr_dbOfBool p.1 := rfl
      have hs : DaoliKernelExport.Prod.snd.{0, 0} DBool DBool (DaoliKernelExport.Prod.mk (fbr_dbOfBool p.1) (fbr_dbOfBool p.2)) = fbr_dbOfBool p.2 := rfl
      rw [hf, hs, fbr_boolOfDb_dbOfBool, fbr_boolOfDb_dbOfBool] at hc
      have eq1 : DaoliKernelExport.obsSecondChan (DaoliKernelExport.Prod.mk (fbr_dbOfBool p.1) (fbr_dbOfBool p.2)) =
        fbr_dbOfBool (DaoliGrammar.FiniteBasisRefinement.obsSecondChan p) := rfl
      rw [eq1] at hiff
      exact ⟨fun hg' => hc.mp (hiff.1 hg'), fun hp => hiff.2 (hc.mpr hp)⟩
    · have e := congrArg fbr_boolOfDb ((fbr_deq_iff_eq _ _).mp hObs)
      exact e
    · exact (fbr_clauseJoin_iff_l (true, true)).mpr hTT
    · intro hf
      exact (fbr_dnot_iff_not _).mp hTF ((fbr_clauseJoin_iff_l (true, false)).mp hf)
    · intro cert hClosed ⟨h1, h2⟩
      let dcert : DaoliKernelExport.Prod.{0, 0} DBool DBool → Prop :=
        fun dp => cert (fbr_boolOfDb (DaoliKernelExport.Prod.fst.{0, 0} DBool DBool dp),
                        fbr_boolOfDb (DaoliKernelExport.Prod.snd.{0, 0} DBool DBool dp))
      have hdClosed : DaoliKernelExport.Closed.{0} (DaoliKernelExport.Prod.{0, 0} DBool DBool)
          (fun x y => DEq.{1} DBool (DaoliKernelExport.obsFirstChan x) (DaoliKernelExport.obsFirstChan y)) dcert := by
        intro x hx y hxy
        exact hClosed _ hx _ (congrArg fbr_boolOfDb ((fbr_deq_iff_eq _ _).mp hxy))
      have hBoth : DAnd
          (∀ dp, DaoliKernelExport.sitRefine.{0} (DaoliKernelExport.Prod.{0, 0} DBool DBool) DaoliKernelExport.clauseGraspFixed DaoliKernelExport.clauseMotionSafe dp → dcert dp)
          (∀ dp, dcert dp → DaoliKernelExport.sitRefine.{0} (DaoliKernelExport.Prod.{0, 0} DBool DBool) DaoliKernelExport.clauseGraspFixed DaoliKernelExport.clauseMotionSafe dp) :=
        (fbr_dand_iff_and _ _).mpr
          ⟨fun dp hdp => h1 _ ((fbr_clauseJoin_iff_d dp).mp hdp),
           fun dp hdc => (fbr_clauseJoin_iff_d dp).mpr (h2 _ hdc)⟩
      exact (fbr_dnot_iff_not _).mp (hRef dcert hdClosed) hBoth
    · have ⟨g, hg⟩ := (fbr_dexists_iff_exists _).mp hEJ
      refine ⟨fun _ q => g .unit (DaoliKernelExport.Prod.mk (fbr_dbOfBool q.1) (fbr_dbOfBool q.2)), fun () p => ?_⟩
      have hiff := (fbr_dand_iff_and _ _).mp (hg .unit (DaoliKernelExport.Prod.mk (fbr_dbOfBool p.1) (fbr_dbOfBool p.2)))
      have hc := fbr_clauseJoin_iff_l p
      have eq1 : DaoliKernelExport.obsJoinChan (DaoliKernelExport.Prod.mk (fbr_dbOfBool p.1) (fbr_dbOfBool p.2)) =
        DaoliKernelExport.Prod.mk (fbr_dbOfBool (DaoliGrammar.FiniteBasisRefinement.obsJoinChan p).1)
                                  (fbr_dbOfBool (DaoliGrammar.FiniteBasisRefinement.obsJoinChan p).2) := rfl
      rw [eq1] at hiff
      exact ⟨fun hg' => hc.mpr (hiff.1 hg'), fun hp => hiff.2 (hc.mp hp)⟩
  · intro ⟨hE1, hE2, hObs, hTT, hTF, hRef, hEJ⟩
    refine (fbr_dand_iff_and _ _).mpr ⟨?_, (fbr_dand_iff_and _ _).mpr ⟨?_, (fbr_dand_iff_and _ _).mpr ⟨?_,
      (fbr_dand_iff_and _ _).mpr ⟨?_, (fbr_dand_iff_and _ _).mpr ⟨?_, (fbr_dand_iff_and _ _).mpr ⟨?_, ?_⟩⟩⟩⟩⟩⟩
    · have ⟨g, hg⟩ := hE1
      refine (fbr_dexists_iff_exists _).mpr ⟨fun _ db => g () (fbr_boolOfDb db), fun _ dp => ?_⟩
      have hiff := hg () (fbr_boolOfDb (DaoliKernelExport.Prod.fst.{0, 0} DBool DBool dp),
                          fbr_boolOfDb (DaoliKernelExport.Prod.snd.{0, 0} DBool DBool dp))
      have hc := fbr_clauseGraspFixed_iff_d dp
      have hobs : DaoliGrammar.FiniteBasisRefinement.obsFirstChan
          (fbr_boolOfDb (DaoliKernelExport.Prod.fst.{0, 0} DBool DBool dp),
           fbr_boolOfDb (DaoliKernelExport.Prod.snd.{0, 0} DBool DBool dp)) =
          fbr_boolOfDb (DaoliKernelExport.obsFirstChan dp) := by cases dp; rfl
      rw [hobs] at hiff
      exact (fbr_dand_iff_and _ _).mpr ⟨fun hg' => hc.mpr (hiff.mp hg'), fun hp => hiff.mpr (hc.mp hp)⟩
    · have ⟨g, hg⟩ := hE2
      refine (fbr_dexists_iff_exists _).mpr ⟨fun _ db => g () (fbr_boolOfDb db), fun _ dp => ?_⟩
      have hiff := hg () (fbr_boolOfDb (DaoliKernelExport.Prod.fst.{0, 0} DBool DBool dp),
                          fbr_boolOfDb (DaoliKernelExport.Prod.snd.{0, 0} DBool DBool dp))
      have hc := fbr_clauseMotionSafe_iff_d dp
      have hobs : DaoliGrammar.FiniteBasisRefinement.obsSecondChan
          (fbr_boolOfDb (DaoliKernelExport.Prod.fst.{0, 0} DBool DBool dp),
           fbr_boolOfDb (DaoliKernelExport.Prod.snd.{0, 0} DBool DBool dp)) =
          fbr_boolOfDb (DaoliKernelExport.obsSecondChan dp) := by cases dp; rfl
      rw [hobs] at hiff
      exact (fbr_dand_iff_and _ _).mpr ⟨fun hg' => hc.mpr (hiff.mp hg'), fun hp => hiff.mpr (hc.mp hp)⟩
    · exact (fbr_deq_iff_eq _ _).mpr (congrArg fbr_dbOfBool hObs)
    · exact (fbr_clauseJoin_iff_l (true, true)).mp hTT
    · intro h
      exact False.elim (hTF ((fbr_clauseJoin_iff_l (true, false)).mpr h))
    · intro dcert hdClosed hBoth
      let lcert : Bool × Bool → Prop := fun p => dcert (DaoliKernelExport.Prod.mk (fbr_dbOfBool p.1) (fbr_dbOfBool p.2))
      have hlClosed : Becoming.Kernel.Modal.Closed
          (fun x y => DaoliGrammar.FiniteBasisRefinement.obsFirstChan x = DaoliGrammar.FiniteBasisRefinement.obsFirstChan y) lcert := by
        intro x hx y hxy
        exact hdClosed _ hx _ ((fbr_deq_iff_eq _ _).mpr (congrArg fbr_dbOfBool hxy))
      have ⟨h1, h2⟩ := (fbr_dand_iff_and _ _).mp hBoth
      have hlBoth :
          (∀ x, DaoliGrammar.FiniteBasisRefinement.sitRefine DaoliGrammar.FiniteBasisRefinement.clauseGraspFixed DaoliGrammar.FiniteBasisRefinement.clauseMotionSafe x → lcert x) ∧
          (∀ x, lcert x → DaoliGrammar.FiniteBasisRefinement.sitRefine DaoliGrammar.FiniteBasisRefinement.clauseGraspFixed DaoliGrammar.FiniteBasisRefinement.clauseMotionSafe x) :=
        ⟨fun x hx => h1 _ ((fbr_clauseJoin_iff_l x).mp hx),
         fun x hx => (fbr_clauseJoin_iff_l x).mpr (h2 _ hx)⟩
      exact False.elim (hRef lcert hlClosed hlBoth)
    · have ⟨g, hg⟩ := hEJ
      refine (fbr_dexists_iff_exists _).mpr
        ⟨fun _ dq => g () (fbr_boolOfDb (DaoliKernelExport.Prod.fst.{0, 0} DBool DBool dq),
                            fbr_boolOfDb (DaoliKernelExport.Prod.snd.{0, 0} DBool DBool dq)), fun _ dp => ?_⟩
      have hiff := hg () (fbr_boolOfDb (DaoliKernelExport.Prod.fst.{0, 0} DBool DBool dp),
                          fbr_boolOfDb (DaoliKernelExport.Prod.snd.{0, 0} DBool DBool dp))
      have hc := fbr_clauseJoin_iff_d dp
      have hobs : DaoliGrammar.FiniteBasisRefinement.obsJoinChan
          (fbr_boolOfDb (DaoliKernelExport.Prod.fst.{0, 0} DBool DBool dp),
           fbr_boolOfDb (DaoliKernelExport.Prod.snd.{0, 0} DBool DBool dp)) =
          (fbr_boolOfDb (DaoliKernelExport.Prod.fst.{0, 0} DBool DBool (DaoliKernelExport.obsJoinChan dp)),
           fbr_boolOfDb (DaoliKernelExport.Prod.snd.{0, 0} DBool DBool (DaoliKernelExport.obsJoinChan dp))) := by
        cases dp; rfl
      rw [hobs] at hiff
      exact (fbr_dand_iff_and _ _).mpr ⟨fun hg' => hc.mpr (hiff.mp hg'), fun hp => hiff.mpr (hc.mp hp)⟩

-- ============================================================================
-- 2. TriPartitionNecessity (Theorems 14–19)
-- ============================================================================

-- 14. fiberSplit_refutes_sound_safelyOmitted
def fiberSplit_refutes_sound_safelyOmitted_wen_stmt : Prop :=
  ∀ (S : Type u) (O : Type v) (obs : S → O) (P : S → Prop),
    DaoliKernelExport.FiberSplitInScope.{u, v} S O obs P →
    DaoliKernelExport.SoundState.{u, v} S O obs P .safelyOmitted → DFalse

def fiberSplit_refutes_sound_safelyOmitted_becoming_stmt : Prop :=
  ∀ (S : Type u) (O : Type v) (obs : S → O) (P : S → Prop),
    DaoliGrammar.FiniteBasisRefinement.FiberSplitInScope obs P →
    ¬ DaoliGrammar.FiniteBasisRefinement.SoundState obs P .safelyOmitted

theorem fiberSplit_refutes_sound_safelyOmitted_wen_witness :
    fiberSplit_refutes_sound_safelyOmitted_wen_stmt.{u, v} :=
  @DaoliKernelExport.fiberSplit_refutes_sound_safelyOmitted.{u, v}

theorem fiberSplit_refutes_sound_safelyOmitted_becoming_witness :
    fiberSplit_refutes_sound_safelyOmitted_becoming_stmt.{u, v} :=
  fun _ _ obs P hSplit =>
    DaoliGrammar.FiniteBasisRefinement.fiberSplit_refutes_sound_safelyOmitted obs P hSplit

theorem fbr_fiberConst_iff {S : Type u} {O : Type v} (obs : S → O) (P : S → Prop) :
    DaoliKernelExport.FiberConstInScope.{u, v} S O obs P ↔
    DaoliGrammar.FiniteBasisRefinement.FiberConstInScope obs P := by
  constructor
  · intro h x y hObs
    let hp := (fbr_dand_iff_and _ _).mp (h x y ((fbr_deq_iff_eq _ _).mpr hObs))
    exact ⟨hp.1, hp.2⟩
  · intro h x y hObs
    let hxy := h x y ((fbr_deq_iff_eq _ _).mp hObs)
    exact (fbr_dand_iff_and _ _).mpr ⟨hxy.mp, hxy.mpr⟩

theorem fbr_fiberSplit_iff {S : Type u} {O : Type v} (obs : S → O) (P : S → Prop) :
    DaoliKernelExport.FiberSplitInScope.{u, v} S O obs P ↔
    DaoliGrammar.FiniteBasisRefinement.FiberSplitInScope obs P := by
  constructor
  · intro h
    have ⟨x, hxEx⟩ := (fbr_dexists_iff_exists _).mp h
    have ⟨y, hy⟩ := (fbr_dexists_iff_exists _).mp hxEx
    have ⟨hObs, hRest⟩ := (fbr_dand_iff_and _ _).mp hy
    have ⟨hx, hny⟩ := (fbr_dand_iff_and _ _).mp hRest
    exact ⟨x, y, (fbr_deq_iff_eq _ _).mp hObs, hx, (fbr_dnot_iff_not _).mp hny⟩
  · intro ⟨x, y, hObs, hx, hny⟩
    exact (fbr_dexists_iff_exists _).mpr ⟨x, (fbr_dexists_iff_exists _).mpr
      ⟨y, (fbr_dand_iff_and _ _).mpr ⟨(fbr_deq_iff_eq _ _).mpr hObs,
        (fbr_dand_iff_and _ _).mpr ⟨hx, (fbr_dnot_iff_not _).mpr hny⟩⟩⟩⟩

theorem fbr_soundState_iff {S : Type u} {O : Type v} (obs : S → O) (P : S → Prop)
    (st : DaoliKernelExport.TriState) :
    DaoliKernelExport.SoundState.{u, v} S O obs P st ↔
    DaoliGrammar.FiniteBasisRefinement.SoundState obs P (fbr_triToLean st) := by
  cases st
  · exact ⟨fun _ => trivial, fun _ => DTrue.intro⟩
  · exact fbr_fiberConst_iff obs P
  · exact ⟨fun _ => trivial, fun _ => DTrue.intro⟩

theorem fiberSplit_refutes_sound_safelyOmitted_equiv :
    fiberSplit_refutes_sound_safelyOmitted_wen_stmt.{u, v} ↔
    fiberSplit_refutes_sound_safelyOmitted_becoming_stmt.{u, v} := by
  constructor
  · intro h S O obs P hSplit hSound
    exact (fbr_dnot_iff_not _).mp (h S O obs P ((fbr_fiberSplit_iff obs P).mpr hSplit))
      ((fbr_soundState_iff obs P .safelyOmitted).mpr hSound)
  · intro h S O obs P hSplit hSound
    exact (fbr_dnot_iff_not _).mpr (h S O obs P ((fbr_fiberSplit_iff obs P).mp hSplit))
      ((fbr_soundState_iff obs P .safelyOmitted).mp hSound)

-- 15. sound_non_preserved_must_be_guidance
def sound_non_preserved_must_be_guidance_wen_stmt : Prop :=
  ∀ (S : Type u) (O : Type v) (obs : S → O) (P : S → Prop) (st : DaoliKernelExport.TriState),
    DaoliKernelExport.FiberSplitInScope.{u, v} S O obs P →
    (DEq.{1} DaoliKernelExport.TriState st .preserved → DFalse) →
    DaoliKernelExport.SoundState.{u, v} S O obs P st →
    DEq.{1} DaoliKernelExport.TriState st .needsGuidance

def sound_non_preserved_must_be_guidance_becoming_stmt : Prop :=
  ∀ (S : Type u) (O : Type v) (obs : S → O) (P : S → Prop) (st : DaoliGrammar.FiniteBasisRefinement.TriState),
    DaoliGrammar.FiniteBasisRefinement.FiberSplitInScope obs P →
    st ≠ .preserved →
    DaoliGrammar.FiniteBasisRefinement.SoundState obs P st →
    st = .needsGuidance

theorem sound_non_preserved_must_be_guidance_wen_witness :
    sound_non_preserved_must_be_guidance_wen_stmt.{u, v} :=
  @DaoliKernelExport.sound_non_preserved_must_be_guidance.{u, v}

theorem sound_non_preserved_must_be_guidance_becoming_witness :
    sound_non_preserved_must_be_guidance_becoming_stmt.{u, v} :=
  fun _ _ obs P st hSplit hNP hSound =>
    DaoliGrammar.FiniteBasisRefinement.sound_non_preserved_must_be_guidance obs P st hSplit hNP hSound

theorem sound_non_preserved_must_be_guidance_equiv :
    sound_non_preserved_must_be_guidance_wen_stmt.{u, v} ↔
    sound_non_preserved_must_be_guidance_becoming_stmt.{u, v} := by
  constructor
  · intro h S O obs P st hSplit hNP hSound
    have hNP' : DEq.{1} DaoliKernelExport.TriState (fbr_triFromLean st) .preserved → DFalse :=
      (fbr_dnot_iff_not _).mpr fun hd => hNP (by
        have e := congrArg fbr_triToLean ((fbr_deq_iff_eq _ _).mp hd)
        rw [fbr_triToFrom] at e; exact e)
    have hs' := (fbr_soundState_iff obs P (fbr_triFromLean st)).mpr (by rw [fbr_triToFrom]; exact hSound)
    have raw := h S O obs P (fbr_triFromLean st) ((fbr_fiberSplit_iff obs P).mpr hSplit) hNP' hs'
    have e := congrArg fbr_triToLean ((fbr_deq_iff_eq _ _).mp raw)
    rw [fbr_triToFrom] at e; exact e
  · intro h S O obs P st hSplit hNP hSound
    have hNP' : fbr_triToLean st ≠ .preserved := fun hl =>
      ((fbr_dnot_iff_not _).mp hNP) ((fbr_deq_iff_eq _ _).mpr (by
        have e := congrArg fbr_triFromLean hl; rw [fbr_triFromTo] at e; exact e))
    have raw := h S O obs P (fbr_triToLean st) ((fbr_fiberSplit_iff obs P).mp hSplit) hNP'
      ((fbr_soundState_iff obs P st).mp hSound)
    have e := congrArg fbr_triFromLean raw
    rw [fbr_triFromTo] at e
    exact (fbr_deq_iff_eq _ _).mpr e

-- 16. safe_omission_reduces_trackedDimCount
def safe_omission_reduces_trackedDimCount_wen_stmt : Prop :=
  ∀ rest : DaoliKernelExport.List.{0} DaoliKernelExport.TriState,
    DaoliKernelExport.fbrLt
      (DaoliKernelExport.trackedDimCount (.cons .safelyOmitted rest))
      (DaoliKernelExport.trackedDimCount (.cons .preserved rest))

def safe_omission_reduces_trackedDimCount_becoming_stmt : Prop :=
  ∀ rest : _root_.List DaoliGrammar.FiniteBasisRefinement.TriState,
    DaoliGrammar.FiniteBasisRefinement.trackedDimCount (.safelyOmitted :: rest) <
    DaoliGrammar.FiniteBasisRefinement.trackedDimCount (.preserved :: rest)

theorem safe_omission_reduces_trackedDimCount_wen_witness : safe_omission_reduces_trackedDimCount_wen_stmt :=
  DaoliKernelExport.safe_omission_reduces_trackedDimCount

theorem safe_omission_reduces_trackedDimCount_becoming_witness : safe_omission_reduces_trackedDimCount_becoming_stmt :=
  DaoliGrammar.FiniteBasisRefinement.safe_omission_reduces_trackedDimCount

theorem safe_omission_reduces_trackedDimCount_equiv :
    safe_omission_reduces_trackedDimCount_wen_stmt ↔ safe_omission_reduces_trackedDimCount_becoming_stmt := by
  constructor
  · intro h rest
    have raw := (fbr_lt_iff_nat_lt _ _).mp (h (fbr_dListOfList (rest.map fbr_triFromLean)))
    have c1 := fbr_trackedDimCount_comm_lean (.safelyOmitted :: rest)
    have c2 := fbr_trackedDimCount_comm_lean (.preserved :: rest)
    change DaoliGrammar.FiniteBasisRefinement.trackedDimCount (.safelyOmitted :: rest) =
      fbr_natOfDn (DaoliKernelExport.trackedDimCount (.cons .safelyOmitted (fbr_dListOfList (rest.map fbr_triFromLean)))) at c1
    change DaoliGrammar.FiniteBasisRefinement.trackedDimCount (.preserved :: rest) =
      fbr_natOfDn (DaoliKernelExport.trackedDimCount (.cons .preserved (fbr_dListOfList (rest.map fbr_triFromLean)))) at c2
    rw [← c1, ← c2] at raw
    exact raw
  · intro h rest
    have raw := h (fbr_listOfDList rest |>.map fbr_triToLean)
    have c1 := fbr_trackedDimCount_comm (.cons .safelyOmitted rest)
    have c2 := fbr_trackedDimCount_comm (.cons .preserved rest)
    change fbr_natOfDn (DaoliKernelExport.trackedDimCount (.cons .safelyOmitted rest)) =
      DaoliGrammar.FiniteBasisRefinement.trackedDimCount (.safelyOmitted :: (fbr_listOfDList rest |>.map fbr_triToLean)) at c1
    change fbr_natOfDn (DaoliKernelExport.trackedDimCount (.cons .preserved rest)) =
      DaoliGrammar.FiniteBasisRefinement.trackedDimCount (.preserved :: (fbr_listOfDList rest |>.map fbr_triToLean)) at c2
    rw [← c1, ← c2] at raw
    exact (fbr_lt_iff_nat_lt _ _).mpr raw

-- 17. safe_omission_sound_and_compresses
def safe_omission_sound_and_compresses_wen_stmt : Prop :=
  ∀ (S : Type u) (O : Type v) (obs : S → O) (P : S → Prop),
    DaoliKernelExport.FiberConstInScope.{u, v} S O obs P →
    DAnd (DaoliKernelExport.ExactSummary.{0, u, v} DaoliKernelExport.Unit S O (fun (_ : DaoliKernelExport.Unit) => P) obs)
      (DAnd (DaoliKernelExport.SoundState.{u, v} S O obs P .safelyOmitted)
            (∀ rest : DaoliKernelExport.List.{0} DaoliKernelExport.TriState,
              DaoliKernelExport.fbrLt
                (DaoliKernelExport.trackedDimCount (.cons .safelyOmitted rest))
                (DaoliKernelExport.trackedDimCount (.cons .preserved rest))))

def safe_omission_sound_and_compresses_becoming_stmt : Prop :=
  ∀ (S : Type u) (O : Type v) (obs : S → O) (P : S → Prop),
    DaoliGrammar.FiniteBasisRefinement.FiberConstInScope obs P →
    Becoming.Kernel.Modal.ExactSummary (fun (_ : _root_.Unit) => P) obs ∧
    DaoliGrammar.FiniteBasisRefinement.SoundState obs P .safelyOmitted ∧
    (∀ rest : _root_.List DaoliGrammar.FiniteBasisRefinement.TriState,
      DaoliGrammar.FiniteBasisRefinement.trackedDimCount (.safelyOmitted :: rest) <
      DaoliGrammar.FiniteBasisRefinement.trackedDimCount (.preserved :: rest))

theorem safe_omission_sound_and_compresses_wen_witness :
    safe_omission_sound_and_compresses_wen_stmt.{u, v} :=
  @DaoliKernelExport.safe_omission_sound_and_compresses.{u, v}

theorem safe_omission_sound_and_compresses_becoming_witness :
    safe_omission_sound_and_compresses_becoming_stmt.{u, v} :=
  fun _ _ obs P hConst =>
    DaoliGrammar.FiniteBasisRefinement.safe_omission_sound_and_compresses obs P hConst

theorem safe_omission_sound_and_compresses_equiv :
    safe_omission_sound_and_compresses_wen_stmt.{u, v} ↔
    safe_omission_sound_and_compresses_becoming_stmt.{u, v} := by
  constructor
  · intro h S O obs P hConst
    have ⟨hEx, hRest⟩ := (fbr_dand_iff_and _ _).mp (h S O obs P ((fbr_fiberConst_iff obs P).mpr hConst))
    have ⟨hSd, hDim⟩ := (fbr_dand_iff_and _ _).mp hRest
    refine ⟨?_, (fbr_soundState_iff obs P .safelyOmitted).mp hSd, fun rest => ?_⟩
    · have ⟨g, hg⟩ := (fbr_dexists_iff_exists _).mp hEx
      refine ⟨fun _ o => g .unit o, fun () s => ?_⟩
      have hp := (fbr_dand_iff_and _ _).mp (hg .unit s)
      exact ⟨hp.1, hp.2⟩
    · have raw := (fbr_lt_iff_nat_lt _ _).mp (hDim (fbr_dListOfList (rest.map fbr_triFromLean)))
      have c1 := fbr_trackedDimCount_comm_lean (.safelyOmitted :: rest)
      have c2 := fbr_trackedDimCount_comm_lean (.preserved :: rest)
      change DaoliGrammar.FiniteBasisRefinement.trackedDimCount (.safelyOmitted :: rest) =
        fbr_natOfDn (DaoliKernelExport.trackedDimCount (.cons .safelyOmitted (fbr_dListOfList (rest.map fbr_triFromLean)))) at c1
      change DaoliGrammar.FiniteBasisRefinement.trackedDimCount (.preserved :: rest) =
        fbr_natOfDn (DaoliKernelExport.trackedDimCount (.cons .preserved (fbr_dListOfList (rest.map fbr_triFromLean)))) at c2
      rw [← c1, ← c2] at raw
      exact raw
  · intro h S O obs P hConst
    have ⟨hEx, hSd, hDim⟩ := h S O obs P ((fbr_fiberConst_iff obs P).mp hConst)
    refine (fbr_dand_iff_and _ _).mpr ⟨?_, (fbr_dand_iff_and _ _).mpr ⟨(fbr_soundState_iff obs P .safelyOmitted).mpr hSd, fun rest => ?_⟩⟩
    · have ⟨g, hg⟩ := hEx
      refine (fbr_dexists_iff_exists _).mpr ⟨fun _ o => g () o, fun _ s => ?_⟩
      have hiff := hg () s
      exact (fbr_dand_iff_and _ _).mpr ⟨hiff.mp, hiff.mpr⟩
    · have raw := hDim (fbr_listOfDList rest |>.map fbr_triToLean)
      have c1 := fbr_trackedDimCount_comm (.cons .safelyOmitted rest)
      have c2 := fbr_trackedDimCount_comm (.cons .preserved rest)
      change fbr_natOfDn (DaoliKernelExport.trackedDimCount (.cons .safelyOmitted rest)) =
        DaoliGrammar.FiniteBasisRefinement.trackedDimCount (.safelyOmitted :: (fbr_listOfDList rest |>.map fbr_triToLean)) at c1
      change fbr_natOfDn (DaoliKernelExport.trackedDimCount (.cons .preserved rest)) =
        DaoliGrammar.FiniteBasisRefinement.trackedDimCount (.preserved :: (fbr_listOfDList rest |>.map fbr_triToLean)) at c2
      rw [← c1, ← c2] at raw
      exact (fbr_lt_iff_nat_lt _ _).mpr raw

-- 18. binary_collapse_loses_soundness_compression_or_certainty
def binary_collapse_loses_soundness_compression_or_certainty_wen_stmt : Prop :=
  ∀ f : DaoliKernelExport.CollapseMap,
    DAnd (DaoliKernelExport.Exists.{1} DaoliKernelExport.TriState (fun s₁ =>
            DaoliKernelExport.Exists.{1} DaoliKernelExport.TriState (fun s₂ =>
              DAnd (DEq.{1} DaoliKernelExport.TriState s₁ s₂ → DFalse)
                   (DEq.{1} DaoliKernelExport.BinaryChoice (f.map s₁) (f.map s₂)))))
         (DOr (DEq.{1} DaoliKernelExport.BinaryChoice (f.map .preserved) .drop)
           (DOr (DEq.{1} DaoliKernelExport.BinaryChoice (f.map .needsGuidance) .drop)
             (DOr (DEq.{1} DaoliKernelExport.BinaryChoice (f.map .safelyOmitted) .keep)
                  (DEq.{1} DaoliKernelExport.BinaryChoice (f.map .preserved) (f.map .needsGuidance)))))

def binary_collapse_loses_soundness_compression_or_certainty_becoming_stmt : Prop :=
  ∀ f : DaoliGrammar.FiniteBasisRefinement.CollapseMap,
    (∃ s₁ s₂ : DaoliGrammar.FiniteBasisRefinement.TriState, s₁ ≠ s₂ ∧ f.map s₁ = f.map s₂) ∧
    (f.map .preserved = .drop ∨
     f.map .needsGuidance = .drop ∨
     f.map .safelyOmitted = .keep ∨
     f.map .preserved = f.map .needsGuidance)

theorem binary_collapse_loses_soundness_compression_or_certainty_wen_witness :
    binary_collapse_loses_soundness_compression_or_certainty_wen_stmt :=
  DaoliKernelExport.binary_collapse_loses_soundness_compression_or_certainty

theorem binary_collapse_loses_soundness_compression_or_certainty_becoming_witness :
    binary_collapse_loses_soundness_compression_or_certainty_becoming_stmt :=
  DaoliGrammar.FiniteBasisRefinement.binary_collapse_loses_soundness_compression_or_certainty

theorem binary_collapse_loses_soundness_compression_or_certainty_equiv :
    binary_collapse_loses_soundness_compression_or_certainty_wen_stmt ↔
    binary_collapse_loses_soundness_compression_or_certainty_becoming_stmt := by
  constructor
  · intro h f
    have ⟨hCol, hDisj⟩ := (fbr_dand_iff_and _ _).mp (h (fbr_collapseFromLean f))
    refine ⟨?_, ?_⟩
    · have ⟨s₁, hs₁⟩ := (fbr_dexists_iff_exists _).mp hCol
      have ⟨s₂, hs₂⟩ := (fbr_dexists_iff_exists _).mp hs₁
      have ⟨hNe, hEq⟩ := (fbr_dand_iff_and _ _).mp hs₂
      refine ⟨fbr_triToLean s₁, fbr_triToLean s₂, fun hl => ?_, ?_⟩
      · have e := congrArg fbr_triFromLean hl; rw [fbr_triFromTo, fbr_triFromTo] at e
        exact ((fbr_dnot_iff_not _).mp hNe) ((fbr_deq_iff_eq _ _).mpr e)
      · have e := congrArg fbr_binToLean ((fbr_deq_iff_eq _ _).mp hEq)
        dsimp only [fbr_collapseFromLean, DaoliKernelExport.CollapseMap.map] at e
        rw [fbr_binToFrom, fbr_binToFrom] at e; exact e
    · match (fbr_dor_iff_or _ _).mp hDisj with
      | Or.inl h1 =>
        have e := congrArg fbr_binToLean ((fbr_deq_iff_eq _ _).mp h1)
        dsimp only [fbr_collapseFromLean, DaoliKernelExport.CollapseMap.map] at e
        rw [fbr_binToFrom] at e
        have hd : fbr_binToLean DaoliKernelExport.BinaryChoice.drop = .drop := rfl
        rw [hd] at e; exact Or.inl e
      | Or.inr r1 =>
        match (fbr_dor_iff_or _ _).mp r1 with
        | Or.inl h2 =>
          have e := congrArg fbr_binToLean ((fbr_deq_iff_eq _ _).mp h2)
          dsimp only [fbr_collapseFromLean, DaoliKernelExport.CollapseMap.map] at e
          rw [fbr_binToFrom] at e
          have hd : fbr_binToLean DaoliKernelExport.BinaryChoice.drop = .drop := rfl
          rw [hd] at e; exact Or.inr (Or.inl e)
        | Or.inr r2 =>
          match (fbr_dor_iff_or _ _).mp r2 with
          | Or.inl h3 =>
            have e := congrArg fbr_binToLean ((fbr_deq_iff_eq _ _).mp h3)
            dsimp only [fbr_collapseFromLean, DaoliKernelExport.CollapseMap.map] at e
            rw [fbr_binToFrom] at e
            have hk : fbr_binToLean DaoliKernelExport.BinaryChoice.keep = .keep := rfl
            rw [hk] at e; exact Or.inr (Or.inr (Or.inl e))
          | Or.inr h4 =>
            have e := congrArg fbr_binToLean ((fbr_deq_iff_eq _ _).mp h4)
            dsimp only [fbr_collapseFromLean, DaoliKernelExport.CollapseMap.map] at e
            rw [fbr_binToFrom, fbr_binToFrom] at e; exact Or.inr (Or.inr (Or.inr e))
  · intro h f
    have ⟨⟨s₁, s₂, hNe, hEq⟩, hDisj⟩ := h (fbr_collapseToLean f)
    refine (fbr_dand_iff_and _ _).mpr ⟨?_, ?_⟩
    · refine (fbr_dexists_iff_exists _).mpr ⟨fbr_triFromLean s₁, (fbr_dexists_iff_exists _).mpr
        ⟨fbr_triFromLean s₂, (fbr_dand_iff_and _ _).mpr ⟨(fbr_dnot_iff_not _).mpr fun hd => ?_, ?_⟩⟩⟩
      · have e := congrArg fbr_triToLean ((fbr_deq_iff_eq _ _).mp hd)
        rw [fbr_triToFrom, fbr_triToFrom] at e; exact hNe e
      · have e := congrArg fbr_binFromLean hEq
        dsimp only [fbr_collapseToLean] at e
        rw [fbr_binFromTo, fbr_binFromTo] at e
        exact (fbr_deq_iff_eq _ _).mpr e
    · match hDisj with
      | Or.inl h1 =>
        have e := congrArg fbr_binFromLean h1
        dsimp only [fbr_collapseToLean] at e
        rw [fbr_binFromTo] at e
        have hd : fbr_binFromLean DaoliGrammar.FiniteBasisRefinement.BinaryChoice.drop = .drop := rfl
        rw [hd] at e
        exact (fbr_dor_iff_or _ _).mpr (Or.inl ((fbr_deq_iff_eq _ _).mpr e))
      | Or.inr (Or.inl h2) =>
        have e := congrArg fbr_binFromLean h2
        dsimp only [fbr_collapseToLean] at e
        rw [fbr_binFromTo] at e
        have hd : fbr_binFromLean DaoliGrammar.FiniteBasisRefinement.BinaryChoice.drop = .drop := rfl
        rw [hd] at e
        exact (fbr_dor_iff_or _ _).mpr (Or.inr ((fbr_dor_iff_or _ _).mpr (Or.inl ((fbr_deq_iff_eq _ _).mpr e))))
      | Or.inr (Or.inr (Or.inl h3)) =>
        have e := congrArg fbr_binFromLean h3
        dsimp only [fbr_collapseToLean] at e
        rw [fbr_binFromTo] at e
        have hk : fbr_binFromLean DaoliGrammar.FiniteBasisRefinement.BinaryChoice.keep = .keep := rfl
        rw [hk] at e
        exact (fbr_dor_iff_or _ _).mpr (Or.inr ((fbr_dor_iff_or _ _).mpr (Or.inr ((fbr_dor_iff_or _ _).mpr (Or.inl ((fbr_deq_iff_eq _ _).mpr e))))))
      | Or.inr (Or.inr (Or.inr h4)) =>
        have e := congrArg fbr_binFromLean h4
        dsimp only [fbr_collapseToLean] at e
        rw [fbr_binFromTo, fbr_binFromTo] at e
        exact (fbr_dor_iff_or _ _).mpr (Or.inr ((fbr_dor_iff_or _ _).mpr (Or.inr ((fbr_dor_iff_or _ _).mpr (Or.inr ((fbr_deq_iff_eq _ _).mpr e))))))

-- 19. underspecified_known_glyphs_require_guidance
def underspecified_known_glyphs_require_guidance_wen_stmt : Prop :=
  DAnd (DaoliKernelExport.SpanB0 DaoliKernelExport.zhuaBareTerm)
    (DAnd (DaoliKernelExport.SpanB0 DaoliKernelExport.zhuaSlottedTerm)
      (DAnd (DEq.{1} DBool (DaoliKernelExport.b0WithoutPrim .bTi DaoliKernelExport.zhuaBareTerm) .btrue)
        (DAnd (DaoliKernelExport.FiberSplitInScope.{0, 0} DaoliKernelExport.ZhuaScene DaoliKernelExport.Unit DaoliKernelExport.zhuaBareSurface DaoliKernelExport.zhuaStable)
          (DAnd (∀ clf : DaoliKernelExport.ZhuaScene → Prop,
                  DaoliKernelExport.Closed.{0} DaoliKernelExport.ZhuaScene
                    (fun x y => DEq.{1} DaoliKernelExport.Unit (DaoliKernelExport.zhuaBareSurface x) (DaoliKernelExport.zhuaBareSurface y)) clf →
                  DAnd (∀ x, DaoliKernelExport.zhuaStable x → clf x)
                       (∀ x, clf x → DaoliKernelExport.zhuaStable x) → DFalse)
            (DAnd (DaoliKernelExport.SoundState.{0, 0} DaoliKernelExport.ZhuaScene DaoliKernelExport.Unit DaoliKernelExport.zhuaBareSurface DaoliKernelExport.zhuaStable .safelyOmitted → DFalse)
                  (∀ st : DaoliKernelExport.TriState,
                    (DEq.{1} DaoliKernelExport.TriState st .preserved → DFalse) →
                    DaoliKernelExport.SoundState.{0, 0} DaoliKernelExport.ZhuaScene DaoliKernelExport.Unit DaoliKernelExport.zhuaBareSurface DaoliKernelExport.zhuaStable st →
                    DEq.{1} DaoliKernelExport.TriState st .needsGuidance))))))

def underspecified_known_glyphs_require_guidance_becoming_stmt : Prop :=
  DaoliGrammar.FiniteBasisRefinement.SpanB0 DaoliGrammar.FiniteBasisRefinement.zhuaBareTerm ∧
  DaoliGrammar.FiniteBasisRefinement.SpanB0 DaoliGrammar.FiniteBasisRefinement.zhuaSlottedTerm ∧
  DaoliGrammar.FiniteBasisRefinement.zhuaBareTerm.withoutPrim .bTi = true ∧
  DaoliGrammar.FiniteBasisRefinement.FiberSplitInScope DaoliGrammar.FiniteBasisRefinement.zhuaBareSurface DaoliGrammar.FiniteBasisRefinement.zhuaStable ∧
  (∀ clf : DaoliGrammar.FiniteBasisRefinement.ZhuaScene → Prop,
    Becoming.Kernel.Modal.Closed (fun x y => DaoliGrammar.FiniteBasisRefinement.zhuaBareSurface x = DaoliGrammar.FiniteBasisRefinement.zhuaBareSurface y) clf →
    ¬ ((∀ x, DaoliGrammar.FiniteBasisRefinement.zhuaStable x → clf x) ∧
       (∀ x, clf x → DaoliGrammar.FiniteBasisRefinement.zhuaStable x))) ∧
  ¬ DaoliGrammar.FiniteBasisRefinement.SoundState DaoliGrammar.FiniteBasisRefinement.zhuaBareSurface DaoliGrammar.FiniteBasisRefinement.zhuaStable .safelyOmitted ∧
  ∀ st : DaoliGrammar.FiniteBasisRefinement.TriState,
    st ≠ .preserved →
    DaoliGrammar.FiniteBasisRefinement.SoundState DaoliGrammar.FiniteBasisRefinement.zhuaBareSurface DaoliGrammar.FiniteBasisRefinement.zhuaStable st →
    st = .needsGuidance

theorem underspecified_known_glyphs_require_guidance_wen_witness :
    underspecified_known_glyphs_require_guidance_wen_stmt :=
  DaoliKernelExport.underspecified_known_glyphs_require_guidance

theorem underspecified_known_glyphs_require_guidance_becoming_witness :
    underspecified_known_glyphs_require_guidance_becoming_stmt :=
  DaoliGrammar.FiniteBasisRefinement.underspecified_known_glyphs_require_guidance

theorem underspecified_known_glyphs_require_guidance_equiv :
    underspecified_known_glyphs_require_guidance_wen_stmt ↔
    underspecified_known_glyphs_require_guidance_becoming_stmt := by
  constructor
  · intro h
    have ⟨hBare, r1⟩ := (fbr_dand_iff_and _ _).mp h
    have ⟨hSlot, r2⟩ := (fbr_dand_iff_and _ _).mp r1
    have ⟨hNoTi, r3⟩ := (fbr_dand_iff_and _ _).mp r2
    have ⟨hSp, r4⟩ := (fbr_dand_iff_and _ _).mp r3
    have ⟨hClf, r5⟩ := (fbr_dand_iff_and _ _).mp r4
    have ⟨hNS, hG⟩ := (fbr_dand_iff_and _ _).mp r5
    refine ⟨(fbr_spanB0_iff _).mp hBare, (fbr_spanB0_iff _).mp hSlot, ?_, ?_, ?_, ?_, ?_⟩
    · have e := congrArg fbr_boolOfDb ((fbr_deq_iff_eq _ _).mp hNoTi)
      rw [fbr_withoutPrim_comm] at e; exact e
    · have ⟨x, hxEx⟩ := (fbr_dexists_iff_exists _).mp hSp
      have ⟨y, hy⟩ := (fbr_dexists_iff_exists _).mp hxEx
      have ⟨_, hRest⟩ := (fbr_dand_iff_and _ _).mp hy
      have ⟨hx, hny⟩ := (fbr_dand_iff_and _ _).mp hRest
      exact ⟨fbr_zhuaToLean x, fbr_zhuaToLean y, rfl,
        (fbr_zhuaStable_iff x).mp hx, fun h' => ((fbr_dnot_iff_not _).mp hny) ((fbr_zhuaStable_iff y).mpr h')⟩
    · intro clf hClosed ⟨h1, h2⟩
      let dclf : DaoliKernelExport.ZhuaScene → Prop := fun z => clf (fbr_zhuaToLean z)
      have hdClosed : DaoliKernelExport.Closed.{0} DaoliKernelExport.ZhuaScene
          (fun x y => DEq.{1} DaoliKernelExport.Unit (DaoliKernelExport.zhuaBareSurface x) (DaoliKernelExport.zhuaBareSurface y)) dclf :=
        fun x hx y _ => hClosed _ hx _ rfl
      have hBoth : DAnd (∀ x, DaoliKernelExport.zhuaStable x → dclf x) (∀ x, dclf x → DaoliKernelExport.zhuaStable x) :=
        (fbr_dand_iff_and _ _).mpr
          ⟨fun z hz => h1 _ ((fbr_zhuaStable_iff z).mp hz),
           fun z hz => (fbr_zhuaStable_iff z).mpr (h2 _ hz)⟩
      exact (fbr_dnot_iff_not _).mp (hClf dclf hdClosed) hBoth
    · intro hConst
      have hdConst : DaoliKernelExport.SoundState.{0, 0} DaoliKernelExport.ZhuaScene DaoliKernelExport.Unit DaoliKernelExport.zhuaBareSurface DaoliKernelExport.zhuaStable .safelyOmitted :=
        fun x y _ =>
          let iff1 := hConst (fbr_zhuaToLean x) (fbr_zhuaToLean y) rfl
          (fbr_dand_iff_and _ _).mpr
            ⟨fun hx => (fbr_zhuaStable_iff y).mpr (iff1.mp ((fbr_zhuaStable_iff x).mp hx)),
             fun hy => (fbr_zhuaStable_iff x).mpr (iff1.mpr ((fbr_zhuaStable_iff y).mp hy))⟩
      exact (fbr_dnot_iff_not _).mp hNS hdConst
    · intro st hNP hSound
      have hNP' : DEq.{1} DaoliKernelExport.TriState (fbr_triFromLean st) .preserved → DFalse :=
        (fbr_dnot_iff_not _).mpr fun hd => hNP (by
          have e := congrArg fbr_triToLean ((fbr_deq_iff_eq _ _).mp hd); rw [fbr_triToFrom] at e; exact e)
      have hSound' : DaoliKernelExport.SoundState.{0, 0} DaoliKernelExport.ZhuaScene DaoliKernelExport.Unit DaoliKernelExport.zhuaBareSurface DaoliKernelExport.zhuaStable (fbr_triFromLean st) := by
        cases st
        · exact DTrue.intro
        · intro x y _
          have iff1 := hSound (fbr_zhuaToLean x) (fbr_zhuaToLean y) rfl
          exact (fbr_dand_iff_and _ _).mpr
            ⟨fun hx => (fbr_zhuaStable_iff y).mpr (iff1.mp ((fbr_zhuaStable_iff x).mp hx)),
             fun hy => (fbr_zhuaStable_iff x).mpr (iff1.mpr ((fbr_zhuaStable_iff y).mp hy))⟩
        · exact DTrue.intro
      have e := congrArg fbr_triToLean ((fbr_deq_iff_eq _ _).mp (hG (fbr_triFromLean st) hNP' hSound'))
      rw [fbr_triToFrom] at e; exact e
  · intro ⟨hBare, hSlot, hNoTi, hSp, hClf, hNS, hG⟩
    refine (fbr_dand_iff_and _ _).mpr ⟨(fbr_spanB0_iff _).mpr hBare,
      (fbr_dand_iff_and _ _).mpr ⟨(fbr_spanB0_iff _).mpr hSlot,
        (fbr_dand_iff_and _ _).mpr ⟨?_,
          (fbr_dand_iff_and _ _).mpr ⟨?_,
            (fbr_dand_iff_and _ _).mpr ⟨?_,
              (fbr_dand_iff_and _ _).mpr ⟨?_, ?_⟩⟩⟩⟩⟩⟩
    · have h1 := fbr_withoutPrim_comm .bTi DaoliKernelExport.zhuaBareTerm
      change fbr_boolOfDb (DaoliKernelExport.b0WithoutPrim .bTi DaoliKernelExport.zhuaBareTerm) =
        DaoliGrammar.FiniteBasisRefinement.B0Term.withoutPrim .bTi DaoliGrammar.FiniteBasisRefinement.zhuaBareTerm at h1
      rw [← h1] at hNoTi
      have e := congrArg fbr_dbOfBool hNoTi; rw [fbr_dbOfBool_boolOfDb] at e
      exact (fbr_deq_iff_eq _ _).mpr e
    · have ⟨x, y, _, hx, hny⟩ := hSp
      exact (fbr_dexists_iff_exists _).mpr ⟨fbr_zhuaFromLean x, (fbr_dexists_iff_exists _).mpr
        ⟨fbr_zhuaFromLean y, (fbr_dand_iff_and _ _).mpr ⟨DEq.refl,
          (fbr_dand_iff_and _ _).mpr ⟨(fbr_zhuaStable_iff_from x).mp hx,
            (fbr_dnot_iff_not _).mpr fun hy => hny ((fbr_zhuaStable_iff_from y).mpr hy)⟩⟩⟩⟩
    · intro dclf hdClosed hBoth
      let lclf : DaoliGrammar.FiniteBasisRefinement.ZhuaScene → Prop := fun z => dclf (fbr_zhuaFromLean z)
      have hlClosed : Becoming.Kernel.Modal.Closed
          (fun x y => DaoliGrammar.FiniteBasisRefinement.zhuaBareSurface x = DaoliGrammar.FiniteBasisRefinement.zhuaBareSurface y) lclf :=
        fun x hx y _ => hdClosed _ hx _ DEq.refl
      have ⟨h1, h2⟩ := (fbr_dand_iff_and _ _).mp hBoth
      exact False.elim (hClf lclf hlClosed
        ⟨fun z hz => h1 _ ((fbr_zhuaStable_iff_from z).mp hz),
         fun z hz => (fbr_zhuaStable_iff_from z).mpr (h2 _ hz)⟩)
    · intro hdConst
      have hlConst : DaoliGrammar.FiniteBasisRefinement.SoundState DaoliGrammar.FiniteBasisRefinement.zhuaBareSurface DaoliGrammar.FiniteBasisRefinement.zhuaStable .safelyOmitted :=
        fun x y _ =>
          let iff1 := (fbr_dand_iff_and _ _).mp (hdConst (fbr_zhuaFromLean x) (fbr_zhuaFromLean y) DEq.refl)
          ⟨fun hx => (fbr_zhuaStable_iff_from y).mpr (iff1.1 ((fbr_zhuaStable_iff_from x).mp hx)),
           fun hy => (fbr_zhuaStable_iff_from x).mpr (iff1.2 ((fbr_zhuaStable_iff_from y).mp hy))⟩
      exact False.elim (hNS hlConst)
    · intro st hNP hSound
      have hNP' : fbr_triToLean st ≠ .preserved := fun hl => ((fbr_dnot_iff_not _).mp hNP) ((fbr_deq_iff_eq _ _).mpr (by
        have e := congrArg fbr_triFromLean hl; rw [fbr_triFromTo] at e; exact e))
      have hSound' : DaoliGrammar.FiniteBasisRefinement.SoundState DaoliGrammar.FiniteBasisRefinement.zhuaBareSurface DaoliGrammar.FiniteBasisRefinement.zhuaStable (fbr_triToLean st) := by
        cases st
        · exact trivial
        · intro x y _
          have iff1 := (fbr_dand_iff_and _ _).mp (hSound (fbr_zhuaFromLean x) (fbr_zhuaFromLean y) DEq.refl)
          exact ⟨fun hx => (fbr_zhuaStable_iff_from y).mpr (iff1.1 ((fbr_zhuaStable_iff_from x).mp hx)),
                 fun hy => (fbr_zhuaStable_iff_from x).mpr (iff1.2 ((fbr_zhuaStable_iff_from y).mp hy))⟩
        · exact trivial
      have e := congrArg fbr_triFromLean (hG (fbr_triToLean st) hNP' hSound')
      rw [fbr_triFromTo] at e
      exact (fbr_deq_iff_eq _ _).mpr e

-- ============================================================================
-- 3. SituationShiftInvalidation (Theorems 20–24)
-- ============================================================================

-- 20. situation_shift_elevates_omitted_to_guidance
def situation_shift_elevates_omitted_to_guidance_wen_stmt : Prop :=
  DAnd (∀ (S : Type u) (O O₂ : Type v) (g : DaoliKernelExport.ScopeGuard.{u, v} S O)
          (target : DaoliKernelExport.ShiftTarget.{u, v} S O₂ (DaoliKernelExport.guardCond.{u, v} S O g)),
          DEq.{1} DaoliKernelExport.TriState (DaoliKernelExport.guardState.{u, v} S O g) .safelyOmitted →
          DaoliKernelExport.targetInvIsNone.{u, v} S O₂ (DaoliKernelExport.guardCond.{u, v} S O g) target →
          DEq.{1} DaoliKernelExport.TriState (DaoliKernelExport.revalidateOnShift.{u, v} S O O₂ g target) .needsGuidance)
    (DAnd (∀ (S : Type u) (O O₂ : Type v) (g : DaoliKernelExport.ScopeGuard.{u, v} S O)
            (target : DaoliKernelExport.ShiftTarget.{u, v} S O₂ (DaoliKernelExport.guardCond.{u, v} S O g)),
            DEq.{1} DaoliKernelExport.TriState (DaoliKernelExport.guardState.{u, v} S O g) .safelyOmitted →
            DaoliKernelExport.FiberSplitInScope.{u, v} S O₂ (DaoliKernelExport.targetObs.{u, v} S O₂ (DaoliKernelExport.guardCond.{u, v} S O g) target) (DaoliKernelExport.guardCond.{u, v} S O g) →
            DEq.{1} DaoliKernelExport.TriState (DaoliKernelExport.revalidateOnShift.{u, v} S O O₂ g target) .needsGuidance)
      (DAnd (DaoliKernelExport.Exists.{(max 0 0) + 1} (DaoliKernelExport.ScopeGuard.{0, 0} DaoliKernelExport.ZhuaScene DBool) (fun g =>
              DaoliKernelExport.Exists.{(max 0 0) + 1} (DaoliKernelExport.ShiftTarget.{0, 0} DaoliKernelExport.ZhuaScene DBool (DaoliKernelExport.guardCond.{0, 0} DaoliKernelExport.ZhuaScene DBool g)) (fun target =>
                DAnd (DEq.{1} DaoliKernelExport.TriState (DaoliKernelExport.guardState.{0, 0} DaoliKernelExport.ZhuaScene DBool g) .safelyOmitted)
                  (DAnd (DaoliKernelExport.FiberSplitInScope.{0, 0} DaoliKernelExport.ZhuaScene DBool (DaoliKernelExport.targetObs.{0, 0} DaoliKernelExport.ZhuaScene DBool (DaoliKernelExport.guardCond.{0, 0} DaoliKernelExport.ZhuaScene DBool g) target) (DaoliKernelExport.guardCond.{0, 0} DaoliKernelExport.ZhuaScene DBool g))
                        (DEq.{1} DaoliKernelExport.TriState (DaoliKernelExport.revalidateOnShift.{0, 0} DaoliKernelExport.ZhuaScene DBool DBool g target) .needsGuidance)))))
            (DaoliKernelExport.Exists.{(max 0 0) + 1} (DaoliKernelExport.ScopeGuard.{0, 0} DaoliKernelExport.ZhuaScene DaoliKernelExport.Unit) (fun gBare =>
              DAnd (DEq.{1} DaoliKernelExport.TriState (DaoliKernelExport.guardState.{0, 0} DaoliKernelExport.ZhuaScene DaoliKernelExport.Unit gBare) .needsGuidance)
                   (DaoliKernelExport.FiberSplitInScope.{0, 0} DaoliKernelExport.ZhuaScene DaoliKernelExport.Unit (DaoliKernelExport.guardObs.{0, 0} DaoliKernelExport.ZhuaScene DaoliKernelExport.Unit gBare) (DaoliKernelExport.guardCond.{0, 0} DaoliKernelExport.ZhuaScene DaoliKernelExport.Unit gBare))))))

def situation_shift_elevates_omitted_to_guidance_becoming_stmt : Prop :=
  (∀ {S : Type u} {O O' : Type v} (g : DaoliGrammar.FiniteBasisRefinement.ScopeGuard S O)
    (target : @DaoliGrammar.FiniteBasisRefinement.ShiftTarget S O' g.cond),
    g.state = .safelyOmitted → target.invariance? = none →
    DaoliGrammar.FiniteBasisRefinement.revalidateOnShift g target = .needsGuidance) ∧
  (∀ {S : Type u} {O O' : Type v} (g : DaoliGrammar.FiniteBasisRefinement.ScopeGuard S O)
    (target : @DaoliGrammar.FiniteBasisRefinement.ShiftTarget S O' g.cond),
    g.state = .safelyOmitted → DaoliGrammar.FiniteBasisRefinement.FiberSplitInScope target.obs' g.cond →
    DaoliGrammar.FiniteBasisRefinement.revalidateOnShift g target = .needsGuidance) ∧
  (∃ (g : DaoliGrammar.FiniteBasisRefinement.ScopeGuard DaoliGrammar.FiniteBasisRefinement.ZhuaScene Bool)
     (target : @DaoliGrammar.FiniteBasisRefinement.ShiftTarget DaoliGrammar.FiniteBasisRefinement.ZhuaScene Bool g.cond),
    g.state = .safelyOmitted ∧
    DaoliGrammar.FiniteBasisRefinement.FiberSplitInScope target.obs' g.cond ∧
    DaoliGrammar.FiniteBasisRefinement.revalidateOnShift g target = .needsGuidance) ∧
  (∃ (gBare : DaoliGrammar.FiniteBasisRefinement.ScopeGuard DaoliGrammar.FiniteBasisRefinement.ZhuaScene _root_.Unit),
    gBare.state = .needsGuidance ∧ DaoliGrammar.FiniteBasisRefinement.FiberSplitInScope gBare.baseObs gBare.cond)

theorem situation_shift_elevates_omitted_to_guidance_wen_witness :
    situation_shift_elevates_omitted_to_guidance_wen_stmt.{u, v} :=
  @DaoliKernelExport.situation_shift_elevates_omitted_to_guidance.{u, v}

theorem situation_shift_elevates_omitted_to_guidance_becoming_witness :
    situation_shift_elevates_omitted_to_guidance_becoming_stmt.{u, v} :=
  @DaoliGrammar.FiniteBasisRefinement.situation_shift_elevates_omitted_to_guidance.{u, v}

theorem situation_shift_elevates_omitted_to_guidance_equiv :
    situation_shift_elevates_omitted_to_guidance_wen_stmt.{u, v} ↔
    situation_shift_elevates_omitted_to_guidance_becoming_stmt.{u, v} := by
  constructor
  · intro h
    have ⟨h1, r1⟩ := (fbr_dand_iff_and _ _).mp h
    have ⟨h2, r2⟩ := (fbr_dand_iff_and _ _).mp r1
    have ⟨h3, h4⟩ := (fbr_dand_iff_and _ _).mp r2
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro S O O' g target hOmit hNone
      have hNone' : DaoliKernelExport.targetInvIsNone.{u, v} S O' (DaoliKernelExport.guardCond.{u, v} S O (fbr_guardFromLean g)) (fbr_targetFromLean target) := by
        cases target with
        | mk o inv =>
          cases inv with
          | none => exact DTrue.intro
          | some _ => dsimp only at hNone; cases hNone
      have hOmit' : DEq.{1} DaoliKernelExport.TriState (DaoliKernelExport.guardState.{u, v} S O (fbr_guardFromLean g)) .safelyOmitted :=
        (fbr_deq_iff_eq _ _).mpr (congrArg fbr_triFromLean hOmit)
      have res := (fbr_deq_iff_eq _ _).mp (h1 S O O' (fbr_guardFromLean g) (fbr_targetFromLean target) hOmit' hNone')
      rw [← fbr_revalidate_fromLean g target] at res
      have e := congrArg fbr_triToLean res; rw [fbr_triToFrom] at e; exact e
    · intro S O O' g target hOmit hSplit
      have hOmit' : DEq.{1} DaoliKernelExport.TriState (DaoliKernelExport.guardState.{u, v} S O (fbr_guardFromLean g)) .safelyOmitted :=
        (fbr_deq_iff_eq _ _).mpr (congrArg fbr_triFromLean hOmit)
      have hSplit' : DaoliKernelExport.FiberSplitInScope.{u, v} S O' (DaoliKernelExport.targetObs.{u, v} S O' (DaoliKernelExport.guardCond.{u, v} S O (fbr_guardFromLean g)) (fbr_targetFromLean target)) (DaoliKernelExport.guardCond.{u, v} S O (fbr_guardFromLean g)) :=
        (fbr_fiberSplit_iff target.obs' g.cond).mpr hSplit
      have res := (fbr_deq_iff_eq _ _).mp (h2 S O O' (fbr_guardFromLean g) (fbr_targetFromLean target) hOmit' hSplit')
      rw [← fbr_revalidate_fromLean g target] at res
      have e := congrArg fbr_triToLean res; rw [fbr_triToFrom] at e; exact e
    · have ⟨g, hgEx⟩ := (fbr_dexists_iff_exists _).mp h3
      have ⟨target, ht⟩ := (fbr_dexists_iff_exists _).mp hgEx
      have ⟨hOmit, r'⟩ := (fbr_dand_iff_and _ _).mp ht
      have ⟨hSplit, hRev⟩ := (fbr_dand_iff_and _ _).mp r'
      let gL : DaoliGrammar.FiniteBasisRefinement.ScopeGuard DaoliGrammar.FiniteBasisRefinement.ZhuaScene Bool :=
        { cond := fun z => DaoliKernelExport.guardCond.{0, 0} DaoliKernelExport.ZhuaScene DBool g (fbr_zhuaFromLean z)
          baseObs := fun z => fbr_boolOfDb (DaoliKernelExport.guardObs.{0, 0} DaoliKernelExport.ZhuaScene DBool g (fbr_zhuaFromLean z))
          state := fbr_triToLean (DaoliKernelExport.guardState.{0, 0} DaoliKernelExport.ZhuaScene DBool g)
          baseConst := fun hs x y hObs => by
            have hd := (fbr_guardToLean g).baseConst hs (fbr_zhuaFromLean x) (fbr_zhuaFromLean y) (by
              have e := congrArg fbr_dbOfBool hObs; rw [fbr_dbOfBool_boolOfDb, fbr_dbOfBool_boolOfDb] at e; exact e)
            exact hd }
      let tL : @DaoliGrammar.FiniteBasisRefinement.ShiftTarget DaoliGrammar.FiniteBasisRefinement.ZhuaScene Bool gL.cond :=
        match target with
        | .mk o inv =>
          { obs' := fun z => fbr_boolOfDb (o (fbr_zhuaFromLean z))
            invariance? :=
              match inv with
              | .none => .none
              | .some (.up f) => .some (PLift.up (fun x y hObs =>
                  let hp := (fbr_dand_iff_and _ _).mp (f
                    (fbr_zhuaFromLean x) (fbr_zhuaFromLean y) ((fbr_deq_iff_eq _ _).mpr (by
                      have e := congrArg fbr_dbOfBool hObs; rw [fbr_dbOfBool_boolOfDb, fbr_dbOfBool_boolOfDb] at e; exact e)))
                  ⟨hp.1, hp.2⟩)) }
      refine ⟨gL, tL, congrArg fbr_triToLean ((fbr_deq_iff_eq _ _).mp hOmit), ?_, ?_⟩
      · have ⟨x, hxEx⟩ := (fbr_dexists_iff_exists _).mp hSplit
        have ⟨y, hy⟩ := (fbr_dexists_iff_exists _).mp hxEx
        have ⟨hObs, hR⟩ := (fbr_dand_iff_and _ _).mp hy
        have ⟨hx, hny⟩ := (fbr_dand_iff_and _ _).mp hR
        refine ⟨fbr_zhuaToLean x, fbr_zhuaToLean y, ?_, ?_, ?_⟩
        · cases target with | mk o inv =>
            dsimp only [tL, DaoliKernelExport.targetObs]
            rw [fbr_zhuaFromTo, fbr_zhuaFromTo]
            exact congrArg fbr_boolOfDb ((fbr_deq_iff_eq _ _).mp hObs)
        · dsimp only [gL]; rw [fbr_zhuaFromTo]; exact hx
        · dsimp only [gL]; rw [fbr_zhuaFromTo]; exact (fbr_dnot_iff_not _).mp hny
      · have hRevEq : fbr_triToLean (DaoliKernelExport.revalidateOnShift.{0, 0} DaoliKernelExport.ZhuaScene DBool DBool g target) =
            DaoliGrammar.FiniteBasisRefinement.revalidateOnShift gL tL := by
          cases g with | mk c b st bc => cases target with | mk o inv => cases st <;> cases inv <;> rfl
        rw [← hRevEq]
        exact congrArg fbr_triToLean ((fbr_deq_iff_eq _ _).mp hRev)
    · have ⟨gBare, hb⟩ := (fbr_dexists_iff_exists _).mp h4
      have ⟨hSt, hSplit⟩ := (fbr_dand_iff_and _ _).mp hb
      let gBL : DaoliGrammar.FiniteBasisRefinement.ScopeGuard DaoliGrammar.FiniteBasisRefinement.ZhuaScene _root_.Unit :=
        { cond := fun z => DaoliKernelExport.guardCond.{0, 0} DaoliKernelExport.ZhuaScene DaoliKernelExport.Unit gBare (fbr_zhuaFromLean z)
          baseObs := fun z => fbr_unitToLean (DaoliKernelExport.guardObs.{0, 0} DaoliKernelExport.ZhuaScene DaoliKernelExport.Unit gBare (fbr_zhuaFromLean z))
          state := fbr_triToLean (DaoliKernelExport.guardState.{0, 0} DaoliKernelExport.ZhuaScene DaoliKernelExport.Unit gBare)
          baseConst := fun hs x y _ =>
            (fbr_guardToLean gBare).baseConst hs (fbr_zhuaFromLean x) (fbr_zhuaFromLean y) (by
              cases DaoliKernelExport.guardObs.{0, 0} DaoliKernelExport.ZhuaScene DaoliKernelExport.Unit gBare (fbr_zhuaFromLean x); cases DaoliKernelExport.guardObs.{0, 0} DaoliKernelExport.ZhuaScene DaoliKernelExport.Unit gBare (fbr_zhuaFromLean y); rfl) }
      have ⟨x, hxEx⟩ := (fbr_dexists_iff_exists _).mp hSplit
      have ⟨y, hy⟩ := (fbr_dexists_iff_exists _).mp hxEx
      have ⟨_, hR⟩ := (fbr_dand_iff_and _ _).mp hy
      have ⟨hx, hny⟩ := (fbr_dand_iff_and _ _).mp hR
      refine ⟨gBL, congrArg fbr_triToLean ((fbr_deq_iff_eq _ _).mp hSt),
        fbr_zhuaToLean x, fbr_zhuaToLean y, rfl, ?_, ?_⟩
      · dsimp only [gBL]; rw [fbr_zhuaFromTo]; exact hx
      · dsimp only [gBL]; rw [fbr_zhuaFromTo]; exact (fbr_dnot_iff_not _).mp hny
  · intro ⟨h1, h2, h3, h4⟩
    refine (fbr_dand_iff_and _ _).mpr ⟨?_, (fbr_dand_iff_and _ _).mpr ⟨?_, (fbr_dand_iff_and _ _).mpr ⟨?_, ?_⟩⟩⟩
    · intro S O O₂ g target hOmit hNone
      have hNone' : (fbr_targetToLeanAny g target).invariance? = none := by
        cases target with | mk o inv => cases inv; rfl; exact False.elim (DFalse.rec (fun _ => False) hNone)
      have hOmit' : (fbr_guardToLean g).state = .safelyOmitted :=
        congrArg fbr_triToLean ((fbr_deq_iff_eq _ _).mp hOmit)
      have res := congrArg fbr_triFromLean (h1 (fbr_guardToLean g) (fbr_targetToLeanAny g target) hOmit' hNone')
      rw [← fbr_revalidate_toLean g target, fbr_triFromTo] at res
      exact (fbr_deq_iff_eq _ _).mpr res
    · intro S O O₂ g target hOmit hSplit
      have hOmit' : (fbr_guardToLean g).state = .safelyOmitted :=
        congrArg fbr_triToLean ((fbr_deq_iff_eq _ _).mp hOmit)
      have hSplit' : DaoliGrammar.FiniteBasisRefinement.FiberSplitInScope (fbr_targetToLeanAny g target).obs' (fbr_guardToLean g).cond := by
        cases target with | mk o inv => exact (fbr_fiberSplit_iff o (DaoliKernelExport.guardCond.{u, v} S O g)).mp hSplit
      have res := congrArg fbr_triFromLean (h2 (fbr_guardToLean g) (fbr_targetToLeanAny g target) hOmit' hSplit')
      rw [← fbr_revalidate_toLean g target, fbr_triFromTo] at res
      exact (fbr_deq_iff_eq _ _).mpr res
    · have ⟨g, target, hOmit, hSplit, hRev⟩ := h3
      let gD : DaoliKernelExport.ScopeGuard.{0, 0} DaoliKernelExport.ZhuaScene DBool :=
        DaoliKernelExport.ScopeGuard.mk
          (fun z => g.cond (fbr_zhuaToLean z))
          (fun z => fbr_dbOfBool (g.baseObs (fbr_zhuaToLean z)))
          (fbr_triFromLean g.state)
          fun h x y hObs => by
            have hs : g.state = .safelyOmitted := by
              have e := congrArg fbr_triToLean ((fbr_deq_iff_eq _ _).mp h)
              rw [fbr_triToFrom] at e; exact e
            have hObsL := congrArg fbr_boolOfDb ((fbr_deq_iff_eq _ _).mp hObs)
            rw [fbr_boolOfDb_dbOfBool, fbr_boolOfDb_dbOfBool] at hObsL
            exact (fbr_dand_iff_and _ _).mpr (let hiff := g.baseConst hs (fbr_zhuaToLean x) (fbr_zhuaToLean y) hObsL; ⟨hiff.mp, hiff.mpr⟩)
      let tD : DaoliKernelExport.ShiftTarget.{0, 0} DaoliKernelExport.ZhuaScene DBool (DaoliKernelExport.guardCond.{0, 0} DaoliKernelExport.ZhuaScene DBool gD) :=
        DaoliKernelExport.ShiftTarget.mk
          (fun z => fbr_dbOfBool (target.obs' (fbr_zhuaToLean z)))
          (match target.invariance? with
           | .none => .none
           | .some w => .some (DaoliKernelExport.PLift.up fun x y hObs => by
             have hObsL := congrArg fbr_boolOfDb ((fbr_deq_iff_eq _ _).mp hObs)
             rw [fbr_boolOfDb_dbOfBool, fbr_boolOfDb_dbOfBool] at hObsL
             have hiff := w.down (fbr_zhuaToLean x) (fbr_zhuaToLean y) hObsL
             exact (fbr_dand_iff_and _ _).mpr ⟨hiff.mp, hiff.mpr⟩))
      have ⟨x, y, hObs, hx, hny⟩ := hSplit
      refine (fbr_dexists_iff_exists _).mpr ⟨gD, (fbr_dexists_iff_exists _).mpr ⟨tD, (fbr_dand_iff_and _ _).mpr
        ⟨(fbr_deq_iff_eq _ _).mpr (congrArg fbr_triFromLean hOmit), (fbr_dand_iff_and _ _).mpr ⟨?_, ?_⟩⟩⟩⟩
      · refine (fbr_dexists_iff_exists _).mpr ⟨fbr_zhuaFromLean x, (fbr_dexists_iff_exists _).mpr ⟨fbr_zhuaFromLean y,
          (fbr_dand_iff_and _ _).mpr ⟨(fbr_deq_iff_eq _ _).mpr (congrArg fbr_dbOfBool (by rw [fbr_zhuaToFrom, fbr_zhuaToFrom]; exact hObs)),
            (fbr_dand_iff_and _ _).mpr ⟨by dsimp only [gD, DaoliKernelExport.guardCond]; rw [fbr_zhuaToFrom]; exact hx,
              (fbr_dnot_iff_not _).mpr fun hy => hny (by dsimp only [gD, DaoliKernelExport.guardCond] at hy; rw [fbr_zhuaToFrom] at hy; exact hy)⟩⟩⟩⟩
      · have hRevEq : DaoliKernelExport.revalidateOnShift.{0, 0} DaoliKernelExport.ZhuaScene DBool DBool gD tD = fbr_triFromLean (DaoliGrammar.FiniteBasisRefinement.revalidateOnShift g target) := by
          cases g with | mk c b st bc => cases target with | mk o inv => cases st <;> cases inv <;> rfl
        rw [hRevEq]
        exact (fbr_deq_iff_eq _ _).mpr (congrArg fbr_triFromLean hRev)
    · have ⟨gBare, hSt, x, y, _, hx, hny⟩ := h4
      let gBD : DaoliKernelExport.ScopeGuard.{0, 0} DaoliKernelExport.ZhuaScene DaoliKernelExport.Unit :=
        DaoliKernelExport.ScopeGuard.mk
          (fun z => gBare.cond (fbr_zhuaToLean z))
          (fun z => fbr_unitFromLean (gBare.baseObs (fbr_zhuaToLean z)))
          (fbr_triFromLean gBare.state)
          fun h x' y' _ => by
            have hs : gBare.state = .safelyOmitted := by
              have e := congrArg fbr_triToLean ((fbr_deq_iff_eq _ _).mp h); rw [fbr_triToFrom] at e; exact e
            exact (fbr_dand_iff_and _ _).mpr (let hiff := gBare.baseConst hs (fbr_zhuaToLean x') (fbr_zhuaToLean y') rfl; ⟨hiff.mp, hiff.mpr⟩)
      refine (fbr_dexists_iff_exists _).mpr ⟨gBD, (fbr_dand_iff_and _ _).mpr
        ⟨(fbr_deq_iff_eq _ _).mpr (congrArg fbr_triFromLean hSt),
         (fbr_dexists_iff_exists _).mpr ⟨fbr_zhuaFromLean x, (fbr_dexists_iff_exists _).mpr ⟨fbr_zhuaFromLean y,
           (fbr_dand_iff_and _ _).mpr ⟨DEq.refl,
             (fbr_dand_iff_and _ _).mpr ⟨by dsimp only [gBD, DaoliKernelExport.guardCond]; rw [fbr_zhuaToFrom]; exact hx,
               (fbr_dnot_iff_not _).mpr fun hy => hny (by dsimp only [gBD, DaoliKernelExport.guardCond] at hy; rw [fbr_zhuaToFrom] at hy; exact hy)⟩⟩⟩⟩⟩⟩

-- 21. triOrder_refl
def triOrder_refl_wen_stmt : Prop :=
  ∀ s : DaoliKernelExport.TriState, DaoliKernelExport.TriOrder s s

def triOrder_refl_becoming_stmt : Prop :=
  ∀ s : DaoliGrammar.FiniteBasisRefinement.TriState, DaoliGrammar.FiniteBasisRefinement.TriOrder s s

theorem triOrder_refl_wen_witness : triOrder_refl_wen_stmt :=
  DaoliKernelExport.triOrder_refl

theorem triOrder_refl_becoming_witness : triOrder_refl_becoming_stmt :=
  DaoliGrammar.FiniteBasisRefinement.triOrder_refl

theorem fbr_triOrder_iff (a b : DaoliKernelExport.TriState) :
    DaoliKernelExport.TriOrder a b ↔ DaoliGrammar.FiniteBasisRefinement.TriOrder (fbr_triToLean a) (fbr_triToLean b) := by
  cases a <;> cases b
  · exact ⟨fun _ => rfl, fun _ => DEq.refl⟩
  · exact ⟨fun h => (nomatch (fbr_deq_iff_eq _ _).mp h), fun h => (nomatch h)⟩
  · exact ⟨fun h => (nomatch (fbr_deq_iff_eq _ _).mp h), fun h => (nomatch h)⟩
  · exact ⟨fun h => (nomatch (fbr_deq_iff_eq _ _).mp h), fun h => (nomatch h)⟩
  · exact ⟨fun _ => rfl, fun _ => DEq.refl⟩
  · exact ⟨fun h => (nomatch (fbr_deq_iff_eq _ _).mp h), fun h => (nomatch h)⟩
  · exact ⟨fun _ => trivial, fun _ => DTrue.intro⟩
  · exact ⟨fun _ => trivial, fun _ => DTrue.intro⟩
  · exact ⟨fun _ => trivial, fun _ => DTrue.intro⟩

theorem fbr_triOrder_iff_lean (a b : DaoliGrammar.FiniteBasisRefinement.TriState) :
    DaoliGrammar.FiniteBasisRefinement.TriOrder a b ↔ DaoliKernelExport.TriOrder (fbr_triFromLean a) (fbr_triFromLean b) := by
  have r := fbr_triOrder_iff (fbr_triFromLean a) (fbr_triFromLean b)
  rw [fbr_triToFrom, fbr_triToFrom] at r
  exact r.symm

theorem triOrder_refl_equiv : triOrder_refl_wen_stmt ↔ triOrder_refl_becoming_stmt := by
  constructor
  · intro h s; exact (fbr_triOrder_iff_lean s s).mpr (h (fbr_triFromLean s))
  · intro h s; exact (fbr_triOrder_iff s s).mpr (h (fbr_triToLean s))

-- 22. triOrder_trans
def triOrder_trans_wen_stmt : Prop :=
  ∀ {a b c : DaoliKernelExport.TriState},
    DaoliKernelExport.TriOrder a b → DaoliKernelExport.TriOrder b c → DaoliKernelExport.TriOrder a c

def triOrder_trans_becoming_stmt : Prop :=
  ∀ {a b c : DaoliGrammar.FiniteBasisRefinement.TriState},
    DaoliGrammar.FiniteBasisRefinement.TriOrder a b → DaoliGrammar.FiniteBasisRefinement.TriOrder b c →
    DaoliGrammar.FiniteBasisRefinement.TriOrder a c

theorem triOrder_trans_wen_witness : triOrder_trans_wen_stmt :=
  @DaoliKernelExport.triOrder_trans

theorem triOrder_trans_becoming_witness : triOrder_trans_becoming_stmt :=
  @DaoliGrammar.FiniteBasisRefinement.triOrder_trans

theorem triOrder_trans_equiv : triOrder_trans_wen_stmt ↔ triOrder_trans_becoming_stmt := by
  constructor
  · intro h a b c h1 h2
    exact (fbr_triOrder_iff_lean a c).mpr (h ((fbr_triOrder_iff_lean a b).mp h1) ((fbr_triOrder_iff_lean b c).mp h2))
  · intro h a b c h1 h2
    exact (fbr_triOrder_iff a c).mpr (h ((fbr_triOrder_iff a b).mp h1) ((fbr_triOrder_iff b c).mp h2))

-- 23. triOrder_antisymm
def triOrder_antisymm_wen_stmt : Prop :=
  ∀ {a b : DaoliKernelExport.TriState},
    DaoliKernelExport.TriOrder a b → DaoliKernelExport.TriOrder b a → DEq.{1} DaoliKernelExport.TriState a b

def triOrder_antisymm_becoming_stmt : Prop :=
  ∀ {a b : DaoliGrammar.FiniteBasisRefinement.TriState},
    DaoliGrammar.FiniteBasisRefinement.TriOrder a b → DaoliGrammar.FiniteBasisRefinement.TriOrder b a → a = b

theorem triOrder_antisymm_wen_witness : triOrder_antisymm_wen_stmt :=
  @DaoliKernelExport.triOrder_antisymm

theorem triOrder_antisymm_becoming_witness : triOrder_antisymm_becoming_stmt :=
  @DaoliGrammar.FiniteBasisRefinement.triOrder_antisymm

theorem triOrder_antisymm_equiv : triOrder_antisymm_wen_stmt ↔ triOrder_antisymm_becoming_stmt := by
  constructor
  · intro h a b h1 h2
    have e := congrArg fbr_triToLean ((fbr_deq_iff_eq _ _).mp (h ((fbr_triOrder_iff_lean a b).mp h1) ((fbr_triOrder_iff_lean b a).mp h2)))
    rw [fbr_triToFrom, fbr_triToFrom] at e; exact e
  · intro h a b h1 h2
    have e := congrArg fbr_triFromLean (h ((fbr_triOrder_iff a b).mp h1) ((fbr_triOrder_iff b a).mp h2))
    rw [fbr_triFromTo, fbr_triFromTo] at e
    exact (fbr_deq_iff_eq _ _).mpr e

-- 24. monotone_guidance_resolution_respects_fw1
def monotone_guidance_resolution_respects_fw1_wen_stmt : Prop :=
  DAnd (∀ (st : DaoliKernelExport.TriState) (out : DaoliKernelExport.GuidanceOutcome),
          DaoliKernelExport.TriOrder st (DaoliKernelExport.applyProbe st out))
    (DAnd (∀ (st : DaoliKernelExport.TriState) (out : DaoliKernelExport.GuidanceOutcome),
            DEq.{1} DBool (DaoliKernelExport.triIsResolved st) .btrue →
            DEq.{1} DaoliKernelExport.TriState (DaoliKernelExport.applyProbe st out) st)
      (DAnd (DEq.{1} DaoliKernelExport.TriState (DaoliKernelExport.applyProbe .needsGuidance .resolvePreserved) .preserved)
        (DAnd (DEq.{1} DaoliKernelExport.TriState (DaoliKernelExport.applyProbe .needsGuidance .resolveOmitted) .safelyOmitted)
          (DAnd (∀ (T : DNat) (M : (DNat → DaoliKernelExport.TriState) → Prop),
                  DaoliKernelExport.WindowClosed.{0} DaoliKernelExport.TriState T M →
                  (∀ tr, DAnd (M tr → DaoliKernelExport.AlwaysPreservedTrace tr)
                              (DaoliKernelExport.AlwaysPreservedTrace tr → M tr)) → DFalse)
            (DAnd (∀ (T : DNat) (refute : (DNat → DaoliKernelExport.TriState) → DaoliKernelExport.MonitorVerdict),
                    (∀ tr₁ tr₂, DaoliKernelExport.WindowEq.{0} DaoliKernelExport.TriState T tr₁ tr₂ →
                      DEq.{1} DaoliKernelExport.MonitorVerdict (refute tr₁) (refute tr₂)) →
                    (∀ tr, DaoliKernelExport.AlwaysPreservedTrace tr →
                      DEq.{1} DaoliKernelExport.MonitorVerdict (refute tr) .undecided) →
                    DEq.{1} DaoliKernelExport.MonitorVerdict (refute (DaoliKernelExport.probePrefixTrace T)) .undecided)
                  (DEq.{1} DaoliKernelExport.CertTag DaoliKernelExport.overallCertificationTag .neverCertifiedByFiniteLogs))))))

def monotone_guidance_resolution_respects_fw1_becoming_stmt : Prop :=
  (∀ st out, DaoliGrammar.FiniteBasisRefinement.TriOrder st (DaoliGrammar.FiniteBasisRefinement.applyProbe st out)) ∧
  (∀ st out, DaoliGrammar.FiniteBasisRefinement.TriState.isResolved st = true →
    DaoliGrammar.FiniteBasisRefinement.applyProbe st out = st) ∧
  (DaoliGrammar.FiniteBasisRefinement.applyProbe .needsGuidance .resolvePreserved = .preserved) ∧
  (DaoliGrammar.FiniteBasisRefinement.applyProbe .needsGuidance .resolveOmitted = .safelyOmitted) ∧
  (∀ (T : Nat) (M : (Nat → DaoliGrammar.FiniteBasisRefinement.TriState) → Prop),
    CognitiveGrammar.WindowClosed T M →
    ¬ (∀ tr, M tr ↔ DaoliGrammar.FiniteBasisRefinement.AlwaysPreservedTrace tr)) ∧
  (∀ (T : Nat) (refute : (Nat → DaoliGrammar.FiniteBasisRefinement.TriState) → DaoliGrammar.FiniteBasisRefinement.MonitorVerdict),
    (∀ tr₁ tr₂, CognitiveGrammar.WindowEq T tr₁ tr₂ → refute tr₁ = refute tr₂) →
    (∀ tr, DaoliGrammar.FiniteBasisRefinement.AlwaysPreservedTrace tr → refute tr = .undecided) →
    refute (DaoliGrammar.FiniteBasisRefinement.probePrefixTrace T) = .undecided) ∧
  DaoliGrammar.FiniteBasisRefinement.overallCertificationTag = "NEVER_CERTIFIED_BY_FINITE_LOGS"

theorem monotone_guidance_resolution_respects_fw1_wen_witness :
    monotone_guidance_resolution_respects_fw1_wen_stmt :=
  DaoliKernelExport.monotone_guidance_resolution_respects_fw1

theorem monotone_guidance_resolution_respects_fw1_becoming_witness :
    monotone_guidance_resolution_respects_fw1_becoming_stmt :=
  DaoliGrammar.FiniteBasisRefinement.monotone_guidance_resolution_respects_fw1

theorem fbr_triIsResolved_comm (st : DaoliKernelExport.TriState) :
    fbr_boolOfDb (DaoliKernelExport.triIsResolved st) = (fbr_triToLean st).isResolved := by
  cases st <;> rfl

theorem monotone_guidance_resolution_respects_fw1_equiv :
    monotone_guidance_resolution_respects_fw1_wen_stmt ↔
    monotone_guidance_resolution_respects_fw1_becoming_stmt := by
  constructor
  · intro h
    have ⟨h1, r1⟩ := (fbr_dand_iff_and _ _).mp h
    have ⟨h2, r2⟩ := (fbr_dand_iff_and _ _).mp r1
    have ⟨h3, r3⟩ := (fbr_dand_iff_and _ _).mp r2
    have ⟨h4, r4⟩ := (fbr_dand_iff_and _ _).mp r3
    have ⟨h5, r5⟩ := (fbr_dand_iff_and _ _).mp r4
    have ⟨h6, h7⟩ := (fbr_dand_iff_and _ _).mp r5
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro st out
      have r := (fbr_triOrder_iff _ _).mp (h1 (fbr_triFromLean st) (fbr_outFromLean out))
      rw [fbr_applyProbe_comm, fbr_triToFrom, fbr_outToFrom] at r; exact r
    · intro st out hRes
      have hRes' : DEq.{1} DBool (DaoliKernelExport.triIsResolved (fbr_triFromLean st)) .btrue := by
        rw [← fbr_triToFrom st, ← fbr_triIsResolved_comm] at hRes
        have e := congrArg fbr_dbOfBool hRes; rw [fbr_dbOfBool_boolOfDb] at e
        exact (fbr_deq_iff_eq _ _).mpr e
      have res := congrArg fbr_triToLean ((fbr_deq_iff_eq _ _).mp (h2 (fbr_triFromLean st) (fbr_outFromLean out) hRes'))
      rw [fbr_applyProbe_comm, fbr_triToFrom, fbr_outToFrom] at res; exact res
    · have e := congrArg fbr_triToLean ((fbr_deq_iff_eq _ _).mp h3)
      rw [fbr_applyProbe_comm] at e; exact e
    · have e := congrArg fbr_triToLean ((fbr_deq_iff_eq _ _).mp h4)
      rw [fbr_applyProbe_comm] at e; exact e
    · intro T M hClosed hAll
      let dM : (DNat → DaoliKernelExport.TriState) → Prop :=
        fun dtr => M (fun n => fbr_triToLean (dtr (fbr_dnOfNat n)))
      have hdClosed : DaoliKernelExport.WindowClosed.{0} DaoliKernelExport.TriState (fbr_dnOfNat T) dM := by
        intro tr1 tr2 h12 h1'
        refine hClosed _ h1' _ fun t ht => ?_
        have dt : DaoliKernelExport.Le (fbr_dnOfNat t) (fbr_dnOfNat T) :=
          (fbr_le_iff_nat_le (a := fbr_dnOfNat t) (b := fbr_dnOfNat T)).mpr
            (by rw [fbr_natOfDn_dnOfNat, fbr_natOfDn_dnOfNat]; exact ht)
        exact congrArg fbr_triToLean ((fbr_deq_iff_eq _ _).mp (h12 (fbr_dnOfNat t) dt))
      have hdAll : ∀ dtr, DAnd (dM dtr → DaoliKernelExport.AlwaysPreservedTrace dtr)
                               (DaoliKernelExport.AlwaysPreservedTrace dtr → dM dtr) := by
        intro dtr
        refine (fbr_dand_iff_and _ _).mpr ⟨fun hm t => ?_, fun ha => ?_⟩
        · have ha := (hAll _).mp hm (fbr_natOfDn t)
          have e := congrArg fbr_triFromLean ha
          rw [fbr_dnOfNat_natOfDn, fbr_triFromTo] at e
          exact (fbr_deq_iff_eq _ _).mpr e
        · refine (hAll _).mpr fun n => ?_
          have e := congrArg fbr_triToLean ((fbr_deq_iff_eq _ _).mp (ha (fbr_dnOfNat n)))
          exact e
      exact (fbr_dnot_iff_not _).mp (h5 (fbr_dnOfNat T) dM hdClosed) hdAll
    · intro T refute hWin hSound
      let drefute : (DNat → DaoliKernelExport.TriState) → DaoliKernelExport.MonitorVerdict :=
        fun dtr => fbr_verdictFromLean (refute (fun n => fbr_triToLean (dtr (fbr_dnOfNat n))))
      have hdWin : ∀ tr1 tr2, DaoliKernelExport.WindowEq.{0} DaoliKernelExport.TriState (fbr_dnOfNat T) tr1 tr2 →
          DEq.{1} DaoliKernelExport.MonitorVerdict (drefute tr1) (drefute tr2) := by
        intro tr1 tr2 h12
        have eq1 := hWin (fun n => fbr_triToLean (tr1 (fbr_dnOfNat n))) (fun n => fbr_triToLean (tr2 (fbr_dnOfNat n)))
          fun t ht => congrArg fbr_triToLean ((fbr_deq_iff_eq _ _).mp (h12 (fbr_dnOfNat t)
            ((fbr_le_iff_nat_le (a := fbr_dnOfNat t) (b := fbr_dnOfNat T)).mpr
              (by rw [fbr_natOfDn_dnOfNat, fbr_natOfDn_dnOfNat]; exact ht))))
        exact (fbr_deq_iff_eq _ _).mpr (congrArg fbr_verdictFromLean eq1)
      have hdSound : ∀ dtr, DaoliKernelExport.AlwaysPreservedTrace dtr →
          DEq.{1} DaoliKernelExport.MonitorVerdict (drefute dtr) .undecided := by
        intro dtr ha
        have eq1 := hSound (fun n => fbr_triToLean (dtr (fbr_dnOfNat n)))
          fun n => congrArg fbr_triToLean ((fbr_deq_iff_eq _ _).mp (ha (fbr_dnOfNat n)))
        exact (fbr_deq_iff_eq _ _).mpr (congrArg fbr_verdictFromLean eq1)
      have raw := congrArg fbr_verdictToLean ((fbr_deq_iff_eq _ _).mp (h6 (fbr_dnOfNat T) drefute hdWin hdSound))
      dsimp only [drefute] at raw
      rw [fbr_verdictToFrom] at raw
      have hWinEq : CognitiveGrammar.WindowEq T
          (fun n => fbr_triToLean (DaoliKernelExport.probePrefixTrace (fbr_dnOfNat T) (fbr_dnOfNat n)))
          (DaoliGrammar.FiniteBasisRefinement.probePrefixTrace T) := by
        intro t ht
        dsimp only [DaoliKernelExport.probePrefixTrace, DaoliGrammar.FiniteBasisRefinement.probePrefixTrace]
        have hBle : DaoliKernelExport.natBle (fbr_dnOfNat t) (fbr_dnOfNat T) = .btrue := by
          have e := fbr_natBle_natLe t T
          have hL : CognitiveGrammar.natLe t T = true := DaoliGrammar.FiniteBasisRefinement.natLe_le_true ht
          rw [hL] at e
          have e2 := congrArg fbr_dbOfBool e; rw [fbr_dbOfBool_boolOfDb] at e2; exact e2
        have hLeL : CognitiveGrammar.natLe t T = true := DaoliGrammar.FiniteBasisRefinement.natLe_le_true ht
        rw [hBle, hLeL]; rfl
      exact (hWin _ _ hWinEq).symm.trans raw
    · have e := congrArg fbr_certTagToString ((fbr_deq_iff_eq _ _).mp h7)
      exact e
  · intro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    refine (fbr_dand_iff_and _ _).mpr ⟨?_, (fbr_dand_iff_and _ _).mpr ⟨?_, (fbr_dand_iff_and _ _).mpr ⟨?_,
      (fbr_dand_iff_and _ _).mpr ⟨?_, (fbr_dand_iff_and _ _).mpr ⟨?_, (fbr_dand_iff_and _ _).mpr ⟨?_, ?_⟩⟩⟩⟩⟩⟩
    · intro st out
      have r := (fbr_triOrder_iff_lean (fbr_triToLean st) (fbr_outToLean out |> fun _ => fbr_triToLean (DaoliKernelExport.applyProbe st out))).mp
        (by rw [fbr_applyProbe_comm]; exact h1 (fbr_triToLean st) (fbr_outToLean out))
      rw [fbr_triFromTo, fbr_triFromTo] at r; exact r
    · intro st out hRes
      have hRes' : (fbr_triToLean st).isResolved = true := by
        rw [← fbr_triIsResolved_comm]
        exact congrArg fbr_boolOfDb ((fbr_deq_iff_eq _ _).mp hRes)
      have eq1 := (fbr_applyProbe_comm_lean (fbr_triToLean st) (fbr_outToLean out)).symm.trans
        (congrArg fbr_triFromLean (h2 (fbr_triToLean st) (fbr_outToLean out) hRes'))
      rw [fbr_triFromTo, fbr_outFromTo] at eq1
      exact (fbr_deq_iff_eq _ _).mpr eq1
    · exact (fbr_deq_iff_eq _ _).mpr ((fbr_applyProbe_comm_lean .needsGuidance .resolvePreserved).symm.trans (congrArg fbr_triFromLean h3))
    · exact (fbr_deq_iff_eq _ _).mpr ((fbr_applyProbe_comm_lean .needsGuidance .resolveOmitted).symm.trans (congrArg fbr_triFromLean h4))
    · intro T dM hdClosed hdAll
      let lM : (Nat → DaoliGrammar.FiniteBasisRefinement.TriState) → Prop :=
        fun tr => dM (fun dn => fbr_triFromLean (tr (fbr_natOfDn dn)))
      have hlClosed : CognitiveGrammar.WindowClosed (fbr_natOfDn T) lM := by
        intro tr1 hm1 tr2 h12
        refine hdClosed (fun dn => fbr_triFromLean (tr1 (fbr_natOfDn dn)))
          (fun dn => fbr_triFromLean (tr2 (fbr_natOfDn dn))) (fun dn hdn => ?_) hm1
        have hn : fbr_natOfDn dn ≤ fbr_natOfDn T := (fbr_le_iff_nat_le (a := dn) (b := T)).mp hdn
        exact (fbr_deq_iff_eq _ _).mpr (congrArg fbr_triFromLean (h12 (fbr_natOfDn dn) hn))
      have hlAll : ∀ tr, lM tr ↔ DaoliGrammar.FiniteBasisRefinement.AlwaysPreservedTrace tr := by
        intro tr
        refine ⟨fun hm n => ?_, fun ha => ?_⟩
        · have ha := (fbr_dand_iff_and _ _).mp (hdAll _) |>.1 hm (fbr_dnOfNat n)
          have e := congrArg fbr_triToLean ((fbr_deq_iff_eq _ _).mp ha)
          rw [fbr_natOfDn_dnOfNat, fbr_triToFrom] at e; exact e
        · refine (fbr_dand_iff_and _ _).mp (hdAll _) |>.2 fun dn => ?_
          exact (fbr_deq_iff_eq _ _).mpr (congrArg fbr_triFromLean (ha (fbr_natOfDn dn)))
      exact False.elim (h5 (fbr_natOfDn T) lM hlClosed hlAll)
    · intro T refute hWin hSound
      let lrefute : (Nat → DaoliGrammar.FiniteBasisRefinement.TriState) → DaoliGrammar.FiniteBasisRefinement.MonitorVerdict :=
        fun tr => fbr_verdictToLean (refute (fun dn => fbr_triFromLean (tr (fbr_natOfDn dn))))
      have hlWin : ∀ tr1 tr2, CognitiveGrammar.WindowEq (fbr_natOfDn T) tr1 tr2 → lrefute tr1 = lrefute tr2 := by
        intro tr1 tr2 h12
        exact congrArg fbr_verdictToLean ((fbr_deq_iff_eq _ _).mp
          (hWin (fun dn => fbr_triFromLean (tr1 (fbr_natOfDn dn))) (fun dn => fbr_triFromLean (tr2 (fbr_natOfDn dn)))
            fun dn hdn => (fbr_deq_iff_eq _ _).mpr (congrArg fbr_triFromLean (h12 (fbr_natOfDn dn) ((fbr_le_iff_nat_le (a := dn) (b := T)).mp hdn)))))
      have hlSound : ∀ tr, DaoliGrammar.FiniteBasisRefinement.AlwaysPreservedTrace tr → lrefute tr = .undecided := by
        intro tr ha
        exact congrArg fbr_verdictToLean ((fbr_deq_iff_eq _ _).mp
          (hSound (fun dn => fbr_triFromLean (tr (fbr_natOfDn dn)))
            fun dn => (fbr_deq_iff_eq _ _).mpr (congrArg fbr_triFromLean (ha (fbr_natOfDn dn)))))
      have raw := congrArg fbr_verdictFromLean (h6 (fbr_natOfDn T) lrefute hlWin hlSound)
      dsimp only [lrefute] at raw
      rw [fbr_verdictFromTo] at raw
      have hdWinEq : DaoliKernelExport.WindowEq.{0} DaoliKernelExport.TriState T
          (fun dn => fbr_triFromLean (DaoliGrammar.FiniteBasisRefinement.probePrefixTrace (fbr_natOfDn T) (fbr_natOfDn dn)))
          (DaoliKernelExport.probePrefixTrace T) := by
        intro dn hdn
        have hn : fbr_natOfDn dn ≤ fbr_natOfDn T := (fbr_le_iff_nat_le (a := dn) (b := T)).mp hdn
        have hLeL : CognitiveGrammar.natLe (fbr_natOfDn dn) (fbr_natOfDn T) = true :=
          DaoliGrammar.FiniteBasisRefinement.natLe_le_true hn
        have hBle : DaoliKernelExport.natBle dn T = .btrue := by
          have e := fbr_natBle_natLe (fbr_natOfDn dn) (fbr_natOfDn T)
          rw [fbr_dnOfNat_natOfDn, fbr_dnOfNat_natOfDn, hLeL] at e
          have e2 := congrArg fbr_dbOfBool e; rw [fbr_dbOfBool_boolOfDb] at e2; exact e2
        dsimp only [DaoliGrammar.FiniteBasisRefinement.probePrefixTrace, DaoliKernelExport.probePrefixTrace]
        rw [hLeL, hBle]
        exact DEq.refl
      exact (fbr_deq_iff_eq _ _).mpr (((fbr_deq_iff_eq _ _).mp (hWin _ _ hdWinEq)).symm.trans raw)
    · have e := congrArg fbr_stringToCertTag h7
      exact (fbr_deq_iff_eq _ _).mpr e.symm

-- ============================================================================
-- 4. AtomicRoutingSoundness & Evaluative Non-Entailment (Theorems 25–28)
-- ============================================================================

-- 25. unmapped_yet_routes_strictly_to_open_locus
def unmapped_yet_routes_strictly_to_open_locus_wen_stmt : Prop :=
  ∀ (cls : DaoliKernelExport.TokenClass),
    DEq.{1} DaoliKernelExport.TokenClass cls .unmappedYet →
    DAnd (DEq.{1} DaoliKernelExport.LexRouting (DaoliKernelExport.routeToken cls) .openLocus)
      (DAnd (DEq.{1} DaoliKernelExport.TriState (DaoliKernelExport.routingToTriState (DaoliKernelExport.routeToken cls)) .needsGuidance)
        (DAnd (DEq.{1} DaoliKernelExport.TriState (DaoliKernelExport.routingToTriState (DaoliKernelExport.routeToken cls)) .safelyOmitted → DFalse)
              (DEq.{1} DaoliKernelExport.TriState (DaoliKernelExport.routingToTriState (DaoliKernelExport.routeToken cls)) .preserved → DFalse)))

def unmapped_yet_routes_strictly_to_open_locus_becoming_stmt : Prop :=
  ∀ (cls : DaoliGrammar.FiniteBasisRefinement.TokenClass),
    cls = .unmappedYet →
    DaoliGrammar.FiniteBasisRefinement.routeToken cls = .openLocus ∧
    DaoliGrammar.FiniteBasisRefinement.routingToTriState (DaoliGrammar.FiniteBasisRefinement.routeToken cls) = .needsGuidance ∧
    DaoliGrammar.FiniteBasisRefinement.routingToTriState (DaoliGrammar.FiniteBasisRefinement.routeToken cls) ≠ .safelyOmitted ∧
    DaoliGrammar.FiniteBasisRefinement.routingToTriState (DaoliGrammar.FiniteBasisRefinement.routeToken cls) ≠ .preserved

theorem unmapped_yet_routes_strictly_to_open_locus_wen_witness :
    unmapped_yet_routes_strictly_to_open_locus_wen_stmt :=
  DaoliKernelExport.unmapped_yet_routes_strictly_to_open_locus

theorem unmapped_yet_routes_strictly_to_open_locus_becoming_witness :
    unmapped_yet_routes_strictly_to_open_locus_becoming_stmt :=
  DaoliGrammar.FiniteBasisRefinement.unmapped_yet_routes_strictly_to_open_locus

theorem fbr_routeToken_comm (cls : DaoliKernelExport.TokenClass) :
    fbr_routingToLean (DaoliKernelExport.routeToken cls) =
    DaoliGrammar.FiniteBasisRefinement.routeToken (fbr_tokenToLean cls) := by
  cases cls with
  | mappedBasis => rfl
  | mappedDerived => rfl
  | idiomDrift b => cases b <;> rfl
  | unmappedYet => rfl

theorem fbr_routingToTriState_comm (r : DaoliKernelExport.LexRouting) :
    fbr_triToLean (DaoliKernelExport.routingToTriState r) =
    DaoliGrammar.FiniteBasisRefinement.routingToTriState (fbr_routingToLean r) := by
  cases r with
  | compositional => rfl
  | atomicIdiom b => cases b <;> rfl
  | openLocus => rfl

theorem unmapped_yet_routes_strictly_to_open_locus_equiv :
    unmapped_yet_routes_strictly_to_open_locus_wen_stmt ↔
    unmapped_yet_routes_strictly_to_open_locus_becoming_stmt := by
  constructor
  · intro h cls hU
    have hU' : DEq.{1} DaoliKernelExport.TokenClass (fbr_tokenFromLean cls) .unmappedYet :=
      (fbr_deq_iff_eq _ _).mpr (congrArg fbr_tokenFromLean hU)
    have ⟨hR, r1⟩ := (fbr_dand_iff_and _ _).mp (h (fbr_tokenFromLean cls) hU')
    have ⟨hT, r2⟩ := (fbr_dand_iff_and _ _).mp r1
    have ⟨hNO, hNP⟩ := (fbr_dand_iff_and _ _).mp r2
    refine ⟨?_, ?_, ?_, ?_⟩
    · have e := congrArg fbr_routingToLean ((fbr_deq_iff_eq _ _).mp hR)
      rw [fbr_routeToken_comm, fbr_tokenToFrom] at e; exact e
    · have e := congrArg fbr_triToLean ((fbr_deq_iff_eq _ _).mp hT)
      rw [fbr_routingToTriState_comm, fbr_routeToken_comm, fbr_tokenToFrom] at e; exact e
    · intro hEq
      have e := congrArg fbr_triFromLean hEq
      rw [← fbr_tokenToFrom cls, ← fbr_routeToken_comm, ← fbr_routingToTriState_comm, fbr_triFromTo] at e
      exact ((fbr_dnot_iff_not _).mp hNO) ((fbr_deq_iff_eq _ _).mpr e)
    · intro hEq
      have e := congrArg fbr_triFromLean hEq
      rw [← fbr_tokenToFrom cls, ← fbr_routeToken_comm, ← fbr_routingToTriState_comm, fbr_triFromTo] at e
      exact ((fbr_dnot_iff_not _).mp hNP) ((fbr_deq_iff_eq _ _).mpr e)
  · intro h cls hU
    have hU' : fbr_tokenToLean cls = .unmappedYet := congrArg fbr_tokenToLean ((fbr_deq_iff_eq _ _).mp hU)
    have ⟨hR, hT, hNO, hNP⟩ := h (fbr_tokenToLean cls) hU'
    refine (fbr_dand_iff_and _ _).mpr ⟨?_, (fbr_dand_iff_and _ _).mpr ⟨?_, (fbr_dand_iff_and _ _).mpr ⟨?_, ?_⟩⟩⟩
    · have e := congrArg fbr_routingFromLean hR
      rw [← fbr_routeToken_comm, fbr_routingFromTo] at e; exact (fbr_deq_iff_eq _ _).mpr e
    · have e := congrArg fbr_triFromLean hT
      rw [← fbr_routeToken_comm, ← fbr_routingToTriState_comm, fbr_triFromTo] at e; exact (fbr_deq_iff_eq _ _).mpr e
    · intro hEq
      have e := congrArg fbr_triToLean ((fbr_deq_iff_eq _ _).mp hEq)
      rw [fbr_routingToTriState_comm, fbr_routeToken_comm] at e; exact False.elim (hNO e)
    · intro hEq
      have e := congrArg fbr_triToLean ((fbr_deq_iff_eq _ _).mp hEq)
      rw [fbr_routingToTriState_comm, fbr_routeToken_comm] at e; exact False.elim (hNP e)

-- 26. idiom_drift_atomic_rejects_compositional_split
def idiom_drift_atomic_rejects_compositional_split_wen_stmt : Prop :=
  ∀ (calibrated : DBool) (left right : DaoliKernelExport.B0Term),
    DAnd (DEq.{1} DaoliKernelExport.LexRouting (DaoliKernelExport.routeToken (.idiomDrift calibrated)) (.atomicIdiom calibrated))
      (DAnd (DEq.{1} DaoliKernelExport.TriState
              (DaoliKernelExport.routingToTriState (DaoliKernelExport.routeToken (.idiomDrift calibrated)))
              (@DBool.rec.{1} (fun _ => DaoliKernelExport.TriState) .needsGuidance .preserved calibrated))
            (DEq.{1} DaoliKernelExport.SplitResult
              (DaoliKernelExport.splitCompositeToken (.idiomDrift calibrated) left right)
              (.err .eIdiomSplit)))

def idiom_drift_atomic_rejects_compositional_split_becoming_stmt : Prop :=
  ∀ (calibrated : Bool) (left right : DaoliGrammar.FiniteBasisRefinement.B0Term),
    DaoliGrammar.FiniteBasisRefinement.routeToken (.idiomDrift calibrated) = .atomicIdiom calibrated ∧
    DaoliGrammar.FiniteBasisRefinement.routingToTriState (DaoliGrammar.FiniteBasisRefinement.routeToken (.idiomDrift calibrated)) =
      (match calibrated with | true => .preserved | false => .needsGuidance) ∧
    DaoliGrammar.FiniteBasisRefinement.splitCompositeToken (.idiomDrift calibrated) left right = .err "E_IDIOM_SPLIT"

theorem idiom_drift_atomic_rejects_compositional_split_wen_witness :
    idiom_drift_atomic_rejects_compositional_split_wen_stmt :=
  DaoliKernelExport.idiom_drift_atomic_rejects_compositional_split

theorem idiom_drift_atomic_rejects_compositional_split_becoming_witness :
    idiom_drift_atomic_rejects_compositional_split_becoming_stmt :=
  DaoliGrammar.FiniteBasisRefinement.idiom_drift_atomic_rejects_compositional_split

theorem fbr_splitToLean_comm (cls : DaoliKernelExport.TokenClass) (l r : DaoliKernelExport.B0Term) :
    fbr_splitToLean (DaoliKernelExport.splitCompositeToken cls l r) =
    DaoliGrammar.FiniteBasisRefinement.splitCompositeToken (fbr_tokenToLean cls) (fbr_b0ToLean l) (fbr_b0ToLean r) := by
  cases cls <;> rfl

theorem fbr_splitFromLean_comm (cls : DaoliGrammar.FiniteBasisRefinement.TokenClass) (l r : DaoliGrammar.FiniteBasisRefinement.B0Term) :
    fbr_splitFromLean (DaoliGrammar.FiniteBasisRefinement.splitCompositeToken cls l r) =
    DaoliKernelExport.splitCompositeToken (fbr_tokenFromLean cls) (fbr_b0FromLean l) (fbr_b0FromLean r) := by
  cases cls <;> rfl

theorem idiom_drift_atomic_rejects_compositional_split_equiv :
    idiom_drift_atomic_rejects_compositional_split_wen_stmt ↔
    idiom_drift_atomic_rejects_compositional_split_becoming_stmt := by
  constructor
  · intro h calibrated left right
    have ⟨hR, r1⟩ := (fbr_dand_iff_and _ _).mp (h (fbr_dbOfBool calibrated) (fbr_b0FromLean left) (fbr_b0FromLean right))
    have ⟨hT, hS⟩ := (fbr_dand_iff_and _ _).mp r1
    refine ⟨?_, ?_, ?_⟩
    · have e := congrArg fbr_routingToLean ((fbr_deq_iff_eq _ _).mp hR)
      rw [fbr_routeToken_comm] at e
      cases calibrated <;> exact e
    · have e := congrArg fbr_triToLean ((fbr_deq_iff_eq _ _).mp hT)
      rw [fbr_routingToTriState_comm, fbr_routeToken_comm] at e
      cases calibrated <;> exact e
    · have e := congrArg fbr_splitToLean ((fbr_deq_iff_eq _ _).mp hS)
      have hId : fbr_splitToLean (DaoliKernelExport.splitCompositeToken (.idiomDrift (fbr_dbOfBool calibrated)) (fbr_b0FromLean left) (fbr_b0FromLean right)) =
          DaoliGrammar.FiniteBasisRefinement.splitCompositeToken (.idiomDrift calibrated) left right := by
        cases calibrated <;> rfl
      have hErr : fbr_splitToLean (.err .eIdiomSplit) = .err "E_IDIOM_SPLIT" := rfl
      rw [hId, hErr] at e; exact e
  · intro h calibrated left right
    have ⟨hR, hT, hS⟩ := h (fbr_boolOfDb calibrated) (fbr_b0ToLean left) (fbr_b0ToLean right)
    refine (fbr_dand_iff_and _ _).mpr ⟨?_, (fbr_dand_iff_and _ _).mpr ⟨?_, ?_⟩⟩
    · cases calibrated with
      | bfalse => exact (fbr_deq_iff_eq _ _).mpr (congrArg fbr_routingFromLean hR)
      | btrue => exact (fbr_deq_iff_eq _ _).mpr (congrArg fbr_routingFromLean hR)
    · cases calibrated with
      | bfalse => exact (fbr_deq_iff_eq _ _).mpr (congrArg fbr_triFromLean hT)
      | btrue => exact (fbr_deq_iff_eq _ _).mpr (congrArg fbr_triFromLean hT)
    · have e := congrArg fbr_splitFromLean hS
      rw [fbr_splitFromLean_comm, fbr_b0FromTo, fbr_b0FromTo] at e
      cases calibrated <;> exact (fbr_deq_iff_eq _ _).mpr e

-- 27. exemplar_tokens_routing_spec
def exemplar_tokens_routing_spec_wen_stmt : Prop :=
  ∀ (left right : DaoliKernelExport.B0Term),
    DAnd (DaoliKernelExport.OpenLocusRoutingSpec DaoliKernelExport.ruGlyphClass)
      (∀ cls : DaoliKernelExport.TokenClass,
        DaoliKernelExport.Mem.{0} DaoliKernelExport.TokenClass cls
          (.cons DaoliKernelExport.dongxiIdiomClass (.cons DaoliKernelExport.mashangIdiomClass (.cons DaoliKernelExport.zuoyouIdiomClass .nil))) →
        DaoliKernelExport.AtomicIdiomRoutingSpec cls left right)

def exemplar_tokens_routing_spec_becoming_stmt : Prop :=
  ∀ (left right : DaoliGrammar.FiniteBasisRefinement.B0Term),
    DaoliGrammar.FiniteBasisRefinement.OpenLocusRoutingSpec DaoliGrammar.FiniteBasisRefinement.ruGlyphClass ∧
    ∀ cls ∈ [DaoliGrammar.FiniteBasisRefinement.dongxiIdiomClass,
             DaoliGrammar.FiniteBasisRefinement.mashangIdiomClass,
             DaoliGrammar.FiniteBasisRefinement.zuoyouIdiomClass],
      DaoliGrammar.FiniteBasisRefinement.AtomicIdiomRoutingSpec cls left right

theorem exemplar_tokens_routing_spec_wen_witness : exemplar_tokens_routing_spec_wen_stmt :=
  DaoliKernelExport.exemplar_tokens_routing_spec

theorem exemplar_tokens_routing_spec_becoming_witness : exemplar_tokens_routing_spec_becoming_stmt :=
  DaoliGrammar.FiniteBasisRefinement.exemplar_tokens_routing_spec

theorem exemplar_tokens_routing_spec_equiv :
    exemplar_tokens_routing_spec_wen_stmt ↔ exemplar_tokens_routing_spec_becoming_stmt := by
  constructor
  · intro h left right
    have ⟨hRu, hId⟩ := (fbr_dand_iff_and _ _).mp (h (fbr_b0FromLean left) (fbr_b0FromLean right))
    refine ⟨?_, fun cls hMem => ?_⟩
    · have ⟨h1, h2⟩ := (fbr_dand_iff_and _ _).mp hRu
      have e1 := congrArg fbr_routingToLean ((fbr_deq_iff_eq _ _).mp h1)
      have e2 := congrArg fbr_triToLean ((fbr_deq_iff_eq _ _).mp h2)
      rw [fbr_routeToken_comm] at e1; rw [fbr_routingToTriState_comm, fbr_routeToken_comm] at e2
      exact ⟨e1, e2⟩
    · have hMem' : DaoliKernelExport.Mem.{0} DaoliKernelExport.TokenClass (fbr_tokenFromLean cls)
          (.cons DaoliKernelExport.dongxiIdiomClass (.cons DaoliKernelExport.mashangIdiomClass (.cons DaoliKernelExport.zuoyouIdiomClass .nil))) := by
        cases hMem with
        | head =>
          exact DaoliKernelExport.Mem.head _
        | tail _ ht1 => cases ht1 with
          | head =>
            exact DaoliKernelExport.Mem.tail DaoliKernelExport.dongxiIdiomClass _
              (DaoliKernelExport.Mem.head _)
          | tail _ ht2 => cases ht2 with
            | head =>
              exact DaoliKernelExport.Mem.tail DaoliKernelExport.dongxiIdiomClass _
                (DaoliKernelExport.Mem.tail DaoliKernelExport.mashangIdiomClass _
                  (DaoliKernelExport.Mem.head _))
            | tail _ ht3 => cases ht3
      have ⟨h1, r1⟩ := (fbr_dand_iff_and _ _).mp (hId (fbr_tokenFromLean cls) hMem')
      have ⟨h2, h3⟩ := (fbr_dand_iff_and _ _).mp r1
      have e1 := congrArg fbr_routingToLean ((fbr_deq_iff_eq _ _).mp h1)
      have e2 := congrArg fbr_triToLean ((fbr_deq_iff_eq _ _).mp h2)
      have e3 := congrArg fbr_splitToLean ((fbr_deq_iff_eq _ _).mp h3)
      rw [fbr_routeToken_comm, fbr_tokenToFrom] at e1
      rw [fbr_routingToTriState_comm, fbr_routeToken_comm, fbr_tokenToFrom] at e2
      have hCls : fbr_tokenFromLean cls = .idiomDrift .bfalse ∧ cls = .idiomDrift false := by
        cases hMem with
        | head => exact ⟨rfl, rfl⟩
        | tail _ ht1 => cases ht1 with
          | head => exact ⟨rfl, rfl⟩
          | tail _ ht2 => cases ht2 with
            | head => exact ⟨rfl, rfl⟩
            | tail _ ht3 => cases ht3
      have hSplitEq : fbr_splitToLean (DaoliKernelExport.splitCompositeToken (fbr_tokenFromLean cls) (fbr_b0FromLean left) (fbr_b0FromLean right)) =
          DaoliGrammar.FiniteBasisRefinement.splitCompositeToken cls left right := by
        rw [hCls.1, hCls.2]; rfl
      have hErrEq : fbr_splitToLean (.err .eIdiomSplit) = .err "E_IDIOM_SPLIT" := rfl
      rw [hSplitEq, hErrEq] at e3
      exact ⟨e1, e2, e3⟩
  · intro h left right
    have ⟨hRu, hId⟩ := h (fbr_b0ToLean left) (fbr_b0ToLean right)
    refine (fbr_dand_iff_and _ _).mpr ⟨?_, fun cls hMem => ?_⟩
    · have e1 := congrArg fbr_routingFromLean hRu.1
      have e2 := congrArg fbr_triFromLean hRu.2
      exact (fbr_dand_iff_and _ _).mpr ⟨(fbr_deq_iff_eq _ _).mpr e1, (fbr_deq_iff_eq _ _).mpr e2⟩
    · have hMemL := (fbr_mem_iff_list_mem cls
          (.cons DaoliKernelExport.dongxiIdiomClass (.cons DaoliKernelExport.mashangIdiomClass (.cons DaoliKernelExport.zuoyouIdiomClass .nil)))).mp hMem
      have hMem' : fbr_tokenToLean cls ∈
          [DaoliGrammar.FiniteBasisRefinement.dongxiIdiomClass,
           DaoliGrammar.FiniteBasisRefinement.mashangIdiomClass,
           DaoliGrammar.FiniteBasisRefinement.zuoyouIdiomClass] := by
        cases hMemL with
        | head => exact List.Mem.head _
        | tail _ ht1 => cases ht1 with
          | head => exact List.Mem.tail _ (List.Mem.head _)
          | tail _ ht2 => cases ht2 with
            | head => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
            | tail _ ht3 => cases ht3
      have ⟨h1, h2, h3⟩ := hId (fbr_tokenToLean cls) hMem'
      have e1 := congrArg fbr_routingFromLean h1
      have e2 := congrArg fbr_triFromLean h2
      have e3 := congrArg fbr_splitFromLean h3
      have hrt := fbr_routeToken_comm cls
      have hts := fbr_routingToTriState_comm (DaoliKernelExport.routeToken cls)
      have e1' : DaoliKernelExport.routeToken cls = fbr_routingFromLean (DaoliGrammar.FiniteBasisRefinement.routeToken (fbr_tokenToLean cls)) := by
        rw [← hrt, fbr_routingFromTo]
      have e2' : DaoliKernelExport.routingToTriState (DaoliKernelExport.routeToken cls) =
          fbr_triFromLean (DaoliGrammar.FiniteBasisRefinement.routingToTriState (DaoliGrammar.FiniteBasisRefinement.routeToken (fbr_tokenToLean cls))) := by
        rw [← hrt, ← hts, fbr_triFromTo]
      rw [fbr_splitFromLean_comm, fbr_tokenFromTo, fbr_b0FromTo, fbr_b0FromTo] at e3
      exact (fbr_dand_iff_and _ _).mpr ⟨(fbr_deq_iff_eq _ _).mpr (e1'.trans e1),
        (fbr_dand_iff_and _ _).mpr ⟨(fbr_deq_iff_eq _ _).mpr (e2'.trans e2), (fbr_deq_iff_eq _ _).mpr e3⟩⟩

-- 28. b0_dynamics_never_entails_s3_stance
def b0_dynamics_never_entails_s3_stance_wen_stmt : Prop :=
  DAnd (DaoliKernelExport.ParamIndep.{0, 0} (DaoliKernelExport.Prod.{0, 0} DaoliKernelExport.B0Term (DaoliKernelExport.SitSet.{0} DaoliKernelExport.ZhuaScene))
          DaoliKernelExport.S3Stance DaoliKernelExport.b0DynamicalLaw)
    (DAnd (∀ (S : DaoliKernelExport.SitSet.{0} DaoliKernelExport.ZhuaScene) (v : DaoliKernelExport.S3Stance),
            DaoliKernelExport.b0DynamicalLaw (DaoliKernelExport.Prod.mk (.prim .bYuan .zero) S) v → DFalse)
          ((∀ (d : DaoliKernelExport.Prod.{0, 0} DaoliKernelExport.B0Term (DaoliKernelExport.SitSet.{0} DaoliKernelExport.ZhuaScene)) (v : DaoliKernelExport.S3Stance),
            DaoliKernelExport.b0DynamicalLaw d v → DaoliKernelExport.s3TargetOpenFuture d v) → DFalse))

def b0_dynamics_never_entails_s3_stance_becoming_stmt : Prop :=
  Becoming.Kernel.Modal.ParamIndep DaoliGrammar.FiniteBasisRefinement.b0DynamicalLaw ∧
  (∀ (S : DaoliGrammar.FiniteBasisRefinement.SitSet DaoliGrammar.FiniteBasisRefinement.ZhuaScene)
     (v : DaoliGrammar.FiniteBasisRefinement.S3Stance),
    ¬ DaoliGrammar.FiniteBasisRefinement.b0DynamicalLaw (.prim .bYuan 0, S) v) ∧
  ¬ (∀ d v, DaoliGrammar.FiniteBasisRefinement.b0DynamicalLaw d v →
    DaoliGrammar.FiniteBasisRefinement.s3TargetOpenFuture d v)

theorem b0_dynamics_never_entails_s3_stance_wen_witness : b0_dynamics_never_entails_s3_stance_wen_stmt :=
  DaoliKernelExport.b0_dynamics_never_entails_s3_stance

theorem b0_dynamics_never_entails_s3_stance_becoming_witness : b0_dynamics_never_entails_s3_stance_becoming_stmt :=
  DaoliGrammar.FiniteBasisRefinement.b0_dynamics_never_entails_s3_stance

theorem fbr_zhuaHabitatObs_comm (z : DaoliKernelExport.ZhuaScene) :
    fbr_boolOfDb (DaoliKernelExport.zhuaHabitatObs z) =
    DaoliGrammar.FiniteBasisRefinement.zhuaHabitatObs (fbr_zhuaToLean z) := by
  cases z <;> rfl

theorem fbr_b0DynLaw_iff
    (d : DaoliKernelExport.Prod.{0, 0} DaoliKernelExport.B0Term (DaoliKernelExport.SitSet.{0} DaoliKernelExport.ZhuaScene))
    (v : DaoliKernelExport.S3Stance) :
    DaoliKernelExport.b0DynamicalLaw d v ↔
    DaoliGrammar.FiniteBasisRefinement.b0DynamicalLaw
      (fbr_b0ToLean (DaoliKernelExport.Prod.fst.{0, 0} DaoliKernelExport.B0Term (DaoliKernelExport.SitSet.{0} DaoliKernelExport.ZhuaScene) d),
       fun z => (DaoliKernelExport.Prod.snd.{0, 0} DaoliKernelExport.B0Term (DaoliKernelExport.SitSet.{0} DaoliKernelExport.ZhuaScene) d) (fbr_zhuaFromLean z))
      (fbr_s3ToLean v) := by
  cases d with
  | mk t S =>
    constructor
    · intro h
      have ⟨hCl, r1⟩ := (fbr_dand_iff_and _ _).mp h
      have ⟨hSp, hCo⟩ := (fbr_dand_iff_and _ _).mp r1
      refine ⟨?_, (fbr_spanB0_iff _).mp hSp, fun x y hObs => ?_⟩
      · have e := congrArg fbr_boolOfDb ((fbr_deq_iff_eq _ _).mp hCl)
        rw [fbr_isCleanS1S2_comm] at e; exact e
      · have hObs' : DEq.{1} DBool (DaoliKernelExport.zhuaHabitatObs (fbr_zhuaFromLean x)) (DaoliKernelExport.zhuaHabitatObs (fbr_zhuaFromLean y)) := by
          have e := congrArg fbr_dbOfBool hObs
          have hx := fbr_zhuaHabitatObs_comm (fbr_zhuaFromLean x); rw [fbr_zhuaToFrom] at hx
          have hy := fbr_zhuaHabitatObs_comm (fbr_zhuaFromLean y); rw [fbr_zhuaToFrom] at hy
          rw [← hx, ← hy, fbr_dbOfBool_boolOfDb, fbr_dbOfBool_boolOfDb] at e
          exact (fbr_deq_iff_eq _ _).mpr e
        let hp := (fbr_dand_iff_and _ _).mp (hCo (fbr_zhuaFromLean x) (fbr_zhuaFromLean y) hObs')
        exact ⟨hp.1, hp.2⟩
    · intro ⟨hCl, hSp, hCo⟩
      refine (fbr_dand_iff_and _ _).mpr ⟨?_, (fbr_dand_iff_and _ _).mpr ⟨(fbr_spanB0_iff _).mpr hSp, fun x y hObs => ?_⟩⟩
      · rw [← fbr_isCleanS1S2_comm] at hCl
        have e := congrArg fbr_dbOfBool hCl; rw [fbr_dbOfBool_boolOfDb] at e
        exact (fbr_deq_iff_eq _ _).mpr e
      · have hObs' := congrArg fbr_boolOfDb ((fbr_deq_iff_eq _ _).mp hObs)
        rw [fbr_zhuaHabitatObs_comm, fbr_zhuaHabitatObs_comm] at hObs'
        have iff1 := hCo (fbr_zhuaToLean x) (fbr_zhuaToLean y) hObs'
        dsimp only [DaoliKernelExport.Prod.snd] at iff1
        rw [fbr_zhuaFromTo, fbr_zhuaFromTo] at iff1
        exact (fbr_dand_iff_and _ _).mpr ⟨iff1.mp, iff1.mpr⟩

theorem fbr_b0DynLaw_toFrom
    (d : DaoliGrammar.FiniteBasisRefinement.B0Term × DaoliGrammar.FiniteBasisRefinement.SitSet DaoliGrammar.FiniteBasisRefinement.ZhuaScene)
    (v : DaoliGrammar.FiniteBasisRefinement.S3Stance) :
    DaoliGrammar.FiniteBasisRefinement.b0DynamicalLaw
      (fbr_b0ToLean (fbr_b0FromLean d.1), fun z => d.2 (fbr_zhuaToLean (fbr_zhuaFromLean z)))
      (fbr_s3ToLean (fbr_s3FromLean v)) ↔
    DaoliGrammar.FiniteBasisRefinement.b0DynamicalLaw d v := by
  constructor
  · intro ⟨hCl, hSp, hCo⟩
    refine ⟨?_, ?_, fun x y hObs => ?_⟩
    · rw [← fbr_isCleanS1S2_toFrom]; exact hCl
    · dsimp only [DaoliGrammar.FiniteBasisRefinement.SpanB0] at hSp ⊢
      rw [← fbr_inSpan_toFrom]; exact hSp
    · have iff1 := hCo x y hObs
      dsimp only at iff1
      rw [fbr_zhuaToFrom, fbr_zhuaToFrom] at iff1
      exact iff1
  · intro ⟨hCl, hSp, hCo⟩
    refine ⟨?_, ?_, fun x y hObs => ?_⟩
    · rw [fbr_isCleanS1S2_toFrom]; exact hCl
    · dsimp only [DaoliGrammar.FiniteBasisRefinement.SpanB0] at hSp ⊢
      rw [fbr_inSpan_toFrom]; exact hSp
    · have iff1 := hCo x y hObs
      dsimp only
      rw [fbr_zhuaToFrom, fbr_zhuaToFrom]
      exact iff1

theorem b0_dynamics_never_entails_s3_stance_equiv :
    b0_dynamics_never_entails_s3_stance_wen_stmt ↔ b0_dynamics_never_entails_s3_stance_becoming_stmt := by
  constructor
  · intro h
    have ⟨hIndep, r1⟩ := (fbr_dand_iff_and _ _).mp h
    have ⟨hYuan, hNotEnt⟩ := (fbr_dand_iff_and _ _).mp r1
    refine ⟨?_, ?_, ?_⟩
    · intro d v v' hv
      let dD : DaoliKernelExport.Prod.{0, 0} DaoliKernelExport.B0Term (DaoliKernelExport.SitSet.{0} DaoliKernelExport.ZhuaScene) :=
        DaoliKernelExport.Prod.mk (fbr_b0FromLean d.1) (fun z => d.2 (fbr_zhuaToLean z))
      have hv' : DaoliKernelExport.b0DynamicalLaw dD (fbr_s3FromLean v) :=
        (fbr_b0DynLaw_iff dD (fbr_s3FromLean v)).mpr ((fbr_b0DynLaw_toFrom d v).mpr hv)
      exact (fbr_b0DynLaw_toFrom d v').mp ((fbr_b0DynLaw_iff dD (fbr_s3FromLean v')).mp (hIndep dD (fbr_s3FromLean v) (fbr_s3FromLean v') hv'))
    · intro S v hLaw
      let SD : DaoliKernelExport.SitSet.{0} DaoliKernelExport.ZhuaScene := fun z => S (fbr_zhuaToLean z)
      have hLaw' : DaoliKernelExport.b0DynamicalLaw (DaoliKernelExport.Prod.mk (.prim .bYuan .zero) SD) (fbr_s3FromLean v) :=
        (fbr_b0DynLaw_iff _ _).mpr (by
          have ⟨h1, h2, h3⟩ := hLaw
          refine ⟨h1, h2, fun x y hObs => ?_⟩
          have iff1 := h3 x y hObs
          dsimp only [DaoliKernelExport.Prod.snd, SD]
          rw [fbr_zhuaToFrom, fbr_zhuaToFrom]
          exact iff1)
      exact (fbr_dnot_iff_not _).mp (hYuan SD (fbr_s3FromLean v)) hLaw'
    · intro hAll
      have hAll' : ∀ (d : DaoliKernelExport.Prod.{0, 0} DaoliKernelExport.B0Term (DaoliKernelExport.SitSet.{0} DaoliKernelExport.ZhuaScene)) (v : DaoliKernelExport.S3Stance),
          DaoliKernelExport.b0DynamicalLaw d v → DaoliKernelExport.s3TargetOpenFuture d v := by
        intro d v hd
        have hl := hAll _ (fbr_s3ToLean v) ((fbr_b0DynLaw_iff d v).mp hd)
        have e := congrArg fbr_s3FromLean hl; rw [fbr_s3FromTo] at e
        exact (fbr_deq_iff_eq _ _).mpr e
      exact (fbr_dnot_iff_not _).mp hNotEnt hAll'
  · intro ⟨hIndep, hYuan, hNotEnt⟩
    refine (fbr_dand_iff_and _ _).mpr ⟨?_, (fbr_dand_iff_and _ _).mpr ⟨?_, ?_⟩⟩
    · intro d v v' hv
      have hv' := (fbr_b0DynLaw_iff d v).mp hv
      exact (fbr_b0DynLaw_iff d v').mpr (hIndep _ (fbr_s3ToLean v) (fbr_s3ToLean v') hv')
    · intro S v hLaw
      let SL : DaoliGrammar.FiniteBasisRefinement.SitSet DaoliGrammar.FiniteBasisRefinement.ZhuaScene :=
        fun z => S (fbr_zhuaFromLean z)
      have hLaw' := (fbr_b0DynLaw_iff (DaoliKernelExport.Prod.mk (.prim .bYuan .zero) S) v).mp hLaw
      exact False.elim (hYuan SL (fbr_s3ToLean v) hLaw')
    · intro hAll
      have hAll' : ∀ (d : DaoliGrammar.FiniteBasisRefinement.B0Term × DaoliGrammar.FiniteBasisRefinement.SitSet DaoliGrammar.FiniteBasisRefinement.ZhuaScene)
          (v : DaoliGrammar.FiniteBasisRefinement.S3Stance),
          DaoliGrammar.FiniteBasisRefinement.b0DynamicalLaw d v →
          DaoliGrammar.FiniteBasisRefinement.s3TargetOpenFuture d v := by
        intro d v hd
        let dD : DaoliKernelExport.Prod.{0, 0} DaoliKernelExport.B0Term (DaoliKernelExport.SitSet.{0} DaoliKernelExport.ZhuaScene) :=
          DaoliKernelExport.Prod.mk (fbr_b0FromLean d.1) (fun z => d.2 (fbr_zhuaToLean z))
        have hdD : DaoliKernelExport.b0DynamicalLaw dD (fbr_s3FromLean v) :=
          (fbr_b0DynLaw_iff dD (fbr_s3FromLean v)).mpr ((fbr_b0DynLaw_toFrom d v).mpr hd)
        have res := congrArg fbr_s3ToLean ((fbr_deq_iff_eq _ _).mp (hAll dD (fbr_s3FromLean v) hdD))
        rw [fbr_s3ToFrom] at res; exact res
      exact False.elim (hNotEnt hAll')

-- ============================================================================
-- 5. FiniteBasisRefinement_all (Root Bundle Theorem 29)
-- ============================================================================

def FiniteBasisRefinement_all_wen_stmt : Prop :=
  ∀ (α : Type u) (O : Type v) (obs : α → O)
    (S₁ S₂ : DaoliKernelExport.SitSet.{u} α) (P : α → Prop)
    (st : DaoliKernelExport.TriState) (out : DaoliKernelExport.GuidanceOutcome)
    (p : DaoliKernelExport.Basis34) (tag : DNat),
    DAnd (DaoliKernelExport.SpanB0 (.prim p tag))
      (DAnd (DaoliKernelExport.Narrower.{u} α (DaoliKernelExport.sitRefine.{u} α S₁ S₂) S₁)
        (DAnd (DaoliKernelExport.FiberSplitInScope.{u, v} α O obs P → DaoliKernelExport.SoundState.{u, v} α O obs P .safelyOmitted → DFalse)
          (DAnd (DaoliKernelExport.TriOrder st (DaoliKernelExport.applyProbe st out))
                (DaoliKernelExport.ParamIndep.{0, 0} (DaoliKernelExport.Prod.{0, 0} DaoliKernelExport.B0Term (DaoliKernelExport.SitSet.{0} DaoliKernelExport.ZhuaScene))
                  DaoliKernelExport.S3Stance DaoliKernelExport.b0DynamicalLaw))))

def FiniteBasisRefinement_all_becoming_stmt : Prop :=
  ∀ (α : Type u) (O : Type v) (obs : α → O)
    (S₁ S₂ : DaoliGrammar.FiniteBasisRefinement.SitSet.{u} α) (P : α → Prop)
    (st : DaoliGrammar.FiniteBasisRefinement.TriState) (out : DaoliGrammar.FiniteBasisRefinement.GuidanceOutcome)
    (p : DaoliGrammar.FiniteBasisRefinement.Basis34) (tag : Nat),
    DaoliGrammar.FiniteBasisRefinement.SpanB0 (.prim p tag) ∧
    DaoliGrammar.FiniteBasisRefinement.Narrower (DaoliGrammar.FiniteBasisRefinement.sitRefine S₁ S₂) S₁ ∧
    (DaoliGrammar.FiniteBasisRefinement.FiberSplitInScope obs P →
      ¬ DaoliGrammar.FiniteBasisRefinement.SoundState obs P .safelyOmitted) ∧
    DaoliGrammar.FiniteBasisRefinement.TriOrder st (DaoliGrammar.FiniteBasisRefinement.applyProbe st out) ∧
    Becoming.Kernel.Modal.ParamIndep DaoliGrammar.FiniteBasisRefinement.b0DynamicalLaw

theorem FiniteBasisRefinement_all_wen_witness : FiniteBasisRefinement_all_wen_stmt.{u, v} :=
  @DaoliKernelExport.FiniteBasisRefinement_all.{u, v}

theorem FiniteBasisRefinement_all_becoming_witness : FiniteBasisRefinement_all_becoming_stmt.{u, v} :=
  fun _ _ obs S₁ S₂ P st out p tag =>
    ⟨DaoliGrammar.FiniteBasisRefinement.spanB0_prim p tag,
     DaoliGrammar.FiniteBasisRefinement.refine_narrower_left S₁ S₂,
     DaoliGrammar.FiniteBasisRefinement.fiberSplit_refutes_sound_safelyOmitted obs P,
     DaoliGrammar.FiniteBasisRefinement.monotone_guidance_resolution_respects_fw1.1 st out,
     DaoliGrammar.FiniteBasisRefinement.b0_dynamics_never_entails_s3_stance.1⟩

theorem FiniteBasisRefinement_all_equiv :
    FiniteBasisRefinement_all_wen_stmt.{u, v} ↔ FiniteBasisRefinement_all_becoming_stmt.{u, v} := by
  constructor
  · intro h α O obs S₁ S₂ P st out p tag
    have ⟨hSp, r1⟩ := (fbr_dand_iff_and _ _).mp
      (h α O obs S₁ S₂ P (fbr_triFromLean st) (fbr_outFromLean out) (fbr_basis34FromLean p) (fbr_dnOfNat tag))
    have ⟨hNar, r2⟩ := (fbr_dand_iff_and _ _).mp r1
    have ⟨hSaf, r3⟩ := (fbr_dand_iff_and _ _).mp r2
    have ⟨hOrd, hInd⟩ := (fbr_dand_iff_and _ _).mp r3
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have hs := (fbr_spanB0_iff _).mp hSp
      dsimp only [fbr_b0ToLean] at hs
      rw [fbr_basis34ToFrom, fbr_natOfDn_dnOfNat] at hs; exact hs
    · intro x hx; exact hNar x ((fbr_dand_iff_and _ _).mpr hx)
    · intro hSplit hSound
      exact (fbr_dnot_iff_not _).mp (hSaf ((fbr_fiberSplit_iff obs P).mpr hSplit))
        ((fbr_soundState_iff obs P .safelyOmitted).mpr hSound)
    · have r := (fbr_triOrder_iff _ _).mp hOrd
      rw [fbr_applyProbe_comm, fbr_triToFrom, fbr_outToFrom] at r; exact r
    · intro d v v' hv
      let dD : DaoliKernelExport.Prod.{0, 0} DaoliKernelExport.B0Term (DaoliKernelExport.SitSet.{0} DaoliKernelExport.ZhuaScene) :=
        DaoliKernelExport.Prod.mk (fbr_b0FromLean d.1) (fun z => d.2 (fbr_zhuaToLean z))
      have hv' := (fbr_b0DynLaw_iff dD (fbr_s3FromLean v)).mpr ((fbr_b0DynLaw_toFrom d v).mpr hv)
      exact (fbr_b0DynLaw_toFrom d v').mp ((fbr_b0DynLaw_iff dD (fbr_s3FromLean v')).mp (hInd dD (fbr_s3FromLean v) (fbr_s3FromLean v') hv'))
  · intro h α O obs S₁ S₂ P st out p tag
    have ⟨hSp, hNar, hSaf, hOrd, hInd⟩ :=
      h α O obs S₁ S₂ P (fbr_triToLean st) (fbr_outToLean out) (fbr_basis34ToLean p) (fbr_natOfDn tag)
    refine (fbr_dand_iff_and _ _).mpr ⟨?_, (fbr_dand_iff_and _ _).mpr ⟨?_, (fbr_dand_iff_and _ _).mpr ⟨?_, (fbr_dand_iff_and _ _).mpr ⟨?_, ?_⟩⟩⟩⟩
    · have eqB : fbr_b0ToLean (.prim p tag) = .prim (fbr_basis34ToLean p) (fbr_natOfDn tag) := rfl
      rw [← eqB] at hSp; exact (fbr_spanB0_iff _).mpr hSp
    · intro x hx; exact hNar x ((fbr_dand_iff_and _ _).mp hx)
    · intro hSplit hSound
      exact (fbr_dnot_iff_not _).mpr (hSaf ((fbr_fiberSplit_iff obs P).mp hSplit))
        ((fbr_soundState_iff obs P .safelyOmitted).mp hSound)
    · have r := (fbr_triOrder_iff_lean (fbr_triToLean st) (fbr_triToLean (DaoliKernelExport.applyProbe st out))).mp
        (by rw [fbr_applyProbe_comm]; exact hOrd)
      rw [fbr_triFromTo, fbr_triFromTo] at r; exact r
    · intro d v v' hv
      exact (fbr_b0DynLaw_iff d v').mpr (hInd _ (fbr_s3ToLean v) (fbr_s3ToLean v') ((fbr_b0DynLaw_iff d v).mp hv))

-- ============================================================================
-- 6. Zero-Axiom Verification (#print axioms across all 29 theorems)
-- ============================================================================

#print axioms spanB0_prim_wen_witness
#print axioms spanB0_prim_becoming_witness
#print axioms spanB0_prim_equiv
#print axioms spanB0_rejects_ill_typed_arity_wen_witness
#print axioms spanB0_rejects_ill_typed_arity_becoming_witness
#print axioms spanB0_rejects_ill_typed_arity_equiv
#print axioms b0_cleanS1S2_excludes_yuan_and_du_wen_witness
#print axioms b0_cleanS1S2_excludes_yuan_and_du_becoming_witness
#print axioms b0_cleanS1S2_excludes_yuan_and_du_equiv
#print axioms refine_narrower_left_wen_witness
#print axioms refine_narrower_left_becoming_witness
#print axioms refine_narrower_left_equiv
#print axioms refine_narrower_right_wen_witness
#print axioms refine_narrower_right_becoming_witness
#print axioms refine_narrower_right_equiv
#print axioms refine_greatest_lower_bound_wen_witness
#print axioms refine_greatest_lower_bound_becoming_witness
#print axioms refine_greatest_lower_bound_equiv
#print axioms refine_comm_iff_wen_witness
#print axioms refine_comm_iff_becoming_witness
#print axioms refine_comm_iff_equiv
#print axioms refine_assoc_iff_wen_witness
#print axioms refine_assoc_iff_becoming_witness
#print axioms refine_assoc_iff_equiv
#print axioms refine_idem_iff_wen_witness
#print axioms refine_idem_iff_becoming_witness
#print axioms refine_idem_iff_equiv
#print axioms refine_preserves_shared_contextEq_wen_witness
#print axioms refine_preserves_shared_contextEq_becoming_witness
#print axioms refine_preserves_shared_contextEq_equiv
#print axioms no_emergent_split_under_shared_scope_wen_witness
#print axioms no_emergent_split_under_shared_scope_becoming_witness
#print axioms no_emergent_split_under_shared_scope_equiv
#print axioms false_specificity_detects_empty_meet_wen_witness
#print axioms false_specificity_detects_empty_meet_becoming_witness
#print axioms false_specificity_detects_empty_meet_equiv
#print axioms composition_requires_scope_join_wen_witness
#print axioms composition_requires_scope_join_becoming_witness
#print axioms composition_requires_scope_join_equiv
#print axioms fiberSplit_refutes_sound_safelyOmitted_wen_witness
#print axioms fiberSplit_refutes_sound_safelyOmitted_becoming_witness
#print axioms fiberSplit_refutes_sound_safelyOmitted_equiv
#print axioms sound_non_preserved_must_be_guidance_wen_witness
#print axioms sound_non_preserved_must_be_guidance_becoming_witness
#print axioms sound_non_preserved_must_be_guidance_equiv
#print axioms safe_omission_reduces_trackedDimCount_wen_witness
#print axioms safe_omission_reduces_trackedDimCount_becoming_witness
#print axioms safe_omission_reduces_trackedDimCount_equiv
#print axioms safe_omission_sound_and_compresses_wen_witness
#print axioms safe_omission_sound_and_compresses_becoming_witness
#print axioms safe_omission_sound_and_compresses_equiv
#print axioms binary_collapse_loses_soundness_compression_or_certainty_wen_witness
#print axioms binary_collapse_loses_soundness_compression_or_certainty_becoming_witness
#print axioms binary_collapse_loses_soundness_compression_or_certainty_equiv
#print axioms underspecified_known_glyphs_require_guidance_wen_witness
#print axioms underspecified_known_glyphs_require_guidance_becoming_witness
#print axioms underspecified_known_glyphs_require_guidance_equiv
#print axioms situation_shift_elevates_omitted_to_guidance_wen_witness
#print axioms situation_shift_elevates_omitted_to_guidance_becoming_witness
#print axioms situation_shift_elevates_omitted_to_guidance_equiv
#print axioms triOrder_refl_wen_witness
#print axioms triOrder_refl_becoming_witness
#print axioms triOrder_refl_equiv
#print axioms triOrder_trans_wen_witness
#print axioms triOrder_trans_becoming_witness
#print axioms triOrder_trans_equiv
#print axioms triOrder_antisymm_wen_witness
#print axioms triOrder_antisymm_becoming_witness
#print axioms triOrder_antisymm_equiv
#print axioms monotone_guidance_resolution_respects_fw1_wen_witness
#print axioms monotone_guidance_resolution_respects_fw1_becoming_witness
#print axioms monotone_guidance_resolution_respects_fw1_equiv
#print axioms unmapped_yet_routes_strictly_to_open_locus_wen_witness
#print axioms unmapped_yet_routes_strictly_to_open_locus_becoming_witness
#print axioms unmapped_yet_routes_strictly_to_open_locus_equiv
#print axioms idiom_drift_atomic_rejects_compositional_split_wen_witness
#print axioms idiom_drift_atomic_rejects_compositional_split_becoming_witness
#print axioms idiom_drift_atomic_rejects_compositional_split_equiv
#print axioms exemplar_tokens_routing_spec_wen_witness
#print axioms exemplar_tokens_routing_spec_becoming_witness
#print axioms exemplar_tokens_routing_spec_equiv
#print axioms b0_dynamics_never_entails_s3_stance_wen_witness
#print axioms b0_dynamics_never_entails_s3_stance_becoming_witness
#print axioms b0_dynamics_never_entails_s3_stance_equiv
#print axioms FiniteBasisRefinement_all_wen_witness
#print axioms FiniteBasisRefinement_all_becoming_witness
#print axioms FiniteBasisRefinement_all_equiv
#print axioms DaoliKernelExport.FiniteBasisRefinement_all

end WenEquivalence.FiniteBasisRefinement
