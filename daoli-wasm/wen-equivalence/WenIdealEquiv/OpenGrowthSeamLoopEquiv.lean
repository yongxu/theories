import Becoming.SeamLoop
import WenIdealExport.OpenGrowthSeamLoopExport

set_option autoImplicit false

namespace WenIdealEquiv.OpenGrowthSeamLoop

open DaoliKernelExport

universe u

def dbOfBool : Bool → DBool
  | false => DBool.bfalse
  | true => DBool.btrue

def boolOfDb : DBool → Bool
  | DBool.bfalse => false
  | DBool.btrue => true

theorem dbOfBool_boolOfDb (b : DBool) : dbOfBool (boolOfDb b) = b := by
  cases b <;> rfl

theorem boolOfDb_dbOfBool (b : Bool) : boolOfDb (dbOfBool b) = b := by
  cases b <;> rfl

def dnOfNat : Nat → DNat
  | 0 => DNat.zero
  | n + 1 => DNat.succ (dnOfNat n)

def natOfDn : DNat → Nat
  | DNat.zero => 0
  | DNat.succ n => natOfDn n + 1

theorem natOfDn_dnOfNat : ∀ n : Nat, natOfDn (dnOfNat n) = n
  | 0 => rfl
  | n + 1 => congrArg (· + 1) (natOfDn_dnOfNat n)

theorem dnOfNat_natOfDn : ∀ n : DNat, dnOfNat (natOfDn n) = n
  | DNat.zero => rfl
  | DNat.succ n => congrArg DNat.succ (dnOfNat_natOfDn n)

def dUndecOfUndec : Becoming.Undecided.Value → DaoliKernelExport.UndecidedValue
  | Becoming.Undecided.Value.t => DaoliKernelExport.UndecidedValue.t
  | Becoming.Undecided.Value.u => DaoliKernelExport.UndecidedValue.u
  | Becoming.Undecided.Value.f => DaoliKernelExport.UndecidedValue.f

def undecOfDUndec : DaoliKernelExport.UndecidedValue → Becoming.Undecided.Value
  | DaoliKernelExport.UndecidedValue.t => Becoming.Undecided.Value.t
  | DaoliKernelExport.UndecidedValue.u => Becoming.Undecided.Value.u
  | DaoliKernelExport.UndecidedValue.f => Becoming.Undecided.Value.f

theorem dUndecOfUndec_undecOfDUndec (v : DaoliKernelExport.UndecidedValue) :
    dUndecOfUndec (undecOfDUndec v) = v := by
  cases v <;> rfl

theorem undecOfDUndec_dUndecOfUndec (v : Becoming.Undecided.Value) :
    undecOfDUndec (dUndecOfUndec v) = v := by
  cases v <;> rfl

theorem deq_iff_eq {A : Type u} (a b : A) : DEq.{u + 1} A a b ↔ a = b :=
  ⟨fun h => @DEq.rec.{0, u + 1} A a (fun c _ => a = c) rfl b h,
   fun h => by subst h; exact DEq.refl⟩

theorem dand_iff_and (A B : Prop) : DAnd A B ↔ A ∧ B :=
  ⟨fun h => ⟨fstP A B h, sndP A B h⟩, fun ⟨a, b⟩ => DAnd.conj a b⟩

theorem dnot_iff_not (A : Prop) : (A → DFalse) ↔ ¬ A :=
  ⟨fun h a => DFalse.rec (fun _ => False) (h a), fun h a => False.elim (h a)⟩

theorem dexists_iff_exists {α : Type u} (P : α → Prop) :
    DaoliKernelExport.Exists.{u + 1} α P ↔ ∃ x : α, P x :=
  ⟨fun h => @DaoliKernelExport.Exists.rec.{u + 1} α P (fun _ => ∃ x : α, P x) (fun w hw => ⟨w, hw⟩) h,
   fun ⟨w, hw⟩ => DaoliKernelExport.Exists.mk w hw⟩

theorem le_to_nat_le : ∀ {x y : DNat}, DaoliKernelExport.Le x y → natOfDn x ≤ natOfDn y
  | _, _, DaoliKernelExport.Le.refl => Nat.le_refl _
  | _, _, DaoliKernelExport.Le.step _ h => Nat.le_succ_of_le (le_to_nat_le h)

theorem nat_le_to_le : ∀ {a b : Nat}, a ≤ b → DaoliKernelExport.Le (dnOfNat a) (dnOfNat b)
  | _, _, Nat.le.refl => DaoliKernelExport.Le.refl
  | _, _, Nat.le.step h => DaoliKernelExport.Le.step _ (nat_le_to_le h)

theorem le_iff_nat_le (a b : Nat) :
    DaoliKernelExport.Le (dnOfNat a) (dnOfNat b) ↔ a ≤ b :=
  ⟨fun h => by
    have h1 := le_to_nat_le h
    rw [natOfDn_dnOfNat, natOfDn_dnOfNat] at h1
    exact h1,
   fun h => nat_le_to_le h⟩

theorem le_iff_nat_le_d (x y : DNat) :
    DaoliKernelExport.Le x y ↔ natOfDn x ≤ natOfDn y :=
  ⟨le_to_nat_le,
   fun h => by
     have h1 := nat_le_to_le h
     rw [dnOfNat_natOfDn, dnOfNat_natOfDn] at h1
     exact h1⟩

theorem zero_add_eq : ∀ a : Nat, 0 + a = a
  | 0 => rfl
  | a + 1 => congrArg (· + 1) (zero_add_eq a)

theorem succ_add_eq : ∀ a b : Nat, (a + 1) + b = (a + b) + 1
  | _, 0 => rfl
  | a, b + 1 => congrArg (· + 1) (succ_add_eq a b)

theorem natOfDn_dadd : ∀ x y : DNat, natOfDn (DaoliKernelExport.dadd x y) = natOfDn x + natOfDn y
  | DNat.zero, y => (zero_add_eq (natOfDn y)).symm
  | DNat.succ x, y => by
    show natOfDn (DaoliKernelExport.dadd x y) + 1 = (natOfDn x + 1) + natOfDn y
    rw [natOfDn_dadd x y, succ_add_eq]

theorem dnOfNat_add (a b : Nat) :
    dnOfNat (a + b) = DaoliKernelExport.dadd (dnOfNat a) (dnOfNat b) := by
  have h1 : natOfDn (dnOfNat (a + b)) = natOfDn (DaoliKernelExport.dadd (dnOfNat a) (dnOfNat b)) := by
    rw [natOfDn_dadd, natOfDn_dnOfNat, natOfDn_dnOfNat, natOfDn_dnOfNat]
  have h2 := congrArg dnOfNat h1
  rw [dnOfNat_natOfDn, dnOfNat_natOfDn] at h2
  exact h2

theorem natOfDn_pred : ∀ x : DNat, natOfDn (DaoliKernelExport.pred x) = Nat.pred (natOfDn x)
  | DNat.zero => rfl
  | DNat.succ _ => rfl

theorem natOfDn_sub : ∀ x y : DNat, natOfDn (DaoliKernelExport.sub x y) = natOfDn x - natOfDn y
  | _, DNat.zero => rfl
  | x, DNat.succ y => by
    show natOfDn (DaoliKernelExport.pred (DaoliKernelExport.sub x y)) = Nat.pred (natOfDn x - natOfDn y)
    rw [natOfDn_pred, natOfDn_sub x y]

def dListOfList {α : Type} : _root_.List α → DaoliKernelExport.List.{0} α
  | [] => DaoliKernelExport.List.nil
  | x :: xs => DaoliKernelExport.List.cons x (dListOfList xs)

def listOfDList {α : Type} : DaoliKernelExport.List.{0} α → _root_.List α
  | DaoliKernelExport.List.nil => []
  | DaoliKernelExport.List.cons x xs => x :: listOfDList xs

theorem listOfDList_dListOfList {α : Type} : ∀ xs : _root_.List α, listOfDList (dListOfList xs) = xs
  | [] => rfl
  | _ :: xs => congrArg (_ :: ·) (listOfDList_dListOfList xs)

theorem dListOfList_listOfDList {α : Type} :
    ∀ xs : DaoliKernelExport.List.{0} α, dListOfList (listOfDList xs) = xs
  | DaoliKernelExport.List.nil => rfl
  | DaoliKernelExport.List.cons _ xs => congrArg (DaoliKernelExport.List.cons _) (dListOfList_listOfDList xs)

theorem dListOfList_append {α : Type} :
    ∀ xs ys : _root_.List α,
      DaoliKernelExport.listAppend.{0} α (dListOfList xs) (dListOfList ys) = dListOfList (xs ++ ys)
  | [], _ => rfl
  | x :: xs, ys => congrArg (DaoliKernelExport.List.cons x) (dListOfList_append xs ys)

theorem listOfDList_append {α : Type} :
    ∀ xs ys : DaoliKernelExport.List.{0} α,
      listOfDList (DaoliKernelExport.listAppend.{0} α xs ys) = listOfDList xs ++ listOfDList ys
  | DaoliKernelExport.List.nil, _ => rfl
  | DaoliKernelExport.List.cons x xs, ys => congrArg (x :: ·) (listOfDList_append xs ys)

theorem dListOfList_map {α β : Type} (f : α → β) :
    ∀ xs : _root_.List α,
      DaoliKernelExport.listMap.{0, 0} α β f (dListOfList xs) = dListOfList (xs.map f)
  | [] => rfl
  | x :: xs => congrArg (DaoliKernelExport.List.cons (f x)) (dListOfList_map f xs)

theorem listOfDList_map {α β : Type} (f : α → β) :
    ∀ xs : DaoliKernelExport.List.{0} α,
      listOfDList (DaoliKernelExport.listMap.{0, 0} α β f xs) = (listOfDList xs).map f
  | DaoliKernelExport.List.nil => rfl
  | DaoliKernelExport.List.cons x xs => congrArg (f x :: ·) (listOfDList_map f xs)

theorem steps_dList_nat :
    ∀ n s : Nat,
      DaoliKernelExport.listMap.{0, 0} DNat Nat natOfDn
        (DaoliKernelExport.steps (dnOfNat s) (dnOfNat n)) =
      dListOfList (Becoming.steps s n)
  | 0, _ => rfl
  | n + 1, s => by
    show DaoliKernelExport.List.cons (natOfDn (dnOfNat s))
      (DaoliKernelExport.listMap.{0, 0} DNat Nat natOfDn
        (DaoliKernelExport.steps (dnOfNat (s + 1)) (dnOfNat n))) =
      DaoliKernelExport.List.cons s (dListOfList (Becoming.steps (s + 1) n))
    rw [natOfDn_dnOfNat, steps_dList_nat n (s + 1)]

theorem dListOfList_steps :
    ∀ n s : Nat,
      dListOfList ((Becoming.steps s n).map dnOfNat) =
      DaoliKernelExport.steps (dnOfNat s) (dnOfNat n)
  | 0, _ => rfl
  | n + 1, s => by
    show DaoliKernelExport.List.cons (dnOfNat s)
      (dListOfList ((Becoming.steps (s + 1) n).map dnOfNat)) =
      DaoliKernelExport.List.cons (dnOfNat s)
        (DaoliKernelExport.steps (dnOfNat (s + 1)) (dnOfNat n))
    rw [dListOfList_steps n (s + 1)]

theorem listOfDList_steps_dn :
    ∀ n s : DNat,
      listOfDList (DaoliKernelExport.listMap.{0, 0} DNat Nat natOfDn (DaoliKernelExport.steps s n)) =
      Becoming.steps (natOfDn s) (natOfDn n) := by
  intro n s
  have h := steps_dList_nat (natOfDn n) (natOfDn s)
  rw [dnOfNat_natOfDn, dnOfNat_natOfDn] at h
  have h2 := congrArg listOfDList h
  rw [listOfDList_dListOfList] at h2
  exact h2

theorem steps_map_dn_nat :
    ∀ n s : Nat,
      DaoliKernelExport.steps (dnOfNat s) (dnOfNat n) =
      dListOfList ((Becoming.steps s n).map dnOfNat) :=
  fun n s => (dListOfList_steps n s).symm

theorem list_map_steps_nat_dn {Obs : Type} (f : DNat → Obs) :
    ∀ n s : Nat,
      DaoliKernelExport.listMap.{0, 0} DNat Obs f (DaoliKernelExport.steps (dnOfNat s) (dnOfNat n)) =
      dListOfList ((Becoming.steps s n).map (fun k => f (dnOfNat k)))
  | 0, _ => rfl
  | n + 1, s => by
    show DaoliKernelExport.List.cons (f (dnOfNat s))
      (DaoliKernelExport.listMap.{0, 0} DNat Obs f
        (DaoliKernelExport.steps (dnOfNat (s + 1)) (dnOfNat n))) =
      DaoliKernelExport.List.cons (f (dnOfNat s))
        (dListOfList ((Becoming.steps (s + 1) n).map (fun k => f (dnOfNat k))))
    rw [list_map_steps_nat_dn f n (s + 1)]

theorem list_map_steps_dn_nat {Obs : Type} (f : Nat → Obs) :
    ∀ n s : Nat,
      DaoliKernelExport.listMap.{0, 0} DNat Obs (fun dn => f (natOfDn dn))
        (DaoliKernelExport.steps (dnOfNat s) (dnOfNat n)) =
      dListOfList ((Becoming.steps s n).map f)
  | 0, _ => rfl
  | n + 1, s => by
    show DaoliKernelExport.List.cons (f (natOfDn (dnOfNat s)))
      (DaoliKernelExport.listMap.{0, 0} DNat Obs (fun dn => f (natOfDn dn))
        (DaoliKernelExport.steps (dnOfNat (s + 1)) (dnOfNat n))) =
      DaoliKernelExport.List.cons (f s) (dListOfList ((Becoming.steps (s + 1) n).map f))
    rw [natOfDn_dnOfNat, list_map_steps_dn_nat f n (s + 1)]

theorem tracePrefix_nat_to_dn {Obs : Type} (f : Nat → Obs) (T : Nat) :
    DaoliKernelExport.tracePrefix Obs (fun dn => f (natOfDn dn)) (dnOfNat T) =
    dListOfList (Becoming.PremiseRecognition.tracePrefix f T) :=
  list_map_steps_dn_nat f (T + 1) 0

theorem tracePrefix_dn_to_nat {Obs : Type} (f : DNat → Obs) (dT : DNat) :
    listOfDList (DaoliKernelExport.tracePrefix Obs f dT) =
    Becoming.PremiseRecognition.tracePrefix (fun n => f (dnOfNat n)) (natOfDn dT) := by
  have h := list_map_steps_nat_dn f (natOfDn dT + 1) 0
  have hd : dnOfNat (natOfDn dT + 1) = DNat.succ dT := congrArg DNat.succ (dnOfNat_natOfDn dT)
  show listOfDList (DaoliKernelExport.listMap.{0, 0} DNat Obs f (DaoliKernelExport.steps DNat.zero (DNat.succ dT))) =
    (Becoming.steps 0 (natOfDn dT + 1)).map (fun k => f (dnOfNat k))
  rw [← hd]
  have h2 := congrArg listOfDList h
  rw [listOfDList_dListOfList] at h2
  exact h2

noncomputable def dPMOfPM {Obs : Type} (m : Becoming.PremiseRecognition.PremiseMonitor Obs) :
    DaoliKernelExport.PremiseMonitor Obs :=
  DaoliKernelExport.PremiseMonitor.mk (fun l => dbOfBool (m.refutes (listOfDList l)))

noncomputable def pmOfDPM {Obs : Type} (m : DaoliKernelExport.PremiseMonitor Obs) :
    Becoming.PremiseRecognition.PremiseMonitor Obs :=
  ⟨fun l => boolOfDb (DaoliKernelExport.PremiseMonitor.refutes Obs m (dListOfList l))⟩

noncomputable def dPlantCtrlOfPlantCtrl {S : Type} (P : Becoming.SeamLoop.MonitorControlledPlant S) :
    DaoliKernelExport.MonitorControlledPlant S :=
  DaoliKernelExport.MonitorControlledPlant.mk
    (fun s => dnOfNat (P.res s))
    (fun dn s => P.drainStep (natOfDn dn) s)
    P.switchStep
    P.safeStep

noncomputable def plantCtrlOfDPlantCtrl {S : Type} (P : DaoliKernelExport.MonitorControlledPlant S) :
    Becoming.SeamLoop.MonitorControlledPlant S :=
  ⟨fun s => natOfDn (DaoliKernelExport.MonitorControlledPlant.res S P s),
   fun n s => DaoliKernelExport.MonitorControlledPlant.drainStep S P (dnOfNat n) s,
   DaoliKernelExport.MonitorControlledPlant.switchStep S P,
   DaoliKernelExport.MonitorControlledPlant.safeStep S P⟩

noncomputable def dLoopOfLoop {S Obs : Type} (ls : Becoming.SeamLoop.LoopState S Obs) :
    DaoliKernelExport.LoopState S Obs :=
  DaoliKernelExport.LoopState.mk ls.1 (dbOfBool ls.2.1) (dListOfList ls.2.2)

noncomputable def loopOfDLoop {S Obs : Type} (ls : DaoliKernelExport.LoopState S Obs) :
    Becoming.SeamLoop.LoopState S Obs :=
  (DaoliKernelExport.LoopState.plant S Obs ls,
   boolOfDb (DaoliKernelExport.LoopState.switched S Obs ls),
   listOfDList (DaoliKernelExport.LoopState.history S Obs ls))

theorem switched_dLoop {S Obs : Type} (ls : Becoming.SeamLoop.LoopState S Obs) :
    DaoliKernelExport.LoopState.switched S Obs (dLoopOfLoop ls) = dbOfBool ls.2.1 := by
  rcases ls with ⟨_, _, _⟩; rfl

theorem plant_dLoop {S Obs : Type} (ls : Becoming.SeamLoop.LoopState S Obs) :
    DaoliKernelExport.LoopState.plant S Obs (dLoopOfLoop ls) = ls.1 := by
  rcases ls with ⟨_, _, _⟩; rfl

theorem rawDrainOrbit_nat_to_dn {S : Type}
    (P : Becoming.SeamLoop.MonitorControlledPlant S) (s0 : S) :
    ∀ n : Nat,
      DaoliKernelExport.rawDrainOrbit S (dPlantCtrlOfPlantCtrl P) s0 (dnOfNat n) =
      Becoming.SeamLoop.rawDrainOrbit P s0 n
  | 0 => rfl
  | n + 1 => by
    show P.drainStep (natOfDn (dnOfNat n))
      (DaoliKernelExport.rawDrainOrbit S (dPlantCtrlOfPlantCtrl P) s0 (dnOfNat n)) =
      P.drainStep n (Becoming.SeamLoop.rawDrainOrbit P s0 n)
    rw [natOfDn_dnOfNat, rawDrainOrbit_nat_to_dn P s0 n]

theorem rawDrainOrbit_dn_to_nat {S : Type}
    (P : DaoliKernelExport.MonitorControlledPlant S) (s0 : S) :
    ∀ dn : DNat,
      Becoming.SeamLoop.rawDrainOrbit (plantCtrlOfDPlantCtrl P) s0 (natOfDn dn) =
      DaoliKernelExport.rawDrainOrbit S P s0 dn
  | DNat.zero => rfl
  | DNat.succ dn => by
    show DaoliKernelExport.MonitorControlledPlant.drainStep S P (dnOfNat (natOfDn dn))
      (Becoming.SeamLoop.rawDrainOrbit (plantCtrlOfDPlantCtrl P) s0 (natOfDn dn)) =
      DaoliKernelExport.MonitorControlledPlant.drainStep S P dn
        (DaoliKernelExport.rawDrainOrbit S P s0 dn)
    rw [dnOfNat_natOfDn, rawDrainOrbit_dn_to_nat P s0 dn]

theorem monitorLoopStep_nat_to_dn {S Obs : Type}
    (P : Becoming.SeamLoop.MonitorControlledPlant S) (obs : S → Obs)
    (m : Becoming.PremiseRecognition.PremiseMonitor Obs) (n : Nat)
    (ls : Becoming.SeamLoop.LoopState S Obs) :
    DaoliKernelExport.monitorLoopStep S Obs (dPlantCtrlOfPlantCtrl P) obs (dPMOfPM m)
      (dnOfNat n) (dLoopOfLoop ls) =
    dLoopOfLoop (Becoming.SeamLoop.monitorLoopStep P obs m n ls) := by
  rcases ls with ⟨pl, sw, hist⟩
  cases sw
  · cases hRef : m.refutes hist
    · unfold DaoliKernelExport.monitorLoopStep Becoming.SeamLoop.monitorLoopStep
      dsimp only
      have hSwF : DaoliKernelExport.LoopState.switched S Obs (dLoopOfLoop (pl, false, hist)) = DBool.bfalse := rfl
      have hHist : DaoliKernelExport.LoopState.history S Obs (dLoopOfLoop (pl, false, hist)) = dListOfList hist := rfl
      have hPl : DaoliKernelExport.LoopState.plant S Obs (dLoopOfLoop (pl, false, hist)) = pl := rfl
      have hRefD : DaoliKernelExport.PremiseMonitor.refutes Obs (dPMOfPM m) (dListOfList hist) = DBool.bfalse := by
        show dbOfBool (m.refutes (listOfDList (dListOfList hist))) = DBool.bfalse
        rw [listOfDList_dListOfList, hRef]; rfl
      rw [hSwF, hHist, hPl, hRefD, hRef]
      change DaoliKernelExport.LoopState.mk (P.drainStep (natOfDn (dnOfNat n)) pl) DBool.bfalse
        (DaoliKernelExport.listAppend.{0} Obs (dListOfList hist) (dListOfList [obs (P.drainStep (natOfDn (dnOfNat n)) pl)])) =
        DaoliKernelExport.LoopState.mk (P.drainStep n pl) DBool.bfalse (dListOfList (hist ++ [obs (P.drainStep n pl)]))
      rw [natOfDn_dnOfNat, dListOfList_append]
    · have _ : m.refutes (listOfDList (dListOfList hist)) = true := by
        rw [listOfDList_dListOfList]; exact hRef
      unfold DaoliKernelExport.monitorLoopStep Becoming.SeamLoop.monitorLoopStep
      dsimp only
      have hSwF : DaoliKernelExport.LoopState.switched S Obs (dLoopOfLoop (pl, false, hist)) = DBool.bfalse := rfl
      have hHist : DaoliKernelExport.LoopState.history S Obs (dLoopOfLoop (pl, false, hist)) = dListOfList hist := rfl
      have hPl : DaoliKernelExport.LoopState.plant S Obs (dLoopOfLoop (pl, false, hist)) = pl := rfl
      have hRefD : DaoliKernelExport.PremiseMonitor.refutes Obs (dPMOfPM m) (dListOfList hist) = DBool.btrue := by
        show dbOfBool (m.refutes (listOfDList (dListOfList hist))) = DBool.btrue
        rw [listOfDList_dListOfList, hRef]; rfl
      rw [hSwF, hHist, hPl, hRefD, hRef]
      dsimp only
      show DaoliKernelExport.LoopState.mk (P.switchStep pl) DBool.btrue
        (DaoliKernelExport.listAppend.{0} Obs (dListOfList hist) (dListOfList [obs (P.switchStep pl)])) =
        DaoliKernelExport.LoopState.mk (P.switchStep pl) DBool.btrue (dListOfList (hist ++ [obs (P.switchStep pl)]))
      rw [dListOfList_append]
  · unfold DaoliKernelExport.monitorLoopStep Becoming.SeamLoop.monitorLoopStep
    dsimp only
    have hSwT : DaoliKernelExport.LoopState.switched S Obs (dLoopOfLoop (pl, true, hist)) = DBool.btrue := rfl
    have hHist : DaoliKernelExport.LoopState.history S Obs (dLoopOfLoop (pl, true, hist)) = dListOfList hist := rfl
    have hPl : DaoliKernelExport.LoopState.plant S Obs (dLoopOfLoop (pl, true, hist)) = pl := rfl
    rw [hSwT, hHist, hPl]
    dsimp only
    show DaoliKernelExport.LoopState.mk (P.safeStep pl) DBool.btrue
      (DaoliKernelExport.listAppend.{0} Obs (dListOfList hist) (dListOfList [obs (P.safeStep pl)])) =
      DaoliKernelExport.LoopState.mk (P.safeStep pl) DBool.btrue (dListOfList (hist ++ [obs (P.safeStep pl)]))
    rw [dListOfList_append]

theorem monitorControlledOrbit_nat_to_dn {S Obs : Type}
    (P : Becoming.SeamLoop.MonitorControlledPlant S) (obs : S → Obs)
    (m : Becoming.PremiseRecognition.PremiseMonitor Obs) (s0 : S) :
    ∀ n : Nat,
      DaoliKernelExport.monitorControlledOrbit S Obs (dPlantCtrlOfPlantCtrl P) obs (dPMOfPM m) s0 (dnOfNat n) =
      dLoopOfLoop (Becoming.SeamLoop.monitorControlledOrbit P obs m s0 n)
  | 0 => rfl
  | n + 1 => by
    show DaoliKernelExport.monitorLoopStep S Obs (dPlantCtrlOfPlantCtrl P) obs (dPMOfPM m) (dnOfNat n)
      (DaoliKernelExport.monitorControlledOrbit S Obs (dPlantCtrlOfPlantCtrl P) obs (dPMOfPM m) s0 (dnOfNat n)) =
      dLoopOfLoop (Becoming.SeamLoop.monitorLoopStep P obs m n (Becoming.SeamLoop.monitorControlledOrbit P obs m s0 n))
    rw [monitorControlledOrbit_nat_to_dn P obs m s0 n, monitorLoopStep_nat_to_dn]

theorem monitorLoopStep_dn_to_nat {S Obs : Type}
    (P : DaoliKernelExport.MonitorControlledPlant S) (obs : S → Obs)
    (m : DaoliKernelExport.PremiseMonitor Obs) (dn : DNat)
    (ls : DaoliKernelExport.LoopState S Obs) :
    Becoming.SeamLoop.monitorLoopStep (plantCtrlOfDPlantCtrl P) obs (pmOfDPM m) (natOfDn dn) (loopOfDLoop ls) =
    loopOfDLoop (DaoliKernelExport.monitorLoopStep S Obs P obs m dn ls) := by
  cases ls with
  | mk pl sw hist =>
    cases sw
    · cases hRef : DaoliKernelExport.PremiseMonitor.refutes Obs m hist
      · have hRefB : (pmOfDPM m).refutes (listOfDList hist) = false := by
          show boolOfDb (DaoliKernelExport.PremiseMonitor.refutes Obs m (dListOfList (listOfDList hist))) = false
          rw [dListOfList_listOfDList, hRef]; rfl
        have hSwF : DaoliKernelExport.LoopState.switched S Obs (DaoliKernelExport.LoopState.mk pl DBool.bfalse hist) = DBool.bfalse := rfl
        have hHist : DaoliKernelExport.LoopState.history S Obs (DaoliKernelExport.LoopState.mk pl DBool.bfalse hist) = hist := rfl
        have hPl : DaoliKernelExport.LoopState.plant S Obs (DaoliKernelExport.LoopState.mk pl DBool.bfalse hist) = pl := rfl
        have hLhs : Becoming.SeamLoop.monitorLoopStep (plantCtrlOfDPlantCtrl P) obs (pmOfDPM m) (natOfDn dn)
            (loopOfDLoop (DaoliKernelExport.LoopState.mk pl DBool.bfalse hist)) =
            (DaoliKernelExport.MonitorControlledPlant.drainStep S P dn pl, false,
              listOfDList hist ++ [obs (DaoliKernelExport.MonitorControlledPlant.drainStep S P dn pl)]) := by
          unfold Becoming.SeamLoop.monitorLoopStep
          have hSwL : (loopOfDLoop (DaoliKernelExport.LoopState.mk pl DBool.bfalse hist)).2.1 = false := by
            show boolOfDb (DaoliKernelExport.LoopState.switched S Obs (DaoliKernelExport.LoopState.mk pl DBool.bfalse hist)) = false
            rw [hSwF]; rfl
          have hRefL : (pmOfDPM m).refutes (loopOfDLoop (DaoliKernelExport.LoopState.mk pl DBool.bfalse hist)).2.2 = false := by
            show (pmOfDPM m).refutes (listOfDList (DaoliKernelExport.LoopState.history S Obs (DaoliKernelExport.LoopState.mk pl DBool.bfalse hist))) = false
            rw [hHist, hRefB]
          rw [if_neg (by rw [hSwL]; exact Bool.false_ne_true), if_neg (by rw [hRefL]; exact Bool.false_ne_true)]
          show (DaoliKernelExport.MonitorControlledPlant.drainStep S P (dnOfNat (natOfDn dn))
              (DaoliKernelExport.LoopState.plant S Obs (DaoliKernelExport.LoopState.mk pl DBool.bfalse hist)),
              false,
              listOfDList (DaoliKernelExport.LoopState.history S Obs (DaoliKernelExport.LoopState.mk pl DBool.bfalse hist)) ++
                [obs (DaoliKernelExport.MonitorControlledPlant.drainStep S P (dnOfNat (natOfDn dn))
                  (DaoliKernelExport.LoopState.plant S Obs (DaoliKernelExport.LoopState.mk pl DBool.bfalse hist)))]) = _
          rw [dnOfNat_natOfDn, hPl, hHist]
        have hRhs : loopOfDLoop (DaoliKernelExport.monitorLoopStep S Obs P obs m dn
            (DaoliKernelExport.LoopState.mk pl DBool.bfalse hist)) =
            (DaoliKernelExport.MonitorControlledPlant.drainStep S P dn pl, false,
              listOfDList hist ++ [obs (DaoliKernelExport.MonitorControlledPlant.drainStep S P dn pl)]) := by
          unfold DaoliKernelExport.monitorLoopStep
          rw [hSwF, hHist, hPl, hRef]
          dsimp only
          show loopOfDLoop (DaoliKernelExport.LoopState.mk (DaoliKernelExport.MonitorControlledPlant.drainStep S P dn pl) DBool.bfalse
              (DaoliKernelExport.listAppend.{0} Obs hist
                (DaoliKernelExport.List.cons (obs (DaoliKernelExport.MonitorControlledPlant.drainStep S P dn pl)) DaoliKernelExport.List.nil))) = _
          have hP1 : DaoliKernelExport.LoopState.plant S Obs (DaoliKernelExport.LoopState.mk (DaoliKernelExport.MonitorControlledPlant.drainStep S P dn pl) DBool.bfalse
              (DaoliKernelExport.listAppend.{0} Obs hist
                (DaoliKernelExport.List.cons (obs (DaoliKernelExport.MonitorControlledPlant.drainStep S P dn pl)) DaoliKernelExport.List.nil))) =
              DaoliKernelExport.MonitorControlledPlant.drainStep S P dn pl := rfl
          have hS1 : DaoliKernelExport.LoopState.switched S Obs (DaoliKernelExport.LoopState.mk (DaoliKernelExport.MonitorControlledPlant.drainStep S P dn pl) DBool.bfalse
              (DaoliKernelExport.listAppend.{0} Obs hist
                (DaoliKernelExport.List.cons (obs (DaoliKernelExport.MonitorControlledPlant.drainStep S P dn pl)) DaoliKernelExport.List.nil))) =
              DBool.bfalse := rfl
          have hH1 : DaoliKernelExport.LoopState.history S Obs (DaoliKernelExport.LoopState.mk (DaoliKernelExport.MonitorControlledPlant.drainStep S P dn pl) DBool.bfalse
              (DaoliKernelExport.listAppend.{0} Obs hist
                (DaoliKernelExport.List.cons (obs (DaoliKernelExport.MonitorControlledPlant.drainStep S P dn pl)) DaoliKernelExport.List.nil))) =
              DaoliKernelExport.listAppend.{0} Obs hist
                (DaoliKernelExport.List.cons (obs (DaoliKernelExport.MonitorControlledPlant.drainStep S P dn pl)) DaoliKernelExport.List.nil) := rfl
          unfold loopOfDLoop
          rw [hP1, hS1, hH1, listOfDList_append]
          rfl
        rw [hLhs, hRhs]
      · have hRefB : (pmOfDPM m).refutes (listOfDList hist) = true := by
          show boolOfDb (DaoliKernelExport.PremiseMonitor.refutes Obs m (dListOfList (listOfDList hist))) = true
          rw [dListOfList_listOfDList, hRef]; rfl
        have hSwF : DaoliKernelExport.LoopState.switched S Obs (DaoliKernelExport.LoopState.mk pl DBool.bfalse hist) = DBool.bfalse := rfl
        have hHist : DaoliKernelExport.LoopState.history S Obs (DaoliKernelExport.LoopState.mk pl DBool.bfalse hist) = hist := rfl
        have hPl : DaoliKernelExport.LoopState.plant S Obs (DaoliKernelExport.LoopState.mk pl DBool.bfalse hist) = pl := rfl
        have hLhs : Becoming.SeamLoop.monitorLoopStep (plantCtrlOfDPlantCtrl P) obs (pmOfDPM m) (natOfDn dn)
            (loopOfDLoop (DaoliKernelExport.LoopState.mk pl DBool.bfalse hist)) =
            (DaoliKernelExport.MonitorControlledPlant.switchStep S P pl, true,
              listOfDList hist ++ [obs (DaoliKernelExport.MonitorControlledPlant.switchStep S P pl)]) := by
          unfold Becoming.SeamLoop.monitorLoopStep
          have hSwL : (loopOfDLoop (DaoliKernelExport.LoopState.mk pl DBool.bfalse hist)).2.1 = false := by
            show boolOfDb (DaoliKernelExport.LoopState.switched S Obs (DaoliKernelExport.LoopState.mk pl DBool.bfalse hist)) = false
            rw [hSwF]; rfl
          have hRefL : (pmOfDPM m).refutes (loopOfDLoop (DaoliKernelExport.LoopState.mk pl DBool.bfalse hist)).2.2 = true := by
            show (pmOfDPM m).refutes (listOfDList (DaoliKernelExport.LoopState.history S Obs (DaoliKernelExport.LoopState.mk pl DBool.bfalse hist))) = true
            rw [hHist, hRefB]
          rw [if_neg (by rw [hSwL]; exact Bool.false_ne_true), if_pos hRefL]
          show (DaoliKernelExport.MonitorControlledPlant.switchStep S P
              (DaoliKernelExport.LoopState.plant S Obs (DaoliKernelExport.LoopState.mk pl DBool.bfalse hist)),
              true,
              listOfDList (DaoliKernelExport.LoopState.history S Obs (DaoliKernelExport.LoopState.mk pl DBool.bfalse hist)) ++
                [obs (DaoliKernelExport.MonitorControlledPlant.switchStep S P
                  (DaoliKernelExport.LoopState.plant S Obs (DaoliKernelExport.LoopState.mk pl DBool.bfalse hist)))]) = _
          rw [hPl, hHist]
        have hRhs : loopOfDLoop (DaoliKernelExport.monitorLoopStep S Obs P obs m dn
            (DaoliKernelExport.LoopState.mk pl DBool.bfalse hist)) =
            (DaoliKernelExport.MonitorControlledPlant.switchStep S P pl, true,
              listOfDList hist ++ [obs (DaoliKernelExport.MonitorControlledPlant.switchStep S P pl)]) := by
          unfold DaoliKernelExport.monitorLoopStep
          rw [hSwF, hHist, hPl, hRef]
          dsimp only
          have hP1 : DaoliKernelExport.LoopState.plant S Obs (DaoliKernelExport.LoopState.mk (DaoliKernelExport.MonitorControlledPlant.switchStep S P pl) DBool.btrue
              (DaoliKernelExport.listAppend.{0} Obs hist
                (DaoliKernelExport.List.cons (obs (DaoliKernelExport.MonitorControlledPlant.switchStep S P pl)) DaoliKernelExport.List.nil))) =
              DaoliKernelExport.MonitorControlledPlant.switchStep S P pl := rfl
          have hS1 : DaoliKernelExport.LoopState.switched S Obs (DaoliKernelExport.LoopState.mk (DaoliKernelExport.MonitorControlledPlant.switchStep S P pl) DBool.btrue
              (DaoliKernelExport.listAppend.{0} Obs hist
                (DaoliKernelExport.List.cons (obs (DaoliKernelExport.MonitorControlledPlant.switchStep S P pl)) DaoliKernelExport.List.nil))) =
              DBool.btrue := rfl
          have hH1 : DaoliKernelExport.LoopState.history S Obs (DaoliKernelExport.LoopState.mk (DaoliKernelExport.MonitorControlledPlant.switchStep S P pl) DBool.btrue
              (DaoliKernelExport.listAppend.{0} Obs hist
                (DaoliKernelExport.List.cons (obs (DaoliKernelExport.MonitorControlledPlant.switchStep S P pl)) DaoliKernelExport.List.nil))) =
              DaoliKernelExport.listAppend.{0} Obs hist
                (DaoliKernelExport.List.cons (obs (DaoliKernelExport.MonitorControlledPlant.switchStep S P pl)) DaoliKernelExport.List.nil) := rfl
          unfold loopOfDLoop
          rw [hP1, hS1, hH1, listOfDList_append]
          rfl
        rw [hLhs, hRhs]
    · have hSwT : DaoliKernelExport.LoopState.switched S Obs (DaoliKernelExport.LoopState.mk pl DBool.btrue hist) = DBool.btrue := rfl
      have hHist : DaoliKernelExport.LoopState.history S Obs (DaoliKernelExport.LoopState.mk pl DBool.btrue hist) = hist := rfl
      have hPl : DaoliKernelExport.LoopState.plant S Obs (DaoliKernelExport.LoopState.mk pl DBool.btrue hist) = pl := rfl
      have hLhs : Becoming.SeamLoop.monitorLoopStep (plantCtrlOfDPlantCtrl P) obs (pmOfDPM m) (natOfDn dn)
          (loopOfDLoop (DaoliKernelExport.LoopState.mk pl DBool.btrue hist)) =
          (DaoliKernelExport.MonitorControlledPlant.safeStep S P pl, true,
            listOfDList hist ++ [obs (DaoliKernelExport.MonitorControlledPlant.safeStep S P pl)]) := by
        unfold Becoming.SeamLoop.monitorLoopStep
        have hSwL : (loopOfDLoop (DaoliKernelExport.LoopState.mk pl DBool.btrue hist)).2.1 = true := by
          show boolOfDb (DaoliKernelExport.LoopState.switched S Obs (DaoliKernelExport.LoopState.mk pl DBool.btrue hist)) = true
          rw [hSwT]; rfl
        rw [if_pos hSwL]
        show (DaoliKernelExport.MonitorControlledPlant.safeStep S P
            (DaoliKernelExport.LoopState.plant S Obs (DaoliKernelExport.LoopState.mk pl DBool.btrue hist)),
            true,
            listOfDList (DaoliKernelExport.LoopState.history S Obs (DaoliKernelExport.LoopState.mk pl DBool.btrue hist)) ++
              [obs (DaoliKernelExport.MonitorControlledPlant.safeStep S P
                (DaoliKernelExport.LoopState.plant S Obs (DaoliKernelExport.LoopState.mk pl DBool.btrue hist)))]) = _
        rw [hPl, hHist]
      have hRhs : loopOfDLoop (DaoliKernelExport.monitorLoopStep S Obs P obs m dn
          (DaoliKernelExport.LoopState.mk pl DBool.btrue hist)) =
          (DaoliKernelExport.MonitorControlledPlant.safeStep S P pl, true,
            listOfDList hist ++ [obs (DaoliKernelExport.MonitorControlledPlant.safeStep S P pl)]) := by
        unfold DaoliKernelExport.monitorLoopStep
        rw [hSwT, hHist, hPl]
        dsimp only
        have hP1 : DaoliKernelExport.LoopState.plant S Obs (DaoliKernelExport.LoopState.mk (DaoliKernelExport.MonitorControlledPlant.safeStep S P pl) DBool.btrue
            (DaoliKernelExport.listAppend.{0} Obs hist
              (DaoliKernelExport.List.cons (obs (DaoliKernelExport.MonitorControlledPlant.safeStep S P pl)) DaoliKernelExport.List.nil))) =
            DaoliKernelExport.MonitorControlledPlant.safeStep S P pl := rfl
        have hS1 : DaoliKernelExport.LoopState.switched S Obs (DaoliKernelExport.LoopState.mk (DaoliKernelExport.MonitorControlledPlant.safeStep S P pl) DBool.btrue
            (DaoliKernelExport.listAppend.{0} Obs hist
              (DaoliKernelExport.List.cons (obs (DaoliKernelExport.MonitorControlledPlant.safeStep S P pl)) DaoliKernelExport.List.nil))) =
            DBool.btrue := rfl
        have hH1 : DaoliKernelExport.LoopState.history S Obs (DaoliKernelExport.LoopState.mk (DaoliKernelExport.MonitorControlledPlant.safeStep S P pl) DBool.btrue
            (DaoliKernelExport.listAppend.{0} Obs hist
              (DaoliKernelExport.List.cons (obs (DaoliKernelExport.MonitorControlledPlant.safeStep S P pl)) DaoliKernelExport.List.nil))) =
            DaoliKernelExport.listAppend.{0} Obs hist
              (DaoliKernelExport.List.cons (obs (DaoliKernelExport.MonitorControlledPlant.safeStep S P pl)) DaoliKernelExport.List.nil) := rfl
        unfold loopOfDLoop
        rw [hP1, hS1, hH1, listOfDList_append]
        rfl
      rw [hLhs, hRhs]

theorem monitorControlledOrbit_dn_to_nat {S Obs : Type}
    (P : DaoliKernelExport.MonitorControlledPlant S) (obs : S → Obs)
    (m : DaoliKernelExport.PremiseMonitor Obs) (s0 : S) :
    ∀ dn : DNat,
      Becoming.SeamLoop.monitorControlledOrbit (plantCtrlOfDPlantCtrl P) obs (pmOfDPM m) s0 (natOfDn dn) =
      loopOfDLoop (DaoliKernelExport.monitorControlledOrbit S Obs P obs m s0 dn)
  | DNat.zero => rfl
  | DNat.succ dn => by
    show Becoming.SeamLoop.monitorLoopStep (plantCtrlOfDPlantCtrl P) obs (pmOfDPM m) (natOfDn dn)
      (Becoming.SeamLoop.monitorControlledOrbit (plantCtrlOfDPlantCtrl P) obs (pmOfDPM m) s0 (natOfDn dn)) =
      loopOfDLoop (DaoliKernelExport.monitorLoopStep S Obs P obs m dn
        (DaoliKernelExport.monitorControlledOrbit S Obs P obs m s0 dn))
    rw [monitorControlledOrbit_dn_to_nat P obs m s0 dn, monitorLoopStep_dn_to_nat]

noncomputable def dFphOfFph (h : Becoming.PerformativeRecognition.FinitePlantHistory) :
    DaoliKernelExport.FinitePlantHistory :=
  DaoliKernelExport.FinitePlantHistory.mk
    (fun dn => dnOfNat (h.obsTrace (natOfDn dn)))
    (dnOfNat h.finalSub)

noncomputable def fphOfDFph (h : DaoliKernelExport.FinitePlantHistory) :
    Becoming.PerformativeRecognition.FinitePlantHistory :=
  ⟨fun n => natOfDn (DaoliKernelExport.FinitePlantHistory.obsTrace h (dnOfNat n)),
   natOfDn (DaoliKernelExport.FinitePlantHistory.finalSub h)⟩

theorem list_map_comp {α β γ : Type} (g : β → γ) (f : α → β) :
    ∀ xs : _root_.List α, (xs.map f).map g = xs.map (fun x => g (f x))
  | [] => rfl
  | x :: xs => congrArg (g (f x) :: ·) (list_map_comp g f xs)

theorem tracePrefix_congr {Obs : Type} {f g : Nat → Obs} (h : ∀ n, f n = g n) (T : Nat) :
    Becoming.PremiseRecognition.tracePrefix f T = Becoming.PremiseRecognition.tracePrefix g T :=
  Becoming.PremiseRecognition.tracePrefix_eq_of_agree (fun t _ => h t)

theorem dlistMap_congr {α β : Type} {f g : α → β} (h : ∀ x, f x = g x) :
    ∀ xs : DaoliKernelExport.List.{0} α,
      DaoliKernelExport.listMap.{0, 0} α β f xs = DaoliKernelExport.listMap.{0, 0} α β g xs
  | DaoliKernelExport.List.nil => rfl
  | DaoliKernelExport.List.cons x xs => by
    show DaoliKernelExport.List.cons (f x) (DaoliKernelExport.listMap.{0, 0} α β f xs) =
      DaoliKernelExport.List.cons (g x) (DaoliKernelExport.listMap.{0, 0} α β g xs)
    rw [h x, dlistMap_congr h xs]

theorem dtracePrefix_congr {Obs : Type} {f g : DNat → Obs} (h : ∀ n, f n = g n) (T : DNat) :
    DaoliKernelExport.tracePrefix Obs f T = DaoliKernelExport.tracePrefix Obs g T :=
  dlistMap_congr h (DaoliKernelExport.steps DNat.zero (DNat.succ T))

theorem obsPrefix_nat_to_dn (T : Nat) (h : Becoming.PerformativeRecognition.FinitePlantHistory) :
    DaoliKernelExport.obsPrefix (dnOfNat T) (dFphOfFph h) =
    dListOfList ((Becoming.PerformativeRecognition.obsPrefix T h).map dnOfNat) := by
  show DaoliKernelExport.tracePrefix DNat (fun dn => dnOfNat (h.obsTrace (natOfDn dn))) (dnOfNat T) =
    dListOfList (((Becoming.steps 0 (T + 1)).map h.obsTrace).map dnOfNat)
  rw [tracePrefix_nat_to_dn (fun n => dnOfNat (h.obsTrace n)) T]
  unfold Becoming.PremiseRecognition.tracePrefix
  rw [list_map_comp dnOfNat h.obsTrace (Becoming.steps 0 (T + 1))]

theorem obsPrefix_dn_to_nat (dT : DNat) (dh : DaoliKernelExport.FinitePlantHistory) :
    (Becoming.PerformativeRecognition.obsPrefix (natOfDn dT) (fphOfDFph dh)).map dnOfNat =
    listOfDList (DaoliKernelExport.obsPrefix dT dh) := by
  show ((Becoming.steps 0 (natOfDn dT + 1)).map
      (fun n => natOfDn (DaoliKernelExport.FinitePlantHistory.obsTrace dh (dnOfNat n)))).map dnOfNat =
    listOfDList (DaoliKernelExport.tracePrefix DNat (DaoliKernelExport.FinitePlantHistory.obsTrace dh) dT)
  rw [list_map_comp dnOfNat _ (Becoming.steps 0 (natOfDn dT + 1))]
  have hElem : ∀ n, dnOfNat (natOfDn (DaoliKernelExport.FinitePlantHistory.obsTrace dh (dnOfNat n))) =
      DaoliKernelExport.FinitePlantHistory.obsTrace dh (dnOfNat n) :=
    fun n => dnOfNat_natOfDn _
  have h1 := tracePrefix_congr hElem (natOfDn dT)
  unfold Becoming.PremiseRecognition.tracePrefix at h1
  rw [h1]
  exact (tracePrefix_dn_to_nat (DaoliKernelExport.FinitePlantHistory.obsTrace dh) dT).symm

-- =============================================================================
-- 1. agree_refutes_factorizing_cert
-- =============================================================================

def agree_refutes_factorizing_cert_wen_stmt : Prop :=
  ∀ (U : Type) (Agree : U → U → Prop) (PropU : U → Prop) (u1 u2 : U),
    Agree u1 u2 → PropU u1 → (PropU u2 → DFalse) →
    ∀ (cert : U → Prop), (∀ x y, Agree x y → cert x → cert y) →
      DAnd ((∀ u, cert u → PropU u) → cert u1 → DFalse)
        (DAnd ((∀ u, PropU u → cert u) → cert u2)
              (DAnd (∀ u, PropU u → cert u) (∀ u, cert u → PropU u) → DFalse))

def agree_refutes_factorizing_cert_becoming_stmt : Prop :=
  ∀ (U : Type) (Agree : U → U → Prop) (PropU : U → Prop) (u1 u2 : U),
    Agree u1 u2 → PropU u1 → ¬ PropU u2 →
    ∀ (cert : U → Prop), (∀ x y, Agree x y → cert x → cert y) →
      ((∀ u, cert u → PropU u) → ¬ cert u1) ∧
      ((∀ u, PropU u → cert u) → cert u2) ∧
      ¬ ((∀ u, PropU u → cert u) ∧ (∀ u, cert u → PropU u))

theorem agree_refutes_factorizing_cert_wen_witness :
    agree_refutes_factorizing_cert_wen_stmt :=
  DaoliKernelExport.agree_refutes_factorizing_cert

theorem agree_refutes_factorizing_cert_becoming_witness :
    agree_refutes_factorizing_cert_becoming_stmt :=
  fun _ _ _ _ _ hAgree hYes hNo cert hResp =>
    Becoming.SeamLoop.agree_refutes_factorizing_cert hAgree hYes hNo cert hResp

theorem agree_refutes_factorizing_cert_equiv :
    agree_refutes_factorizing_cert_wen_stmt ↔
    agree_refutes_factorizing_cert_becoming_stmt := by
  constructor
  · intro h U Agree PropU u1 u2 hAgree hYes hNo cert hResp
    have raw := h U Agree PropU u1 u2 hAgree hYes ((dnot_iff_not _).mpr hNo) cert hResp
    have ⟨h1, rest⟩ := (dand_iff_and _ _).mp raw
    have ⟨h2, h3⟩ := (dand_iff_and _ _).mp rest
    exact ⟨fun hs hc => ((dnot_iff_not _).mp (h1 hs)) hc, h2,
      fun hBoth => ((dnot_iff_not _).mp h3) ((dand_iff_and _ _).mpr hBoth)⟩
  · intro h U Agree PropU u1 u2 hAgree hYes hNo cert hResp
    have ⟨h1, h2, h3⟩ := h U Agree PropU u1 u2 hAgree hYes ((dnot_iff_not _).mp hNo) cert hResp
    refine (dand_iff_and _ _).mpr ⟨fun hs hc => ((dnot_iff_not _).mpr (h1 hs)) hc, ?_⟩
    exact (dand_iff_and _ _).mpr ⟨h2, (dnot_iff_not _).mpr fun hBoth => h3 ((dand_iff_and _ _).mp hBoth)⟩

-- =============================================================================
-- 2. fiberSplit_via_agree_bus
-- =============================================================================

def fiberSplit_via_agree_bus_wen_stmt : Prop :=
  ∀ (U V : Type) (chiMap : U → V) (K : U → Prop),
    DaoliKernelExport.FiberViabilitySplit U V chiMap K →
    ∀ Kq : V → Prop,
      DAnd (∀ u, K u → Kq (chiMap u)) (∀ u, Kq (chiMap u) → K u) → DFalse

def fiberSplit_via_agree_bus_becoming_stmt : Prop :=
  ∀ (U V : Type) (chiMap : U → V) (K : U → Prop),
    Becoming.OplaxHistory.FiberViabilitySplit chiMap K →
    ∀ Kq : V → Prop,
      ¬ ((∀ u, K u → Kq (chiMap u)) ∧ (∀ u, Kq (chiMap u) → K u))

theorem fiberSplit_via_agree_bus_wen_witness :
    fiberSplit_via_agree_bus_wen_stmt :=
  DaoliKernelExport.fiberSplit_via_agree_bus

theorem fiberSplit_via_agree_bus_becoming_witness :
    fiberSplit_via_agree_bus_becoming_stmt :=
  fun _ _ _ _ hSplit Kq =>
    Becoming.SeamLoop.fiberSplit_via_agree_bus hSplit Kq

theorem fiberSplit_via_agree_bus_equiv :
    fiberSplit_via_agree_bus_wen_stmt ↔
    fiberSplit_via_agree_bus_becoming_stmt := by
  constructor
  · intro h U V chiMap K hSplit Kq hBoth
    have ⟨u1, u2, hEq, hK1, hK2⟩ := hSplit
    have hSplitD : DaoliKernelExport.FiberViabilitySplit U V chiMap K :=
      DaoliKernelExport.Exists.mk u1
        (DaoliKernelExport.Exists.mk u2
          (DAnd.conj ((deq_iff_eq _ _).mpr hEq)
            (DAnd.conj hK1 ((dnot_iff_not _).mpr hK2))))
    exact (dnot_iff_not _).mp (h U V chiMap K hSplitD Kq) ((dand_iff_and _ _).mpr hBoth)
  · intro h U V chiMap K hSplit Kq hBoth
    have ⟨u1, hRest1⟩ := (dexists_iff_exists _).mp hSplit
    have ⟨u2, hRest2⟩ := (dexists_iff_exists _).mp hRest1
    have ⟨hEqD, hRest3⟩ := (dand_iff_and _ _).mp hRest2
    have ⟨hK1, hK2D⟩ := (dand_iff_and _ _).mp hRest3
    have hSplitB : Becoming.OplaxHistory.FiberViabilitySplit chiMap K :=
      ⟨u1, u2, (deq_iff_eq _ _).mp hEqD, hK1, (dnot_iff_not _).mp hK2D⟩
    exact (dnot_iff_not _).mpr (h U V chiMap K hSplitB Kq) ((dand_iff_and _ _).mp hBoth)

-- =============================================================================
-- 3. premiseMonitor_via_agree_bus
-- =============================================================================

def premiseMonitor_via_agree_bus_wen_stmt : Prop :=
  ∀ (S Obs : Type) (Premise : (DNat → S) → Prop),
    (∀ f g : DNat → S, (∀ t, DEq.{1} S (f t) (g t)) → Premise f → Premise g) →
    ∀ (obs : S → Obs) (T : DNat) (tr1 tr2 : DNat → S),
      (∀ t, Le t T → DEq.{1} Obs (obs (tr1 t)) (obs (tr2 t))) →
      Premise tr1 → (Premise tr2 → DFalse) →
      ∀ (m : DaoliKernelExport.PremiseMonitor Obs),
        DaoliKernelExport.MonitorSound S Obs Premise obs m →
        DAnd (DEq.{1} DBool (DaoliKernelExport.PremiseMonitor.refutes Obs m
            (DaoliKernelExport.tracePrefix Obs (DaoliKernelExport.upStreamOf S Obs obs tr2) T)) DBool.bfalse)
          (DAnd (DEq.{1} DaoliKernelExport.UndecidedValue (DaoliKernelExport.monitorVerdict Obs m
              (DaoliKernelExport.tracePrefix Obs (DaoliKernelExport.upStreamOf S Obs obs tr2) T)) DaoliKernelExport.UndecidedValue.u)
            ((∀ tr, DEq.{1} DBool (DaoliKernelExport.PremiseMonitor.refutes Obs m
                (DaoliKernelExport.tracePrefix Obs (DaoliKernelExport.upStreamOf S Obs obs tr) T)) DBool.bfalse → Premise tr) → DFalse))

def premiseMonitor_via_agree_bus_becoming_stmt : Prop :=
  ∀ (S Obs : Type) (Premise : (Nat → S) → Prop),
    (∀ f g : Nat → S, (∀ t, f t = g t) → Premise f → Premise g) →
    ∀ (obs : S → Obs) (T : Nat) (tr1 tr2 : Nat → S),
      (∀ t, t ≤ T → obs (tr1 t) = obs (tr2 t)) →
      Premise tr1 → ¬ Premise tr2 →
      ∀ (m : Becoming.PremiseRecognition.PremiseMonitor Obs),
        Becoming.PremiseRecognition.MonitorSound Premise obs m →
        m.refutes (Becoming.PremiseRecognition.tracePrefix (Becoming.PremiseRecognition.upStreamOf obs tr2) T) = false ∧
        Becoming.PremiseRecognition.monitorVerdict m
          (Becoming.PremiseRecognition.tracePrefix (Becoming.PremiseRecognition.upStreamOf obs tr2) T) = Becoming.Undecided.Value.u ∧
        ¬ (∀ tr,
            m.refutes (Becoming.PremiseRecognition.tracePrefix (Becoming.PremiseRecognition.upStreamOf obs tr) T) = false →
            Premise tr)

theorem premiseMonitor_via_agree_bus_wen_witness :
    premiseMonitor_via_agree_bus_wen_stmt :=
  fun S Obs Premise _ obs T tr1 tr2 hAgree hGood hBad m hSound =>
    DaoliKernelExport.premiseMonitor_via_agree_bus S Obs Premise obs T tr1 tr2 hAgree hGood hBad m hSound

theorem premiseMonitor_via_agree_bus_becoming_witness :
    premiseMonitor_via_agree_bus_becoming_stmt :=
  fun _ _ Premise _ obs T _ _ hAgree hGood hBad m hSound =>
    Becoming.SeamLoop.premiseMonitor_via_agree_bus Premise obs T hAgree hGood hBad m hSound

theorem premiseMonitor_via_agree_bus_equiv :
    premiseMonitor_via_agree_bus_wen_stmt ↔
    premiseMonitor_via_agree_bus_becoming_stmt := by
  constructor
  · intro h S Obs Premise hExt obs T tr1 tr2 hAgree hGood hBad m hSound
    let Premise' : (DNat → S) → Prop := fun dtr => Premise (fun n => dtr (dnOfNat n))
    have hExt' : ∀ f g : DNat → S, (∀ t, DEq.{1} S (f t) (g t)) → Premise' f → Premise' g :=
      fun f g hfg hf => hExt _ _ (fun n => (deq_iff_eq _ _).mp (hfg (dnOfNat n))) hf
    have hAgree' : ∀ t, Le t (dnOfNat T) → DEq.{1} Obs (obs (tr1 (natOfDn t))) (obs (tr2 (natOfDn t))) := by
      intro t ht
      have hLe : natOfDn t ≤ T := (le_iff_nat_le (natOfDn t) T).mp (by rw [dnOfNat_natOfDn]; exact ht)
      exact (deq_iff_eq _ _).mpr (hAgree (natOfDn t) hLe)
    have hGood' : Premise' (fun d => tr1 (natOfDn d)) :=
      hExt tr1 _ (fun n => by show tr1 n = tr1 (natOfDn (dnOfNat n)); rw [natOfDn_dnOfNat]) hGood
    have hBad' : Premise' (fun d => tr2 (natOfDn d)) → DFalse :=
      (dnot_iff_not _).mpr fun hp => hBad (hExt _ tr2 (fun n => by show tr2 (natOfDn (dnOfNat n)) = tr2 n; rw [natOfDn_dnOfNat]) hp)
    have hSound' : DaoliKernelExport.MonitorSound S Obs Premise' obs (dPMOfPM m) := by
      intro dtr dT hP
      have hB := hSound (fun n => dtr (dnOfNat n)) (natOfDn dT) hP
      show DEq.{1} DBool (dbOfBool (m.refutes (listOfDList (DaoliKernelExport.tracePrefix Obs
          (DaoliKernelExport.upStreamOf S Obs obs dtr) dT)))) DBool.bfalse
      rw [tracePrefix_dn_to_nat]
      exact (deq_iff_eq _ _).mpr (congrArg dbOfBool hB)
    have raw := h S Obs Premise' hExt' obs (dnOfNat T) (fun d => tr1 (natOfDn d)) (fun d => tr2 (natOfDn d))
      hAgree' hGood' hBad' (dPMOfPM m) hSound'
    have ⟨hRefD, rest⟩ := (dand_iff_and _ _).mp raw
    have ⟨_, hImpD⟩ := (dand_iff_and _ _).mp rest
    have hPref2 : listOfDList (DaoliKernelExport.tracePrefix Obs
        (DaoliKernelExport.upStreamOf S Obs obs (fun d => tr2 (natOfDn d))) (dnOfNat T)) =
        Becoming.PremiseRecognition.tracePrefix (Becoming.PremiseRecognition.upStreamOf obs tr2) T := by
      rw [tracePrefix_dn_to_nat, natOfDn_dnOfNat]
      exact tracePrefix_congr (fun n => by show obs (tr2 (natOfDn (dnOfNat n))) = obs (tr2 n); rw [natOfDn_dnOfNat]) T
    have hRefB : m.refutes (Becoming.PremiseRecognition.tracePrefix
        (Becoming.PremiseRecognition.upStreamOf obs tr2) T) = false := by
      have eq1 := congrArg boolOfDb ((deq_iff_eq _ _).mp hRefD)
      change boolOfDb (dbOfBool (m.refutes (listOfDList (DaoliKernelExport.tracePrefix Obs
        (DaoliKernelExport.upStreamOf S Obs obs (fun d => tr2 (natOfDn d))) (dnOfNat T))))) = false at eq1
      rw [boolOfDb_dbOfBool, hPref2] at eq1
      exact eq1
    have hVerB : Becoming.PremiseRecognition.monitorVerdict m
        (Becoming.PremiseRecognition.tracePrefix (Becoming.PremiseRecognition.upStreamOf obs tr2) T) =
        Becoming.Undecided.Value.u := by
      unfold Becoming.PremiseRecognition.monitorVerdict
      rw [hRefB]; rfl
    refine ⟨hRefB, hVerB, fun hAll => (dnot_iff_not _).mp hImpD fun dtr hDr => ?_⟩
    have eqDr := congrArg boolOfDb ((deq_iff_eq _ _).mp hDr)
    change boolOfDb (dbOfBool (m.refutes (listOfDList (DaoliKernelExport.tracePrefix Obs
      (DaoliKernelExport.upStreamOf S Obs obs dtr) (dnOfNat T))))) = false at eqDr
    rw [boolOfDb_dbOfBool, tracePrefix_dn_to_nat, natOfDn_dnOfNat] at eqDr
    exact hAll (fun n => dtr (dnOfNat n)) eqDr
  · intro h S Obs Premise hExt obs T tr1 tr2 hAgree hGood hBad m hSound
    let Premise' : (Nat → S) → Prop := fun tr => Premise (fun d => tr (natOfDn d))
    have hExt' : ∀ f g : Nat → S, (∀ t, f t = g t) → Premise' f → Premise' g :=
      fun f g hfg hf => hExt _ _ (fun d => (deq_iff_eq _ _).mpr (hfg (natOfDn d))) hf
    have hAgree' : ∀ t, t ≤ natOfDn T → obs (tr1 (dnOfNat t)) = obs (tr2 (dnOfNat t)) := by
      intro t ht
      have hLe : Le (dnOfNat t) T := (le_iff_nat_le_d (dnOfNat t) T).mpr (by rw [natOfDn_dnOfNat]; exact ht)
      exact (deq_iff_eq _ _).mp (hAgree (dnOfNat t) hLe)
    have hGood' : Premise' (fun n => tr1 (dnOfNat n)) :=
      hExt tr1 _ (fun d => (deq_iff_eq _ _).mpr (by show tr1 d = tr1 (dnOfNat (natOfDn d)); rw [dnOfNat_natOfDn])) hGood
    have hBad' : ¬ Premise' (fun n => tr2 (dnOfNat n)) :=
      fun hp => (dnot_iff_not _).mp hBad (hExt _ tr2 (fun d => (deq_iff_eq _ _).mpr (by show tr2 (dnOfNat (natOfDn d)) = tr2 d; rw [dnOfNat_natOfDn])) hp)
    have hSound' : Becoming.PremiseRecognition.MonitorSound Premise' obs (pmOfDPM m) := by
      intro tr t hP
      have hD := hSound (fun d => tr (natOfDn d)) (dnOfNat t) hP
      show boolOfDb (DaoliKernelExport.PremiseMonitor.refutes Obs m
          (dListOfList (Becoming.PremiseRecognition.tracePrefix (Becoming.PremiseRecognition.upStreamOf obs tr) t))) = false
      rw [← tracePrefix_nat_to_dn]
      exact congrArg boolOfDb ((deq_iff_eq _ _).mp hD)
    have ⟨hRefB, _, hImpB⟩ := h S Obs Premise' hExt' obs (natOfDn T)
      (fun n => tr1 (dnOfNat n)) (fun n => tr2 (dnOfNat n)) hAgree' hGood' hBad' (pmOfDPM m) hSound'
    have hPref2D : dListOfList (Becoming.PremiseRecognition.tracePrefix
        (Becoming.PremiseRecognition.upStreamOf obs (fun n => tr2 (dnOfNat n))) (natOfDn T)) =
        DaoliKernelExport.tracePrefix Obs (DaoliKernelExport.upStreamOf S Obs obs tr2) T := by
      rw [← tracePrefix_nat_to_dn, dnOfNat_natOfDn]
      exact dtracePrefix_congr (fun d => by show obs (tr2 (dnOfNat (natOfDn d))) = obs (tr2 d); rw [dnOfNat_natOfDn]) T
    have hRefD : DEq.{1} DBool (DaoliKernelExport.PremiseMonitor.refutes Obs m
        (DaoliKernelExport.tracePrefix Obs (DaoliKernelExport.upStreamOf S Obs obs tr2) T)) DBool.bfalse := by
      have eq1 := congrArg dbOfBool hRefB
      change dbOfBool (boolOfDb (DaoliKernelExport.PremiseMonitor.refutes Obs m
        (dListOfList (Becoming.PremiseRecognition.tracePrefix
          (Becoming.PremiseRecognition.upStreamOf obs (fun n => tr2 (dnOfNat n))) (natOfDn T))))) = DBool.bfalse at eq1
      rw [dbOfBool_boolOfDb, hPref2D] at eq1
      exact (deq_iff_eq _ _).mpr eq1
    have hVerD : DEq.{1} DaoliKernelExport.UndecidedValue
        (DaoliKernelExport.monitorVerdict Obs m
          (DaoliKernelExport.tracePrefix Obs (DaoliKernelExport.upStreamOf S Obs obs tr2) T))
        DaoliKernelExport.UndecidedValue.u := by
      unfold DaoliKernelExport.monitorVerdict
      rw [(deq_iff_eq _ _).mp hRefD]
      exact DEq.refl
    refine (dand_iff_and _ _).mpr ⟨hRefD, (dand_iff_and _ _).mpr ⟨hVerD, (dnot_iff_not _).mpr fun hAll => hImpB fun tr hBr => ?_⟩⟩
    have eqBr := congrArg dbOfBool hBr
    change dbOfBool (boolOfDb (DaoliKernelExport.PremiseMonitor.refutes Obs m
      (dListOfList (Becoming.PremiseRecognition.tracePrefix
        (Becoming.PremiseRecognition.upStreamOf obs tr) (natOfDn T))))) = DBool.bfalse at eqBr
    rw [dbOfBool_boolOfDb, ← tracePrefix_nat_to_dn, dnOfNat_natOfDn] at eqBr
    exact hAll (fun d => tr (natOfDn d)) ((deq_iff_eq _ _).mpr eqBr)

-- =============================================================================
-- 4. no_green_light_from_agreement
-- =============================================================================

def no_green_light_from_agreement_wen_stmt : Prop :=
  ∀ (S Obs : Type) (Premise : (DNat → S) → Prop),
    (∀ f g : DNat → S, (∀ t, DEq.{1} S (f t) (g t)) → Premise f → Premise g) →
    ∀ (obs : S → Obs) (T : DNat) (trGood trBad : DNat → S),
      Premise trGood →
      (∀ t, Le t T → DEq.{1} Obs (obs (trGood t)) (obs (trBad t))) →
      ∀ (m : DaoliKernelExport.PremiseMonitor Obs),
        DaoliKernelExport.MonitorSound S Obs Premise obs m →
        ∀ t, Le t T →
          DAnd (DEq.{1} DBool (DaoliKernelExport.PremiseMonitor.refutes Obs m
              (DaoliKernelExport.tracePrefix Obs (DaoliKernelExport.upStreamOf S Obs obs trBad) t)) DBool.bfalse)
            (DAnd (DEq.{1} DaoliKernelExport.UndecidedValue (DaoliKernelExport.monitorVerdict Obs m
                (DaoliKernelExport.tracePrefix Obs (DaoliKernelExport.upStreamOf S Obs obs trBad) t)) DaoliKernelExport.UndecidedValue.u)
              (DEq.{1} DaoliKernelExport.UndecidedValue (DaoliKernelExport.monitorVerdict Obs m
                (DaoliKernelExport.tracePrefix Obs (DaoliKernelExport.upStreamOf S Obs obs trBad) t)) DaoliKernelExport.UndecidedValue.t → DFalse))

def no_green_light_from_agreement_becoming_stmt : Prop :=
  ∀ (S Obs : Type) (Premise : (Nat → S) → Prop),
    (∀ f g : Nat → S, (∀ t, f t = g t) → Premise f → Premise g) →
    ∀ (obs : S → Obs) (T : Nat) (trGood trBad : Nat → S),
      Premise trGood →
      (∀ t, t ≤ T → obs (trGood t) = obs (trBad t)) →
      ∀ (m : Becoming.PremiseRecognition.PremiseMonitor Obs),
        Becoming.PremiseRecognition.MonitorSound Premise obs m →
        ∀ t, t ≤ T →
          m.refutes (Becoming.PremiseRecognition.tracePrefix (Becoming.PremiseRecognition.upStreamOf obs trBad) t) = false ∧
          Becoming.PremiseRecognition.monitorVerdict m
            (Becoming.PremiseRecognition.tracePrefix (Becoming.PremiseRecognition.upStreamOf obs trBad) t) = Becoming.Undecided.Value.u ∧
          Becoming.PremiseRecognition.monitorVerdict m
            (Becoming.PremiseRecognition.tracePrefix (Becoming.PremiseRecognition.upStreamOf obs trBad) t) ≠ Becoming.Undecided.Value.t

theorem no_green_light_from_agreement_wen_witness :
    no_green_light_from_agreement_wen_stmt :=
  fun S Obs Premise _ obs T trGood trBad hGood hAgree m hSound t ht =>
    DaoliKernelExport.no_green_light_from_agreement S Obs Premise obs T trGood trBad hGood hAgree m hSound t ht

theorem no_green_light_from_agreement_becoming_witness :
    no_green_light_from_agreement_becoming_stmt :=
  fun _ _ Premise _ obs T trGood trBad hGood hAgree m hSound =>
    Becoming.PremiseRecognition.no_green_light_from_agreement Premise obs T trGood trBad hGood hAgree m hSound

theorem no_green_light_from_agreement_equiv :
    no_green_light_from_agreement_wen_stmt ↔
    no_green_light_from_agreement_becoming_stmt := by
  constructor
  · intro h S Obs Premise hExt obs T trGood trBad hGood hAgree m hSound t ht
    let Premise' : (DNat → S) → Prop := fun dtr => Premise (fun n => dtr (dnOfNat n))
    have hExt' : ∀ f g : DNat → S, (∀ k, DEq.{1} S (f k) (g k)) → Premise' f → Premise' g :=
      fun f g hfg hf => hExt _ _ (fun n => (deq_iff_eq _ _).mp (hfg (dnOfNat n))) hf
    have hGood' : Premise' (fun d => trGood (natOfDn d)) :=
      hExt trGood _ (fun n => by show trGood n = trGood (natOfDn (dnOfNat n)); rw [natOfDn_dnOfNat]) hGood
    have hAgree' : ∀ k, Le k (dnOfNat T) → DEq.{1} Obs (obs (trGood (natOfDn k))) (obs (trBad (natOfDn k))) := by
      intro k hk
      have hLe : natOfDn k ≤ T := (le_iff_nat_le (natOfDn k) T).mp (by rw [dnOfNat_natOfDn]; exact hk)
      exact (deq_iff_eq _ _).mpr (hAgree (natOfDn k) hLe)
    have hSound' : DaoliKernelExport.MonitorSound S Obs Premise' obs (dPMOfPM m) := by
      intro dtr dT hP
      have hB := hSound (fun n => dtr (dnOfNat n)) (natOfDn dT) hP
      show DEq.{1} DBool (dbOfBool (m.refutes (listOfDList (DaoliKernelExport.tracePrefix Obs
          (DaoliKernelExport.upStreamOf S Obs obs dtr) dT)))) DBool.bfalse
      rw [tracePrefix_dn_to_nat]
      exact (deq_iff_eq _ _).mpr (congrArg dbOfBool hB)
    have raw := h S Obs Premise' hExt' obs (dnOfNat T) (fun d => trGood (natOfDn d)) (fun d => trBad (natOfDn d))
      hGood' hAgree' (dPMOfPM m) hSound' (dnOfNat t) ((le_iff_nat_le t T).mpr ht)
    have ⟨hRefD, _⟩ := (dand_iff_and _ _).mp raw
    have hPref : listOfDList (DaoliKernelExport.tracePrefix Obs
        (DaoliKernelExport.upStreamOf S Obs obs (fun d => trBad (natOfDn d))) (dnOfNat t)) =
        Becoming.PremiseRecognition.tracePrefix (Becoming.PremiseRecognition.upStreamOf obs trBad) t := by
      rw [tracePrefix_dn_to_nat, natOfDn_dnOfNat]
      exact tracePrefix_congr (fun n => by show obs (trBad (natOfDn (dnOfNat n))) = obs (trBad n); rw [natOfDn_dnOfNat]) t
    have hRefB : m.refutes (Becoming.PremiseRecognition.tracePrefix
        (Becoming.PremiseRecognition.upStreamOf obs trBad) t) = false := by
      have eq1 := congrArg boolOfDb ((deq_iff_eq _ _).mp hRefD)
      change boolOfDb (dbOfBool (m.refutes (listOfDList (DaoliKernelExport.tracePrefix Obs
        (DaoliKernelExport.upStreamOf S Obs obs (fun d => trBad (natOfDn d))) (dnOfNat t))))) = false at eq1
      rw [boolOfDb_dbOfBool, hPref] at eq1
      exact eq1
    have hVerB : Becoming.PremiseRecognition.monitorVerdict m
        (Becoming.PremiseRecognition.tracePrefix (Becoming.PremiseRecognition.upStreamOf obs trBad) t) =
        Becoming.Undecided.Value.u := by
      unfold Becoming.PremiseRecognition.monitorVerdict
      rw [hRefB]; rfl
    exact ⟨hRefB, hVerB, fun hT => by rw [hVerB] at hT; exact Becoming.Undecided.Value.noConfusion hT⟩
  · intro h S Obs Premise hExt obs T trGood trBad hGood hAgree m hSound t ht
    let Premise' : (Nat → S) → Prop := fun tr => Premise (fun d => tr (natOfDn d))
    have hExt' : ∀ f g : Nat → S, (∀ k, f k = g k) → Premise' f → Premise' g :=
      fun f g hfg hf => hExt _ _ (fun d => (deq_iff_eq _ _).mpr (hfg (natOfDn d))) hf
    have hGood' : Premise' (fun n => trGood (dnOfNat n)) :=
      hExt trGood _ (fun d => (deq_iff_eq _ _).mpr (by show trGood d = trGood (dnOfNat (natOfDn d)); rw [dnOfNat_natOfDn])) hGood
    have hAgree' : ∀ k, k ≤ natOfDn T → obs (trGood (dnOfNat k)) = obs (trBad (dnOfNat k)) := by
      intro k hk
      have hLe : Le (dnOfNat k) T := (le_iff_nat_le_d (dnOfNat k) T).mpr (by rw [natOfDn_dnOfNat]; exact hk)
      exact (deq_iff_eq _ _).mp (hAgree (dnOfNat k) hLe)
    have hSound' : Becoming.PremiseRecognition.MonitorSound Premise' obs (pmOfDPM m) := by
      intro tr k hP
      have hD := hSound (fun d => tr (natOfDn d)) (dnOfNat k) hP
      show boolOfDb (DaoliKernelExport.PremiseMonitor.refutes Obs m
          (dListOfList (Becoming.PremiseRecognition.tracePrefix (Becoming.PremiseRecognition.upStreamOf obs tr) k))) = false
      rw [← tracePrefix_nat_to_dn]
      exact congrArg boolOfDb ((deq_iff_eq _ _).mp hD)
    have ⟨hRefB, _, _⟩ := h S Obs Premise' hExt' obs (natOfDn T)
      (fun n => trGood (dnOfNat n)) (fun n => trBad (dnOfNat n)) hGood' hAgree' (pmOfDPM m) hSound'
      (natOfDn t) ((le_iff_nat_le_d t T).mp ht)
    have hPrefD : dListOfList (Becoming.PremiseRecognition.tracePrefix
        (Becoming.PremiseRecognition.upStreamOf obs (fun n => trBad (dnOfNat n))) (natOfDn t)) =
        DaoliKernelExport.tracePrefix Obs (DaoliKernelExport.upStreamOf S Obs obs trBad) t := by
      rw [← tracePrefix_nat_to_dn, dnOfNat_natOfDn]
      exact dtracePrefix_congr (fun d => by show obs (trBad (dnOfNat (natOfDn d))) = obs (trBad d); rw [dnOfNat_natOfDn]) t
    have hRefD : DEq.{1} DBool (DaoliKernelExport.PremiseMonitor.refutes Obs m
        (DaoliKernelExport.tracePrefix Obs (DaoliKernelExport.upStreamOf S Obs obs trBad) t)) DBool.bfalse := by
      have eq1 := congrArg dbOfBool hRefB
      change dbOfBool (boolOfDb (DaoliKernelExport.PremiseMonitor.refutes Obs m
        (dListOfList (Becoming.PremiseRecognition.tracePrefix
          (Becoming.PremiseRecognition.upStreamOf obs (fun n => trBad (dnOfNat n))) (natOfDn t))))) = DBool.bfalse at eq1
      rw [dbOfBool_boolOfDb, hPrefD] at eq1
      exact (deq_iff_eq _ _).mpr eq1
    have hVerD : DEq.{1} DaoliKernelExport.UndecidedValue
        (DaoliKernelExport.monitorVerdict Obs m
          (DaoliKernelExport.tracePrefix Obs (DaoliKernelExport.upStreamOf S Obs obs trBad) t))
        DaoliKernelExport.UndecidedValue.u := by
      unfold DaoliKernelExport.monitorVerdict
      rw [(deq_iff_eq _ _).mp hRefD]
      exact DEq.refl
    refine (dand_iff_and _ _).mpr ⟨hRefD, (dand_iff_and _ _).mpr ⟨hVerD, fun hT => ?_⟩⟩
    have eqUt := (deq_iff_eq _ _).mp hT
    rw [(deq_iff_eq _ _).mp hVerD] at eqUt
    exact DaoliKernelExport.undecided_u_ne_t ((deq_iff_eq _ _).mpr eqUt)

-- =============================================================================
-- 5. steps_append_last
-- =============================================================================

def steps_append_last_wen_stmt : Prop :=
  ∀ s n : DNat,
    DEq.{1} (DaoliKernelExport.List.{0} DNat)
      (DaoliKernelExport.steps s (DNat.succ n))
      (DaoliKernelExport.listAppend.{0} DNat (DaoliKernelExport.steps s n)
        (DaoliKernelExport.List.cons (DaoliKernelExport.dadd s n) DaoliKernelExport.List.nil))

def steps_append_last_becoming_stmt : Prop :=
  ∀ s n : Nat,
    Becoming.steps s (n + 1) = Becoming.steps s n ++ [s + n]

theorem steps_append_last_wen_witness : steps_append_last_wen_stmt :=
  DaoliKernelExport.steps_append_last

theorem steps_append_last_becoming_witness : steps_append_last_becoming_stmt :=
  Becoming.SeamLoop.steps_append_last

theorem local_list_map_append {α β : Type} (f : α → β) :
    ∀ xs ys : _root_.List α, (xs ++ ys).map f = xs.map f ++ ys.map f
  | [], _ => rfl
  | x :: xs, ys => congrArg (f x :: ·) (local_list_map_append f xs ys)

theorem steps_append_last_equiv :
    steps_append_last_wen_stmt ↔ steps_append_last_becoming_stmt := by
  constructor
  · intro h s n
    have eqD := (deq_iff_eq _ _).mp (h (dnOfNat s) (dnOfNat n))
    have eqM := congrArg (fun l => listOfDList (DaoliKernelExport.listMap.{0, 0} DNat Nat natOfDn l)) eqD
    dsimp only at eqM
    rw [listOfDList_steps_dn (DNat.succ (dnOfNat n)) (dnOfNat s)] at eqM
    rw [listOfDList_map, listOfDList_append, local_list_map_append, ← listOfDList_map] at eqM
    rw [listOfDList_steps_dn (dnOfNat n) (dnOfNat s)] at eqM
    have hL : natOfDn (DNat.succ (dnOfNat n)) = n + 1 := congrArg (· + 1) (natOfDn_dnOfNat n)
    rw [hL, natOfDn_dnOfNat, natOfDn_dnOfNat] at eqM
    change Becoming.steps s (n + 1) = Becoming.steps s n ++
      [natOfDn (DaoliKernelExport.dadd (dnOfNat s) (dnOfNat n))] at eqM
    rw [natOfDn_dadd, natOfDn_dnOfNat, natOfDn_dnOfNat] at eqM
    exact eqM
  · intro h s n
    have eqB := h (natOfDn s) (natOfDn n)
    have eqM := congrArg (fun l => dListOfList (l.map dnOfNat)) eqB
    dsimp only at eqM
    have hS : dnOfNat (natOfDn n + 1) = DNat.succ n := congrArg DNat.succ (dnOfNat_natOfDn n)
    rw [local_list_map_append, ← dListOfList_append] at eqM
    rw [dListOfList_steps (natOfDn n + 1) (natOfDn s), hS, dnOfNat_natOfDn] at eqM
    rw [dListOfList_steps (natOfDn n) (natOfDn s), dnOfNat_natOfDn, dnOfNat_natOfDn] at eqM
    change DaoliKernelExport.steps s (DNat.succ n) = DaoliKernelExport.listAppend.{0} DNat (DaoliKernelExport.steps s n)
      (DaoliKernelExport.List.cons (dnOfNat (natOfDn s + natOfDn n)) DaoliKernelExport.List.nil) at eqM
    rw [dnOfNat_add, dnOfNat_natOfDn, dnOfNat_natOfDn] at eqM
    exact (deq_iff_eq _ _).mpr eqM

-- =============================================================================
-- 6. list_map_append
-- =============================================================================

def list_map_append_wen_stmt : Prop :=
  ∀ (α β : Type) (f : α → β) (xs ys : DaoliKernelExport.List.{0} α),
    DEq.{1} (DaoliKernelExport.List.{0} β)
      (DaoliKernelExport.listMap.{0, 0} α β f (DaoliKernelExport.listAppend.{0} α xs ys))
      (DaoliKernelExport.listAppend.{0} β
        (DaoliKernelExport.listMap.{0, 0} α β f xs)
        (DaoliKernelExport.listMap.{0, 0} α β f ys))

def list_map_append_becoming_stmt : Prop :=
  ∀ (α β : Type) (f : α → β) (xs ys : _root_.List α),
    (xs ++ ys).map f = xs.map f ++ ys.map f

theorem list_map_append_wen_witness : list_map_append_wen_stmt :=
  DaoliKernelExport.list_map_append.{0, 0}

theorem list_map_append_becoming_witness : list_map_append_becoming_stmt :=
  fun _ _ f xs ys => Becoming.SeamLoop.list_map_append f xs ys

theorem list_map_append_equiv :
    list_map_append_wen_stmt ↔ list_map_append_becoming_stmt := by
  constructor
  · intro h α β f xs ys
    have eqD := (deq_iff_eq _ _).mp (h α β f (dListOfList xs) (dListOfList ys))
    have eqL := congrArg listOfDList eqD
    rw [dListOfList_append, listOfDList_map, listOfDList_dListOfList] at eqL
    rw [listOfDList_append, listOfDList_map, listOfDList_map, listOfDList_dListOfList,
      listOfDList_dListOfList] at eqL
    exact eqL
  · intro h α β f xs ys
    have eqB := h α β f (listOfDList xs) (listOfDList ys)
    have eqD := congrArg dListOfList eqB
    rw [← dListOfList_map, ← dListOfList_append, dListOfList_listOfDList, dListOfList_listOfDList] at eqD
    rw [← dListOfList_append, ← dListOfList_map, ← dListOfList_map,
      dListOfList_listOfDList, dListOfList_listOfDList] at eqD
    exact (deq_iff_eq _ _).mpr eqD

-- =============================================================================
-- 7. tracePrefix_succ
-- =============================================================================

def tracePrefix_succ_wen_stmt : Prop :=
  ∀ (Obs : Type) (f : DNat → Obs) (t : DNat),
    DEq.{1} (DaoliKernelExport.List.{0} Obs)
      (DaoliKernelExport.tracePrefix Obs f (DNat.succ t))
      (DaoliKernelExport.listAppend.{0} Obs
        (DaoliKernelExport.tracePrefix Obs f t)
        (DaoliKernelExport.List.cons (f (DNat.succ t)) DaoliKernelExport.List.nil))

def tracePrefix_succ_becoming_stmt : Prop :=
  ∀ (Obs : Type) (f : Nat → Obs) (t : Nat),
    Becoming.PremiseRecognition.tracePrefix f (t + 1) =
    Becoming.PremiseRecognition.tracePrefix f t ++ [f (t + 1)]

theorem tracePrefix_succ_wen_witness : tracePrefix_succ_wen_stmt :=
  DaoliKernelExport.tracePrefix_succ

theorem tracePrefix_succ_becoming_witness : tracePrefix_succ_becoming_stmt :=
  fun _ f t => Becoming.SeamLoop.tracePrefix_succ f t

theorem tracePrefix_succ_equiv :
    tracePrefix_succ_wen_stmt ↔ tracePrefix_succ_becoming_stmt := by
  constructor
  · intro h Obs f t
    have eqD := (deq_iff_eq _ _).mp (h Obs (fun dn => f (natOfDn dn)) (dnOfNat t))
    have eqL := congrArg listOfDList eqD
    have hSucc : DNat.succ (dnOfNat t) = dnOfNat (t + 1) := rfl
    rw [hSucc, tracePrefix_nat_to_dn, listOfDList_dListOfList] at eqL
    rw [listOfDList_append, tracePrefix_nat_to_dn, listOfDList_dListOfList] at eqL
    change Becoming.PremiseRecognition.tracePrefix f (t + 1) =
      Becoming.PremiseRecognition.tracePrefix f t ++ [f (natOfDn (dnOfNat (t + 1)))] at eqL
    rw [natOfDn_dnOfNat] at eqL
    exact eqL
  · intro h Obs f t
    have eqB := h Obs (fun n => f (dnOfNat n)) (natOfDn t)
    have eqD := congrArg dListOfList eqB
    have hSucc : natOfDn t + 1 = natOfDn (DNat.succ t) := rfl
    rw [hSucc, ← tracePrefix_dn_to_nat, dListOfList_listOfDList] at eqD
    rw [← dListOfList_append, ← tracePrefix_dn_to_nat, dListOfList_listOfDList] at eqD
    change DaoliKernelExport.tracePrefix Obs f (DNat.succ t) =
      DaoliKernelExport.listAppend.{0} Obs (DaoliKernelExport.tracePrefix Obs f t)
        (DaoliKernelExport.List.cons (f (dnOfNat (natOfDn (DNat.succ t)))) DaoliKernelExport.List.nil) at eqD
    rw [dnOfNat_natOfDn] at eqD
    exact (deq_iff_eq _ _).mpr eqD

-- =============================================================================
-- 8. stepViolationMonitor_sound
-- =============================================================================

theorem dbOfBool_bor (a b : Bool) :
    dbOfBool (a || b) = DaoliKernelExport.bor (dbOfBool a) (dbOfBool b) := by
  cases a <;> cases b <;> rfl

theorem natBle_nat_to_dn : ∀ a b : Nat,
    DaoliKernelExport.natBle (dnOfNat a) (dnOfNat b) = dbOfBool (Nat.ble a b)
  | 0, _ => rfl
  | _ + 1, 0 => rfl
  | a + 1, b + 1 => natBle_nat_to_dn a b

theorem natBlt_nat_to_dn (a b : Nat) :
    DaoliKernelExport.natBlt (dnOfNat a) (dnOfNat b) = dbOfBool (Nat.blt a b) :=
  natBle_nat_to_dn (a + 1) b

theorem sub_nat_to_dn (a b : Nat) :
    DaoliKernelExport.sub (dnOfNat a) (dnOfNat b) = dnOfNat (a - b) := by
  have h1 : natOfDn (DaoliKernelExport.sub (dnOfNat a) (dnOfNat b)) = natOfDn (dnOfNat (a - b)) := by
    rw [natOfDn_sub, natOfDn_dnOfNat, natOfDn_dnOfNat, natOfDn_dnOfNat]
  have h2 := congrArg dnOfNat h1
  rw [dnOfNat_natOfDn, dnOfNat_natOfDn] at h2
  exact h2

theorem hasDropFrom_nat_to_dn (d : Nat) :
    ∀ (x : Nat) (xs : _root_.List Nat),
      DaoliKernelExport.hasDropFrom (dnOfNat d) (dnOfNat x) (dListOfList (xs.map dnOfNat)) =
      dbOfBool (Becoming.PremiseRecognition.hasStepDropAbove d (x :: xs))
  | _, [] => rfl
  | x, y :: xs => by
    show DaoliKernelExport.bor
      (DaoliKernelExport.natBlt (dnOfNat d) (DaoliKernelExport.sub (dnOfNat x) (dnOfNat y)))
      (DaoliKernelExport.hasDropFrom (dnOfNat d) (dnOfNat y) (dListOfList (xs.map dnOfNat))) =
      dbOfBool (Nat.blt d (x - y) || Becoming.PremiseRecognition.hasStepDropAbove d (y :: xs))
    rw [sub_nat_to_dn, natBlt_nat_to_dn, hasDropFrom_nat_to_dn d y xs, dbOfBool_bor]

theorem hasStepDropAbove_nat_to_dn (d : Nat) :
    ∀ xs : _root_.List Nat,
      DaoliKernelExport.hasStepDropAbove (dnOfNat d) (dListOfList (xs.map dnOfNat)) =
      dbOfBool (Becoming.PremiseRecognition.hasStepDropAbove d xs)
  | [] => rfl
  | x :: xs => hasDropFrom_nat_to_dn d x xs

def stepViolationMonitor_sound_wen_stmt : Prop :=
  ∀ drainMax : DNat,
    DaoliKernelExport.MonitorSound DNat DNat (DaoliKernelExport.BoundedLinearReserve drainMax)
      (fun x => x) (DaoliKernelExport.stepViolationMonitor drainMax)

def stepViolationMonitor_sound_becoming_stmt : Prop :=
  ∀ drainMax : Nat,
    Becoming.PremiseRecognition.MonitorSound (Becoming.PremiseRecognition.BoundedLinearReserve drainMax)
      id (Becoming.PremiseRecognition.stepViolationMonitor drainMax)

theorem stepViolationMonitor_sound_wen_witness : stepViolationMonitor_sound_wen_stmt :=
  DaoliKernelExport.stepViolationMonitor_sound

theorem stepViolationMonitor_sound_becoming_witness : stepViolationMonitor_sound_becoming_stmt :=
  Becoming.PremiseRecognition.stepViolationMonitor_sound

theorem stepViolationMonitor_sound_equiv :
    stepViolationMonitor_sound_wen_stmt ↔ stepViolationMonitor_sound_becoming_stmt := by
  constructor
  · intro h drainMax tr T hb
    have hbD : DaoliKernelExport.BoundedLinearReserve (dnOfNat drainMax) (fun dn => dnOfNat (tr (natOfDn dn))) := by
      intro dt
      have ht := hb (natOfDn dt)
      have h1 : Le (dnOfNat (tr (natOfDn dt + 1))) (dnOfNat (tr (natOfDn dt))) :=
        (le_iff_nat_le _ _).mpr ht.1
      have h2 : Le (DaoliKernelExport.sub (dnOfNat (tr (natOfDn dt))) (dnOfNat (tr (natOfDn dt + 1))))
          (dnOfNat drainMax) := by
        rw [sub_nat_to_dn]
        exact (le_iff_nat_le _ _).mpr ht.2
      exact DAnd.conj h1 h2
    have raw := h (dnOfNat drainMax) (fun dn => dnOfNat (tr (natOfDn dn))) (dnOfNat T) hbD
    have eqD := (deq_iff_eq _ _).mp raw
    change DaoliKernelExport.hasStepDropAbove (dnOfNat drainMax)
      (DaoliKernelExport.tracePrefix DNat (fun dn => dnOfNat (tr (natOfDn dn))) (dnOfNat T)) = DBool.bfalse at eqD
    rw [tracePrefix_nat_to_dn (fun n => dnOfNat (tr n)) T] at eqD
    have hMap : Becoming.PremiseRecognition.tracePrefix (fun n => dnOfNat (tr n)) T =
        (Becoming.PremiseRecognition.tracePrefix (Becoming.PremiseRecognition.upStreamOf id tr) T).map dnOfNat := by
      unfold Becoming.PremiseRecognition.tracePrefix Becoming.PremiseRecognition.upStreamOf
      exact (list_map_comp dnOfNat tr (Becoming.steps 0 (T + 1))).symm
    rw [hMap, hasStepDropAbove_nat_to_dn] at eqD
    have eqB := congrArg boolOfDb eqD
    rw [boolOfDb_dbOfBool] at eqB
    exact eqB
  · intro h drainMax dtr dT hb
    have hbB : Becoming.PremiseRecognition.BoundedLinearReserve (natOfDn drainMax) (fun n => natOfDn (dtr (dnOfNat n))) := by
      intro t
      have ht := hb (dnOfNat t)
      have ⟨h1, h2⟩ := (dand_iff_and _ _).mp ht
      have h1N := (le_iff_nat_le_d _ _).mp h1
      have h2N := (le_iff_nat_le_d _ _).mp h2
      rw [natOfDn_sub] at h2N
      exact ⟨h1N, h2N⟩
    have raw := h (natOfDn drainMax) (fun n => natOfDn (dtr (dnOfNat n))) (natOfDn dT) hbB
    have eqD := congrArg dbOfBool raw
    change dbOfBool (Becoming.PremiseRecognition.hasStepDropAbove (natOfDn drainMax)
      (Becoming.PremiseRecognition.tracePrefix (fun n => natOfDn (dtr (dnOfNat n))) (natOfDn dT))) = DBool.bfalse at eqD
    rw [← hasStepDropAbove_nat_to_dn] at eqD
    have hMap : (Becoming.PremiseRecognition.tracePrefix (fun n => natOfDn (dtr (dnOfNat n))) (natOfDn dT)).map dnOfNat =
        listOfDList (DaoliKernelExport.tracePrefix DNat (DaoliKernelExport.upStreamOf DNat DNat (fun x => x) dtr) dT) := by
      unfold Becoming.PremiseRecognition.tracePrefix
      rw [list_map_comp dnOfNat (fun n => natOfDn (dtr (dnOfNat n))) (Becoming.steps 0 (natOfDn dT + 1))]
      have hElem : ∀ n, dnOfNat (natOfDn (dtr (dnOfNat n))) = dtr (dnOfNat n) := fun n => dnOfNat_natOfDn _
      have h1 := tracePrefix_congr hElem (natOfDn dT)
      unfold Becoming.PremiseRecognition.tracePrefix at h1
      rw [h1]
      exact (tracePrefix_dn_to_nat dtr dT).symm
    rw [hMap, dListOfList_listOfDList, dnOfNat_natOfDn] at eqD
    exact (deq_iff_eq _ _).mpr eqD

-- =============================================================================
-- 9. monitorControlledOrbit_before_refute
-- =============================================================================

def monitorControlledOrbit_before_refute_wen_stmt : Prop :=
  ∀ (S Obs : Type) (P : DaoliKernelExport.MonitorControlledPlant S) (obs : S → Obs)
    (m : DaoliKernelExport.PremiseMonitor Obs) (s0 : S) (t : DNat),
    (∀ k, Le (DNat.succ k) t →
      DEq.{1} DBool (DaoliKernelExport.PremiseMonitor.refutes Obs m
        (DaoliKernelExport.tracePrefix Obs
          (DaoliKernelExport.upStreamOf S Obs obs (DaoliKernelExport.rawDrainOrbit S P s0)) k))
        DBool.bfalse) →
    DEq.{1} (DaoliKernelExport.LoopState S Obs)
      (DaoliKernelExport.monitorControlledOrbit S Obs P obs m s0 t)
      (DaoliKernelExport.LoopState.mk (DaoliKernelExport.rawDrainOrbit S P s0 t) DBool.bfalse
        (DaoliKernelExport.tracePrefix Obs
          (DaoliKernelExport.upStreamOf S Obs obs (DaoliKernelExport.rawDrainOrbit S P s0)) t))

def monitorControlledOrbit_before_refute_becoming_stmt : Prop :=
  ∀ (S Obs : Type) (P : Becoming.SeamLoop.MonitorControlledPlant S) (obs : S → Obs)
    (m : Becoming.PremiseRecognition.PremiseMonitor Obs) (s0 : S) (t : Nat),
    (∀ k, k < t →
      m.refutes (Becoming.PremiseRecognition.tracePrefix
        (Becoming.PremiseRecognition.upStreamOf obs (Becoming.SeamLoop.rawDrainOrbit P s0)) k) = false) →
    Becoming.SeamLoop.monitorControlledOrbit P obs m s0 t =
      (Becoming.SeamLoop.rawDrainOrbit P s0 t, false,
       Becoming.PremiseRecognition.tracePrefix
         (Becoming.PremiseRecognition.upStreamOf obs (Becoming.SeamLoop.rawDrainOrbit P s0)) t)

theorem monitorControlledOrbit_before_refute_wen_witness :
    monitorControlledOrbit_before_refute_wen_stmt :=
  DaoliKernelExport.monitorControlledOrbit_before_refute

theorem monitorControlledOrbit_before_refute_becoming_witness :
    monitorControlledOrbit_before_refute_becoming_stmt :=
  fun _ _ P obs m s0 t hPrior =>
    Becoming.SeamLoop.monitorControlledOrbit_before_refute P obs m s0 t hPrior

theorem monitorControlledOrbit_before_refute_equiv :
    monitorControlledOrbit_before_refute_wen_stmt ↔
    monitorControlledOrbit_before_refute_becoming_stmt := by
  constructor
  · intro h S Obs P obs m s0 t hPrior
    have hPrior' : ∀ k, Le (DNat.succ k) (dnOfNat t) →
        DEq.{1} DBool (DaoliKernelExport.PremiseMonitor.refutes Obs (dPMOfPM m)
          (DaoliKernelExport.tracePrefix Obs
            (DaoliKernelExport.upStreamOf S Obs obs (DaoliKernelExport.rawDrainOrbit S (dPlantCtrlOfPlantCtrl P) s0)) k))
          DBool.bfalse := by
      intro k hk
      have hkLt : natOfDn k < t := by
        have h1 := (le_iff_nat_le (natOfDn k + 1) t).mp (by
          show DaoliKernelExport.Le (DNat.succ (dnOfNat (natOfDn k))) (dnOfNat t)
          rw [dnOfNat_natOfDn]; exact hk)
        exact h1
      have hRefB := hPrior (natOfDn k) hkLt
      show DEq.{1} DBool (dbOfBool (m.refutes (listOfDList (DaoliKernelExport.tracePrefix Obs
        (DaoliKernelExport.upStreamOf S Obs obs (DaoliKernelExport.rawDrainOrbit S (dPlantCtrlOfPlantCtrl P) s0)) k))))
        DBool.bfalse
      unfold DaoliKernelExport.upStreamOf
      rw [tracePrefix_dn_to_nat]
      have hUp := tracePrefix_congr (fun n => by
        show obs (DaoliKernelExport.rawDrainOrbit S (dPlantCtrlOfPlantCtrl P) s0 (dnOfNat n)) =
          Becoming.PremiseRecognition.upStreamOf obs (Becoming.SeamLoop.rawDrainOrbit P s0) n
        rw [rawDrainOrbit_nat_to_dn]; rfl) (natOfDn k)
      rw [hUp, hRefB]
      exact DEq.refl
    have raw := (deq_iff_eq _ _).mp (h S Obs (dPlantCtrlOfPlantCtrl P) obs (dPMOfPM m) s0 (dnOfNat t) hPrior')
    rw [monitorControlledOrbit_nat_to_dn, rawDrainOrbit_nat_to_dn] at raw
    have eqB := _root_.congrArg loopOfDLoop raw
    have hLoopId : loopOfDLoop (dLoopOfLoop (Becoming.SeamLoop.monitorControlledOrbit P obs m s0 t)) =
        Becoming.SeamLoop.monitorControlledOrbit P obs m s0 t := by
      rcases Becoming.SeamLoop.monitorControlledOrbit P obs m s0 t with ⟨a, b, c⟩
      show (a, boolOfDb (dbOfBool b), listOfDList (dListOfList c)) = (a, b, c)
      rw [boolOfDb_dbOfBool, listOfDList_dListOfList]
    rw [hLoopId] at eqB
    change Becoming.SeamLoop.monitorControlledOrbit P obs m s0 t =
      (Becoming.SeamLoop.rawDrainOrbit P s0 t, false,
        listOfDList (DaoliKernelExport.tracePrefix Obs
          (fun d => obs (DaoliKernelExport.rawDrainOrbit S (dPlantCtrlOfPlantCtrl P) s0 d)) (dnOfNat t))) at eqB
    rw [tracePrefix_dn_to_nat, natOfDn_dnOfNat] at eqB
    have hUp := tracePrefix_congr (fun n => by
      show obs (DaoliKernelExport.rawDrainOrbit S (dPlantCtrlOfPlantCtrl P) s0 (dnOfNat n)) =
        Becoming.PremiseRecognition.upStreamOf obs (Becoming.SeamLoop.rawDrainOrbit P s0) n
      rw [rawDrainOrbit_nat_to_dn]; rfl) t
    rw [hUp] at eqB
    exact eqB
  · intro h S Obs P obs m s0 t hPrior
    have hPrior' : ∀ k, k < natOfDn t →
        (pmOfDPM m).refutes (Becoming.PremiseRecognition.tracePrefix
          (Becoming.PremiseRecognition.upStreamOf obs
            (Becoming.SeamLoop.rawDrainOrbit (plantCtrlOfDPlantCtrl P) s0)) k) = false := by
      intro k hk
      have hkD : Le (DNat.succ (dnOfNat k)) t := by
        have h1 : Le (dnOfNat (k + 1)) (dnOfNat (natOfDn t)) := (le_iff_nat_le _ _).mpr hk
        rw [dnOfNat_natOfDn] at h1
        exact h1
      have hRefD := (deq_iff_eq _ _).mp (hPrior (dnOfNat k) hkD)
      show boolOfDb (DaoliKernelExport.PremiseMonitor.refutes Obs m
        (dListOfList (Becoming.PremiseRecognition.tracePrefix
          (Becoming.PremiseRecognition.upStreamOf obs
            (Becoming.SeamLoop.rawDrainOrbit (plantCtrlOfDPlantCtrl P) s0)) k))) = false
      have hPref : dListOfList (Becoming.PremiseRecognition.tracePrefix
          (Becoming.PremiseRecognition.upStreamOf obs
            (Becoming.SeamLoop.rawDrainOrbit (plantCtrlOfDPlantCtrl P) s0)) k) =
          DaoliKernelExport.tracePrefix Obs
            (DaoliKernelExport.upStreamOf S Obs obs (DaoliKernelExport.rawDrainOrbit S P s0)) (dnOfNat k) := by
        unfold Becoming.PremiseRecognition.upStreamOf DaoliKernelExport.upStreamOf
        have hCon := tracePrefix_congr (fun n => by
          show obs (Becoming.SeamLoop.rawDrainOrbit (plantCtrlOfDPlantCtrl P) s0 n) =
            obs (DaoliKernelExport.rawDrainOrbit S P s0 (dnOfNat n))
          have hR := rawDrainOrbit_dn_to_nat P s0 (dnOfNat n)
          rw [natOfDn_dnOfNat] at hR
          rw [hR]) k
        rw [hCon]
        exact (tracePrefix_nat_to_dn (fun n => obs (DaoliKernelExport.rawDrainOrbit S P s0 (dnOfNat n))) k).symm |> fun eq1 => by
          rw [eq1]
          exact dtracePrefix_congr (fun d => by
            show obs (DaoliKernelExport.rawDrainOrbit S P s0 (dnOfNat (natOfDn d))) =
              obs (DaoliKernelExport.rawDrainOrbit S P s0 d)
            rw [dnOfNat_natOfDn]) (dnOfNat k)
      rw [hPref, hRefD]; rfl
    have raw := h S Obs (plantCtrlOfDPlantCtrl P) obs (pmOfDPM m) s0 (natOfDn t) hPrior'
    rw [monitorControlledOrbit_dn_to_nat, rawDrainOrbit_dn_to_nat] at raw
    have eqD := _root_.congrArg dLoopOfLoop raw
    have hDLoopId : dLoopOfLoop (loopOfDLoop (DaoliKernelExport.monitorControlledOrbit S Obs P obs m s0 t)) =
        DaoliKernelExport.monitorControlledOrbit S Obs P obs m s0 t := by
      cases DaoliKernelExport.monitorControlledOrbit S Obs P obs m s0 t with
      | mk a b c =>
        show DaoliKernelExport.LoopState.mk a (dbOfBool (boolOfDb b)) (dListOfList (listOfDList c)) =
          DaoliKernelExport.LoopState.mk a b c
        rw [dbOfBool_boolOfDb, dListOfList_listOfDList]
    have hPrefD : dListOfList (Becoming.PremiseRecognition.tracePrefix
        (Becoming.PremiseRecognition.upStreamOf obs
          (Becoming.SeamLoop.rawDrainOrbit (plantCtrlOfDPlantCtrl P) s0)) (natOfDn t)) =
        DaoliKernelExport.tracePrefix Obs
          (DaoliKernelExport.upStreamOf S Obs obs (DaoliKernelExport.rawDrainOrbit S P s0)) t := by
      unfold Becoming.PremiseRecognition.upStreamOf DaoliKernelExport.upStreamOf
      have hCon := tracePrefix_congr (fun n => by
        show obs (Becoming.SeamLoop.rawDrainOrbit (plantCtrlOfDPlantCtrl P) s0 n) =
          obs (DaoliKernelExport.rawDrainOrbit S P s0 (dnOfNat n))
        have hR := rawDrainOrbit_dn_to_nat P s0 (dnOfNat n)
        rw [natOfDn_dnOfNat] at hR; rw [hR]) (natOfDn t)
      rw [hCon, ← tracePrefix_nat_to_dn, dnOfNat_natOfDn]
      exact dtracePrefix_congr (fun d => by
        show obs (DaoliKernelExport.rawDrainOrbit S P s0 (dnOfNat (natOfDn d))) =
          obs (DaoliKernelExport.rawDrainOrbit S P s0 d)
        rw [dnOfNat_natOfDn]) t
    rw [hDLoopId] at eqD
    change DaoliKernelExport.monitorControlledOrbit S Obs P obs m s0 t =
      DaoliKernelExport.LoopState.mk (DaoliKernelExport.rawDrainOrbit S P s0 t) DBool.bfalse
        (dListOfList (Becoming.PremiseRecognition.tracePrefix
          (Becoming.PremiseRecognition.upStreamOf obs
            (Becoming.SeamLoop.rawDrainOrbit (plantCtrlOfDPlantCtrl P) s0)) (natOfDn t))) at eqD
    rw [hPrefD] at eqD
    exact (deq_iff_eq _ _).mpr eqD

-- =============================================================================
-- 10. monitorControlledOrbit_post_safe
-- =============================================================================

def monitorControlledOrbit_post_safe_wen_stmt : Prop :=
  ∀ (S Obs : Type) (P : DaoliKernelExport.MonitorControlledPlant S) (obs : S → Obs)
    (m : DaoliKernelExport.PremiseMonitor Obs) (s0 : S) (floor t0 : DNat),
    (∀ s, Le floor (DaoliKernelExport.MonitorControlledPlant.res S P s) →
      Le floor (DaoliKernelExport.MonitorControlledPlant.res S P
        (DaoliKernelExport.MonitorControlledPlant.safeStep S P s))) →
    DEq.{1} DBool (DaoliKernelExport.LoopState.switched S Obs
      (DaoliKernelExport.monitorControlledOrbit S Obs P obs m s0 t0)) DBool.btrue →
    Le floor (DaoliKernelExport.MonitorControlledPlant.res S P
      (DaoliKernelExport.LoopState.plant S Obs
        (DaoliKernelExport.monitorControlledOrbit S Obs P obs m s0 t0))) →
    ∀ d : DNat,
      DAnd (DEq.{1} DBool (DaoliKernelExport.LoopState.switched S Obs
          (DaoliKernelExport.monitorControlledOrbit S Obs P obs m s0 (DaoliKernelExport.dadd t0 d))) DBool.btrue)
        (Le floor (DaoliKernelExport.MonitorControlledPlant.res S P
          (DaoliKernelExport.LoopState.plant S Obs
            (DaoliKernelExport.monitorControlledOrbit S Obs P obs m s0 (DaoliKernelExport.dadd t0 d)))))

def monitorControlledOrbit_post_safe_becoming_stmt : Prop :=
  ∀ (S Obs : Type) (P : Becoming.SeamLoop.MonitorControlledPlant S) (obs : S → Obs)
    (m : Becoming.PremiseRecognition.PremiseMonitor Obs) (s0 : S) (floor t0 : Nat),
    (∀ s, floor ≤ P.res s → floor ≤ P.res (P.safeStep s)) →
    (Becoming.SeamLoop.monitorControlledOrbit P obs m s0 t0).2.1 = true →
    floor ≤ P.res (Becoming.SeamLoop.monitorControlledOrbit P obs m s0 t0).1 →
    ∀ d : Nat,
      (Becoming.SeamLoop.monitorControlledOrbit P obs m s0 (t0 + d)).2.1 = true ∧
      floor ≤ P.res (Becoming.SeamLoop.monitorControlledOrbit P obs m s0 (t0 + d)).1

theorem monitorControlledOrbit_post_safe_wen_witness :
    monitorControlledOrbit_post_safe_wen_stmt :=
  DaoliKernelExport.monitorControlledOrbit_post_safe

theorem monitorControlledOrbit_post_safe_becoming_witness :
    monitorControlledOrbit_post_safe_becoming_stmt :=
  fun _ _ P obs m s0 floor t0 hSafe hSw hFl d =>
    Becoming.SeamLoop.monitorControlledOrbit_post_safe P obs m s0 floor t0 hSafe hSw hFl d

theorem monitorControlledOrbit_post_safe_equiv :
    monitorControlledOrbit_post_safe_wen_stmt ↔
    monitorControlledOrbit_post_safe_becoming_stmt := by
  constructor
  · intro h S Obs P obs m s0 floor t0 hSafe hSw hFl d
    have hSafeD : ∀ s, Le (dnOfNat floor) (DaoliKernelExport.MonitorControlledPlant.res S (dPlantCtrlOfPlantCtrl P) s) →
        Le (dnOfNat floor) (DaoliKernelExport.MonitorControlledPlant.res S (dPlantCtrlOfPlantCtrl P) (P.safeStep s)) :=
      fun s hs => (le_iff_nat_le _ _).mpr (hSafe s ((le_iff_nat_le _ _).mp hs))
    have hSwD : DEq.{1} DBool (DaoliKernelExport.LoopState.switched S Obs
        (DaoliKernelExport.monitorControlledOrbit S Obs (dPlantCtrlOfPlantCtrl P) obs (dPMOfPM m) s0 (dnOfNat t0))) DBool.btrue := by
      rw [monitorControlledOrbit_nat_to_dn, switched_dLoop]
      exact (deq_iff_eq _ _).mpr (_root_.congrArg dbOfBool hSw)
    have hFlD : Le (dnOfNat floor) (DaoliKernelExport.MonitorControlledPlant.res S (dPlantCtrlOfPlantCtrl P)
        (DaoliKernelExport.LoopState.plant S Obs
          (DaoliKernelExport.monitorControlledOrbit S Obs (dPlantCtrlOfPlantCtrl P) obs (dPMOfPM m) s0 (dnOfNat t0)))) := by
      rw [monitorControlledOrbit_nat_to_dn, plant_dLoop]
      exact (le_iff_nat_le _ _).mpr hFl
    have raw := h S Obs (dPlantCtrlOfPlantCtrl P) obs (dPMOfPM m) s0 (dnOfNat floor) (dnOfNat t0) hSafeD hSwD hFlD (dnOfNat d)
    have ⟨rSw, rFl⟩ := (dand_iff_and _ _).mp raw
    rw [← dnOfNat_add, monitorControlledOrbit_nat_to_dn, switched_dLoop] at rSw
    rw [← dnOfNat_add, monitorControlledOrbit_nat_to_dn, plant_dLoop] at rFl
    have rSwB := _root_.congrArg boolOfDb ((deq_iff_eq _ _).mp rSw)
    rw [boolOfDb_dbOfBool] at rSwB
    exact ⟨rSwB, (le_iff_nat_le _ _).mp rFl⟩
  · intro h S Obs P obs m s0 floor t0 hSafe hSw hFl d
    have hSafeB : ∀ s, natOfDn floor ≤ (plantCtrlOfDPlantCtrl P).res s →
        natOfDn floor ≤ (plantCtrlOfDPlantCtrl P).res (DaoliKernelExport.MonitorControlledPlant.safeStep S P s) :=
      fun s hs => (le_iff_nat_le_d _ _).mp (hSafe s ((le_iff_nat_le_d _ _).mpr hs))
    have hSwB : (Becoming.SeamLoop.monitorControlledOrbit (plantCtrlOfDPlantCtrl P) obs (pmOfDPM m) s0 (natOfDn t0)).2.1 = true := by
      rw [monitorControlledOrbit_dn_to_nat]
      exact congrArg boolOfDb ((deq_iff_eq _ _).mp hSw)
    have hFlB : natOfDn floor ≤ (plantCtrlOfDPlantCtrl P).res
        (Becoming.SeamLoop.monitorControlledOrbit (plantCtrlOfDPlantCtrl P) obs (pmOfDPM m) s0 (natOfDn t0)).1 := by
      rw [monitorControlledOrbit_dn_to_nat]
      exact (le_iff_nat_le_d _ _).mp hFl
    have ⟨rSw, rFl⟩ := h S Obs (plantCtrlOfDPlantCtrl P) obs (pmOfDPM m) s0 (natOfDn floor) (natOfDn t0) hSafeB hSwB hFlB (natOfDn d)
    rw [← natOfDn_dadd, monitorControlledOrbit_dn_to_nat] at rSw rFl
    have rSwD : DEq.{1} DBool (DaoliKernelExport.LoopState.switched S Obs
        (DaoliKernelExport.monitorControlledOrbit S Obs P obs m s0 (DaoliKernelExport.dadd t0 d))) DBool.btrue := by
      have eq1 := congrArg dbOfBool rSw
      change dbOfBool (boolOfDb (DaoliKernelExport.LoopState.switched S Obs
        (DaoliKernelExport.monitorControlledOrbit S Obs P obs m s0 (DaoliKernelExport.dadd t0 d)))) = DBool.btrue at eq1
      rw [dbOfBool_boolOfDb] at eq1
      exact (deq_iff_eq _ _).mpr eq1
    exact (dand_iff_and _ _).mpr ⟨rSwD, (le_iff_nat_le_d _ _).mpr rFl⟩

-- =============================================================================
-- 11. monitorControlledOrbit_switched_persists
-- =============================================================================

def monitorControlledOrbit_switched_persists_wen_stmt : Prop :=
  ∀ (S Obs : Type) (P : DaoliKernelExport.MonitorControlledPlant S) (obs : S → Obs)
    (m : DaoliKernelExport.PremiseMonitor Obs) (s0 : S) (t0 : DNat),
    DEq.{1} DBool (DaoliKernelExport.LoopState.switched S Obs
      (DaoliKernelExport.monitorControlledOrbit S Obs P obs m s0 t0)) DBool.btrue →
    ∀ d : DNat,
      DEq.{1} DBool (DaoliKernelExport.LoopState.switched S Obs
        (DaoliKernelExport.monitorControlledOrbit S Obs P obs m s0 (DaoliKernelExport.dadd t0 d))) DBool.btrue

def monitorControlledOrbit_switched_persists_becoming_stmt : Prop :=
  ∀ (S Obs : Type) (P : Becoming.SeamLoop.MonitorControlledPlant S) (obs : S → Obs)
    (m : Becoming.PremiseRecognition.PremiseMonitor Obs) (s0 : S) (t0 : Nat),
    (Becoming.SeamLoop.monitorControlledOrbit P obs m s0 t0).2.1 = true →
    ∀ d : Nat,
      (Becoming.SeamLoop.monitorControlledOrbit P obs m s0 (t0 + d)).2.1 = true

theorem monitorControlledOrbit_switched_persists_wen_witness :
    monitorControlledOrbit_switched_persists_wen_stmt :=
  DaoliKernelExport.monitorControlledOrbit_switched_persists

theorem monitorControlledOrbit_switched_persists_becoming_witness :
    monitorControlledOrbit_switched_persists_becoming_stmt :=
  fun _ _ P obs m s0 t0 hSw d =>
    Becoming.SeamLoop.monitorControlledOrbit_switched_persists P obs m s0 t0 hSw d

theorem monitorControlledOrbit_switched_persists_equiv :
    monitorControlledOrbit_switched_persists_wen_stmt ↔
    monitorControlledOrbit_switched_persists_becoming_stmt := by
  constructor
  · intro h S Obs P obs m s0 t0 hSw d
    have hSwD : DEq.{1} DBool (DaoliKernelExport.LoopState.switched S Obs
        (DaoliKernelExport.monitorControlledOrbit S Obs (dPlantCtrlOfPlantCtrl P) obs (dPMOfPM m) s0 (dnOfNat t0))) DBool.btrue := by
      rw [monitorControlledOrbit_nat_to_dn, switched_dLoop]
      exact (deq_iff_eq _ _).mpr (_root_.congrArg dbOfBool hSw)
    have raw := (deq_iff_eq _ _).mp (h S Obs (dPlantCtrlOfPlantCtrl P) obs (dPMOfPM m) s0 (dnOfNat t0) hSwD (dnOfNat d))
    rw [← dnOfNat_add, monitorControlledOrbit_nat_to_dn, switched_dLoop] at raw
    have rawB := _root_.congrArg boolOfDb raw
    rw [boolOfDb_dbOfBool] at rawB
    exact rawB
  · intro h S Obs P obs m s0 t0 hSw d
    have hSwB : (Becoming.SeamLoop.monitorControlledOrbit (plantCtrlOfDPlantCtrl P) obs (pmOfDPM m) s0 (natOfDn t0)).2.1 = true := by
      rw [monitorControlledOrbit_dn_to_nat]
      exact congrArg boolOfDb ((deq_iff_eq _ _).mp hSw)
    have raw := h S Obs (plantCtrlOfDPlantCtrl P) obs (pmOfDPM m) s0 (natOfDn t0) hSwB (natOfDn d)
    rw [← natOfDn_dadd, monitorControlledOrbit_dn_to_nat] at raw
    have eq1 := congrArg dbOfBool raw
    change dbOfBool (boolOfDb (DaoliKernelExport.LoopState.switched S Obs
      (DaoliKernelExport.monitorControlledOrbit S Obs P obs m s0 (DaoliKernelExport.dadd t0 d)))) = DBool.btrue at eq1
    rw [dbOfBool_boolOfDb] at eq1
    exact (deq_iff_eq _ _).mpr eq1

-- =============================================================================
-- 12. recognition_backedge_early_saves_vs_late_collapses
-- =============================================================================

def recognition_backedge_early_saves_vs_late_collapses_wen_stmt : Prop :=
  ∀ (S Obs1 Obs2 : Type) (P : DaoliKernelExport.MonitorControlledPlant S) (s0 : S)
    (t_ref t_dead floor : DNat),
    Le (DNat.succ t_ref) t_dead →
    (∀ s, Le floor (DaoliKernelExport.MonitorControlledPlant.res S P s) →
      Le floor (DaoliKernelExport.MonitorControlledPlant.res S P
        (DaoliKernelExport.MonitorControlledPlant.safeStep S P s))) →
    DEq.{1} DNat (DaoliKernelExport.MonitorControlledPlant.res S P
      (DaoliKernelExport.rawDrainOrbit S P s0 t_dead)) DNat.zero →
    ∀ (Premise1 : (DNat → S) → Prop),
      (∀ f g : DNat → S, (∀ t, DEq.{1} S (f t) (g t)) → Premise1 f → Premise1 g) →
      ∀ (obs1 : S → Obs1) (m1 : DaoliKernelExport.PremiseMonitor Obs1),
        DaoliKernelExport.MonitorSound S Obs1 Premise1 obs1 m1 →
        (∀ k, Le (DNat.succ k) t_ref → DEq.{1} DBool
          (DaoliKernelExport.PremiseMonitor.refutes Obs1 m1
            (DaoliKernelExport.tracePrefix Obs1 (DaoliKernelExport.upStreamOf S Obs1 obs1
              (DaoliKernelExport.rawDrainOrbit S P s0)) k)) DBool.bfalse) →
        DEq.{1} DBool (DaoliKernelExport.PremiseMonitor.refutes Obs1 m1
          (DaoliKernelExport.tracePrefix Obs1 (DaoliKernelExport.upStreamOf S Obs1 obs1
            (DaoliKernelExport.rawDrainOrbit S P s0)) t_ref)) DBool.btrue →
        (∀ t, Le t t_ref → Le floor (DaoliKernelExport.MonitorControlledPlant.res S P
          (DaoliKernelExport.rawDrainOrbit S P s0 t))) →
        Le floor (DaoliKernelExport.MonitorControlledPlant.res S P
          (DaoliKernelExport.MonitorControlledPlant.switchStep S P
            (DaoliKernelExport.rawDrainOrbit S P s0 t_ref))) →
        ∀ (Premise2 : (DNat → S) → Prop),
          (∀ f g : DNat → S, (∀ t, DEq.{1} S (f t) (g t)) → Premise2 f → Premise2 g) →
          ∀ (obs2 : S → Obs2) (tr_hon : DNat → S),
            Premise2 tr_hon →
            (∀ t, Le t t_dead → DEq.{1} Obs2 (obs2 (tr_hon t))
              (obs2 (DaoliKernelExport.rawDrainOrbit S P s0 t))) →
            DAnd
              (DAnd (Premise1 (DaoliKernelExport.rawDrainOrbit S P s0) → DFalse)
                (DAnd (DEq.{1} DBool (DaoliKernelExport.LoopState.switched S Obs1
                    (DaoliKernelExport.monitorControlledOrbit S Obs1 P obs1 m1 s0 (DNat.succ t_ref))) DBool.btrue)
                  (DAnd (DEq.{1} DBool (DaoliKernelExport.LoopState.switched S Obs1
                      (DaoliKernelExport.monitorControlledOrbit S Obs1 P obs1 m1 s0 t_dead)) DBool.btrue)
                    (∀ t : DNat, Le floor (DaoliKernelExport.MonitorControlledPlant.res S P
                      (DaoliKernelExport.LoopState.plant S Obs1
                        (DaoliKernelExport.monitorControlledOrbit S Obs1 P obs1 m1 s0 t)))))))
              (∀ m2 : DaoliKernelExport.PremiseMonitor Obs2,
                DaoliKernelExport.MonitorSound S Obs2 Premise2 obs2 m2 →
                DAnd (∀ t, Le t t_dead → DEq.{1} DaoliKernelExport.UndecidedValue
                    (DaoliKernelExport.monitorVerdict Obs2 m2
                      (DaoliKernelExport.tracePrefix Obs2 (DaoliKernelExport.upStreamOf S Obs2 obs2
                        (DaoliKernelExport.rawDrainOrbit S P s0)) t)) DaoliKernelExport.UndecidedValue.u)
                  (DAnd (DEq.{1} DBool (DaoliKernelExport.LoopState.switched S Obs2
                      (DaoliKernelExport.monitorControlledOrbit S Obs2 P obs2 m2 s0 t_dead)) DBool.bfalse)
                    (DEq.{1} DNat (DaoliKernelExport.MonitorControlledPlant.res S P
                      (DaoliKernelExport.LoopState.plant S Obs2
                        (DaoliKernelExport.monitorControlledOrbit S Obs2 P obs2 m2 s0 t_dead))) DNat.zero)))

def recognition_backedge_early_saves_vs_late_collapses_becoming_stmt : Prop :=
  ∀ (S Obs1 Obs2 : Type) (P : Becoming.SeamLoop.MonitorControlledPlant S) (s0 : S)
    (t_ref t_dead floor : Nat),
    t_ref < t_dead →
    (∀ s, floor ≤ P.res s → floor ≤ P.res (P.safeStep s)) →
    P.res (Becoming.SeamLoop.rawDrainOrbit P s0 t_dead) = 0 →
    ∀ (Premise1 : (Nat → S) → Prop),
      (∀ f g : Nat → S, (∀ t, f t = g t) → Premise1 f → Premise1 g) →
      ∀ (obs1 : S → Obs1) (m1 : Becoming.PremiseRecognition.PremiseMonitor Obs1),
        Becoming.PremiseRecognition.MonitorSound Premise1 obs1 m1 →
        (∀ k, k < t_ref → m1.refutes (Becoming.PremiseRecognition.tracePrefix
          (Becoming.PremiseRecognition.upStreamOf obs1 (Becoming.SeamLoop.rawDrainOrbit P s0)) k) = false) →
        m1.refutes (Becoming.PremiseRecognition.tracePrefix
          (Becoming.PremiseRecognition.upStreamOf obs1 (Becoming.SeamLoop.rawDrainOrbit P s0)) t_ref) = true →
        (∀ t, t ≤ t_ref → floor ≤ P.res (Becoming.SeamLoop.rawDrainOrbit P s0 t)) →
        floor ≤ P.res (P.switchStep (Becoming.SeamLoop.rawDrainOrbit P s0 t_ref)) →
        ∀ (Premise2 : (Nat → S) → Prop),
          (∀ f g : Nat → S, (∀ t, f t = g t) → Premise2 f → Premise2 g) →
          ∀ (obs2 : S → Obs2) (tr_hon : Nat → S),
            Premise2 tr_hon →
            (∀ t, t ≤ t_dead → obs2 (tr_hon t) = obs2 (Becoming.SeamLoop.rawDrainOrbit P s0 t)) →
            (¬ Premise1 (Becoming.SeamLoop.rawDrainOrbit P s0) ∧
              (Becoming.SeamLoop.monitorControlledOrbit P obs1 m1 s0 (t_ref + 1)).2.1 = true ∧
              (Becoming.SeamLoop.monitorControlledOrbit P obs1 m1 s0 t_dead).2.1 = true ∧
              ∀ t : Nat, floor ≤ P.res (Becoming.SeamLoop.monitorControlledOrbit P obs1 m1 s0 t).1) ∧
            (∀ m2 : Becoming.PremiseRecognition.PremiseMonitor Obs2,
              Becoming.PremiseRecognition.MonitorSound Premise2 obs2 m2 →
              (∀ t, t ≤ t_dead → Becoming.PremiseRecognition.monitorVerdict m2
                (Becoming.PremiseRecognition.tracePrefix
                  (Becoming.PremiseRecognition.upStreamOf obs2 (Becoming.SeamLoop.rawDrainOrbit P s0)) t) =
                  Becoming.Undecided.Value.u) ∧
              (Becoming.SeamLoop.monitorControlledOrbit P obs2 m2 s0 t_dead).2.1 = false ∧
              P.res (Becoming.SeamLoop.monitorControlledOrbit P obs2 m2 s0 t_dead).1 = 0)

theorem recognition_backedge_early_saves_vs_late_collapses_wen_witness :
    recognition_backedge_early_saves_vs_late_collapses_wen_stmt :=
  fun S Obs1 Obs2 P s0 t_ref t_dead floor hBefore hSafePres hRawDead Premise1 _ obs1 m1 hSound1 hPrior hFire hPreFloor hSwitchHeadroom Premise2 _ obs2 tr_hon hHon hAgree =>
    DaoliKernelExport.recognition_backedge_early_saves_vs_late_collapses
      S Obs1 Obs2 P s0 t_ref t_dead floor hBefore hSafePres hRawDead
      Premise1 obs1 m1 hSound1 hPrior hFire hPreFloor hSwitchHeadroom
      Premise2 obs2 tr_hon hHon hAgree

theorem recognition_backedge_early_saves_vs_late_collapses_becoming_witness :
    recognition_backedge_early_saves_vs_late_collapses_becoming_stmt :=
  fun _ _ _ P s0 t_ref t_dead floor hBefore hSafePres hRawDead Premise1 _ obs1 m1 hSound1 hPrior hFire hPreFloor hSwitchHeadroom Premise2 _ obs2 tr_hon hHon hAgree =>
    Becoming.SeamLoop.recognition_backedge_early_saves_vs_late_collapses
      P s0 t_ref t_dead floor hBefore hSafePres hRawDead
      Premise1 obs1 m1 hSound1 hPrior hFire hPreFloor hSwitchHeadroom
      Premise2 obs2 tr_hon hHon hAgree

theorem recognition_backedge_early_saves_vs_late_collapses_equiv :
    recognition_backedge_early_saves_vs_late_collapses_wen_stmt ↔
    recognition_backedge_early_saves_vs_late_collapses_becoming_stmt := by
  constructor
  · intro h S Obs1 Obs2 P s0 t_ref t_dead floor hBefore hSafePres hRawDead
      Premise1 hExt1 obs1 m1 hSound1 hPrior hFire hPreFloor hSwitchHeadroom
      Premise2 hExt2 obs2 tr_hon hHon hAgree
    let PD := dPlantCtrlOfPlantCtrl P
    let Premise1' : (DNat → S) → Prop := fun dtr => Premise1 (fun n => dtr (dnOfNat n))
    let Premise2' : (DNat → S) → Prop := fun dtr => Premise2 (fun n => dtr (dnOfNat n))
    have hExt1' : ∀ f g : DNat → S, (∀ t, DEq.{1} S (f t) (g t)) → Premise1' f → Premise1' g :=
      fun f g hfg hf => hExt1 _ _ (fun n => (deq_iff_eq _ _).mp (hfg (dnOfNat n))) hf
    have hExt2' : ∀ f g : DNat → S, (∀ t, DEq.{1} S (f t) (g t)) → Premise2' f → Premise2' g :=
      fun f g hfg hf => hExt2 _ _ (fun n => (deq_iff_eq _ _).mp (hfg (dnOfNat n))) hf
    have hBefore' : Le (DNat.succ (dnOfNat t_ref)) (dnOfNat t_dead) := (le_iff_nat_le _ _).mpr hBefore
    have hSafe' : ∀ s, Le (dnOfNat floor) (DaoliKernelExport.MonitorControlledPlant.res S PD s) →
        Le (dnOfNat floor) (DaoliKernelExport.MonitorControlledPlant.res S PD (P.safeStep s)) :=
      fun s hs => (le_iff_nat_le _ _).mpr (hSafePres s ((le_iff_nat_le _ _).mp hs))
    have hRawDead' : DEq.{1} DNat (DaoliKernelExport.MonitorControlledPlant.res S PD
        (DaoliKernelExport.rawDrainOrbit S PD s0 (dnOfNat t_dead))) DNat.zero := by
      rw [rawDrainOrbit_nat_to_dn]
      exact (deq_iff_eq _ _).mpr (congrArg dnOfNat hRawDead)
    have hSound1' : DaoliKernelExport.MonitorSound S Obs1 Premise1' obs1 (dPMOfPM m1) := by
      intro dtr dT hP
      have hB := hSound1 (fun n => dtr (dnOfNat n)) (natOfDn dT) hP
      show DEq.{1} DBool (dbOfBool (m1.refutes (listOfDList (DaoliKernelExport.tracePrefix Obs1
          (DaoliKernelExport.upStreamOf S Obs1 obs1 dtr) dT)))) DBool.bfalse
      rw [tracePrefix_dn_to_nat]
      exact (deq_iff_eq _ _).mpr (congrArg dbOfBool hB)
    have hPrior' : ∀ k, Le (DNat.succ k) (dnOfNat t_ref) → DEq.{1} DBool
        (DaoliKernelExport.PremiseMonitor.refutes Obs1 (dPMOfPM m1)
          (DaoliKernelExport.tracePrefix Obs1 (DaoliKernelExport.upStreamOf S Obs1 obs1
            (DaoliKernelExport.rawDrainOrbit S PD s0)) k)) DBool.bfalse := by
      intro k hk
      have hkLt : natOfDn k < t_ref := (le_iff_nat_le (natOfDn k + 1) t_ref).mp (by
        show DaoliKernelExport.Le (DNat.succ (dnOfNat (natOfDn k))) (dnOfNat t_ref)
        rw [dnOfNat_natOfDn]; exact hk)
      show DEq.{1} DBool (dbOfBool (m1.refutes (listOfDList (DaoliKernelExport.tracePrefix Obs1
        (DaoliKernelExport.upStreamOf S Obs1 obs1 (DaoliKernelExport.rawDrainOrbit S PD s0)) k)))) DBool.bfalse
      unfold DaoliKernelExport.upStreamOf
      rw [tracePrefix_dn_to_nat]
      have hUp := tracePrefix_congr (fun n => by
        show obs1 (DaoliKernelExport.rawDrainOrbit S PD s0 (dnOfNat n)) =
          Becoming.PremiseRecognition.upStreamOf obs1 (Becoming.SeamLoop.rawDrainOrbit P s0) n
        rw [rawDrainOrbit_nat_to_dn]; rfl) (natOfDn k)
      rw [hUp, hPrior (natOfDn k) hkLt]
      exact DEq.refl
    have hFire' : DEq.{1} DBool (DaoliKernelExport.PremiseMonitor.refutes Obs1 (dPMOfPM m1)
        (DaoliKernelExport.tracePrefix Obs1 (DaoliKernelExport.upStreamOf S Obs1 obs1
          (DaoliKernelExport.rawDrainOrbit S PD s0)) (dnOfNat t_ref))) DBool.btrue := by
      show DEq.{1} DBool (dbOfBool (m1.refutes (listOfDList (DaoliKernelExport.tracePrefix Obs1
        (DaoliKernelExport.upStreamOf S Obs1 obs1 (DaoliKernelExport.rawDrainOrbit S PD s0)) (dnOfNat t_ref))))) DBool.btrue
      unfold DaoliKernelExport.upStreamOf
      rw [tracePrefix_dn_to_nat, natOfDn_dnOfNat]
      have hUp := tracePrefix_congr (fun n => by
        show obs1 (DaoliKernelExport.rawDrainOrbit S PD s0 (dnOfNat n)) =
          Becoming.PremiseRecognition.upStreamOf obs1 (Becoming.SeamLoop.rawDrainOrbit P s0) n
        rw [rawDrainOrbit_nat_to_dn]; rfl) t_ref
      rw [hUp, hFire]
      exact DEq.refl
    have hPreFloor' : ∀ t, Le t (dnOfNat t_ref) →
        Le (dnOfNat floor) (DaoliKernelExport.MonitorControlledPlant.res S PD
          (DaoliKernelExport.rawDrainOrbit S PD s0 t)) := by
      intro t ht
      have htLe : natOfDn t ≤ t_ref := (le_iff_nat_le (natOfDn t) t_ref).mp (by rw [dnOfNat_natOfDn]; exact ht)
      have hR : DaoliKernelExport.rawDrainOrbit S PD s0 t = Becoming.SeamLoop.rawDrainOrbit P s0 (natOfDn t) := by
        rw [← dnOfNat_natOfDn t, rawDrainOrbit_nat_to_dn, natOfDn_dnOfNat]
      rw [hR]
      exact (le_iff_nat_le _ _).mpr (hPreFloor (natOfDn t) htLe)
    have hSwitch' : Le (dnOfNat floor) (DaoliKernelExport.MonitorControlledPlant.res S PD
        (P.switchStep (DaoliKernelExport.rawDrainOrbit S PD s0 (dnOfNat t_ref)))) := by
      rw [rawDrainOrbit_nat_to_dn]
      exact (le_iff_nat_le _ _).mpr hSwitchHeadroom
    have hHon' : Premise2' (fun d => tr_hon (natOfDn d)) :=
      hExt2 tr_hon _ (fun n => by show tr_hon n = tr_hon (natOfDn (dnOfNat n)); rw [natOfDn_dnOfNat]) hHon
    have hAgree' : ∀ t, Le t (dnOfNat t_dead) → DEq.{1} Obs2 (obs2 (tr_hon (natOfDn t)))
        (obs2 (DaoliKernelExport.rawDrainOrbit S PD s0 t)) := by
      intro t ht
      have htLe : natOfDn t ≤ t_dead := (le_iff_nat_le (natOfDn t) t_dead).mp (by rw [dnOfNat_natOfDn]; exact ht)
      have hR : DaoliKernelExport.rawDrainOrbit S PD s0 t = Becoming.SeamLoop.rawDrainOrbit P s0 (natOfDn t) := by
        rw [← dnOfNat_natOfDn t, rawDrainOrbit_nat_to_dn, natOfDn_dnOfNat]
      rw [hR]
      exact (deq_iff_eq _ _).mpr (hAgree (natOfDn t) htLe)
    have raw := h S Obs1 Obs2 PD s0 (dnOfNat t_ref) (dnOfNat t_dead) (dnOfNat floor)
      hBefore' hSafe' hRawDead' Premise1' hExt1' obs1 (dPMOfPM m1) hSound1' hPrior' hFire'
      hPreFloor' hSwitch' Premise2' hExt2' obs2 (fun d => tr_hon (natOfDn d)) hHon' hAgree'
    have ⟨leftD, rightD⟩ := (dand_iff_and _ _).mp raw
    have ⟨hNotP1D, r1⟩ := (dand_iff_and _ _).mp leftD
    have ⟨hSwRefD, r2⟩ := (dand_iff_and _ _).mp r1
    have ⟨hSwDeadD, hAllD⟩ := (dand_iff_and _ _).mp r2
    have hNotP1 : ¬ Premise1 (Becoming.SeamLoop.rawDrainOrbit P s0) := fun hp =>
      (dnot_iff_not _).mp hNotP1D (hExt1 _ _ (fun n => by
        show Becoming.SeamLoop.rawDrainOrbit P s0 n = DaoliKernelExport.rawDrainOrbit S PD s0 (dnOfNat n)
        rw [rawDrainOrbit_nat_to_dn]) hp)
    have hSwRef : (Becoming.SeamLoop.monitorControlledOrbit P obs1 m1 s0 (t_ref + 1)).2.1 = true := by
      have eq1 := (deq_iff_eq _ _).mp hSwRefD
      change DaoliKernelExport.LoopState.switched S Obs1
        (DaoliKernelExport.monitorControlledOrbit S Obs1 PD obs1 (dPMOfPM m1) s0 (dnOfNat (t_ref + 1))) = DBool.btrue at eq1
      rw [monitorControlledOrbit_nat_to_dn, switched_dLoop] at eq1
      have eqB := _root_.congrArg boolOfDb eq1
      rw [boolOfDb_dbOfBool] at eqB
      exact eqB
    have hSwDead : (Becoming.SeamLoop.monitorControlledOrbit P obs1 m1 s0 t_dead).2.1 = true := by
      have eq1 := (deq_iff_eq _ _).mp hSwDeadD
      rw [monitorControlledOrbit_nat_to_dn, switched_dLoop] at eq1
      have eqB := _root_.congrArg boolOfDb eq1
      rw [boolOfDb_dbOfBool] at eqB
      exact eqB
    have hAll : ∀ t : Nat, floor ≤ P.res (Becoming.SeamLoop.monitorControlledOrbit P obs1 m1 s0 t).1 := by
      intro t
      have htD := hAllD (dnOfNat t)
      rw [monitorControlledOrbit_nat_to_dn, plant_dLoop] at htD
      exact (le_iff_nat_le _ _).mp htD
    refine ⟨⟨hNotP1, hSwRef, hSwDead, hAll⟩, fun m2 hSound2 => ?_⟩
    have hSound2' : DaoliKernelExport.MonitorSound S Obs2 Premise2' obs2 (dPMOfPM m2) := by
      intro dtr dT hP
      have hB := hSound2 (fun n => dtr (dnOfNat n)) (natOfDn dT) hP
      show DEq.{1} DBool (dbOfBool (m2.refutes (listOfDList (DaoliKernelExport.tracePrefix Obs2
          (DaoliKernelExport.upStreamOf S Obs2 obs2 dtr) dT)))) DBool.bfalse
      rw [tracePrefix_dn_to_nat]
      exact (deq_iff_eq _ _).mpr (congrArg dbOfBool hB)
    have m2Raw := rightD (dPMOfPM m2) hSound2'
    have ⟨hVerAllD, r3⟩ := (dand_iff_and _ _).mp m2Raw
    have ⟨hSw2DeadD, hRes2DeadD⟩ := (dand_iff_and _ _).mp r3
    have hVerAll : ∀ t, t ≤ t_dead → Becoming.PremiseRecognition.monitorVerdict m2
        (Becoming.PremiseRecognition.tracePrefix
          (Becoming.PremiseRecognition.upStreamOf obs2 (Becoming.SeamLoop.rawDrainOrbit P s0)) t) =
        Becoming.Undecided.Value.u := by
      intro t ht
      have eq1 := (deq_iff_eq _ _).mp (hVerAllD (dnOfNat t) ((le_iff_nat_le _ _).mpr ht))
      unfold DaoliKernelExport.monitorVerdict DaoliKernelExport.upStreamOf at eq1
      change (@DBool.rec.{1} (fun _ => DaoliKernelExport.UndecidedValue)
        DaoliKernelExport.UndecidedValue.u DaoliKernelExport.UndecidedValue.f
        (dbOfBool (m2.refutes (listOfDList (DaoliKernelExport.tracePrefix Obs2
          (fun d => obs2 (DaoliKernelExport.rawDrainOrbit S PD s0 d)) (dnOfNat t)))))) =
        DaoliKernelExport.UndecidedValue.u at eq1
      rw [tracePrefix_dn_to_nat, natOfDn_dnOfNat] at eq1
      have hUp := tracePrefix_congr (fun n => by
        show obs2 (DaoliKernelExport.rawDrainOrbit S PD s0 (dnOfNat n)) =
          Becoming.PremiseRecognition.upStreamOf obs2 (Becoming.SeamLoop.rawDrainOrbit P s0) n
        rw [rawDrainOrbit_nat_to_dn]; rfl) t
      rw [hUp] at eq1
      have eqU := _root_.congrArg undecOfDUndec eq1
      cases hR : m2.refutes (Becoming.PremiseRecognition.tracePrefix
          (Becoming.PremiseRecognition.upStreamOf obs2 (Becoming.SeamLoop.rawDrainOrbit P s0)) t)
      · unfold Becoming.PremiseRecognition.monitorVerdict; rw [hR]; rfl
      · rw [hR] at eqU; exact False.elim (Becoming.Undecided.Value.noConfusion eqU)
    have hSw2Dead : (Becoming.SeamLoop.monitorControlledOrbit P obs2 m2 s0 t_dead).2.1 = false := by
      have eq1 := (deq_iff_eq _ _).mp hSw2DeadD
      rw [monitorControlledOrbit_nat_to_dn, switched_dLoop] at eq1
      have eqB := _root_.congrArg boolOfDb eq1
      rw [boolOfDb_dbOfBool] at eqB
      exact eqB
    have hRes2Dead : P.res (Becoming.SeamLoop.monitorControlledOrbit P obs2 m2 s0 t_dead).1 = 0 := by
      have eq1 := (deq_iff_eq _ _).mp hRes2DeadD
      rw [monitorControlledOrbit_nat_to_dn, plant_dLoop] at eq1
      have eqN := _root_.congrArg natOfDn eq1
      change natOfDn (dnOfNat (P.res (Becoming.SeamLoop.monitorControlledOrbit P obs2 m2 s0 t_dead).1)) = 0 at eqN
      rw [natOfDn_dnOfNat] at eqN
      exact eqN
    exact ⟨hVerAll, hSw2Dead, hRes2Dead⟩
  · intro h S Obs1 Obs2 P s0 t_ref t_dead floor hBefore hSafePres hRawDead
      Premise1 hExt1 obs1 m1 hSound1 hPrior hFire hPreFloor hSwitchHeadroom
      Premise2 hExt2 obs2 tr_hon hHon hAgree
    let PB := plantCtrlOfDPlantCtrl P
    let Premise1' : (Nat → S) → Prop := fun tr => Premise1 (fun d => tr (natOfDn d))
    let Premise2' : (Nat → S) → Prop := fun tr => Premise2 (fun d => tr (natOfDn d))
    have hExt1' : ∀ f g : Nat → S, (∀ t, f t = g t) → Premise1' f → Premise1' g :=
      fun f g hfg hf => hExt1 _ _ (fun d => (deq_iff_eq _ _).mpr (hfg (natOfDn d))) hf
    have hExt2' : ∀ f g : Nat → S, (∀ t, f t = g t) → Premise2' f → Premise2' g :=
      fun f g hfg hf => hExt2 _ _ (fun d => (deq_iff_eq _ _).mpr (hfg (natOfDn d))) hf
    have hBefore' : natOfDn t_ref < natOfDn t_dead := (le_iff_nat_le_d _ _).mp hBefore
    have hSafe' : ∀ s, natOfDn floor ≤ PB.res s → natOfDn floor ≤ PB.res (PB.safeStep s) :=
      fun s hs => (le_iff_nat_le_d _ _).mp (hSafePres s ((le_iff_nat_le_d _ _).mpr hs))
    have hRawDead' : PB.res (Becoming.SeamLoop.rawDrainOrbit PB s0 (natOfDn t_dead)) = 0 := by
      rw [rawDrainOrbit_dn_to_nat]
      exact congrArg natOfDn ((deq_iff_eq _ _).mp hRawDead)
    have hSound1' : Becoming.PremiseRecognition.MonitorSound Premise1' obs1 (pmOfDPM m1) := by
      intro tr t hP
      have hD := hSound1 (fun d => tr (natOfDn d)) (dnOfNat t) hP
      show boolOfDb (DaoliKernelExport.PremiseMonitor.refutes Obs1 m1
          (dListOfList (Becoming.PremiseRecognition.tracePrefix (Becoming.PremiseRecognition.upStreamOf obs1 tr) t))) = false
      rw [← tracePrefix_nat_to_dn]
      exact congrArg boolOfDb ((deq_iff_eq _ _).mp hD)
    have hPrior' : ∀ k, k < natOfDn t_ref → (pmOfDPM m1).refutes (Becoming.PremiseRecognition.tracePrefix
        (Becoming.PremiseRecognition.upStreamOf obs1 (Becoming.SeamLoop.rawDrainOrbit PB s0)) k) = false := by
      intro k hk
      have hkD : Le (DNat.succ (dnOfNat k)) t_ref := by
        have h1 : Le (dnOfNat (k + 1)) (dnOfNat (natOfDn t_ref)) := (le_iff_nat_le _ _).mpr hk
        rw [dnOfNat_natOfDn] at h1; exact h1
      have hRefD := (deq_iff_eq _ _).mp (hPrior (dnOfNat k) hkD)
      show boolOfDb (DaoliKernelExport.PremiseMonitor.refutes Obs1 m1
        (dListOfList (Becoming.PremiseRecognition.tracePrefix
          (Becoming.PremiseRecognition.upStreamOf obs1 (Becoming.SeamLoop.rawDrainOrbit PB s0)) k))) = false
      unfold Becoming.PremiseRecognition.upStreamOf
      have hCon := tracePrefix_congr (fun n => by
        show obs1 (Becoming.SeamLoop.rawDrainOrbit PB s0 n) =
          obs1 (DaoliKernelExport.rawDrainOrbit S P s0 (dnOfNat n))
        have hR := rawDrainOrbit_dn_to_nat P s0 (dnOfNat n)
        rw [natOfDn_dnOfNat] at hR; rw [hR]) k
      rw [hCon, ← tracePrefix_nat_to_dn]
      have hDCon := dtracePrefix_congr (fun d => by
        show obs1 (DaoliKernelExport.rawDrainOrbit S P s0 (dnOfNat (natOfDn d))) =
          obs1 (DaoliKernelExport.rawDrainOrbit S P s0 d)
        rw [dnOfNat_natOfDn]) (dnOfNat k)
      unfold DaoliKernelExport.upStreamOf at hRefD
      rw [hDCon, hRefD]; rfl
    have hFire' : (pmOfDPM m1).refutes (Becoming.PremiseRecognition.tracePrefix
        (Becoming.PremiseRecognition.upStreamOf obs1 (Becoming.SeamLoop.rawDrainOrbit PB s0)) (natOfDn t_ref)) = true := by
      have hRefD := (deq_iff_eq _ _).mp hFire
      show boolOfDb (DaoliKernelExport.PremiseMonitor.refutes Obs1 m1
        (dListOfList (Becoming.PremiseRecognition.tracePrefix
          (Becoming.PremiseRecognition.upStreamOf obs1 (Becoming.SeamLoop.rawDrainOrbit PB s0)) (natOfDn t_ref)))) = true
      unfold Becoming.PremiseRecognition.upStreamOf
      have hCon := tracePrefix_congr (fun n => by
        show obs1 (Becoming.SeamLoop.rawDrainOrbit PB s0 n) =
          obs1 (DaoliKernelExport.rawDrainOrbit S P s0 (dnOfNat n))
        have hR := rawDrainOrbit_dn_to_nat P s0 (dnOfNat n)
        rw [natOfDn_dnOfNat] at hR; rw [hR]) (natOfDn t_ref)
      rw [hCon, ← tracePrefix_nat_to_dn, dnOfNat_natOfDn]
      have hDCon := dtracePrefix_congr (fun d => by
        show obs1 (DaoliKernelExport.rawDrainOrbit S P s0 (dnOfNat (natOfDn d))) =
          obs1 (DaoliKernelExport.rawDrainOrbit S P s0 d)
        rw [dnOfNat_natOfDn]) t_ref
      unfold DaoliKernelExport.upStreamOf at hRefD
      rw [hDCon, hRefD]; rfl
    have hPreFloor' : ∀ t, t ≤ natOfDn t_ref → natOfDn floor ≤ PB.res (Becoming.SeamLoop.rawDrainOrbit PB s0 t) := by
      intro t ht
      have htD : Le (dnOfNat t) t_ref := (le_iff_nat_le_d (dnOfNat t) t_ref).mpr (by rw [natOfDn_dnOfNat]; exact ht)
      have hR : Becoming.SeamLoop.rawDrainOrbit PB s0 t = DaoliKernelExport.rawDrainOrbit S P s0 (dnOfNat t) := by
        have h1 := rawDrainOrbit_dn_to_nat P s0 (dnOfNat t)
        rw [natOfDn_dnOfNat] at h1; exact h1
      rw [hR]
      exact (le_iff_nat_le_d _ _).mp (hPreFloor (dnOfNat t) htD)
    have hSwitch' : natOfDn floor ≤ PB.res (PB.switchStep (Becoming.SeamLoop.rawDrainOrbit PB s0 (natOfDn t_ref))) := by
      rw [rawDrainOrbit_dn_to_nat]
      exact (le_iff_nat_le_d _ _).mp hSwitchHeadroom
    have hHon' : Premise2' (fun n => tr_hon (dnOfNat n)) :=
      hExt2 tr_hon _ (fun d => (deq_iff_eq _ _).mpr (by show tr_hon d = tr_hon (dnOfNat (natOfDn d)); rw [dnOfNat_natOfDn])) hHon
    have hAgree' : ∀ t, t ≤ natOfDn t_dead →
        obs2 (tr_hon (dnOfNat t)) = obs2 (Becoming.SeamLoop.rawDrainOrbit PB s0 t) := by
      intro t ht
      have htD : Le (dnOfNat t) t_dead := (le_iff_nat_le_d (dnOfNat t) t_dead).mpr (by rw [natOfDn_dnOfNat]; exact ht)
      have hR : Becoming.SeamLoop.rawDrainOrbit PB s0 t = DaoliKernelExport.rawDrainOrbit S P s0 (dnOfNat t) := by
        have h1 := rawDrainOrbit_dn_to_nat P s0 (dnOfNat t)
        rw [natOfDn_dnOfNat] at h1; exact h1
      rw [hR]
      exact (deq_iff_eq _ _).mp (hAgree (dnOfNat t) htD)
    have ⟨⟨hNotP1, hSwRef, hSwDead, hAll⟩, rightB⟩ := h S Obs1 Obs2 PB s0 (natOfDn t_ref) (natOfDn t_dead)
      (natOfDn floor) hBefore' hSafe' hRawDead' Premise1' hExt1' obs1 (pmOfDPM m1) hSound1' hPrior' hFire'
      hPreFloor' hSwitch' Premise2' hExt2' obs2 (fun n => tr_hon (dnOfNat n)) hHon' hAgree'
    have hNotP1D : Premise1 (DaoliKernelExport.rawDrainOrbit S P s0) → DFalse :=
      (dnot_iff_not _).mpr fun hp => hNotP1 (hExt1 _ _ (fun d => (deq_iff_eq _ _).mpr (by
        show DaoliKernelExport.rawDrainOrbit S P s0 d = Becoming.SeamLoop.rawDrainOrbit PB s0 (natOfDn d)
        exact (rawDrainOrbit_dn_to_nat P s0 d).symm)) hp)
    have hSwRefD : DEq.{1} DBool (DaoliKernelExport.LoopState.switched S Obs1
        (DaoliKernelExport.monitorControlledOrbit S Obs1 P obs1 m1 s0 (DNat.succ t_ref))) DBool.btrue := by
      change (Becoming.SeamLoop.monitorControlledOrbit PB obs1 (pmOfDPM m1) s0 (natOfDn (DNat.succ t_ref))).2.1 = true at hSwRef
      rw [monitorControlledOrbit_dn_to_nat] at hSwRef
      have eq1 := congrArg dbOfBool hSwRef
      change dbOfBool (boolOfDb (DaoliKernelExport.LoopState.switched S Obs1
        (DaoliKernelExport.monitorControlledOrbit S Obs1 P obs1 m1 s0 (DNat.succ t_ref)))) = DBool.btrue at eq1
      rw [dbOfBool_boolOfDb] at eq1
      exact (deq_iff_eq _ _).mpr eq1
    have hSwDeadD : DEq.{1} DBool (DaoliKernelExport.LoopState.switched S Obs1
        (DaoliKernelExport.monitorControlledOrbit S Obs1 P obs1 m1 s0 t_dead)) DBool.btrue := by
      rw [monitorControlledOrbit_dn_to_nat] at hSwDead
      have eq1 := congrArg dbOfBool hSwDead
      change dbOfBool (boolOfDb (DaoliKernelExport.LoopState.switched S Obs1
        (DaoliKernelExport.monitorControlledOrbit S Obs1 P obs1 m1 s0 t_dead))) = DBool.btrue at eq1
      rw [dbOfBool_boolOfDb] at eq1
      exact (deq_iff_eq _ _).mpr eq1
    have hAllD : ∀ t : DNat, Le floor (DaoliKernelExport.MonitorControlledPlant.res S P
        (DaoliKernelExport.LoopState.plant S Obs1
          (DaoliKernelExport.monitorControlledOrbit S Obs1 P obs1 m1 s0 t))) := by
      intro t
      have htB := hAll (natOfDn t)
      rw [monitorControlledOrbit_dn_to_nat] at htB
      exact (le_iff_nat_le_d _ _).mpr htB
    refine (dand_iff_and _ _).mpr ⟨(dand_iff_and _ _).mpr ⟨hNotP1D,
      (dand_iff_and _ _).mpr ⟨hSwRefD, (dand_iff_and _ _).mpr ⟨hSwDeadD, hAllD⟩⟩⟩, fun m2 hSound2 => ?_⟩
    have hSound2' : Becoming.PremiseRecognition.MonitorSound Premise2' obs2 (pmOfDPM m2) := by
      intro tr t hP
      have hD := hSound2 (fun d => tr (natOfDn d)) (dnOfNat t) hP
      show boolOfDb (DaoliKernelExport.PremiseMonitor.refutes Obs2 m2
          (dListOfList (Becoming.PremiseRecognition.tracePrefix (Becoming.PremiseRecognition.upStreamOf obs2 tr) t))) = false
      rw [← tracePrefix_nat_to_dn]
      exact congrArg boolOfDb ((deq_iff_eq _ _).mp hD)
    have ⟨hVerAll, hSw2Dead, hRes2Dead⟩ := rightB (pmOfDPM m2) hSound2'
    have hVerAllD : ∀ t, Le t t_dead → DEq.{1} DaoliKernelExport.UndecidedValue
        (DaoliKernelExport.monitorVerdict Obs2 m2
          (DaoliKernelExport.tracePrefix Obs2 (DaoliKernelExport.upStreamOf S Obs2 obs2
            (DaoliKernelExport.rawDrainOrbit S P s0)) t)) DaoliKernelExport.UndecidedValue.u := by
      intro t ht
      have hVB := hVerAll (natOfDn t) ((le_iff_nat_le_d _ _).mp ht)
      unfold Becoming.PremiseRecognition.upStreamOf at hVB
      have hCon := tracePrefix_congr (fun n => by
        show obs2 (Becoming.SeamLoop.rawDrainOrbit PB s0 n) =
          obs2 (DaoliKernelExport.rawDrainOrbit S P s0 (dnOfNat n))
        have hR := rawDrainOrbit_dn_to_nat P s0 (dnOfNat n)
        rw [natOfDn_dnOfNat] at hR; rw [hR]) (natOfDn t)
      rw [hCon] at hVB
      unfold Becoming.PremiseRecognition.monitorVerdict at hVB
      have hPrefD : dListOfList (Becoming.PremiseRecognition.tracePrefix
          (fun n => obs2 (DaoliKernelExport.rawDrainOrbit S P s0 (dnOfNat n))) (natOfDn t)) =
          DaoliKernelExport.tracePrefix Obs2 (DaoliKernelExport.upStreamOf S Obs2 obs2
            (DaoliKernelExport.rawDrainOrbit S P s0)) t := by
        unfold DaoliKernelExport.upStreamOf
        rw [← tracePrefix_nat_to_dn, dnOfNat_natOfDn]
        exact dtracePrefix_congr (fun d => by
          show obs2 (DaoliKernelExport.rawDrainOrbit S P s0 (dnOfNat (natOfDn d))) =
            obs2 (DaoliKernelExport.rawDrainOrbit S P s0 d)
          rw [dnOfNat_natOfDn]) t
      cases hRef : DaoliKernelExport.PremiseMonitor.refutes Obs2 m2
          (DaoliKernelExport.tracePrefix Obs2 (DaoliKernelExport.upStreamOf S Obs2 obs2
            (DaoliKernelExport.rawDrainOrbit S P s0)) t)
      · unfold DaoliKernelExport.monitorVerdict
        rw [hRef]
        exact DEq.refl
      · have hRefB : (pmOfDPM m2).refutes (Becoming.PremiseRecognition.tracePrefix
            (fun n => obs2 (DaoliKernelExport.rawDrainOrbit S P s0 (dnOfNat n))) (natOfDn t)) = true := by
          show boolOfDb (DaoliKernelExport.PremiseMonitor.refutes Obs2 m2
            (dListOfList (Becoming.PremiseRecognition.tracePrefix
              (fun n => obs2 (DaoliKernelExport.rawDrainOrbit S P s0 (dnOfNat n))) (natOfDn t)))) = true
          rw [hPrefD, hRef]; rfl
        rw [hRefB] at hVB
        exact False.elim (Becoming.Undecided.Value.noConfusion hVB)
    have hSw2DeadD : DEq.{1} DBool (DaoliKernelExport.LoopState.switched S Obs2
        (DaoliKernelExport.monitorControlledOrbit S Obs2 P obs2 m2 s0 t_dead)) DBool.bfalse := by
      rw [monitorControlledOrbit_dn_to_nat] at hSw2Dead
      have eq1 := congrArg dbOfBool hSw2Dead
      change dbOfBool (boolOfDb (DaoliKernelExport.LoopState.switched S Obs2
        (DaoliKernelExport.monitorControlledOrbit S Obs2 P obs2 m2 s0 t_dead))) = DBool.bfalse at eq1
      rw [dbOfBool_boolOfDb] at eq1
      exact (deq_iff_eq _ _).mpr eq1
    have hRes2DeadD : DEq.{1} DNat (DaoliKernelExport.MonitorControlledPlant.res S P
        (DaoliKernelExport.LoopState.plant S Obs2
          (DaoliKernelExport.monitorControlledOrbit S Obs2 P obs2 m2 s0 t_dead))) DNat.zero := by
      rw [monitorControlledOrbit_dn_to_nat] at hRes2Dead
      have eq1 := congrArg dnOfNat hRes2Dead
      change dnOfNat (natOfDn (DaoliKernelExport.MonitorControlledPlant.res S P
        (DaoliKernelExport.LoopState.plant S Obs2
          (DaoliKernelExport.monitorControlledOrbit S Obs2 P obs2 m2 s0 t_dead)))) = DNat.zero at eq1
      rw [dnOfNat_natOfDn] at eq1
      exact (deq_iff_eq _ _).mpr eq1
    exact (dand_iff_and _ _).mpr ⟨hVerAllD, (dand_iff_and _ _).mpr ⟨hSw2DeadD, hRes2DeadD⟩⟩

-- =============================================================================
-- 13. facade_collapse_witness
-- =============================================================================

def facade_collapse_witness_wen_stmt : Prop :=
  DAnd
    (DEq.{1} DNat (DaoliKernelExport.MonitorControlledPlant.res DaoliKernelExport.PlantState
        DaoliKernelExport.sharedFacadePlant
        (DaoliKernelExport.rawDrainOrbit DaoliKernelExport.PlantState
          DaoliKernelExport.sharedFacadePlant DaoliKernelExport.rw_s0
          (DNat.succ (DNat.succ (DNat.succ DNat.zero))))) DNat.zero)
    (DAnd
      (DEq.{1} DBool (DaoliKernelExport.LoopState.switched DaoliKernelExport.PlantState DNat
          (DaoliKernelExport.monitorControlledOrbit DaoliKernelExport.PlantState DNat
            DaoliKernelExport.sharedFacadePlant DaoliKernelExport.PlantState.sub
            (DaoliKernelExport.stepViolationMonitor (DNat.succ DNat.zero)) DaoliKernelExport.rw_s0
            (DNat.succ (DNat.succ DNat.zero)))) DBool.btrue)
      (DaoliKernelExport.FiberViabilitySplit DaoliKernelExport.FinitePlantHistory
        (DaoliKernelExport.List.{0} DNat)
        (DaoliKernelExport.obsPrefix (DNat.succ (DNat.succ (DNat.succ DNat.zero))))
        DaoliKernelExport.historyViable))

def facade_collapse_witness_becoming_stmt : Prop :=
  (Becoming.SeamLoop.rawDrainOrbit Becoming.SeamLoop.sharedFacadePlant
      (Becoming.PerformativeRecognition.initPlant 6) 3).sub = 0 ∧
  (Becoming.SeamLoop.monitorControlledOrbit Becoming.SeamLoop.sharedFacadePlant
      (fun s => s.sub) (Becoming.PremiseRecognition.stepViolationMonitor 1)
      (Becoming.PerformativeRecognition.initPlant 6) 2).2.1 = true ∧
  Becoming.OplaxHistory.FiberViabilitySplit
    (Becoming.PerformativeRecognition.obsPrefix 3)
    Becoming.PerformativeRecognition.historyViable

theorem facade_collapse_witness_wen_witness : facade_collapse_witness_wen_stmt :=
  DaoliKernelExport.facade_collapse_witness

theorem facade_collapse_witness_becoming_witness : facade_collapse_witness_becoming_stmt :=
  ⟨Becoming.SeamLoop.recognition_backedge_witness.1.1,
   Becoming.SeamLoop.recognition_backedge_witness.1.2.1,
   Becoming.SeamLoop.recognition_backedge_witness.2.2⟩

theorem fiberSplit_obsPrefix_equiv :
    DaoliKernelExport.FiberViabilitySplit DaoliKernelExport.FinitePlantHistory
      (DaoliKernelExport.List.{0} DNat) (DaoliKernelExport.obsPrefix (dnOfNat 3))
      DaoliKernelExport.historyViable ↔
    Becoming.OplaxHistory.FiberViabilitySplit
      (Becoming.PerformativeRecognition.obsPrefix 3)
      Becoming.PerformativeRecognition.historyViable := by
  constructor
  · intro h
    have ⟨u1, r1⟩ := (dexists_iff_exists _).mp h
    have ⟨u2, r2⟩ := (dexists_iff_exists _).mp r1
    have ⟨hEqD, r3⟩ := (dand_iff_and _ _).mp r2
    have ⟨hV1, hV2⟩ := (dand_iff_and _ _).mp r3
    refine ⟨fphOfDFph u1, fphOfDFph u2, ?_, ?_, ?_⟩
    · have eqD := (deq_iff_eq _ _).mp hEqD
      have eqL := congrArg (fun dl => (listOfDList dl).map natOfDn) eqD
      dsimp only at eqL
      rw [← obsPrefix_dn_to_nat (dnOfNat 3) u1, ← obsPrefix_dn_to_nat (dnOfNat 3) u2] at eqL
      rw [list_map_comp natOfDn dnOfNat _, list_map_comp natOfDn dnOfNat _] at eqL
      have hId1 : (Becoming.PerformativeRecognition.obsPrefix 3 (fphOfDFph u1)).map (fun x => natOfDn (dnOfNat x)) =
          Becoming.PerformativeRecognition.obsPrefix 3 (fphOfDFph u1) := by
        unfold Becoming.PerformativeRecognition.obsPrefix
        rw [list_map_comp]
        exact tracePrefix_congr (fun _ => natOfDn_dnOfNat _) 3
      have hId2 : (Becoming.PerformativeRecognition.obsPrefix 3 (fphOfDFph u2)).map (fun x => natOfDn (dnOfNat x)) =
          Becoming.PerformativeRecognition.obsPrefix 3 (fphOfDFph u2) := by
        unfold Becoming.PerformativeRecognition.obsPrefix
        rw [list_map_comp]
        exact tracePrefix_congr (fun _ => natOfDn_dnOfNat _) 3
      change (Becoming.PerformativeRecognition.obsPrefix (natOfDn (dnOfNat 3)) (fphOfDFph u1)).map
          (fun x => natOfDn (dnOfNat x)) =
        (Becoming.PerformativeRecognition.obsPrefix (natOfDn (dnOfNat 3)) (fphOfDFph u2)).map
          (fun x => natOfDn (dnOfNat x)) at eqL
      rw [natOfDn_dnOfNat] at eqL
      rw [hId1, hId2] at eqL
      exact eqL
    · exact (le_iff_nat_le_d (DNat.succ DNat.zero) (DaoliKernelExport.FinitePlantHistory.finalSub u1)).mp hV1
    · exact fun hv => (dnot_iff_not _).mp hV2
        ((le_iff_nat_le_d (DNat.succ DNat.zero) (DaoliKernelExport.FinitePlantHistory.finalSub u2)).mpr hv)
  · intro ⟨u1, u2, hEqB, hV1, hV2⟩
    refine DaoliKernelExport.Exists.mk (dFphOfFph u1)
      (DaoliKernelExport.Exists.mk (dFphOfFph u2)
        (DAnd.conj ?_ (DAnd.conj ?_ ?_)))
    · have eqL := congrArg (fun l => dListOfList (l.map dnOfNat)) hEqB
      dsimp only at eqL
      rw [← obsPrefix_nat_to_dn 3 u1, ← obsPrefix_nat_to_dn 3 u2] at eqL
      exact (deq_iff_eq _ _).mpr eqL
    · exact (le_iff_nat_le 1 u1.finalSub).mpr hV1
    · exact (dnot_iff_not _).mpr fun hv => hV2 ((le_iff_nat_le 1 u2.finalSub).mp hv)

theorem facade_collapse_witness_equiv :
    facade_collapse_witness_wen_stmt ↔ facade_collapse_witness_becoming_stmt := by
  constructor
  · intro h
    have ⟨_, r1⟩ := (dand_iff_and _ _).mp h
    have ⟨_, hSplitD⟩ := (dand_iff_and _ _).mp r1
    exact ⟨rfl, rfl, fiberSplit_obsPrefix_equiv.mp hSplitD⟩
  · intro ⟨_, _, hSplitB⟩
    exact DAnd.conj DEq.refl (DAnd.conj DEq.refl (fiberSplit_obsPrefix_equiv.mpr hSplitB))

-- =============================================================================
-- Zero-Axiom Verification Prints (39 theorems = 13 x 3)
-- =============================================================================

#print axioms agree_refutes_factorizing_cert_wen_witness
#print axioms agree_refutes_factorizing_cert_becoming_witness
#print axioms agree_refutes_factorizing_cert_equiv

#print axioms fiberSplit_via_agree_bus_wen_witness
#print axioms fiberSplit_via_agree_bus_becoming_witness
#print axioms fiberSplit_via_agree_bus_equiv

#print axioms premiseMonitor_via_agree_bus_wen_witness
#print axioms premiseMonitor_via_agree_bus_becoming_witness
#print axioms premiseMonitor_via_agree_bus_equiv

#print axioms no_green_light_from_agreement_wen_witness
#print axioms no_green_light_from_agreement_becoming_witness
#print axioms no_green_light_from_agreement_equiv

#print axioms steps_append_last_wen_witness
#print axioms steps_append_last_becoming_witness
#print axioms steps_append_last_equiv

#print axioms list_map_append_wen_witness
#print axioms list_map_append_becoming_witness
#print axioms list_map_append_equiv

#print axioms tracePrefix_succ_wen_witness
#print axioms tracePrefix_succ_becoming_witness
#print axioms tracePrefix_succ_equiv

#print axioms stepViolationMonitor_sound_wen_witness
#print axioms stepViolationMonitor_sound_becoming_witness
#print axioms stepViolationMonitor_sound_equiv

#print axioms monitorControlledOrbit_before_refute_wen_witness
#print axioms monitorControlledOrbit_before_refute_becoming_witness
#print axioms monitorControlledOrbit_before_refute_equiv

#print axioms monitorControlledOrbit_post_safe_wen_witness
#print axioms monitorControlledOrbit_post_safe_becoming_witness
#print axioms monitorControlledOrbit_post_safe_equiv

#print axioms monitorControlledOrbit_switched_persists_wen_witness
#print axioms monitorControlledOrbit_switched_persists_becoming_witness
#print axioms monitorControlledOrbit_switched_persists_equiv

#print axioms recognition_backedge_early_saves_vs_late_collapses_wen_witness
#print axioms recognition_backedge_early_saves_vs_late_collapses_becoming_witness
#print axioms recognition_backedge_early_saves_vs_late_collapses_equiv

#print axioms facade_collapse_witness_wen_witness
#print axioms facade_collapse_witness_becoming_witness
#print axioms facade_collapse_witness_equiv

end WenIdealEquiv.OpenGrowthSeamLoop


