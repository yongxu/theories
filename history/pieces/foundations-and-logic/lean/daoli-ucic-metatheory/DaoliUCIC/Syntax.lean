import DaoliUCIC.LevelAlgebra
import DaoliUCIC.TaintLattice

set_option genInjectivity false

/-! PRC5 Wave 2: seven-constructor syntax and capture-avoiding algebra.
Renaming and simultaneous substitution are pointwise: no function extensionality. -/
namespace DaoliUCIC

theorem list_append_nil {α : Type} (xs : List α) : xs ++ [] = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons x) ih

theorem list_append_assoc {α : Type} (xs ys zs : List α) :
    (xs ++ ys) ++ zs = xs ++ (ys ++ zs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons x) ih

abbrev ConstId := Nat

inductive RoleSlot where
  | any | premise | witness | domain | value | proof | motive | elim

def RoleSlot.beq (a b : RoleSlot) : Bool :=
  match a with
  | .any => match b with | .any => true | .premise => false | .witness => false | .domain => false | .value => false | .proof => false | .motive => false | .elim => false
  | .premise => match b with | .any => false | .premise => true | .witness => false | .domain => false | .value => false | .proof => false | .motive => false | .elim => false
  | .witness => match b with | .any => false | .premise => false | .witness => true | .domain => false | .value => false | .proof => false | .motive => false | .elim => false
  | .domain => match b with | .any => false | .premise => false | .witness => false | .domain => true | .value => false | .proof => false | .motive => false | .elim => false
  | .value => match b with | .any => false | .premise => false | .witness => false | .domain => false | .value => true | .proof => false | .motive => false | .elim => false
  | .proof => match b with | .any => false | .premise => false | .witness => false | .domain => false | .value => false | .proof => true | .motive => false | .elim => false
  | .motive => match b with | .any => false | .premise => false | .witness => false | .domain => false | .value => false | .proof => false | .motive => true | .elim => false
  | .elim => match b with | .any => false | .premise => false | .witness => false | .domain => false | .value => false | .proof => false | .motive => false | .elim => true

theorem RoleSlot.beq_iff_eq {a b : RoleSlot} : a.beq b = true ↔ a = b := by
  cases a <;> cases b <;> constructor <;> intro h <;> first | rfl | cases h

inductive Term : Type where
  | sort (l : Level)
  | var (i : Nat)
  | const (id : ConstId) (lvls : List Level) (effs : List TaintEffect)
  | pi (role : RoleSlot) (domEff latentEff : TaintEffect) (dom cod : Term)
  | lam (role : RoleSlot) (domEff captureEff : TaintEffect) (dom body : Term)
  | app (fn arg : Term)
  | letIn (dom val body : Term)

namespace Term

def prop : Term := .sort .zero
def type0 : Term := .sort (.succ .zero)
def constSimple (id : ConstId) : Term := .const id [] []
def piClean (dom cod : Term) : Term := .pi .any .cleanS1 .cleanS1 dom cod
def lamClean (dom body : Term) : Term := .lam .any .cleanS1 .cleanS1 dom body

def upRen (r : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => r i + 1

def rename (r : Nat → Nat) : Term → Term
  | .sort l => .sort l
  | .var i => .var (r i)
  | .const id ls es => .const id ls es
  | .pi role de le a b => .pi role de le (a.rename r) (b.rename (upRen r))
  | .lam role de ce a b => .lam role de ce (a.rename r) (b.rename (upRen r))
  | .app f a => .app (f.rename r) (a.rename r)
  | .letIn a v b => .letIn (a.rename r) (v.rename r) (b.rename (upRen r))

def shiftIndex (amount : Nat) : Nat → Nat → Nat
  | 0, i => i + amount
  | _ + 1, 0 => 0
  | c + 1, i + 1 => shiftIndex amount c i + 1

def shift (amount cutoff : Nat) (t : Term) : Term :=
  t.rename (shiftIndex amount cutoff)

def upSub (s : Nat → Term) : Nat → Term
  | 0 => .var 0
  | i + 1 => (s i).rename Nat.succ

def bind (s : Nat → Term) : Term → Term
  | .sort l => .sort l
  | .var i => s i
  | .const id ls es => .const id ls es
  | .pi role de le a b => .pi role de le (a.bind s) (b.bind (upSub s))
  | .lam role de ce a b => .lam role de ce (a.bind s) (b.bind (upSub s))
  | .app f a => .app (f.bind s) (a.bind s)
  | .letIn a v b => .letIn (a.bind s) (v.bind s) (b.bind (upSub s))

def single (arg : Term) : Nat → Term
  | 0 => arg
  | i + 1 => .var i

def atDepth (s : Nat → Term) : Nat → Nat → Term
  | 0 => s
  | d + 1 => upSub (atDepth s d)

/-- The surviving index after deleting one variable; none marks the replacement. -/
def cutIndex : Nat → Nat → Option Nat
  | 0, 0 => none
  | 0, i + 1 => some i
  | _ + 1, 0 => some 0
  | d + 1, i + 1 => (cutIndex d i).map Nat.succ

def replace (depth : Nat) (arg : Term) (i : Nat) : Term :=
  match cutIndex depth i with | none => arg | some j => .var j

/-- The argument is expressed at the insertion depth. Traversing a binder lifts it. -/
def subst (depth : Nat) (t arg : Term) : Term := t.bind (replace depth arg)
def substTop (body arg : Term) : Term := body.subst 0 arg

theorem rename_congr (t : Term) {r s : Nat → Nat} (h : ∀ i, r i = s i) :
    t.rename r = t.rename s := by
  induction t generalizing r s with
  | sort | const => rfl
  | var i => exact congrArg Term.var (h i)
  | pi role de le a b ha hb | lam role de le a b ha hb =>
    have hu : ∀ i, upRen r i = upRen s i := by
      intro i; cases i with | zero => rfl | succ i => exact congrArg Nat.succ (h i)
    simp only [rename]; rw [ha h, hb hu]
  | app f a hf ha => simp only [rename]; rw [hf h, ha h]
  | letIn a v b ha hv hb =>
    have hu : ∀ i, upRen r i = upRen s i := by
      intro i; cases i with | zero => rfl | succ i => exact congrArg Nat.succ (h i)
    simp only [rename]; rw [ha h, hv h, hb hu]

theorem rename_id (t : Term) {r : Nat → Nat} (h : ∀ i, r i = i) : t.rename r = t := by
  induction t generalizing r with
  | sort | const => rfl
  | var i => exact congrArg Term.var (h i)
  | pi role de le a b ha hb | lam role de le a b ha hb =>
    have hu : ∀ i, upRen r i = i := by
      intro i; cases i with | zero => rfl | succ i => exact congrArg Nat.succ (h i)
    simp only [rename]; rw [ha h, hb hu]
  | app f a hf ha => simp only [rename]; rw [hf h, ha h]
  | letIn a v b ha hv hb =>
    have hu : ∀ i, upRen r i = i := by
      intro i; cases i with | zero => rfl | succ i => exact congrArg Nat.succ (h i)
    simp only [rename]; rw [ha h, hv h, hb hu]

theorem rename_rename (t : Term) {r s q : Nat → Nat} (h : ∀ i, s (r i) = q i) :
    (t.rename r).rename s = t.rename q := by
  induction t generalizing r s q with
  | sort | const => rfl
  | var i => exact congrArg Term.var (h i)
  | pi role de le a b ha hb | lam role de le a b ha hb =>
    have hu : ∀ i, upRen s (upRen r i) = upRen q i := by
      intro i; cases i with | zero => rfl | succ i => exact congrArg Nat.succ (h i)
    simp only [rename]; rw [ha h, hb hu]
  | app f a hf ha => simp only [rename]; rw [hf h, ha h]
  | letIn a v b ha hv hb =>
    have hu : ∀ i, upRen s (upRen r i) = upRen q i := by
      intro i; cases i with | zero => rfl | succ i => exact congrArg Nat.succ (h i)
    simp only [rename]; rw [ha h, hv h, hb hu]

theorem bind_congr (t : Term) {s q : Nat → Term} (h : ∀ i, s i = q i) :
    t.bind s = t.bind q := by
  induction t generalizing s q with
  | sort | const => rfl
  | var i => exact h i
  | pi role de le a b ha hb | lam role de le a b ha hb =>
    have hu : ∀ i, upSub s i = upSub q i := by
      intro i; cases i with | zero => rfl | succ i => exact congrArg (rename Nat.succ) (h i)
    simp only [bind]; rw [ha h, hb hu]
  | app f a hf ha => simp only [bind]; rw [hf h, ha h]
  | letIn a v b ha hv hb =>
    have hu : ∀ i, upSub s i = upSub q i := by
      intro i; cases i with | zero => rfl | succ i => exact congrArg (rename Nat.succ) (h i)
    simp only [bind]; rw [ha h, hv h, hb hu]

theorem bind_var (t : Term) {s : Nat → Term} (h : ∀ i, s i = .var i) :
    t.bind s = t := by
  induction t generalizing s with
  | sort | const => rfl
  | var i => exact h i
  | pi role de le a b ha hb | lam role de le a b ha hb =>
    have hu : ∀ i, upSub s i = .var i := by
      intro i; cases i with | zero => rfl | succ i => change (s i).rename Nat.succ = _; rw [h i]; rfl
    simp only [bind]; rw [ha h, hb hu]
  | app f a hf ha => simp only [bind]; rw [hf h, ha h]
  | letIn a v b ha hv hb =>
    have hu : ∀ i, upSub s i = .var i := by
      intro i; cases i with | zero => rfl | succ i => change (s i).rename Nat.succ = _; rw [h i]; rfl
    simp only [bind]; rw [ha h, hv h, hb hu]

theorem rename_bind (t : Term) {r : Nat → Nat} {s q : Nat → Term}
    (h : ∀ i, s (r i) = q i) : (t.rename r).bind s = t.bind q := by
  induction t generalizing r s q with
  | sort | const => rfl
  | var i => exact h i
  | pi role de le a b ha hb | lam role de le a b ha hb =>
    have hu : ∀ i, upSub s (upRen r i) = upSub q i := by
      intro i; cases i with | zero => rfl | succ i => exact congrArg (rename Nat.succ) (h i)
    simp only [rename, bind]; rw [ha h, hb hu]
  | app f a hf ha => simp only [rename, bind]; rw [hf h, ha h]
  | letIn a v b ha hv hb =>
    have hu : ∀ i, upSub s (upRen r i) = upSub q i := by
      intro i; cases i with | zero => rfl | succ i => exact congrArg (rename Nat.succ) (h i)
    simp only [rename, bind]; rw [ha h, hv h, hb hu]

theorem bind_rename (t : Term) {s q : Nat → Term} {r : Nat → Nat}
    (h : ∀ i, (s i).rename r = q i) : (t.bind s).rename r = t.bind q := by
  induction t generalizing s q r with
  | sort | const => rfl
  | var i => exact h i
  | pi role de le a b ha hb | lam role de le a b ha hb =>
    have hu : ∀ i, (upSub s i).rename (upRen r) = upSub q i := by
      intro i; cases i with
      | zero => rfl
      | succ i =>
        exact (rename_rename (s i) (fun _ => rfl)).trans
          ((rename_rename (s i) (r := r) (s := Nat.succ) (fun _ => rfl)).symm.trans (congrArg (rename Nat.succ) (h i)))
    simp only [bind, rename]; rw [ha h, hb hu]
  | app f a hf ha => simp only [bind, rename]; rw [hf h, ha h]
  | letIn a v b ha hv hb =>
    have hu : ∀ i, (upSub s i).rename (upRen r) = upSub q i := by
      intro i; cases i with
      | zero => rfl
      | succ i =>
        exact (rename_rename (s i) (fun _ => rfl)).trans
          ((rename_rename (s i) (r := r) (s := Nat.succ) (fun _ => rfl)).symm.trans (congrArg (rename Nat.succ) (h i)))
    simp only [bind, rename]; rw [ha h, hv h, hb hu]

theorem bind_bind (t : Term) {s q w : Nat → Term}
    (h : ∀ i, (s i).bind q = w i) : (t.bind s).bind q = t.bind w := by
  induction t generalizing s q w with
  | sort | const => rfl
  | var i => exact h i
  | pi role de le a b ha hb | lam role de le a b ha hb =>
    have hu : ∀ i, (upSub s i).bind (upSub q) = upSub w i := by
      intro i; cases i with
      | zero => rfl
      | succ i =>
        exact (rename_bind (s i) (fun _ => rfl)).trans
          ((bind_rename (s i) (fun _ => rfl)).symm.trans (congrArg (rename Nat.succ) (h i)))
    simp only [bind]; rw [ha h, hb hu]
  | app f a hf ha => simp only [bind]; rw [hf h, ha h]
  | letIn a v b ha hv hb =>
    have hu : ∀ i, (upSub s i).bind (upSub q) = upSub w i := by
      intro i; cases i with
      | zero => rfl
      | succ i =>
        exact (rename_bind (s i) (fun _ => rfl)).trans
          ((bind_rename (s i) (fun _ => rfl)).symm.trans (congrArg (rename Nat.succ) (h i)))
    simp only [bind]; rw [ha h, hv h, hb hu]

theorem shiftIndex_zero (c i : Nat) : shiftIndex 0 c i = i := by
  induction c generalizing i with
  | zero => rfl
  | succ c ih => cases i with | zero => rfl | succ i => exact congrArg Nat.succ (ih i)

theorem shift_zero (t : Term) (c : Nat) : t.shift 0 c = t :=
  rename_id t (shiftIndex_zero c)

theorem shiftIndex_add (a b c i : Nat) :
    shiftIndex b c (shiftIndex a c i) = shiftIndex (a + b) c i := by
  induction c generalizing i with
  | zero => exact Nat.add_assoc i a b
  | succ c ih => cases i with | zero => rfl | succ i => exact congrArg Nat.succ (ih i)

theorem shift_add (t : Term) (a b c : Nat) :
    (t.shift a c).shift b c = t.shift (a + b) c :=
  rename_rename t (shiftIndex_add a b c)

theorem shiftIndex_comm (a b c d i : Nat) (h : c ≤ d) :
    shiftIndex b (d + a) (shiftIndex a c i) =
      shiftIndex a c (shiftIndex b d i) := by
  induction c generalizing d i with
  | zero =>
    induction d generalizing i with
    | zero =>
      have aux (a i : Nat) : shiftIndex b a (i + a) = i + b + a := by
        induction a with
        | zero => rfl
        | succ a ih => exact congrArg Nat.succ ih
      simpa only [shiftIndex, Nat.zero_add] using aux a i
    | succ d ih =>
      cases i with
      | zero =>
        have aux (a d : Nat) : shiftIndex b (d + 1 + a) a = a := by
          induction a with
          | zero => rfl
          | succ a ih => exact congrArg Nat.succ ih
        simpa only [shiftIndex, Nat.zero_add] using aux a d
      | succ i =>
        change shiftIndex b (d + 1 + a) (Nat.succ i + a) = (shiftIndex b d i + 1) + a
        rw [show Nat.succ i + a = Nat.succ (i + a) from Nat.succ_add i a,
          show (d + 1) + a = Nat.succ (d + a) from Nat.succ_add d a]
        exact (congrArg Nat.succ (ih i (Nat.zero_le d))).trans (Nat.succ_add _ a).symm
  | succ c ih =>
    cases d with
    | zero => exact False.elim (Nat.not_succ_le_zero c h)
    | succ d =>
      cases i with
      | zero => rw [Nat.succ_add]; rfl
      | succ i =>
        rw [Nat.succ_add]
        exact congrArg Nat.succ (ih d i (Nat.le_of_succ_le_succ h))

theorem shift_comm (t : Term) (a b c d : Nat) (h : c ≤ d) :
    (t.shift a c).shift b (d + a) = (t.shift b d).shift a c :=
  (rename_rename t (shiftIndex_comm a b c d · h)).trans
    (rename_rename t (fun _ => rfl)).symm

theorem cutIndex_shift (c i : Nat) : cutIndex c (shiftIndex 1 c i) = some i := by
  induction c generalizing i with
  | zero => rfl
  | succ c ih =>
    cases i with
    | zero => rfl
    | succ i => change (cutIndex c (shiftIndex 1 c i)).map Nat.succ = _; rw [ih i]; rfl

theorem subst_shift_cancel (t arg : Term) (c : Nat) :
    (t.shift 1 c).subst c arg = t := by
  have h : ∀ i, replace c arg (shiftIndex 1 c i) = .var i := by
    intro i; unfold replace; rw [cutIndex_shift]
  exact (rename_bind t h).trans (bind_var t (fun _ => rfl))

theorem cutIndex_shift_above (a c d i : Nat) (h : c ≤ d) :
    cutIndex c (shiftIndex a (d + 1) i) = (cutIndex c i).map (shiftIndex a d) := by
  induction c generalizing d i with
  | zero => cases i <;> rfl
  | succ c ih =>
    cases d with
    | zero => exact False.elim (Nat.not_succ_le_zero c h)
    | succ d =>
      cases i with
      | zero => rfl
      | succ i =>
        change (cutIndex c (shiftIndex a (d + 1) i)).map Nat.succ =
          ((cutIndex c i).map Nat.succ).map (shiftIndex a (d + 1))
        rw [ih d i (Nat.le_of_succ_le_succ h)]
        cases cutIndex c i <;> rfl

theorem cutIndex_add (a c i : Nat) :
    cutIndex (c + a) (i + a) = (cutIndex c i).map (fun j => j + a) := by
  induction a with
  | zero => cases cutIndex c i <;> rfl
  | succ a ih =>
    change (cutIndex (c + a) (i + a)).map Nat.succ = _
    rw [ih]
    cases cutIndex c i <;> rfl

theorem cutIndex_shift_below (a c d i : Nat) (h : d ≤ c) :
    cutIndex (c + a) (shiftIndex a d i) = (cutIndex c i).map (shiftIndex a d) := by
  induction d generalizing c i with
  | zero => exact cutIndex_add a c i
  | succ d ih =>
    cases c with
    | zero => exact False.elim (Nat.not_succ_le_zero d h)
    | succ c =>
      rw [Nat.succ_add]
      cases i with
      | zero => rfl
      | succ i =>
        change (cutIndex (c + a) (shiftIndex a d i)).map Nat.succ =
          ((cutIndex c i).map Nat.succ).map (shiftIndex a (d + 1))
        rw [ih c i (Nat.le_of_succ_le_succ h)]
        cases cutIndex c i <;> rfl

theorem replace_rename {c c' i j : Nat} {r : Nat → Nat} (arg : Term)
    (h : cutIndex c' j = (cutIndex c i).map r) :
    (replace c arg i).rename r = replace c' (arg.rename r) j := by
  unfold replace
  rw [h]
  cases cutIndex c i <;> rfl

/-- The shift cutoff is at or above the deleted variable (in the resulting context). -/
theorem shift_subst_above (t arg : Term) (a c d : Nat) (h : c ≤ d) :
    (t.subst c arg).shift a d = (t.shift a (d + 1)).subst c (arg.shift a d) := by
  exact (bind_rename t (fun _ => rfl)).trans
    ((bind_congr t (fun i => replace_rename arg (cutIndex_shift_above a c d i h))).trans
      (rename_bind t (fun _ => rfl)).symm)

/-- Inserting below the deleted variable also moves the substitution depth. -/
theorem shift_subst_below (t arg : Term) (a c d : Nat) (h : d ≤ c) :
    (t.subst c arg).shift a d = (t.shift a d).subst (c + a) (arg.shift a d) := by
  exact (bind_rename t (fun _ => rfl)).trans
    ((bind_congr t (fun i => replace_rename arg (cutIndex_shift_below a c d i h))).trans
      (rename_bind t (fun _ => rfl)).symm)

theorem cutIndex_self (c : Nat) : cutIndex c c = none := by
  induction c with
  | zero => rfl
  | succ c ih => change (cutIndex c c).map Nat.succ = none; rw [ih]; rfl

theorem cutIndex_none {c i : Nat} (h : cutIndex c i = none) : i = c := by
  induction c generalizing i with
  | zero => cases i with | zero => rfl | succ i => cases h
  | succ c ih =>
    cases i with
    | zero => cases h
    | succ i =>
      cases hc : cutIndex c i with
      | none => exact congrArg Nat.succ (ih hc)
      | some j => rw [cutIndex, hc] at h; cases h

theorem cutIndex_before (c d : Nat) (h : c ≤ d) : cutIndex (d + 1) c = some c := by
  induction c generalizing d with
  | zero => rfl
  | succ c ih =>
    cases d with
    | zero => exact False.elim (Nat.not_succ_le_zero c h)
    | succ d =>
      change (cutIndex (d + 1) c).map Nat.succ = _
      rw [ih d (Nat.le_of_succ_le_succ h)]; rfl

theorem cutIndex_after (c d : Nat) (h : c ≤ d) : cutIndex c (d + 1) = some d := by
  induction c generalizing d with
  | zero => rfl
  | succ c ih =>
    cases d with
    | zero => exact False.elim (Nat.not_succ_le_zero c h)
    | succ d =>
      change (cutIndex c (d + 1)).map Nat.succ = _
      rw [ih d (Nat.le_of_succ_le_succ h)]; rfl

theorem cutIndex_inverse {c i j : Nat} (h : cutIndex c i = some j) :
    i = shiftIndex 1 c j := by
  induction c generalizing i j with
  | zero =>
    cases i with
    | zero => cases h
    | succ i => cases Option.some.inj h; rfl
  | succ c ih =>
    cases i with
    | zero => cases Option.some.inj h; rfl
    | succ i =>
      cases hc : cutIndex c i with
      | none => rw [cutIndex, hc] at h; cases h
      | some k =>
        rw [cutIndex, hc] at h
        cases Option.some.inj h
        exact congrArg Nat.succ (ih hc)

theorem shiftIndex_of_le (a c i : Nat) (h : c ≤ i) : shiftIndex a c i = i + a := by
  induction c generalizing i with
  | zero => rfl
  | succ c ih =>
    cases i with
    | zero => exact False.elim (Nat.not_succ_le_zero c h)
    | succ i =>
      exact (congrArg Nat.succ (ih i (Nat.le_of_succ_le_succ h))).trans (Nat.succ_add i a).symm

theorem cutIndex_map_bind (x : Option Nat) (c : Nat) :
    (x.map Nat.succ).bind (cutIndex (c + 1)) = (x.bind (cutIndex c)).map Nat.succ := by
  cases x <;> rfl

theorem cutIndex_cutIndex (c d i : Nat) (h : c ≤ d) :
    (cutIndex (d + 1) i).bind (cutIndex c) =
      (cutIndex c i).bind (cutIndex d) := by
  induction c generalizing d i with
  | zero =>
    cases i with
    | zero => rfl
    | succ i =>
      change ((cutIndex d i).map Nat.succ).bind (cutIndex 0) = cutIndex d i
      cases cutIndex d i <;> rfl
  | succ c ih =>
    cases d with
    | zero => exact False.elim (Nat.not_succ_le_zero c h)
    | succ d =>
      cases i with
      | zero => rfl
      | succ i =>
        change ((cutIndex (d + 1) i).map Nat.succ).bind (cutIndex (c + 1)) =
          ((cutIndex c i).map Nat.succ).bind (cutIndex (d + 1))
        rw [cutIndex_map_bind, cutIndex_map_bind, ih d i (Nat.le_of_succ_le_succ h)]

/-- Ordered interchange, including the dependence of the first argument on the second. -/
theorem subst_subst (t a b : Term) (c d : Nat) (h : c ≤ d) :
    (t.subst (d + 1) (b.shift 1 c)).subst c (a.subst d b) =
      (t.subst c a).subst d b := by
  unfold subst
  apply (bind_bind t (fun _ => rfl)).trans
  apply Eq.trans _ (bind_bind t (fun _ => rfl)).symm
  apply bind_congr
  intro i
  cases hc : cutIndex c i with
  | none =>
    have hi := cutIndex_none hc
    subst i
    unfold replace
    rw [cutIndex_before c d h, cutIndex_self c]
    change replace c (a.subst d b) c = a.subst d b
    unfold replace; rw [cutIndex_self]
  | some j =>
    cases hd : cutIndex d j with
    | none =>
      have hj := cutIndex_none hd
      subst j
      have hi := (cutIndex_inverse hc).trans (shiftIndex_of_le 1 c d h)
      subst i
      unfold replace
      rw [cutIndex_self, cutIndex_after c d h]
      change (b.shift 1 c).subst c (a.subst d b) = replace d b d
      rw [subst_shift_cancel]
      unfold replace; rw [cutIndex_self]
    | some k =>
      have hh := cutIndex_cutIndex c d i h
      rw [hc] at hh
      change (cutIndex (d + 1) i).bind (cutIndex c) = cutIndex d j at hh
      rw [hd] at hh
      cases hf : cutIndex (d + 1) i with
      | none => rw [hf] at hh; cases hh
      | some v =>
        rw [hf] at hh
        change cutIndex c v = some k at hh
        unfold replace
        rw [hf, hc]
        change replace c (a.bind (replace d b)) v = replace d b j
        unfold replace; rw [hh, hd]

theorem substTop_substTop (t a b : Term) :
    (t.subst 1 (b.shift 1 0)).substTop (a.substTop b) =
      (t.substTop a).substTop b :=
  subst_subst t a b 0 0 (Nat.le_refl _)

/-- Binder traversal lifts both the selected index and its replacement. -/
theorem upSub_replace (d i : Nat) (arg : Term) :
    upSub (replace d arg) i = replace (d + 1) (arg.shift 1 0) i := by
  cases i with
  | zero => rfl
  | succ i =>
    unfold upSub replace
    change (match cutIndex d i with | none => arg | some j => var j).rename Nat.succ =
      (match (cutIndex d i).map Nat.succ with | none => arg.shift 1 0 | some j => var j)
    cases cutIndex d i <;> rfl

theorem subst_pi (r : RoleSlot) (de le : TaintEffect) (dom cod arg : Term) (d : Nat) :
    (pi r de le dom cod).subst d arg =
      pi r de le (dom.subst d arg) (cod.subst (d + 1) (arg.shift 1 0)) := by
  change pi r de le _ (cod.bind (upSub (replace d arg))) = _
  rw [bind_congr cod (fun i => upSub_replace d i arg)]
  rfl

theorem subst_lam (r : RoleSlot) (de ce : TaintEffect) (dom body arg : Term) (d : Nat) :
    (lam r de ce dom body).subst d arg =
      lam r de ce (dom.subst d arg) (body.subst (d + 1) (arg.shift 1 0)) := by
  change lam r de ce _ (body.bind (upSub (replace d arg))) = _
  rw [bind_congr body (fun i => upSub_replace d i arg)]
  rfl

theorem subst_letIn (dom val body arg : Term) (d : Nat) :
    (letIn dom val body).subst d arg =
      letIn (dom.subst d arg) (val.subst d arg) (body.subst (d + 1) (arg.shift 1 0)) := by
  change letIn _ _ (body.bind (upSub (replace d arg))) = _
  rw [bind_congr body (fun i => upSub_replace d i arg)]
  rfl

/-- All syntactic annotations, including unused constant arguments and dead lets. -/
def annotations : Term → List TaintEffect
  | .sort _ | .var _ => []
  | .const _ _ es => es
  | .pi _ de le a b | .lam _ de le a b => de :: le :: (a.annotations ++ b.annotations)
  | .app f a => f.annotations ++ a.annotations
  | .letIn a v b => a.annotations ++ v.annotations ++ b.annotations

def mapOption {α β : Type} (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | x :: xs => do
    let y ← f x
    let ys ← mapOption f xs
    pure (y :: ys)

def instCore (lvls : List Level) (effs : List TaintEffect) : Term → Option Term
  | .sort l => if l.inScope lvls.length then some (.sort (l.subst lvls)) else none
  | .var i => some (.var i)
  | .const id ls es => do
    if !(ls.all (Level.inScope lvls.length)) then none else do
      let es' ← mapOption (fun e => e.substEffVars effs) es
      pure (.const id (ls.map (Level.subst lvls)) es')
  | .pi r de le a b => do
    let de' ← de.substEffVars effs
    let le' ← le.substEffVars effs
    let a' ← a.instCore lvls effs
    let b' ← b.instCore lvls effs
    pure (.pi r de' le' a' b')
  | .lam r de ce a b => do
    let de' ← de.substEffVars effs
    let ce' ← ce.substEffVars effs
    let a' ← a.instCore lvls effs
    let b' ← b.instCore lvls effs
    pure (.lam r de' ce' a' b')
  | .app f a => do
    let f' ← f.instCore lvls effs
    let a' ← a.instCore lvls effs
    pure (.app f' a')
  | .letIn a v b => do
    let a' ← a.instCore lvls effs
    let v' ← v.instCore lvls effs
    let b' ← b.instCore lvls effs
    pure (.letIn a' v' b')

def instLevelsAndEffs (lvls : List Level) (effs : List TaintEffect) (t : Term) : Option Term :=
  if t.annotations.all (fun e => e.forbidReadingU && e.validate effs.length) then
    t.instCore lvls effs
  else none

theorem instLevelsAndEffs_forbids_u (t : Term) (lvls : List Level) (effs : List TaintEffect)
    (e : TaintEffect) (hm : e ∈ t.annotations) (hu : e.stratum = .U) :
    t.instLevelsAndEffs lvls effs = none := by
  unfold instLevelsAndEffs
  split
  · rename_i h
    have hn := TaintEffect.forbidReadingU_iff.mp (and_true.mp (all_true.mp h e hm)).1
    exact False.elim (hn hu)
  · rfl

def freeVarsAt (bdepth : Nat) : Term → List Nat
  | .sort _ | .const _ _ _ => []
  | .var i => if i < bdepth then [] else [i - bdepth]
  | .pi _ _ _ a b | .lam _ _ _ a b => a.freeVarsAt bdepth ++ b.freeVarsAt (bdepth + 1)
  | .app f a => f.freeVarsAt bdepth ++ a.freeVarsAt bdepth
  | .letIn a v b => a.freeVarsAt bdepth ++ v.freeVarsAt bdepth ++ b.freeVarsAt (bdepth + 1)

def freeVars (t : Term) : List Nat := t.freeVarsAt 0

def mentionsConst (target : ConstId) : Term → Bool
  | .sort _ | .var _ => false
  | .const id _ _ => target == id
  | .pi _ _ _ a b | .lam _ _ _ a b | .app a b => a.mentionsConst target || b.mentionsConst target
  | .letIn a v b => a.mentionsConst target || v.mentionsConst target || b.mentionsConst target

def unfoldApps : Term → Term × List Term
  | .app f a => let (h, args) := f.unfoldApps; (h, args ++ [a])
  | .sort l => (.sort l, [])
  | .var i => (.var i, [])
  | .const id ls es => (.const id ls es, [])
  | .pi r de le a b => (.pi r de le a b, [])
  | .lam r de ce a b => (.lam r de ce a b, [])
  | .letIn a v b => (.letIn a v b, [])

def mkApps (head : Term) : List Term → Term
  | [] => head
  | a :: args => mkApps (.app head a) args

theorem unfoldApps_mkApps (head : Term) (args : List Term) :
    (head.mkApps args).unfoldApps = (head.unfoldApps.1, head.unfoldApps.2 ++ args) := by
  induction args generalizing head with
  | nil => exact congrArg (fun xs => (head.unfoldApps.1, xs)) (list_append_nil _).symm
  | cons a args ih =>
    change ((head.app a).mkApps args).unfoldApps = _
    rw [ih]
    change (head.unfoldApps.1, (head.unfoldApps.2 ++ [a]) ++ args) = _
    rw [list_append_assoc]
    rfl

end Term

inductive Totality where
  | total | partial_

structure LocalEntry where
  ty : Term
  eff : TaintEffect
  val : Option Term

abbrev Ctx := List LocalEntry

def Ctx.lookup : Ctx → Nat → Option LocalEntry
  | [], _ => none
  | e :: _, 0 => some e
  | _ :: ctx, i + 1 => Ctx.lookup ctx i

scoped instance localListIndex : GetElem? Ctx Nat LocalEntry (fun ctx i => i < ctx.length) where
  getElem? := Ctx.lookup

structure BinderInfo where
  role : RoleSlot
  domEff : TaintEffect
  latentEff : TaintEffect
  dom : Term

structure RecFieldInfo where
  fieldIdx : Nat
  binders : List BinderInfo
  targetIndices : List Term

set_option genCtorIdx false in
structure CtorInfo where
  indId : ConstId
  ctorIdx : Nat
  numParams : Nat
  fields : List BinderInfo
  recFields : List RecFieldInfo
  retIndices : List Term

structure InductiveInfo where
  numParams : Nat
  numIndices : Nat
  resultLevel : Level
  allowsLargeElim : Bool
  ctorIds : List ConstId
  recId : ConstId

structure RecInfo where
  indId : ConstId
  numParams : Nat
  numIndices : Nat
  numMinors : Nat
  allowsLargeElim : Bool
  ctorIds : List ConstId

inductive DeclKind where
  | def_ (val : Term) (transparent : Bool)
  | thm (proof : Term)
  | inductive (info : InductiveInfo)
  | ctor (info : CtorInfo)
  | recursor (info : RecInfo)

structure Decl where
  id : ConstId
  levelParams : Nat
  effParams : Nat
  declaredEff : TaintEffect
  ty : Term
  kind : DeclKind

structure Env where
  decls : List Decl
  metadata : MetadataTable

def Env.lookupList (id : ConstId) : List Decl → Option Decl
  | [] => none
  | d :: ds => if id == d.id then some d else lookupList id ds

def Env.lookup (env : Env) (id : ConstId) : Option Decl := lookupList id env.decls
def Env.hasId (env : Env) (id : ConstId) : Bool := (env.lookup id).isSome
def Env.addDecl (env : Env) (d : Decl) : Env := { env with decls := d :: env.decls }

/-- Input syntax is deliberately wider than the logical environment. -/
inductive DeclInput where
  | def_ (decl : Decl) (val : Term) (transparent : Bool) (totality : Totality)
  | thm (decl : Decl) (proof : Term) (totality : Totality)
  | inductive (decl : Decl) (info : InductiveInfo) (ctors : List Decl) (recursor : Decl)
      (mutualCount : Nat)
  | offer (info : OfferMeta)
  | reading (info : ReadingMeta)

end DaoliUCIC
