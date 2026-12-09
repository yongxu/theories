import Becoming.Kernel.DissipativeOpen
import WenCoreExport.DeriveDissipativeExport

set_option autoImplicit false

namespace WenCoreEquiv.DeriveDissipative

open DaoliKernelExport

universe u v w z q v₁ w₁ z₁ v₂ w₂ z₂

/-!
Pure `Init`-only (axiom-free, hole-free, zero `propext`/`funext`/`simp`) equivalence bridge
between `Becoming.Kernel.DissipativeOpen` and `WenCoreExport/DeriveDissipativeExport.lean`
(`导/耗散导.wen`, 23 theorems covering scales, Eckmann-Hilton interchange, pools,
neutrality, coupled pairs, cyclic invariance, and finite-stretch balance).
-/

-- ============================================================================
-- 1. Core Data, Scale, Process & Trace Bridges
-- ============================================================================

def dnOfNat : Nat → DNat
  | 0 => DNat.zero
  | n + 1 => DNat.succ (dnOfNat n)

def natOfDn : DNat → Nat
  | DNat.zero => 0
  | DNat.succ n => natOfDn n + 1

theorem nat_roundtrip (n : Nat) : natOfDn (dnOfNat n) = n := by
  induction n with
  | zero => rfl
  | succ _ ih => exact congrArg Nat.succ ih

theorem dnat_roundtrip (n : DNat) : dnOfNat (natOfDn n) = n := by
  induction n with
  | zero => rfl
  | succ _ ih => exact congrArg DNat.succ ih

theorem natOfDn_inj {a b : DNat} (h : natOfDn a = natOfDn b) : a = b :=
  (dnat_roundtrip a).symm.trans ((congrArg dnOfNat h).trans (dnat_roundtrip b))

theorem dadd_eq_add (a b : DNat) : natOfDn (dadd a b) = natOfDn a + natOfDn b := by
  induction a with
  | zero => exact (Nat.zero_add (natOfDn b)).symm
  | succ a ih =>
    change natOfDn (dadd a b) + 1 = (natOfDn a + 1) + natOfDn b
    rw [ih, Nat.succ_add]

theorem dn_add_eq (a b : Nat) : dnOfNat (a + b) = dadd (dnOfNat a) (dnOfNat b) :=
  natOfDn_inj ((nat_roundtrip _).trans ((congr (congrArg (· + ·) (nat_roundtrip a).symm) (nat_roundtrip b).symm).trans (dadd_eq_add _ _).symm))

theorem natLe_of_dnatLe {a b : DNat} (h : Le a b) : natOfDn a ≤ natOfDn b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ _ ih => exact Nat.le_succ_of_le ih

theorem dnatLe_of_natLe {a b : Nat} (h : a ≤ b) : Le (dnOfNat a) (dnOfNat b) := by
  induction h with
  | refl => exact Le.refl
  | step _ ih => exact Le.step _ ih

theorem dle_iff_le_dn (a b : DNat) : Le a b ↔ natOfDn a ≤ natOfDn b :=
  ⟨natLe_of_dnatLe, fun h => by
    have h1 := dnatLe_of_natLe h
    rw [dnat_roundtrip, dnat_roundtrip] at h1
    exact h1⟩

theorem dle_iff_le (a b : Nat) : Le (dnOfNat a) (dnOfNat b) ↔ a ≤ b :=
  ⟨fun h => by
    have h1 := natLe_of_dnatLe h
    rw [nat_roundtrip, nat_roundtrip] at h1
    exact h1, dnatLe_of_natLe⟩

theorem deq_iff_eq {α : Sort _} (a b : α) : DEq α a b ↔ a = b :=
  ⟨fun h => by cases h; rfl, fun h => by cases h; exact DEq.refl⟩

theorem dand_iff_and (P Q : Prop) : DAnd P Q ↔ P ∧ Q :=
  ⟨fun h => by cases h with | conj hp hq => exact ⟨hp, hq⟩,
   fun ⟨hp, hq⟩ => DAnd.conj hp hq⟩

theorem dexists_iff_exists {α : Sort _} (P : α → Prop) :
    DaoliKernelExport.Exists α P ↔ _root_.Exists P :=
  ⟨fun h => by cases h with | mk x hx => exact ⟨x, hx⟩,
   fun ⟨x, hx⟩ => DaoliKernelExport.Exists.mk x hx⟩

noncomputable def prodToLean {A : Type u} {B : Type v} (p : DaoliKernelExport.Prod.{u, v} A B) : A × B :=
  (DaoliKernelExport.Prod.fst.{u, v} A B p, DaoliKernelExport.Prod.snd.{u, v} A B p)

noncomputable def leanToProd {A : Type u} {B : Type v} (p : A × B) : DaoliKernelExport.Prod.{u, v} A B :=
  DaoliKernelExport.Prod.mk p.1 p.2

noncomputable def listToLean {A : Type u} : DaoliKernelExport.List.{u} A → _root_.List A
  | DaoliKernelExport.List.nil => []
  | DaoliKernelExport.List.cons hd tl => hd :: listToLean tl

noncomputable def leanToList {A : Type u} : _root_.List A → DaoliKernelExport.List.{u} A
  | [] => DaoliKernelExport.List.nil
  | hd :: tl => DaoliKernelExport.List.cons hd (leanToList tl)

noncomputable def listMapToLean {A : Type u} {B : Type v} (f : A → B) :
    DaoliKernelExport.List.{u} A → _root_.List B
  | DaoliKernelExport.List.nil => []
  | DaoliKernelExport.List.cons hd tl => f hd :: listMapToLean f tl

noncomputable def listMapOfLean {A : Type u} {B : Type v} (f : A → B) :
    _root_.List A → DaoliKernelExport.List.{v} B
  | [] => DaoliKernelExport.List.nil
  | hd :: tl => DaoliKernelExport.List.cons (f hd) (listMapOfLean f tl)

theorem mem_leanToList_iff {A : Type u} (x : A) :
    ∀ xs : _root_.List A, Mem.{u} A x (leanToList xs) ↔ x ∈ xs
  | [] => Iff.intro (fun h => by cases h) (fun h => by cases h)
  | hd :: tl =>
    ⟨fun h => match h with
      | Mem.head _ => .head _
      | Mem.tail _ _ h' => .tail _ ((mem_leanToList_iff x tl).mp h'),
     fun h => match h with
      | .head _ => Mem.head _
      | .tail _ h' => Mem.tail _ _ ((mem_leanToList_iff x tl).mpr h')⟩

theorem mem_listToLean_iff {A : Type u} (x : A) :
    ∀ xs : DaoliKernelExport.List.{u} A, Mem.{u} A x xs ↔ x ∈ listToLean xs
  | DaoliKernelExport.List.nil => Iff.intro (fun h => by cases h) (fun h => by cases h)
  | DaoliKernelExport.List.cons hd tl =>
    ⟨fun h => match h with
      | Mem.head _ => .head _
      | Mem.tail _ _ h' => .tail _ ((mem_listToLean_iff x tl).mp h'),
     fun h => match h with
      | .head _ => Mem.head _
      | .tail _ h' => Mem.tail _ _ ((mem_listToLean_iff x tl).mpr h')⟩

def mkScale {V : Type u} (z0 : V) (ad : V → V → V) (le0 : V → V → Prop)
    (hr : ∀ a, le0 a a) (ht : ∀ a b c, le0 a b → le0 b c → le0 a c)
    (hza : ∀ a, DEq.{u + 1} V (ad z0 a) a) (haz : ∀ a, DEq.{u + 1} V (ad a z0) a)
    (ha : ∀ a b c d, le0 a b → le0 c d → le0 (ad a c) (ad b d)) :
    Becoming.Kernel.DissipativeOpen.OrderedScale V where
  zero := z0
  add := ad
  le := le0
  le_refl := hr
  le_trans := fun h1 h2 => ht _ _ _ h1 h2
  zero_add := fun a => (deq_iff_eq _ _).mp (hza a)
  add_zero := fun a => (deq_iff_eq _ _).mp (haz a)
  add_le_add := fun h1 h2 => ha _ _ _ _ h1 h2

def mkDiss {V : Type u} (M : Becoming.Kernel.DissipativeOpen.OrderedScale V)
    {X : Type v} {U : Type w} {Y : Type z}
    (st : X → U → X → Prop) (ot : X → U → Y) (sg : X → V) (ir orr : U → Y → V)
    (hd : IsDissipative.{u, v, w, z} V M.add M.le X U Y st ot sg ir orr) :
    Becoming.Kernel.DissipativeOpen.DiscreteDissipative V M X U Y where
  step := st
  out := ot
  storage := sg
  inRate := ir
  outRate := orr
  dissipative := hd

def mkNatDiss {X : Type v} {U : Type w} {Y : Type z}
    (st : X → U → X → Prop) (ot : X → U → Y) (sg : X → DNat) (ir orr : U → Y → DNat)
    (hd : IsDissipative.{0, v, w, z} DNat dadd Le X U Y st ot sg ir orr) :
    Becoming.Kernel.DissipativeOpen.DiscreteDissipative Nat Becoming.Kernel.DissipativeOpen.natOrderedScale X U Y where
  step := st
  out := ot
  storage := fun x => natOfDn (sg x)
  inRate := fun u y => natOfDn (ir u y)
  outRate := fun u y => natOfDn (orr u y)
  dissipative := fun x u x' hs => by
    have h0 := natLe_of_dnatLe (hd x u x' hs)
    rw [dadd_eq_add, dadd_eq_add] at h0
    exact h0

def natDissToWen {X : Type v} {U : Type w} {Y : Type z}
    (D : Becoming.Kernel.DissipativeOpen.DiscreteDissipative Nat Becoming.Kernel.DissipativeOpen.natOrderedScale X U Y) :
    IsDissipative.{0, v, w, z} DNat dadd Le X U Y D.step D.out
      (fun x => dnOfNat (D.storage x)) (fun u y => dnOfNat (D.inRate u y)) (fun u y => dnOfNat (D.outRate u y)) :=
  fun x u x' hs => (dle_iff_le_dn _ _).mpr (by rw [dadd_eq_add, dadd_eq_add, nat_roundtrip, nat_roundtrip, nat_roundtrip, nat_roundtrip]; exact D.dissipative x u x' hs)

theorem trace_dd_toLean {V : Type u} {M : Becoming.Kernel.DissipativeOpen.OrderedScale V}
    {X : Type v} {U : Type w} {Y : Type z}
    (D : Becoming.Kernel.DissipativeOpen.DiscreteDissipative V M X U Y)
    (Allowed : X → U → Prop) {s t : X} {as : DaoliKernelExport.List.{w} U}
    (h : Trace.{v, w} X U (dd_proc.{v, w} X U D.step Allowed) s as t) :
    Generative.Trace (D.toProcess Allowed) s (listToLean as) t := by
  induction h with
  | nil s0 => exact .nil s0
  | cons _ _ _ _ _ hSt _ ih => exact .cons ((dand_iff_and _ _).mp hSt) ih

theorem trace_dd_ofLean {V : Type u} {M : Becoming.Kernel.DissipativeOpen.OrderedScale V}
    {X : Type v} {U : Type w} {Y : Type z}
    (D : Becoming.Kernel.DissipativeOpen.DiscreteDissipative V M X U Y)
    (Allowed : X → U → Prop) {s t : X} {as : _root_.List U}
    (h : Generative.Trace (D.toProcess Allowed) s as t) :
    Trace.{v, w} X U (dd_proc.{v, w} X U D.step Allowed) s (leanToList as) t := by
  induction h with
  | nil s0 => exact Trace.nil s0
  | cons hSt _ ih => exact Trace.cons _ _ _ _ _ ((dand_iff_and _ _).mpr hSt) ih

theorem scaleSum_leanToList {V : Type u} (M : Becoming.Kernel.DissipativeOpen.OrderedScale V)
    {ι : Type q} (f : ι → V) : ∀ (xs : _root_.List ι),
    scaleSum.{u, q} V M.zero M.add ι (leanToList xs) f = M.sum xs f
  | [] => rfl
  | j :: tl => congrArg (M.add (f j)) (scaleSum_leanToList M f tl)

theorem scaleSum_listToLean {V : Type u} (z0 : V) (ad : V → V → V)
    (M : Becoming.Kernel.DissipativeOpen.OrderedScale V) (hz : M.zero = z0) (ha : M.add = ad)
    {ι : Type q} (f : ι → V) : ∀ (xs : DaoliKernelExport.List.{q} ι),
    scaleSum.{u, q} V z0 ad ι xs f = M.sum (listToLean xs) f
  | DaoliKernelExport.List.nil => hz.symm
  | DaoliKernelExport.List.cons j tl => by
    change ad (f j) (scaleSum.{u, q} V z0 ad ι tl f) = M.add (f j) (M.sum (listToLean tl) f)
    rw [ha]
    exact congrArg (ad (f j)) (scaleSum_listToLean z0 ad M hz ha f tl)

theorem scaleSum_steps_dn {V : Type u} (z0 : V) (ad : V → V → V) (f : Nat → V)
    (M : Becoming.Kernel.DissipativeOpen.OrderedScale V) (hz : M.zero = z0) (ha : M.add = ad) :
    ∀ (n S : Nat),
      scaleSum.{u, 0} V z0 ad DNat (p2_steps (dnOfNat S) (dnOfNat n)) (fun k => f (natOfDn k)) =
        M.sum (Becoming.steps S n) f
  | 0, _ => hz.symm
  | n + 1, S => by
    change ad (f (natOfDn (dnOfNat S)))
        (scaleSum.{u, 0} V z0 ad DNat (p2_steps (dnOfNat (S + 1)) (dnOfNat n)) (fun k => f (natOfDn k))) =
      M.add (f S) (M.sum (Becoming.steps (S + 1) n) f)
    rw [nat_roundtrip, ha]
    exact congrArg (ad (f S)) (scaleSum_steps_dn z0 ad f M hz ha n (S + 1))

theorem scaleSum_steps_nat {V : Type u} (M : Becoming.Kernel.DissipativeOpen.OrderedScale V)
    (f : DNat → V) : ∀ (n S : Nat),
    scaleSum.{u, 0} V M.zero M.add DNat (p2_steps (dnOfNat S) (dnOfNat n)) f =
      M.sum (Becoming.steps S n) (fun k => f (dnOfNat k))
  | 0, _ => rfl
  | n + 1, S => congrArg (M.add (f (dnOfNat S))) (scaleSum_steps_nat M f n (S + 1))

theorem total_steps_dn_eq (f : Nat → Nat) : ∀ (n S : Nat),
    natOfDn (scaleSum.{0, 0} DNat DNat.zero dadd DNat (p2_steps (dnOfNat S) (dnOfNat n)) (fun k => dnOfNat (f (natOfDn k)))) =
      Becoming.total (Becoming.steps S n) f
  | 0, _ => rfl
  | n + 1, S => by
    change natOfDn (dadd (dnOfNat (f (natOfDn (dnOfNat S)))) _) = f S + Becoming.total (Becoming.steps (S + 1) n) f
    rw [dadd_eq_add, nat_roundtrip, nat_roundtrip]
    exact congrArg (f S + ·) (total_steps_dn_eq f n (S + 1))

theorem total_steps_nat_eq (f : DNat → DNat) : ∀ (n S : Nat),
    natOfDn (scaleSum.{0, 0} DNat DNat.zero dadd DNat (p2_steps (dnOfNat S) (dnOfNat n)) f) =
      Becoming.total (Becoming.steps S n) (fun k => natOfDn (f (dnOfNat k)))
  | 0, _ => rfl
  | n + 1, S => by
    change natOfDn (dadd (f (dnOfNat S)) _) = natOfDn (f (dnOfNat S)) + _
    rw [dadd_eq_add]
    exact congrArg (natOfDn (f (dnOfNat S)) + ·) (total_steps_nat_eq f n (S + 1))

-- ============================================================================
-- 2. Section 1: NatOrderedScale & OrderedScale Interchange Algebra (8 theorems)
-- ============================================================================

-- (1) natOrderedScale_rightCancellative
def natOrderedScale_rightCancellative_wen_stmt : Prop :=
  ∀ a b c : DNat, Le (dadd a c) (dadd b c) → Le a b

def natOrderedScale_rightCancellative_becoming_stmt : Prop :=
  Becoming.Kernel.DissipativeOpen.RightCancellative Becoming.Kernel.DissipativeOpen.natOrderedScale

theorem natOrderedScale_rightCancellative_wen_witness : natOrderedScale_rightCancellative_wen_stmt :=
  DaoliKernelExport.natOrderedScale_rightCancellative

theorem natOrderedScale_rightCancellative_becoming_witness :
    natOrderedScale_rightCancellative_becoming_stmt :=
  Becoming.Kernel.DissipativeOpen.natOrderedScale_rightCancellative

theorem natOrderedScale_rightCancellative_equiv :
    natOrderedScale_rightCancellative_wen_stmt ↔ natOrderedScale_rightCancellative_becoming_stmt :=
  ⟨fun hWen a b c h =>
    (dle_iff_le a b).mp (hWen (dnOfNat a) (dnOfNat b) (dnOfNat c)
      ((dle_iff_le_dn _ _).mpr (by rw [dadd_eq_add, dadd_eq_add, nat_roundtrip, nat_roundtrip, nat_roundtrip]; exact h))),
   fun hBec a b c h =>
    (dle_iff_le_dn a b).mpr (@hBec (natOfDn a) (natOfDn b) (natOfDn c) (by
      have h0 := natLe_of_dnatLe h
      rw [dadd_eq_add, dadd_eq_add] at h0
      exact h0))⟩

-- (2) natOrderedScale_interchange
def natOrderedScale_interchange_wen_stmt : Prop :=
  Interchange.{0} DNat dadd

def natOrderedScale_interchange_becoming_stmt : Prop :=
  Becoming.Kernel.DissipativeOpen.Interchange Becoming.Kernel.DissipativeOpen.natOrderedScale

theorem natOrderedScale_interchange_wen_witness : natOrderedScale_interchange_wen_stmt :=
  DaoliKernelExport.natOrderedScale_interchange

theorem natOrderedScale_interchange_becoming_witness : natOrderedScale_interchange_becoming_stmt :=
  Becoming.Kernel.DissipativeOpen.natOrderedScale_interchange

theorem natOrderedScale_interchange_equiv :
    natOrderedScale_interchange_wen_stmt ↔ natOrderedScale_interchange_becoming_stmt :=
  ⟨fun hWen a b c d => by
    have h0 := congrArg natOfDn ((deq_iff_eq _ _).mp (hWen (dnOfNat a) (dnOfNat b) (dnOfNat c) (dnOfNat d)))
    rw [dadd_eq_add, dadd_eq_add, dadd_eq_add, dadd_eq_add, dadd_eq_add, dadd_eq_add,
        nat_roundtrip, nat_roundtrip, nat_roundtrip, nat_roundtrip] at h0
    exact h0,
   fun hBec a b c d => (deq_iff_eq _ _).mpr (natOfDn_inj (by
    rw [dadd_eq_add, dadd_eq_add, dadd_eq_add, dadd_eq_add, dadd_eq_add, dadd_eq_add]
    exact hBec (natOfDn a) (natOfDn b) (natOfDn c) (natOfDn d)))⟩

-- (3) OrderedScale_le_of_eq
def OrderedScale_le_of_eq_wen_stmt : Prop :=
  ∀ (V : Type u) (z0 : V) (ad : V → V → V) (le0 : V → V → Prop),
    (∀ a, le0 a a) → (∀ a b c, le0 a b → le0 b c → le0 a c) →
    (∀ a, DEq.{u + 1} V (ad z0 a) a) → (∀ a, DEq.{u + 1} V (ad a z0) a) →
    (∀ a b c d, le0 a b → le0 c d → le0 (ad a c) (ad b d)) →
    ∀ (a b : V), DEq.{u + 1} V a b → le0 a b

def OrderedScale_le_of_eq_becoming_stmt : Prop :=
  ∀ {V : Type u} (M : Becoming.Kernel.DissipativeOpen.OrderedScale V) {a b : V}, a = b → M.le a b

theorem OrderedScale_le_of_eq_wen_witness : OrderedScale_le_of_eq_wen_stmt.{u} :=
  @DaoliKernelExport.OrderedScale_le_of_eq.{u}

theorem OrderedScale_le_of_eq_becoming_witness : OrderedScale_le_of_eq_becoming_stmt.{u} :=
  fun {_} M {_ _} h => Becoming.Kernel.DissipativeOpen.OrderedScale.le_of_eq M h

theorem OrderedScale_le_of_eq_equiv :
    OrderedScale_le_of_eq_wen_stmt.{u} ↔ OrderedScale_le_of_eq_becoming_stmt.{u} :=
  ⟨fun hWen V M a b hEq =>
    hWen V M.zero M.add M.le M.le_refl (fun _ _ _ h1 h2 => M.le_trans h1 h2)
      (fun x => (deq_iff_eq _ _).mpr (M.zero_add x))
      (fun x => (deq_iff_eq _ _).mpr (M.add_zero x))
      (fun _ _ _ _ h1 h2 => M.add_le_add h1 h2) a b ((deq_iff_eq _ _).mpr hEq),
   fun hBec _ z0 ad le0 hr ht hza haz ha _ _ hEq =>
    let M := mkScale z0 ad le0 hr ht hza haz ha
    hBec M ((deq_iff_eq _ _).mp hEq)⟩

-- (4) OrderedScale_add_comm_of_interchange
def OrderedScale_add_comm_of_interchange_wen_stmt : Prop :=
  ∀ (V : Type u) (z0 : V) (ad : V → V → V),
    (∀ a, DEq.{u + 1} V (ad z0 a) a) → (∀ a, DEq.{u + 1} V (ad a z0) a) →
    Interchange.{u} V ad → ∀ a b : V, DEq.{u + 1} V (ad a b) (ad b a)

def OrderedScale_add_comm_of_interchange_becoming_stmt : Prop :=
  ∀ {V : Type u} (M : Becoming.Kernel.DissipativeOpen.OrderedScale V),
    Becoming.Kernel.DissipativeOpen.Interchange M → ∀ a b : V, M.add a b = M.add b a

theorem OrderedScale_add_comm_of_interchange_wen_witness :
    OrderedScale_add_comm_of_interchange_wen_stmt.{u} :=
  @DaoliKernelExport.OrderedScale_add_comm_of_interchange.{u}

theorem OrderedScale_add_comm_of_interchange_becoming_witness :
    OrderedScale_add_comm_of_interchange_becoming_stmt.{u} :=
  fun {_} M hI a b => Becoming.Kernel.DissipativeOpen.OrderedScale.add_comm_of_interchange M hI a b

theorem OrderedScale_add_comm_of_interchange_equiv :
    OrderedScale_add_comm_of_interchange_wen_stmt.{u} ↔
      OrderedScale_add_comm_of_interchange_becoming_stmt.{u} :=
  ⟨fun hWen V M hI a b =>
    (deq_iff_eq _ _).mp (hWen V M.zero M.add
      (fun x => (deq_iff_eq _ _).mpr (M.zero_add x))
      (fun x => (deq_iff_eq _ _).mpr (M.add_zero x))
      (fun x y z w => (deq_iff_eq _ _).mpr (hI x y z w)) a b),
   fun hBec _V z0 ad hza haz hI a b =>
    let M := mkScale z0 ad (fun _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ => trivial) hza haz (fun _ _ _ _ _ _ => trivial)
    (deq_iff_eq _ _).mpr (hBec M (fun x y z w => (deq_iff_eq _ _).mp (hI x y z w)) a b)⟩

-- (5) OrderedScale_add_assoc_of_interchange
def OrderedScale_add_assoc_of_interchange_wen_stmt : Prop :=
  ∀ (V : Type u) (z0 : V) (ad : V → V → V)
    (_hza : ∀ a, DEq.{u + 1} V (ad z0 a) a) (_haz : ∀ a, DEq.{u + 1} V (ad a z0) a)
    (_hI : Interchange.{u} V ad) (a b c : V), DEq.{u + 1} V (ad (ad a b) c) (ad a (ad b c))

def OrderedScale_add_assoc_of_interchange_becoming_stmt : Prop :=
  ∀ {V : Type u} (M : Becoming.Kernel.DissipativeOpen.OrderedScale V),
    Becoming.Kernel.DissipativeOpen.Interchange M → ∀ a b c : V, M.add (M.add a b) c = M.add a (M.add b c)

theorem OrderedScale_add_assoc_of_interchange_wen_witness :
    OrderedScale_add_assoc_of_interchange_wen_stmt.{u} :=
  @DaoliKernelExport.OrderedScale_add_assoc_of_interchange.{u}

theorem OrderedScale_add_assoc_of_interchange_becoming_witness :
    OrderedScale_add_assoc_of_interchange_becoming_stmt.{u} :=
  fun {_} M hI a b c => Becoming.Kernel.DissipativeOpen.OrderedScale.add_assoc_of_interchange M hI a b c

theorem OrderedScale_add_assoc_of_interchange_equiv :
    OrderedScale_add_assoc_of_interchange_wen_stmt.{u} ↔
      OrderedScale_add_assoc_of_interchange_becoming_stmt.{u} :=
  ⟨fun hWen V M hI a b c =>
    (deq_iff_eq _ _).mp (hWen V M.zero M.add
      (fun x => (deq_iff_eq _ _).mpr (M.zero_add x))
      (fun x => (deq_iff_eq _ _).mpr (M.add_zero x))
      (fun x y z w => (deq_iff_eq _ _).mpr (hI x y z w)) a b c),
   fun hBec _V z0 ad hza haz hI a b c =>
    let M := mkScale z0 ad (fun _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ => trivial) hza haz (fun _ _ _ _ _ _ => trivial)
    (deq_iff_eq _ _).mpr (hBec M (fun x y z w => (deq_iff_eq _ _).mp (hI x y z w)) a b c)⟩

-- (6) OrderedScale_add_left_comm_of_interchange
def OrderedScale_add_left_comm_of_interchange_wen_stmt : Prop :=
  ∀ (V : Type u) (z0 : V) (ad : V → V → V)
    (_hza : ∀ a, DEq.{u + 1} V (ad z0 a) a) (_haz : ∀ a, DEq.{u + 1} V (ad a z0) a)
    (_hI : Interchange.{u} V ad) (a b c : V), DEq.{u + 1} V (ad a (ad b c)) (ad b (ad a c))

def OrderedScale_add_left_comm_of_interchange_becoming_stmt : Prop :=
  ∀ {V : Type u} (M : Becoming.Kernel.DissipativeOpen.OrderedScale V),
    Becoming.Kernel.DissipativeOpen.Interchange M → ∀ a b c : V, M.add a (M.add b c) = M.add b (M.add a c)

theorem OrderedScale_add_left_comm_of_interchange_wen_witness :
    OrderedScale_add_left_comm_of_interchange_wen_stmt.{u} :=
  @DaoliKernelExport.OrderedScale_add_left_comm_of_interchange.{u}

theorem OrderedScale_add_left_comm_of_interchange_becoming_witness :
    OrderedScale_add_left_comm_of_interchange_becoming_stmt.{u} :=
  fun {_} M hI a b c => Becoming.Kernel.DissipativeOpen.OrderedScale.add_left_comm_of_interchange M hI a b c

theorem OrderedScale_add_left_comm_of_interchange_equiv :
    OrderedScale_add_left_comm_of_interchange_wen_stmt.{u} ↔
      OrderedScale_add_left_comm_of_interchange_becoming_stmt.{u} :=
  ⟨fun hWen V M hI a b c =>
    (deq_iff_eq _ _).mp (hWen V M.zero M.add
      (fun x => (deq_iff_eq _ _).mpr (M.zero_add x))
      (fun x => (deq_iff_eq _ _).mpr (M.add_zero x))
      (fun x y z w => (deq_iff_eq _ _).mpr (hI x y z w)) a b c),
   fun hBec _V z0 ad hza haz hI a b c =>
    let M := mkScale z0 ad (fun _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ => trivial) hza haz (fun _ _ _ _ _ _ => trivial)
    (deq_iff_eq _ _).mpr (hBec M (fun x y z w => (deq_iff_eq _ _).mp (hI x y z w)) a b c)⟩

-- (7) OrderedScale_interchange_of_comm_assoc
def OrderedScale_interchange_of_comm_assoc_wen_stmt : Prop :=
  ∀ (V : Type u) (z0 : V) (ad : V → V → V)
    (_hza : ∀ a, DEq.{u + 1} V (ad z0 a) a) (_haz : ∀ a, DEq.{u + 1} V (ad a z0) a)
    (_hComm : ∀ a b, DEq.{u + 1} V (ad a b) (ad b a))
    (_hAssoc : ∀ a b c, DEq.{u + 1} V (ad (ad a b) c) (ad a (ad b c))), Interchange.{u} V ad

def OrderedScale_interchange_of_comm_assoc_becoming_stmt : Prop :=
  ∀ {V : Type u} (M : Becoming.Kernel.DissipativeOpen.OrderedScale V),
    (∀ a b : V, M.add a b = M.add b a) →
    (∀ a b c : V, M.add (M.add a b) c = M.add a (M.add b c)) →
    Becoming.Kernel.DissipativeOpen.Interchange M

theorem OrderedScale_interchange_of_comm_assoc_wen_witness :
    OrderedScale_interchange_of_comm_assoc_wen_stmt.{u} :=
  @DaoliKernelExport.OrderedScale_interchange_of_comm_assoc.{u}

theorem OrderedScale_interchange_of_comm_assoc_becoming_witness :
    OrderedScale_interchange_of_comm_assoc_becoming_stmt.{u} :=
  fun {_} M hC hA => Becoming.Kernel.DissipativeOpen.OrderedScale.interchange_of_comm_assoc M hC hA

theorem OrderedScale_interchange_of_comm_assoc_equiv :
    OrderedScale_interchange_of_comm_assoc_wen_stmt.{u} ↔
      OrderedScale_interchange_of_comm_assoc_becoming_stmt.{u} :=
  ⟨fun hWen V M hC hA x y z w =>
    (deq_iff_eq _ _).mp (hWen V M.zero M.add
      (fun a => (deq_iff_eq _ _).mpr (M.zero_add a))
      (fun a => (deq_iff_eq _ _).mpr (M.add_zero a))
      (fun a b => (deq_iff_eq _ _).mpr (hC a b))
      (fun a b c => (deq_iff_eq _ _).mpr (hA a b c)) x y z w),
   fun hBec _V z0 ad hza haz hC hA x y z w =>
    let M := mkScale z0 ad (fun _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ => trivial) hza haz (fun _ _ _ _ _ _ => trivial)
    (deq_iff_eq _ _).mpr (hBec M (fun a b => (deq_iff_eq _ _).mp (hC a b)) (fun a b c => (deq_iff_eq _ _).mp (hA a b c)) x y z w)⟩

-- (8) OrderedScale.interchange_iff_comm_assoc
def OrderedScale_interchange_iff_comm_assoc_wen_stmt : Prop :=
  ∀ (V : Type u) (z0 : V) (ad : V → V → V)
    (_hza : ∀ a, DEq.{u + 1} V (ad z0 a) a) (_haz : ∀ a, DEq.{u + 1} V (ad a z0) a),
    DAnd (Interchange.{u} V ad →
            DAnd (∀ a b, DEq.{u + 1} V (ad a b) (ad b a))
                 (∀ a b c, DEq.{u + 1} V (ad (ad a b) c) (ad a (ad b c))))
         (DAnd (∀ a b, DEq.{u + 1} V (ad a b) (ad b a))
               (∀ a b c, DEq.{u + 1} V (ad (ad a b) c) (ad a (ad b c))) →
            Interchange.{u} V ad)

def OrderedScale_interchange_iff_comm_assoc_becoming_stmt : Prop :=
  ∀ {V : Type u} (M : Becoming.Kernel.DissipativeOpen.OrderedScale V),
    Becoming.Kernel.DissipativeOpen.Interchange M ↔
      (∀ a b : V, M.add a b = M.add b a) ∧
      (∀ a b c : V, M.add (M.add a b) c = M.add a (M.add b c))

theorem OrderedScale_interchange_iff_comm_assoc_wen_witness :
    OrderedScale_interchange_iff_comm_assoc_wen_stmt.{u} :=
  @DaoliKernelExport.OrderedScale.interchange_iff_comm_assoc.{u}

theorem OrderedScale_interchange_iff_comm_assoc_becoming_witness :
    OrderedScale_interchange_iff_comm_assoc_becoming_stmt.{u} :=
  fun {_} M => Becoming.Kernel.DissipativeOpen.OrderedScale.interchange_iff_comm_assoc M

theorem OrderedScale_interchange_iff_comm_assoc_equiv :
    OrderedScale_interchange_iff_comm_assoc_wen_stmt.{u} ↔
      OrderedScale_interchange_iff_comm_assoc_becoming_stmt.{u} := by
  constructor
  · intro hWen V M
    have hRaw := (dand_iff_and _ _).mp
      (hWen V M.zero M.add (fun a => (deq_iff_eq _ _).mpr (M.zero_add a))
        (fun a => (deq_iff_eq _ _).mpr (M.add_zero a)))
    exact ⟨fun hI => let hCA := (dand_iff_and _ _).mp (hRaw.1 fun a b c d => (deq_iff_eq _ _).mpr (hI a b c d))
             ⟨fun a b => (deq_iff_eq _ _).mp (hCA.1 a b), fun a b c => (deq_iff_eq _ _).mp (hCA.2 a b c)⟩,
           fun ⟨hC, hA⟩ a b c d => (deq_iff_eq _ _).mp (hRaw.2 ((dand_iff_and _ _).mpr
             ⟨fun x y => (deq_iff_eq _ _).mpr (hC x y), fun x y z => (deq_iff_eq _ _).mpr (hA x y z)⟩) a b c d)⟩
  · intro hBec V z0 ad hza haz
    let M := mkScale z0 ad (fun _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ => trivial) hza haz (fun _ _ _ _ _ _ => trivial)
    have hRaw := hBec M
    refine (dand_iff_and _ _).mpr ⟨fun hI => ?_, fun hCA a b c d => ?_⟩
    · have ⟨hC, hA⟩ := hRaw.mp fun a b c d => (deq_iff_eq _ _).mp (hI a b c d)
      exact (dand_iff_and _ _).mpr ⟨fun a b => (deq_iff_eq _ _).mpr (hC a b), fun a b c => (deq_iff_eq _ _).mpr (hA a b c)⟩
    · have h0 := (dand_iff_and _ _).mp hCA
      exact (deq_iff_eq _ _).mpr (hRaw.mpr ⟨fun x y => (deq_iff_eq _ _).mp (h0.1 x y), fun x y z => (deq_iff_eq _ _).mp (h0.2 x y z)⟩ a b c d)

-- ============================================================================
-- 3. Section 2: Scale Pools (3 theorems)
-- ============================================================================

-- (9) scale_sum_le
def scale_sum_le_wen_stmt : Prop :=
  ∀ (V : Type u) (z0 : V) (ad : V → V → V) (le0 : V → V → Prop)
    (_hr : ∀ x, le0 x x) (_ht : ∀ a b c, le0 a b → le0 b c → le0 a c)
    (_hza : ∀ a, DEq.{u + 1} V (ad z0 a) a) (_haz : ∀ a, DEq.{u + 1} V (ad a z0) a)
    (_ha : ∀ a b c d, le0 a b → le0 c d → le0 (ad a c) (ad b d))
    (ι : Type q) (a b : ι → V) (l : DaoliKernelExport.List.{q} ι),
    (∀ j, Mem.{q} ι j l → le0 (a j) (b j)) →
    le0 (scaleSum.{u, q} V z0 ad ι l a) (scaleSum.{u, q} V z0 ad ι l b)

def scale_sum_le_becoming_stmt : Prop :=
  ∀ {V : Type u} (M : Becoming.Kernel.DissipativeOpen.OrderedScale V) {ι : Type q}
    (a b : ι → V) (l : _root_.List ι),
    (∀ j, j ∈ l → M.le (a j) (b j)) → M.le (M.sum l a) (M.sum l b)

theorem scale_sum_le_wen_witness : scale_sum_le_wen_stmt.{u, q} :=
  @DaoliKernelExport.scale_sum_le.{u, q}

theorem scale_sum_le_becoming_witness : scale_sum_le_becoming_stmt.{u, q} :=
  fun {_} M {_} a b l h => Becoming.Kernel.DissipativeOpen.OrderedScale.sum_le M a b l h

theorem scale_sum_le_equiv : scale_sum_le_wen_stmt.{u, q} ↔ scale_sum_le_becoming_stmt.{u, q} :=
  ⟨fun hWen V M ι a b l h => by
    have h0 := hWen V M.zero M.add M.le M.le_refl (fun _ _ _ h1 h2 => M.le_trans h1 h2)
      (fun x => (deq_iff_eq _ _).mpr (M.zero_add x))
      (fun x => (deq_iff_eq _ _).mpr (M.add_zero x))
      (fun _ _ _ _ h1 h2 => M.add_le_add h1 h2)
      ι a b (leanToList l) (fun j hj => h j ((mem_leanToList_iff j l).mp hj))
    rw [scaleSum_leanToList M a l, scaleSum_leanToList M b l] at h0
    exact h0,
   fun hBec V z0 ad le0 hr ht hza haz ha ι a b l h => by
    let M := mkScale z0 ad le0 hr ht hza haz ha
    have h0 := hBec M a b (listToLean l) (fun j hj => h j ((mem_listToLean_iff j l).mpr hj))
    rw [← scaleSum_listToLean z0 ad M rfl rfl a l, ← scaleSum_listToLean z0 ad M rfl rfl b l] at h0
    exact h0⟩

-- (10) scale_sum_add
def scale_sum_add_wen_stmt : Prop :=
  ∀ (V : Type u) (z0 : V) (ad : V → V → V)
    (_hza : ∀ x, DEq.{u + 1} V (ad z0 x) x) (_haz : ∀ x, DEq.{u + 1} V (ad x z0) x)
    (_hI : Interchange.{u} V ad) (ι : Type q) (a b : ι → V) (l : DaoliKernelExport.List.{q} ι),
    DEq.{u + 1} V (scaleSum.{u, q} V z0 ad ι l (fun j => ad (a j) (b j)))
                  (ad (scaleSum.{u, q} V z0 ad ι l a) (scaleSum.{u, q} V z0 ad ι l b))

def scale_sum_add_becoming_stmt : Prop :=
  ∀ {V : Type u} (M : Becoming.Kernel.DissipativeOpen.OrderedScale V),
    Becoming.Kernel.DissipativeOpen.Interchange M →
    ∀ {ι : Type q} (a b : ι → V) (l : _root_.List ι),
      M.sum l (fun j => M.add (a j) (b j)) = M.add (M.sum l a) (M.sum l b)

theorem scale_sum_add_wen_witness : scale_sum_add_wen_stmt.{u, q} :=
  @DaoliKernelExport.scale_sum_add.{u, q}

theorem scale_sum_add_becoming_witness : scale_sum_add_becoming_stmt.{u, q} :=
  fun {_} M hI {_} a b l => Becoming.Kernel.DissipativeOpen.OrderedScale.sum_add M hI a b l

theorem scale_sum_add_equiv : scale_sum_add_wen_stmt.{u, q} ↔ scale_sum_add_becoming_stmt.{u, q} :=
  ⟨fun hWen V M hI ι a b l => by
    have h0 := (deq_iff_eq _ _).mp (hWen V M.zero M.add
      (fun x => (deq_iff_eq _ _).mpr (M.zero_add x))
      (fun x => (deq_iff_eq _ _).mpr (M.add_zero x))
      (fun w x y z => (deq_iff_eq _ _).mpr (hI w x y z)) ι a b (leanToList l))
    rw [scaleSum_leanToList M _ l, scaleSum_leanToList M a l, scaleSum_leanToList M b l] at h0
    exact h0,
   fun hBec V z0 ad hza haz hI ι a b l => by
    let M := mkScale z0 ad (fun _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ => trivial) hza haz (fun _ _ _ _ _ _ => trivial)
    have h0 := hBec M (fun w x y z => (deq_iff_eq _ _).mp (hI w x y z)) a b (listToLean l)
    rw [← scaleSum_listToLean z0 ad M rfl rfl _ l, ← scaleSum_listToLean z0 ad M rfl rfl a l,
        ← scaleSum_listToLean z0 ad M rfl rfl b l] at h0
    exact (deq_iff_eq _ _).mpr h0⟩

-- (11) scale_sum_paired_le
def scale_sum_paired_le_wen_stmt : Prop :=
  ∀ (V : Type u) (z0 : V) (ad : V → V → V) (le0 : V → V → Prop)
    (_hr : ∀ x, le0 x x) (_ht : ∀ a b c, le0 a b → le0 b c → le0 a c)
    (_hza : ∀ x, DEq.{u + 1} V (ad z0 x) x) (_haz : ∀ x, DEq.{u + 1} V (ad x z0) x)
    (_ha : ∀ a b c d, le0 a b → le0 c d → le0 (ad a c) (ad b d))
    (_hI : Interchange.{u} V ad) (ι : Type q) (a b c d : ι → V) (l : DaoliKernelExport.List.{q} ι),
    (∀ j, Mem.{q} ι j l → le0 (ad (a j) (b j)) (ad (c j) (d j))) →
    le0 (ad (scaleSum.{u, q} V z0 ad ι l a) (scaleSum.{u, q} V z0 ad ι l b))
        (ad (scaleSum.{u, q} V z0 ad ι l c) (scaleSum.{u, q} V z0 ad ι l d))

def scale_sum_paired_le_becoming_stmt : Prop :=
  ∀ {V : Type u} (M : Becoming.Kernel.DissipativeOpen.OrderedScale V),
    Becoming.Kernel.DissipativeOpen.Interchange M →
    ∀ {ι : Type q} (a b c d : ι → V) (l : _root_.List ι),
      (∀ j, j ∈ l → M.le (M.add (a j) (b j)) (M.add (c j) (d j))) →
      M.le (M.add (M.sum l a) (M.sum l b)) (M.add (M.sum l c) (M.sum l d))

theorem scale_sum_paired_le_wen_witness : scale_sum_paired_le_wen_stmt.{u, q} :=
  @DaoliKernelExport.scale_sum_paired_le.{u, q}

theorem scale_sum_paired_le_becoming_witness : scale_sum_paired_le_becoming_stmt.{u, q} :=
  fun {_} M hI {_} a b c d l h => Becoming.Kernel.DissipativeOpen.OrderedScale.sum_paired_le M hI a b c d l h

theorem scale_sum_paired_le_equiv :
    scale_sum_paired_le_wen_stmt.{u, q} ↔ scale_sum_paired_le_becoming_stmt.{u, q} :=
  ⟨fun hWen V M hI ι a b c d l h => by
    have h0 := hWen V M.zero M.add M.le M.le_refl (fun _ _ _ h1 h2 => M.le_trans h1 h2)
      (fun x => (deq_iff_eq _ _).mpr (M.zero_add x))
      (fun x => (deq_iff_eq _ _).mpr (M.add_zero x))
      (fun _ _ _ _ h1 h2 => M.add_le_add h1 h2)
      (fun w x y z => (deq_iff_eq _ _).mpr (hI w x y z))
      ι a b c d (leanToList l) (fun j hj => h j ((mem_leanToList_iff j l).mp hj))
    rw [scaleSum_leanToList M a l, scaleSum_leanToList M b l,
        scaleSum_leanToList M c l, scaleSum_leanToList M d l] at h0
    exact h0,
   fun hBec V z0 ad le0 hr ht hza haz ha hI ι a b c d l h => by
    let M := mkScale z0 ad le0 hr ht hza haz ha
    have h0 := hBec M (fun w x y z => (deq_iff_eq _ _).mp (hI w x y z)) a b c d (listToLean l)
      (fun j hj => h j ((mem_listToLean_iff j l).mpr hj))
    rw [← scaleSum_listToLean z0 ad M rfl rfl a l, ← scaleSum_listToLean z0 ad M rfl rfl b l,
        ← scaleSum_listToLean z0 ad M rfl rfl c l, ← scaleSum_listToLean z0 ad M rfl rfl d l] at h0
    exact h0⟩

-- ============================================================================
-- 4. Section 3: Dissipative Components & Neutrality (6 theorems)
-- ============================================================================

-- (12) storage_step_le
def storage_step_le_wen_stmt : Prop :=
  ∀ (V : Type u) (z0 : V) (ad : V → V → V) (le0 : V → V → Prop)
    (_hr : ∀ a, le0 a a) (_ht : ∀ a b c, le0 a b → le0 b c → le0 a c)
    (_hza : ∀ a, DEq.{u + 1} V (ad z0 a) a) (_haz : ∀ a, DEq.{u + 1} V (ad a z0) a)
    (_ha : ∀ a b c d, le0 a b → le0 c d → le0 (ad a c) (ad b d))
    (_hC : RightCancellative.{u} V ad le0)
    (X : Type v) (U : Type w) (Y : Type z)
    (st : X → U → X → Prop) (ot : X → U → Y) (sg : X → V) (ir orr : U → Y → V),
    IsDissipative.{u, v, w, z} V ad le0 X U Y st ot sg ir orr →
    ∀ (Allowed : X → U → Prop),
      (∀ x u0, Allowed x u0 → le0 (ir u0 (ot x u0)) (orr u0 (ot x u0))) →
      ∀ (x x' : X) (u0 : U),
        Process.step.{v, w} X U (dd_proc.{v, w} X U st Allowed) x u0 x' → le0 (sg x') (sg x)

def storage_step_le_becoming_stmt : Prop :=
  ∀ {V : Type u} {M : Becoming.Kernel.DissipativeOpen.OrderedScale V}
    {X : Type v} {U : Type w} {Y : Type z}
    (D : Becoming.Kernel.DissipativeOpen.DiscreteDissipative V M X U Y) {Allowed : X → U → Prop},
    Becoming.Kernel.DissipativeOpen.RightCancellative M →
    (∀ x u0, Allowed x u0 → M.le (D.inRate u0 (D.out x u0)) (D.outRate u0 (D.out x u0))) →
    ∀ {x x' : X} {u0 : U}, (D.toProcess Allowed).step x u0 x' → M.le (D.storage x') (D.storage x)

theorem storage_step_le_wen_witness : storage_step_le_wen_stmt.{u, v, w, z} :=
  @DaoliKernelExport.storage_step_le.{u, v, w, z}

theorem storage_step_le_becoming_witness : storage_step_le_becoming_stmt.{u, v, w, z} :=
  fun {_ _ _ _ _} D {_} hC hN {_ _ _} hS =>
    Becoming.Kernel.DissipativeOpen.DiscreteDissipative.storage_step_le D hC hN hS

theorem storage_step_le_equiv :
    storage_step_le_wen_stmt.{u, v, w, z} ↔ storage_step_le_becoming_stmt.{u, v, w, z} :=
  ⟨fun hWen V M X U Y D Allowed hC hN x x' u0 hS =>
    hWen V M.zero M.add M.le M.le_refl (fun _ _ _ h1 h2 => M.le_trans h1 h2)
      (fun a => (deq_iff_eq _ _).mpr (M.zero_add a))
      (fun a => (deq_iff_eq _ _).mpr (M.add_zero a))
      (fun _ _ _ _ h1 h2 => M.add_le_add h1 h2) (fun _ _ _ h => hC h)
      X U Y D.step D.out D.storage D.inRate D.outRate D.dissipative Allowed hN x x' u0
      ((dand_iff_and _ _).mpr hS),
   fun hBec _V z0 ad le0 hr ht hza haz ha hC _X _U _Y st ot sg ir orr hD _Allowed hN _x _x' _u0 hS =>
    let M := mkScale z0 ad le0 hr ht hza haz ha
    let D := mkDiss M st ot sg ir orr hD
    hBec D (fun {a b c} h => hC a b c h) hN ((dand_iff_and _ _).mp hS)⟩

-- (13) DiscreteDissipative.storage_trace_le
def DiscreteDissipative_storage_trace_le_wen_stmt : Prop :=
  ∀ (V : Type u) (z0 : V) (ad : V → V → V) (le0 : V → V → Prop)
    (_hr : ∀ a, le0 a a) (_ht : ∀ a b c, le0 a b → le0 b c → le0 a c)
    (_hza : ∀ a, DEq.{u + 1} V (ad z0 a) a) (_haz : ∀ a, DEq.{u + 1} V (ad a z0) a)
    (_ha : ∀ a b c d, le0 a b → le0 c d → le0 (ad a c) (ad b d))
    (_hC : RightCancellative.{u} V ad le0)
    (X : Type v) (U : Type w) (Y : Type z)
    (st : X → U → X → Prop) (ot : X → U → Y) (sg : X → V) (ir orr : U → Y → V),
    IsDissipative.{u, v, w, z} V ad le0 X U Y st ot sg ir orr →
    ∀ (Allowed : X → U → Prop),
      (∀ x u0, Allowed x u0 → le0 (ir u0 (ot x u0)) (orr u0 (ot x u0))) →
      ∀ (x x' : X) (us : DaoliKernelExport.List.{w} U),
        Trace.{v, w} X U (dd_proc.{v, w} X U st Allowed) x us x' → le0 (sg x') (sg x)

def DiscreteDissipative_storage_trace_le_becoming_stmt : Prop :=
  ∀ {V : Type u} {M : Becoming.Kernel.DissipativeOpen.OrderedScale V}
    {X : Type v} {U : Type w} {Y : Type z}
    (D : Becoming.Kernel.DissipativeOpen.DiscreteDissipative V M X U Y) {Allowed : X → U → Prop},
    Becoming.Kernel.DissipativeOpen.RightCancellative M →
    (∀ x u0, Allowed x u0 → M.le (D.inRate u0 (D.out x u0)) (D.outRate u0 (D.out x u0))) →
    ∀ {x x' : X} {us : _root_.List U},
      Generative.Trace (D.toProcess Allowed) x us x' → M.le (D.storage x') (D.storage x)

theorem DiscreteDissipative_storage_trace_le_wen_witness :
    DiscreteDissipative_storage_trace_le_wen_stmt.{u, v, w, z} :=
  @DaoliKernelExport.DiscreteDissipative.storage_trace_le.{u, v, w, z}

theorem DiscreteDissipative_storage_trace_le_becoming_witness :
    DiscreteDissipative_storage_trace_le_becoming_stmt.{u, v, w, z} :=
  fun {_ _ _ _ _} D {_} hC hN {_ _ _} hTr =>
    Becoming.Kernel.DissipativeOpen.DiscreteDissipative.storage_trace_le D hC hN hTr

theorem DiscreteDissipative_storage_trace_le_equiv :
    DiscreteDissipative_storage_trace_le_wen_stmt.{u, v, w, z} ↔
      DiscreteDissipative_storage_trace_le_becoming_stmt.{u, v, w, z} := by
  constructor
  · intro hWen V M X U Y D Allowed hC hN x x' us hTr
    have hTrW : Trace.{v, w} X U (dd_proc.{v, w} X U D.step Allowed) x (leanToList us) x' := by
      clear hWen
      induction hTr with
      | nil s0 => exact Trace.nil s0
      | cons hSt _ ih => exact Trace.cons _ _ _ _ _ ((dand_iff_and _ _).mpr hSt) ih
    exact hWen V M.zero M.add M.le M.le_refl (fun _ _ _ h1 h2 => M.le_trans h1 h2)
      (fun a => (deq_iff_eq _ _).mpr (M.zero_add a))
      (fun a => (deq_iff_eq _ _).mpr (M.add_zero a))
      (fun _ _ _ _ h1 h2 => M.add_le_add h1 h2) (fun _ _ _ h => hC h)
      X U Y D.step D.out D.storage D.inRate D.outRate D.dissipative Allowed hN x x' (leanToList us) hTrW
  · intro hBec V z0 ad le0 hr ht hza haz ha hC X U Y st ot sg ir orr hD Allowed hN x x' us hTr
    let M := mkScale z0 ad le0 hr ht hza haz ha
    let D := mkDiss M st ot sg ir orr hD
    have hTrL : Generative.Trace (D.toProcess Allowed) x (listToLean us) x' := by
      clear hBec
      induction hTr with
      | nil s0 => exact .nil s0
      | cons _ _ _ _ _ hSt _ ih => exact .cons ((dand_iff_and _ _).mp hSt) ih
    exact hBec D (fun {a b c} h => hC a b c h) hN hTrL

-- (14) neutral_pair_invariant
def neutral_pair_invariant_wen_stmt : Prop :=
  ∀ (V : Type u) (z0 : V) (ad : V → V → V) (le0 : V → V → Prop)
    (_hr : ∀ a, le0 a a) (_ht : ∀ a b c, le0 a b → le0 b c → le0 a c)
    (_hza : ∀ a, DEq.{u + 1} V (ad z0 a) a) (_haz : ∀ a, DEq.{u + 1} V (ad a z0) a)
    (_ha : ∀ a b c d, le0 a b → le0 c d → le0 (ad a c) (ad b d))
    (_hC : RightCancellative.{u} V ad le0)
    (X : Type v) (U : Type w) (Y : Type z)
    (st : X → U → X → Prop) (ot : X → U → Y) (sg : X → V) (ir orr : U → Y → V),
    IsDissipative.{u, v, w, z} V ad le0 X U Y st ot sg ir orr →
    ∀ (Allowed : X → U → Prop) (R : V),
      (∀ x u0, Allowed x u0 → le0 (ir u0 (ot x u0)) (orr u0 (ot x u0))) →
      Closed.{v} X (StepRel.{v, w} X U (dd_proc.{v, w} X U st Allowed)) (fun x => le0 (sg x) R)

def neutral_pair_invariant_becoming_stmt : Prop :=
  ∀ {V : Type u} {M : Becoming.Kernel.DissipativeOpen.OrderedScale V}
    {X : Type v} {U : Type w} {Y : Type z}
    (D : Becoming.Kernel.DissipativeOpen.DiscreteDissipative V M X U Y)
    {Allowed : X → U → Prop} (R : V),
    Becoming.Kernel.DissipativeOpen.RightCancellative M →
    (∀ x u0, Allowed x u0 → M.le (D.inRate u0 (D.out x u0)) (D.outRate u0 (D.out x u0))) →
    Becoming.Kernel.Modal.Closed (D.allowedStepRel Allowed) (D.sublevel R)

theorem neutral_pair_invariant_wen_witness : neutral_pair_invariant_wen_stmt.{u, v, w, z} :=
  @DaoliKernelExport.neutral_pair_invariant.{u, v, w, z}

theorem neutral_pair_invariant_becoming_witness : neutral_pair_invariant_becoming_stmt.{u, v, w, z} :=
  fun {_ _ _ _ _} D {_} R hC hN =>
    Becoming.Kernel.DissipativeOpen.neutral_pair_invariant D R hC hN

theorem neutral_pair_invariant_equiv :
    neutral_pair_invariant_wen_stmt.{u, v, w, z} ↔ neutral_pair_invariant_becoming_stmt.{u, v, w, z} :=
  ⟨fun hWen V M X U Y D Allowed R hC hN x hx y ⟨u0, hSt⟩ =>
    hWen V M.zero M.add M.le M.le_refl (fun _ _ _ h1 h2 => M.le_trans h1 h2)
      (fun a => (deq_iff_eq _ _).mpr (M.zero_add a))
      (fun a => (deq_iff_eq _ _).mpr (M.add_zero a))
      (fun _ _ _ _ h1 h2 => M.add_le_add h1 h2) (fun _ _ _ h => hC h)
      X U Y D.step D.out D.storage D.inRate D.outRate D.dissipative Allowed R hN
      x hx y (DaoliKernelExport.Exists.mk u0 ((dand_iff_and _ _).mpr hSt)),
   fun hBec _V z0 ad le0 hr ht hza haz ha hC _X _U _Y st ot sg ir orr hD _Allowed R hN x hx y hRel =>
    let M := mkScale z0 ad le0 hr ht hza haz ha
    let D := mkDiss M st ot sg ir orr hD
    let ⟨u0, hSt⟩ := (dexists_iff_exists _).mp hRel
    hBec D R (fun {a b c} h => hC a b c h) hN x hx y ⟨u0, (dand_iff_and _ _).mp hSt⟩⟩

-- (15) neutral_pair_postFixed
def neutral_pair_postFixed_wen_stmt : Prop :=
  ∀ (V : Type u) (z0 : V) (ad : V → V → V) (le0 : V → V → Prop)
    (_hr : ∀ a, le0 a a) (_ht : ∀ a b c, le0 a b → le0 b c → le0 a c)
    (_hza : ∀ a, DEq.{u + 1} V (ad z0 a) a) (_haz : ∀ a, DEq.{u + 1} V (ad a z0) a)
    (_ha : ∀ a b c d, le0 a b → le0 c d → le0 (ad a c) (ad b d))
    (_hC : RightCancellative.{u} V ad le0)
    (X : Type v) (U : Type w) (Y : Type z)
    (st : X → U → X → Prop) (ot : X → U → Y) (sg : X → V) (ir orr : U → Y → V),
    IsDissipative.{u, v, w, z} V ad le0 X U Y st ot sg ir orr →
    ∀ (Allowed : X → U → Prop) (guard : X → Prop) (R : V),
      (∀ x u0, Allowed x u0 → le0 (ir u0 (ot x u0)) (orr u0 (ot x u0))) →
      (∀ x, le0 (sg x) R → guard x) →
      PostFixed.{v} X (guardBoxOp.{v} X (StepRel.{v, w} X U (dd_proc.{v, w} X U st Allowed)) guard) (fun x => le0 (sg x) R)

def neutral_pair_postFixed_becoming_stmt : Prop :=
  ∀ {V : Type u} {M : Becoming.Kernel.DissipativeOpen.OrderedScale V}
    {X : Type v} {U : Type w} {Y : Type z}
    (D : Becoming.Kernel.DissipativeOpen.DiscreteDissipative V M X U Y)
    {Allowed : X → U → Prop} {guard : X → Prop} (R : V),
    Becoming.Kernel.DissipativeOpen.RightCancellative M →
    (∀ x u0, Allowed x u0 → M.le (D.inRate u0 (D.out x u0)) (D.outRate u0 (D.out x u0))) →
    (∀ x, D.sublevel R x → guard x) →
    Becoming.Kernel.Modal.PostFixed
      (Becoming.Kernel.Modal.guardBoxOp (D.allowedStepRel Allowed) guard) (D.sublevel R)

theorem neutral_pair_postFixed_wen_witness : neutral_pair_postFixed_wen_stmt.{u, v, w, z} :=
  @DaoliKernelExport.neutral_pair_postFixed.{u, v, w, z}

theorem neutral_pair_postFixed_becoming_witness : neutral_pair_postFixed_becoming_stmt.{u, v, w, z} :=
  fun {_ _ _ _ _} D {_ _} R hC hN hS =>
    Becoming.Kernel.DissipativeOpen.neutral_pair_postFixed D R hC hN hS

theorem neutral_pair_postFixed_equiv :
    neutral_pair_postFixed_wen_stmt.{u, v, w, z} ↔ neutral_pair_postFixed_becoming_stmt.{u, v, w, z} :=
  ⟨fun hWen V M X U Y D Allowed guard R hC hN hS x hx =>
    let hP := (dand_iff_and _ _).mp
      (hWen V M.zero M.add M.le M.le_refl (fun _ _ _ h1 h2 => M.le_trans h1 h2)
        (fun a => (deq_iff_eq _ _).mpr (M.zero_add a))
        (fun a => (deq_iff_eq _ _).mpr (M.add_zero a))
        (fun _ _ _ _ h1 h2 => M.add_le_add h1 h2) (fun _ _ _ h => hC h)
        X U Y D.step D.out D.storage D.inRate D.outRate D.dissipative Allowed guard R hN hS x hx)
    ⟨hP.1, fun y ⟨u0, hSt⟩ => hP.2 y (DaoliKernelExport.Exists.mk u0 ((dand_iff_and _ _).mpr hSt))⟩,
   fun hBec _V z0 ad le0 hr ht hza haz ha hC _X _U _Y st ot sg ir orr hD _Allowed _guard R hN hS x hx =>
    let M := mkScale z0 ad le0 hr ht hza haz ha
    let D := mkDiss M st ot sg ir orr hD
    let hP := hBec D R (fun {a b c} h => hC a b c h) hN hS x hx
    (dand_iff_and _ _).mpr ⟨hP.1, fun y hRel =>
      let ⟨u0, hSt⟩ := (dexists_iff_exists _).mp hRel
      hP.2 y ⟨u0, (dand_iff_and _ _).mp hSt⟩⟩⟩

-- (16) neutral_pair_gfp_viability
def neutral_pair_gfp_viability_wen_stmt : Prop :=
  ∀ (V : Type u) (z0 : V) (ad : V → V → V) (le0 : V → V → Prop)
    (_hr : ∀ a, le0 a a) (_ht : ∀ a b c, le0 a b → le0 b c → le0 a c)
    (_hza : ∀ a, DEq.{u + 1} V (ad z0 a) a) (_haz : ∀ a, DEq.{u + 1} V (ad a z0) a)
    (_ha : ∀ a b c d, le0 a b → le0 c d → le0 (ad a c) (ad b d))
    (_hC : RightCancellative.{u} V ad le0)
    (X : Type v) (U : Type w) (Y : Type z)
    (st : X → U → X → Prop) (ot : X → U → Y) (sg : X → V) (ir orr : U → Y → V),
    IsDissipative.{u, v, w, z} V ad le0 X U Y st ot sg ir orr →
    ∀ (Allowed : X → U → Prop) (guard : X → Prop) (R : V),
      (∀ x u0, Allowed x u0 → le0 (ir u0 (ot x u0)) (orr u0 (ot x u0))) →
      (∀ x, le0 (sg x) R → guard x) →
      ∀ x, le0 (sg x) R →
      DAnd (Gfp.{v} X (guardBoxOp.{v} X (StepRel.{v, w} X U (dd_proc.{v, w} X U st Allowed)) guard) x)
           (∀ x', DaoliKernelExport.Exists.{w + 1} (DaoliKernelExport.List.{w} U)
             (fun us => Trace.{v, w} X U (dd_proc.{v, w} X U st Allowed) x us x') → guard x')

def neutral_pair_gfp_viability_becoming_stmt : Prop :=
  ∀ {V : Type u} {M : Becoming.Kernel.DissipativeOpen.OrderedScale V}
    {X : Type v} {U : Type w} {Y : Type z}
    (D : Becoming.Kernel.DissipativeOpen.DiscreteDissipative V M X U Y)
    {Allowed : X → U → Prop} {guard : X → Prop} (R : V),
    Becoming.Kernel.DissipativeOpen.RightCancellative M →
    (∀ x u0, Allowed x u0 → M.le (D.inRate u0 (D.out x u0)) (D.outRate u0 (D.out x u0))) →
    (∀ x, D.sublevel R x → guard x) →
    ∀ {x : X}, D.sublevel R x →
      Becoming.Kernel.Modal.Gfp (Becoming.Kernel.Modal.guardBoxOp (D.allowedStepRel Allowed) guard) x ∧
      (∀ x', (∃ us, Generative.Trace (D.toProcess Allowed) x us x') → guard x')

theorem neutral_pair_gfp_viability_wen_witness :
    neutral_pair_gfp_viability_wen_stmt.{u, v, w, z} :=
  @DaoliKernelExport.neutral_pair_gfp_viability.{u, v, w, z}

theorem neutral_pair_gfp_viability_becoming_witness :
    neutral_pair_gfp_viability_becoming_stmt.{u, v, w, z} :=
  fun {_ _ _ _ _} D {_ _} R hC hN hS {_} hx =>
    Becoming.Kernel.DissipativeOpen.neutral_pair_gfp_viability D R hC hN hS hx

theorem neutral_pair_gfp_viability_equiv :
    neutral_pair_gfp_viability_wen_stmt.{u, v, w, z} ↔
      neutral_pair_gfp_viability_becoming_stmt.{u, v, w, z} := by
  constructor
  · intro hWen V M X U Y D Allowed guard R hC hN hS x hx
    have hRaw := (dand_iff_and _ _).mp
      (hWen V M.zero M.add M.le M.le_refl (fun _ _ _ h1 h2 => M.le_trans h1 h2)
        (fun a => (deq_iff_eq _ _).mpr (M.zero_add a))
        (fun a => (deq_iff_eq _ _).mpr (M.add_zero a))
        (fun _ _ _ _ h1 h2 => M.add_le_add h1 h2) (fun _ _ _ h => hC h)
        X U Y D.step D.out D.storage D.inRate D.outRate D.dissipative Allowed guard R hN hS x hx)
    refine ⟨?_, fun x' ⟨us, hTr⟩ => ?_⟩
    · have ⟨K, hK⟩ := (dexists_iff_exists _).mp hRaw.1
      have ⟨hPF, hKx⟩ := (dand_iff_and _ _).mp hK
      refine ⟨K, ?_, hKx⟩
      intro u0 hu0
      have hStep := (dand_iff_and _ _).mp (hPF u0 hu0)
      exact ⟨hStep.1, fun y ⟨a, hSt⟩ => hStep.2 y (DaoliKernelExport.Exists.mk a ((dand_iff_and _ _).mpr hSt))⟩
    · exact hRaw.2 x' (DaoliKernelExport.Exists.mk (leanToList us) (trace_dd_ofLean D Allowed hTr))
  · intro hBec V z0 ad le0 hr ht hza haz ha hC X U Y st ot sg ir orr hD Allowed guard R hN hS x hx
    let M := mkScale z0 ad le0 hr ht hza haz ha
    let D := mkDiss M st ot sg ir orr hD
    have hRaw := hBec D R (fun {a b c} h => hC a b c h) hN hS hx
    refine (dand_iff_and _ _).mpr ⟨?_, fun x' hEx => ?_⟩
    · have ⟨K, hPF, hKx⟩ := hRaw.1
      refine DaoliKernelExport.Exists.mk K ((dand_iff_and _ _).mpr ⟨?_, hKx⟩)
      intro u0 hu0
      refine (dand_iff_and _ _).mpr ⟨(hPF u0 hu0).1, fun y hRel => ?_⟩
      have ⟨a, hSt⟩ := (dexists_iff_exists _).mp hRel
      exact (hPF u0 hu0).2 y ⟨a, (dand_iff_and _ _).mp hSt⟩
    · have ⟨us, hTr⟩ := (dexists_iff_exists _).mp hEx
      exact hRaw.2 x' ⟨listToLean us, trace_dd_toLean D Allowed hTr⟩

-- (17) nat_neutral_pair_invariant
def nat_neutral_pair_invariant_wen_stmt : Prop :=
  ∀ (X : Type v) (U : Type w) (Y : Type z)
    (st : X → U → X → Prop) (ot : X → U → Y) (sg : X → DNat) (ir orr : U → Y → DNat),
    IsDissipative.{0, v, w, z} DNat dadd Le X U Y st ot sg ir orr →
    ∀ (Allowed : X → U → Prop) (R : DNat),
      (∀ x u0, Allowed x u0 → Le (ir u0 (ot x u0)) (orr u0 (ot x u0))) →
      Closed.{v} X (StepRel.{v, w} X U (dd_proc.{v, w} X U st Allowed)) (fun x => Le (sg x) R)

def nat_neutral_pair_invariant_becoming_stmt : Prop :=
  ∀ {X : Type v} {U : Type w} {Y : Type z}
    (D : Becoming.Kernel.DissipativeOpen.DiscreteDissipative Nat Becoming.Kernel.DissipativeOpen.natOrderedScale X U Y)
    {Allowed : X → U → Prop} (R : Nat),
    (∀ x u0, Allowed x u0 → D.inRate u0 (D.out x u0) ≤ D.outRate u0 (D.out x u0)) →
    Becoming.Kernel.Modal.Closed (D.allowedStepRel Allowed) (D.sublevel R)

theorem nat_neutral_pair_invariant_wen_witness : nat_neutral_pair_invariant_wen_stmt.{v, w, z} :=
  @DaoliKernelExport.nat_neutral_pair_invariant.{v, w, z}

theorem nat_neutral_pair_invariant_becoming_witness :
    nat_neutral_pair_invariant_becoming_stmt.{v, w, z} :=
  fun {_ _ _} D {_} R hN => Becoming.Kernel.DissipativeOpen.nat_neutral_pair_invariant D R hN

theorem nat_neutral_pair_invariant_equiv :
    nat_neutral_pair_invariant_wen_stmt.{v, w, z} ↔ nat_neutral_pair_invariant_becoming_stmt.{v, w, z} :=
  ⟨fun hWen X U Y D Allowed R hN x hx y ⟨u0, hSt⟩ =>
    (dle_iff_le _ R).mp (hWen X U Y D.step D.out (fun z => dnOfNat (D.storage z))
      (fun u y => dnOfNat (D.inRate u y)) (fun u y => dnOfNat (D.outRate u y))
      (natDissToWen D) Allowed (dnOfNat R) (fun z u ha => (dle_iff_le _ _).mpr (hN z u ha))
      x ((dle_iff_le _ _).mpr hx) y (DaoliKernelExport.Exists.mk u0 ((dand_iff_and _ _).mpr hSt))),
   fun hBec _X _U _Y st ot sg ir orr hD _Allowed R hN x hx y hRel =>
    let D := mkNatDiss st ot sg ir orr hD
    let ⟨u0, hSt⟩ := (dexists_iff_exists _).mp hRel
    (dle_iff_le_dn _ R).mpr (hBec D (natOfDn R) (fun z u ha => natLe_of_dnatLe (hN z u ha))
      x (natLe_of_dnatLe hx) y ⟨u0, (dand_iff_and _ _).mp hSt⟩)⟩

-- ============================================================================
-- 5. Section 4: Networks, Coupled Pairs & Stretch Balance (6 theorems)
-- ============================================================================

-- (18) Network.pooled_le
def Network_pooled_le_wen_stmt : Prop :=
  ∀ (V : Type u) (z0 : V) (ad : V → V → V) (le0 : V → V → Prop)
    (_hr : ∀ a, le0 a a) (_ht : ∀ a b c, le0 a b → le0 b c → le0 a c)
    (_hza : ∀ a, DEq.{u + 1} V (ad z0 a) a) (_haz : ∀ a, DEq.{u + 1} V (ad a z0) a)
    (_ha : ∀ a b c d, le0 a b → le0 c d → le0 (ad a c) (ad b d))
    (_hI : Interchange.{u} V ad)
    (ι : Type q) (X : Type v) (U : Type w)
    (nodes : DaoliKernelExport.List.{q} ι) (st : X → U → X → Prop)
    (sg : ι → X → V) (ir orr : ι → X → U → V),
    (∀ j, Mem.{q} ι j nodes → ∀ x u0 x', st x u0 x' → le0 (ad (sg j x') (orr j x u0)) (ad (sg j x) (ir j x u0))) →
    ∀ x x' u0, st x u0 x' →
      le0 (ad (scaleSum.{u, q} V z0 ad ι nodes (fun j => sg j x')) (scaleSum.{u, q} V z0 ad ι nodes (fun j => orr j x u0)))
          (ad (scaleSum.{u, q} V z0 ad ι nodes (fun j => sg j x)) (scaleSum.{u, q} V z0 ad ι nodes (fun j => ir j x u0)))

def Network_pooled_le_becoming_stmt : Prop :=
  ∀ {V : Type u} {M : Becoming.Kernel.DissipativeOpen.OrderedScale V}
    {ι : Type q} {X : Type v} {U : Type w}
    (N : Becoming.Kernel.DissipativeOpen.Network V M ι X U),
    Becoming.Kernel.DissipativeOpen.Interchange M →
    ∀ {x x' : X} {u0 : U}, N.step x u0 x' →
      M.le (M.add (M.sum N.nodes (fun j => N.storage j x')) (M.sum N.nodes (fun j => N.outRate j x u0)))
           (M.add (M.sum N.nodes (fun j => N.storage j x)) (M.sum N.nodes (fun j => N.inRate j x u0)))

theorem Network_pooled_le_wen_witness : Network_pooled_le_wen_stmt.{u, v, w, q} :=
  @DaoliKernelExport.Network.pooled_le.{u, q, v, w}

theorem Network_pooled_le_becoming_witness : Network_pooled_le_becoming_stmt.{u, v, w, q} :=
  fun {_ _ _ _ _} N hI {_ _ _} h => Becoming.Kernel.DissipativeOpen.Network.pooled_le N hI h

theorem Network_pooled_le_equiv :
    Network_pooled_le_wen_stmt.{u, v, w, q} ↔ Network_pooled_le_becoming_stmt.{u, v, w, q} :=
  ⟨fun hWen V M ι X U N hI x x' u0 hS => by
    have h0 := hWen V M.zero M.add M.le M.le_refl (fun _ _ _ h1 h2 => M.le_trans h1 h2)
      (fun a => (deq_iff_eq _ _).mpr (M.zero_add a))
      (fun a => (deq_iff_eq _ _).mpr (M.add_zero a))
      (fun _ _ _ _ h1 h2 => M.add_le_add h1 h2)
      (fun a b c d => (deq_iff_eq _ _).mpr (hI a b c d))
      ι X U (leanToList N.nodes) N.step N.storage N.inRate N.outRate
      (fun j hj => N.dissipative j ((mem_leanToList_iff j N.nodes).mp hj))
      x x' u0 hS
    rw [scaleSum_leanToList M _ N.nodes, scaleSum_leanToList M _ N.nodes,
        scaleSum_leanToList M _ N.nodes, scaleSum_leanToList M _ N.nodes] at h0
    exact h0,
   fun hBec V z0 ad le0 hr ht hza haz ha hI ι X U nodes st sg ir orr hNetDiss x x' u0 hS => by
    let M := mkScale z0 ad le0 hr ht hza haz ha
    let N : Becoming.Kernel.DissipativeOpen.Network V M ι X U :=
      { nodes := listToLean nodes
        step := st
        storage := sg
        inRate := ir
        outRate := orr
        dissipative := fun j hj => hNetDiss j ((mem_listToLean_iff j nodes).mpr hj) }
    have h0 := hBec N (fun a b c d => (deq_iff_eq _ _).mp (hI a b c d)) hS
    rw [← scaleSum_listToLean z0 ad M rfl rfl _ nodes, ← scaleSum_listToLean z0 ad M rfl rfl _ nodes,
        ← scaleSum_listToLean z0 ad M rfl rfl _ nodes, ← scaleSum_listToLean z0 ad M rfl rfl _ nodes] at h0
    exact h0⟩

-- (19) coupledScalePair_le
def coupledScalePair_le_wen_stmt : Prop :=
  ∀ (V : Type u) (z0 : V) (ad : V → V → V) (le0 : V → V → Prop)
    (_hr : ∀ a, le0 a a) (_ht : ∀ a b c, le0 a b → le0 b c → le0 a c)
    (_hza : ∀ a, DEq.{u + 1} V (ad z0 a) a) (_haz : ∀ a, DEq.{u + 1} V (ad a z0) a)
    (_ha : ∀ a b c d, le0 a b → le0 c d → le0 (ad a c) (ad b d))
    (_hI : Interchange.{u} V ad)
    (X₁ : Type v₁) (U₁ : Type w₁) (Y₁ : Type z₁)
    (X₂ : Type v₂) (U₂ : Type w₂) (Y₂ : Type z₂)
    (st1 : X₁ → U₁ → X₁ → Prop) (ot1 : X₁ → U₁ → Y₁) (sg1 : X₁ → V) (ir1 orr1 : U₁ → Y₁ → V)
    (st2 : X₂ → U₂ → X₂ → Prop) (ot2 : X₂ → U₂ → Y₂) (sg2 : X₂ → V) (ir2 orr2 : U₂ → Y₂ → V),
    IsDissipative.{u, v₁, w₁, z₁} V ad le0 X₁ U₁ Y₁ st1 ot1 sg1 ir1 orr1 →
    IsDissipative.{u, v₂, w₂, z₂} V ad le0 X₂ U₂ Y₂ st2 ot2 sg2 ir2 orr2 →
    ∀ x1 x1' u1 x2 x2' u2, st1 x1 u1 x1' → st2 x2 u2 x2' →
      le0 (ad (ad (sg1 x1') (sg2 x2')) (ad (orr1 u1 (ot1 x1 u1)) (orr2 u2 (ot2 x2 u2))))
          (ad (ad (sg1 x1) (sg2 x2)) (ad (ir1 u1 (ot1 x1 u1)) (ir2 u2 (ot2 x2 u2))))

def coupledScalePair_le_becoming_stmt : Prop :=
  ∀ {V : Type u} {M : Becoming.Kernel.DissipativeOpen.OrderedScale V},
    Becoming.Kernel.DissipativeOpen.Interchange M →
    ∀ {X₁ : Type v₁} {U₁ : Type w₁} {Y₁ : Type z₁}
      {X₂ : Type v₂} {U₂ : Type w₂} {Y₂ : Type z₂}
      (D₁ : Becoming.Kernel.DissipativeOpen.DiscreteDissipative V M X₁ U₁ Y₁)
      (D₂ : Becoming.Kernel.DissipativeOpen.DiscreteDissipative V M X₂ U₂ Y₂)
      {p p' : X₁ × X₂} {u0 : U₁ × U₂},
      D₁.step p.1 u0.1 p'.1 ∧ D₂.step p.2 u0.2 p'.2 →
      M.le (M.add (M.add (D₁.storage p'.1) (D₂.storage p'.2))
              (M.add (D₁.outRate u0.1 (D₁.out p.1 u0.1)) (D₂.outRate u0.2 (D₂.out p.2 u0.2))))
           (M.add (M.add (D₁.storage p.1) (D₂.storage p.2))
              (M.add (D₁.inRate u0.1 (D₁.out p.1 u0.1)) (D₂.inRate u0.2 (D₂.out p.2 u0.2))))

theorem coupledScalePair_le_wen_witness :
    coupledScalePair_le_wen_stmt.{u, v₁, w₁, z₁, v₂, w₂, z₂} :=
  @DaoliKernelExport.coupledScalePair_le.{u, v₁, w₁, z₁, v₂, w₂, z₂}

theorem coupledScalePair_le_becoming_witness :
    coupledScalePair_le_becoming_stmt.{u, v₁, w₁, z₁, v₂, w₂, z₂} :=
  fun {_ _} hI {_ _ _ _ _ _} D₁ D₂ {_ _ _} h =>
    Becoming.Kernel.DissipativeOpen.coupledScalePair_le hI D₁ D₂ h

theorem coupledScalePair_le_equiv :
    coupledScalePair_le_wen_stmt.{u, v₁, w₁, z₁, v₂, w₂, z₂} ↔
      coupledScalePair_le_becoming_stmt.{u, v₁, w₁, z₁, v₂, w₂, z₂} :=
  ⟨fun hWen V M hI X₁ U₁ Y₁ X₂ U₂ Y₂ D₁ D₂ p p' u0 ⟨hs1, hs2⟩ =>
    hWen V M.zero M.add M.le M.le_refl (fun _ _ _ h1 h2 => M.le_trans h1 h2)
      (fun a => (deq_iff_eq _ _).mpr (M.zero_add a))
      (fun a => (deq_iff_eq _ _).mpr (M.add_zero a))
      (fun _ _ _ _ h1 h2 => M.add_le_add h1 h2)
      (fun w x y z => (deq_iff_eq _ _).mpr (hI w x y z))
      X₁ U₁ Y₁ X₂ U₂ Y₂ D₁.step D₁.out D₁.storage D₁.inRate D₁.outRate
      D₂.step D₂.out D₂.storage D₂.inRate D₂.outRate D₁.dissipative D₂.dissipative
      p.1 p'.1 u0.1 p.2 p'.2 u0.2 hs1 hs2,
   fun hBec V z0 ad le0 hr ht hza haz ha hI X₁ U₁ Y₁ X₂ U₂ Y₂ st1 ot1 sg1 ir1 orr1 st2 ot2 sg2 ir2 orr2 hD1 hD2 x1 x1' u1 x2 x2' u2 hs1 hs2 =>
    let M := mkScale z0 ad le0 hr ht hza haz ha
    let D₁ := mkDiss M st1 ot1 sg1 ir1 orr1 hD1
    let D₂ := mkDiss M st2 ot2 sg2 ir2 orr2 hD2
    @hBec V M (fun w x y z => (deq_iff_eq _ _).mp (hI w x y z)) X₁ U₁ Y₁ X₂ U₂ Y₂ D₁ D₂ (x1, x2) (x1', x2') (u1, u2) ⟨hs1, hs2⟩⟩

-- (20) cyclic_pair_dissipative_invariant
def cyclic_pair_dissipative_invariant_wen_stmt : Prop :=
  ∀ (X₁ : Type v₁) (U₁ : Type w₁) (Y₁ : Type z₁)
    (X₂ : Type v₂) (U₂ : Type w₂) (Y₂ : Type z₂)
    (st1 : X₁ → U₁ → X₁ → Prop) (ot1 : X₁ → U₁ → Y₁) (sg1 : X₁ → DNat) (ir1 orr1 : U₁ → Y₁ → DNat)
    (st2 : X₂ → U₂ → X₂ → Prop) (ot2 : X₂ → U₂ → Y₂) (sg2 : X₂ → DNat) (ir2 orr2 : U₂ → Y₂ → DNat),
    IsDissipative.{0, v₁, w₁, z₁} DNat dadd Le X₁ U₁ Y₁ st1 ot1 sg1 ir1 orr1 →
    IsDissipative.{0, v₂, w₂, z₂} DNat dadd Le X₂ U₂ Y₂ st2 ot2 sg2 ir2 orr2 →
    ∀ (Allowed : DaoliKernelExport.Prod.{v₁, v₂} X₁ X₂ → DaoliKernelExport.Prod.{w₁, w₂} U₁ U₂ → Prop) (R : DNat),
      (∀ x1 x2 u1 u2, Allowed (DaoliKernelExport.Prod.mk x1 x2) (DaoliKernelExport.Prod.mk u1 u2) →
        Le (dadd (ir1 u1 (ot1 x1 u1)) (ir2 u2 (ot2 x2 u2))) (dadd (orr1 u1 (ot1 x1 u1)) (orr2 u2 (ot2 x2 u2)))) →
      DAnd
        (∀ p : DaoliKernelExport.Prod.{v₁, v₂} X₁ X₂,
          Le (dadd (sg1 (DaoliKernelExport.Prod.fst.{v₁, v₂} X₁ X₂ p)) (sg2 (DaoliKernelExport.Prod.snd.{v₁, v₂} X₁ X₂ p))) R →
          Box.{max v₁ v₂} (DaoliKernelExport.Prod.{v₁, v₂} X₁ X₂)
            (StepRel.{max v₁ v₂, max w₁ w₂} (DaoliKernelExport.Prod.{v₁, v₂} X₁ X₂) (DaoliKernelExport.Prod.{w₁, w₂} U₁ U₂)
              (dd_proc.{max v₁ v₂, max w₁ w₂} (DaoliKernelExport.Prod.{v₁, v₂} X₁ X₂) (DaoliKernelExport.Prod.{w₁, w₂} U₁ U₂)
                (fun p0 u0 p1 => DAnd (st1 (DaoliKernelExport.Prod.fst.{v₁, v₂} X₁ X₂ p0) (DaoliKernelExport.Prod.fst.{w₁, w₂} U₁ U₂ u0) (DaoliKernelExport.Prod.fst.{v₁, v₂} X₁ X₂ p1))
                                      (st2 (DaoliKernelExport.Prod.snd.{v₁, v₂} X₁ X₂ p0) (DaoliKernelExport.Prod.snd.{w₁, w₂} U₁ U₂ u0) (DaoliKernelExport.Prod.snd.{v₁, v₂} X₁ X₂ p1)))
                Allowed))
            (fun p0 => Le (dadd (sg1 (DaoliKernelExport.Prod.fst.{v₁, v₂} X₁ X₂ p0)) (sg2 (DaoliKernelExport.Prod.snd.{v₁, v₂} X₁ X₂ p0))) R) p)
        (DAnd
          (∀ x1 x2, Le (dadd (sg1 x1) (sg2 x2)) R →
            Gfp.{max v₁ v₂} (DaoliKernelExport.Prod.{v₁, v₂} X₁ X₂)
              (guardBoxOp.{max v₁ v₂} (DaoliKernelExport.Prod.{v₁, v₂} X₁ X₂)
                (StepRel.{max v₁ v₂, max w₁ w₂} (DaoliKernelExport.Prod.{v₁, v₂} X₁ X₂) (DaoliKernelExport.Prod.{w₁, w₂} U₁ U₂)
                  (dd_proc.{max v₁ v₂, max w₁ w₂} (DaoliKernelExport.Prod.{v₁, v₂} X₁ X₂) (DaoliKernelExport.Prod.{w₁, w₂} U₁ U₂)
                    (fun p0 u0 p1 => DAnd (st1 (DaoliKernelExport.Prod.fst.{v₁, v₂} X₁ X₂ p0) (DaoliKernelExport.Prod.fst.{w₁, w₂} U₁ U₂ u0) (DaoliKernelExport.Prod.fst.{v₁, v₂} X₁ X₂ p1))
                                          (st2 (DaoliKernelExport.Prod.snd.{v₁, v₂} X₁ X₂ p0) (DaoliKernelExport.Prod.snd.{w₁, w₂} U₁ U₂ u0) (DaoliKernelExport.Prod.snd.{v₁, v₂} X₁ X₂ p1)))
                    Allowed))
                (fun p0 => Le (dadd (sg1 (DaoliKernelExport.Prod.fst.{v₁, v₂} X₁ X₂ p0)) (sg2 (DaoliKernelExport.Prod.snd.{v₁, v₂} X₁ X₂ p0))) R))
              (DaoliKernelExport.Prod.mk x1 x2))
          (∀ x1 x2 x1' x2' us, Le (dadd (sg1 x1) (sg2 x2)) R →
            Trace.{max v₁ v₂, max w₁ w₂} (DaoliKernelExport.Prod.{v₁, v₂} X₁ X₂) (DaoliKernelExport.Prod.{w₁, w₂} U₁ U₂)
              (dd_proc.{max v₁ v₂, max w₁ w₂} (DaoliKernelExport.Prod.{v₁, v₂} X₁ X₂) (DaoliKernelExport.Prod.{w₁, w₂} U₁ U₂)
                (fun p0 u0 p1 => DAnd (st1 (DaoliKernelExport.Prod.fst.{v₁, v₂} X₁ X₂ p0) (DaoliKernelExport.Prod.fst.{w₁, w₂} U₁ U₂ u0) (DaoliKernelExport.Prod.fst.{v₁, v₂} X₁ X₂ p1))
                                      (st2 (DaoliKernelExport.Prod.snd.{v₁, v₂} X₁ X₂ p0) (DaoliKernelExport.Prod.snd.{w₁, w₂} U₁ U₂ u0) (DaoliKernelExport.Prod.snd.{v₁, v₂} X₁ X₂ p1)))
                Allowed)
              (DaoliKernelExport.Prod.mk x1 x2) us (DaoliKernelExport.Prod.mk x1' x2') →
            Le (dadd (sg1 x1') (sg2 x2')) R))

def cyclic_pair_dissipative_invariant_becoming_stmt : Prop :=
  ∀ {X₁ : Type v₁} {U₁ : Type w₁} {Y₁ : Type z₁}
    {X₂ : Type v₂} {U₂ : Type w₂} {Y₂ : Type z₂}
    (D₁ : Becoming.Kernel.DissipativeOpen.DiscreteDissipative Nat Becoming.Kernel.DissipativeOpen.natOrderedScale X₁ U₁ Y₁)
    (D₂ : Becoming.Kernel.DissipativeOpen.DiscreteDissipative Nat Becoming.Kernel.DissipativeOpen.natOrderedScale X₂ U₂ Y₂)
    (Allowed : (X₁ × X₂) → (U₁ × U₂) → Prop) (R : Nat),
    (∀ x₁ x₂ u₁ u₂, Allowed (x₁, x₂) (u₁, u₂) →
      D₁.inRate u₁ (D₁.out x₁ u₁) + D₂.inRate u₂ (D₂.out x₂ u₂) ≤
      D₁.outRate u₁ (D₁.out x₁ u₁) + D₂.outRate u₂ (D₂.out x₂ u₂)) →
    Becoming.Kernel.Modal.Closed
      ((Becoming.Kernel.DissipativeOpen.coupledPair D₁ D₂).allowedStepRel Allowed)
      (fun p => D₁.storage p.1 + D₂.storage p.2 ≤ R) ∧
    (∀ x₁ x₂, D₁.storage x₁ + D₂.storage x₂ ≤ R →
      Becoming.Kernel.Modal.Gfp
        (Becoming.Kernel.Modal.guardBoxOp
          ((Becoming.Kernel.DissipativeOpen.coupledPair D₁ D₂).allowedStepRel Allowed)
          (fun p => D₁.storage p.1 + D₂.storage p.2 ≤ R)) (x₁, x₂)) ∧
    (∀ x₁ x₂ x₁' x₂' us, D₁.storage x₁ + D₂.storage x₂ ≤ R →
      Generative.Trace ((Becoming.Kernel.DissipativeOpen.coupledPair D₁ D₂).toProcess Allowed)
        (x₁, x₂) us (x₁', x₂') →
      D₁.storage x₁' + D₂.storage x₂' ≤ R)

theorem cyclic_pair_dissipative_invariant_wen_witness :
    cyclic_pair_dissipative_invariant_wen_stmt.{v₁, w₁, z₁, v₂, w₂, z₂} :=
  @DaoliKernelExport.cyclic_pair_dissipative_invariant.{v₁, w₁, z₁, v₂, w₂, z₂}

theorem cyclic_pair_dissipative_invariant_becoming_witness :
    cyclic_pair_dissipative_invariant_becoming_stmt.{v₁, w₁, z₁, v₂, w₂, z₂} :=
  fun {_ _ _ _ _ _} D₁ D₂ Allowed R hN =>
    Becoming.Kernel.DissipativeOpen.cyclic_pair_dissipative_invariant D₁ D₂ Allowed R hN

theorem cyclic_pair_dissipative_invariant_equiv :
    cyclic_pair_dissipative_invariant_wen_stmt.{v₁, w₁, z₁, v₂, w₂, z₂} ↔
      cyclic_pair_dissipative_invariant_becoming_stmt.{v₁, w₁, z₁, v₂, w₂, z₂} := by
  constructor
  · intro hWen X₁ U₁ Y₁ X₂ U₂ Y₂ D₁ D₂ Allowed R hN
    let AllowedW : DaoliKernelExport.Prod.{v₁, v₂} X₁ X₂ → DaoliKernelExport.Prod.{w₁, w₂} U₁ U₂ → Prop :=
      fun p u0 => Allowed (prodToLean p) (prodToLean u0)
    have hN' : ∀ x1 x2 u1 u2, AllowedW (DaoliKernelExport.Prod.mk x1 x2) (DaoliKernelExport.Prod.mk u1 u2) →
        Le (dadd (dnOfNat (D₁.inRate u1 (D₁.out x1 u1))) (dnOfNat (D₂.inRate u2 (D₂.out x2 u2))))
           (dadd (dnOfNat (D₁.outRate u1 (D₁.out x1 u1))) (dnOfNat (D₂.outRate u2 (D₂.out x2 u2)))) :=
      fun x1 x2 u1 u2 ha => (dle_iff_le_dn _ _).mpr (by
        rw [dadd_eq_add, dadd_eq_add, nat_roundtrip, nat_roundtrip, nat_roundtrip, nat_roundtrip]
        exact hN x1 x2 u1 u2 ha)
    have hRaw := (dand_iff_and _ _).mp
      (hWen X₁ U₁ Y₁ X₂ U₂ Y₂ D₁.step D₁.out (fun z => dnOfNat (D₁.storage z))
        (fun u y => dnOfNat (D₁.inRate u y)) (fun u y => dnOfNat (D₁.outRate u y))
        D₂.step D₂.out (fun z => dnOfNat (D₂.storage z))
        (fun u y => dnOfNat (D₂.inRate u y)) (fun u y => dnOfNat (D₂.outRate u y))
        (natDissToWen D₁) (natDissToWen D₂) AllowedW (dnOfNat R) hN')
    have hPair := (dand_iff_and _ _).mp hRaw.2
    refine ⟨?_, ?_, ?_⟩
    · intro p hp q ⟨u0, hSt⟩
      have hp' : Le (dadd (dnOfNat (D₁.storage p.1)) (dnOfNat (D₂.storage p.2))) (dnOfNat R) :=
        (dle_iff_le_dn _ _).mpr (by rw [dadd_eq_add, nat_roundtrip, nat_roundtrip, nat_roundtrip]; exact hp)
      have h0 := natLe_of_dnatLe (hRaw.1 (leanToProd p) hp' (leanToProd q) (DaoliKernelExport.Exists.mk (leanToProd u0)
        ((dand_iff_and _ _).mpr ⟨hSt.1, (dand_iff_and _ _).mpr hSt.2⟩)))
      rw [dadd_eq_add, nat_roundtrip, nat_roundtrip, nat_roundtrip] at h0
      exact h0
    · intro x1 x2 hSub
      have hSub' : Le (dadd (dnOfNat (D₁.storage x1)) (dnOfNat (D₂.storage x2))) (dnOfNat R) :=
        (dle_iff_le_dn _ _).mpr (by rw [dadd_eq_add, nat_roundtrip, nat_roundtrip, nat_roundtrip]; exact hSub)
      have ⟨K, hK⟩ := (dexists_iff_exists _).mp (hPair.1 x1 x2 hSub')
      have ⟨hPF, hKin⟩ := (dand_iff_and _ _).mp hK
      refine ⟨fun p => K (leanToProd p), ?_, hKin⟩
      intro p hp
      have hS := (dand_iff_and _ _).mp (hPF (leanToProd p) hp)
      refine ⟨?_, fun q ⟨u0, hSt⟩ => hS.2 (leanToProd q) (DaoliKernelExport.Exists.mk (leanToProd u0)
        ((dand_iff_and _ _).mpr ⟨hSt.1, (dand_iff_and _ _).mpr hSt.2⟩))⟩
      have h0 := natLe_of_dnatLe hS.1
      rw [dadd_eq_add, nat_roundtrip, nat_roundtrip, nat_roundtrip] at h0
      exact h0
    · intro x1 x2 x1' x2' us hSub hTr
      have hSub' : Le (dadd (dnOfNat (D₁.storage x1)) (dnOfNat (D₂.storage x2))) (dnOfNat R) :=
        (dle_iff_le_dn _ _).mpr (by rw [dadd_eq_add, nat_roundtrip, nat_roundtrip, nat_roundtrip]; exact hSub)
      have hTrP : Trace.{max v₁ v₂, max w₁ w₂} (DaoliKernelExport.Prod.{v₁, v₂} X₁ X₂) (DaoliKernelExport.Prod.{w₁, w₂} U₁ U₂)
          (dd_proc.{max v₁ v₂, max w₁ w₂} (DaoliKernelExport.Prod.{v₁, v₂} X₁ X₂) (DaoliKernelExport.Prod.{w₁, w₂} U₁ U₂)
            (fun p0 u0 p1 => DAnd (D₁.step (DaoliKernelExport.Prod.fst.{v₁, v₂} X₁ X₂ p0) (DaoliKernelExport.Prod.fst.{w₁, w₂} U₁ U₂ u0) (DaoliKernelExport.Prod.fst.{v₁, v₂} X₁ X₂ p1))
                                  (D₂.step (DaoliKernelExport.Prod.snd.{v₁, v₂} X₁ X₂ p0) (DaoliKernelExport.Prod.snd.{w₁, w₂} U₁ U₂ u0) (DaoliKernelExport.Prod.snd.{v₁, v₂} X₁ X₂ p1))) AllowedW)
          (leanToProd (x1, x2)) (listMapOfLean leanToProd us) (leanToProd (x1', x2')) := by
        clear hPair hRaw hWen
        have hGen : ∀ (p q : X₁ × X₂) (ws : _root_.List (U₁ × U₂)),
            Generative.Trace ((Becoming.Kernel.DissipativeOpen.coupledPair D₁ D₂).toProcess Allowed) p ws q →
            Trace.{max v₁ v₂, max w₁ w₂} (DaoliKernelExport.Prod.{v₁, v₂} X₁ X₂) (DaoliKernelExport.Prod.{w₁, w₂} U₁ U₂)
              (dd_proc.{max v₁ v₂, max w₁ w₂} (DaoliKernelExport.Prod.{v₁, v₂} X₁ X₂) (DaoliKernelExport.Prod.{w₁, w₂} U₁ U₂)
                (fun p0 u0 p1 => DAnd (D₁.step (DaoliKernelExport.Prod.fst.{v₁, v₂} X₁ X₂ p0) (DaoliKernelExport.Prod.fst.{w₁, w₂} U₁ U₂ u0) (DaoliKernelExport.Prod.fst.{v₁, v₂} X₁ X₂ p1))
                                      (D₂.step (DaoliKernelExport.Prod.snd.{v₁, v₂} X₁ X₂ p0) (DaoliKernelExport.Prod.snd.{w₁, w₂} U₁ U₂ u0) (DaoliKernelExport.Prod.snd.{v₁, v₂} X₁ X₂ p1))) AllowedW)
              (leanToProd p) (listMapOfLean leanToProd ws) (leanToProd q) := by
          intro p q ws tr
          induction tr with
          | nil s0 => exact Trace.nil (leanToProd s0)
          | cons hSt _ ih =>
            refine Trace.cons _ _ _ _ _ ?_ ih
            exact (dand_iff_and _ _).mpr ⟨hSt.1, (dand_iff_and _ _).mpr hSt.2⟩
        exact hGen (x1, x2) (x1', x2') us hTr
      have h0 := natLe_of_dnatLe (hPair.2 x1 x2 x1' x2' (listMapOfLean leanToProd us) hSub' hTrP)
      rw [dadd_eq_add, nat_roundtrip, nat_roundtrip, nat_roundtrip] at h0
      exact h0
  · intro hBec X₁ U₁ Y₁ X₂ U₂ Y₂ st1 ot1 sg1 ir1 orr1 st2 ot2 sg2 ir2 orr2 hD1 hD2 Allowed R hN
    let D₁ := mkNatDiss st1 ot1 sg1 ir1 orr1 hD1
    let D₂ := mkNatDiss st2 ot2 sg2 ir2 orr2 hD2
    let AllowedL : (X₁ × X₂) → (U₁ × U₂) → Prop := fun p u0 => Allowed (leanToProd p) (leanToProd u0)
    have hN' : ∀ x1 x2 u1 u2, AllowedL (x1, x2) (u1, u2) →
        D₁.inRate u1 (D₁.out x1 u1) + D₂.inRate u2 (D₂.out x2 u2) ≤
        D₁.outRate u1 (D₁.out x1 u1) + D₂.outRate u2 (D₂.out x2 u2) := fun x1 x2 u1 u2 ha => by
      have h0 := natLe_of_dnatLe (hN x1 x2 u1 u2 ha)
      rw [dadd_eq_add, dadd_eq_add] at h0
      exact h0
    have hRaw := hBec D₁ D₂ AllowedL (natOfDn R) hN'
    refine (dand_iff_and _ _).mpr ⟨?_, (dand_iff_and _ _).mpr ⟨?_, ?_⟩⟩
    · intro p hp q hRel
      have ⟨u0, hSt⟩ := (dexists_iff_exists _).mp hRel
      have hP := (dand_iff_and _ _).mp hSt
      have hP2 := (dand_iff_and _ _).mp hP.2
      have hp' : D₁.storage (DaoliKernelExport.Prod.fst.{v₁, v₂} X₁ X₂ p) + D₂.storage (DaoliKernelExport.Prod.snd.{v₁, v₂} X₁ X₂ p) ≤ natOfDn R := by
        dsimp only [D₁, D₂, mkNatDiss]; rw [← dadd_eq_add]; exact natLe_of_dnatLe hp
      exact (dle_iff_le_dn _ _).mpr (by rw [dadd_eq_add]; exact hRaw.1 (prodToLean p) hp' (prodToLean q) ⟨prodToLean u0, hP.1, hP2⟩)
    · intro x1 x2 hSub
      have hSub' : D₁.storage x1 + D₂.storage x2 ≤ natOfDn R := by
        dsimp only [D₁, D₂, mkNatDiss]; rw [← dadd_eq_add]; exact natLe_of_dnatLe hSub
      have ⟨K, hPF, hKin⟩ := hRaw.2.1 x1 x2 hSub'
      refine DaoliKernelExport.Exists.mk (fun p => K (prodToLean p)) ((dand_iff_and _ _).mpr ⟨?_, hKin⟩)
      intro p hp
      have hS := hPF (prodToLean p) hp
      refine (dand_iff_and _ _).mpr ⟨(dle_iff_le_dn _ _).mpr (by rw [dadd_eq_add]; exact hS.1), fun q hRel => ?_⟩
      have ⟨u0, hSt⟩ := (dexists_iff_exists _).mp hRel
      have hP := (dand_iff_and _ _).mp hSt
      exact hS.2 (prodToLean q) ⟨prodToLean u0, hP.1, (dand_iff_and _ _).mp hP.2⟩
    · intro x1 x2 x1' x2' us hSub hTr
      have hSub' : D₁.storage x1 + D₂.storage x2 ≤ natOfDn R := by
        dsimp only [D₁, D₂, mkNatDiss]; rw [← dadd_eq_add]; exact natLe_of_dnatLe hSub
      have hTrL : Generative.Trace ((Becoming.Kernel.DissipativeOpen.coupledPair D₁ D₂).toProcess AllowedL)
          (x1, x2) (listMapToLean prodToLean us) (x1', x2') := by
        clear hRaw hBec
        have hGen : ∀ (p q : DaoliKernelExport.Prod.{v₁, v₂} X₁ X₂) (ws : DaoliKernelExport.List.{max w₁ w₂} (DaoliKernelExport.Prod.{w₁, w₂} U₁ U₂)),
            Trace.{max v₁ v₂, max w₁ w₂} (DaoliKernelExport.Prod.{v₁, v₂} X₁ X₂) (DaoliKernelExport.Prod.{w₁, w₂} U₁ U₂)
              (dd_proc.{max v₁ v₂, max w₁ w₂} (DaoliKernelExport.Prod.{v₁, v₂} X₁ X₂) (DaoliKernelExport.Prod.{w₁, w₂} U₁ U₂)
                (fun p0 u0 p1 => DAnd (st1 (DaoliKernelExport.Prod.fst.{v₁, v₂} X₁ X₂ p0) (DaoliKernelExport.Prod.fst.{w₁, w₂} U₁ U₂ u0) (DaoliKernelExport.Prod.fst.{v₁, v₂} X₁ X₂ p1))
                                      (st2 (DaoliKernelExport.Prod.snd.{v₁, v₂} X₁ X₂ p0) (DaoliKernelExport.Prod.snd.{w₁, w₂} U₁ U₂ u0) (DaoliKernelExport.Prod.snd.{v₁, v₂} X₁ X₂ p1))) Allowed) p ws q →
            Generative.Trace ((Becoming.Kernel.DissipativeOpen.coupledPair D₁ D₂).toProcess AllowedL)
              (prodToLean p) (listMapToLean prodToLean ws) (prodToLean q) := by
          intro p q ws tr
          induction tr with
          | nil s0 => exact .nil (prodToLean s0)
          | cons _ _ _ _ _ hSt _ ih =>
            have hP := (dand_iff_and _ _).mp hSt
            refine .cons ?_ ih
            exact ⟨hP.1, (dand_iff_and _ _).mp hP.2⟩
        exact hGen (DaoliKernelExport.Prod.mk x1 x2) (DaoliKernelExport.Prod.mk x1' x2') us hTr
      exact (dle_iff_le_dn _ _).mpr (by rw [dadd_eq_add]; exact hRaw.2.2 x1 x2 x1' x2' (listMapToLean prodToLean us) hSub' hTrL)

-- (21) cyclic_scale_pair_dissipative_invariant
def cyclic_scale_pair_dissipative_invariant_wen_stmt : Prop :=
  ∀ (V : Type u) (z0 : V) (ad : V → V → V) (le0 : V → V → Prop)
    (_hr : ∀ a, le0 a a) (_ht : ∀ a b c, le0 a b → le0 b c → le0 a c)
    (_hza : ∀ a, DEq.{u + 1} V (ad z0 a) a) (_haz : ∀ a, DEq.{u + 1} V (ad a z0) a)
    (_ha : ∀ a b c d, le0 a b → le0 c d → le0 (ad a c) (ad b d))
    (_hI : Interchange.{u} V ad) (_hC : RightCancellative.{u} V ad le0)
    (X₁ : Type v₁) (U₁ : Type w₁) (Y₁ : Type z₁)
    (X₂ : Type v₂) (U₂ : Type w₂) (Y₂ : Type z₂)
    (st1 : X₁ → U₁ → X₁ → Prop) (ot1 : X₁ → U₁ → Y₁) (sg1 : X₁ → V) (ir1 orr1 : U₁ → Y₁ → V)
    (st2 : X₂ → U₂ → X₂ → Prop) (ot2 : X₂ → U₂ → Y₂) (sg2 : X₂ → V) (ir2 orr2 : U₂ → Y₂ → V),
    IsDissipative.{u, v₁, w₁, z₁} V ad le0 X₁ U₁ Y₁ st1 ot1 sg1 ir1 orr1 →
    IsDissipative.{u, v₂, w₂, z₂} V ad le0 X₂ U₂ Y₂ st2 ot2 sg2 ir2 orr2 →
    ∀ (Allowed : DaoliKernelExport.Prod.{v₁, v₂} X₁ X₂ → DaoliKernelExport.Prod.{w₁, w₂} U₁ U₂ → Prop) (R : V),
      (∀ x1 x2 u1 u2, Allowed (DaoliKernelExport.Prod.mk x1 x2) (DaoliKernelExport.Prod.mk u1 u2) →
        le0 (ad (ir1 u1 (ot1 x1 u1)) (ir2 u2 (ot2 x2 u2))) (ad (orr1 u1 (ot1 x1 u1)) (orr2 u2 (ot2 x2 u2)))) →
      DAnd
        (∀ p : DaoliKernelExport.Prod.{v₁, v₂} X₁ X₂,
          le0 (ad (sg1 (DaoliKernelExport.Prod.fst.{v₁, v₂} X₁ X₂ p)) (sg2 (DaoliKernelExport.Prod.snd.{v₁, v₂} X₁ X₂ p))) R →
          Box.{max v₁ v₂} (DaoliKernelExport.Prod.{v₁, v₂} X₁ X₂)
            (StepRel.{max v₁ v₂, max w₁ w₂} (DaoliKernelExport.Prod.{v₁, v₂} X₁ X₂) (DaoliKernelExport.Prod.{w₁, w₂} U₁ U₂)
              (dd_proc.{max v₁ v₂, max w₁ w₂} (DaoliKernelExport.Prod.{v₁, v₂} X₁ X₂) (DaoliKernelExport.Prod.{w₁, w₂} U₁ U₂)
                (fun p0 u0 p1 => DAnd (st1 (DaoliKernelExport.Prod.fst.{v₁, v₂} X₁ X₂ p0) (DaoliKernelExport.Prod.fst.{w₁, w₂} U₁ U₂ u0) (DaoliKernelExport.Prod.fst.{v₁, v₂} X₁ X₂ p1))
                                      (st2 (DaoliKernelExport.Prod.snd.{v₁, v₂} X₁ X₂ p0) (DaoliKernelExport.Prod.snd.{w₁, w₂} U₁ U₂ u0) (DaoliKernelExport.Prod.snd.{v₁, v₂} X₁ X₂ p1)))
                Allowed))
            (fun p0 => le0 (ad (sg1 (DaoliKernelExport.Prod.fst.{v₁, v₂} X₁ X₂ p0)) (sg2 (DaoliKernelExport.Prod.snd.{v₁, v₂} X₁ X₂ p0))) R) p)
        (DAnd
          (∀ x1 x2, le0 (ad (sg1 x1) (sg2 x2)) R →
            Gfp.{max v₁ v₂} (DaoliKernelExport.Prod.{v₁, v₂} X₁ X₂)
              (guardBoxOp.{max v₁ v₂} (DaoliKernelExport.Prod.{v₁, v₂} X₁ X₂)
                (StepRel.{max v₁ v₂, max w₁ w₂} (DaoliKernelExport.Prod.{v₁, v₂} X₁ X₂) (DaoliKernelExport.Prod.{w₁, w₂} U₁ U₂)
                  (dd_proc.{max v₁ v₂, max w₁ w₂} (DaoliKernelExport.Prod.{v₁, v₂} X₁ X₂) (DaoliKernelExport.Prod.{w₁, w₂} U₁ U₂)
                    (fun p0 u0 p1 => DAnd (st1 (DaoliKernelExport.Prod.fst.{v₁, v₂} X₁ X₂ p0) (DaoliKernelExport.Prod.fst.{w₁, w₂} U₁ U₂ u0) (DaoliKernelExport.Prod.fst.{v₁, v₂} X₁ X₂ p1))
                                          (st2 (DaoliKernelExport.Prod.snd.{v₁, v₂} X₁ X₂ p0) (DaoliKernelExport.Prod.snd.{w₁, w₂} U₁ U₂ u0) (DaoliKernelExport.Prod.snd.{v₁, v₂} X₁ X₂ p1)))
                    Allowed))
                (fun p0 => le0 (ad (sg1 (DaoliKernelExport.Prod.fst.{v₁, v₂} X₁ X₂ p0)) (sg2 (DaoliKernelExport.Prod.snd.{v₁, v₂} X₁ X₂ p0))) R))
              (DaoliKernelExport.Prod.mk x1 x2))
          (∀ x1 x2 x1' x2' us, le0 (ad (sg1 x1) (sg2 x2)) R →
            Trace.{max v₁ v₂, max w₁ w₂} (DaoliKernelExport.Prod.{v₁, v₂} X₁ X₂) (DaoliKernelExport.Prod.{w₁, w₂} U₁ U₂)
              (dd_proc.{max v₁ v₂, max w₁ w₂} (DaoliKernelExport.Prod.{v₁, v₂} X₁ X₂) (DaoliKernelExport.Prod.{w₁, w₂} U₁ U₂)
                (fun p0 u0 p1 => DAnd (st1 (DaoliKernelExport.Prod.fst.{v₁, v₂} X₁ X₂ p0) (DaoliKernelExport.Prod.fst.{w₁, w₂} U₁ U₂ u0) (DaoliKernelExport.Prod.fst.{v₁, v₂} X₁ X₂ p1))
                                      (st2 (DaoliKernelExport.Prod.snd.{v₁, v₂} X₁ X₂ p0) (DaoliKernelExport.Prod.snd.{w₁, w₂} U₁ U₂ u0) (DaoliKernelExport.Prod.snd.{v₁, v₂} X₁ X₂ p1)))
                Allowed)
              (DaoliKernelExport.Prod.mk x1 x2) us (DaoliKernelExport.Prod.mk x1' x2') →
            le0 (ad (sg1 x1') (sg2 x2')) R))

def cyclic_scale_pair_dissipative_invariant_becoming_stmt : Prop :=
  ∀ {V : Type u} {M : Becoming.Kernel.DissipativeOpen.OrderedScale V}
    (hI : Becoming.Kernel.DissipativeOpen.Interchange M)
    (_hCancel : Becoming.Kernel.DissipativeOpen.RightCancellative M)
    {X₁ : Type v₁} {U₁ : Type w₁} {Y₁ : Type z₁}
    {X₂ : Type v₂} {U₂ : Type w₂} {Y₂ : Type z₂}
    (D₁ : Becoming.Kernel.DissipativeOpen.DiscreteDissipative V M X₁ U₁ Y₁)
    (D₂ : Becoming.Kernel.DissipativeOpen.DiscreteDissipative V M X₂ U₂ Y₂)
    (Allowed : (X₁ × X₂) → (U₁ × U₂) → Prop) (R : V),
    (∀ x₁ x₂ u₁ u₂, Allowed (x₁, x₂) (u₁, u₂) →
      M.le (M.add (D₁.inRate u₁ (D₁.out x₁ u₁)) (D₂.inRate u₂ (D₂.out x₂ u₂)))
           (M.add (D₁.outRate u₁ (D₁.out x₁ u₁)) (D₂.outRate u₂ (D₂.out x₂ u₂)))) →
    Becoming.Kernel.Modal.Closed
      ((Becoming.Kernel.DissipativeOpen.coupledScalePair hI D₁ D₂).allowedStepRel Allowed)
      (fun p => M.le (M.add (D₁.storage p.1) (D₂.storage p.2)) R) ∧
    (∀ x₁ x₂, M.le (M.add (D₁.storage x₁) (D₂.storage x₂)) R →
      Becoming.Kernel.Modal.Gfp
        (Becoming.Kernel.Modal.guardBoxOp
          ((Becoming.Kernel.DissipativeOpen.coupledScalePair hI D₁ D₂).allowedStepRel Allowed)
          (fun p => M.le (M.add (D₁.storage p.1) (D₂.storage p.2)) R)) (x₁, x₂)) ∧
    (∀ x₁ x₂ x₁' x₂' us, M.le (M.add (D₁.storage x₁) (D₂.storage x₂)) R →
      Generative.Trace ((Becoming.Kernel.DissipativeOpen.coupledScalePair hI D₁ D₂).toProcess Allowed)
        (x₁, x₂) us (x₁', x₂') →
      M.le (M.add (D₁.storage x₁') (D₂.storage x₂')) R)

theorem cyclic_scale_pair_dissipative_invariant_wen_witness :
    cyclic_scale_pair_dissipative_invariant_wen_stmt.{u, v₁, w₁, z₁, v₂, w₂, z₂} :=
  @DaoliKernelExport.cyclic_scale_pair_dissipative_invariant.{u, v₁, w₁, z₁, v₂, w₂, z₂}

theorem cyclic_scale_pair_dissipative_invariant_becoming_witness :
    cyclic_scale_pair_dissipative_invariant_becoming_stmt.{u, v₁, w₁, z₁, v₂, w₂, z₂} :=
  fun {_ _} hI hC {_ _ _ _ _ _} D₁ D₂ Allowed R hN =>
    Becoming.Kernel.DissipativeOpen.cyclic_scale_pair_dissipative_invariant hI hC D₁ D₂ Allowed R hN

theorem cyclic_scale_pair_dissipative_invariant_equiv :
    cyclic_scale_pair_dissipative_invariant_wen_stmt.{u, v₁, w₁, z₁, v₂, w₂, z₂} ↔
      cyclic_scale_pair_dissipative_invariant_becoming_stmt.{u, v₁, w₁, z₁, v₂, w₂, z₂} := by
  constructor
  · intro hWen V M hI hC X₁ U₁ Y₁ X₂ U₂ Y₂ D₁ D₂ Allowed R hN
    let AllowedW : DaoliKernelExport.Prod.{v₁, v₂} X₁ X₂ → DaoliKernelExport.Prod.{w₁, w₂} U₁ U₂ → Prop :=
      fun p u0 => Allowed (prodToLean p) (prodToLean u0)
    have hRaw := (dand_iff_and _ _).mp (hWen V M.zero M.add M.le M.le_refl
      (fun _ _ _ h1 h2 => M.le_trans h1 h2)
      (fun a => (deq_iff_eq _ _).mpr (M.zero_add a))
      (fun a => (deq_iff_eq _ _).mpr (M.add_zero a))
      (fun _ _ _ _ h1 h2 => M.add_le_add h1 h2)
      (fun a b c d => (deq_iff_eq _ _).mpr (hI a b c d))
      (fun _ _ _ h => hC h)
      X₁ U₁ Y₁ X₂ U₂ Y₂ D₁.step D₁.out D₁.storage D₁.inRate D₁.outRate
      D₂.step D₂.out D₂.storage D₂.inRate D₂.outRate D₁.dissipative D₂.dissipative
      AllowedW R hN)
    have hPair := (dand_iff_and _ _).mp hRaw.2
    refine ⟨?_, ?_, ?_⟩
    · intro p hp q ⟨u0, hSt⟩
      exact hRaw.1 (leanToProd p) hp (leanToProd q) (DaoliKernelExport.Exists.mk (leanToProd u0)
        ((dand_iff_and _ _).mpr ⟨hSt.1, (dand_iff_and _ _).mpr hSt.2⟩))
    · intro x1 x2 hSub
      have ⟨K, hK⟩ := (dexists_iff_exists _).mp (hPair.1 x1 x2 hSub)
      have ⟨hPF, hKin⟩ := (dand_iff_and _ _).mp hK
      refine ⟨fun p => K (leanToProd p), ?_, hKin⟩
      intro p hp
      have hS := (dand_iff_and _ _).mp (hPF (leanToProd p) hp)
      refine ⟨hS.1, fun q ⟨u0, hSt⟩ => hS.2 (leanToProd q) (DaoliKernelExport.Exists.mk (leanToProd u0)
        ((dand_iff_and _ _).mpr ⟨hSt.1, (dand_iff_and _ _).mpr hSt.2⟩))⟩
    · intro x1 x2 x1' x2' us hSub hTr
      refine hPair.2 x1 x2 x1' x2' (listMapOfLean leanToProd us) hSub ?_
      have hTrP : ∀ (p q : X₁ × X₂) (ws : _root_.List (U₁ × U₂)),
          Generative.Trace ((Becoming.Kernel.DissipativeOpen.coupledScalePair hI D₁ D₂).toProcess Allowed) p ws q →
          Trace.{max v₁ v₂, max w₁ w₂} (DaoliKernelExport.Prod.{v₁, v₂} X₁ X₂) (DaoliKernelExport.Prod.{w₁, w₂} U₁ U₂)
            (dd_proc.{max v₁ v₂, max w₁ w₂} (DaoliKernelExport.Prod.{v₁, v₂} X₁ X₂) (DaoliKernelExport.Prod.{w₁, w₂} U₁ U₂)
              (fun p0 u0 p1 => DAnd (D₁.step (DaoliKernelExport.Prod.fst.{v₁, v₂} X₁ X₂ p0) (DaoliKernelExport.Prod.fst.{w₁, w₂} U₁ U₂ u0) (DaoliKernelExport.Prod.fst.{v₁, v₂} X₁ X₂ p1))
                                    (D₂.step (DaoliKernelExport.Prod.snd.{v₁, v₂} X₁ X₂ p0) (DaoliKernelExport.Prod.snd.{w₁, w₂} U₁ U₂ u0) (DaoliKernelExport.Prod.snd.{v₁, v₂} X₁ X₂ p1))) AllowedW)
            (leanToProd p) (listMapOfLean leanToProd ws) (leanToProd q) := by
        intro p q ws tr
        induction tr with
        | nil s0 => exact Trace.nil (leanToProd s0)
        | cons hSt _ ih =>
          refine Trace.cons _ _ _ _ _ ?_ ih
          exact (dand_iff_and _ _).mpr ⟨hSt.1, (dand_iff_and _ _).mpr hSt.2⟩
      exact hTrP (x1, x2) (x1', x2') us hTr
  · intro hBec V z0 ad le0 hr ht hza haz ha hI hC X₁ U₁ Y₁ X₂ U₂ Y₂ st1 ot1 sg1 ir1 orr1 st2 ot2 sg2 ir2 orr2 hD1 hD2 Allowed R hN
    let M := mkScale z0 ad le0 hr ht hza haz ha
    let D₁ := mkDiss M st1 ot1 sg1 ir1 orr1 hD1
    let D₂ := mkDiss M st2 ot2 sg2 ir2 orr2 hD2
    let AllowedL : (X₁ × X₂) → (U₁ × U₂) → Prop := fun p u0 => Allowed (leanToProd p) (leanToProd u0)
    have hIL : Becoming.Kernel.DissipativeOpen.Interchange M := fun a b c d => (deq_iff_eq _ _).mp (hI a b c d)
    have hRaw := hBec hIL (fun {a b c} h => hC a b c h) D₁ D₂ AllowedL R (fun x1 x2 u1 u2 ha0 => hN x1 x2 u1 u2 ha0)
    refine (dand_iff_and _ _).mpr ⟨?_, (dand_iff_and _ _).mpr ⟨?_, ?_⟩⟩
    · intro p hp q hRel
      have ⟨u0, hSt⟩ := (dexists_iff_exists _).mp hRel
      have hP := (dand_iff_and _ _).mp hSt
      exact hRaw.1 (prodToLean p) hp (prodToLean q) ⟨prodToLean u0, hP.1, (dand_iff_and _ _).mp hP.2⟩
    · intro x1 x2 hSub
      have ⟨K, hPF, hKin⟩ := hRaw.2.1 x1 x2 hSub
      refine DaoliKernelExport.Exists.mk (fun p => K (prodToLean p)) ((dand_iff_and _ _).mpr ⟨?_, hKin⟩)
      intro p hp
      have hS := hPF (prodToLean p) hp
      refine (dand_iff_and _ _).mpr ⟨hS.1, fun q hRel => ?_⟩
      have ⟨u0, hSt⟩ := (dexists_iff_exists _).mp hRel
      have hP := (dand_iff_and _ _).mp hSt
      exact hS.2 (prodToLean q) ⟨prodToLean u0, hP.1, (dand_iff_and _ _).mp hP.2⟩
    · intro x1 x2 x1' x2' us hSub hTr
      refine hRaw.2.2 x1 x2 x1' x2' (listMapToLean prodToLean us) hSub ?_
      have hTrL : ∀ (p q : DaoliKernelExport.Prod.{v₁, v₂} X₁ X₂) (ws : DaoliKernelExport.List.{max w₁ w₂} (DaoliKernelExport.Prod.{w₁, w₂} U₁ U₂)),
          Trace.{max v₁ v₂, max w₁ w₂} (DaoliKernelExport.Prod.{v₁, v₂} X₁ X₂) (DaoliKernelExport.Prod.{w₁, w₂} U₁ U₂)
            (dd_proc.{max v₁ v₂, max w₁ w₂} (DaoliKernelExport.Prod.{v₁, v₂} X₁ X₂) (DaoliKernelExport.Prod.{w₁, w₂} U₁ U₂)
              (fun p0 u0 p1 => DAnd (st1 (DaoliKernelExport.Prod.fst.{v₁, v₂} X₁ X₂ p0) (DaoliKernelExport.Prod.fst.{w₁, w₂} U₁ U₂ u0) (DaoliKernelExport.Prod.fst.{v₁, v₂} X₁ X₂ p1))
                                    (st2 (DaoliKernelExport.Prod.snd.{v₁, v₂} X₁ X₂ p0) (DaoliKernelExport.Prod.snd.{w₁, w₂} U₁ U₂ u0) (DaoliKernelExport.Prod.snd.{v₁, v₂} X₁ X₂ p1))) Allowed) p ws q →
          Generative.Trace ((Becoming.Kernel.DissipativeOpen.coupledScalePair hIL D₁ D₂).toProcess AllowedL)
            (prodToLean p) (listMapToLean prodToLean ws) (prodToLean q) := by
        intro p q ws tr
        induction tr with
        | nil s0 => exact .nil (prodToLean s0)
        | cons _ _ _ _ _ hSt _ ih =>
          have hP := (dand_iff_and _ _).mp hSt
          refine .cons ?_ ih
          exact ⟨hP.1, (dand_iff_and _ _).mp hP.2⟩
      exact hTrL (DaoliKernelExport.Prod.mk x1 x2) (DaoliKernelExport.Prod.mk x1' x2') us hTr

-- (22) DiscreteDissipative.stretch_paired_le
def DiscreteDissipative_stretch_paired_le_wen_stmt : Prop :=
  ∀ (V : Type u) (z0 : V) (ad : V → V → V) (le0 : V → V → Prop)
    (_hr : ∀ a, le0 a a) (_ht : ∀ a b c, le0 a b → le0 b c → le0 a c)
    (_hza : ∀ a, DEq.{u + 1} V (ad z0 a) a) (_haz : ∀ a, DEq.{u + 1} V (ad a z0) a)
    (_ha : ∀ a b c d, le0 a b → le0 c d → le0 (ad a c) (ad b d))
    (_hI : Interchange.{u} V ad)
    (X : Type v) (U : Type w) (Y : Type z)
    (st : X → U → X → Prop) (ot : X → U → Y) (sg : X → V) (ir orr : U → Y → V),
    IsDissipative.{u, v, w, z} V ad le0 X U Y st ot sg ir orr →
    ∀ (x : DNat → X) (u0 : DNat → U),
      (∀ t, st (x t) (u0 t) (x (DNat.succ t))) →
      ∀ n S : DNat,
        le0 (ad (sg (x (dadd S n))) (scaleSum.{u, 0} V z0 ad DNat (p2_steps S n) (fun t => orr (u0 t) (ot (x t) (u0 t)))))
            (ad (sg (x S)) (scaleSum.{u, 0} V z0 ad DNat (p2_steps S n) (fun t => ir (u0 t) (ot (x t) (u0 t)))))

def DiscreteDissipative_stretch_paired_le_becoming_stmt : Prop :=
  ∀ {V : Type u} {M : Becoming.Kernel.DissipativeOpen.OrderedScale V},
    Becoming.Kernel.DissipativeOpen.Interchange M →
    ∀ {X : Type v} {U : Type w} {Y : Type z}
      (D : Becoming.Kernel.DissipativeOpen.DiscreteDissipative V M X U Y)
      (x : Nat → X) (u0 : Nat → U),
      (∀ t, D.step (x t) (u0 t) (x (t + 1))) →
      ∀ n S : Nat,
        M.le (M.add (D.storage (x (S + n))) (M.sum (Becoming.steps S n) (fun t => D.outRate (u0 t) (D.out (x t) (u0 t)))))
             (M.add (D.storage (x S)) (M.sum (Becoming.steps S n) (fun t => D.inRate (u0 t) (D.out (x t) (u0 t)))))

theorem DiscreteDissipative_stretch_paired_le_wen_witness :
    DiscreteDissipative_stretch_paired_le_wen_stmt.{u, v, w, z} :=
  @DaoliKernelExport.DiscreteDissipative.stretch_paired_le.{u, v, w, z}

theorem DiscreteDissipative_stretch_paired_le_becoming_witness :
    DiscreteDissipative_stretch_paired_le_becoming_stmt.{u, v, w, z} :=
  fun {_ _} hI {_ _ _} D x u0 hRun n S =>
    Becoming.Kernel.DissipativeOpen.DiscreteDissipative.stretch_paired_le hI D x u0 hRun n S

theorem DiscreteDissipative_stretch_paired_le_equiv :
    DiscreteDissipative_stretch_paired_le_wen_stmt.{u, v, w, z} ↔
      DiscreteDissipative_stretch_paired_le_becoming_stmt.{u, v, w, z} := by
  constructor
  · intro hWen V M hI X U Y D x u0 hRun n S
    have h0 := hWen V M.zero M.add M.le M.le_refl (fun _ _ _ h1 h2 => M.le_trans h1 h2)
      (fun a => (deq_iff_eq _ _).mpr (M.zero_add a))
      (fun a => (deq_iff_eq _ _).mpr (M.add_zero a))
      (fun _ _ _ _ h1 h2 => M.add_le_add h1 h2)
      (fun a b c d => (deq_iff_eq _ _).mpr (hI a b c d))
      X U Y D.step D.out D.storage D.inRate D.outRate D.dissipative
      (fun t => x (natOfDn t)) (fun t => u0 (natOfDn t))
      (fun t => hRun (natOfDn t)) (dnOfNat n) (dnOfNat S)
    rw [dadd_eq_add, nat_roundtrip, nat_roundtrip] at h0
    rw [scaleSum_steps_dn M.zero M.add (fun t => D.outRate (u0 t) (D.out (x t) (u0 t))) M rfl rfl n S,
        scaleSum_steps_dn M.zero M.add (fun t => D.inRate (u0 t) (D.out (x t) (u0 t))) M rfl rfl n S] at h0
    exact h0
  · intro hBec V z0 ad le0 hr ht hza haz ha hI X U Y st ot sg ir orr hD x u0 hRun n S
    let M := mkScale z0 ad le0 hr ht hza haz ha
    let D := mkDiss M st ot sg ir orr hD
    have h0 := hBec (fun a b c d => (deq_iff_eq _ _).mp (hI a b c d)) D
      (fun t => x (dnOfNat t)) (fun t => u0 (dnOfNat t))
      (fun t => hRun (dnOfNat t)) (natOfDn n) (natOfDn S)
    have hSumOut := scaleSum_steps_nat M (fun t => orr (u0 t) (ot (x t) (u0 t))) (natOfDn n) (natOfDn S)
    have hSumIn := scaleSum_steps_nat M (fun t => ir (u0 t) (ot (x t) (u0 t))) (natOfDn n) (natOfDn S)
    rw [dnat_roundtrip, dnat_roundtrip] at hSumOut hSumIn
    dsimp only [D, mkDiss] at h0
    rw [← hSumOut, ← hSumIn] at h0
    change le0 (ad (sg (x (dnOfNat (natOfDn S + natOfDn n)))) _) (ad (sg (x (dnOfNat (natOfDn S)))) _) at h0
    have hSumIdx : dnOfNat (natOfDn S + natOfDn n) = dadd S n :=
      natOfDn_inj ((nat_roundtrip _).trans (dadd_eq_add S n).symm)
    rw [hSumIdx, dnat_roundtrip] at h0
    exact h0

-- (23) nat_stretch_balance
def nat_stretch_balance_wen_stmt : Prop :=
  ∀ (X : Type v) (U : Type w) (Y : Type z)
    (st : X → U → X → Prop) (ot : X → U → Y) (sg : X → DNat) (ir orr : U → Y → DNat),
    IsDissipative.{0, v, w, z} DNat dadd Le X U Y st ot sg ir orr →
    ∀ (x : DNat → X) (u0 : DNat → U),
      (∀ t, st (x t) (u0 t) (x (DNat.succ t))) →
      ∀ n S : DNat,
        Le (dadd (sg (x (dadd S n))) (scaleSum.{0, 0} DNat DNat.zero dadd DNat (p2_steps S n) (fun t => orr (u0 t) (ot (x t) (u0 t)))))
           (dadd (sg (x S)) (scaleSum.{0, 0} DNat DNat.zero dadd DNat (p2_steps S n) (fun t => ir (u0 t) (ot (x t) (u0 t)))))

def nat_stretch_balance_becoming_stmt : Prop :=
  ∀ {X : Type v} {U : Type w} {Y : Type z}
    (D : Becoming.Kernel.DissipativeOpen.DiscreteDissipative Nat Becoming.Kernel.DissipativeOpen.natOrderedScale X U Y)
    (x : Nat → X) (u0 : Nat → U),
    (∀ t, D.step (x t) (u0 t) (x (t + 1))) →
    ∀ S n : Nat,
      D.storage (x (S + n)) + Becoming.total (Becoming.steps S n) (fun t => D.outRate (u0 t) (D.out (x t) (u0 t))) ≤
      D.storage (x S) + Becoming.total (Becoming.steps S n) (fun t => D.inRate (u0 t) (D.out (x t) (u0 t)))

theorem nat_stretch_balance_wen_witness : nat_stretch_balance_wen_stmt.{v, w, z} :=
  @DaoliKernelExport.nat_stretch_balance.{v, w, z}

theorem nat_stretch_balance_becoming_witness : nat_stretch_balance_becoming_stmt.{v, w, z} :=
  fun {_ _ _} D x u0 hRun S n => Becoming.Kernel.DissipativeOpen.nat_stretch_balance D x u0 hRun S n

theorem nat_stretch_balance_equiv :
    nat_stretch_balance_wen_stmt.{v, w, z} ↔ nat_stretch_balance_becoming_stmt.{v, w, z} := by
  constructor
  · intro hWen X U Y D x u0 hRun S n
    have h0 := natLe_of_dnatLe (hWen X U Y D.step D.out (fun z => dnOfNat (D.storage z))
      (fun u y => dnOfNat (D.inRate u y)) (fun u y => dnOfNat (D.outRate u y))
      (natDissToWen D) (fun t => x (natOfDn t)) (fun t => u0 (natOfDn t))
      (fun t => hRun (natOfDn t)) (dnOfNat n) (dnOfNat S))
    rw [dadd_eq_add, dadd_eq_add, dadd_eq_add, nat_roundtrip, nat_roundtrip, nat_roundtrip, nat_roundtrip,
        total_steps_dn_eq (fun t => D.outRate (u0 t) (D.out (x t) (u0 t))) n S,
        total_steps_dn_eq (fun t => D.inRate (u0 t) (D.out (x t) (u0 t))) n S] at h0
    exact h0
  · intro hBec X U Y st ot sg ir orr hD x u0 hRun n S
    let D := mkNatDiss st ot sg ir orr hD
    have h0 := hBec D (fun t => x (dnOfNat t)) (fun t => u0 (dnOfNat t))
      (fun t => hRun (dnOfNat t)) (natOfDn S) (natOfDn n)
    dsimp only [D, mkNatDiss] at h0
    have hOut := total_steps_nat_eq (fun t => orr (u0 t) (ot (x t) (u0 t))) (natOfDn n) (natOfDn S)
    have hIn := total_steps_nat_eq (fun t => ir (u0 t) (ot (x t) (u0 t))) (natOfDn n) (natOfDn S)
    rw [dnat_roundtrip, dnat_roundtrip] at hOut hIn
    rw [← hOut, ← hIn] at h0
    change natOfDn (sg (x (dnOfNat (natOfDn S + natOfDn n)))) + _ ≤ natOfDn (sg (x (dnOfNat (natOfDn S)))) + _ at h0
    rw [dn_add_eq (natOfDn S) (natOfDn n), dnat_roundtrip, dnat_roundtrip, ← dadd_eq_add, ← dadd_eq_add] at h0
    exact (dle_iff_le_dn _ _).mpr h0

#print axioms natOrderedScale_rightCancellative_wen_witness
#print axioms natOrderedScale_rightCancellative_becoming_witness
#print axioms natOrderedScale_rightCancellative_equiv
#print axioms natOrderedScale_interchange_wen_witness
#print axioms natOrderedScale_interchange_becoming_witness
#print axioms natOrderedScale_interchange_equiv
#print axioms OrderedScale_le_of_eq_wen_witness
#print axioms OrderedScale_le_of_eq_becoming_witness
#print axioms OrderedScale_le_of_eq_equiv
#print axioms OrderedScale_add_comm_of_interchange_wen_witness
#print axioms OrderedScale_add_comm_of_interchange_becoming_witness
#print axioms OrderedScale_add_comm_of_interchange_equiv
#print axioms OrderedScale_add_assoc_of_interchange_wen_witness
#print axioms OrderedScale_add_assoc_of_interchange_becoming_witness
#print axioms OrderedScale_add_assoc_of_interchange_equiv
#print axioms OrderedScale_add_left_comm_of_interchange_wen_witness
#print axioms OrderedScale_add_left_comm_of_interchange_becoming_witness
#print axioms OrderedScale_add_left_comm_of_interchange_equiv
#print axioms OrderedScale_interchange_of_comm_assoc_wen_witness
#print axioms OrderedScale_interchange_of_comm_assoc_becoming_witness
#print axioms OrderedScale_interchange_of_comm_assoc_equiv
#print axioms OrderedScale_interchange_iff_comm_assoc_wen_witness
#print axioms OrderedScale_interchange_iff_comm_assoc_becoming_witness
#print axioms OrderedScale_interchange_iff_comm_assoc_equiv
#print axioms scale_sum_le_wen_witness
#print axioms scale_sum_le_becoming_witness
#print axioms scale_sum_le_equiv
#print axioms scale_sum_add_wen_witness
#print axioms scale_sum_add_becoming_witness
#print axioms scale_sum_add_equiv
#print axioms scale_sum_paired_le_wen_witness
#print axioms scale_sum_paired_le_becoming_witness
#print axioms scale_sum_paired_le_equiv
#print axioms storage_step_le_wen_witness
#print axioms storage_step_le_becoming_witness
#print axioms storage_step_le_equiv
#print axioms DiscreteDissipative_storage_trace_le_wen_witness
#print axioms DiscreteDissipative_storage_trace_le_becoming_witness
#print axioms DiscreteDissipative_storage_trace_le_equiv
#print axioms neutral_pair_invariant_wen_witness
#print axioms neutral_pair_invariant_becoming_witness
#print axioms neutral_pair_invariant_equiv
#print axioms neutral_pair_postFixed_wen_witness
#print axioms neutral_pair_postFixed_becoming_witness
#print axioms neutral_pair_postFixed_equiv
#print axioms neutral_pair_gfp_viability_wen_witness
#print axioms neutral_pair_gfp_viability_becoming_witness
#print axioms neutral_pair_gfp_viability_equiv
#print axioms nat_neutral_pair_invariant_wen_witness
#print axioms nat_neutral_pair_invariant_becoming_witness
#print axioms nat_neutral_pair_invariant_equiv
#print axioms Network_pooled_le_wen_witness
#print axioms Network_pooled_le_becoming_witness
#print axioms Network_pooled_le_equiv
#print axioms coupledScalePair_le_wen_witness
#print axioms coupledScalePair_le_becoming_witness
#print axioms coupledScalePair_le_equiv
#print axioms cyclic_pair_dissipative_invariant_wen_witness
#print axioms cyclic_pair_dissipative_invariant_becoming_witness
#print axioms cyclic_pair_dissipative_invariant_equiv
#print axioms cyclic_scale_pair_dissipative_invariant_wen_witness
#print axioms cyclic_scale_pair_dissipative_invariant_becoming_witness
#print axioms cyclic_scale_pair_dissipative_invariant_equiv
#print axioms DiscreteDissipative_stretch_paired_le_wen_witness
#print axioms DiscreteDissipative_stretch_paired_le_becoming_witness
#print axioms DiscreteDissipative_stretch_paired_le_equiv
#print axioms nat_stretch_balance_wen_witness
#print axioms nat_stretch_balance_becoming_witness
#print axioms nat_stretch_balance_equiv

end WenCoreEquiv.DeriveDissipative
