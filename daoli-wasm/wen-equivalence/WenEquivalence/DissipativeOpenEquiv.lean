/-
  DissipativeOpenEquiv.lean — Structural equivalence proof between
  `DaoliKernelExport` (compiled from `daoli-wasm/wen-becoming/耗散.wen` via
  `daoli-elab` + `daoli-goal` and verified on both frozen `daoli_kernel_wasm.wasm`
  and Wave 1 `wen-kernel.wasm`) and `Becoming.Kernel.DissipativeOpen` (11/11
  exported polymorphic mother theorems across `OrderedScale`, `Interchange`,
  `DiscreteDissipative`, `neutral_pair_invariant`, `coupledScalePair_le`,
  `cyclic_scale_pair_invariant`, and `stretch_paired_le`).

  Pure `Init`-only (axiom-free, hole-free, zero extensionality)
  structural `↔` bridges: zero theorem cross-citations in `_equiv` proofs (`bad_refs = 0`).
-/
import Becoming.Kernel.DissipativeOpen
import WenExport.DissipativeOpenExport

set_option autoImplicit false

namespace WenEquivalence.DissipativeOpen

open DaoliKernelExport

universe u v w z q v₁ w₁ z₁ v₂ w₂ z₂

-- ============================================================================
-- 1. Core Data & Arithmetic Bridges (DNat ↔ Nat, List, Prod, Process, Trace)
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

theorem dadd_eq_add (a b : DNat) : natOfDn (dadd a b) = natOfDn a + natOfDn b := by
  induction a with
  | zero => exact (Nat.zero_add (natOfDn b)).symm
  | succ a ih =>
    change natOfDn (dadd a b) + 1 = (natOfDn a + 1) + natOfDn b
    rw [ih, Nat.succ_add]

theorem dn_add_eq (a b : Nat) : dnOfNat (a + b) = dadd (dnOfNat a) (dnOfNat b) := by
  have h : natOfDn (dnOfNat (a + b)) = natOfDn (dadd (dnOfNat a) (dnOfNat b)) := by
    rw [nat_roundtrip, dadd_eq_add, nat_roundtrip, nat_roundtrip]
  have h' := congrArg dnOfNat h
  rw [dnat_roundtrip, dnat_roundtrip] at h'
  exact h'

theorem deq_iff_eq {α : Sort _} {a b : α} : DEq α a b ↔ a = b :=
  ⟨fun h => by cases h; rfl, fun h => by cases h; exact DEq.refl⟩

theorem dand_iff_and {P Q : Prop} : DAnd P Q ↔ P ∧ Q :=
  ⟨fun h => by cases h with | conj hp hq => exact ⟨hp, hq⟩,
   fun ⟨hp, hq⟩ => DAnd.conj hp hq⟩

def listToKernel {α : Type w} : _root_.List α → DaoliKernelExport.List.{w} α
  | [] => DaoliKernelExport.List.nil
  | hd :: tl => DaoliKernelExport.List.cons hd (listToKernel tl)

def listOfKernel {α : Type w} : DaoliKernelExport.List.{w} α → _root_.List α
  | DaoliKernelExport.List.nil => []
  | DaoliKernelExport.List.cons hd tl => hd :: listOfKernel tl

noncomputable def procToKernel {S : Type v} {A : Type w} (P : Generative.Process S A) :
    DaoliKernelExport.Process.{v, w} S A :=
  DaoliKernelExport.Process.mk P.step

noncomputable def procOfKernel {S : Type v} {A : Type w} (P : DaoliKernelExport.Process.{v, w} S A) :
    Generative.Process S A :=
  ⟨fun s a t => DaoliKernelExport.Process.step.{v, w} S A P s a t⟩

theorem traceToKernel {S : Type v} {A : Type w}
    {P : Generative.Process S A} {PK : DaoliKernelExport.Process.{v, w} S A}
    (hStep : ∀ s a t, P.step s a t → DaoliKernelExport.Process.step.{v, w} S A PK s a t) :
    ∀ {s t : S} {as : _root_.List A},
      Generative.Trace P s as t → DaoliKernelExport.Trace.{v, w} S A PK s (listToKernel as) t
  | _, _, _, .nil s0 => DaoliKernelExport.Trace.nil s0
  | _, _, _, .cons hSt hRest =>
    DaoliKernelExport.Trace.cons _ _ _ _ _ (hStep _ _ _ hSt) (traceToKernel hStep hRest)

theorem traceOfKernel {S : Type v} {A : Type w}
    {P : Generative.Process S A} {PK : DaoliKernelExport.Process.{v, w} S A}
    (hStep : ∀ s a t, DaoliKernelExport.Process.step.{v, w} S A PK s a t → P.step s a t) :
    ∀ {s t : S} {as : DaoliKernelExport.List.{w} A},
      DaoliKernelExport.Trace.{v, w} S A PK s as t → Generative.Trace P s (listOfKernel as) t
  | _, _, _, .nil s0 => Generative.Trace.nil s0
  | _, _, _, .cons _ _ _ _ _ hSt hRest =>
    Generative.Trace.cons (hStep _ _ _ hSt) (traceOfKernel hStep hRest)

-- ============================================================================
-- 2. OrderedScale, DiscreteDissipative, and Steps/Sum Bridges
-- ============================================================================

noncomputable def osToKernel {V : Type u}
    (M : Becoming.Kernel.DissipativeOpen.OrderedScale V) :
    DaoliKernelExport.OrderedScale.{u} V :=
  DaoliKernelExport.OrderedScale.mk
    M.zero M.add M.le M.le_refl (fun _ _ _ => M.le_trans)
    (fun a => deq_iff_eq.mpr (M.zero_add a))
    (fun a => deq_iff_eq.mpr (M.add_zero a))
    (fun _ _ _ _ => M.add_le_add)

noncomputable def osOfKernel {V : Type u}
    (M : DaoliKernelExport.OrderedScale.{u} V) :
    Becoming.Kernel.DissipativeOpen.OrderedScale V where
  zero := OS_zero.{u} V M
  add := OS_add.{u} V M
  le := OS_le.{u} V M
  le_refl := OS_le_refl.{u} V M
  le_trans := fun h1 h2 => OS_le_trans.{u} V M _ _ _ h1 h2
  zero_add := fun a => deq_iff_eq.mp (OS_zero_add.{u} V M a)
  add_zero := fun a => deq_iff_eq.mp (OS_add_zero.{u} V M a)
  add_le_add := fun h1 h2 => OS_add_le_add.{u} V M _ _ _ _ h1 h2

noncomputable def ddToKernel {V : Type u}
    {M : Becoming.Kernel.DissipativeOpen.OrderedScale V}
    {X : Type v} {U : Type w} {Y : Type z}
    (D : Becoming.Kernel.DissipativeOpen.DiscreteDissipative V M X U Y) :
    DaoliKernelExport.DiscreteDissipative.{u, v, w, z} V (osToKernel M) X U Y :=
  DaoliKernelExport.DiscreteDissipative.mk
    D.step D.out D.storage D.inRate D.outRate D.dissipative

theorem steps_toKernel : ∀ (n S : Nat),
    listToKernel ((Becoming.steps S n).map dnOfNat) = DaoliKernelExport.steps (dnOfNat S) (dnOfNat n)
  | 0, _ => rfl
  | n + 1, S =>
    congrArg (DaoliKernelExport.List.cons (dnOfNat S)) (steps_toKernel n (S + 1))

theorem osSum_list_toKernel {V : Type u}
    (M : Becoming.Kernel.DissipativeOpen.OrderedScale V) {ι : Type q}
    (l : _root_.List ι) (f : ι → V) :
    OS_sum.{u, q} V (osToKernel M) ι (listToKernel l) f = M.sum l f := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    change M.add (f a) (OS_sum.{u, q} V (osToKernel M) ι (listToKernel tl) f) = M.add (f a) (M.sum tl f)
    rw [ih]

theorem osSum_steps_toKernel {V : Type u}
    (M : Becoming.Kernel.DissipativeOpen.OrderedScale V)
    (S n : Nat) (f : Nat → V) :
    OS_sum.{u, 0} V (osToKernel M) DNat (DaoliKernelExport.steps (dnOfNat S) (dnOfNat n)) (fun d => f (natOfDn d)) =
      M.sum (Becoming.steps S n) f := by
  rw [← steps_toKernel n S]
  induction (Becoming.steps S n) with
  | nil => rfl
  | cons a tl ih =>
    change M.add (f (natOfDn (dnOfNat a)))
        (OS_sum.{u, 0} V (osToKernel M) DNat (listToKernel (tl.map dnOfNat)) (fun d => f (natOfDn d))) =
      M.add (f a) (M.sum tl f)
    rw [nat_roundtrip, ih]

theorem osSum_list_ofKernel {V : Type u}
    (z0 : V) (ad : V → V → V) (le0 : V → V → Prop)
    (hr : ∀ a, le0 a a)
    (ht : ∀ a b c, le0 a b → le0 b c → le0 a c)
    (hza : ∀ a, DEq V (ad z0 a) a)
    (haz : ∀ a, DEq V (ad a z0) a)
    (ha : ∀ a b c d, le0 a b → le0 c d → le0 (ad a c) (ad b d))
    {ι : Type q} (l : DaoliKernelExport.List.{q} ι) (f : ι → V) :
    OS_sum.{u, q} V (DaoliKernelExport.OrderedScale.mk z0 ad le0 hr ht hza haz ha) ι l f =
      Becoming.Kernel.DissipativeOpen.OrderedScale.sum
        (osOfKernel (DaoliKernelExport.OrderedScale.mk z0 ad le0 hr ht hza haz ha)) (listOfKernel l) f := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    change ad (f a) (OS_sum.{u, q} V (DaoliKernelExport.OrderedScale.mk z0 ad le0 hr ht hza haz ha) ι tl f) =
      ad (f a) (Becoming.Kernel.DissipativeOpen.OrderedScale.sum
        (osOfKernel (DaoliKernelExport.OrderedScale.mk z0 ad le0 hr ht hza haz ha)) (listOfKernel tl) f)
    rw [ih]

theorem steps_ofKernel : ∀ (n S : DNat),
    (listOfKernel (DaoliKernelExport.steps S n)).map natOfDn = Becoming.steps (natOfDn S) (natOfDn n)
  | DNat.zero, _ => rfl
  | DNat.succ n, S =>
    congrArg (natOfDn S :: ·) (steps_ofKernel n (DNat.succ S))

theorem osSum_steps_ofKernel {V : Type u}
    (z0 : V) (ad : V → V → V) (le0 : V → V → Prop)
    (hr : ∀ a, le0 a a)
    (ht : ∀ a b c, le0 a b → le0 b c → le0 a c)
    (hza : ∀ a, DEq V (ad z0 a) a)
    (haz : ∀ a, DEq V (ad a z0) a)
    (ha : ∀ a b c d, le0 a b → le0 c d → le0 (ad a c) (ad b d))
    (S n : DNat) (f : DNat → V) :
    OS_sum.{u, 0} V (DaoliKernelExport.OrderedScale.mk z0 ad le0 hr ht hza haz ha) DNat (DaoliKernelExport.steps S n) f =
      Becoming.Kernel.DissipativeOpen.OrderedScale.sum
        (osOfKernel (DaoliKernelExport.OrderedScale.mk z0 ad le0 hr ht hza haz ha))
        (Becoming.steps (natOfDn S) (natOfDn n)) (fun k => f (dnOfNat k)) := by
  rw [← steps_ofKernel n S]
  induction (DaoliKernelExport.steps S n) with
  | nil => rfl
  | cons a tl ih =>
    change ad (f a) (OS_sum.{u, 0} V (DaoliKernelExport.OrderedScale.mk z0 ad le0 hr ht hza haz ha) DNat tl f) =
      ad (f (dnOfNat (natOfDn a)))
        (Becoming.Kernel.DissipativeOpen.OrderedScale.sum
          (osOfKernel (DaoliKernelExport.OrderedScale.mk z0 ad le0 hr ht hza haz ha))
          ((listOfKernel tl).map natOfDn) (fun k => f (dnOfNat k)))
    rw [dnat_roundtrip, ih]

-- ============================================================================
-- 3. Equivalence Proofs (11/11 Exported Core Theorems, Zero Cross-Citations)
-- ============================================================================

-- (1) OrderedScale.le_of_eq
def le_of_eq_wen_stmt : Prop :=
  ∀ (V : Type u) (M : DaoliKernelExport.OrderedScale.{u} V) (a b : V),
    DEq.{u + 1} V a b → OS_le.{u} V M a b

def le_of_eq_becoming_stmt : Prop :=
  ∀ {V : Type u} (M : Becoming.Kernel.DissipativeOpen.OrderedScale V) {a b : V},
    a = b → M.le a b

theorem le_of_eq_wen_witness : le_of_eq_wen_stmt.{u} :=
  DaoliKernelExport.OrderedScale.le_of_eq.{u}

theorem le_of_eq_becoming_witness : le_of_eq_becoming_stmt.{u} :=
  fun {_} M {_ _} h => Becoming.Kernel.DissipativeOpen.OrderedScale.le_of_eq M h

theorem le_of_eq_equiv : le_of_eq_wen_stmt.{u} ↔ le_of_eq_becoming_stmt.{u} :=
  ⟨fun hWen {_} M {a b} hEq =>
    hWen _ (osToKernel M) a b (deq_iff_eq.mpr hEq),
   fun hBec V M a b hEq => by
    cases M with
    | mk z0 ad le0 hr ht hza haz ha =>
      exact hBec (osOfKernel (DaoliKernelExport.OrderedScale.mk z0 ad le0 hr ht hza haz ha))
        (deq_iff_eq.mp hEq)⟩

-- (2) OrderedScale.add_assoc_of_interchange
def add_assoc_of_interchange_wen_stmt : Prop :=
  ∀ (V : Type u) (M : DaoliKernelExport.OrderedScale.{u} V),
    DaoliKernelExport.Interchange.{u} V M →
    ∀ a b c : V, DEq.{u + 1} V (OS_add.{u} V M (OS_add.{u} V M a b) c) (OS_add.{u} V M a (OS_add.{u} V M b c))

def add_assoc_of_interchange_becoming_stmt : Prop :=
  ∀ {V : Type u} (M : Becoming.Kernel.DissipativeOpen.OrderedScale V),
    Becoming.Kernel.DissipativeOpen.Interchange M →
    ∀ a b c : V, M.add (M.add a b) c = M.add a (M.add b c)

theorem add_assoc_of_interchange_wen_witness : add_assoc_of_interchange_wen_stmt.{u} :=
  DaoliKernelExport.OrderedScale.add_assoc_of_interchange.{u}

theorem add_assoc_of_interchange_becoming_witness : add_assoc_of_interchange_becoming_stmt.{u} :=
  fun {_} M hI a b c => Becoming.Kernel.DissipativeOpen.OrderedScale.add_assoc_of_interchange M hI a b c

theorem add_assoc_of_interchange_equiv :
    add_assoc_of_interchange_wen_stmt.{u} ↔ add_assoc_of_interchange_becoming_stmt.{u} :=
  ⟨fun hWen {_} M hI a b c =>
    deq_iff_eq.mp (hWen _ (osToKernel M) (fun x y w t => deq_iff_eq.mpr (hI x y w t)) a b c),
   fun hBec V M hI a b c => by
    cases M with
    | mk z0 ad le0 hr ht hza haz ha =>
      exact deq_iff_eq.mpr (hBec
        (osOfKernel (DaoliKernelExport.OrderedScale.mk z0 ad le0 hr ht hza haz ha))
        (fun x y w t => deq_iff_eq.mp (hI x y w t)) a b c)⟩

-- (3) OrderedScale.add_left_comm_of_interchange
def add_left_comm_of_interchange_wen_stmt : Prop :=
  ∀ (V : Type u) (M : DaoliKernelExport.OrderedScale.{u} V),
    DaoliKernelExport.Interchange.{u} V M →
    ∀ a b c : V, DEq.{u + 1} V (OS_add.{u} V M a (OS_add.{u} V M b c)) (OS_add.{u} V M b (OS_add.{u} V M a c))

def add_left_comm_of_interchange_becoming_stmt : Prop :=
  ∀ {V : Type u} (M : Becoming.Kernel.DissipativeOpen.OrderedScale V),
    Becoming.Kernel.DissipativeOpen.Interchange M →
    ∀ a b c : V, M.add a (M.add b c) = M.add b (M.add a c)

theorem add_left_comm_of_interchange_wen_witness : add_left_comm_of_interchange_wen_stmt.{u} :=
  DaoliKernelExport.OrderedScale.add_left_comm_of_interchange.{u}

theorem add_left_comm_of_interchange_becoming_witness : add_left_comm_of_interchange_becoming_stmt.{u} :=
  fun {_} M hI a b c => Becoming.Kernel.DissipativeOpen.OrderedScale.add_left_comm_of_interchange M hI a b c

theorem add_left_comm_of_interchange_equiv :
    add_left_comm_of_interchange_wen_stmt.{u} ↔ add_left_comm_of_interchange_becoming_stmt.{u} :=
  ⟨fun hWen {_} M hI a b c =>
    deq_iff_eq.mp (hWen _ (osToKernel M) (fun x y w t => deq_iff_eq.mpr (hI x y w t)) a b c),
   fun hBec V M hI a b c => by
    cases M with
    | mk z0 ad le0 hr ht hza haz ha =>
      exact deq_iff_eq.mpr (hBec
        (osOfKernel (DaoliKernelExport.OrderedScale.mk z0 ad le0 hr ht hza haz ha))
        (fun x y w t => deq_iff_eq.mp (hI x y w t)) a b c)⟩

-- (4) OrderedScale.add_comm_of_interchange
def add_comm_of_interchange_wen_stmt : Prop :=
  ∀ (V : Type u) (M : DaoliKernelExport.OrderedScale.{u} V),
    DaoliKernelExport.Interchange.{u} V M →
    ∀ a b : V, DEq.{u + 1} V (OS_add.{u} V M a b) (OS_add.{u} V M b a)

def add_comm_of_interchange_becoming_stmt : Prop :=
  ∀ {V : Type u} (M : Becoming.Kernel.DissipativeOpen.OrderedScale V),
    Becoming.Kernel.DissipativeOpen.Interchange M →
    ∀ a b : V, M.add a b = M.add b a

theorem add_comm_of_interchange_wen_witness : add_comm_of_interchange_wen_stmt.{u} :=
  DaoliKernelExport.OrderedScale.add_comm_of_interchange.{u}

theorem add_comm_of_interchange_becoming_witness : add_comm_of_interchange_becoming_stmt.{u} :=
  fun {_} M hI a b => Becoming.Kernel.DissipativeOpen.OrderedScale.add_comm_of_interchange M hI a b

theorem add_comm_of_interchange_equiv :
    add_comm_of_interchange_wen_stmt.{u} ↔ add_comm_of_interchange_becoming_stmt.{u} :=
  ⟨fun hWen {_} M hI a b =>
    deq_iff_eq.mp (hWen _ (osToKernel M) (fun x y w t => deq_iff_eq.mpr (hI x y w t)) a b),
   fun hBec V M hI a b => by
    cases M with
    | mk z0 ad le0 hr ht hza haz ha =>
      exact deq_iff_eq.mpr (hBec
        (osOfKernel (DaoliKernelExport.OrderedScale.mk z0 ad le0 hr ht hza haz ha))
        (fun x y w t => deq_iff_eq.mp (hI x y w t)) a b)⟩

-- (5) DiscreteDissipative.storage_step_le
def storage_step_le_wen_stmt : Prop :=
  ∀ (V : Type u) (M : DaoliKernelExport.OrderedScale.{u} V)
    (X : Type v) (U : Type w) (Y : Type z)
    (D : DaoliKernelExport.DiscreteDissipative.{u, v, w, z} V M X U Y)
    (Allowed : X → U → Prop),
    DaoliKernelExport.RightCancellative.{u} V M →
    (∀ x u, Allowed x u →
      OS_le.{u} V M (DD_inRate.{u, v, w, z} V M X U Y D u (DD_out.{u, v, w, z} V M X U Y D x u))
        (DD_outRate.{u, v, w, z} V M X U Y D u (DD_out.{u, v, w, z} V M X U Y D x u))) →
    ∀ x x' u,
      DaoliKernelExport.Process.step.{v, w} X U (DD_toProcess.{u, v, w, z} V M X U Y D Allowed) x u x' →
      OS_le.{u} V M (DD_storage.{u, v, w, z} V M X U Y D x') (DD_storage.{u, v, w, z} V M X U Y D x)

def storage_step_le_becoming_stmt : Prop :=
  ∀ {V : Type u} {M : Becoming.Kernel.DissipativeOpen.OrderedScale V}
    {X : Type v} {U : Type w} {Y : Type z}
    (D : Becoming.Kernel.DissipativeOpen.DiscreteDissipative V M X U Y)
    {Allowed : X → U → Prop},
    Becoming.Kernel.DissipativeOpen.RightCancellative M →
    (∀ x u, Allowed x u → M.le (D.inRate u (D.out x u)) (D.outRate u (D.out x u))) →
    ∀ {x x' : X} {u : U}, (D.toProcess Allowed).step x u x' → M.le (D.storage x') (D.storage x)

theorem storage_step_le_wen_witness : storage_step_le_wen_stmt.{u, v, w, z} :=
  DaoliKernelExport.DiscreteDissipative.storage_step_le.{u, v, w, z}

theorem storage_step_le_becoming_witness : storage_step_le_becoming_stmt.{u, v, w, z} :=
  fun {_ _ _ _ _} D {_} hC hN {_ _ _} hSt =>
    Becoming.Kernel.DissipativeOpen.DiscreteDissipative.storage_step_le D hC hN hSt

theorem storage_step_le_equiv :
    storage_step_le_wen_stmt.{u, v, w, z} ↔ storage_step_le_becoming_stmt.{u, v, w, z} :=
  ⟨fun hWen {_} M {_ _ _} D {Allowed} hCancel hNeutral {x x' u} hStep =>
    hWen _ (osToKernel M) _ _ _ (ddToKernel D) Allowed (fun _ _ _ => hCancel) hNeutral x x' u
      (dand_iff_and.mpr hStep),
   fun hBec V M X U Y D Allowed hCancel hNeutral x x' u hStep => by
    cases M with
    | mk z0 ad le0 hr ht hza haz ha =>
      cases D with
      | mk st ot sg ir orr ds =>
        let MB := osOfKernel (DaoliKernelExport.OrderedScale.mk z0 ad le0 hr ht hza haz ha)
        let DB : Becoming.Kernel.DissipativeOpen.DiscreteDissipative V MB X U Y :=
          ⟨st, ot, sg, ir, orr, ds⟩
        exact hBec DB (fun {_ _ _} h => hCancel _ _ _ h) hNeutral (dand_iff_and.mp hStep)⟩

-- (6) DiscreteDissipative.storage_trace_le
def storage_trace_le_wen_stmt : Prop :=
  ∀ (V : Type u) (M : DaoliKernelExport.OrderedScale.{u} V)
    (X : Type v) (U : Type w) (Y : Type z)
    (D : DaoliKernelExport.DiscreteDissipative.{u, v, w, z} V M X U Y)
    (Allowed : X → U → Prop),
    DaoliKernelExport.RightCancellative.{u} V M →
    (∀ x u, Allowed x u →
      OS_le.{u} V M (DD_inRate.{u, v, w, z} V M X U Y D u (DD_out.{u, v, w, z} V M X U Y D x u))
        (DD_outRate.{u, v, w, z} V M X U Y D u (DD_out.{u, v, w, z} V M X U Y D x u))) →
    ∀ x x' us,
      DaoliKernelExport.Trace.{v, w} X U (DD_toProcess.{u, v, w, z} V M X U Y D Allowed) x us x' →
      OS_le.{u} V M (DD_storage.{u, v, w, z} V M X U Y D x') (DD_storage.{u, v, w, z} V M X U Y D x)

def storage_trace_le_becoming_stmt : Prop :=
  ∀ {V : Type u} {M : Becoming.Kernel.DissipativeOpen.OrderedScale V}
    {X : Type v} {U : Type w} {Y : Type z}
    (D : Becoming.Kernel.DissipativeOpen.DiscreteDissipative V M X U Y)
    {Allowed : X → U → Prop},
    Becoming.Kernel.DissipativeOpen.RightCancellative M →
    (∀ x u, Allowed x u → M.le (D.inRate u (D.out x u)) (D.outRate u (D.out x u))) →
    ∀ {x x' : X} {us : _root_.List U},
      Generative.Trace (D.toProcess Allowed) x us x' → M.le (D.storage x') (D.storage x)

theorem storage_trace_le_wen_witness : storage_trace_le_wen_stmt.{u, v, w, z} :=
  DaoliKernelExport.DiscreteDissipative.storage_trace_le.{u, v, w, z}

theorem storage_trace_le_becoming_witness : storage_trace_le_becoming_stmt.{u, v, w, z} :=
  fun {_ _ _ _ _} D {_} hC hN {_ _ _} hTr =>
    Becoming.Kernel.DissipativeOpen.DiscreteDissipative.storage_trace_le D hC hN hTr

theorem storage_trace_le_equiv :
    storage_trace_le_wen_stmt.{u, v, w, z} ↔ storage_trace_le_becoming_stmt.{u, v, w, z} :=
  ⟨fun hWen {_} M {_ _ _} D {Allowed} hCancel hNeutral {x x' us} hTr =>
    hWen _ (osToKernel M) _ _ _ (ddToKernel D) Allowed (fun _ _ _ => hCancel) hNeutral x x' (listToKernel us)
      (traceToKernel (PK := DD_toProcess _ (osToKernel M) _ _ _ (ddToKernel D) Allowed)
        (fun _ _ _ hSt => dand_iff_and.mpr hSt) hTr),
   fun hBec V M X U Y D Allowed hCancel hNeutral x x' us hTr => by
    cases M with
    | mk z0 ad le0 hr ht hza haz ha =>
      cases D with
      | mk st ot sg ir orr ds =>
        let MB := osOfKernel (DaoliKernelExport.OrderedScale.mk z0 ad le0 hr ht hza haz ha)
        let DB : Becoming.Kernel.DissipativeOpen.DiscreteDissipative V MB X U Y :=
          ⟨st, ot, sg, ir, orr, ds⟩
        exact hBec DB (fun {_ _ _} h => hCancel _ _ _ h) hNeutral
          (traceOfKernel (P := DB.toProcess Allowed)
            (PK := DD_toProcess V (DaoliKernelExport.OrderedScale.mk z0 ad le0 hr ht hza haz ha) X U Y
              (DaoliKernelExport.DiscreteDissipative.mk st ot sg ir orr ds) Allowed)
            (fun _ _ _ hSt => dand_iff_and.mp hSt) hTr)⟩

-- (7) DiscreteDissipative.trace_paired_le
def trace_paired_le_wen_stmt : Prop :=
  ∀ (V : Type u) (M : DaoliKernelExport.OrderedScale.{u} V)
    (X : Type v) (U : Type w) (Y : Type z)
    (D : DaoliKernelExport.DiscreteDissipative.{u, v, w, z} V M X U Y),
    DaoliKernelExport.Interchange.{u} V M →
    ∀ (P : DaoliKernelExport.Process.{v, w} X U) (s d : U → V),
    (∀ x u x', DaoliKernelExport.Process.step.{v, w} X U P x u x' → DD_step.{u, v, w, z} V M X U Y D x u x') →
    (∀ x u x', DaoliKernelExport.Process.step.{v, w} X U P x u x' →
      OS_le.{u} V M (s u) (DD_outRate.{u, v, w, z} V M X U Y D u (DD_out.{u, v, w, z} V M X U Y D x u))) →
    (∀ x u x', DaoliKernelExport.Process.step.{v, w} X U P x u x' →
      OS_le.{u} V M (DD_inRate.{u, v, w, z} V M X U Y D u (DD_out.{u, v, w, z} V M X U Y D x u)) (d u)) →
    ∀ x x' us,
      DaoliKernelExport.Trace.{v, w} X U P x us x' →
      OS_le.{u} V M
        (OS_add.{u} V M (DD_storage.{u, v, w, z} V M X U Y D x') (OS_sum.{u, w} V M U us s))
        (OS_add.{u} V M (DD_storage.{u, v, w, z} V M X U Y D x) (OS_sum.{u, w} V M U us d))

def trace_paired_le_becoming_stmt : Prop :=
  ∀ {V : Type u} {M : Becoming.Kernel.DissipativeOpen.OrderedScale V}
    {X : Type v} {U : Type w} {Y : Type z}
    (D : Becoming.Kernel.DissipativeOpen.DiscreteDissipative V M X U Y),
    Becoming.Kernel.DissipativeOpen.Interchange M →
    ∀ {P : Generative.Process X U} (s d : U → V),
    (∀ x u x', P.step x u x' → D.step x u x') →
    (∀ x u x', P.step x u x' → M.le (s u) (D.outRate u (D.out x u))) →
    (∀ x u x', P.step x u x' → M.le (D.inRate u (D.out x u)) (d u)) →
    ∀ {x x' : X} {us : _root_.List U},
      Generative.Trace P x us x' →
      M.le (M.add (D.storage x') (M.sum us s)) (M.add (D.storage x) (M.sum us d))

theorem trace_paired_le_wen_witness : trace_paired_le_wen_stmt.{u, v, w, z} :=
  DaoliKernelExport.DiscreteDissipative.trace_paired_le.{u, v, w, z}

theorem trace_paired_le_becoming_witness : trace_paired_le_becoming_stmt.{u, v, w, z} :=
  fun {_ _ _ _ _} D hI {_} s d hStep hs hd {_ _ _} hTr =>
    Becoming.Kernel.DissipativeOpen.DiscreteDissipative.trace_paired_le D hI s d hStep hs hd hTr

theorem trace_paired_le_equiv :
    trace_paired_le_wen_stmt.{u, v, w, z} ↔ trace_paired_le_becoming_stmt.{u, v, w, z} :=
  ⟨fun hWen {_} M {_ _ _} D hI {P} s d hStep hs hd {x x' us} hTr => by
    have hK := hWen _ (osToKernel M) _ _ _ (ddToKernel D)
      (fun a b c e => deq_iff_eq.mpr (hI a b c e)) (procToKernel P) s d
      hStep hs hd x x' (listToKernel us) (traceToKernel (fun _ _ _ h => h) hTr)
    rw [osSum_list_toKernel M us s, osSum_list_toKernel M us d] at hK
    exact hK,
   fun hBec V M X U Y D hI P s d hStep hs hd x x' us hTr => by
    cases M with
    | mk z0 ad le0 hr ht hza haz ha =>
      cases D with
      | mk st ot sg ir orr ds =>
        let MK := DaoliKernelExport.OrderedScale.mk z0 ad le0 hr ht hza haz ha
        let MB := osOfKernel MK
        let DB : Becoming.Kernel.DissipativeOpen.DiscreteDissipative V MB X U Y :=
          ⟨st, ot, sg, ir, orr, ds⟩
        have hB := hBec DB (fun a b c e => deq_iff_eq.mp (hI a b c e))
          (P := procOfKernel P) s d hStep hs hd (traceOfKernel (fun _ _ _ h => h) hTr)
        rw [← osSum_list_ofKernel z0 ad le0 hr ht hza haz ha us s,
            ← osSum_list_ofKernel z0 ad le0 hr ht hza haz ha us d] at hB
        exact hB⟩

-- (8) neutral_pair_invariant
def neutral_pair_invariant_wen_stmt : Prop :=
  ∀ (V : Type u) (M : DaoliKernelExport.OrderedScale.{u} V)
    (X : Type v) (U : Type w) (Y : Type z)
    (D : DaoliKernelExport.DiscreteDissipative.{u, v, w, z} V M X U Y)
    (Allowed : X → U → Prop) (R : V),
    DaoliKernelExport.RightCancellative.{u} V M →
    (∀ x u, Allowed x u →
      OS_le.{u} V M (DD_inRate.{u, v, w, z} V M X U Y D u (DD_out.{u, v, w, z} V M X U Y D x u))
        (DD_outRate.{u, v, w, z} V M X U Y D u (DD_out.{u, v, w, z} V M X U Y D x u))) →
    DaoliKernelExport.Closed.{v} X
      (DD_allowedStepRel.{u, v, w, z} V M X U Y D Allowed)
      (DD_sublevel.{u, v, w, z} V M X U Y D R)

def neutral_pair_invariant_becoming_stmt : Prop :=
  ∀ {V : Type u} {M : Becoming.Kernel.DissipativeOpen.OrderedScale V}
    {X : Type v} {U : Type w} {Y : Type z}
    (D : Becoming.Kernel.DissipativeOpen.DiscreteDissipative V M X U Y)
    {Allowed : X → U → Prop} (R : V),
    Becoming.Kernel.DissipativeOpen.RightCancellative M →
    (∀ x u, Allowed x u → M.le (D.inRate u (D.out x u)) (D.outRate u (D.out x u))) →
    Becoming.Kernel.Modal.Closed (D.allowedStepRel Allowed) (D.sublevel R)

theorem neutral_pair_invariant_wen_witness : neutral_pair_invariant_wen_stmt.{u, v, w, z} :=
  DaoliKernelExport.neutral_pair_invariant.{u, v, w, z}

theorem neutral_pair_invariant_becoming_witness : neutral_pair_invariant_becoming_stmt.{u, v, w, z} :=
  fun {_ _ _ _ _} D {_} R hC hN => Becoming.Kernel.DissipativeOpen.neutral_pair_invariant D R hC hN

theorem neutral_pair_invariant_equiv :
    neutral_pair_invariant_wen_stmt.{u, v, w, z} ↔ neutral_pair_invariant_becoming_stmt.{u, v, w, z} :=
  ⟨fun hWen {_} M {_ _ _} D {Allowed} R hCancel hNeutral x hx y ⟨u, hSt⟩ =>
    hWen _ (osToKernel M) _ _ _ (ddToKernel D) Allowed R (fun _ _ _ => hCancel) hNeutral x hx y
      (DaoliKernelExport.Exists.mk u (dand_iff_and.mpr hSt)),
   fun hBec V M X U Y D Allowed R hCancel hNeutral x hx y hRel => by
    cases M with
    | mk z0 ad le0 hr ht hza haz ha =>
      cases D with
      | mk st ot sg ir orr ds =>
        let MB := osOfKernel (DaoliKernelExport.OrderedScale.mk z0 ad le0 hr ht hza haz ha)
        let DB : Becoming.Kernel.DissipativeOpen.DiscreteDissipative V MB X U Y :=
          ⟨st, ot, sg, ir, orr, ds⟩
        cases hRel with
        | mk u hSt =>
          exact hBec DB R (fun {_ _ _} h => hCancel _ _ _ h) hNeutral x hx y ⟨u, dand_iff_and.mp hSt⟩⟩

-- (9) coupledScalePair_le
def coupledScalePair_le_wen_stmt : Prop :=
  ∀ (V : Type u) (M : DaoliKernelExport.OrderedScale.{u} V),
    DaoliKernelExport.Interchange.{u} V M →
    ∀ (X₁ : Type v₁) (U₁ : Type w₁) (Y₁ : Type z₁)
      (X₂ : Type v₂) (U₂ : Type w₂) (Y₂ : Type z₂)
      (D₁ : DaoliKernelExport.DiscreteDissipative.{u, v₁, w₁, z₁} V M X₁ U₁ Y₁)
      (D₂ : DaoliKernelExport.DiscreteDissipative.{u, v₂, w₂, z₂} V M X₂ U₂ Y₂)
      (x₁ x₁' : X₁) (x₂ x₂' : X₂) (u₁ : U₁) (u₂ : U₂),
    DD_step.{u, v₁, w₁, z₁} V M X₁ U₁ Y₁ D₁ x₁ u₁ x₁' →
    DD_step.{u, v₂, w₂, z₂} V M X₂ U₂ Y₂ D₂ x₂ u₂ x₂' →
    OS_le.{u} V M
      (OS_add.{u} V M (OS_add.{u} V M (DD_storage.{u, v₁, w₁, z₁} V M X₁ U₁ Y₁ D₁ x₁') (DD_storage.{u, v₂, w₂, z₂} V M X₂ U₂ Y₂ D₂ x₂'))
        (OS_add.{u} V M (DD_outRate.{u, v₁, w₁, z₁} V M X₁ U₁ Y₁ D₁ u₁ (DD_out.{u, v₁, w₁, z₁} V M X₁ U₁ Y₁ D₁ x₁ u₁))
          (DD_outRate.{u, v₂, w₂, z₂} V M X₂ U₂ Y₂ D₂ u₂ (DD_out.{u, v₂, w₂, z₂} V M X₂ U₂ Y₂ D₂ x₂ u₂))))
      (OS_add.{u} V M (OS_add.{u} V M (DD_storage.{u, v₁, w₁, z₁} V M X₁ U₁ Y₁ D₁ x₁) (DD_storage.{u, v₂, w₂, z₂} V M X₂ U₂ Y₂ D₂ x₂))
        (OS_add.{u} V M (DD_inRate.{u, v₁, w₁, z₁} V M X₁ U₁ Y₁ D₁ u₁ (DD_out.{u, v₁, w₁, z₁} V M X₁ U₁ Y₁ D₁ x₁ u₁))
          (DD_inRate.{u, v₂, w₂, z₂} V M X₂ U₂ Y₂ D₂ u₂ (DD_out.{u, v₂, w₂, z₂} V M X₂ U₂ Y₂ D₂ x₂ u₂))))

def coupledScalePair_le_becoming_stmt : Prop :=
  ∀ {V : Type u} {M : Becoming.Kernel.DissipativeOpen.OrderedScale V},
    Becoming.Kernel.DissipativeOpen.Interchange M →
    ∀ {X₁ : Type v₁} {U₁ : Type w₁} {Y₁ : Type z₁}
      {X₂ : Type v₂} {U₂ : Type w₂} {Y₂ : Type z₂}
      (D₁ : Becoming.Kernel.DissipativeOpen.DiscreteDissipative V M X₁ U₁ Y₁)
      (D₂ : Becoming.Kernel.DissipativeOpen.DiscreteDissipative V M X₂ U₂ Y₂)
      {p p' : X₁ × X₂} {u : U₁ × U₂},
    D₁.step p.1 u.1 p'.1 ∧ D₂.step p.2 u.2 p'.2 →
    M.le (M.add (M.add (D₁.storage p'.1) (D₂.storage p'.2))
          (M.add (D₁.outRate u.1 (D₁.out p.1 u.1)) (D₂.outRate u.2 (D₂.out p.2 u.2))))
      (M.add (M.add (D₁.storage p.1) (D₂.storage p.2))
        (M.add (D₁.inRate u.1 (D₁.out p.1 u.1)) (D₂.inRate u.2 (D₂.out p.2 u.2))))

theorem coupledScalePair_le_wen_witness : coupledScalePair_le_wen_stmt.{u, v₁, w₁, z₁, v₂, w₂, z₂} :=
  DaoliKernelExport.coupledScalePair_le.{u, v₁, w₁, z₁, v₂, w₂, z₂}

theorem coupledScalePair_le_becoming_witness : coupledScalePair_le_becoming_stmt.{u, v₁, w₁, z₁, v₂, w₂, z₂} :=
  fun {_ _} hI {_ _ _ _ _ _} D₁ D₂ {_ _ _} h => Becoming.Kernel.DissipativeOpen.coupledScalePair_le hI D₁ D₂ h

theorem coupledScalePair_le_equiv :
    coupledScalePair_le_wen_stmt.{u, v₁, w₁, z₁, v₂, w₂, z₂} ↔
    coupledScalePair_le_becoming_stmt.{u, v₁, w₁, z₁, v₂, w₂, z₂} :=
  ⟨fun hWen {_} M hI {_ _ _ _ _ _} D₁ D₂ {p p' u} ⟨h1, h2⟩ =>
    hWen _ (osToKernel M) (fun a b c d => deq_iff_eq.mpr (hI a b c d))
      _ _ _ _ _ _ (ddToKernel D₁) (ddToKernel D₂) p.1 p'.1 p.2 p'.2 u.1 u.2 h1 h2,
   fun hBec V M hI X₁ U₁ Y₁ X₂ U₂ Y₂ D₁ D₂ x₁ x₁' x₂ x₂' u₁ u₂ h1 h2 => by
    cases M with
    | mk z0 ad le0 hr ht hza haz ha =>
      cases D₁ with
      | mk st1 ot1 sg1 ir1 or1 ds1 =>
        cases D₂ with
        | mk st2 ot2 sg2 ir2 or2 ds2 =>
          let MB := osOfKernel (DaoliKernelExport.OrderedScale.mk z0 ad le0 hr ht hza haz ha)
          let DB1 : Becoming.Kernel.DissipativeOpen.DiscreteDissipative V MB X₁ U₁ Y₁ :=
            ⟨st1, ot1, sg1, ir1, or1, ds1⟩
          let DB2 : Becoming.Kernel.DissipativeOpen.DiscreteDissipative V MB X₂ U₂ Y₂ :=
            ⟨st2, ot2, sg2, ir2, or2, ds2⟩
          exact hBec (fun a b c d => deq_iff_eq.mp (hI a b c d)) DB1 DB2
            (p := (x₁, x₂)) (p' := (x₁', x₂')) (u := (u₁, u₂)) ⟨h1, h2⟩⟩

-- (10) cyclic_scale_pair_invariant
def cyclic_scale_pair_invariant_wen_stmt : Prop :=
  ∀ (V : Type u) (M : DaoliKernelExport.OrderedScale.{u} V),
    DaoliKernelExport.Interchange.{u} V M →
    DaoliKernelExport.RightCancellative.{u} V M →
    ∀ (X₁ : Type v₁) (U₁ : Type w₁) (Y₁ : Type z₁)
      (X₂ : Type v₂) (U₂ : Type w₂) (Y₂ : Type z₂)
      (D₁ : DaoliKernelExport.DiscreteDissipative.{u, v₁, w₁, z₁} V M X₁ U₁ Y₁)
      (D₂ : DaoliKernelExport.DiscreteDissipative.{u, v₂, w₂, z₂} V M X₂ U₂ Y₂)
      (Allowed : DaoliKernelExport.Prod.{v₁, v₂} X₁ X₂ → DaoliKernelExport.Prod.{w₁, w₂} U₁ U₂ → Prop)
      (R : V),
    (∀ p u, Allowed p u →
      OS_le.{u} V M
        (OS_add.{u} V M
          (DD_inRate.{u, v₁, w₁, z₁} V M X₁ U₁ Y₁ D₁ (pfst.{w₁, w₂} U₁ U₂ u)
            (DD_out.{u, v₁, w₁, z₁} V M X₁ U₁ Y₁ D₁ (pfst.{v₁, v₂} X₁ X₂ p) (pfst.{w₁, w₂} U₁ U₂ u)))
          (DD_inRate.{u, v₂, w₂, z₂} V M X₂ U₂ Y₂ D₂ (psnd.{w₁, w₂} U₁ U₂ u)
            (DD_out.{u, v₂, w₂, z₂} V M X₂ U₂ Y₂ D₂ (psnd.{v₁, v₂} X₁ X₂ p) (psnd.{w₁, w₂} U₁ U₂ u))))
        (OS_add.{u} V M
          (DD_outRate.{u, v₁, w₁, z₁} V M X₁ U₁ Y₁ D₁ (pfst.{w₁, w₂} U₁ U₂ u)
            (DD_out.{u, v₁, w₁, z₁} V M X₁ U₁ Y₁ D₁ (pfst.{v₁, v₂} X₁ X₂ p) (pfst.{w₁, w₂} U₁ U₂ u)))
          (DD_outRate.{u, v₂, w₂, z₂} V M X₂ U₂ Y₂ D₂ (psnd.{w₁, w₂} U₁ U₂ u)
            (DD_out.{u, v₂, w₂, z₂} V M X₂ U₂ Y₂ D₂ (psnd.{v₁, v₂} X₁ X₂ p) (psnd.{w₁, w₂} U₁ U₂ u))))) →
    DaoliKernelExport.Closed.{max v₁ v₂}
      (DaoliKernelExport.Prod.{v₁, v₂} X₁ X₂)
      (coupled_rel.{u, v₁, w₁, z₁, v₂, w₂, z₂} V M X₁ U₁ Y₁ X₂ U₂ Y₂ D₁ D₂ Allowed)
      (coupled_sublevel.{u, v₁, v₂} V M X₁ X₂
        (DD_storage.{u, v₁, w₁, z₁} V M X₁ U₁ Y₁ D₁)
        (DD_storage.{u, v₂, w₂, z₂} V M X₂ U₂ Y₂ D₂) R)

def cyclic_scale_pair_invariant_becoming_stmt : Prop :=
  ∀ {V : Type u} {M : Becoming.Kernel.DissipativeOpen.OrderedScale V}
    (hI : Becoming.Kernel.DissipativeOpen.Interchange M),
    Becoming.Kernel.DissipativeOpen.RightCancellative M →
    ∀ {X₁ : Type v₁} {U₁ : Type w₁} {Y₁ : Type z₁}
      {X₂ : Type v₂} {U₂ : Type w₂} {Y₂ : Type z₂}
      (D₁ : Becoming.Kernel.DissipativeOpen.DiscreteDissipative V M X₁ U₁ Y₁)
      (D₂ : Becoming.Kernel.DissipativeOpen.DiscreteDissipative V M X₂ U₂ Y₂)
      (Allowed : (X₁ × X₂) → (U₁ × U₂) → Prop) (R : V),
    (∀ x₁ x₂ u₁ u₂, Allowed (x₁, x₂) (u₁, u₂) →
      M.le (M.add (D₁.inRate u₁ (D₁.out x₁ u₁)) (D₂.inRate u₂ (D₂.out x₂ u₂)))
        (M.add (D₁.outRate u₁ (D₁.out x₁ u₁)) (D₂.outRate u₂ (D₂.out x₂ u₂)))) →
    Becoming.Kernel.Modal.Closed
      ((Becoming.Kernel.DissipativeOpen.coupledScalePair hI D₁ D₂).allowedStepRel Allowed)
      (fun p => M.le (M.add (D₁.storage p.1) (D₂.storage p.2)) R)

theorem cyclic_scale_pair_invariant_wen_witness :
    cyclic_scale_pair_invariant_wen_stmt.{u, v₁, w₁, z₁, v₂, w₂, z₂} :=
  DaoliKernelExport.cyclic_scale_pair_invariant.{u, v₁, w₁, z₁, v₂, w₂, z₂}

theorem cyclic_scale_pair_invariant_becoming_witness :
    cyclic_scale_pair_invariant_becoming_stmt.{u, v₁, w₁, z₁, v₂, w₂, z₂} :=
  fun {_ _} hI hCancel {_ _ _ _ _ _} D₁ D₂ Allowed R hNeu =>
    (Becoming.Kernel.DissipativeOpen.cyclic_scale_pair_dissipative_invariant
      hI hCancel D₁ D₂ Allowed R hNeu).1

theorem cyclic_scale_pair_invariant_equiv :
    cyclic_scale_pair_invariant_wen_stmt.{u, v₁, w₁, z₁, v₂, w₂, z₂} ↔
    cyclic_scale_pair_invariant_becoming_stmt.{u, v₁, w₁, z₁, v₂, w₂, z₂} :=
  ⟨fun hWen {_} M hI hCancel {_ _ _ _ _ _} D₁ D₂ Allowed R hCyclicNeutral p hp p' ⟨u, hA, h1, h2⟩ =>
    let AllowedK : DaoliKernelExport.Prod _ _ → DaoliKernelExport.Prod _ _ → Prop :=
      fun pk uk => Allowed (pfst _ _ pk, psnd _ _ pk) (pfst _ _ uk, psnd _ _ uk)
    have hNeuK : ∀ pk uk, AllowedK pk uk →
        OS_le.{u} _ (osToKernel M)
          (OS_add.{u} _ (osToKernel M)
            (DD_inRate.{u, v₁, w₁, z₁} _ (osToKernel M) _ _ _ (ddToKernel D₁) (pfst _ _ uk)
              (DD_out.{u, v₁, w₁, z₁} _ (osToKernel M) _ _ _ (ddToKernel D₁) (pfst _ _ pk) (pfst _ _ uk)))
            (DD_inRate.{u, v₂, w₂, z₂} _ (osToKernel M) _ _ _ (ddToKernel D₂) (psnd _ _ uk)
              (DD_out.{u, v₂, w₂, z₂} _ (osToKernel M) _ _ _ (ddToKernel D₂) (psnd _ _ pk) (psnd _ _ uk))))
          (OS_add.{u} _ (osToKernel M)
            (DD_outRate.{u, v₁, w₁, z₁} _ (osToKernel M) _ _ _ (ddToKernel D₁) (pfst _ _ uk)
              (DD_out.{u, v₁, w₁, z₁} _ (osToKernel M) _ _ _ (ddToKernel D₁) (pfst _ _ pk) (pfst _ _ uk)))
            (DD_outRate.{u, v₂, w₂, z₂} _ (osToKernel M) _ _ _ (ddToKernel D₂) (psnd _ _ uk)
              (DD_out.{u, v₂, w₂, z₂} _ (osToKernel M) _ _ _ (ddToKernel D₂) (psnd _ _ pk) (psnd _ _ uk)))) :=
      fun pk uk hAk => by
        cases pk with | mk x₁ x₂ => cases uk with | mk u₁ u₂ => exact hCyclicNeutral x₁ x₂ u₁ u₂ hAk
    hWen _ (osToKernel M) (fun a b c d => deq_iff_eq.mpr (hI a b c d)) (fun _ _ _ => hCancel)
      _ _ _ _ _ _ (ddToKernel D₁) (ddToKernel D₂) AllowedK R hNeuK
      (DaoliKernelExport.Prod.mk p.1 p.2) hp (DaoliKernelExport.Prod.mk p'.1 p'.2)
      (DaoliKernelExport.Exists.mk (DaoliKernelExport.Prod.mk u.1 u.2)
        (DAnd.conj hA (DAnd.conj h1 h2))),
   fun hBec V M hI hCancel X₁ U₁ Y₁ X₂ U₂ Y₂ D₁ D₂ Allowed R hNeu p hp p' hRel => by
    cases M with
    | mk z0 ad le0 hr ht hza haz ha =>
      cases D₁ with
      | mk st1 ot1 sg1 ir1 or1 ds1 =>
        cases D₂ with
        | mk st2 ot2 sg2 ir2 or2 ds2 =>
          cases p with
          | mk x₁ x₂ =>
            cases p' with
            | mk x₁' x₂' =>
              cases hRel with
              | mk u hSt =>
                cases u with
                | mk u₁ u₂ =>
                  cases hSt with
                  | conj hA hB =>
                    cases hB with
                    | conj h1 h2 =>
                      let MB := osOfKernel (DaoliKernelExport.OrderedScale.mk z0 ad le0 hr ht hza haz ha)
                      let DB1 : Becoming.Kernel.DissipativeOpen.DiscreteDissipative V MB X₁ U₁ Y₁ :=
                        ⟨st1, ot1, sg1, ir1, or1, ds1⟩
                      let DB2 : Becoming.Kernel.DissipativeOpen.DiscreteDissipative V MB X₂ U₂ Y₂ :=
                        ⟨st2, ot2, sg2, ir2, or2, ds2⟩
                      let AllowedB : (X₁ × X₂) → (U₁ × U₂) → Prop :=
                        fun pb ub => Allowed (DaoliKernelExport.Prod.mk pb.1 pb.2) (DaoliKernelExport.Prod.mk ub.1 ub.2)
                      exact hBec (fun a b c d => deq_iff_eq.mp (hI a b c d)) (fun {_ _ _} h => hCancel _ _ _ h) DB1 DB2 AllowedB R
                        (fun a₁ a₂ b₁ b₂ hAb =>
                          hNeu (DaoliKernelExport.Prod.mk a₁ a₂) (DaoliKernelExport.Prod.mk b₁ b₂) hAb)
                        (x₁, x₂) hp (x₁', x₂') ⟨(u₁, u₂), hA, h1, h2⟩⟩

-- (11) DiscreteDissipative.stretch_paired_le
def stretch_paired_le_wen_stmt : Prop :=
  ∀ (V : Type u) (M : DaoliKernelExport.OrderedScale.{u} V),
    DaoliKernelExport.Interchange.{u} V M →
    ∀ (X : Type v) (U : Type w) (Y : Type z)
      (D : DaoliKernelExport.DiscreteDissipative.{u, v, w, z} V M X U Y)
      (x : DNat → X) (u : DNat → U),
    (∀ t : DNat, DD_step.{u, v, w, z} V M X U Y D (x t) (u t) (x (DNat.succ t))) →
    ∀ n S : DNat,
      OS_le.{u} V M
        (OS_add.{u} V M (DD_storage.{u, v, w, z} V M X U Y D (x (dadd S n)))
          (OS_sum.{u, 0} V M DNat (DaoliKernelExport.steps S n)
            (fun t => DD_outRate.{u, v, w, z} V M X U Y D (u t) (DD_out.{u, v, w, z} V M X U Y D (x t) (u t)))))
        (OS_add.{u} V M (DD_storage.{u, v, w, z} V M X U Y D (x S))
          (OS_sum.{u, 0} V M DNat (DaoliKernelExport.steps S n)
            (fun t => DD_inRate.{u, v, w, z} V M X U Y D (u t) (DD_out.{u, v, w, z} V M X U Y D (x t) (u t)))))

def stretch_paired_le_becoming_stmt : Prop :=
  ∀ {V : Type u} {M : Becoming.Kernel.DissipativeOpen.OrderedScale V},
    Becoming.Kernel.DissipativeOpen.Interchange M →
    ∀ {X : Type v} {U : Type w} {Y : Type z}
      (D : Becoming.Kernel.DissipativeOpen.DiscreteDissipative V M X U Y)
      (x : Nat → X) (u : Nat → U),
    (∀ t : Nat, D.step (x t) (u t) (x (t + 1))) →
    ∀ n S : Nat,
      M.le (M.add (D.storage (x (S + n)))
            (M.sum (Becoming.steps S n) (fun t => D.outRate (u t) (D.out (x t) (u t)))))
        (M.add (D.storage (x S))
          (M.sum (Becoming.steps S n) (fun t => D.inRate (u t) (D.out (x t) (u t)))))

theorem stretch_paired_le_wen_witness : stretch_paired_le_wen_stmt.{u, v, w, z} :=
  DaoliKernelExport.DiscreteDissipative.stretch_paired_le.{u, v, w, z}

theorem stretch_paired_le_becoming_witness : stretch_paired_le_becoming_stmt.{u, v, w, z} :=
  fun {_ _} hI {_ _ _} D x u hRun n S =>
    Becoming.Kernel.DissipativeOpen.DiscreteDissipative.stretch_paired_le hI D x u hRun n S

theorem stretch_paired_le_equiv :
    stretch_paired_le_wen_stmt.{u, v, w, z} ↔ stretch_paired_le_becoming_stmt.{u, v, w, z} :=
  ⟨fun hWen {V} M hI {_ _ _} D x u hRun n S => by
    have hK := hWen _ (osToKernel M) (fun a b c d => deq_iff_eq.mpr (hI a b c d))
      _ _ _ (ddToKernel D) (fun d => x (natOfDn d)) (fun d => u (natOfDn d))
      (fun t => hRun (natOfDn t)) (dnOfNat n) (dnOfNat S)
    have hAdd : natOfDn (dadd (dnOfNat S) (dnOfNat n)) = S + n := by
      rw [dadd_eq_add, nat_roundtrip, nat_roundtrip]
    have hS : natOfDn (dnOfNat S) = S := nat_roundtrip S
    change M.le (M.add (D.storage (x (natOfDn (dadd (dnOfNat S) (dnOfNat n)))))
          (OS_sum.{u, 0} V (osToKernel M) DNat (DaoliKernelExport.steps (dnOfNat S) (dnOfNat n))
            (fun t => D.outRate (u (natOfDn t)) (D.out (x (natOfDn t)) (u (natOfDn t))))))
        (M.add (D.storage (x (natOfDn (dnOfNat S))))
          (OS_sum.{u, 0} V (osToKernel M) DNat (DaoliKernelExport.steps (dnOfNat S) (dnOfNat n))
            (fun t => D.inRate (u (natOfDn t)) (D.out (x (natOfDn t)) (u (natOfDn t)))))) at hK
    rw [hAdd, hS,
        osSum_steps_toKernel M S n (fun t => D.outRate (u t) (D.out (x t) (u t))),
        osSum_steps_toKernel M S n (fun t => D.inRate (u t) (D.out (x t) (u t)))] at hK
    exact hK,
   fun hBec V M hI X U Y D x u hRun n S => by
    cases M with
    | mk z0 ad le0 hr ht hza haz ha =>
      cases D with
      | mk st ot sg ir orr ds =>
        let MB := osOfKernel (DaoliKernelExport.OrderedScale.mk z0 ad le0 hr ht hza haz ha)
        let DB : Becoming.Kernel.DissipativeOpen.DiscreteDissipative V MB X U Y :=
          ⟨st, ot, sg, ir, orr, ds⟩
        have hB := hBec (fun a b c d => deq_iff_eq.mp (hI a b c d))
          DB (fun k => x (dnOfNat k)) (fun k => u (dnOfNat k))
          (fun t => hRun (dnOfNat t)) (natOfDn n) (natOfDn S)
        have hAdd : dnOfNat (natOfDn S + natOfDn n) = dadd S n := by
          rw [dn_add_eq, dnat_roundtrip, dnat_roundtrip]
        have hS : dnOfNat (natOfDn S) = S := dnat_roundtrip S
        change le0 (ad (sg (x (dnOfNat (natOfDn S + natOfDn n))))
            (Becoming.Kernel.DissipativeOpen.OrderedScale.sum MB (Becoming.steps (natOfDn S) (natOfDn n))
              (fun k => orr (u (dnOfNat k)) (ot (x (dnOfNat k)) (u (dnOfNat k))))))
          (ad (sg (x (dnOfNat (natOfDn S))))
            (Becoming.Kernel.DissipativeOpen.OrderedScale.sum MB (Becoming.steps (natOfDn S) (natOfDn n))
              (fun k => ir (u (dnOfNat k)) (ot (x (dnOfNat k)) (u (dnOfNat k)))))) at hB
        rw [hAdd, hS,
            ← osSum_steps_ofKernel z0 ad le0 hr ht hza haz ha S n (fun t => orr (u t) (ot (x t) (u t))),
            ← osSum_steps_ofKernel z0 ad le0 hr ht hza haz ha S n (fun t => ir (u t) (ot (x t) (u t)))] at hB
        exact hB⟩

-- ============================================================================
-- 4. Axiom-Freedom Checks (Strict 0-Axiom Verification for BO10)
-- ============================================================================

#print axioms le_of_eq_equiv
#print axioms add_assoc_of_interchange_equiv
#print axioms add_left_comm_of_interchange_equiv
#print axioms add_comm_of_interchange_equiv
#print axioms storage_step_le_equiv
#print axioms storage_trace_le_equiv
#print axioms trace_paired_le_equiv
#print axioms neutral_pair_invariant_equiv
#print axioms coupledScalePair_le_equiv
#print axioms cyclic_scale_pair_invariant_equiv
#print axioms stretch_paired_le_equiv

end WenEquivalence.DissipativeOpen
