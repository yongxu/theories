/-
  DissipativeOpenEquiv.lean — Full structural equivalence proof between
  `DaoliKernelExport` + `Part2.DaoliKernelExport` (compiled from
  `daoli-wasm/wen-becoming/耗散.wen` + `耗散下.wen` via `daoli-elab` +
  `daoli-goal` and verified on both frozen `daoli_kernel_wasm.wasm` and
  `wen-kernel.wasm`) and `Becoming.Kernel.DissipativeOpen` (32/32 target
  theorems + `cyclic_scale_pair_invariant` = 33 exported theorems).

  Pure `Init`-only (zero-axiom, hole-free, zero extensionality, zero simplifier)
  structural `↔` bridges: zero theorem cross-citations in `_equiv` proofs
  (`bad_refs = 0`).
-/
import Becoming.Kernel.DissipativeOpen
import WenExport.DissipativeOpenExport

set_option autoImplicit false

namespace WenEquivalence.DissipativeOpen

open DaoliKernelExport

universe u v w z q v₁ w₁ z₁ v₂ w₂ z₂

-- ============================================================================
-- 1. Core Data & Arithmetic Bridges (Part 1: DaoliKernelExport)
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

theorem dle_of_nat_le : ∀ {n m : Nat}, n ≤ m → DaoliKernelExport.Le (dnOfNat n) (dnOfNat m)
  | _, _, .refl => DaoliKernelExport.Le.refl
  | _, _, .step h => DaoliKernelExport.Le.step _ (dle_of_nat_le h)

theorem nat_le_of_dle : ∀ {a b : DNat}, DaoliKernelExport.Le a b → natOfDn a ≤ natOfDn b
  | _, _, .refl => Nat.le_refl _
  | _, _, .step _ h => Nat.le_succ_of_le (nat_le_of_dle h)

theorem dle_iff_le_dn (a b : DNat) : DaoliKernelExport.Le a b ↔ natOfDn a ≤ natOfDn b :=
  ⟨nat_le_of_dle, fun h => by
    have h1 := dle_of_nat_le h
    rw [dnat_roundtrip, dnat_roundtrip] at h1
    exact h1⟩

theorem dle_iff_le (a b : Nat) : DaoliKernelExport.Le (dnOfNat a) (dnOfNat b) ↔ a ≤ b :=
  ⟨fun h => by
    have h1 := nat_le_of_dle h
    rw [nat_roundtrip, nat_roundtrip] at h1
    exact h1,
   dle_of_nat_le⟩

theorem deq_iff_eq {α : Sort _} {a b : α} : DEq α a b ↔ a = b :=
  ⟨fun h => by cases h; rfl, fun h => by cases h; exact DEq.refl⟩

theorem dand_iff_and {P Q : Prop} : DAnd P Q ↔ P ∧ Q :=
  ⟨fun h => by cases h with | conj hp hq => exact ⟨hp, hq⟩,
   fun ⟨hp, hq⟩ => DAnd.conj hp hq⟩

def listToKernel {α : Type q} : _root_.List α → DaoliKernelExport.List.{q} α
  | [] => DaoliKernelExport.List.nil
  | hd :: tl => DaoliKernelExport.List.cons hd (listToKernel tl)

def listOfKernel {α : Type q} : DaoliKernelExport.List.{q} α → _root_.List α
  | DaoliKernelExport.List.nil => []
  | DaoliKernelExport.List.cons hd tl => hd :: listOfKernel tl

theorem list_roundtrip_to {α : Type q} (l : _root_.List α) :
    listOfKernel (listToKernel l) = l := by
  induction l with
  | nil => rfl
  | cons a tl ih => exact congrArg (a :: ·) ih

theorem list_roundtrip_of {α : Type q} (l : DaoliKernelExport.List.{q} α) :
    listToKernel (listOfKernel l) = l := by
  induction l with
  | nil => rfl
  | cons a tl ih => exact congrArg (DaoliKernelExport.List.cons a) ih

theorem mem_toKernel {ι : Type q} {j : ι} :
    ∀ {l : _root_.List ι}, j ∈ l → DaoliKernelExport.Mem.{q} ι j (listToKernel l)
  | _ :: _, .head _ => DaoliKernelExport.Mem.head _
  | _ :: _, .tail _ h => DaoliKernelExport.Mem.tail _ _ (mem_toKernel h)

theorem mem_ofKernel_list {ι : Type q} {j : ι} :
    ∀ {l : DaoliKernelExport.List.{q} ι}, DaoliKernelExport.Mem.{q} ι j l → j ∈ listOfKernel l
  | DaoliKernelExport.List.cons _ _, .head _ => .head _
  | DaoliKernelExport.List.cons _ _, .tail _ _ h => .tail _ (mem_ofKernel_list h)

theorem listMap_toKernel {A : Type q} {B : Type w} (σ : A → B) (l : _root_.List A) :
    DaoliKernelExport.listMap.{q, w} A B σ (listToKernel l) = listToKernel (l.map σ) := by
  induction l with
  | nil => rfl
  | cons a tl ih => exact congrArg (DaoliKernelExport.List.cons (σ a)) ih

theorem listMap_ofKernel {A : Type q} {B : Type w} (σ : A → B) (l : DaoliKernelExport.List.{q} A) :
    listOfKernel (DaoliKernelExport.listMap.{q, w} A B σ l) = (listOfKernel l).map σ := by
  induction l with
  | nil => rfl
  | cons a tl ih => exact congrArg (σ a :: ·) ih

theorem perm_toKernel {ι : Type q} :
    ∀ {l₁ l₂ : _root_.List ι}, l₁.Perm l₂ →
      DaoliKernelExport.Perm.{q} ι (listToKernel l₁) (listToKernel l₂)
  | _, _, .nil => DaoliKernelExport.Perm.nil
  | _, _, .cons x h => DaoliKernelExport.Perm.cons x _ _ (perm_toKernel h)
  | _, _, .swap x y l => DaoliKernelExport.Perm.swap x y (listToKernel l)
  | _, _, .trans h1 h2 => DaoliKernelExport.Perm.trans _ _ _ (perm_toKernel h1) (perm_toKernel h2)

theorem perm_ofKernel {ι : Type q} :
    ∀ {l₁ l₂ : DaoliKernelExport.List.{q} ι},
      DaoliKernelExport.Perm.{q} ι l₁ l₂ → (listOfKernel l₁).Perm (listOfKernel l₂)
  | _, _, .nil => .nil
  | _, _, .cons x _ _ h => .cons x (perm_ofKernel h)
  | _, _, .swap x y l => .swap x y (listOfKernel l)
  | _, _, .trans _ _ _ h1 h2 => .trans (perm_ofKernel h1) (perm_ofKernel h2)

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
  zero_add := fun a => match M with
    | DaoliKernelExport.OrderedScale.mk _ _ _ _ _ hza _ _ => deq_iff_eq.mp (hza a)
  add_zero := fun a => match M with
    | DaoliKernelExport.OrderedScale.mk _ _ _ _ _ _ haz _ => deq_iff_eq.mp (haz a)
  add_le_add := fun h1 h2 => OS_add_le.{u} V M _ _ _ _ h1 h2

noncomputable def ddToKernel {V : Type u}
    {M : Becoming.Kernel.DissipativeOpen.OrderedScale V}
    {X : Type v} {U : Type w} {Y : Type z}
    (D : Becoming.Kernel.DissipativeOpen.DiscreteDissipative V M X U Y) :
    DaoliKernelExport.DiscreteDissipative.{u, v, w, z} V (osToKernel M) X U Y :=
  DaoliKernelExport.DiscreteDissipative.mk
    D.step D.out D.storage D.inRate D.outRate D.dissipative

noncomputable def ddNatToKernel {X : Type v} {U : Type w} {Y : Type z}
    (D : Becoming.Kernel.DissipativeOpen.DiscreteDissipative Nat Becoming.Kernel.DissipativeOpen.natOrderedScale X U Y) :
    DaoliKernelExport.DiscreteDissipative.{0, v, w, z} DNat DaoliKernelExport.natOrderedScale X U Y :=
  DaoliKernelExport.DiscreteDissipative.mk
    D.step D.out (fun x => dnOfNat (D.storage x))
    (fun u y => dnOfNat (D.inRate u y)) (fun u y => dnOfNat (D.outRate u y))
    (fun x u x' h => by
      have hD := D.dissipative x u x' h
      change DaoliKernelExport.Le (dadd (dnOfNat (D.storage x')) (dnOfNat (D.outRate u (D.out x u))))
        (dadd (dnOfNat (D.storage x)) (dnOfNat (D.inRate u (D.out x u))))
      rw [← dn_add_eq, ← dn_add_eq]
      exact dle_of_nat_le hD)

noncomputable def ddNatOfKernel {X : Type v} {U : Type w} {Y : Type z}
    (D : DaoliKernelExport.DiscreteDissipative.{0, v, w, z} DNat DaoliKernelExport.natOrderedScale X U Y) :
    Becoming.Kernel.DissipativeOpen.DiscreteDissipative Nat Becoming.Kernel.DissipativeOpen.natOrderedScale X U Y where
  step := DD_step.{0, v, w, z} DNat DaoliKernelExport.natOrderedScale X U Y D
  out := DD_out.{0, v, w, z} DNat DaoliKernelExport.natOrderedScale X U Y D
  storage := fun x => natOfDn (DD_storage.{0, v, w, z} DNat DaoliKernelExport.natOrderedScale X U Y D x)
  inRate := fun u y => natOfDn (DD_inRate.{0, v, w, z} DNat DaoliKernelExport.natOrderedScale X U Y D u y)
  outRate := fun u y => natOfDn (DD_outRate.{0, v, w, z} DNat DaoliKernelExport.natOrderedScale X U Y D u y)
  dissipative := fun x u x' h => by
    have hD := DD_dissipative.{0, v, w, z} DNat DaoliKernelExport.natOrderedScale X U Y D x u x' h
    have hN := nat_le_of_dle hD
    change natOfDn (dadd (DD_storage.{0, v, w, z} DNat DaoliKernelExport.natOrderedScale X U Y D x')
        (DD_outRate.{0, v, w, z} DNat DaoliKernelExport.natOrderedScale X U Y D u
          (DD_out.{0, v, w, z} DNat DaoliKernelExport.natOrderedScale X U Y D x u))) ≤
      natOfDn (dadd (DD_storage.{0, v, w, z} DNat DaoliKernelExport.natOrderedScale X U Y D x)
        (DD_inRate.{0, v, w, z} DNat DaoliKernelExport.natOrderedScale X U Y D u
          (DD_out.{0, v, w, z} DNat DaoliKernelExport.natOrderedScale X U Y D x u))) at hN
    rw [dadd_eq_add, dadd_eq_add] at hN
    exact hN

noncomputable def netToKernel {V : Type u}
    {M : Becoming.Kernel.DissipativeOpen.OrderedScale V}
    {ι : Type q} {X : Type v} {U : Type w}
    (N : Becoming.Kernel.DissipativeOpen.Network V M ι X U) :
    DaoliKernelExport.Network.{u, q, v, w} V (osToKernel M) ι X U :=
  DaoliKernelExport.Network.mk
    (listToKernel N.nodes) N.step N.storage N.inRate N.outRate
    (fun j hj x u x' h => N.dissipative j (by
      have hm := mem_ofKernel_list hj
      rw [list_roundtrip_to] at hm
      exact hm) x u x' h)

theorem osTimes_toKernel {V : Type u}
    (M : Becoming.Kernel.DissipativeOpen.OrderedScale V) (m : Nat) (a : V) :
    OS_times.{u} V (osToKernel M) (dnOfNat m) a = M.times m a := by
  induction m with
  | zero => rfl
  | succ k ih =>
    change M.add (OS_times.{u} V (osToKernel M) (dnOfNat k) a) a = M.add (M.times k a) a
    rw [ih]

theorem osTimes_ofKernel {V : Type u}
    (M : DaoliKernelExport.OrderedScale.{u} V) (m : DNat) (a : V) :
    OS_times.{u} V M m a = (osOfKernel M).times (natOfDn m) a := by
  induction m with
  | zero => rfl
  | succ k ih =>
    change OS_add.{u} V M (OS_times.{u} V M k a) a = OS_add.{u} V M ((osOfKernel M).times (natOfDn k) a) a
    rw [ih]

theorem osSum_list_toKernel {V : Type u}
    (M : Becoming.Kernel.DissipativeOpen.OrderedScale V) {ι : Type q}
    (l : _root_.List ι) (f : ι → V) :
    OS_sum.{u, q} V (osToKernel M) ι (listToKernel l) f = M.sum l f := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    change M.add (f a) (OS_sum.{u, q} V (osToKernel M) ι (listToKernel tl) f) = M.add (f a) (M.sum tl f)
    rw [ih]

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

theorem total_toKernel {α : Type} (l : _root_.List α) (q0 : α → Nat) :
    natOfDn (DaoliKernelExport.total.{0} α (listToKernel.{0} l) (fun x => dnOfNat (q0 x))) = Becoming.total l q0 := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    change natOfDn (dadd (dnOfNat (q0 hd)) (DaoliKernelExport.total.{0} α (listToKernel.{0} tl) (fun x => dnOfNat (q0 x)))) =
      q0 hd + Becoming.total tl q0
    rw [dadd_eq_add, nat_roundtrip, ih]

theorem total_ofKernel {α : Type} (l : DaoliKernelExport.List.{0} α) (q0 : α → DNat) :
    natOfDn (DaoliKernelExport.total.{0} α l q0) = Becoming.total (listOfKernel.{0} l) (fun x => natOfDn (q0 x)) := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    change natOfDn (dadd (q0 hd) (DaoliKernelExport.total.{0} α tl q0)) =
      natOfDn (q0 hd) + Becoming.total (listOfKernel.{0} tl) (fun x => natOfDn (q0 x))
    rw [dadd_eq_add, ih]

-- ============================================================================
-- 1b. Part 2 Bridges (Part2.DaoliKernelExport)
-- ============================================================================

def dn2OfNat : Nat → Part2.DaoliKernelExport.DNat
  | 0 => Part2.DaoliKernelExport.DNat.zero
  | n + 1 => Part2.DaoliKernelExport.DNat.succ (dn2OfNat n)

def natOfDn2 : Part2.DaoliKernelExport.DNat → Nat
  | Part2.DaoliKernelExport.DNat.zero => 0
  | Part2.DaoliKernelExport.DNat.succ n => natOfDn2 n + 1

theorem nat2_roundtrip (n : Nat) : natOfDn2 (dn2OfNat n) = n := by
  induction n with
  | zero => rfl
  | succ _ ih => exact congrArg Nat.succ ih

theorem dnat2_roundtrip (n : Part2.DaoliKernelExport.DNat) : dn2OfNat (natOfDn2 n) = n := by
  induction n with
  | zero => rfl
  | succ _ ih => exact congrArg Part2.DaoliKernelExport.DNat.succ ih

theorem dadd2_eq_add (a b : Part2.DaoliKernelExport.DNat) :
    natOfDn2 (Part2.DaoliKernelExport.dadd a b) = natOfDn2 a + natOfDn2 b := by
  induction a with
  | zero => exact (Nat.zero_add (natOfDn2 b)).symm
  | succ a ih =>
    change natOfDn2 (Part2.DaoliKernelExport.dadd a b) + 1 = (natOfDn2 a + 1) + natOfDn2 b
    rw [ih, Nat.succ_add]

theorem dn2_add_eq (a b : Nat) :
    dn2OfNat (a + b) = Part2.DaoliKernelExport.dadd (dn2OfNat a) (dn2OfNat b) := by
  have h : natOfDn2 (dn2OfNat (a + b)) = natOfDn2 (Part2.DaoliKernelExport.dadd (dn2OfNat a) (dn2OfNat b)) := by
    rw [nat2_roundtrip, dadd2_eq_add, nat2_roundtrip, nat2_roundtrip]
  have h' := congrArg dn2OfNat h
  rw [dnat2_roundtrip, dnat2_roundtrip] at h'
  exact h'

theorem dmul2_eq_mul (w a : Part2.DaoliKernelExport.DNat) :
    natOfDn2 (Part2.DaoliKernelExport.dmul w a) = natOfDn2 w * natOfDn2 a := by
  induction a with
  | zero => exact (Nat.mul_zero (natOfDn2 w)).symm
  | succ a ih =>
    change natOfDn2 (Part2.DaoliKernelExport.dadd (Part2.DaoliKernelExport.dmul w a) w) =
      natOfDn2 w * (natOfDn2 a + 1)
    rw [dadd2_eq_add, ih, Nat.mul_succ]

theorem dn2_mul_eq (w a : Nat) :
    dn2OfNat (w * a) = Part2.DaoliKernelExport.dmul (dn2OfNat w) (dn2OfNat a) := by
  have h : natOfDn2 (dn2OfNat (w * a)) = natOfDn2 (Part2.DaoliKernelExport.dmul (dn2OfNat w) (dn2OfNat a)) := by
    rw [nat2_roundtrip, dmul2_eq_mul, nat2_roundtrip, nat2_roundtrip]
  have h' := congrArg dn2OfNat h
  rw [dnat2_roundtrip, dnat2_roundtrip] at h'
  exact h'

theorem dle2_of_nat_le : ∀ {n m : Nat}, n ≤ m → Part2.DaoliKernelExport.Le (dn2OfNat n) (dn2OfNat m)
  | _, _, .refl => Part2.DaoliKernelExport.Le.refl
  | _, _, .step h => Part2.DaoliKernelExport.Le.step _ (dle2_of_nat_le h)

theorem nat_le_of_dle2 : ∀ {a b : Part2.DaoliKernelExport.DNat}, Part2.DaoliKernelExport.Le a b → natOfDn2 a ≤ natOfDn2 b
  | _, _, .refl => Nat.le_refl _
  | _, _, .step _ h => Nat.le_succ_of_le (nat_le_of_dle2 h)

theorem dle2_iff_le_dn (a b : Part2.DaoliKernelExport.DNat) :
    Part2.DaoliKernelExport.Le a b ↔ natOfDn2 a ≤ natOfDn2 b :=
  ⟨nat_le_of_dle2, fun h => by
    have h1 := dle2_of_nat_le h
    rw [dnat2_roundtrip, dnat2_roundtrip] at h1
    exact h1⟩

theorem dle2_iff_le (a b : Nat) :
    Part2.DaoliKernelExport.Le (dn2OfNat a) (dn2OfNat b) ↔ a ≤ b :=
  ⟨fun h => by
    have h1 := nat_le_of_dle2 h
    rw [nat2_roundtrip, nat2_roundtrip] at h1
    exact h1,
   dle2_of_nat_le⟩

theorem deq2_iff_eq {α : Sort _} {a b : α} : Part2.DaoliKernelExport.DEq α a b ↔ a = b :=
  ⟨fun h => by cases h; rfl, fun h => by cases h; exact Part2.DaoliKernelExport.DEq.refl⟩

def list2ToKernel {α : Type q} : _root_.List α → Part2.DaoliKernelExport.List.{q} α
  | [] => Part2.DaoliKernelExport.List.nil
  | hd :: tl => Part2.DaoliKernelExport.List.cons hd (list2ToKernel tl)

def list2OfKernel {α : Type q} : Part2.DaoliKernelExport.List.{q} α → _root_.List α
  | Part2.DaoliKernelExport.List.nil => []
  | Part2.DaoliKernelExport.List.cons hd tl => hd :: list2OfKernel tl

theorem trace2ToKernel {S : Type v} {A : Type w}
    {P : Generative.Process S A} {PK : Part2.DaoliKernelExport.Process.{v, w} S A}
    (hStep : ∀ s a t, P.step s a t → Part2.DaoliKernelExport.Process.step.{v, w} S A PK s a t) :
    ∀ {s t : S} {as : _root_.List A},
      Generative.Trace P s as t → Part2.DaoliKernelExport.Trace.{v, w} S A PK s (list2ToKernel as) t
  | _, _, _, .nil s0 => Part2.DaoliKernelExport.Trace.nil s0
  | _, _, _, .cons hSt hRest =>
    Part2.DaoliKernelExport.Trace.cons _ _ _ _ _ (hStep _ _ _ hSt) (trace2ToKernel hStep hRest)

theorem trace2OfKernel {S : Type v} {A : Type w}
    {P : Generative.Process S A} {PK : Part2.DaoliKernelExport.Process.{v, w} S A}
    (hStep : ∀ s a t, Part2.DaoliKernelExport.Process.step.{v, w} S A PK s a t → P.step s a t) :
    ∀ {s t : S} {as : Part2.DaoliKernelExport.List.{w} A},
      Part2.DaoliKernelExport.Trace.{v, w} S A PK s as t → Generative.Trace P s (list2OfKernel as) t
  | _, _, _, .nil s0 => Generative.Trace.nil s0
  | _, _, _, .cons _ _ _ _ _ hSt hRest =>
    Generative.Trace.cons (hStep _ _ _ hSt) (trace2OfKernel hStep hRest)

noncomputable def os2ToKernel {V : Type u}
    (M : Becoming.Kernel.DissipativeOpen.OrderedScale V) :
    Part2.DaoliKernelExport.OrderedScale.{u} V :=
  Part2.DaoliKernelExport.OrderedScale.mk
    M.zero M.add M.le M.le_refl (fun _ _ _ => M.le_trans)
    (fun a => deq2_iff_eq.mpr (M.zero_add a))
    (fun a => deq2_iff_eq.mpr (M.add_zero a))
    (fun _ _ _ _ => M.add_le_add)

noncomputable def os2OfKernel {V : Type u}
    (M : Part2.DaoliKernelExport.OrderedScale.{u} V) :
    Becoming.Kernel.DissipativeOpen.OrderedScale V where
  zero := Part2.DaoliKernelExport.OS_zero.{u} V M
  add := Part2.DaoliKernelExport.OS_add.{u} V M
  le := Part2.DaoliKernelExport.OS_le.{u} V M
  le_refl := Part2.DaoliKernelExport.OS_le_refl.{u} V M
  le_trans := fun h1 h2 => Part2.DaoliKernelExport.OS_le_t.{u} V M _ _ _ h1 h2
  zero_add := fun a => match M with
    | Part2.DaoliKernelExport.OrderedScale.mk _ _ _ _ _ hza _ _ => deq2_iff_eq.mp (hza a)
  add_zero := fun a => match M with
    | Part2.DaoliKernelExport.OrderedScale.mk _ _ _ _ _ _ haz _ => deq2_iff_eq.mp (haz a)
  add_le_add := fun h1 h2 => Part2.DaoliKernelExport.OS_add_le.{u} V M _ _ _ _ h1 h2

noncomputable def dd2ToKernel {V : Type u}
    {M : Becoming.Kernel.DissipativeOpen.OrderedScale V}
    {X : Type v} {U : Type w} {Y : Type z}
    (D : Becoming.Kernel.DissipativeOpen.DiscreteDissipative V M X U Y) :
    Part2.DaoliKernelExport.DiscreteDissipative.{u, v, w, z} V (os2ToKernel M) X U Y :=
  Part2.DaoliKernelExport.DiscreteDissipative.mk
    D.step D.out D.storage D.inRate D.outRate D.dissipative

noncomputable def dd2NatToKernel {X : Type v} {U : Type w} {Y : Type z}
    (D : Becoming.Kernel.DissipativeOpen.DiscreteDissipative Nat Becoming.Kernel.DissipativeOpen.natOrderedScale X U Y) :
    Part2.DaoliKernelExport.DiscreteDissipative.{0, v, w, z} Part2.DaoliKernelExport.DNat Part2.DaoliKernelExport.natOrderedScale X U Y :=
  Part2.DaoliKernelExport.DiscreteDissipative.mk
    D.step D.out (fun x => dn2OfNat (D.storage x))
    (fun u y => dn2OfNat (D.inRate u y)) (fun u y => dn2OfNat (D.outRate u y))
    (fun x u x' h => by
      have hD := D.dissipative x u x' h
      change Part2.DaoliKernelExport.Le (Part2.DaoliKernelExport.dadd (dn2OfNat (D.storage x')) (dn2OfNat (D.outRate u (D.out x u))))
        (Part2.DaoliKernelExport.dadd (dn2OfNat (D.storage x)) (dn2OfNat (D.inRate u (D.out x u))))
      rw [← dn2_add_eq, ← dn2_add_eq]
      exact dle2_of_nat_le hD)

noncomputable def dd2NatOfKernel {X : Type v} {U : Type w} {Y : Type z}
    (D : Part2.DaoliKernelExport.DiscreteDissipative.{0, v, w, z} Part2.DaoliKernelExport.DNat Part2.DaoliKernelExport.natOrderedScale X U Y) :
    Becoming.Kernel.DissipativeOpen.DiscreteDissipative Nat Becoming.Kernel.DissipativeOpen.natOrderedScale X U Y where
  step := Part2.DaoliKernelExport.DD_step.{0, v, w, z} Part2.DaoliKernelExport.DNat Part2.DaoliKernelExport.natOrderedScale X U Y D
  out := Part2.DaoliKernelExport.DD_out.{0, v, w, z} Part2.DaoliKernelExport.DNat Part2.DaoliKernelExport.natOrderedScale X U Y D
  storage := fun x => natOfDn2 (Part2.DaoliKernelExport.DD_storage.{0, v, w, z} Part2.DaoliKernelExport.DNat Part2.DaoliKernelExport.natOrderedScale X U Y D x)
  inRate := fun u y => natOfDn2 (Part2.DaoliKernelExport.DD_inRate.{0, v, w, z} Part2.DaoliKernelExport.DNat Part2.DaoliKernelExport.natOrderedScale X U Y D u y)
  outRate := fun u y => natOfDn2 (Part2.DaoliKernelExport.DD_outRate.{0, v, w, z} Part2.DaoliKernelExport.DNat Part2.DaoliKernelExport.natOrderedScale X U Y D u y)
  dissipative := fun x u x' h => by
    have hD := Part2.DaoliKernelExport.DD_dissipative.{0, v, w, z} Part2.DaoliKernelExport.DNat Part2.DaoliKernelExport.natOrderedScale X U Y D x u x' h
    have hN := nat_le_of_dle2 hD
    change natOfDn2 (Part2.DaoliKernelExport.dadd
        (Part2.DaoliKernelExport.DD_storage.{0, v, w, z} Part2.DaoliKernelExport.DNat Part2.DaoliKernelExport.natOrderedScale X U Y D x')
        (Part2.DaoliKernelExport.DD_outRate.{0, v, w, z} Part2.DaoliKernelExport.DNat Part2.DaoliKernelExport.natOrderedScale X U Y D u
          (Part2.DaoliKernelExport.DD_out.{0, v, w, z} Part2.DaoliKernelExport.DNat Part2.DaoliKernelExport.natOrderedScale X U Y D x u))) ≤
      natOfDn2 (Part2.DaoliKernelExport.dadd
        (Part2.DaoliKernelExport.DD_storage.{0, v, w, z} Part2.DaoliKernelExport.DNat Part2.DaoliKernelExport.natOrderedScale X U Y D x)
        (Part2.DaoliKernelExport.DD_inRate.{0, v, w, z} Part2.DaoliKernelExport.DNat Part2.DaoliKernelExport.natOrderedScale X U Y D u
          (Part2.DaoliKernelExport.DD_out.{0, v, w, z} Part2.DaoliKernelExport.DNat Part2.DaoliKernelExport.natOrderedScale X U Y D x u))) at hN
    rw [dadd2_eq_add, dadd2_eq_add] at hN
    exact hN

private theorem dd2NatTo_storage {X : Type v} {U : Type w} {Y : Type z}
    (D : Becoming.Kernel.DissipativeOpen.DiscreteDissipative Nat Becoming.Kernel.DissipativeOpen.natOrderedScale X U Y) (x : X) :
    natOfDn2 (Part2.DaoliKernelExport.DD_storage.{0, v, w, z} Part2.DaoliKernelExport.DNat Part2.DaoliKernelExport.natOrderedScale X U Y (dd2NatToKernel D) x) =
      D.storage x :=
  nat2_roundtrip (D.storage x)

private theorem dd2NatTo_inRate {X : Type v} {U : Type w} {Y : Type z}
    (D : Becoming.Kernel.DissipativeOpen.DiscreteDissipative Nat Becoming.Kernel.DissipativeOpen.natOrderedScale X U Y) (u : U) (y : Y) :
    natOfDn2 (Part2.DaoliKernelExport.DD_inRate.{0, v, w, z} Part2.DaoliKernelExport.DNat Part2.DaoliKernelExport.natOrderedScale X U Y (dd2NatToKernel D) u y) =
      D.inRate u y :=
  nat2_roundtrip (D.inRate u y)

private theorem dd2NatTo_outRate {X : Type v} {U : Type w} {Y : Type z}
    (D : Becoming.Kernel.DissipativeOpen.DiscreteDissipative Nat Becoming.Kernel.DissipativeOpen.natOrderedScale X U Y) (u : U) (y : Y) :
    natOfDn2 (Part2.DaoliKernelExport.DD_outRate.{0, v, w, z} Part2.DaoliKernelExport.DNat Part2.DaoliKernelExport.natOrderedScale X U Y (dd2NatToKernel D) u y) =
      D.outRate u y :=
  nat2_roundtrip (D.outRate u y)

private theorem dd2NatOf_storage {X : Type v} {U : Type w} {Y : Type z}
    (D : Part2.DaoliKernelExport.DiscreteDissipative.{0, v, w, z} Part2.DaoliKernelExport.DNat Part2.DaoliKernelExport.natOrderedScale X U Y) (x : X) :
    dn2OfNat ((dd2NatOfKernel D).storage x) =
      Part2.DaoliKernelExport.DD_storage.{0, v, w, z} Part2.DaoliKernelExport.DNat Part2.DaoliKernelExport.natOrderedScale X U Y D x :=
  dnat2_roundtrip _

private theorem dd2NatOf_inRate {X : Type v} {U : Type w} {Y : Type z}
    (D : Part2.DaoliKernelExport.DiscreteDissipative.{0, v, w, z} Part2.DaoliKernelExport.DNat Part2.DaoliKernelExport.natOrderedScale X U Y) (u : U) (y : Y) :
    dn2OfNat ((dd2NatOfKernel D).inRate u y) =
      Part2.DaoliKernelExport.DD_inRate.{0, v, w, z} Part2.DaoliKernelExport.DNat Part2.DaoliKernelExport.natOrderedScale X U Y D u y :=
  dnat2_roundtrip _

private theorem dd2NatOf_outRate {X : Type v} {U : Type w} {Y : Type z}
    (D : Part2.DaoliKernelExport.DiscreteDissipative.{0, v, w, z} Part2.DaoliKernelExport.DNat Part2.DaoliKernelExport.natOrderedScale X U Y) (u : U) (y : Y) :
    dn2OfNat ((dd2NatOfKernel D).outRate u y) =
      Part2.DaoliKernelExport.DD_outRate.{0, v, w, z} Part2.DaoliKernelExport.DNat Part2.DaoliKernelExport.natOrderedScale X U Y D u y :=
  dnat2_roundtrip _

theorem steps2_toKernel : ∀ (n S : Nat),
    list2ToKernel ((Becoming.steps S n).map dn2OfNat) =
      Part2.DaoliKernelExport.steps (dn2OfNat S) (dn2OfNat n)
  | 0, _ => rfl
  | n + 1, S =>
    congrArg (Part2.DaoliKernelExport.List.cons (dn2OfNat S)) (steps2_toKernel n (S + 1))

theorem steps2_ofKernel : ∀ (n S : Part2.DaoliKernelExport.DNat),
    (list2OfKernel (Part2.DaoliKernelExport.steps S n)).map natOfDn2 =
      Becoming.steps (natOfDn2 S) (natOfDn2 n)
  | Part2.DaoliKernelExport.DNat.zero, _ => rfl
  | Part2.DaoliKernelExport.DNat.succ n, S =>
    congrArg (natOfDn2 S :: ·) (steps2_ofKernel n (Part2.DaoliKernelExport.DNat.succ S))

theorem osSum2_steps_toKernel {V : Type u}
    (M : Becoming.Kernel.DissipativeOpen.OrderedScale V)
    (S n : Nat) (f : Nat → V) :
    Part2.DaoliKernelExport.OS_sum.{u, 0} V (os2ToKernel M) Part2.DaoliKernelExport.DNat
        (Part2.DaoliKernelExport.steps (dn2OfNat S) (dn2OfNat n)) (fun d => f (natOfDn2 d)) =
      M.sum (Becoming.steps S n) f := by
  rw [← steps2_toKernel n S]
  induction (Becoming.steps S n) with
  | nil => rfl
  | cons a tl ih =>
    change M.add (f (natOfDn2 (dn2OfNat a)))
        (Part2.DaoliKernelExport.OS_sum.{u, 0} V (os2ToKernel M) Part2.DaoliKernelExport.DNat
          (list2ToKernel (tl.map dn2OfNat)) (fun d => f (natOfDn2 d))) =
      M.add (f a) (M.sum tl f)
    rw [nat2_roundtrip, ih]

theorem osSum2_steps_ofKernel {V : Type u}
    (z0 : V) (ad : V → V → V) (le0 : V → V → Prop)
    (hr : ∀ a, le0 a a)
    (ht : ∀ a b c, le0 a b → le0 b c → le0 a c)
    (hza : ∀ a, Part2.DaoliKernelExport.DEq V (ad z0 a) a)
    (haz : ∀ a, Part2.DaoliKernelExport.DEq V (ad a z0) a)
    (ha : ∀ a b c d, le0 a b → le0 c d → le0 (ad a c) (ad b d))
    (S n : Part2.DaoliKernelExport.DNat) (f : Part2.DaoliKernelExport.DNat → V) :
    Part2.DaoliKernelExport.OS_sum.{u, 0} V
        (Part2.DaoliKernelExport.OrderedScale.mk z0 ad le0 hr ht hza haz ha)
        Part2.DaoliKernelExport.DNat (Part2.DaoliKernelExport.steps S n) f =
      Becoming.Kernel.DissipativeOpen.OrderedScale.sum
        (os2OfKernel (Part2.DaoliKernelExport.OrderedScale.mk z0 ad le0 hr ht hza haz ha))
        (Becoming.steps (natOfDn2 S) (natOfDn2 n)) (fun k => f (dn2OfNat k)) := by
  rw [← steps2_ofKernel n S]
  induction (Part2.DaoliKernelExport.steps S n) with
  | nil => rfl
  | cons a tl ih =>
    change ad (f a) (Part2.DaoliKernelExport.OS_sum.{u, 0} V
        (Part2.DaoliKernelExport.OrderedScale.mk z0 ad le0 hr ht hza haz ha)
        Part2.DaoliKernelExport.DNat tl f) =
      ad (f (dn2OfNat (natOfDn2 a)))
        (Becoming.Kernel.DissipativeOpen.OrderedScale.sum
          (os2OfKernel (Part2.DaoliKernelExport.OrderedScale.mk z0 ad le0 hr ht hza haz ha))
          ((list2OfKernel tl).map natOfDn2) (fun k => f (dn2OfNat k)))
    rw [dnat2_roundtrip, ih]

theorem total2_steps_toKernel (S n : Nat) (f : Nat → Nat) :
    natOfDn2 (Part2.DaoliKernelExport.total.{0} Part2.DaoliKernelExport.DNat
        (Part2.DaoliKernelExport.steps (dn2OfNat S) (dn2OfNat n))
        (fun d => dn2OfNat (f (natOfDn2 d)))) =
      Becoming.total (Becoming.steps S n) f := by
  rw [← steps2_toKernel n S]
  induction (Becoming.steps S n) with
  | nil => rfl
  | cons a tl ih =>
    change natOfDn2 (Part2.DaoliKernelExport.dadd (dn2OfNat (f (natOfDn2 (dn2OfNat a))))
        (Part2.DaoliKernelExport.total.{0} Part2.DaoliKernelExport.DNat
          (list2ToKernel (tl.map dn2OfNat)) (fun d => dn2OfNat (f (natOfDn2 d))))) =
      f a + Becoming.total tl f
    rw [dadd2_eq_add, nat2_roundtrip, nat2_roundtrip, ih]

theorem total2_steps_ofKernel (S n : Part2.DaoliKernelExport.DNat)
    (f : Part2.DaoliKernelExport.DNat → Part2.DaoliKernelExport.DNat) :
    natOfDn2 (Part2.DaoliKernelExport.total.{0} Part2.DaoliKernelExport.DNat
        (Part2.DaoliKernelExport.steps S n) f) =
      Becoming.total (Becoming.steps (natOfDn2 S) (natOfDn2 n)) (fun k => natOfDn2 (f (dn2OfNat k))) := by
  rw [← steps2_ofKernel n S]
  induction (Part2.DaoliKernelExport.steps S n) with
  | nil => rfl
  | cons a tl ih =>
    change natOfDn2 (Part2.DaoliKernelExport.dadd (f a)
        (Part2.DaoliKernelExport.total.{0} Part2.DaoliKernelExport.DNat tl f)) =
      natOfDn2 (f (dn2OfNat (natOfDn2 a))) +
        Becoming.total ((list2OfKernel tl).map natOfDn2) (fun k => natOfDn2 (f (dn2OfNat k)))
    rw [dadd2_eq_add, dnat2_roundtrip, ih]

private noncomputable def pfst2 {A : Type v₁} {B : Type v₂} (p : Part2.DaoliKernelExport.Prod.{v₁, v₂} A B) : A :=
  Part2.DaoliKernelExport.fstProd.{v₁, v₂} A B p

private noncomputable def psnd2 {A : Type v₁} {B : Type v₂} (p : Part2.DaoliKernelExport.Prod.{v₁, v₂} A B) : B :=
  Part2.DaoliKernelExport.sndProd.{v₁, v₂} A B p

private def coupled_rel2 (V : Type u) (M : Part2.DaoliKernelExport.OrderedScale.{u} V)
    (X₁ : Type v₁) (U₁ : Type w₁) (Y₁ : Type z₁)
    (X₂ : Type v₂) (U₂ : Type w₂) (Y₂ : Type z₂)
    (D₁ : Part2.DaoliKernelExport.DiscreteDissipative.{u, v₁, w₁, z₁} V M X₁ U₁ Y₁)
    (D₂ : Part2.DaoliKernelExport.DiscreteDissipative.{u, v₂, w₂, z₂} V M X₂ U₂ Y₂)
    (Allowed : Part2.DaoliKernelExport.Prod.{v₁, v₂} X₁ X₂ → Part2.DaoliKernelExport.Prod.{w₁, w₂} U₁ U₂ → Prop)
    (p p' : Part2.DaoliKernelExport.Prod.{v₁, v₂} X₁ X₂) : Prop :=
  Part2.DaoliKernelExport.Exists.{max w₁ w₂ + 1} (Part2.DaoliKernelExport.Prod.{w₁, w₂} U₁ U₂) (fun u =>
    Part2.DaoliKernelExport.DAnd (Allowed p u)
      (Part2.DaoliKernelExport.DAnd
        (Part2.DaoliKernelExport.DD_step.{u, v₁, w₁, z₁} V M X₁ U₁ Y₁ D₁ (pfst2 p) (pfst2 u) (pfst2 p'))
        (Part2.DaoliKernelExport.DD_step.{u, v₂, w₂, z₂} V M X₂ U₂ Y₂ D₂ (psnd2 p) (psnd2 u) (psnd2 p'))))

private def coupled_sublevel2 (V : Type u) (M : Part2.DaoliKernelExport.OrderedScale.{u} V)
    (X₁ : Type v₁) (X₂ : Type v₂)
    (sg₁ : X₁ → V) (sg₂ : X₂ → V) (R : V)
    (p : Part2.DaoliKernelExport.Prod.{v₁, v₂} X₁ X₂) : Prop :=
  Part2.DaoliKernelExport.OS_le.{u} V M
    (Part2.DaoliKernelExport.OS_add.{u} V M (sg₁ (pfst2 p)) (sg₂ (psnd2 p))) R

private theorem prodTrace2ToKernel
    {X₁ : Type v₁} {U₁ : Type w₁} {X₂ : Type v₂} {U₂ : Type w₂}
    {P : Generative.Process (X₁ × X₂) (U₁ × U₂)}
    {PK : Part2.DaoliKernelExport.Process.{max v₁ v₂, max w₁ w₂}
      (Part2.DaoliKernelExport.Prod.{v₁, v₂} X₁ X₂) (Part2.DaoliKernelExport.Prod.{w₁, w₂} U₁ U₂)}
    (hStep : ∀ s u t, P.step s u t →
      Part2.DaoliKernelExport.Process.step.{max v₁ v₂, max w₁ w₂} _ _ PK
        (Part2.DaoliKernelExport.Prod.mk s.1 s.2)
        (Part2.DaoliKernelExport.Prod.mk u.1 u.2)
        (Part2.DaoliKernelExport.Prod.mk t.1 t.2)) :
    ∀ {s t : X₁ × X₂} {us : _root_.List (U₁ × U₂)},
      Generative.Trace P s us t →
      Part2.DaoliKernelExport.Trace.{max v₁ v₂, max w₁ w₂}
        (Part2.DaoliKernelExport.Prod.{v₁, v₂} X₁ X₂) (Part2.DaoliKernelExport.Prod.{w₁, w₂} U₁ U₂) PK
        (Part2.DaoliKernelExport.Prod.mk s.1 s.2)
        (list2ToKernel (us.map (fun u => Part2.DaoliKernelExport.Prod.mk u.1 u.2)))
        (Part2.DaoliKernelExport.Prod.mk t.1 t.2)
  | _, _, _, .nil s0 => Part2.DaoliKernelExport.Trace.nil (Part2.DaoliKernelExport.Prod.mk s0.1 s0.2)
  | s0, t0, _, .cons (m := m0) (a := u0) hSt hRest =>
    Part2.DaoliKernelExport.Trace.cons
      (Part2.DaoliKernelExport.Prod.mk s0.1 s0.2)
      (Part2.DaoliKernelExport.Prod.mk m0.1 m0.2)
      (Part2.DaoliKernelExport.Prod.mk t0.1 t0.2)
      (Part2.DaoliKernelExport.Prod.mk u0.1 u0.2) _
      (hStep s0 u0 m0 hSt) (prodTrace2ToKernel hStep hRest)

private theorem prodTrace2OfKernel
    {X₁ : Type v₁} {U₁ : Type w₁} {X₂ : Type v₂} {U₂ : Type w₂}
    {P : Generative.Process (X₁ × X₂) (U₁ × U₂)}
    {PK : Part2.DaoliKernelExport.Process.{max v₁ v₂, max w₁ w₂}
      (Part2.DaoliKernelExport.Prod.{v₁, v₂} X₁ X₂) (Part2.DaoliKernelExport.Prod.{w₁, w₂} U₁ U₂)}
    (hStep : ∀ s u t,
      Part2.DaoliKernelExport.Process.step.{max v₁ v₂, max w₁ w₂} _ _ PK s u t →
      P.step (pfst2 s, psnd2 s) (pfst2 u, psnd2 u) (pfst2 t, psnd2 t)) :
    ∀ {p p' : Part2.DaoliKernelExport.Prod.{v₁, v₂} X₁ X₂}
      {us : Part2.DaoliKernelExport.List.{max w₁ w₂} (Part2.DaoliKernelExport.Prod.{w₁, w₂} U₁ U₂)},
      Part2.DaoliKernelExport.Trace.{max v₁ v₂, max w₁ w₂}
        (Part2.DaoliKernelExport.Prod.{v₁, v₂} X₁ X₂) (Part2.DaoliKernelExport.Prod.{w₁, w₂} U₁ U₂) PK
        p us p' →
      Generative.Trace P (pfst2 p, psnd2 p)
        ((list2OfKernel us).map (fun u => (pfst2 u, psnd2 u)))
        (pfst2 p', psnd2 p')
  | _, _, _, .nil s0 => Generative.Trace.nil (pfst2 s0, psnd2 s0)
  | _, _, _, .cons s0 m0 _ u0 _ hSt hRest =>
    Generative.Trace.cons (hStep s0 u0 m0 hSt) (prodTrace2OfKernel hStep hRest)

-- ============================================================================
-- 2. Equivalence Proofs (33/33 Theorems: 1..32 + cyclic_scale_pair_invariant)
-- ============================================================================

-- (1) natOrderedScale_rightCancellative
def natOrderedScale_rightCancellative_wen_stmt : Prop :=
  DaoliKernelExport.RightCancellative.{0} DNat DaoliKernelExport.natOrderedScale

def natOrderedScale_rightCancellative_becoming_stmt : Prop :=
  Becoming.Kernel.DissipativeOpen.RightCancellative Becoming.Kernel.DissipativeOpen.natOrderedScale

theorem natOrderedScale_rightCancellative_wen_witness :
    natOrderedScale_rightCancellative_wen_stmt :=
  DaoliKernelExport.natOrderedScale_rightCancellative

theorem natOrderedScale_rightCancellative_becoming_witness :
    natOrderedScale_rightCancellative_becoming_stmt :=
  Becoming.Kernel.DissipativeOpen.natOrderedScale_rightCancellative

theorem natOrderedScale_rightCancellative_equiv :
    natOrderedScale_rightCancellative_wen_stmt ↔
    natOrderedScale_rightCancellative_becoming_stmt :=
  ⟨fun hWen {a b c} h => by
    have hK := hWen (dnOfNat a) (dnOfNat b) (dnOfNat c) (by
      change DaoliKernelExport.Le (dadd (dnOfNat a) (dnOfNat c)) (dadd (dnOfNat b) (dnOfNat c))
      rw [← dn_add_eq, ← dn_add_eq]
      exact dle_of_nat_le h)
    exact (dle_iff_le a b).mp hK,
   fun hBec a b c h => by
    have hK := nat_le_of_dle h
    change natOfDn (dadd a c) ≤ natOfDn (dadd b c) at hK
    rw [dadd_eq_add, dadd_eq_add] at hK
    exact (dle_iff_le_dn a b).mpr (hBec hK)⟩

-- (2) natOrderedScale_interchange
def natOrderedScale_interchange_wen_stmt : Prop :=
  DaoliKernelExport.Interchange.{0} DNat DaoliKernelExport.natOrderedScale

def natOrderedScale_interchange_becoming_stmt : Prop :=
  Becoming.Kernel.DissipativeOpen.Interchange Becoming.Kernel.DissipativeOpen.natOrderedScale

theorem natOrderedScale_interchange_wen_witness : natOrderedScale_interchange_wen_stmt :=
  DaoliKernelExport.natOrderedScale_interchange

theorem natOrderedScale_interchange_becoming_witness : natOrderedScale_interchange_becoming_stmt :=
  Becoming.Kernel.DissipativeOpen.natOrderedScale_interchange

theorem natOrderedScale_interchange_equiv :
    natOrderedScale_interchange_wen_stmt ↔ natOrderedScale_interchange_becoming_stmt :=
  ⟨fun hWen a b c d => by
    have hK := deq_iff_eq.mp (hWen (dnOfNat a) (dnOfNat b) (dnOfNat c) (dnOfNat d))
    change dadd (dadd (dnOfNat a) (dnOfNat b)) (dadd (dnOfNat c) (dnOfNat d)) =
      dadd (dadd (dnOfNat a) (dnOfNat c)) (dadd (dnOfNat b) (dnOfNat d)) at hK
    have hN := congrArg natOfDn hK
    rw [dadd_eq_add, dadd_eq_add, dadd_eq_add, dadd_eq_add, dadd_eq_add, dadd_eq_add,
        nat_roundtrip, nat_roundtrip, nat_roundtrip, nat_roundtrip] at hN
    exact hN,
   fun hBec a b c d => by
    have hN := hBec (natOfDn a) (natOfDn b) (natOfDn c) (natOfDn d)
    change (natOfDn a + natOfDn b) + (natOfDn c + natOfDn d) =
      (natOfDn a + natOfDn c) + (natOfDn b + natOfDn d) at hN
    have hD := congrArg dnOfNat hN
    rw [dn_add_eq, dn_add_eq, dn_add_eq, dn_add_eq, dn_add_eq, dn_add_eq,
        dnat_roundtrip, dnat_roundtrip, dnat_roundtrip, dnat_roundtrip] at hD
    exact deq_iff_eq.mpr hD⟩

-- (3) OrderedScale.le_of_eq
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

-- (4) OrderedScale.add_assoc_of_interchange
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

-- (5) OrderedScale.add_left_comm_of_interchange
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

-- (6) natEqScale_interchange
def natEqScale_interchange_wen_stmt : Prop :=
  DaoliKernelExport.Interchange.{0} DNat DaoliKernelExport.natEqScale

def natEqScale_interchange_becoming_stmt : Prop :=
  Becoming.Kernel.DissipativeOpen.Interchange Becoming.Kernel.DissipativeOpen.natEqScale

theorem natEqScale_interchange_wen_witness : natEqScale_interchange_wen_stmt :=
  DaoliKernelExport.natEqScale_interchange

theorem natEqScale_interchange_becoming_witness : natEqScale_interchange_becoming_stmt :=
  Becoming.Kernel.DissipativeOpen.natEqScale_interchange

theorem natEqScale_interchange_equiv :
    natEqScale_interchange_wen_stmt ↔ natEqScale_interchange_becoming_stmt :=
  ⟨fun hWen a b c d => by
    have hK := deq_iff_eq.mp (hWen (dnOfNat a) (dnOfNat b) (dnOfNat c) (dnOfNat d))
    change dadd (dadd (dnOfNat a) (dnOfNat b)) (dadd (dnOfNat c) (dnOfNat d)) =
      dadd (dadd (dnOfNat a) (dnOfNat c)) (dadd (dnOfNat b) (dnOfNat d)) at hK
    have hN := congrArg natOfDn hK
    rw [dadd_eq_add, dadd_eq_add, dadd_eq_add, dadd_eq_add, dadd_eq_add, dadd_eq_add,
        nat_roundtrip, nat_roundtrip, nat_roundtrip, nat_roundtrip] at hN
    exact hN,
   fun hBec a b c d => by
    have hN := hBec (natOfDn a) (natOfDn b) (natOfDn c) (natOfDn d)
    change (natOfDn a + natOfDn b) + (natOfDn c + natOfDn d) =
      (natOfDn a + natOfDn c) + (natOfDn b + natOfDn d) at hN
    have hD := congrArg dnOfNat hN
    rw [dn_add_eq, dn_add_eq, dn_add_eq, dn_add_eq, dn_add_eq, dn_add_eq,
        dnat_roundtrip, dnat_roundtrip, dnat_roundtrip, dnat_roundtrip] at hD
    exact deq_iff_eq.mpr hD⟩

-- (7) orderedScale_times_lfp
def orderedScale_times_lfp_wen_stmt : Prop :=
  ∀ (V : Type u) (M : DaoliKernelExport.OrderedScale.{u} V),
    (∀ x : V, OS_le.{u} V M (OS_zero.{u} V M) x) →
    ∀ (ε : V) (m : DNat) (a : V),
    (OS_le.{u} V M (OS_times.{u} V M m ε) a → DaoliKernelExport.DFalse) →
    DaoliKernelExport.Lfp.{u} V
      (DaoliKernelExport.Box.{u} V
        (DaoliKernelExport.seqRel.{u} V
          (DaoliKernelExport.relClosure.{u} V (fun x y => OS_le.{u} V M y x))
          (fun x y => OS_le.{u} V M (OS_add.{u} V M y ε) x))) a

def orderedScale_times_lfp_becoming_stmt : Prop :=
  ∀ {V : Type u} (M : Becoming.Kernel.DissipativeOpen.OrderedScale V),
    (∀ x : V, M.le M.zero x) →
    ∀ {ε : V} (m : Nat) (a : V),
    ¬ M.le (M.times m ε) a →
    Becoming.Kernel.Modal.Lfp
      (Becoming.Kernel.Modal.Box
        (Becoming.Kernel.Modal.seqRel
          (Becoming.Kernel.Modal.relClosure (fun x y => M.le y x))
          (fun x y => M.le (M.add y ε) x))) a

theorem orderedScale_times_lfp_wen_witness : orderedScale_times_lfp_wen_stmt.{u} :=
  DaoliKernelExport.orderedScale_times_lfp.{u}

theorem orderedScale_times_lfp_becoming_witness : orderedScale_times_lfp_becoming_stmt.{u} :=
  fun {_} M hZ {_} m a h => Becoming.Kernel.DissipativeOpen.orderedScale_times_lfp M hZ m a h

theorem orderedScale_times_lfp_equiv :
    orderedScale_times_lfp_wen_stmt.{u} ↔ orderedScale_times_lfp_becoming_stmt.{u} :=
  ⟨fun hWen {V} M hZero {ε} m a hNot K hPre => by
    have hK := hWen V (osToKernel M) hZero ε (dnOfNat m) a (fun hL => by
      rw [osTimes_toKernel] at hL
      exact False.elim (hNot hL)) K (fun s hs => hPre s (fun y ⟨z, hCl, hStep⟩ =>
      hs y (DaoliKernelExport.Exists.mk z (DAnd.conj (fun P hC hx => hCl P hC hx) hStep))))
    exact hK,
   fun hBec V M hZero ε m a hNot K hPre => by
    cases M with
    | mk z0 ad le0 hr ht hza haz ha =>
      let MB := osOfKernel (DaoliKernelExport.OrderedScale.mk z0 ad le0 hr ht hza haz ha)
      have hB := hBec MB hZero (natOfDn m) a (fun hL => by
        rw [← osTimes_ofKernel] at hL
        cases (hNot hL)) K (fun s hs => hPre s (fun y hEx => by
        cases hEx with
        | mk z hAnd =>
          cases hAnd with
          | conj hCl hStep => exact hs y ⟨z, fun P hC hx => hCl P hC hx, hStep⟩))
      exact hB⟩

-- (8) OrderedScale.sum_le
def sum_le_wen_stmt : Prop :=
  ∀ (V : Type u) (M : DaoliKernelExport.OrderedScale.{u} V) (ι : Type q)
    (a b : ι → V) (l : DaoliKernelExport.List.{q} ι),
    (∀ j : ι, DaoliKernelExport.Mem.{q} ι j l → OS_le.{u} V M (a j) (b j)) →
    OS_le.{u} V M (OS_sum.{u, q} V M ι l a) (OS_sum.{u, q} V M ι l b)

def sum_le_becoming_stmt : Prop :=
  ∀ {V : Type u} (M : Becoming.Kernel.DissipativeOpen.OrderedScale V) {ι : Type q}
    (a b : ι → V) (l : _root_.List ι),
    (∀ j : ι, j ∈ l → M.le (a j) (b j)) → M.le (M.sum l a) (M.sum l b)

theorem sum_le_wen_witness : sum_le_wen_stmt.{u, q} :=
  DaoliKernelExport.OrderedScale.sum_le.{u, q}

theorem sum_le_becoming_witness : sum_le_becoming_stmt.{u, q} :=
  fun {_} M {_} a b l h => Becoming.Kernel.DissipativeOpen.OrderedScale.sum_le M a b l h

theorem sum_le_equiv : sum_le_wen_stmt.{u, q} ↔ sum_le_becoming_stmt.{u, q} :=
  ⟨fun hWen {_} M {_} a b l h => by
    have hK := hWen _ (osToKernel M) _ a b (listToKernel l) (fun j hj => h j (by
      have hm := mem_ofKernel_list hj
      rw [list_roundtrip_to] at hm
      exact hm))
    rw [osSum_list_toKernel, osSum_list_toKernel] at hK
    exact hK,
   fun hBec V M ι a b l h => by
    cases M with
    | mk z0 ad le0 hr ht hza haz ha =>
      have hB := hBec (osOfKernel (DaoliKernelExport.OrderedScale.mk z0 ad le0 hr ht hza haz ha))
        a b (listOfKernel l) (fun j hj => by
          have hm := mem_toKernel hj
          rw [list_roundtrip_of] at hm
          exact h j hm)
      rw [← osSum_list_ofKernel z0 ad le0 hr ht hza haz ha l a,
          ← osSum_list_ofKernel z0 ad le0 hr ht hza haz ha l b] at hB
      exact hB⟩

-- (9) OrderedScale.sum_add
def sum_add_wen_stmt : Prop :=
  ∀ (V : Type u) (M : DaoliKernelExport.OrderedScale.{u} V),
    DaoliKernelExport.Interchange.{u} V M →
    ∀ (ι : Type q) (a b : ι → V) (l : DaoliKernelExport.List.{q} ι),
    DEq.{u + 1} V
      (OS_sum.{u, q} V M ι l (fun j => OS_add.{u} V M (a j) (b j)))
      (OS_add.{u} V M (OS_sum.{u, q} V M ι l a) (OS_sum.{u, q} V M ι l b))

def sum_add_becoming_stmt : Prop :=
  ∀ {V : Type u} (M : Becoming.Kernel.DissipativeOpen.OrderedScale V),
    Becoming.Kernel.DissipativeOpen.Interchange M →
    ∀ {ι : Type q} (a b : ι → V) (l : _root_.List ι),
    M.sum l (fun j => M.add (a j) (b j)) = M.add (M.sum l a) (M.sum l b)

theorem sum_add_wen_witness : sum_add_wen_stmt.{u, q} :=
  DaoliKernelExport.OrderedScale.sum_add.{u, q}

theorem sum_add_becoming_witness : sum_add_becoming_stmt.{u, q} :=
  fun {_} M hI {_} a b l => Becoming.Kernel.DissipativeOpen.OrderedScale.sum_add M hI a b l

theorem sum_add_equiv : sum_add_wen_stmt.{u, q} ↔ sum_add_becoming_stmt.{u, q} :=
  ⟨fun hWen {_} M hI {_} a b l => by
    have hK := deq_iff_eq.mp (hWen _ (osToKernel M) (fun x y w t => deq_iff_eq.mpr (hI x y w t)) _ a b (listToKernel l))
    rw [osSum_list_toKernel, osSum_list_toKernel, osSum_list_toKernel] at hK
    exact hK,
   fun hBec V M hI ι a b l => by
    cases M with
    | mk z0 ad le0 hr ht hza haz ha =>
      have hB := hBec (osOfKernel (DaoliKernelExport.OrderedScale.mk z0 ad le0 hr ht hza haz ha))
        (fun x y w t => deq_iff_eq.mp (hI x y w t)) a b (listOfKernel l)
      change Becoming.Kernel.DissipativeOpen.OrderedScale.sum
          (osOfKernel (DaoliKernelExport.OrderedScale.mk z0 ad le0 hr ht hza haz ha))
          (listOfKernel l) (fun j => ad (a j) (b j)) =
        ad (Becoming.Kernel.DissipativeOpen.OrderedScale.sum
            (osOfKernel (DaoliKernelExport.OrderedScale.mk z0 ad le0 hr ht hza haz ha))
            (listOfKernel l) a)
          (Becoming.Kernel.DissipativeOpen.OrderedScale.sum
            (osOfKernel (DaoliKernelExport.OrderedScale.mk z0 ad le0 hr ht hza haz ha))
            (listOfKernel l) b) at hB
      rw [← osSum_list_ofKernel z0 ad le0 hr ht hza haz ha l (fun j => ad (a j) (b j)),
          ← osSum_list_ofKernel z0 ad le0 hr ht hza haz ha l a,
          ← osSum_list_ofKernel z0 ad le0 hr ht hza haz ha l b] at hB
      exact deq_iff_eq.mpr hB⟩

-- (10) OrderedScale.sum_paired_le
def sum_paired_le_wen_stmt : Prop :=
  ∀ (V : Type u) (M : DaoliKernelExport.OrderedScale.{u} V),
    DaoliKernelExport.Interchange.{u} V M →
    ∀ (ι : Type q) (a b c d : ι → V) (l : DaoliKernelExport.List.{q} ι),
    (∀ j : ι, DaoliKernelExport.Mem.{q} ι j l →
      OS_le.{u} V M (OS_add.{u} V M (a j) (b j)) (OS_add.{u} V M (c j) (d j))) →
    OS_le.{u} V M
      (OS_add.{u} V M (OS_sum.{u, q} V M ι l a) (OS_sum.{u, q} V M ι l b))
      (OS_add.{u} V M (OS_sum.{u, q} V M ι l c) (OS_sum.{u, q} V M ι l d))

def sum_paired_le_becoming_stmt : Prop :=
  ∀ {V : Type u} (M : Becoming.Kernel.DissipativeOpen.OrderedScale V),
    Becoming.Kernel.DissipativeOpen.Interchange M →
    ∀ {ι : Type q} (a b c d : ι → V) (l : _root_.List ι),
    (∀ j : ι, j ∈ l → M.le (M.add (a j) (b j)) (M.add (c j) (d j))) →
    M.le (M.add (M.sum l a) (M.sum l b)) (M.add (M.sum l c) (M.sum l d))

theorem sum_paired_le_wen_witness : sum_paired_le_wen_stmt.{u, q} :=
  DaoliKernelExport.OrderedScale.sum_paired_le.{u, q}

theorem sum_paired_le_becoming_witness : sum_paired_le_becoming_stmt.{u, q} :=
  fun {_} M hI {_} a b c d l h => Becoming.Kernel.DissipativeOpen.OrderedScale.sum_paired_le M hI a b c d l h

theorem sum_paired_le_equiv : sum_paired_le_wen_stmt.{u, q} ↔ sum_paired_le_becoming_stmt.{u, q} :=
  ⟨fun hWen {_} M hI {_} a b c d l h => by
    have hK := hWen _ (osToKernel M) (fun x y w t => deq_iff_eq.mpr (hI x y w t)) _ a b c d (listToKernel l)
      (fun j hj => h j (by have hm := mem_ofKernel_list hj; rw [list_roundtrip_to] at hm; exact hm))
    rw [osSum_list_toKernel, osSum_list_toKernel, osSum_list_toKernel, osSum_list_toKernel] at hK
    exact hK,
   fun hBec V M hI ι a b c d l h => by
    cases M with
    | mk z0 ad le0 hr ht hza haz ha =>
      have hB := hBec (osOfKernel (DaoliKernelExport.OrderedScale.mk z0 ad le0 hr ht hza haz ha))
        (fun x y w t => deq_iff_eq.mp (hI x y w t)) a b c d (listOfKernel l)
        (fun j hj => by have hm := mem_toKernel hj; rw [list_roundtrip_of] at hm; exact h j hm)
      rw [← osSum_list_ofKernel z0 ad le0 hr ht hza haz ha l a,
          ← osSum_list_ofKernel z0 ad le0 hr ht hza haz ha l b,
          ← osSum_list_ofKernel z0 ad le0 hr ht hza haz ha l c,
          ← osSum_list_ofKernel z0 ad le0 hr ht hza haz ha l d] at hB
      exact hB⟩

-- (11) OrderedScale.sum_eq_total
def sum_eq_total_wen_stmt : Prop :=
  ∀ (M : DaoliKernelExport.OrderedScale.{0} DNat),
    DEq.{1} DNat (OS_zero.{0} DNat M) DNat.zero →
    (∀ a b : DNat, DEq.{1} DNat (OS_add.{0} DNat M a b) (dadd a b)) →
    ∀ (α : Type) (q0 : α → DNat) (l : DaoliKernelExport.List.{0} α),
    DEq.{1} DNat (OS_sum.{0, 0} DNat M α l q0) (DaoliKernelExport.total.{0} α l q0)

def sum_eq_total_becoming_stmt : Prop :=
  ∀ (M : Becoming.Kernel.DissipativeOpen.OrderedScale Nat),
    M.zero = 0 → (∀ a b : Nat, M.add a b = a + b) →
    ∀ {α : Type} (q0 : α → Nat) (l : _root_.List α),
    M.sum l q0 = Becoming.total l q0

theorem sum_eq_total_wen_witness : sum_eq_total_wen_stmt :=
  DaoliKernelExport.OrderedScale.sum_eq_total

theorem sum_eq_total_becoming_witness : sum_eq_total_becoming_stmt :=
  fun M hz ha {_} q0 l => Becoming.Kernel.DissipativeOpen.OrderedScale.sum_eq_total M hz ha q0 l

theorem sum_eq_total_equiv : sum_eq_total_wen_stmt ↔ sum_eq_total_becoming_stmt :=
  ⟨fun hWen M hz ha {α} q0 l => by
    let Mdn : DaoliKernelExport.OrderedScale.{0} DNat :=
      DaoliKernelExport.OrderedScale.mk
        (dnOfNat M.zero)
        (fun a b => dnOfNat (M.add (natOfDn a) (natOfDn b)))
        (fun a b => M.le (natOfDn a) (natOfDn b))
        (fun a => M.le_refl (natOfDn a))
        (fun _ _ _ h1 h2 => M.le_trans h1 h2)
        (fun a => deq_iff_eq.mpr (by
          change dnOfNat (M.add (natOfDn (dnOfNat M.zero)) (natOfDn a)) = a
          rw [nat_roundtrip, M.zero_add, dnat_roundtrip]))
        (fun a => deq_iff_eq.mpr (by
          change dnOfNat (M.add (natOfDn a) (natOfDn (dnOfNat M.zero))) = a
          rw [nat_roundtrip, M.add_zero, dnat_roundtrip]))
        (fun _ _ _ _ h1 h2 => by
          change M.le (natOfDn (dnOfNat _)) (natOfDn (dnOfNat _))
          rw [nat_roundtrip, nat_roundtrip]
          exact M.add_le_add h1 h2)
    have hK := deq_iff_eq.mp (hWen Mdn
      (deq_iff_eq.mpr (congrArg dnOfNat hz))
      (fun a b => deq_iff_eq.mpr (by
        change dnOfNat (M.add (natOfDn a) (natOfDn b)) = dadd a b
        rw [ha, dn_add_eq, dnat_roundtrip, dnat_roundtrip]))
      α (fun x => dnOfNat (q0 x)) (listToKernel l))
    have hSum : ∀ xs : _root_.List α,
        natOfDn (OS_sum.{0, 0} DNat Mdn α (listToKernel xs) (fun x => dnOfNat (q0 x))) = M.sum xs q0 := by
      intro xs
      induction xs with
      | nil => exact nat_roundtrip M.zero
      | cons hd tl ih =>
        change natOfDn (dnOfNat (M.add (natOfDn (dnOfNat (q0 hd)))
          (natOfDn (OS_sum.{0, 0} DNat Mdn α (listToKernel tl) (fun x => dnOfNat (q0 x)))))) =
          M.add (q0 hd) (M.sum tl q0)
        rw [nat_roundtrip, nat_roundtrip, ih]
    have hN := congrArg natOfDn hK
    rw [hSum l, total_toKernel l q0] at hN
    exact hN,
   fun hBec M hz ha α q0 l => by
    cases M with
    | mk z0 ad le0 hr ht hza haz ha0 =>
      let MN : Becoming.Kernel.DissipativeOpen.OrderedScale Nat :=
        { zero := natOfDn z0
          add := fun a b => natOfDn (ad (dnOfNat a) (dnOfNat b))
          le := fun a b => le0 (dnOfNat a) (dnOfNat b)
          le_refl := fun a => hr (dnOfNat a)
          le_trans := fun h1 h2 => ht _ _ _ h1 h2
          zero_add := fun a => by
            have h1 := deq_iff_eq.mp (hza (dnOfNat a))
            change natOfDn (ad (dnOfNat (natOfDn z0)) (dnOfNat a)) = a
            rw [dnat_roundtrip, h1, nat_roundtrip]
          add_zero := fun a => by
            have h1 := deq_iff_eq.mp (haz (dnOfNat a))
            change natOfDn (ad (dnOfNat a) (dnOfNat (natOfDn z0))) = a
            rw [dnat_roundtrip, h1, nat_roundtrip]
          add_le_add := fun h1 h2 => by
            change le0 (dnOfNat (natOfDn _)) (dnOfNat (natOfDn _))
            rw [dnat_roundtrip, dnat_roundtrip]
            exact ha0 _ _ _ _ h1 h2 }
      have hB := hBec MN
        (congrArg natOfDn (deq_iff_eq.mp hz))
        (fun a b => by
          have h1 := deq_iff_eq.mp (ha (dnOfNat a) (dnOfNat b))
          change ad (dnOfNat a) (dnOfNat b) = dadd (dnOfNat a) (dnOfNat b) at h1
          change natOfDn (ad (dnOfNat a) (dnOfNat b)) = a + b
          rw [h1, dadd_eq_add, nat_roundtrip, nat_roundtrip])
        (fun x => natOfDn (q0 x)) (listOfKernel l)
      have hSum : ∀ xs : DaoliKernelExport.List.{0} α,
          natOfDn (OS_sum.{0, 0} DNat (DaoliKernelExport.OrderedScale.mk z0 ad le0 hr ht hza haz ha0) α xs q0) =
          MN.sum (listOfKernel xs) (fun x => natOfDn (q0 x)) := by
        intro xs
        induction xs with
        | nil => rfl
        | cons hd tl ih =>
          change natOfDn (ad (q0 hd) (OS_sum.{0, 0} DNat (DaoliKernelExport.OrderedScale.mk z0 ad le0 hr ht hza haz ha0) α tl q0)) =
            natOfDn (ad (dnOfNat (natOfDn (q0 hd))) (dnOfNat (MN.sum (listOfKernel tl) (fun x => natOfDn (q0 x)))))
          rw [dnat_roundtrip, ← ih, dnat_roundtrip]
      have hK := congrArg dnOfNat hB
      rw [← hSum l, ← total_ofKernel l q0, dnat_roundtrip, dnat_roundtrip] at hK
      exact deq_iff_eq.mpr hK⟩

-- (12) OrderedScale.sum_map
def sum_map_wen_stmt : Prop :=
  ∀ (V : Type u) (M : DaoliKernelExport.OrderedScale.{u} V) (ι : Type q)
    (σ : ι → ι) (f : ι → V) (l : DaoliKernelExport.List.{q} ι),
    DEq.{u + 1} V (OS_sum.{u, q} V M ι (DaoliKernelExport.listMap.{q, q} ι ι σ l) f)
      (OS_sum.{u, q} V M ι l (fun j => f (σ j)))

def sum_map_becoming_stmt : Prop :=
  ∀ {V : Type u} (M : Becoming.Kernel.DissipativeOpen.OrderedScale V) {ι : Type q}
    (σ : ι → ι) (f : ι → V) (l : _root_.List ι),
    M.sum (l.map σ) f = M.sum l (fun j => f (σ j))

theorem sum_map_wen_witness : sum_map_wen_stmt.{u, q} :=
  DaoliKernelExport.OrderedScale.sum_map.{u, q}

theorem sum_map_becoming_witness : sum_map_becoming_stmt.{u, q} :=
  fun {_} M {_} σ f l => Becoming.Kernel.DissipativeOpen.OrderedScale.sum_map M σ f l

theorem sum_map_equiv : sum_map_wen_stmt.{u, q} ↔ sum_map_becoming_stmt.{u, q} :=
  ⟨fun hWen {_} M {_} σ f l => by
    have hK := deq_iff_eq.mp (hWen _ (osToKernel M) _ σ f (listToKernel l))
    rw [listMap_toKernel, osSum_list_toKernel, osSum_list_toKernel] at hK
    exact hK,
   fun hBec V M ι σ f l => by
    cases M with
    | mk z0 ad le0 hr ht hza haz ha =>
      have hB := hBec (osOfKernel (DaoliKernelExport.OrderedScale.mk z0 ad le0 hr ht hza haz ha))
        σ f (listOfKernel l)
      rw [← listMap_ofKernel,
          ← osSum_list_ofKernel z0 ad le0 hr ht hza haz ha (DaoliKernelExport.listMap.{q, q} ι ι σ l) f,
          ← osSum_list_ofKernel z0 ad le0 hr ht hza haz ha l (fun j => f (σ j))] at hB
      exact deq_iff_eq.mpr hB⟩

-- (13) OrderedScale.sum_perm
def sum_perm_wen_stmt : Prop :=
  ∀ (V : Type u) (M : DaoliKernelExport.OrderedScale.{u} V),
    DaoliKernelExport.Interchange.{u} V M →
    ∀ (ι : Type q) (f : ι → V) (l₁ l₂ : DaoliKernelExport.List.{q} ι),
    DaoliKernelExport.Perm.{q} ι l₁ l₂ →
    DEq.{u + 1} V (OS_sum.{u, q} V M ι l₁ f) (OS_sum.{u, q} V M ι l₂ f)

def sum_perm_becoming_stmt : Prop :=
  ∀ {V : Type u} (M : Becoming.Kernel.DissipativeOpen.OrderedScale V),
    Becoming.Kernel.DissipativeOpen.Interchange M →
    ∀ {ι : Type q} (f : ι → V) {l₁ l₂ : _root_.List ι},
    l₁.Perm l₂ → M.sum l₁ f = M.sum l₂ f

theorem sum_perm_wen_witness : sum_perm_wen_stmt.{u, q} :=
  DaoliKernelExport.OrderedScale.sum_perm.{u, q}

theorem sum_perm_becoming_witness : sum_perm_becoming_stmt.{u, q} :=
  fun {_} M hI {_} f {_ _} h => Becoming.Kernel.DissipativeOpen.OrderedScale.sum_perm M hI f h

theorem sum_perm_equiv : sum_perm_wen_stmt.{u, q} ↔ sum_perm_becoming_stmt.{u, q} :=
  ⟨fun hWen {_} M hI {_} f {l₁ l₂} hp => by
    have hK := deq_iff_eq.mp (hWen _ (osToKernel M) (fun x y w t => deq_iff_eq.mpr (hI x y w t))
      _ f (listToKernel l₁) (listToKernel l₂) (perm_toKernel hp))
    rw [osSum_list_toKernel, osSum_list_toKernel] at hK
    exact hK,
   fun hBec V M hI ι f l₁ l₂ hp => by
    cases M with
    | mk z0 ad le0 hr ht hza haz ha =>
      have hB := hBec (osOfKernel (DaoliKernelExport.OrderedScale.mk z0 ad le0 hr ht hza haz ha))
        (fun x y w t => deq_iff_eq.mp (hI x y w t)) f (perm_ofKernel hp)
      rw [← osSum_list_ofKernel z0 ad le0 hr ht hza haz ha l₁ f,
          ← osSum_list_ofKernel z0 ad le0 hr ht hza haz ha l₂ f] at hB
      exact deq_iff_eq.mpr hB⟩

-- (14) DiscreteDissipative.storage_step_le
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

-- (15) DiscreteDissipative.storage_trace_le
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
    hWen _ (osToKernel M) _ _ _ (ddToKernel D) Allowed (fun _ _ _ => hCancel) hNeutral x x'
      (listToKernel us) (traceToKernel (P := D.toProcess Allowed)
        (PK := DD_toProcess.{u, v, w, z} _ (osToKernel M) _ _ _ (ddToKernel D) Allowed)
        (fun _ _ _ h => dand_iff_and.mpr h) hTr),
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
            (PK := DD_toProcess.{u, v, w, z} V
              (DaoliKernelExport.OrderedScale.mk z0 ad le0 hr ht hza haz ha) X U Y
              (DaoliKernelExport.DiscreteDissipative.mk st ot sg ir orr ds) Allowed)
            (fun _ _ _ h => dand_iff_and.mp h) hTr)⟩

-- (16) DiscreteDissipative.trace_paired_le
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
  fun {_ _ _ _ _} D hI {_} s d hSt hs hd {_ _ _} hTr =>
    Becoming.Kernel.DissipativeOpen.DiscreteDissipative.trace_paired_le D hI s d hSt hs hd hTr

theorem trace_paired_le_equiv :
    trace_paired_le_wen_stmt.{u, v, w, z} ↔ trace_paired_le_becoming_stmt.{u, v, w, z} :=
  ⟨fun hWen {_} M {_ _ _} D hI {P} s d hStep hs hd {x x' us} hTr => by
    have hK := hWen _ (osToKernel M) _ _ _ (ddToKernel D)
      (fun a b c d0 => deq_iff_eq.mpr (hI a b c d0))
      (procToKernel P) s d hStep hs hd x x' (listToKernel us)
      (traceToKernel (fun _ _ _ h => h) hTr)
    rw [osSum_list_toKernel M us s, osSum_list_toKernel M us d] at hK
    exact hK,
   fun hBec V M X U Y D hI P s d hStep hs hd x x' us hTr => by
    cases M with
    | mk z0 ad le0 hr ht hza haz ha =>
      cases D with
      | mk st ot sg ir orr ds =>
        let MB := osOfKernel (DaoliKernelExport.OrderedScale.mk z0 ad le0 hr ht hza haz ha)
        let DB : Becoming.Kernel.DissipativeOpen.DiscreteDissipative V MB X U Y :=
          ⟨st, ot, sg, ir, orr, ds⟩
        have hB := hBec DB (fun a b c d0 => deq_iff_eq.mp (hI a b c d0)) (P := procOfKernel P) s d hStep hs hd
          (traceOfKernel (P := procOfKernel P) (PK := P) (fun _ _ _ h => h) hTr)
        rw [← osSum_list_ofKernel z0 ad le0 hr ht hza haz ha us s,
            ← osSum_list_ofKernel z0 ad le0 hr ht hza haz ha us d] at hB
        exact hB⟩

-- (17) neutral_pair_invariant
def neutral_pair_invariant_wen_stmt : Prop :=
  ∀ (V : Type u) (M : DaoliKernelExport.OrderedScale.{u} V)
    (X : Type v) (U : Type w) (Y : Type z)
    (D : DaoliKernelExport.DiscreteDissipative.{u, v, w, z} V M X U Y)
    (Allowed : X → U → Prop) (R : V),
    DaoliKernelExport.RightCancellative.{u} V M →
    (∀ x u, Allowed x u →
      OS_le.{u} V M (DD_inRate.{u, v, w, z} V M X U Y D u (DD_out.{u, v, w, z} V M X U Y D x u))
        (DD_outRate.{u, v, w, z} V M X U Y D u (DD_out.{u, v, w, z} V M X U Y D x u))) →
    DaoliKernelExport.Closed.{v} X (DD_allowedStepRel.{u, v, w, z} V M X U Y D Allowed)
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

-- (18) neutral_pair_postFixed
def neutral_pair_postFixed_wen_stmt : Prop :=
  ∀ (V : Type u) (M : DaoliKernelExport.OrderedScale.{u} V)
    (X : Type v) (U : Type w) (Y : Type z)
    (D : DaoliKernelExport.DiscreteDissipative.{u, v, w, z} V M X U Y)
    (Allowed : X → U → Prop) (guard : X → Prop) (R : V),
    DaoliKernelExport.RightCancellative.{u} V M →
    (∀ x u, Allowed x u →
      OS_le.{u} V M (DD_inRate.{u, v, w, z} V M X U Y D u (DD_out.{u, v, w, z} V M X U Y D x u))
        (DD_outRate.{u, v, w, z} V M X U Y D u (DD_out.{u, v, w, z} V M X U Y D x u))) →
    (∀ x, DD_sublevel.{u, v, w, z} V M X U Y D R x → guard x) →
    DaoliKernelExport.PostFixed.{v} X
      (DaoliKernelExport.guardBoxOp.{v} X (DD_allowedStepRel.{u, v, w, z} V M X U Y D Allowed) guard)
      (DD_sublevel.{u, v, w, z} V M X U Y D R)

def neutral_pair_postFixed_becoming_stmt : Prop :=
  ∀ {V : Type u} {M : Becoming.Kernel.DissipativeOpen.OrderedScale V}
    {X : Type v} {U : Type w} {Y : Type z}
    (D : Becoming.Kernel.DissipativeOpen.DiscreteDissipative V M X U Y)
    {Allowed : X → U → Prop} {guard : X → Prop} (R : V),
    Becoming.Kernel.DissipativeOpen.RightCancellative M →
    (∀ x u, Allowed x u → M.le (D.inRate u (D.out x u)) (D.outRate u (D.out x u))) →
    (∀ x, D.sublevel R x → guard x) →
    Becoming.Kernel.Modal.PostFixed (Becoming.Kernel.Modal.guardBoxOp (D.allowedStepRel Allowed) guard) (D.sublevel R)

theorem neutral_pair_postFixed_wen_witness : neutral_pair_postFixed_wen_stmt.{u, v, w, z} :=
  DaoliKernelExport.neutral_pair_postFixed.{u, v, w, z}

theorem neutral_pair_postFixed_becoming_witness : neutral_pair_postFixed_becoming_stmt.{u, v, w, z} :=
  fun {_ _ _ _ _} D {_ _} R hC hN hS => Becoming.Kernel.DissipativeOpen.neutral_pair_postFixed D R hC hN hS

theorem neutral_pair_postFixed_equiv :
    neutral_pair_postFixed_wen_stmt.{u, v, w, z} ↔ neutral_pair_postFixed_becoming_stmt.{u, v, w, z} :=
  ⟨fun hWen {_} M {_ _ _} D {Allowed guard} R hCancel hNeutral hSound x hx => by
    have hK := hWen _ (osToKernel M) _ _ _ (ddToKernel D) Allowed guard R
      (fun _ _ _ => hCancel) hNeutral hSound x hx
    cases hK with
    | conj hg hb => exact ⟨hg, fun y ⟨u, hSt⟩ => hb y (DaoliKernelExport.Exists.mk u (dand_iff_and.mpr hSt))⟩,
   fun hBec V M X U Y D Allowed guard R hCancel hNeutral hSound x hx => by
    cases M with
    | mk z0 ad le0 hr ht hza haz ha =>
      cases D with
      | mk st ot sg ir orr ds =>
        let MB := osOfKernel (DaoliKernelExport.OrderedScale.mk z0 ad le0 hr ht hza haz ha)
        let DB : Becoming.Kernel.DissipativeOpen.DiscreteDissipative V MB X U Y :=
          ⟨st, ot, sg, ir, orr, ds⟩
        have hB := hBec DB R (fun {_ _ _} h => hCancel _ _ _ h) hNeutral hSound x hx
        exact DAnd.conj hB.1 (fun y hRel => by
          cases hRel with
          | mk u hSt => exact hB.2 y ⟨u, dand_iff_and.mp hSt⟩)⟩

-- (19) neutral_pair_gfp_viability
def neutral_pair_gfp_viability_wen_stmt : Prop :=
  ∀ (V : Type u) (M : DaoliKernelExport.OrderedScale.{u} V)
    (X : Type v) (U : Type w) (Y : Type z)
    (D : DaoliKernelExport.DiscreteDissipative.{u, v, w, z} V M X U Y)
    (Allowed : X → U → Prop) (guard : X → Prop) (R : V),
    DaoliKernelExport.RightCancellative.{u} V M →
    (∀ x u, Allowed x u →
      OS_le.{u} V M (DD_inRate.{u, v, w, z} V M X U Y D u (DD_out.{u, v, w, z} V M X U Y D x u))
        (DD_outRate.{u, v, w, z} V M X U Y D u (DD_out.{u, v, w, z} V M X U Y D x u))) →
    (∀ x, DD_sublevel.{u, v, w, z} V M X U Y D R x → guard x) →
    ∀ x, DD_sublevel.{u, v, w, z} V M X U Y D R x →
    DAnd
      (DaoliKernelExport.Gfp.{v} X
        (DaoliKernelExport.guardBoxOp.{v} X (DD_allowedStepRel.{u, v, w, z} V M X U Y D Allowed) guard) x)
      (∀ x', DaoliKernelExport.Exists.{w + 1} (DaoliKernelExport.List.{w} U) (fun us =>
        DaoliKernelExport.Trace.{v, w} X U (DD_toProcess.{u, v, w, z} V M X U Y D Allowed) x us x') → guard x')

def neutral_pair_gfp_viability_becoming_stmt : Prop :=
  ∀ {V : Type u} {M : Becoming.Kernel.DissipativeOpen.OrderedScale V}
    {X : Type v} {U : Type w} {Y : Type z}
    (D : Becoming.Kernel.DissipativeOpen.DiscreteDissipative V M X U Y)
    {Allowed : X → U → Prop} {guard : X → Prop} (R : V),
    Becoming.Kernel.DissipativeOpen.RightCancellative M →
    (∀ x u, Allowed x u → M.le (D.inRate u (D.out x u)) (D.outRate u (D.out x u))) →
    (∀ x, D.sublevel R x → guard x) →
    ∀ {x : X}, D.sublevel R x →
    Becoming.Kernel.Modal.Gfp (Becoming.Kernel.Modal.guardBoxOp (D.allowedStepRel Allowed) guard) x ∧
    (∀ x', (∃ us, Generative.Trace (D.toProcess Allowed) x us x') → guard x')

theorem neutral_pair_gfp_viability_wen_witness : neutral_pair_gfp_viability_wen_stmt.{u, v, w, z} :=
  DaoliKernelExport.neutral_pair_gfp_viability.{u, v, w, z}

theorem neutral_pair_gfp_viability_becoming_witness : neutral_pair_gfp_viability_becoming_stmt.{u, v, w, z} :=
  fun {_ _ _ _ _} D {_ _} R hC hN hS {_} hx =>
    Becoming.Kernel.DissipativeOpen.neutral_pair_gfp_viability D R hC hN hS hx

theorem neutral_pair_gfp_viability_equiv :
    neutral_pair_gfp_viability_wen_stmt.{u, v, w, z} ↔
    neutral_pair_gfp_viability_becoming_stmt.{u, v, w, z} :=
  ⟨fun hWen {_} M {_ _ _} D {Allowed guard} R hCancel hNeutral hSound {x} hx => by
    have hK := hWen _ (osToKernel M) _ _ _ (ddToKernel D) Allowed guard R
      (fun _ _ _ => hCancel) hNeutral hSound x hx
    cases hK with
    | conj hGfp hTr =>
      refine ⟨?_, fun x' ⟨us, hTrB⟩ =>
        hTr x' (DaoliKernelExport.Exists.mk (listToKernel us)
          (traceToKernel (P := D.toProcess Allowed)
            (PK := DD_toProcess.{u, v, w, z} _ (osToKernel M) _ _ _ (ddToKernel D) Allowed)
            (fun _ _ _ h => dand_iff_and.mpr h) hTrB))⟩
      cases hGfp with
      | mk P hPair =>
        cases hPair with
        | conj hPF hPx =>
          refine ⟨P, ?_, hPx⟩
          intro s hs
          cases hPF s hs with
          | conj hg hb => exact ⟨hg, fun y ⟨u, hSt⟩ => hb y (DaoliKernelExport.Exists.mk u (dand_iff_and.mpr hSt))⟩,
   fun hBec V M X U Y D Allowed guard R hCancel hNeutral hSound x hx => by
    cases M with
    | mk z0 ad le0 hr ht hza haz ha =>
      cases D with
      | mk st ot sg ir orr ds =>
        let MB := osOfKernel (DaoliKernelExport.OrderedScale.mk z0 ad le0 hr ht hza haz ha)
        let DB : Becoming.Kernel.DissipativeOpen.DiscreteDissipative V MB X U Y :=
          ⟨st, ot, sg, ir, orr, ds⟩
        have hB := hBec DB R (fun {_ _ _} h => hCancel _ _ _ h) hNeutral hSound hx
        refine DAnd.conj ?_ (fun x' hEx => ?_)
        · rcases hB.1 with ⟨P, hPF, hPx⟩
          refine DaoliKernelExport.Exists.mk P (DAnd.conj (fun s hs => ?_) hPx)
          have hStep := hPF s hs
          exact DAnd.conj hStep.1 (fun y hRel => by
            cases hRel with
            | mk u hSt => exact hStep.2 y ⟨u, dand_iff_and.mp hSt⟩)
        · cases hEx with
          | mk us hTrK =>
            exact hB.2 x' ⟨listOfKernel us, traceOfKernel (P := DB.toProcess Allowed)
              (PK := DD_toProcess.{u, v, w, z} V
                (DaoliKernelExport.OrderedScale.mk z0 ad le0 hr ht hza haz ha) X U Y
                (DaoliKernelExport.DiscreteDissipative.mk st ot sg ir orr ds) Allowed)
              (fun _ _ _ h => dand_iff_and.mp h) hTrK⟩⟩

-- (20) nat_neutral_pair_invariant
def nat_neutral_pair_invariant_wen_stmt : Prop :=
  ∀ (X : Type v) (U : Type w) (Y : Type z)
    (D : DaoliKernelExport.DiscreteDissipative.{0, v, w, z} DNat DaoliKernelExport.natOrderedScale X U Y)
    (Allowed : X → U → Prop) (R : DNat),
    (∀ x u, Allowed x u →
      DaoliKernelExport.Le
        (DD_inRate.{0, v, w, z} DNat DaoliKernelExport.natOrderedScale X U Y D u
          (DD_out.{0, v, w, z} DNat DaoliKernelExport.natOrderedScale X U Y D x u))
        (DD_outRate.{0, v, w, z} DNat DaoliKernelExport.natOrderedScale X U Y D u
          (DD_out.{0, v, w, z} DNat DaoliKernelExport.natOrderedScale X U Y D x u))) →
    DaoliKernelExport.Closed.{v} X
      (DD_allowedStepRel.{0, v, w, z} DNat DaoliKernelExport.natOrderedScale X U Y D Allowed)
      (DD_sublevel.{0, v, w, z} DNat DaoliKernelExport.natOrderedScale X U Y D R)

def nat_neutral_pair_invariant_becoming_stmt : Prop :=
  ∀ {X : Type v} {U : Type w} {Y : Type z}
    (D : Becoming.Kernel.DissipativeOpen.DiscreteDissipative Nat Becoming.Kernel.DissipativeOpen.natOrderedScale X U Y)
    {Allowed : X → U → Prop} (R : Nat),
    (∀ x u, Allowed x u → D.inRate u (D.out x u) ≤ D.outRate u (D.out x u)) →
    Becoming.Kernel.Modal.Closed (D.allowedStepRel Allowed) (D.sublevel R)

theorem nat_neutral_pair_invariant_wen_witness : nat_neutral_pair_invariant_wen_stmt.{v, w, z} :=
  DaoliKernelExport.nat_neutral_pair_invariant.{v, w, z}

theorem nat_neutral_pair_invariant_becoming_witness : nat_neutral_pair_invariant_becoming_stmt.{v, w, z} :=
  fun {_ _ _} D {_} R hN => Becoming.Kernel.DissipativeOpen.nat_neutral_pair_invariant D R hN

theorem nat_neutral_pair_invariant_equiv :
    nat_neutral_pair_invariant_wen_stmt.{v, w, z} ↔ nat_neutral_pair_invariant_becoming_stmt.{v, w, z} :=
  ⟨fun hWen {_ _ _} D {Allowed} R hNeutral x hx y ⟨u, hSt⟩ => by
    have hK := hWen _ _ _ (ddNatToKernel D) Allowed (dnOfNat R)
      (fun a u0 hA => dle_of_nat_le (hNeutral a u0 hA))
      x (dle_of_nat_le hx) y (DaoliKernelExport.Exists.mk u (dand_iff_and.mpr hSt))
    exact (dle_iff_le (D.storage y) R).mp hK,
   fun hBec X U Y D Allowed R hNeutral x hx y hRel => by
    cases hRel with
    | mk u hSt =>
      have hB := hBec (ddNatOfKernel D) (natOfDn R)
        (fun a u0 hA => (dle_iff_le_dn _ _).mp (hNeutral a u0 hA))
        x ((dle_iff_le_dn _ R).mp hx) y ⟨u, dand_iff_and.mp hSt⟩
      exact (dle_iff_le_dn _ R).mpr hB⟩

-- (21) Network.pooled_le
def pooled_le_wen_stmt : Prop :=
  ∀ (V : Type u) (M : DaoliKernelExport.OrderedScale.{u} V) (ι : Type q) (X : Type v) (U : Type w)
    (N : DaoliKernelExport.Network.{u, q, v, w} V M ι X U),
    DaoliKernelExport.Interchange.{u} V M →
    ∀ x x' u, Net_step.{u, q, v, w} V M ι X U N x u x' →
    OS_le.{u} V M
      (OS_add.{u} V M (OS_sum.{u, q} V M ι (Net_nodes.{u, q, v, w} V M ι X U N) (fun j => Net_storage.{u, q, v, w} V M ι X U N j x'))
        (OS_sum.{u, q} V M ι (Net_nodes.{u, q, v, w} V M ι X U N) (fun j => Net_outRate.{u, q, v, w} V M ι X U N j x u)))
      (OS_add.{u} V M (OS_sum.{u, q} V M ι (Net_nodes.{u, q, v, w} V M ι X U N) (fun j => Net_storage.{u, q, v, w} V M ι X U N j x))
        (OS_sum.{u, q} V M ι (Net_nodes.{u, q, v, w} V M ι X U N) (fun j => Net_inRate.{u, q, v, w} V M ι X U N j x u)))

def pooled_le_becoming_stmt : Prop :=
  ∀ {V : Type u} {M : Becoming.Kernel.DissipativeOpen.OrderedScale V} {ι : Type q} {X : Type v} {U : Type w}
    (N : Becoming.Kernel.DissipativeOpen.Network V M ι X U),
    Becoming.Kernel.DissipativeOpen.Interchange M →
    ∀ {x x' : X} {u : U}, N.step x u x' →
    M.le (M.add (M.sum N.nodes (fun j => N.storage j x')) (M.sum N.nodes (fun j => N.outRate j x u)))
      (M.add (M.sum N.nodes (fun j => N.storage j x)) (M.sum N.nodes (fun j => N.inRate j x u)))

theorem pooled_le_wen_witness : pooled_le_wen_stmt.{u, v, w, q} :=
  DaoliKernelExport.Network.pooled_le.{u, q, v, w}

theorem pooled_le_becoming_witness : pooled_le_becoming_stmt.{u, v, w, q} :=
  fun {_ _ _ _ _} N hI {_ _ _} h => Becoming.Kernel.DissipativeOpen.Network.pooled_le N hI h

theorem pooled_le_equiv : pooled_le_wen_stmt.{u, v, w, q} ↔ pooled_le_becoming_stmt.{u, v, w, q} :=
  ⟨fun hWen {_} M {_ _ _} N hI {x x' u} hSt => by
    have hK := hWen _ (osToKernel M) _ _ _ (netToKernel N)
      (fun a b c d => deq_iff_eq.mpr (hI a b c d)) x x' u hSt
    change OS_le.{u} _ (osToKernel M)
      (OS_add.{u} _ (osToKernel M)
        (OS_sum.{u, q} _ (osToKernel M) _ (listToKernel N.nodes) (fun j => N.storage j x'))
        (OS_sum.{u, q} _ (osToKernel M) _ (listToKernel N.nodes) (fun j => N.outRate j x u)))
      (OS_add.{u} _ (osToKernel M)
        (OS_sum.{u, q} _ (osToKernel M) _ (listToKernel N.nodes) (fun j => N.storage j x))
        (OS_sum.{u, q} _ (osToKernel M) _ (listToKernel N.nodes) (fun j => N.inRate j x u))) at hK
    rw [osSum_list_toKernel, osSum_list_toKernel, osSum_list_toKernel, osSum_list_toKernel] at hK
    exact hK,
   fun hBec V M ι X U N hI x x' u hSt => by
    cases M with
    | mk z0 ad le0 hr ht hza haz ha =>
      cases N with
      | mk nd st sg ir orr ds =>
        let MB := osOfKernel (DaoliKernelExport.OrderedScale.mk z0 ad le0 hr ht hza haz ha)
        let NB : Becoming.Kernel.DissipativeOpen.Network V MB ι X U :=
          ⟨listOfKernel nd, st, sg, ir, orr, fun j hj x0 u0 x1 h0 => by
            have hm := mem_toKernel hj
            rw [list_roundtrip_of] at hm
            exact ds j hm x0 u0 x1 h0⟩
        have hB := hBec NB (fun a b c d => deq_iff_eq.mp (hI a b c d)) hSt
        rw [← osSum_list_ofKernel z0 ad le0 hr ht hza haz ha nd (fun j => sg j x'),
            ← osSum_list_ofKernel z0 ad le0 hr ht hza haz ha nd (fun j => orr j x u),
            ← osSum_list_ofKernel z0 ad le0 hr ht hza haz ha nd (fun j => sg j x),
            ← osSum_list_ofKernel z0 ad le0 hr ht hza haz ha nd (fun j => ir j x u)] at hB
        exact hB⟩

-- (22) Network.neutral_of_links
def neutral_of_links_wen_stmt : Prop :=
  ∀ (V : Type u) (M : DaoliKernelExport.OrderedScale.{u} V) (ι : Type q) (X : Type v) (U : Type w)
    (N : DaoliKernelExport.Network.{u, q, v, w} V M ι X U),
    DaoliKernelExport.Interchange.{u} V M →
    ∀ (σ : ι → ι),
    DaoliKernelExport.Perm.{q} ι (DaoliKernelExport.listMap.{q, q} ι ι σ (Net_nodes.{u, q, v, w} V M ι X U N))
      (Net_nodes.{u, q, v, w} V M ι X U N) →
    ∀ (Allowed : X → U → Prop),
    (∀ x u, Allowed x u → ∀ j, DaoliKernelExport.Mem.{q} ι j (Net_nodes.{u, q, v, w} V M ι X U N) →
      OS_le.{u} V M (Net_inRate.{u, q, v, w} V M ι X U N j x u) (Net_outRate.{u, q, v, w} V M ι X U N (σ j) x u)) →
    ∀ x u, Allowed x u →
    OS_le.{u} V M
      (OS_sum.{u, q} V M ι (Net_nodes.{u, q, v, w} V M ι X U N) (fun j => Net_inRate.{u, q, v, w} V M ι X U N j x u))
      (OS_sum.{u, q} V M ι (Net_nodes.{u, q, v, w} V M ι X U N) (fun j => Net_outRate.{u, q, v, w} V M ι X U N j x u))

def neutral_of_links_becoming_stmt : Prop :=
  ∀ {V : Type u} {M : Becoming.Kernel.DissipativeOpen.OrderedScale V} {ι : Type q} {X : Type v} {U : Type w}
    (N : Becoming.Kernel.DissipativeOpen.Network V M ι X U),
    Becoming.Kernel.DissipativeOpen.Interchange M →
    ∀ (σ : ι → ι), (N.nodes.map σ).Perm N.nodes →
    ∀ {Allowed : X → U → Prop},
    (∀ x u, Allowed x u → ∀ j, j ∈ N.nodes → M.le (N.inRate j x u) (N.outRate (σ j) x u)) →
    ∀ x u, Allowed x u →
      M.le (M.sum N.nodes (fun j => N.inRate j x u)) (M.sum N.nodes (fun j => N.outRate j x u))

theorem neutral_of_links_wen_witness : neutral_of_links_wen_stmt.{u, v, w, q} :=
  DaoliKernelExport.Network.neutral_of_links.{u, q, v, w}

theorem neutral_of_links_becoming_witness : neutral_of_links_becoming_stmt.{u, v, w, q} :=
  fun {_ _ _ _ _} N hI σ hσ {_} hL => Becoming.Kernel.DissipativeOpen.Network.neutral_of_links N hI σ hσ hL

theorem neutral_of_links_equiv :
    neutral_of_links_wen_stmt.{u, v, w, q} ↔ neutral_of_links_becoming_stmt.{u, v, w, q} :=
  ⟨fun hWen {_} M {_ _ _} N hI σ hσ {Allowed} hLink x u hA => by
    have hPermK : DaoliKernelExport.Perm.{q} _ (DaoliKernelExport.listMap.{q, q} _ _ σ (listToKernel N.nodes)) (listToKernel N.nodes) := by
      rw [listMap_toKernel]
      exact perm_toKernel hσ
    have hK := hWen _ (osToKernel M) _ _ _ (netToKernel N)
      (fun a b c d => deq_iff_eq.mpr (hI a b c d)) σ hPermK Allowed
      (fun x0 u0 hA0 j hj => hLink x0 u0 hA0 j (by
        have hm := mem_ofKernel_list hj
        change j ∈ listOfKernel (listToKernel N.nodes) at hm
        rw [list_roundtrip_to] at hm
        exact hm)) x u hA
    change OS_le.{u} _ (osToKernel M)
      (OS_sum.{u, q} _ (osToKernel M) _ (listToKernel N.nodes) (fun j => N.inRate j x u))
      (OS_sum.{u, q} _ (osToKernel M) _ (listToKernel N.nodes) (fun j => N.outRate j x u)) at hK
    rw [osSum_list_toKernel, osSum_list_toKernel] at hK
    exact hK,
   fun hBec V M ι X U N hI σ hσ Allowed hLink x u hA => by
    cases M with
    | mk z0 ad le0 hr ht hza haz ha =>
      cases N with
      | mk nd st sg ir orr ds =>
        let MB := osOfKernel (DaoliKernelExport.OrderedScale.mk z0 ad le0 hr ht hza haz ha)
        let NB : Becoming.Kernel.DissipativeOpen.Network V MB ι X U :=
          ⟨listOfKernel nd, st, sg, ir, orr, fun j hj x0 u0 x1 h0 => by
            have hm := mem_toKernel hj
            rw [list_roundtrip_of] at hm
            exact ds j hm x0 u0 x1 h0⟩
        have hPermB : (NB.nodes.map σ).Perm NB.nodes := by
          change ((listOfKernel nd).map σ).Perm (listOfKernel nd)
          rw [← listMap_ofKernel]
          exact perm_ofKernel hσ
        have hB := hBec NB (fun a b c d => deq_iff_eq.mp (hI a b c d)) σ hPermB
          (fun x0 u0 hA0 j hj => by
            have hm := mem_toKernel hj
            rw [list_roundtrip_of] at hm
            exact hLink x0 u0 hA0 j hm) x u hA
        rw [← osSum_list_ofKernel z0 ad le0 hr ht hza haz ha nd (fun j => ir j x u),
            ← osSum_list_ofKernel z0 ad le0 hr ht hza haz ha nd (fun j => orr j x u)] at hB
        exact hB⟩

-- (23) coupledPair_le
def coupledPair_le_wen_stmt : Prop :=
  ∀ (X₁ : Type v₁) (U₁ : Type w₁) (Y₁ : Type z₁)
    (X₂ : Type v₂) (U₂ : Type w₂) (Y₂ : Type z₂)
    (D₁ : Part2.DaoliKernelExport.DiscreteDissipative.{0, v₁, w₁, z₁} Part2.DaoliKernelExport.DNat Part2.DaoliKernelExport.natOrderedScale X₁ U₁ Y₁)
    (D₂ : Part2.DaoliKernelExport.DiscreteDissipative.{0, v₂, w₂, z₂} Part2.DaoliKernelExport.DNat Part2.DaoliKernelExport.natOrderedScale X₂ U₂ Y₂)
    (p p' : Part2.DaoliKernelExport.Prod.{v₁, v₂} X₁ X₂)
    (u : Part2.DaoliKernelExport.Prod.{w₁, w₂} U₁ U₂),
    Part2.DaoliKernelExport.DAnd
      (Part2.DaoliKernelExport.DD_step.{0, v₁, w₁, z₁} Part2.DaoliKernelExport.DNat Part2.DaoliKernelExport.natOrderedScale X₁ U₁ Y₁ D₁ (pfst2 p) (pfst2 u) (pfst2 p'))
      (Part2.DaoliKernelExport.DD_step.{0, v₂, w₂, z₂} Part2.DaoliKernelExport.DNat Part2.DaoliKernelExport.natOrderedScale X₂ U₂ Y₂ D₂ (psnd2 p) (psnd2 u) (psnd2 p')) →
    Part2.DaoliKernelExport.Le
      (Part2.DaoliKernelExport.dadd
        (Part2.DaoliKernelExport.dadd
          (Part2.DaoliKernelExport.DD_storage.{0, v₁, w₁, z₁} Part2.DaoliKernelExport.DNat Part2.DaoliKernelExport.natOrderedScale X₁ U₁ Y₁ D₁ (pfst2 p'))
          (Part2.DaoliKernelExport.DD_storage.{0, v₂, w₂, z₂} Part2.DaoliKernelExport.DNat Part2.DaoliKernelExport.natOrderedScale X₂ U₂ Y₂ D₂ (psnd2 p')))
        (Part2.DaoliKernelExport.dadd
          (Part2.DaoliKernelExport.DD_outRate.{0, v₁, w₁, z₁} Part2.DaoliKernelExport.DNat Part2.DaoliKernelExport.natOrderedScale X₁ U₁ Y₁ D₁ (pfst2 u)
            (Part2.DaoliKernelExport.DD_out.{0, v₁, w₁, z₁} Part2.DaoliKernelExport.DNat Part2.DaoliKernelExport.natOrderedScale X₁ U₁ Y₁ D₁ (pfst2 p) (pfst2 u)))
          (Part2.DaoliKernelExport.DD_outRate.{0, v₂, w₂, z₂} Part2.DaoliKernelExport.DNat Part2.DaoliKernelExport.natOrderedScale X₂ U₂ Y₂ D₂ (psnd2 u)
            (Part2.DaoliKernelExport.DD_out.{0, v₂, w₂, z₂} Part2.DaoliKernelExport.DNat Part2.DaoliKernelExport.natOrderedScale X₂ U₂ Y₂ D₂ (psnd2 p) (psnd2 u)))))
      (Part2.DaoliKernelExport.dadd
        (Part2.DaoliKernelExport.dadd
          (Part2.DaoliKernelExport.DD_storage.{0, v₁, w₁, z₁} Part2.DaoliKernelExport.DNat Part2.DaoliKernelExport.natOrderedScale X₁ U₁ Y₁ D₁ (pfst2 p))
          (Part2.DaoliKernelExport.DD_storage.{0, v₂, w₂, z₂} Part2.DaoliKernelExport.DNat Part2.DaoliKernelExport.natOrderedScale X₂ U₂ Y₂ D₂ (psnd2 p)))
        (Part2.DaoliKernelExport.dadd
          (Part2.DaoliKernelExport.DD_inRate.{0, v₁, w₁, z₁} Part2.DaoliKernelExport.DNat Part2.DaoliKernelExport.natOrderedScale X₁ U₁ Y₁ D₁ (pfst2 u)
            (Part2.DaoliKernelExport.DD_out.{0, v₁, w₁, z₁} Part2.DaoliKernelExport.DNat Part2.DaoliKernelExport.natOrderedScale X₁ U₁ Y₁ D₁ (pfst2 p) (pfst2 u)))
          (Part2.DaoliKernelExport.DD_inRate.{0, v₂, w₂, z₂} Part2.DaoliKernelExport.DNat Part2.DaoliKernelExport.natOrderedScale X₂ U₂ Y₂ D₂ (psnd2 u)
            (Part2.DaoliKernelExport.DD_out.{0, v₂, w₂, z₂} Part2.DaoliKernelExport.DNat Part2.DaoliKernelExport.natOrderedScale X₂ U₂ Y₂ D₂ (psnd2 p) (psnd2 u)))))

def coupledPair_le_becoming_stmt : Prop :=
  ∀ {X₁ : Type v₁} {U₁ : Type w₁} {Y₁ : Type z₁}
    {X₂ : Type v₂} {U₂ : Type w₂} {Y₂ : Type z₂}
    (D₁ : Becoming.Kernel.DissipativeOpen.DiscreteDissipative Nat Becoming.Kernel.DissipativeOpen.natOrderedScale X₁ U₁ Y₁)
    (D₂ : Becoming.Kernel.DissipativeOpen.DiscreteDissipative Nat Becoming.Kernel.DissipativeOpen.natOrderedScale X₂ U₂ Y₂)
    {p p' : X₁ × X₂} {u : U₁ × U₂},
    D₁.step p.1 u.1 p'.1 ∧ D₂.step p.2 u.2 p'.2 →
    D₁.storage p'.1 + D₂.storage p'.2 +
        (D₁.outRate u.1 (D₁.out p.1 u.1) + D₂.outRate u.2 (D₂.out p.2 u.2)) ≤
      D₁.storage p.1 + D₂.storage p.2 +
        (D₁.inRate u.1 (D₁.out p.1 u.1) + D₂.inRate u.2 (D₂.out p.2 u.2))

theorem coupledPair_le_wen_witness :
    coupledPair_le_wen_stmt.{v₁, w₁, z₁, v₂, w₂, z₂} :=
  Part2.DaoliKernelExport.coupledPair_le.{v₁, w₁, z₁, v₂, w₂, z₂}

theorem coupledPair_le_becoming_witness :
    coupledPair_le_becoming_stmt.{v₁, w₁, z₁, v₂, w₂, z₂} :=
  fun {_ _ _ _ _ _} D₁ D₂ {_ _ _} h => Becoming.Kernel.DissipativeOpen.coupledPair_le D₁ D₂ h

theorem coupledPair_le_equiv :
    coupledPair_le_wen_stmt.{v₁, w₁, z₁, v₂, w₂, z₂} ↔
    coupledPair_le_becoming_stmt.{v₁, w₁, z₁, v₂, w₂, z₂} :=
  ⟨fun hWen {_ _ _ _ _ _} D₁ D₂ {p p' u} ⟨h1, h2⟩ => by
    have hK := hWen _ _ _ _ _ _ (dd2NatToKernel D₁) (dd2NatToKernel D₂)
      (Part2.DaoliKernelExport.Prod.mk p.1 p.2) (Part2.DaoliKernelExport.Prod.mk p'.1 p'.2)
      (Part2.DaoliKernelExport.Prod.mk u.1 u.2) (Part2.DaoliKernelExport.DAnd.conj h1 h2)
    have hN := nat_le_of_dle2 hK
    rw [dadd2_eq_add, dadd2_eq_add, dadd2_eq_add, dadd2_eq_add, dadd2_eq_add, dadd2_eq_add,
        dd2NatTo_storage, dd2NatTo_storage, dd2NatTo_outRate, dd2NatTo_outRate,
        dd2NatTo_storage, dd2NatTo_storage, dd2NatTo_inRate, dd2NatTo_inRate] at hN
    exact hN,
   fun hBec X₁ U₁ Y₁ X₂ U₂ Y₂ D₁ D₂ p p' u h => by
    cases p with | mk x₁ x₂ => cases p' with | mk x₁' x₂' => cases u with | mk u₁ u₂ =>
      cases h with | conj h1 h2 =>
        have hB := hBec (dd2NatOfKernel D₁) (dd2NatOfKernel D₂)
          (p := (x₁, x₂)) (p' := (x₁', x₂')) (u := (u₁, u₂)) ⟨h1, h2⟩
        have hD := dle2_of_nat_le hB
        rw [dn2_add_eq, dn2_add_eq, dn2_add_eq, dn2_add_eq, dn2_add_eq, dn2_add_eq,
            dd2NatOf_storage, dd2NatOf_storage, dd2NatOf_outRate, dd2NatOf_outRate,
            dd2NatOf_storage, dd2NatOf_storage, dd2NatOf_inRate, dd2NatOf_inRate] at hD
        exact hD⟩

-- (24) cyclic_pair_dissipative_invariant
def cyclic_pair_dissipative_invariant_wen_stmt : Prop :=
  ∀ (X₁ : Type v₁) (U₁ : Type w₁) (Y₁ : Type z₁)
    (X₂ : Type v₂) (U₂ : Type w₂) (Y₂ : Type z₂)
    (D₁ : Part2.DaoliKernelExport.DiscreteDissipative.{0, v₁, w₁, z₁} Part2.DaoliKernelExport.DNat Part2.DaoliKernelExport.natOrderedScale X₁ U₁ Y₁)
    (D₂ : Part2.DaoliKernelExport.DiscreteDissipative.{0, v₂, w₂, z₂} Part2.DaoliKernelExport.DNat Part2.DaoliKernelExport.natOrderedScale X₂ U₂ Y₂)
    (Allowed : Part2.DaoliKernelExport.Prod.{v₁, v₂} X₁ X₂ → Part2.DaoliKernelExport.Prod.{w₁, w₂} U₁ U₂ → Prop)
    (R : Part2.DaoliKernelExport.DNat),
    (∀ x₁ x₂ u₁ u₂, Allowed (Part2.DaoliKernelExport.Prod.mk x₁ x₂) (Part2.DaoliKernelExport.Prod.mk u₁ u₂) →
      Part2.DaoliKernelExport.Le
        (Part2.DaoliKernelExport.dadd
          (Part2.DaoliKernelExport.DD_inRate.{0, v₁, w₁, z₁} Part2.DaoliKernelExport.DNat Part2.DaoliKernelExport.natOrderedScale X₁ U₁ Y₁ D₁ u₁
            (Part2.DaoliKernelExport.DD_out.{0, v₁, w₁, z₁} Part2.DaoliKernelExport.DNat Part2.DaoliKernelExport.natOrderedScale X₁ U₁ Y₁ D₁ x₁ u₁))
          (Part2.DaoliKernelExport.DD_inRate.{0, v₂, w₂, z₂} Part2.DaoliKernelExport.DNat Part2.DaoliKernelExport.natOrderedScale X₂ U₂ Y₂ D₂ u₂
            (Part2.DaoliKernelExport.DD_out.{0, v₂, w₂, z₂} Part2.DaoliKernelExport.DNat Part2.DaoliKernelExport.natOrderedScale X₂ U₂ Y₂ D₂ x₂ u₂)))
        (Part2.DaoliKernelExport.dadd
          (Part2.DaoliKernelExport.DD_outRate.{0, v₁, w₁, z₁} Part2.DaoliKernelExport.DNat Part2.DaoliKernelExport.natOrderedScale X₁ U₁ Y₁ D₁ u₁
            (Part2.DaoliKernelExport.DD_out.{0, v₁, w₁, z₁} Part2.DaoliKernelExport.DNat Part2.DaoliKernelExport.natOrderedScale X₁ U₁ Y₁ D₁ x₁ u₁))
          (Part2.DaoliKernelExport.DD_outRate.{0, v₂, w₂, z₂} Part2.DaoliKernelExport.DNat Part2.DaoliKernelExport.natOrderedScale X₂ U₂ Y₂ D₂ u₂
            (Part2.DaoliKernelExport.DD_out.{0, v₂, w₂, z₂} Part2.DaoliKernelExport.DNat Part2.DaoliKernelExport.natOrderedScale X₂ U₂ Y₂ D₂ x₂ u₂)))) →
    Part2.DaoliKernelExport.DAnd
      (Part2.DaoliKernelExport.Closed.{max v₁ v₂} (Part2.DaoliKernelExport.Prod.{v₁, v₂} X₁ X₂)
        (Part2.DaoliKernelExport.DD_allowedStepRel.{0, max v₁ v₂, max w₁ w₂, max z₁ z₂}
          Part2.DaoliKernelExport.DNat Part2.DaoliKernelExport.natOrderedScale _ _ _
          (Part2.DaoliKernelExport.coupledPair.{v₁, w₁, z₁, v₂, w₂, z₂} X₁ U₁ Y₁ X₂ U₂ Y₂ D₁ D₂) Allowed)
        (fun p => Part2.DaoliKernelExport.Le
          (Part2.DaoliKernelExport.dadd
            (Part2.DaoliKernelExport.DD_storage.{0, v₁, w₁, z₁} Part2.DaoliKernelExport.DNat Part2.DaoliKernelExport.natOrderedScale X₁ U₁ Y₁ D₁ (pfst2 p))
            (Part2.DaoliKernelExport.DD_storage.{0, v₂, w₂, z₂} Part2.DaoliKernelExport.DNat Part2.DaoliKernelExport.natOrderedScale X₂ U₂ Y₂ D₂ (psnd2 p))) R))
      (Part2.DaoliKernelExport.DAnd
        (∀ x₁ x₂,
          Part2.DaoliKernelExport.Le
            (Part2.DaoliKernelExport.dadd
              (Part2.DaoliKernelExport.DD_storage.{0, v₁, w₁, z₁} Part2.DaoliKernelExport.DNat Part2.DaoliKernelExport.natOrderedScale X₁ U₁ Y₁ D₁ x₁)
              (Part2.DaoliKernelExport.DD_storage.{0, v₂, w₂, z₂} Part2.DaoliKernelExport.DNat Part2.DaoliKernelExport.natOrderedScale X₂ U₂ Y₂ D₂ x₂)) R →
          Part2.DaoliKernelExport.Gfp.{max v₁ v₂} (Part2.DaoliKernelExport.Prod.{v₁, v₂} X₁ X₂)
            (Part2.DaoliKernelExport.guardBoxOp.{max v₁ v₂} (Part2.DaoliKernelExport.Prod.{v₁, v₂} X₁ X₂)
              (Part2.DaoliKernelExport.DD_allowedStepRel.{0, max v₁ v₂, max w₁ w₂, max z₁ z₂}
                Part2.DaoliKernelExport.DNat Part2.DaoliKernelExport.natOrderedScale _ _ _
                (Part2.DaoliKernelExport.coupledPair.{v₁, w₁, z₁, v₂, w₂, z₂} X₁ U₁ Y₁ X₂ U₂ Y₂ D₁ D₂) Allowed)
              (fun p => Part2.DaoliKernelExport.Le
                (Part2.DaoliKernelExport.dadd
                  (Part2.DaoliKernelExport.DD_storage.{0, v₁, w₁, z₁} Part2.DaoliKernelExport.DNat Part2.DaoliKernelExport.natOrderedScale X₁ U₁ Y₁ D₁ (pfst2 p))
                  (Part2.DaoliKernelExport.DD_storage.{0, v₂, w₂, z₂} Part2.DaoliKernelExport.DNat Part2.DaoliKernelExport.natOrderedScale X₂ U₂ Y₂ D₂ (psnd2 p))) R))
            (Part2.DaoliKernelExport.Prod.mk x₁ x₂))
        (∀ x₁ x₂ x₁' x₂' us,
          Part2.DaoliKernelExport.Le
            (Part2.DaoliKernelExport.dadd
              (Part2.DaoliKernelExport.DD_storage.{0, v₁, w₁, z₁} Part2.DaoliKernelExport.DNat Part2.DaoliKernelExport.natOrderedScale X₁ U₁ Y₁ D₁ x₁)
              (Part2.DaoliKernelExport.DD_storage.{0, v₂, w₂, z₂} Part2.DaoliKernelExport.DNat Part2.DaoliKernelExport.natOrderedScale X₂ U₂ Y₂ D₂ x₂)) R →
          Part2.DaoliKernelExport.Trace.{max v₁ v₂, max w₁ w₂}
            (Part2.DaoliKernelExport.Prod.{v₁, v₂} X₁ X₂) (Part2.DaoliKernelExport.Prod.{w₁, w₂} U₁ U₂)
            (Part2.DaoliKernelExport.DD_toProcess.{0, max v₁ v₂, max w₁ w₂, max z₁ z₂}
              Part2.DaoliKernelExport.DNat Part2.DaoliKernelExport.natOrderedScale _ _ _
              (Part2.DaoliKernelExport.coupledPair.{v₁, w₁, z₁, v₂, w₂, z₂} X₁ U₁ Y₁ X₂ U₂ Y₂ D₁ D₂) Allowed)
            (Part2.DaoliKernelExport.Prod.mk x₁ x₂) us (Part2.DaoliKernelExport.Prod.mk x₁' x₂') →
          Part2.DaoliKernelExport.Le
            (Part2.DaoliKernelExport.dadd
              (Part2.DaoliKernelExport.DD_storage.{0, v₁, w₁, z₁} Part2.DaoliKernelExport.DNat Part2.DaoliKernelExport.natOrderedScale X₁ U₁ Y₁ D₁ x₁')
              (Part2.DaoliKernelExport.DD_storage.{0, v₂, w₂, z₂} Part2.DaoliKernelExport.DNat Part2.DaoliKernelExport.natOrderedScale X₂ U₂ Y₂ D₂ x₂')) R))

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
  Part2.DaoliKernelExport.cyclic_pair_dissipative_invariant.{v₁, w₁, z₁, v₂, w₂, z₂}

theorem cyclic_pair_dissipative_invariant_becoming_witness :
    cyclic_pair_dissipative_invariant_becoming_stmt.{v₁, w₁, z₁, v₂, w₂, z₂} :=
  fun {_ _ _ _ _ _} D₁ D₂ Allowed R hN =>
    Becoming.Kernel.DissipativeOpen.cyclic_pair_dissipative_invariant D₁ D₂ Allowed R hN

theorem cyclic_pair_dissipative_invariant_equiv :
    cyclic_pair_dissipative_invariant_wen_stmt.{v₁, w₁, z₁, v₂, w₂, z₂} ↔
    cyclic_pair_dissipative_invariant_becoming_stmt.{v₁, w₁, z₁, v₂, w₂, z₂} :=
  ⟨fun hWen {_ _ _ _ _ _} D₁ D₂ Allowed R hNeu => by
    let AllowedK : Part2.DaoliKernelExport.Prod _ _ → Part2.DaoliKernelExport.Prod _ _ → Prop :=
      fun pk uk => Allowed (pfst2 pk, psnd2 pk) (pfst2 uk, psnd2 uk)
    have hNeuK : ∀ x₁ x₂ u₁ u₂, AllowedK (Part2.DaoliKernelExport.Prod.mk x₁ x₂) (Part2.DaoliKernelExport.Prod.mk u₁ u₂) →
        Part2.DaoliKernelExport.Le
          (Part2.DaoliKernelExport.dadd (dn2OfNat (D₁.inRate u₁ (D₁.out x₁ u₁))) (dn2OfNat (D₂.inRate u₂ (D₂.out x₂ u₂))))
          (Part2.DaoliKernelExport.dadd (dn2OfNat (D₁.outRate u₁ (D₁.out x₁ u₁))) (dn2OfNat (D₂.outRate u₂ (D₂.out x₂ u₂)))) :=
      fun x₁ x₂ u₁ u₂ hA => by
        rw [← dn2_add_eq, ← dn2_add_eq]
        exact dle2_of_nat_le (hNeu x₁ x₂ u₁ u₂ hA)
    have hK := hWen _ _ _ _ _ _ (dd2NatToKernel D₁) (dd2NatToKernel D₂) AllowedK (dn2OfNat R) hNeuK
    cases hK with
    | conj hClosed hRest =>
      cases hRest with
      | conj hGfp hTr =>
        refine ⟨?_, ?_, ?_⟩
        · intro p hp p' ⟨u, hA, h1, h2⟩
          have hpK : Part2.DaoliKernelExport.Le (Part2.DaoliKernelExport.dadd (dn2OfNat (D₁.storage p.1)) (dn2OfNat (D₂.storage p.2))) (dn2OfNat R) := by
            rw [← dn2_add_eq]; exact dle2_of_nat_le hp
          have hStepK := hClosed (Part2.DaoliKernelExport.Prod.mk p.1 p.2) hpK
            (Part2.DaoliKernelExport.Prod.mk p'.1 p'.2)
            (Part2.DaoliKernelExport.Exists.mk (Part2.DaoliKernelExport.Prod.mk u.1 u.2)
              (Part2.DaoliKernelExport.DAnd.conj hA (Part2.DaoliKernelExport.DAnd.conj h1 h2)))
          have hN := nat_le_of_dle2 hStepK
          rw [dadd2_eq_add, dd2NatTo_storage, dd2NatTo_storage, nat2_roundtrip] at hN
          exact hN
        · intro x₁ x₂ hSub
          have hSubK : Part2.DaoliKernelExport.Le (Part2.DaoliKernelExport.dadd (dn2OfNat (D₁.storage x₁)) (dn2OfNat (D₂.storage x₂))) (dn2OfNat R) := by
            rw [← dn2_add_eq]; exact dle2_of_nat_le hSub
          cases hGfp x₁ x₂ hSubK with
          | mk P hPair =>
            cases hPair with
            | conj hPF hPx =>
              refine ⟨fun q => P (Part2.DaoliKernelExport.Prod.mk q.1 q.2), ?_, hPx⟩
              intro q hPq
              cases hPF (Part2.DaoliKernelExport.Prod.mk q.1 q.2) hPq with
              | conj hLe hBox =>
                refine ⟨?_, fun q' ⟨u, hA, h1, h2⟩ => ?_⟩
                · have hN := nat_le_of_dle2 hLe
                  rw [dadd2_eq_add, dd2NatTo_storage, dd2NatTo_storage, nat2_roundtrip] at hN
                  exact hN
                · exact hBox (Part2.DaoliKernelExport.Prod.mk q'.1 q'.2)
                    (Part2.DaoliKernelExport.Exists.mk (Part2.DaoliKernelExport.Prod.mk u.1 u.2)
                      (Part2.DaoliKernelExport.DAnd.conj hA (Part2.DaoliKernelExport.DAnd.conj h1 h2)))
        · intro x₁ x₂ x₁' x₂' us hSub hTrace
          have hSubK : Part2.DaoliKernelExport.Le (Part2.DaoliKernelExport.dadd (dn2OfNat (D₁.storage x₁)) (dn2OfNat (D₂.storage x₂))) (dn2OfNat R) := by
            rw [← dn2_add_eq]; exact dle2_of_nat_le hSub
          let PK : Part2.DaoliKernelExport.Process.{max v₁ v₂, max w₁ w₂}
              (Part2.DaoliKernelExport.Prod.{v₁, v₂} _ _) (Part2.DaoliKernelExport.Prod.{w₁, w₂} _ _) :=
            Part2.DaoliKernelExport.DD_toProcess.{0, max v₁ v₂, max w₁ w₂, max z₁ z₂}
              Part2.DaoliKernelExport.DNat Part2.DaoliKernelExport.natOrderedScale _ _ _
              (Part2.DaoliKernelExport.coupledPair.{v₁, w₁, z₁, v₂, w₂, z₂} _ _ _ _ _ _ (dd2NatToKernel D₁) (dd2NatToKernel D₂)) AllowedK
          let hTrK := prodTrace2ToKernel (P := (Becoming.Kernel.DissipativeOpen.coupledPair D₁ D₂).toProcess Allowed)
            (PK := PK) (fun s u t hSt =>
              Part2.DaoliKernelExport.DAnd.conj hSt.1 (Part2.DaoliKernelExport.DAnd.conj hSt.2.1 hSt.2.2)) hTrace
          have hRes := hTr x₁ x₂ x₁' x₂' _ hSubK hTrK
          have hN := nat_le_of_dle2 hRes
          rw [dadd2_eq_add, dd2NatTo_storage, dd2NatTo_storage, nat2_roundtrip] at hN
          exact hN,
   fun hBec X₁ U₁ Y₁ X₂ U₂ Y₂ D₁ D₂ Allowed R hNeu => by
    let DB1 := dd2NatOfKernel D₁
    let DB2 := dd2NatOfKernel D₂
    let AllowedB : (X₁ × X₂) → (U₁ × U₂) → Prop :=
      fun pb ub => Allowed (Part2.DaoliKernelExport.Prod.mk pb.1 pb.2) (Part2.DaoliKernelExport.Prod.mk ub.1 ub.2)
    have hNeuB : ∀ x₁ x₂ u₁ u₂, AllowedB (x₁, x₂) (u₁, u₂) →
        DB1.inRate u₁ (DB1.out x₁ u₁) + DB2.inRate u₂ (DB2.out x₂ u₂) ≤
        DB1.outRate u₁ (DB1.out x₁ u₁) + DB2.outRate u₂ (DB2.out x₂ u₂) :=
      fun x₁ x₂ u₁ u₂ hA => by
        have hN := nat_le_of_dle2 (hNeu x₁ x₂ u₁ u₂ hA)
        rw [dadd2_eq_add, dadd2_eq_add] at hN
        exact hN
    have hB := hBec DB1 DB2 AllowedB (natOfDn2 R) hNeuB
    refine Part2.DaoliKernelExport.DAnd.conj ?_ (Part2.DaoliKernelExport.DAnd.conj ?_ ?_)
    · intro p hp p' hRel
      cases p with | mk x₁ x₂ => cases p' with | mk x₁' x₂' =>
        cases hRel with | mk u hSt => cases u with | mk u₁ u₂ =>
          cases hSt with | conj hA h12 => cases h12 with | conj h1 h2 =>
            have hpB : DB1.storage x₁ + DB2.storage x₂ ≤ natOfDn2 R := by
              have hN := nat_le_of_dle2 hp
              rw [dadd2_eq_add] at hN
              exact hN
            have hRes := hB.1 (x₁, x₂) hpB (x₁', x₂') ⟨(u₁, u₂), hA, h1, h2⟩
            have hD := dle2_of_nat_le hRes
            rw [dn2_add_eq, dd2NatOf_storage, dd2NatOf_storage, dnat2_roundtrip] at hD
            exact hD
    · intro x₁ x₂ hSub
      have hSubB : DB1.storage x₁ + DB2.storage x₂ ≤ natOfDn2 R := by
        have hN := nat_le_of_dle2 hSub
        rw [dadd2_eq_add] at hN
        exact hN
      rcases hB.2.1 x₁ x₂ hSubB with ⟨P, hPF, hPx⟩
      refine Part2.DaoliKernelExport.Exists.mk
        (fun q => P (pfst2 q, psnd2 q)) (Part2.DaoliKernelExport.DAnd.conj ?_ hPx)
      intro q hPq
      cases q with | mk q₁ q₂ =>
        have hStep := hPF (q₁, q₂) hPq
        refine Part2.DaoliKernelExport.DAnd.conj ?_ (fun q' hRel => ?_)
        · have hD := dle2_of_nat_le hStep.1
          rw [dn2_add_eq, dd2NatOf_storage, dd2NatOf_storage, dnat2_roundtrip] at hD
          exact hD
        · cases q' with | mk q₁' q₂' =>
            cases hRel with | mk u hSt => cases u with | mk u₁ u₂ =>
              cases hSt with | conj hA h12 => cases h12 with | conj h1 h2 =>
                exact hStep.2 (q₁', q₂') ⟨(u₁, u₂), hA, h1, h2⟩
    · intro x₁ x₂ x₁' x₂' us hSub hTr
      have hSubB : DB1.storage x₁ + DB2.storage x₂ ≤ natOfDn2 R := by
        have hN := nat_le_of_dle2 hSub
        rw [dadd2_eq_add] at hN
        exact hN
      let hTrB := prodTrace2OfKernel (P := (Becoming.Kernel.DissipativeOpen.coupledPair DB1 DB2).toProcess AllowedB)
        (PK := Part2.DaoliKernelExport.DD_toProcess.{0, max v₁ v₂, max w₁ w₂, max z₁ z₂}
          Part2.DaoliKernelExport.DNat Part2.DaoliKernelExport.natOrderedScale _ _ _
          (Part2.DaoliKernelExport.coupledPair.{v₁, w₁, z₁, v₂, w₂, z₂} X₁ U₁ Y₁ X₂ U₂ Y₂ D₁ D₂) Allowed)
        (fun s u t hSt => by
          cases hSt with | conj hA h12 => cases h12 with | conj h1 h2 =>
            cases s; cases u; exact ⟨hA, h1, h2⟩) hTr
      have hRes := hB.2.2 x₁ x₂ x₁' x₂' _ hSubB hTrB
      have hD := dle2_of_nat_le hRes
      rw [dn2_add_eq, dd2NatOf_storage, dd2NatOf_storage, dnat2_roundtrip] at hD
      exact hD⟩

-- (25) weighted_cyclic_pair_dissipative_invariant
def weighted_cyclic_pair_dissipative_invariant_wen_stmt : Prop :=
  ∀ (w₁ w₂ : Part2.DaoliKernelExport.DNat)
    (X₁ : Type v₁) (U₁ : Type w₁) (Y₁ : Type z₁)
    (X₂ : Type v₂) (U₂ : Type w₂) (Y₂ : Type z₂)
    (D₁ : Part2.DaoliKernelExport.DiscreteDissipative.{0, v₁, w₁, z₁} Part2.DaoliKernelExport.DNat Part2.DaoliKernelExport.natOrderedScale X₁ U₁ Y₁)
    (D₂ : Part2.DaoliKernelExport.DiscreteDissipative.{0, v₂, w₂, z₂} Part2.DaoliKernelExport.DNat Part2.DaoliKernelExport.natOrderedScale X₂ U₂ Y₂)
    (Allowed : Part2.DaoliKernelExport.Prod.{v₁, v₂} X₁ X₂ → Part2.DaoliKernelExport.Prod.{w₁, w₂} U₁ U₂ → Prop)
    (R : Part2.DaoliKernelExport.DNat),
    (∀ x₁ x₂ u₁ u₂, Allowed (Part2.DaoliKernelExport.Prod.mk x₁ x₂) (Part2.DaoliKernelExport.Prod.mk u₁ u₂) →
      Part2.DaoliKernelExport.Le
        (Part2.DaoliKernelExport.dadd
          (Part2.DaoliKernelExport.dmul w₁ (Part2.DaoliKernelExport.DD_inRate.{0, v₁, w₁, z₁} Part2.DaoliKernelExport.DNat Part2.DaoliKernelExport.natOrderedScale X₁ U₁ Y₁ D₁ u₁
            (Part2.DaoliKernelExport.DD_out.{0, v₁, w₁, z₁} Part2.DaoliKernelExport.DNat Part2.DaoliKernelExport.natOrderedScale X₁ U₁ Y₁ D₁ x₁ u₁)))
          (Part2.DaoliKernelExport.dmul w₂ (Part2.DaoliKernelExport.DD_inRate.{0, v₂, w₂, z₂} Part2.DaoliKernelExport.DNat Part2.DaoliKernelExport.natOrderedScale X₂ U₂ Y₂ D₂ u₂
            (Part2.DaoliKernelExport.DD_out.{0, v₂, w₂, z₂} Part2.DaoliKernelExport.DNat Part2.DaoliKernelExport.natOrderedScale X₂ U₂ Y₂ D₂ x₂ u₂))))
        (Part2.DaoliKernelExport.dadd
          (Part2.DaoliKernelExport.dmul w₁ (Part2.DaoliKernelExport.DD_outRate.{0, v₁, w₁, z₁} Part2.DaoliKernelExport.DNat Part2.DaoliKernelExport.natOrderedScale X₁ U₁ Y₁ D₁ u₁
            (Part2.DaoliKernelExport.DD_out.{0, v₁, w₁, z₁} Part2.DaoliKernelExport.DNat Part2.DaoliKernelExport.natOrderedScale X₁ U₁ Y₁ D₁ x₁ u₁)))
          (Part2.DaoliKernelExport.dmul w₂ (Part2.DaoliKernelExport.DD_outRate.{0, v₂, w₂, z₂} Part2.DaoliKernelExport.DNat Part2.DaoliKernelExport.natOrderedScale X₂ U₂ Y₂ D₂ u₂
            (Part2.DaoliKernelExport.DD_out.{0, v₂, w₂, z₂} Part2.DaoliKernelExport.DNat Part2.DaoliKernelExport.natOrderedScale X₂ U₂ Y₂ D₂ x₂ u₂))))) →
    Part2.DaoliKernelExport.Closed.{max v₁ v₂} (Part2.DaoliKernelExport.Prod.{v₁, v₂} X₁ X₂)
      (Part2.DaoliKernelExport.DD_allowedStepRel.{0, max v₁ v₂, max w₁ w₂, max z₁ z₂}
        Part2.DaoliKernelExport.DNat Part2.DaoliKernelExport.natOrderedScale _ _ _
        (Part2.DaoliKernelExport.weightedCoupledPair.{v₁, w₁, z₁, v₂, w₂, z₂} w₁ w₂ X₁ U₁ Y₁ X₂ U₂ Y₂ D₁ D₂) Allowed)
      (fun p => Part2.DaoliKernelExport.Le
        (Part2.DaoliKernelExport.dadd
          (Part2.DaoliKernelExport.dmul w₁ (Part2.DaoliKernelExport.DD_storage.{0, v₁, w₁, z₁} Part2.DaoliKernelExport.DNat Part2.DaoliKernelExport.natOrderedScale X₁ U₁ Y₁ D₁ (pfst2 p)))
          (Part2.DaoliKernelExport.dmul w₂ (Part2.DaoliKernelExport.DD_storage.{0, v₂, w₂, z₂} Part2.DaoliKernelExport.DNat Part2.DaoliKernelExport.natOrderedScale X₂ U₂ Y₂ D₂ (psnd2 p)))) R)

def weighted_cyclic_pair_dissipative_invariant_becoming_stmt : Prop :=
  ∀ (w₁ w₂ : Nat) {X₁ : Type v₁} {U₁ : Type w₁} {Y₁ : Type z₁}
    {X₂ : Type v₂} {U₂ : Type w₂} {Y₂ : Type z₂}
    (D₁ : Becoming.Kernel.DissipativeOpen.DiscreteDissipative Nat Becoming.Kernel.DissipativeOpen.natOrderedScale X₁ U₁ Y₁)
    (D₂ : Becoming.Kernel.DissipativeOpen.DiscreteDissipative Nat Becoming.Kernel.DissipativeOpen.natOrderedScale X₂ U₂ Y₂)
    (Allowed : (X₁ × X₂) → (U₁ × U₂) → Prop) (R : Nat),
    (∀ x₁ x₂ u₁ u₂, Allowed (x₁, x₂) (u₁, u₂) →
      w₁ * D₁.inRate u₁ (D₁.out x₁ u₁) + w₂ * D₂.inRate u₂ (D₂.out x₂ u₂) ≤
      w₁ * D₁.outRate u₁ (D₁.out x₁ u₁) + w₂ * D₂.outRate u₂ (D₂.out x₂ u₂)) →
    Becoming.Kernel.Modal.Closed
      ((Becoming.Kernel.DissipativeOpen.weightedCoupledPair w₁ w₂ D₁ D₂).allowedStepRel Allowed)
      (fun p => w₁ * D₁.storage p.1 + w₂ * D₂.storage p.2 ≤ R)

theorem weighted_cyclic_pair_dissipative_invariant_wen_witness :
    weighted_cyclic_pair_dissipative_invariant_wen_stmt.{v₁, w₁, z₁, v₂, w₂, z₂} :=
  Part2.DaoliKernelExport.weighted_cyclic_pair_dissipative_invariant.{v₁, w₁, z₁, v₂, w₂, z₂}

theorem weighted_cyclic_pair_dissipative_invariant_becoming_witness :
    weighted_cyclic_pair_dissipative_invariant_becoming_stmt.{v₁, w₁, z₁, v₂, w₂, z₂} :=
  fun w₁ w₂ {_ _ _ _ _ _} D₁ D₂ Allowed R hN =>
    Becoming.Kernel.DissipativeOpen.weighted_cyclic_pair_dissipative_invariant w₁ w₂ D₁ D₂ Allowed R hN

theorem weighted_cyclic_pair_dissipative_invariant_equiv :
    weighted_cyclic_pair_dissipative_invariant_wen_stmt.{v₁, w₁, z₁, v₂, w₂, z₂} ↔
    weighted_cyclic_pair_dissipative_invariant_becoming_stmt.{v₁, w₁, z₁, v₂, w₂, z₂} :=
  ⟨fun hWen w₁ w₂ {_ _ _ _ _ _} D₁ D₂ Allowed R hNeu p hp p' ⟨u, hA, h1, h2⟩ => by
    let AllowedK : Part2.DaoliKernelExport.Prod _ _ → Part2.DaoliKernelExport.Prod _ _ → Prop :=
      fun pk uk => Allowed (pfst2 pk, psnd2 pk) (pfst2 uk, psnd2 uk)
    have hNeuK : ∀ x₁ x₂ u₁ u₂, AllowedK (Part2.DaoliKernelExport.Prod.mk x₁ x₂) (Part2.DaoliKernelExport.Prod.mk u₁ u₂) →
        Part2.DaoliKernelExport.Le
          (Part2.DaoliKernelExport.dadd
            (Part2.DaoliKernelExport.dmul (dn2OfNat w₁) (dn2OfNat (D₁.inRate u₁ (D₁.out x₁ u₁))))
            (Part2.DaoliKernelExport.dmul (dn2OfNat w₂) (dn2OfNat (D₂.inRate u₂ (D₂.out x₂ u₂)))))
          (Part2.DaoliKernelExport.dadd
            (Part2.DaoliKernelExport.dmul (dn2OfNat w₁) (dn2OfNat (D₁.outRate u₁ (D₁.out x₁ u₁))))
            (Part2.DaoliKernelExport.dmul (dn2OfNat w₂) (dn2OfNat (D₂.outRate u₂ (D₂.out x₂ u₂))))) :=
      fun x₁ x₂ u₁ u₂ hAllow => by
        rw [← dn2_mul_eq, ← dn2_mul_eq, ← dn2_mul_eq, ← dn2_mul_eq, ← dn2_add_eq, ← dn2_add_eq]
        exact dle2_of_nat_le (hNeu x₁ x₂ u₁ u₂ hAllow)
    have hpK : Part2.DaoliKernelExport.Le
        (Part2.DaoliKernelExport.dadd
          (Part2.DaoliKernelExport.dmul (dn2OfNat w₁) (dn2OfNat (D₁.storage p.1)))
          (Part2.DaoliKernelExport.dmul (dn2OfNat w₂) (dn2OfNat (D₂.storage p.2)))) (dn2OfNat R) := by
      rw [← dn2_mul_eq, ← dn2_mul_eq, ← dn2_add_eq]; exact dle2_of_nat_le hp
    have hK := hWen (dn2OfNat w₁) (dn2OfNat w₂) _ _ _ _ _ _ (dd2NatToKernel D₁) (dd2NatToKernel D₂)
      AllowedK (dn2OfNat R) hNeuK (Part2.DaoliKernelExport.Prod.mk p.1 p.2) hpK
      (Part2.DaoliKernelExport.Prod.mk p'.1 p'.2)
      (Part2.DaoliKernelExport.Exists.mk (Part2.DaoliKernelExport.Prod.mk u.1 u.2)
        (Part2.DaoliKernelExport.DAnd.conj hA (Part2.DaoliKernelExport.DAnd.conj h1 h2)))
    have hN := nat_le_of_dle2 hK
    rw [dadd2_eq_add, dmul2_eq_mul, dmul2_eq_mul, nat2_roundtrip, nat2_roundtrip,
        dd2NatTo_storage, dd2NatTo_storage, nat2_roundtrip] at hN
    exact hN,
   fun hBec w₁ w₂ X₁ U₁ Y₁ X₂ U₂ Y₂ D₁ D₂ Allowed R hNeu p hp p' hRel => by
    let DB1 := dd2NatOfKernel D₁
    let DB2 := dd2NatOfKernel D₂
    let AllowedB : (X₁ × X₂) → (U₁ × U₂) → Prop :=
      fun pb ub => Allowed (Part2.DaoliKernelExport.Prod.mk pb.1 pb.2) (Part2.DaoliKernelExport.Prod.mk ub.1 ub.2)
    have hNeuB : ∀ x₁ x₂ u₁ u₂, AllowedB (x₁, x₂) (u₁, u₂) →
        natOfDn2 w₁ * DB1.inRate u₁ (DB1.out x₁ u₁) + natOfDn2 w₂ * DB2.inRate u₂ (DB2.out x₂ u₂) ≤
        natOfDn2 w₁ * DB1.outRate u₁ (DB1.out x₁ u₁) + natOfDn2 w₂ * DB2.outRate u₂ (DB2.out x₂ u₂) :=
      fun x₁ x₂ u₁ u₂ hAllow => by
        have hN := nat_le_of_dle2 (hNeu x₁ x₂ u₁ u₂ hAllow)
        rw [dadd2_eq_add, dadd2_eq_add, dmul2_eq_mul, dmul2_eq_mul, dmul2_eq_mul, dmul2_eq_mul] at hN
        exact hN
    cases p with | mk x₁ x₂ => cases p' with | mk x₁' x₂' =>
      cases hRel with | mk u hSt => cases u with | mk u₁ u₂ =>
        cases hSt with | conj hA h12 => cases h12 with | conj h1 h2 =>
          have hpB : natOfDn2 w₁ * DB1.storage x₁ + natOfDn2 w₂ * DB2.storage x₂ ≤ natOfDn2 R := by
            have hN := nat_le_of_dle2 hp
            rw [dadd2_eq_add, dmul2_eq_mul, dmul2_eq_mul] at hN
            exact hN
          have hB := hBec (natOfDn2 w₁) (natOfDn2 w₂) DB1 DB2 AllowedB (natOfDn2 R) hNeuB
            (x₁, x₂) hpB (x₁', x₂') ⟨(u₁, u₂), hA, h1, h2⟩
          have hD := dle2_of_nat_le hB
          rw [dn2_add_eq, dn2_mul_eq, dn2_mul_eq, dnat2_roundtrip, dnat2_roundtrip,
              dd2NatOf_storage, dd2NatOf_storage, dnat2_roundtrip] at hD
          exact hD⟩

-- (26) OrderedScale.add_comm_of_interchange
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

-- (27) OrderedScale.interchange_of_comm_assoc
def interchange_of_comm_assoc_wen_stmt : Prop :=
  ∀ (V : Type u) (M : DaoliKernelExport.OrderedScale.{u} V),
    (∀ a b : V, DEq.{u + 1} V (OS_add.{u} V M a b) (OS_add.{u} V M b a)) →
    (∀ a b c : V, DEq.{u + 1} V (OS_add.{u} V M (OS_add.{u} V M a b) c) (OS_add.{u} V M a (OS_add.{u} V M b c))) →
    DaoliKernelExport.Interchange.{u} V M

def interchange_of_comm_assoc_becoming_stmt : Prop :=
  ∀ {V : Type u} (M : Becoming.Kernel.DissipativeOpen.OrderedScale V),
    (∀ a b : V, M.add a b = M.add b a) →
    (∀ a b c : V, M.add (M.add a b) c = M.add a (M.add b c)) →
    Becoming.Kernel.DissipativeOpen.Interchange M

theorem interchange_of_comm_assoc_wen_witness : interchange_of_comm_assoc_wen_stmt.{u} :=
  DaoliKernelExport.OrderedScale.interchange_of_comm_assoc.{u}

theorem interchange_of_comm_assoc_becoming_witness : interchange_of_comm_assoc_becoming_stmt.{u} :=
  fun {_} M hC hA => Becoming.Kernel.DissipativeOpen.OrderedScale.interchange_of_comm_assoc M hC hA

theorem interchange_of_comm_assoc_equiv :
    interchange_of_comm_assoc_wen_stmt.{u} ↔ interchange_of_comm_assoc_becoming_stmt.{u} :=
  ⟨fun hWen {_} M hC hA a b c d =>
    deq_iff_eq.mp (hWen _ (osToKernel M)
      (fun x y => deq_iff_eq.mpr (hC x y))
      (fun x y z0 => deq_iff_eq.mpr (hA x y z0)) a b c d),
   fun hBec V M hC hA a b c d => by
    cases M with
    | mk z0 ad le0 hr ht hza haz ha =>
      exact deq_iff_eq.mpr (hBec
        (osOfKernel (DaoliKernelExport.OrderedScale.mk z0 ad le0 hr ht hza haz ha))
        (fun x y => deq_iff_eq.mp (hC x y))
        (fun x y z1 => deq_iff_eq.mp (hA x y z1)) a b c d)⟩

-- (28) OrderedScale.interchange_iff_comm_assoc
def interchange_iff_comm_assoc_wen_stmt : Prop :=
  ∀ (V : Type u) (M : DaoliKernelExport.OrderedScale.{u} V),
    DAnd
      (DaoliKernelExport.Interchange.{u} V M →
        DAnd
          (∀ a b : V, DEq.{u + 1} V (OS_add.{u} V M a b) (OS_add.{u} V M b a))
          (∀ a b c : V, DEq.{u + 1} V (OS_add.{u} V M (OS_add.{u} V M a b) c) (OS_add.{u} V M a (OS_add.{u} V M b c))))
      (DAnd
        (∀ a b : V, DEq.{u + 1} V (OS_add.{u} V M a b) (OS_add.{u} V M b a))
        (∀ a b c : V, DEq.{u + 1} V (OS_add.{u} V M (OS_add.{u} V M a b) c) (OS_add.{u} V M a (OS_add.{u} V M b c))) →
        DaoliKernelExport.Interchange.{u} V M)

def interchange_iff_comm_assoc_becoming_stmt : Prop :=
  ∀ {V : Type u} (M : Becoming.Kernel.DissipativeOpen.OrderedScale V),
    Becoming.Kernel.DissipativeOpen.Interchange M ↔
    (∀ a b : V, M.add a b = M.add b a) ∧
    (∀ a b c : V, M.add (M.add a b) c = M.add a (M.add b c))

theorem interchange_iff_comm_assoc_wen_witness : interchange_iff_comm_assoc_wen_stmt.{u} :=
  DaoliKernelExport.OrderedScale.interchange_iff_comm_assoc.{u}

theorem interchange_iff_comm_assoc_becoming_witness : interchange_iff_comm_assoc_becoming_stmt.{u} :=
  fun {_} M => Becoming.Kernel.DissipativeOpen.OrderedScale.interchange_iff_comm_assoc M

theorem interchange_iff_comm_assoc_equiv :
    interchange_iff_comm_assoc_wen_stmt.{u} ↔ interchange_iff_comm_assoc_becoming_stmt.{u} :=
  ⟨fun hWen {_} M => by
    have hK := hWen _ (osToKernel M)
    cases hK with
    | conj hFwd hBwd =>
      exact
        ⟨fun hI =>
          let h := dand_iff_and.mp (hFwd (fun a b c d => deq_iff_eq.mpr (hI a b c d)))
          ⟨fun a b => deq_iff_eq.mp (h.1 a b), fun a b c => deq_iff_eq.mp (h.2 a b c)⟩,
         fun ⟨hC, hA⟩ a b c d =>
          deq_iff_eq.mp (hBwd (DAnd.conj
            (fun x y => deq_iff_eq.mpr (hC x y))
            (fun x y z0 => deq_iff_eq.mpr (hA x y z0))) a b c d)⟩,
   fun hBec V M => by
    cases M with
    | mk z0 ad le0 hr ht hza haz ha =>
      have hB := hBec (osOfKernel (DaoliKernelExport.OrderedScale.mk z0 ad le0 hr ht hza haz ha))
      exact DAnd.conj
        (fun hI =>
          let h := hB.mp (fun a b c d => deq_iff_eq.mp (hI a b c d))
          DAnd.conj (fun a b => deq_iff_eq.mpr (h.1 a b)) (fun a b c => deq_iff_eq.mpr (h.2 a b c)))
        (fun hCA a b c d =>
          let h := dand_iff_and.mp hCA
          deq_iff_eq.mpr (hB.mpr ⟨fun x y => deq_iff_eq.mp (h.1 x y),
            fun x y z1 => deq_iff_eq.mp (h.2 x y z1)⟩ a b c d))⟩

-- (29) coupledScalePair_le
def coupledScalePair_le_wen_stmt : Prop :=
  ∀ (V : Type u) (M : Part2.DaoliKernelExport.OrderedScale.{u} V),
    Part2.DaoliKernelExport.Interchange.{u} V M →
    ∀ (X₁ : Type v₁) (U₁ : Type w₁) (Y₁ : Type z₁)
      (X₂ : Type v₂) (U₂ : Type w₂) (Y₂ : Type z₂)
      (D₁ : Part2.DaoliKernelExport.DiscreteDissipative.{u, v₁, w₁, z₁} V M X₁ U₁ Y₁)
      (D₂ : Part2.DaoliKernelExport.DiscreteDissipative.{u, v₂, w₂, z₂} V M X₂ U₂ Y₂)
      (x₁ x₁' : X₁) (x₂ x₂' : X₂) (u₁ : U₁) (u₂ : U₂),
    Part2.DaoliKernelExport.DD_step.{u, v₁, w₁, z₁} V M X₁ U₁ Y₁ D₁ x₁ u₁ x₁' →
    Part2.DaoliKernelExport.DD_step.{u, v₂, w₂, z₂} V M X₂ U₂ Y₂ D₂ x₂ u₂ x₂' →
    Part2.DaoliKernelExport.OS_le.{u} V M
      (Part2.DaoliKernelExport.OS_add.{u} V M
        (Part2.DaoliKernelExport.OS_add.{u} V M
          (Part2.DaoliKernelExport.DD_storage.{u, v₁, w₁, z₁} V M X₁ U₁ Y₁ D₁ x₁')
          (Part2.DaoliKernelExport.DD_storage.{u, v₂, w₂, z₂} V M X₂ U₂ Y₂ D₂ x₂'))
        (Part2.DaoliKernelExport.OS_add.{u} V M
          (Part2.DaoliKernelExport.DD_outRate.{u, v₁, w₁, z₁} V M X₁ U₁ Y₁ D₁ u₁
            (Part2.DaoliKernelExport.DD_out.{u, v₁, w₁, z₁} V M X₁ U₁ Y₁ D₁ x₁ u₁))
          (Part2.DaoliKernelExport.DD_outRate.{u, v₂, w₂, z₂} V M X₂ U₂ Y₂ D₂ u₂
            (Part2.DaoliKernelExport.DD_out.{u, v₂, w₂, z₂} V M X₂ U₂ Y₂ D₂ x₂ u₂))))
      (Part2.DaoliKernelExport.OS_add.{u} V M
        (Part2.DaoliKernelExport.OS_add.{u} V M
          (Part2.DaoliKernelExport.DD_storage.{u, v₁, w₁, z₁} V M X₁ U₁ Y₁ D₁ x₁)
          (Part2.DaoliKernelExport.DD_storage.{u, v₂, w₂, z₂} V M X₂ U₂ Y₂ D₂ x₂))
        (Part2.DaoliKernelExport.OS_add.{u} V M
          (Part2.DaoliKernelExport.DD_inRate.{u, v₁, w₁, z₁} V M X₁ U₁ Y₁ D₁ u₁
            (Part2.DaoliKernelExport.DD_out.{u, v₁, w₁, z₁} V M X₁ U₁ Y₁ D₁ x₁ u₁))
          (Part2.DaoliKernelExport.DD_inRate.{u, v₂, w₂, z₂} V M X₂ U₂ Y₂ D₂ u₂
            (Part2.DaoliKernelExport.DD_out.{u, v₂, w₂, z₂} V M X₂ U₂ Y₂ D₂ x₂ u₂))))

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
  Part2.DaoliKernelExport.coupledScalePair_le.{u, v₁, w₁, z₁, v₂, w₂, z₂}

theorem coupledScalePair_le_becoming_witness : coupledScalePair_le_becoming_stmt.{u, v₁, w₁, z₁, v₂, w₂, z₂} :=
  fun {_ _} hI {_ _ _ _ _ _} D₁ D₂ {_ _ _} h => Becoming.Kernel.DissipativeOpen.coupledScalePair_le hI D₁ D₂ h

theorem coupledScalePair_le_equiv :
    coupledScalePair_le_wen_stmt.{u, v₁, w₁, z₁, v₂, w₂, z₂} ↔
    coupledScalePair_le_becoming_stmt.{u, v₁, w₁, z₁, v₂, w₂, z₂} :=
  ⟨fun hWen {_} M hI {_ _ _ _ _ _} D₁ D₂ {p p' u} ⟨h1, h2⟩ =>
    hWen _ (os2ToKernel M) (fun a b c d => deq2_iff_eq.mpr (hI a b c d))
      _ _ _ _ _ _ (dd2ToKernel D₁) (dd2ToKernel D₂) p.1 p'.1 p.2 p'.2 u.1 u.2 h1 h2,
   fun hBec V M hI X₁ U₁ Y₁ X₂ U₂ Y₂ D₁ D₂ x₁ x₁' x₂ x₂' u₁ u₂ h1 h2 => by
    cases M with
    | mk z0 ad le0 hr ht hza haz ha =>
      cases D₁ with
      | mk st1 ot1 sg1 ir1 or1 ds1 =>
        cases D₂ with
        | mk st2 ot2 sg2 ir2 or2 ds2 =>
          let MB := os2OfKernel (Part2.DaoliKernelExport.OrderedScale.mk z0 ad le0 hr ht hza haz ha)
          let DB1 : Becoming.Kernel.DissipativeOpen.DiscreteDissipative V MB X₁ U₁ Y₁ :=
            ⟨st1, ot1, sg1, ir1, or1, ds1⟩
          let DB2 : Becoming.Kernel.DissipativeOpen.DiscreteDissipative V MB X₂ U₂ Y₂ :=
            ⟨st2, ot2, sg2, ir2, or2, ds2⟩
          exact hBec (fun a b c d => deq2_iff_eq.mp (hI a b c d)) DB1 DB2
            (p := (x₁, x₂)) (p' := (x₁', x₂')) (u := (u₁, u₂)) ⟨h1, h2⟩⟩

-- (30a) cyclic_scale_pair_invariant (compat export)
def cyclic_scale_pair_invariant_wen_stmt : Prop :=
  ∀ (V : Type u) (M : Part2.DaoliKernelExport.OrderedScale.{u} V),
    Part2.DaoliKernelExport.Interchange.{u} V M →
    Part2.DaoliKernelExport.RightCancellative.{u} V M →
    ∀ (X₁ : Type v₁) (U₁ : Type w₁) (Y₁ : Type z₁)
      (X₂ : Type v₂) (U₂ : Type w₂) (Y₂ : Type z₂)
      (D₁ : Part2.DaoliKernelExport.DiscreteDissipative.{u, v₁, w₁, z₁} V M X₁ U₁ Y₁)
      (D₂ : Part2.DaoliKernelExport.DiscreteDissipative.{u, v₂, w₂, z₂} V M X₂ U₂ Y₂)
      (Allowed : Part2.DaoliKernelExport.Prod.{v₁, v₂} X₁ X₂ → Part2.DaoliKernelExport.Prod.{w₁, w₂} U₁ U₂ → Prop)
      (R : V),
    (∀ x₁ x₂ u₁ u₂, Allowed (Part2.DaoliKernelExport.Prod.mk x₁ x₂) (Part2.DaoliKernelExport.Prod.mk u₁ u₂) →
      Part2.DaoliKernelExport.OS_le.{u} V M
        (Part2.DaoliKernelExport.OS_add.{u} V M
          (Part2.DaoliKernelExport.DD_inRate.{u, v₁, w₁, z₁} V M X₁ U₁ Y₁ D₁ u₁
            (Part2.DaoliKernelExport.DD_out.{u, v₁, w₁, z₁} V M X₁ U₁ Y₁ D₁ x₁ u₁))
          (Part2.DaoliKernelExport.DD_inRate.{u, v₂, w₂, z₂} V M X₂ U₂ Y₂ D₂ u₂
            (Part2.DaoliKernelExport.DD_out.{u, v₂, w₂, z₂} V M X₂ U₂ Y₂ D₂ x₂ u₂)))
        (Part2.DaoliKernelExport.OS_add.{u} V M
          (Part2.DaoliKernelExport.DD_outRate.{u, v₁, w₁, z₁} V M X₁ U₁ Y₁ D₁ u₁
            (Part2.DaoliKernelExport.DD_out.{u, v₁, w₁, z₁} V M X₁ U₁ Y₁ D₁ x₁ u₁))
          (Part2.DaoliKernelExport.DD_outRate.{u, v₂, w₂, z₂} V M X₂ U₂ Y₂ D₂ u₂
            (Part2.DaoliKernelExport.DD_out.{u, v₂, w₂, z₂} V M X₂ U₂ Y₂ D₂ x₂ u₂)))) →
    Part2.DaoliKernelExport.Closed.{max v₁ v₂}
      (Part2.DaoliKernelExport.Prod.{v₁, v₂} X₁ X₂)
      (coupled_rel2.{u, v₁, w₁, z₁, v₂, w₂, z₂} V M X₁ U₁ Y₁ X₂ U₂ Y₂ D₁ D₂ Allowed)
      (coupled_sublevel2.{u, v₁, v₂} V M X₁ X₂
        (Part2.DaoliKernelExport.DD_storage.{u, v₁, w₁, z₁} V M X₁ U₁ Y₁ D₁)
        (Part2.DaoliKernelExport.DD_storage.{u, v₂, w₂, z₂} V M X₂ U₂ Y₂ D₂) R)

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
  fun V M hI hCancel X₁ U₁ Y₁ X₂ U₂ Y₂ D₁ D₂ Allowed R hNeu p hp p' hRel =>
    Part2.DaoliKernelExport.cyclic_scale_pair_invariant.{u, v₁, w₁, z₁, v₂, w₂, z₂}
      V M hI hCancel X₁ U₁ Y₁ X₂ U₂ Y₂ D₁ D₂ Allowed R hNeu p hp p' hRel

theorem cyclic_scale_pair_invariant_becoming_witness :
    cyclic_scale_pair_invariant_becoming_stmt.{u, v₁, w₁, z₁, v₂, w₂, z₂} :=
  fun {_ _} hI hCancel {_ _ _ _ _ _} D₁ D₂ Allowed R hNeu =>
    (Becoming.Kernel.DissipativeOpen.cyclic_scale_pair_dissipative_invariant
      hI hCancel D₁ D₂ Allowed R hNeu).1

theorem cyclic_scale_pair_invariant_equiv :
    cyclic_scale_pair_invariant_wen_stmt.{u, v₁, w₁, z₁, v₂, w₂, z₂} ↔
    cyclic_scale_pair_invariant_becoming_stmt.{u, v₁, w₁, z₁, v₂, w₂, z₂} :=
  ⟨fun hWen {_} M hI hCancel {_ _ _ _ _ _} D₁ D₂ Allowed R hCyclicNeutral p hp p' ⟨u, hA, h1, h2⟩ =>
    let AllowedK : Part2.DaoliKernelExport.Prod _ _ → Part2.DaoliKernelExport.Prod _ _ → Prop :=
      fun pk uk => Allowed (pfst2 pk, psnd2 pk) (pfst2 uk, psnd2 uk)
    hWen _ (os2ToKernel M) (fun a b c d => deq2_iff_eq.mpr (hI a b c d)) (fun _ _ _ => hCancel)
      _ _ _ _ _ _ (dd2ToKernel D₁) (dd2ToKernel D₂) AllowedK R hCyclicNeutral
      (Part2.DaoliKernelExport.Prod.mk p.1 p.2) hp (Part2.DaoliKernelExport.Prod.mk p'.1 p'.2)
      (Part2.DaoliKernelExport.Exists.mk (Part2.DaoliKernelExport.Prod.mk u.1 u.2)
        (Part2.DaoliKernelExport.DAnd.conj hA (Part2.DaoliKernelExport.DAnd.conj h1 h2))),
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
                      let MB := os2OfKernel (Part2.DaoliKernelExport.OrderedScale.mk z0 ad le0 hr ht hza haz ha)
                      let DB1 : Becoming.Kernel.DissipativeOpen.DiscreteDissipative V MB X₁ U₁ Y₁ :=
                        ⟨st1, ot1, sg1, ir1, or1, ds1⟩
                      let DB2 : Becoming.Kernel.DissipativeOpen.DiscreteDissipative V MB X₂ U₂ Y₂ :=
                        ⟨st2, ot2, sg2, ir2, or2, ds2⟩
                      let AllowedB : (X₁ × X₂) → (U₁ × U₂) → Prop :=
                        fun pb ub => Allowed (Part2.DaoliKernelExport.Prod.mk pb.1 pb.2) (Part2.DaoliKernelExport.Prod.mk ub.1 ub.2)
                      exact hBec (fun a b c d => deq2_iff_eq.mp (hI a b c d)) (fun {_ _ _} h => hCancel _ _ _ h) DB1 DB2 AllowedB R
                        hNeu (x₁, x₂) hp (x₁', x₂') ⟨(u₁, u₂), hA, h1, h2⟩⟩

-- (30) cyclic_scale_pair_dissipative_invariant
def cyclic_scale_pair_dissipative_invariant_wen_stmt : Prop :=
  ∀ (V : Type u) (M : Part2.DaoliKernelExport.OrderedScale.{u} V)
    (hI : Part2.DaoliKernelExport.Interchange.{u} V M),
    Part2.DaoliKernelExport.RightCancellative.{u} V M →
    ∀ (X₁ : Type v₁) (U₁ : Type w₁) (Y₁ : Type z₁)
      (X₂ : Type v₂) (U₂ : Type w₂) (Y₂ : Type z₂)
      (D₁ : Part2.DaoliKernelExport.DiscreteDissipative.{u, v₁, w₁, z₁} V M X₁ U₁ Y₁)
      (D₂ : Part2.DaoliKernelExport.DiscreteDissipative.{u, v₂, w₂, z₂} V M X₂ U₂ Y₂)
      (Allowed : Part2.DaoliKernelExport.Prod.{v₁, v₂} X₁ X₂ → Part2.DaoliKernelExport.Prod.{w₁, w₂} U₁ U₂ → Prop)
      (R : V),
    (∀ x₁ x₂ u₁ u₂, Allowed (Part2.DaoliKernelExport.Prod.mk x₁ x₂) (Part2.DaoliKernelExport.Prod.mk u₁ u₂) →
      Part2.DaoliKernelExport.OS_le.{u} V M
        (Part2.DaoliKernelExport.OS_add.{u} V M
          (Part2.DaoliKernelExport.DD_inRate.{u, v₁, w₁, z₁} V M X₁ U₁ Y₁ D₁ u₁
            (Part2.DaoliKernelExport.DD_out.{u, v₁, w₁, z₁} V M X₁ U₁ Y₁ D₁ x₁ u₁))
          (Part2.DaoliKernelExport.DD_inRate.{u, v₂, w₂, z₂} V M X₂ U₂ Y₂ D₂ u₂
            (Part2.DaoliKernelExport.DD_out.{u, v₂, w₂, z₂} V M X₂ U₂ Y₂ D₂ x₂ u₂)))
        (Part2.DaoliKernelExport.OS_add.{u} V M
          (Part2.DaoliKernelExport.DD_outRate.{u, v₁, w₁, z₁} V M X₁ U₁ Y₁ D₁ u₁
            (Part2.DaoliKernelExport.DD_out.{u, v₁, w₁, z₁} V M X₁ U₁ Y₁ D₁ x₁ u₁))
          (Part2.DaoliKernelExport.DD_outRate.{u, v₂, w₂, z₂} V M X₂ U₂ Y₂ D₂ u₂
            (Part2.DaoliKernelExport.DD_out.{u, v₂, w₂, z₂} V M X₂ U₂ Y₂ D₂ x₂ u₂)))) →
    Part2.DaoliKernelExport.DAnd
      (Part2.DaoliKernelExport.Closed.{max v₁ v₂} (Part2.DaoliKernelExport.Prod.{v₁, v₂} X₁ X₂)
        (Part2.DaoliKernelExport.DD_allowedStepRel.{u, max v₁ v₂, max w₁ w₂, max z₁ z₂} V M _ _ _
          (Part2.DaoliKernelExport.coupledScalePair.{u, v₁, w₁, z₁, v₂, w₂, z₂} V M hI X₁ U₁ Y₁ X₂ U₂ Y₂ D₁ D₂) Allowed)
        (coupled_sublevel2.{u, v₁, v₂} V M X₁ X₂
          (Part2.DaoliKernelExport.DD_storage.{u, v₁, w₁, z₁} V M X₁ U₁ Y₁ D₁)
          (Part2.DaoliKernelExport.DD_storage.{u, v₂, w₂, z₂} V M X₂ U₂ Y₂ D₂) R))
      (Part2.DaoliKernelExport.DAnd
        (∀ x₁ x₂,
          Part2.DaoliKernelExport.OS_le.{u} V M
            (Part2.DaoliKernelExport.OS_add.{u} V M
              (Part2.DaoliKernelExport.DD_storage.{u, v₁, w₁, z₁} V M X₁ U₁ Y₁ D₁ x₁)
              (Part2.DaoliKernelExport.DD_storage.{u, v₂, w₂, z₂} V M X₂ U₂ Y₂ D₂ x₂)) R →
          Part2.DaoliKernelExport.Gfp.{max v₁ v₂} (Part2.DaoliKernelExport.Prod.{v₁, v₂} X₁ X₂)
            (Part2.DaoliKernelExport.guardBoxOp.{max v₁ v₂} (Part2.DaoliKernelExport.Prod.{v₁, v₂} X₁ X₂)
              (Part2.DaoliKernelExport.DD_allowedStepRel.{u, max v₁ v₂, max w₁ w₂, max z₁ z₂} V M _ _ _
                (Part2.DaoliKernelExport.coupledScalePair.{u, v₁, w₁, z₁, v₂, w₂, z₂} V M hI X₁ U₁ Y₁ X₂ U₂ Y₂ D₁ D₂) Allowed)
              (coupled_sublevel2.{u, v₁, v₂} V M X₁ X₂
                (Part2.DaoliKernelExport.DD_storage.{u, v₁, w₁, z₁} V M X₁ U₁ Y₁ D₁)
                (Part2.DaoliKernelExport.DD_storage.{u, v₂, w₂, z₂} V M X₂ U₂ Y₂ D₂) R))
            (Part2.DaoliKernelExport.Prod.mk x₁ x₂))
        (∀ x₁ x₂ x₁' x₂' us,
          Part2.DaoliKernelExport.OS_le.{u} V M
            (Part2.DaoliKernelExport.OS_add.{u} V M
              (Part2.DaoliKernelExport.DD_storage.{u, v₁, w₁, z₁} V M X₁ U₁ Y₁ D₁ x₁)
              (Part2.DaoliKernelExport.DD_storage.{u, v₂, w₂, z₂} V M X₂ U₂ Y₂ D₂ x₂)) R →
          Part2.DaoliKernelExport.Trace.{max v₁ v₂, max w₁ w₂}
            (Part2.DaoliKernelExport.Prod.{v₁, v₂} X₁ X₂) (Part2.DaoliKernelExport.Prod.{w₁, w₂} U₁ U₂)
            (Part2.DaoliKernelExport.DD_toProcess.{u, max v₁ v₂, max w₁ w₂, max z₁ z₂} V M _ _ _
              (Part2.DaoliKernelExport.coupledScalePair.{u, v₁, w₁, z₁, v₂, w₂, z₂} V M hI X₁ U₁ Y₁ X₂ U₂ Y₂ D₁ D₂) Allowed)
            (Part2.DaoliKernelExport.Prod.mk x₁ x₂) us (Part2.DaoliKernelExport.Prod.mk x₁' x₂') →
          Part2.DaoliKernelExport.OS_le.{u} V M
            (Part2.DaoliKernelExport.OS_add.{u} V M
              (Part2.DaoliKernelExport.DD_storage.{u, v₁, w₁, z₁} V M X₁ U₁ Y₁ D₁ x₁')
              (Part2.DaoliKernelExport.DD_storage.{u, v₂, w₂, z₂} V M X₂ U₂ Y₂ D₂ x₂')) R))

def cyclic_scale_pair_dissipative_invariant_becoming_stmt : Prop :=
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
  Part2.DaoliKernelExport.cyclic_scale_pair_dissipative_invariant.{u, v₁, w₁, z₁, v₂, w₂, z₂}

theorem cyclic_scale_pair_dissipative_invariant_becoming_witness :
    cyclic_scale_pair_dissipative_invariant_becoming_stmt.{u, v₁, w₁, z₁, v₂, w₂, z₂} :=
  fun {_ _} hI hC {_ _ _ _ _ _} D₁ D₂ Allowed R hN =>
    Becoming.Kernel.DissipativeOpen.cyclic_scale_pair_dissipative_invariant hI hC D₁ D₂ Allowed R hN

theorem cyclic_scale_pair_dissipative_invariant_equiv :
    cyclic_scale_pair_dissipative_invariant_wen_stmt.{u, v₁, w₁, z₁, v₂, w₂, z₂} ↔
    cyclic_scale_pair_dissipative_invariant_becoming_stmt.{u, v₁, w₁, z₁, v₂, w₂, z₂} :=
  ⟨fun hWen {_} M hI hCancel {_ _ _ _ _ _} D₁ D₂ Allowed R hNeu => by
    let AllowedK : Part2.DaoliKernelExport.Prod _ _ → Part2.DaoliKernelExport.Prod _ _ → Prop :=
      fun pk uk => Allowed (pfst2 pk, psnd2 pk) (pfst2 uk, psnd2 uk)
    have hK := hWen _ (os2ToKernel M) (fun a b c d => deq2_iff_eq.mpr (hI a b c d))
      (fun _ _ _ => hCancel) _ _ _ _ _ _ (dd2ToKernel D₁) (dd2ToKernel D₂) AllowedK R hNeu
    cases hK with
    | conj hClosed hRest =>
      cases hRest with
      | conj hGfp hTr =>
        refine ⟨?_, ?_, ?_⟩
        · intro p hp p' ⟨u, hA, h1, h2⟩
          exact hClosed (Part2.DaoliKernelExport.Prod.mk p.1 p.2) hp
            (Part2.DaoliKernelExport.Prod.mk p'.1 p'.2)
            (Part2.DaoliKernelExport.Exists.mk (Part2.DaoliKernelExport.Prod.mk u.1 u.2)
              (Part2.DaoliKernelExport.DAnd.conj hA (Part2.DaoliKernelExport.DAnd.conj h1 h2)))
        · intro x₁ x₂ hSub
          cases hGfp x₁ x₂ hSub with
          | mk P hPair =>
            cases hPair with
            | conj hPF hPx =>
              refine ⟨fun q => P (Part2.DaoliKernelExport.Prod.mk q.1 q.2), ?_, hPx⟩
              intro q hPq
              cases hPF (Part2.DaoliKernelExport.Prod.mk q.1 q.2) hPq with
              | conj hLe hBox =>
                refine ⟨hLe, fun q' ⟨u, hA, h1, h2⟩ =>
                  hBox (Part2.DaoliKernelExport.Prod.mk q'.1 q'.2)
                    (Part2.DaoliKernelExport.Exists.mk (Part2.DaoliKernelExport.Prod.mk u.1 u.2)
                      (Part2.DaoliKernelExport.DAnd.conj hA (Part2.DaoliKernelExport.DAnd.conj h1 h2)))⟩
        · intro x₁ x₂ x₁' x₂' us hSub hTrace
          let PK : Part2.DaoliKernelExport.Process.{max v₁ v₂, max w₁ w₂}
              (Part2.DaoliKernelExport.Prod.{v₁, v₂} _ _) (Part2.DaoliKernelExport.Prod.{w₁, w₂} _ _) :=
            Part2.DaoliKernelExport.DD_toProcess.{u, max v₁ v₂, max w₁ w₂, max z₁ z₂}
              _ (os2ToKernel M) _ _ _
              (Part2.DaoliKernelExport.coupledScalePair.{u, v₁, w₁, z₁, v₂, w₂, z₂} _ (os2ToKernel M)
                (fun a b c d => deq2_iff_eq.mpr (hI a b c d)) _ _ _ _ _ _ (dd2ToKernel D₁) (dd2ToKernel D₂)) AllowedK
          let hTrK := prodTrace2ToKernel (P := (Becoming.Kernel.DissipativeOpen.coupledScalePair hI D₁ D₂).toProcess Allowed)
            (PK := PK) (fun s u t hSt =>
              Part2.DaoliKernelExport.DAnd.conj hSt.1 (Part2.DaoliKernelExport.DAnd.conj hSt.2.1 hSt.2.2)) hTrace
          exact hTr x₁ x₂ x₁' x₂' _ hSub hTrK,
   fun hBec V M hI hCancel X₁ U₁ Y₁ X₂ U₂ Y₂ D₁ D₂ Allowed R hNeu => by
    cases M with
    | mk z0 ad le0 hr ht hza haz ha =>
      cases D₁ with
      | mk st1 ot1 sg1 ir1 or1 ds1 =>
        cases D₂ with
        | mk st2 ot2 sg2 ir2 or2 ds2 =>
          let MB := os2OfKernel (Part2.DaoliKernelExport.OrderedScale.mk z0 ad le0 hr ht hza haz ha)
          let DB1 : Becoming.Kernel.DissipativeOpen.DiscreteDissipative V MB X₁ U₁ Y₁ :=
            ⟨st1, ot1, sg1, ir1, or1, ds1⟩
          let DB2 : Becoming.Kernel.DissipativeOpen.DiscreteDissipative V MB X₂ U₂ Y₂ :=
            ⟨st2, ot2, sg2, ir2, or2, ds2⟩
          let AllowedB : (X₁ × X₂) → (U₁ × U₂) → Prop :=
            fun pb ub => Allowed (Part2.DaoliKernelExport.Prod.mk pb.1 pb.2) (Part2.DaoliKernelExport.Prod.mk ub.1 ub.2)
          have hB := hBec (fun a b c d => deq2_iff_eq.mp (hI a b c d))
            (fun {_ _ _} h => hCancel _ _ _ h) DB1 DB2 AllowedB R hNeu
          refine Part2.DaoliKernelExport.DAnd.conj ?_ (Part2.DaoliKernelExport.DAnd.conj ?_ ?_)
          · intro p hp p' hRel
            cases p with | mk x₁ x₂ => cases p' with | mk x₁' x₂' =>
              cases hRel with | mk u hSt => cases u with | mk u₁ u₂ =>
                cases hSt with | conj hA h12 => cases h12 with | conj h1 h2 =>
                  exact hB.1 (x₁, x₂) hp (x₁', x₂') ⟨(u₁, u₂), hA, h1, h2⟩
          · intro x₁ x₂ hSub
            rcases hB.2.1 x₁ x₂ hSub with ⟨P, hPF, hPx⟩
            refine Part2.DaoliKernelExport.Exists.mk
              (fun q => P (pfst2 q, psnd2 q)) (Part2.DaoliKernelExport.DAnd.conj ?_ hPx)
            intro q hPq
            cases q with | mk q₁ q₂ =>
              have hStep := hPF (q₁, q₂) hPq
              refine Part2.DaoliKernelExport.DAnd.conj hStep.1 (fun q' hRel => ?_)
              cases q' with | mk q₁' q₂' =>
                cases hRel with | mk u hSt => cases u with | mk u₁ u₂ =>
                  cases hSt with | conj hA h12 => cases h12 with | conj h1 h2 =>
                    exact hStep.2 (q₁', q₂') ⟨(u₁, u₂), hA, h1, h2⟩
          · intro x₁ x₂ x₁' x₂' us hSub hTr
            let hTrB := prodTrace2OfKernel
              (P := (Becoming.Kernel.DissipativeOpen.coupledScalePair (fun a b c d => deq2_iff_eq.mp (hI a b c d)) DB1 DB2).toProcess AllowedB)
              (PK := Part2.DaoliKernelExport.DD_toProcess.{u, max v₁ v₂, max w₁ w₂, max z₁ z₂}
                V (Part2.DaoliKernelExport.OrderedScale.mk z0 ad le0 hr ht hza haz ha) _ _ _
                (Part2.DaoliKernelExport.coupledScalePair.{u, v₁, w₁, z₁, v₂, w₂, z₂}
                  V (Part2.DaoliKernelExport.OrderedScale.mk z0 ad le0 hr ht hza haz ha) hI _ _ _ _ _ _
                  (Part2.DaoliKernelExport.DiscreteDissipative.mk st1 ot1 sg1 ir1 or1 ds1)
                  (Part2.DaoliKernelExport.DiscreteDissipative.mk st2 ot2 sg2 ir2 or2 ds2)) Allowed)
              (fun s u t hSt => by
                cases hSt with | conj hA h12 => cases h12 with | conj h1 h2 =>
                  cases s; cases u; exact ⟨hA, h1, h2⟩) hTr
            exact hB.2.2 x₁ x₂ x₁' x₂' _ hSub hTrB⟩

-- (31) DiscreteDissipative.stretch_paired_le
def stretch_paired_le_wen_stmt : Prop :=
  ∀ (V : Type u) (M : Part2.DaoliKernelExport.OrderedScale.{u} V),
    Part2.DaoliKernelExport.Interchange.{u} V M →
    ∀ (X : Type v) (U : Type w) (Y : Type z)
      (D : Part2.DaoliKernelExport.DiscreteDissipative.{u, v, w, z} V M X U Y)
      (x : Part2.DaoliKernelExport.DNat → X) (u : Part2.DaoliKernelExport.DNat → U),
    (∀ t : Part2.DaoliKernelExport.DNat,
      Part2.DaoliKernelExport.DD_step.{u, v, w, z} V M X U Y D (x t) (u t) (x (Part2.DaoliKernelExport.DNat.succ t))) →
    ∀ (n S : Part2.DaoliKernelExport.DNat),
    Part2.DaoliKernelExport.OS_le.{u} V M
      (Part2.DaoliKernelExport.OS_add.{u} V M
        (Part2.DaoliKernelExport.DD_storage.{u, v, w, z} V M X U Y D (x (Part2.DaoliKernelExport.dadd S n)))
        (Part2.DaoliKernelExport.OS_sum.{u, 0} V M Part2.DaoliKernelExport.DNat (Part2.DaoliKernelExport.steps S n)
          (fun t => Part2.DaoliKernelExport.DD_outRate.{u, v, w, z} V M X U Y D (u t)
            (Part2.DaoliKernelExport.DD_out.{u, v, w, z} V M X U Y D (x t) (u t)))))
      (Part2.DaoliKernelExport.OS_add.{u} V M
        (Part2.DaoliKernelExport.DD_storage.{u, v, w, z} V M X U Y D (x S))
        (Part2.DaoliKernelExport.OS_sum.{u, 0} V M Part2.DaoliKernelExport.DNat (Part2.DaoliKernelExport.steps S n)
          (fun t => Part2.DaoliKernelExport.DD_inRate.{u, v, w, z} V M X U Y D (u t)
            (Part2.DaoliKernelExport.DD_out.{u, v, w, z} V M X U Y D (x t) (u t)))))

def stretch_paired_le_becoming_stmt : Prop :=
  ∀ {V : Type u} {M : Becoming.Kernel.DissipativeOpen.OrderedScale V},
    Becoming.Kernel.DissipativeOpen.Interchange M →
    ∀ {X : Type v} {U : Type w} {Y : Type z}
      (D : Becoming.Kernel.DissipativeOpen.DiscreteDissipative V M X U Y)
      (x : Nat → X) (u : Nat → U),
    (∀ t : Nat, D.step (x t) (u t) (x (t + 1))) →
    ∀ (n S : Nat),
      M.le (M.add (D.storage (x (S + n)))
            (Becoming.Kernel.DissipativeOpen.OrderedScale.sum M (Becoming.steps S n)
              (fun t => D.outRate (u t) (D.out (x t) (u t)))))
        (M.add (D.storage (x S))
          (Becoming.Kernel.DissipativeOpen.OrderedScale.sum M (Becoming.steps S n)
            (fun t => D.inRate (u t) (D.out (x t) (u t)))))

theorem stretch_paired_le_wen_witness : stretch_paired_le_wen_stmt.{u, v, w, z} :=
  Part2.DaoliKernelExport.DiscreteDissipative.stretch_paired_le.{u, v, w, z}

theorem stretch_paired_le_becoming_witness : stretch_paired_le_becoming_stmt.{u, v, w, z} :=
  fun {_ _} hI {_ _ _} D x u hRun n S =>
    Becoming.Kernel.DissipativeOpen.DiscreteDissipative.stretch_paired_le hI D x u hRun n S

theorem stretch_paired_le_equiv :
    stretch_paired_le_wen_stmt.{u, v, w, z} ↔ stretch_paired_le_becoming_stmt.{u, v, w, z} :=
  ⟨fun hWen {V} M hI {_ _ _} D x u hRun n S => by
    have hK := hWen _ (os2ToKernel M) (fun a b c d => deq2_iff_eq.mpr (hI a b c d))
      _ _ _ (dd2ToKernel D) (fun d => x (natOfDn2 d)) (fun d => u (natOfDn2 d))
      (fun t => hRun (natOfDn2 t)) (dn2OfNat n) (dn2OfNat S)
    have hAdd : natOfDn2 (Part2.DaoliKernelExport.dadd (dn2OfNat S) (dn2OfNat n)) = S + n := by
      rw [dadd2_eq_add, nat2_roundtrip, nat2_roundtrip]
    have hS : natOfDn2 (dn2OfNat S) = S := nat2_roundtrip S
    change M.le (M.add (D.storage (x (natOfDn2 (Part2.DaoliKernelExport.dadd (dn2OfNat S) (dn2OfNat n)))))
          (Part2.DaoliKernelExport.OS_sum.{u, 0} V (os2ToKernel M) Part2.DaoliKernelExport.DNat
            (Part2.DaoliKernelExport.steps (dn2OfNat S) (dn2OfNat n))
            (fun t => D.outRate (u (natOfDn2 t)) (D.out (x (natOfDn2 t)) (u (natOfDn2 t))))))
        (M.add (D.storage (x (natOfDn2 (dn2OfNat S))))
          (Part2.DaoliKernelExport.OS_sum.{u, 0} V (os2ToKernel M) Part2.DaoliKernelExport.DNat
            (Part2.DaoliKernelExport.steps (dn2OfNat S) (dn2OfNat n))
            (fun t => D.inRate (u (natOfDn2 t)) (D.out (x (natOfDn2 t)) (u (natOfDn2 t)))))) at hK
    rw [hAdd, hS,
        osSum2_steps_toKernel M S n (fun t => D.outRate (u t) (D.out (x t) (u t))),
        osSum2_steps_toKernel M S n (fun t => D.inRate (u t) (D.out (x t) (u t)))] at hK
    exact hK,
   fun hBec V M hI X U Y D x u hRun n S => by
    cases M with
    | mk z0 ad le0 hr ht hza haz ha =>
      cases D with
      | mk st ot sg ir orr ds =>
        let MB := os2OfKernel (Part2.DaoliKernelExport.OrderedScale.mk z0 ad le0 hr ht hza haz ha)
        let DB : Becoming.Kernel.DissipativeOpen.DiscreteDissipative V MB X U Y :=
          ⟨st, ot, sg, ir, orr, ds⟩
        have hB := hBec (fun a b c d => deq2_iff_eq.mp (hI a b c d))
          DB (fun k => x (dn2OfNat k)) (fun k => u (dn2OfNat k))
          (fun t => hRun (dn2OfNat t)) (natOfDn2 n) (natOfDn2 S)
        have hAdd : dn2OfNat (natOfDn2 S + natOfDn2 n) = Part2.DaoliKernelExport.dadd S n := by
          rw [dn2_add_eq, dnat2_roundtrip, dnat2_roundtrip]
        have hS : dn2OfNat (natOfDn2 S) = S := dnat2_roundtrip S
        change le0 (ad (sg (x (dn2OfNat (natOfDn2 S + natOfDn2 n))))
            (Becoming.Kernel.DissipativeOpen.OrderedScale.sum MB (Becoming.steps (natOfDn2 S) (natOfDn2 n))
              (fun k => orr (u (dn2OfNat k)) (ot (x (dn2OfNat k)) (u (dn2OfNat k))))))
          (ad (sg (x (dn2OfNat (natOfDn2 S))))
            (Becoming.Kernel.DissipativeOpen.OrderedScale.sum MB (Becoming.steps (natOfDn2 S) (natOfDn2 n))
              (fun k => ir (u (dn2OfNat k)) (ot (x (dn2OfNat k)) (u (dn2OfNat k)))))) at hB
        rw [hAdd, hS,
            ← osSum2_steps_ofKernel z0 ad le0 hr ht hza haz ha S n (fun t => orr (u t) (ot (x t) (u t))),
            ← osSum2_steps_ofKernel z0 ad le0 hr ht hza haz ha S n (fun t => ir (u t) (ot (x t) (u t)))] at hB
        exact hB⟩

-- (32) nat_stretch_balance
def nat_stretch_balance_wen_stmt : Prop :=
  ∀ (X : Type v) (U : Type w) (Y : Type z)
    (D : Part2.DaoliKernelExport.DiscreteDissipative.{0, v, w, z} Part2.DaoliKernelExport.DNat Part2.DaoliKernelExport.natOrderedScale X U Y)
    (x : Part2.DaoliKernelExport.DNat → X) (u : Part2.DaoliKernelExport.DNat → U),
    (∀ t : Part2.DaoliKernelExport.DNat,
      Part2.DaoliKernelExport.DD_step.{0, v, w, z} Part2.DaoliKernelExport.DNat Part2.DaoliKernelExport.natOrderedScale X U Y D (x t) (u t) (x (Part2.DaoliKernelExport.DNat.succ t))) →
    ∀ (S n : Part2.DaoliKernelExport.DNat),
    Part2.DaoliKernelExport.Le
      (Part2.DaoliKernelExport.dadd
        (Part2.DaoliKernelExport.DD_storage.{0, v, w, z} Part2.DaoliKernelExport.DNat Part2.DaoliKernelExport.natOrderedScale X U Y D (x (Part2.DaoliKernelExport.dadd S n)))
        (Part2.DaoliKernelExport.total.{0} Part2.DaoliKernelExport.DNat (Part2.DaoliKernelExport.steps S n)
          (fun t => Part2.DaoliKernelExport.DD_outRate.{0, v, w, z} Part2.DaoliKernelExport.DNat Part2.DaoliKernelExport.natOrderedScale X U Y D (u t)
            (Part2.DaoliKernelExport.DD_out.{0, v, w, z} Part2.DaoliKernelExport.DNat Part2.DaoliKernelExport.natOrderedScale X U Y D (x t) (u t)))))
      (Part2.DaoliKernelExport.dadd
        (Part2.DaoliKernelExport.DD_storage.{0, v, w, z} Part2.DaoliKernelExport.DNat Part2.DaoliKernelExport.natOrderedScale X U Y D (x S))
        (Part2.DaoliKernelExport.total.{0} Part2.DaoliKernelExport.DNat (Part2.DaoliKernelExport.steps S n)
          (fun t => Part2.DaoliKernelExport.DD_inRate.{0, v, w, z} Part2.DaoliKernelExport.DNat Part2.DaoliKernelExport.natOrderedScale X U Y D (u t)
            (Part2.DaoliKernelExport.DD_out.{0, v, w, z} Part2.DaoliKernelExport.DNat Part2.DaoliKernelExport.natOrderedScale X U Y D (x t) (u t)))))

def nat_stretch_balance_becoming_stmt : Prop :=
  ∀ {X : Type v} {U : Type w} {Y : Type z}
    (D : Becoming.Kernel.DissipativeOpen.DiscreteDissipative Nat Becoming.Kernel.DissipativeOpen.natOrderedScale X U Y)
    (x : Nat → X) (u : Nat → U),
    (∀ t : Nat, D.step (x t) (u t) (x (t + 1))) →
    ∀ (S n : Nat),
      D.storage (x (S + n)) + Becoming.total (Becoming.steps S n) (fun t => D.outRate (u t) (D.out (x t) (u t))) ≤
      D.storage (x S) + Becoming.total (Becoming.steps S n) (fun t => D.inRate (u t) (D.out (x t) (u t)))

theorem nat_stretch_balance_wen_witness : nat_stretch_balance_wen_stmt.{v, w, z} :=
  Part2.DaoliKernelExport.nat_stretch_balance.{v, w, z}

theorem nat_stretch_balance_becoming_witness : nat_stretch_balance_becoming_stmt.{v, w, z} :=
  fun {_ _ _} D x u hRun S n => Becoming.Kernel.DissipativeOpen.nat_stretch_balance D x u hRun S n

theorem nat_stretch_balance_equiv :
    nat_stretch_balance_wen_stmt.{v, w, z} ↔ nat_stretch_balance_becoming_stmt.{v, w, z} :=
  ⟨fun hWen {_ _ _} D x u hRun S n => by
    have hK := hWen _ _ _ (dd2NatToKernel D) (fun d => x (natOfDn2 d)) (fun d => u (natOfDn2 d))
      (fun t => hRun (natOfDn2 t)) (dn2OfNat S) (dn2OfNat n)
    have hAdd : natOfDn2 (Part2.DaoliKernelExport.dadd (dn2OfNat S) (dn2OfNat n)) = S + n := by
      rw [dadd2_eq_add, nat2_roundtrip, nat2_roundtrip]
    have hS : natOfDn2 (dn2OfNat S) = S := nat2_roundtrip S
    have hN := nat_le_of_dle2 hK
    rw [hAdd, hS] at hN
    rw [dadd2_eq_add, dadd2_eq_add, dd2NatTo_storage, dd2NatTo_storage] at hN
    change D.storage (x (S + n)) +
        natOfDn2 (Part2.DaoliKernelExport.total.{0} Part2.DaoliKernelExport.DNat
          (Part2.DaoliKernelExport.steps (dn2OfNat S) (dn2OfNat n))
          (fun d => dn2OfNat (D.outRate (u (natOfDn2 d)) (D.out (x (natOfDn2 d)) (u (natOfDn2 d)))))) ≤
      D.storage (x S) +
        natOfDn2 (Part2.DaoliKernelExport.total.{0} Part2.DaoliKernelExport.DNat
          (Part2.DaoliKernelExport.steps (dn2OfNat S) (dn2OfNat n))
          (fun d => dn2OfNat (D.inRate (u (natOfDn2 d)) (D.out (x (natOfDn2 d)) (u (natOfDn2 d)))))) at hN
    rw [total2_steps_toKernel S n (fun t => D.outRate (u t) (D.out (x t) (u t))),
        total2_steps_toKernel S n (fun t => D.inRate (u t) (D.out (x t) (u t)))] at hN
    exact hN,
   fun hBec X U Y D x u hRun S n => by
    let DB := dd2NatOfKernel D
    have hB := hBec DB (fun k => x (dn2OfNat k)) (fun k => u (dn2OfNat k))
      (fun t => hRun (dn2OfNat t)) (natOfDn2 S) (natOfDn2 n)
    have hAdd : dn2OfNat (natOfDn2 S + natOfDn2 n) = Part2.DaoliKernelExport.dadd S n := by
      rw [dn2_add_eq, dnat2_roundtrip, dnat2_roundtrip]
    have hS : dn2OfNat (natOfDn2 S) = S := dnat2_roundtrip S
    rw [hAdd, hS] at hB
    have hD := dle2_of_nat_le hB
    rw [dn2_add_eq, dn2_add_eq, dd2NatOf_storage, dd2NatOf_storage] at hD
    change Part2.DaoliKernelExport.Le
      (Part2.DaoliKernelExport.dadd
        (Part2.DaoliKernelExport.DD_storage.{0, v, w, z} Part2.DaoliKernelExport.DNat Part2.DaoliKernelExport.natOrderedScale X U Y D (x (Part2.DaoliKernelExport.dadd S n)))
        (dn2OfNat (Becoming.total (Becoming.steps (natOfDn2 S) (natOfDn2 n))
          (fun k => natOfDn2 (Part2.DaoliKernelExport.DD_outRate.{0, v, w, z} Part2.DaoliKernelExport.DNat Part2.DaoliKernelExport.natOrderedScale X U Y D (u (dn2OfNat k))
            (Part2.DaoliKernelExport.DD_out.{0, v, w, z} Part2.DaoliKernelExport.DNat Part2.DaoliKernelExport.natOrderedScale X U Y D (x (dn2OfNat k)) (u (dn2OfNat k))))))))
      (Part2.DaoliKernelExport.dadd
        (Part2.DaoliKernelExport.DD_storage.{0, v, w, z} Part2.DaoliKernelExport.DNat Part2.DaoliKernelExport.natOrderedScale X U Y D (x S))
        (dn2OfNat (Becoming.total (Becoming.steps (natOfDn2 S) (natOfDn2 n))
          (fun k => natOfDn2 (Part2.DaoliKernelExport.DD_inRate.{0, v, w, z} Part2.DaoliKernelExport.DNat Part2.DaoliKernelExport.natOrderedScale X U Y D (u (dn2OfNat k))
            (Part2.DaoliKernelExport.DD_out.{0, v, w, z} Part2.DaoliKernelExport.DNat Part2.DaoliKernelExport.natOrderedScale X U Y D (x (dn2OfNat k)) (u (dn2OfNat k)))))))) at hD
    rw [← total2_steps_ofKernel S n (fun t =>
          Part2.DaoliKernelExport.DD_outRate.{0, v, w, z} Part2.DaoliKernelExport.DNat Part2.DaoliKernelExport.natOrderedScale X U Y D (u t)
            (Part2.DaoliKernelExport.DD_out.{0, v, w, z} Part2.DaoliKernelExport.DNat Part2.DaoliKernelExport.natOrderedScale X U Y D (x t) (u t))),
        ← total2_steps_ofKernel S n (fun t =>
          Part2.DaoliKernelExport.DD_inRate.{0, v, w, z} Part2.DaoliKernelExport.DNat Part2.DaoliKernelExport.natOrderedScale X U Y D (u t)
            (Part2.DaoliKernelExport.DD_out.{0, v, w, z} Part2.DaoliKernelExport.DNat Part2.DaoliKernelExport.natOrderedScale X U Y D (x t) (u t))),
        dnat2_roundtrip, dnat2_roundtrip] at hD
    exact hD⟩

-- ============================================================================
-- 3. Axiom-Freedom Checks (Strict 0-Axiom Verification across all 33 Theorems)
-- ============================================================================

#print axioms natOrderedScale_rightCancellative_equiv
#print axioms natOrderedScale_interchange_equiv
#print axioms le_of_eq_equiv
#print axioms add_assoc_of_interchange_equiv
#print axioms add_left_comm_of_interchange_equiv
#print axioms natEqScale_interchange_equiv
#print axioms orderedScale_times_lfp_equiv
#print axioms sum_le_equiv
#print axioms sum_add_equiv
#print axioms sum_paired_le_equiv
#print axioms sum_eq_total_equiv
#print axioms sum_map_equiv
#print axioms sum_perm_equiv
#print axioms storage_step_le_equiv
#print axioms storage_trace_le_equiv
#print axioms trace_paired_le_equiv
#print axioms neutral_pair_invariant_equiv
#print axioms neutral_pair_postFixed_equiv
#print axioms neutral_pair_gfp_viability_equiv
#print axioms nat_neutral_pair_invariant_equiv
#print axioms pooled_le_equiv
#print axioms neutral_of_links_equiv
#print axioms coupledPair_le_equiv
#print axioms cyclic_pair_dissipative_invariant_equiv
#print axioms weighted_cyclic_pair_dissipative_invariant_equiv
#print axioms add_comm_of_interchange_equiv
#print axioms interchange_of_comm_assoc_equiv
#print axioms interchange_iff_comm_assoc_equiv
#print axioms coupledScalePair_le_equiv
#print axioms cyclic_scale_pair_invariant_equiv
#print axioms cyclic_scale_pair_dissipative_invariant_equiv
#print axioms stretch_paired_le_equiv
#print axioms nat_stretch_balance_equiv

end WenEquivalence.DissipativeOpen
