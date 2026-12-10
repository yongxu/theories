import Becoming.Kernel.Enriched
import Becoming.Kernel.FiniteCounting
import WenCoreExport.P3GluingExport

set_option autoImplicit false

namespace WenCoreEquiv.P3Gluing

open DaoliKernelExport

universe u v

/-!
Pure `Init`-only (axiom-free, hole-free, zero `propext`/`funext`/`simp`) equivalence bridge
between `Becoming.Kernel.Enriched` / `Becoming.Kernel.FiniteCounting` and
`WenCoreExport/P3GluingExport.lean` (`三合阻.wen`, Laws 1–6 + `revisits_within`).
-/

-- ============================================================================
-- 1. Core Data & Structural Bridges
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

theorem pred_eq_pred (n : DNat) : natOfDn (p3_pred n) = Nat.pred (natOfDn n) := by
  cases n <;> rfl

theorem sub_eq_sub (a b : DNat) : natOfDn (p3_sub a b) = natOfDn a - natOfDn b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change natOfDn (p3_pred (p3_sub a b)) = natOfDn a - (natOfDn b + 1)
    rw [pred_eq_pred, ih]
    rfl

theorem dn_sub_eq (a b : Nat) : dnOfNat (a - b) = p3_sub (dnOfNat a) (dnOfNat b) :=
  natOfDn_inj ((nat_roundtrip _).trans ((congr (congrArg (· - ·) (nat_roundtrip a).symm) (nat_roundtrip b).symm).trans (sub_eq_sub _ _).symm))

theorem mul_eq_mul (a b : DNat) : natOfDn (p3_mul a b) = natOfDn a * natOfDn b := by
  induction a with
  | zero => exact (Nat.zero_mul (natOfDn b)).symm
  | succ a ih =>
    change natOfDn (dadd (p3_mul a b) b) = (natOfDn a + 1) * natOfDn b
    rw [dadd_eq_add, ih, Nat.succ_mul]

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

theorem dlt_iff_lt_dn (a b : DNat) : p3_Lt a b ↔ natOfDn a < natOfDn b :=
  dle_iff_le_dn (DNat.succ a) b

theorem dlt_iff_lt (a b : Nat) : p3_Lt (dnOfNat a) (dnOfNat b) ↔ a < b :=
  dle_iff_le (a + 1) b

theorem deq_iff_eq {α : Sort _} (a b : α) : DEq α a b ↔ a = b :=
  ⟨fun h => by cases h; rfl, fun h => by cases h; exact DEq.refl⟩

theorem dfalse_iff_false : DFalse ↔ False :=
  ⟨fun h => (nomatch h), fun h => False.elim h⟩

theorem dnot_iff_not (A : Prop) : (A → DFalse) ↔ ¬ A :=
  ⟨fun h a => DFalse.rec (fun _ => False) (h a), fun h a => False.elim (h a)⟩

theorem dand_iff_and (P Q : Prop) : DAnd P Q ↔ P ∧ Q :=
  ⟨fun h => by cases h with | conj hp hq => exact ⟨hp, hq⟩,
   fun ⟨hp, hq⟩ => DAnd.conj hp hq⟩

theorem dor_iff_or (P Q : Prop) : DOr P Q ↔ P ∨ Q :=
  ⟨fun h => by cases h with | inl hp => exact Or.inl hp | inr hq => exact Or.inr hq,
   fun h => by cases h with | inl hp => exact DOr.inl hp | inr hq => exact DOr.inr hq⟩

theorem dexists_iff_exists {α : Sort _} (P : α → Prop) :
    DaoliKernelExport.Exists α P ↔ _root_.Exists P :=
  ⟨fun h => by cases h with | mk x hx => exact ⟨x, hx⟩,
   fun ⟨x, hx⟩ => DaoliKernelExport.Exists.mk x hx⟩

noncomputable def listToLean {A : Type u} : DaoliKernelExport.List.{u} A → _root_.List A
  | DaoliKernelExport.List.nil => []
  | DaoliKernelExport.List.cons hd tl => hd :: listToLean tl

noncomputable def leanToList {A : Type u} : _root_.List A → DaoliKernelExport.List.{u} A
  | [] => DaoliKernelExport.List.nil
  | hd :: tl => DaoliKernelExport.List.cons hd (leanToList tl)

theorem listToLean_leanToList {A : Type u} :
    ∀ xs : _root_.List A, listToLean (leanToList xs) = xs
  | [] => rfl
  | _ :: tl => congrArg _ (listToLean_leanToList tl)

theorem leanToList_listToLean {A : Type u} :
    ∀ xs : DaoliKernelExport.List.{u} A, leanToList (listToLean xs) = xs
  | DaoliKernelExport.List.nil => rfl
  | DaoliKernelExport.List.cons hd tl => congrArg (DaoliKernelExport.List.cons hd) (leanToList_listToLean tl)

theorem length_leanToList {A : Type u} :
    ∀ xs : _root_.List A, natOfDn (p3_length.{u} A (leanToList xs)) = xs.length
  | [] => rfl
  | _ :: tl => congrArg Nat.succ (length_leanToList tl)

theorem length_listToLean {A : Type u} :
    ∀ xs : DaoliKernelExport.List.{u} A, natOfDn (p3_length.{u} A xs) = (listToLean xs).length
  | DaoliKernelExport.List.nil => rfl
  | DaoliKernelExport.List.cons _ tl => congrArg Nat.succ (length_listToLean tl)

theorem mem_leanToList_iff {A : Type u} (x : A) :
    ∀ xs : _root_.List A, Mem.{u} A x (leanToList xs) ↔ x ∈ xs
  | [] => ⟨fun h => False.elim (DFalse.rec (fun _ => False) (mem_nil_absurd.{u} A x h)), fun h => nomatch h⟩
  | hd :: tl =>
    ⟨fun h => match h with
      | @Mem.head _ _ _ => .head _
      | @Mem.tail _ _ _ _ h' => .tail _ ((mem_leanToList_iff x tl).mp h'),
     fun h => match h with
      | .head _ => @Mem.head A x (leanToList tl)
      | .tail _ h' => @Mem.tail A x hd (leanToList tl) ((mem_leanToList_iff x tl).mpr h')⟩

theorem mem_listToLean_iff {A : Type u} (x : A) :
    ∀ xs : DaoliKernelExport.List.{u} A, Mem.{u} A x xs ↔ x ∈ listToLean xs
  | DaoliKernelExport.List.nil => ⟨fun h => False.elim (DFalse.rec (fun _ => False) (mem_nil_absurd.{u} A x h)), fun h => nomatch h⟩
  | DaoliKernelExport.List.cons hd tl =>
    ⟨fun h => match h with
      | @Mem.head _ _ _ => .head _
      | @Mem.tail _ _ _ _ h' => .tail _ ((mem_listToLean_iff x tl).mp h'),
     fun h => match h with
      | .head _ => @Mem.head A x tl
      | .tail _ h' => @Mem.tail A x hd tl ((mem_listToLean_iff x tl).mpr h')⟩

theorem distinct_leanToList_iff {A : Type u} :
    ∀ xs : _root_.List A, Distinct.{u} A (leanToList xs) ↔ Becoming.Distinct xs
  | [] => ⟨fun _ => trivial, fun _ => DTrue.intro⟩
  | hd :: tl =>
    ⟨fun h =>
       let ⟨hNot, hRest⟩ := (dand_iff_and _ _).mp h
       ⟨fun hM => (dnot_iff_not _).mp hNot ((mem_leanToList_iff hd tl).mpr hM),
        (distinct_leanToList_iff tl).mp hRest⟩,
     fun ⟨hNot, hRest⟩ =>
       (dand_iff_and _ _).mpr
         ⟨(dnot_iff_not _).mpr (fun hM => hNot ((mem_leanToList_iff hd tl).mp hM)),
          (distinct_leanToList_iff tl).mpr hRest⟩⟩

theorem distinct_listToLean_iff {A : Type u} :
    ∀ xs : DaoliKernelExport.List.{u} A, Distinct.{u} A xs ↔ Becoming.Distinct (listToLean xs)
  | DaoliKernelExport.List.nil => ⟨fun _ => trivial, fun _ => DTrue.intro⟩
  | DaoliKernelExport.List.cons hd tl =>
    ⟨fun h =>
       let ⟨hNot, hRest⟩ := (dand_iff_and _ _).mp h
       ⟨fun hM => (dnot_iff_not _).mp hNot ((mem_listToLean_iff hd tl).mpr hM),
        (distinct_listToLean_iff tl).mp hRest⟩,
     fun ⟨hNot, hRest⟩ =>
       (dand_iff_and _ _).mpr
         ⟨(dnot_iff_not _).mpr (fun hM => hNot ((mem_listToLean_iff hd tl).mp hM)),
          (distinct_listToLean_iff tl).mpr hRest⟩⟩

def tpToLean {S : Type u} (P : TotalPreorder.{u} S) :
    Becoming.Kernel.Enriched.TotalPreorder S where
  le := TP_le.{u} S P
  refl := fun s => match P with | TotalPreorder.mk _ hr _ _ => hr s
  trans := fun {a b c} h1 h2 => match P with | TotalPreorder.mk _ _ ht _ => ht a b c h1 h2
  total := fun s t => match P with | TotalPreorder.mk _ _ _ htot => (dor_iff_or _ _).mp (htot s t)

def tpToWen {S : Type u} (P : Becoming.Kernel.Enriched.TotalPreorder S) :
    TotalPreorder.{u} S :=
  TotalPreorder.mk P.le P.refl (fun _ _ _ h1 h2 => P.trans h1 h2)
    (fun s t => (dor_iff_or _ _).mpr (P.total s t))

noncomputable def brcToLean {N : DNat} (C : BoundedRankChain N) :
    Becoming.Kernel.Enriched.BoundedRankChain (natOfDn N) where
  rank := fun k => natOfDn (BRC_rank N C (dnOfNat k))
  mono := fun k => match C with | BoundedRankChain.mk _ hm _ => natLe_of_dnatLe (hm (dnOfNat k))
  bound := fun k => match C with | BoundedRankChain.mk _ _ hb => natLe_of_dnatLe (hb (dnOfNat k))

def brcToWen {N : Nat} (C : Becoming.Kernel.Enriched.BoundedRankChain N) :
    BoundedRankChain (dnOfNat N) :=
  BoundedRankChain.mk (fun k => dnOfNat (C.rank (natOfDn k)))
    (fun k => dnatLe_of_natLe (C.mono (natOfDn k)))
    (fun k => dnatLe_of_natLe (C.bound (natOfDn k)))

theorem reach_iff_dreach {A : Type u} (R : A → A → Prop) (a b : A) :
    DaoliKernelExport.Reach.{u} A R a b ↔ Becoming.Kernel.FiniteCounting.Reach R a b :=
  ⟨fun h => by
    induction h with
    | one _ _ hr => exact Becoming.Kernel.FiniteCounting.Reach.one hr
    | more _ _ _ hr _ ih => exact Becoming.Kernel.FiniteCounting.Reach.more hr ih,
   fun h => by
    induction h with
    | one hr => exact DaoliKernelExport.Reach.one _ _ hr
    | more hr _ ih => exact DaoliKernelExport.Reach.more _ _ _ hr ih⟩

theorem dreach_mono {A : Type u} {R₁ R₂ : A → A → Prop}
    (h : ∀ x y, R₁ x y → R₂ x y) {a b : A} :
    DaoliKernelExport.Reach.{u} A R₁ a b → DaoliKernelExport.Reach.{u} A R₂ a b := by
  intro r
  induction r with
  | one x y hxy => exact DaoliKernelExport.Reach.one x y (h x y hxy)
  | more x y z hxy _ ih => exact DaoliKernelExport.Reach.more x y z (h x y hxy) ih

theorem reach_mono {A : Type u} {R₁ R₂ : A → A → Prop}
    (h : ∀ x y, R₁ x y → R₂ x y) {a b : A} :
    Becoming.Kernel.FiniteCounting.Reach R₁ a b → Becoming.Kernel.FiniteCounting.Reach R₂ a b := by
  intro r
  induction r with
  | one hxy => exact Becoming.Kernel.FiniteCounting.Reach.one (h _ _ hxy)
  | more hxy _ ih => exact Becoming.Kernel.FiniteCounting.Reach.more (h _ _ hxy) ih

theorem pathIn_leanToList_iff {A : Type u} (xs : _root_.List A) (R : A → A → Prop) (a b : A) :
    PathIn.{u} A (leanToList xs) R a b ↔ Becoming.Kernel.FiniteCounting.PathIn xs R a b :=
  ⟨fun h => reach_mono (fun x y hxy =>
      let ⟨ha, hbc⟩ := (dand_iff_and _ _).mp hxy
      let ⟨hb, hR⟩ := (dand_iff_and _ _).mp hbc
      ⟨(mem_leanToList_iff x xs).mp ha, (mem_leanToList_iff y xs).mp hb, hR⟩) ((reach_iff_dreach _ a b).mp h),
   fun h => dreach_mono (fun x y ⟨ha, hb, hR⟩ =>
      (dand_iff_and _ _).mpr ⟨(mem_leanToList_iff x xs).mpr ha,
        (dand_iff_and _ _).mpr ⟨(mem_leanToList_iff y xs).mpr hb, hR⟩⟩) ((reach_iff_dreach _ a b).mpr h)⟩

theorem pathIn_listToLean_iff {A : Type u} (xs : DaoliKernelExport.List.{u} A) (R : A → A → Prop) (a b : A) :
    PathIn.{u} A xs R a b ↔ Becoming.Kernel.FiniteCounting.PathIn (listToLean xs) R a b :=
  ⟨fun h => reach_mono (fun x y hxy =>
      let ⟨ha, hbc⟩ := (dand_iff_and _ _).mp hxy
      let ⟨hb, hR⟩ := (dand_iff_and _ _).mp hbc
      ⟨(mem_listToLean_iff x xs).mp ha, (mem_listToLean_iff y xs).mp hb, hR⟩) ((reach_iff_dreach _ a b).mp h),
   fun h => dreach_mono (fun x y ⟨ha, hb, hR⟩ =>
      (dand_iff_and _ _).mpr ⟨(mem_listToLean_iff x xs).mpr ha,
        (dand_iff_and _ _).mpr ⟨(mem_listToLean_iff y xs).mpr hb, hR⟩⟩) ((reach_iff_dreach _ a b).mpr h)⟩

theorem hasPredecessors_leanToList_iff {A : Type u} (xs : _root_.List A) (R : A → A → Prop) :
    HasPredecessors.{u} A (leanToList xs) R ↔ Becoming.Kernel.FiniteCounting.HasPredecessors xs R :=
  ⟨fun h x hx =>
     let ⟨y, hy⟩ := (dexists_iff_exists _).mp (h x ((mem_leanToList_iff x xs).mpr hx))
     let ⟨hyMem, hyR⟩ := (dand_iff_and _ _).mp hy
     ⟨y, (mem_leanToList_iff y xs).mp hyMem, hyR⟩,
   fun h x hx =>
     let ⟨y, hyMem, hyR⟩ := h x ((mem_leanToList_iff x xs).mp hx)
     DaoliKernelExport.Exists.mk y ((dand_iff_and _ _).mpr ⟨(mem_leanToList_iff y xs).mpr hyMem, hyR⟩)⟩

theorem hasPredecessors_listToLean_iff {A : Type u} (xs : DaoliKernelExport.List.{u} A) (R : A → A → Prop) :
    HasPredecessors.{u} A xs R ↔ Becoming.Kernel.FiniteCounting.HasPredecessors (listToLean xs) R :=
  ⟨fun h x hx =>
     let ⟨y, hy⟩ := (dexists_iff_exists _).mp (h x ((mem_listToLean_iff x xs).mpr hx))
     let ⟨hyMem, hyR⟩ := (dand_iff_and _ _).mp hy
     ⟨y, (mem_listToLean_iff y xs).mp hyMem, hyR⟩,
   fun h x hx =>
     let ⟨y, hyMem, hyR⟩ := h x ((mem_listToLean_iff x xs).mp hx)
     DaoliKernelExport.Exists.mk y ((dand_iff_and _ _).mpr ⟨(mem_listToLean_iff y xs).mpr hyMem, hyR⟩)⟩

theorem natLe_dn_true {a b : Nat} (h : a ≤ b) : p3_natLe (dnOfNat a) (dnOfNat b) = DBool.btrue := by
  induction a generalizing b with
  | zero => rfl
  | succ a ih =>
    cases b with
    | zero => exact False.elim (Nat.not_succ_le_zero a h)
    | succ b => exact ih (Nat.le_of_succ_le_succ h)

theorem natLe_dn_false {a b : Nat} (h : b < a) : p3_natLe (dnOfNat a) (dnOfNat b) = DBool.bfalse := by
  induction b generalizing a with
  | zero =>
    cases a with
    | zero => exact False.elim (Nat.lt_irrefl 0 h)
    | succ a => rfl
  | succ b ih =>
    cases a with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ a => exact ih (Nat.lt_of_succ_lt_succ h)

theorem natOfDn_euclidGcd : ∀ (fuel a b : Nat),
    natOfDn (euclidGcd (dnOfNat fuel) (dnOfNat a) (dnOfNat b)) =
      Becoming.Kernel.FiniteCounting.euclidGcd fuel a b
  | 0, a, _ => nat_roundtrip a
  | _ + 1, 0, b => nat_roundtrip b
  | _ + 1, a + 1, 0 => nat_roundtrip (a + 1)
  | fuel + 1, a + 1, b + 1 => by
    change natOfDn (p3_condA DNat (p3_natLe (dnOfNat (a + 1)) (dnOfNat (b + 1)))
        (euclidGcd (dnOfNat fuel) (dnOfNat (a + 1)) (p3_sub (dnOfNat (b + 1)) (dnOfNat (a + 1))))
        (euclidGcd (dnOfNat fuel) (p3_sub (dnOfNat (a + 1)) (dnOfNat (b + 1))) (dnOfNat (b + 1)))) =
      match Nat.decLe (a + 1) (b + 1) with
      | .isTrue _ => Becoming.Kernel.FiniteCounting.euclidGcd fuel (a + 1) ((b + 1) - (a + 1))
      | .isFalse _ => Becoming.Kernel.FiniteCounting.euclidGcd fuel ((a + 1) - (b + 1)) (b + 1)
    cases hdec : Nat.decLe (a + 1) (b + 1) with
    | isTrue hle =>
      rw [natLe_dn_true hle]
      change natOfDn (euclidGcd (dnOfNat fuel) (dnOfNat (a + 1))
          (p3_sub (dnOfNat (b + 1)) (dnOfNat (a + 1)))) =
        Becoming.Kernel.FiniteCounting.euclidGcd fuel (a + 1) ((b + 1) - (a + 1))
      rw [← dn_sub_eq (b + 1) (a + 1)]
      exact natOfDn_euclidGcd fuel (a + 1) ((b + 1) - (a + 1))
    | isFalse hgt =>
      rw [natLe_dn_false (Nat.lt_of_not_ge hgt)]
      change natOfDn (euclidGcd (dnOfNat fuel)
          (p3_sub (dnOfNat (a + 1)) (dnOfNat (b + 1))) (dnOfNat (b + 1))) =
        Becoming.Kernel.FiniteCounting.euclidGcd fuel ((a + 1) - (b + 1)) (b + 1)
      rw [← dn_sub_eq (a + 1) (b + 1)]
      exact natOfDn_euclidGcd fuel ((a + 1) - (b + 1)) (b + 1)

-- ============================================================================
-- 2. Pillar 3 Mother Law Bridges (1–6 + revisits_within)
-- ============================================================================

-- (1) total_refutes_crossed_relations

def total_refutes_crossed_relations_wen_stmt : Prop :=
  ∀ (C : Type u) (S : Type v) (live : C → S → Prop) (le : S → S → Prop),
    (∀ x y, DOr (le x y) (le y x)) →
    ∀ (c d : C) (a b : S),
      live c a → (live c b → DFalse) → live d b → (live d a → DFalse) →
      (∀ x y, le x y → ∀ ctx, live ctx x → live ctx y) → DFalse

def total_refutes_crossed_relations_becoming_stmt : Prop :=
  ∀ {C : Type u} {S : Type v} (live : C → S → Prop) (le : S → S → Prop),
    (∀ x y, le x y ∨ le y x) →
    ∀ {c d : C} {a b : S},
      live c a → ¬ live c b → live d b → ¬ live d a →
      ¬ (∀ x y, le x y → ∀ ctx, live ctx x → live ctx y)

theorem total_refutes_crossed_relations_wen_witness :
    total_refutes_crossed_relations_wen_stmt.{u, v} :=
  @DaoliKernelExport.total_refutes_crossed_relations.{u, v}

theorem total_refutes_crossed_relations_becoming_witness :
    total_refutes_crossed_relations_becoming_stmt.{u, v} :=
  fun {_ _} live le hTot {_ _ _ _} hCA hCnB hDB hDnA =>
    Becoming.Kernel.Enriched.total_refutes_crossed_relations live le hTot hCA hCnB hDB hDnA

theorem total_refutes_crossed_relations_equiv :
    total_refutes_crossed_relations_wen_stmt.{u, v} ↔
      total_refutes_crossed_relations_becoming_stmt.{u, v} :=
  ⟨fun hWen {_ _} live le hTot {c d a b} hCA hCnB hDB hDnA hSafe =>
    (dfalse_iff_false).mp (hWen _ _ live le (fun x y => (dor_iff_or _ _).mpr (hTot x y))
      c d a b hCA (fun h => (dfalse_iff_false).mpr (hCnB h))
      hDB (fun h => (dfalse_iff_false).mpr (hDnA h)) hSafe),
   fun hBec _ _ live le hTot _ _ _ _ hCA hCnB hDB hDnA hSafe =>
    (dfalse_iff_false).mpr (hBec live le (fun x y => (dor_iff_or _ _).mp (hTot x y))
      hCA (fun h => (dfalse_iff_false).mp (hCnB h))
      hDB (fun h => (dfalse_iff_false).mp (hDnA h)) hSafe)⟩

-- (2) monotone_scalar_collapse

def monotone_scalar_collapse_wen_stmt : Prop :=
  ∀ (α : Type u) (V : Type v) (P : TotalPreorder.{v} V) (Viab : α → α → Prop)
    (a b : α), Viab a b → (Viab a a → DFalse) → (Viab b b → DFalse) →
    ∀ (J : α → V) (Cert : V → V → Prop),
      UpwardClosed.{v} V P Cert →
      DAnd (∀ x y, Viab x y → Cert (J x) (J y)) (∀ x y, Cert (J x) (J y) → Viab x y) → DFalse

def monotone_scalar_collapse_becoming_stmt : Prop :=
  ∀ {α : Type u} {V : Type v} (P : Becoming.Kernel.Enriched.TotalPreorder V) (Viab : α → α → Prop)
    {a b : α}, Viab a b → ¬ Viab a a → ¬ Viab b b →
    ∀ (J : α → V) (Cert : V → V → Prop),
      Becoming.Kernel.Enriched.UpwardClosed P Cert →
      ¬ ((∀ x y, Viab x y → Cert (J x) (J y)) ∧ (∀ x y, Cert (J x) (J y) → Viab x y))

theorem monotone_scalar_collapse_wen_witness : monotone_scalar_collapse_wen_stmt.{u, v} :=
  @DaoliKernelExport.monotone_scalar_collapse.{u, v}

theorem monotone_scalar_collapse_becoming_witness : monotone_scalar_collapse_becoming_stmt.{u, v} :=
  fun {_ _} P Viab {_ _} hComp hA hB J Cert hUp =>
    Becoming.Kernel.Enriched.monotone_scalar_collapse P Viab hComp hA hB J Cert hUp

theorem monotone_scalar_collapse_equiv :
    monotone_scalar_collapse_wen_stmt.{u, v} ↔ monotone_scalar_collapse_becoming_stmt.{u, v} :=
  ⟨fun hWen {_ _} P Viab {a b} hComp hA hB J Cert hUp hEquiv =>
    (dfalse_iff_false).mp (hWen _ _ (tpToWen P) Viab a b hComp
      ((dnot_iff_not _).mpr hA) ((dnot_iff_not _).mpr hB) J Cert hUp
      ((dand_iff_and _ _).mpr hEquiv)),
   fun hBec _ _ P Viab _ _ hComp hA hB J Cert hUp hEquiv =>
    (dfalse_iff_false).mpr (hBec (tpToLean P) Viab hComp
      ((dnot_iff_not _).mp hA) ((dnot_iff_not _).mp hB) J Cert hUp
      ((dand_iff_and _ _).mp hEquiv))⟩

-- (3) BoundedRankChain.stabilizes_within_slack

def BoundedRankChain_stabilizes_within_slack_wen_stmt : Prop :=
  ∀ (N : DNat) (C : BoundedRankChain N),
    DaoliKernelExport.Exists.{1} DNat fun k =>
      DAnd (Le k (p3_sub N (BRC_rank N C DNat.zero)))
           (DEq.{1} DNat (BRC_rank N C k) (BRC_rank N C (DNat.succ k)))

def BoundedRankChain_stabilizes_within_slack_becoming_stmt : Prop :=
  ∀ {N : Nat} (C : Becoming.Kernel.Enriched.BoundedRankChain N),
    ∃ k, k ≤ N - C.rank 0 ∧ C.rank k = C.rank (k + 1)

theorem BoundedRankChain_stabilizes_within_slack_wen_witness :
    BoundedRankChain_stabilizes_within_slack_wen_stmt :=
  DaoliKernelExport.BoundedRankChain.stabilizes_within_slack

theorem BoundedRankChain_stabilizes_within_slack_becoming_witness :
    BoundedRankChain_stabilizes_within_slack_becoming_stmt :=
  fun {_} C => Becoming.Kernel.Enriched.BoundedRankChain.stabilizes_within_slack C

theorem BoundedRankChain_stabilizes_within_slack_equiv :
    BoundedRankChain_stabilizes_within_slack_wen_stmt ↔
      BoundedRankChain_stabilizes_within_slack_becoming_stmt := by
  constructor
  · intro hWen N C
    have ⟨k, hk⟩ := (dexists_iff_exists _).mp (hWen (dnOfNat N) (brcToWen C))
    have ⟨hle, heq⟩ := (dand_iff_and _ _).mp hk
    have hle' : natOfDn k ≤ N - C.rank 0 := by
      have h0 := natLe_of_dnatLe hle
      rw [sub_eq_sub, nat_roundtrip] at h0
      exact Eq.subst (motive := fun z => natOfDn k ≤ N - z) (nat_roundtrip (C.rank 0)) h0
    have heq' : C.rank (natOfDn k) = C.rank (natOfDn k + 1) := by
      have h1 := congrArg natOfDn ((deq_iff_eq _ _).mp heq)
      change natOfDn (dnOfNat (C.rank (natOfDn k))) = natOfDn (dnOfNat (C.rank (natOfDn (DNat.succ k)))) at h1
      rw [nat_roundtrip, nat_roundtrip] at h1
      exact h1
    exact ⟨natOfDn k, hle', heq'⟩
  · intro hBec N C
    have ⟨k, hle, heq⟩ := hBec (brcToLean C)
    have hle' : Le (dnOfNat k) (p3_sub N (BRC_rank N C DNat.zero)) := by
      have h1 := dnatLe_of_natLe hle
      rw [dn_sub_eq, dnat_roundtrip] at h1
      change Le (dnOfNat k) (p3_sub N (dnOfNat (natOfDn (BRC_rank N C DNat.zero)))) at h1
      rw [dnat_roundtrip] at h1
      exact h1
    have heq' : DEq.{1} DNat (BRC_rank N C (dnOfNat k)) (BRC_rank N C (DNat.succ (dnOfNat k))) := by
      apply (deq_iff_eq _ _).mpr
      exact natOfDn_inj heq
    exact DaoliKernelExport.Exists.mk (dnOfNat k) ((dand_iff_and _ _).mpr ⟨hle', heq'⟩)

-- (4) no_injective_into_shorter_list

def no_injective_into_shorter_list_wen_stmt : Prop :=
  ∀ (α : Type u) (β : Type v) (xs : DaoliKernelExport.List.{u} α) (ys : DaoliKernelExport.List.{v} β),
    Distinct.{u} α xs → ∀ f : α → β,
      (∀ x, Mem.{u} α x xs → Mem.{v} β (f x) ys) →
      (∀ x y, Mem.{u} α x xs → Mem.{u} α y xs → DEq.{v + 1} β (f x) (f y) → DEq.{u + 1} α x y) →
      p3_Lt (p3_length.{v} β ys) (p3_length.{u} α xs) → DFalse

def no_injective_into_shorter_list_becoming_stmt : Prop :=
  ∀ {α : Type u} {β : Type v} {xs : _root_.List α} {ys : _root_.List β},
    Becoming.Distinct xs → ∀ f : α → β,
      (∀ x, x ∈ xs → f x ∈ ys) →
      (∀ x y, x ∈ xs → y ∈ xs → f x = f y → x = y) →
      ys.length < xs.length → False

theorem no_injective_into_shorter_list_wen_witness :
    no_injective_into_shorter_list_wen_stmt.{u, v} :=
  @DaoliKernelExport.no_injective_into_shorter_list.{u, v}

theorem no_injective_into_shorter_list_becoming_witness :
    no_injective_into_shorter_list_becoming_stmt.{u, v} :=
  fun {_ _ _ _} hDist f hCover hInj hShort =>
    Becoming.Kernel.FiniteCounting.no_injective_into_shorter_list hDist f hCover hInj hShort

theorem no_injective_into_shorter_list_equiv :
    no_injective_into_shorter_list_wen_stmt.{u, v} ↔
      no_injective_into_shorter_list_becoming_stmt.{u, v} := by
  constructor
  · intro hWen α β xs ys hDist f hCover hInj hShort
    have hS : p3_Lt (p3_length.{v} β (leanToList ys)) (p3_length.{u} α (leanToList xs)) := by
      apply (dlt_iff_lt_dn _ _).mpr
      rw [length_leanToList, length_leanToList]
      exact hShort
    exact (dfalse_iff_false).mp (hWen α β (leanToList xs) (leanToList ys)
      ((distinct_leanToList_iff xs).mpr hDist) f
      (fun x hx => (mem_leanToList_iff (f x) ys).mpr (hCover x ((mem_leanToList_iff x xs).mp hx)))
      (fun x y hx hy hEq => (deq_iff_eq x y).mpr
        (hInj x y ((mem_leanToList_iff x xs).mp hx) ((mem_leanToList_iff y xs).mp hy) ((deq_iff_eq _ _).mp hEq)))
      hS)
  · intro hBec α β xs ys hDist f hCover hInj hShort
    have hS : (listToLean ys).length < (listToLean xs).length := by
      rw [← length_listToLean ys, ← length_listToLean xs]
      exact (dlt_iff_lt_dn _ _).mp hShort
    exact (dfalse_iff_false).mpr (hBec ((distinct_listToLean_iff xs).mp hDist) f
      (fun x hx => (mem_listToLean_iff (f x) ys).mp (hCover x ((mem_listToLean_iff x xs).mpr hx)))
      (fun x y hx hy hEq => (deq_iff_eq _ _).mp
        (hInj x y ((mem_listToLean_iff x xs).mpr hx) ((mem_listToLean_iff y xs).mpr hy) ((deq_iff_eq _ _).mpr hEq)))
      hS)

-- (5) hasPredecessors_iff_reached_from_cycle

def hasPredecessors_iff_reached_from_cycle_wen_stmt : Prop :=
  ∀ (α : Type u) (xs : DaoliKernelExport.List.{u} α) (R : α → α → Prop),
    DAnd (HasPredecessors.{u} α xs R →
           ∀ x, Mem.{u} α x xs → DaoliKernelExport.Exists.{u + 1} α fun c =>
             DAnd (PathIn.{u} α xs R c c) (PathIn.{u} α xs R c x))
         ((∀ x, Mem.{u} α x xs → DaoliKernelExport.Exists.{u + 1} α fun c =>
             DAnd (PathIn.{u} α xs R c c) (PathIn.{u} α xs R c x)) →
           HasPredecessors.{u} α xs R)

def hasPredecessors_iff_reached_from_cycle_becoming_stmt : Prop :=
  ∀ {α : Type u} {xs : _root_.List α} {R : α → α → Prop},
    Becoming.Kernel.FiniteCounting.HasPredecessors xs R ↔
      ∀ x, x ∈ xs → ∃ c, Becoming.Kernel.FiniteCounting.PathIn xs R c c ∧
        Becoming.Kernel.FiniteCounting.PathIn xs R c x

theorem hasPredecessors_iff_reached_from_cycle_wen_witness :
    hasPredecessors_iff_reached_from_cycle_wen_stmt.{u} :=
  @DaoliKernelExport.hasPredecessors_iff_reached_from_cycle.{u}

theorem hasPredecessors_iff_reached_from_cycle_becoming_witness :
    hasPredecessors_iff_reached_from_cycle_becoming_stmt.{u} :=
  fun {_ _ _} => Becoming.Kernel.FiniteCounting.hasPredecessors_iff_reached_from_cycle

theorem hasPredecessors_iff_reached_from_cycle_equiv :
    hasPredecessors_iff_reached_from_cycle_wen_stmt.{u} ↔
      hasPredecessors_iff_reached_from_cycle_becoming_stmt.{u} := by
  constructor
  · intro hWen α xs R
    have hRaw := (dand_iff_and _ _).mp (hWen α (leanToList xs) R)
    constructor
    · intro hP x hx
      have ⟨c, hc⟩ := (dexists_iff_exists _).mp
        (hRaw.1 ((hasPredecessors_leanToList_iff xs R).mpr hP) x ((mem_leanToList_iff x xs).mpr hx))
      have ⟨hc1, hc2⟩ := (dand_iff_and _ _).mp hc
      exact ⟨c, (pathIn_leanToList_iff xs R c c).mp hc1, (pathIn_leanToList_iff xs R c x).mp hc2⟩
    · intro hC
      refine (hasPredecessors_leanToList_iff xs R).mp (hRaw.2 fun x hx => ?_)
      have ⟨c, hc1, hc2⟩ := hC x ((mem_leanToList_iff x xs).mp hx)
      exact DaoliKernelExport.Exists.mk c
        ((dand_iff_and _ _).mpr ⟨(pathIn_leanToList_iff xs R c c).mpr hc1,
                                  (pathIn_leanToList_iff xs R c x).mpr hc2⟩)
  · intro hBec α xs R
    have hRaw := @hBec α (listToLean xs) R
    refine (dand_iff_and _ _).mpr ⟨fun hP x hx => ?_, fun hC => ?_⟩
    · have ⟨c, hc1, hc2⟩ := hRaw.mp ((hasPredecessors_listToLean_iff xs R).mp hP) x ((mem_listToLean_iff x xs).mp hx)
      exact DaoliKernelExport.Exists.mk c
        ((dand_iff_and _ _).mpr ⟨(pathIn_listToLean_iff xs R c c).mpr hc1,
                                  (pathIn_listToLean_iff xs R c x).mpr hc2⟩)
    · refine (hasPredecessors_listToLean_iff xs R).mpr (hRaw.mpr fun x hx => ?_)
      have ⟨c, hc⟩ := (dexists_iff_exists _).mp (hC x ((mem_listToLean_iff x xs).mpr hx))
      have ⟨hc1, hc2⟩ := (dand_iff_and _ _).mp hc
      exact ⟨c, (pathIn_listToLean_iff xs R c c).mp hc1, (pathIn_listToLean_iff xs R c x).mp hc2⟩

-- (6) bezout_euclidGcd

def bezout_euclidGcd_wen_stmt : Prop :=
  ∀ (fuel a b : DNat), Le (dadd a b) fuel → BezoutGcdRel fuel a b

def bezout_euclidGcd_becoming_stmt : Prop :=
  ∀ (fuel a b : Nat), a + b ≤ fuel →
    ∃ x y : Nat, x * a = y * b + Becoming.Kernel.FiniteCounting.euclidGcd fuel a b ∨
      y * b = x * a + Becoming.Kernel.FiniteCounting.euclidGcd fuel a b

theorem bezout_euclidGcd_wen_witness : bezout_euclidGcd_wen_stmt :=
  DaoliKernelExport.bezout_euclidGcd

theorem bezout_euclidGcd_becoming_witness : bezout_euclidGcd_becoming_stmt :=
  Becoming.Kernel.FiniteCounting.bezout_euclidGcd

theorem bezout_euclidGcd_equiv :
    bezout_euclidGcd_wen_stmt ↔ bezout_euclidGcd_becoming_stmt := by
  constructor
  · intro hWen fuel a b hle
    have hle' : Le (dadd (dnOfNat a) (dnOfNat b)) (dnOfNat fuel) := by
      apply (dle_iff_le_dn _ _).mpr
      rw [dadd_eq_add, nat_roundtrip, nat_roundtrip, nat_roundtrip]
      exact hle
    have ⟨x, hx⟩ := (dexists_iff_exists _).mp (hWen (dnOfNat fuel) (dnOfNat a) (dnOfNat b) hle')
    have ⟨y, hy⟩ := (dexists_iff_exists _).mp hx
    refine ⟨natOfDn x, natOfDn y, ?_⟩
    cases (dor_iff_or _ _).mp hy with
    | inl hEq =>
      left
      have h1 := congrArg natOfDn ((deq_iff_eq _ _).mp hEq)
      rw [mul_eq_mul, dadd_eq_add, mul_eq_mul, nat_roundtrip, nat_roundtrip, natOfDn_euclidGcd] at h1
      exact h1
    | inr hEq =>
      right
      have h1 := congrArg natOfDn ((deq_iff_eq _ _).mp hEq)
      rw [mul_eq_mul, dadd_eq_add, mul_eq_mul, nat_roundtrip, nat_roundtrip, natOfDn_euclidGcd] at h1
      exact h1
  · intro hBec fuel a b hle
    have hle' : natOfDn a + natOfDn b ≤ natOfDn fuel := by
      rw [← dadd_eq_add]
      exact natLe_of_dnatLe hle
    have ⟨x, y, hOr⟩ := hBec (natOfDn fuel) (natOfDn a) (natOfDn b) hle'
    refine DaoliKernelExport.Exists.mk (dnOfNat x) (DaoliKernelExport.Exists.mk (dnOfNat y) ?_)
    apply (dor_iff_or _ _).mpr
    cases hOr with
    | inl hEq =>
      left
      apply (deq_iff_eq _ _).mpr
      apply natOfDn_inj
      rw [mul_eq_mul, dadd_eq_add, mul_eq_mul, nat_roundtrip, nat_roundtrip]
      have hg : natOfDn (euclidGcd fuel a b) =
          Becoming.Kernel.FiniteCounting.euclidGcd (natOfDn fuel) (natOfDn a) (natOfDn b) := by
        have hg0 := natOfDn_euclidGcd (natOfDn fuel) (natOfDn a) (natOfDn b)
        rw [dnat_roundtrip, dnat_roundtrip, dnat_roundtrip] at hg0
        exact hg0
      rw [hg]
      exact hEq
    | inr hEq =>
      right
      apply (deq_iff_eq _ _).mpr
      apply natOfDn_inj
      rw [mul_eq_mul, dadd_eq_add, mul_eq_mul, nat_roundtrip, nat_roundtrip]
      have hg : natOfDn (euclidGcd fuel a b) =
          Becoming.Kernel.FiniteCounting.euclidGcd (natOfDn fuel) (natOfDn a) (natOfDn b) := by
        have hg0 := natOfDn_euclidGcd (natOfDn fuel) (natOfDn a) (natOfDn b)
        rw [dnat_roundtrip, dnat_roundtrip, dnat_roundtrip] at hg0
        exact hg0
      rw [hg]
      exact hEq

#print axioms total_refutes_crossed_relations_wen_witness
#print axioms total_refutes_crossed_relations_becoming_witness
#print axioms total_refutes_crossed_relations_equiv
#print axioms monotone_scalar_collapse_wen_witness
#print axioms monotone_scalar_collapse_becoming_witness
#print axioms monotone_scalar_collapse_equiv
#print axioms BoundedRankChain_stabilizes_within_slack_wen_witness
#print axioms BoundedRankChain_stabilizes_within_slack_becoming_witness
#print axioms BoundedRankChain_stabilizes_within_slack_equiv
#print axioms no_injective_into_shorter_list_wen_witness
#print axioms no_injective_into_shorter_list_becoming_witness
#print axioms no_injective_into_shorter_list_equiv
#print axioms hasPredecessors_iff_reached_from_cycle_wen_witness
#print axioms hasPredecessors_iff_reached_from_cycle_becoming_witness
#print axioms hasPredecessors_iff_reached_from_cycle_equiv
#print axioms bezout_euclidGcd_wen_witness
#print axioms bezout_euclidGcd_becoming_witness
#print axioms bezout_euclidGcd_equiv

end WenCoreEquiv.P3Gluing
