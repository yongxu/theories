import Becoming.Kernel.FiniteCounting
import WenCoreExport.P3GluingCrtExport

set_option autoImplicit false

namespace WenCoreEquiv.P3GluingCrt

open DaoliKernelExport

/-!
Pure `Init`-only (axiom-free, hole-free, zero `propext`/`funext`/`simp`) equivalence bridge
between `Becoming.Kernel.FiniteCounting` and `WenCoreExport/P3GluingCrtExport.lean`
(`三合阻下.wen`, `nat_pigeonhole_bounded` & Law 7 `coprime_phase_hit`).
-/

-- ============================================================================
-- 1. Core Nat / Logic / DivMod Bridges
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

theorem natEq_dn_true {a : Nat} : p3_natEq (dnOfNat a) (dnOfNat a) = DBool.btrue := by
  induction a with
  | zero => rfl
  | succ _ ih => exact ih

theorem natEq_dn_false {a b : Nat} (h : a ≠ b) : p3_natEq (dnOfNat a) (dnOfNat b) = DBool.bfalse := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => exact False.elim (h rfl)
    | succ _ => rfl
  | succ a ih =>
    cases b with
    | zero => rfl
    | succ b => exact ih (fun hEq => h (congrArg Nat.succ hEq))

theorem divMod_spec (m : Nat) (hm : 0 < m) : ∀ a : Nat,
    let q := natOfDn (DaoliKernelExport.Prod.fst _ _ (ddivMod (dnOfNat a) (dnOfNat m)))
    let r := natOfDn (DaoliKernelExport.Prod.snd _ _ (ddivMod (dnOfNat a) (dnOfNat m)))
    a = q * m + r ∧ r < m
  | 0 => ⟨(Nat.zero_mul m).symm, hm⟩
  | a + 1 => by
    have ih := divMod_spec m hm a
    let q := natOfDn (DaoliKernelExport.Prod.fst _ _ (ddivMod (dnOfNat a) (dnOfNat m)))
    let r := natOfDn (DaoliKernelExport.Prod.snd _ _ (ddivMod (dnOfNat a) (dnOfNat m)))
    change
      let p := dmStep (dnOfNat m) (ddivMod (dnOfNat a) (dnOfNat m));
      a + 1 = natOfDn (DaoliKernelExport.Prod.fst _ _ p) * m + natOfDn (DaoliKernelExport.Prod.snd _ _ p) ∧ natOfDn (DaoliKernelExport.Prod.snd _ _ p) < m
    match Nat.eq_or_lt_of_le (show r + 1 ≤ m from ih.2) with
    | .inl hEq =>
      have hBool : p3_natEq (DNat.succ (DaoliKernelExport.Prod.snd _ _ (ddivMod (dnOfNat a) (dnOfNat m)))) (dnOfNat m) = DBool.btrue := by
        have hs : DNat.succ (DaoliKernelExport.Prod.snd _ _ (ddivMod (dnOfNat a) (dnOfNat m))) = dnOfNat (r + 1) :=
          congrArg DNat.succ (dnat_roundtrip _).symm
        rw [hs, hEq]
        exact natEq_dn_true
      change
        let p := p3_condA _ (p3_natEq (DNat.succ (DaoliKernelExport.Prod.snd _ _ (ddivMod (dnOfNat a) (dnOfNat m)))) (dnOfNat m))
          (DaoliKernelExport.Prod.mk (DNat.succ (DaoliKernelExport.Prod.fst _ _ (ddivMod (dnOfNat a) (dnOfNat m)))) DNat.zero)
          (DaoliKernelExport.Prod.mk (DaoliKernelExport.Prod.fst _ _ (ddivMod (dnOfNat a) (dnOfNat m))) (DNat.succ (DaoliKernelExport.Prod.snd _ _ (ddivMod (dnOfNat a) (dnOfNat m)))));
        a + 1 = natOfDn (DaoliKernelExport.Prod.fst _ _ p) * m + natOfDn (DaoliKernelExport.Prod.snd _ _ p) ∧ natOfDn (DaoliKernelExport.Prod.snd _ _ p) < m
      rw [hBool]
      change a + 1 = (q + 1) * m + 0 ∧ 0 < m
      refine ⟨?_, hm⟩
      rw [ih.1, Nat.succ_mul, Nat.add_assoc, hEq]
      exact (Nat.add_zero _).symm
    | .inr hLt =>
      have hNe : r + 1 ≠ m := Nat.ne_of_lt hLt
      have hBool : p3_natEq (DNat.succ (DaoliKernelExport.Prod.snd _ _ (ddivMod (dnOfNat a) (dnOfNat m)))) (dnOfNat m) = DBool.bfalse := by
        have hs : DNat.succ (DaoliKernelExport.Prod.snd _ _ (ddivMod (dnOfNat a) (dnOfNat m))) = dnOfNat (r + 1) :=
          congrArg DNat.succ (dnat_roundtrip _).symm
        rw [hs]
        exact natEq_dn_false hNe
      change
        let p := p3_condA _ (p3_natEq (DNat.succ (DaoliKernelExport.Prod.snd _ _ (ddivMod (dnOfNat a) (dnOfNat m)))) (dnOfNat m))
          (DaoliKernelExport.Prod.mk (DNat.succ (DaoliKernelExport.Prod.fst _ _ (ddivMod (dnOfNat a) (dnOfNat m)))) DNat.zero)
          (DaoliKernelExport.Prod.mk (DaoliKernelExport.Prod.fst _ _ (ddivMod (dnOfNat a) (dnOfNat m))) (DNat.succ (DaoliKernelExport.Prod.snd _ _ (ddivMod (dnOfNat a) (dnOfNat m)))));
        a + 1 = natOfDn (DaoliKernelExport.Prod.fst _ _ p) * m + natOfDn (DaoliKernelExport.Prod.snd _ _ p) ∧ natOfDn (DaoliKernelExport.Prod.snd _ _ p) < m
      rw [hBool]
      change a + 1 = q * m + (r + 1) ∧ r + 1 < m
      exact ⟨congrArg (· + 1) ih.1, hLt⟩

theorem nat_div_mod_unique {m q₁ r₁ q₂ r₂ : Nat}
    (hr₁ : r₁ < m) (hr₂ : r₂ < m)
    (hEq : q₁ * m + r₁ = q₂ * m + r₂) : r₁ = r₂ := by
  have aux : ∀ a b c d : Nat, a < c → b < m → d < m → a * m + b = c * m + d → False := by
    intro a b c d hlt hb hd h
    have h1 : (a + 1) * m ≤ c * m := Nat.mul_le_mul_right m hlt
    have h2 : a * m + b < (a + 1) * m := by
      rw [Nat.succ_mul]
      exact Nat.add_lt_add_left hb (a * m)
    have h3 : a * m + b < c * m + d :=
      Nat.lt_of_lt_of_le h2 (Nat.le_trans h1 (Nat.le_add_right (c * m) d))
    exact Nat.lt_irrefl _ (h ▸ h3)
  match Nat.lt_or_ge q₁ q₂ with
  | .inl hlt => exact False.elim (aux q₁ r₁ q₂ r₂ hlt hr₁ hr₂ hEq)
  | .inr hge =>
    match Nat.eq_or_lt_of_le hge with
    | .inl hQ =>
      have hEq2 : q₂ * m + r₁ = q₂ * m + r₂ := (congrArg (· * m + r₁) hQ).trans hEq
      exact Becoming.Naturals.add_left_cancel hEq2
    | .inr hgt => exact False.elim (aux q₂ r₂ q₁ r₁ hgt hr₂ hr₁ hEq.symm)

theorem natOfDn_dmod (a m : Nat) (hm : 0 < m) :
    natOfDn (dmod (dnOfNat a) (dnOfNat m)) = a % m := by
  have ⟨h1, hr1⟩ := divMod_spec m hm a
  have ⟨h2, hr2⟩ := Becoming.CoreHelpers.div_mod_decomp hm a
  exact nat_div_mod_unique hr1 hr2 (h1.symm.trans h2)

theorem natOfDn_dmod_dn (a m : DNat) (hm : 0 < natOfDn m) :
    natOfDn (dmod a m) = natOfDn a % natOfDn m := by
  have h := natOfDn_dmod (natOfDn a) (natOfDn m) hm
  rw [dnat_roundtrip, dnat_roundtrip] at h
  exact h

theorem bezoutCoprime_dn_iff (p q : Nat) :
    BezoutCoprime (dnOfNat p) (dnOfNat q) ↔ Becoming.Kernel.FiniteCounting.BezoutCoprime p q := by
  constructor
  · intro h
    have ⟨x, hx⟩ := (dexists_iff_exists _).mp h
    have ⟨y, hy⟩ := (dexists_iff_exists _).mp hx
    refine ⟨natOfDn x, natOfDn y, ?_⟩
    cases (dor_iff_or _ _).mp hy with
    | inl hEq =>
      left
      have h1 := congrArg natOfDn ((deq_iff_eq _ _).mp hEq)
      rw [mul_eq_mul, dadd_eq_add, mul_eq_mul, nat_roundtrip, nat_roundtrip] at h1
      exact h1
    | inr hEq =>
      right
      have h1 := congrArg natOfDn ((deq_iff_eq _ _).mp hEq)
      rw [mul_eq_mul, dadd_eq_add, mul_eq_mul, nat_roundtrip, nat_roundtrip] at h1
      exact h1
  · intro ⟨x, y, hOr⟩
    refine DaoliKernelExport.Exists.mk (dnOfNat x) (DaoliKernelExport.Exists.mk (dnOfNat y) ?_)
    apply (dor_iff_or _ _).mpr
    cases hOr with
    | inl hEq =>
      left
      apply (deq_iff_eq _ _).mpr
      apply natOfDn_inj
      rw [mul_eq_mul, dadd_eq_add, mul_eq_mul, nat_roundtrip, nat_roundtrip, nat_roundtrip, nat_roundtrip]
      exact hEq
    | inr hEq =>
      right
      apply (deq_iff_eq _ _).mpr
      apply natOfDn_inj
      rw [mul_eq_mul, dadd_eq_add, mul_eq_mul, nat_roundtrip, nat_roundtrip, nat_roundtrip, nat_roundtrip]
      exact hEq

theorem bezoutCoprime_iff_dn (p q : DNat) :
    BezoutCoprime p q ↔ Becoming.Kernel.FiniteCounting.BezoutCoprime (natOfDn p) (natOfDn q) := by
  have h := bezoutCoprime_dn_iff (natOfDn p) (natOfDn q)
  rw [dnat_roundtrip, dnat_roundtrip] at h
  exact h

-- ============================================================================
-- 2. Pillar 3 Lower Theorems (`nat_pigeonhole_bounded` & Law 7 `coprime_phase_hit`)
-- ============================================================================

-- (1) nat_pigeonhole_bounded

def nat_pigeonhole_bounded_wen_stmt : Prop :=
  ∀ (M : DNat) (J : DNat → DNat),
    (∀ i, Le i M → p3_Lt (J i) M) → RevisitsNat J M

def nat_pigeonhole_bounded_becoming_stmt : Prop :=
  ∀ (M : Nat) (J : Nat → Nat),
    (∀ i, i ≤ M → J i < M) → ∃ i j, i < j ∧ j ≤ M ∧ J i = J j

theorem nat_pigeonhole_bounded_wen_witness : nat_pigeonhole_bounded_wen_stmt :=
  DaoliKernelExport.nat_pigeonhole_bounded

theorem nat_pigeonhole_bounded_becoming_witness : nat_pigeonhole_bounded_becoming_stmt :=
  Becoming.Kernel.FiniteCounting.nat_pigeonhole_bounded

theorem nat_pigeonhole_bounded_equiv :
    nat_pigeonhole_bounded_wen_stmt ↔ nat_pigeonhole_bounded_becoming_stmt := by
  constructor
  · intro hWen M J hBound
    have hB' : ∀ i, Le i (dnOfNat M) → p3_Lt (dnOfNat (J (natOfDn i))) (dnOfNat M) :=
      fun i hLe => (dlt_iff_lt _ _).mpr (hBound (natOfDn i) (by
        have h0 := natLe_of_dnatLe hLe
        rw [nat_roundtrip] at h0
        exact h0))
    have ⟨i, hi⟩ := (dexists_iff_exists _).mp (hWen (dnOfNat M) (fun i => dnOfNat (J (natOfDn i))) hB')
    have ⟨j, hj⟩ := (dexists_iff_exists _).mp hi
    have ⟨hLt, hj'⟩ := (dand_iff_and _ _).mp hj
    have ⟨hLe, hEq⟩ := (dand_iff_and _ _).mp hj'
    refine ⟨natOfDn i, natOfDn j, (dlt_iff_lt_dn i j).mp hLt, ?_, ?_⟩
    · have h0 := natLe_of_dnatLe hLe
      rw [nat_roundtrip] at h0
      exact h0
    · have h0 := congrArg natOfDn ((deq_iff_eq _ _).mp hEq)
      rw [nat_roundtrip, nat_roundtrip] at h0
      exact h0
  · intro hBec M J hBound
    have hB' : ∀ i, i ≤ natOfDn M → natOfDn (J (dnOfNat i)) < natOfDn M :=
      fun i hLe => (dlt_iff_lt_dn _ _).mp (hBound (dnOfNat i) (by
        have h0 := dnatLe_of_natLe hLe
        rw [dnat_roundtrip] at h0
        exact h0))
    have ⟨i, j, hLt, hLe, hEq⟩ := hBec (natOfDn M) (fun i => natOfDn (J (dnOfNat i))) hB'
    refine DaoliKernelExport.Exists.mk (dnOfNat i) (DaoliKernelExport.Exists.mk (dnOfNat j) ?_)
    refine (dand_iff_and _ _).mpr ⟨(dlt_iff_lt i j).mpr hLt, (dand_iff_and _ _).mpr ⟨?_, ?_⟩⟩
    · have h0 := dnatLe_of_natLe hLe
      rw [dnat_roundtrip] at h0
      exact h0
    · exact (deq_iff_eq _ _).mpr (natOfDn_inj hEq)

-- (2) coprime_phase_hit

def coprime_phase_hit_wen_stmt : Prop :=
  ∀ (p q : DNat), BezoutCoprime p q → ∀ (r₁ r₂ : DNat),
    p3_Lt r₁ p → p3_Lt r₂ q →
    DAnd (DaoliKernelExport.Exists.{1} DNat fun t =>
            DAnd (p3_Lt t (p3_mul p q))
                 (DAnd (DEq.{1} DNat (dmod t p) r₁) (DEq.{1} DNat (dmod t q) r₂)))
         (∀ t₁ t₂, p3_Lt t₁ (p3_mul p q) → p3_Lt t₂ (p3_mul p q) →
            DEq.{1} DNat (dmod t₁ p) (dmod t₂ p) →
            DEq.{1} DNat (dmod t₁ q) (dmod t₂ q) →
            DEq.{1} DNat t₁ t₂)

def coprime_phase_hit_becoming_stmt : Prop :=
  ∀ {p q : Nat}, Becoming.Kernel.FiniteCounting.BezoutCoprime p q →
    ∀ {r₁ r₂ : Nat}, r₁ < p → r₂ < q →
      (∃ t, t < p * q ∧ t % p = r₁ ∧ t % q = r₂) ∧
      (∀ t₁ t₂, t₁ < p * q → t₂ < p * q → t₁ % p = t₂ % p → t₁ % q = t₂ % q → t₁ = t₂)

theorem coprime_phase_hit_wen_witness : coprime_phase_hit_wen_stmt :=
  DaoliKernelExport.coprime_phase_hit

theorem coprime_phase_hit_becoming_witness : coprime_phase_hit_becoming_stmt :=
  fun {_ _} hCop {_ _} hr₁ hr₂ => Becoming.Kernel.FiniteCounting.coprime_phase_hit hCop hr₁ hr₂

theorem coprime_phase_hit_equiv :
    coprime_phase_hit_wen_stmt ↔ coprime_phase_hit_becoming_stmt := by
  constructor
  · intro hWen p q hCop r₁ r₂ hr₁ hr₂
    have hp : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le r₁) hr₁
    have hq : 0 < q := Nat.lt_of_le_of_lt (Nat.zero_le r₂) hr₂
    have hRaw := (dand_iff_and _ _).mp
      (hWen (dnOfNat p) (dnOfNat q) ((bezoutCoprime_dn_iff p q).mpr hCop)
        (dnOfNat r₁) (dnOfNat r₂) ((dlt_iff_lt r₁ p).mpr hr₁) ((dlt_iff_lt r₂ q).mpr hr₂))
    constructor
    · have ⟨t, ht⟩ := (dexists_iff_exists _).mp hRaw.1
      have ⟨htLt, htMod⟩ := (dand_iff_and _ _).mp ht
      have ⟨hm1, hm2⟩ := (dand_iff_and _ _).mp htMod
      have htLt' : natOfDn t < p * q := by
        have h0 := (dlt_iff_lt_dn _ _).mp htLt
        rw [mul_eq_mul, nat_roundtrip, nat_roundtrip] at h0
        exact h0
      have hm1' : natOfDn t % p = r₁ := by
        have h0 := congrArg natOfDn ((deq_iff_eq _ _).mp hm1)
        rw [natOfDn_dmod_dn t (dnOfNat p) (by rw [nat_roundtrip]; exact hp), nat_roundtrip, nat_roundtrip] at h0
        exact h0
      have hm2' : natOfDn t % q = r₂ := by
        have h0 := congrArg natOfDn ((deq_iff_eq _ _).mp hm2)
        rw [natOfDn_dmod_dn t (dnOfNat q) (by rw [nat_roundtrip]; exact hq), nat_roundtrip, nat_roundtrip] at h0
        exact h0
      exact ⟨natOfDn t, htLt', hm1', hm2'⟩
    · intro t₁ t₂ ht₁ ht₂ hmp hmq
      have h1 : p3_Lt (dnOfNat t₁) (p3_mul (dnOfNat p) (dnOfNat q)) := by
        apply (dlt_iff_lt_dn _ _).mpr
        rw [mul_eq_mul, nat_roundtrip, nat_roundtrip, nat_roundtrip]
        exact ht₁
      have h2 : p3_Lt (dnOfNat t₂) (p3_mul (dnOfNat p) (dnOfNat q)) := by
        apply (dlt_iff_lt_dn _ _).mpr
        rw [mul_eq_mul, nat_roundtrip, nat_roundtrip, nat_roundtrip]
        exact ht₂
      have hm1 : DEq.{1} DNat (dmod (dnOfNat t₁) (dnOfNat p)) (dmod (dnOfNat t₂) (dnOfNat p)) := by
        apply (deq_iff_eq _ _).mpr
        apply natOfDn_inj
        rw [natOfDn_dmod _ _ hp, natOfDn_dmod _ _ hp]
        exact hmp
      have hm2 : DEq.{1} DNat (dmod (dnOfNat t₁) (dnOfNat q)) (dmod (dnOfNat t₂) (dnOfNat q)) := by
        apply (deq_iff_eq _ _).mpr
        apply natOfDn_inj
        rw [natOfDn_dmod _ _ hq, natOfDn_dmod _ _ hq]
        exact hmq
      have hEq := congrArg natOfDn ((deq_iff_eq _ _).mp (hRaw.2 (dnOfNat t₁) (dnOfNat t₂) h1 h2 hm1 hm2))
      rw [nat_roundtrip, nat_roundtrip] at hEq
      exact hEq
  · intro hBec p q hCop r₁ r₂ hr₁ hr₂
    have hp : 0 < natOfDn p := Nat.lt_of_le_of_lt (Nat.zero_le (natOfDn r₁)) ((dlt_iff_lt_dn r₁ p).mp hr₁)
    have hq : 0 < natOfDn q := Nat.lt_of_le_of_lt (Nat.zero_le (natOfDn r₂)) ((dlt_iff_lt_dn r₂ q).mp hr₂)
    have hRaw := hBec ((bezoutCoprime_iff_dn p q).mp hCop)
      ((dlt_iff_lt_dn r₁ p).mp hr₁) ((dlt_iff_lt_dn r₂ q).mp hr₂)
    refine (dand_iff_and _ _).mpr ⟨?_, ?_⟩
    · have ⟨t, htLt, hm1, hm2⟩ := hRaw.1
      refine DaoliKernelExport.Exists.mk (dnOfNat t) ?_
      have htLt' : p3_Lt (dnOfNat t) (p3_mul p q) := by
        apply (dlt_iff_lt_dn _ _).mpr
        rw [mul_eq_mul, nat_roundtrip]
        exact htLt
      have hm1' : DEq.{1} DNat (dmod (dnOfNat t) p) r₁ := by
        apply (deq_iff_eq _ _).mpr
        apply natOfDn_inj
        have hMod := natOfDn_dmod_dn (dnOfNat t) p hp
        rw [nat_roundtrip] at hMod
        exact hMod.trans hm1
      have hm2' : DEq.{1} DNat (dmod (dnOfNat t) q) r₂ := by
        apply (deq_iff_eq _ _).mpr
        apply natOfDn_inj
        have hMod := natOfDn_dmod_dn (dnOfNat t) q hq
        rw [nat_roundtrip] at hMod
        exact hMod.trans hm2
      exact (dand_iff_and _ _).mpr ⟨htLt', (dand_iff_and _ _).mpr ⟨hm1', hm2'⟩⟩
    · intro t₁ t₂ ht₁ ht₂ hm1 hm2
      have ht1' : natOfDn t₁ < natOfDn p * natOfDn q := by
        have h0 := (dlt_iff_lt_dn _ _).mp ht₁
        rw [mul_eq_mul] at h0
        exact h0
      have ht2' : natOfDn t₂ < natOfDn p * natOfDn q := by
        have h0 := (dlt_iff_lt_dn _ _).mp ht₂
        rw [mul_eq_mul] at h0
        exact h0
      have hmp' : natOfDn t₁ % natOfDn p = natOfDn t₂ % natOfDn p := by
        have h0 := congrArg natOfDn ((deq_iff_eq _ _).mp hm1)
        rw [natOfDn_dmod_dn t₁ p hp, natOfDn_dmod_dn t₂ p hp] at h0
        exact h0
      have hmq' : natOfDn t₁ % natOfDn q = natOfDn t₂ % natOfDn q := by
        have h0 := congrArg natOfDn ((deq_iff_eq _ _).mp hm2)
        rw [natOfDn_dmod_dn t₁ q hq, natOfDn_dmod_dn t₂ q hq] at h0
        exact h0
      exact (deq_iff_eq _ _).mpr (natOfDn_inj (hRaw.2 (natOfDn t₁) (natOfDn t₂) ht1' ht2' hmp' hmq'))

#print axioms nat_pigeonhole_bounded_wen_witness
#print axioms nat_pigeonhole_bounded_becoming_witness
#print axioms nat_pigeonhole_bounded_equiv
#print axioms coprime_phase_hit_wen_witness
#print axioms coprime_phase_hit_becoming_witness
#print axioms coprime_phase_hit_equiv

end WenCoreEquiv.P3GluingCrt
