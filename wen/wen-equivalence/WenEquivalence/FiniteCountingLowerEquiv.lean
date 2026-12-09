import Becoming.Kernel.FiniteCounting
import WenExport.FiniteCountingLowerExport

set_option autoImplicit false

namespace WenEquivalence.FiniteCountingLower

/-! ## Pure `Init` bridges between `DaoliKernelExport` and `Becoming.Kernel.FiniteCounting` (Sec 4) -/

def dnOfNat : Nat → DaoliKernelExport.DNat
  | 0 => DaoliKernelExport.DNat.zero
  | n + 1 => DaoliKernelExport.DNat.succ (dnOfNat n)

def natOfDn : DaoliKernelExport.DNat → Nat
  | DaoliKernelExport.DNat.zero => 0
  | DaoliKernelExport.DNat.succ n => natOfDn n + 1

theorem natOfDn_dnOfNat : ∀ n : Nat, natOfDn (dnOfNat n) = n
  | 0 => rfl
  | n + 1 => congrArg (· + 1) (natOfDn_dnOfNat n)

theorem dnOfNat_natOfDn : ∀ n : DaoliKernelExport.DNat, dnOfNat (natOfDn n) = n
  | DaoliKernelExport.DNat.zero => rfl
  | DaoliKernelExport.DNat.succ n => congrArg DaoliKernelExport.DNat.succ (dnOfNat_natOfDn n)

theorem natOfDn_inj : ∀ {x y : DaoliKernelExport.DNat}, natOfDn x = natOfDn y → x = y
  | DaoliKernelExport.DNat.zero, DaoliKernelExport.DNat.zero, _ => rfl
  | DaoliKernelExport.DNat.zero, DaoliKernelExport.DNat.succ _, h => nomatch h
  | DaoliKernelExport.DNat.succ _, DaoliKernelExport.DNat.zero, h => nomatch h
  | DaoliKernelExport.DNat.succ _, DaoliKernelExport.DNat.succ _, h =>
    congrArg DaoliKernelExport.DNat.succ (natOfDn_inj (Nat.succ.inj h))

theorem natOfDn_dadd : ∀ (a b : DaoliKernelExport.DNat),
    natOfDn (DaoliKernelExport.dadd a b) = natOfDn a + natOfDn b
  | DaoliKernelExport.DNat.zero, b => (Nat.zero_add (natOfDn b)).symm
  | DaoliKernelExport.DNat.succ a, b =>
    (congrArg (· + 1) (natOfDn_dadd a b)).trans (Nat.succ_add (natOfDn a) (natOfDn b)).symm

theorem dnOfNat_add (a b : Nat) :
    dnOfNat (a + b) = DaoliKernelExport.dadd (dnOfNat a) (dnOfNat b) :=
  natOfDn_inj ((natOfDn_dnOfNat (a + b)).trans
    ((congrArg (· + b) (natOfDn_dnOfNat a).symm).trans
      ((congrArg (natOfDn (dnOfNat a) + ·) (natOfDn_dnOfNat b).symm).trans
        (natOfDn_dadd (dnOfNat a) (dnOfNat b)).symm)))

theorem natOfDn_pred : ∀ a : DaoliKernelExport.DNat,
    natOfDn (DaoliKernelExport.pred a) = Nat.pred (natOfDn a)
  | DaoliKernelExport.DNat.zero => rfl
  | DaoliKernelExport.DNat.succ _ => rfl

theorem natOfDn_sub (a : DaoliKernelExport.DNat) : ∀ b : DaoliKernelExport.DNat,
    natOfDn (DaoliKernelExport.sub a b) = natOfDn a - natOfDn b
  | DaoliKernelExport.DNat.zero => rfl
  | DaoliKernelExport.DNat.succ b =>
    (natOfDn_pred (DaoliKernelExport.sub a b)).trans (congrArg Nat.pred (natOfDn_sub a b))

theorem dnOfNat_sub (a b : Nat) :
    dnOfNat (a - b) = DaoliKernelExport.sub (dnOfNat a) (dnOfNat b) :=
  natOfDn_inj ((natOfDn_dnOfNat (a - b)).trans
    ((congrArg (· - b) (natOfDn_dnOfNat a).symm).trans
      ((congrArg (natOfDn (dnOfNat a) - ·) (natOfDn_dnOfNat b).symm).trans
        (natOfDn_sub (dnOfNat a) (dnOfNat b)).symm)))

theorem natOfDn_mul : ∀ (a b : DaoliKernelExport.DNat),
    natOfDn (DaoliKernelExport.mul a b) = natOfDn a * natOfDn b
  | DaoliKernelExport.DNat.zero, b => (Nat.zero_mul (natOfDn b)).symm
  | DaoliKernelExport.DNat.succ a, b =>
    (natOfDn_dadd (DaoliKernelExport.mul a b) b).trans
      ((congrArg (· + natOfDn b) (natOfDn_mul a b)).trans
        (Nat.succ_mul (natOfDn a) (natOfDn b)).symm)

theorem dnOfNat_mul (a b : Nat) :
    dnOfNat (a * b) = DaoliKernelExport.mul (dnOfNat a) (dnOfNat b) :=
  natOfDn_inj ((natOfDn_dnOfNat (a * b)).trans
    ((congrArg (· * b) (natOfDn_dnOfNat a).symm).trans
      ((congrArg (natOfDn (dnOfNat a) * ·) (natOfDn_dnOfNat b).symm).trans
        (natOfDn_mul (dnOfNat a) (dnOfNat b)).symm)))

theorem deq_iff_eq {A : Type} (a b : A) : DaoliKernelExport.DEq.{1} A a b ↔ a = b :=
  ⟨fun h => @DaoliKernelExport.DEq.rec.{0, 1} A a (fun c _ => a = c) rfl b h,
   fun h => by subst h; exact DaoliKernelExport.DEq.refl⟩

theorem dand_iff_and (A B : Prop) : DaoliKernelExport.DAnd A B ↔ A ∧ B :=
  ⟨fun h => ⟨DaoliKernelExport.fstP A B h, DaoliKernelExport.sndP A B h⟩,
   fun ⟨a, b⟩ => DaoliKernelExport.DAnd.conj a b⟩

theorem dor_iff_or (A B : Prop) : DaoliKernelExport.DOr A B ↔ A ∨ B :=
  ⟨fun h => @DaoliKernelExport.DOr.rec A B (fun _ => A ∨ B) Or.inl Or.inr h,
   fun h => match h with
     | Or.inl a => DaoliKernelExport.DOr.inl a
     | Or.inr b => DaoliKernelExport.DOr.inr b⟩

theorem dexists_iff_exists (P : DaoliKernelExport.DNat → Prop) :
    DaoliKernelExport.Exists DaoliKernelExport.DNat P ↔ ∃ x : DaoliKernelExport.DNat, P x :=
  ⟨fun h => @DaoliKernelExport.Exists.rec DaoliKernelExport.DNat P
      (fun _ => ∃ x : DaoliKernelExport.DNat, P x) (fun w hw => ⟨w, hw⟩) h,
   fun ⟨w, hw⟩ => DaoliKernelExport.Exists.mk w hw⟩

theorem natLe_of_le {a b : DaoliKernelExport.DNat}
    (h : DaoliKernelExport.Le a b) : natOfDn a ≤ natOfDn b :=
  match h with
  | DaoliKernelExport.Le.refl => Nat.le_refl _
  | DaoliKernelExport.Le.step _ h' => Nat.le_succ_of_le (natLe_of_le h')

theorem le_of_natLe_nat {a b : Nat} (h : a ≤ b) :
    DaoliKernelExport.Le (dnOfNat a) (dnOfNat b) := by
  induction h with
  | refl => exact DaoliKernelExport.Le.refl
  | step _ ih => exact DaoliKernelExport.Le.step _ ih

theorem le_iff_natLe (a b : DaoliKernelExport.DNat) :
    DaoliKernelExport.Le a b ↔ natOfDn a ≤ natOfDn b :=
  ⟨natLe_of_le, fun h =>
    Eq.subst (motive := fun x => DaoliKernelExport.Le x b) (dnOfNat_natOfDn a)
      (Eq.subst (motive := fun y => DaoliKernelExport.Le (dnOfNat (natOfDn a)) y) (dnOfNat_natOfDn b)
        (le_of_natLe_nat h))⟩

theorem le_dnOfNat_iff (a b : Nat) :
    DaoliKernelExport.Le (dnOfNat a) (dnOfNat b) ↔ a ≤ b :=
  ⟨fun h =>
    Eq.subst (motive := fun x => x ≤ b) (natOfDn_dnOfNat a)
      (Eq.subst (motive := fun y => natOfDn (dnOfNat a) ≤ y) (natOfDn_dnOfNat b) (natLe_of_le h)),
   le_of_natLe_nat⟩

theorem lt_iff_natLt (a b : DaoliKernelExport.DNat) :
    DaoliKernelExport.Lt a b ↔ natOfDn a < natOfDn b :=
  le_iff_natLe (DaoliKernelExport.DNat.succ a) b

theorem lt_dnOfNat_iff (a b : Nat) :
    DaoliKernelExport.Lt (dnOfNat a) (dnOfNat b) ↔ a < b :=
  le_dnOfNat_iff (a + 1) b

theorem natLe_dnOfNat_true : ∀ {a b : Nat}, a ≤ b →
    DaoliKernelExport.natLe (dnOfNat a) (dnOfNat b) = DaoliKernelExport.DBool.btrue
  | 0, _, _ => rfl
  | _ + 1, 0, h => nomatch h
  | a + 1, b + 1, h => @natLe_dnOfNat_true a b (Nat.le_of_succ_le_succ h)

theorem natLe_dnOfNat_false : ∀ {a b : Nat}, b < a →
    DaoliKernelExport.natLe (dnOfNat a) (dnOfNat b) = DaoliKernelExport.DBool.bfalse
  | 0, _, h => nomatch h
  | _ + 1, 0, _ => rfl
  | a + 1, b + 1, h => @natLe_dnOfNat_false a b (Nat.lt_of_succ_lt_succ h)

theorem natEq_dnOfNat_true : ∀ (a : Nat),
    DaoliKernelExport.natEq (dnOfNat a) (dnOfNat a) = DaoliKernelExport.DBool.btrue
  | 0 => rfl
  | a + 1 => natEq_dnOfNat_true a

theorem natEq_dnOfNat_false : ∀ {a b : Nat}, a ≠ b →
    DaoliKernelExport.natEq (dnOfNat a) (dnOfNat b) = DaoliKernelExport.DBool.bfalse
  | 0, 0, h => absurd rfl h
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, _ => rfl
  | a + 1, b + 1, h => @natEq_dnOfNat_false a b (fun hEq => h (congrArg (· + 1) hEq))

theorem shiftRemoving_dnOfNat_eq (r v : Nat) :
    DaoliKernelExport.shiftRemoving (dnOfNat r) (dnOfNat v) =
      dnOfNat (Becoming.Kernel.FiniteCounting.shiftRemoving r v) := by
  unfold DaoliKernelExport.shiftRemoving Becoming.Kernel.FiniteCounting.shiftRemoving
  match Nat.lt_or_ge v r with
  | .inl hlt =>
    have h1 : DaoliKernelExport.natLe (DaoliKernelExport.DNat.succ (dnOfNat v)) (dnOfNat r) =
        DaoliKernelExport.DBool.btrue := natLe_dnOfNat_true hlt
    have hL : DaoliKernelExport.condA DaoliKernelExport.DNat
        (DaoliKernelExport.natLe (DaoliKernelExport.DNat.succ (dnOfNat v)) (dnOfNat r))
        (dnOfNat v) (DaoliKernelExport.pred (dnOfNat v)) = dnOfNat v := by
      rw [h1]; rfl
    cases hdec : Nat.decLt v r with
    | isTrue _ => exact hL
    | isFalse hge => exact absurd hlt hge
  | .inr hge =>
    have h1 : DaoliKernelExport.natLe (DaoliKernelExport.DNat.succ (dnOfNat v)) (dnOfNat r) =
        DaoliKernelExport.DBool.bfalse := natLe_dnOfNat_false (Nat.lt_succ_of_le hge)
    have hL : DaoliKernelExport.condA DaoliKernelExport.DNat
        (DaoliKernelExport.natLe (DaoliKernelExport.DNat.succ (dnOfNat v)) (dnOfNat r))
        (dnOfNat v) (DaoliKernelExport.pred (dnOfNat v)) = DaoliKernelExport.pred (dnOfNat v) := by
      rw [h1]; rfl
    have hPred : DaoliKernelExport.pred (dnOfNat v) = dnOfNat (v - 1) :=
      natOfDn_inj ((natOfDn_pred (dnOfNat v)).trans
        ((congrArg Nat.pred (natOfDn_dnOfNat v)).trans (natOfDn_dnOfNat (v - 1)).symm))
    cases hdec : Nat.decLt v r with
    | isTrue hlt => exact absurd (Nat.lt_of_lt_of_le hlt hge) (Nat.lt_irrefl v)
    | isFalse _ => exact hL.trans hPred

theorem natOfDn_shiftRemoving (r v : DaoliKernelExport.DNat) :
    natOfDn (DaoliKernelExport.shiftRemoving r v) =
      Becoming.Kernel.FiniteCounting.shiftRemoving (natOfDn r) (natOfDn v) := by
  have hr := dnOfNat_natOfDn r
  have hv := dnOfNat_natOfDn v
  calc natOfDn (DaoliKernelExport.shiftRemoving r v)
      = natOfDn (DaoliKernelExport.shiftRemoving (dnOfNat (natOfDn r)) (dnOfNat (natOfDn v))) :=
          congrArg (fun x => natOfDn (DaoliKernelExport.shiftRemoving x v)) hr.symm |>.trans
            (congrArg (fun y => natOfDn (DaoliKernelExport.shiftRemoving (dnOfNat (natOfDn r)) y)) hv.symm)
    _ = natOfDn (dnOfNat (Becoming.Kernel.FiniteCounting.shiftRemoving (natOfDn r) (natOfDn v))) :=
          congrArg natOfDn (shiftRemoving_dnOfNat_eq (natOfDn r) (natOfDn v))
    _ = Becoming.Kernel.FiniteCounting.shiftRemoving (natOfDn r) (natOfDn v) := natOfDn_dnOfNat _

theorem natOfDn_euclidGcd : ∀ (fuel a b : Nat),
    natOfDn (DaoliKernelExport.euclidGcd (dnOfNat fuel) (dnOfNat a) (dnOfNat b)) =
      Becoming.Kernel.FiniteCounting.euclidGcd fuel a b
  | 0, a, _ => natOfDn_dnOfNat a
  | _ + 1, 0, b => natOfDn_dnOfNat b
  | _ + 1, a + 1, 0 => natOfDn_dnOfNat (a + 1)
  | fuel + 1, a + 1, b + 1 => by
    change natOfDn (DaoliKernelExport.condA DaoliKernelExport.DNat
        (DaoliKernelExport.natLe (dnOfNat (a + 1)) (dnOfNat (b + 1)))
        (DaoliKernelExport.euclidGcd (dnOfNat fuel) (dnOfNat (a + 1))
          (DaoliKernelExport.sub (dnOfNat (b + 1)) (dnOfNat (a + 1))))
        (DaoliKernelExport.euclidGcd (dnOfNat fuel)
          (DaoliKernelExport.sub (dnOfNat (a + 1)) (dnOfNat (b + 1))) (dnOfNat (b + 1)))) =
      match Nat.decLe (a + 1) (b + 1) with
      | .isTrue _ => Becoming.Kernel.FiniteCounting.euclidGcd fuel (a + 1) ((b + 1) - (a + 1))
      | .isFalse _ => Becoming.Kernel.FiniteCounting.euclidGcd fuel ((a + 1) - (b + 1)) (b + 1)
    cases hdec : Nat.decLe (a + 1) (b + 1) with
    | isTrue hle =>
      have hBool : DaoliKernelExport.natLe (dnOfNat (a + 1)) (dnOfNat (b + 1)) =
          DaoliKernelExport.DBool.btrue := natLe_dnOfNat_true hle
      rw [hBool]
      change natOfDn (DaoliKernelExport.euclidGcd (dnOfNat fuel) (dnOfNat (a + 1))
          (DaoliKernelExport.sub (dnOfNat (b + 1)) (dnOfNat (a + 1)))) =
        Becoming.Kernel.FiniteCounting.euclidGcd fuel (a + 1) ((b + 1) - (a + 1))
      rw [← dnOfNat_sub (b + 1) (a + 1)]
      exact natOfDn_euclidGcd fuel (a + 1) ((b + 1) - (a + 1))
    | isFalse hgt =>
      have hBool : DaoliKernelExport.natLe (dnOfNat (a + 1)) (dnOfNat (b + 1)) =
          DaoliKernelExport.DBool.bfalse := natLe_dnOfNat_false (Nat.lt_of_not_ge hgt)
      rw [hBool]
      change natOfDn (DaoliKernelExport.euclidGcd (dnOfNat fuel)
          (DaoliKernelExport.sub (dnOfNat (a + 1)) (dnOfNat (b + 1))) (dnOfNat (b + 1))) =
        Becoming.Kernel.FiniteCounting.euclidGcd fuel ((a + 1) - (b + 1)) (b + 1)
      rw [← dnOfNat_sub (a + 1) (b + 1)]
      exact natOfDn_euclidGcd fuel ((a + 1) - (b + 1)) (b + 1)

theorem bezoutCoprime_dnOfNat_iff (p q : Nat) :
    DaoliKernelExport.BezoutCoprime (dnOfNat p) (dnOfNat q) ↔
      Becoming.Kernel.FiniteCounting.BezoutCoprime p q := by
  constructor
  · intro h
    have ⟨x, hx⟩ := (dexists_iff_exists _).mp h
    have ⟨y, hy⟩ := (dexists_iff_exists _).mp hx
    refine ⟨natOfDn x, natOfDn y, ?_⟩
    cases (dor_iff_or _ _).mp hy with
    | inl hEq =>
      left
      have h1 := congrArg natOfDn ((deq_iff_eq _ _).mp hEq)
      calc natOfDn x * p
          = natOfDn x * natOfDn (dnOfNat p) := congrArg (natOfDn x * ·) (natOfDn_dnOfNat p).symm
        _ = natOfDn (DaoliKernelExport.mul x (dnOfNat p)) := (natOfDn_mul x (dnOfNat p)).symm
        _ = natOfDn (DaoliKernelExport.dadd (DaoliKernelExport.mul y (dnOfNat q))
              (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero)) := h1
        _ = natOfDn y * natOfDn (dnOfNat q) + 1 :=
              (natOfDn_dadd _ _).trans (congrArg (· + 1) (natOfDn_mul y (dnOfNat q)))
        _ = natOfDn y * q + 1 := congrArg (fun z => natOfDn y * z + 1) (natOfDn_dnOfNat q)
    | inr hEq =>
      right
      have h1 := congrArg natOfDn ((deq_iff_eq _ _).mp hEq)
      calc natOfDn y * q
          = natOfDn y * natOfDn (dnOfNat q) := congrArg (natOfDn y * ·) (natOfDn_dnOfNat q).symm
        _ = natOfDn (DaoliKernelExport.mul y (dnOfNat q)) := (natOfDn_mul y (dnOfNat q)).symm
        _ = natOfDn (DaoliKernelExport.dadd (DaoliKernelExport.mul x (dnOfNat p))
              (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero)) := h1
        _ = natOfDn x * natOfDn (dnOfNat p) + 1 :=
              (natOfDn_dadd _ _).trans (congrArg (· + 1) (natOfDn_mul x (dnOfNat p)))
        _ = natOfDn x * p + 1 := congrArg (fun z => natOfDn x * z + 1) (natOfDn_dnOfNat p)
  · intro ⟨x, y, hOr⟩
    refine DaoliKernelExport.Exists.mk (dnOfNat x) (DaoliKernelExport.Exists.mk (dnOfNat y) ?_)
    apply (dor_iff_or _ _).mpr
    cases hOr with
    | inl hEq =>
      left
      apply (deq_iff_eq _ _).mpr
      apply natOfDn_inj
      calc natOfDn (DaoliKernelExport.mul (dnOfNat x) (dnOfNat p))
          = natOfDn (dnOfNat x) * natOfDn (dnOfNat p) := natOfDn_mul _ _
        _ = x * p := (congrArg (· * natOfDn (dnOfNat p)) (natOfDn_dnOfNat x)).trans
              (congrArg (x * ·) (natOfDn_dnOfNat p))
        _ = y * q + 1 := hEq
        _ = natOfDn (dnOfNat y) * natOfDn (dnOfNat q) + 1 :=
              congrArg (· + 1) ((congrArg (· * q) (natOfDn_dnOfNat y).symm).trans
                (congrArg (natOfDn (dnOfNat y) * ·) (natOfDn_dnOfNat q).symm))
        _ = natOfDn (DaoliKernelExport.dadd (DaoliKernelExport.mul (dnOfNat y) (dnOfNat q))
              (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero)) :=
              (congrArg (· + 1) (natOfDn_mul (dnOfNat y) (dnOfNat q)).symm).trans
                (natOfDn_dadd (DaoliKernelExport.mul (dnOfNat y) (dnOfNat q))
                  (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero)).symm
    | inr hEq =>
      right
      apply (deq_iff_eq _ _).mpr
      apply natOfDn_inj
      calc natOfDn (DaoliKernelExport.mul (dnOfNat y) (dnOfNat q))
          = natOfDn (dnOfNat y) * natOfDn (dnOfNat q) := natOfDn_mul _ _
        _ = y * q := (congrArg (· * natOfDn (dnOfNat q)) (natOfDn_dnOfNat y)).trans
              (congrArg (y * ·) (natOfDn_dnOfNat q))
        _ = x * p + 1 := hEq
        _ = natOfDn (dnOfNat x) * natOfDn (dnOfNat p) + 1 :=
              congrArg (· + 1) ((congrArg (· * p) (natOfDn_dnOfNat x).symm).trans
                (congrArg (natOfDn (dnOfNat x) * ·) (natOfDn_dnOfNat p).symm))
        _ = natOfDn (DaoliKernelExport.dadd (DaoliKernelExport.mul (dnOfNat x) (dnOfNat p))
              (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero)) :=
              (congrArg (· + 1) (natOfDn_mul (dnOfNat x) (dnOfNat p)).symm).trans
                (natOfDn_dadd (DaoliKernelExport.mul (dnOfNat x) (dnOfNat p))
                  (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero)).symm

theorem ddivMod_spec {m : Nat} (hm : 0 < m) : ∀ n : Nat,
    natOfDn (DaoliKernelExport.ddiv (dnOfNat n) (dnOfNat m)) * m +
      natOfDn (DaoliKernelExport.dmod (dnOfNat n) (dnOfNat m)) = n ∧
    natOfDn (DaoliKernelExport.dmod (dnOfNat n) (dnOfNat m)) < m
  | 0 => ⟨(Nat.add_zero (0 * m)).trans (Nat.zero_mul m), hm⟩
  | n + 1 => by
    have ⟨hq, hr⟩ := ddivMod_spec hm n
    let q := natOfDn (DaoliKernelExport.ddiv (dnOfNat n) (dnOfNat m))
    let r := natOfDn (DaoliKernelExport.dmod (dnOfNat n) (dnOfNat m))
    have hLe : r + 1 ≤ m := hr
    have hrDn : DaoliKernelExport.dmod (dnOfNat n) (dnOfNat m) = dnOfNat r :=
      (dnOfNat_natOfDn _).symm
    match Nat.eq_or_lt_of_le hLe with
    | .inl hEqM =>
      have hBool : DaoliKernelExport.natEq
          (DaoliKernelExport.DNat.succ (DaoliKernelExport.NatPair.snd
            (DaoliKernelExport.ddivMod (dnOfNat n) (dnOfNat m))))
          (dnOfNat m) = DaoliKernelExport.DBool.btrue := by
        change DaoliKernelExport.natEq (DaoliKernelExport.DNat.succ (DaoliKernelExport.dmod (dnOfNat n) (dnOfNat m))) (dnOfNat m) = _
        rw [hrDn]
        change DaoliKernelExport.natEq (dnOfNat (r + 1)) (dnOfNat m) = _
        rw [hEqM]
        exact natEq_dnOfNat_true m
      have hStep : DaoliKernelExport.ddivMod (dnOfNat (n + 1)) (dnOfNat m) =
          DaoliKernelExport.NatPair.mk
            (DaoliKernelExport.DNat.succ (DaoliKernelExport.ddiv (dnOfNat n) (dnOfNat m)))
            DaoliKernelExport.DNat.zero := by
        change DaoliKernelExport.dmStep (dnOfNat m) (DaoliKernelExport.ddivMod (dnOfNat n) (dnOfNat m)) = _
        unfold DaoliKernelExport.dmStep
        rw [hBool]
        rfl
      have hD : natOfDn (DaoliKernelExport.ddiv (dnOfNat (n + 1)) (dnOfNat m)) = q + 1 := by
        unfold DaoliKernelExport.ddiv
        rw [hStep]
        rfl
      have hM : natOfDn (DaoliKernelExport.dmod (dnOfNat (n + 1)) (dnOfNat m)) = 0 := by
        unfold DaoliKernelExport.dmod
        rw [hStep]
        rfl
      rw [hD, hM]
      refine ⟨?_, hm⟩
      calc (q + 1) * m + 0 = (q * m + m) + 0 := congrArg (· + 0) (Nat.succ_mul q m)
        _ = q * m + m := Nat.add_zero _
        _ = q * m + (r + 1) := congrArg (q * m + ·) hEqM.symm
        _ = (q * m + r) + 1 := (Nat.add_assoc _ _ _).symm
        _ = n + 1 := congrArg (· + 1) hq
    | .inr hLtM =>
      have hNe : r + 1 ≠ m := Nat.ne_of_lt hLtM
      have hBool : DaoliKernelExport.natEq
          (DaoliKernelExport.DNat.succ (DaoliKernelExport.NatPair.snd
            (DaoliKernelExport.ddivMod (dnOfNat n) (dnOfNat m))))
          (dnOfNat m) = DaoliKernelExport.DBool.bfalse := by
        change DaoliKernelExport.natEq (DaoliKernelExport.DNat.succ (DaoliKernelExport.dmod (dnOfNat n) (dnOfNat m))) (dnOfNat m) = _
        rw [hrDn]
        change DaoliKernelExport.natEq (dnOfNat (r + 1)) (dnOfNat m) = _
        exact natEq_dnOfNat_false hNe
      have hStep : DaoliKernelExport.ddivMod (dnOfNat (n + 1)) (dnOfNat m) =
          DaoliKernelExport.NatPair.mk
            (DaoliKernelExport.ddiv (dnOfNat n) (dnOfNat m))
            (DaoliKernelExport.DNat.succ (DaoliKernelExport.dmod (dnOfNat n) (dnOfNat m))) := by
        change DaoliKernelExport.dmStep (dnOfNat m) (DaoliKernelExport.ddivMod (dnOfNat n) (dnOfNat m)) = _
        unfold DaoliKernelExport.dmStep
        rw [hBool]
        rfl
      have hD : natOfDn (DaoliKernelExport.ddiv (dnOfNat (n + 1)) (dnOfNat m)) = q := by
        unfold DaoliKernelExport.ddiv
        rw [hStep]
        rfl
      have hM : natOfDn (DaoliKernelExport.dmod (dnOfNat (n + 1)) (dnOfNat m)) = r + 1 := by
        unfold DaoliKernelExport.dmod
        rw [hStep]
        rfl
      rw [hD, hM]
      refine ⟨?_, hLtM⟩
      calc q * m + (r + 1) = (q * m + r) + 1 := (Nat.add_assoc _ _ _).symm
        _ = n + 1 := congrArg (· + 1) hq

theorem nat_div_mod_unique {m q₁ r₁ q₂ r₂ : Nat}
    (hr₁ : r₁ < m) (hr₂ : r₂ < m)
    (hEq : q₁ * m + r₁ = q₂ * m + r₂) : r₁ = r₂ := by
  have aux : ∀ a b c d : Nat, a < c → b < m → d < m → a * m + b = c * m + d → False := by
    intro a b c d hlt hb hd h
    have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le b) hb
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

theorem natOfDn_dmod_dnOfNat {n m : Nat} (hm : 0 < m) :
    natOfDn (DaoliKernelExport.dmod (dnOfNat n) (dnOfNat m)) = n % m := by
  have ⟨h1, hr1⟩ := ddivMod_spec hm n
  have ⟨h2, hr2⟩ := Becoming.CoreHelpers.div_mod_decomp hm n
  exact nat_div_mod_unique hr1 hr2 (h1.trans h2)

theorem natOfDn_dmod {n m : DaoliKernelExport.DNat} (hm : 0 < natOfDn m) :
    natOfDn (DaoliKernelExport.dmod n m) = natOfDn n % natOfDn m := by
  have hn := dnOfNat_natOfDn n
  have hmDn := dnOfNat_natOfDn m
  calc natOfDn (DaoliKernelExport.dmod n m)
      = natOfDn (DaoliKernelExport.dmod (dnOfNat (natOfDn n)) (dnOfNat (natOfDn m))) :=
          (congrArg (fun x => natOfDn (DaoliKernelExport.dmod x m)) hn.symm).trans
            (congrArg (fun y => natOfDn (DaoliKernelExport.dmod (dnOfNat (natOfDn n)) y)) hmDn.symm)
    _ = natOfDn n % natOfDn m := natOfDn_dmod_dnOfNat hm


/-! ## 10 Sec-4 Exact `↔` Equivalence Bridges (`34–43` of `43`) -/

-- 1. shiftRemoving_of_lt

def shiftRemoving_of_lt_wen_stmt : Prop :=
  ∀ (r v : DaoliKernelExport.DNat),
    DaoliKernelExport.Lt v r →
    DaoliKernelExport.DEq.{1} DaoliKernelExport.DNat (DaoliKernelExport.shiftRemoving r v) v

def shiftRemoving_of_lt_becoming_stmt : Prop :=
  ∀ {r v : Nat}, v < r → Becoming.Kernel.FiniteCounting.shiftRemoving r v = v

theorem shiftRemoving_of_lt_wen_witness : shiftRemoving_of_lt_wen_stmt :=
  DaoliKernelExport.shiftRemoving_of_lt

theorem shiftRemoving_of_lt_becoming_witness : shiftRemoving_of_lt_becoming_stmt :=
  fun h => Becoming.Kernel.FiniteCounting.shiftRemoving_of_lt h

theorem shiftRemoving_of_lt_equiv :
    shiftRemoving_of_lt_wen_stmt ↔ shiftRemoving_of_lt_becoming_stmt := by
  constructor
  · intro h r v hlt
    have h1 := congrArg natOfDn
      ((deq_iff_eq _ _).mp (h (dnOfNat r) (dnOfNat v) ((lt_dnOfNat_iff v r).mpr hlt)))
    exact ((natOfDn_dnOfNat _).symm.trans
      ((congrArg natOfDn (shiftRemoving_dnOfNat_eq r v).symm).trans h1)).trans (natOfDn_dnOfNat v)
  · intro h r v hlt
    apply (deq_iff_eq _ _).mpr
    apply natOfDn_inj
    exact (natOfDn_shiftRemoving r v).trans (h ((lt_iff_natLt v r).mp hlt))


-- 2. shiftRemoving_of_ge

def shiftRemoving_of_ge_wen_stmt : Prop :=
  ∀ (r v : DaoliKernelExport.DNat),
    DaoliKernelExport.Le r v →
    DaoliKernelExport.DEq.{1} DaoliKernelExport.DNat
      (DaoliKernelExport.shiftRemoving r v) (DaoliKernelExport.pred v)

def shiftRemoving_of_ge_becoming_stmt : Prop :=
  ∀ {r v : Nat}, r ≤ v → Becoming.Kernel.FiniteCounting.shiftRemoving r v = v - 1

theorem shiftRemoving_of_ge_wen_witness : shiftRemoving_of_ge_wen_stmt :=
  DaoliKernelExport.shiftRemoving_of_ge

theorem shiftRemoving_of_ge_becoming_witness : shiftRemoving_of_ge_becoming_stmt :=
  fun h => Becoming.Kernel.FiniteCounting.shiftRemoving_of_ge h

theorem shiftRemoving_of_ge_equiv :
    shiftRemoving_of_ge_wen_stmt ↔ shiftRemoving_of_ge_becoming_stmt := by
  constructor
  · intro h r v hge
    have h1 := congrArg natOfDn
      ((deq_iff_eq _ _).mp (h (dnOfNat r) (dnOfNat v) ((le_dnOfNat_iff r v).mpr hge)))
    have hL : Becoming.Kernel.FiniteCounting.shiftRemoving r v =
        natOfDn (DaoliKernelExport.shiftRemoving (dnOfNat r) (dnOfNat v)) :=
      (natOfDn_dnOfNat _).symm.trans (congrArg natOfDn (shiftRemoving_dnOfNat_eq r v).symm)
    have hR : natOfDn (DaoliKernelExport.pred (dnOfNat v)) = v - 1 :=
      (natOfDn_pred (dnOfNat v)).trans (congrArg Nat.pred (natOfDn_dnOfNat v))
    exact (hL.trans h1).trans hR
  · intro h r v hge
    apply (deq_iff_eq _ _).mpr
    apply natOfDn_inj
    exact ((natOfDn_shiftRemoving r v).trans (h ((le_iff_natLe r v).mp hge))).trans
      (natOfDn_pred v).symm


-- 3. surjective_of_inj_on_lt

def surjective_of_inj_on_lt_wen_stmt : Prop :=
  ∀ (q : DaoliKernelExport.DNat) (f : DaoliKernelExport.DNat → DaoliKernelExport.DNat),
    (∀ k, DaoliKernelExport.Lt k q → DaoliKernelExport.Lt (f k) q) →
    (∀ a b, DaoliKernelExport.Lt a q → DaoliKernelExport.Lt b q →
      DaoliKernelExport.DEq.{1} DaoliKernelExport.DNat (f a) (f b) →
      DaoliKernelExport.DEq.{1} DaoliKernelExport.DNat a b) →
    ∀ (r : DaoliKernelExport.DNat), DaoliKernelExport.Lt r q →
      DaoliKernelExport.Exists DaoliKernelExport.DNat
        (fun k => DaoliKernelExport.DAnd (DaoliKernelExport.Lt k q)
          (DaoliKernelExport.DEq.{1} DaoliKernelExport.DNat (f k) r))

def surjective_of_inj_on_lt_becoming_stmt : Prop :=
  ∀ (q : Nat) (f : Nat → Nat),
    (∀ k, k < q → f k < q) →
    (∀ a b, a < q → b < q → f a = f b → a = b) →
    ∀ (r : Nat), r < q → ∃ k, k < q ∧ f k = r

theorem surjective_of_inj_on_lt_wen_witness : surjective_of_inj_on_lt_wen_stmt :=
  DaoliKernelExport.surjective_of_inj_on_lt

theorem surjective_of_inj_on_lt_becoming_witness : surjective_of_inj_on_lt_becoming_stmt :=
  Becoming.Kernel.FiniteCounting.surjective_of_inj_on_lt

theorem surjective_of_inj_on_lt_equiv :
    surjective_of_inj_on_lt_wen_stmt ↔ surjective_of_inj_on_lt_becoming_stmt := by
  constructor
  · intro h q f hB hInj r hr
    let fD : DaoliKernelExport.DNat → DaoliKernelExport.DNat := fun x => dnOfNat (f (natOfDn x))
    have hBD : ∀ k, DaoliKernelExport.Lt k (dnOfNat q) → DaoliKernelExport.Lt (fD k) (dnOfNat q) := by
      intro k hk
      have hkNat : natOfDn k < q :=
        Eq.subst (motive := (natOfDn k < ·)) (natOfDn_dnOfNat q) ((lt_iff_natLt k (dnOfNat q)).mp hk)
      exact (lt_iff_natLt (fD k) (dnOfNat q)).mpr
        ((natOfDn_dnOfNat _).symm ▸ (natOfDn_dnOfNat q).symm ▸ hB (natOfDn k) hkNat)
    have hInjD : ∀ a b, DaoliKernelExport.Lt a (dnOfNat q) → DaoliKernelExport.Lt b (dnOfNat q) →
        DaoliKernelExport.DEq.{1} DaoliKernelExport.DNat (fD a) (fD b) →
        DaoliKernelExport.DEq.{1} DaoliKernelExport.DNat a b := by
      intro a b ha hb hEq
      have haNat : natOfDn a < q :=
        Eq.subst (motive := (natOfDn a < ·)) (natOfDn_dnOfNat q) ((lt_iff_natLt a (dnOfNat q)).mp ha)
      have hbNat : natOfDn b < q :=
        Eq.subst (motive := (natOfDn b < ·)) (natOfDn_dnOfNat q) ((lt_iff_natLt b (dnOfNat q)).mp hb)
      have hEqNat : f (natOfDn a) = f (natOfDn b) :=
        ((natOfDn_dnOfNat _).symm.trans (congrArg natOfDn ((deq_iff_eq _ _).mp hEq))).trans
          (natOfDn_dnOfNat _)
      exact (deq_iff_eq _ _).mpr (natOfDn_inj (hInj _ _ haNat hbNat hEqNat))
    have ⟨k, hkAnd⟩ := (dexists_iff_exists _).mp
      (h (dnOfNat q) fD hBD hInjD (dnOfNat r) ((lt_dnOfNat_iff r q).mpr hr))
    have ⟨hkLt, hkEq⟩ := (dand_iff_and _ _).mp hkAnd
    refine ⟨natOfDn k, ?_, ?_⟩
    · exact Eq.subst (motive := (natOfDn k < ·)) (natOfDn_dnOfNat q) ((lt_iff_natLt k (dnOfNat q)).mp hkLt)
    · exact ((natOfDn_dnOfNat _).symm.trans (congrArg natOfDn ((deq_iff_eq _ _).mp hkEq))).trans
        (natOfDn_dnOfNat r)
  · intro h q f hB hInj r hr
    let fN : Nat → Nat := fun x => natOfDn (f (dnOfNat x))
    have hBN : ∀ k, k < natOfDn q → fN k < natOfDn q := by
      intro k hk
      have hkD : DaoliKernelExport.Lt (dnOfNat k) q :=
        (lt_iff_natLt (dnOfNat k) q).mpr
          (Eq.subst (motive := (· < natOfDn q)) (natOfDn_dnOfNat k).symm hk)
      exact (lt_iff_natLt (f (dnOfNat k)) q).mp (hB (dnOfNat k) hkD)
    have hInjN : ∀ a b, a < natOfDn q → b < natOfDn q → fN a = fN b → a = b := by
      intro a b ha hb hEq
      have haD : DaoliKernelExport.Lt (dnOfNat a) q :=
        (lt_iff_natLt (dnOfNat a) q).mpr
          (Eq.subst (motive := (· < natOfDn q)) (natOfDn_dnOfNat a).symm ha)
      have hbD : DaoliKernelExport.Lt (dnOfNat b) q :=
        (lt_iff_natLt (dnOfNat b) q).mpr
          (Eq.subst (motive := (· < natOfDn q)) (natOfDn_dnOfNat b).symm hb)
      have hEqD : DaoliKernelExport.DEq.{1} DaoliKernelExport.DNat (f (dnOfNat a)) (f (dnOfNat b)) :=
        (deq_iff_eq _ _).mpr (natOfDn_inj hEq)
      have hAB := (deq_iff_eq _ _).mp (hInj (dnOfNat a) (dnOfNat b) haD hbD hEqD)
      exact (natOfDn_dnOfNat a).symm.trans ((congrArg natOfDn hAB).trans (natOfDn_dnOfNat b))
    have ⟨k, hkLt, hkEq⟩ := h (natOfDn q) fN hBN hInjN (natOfDn r) ((lt_iff_natLt r q).mp hr)
    refine DaoliKernelExport.Exists.mk (dnOfNat k) (DaoliKernelExport.DAnd.conj ?_ ?_)
    · exact (lt_iff_natLt (dnOfNat k) q).mpr
        (Eq.subst (motive := (· < natOfDn q)) (natOfDn_dnOfNat k).symm hkLt)
    · exact (deq_iff_eq _ _).mpr (natOfDn_inj (hkEq.trans rfl))


-- 4. bezout_euclidGcd

def bezout_euclidGcd_wen_stmt : Prop :=
  ∀ (fuel a b : DaoliKernelExport.DNat),
    DaoliKernelExport.Le (DaoliKernelExport.dadd a b) fuel →
    DaoliKernelExport.BezoutGcdRel fuel a b

def bezout_euclidGcd_becoming_stmt : Prop :=
  ∀ (fuel a b : Nat), a + b ≤ fuel →
    ∃ x y : Nat,
      x * a = y * b + Becoming.Kernel.FiniteCounting.euclidGcd fuel a b ∨
      y * b = x * a + Becoming.Kernel.FiniteCounting.euclidGcd fuel a b

theorem bezout_euclidGcd_wen_witness : bezout_euclidGcd_wen_stmt :=
  DaoliKernelExport.bezout_euclidGcd

theorem bezout_euclidGcd_becoming_witness : bezout_euclidGcd_becoming_stmt :=
  Becoming.Kernel.FiniteCounting.bezout_euclidGcd

theorem bezout_euclidGcd_equiv :
    bezout_euclidGcd_wen_stmt ↔ bezout_euclidGcd_becoming_stmt := by
  constructor
  · intro h fuel a b hle
    have hD := h (dnOfNat fuel) (dnOfNat a) (dnOfNat b)
      (Eq.subst (motive := fun z => DaoliKernelExport.Le z (dnOfNat fuel)) (dnOfNat_add a b)
        ((le_dnOfNat_iff (a + b) fuel).mpr hle))
    have ⟨x, hx⟩ := (dexists_iff_exists _).mp hD
    have ⟨y, hy⟩ := (dexists_iff_exists _).mp hx
    refine ⟨natOfDn x, natOfDn y, ?_⟩
    have hGcd := natOfDn_euclidGcd fuel a b
    cases (dor_iff_or _ _).mp hy with
    | inl hEq =>
      left
      have h1 := congrArg natOfDn ((deq_iff_eq _ _).mp hEq)
      calc natOfDn x * a
          = natOfDn x * natOfDn (dnOfNat a) := congrArg (natOfDn x * ·) (natOfDn_dnOfNat a).symm
        _ = natOfDn (DaoliKernelExport.mul x (dnOfNat a)) := (natOfDn_mul _ _).symm
        _ = natOfDn (DaoliKernelExport.dadd (DaoliKernelExport.mul y (dnOfNat b))
              (DaoliKernelExport.euclidGcd (dnOfNat fuel) (dnOfNat a) (dnOfNat b))) := h1
        _ = natOfDn y * natOfDn (dnOfNat b) +
              natOfDn (DaoliKernelExport.euclidGcd (dnOfNat fuel) (dnOfNat a) (dnOfNat b)) :=
              (natOfDn_dadd _ _).trans (congrArg (· + _) (natOfDn_mul _ _))
        _ = natOfDn y * b + Becoming.Kernel.FiniteCounting.euclidGcd fuel a b :=
              (congrArg (fun z => natOfDn y * z + _) (natOfDn_dnOfNat b)).trans
                (congrArg (natOfDn y * b + ·) hGcd)
    | inr hEq =>
      right
      have h1 := congrArg natOfDn ((deq_iff_eq _ _).mp hEq)
      calc natOfDn y * b
          = natOfDn y * natOfDn (dnOfNat b) := congrArg (natOfDn y * ·) (natOfDn_dnOfNat b).symm
        _ = natOfDn (DaoliKernelExport.mul y (dnOfNat b)) := (natOfDn_mul _ _).symm
        _ = natOfDn (DaoliKernelExport.dadd (DaoliKernelExport.mul x (dnOfNat a))
              (DaoliKernelExport.euclidGcd (dnOfNat fuel) (dnOfNat a) (dnOfNat b))) := h1
        _ = natOfDn x * natOfDn (dnOfNat a) +
              natOfDn (DaoliKernelExport.euclidGcd (dnOfNat fuel) (dnOfNat a) (dnOfNat b)) :=
              (natOfDn_dadd _ _).trans (congrArg (· + _) (natOfDn_mul _ _))
        _ = natOfDn x * a + Becoming.Kernel.FiniteCounting.euclidGcd fuel a b :=
              (congrArg (fun z => natOfDn x * z + _) (natOfDn_dnOfNat a)).trans
                (congrArg (natOfDn x * a + ·) hGcd)
  · intro h fuel a b hle
    have hleNat : natOfDn a + natOfDn b ≤ natOfDn fuel :=
      Eq.subst (motive := (· ≤ natOfDn fuel)) (natOfDn_dadd a b)
        ((le_iff_natLe (DaoliKernelExport.dadd a b) fuel).mp hle)
    have ⟨x, y, hOr⟩ := h (natOfDn fuel) (natOfDn a) (natOfDn b) hleNat
    have hGcd : natOfDn (DaoliKernelExport.euclidGcd fuel a b) =
        Becoming.Kernel.FiniteCounting.euclidGcd (natOfDn fuel) (natOfDn a) (natOfDn b) := by
      have hf := dnOfNat_natOfDn fuel
      have ha := dnOfNat_natOfDn a
      have hb := dnOfNat_natOfDn b
      calc natOfDn (DaoliKernelExport.euclidGcd fuel a b)
          = natOfDn (DaoliKernelExport.euclidGcd (dnOfNat (natOfDn fuel)) (dnOfNat (natOfDn a)) (dnOfNat (natOfDn b))) :=
              (congrArg (fun z => natOfDn (DaoliKernelExport.euclidGcd z a b)) hf.symm).trans
                ((congrArg (fun z => natOfDn (DaoliKernelExport.euclidGcd _ z b)) ha.symm).trans
                  (congrArg (fun z => natOfDn (DaoliKernelExport.euclidGcd _ _ z)) hb.symm))
        _ = Becoming.Kernel.FiniteCounting.euclidGcd (natOfDn fuel) (natOfDn a) (natOfDn b) :=
              natOfDn_euclidGcd _ _ _
    refine DaoliKernelExport.Exists.mk (dnOfNat x) (DaoliKernelExport.Exists.mk (dnOfNat y) ?_)
    apply (dor_iff_or _ _).mpr
    cases hOr with
    | inl hEq =>
      left
      apply (deq_iff_eq _ _).mpr
      apply natOfDn_inj
      calc natOfDn (DaoliKernelExport.mul (dnOfNat x) a)
          = natOfDn (dnOfNat x) * natOfDn a := natOfDn_mul _ _
        _ = x * natOfDn a := congrArg (· * natOfDn a) (natOfDn_dnOfNat x)
        _ = y * natOfDn b + Becoming.Kernel.FiniteCounting.euclidGcd (natOfDn fuel) (natOfDn a) (natOfDn b) := hEq
        _ = natOfDn (dnOfNat y) * natOfDn b + natOfDn (DaoliKernelExport.euclidGcd fuel a b) :=
              (congrArg (· * natOfDn b + _) (natOfDn_dnOfNat y).symm).trans
                (congrArg (natOfDn (dnOfNat y) * natOfDn b + ·) hGcd.symm)
        _ = natOfDn (DaoliKernelExport.dadd (DaoliKernelExport.mul (dnOfNat y) b)
              (DaoliKernelExport.euclidGcd fuel a b)) :=
              (congrArg (· + _) (natOfDn_mul _ _).symm).trans (natOfDn_dadd _ _).symm
    | inr hEq =>
      right
      apply (deq_iff_eq _ _).mpr
      apply natOfDn_inj
      calc natOfDn (DaoliKernelExport.mul (dnOfNat y) b)
          = natOfDn (dnOfNat y) * natOfDn b := natOfDn_mul _ _
        _ = y * natOfDn b := congrArg (· * natOfDn b) (natOfDn_dnOfNat y)
        _ = x * natOfDn a + Becoming.Kernel.FiniteCounting.euclidGcd (natOfDn fuel) (natOfDn a) (natOfDn b) := hEq
        _ = natOfDn (dnOfNat x) * natOfDn a + natOfDn (DaoliKernelExport.euclidGcd fuel a b) :=
              (congrArg (· * natOfDn a + _) (natOfDn_dnOfNat x).symm).trans
                (congrArg (natOfDn (dnOfNat x) * natOfDn a + ·) hGcd.symm)
        _ = natOfDn (DaoliKernelExport.dadd (DaoliKernelExport.mul (dnOfNat x) a)
              (DaoliKernelExport.euclidGcd fuel a b)) :=
              (congrArg (· + _) (natOfDn_mul _ _).symm).trans (natOfDn_dadd _ _).symm


-- 5. bezoutCoprime_of_euclidGcd_one

def bezoutCoprime_of_euclidGcd_one_wen_stmt : Prop :=
  ∀ (p q : DaoliKernelExport.DNat),
    DaoliKernelExport.DEq.{1} DaoliKernelExport.DNat
      (DaoliKernelExport.euclidGcd (DaoliKernelExport.dadd p q) p q)
      (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero) →
    DaoliKernelExport.BezoutCoprime p q

def bezoutCoprime_of_euclidGcd_one_becoming_stmt : Prop :=
  ∀ {p q : Nat}, Becoming.Kernel.FiniteCounting.euclidGcd (p + q) p q = 1 →
    Becoming.Kernel.FiniteCounting.BezoutCoprime p q

theorem bezoutCoprime_of_euclidGcd_one_wen_witness : bezoutCoprime_of_euclidGcd_one_wen_stmt :=
  DaoliKernelExport.bezoutCoprime_of_euclidGcd_one

theorem bezoutCoprime_of_euclidGcd_one_becoming_witness : bezoutCoprime_of_euclidGcd_one_becoming_stmt :=
  fun h => Becoming.Kernel.FiniteCounting.bezoutCoprime_of_euclidGcd_one h

theorem bezoutCoprime_of_euclidGcd_one_equiv :
    bezoutCoprime_of_euclidGcd_one_wen_stmt ↔ bezoutCoprime_of_euclidGcd_one_becoming_stmt := by
  constructor
  · intro h p q hGcd
    have hGcdD : DaoliKernelExport.DEq.{1} DaoliKernelExport.DNat
        (DaoliKernelExport.euclidGcd (DaoliKernelExport.dadd (dnOfNat p) (dnOfNat q)) (dnOfNat p) (dnOfNat q))
        (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero) := by
      apply (deq_iff_eq _ _).mpr
      apply natOfDn_inj
      rw [← dnOfNat_add p q]
      exact (natOfDn_euclidGcd (p + q) p q).trans hGcd
    exact (bezoutCoprime_dnOfNat_iff p q).mp (h (dnOfNat p) (dnOfNat q) hGcdD)
  · intro h p q hGcdD
    have hp := dnOfNat_natOfDn p
    have hq := dnOfNat_natOfDn q
    have hGcdNat : Becoming.Kernel.FiniteCounting.euclidGcd (natOfDn p + natOfDn q) (natOfDn p) (natOfDn q) = 1 := by
      have h1 := congrArg natOfDn ((deq_iff_eq _ _).mp hGcdD)
      rw [← hp, ← hq, ← dnOfNat_add (natOfDn p) (natOfDn q)] at h1
      exact (natOfDn_euclidGcd (natOfDn p + natOfDn q) (natOfDn p) (natOfDn q)).symm.trans h1
    have hCop := (bezoutCoprime_dnOfNat_iff (natOfDn p) (natOfDn q)).mpr (h hGcdNat)
    rw [hp, hq] at hCop
    exact hCop


-- 6. dvd_of_bezoutCoprime_mul

def dvd_of_bezoutCoprime_mul_wen_stmt : Prop :=
  ∀ (p q k : DaoliKernelExport.DNat),
    DaoliKernelExport.BezoutCoprime p q →
    DaoliKernelExport.Exists DaoliKernelExport.DNat
      (fun m => DaoliKernelExport.DEq.{1} DaoliKernelExport.DNat
        (DaoliKernelExport.mul k p) (DaoliKernelExport.mul m q)) →
    DaoliKernelExport.Exists DaoliKernelExport.DNat
      (fun c => DaoliKernelExport.DEq.{1} DaoliKernelExport.DNat
        k (DaoliKernelExport.mul c q))

def dvd_of_bezoutCoprime_mul_becoming_stmt : Prop :=
  ∀ {p q k : Nat}, Becoming.Kernel.FiniteCounting.BezoutCoprime p q →
    (∃ m, k * p = m * q) → ∃ c, k = c * q

theorem dvd_of_bezoutCoprime_mul_wen_witness : dvd_of_bezoutCoprime_mul_wen_stmt :=
  DaoliKernelExport.dvd_of_bezoutCoprime_mul

theorem dvd_of_bezoutCoprime_mul_becoming_witness : dvd_of_bezoutCoprime_mul_becoming_stmt :=
  fun h1 h2 => Becoming.Kernel.FiniteCounting.dvd_of_bezoutCoprime_mul h1 h2

theorem dvd_of_bezoutCoprime_mul_equiv :
    dvd_of_bezoutCoprime_mul_wen_stmt ↔ dvd_of_bezoutCoprime_mul_becoming_stmt := by
  constructor
  · intro h p q k hCop ⟨m, hm⟩
    have hDvdD : DaoliKernelExport.Exists DaoliKernelExport.DNat
        (fun x => DaoliKernelExport.DEq.{1} DaoliKernelExport.DNat
          (DaoliKernelExport.mul (dnOfNat k) (dnOfNat p))
          (DaoliKernelExport.mul x (dnOfNat q))) := by
      refine DaoliKernelExport.Exists.mk (dnOfNat m) ((deq_iff_eq _ _).mpr (natOfDn_inj ?_))
      calc natOfDn (DaoliKernelExport.mul (dnOfNat k) (dnOfNat p))
          = k * p := (natOfDn_mul _ _).trans (congr (congrArg (· * ·) (natOfDn_dnOfNat k)) (natOfDn_dnOfNat p))
        _ = m * q := hm
        _ = natOfDn (DaoliKernelExport.mul (dnOfNat m) (dnOfNat q)) :=
              ((natOfDn_mul _ _).trans (congr (congrArg (· * ·) (natOfDn_dnOfNat m)) (natOfDn_dnOfNat q))).symm
    have ⟨c, hc⟩ := (dexists_iff_exists _).mp
      (h (dnOfNat p) (dnOfNat q) (dnOfNat k) ((bezoutCoprime_dnOfNat_iff p q).mpr hCop) hDvdD)
    refine ⟨natOfDn c, ?_⟩
    have h1 := congrArg natOfDn ((deq_iff_eq _ _).mp hc)
    calc k = natOfDn (dnOfNat k) := (natOfDn_dnOfNat k).symm
      _ = natOfDn (DaoliKernelExport.mul c (dnOfNat q)) := h1
      _ = natOfDn c * q := (natOfDn_mul _ _).trans (congrArg (natOfDn c * ·) (natOfDn_dnOfNat q))
  · intro h p q k hCop hDvd
    have hp := dnOfNat_natOfDn p
    have hq := dnOfNat_natOfDn q
    have hk := dnOfNat_natOfDn k
    have hCopNat : Becoming.Kernel.FiniteCounting.BezoutCoprime (natOfDn p) (natOfDn q) :=
      (bezoutCoprime_dnOfNat_iff (natOfDn p) (natOfDn q)).mp (hp.symm ▸ hq.symm ▸ hCop)
    have ⟨m, hm⟩ := (dexists_iff_exists _).mp hDvd
    have hmNat : natOfDn k * natOfDn p = natOfDn m * natOfDn q :=
      (natOfDn_mul k p).symm.trans ((congrArg natOfDn ((deq_iff_eq _ _).mp hm)).trans (natOfDn_mul m q))
    have ⟨c, hc⟩ := h hCopNat ⟨natOfDn m, hmNat⟩
    refine DaoliKernelExport.Exists.mk (dnOfNat c) ((deq_iff_eq _ _).mpr (natOfDn_inj ?_))
    calc natOfDn k = c * natOfDn q := hc
      _ = natOfDn (dnOfNat c) * natOfDn q := congrArg (· * natOfDn q) (natOfDn_dnOfNat c).symm
      _ = natOfDn (DaoliKernelExport.mul (dnOfNat c) q) := (natOfDn_mul _ _).symm


-- 7. mod_mul_add_self

def mod_mul_add_self_wen_stmt : Prop :=
  ∀ (m : DaoliKernelExport.DNat),
    DaoliKernelExport.Lt DaoliKernelExport.DNat.zero m →
    ∀ (r k : DaoliKernelExport.DNat),
      DaoliKernelExport.DEq.{1} DaoliKernelExport.DNat
        (DaoliKernelExport.dmod (DaoliKernelExport.dadd (DaoliKernelExport.mul k m) r) m)
        (DaoliKernelExport.dmod r m)

def mod_mul_add_self_becoming_stmt : Prop :=
  ∀ {m : Nat}, 0 < m → ∀ (r k : Nat), (k * m + r) % m = r % m

theorem mod_mul_add_self_wen_witness : mod_mul_add_self_wen_stmt :=
  DaoliKernelExport.mod_mul_add_self

theorem mod_mul_add_self_becoming_witness : mod_mul_add_self_becoming_stmt :=
  fun hm r k => Becoming.Kernel.FiniteCounting.mod_mul_add_self hm r k

theorem mod_mul_add_self_equiv :
    mod_mul_add_self_wen_stmt ↔ mod_mul_add_self_becoming_stmt := by
  constructor
  · intro h m hm r k
    have hD := (deq_iff_eq _ _).mp
      (h (dnOfNat m) ((lt_dnOfNat_iff 0 m).mpr hm) (dnOfNat r) (dnOfNat k))
    have hL : natOfDn (DaoliKernelExport.dmod (DaoliKernelExport.dadd
        (DaoliKernelExport.mul (dnOfNat k) (dnOfNat m)) (dnOfNat r)) (dnOfNat m)) =
        (k * m + r) % m := by
      rw [← dnOfNat_mul k m, ← dnOfNat_add (k * m) r]
      exact natOfDn_dmod_dnOfNat hm
    exact (hL.symm.trans (congrArg natOfDn hD)).trans (natOfDn_dmod_dnOfNat hm)
  · intro h m hm r k
    have hmNat : 0 < natOfDn m := (lt_iff_natLt DaoliKernelExport.DNat.zero m).mp hm
    apply (deq_iff_eq _ _).mpr
    apply natOfDn_inj
    have h1 := natOfDn_dmod (n := DaoliKernelExport.dadd (DaoliKernelExport.mul k m) r) (m := m) hmNat
    have h2 := natOfDn_dmod (n := r) (m := m) hmNat
    rw [natOfDn_dadd, natOfDn_mul] at h1
    exact (h1.trans (h hmNat (natOfDn r) (natOfDn k))).trans h2.symm


-- 8. diff_eq_mul_of_mod_eq

def diff_eq_mul_of_mod_eq_wen_stmt : Prop :=
  ∀ (m a b : DaoliKernelExport.DNat),
    DaoliKernelExport.Lt DaoliKernelExport.DNat.zero m →
    DaoliKernelExport.Le a b →
    DaoliKernelExport.DEq.{1} DaoliKernelExport.DNat
      (DaoliKernelExport.dmod a m) (DaoliKernelExport.dmod b m) →
    DaoliKernelExport.Exists DaoliKernelExport.DNat
      (fun d => DaoliKernelExport.DEq.{1} DaoliKernelExport.DNat
        (DaoliKernelExport.sub b a) (DaoliKernelExport.mul d m))

def diff_eq_mul_of_mod_eq_becoming_stmt : Prop :=
  ∀ {m a b : Nat}, 0 < m → a ≤ b → a % m = b % m → ∃ d, b - a = d * m

theorem diff_eq_mul_of_mod_eq_wen_witness : diff_eq_mul_of_mod_eq_wen_stmt :=
  DaoliKernelExport.diff_eq_mul_of_mod_eq

theorem diff_eq_mul_of_mod_eq_becoming_witness : diff_eq_mul_of_mod_eq_becoming_stmt :=
  fun hm hle hmod => Becoming.Kernel.FiniteCounting.diff_eq_mul_of_mod_eq hm hle hmod

theorem diff_eq_mul_of_mod_eq_equiv :
    diff_eq_mul_of_mod_eq_wen_stmt ↔ diff_eq_mul_of_mod_eq_becoming_stmt := by
  constructor
  · intro h m a b hm hle hmod
    have hmodD : DaoliKernelExport.DEq.{1} DaoliKernelExport.DNat
        (DaoliKernelExport.dmod (dnOfNat a) (dnOfNat m))
        (DaoliKernelExport.dmod (dnOfNat b) (dnOfNat m)) :=
      (deq_iff_eq _ _).mpr (natOfDn_inj
        ((natOfDn_dmod_dnOfNat hm).trans (hmod.trans (natOfDn_dmod_dnOfNat hm).symm)))
    have ⟨d, hd⟩ := (dexists_iff_exists _).mp
      (h (dnOfNat m) (dnOfNat a) (dnOfNat b)
        ((lt_dnOfNat_iff 0 m).mpr hm) ((le_dnOfNat_iff a b).mpr hle) hmodD)
    refine ⟨natOfDn d, ?_⟩
    have h1 := congrArg natOfDn ((deq_iff_eq _ _).mp hd)
    calc b - a = natOfDn (DaoliKernelExport.sub (dnOfNat b) (dnOfNat a)) :=
          ((natOfDn_sub (dnOfNat b) (dnOfNat a)).trans
            (congr (congrArg (· - ·) (natOfDn_dnOfNat b)) (natOfDn_dnOfNat a))).symm
      _ = natOfDn (DaoliKernelExport.mul d (dnOfNat m)) := h1
      _ = natOfDn d * m := (natOfDn_mul d (dnOfNat m)).trans
            (congrArg (natOfDn d * ·) (natOfDn_dnOfNat m))
  · intro h m a b hm hle hmodD
    have hmNat : 0 < natOfDn m := (lt_iff_natLt DaoliKernelExport.DNat.zero m).mp hm
    have hleNat : natOfDn a ≤ natOfDn b := (le_iff_natLe a b).mp hle
    have hmodNat : natOfDn a % natOfDn m = natOfDn b % natOfDn m :=
      (natOfDn_dmod hmNat).symm.trans
        ((congrArg natOfDn ((deq_iff_eq _ _).mp hmodD)).trans (natOfDn_dmod hmNat))
    have ⟨d, hd⟩ := h hmNat hleNat hmodNat
    refine DaoliKernelExport.Exists.mk (dnOfNat d) ((deq_iff_eq _ _).mpr (natOfDn_inj ?_))
    calc natOfDn (DaoliKernelExport.sub b a)
        = natOfDn b - natOfDn a := natOfDn_sub b a
      _ = d * natOfDn m := hd
      _ = natOfDn (dnOfNat d) * natOfDn m := congrArg (· * natOfDn m) (natOfDn_dnOfNat d).symm
      _ = natOfDn (DaoliKernelExport.mul (dnOfNat d) m) := (natOfDn_mul _ _).symm


-- 9. sub_mul_nat

def sub_mul_nat_wen_stmt : Prop :=
  ∀ (a b : DaoliKernelExport.DNat),
    DaoliKernelExport.Le a b →
    ∀ (p : DaoliKernelExport.DNat),
      DaoliKernelExport.DEq.{1} DaoliKernelExport.DNat
        (DaoliKernelExport.sub (DaoliKernelExport.mul b p) (DaoliKernelExport.mul a p))
        (DaoliKernelExport.mul (DaoliKernelExport.sub b a) p)

def sub_mul_nat_becoming_stmt : Prop :=
  ∀ {a b : Nat}, a ≤ b → ∀ (p : Nat), b * p - a * p = (b - a) * p

theorem sub_mul_nat_wen_witness : sub_mul_nat_wen_stmt :=
  DaoliKernelExport.sub_mul_nat

theorem sub_mul_nat_becoming_witness : sub_mul_nat_becoming_stmt :=
  fun hle p => Becoming.Kernel.FiniteCounting.sub_mul_nat hle p

theorem sub_mul_nat_equiv :
    sub_mul_nat_wen_stmt ↔ sub_mul_nat_becoming_stmt := by
  constructor
  · intro h a b hle p
    have h1 := congrArg natOfDn
      ((deq_iff_eq _ _).mp (h (dnOfNat a) (dnOfNat b) ((le_dnOfNat_iff a b).mpr hle) (dnOfNat p)))
    rw [← dnOfNat_mul b p, ← dnOfNat_mul a p, ← dnOfNat_sub (b * p) (a * p),
        ← dnOfNat_sub b a, ← dnOfNat_mul (b - a) p, natOfDn_dnOfNat, natOfDn_dnOfNat] at h1
    exact h1
  · intro h a b hle p
    apply (deq_iff_eq _ _).mpr
    apply natOfDn_inj
    rw [natOfDn_sub, natOfDn_mul, natOfDn_mul, natOfDn_mul, natOfDn_sub]
    exact h ((le_iff_natLe a b).mp hle) (natOfDn p)


-- 10. coprime_phase_hit

def coprime_phase_hit_wen_stmt : Prop :=
  ∀ (p q : DaoliKernelExport.DNat),
    DaoliKernelExport.BezoutCoprime p q →
    ∀ (r₁ r₂ : DaoliKernelExport.DNat),
      DaoliKernelExport.Lt r₁ p →
      DaoliKernelExport.Lt r₂ q →
      DaoliKernelExport.DAnd
        (DaoliKernelExport.Exists DaoliKernelExport.DNat
          (fun t => DaoliKernelExport.DAnd (DaoliKernelExport.Lt t (DaoliKernelExport.mul p q))
            (DaoliKernelExport.DAnd
              (DaoliKernelExport.DEq.{1} DaoliKernelExport.DNat (DaoliKernelExport.dmod t p) r₁)
              (DaoliKernelExport.DEq.{1} DaoliKernelExport.DNat (DaoliKernelExport.dmod t q) r₂))))
        (∀ t₁ t₂,
          DaoliKernelExport.Lt t₁ (DaoliKernelExport.mul p q) →
          DaoliKernelExport.Lt t₂ (DaoliKernelExport.mul p q) →
          DaoliKernelExport.DEq.{1} DaoliKernelExport.DNat (DaoliKernelExport.dmod t₁ p) (DaoliKernelExport.dmod t₂ p) →
          DaoliKernelExport.DEq.{1} DaoliKernelExport.DNat (DaoliKernelExport.dmod t₁ q) (DaoliKernelExport.dmod t₂ q) →
          DaoliKernelExport.DEq.{1} DaoliKernelExport.DNat t₁ t₂)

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
  · intro h p q hCop r₁ r₂ hr₁ hr₂
    have hp : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le r₁) hr₁
    have hq : 0 < q := Nat.lt_of_le_of_lt (Nat.zero_le r₂) hr₂
    have hAnd := (dand_iff_and _ _).mp
      (h (dnOfNat p) (dnOfNat q) ((bezoutCoprime_dnOfNat_iff p q).mpr hCop)
        (dnOfNat r₁) (dnOfNat r₂) ((lt_dnOfNat_iff r₁ p).mpr hr₁) ((lt_dnOfNat_iff r₂ q).mpr hr₂))
    constructor
    · have ⟨t, htAnd⟩ := (dexists_iff_exists _).mp hAnd.1
      have ⟨htLt, htMods⟩ := (dand_iff_and _ _).mp htAnd
      have ⟨htm1, htm2⟩ := (dand_iff_and _ _).mp htMods
      refine ⟨natOfDn t, ?_, ?_, ?_⟩
      · have hLt1 := (lt_iff_natLt t (DaoliKernelExport.mul (dnOfNat p) (dnOfNat q))).mp htLt
        rw [natOfDn_mul, natOfDn_dnOfNat, natOfDn_dnOfNat] at hLt1
        exact hLt1
      · have hMod1 := congrArg natOfDn ((deq_iff_eq _ _).mp htm1)
        have hPm : natOfDn (dnOfNat p) = p := natOfDn_dnOfNat p
        rw [natOfDn_dmod (hPm.symm ▸ hp), hPm, natOfDn_dnOfNat] at hMod1
        exact hMod1
      · have hMod2 := congrArg natOfDn ((deq_iff_eq _ _).mp htm2)
        have hQm : natOfDn (dnOfNat q) = q := natOfDn_dnOfNat q
        rw [natOfDn_dmod (hQm.symm ▸ hq), hQm, natOfDn_dnOfNat] at hMod2
        exact hMod2
    · intro t₁ t₂ ht₁ ht₂ hmp hmq
      have ht₁D : DaoliKernelExport.Lt (dnOfNat t₁) (DaoliKernelExport.mul (dnOfNat p) (dnOfNat q)) := by
        rw [← dnOfNat_mul p q]
        exact (lt_dnOfNat_iff t₁ (p * q)).mpr ht₁
      have ht₂D : DaoliKernelExport.Lt (dnOfNat t₂) (DaoliKernelExport.mul (dnOfNat p) (dnOfNat q)) := by
        rw [← dnOfNat_mul p q]
        exact (lt_dnOfNat_iff t₂ (p * q)).mpr ht₂
      have hmpD : DaoliKernelExport.DEq.{1} DaoliKernelExport.DNat
          (DaoliKernelExport.dmod (dnOfNat t₁) (dnOfNat p))
          (DaoliKernelExport.dmod (dnOfNat t₂) (dnOfNat p)) :=
        (deq_iff_eq _ _).mpr (natOfDn_inj
          ((natOfDn_dmod_dnOfNat hp).trans (hmp.trans (natOfDn_dmod_dnOfNat hp).symm)))
      have hmqD : DaoliKernelExport.DEq.{1} DaoliKernelExport.DNat
          (DaoliKernelExport.dmod (dnOfNat t₁) (dnOfNat q))
          (DaoliKernelExport.dmod (dnOfNat t₂) (dnOfNat q)) :=
        (deq_iff_eq _ _).mpr (natOfDn_inj
          ((natOfDn_dmod_dnOfNat hq).trans (hmq.trans (natOfDn_dmod_dnOfNat hq).symm)))
      have hEq := congrArg natOfDn ((deq_iff_eq _ _).mp (hAnd.2 (dnOfNat t₁) (dnOfNat t₂) ht₁D ht₂D hmpD hmqD))
      rw [natOfDn_dnOfNat, natOfDn_dnOfNat] at hEq
      exact hEq
  · intro h p q hCop r₁ r₂ hr₁ hr₂
    have hr₁Nat : natOfDn r₁ < natOfDn p := (lt_iff_natLt r₁ p).mp hr₁
    have hr₂Nat : natOfDn r₂ < natOfDn q := (lt_iff_natLt r₂ q).mp hr₂
    have hpNat : 0 < natOfDn p := Nat.lt_of_le_of_lt (Nat.zero_le _) hr₁Nat
    have hqNat : 0 < natOfDn q := Nat.lt_of_le_of_lt (Nat.zero_le _) hr₂Nat
    have hp := dnOfNat_natOfDn p
    have hq := dnOfNat_natOfDn q
    have hCopNat : Becoming.Kernel.FiniteCounting.BezoutCoprime (natOfDn p) (natOfDn q) :=
      (bezoutCoprime_dnOfNat_iff (natOfDn p) (natOfDn q)).mp (hp.symm ▸ hq.symm ▸ hCop)
    obtain ⟨⟨t, htLt, htm1, htm2⟩, hUniq⟩ := h hCopNat hr₁Nat hr₂Nat
    apply (dand_iff_and _ _).mpr
    constructor
    · refine DaoliKernelExport.Exists.mk (dnOfNat t) (DaoliKernelExport.DAnd.conj ?_ (DaoliKernelExport.DAnd.conj ?_ ?_))
      · apply (lt_iff_natLt (dnOfNat t) (DaoliKernelExport.mul p q)).mpr
        rw [natOfDn_dnOfNat, natOfDn_mul]
        exact htLt
      · apply (deq_iff_eq _ _).mpr
        apply natOfDn_inj
        rw [natOfDn_dmod hpNat, natOfDn_dnOfNat]
        exact htm1
      · apply (deq_iff_eq _ _).mpr
        apply natOfDn_inj
        rw [natOfDn_dmod hqNat, natOfDn_dnOfNat]
        exact htm2
    · intro t₁ t₂ ht₁ ht₂ hmp hmq
      have ht₁Nat : natOfDn t₁ < natOfDn p * natOfDn q := by
        have hLt := (lt_iff_natLt t₁ (DaoliKernelExport.mul p q)).mp ht₁
        rw [natOfDn_mul] at hLt
        exact hLt
      have ht₂Nat : natOfDn t₂ < natOfDn p * natOfDn q := by
        have hLt := (lt_iff_natLt t₂ (DaoliKernelExport.mul p q)).mp ht₂
        rw [natOfDn_mul] at hLt
        exact hLt
      have hmpNat : natOfDn t₁ % natOfDn p = natOfDn t₂ % natOfDn p :=
        (natOfDn_dmod hpNat).symm.trans ((congrArg natOfDn ((deq_iff_eq _ _).mp hmp)).trans (natOfDn_dmod hpNat))
      have hmqNat : natOfDn t₁ % natOfDn q = natOfDn t₂ % natOfDn q :=
        (natOfDn_dmod hqNat).symm.trans ((congrArg natOfDn ((deq_iff_eq _ _).mp hmq)).trans (natOfDn_dmod hqNat))
      exact (deq_iff_eq _ _).mpr (natOfDn_inj (hUniq (natOfDn t₁) (natOfDn t₂) ht₁Nat ht₂Nat hmpNat hmqNat))


/-! ## `#print axioms` checks (all 10 theorems = 30 declarations, 0 axioms) -/

#print axioms shiftRemoving_of_lt_wen_witness
#print axioms shiftRemoving_of_lt_becoming_witness
#print axioms shiftRemoving_of_lt_equiv
#print axioms shiftRemoving_of_ge_wen_witness
#print axioms shiftRemoving_of_ge_becoming_witness
#print axioms shiftRemoving_of_ge_equiv
#print axioms surjective_of_inj_on_lt_wen_witness
#print axioms surjective_of_inj_on_lt_becoming_witness
#print axioms surjective_of_inj_on_lt_equiv
#print axioms bezout_euclidGcd_wen_witness
#print axioms bezout_euclidGcd_becoming_witness
#print axioms bezout_euclidGcd_equiv
#print axioms bezoutCoprime_of_euclidGcd_one_wen_witness
#print axioms bezoutCoprime_of_euclidGcd_one_becoming_witness
#print axioms bezoutCoprime_of_euclidGcd_one_equiv
#print axioms dvd_of_bezoutCoprime_mul_wen_witness
#print axioms dvd_of_bezoutCoprime_mul_becoming_witness
#print axioms dvd_of_bezoutCoprime_mul_equiv
#print axioms mod_mul_add_self_wen_witness
#print axioms mod_mul_add_self_becoming_witness
#print axioms mod_mul_add_self_equiv
#print axioms diff_eq_mul_of_mod_eq_wen_witness
#print axioms diff_eq_mul_of_mod_eq_becoming_witness
#print axioms diff_eq_mul_of_mod_eq_equiv
#print axioms sub_mul_nat_wen_witness
#print axioms sub_mul_nat_becoming_witness
#print axioms sub_mul_nat_equiv
#print axioms coprime_phase_hit_wen_witness
#print axioms coprime_phase_hit_becoming_witness
#print axioms coprime_phase_hit_equiv

end WenEquivalence.FiniteCountingLower
