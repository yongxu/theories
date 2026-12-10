import Becoming.EvaluativeIndependence
import WenExport.EvaluativeIndependenceUpperExport

set_option autoImplicit false

namespace WenEquivalence.EvaluativeIndependence

universe u v w

/-! ## Pure `Init` bridges between `DaoliKernelExport` and `Becoming.EvaluativeIndependence` -/

def dbOfBool : Bool → DaoliKernelExport.DBool
  | false => DaoliKernelExport.DBool.bfalse
  | true => DaoliKernelExport.DBool.btrue

def boolOfDb : DaoliKernelExport.DBool → Bool
  | DaoliKernelExport.DBool.bfalse => false
  | DaoliKernelExport.DBool.btrue => true

theorem dbOfBool_boolOfDb (b : DaoliKernelExport.DBool) : dbOfBool (boolOfDb b) = b := by
  cases b <;> rfl

theorem boolOfDb_dbOfBool (b : Bool) : boolOfDb (dbOfBool b) = b := by
  cases b <;> rfl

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

theorem natOfDn_mul : ∀ (a b : DaoliKernelExport.DNat),
    natOfDn (DaoliKernelExport.mul a b) = natOfDn a * natOfDn b
  | DaoliKernelExport.DNat.zero, b => (Nat.zero_mul (natOfDn b)).symm
  | DaoliKernelExport.DNat.succ a, b =>
    (natOfDn_dadd (DaoliKernelExport.mul a b) b).trans
      ((congrArg (· + natOfDn b) (natOfDn_mul a b)).trans
        (Nat.succ_mul (natOfDn a) (natOfDn b)).symm)

theorem congrArg2 {α : Type u} {β : Type v} {γ : Type w} (f : α → β → γ)
    {a₁ a₂ : α} {b₁ b₂ : β} (ha : a₁ = a₂) (hb : b₁ = b₂) : f a₁ b₁ = f a₂ b₂ :=
  ha ▸ hb ▸ rfl

theorem deq_iff_eq {A : Type u} (a b : A) : DaoliKernelExport.DEq.{u + 1} A a b ↔ a = b :=
  ⟨fun h => @DaoliKernelExport.DEq.rec.{0, u + 1} A a (fun c _ => a = c) rfl b h,
   fun h => by subst h; exact DaoliKernelExport.DEq.refl⟩

theorem dand_iff_and (A B : Prop) : DaoliKernelExport.DAnd A B ↔ A ∧ B :=
  ⟨fun h => ⟨DaoliKernelExport.fstP A B h, DaoliKernelExport.sndP A B h⟩,
   fun ⟨a, b⟩ => DaoliKernelExport.DAnd.conj a b⟩

theorem dand_imp_iff_iff {A B : Prop} : DaoliKernelExport.DAnd (A → B) (B → A) ↔ (A ↔ B) :=
  ⟨fun h => ⟨DaoliKernelExport.fstP _ _ h, DaoliKernelExport.sndP _ _ h⟩,
   fun h => DaoliKernelExport.DAnd.conj h.1 h.2⟩

theorem dor_iff_or (A B : Prop) : DaoliKernelExport.DOr A B ↔ A ∨ B :=
  ⟨fun h => @DaoliKernelExport.DOr.rec A B (fun _ => A ∨ B) Or.inl Or.inr h,
   fun h => match h with
     | Or.inl a => DaoliKernelExport.DOr.inl a
     | Or.inr b => DaoliKernelExport.DOr.inr b⟩

theorem dnot_iff_not (A : Prop) : (A → DaoliKernelExport.DFalse) ↔ ¬ A :=
  ⟨fun h a => DaoliKernelExport.DFalse.rec (fun _ => False) (h a),
   fun h a => False.elim (h a)⟩

theorem dexists_iff_exists {α : Type u} (P : α → Prop) :
    DaoliKernelExport.Exists.{u + 1} α P ↔ ∃ x : α, P x :=
  ⟨fun h => @DaoliKernelExport.Exists.rec.{u + 1} α P (fun _ => ∃ x : α, P x)
      (fun w hw => ⟨w, hw⟩) h,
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

theorem rivalPredicate_iff {I : Type u} (P : I → Prop) :
    DaoliKernelExport.RivalPredicate.{u} I P ↔
      Becoming.EvaluativeIndependence.RivalPredicate P := by
  constructor
  · intro h
    have ⟨R, hAnd⟩ := (dexists_iff_exists _).mp h
    have ⟨hEqv, hEx⟩ := (dand_iff_and _ _).mp hAnd
    have ⟨i, hi⟩ := (dexists_iff_exists _).mp hEx
    exact ⟨R, fun j => dand_imp_iff_iff.mp (hEqv j), i, (dnot_iff_not _).mp hi⟩
  · intro ⟨R, hEqv, i, hi⟩
    refine DaoliKernelExport.Exists.mk R (DaoliKernelExport.DAnd.conj ?_ ?_)
    · intro j
      exact dand_imp_iff_iff.mpr (hEqv j)
    · exact DaoliKernelExport.Exists.mk i ((dnot_iff_not _).mpr hi)

def wNat {Pos : Type u} {F : Type v}
    (w0 : Pos → DaoliKernelExport.DNat → F → DaoliKernelExport.DNat) : Pos → Nat → F → Nat :=
  fun p t f => natOfDn (w0 p (dnOfNat t) f)

def wDn {Pos : Type u} {F : Type v}
    (w0 : Pos → Nat → F → Nat) : Pos → DaoliKernelExport.DNat → F → DaoliKernelExport.DNat :=
  fun p t f => dnOfNat (w0 p (natOfDn t) f)

theorem positiveWeight_wDn_iff {Pos : Type u} {F : Type v} (w0 : Pos → Nat → F → Nat) :
    DaoliKernelExport.PositiveWeight.{u, v} Pos F (wDn w0) ↔
      Becoming.EvaluativeIndependence.PositiveWeight w0 :=
  ⟨fun h p t f => (lt_dnOfNat_iff 0 (w0 p t f)).mp
     (Eq.subst (motive := fun k => DaoliKernelExport.Lt DaoliKernelExport.DNat.zero (dnOfNat (w0 p k f)))
       (natOfDn_dnOfNat t) (h p (dnOfNat t) f)),
   fun h p t f => (lt_dnOfNat_iff 0 (w0 p (natOfDn t) f)).mpr (h p (natOfDn t) f)⟩

theorem positiveWeight_wNat_iff {Pos : Type u} {F : Type v}
    (w0 : Pos → DaoliKernelExport.DNat → F → DaoliKernelExport.DNat) :
    Becoming.EvaluativeIndependence.PositiveWeight (wNat w0) ↔
      DaoliKernelExport.PositiveWeight.{u, v} Pos F w0 :=
  ⟨fun h p t f => (lt_iff_natLt DaoliKernelExport.DNat.zero (w0 p t f)).mpr
     (Eq.subst (motive := fun k => 0 < natOfDn (w0 p k f)) (dnOfNat_natOfDn t) (h p (natOfDn t) f)),
   fun h p t f => (lt_iff_natLt DaoliKernelExport.DNat.zero (w0 p (dnOfNat t) f)).mp
     (h p (dnOfNat t) f)⟩

theorem windowSum_wDn_eq {Pos : Type u} {F : Type v}
    (w0 : Pos → Nat → F → Nat) (p : Pos) (f : F) (start : Nat) :
    ∀ k : Nat,
      natOfDn (DaoliKernelExport.windowSum.{u, v} Pos F (wDn w0) p f (dnOfNat start) (dnOfNat k)) =
        Becoming.EvaluativeIndependence.windowSum w0 p f start k
  | 0 => rfl
  | k + 1 =>
    have hAdd : natOfDn (DaoliKernelExport.dadd (dnOfNat start) (dnOfNat k)) = start + k :=
      (congrArg natOfDn (dnOfNat_add start k).symm).trans (natOfDn_dnOfNat (start + k))
    (natOfDn_dadd _ _).trans
      ((congrArg (· + natOfDn (DaoliKernelExport.windowSum.{u, v} Pos F (wDn w0) p f (dnOfNat start) (dnOfNat k)))
         ((natOfDn_dnOfNat _).trans (congrArg (fun s => w0 p s f) hAdd))).trans
       (congrArg (w0 p (start + k) f + ·) (windowSum_wDn_eq w0 p f start k)))

theorem windowSum_wNat_eq {Pos : Type u} {F : Type v}
    (w0 : Pos → DaoliKernelExport.DNat → F → DaoliKernelExport.DNat)
    (p : Pos) (f : F) (start : DaoliKernelExport.DNat) :
    ∀ k : DaoliKernelExport.DNat,
      Becoming.EvaluativeIndependence.windowSum (wNat w0) p f (natOfDn start) (natOfDn k) =
        natOfDn (DaoliKernelExport.windowSum.{u, v} Pos F w0 p f start k)
  | DaoliKernelExport.DNat.zero => rfl
  | DaoliKernelExport.DNat.succ k =>
    have hAdd : dnOfNat (natOfDn start + natOfDn k) = DaoliKernelExport.dadd start k :=
      (dnOfNat_add (natOfDn start) (natOfDn k)).trans
        ((congrArg (fun a => DaoliKernelExport.dadd a (dnOfNat (natOfDn k))) (dnOfNat_natOfDn start)).trans
          (congrArg (DaoliKernelExport.dadd start) (dnOfNat_natOfDn k)))
    (congrArg (fun a => natOfDn (w0 p a f) +
        Becoming.EvaluativeIndependence.windowSum (wNat w0) p f (natOfDn start) (natOfDn k)) hAdd).trans
      ((congrArg (natOfDn (w0 p (DaoliKernelExport.dadd start k) f) + ·)
         (windowSum_wNat_eq w0 p f start k)).trans
       (natOfDn_dadd _ _).symm)

theorem horizonDominated_wDn_iff {Pos : Type u} {F : Type v}
    (w0 : Pos → Nat → F → Nat) (T K : Nat) :
    DaoliKernelExport.HorizonDominated.{u, v} Pos F (wDn w0) (dnOfNat T) (dnOfNat K) ↔
      Becoming.EvaluativeIndependence.HorizonDominated w0 T K := by
  constructor
  · intro h p f t hLt
    have h1 := (lt_iff_natLt _ _).mp
      (h p f (dnOfNat t) ((lt_dnOfNat_iff T t).mpr hLt))
    have hL : natOfDn (DaoliKernelExport.mul (dnOfNat K) (wDn w0 p (dnOfNat t) f)) = K * w0 p t f :=
      (natOfDn_mul _ _).trans
        ((congrArg (· * natOfDn (dnOfNat (w0 p (natOfDn (dnOfNat t)) f))) (natOfDn_dnOfNat K)).trans
          (congrArg (K * ·) ((natOfDn_dnOfNat _).trans (congrArg (fun x => w0 p x f) (natOfDn_dnOfNat t)))))
    have hR : natOfDn (wDn w0 p DaoliKernelExport.DNat.zero f) = w0 p 0 f := natOfDn_dnOfNat _
    exact Eq.subst (motive := (· < w0 p 0 f)) hL (Eq.subst (motive := (_ < ·)) hR h1)
  · intro h p f t hLt
    have h1 := h p f (natOfDn t)
      (Eq.subst (motive := (· < natOfDn t)) (natOfDn_dnOfNat T) ((lt_iff_natLt (dnOfNat T) t).mp hLt))
    have hL : natOfDn (DaoliKernelExport.mul (dnOfNat K) (wDn w0 p t f)) = K * w0 p (natOfDn t) f :=
      (natOfDn_mul _ _).trans
        ((congrArg (· * natOfDn (dnOfNat (w0 p (natOfDn t) f))) (natOfDn_dnOfNat K)).trans
          (congrArg (K * ·) (natOfDn_dnOfNat _)))
    have hR : natOfDn (wDn w0 p DaoliKernelExport.DNat.zero f) = w0 p 0 f := natOfDn_dnOfNat _
    exact (lt_iff_natLt _ _).mpr
      (Eq.subst (motive := (· < natOfDn (wDn w0 p DaoliKernelExport.DNat.zero f))) hL.symm
        (Eq.subst (motive := (K * w0 p (natOfDn t) f < ·)) hR.symm h1))

theorem horizonDominated_wNat_iff {Pos : Type u} {F : Type v}
    (w0 : Pos → DaoliKernelExport.DNat → F → DaoliKernelExport.DNat)
    (T K : DaoliKernelExport.DNat) :
    Becoming.EvaluativeIndependence.HorizonDominated (wNat w0) (natOfDn T) (natOfDn K) ↔
      DaoliKernelExport.HorizonDominated.{u, v} Pos F w0 T K := by
  constructor
  · intro h p f t hLt
    have h1 := h p f (natOfDn t) ((lt_iff_natLt T t).mp hLt)
    have hL : natOfDn K * natOfDn (w0 p (dnOfNat (natOfDn t)) f) = natOfDn (DaoliKernelExport.mul K (w0 p t f)) :=
      (congrArg (fun a => natOfDn K * natOfDn (w0 p a f)) (dnOfNat_natOfDn t)).trans (natOfDn_mul K (w0 p t f)).symm
    exact (lt_iff_natLt _ _).mpr (Eq.subst (motive := (· < natOfDn (w0 p DaoliKernelExport.DNat.zero f))) hL h1)
  · intro h p f t hLt
    have h1 := (lt_iff_natLt _ _).mp
      (h p f (dnOfNat t)
        ((lt_iff_natLt T (dnOfNat t)).mpr
          (Eq.subst (motive := (natOfDn T < ·)) (natOfDn_dnOfNat t).symm hLt)))
    exact Eq.subst (motive := (· < natOfDn (w0 p DaoliKernelExport.DNat.zero f))) (natOfDn_mul K (w0 p (dnOfNat t) f)) h1

theorem windowDominated_wDn_iff {Pos : Type u} {F : Type v}
    (w0 : Pos → Nat → F → Nat) (T N K : Nat) :
    DaoliKernelExport.WindowDominated.{u, v} Pos F (wDn w0) (dnOfNat T) (dnOfNat N) (dnOfNat K) ↔
      Becoming.EvaluativeIndependence.WindowDominated w0 T N K := by
  have hT1 : DaoliKernelExport.dadd (dnOfNat T) (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero) =
      dnOfNat (T + 1) := (dnOfNat_add T 1).symm
  constructor
  · intro h p f
    have h1 := (lt_iff_natLt _ _).mp (h p f)
    have hL : natOfDn (DaoliKernelExport.mul (dnOfNat K)
        (DaoliKernelExport.windowSum.{u, v} Pos F (wDn w0) p f
          (DaoliKernelExport.dadd (dnOfNat T) (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero))
          (dnOfNat N))) =
        K * Becoming.EvaluativeIndependence.windowSum w0 p f (T + 1) N :=
      (natOfDn_mul _ _).trans
        ((congrArg (· * _) (natOfDn_dnOfNat K)).trans
          (congrArg (K * ·)
            ((congrArg (fun s => natOfDn (DaoliKernelExport.windowSum.{u, v} Pos F (wDn w0) p f s (dnOfNat N))) hT1).trans
              (windowSum_wDn_eq w0 p f (T + 1) N))))
    exact Eq.subst (motive := (· < w0 p 0 f)) hL
      (Eq.subst (motive := (_ < ·)) (natOfDn_dnOfNat (w0 p 0 f)) h1)
  · intro h p f
    have h1 := h p f
    have hL : natOfDn (DaoliKernelExport.mul (dnOfNat K)
        (DaoliKernelExport.windowSum.{u, v} Pos F (wDn w0) p f
          (DaoliKernelExport.dadd (dnOfNat T) (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero))
          (dnOfNat N))) =
        K * Becoming.EvaluativeIndependence.windowSum w0 p f (T + 1) N :=
      (natOfDn_mul _ _).trans
        ((congrArg (· * _) (natOfDn_dnOfNat K)).trans
          (congrArg (K * ·)
            ((congrArg (fun s => natOfDn (DaoliKernelExport.windowSum.{u, v} Pos F (wDn w0) p f s (dnOfNat N))) hT1).trans
              (windowSum_wDn_eq w0 p f (T + 1) N))))
    exact (lt_iff_natLt _ _).mpr
      (Eq.subst (motive := (· < natOfDn (dnOfNat (w0 p 0 f)))) hL.symm
        (Eq.subst (motive := (_ < ·)) (natOfDn_dnOfNat (w0 p 0 f)).symm h1))

theorem windowDominated_wNat_iff {Pos : Type u} {F : Type v}
    (w0 : Pos → DaoliKernelExport.DNat → F → DaoliKernelExport.DNat)
    (T N K : DaoliKernelExport.DNat) :
    Becoming.EvaluativeIndependence.WindowDominated (wNat w0) (natOfDn T) (natOfDn N) (natOfDn K) ↔
      DaoliKernelExport.WindowDominated.{u, v} Pos F w0 T N K := by
  have hT1 : natOfDn T + 1 = natOfDn (DaoliKernelExport.dadd T (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero)) :=
    (congrArg (natOfDn T + ·) rfl).trans (natOfDn_dadd T (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero)).symm
  constructor
  · intro h p f
    have h1 := h p f
    have hSum : Becoming.EvaluativeIndependence.windowSum (wNat w0) p f (natOfDn T + 1) (natOfDn N) =
        natOfDn (DaoliKernelExport.windowSum.{u, v} Pos F w0 p f
          (DaoliKernelExport.dadd T (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero)) N) :=
      (congrArg (fun s => Becoming.EvaluativeIndependence.windowSum (wNat w0) p f s (natOfDn N)) hT1).trans
        (windowSum_wNat_eq w0 p f _ N)
    exact (lt_iff_natLt _ _).mpr
      (Eq.subst (motive := (· < natOfDn (w0 p DaoliKernelExport.DNat.zero f)))
        ((congrArg (natOfDn K * ·) hSum).trans (natOfDn_mul K _).symm) h1)
  · intro h p f
    have h1 := (lt_iff_natLt _ _).mp (h p f)
    have hSum : Becoming.EvaluativeIndependence.windowSum (wNat w0) p f (natOfDn T + 1) (natOfDn N) =
        natOfDn (DaoliKernelExport.windowSum.{u, v} Pos F w0 p f
          (DaoliKernelExport.dadd T (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero)) N) :=
      (congrArg (fun s => Becoming.EvaluativeIndependence.windowSum (wNat w0) p f s (natOfDn N)) hT1).trans
        (windowSum_wNat_eq w0 p f _ N)
    exact Eq.subst (motive := (· < natOfDn (w0 p DaoliKernelExport.DNat.zero f)))
      ((natOfDn_mul K _).trans (congrArg (natOfDn K * ·) hSum.symm)) h1

theorem nonMyopic_wDn_iff {Pos : Type u} {F : Type v}
    (w0 : Pos → Nat → F → Nat) (T K : Nat) :
    DaoliKernelExport.NonMyopic.{u, v} Pos F (wDn w0) (dnOfNat T) (dnOfNat K) ↔
      Becoming.EvaluativeIndependence.NonMyopic w0 T K :=
  ⟨fun h hDom => (dnot_iff_not _).mp h ((horizonDominated_wDn_iff w0 T K).mpr hDom),
   fun h hDom => (dnot_iff_not _).mpr h ((horizonDominated_wDn_iff w0 T K).mp hDom)⟩

theorem nonMyopic_wNat_iff {Pos : Type u} {F : Type v}
    (w0 : Pos → DaoliKernelExport.DNat → F → DaoliKernelExport.DNat)
    (T K : DaoliKernelExport.DNat) :
    Becoming.EvaluativeIndependence.NonMyopic (wNat w0) (natOfDn T) (natOfDn K) ↔
      DaoliKernelExport.NonMyopic.{u, v} Pos F w0 T K :=
  ⟨fun h hDom => False.elim (h ((horizonDominated_wNat_iff w0 T K).mpr hDom)),
   fun h hDom => (dnot_iff_not _).mp h ((horizonDominated_wNat_iff w0 T K).mp hDom)⟩

theorem nonWindowMyopic_wDn_iff {Pos : Type u} {F : Type v}
    (w0 : Pos → Nat → F → Nat) (T N K : Nat) :
    DaoliKernelExport.NonWindowMyopic.{u, v} Pos F (wDn w0) (dnOfNat T) (dnOfNat N) (dnOfNat K) ↔
      Becoming.EvaluativeIndependence.NonWindowMyopic w0 T N K :=
  ⟨fun h hDom => (dnot_iff_not _).mp h ((windowDominated_wDn_iff w0 T N K).mpr hDom),
   fun h hDom => (dnot_iff_not _).mpr h ((windowDominated_wDn_iff w0 T N K).mp hDom)⟩

theorem nonWindowMyopic_wNat_iff {Pos : Type u} {F : Type v}
    (w0 : Pos → DaoliKernelExport.DNat → F → DaoliKernelExport.DNat)
    (T N K : DaoliKernelExport.DNat) :
    Becoming.EvaluativeIndependence.NonWindowMyopic (wNat w0) (natOfDn T) (natOfDn N) (natOfDn K) ↔
      DaoliKernelExport.NonWindowMyopic.{u, v} Pos F w0 T N K :=
  ⟨fun h hDom => False.elim (h ((windowDominated_wNat_iff w0 T N K).mpr hDom)),
   fun h hDom => (dnot_iff_not _).mp h ((windowDominated_wNat_iff w0 T N K).mp hDom)⟩

theorem myopicWeight_nat_pt {Pos : Type u} {F : Type v}
    (peak : DaoliKernelExport.DNat) (p : Pos) (t : Nat) (f : F) :
    natOfDn (DaoliKernelExport.myopicPositiveWeightOf.{u, v} Pos F peak p (dnOfNat t) f) =
      Becoming.EvaluativeIndependence.myopicPositiveWeightOf (Pos := Pos) (F := F) (natOfDn peak) p t f :=
  match t with
  | 0 => rfl
  | _ + 1 => rfl

theorem myopicWeight_dn_pt {Pos : Type u} {F : Type v}
    (peak : Nat) (p : Pos) (t : DaoliKernelExport.DNat) (f : F) :
    dnOfNat (Becoming.EvaluativeIndependence.myopicPositiveWeightOf (Pos := Pos) (F := F) peak p (natOfDn t) f) =
      DaoliKernelExport.myopicPositiveWeightOf.{u, v} Pos F (dnOfNat peak) p t f :=
  match t with
  | DaoliKernelExport.DNat.zero => rfl
  | DaoliKernelExport.DNat.succ _ => rfl

def dPairOfPair (a : Becoming.EvaluativeIndependence.TwoOutcomePair) :
    DaoliKernelExport.TwoOutcomePair :=
  DaoliKernelExport.TwoOutcomePair.mk (dnOfNat a.first) (dnOfNat a.second)

def pairOfDPair : DaoliKernelExport.TwoOutcomePair →
    Becoming.EvaluativeIndependence.TwoOutcomePair
  | DaoliKernelExport.TwoOutcomePair.mk f s => ⟨natOfDn f, natOfDn s⟩

theorem pairOfDPair_dPairOfPair (a : Becoming.EvaluativeIndependence.TwoOutcomePair) :
    pairOfDPair (dPairOfPair a) = a := by
  cases a with
  | mk f s =>
    exact congrArg2 Becoming.EvaluativeIndependence.TwoOutcomePair.mk
      (natOfDn_dnOfNat f) (natOfDn_dnOfNat s)

theorem dPairOfPair_pairOfDPair (a : DaoliKernelExport.TwoOutcomePair) :
    dPairOfPair (pairOfDPair a) = a := by
  cases a with
  | mk f s =>
    exact congrArg2 DaoliKernelExport.TwoOutcomePair.mk
      (dnOfNat_natOfDn f) (dnOfNat_natOfDn s)

theorem natLe_true_of_le : ∀ {a b : DaoliKernelExport.DNat},
    natOfDn a ≤ natOfDn b → DaoliKernelExport.natLe a b = DaoliKernelExport.DBool.btrue
  | DaoliKernelExport.DNat.zero, _, _ => rfl
  | DaoliKernelExport.DNat.succ _, DaoliKernelExport.DNat.zero, h =>
    absurd h (Nat.not_succ_le_zero _)
  | DaoliKernelExport.DNat.succ a, DaoliKernelExport.DNat.succ b, h =>
    @natLe_true_of_le a b (Nat.le_of_succ_le_succ h)

theorem le_of_natLe_true : ∀ {a b : DaoliKernelExport.DNat},
    DaoliKernelExport.natLe a b = DaoliKernelExport.DBool.btrue → natOfDn a ≤ natOfDn b
  | DaoliKernelExport.DNat.zero, _, _ => Nat.zero_le _
  | DaoliKernelExport.DNat.succ _, DaoliKernelExport.DNat.zero, h => nomatch h
  | DaoliKernelExport.DNat.succ _, DaoliKernelExport.DNat.succ _, h =>
    Nat.succ_le_succ (le_of_natLe_true h)

theorem natOfDn_pairMin (a : DaoliKernelExport.TwoOutcomePair) :
    natOfDn (DaoliKernelExport.pairMin a) =
      Becoming.EvaluativeIndependence.pairMin (pairOfDPair a) := by
  cases a with
  | mk f s =>
    unfold DaoliKernelExport.pairMin Becoming.EvaluativeIndependence.pairMin pairOfDPair
      DaoliKernelExport.TwoOutcomePair.first DaoliKernelExport.TwoOutcomePair.second
    dsimp only
    cases hB : DaoliKernelExport.natLe f s with
    | btrue =>
      dsimp only [DaoliKernelExport.condN]
      exact (if_pos (le_of_natLe_true hB)).symm
    | bfalse =>
      dsimp only [DaoliKernelExport.condN]
      have hNot : ¬ natOfDn f ≤ natOfDn s := fun hLe =>
        nomatch (natLe_true_of_le hLe).symm.trans hB
      exact (if_neg hNot).symm

theorem natOfDn_pairMax (a : DaoliKernelExport.TwoOutcomePair) :
    natOfDn (DaoliKernelExport.pairMax a) =
      Becoming.EvaluativeIndependence.pairMax (pairOfDPair a) := by
  cases a with
  | mk f s =>
    unfold DaoliKernelExport.pairMax Becoming.EvaluativeIndependence.pairMax pairOfDPair
      DaoliKernelExport.TwoOutcomePair.first DaoliKernelExport.TwoOutcomePair.second
    dsimp only
    cases hB : DaoliKernelExport.natLe f s with
    | btrue =>
      dsimp only [DaoliKernelExport.condN]
      exact (if_pos (le_of_natLe_true hB)).symm
    | bfalse =>
      dsimp only [DaoliKernelExport.condN]
      have hNot : ¬ natOfDn f ≤ natOfDn s := fun hLe =>
        nomatch (natLe_true_of_le hLe).symm.trans hB
      exact (if_neg hNot).symm

theorem pairMin_dPairOfPair (a : Becoming.EvaluativeIndependence.TwoOutcomePair) :
    natOfDn (DaoliKernelExport.pairMin (dPairOfPair a)) =
      Becoming.EvaluativeIndependence.pairMin a :=
  (natOfDn_pairMin (dPairOfPair a)).trans
    (congrArg Becoming.EvaluativeIndependence.pairMin (pairOfDPair_dPairOfPair a))

theorem pairMax_dPairOfPair (a : Becoming.EvaluativeIndependence.TwoOutcomePair) :
    natOfDn (DaoliKernelExport.pairMax (dPairOfPair a)) =
      Becoming.EvaluativeIndependence.pairMax a :=
  (natOfDn_pairMax (dPairOfPair a)).trans
    (congrArg Becoming.EvaluativeIndependence.pairMax (pairOfDPair_dPairOfPair a))

theorem swap_dPairOfPair (a : Becoming.EvaluativeIndependence.TwoOutcomePair) :
    DaoliKernelExport.TwoOutcomePair.swap (dPairOfPair a) = dPairOfPair a.swap :=
  rfl

theorem swap_pairOfDPair (a : DaoliKernelExport.TwoOutcomePair) :
    (pairOfDPair a).swap = pairOfDPair (DaoliKernelExport.TwoOutcomePair.swap a) :=
  rfl

def dTriVar : Becoming.EvaluativeIndependence.TriVar → DaoliKernelExport.TriVar
  | Becoming.EvaluativeIndependence.TriVar.v0 => DaoliKernelExport.TriVar.v0
  | Becoming.EvaluativeIndependence.TriVar.v1 => DaoliKernelExport.TriVar.v1
  | Becoming.EvaluativeIndependence.TriVar.v2 => DaoliKernelExport.TriVar.v2

def triVarOfD : DaoliKernelExport.TriVar → Becoming.EvaluativeIndependence.TriVar
  | DaoliKernelExport.TriVar.v0 => Becoming.EvaluativeIndependence.TriVar.v0
  | DaoliKernelExport.TriVar.v1 => Becoming.EvaluativeIndependence.TriVar.v1
  | DaoliKernelExport.TriVar.v2 => Becoming.EvaluativeIndependence.TriVar.v2

theorem triVarOfD_dTriVar (x : Becoming.EvaluativeIndependence.TriVar) :
    triVarOfD (dTriVar x) = x := by
  cases x <;> rfl

theorem dTriVar_triVarOfD (x : DaoliKernelExport.TriVar) :
    dTriVar (triVarOfD x) = x := by
  cases x <;> rfl

def dCtx : Becoming.EvaluativeIndependence.TriangleContext → DaoliKernelExport.TriangleContext
  | Becoming.EvaluativeIndependence.TriangleContext.c01 => DaoliKernelExport.TriangleContext.c01
  | Becoming.EvaluativeIndependence.TriangleContext.c12 => DaoliKernelExport.TriangleContext.c12
  | Becoming.EvaluativeIndependence.TriangleContext.c20 => DaoliKernelExport.TriangleContext.c20

def ctxOfD : DaoliKernelExport.TriangleContext → Becoming.EvaluativeIndependence.TriangleContext
  | DaoliKernelExport.TriangleContext.c01 => Becoming.EvaluativeIndependence.TriangleContext.c01
  | DaoliKernelExport.TriangleContext.c12 => Becoming.EvaluativeIndependence.TriangleContext.c12
  | DaoliKernelExport.TriangleContext.c20 => Becoming.EvaluativeIndependence.TriangleContext.c20

theorem ctxOfD_dCtx (c : Becoming.EvaluativeIndependence.TriangleContext) :
    ctxOfD (dCtx c) = c := by
  cases c <;> rfl

theorem dCtx_ctxOfD (c : DaoliKernelExport.TriangleContext) :
    dCtx (ctxOfD c) = c := by
  cases c <;> rfl

theorem localContextValid_d_iff (c : Becoming.EvaluativeIndependence.TriangleContext)
    (assign : DaoliKernelExport.TriVar → DaoliKernelExport.DBool) :
    DaoliKernelExport.LocalContextValid (dCtx c) assign ↔
      Becoming.EvaluativeIndependence.LocalContextValid c (fun v => boolOfDb (assign (dTriVar v))) := by
  cases c <;>
    exact ⟨fun hNe hEq => (dnot_iff_not _).mp hNe ((deq_iff_eq _ _).mpr
      ((dbOfBool_boolOfDb _).symm.trans ((congrArg dbOfBool hEq).trans (dbOfBool_boolOfDb _)))),
     fun hNe hEq => False.elim (hNe (congrArg boolOfDb ((deq_iff_eq _ _).mp hEq)))⟩

theorem localContextValid_b_iff (c : DaoliKernelExport.TriangleContext)
    (assign : Becoming.EvaluativeIndependence.TriVar → Bool) :
    Becoming.EvaluativeIndependence.LocalContextValid (ctxOfD c) assign ↔
      DaoliKernelExport.LocalContextValid c (fun v => dbOfBool (assign (triVarOfD v))) := by
  cases c <;>
    exact ⟨fun hNe => (dnot_iff_not _).mpr fun hEq => hNe
      ((boolOfDb_dbOfBool _).symm.trans ((congrArg boolOfDb ((deq_iff_eq _ _).mp hEq)).trans (boolOfDb_dbOfBool _))),
           fun hNe hEq => (dnot_iff_not _).mp hNe ((deq_iff_eq _ _).mpr (congrArg dbOfBool hEq))⟩


/-! ## Section 1: Parameter Independence & Rival Characterization (19 theorems) -/

-- 1. independent_of_dynamics

def independent_of_dynamics_wen_stmt : Prop :=
  ∀ (D : Type u) (V : Type v) (law : D → Prop),
    DaoliKernelExport.Independent.{u, v} D V (fun d _ => law d)

def independent_of_dynamics_becoming_stmt : Prop :=
  ∀ (D : Type u) (V : Type v) (law : D → Prop),
    Becoming.EvaluativeIndependence.Independent (fun d (_ : V) => law d)

theorem independent_of_dynamics_wen_witness : independent_of_dynamics_wen_stmt.{u, v} :=
  @DaoliKernelExport.independent_of_dynamics.{u, v}

theorem independent_of_dynamics_becoming_witness :
    independent_of_dynamics_becoming_stmt.{u, v} :=
  fun _ V law => Becoming.EvaluativeIndependence.independent_of_dynamics (V := V) law

theorem independent_of_dynamics_equiv :
    independent_of_dynamics_wen_stmt.{u, v} ↔ independent_of_dynamics_becoming_stmt.{u, v} :=
  Iff.rfl


-- 2. Independent_admits_rival

def Independent_admits_rival_wen_stmt : Prop :=
  ∀ (D : Type u) (V : Type v) (law : D → V → Prop),
    DaoliKernelExport.Independent.{u, v} D V law →
    ∀ (Target : V → Prop) (d : D) (v : V), law d v →
    ∀ (v₀ : V), (Target v₀ → DaoliKernelExport.DFalse) →
    DaoliKernelExport.DAnd (law d v₀) (Target v₀ → DaoliKernelExport.DFalse)

def Independent_admits_rival_becoming_stmt : Prop :=
  ∀ (D : Type u) (V : Type v) (law : D → V → Prop),
    Becoming.EvaluativeIndependence.Independent law →
    ∀ (Target : V → Prop) (d : D) (v : V), law d v →
    ∀ (v₀ : V), ¬ Target v₀ → law d v₀ ∧ ¬ Target v₀

theorem Independent_admits_rival_wen_witness : Independent_admits_rival_wen_stmt.{u, v} :=
  @DaoliKernelExport.Independent.admits_rival.{u, v}

theorem Independent_admits_rival_becoming_witness :
    Independent_admits_rival_becoming_stmt.{u, v} :=
  fun _ _ _ ind _ _ _ holds _ fails =>
    Becoming.EvaluativeIndependence.Independent.admits_rival ind holds fails

theorem Independent_admits_rival_equiv :
    Independent_admits_rival_wen_stmt.{u, v} ↔ Independent_admits_rival_becoming_stmt.{u, v} := by
  constructor
  · intro h D V law ind Target d v holds v₀ fails
    have ⟨hL, hF⟩ := (dand_iff_and _ _).mp
      (h D V law ind Target d v holds v₀ ((dnot_iff_not _).mpr fails))
    exact ⟨hL, (dnot_iff_not _).mp hF⟩
  · intro h D V law ind Target d v holds v₀ fails
    have ⟨hL, hF⟩ := h D V law ind Target d v holds v₀ ((dnot_iff_not _).mp fails)
    exact (dand_iff_and _ _).mpr ⟨hL, (dnot_iff_not _).mpr hF⟩


-- 3. Independent_not_entails

def Independent_not_entails_wen_stmt : Prop :=
  ∀ (D : Type u) (V : Type v) (law : D → V → Prop),
    DaoliKernelExport.Independent.{u, v} D V law →
    ∀ (Target : V → Prop), (∀ d v, law d v → Target v) →
    ∀ (v₀ : V), (Target v₀ → DaoliKernelExport.DFalse) →
    ∀ (d : D) (v : V), law d v → DaoliKernelExport.DFalse

def Independent_not_entails_becoming_stmt : Prop :=
  ∀ (D : Type u) (V : Type v) (law : D → V → Prop),
    Becoming.EvaluativeIndependence.Independent law →
    ∀ (Target : V → Prop), (∀ d v, law d v → Target v) →
    ∀ (v₀ : V), ¬ Target v₀ → ∀ (d : D) (v : V), ¬ law d v

theorem Independent_not_entails_wen_witness : Independent_not_entails_wen_stmt.{u, v} :=
  @DaoliKernelExport.Independent.not_entails.{u, v}

theorem Independent_not_entails_becoming_witness :
    Independent_not_entails_becoming_stmt.{u, v} :=
  fun _ _ _ ind _ entails _ fails _ _ =>
    Becoming.EvaluativeIndependence.Independent.not_entails ind entails fails

theorem Independent_not_entails_equiv :
    Independent_not_entails_wen_stmt.{u, v} ↔ Independent_not_entails_becoming_stmt.{u, v} := by
  constructor
  · intro h D V law ind Target entails v₀ fails d v hLaw
    exact (dnot_iff_not _).mp (h D V law ind Target entails v₀ ((dnot_iff_not _).mpr fails) d v) hLaw
  · intro h D V law ind Target entails v₀ fails d v hLaw
    exact (dnot_iff_not _).mpr (h D V law ind Target entails v₀ ((dnot_iff_not _).mp fails) d v) hLaw


-- 4. Independent_not_entails_dep

def Independent_not_entails_dep_wen_stmt : Prop :=
  ∀ (D : Type u) (V : Type v) (law : D → V → Prop),
    DaoliKernelExport.Independent.{u, v} D V law →
    ∀ (Target : D → V → Prop), (∀ d v, law d v → Target d v) →
    ∀ (d : D) (v₀ : V), (Target d v₀ → DaoliKernelExport.DFalse) →
    ∀ (v : V), law d v → DaoliKernelExport.DFalse

def Independent_not_entails_dep_becoming_stmt : Prop :=
  ∀ (D : Type u) (V : Type v) (law : D → V → Prop),
    Becoming.EvaluativeIndependence.Independent law →
    ∀ (Target : D → V → Prop), (∀ d v, law d v → Target d v) →
    ∀ (d : D) (v₀ : V), ¬ Target d v₀ → ∀ (v : V), ¬ law d v

theorem Independent_not_entails_dep_wen_witness : Independent_not_entails_dep_wen_stmt.{u, v} :=
  @DaoliKernelExport.Independent.not_entails_dep.{u, v}

theorem Independent_not_entails_dep_becoming_witness :
    Independent_not_entails_dep_becoming_stmt.{u, v} :=
  fun _ _ _ ind _ entails _ _ fails _ =>
    Becoming.EvaluativeIndependence.Independent.not_entails_dep ind entails fails

theorem Independent_not_entails_dep_equiv :
    Independent_not_entails_dep_wen_stmt.{u, v} ↔ Independent_not_entails_dep_becoming_stmt.{u, v} := by
  constructor
  · intro h D V law ind Target entails d v₀ fails v hLaw
    exact (dnot_iff_not _).mp (h D V law ind Target entails d v₀ ((dnot_iff_not _).mpr fails) v) hLaw
  · intro h D V law ind Target entails d v₀ fails v hLaw
    exact (dnot_iff_not _).mpr (h D V law ind Target entails d v₀ ((dnot_iff_not _).mp fails) v) hLaw


-- 5. Independent_cannot_entail

def Independent_cannot_entail_wen_stmt : Prop :=
  ∀ (D : Type u) (V : Type v) (law : D → V → Prop),
    DaoliKernelExport.Independent.{u, v} D V law →
    ∀ (Target : V → Prop) (d : D) (v : V), law d v →
    ∀ (v₀ : V), (Target v₀ → DaoliKernelExport.DFalse) →
    (∀ d' v', law d' v' → Target v') → DaoliKernelExport.DFalse

def Independent_cannot_entail_becoming_stmt : Prop :=
  ∀ (D : Type u) (V : Type v) (law : D → V → Prop),
    Becoming.EvaluativeIndependence.Independent law →
    ∀ (Target : V → Prop) (d : D) (v : V), law d v →
    ∀ (v₀ : V), ¬ Target v₀ → ¬ (∀ d' v', law d' v' → Target v')

theorem Independent_cannot_entail_wen_witness : Independent_cannot_entail_wen_stmt.{u, v} :=
  @DaoliKernelExport.Independent.cannot_entail.{u, v}

theorem Independent_cannot_entail_becoming_witness :
    Independent_cannot_entail_becoming_stmt.{u, v} :=
  fun _ _ _ ind _ _ _ holds _ fails =>
    Becoming.EvaluativeIndependence.Independent.cannot_entail ind holds fails

theorem Independent_cannot_entail_equiv :
    Independent_cannot_entail_wen_stmt.{u, v} ↔ Independent_cannot_entail_becoming_stmt.{u, v} := by
  constructor
  · intro h D V law ind Target d v holds v₀ fails hEnt
    exact (dnot_iff_not _).mp (h D V law ind Target d v holds v₀ ((dnot_iff_not _).mpr fails)) hEnt
  · intro h D V law ind Target d v holds v₀ fails hEnt
    exact (dnot_iff_not _).mpr (h D V law ind Target d v holds v₀ ((dnot_iff_not _).mp fails)) hEnt


-- 6. Independent_cannot_entail_dep

def Independent_cannot_entail_dep_wen_stmt : Prop :=
  ∀ (D : Type u) (V : Type v) (law : D → V → Prop),
    DaoliKernelExport.Independent.{u, v} D V law →
    ∀ (Target : D → V → Prop) (d : D) (v : V), law d v →
    ∀ (v₀ : V), (Target d v₀ → DaoliKernelExport.DFalse) →
    (∀ d' v', law d' v' → Target d' v') → DaoliKernelExport.DFalse

def Independent_cannot_entail_dep_becoming_stmt : Prop :=
  ∀ (D : Type u) (V : Type v) (law : D → V → Prop),
    Becoming.EvaluativeIndependence.Independent law →
    ∀ (Target : D → V → Prop) (d : D) (v : V), law d v →
    ∀ (v₀ : V), ¬ Target d v₀ → ¬ (∀ d' v', law d' v' → Target d' v')

theorem Independent_cannot_entail_dep_wen_witness :
    Independent_cannot_entail_dep_wen_stmt.{u, v} :=
  @DaoliKernelExport.Independent.cannot_entail_dep.{u, v}

theorem Independent_cannot_entail_dep_becoming_witness :
    Independent_cannot_entail_dep_becoming_stmt.{u, v} :=
  fun _ _ _ ind _ _ _ holds _ fails =>
    Becoming.EvaluativeIndependence.Independent.cannot_entail_dep ind holds fails

theorem Independent_cannot_entail_dep_equiv :
    Independent_cannot_entail_dep_wen_stmt.{u, v} ↔
      Independent_cannot_entail_dep_becoming_stmt.{u, v} := by
  constructor
  · intro h D V law ind Target d v holds v₀ fails hEnt
    exact (dnot_iff_not _).mp (h D V law ind Target d v holds v₀ ((dnot_iff_not _).mpr fails)) hEnt
  · intro h D V law ind Target d v holds v₀ fails hEnt
    exact (dnot_iff_not _).mpr (h D V law ind Target d v holds v₀ ((dnot_iff_not _).mp fails)) hEnt


-- 7. Independent_entails_iff_universal

def Independent_entails_iff_universal_wen_stmt : Prop :=
  ∀ (D : Type u) (V : Type v) (law : D → V → Prop),
    DaoliKernelExport.Independent.{u, v} D V law →
    ∀ (Target : V → Prop) (d : D) (v : V), law d v →
    DaoliKernelExport.DAnd
      ((∀ d' v', law d' v' → Target v') → ∀ v', Target v')
      ((∀ v', Target v') → ∀ d' v', law d' v' → Target v')

def Independent_entails_iff_universal_becoming_stmt : Prop :=
  ∀ (D : Type u) (V : Type v) (law : D → V → Prop),
    Becoming.EvaluativeIndependence.Independent law →
    ∀ (Target : V → Prop) (d : D) (v : V), law d v →
    ((∀ d' v', law d' v' → Target v') ↔ ∀ v', Target v')

theorem Independent_entails_iff_universal_wen_witness :
    Independent_entails_iff_universal_wen_stmt.{u, v} :=
  @DaoliKernelExport.Independent.entails_iff_universal.{u, v}

theorem Independent_entails_iff_universal_becoming_witness :
    Independent_entails_iff_universal_becoming_stmt.{u, v} :=
  fun _ _ _ ind _ _ _ holds =>
    Becoming.EvaluativeIndependence.Independent.entails_iff_universal ind holds

theorem Independent_entails_iff_universal_equiv :
    Independent_entails_iff_universal_wen_stmt.{u, v} ↔
      Independent_entails_iff_universal_becoming_stmt.{u, v} := by
  constructor
  · intro h D V law ind Target d v holds
    exact dand_imp_iff_iff.mp (h D V law ind Target d v holds)
  · intro h D V law ind Target d v holds
    exact dand_imp_iff_iff.mpr (h D V law ind Target d v holds)


-- 8. Independent_entails_iff_universal_at_dep

def Independent_entails_iff_universal_at_dep_wen_stmt : Prop :=
  ∀ (D : Type u) (V : Type v) (law : D → V → Prop),
    DaoliKernelExport.Independent.{u, v} D V law →
    ∀ (Target : D → V → Prop) (d : D) (v : V), law d v →
    DaoliKernelExport.DAnd
      ((∀ v', law d v' → Target d v') → ∀ v', Target d v')
      ((∀ v', Target d v') → ∀ v', law d v' → Target d v')

def Independent_entails_iff_universal_at_dep_becoming_stmt : Prop :=
  ∀ (D : Type u) (V : Type v) (law : D → V → Prop),
    Becoming.EvaluativeIndependence.Independent law →
    ∀ (Target : D → V → Prop) (d : D) (v : V), law d v →
    ((∀ v', law d v' → Target d v') ↔ ∀ v', Target d v')

theorem Independent_entails_iff_universal_at_dep_wen_witness :
    Independent_entails_iff_universal_at_dep_wen_stmt.{u, v} :=
  @DaoliKernelExport.Independent.entails_iff_universal_at_dep.{u, v}

theorem Independent_entails_iff_universal_at_dep_becoming_witness :
    Independent_entails_iff_universal_at_dep_becoming_stmt.{u, v} :=
  fun _ _ _ ind _ _ _ holds =>
    Becoming.EvaluativeIndependence.Independent.entails_iff_universal_at_dep ind holds

theorem Independent_entails_iff_universal_at_dep_equiv :
    Independent_entails_iff_universal_at_dep_wen_stmt.{u, v} ↔
      Independent_entails_iff_universal_at_dep_becoming_stmt.{u, v} := by
  constructor
  · intro h D V law ind Target d v holds
    exact dand_imp_iff_iff.mp (h D V law ind Target d v holds)
  · intro h D V law ind Target d v holds
    exact dand_imp_iff_iff.mpr (h D V law ind Target d v holds)


-- 9. Independent_implies_target

def Independent_implies_target_wen_stmt : Prop :=
  ∀ (D : Type u) (V : Type v) (help : D → V → Prop),
    DaoliKernelExport.Independent.{u, v} D V help →
    ∀ (Target premise : V → Prop) (d : D),
      (∀ v, premise v → help d v → Target v) →
      ∀ (v₀ : V), help d v₀ → ∀ (v : V), premise v → Target v

def Independent_implies_target_becoming_stmt : Prop :=
  ∀ (D : Type u) (V : Type v) (help : D → V → Prop),
    Becoming.EvaluativeIndependence.Independent help →
    ∀ (Target premise : V → Prop) (d : D),
      (∀ v, premise v → help d v → Target v) →
      ∀ (v₀ : V), help d v₀ → ∀ (v : V), premise v → Target v

theorem Independent_implies_target_wen_witness : Independent_implies_target_wen_stmt.{u, v} :=
  @DaoliKernelExport.Independent.implies_target.{u, v}

theorem Independent_implies_target_becoming_witness :
    Independent_implies_target_becoming_stmt.{u, v} :=
  fun _ _ _ ind _ _ _ entails _ holds _ given =>
    Becoming.EvaluativeIndependence.Independent.implies_target ind entails holds given

theorem Independent_implies_target_equiv :
    Independent_implies_target_wen_stmt.{u, v} ↔ Independent_implies_target_becoming_stmt.{u, v} :=
  Iff.rfl


-- 10. Independent_not_strictly_weaker

def Independent_not_strictly_weaker_wen_stmt : Prop :=
  ∀ (D : Type u) (V : Type v) (help : D → V → Prop),
    DaoliKernelExport.Independent.{u, v} D V help →
    ∀ (Target premise : V → Prop) (d : D),
      (∀ v, premise v → help d v → Target v) →
      ∀ (v₀ : V), help d v₀ →
      DaoliKernelExport.Exists.{v + 1} V
        (fun v => DaoliKernelExport.DAnd (premise v) (Target v → DaoliKernelExport.DFalse)) →
      DaoliKernelExport.DFalse

def Independent_not_strictly_weaker_becoming_stmt : Prop :=
  ∀ (D : Type u) (V : Type v) (help : D → V → Prop),
    Becoming.EvaluativeIndependence.Independent help →
    ∀ (Target premise : V → Prop) (d : D),
      (∀ v, premise v → help d v → Target v) →
      ∀ (v₀ : V), help d v₀ → ¬ ∃ v, premise v ∧ ¬ Target v

theorem Independent_not_strictly_weaker_wen_witness :
    Independent_not_strictly_weaker_wen_stmt.{u, v} :=
  @DaoliKernelExport.Independent.not_strictly_weaker.{u, v}

theorem Independent_not_strictly_weaker_becoming_witness :
    Independent_not_strictly_weaker_becoming_stmt.{u, v} :=
  fun _ _ _ ind _ _ _ entails _ holds =>
    Becoming.EvaluativeIndependence.Independent.not_strictly_weaker ind entails holds

theorem Independent_not_strictly_weaker_equiv :
    Independent_not_strictly_weaker_wen_stmt.{u, v} ↔
      Independent_not_strictly_weaker_becoming_stmt.{u, v} := by
  constructor
  · intro h D V help ind Target premise d entails v₀ holds ⟨v, hP, hNT⟩
    exact (dnot_iff_not _).mp (h D V help ind Target premise d entails v₀ holds)
      (DaoliKernelExport.Exists.mk v (DaoliKernelExport.DAnd.conj hP ((dnot_iff_not _).mpr hNT)))
  · intro h D V help ind Target premise d entails v₀ holds hEx
    have ⟨v, hAnd⟩ := (dexists_iff_exists _).mp hEx
    have ⟨hP, hNT⟩ := (dand_iff_and _ _).mp hAnd
    exact (dnot_iff_not _).mpr (h D V help ind Target premise d entails v₀ holds)
      ⟨v, hP, (dnot_iff_not _).mp hNT⟩


-- 11. Independent_iff_of_weaker

def Independent_iff_of_weaker_wen_stmt : Prop :=
  ∀ (D : Type u) (V : Type v) (help : D → V → Prop),
    DaoliKernelExport.Independent.{u, v} D V help →
    ∀ (Target premise : V → Prop) (d : D),
      (∀ v, premise v → help d v → Target v) →
      ∀ (v₀ : V), help d v₀ → (∀ v, Target v → premise v) →
      ∀ (v : V), DaoliKernelExport.DAnd (premise v → Target v) (Target v → premise v)

def Independent_iff_of_weaker_becoming_stmt : Prop :=
  ∀ (D : Type u) (V : Type v) (help : D → V → Prop),
    Becoming.EvaluativeIndependence.Independent help →
    ∀ (Target premise : V → Prop) (d : D),
      (∀ v, premise v → help d v → Target v) →
      ∀ (v₀ : V), help d v₀ → (∀ v, Target v → premise v) →
      ∀ (v : V), premise v ↔ Target v

theorem Independent_iff_of_weaker_wen_witness : Independent_iff_of_weaker_wen_stmt.{u, v} :=
  @DaoliKernelExport.Independent.iff_of_weaker.{u, v}

theorem Independent_iff_of_weaker_becoming_witness :
    Independent_iff_of_weaker_becoming_stmt.{u, v} :=
  fun _ _ _ ind _ _ _ entails _ holds weaker v =>
    Becoming.EvaluativeIndependence.Independent.iff_of_weaker ind entails holds weaker v

theorem Independent_iff_of_weaker_equiv :
    Independent_iff_of_weaker_wen_stmt.{u, v} ↔ Independent_iff_of_weaker_becoming_stmt.{u, v} := by
  constructor
  · intro h D V help ind Target premise d entails v₀ holds weaker v
    exact dand_imp_iff_iff.mp (h D V help ind Target premise d entails v₀ holds weaker v)
  · intro h D V help ind Target premise d entails v₀ holds weaker v
    exact dand_imp_iff_iff.mpr (h D V help ind Target premise d entails v₀ holds weaker v)


-- 12. independent_necessary_countermodel

def independent_necessary_countermodel_wen_stmt : Prop :=
  let law : DaoliKernelExport.Unit → DaoliKernelExport.DBool → Prop :=
    fun _ v => DaoliKernelExport.DEq.{1} DaoliKernelExport.DBool v DaoliKernelExport.DBool.btrue
  let Target : DaoliKernelExport.DBool → Prop :=
    fun v => DaoliKernelExport.DEq.{1} DaoliKernelExport.DBool v DaoliKernelExport.DBool.btrue
  DaoliKernelExport.DAnd (law DaoliKernelExport.Unit.unit DaoliKernelExport.DBool.btrue)
    (DaoliKernelExport.DAnd (Target DaoliKernelExport.DBool.bfalse → DaoliKernelExport.DFalse)
      (∀ d v, law d v → Target v))

def independent_necessary_countermodel_becoming_stmt : Prop :=
  let law : Unit → Bool → Prop := fun () v => v = true
  let Target : Bool → Prop := fun v => v = true
  law () true ∧ ¬ Target false ∧ (∀ d v, law d v → Target v)

theorem independent_necessary_countermodel_wen_witness :
    independent_necessary_countermodel_wen_stmt :=
  DaoliKernelExport.independent_necessary_countermodel

theorem independent_necessary_countermodel_becoming_witness :
    independent_necessary_countermodel_becoming_stmt :=
  Becoming.EvaluativeIndependence.independent_necessary_countermodel

theorem independent_necessary_countermodel_equiv :
    independent_necessary_countermodel_wen_stmt ↔
      independent_necessary_countermodel_becoming_stmt := by
  constructor
  · intro h
    have ⟨h1, rest⟩ := (dand_iff_and _ _).mp h
    have ⟨h2, _⟩ := (dand_iff_and _ _).mp rest
    refine ⟨rfl, fun hF => (dnot_iff_not _).mp h2 ((deq_iff_eq _ _).mpr (congrArg dbOfBool hF)), ?_⟩
    intro _ _ hEq
    exact hEq
  · intro ⟨_, h2, _⟩
    refine (dand_iff_and _ _).mpr ⟨DaoliKernelExport.DEq.refl, (dand_iff_and _ _).mpr ⟨?_, ?_⟩⟩
    · exact (dnot_iff_not _).mpr fun hF => h2 (congrArg boolOfDb ((deq_iff_eq _ _).mp hF))
    · intro _ _ hEq
      exact hEq


-- 13. counterparameter_necessary_countermodel

def counterparameter_necessary_countermodel_wen_stmt : Prop :=
  let law : DaoliKernelExport.Unit → DaoliKernelExport.Unit → Prop := fun _ _ => DaoliKernelExport.DTrue
  let Target : DaoliKernelExport.Unit → Prop := fun _ => DaoliKernelExport.DTrue
  DaoliKernelExport.DAnd
    (DaoliKernelExport.Independent.{0, 0} DaoliKernelExport.Unit DaoliKernelExport.Unit law)
    (DaoliKernelExport.DAnd (law DaoliKernelExport.Unit.unit DaoliKernelExport.Unit.unit)
      (∀ d v, law d v → Target v))

def counterparameter_necessary_countermodel_becoming_stmt : Prop :=
  let law : Unit → Unit → Prop := fun () () => True
  let Target : Unit → Prop := fun () => True
  Becoming.EvaluativeIndependence.Independent law ∧ law () () ∧ (∀ d v, law d v → Target v)

theorem counterparameter_necessary_countermodel_wen_witness :
    counterparameter_necessary_countermodel_wen_stmt :=
  DaoliKernelExport.counterparameter_necessary_countermodel

theorem counterparameter_necessary_countermodel_becoming_witness :
    counterparameter_necessary_countermodel_becoming_stmt :=
  Becoming.EvaluativeIndependence.counterparameter_necessary_countermodel

theorem counterparameter_necessary_countermodel_equiv :
    counterparameter_necessary_countermodel_wen_stmt ↔
      counterparameter_necessary_countermodel_becoming_stmt := by
  constructor
  · intro _
    exact ⟨fun _ _ _ h => h, trivial, fun _ _ _ => trivial⟩
  · intro _
    exact DaoliKernelExport.DAnd.conj (fun _ _ _ h => h)
      (DaoliKernelExport.DAnd.conj DaoliKernelExport.DTrue.intro fun _ _ _ => DaoliKernelExport.DTrue.intro)


-- 14. witness_necessary_countermodel

def witness_necessary_countermodel_wen_stmt : Prop :=
  let law : DaoliKernelExport.Unit → DaoliKernelExport.DBool → Prop :=
    fun _ _ => DaoliKernelExport.DFalse
  let Target : DaoliKernelExport.DBool → Prop :=
    fun v => DaoliKernelExport.DEq.{1} DaoliKernelExport.DBool v DaoliKernelExport.DBool.btrue
  DaoliKernelExport.DAnd
    (DaoliKernelExport.Independent.{0, 0} DaoliKernelExport.Unit DaoliKernelExport.DBool law)
    (DaoliKernelExport.DAnd (∀ d v, law d v → Target v)
      ((∀ v, Target v) → DaoliKernelExport.DFalse))

def witness_necessary_countermodel_becoming_stmt : Prop :=
  let law : Unit → Bool → Prop := fun () _ => False
  let Target : Bool → Prop := fun v => v = true
  Becoming.EvaluativeIndependence.Independent law ∧
    (∀ d' v', law d' v' → Target v') ∧ ¬ (∀ v', Target v')

theorem witness_necessary_countermodel_wen_witness :
    witness_necessary_countermodel_wen_stmt :=
  DaoliKernelExport.witness_necessary_countermodel

theorem witness_necessary_countermodel_becoming_witness :
    witness_necessary_countermodel_becoming_stmt :=
  Becoming.EvaluativeIndependence.witness_necessary_countermodel

theorem witness_necessary_countermodel_equiv :
    witness_necessary_countermodel_wen_stmt ↔ witness_necessary_countermodel_becoming_stmt := by
  constructor
  · intro h
    have ⟨_, rest⟩ := (dand_iff_and _ _).mp h
    have ⟨_, hNot⟩ := (dand_iff_and _ _).mp rest
    refine ⟨fun _ _ _ hF => hF, fun _ _ hF => False.elim hF, ?_⟩
    intro hAll
    exact (dnot_iff_not _).mp hNot fun v => (deq_iff_eq _ _).mpr
      ((dbOfBool_boolOfDb v).symm.trans (congrArg dbOfBool (hAll (boolOfDb v))))
  · intro ⟨_, _, hNot⟩
    refine DaoliKernelExport.DAnd.conj (fun _ _ _ hF => hF)
      (DaoliKernelExport.DAnd.conj (fun _ _ hF => DaoliKernelExport.DFalse.rec (fun _ => _) hF) ?_)
    exact (dnot_iff_not _).mpr fun hAll => hNot fun v =>
      (boolOfDb_dbOfBool v).symm.trans (congrArg boolOfDb ((deq_iff_eq _ _).mp (hAll (dbOfBool v))))


-- 15. rivalPredicate_iff_lacks

def rivalPredicate_iff_lacks_wen_stmt : Prop :=
  ∀ (I : Type u) (P : I → Prop),
    DaoliKernelExport.DAnd
      (DaoliKernelExport.RivalPredicate.{u} I P →
        DaoliKernelExport.Exists.{u + 1} I fun i => P i → DaoliKernelExport.DFalse)
      ((DaoliKernelExport.Exists.{u + 1} I fun i => P i → DaoliKernelExport.DFalse) →
        DaoliKernelExport.RivalPredicate.{u} I P)

def rivalPredicate_iff_lacks_becoming_stmt : Prop :=
  ∀ (I : Type u) (P : I → Prop),
    Becoming.EvaluativeIndependence.RivalPredicate P ↔ ∃ i, ¬ P i

theorem rivalPredicate_iff_lacks_wen_witness : rivalPredicate_iff_lacks_wen_stmt.{u} :=
  @DaoliKernelExport.rivalPredicate_iff_lacks.{u}

theorem rivalPredicate_iff_lacks_becoming_witness : rivalPredicate_iff_lacks_becoming_stmt.{u} :=
  fun I P => Becoming.EvaluativeIndependence.rivalPredicate_iff_lacks (I := I) (P := P)

theorem rivalPredicate_iff_lacks_equiv :
    rivalPredicate_iff_lacks_wen_stmt.{u} ↔ rivalPredicate_iff_lacks_becoming_stmt.{u} := by
  constructor
  · intro h I P
    have ⟨h1, h2⟩ := (dand_iff_and _ _).mp (h I P)
    constructor
    · intro hRiv
      have ⟨i, hi⟩ := (dexists_iff_exists _).mp (h1 ((rivalPredicate_iff P).mpr hRiv))
      exact ⟨i, (dnot_iff_not _).mp hi⟩
    · intro ⟨i, hi⟩
      exact (rivalPredicate_iff P).mp (h2 (DaoliKernelExport.Exists.mk i ((dnot_iff_not _).mpr hi)))
  · intro h I P
    have hIff := h I P
    refine (dand_iff_and _ _).mpr ⟨fun hRiv => ?_, fun hEx => ?_⟩
    · have ⟨i, hi⟩ := hIff.mp ((rivalPredicate_iff P).mp hRiv)
      exact DaoliKernelExport.Exists.mk i ((dnot_iff_not _).mpr hi)
    · have ⟨i, hi⟩ := (dexists_iff_exists _).mp hEx
      exact (rivalPredicate_iff P).mpr (hIff.mpr ⟨i, (dnot_iff_not _).mp hi⟩)


-- 16. not_rivalPredicate_iff

def not_rivalPredicate_iff_wen_stmt : Prop :=
  ∀ (I : Type u) (P : I → Prop),
    DaoliKernelExport.DAnd
      ((DaoliKernelExport.RivalPredicate.{u} I P → DaoliKernelExport.DFalse) →
        ∀ i, (P i → DaoliKernelExport.DFalse) → DaoliKernelExport.DFalse)
      ((∀ i, (P i → DaoliKernelExport.DFalse) → DaoliKernelExport.DFalse) →
        DaoliKernelExport.RivalPredicate.{u} I P → DaoliKernelExport.DFalse)

def not_rivalPredicate_iff_becoming_stmt : Prop :=
  ∀ (I : Type u) (P : I → Prop),
    ¬ Becoming.EvaluativeIndependence.RivalPredicate P ↔ ∀ i, ¬ ¬ P i

theorem not_rivalPredicate_iff_wen_witness : not_rivalPredicate_iff_wen_stmt.{u} :=
  @DaoliKernelExport.not_rivalPredicate_iff.{u}

theorem not_rivalPredicate_iff_becoming_witness : not_rivalPredicate_iff_becoming_stmt.{u} :=
  fun I P => Becoming.EvaluativeIndependence.not_rivalPredicate_iff (I := I) (P := P)

theorem not_rivalPredicate_iff_equiv :
    not_rivalPredicate_iff_wen_stmt.{u} ↔ not_rivalPredicate_iff_becoming_stmt.{u} := by
  constructor
  · intro h I P
    have ⟨h1, h2⟩ := (dand_iff_and _ _).mp (h I P)
    constructor
    · intro hNR i hNP
      exact (dnot_iff_not _).mp (h1 ((dnot_iff_not _).mpr fun r => hNR ((rivalPredicate_iff P).mp r)) i)
        ((dnot_iff_not _).mpr hNP)
    · intro hNNP hRiv
      exact (dnot_iff_not _).mp
        (h2 fun i hNP => (dnot_iff_not _).mpr (hNNP i) ((dnot_iff_not _).mp hNP))
        ((rivalPredicate_iff P).mpr hRiv)
  · intro h I P
    have hIff := h I P
    refine (dand_iff_and _ _).mpr ⟨fun hNR i hNP => ?_, fun hNNP hRiv => ?_⟩
    · exact (dnot_iff_not _).mpr
        (hIff.mp (fun r => (dnot_iff_not _).mp hNR ((rivalPredicate_iff P).mpr r)) i)
        ((dnot_iff_not _).mp hNP)
    · exact (dnot_iff_not _).mpr
        (hIff.mpr fun i hNP => (dnot_iff_not _).mp (hNNP i) ((dnot_iff_not _).mpr hNP))
        ((rivalPredicate_iff P).mp hRiv)


-- 17. excludes_rivals_universal_iff

def excludes_rivals_universal_iff_wen_stmt : Prop :=
  ∀ (I : Type u) (Q : (I → Prop) → Prop),
    DaoliKernelExport.DAnd
      ((∀ P, Q P → DaoliKernelExport.RivalPredicate.{u} I P → DaoliKernelExport.DFalse) →
        ∀ P, Q P → ∀ i, (P i → DaoliKernelExport.DFalse) → DaoliKernelExport.DFalse)
      ((∀ P, Q P → ∀ i, (P i → DaoliKernelExport.DFalse) → DaoliKernelExport.DFalse) →
        ∀ P, Q P → DaoliKernelExport.RivalPredicate.{u} I P → DaoliKernelExport.DFalse)

def excludes_rivals_universal_iff_becoming_stmt : Prop :=
  ∀ (I : Type u) (Q : (I → Prop) → Prop),
    (∀ P, Q P → ¬ Becoming.EvaluativeIndependence.RivalPredicate P) ↔ ∀ P, Q P → ∀ i, ¬ ¬ P i

theorem excludes_rivals_universal_iff_wen_witness : excludes_rivals_universal_iff_wen_stmt.{u} :=
  @DaoliKernelExport.excludes_rivals_universal_iff.{u}

theorem excludes_rivals_universal_iff_becoming_witness :
    excludes_rivals_universal_iff_becoming_stmt.{u} :=
  fun _ Q => Becoming.EvaluativeIndependence.excludes_rivals_universal_iff Q

theorem excludes_rivals_universal_iff_equiv :
    excludes_rivals_universal_iff_wen_stmt.{u} ↔ excludes_rivals_universal_iff_becoming_stmt.{u} := by
  constructor
  · intro h I Q
    have ⟨h1, h2⟩ := (dand_iff_and _ _).mp (h I Q)
    constructor
    · intro hExcl P hQ i hNP
      have hExcl' : ∀ P', Q P' → DaoliKernelExport.RivalPredicate.{u} I P' → DaoliKernelExport.DFalse :=
        fun P' hQP' => (dnot_iff_not _).mpr fun r => hExcl P' hQP' ((rivalPredicate_iff P').mp r)
      exact (dnot_iff_not _).mp (h1 hExcl' P hQ i) ((dnot_iff_not _).mpr hNP)
    · intro hNN P hQ hRiv
      have hNN' : ∀ P', Q P' → ∀ i, (P' i → DaoliKernelExport.DFalse) → DaoliKernelExport.DFalse :=
        fun P' hQP' i => (dnot_iff_not _).mpr fun hNP => hNN P' hQP' i ((dnot_iff_not _).mp hNP)
      exact (dnot_iff_not _).mp (h2 hNN' P hQ) ((rivalPredicate_iff P).mpr hRiv)
  · intro h I Q
    have hIff := h I Q
    refine (dand_iff_and _ _).mpr ⟨fun hExcl P hQ i hNP => ?_, fun hNN P hQ hRiv => ?_⟩
    · have hExcl' : ∀ P', Q P' → ¬ Becoming.EvaluativeIndependence.RivalPredicate P' :=
        fun P' hQP' r => (dnot_iff_not _).mp (hExcl P' hQP') ((rivalPredicate_iff P').mpr r)
      exact (dnot_iff_not _).mpr (hIff.mp hExcl' P hQ i) ((dnot_iff_not _).mp hNP)
    · have hNN' : ∀ P', Q P' → ∀ i, ¬ ¬ P' i :=
        fun P' hQP' i hNP => (dnot_iff_not _).mp (hNN P' hQP' i) ((dnot_iff_not _).mpr hNP)
      exact (dnot_iff_not _).mpr (hIff.mpr hNN' P hQ) ((rivalPredicate_iff P).mp hRiv)


-- 18. all_iff_not_rivalPredicate_of_decidable

def all_iff_not_rivalPredicate_of_decidable_wen_stmt : Prop :=
  ∀ (I : Type u) (P : I → Prop),
    (∀ i, DaoliKernelExport.DOr (P i) (P i → DaoliKernelExport.DFalse)) →
    DaoliKernelExport.DAnd
      ((∀ i, P i) → DaoliKernelExport.RivalPredicate.{u} I P → DaoliKernelExport.DFalse)
      ((DaoliKernelExport.RivalPredicate.{u} I P → DaoliKernelExport.DFalse) → ∀ i, P i)

def all_iff_not_rivalPredicate_of_decidable_becoming_stmt : Prop :=
  ∀ (I : Type u) (P : I → Prop),
    (∀ i, P i ∨ ¬ P i) →
    ((∀ i, P i) ↔ ¬ Becoming.EvaluativeIndependence.RivalPredicate P)

theorem all_iff_not_rivalPredicate_of_decidable_wen_witness :
    all_iff_not_rivalPredicate_of_decidable_wen_stmt.{u} :=
  @DaoliKernelExport.all_iff_not_rivalPredicate_of_decidable.{u}

theorem all_iff_not_rivalPredicate_of_decidable_becoming_witness :
    all_iff_not_rivalPredicate_of_decidable_becoming_stmt.{u} :=
  fun _ _ dec => Becoming.EvaluativeIndependence.all_iff_not_rivalPredicate_of_decidable dec

theorem all_iff_not_rivalPredicate_of_decidable_equiv :
    all_iff_not_rivalPredicate_of_decidable_wen_stmt.{u} ↔
      all_iff_not_rivalPredicate_of_decidable_becoming_stmt.{u} := by
  constructor
  · intro h I P dec
    have dec' : ∀ i, DaoliKernelExport.DOr (P i) (P i → DaoliKernelExport.DFalse) :=
      fun i => match dec i with
        | Or.inl hP => DaoliKernelExport.DOr.inl hP
        | Or.inr hN => DaoliKernelExport.DOr.inr ((dnot_iff_not _).mpr hN)
    have ⟨h1, h2⟩ := (dand_iff_and _ _).mp (h I P dec')
    exact ⟨fun hAll hRiv => (dnot_iff_not _).mp (h1 hAll) ((rivalPredicate_iff P).mpr hRiv),
           fun hNR => h2 ((dnot_iff_not _).mpr fun r => hNR ((rivalPredicate_iff P).mp r))⟩
  · intro h I P dec
    have dec' : ∀ i, P i ∨ ¬ P i :=
      fun i => match (dor_iff_or _ _).mp (dec i) with
        | Or.inl hP => Or.inl hP
        | Or.inr hN => Or.inr ((dnot_iff_not _).mp hN)
    have hIff := h I P dec'
    exact (dand_iff_and _ _).mpr
      ⟨fun hAll => (dnot_iff_not _).mpr fun r => hIff.mp hAll ((rivalPredicate_iff P).mp r),
       fun hNR => hIff.mpr fun r => (dnot_iff_not _).mp hNR ((rivalPredicate_iff P).mpr r)⟩


-- 19. not_rivalPredicate_implies_all_iff_dne

def not_rivalPredicate_implies_all_iff_dne_wen_stmt : Prop :=
  ∀ (I : Type u), I →
    DaoliKernelExport.DAnd
      ((∀ P : I → Prop, (DaoliKernelExport.RivalPredicate.{u} I P → DaoliKernelExport.DFalse) →
          ∀ i, P i) →
        ∀ q : Prop, ((q → DaoliKernelExport.DFalse) → DaoliKernelExport.DFalse) → q)
      ((∀ q : Prop, ((q → DaoliKernelExport.DFalse) → DaoliKernelExport.DFalse) → q) →
        ∀ P : I → Prop, (DaoliKernelExport.RivalPredicate.{u} I P → DaoliKernelExport.DFalse) →
          ∀ i, P i)

def not_rivalPredicate_implies_all_iff_dne_becoming_stmt : Prop :=
  ∀ (I : Type u), I →
    ((∀ P : I → Prop, ¬ Becoming.EvaluativeIndependence.RivalPredicate P → ∀ i, P i) ↔
      ∀ q : Prop, ¬ ¬ q → q)

theorem not_rivalPredicate_implies_all_iff_dne_wen_witness :
    not_rivalPredicate_implies_all_iff_dne_wen_stmt.{u} :=
  @DaoliKernelExport.not_rivalPredicate_implies_all_iff_dne.{u}

theorem not_rivalPredicate_implies_all_iff_dne_becoming_witness :
    not_rivalPredicate_implies_all_iff_dne_becoming_stmt.{u} :=
  fun _ i₀ => Becoming.EvaluativeIndependence.not_rivalPredicate_implies_all_iff_dne i₀

theorem not_rivalPredicate_implies_all_iff_dne_equiv :
    not_rivalPredicate_implies_all_iff_dne_wen_stmt.{u} ↔
      not_rivalPredicate_implies_all_iff_dne_becoming_stmt.{u} := by
  constructor
  · intro h I i₀
    have ⟨h1, h2⟩ := (dand_iff_and _ _).mp (h I i₀)
    constructor
    · intro hAll q hNNq
      have hAll' : ∀ P : I → Prop,
          (DaoliKernelExport.RivalPredicate.{u} I P → DaoliKernelExport.DFalse) → ∀ i, P i :=
        fun P hNR => hAll P fun r => (dnot_iff_not _).mp hNR ((rivalPredicate_iff P).mpr r)
      exact h1 hAll' q (fun hNq => (dnot_iff_not _).mpr hNNq ((dnot_iff_not _).mp hNq))
    · intro hDNE P hNR
      have hDNE' : ∀ q : Prop, ((q → DaoliKernelExport.DFalse) → DaoliKernelExport.DFalse) → q :=
        fun q hNNq => hDNE q fun hNq => (dnot_iff_not _).mp hNNq ((dnot_iff_not _).mpr hNq)
      exact h2 hDNE' P ((dnot_iff_not _).mpr fun r => hNR ((rivalPredicate_iff P).mp r))
  · intro h I i₀
    have hIff := h I i₀
    refine (dand_iff_and _ _).mpr ⟨fun hAll q hNNq => ?_, fun hDNE P hNR => ?_⟩
    · have hAll' : ∀ P : I → Prop, ¬ Becoming.EvaluativeIndependence.RivalPredicate P → ∀ i, P i :=
        fun P hNR => hAll P ((dnot_iff_not _).mpr fun r => hNR ((rivalPredicate_iff P).mp r))
      exact hIff.mp hAll' q fun hNq => (dnot_iff_not _).mp hNNq ((dnot_iff_not _).mpr hNq)
    · have hDNE' : ∀ q : Prop, ¬ ¬ q → q :=
        fun q hNNq => hDNE q fun hNq => (dnot_iff_not _).mpr hNNq ((dnot_iff_not _).mp hNq)
      exact hIff.mpr hDNE' P fun r => (dnot_iff_not _).mp hNR ((rivalPredicate_iff P).mpr r)


/-! ## Section 2A: Graded & Myopic (7 theorems) -/

-- 20. windowSum_ge_len_of_positive

def windowSum_ge_len_of_positive_wen_stmt : Prop :=
  ∀ (Pos : Type u) (F : Type v)
    (w0 : Pos → DaoliKernelExport.DNat → F → DaoliKernelExport.DNat),
    DaoliKernelExport.PositiveWeight.{u, v} Pos F w0 →
    ∀ (p : Pos) (f : F) (start N : DaoliKernelExport.DNat),
      DaoliKernelExport.Le N (DaoliKernelExport.windowSum.{u, v} Pos F w0 p f start N)

def windowSum_ge_len_of_positive_becoming_stmt : Prop :=
  ∀ (Pos : Type u) (F : Type v) (w0 : Pos → Nat → F → Nat),
    Becoming.EvaluativeIndependence.PositiveWeight w0 →
    ∀ (p : Pos) (f : F) (start N : Nat),
      N ≤ Becoming.EvaluativeIndependence.windowSum w0 p f start N

theorem windowSum_ge_len_of_positive_wen_witness :
    windowSum_ge_len_of_positive_wen_stmt.{u, v} :=
  @DaoliKernelExport.windowSum_ge_len_of_positive.{u, v}

theorem windowSum_ge_len_of_positive_becoming_witness :
    windowSum_ge_len_of_positive_becoming_stmt.{u, v} :=
  fun _ _ _ hpos p f start N =>
    Becoming.EvaluativeIndependence.windowSum_ge_len_of_positive hpos p f start N

theorem windowSum_ge_len_of_positive_equiv :
    windowSum_ge_len_of_positive_wen_stmt.{u, v} ↔
      windowSum_ge_len_of_positive_becoming_stmt.{u, v} := by
  constructor
  · intro h Pos F w0 hpos p f start N
    have hLe := (le_iff_natLe _ _).mp
      (h Pos F (wDn w0) ((positiveWeight_wDn_iff w0).mpr hpos) p f (dnOfNat start) (dnOfNat N))
    exact Eq.subst (motive := (· ≤ Becoming.EvaluativeIndependence.windowSum w0 p f start N))
      (natOfDn_dnOfNat N)
      (Eq.subst (motive := (natOfDn (dnOfNat N) ≤ ·)) (windowSum_wDn_eq w0 p f start N) hLe)
  · intro h Pos F w0 hpos p f start N
    have hLe := h Pos F (wNat w0) ((positiveWeight_wNat_iff w0).mpr hpos) p f (natOfDn start) (natOfDn N)
    exact (le_iff_natLe _ _).mpr
      (Eq.subst (motive := (natOfDn N ≤ ·)) (windowSum_wNat_eq w0 p f start N) hLe)


-- 21. nat_positive_weight_not_uniformly_window_dominated

def nat_positive_weight_not_uniformly_window_dominated_wen_stmt : Prop :=
  ∀ (Pos : Type u) (F : Type v) (p : Pos) (f : F) (T K : DaoliKernelExport.DNat),
    DaoliKernelExport.Le (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero) K →
    ∀ (w0 : Pos → DaoliKernelExport.DNat → F → DaoliKernelExport.DNat),
      DaoliKernelExport.PositiveWeight.{u, v} Pos F w0 →
      DaoliKernelExport.WindowDominated.{u, v} Pos F w0 T
        (DaoliKernelExport.dadd (w0 p DaoliKernelExport.DNat.zero f)
          (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero)) K →
      DaoliKernelExport.DFalse

def nat_positive_weight_not_uniformly_window_dominated_becoming_stmt : Prop :=
  ∀ (Pos : Type u) (F : Type v) (p : Pos) (f : F) (T K : Nat),
    1 ≤ K →
    ∀ (w0 : Pos → Nat → F → Nat),
      Becoming.EvaluativeIndependence.PositiveWeight w0 →
      ¬ Becoming.EvaluativeIndependence.WindowDominated w0 T (w0 p 0 f + 1) K

theorem nat_positive_weight_not_uniformly_window_dominated_wen_witness :
    nat_positive_weight_not_uniformly_window_dominated_wen_stmt.{u, v} :=
  @DaoliKernelExport.nat_positive_weight_not_uniformly_window_dominated.{u, v}

theorem nat_positive_weight_not_uniformly_window_dominated_becoming_witness :
    nat_positive_weight_not_uniformly_window_dominated_becoming_stmt.{u, v} :=
  fun _ _ p f T K hK _ hpos =>
    Becoming.EvaluativeIndependence.nat_positive_weight_not_uniformly_window_dominated p f T K hK hpos

theorem nat_positive_weight_not_uniformly_window_dominated_equiv :
    nat_positive_weight_not_uniformly_window_dominated_wen_stmt.{u, v} ↔
      nat_positive_weight_not_uniformly_window_dominated_becoming_stmt.{u, v} := by
  constructor
  · intro h Pos F p f T K hK w0 hpos hDom
    have hN : DaoliKernelExport.dadd (wDn w0 p DaoliKernelExport.DNat.zero f)
        (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero) = dnOfNat (w0 p 0 f + 1) :=
      (dnOfNat_add (w0 p 0 f) 1).symm
    have hDom' := (windowDominated_wDn_iff w0 T (w0 p 0 f + 1) K).mpr hDom
    exact (dnot_iff_not _).mp
      (h Pos F p f (dnOfNat T) (dnOfNat K) ((le_dnOfNat_iff 1 K).mpr hK)
        (wDn w0) ((positiveWeight_wDn_iff w0).mpr hpos))
      (Eq.subst (motive := fun n => DaoliKernelExport.WindowDominated.{u, v} Pos F (wDn w0) (dnOfNat T) n (dnOfNat K))
        hN.symm hDom')
  · intro h Pos F p f T K hK w0 hpos hDom
    have hN : natOfDn (w0 p DaoliKernelExport.DNat.zero f) + 1 =
        natOfDn (DaoliKernelExport.dadd (w0 p DaoliKernelExport.DNat.zero f)
          (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero)) :=
      (natOfDn_dadd (w0 p DaoliKernelExport.DNat.zero f)
        (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero)).symm
    have hDom' := (windowDominated_wNat_iff w0 T
      (DaoliKernelExport.dadd (w0 p DaoliKernelExport.DNat.zero f)
        (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero)) K).mpr hDom
    exact (dnot_iff_not _).mpr
      (h Pos F p f (natOfDn T) (natOfDn K) ((le_iff_natLe (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero) K).mp hK)
        (wNat w0) ((positiveWeight_wNat_iff w0).mpr hpos))
      (Eq.subst (motive := fun n => Becoming.EvaluativeIndependence.WindowDominated (wNat w0) (natOfDn T) n (natOfDn K))
        hN.symm hDom')


-- 22. nat_positive_weight_has_nonempty_nonWindowMyopic

def nat_positive_weight_has_nonempty_nonWindowMyopic_wen_stmt : Prop :=
  ∀ (Pos : Type u) (F : Type v) (_ : Pos) (_ : F) (T K : DaoliKernelExport.DNat),
    DaoliKernelExport.Le (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero) K →
    ∀ (w0 : Pos → DaoliKernelExport.DNat → F → DaoliKernelExport.DNat),
      DaoliKernelExport.PositiveWeight.{u, v} Pos F w0 →
      DaoliKernelExport.Exists.{1} DaoliKernelExport.DNat fun N =>
        DaoliKernelExport.DAnd
          (DaoliKernelExport.Le (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero) N)
          (DaoliKernelExport.NonWindowMyopic.{u, v} Pos F w0 T N K)

def nat_positive_weight_has_nonempty_nonWindowMyopic_becoming_stmt : Prop :=
  ∀ (Pos : Type u) (F : Type v) (_ : Pos) (_ : F) (T K : Nat),
    1 ≤ K →
    ∀ (w0 : Pos → Nat → F → Nat),
      Becoming.EvaluativeIndependence.PositiveWeight w0 →
      ∃ N : Nat, 1 ≤ N ∧ Becoming.EvaluativeIndependence.NonWindowMyopic w0 T N K

theorem nat_positive_weight_has_nonempty_nonWindowMyopic_wen_witness :
    nat_positive_weight_has_nonempty_nonWindowMyopic_wen_stmt.{u, v} :=
  @DaoliKernelExport.nat_positive_weight_has_nonempty_nonWindowMyopic.{u, v}

theorem nat_positive_weight_has_nonempty_nonWindowMyopic_becoming_witness :
    nat_positive_weight_has_nonempty_nonWindowMyopic_becoming_stmt.{u, v} :=
  fun _ _ p f T K hK _ hpos =>
    Becoming.EvaluativeIndependence.nat_positive_weight_has_nonempty_nonWindowMyopic p f T K hK hpos

theorem nat_positive_weight_has_nonempty_nonWindowMyopic_equiv :
    nat_positive_weight_has_nonempty_nonWindowMyopic_wen_stmt.{u, v} ↔
      nat_positive_weight_has_nonempty_nonWindowMyopic_becoming_stmt.{u, v} := by
  constructor
  · intro h Pos F p f T K hK w0 hpos
    have ⟨N, hAnd⟩ := (dexists_iff_exists _).mp
      (h Pos F p f (dnOfNat T) (dnOfNat K) ((le_dnOfNat_iff 1 K).mpr hK)
        (wDn w0) ((positiveWeight_wDn_iff w0).mpr hpos))
    have ⟨hGe, hNWM⟩ := (dand_iff_and _ _).mp hAnd
    refine ⟨natOfDn N, (le_iff_natLe (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero) N).mp hGe, ?_⟩
    exact (nonWindowMyopic_wDn_iff w0 T (natOfDn N) K).mp
      (Eq.subst (motive := fun k => DaoliKernelExport.NonWindowMyopic.{u, v} Pos F (wDn w0) (dnOfNat T) k (dnOfNat K))
        (dnOfNat_natOfDn N).symm hNWM)
  · intro h Pos F p f T K hK w0 hpos
    have ⟨N, hGe, hNWM⟩ := h Pos F p f (natOfDn T) (natOfDn K)
      ((le_iff_natLe (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero) K).mp hK)
      (wNat w0) ((positiveWeight_wNat_iff w0).mpr hpos)
    refine DaoliKernelExport.Exists.mk (dnOfNat N) (DaoliKernelExport.DAnd.conj ((le_dnOfNat_iff 1 N).mpr hGe) ?_)
    exact (nonWindowMyopic_wNat_iff w0 T (dnOfNat N) K).mp
      (Eq.subst (motive := fun k => Becoming.EvaluativeIndependence.NonWindowMyopic (wNat w0) (natOfDn T) k (natOfDn K))
        (natOfDn_dnOfNat N).symm hNWM)


-- 23. windowSum_myopicPositiveWeightOf

def windowSum_myopicPositiveWeightOf_wen_stmt : Prop :=
  ∀ (Pos : Type u) (F : Type v) (peak T : DaoliKernelExport.DNat) (p : Pos) (f : F)
    (N : DaoliKernelExport.DNat),
    DaoliKernelExport.DEq.{1} DaoliKernelExport.DNat
      (DaoliKernelExport.windowSum.{u, v} Pos F
        (DaoliKernelExport.myopicPositiveWeightOf.{u, v} Pos F peak)
        p f (DaoliKernelExport.dadd T (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero)) N)
      N

def windowSum_myopicPositiveWeightOf_becoming_stmt : Prop :=
  ∀ (Pos : Type u) (F : Type v) (peak T : Nat) (p : Pos) (f : F) (N : Nat),
    Becoming.EvaluativeIndependence.windowSum
      (Becoming.EvaluativeIndependence.myopicPositiveWeightOf (Pos := Pos) (F := F) peak)
      p f (T + 1) N = N

theorem windowSum_myopicPositiveWeightOf_wen_witness :
    windowSum_myopicPositiveWeightOf_wen_stmt.{u, v} :=
  @DaoliKernelExport.windowSum_myopicPositiveWeightOf.{u, v}

theorem windowSum_myopicPositiveWeightOf_becoming_witness :
    windowSum_myopicPositiveWeightOf_becoming_stmt.{u, v} :=
  fun Pos F peak T p f N =>
    Becoming.EvaluativeIndependence.windowSum_myopicPositiveWeightOf (Pos := Pos) (F := F) peak T p f N

theorem windowSum_myopicPositiveWeightOf_equiv :
    windowSum_myopicPositiveWeightOf_wen_stmt.{u, v} ↔
      windowSum_myopicPositiveWeightOf_becoming_stmt.{u, v} := by
  have hSumB : ∀ (Pos : Type u) (F : Type v) (peak : DaoliKernelExport.DNat) (p : Pos) (f : F)
      (s N : Nat),
      natOfDn (DaoliKernelExport.windowSum.{u, v} Pos F
        (DaoliKernelExport.myopicPositiveWeightOf.{u, v} Pos F peak) p f (dnOfNat (s + 1)) (dnOfNat N)) =
        Becoming.EvaluativeIndependence.windowSum
          (Becoming.EvaluativeIndependence.myopicPositiveWeightOf (Pos := Pos) (F := F) (natOfDn peak))
          p f (s + 1) N := by
    intro Pos F peak p f s N
    induction N with
    | zero => rfl
    | succ k ih =>
      have hAdd : DaoliKernelExport.dadd (dnOfNat (s + 1)) (dnOfNat k) = dnOfNat (s + 1 + k) :=
        (dnOfNat_add (s + 1) k).symm
      exact (natOfDn_dadd _ _).trans
        ((congrArg (fun d => natOfDn (DaoliKernelExport.myopicPositiveWeightOf.{u, v} Pos F peak p d f) +
            natOfDn (DaoliKernelExport.windowSum.{u, v} Pos F
              (DaoliKernelExport.myopicPositiveWeightOf.{u, v} Pos F peak) p f (dnOfNat (s + 1)) (dnOfNat k))) hAdd).trans
         ((congrArg (· + natOfDn (DaoliKernelExport.windowSum.{u, v} Pos F
              (DaoliKernelExport.myopicPositiveWeightOf.{u, v} Pos F peak) p f (dnOfNat (s + 1)) (dnOfNat k)))
            (myopicWeight_nat_pt peak p (s + 1 + k) f)).trans
          (congrArg (Becoming.EvaluativeIndependence.myopicPositiveWeightOf (Pos := Pos) (F := F) (natOfDn peak) p (s + 1 + k) f + ·) ih)))
  have hSumD : ∀ (Pos : Type u) (F : Type v) (peak : Nat) (p : Pos) (f : F)
      (s N : DaoliKernelExport.DNat),
      Becoming.EvaluativeIndependence.windowSum
        (Becoming.EvaluativeIndependence.myopicPositiveWeightOf (Pos := Pos) (F := F) peak)
        p f (natOfDn s + 1) (natOfDn N) =
        natOfDn (DaoliKernelExport.windowSum.{u, v} Pos F
          (DaoliKernelExport.myopicPositiveWeightOf.{u, v} Pos F (dnOfNat peak))
          p f (DaoliKernelExport.dadd s (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero)) N) := by
    intro Pos F peak p f s N
    induction N with
    | zero => rfl
    | succ k ih =>
      have hAdd : dnOfNat (natOfDn s + 1 + natOfDn k) =
          DaoliKernelExport.dadd (DaoliKernelExport.dadd s (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero)) k :=
        (dnOfNat_add (natOfDn s + 1) (natOfDn k)).trans
          (congrArg2 DaoliKernelExport.dadd
            ((dnOfNat_add (natOfDn s) 1).trans (congrArg (DaoliKernelExport.dadd · _) (dnOfNat_natOfDn s)))
            (dnOfNat_natOfDn k))
      have hPt : Becoming.EvaluativeIndependence.myopicPositiveWeightOf (Pos := Pos) (F := F) peak
            p (natOfDn s + 1 + natOfDn k) f =
          natOfDn (DaoliKernelExport.myopicPositiveWeightOf.{u, v} Pos F (dnOfNat peak)
            p (DaoliKernelExport.dadd (DaoliKernelExport.dadd s (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero)) k) f) :=
        (natOfDn_dnOfNat _).symm.trans
          (congrArg natOfDn
            ((congrArg (fun x => dnOfNat (Becoming.EvaluativeIndependence.myopicPositiveWeightOf (Pos := Pos) (F := F) peak p x f))
                (natOfDn_dnOfNat (natOfDn s + 1 + natOfDn k)).symm).trans
              ((myopicWeight_dn_pt peak p (dnOfNat (natOfDn s + 1 + natOfDn k)) f).trans
                (congrArg (fun d => DaoliKernelExport.myopicPositiveWeightOf.{u, v} Pos F (dnOfNat peak) p d f) hAdd))))
      exact (congrArg2 (· + ·) hPt ih).trans (natOfDn_dadd _ _).symm
  constructor
  · intro h Pos F peak T p f N
    have hEq := congrArg natOfDn ((deq_iff_eq _ _).mp (h Pos F (dnOfNat peak) (dnOfNat T) p f (dnOfNat N)))
    have hT1 : DaoliKernelExport.dadd (dnOfNat T) (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero) =
        dnOfNat (T + 1) := (dnOfNat_add T 1).symm
    have h1 := (hSumB Pos F (dnOfNat peak) p f T N).symm.trans
      ((congrArg (fun d => natOfDn (DaoliKernelExport.windowSum.{u, v} Pos F
        (DaoliKernelExport.myopicPositiveWeightOf.{u, v} Pos F (dnOfNat peak)) p f d (dnOfNat N))) hT1.symm).trans
        (hEq.trans (natOfDn_dnOfNat N)))
    exact Eq.subst (motive := fun k => Becoming.EvaluativeIndependence.windowSum
      (Becoming.EvaluativeIndependence.myopicPositiveWeightOf (Pos := Pos) (F := F) k) p f (T + 1) N = N)
      (natOfDn_dnOfNat peak) h1
  · intro h Pos F peak T p f N
    have h1 := (hSumD Pos F (natOfDn peak) p f T N).symm.trans (h Pos F (natOfDn peak) (natOfDn T) p f (natOfDn N))
    have h2 := Eq.subst (motive := fun k => natOfDn (DaoliKernelExport.windowSum.{u, v} Pos F
      (DaoliKernelExport.myopicPositiveWeightOf.{u, v} Pos F k) p f
      (DaoliKernelExport.dadd T (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero)) N) = natOfDn N)
      (dnOfNat_natOfDn peak) h1
    exact (deq_iff_eq _ _).mpr (natOfDn_inj h2)


-- 24. positive_everywhere_yet_arbitrarily_myopic

def positive_everywhere_yet_arbitrarily_myopic_wen_stmt : Prop :=
  ∀ (Pos : Type u) (F : Type v) (T N K : DaoliKernelExport.DNat),
    let w0 := DaoliKernelExport.myopicPositiveWeightOf.{u, v} Pos F
      (DaoliKernelExport.dadd
        (DaoliKernelExport.mul K (DaoliKernelExport.dadd N (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero)))
        (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero))
    DaoliKernelExport.DAnd (DaoliKernelExport.PositiveWeight.{u, v} Pos F w0)
      (DaoliKernelExport.DAnd (DaoliKernelExport.HorizonDominated.{u, v} Pos F w0 T K)
        (DaoliKernelExport.DAnd (DaoliKernelExport.WindowDominated.{u, v} Pos F w0 T N K)
          (DaoliKernelExport.DAnd
            (DaoliKernelExport.NonMyopic.{u, v} Pos F w0 T K → DaoliKernelExport.DFalse)
            (DaoliKernelExport.NonWindowMyopic.{u, v} Pos F w0 T N K → DaoliKernelExport.DFalse))))

def positive_everywhere_yet_arbitrarily_myopic_becoming_stmt : Prop :=
  ∀ (Pos : Type u) (F : Type v) (T N K : Nat),
    let w0 := Becoming.EvaluativeIndependence.myopicPositiveWeightOf (Pos := Pos) (F := F) (K * (N + 1) + 1)
    Becoming.EvaluativeIndependence.PositiveWeight w0 ∧
      Becoming.EvaluativeIndependence.HorizonDominated w0 T K ∧
      Becoming.EvaluativeIndependence.WindowDominated w0 T N K ∧
      ¬ Becoming.EvaluativeIndependence.NonMyopic w0 T K ∧
      ¬ Becoming.EvaluativeIndependence.NonWindowMyopic w0 T N K

theorem positive_everywhere_yet_arbitrarily_myopic_wen_witness :
    positive_everywhere_yet_arbitrarily_myopic_wen_stmt.{u, v} :=
  @DaoliKernelExport.positive_everywhere_yet_arbitrarily_myopic.{u, v}

theorem positive_everywhere_yet_arbitrarily_myopic_becoming_witness :
    positive_everywhere_yet_arbitrarily_myopic_becoming_stmt.{u, v} :=
  fun Pos F T N K =>
    Becoming.EvaluativeIndependence.positive_everywhere_yet_arbitrarily_myopic (Pos := Pos) (F := F) T N K

theorem positive_everywhere_yet_arbitrarily_myopic_equiv :
    positive_everywhere_yet_arbitrarily_myopic_wen_stmt.{u, v} ↔
      positive_everywhere_yet_arbitrarily_myopic_becoming_stmt.{u, v} := by
  have hPeakB : ∀ T K N : Nat,
      dnOfNat (K * (N + 1) + 1) =
        DaoliKernelExport.dadd
          (DaoliKernelExport.mul (dnOfNat K)
            (DaoliKernelExport.dadd (dnOfNat N) (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero)))
          (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero) := by
    intro _ K N
    exact natOfDn_inj ((natOfDn_dnOfNat (K * (N + 1) + 1)).trans
      ((congrArg (fun x => x + 1)
          ((congrArg2 (· * ·) (natOfDn_dnOfNat K).symm
              ((congrArg (· + 1) (natOfDn_dnOfNat N).symm).trans
                (natOfDn_dadd (dnOfNat N) (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero)).symm)).trans
            (natOfDn_mul (dnOfNat K) _).symm)).trans
        (natOfDn_dadd
          (DaoliKernelExport.mul (dnOfNat K)
            (DaoliKernelExport.dadd (dnOfNat N) (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero)))
          (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero)).symm))
  have hSumEqB : ∀ (Pos : Type u) (F : Type v) (peak : Nat) (p : Pos) (f : F) (s M : Nat),
      Becoming.EvaluativeIndependence.windowSum
        (Becoming.EvaluativeIndependence.myopicPositiveWeightOf (Pos := Pos) (F := F) peak) p f (s + 1) M =
      natOfDn (DaoliKernelExport.windowSum.{u, v} Pos F
        (DaoliKernelExport.myopicPositiveWeightOf.{u, v} Pos F (dnOfNat peak)) p f
        (DaoliKernelExport.dadd (dnOfNat s) (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero)) (dnOfNat M)) := by
    intro Pos F peak p f s M
    induction M with
    | zero => rfl
    | succ k ih =>
      have hAdd : dnOfNat (s + 1 + k) =
          DaoliKernelExport.dadd
            (DaoliKernelExport.dadd (dnOfNat s) (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero))
            (dnOfNat k) :=
        (dnOfNat_add (s + 1) k).trans (congrArg (DaoliKernelExport.dadd · (dnOfNat k)) (dnOfNat_add s 1))
      have hPt : Becoming.EvaluativeIndependence.myopicPositiveWeightOf (Pos := Pos) (F := F) peak p (s + 1 + k) f =
          natOfDn (DaoliKernelExport.myopicPositiveWeightOf.{u, v} Pos F (dnOfNat peak) p
            (DaoliKernelExport.dadd
              (DaoliKernelExport.dadd (dnOfNat s) (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero))
              (dnOfNat k)) f) :=
        (natOfDn_dnOfNat _).symm.trans
          (congrArg natOfDn
            ((congrArg (fun x => dnOfNat (Becoming.EvaluativeIndependence.myopicPositiveWeightOf (Pos := Pos) (F := F) peak p x f))
                (natOfDn_dnOfNat (s + 1 + k)).symm).trans
              ((myopicWeight_dn_pt peak p (dnOfNat (s + 1 + k)) f).trans
                (congrArg (fun d => DaoliKernelExport.myopicPositiveWeightOf.{u, v} Pos F (dnOfNat peak) p d f) hAdd))))
      exact (congrArg2 (· + ·) hPt ih).trans (natOfDn_dadd _ _).symm
  have hSumEqD : ∀ (Pos : Type u) (F : Type v) (peak : DaoliKernelExport.DNat) (p : Pos) (f : F)
      (s M : DaoliKernelExport.DNat),
      natOfDn (DaoliKernelExport.windowSum.{u, v} Pos F
        (DaoliKernelExport.myopicPositiveWeightOf.{u, v} Pos F peak) p f
        (DaoliKernelExport.dadd s (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero)) M) =
      Becoming.EvaluativeIndependence.windowSum
        (Becoming.EvaluativeIndependence.myopicPositiveWeightOf (Pos := Pos) (F := F) (natOfDn peak))
        p f (natOfDn s + 1) (natOfDn M) := by
    intro Pos F peak p f s M
    induction M with
    | zero => rfl
    | succ k ih =>
      have hAdd : DaoliKernelExport.dadd
            (DaoliKernelExport.dadd s (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero)) k =
          dnOfNat (natOfDn s + 1 + natOfDn k) :=
        (congrArg2 DaoliKernelExport.dadd
          ((congrArg2 DaoliKernelExport.dadd (dnOfNat_natOfDn s).symm rfl).trans (dnOfNat_add (natOfDn s) 1).symm)
          (dnOfNat_natOfDn k).symm).trans (dnOfNat_add (natOfDn s + 1) (natOfDn k)).symm
      exact (natOfDn_dadd _ _).trans
        ((congrArg (· + _)
            ((congrArg (fun d => natOfDn (DaoliKernelExport.myopicPositiveWeightOf.{u, v} Pos F peak p d f)) hAdd).trans
              (myopicWeight_nat_pt peak p (natOfDn s + 1 + natOfDn k) f))).trans
          (congrArg (_ + ·) ih))
  constructor
  · intro h Pos F T N K
    have raw := h Pos F (dnOfNat T) (dnOfNat N) (dnOfNat K)
    have hRaw : DaoliKernelExport.DAnd
        (DaoliKernelExport.PositiveWeight.{u, v} Pos F
          (DaoliKernelExport.myopicPositiveWeightOf.{u, v} Pos F (dnOfNat (K * (N + 1) + 1))))
        (DaoliKernelExport.DAnd
          (DaoliKernelExport.HorizonDominated.{u, v} Pos F
            (DaoliKernelExport.myopicPositiveWeightOf.{u, v} Pos F (dnOfNat (K * (N + 1) + 1)))
            (dnOfNat T) (dnOfNat K))
          (DaoliKernelExport.DAnd
            (DaoliKernelExport.WindowDominated.{u, v} Pos F
              (DaoliKernelExport.myopicPositiveWeightOf.{u, v} Pos F (dnOfNat (K * (N + 1) + 1)))
              (dnOfNat T) (dnOfNat N) (dnOfNat K))
            (DaoliKernelExport.DAnd
              (DaoliKernelExport.NonMyopic.{u, v} Pos F
                (DaoliKernelExport.myopicPositiveWeightOf.{u, v} Pos F (dnOfNat (K * (N + 1) + 1)))
                (dnOfNat T) (dnOfNat K) → DaoliKernelExport.DFalse)
              (DaoliKernelExport.NonWindowMyopic.{u, v} Pos F
                (DaoliKernelExport.myopicPositiveWeightOf.{u, v} Pos F (dnOfNat (K * (N + 1) + 1)))
                (dnOfNat T) (dnOfNat N) (dnOfNat K) → DaoliKernelExport.DFalse)))) :=
      Eq.subst (motive := fun pk => DaoliKernelExport.DAnd
          (DaoliKernelExport.PositiveWeight.{u, v} Pos F (DaoliKernelExport.myopicPositiveWeightOf.{u, v} Pos F pk))
          (DaoliKernelExport.DAnd
            (DaoliKernelExport.HorizonDominated.{u, v} Pos F (DaoliKernelExport.myopicPositiveWeightOf.{u, v} Pos F pk) (dnOfNat T) (dnOfNat K))
            (DaoliKernelExport.DAnd
              (DaoliKernelExport.WindowDominated.{u, v} Pos F (DaoliKernelExport.myopicPositiveWeightOf.{u, v} Pos F pk) (dnOfNat T) (dnOfNat N) (dnOfNat K))
              (DaoliKernelExport.DAnd
                (DaoliKernelExport.NonMyopic.{u, v} Pos F (DaoliKernelExport.myopicPositiveWeightOf.{u, v} Pos F pk) (dnOfNat T) (dnOfNat K) → DaoliKernelExport.DFalse)
                (DaoliKernelExport.NonWindowMyopic.{u, v} Pos F (DaoliKernelExport.myopicPositiveWeightOf.{u, v} Pos F pk) (dnOfNat T) (dnOfNat N) (dnOfNat K) → DaoliKernelExport.DFalse)))))
        (hPeakB T K N).symm raw
    have ⟨hPos, r1⟩ := (dand_iff_and _ _).mp hRaw
    have ⟨hDom, r2⟩ := (dand_iff_and _ _).mp r1
    have ⟨hWin, r3⟩ := (dand_iff_and _ _).mp r2
    have ⟨hNotNM, hNotNWM⟩ := (dand_iff_and _ _).mp r3
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro p t f
      exact (lt_dnOfNat_iff 0 _).mp
        (Eq.subst (motive := fun k => DaoliKernelExport.Lt DaoliKernelExport.DNat.zero
            (dnOfNat (Becoming.EvaluativeIndependence.myopicPositiveWeightOf (Pos := Pos) (F := F) (K * (N + 1) + 1) p k f)))
          (natOfDn_dnOfNat t)
          (Eq.subst (motive := DaoliKernelExport.Lt DaoliKernelExport.DNat.zero)
            (myopicWeight_dn_pt (K * (N + 1) + 1) p (dnOfNat t) f).symm (hPos p (dnOfNat t) f)))
    · intro p f t hLt
      have hL := (lt_iff_natLt _ _).mp (hDom p f (dnOfNat t) ((lt_dnOfNat_iff T t).mpr hLt))
      have hPtEq : Becoming.EvaluativeIndependence.myopicPositiveWeightOf (Pos := Pos) (F := F) (K * (N + 1) + 1) p t f =
          natOfDn (DaoliKernelExport.myopicPositiveWeightOf.{u, v} Pos F (dnOfNat (K * (N + 1) + 1)) p (dnOfNat t) f) :=
        (Eq.subst (motive := fun pk => natOfDn (DaoliKernelExport.myopicPositiveWeightOf.{u, v} Pos F (dnOfNat (K * (N + 1) + 1)) p (dnOfNat t) f) =
            Becoming.EvaluativeIndependence.myopicPositiveWeightOf (Pos := Pos) (F := F) pk p t f)
          (natOfDn_dnOfNat (K * (N + 1) + 1))
          (myopicWeight_nat_pt (dnOfNat (K * (N + 1) + 1)) p t f)).symm
      have hL' : K * Becoming.EvaluativeIndependence.myopicPositiveWeightOf (Pos := Pos) (F := F) (K * (N + 1) + 1) p t f =
          natOfDn (DaoliKernelExport.mul (dnOfNat K)
            (DaoliKernelExport.myopicPositiveWeightOf.{u, v} Pos F (dnOfNat (K * (N + 1) + 1)) p (dnOfNat t) f)) :=
        (congrArg2 (· * ·) (natOfDn_dnOfNat K).symm hPtEq).trans (natOfDn_mul _ _).symm
      exact Eq.subst (motive := (· < K * (N + 1) + 1)) hL'.symm
        (Eq.subst (motive := (_ < ·)) (natOfDn_dnOfNat _) hL)
    · intro p f
      have hL := (lt_iff_natLt _ _).mp (hWin p f)
      have hEqL : K * Becoming.EvaluativeIndependence.windowSum
          (Becoming.EvaluativeIndependence.myopicPositiveWeightOf (Pos := Pos) (F := F) (K * (N + 1) + 1)) p f (T + 1) N =
          natOfDn (DaoliKernelExport.mul (dnOfNat K)
            (DaoliKernelExport.windowSum.{u, v} Pos F
              (DaoliKernelExport.myopicPositiveWeightOf.{u, v} Pos F (dnOfNat (K * (N + 1) + 1))) p f
              (DaoliKernelExport.dadd (dnOfNat T) (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero)) (dnOfNat N))) :=
        (congrArg2 (· * ·) (natOfDn_dnOfNat K).symm (hSumEqB Pos F (K * (N + 1) + 1) p f T N)).trans (natOfDn_mul _ _).symm
      exact Eq.subst (motive := (· < K * (N + 1) + 1)) hEqL.symm
        (Eq.subst (motive := (_ < ·)) (natOfDn_dnOfNat _) hL)
    · intro hNM
      exact (dnot_iff_not _).mp hNotNM (fun hD => False.elim (hNM fun p f t hLt =>
        let hV := (lt_iff_natLt _ _).mp (hD p f (dnOfNat t) ((lt_dnOfNat_iff T t).mpr hLt))
        have hPtEq : natOfDn (DaoliKernelExport.myopicPositiveWeightOf.{u, v} Pos F (dnOfNat (K * (N + 1) + 1)) p (dnOfNat t) f) =
            Becoming.EvaluativeIndependence.myopicPositiveWeightOf (Pos := Pos) (F := F) (K * (N + 1) + 1) p t f :=
          Eq.subst (motive := fun pk => natOfDn (DaoliKernelExport.myopicPositiveWeightOf.{u, v} Pos F (dnOfNat (K * (N + 1) + 1)) p (dnOfNat t) f) =
              Becoming.EvaluativeIndependence.myopicPositiveWeightOf (Pos := Pos) (F := F) pk p t f)
            (natOfDn_dnOfNat (K * (N + 1) + 1))
            (myopicWeight_nat_pt (dnOfNat (K * (N + 1) + 1)) p t f)
        Eq.subst (motive := (· < K * (N + 1) + 1))
          ((natOfDn_mul _ _).trans (congrArg2 (· * ·) (natOfDn_dnOfNat K) hPtEq))
          (Eq.subst (motive := (_ < ·)) (natOfDn_dnOfNat _) hV)))
    · intro hNWM
      exact (dnot_iff_not _).mp hNotNWM (fun hW => False.elim (hNWM fun p f =>
        let hV := (lt_iff_natLt _ _).mp (hW p f)
        Eq.subst (motive := (· < K * (N + 1) + 1))
          ((natOfDn_mul _ _).trans (congrArg2 (· * ·) (natOfDn_dnOfNat K)
            (hSumEqB Pos F (K * (N + 1) + 1) p f T N).symm))
          (Eq.subst (motive := (_ < ·)) (natOfDn_dnOfNat _) hV)))
  · intro h Pos F T N K
    have raw := h Pos F (natOfDn T) (natOfDn N) (natOfDn K)
    let pkD := DaoliKernelExport.dadd
      (DaoliKernelExport.mul K (DaoliKernelExport.dadd N (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero)))
      (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero)
    have hPkEq : natOfDn pkD = natOfDn K * (natOfDn N + 1) + 1 :=
      (natOfDn_dadd _ _).trans (congrArg (· + 1)
        ((natOfDn_mul _ _).trans (congrArg (natOfDn K * ·) (natOfDn_dadd N _))))
    have hRaw : Becoming.EvaluativeIndependence.PositiveWeight
          (Becoming.EvaluativeIndependence.myopicPositiveWeightOf (Pos := Pos) (F := F) (natOfDn pkD)) ∧
        Becoming.EvaluativeIndependence.HorizonDominated
          (Becoming.EvaluativeIndependence.myopicPositiveWeightOf (Pos := Pos) (F := F) (natOfDn pkD)) (natOfDn T) (natOfDn K) ∧
        Becoming.EvaluativeIndependence.WindowDominated
          (Becoming.EvaluativeIndependence.myopicPositiveWeightOf (Pos := Pos) (F := F) (natOfDn pkD)) (natOfDn T) (natOfDn N) (natOfDn K) ∧
        ¬ Becoming.EvaluativeIndependence.NonMyopic
          (Becoming.EvaluativeIndependence.myopicPositiveWeightOf (Pos := Pos) (F := F) (natOfDn pkD)) (natOfDn T) (natOfDn K) ∧
        ¬ Becoming.EvaluativeIndependence.NonWindowMyopic
          (Becoming.EvaluativeIndependence.myopicPositiveWeightOf (Pos := Pos) (F := F) (natOfDn pkD)) (natOfDn T) (natOfDn N) (natOfDn K) :=
      Eq.subst (motive := fun pk =>
          Becoming.EvaluativeIndependence.PositiveWeight
            (Becoming.EvaluativeIndependence.myopicPositiveWeightOf (Pos := Pos) (F := F) pk) ∧
          Becoming.EvaluativeIndependence.HorizonDominated
            (Becoming.EvaluativeIndependence.myopicPositiveWeightOf (Pos := Pos) (F := F) pk) (natOfDn T) (natOfDn K) ∧
          Becoming.EvaluativeIndependence.WindowDominated
            (Becoming.EvaluativeIndependence.myopicPositiveWeightOf (Pos := Pos) (F := F) pk) (natOfDn T) (natOfDn N) (natOfDn K) ∧
          ¬ Becoming.EvaluativeIndependence.NonMyopic
            (Becoming.EvaluativeIndependence.myopicPositiveWeightOf (Pos := Pos) (F := F) pk) (natOfDn T) (natOfDn K) ∧
          ¬ Becoming.EvaluativeIndependence.NonWindowMyopic
            (Becoming.EvaluativeIndependence.myopicPositiveWeightOf (Pos := Pos) (F := F) pk) (natOfDn T) (natOfDn N) (natOfDn K))
        hPkEq.symm raw
    have ⟨hPos, hDom, hWin, hNotNM, hNotNWM⟩ := hRaw
    refine DaoliKernelExport.DAnd.conj ?_ (DaoliKernelExport.DAnd.conj ?_ (DaoliKernelExport.DAnd.conj ?_
      (DaoliKernelExport.DAnd.conj ?_ ?_)))
    · intro p t f
      exact (lt_iff_natLt _ _).mpr
        (Eq.subst (motive := (0 < ·))
          (Eq.subst (motive := fun k => natOfDn (DaoliKernelExport.myopicPositiveWeightOf.{u, v} Pos F pkD p k f) = _)
            (dnOfNat_natOfDn t) (myopicWeight_nat_pt pkD p (natOfDn t) f)).symm
          (hPos p (natOfDn t) f))
    · intro p f t hLt
      have h1 := hDom p f (natOfDn t) ((lt_iff_natLt T t).mp hLt)
      have hEqL : natOfDn K * Becoming.EvaluativeIndependence.myopicPositiveWeightOf (Pos := Pos) (F := F) (natOfDn pkD) p (natOfDn t) f =
          natOfDn (DaoliKernelExport.mul K (DaoliKernelExport.myopicPositiveWeightOf.{u, v} Pos F pkD p t f)) :=
        (congrArg (natOfDn K * ·)
          ((myopicWeight_nat_pt pkD p (natOfDn t) f).symm.trans
            (congrArg (fun d => natOfDn (DaoliKernelExport.myopicPositiveWeightOf.{u, v} Pos F pkD p d f)) (dnOfNat_natOfDn t)))).trans
          (natOfDn_mul _ _).symm
      exact (lt_iff_natLt _ _).mpr (Eq.subst (motive := (· < natOfDn pkD)) hEqL h1)
    · intro p f
      have h1 := hWin p f
      have hEqL : natOfDn K * Becoming.EvaluativeIndependence.windowSum
            (Becoming.EvaluativeIndependence.myopicPositiveWeightOf (Pos := Pos) (F := F) (natOfDn pkD)) p f (natOfDn T + 1) (natOfDn N) =
          natOfDn (DaoliKernelExport.mul K (DaoliKernelExport.windowSum.{u, v} Pos F
            (DaoliKernelExport.myopicPositiveWeightOf.{u, v} Pos F pkD) p f
            (DaoliKernelExport.dadd T (DaoliKernelExport.DNat.succ DaoliKernelExport.DNat.zero)) N)) :=
        (congrArg (natOfDn K * ·) (hSumEqD Pos F pkD p f T N).symm).trans (natOfDn_mul _ _).symm
      exact (lt_iff_natLt _ _).mpr (Eq.subst (motive := (· < natOfDn pkD)) hEqL h1)
    · exact (dnot_iff_not _).mpr fun hNM => hNotNM fun hD =>
        (dnot_iff_not _).mp hNM fun p f t hLt =>
          (lt_iff_natLt _ _).mpr
            (Eq.subst (motive := (· < natOfDn pkD))
              ((congrArg (natOfDn K * ·)
                ((myopicWeight_nat_pt pkD p (natOfDn t) f).symm.trans
                  (congrArg (fun d => natOfDn (DaoliKernelExport.myopicPositiveWeightOf.{u, v} Pos F pkD p d f)) (dnOfNat_natOfDn t)))).trans
                (natOfDn_mul _ _).symm)
              (hD p f (natOfDn t) ((lt_iff_natLt T t).mp hLt)))
    · exact (dnot_iff_not _).mpr fun hNWM => hNotNWM fun hW =>
        (dnot_iff_not _).mp hNWM fun p f =>
          (lt_iff_natLt _ _).mpr
            (Eq.subst (motive := (· < natOfDn pkD))
              ((congrArg (natOfDn K * ·) (hSumEqD Pos F pkD p f T N).symm).trans (natOfDn_mul _ _).symm)
              (hW p f))


-- 25. nonWindowMyopic_not_entails

def nonWindowMyopic_not_entails_wen_stmt : Prop :=
  ∀ (D : Type u) (Pos : Type v) (F : Type w) (law : D → Prop) (d : D),
    law d → ∀ (T N K : DaoliKernelExport.DNat),
    (∀ d' (w0 : Pos → DaoliKernelExport.DNat → F → DaoliKernelExport.DNat),
      law d' → DaoliKernelExport.PositiveWeight.{v, w} Pos F w0 →
      DaoliKernelExport.NonWindowMyopic.{v, w} Pos F w0 T N K) →
    DaoliKernelExport.DFalse

def nonWindowMyopic_not_entails_becoming_stmt : Prop :=
  ∀ (D : Type u) (Pos : Type v) (F : Type w) (law : D → Prop) (d : D),
    law d → ∀ (T N K : Nat),
    ¬ (∀ d' (w0 : Pos → Nat → F → Nat),
      law d' → Becoming.EvaluativeIndependence.PositiveWeight w0 →
      Becoming.EvaluativeIndependence.NonWindowMyopic w0 T N K)

theorem nonWindowMyopic_not_entails_wen_witness :
    nonWindowMyopic_not_entails_wen_stmt.{u, v, w} :=
  @DaoliKernelExport.nonWindowMyopic_not_entails.{u, v, w}

theorem nonWindowMyopic_not_entails_becoming_witness :
    nonWindowMyopic_not_entails_becoming_stmt.{u, v, w} :=
  fun _ Pos F _ _ holds T N K =>
    Becoming.EvaluativeIndependence.nonWindowMyopic_not_entails (Pos := Pos) (F := F) holds T N K

theorem nonWindowMyopic_not_entails_equiv :
    nonWindowMyopic_not_entails_wen_stmt.{u, v, w} ↔
      nonWindowMyopic_not_entails_becoming_stmt.{u, v, w} := by
  constructor
  · intro h D Pos F law d holds T N K hEnt
    refine (dnot_iff_not _).mp (h D Pos F law d holds (dnOfNat T) (dnOfNat N) (dnOfNat K)) ?_
    intro d' w0 hLaw hPos
    exact (nonWindowMyopic_wNat_iff w0 (dnOfNat T) (dnOfNat N) (dnOfNat K)).mp
      (Eq.subst (motive := fun k => Becoming.EvaluativeIndependence.NonWindowMyopic (wNat w0) k (natOfDn (dnOfNat N)) (natOfDn (dnOfNat K)))
        (natOfDn_dnOfNat T).symm
        (Eq.subst (motive := fun n => Becoming.EvaluativeIndependence.NonWindowMyopic (wNat w0) T n (natOfDn (dnOfNat K)))
          (natOfDn_dnOfNat N).symm
          (Eq.subst (motive := fun k => Becoming.EvaluativeIndependence.NonWindowMyopic (wNat w0) T N k)
            (natOfDn_dnOfNat K).symm
            (hEnt d' (wNat w0) hLaw ((positiveWeight_wNat_iff w0).mpr hPos)))))
  · intro h D Pos F law d holds T N K hEnt
    refine (dnot_iff_not _).mpr (h D Pos F law d holds (natOfDn T) (natOfDn N) (natOfDn K)) ?_
    intro d' w0 hLaw hPos
    exact (nonWindowMyopic_wDn_iff w0 (natOfDn T) (natOfDn N) (natOfDn K)).mp
      (Eq.subst (motive := fun t => DaoliKernelExport.NonWindowMyopic.{v, w} Pos F (wDn w0) t (dnOfNat (natOfDn N)) (dnOfNat (natOfDn K)))
        (dnOfNat_natOfDn T).symm
        (Eq.subst (motive := fun n => DaoliKernelExport.NonWindowMyopic.{v, w} Pos F (wDn w0) T n (dnOfNat (natOfDn K)))
          (dnOfNat_natOfDn N).symm
          (Eq.subst (motive := fun k => DaoliKernelExport.NonWindowMyopic.{v, w} Pos F (wDn w0) T N k)
            (dnOfNat_natOfDn K).symm
            (hEnt d' (wDn w0) hLaw ((positiveWeight_wDn_iff w0).mpr hPos)))))


-- 26. nonMyopic_not_entails

def nonMyopic_not_entails_wen_stmt : Prop :=
  ∀ (D : Type u) (Pos : Type v) (F : Type w) (law : D → Prop) (d : D),
    law d → ∀ (T K : DaoliKernelExport.DNat),
    (∀ d' (w0 : Pos → DaoliKernelExport.DNat → F → DaoliKernelExport.DNat),
      law d' → DaoliKernelExport.PositiveWeight.{v, w} Pos F w0 →
      DaoliKernelExport.NonMyopic.{v, w} Pos F w0 T K) →
    DaoliKernelExport.DFalse

def nonMyopic_not_entails_becoming_stmt : Prop :=
  ∀ (D : Type u) (Pos : Type v) (F : Type w) (law : D → Prop) (d : D),
    law d → ∀ (T K : Nat),
    ¬ (∀ d' (w0 : Pos → Nat → F → Nat),
      law d' → Becoming.EvaluativeIndependence.PositiveWeight w0 →
      Becoming.EvaluativeIndependence.NonMyopic w0 T K)

theorem nonMyopic_not_entails_wen_witness : nonMyopic_not_entails_wen_stmt.{u, v, w} :=
  @DaoliKernelExport.nonMyopic_not_entails.{u, v, w}

theorem nonMyopic_not_entails_becoming_witness :
    nonMyopic_not_entails_becoming_stmt.{u, v, w} :=
  fun _ Pos F _ _ holds T K =>
    Becoming.EvaluativeIndependence.nonMyopic_not_entails (Pos := Pos) (F := F) holds T K

theorem nonMyopic_not_entails_equiv :
    nonMyopic_not_entails_wen_stmt.{u, v, w} ↔ nonMyopic_not_entails_becoming_stmt.{u, v, w} := by
  constructor
  · intro h D Pos F law d holds T K hEnt
    refine (dnot_iff_not _).mp (h D Pos F law d holds (dnOfNat T) (dnOfNat K)) ?_
    intro d' w0 hLaw hPos
    exact (nonMyopic_wNat_iff w0 (dnOfNat T) (dnOfNat K)).mp
      (Eq.subst (motive := fun k => Becoming.EvaluativeIndependence.NonMyopic (wNat w0) k (natOfDn (dnOfNat K)))
        (natOfDn_dnOfNat T).symm
        (Eq.subst (motive := fun k => Becoming.EvaluativeIndependence.NonMyopic (wNat w0) T k)
          (natOfDn_dnOfNat K).symm
          (hEnt d' (wNat w0) hLaw ((positiveWeight_wNat_iff w0).mpr hPos))))
  · intro h D Pos F law d holds T K hEnt
    refine (dnot_iff_not _).mpr (h D Pos F law d holds (natOfDn T) (natOfDn K)) ?_
    intro d' w0 hLaw hPos
    exact (nonMyopic_wDn_iff w0 (natOfDn T) (natOfDn K)).mp
      (Eq.subst (motive := fun t => DaoliKernelExport.NonMyopic.{v, w} Pos F (wDn w0) t (dnOfNat (natOfDn K)))
        (dnOfNat_natOfDn T).symm
        (Eq.subst (motive := fun k => DaoliKernelExport.NonMyopic.{v, w} Pos F (wDn w0) T k)
          (dnOfNat_natOfDn K).symm
          (hEnt d' (wDn w0) hLaw ((positiveWeight_wDn_iff w0).mpr hPos))))


/-! ## Section 2B: Unified Pair-Orders (Mixed Aggregation & Risk Attitudes) (38 theorems) -/

theorem sumBetter_d_iff (a b : Becoming.EvaluativeIndependence.TwoOutcomePair) :
    DaoliKernelExport.SumBetter (dPairOfPair a) (dPairOfPair b) ↔
      Becoming.EvaluativeIndependence.SumBetter a b := by
  have h1 : natOfDn (DaoliKernelExport.dadd (DaoliKernelExport.pairMin (dPairOfPair b))
      (DaoliKernelExport.pairMax (dPairOfPair b))) =
      Becoming.EvaluativeIndependence.pairMin b + Becoming.EvaluativeIndependence.pairMax b :=
    (natOfDn_dadd _ _).trans (congrArg2 (· + ·) (pairMin_dPairOfPair b) (pairMax_dPairOfPair b))
  have h2 : natOfDn (DaoliKernelExport.dadd (DaoliKernelExport.pairMin (dPairOfPair a))
      (DaoliKernelExport.pairMax (dPairOfPair a))) =
      Becoming.EvaluativeIndependence.pairMin a + Becoming.EvaluativeIndependence.pairMax a :=
    (natOfDn_dadd _ _).trans (congrArg2 (· + ·) (pairMin_dPairOfPair a) (pairMax_dPairOfPair a))
  exact ⟨fun h => Eq.subst (motive := (· < _)) h1
      (Eq.subst (motive := (_ < ·)) h2 ((lt_iff_natLt _ _).mp h)),
   fun h => (lt_iff_natLt _ _).mpr
      (Eq.subst (motive := (· < _)) h1.symm (Eq.subst (motive := (_ < ·)) h2.symm h))⟩

theorem sumBetter_b_iff (a b : DaoliKernelExport.TwoOutcomePair) :
    Becoming.EvaluativeIndependence.SumBetter (pairOfDPair a) (pairOfDPair b) ↔
      DaoliKernelExport.SumBetter a b := by
  have h := sumBetter_d_iff (pairOfDPair a) (pairOfDPair b)
  exact (Eq.subst (motive := fun x => DaoliKernelExport.SumBetter x b ↔ Becoming.EvaluativeIndependence.SumBetter (pairOfDPair a) (pairOfDPair b))
    (dPairOfPair_pairOfDPair a)
    (Eq.subst (motive := fun y => DaoliKernelExport.SumBetter (dPairOfPair (pairOfDPair a)) y ↔ Becoming.EvaluativeIndependence.SumBetter (pairOfDPair a) (pairOfDPair b))
      (dPairOfPair_pairOfDPair b) h)).symm

theorem floorBetter_d_iff (a b : Becoming.EvaluativeIndependence.TwoOutcomePair) :
    DaoliKernelExport.FloorBetter (dPairOfPair a) (dPairOfPair b) ↔
      Becoming.EvaluativeIndependence.FloorBetter a b :=
  ⟨fun h => Eq.subst (motive := (· < _)) (pairMin_dPairOfPair b)
     (Eq.subst (motive := (_ < ·)) (pairMin_dPairOfPair a) ((lt_iff_natLt _ _).mp h)),
   fun h => (lt_iff_natLt _ _).mpr
     (Eq.subst (motive := (· < _)) (pairMin_dPairOfPair b).symm
       (Eq.subst (motive := (_ < ·)) (pairMin_dPairOfPair a).symm h))⟩

theorem floorBetter_b_iff (a b : DaoliKernelExport.TwoOutcomePair) :
    Becoming.EvaluativeIndependence.FloorBetter (pairOfDPair a) (pairOfDPair b) ↔
      DaoliKernelExport.FloorBetter a b := by
  have h := floorBetter_d_iff (pairOfDPair a) (pairOfDPair b)
  exact (Eq.subst (motive := fun x => DaoliKernelExport.FloorBetter x b ↔ Becoming.EvaluativeIndependence.FloorBetter (pairOfDPair a) (pairOfDPair b))
    (dPairOfPair_pairOfDPair a)
    (Eq.subst (motive := fun y => DaoliKernelExport.FloorBetter (dPairOfPair (pairOfDPair a)) y ↔ Becoming.EvaluativeIndependence.FloorBetter (pairOfDPair a) (pairOfDPair b))
      (dPairOfPair_pairOfDPair b) h)).symm

theorem lexiMinBetter_d_iff (a b : Becoming.EvaluativeIndependence.TwoOutcomePair) :
    DaoliKernelExport.LexiMinBetter (dPairOfPair a) (dPairOfPair b) ↔
      Becoming.EvaluativeIndependence.LexiMinBetter a b := by
  constructor
  · intro h
    match (dor_iff_or _ _).mp h with
    | Or.inl hLt =>
      exact Or.inl (Eq.subst (motive := (· < _)) (pairMin_dPairOfPair b)
        (Eq.subst (motive := (_ < ·)) (pairMin_dPairOfPair a) ((lt_iff_natLt _ _).mp hLt)))
    | Or.inr hAnd =>
      have ⟨hEq, hLt⟩ := (dand_iff_and _ _).mp hAnd
      exact Or.inr
        ⟨(pairMin_dPairOfPair b).symm.trans ((congrArg natOfDn ((deq_iff_eq _ _).mp hEq)).trans (pairMin_dPairOfPair a)),
         Eq.subst (motive := (· < _)) (pairMax_dPairOfPair b)
           (Eq.subst (motive := (_ < ·)) (pairMax_dPairOfPair a) ((lt_iff_natLt _ _).mp hLt))⟩
  · intro h
    match h with
    | Or.inl hLt =>
      exact DaoliKernelExport.DOr.inl ((lt_iff_natLt _ _).mpr
        (Eq.subst (motive := (· < _)) (pairMin_dPairOfPair b).symm
          (Eq.subst (motive := (_ < ·)) (pairMin_dPairOfPair a).symm hLt)))
    | Or.inr ⟨hEq, hLt⟩ =>
      refine DaoliKernelExport.DOr.inr (DaoliKernelExport.DAnd.conj ?_ ?_)
      · exact (deq_iff_eq _ _).mpr (natOfDn_inj ((pairMin_dPairOfPair b).trans (hEq.trans (pairMin_dPairOfPair a).symm)))
      · exact (lt_iff_natLt _ _).mpr
          (Eq.subst (motive := (· < _)) (pairMax_dPairOfPair b).symm
            (Eq.subst (motive := (_ < ·)) (pairMax_dPairOfPair a).symm hLt))

theorem lexiMinBetter_b_iff (a b : DaoliKernelExport.TwoOutcomePair) :
    Becoming.EvaluativeIndependence.LexiMinBetter (pairOfDPair a) (pairOfDPair b) ↔
      DaoliKernelExport.LexiMinBetter a b := by
  have h := lexiMinBetter_d_iff (pairOfDPair a) (pairOfDPair b)
  exact (Eq.subst (motive := fun x => DaoliKernelExport.LexiMinBetter x b ↔ Becoming.EvaluativeIndependence.LexiMinBetter (pairOfDPair a) (pairOfDPair b))
    (dPairOfPair_pairOfDPair a)
    (Eq.subst (motive := fun y => DaoliKernelExport.LexiMinBetter (dPairOfPair (pairOfDPair a)) y ↔ Becoming.EvaluativeIndependence.LexiMinBetter (pairOfDPair a) (pairOfDPair b))
      (dPairOfPair_pairOfDPair b) h)).symm

theorem strictOrder_d_iff (ord : DaoliKernelExport.TwoOutcomePair → DaoliKernelExport.TwoOutcomePair → Prop) :
    DaoliKernelExport.StrictOrder.{0} DaoliKernelExport.TwoOutcomePair ord ↔
      Becoming.EvaluativeIndependence.StrictOrder (fun a b => ord (dPairOfPair a) (dPairOfPair b)) := by
  constructor
  · intro h
    have ⟨hIrr, hTr⟩ := (dand_iff_and _ _).mp h
    exact ⟨fun x hxx => (dnot_iff_not _).mp (hIrr (dPairOfPair x)) hxx,
           fun x y z hxy hyz => hTr (dPairOfPair x) (dPairOfPair y) (dPairOfPair z) hxy hyz⟩
  · intro ⟨hIrr, hTr⟩
    refine DaoliKernelExport.DAnd.conj ?_ ?_
    · intro x hxx
      exact (dnot_iff_not _).mpr (hIrr (pairOfDPair x))
        (Eq.subst (motive := fun p => ord p p) (dPairOfPair_pairOfDPair x).symm hxx)
    · intro x y z hxy hyz
      have hx := Eq.subst (motive := fun p => ord p (dPairOfPair (pairOfDPair y))) (dPairOfPair_pairOfDPair x).symm
        (Eq.subst (motive := fun q => ord x q) (dPairOfPair_pairOfDPair y).symm hxy)
      have hy := Eq.subst (motive := fun p => ord p (dPairOfPair (pairOfDPair z))) (dPairOfPair_pairOfDPair y).symm
        (Eq.subst (motive := fun q => ord y q) (dPairOfPair_pairOfDPair z).symm hyz)
      exact Eq.subst (motive := fun p => ord p z) (dPairOfPair_pairOfDPair x)
        (Eq.subst (motive := fun q => ord (dPairOfPair (pairOfDPair x)) q) (dPairOfPair_pairOfDPair z)
          (hTr (pairOfDPair x) (pairOfDPair y) (pairOfDPair z) hx hy))

theorem strictOrder_b_iff (ord : Becoming.EvaluativeIndependence.TwoOutcomePair →
    Becoming.EvaluativeIndependence.TwoOutcomePair → Prop) :
    Becoming.EvaluativeIndependence.StrictOrder ord ↔
      DaoliKernelExport.StrictOrder.{0} DaoliKernelExport.TwoOutcomePair
        (fun a b => ord (pairOfDPair a) (pairOfDPair b)) := by
  constructor
  · intro ⟨hIrr, hTr⟩
    exact DaoliKernelExport.DAnd.conj (fun x => (dnot_iff_not _).mpr (hIrr (pairOfDPair x)))
      (fun x y z hxy hyz => hTr (pairOfDPair x) (pairOfDPair y) (pairOfDPair z) hxy hyz)
  · intro h
    have ⟨hIrr, hTr⟩ := (dand_iff_and _ _).mp h
    refine ⟨fun x hxx => (dnot_iff_not _).mp (hIrr (dPairOfPair x))
        (Eq.subst (motive := fun p => ord p p) (pairOfDPair_dPairOfPair x).symm hxx),
      fun x y z hxy hyz => ?_⟩
    have hx := Eq.subst (motive := fun p => ord p (pairOfDPair (dPairOfPair y))) (pairOfDPair_dPairOfPair x).symm
      (Eq.subst (motive := fun q => ord x q) (pairOfDPair_dPairOfPair y).symm hxy)
    have hy := Eq.subst (motive := fun p => ord p (pairOfDPair (dPairOfPair z))) (pairOfDPair_dPairOfPair y).symm
      (Eq.subst (motive := fun q => ord y q) (pairOfDPair_dPairOfPair z).symm hyz)
    exact Eq.subst (motive := fun p => ord p z) (pairOfDPair_dPairOfPair x)
      (Eq.subst (motive := fun q => ord (pairOfDPair (dPairOfPair x)) q) (pairOfDPair_dPairOfPair z)
        (hTr (dPairOfPair x) (dPairOfPair y) (dPairOfPair z) hx hy))

theorem swapInvariant_d_iff (ord : DaoliKernelExport.TwoOutcomePair → DaoliKernelExport.TwoOutcomePair → Prop) :
    DaoliKernelExport.SwapInvariant ord ↔
      Becoming.EvaluativeIndependence.SwapInvariant (fun a b => ord (dPairOfPair a) (dPairOfPair b)) := by
  constructor
  · intro h a b
    have ⟨hL, hR⟩ := (dand_iff_and _ _).mp (h (dPairOfPair a) (dPairOfPair b))
    exact ⟨dand_imp_iff_iff.mp hL, dand_imp_iff_iff.mp hR⟩
  · intro h a b
    have hIff := h (pairOfDPair a) (pairOfDPair b)
    have hL := Eq.subst (motive := fun x => (ord (DaoliKernelExport.TwoOutcomePair.swap x) b ↔ ord x b))
      (dPairOfPair_pairOfDPair a)
      (Eq.subst (motive := fun y => (ord (DaoliKernelExport.TwoOutcomePair.swap (dPairOfPair (pairOfDPair a))) y ↔ ord (dPairOfPair (pairOfDPair a)) y))
        (dPairOfPair_pairOfDPair b) hIff.1)
    have hR := Eq.subst (motive := fun x => (ord x (DaoliKernelExport.TwoOutcomePair.swap b) ↔ ord x b))
      (dPairOfPair_pairOfDPair a)
      (Eq.subst (motive := fun y => (ord (dPairOfPair (pairOfDPair a)) (DaoliKernelExport.TwoOutcomePair.swap y) ↔ ord (dPairOfPair (pairOfDPair a)) y))
        (dPairOfPair_pairOfDPair b) hIff.2)
    exact DaoliKernelExport.DAnd.conj (dand_imp_iff_iff.mpr hL) (dand_imp_iff_iff.mpr hR)

theorem swapInvariant_b_iff (ord : Becoming.EvaluativeIndependence.TwoOutcomePair →
    Becoming.EvaluativeIndependence.TwoOutcomePair → Prop) :
    Becoming.EvaluativeIndependence.SwapInvariant ord ↔
      DaoliKernelExport.SwapInvariant (fun a b => ord (pairOfDPair a) (pairOfDPair b)) := by
  constructor
  · intro h a b
    exact DaoliKernelExport.DAnd.conj (dand_imp_iff_iff.mpr (h (pairOfDPair a) (pairOfDPair b)).1)
      (dand_imp_iff_iff.mpr (h (pairOfDPair a) (pairOfDPair b)).2)
  · intro h a b
    have ⟨hL, hR⟩ := (dand_iff_and _ _).mp (h (dPairOfPair a) (dPairOfPair b))
    have hL' := dand_imp_iff_iff.mp hL
    have hR' := dand_imp_iff_iff.mp hR
    exact
      ⟨Eq.subst (motive := fun x => (ord x.swap b ↔ ord x b))
         (pairOfDPair_dPairOfPair a)
         (Eq.subst (motive := fun y => (ord (pairOfDPair (dPairOfPair a)).swap y ↔ ord (pairOfDPair (dPairOfPair a)) y))
           (pairOfDPair_dPairOfPair b) hL'),
       Eq.subst (motive := fun x => (ord x b.swap ↔ ord x b))
         (pairOfDPair_dPairOfPair a)
         (Eq.subst (motive := fun y => (ord (pairOfDPair (dPairOfPair a)) y.swap ↔ ord (pairOfDPair (dPairOfPair a)) y))
           (pairOfDPair_dPairOfPair b) hR')⟩

theorem sortedMonotone_d_iff (ord : DaoliKernelExport.TwoOutcomePair → DaoliKernelExport.TwoOutcomePair → Prop) :
    DaoliKernelExport.SortedMonotone ord ↔
      Becoming.EvaluativeIndependence.SortedMonotone (fun a b => ord (dPairOfPair a) (dPairOfPair b)) := by
  constructor
  · intro h a b ⟨hMin, hMax, hStrict⟩
    have hMin' : DaoliKernelExport.Le (DaoliKernelExport.pairMin (dPairOfPair b)) (DaoliKernelExport.pairMin (dPairOfPair a)) :=
      (le_iff_natLe _ _).mpr (Eq.subst (motive := (· ≤ _)) (pairMin_dPairOfPair b).symm
        (Eq.subst (motive := (_ ≤ ·)) (pairMin_dPairOfPair a).symm hMin))
    have hMax' : DaoliKernelExport.Le (DaoliKernelExport.pairMax (dPairOfPair b)) (DaoliKernelExport.pairMax (dPairOfPair a)) :=
      (le_iff_natLe _ _).mpr (Eq.subst (motive := (· ≤ _)) (pairMax_dPairOfPair b).symm
        (Eq.subst (motive := (_ ≤ ·)) (pairMax_dPairOfPair a).symm hMax))
    have hStrict' : DaoliKernelExport.DOr
        (DaoliKernelExport.Lt (DaoliKernelExport.pairMin (dPairOfPair b)) (DaoliKernelExport.pairMin (dPairOfPair a)))
        (DaoliKernelExport.Lt (DaoliKernelExport.pairMax (dPairOfPair b)) (DaoliKernelExport.pairMax (dPairOfPair a))) :=
      match hStrict with
      | Or.inl hLt => DaoliKernelExport.DOr.inl ((lt_iff_natLt _ _).mpr
          (Eq.subst (motive := (· < _)) (pairMin_dPairOfPair b).symm
            (Eq.subst (motive := (_ < ·)) (pairMin_dPairOfPair a).symm hLt)))
      | Or.inr hLt => DaoliKernelExport.DOr.inr ((lt_iff_natLt _ _).mpr
          (Eq.subst (motive := (· < _)) (pairMax_dPairOfPair b).symm
            (Eq.subst (motive := (_ < ·)) (pairMax_dPairOfPair a).symm hLt)))
    exact h (dPairOfPair a) (dPairOfPair b)
      (DaoliKernelExport.DAnd.conj hMin' (DaoliKernelExport.DAnd.conj hMax' hStrict'))
  · intro h a b hCond
    have ⟨hMin, rest⟩ := (dand_iff_and _ _).mp hCond
    have ⟨hMax, hStrict⟩ := (dand_iff_and _ _).mp rest
    have hMin' : Becoming.EvaluativeIndependence.pairMin (pairOfDPair b) ≤
        Becoming.EvaluativeIndependence.pairMin (pairOfDPair a) :=
      Eq.subst (motive := (· ≤ _)) (natOfDn_pairMin b)
        (Eq.subst (motive := (_ ≤ ·)) (natOfDn_pairMin a) ((le_iff_natLe _ _).mp hMin))
    have hMax' : Becoming.EvaluativeIndependence.pairMax (pairOfDPair b) ≤
        Becoming.EvaluativeIndependence.pairMax (pairOfDPair a) :=
      Eq.subst (motive := (· ≤ _)) (natOfDn_pairMax b)
        (Eq.subst (motive := (_ ≤ ·)) (natOfDn_pairMax a) ((le_iff_natLe _ _).mp hMax))
    have hStrict' := match (dor_iff_or _ _).mp hStrict with
      | Or.inl hLt => Or.inl (Eq.subst (motive := (· < _)) (natOfDn_pairMin b)
          (Eq.subst (motive := (_ < ·)) (natOfDn_pairMin a) ((lt_iff_natLt _ _).mp hLt)))
      | Or.inr hLt => Or.inr (Eq.subst (motive := (· < _)) (natOfDn_pairMax b)
          (Eq.subst (motive := (_ < ·)) (natOfDn_pairMax a) ((lt_iff_natLt _ _).mp hLt)))
    have hRes := h (pairOfDPair a) (pairOfDPair b) ⟨hMin', hMax', hStrict'⟩
    exact Eq.subst (motive := fun x => ord x b) (dPairOfPair_pairOfDPair a)
      (Eq.subst (motive := ord (dPairOfPair (pairOfDPair a))) (dPairOfPair_pairOfDPair b) hRes)

theorem sortedMonotone_b_iff (ord : Becoming.EvaluativeIndependence.TwoOutcomePair →
    Becoming.EvaluativeIndependence.TwoOutcomePair → Prop) :
    Becoming.EvaluativeIndependence.SortedMonotone ord ↔
      DaoliKernelExport.SortedMonotone (fun a b => ord (pairOfDPair a) (pairOfDPair b)) := by
  constructor
  · intro h a b hCond
    have ⟨hMin, rest⟩ := (dand_iff_and _ _).mp hCond
    have ⟨hMax, hStrict⟩ := (dand_iff_and _ _).mp rest
    have hMin' := Eq.subst (motive := (· ≤ _)) (natOfDn_pairMin b)
      (Eq.subst (motive := (_ ≤ ·)) (natOfDn_pairMin a) ((le_iff_natLe _ _).mp hMin))
    have hMax' := Eq.subst (motive := (· ≤ _)) (natOfDn_pairMax b)
      (Eq.subst (motive := (_ ≤ ·)) (natOfDn_pairMax a) ((le_iff_natLe _ _).mp hMax))
    have hStrict' := match (dor_iff_or _ _).mp hStrict with
      | Or.inl hLt => Or.inl (Eq.subst (motive := (· < _)) (natOfDn_pairMin b)
          (Eq.subst (motive := (_ < ·)) (natOfDn_pairMin a) ((lt_iff_natLt _ _).mp hLt)))
      | Or.inr hLt => Or.inr (Eq.subst (motive := (· < _)) (natOfDn_pairMax b)
          (Eq.subst (motive := (_ < ·)) (natOfDn_pairMax a) ((lt_iff_natLt _ _).mp hLt)))
    exact h (pairOfDPair a) (pairOfDPair b) ⟨hMin', hMax', hStrict'⟩
  · intro h a b ⟨hMin, hMax, hStrict⟩
    have hMin' : DaoliKernelExport.Le (DaoliKernelExport.pairMin (dPairOfPair b)) (DaoliKernelExport.pairMin (dPairOfPair a)) :=
      (le_iff_natLe _ _).mpr (Eq.subst (motive := (· ≤ _)) (pairMin_dPairOfPair b).symm
        (Eq.subst (motive := (_ ≤ ·)) (pairMin_dPairOfPair a).symm hMin))
    have hMax' : DaoliKernelExport.Le (DaoliKernelExport.pairMax (dPairOfPair b)) (DaoliKernelExport.pairMax (dPairOfPair a)) :=
      (le_iff_natLe _ _).mpr (Eq.subst (motive := (· ≤ _)) (pairMax_dPairOfPair b).symm
        (Eq.subst (motive := (_ ≤ ·)) (pairMax_dPairOfPair a).symm hMax))
    have hStrict' := match hStrict with
      | Or.inl hLt => DaoliKernelExport.DOr.inl ((lt_iff_natLt _ _).mpr
          (Eq.subst (motive := (· < _)) (pairMin_dPairOfPair b).symm
            (Eq.subst (motive := (_ < ·)) (pairMin_dPairOfPair a).symm hLt)))
      | Or.inr hLt => DaoliKernelExport.DOr.inr ((lt_iff_natLt _ _).mpr
          (Eq.subst (motive := (· < _)) (pairMax_dPairOfPair b).symm
            (Eq.subst (motive := (_ < ·)) (pairMax_dPairOfPair a).symm hLt)))
    have hRes := h (dPairOfPair a) (dPairOfPair b)
      (DaoliKernelExport.DAnd.conj hMin' (DaoliKernelExport.DAnd.conj hMax' hStrict'))
    exact Eq.subst (motive := fun x => ord x b) (pairOfDPair_dPairOfPair a)
      (Eq.subst (motive := ord (pairOfDPair (dPairOfPair a))) (pairOfDPair_dPairOfPair b) hRes)

theorem componentMonotone_d_iff (ord : DaoliKernelExport.TwoOutcomePair → DaoliKernelExport.TwoOutcomePair → Prop) :
    DaoliKernelExport.ComponentMonotone ord ↔
      Becoming.EvaluativeIndependence.ComponentMonotone (fun a b => ord (dPairOfPair a) (dPairOfPair b)) := by
  constructor
  · intro h a b ⟨h1, h2, hStrict⟩
    have hStrict' := match hStrict with
      | Or.inl hLt => DaoliKernelExport.DOr.inl ((lt_dnOfNat_iff b.first a.first).mpr hLt)
      | Or.inr hLt => DaoliKernelExport.DOr.inr ((lt_dnOfNat_iff b.second a.second).mpr hLt)
    exact h (dPairOfPair a) (dPairOfPair b)
      (DaoliKernelExport.DAnd.conj ((le_dnOfNat_iff b.first a.first).mpr h1)
        (DaoliKernelExport.DAnd.conj ((le_dnOfNat_iff b.second a.second).mpr h2) hStrict'))
  · intro h a b hCond
    have ⟨h1, rest⟩ := (dand_iff_and _ _).mp hCond
    have ⟨h2, hStrict⟩ := (dand_iff_and _ _).mp rest
    have hStrict' := match (dor_iff_or _ _).mp hStrict with
      | Or.inl hLt => Or.inl ((lt_iff_natLt _ _).mp hLt)
      | Or.inr hLt => Or.inr ((lt_iff_natLt _ _).mp hLt)
    have hRes := h (pairOfDPair a) (pairOfDPair b)
      ⟨(le_iff_natLe _ _).mp h1, (le_iff_natLe _ _).mp h2, hStrict'⟩
    exact Eq.subst (motive := fun x => ord x b) (dPairOfPair_pairOfDPair a)
      (Eq.subst (motive := ord (dPairOfPair (pairOfDPair a))) (dPairOfPair_pairOfDPair b) hRes)

theorem componentMonotone_b_iff (ord : Becoming.EvaluativeIndependence.TwoOutcomePair →
    Becoming.EvaluativeIndependence.TwoOutcomePair → Prop) :
    Becoming.EvaluativeIndependence.ComponentMonotone ord ↔
      DaoliKernelExport.ComponentMonotone (fun a b => ord (pairOfDPair a) (pairOfDPair b)) := by
  constructor
  · intro h a b hCond
    have ⟨h1, rest⟩ := (dand_iff_and _ _).mp hCond
    have ⟨h2, hStrict⟩ := (dand_iff_and _ _).mp rest
    have hStrict' := match (dor_iff_or _ _).mp hStrict with
      | Or.inl hLt => Or.inl ((lt_iff_natLt _ _).mp hLt)
      | Or.inr hLt => Or.inr ((lt_iff_natLt _ _).mp hLt)
    exact h (pairOfDPair a) (pairOfDPair b) ⟨(le_iff_natLe _ _).mp h1, (le_iff_natLe _ _).mp h2, hStrict'⟩
  · intro h a b ⟨h1, h2, hStrict⟩
    have hStrict' := match hStrict with
      | Or.inl hLt => DaoliKernelExport.DOr.inl ((lt_dnOfNat_iff b.first a.first).mpr hLt)
      | Or.inr hLt => DaoliKernelExport.DOr.inr ((lt_dnOfNat_iff b.second a.second).mpr hLt)
    have hRes := h (dPairOfPair a) (dPairOfPair b)
      (DaoliKernelExport.DAnd.conj ((le_dnOfNat_iff b.first a.first).mpr h1)
        (DaoliKernelExport.DAnd.conj ((le_dnOfNat_iff b.second a.second).mpr h2) hStrict'))
    exact Eq.subst (motive := fun x => ord x b) (pairOfDPair_dPairOfPair a)
      (Eq.subst (motive := ord (pairOfDPair (dPairOfPair a))) (pairOfDPair_dPairOfPair b) hRes)

theorem mixedCourses_d_iff (a b : Becoming.EvaluativeIndependence.TwoPartyProfile) :
    DaoliKernelExport.MixedCourses (dPairOfPair a) (dPairOfPair b) ↔
      Becoming.EvaluativeIndependence.MixedCourses a b := by
  constructor
  · intro h
    match (dor_iff_or _ _).mp h with
    | Or.inl hAnd =>
      have ⟨h1, h2⟩ := (dand_iff_and _ _).mp hAnd
      exact Or.inl ⟨(lt_dnOfNat_iff _ _).mp h1, (lt_dnOfNat_iff _ _).mp h2⟩
    | Or.inr hAnd =>
      have ⟨h1, h2⟩ := (dand_iff_and _ _).mp hAnd
      exact Or.inr ⟨(lt_dnOfNat_iff _ _).mp h1, (lt_dnOfNat_iff _ _).mp h2⟩
  · intro h
    match h with
    | Or.inl ⟨h1, h2⟩ =>
      exact DaoliKernelExport.DOr.inl
        (DaoliKernelExport.DAnd.conj ((lt_dnOfNat_iff _ _).mpr h1) ((lt_dnOfNat_iff _ _).mpr h2))
    | Or.inr ⟨h1, h2⟩ =>
      exact DaoliKernelExport.DOr.inr
        (DaoliKernelExport.DAnd.conj ((lt_dnOfNat_iff _ _).mpr h1) ((lt_dnOfNat_iff _ _).mpr h2))

theorem bothSupported_d_iff (a : Becoming.EvaluativeIndependence.TwoPartyProfile) :
    DaoliKernelExport.BothSupported (dPairOfPair a) ↔
      Becoming.EvaluativeIndependence.BothSupported a :=
  ⟨fun h =>
     have ⟨h1, h2⟩ := (dand_iff_and _ _).mp h
     ⟨(lt_dnOfNat_iff 0 _).mp h1, (lt_dnOfNat_iff 0 _).mp h2⟩,
   fun ⟨h1, h2⟩ =>
     DaoliKernelExport.DAnd.conj ((lt_dnOfNat_iff 0 _).mpr h1) ((lt_dnOfNat_iff 0 _).mpr h2)⟩

theorem bothSupported_b_iff (a : DaoliKernelExport.TwoPartyProfile) :
    Becoming.EvaluativeIndependence.BothSupported (pairOfDPair a) ↔
      DaoliKernelExport.BothSupported a :=
  ⟨fun ⟨h1, h2⟩ =>
     DaoliKernelExport.DAnd.conj ((lt_iff_natLt _ _).mpr h1) ((lt_iff_natLt _ _).mpr h2),
   fun h =>
     have ⟨h1, h2⟩ := (dand_iff_and _ _).mp h
     ⟨(lt_iff_natLt _ _).mp h1, (lt_iff_natLt _ _).mp h2⟩⟩


-- 27. pairMin_le_left

def pairMin_le_left_wen_stmt : Prop :=
  ∀ a : DaoliKernelExport.TwoOutcomePair,
    DaoliKernelExport.Le (DaoliKernelExport.pairMin a) (DaoliKernelExport.TwoOutcomePair.first a)

def pairMin_le_left_becoming_stmt : Prop :=
  ∀ a : Becoming.EvaluativeIndependence.TwoOutcomePair,
    Becoming.EvaluativeIndependence.pairMin a ≤ a.first

theorem pairMin_le_left_wen_witness : pairMin_le_left_wen_stmt :=
  DaoliKernelExport.pairMin_le_left

theorem pairMin_le_left_becoming_witness : pairMin_le_left_becoming_stmt :=
  Becoming.EvaluativeIndependence.pairMin_le_left

theorem pairMin_le_left_equiv : pairMin_le_left_wen_stmt ↔ pairMin_le_left_becoming_stmt := by
  constructor
  · intro h a
    have hLe := (le_iff_natLe _ _).mp (h (dPairOfPair a))
    exact Eq.subst (motive := (· ≤ a.first)) (pairMin_dPairOfPair a)
      (Eq.subst (motive := (natOfDn (DaoliKernelExport.pairMin (dPairOfPair a)) ≤ ·))
        (natOfDn_dnOfNat a.first) hLe)
  · intro h a
    exact (le_iff_natLe _ _).mpr
      (Eq.subst (motive := (· ≤ natOfDn (DaoliKernelExport.TwoOutcomePair.first a)))
        (natOfDn_pairMin a).symm (h (pairOfDPair a)))


-- 28. pairMin_le_right

def pairMin_le_right_wen_stmt : Prop :=
  ∀ a : DaoliKernelExport.TwoOutcomePair,
    DaoliKernelExport.Le (DaoliKernelExport.pairMin a) (DaoliKernelExport.TwoOutcomePair.second a)

def pairMin_le_right_becoming_stmt : Prop :=
  ∀ a : Becoming.EvaluativeIndependence.TwoOutcomePair,
    Becoming.EvaluativeIndependence.pairMin a ≤ a.second

theorem pairMin_le_right_wen_witness : pairMin_le_right_wen_stmt :=
  DaoliKernelExport.pairMin_le_right

theorem pairMin_le_right_becoming_witness : pairMin_le_right_becoming_stmt :=
  Becoming.EvaluativeIndependence.pairMin_le_right

theorem pairMin_le_right_equiv : pairMin_le_right_wen_stmt ↔ pairMin_le_right_becoming_stmt := by
  constructor
  · intro h a
    have hLe := (le_iff_natLe _ _).mp (h (dPairOfPair a))
    exact Eq.subst (motive := (· ≤ a.second)) (pairMin_dPairOfPair a)
      (Eq.subst (motive := (natOfDn (DaoliKernelExport.pairMin (dPairOfPair a)) ≤ ·))
        (natOfDn_dnOfNat a.second) hLe)
  · intro h a
    exact (le_iff_natLe _ _).mpr
      (Eq.subst (motive := (· ≤ natOfDn (DaoliKernelExport.TwoOutcomePair.second a)))
        (natOfDn_pairMin a).symm (h (pairOfDPair a)))


-- 29. le_pairMin

def le_pairMin_wen_stmt : Prop :=
  ∀ (m : DaoliKernelExport.DNat) (a : DaoliKernelExport.TwoOutcomePair),
    DaoliKernelExport.Le m (DaoliKernelExport.TwoOutcomePair.first a) →
    DaoliKernelExport.Le m (DaoliKernelExport.TwoOutcomePair.second a) →
    DaoliKernelExport.Le m (DaoliKernelExport.pairMin a)

def le_pairMin_becoming_stmt : Prop :=
  ∀ (m : Nat) (a : Becoming.EvaluativeIndependence.TwoOutcomePair),
    m ≤ a.first → m ≤ a.second → m ≤ Becoming.EvaluativeIndependence.pairMin a

theorem le_pairMin_wen_witness : le_pairMin_wen_stmt :=
  DaoliKernelExport.le_pairMin

theorem le_pairMin_becoming_witness : le_pairMin_becoming_stmt :=
  fun _ _ h1 h2 => Becoming.EvaluativeIndependence.le_pairMin h1 h2

theorem le_pairMin_equiv : le_pairMin_wen_stmt ↔ le_pairMin_becoming_stmt := by
  constructor
  · intro h m a h1 h2
    have hRes := (le_iff_natLe _ _).mp
      (h (dnOfNat m) (dPairOfPair a) ((le_dnOfNat_iff _ _).mpr h1) ((le_dnOfNat_iff _ _).mpr h2))
    exact Eq.subst (motive := (· ≤ Becoming.EvaluativeIndependence.pairMin a)) (natOfDn_dnOfNat m)
      (Eq.subst (motive := (natOfDn (dnOfNat m) ≤ ·)) (pairMin_dPairOfPair a) hRes)
  · intro h m a h1 h2
    exact (le_iff_natLe _ _).mpr
      (Eq.subst (motive := (natOfDn m ≤ ·)) (natOfDn_pairMin a).symm
        (h (natOfDn m) (pairOfDPair a) (natLe_of_le h1) (natLe_of_le h2)))


-- 30. pairMax_ge_left

def pairMax_ge_left_wen_stmt : Prop :=
  ∀ a : DaoliKernelExport.TwoOutcomePair,
    DaoliKernelExport.Le (DaoliKernelExport.TwoOutcomePair.first a) (DaoliKernelExport.pairMax a)

def pairMax_ge_left_becoming_stmt : Prop :=
  ∀ a : Becoming.EvaluativeIndependence.TwoOutcomePair,
    a.first ≤ Becoming.EvaluativeIndependence.pairMax a

theorem pairMax_ge_left_wen_witness : pairMax_ge_left_wen_stmt :=
  DaoliKernelExport.pairMax_ge_left

theorem pairMax_ge_left_becoming_witness : pairMax_ge_left_becoming_stmt :=
  Becoming.EvaluativeIndependence.pairMax_ge_left

theorem pairMax_ge_left_equiv : pairMax_ge_left_wen_stmt ↔ pairMax_ge_left_becoming_stmt := by
  constructor
  · intro h a
    have hLe := (le_iff_natLe _ _).mp (h (dPairOfPair a))
    exact Eq.subst (motive := (· ≤ Becoming.EvaluativeIndependence.pairMax a)) (natOfDn_dnOfNat a.first)
      (Eq.subst (motive := (natOfDn (dnOfNat a.first) ≤ ·)) (pairMax_dPairOfPair a) hLe)
  · intro h a
    exact (le_iff_natLe _ _).mpr
      (Eq.subst (motive := (natOfDn (DaoliKernelExport.TwoOutcomePair.first a) ≤ ·))
        (natOfDn_pairMax a).symm (h (pairOfDPair a)))


-- 31. pairMax_ge_right

def pairMax_ge_right_wen_stmt : Prop :=
  ∀ a : DaoliKernelExport.TwoOutcomePair,
    DaoliKernelExport.Le (DaoliKernelExport.TwoOutcomePair.second a) (DaoliKernelExport.pairMax a)

def pairMax_ge_right_becoming_stmt : Prop :=
  ∀ a : Becoming.EvaluativeIndependence.TwoOutcomePair,
    a.second ≤ Becoming.EvaluativeIndependence.pairMax a

theorem pairMax_ge_right_wen_witness : pairMax_ge_right_wen_stmt :=
  DaoliKernelExport.pairMax_ge_right

theorem pairMax_ge_right_becoming_witness : pairMax_ge_right_becoming_stmt :=
  Becoming.EvaluativeIndependence.pairMax_ge_right

theorem pairMax_ge_right_equiv : pairMax_ge_right_wen_stmt ↔ pairMax_ge_right_becoming_stmt := by
  constructor
  · intro h a
    have hLe := (le_iff_natLe _ _).mp (h (dPairOfPair a))
    exact Eq.subst (motive := (· ≤ Becoming.EvaluativeIndependence.pairMax a)) (natOfDn_dnOfNat a.second)
      (Eq.subst (motive := (natOfDn (dnOfNat a.second) ≤ ·)) (pairMax_dPairOfPair a) hLe)
  · intro h a
    exact (le_iff_natLe _ _).mpr
      (Eq.subst (motive := (natOfDn (DaoliKernelExport.TwoOutcomePair.second a) ≤ ·))
        (natOfDn_pairMax a).symm (h (pairOfDPair a)))


-- 32. pairMax_le

def pairMax_le_wen_stmt : Prop :=
  ∀ (m : DaoliKernelExport.DNat) (a : DaoliKernelExport.TwoOutcomePair),
    DaoliKernelExport.Le (DaoliKernelExport.TwoOutcomePair.first a) m →
    DaoliKernelExport.Le (DaoliKernelExport.TwoOutcomePair.second a) m →
    DaoliKernelExport.Le (DaoliKernelExport.pairMax a) m

def pairMax_le_becoming_stmt : Prop :=
  ∀ (m : Nat) (a : Becoming.EvaluativeIndependence.TwoOutcomePair),
    a.first ≤ m → a.second ≤ m → Becoming.EvaluativeIndependence.pairMax a ≤ m

theorem pairMax_le_wen_witness : pairMax_le_wen_stmt :=
  DaoliKernelExport.pairMax_le

theorem pairMax_le_becoming_witness : pairMax_le_becoming_stmt :=
  fun _ _ h1 h2 => Becoming.EvaluativeIndependence.pairMax_le h1 h2

theorem pairMax_le_equiv : pairMax_le_wen_stmt ↔ pairMax_le_becoming_stmt := by
  constructor
  · intro h m a h1 h2
    have hRes := (le_iff_natLe _ _).mp
      (h (dnOfNat m) (dPairOfPair a) ((le_dnOfNat_iff _ _).mpr h1) ((le_dnOfNat_iff _ _).mpr h2))
    exact Eq.subst (motive := (· ≤ m)) (pairMax_dPairOfPair a)
      (Eq.subst (motive := (natOfDn (DaoliKernelExport.pairMax (dPairOfPair a)) ≤ ·))
        (natOfDn_dnOfNat m) hRes)
  · intro h m a h1 h2
    exact (le_iff_natLe _ _).mpr
      (Eq.subst (motive := (· ≤ natOfDn m)) (natOfDn_pairMax a).symm
        (h (natOfDn m) (pairOfDPair a) (natLe_of_le h1) (natLe_of_le h2)))


-- 33. pairMin_swap

def pairMin_swap_wen_stmt : Prop :=
  ∀ a : DaoliKernelExport.TwoOutcomePair,
    DaoliKernelExport.DEq.{1} DaoliKernelExport.DNat
      (DaoliKernelExport.pairMin (DaoliKernelExport.TwoOutcomePair.swap a))
      (DaoliKernelExport.pairMin a)

def pairMin_swap_becoming_stmt : Prop :=
  ∀ a : Becoming.EvaluativeIndependence.TwoOutcomePair,
    Becoming.EvaluativeIndependence.pairMin a.swap = Becoming.EvaluativeIndependence.pairMin a

theorem pairMin_swap_wen_witness : pairMin_swap_wen_stmt :=
  DaoliKernelExport.pairMin_swap

theorem pairMin_swap_becoming_witness : pairMin_swap_becoming_stmt :=
  Becoming.EvaluativeIndependence.pairMin_swap

theorem pairMin_swap_equiv : pairMin_swap_wen_stmt ↔ pairMin_swap_becoming_stmt := by
  constructor
  · intro h a
    have hEq := congrArg natOfDn ((deq_iff_eq _ _).mp (h (dPairOfPair a)))
    exact (pairMin_dPairOfPair a.swap).symm.trans
      ((congrArg (fun p => natOfDn (DaoliKernelExport.pairMin p)) (swap_dPairOfPair a).symm).trans
        (hEq.trans (pairMin_dPairOfPair a)))
  · intro h a
    exact (deq_iff_eq _ _).mpr (natOfDn_inj
      ((natOfDn_pairMin _).trans ((congrArg Becoming.EvaluativeIndependence.pairMin (swap_pairOfDPair a).symm).trans
        ((h (pairOfDPair a)).trans (natOfDn_pairMin a).symm))))


-- 34. pairMax_swap

def pairMax_swap_wen_stmt : Prop :=
  ∀ a : DaoliKernelExport.TwoOutcomePair,
    DaoliKernelExport.DEq.{1} DaoliKernelExport.DNat
      (DaoliKernelExport.pairMax (DaoliKernelExport.TwoOutcomePair.swap a))
      (DaoliKernelExport.pairMax a)

def pairMax_swap_becoming_stmt : Prop :=
  ∀ a : Becoming.EvaluativeIndependence.TwoOutcomePair,
    Becoming.EvaluativeIndependence.pairMax a.swap = Becoming.EvaluativeIndependence.pairMax a

theorem pairMax_swap_wen_witness : pairMax_swap_wen_stmt :=
  DaoliKernelExport.pairMax_swap

theorem pairMax_swap_becoming_witness : pairMax_swap_becoming_stmt :=
  Becoming.EvaluativeIndependence.pairMax_swap

theorem pairMax_swap_equiv : pairMax_swap_wen_stmt ↔ pairMax_swap_becoming_stmt := by
  constructor
  · intro h a
    have hEq := congrArg natOfDn ((deq_iff_eq _ _).mp (h (dPairOfPair a)))
    exact (pairMax_dPairOfPair a.swap).symm.trans
      ((congrArg (fun p => natOfDn (DaoliKernelExport.pairMax p)) (swap_dPairOfPair a).symm).trans
        (hEq.trans (pairMax_dPairOfPair a)))
  · intro h a
    exact (deq_iff_eq _ _).mpr (natOfDn_inj
      ((natOfDn_pairMax _).trans ((congrArg Becoming.EvaluativeIndependence.pairMax (swap_pairOfDPair a).symm).trans
        ((h (pairOfDPair a)).trans (natOfDn_pairMax a).symm))))


-- 35. pairMin_add_pairMax

def pairMin_add_pairMax_wen_stmt : Prop :=
  ∀ a : DaoliKernelExport.TwoOutcomePair,
    DaoliKernelExport.DEq.{1} DaoliKernelExport.DNat
      (DaoliKernelExport.dadd (DaoliKernelExport.pairMin a) (DaoliKernelExport.pairMax a))
      (DaoliKernelExport.dadd (DaoliKernelExport.TwoOutcomePair.first a)
        (DaoliKernelExport.TwoOutcomePair.second a))

def pairMin_add_pairMax_becoming_stmt : Prop :=
  ∀ a : Becoming.EvaluativeIndependence.TwoOutcomePair,
    Becoming.EvaluativeIndependence.pairMin a + Becoming.EvaluativeIndependence.pairMax a =
      a.first + a.second

theorem pairMin_add_pairMax_wen_witness : pairMin_add_pairMax_wen_stmt :=
  DaoliKernelExport.pairMin_add_pairMax

theorem pairMin_add_pairMax_becoming_witness : pairMin_add_pairMax_becoming_stmt :=
  Becoming.EvaluativeIndependence.pairMin_add_pairMax

theorem pairMin_add_pairMax_equiv :
    pairMin_add_pairMax_wen_stmt ↔ pairMin_add_pairMax_becoming_stmt := by
  constructor
  · intro h a
    have hEq := congrArg natOfDn ((deq_iff_eq _ _).mp (h (dPairOfPair a)))
    have hL := (congrArg2 (· + ·) (pairMin_dPairOfPair a).symm (pairMax_dPairOfPair a).symm).trans
      (natOfDn_dadd _ _).symm
    have hR := (natOfDn_dadd _ _).trans (congrArg2 (· + ·) (natOfDn_dnOfNat a.first) (natOfDn_dnOfNat a.second))
    exact hL.trans (hEq.trans hR)
  · intro h a
    have hEq := h (pairOfDPair a)
    exact (deq_iff_eq _ _).mpr (natOfDn_inj
      ((natOfDn_dadd _ _).trans
        ((congrArg2 (· + ·) (natOfDn_pairMin a) (natOfDn_pairMax a)).trans
          (hEq.trans (natOfDn_dadd _ _).symm))))


-- 36. sumBetter_strictOrder

def sumBetter_strictOrder_wen_stmt : Prop :=
  DaoliKernelExport.StrictOrder.{0} DaoliKernelExport.TwoOutcomePair DaoliKernelExport.SumBetter

def sumBetter_strictOrder_becoming_stmt : Prop :=
  Becoming.EvaluativeIndependence.StrictOrder Becoming.EvaluativeIndependence.SumBetter

theorem sumBetter_strictOrder_wen_witness : sumBetter_strictOrder_wen_stmt :=
  DaoliKernelExport.sumBetter_strictOrder

theorem sumBetter_strictOrder_becoming_witness : sumBetter_strictOrder_becoming_stmt :=
  Becoming.EvaluativeIndependence.sumBetter_strictOrder

theorem sumBetter_strictOrder_equiv :
    sumBetter_strictOrder_wen_stmt ↔ sumBetter_strictOrder_becoming_stmt := by
  constructor
  · intro h
    have ⟨hIrr, hTr⟩ := (strictOrder_d_iff DaoliKernelExport.SumBetter).mp h
    exact ⟨fun x hxx => hIrr x ((sumBetter_d_iff x x).mpr hxx),
           fun x y z hxy hyz => (sumBetter_d_iff x z).mp
             (hTr x y z ((sumBetter_d_iff x y).mpr hxy) ((sumBetter_d_iff y z).mpr hyz))⟩
  · intro h
    have ⟨hIrr, hTr⟩ := (strictOrder_b_iff Becoming.EvaluativeIndependence.SumBetter).mp h
    exact DaoliKernelExport.DAnd.conj
      (fun x hxx => hIrr x ((sumBetter_b_iff x x).mpr hxx))
      (fun x y z hxy hyz => (sumBetter_b_iff x z).mp
        (hTr x y z ((sumBetter_b_iff x y).mpr hxy) ((sumBetter_b_iff y z).mpr hyz)))


-- 37. floorBetter_strictOrder

def floorBetter_strictOrder_wen_stmt : Prop :=
  DaoliKernelExport.StrictOrder.{0} DaoliKernelExport.TwoOutcomePair DaoliKernelExport.FloorBetter

def floorBetter_strictOrder_becoming_stmt : Prop :=
  Becoming.EvaluativeIndependence.StrictOrder Becoming.EvaluativeIndependence.FloorBetter

theorem floorBetter_strictOrder_wen_witness : floorBetter_strictOrder_wen_stmt :=
  DaoliKernelExport.floorBetter_strictOrder

theorem floorBetter_strictOrder_becoming_witness : floorBetter_strictOrder_becoming_stmt :=
  Becoming.EvaluativeIndependence.floorBetter_strictOrder

theorem floorBetter_strictOrder_equiv :
    floorBetter_strictOrder_wen_stmt ↔ floorBetter_strictOrder_becoming_stmt := by
  constructor
  · intro h
    have ⟨hIrr, hTr⟩ := (strictOrder_d_iff DaoliKernelExport.FloorBetter).mp h
    exact ⟨fun x hxx => hIrr x ((floorBetter_d_iff x x).mpr hxx),
           fun x y z hxy hyz => (floorBetter_d_iff x z).mp
             (hTr x y z ((floorBetter_d_iff x y).mpr hxy) ((floorBetter_d_iff y z).mpr hyz))⟩
  · intro h
    have ⟨hIrr, hTr⟩ := (strictOrder_b_iff Becoming.EvaluativeIndependence.FloorBetter).mp h
    exact DaoliKernelExport.DAnd.conj
      (fun x hxx => hIrr x ((floorBetter_b_iff x x).mpr hxx))
      (fun x y z hxy hyz => (floorBetter_b_iff x z).mp
        (hTr x y z ((floorBetter_b_iff x y).mpr hxy) ((floorBetter_b_iff y z).mpr hyz)))


-- 38. lexiMinBetter_strictOrder

def lexiMinBetter_strictOrder_wen_stmt : Prop :=
  DaoliKernelExport.StrictOrder.{0} DaoliKernelExport.TwoOutcomePair DaoliKernelExport.LexiMinBetter

def lexiMinBetter_strictOrder_becoming_stmt : Prop :=
  Becoming.EvaluativeIndependence.StrictOrder Becoming.EvaluativeIndependence.LexiMinBetter

theorem lexiMinBetter_strictOrder_wen_witness : lexiMinBetter_strictOrder_wen_stmt :=
  DaoliKernelExport.lexiMinBetter_strictOrder

theorem lexiMinBetter_strictOrder_becoming_witness : lexiMinBetter_strictOrder_becoming_stmt :=
  Becoming.EvaluativeIndependence.lexiMinBetter_strictOrder

theorem lexiMinBetter_strictOrder_equiv :
    lexiMinBetter_strictOrder_wen_stmt ↔ lexiMinBetter_strictOrder_becoming_stmt := by
  constructor
  · intro h
    have ⟨hIrr, hTr⟩ := (strictOrder_d_iff DaoliKernelExport.LexiMinBetter).mp h
    exact ⟨fun x hxx => hIrr x ((lexiMinBetter_d_iff x x).mpr hxx),
           fun x y z hxy hyz => (lexiMinBetter_d_iff x z).mp
             (hTr x y z ((lexiMinBetter_d_iff x y).mpr hxy) ((lexiMinBetter_d_iff y z).mpr hyz))⟩
  · intro h
    have ⟨hIrr, hTr⟩ := (strictOrder_b_iff Becoming.EvaluativeIndependence.LexiMinBetter).mp h
    exact DaoliKernelExport.DAnd.conj
      (fun x hxx => hIrr x ((lexiMinBetter_b_iff x x).mpr hxx))
      (fun x y z hxy hyz => (lexiMinBetter_b_iff x z).mp
        (hTr x y z ((lexiMinBetter_b_iff x y).mpr hxy) ((lexiMinBetter_b_iff y z).mpr hyz)))


-- 39. sumBetter_swapInvariant

def sumBetter_swapInvariant_wen_stmt : Prop :=
  DaoliKernelExport.SwapInvariant DaoliKernelExport.SumBetter

def sumBetter_swapInvariant_becoming_stmt : Prop :=
  Becoming.EvaluativeIndependence.SwapInvariant Becoming.EvaluativeIndependence.SumBetter

theorem sumBetter_swapInvariant_wen_witness : sumBetter_swapInvariant_wen_stmt :=
  DaoliKernelExport.sumBetter_swapInvariant

theorem sumBetter_swapInvariant_becoming_witness : sumBetter_swapInvariant_becoming_stmt :=
  Becoming.EvaluativeIndependence.sumBetter_swapInvariant

theorem sumBetter_swapInvariant_equiv :
    sumBetter_swapInvariant_wen_stmt ↔ sumBetter_swapInvariant_becoming_stmt := by
  constructor
  · intro h a b
    have hIff := (swapInvariant_d_iff DaoliKernelExport.SumBetter).mp h a b
    exact
      ⟨⟨fun hs => (sumBetter_d_iff a b).mp (hIff.1.mp ((sumBetter_d_iff a.swap b).mpr hs)),
        fun hs => (sumBetter_d_iff a.swap b).mp (hIff.1.mpr ((sumBetter_d_iff a b).mpr hs))⟩,
       ⟨fun hs => (sumBetter_d_iff a b).mp (hIff.2.mp ((sumBetter_d_iff a b.swap).mpr hs)),
        fun hs => (sumBetter_d_iff a b.swap).mp (hIff.2.mpr ((sumBetter_d_iff a b).mpr hs))⟩⟩
  · intro h a b
    have hIff := h (pairOfDPair a) (pairOfDPair b)
    exact DaoliKernelExport.DAnd.conj
      (dand_imp_iff_iff.mpr
        ⟨fun hs => (sumBetter_b_iff a b).mp (hIff.1.mp ((sumBetter_b_iff a.swap b).mpr hs)),
         fun hs => (sumBetter_b_iff a.swap b).mp (hIff.1.mpr ((sumBetter_b_iff a b).mpr hs))⟩)
      (dand_imp_iff_iff.mpr
        ⟨fun hs => (sumBetter_b_iff a b).mp (hIff.2.mp ((sumBetter_b_iff a b.swap).mpr hs)),
         fun hs => (sumBetter_b_iff a b.swap).mp (hIff.2.mpr ((sumBetter_b_iff a b).mpr hs))⟩)


-- 40. floorBetter_swapInvariant

def floorBetter_swapInvariant_wen_stmt : Prop :=
  DaoliKernelExport.SwapInvariant DaoliKernelExport.FloorBetter

def floorBetter_swapInvariant_becoming_stmt : Prop :=
  Becoming.EvaluativeIndependence.SwapInvariant Becoming.EvaluativeIndependence.FloorBetter

theorem floorBetter_swapInvariant_wen_witness : floorBetter_swapInvariant_wen_stmt :=
  DaoliKernelExport.floorBetter_swapInvariant

theorem floorBetter_swapInvariant_becoming_witness : floorBetter_swapInvariant_becoming_stmt :=
  Becoming.EvaluativeIndependence.floorBetter_swapInvariant

theorem floorBetter_swapInvariant_equiv :
    floorBetter_swapInvariant_wen_stmt ↔ floorBetter_swapInvariant_becoming_stmt := by
  constructor
  · intro h a b
    have hIff := (swapInvariant_d_iff DaoliKernelExport.FloorBetter).mp h a b
    exact
      ⟨⟨fun hs => (floorBetter_d_iff a b).mp (hIff.1.mp ((floorBetter_d_iff a.swap b).mpr hs)),
        fun hs => (floorBetter_d_iff a.swap b).mp (hIff.1.mpr ((floorBetter_d_iff a b).mpr hs))⟩,
       ⟨fun hs => (floorBetter_d_iff a b).mp (hIff.2.mp ((floorBetter_d_iff a b.swap).mpr hs)),
        fun hs => (floorBetter_d_iff a b.swap).mp (hIff.2.mpr ((floorBetter_d_iff a b).mpr hs))⟩⟩
  · intro h a b
    have hIff := h (pairOfDPair a) (pairOfDPair b)
    exact DaoliKernelExport.DAnd.conj
      (dand_imp_iff_iff.mpr
        ⟨fun hs => (floorBetter_b_iff a b).mp (hIff.1.mp ((floorBetter_b_iff a.swap b).mpr hs)),
         fun hs => (floorBetter_b_iff a.swap b).mp (hIff.1.mpr ((floorBetter_b_iff a b).mpr hs))⟩)
      (dand_imp_iff_iff.mpr
        ⟨fun hs => (floorBetter_b_iff a b).mp (hIff.2.mp ((floorBetter_b_iff a b.swap).mpr hs)),
         fun hs => (floorBetter_b_iff a b.swap).mp (hIff.2.mpr ((floorBetter_b_iff a b).mpr hs))⟩)


-- 41. lexiMinBetter_swapInvariant

def lexiMinBetter_swapInvariant_wen_stmt : Prop :=
  DaoliKernelExport.SwapInvariant DaoliKernelExport.LexiMinBetter

def lexiMinBetter_swapInvariant_becoming_stmt : Prop :=
  Becoming.EvaluativeIndependence.SwapInvariant Becoming.EvaluativeIndependence.LexiMinBetter

theorem lexiMinBetter_swapInvariant_wen_witness : lexiMinBetter_swapInvariant_wen_stmt :=
  DaoliKernelExport.lexiMinBetter_swapInvariant

theorem lexiMinBetter_swapInvariant_becoming_witness : lexiMinBetter_swapInvariant_becoming_stmt :=
  Becoming.EvaluativeIndependence.lexiMinBetter_swapInvariant

theorem lexiMinBetter_swapInvariant_equiv :
    lexiMinBetter_swapInvariant_wen_stmt ↔ lexiMinBetter_swapInvariant_becoming_stmt := by
  constructor
  · intro h a b
    have hIff := (swapInvariant_d_iff DaoliKernelExport.LexiMinBetter).mp h a b
    exact
      ⟨⟨fun hs => (lexiMinBetter_d_iff a b).mp (hIff.1.mp ((lexiMinBetter_d_iff a.swap b).mpr hs)),
        fun hs => (lexiMinBetter_d_iff a.swap b).mp (hIff.1.mpr ((lexiMinBetter_d_iff a b).mpr hs))⟩,
       ⟨fun hs => (lexiMinBetter_d_iff a b).mp (hIff.2.mp ((lexiMinBetter_d_iff a b.swap).mpr hs)),
        fun hs => (lexiMinBetter_d_iff a b.swap).mp (hIff.2.mpr ((lexiMinBetter_d_iff a b).mpr hs))⟩⟩
  · intro h a b
    have hIff := h (pairOfDPair a) (pairOfDPair b)
    exact DaoliKernelExport.DAnd.conj
      (dand_imp_iff_iff.mpr
        ⟨fun hs => (lexiMinBetter_b_iff a b).mp (hIff.1.mp ((lexiMinBetter_b_iff a.swap b).mpr hs)),
         fun hs => (lexiMinBetter_b_iff a.swap b).mp (hIff.1.mpr ((lexiMinBetter_b_iff a b).mpr hs))⟩)
      (dand_imp_iff_iff.mpr
        ⟨fun hs => (lexiMinBetter_b_iff a b).mp (hIff.2.mp ((lexiMinBetter_b_iff a b.swap).mpr hs)),
         fun hs => (lexiMinBetter_b_iff a b.swap).mp (hIff.2.mpr ((lexiMinBetter_b_iff a b).mpr hs))⟩)


-- 42. sumBetter_sortedMonotone

def sumBetter_sortedMonotone_wen_stmt : Prop :=
  DaoliKernelExport.SortedMonotone DaoliKernelExport.SumBetter

def sumBetter_sortedMonotone_becoming_stmt : Prop :=
  Becoming.EvaluativeIndependence.SortedMonotone Becoming.EvaluativeIndependence.SumBetter

theorem sumBetter_sortedMonotone_wen_witness : sumBetter_sortedMonotone_wen_stmt :=
  DaoliKernelExport.sumBetter_sortedMonotone

theorem sumBetter_sortedMonotone_becoming_witness : sumBetter_sortedMonotone_becoming_stmt :=
  Becoming.EvaluativeIndependence.sumBetter_sortedMonotone

theorem sumBetter_sortedMonotone_equiv :
    sumBetter_sortedMonotone_wen_stmt ↔ sumBetter_sortedMonotone_becoming_stmt := by
  constructor
  · intro h a b hCond
    exact (sumBetter_d_iff a b).mp ((sortedMonotone_d_iff DaoliKernelExport.SumBetter).mp h a b hCond)
  · intro h a b hCond
    exact (sumBetter_b_iff a b).mp
      (((sortedMonotone_b_iff Becoming.EvaluativeIndependence.SumBetter).mp h) a b hCond)


-- 43. lexiMinBetter_sortedMonotone

def lexiMinBetter_sortedMonotone_wen_stmt : Prop :=
  DaoliKernelExport.SortedMonotone DaoliKernelExport.LexiMinBetter

def lexiMinBetter_sortedMonotone_becoming_stmt : Prop :=
  Becoming.EvaluativeIndependence.SortedMonotone Becoming.EvaluativeIndependence.LexiMinBetter

theorem lexiMinBetter_sortedMonotone_wen_witness : lexiMinBetter_sortedMonotone_wen_stmt :=
  DaoliKernelExport.lexiMinBetter_sortedMonotone

theorem lexiMinBetter_sortedMonotone_becoming_witness : lexiMinBetter_sortedMonotone_becoming_stmt :=
  Becoming.EvaluativeIndependence.lexiMinBetter_sortedMonotone

theorem lexiMinBetter_sortedMonotone_equiv :
    lexiMinBetter_sortedMonotone_wen_stmt ↔ lexiMinBetter_sortedMonotone_becoming_stmt := by
  constructor
  · intro h a b hCond
    exact (lexiMinBetter_d_iff a b).mp ((sortedMonotone_d_iff DaoliKernelExport.LexiMinBetter).mp h a b hCond)
  · intro h a b hCond
    exact (lexiMinBetter_b_iff a b).mp
      (((sortedMonotone_b_iff Becoming.EvaluativeIndependence.LexiMinBetter).mp h) a b hCond)


-- 44. componentMonotone_of_sortedMonotone

def componentMonotone_of_sortedMonotone_wen_stmt : Prop :=
  ∀ ord : DaoliKernelExport.TwoOutcomePair → DaoliKernelExport.TwoOutcomePair → Prop,
    DaoliKernelExport.SortedMonotone ord → DaoliKernelExport.ComponentMonotone ord

def componentMonotone_of_sortedMonotone_becoming_stmt : Prop :=
  ∀ ord : Becoming.EvaluativeIndependence.TwoOutcomePair →
      Becoming.EvaluativeIndependence.TwoOutcomePair → Prop,
    Becoming.EvaluativeIndependence.SortedMonotone ord →
    Becoming.EvaluativeIndependence.ComponentMonotone ord

theorem componentMonotone_of_sortedMonotone_wen_witness :
    componentMonotone_of_sortedMonotone_wen_stmt :=
  DaoliKernelExport.componentMonotone_of_sortedMonotone

theorem componentMonotone_of_sortedMonotone_becoming_witness :
    componentMonotone_of_sortedMonotone_becoming_stmt :=
  fun _ hsort => Becoming.EvaluativeIndependence.componentMonotone_of_sortedMonotone hsort

theorem componentMonotone_of_sortedMonotone_equiv :
    componentMonotone_of_sortedMonotone_wen_stmt ↔
      componentMonotone_of_sortedMonotone_becoming_stmt := by
  constructor
  · intro h ord hSort
    exact (componentMonotone_b_iff ord).mpr (h _ ((sortedMonotone_b_iff ord).mp hSort))
  · intro h ord hSort
    exact (componentMonotone_d_iff ord).mpr (h _ ((sortedMonotone_d_iff ord).mp hSort))


-- 45. pairOrder_not_entails_both

def pairOrder_not_entails_both_wen_stmt : Prop :=
  ∀ (D : Type u) (law : D → Prop) (d : D),
    law d →
    ∀ (Extra : (DaoliKernelExport.TwoOutcomePair → DaoliKernelExport.TwoOutcomePair → Prop) → Prop),
      Extra DaoliKernelExport.SumBetter → Extra DaoliKernelExport.LexiMinBetter →
      ∀ (c₁ c₂ : DaoliKernelExport.TwoOutcomePair),
        DaoliKernelExport.SumBetter c₁ c₂ → DaoliKernelExport.LexiMinBetter c₂ c₁ →
        DaoliKernelExport.DAnd
          ((∀ d' (ord : DaoliKernelExport.TwoOutcomePair → DaoliKernelExport.TwoOutcomePair → Prop),
              law d' → DaoliKernelExport.StrictOrder.{0} DaoliKernelExport.TwoOutcomePair ord →
              Extra ord → DaoliKernelExport.SortedMonotone ord → ord c₁ c₂) →
            DaoliKernelExport.DFalse)
          ((∀ d' (ord : DaoliKernelExport.TwoOutcomePair → DaoliKernelExport.TwoOutcomePair → Prop),
              law d' → DaoliKernelExport.StrictOrder.{0} DaoliKernelExport.TwoOutcomePair ord →
              Extra ord → DaoliKernelExport.SortedMonotone ord → ord c₂ c₁) →
            DaoliKernelExport.DFalse)

def pairOrder_not_entails_both_becoming_stmt : Prop :=
  ∀ (D : Type u) (law : D → Prop) (d : D),
    law d →
    ∀ (Extra : (Becoming.EvaluativeIndependence.TwoOutcomePair →
        Becoming.EvaluativeIndependence.TwoOutcomePair → Prop) → Prop),
      Extra Becoming.EvaluativeIndependence.SumBetter →
      Extra Becoming.EvaluativeIndependence.LexiMinBetter →
      ∀ (c₁ c₂ : Becoming.EvaluativeIndependence.TwoOutcomePair),
        Becoming.EvaluativeIndependence.SumBetter c₁ c₂ →
        Becoming.EvaluativeIndependence.LexiMinBetter c₂ c₁ →
        ¬ (∀ d' (ord : Becoming.EvaluativeIndependence.TwoOutcomePair →
              Becoming.EvaluativeIndependence.TwoOutcomePair → Prop),
            law d' → Becoming.EvaluativeIndependence.StrictOrder ord →
            Extra ord → Becoming.EvaluativeIndependence.SortedMonotone ord → ord c₁ c₂) ∧
        ¬ (∀ d' (ord : Becoming.EvaluativeIndependence.TwoOutcomePair →
              Becoming.EvaluativeIndependence.TwoOutcomePair → Prop),
            law d' → Becoming.EvaluativeIndependence.StrictOrder ord →
            Extra ord → Becoming.EvaluativeIndependence.SortedMonotone ord → ord c₂ c₁)

theorem pairOrder_not_entails_both_wen_witness : pairOrder_not_entails_both_wen_stmt.{u} :=
  @DaoliKernelExport.pairOrder_not_entails_both.{u}

theorem pairOrder_not_entails_both_becoming_witness :
    pairOrder_not_entails_both_becoming_stmt.{u} :=
  fun _ _ _ holds _ hE1 hE2 _ _ hS12 hL21 =>
    Becoming.EvaluativeIndependence.pairOrder_not_entails_both holds hE1 hE2 hS12 hL21

theorem pairOrder_not_entails_both_equiv :
    pairOrder_not_entails_both_wen_stmt.{u} ↔ pairOrder_not_entails_both_becoming_stmt.{u} := by
  constructor
  · intro h D law d holds Extra hE1 hE2 c₁ c₂ hS12 hL21
    let ExtraD : (DaoliKernelExport.TwoOutcomePair → DaoliKernelExport.TwoOutcomePair → Prop) → Prop :=
      fun ordD => ∃ ord, Extra ord ∧ ∀ x y, ordD (dPairOfPair x) (dPairOfPair y) ↔ ord x y
    have hE1' : ExtraD DaoliKernelExport.SumBetter := ⟨Becoming.EvaluativeIndependence.SumBetter, hE1, sumBetter_d_iff⟩
    have hE2' : ExtraD DaoliKernelExport.LexiMinBetter := ⟨Becoming.EvaluativeIndependence.LexiMinBetter, hE2, lexiMinBetter_d_iff⟩
    have ⟨hN1, hN2⟩ := (dand_iff_and _ _).mp
      (h D law d holds ExtraD hE1' hE2' (dPairOfPair c₁) (dPairOfPair c₂)
        ((sumBetter_d_iff c₁ c₂).mpr hS12) ((lexiMinBetter_d_iff c₂ c₁).mpr hL21))
    constructor
    · intro hEnt
      refine (dnot_iff_not _).mp hN1 fun d' ordD hLaw hSO hExD hSM => ?_
      have ⟨ord, hEx, hIff⟩ := hExD
      have hSO' : Becoming.EvaluativeIndependence.StrictOrder ord :=
        have ⟨hIrr, hTr⟩ := (strictOrder_d_iff ordD).mp hSO
        ⟨fun x hx => hIrr x ((hIff x x).mpr hx),
         fun x y z hxy hyz => (hIff x z).mp (hTr x y z ((hIff x y).mpr hxy) ((hIff y z).mpr hyz))⟩
      have hSM' : Becoming.EvaluativeIndependence.SortedMonotone ord := fun x y hC =>
        (hIff x y).mp (((sortedMonotone_d_iff ordD).mp hSM) x y hC)
      exact (hIff c₁ c₂).mpr (hEnt d' ord hLaw hSO' hEx hSM')
    · intro hEnt
      refine (dnot_iff_not _).mp hN2 fun d' ordD hLaw hSO hExD hSM => ?_
      have ⟨ord, hEx, hIff⟩ := hExD
      have hSO' : Becoming.EvaluativeIndependence.StrictOrder ord :=
        have ⟨hIrr, hTr⟩ := (strictOrder_d_iff ordD).mp hSO
        ⟨fun x hx => hIrr x ((hIff x x).mpr hx),
         fun x y z hxy hyz => (hIff x z).mp (hTr x y z ((hIff x y).mpr hxy) ((hIff y z).mpr hyz))⟩
      have hSM' : Becoming.EvaluativeIndependence.SortedMonotone ord := fun x y hC =>
        (hIff x y).mp (((sortedMonotone_d_iff ordD).mp hSM) x y hC)
      exact (hIff c₂ c₁).mpr (hEnt d' ord hLaw hSO' hEx hSM')
  · intro h D law d holds Extra hE1 hE2 c₁ c₂ hS12 hL21
    let ExtraB : (Becoming.EvaluativeIndependence.TwoOutcomePair →
        Becoming.EvaluativeIndependence.TwoOutcomePair → Prop) → Prop :=
      fun ord => ∃ ordD, Extra ordD ∧ ∀ x y, ord (pairOfDPair x) (pairOfDPair y) ↔ ordD x y
    have hE1' : ExtraB Becoming.EvaluativeIndependence.SumBetter := ⟨DaoliKernelExport.SumBetter, hE1, sumBetter_b_iff⟩
    have hE2' : ExtraB Becoming.EvaluativeIndependence.LexiMinBetter := ⟨DaoliKernelExport.LexiMinBetter, hE2, lexiMinBetter_b_iff⟩
    have ⟨hN1, hN2⟩ := h D law d holds ExtraB hE1' hE2' (pairOfDPair c₁) (pairOfDPair c₂)
      ((sumBetter_b_iff c₁ c₂).mpr hS12) ((lexiMinBetter_b_iff c₂ c₁).mpr hL21)
    refine DaoliKernelExport.DAnd.conj ?_ ?_
    · refine (dnot_iff_not _).mpr fun hEnt => hN1 fun d' ord hLaw hSO hExB hSM => ?_
      have ⟨ordD, hEx, hIff⟩ := hExB
      have hSO' : DaoliKernelExport.StrictOrder.{0} DaoliKernelExport.TwoOutcomePair ordD :=
        have ⟨hIrr, hTr⟩ := (strictOrder_b_iff ord).mp hSO
        DaoliKernelExport.DAnd.conj
          (fun x hx => hIrr x ((hIff x x).mpr hx))
          (fun x y z hxy hyz => (hIff x z).mp (hTr x y z ((hIff x y).mpr hxy) ((hIff y z).mpr hyz)))
      have hSM' : DaoliKernelExport.SortedMonotone ordD := fun x y hC =>
        (hIff x y).mp (((sortedMonotone_b_iff ord).mp hSM) x y hC)
      exact (hIff c₁ c₂).mpr (hEnt d' ordD hLaw hSO' hEx hSM')
    · refine (dnot_iff_not _).mpr fun hEnt => hN2 fun d' ord hLaw hSO hExB hSM => ?_
      have ⟨ordD, hEx, hIff⟩ := hExB
      have hSO' : DaoliKernelExport.StrictOrder.{0} DaoliKernelExport.TwoOutcomePair ordD :=
        have ⟨hIrr, hTr⟩ := (strictOrder_b_iff ord).mp hSO
        DaoliKernelExport.DAnd.conj
          (fun x hx => hIrr x ((hIff x x).mpr hx))
          (fun x y z hxy hyz => (hIff x z).mp (hTr x y z ((hIff x y).mpr hxy) ((hIff y z).mpr hyz)))
      have hSM' : DaoliKernelExport.SortedMonotone ordD := fun x y hC =>
        (hIff x y).mp (((sortedMonotone_b_iff ord).mp hSM) x y hC)
      exact (hIff c₂ c₁).mpr (hEnt d' ordD hLaw hSO' hEx hSM')


-- 46. profileMin_add_profileMax

def profileMin_add_profileMax_wen_stmt : Prop :=
  ∀ a : DaoliKernelExport.TwoPartyProfile,
    DaoliKernelExport.DEq.{1} DaoliKernelExport.DNat
      (DaoliKernelExport.dadd (DaoliKernelExport.profileMin a) (DaoliKernelExport.profileMax a))
      (DaoliKernelExport.dadd (DaoliKernelExport.TwoOutcomePair.first a)
        (DaoliKernelExport.TwoOutcomePair.second a))

def profileMin_add_profileMax_becoming_stmt : Prop :=
  ∀ a : Becoming.EvaluativeIndependence.TwoPartyProfile,
    Becoming.EvaluativeIndependence.profileMin a + Becoming.EvaluativeIndependence.profileMax a =
      a.first + a.second

theorem profileMin_add_profileMax_wen_witness : profileMin_add_profileMax_wen_stmt :=
  DaoliKernelExport.profileMin_add_profileMax

theorem profileMin_add_profileMax_becoming_witness : profileMin_add_profileMax_becoming_stmt :=
  Becoming.EvaluativeIndependence.profileMin_add_profileMax

theorem profileMin_add_profileMax_equiv :
    profileMin_add_profileMax_wen_stmt ↔ profileMin_add_profileMax_becoming_stmt :=
  pairMin_add_pairMax_equiv


-- 47. utilitarianBetter_strictOrder

def utilitarianBetter_strictOrder_wen_stmt : Prop :=
  DaoliKernelExport.StrictOrder.{0} DaoliKernelExport.TwoOutcomePair DaoliKernelExport.UtilitarianBetter

def utilitarianBetter_strictOrder_becoming_stmt : Prop :=
  Becoming.EvaluativeIndependence.StrictOrder Becoming.EvaluativeIndependence.UtilitarianBetter

theorem utilitarianBetter_strictOrder_wen_witness : utilitarianBetter_strictOrder_wen_stmt :=
  DaoliKernelExport.utilitarianBetter_strictOrder

theorem utilitarianBetter_strictOrder_becoming_witness :
    utilitarianBetter_strictOrder_becoming_stmt :=
  Becoming.EvaluativeIndependence.utilitarianBetter_strictOrder

theorem utilitarianBetter_strictOrder_equiv :
    utilitarianBetter_strictOrder_wen_stmt ↔ utilitarianBetter_strictOrder_becoming_stmt :=
  sumBetter_strictOrder_equiv


-- 48. leximinBetter_strictOrder

def leximinBetter_strictOrder_wen_stmt : Prop :=
  DaoliKernelExport.StrictOrder.{0} DaoliKernelExport.TwoOutcomePair DaoliKernelExport.LeximinBetter

def leximinBetter_strictOrder_becoming_stmt : Prop :=
  Becoming.EvaluativeIndependence.StrictOrder Becoming.EvaluativeIndependence.LeximinBetter

theorem leximinBetter_strictOrder_wen_witness : leximinBetter_strictOrder_wen_stmt :=
  DaoliKernelExport.leximinBetter_strictOrder

theorem leximinBetter_strictOrder_becoming_witness : leximinBetter_strictOrder_becoming_stmt :=
  Becoming.EvaluativeIndependence.leximinBetter_strictOrder

theorem leximinBetter_strictOrder_equiv :
    leximinBetter_strictOrder_wen_stmt ↔ leximinBetter_strictOrder_becoming_stmt :=
  lexiMinBetter_strictOrder_equiv


-- 49. utilitarianBetter_pareto

def utilitarianBetter_pareto_wen_stmt : Prop :=
  DaoliKernelExport.StrictParetoMonotone DaoliKernelExport.UtilitarianBetter

def utilitarianBetter_pareto_becoming_stmt : Prop :=
  Becoming.EvaluativeIndependence.StrictParetoMonotone Becoming.EvaluativeIndependence.UtilitarianBetter

theorem utilitarianBetter_pareto_wen_witness : utilitarianBetter_pareto_wen_stmt :=
  DaoliKernelExport.utilitarianBetter_pareto

theorem utilitarianBetter_pareto_becoming_witness : utilitarianBetter_pareto_becoming_stmt :=
  Becoming.EvaluativeIndependence.utilitarianBetter_pareto

theorem utilitarianBetter_pareto_equiv :
    utilitarianBetter_pareto_wen_stmt ↔ utilitarianBetter_pareto_becoming_stmt := by
  constructor
  · intro h a b hCond
    exact (sumBetter_d_iff a b).mp
      (((componentMonotone_d_iff DaoliKernelExport.UtilitarianBetter).mp h) a b hCond)
  · intro h a b hCond
    exact (sumBetter_b_iff a b).mp
      (((componentMonotone_b_iff Becoming.EvaluativeIndependence.UtilitarianBetter).mp h) a b hCond)


-- 50. leximinBetter_pareto

def leximinBetter_pareto_wen_stmt : Prop :=
  DaoliKernelExport.StrictParetoMonotone DaoliKernelExport.LeximinBetter

def leximinBetter_pareto_becoming_stmt : Prop :=
  Becoming.EvaluativeIndependence.StrictParetoMonotone Becoming.EvaluativeIndependence.LeximinBetter

theorem leximinBetter_pareto_wen_witness : leximinBetter_pareto_wen_stmt :=
  DaoliKernelExport.leximinBetter_pareto

theorem leximinBetter_pareto_becoming_witness : leximinBetter_pareto_becoming_stmt :=
  Becoming.EvaluativeIndependence.leximinBetter_pareto

theorem leximinBetter_pareto_equiv :
    leximinBetter_pareto_wen_stmt ↔ leximinBetter_pareto_becoming_stmt := by
  constructor
  · intro h a b hCond
    exact (lexiMinBetter_d_iff a b).mp
      (((componentMonotone_d_iff DaoliKernelExport.LeximinBetter).mp h) a b hCond)
  · intro h a b hCond
    exact (lexiMinBetter_b_iff a b).mp
      (((componentMonotone_b_iff Becoming.EvaluativeIndependence.LeximinBetter).mp h) a b hCond)


-- 51. leximinBetter_prefers_bothSupported

def leximinBetter_prefers_bothSupported_wen_stmt : Prop :=
  ∀ a b : DaoliKernelExport.TwoPartyProfile,
    DaoliKernelExport.BothSupported b →
    (DaoliKernelExport.BothSupported a → DaoliKernelExport.DFalse) →
    DaoliKernelExport.LeximinBetter b a

def leximinBetter_prefers_bothSupported_becoming_stmt : Prop :=
  ∀ a b : Becoming.EvaluativeIndependence.TwoPartyProfile,
    Becoming.EvaluativeIndependence.BothSupported b →
    ¬ Becoming.EvaluativeIndependence.BothSupported a →
    Becoming.EvaluativeIndependence.LeximinBetter b a

theorem leximinBetter_prefers_bothSupported_wen_witness :
    leximinBetter_prefers_bothSupported_wen_stmt :=
  DaoliKernelExport.leximinBetter_prefers_bothSupported

theorem leximinBetter_prefers_bothSupported_becoming_witness :
    leximinBetter_prefers_bothSupported_becoming_stmt :=
  Becoming.EvaluativeIndependence.leximinBetter_prefers_bothSupported

theorem leximinBetter_prefers_bothSupported_equiv :
    leximinBetter_prefers_bothSupported_wen_stmt ↔
      leximinBetter_prefers_bothSupported_becoming_stmt := by
  constructor
  · intro h a b hb ha
    exact (lexiMinBetter_d_iff b a).mp
      (h (dPairOfPair a) (dPairOfPair b) ((bothSupported_d_iff b).mpr hb)
        ((dnot_iff_not _).mpr fun ha' => ha ((bothSupported_d_iff a).mp ha')))
  · intro h a b hb ha
    exact (lexiMinBetter_b_iff b a).mp
      (h (pairOfDPair a) (pairOfDPair b) ((bothSupported_b_iff b).mpr hb)
        fun ha' => (dnot_iff_not _).mp ha ((bothSupported_b_iff a).mp ha'))


-- 52. mixed_aggregation_reversal_witness

def mixed_aggregation_reversal_witness_wen_stmt : Prop :=
  DaoliKernelExport.DAnd (DaoliKernelExport.MixedCourses DaoliKernelExport.courseA DaoliKernelExport.courseB)
    (DaoliKernelExport.DAnd (DaoliKernelExport.StrictOrder.{0} DaoliKernelExport.TwoOutcomePair DaoliKernelExport.UtilitarianBetter)
      (DaoliKernelExport.DAnd (DaoliKernelExport.StrictOrder.{0} DaoliKernelExport.TwoOutcomePair DaoliKernelExport.LeximinBetter)
        (DaoliKernelExport.DAnd (DaoliKernelExport.StrictParetoMonotone DaoliKernelExport.UtilitarianBetter)
          (DaoliKernelExport.DAnd (DaoliKernelExport.StrictParetoMonotone DaoliKernelExport.LeximinBetter)
            (DaoliKernelExport.DAnd (DaoliKernelExport.UtilitarianBetter DaoliKernelExport.courseA DaoliKernelExport.courseB)
              (DaoliKernelExport.DAnd (DaoliKernelExport.LeximinBetter DaoliKernelExport.courseB DaoliKernelExport.courseA)
                (DaoliKernelExport.DAnd (DaoliKernelExport.BothSupported DaoliKernelExport.courseB)
                  (DaoliKernelExport.BothSupported DaoliKernelExport.courseA → DaoliKernelExport.DFalse))))))))

def mixed_aggregation_reversal_witness_becoming_stmt : Prop :=
  Becoming.EvaluativeIndependence.MixedCourses Becoming.EvaluativeIndependence.courseA Becoming.EvaluativeIndependence.courseB ∧
    Becoming.EvaluativeIndependence.StrictOrder Becoming.EvaluativeIndependence.UtilitarianBetter ∧
    Becoming.EvaluativeIndependence.StrictOrder Becoming.EvaluativeIndependence.LeximinBetter ∧
    Becoming.EvaluativeIndependence.StrictParetoMonotone Becoming.EvaluativeIndependence.UtilitarianBetter ∧
    Becoming.EvaluativeIndependence.StrictParetoMonotone Becoming.EvaluativeIndependence.LeximinBetter ∧
    Becoming.EvaluativeIndependence.UtilitarianBetter Becoming.EvaluativeIndependence.courseA Becoming.EvaluativeIndependence.courseB ∧
    Becoming.EvaluativeIndependence.LeximinBetter Becoming.EvaluativeIndependence.courseB Becoming.EvaluativeIndependence.courseA ∧
    (Becoming.EvaluativeIndependence.BothSupported Becoming.EvaluativeIndependence.courseB ∧
      ¬ Becoming.EvaluativeIndependence.BothSupported Becoming.EvaluativeIndependence.courseA)

theorem mixed_aggregation_reversal_witness_wen_witness :
    mixed_aggregation_reversal_witness_wen_stmt :=
  DaoliKernelExport.mixed_aggregation_reversal_witness

theorem mixed_aggregation_reversal_witness_becoming_witness :
    mixed_aggregation_reversal_witness_becoming_stmt :=
  Becoming.EvaluativeIndependence.mixed_aggregation_reversal_witness

theorem mixed_aggregation_reversal_witness_equiv :
    mixed_aggregation_reversal_witness_wen_stmt ↔
      mixed_aggregation_reversal_witness_becoming_stmt := by
  constructor
  · intro h
    have ⟨hMix, r1⟩ := (dand_iff_and _ _).mp h
    have ⟨hSU, r2⟩ := (dand_iff_and _ _).mp r1
    have ⟨hSL, r3⟩ := (dand_iff_and _ _).mp r2
    have ⟨hPU, r4⟩ := (dand_iff_and _ _).mp r3
    have ⟨hPL, r5⟩ := (dand_iff_and _ _).mp r4
    have ⟨hUAB, r6⟩ := (dand_iff_and _ _).mp r5
    have ⟨hLBA, r7⟩ := (dand_iff_and _ _).mp r6
    have ⟨hBB, hNBA⟩ := (dand_iff_and _ _).mp r7
    exact
      ⟨(mixedCourses_d_iff _ _).mp hMix,
       sumBetter_strictOrder_equiv.mp hSU,
       lexiMinBetter_strictOrder_equiv.mp hSL,
       utilitarianBetter_pareto_equiv.mp hPU,
       leximinBetter_pareto_equiv.mp hPL,
       (sumBetter_d_iff _ _).mp hUAB,
       (lexiMinBetter_d_iff _ _).mp hLBA,
       (bothSupported_d_iff _).mp hBB,
       fun ha => (dnot_iff_not _).mp hNBA ((bothSupported_d_iff _).mpr ha)⟩
  · intro ⟨hMix, hSU, hSL, hPU, hPL, hUAB, hLBA, hBB, hNBA⟩
    exact DaoliKernelExport.DAnd.conj ((mixedCourses_d_iff _ _).mpr hMix)
      (DaoliKernelExport.DAnd.conj (sumBetter_strictOrder_equiv.mpr hSU)
        (DaoliKernelExport.DAnd.conj (lexiMinBetter_strictOrder_equiv.mpr hSL)
          (DaoliKernelExport.DAnd.conj (utilitarianBetter_pareto_equiv.mpr hPU)
            (DaoliKernelExport.DAnd.conj (leximinBetter_pareto_equiv.mpr hPL)
              (DaoliKernelExport.DAnd.conj ((sumBetter_d_iff _ _).mpr hUAB)
                (DaoliKernelExport.DAnd.conj ((lexiMinBetter_d_iff _ _).mpr hLBA)
                  (DaoliKernelExport.DAnd.conj ((bothSupported_d_iff _).mpr hBB)
                    ((dnot_iff_not _).mpr fun ha => hNBA ((bothSupported_d_iff _).mp ha)))))))))


-- 53. aggregation_rule_not_entails_both

def aggregation_rule_not_entails_both_wen_stmt : Prop :=
  ∀ (D : Type u) (law : D → Prop) (d : D), law d →
    DaoliKernelExport.DAnd
      ((∀ d' (ord : DaoliKernelExport.TwoPartyProfile → DaoliKernelExport.TwoPartyProfile → Prop),
          law d' → DaoliKernelExport.StrictOrder.{0} DaoliKernelExport.TwoOutcomePair ord →
          DaoliKernelExport.StrictParetoMonotone ord →
          ord DaoliKernelExport.courseA DaoliKernelExport.courseB) →
        DaoliKernelExport.DFalse)
      ((∀ d' (ord : DaoliKernelExport.TwoPartyProfile → DaoliKernelExport.TwoPartyProfile → Prop),
          law d' → DaoliKernelExport.StrictOrder.{0} DaoliKernelExport.TwoOutcomePair ord →
          DaoliKernelExport.StrictParetoMonotone ord →
          ord DaoliKernelExport.courseB DaoliKernelExport.courseA) →
        DaoliKernelExport.DFalse)

def aggregation_rule_not_entails_both_becoming_stmt : Prop :=
  ∀ (D : Type u) (law : D → Prop) (d : D), law d →
    ¬ (∀ d' (ord : Becoming.EvaluativeIndependence.TwoPartyProfile →
          Becoming.EvaluativeIndependence.TwoPartyProfile → Prop),
        law d' → Becoming.EvaluativeIndependence.StrictOrder ord →
        Becoming.EvaluativeIndependence.StrictParetoMonotone ord →
        ord Becoming.EvaluativeIndependence.courseA Becoming.EvaluativeIndependence.courseB) ∧
    ¬ (∀ d' (ord : Becoming.EvaluativeIndependence.TwoPartyProfile →
          Becoming.EvaluativeIndependence.TwoPartyProfile → Prop),
        law d' → Becoming.EvaluativeIndependence.StrictOrder ord →
        Becoming.EvaluativeIndependence.StrictParetoMonotone ord →
        ord Becoming.EvaluativeIndependence.courseB Becoming.EvaluativeIndependence.courseA)

theorem aggregation_rule_not_entails_both_wen_witness :
    aggregation_rule_not_entails_both_wen_stmt.{u} :=
  @DaoliKernelExport.aggregation_rule_not_entails_both.{u}

theorem aggregation_rule_not_entails_both_becoming_witness :
    aggregation_rule_not_entails_both_becoming_stmt.{u} :=
  fun D _ _ holds => Becoming.EvaluativeIndependence.aggregation_rule_not_entails_both (D := D) holds

theorem aggregation_rule_not_entails_both_equiv :
    aggregation_rule_not_entails_both_wen_stmt.{u} ↔
      aggregation_rule_not_entails_both_becoming_stmt.{u} := by
  constructor
  · intro h D law d holds
    have ⟨h1, h2⟩ := (dand_iff_and _ _).mp (h D law d holds)
    constructor
    · intro hEnt
      refine (dnot_iff_not _).mp h1 fun d' ord hLaw hSO hPM => ?_
      exact hEnt d' (fun a b => ord (dPairOfPair a) (dPairOfPair b)) hLaw
        ((strictOrder_d_iff ord).mp hSO) ((componentMonotone_d_iff ord).mp hPM)
    · intro hEnt
      refine (dnot_iff_not _).mp h2 fun d' ord hLaw hSO hPM => ?_
      exact hEnt d' (fun a b => ord (dPairOfPair a) (dPairOfPair b)) hLaw
        ((strictOrder_d_iff ord).mp hSO) ((componentMonotone_d_iff ord).mp hPM)
  · intro h D law d holds
    have ⟨h1, h2⟩ := h D law d holds
    refine DaoliKernelExport.DAnd.conj ?_ ?_
    · refine (dnot_iff_not _).mpr fun hEnt => h1 fun d' ord hLaw hSO hPM => ?_
      exact hEnt d' (fun a b => ord (pairOfDPair a) (pairOfDPair b)) hLaw
        ((strictOrder_b_iff ord).mp hSO) ((componentMonotone_b_iff ord).mp hPM)
    · refine (dnot_iff_not _).mpr fun hEnt => h2 fun d' ord hLaw hSO hPM => ?_
      exact hEnt d' (fun a b => ord (pairOfDPair a) (pairOfDPair b)) hLaw
        ((strictOrder_b_iff ord).mp hSO) ((componentMonotone_b_iff ord).mp hPM)


-- 54. bothSupported_preference_not_entails

def bothSupported_preference_not_entails_wen_stmt : Prop :=
  ∀ (D : Type u) (law : D → Prop) (d : D), law d →
    DaoliKernelExport.DAnd
      (∀ a b : DaoliKernelExport.TwoPartyProfile,
        DaoliKernelExport.BothSupported b →
        (DaoliKernelExport.BothSupported a → DaoliKernelExport.DFalse) →
        DaoliKernelExport.LeximinBetter b a)
      ((∀ d' (ord : DaoliKernelExport.TwoPartyProfile → DaoliKernelExport.TwoPartyProfile → Prop),
          law d' → DaoliKernelExport.StrictOrder.{0} DaoliKernelExport.TwoOutcomePair ord →
          DaoliKernelExport.StrictParetoMonotone ord →
          ∀ a b, DaoliKernelExport.BothSupported b →
            (DaoliKernelExport.BothSupported a → DaoliKernelExport.DFalse) → ord b a) →
        DaoliKernelExport.DFalse)

def bothSupported_preference_not_entails_becoming_stmt : Prop :=
  ∀ (D : Type u) (law : D → Prop) (d : D), law d →
    (∀ a b : Becoming.EvaluativeIndependence.TwoPartyProfile,
      Becoming.EvaluativeIndependence.BothSupported b →
      ¬ Becoming.EvaluativeIndependence.BothSupported a →
      Becoming.EvaluativeIndependence.LeximinBetter b a) ∧
    ¬ (∀ d' (ord : Becoming.EvaluativeIndependence.TwoPartyProfile →
          Becoming.EvaluativeIndependence.TwoPartyProfile → Prop),
        law d' → Becoming.EvaluativeIndependence.StrictOrder ord →
        Becoming.EvaluativeIndependence.StrictParetoMonotone ord →
        ∀ a b, Becoming.EvaluativeIndependence.BothSupported b →
          ¬ Becoming.EvaluativeIndependence.BothSupported a → ord b a)

theorem bothSupported_preference_not_entails_wen_witness :
    bothSupported_preference_not_entails_wen_stmt.{u} :=
  @DaoliKernelExport.bothSupported_preference_not_entails.{u}

theorem bothSupported_preference_not_entails_becoming_witness :
    bothSupported_preference_not_entails_becoming_stmt.{u} :=
  fun D _ _ holds => Becoming.EvaluativeIndependence.bothSupported_preference_not_entails (D := D) holds

theorem bothSupported_preference_not_entails_equiv :
    bothSupported_preference_not_entails_wen_stmt.{u} ↔
      bothSupported_preference_not_entails_becoming_stmt.{u} := by
  constructor
  · intro h D law d holds
    have ⟨hPref, hNo⟩ := (dand_iff_and _ _).mp (h D law d holds)
    constructor
    · intro a b hb ha
      exact (lexiMinBetter_d_iff b a).mp
        (hPref (dPairOfPair a) (dPairOfPair b) ((bothSupported_d_iff b).mpr hb)
          ((dnot_iff_not _).mpr fun ha' => ha ((bothSupported_d_iff a).mp ha')))
    · intro hEnt
      refine (dnot_iff_not _).mp hNo fun d' ord hLaw hSO hPM a b hb ha => ?_
      exact Eq.subst (motive := fun x => ord x a) (dPairOfPair_pairOfDPair b)
        (Eq.subst (motive := ord (dPairOfPair (pairOfDPair b))) (dPairOfPair_pairOfDPair a)
          (hEnt d' (fun x y => ord (dPairOfPair x) (dPairOfPair y)) hLaw
            ((strictOrder_d_iff ord).mp hSO) ((componentMonotone_d_iff ord).mp hPM)
            (pairOfDPair a) (pairOfDPair b) ((bothSupported_b_iff b).mpr hb)
            fun ha' => (dnot_iff_not _).mp ha ((bothSupported_b_iff a).mp ha')))
  · intro h D law d holds
    have ⟨hPref, hNo⟩ := h D law d holds
    refine DaoliKernelExport.DAnd.conj ?_ ?_
    · intro a b hb ha
      exact (lexiMinBetter_b_iff b a).mp
        (hPref (pairOfDPair a) (pairOfDPair b) ((bothSupported_b_iff b).mpr hb)
          fun ha' => (dnot_iff_not _).mp ha ((bothSupported_b_iff a).mp ha'))
    · refine (dnot_iff_not _).mpr fun hEnt => hNo fun d' ord hLaw hSO hPM a b hb ha => ?_
      exact Eq.subst (motive := fun x => ord x a) (pairOfDPair_dPairOfPair b)
        (Eq.subst (motive := ord (pairOfDPair (dPairOfPair b))) (pairOfDPair_dPairOfPair a)
          (hEnt d' (fun x y => ord (pairOfDPair x) (pairOfDPair y)) hLaw
            ((strictOrder_b_iff ord).mp hSO) ((componentMonotone_b_iff ord).mp hPM)
            (dPairOfPair a) (dPairOfPair b) ((bothSupported_d_iff b).mpr hb)
            ((dnot_iff_not _).mpr fun ha' => ha ((bothSupported_d_iff a).mp ha'))))


-- 55. lotteryMin_add_lotteryMax

def lotteryMin_add_lotteryMax_wen_stmt : Prop :=
  ∀ a : DaoliKernelExport.TwoOutcomeLottery,
    DaoliKernelExport.DEq.{1} DaoliKernelExport.DNat
      (DaoliKernelExport.dadd (DaoliKernelExport.lotteryMin a) (DaoliKernelExport.lotteryMax a))
      (DaoliKernelExport.dadd (DaoliKernelExport.TwoOutcomePair.first a)
        (DaoliKernelExport.TwoOutcomePair.second a))

def lotteryMin_add_lotteryMax_becoming_stmt : Prop :=
  ∀ a : Becoming.EvaluativeIndependence.TwoOutcomeLottery,
    Becoming.EvaluativeIndependence.lotteryMin a + Becoming.EvaluativeIndependence.lotteryMax a =
      a.first + a.second

theorem lotteryMin_add_lotteryMax_wen_witness : lotteryMin_add_lotteryMax_wen_stmt :=
  DaoliKernelExport.lotteryMin_add_lotteryMax

theorem lotteryMin_add_lotteryMax_becoming_witness : lotteryMin_add_lotteryMax_becoming_stmt :=
  Becoming.EvaluativeIndependence.lotteryMin_add_lotteryMax

theorem lotteryMin_add_lotteryMax_equiv :
    lotteryMin_add_lotteryMax_wen_stmt ↔ lotteryMin_add_lotteryMax_becoming_stmt :=
  pairMin_add_pairMax_equiv


-- 56. expectedBetter_strictOrder

def expectedBetter_strictOrder_wen_stmt : Prop :=
  DaoliKernelExport.StrictOrder.{0} DaoliKernelExport.TwoOutcomePair DaoliKernelExport.ExpectedBetter

def expectedBetter_strictOrder_becoming_stmt : Prop :=
  Becoming.EvaluativeIndependence.StrictOrder Becoming.EvaluativeIndependence.ExpectedBetter

theorem expectedBetter_strictOrder_wen_witness : expectedBetter_strictOrder_wen_stmt :=
  DaoliKernelExport.expectedBetter_strictOrder

theorem expectedBetter_strictOrder_becoming_witness : expectedBetter_strictOrder_becoming_stmt :=
  Becoming.EvaluativeIndependence.expectedBetter_strictOrder

theorem expectedBetter_strictOrder_equiv :
    expectedBetter_strictOrder_wen_stmt ↔ expectedBetter_strictOrder_becoming_stmt :=
  sumBetter_strictOrder_equiv


-- 57. lexiFloorBetter_strictOrder

def lexiFloorBetter_strictOrder_wen_stmt : Prop :=
  DaoliKernelExport.StrictOrder.{0} DaoliKernelExport.TwoOutcomePair DaoliKernelExport.LexiFloorBetter

def lexiFloorBetter_strictOrder_becoming_stmt : Prop :=
  Becoming.EvaluativeIndependence.StrictOrder Becoming.EvaluativeIndependence.LexiFloorBetter

theorem lexiFloorBetter_strictOrder_wen_witness : lexiFloorBetter_strictOrder_wen_stmt :=
  DaoliKernelExport.lexiFloorBetter_strictOrder

theorem lexiFloorBetter_strictOrder_becoming_witness : lexiFloorBetter_strictOrder_becoming_stmt :=
  Becoming.EvaluativeIndependence.lexiFloorBetter_strictOrder

theorem lexiFloorBetter_strictOrder_equiv :
    lexiFloorBetter_strictOrder_wen_stmt ↔ lexiFloorBetter_strictOrder_becoming_stmt :=
  lexiMinBetter_strictOrder_equiv


-- 58. expectedBetter_swapInvariant

def expectedBetter_swapInvariant_wen_stmt : Prop :=
  DaoliKernelExport.SwapInvariant DaoliKernelExport.ExpectedBetter

def expectedBetter_swapInvariant_becoming_stmt : Prop :=
  Becoming.EvaluativeIndependence.SwapInvariant Becoming.EvaluativeIndependence.ExpectedBetter

theorem expectedBetter_swapInvariant_wen_witness : expectedBetter_swapInvariant_wen_stmt :=
  DaoliKernelExport.expectedBetter_swapInvariant

theorem expectedBetter_swapInvariant_becoming_witness : expectedBetter_swapInvariant_becoming_stmt :=
  Becoming.EvaluativeIndependence.expectedBetter_swapInvariant

theorem expectedBetter_swapInvariant_equiv :
    expectedBetter_swapInvariant_wen_stmt ↔ expectedBetter_swapInvariant_becoming_stmt :=
  sumBetter_swapInvariant_equiv


-- 59. lexiFloorBetter_swapInvariant

def lexiFloorBetter_swapInvariant_wen_stmt : Prop :=
  DaoliKernelExport.SwapInvariant DaoliKernelExport.LexiFloorBetter

def lexiFloorBetter_swapInvariant_becoming_stmt : Prop :=
  Becoming.EvaluativeIndependence.SwapInvariant Becoming.EvaluativeIndependence.LexiFloorBetter

theorem lexiFloorBetter_swapInvariant_wen_witness : lexiFloorBetter_swapInvariant_wen_stmt :=
  DaoliKernelExport.lexiFloorBetter_swapInvariant

theorem lexiFloorBetter_swapInvariant_becoming_witness :
    lexiFloorBetter_swapInvariant_becoming_stmt :=
  Becoming.EvaluativeIndependence.lexiFloorBetter_swapInvariant

theorem lexiFloorBetter_swapInvariant_equiv :
    lexiFloorBetter_swapInvariant_wen_stmt ↔ lexiFloorBetter_swapInvariant_becoming_stmt :=
  lexiMinBetter_swapInvariant_equiv


-- 60. expectedBetter_stochasticMonotone

def expectedBetter_stochasticMonotone_wen_stmt : Prop :=
  DaoliKernelExport.StochasticDominanceMonotone DaoliKernelExport.ExpectedBetter

def expectedBetter_stochasticMonotone_becoming_stmt : Prop :=
  Becoming.EvaluativeIndependence.StochasticDominanceMonotone
    Becoming.EvaluativeIndependence.ExpectedBetter

theorem expectedBetter_stochasticMonotone_wen_witness :
    expectedBetter_stochasticMonotone_wen_stmt :=
  DaoliKernelExport.expectedBetter_stochasticMonotone

theorem expectedBetter_stochasticMonotone_becoming_witness :
    expectedBetter_stochasticMonotone_becoming_stmt :=
  Becoming.EvaluativeIndependence.expectedBetter_stochasticMonotone

theorem expectedBetter_stochasticMonotone_equiv :
    expectedBetter_stochasticMonotone_wen_stmt ↔ expectedBetter_stochasticMonotone_becoming_stmt :=
  sumBetter_sortedMonotone_equiv


-- 61. lexiFloorBetter_stochasticMonotone

def lexiFloorBetter_stochasticMonotone_wen_stmt : Prop :=
  DaoliKernelExport.StochasticDominanceMonotone DaoliKernelExport.LexiFloorBetter

def lexiFloorBetter_stochasticMonotone_becoming_stmt : Prop :=
  Becoming.EvaluativeIndependence.StochasticDominanceMonotone
    Becoming.EvaluativeIndependence.LexiFloorBetter

theorem lexiFloorBetter_stochasticMonotone_wen_witness :
    lexiFloorBetter_stochasticMonotone_wen_stmt :=
  DaoliKernelExport.lexiFloorBetter_stochasticMonotone

theorem lexiFloorBetter_stochasticMonotone_becoming_witness :
    lexiFloorBetter_stochasticMonotone_becoming_stmt :=
  Becoming.EvaluativeIndependence.lexiFloorBetter_stochasticMonotone

theorem lexiFloorBetter_stochasticMonotone_equiv :
    lexiFloorBetter_stochasticMonotone_wen_stmt ↔
      lexiFloorBetter_stochasticMonotone_becoming_stmt :=
  lexiMinBetter_sortedMonotone_equiv


-- 62. lottery_swap_invariant

def lottery_swap_invariant_wen_stmt : Prop :=
  ∀ a b : DaoliKernelExport.TwoOutcomeLottery,
    DaoliKernelExport.DAnd
      (DaoliKernelExport.DAnd
        (DaoliKernelExport.ExpectedBetter (DaoliKernelExport.TwoOutcomePair.swap a) b →
          DaoliKernelExport.ExpectedBetter a b)
        (DaoliKernelExport.ExpectedBetter a b →
          DaoliKernelExport.ExpectedBetter (DaoliKernelExport.TwoOutcomePair.swap a) b))
      (DaoliKernelExport.DAnd
        (DaoliKernelExport.DAnd
          (DaoliKernelExport.ExpectedBetter a (DaoliKernelExport.TwoOutcomePair.swap b) →
            DaoliKernelExport.ExpectedBetter a b)
          (DaoliKernelExport.ExpectedBetter a b →
            DaoliKernelExport.ExpectedBetter a (DaoliKernelExport.TwoOutcomePair.swap b)))
        (DaoliKernelExport.DAnd
          (DaoliKernelExport.DAnd
            (DaoliKernelExport.FloorBetter (DaoliKernelExport.TwoOutcomePair.swap a) b →
              DaoliKernelExport.FloorBetter a b)
            (DaoliKernelExport.FloorBetter a b →
              DaoliKernelExport.FloorBetter (DaoliKernelExport.TwoOutcomePair.swap a) b))
          (DaoliKernelExport.DAnd
            (DaoliKernelExport.DAnd
              (DaoliKernelExport.FloorBetter a (DaoliKernelExport.TwoOutcomePair.swap b) →
                DaoliKernelExport.FloorBetter a b)
              (DaoliKernelExport.FloorBetter a b →
                DaoliKernelExport.FloorBetter a (DaoliKernelExport.TwoOutcomePair.swap b)))
            (DaoliKernelExport.DAnd
              (DaoliKernelExport.DAnd
                (DaoliKernelExport.LexiFloorBetter (DaoliKernelExport.TwoOutcomePair.swap a) b →
                  DaoliKernelExport.LexiFloorBetter a b)
                (DaoliKernelExport.LexiFloorBetter a b →
                  DaoliKernelExport.LexiFloorBetter (DaoliKernelExport.TwoOutcomePair.swap a) b))
              (DaoliKernelExport.DAnd
                (DaoliKernelExport.LexiFloorBetter a (DaoliKernelExport.TwoOutcomePair.swap b) →
                  DaoliKernelExport.LexiFloorBetter a b)
                (DaoliKernelExport.LexiFloorBetter a b →
                  DaoliKernelExport.LexiFloorBetter a (DaoliKernelExport.TwoOutcomePair.swap b)))))))

def lottery_swap_invariant_becoming_stmt : Prop :=
  ∀ a b : Becoming.EvaluativeIndependence.TwoOutcomeLottery,
    (Becoming.EvaluativeIndependence.ExpectedBetter a.swap b ↔ Becoming.EvaluativeIndependence.ExpectedBetter a b) ∧
    (Becoming.EvaluativeIndependence.ExpectedBetter a b.swap ↔ Becoming.EvaluativeIndependence.ExpectedBetter a b) ∧
    (Becoming.EvaluativeIndependence.FloorBetter a.swap b ↔ Becoming.EvaluativeIndependence.FloorBetter a b) ∧
    (Becoming.EvaluativeIndependence.FloorBetter a b.swap ↔ Becoming.EvaluativeIndependence.FloorBetter a b) ∧
    (Becoming.EvaluativeIndependence.LexiFloorBetter a.swap b ↔ Becoming.EvaluativeIndependence.LexiFloorBetter a b) ∧
    (Becoming.EvaluativeIndependence.LexiFloorBetter a b.swap ↔ Becoming.EvaluativeIndependence.LexiFloorBetter a b)

theorem lottery_swap_invariant_wen_witness : lottery_swap_invariant_wen_stmt :=
  DaoliKernelExport.lottery_swap_invariant

theorem lottery_swap_invariant_becoming_witness : lottery_swap_invariant_becoming_stmt :=
  Becoming.EvaluativeIndependence.lottery_swap_invariant

theorem lottery_swap_invariant_equiv :
    lottery_swap_invariant_wen_stmt ↔ lottery_swap_invariant_becoming_stmt := by
  constructor
  · intro h a b
    have ⟨h1, r1⟩ := (dand_iff_and _ _).mp (h (dPairOfPair a) (dPairOfPair b))
    have ⟨h2, r2⟩ := (dand_iff_and _ _).mp r1
    have ⟨h3, r3⟩ := (dand_iff_and _ _).mp r2
    have ⟨h4, r4⟩ := (dand_iff_and _ _).mp r3
    have ⟨h5, h6⟩ := (dand_iff_and _ _).mp r4
    have h1' := (dand_iff_and _ _).mp h1
    have h2' := (dand_iff_and _ _).mp h2
    have h3' := (dand_iff_and _ _).mp h3
    have h4' := (dand_iff_and _ _).mp h4
    have h5' := (dand_iff_and _ _).mp h5
    have h6' := (dand_iff_and _ _).mp h6
    exact
      ⟨⟨fun hs => (sumBetter_d_iff a b).mp (h1'.1 ((sumBetter_d_iff a.swap b).mpr hs)),
        fun hs => (sumBetter_d_iff a.swap b).mp (h1'.2 ((sumBetter_d_iff a b).mpr hs))⟩,
       ⟨fun hs => (sumBetter_d_iff a b).mp (h2'.1 ((sumBetter_d_iff a b.swap).mpr hs)),
        fun hs => (sumBetter_d_iff a b.swap).mp (h2'.2 ((sumBetter_d_iff a b).mpr hs))⟩,
       ⟨fun hs => (floorBetter_d_iff a b).mp (h3'.1 ((floorBetter_d_iff a.swap b).mpr hs)),
        fun hs => (floorBetter_d_iff a.swap b).mp (h3'.2 ((floorBetter_d_iff a b).mpr hs))⟩,
       ⟨fun hs => (floorBetter_d_iff a b).mp (h4'.1 ((floorBetter_d_iff a b.swap).mpr hs)),
        fun hs => (floorBetter_d_iff a b.swap).mp (h4'.2 ((floorBetter_d_iff a b).mpr hs))⟩,
       ⟨fun hs => (lexiMinBetter_d_iff a b).mp (h5'.1 ((lexiMinBetter_d_iff a.swap b).mpr hs)),
        fun hs => (lexiMinBetter_d_iff a.swap b).mp (h5'.2 ((lexiMinBetter_d_iff a b).mpr hs))⟩,
       ⟨fun hs => (lexiMinBetter_d_iff a b).mp (h6'.1 ((lexiMinBetter_d_iff a b.swap).mpr hs)),
        fun hs => (lexiMinBetter_d_iff a b.swap).mp (h6'.2 ((lexiMinBetter_d_iff a b).mpr hs))⟩⟩
  · intro h a b
    have ⟨h1, h2, h3, h4, h5, h6⟩ := h (pairOfDPair a) (pairOfDPair b)
    exact DaoliKernelExport.DAnd.conj
      ((dand_iff_and _ _).mpr ⟨fun hs => (sumBetter_b_iff a b).mp (h1.1 ((sumBetter_b_iff a.swap b).mpr hs)),
        fun hs => (sumBetter_b_iff a.swap b).mp (h1.2 ((sumBetter_b_iff a b).mpr hs))⟩)
      (DaoliKernelExport.DAnd.conj
        ((dand_iff_and _ _).mpr ⟨fun hs => (sumBetter_b_iff a b).mp (h2.1 ((sumBetter_b_iff a b.swap).mpr hs)),
          fun hs => (sumBetter_b_iff a b.swap).mp (h2.2 ((sumBetter_b_iff a b).mpr hs))⟩)
        (DaoliKernelExport.DAnd.conj
          ((dand_iff_and _ _).mpr ⟨fun hs => (floorBetter_b_iff a b).mp (h3.1 ((floorBetter_b_iff a.swap b).mpr hs)),
            fun hs => (floorBetter_b_iff a.swap b).mp (h3.2 ((floorBetter_b_iff a b).mpr hs))⟩)
          (DaoliKernelExport.DAnd.conj
            ((dand_iff_and _ _).mpr ⟨fun hs => (floorBetter_b_iff a b).mp (h4.1 ((floorBetter_b_iff a b.swap).mpr hs)),
              fun hs => (floorBetter_b_iff a b.swap).mp (h4.2 ((floorBetter_b_iff a b).mpr hs))⟩)
            (DaoliKernelExport.DAnd.conj
              ((dand_iff_and _ _).mpr ⟨fun hs => (lexiMinBetter_b_iff a b).mp (h5.1 ((lexiMinBetter_b_iff a.swap b).mpr hs)),
                fun hs => (lexiMinBetter_b_iff a.swap b).mp (h5.2 ((lexiMinBetter_b_iff a b).mpr hs))⟩)
              ((dand_iff_and _ _).mpr ⟨fun hs => (lexiMinBetter_b_iff a b).mp (h6.1 ((lexiMinBetter_b_iff a b.swap).mpr hs)),
                fun hs => (lexiMinBetter_b_iff a b.swap).mp (h6.2 ((lexiMinBetter_b_iff a b).mpr hs))⟩)))))


-- 63. stochastic_risk_attitude_reversal

def stochastic_risk_attitude_reversal_wen_stmt : Prop :=
  DaoliKernelExport.DAnd (DaoliKernelExport.StrictOrder.{0} DaoliKernelExport.TwoOutcomePair DaoliKernelExport.ExpectedBetter)
    (DaoliKernelExport.DAnd (DaoliKernelExport.StrictOrder.{0} DaoliKernelExport.TwoOutcomePair DaoliKernelExport.LexiFloorBetter)
      (DaoliKernelExport.DAnd (DaoliKernelExport.SwapInvariant DaoliKernelExport.ExpectedBetter)
        (DaoliKernelExport.DAnd (DaoliKernelExport.SwapInvariant DaoliKernelExport.LexiFloorBetter)
          (DaoliKernelExport.DAnd (DaoliKernelExport.StochasticDominanceMonotone DaoliKernelExport.ExpectedBetter)
            (DaoliKernelExport.DAnd (DaoliKernelExport.StochasticDominanceMonotone DaoliKernelExport.LexiFloorBetter)
              (DaoliKernelExport.DAnd (DaoliKernelExport.ExpectedBetter DaoliKernelExport.riskyLottery DaoliKernelExport.safeLottery)
                (DaoliKernelExport.DAnd (DaoliKernelExport.FloorBetter DaoliKernelExport.safeLottery DaoliKernelExport.riskyLottery)
                  (DaoliKernelExport.DAnd (DaoliKernelExport.LexiFloorBetter DaoliKernelExport.safeLottery DaoliKernelExport.riskyLottery)
                    (DaoliKernelExport.DAnd
                      (DaoliKernelExport.FloorBetter DaoliKernelExport.riskyLottery DaoliKernelExport.safeLottery → DaoliKernelExport.DFalse)
                      (DaoliKernelExport.ExpectedBetter DaoliKernelExport.safeLottery DaoliKernelExport.riskyLottery → DaoliKernelExport.DFalse))))))))))

def stochastic_risk_attitude_reversal_becoming_stmt : Prop :=
  Becoming.EvaluativeIndependence.StrictOrder Becoming.EvaluativeIndependence.ExpectedBetter ∧
    Becoming.EvaluativeIndependence.StrictOrder Becoming.EvaluativeIndependence.LexiFloorBetter ∧
    Becoming.EvaluativeIndependence.SwapInvariant Becoming.EvaluativeIndependence.ExpectedBetter ∧
    Becoming.EvaluativeIndependence.SwapInvariant Becoming.EvaluativeIndependence.LexiFloorBetter ∧
    Becoming.EvaluativeIndependence.StochasticDominanceMonotone Becoming.EvaluativeIndependence.ExpectedBetter ∧
    Becoming.EvaluativeIndependence.StochasticDominanceMonotone Becoming.EvaluativeIndependence.LexiFloorBetter ∧
    Becoming.EvaluativeIndependence.ExpectedBetter Becoming.EvaluativeIndependence.riskyLottery Becoming.EvaluativeIndependence.safeLottery ∧
    Becoming.EvaluativeIndependence.FloorBetter Becoming.EvaluativeIndependence.safeLottery Becoming.EvaluativeIndependence.riskyLottery ∧
    Becoming.EvaluativeIndependence.LexiFloorBetter Becoming.EvaluativeIndependence.safeLottery Becoming.EvaluativeIndependence.riskyLottery ∧
    ¬ Becoming.EvaluativeIndependence.FloorBetter Becoming.EvaluativeIndependence.riskyLottery Becoming.EvaluativeIndependence.safeLottery ∧
    ¬ Becoming.EvaluativeIndependence.ExpectedBetter Becoming.EvaluativeIndependence.safeLottery Becoming.EvaluativeIndependence.riskyLottery

theorem stochastic_risk_attitude_reversal_wen_witness :
    stochastic_risk_attitude_reversal_wen_stmt :=
  DaoliKernelExport.stochastic_risk_attitude_reversal

theorem stochastic_risk_attitude_reversal_becoming_witness :
    stochastic_risk_attitude_reversal_becoming_stmt :=
  Becoming.EvaluativeIndependence.stochastic_risk_attitude_reversal

theorem stochastic_risk_attitude_reversal_equiv :
    stochastic_risk_attitude_reversal_wen_stmt ↔ stochastic_risk_attitude_reversal_becoming_stmt := by
  constructor
  · intro h
    have ⟨hSE, r1⟩ := (dand_iff_and _ _).mp h
    have ⟨hSL, r2⟩ := (dand_iff_and _ _).mp r1
    have ⟨hIE, r3⟩ := (dand_iff_and _ _).mp r2
    have ⟨hIL, r4⟩ := (dand_iff_and _ _).mp r3
    have ⟨hME, r5⟩ := (dand_iff_and _ _).mp r4
    have ⟨hML, r6⟩ := (dand_iff_and _ _).mp r5
    have ⟨hERS, r7⟩ := (dand_iff_and _ _).mp r6
    have ⟨hFSR, r8⟩ := (dand_iff_and _ _).mp r7
    have ⟨hLSR, r9⟩ := (dand_iff_and _ _).mp r8
    have ⟨hNFR, hNES⟩ := (dand_iff_and _ _).mp r9
    exact
      ⟨sumBetter_strictOrder_equiv.mp hSE,
       lexiMinBetter_strictOrder_equiv.mp hSL,
       sumBetter_swapInvariant_equiv.mp hIE,
       lexiMinBetter_swapInvariant_equiv.mp hIL,
       sumBetter_sortedMonotone_equiv.mp hME,
       lexiMinBetter_sortedMonotone_equiv.mp hML,
       (sumBetter_d_iff _ _).mp hERS,
       (floorBetter_d_iff _ _).mp hFSR,
       (lexiMinBetter_d_iff _ _).mp hLSR,
       fun hf => (dnot_iff_not _).mp hNFR ((floorBetter_d_iff _ _).mpr hf),
       fun he => (dnot_iff_not _).mp hNES ((sumBetter_d_iff _ _).mpr he)⟩
  · intro ⟨hSE, hSL, hIE, hIL, hME, hML, hERS, hFSR, hLSR, hNFR, hNES⟩
    exact DaoliKernelExport.DAnd.conj (sumBetter_strictOrder_equiv.mpr hSE)
      (DaoliKernelExport.DAnd.conj (lexiMinBetter_strictOrder_equiv.mpr hSL)
        (DaoliKernelExport.DAnd.conj (sumBetter_swapInvariant_equiv.mpr hIE)
          (DaoliKernelExport.DAnd.conj (lexiMinBetter_swapInvariant_equiv.mpr hIL)
            (DaoliKernelExport.DAnd.conj (sumBetter_sortedMonotone_equiv.mpr hME)
              (DaoliKernelExport.DAnd.conj (lexiMinBetter_sortedMonotone_equiv.mpr hML)
                (DaoliKernelExport.DAnd.conj ((sumBetter_d_iff _ _).mpr hERS)
                  (DaoliKernelExport.DAnd.conj ((floorBetter_d_iff _ _).mpr hFSR)
                    (DaoliKernelExport.DAnd.conj ((lexiMinBetter_d_iff _ _).mpr hLSR)
                      (DaoliKernelExport.DAnd.conj
                        ((dnot_iff_not _).mpr fun hf => hNFR ((floorBetter_d_iff _ _).mp hf))
                        ((dnot_iff_not _).mpr fun he => hNES ((sumBetter_d_iff _ _).mp he)))))))))))


-- 64. risk_attitude_not_entails_both

def risk_attitude_not_entails_both_wen_stmt : Prop :=
  ∀ (D : Type u) (law : D → Prop) (d : D), law d →
    DaoliKernelExport.DAnd
      ((∀ d' (pref : DaoliKernelExport.TwoOutcomeLottery → DaoliKernelExport.TwoOutcomeLottery → Prop),
          law d' → DaoliKernelExport.StrictOrder.{0} DaoliKernelExport.TwoOutcomePair pref →
          DaoliKernelExport.SwapInvariant pref →
          DaoliKernelExport.StochasticDominanceMonotone pref →
          pref DaoliKernelExport.riskyLottery DaoliKernelExport.safeLottery) →
        DaoliKernelExport.DFalse)
      ((∀ d' (pref : DaoliKernelExport.TwoOutcomeLottery → DaoliKernelExport.TwoOutcomeLottery → Prop),
          law d' → DaoliKernelExport.StrictOrder.{0} DaoliKernelExport.TwoOutcomePair pref →
          DaoliKernelExport.SwapInvariant pref →
          DaoliKernelExport.StochasticDominanceMonotone pref →
          pref DaoliKernelExport.safeLottery DaoliKernelExport.riskyLottery) →
        DaoliKernelExport.DFalse)

def risk_attitude_not_entails_both_becoming_stmt : Prop :=
  ∀ (D : Type u) (law : D → Prop) (d : D), law d →
    ¬ (∀ d' (pref : Becoming.EvaluativeIndependence.TwoOutcomeLottery →
          Becoming.EvaluativeIndependence.TwoOutcomeLottery → Prop),
        law d' → Becoming.EvaluativeIndependence.StrictOrder pref →
        Becoming.EvaluativeIndependence.SwapInvariant pref →
        Becoming.EvaluativeIndependence.StochasticDominanceMonotone pref →
        pref Becoming.EvaluativeIndependence.riskyLottery Becoming.EvaluativeIndependence.safeLottery) ∧
    ¬ (∀ d' (pref : Becoming.EvaluativeIndependence.TwoOutcomeLottery →
          Becoming.EvaluativeIndependence.TwoOutcomeLottery → Prop),
        law d' → Becoming.EvaluativeIndependence.StrictOrder pref →
        Becoming.EvaluativeIndependence.SwapInvariant pref →
        Becoming.EvaluativeIndependence.StochasticDominanceMonotone pref →
        pref Becoming.EvaluativeIndependence.safeLottery Becoming.EvaluativeIndependence.riskyLottery)

theorem risk_attitude_not_entails_both_wen_witness : risk_attitude_not_entails_both_wen_stmt.{u} :=
  @DaoliKernelExport.risk_attitude_not_entails_both.{u}

theorem risk_attitude_not_entails_both_becoming_witness :
    risk_attitude_not_entails_both_becoming_stmt.{u} :=
  fun D _ _ holds => Becoming.EvaluativeIndependence.risk_attitude_not_entails_both (D := D) holds

theorem risk_attitude_not_entails_both_equiv :
    risk_attitude_not_entails_both_wen_stmt.{u} ↔ risk_attitude_not_entails_both_becoming_stmt.{u} := by
  constructor
  · intro h D law d holds
    have ⟨h1, h2⟩ := (dand_iff_and _ _).mp (h D law d holds)
    constructor
    · intro hEnt
      refine (dnot_iff_not _).mp h1 fun d' pref hLaw hSO hSI hSM => ?_
      exact hEnt d' (fun a b => pref (dPairOfPair a) (dPairOfPair b)) hLaw
        ((strictOrder_d_iff pref).mp hSO) ((swapInvariant_d_iff pref).mp hSI)
        ((sortedMonotone_d_iff pref).mp hSM)
    · intro hEnt
      refine (dnot_iff_not _).mp h2 fun d' pref hLaw hSO hSI hSM => ?_
      exact hEnt d' (fun a b => pref (dPairOfPair a) (dPairOfPair b)) hLaw
        ((strictOrder_d_iff pref).mp hSO) ((swapInvariant_d_iff pref).mp hSI)
        ((sortedMonotone_d_iff pref).mp hSM)
  · intro h D law d holds
    have ⟨h1, h2⟩ := h D law d holds
    refine DaoliKernelExport.DAnd.conj ?_ ?_
    · refine (dnot_iff_not _).mpr fun hEnt => h1 fun d' pref hLaw hSO hSI hSM => ?_
      exact hEnt d' (fun a b => pref (pairOfDPair a) (pairOfDPair b)) hLaw
        ((strictOrder_b_iff pref).mp hSO) ((swapInvariant_b_iff pref).mp hSI)
        ((sortedMonotone_b_iff pref).mp hSM)
    · refine (dnot_iff_not _).mpr fun hEnt => h2 fun d' pref hLaw hSO hSI hSM => ?_
      exact hEnt d' (fun a b => pref (pairOfDPair a) (pairOfDPair b)) hLaw
        ((strictOrder_b_iff pref).mp hSO) ((swapInvariant_b_iff pref).mp hSI)
        ((sortedMonotone_b_iff pref).mp hSM)


/-! ## Section 2C: Context Independence / Specker Triangle (6 theorems) -/

-- 65. triangle_each_context_has_local_section

def triangle_each_context_has_local_section_wen_stmt : Prop :=
  ∀ c : DaoliKernelExport.TriangleContext,
    DaoliKernelExport.Exists.{1} (DaoliKernelExport.TriVar → DaoliKernelExport.DBool)
      (fun assign => DaoliKernelExport.LocalContextValid c assign)

def triangle_each_context_has_local_section_becoming_stmt : Prop :=
  ∀ c : Becoming.EvaluativeIndependence.TriangleContext,
    ∃ assign : Becoming.EvaluativeIndependence.TriVar → Bool,
      Becoming.EvaluativeIndependence.LocalContextValid c assign

theorem triangle_each_context_has_local_section_wen_witness :
    triangle_each_context_has_local_section_wen_stmt :=
  DaoliKernelExport.triangle_each_context_has_local_section

theorem triangle_each_context_has_local_section_becoming_witness :
    triangle_each_context_has_local_section_becoming_stmt :=
  Becoming.EvaluativeIndependence.triangle_each_context_has_local_section

theorem triangle_each_context_has_local_section_equiv :
    triangle_each_context_has_local_section_wen_stmt ↔
      triangle_each_context_has_local_section_becoming_stmt := by
  constructor
  · intro h c
    have ⟨assign, hVal⟩ := (dexists_iff_exists _).mp (h (dCtx c))
    exact ⟨fun v => boolOfDb (assign (dTriVar v)), (localContextValid_d_iff c assign).mp hVal⟩
  · intro h c
    have ⟨assign, hVal⟩ := h (ctxOfD c)
    exact DaoliKernelExport.Exists.mk (fun v => dbOfBool (assign (triVarOfD v)))
      ((localContextValid_b_iff c assign).mp hVal)


-- 66. triangle_any_two_contexts_have_common_section

def triangle_any_two_contexts_have_common_section_wen_stmt : Prop :=
  ∀ c₁ c₂ : DaoliKernelExport.TriangleContext,
    DaoliKernelExport.Exists.{1} (DaoliKernelExport.TriVar → DaoliKernelExport.DBool)
      (fun assign => DaoliKernelExport.DAnd
        (DaoliKernelExport.LocalContextValid c₁ assign)
        (DaoliKernelExport.LocalContextValid c₂ assign))

def triangle_any_two_contexts_have_common_section_becoming_stmt : Prop :=
  ∀ c₁ c₂ : Becoming.EvaluativeIndependence.TriangleContext,
    ∃ assign : Becoming.EvaluativeIndependence.TriVar → Bool,
      Becoming.EvaluativeIndependence.LocalContextValid c₁ assign ∧
      Becoming.EvaluativeIndependence.LocalContextValid c₂ assign

theorem triangle_any_two_contexts_have_common_section_wen_witness :
    triangle_any_two_contexts_have_common_section_wen_stmt :=
  DaoliKernelExport.triangle_any_two_contexts_have_common_section

theorem triangle_any_two_contexts_have_common_section_becoming_witness :
    triangle_any_two_contexts_have_common_section_becoming_stmt :=
  Becoming.EvaluativeIndependence.triangle_any_two_contexts_have_common_section

theorem triangle_any_two_contexts_have_common_section_equiv :
    triangle_any_two_contexts_have_common_section_wen_stmt ↔
      triangle_any_two_contexts_have_common_section_becoming_stmt := by
  constructor
  · intro h c₁ c₂
    have ⟨assign, hAnd⟩ := (dexists_iff_exists _).mp (h (dCtx c₁) (dCtx c₂))
    have ⟨hV1, hV2⟩ := (dand_iff_and _ _).mp hAnd
    exact ⟨fun v => boolOfDb (assign (dTriVar v)),
      (localContextValid_d_iff c₁ assign).mp hV1,
      (localContextValid_d_iff c₂ assign).mp hV2⟩
  · intro h c₁ c₂
    have ⟨assign, hV1, hV2⟩ := h (ctxOfD c₁) (ctxOfD c₂)
    exact DaoliKernelExport.Exists.mk (fun v => dbOfBool (assign (triVarOfD v)))
      (DaoliKernelExport.DAnd.conj
        ((localContextValid_b_iff c₁ assign).mp hV1)
        ((localContextValid_b_iff c₂ assign).mp hV2))


-- 67. triangle_no_global_section

def triangle_no_global_section_wen_stmt : Prop :=
  DaoliKernelExport.Exists.{1} (DaoliKernelExport.TriVar → DaoliKernelExport.DBool)
    (fun g => DaoliKernelExport.GlobalSection g) →
  DaoliKernelExport.DFalse

def triangle_no_global_section_becoming_stmt : Prop :=
  ¬ ∃ g : Becoming.EvaluativeIndependence.TriVar → Bool,
    Becoming.EvaluativeIndependence.GlobalSection g

theorem triangle_no_global_section_wen_witness : triangle_no_global_section_wen_stmt :=
  DaoliKernelExport.triangle_no_global_section

theorem triangle_no_global_section_becoming_witness : triangle_no_global_section_becoming_stmt :=
  Becoming.EvaluativeIndependence.triangle_no_global_section

theorem triangle_no_global_section_equiv :
    triangle_no_global_section_wen_stmt ↔ triangle_no_global_section_becoming_stmt := by
  constructor
  · intro h ⟨g, hg⟩
    refine (dnot_iff_not _).mp h (DaoliKernelExport.Exists.mk (fun v => dbOfBool (g (triVarOfD v))) ?_)
    intro c
    exact (localContextValid_b_iff c g).mp (hg (ctxOfD c))
  · intro h hEx
    have ⟨g, hg⟩ := (dexists_iff_exists _).mp hEx
    refine (dnot_iff_not _).mpr h ⟨fun v => boolOfDb (g (dTriVar v)), fun c => ?_⟩
    exact (localContextValid_d_iff c g).mp (hg (dCtx c))


-- 68. triangle_no_global_classical_assignment

def triangle_no_global_classical_assignment_wen_stmt : Prop :=
  DaoliKernelExport.Exists.{1} (DaoliKernelExport.TriVar → DaoliKernelExport.DBool)
    (fun g => DaoliKernelExport.DAnd
      (DaoliKernelExport.DEq.{1} DaoliKernelExport.DBool
        (g DaoliKernelExport.TriVar.v0) (g DaoliKernelExport.TriVar.v1) → DaoliKernelExport.DFalse)
      (DaoliKernelExport.DAnd
        (DaoliKernelExport.DEq.{1} DaoliKernelExport.DBool
          (g DaoliKernelExport.TriVar.v1) (g DaoliKernelExport.TriVar.v2) → DaoliKernelExport.DFalse)
        (DaoliKernelExport.DEq.{1} DaoliKernelExport.DBool
          (g DaoliKernelExport.TriVar.v2) (g DaoliKernelExport.TriVar.v0) → DaoliKernelExport.DFalse))) →
  DaoliKernelExport.DFalse

def triangle_no_global_classical_assignment_becoming_stmt : Prop :=
  ¬ ∃ g : Becoming.EvaluativeIndependence.TriVar → Bool,
    g Becoming.EvaluativeIndependence.TriVar.v0 ≠ g Becoming.EvaluativeIndependence.TriVar.v1 ∧
    g Becoming.EvaluativeIndependence.TriVar.v1 ≠ g Becoming.EvaluativeIndependence.TriVar.v2 ∧
    g Becoming.EvaluativeIndependence.TriVar.v2 ≠ g Becoming.EvaluativeIndependence.TriVar.v0

theorem triangle_no_global_classical_assignment_wen_witness :
    triangle_no_global_classical_assignment_wen_stmt :=
  DaoliKernelExport.triangle_no_global_classical_assignment

theorem triangle_no_global_classical_assignment_becoming_witness :
    triangle_no_global_classical_assignment_becoming_stmt :=
  Becoming.EvaluativeIndependence.triangle_no_global_classical_assignment

theorem triangle_no_global_classical_assignment_equiv :
    triangle_no_global_classical_assignment_wen_stmt ↔
      triangle_no_global_classical_assignment_becoming_stmt := by
  constructor
  · intro h ⟨g, h01, h12, h20⟩
    refine (dnot_iff_not _).mp h
      (DaoliKernelExport.Exists.mk (fun v => dbOfBool (g (triVarOfD v))) ?_)
    exact DaoliKernelExport.DAnd.conj
      ((dnot_iff_not _).mpr fun hEq => h01
        ((boolOfDb_dbOfBool _).symm.trans ((congrArg boolOfDb ((deq_iff_eq _ _).mp hEq)).trans (boolOfDb_dbOfBool _))))
      (DaoliKernelExport.DAnd.conj
        ((dnot_iff_not _).mpr fun hEq => h12
          ((boolOfDb_dbOfBool _).symm.trans ((congrArg boolOfDb ((deq_iff_eq _ _).mp hEq)).trans (boolOfDb_dbOfBool _))))
        ((dnot_iff_not _).mpr fun hEq => h20
          ((boolOfDb_dbOfBool _).symm.trans ((congrArg boolOfDb ((deq_iff_eq _ _).mp hEq)).trans (boolOfDb_dbOfBool _)))))
  · intro h hEx
    have ⟨g, hAnd⟩ := (dexists_iff_exists _).mp hEx
    have ⟨h01, r1⟩ := (dand_iff_and _ _).mp hAnd
    have ⟨h12, h20⟩ := (dand_iff_and _ _).mp r1
    refine (dnot_iff_not _).mpr h ⟨fun v => boolOfDb (g (dTriVar v)), ?_, ?_, ?_⟩
    · intro hEq
      exact (dnot_iff_not _).mp h01 ((deq_iff_eq _ _).mpr
        ((dbOfBool_boolOfDb _).symm.trans ((congrArg dbOfBool hEq).trans (dbOfBool_boolOfDb _))))
    · intro hEq
      exact (dnot_iff_not _).mp h12 ((deq_iff_eq _ _).mpr
        ((dbOfBool_boolOfDb _).symm.trans ((congrArg dbOfBool hEq).trans (dbOfBool_boolOfDb _))))
    · intro hEq
      exact (dnot_iff_not _).mp h20 ((deq_iff_eq _ _).mpr
        ((dbOfBool_boolOfDb _).symm.trans ((congrArg dbOfBool hEq).trans (dbOfBool_boolOfDb _))))


-- 69. specker_contextual_valuations_not_entails

def specker_contextual_valuations_not_entails_wen_stmt : Prop :=
  ∀ (D : Type u) (law : D → Prop) (d : D), law d →
    DaoliKernelExport.DAnd
      (DaoliKernelExport.Exists.{1} (DaoliKernelExport.TriangleContext → DaoliKernelExport.TriVar → DaoliKernelExport.DBool)
        (fun fam => DaoliKernelExport.LocallyValidFamily fam))
      (DaoliKernelExport.DAnd
        (∀ fam, DaoliKernelExport.LocallyValidFamily fam →
          DaoliKernelExport.GlobalRealization fam → DaoliKernelExport.DFalse)
        (DaoliKernelExport.DAnd
          ((∀ d' (fam : DaoliKernelExport.TriangleContext → DaoliKernelExport.TriVar → DaoliKernelExport.DBool),
              law d' → DaoliKernelExport.LocallyValidFamily fam →
              DaoliKernelExport.DEq.{1} DaoliKernelExport.DBool
                (fam DaoliKernelExport.TriangleContext.c01 DaoliKernelExport.TriVar.v0) DaoliKernelExport.DBool.btrue) →
            DaoliKernelExport.DFalse)
          ((∀ d' (fam : DaoliKernelExport.TriangleContext → DaoliKernelExport.TriVar → DaoliKernelExport.DBool),
              law d' → DaoliKernelExport.LocallyValidFamily fam →
              DaoliKernelExport.DEq.{1} DaoliKernelExport.DBool
                (fam DaoliKernelExport.TriangleContext.c01 DaoliKernelExport.TriVar.v0) DaoliKernelExport.DBool.bfalse) →
            DaoliKernelExport.DFalse)))

def specker_contextual_valuations_not_entails_becoming_stmt : Prop :=
  ∀ (D : Type u) (law : D → Prop) (d : D), law d →
    (∃ fam, Becoming.EvaluativeIndependence.LocallyValidFamily fam) ∧
    (∀ fam, Becoming.EvaluativeIndependence.LocallyValidFamily fam →
      ¬ Becoming.EvaluativeIndependence.GlobalRealization fam) ∧
    ¬ (∀ d' (fam : Becoming.EvaluativeIndependence.TriangleContext →
          Becoming.EvaluativeIndependence.TriVar → Bool),
        law d' → Becoming.EvaluativeIndependence.LocallyValidFamily fam →
        fam Becoming.EvaluativeIndependence.TriangleContext.c01
          Becoming.EvaluativeIndependence.TriVar.v0 = true) ∧
    ¬ (∀ d' (fam : Becoming.EvaluativeIndependence.TriangleContext →
          Becoming.EvaluativeIndependence.TriVar → Bool),
        law d' → Becoming.EvaluativeIndependence.LocallyValidFamily fam →
        fam Becoming.EvaluativeIndependence.TriangleContext.c01
          Becoming.EvaluativeIndependence.TriVar.v0 = false)

theorem specker_contextual_valuations_not_entails_wen_witness :
    specker_contextual_valuations_not_entails_wen_stmt.{u} :=
  @DaoliKernelExport.specker_contextual_valuations_not_entails.{u}

theorem specker_contextual_valuations_not_entails_becoming_witness :
    specker_contextual_valuations_not_entails_becoming_stmt.{u} :=
  fun D _ _ holds =>
    Becoming.EvaluativeIndependence.specker_contextual_valuations_not_entails (D := D) holds

theorem specker_contextual_valuations_not_entails_equiv :
    specker_contextual_valuations_not_entails_wen_stmt.{u} ↔
      specker_contextual_valuations_not_entails_becoming_stmt.{u} := by
  constructor
  · intro h D law d holds
    have ⟨hEx, r1⟩ := (dand_iff_and _ _).mp (h D law d holds)
    have ⟨hNoG, r2⟩ := (dand_iff_and _ _).mp r1
    have ⟨hNoT, hNoF⟩ := (dand_iff_and _ _).mp r2
    refine ⟨?_, ?_, ?_, ?_⟩
    · have ⟨fam, hLV⟩ := (dexists_iff_exists _).mp hEx
      exact ⟨fun c v => boolOfDb (fam (dCtx c) (dTriVar v)),
        fun c => (localContextValid_d_iff c (fam (dCtx c))).mp (hLV (dCtx c))⟩
    · intro fam hLV ⟨g, hg⟩
      refine (dnot_iff_not _).mp (hNoG (fun c v => dbOfBool (fam (ctxOfD c) (triVarOfD v)))
        fun c => (localContextValid_b_iff c (fam (ctxOfD c))).mp (hLV (ctxOfD c))) ?_
      refine DaoliKernelExport.Exists.mk (fun v => dbOfBool (g (triVarOfD v))) fun c => ?_
      cases c with
      | c01 =>
        exact DaoliKernelExport.DAnd.conj
          ((deq_iff_eq _ _).mpr (congrArg dbOfBool (hg .c01).1))
          ((deq_iff_eq _ _).mpr (congrArg dbOfBool (hg .c01).2))
      | c12 =>
        exact DaoliKernelExport.DAnd.conj
          ((deq_iff_eq _ _).mpr (congrArg dbOfBool (hg .c12).1))
          ((deq_iff_eq _ _).mpr (congrArg dbOfBool (hg .c12).2))
      | c20 =>
        exact DaoliKernelExport.DAnd.conj
          ((deq_iff_eq _ _).mpr (congrArg dbOfBool (hg .c20).1))
          ((deq_iff_eq _ _).mpr (congrArg dbOfBool (hg .c20).2))
    · intro hEnt
      refine (dnot_iff_not _).mp hNoT fun d' fam hLaw hLV => ?_
      exact (deq_iff_eq _ _).mpr
        ((dbOfBool_boolOfDb _).symm.trans (congrArg dbOfBool
          (hEnt d' (fun c v => boolOfDb (fam (dCtx c) (dTriVar v))) hLaw
            fun c => (localContextValid_d_iff c (fam (dCtx c))).mp (hLV (dCtx c)))))
    · intro hEnt
      refine (dnot_iff_not _).mp hNoF fun d' fam hLaw hLV => ?_
      exact (deq_iff_eq _ _).mpr
        ((dbOfBool_boolOfDb _).symm.trans (congrArg dbOfBool
          (hEnt d' (fun c v => boolOfDb (fam (dCtx c) (dTriVar v))) hLaw
            fun c => (localContextValid_d_iff c (fam (dCtx c))).mp (hLV (dCtx c)))))
  · intro h D law d holds
    have ⟨⟨fam, hLV⟩, hNoG, hNoT, hNoF⟩ := h D law d holds
    refine DaoliKernelExport.DAnd.conj
      (DaoliKernelExport.Exists.mk (fun c v => dbOfBool (fam (ctxOfD c) (triVarOfD v)))
        fun c => (localContextValid_b_iff c (fam (ctxOfD c))).mp (hLV (ctxOfD c)))
      (DaoliKernelExport.DAnd.conj ?_ (DaoliKernelExport.DAnd.conj ?_ ?_))
    · intro fam' hLV' hGR
      have ⟨g, hg⟩ := (dexists_iff_exists _).mp hGR
      refine (dnot_iff_not _).mpr (hNoG (fun c v => boolOfDb (fam' (dCtx c) (dTriVar v)))
        fun c => (localContextValid_d_iff c (fam' (dCtx c))).mp (hLV' (dCtx c))) ⟨fun v => boolOfDb (g (dTriVar v)), fun c => ?_⟩
      cases c with
      | c01 =>
        have ⟨h1, h2⟩ := (dand_iff_and _ _).mp (hg .c01)
        exact ⟨congrArg boolOfDb ((deq_iff_eq _ _).mp h1), congrArg boolOfDb ((deq_iff_eq _ _).mp h2)⟩
      | c12 =>
        have ⟨h1, h2⟩ := (dand_iff_and _ _).mp (hg .c12)
        exact ⟨congrArg boolOfDb ((deq_iff_eq _ _).mp h1), congrArg boolOfDb ((deq_iff_eq _ _).mp h2)⟩
      | c20 =>
        have ⟨h1, h2⟩ := (dand_iff_and _ _).mp (hg .c20)
        exact ⟨congrArg boolOfDb ((deq_iff_eq _ _).mp h1), congrArg boolOfDb ((deq_iff_eq _ _).mp h2)⟩
    · refine (dnot_iff_not _).mpr fun hEnt => hNoT fun d' fam' hLaw hLV' => ?_
      exact (boolOfDb_dbOfBool _).symm.trans (congrArg boolOfDb ((deq_iff_eq _ _).mp
        (hEnt d' (fun c v => dbOfBool (fam' (ctxOfD c) (triVarOfD v))) hLaw
          fun c => (localContextValid_b_iff c (fam' (ctxOfD c))).mp (hLV' (ctxOfD c)))))
    · refine (dnot_iff_not _).mpr fun hEnt => hNoF fun d' fam' hLaw hLV' => ?_
      exact (boolOfDb_dbOfBool _).symm.trans (congrArg boolOfDb ((deq_iff_eq _ _).mp
        (hEnt d' (fun c v => dbOfBool (fam' (ctxOfD c) (triVarOfD v))) hLaw
          fun c => (localContextValid_b_iff c (fam' (ctxOfD c))).mp (hLV' (ctxOfD c)))))


-- 70. context_indexed_not_entails

def context_indexed_not_entails_wen_stmt : Prop :=
  ∀ (D : Type u) (F : Type v) (law : D → Prop) (d : D),
    law d → F →
    (∀ d' (csig : DaoliKernelExport.TriangleContext → DaoliKernelExport.DNat → F → Prop),
      law d' → ∀ c t f, csig c t f) →
    DaoliKernelExport.DFalse

def context_indexed_not_entails_becoming_stmt : Prop :=
  ∀ (D : Type u) (F : Type v) (law : D → Prop) (d : D),
    law d → F →
    ¬ (∀ d' (csig : Becoming.EvaluativeIndependence.TriangleContext → Nat → F → Prop),
      law d' → ∀ c t f, csig c t f)

theorem context_indexed_not_entails_wen_witness : context_indexed_not_entails_wen_stmt.{u, v} :=
  @DaoliKernelExport.context_indexed_not_entails.{u, v}

theorem context_indexed_not_entails_becoming_witness :
    context_indexed_not_entails_becoming_stmt.{u, v} :=
  fun _ _ _ _ holds f₀ => Becoming.EvaluativeIndependence.context_indexed_not_entails holds f₀

theorem context_indexed_not_entails_equiv :
    context_indexed_not_entails_wen_stmt.{u, v} ↔ context_indexed_not_entails_becoming_stmt.{u, v} := by
  constructor
  · intro h D F law d holds f₀ hEnt
    refine (dnot_iff_not _).mp (h D F law d holds f₀) fun d' csig hLaw c t f => ?_
    exact hEnt d' (fun c' t' f' => csig (dCtx c') (dnOfNat t') f') hLaw (ctxOfD c) (natOfDn t) f |>
      fun hRes => Eq.subst (motive := fun c' => csig c' t f) (dCtx_ctxOfD c)
        (Eq.subst (motive := fun t' => csig (dCtx (ctxOfD c)) t' f) (dnOfNat_natOfDn t) hRes)
  · intro h D F law d holds f₀ hEnt
    refine (dnot_iff_not _).mpr (h D F law d holds f₀) fun d' csig hLaw c t f => ?_
    exact hEnt d' (fun c' t' f' => csig (ctxOfD c') (natOfDn t') f') hLaw (dCtx c) (dnOfNat t) f |>
      fun hRes => Eq.subst (motive := fun c' => csig c' t f) (ctxOfD_dCtx c)
        (Eq.subst (motive := fun t' => csig (ctxOfD (dCtx c)) t' f) (natOfDn_dnOfNat t) hRes)


#print axioms independent_of_dynamics_wen_witness
#print axioms independent_of_dynamics_becoming_witness
#print axioms independent_of_dynamics_equiv
#print axioms Independent_admits_rival_wen_witness
#print axioms Independent_admits_rival_becoming_witness
#print axioms Independent_admits_rival_equiv
#print axioms Independent_not_entails_wen_witness
#print axioms Independent_not_entails_becoming_witness
#print axioms Independent_not_entails_equiv
#print axioms Independent_not_entails_dep_wen_witness
#print axioms Independent_not_entails_dep_becoming_witness
#print axioms Independent_not_entails_dep_equiv
#print axioms Independent_cannot_entail_wen_witness
#print axioms Independent_cannot_entail_becoming_witness
#print axioms Independent_cannot_entail_equiv
#print axioms Independent_cannot_entail_dep_wen_witness
#print axioms Independent_cannot_entail_dep_becoming_witness
#print axioms Independent_cannot_entail_dep_equiv
#print axioms Independent_entails_iff_universal_wen_witness
#print axioms Independent_entails_iff_universal_becoming_witness
#print axioms Independent_entails_iff_universal_equiv
#print axioms Independent_entails_iff_universal_at_dep_wen_witness
#print axioms Independent_entails_iff_universal_at_dep_becoming_witness
#print axioms Independent_entails_iff_universal_at_dep_equiv
#print axioms Independent_implies_target_wen_witness
#print axioms Independent_implies_target_becoming_witness
#print axioms Independent_implies_target_equiv
#print axioms Independent_not_strictly_weaker_wen_witness
#print axioms Independent_not_strictly_weaker_becoming_witness
#print axioms Independent_not_strictly_weaker_equiv
#print axioms Independent_iff_of_weaker_wen_witness
#print axioms Independent_iff_of_weaker_becoming_witness
#print axioms Independent_iff_of_weaker_equiv
#print axioms independent_necessary_countermodel_wen_witness
#print axioms independent_necessary_countermodel_becoming_witness
#print axioms independent_necessary_countermodel_equiv
#print axioms counterparameter_necessary_countermodel_wen_witness
#print axioms counterparameter_necessary_countermodel_becoming_witness
#print axioms counterparameter_necessary_countermodel_equiv
#print axioms witness_necessary_countermodel_wen_witness
#print axioms witness_necessary_countermodel_becoming_witness
#print axioms witness_necessary_countermodel_equiv
#print axioms rivalPredicate_iff_lacks_wen_witness
#print axioms rivalPredicate_iff_lacks_becoming_witness
#print axioms rivalPredicate_iff_lacks_equiv
#print axioms not_rivalPredicate_iff_wen_witness
#print axioms not_rivalPredicate_iff_becoming_witness
#print axioms not_rivalPredicate_iff_equiv
#print axioms excludes_rivals_universal_iff_wen_witness
#print axioms excludes_rivals_universal_iff_becoming_witness
#print axioms excludes_rivals_universal_iff_equiv
#print axioms all_iff_not_rivalPredicate_of_decidable_wen_witness
#print axioms all_iff_not_rivalPredicate_of_decidable_becoming_witness
#print axioms all_iff_not_rivalPredicate_of_decidable_equiv
#print axioms not_rivalPredicate_implies_all_iff_dne_wen_witness
#print axioms not_rivalPredicate_implies_all_iff_dne_becoming_witness
#print axioms not_rivalPredicate_implies_all_iff_dne_equiv
#print axioms windowSum_ge_len_of_positive_wen_witness
#print axioms windowSum_ge_len_of_positive_becoming_witness
#print axioms windowSum_ge_len_of_positive_equiv
#print axioms nat_positive_weight_not_uniformly_window_dominated_wen_witness
#print axioms nat_positive_weight_not_uniformly_window_dominated_becoming_witness
#print axioms nat_positive_weight_not_uniformly_window_dominated_equiv
#print axioms nat_positive_weight_has_nonempty_nonWindowMyopic_wen_witness
#print axioms nat_positive_weight_has_nonempty_nonWindowMyopic_becoming_witness
#print axioms nat_positive_weight_has_nonempty_nonWindowMyopic_equiv
#print axioms windowSum_myopicPositiveWeightOf_wen_witness
#print axioms windowSum_myopicPositiveWeightOf_becoming_witness
#print axioms windowSum_myopicPositiveWeightOf_equiv
#print axioms positive_everywhere_yet_arbitrarily_myopic_wen_witness
#print axioms positive_everywhere_yet_arbitrarily_myopic_becoming_witness
#print axioms positive_everywhere_yet_arbitrarily_myopic_equiv
#print axioms nonWindowMyopic_not_entails_wen_witness
#print axioms nonWindowMyopic_not_entails_becoming_witness
#print axioms nonWindowMyopic_not_entails_equiv
#print axioms nonMyopic_not_entails_wen_witness
#print axioms nonMyopic_not_entails_becoming_witness
#print axioms nonMyopic_not_entails_equiv
#print axioms pairMin_le_left_wen_witness
#print axioms pairMin_le_left_becoming_witness
#print axioms pairMin_le_left_equiv
#print axioms pairMin_le_right_wen_witness
#print axioms pairMin_le_right_becoming_witness
#print axioms pairMin_le_right_equiv
#print axioms le_pairMin_wen_witness
#print axioms le_pairMin_becoming_witness
#print axioms le_pairMin_equiv
#print axioms pairMax_ge_left_wen_witness
#print axioms pairMax_ge_left_becoming_witness
#print axioms pairMax_ge_left_equiv
#print axioms pairMax_ge_right_wen_witness
#print axioms pairMax_ge_right_becoming_witness
#print axioms pairMax_ge_right_equiv
#print axioms pairMax_le_wen_witness
#print axioms pairMax_le_becoming_witness
#print axioms pairMax_le_equiv
#print axioms pairMin_swap_wen_witness
#print axioms pairMin_swap_becoming_witness
#print axioms pairMin_swap_equiv
#print axioms pairMax_swap_wen_witness
#print axioms pairMax_swap_becoming_witness
#print axioms pairMax_swap_equiv
#print axioms pairMin_add_pairMax_wen_witness
#print axioms pairMin_add_pairMax_becoming_witness
#print axioms pairMin_add_pairMax_equiv
#print axioms sumBetter_strictOrder_wen_witness
#print axioms sumBetter_strictOrder_becoming_witness
#print axioms sumBetter_strictOrder_equiv
#print axioms floorBetter_strictOrder_wen_witness
#print axioms floorBetter_strictOrder_becoming_witness
#print axioms floorBetter_strictOrder_equiv
#print axioms lexiMinBetter_strictOrder_wen_witness
#print axioms lexiMinBetter_strictOrder_becoming_witness
#print axioms lexiMinBetter_strictOrder_equiv
#print axioms sumBetter_swapInvariant_wen_witness
#print axioms sumBetter_swapInvariant_becoming_witness
#print axioms sumBetter_swapInvariant_equiv
#print axioms floorBetter_swapInvariant_wen_witness
#print axioms floorBetter_swapInvariant_becoming_witness
#print axioms floorBetter_swapInvariant_equiv
#print axioms lexiMinBetter_swapInvariant_wen_witness
#print axioms lexiMinBetter_swapInvariant_becoming_witness
#print axioms lexiMinBetter_swapInvariant_equiv
#print axioms sumBetter_sortedMonotone_wen_witness
#print axioms sumBetter_sortedMonotone_becoming_witness
#print axioms sumBetter_sortedMonotone_equiv
#print axioms lexiMinBetter_sortedMonotone_wen_witness
#print axioms lexiMinBetter_sortedMonotone_becoming_witness
#print axioms lexiMinBetter_sortedMonotone_equiv
#print axioms componentMonotone_of_sortedMonotone_wen_witness
#print axioms componentMonotone_of_sortedMonotone_becoming_witness
#print axioms componentMonotone_of_sortedMonotone_equiv
#print axioms pairOrder_not_entails_both_wen_witness
#print axioms pairOrder_not_entails_both_becoming_witness
#print axioms pairOrder_not_entails_both_equiv
#print axioms profileMin_add_profileMax_wen_witness
#print axioms profileMin_add_profileMax_becoming_witness
#print axioms profileMin_add_profileMax_equiv
#print axioms utilitarianBetter_strictOrder_wen_witness
#print axioms utilitarianBetter_strictOrder_becoming_witness
#print axioms utilitarianBetter_strictOrder_equiv
#print axioms leximinBetter_strictOrder_wen_witness
#print axioms leximinBetter_strictOrder_becoming_witness
#print axioms leximinBetter_strictOrder_equiv
#print axioms utilitarianBetter_pareto_wen_witness
#print axioms utilitarianBetter_pareto_becoming_witness
#print axioms utilitarianBetter_pareto_equiv
#print axioms leximinBetter_pareto_wen_witness
#print axioms leximinBetter_pareto_becoming_witness
#print axioms leximinBetter_pareto_equiv
#print axioms leximinBetter_prefers_bothSupported_wen_witness
#print axioms leximinBetter_prefers_bothSupported_becoming_witness
#print axioms leximinBetter_prefers_bothSupported_equiv
#print axioms mixed_aggregation_reversal_witness_wen_witness
#print axioms mixed_aggregation_reversal_witness_becoming_witness
#print axioms mixed_aggregation_reversal_witness_equiv
#print axioms aggregation_rule_not_entails_both_wen_witness
#print axioms aggregation_rule_not_entails_both_becoming_witness
#print axioms aggregation_rule_not_entails_both_equiv
#print axioms bothSupported_preference_not_entails_wen_witness
#print axioms bothSupported_preference_not_entails_becoming_witness
#print axioms bothSupported_preference_not_entails_equiv
#print axioms lotteryMin_add_lotteryMax_wen_witness
#print axioms lotteryMin_add_lotteryMax_becoming_witness
#print axioms lotteryMin_add_lotteryMax_equiv
#print axioms expectedBetter_strictOrder_wen_witness
#print axioms expectedBetter_strictOrder_becoming_witness
#print axioms expectedBetter_strictOrder_equiv
#print axioms lexiFloorBetter_strictOrder_wen_witness
#print axioms lexiFloorBetter_strictOrder_becoming_witness
#print axioms lexiFloorBetter_strictOrder_equiv
#print axioms expectedBetter_swapInvariant_wen_witness
#print axioms expectedBetter_swapInvariant_becoming_witness
#print axioms expectedBetter_swapInvariant_equiv
#print axioms lexiFloorBetter_swapInvariant_wen_witness
#print axioms lexiFloorBetter_swapInvariant_becoming_witness
#print axioms lexiFloorBetter_swapInvariant_equiv
#print axioms expectedBetter_stochasticMonotone_wen_witness
#print axioms expectedBetter_stochasticMonotone_becoming_witness
#print axioms expectedBetter_stochasticMonotone_equiv
#print axioms lexiFloorBetter_stochasticMonotone_wen_witness
#print axioms lexiFloorBetter_stochasticMonotone_becoming_witness
#print axioms lexiFloorBetter_stochasticMonotone_equiv
#print axioms lottery_swap_invariant_wen_witness
#print axioms lottery_swap_invariant_becoming_witness
#print axioms lottery_swap_invariant_equiv
#print axioms stochastic_risk_attitude_reversal_wen_witness
#print axioms stochastic_risk_attitude_reversal_becoming_witness
#print axioms stochastic_risk_attitude_reversal_equiv
#print axioms risk_attitude_not_entails_both_wen_witness
#print axioms risk_attitude_not_entails_both_becoming_witness
#print axioms risk_attitude_not_entails_both_equiv
#print axioms triangle_each_context_has_local_section_wen_witness
#print axioms triangle_each_context_has_local_section_becoming_witness
#print axioms triangle_each_context_has_local_section_equiv
#print axioms triangle_any_two_contexts_have_common_section_wen_witness
#print axioms triangle_any_two_contexts_have_common_section_becoming_witness
#print axioms triangle_any_two_contexts_have_common_section_equiv
#print axioms triangle_no_global_section_wen_witness
#print axioms triangle_no_global_section_becoming_witness
#print axioms triangle_no_global_section_equiv
#print axioms triangle_no_global_classical_assignment_wen_witness
#print axioms triangle_no_global_classical_assignment_becoming_witness
#print axioms triangle_no_global_classical_assignment_equiv
#print axioms specker_contextual_valuations_not_entails_wen_witness
#print axioms specker_contextual_valuations_not_entails_becoming_witness
#print axioms specker_contextual_valuations_not_entails_equiv
#print axioms context_indexed_not_entails_wen_witness
#print axioms context_indexed_not_entails_becoming_witness
#print axioms context_indexed_not_entails_equiv

end WenEquivalence.EvaluativeIndependence
