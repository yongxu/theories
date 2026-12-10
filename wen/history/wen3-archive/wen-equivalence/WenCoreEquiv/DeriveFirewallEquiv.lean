import Becoming.FinitePrefixFirewall
import WenCoreExport.DeriveFirewallExport

set_option autoImplicit false

namespace WenCoreEquiv.DeriveFirewall

open DaoliKernelExport
open Becoming.Kernel.Modal
open Becoming.FinitePrefixFirewall

universe u v w x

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

theorem box_iff_modal_box {S : Type u} (R : S → S → Prop) (P : S → Prop) (z : S) :
    DaoliKernelExport.Box.{u} S R P z ↔ Becoming.Kernel.Modal.Box R P z :=
  Iff.rfl

theorem closed_iff_modal_closed {S : Type u} (R : S → S → Prop) (P : S → Prop) :
    DaoliKernelExport.Closed.{u} S R P ↔ Becoming.Kernel.Modal.Closed R P :=
  Iff.rfl

-- 1. agree_refutes_exact_classifier

def agree_refutes_exact_classifier_wen_stmt : Prop :=
  ∀ (U : Type u) (Agree : U → U → Prop) (TailProp : U → Prop)
    (u1 u2 : U), Agree u1 u2 → TailProp u1 → (TailProp u2 → DFalse) →
    ∀ (cert : U → Prop), DaoliKernelExport.Closed.{u} U Agree cert →
      DAnd ((∀ u, cert u → TailProp u) → cert u1 → DFalse)
        (DAnd ((∀ u, TailProp u → cert u) → cert u2)
              (DAnd (∀ u, TailProp u → cert u) (∀ u, cert u → TailProp u) → DFalse))

def agree_refutes_exact_classifier_becoming_stmt : Prop :=
  ∀ (U : Type u) (Agree : U → U → Prop) (TailProp : U → Prop)
    (u1 u2 : U), Agree u1 u2 → TailProp u1 → ¬ TailProp u2 →
    ∀ (cert : U → Prop), Becoming.Kernel.Modal.Closed Agree cert →
      ((∀ u, cert u → TailProp u) → ¬ cert u1) ∧
      ((∀ u, TailProp u → cert u) → cert u2) ∧
      ¬ ((∀ u, TailProp u → cert u) ∧ (∀ u, cert u → TailProp u))

theorem agree_refutes_exact_classifier_wen_witness :
    agree_refutes_exact_classifier_wen_stmt.{u} :=
  @DaoliKernelExport.agree_refutes_exact_classifier.{u}

theorem agree_refutes_exact_classifier_becoming_witness :
    agree_refutes_exact_classifier_becoming_stmt.{u} :=
  fun U Agree TailProp u1 u2 hAgree hYes hNo cert hClosed =>
    @Becoming.FinitePrefixFirewall.agree_refutes_exact_classifier.{u}
      U Agree TailProp u1 u2 hAgree hYes hNo cert hClosed

theorem agree_refutes_exact_classifier_equiv :
    agree_refutes_exact_classifier_wen_stmt.{u} ↔
    agree_refutes_exact_classifier_becoming_stmt.{u} := by
  constructor
  · intro h U Agree TailProp u1 u2 hAgree hYes hNo cert hClosed
    have raw := h U Agree TailProp u1 u2 hAgree hYes ((dnot_iff_not _).mpr hNo) cert
      ((closed_iff_modal_closed _ _).mpr hClosed)
    have ⟨h1, rest⟩ := (dand_iff_and _ _).mp raw
    have ⟨h2, h3⟩ := (dand_iff_and _ _).mp rest
    exact ⟨fun hs hc => ((dnot_iff_not _).mp (h1 hs)) hc, h2,
      fun hBoth => ((dnot_iff_not _).mp h3) ((dand_iff_and _ _).mpr hBoth)⟩
  · intro h U Agree TailProp u1 u2 hAgree hYes hNo cert hClosed
    have ⟨h1, h2, h3⟩ := h U Agree TailProp u1 u2 hAgree hYes ((dnot_iff_not _).mp hNo) cert
      ((closed_iff_modal_closed _ _).mp hClosed)
    refine (dand_iff_and _ _).mpr ⟨fun hs hc => ((dnot_iff_not _).mpr (h1 hs)) hc, ?_⟩
    exact (dand_iff_and _ _).mpr ⟨h2, (dnot_iff_not _).mpr fun hBoth => h3 ((dand_iff_and _ _).mp hBoth)⟩

-- 2. prefix_factored_closed

def prefix_factored_closed_wen_stmt : Prop :=
  ∀ (Tr : Type u) (Q : Type v) (prefixOf : DNat → Tr → Q) (T : DNat) (clf : Q → Prop),
    DaoliKernelExport.Closed.{u} Tr
      (fun a b => DEq.{(v + 1)} Q (prefixOf T a) (prefixOf T b))
      (fun t => clf (prefixOf T t))

def prefix_factored_closed_becoming_stmt : Prop :=
  ∀ (Tr : Type u) (Q : Type v) (prefixOf : Nat → Tr → Q) (T : Nat) (clf : Q → Prop),
    Becoming.Kernel.Modal.Closed
      (fun a b => prefixOf T a = prefixOf T b)
      (fun t => clf (prefixOf T t))

theorem prefix_factored_closed_wen_witness :
    prefix_factored_closed_wen_stmt.{u, v} :=
  @DaoliKernelExport.prefix_factored_closed.{u, v}

theorem prefix_factored_closed_becoming_witness :
    prefix_factored_closed_becoming_stmt.{u, v} :=
  @Becoming.FinitePrefixFirewall.prefix_factored_closed.{u, v}

theorem prefix_factored_closed_equiv :
    prefix_factored_closed_wen_stmt.{u, v} ↔
    prefix_factored_closed_becoming_stmt.{u, v} := by
  constructor
  · intro h Tr Q prefixOf T clf x hx y heq
    have hc := h Tr Q (fun dn => prefixOf (natOfDn dn)) (dnOfNat T) clf x
    have hT : natOfDn (dnOfNat T) = T := natOfDn_dnOfNat T
    rw [hT] at hc
    exact hc hx y ((deq_iff_eq _ _).mpr heq)
  · intro h Tr Q prefixOf T clf x hx y heq
    have hc := h Tr Q (fun n => prefixOf (dnOfNat n)) (natOfDn T) clf x
    have hT : dnOfNat (natOfDn T) = T := dnOfNat_natOfDn T
    rw [hT] at hc
    exact hc hx y ((deq_iff_eq _ _).mp heq)

-- 3. sound_prefix_monitor_passes_bad

def sound_prefix_monitor_passes_bad_wen_stmt : Prop :=
  ∀ (Tr : Type u) (Q : Type v) (prefixOf : DNat → Tr → Q) (T : DNat)
    (TailProp : Tr → Prop) (tGood tBad : Tr),
    DEq.{(v + 1)} Q (prefixOf T tGood) (prefixOf T tBad) →
    TailProp tGood →
    ∀ (refutes : Q → DBool),
      (∀ t, TailProp t → DEq.{1} DBool (refutes (prefixOf T t)) DBool.bfalse) →
      DEq.{1} DBool (refutes (prefixOf T tBad)) DBool.bfalse

def sound_prefix_monitor_passes_bad_becoming_stmt : Prop :=
  ∀ (Tr : Type u) (Q : Type v) (prefixOf : Nat → Tr → Q) (T : Nat)
    (TailProp : Tr → Prop) (tGood tBad : Tr),
    prefixOf T tGood = prefixOf T tBad →
    TailProp tGood →
    ∀ (refutes : Q → Bool),
      (∀ t, TailProp t → refutes (prefixOf T t) = false) →
      refutes (prefixOf T tBad) = false

theorem sound_prefix_monitor_passes_bad_wen_witness :
    sound_prefix_monitor_passes_bad_wen_stmt.{u, v} :=
  @DaoliKernelExport.sound_prefix_monitor_passes_bad.{u, v}

theorem sound_prefix_monitor_passes_bad_becoming_witness :
    sound_prefix_monitor_passes_bad_becoming_stmt.{u, v} :=
  fun Tr Q prefixOf T TailProp tGood tBad hAgree hYes refutes hSound =>
    @Becoming.FinitePrefixFirewall.sound_prefix_monitor_passes_bad.{u, v}
      Tr Q prefixOf T TailProp tGood tBad hAgree hYes refutes hSound

theorem sound_prefix_monitor_passes_bad_equiv :
    sound_prefix_monitor_passes_bad_wen_stmt.{u, v} ↔
    sound_prefix_monitor_passes_bad_becoming_stmt.{u, v} := by
  constructor
  · intro h Tr Q prefixOf T TailProp tGood tBad hAgree hYes refutes hSound
    have hT : natOfDn (dnOfNat T) = T := natOfDn_dnOfNat T
    have res := h Tr Q (fun dn => prefixOf (natOfDn dn)) (dnOfNat T) TailProp tGood tBad
      ((deq_iff_eq _ _).mpr (by dsimp only; rw [hT]; exact hAgree))
      hYes
      (fun q => dbOfBool (refutes q))
      (fun t ht => (deq_iff_eq _ _).mpr (by dsimp only; rw [hT, hSound t ht]; rfl))
    have resEq := (deq_iff_eq _ _).mp res
    dsimp only at resEq
    rw [hT] at resEq
    have resBool := congrArg boolOfDb resEq
    rw [boolOfDb_dbOfBool] at resBool
    exact resBool
  · intro h Tr Q prefixOf T TailProp tGood tBad hAgree hYes refutes hSound
    have hT : dnOfNat (natOfDn T) = T := dnOfNat_natOfDn T
    have res := h Tr Q (fun n => prefixOf (dnOfNat n)) (natOfDn T) TailProp tGood tBad
      (by dsimp only; rw [hT]; exact (deq_iff_eq _ _).mp hAgree)
      hYes
      (fun q => boolOfDb (refutes q))
      (fun t ht => by
        have eqDb := (deq_iff_eq _ _).mp (hSound t ht)
        dsimp only; rw [hT, eqDb]; rfl)
    dsimp only at res
    rw [hT] at res
    have eqDb := congrArg dbOfBool res
    rw [dbOfBool_boolOfDb] at eqDb
    exact (deq_iff_eq _ _).mpr eqDb

-- 4. prefix_split_not_both_right

def prefix_split_not_both_right_wen_stmt : Prop :=
  ∀ (S : Type u) (Q : Type v) (W : Type w) (V : Type x)
    (reads : W → V → Prop),
    (∀ w a b, reads w a → reads w b → DEq.{(x + 1)} V a b) →
    ∀ (pred : Q → W) (q : S → Q) (val : S → V) (s1 s2 : S),
      DEq.{(v + 1)} Q (q s1) (q s2) →
      (DEq.{(x + 1)} V (val s1) (val s2) → DFalse) →
      DAnd (reads (pred (q s1)) (val s1)) (reads (pred (q s2)) (val s2)) → DFalse

def prefix_split_not_both_right_becoming_stmt : Prop :=
  ∀ (S : Type u) (Q : Type v) (W : Type w) (V : Type x)
    (reads : W → V → Prop),
    (∀ w a b, reads w a → reads w b → a = b) →
    ∀ (pred : Q → W) (q : S → Q) (val : S → V) (s1 s2 : S),
      q s1 = q s2 → val s1 ≠ val s2 →
      ¬ (reads (pred (q s1)) (val s1) ∧ reads (pred (q s2)) (val s2))

theorem prefix_split_not_both_right_wen_witness :
    prefix_split_not_both_right_wen_stmt.{u, v, w, x} :=
  @DaoliKernelExport.prefix_split_not_both_right.{u, v, w, x}

theorem prefix_split_not_both_right_becoming_witness :
    prefix_split_not_both_right_becoming_stmt.{u, v, w, x} :=
  fun S Q W V reads hOne pred q val s1 s2 hAgree hDiff =>
    @Becoming.FinitePrefixFirewall.prefix_split_not_both_right.{u, v, w, x}
      S Q W V reads hOne pred q val s1 s2 hAgree hDiff

theorem prefix_split_not_both_right_equiv :
    prefix_split_not_both_right_wen_stmt.{u, v, w, x} ↔
    prefix_split_not_both_right_becoming_stmt.{u, v, w, x} := by
  constructor
  · intro h S Q W V reads hOne pred q val s1 s2 hAgree hDiff hPair
    have raw := h S Q W V reads (fun w a b ha hb => (deq_iff_eq _ _).mpr (hOne w a b ha hb))
      pred q val s1 s2 ((deq_iff_eq _ _).mpr hAgree)
      ((dnot_iff_not _).mpr fun heq => hDiff ((deq_iff_eq _ _).mp heq))
      ((dand_iff_and _ _).mpr hPair)
    exact (dnot_iff_not _).mp (fun x => x) raw
  · intro h S Q W V reads hOne pred q val s1 s2 hAgree hDiff hPair
    have raw := h S Q W V reads (fun w a b ha hb => (deq_iff_eq _ _).mp (hOne w a b ha hb))
      pred q val s1 s2 ((deq_iff_eq _ _).mp hAgree)
      (fun heq => nomatch (hDiff ((deq_iff_eq _ _).mpr heq)))
      ((dand_iff_and _ _).mp hPair)
    exact False.elim raw

-- 5. through_closed

def through_closed_wen_stmt : Prop :=
  ∀ (U : Type u) (Agree : U → U → Prop) (select : U → Prop),
    (∀ x y, Agree x y → DAnd (select x → select y) (select y → select x)) →
    DAnd (DaoliKernelExport.Closed.{u} U Agree select)
         (DaoliKernelExport.Closed.{u} U (fun a b => Agree b a) select)

def through_closed_becoming_stmt : Prop :=
  ∀ (U : Type u) (Agree : U → U → Prop) (select : U → Prop),
    (∀ x y, Agree x y → (select x ↔ select y)) →
    Becoming.Kernel.Modal.Closed Agree select ∧
    Becoming.Kernel.Modal.Closed (fun a b => Agree b a) select

theorem through_closed_wen_witness : through_closed_wen_stmt.{u} :=
  @DaoliKernelExport.through_closed.{u}

theorem through_closed_becoming_witness : through_closed_becoming_stmt.{u} :=
  fun U Agree select hThrough =>
    @Becoming.FinitePrefixFirewall.through_closed.{u} U Agree select hThrough

theorem through_closed_equiv :
    through_closed_wen_stmt.{u} ↔ through_closed_becoming_stmt.{u} := by
  constructor
  · intro h U Agree select hThrough
    have raw := h U Agree select (fun x y hxy => (dand_iff_and _ _).mpr ⟨(hThrough x y hxy).1, (hThrough x y hxy).2⟩)
    exact (dand_iff_and _ _).mp raw
  · intro h U Agree select hThrough
    have raw := h U Agree select (fun x y hxy =>
      let ⟨h1, h2⟩ := (dand_iff_and _ _).mp (hThrough x y hxy)
      ⟨h1, h2⟩)
    exact (dand_iff_and _ _).mpr raw

-- 6. unselected_beyond_agree

def unselected_beyond_agree_wen_stmt : Prop :=
  ∀ (U : Type u) (Agree : U → U → Prop) (C select Tail : U → Prop) (g : U),
    (∀ x y, Agree x y → DAnd (select x → select y) (select y → select x)) →
    DaoliKernelExport.Exists.{u + 1} U (fun h => DAnd (C h) (DAnd (Agree h g) (Tail h))) →
    select g →
    DaoliKernelExport.Exists.{u + 1} U (fun h => DAnd (C h) (DAnd (select h) (DAnd (Agree h g) (Tail h))))

def unselected_beyond_agree_becoming_stmt : Prop :=
  ∀ (U : Type u) (Agree : U → U → Prop) (C select Tail : U → Prop) (g : U),
    (∀ x y, Agree x y → (select x ↔ select y)) →
    (∃ h, C h ∧ Agree h g ∧ Tail h) →
    select g →
    ∃ h, C h ∧ select h ∧ Agree h g ∧ Tail h

theorem unselected_beyond_agree_wen_witness :
    unselected_beyond_agree_wen_stmt.{u} :=
  @DaoliKernelExport.unselected_beyond_agree.{u}

theorem unselected_beyond_agree_becoming_witness :
    unselected_beyond_agree_becoming_stmt.{u} :=
  fun U Agree C select Tail g hThrough hWitness chosen =>
    @Becoming.FinitePrefixFirewall.unselected_beyond_agree.{u}
      U Agree C select Tail g hThrough hWitness chosen

theorem unselected_beyond_agree_equiv :
    unselected_beyond_agree_wen_stmt.{u} ↔ unselected_beyond_agree_becoming_stmt.{u} := by
  constructor
  · intro h U Agree C select Tail g hThrough hWitness chosen
    have hW : DaoliKernelExport.Exists.{u + 1} U (fun h => DAnd (C h) (DAnd (Agree h g) (Tail h))) := by
      rcases hWitness with ⟨w, hc, hag, ht⟩
      exact DaoliKernelExport.Exists.mk w ((dand_iff_and _ _).mpr ⟨hc, (dand_iff_and _ _).mpr ⟨hag, ht⟩⟩)
    have raw := h U Agree C select Tail g
      (fun x y hxy => (dand_iff_and _ _).mpr ⟨(hThrough x y hxy).1, (hThrough x y hxy).2⟩)
      hW chosen
    rcases (dexists_iff_exists _).mp raw with ⟨w, rest⟩
    have ⟨hc, r1⟩ := (dand_iff_and _ _).mp rest
    have ⟨hs, r2⟩ := (dand_iff_and _ _).mp r1
    have ⟨hag, ht⟩ := (dand_iff_and _ _).mp r2
    exact ⟨w, hc, hs, hag, ht⟩
  · intro h U Agree C select Tail g hThrough hWitness chosen
    have hW : ∃ h, C h ∧ Agree h g ∧ Tail h := by
      rcases (dexists_iff_exists _).mp hWitness with ⟨w, rest⟩
      have ⟨hc, r1⟩ := (dand_iff_and _ _).mp rest
      have ⟨hag, ht⟩ := (dand_iff_and _ _).mp r1
      exact ⟨w, hc, hag, ht⟩
    have ⟨w, hc, hs, hag, ht⟩ := h U Agree C select Tail g
      (fun x y hxy => let ⟨h1, h2⟩ := (dand_iff_and _ _).mp (hThrough x y hxy); ⟨h1, h2⟩)
      hW chosen
    exact DaoliKernelExport.Exists.mk w
      ((dand_iff_and _ _).mpr ⟨hc, (dand_iff_and _ _).mpr ⟨hs, (dand_iff_and _ _).mpr ⟨hag, ht⟩⟩⟩)

#print axioms agree_refutes_exact_classifier_wen_witness
#print axioms agree_refutes_exact_classifier_becoming_witness
#print axioms agree_refutes_exact_classifier_equiv
#print axioms prefix_factored_closed_wen_witness
#print axioms prefix_factored_closed_becoming_witness
#print axioms prefix_factored_closed_equiv
#print axioms sound_prefix_monitor_passes_bad_wen_witness
#print axioms sound_prefix_monitor_passes_bad_becoming_witness
#print axioms sound_prefix_monitor_passes_bad_equiv
#print axioms prefix_split_not_both_right_wen_witness
#print axioms prefix_split_not_both_right_becoming_witness
#print axioms prefix_split_not_both_right_equiv
#print axioms through_closed_wen_witness
#print axioms through_closed_becoming_witness
#print axioms through_closed_equiv
#print axioms unselected_beyond_agree_wen_witness
#print axioms unselected_beyond_agree_becoming_witness
#print axioms unselected_beyond_agree_equiv

end WenCoreEquiv.DeriveFirewall