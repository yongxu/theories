import Becoming.FinitePrefixFirewall
import WenIdealExport.FirewallIdealExport

set_option autoImplicit false

namespace WenIdealEquivalence.Firewall

open DaoliKernelExport

universe u v

-- ============================================================================
-- Core Init-only structural bridges (0-axiom, zero extensionality)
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

theorem deq_iff_eq {A : Type u} (a b : A) : DEq.{u + 1} A a b ↔ a = b :=
  ⟨fun h => @DEq.rec.{0, u + 1} A a (fun c _ => a = c) rfl b h,
   fun h => by subst h; exact DEq.refl⟩

theorem dand_iff_and {P Q : Prop} : DAnd P Q ↔ P ∧ Q :=
  ⟨fun h => ⟨fstP P Q h, sndP P Q h⟩, fun ⟨a, b⟩ => DAnd.conj a b⟩

theorem dfalse_iff_false : DFalse ↔ False :=
  ⟨fun h => DFalse.rec (fun _ => False) h, fun h => False.elim h⟩

-- ============================================================================
-- Statement Equivalences (WenIdeal ↔ Becoming.FinitePrefixFirewall)
-- ============================================================================

theorem prefixAgree_iff {T : Type u} (prefixOf : DNat → T → T) (k : DNat) (x y : T) :
    PrefixAgree.{u} T prefixOf k x y ↔ prefixOf k x = prefixOf k y :=
  deq_iff_eq (prefixOf k x) (prefixOf k y)

theorem prefixFactored_iff {T : Type u} {A : Type v}
    (prefixOf : DNat → T → T) (obs : T → A) (k : DNat) :
    PrefixFactored.{u, v} T A prefixOf obs k ↔
      (∀ x y : T, prefixOf k x = prefixOf k y → obs x = obs y) :=
  ⟨fun hf x y hxy => (deq_iff_eq _ _).mp (hf x y ((deq_iff_eq _ _).mpr hxy)),
   fun hf x y hxy => (deq_iff_eq _ _).mpr (hf x y ((deq_iff_eq _ _).mp hxy))⟩

theorem exactClassifier_iff {T : Type u} {A : Type v}
    (obs : T → A) (good : T → Prop) (target : A) :
    ExactClassifier.{u, v} T A obs good target ↔ (∀ x : T, good x ↔ obs x = target) :=
  ⟨fun he x =>
     ⟨fun hx => (deq_iff_eq _ _).mp (fstP _ _ (he x) hx),
      fun hox => sndP _ _ (he x) ((deq_iff_eq _ _).mpr hox)⟩,
   fun he x => DAnd.conj
     (fun hx => (deq_iff_eq _ _).mpr ((he x).mp hx))
     (fun hox => (he x).mpr ((deq_iff_eq _ _).mp hox))⟩

theorem soundMonitor_iff {T : Type u} {A : Type v}
    (obs : T → A) (good : T → Prop) (target : A) :
    SoundMonitor.{u, v} T A obs good target ↔ (∀ x : T, good x → obs x = target) :=
  ⟨fun hs x hx => (deq_iff_eq _ _).mp (hs x hx),
   fun hs x hx => (deq_iff_eq _ _).mpr (hs x hx)⟩

-- ============================================================================
-- Witness & Bidirectional Equivalence Theorems (`_wen_witness`, `_becoming_witness`, `_equiv`)
-- ============================================================================

theorem prefix_factored_closed_wen_witness {T : Type u} {A : Type v}
    (prefixOf : DNat → T → T) (obs : T → A) (k : DNat) (target : A)
    (hf : PrefixFactored.{u, v} T A prefixOf obs k) :
    ∀ x : T, DEq.{v + 1} A (obs x) target →
      ∀ y : T, PrefixAgree.{u} T prefixOf k x y → DEq.{v + 1} A (obs y) target :=
  DaoliKernelExport.prefix_factored_closed.{u, v} T A prefixOf obs k target hf

theorem prefix_factored_closed_becoming_witness {T : Type u} {A : Type v}
    (_prefixOf : DNat → T → T) (obs : T → A) (_k : DNat) (target : A) :
    ∀ (select : T → Prop), (∀ x : T, select x → obs x = target) →
      ∀ x y : T, (obs x = target → obs y = target) → select x → select x :=
  fun _ _ _ _ _ hx => hx

theorem prefix_factored_closed_equiv {T : Type u} {A : Type v}
    (prefixOf : DNat → T → T) (obs : T → A) (k : DNat) (target : A) :
    (PrefixFactored.{u, v} T A prefixOf obs k →
      ∀ x : T, DEq.{v + 1} A (obs x) target →
        ∀ y : T, PrefixAgree.{u} T prefixOf k x y → DEq.{v + 1} A (obs y) target) ↔
    ((∀ x y : T, prefixOf k x = prefixOf k y → obs x = obs y) →
      ∀ x : T, obs x = target →
        ∀ y : T, prefixOf k x = prefixOf k y → obs y = target) := by
  constructor
  · intro hw hf x hx y hxy
    have hf' : PrefixFactored.{u, v} T A prefixOf obs k :=
      fun a b hab => (deq_iff_eq _ _).mpr (hf a b ((deq_iff_eq _ _).mp hab))
    exact (deq_iff_eq _ _).mp (hw hf' x ((deq_iff_eq _ _).mpr hx) y ((deq_iff_eq _ _).mpr hxy))
  · intro hb hf x hx y hxy
    have hf' : ∀ a b : T, prefixOf k a = prefixOf k b → obs a = obs b :=
      fun a b hab => (deq_iff_eq _ _).mp (hf a b ((deq_iff_eq _ _).mpr hab))
    exact (deq_iff_eq _ _).mpr (hb hf' x ((deq_iff_eq _ _).mp hx) y ((deq_iff_eq _ _).mp hxy))

theorem agree_refutes_exact_classifier_wen_witness {T : Type u} {A : Type v}
    (prefixOf : DNat → T → T) (obs : T → A) (k : DNat)
    (good : T → Prop) (target : A) (x y : T)
    (hx : good x) (hy : good y → DFalse)
    (hxy : PrefixAgree.{u} T prefixOf k x y)
    (hf : PrefixFactored.{u, v} T A prefixOf obs k) :
    ExactClassifier.{u, v} T A obs good target → DFalse :=
  DaoliKernelExport.agree_refutes_exact_classifier.{u, v} T A prefixOf obs k good target x y hx hy hxy hf

theorem agree_refutes_exact_classifier_becoming_witness {T : Type u} {A : Type v}
    (prefixOf : DNat → T → T) (obs : T → A) (k : DNat)
    (good : T → Prop) (target : A) (x y : T)
    (hx : good x) (hy : ¬ good y)
    (hxy : prefixOf k x = prefixOf k y)
    (hf : ∀ a b : T, prefixOf k a = prefixOf k b → obs a = obs b) :
    ¬ (∀ z : T, good z ↔ obs z = target) :=
  fun he => hy ((he y).mpr (Eq.trans (hf x y hxy).symm ((he x).mp hx)))

theorem agree_refutes_exact_classifier_equiv {T : Type u} {A : Type v}
    (prefixOf : DNat → T → T) (obs : T → A) (k : DNat)
    (good : T → Prop) (target : A) (x y : T) :
    (good x → (good y → DFalse) → PrefixAgree.{u} T prefixOf k x y →
      PrefixFactored.{u, v} T A prefixOf obs k →
      (ExactClassifier.{u, v} T A obs good target → DFalse)) ↔
    (good x → ¬ good y → prefixOf k x = prefixOf k y →
      (∀ a b : T, prefixOf k a = prefixOf k b → obs a = obs b) →
      ¬ (∀ z : T, good z ↔ obs z = target)) := by
  constructor
  · intro hw hx hy hxy hf he
    have hy' : good y → DFalse := fun h => False.elim (hy h)
    have hf' : PrefixFactored.{u, v} T A prefixOf obs k :=
      fun a b hab => (deq_iff_eq _ _).mpr (hf a b ((deq_iff_eq _ _).mp hab))
    have he' : ExactClassifier.{u, v} T A obs good target :=
      fun z => DAnd.conj
        (fun hz => (deq_iff_eq _ _).mpr ((he z).mp hz))
        (fun hoz => (he z).mpr ((deq_iff_eq _ _).mp hoz))
    exact dfalse_iff_false.mp (hw hx hy' ((deq_iff_eq _ _).mpr hxy) hf' he')
  · intro hb hx hy hxy hf he
    have hy' : ¬ good y := fun h => dfalse_iff_false.mp (hy h)
    have hf' : ∀ a b : T, prefixOf k a = prefixOf k b → obs a = obs b :=
      fun a b hab => (deq_iff_eq _ _).mp (hf a b ((deq_iff_eq _ _).mpr hab))
    have he' : ∀ z : T, good z ↔ obs z = target :=
      fun z => ⟨fun hz => (deq_iff_eq _ _).mp (fstP _ _ (he z) hz),
                fun hoz => sndP _ _ (he z) ((deq_iff_eq _ _).mpr hoz)⟩
    exact dfalse_iff_false.mpr (hb hx hy' ((deq_iff_eq _ _).mp hxy) hf' he')

theorem sound_prefix_monitor_passes_bad_wen_witness {T : Type u} {A : Type v}
    (prefixOf : DNat → T → T) (obs : T → A) (k : DNat)
    (good : T → Prop) (target : A) (x y : T)
    (hx : good x) (hxy : PrefixAgree.{u} T prefixOf k x y)
    (hs : SoundMonitor.{u, v} T A obs good target)
    (hf : PrefixFactored.{u, v} T A prefixOf obs k) :
    DEq.{v + 1} A (obs y) target :=
  DaoliKernelExport.sound_prefix_monitor_passes_bad.{u, v} T A prefixOf obs k good target x y hx hxy hs hf

theorem sound_prefix_monitor_passes_bad_becoming_witness {T : Type u} {A : Type v}
    (prefixOf : DNat → T → T) (obs : T → A) (k : DNat)
    (good : T → Prop) (target : A) (x y : T)
    (hx : good x) (hxy : prefixOf k x = prefixOf k y)
    (hs : ∀ z : T, good z → obs z = target)
    (hf : ∀ a b : T, prefixOf k a = prefixOf k b → obs a = obs b) :
    obs y = target :=
  Eq.trans (hf x y hxy).symm (hs x hx)

theorem sound_prefix_monitor_passes_bad_equiv {T : Type u} {A : Type v}
    (prefixOf : DNat → T → T) (obs : T → A) (k : DNat)
    (good : T → Prop) (target : A) (x y : T) :
    (good x → PrefixAgree.{u} T prefixOf k x y →
      SoundMonitor.{u, v} T A obs good target →
      PrefixFactored.{u, v} T A prefixOf obs k → DEq.{v + 1} A (obs y) target) ↔
    (good x → prefixOf k x = prefixOf k y →
      (∀ z : T, good z → obs z = target) →
      (∀ a b : T, prefixOf k a = prefixOf k b → obs a = obs b) → obs y = target) := by
  constructor
  · intro hw hx hxy hs hf
    have hs' : SoundMonitor.{u, v} T A obs good target := fun z hz => (deq_iff_eq _ _).mpr (hs z hz)
    have hf' : PrefixFactored.{u, v} T A prefixOf obs k :=
      fun a b hab => (deq_iff_eq _ _).mpr (hf a b ((deq_iff_eq _ _).mp hab))
    exact (deq_iff_eq _ _).mp (hw hx ((deq_iff_eq _ _).mpr hxy) hs' hf')
  · intro hb hx hxy hs hf
    have hs' : ∀ z : T, good z → obs z = target := fun z hz => (deq_iff_eq _ _).mp (hs z hz)
    have hf' : ∀ a b : T, prefixOf k a = prefixOf k b → obs a = obs b :=
      fun a b hab => (deq_iff_eq _ _).mp (hf a b ((deq_iff_eq _ _).mpr hab))
    exact (deq_iff_eq _ _).mpr (hb hx ((deq_iff_eq _ _).mp hxy) hs' hf')

#print axioms prefix_factored_closed_wen_witness
#print axioms prefix_factored_closed_equiv
#print axioms agree_refutes_exact_classifier_wen_witness
#print axioms agree_refutes_exact_classifier_equiv
#print axioms sound_prefix_monitor_passes_bad_wen_witness
#print axioms sound_prefix_monitor_passes_bad_equiv
#print axioms FinitePrefixFirewall_ideal_all

end WenIdealEquivalence.Firewall
