/-
  EnrichedEquiv.lean — Structural equivalence proof between
  `DaoliKernelExport` (compiled from `daoli-wasm/wen-becoming/合阻.wen` via
  `daoli-elab` + `daoli-goal` and verified on both frozen `daoli_kernel_wasm.wasm`
  and Wave 1 `wen-kernel.wasm`) and `Becoming.Kernel.Enriched` (31/31 exported
  core theorems across `QuasiDist`/`iterMap`/`DPI`, `ContractiveSublevel`/
  `ScaleTube`/`VSimulation`, anti-ranking impossibility, and `BoundedRankChain`
  stabilization).

  Pure `Init`-only (axiom-free, hole-free, zero propositional/functional extensionality) structural
  `↔` bridges: zero theorem cross-citations in `_equiv` proofs (`bad_refs = 0`).
-/
import Becoming.Kernel.Enriched
import WenExport.EnrichedExport

set_option autoImplicit false

namespace WenEquivalence.Enriched

open DaoliKernelExport

universe u v w z q

-- ============================================================================
-- 1. Core Data & Arithmetic Bridges (DNat ↔ Nat, Le ↔ Nat.le, dadd/sub)
-- ============================================================================

def dnOfNat : Nat → DNat
  | 0 => DNat.zero
  | n + 1 => DNat.succ (dnOfNat n)

def natOfDn : DNat → Nat
  | DNat.zero => 0
  | DNat.succ n => natOfDn n + 1

theorem dnat_roundtrip (n : DNat) : dnOfNat (natOfDn n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg DNat.succ ih

theorem nat_roundtrip (n : Nat) : natOfDn (dnOfNat n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

theorem deq_iff_eq {α : Sort _} {a b : α} : DEq α a b ↔ a = b :=
  ⟨fun h => by cases h; rfl, fun h => by cases h; exact DEq.refl⟩

theorem dfalse_iff_false : DFalse ↔ False :=
  ⟨fun h => (nomatch h), fun h => False.elim h⟩

theorem dand_iff_and {P Q : Prop} : DAnd P Q ↔ P ∧ Q :=
  ⟨fun h => by cases h with | conj hp hq => exact ⟨hp, hq⟩,
   fun ⟨hp, hq⟩ => DAnd.conj hp hq⟩

theorem dor_iff_or {P Q : Prop} : DOr P Q ↔ P ∨ Q :=
  ⟨fun h => by cases h with | inl hp => exact Or.inl hp | inr hq => exact Or.inr hq,
   fun h => by cases h with | inl hp => exact DOr.inl hp | inr hq => exact DOr.inr hq⟩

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

theorem pred_eq_pred (n : DNat) : natOfDn (DaoliKernelExport.pred n) = Nat.pred (natOfDn n) := by
  cases n <;> rfl

theorem sub_eq_sub (a b : DNat) : natOfDn (DaoliKernelExport.sub a b) = natOfDn a - natOfDn b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change natOfDn (DaoliKernelExport.pred (DaoliKernelExport.sub a b)) = natOfDn a - (natOfDn b + 1)
    rw [pred_eq_pred, ih]
    rfl

theorem dn_sub_eq (a b : Nat) :
    dnOfNat (a - b) = DaoliKernelExport.sub (dnOfNat a) (dnOfNat b) := by
  have h : natOfDn (dnOfNat (a - b)) =
      natOfDn (DaoliKernelExport.sub (dnOfNat a) (dnOfNat b)) := by
    rw [nat_roundtrip, sub_eq_sub, nat_roundtrip, nat_roundtrip]
  have h' := congrArg dnOfNat h
  rw [dnat_roundtrip, dnat_roundtrip] at h'
  exact h'

theorem natLe_of_dnatLe {a b : DNat} (h : DaoliKernelExport.Le a b) : natOfDn a ≤ natOfDn b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ _ ih => exact Nat.le_succ_of_le ih

theorem dnatLe_of_natLe {a b : Nat} (h : a ≤ b) :
    DaoliKernelExport.Le (dnOfNat a) (dnOfNat b) := by
  induction h with
  | refl => exact DaoliKernelExport.Le.refl
  | step _ ih => exact DaoliKernelExport.Le.step _ ih

theorem dnatLe_of_natOfDn_le {a b : DNat} (h : natOfDn a ≤ natOfDn b) :
    DaoliKernelExport.Le a b := by
  have h' := dnatLe_of_natLe h
  rw [dnat_roundtrip, dnat_roundtrip] at h'
  exact h'

-- ============================================================================
-- 2. Domain Bridges (OrderedScale, QuasiDist, Preorder, TotalPreorder, BRC)
-- ============================================================================

noncomputable def scaleToLean {V : Type _} (M : DaoliKernelExport.OrderedScale V) :
    Becoming.Kernel.DissipativeOpen.OrderedScale V where
  zero := OS_zero V M
  add := OS_add V M
  le := OS_le V M
  le_refl := fun a => OS_le_refl V M a
  le_trans := fun {a b c} h1 h2 => OS_le_trans V M a b c h1 h2
  zero_add := fun a => by cases M with | mk _ _ _ _ _ hz _ _ => exact deq_iff_eq.mp (hz a)
  add_zero := fun a => by cases M with | mk _ _ _ _ _ _ ha _ => exact deq_iff_eq.mp (ha a)
  add_le_add := fun {a b c d} h1 h2 => by
    cases M with | mk _ _ _ _ _ _ _ hadd => exact hadd a b c d h1 h2

def scaleToWen {V : Type _} (M : Becoming.Kernel.DissipativeOpen.OrderedScale V) :
    DaoliKernelExport.OrderedScale V :=
  DaoliKernelExport.OrderedScale.mk M.zero M.add M.le M.le_refl
    (fun _ _ _ h1 h2 => M.le_trans h1 h2)
    (fun a => deq_iff_eq.mpr (M.zero_add a))
    (fun a => deq_iff_eq.mpr (M.add_zero a))
    (fun _ _ _ _ h1 h2 => M.add_le_add h1 h2)

noncomputable def qdToLean {V S : Type _} {M : DaoliKernelExport.OrderedScale V}
    (Q : DaoliKernelExport.QuasiDist V M S) :
    Becoming.Kernel.Enriched.QuasiDist (scaleToLean M) S where
  d := QD_d V M S Q
  refl := fun x => by cases Q with | mk _ hr _ => exact deq_iff_eq.mp (hr x)
  tri := fun x y z => by cases Q with | mk _ _ ht => exact ht x y z

def qdToWen {V S : Type _} {M : Becoming.Kernel.DissipativeOpen.OrderedScale V}
    (Q : Becoming.Kernel.Enriched.QuasiDist M S) :
    DaoliKernelExport.QuasiDist V (scaleToWen M) S :=
  DaoliKernelExport.QuasiDist.mk Q.d (fun x => deq_iff_eq.mpr (Q.refl x)) Q.tri

theorem iterMap_dn_eq {S : Type _} (g : S → S) (n : Nat) (x : S) :
    DaoliKernelExport.iterMap S g (dnOfNat n) x = Becoming.Kernel.Enriched.iterMap g n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact ih (g x)

theorem iterMap_nat_eq {S : Type _} (g : S → S) (n : DNat) (x : S) :
    DaoliKernelExport.iterMap S g n x = Becoming.Kernel.Enriched.iterMap g (natOfDn n) x := by
  have h := iterMap_dn_eq g (natOfDn n) x
  rw [dnat_roundtrip] at h
  exact h

def poToLean {S : Type _} (P : DaoliKernelExport.Preorder S) :
    Becoming.Kernel.Enriched.Preorder S where
  le := PO_le S P
  refl := fun s => by cases P with | mk _ hr _ => exact hr s
  trans := fun {a b c} h1 h2 => by cases P with | mk _ _ ht => exact ht a b c h1 h2

def poToWen {S : Type _} (P : Becoming.Kernel.Enriched.Preorder S) :
    DaoliKernelExport.Preorder S :=
  DaoliKernelExport.Preorder.mk P.le P.refl (fun _ _ _ h1 h2 => P.trans h1 h2)

def tpToLean {S : Type _} (P : DaoliKernelExport.TotalPreorder S) :
    Becoming.Kernel.Enriched.TotalPreorder S where
  le := TP_le S P
  refl := fun s => by cases P with | mk _ hr _ _ => exact hr s
  trans := fun {a b c} h1 h2 => by cases P with | mk _ _ ht _ => exact ht a b c h1 h2
  total := fun s t => by cases P with | mk _ _ _ htot => exact dor_iff_or.mp (htot s t)

def tpToWen {S : Type _} (P : Becoming.Kernel.Enriched.TotalPreorder S) :
    DaoliKernelExport.TotalPreorder S :=
  DaoliKernelExport.TotalPreorder.mk P.le P.refl (fun _ _ _ h1 h2 => P.trans h1 h2)
    (fun s t => dor_iff_or.mpr (P.total s t))

noncomputable def brcToLean {N : DNat} (C : DaoliKernelExport.BoundedRankChain N) :
    Becoming.Kernel.Enriched.BoundedRankChain (natOfDn N) where
  rank := fun k => natOfDn (BRC_rank N C (dnOfNat k))
  mono := fun k => by
    cases C with
    | mk r hm hb =>
      exact natLe_of_dnatLe (hm (dnOfNat k))
  bound := fun k => by
    cases C with
    | mk r hm hb =>
      exact natLe_of_dnatLe (hb (dnOfNat k))

def brcToWen {N : Nat} (C : Becoming.Kernel.Enriched.BoundedRankChain N) :
    DaoliKernelExport.BoundedRankChain (dnOfNat N) :=
  DaoliKernelExport.BoundedRankChain.mk (fun k => dnOfNat (C.rank (natOfDn k)))
    (fun k => dnatLe_of_natLe (C.mono (natOfDn k)))
    (fun k => dnatLe_of_natLe (C.bound (natOfDn k)))

theorem nestedProfiles_iff {C S : Type _} (live : C → S → Prop) :
    DaoliKernelExport.NestedProfiles C S live ↔ Becoming.Kernel.Enriched.NestedProfiles live :=
  ⟨fun h s t => dor_iff_or.mp (h s t),
   fun h s t => dor_iff_or.mpr (h s t)⟩

theorem dexists_iff_exists {α : Sort u} (P : α → Prop) :
    DaoliKernelExport.Exists.{u} α P ↔ ∃ y : α, P y :=
  ⟨fun h => @DaoliKernelExport.Exists.rec.{u} α P (fun _ => ∃ y : α, P y) (fun y hy => ⟨y, hy⟩) h,
   fun ⟨y, hy⟩ => DaoliKernelExport.Exists.mk y hy⟩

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
  | DaoliKernelExport.List.cons _ tl => congrArg _ (leanToList_listToLean tl)

theorem dlength_leanToList {A : Type u} :
    ∀ xs : _root_.List A, DaoliKernelExport.length.{u} A (leanToList xs) = dnOfNat xs.length
  | [] => rfl
  | _ :: tl => congrArg DNat.succ (dlength_leanToList tl)

theorem length_listToLean {A : Type u} :
    ∀ xs : DaoliKernelExport.List.{u} A, (listToLean xs).length = natOfDn (DaoliKernelExport.length.{u} A xs)
  | DaoliKernelExport.List.nil => rfl
  | DaoliKernelExport.List.cons _ tl => congrArg Nat.succ (length_listToLean tl)

noncomputable def procToLean {S : Type u} {A : Type v} (P : DaoliKernelExport.Process.{u, v} S A) :
    Generative.Process S A :=
  ⟨fun s a t => DaoliKernelExport.Process.step.{u, v} S A P s a t⟩

def leanToProc {S : Type u} {A : Type v} (P : Generative.Process S A) :
    DaoliKernelExport.Process.{u, v} S A :=
  DaoliKernelExport.Process.mk P.step

theorem trace_of_dtrace {S : Type u} {A : Type v} {P : DaoliKernelExport.Process.{u, v} S A}
    {s t : S} {as : DaoliKernelExport.List.{v} A}
    (h : DaoliKernelExport.Trace.{u, v} S A P s as t) :
    Generative.Trace (procToLean P) s (listToLean as) t :=
  @DaoliKernelExport.Trace.rec.{u, v} S A P
    (fun s' as' t' _ => Generative.Trace (procToLean P) s' (listToLean as') t')
    (fun s' => Generative.Trace.nil s')
    (fun _ _ _ _ _ hs _ ih => Generative.Trace.cons hs ih)
    s as t h

theorem dtrace_of_trace {S : Type u} {A : Type v} {P : Generative.Process S A}
    {s t : S} {as : _root_.List A} (h : Generative.Trace P s as t) :
    DaoliKernelExport.Trace.{u, v} S A (leanToProc P) s (leanToList as) t := by
  induction h with
  | nil s' => exact DaoliKernelExport.Trace.nil s'
  | @cons s' m' t' a' as' hStep _ ih =>
    exact DaoliKernelExport.Trace.cons s' m' t' a' (leanToList as') hStep ih

theorem dtrace_of_trace_to {S : Type u} {A : Type v} {P : DaoliKernelExport.Process.{u, v} S A}
    {s t : S} {as : _root_.List A} (h : Generative.Trace (procToLean P) s as t) :
    DaoliKernelExport.Trace.{u, v} S A P s (leanToList as) t := by
  induction h with
  | nil s' => exact DaoliKernelExport.Trace.nil s'
  | @cons s' m' t' a' as' hStep _ ih =>
    exact DaoliKernelExport.Trace.cons s' m' t' a' (leanToList as') hStep ih

theorem procStepRel_iff_to {S : Type u} {A : Type v} (P : DaoliKernelExport.Process.{u, v} S A) (s t : S) :
    DaoliKernelExport.procStepRel.{u, v} S A P s t ↔
    Becoming.Kernel.Modal.procStepRel (procToLean P) s t :=
  dexists_iff_exists _

theorem procStepRel_iff_from {S : Type u} {A : Type v} (P : Generative.Process S A) (s t : S) :
    DaoliKernelExport.procStepRel.{u, v} S A (leanToProc P) s t ↔
    Becoming.Kernel.Modal.procStepRel P s t :=
  dexists_iff_exists _

theorem postFixed_guardBox_iff {S : Type u} {R₁ R₂ : S → S → Prop}
    (hR : ∀ s t, R₁ s t ↔ R₂ s t) (guard K : S → Prop) :
    DaoliKernelExport.PostFixed.{u} S (DaoliKernelExport.guardBoxOp.{u} S R₁ guard) K ↔
    Becoming.Kernel.Modal.PostFixed (Becoming.Kernel.Modal.guardBoxOp R₂ guard) K := by
  constructor
  · intro h x hx
    have ⟨hg, hb⟩ := dand_iff_and.mp (h x hx)
    exact ⟨hg, fun y hy => hb y ((hR x y).mpr hy)⟩
  · intro h x hx
    have ⟨hg, hb⟩ := h x hx
    exact dand_iff_and.mpr ⟨hg, fun y hy => hb y ((hR x y).mp hy)⟩

theorem gfp_guardBox_iff {S : Type u} {R₁ R₂ : S → S → Prop}
    (hR : ∀ s t, R₁ s t ↔ R₂ s t) (guard : S → Prop) (s : S) :
    DaoliKernelExport.Gfp.{u} S (DaoliKernelExport.guardBoxOp.{u} S R₁ guard) s ↔
    Becoming.Kernel.Modal.Gfp (Becoming.Kernel.Modal.guardBoxOp R₂ guard) s := by
  constructor
  · intro h
    rcases (dexists_iff_exists _).mp h with ⟨K, hK⟩
    have ⟨hPost, hKs⟩ := dand_iff_and.mp hK
    exact ⟨K, (postFixed_guardBox_iff hR guard K).mp hPost, hKs⟩
  · intro ⟨K, hPost, hKs⟩
    exact DaoliKernelExport.Exists.mk K
      (dand_iff_and.mpr ⟨(postFixed_guardBox_iff hR guard K).mpr hPost, hKs⟩)

noncomputable def csToLean {V : Type u} {M : DaoliKernelExport.OrderedScale V}
    {S : Type v} {A : Type w} (B : DaoliKernelExport.ContractiveSublevel V M S A) :
    Becoming.Kernel.Enriched.ContractiveSublevel (scaleToLean M) S A :=
  match B with
  | DaoliKernelExport.ContractiveSublevel.mk pr d qr qt rf vb gn ep rd gm rc sc cs =>
    { proc := procToLean pr
      metric := ⟨d, fun x => deq_iff_eq.mp (qr x), qt⟩
      ref := rf
      viable := vb
      gain := gn
      ε := ep
      radius := rd
      gain_mono := fun {r₁ r₂} h => gm r₁ r₂ h
      radius_closed := rc
      step_contract := sc
      cone_sound := cs }

def csToWen {V : Type u} {M : Becoming.Kernel.DissipativeOpen.OrderedScale V}
    {S : Type v} {A : Type w} (B : Becoming.Kernel.Enriched.ContractiveSublevel M S A) :
    DaoliKernelExport.ContractiveSublevel V (scaleToWen M) S A :=
  DaoliKernelExport.ContractiveSublevel.mk
    (leanToProc B.proc) B.metric.d (fun x => deq_iff_eq.mpr (B.metric.refl x)) B.metric.tri
    B.ref B.viable B.gain B.ε B.radius
    (fun _ _ h => B.gain_mono h) B.radius_closed B.step_contract B.cone_sound

theorem csToLean_coneSet_iff {V : Type u} {M : DaoliKernelExport.OrderedScale V}
    {S : Type v} {A : Type w} (B : DaoliKernelExport.ContractiveSublevel V M S A) (s : S) :
    DaoliKernelExport.ContractiveSublevel.coneSet V M S A B s ↔ (csToLean B).coneSet s := by
  cases B; exact Iff.rfl

theorem csToLean_viable_iff {V : Type u} {M : DaoliKernelExport.OrderedScale V}
    {S : Type v} {A : Type w} (B : DaoliKernelExport.ContractiveSublevel V M S A) (s : S) :
    DaoliKernelExport.CS_viable V M S A B s ↔ (csToLean B).viable s := by
  cases B; exact Iff.rfl

theorem csToLean_procStepRel_iff {V : Type u} {M : DaoliKernelExport.OrderedScale V}
    {S : Type v} {A : Type w} (B : DaoliKernelExport.ContractiveSublevel V M S A) (s t : S) :
    DaoliKernelExport.procStepRel S A (DaoliKernelExport.CS_proc V M S A B) s t ↔
    Becoming.Kernel.Modal.procStepRel (csToLean B).proc s t := by
  cases B; exact procStepRel_iff_to _ s t

noncomputable def stToLean {V : Type u} {M : DaoliKernelExport.OrderedScale V}
    {S : Type v} (T : DaoliKernelExport.ScaleTube V M S) :
    Becoming.Kernel.Enriched.ScaleTube (scaleToLean M) S :=
  match T with
  | DaoliKernelExport.ScaleTube.mk d qr qt st rf vb gn ep rd gm rc sc ts =>
    { metric := ⟨d, fun x => deq_iff_eq.mp (qr x), qt⟩
      step := st
      ref := rf
      viable := vb
      gain := gn
      ε := ep
      radius := rd
      gain_mono := fun {r₁ r₂} h => gm r₁ r₂ h
      radius_closed := rc
      step_contract := sc
      tube_sound := ts }

def stToWen {V : Type u} {M : Becoming.Kernel.DissipativeOpen.OrderedScale V}
    {S : Type v} (T : Becoming.Kernel.Enriched.ScaleTube M S) :
    DaoliKernelExport.ScaleTube V (scaleToWen M) S :=
  DaoliKernelExport.ScaleTube.mk
    T.metric.d (fun x => deq_iff_eq.mpr (T.metric.refl x)) T.metric.tri
    T.step T.ref T.viable T.gain T.ε T.radius
    (fun _ _ h => T.gain_mono h) T.radius_closed T.step_contract T.tube_sound

theorem stToLean_tubeSet_iff {V : Type u} {M : DaoliKernelExport.OrderedScale V}
    {S : Type v} (T : DaoliKernelExport.ScaleTube V M S) (s : S) :
    DaoliKernelExport.ScaleTube.tubeSet V M S T s ↔ (stToLean T).tubeSet s := by
  cases T; exact Iff.rfl

theorem stToLean_viable_iff {V : Type u} {M : DaoliKernelExport.OrderedScale V}
    {S : Type v} (T : DaoliKernelExport.ScaleTube V M S) (s : S) :
    DaoliKernelExport.ST_viable V M S T s ↔ (stToLean T).viable s := by
  cases T; exact Iff.rfl

theorem stToLean_step_eq {V : Type u} {M : DaoliKernelExport.OrderedScale V}
    {S : Type v} (T : DaoliKernelExport.ScaleTube V M S) (s : S) :
    DaoliKernelExport.ST_step V M S T s = (stToLean T).step s := by
  cases T; rfl

theorem stDetProcStep_to_iff {V : Type u} {M : DaoliKernelExport.OrderedScale V}
    {S : Type v} (T : DaoliKernelExport.ScaleTube V M S) (s t : S) :
    DaoliKernelExport.procStepRel.{v, 0} S DaoliKernelExport.Unit (DaoliKernelExport.ScaleTube.detProc V M S T) s t ↔
    Becoming.Kernel.Modal.procStepRel (stToLean T).detProc s t := by
  cases T
  constructor
  · intro h
    rcases (dexists_iff_exists _).mp h with ⟨_, hEq⟩
    exact ⟨(), deq_iff_eq.mp hEq⟩
  · intro ⟨_, hEq⟩
    exact DaoliKernelExport.Exists.mk DaoliKernelExport.Unit.star (deq_iff_eq.mpr hEq)

theorem stDetProcStep_from_iff {V : Type u} {M : Becoming.Kernel.DissipativeOpen.OrderedScale V}
    {S : Type v} (T : Becoming.Kernel.Enriched.ScaleTube M S) (s t : S) :
    DaoliKernelExport.procStepRel.{v, 0} S DaoliKernelExport.Unit (DaoliKernelExport.ScaleTube.detProc V (scaleToWen M) S (stToWen T)) s t ↔
    Becoming.Kernel.Modal.procStepRel T.detProc s t := by
  constructor
  · intro h
    rcases (dexists_iff_exists _).mp h with ⟨_, hEq⟩
    exact ⟨(), deq_iff_eq.mp hEq⟩
  · intro ⟨_, hEq⟩
    exact DaoliKernelExport.Exists.mk DaoliKernelExport.Unit.star (deq_iff_eq.mpr hEq)

noncomputable def vsToLean {V : Type u} {M : DaoliKernelExport.OrderedScale V}
    {S : Type v} {A : Type w} {Q : Type z} {B : Type q}
    {P : DaoliKernelExport.Process S A} {R : DaoliKernelExport.Process Q B}
    (sim : DaoliKernelExport.VSimulation V M S A Q B P R) :
    Becoming.Kernel.Enriched.VSimulation (scaleToLean M) (procToLean P) (procToLean R) :=
  match sim with
  | DaoliKernelExport.VSimulation.mk nr gn nm gm ss =>
    { near := nr
      gain := gn
      near_mono := fun {s q' r₁ r₂} h hn => nm s q' r₁ r₂ h hn
      gain_mono := fun {r₁ r₂} h => gm r₁ r₂ h
      step_sim := fun {s a s' q' r} hSt hn => by
        rcases (dexists_iff_exists _).mp (ss s a s' q' r hSt hn) with ⟨b, hb⟩
        rcases (dexists_iff_exists _).mp hb with ⟨q'', hq⟩
        exact ⟨b, q'', dand_iff_and.mp hq⟩ }

def vsToWen {V : Type u} {M : Becoming.Kernel.DissipativeOpen.OrderedScale V}
    {S : Type v} {A : Type w} {Q : Type z} {B : Type q}
    {P : Generative.Process S A} {R : Generative.Process Q B}
    (sim : Becoming.Kernel.Enriched.VSimulation M P R) :
    DaoliKernelExport.VSimulation V (scaleToWen M) S A Q B (leanToProc P) (leanToProc R) :=
  DaoliKernelExport.VSimulation.mk sim.near sim.gain
    (fun _ _ _ _ h hn => sim.near_mono h hn)
    (fun _ _ h => sim.gain_mono h)
    (fun _ _ _ _ _ hSt hn => by
      rcases sim.step_sim hSt hn with ⟨b, q'', hR, hN⟩
      exact DaoliKernelExport.Exists.mk b (DaoliKernelExport.Exists.mk q'' (dand_iff_and.mpr ⟨hR, hN⟩)))

theorem vsToLean_near_iff {V : Type u} {M : DaoliKernelExport.OrderedScale V}
    {S : Type v} {A : Type w} {Q : Type z} {B : Type q}
    {P : DaoliKernelExport.Process S A} {R : DaoliKernelExport.Process Q B}
    (sim : DaoliKernelExport.VSimulation V M S A Q B P R) (s : S) (q' : Q) (r : V) :
    DaoliKernelExport.VS_near V M S A Q B P R sim s q' r ↔ (vsToLean sim).near s q' r := by
  cases sim; exact Iff.rfl

theorem vsToLean_gain_eq {V : Type u} {M : DaoliKernelExport.OrderedScale V}
    {S : Type v} {A : Type w} {Q : Type z} {B : Type q}
    {P : DaoliKernelExport.Process S A} {R : DaoliKernelExport.Process Q B}
    (sim : DaoliKernelExport.VSimulation V M S A Q B P R) :
    DaoliKernelExport.VS_gain V M S A Q B P R sim = (vsToLean sim).gain := by
  cases sim; rfl

-- ============================================================================
-- 3. All 31 Enriched Equivalence Theorems (31/31 = 100%)
-- ============================================================================

-- 1. iterMap_succ_apply
def iterMap_succ_apply_wen_stmt : Prop :=
  ∀ {S : Type u} (g : S → S) (n : DNat) (x : S),
    DEq S (DaoliKernelExport.iterMap S g (DNat.succ n) x)
      (g (DaoliKernelExport.iterMap S g n x))

def iterMap_succ_apply_becoming_stmt : Prop :=
  ∀ {S : Type u} (g : S → S) (n : Nat) (x : S),
    Becoming.Kernel.Enriched.iterMap g (n + 1) x = g (Becoming.Kernel.Enriched.iterMap g n x)

theorem iterMap_succ_apply_wen_witness : iterMap_succ_apply_wen_stmt.{u} :=
  fun g n x => DaoliKernelExport.iterMap_succ_apply _ g n x

theorem iterMap_succ_apply_becoming_witness : iterMap_succ_apply_becoming_stmt.{u} :=
  fun g n x => Becoming.Kernel.Enriched.iterMap_succ_apply g n x

theorem iterMap_succ_apply_equiv :
    iterMap_succ_apply_wen_stmt.{u} ↔ iterMap_succ_apply_becoming_stmt.{u} := by
  constructor
  · intro h S g n x
    have hD := deq_iff_eq.mp (h g (dnOfNat n) x)
    change DaoliKernelExport.iterMap S g (dnOfNat (n + 1)) x =
      g (DaoliKernelExport.iterMap S g (dnOfNat n) x) at hD
    rw [iterMap_dn_eq, iterMap_dn_eq] at hD
    exact hD
  · intro h S g n x
    refine deq_iff_eq.mpr ?_
    rw [iterMap_nat_eq, iterMap_nat_eq]
    exact h g (natOfDn n) x

-- 2. iterMap_mono
def iterMap_mono_wen_stmt : Prop :=
  ∀ {V : Type u} (M : DaoliKernelExport.OrderedScale V) (g : V → V),
    (∀ a b : V, OS_le V M a b → OS_le V M (g a) (g b)) →
    ∀ (n : DNat) (x y : V),
      OS_le V M x y → OS_le V M (DaoliKernelExport.iterMap V g n x) (DaoliKernelExport.iterMap V g n y)

def iterMap_mono_becoming_stmt : Prop :=
  ∀ {V : Type u} (M : Becoming.Kernel.DissipativeOpen.OrderedScale V) {g : V → V},
    (∀ {a b : V}, M.le a b → M.le (g a) (g b)) →
    ∀ (n : Nat) {x y : V}, M.le x y →
      M.le (Becoming.Kernel.Enriched.iterMap g n x) (Becoming.Kernel.Enriched.iterMap g n y)

theorem iterMap_mono_wen_witness : iterMap_mono_wen_stmt.{u} :=
  fun M g hMono n x y h => DaoliKernelExport.iterMap_mono _ M g hMono n x y h

theorem iterMap_mono_becoming_witness : iterMap_mono_becoming_stmt.{u} :=
  fun {_} M {_} hMono n {_ _} h => Becoming.Kernel.Enriched.iterMap_mono M hMono n h

theorem iterMap_mono_equiv : iterMap_mono_wen_stmt.{u} ↔ iterMap_mono_becoming_stmt.{u} := by
  constructor
  · intro h V M g hMono n x y hxy
    have hR := h (scaleToWen M) g (fun a b => hMono) (dnOfNat n) x y hxy
    rw [iterMap_dn_eq, iterMap_dn_eq] at hR
    exact hR
  · intro h V M g hMono n x y hxy
    have hR := h (scaleToLean M) (fun {a b} => hMono a b) (natOfDn n) hxy
    rw [← iterMap_nat_eq, ← iterMap_nat_eq] at hR
    exact hR

-- 3. iterMap_le_of_absorb
def iterMap_le_of_absorb_wen_stmt : Prop :=
  ∀ {V : Type u} (M : DaoliKernelExport.OrderedScale V) (g : V → V) (Δ : V),
    (∀ a : V, OS_le V M a Δ → OS_le V M (g a) Δ) →
    ∀ (n : DNat) (r : V), OS_le V M r Δ → OS_le V M (DaoliKernelExport.iterMap V g n r) Δ

def iterMap_le_of_absorb_becoming_stmt : Prop :=
  ∀ {V : Type u} (M : Becoming.Kernel.DissipativeOpen.OrderedScale V) {g : V → V} {Δ : V},
    (∀ {a : V}, M.le a Δ → M.le (g a) Δ) →
    ∀ (n : Nat) {r : V}, M.le r Δ → M.le (Becoming.Kernel.Enriched.iterMap g n r) Δ

theorem iterMap_le_of_absorb_wen_witness : iterMap_le_of_absorb_wen_stmt.{u} :=
  fun M g Δ hAbs n r h => DaoliKernelExport.iterMap_le_of_absorb _ M g Δ hAbs n r h

theorem iterMap_le_of_absorb_becoming_witness : iterMap_le_of_absorb_becoming_stmt.{u} :=
  fun {_} M {_ _} hAbs n {_} h => Becoming.Kernel.Enriched.iterMap_le_of_absorb M hAbs n h

theorem iterMap_le_of_absorb_equiv :
    iterMap_le_of_absorb_wen_stmt.{u} ↔ iterMap_le_of_absorb_becoming_stmt.{u} := by
  constructor
  · intro h V M g Δ hAbs n r hr
    have hR := h (scaleToWen M) g Δ (fun a => hAbs) (dnOfNat n) r hr
    rw [iterMap_dn_eq] at hR
    exact hR
  · intro h V M g Δ hAbs n r hr
    have hR := h (scaleToLean M) (fun {a} => hAbs a) (natOfDn n) hr
    rw [← iterMap_nat_eq] at hR
    exact hR

-- 4. dpi_scale_id
def dpi_scale_id_wen_stmt : Prop :=
  ∀ {V : Type u} (M : DaoliKernelExport.OrderedScale V) {S : Type v}
    (dS : DaoliKernelExport.QuasiDist V M S),
    DaoliKernelExport.IsScaleDPI V M S S dS dS (fun x => x)

def dpi_scale_id_becoming_stmt : Prop :=
  ∀ {V : Type u} {M : Becoming.Kernel.DissipativeOpen.OrderedScale V} {S : Type v}
    (dS : Becoming.Kernel.Enriched.QuasiDist M S),
    Becoming.Kernel.Enriched.IsScaleDPI dS dS id

theorem dpi_scale_id_wen_witness : dpi_scale_id_wen_stmt.{u, v} :=
  fun {_} M {_} dS => DaoliKernelExport.dpi_scale_id _ M _ dS

theorem dpi_scale_id_becoming_witness : dpi_scale_id_becoming_stmt.{u, v} :=
  fun {_ _ _} dS => Becoming.Kernel.Enriched.dpi_scale_id dS

theorem dpi_scale_id_equiv : dpi_scale_id_wen_stmt.{u, v} ↔ dpi_scale_id_becoming_stmt.{u, v} := by
  constructor
  · intro h V M S dS x y
    exact h (scaleToWen M) (qdToWen dS) x y
  · intro h V M S dS x y
    exact h (qdToLean dS) x y

-- 5. dpi_scale_comp
def dpi_scale_comp_wen_stmt : Prop :=
  ∀ {V : Type u} (M : DaoliKernelExport.OrderedScale V) {S : Type v} {T : Type w} {W : Type z}
    (dS : DaoliKernelExport.QuasiDist V M S)
    (dT : DaoliKernelExport.QuasiDist V M T)
    (dW : DaoliKernelExport.QuasiDist V M W)
    (g : T → W) (f : S → T),
    DaoliKernelExport.IsScaleDPI V M T W dT dW g →
    DaoliKernelExport.IsScaleDPI V M S T dS dT f →
    DaoliKernelExport.IsScaleDPI V M S W dS dW (fun x => g (f x))

def dpi_scale_comp_becoming_stmt : Prop :=
  ∀ {V : Type u} {M : Becoming.Kernel.DissipativeOpen.OrderedScale V}
    {S : Type v} {T : Type w} {W : Type z}
    {dS : Becoming.Kernel.Enriched.QuasiDist M S}
    {dT : Becoming.Kernel.Enriched.QuasiDist M T}
    {dW : Becoming.Kernel.Enriched.QuasiDist M W}
    {g : T → W} {f : S → T},
    Becoming.Kernel.Enriched.IsScaleDPI dT dW g →
    Becoming.Kernel.Enriched.IsScaleDPI dS dT f →
    Becoming.Kernel.Enriched.IsScaleDPI dS dW (fun x => g (f x))

theorem dpi_scale_comp_wen_witness : dpi_scale_comp_wen_stmt.{u, v, w, z} :=
  fun {_} M {_ _ _} dS dT dW g f hg hf =>
    DaoliKernelExport.dpi_scale_comp _ M _ _ _ dS dT dW g f hg hf

theorem dpi_scale_comp_becoming_witness : dpi_scale_comp_becoming_stmt.{u, v, w, z} :=
  fun {_ _ _ _ _ _ _ _ _ _} hg hf => Becoming.Kernel.Enriched.dpi_scale_comp hg hf

theorem dpi_scale_comp_equiv : dpi_scale_comp_wen_stmt.{u, v, w, z} ↔ dpi_scale_comp_becoming_stmt.{u, v, w, z} := by
  constructor
  · intro h V M S T W dS dT dW g f hg hf x y
    exact h (scaleToWen M) (qdToWen dS) (qdToWen dT) (qdToWen dW) g f hg hf x y
  · intro h V M S T W dS dT dW g f hg hf x y
    exact @h V (scaleToLean M) S T W (qdToLean dS) (qdToLean dT) (qdToLean dW) g f hg hf x y

-- 6. dpi_scale_iter
def dpi_scale_iter_wen_stmt : Prop :=
  ∀ {V : Type u} (M : DaoliKernelExport.OrderedScale V) {S : Type v}
    (dS : DaoliKernelExport.QuasiDist V M S) (f : S → S),
    DaoliKernelExport.IsScaleDPI V M S S dS dS f →
    ∀ (n : DNat) (x y : S),
      OS_le V M (QD_d V M S dS (DaoliKernelExport.iterMap S f n x) (DaoliKernelExport.iterMap S f n y))
        (QD_d V M S dS x y)

def dpi_scale_iter_becoming_stmt : Prop :=
  ∀ {V : Type u} {M : Becoming.Kernel.DissipativeOpen.OrderedScale V} {S : Type v}
    {dS : Becoming.Kernel.Enriched.QuasiDist M S} {f : S → S},
    Becoming.Kernel.Enriched.IsScaleDPI dS dS f →
    ∀ (n : Nat) (x y : S),
      M.le (dS.d (Becoming.Kernel.Enriched.iterMap f n x) (Becoming.Kernel.Enriched.iterMap f n y))
        (dS.d x y)

theorem dpi_scale_iter_wen_witness : dpi_scale_iter_wen_stmt.{u, v} :=
  fun {_} M {_} dS f hf n x y => DaoliKernelExport.dpi_scale_iter _ M _ dS f hf n x y

theorem dpi_scale_iter_becoming_witness : dpi_scale_iter_becoming_stmt.{u, v} :=
  fun {_ _ _ _ _} hf n x y => Becoming.Kernel.Enriched.dpi_scale_iter hf n x y

theorem dpi_scale_iter_equiv : dpi_scale_iter_wen_stmt.{u, v} ↔ dpi_scale_iter_becoming_stmt.{u, v} := by
  constructor
  · intro h V M S dS f hf n x y
    have hR := h (scaleToWen M) (qdToWen dS) f hf (dnOfNat n) x y
    change M.le (dS.d (DaoliKernelExport.iterMap S f (dnOfNat n) x)
        (DaoliKernelExport.iterMap S f (dnOfNat n) y)) (dS.d x y) at hR
    rw [iterMap_dn_eq, iterMap_dn_eq] at hR
    exact hR
  · intro h V M S dS f hf n x y
    have hR := @h V (scaleToLean M) S (qdToLean dS) f hf (natOfDn n) x y
    change OS_le V M (QD_d V M S dS (Becoming.Kernel.Enriched.iterMap f (natOfDn n) x)
        (Becoming.Kernel.Enriched.iterMap f (natOfDn n) y)) (QD_d V M S dS x y) at hR
    rw [← iterMap_nat_eq, ← iterMap_nat_eq] at hR
    exact hR

-- 7. total_refutes_crossed_relations
def total_refutes_crossed_relations_wen_stmt : Prop :=
  ∀ {C : Type u} {S : Type v} (live : C → S → Prop) (le : S → S → Prop),
    (∀ x y : S, DOr (le x y) (le y x)) →
    ∀ (c d : C) (a b : S),
      live c a → (live c b → DFalse) → live d b → (live d a → DFalse) →
      (∀ x y : S, le x y → ∀ ctx : C, live ctx x → live ctx y) → DFalse

def total_refutes_crossed_relations_becoming_stmt : Prop :=
  ∀ {C : Type u} {S : Type v} (live : C → S → Prop) (le : S → S → Prop),
    (∀ x y, le x y ∨ le y x) →
    ∀ {c d : C} {a b : S},
      live c a → ¬ live c b → live d b → ¬ live d a →
      ¬ (∀ x y, le x y → ∀ ctx, live ctx x → live ctx y)

theorem total_refutes_crossed_relations_wen_witness :
    total_refutes_crossed_relations_wen_stmt.{u, v} :=
  fun live le hTot c d a b h1 h2 h3 h4 hS =>
    DaoliKernelExport.total_refutes_crossed_relations _ _ live le hTot c d a b h1 h2 h3 h4 hS

theorem total_refutes_crossed_relations_becoming_witness :
    total_refutes_crossed_relations_becoming_stmt.{u, v} :=
  fun {_ _} live le hTot {_ _ _ _} h1 h2 h3 h4 =>
    Becoming.Kernel.Enriched.total_refutes_crossed_relations live le hTot h1 h2 h3 h4

theorem total_refutes_crossed_relations_equiv :
    total_refutes_crossed_relations_wen_stmt.{u, v} ↔ total_refutes_crossed_relations_becoming_stmt.{u, v} := by
  constructor
  · intro h C S live le hTot c d a b h1 h2 h3 h4 hS
    exact dfalse_iff_false.mp (h live le (fun x y => dor_iff_or.mpr (hTot x y)) c d a b h1
      (fun hc => dfalse_iff_false.mpr (h2 hc)) h3 (fun hd => dfalse_iff_false.mpr (h4 hd)) hS)
  · intro h C S live le hTot c d a b h1 h2 h3 h4 hS
    exact dfalse_iff_false.mpr (h live le (fun x y => dor_iff_or.mp (hTot x y)) h1
      (fun hc => dfalse_iff_false.mp (h2 hc)) h3 (fun hd => dfalse_iff_false.mp (h4 hd)) hS)

-- 8. total_safe_iff_nested
def total_safe_iff_nested_wen_stmt : Prop :=
  ∀ {C : Type u} {S : Type v} (live : C → S → Prop),
    DAnd (DaoliKernelExport.Exists (DaoliKernelExport.TotalPreorder S)
            (fun P => DaoliKernelExport.SafeOrder C S live (TP_le S P)) →
          DaoliKernelExport.NestedProfiles C S live)
         (DaoliKernelExport.NestedProfiles C S live →
          DaoliKernelExport.Exists (DaoliKernelExport.TotalPreorder S)
            (fun P => DaoliKernelExport.SafeOrder C S live (TP_le S P)))

def total_safe_iff_nested_becoming_stmt : Prop :=
  ∀ {C : Type u} {S : Type v} (live : C → S → Prop),
    (∃ P : Becoming.Kernel.Enriched.TotalPreorder S,
      Becoming.Kernel.Enriched.SafeOrder live P.le) ↔
      Becoming.Kernel.Enriched.NestedProfiles live

theorem total_safe_iff_nested_wen_witness : total_safe_iff_nested_wen_stmt.{u, v} :=
  fun live => DaoliKernelExport.total_safe_iff_nested _ _ live

theorem total_safe_iff_nested_becoming_witness : total_safe_iff_nested_becoming_stmt.{u, v} :=
  fun {_ _} live => Becoming.Kernel.Enriched.total_safe_iff_nested live

theorem total_safe_iff_nested_equiv :
    total_safe_iff_nested_wen_stmt.{u, v} ↔ total_safe_iff_nested_becoming_stmt.{u, v} := by
  constructor
  · intro h C S live
    have hD := dand_iff_and.mp (h live)
    constructor
    · intro ⟨P, hSafe⟩
      exact (nestedProfiles_iff live).mp (hD.1 (DaoliKernelExport.Exists.mk (tpToWen P) hSafe))
    · intro hNest
      cases hD.2 ((nestedProfiles_iff live).mpr hNest) with
      | mk P hSafe => exact ⟨tpToLean P, hSafe⟩
  · intro h C S live
    have hB := h live
    refine dand_iff_and.mpr ⟨?_, ?_⟩
    · intro hEx
      cases hEx with
      | mk P hSafe =>
        exact (nestedProfiles_iff live).mpr (hB.1 ⟨tpToLean P, hSafe⟩)
    · intro hNest
      cases hB.2 ((nestedProfiles_iff live).mp hNest) with
      | intro P hSafe => exact DaoliKernelExport.Exists.mk (tpToWen P) hSafe

-- 9. monotone_scalar_collapse
def monotone_scalar_collapse_wen_stmt : Prop :=
  ∀ {α : Type u} {V : Type v} (P : DaoliKernelExport.TotalPreorder V) (Viab : α → α → Prop)
    (a b : α), Viab a b → (Viab a a → DFalse) → (Viab b b → DFalse) →
    ∀ (J : α → V) (Cert : V → V → Prop),
      DaoliKernelExport.UpwardClosed V P Cert →
      DAnd (∀ x y : α, Viab x y → Cert (J x) (J y))
           (∀ x y : α, Cert (J x) (J y) → Viab x y) → DFalse

def monotone_scalar_collapse_becoming_stmt : Prop :=
  ∀ {α : Type u} {V : Type v} (P : Becoming.Kernel.Enriched.TotalPreorder V) (Viab : α → α → Prop)
    {a b : α}, Viab a b → ¬ Viab a a → ¬ Viab b b →
    ∀ (J : α → V) (Cert : V → V → Prop), Becoming.Kernel.Enriched.UpwardClosed P Cert →
      ¬ ((∀ x y, Viab x y → Cert (J x) (J y)) ∧ (∀ x y, Cert (J x) (J y) → Viab x y))

theorem monotone_scalar_collapse_wen_witness : monotone_scalar_collapse_wen_stmt.{u, v} :=
  fun P Viab a b h1 h2 h3 J Cert hUp hIff =>
    DaoliKernelExport.monotone_scalar_collapse _ _ P Viab a b h1 h2 h3 J Cert hUp hIff

theorem monotone_scalar_collapse_becoming_witness : monotone_scalar_collapse_becoming_stmt.{u, v} :=
  fun {_ _} P Viab {_ _} h1 h2 h3 J Cert hUp =>
    Becoming.Kernel.Enriched.monotone_scalar_collapse P Viab h1 h2 h3 J Cert hUp

theorem monotone_scalar_collapse_equiv :
    monotone_scalar_collapse_wen_stmt.{u, v} ↔ monotone_scalar_collapse_becoming_stmt.{u, v} := by
  constructor
  · intro h α V P Viab a b h1 h2 h3 J Cert hUp hAnd
    exact dfalse_iff_false.mp (h (tpToWen P) Viab a b h1
      (fun ha => dfalse_iff_false.mpr (h2 ha)) (fun hb => dfalse_iff_false.mpr (h3 hb))
      J Cert hUp (dand_iff_and.mpr hAnd))
  · intro h α V P Viab a b h1 h2 h3 J Cert hUp hAnd
    exact dfalse_iff_false.mpr (h (tpToLean P) Viab h1
      (fun ha => dfalse_iff_false.mp (h2 ha)) (fun hb => dfalse_iff_false.mp (h3 hb))
      J Cert hUp (dand_iff_and.mp hAnd))

-- 10. monotone_aggregator_clone_dominates
def monotone_aggregator_clone_dominates_wen_stmt : Prop :=
  ∀ {α : Type u} {V : Type v} {W : Type w} (P : DaoliKernelExport.TotalPreorder V) (Q : DaoliKernelExport.Preorder W)
    (G : V → V → W),
    (∀ x1 x2 y1 y2 : V, TP_le V P x1 x2 → TP_le V P y1 y2 → PO_le W Q (G x1 y1) (G x2 y2)) →
    ∀ (J : α → V) (a b : α),
      DOr (PO_le W Q (G (J a) (J b)) (G (J a) (J a)))
          (PO_le W Q (G (J a) (J b)) (G (J b) (J b)))

def monotone_aggregator_clone_dominates_becoming_stmt : Prop :=
  ∀ {α : Type u} {V : Type v} {W : Type w} (P : Becoming.Kernel.Enriched.TotalPreorder V)
    (Q : Becoming.Kernel.Enriched.Preorder W) (G : V → V → W),
    (∀ x1 x2 y1 y2, P.le x1 x2 → P.le y1 y2 → Q.le (G x1 y1) (G x2 y2)) →
    ∀ (J : α → V) (a b : α),
      Q.le (G (J a) (J b)) (G (J a) (J a)) ∨ Q.le (G (J a) (J b)) (G (J b) (J b))

theorem monotone_aggregator_clone_dominates_wen_witness :
    monotone_aggregator_clone_dominates_wen_stmt.{u, v, w} :=
  fun P Q G hMono J a b =>
    DaoliKernelExport.monotone_aggregator_clone_dominates _ _ _ P Q G hMono J a b

theorem monotone_aggregator_clone_dominates_becoming_witness :
    monotone_aggregator_clone_dominates_becoming_stmt.{u, v, w} :=
  fun {_ _ _} P Q G hMono J a b =>
    Becoming.Kernel.Enriched.monotone_aggregator_clone_dominates P Q G hMono J a b

theorem monotone_aggregator_clone_dominates_equiv :
    monotone_aggregator_clone_dominates_wen_stmt.{u, v, w} ↔
      monotone_aggregator_clone_dominates_becoming_stmt.{u, v, w} := by
  constructor
  · intro h α V W P Q G hMono J a b
    exact dor_iff_or.mp (h (tpToWen P) (poToWen Q) G hMono J a b)
  · intro h α V W P Q G hMono J a b
    exact dor_iff_or.mpr (h (tpToLean P) (poToLean Q) G hMono J a b)

-- 11. witnessed_rank_steady_or_grown
def witnessed_rank_steady_or_grown_wen_stmt : Prop :=
  ∀ (G : DNat → DNat → Prop) (Steady : DNat → Prop) (N : DNat),
    (∀ j m : DNat, G j m → Le m N) →
    (∀ j m : DNat, G j m → DOr (Steady j) (G (DNat.succ j) (DNat.succ m))) →
    ∀ c : DNat, G DNat.zero c →
    ∀ j : DNat,
      DOr (DaoliKernelExport.Exists DNat (fun k => DAnd (Le (dadd k c) N) (Steady k)))
          (G j (dadd c j))

def witnessed_rank_steady_or_grown_becoming_stmt : Prop :=
  ∀ {G : Nat → Nat → Prop} {Steady : Nat → Prop} {N : Nat},
    (∀ j m, G j m → m ≤ N) →
    (∀ j m, G j m → Steady j ∨ G (j + 1) (m + 1)) →
    ∀ {c : Nat}, G 0 c → ∀ j : Nat, (∃ k, k + c ≤ N ∧ Steady k) ∨ G j (c + j)

theorem witnessed_rank_steady_or_grown_wen_witness :
    witnessed_rank_steady_or_grown_wen_stmt :=
  fun G Steady N hB hS c h0 j =>
    DaoliKernelExport.witnessed_rank_steady_or_grown G Steady N hB hS c h0 j

theorem witnessed_rank_steady_or_grown_becoming_witness :
    witnessed_rank_steady_or_grown_becoming_stmt :=
  fun {_ _ _} hB hS {_} h0 j =>
    Becoming.Kernel.Enriched.witnessed_rank_steady_or_grown hB hS h0 j

theorem witnessed_rank_steady_or_grown_equiv :
    witnessed_rank_steady_or_grown_wen_stmt ↔ witnessed_rank_steady_or_grown_becoming_stmt := by
  constructor
  · intro h G Steady N hB hS c h0 j
    have hR := h (fun dj dm => G (natOfDn dj) (natOfDn dm)) (fun dk => Steady (natOfDn dk))
      (dnOfNat N) (fun dj dm hG => dnatLe_of_natOfDn_le (by
        rw [nat_roundtrip]
        exact hB (natOfDn dj) (natOfDn dm) hG))
      (fun dj dm hG => dor_iff_or.mpr (hS (natOfDn dj) (natOfDn dm) hG))
      (dnOfNat c) (by change G 0 (natOfDn (dnOfNat c)); rw [nat_roundtrip]; exact h0)
      (dnOfNat j)
    cases hR with
    | inl hEx =>
      cases hEx with
      | mk k hk =>
        cases hk with
        | conj hkLe hkSt =>
          refine Or.inl ⟨natOfDn k, ?_, hkSt⟩
          have hkLe' := natLe_of_dnatLe hkLe
          rw [dadd_eq_add, nat_roundtrip, nat_roundtrip] at hkLe'
          exact hkLe'
    | inr hG =>
      rw [dadd_eq_add, nat_roundtrip, nat_roundtrip] at hG
      exact Or.inr hG
  · intro h G Steady N hB hS c h0 j
    have hR := @h (fun i m => G (dnOfNat i) (dnOfNat m)) (fun k => Steady (dnOfNat k))
      (natOfDn N) (fun i m hG => by
        have hLe := natLe_of_dnatLe (hB (dnOfNat i) (dnOfNat m) hG)
        rw [nat_roundtrip] at hLe
        exact hLe)
      (fun i m hG => dor_iff_or.mp (hS (dnOfNat i) (dnOfNat m) hG))
      (natOfDn c) (by change G DNat.zero (dnOfNat (natOfDn c)); rw [dnat_roundtrip]; exact h0)
      (natOfDn j)
    cases hR with
    | inl hEx =>
      cases hEx with
      | intro k hk =>
        refine DOr.inl (DaoliKernelExport.Exists.mk (dnOfNat k) (DAnd.conj ?_ hk.2))
        exact dnatLe_of_natOfDn_le (by
          rw [dadd_eq_add, nat_roundtrip]
          exact hk.1)
    | inr hG =>
      rw [dn_add_eq, dnat_roundtrip, dnat_roundtrip] at hG
      exact DOr.inr hG

-- 12. witnessed_rank_stabilizes
def witnessed_rank_stabilizes_wen_stmt : Prop :=
  ∀ (G : DNat → DNat → Prop) (Steady : DNat → Prop) (N : DNat),
    (∀ j m : DNat, G j m → Le m N) →
    (∀ j m : DNat, G j m → DOr (Steady j) (G (DNat.succ j) (DNat.succ m))) →
    ∀ c : DNat, G DNat.zero c →
    DaoliKernelExport.Exists DNat (fun k => DAnd (Le (dadd k c) N) (Steady k))

def witnessed_rank_stabilizes_becoming_stmt : Prop :=
  ∀ {G : Nat → Nat → Prop} {Steady : Nat → Prop} {N : Nat},
    (∀ j m, G j m → m ≤ N) →
    (∀ j m, G j m → Steady j ∨ G (j + 1) (m + 1)) →
    ∀ {c : Nat}, G 0 c → ∃ k, k + c ≤ N ∧ Steady k

theorem witnessed_rank_stabilizes_wen_witness : witnessed_rank_stabilizes_wen_stmt :=
  fun G Steady N hB hS c h0 =>
    DaoliKernelExport.witnessed_rank_stabilizes G Steady N hB hS c h0

theorem witnessed_rank_stabilizes_becoming_witness : witnessed_rank_stabilizes_becoming_stmt :=
  fun {_ _ _} hB hS {_} h0 => Becoming.Kernel.Enriched.witnessed_rank_stabilizes hB hS h0

theorem witnessed_rank_stabilizes_equiv :
    witnessed_rank_stabilizes_wen_stmt ↔ witnessed_rank_stabilizes_becoming_stmt := by
  constructor
  · intro h G Steady N hB hS c h0
    have hR := h (fun dj dm => G (natOfDn dj) (natOfDn dm)) (fun dk => Steady (natOfDn dk))
      (dnOfNat N) (fun dj dm hG => dnatLe_of_natOfDn_le (by
        rw [nat_roundtrip]
        exact hB (natOfDn dj) (natOfDn dm) hG))
      (fun dj dm hG => dor_iff_or.mpr (hS (natOfDn dj) (natOfDn dm) hG))
      (dnOfNat c) (by change G 0 (natOfDn (dnOfNat c)); rw [nat_roundtrip]; exact h0)
    cases hR with
    | mk k hk =>
      cases hk with
      | conj hkLe hkSt =>
        refine ⟨natOfDn k, ?_, hkSt⟩
        have hkLe' := natLe_of_dnatLe hkLe
        rw [dadd_eq_add, nat_roundtrip, nat_roundtrip] at hkLe'
        exact hkLe'
  · intro h G Steady N hB hS c h0
    have hR := @h (fun i m => G (dnOfNat i) (dnOfNat m)) (fun k => Steady (dnOfNat k))
      (natOfDn N) (fun i m hG => by
        have hLe := natLe_of_dnatLe (hB (dnOfNat i) (dnOfNat m) hG)
        rw [nat_roundtrip] at hLe
        exact hLe)
      (fun i m hG => dor_iff_or.mp (hS (dnOfNat i) (dnOfNat m) hG))
      (natOfDn c) (by change G DNat.zero (dnOfNat (natOfDn c)); rw [dnat_roundtrip]; exact h0)
    cases hR with
    | intro k hk =>
      refine DaoliKernelExport.Exists.mk (dnOfNat k) (DAnd.conj ?_ hk.2)
      exact dnatLe_of_natOfDn_le (by
        rw [dadd_eq_add, nat_roundtrip]
        exact hk.1)

-- 13. monotone_chain_stabilizes_within
def monotone_chain_stabilizes_within_wen_stmt : Prop :=
  ∀ (f : DNat → DNat) (N : DNat),
    (∀ k : DNat, Le (f k) (f (DNat.succ k))) →
    (∀ k : DNat, Le (f k) N) →
    ∀ (s j : DNat), Le (DaoliKernelExport.sub N (f j)) s →
    DaoliKernelExport.Exists DNat (fun k => DAnd (Le k (dadd j s)) (DEq DNat (f k) (f (DNat.succ k))))

def monotone_chain_stabilizes_within_becoming_stmt : Prop :=
  ∀ (f : Nat → Nat) (N : Nat),
    (∀ k, f k ≤ f (k + 1)) → (∀ k, f k ≤ N) →
    ∀ (s j : Nat), N - f j ≤ s → ∃ k, k ≤ j + s ∧ f k = f (k + 1)

theorem monotone_chain_stabilizes_within_wen_witness :
    monotone_chain_stabilizes_within_wen_stmt :=
  fun f N hM hB s j hS =>
    DaoliKernelExport.monotone_chain_stabilizes_within f N hM hB s j hS

theorem monotone_chain_stabilizes_within_becoming_witness :
    monotone_chain_stabilizes_within_becoming_stmt :=
  fun f N hM hB s j hS =>
    Becoming.Kernel.Enriched.monotone_chain_stabilizes_within f N hM hB s j hS

theorem monotone_chain_stabilizes_within_equiv :
    monotone_chain_stabilizes_within_wen_stmt ↔ monotone_chain_stabilizes_within_becoming_stmt := by
  constructor
  · intro h f N hM hB s j hS
    have hS' : Le (DaoliKernelExport.sub (dnOfNat N) (dnOfNat (f (natOfDn (dnOfNat j))))) (dnOfNat s) := by
      rw [← dn_sub_eq, nat_roundtrip]
      exact dnatLe_of_natLe hS
    have hR := h (fun dk => dnOfNat (f (natOfDn dk))) (dnOfNat N)
      (fun dk => dnatLe_of_natLe (hM (natOfDn dk)))
      (fun dk => dnatLe_of_natLe (hB (natOfDn dk)))
      (dnOfNat s) (dnOfNat j) hS'
    cases hR with
    | mk k hk =>
      cases hk with
      | conj hkLe hkEq =>
        refine ⟨natOfDn k, ?_, ?_⟩
        · have hkLe' := natLe_of_dnatLe hkLe
          rw [dadd_eq_add, nat_roundtrip, nat_roundtrip] at hkLe'
          exact hkLe'
        · have hkEq' := congrArg natOfDn (deq_iff_eq.mp hkEq)
          rw [nat_roundtrip, nat_roundtrip] at hkEq'
          exact hkEq'
  · intro h f N hM hB s j hS
    have hS' : natOfDn N - natOfDn (f (dnOfNat (natOfDn j))) ≤ natOfDn s := by
      rw [dnat_roundtrip, ← sub_eq_sub]
      exact natLe_of_dnatLe hS
    have hR := h (fun k => natOfDn (f (dnOfNat k))) (natOfDn N)
      (fun k => natLe_of_dnatLe (hM (dnOfNat k)))
      (fun k => natLe_of_dnatLe (hB (dnOfNat k)))
      (natOfDn s) (natOfDn j) hS'
    cases hR with
    | intro k hk =>
      refine DaoliKernelExport.Exists.mk (dnOfNat k) (DAnd.conj ?_ ?_)
      · exact dnatLe_of_natOfDn_le (by
          rw [nat_roundtrip, dadd_eq_add]
          exact hk.1)
      · refine deq_iff_eq.mpr ?_
        have hkEq := congrArg dnOfNat hk.2
        change dnOfNat (natOfDn (f (dnOfNat k))) = dnOfNat (natOfDn (f (DNat.succ (dnOfNat k)))) at hkEq
        rw [dnat_roundtrip, dnat_roundtrip] at hkEq
        exact hkEq

-- 14. BoundedRankChain.stabilizes_within_slack
def brc_stabilizes_within_slack_wen_stmt : Prop :=
  ∀ (N : DNat) (C : DaoliKernelExport.BoundedRankChain N),
    DaoliKernelExport.Exists DNat (fun k =>
      DAnd (Le k (DaoliKernelExport.sub N (BRC_rank N C DNat.zero)))
           (DEq DNat (BRC_rank N C k) (BRC_rank N C (DNat.succ k))))

def brc_stabilizes_within_slack_becoming_stmt : Prop :=
  ∀ {N : Nat} (C : Becoming.Kernel.Enriched.BoundedRankChain N),
    ∃ k, k ≤ N - C.rank 0 ∧ C.rank k = C.rank (k + 1)

theorem brc_stabilizes_within_slack_wen_witness : brc_stabilizes_within_slack_wen_stmt :=
  fun N C => DaoliKernelExport.BoundedRankChain.stabilizes_within_slack N C

theorem brc_stabilizes_within_slack_becoming_witness : brc_stabilizes_within_slack_becoming_stmt :=
  fun {_} C => Becoming.Kernel.Enriched.BoundedRankChain.stabilizes_within_slack C

theorem brc_stabilizes_within_slack_equiv :
    brc_stabilizes_within_slack_wen_stmt ↔ brc_stabilizes_within_slack_becoming_stmt := by
  constructor
  · intro h N C
    cases h (dnOfNat N) (brcToWen C) with
    | mk k hk =>
      cases hk with
      | conj hkLe hkEq =>
        refine ⟨natOfDn k, ?_, ?_⟩
        · have hkLe' := natLe_of_dnatLe hkLe
          change natOfDn k ≤ natOfDn (DaoliKernelExport.sub (dnOfNat N) (dnOfNat (C.rank 0))) at hkLe'
          rw [sub_eq_sub, nat_roundtrip, nat_roundtrip] at hkLe'
          exact hkLe'
        · have hkEq' := congrArg natOfDn (deq_iff_eq.mp hkEq)
          change natOfDn (dnOfNat (C.rank (natOfDn k))) =
            natOfDn (dnOfNat (C.rank (natOfDn k + 1))) at hkEq'
          rw [nat_roundtrip, nat_roundtrip] at hkEq'
          exact hkEq'
  · intro h N C
    cases h (brcToLean C) with
    | intro k hk =>
      refine DaoliKernelExport.Exists.mk (dnOfNat k) (DAnd.conj ?_ ?_)
      · refine dnatLe_of_natOfDn_le ?_
        rw [nat_roundtrip, sub_eq_sub]
        exact hk.1
      · refine deq_iff_eq.mpr ?_
        have hkEq := congrArg dnOfNat hk.2
        change dnOfNat (natOfDn (BRC_rank N C (dnOfNat k))) =
          dnOfNat (natOfDn (BRC_rank N C (DNat.succ (dnOfNat k)))) at hkEq
        rw [dnat_roundtrip, dnat_roundtrip] at hkEq
        exact hkEq

-- 15. BoundedRankChain.stabilizes
def brc_stabilizes_wen_stmt : Prop :=
  ∀ (N : DNat) (C : DaoliKernelExport.BoundedRankChain N),
    DaoliKernelExport.Exists DNat (fun k =>
      DAnd (Le k N) (DEq DNat (BRC_rank N C k) (BRC_rank N C (DNat.succ k))))

def brc_stabilizes_becoming_stmt : Prop :=
  ∀ {N : Nat} (C : Becoming.Kernel.Enriched.BoundedRankChain N),
    ∃ k, k ≤ N ∧ C.rank k = C.rank (k + 1)

theorem brc_stabilizes_wen_witness : brc_stabilizes_wen_stmt :=
  fun N C => DaoliKernelExport.BoundedRankChain.stabilizes N C

theorem brc_stabilizes_becoming_witness : brc_stabilizes_becoming_stmt :=
  fun {_} C => Becoming.Kernel.Enriched.BoundedRankChain.stabilizes C

theorem brc_stabilizes_equiv : brc_stabilizes_wen_stmt ↔ brc_stabilizes_becoming_stmt := by
  constructor
  · intro h N C
    cases h (dnOfNat N) (brcToWen C) with
    | mk k hk =>
      cases hk with
      | conj hkLe hkEq =>
        refine ⟨natOfDn k, ?_, ?_⟩
        · have hkLe' := natLe_of_dnatLe hkLe
          rw [nat_roundtrip] at hkLe'
          exact hkLe'
        · have hkEq' := congrArg natOfDn (deq_iff_eq.mp hkEq)
          change natOfDn (dnOfNat (C.rank (natOfDn k))) =
            natOfDn (dnOfNat (C.rank (natOfDn k + 1))) at hkEq'
          rw [nat_roundtrip, nat_roundtrip] at hkEq'
          exact hkEq'
  · intro h N C
    cases h (brcToLean C) with
    | intro k hk =>
      refine DaoliKernelExport.Exists.mk (dnOfNat k) (DAnd.conj ?_ ?_)
      · exact dnatLe_of_natOfDn_le (by rw [nat_roundtrip]; exact hk.1)
      · refine deq_iff_eq.mpr ?_
        have hkEq := congrArg dnOfNat hk.2
        change dnOfNat (natOfDn (BRC_rank N C (dnOfNat k))) =
          dnOfNat (natOfDn (BRC_rank N C (DNat.succ (dnOfNat k)))) at hkEq
        rw [dnat_roundtrip, dnat_roundtrip] at hkEq
        exact hkEq

-- 16. BoundedRankChain.stabilizes_pred
def brc_stabilizes_pred_wen_stmt : Prop :=
  ∀ (N : DNat) (C : DaoliKernelExport.BoundedRankChain N),
    Le (DNat.succ DNat.zero) (BRC_rank N C DNat.zero) →
    DaoliKernelExport.Exists DNat (fun k =>
      DAnd (Le k (DaoliKernelExport.sub N (DNat.succ DNat.zero)))
           (DEq DNat (BRC_rank N C k) (BRC_rank N C (DNat.succ k))))

def brc_stabilizes_pred_becoming_stmt : Prop :=
  ∀ {N : Nat} (C : Becoming.Kernel.Enriched.BoundedRankChain N),
    1 ≤ C.rank 0 → ∃ k, k ≤ N - 1 ∧ C.rank k = C.rank (k + 1)

theorem brc_stabilizes_pred_wen_witness : brc_stabilizes_pred_wen_stmt :=
  fun N C hPos => DaoliKernelExport.BoundedRankChain.stabilizes_pred N C hPos

theorem brc_stabilizes_pred_becoming_witness : brc_stabilizes_pred_becoming_stmt :=
  fun {_} C hPos => Becoming.Kernel.Enriched.BoundedRankChain.stabilizes_pred C hPos

theorem brc_stabilizes_pred_equiv :
    brc_stabilizes_pred_wen_stmt ↔ brc_stabilizes_pred_becoming_stmt := by
  constructor
  · intro h N C hPos
    cases h (dnOfNat N) (brcToWen C) (dnatLe_of_natLe hPos) with
    | mk k hk =>
      cases hk with
      | conj hkLe hkEq =>
        refine ⟨natOfDn k, ?_, ?_⟩
        · have hkLe' := natLe_of_dnatLe hkLe
          rw [sub_eq_sub, nat_roundtrip] at hkLe'
          exact hkLe'
        · have hkEq' := congrArg natOfDn (deq_iff_eq.mp hkEq)
          change natOfDn (dnOfNat (C.rank (natOfDn k))) =
            natOfDn (dnOfNat (C.rank (natOfDn k + 1))) at hkEq'
          rw [nat_roundtrip, nat_roundtrip] at hkEq'
          exact hkEq'
  · intro h N C hPos
    cases h (brcToLean C) (natLe_of_dnatLe hPos) with
    | intro k hk =>
      refine DaoliKernelExport.Exists.mk (dnOfNat k) (DAnd.conj ?_ ?_)
      · exact dnatLe_of_natOfDn_le (by
          rw [nat_roundtrip, sub_eq_sub]
          exact hk.1)
      · refine deq_iff_eq.mpr ?_
        have hkEq := congrArg dnOfNat hk.2
        change dnOfNat (natOfDn (BRC_rank N C (dnOfNat k))) =
          dnOfNat (natOfDn (BRC_rank N C (DNat.succ (dnOfNat k)))) at hkEq
        rw [dnat_roundtrip, dnat_roundtrip] at hkEq
        exact hkEq

-- 17. BoundedRankChain.strict_ascent_lower_bound
def brc_strict_ascent_lower_bound_wen_stmt : Prop :=
  ∀ (N : DNat) (C : DaoliKernelExport.BoundedRankChain N) (L : DNat),
    (∀ k : DNat, Le (DNat.succ k) L → Le (DNat.succ (BRC_rank N C k)) (BRC_rank N C (DNat.succ k))) →
    Le (dadd (BRC_rank N C DNat.zero) L) (BRC_rank N C L)

def brc_strict_ascent_lower_bound_becoming_stmt : Prop :=
  ∀ {N : Nat} (C : Becoming.Kernel.Enriched.BoundedRankChain N) (L : Nat),
    (∀ k, k < L → C.rank k < C.rank (k + 1)) → C.rank 0 + L ≤ C.rank L

theorem brc_strict_ascent_lower_bound_wen_witness : brc_strict_ascent_lower_bound_wen_stmt :=
  fun N C L hSt => DaoliKernelExport.BoundedRankChain.strict_ascent_lower_bound N C L hSt

theorem brc_strict_ascent_lower_bound_becoming_witness :
    brc_strict_ascent_lower_bound_becoming_stmt :=
  fun {_} C L hSt => Becoming.Kernel.Enriched.BoundedRankChain.strict_ascent_lower_bound C L hSt

theorem brc_strict_ascent_lower_bound_equiv :
    brc_strict_ascent_lower_bound_wen_stmt ↔ brc_strict_ascent_lower_bound_becoming_stmt := by
  constructor
  · intro h N C L hSt
    have hSt' : ∀ k : DNat, Le (DNat.succ k) (dnOfNat L) →
        Le (DNat.succ (BRC_rank (dnOfNat N) (brcToWen C) k))
           (BRC_rank (dnOfNat N) (brcToWen C) (DNat.succ k)) := by
      intro k hk
      have hk' := natLe_of_dnatLe hk
      rw [nat_roundtrip] at hk'
      exact dnatLe_of_natLe (hSt (natOfDn k) hk')
    have hR := natLe_of_dnatLe (h (dnOfNat N) (brcToWen C) (dnOfNat L) hSt')
    rw [dadd_eq_add] at hR
    change natOfDn (dnOfNat (C.rank 0)) + natOfDn (dnOfNat L) ≤
      natOfDn (dnOfNat (C.rank (natOfDn (dnOfNat L)))) at hR
    rw [nat_roundtrip, nat_roundtrip, nat_roundtrip] at hR
    exact hR
  · intro h N C L hSt
    have hSt' : ∀ k : Nat, k < natOfDn L →
        (brcToLean C).rank k < (brcToLean C).rank (k + 1) := by
      intro k hk
      have hk' : Le (DNat.succ (dnOfNat k)) L := dnatLe_of_natOfDn_le (by
        change natOfDn (dnOfNat k) + 1 ≤ natOfDn L
        rw [nat_roundtrip]
        exact hk)
      exact natLe_of_dnatLe (hSt (dnOfNat k) hk')
    have hR := h (brcToLean C) (natOfDn L) hSt'
    change natOfDn (BRC_rank N C DNat.zero) + natOfDn L ≤ natOfDn (BRC_rank N C (dnOfNat (natOfDn L))) at hR
    rw [dnat_roundtrip] at hR
    exact dnatLe_of_natOfDn_le (by
      rw [dadd_eq_add]
      exact hR)

-- 18. BoundedRankChain.strict_ascent_length_le
def brc_strict_ascent_length_le_wen_stmt : Prop :=
  ∀ (N : DNat) (C : DaoliKernelExport.BoundedRankChain N) (L : DNat),
    (∀ k : DNat, Le (DNat.succ k) L → Le (DNat.succ (BRC_rank N C k)) (BRC_rank N C (DNat.succ k))) →
    Le L N

def brc_strict_ascent_length_le_becoming_stmt : Prop :=
  ∀ {N : Nat} (C : Becoming.Kernel.Enriched.BoundedRankChain N) {L : Nat},
    (∀ k, k < L → C.rank k < C.rank (k + 1)) → L ≤ N

theorem brc_strict_ascent_length_le_wen_witness : brc_strict_ascent_length_le_wen_stmt :=
  fun N C L hSt => DaoliKernelExport.BoundedRankChain.strict_ascent_length_le N C L hSt

theorem brc_strict_ascent_length_le_becoming_witness : brc_strict_ascent_length_le_becoming_stmt :=
  fun {_} C {_} hSt => Becoming.Kernel.Enriched.BoundedRankChain.strict_ascent_length_le C hSt

theorem brc_strict_ascent_length_le_equiv :
    brc_strict_ascent_length_le_wen_stmt ↔ brc_strict_ascent_length_le_becoming_stmt := by
  constructor
  · intro h N C L hSt
    have hSt' : ∀ k : DNat, Le (DNat.succ k) (dnOfNat L) →
        Le (DNat.succ (BRC_rank (dnOfNat N) (brcToWen C) k))
           (BRC_rank (dnOfNat N) (brcToWen C) (DNat.succ k)) := by
      intro k hk
      have hk' := natLe_of_dnatLe hk
      rw [nat_roundtrip] at hk'
      exact dnatLe_of_natLe (hSt (natOfDn k) hk')
    have hR := natLe_of_dnatLe (h (dnOfNat N) (brcToWen C) (dnOfNat L) hSt')
    rw [nat_roundtrip, nat_roundtrip] at hR
    exact hR
  · intro h N C L hSt
    have hSt' : ∀ k : Nat, k < natOfDn L →
        (brcToLean C).rank k < (brcToLean C).rank (k + 1) := by
      intro k hk
      have hk' : Le (DNat.succ (dnOfNat k)) L := dnatLe_of_natOfDn_le (by
        change natOfDn (dnOfNat k) + 1 ≤ natOfDn L
        rw [nat_roundtrip]
        exact hk)
      exact natLe_of_dnatLe (hSt (dnOfNat k) hk')
    exact dnatLe_of_natOfDn_le (h (brcToLean C) hSt')

-- 19. antitone_le_zero
def antitone_le_zero_wen_stmt : Prop :=
  ∀ (f : DNat → DNat),
    (∀ k : DNat, Le (f (DNat.succ k)) (f k)) →
    ∀ k : DNat, Le (f k) (f DNat.zero)

def antitone_le_zero_becoming_stmt : Prop :=
  ∀ (f : Nat → Nat),
    (∀ k, f (k + 1) ≤ f k) → ∀ k : Nat, f k ≤ f 0

theorem antitone_le_zero_wen_witness : antitone_le_zero_wen_stmt :=
  fun f hAnti k => DaoliKernelExport.antitone_le_zero f hAnti k

theorem antitone_le_zero_becoming_witness : antitone_le_zero_becoming_stmt :=
  fun f hAnti k => Becoming.Kernel.Enriched.antitone_le_zero f hAnti k

theorem antitone_le_zero_equiv : antitone_le_zero_wen_stmt ↔ antitone_le_zero_becoming_stmt := by
  constructor
  · intro h f hAnti k
    have hR := natLe_of_dnatLe
      (h (fun dk => dnOfNat (f (natOfDn dk)))
         (fun dk => dnatLe_of_natLe (hAnti (natOfDn dk))) (dnOfNat k))
    change natOfDn (dnOfNat (f (natOfDn (dnOfNat k)))) ≤ natOfDn (dnOfNat (f 0)) at hR
    rw [nat_roundtrip, nat_roundtrip, nat_roundtrip] at hR
    exact hR
  · intro h f hAnti k
    have hR := h (fun m => natOfDn (f (dnOfNat m)))
         (fun m => natLe_of_dnatLe (hAnti (dnOfNat m))) (natOfDn k)
    change natOfDn (f (dnOfNat (natOfDn k))) ≤ natOfDn (f DNat.zero) at hR
    rw [dnat_roundtrip] at hR
    exact dnatLe_of_natOfDn_le hR

-- 20. antitone_chain_stabilizes
def antitone_chain_stabilizes_wen_stmt : Prop :=
  ∀ (f : DNat → DNat),
    (∀ k : DNat, Le (f (DNat.succ k)) (f k)) →
    DaoliKernelExport.Exists DNat (fun k =>
      DAnd (Le k (f DNat.zero)) (DEq DNat (f (DNat.succ k)) (f k)))

def antitone_chain_stabilizes_becoming_stmt : Prop :=
  ∀ (f : Nat → Nat),
    (∀ k, f (k + 1) ≤ f k) → ∃ k, k ≤ f 0 ∧ f (k + 1) = f k

theorem antitone_chain_stabilizes_wen_witness : antitone_chain_stabilizes_wen_stmt :=
  fun f hAnti => DaoliKernelExport.antitone_chain_stabilizes f hAnti

theorem antitone_chain_stabilizes_becoming_witness : antitone_chain_stabilizes_becoming_stmt :=
  fun f hAnti => Becoming.Kernel.Enriched.antitone_chain_stabilizes f hAnti

theorem antitone_chain_stabilizes_equiv :
    antitone_chain_stabilizes_wen_stmt ↔ antitone_chain_stabilizes_becoming_stmt := by
  constructor
  · intro h f hAnti
    cases h (fun dk => dnOfNat (f (natOfDn dk)))
        (fun dk => dnatLe_of_natLe (hAnti (natOfDn dk))) with
    | mk k hk =>
      cases hk with
      | conj hkLe hkEq =>
        refine ⟨natOfDn k, ?_, ?_⟩
        · have hkLe' := natLe_of_dnatLe hkLe
          change natOfDn k ≤ natOfDn (dnOfNat (f 0)) at hkLe'
          rw [nat_roundtrip] at hkLe'
          exact hkLe'
        · have hkEq' := congrArg natOfDn (deq_iff_eq.mp hkEq)
          change natOfDn (dnOfNat (f (natOfDn k + 1))) = natOfDn (dnOfNat (f (natOfDn k))) at hkEq'
          rw [nat_roundtrip, nat_roundtrip] at hkEq'
          exact hkEq'
  · intro h f hAnti
    cases h (fun m => natOfDn (f (dnOfNat m)))
        (fun m => natLe_of_dnatLe (hAnti (dnOfNat m))) with
    | intro k hk =>
      refine DaoliKernelExport.Exists.mk (dnOfNat k) (DAnd.conj ?_ ?_)
      · exact dnatLe_of_natOfDn_le (by rw [nat_roundtrip]; exact hk.1)
      · refine deq_iff_eq.mpr ?_
        have hkEq := congrArg dnOfNat hk.2
        change dnOfNat (natOfDn (f (DNat.succ (dnOfNat k)))) =
          dnOfNat (natOfDn (f (dnOfNat k))) at hkEq
        rw [dnat_roundtrip, dnat_roundtrip] at hkEq
        exact hkEq

-- ============================================================================
-- 4. Axiom Hygiene Audit Checks
-- ============================================================================

#print axioms iterMap_succ_apply_equiv
#print axioms iterMap_mono_equiv
#print axioms iterMap_le_of_absorb_equiv
#print axioms dpi_scale_id_equiv
#print axioms dpi_scale_comp_equiv
#print axioms dpi_scale_iter_equiv
#print axioms total_refutes_crossed_relations_equiv
#print axioms total_safe_iff_nested_equiv
#print axioms monotone_scalar_collapse_equiv
#print axioms monotone_aggregator_clone_dominates_equiv
#print axioms witnessed_rank_steady_or_grown_equiv
#print axioms witnessed_rank_stabilizes_equiv
#print axioms monotone_chain_stabilizes_within_equiv
#print axioms brc_stabilizes_within_slack_equiv
#print axioms brc_stabilizes_equiv
#print axioms brc_stabilizes_pred_equiv
#print axioms brc_strict_ascent_lower_bound_equiv
#print axioms brc_strict_ascent_length_le_equiv
#print axioms antitone_le_zero_equiv
#print axioms antitone_chain_stabilizes_equiv

-- 21. ContractiveSublevel.closed
def contractiveSublevel_closed_wen_stmt : Prop :=
  ∀ {V : Type u} (M : DaoliKernelExport.OrderedScale V) {S : Type v} {A : Type w}
    (B : DaoliKernelExport.ContractiveSublevel V M S A),
    DaoliKernelExport.Closed S (DaoliKernelExport.procStepRel S A (DaoliKernelExport.CS_proc V M S A B))
      (DaoliKernelExport.ContractiveSublevel.coneSet V M S A B)

def contractiveSublevel_closed_becoming_stmt : Prop :=
  ∀ {V : Type u} {M : Becoming.Kernel.DissipativeOpen.OrderedScale V} {S : Type v} {A : Type w}
    (B : Becoming.Kernel.Enriched.ContractiveSublevel M S A),
    Becoming.Kernel.Modal.Closed (Becoming.Kernel.Modal.procStepRel B.proc) B.coneSet

theorem contractiveSublevel_closed_wen_witness : contractiveSublevel_closed_wen_stmt.{u, v, w} :=
  fun M {_ _} B => DaoliKernelExport.ContractiveSublevel.closed _ M _ _ B

theorem contractiveSublevel_closed_becoming_witness : contractiveSublevel_closed_becoming_stmt.{u, v, w} :=
  fun {_ _ _ _} B => Becoming.Kernel.Enriched.ContractiveSublevel.closed B

theorem contractiveSublevel_closed_equiv :
    contractiveSublevel_closed_wen_stmt.{u, v, w} ↔ contractiveSublevel_closed_becoming_stmt.{u, v, w} := by
  constructor
  · intro h V M S A B s hs t hst
    exact h (scaleToWen M) (csToWen B) s hs t ((procStepRel_iff_from B.proc s t).mpr hst)
  · intro h V M S A B s hs t hst
    exact (csToLean_coneSet_iff B t).mpr
      (h (csToLean B) s ((csToLean_coneSet_iff B s).mp hs) t ((csToLean_procStepRel_iff B s t).mp hst))

-- 22. ContractiveSublevel.postFixed
def contractiveSublevel_postFixed_wen_stmt : Prop :=
  ∀ {V : Type u} (M : DaoliKernelExport.OrderedScale V) {S : Type v} {A : Type w}
    (B : DaoliKernelExport.ContractiveSublevel V M S A),
    DaoliKernelExport.PostFixed S
      (DaoliKernelExport.guardBoxOp S
        (DaoliKernelExport.procStepRel S A (DaoliKernelExport.CS_proc V M S A B))
        (DaoliKernelExport.CS_viable V M S A B))
      (DaoliKernelExport.ContractiveSublevel.coneSet V M S A B)

def contractiveSublevel_postFixed_becoming_stmt : Prop :=
  ∀ {V : Type u} {M : Becoming.Kernel.DissipativeOpen.OrderedScale V} {S : Type v} {A : Type w}
    (B : Becoming.Kernel.Enriched.ContractiveSublevel M S A),
    Becoming.Kernel.Modal.PostFixed (Becoming.Kernel.Modal.guardBoxOp (Becoming.Kernel.Modal.procStepRel B.proc) B.viable) B.coneSet

theorem contractiveSublevel_postFixed_wen_witness : contractiveSublevel_postFixed_wen_stmt.{u, v, w} :=
  fun M {_ _} B => DaoliKernelExport.ContractiveSublevel.postFixed _ M _ _ B

theorem contractiveSublevel_postFixed_becoming_witness : contractiveSublevel_postFixed_becoming_stmt.{u, v, w} :=
  fun {_ _ _ _} B => Becoming.Kernel.Enriched.ContractiveSublevel.postFixed B

theorem contractiveSublevel_postFixed_equiv :
    contractiveSublevel_postFixed_wen_stmt.{u, v, w} ↔ contractiveSublevel_postFixed_becoming_stmt.{u, v, w} := by
  constructor
  · intro h V M S A B
    exact (postFixed_guardBox_iff (procStepRel_iff_from B.proc) B.viable B.coneSet).mp (h (scaleToWen M) (csToWen B))
  · intro h V M S A B s hs
    have hL := h (csToLean B) s ((csToLean_coneSet_iff B s).mp hs)
    exact dand_iff_and.mpr
      ⟨(csToLean_viable_iff B s).mpr hL.1,
       fun t hst => (csToLean_coneSet_iff B t).mpr (hL.2 t ((csToLean_procStepRel_iff B s t).mp hst))⟩

-- 23. ContractiveSublevel.certifies_gfp
def contractiveSublevel_certifies_gfp_wen_stmt : Prop :=
  ∀ {V : Type u} (M : DaoliKernelExport.OrderedScale V) {S : Type v} {A : Type w}
    (B : DaoliKernelExport.ContractiveSublevel V M S A) {s : S},
    DaoliKernelExport.ContractiveSublevel.coneSet V M S A B s →
    DaoliKernelExport.Gfp S
      (DaoliKernelExport.guardBoxOp S
        (DaoliKernelExport.procStepRel S A (DaoliKernelExport.CS_proc V M S A B))
        (DaoliKernelExport.CS_viable V M S A B)) s

def contractiveSublevel_certifies_gfp_becoming_stmt : Prop :=
  ∀ {V : Type u} {M : Becoming.Kernel.DissipativeOpen.OrderedScale V} {S : Type v} {A : Type w}
    (B : Becoming.Kernel.Enriched.ContractiveSublevel M S A) {s : S},
    B.coneSet s →
    Becoming.Kernel.Modal.Gfp (Becoming.Kernel.Modal.guardBoxOp (Becoming.Kernel.Modal.procStepRel B.proc) B.viable) s

theorem contractiveSublevel_certifies_gfp_wen_witness : contractiveSublevel_certifies_gfp_wen_stmt.{u, v, w} :=
  fun M {_ _} B {_} hs => DaoliKernelExport.ContractiveSublevel.certifies_gfp _ M _ _ B _ hs

theorem contractiveSublevel_certifies_gfp_becoming_witness : contractiveSublevel_certifies_gfp_becoming_stmt.{u, v, w} :=
  fun {_ _ _ _} B {_} hs => Becoming.Kernel.Enriched.ContractiveSublevel.certifies_gfp B hs

theorem contractiveSublevel_certifies_gfp_equiv :
    contractiveSublevel_certifies_gfp_wen_stmt.{u, v, w} ↔ contractiveSublevel_certifies_gfp_becoming_stmt.{u, v, w} := by
  constructor
  · intro h V M S A B s hs
    exact (gfp_guardBox_iff (procStepRel_iff_from B.proc) B.viable s).mp (h (scaleToWen M) (csToWen B) hs)
  · intro h V M S A B s hs
    rcases h (csToLean B) ((csToLean_coneSet_iff B s).mp hs) with ⟨K, hPost, hKs⟩
    refine DaoliKernelExport.Exists.mk K (dand_iff_and.mpr ⟨fun x hx => ?_, hKs⟩)
    have hL := hPost x hx
    exact dand_iff_and.mpr
      ⟨(csToLean_viable_iff B x).mpr hL.1,
       fun y hxy => hL.2 y ((csToLean_procStepRel_iff B x y).mp hxy)⟩

-- 24. ScaleTube.closed
def scaleTube_closed_wen_stmt : Prop :=
  ∀ {V : Type u} (M : DaoliKernelExport.OrderedScale V) {S : Type v}
    (T : DaoliKernelExport.ScaleTube V M S),
    DaoliKernelExport.Closed S (DaoliKernelExport.procStepRel.{v, 0} S DaoliKernelExport.Unit (DaoliKernelExport.ScaleTube.detProc V M S T))
      (DaoliKernelExport.ScaleTube.tubeSet V M S T)

def scaleTube_closed_becoming_stmt : Prop :=
  ∀ {V : Type u} {M : Becoming.Kernel.DissipativeOpen.OrderedScale V} {S : Type v}
    (T : Becoming.Kernel.Enriched.ScaleTube M S),
    Becoming.Kernel.Modal.Closed (Becoming.Kernel.Modal.procStepRel T.detProc) T.tubeSet

theorem scaleTube_closed_wen_witness : scaleTube_closed_wen_stmt.{u, v} :=
  fun M {_} T => DaoliKernelExport.ScaleTube.closed _ M _ T

theorem scaleTube_closed_becoming_witness : scaleTube_closed_becoming_stmt.{u, v} :=
  fun {_ _ _} T => Becoming.Kernel.Enriched.ScaleTube.closed T

theorem scaleTube_closed_equiv :
    scaleTube_closed_wen_stmt.{u, v} ↔ scaleTube_closed_becoming_stmt.{u, v} := by
  constructor
  · intro h V M S T s hs t hst
    exact h (scaleToWen M) (stToWen T) s hs t ((stDetProcStep_from_iff T s t).mpr hst)
  · intro h V M S T s hs t hst
    exact (stToLean_tubeSet_iff T t).mpr
      (h (stToLean T) s ((stToLean_tubeSet_iff T s).mp hs) t ((stDetProcStep_to_iff T s t).mp hst))

-- 25. ScaleTube.certifies_gfp
def scaleTube_certifies_gfp_wen_stmt : Prop :=
  ∀ {V : Type u} (M : DaoliKernelExport.OrderedScale V) {S : Type v}
    (T : DaoliKernelExport.ScaleTube V M S) {s : S},
    DaoliKernelExport.ScaleTube.tubeSet V M S T s →
    DaoliKernelExport.Gfp S
      (DaoliKernelExport.guardBoxOp S
        (DaoliKernelExport.procStepRel.{v, 0} S DaoliKernelExport.Unit (DaoliKernelExport.ScaleTube.detProc V M S T))
        (DaoliKernelExport.ST_viable V M S T)) s

def scaleTube_certifies_gfp_becoming_stmt : Prop :=
  ∀ {V : Type u} {M : Becoming.Kernel.DissipativeOpen.OrderedScale V} {S : Type v}
    (T : Becoming.Kernel.Enriched.ScaleTube M S) {s : S},
    T.tubeSet s →
    Becoming.Kernel.Modal.Gfp (Becoming.Kernel.Modal.guardBoxOp (Becoming.Kernel.Modal.procStepRel T.detProc) T.viable) s

theorem scaleTube_certifies_gfp_wen_witness : scaleTube_certifies_gfp_wen_stmt.{u, v} :=
  fun M {_} T {_} hs => DaoliKernelExport.ScaleTube.certifies_gfp _ M _ T _ hs

theorem scaleTube_certifies_gfp_becoming_witness : scaleTube_certifies_gfp_becoming_stmt.{u, v} :=
  fun {_ _ _} T {_} hs => Becoming.Kernel.Enriched.ScaleTube.certifies_gfp T hs

theorem scaleTube_certifies_gfp_equiv :
    scaleTube_certifies_gfp_wen_stmt.{u, v} ↔ scaleTube_certifies_gfp_becoming_stmt.{u, v} := by
  constructor
  · intro h V M S T s hs
    exact (gfp_guardBox_iff (stDetProcStep_from_iff T) T.viable s).mp (h (scaleToWen M) (stToWen T) hs)
  · intro h V M S T s hs
    rcases h (stToLean T) ((stToLean_tubeSet_iff T s).mp hs) with ⟨K, hPost, hKs⟩
    refine DaoliKernelExport.Exists.mk K (dand_iff_and.mpr ⟨fun x hx => ?_, hKs⟩)
    have hL := hPost x hx
    exact dand_iff_and.mpr
      ⟨(stToLean_viable_iff T x).mpr hL.1,
       fun y hxy => hL.2 y ((stDetProcStep_to_iff T x y).mp hxy)⟩

-- 26. ScaleTube.iter_stays_in_tube
def scaleTube_iter_stays_in_tube_wen_stmt : Prop :=
  ∀ {V : Type u} (M : DaoliKernelExport.OrderedScale V) {S : Type v}
    (T : DaoliKernelExport.ScaleTube V M S) (n : DNat) {s : S},
    DaoliKernelExport.ScaleTube.tubeSet V M S T s →
    DaoliKernelExport.ScaleTube.tubeSet V M S T
      (DaoliKernelExport.iterMap S (DaoliKernelExport.ST_step V M S T) n s)

def scaleTube_iter_stays_in_tube_becoming_stmt : Prop :=
  ∀ {V : Type u} {M : Becoming.Kernel.DissipativeOpen.OrderedScale V} {S : Type v}
    (T : Becoming.Kernel.Enriched.ScaleTube M S) (n : Nat) {s : S},
    T.tubeSet s → T.tubeSet (Becoming.Kernel.Enriched.iterMap T.step n s)

theorem scaleTube_iter_stays_in_tube_wen_witness : scaleTube_iter_stays_in_tube_wen_stmt.{u, v} :=
  fun M {_} T n {_} hs => DaoliKernelExport.ScaleTube.iter_stays_in_tube _ M _ T n _ hs

theorem scaleTube_iter_stays_in_tube_becoming_witness : scaleTube_iter_stays_in_tube_becoming_stmt.{u, v} :=
  fun {_ _ _} T n {_} hs => Becoming.Kernel.Enriched.ScaleTube.iter_stays_in_tube T n hs

theorem scaleTube_iter_stays_in_tube_equiv :
    scaleTube_iter_stays_in_tube_wen_stmt.{u, v} ↔ scaleTube_iter_stays_in_tube_becoming_stmt.{u, v} := by
  constructor
  · intro h V M S T n s hs
    have hR := h (scaleToWen M) (stToWen T) (dnOfNat n) hs
    rw [iterMap_dn_eq] at hR
    exact hR
  · intro h V M S T n s hs
    have hR := h (stToLean T) (natOfDn n) ((stToLean_tubeSet_iff T s).mp hs)
    rw [← stToLean_step_eq T, ← iterMap_nat_eq] at hR
    exact (stToLean_tubeSet_iff T _).mpr hR

-- 27. ScaleTube.iter_viable
def scaleTube_iter_viable_wen_stmt : Prop :=
  ∀ {V : Type u} (M : DaoliKernelExport.OrderedScale V) {S : Type v}
    (T : DaoliKernelExport.ScaleTube V M S) (n : DNat) {s : S},
    DaoliKernelExport.ScaleTube.tubeSet V M S T s →
    DaoliKernelExport.ST_viable V M S T
      (DaoliKernelExport.iterMap S (DaoliKernelExport.ST_step V M S T) n s)

def scaleTube_iter_viable_becoming_stmt : Prop :=
  ∀ {V : Type u} {M : Becoming.Kernel.DissipativeOpen.OrderedScale V} {S : Type v}
    (T : Becoming.Kernel.Enriched.ScaleTube M S) (n : Nat) {s : S},
    T.tubeSet s → T.viable (Becoming.Kernel.Enriched.iterMap T.step n s)

theorem scaleTube_iter_viable_wen_witness : scaleTube_iter_viable_wen_stmt.{u, v} :=
  fun M {_} T n {_} hs => DaoliKernelExport.ScaleTube.iter_viable _ M _ T n _ hs

theorem scaleTube_iter_viable_becoming_witness : scaleTube_iter_viable_becoming_stmt.{u, v} :=
  fun {_ _ _} T n {_} hs => Becoming.Kernel.Enriched.ScaleTube.iter_viable T n hs

theorem scaleTube_iter_viable_equiv :
    scaleTube_iter_viable_wen_stmt.{u, v} ↔ scaleTube_iter_viable_becoming_stmt.{u, v} := by
  constructor
  · intro h V M S T n s hs
    have hR := h (scaleToWen M) (stToWen T) (dnOfNat n) hs
    rw [iterMap_dn_eq] at hR
    exact hR
  · intro h V M S T n s hs
    have hR := h (stToLean T) (natOfDn n) ((stToLean_tubeSet_iff T s).mp hs)
    rw [← stToLean_step_eq T, ← iterMap_nat_eq] at hR
    exact (stToLean_viable_iff T _).mpr hR

-- 28. VSimulation.trace_sim
def vSimulation_trace_sim_wen_stmt : Prop :=
  ∀ {V : Type u} (M : DaoliKernelExport.OrderedScale V)
    {S : Type v} {A : Type w} {Q : Type z} {B : Type q}
    {P : DaoliKernelExport.Process S A} {R : DaoliKernelExport.Process Q B}
    (sim : DaoliKernelExport.VSimulation V M S A Q B P R)
    {s s' : S} {as : DaoliKernelExport.List A} {q' : Q} {r : V},
    DaoliKernelExport.Trace S A P s as s' →
    DaoliKernelExport.VS_near V M S A Q B P R sim s q' r →
    DaoliKernelExport.Exists (DaoliKernelExport.List B) (fun bs =>
      DaoliKernelExport.Exists Q (fun q'' =>
        DAnd (DEq DNat (DaoliKernelExport.length B bs) (DaoliKernelExport.length A as))
          (DAnd (DaoliKernelExport.Trace Q B R q' bs q'')
            (DaoliKernelExport.VS_near V M S A Q B P R sim s' q''
              (DaoliKernelExport.iterMap V (DaoliKernelExport.VS_gain V M S A Q B P R sim)
                (DaoliKernelExport.length A as) r)))))

def vSimulation_trace_sim_becoming_stmt : Prop :=
  ∀ {V : Type u} {M : Becoming.Kernel.DissipativeOpen.OrderedScale V}
    {S : Type v} {A : Type w} {Q : Type z} {B : Type q}
    {P : Generative.Process S A} {R : Generative.Process Q B}
    (sim : Becoming.Kernel.Enriched.VSimulation M P R)
    {s s' : S} {as : _root_.List A} {q : Q} {r : V},
    Generative.Trace P s as s' → sim.near s q r →
    ∃ (bs : _root_.List B) (q' : Q), bs.length = as.length ∧ Generative.Trace R q bs q' ∧
      sim.near s' q' (Becoming.Kernel.Enriched.iterMap sim.gain as.length r)

theorem vSimulation_trace_sim_wen_witness : vSimulation_trace_sim_wen_stmt.{u, v, w, z, q} :=
  fun M {_ _ _ _ _ _} sim {_ _ _ _ _} hTr hNear =>
    DaoliKernelExport.VSimulation.trace_sim _ M _ _ _ _ _ _ sim _ _ _ _ _ hTr hNear

theorem vSimulation_trace_sim_becoming_witness : vSimulation_trace_sim_becoming_stmt.{u, v, w, z, q} :=
  fun {_ _ _ _ _ _ _ _} sim {_ _ _ _ _} hTr hNear =>
    Becoming.Kernel.Enriched.VSimulation.trace_sim sim hTr hNear

theorem vSimulation_trace_sim_equiv :
    vSimulation_trace_sim_wen_stmt.{u, v, w, z, q} ↔ vSimulation_trace_sim_becoming_stmt.{u, v, w, z, q} := by
  constructor
  · intro h V M S A Q B P R sim s s' as q' r hTr hNear
    have hW := h (scaleToWen M) (vsToWen sim) (dtrace_of_trace hTr) hNear
    rcases (dexists_iff_exists _).mp hW with ⟨bs, hbs⟩
    rcases (dexists_iff_exists _).mp hbs with ⟨q'', hq⟩
    have ⟨hLen, hRest⟩ := dand_iff_and.mp hq
    have ⟨hTrR, hNear'⟩ := dand_iff_and.mp hRest
    refine ⟨listToLean bs, q'', ?_, trace_of_dtrace hTrR, ?_⟩
    · have hEq := congrArg natOfDn (deq_iff_eq.mp hLen)
      rw [length_listToLean, dlength_leanToList, nat_roundtrip] at hEq
      exact hEq
    · rw [dlength_leanToList, iterMap_dn_eq] at hNear'
      exact hNear'
  · intro h V M S A Q B P R sim s s' as q' r hTr hNear
    have hL := h (vsToLean sim) (trace_of_dtrace hTr) ((vsToLean_near_iff sim s q' r).mp hNear)
    rcases hL with ⟨bs, q'', hLen, hTrR, hNear'⟩
    refine DaoliKernelExport.Exists.mk (leanToList bs) (DaoliKernelExport.Exists.mk q'' (dand_iff_and.mpr ⟨?_, dand_iff_and.mpr ⟨dtrace_of_trace_to hTrR, ?_⟩⟩))
    · refine deq_iff_eq.mpr ?_
      rw [dlength_leanToList, hLen, length_listToLean, dnat_roundtrip]
    · rw [hLen, length_listToLean] at hNear'
      rw [vsToLean_gain_eq sim, ← iterMap_nat_eq] at hNear'
      exact (vsToLean_near_iff sim s' q'' _).mpr hNear'

-- 29. VSimulation.absorb_step
def vSimulation_absorb_step_wen_stmt : Prop :=
  ∀ {V : Type u} (M : DaoliKernelExport.OrderedScale V)
    {S : Type v} {A : Type w} {Q : Type z} {B : Type q}
    {P : DaoliKernelExport.Process S A} {R : DaoliKernelExport.Process Q B}
    (sim : DaoliKernelExport.VSimulation V M S A Q B P R) {radius : V},
    (∀ r : V, OS_le V M r radius → OS_le V M (DaoliKernelExport.VS_gain V M S A Q B P R sim r) radius) →
    ∀ {s : S} {a : A} {s' : S} {q' : Q},
      DaoliKernelExport.Process.step S A P s a s' →
      DaoliKernelExport.VS_near V M S A Q B P R sim s q' radius →
      DaoliKernelExport.Exists B (fun b =>
        DaoliKernelExport.Exists Q (fun q'' =>
          DAnd (DaoliKernelExport.Process.step Q B R q' b q'')
            (DaoliKernelExport.VS_near V M S A Q B P R sim s' q'' radius)))

def vSimulation_absorb_step_becoming_stmt : Prop :=
  ∀ {V : Type u} {M : Becoming.Kernel.DissipativeOpen.OrderedScale V}
    {S : Type v} {A : Type w} {Q : Type z} {B : Type q}
    {P : Generative.Process S A} {R : Generative.Process Q B}
    (sim : Becoming.Kernel.Enriched.VSimulation M P R) {radius : V},
    (∀ {r : V}, M.le r radius → M.le (sim.gain r) radius) →
    ∀ {s a s' q}, P.step s a s' → sim.near s q radius →
      ∃ b q', R.step q b q' ∧ sim.near s' q' radius

theorem vSimulation_absorb_step_wen_witness : vSimulation_absorb_step_wen_stmt.{u, v, w, z, q} :=
  fun M {_ _ _ _ _ _} sim {_} hAbs {_ _ _ _} hStep hNear =>
    DaoliKernelExport.VSimulation.absorb_step _ M _ _ _ _ _ _ sim _ hAbs _ _ _ _ hStep hNear

theorem vSimulation_absorb_step_becoming_witness : vSimulation_absorb_step_becoming_stmt.{u, v, w, z, q} :=
  fun {_ _ _ _ _ _ _ _} sim {_} hAbs {_ _ _ _} hStep hNear =>
    Becoming.Kernel.Enriched.VSimulation.absorb_step sim hAbs hStep hNear

theorem vSimulation_absorb_step_equiv :
    vSimulation_absorb_step_wen_stmt.{u, v, w, z, q} ↔ vSimulation_absorb_step_becoming_stmt.{u, v, w, z, q} := by
  constructor
  · intro h V M S A Q B P R sim radius hAbs s a s' q' hStep hNear
    have hW := h (scaleToWen M) (vsToWen sim) (fun r => hAbs) hStep hNear
    rcases (dexists_iff_exists _).mp hW with ⟨b, hb⟩
    rcases (dexists_iff_exists _).mp hb with ⟨q'', hq⟩
    exact ⟨b, q'', dand_iff_and.mp hq⟩
  · intro h V M S A Q B P R sim radius hAbs s a s' q' hStep hNear
    have hAbsL : ∀ {r : V}, (scaleToLean M).le r radius → (scaleToLean M).le ((vsToLean sim).gain r) radius :=
      fun {r} hr => by rw [← vsToLean_gain_eq sim]; exact hAbs r hr
    have hL := h (vsToLean sim) hAbsL hStep ((vsToLean_near_iff sim s q' radius).mp hNear)
    rcases hL with ⟨b, q'', hStR, hNr'⟩
    exact DaoliKernelExport.Exists.mk b (DaoliKernelExport.Exists.mk q''
      (dand_iff_and.mpr ⟨hStR, (vsToLean_near_iff sim s' q'' radius).mpr hNr'⟩))

-- 30. VSimulation.absorbing_closed
def vSimulation_absorbing_closed_wen_stmt : Prop :=
  ∀ {V : Type u} (M : DaoliKernelExport.OrderedScale V)
    {S : Type v} {A : Type w} {Q : Type z} {B : Type q}
    {P : DaoliKernelExport.Process S A} {R : DaoliKernelExport.Process Q B}
    (sim : DaoliKernelExport.VSimulation V M S A Q B P R) {radius : V},
    (∀ r : V, OS_le V M r radius → OS_le V M (DaoliKernelExport.VS_gain V M S A Q B P R sim r) radius) →
    ∀ {K : Q → Prop},
      DaoliKernelExport.Closed Q (DaoliKernelExport.procStepRel Q B R) K →
      DaoliKernelExport.Closed S (DaoliKernelExport.procStepRel S A P)
        (fun s => DaoliKernelExport.Exists Q (fun q' => DAnd (K q') (DaoliKernelExport.VS_near V M S A Q B P R sim s q' radius)))

def vSimulation_absorbing_closed_becoming_stmt : Prop :=
  ∀ {V : Type u} {M : Becoming.Kernel.DissipativeOpen.OrderedScale V}
    {S : Type v} {A : Type w} {Q : Type z} {B : Type q}
    {P : Generative.Process S A} {R : Generative.Process Q B}
    (sim : Becoming.Kernel.Enriched.VSimulation M P R) {radius : V},
    (∀ {r : V}, M.le r radius → M.le (sim.gain r) radius) →
    ∀ {K : Q → Prop}, Becoming.Kernel.Modal.Closed (Becoming.Kernel.Modal.procStepRel R) K →
      Becoming.Kernel.Modal.Closed (Becoming.Kernel.Modal.procStepRel P) (fun s => ∃ q, K q ∧ sim.near s q radius)

theorem vSimulation_absorbing_closed_wen_witness : vSimulation_absorbing_closed_wen_stmt.{u, v, w, z, q} :=
  fun M {_ _ _ _ _ _} sim {_} hAbs {_} hCR =>
    DaoliKernelExport.VSimulation.absorbing_closed _ M _ _ _ _ _ _ sim _ hAbs _ hCR

theorem vSimulation_absorbing_closed_becoming_witness : vSimulation_absorbing_closed_becoming_stmt.{u, v, w, z, q} :=
  fun {_ _ _ _ _ _ _ _} sim {_} hAbs {_} hCR =>
    Becoming.Kernel.Enriched.VSimulation.absorbing_closed sim hAbs hCR

theorem vSimulation_absorbing_closed_equiv :
    vSimulation_absorbing_closed_wen_stmt.{u, v, w, z, q} ↔ vSimulation_absorbing_closed_becoming_stmt.{u, v, w, z, q} := by
  constructor
  · intro h V M S A Q B P R sim radius hAbs K hCR s hs t hst
    rcases hs with ⟨q', hKq, hNr⟩
    have hW := h (scaleToWen M) (vsToWen sim) (fun r => hAbs)
      (fun u hu v huv => hCR u hu v ((procStepRel_iff_from R u v).mp huv))
      s (DaoliKernelExport.Exists.mk q' (dand_iff_and.mpr ⟨hKq, hNr⟩)) t ((procStepRel_iff_from P s t).mpr hst)
    rcases (dexists_iff_exists _).mp hW with ⟨q'', hq⟩
    exact ⟨q'', dand_iff_and.mp hq⟩
  · intro h V M S A Q B P R sim radius hAbs K hCR s hs t hst
    rcases (dexists_iff_exists _).mp hs with ⟨q', hq⟩
    have ⟨hKq, hNr⟩ := dand_iff_and.mp hq
    have hAbsL : ∀ {r : V}, (scaleToLean M).le r radius → (scaleToLean M).le (vsToLean sim).gain r radius :=
      fun {r} hr => by rw [← vsToLean_gain_eq sim]; exact hAbs r hr
    have hL := h (vsToLean sim) hAbsL
      (fun u hu v huv => hCR u hu v ((procStepRel_iff_to R u v).mpr huv))
      s ⟨q', hKq, (vsToLean_near_iff sim s q' radius).mp hNr⟩ t ((procStepRel_iff_to P s t).mp hst)
    rcases hL with ⟨q'', hKq'', hNr'⟩
    exact DaoliKernelExport.Exists.mk q'' (dand_iff_and.mpr ⟨hKq'', (vsToLean_near_iff sim t q'' radius).mpr hNr'⟩)

-- 31. VSimulation.absorbing_radius_transfer
def vSimulation_absorbing_radius_transfer_wen_stmt : Prop :=
  ∀ {V : Type u} (M : DaoliKernelExport.OrderedScale V)
    {S : Type v} {A : Type w} {Q : Type z} {B : Type q}
    {P : DaoliKernelExport.Process S A} {R : DaoliKernelExport.Process Q B}
    (sim : DaoliKernelExport.VSimulation V M S A Q B P R) {radius : V},
    (∀ r : V, OS_le V M r radius → OS_le V M (DaoliKernelExport.VS_gain V M S A Q B P R sim r) radius) →
    ∀ {guardS : S → Prop} {guardQ : Q → Prop},
      (∀ (s : S) (q' : Q), guardQ q' → DaoliKernelExport.VS_near V M S A Q B P R sim s q' radius → guardS s) →
      ∀ {s : S} {q' : Q} {r₀ : V},
        DaoliKernelExport.Gfp Q (DaoliKernelExport.guardBoxOp Q (DaoliKernelExport.procStepRel Q B R) guardQ) q' →
        DaoliKernelExport.VS_near V M S A Q B P R sim s q' r₀ →
        OS_le V M r₀ radius →
        DAnd (DaoliKernelExport.Gfp S (DaoliKernelExport.guardBoxOp S (DaoliKernelExport.procStepRel S A P) guardS) s)
          (∀ s' : S, DaoliKernelExport.Exists (DaoliKernelExport.List A) (fun as => DaoliKernelExport.Trace S A P s as s') → guardS s')

def vSimulation_absorbing_radius_transfer_becoming_stmt : Prop :=
  ∀ {V : Type u} {M : Becoming.Kernel.DissipativeOpen.OrderedScale V}
    {S : Type v} {A : Type w} {Q : Type z} {B : Type q}
    {P : Generative.Process S A} {R : Generative.Process Q B}
    (sim : Becoming.Kernel.Enriched.VSimulation M P R) {radius : V},
    (∀ {r : V}, M.le r radius → M.le (sim.gain r) radius) →
    ∀ {guardS : S → Prop} {guardQ : Q → Prop},
      (∀ s q, guardQ q → sim.near s q radius → guardS s) →
      ∀ {s : S} {q : Q} {r₀ : V},
        Becoming.Kernel.Modal.Gfp (Becoming.Kernel.Modal.guardBoxOp (Becoming.Kernel.Modal.procStepRel R) guardQ) q →
        sim.near s q r₀ → M.le r₀ radius →
        Becoming.Kernel.Modal.Gfp (Becoming.Kernel.Modal.guardBoxOp (Becoming.Kernel.Modal.procStepRel P) guardS) s ∧
        (∀ s', (∃ as, Generative.Trace P s as s') → guardS s')

theorem vSimulation_absorbing_radius_transfer_wen_witness :
    vSimulation_absorbing_radius_transfer_wen_stmt.{u, v, w, z, q} :=
  fun M {_ _ _ _ _ _} sim {_} hAbs {_ _} hGT {_ _ _} hq hNear hr₀ =>
    DaoliKernelExport.VSimulation.absorbing_radius_transfer _ M _ _ _ _ _ _ sim _ hAbs _ _ hGT _ _ _ hq hNear hr₀

theorem vSimulation_absorbing_radius_transfer_becoming_witness :
    vSimulation_absorbing_radius_transfer_becoming_stmt.{u, v, w, z, q} :=
  fun {_ _ _ _ _ _ _ _} sim {_} hAbs {_ _} hGT {_ _ _} hq hNear hr₀ =>
    Becoming.Kernel.Enriched.VSimulation.absorbing_radius_transfer sim hAbs hGT hq hNear hr₀

theorem vSimulation_absorbing_radius_transfer_equiv :
    vSimulation_absorbing_radius_transfer_wen_stmt.{u, v, w, z, q} ↔
    vSimulation_absorbing_radius_transfer_becoming_stmt.{u, v, w, z, q} := by
  constructor
  · intro h V M S A Q B P R sim radius hAbs guardS guardQ hGT s q' r₀ hq hNear hr₀
    have hW := h (scaleToWen M) (vsToWen sim) (fun r => hAbs) hGT
      ((gfp_guardBox_iff (procStepRel_iff_from R) guardQ q').mpr hq) hNear hr₀
    have ⟨hGfp, hAll⟩ := dand_iff_and.mp hW
    refine ⟨(gfp_guardBox_iff (procStepRel_iff_from P) guardS s).mp hGfp, ?_⟩
    intro s' ⟨as, hTr⟩
    exact hAll s' (DaoliKernelExport.Exists.mk (leanToList as) (dtrace_of_trace hTr))
  · intro h V M S A Q B P R sim radius hAbs guardS guardQ hGT s q' r₀ hq hNear hr₀
    have hAbsL : ∀ {r : V}, (scaleToLean M).le r radius → (scaleToLean M).le ((vsToLean sim).gain r) radius :=
      fun {r} hr => by rw [← vsToLean_gain_eq sim]; exact hAbs r hr
    have hGTL : ∀ s0 q0, guardQ q0 → (vsToLean sim).near s0 q0 radius → guardS s0 :=
      fun s0 q0 hq0 hn0 => hGT s0 q0 hq0 ((vsToLean_near_iff sim s0 q0 radius).mpr hn0)
    have hL := h (vsToLean sim) hAbsL hGTL
      ((gfp_guardBox_iff (procStepRel_iff_to R) guardQ q').mp hq)
      ((vsToLean_near_iff sim s q' r₀).mp hNear) hr₀
    refine dand_iff_and.mpr ⟨(gfp_guardBox_iff (procStepRel_iff_to P) guardS s).mpr hL.1, ?_⟩
    intro s' hR
    rcases (dexists_iff_exists _).mp hR with ⟨as, hTr⟩
    exact hL.2 s' ⟨listToLean as, trace_of_dtrace hTr⟩

-- ============================================================================
-- 4. Axiom Hygiene Audit Checks
-- ============================================================================

#print axioms iterMap_succ_apply_equiv
#print axioms iterMap_mono_equiv
#print axioms iterMap_le_of_absorb_equiv
#print axioms dpi_scale_id_equiv
#print axioms dpi_scale_comp_equiv
#print axioms dpi_scale_iter_equiv
#print axioms total_refutes_crossed_relations_equiv
#print axioms total_safe_iff_nested_equiv
#print axioms monotone_scalar_collapse_equiv
#print axioms monotone_aggregator_clone_dominates_equiv
#print axioms witnessed_rank_steady_or_grown_equiv
#print axioms witnessed_rank_stabilizes_equiv
#print axioms monotone_chain_stabilizes_within_equiv
#print axioms brc_stabilizes_within_slack_equiv
#print axioms brc_stabilizes_equiv
#print axioms brc_stabilizes_pred_equiv
#print axioms brc_strict_ascent_lower_bound_equiv
#print axioms brc_strict_ascent_length_le_equiv
#print axioms antitone_le_zero_equiv
#print axioms antitone_chain_stabilizes_equiv
#print axioms contractiveSublevel_closed_equiv
#print axioms contractiveSublevel_postFixed_equiv
#print axioms contractiveSublevel_certifies_gfp_equiv
#print axioms scaleTube_closed_equiv
#print axioms scaleTube_certifies_gfp_equiv
#print axioms scaleTube_iter_stays_in_tube_equiv
#print axioms scaleTube_iter_viable_equiv
#print axioms vSimulation_trace_sim_equiv
#print axioms vSimulation_absorb_step_equiv
#print axioms vSimulation_absorbing_closed_equiv
#print axioms vSimulation_absorbing_radius_transfer_equiv

end WenEquivalence.Enriched
