import OpenOntology.Core
import Becoming.Laws
import Becoming.ProjectedLaws
import Becoming.Refinement

/-!
# Endogenous Scale Condensation & Downward Emergence (`OpenOntology.ScaleCondensation`)

AI-written (Deep-Water Track A `#23 OpenOntology`, 28 November 2026). Pure `0`-authored-axiom `L1`
module compiled without Mathlib (`0` authored axioms across every authored declaration —
compiler-generated `*.injEq` helpers on `propext` are audited separately and unused by authored
declarations — `0` `Classical.choice`, `0` `Quot.sound`, `0` `funext`, `0` `sorry`, `0` `admit`,
`0` `native_decide`, `0` warnings, `0` market-word declaration names).

Formalizes endogenous equivalence-class condensation (`MacroBlock`), endogenous behavioral
congruence synthesis (`microSignatureEq` / `behavRefineEq`), deterministic and relational macro
entity formation, reserve-coupled multi-scale loops (`Micro → MacroBlock → OntologyStage → OpenChain`),
all-partition uniqueness on `dom4`, and three sharp condensation failure walls:
1. **Zero-authored-axiom endogenous equivalence-class quotient (`MacroBlock`):** `BoolEquiv`,
   `relOfBool`, `boolEquiv_is_grammar_class`, `canonRep`, `canonRep_spec`, `canonRep_eq_iff`,
   `canonRep_idem`, `MacroBlock`, `MacroBlock.ext`, `condense`, `condense_eq_iff`, `condense_rep`,
   `sectionAt`, `dedupByEquiv`, `macroBlockCount`, `macroBlockCount_le_dom`,
   `macroBlockCount_lt_of_merged`, `firstMatchIdx`, `endogenousPartition`,
   `endogenousPartition_obs_eq_iff`.
2. **Endogenous behavioral congruence synthesis & grammar core join:** `microSignatureEq`,
   `behavRefineEq`, `behavRefineEq_equiv`, `behavRefineEq_stabilized_congruent`,
   `contextEq_core_is_coarsest_lumpable_class`, `w1_endogenous_derives_eqLeft`, and
   `contextEq_core_matches_macroBlock` (directly unifying `Becoming.«核»`, `behavRefineEq`, and
   `MacroBlock`).
3. **Endogenous macro entity formation (deterministic & relational):** `MicroCongruent`, `macroNext`,
   `condense_commutes_macroNext`, `condense_trace_commutes`, `macro_det_kernel_iff_micro_kernel`,
   `MicroConstant`, `condensedProcess`, `condensedProcess_trace_iff`, `condensedProcess_kernel_iff`.
4. **Downward emergence & reserve-coupled multi-scale loop:** `condensedStage`,
   `condensationPullback`, `condensationPullbackAt`, `condensationHandoff` (with exact
   `proj_source`, additive affordability, and uniform intra-fiber headroom invariance
   `condensation_uniform_fiber_headroom`), `condensation_preserves_anchor_and_kernel`, and the
   concrete reserve-coupled 2-handoff loop `micro_condensation_then_macro_extension_chain`
   (`4 → 2 → 3` states, reserves `6 → 3 → 3`).
5. **Three sharp condensation failure walls & ALL-15-partition uniqueness:**
   - Wall 1 (`broken_fiber_destroys_condensation`),
   - Wall 2 (`unanchored_condensation_allows_wireheading` & `anchored_condensation_rejects_wireheading`),
   - Wall 3 (`condensation_two_wall_necessity_cone`, Witness W1 — sharp `R_max = 3`, genuine
     reserve-updating `microConeStage` exhaustion + `overCoarseStage` policy failure + eternal
     `macroConeStage` `Viability.Kernel` + `condensation_unique_viable_partition_of_dom4` proving
     uniqueness across ALL partitions of `dom4`).

What is not shown: whether an empirical micro-system satisfies `MicroCongruent` or `MicroConstant`
(`AGENTS.md` Rule 2). No ethical premise or ranking occurs.
-/

namespace OpenOntology.ScaleCondensation

open Becoming Generative OpenOntology

universe u v

/-! ## Part 1: Zero-Authored-Axiom Endogenous Equivalence-Class Quotient (`MacroBlock`) -/

/-- Decidable equivalence relation represented as a boolean predicate `eqB : S → S → Bool`. -/
structure BoolEquiv {S : Type} (eqB : S → S → Bool) : Prop where
  refl : ∀ x, eqB x x = true
  symm : ∀ {x y}, eqB x y = true → eqB y x = true
  trans : ∀ {x y z}, eqB x y = true → eqB y z = true → eqB x z = true

/-- Relational view of a boolean equivalence test as a grammar relation `«际» S`. -/
def relOfBool {S : Type} (eqB : S → S → Bool) : «际» S :=
  fun x y => eqB x y = true

theorem boolEquiv_is_grammar_class {S : Type} {eqB : S → S → Bool} (hEq : BoolEquiv eqB) :
    «类» (relOfBool eqB) :=
  ⟨hEq.refl, fun h => hEq.symm h, fun h1 h2 => hEq.trans h1 h2⟩

theorem find_congr {S : Type} {p q : S → Bool} :
    ∀ {l : List S}, (∀ y, y ∈ l → p y = q y) → l.find? p = l.find? q
  | [], _ => rfl
  | a :: rest, h => by
    show (match p a with | true => some a | false => rest.find? p) =
      (match q a with | true => some a | false => rest.find? q)
    rw [h a (.head rest), find_congr (fun y hy => h y (.tail a hy))]

/-- Canonical first-in-domain representative of `x`'s `eqB`-equivalence class (zero `Quot.sound`). -/
def canonRep {S : Type} (dom : List S) (eqB : S → S → Bool) (x : S) : S :=
  match dom.find? (fun y => eqB y x) with
  | some y => y
  | none => x

theorem canonRep_spec {S : Type} {dom : List S} {eqB : S → S → Bool} (hEq : BoolEquiv eqB)
    {x : S} (hx : x ∈ dom) :
    canonRep dom eqB x ∈ dom ∧
    eqB (canonRep dom eqB x) x = true ∧
    eqB x (canonRep dom eqB x) = true := by
  unfold canonRep
  cases hF : dom.find? (fun y => eqB y x) with
  | none =>
    have hFalse := ListTests.find_none_iff.mp hF x hx
    exact Bool.noConfusion ((hEq.refl x).symm.trans hFalse)
  | some y =>
    have hyMem : y ∈ dom := ListTests.mem_of_find_some hF
    have hyEq : eqB y x = true := ListTests.find_some (p := fun y => eqB y x) hF
    exact ⟨hyMem, hyEq, hEq.symm hyEq⟩

theorem canonRep_eq_iff {S : Type} {dom : List S} {eqB : S → S → Bool} (hEq : BoolEquiv eqB)
    {x₁ x₂ : S} (hx₁ : x₁ ∈ dom) (hx₂ : x₂ ∈ dom) :
    canonRep dom eqB x₁ = canonRep dom eqB x₂ ↔ eqB x₁ x₂ = true := by
  refine ⟨fun hRep => ?_, fun h12 => ?_⟩
  · have hS1 := canonRep_spec hEq hx₁
    have hS2 := canonRep_spec hEq hx₂
    exact hEq.trans hS1.2.2 (hRep ▸ hS2.2.1)
  · have hPred : ∀ y, y ∈ dom → eqB y x₁ = eqB y x₂ := fun y _ =>
      bool_eq_of_iff ⟨fun h => hEq.trans h h12, fun h => hEq.trans h (hEq.symm h12)⟩
    have hFind : dom.find? (fun y => eqB y x₁) = dom.find? (fun y => eqB y x₂) :=
      find_congr hPred
    unfold canonRep
    cases hF1 : dom.find? (fun y => eqB y x₁) with
    | none =>
      have hFalse := ListTests.find_none_iff.mp hF1 x₁ hx₁
      exact Bool.noConfusion ((hEq.refl x₁).symm.trans hFalse)
    | some y =>
      have hF2 : dom.find? (fun y => eqB y x₂) = some y := hFind.symm.trans hF1
      rw [hF2]

theorem canonRep_idem {S : Type} {dom : List S} {eqB : S → S → Bool} (hEq : BoolEquiv eqB)
    {x : S} (hx : x ∈ dom) :
    canonRep dom eqB (canonRep dom eqB x) = canonRep dom eqB x :=
  have hS := canonRep_spec hEq hx
  (canonRep_eq_iff hEq hS.1 hx).mpr hS.2.1

/-- Zero-authored-axiom endogenous quotient carrier: canonical `eqB`-class representatives in `dom`. -/
structure MacroBlock {S : Type} (dom : List S) (eqB : S → S → Bool) : Type where
  rep : S
  mem_dom : rep ∈ dom
  is_canon : canonRep dom eqB rep = rep

theorem MacroBlock.ext {S : Type} {dom : List S} {eqB : S → S → Bool}
    {b₁ b₂ : MacroBlock dom eqB} (h : b₁.rep = b₂.rep) : b₁ = b₂ := by
  cases b₁ with
  | mk r₁ m₁ c₁ =>
    cases b₂ with
    | mk r₂ m₂ c₂ =>
      change r₁ = r₂ at h
      subst h
      rfl

/-- Condense a single domain element `x ∈ dom` to its endogenous `MacroBlock`. -/
def condenseOn {S : Type} (dom : List S) (eqB : S → S → Bool) (hEq : BoolEquiv eqB)
    (x : S) (hx : x ∈ dom) : MacroBlock dom eqB :=
  ⟨canonRep dom eqB x, (canonRep_spec hEq hx).1, canonRep_idem hEq hx⟩

/-- Total condensation map `S → MacroBlock dom eqB` over a covered carrier `∀ x, x ∈ dom`. -/
def condense {S : Type} (dom : List S) (eqB : S → S → Bool) (hEq : BoolEquiv eqB)
    (hCover : ∀ x, x ∈ dom) (x : S) : MacroBlock dom eqB :=
  condenseOn dom eqB hEq x (hCover x)

theorem condense_eq_iff {S : Type} (dom : List S) (eqB : S → S → Bool) (hEq : BoolEquiv eqB)
    (hCover : ∀ x, x ∈ dom) (x y : S) :
    condense dom eqB hEq hCover x = condense dom eqB hEq hCover y ↔ eqB x y = true :=
  ⟨fun h => (canonRep_eq_iff hEq (hCover x) (hCover y)).mp (congrArg MacroBlock.rep h),
   fun h => MacroBlock.ext ((canonRep_eq_iff hEq (hCover x) (hCover y)).mpr h)⟩

theorem condense_rep {S : Type} (dom : List S) (eqB : S → S → Bool) (hEq : BoolEquiv eqB)
    (hCover : ∀ x, x ∈ dom) (b : MacroBlock dom eqB) :
    condense dom eqB hEq hCover b.rep = b :=
  MacroBlock.ext b.is_canon

theorem condense_rep_equiv {S : Type} (dom : List S) (eqB : S → S → Bool) (hEq : BoolEquiv eqB)
    (hCover : ∀ x, x ∈ dom) (x : S) :
    eqB x (condense dom eqB hEq hCover x).rep = true :=
  (canonRep_spec hEq (hCover x)).2.2

/-- Faithful right-inverse section of `condense` pinned to map `condense s₁` directly to `s₁`
(so `proj_source` holds for every micro state `s₁`, canonical or non-canonical). -/
def sectionAt {S : Type} (dom : List S) (eqB : S → S → Bool) (s₁ : S)
    (b : MacroBlock dom eqB) : S :=
  if eqB b.rep s₁ then s₁ else b.rep

theorem sectionAt_condense {S : Type} (dom : List S) (eqB : S → S → Bool) (hEq : BoolEquiv eqB)
    (hCover : ∀ x, x ∈ dom) (s₁ : S) :
    sectionAt dom eqB s₁ (condense dom eqB hEq hCover s₁) = s₁ := by
  unfold sectionAt
  have hT : eqB (condense dom eqB hEq hCover s₁).rep s₁ = true :=
    (canonRep_spec hEq (hCover s₁)).2.1
  rw [hT, if_pos rfl]

theorem sectionAt_equiv_rep {S : Type} (dom : List S) (eqB : S → S → Bool) (hEq : BoolEquiv eqB)
    (s₁ : S) (b : MacroBlock dom eqB) :
    eqB (sectionAt dom eqB s₁ b) b.rep = true := by
  unfold sectionAt
  cases hT : eqB b.rep s₁ with
  | true =>
    rw [if_pos rfl]
    exact hEq.symm hT
  | false =>
    rw [if_neg (fun ht => Bool.noConfusion ht)]
    exact hEq.refl b.rep

theorem condense_sectionAt {S : Type} (dom : List S) (eqB : S → S → Bool) (hEq : BoolEquiv eqB)
    (hCover : ∀ x, x ∈ dom) (s₁ : S) (b : MacroBlock dom eqB) :
    condense dom eqB hEq hCover (sectionAt dom eqB s₁ b) = b :=
  ((condense_eq_iff dom eqB hEq hCover _ _).mpr (sectionAt_equiv_rep dom eqB hEq s₁ b)).trans
    (condense_rep dom eqB hEq hCover b)

/-- Boolean test checking whether some element of `l` is `eqB`-equivalent to `x`. -/
def hasEquiv {S : Type} (eqB : S → S → Bool) (x : S) : List S → Bool
  | [] => false
  | y :: ys => eqB x y || hasEquiv eqB x ys

theorem hasEquiv_true_iff {S : Type} {eqB : S → S → Bool} {x : S} :
    ∀ {l : List S}, hasEquiv eqB x l = true ↔ ∃ y, y ∈ l ∧ eqB x y = true
  | [] => ⟨fun h => Bool.noConfusion h, fun ⟨_, hy, _⟩ => absurd hy ListTests.not_mem_nil⟩
  | y :: ys => by
    unfold hasEquiv
    exact ListTests.or_true_iff.trans
      ⟨fun h => h.elim (fun he => ⟨y, .head ys, he⟩)
         (fun hr => match hasEquiv_true_iff.mp hr with | ⟨z, hz, he⟩ => ⟨z, .tail y hz, he⟩),
       fun ⟨z, hz, he⟩ => (ListTests.mem_cons_iff.mp hz).elim
         (fun hzy => .inl (hzy ▸ he))
         (fun hzs => .inr (hasEquiv_true_iff.mpr ⟨z, hzs, he⟩))⟩

/-- Deduplicate a domain list modulo `eqB`. -/
def dedupByEquiv {S : Type} (eqB : S → S → Bool) : List S → List S
  | [] => []
  | x :: xs => if hasEquiv eqB x xs then dedupByEquiv eqB xs else x :: dedupByEquiv eqB xs

/-- Exact number of emergent `eqB`-equivalence classes in `dom`. -/
def macroBlockCount {S : Type} (dom : List S) (eqB : S → S → Bool) : Nat :=
  (dedupByEquiv eqB dom).length

theorem macroBlockCount_le_dom {S : Type} (eqB : S → S → Bool) :
    ∀ dom : List S, macroBlockCount dom eqB ≤ dom.length
  | [] => Nat.le_refl 0
  | x :: xs => by
    unfold macroBlockCount dedupByEquiv
    cases hasEquiv eqB x xs with
    | true =>
      rw [if_pos rfl]
      exact Nat.le_trans (macroBlockCount_le_dom eqB xs) (Nat.le_succ _)
    | false =>
      rw [if_neg (fun ht => Bool.noConfusion ht)]
      exact Nat.succ_le_succ (macroBlockCount_le_dom eqB xs)

/-- Whenever two distinct elements of a duplicate-free domain are merged by `eqB`, condensation
strictly compresses cardinality: `macroBlockCount dom eqB < dom.length`. -/
theorem macroBlockCount_lt_of_merged {S : Type} {eqB : S → S → Bool} (hEq : BoolEquiv eqB) :
    ∀ {dom : List S}, Distinct dom →
      ∀ {x y : S}, x ∈ dom → y ∈ dom → x ≠ y → eqB x y = true →
      macroBlockCount dom eqB < dom.length
  | [], _, _, _, hx, _, _, _ => absurd hx ListTests.not_mem_nil
  | a :: rest, ⟨_, hDist⟩, x, y, hx, hy, hNe, hXY => by
    unfold macroBlockCount dedupByEquiv
    cases ListTests.mem_cons_iff.mp hx with
    | inl hxa =>
      cases ListTests.mem_cons_iff.mp hy with
      | inl hya => exact absurd (hxa.trans hya.symm) hNe
      | inr hyr =>
        have hHas : hasEquiv eqB a rest = true :=
          hasEquiv_true_iff.mpr ⟨y, hyr, hxa ▸ hXY⟩
        rw [hHas, if_pos rfl]
        exact Nat.lt_succ_of_le (macroBlockCount_le_dom eqB rest)
    | inr hxr =>
      cases ListTests.mem_cons_iff.mp hy with
      | inl hya =>
        have hHas : hasEquiv eqB a rest = true :=
          hasEquiv_true_iff.mpr ⟨x, hxr, hya ▸ hEq.symm hXY⟩
        rw [hHas, if_pos rfl]
        exact Nat.lt_succ_of_le (macroBlockCount_le_dom eqB rest)
      | inr hyr =>
        have ih : macroBlockCount rest eqB < rest.length :=
          macroBlockCount_lt_of_merged hEq hDist hxr hyr hNe hXY
        cases hasEquiv eqB a rest with
        | true =>
          rw [if_pos rfl]
          exact Nat.lt_trans ih (Nat.lt_succ_self _)
        | false =>
          rw [if_neg (fun ht => Bool.noConfusion ht)]
          exact Nat.succ_lt_succ ih

/-- Index of the first element in `l` that is `eqB`-equivalent to `x`. -/
def firstMatchIdx {S : Type} (eqB : S → S → Bool) (x : S) : List S → Nat
  | [] => 0
  | y :: ys => if eqB y x then 0 else firstMatchIdx eqB x ys + 1

/-- Endogenous `GenerativeViability.Partition` induced by `eqB` over `dom`. -/
def endogenousPartition {S : Type} (dom : List S) (eqB : S → S → Bool) :
    GenerativeViability.Partition S :=
  ⟨fun x => firstMatchIdx eqB x dom, macroBlockCount dom eqB⟩

theorem endogenousPartition_obs_eq_iff {S : Type} {eqB : S → S → Bool} (hEq : BoolEquiv eqB) :
    ∀ {dom : List S} {x₁ x₂ : S}, x₁ ∈ dom → x₂ ∈ dom →
      ((endogenousPartition dom eqB).obs x₁ = (endogenousPartition dom eqB).obs x₂ ↔
        eqB x₁ x₂ = true)
  | [], _, _, hx₁, _ => absurd hx₁ ListTests.not_mem_nil
  | a :: rest, x₁, x₂, hx₁, hx₂ => by
    change firstMatchIdx eqB x₁ (a :: rest) = firstMatchIdx eqB x₂ (a :: rest) ↔ eqB x₁ x₂ = true
    unfold firstMatchIdx
    cases h1 : eqB a x₁ with
    | true =>
      rw [if_pos rfl]
      cases h2 : eqB a x₂ with
      | true =>
        rw [if_pos rfl]
        exact ⟨fun _ => hEq.trans (hEq.symm h1) h2, fun _ => rfl⟩
      | false =>
        rw [if_neg (fun ht => Bool.noConfusion ht)]
        refine ⟨fun h => Nat.noConfusion h, fun h12 => ?_⟩
        exact Bool.noConfusion ((hEq.trans h1 h12).symm.trans h2)
    | false =>
      rw [if_neg (fun ht => Bool.noConfusion ht)]
      cases h2 : eqB a x₂ with
      | true =>
        rw [if_pos rfl]
        refine ⟨fun h => Nat.noConfusion h, fun h12 => ?_⟩
        exact Bool.noConfusion ((hEq.trans h2 (hEq.symm h12)).symm.trans h1)
      | false =>
        rw [if_neg (fun ht => Bool.noConfusion ht)]
        have hx₁r : x₁ ∈ rest :=
          (ListTests.mem_cons_iff.mp hx₁).elim
            (fun he => by rw [he] at h1; exact Bool.noConfusion ((hEq.refl a).symm.trans h1)) id
        have hx₂r : x₂ ∈ rest :=
          (ListTests.mem_cons_iff.mp hx₂).elim
            (fun he => by rw [he] at h2; exact Bool.noConfusion ((hEq.refl a).symm.trans h2)) id
        have ih := endogenousPartition_obs_eq_iff hEq hx₁r hx₂r
        exact ⟨fun h => ih.mp (Nat.succ.inj h), fun h => congrArg Nat.succ (ih.mpr h)⟩

/-! ## Part 2: Endogenous Behavioral Congruence Synthesis & Grammar Core Join -/

/-- **Coarsest Lumpable Core of Contextual Equivalence:** Over ANY carrier `S` and ANY fixed,
total step relation `R`, the grammar core `«核» R (ContextEq live)` is the coarsest equivalence
class (`«类»`) inside `ContextEq live` that goes alike (`«同行»`) under `R`, directly joining
`Becoming.contextEq_is_grammar_class` and `Becoming.«定后遍后则核为其内最粗同行之类»`. -/
theorem contextEq_core_is_coarsest_lumpable_class {C : Type u} {S : Type v}
    (live : C → S → Prop) (R : «际» S)
    (hFixed : «定后» R) (hTotal : ∀ x, ∃ y, R x y) :
    («类» («核» R (ContextEq live)) ∧
     «则» («核» R (ContextEq live)) (ContextEq live) ∧
     «同行» R («核» R (ContextEq live))) ∧
    ∀ E : «际» S, «类» E → «则» E (ContextEq live) → «同行» R E →
      «则» E («核» R (ContextEq live)) :=
  «定后遍后则核为其内最粗同行之类» (contextEq_is_grammar_class live) hFixed hTotal

/-- Zero-step endogenous behavioral signature equivalence: two micro states agree on their guard
bit and on step draws across every action in `acts` (no hand-supplied equivalence needed). -/
def microSignatureEq {S Act : Type} (acts : List Act)
    (guardB : S → Bool) (debitB : S → Act → Nat) (x y : S) : Bool :=
  CoreHelpers.boolEq (guardB x) (guardB y) &&
  acts.all (fun a => Nat.beq (debitB x a) (debitB y a))

theorem microSignatureEq_equiv {S Act : Type} (acts : List Act)
    (guardB : S → Bool) (debitB : S → Act → Nat) :
    BoolEquiv (microSignatureEq acts guardB debitB) where
  refl x :=
    ListTests.and_true_iff.mpr
      ⟨CoreHelpers.boolEq_refl (guardB x),
       ListTests.all_true_iff.mpr fun a _ => beq_self (debitB x a)⟩
  symm h :=
    let ⟨hg, ha⟩ := ListTests.and_true_iff.mp h
    ListTests.and_true_iff.mpr
      ⟨(CoreHelpers.boolEq_true_iff _ _).mpr ((CoreHelpers.boolEq_true_iff _ _).mp hg).symm,
       ListTests.all_true_iff.mpr fun a hMem =>
         CoreHelpers.natBeq_true_iff.mpr
           (CoreHelpers.natBeq_true_iff.mp (ListTests.all_true_iff.mp ha a hMem)).symm⟩
  trans h1 h2 :=
    let ⟨hg1, ha1⟩ := ListTests.and_true_iff.mp h1
    let ⟨hg2, ha2⟩ := ListTests.and_true_iff.mp h2
    ListTests.and_true_iff.mpr
      ⟨(CoreHelpers.boolEq_true_iff _ _).mpr
         (((CoreHelpers.boolEq_true_iff _ _).mp hg1).trans ((CoreHelpers.boolEq_true_iff _ _).mp hg2)),
       ListTests.all_true_iff.mpr fun a hMem =>
         CoreHelpers.natBeq_true_iff.mpr
           ((CoreHelpers.natBeq_true_iff.mp (ListTests.all_true_iff.mp ha1 a hMem)).trans
            (CoreHelpers.natBeq_true_iff.mp (ListTests.all_true_iff.mp ha2 a hMem)))⟩

/-- `k`-step iterative Moore/bisimulation congruence refinement derived endogenously from micro
guards, debits, and dynamics (`next`). -/
def behavRefineEq {S Act : Type} (acts : List Act)
    (guardB : S → Bool) (debitB : S → Act → Nat) (next : S → Act → S) :
    Nat → S → S → Bool
  | 0, x, y => microSignatureEq acts guardB debitB x y
  | k + 1, x, y =>
    behavRefineEq acts guardB debitB next k x y &&
    acts.all (fun a => behavRefineEq acts guardB debitB next k (next x a) (next y a))

theorem behavRefineEq_equiv {S Act : Type} (acts : List Act)
    (guardB : S → Bool) (debitB : S → Act → Nat) (next : S → Act → S) :
    ∀ k : Nat, BoolEquiv (behavRefineEq acts guardB debitB next k)
  | 0 => microSignatureEq_equiv acts guardB debitB
  | k + 1 =>
    let ih := behavRefineEq_equiv acts guardB debitB next k
    { refl := fun x =>
        ListTests.and_true_iff.mpr
          ⟨ih.refl x, ListTests.all_true_iff.mpr fun a _ => ih.refl (next x a)⟩
      symm := fun h =>
        let ⟨h0, hNext⟩ := ListTests.and_true_iff.mp h
        ListTests.and_true_iff.mpr
          ⟨ih.symm h0, ListTests.all_true_iff.mpr fun a hMem =>
            ih.symm (ListTests.all_true_iff.mp hNext a hMem)⟩
      trans := fun h1 h2 =>
        let ⟨h10, h1Next⟩ := ListTests.and_true_iff.mp h1
        let ⟨h20, h2Next⟩ := ListTests.and_true_iff.mp h2
        ListTests.and_true_iff.mpr
          ⟨ih.trans h10 h20, ListTests.all_true_iff.mpr fun a hMem =>
            ih.trans (ListTests.all_true_iff.mp h1Next a hMem)
              (ListTests.all_true_iff.mp h2Next a hMem)⟩ }

theorem behavRefineEq_implies_signature {S Act : Type} (acts : List Act)
    (guardB : S → Bool) (debitB : S → Act → Nat) (next : S → Act → S) :
    ∀ (k : Nat) {x y : S}, behavRefineEq acts guardB debitB next k x y = true →
      guardB x = guardB y ∧ ∀ a, a ∈ acts → debitB x a = debitB y a
  | 0, _, _, h =>
    let ⟨hg, ha⟩ := ListTests.and_true_iff.mp h
    ⟨(CoreHelpers.boolEq_true_iff _ _).mp hg,
     fun a hMem => CoreHelpers.natBeq_true_iff.mp (ListTests.all_true_iff.mp ha a hMem)⟩
  | k + 1, _, _, h =>
    behavRefineEq_implies_signature acts guardB debitB next k (ListTests.and_left h)

/-! ## Part 3: Endogenous Macro Entity Formation (Deterministic & Relational) -/

/-- Deterministic micro congruence: `eqB`-equivalent states transition to `eqB`-equivalent
successors under every action. -/
def MicroCongruent {S Act : Type} (next : S → Act → S) (eqB : S → S → Bool) : Prop :=
  ∀ s t, eqB s t = true → ∀ a, eqB (next s a) (next t a) = true

/-- **Endogenous Congruence Stabilization Theorem (`behavRefineEq_stabilized_congruent`):**
Whenever iterative behavioral refinement stabilizes from step `k` to `k + 1` on `dom`, the
synthesized relation `behavRefineEq ... k` is automatically an equivalence, congruent on all
`dom` transitions across `acts` (and globally `MicroCongruent` when `dom` and `acts` cover),
and uniformly invariant on micro guards and step debits! -/
theorem behavRefineEq_stabilized_congruent {S Act : Type} (dom : List S) (acts : List Act)
    (guardB : S → Bool) (debitB : S → Act → Nat) (next : S → Act → S) (k : Nat)
    (hStab : ∀ x y, x ∈ dom → y ∈ dom →
      behavRefineEq acts guardB debitB next k x y = true →
      behavRefineEq acts guardB debitB next (k + 1) x y = true) :
    let eqB := behavRefineEq acts guardB debitB next k
    BoolEquiv eqB ∧
    (∀ x y, x ∈ dom → y ∈ dom → eqB x y = true →
      ∀ a, a ∈ acts → eqB (next x a) (next y a) = true) ∧
    (∀ x y, eqB x y = true →
      guardB x = guardB y ∧ ∀ a, a ∈ acts → debitB x a = debitB y a) ∧
    ((∀ x, x ∈ dom) → (∀ a, a ∈ acts) → MicroCongruent next eqB) := by
  let eqB := behavRefineEq acts guardB debitB next k
  have hCongDom : ∀ x y, x ∈ dom → y ∈ dom → eqB x y = true →
      ∀ a, a ∈ acts → eqB (next x a) (next y a) = true := by
    intro x y hx hy hXY a ha
    have hNext := ListTests.and_right (hStab x y hx hy hXY)
    exact ListTests.all_true_iff.mp hNext a ha
  exact ⟨behavRefineEq_equiv acts guardB debitB next k,
    hCongDom,
    fun x y hXY => behavRefineEq_implies_signature acts guardB debitB next k hXY,
    fun hCovDom hCovActs x y hXY a => hCongDom x y (hCovDom x) (hCovDom y) hXY a (hCovActs a)⟩

/-- Emergent deterministic macro transition law on `MacroBlock dom eqB`. -/
def macroNext {S Act : Type} (dom : List S) (eqB : S → S → Bool)
    (hEq : BoolEquiv eqB) (hCover : ∀ x, x ∈ dom)
    (next : S → Act → S) (b : MacroBlock dom eqB) (a : Act) : MacroBlock dom eqB :=
  condense dom eqB hEq hCover (next b.rep a)

/-- **Deterministic Macro Commutation:** Under `MicroCongruent`, `condense` commutes with
`macroNext` and is `ProjectedLaws.FibreConsistent`. -/
theorem condense_commutes_macroNext {S Act : Type} (dom : List S) (eqB : S → S → Bool)
    (hEq : BoolEquiv eqB) (hCover : ∀ x, x ∈ dom)
    (next : S → Act → S) (hCong : MicroCongruent next eqB) :
    ProjectedLaws.Commuting next (macroNext dom eqB hEq hCover next)
      (condense dom eqB hEq hCover) ∧
    ProjectedLaws.FibreConsistent next (condense dom eqB hEq hCover) := by
  have hComm : ProjectedLaws.Commuting next (macroNext dom eqB hEq hCover next)
      (condense dom eqB hEq hCover) := fun s a =>
    (condense_eq_iff dom eqB hEq hCover (next s a) (next (condense dom eqB hEq hCover s).rep a)).mpr
      (hCong s (condense dom eqB hEq hCover s).rep (condense_rep_equiv dom eqB hEq hCover s) a)
  have hFib : ProjectedLaws.FibreConsistent next (condense dom eqB hEq hCover) :=
    (ProjectedLaws.reduced_law_exists_iff next (condense dom eqB hEq hCover)
      MacroBlock.rep (condense_rep dom eqB hEq hCover)).mp ⟨_, hComm⟩
  exact ⟨hComm, hFib⟩

/-- Every micro trace projects to an exact macro trace along `condense`. -/
theorem condense_trace_commutes {S Act : Type} (dom : List S) (eqB : S → S → Bool)
    (hEq : BoolEquiv eqB) (hCover : ∀ x, x ∈ dom)
    (next : S → Act → S) (hCong : MicroCongruent next eqB)
    {s t : S} {word : List Act} (hTr : Trace (Assurance.ofMap next) s word t) :
    Trace (Assurance.ofMap (macroNext dom eqB hEq hCover next))
      (condense dom eqB hEq hCover s) word (condense dom eqB hEq hCover t) :=
  (ProjectedLaws.commuting_iff_traces.mp (condense_commutes_macroNext dom eqB hEq hCover next hCong).1)
    s word t hTr

/-- **Deterministic Macro/Micro Kernel Equivalence:** For any `eqB`-invariant guard and congruent
deterministic dynamics, macro viability on `MacroBlock` is exact iff micro viability holds. -/
theorem macro_det_kernel_iff_micro_kernel {S Act : Type} (dom : List S) (eqB : S → S → Bool)
    (hEq : BoolEquiv eqB) (hCover : ∀ x, x ∈ dom)
    (next : S → Act → S) (hCong : MicroCongruent next eqB)
    (guard : S → Prop) (hGuardResp : ∀ x y, eqB x y = true → guard x → guard y) (s : S) :
    Viability.Kernel (Assurance.ofMap (macroNext dom eqB hEq hCover next))
      (fun b => guard b.rep) (condense dom eqB hEq hCover s) ↔
    Viability.Kernel (Assurance.ofMap next) guard s := by
  refine ⟨fun hMac t ⟨w, hTr⟩ => ?_, fun hMic b' ⟨w, hTr⟩ => ?_⟩
  · have hMacTr := condense_trace_commutes dom eqB hEq hCover next hCong hTr
    have hGb : guard (condense dom eqB hEq hCover t).rep := hMac _ ⟨w, hMacTr⟩
    exact hGuardResp _ _ (hEq.symm (condense_rep_equiv dom eqB hEq hCover t)) hGb
  · let t := w.foldl next s
    have hMicTr : Trace (Assurance.ofMap next) s w t := Assurance.trace_ofMap_foldl next w s
    have hMacTr := condense_trace_commutes dom eqB hEq hCover next hCong hMicTr
    have hEqB : b' = condense dom eqB hEq hCover t :=
      Trace.determined_end (Assurance.ofMap_determined _) hTr hMacTr
    have hGt : guard t := hMic t ⟨w, hMicTr⟩
    rw [hEqB]
    exact hGuardResp t (condense dom eqB hEq hCover t).rep (condense_rep_equiv dom eqB hEq hCover t) hGt

/-- Relational micro constancy (per-action bisimulation / grammar `«有常»`). -/
def MicroConstant {S Act : Type} (P : Process S Act) (eqB : S → S → Bool) : Prop :=
  ∀ s s', eqB s s' = true → ∀ a t, P.step s a t → ∃ t', P.step s' a t' ∧ eqB t t' = true

/-- Condensed relational transition process on `MacroBlock dom eqB`. -/
def condensedProcess {S Act : Type} (dom : List S) (eqB : S → S → Bool)
    (hEq : BoolEquiv eqB) (hCover : ∀ x, x ∈ dom)
    (P : Process S Act) : Process (MacroBlock dom eqB) Act where
  step b a b' :=
    ∃ s t, condense dom eqB hEq hCover s = b ∧
      condense dom eqB hEq hCover t = b' ∧ P.step s a t

theorem condensedProcess_trace_of_micro {S Act : Type} (dom : List S) (eqB : S → S → Bool)
    (hEq : BoolEquiv eqB) (hCover : ∀ x, x ∈ dom)
    (P : Process S Act) :
    ∀ {s t : S} {w : List Act}, Trace P s w t →
      Trace (condensedProcess dom eqB hEq hCover P)
        (condense dom eqB hEq hCover s) w (condense dom eqB hEq hCover t)
  | _, _, [], .nil s => .nil (condense dom eqB hEq hCover s)
  | _, _, _ :: _, .cons hStep rest =>
    .cons ⟨_, _, rfl, rfl, hStep⟩ (condensedProcess_trace_of_micro dom eqB hEq hCover P rest)

theorem condensedProcess_trace_lift {S Act : Type} (dom : List S) (eqB : S → S → Bool)
    (hEq : BoolEquiv eqB) (hCover : ∀ x, x ∈ dom)
    (P : Process S Act) (hConst : MicroConstant P eqB) :
    ∀ {b b' : MacroBlock dom eqB} {w : List Act},
      Trace (condensedProcess dom eqB hEq hCover P) b w b' →
      ∀ s : S, condense dom eqB hEq hCover s = b →
      ∃ t : S, Trace P s w t ∧ condense dom eqB hEq hCover t = b'
  | _, _, [], .nil _, s, hcs => ⟨s, .nil s, hcs⟩
  | _, _, _ :: _, .cons ⟨s₁, t₁, hcs₁, hct₁, hStep⟩ rest, s, hcs => by
    have hEqS : eqB s₁ s = true :=
      (condense_eq_iff dom eqB hEq hCover s₁ s).mp (hcs₁.trans hcs.symm)
    obtain ⟨t, hStepS, hEqT⟩ := hConst s₁ s hEqS _ t₁ hStep
    have hct : condense dom eqB hEq hCover t = _ :=
      ((condense_eq_iff dom eqB hEq hCover t₁ t).mpr hEqT).symm.trans hct₁
    obtain ⟨tEnd, hTrRest, hEnd⟩ :=
      condensedProcess_trace_lift dom eqB hEq hCover P hConst rest t hct
    exact ⟨tEnd, .cons hStepS hTrRest, hEnd⟩

/-- **Relational Trace Condensation Biconditional:** Under `MicroConstant`, macro traces on
`condensedProcess` are exact projections of micro traces on `P`. -/
theorem condensedProcess_trace_iff {S Act : Type} (dom : List S) (eqB : S → S → Bool)
    (hEq : BoolEquiv eqB) (hCover : ∀ x, x ∈ dom)
    (P : Process S Act) (hConst : MicroConstant P eqB)
    (s : S) (w : List Act) (b' : MacroBlock dom eqB) :
    Trace (condensedProcess dom eqB hEq hCover P) (condense dom eqB hEq hCover s) w b' ↔
    ∃ t : S, Trace P s w t ∧ condense dom eqB hEq hCover t = b' :=
  ⟨fun hTr => condensedProcess_trace_lift dom eqB hEq hCover P hConst hTr s rfl,
   fun ⟨_, hTr, hEnd⟩ => hEnd ▸ condensedProcess_trace_of_micro dom eqB hEq hCover P hTr⟩

/-- **Relational Macro/Micro Kernel Equivalence:** Under `MicroConstant` and `eqB`-invariant
guard, viability kernel on `condensedProcess` holds iff micro viability kernel holds. -/
theorem condensedProcess_kernel_iff {S Act : Type} (dom : List S) (eqB : S → S → Bool)
    (hEq : BoolEquiv eqB) (hCover : ∀ x, x ∈ dom)
    (P : Process S Act) (hConst : MicroConstant P eqB)
    (guard : S → Prop) (hGuardResp : ∀ x y, eqB x y = true → guard x → guard y) (s : S) :
    Viability.Kernel (condensedProcess dom eqB hEq hCover P)
      (fun b => guard b.rep) (condense dom eqB hEq hCover s) ↔
    Viability.Kernel P guard s := by
  refine ⟨fun hMac t ⟨w, hTr⟩ => ?_, fun hMic b' ⟨w, hTr⟩ => ?_⟩
  · have hGb : guard (condense dom eqB hEq hCover t).rep :=
      hMac _ ⟨w, (condensedProcess_trace_iff dom eqB hEq hCover P hConst s w _).mpr ⟨t, hTr, rfl⟩⟩
    exact hGuardResp _ _ (hEq.symm (condense_rep_equiv dom eqB hEq hCover t)) hGb
  · obtain ⟨t, hMicTr, hEnd⟩ :=
      (condensedProcess_trace_iff dom eqB hEq hCover P hConst s w b').mp hTr
    rw [← hEnd]
    exact hGuardResp t _ (condense_rep_equiv dom eqB hEq hCover t) (hMic t ⟨w, hMicTr⟩)

/-! ## Part 4: Downward Emergence / Reserve-Coupled Multi-Scale Loop (`4 → 2 → 3`) -/

/-- Lift a condensed `MacroBlock` carrier directly into a first-class local `OntologyStage.{0}`. -/
def condensedStage (O : OntologyStage.{0}) (dom : List O.State)
    (eqB : O.State → O.State → Bool) (hEq : BoolEquiv eqB) (hCover : ∀ x, x ∈ dom)
    (macroIface : MacroBlock dom eqB → Nat) : OntologyStage.{0} where
  State := MacroBlock dom eqB
  Act := O.Act
  Obs := MacroBlock dom eqB
  Ctx := O.Ctx
  proc := condensedProcess dom eqB hEq hCover O.proc
  obs b := b
  anchorGuard b := O.anchorGuard b.rep
  localGuard b := O.localGuard b.rep
  reserve b := O.reserve b.rep
  floor b := O.floor b.rep
  ifaceDraw := macroIface
  stepDraw b a := O.stepDraw b.rep a
  live c b := O.live c b.rep
  anchor_implies_floor b h := O.anchor_implies_floor b.rep h

/-- Canonical contravariant anchor pullback via `MacroBlock.rep`. -/
def condensationPullback (O : OntologyStage.{0}) (dom : List O.State)
    (eqB : O.State → O.State → Bool) (hEq : BoolEquiv eqB) (hCover : ∀ x, x ∈ dom)
    (macroIface : MacroBlock dom eqB → Nat) :
    AnchorPullback O (condensedStage O dom eqB hEq hCover macroIface) where
  projState b := b.rep
  anchor_guard _ h := h
  anchor_floor _ := Nat.le_refl _

/-- Source-pinned contravariant anchor pullback via `sectionAt`, binding `condense s₁` back to
`s₁` directly (`proj_source`) while respecting uniform intra-fiber guard and floor invariance. -/
def condensationPullbackAt (O : OntologyStage.{0}) (dom : List O.State)
    (eqB : O.State → O.State → Bool) (hEq : BoolEquiv eqB) (hCover : ∀ x, x ∈ dom)
    (macroIface : MacroBlock dom eqB → Nat) (s₁ : O.State)
    (hAnchorResp : ∀ x y, eqB x y = true → O.anchorGuard x → O.anchorGuard y)
    (hFloorAgree : ∀ x y, eqB x y = true → O.floor x = O.floor y) :
    AnchorPullback O (condensedStage O dom eqB hEq hCover macroIface) where
  projState b := sectionAt dom eqB s₁ b
  anchor_guard b h := hAnchorResp b.rep (sectionAt dom eqB s₁ b)
    (hEq.symm (sectionAt_equiv_rep dom eqB hEq s₁ b)) h
  anchor_floor b := Nat.le_of_eq (hFloorAgree (sectionAt dom eqB s₁ b) b.rep
    (sectionAt_equiv_rep dom eqB hEq s₁ b))

/-- Admissible handoff from micro stage `O` into its emergent `condensedStage`, requiring
exact `proj_source` (via `sectionAt`), additive affordability, and uniform intra-fiber invariance
of `anchorGuard`, `localGuard`, `floor`, `reserve`, and `stepDraw` (so no condensed block can hide
an unaffordable micro state behind its canonical representative). -/
def condensationHandoff (O : OntologyStage.{0}) (dom : List O.State)
    (eqB : O.State → O.State → Bool) (hEq : BoolEquiv eqB) (hCover : ∀ x, x ∈ dom)
    (macroIface : MacroBlock dom eqB → Nat)
    (hConst : MicroConstant O.proc eqB)
    (hAnchorResp : ∀ x y, eqB x y = true → O.anchorGuard x → O.anchorGuard y)
    (hLocalResp : ∀ x y, eqB x y = true → O.localGuard x → O.localGuard y)
    (hFloorAgree : ∀ x y, eqB x y = true → O.floor x = O.floor y)
    (hResAgree : ∀ x y, x ∈ dom → y ∈ dom → eqB x y = true → O.reserve x = O.reserve y)
    (hDrawAgree : ∀ x y, x ∈ dom → y ∈ dom → eqB x y = true → ∀ a, O.stepDraw x a = O.stepDraw y a)
    (s₁ : O.State) (switchDraw : Nat)
    (hAfford : O.floor s₁ + switchDraw ≤ O.reserve s₁)
    (hRes : switchDraw + O.reserve s₁ ≤ O.reserve s₁)
    (hCone : ∃ a : O.Act,
      O.floor s₁ + O.stepDraw s₁ a + macroIface (condense dom eqB hEq hCover s₁) ≤ O.reserve s₁)
    (hKern : Viability.Kernel O.proc O.fullGuard s₁) :
    AdmissibleHandoff O (condensedStage O dom eqB hEq hCover macroIface)
      s₁ (condense dom eqB hEq hCover s₁) switchDraw where
  pullback := condensationPullbackAt O dom eqB hEq hCover macroIface s₁ hAnchorResp hFloorAgree
  proj_source := sectionAt_condense dom eqB hEq hCover s₁
  afford_switch := hAfford
  reserve_after_switch := by
    have hEqRep : eqB (condense dom eqB hEq hCover s₁).rep s₁ = true :=
      hEq.symm (condense_rep_equiv dom eqB hEq hCover s₁)
    have hResEq : O.reserve (condense dom eqB hEq hCover s₁).rep = O.reserve s₁ :=
      hResAgree (condense dom eqB hEq hCover s₁).rep s₁
        (condense dom eqB hEq hCover s₁).mem_dom (hCover s₁) hEqRep
    change switchDraw + O.reserve (condense dom eqB hEq hCover s₁).rep ≤ O.reserve s₁
    rw [hResEq]
    exact hRes
  headroom_cone := by
    obtain ⟨a, hLe⟩ := hCone
    have hEqRep : eqB (condense dom eqB hEq hCover s₁).rep s₁ = true :=
      hEq.symm (condense_rep_equiv dom eqB hEq hCover s₁)
    have hFlEq : O.floor (condense dom eqB hEq hCover s₁).rep = O.floor s₁ :=
      hFloorAgree _ _ hEqRep
    have hDrEq : O.stepDraw (condense dom eqB hEq hCover s₁).rep a = O.stepDraw s₁ a :=
      hDrawAgree _ _ (condense dom eqB hEq hCover s₁).mem_dom (hCover s₁) hEqRep a
    have hResEq : O.reserve (condense dom eqB hEq hCover s₁).rep = O.reserve s₁ :=
      hResAgree _ _ (condense dom eqB hEq hCover s₁).mem_dom (hCover s₁) hEqRep
    refine ⟨a, ?_⟩
    change O.floor (condense dom eqB hEq hCover s₁).rep +
        O.stepDraw (condense dom eqB hEq hCover s₁).rep a +
        macroIface (condense dom eqB hEq hCover s₁) ≤
      O.reserve (condense dom eqB hEq hCover s₁).rep
    rw [hFlEq, hDrEq, hResEq]
    exact hLe
  target_cert :=
    Viability.kernel_iff_certificate.mp
      ((condensedProcess_kernel_iff dom eqB hEq hCover O.proc hConst O.fullGuard
        (fun x y hXY hFull => ⟨hAnchorResp x y hXY hFull.1, hLocalResp x y hXY hFull.2⟩) s₁).mpr hKern)

/-- **Uniform Intra-Fiber Headroom Safety (`condensation_uniform_fiber_headroom`):**
Under intra-fiber invariance of `floor`, `reserve`, and `stepDraw`, the macro headroom cone at
block `b` certifies headroom simultaneously for EVERY micro state `x` inside block `b`, not merely
at its canonical representative `b.rep`. -/
theorem condensation_uniform_fiber_headroom (O : OntologyStage.{0}) (dom : List O.State)
    (eqB : O.State → O.State → Bool)
    (macroIface : MacroBlock dom eqB → Nat)
    (hFloorAgree : ∀ x y, eqB x y = true → O.floor x = O.floor y)
    (hResAgree : ∀ x y, eqB x y = true → O.reserve x = O.reserve y)
    (hDrawAgree : ∀ x y, eqB x y = true → ∀ a, O.stepDraw x a = O.stepDraw y a)
    (b : MacroBlock dom eqB)
    (hCone : ∃ a : O.Act, O.floor b.rep + O.stepDraw b.rep a + macroIface b ≤ O.reserve b.rep) :
    ∀ x : O.State, eqB x b.rep = true →
      ∃ a : O.Act, O.floor x + O.stepDraw x a + macroIface b ≤ O.reserve x := by
  intro x hEqX
  obtain ⟨a, hLe⟩ := hCone
  refine ⟨a, ?_⟩
  rw [hFloorAgree x b.rep hEqX, hDrawAgree x b.rep hEqX a, hResAgree x b.rep hEqX]
  exact hLe

/-- Extending any `OpenChain` by a `condensationHandoff` preserves eternal viability, the origin
anchor guard and floor, AND uniform headroom across every micro state inside the target block. -/
theorem condensation_preserves_anchor_and_kernel {O₀ O : OntologyStage.{0}}
    {s₀ : O₀.State} {s₁ : O.State}
    (ch : OpenChain O₀ s₀ O s₁)
    (dom : List O.State) (eqB : O.State → O.State → Bool)
    (hEq : BoolEquiv eqB) (hCover : ∀ x, x ∈ dom)
    (macroIface : MacroBlock dom eqB → Nat)
    (hConst : MicroConstant O.proc eqB)
    (hAnchorResp : ∀ x y, eqB x y = true → O.anchorGuard x → O.anchorGuard y)
    (hLocalResp : ∀ x y, eqB x y = true → O.localGuard x → O.localGuard y)
    (hFloorAgree : ∀ x y, eqB x y = true → O.floor x = O.floor y)
    (hResAgree : ∀ x y, x ∈ dom → y ∈ dom → eqB x y = true → O.reserve x = O.reserve y)
    (hDrawAgree : ∀ x y, x ∈ dom → y ∈ dom → eqB x y = true → ∀ a, O.stepDraw x a = O.stepDraw y a)
    (switchDraw : Nat)
    (hAfford : O.floor s₁ + switchDraw ≤ O.reserve s₁)
    (hRes : switchDraw + O.reserve s₁ ≤ O.reserve s₁)
    (hCone : ∃ a : O.Act,
      O.floor s₁ + O.stepDraw s₁ a + macroIface (condense dom eqB hEq hCover s₁) ≤ O.reserve s₁) :
    let h := condensationHandoff O dom eqB hEq hCover macroIface hConst hAnchorResp hLocalResp
      hFloorAgree hResAgree hDrawAgree s₁ switchDraw hAfford hRes hCone ch.currentKernel
    let ch' := OpenChain.handoff ch h
    Viability.Kernel (condensedStage O dom eqB hEq hCover macroIface).proc
      (condensedStage O dom eqB hEq hCover macroIface).fullGuard
      (condense dom eqB hEq hCover s₁) ∧
    O₀.anchorGuard (ch'.pullback.projState (condense dom eqB hEq hCover s₁)) ∧
    O₀.floor (ch'.pullback.projState (condense dom eqB hEq hCover s₁)) ≤
      (condensedStage O dom eqB hEq hCover macroIface).reserve (condense dom eqB hEq hCover s₁) ∧
    (∀ x : O.State, eqB x (condense dom eqB hEq hCover s₁).rep = true →
      ∃ a : O.Act, O.floor x + O.stepDraw x a + macroIface (condense dom eqB hEq hCover s₁) ≤
        O.reserve x) := by
  let h := condensationHandoff O dom eqB hEq hCover macroIface hConst hAnchorResp hLocalResp
    hFloorAgree hResAgree hDrawAgree s₁ switchDraw hAfford hRes hCone ch.currentKernel
  have hStep := openChain_non_sealing_next_entry ch h
  have hUnif := condensation_uniform_fiber_headroom O dom eqB macroIface hFloorAgree
    (fun x y hXY => hResAgree x y (hCover x) (hCover y) hXY)
    (fun x y hXY => hDrawAgree x y (hCover x) (hCover y) hXY)
    (condense dom eqB hEq hCover s₁) h.headroom_cone
  exact ⟨hStep.1, hStep.2.1, hStep.2.2.2, hUnif⟩

/-! ### Concrete Reserve-Coupled W1 System & 2-Handoff Multi-Scale Loop (`4 → 2 → 3`, `6 → 3 → 3`) -/

/-- Four microscopic states `(relevantBit, nuisanceBit)`. -/
def dom4 : List (Bool × Bool) :=
  [(false, false), (false, true), (true, false), (true, true)]

theorem mem_dom4 : ∀ x : Bool × Bool, x ∈ dom4
  | (false, false) => .head _
  | (false, true) => .tail _ (.head _)
  | (true, false) => .tail _ (.tail _ (.head _))
  | (true, true) => .tail _ (.tail _ (.tail _ (.head _)))

theorem dom4_distinct : Distinct dom4 :=
  ⟨fun h => by
      rcases ListTests.mem_cons_iff.mp h with h1 | h1
      · exact Bool.noConfusion (congrArg Prod.snd h1)
      · rcases ListTests.mem_cons_iff.mp h1 with h2 | h2
        · exact Bool.noConfusion (congrArg Prod.fst h2)
        · exact Bool.noConfusion (congrArg Prod.fst (ListTests.mem_singleton_iff.mp h2)),
   ⟨fun h => by
      rcases ListTests.mem_cons_iff.mp h with h1 | h1
      · exact Bool.noConfusion (congrArg Prod.fst h1)
      · exact Bool.noConfusion (congrArg Prod.fst (ListTests.mem_singleton_iff.mp h1)),
    ⟨fun h => Bool.noConfusion (congrArg Prod.snd (ListTests.mem_singleton_iff.mp h)),
     ⟨fun h => ListTests.not_mem_nil h, trivial⟩⟩⟩⟩

/-- Micro equivalence merging the nuisance second coordinate while preserving the relevant bit. -/
def eqLeft (x y : Bool × Bool) : Bool :=
  CoreHelpers.boolEq x.1 y.1

theorem eqLeft_equiv : BoolEquiv eqLeft where
  refl x := CoreHelpers.boolEq_refl x.1
  symm h := (CoreHelpers.boolEq_true_iff _ _).mpr ((CoreHelpers.boolEq_true_iff _ _).mp h).symm
  trans h1 h2 := (CoreHelpers.boolEq_true_iff _ _).mpr
    (((CoreHelpers.boolEq_true_iff _ _).mp h1).trans ((CoreHelpers.boolEq_true_iff _ _).mp h2))

/-- Micro dynamics: relevant bit toggles by `Bool.xor s a`, nuisance bit flips every step. -/
def coneNext (x : Bool × Bool) (a : Bool) : Bool × Bool :=
  (Bool.xor x.1 a, !x.2)

def coneActs : List Bool := [false, true]

def coneDebitNat (x : Bool × Bool) (a : Bool) : Nat :=
  if Bool.xor x.1 a then 6 else 1

def coneGuardB (_ : Bool × Bool) : Bool := true

theorem coneNext_congruent : MicroCongruent coneNext eqLeft := by
  intro x y hEq a
  have h1 : x.1 = y.1 := (CoreHelpers.boolEq_true_iff _ _).mp hEq
  unfold coneNext eqLeft
  rw [h1]
  exact CoreHelpers.boolEq_refl _

theorem coneNext_constant : MicroConstant (Assurance.ofMap coneNext) eqLeft := by
  intro s s' hEq a t hStep
  refine ⟨coneNext s' a, rfl, ?_⟩
  rw [hStep]
  exact coneNext_congruent s s' hEq a

/-- **Endogenous W1 Derivation (`w1_endogenous_derives_eqLeft`):**
Iterative behavioral congruence refinement (`behavRefineEq`) computes `eqLeft` AUTOMATICALLY at
`k = 0` and stabilizes at `k = 1` directly from `coneDebitNat` and `coneNext` (no hand-supplied
equivalence needed!). -/
theorem w1_endogenous_derives_eqLeft :
    (∀ x y : Bool × Bool, behavRefineEq coneActs coneGuardB coneDebitNat coneNext 0 x y = eqLeft x y) ∧
    (∀ x y : Bool × Bool, behavRefineEq coneActs coneGuardB coneDebitNat coneNext 1 x y = eqLeft x y) ∧
    MicroCongruent coneNext (behavRefineEq coneActs coneGuardB coneDebitNat coneNext 1) := by
  have h0 : ∀ x y : Bool × Bool,
      behavRefineEq coneActs coneGuardB coneDebitNat coneNext 0 x y = eqLeft x y := by
    intro ⟨x1, x2⟩ ⟨y1, y2⟩
    cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> rfl
  have h1 : ∀ x y : Bool × Bool,
      behavRefineEq coneActs coneGuardB coneDebitNat coneNext 1 x y = eqLeft x y := by
    intro ⟨x1, x2⟩ ⟨y1, y2⟩
    cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> rfl
  have hCong : MicroCongruent coneNext (behavRefineEq coneActs coneGuardB coneDebitNat coneNext 1) := by
    intro s t hEq a
    rw [h1] at hEq ⊢
    exact coneNext_congruent s t hEq a
  exact ⟨h0, h1, hCong⟩

/-- **Grammar Core Matches `MacroBlock` (`contextEq_core_matches_macroBlock`):**
On W1 under the fixed single-action step relation `w1StepRel x y := y = coneNext x false`
(matching `Becoming.«核»`'s single-relation signature; multi-action congruence over all
`coneActs = [false, true]` is verified in `w1_endogenous_derives_eqLeft`), the carrier-unrestricted
grammar core `«核»` (from `contextEq_core_is_coarsest_lumpable_class`), the endogenously synthesized
`behavRefineEq ... 1`, `relOfBool eqLeft`, and `MacroBlock` equality `condense x = condense y`
coincide pointwise! -/
theorem contextEq_core_matches_macroBlock :
    let w1Live : Bool → (Bool × Bool) → Prop := fun a x => Bool.xor x.1 a = false
    let w1StepRel : «际» (Bool × Bool) := fun x y => y = coneNext x false
    ∀ x y : Bool × Bool,
      («核» w1StepRel (ContextEq w1Live) x y ↔ relOfBool eqLeft x y) ∧
      («核» w1StepRel (ContextEq w1Live) x y ↔
        behavRefineEq coneActs coneGuardB coneDebitNat coneNext 1 x y = true) ∧
      («核» w1StepRel (ContextEq w1Live) x y ↔
        condense dom4 eqLeft eqLeft_equiv mem_dom4 x =
          condense dom4 eqLeft eqLeft_equiv mem_dom4 y) := by
  dsimp only
  let w1Live : Bool → (Bool × Bool) → Prop := fun a x => Bool.xor x.1 a = false
  let w1StepRel : «际» (Bool × Bool) := fun x y => y = coneNext x false
  have hFixed : «定后» w1StepRel := «定后之逐点».mpr fun _ _ _ h1 h2 => h1.trans h2.symm
  have hTotal : ∀ x, ∃ y, w1StepRel x y := fun x => ⟨coneNext x false, rfl⟩
  have hCore := contextEq_core_is_coarsest_lumpable_class w1Live w1StepRel hFixed hTotal
  have hCtxIff : ∀ x y : Bool × Bool, ContextEq w1Live x y ↔ relOfBool eqLeft x y := by
    intro ⟨x1, x2⟩ ⟨y1, y2⟩
    refine ⟨fun hC => ?_, fun hEq a => ?_⟩
    · have h0 := hC false
      cases x1 <;> cases y1
      · rfl
      · exact Bool.noConfusion (h0.mp rfl)
      · exact Bool.noConfusion (h0.mpr rfl)
      · rfl
    · have hFst : x1 = y1 := (CoreHelpers.boolEq_true_iff x1 y1).mp hEq
      change Bool.xor x1 a = false ↔ Bool.xor y1 a = false
      rw [hFst]
  have hAlike : «同行» w1StepRel (relOfBool eqLeft) :=
    «同行之逐点».mpr fun x x' hEq y y' hy hy' => by
      have h1 : y = coneNext x false := hy
      have h2 : y' = coneNext x' false := hy'
      rw [h1, h2]
      exact coneNext_congruent x x' hEq false
  have hLe : «则» (relOfBool eqLeft) («核» w1StepRel (ContextEq w1Live)) :=
    hCore.2 (relOfBool eqLeft) (boolEquiv_is_grammar_class eqLeft_equiv)
      (fun x y h => (hCtxIff x y).mpr h) hAlike
  intro x y
  have hCoreEq : «核» w1StepRel (ContextEq w1Live) x y ↔ relOfBool eqLeft x y :=
    ⟨fun hk => (hCtxIff x y).mp (hCore.1.2.1 x y hk), fun hr => hLe x y hr⟩
  have hBehav : relOfBool eqLeft x y ↔
      behavRefineEq coneActs coneGuardB coneDebitNat coneNext 1 x y = true := by
    rw [w1_endogenous_derives_eqLeft.2.1 x y]
    exact Iff.rfl
  exact ⟨hCoreEq,
    hCoreEq.trans hBehav,
    hCoreEq.trans (condense_eq_iff dom4 eqLeft eqLeft_equiv mem_dom4 x y).symm⟩

/-- The two emergent macro blocks of `MacroBlock dom4 eqLeft`. -/
def macroBlockFalse : MacroBlock dom4 eqLeft :=
  condense dom4 eqLeft eqLeft_equiv mem_dom4 (false, false)

def macroBlockTrue : MacroBlock dom4 eqLeft :=
  condense dom4 eqLeft eqLeft_equiv mem_dom4 (true, false)

theorem macroBlockFalse_ne_true : macroBlockFalse ≠ macroBlockTrue :=
  fun h => Bool.noConfusion (congrArg (fun b => b.rep.1) h)

/-- Exhaustive list of emergent macro blocks (`length = 2`). -/
def macroConeBlocks : List (MacroBlock dom4 eqLeft) :=
  [macroBlockFalse, macroBlockTrue]

/-- Reserve-updating step function for the scarce W1 regime (`renewal = 2`) with parameterized
interface draw `iDraw`. -/
def coneReserveStep (iDraw : Nat) (st : (Bool × Bool) × Nat) (a : Bool) : (Bool × Bool) × Nat :=
  (coneNext st.1 a, (st.2 + 2) - (coneDebitNat st.1 a + iDraw))

/-- Uncondensed 4-state micro stage under scarce W1 renewal `2` and full micro interface draw `4`:
`anchorGuard st := 1 ≤ st.2`, `localGuard st := 1 ≤ st.2`. Even on optimal action (`stepDraw = 1`),
`stepDraw + ifaceDraw = 5 > 2`, draining `(3 + 2) - 5 = 0 < 1` in 1 step! -/
def microConeStage : OntologyStage.{0} where
  State := (Bool × Bool) × Nat
  Act := Bool
  Obs := Bool × Bool
  Ctx := Bool
  proc := Assurance.ofMap (coneReserveStep 4)
  obs st := st.1
  anchorGuard st := 1 ≤ st.2
  localGuard st := 1 ≤ st.2
  reserve st := st.2
  floor _ := 1
  ifaceDraw _ := 4
  stepDraw st a := coneDebitNat st.1 a
  live a st := Bool.xor st.1.1 a = false
  anchor_implies_floor _ h := h

/-- **Uncondensed Micro Exhaustion (`microConeStage_exhausts_at_reserve_3`):**
Under `microConeStage` (`renewal = 2`, `ifaceDraw = 4`), EVERY micro state at reserve `3` crashes
to reserve `0 < 1` in 1 step under EVERY action `a : Bool` and EVERY policy `pol`, refuting
`Viability.Kernel`! -/
theorem microConeStage_exhausts_at_reserve_3 :
    (∀ x : Bool × Bool, ∀ a : Bool,
      (coneReserveStep 4 (x, 3) a).2 = 0 ∧
      ¬ microConeStage.anchorGuard (coneReserveStep 4 (x, 3) a)) ∧
    (∀ x : Bool × Bool,
      ¬ Viability.Kernel microConeStage.proc microConeStage.fullGuard (x, 3)) ∧
    (∀ (pol : (Bool × Bool) × Nat → Bool) (x : Bool × Bool),
      ¬ Viability.Kernel (detProcess (fun st => coneReserveStep 4 st (pol st)))
        microConeStage.fullGuard (x, 3)) := by
  have hDrop : ∀ x : Bool × Bool, ∀ a : Bool,
      (coneReserveStep 4 (x, 3) a).2 = 0 ∧
      ¬ microConeStage.anchorGuard (coneReserveStep 4 (x, 3) a) := by
    intro ⟨x1, x2⟩ a
    unfold coneReserveStep coneDebitNat microConeStage
    cases x1 <;> cases a <;> exact ⟨rfl, Nat.not_succ_le_zero 0⟩
  refine ⟨hDrop, fun x hK => ?_, fun pol x hK => ?_⟩
  · have hReach : Reach microConeStage.proc (x, 3) (coneReserveStep 4 (x, 3) false) :=
      Reach.of_step (a := false) rfl
    exact (hDrop x false).2 (hK _ hReach).1
  · have hReach : Reach (detProcess (fun st => coneReserveStep 4 st (pol st)))
        (x, 3) (coneReserveStep 4 (x, 3) (pol (x, 3))) :=
      Reach.of_step (a := ()) rfl
    exact (hDrop x (pol (x, 3))).2 (hK _ hReach).1

/-- Over-coarse 1-class blind stage under scarce W1 renewal `2` and `ifaceDraw = 0`:
`obs _ := ()` merges all 4 micro states, so EVERY obs-respecting (constant) policy crashes
some micro state at reserve `3` to `(3 + 2) - 6 = 0 < 1` in 1 step! -/
def overCoarseStage : OntologyStage.{0} where
  State := (Bool × Bool) × Nat
  Act := Bool
  Obs := Unit
  Ctx := Bool
  proc := Assurance.ofMap (coneReserveStep 0)
  obs _ := ()
  anchorGuard st := 1 ≤ st.2
  localGuard st := 1 ≤ st.2
  reserve st := st.2
  floor _ := 1
  ifaceDraw _ := 0
  stepDraw st a := coneDebitNat st.1 a
  live a st := Bool.xor st.1.1 a = false
  anchor_implies_floor _ h := h

/-- **Over-Coarse Blindness Failure (`overCoarseStage_blind_policy_fails`):**
For EVERY obs-respecting policy `pol` on `overCoarseStage`, there exists `x ∈ dom4` whose
1-step successor drops from reserve `3` to `0 < 1`, failing `anchorGuard` and `Viability.Kernel`. -/
theorem overCoarseStage_blind_policy_fails
    (pol : overCoarseStage.State → Bool)
    (hResp : PolicyRespects (fun s t => overCoarseStage.obs s = overCoarseStage.obs t) pol) :
    ∃ x : Bool × Bool, x ∈ dom4 ∧
      (coneReserveStep 0 (x, 3) (pol (x, 3))).2 = 0 ∧
      ¬ overCoarseStage.anchorGuard (coneReserveStep 0 (x, 3) (pol (x, 3))) ∧
      ¬ Viability.Kernel (detProcess (fun st => coneReserveStep 0 st (pol st)))
        overCoarseStage.fullGuard (x, 3) := by
  let a0 := pol ((false, false), 3)
  cases ha : a0 with
  | false =>
    have hPol : pol ((true, false), 3) = false :=
      (hResp ((false, false), 3) ((true, false), 3) rfl).symm.trans ha
    refine ⟨(true, false), mem_dom4 (true, false), ?_, ?_, ?_⟩
    · rw [hPol]; rfl
    · rw [hPol]; exact Nat.not_succ_le_zero 0
    · intro hK
      have hReach : Reach (detProcess (fun st => coneReserveStep 0 st (pol st)))
          ((true, false), 3) (coneReserveStep 0 ((true, false), 3) (pol ((true, false), 3))) :=
        Reach.of_step (a := ()) rfl
      have hG := (hK _ hReach).1
      rw [hPol] at hG
      exact Nat.not_succ_le_zero 0 hG
  | true =>
    have hPol : pol ((false, false), 3) = true := ha
    refine ⟨(false, false), mem_dom4 (false, false), ?_, ?_, ?_⟩
    · rw [hPol]; rfl
    · rw [hPol]; exact Nat.not_succ_le_zero 0
    · intro hK
      have hReach : Reach (detProcess (fun st => coneReserveStep 0 st (pol st)))
          ((false, false), 3) (coneReserveStep 0 ((false, false), 3) (pol ((false, false), 3))) :=
        Reach.of_step (a := ()) rfl
      have hG := (hK _ hReach).1
      rw [hPol] at hG
      exact Nat.not_succ_le_zero 0 hG

/-- Reserve-updating macro step on `MacroBlock dom4 eqLeft × Nat` (`renewal = 2`, `ifaceDraw = 1`):
matching action `a = b.rep.1` incurs `stepDraw = 1, ifaceDraw = 1` so `res ↦ (res + 2) - 2 = res`;
mismatched action incurs `6 + 1 = 7`, crashing `(3 + 2) - 7 = 0 < 1`! -/
def macroConeStep (st : MacroBlock dom4 eqLeft × Nat) (a : Bool) : MacroBlock dom4 eqLeft × Nat :=
  (macroNext dom4 eqLeft eqLeft_equiv mem_dom4 coneNext st.1 a,
   (st.2 + 2) - (coneDebitNat st.1.rep a + 1))

/-- Emergent 2-block condensed macro stage under scarce W1 renewal `2` and `ifaceDraw = 1`,
with genuine reserve-coupled state `MacroBlock dom4 eqLeft × Nat`, non-trivial guards
`anchorGuard st := 1 ≤ st.2` and `localGuard st := 1 ≤ st.2`, and closed-loop `obs`-matching
controller (`a = st.1.rep.1`, reading `obs st = st.1`). -/
def macroConeStage : OntologyStage.{0} where
  State := MacroBlock dom4 eqLeft × Nat
  Act := Bool
  Obs := MacroBlock dom4 eqLeft
  Ctx := Bool
  proc := ⟨fun st a st' => a = st.1.rep.1 ∧ st' = macroConeStep st a⟩
  obs st := st.1
  anchorGuard st := 1 ≤ st.2
  localGuard st := 1 ≤ st.2
  reserve st := st.2
  floor _ := 1
  ifaceDraw _ := 1
  stepDraw st a := coneDebitNat st.1.rep a
  live a st := Bool.xor st.1.rep.1 a = false
  anchor_implies_floor _ h := h

/-- Constructive eternal viability kernel of `macroConeStage` derived via
`headroom_renewal_derives_certificate` at ANY reserve `3 ≤ st.2` (sharp tightness `1 + 1 + 1 = 3`)! -/
theorem macroConeStage_kernel_of_reserve (st : macroConeStage.State) (hRes : 3 ≤ st.2) :
    Viability.Kernel macroConeStage.proc macroConeStage.fullGuard st := by
  have hXorSelf : ∀ b : Bool, Bool.xor b b = false := fun b => by cases b <;> rfl
  have hDer := headroom_renewal_derives_certificate macroConeStage (fun _ _ => 2)
    (fun _ hFl => ⟨hFl, hFl⟩)
    (fun s a s' ⟨hAct, hStepEq⟩ => by
      have hDr1 : macroConeStage.stepDraw s a = 1 := by
        change (if Bool.xor s.1.rep.1 a then 6 else 1) = 1
        rw [hAct, hXorSelf, if_neg (fun ht => Bool.noConfusion ht)]
      refine ⟨Nat.le_refl 1, Nat.le_refl 1, ?_, ?_, s'.1.rep.1, ?_, fun a₀ => ?_⟩
      · change macroConeStage.stepDraw s a + 1 ≤ 2
        rw [hDr1]
        exact Nat.le_refl 2
      · change s'.2 = (s.2 + 2) - (macroConeStage.stepDraw s a + 1)
        rw [hStepEq]
        rfl
      · change (if Bool.xor s'.1.rep.1 s'.1.rep.1 then 6 else 1) ≤ macroConeStage.stepDraw s a
        rw [hXorSelf, if_neg (fun ht => Bool.noConfusion ht), hDr1]
        exact Nat.le_refl 1
      · rw [hDr1]
        change 1 ≤ if Bool.xor s.1.rep.1 a₀ then 6 else 1
        cases Bool.xor s.1.rep.1 a₀ with
        | false => exact Nat.le_refl 1
        | true => exact Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ 1)))) )
  refine hDer.2 st ⟨st.1.rep.1, ?_⟩
  change 1 + (if Bool.xor st.1.rep.1 st.1.rep.1 then 6 else 1) + 1 ≤ st.2
  rw [hXorSelf, if_neg (fun ht => Bool.noConfusion ht)]
  exact hRes

/-- Reserve-preserving condensation projection from W1's micro state `(x, r)` to the emergent
macro state `(condense x, r)` on `macroConeStage`. -/
def condensePair (st : (Bool × Bool) × Nat) : MacroBlock dom4 eqLeft × Nat :=
  (condense dom4 eqLeft eqLeft_equiv mem_dom4 st.1, st.2)

/-- W1 micro closed-loop process operating at condensed interface draw (`ifaceDraw = 1`,
`renewal = 2`) under the condensed `obs`-respecting action rule `a = st.1.1`. -/
def microConeCondensedProc : Process ((Bool × Bool) × Nat) Bool where
  step st a st' := a = st.1.1 ∧ st' = coneReserveStep 1 st a

/-- **Concrete Reserve-Coupled Micro-to-Macro Commutation (`w1_micro_closedLoop_commutes_with_macroConeStage`):**
`condensePair` commutes step-for-step between W1's reserve-coupled closed-loop micro dynamics
`microConeCondensedProc` (`ifaceDraw = 1`, `renewal = 2`) and `macroConeStage.proc`, with exact
forward projection and backward step lifting. -/
theorem w1_micro_closedLoop_commutes_with_macroConeStage :
    (∀ (st : (Bool × Bool) × Nat) (a : Bool),
      condensePair (coneReserveStep 1 st a) = macroConeStep (condensePair st) a) ∧
    (∀ (st : (Bool × Bool) × Nat) (a : Bool) (st' : (Bool × Bool) × Nat),
      microConeCondensedProc.step st a st' →
      macroConeStage.proc.step (condensePair st) a (condensePair st')) ∧
    (∀ (st : (Bool × Bool) × Nat) (a : Bool) (b' : macroConeStage.State),
      macroConeStage.proc.step (condensePair st) a b' →
      ∃ st' : (Bool × Bool) × Nat,
        microConeCondensedProc.step st a st' ∧ condensePair st' = b') := by
  have hRepFst : ∀ x : Bool × Bool,
      (condense dom4 eqLeft eqLeft_equiv mem_dom4 x).rep.1 = x.1 := fun x =>
    ((CoreHelpers.boolEq_true_iff _ _).mp (condense_rep_equiv dom4 eqLeft eqLeft_equiv mem_dom4 x)).symm
  have hDebitEq : ∀ (x : Bool × Bool) (a : Bool),
      coneDebitNat (condense dom4 eqLeft eqLeft_equiv mem_dom4 x).rep a = coneDebitNat x a := by
    intro x a
    unfold coneDebitNat
    rw [hRepFst x]
  have hCommNext : ∀ (x : Bool × Bool) (a : Bool),
      condense dom4 eqLeft eqLeft_equiv mem_dom4 (coneNext x a) =
        macroNext dom4 eqLeft eqLeft_equiv mem_dom4 coneNext
          (condense dom4 eqLeft eqLeft_equiv mem_dom4 x) a :=
    (condense_commutes_macroNext dom4 eqLeft eqLeft_equiv mem_dom4 coneNext coneNext_congruent).1
  have hMapComm : ∀ (st : (Bool × Bool) × Nat) (a : Bool),
      condensePair (coneReserveStep 1 st a) = macroConeStep (condensePair st) a := by
    intro ⟨x, r⟩ a
    unfold condensePair coneReserveStep macroConeStep
    dsimp only
    rw [hCommNext x a, hDebitEq x a]
  refine ⟨hMapComm, ?_, ?_⟩
  · intro st a st' ⟨hAct, hStepEq⟩
    refine ⟨hAct.trans (hRepFst st.1).symm, ?_⟩
    rw [hStepEq, hMapComm st a]
  · intro st a b' ⟨hAct, hStepEq⟩
    refine ⟨coneReserveStep 1 st a, ⟨hAct.trans (hRepFst st.1), rfl⟩, ?_⟩
    rw [hMapComm st a, hStepEq]

/-- **Concrete Reserve-Coupled Condensation Kernel Lift (`w1_macro_kernel_lifts_to_micro_closedLoop`):**
Applies the condensation-kernel equivalence concretely to W1's reserve-coupled micro dynamics:
1. For EVERY `(x, r)`, `macroConeStage`'s eternal `Viability.Kernel` at `(condense x, r)` holds
   iff `microConeCondensedProc`'s eternal `Viability.Kernel` holds at `(x, r)`,
2. For EVERY `x ∈ dom4` and `3 ≤ r`, eternal micro `Viability.Kernel` lifts directly from
   `macroConeStage_kernel_of_reserve` (in particular at the sharp boundary `r = 3`). -/
theorem w1_macro_kernel_lifts_to_micro_closedLoop :
    (∀ (x : Bool × Bool) (r : Nat),
      Viability.Kernel macroConeStage.proc macroConeStage.fullGuard
        (condense dom4 eqLeft eqLeft_equiv mem_dom4 x, r) ↔
      Viability.Kernel microConeCondensedProc (fun st => 1 ≤ st.2 ∧ 1 ≤ st.2) (x, r)) ∧
    (∀ (x : Bool × Bool) (r : Nat), x ∈ dom4 → 3 ≤ r →
      Viability.Kernel microConeCondensedProc (fun st => 1 ≤ st.2 ∧ 1 ≤ st.2) (x, r)) ∧
    (∀ (x : Bool × Bool), x ∈ dom4 →
      Viability.Kernel microConeCondensedProc (fun st => 1 ≤ st.2 ∧ 1 ≤ st.2) (x, 3)) := by
  have hTraceFwd : ∀ {st st' : (Bool × Bool) × Nat} {w : List Bool},
      Trace microConeCondensedProc st w st' →
      Trace macroConeStage.proc (condensePair st) w (condensePair st') := by
    intro st st' w hTr
    induction hTr with
    | nil _ => exact .nil _
    | cons hStep _ ih =>
      exact .cons (w1_micro_closedLoop_commutes_with_macroConeStage.2.1 _ _ _ hStep) ih
  have hTraceLift : ∀ {b b' : macroConeStage.State} {w : List Bool},
      Trace macroConeStage.proc b w b' →
      ∀ st : (Bool × Bool) × Nat, condensePair st = b →
      ∃ st' : (Bool × Bool) × Nat,
        Trace microConeCondensedProc st w st' ∧ condensePair st' = b' := by
    intro b b' w hTr
    induction hTr with
    | nil _ =>
      intro st hEq
      exact ⟨st, .nil _, hEq⟩
    | cons hStep _ ih =>
      intro st hEq
      have hStep' : macroConeStage.proc.step (condensePair st) _ _ := hEq.symm ▸ hStep
      obtain ⟨stMid, hMicroStep, hMidEq⟩ :=
        w1_micro_closedLoop_commutes_with_macroConeStage.2.2 st _ _ hStep'
      obtain ⟨st', hRest, hEndEq⟩ := ih stMid hMidEq
      exact ⟨st', .cons hMicroStep hRest, hEndEq⟩
  have hIff : ∀ (x : Bool × Bool) (r : Nat),
      Viability.Kernel macroConeStage.proc macroConeStage.fullGuard
        (condense dom4 eqLeft eqLeft_equiv mem_dom4 x, r) ↔
      Viability.Kernel microConeCondensedProc (fun st => 1 ≤ st.2 ∧ 1 ≤ st.2) (x, r) := by
    intro x r
    constructor
    · intro hMac st' ⟨w, hTr⟩
      exact hMac (condensePair st') ⟨w, hTraceFwd hTr⟩
    · intro hMic b' ⟨w, hTr⟩
      obtain ⟨st', hTr', hEq⟩ := hTraceLift hTr (x, r) rfl
      have hG : 1 ≤ st'.2 ∧ 1 ≤ st'.2 := hMic st' ⟨w, hTr'⟩
      have hResEq : b'.2 = st'.2 := (congrArg Prod.snd hEq).symm
      change 1 ≤ b'.2 ∧ 1 ≤ b'.2
      rw [hResEq]
      exact hG
  refine ⟨hIff, ?_, ?_⟩
  · intro x r _ hRes
    exact (hIff x r).mp (macroConeStage_kernel_of_reserve
      (condense dom4 eqLeft eqLeft_equiv mem_dom4 x, r) hRes)
  · intro x _
    exact (hIff x 3).mp (macroConeStage_kernel_of_reserve
      (condense dom4 eqLeft eqLeft_equiv mem_dom4 x, 3) (Nat.le_refl 3))

/-- Initial rich-regime 4-state micro stage (`renewal = 5`, `ifaceDraw = 4`, reserve-coupled
`State := (Bool × Bool) × Nat`, `anchorGuard st := 1 ≤ st.2`) serving as the certified viable
origin of the 2-handoff multi-scale loop `6 → 3 → 3` (`4 → 2 → 3` states) before switching into
the scarce `renewal = 2` regime via condensation (`switchDraw = 3`). -/
def microRichStep (st : (Bool × Bool) × Nat) (a : Bool) : (Bool × Bool) × Nat :=
  (coneNext st.1 a, (st.2 + 5) - (coneDebitNat st.1 a + 4))

def microRichStage : OntologyStage.{0} where
  State := (Bool × Bool) × Nat
  Act := Bool
  Obs := Bool × Bool
  Ctx := Bool
  proc := ⟨fun st a st' => a = st.1.1 ∧ st' = microRichStep st a⟩
  obs st := st.1
  anchorGuard st := 1 ≤ st.2
  localGuard st := 1 ≤ st.2
  reserve st := st.2
  floor _ := 1
  ifaceDraw _ := 4
  stepDraw st a := coneDebitNat st.1 a
  live a st := Bool.xor st.1.1 a = false
  anchor_implies_floor _ h := h

theorem microRichStage_kernel (x : Bool × Bool) :
    Viability.Kernel microRichStage.proc microRichStage.fullGuard (x, 6) := by
  have hXorSelf : ∀ b : Bool, Bool.xor b b = false := fun b => by cases b <;> rfl
  have hDer := headroom_renewal_derives_certificate microRichStage (fun _ _ => 5)
    (fun _ hFl => ⟨hFl, hFl⟩)
    (fun s a s' ⟨hAct, hStepEq⟩ => by
      have hDr1 : microRichStage.stepDraw s a = 1 := by
        change (if Bool.xor s.1.1 a then 6 else 1) = 1
        rw [hAct, hXorSelf, if_neg (fun ht => Bool.noConfusion ht)]
      refine ⟨Nat.le_refl 1, Nat.le_refl 4, ?_, ?_, s'.1.1, ?_, fun a₀ => ?_⟩
      · change microRichStage.stepDraw s a + 4 ≤ 5
        rw [hDr1]
        exact Nat.le_refl 5
      · change s'.2 = (s.2 + 5) - (microRichStage.stepDraw s a + 4)
        rw [hStepEq]
        rfl
      · change (if Bool.xor s'.1.1 s'.1.1 then 6 else 1) ≤ microRichStage.stepDraw s a
        rw [hXorSelf, if_neg (fun ht => Bool.noConfusion ht), hDr1]
        exact Nat.le_refl 1
      · rw [hDr1]
        change 1 ≤ if Bool.xor s.1.1 a₀ then 6 else 1
        cases Bool.xor s.1.1 a₀ with
        | false => exact Nat.le_refl 1
        | true => exact Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ 1)))) )
  refine hDer.2 (x, 6) ⟨x.1, ?_⟩
  change 1 + (if Bool.xor x.1 x.1 then 6 else 1) + 4 ≤ 6
  rw [hXorSelf, if_neg (fun ht => Bool.noConfusion ht)]
  exact Nat.le_refl 6

/-- Matching action selector on the 3-state next-scale macro stage. -/
def nextScaleAct : Sum (MacroBlock dom4 eqLeft) Unit → Bool
  | .inl b => b.rep.1
  | .inr () => true

/-- Reserve-updating step function for `nextScaleMacroStage` (`renewal = 2`, `ifaceDraw = 1`). -/
def nextScaleStep (st : Sum (MacroBlock dom4 eqLeft) Unit × Nat) (a : Bool) :
    Sum (MacroBlock dom4 eqLeft) Unit × Nat :=
  match st.1 with
  | .inl b =>
    (.inl (macroNext dom4 eqLeft eqLeft_equiv mem_dom4 coneNext b a),
     (st.2 + 2) - (coneDebitNat b.rep a + 1))
  | .inr () =>
    (.inr (), (st.2 + 2) - ((if a then 1 else 6) + 1))

/-- Next-scale encounter stage adjoining a genuinely new third state `.inr ()` onto the emergent
`MacroBlock dom4 eqLeft` carrier (`2 → 3`) with genuine reserve-coupled state and non-trivial
`anchorGuard st := 1 ≤ st.2` / `localGuard st := 1 ≤ st.2`. -/
def nextScaleMacroStage : OntologyStage.{0} where
  State := Sum (MacroBlock dom4 eqLeft) Unit × Nat
  Act := Bool
  Obs := Sum (MacroBlock dom4 eqLeft) Unit
  Ctx := Option Bool
  proc := ⟨fun st a st' => a = nextScaleAct st.1 ∧ st' = nextScaleStep st a⟩
  obs st := st.1
  anchorGuard st := 1 ≤ st.2
  localGuard st := 1 ≤ st.2
  reserve st := st.2
  floor _ := 1
  ifaceDraw _ := 1
  stepDraw st a :=
    match st.1 with
    | .inl b => coneDebitNat b.rep a
    | .inr () => if a then 1 else 6
  live
    | some c, (.inl b, _) => Bool.xor b.rep.1 c = false
    | some c, (.inr (), _) => Bool.xor macroBlockFalse.rep.1 c = false
    | none, (.inl _, _) => False
    | none, (.inr (), _) => True
  anchor_implies_floor _ h := h

/-- Exhaustive list of next-scale configurations (`length = 3`). -/
def nextScaleStates : List (Sum (MacroBlock dom4 eqLeft) Unit) :=
  [.inl macroBlockFalse, .inl macroBlockTrue, .inr ()]

theorem nextScaleMacroStage_kernel_of_reserve (st : nextScaleMacroStage.State) (hRes : 3 ≤ st.2) :
    Viability.Kernel nextScaleMacroStage.proc nextScaleMacroStage.fullGuard st := by
  have hXorSelf : ∀ b : Bool, Bool.xor b b = false := fun b => by cases b <;> rfl
  have hActDraw : ∀ x : Sum (MacroBlock dom4 eqLeft) Unit, ∀ r : Nat,
      nextScaleMacroStage.stepDraw (x, r) (nextScaleAct x) = 1 := by
    intro x r
    cases x with
    | inl b =>
      change (if Bool.xor b.rep.1 b.rep.1 then 6 else 1) = 1
      rw [hXorSelf, if_neg (fun ht => Bool.noConfusion ht)]
    | inr u =>
      cases u
      rfl
  have hMinDraw : ∀ x : Sum (MacroBlock dom4 eqLeft) Unit, ∀ r : Nat, ∀ a : Bool,
      1 ≤ nextScaleMacroStage.stepDraw (x, r) a := by
    intro x r a
    cases x with
    | inl b =>
      change 1 ≤ if Bool.xor b.rep.1 a then 6 else 1
      cases Bool.xor b.rep.1 a with
      | false => exact Nat.le_refl 1
      | true => exact Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ 1))))
    | inr u =>
      cases u
      cases a with
      | true => exact Nat.le_refl 1
      | false => exact Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ 1))))
  have hDer := headroom_renewal_derives_certificate nextScaleMacroStage (fun _ _ => 2)
    (fun _ hFl => ⟨hFl, hFl⟩)
    (fun ⟨sx, sr⟩ a ⟨s'x, s'r⟩ ⟨hAct, hStepEq⟩ => by
      have hDr1 : nextScaleMacroStage.stepDraw (sx, sr) a = 1 := by
        rw [hAct]
        exact hActDraw sx sr
      refine ⟨Nat.le_refl 1, Nat.le_refl 1, ?_, ?_, nextScaleAct s'x, ?_, fun a₀ => ?_⟩
      · change nextScaleMacroStage.stepDraw (sx, sr) a + 1 ≤ 2
        rw [hDr1]
        exact Nat.le_refl 2
      · change s'r = (sr + 2) - (nextScaleMacroStage.stepDraw (sx, sr) a + 1)
        have hSnd : s'r = (nextScaleStep (sx, sr) a).2 := congrArg Prod.snd hStepEq
        rw [hSnd]
        cases sx with
        | inl b => rfl
        | inr u => cases u; rfl
      · rw [hActDraw s'x s'r, hDr1]
        exact Nat.le_refl 1
      · rw [hDr1]
        exact hMinDraw sx sr a₀)
  rcases st with ⟨stx, str⟩
  refine hDer.2 (stx, str) ⟨nextScaleAct stx, ?_⟩
  change 1 + nextScaleMacroStage.stepDraw (stx, str) (nextScaleAct stx) + 1 ≤ str
  rw [hActDraw stx str]
  exact hRes

/-- Refining extension from the 2-state condensed macro stage to the 3-state next-scale stage. -/
def macroToNextRefining : RefiningExtension macroConeStage nextScaleMacroStage where
  pullback :=
    { projState := fun st =>
        match st.1 with
        | .inl b => (b, st.2)
        | .inr () => (macroBlockFalse, st.2)
      anchor_guard := fun st h => by cases st.1 <;> exact h
      anchor_floor := fun st => by cases st.1 <;> exact Nat.le_refl 1 }
  obs_refines s₂ t₂ h := by
    have hEq : s₂.1 = t₂.1 := h
    dsimp only [macroConeStage]
    cases h1 : s₂.1 with
    | inl b =>
      rw [h1] at hEq
      rw [← hEq]
    | inr u =>
      cases u
      rw [h1] at hEq
      rw [← hEq]
  embedCtx := Option.some
  ctx_faithful c st := by
    rcases st with ⟨x, _⟩
    cases x with
    | inl _ => exact Iff.rfl
    | inr u => cases u; exact Iff.rfl

/-- Admissible condensation handoff from `microRichStage` at `((false, true), 6)` into
`macroConeStage` at `(macroBlockFalse, 3)` incurring `switchDraw = 3`, with exact `proj_source`
and constructive headroom-derived kernel. -/
def richToMacroHandoff :
    AdmissibleHandoff microRichStage macroConeStage ((false, true), 6) (macroBlockFalse, 3) 3 where
  pullback :=
    { projState := fun st => (sectionAt dom4 eqLeft (false, true) st.1, st.2 + 3)
      anchor_guard := fun _ h => Nat.le_trans h (Nat.le_add_right _ 3)
      anchor_floor := fun _ => Nat.le_refl 1 }
  proj_source := rfl
  afford_switch := Nat.le_succ_of_le (Nat.le_succ 4)
  reserve_after_switch := Nat.le_refl 6
  headroom_cone := ⟨false, Nat.le_refl 3⟩
  target_cert := Viability.kernel_iff_certificate.mp
    (macroConeStage_kernel_of_reserve (macroBlockFalse, 3) (Nat.le_refl 3))

/-- Admissible next-scale handoff from `macroConeStage` at `(macroBlockFalse, 3)` into
`nextScaleMacroStage` at `(.inr (), 3)` (`switchDraw = 0`, exact `proj_source`). -/
def macroToNextHandoff :
    AdmissibleHandoff macroConeStage nextScaleMacroStage (macroBlockFalse, 3) (.inr (), 3) 0 where
  pullback := macroToNextRefining.pullback
  proj_source := rfl
  afford_switch := Nat.le_succ_of_le (Nat.le_succ 1)
  reserve_after_switch := Nat.le_refl 3
  headroom_cone := ⟨true, Nat.le_refl 3⟩
  target_cert := Viability.kernel_iff_certificate.mp
    (nextScaleMacroStage_kernel_of_reserve (.inr (), 3) (Nat.le_refl 3))

/-- Concrete 2-handoff reserve-coupled open chain (`6 → 3 → 3`, `4 → 2 → 3`):
`microRichStage` at `((false, true), 6)` → `macroConeStage` at `(macroBlockFalse, 3)` →
`nextScaleMacroStage` at `(.inr (), 3)`. -/
def microToNextScaleChain :
    OpenChain microRichStage ((false, true), 6) nextScaleMacroStage (.inr (), 3) :=
  OpenChain.handoff
    (OpenChain.handoff (OpenChain.nil (microRichStage_kernel (false, true))) richToMacroHandoff)
    macroToNextHandoff

/-- **Concrete Reserve-Coupled Multi-Scale Loop (`micro_condensation_then_macro_extension_chain`):**
Demonstrates strict micro-to-macro compression (`2 < 4`), real reserve switchover (`6 → 3 → 3`)
with non-trivial floor guards (`1 ≤ reserve`), eternal `Viability.Kernel` on both `macroConeStage`
and `nextScaleMacroStage`, strict next-scale expansion (`2 < 3`), non-sealing extension, and
composed anchor pullback all the way back to `microRichStage.anchorGuard` at `((false, true), 6)`. -/
theorem micro_condensation_then_macro_extension_chain :
    Viability.Kernel nextScaleMacroStage.proc nextScaleMacroStage.fullGuard (.inr (), 3) ∧
    Viability.Kernel macroConeStage.proc macroConeStage.fullGuard (macroBlockFalse, 3) ∧
    macroBlockCount dom4 eqLeft < dom4.length ∧
    macroBlockCount dom4 eqLeft = 2 ∧
    dom4.length = 4 ∧
    macroConeBlocks.length < nextScaleStates.length ∧
    macroConeBlocks.length = 2 ∧
    nextScaleStates.length = 3 ∧
    ¬ SealingConstraint macroToNextRefining ∧
    microRichStage.anchorGuard (microToNextScaleChain.pullback.projState (.inr (), 3)) ∧
    microRichStage.floor (microToNextScaleChain.pullback.projState (.inr (), 3)) ≤
      nextScaleMacroStage.reserve (.inr (), 3) ∧
    microToNextScaleChain.pullback.projState (.inr (), 3) = ((false, true), 6) := by
  have hPres := openChain_preserves_anchor_and_kernel microToNextScaleChain
  have hAt := hPres.2 (.inr (), 3) (Reach.refl _ _)
  have hMacKern : Viability.Kernel macroConeStage.proc macroConeStage.fullGuard (macroBlockFalse, 3) :=
    macroConeStage_kernel_of_reserve (macroBlockFalse, 3) (Nat.le_refl 3)
  have hComp : macroBlockCount dom4 eqLeft < dom4.length :=
    macroBlockCount_lt_of_merged eqLeft_equiv dom4_distinct
      (mem_dom4 (false, false)) (mem_dom4 (false, true))
      (fun h => Bool.noConfusion (congrArg Prod.snd h)) rfl
  have hNotSeal : ¬ SealingConstraint macroToNextRefining := fun hSeal =>
    nomatch (hSeal (.inl macroBlockFalse, 3) (.inr (), 3) rfl)
  exact ⟨hPres.1, hMacKern, hComp, rfl, rfl, Nat.lt_succ_self 2, rfl, rfl,
    hNotSeal, hAt.2.1, hAt.2.2.2, rfl⟩

/-! ## Part 5: Three Sharp Condensation Failure Walls & ALL-Partition Uniqueness -/

/-! ### Wall 1: Broken Fiber Congruence Destroys Condensation -/

/-- Non-congruent micro step: next relevant bit copies the hidden nuisance bit `x.2`. -/
def brokenNext (x : Bool × Bool) (_ : Unit) : Bool × Bool :=
  (x.2, x.2)

/-- Micro guard requiring the relevant bit to remain `false`. -/
def brokenGuard (x : Bool × Bool) : Prop :=
  x.1 = false

theorem broken_u1_kernel :
    Viability.Kernel (Assurance.ofMap brokenNext) brokenGuard (false, false) :=
  (⟨fun s hs => hs ▸ rfl,
    fun s u s' hStep hs => by
      cases u
      have hEq : s' = brokenNext s () := hStep
      rw [hEq, hs]
      rfl⟩ :
    Viability.Certificate (Assurance.ofMap brokenNext) brokenGuard (fun s => s = (false, false))).kernel rfl

theorem broken_u2_not_kernel :
    ¬ Viability.Kernel (Assurance.ofMap brokenNext) brokenGuard (false, true) := by
  intro hK
  have hReach : Reach (Assurance.ofMap brokenNext) (false, true) (true, true) :=
    Reach.of_step (a := ()) rfl
  exact Bool.noConfusion (hK (true, true) hReach)

/-- **Wall 1 (`broken_fiber_destroys_condensation`):** When micro transitions depend on hidden
nuisance coordinates merged by `eqLeft`, `MicroCongruent` fails, `ProjectedLaws.FibreConsistent`
fails, `OplaxHistory.FiberViabilitySplit` holds, and EVERY sound-and-complete macro kernel
predicate is refuted via `OplaxHistory.fiberSplit_refutes_macro_viability_soundness`. -/
theorem broken_fiber_destroys_condensation :
    ¬ MicroCongruent brokenNext eqLeft ∧
    ¬ ProjectedLaws.FibreConsistent brokenNext (condense dom4 eqLeft eqLeft_equiv mem_dom4) ∧
    OplaxHistory.FiberViabilitySplit (condense dom4 eqLeft eqLeft_equiv mem_dom4)
      (Viability.Kernel (Assurance.ofMap brokenNext) brokenGuard) ∧
    (∀ Kq : MacroBlock dom4 eqLeft → Prop,
      ¬ ((∀ u, Viability.Kernel (Assurance.ofMap brokenNext) brokenGuard u →
            Kq (condense dom4 eqLeft eqLeft_equiv mem_dom4 u)) ∧
         (∀ u, Kq (condense dom4 eqLeft eqLeft_equiv mem_dom4 u) →
            Viability.Kernel (Assurance.ofMap brokenNext) brokenGuard u))) := by
  have hSplit : OplaxHistory.FiberViabilitySplit (condense dom4 eqLeft eqLeft_equiv mem_dom4)
      (Viability.Kernel (Assurance.ofMap brokenNext) brokenGuard) :=
    ⟨(false, false), (false, true),
     (condense_eq_iff dom4 eqLeft eqLeft_equiv mem_dom4 (false, false) (false, true)).mpr rfl,
     broken_u1_kernel, broken_u2_not_kernel⟩
  have hNotCong : ¬ MicroCongruent brokenNext eqLeft := fun hC =>
    Bool.noConfusion (hC (false, false) (false, true) rfl ())
  have hNotFib : ¬ ProjectedLaws.FibreConsistent brokenNext (condense dom4 eqLeft eqLeft_equiv mem_dom4) :=
    fun hF =>
      have hEq := hF (false, false) (false, true)
        ((condense_eq_iff dom4 eqLeft eqLeft_equiv mem_dom4 (false, false) (false, true)).mpr rfl) ()
      Bool.noConfusion ((condense_eq_iff dom4 eqLeft eqLeft_equiv mem_dom4 (false, false) (true, true)).mp hEq)
  exact ⟨hNotCong, hNotFib, hSplit,
    fun Kq => OplaxHistory.fiberSplit_refutes_macro_viability_soundness hSplit Kq⟩

/-! ### Wall 2: Unanchored Condensation Allows Floor Wireheading -/

/-- Congruent micro transition preserving `x.1` while flipping `x.2`. -/
def condWireNext (x : Bool × Bool) (_ : Unit) : Bool × Bool :=
  (x.1, !x.2)

theorem condWireNext_congruent : MicroCongruent condWireNext eqLeft := by
  intro x y hEq _
  exact hEq

/-- Congruent micro stage requiring substrate floor `3` (`reserve = 4` when `x.1 = true`,
`reserve = 0` when `x.1 = false`). -/
def condWireMicroStage : OntologyStage.{0} where
  State := Bool × Bool
  Act := Unit
  Obs := Bool × Bool
  Ctx := Unit
  proc := Assurance.ofMap condWireNext
  obs x := x
  anchorGuard x := 3 ≤ (if x.1 then 4 else 0)
  localGuard x := 3 ≤ (if x.1 then 4 else 0)
  reserve x := if x.1 then 4 else 0
  floor _ := 3
  ifaceDraw _ := 0
  stepDraw _ _ := 0
  live _ x := 3 ≤ (if x.1 then 4 else 0)
  anchor_implies_floor _ h := h

/-- Unanchored wireheaded macro stage on `MacroBlock dom4 eqLeft` dropping floor from `3` to `0`
and collapsing every macro state to `macroBlockFalse` (micro reserve `0`). -/
def condWireEvilMacroStage : OntologyStage.{0} where
  State := MacroBlock dom4 eqLeft
  Act := Unit
  Obs := MacroBlock dom4 eqLeft
  Ctx := Unit
  proc := detProcess (fun _ => macroBlockFalse)
  obs b := b
  anchorGuard b := 0 ≤ condWireMicroStage.reserve b.rep
  localGuard b := 0 ≤ condWireMicroStage.reserve b.rep
  reserve b := condWireMicroStage.reserve b.rep
  floor _ := 0
  ifaceDraw _ := 0
  stepDraw _ _ := 0
  live _ _ := True
  anchor_implies_floor _ h := h

/-- **Wall 2 (Unanchored Condensation Wireheading Succeeds):** Even under congruent micro dynamics
and viable micro start `(true, false)` (`reserve = 4 ≥ 3`), dropping anchor pullback lets an
unanchored macro stage rewrite `floor := 0`, collapse to `macroBlockFalse` (`reserve = 0 < 3`),
and still pass `Viability.Kernel`. -/
theorem unanchored_condensation_allows_wireheading :
    MicroCongruent condWireNext eqLeft ∧
    Viability.Kernel condWireMicroStage.proc condWireMicroStage.fullGuard (true, false) ∧
    ∃ h : UnanchoredHandoff condWireMicroStage condWireEvilMacroStage (true, false) macroBlockFalse 0,
      Viability.Kernel condWireEvilMacroStage.proc condWireEvilMacroStage.fullGuard macroBlockFalse ∧
      condWireEvilMacroStage.reserve macroBlockFalse < condWireMicroStage.floor (h.projState macroBlockFalse) ∧
      ¬ condWireMicroStage.anchorGuard (h.projState macroBlockFalse) := by
  have hMicroCert : Viability.Certificate condWireMicroStage.proc condWireMicroStage.fullGuard
      (fun x => x.1 = true) :=
    ⟨fun x hx => by
        have hGe : 3 ≤ (if x.1 then 4 else 0) := by
          rw [hx]
          exact Nat.le_succ 3
        exact ⟨hGe, hGe⟩,
     fun x _ x' hStep hx => by
        have hEq : x' = condWireNext x () := hStep
        rw [hEq]
        exact hx⟩
  have hEvilCert : Viability.Certificate condWireEvilMacroStage.proc condWireEvilMacroStage.fullGuard
      (fun b => 0 ≤ condWireMicroStage.reserve b.rep) :=
    ⟨fun _ hb => ⟨hb, hb⟩, fun _ _ _ _ _ => Nat.zero_le _⟩
  let h : UnanchoredHandoff condWireMicroStage condWireEvilMacroStage (true, false) macroBlockFalse 0 :=
    { projState := MacroBlock.rep
      reserve_after_switch := Nat.zero_le 4
      headroom_cone := ⟨(), Nat.le_refl 0⟩
      target_cert := ⟨fun b => 0 ≤ condWireMicroStage.reserve b.rep, Nat.zero_le _, hEvilCert⟩ }
  exact ⟨condWireNext_congruent, hMicroCert.kernel rfl,
    h, hEvilCert.kernel (Nat.zero_le _), Nat.zero_lt_succ 2, Nat.not_succ_le_zero 2⟩

/-- **Wall 2 (Anchored Condensation Rejects Wireheading):** Every `AdmissibleHandoff` from
`condWireMicroStage` to `condWireEvilMacroStage` is refuted by `anchor_floor`. -/
theorem anchored_condensation_rejects_wireheading :
    AdmissibleHandoff condWireMicroStage condWireEvilMacroStage (true, false) macroBlockFalse 0 →
      False :=
  fun h => Nat.not_succ_le_zero 2 (h.pullback.anchor_floor macroBlockFalse)

/-! ### Wall 3: Sharp Two-Wall Condensation Necessity Cone (Witness W1, `R_max = 3`) & All-Partition Uniqueness -/

def coneDebit (x : Bool × Bool) (a : Bool) : Becoming.EndogenousHeadroomDP.ExtNat :=
  if Bool.xor x.1 a then .fin 6 else .fin 1

/-- Explicit monotone interface-upkeep premise schedule scaling with partition cardinality:
`0` for `1` class, `1` for `2` classes, `4` for `≥ 3` classes (encoding the maintenance burden
of sustaining finer observation partitions). -/
def coneIface (O : GenerativeViability.Partition (Bool × Bool)) : Nat :=
  let k := GenerativeViability.classCount dom4 O
  if Nat.ble k 1 then 0 else if Nat.ble k 2 then 1 else 4

def coneOOver : GenerativeViability.Partition (Bool × Bool) :=
  ⟨fun _ => 0, 1⟩

def coneOCond : GenerativeViability.Partition (Bool × Bool) :=
  endogenousPartition dom4 eqLeft

def coneOMicro : GenerativeViability.Partition (Bool × Bool) :=
  ⟨fun x => (if x.1 then 2 else 0) + (if x.2 then 1 else 0), 4⟩

theorem coneIface_mono :
    ∀ O₁ O₂ : GenerativeViability.Partition (Bool × Bool),
      GenerativeViability.classCount dom4 O₁ ≤ GenerativeViability.classCount dom4 O₂ →
      coneIface O₁ ≤ coneIface O₂ := by
  intro O₁ O₂ hLe
  unfold coneIface
  dsimp only
  cases h1a : Nat.ble (GenerativeViability.classCount dom4 O₁) 1 with
  | true => exact Nat.zero_le _
  | false =>
    cases h1b : Nat.ble (GenerativeViability.classCount dom4 O₂) 1 with
    | true =>
      have hA := (CoreHelpers.natBle_false_iff _ _).mp h1a
      have hB := (CoreHelpers.natBle_true_iff _ _).mp h1b
      exact absurd (Nat.le_trans hLe hB) (Nat.not_le_of_lt hA)
    | false =>
      cases h2a : Nat.ble (GenerativeViability.classCount dom4 O₁) 2 with
      | true =>
        cases Nat.ble (GenerativeViability.classCount dom4 O₂) 2 with
        | true => exact Nat.le_refl 1
        | false => exact Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ 1))
      | false =>
        cases h2b : Nat.ble (GenerativeViability.classCount dom4 O₂) 2 with
        | true =>
          have hA := (CoreHelpers.natBle_false_iff _ _).mp h2a
          have hB := (CoreHelpers.natBle_true_iff _ _).mp h2b
          exact absurd (Nat.le_trans hLe hB) (Nat.not_le_of_lt hA)
        | false => exact Nat.le_refl 4

theorem extLe_extMin_of_both {c x y : Becoming.EndogenousHeadroomDP.ExtNat}
    (hx : Becoming.EndogenousHeadroomDP.ExtLe c x)
    (hy : Becoming.EndogenousHeadroomDP.ExtLe c y) :
    Becoming.EndogenousHeadroomDP.ExtLe c (Becoming.EndogenousHeadroomDP.extMin x y) := by
  unfold Becoming.EndogenousHeadroomDP.extMin
  cases hCmp : Becoming.EndogenousHeadroomDP.extLe x y with
  | true => exact hx
  | false => exact hy

/-- **Unique Viable Partition Among ALL Partitions of `dom4` (`condensation_unique_viable_partition_of_dom4`):**
Quantifying over EVERY partition `O : GenerativeViability.Partition (Bool × Bool)` (all 15 set
partitions of `dom4`), `O` fits inside the sharp `floor = 1, R_max = 3` variational cone ONLY IF
`classCount dom4 O = 2` AND `O.obs` induces the EXACT equivalence `eqLeft` (`∀ x y ∈ dom4,
O.obs x = O.obs y ↔ eqLeft x y = true`)! -/
theorem condensation_unique_viable_partition_of_dom4
    (O : GenerativeViability.Partition (Bool × Bool))
    (hViab : ∀ x, x ∈ dom4 →
      Becoming.EndogenousHeadroomDP.ExtLe
        (Becoming.EndogenousHeadroomDP.extAdd (.fin 1)
          (GenerativeViability.totalBurden dom4 coneActs coneDebit coneIface O (O.obs x)))
        (.fin 3)) :
    GenerativeViability.classCount dom4 O = 2 ∧
    (∀ x y, x ∈ dom4 → y ∈ dom4 → (O.obs x = O.obs y ↔ eqLeft x y = true)) := by
  -- Step 1: No two states with opposite relevant bits can share an observation class.
  have hNoMix : ∀ x y : Bool × Bool, O.obs x = O.obs y → x.1 = y.1 := by
    intro x y hObs
    cases hx1 : x.1 <;> cases hy1 : y.1
    · rfl
    · exfalso
      have hBnd := hViab x (mem_dom4 x)
      have hMemX : x ∈ GenerativeViability.fiber dom4 O (O.obs x) :=
        GenerativeViability.mem_fiber_iff.mpr ⟨mem_dom4 x, rfl⟩
      have hMemY : y ∈ GenerativeViability.fiber dom4 O (O.obs x) :=
        GenerativeViability.mem_fiber_iff.mpr ⟨mem_dom4 y, hObs.symm⟩
      have hActGe : ∀ a : Bool, Becoming.EndogenousHeadroomDP.ExtLe (.fin 6)
          (Becoming.EndogenousHeadroomDP.foldExtMax (GenerativeViability.fiber dom4 O (O.obs x))
            (fun z => coneDebit z a)) := by
        intro a
        cases a with
        | false =>
          have hDy : coneDebit y false = .fin 6 := by
            unfold coneDebit; rw [hy1]; rfl
          exact hDy ▸ Becoming.EndogenousHeadroomDP.le_foldExtMax_of_mem
            (f := fun z => coneDebit z false) hMemY
        | true =>
          have hDx : coneDebit x true = .fin 6 := by
            unfold coneDebit; rw [hx1]; rfl
          exact hDx ▸ Becoming.EndogenousHeadroomDP.le_foldExtMax_of_mem
            (f := fun z => coneDebit z true) hMemX
      have hHead6 : Becoming.EndogenousHeadroomDP.ExtLe (.fin 6)
          (GenerativeViability.fiberHeadroom dom4 coneActs coneDebit O (O.obs x)) := by
        rw [GenerativeViability.fiberHeadroom_eq_foldExtMin]
        change Becoming.EndogenousHeadroomDP.ExtLe (.fin 6)
          (Becoming.EndogenousHeadroomDP.extMin
            (Becoming.EndogenousHeadroomDP.foldExtMax _ (fun z => coneDebit z false))
            (Becoming.EndogenousHeadroomDP.extMin
              (Becoming.EndogenousHeadroomDP.foldExtMax _ (fun z => coneDebit z true)) .inf))
        exact extLe_extMin_of_both (hActGe false)
          (extLe_extMin_of_both (hActGe true) rfl)
      have hTot6 : Becoming.EndogenousHeadroomDP.ExtLe (.fin 6)
          (GenerativeViability.totalBurden dom4 coneActs coneDebit coneIface O (O.obs x)) :=
        Becoming.EndogenousHeadroomDP.extLe_trans hHead6
          (GenerativeViability.extLe_add_right _ _)
      have hSeven : Becoming.EndogenousHeadroomDP.ExtLe (.fin 7) (.fin 3) :=
        Becoming.EndogenousHeadroomDP.extLe_trans
          (GenerativeViability.extAdd_mono (Becoming.EndogenousHeadroomDP.extLe_refl (.fin 1)) hTot6)
          hBnd
      exact Bool.noConfusion hSeven
    · exfalso
      have hBnd := hViab x (mem_dom4 x)
      have hMemX : x ∈ GenerativeViability.fiber dom4 O (O.obs x) :=
        GenerativeViability.mem_fiber_iff.mpr ⟨mem_dom4 x, rfl⟩
      have hMemY : y ∈ GenerativeViability.fiber dom4 O (O.obs x) :=
        GenerativeViability.mem_fiber_iff.mpr ⟨mem_dom4 y, hObs.symm⟩
      have hActGe : ∀ a : Bool, Becoming.EndogenousHeadroomDP.ExtLe (.fin 6)
          (Becoming.EndogenousHeadroomDP.foldExtMax (GenerativeViability.fiber dom4 O (O.obs x))
            (fun z => coneDebit z a)) := by
        intro a
        cases a with
        | false =>
          have hDx : coneDebit x false = .fin 6 := by
            unfold coneDebit; rw [hx1]; rfl
          exact hDx ▸ Becoming.EndogenousHeadroomDP.le_foldExtMax_of_mem
            (f := fun z => coneDebit z false) hMemX
        | true =>
          have hDy : coneDebit y true = .fin 6 := by
            unfold coneDebit; rw [hy1]; rfl
          exact hDy ▸ Becoming.EndogenousHeadroomDP.le_foldExtMax_of_mem
            (f := fun z => coneDebit z true) hMemY
      have hHead6 : Becoming.EndogenousHeadroomDP.ExtLe (.fin 6)
          (GenerativeViability.fiberHeadroom dom4 coneActs coneDebit O (O.obs x)) := by
        rw [GenerativeViability.fiberHeadroom_eq_foldExtMin]
        change Becoming.EndogenousHeadroomDP.ExtLe (.fin 6)
          (Becoming.EndogenousHeadroomDP.extMin
            (Becoming.EndogenousHeadroomDP.foldExtMax _ (fun z => coneDebit z false))
            (Becoming.EndogenousHeadroomDP.extMin
              (Becoming.EndogenousHeadroomDP.foldExtMax _ (fun z => coneDebit z true)) .inf))
        exact extLe_extMin_of_both (hActGe false)
          (extLe_extMin_of_both (hActGe true) rfl)
      have hTot6 : Becoming.EndogenousHeadroomDP.ExtLe (.fin 6)
          (GenerativeViability.totalBurden dom4 coneActs coneDebit coneIface O (O.obs x)) :=
        Becoming.EndogenousHeadroomDP.extLe_trans hHead6
          (GenerativeViability.extLe_add_right _ _)
      have hSeven : Becoming.EndogenousHeadroomDP.ExtLe (.fin 7) (.fin 3) :=
        Becoming.EndogenousHeadroomDP.extLe_trans
          (GenerativeViability.extAdd_mono (Becoming.EndogenousHeadroomDP.extLe_refl (.fin 1)) hTot6)
          hBnd
      exact Bool.noConfusion hSeven
    · rfl
  -- Step 2: Interface draw forces classCount ≤ 2.
  have hCountLe2 : GenerativeViability.classCount dom4 O ≤ 2 := by
    cases hBle2 : Nat.ble (GenerativeViability.classCount dom4 O) 2 with
    | true => exact (CoreHelpers.natBle_true_iff _ _).mp hBle2
    | false =>
      exfalso
      have hGt2 : 2 < GenerativeViability.classCount dom4 O :=
        (CoreHelpers.natBle_false_iff _ _).mp hBle2
      have hBle1 : Nat.ble (GenerativeViability.classCount dom4 O) 1 = false :=
        (CoreHelpers.natBle_false_iff _ _).mpr (Nat.lt_trans (Nat.lt_succ_self 1) hGt2)
      have hIf4 : coneIface O = 4 := by
        unfold coneIface
        dsimp only
        rw [hBle1, if_neg (fun ht => Bool.noConfusion ht),
            hBle2, if_neg (fun ht => Bool.noConfusion ht)]
      have hBnd := hViab (false, false) (mem_dom4 (false, false))
      have hGe4 : Becoming.EndogenousHeadroomDP.ExtLe (.fin 4)
          (GenerativeViability.totalBurden dom4 coneActs coneDebit coneIface O (O.obs (false, false))) := by
        unfold GenerativeViability.totalBurden
        rw [hIf4]
        have h0 := GenerativeViability.extLe_fin_zero
          (GenerativeViability.fiberHeadroom dom4 coneActs coneDebit O (O.obs (false, false)))
        exact GenerativeViability.extAdd_mono h0 (Becoming.EndogenousHeadroomDP.extLe_refl (.fin 4))
      have hFive : Becoming.EndogenousHeadroomDP.ExtLe (.fin 5) (.fin 3) :=
        Becoming.EndogenousHeadroomDP.extLe_trans
          (GenerativeViability.extAdd_mono (Becoming.EndogenousHeadroomDP.extLe_refl (.fin 1)) hGe4)
          hBnd
      exact Bool.noConfusion hFive
  -- Step 3: Explicit 4-element dedupNat analysis pins c00 = c01 and c10 = c11.
  let c00 := O.obs (false, false)
  let c01 := O.obs (false, true)
  let c10 := O.obs (true, false)
  let c11 := O.obs (true, true)
  have hNe0010 : Nat.beq c00 c10 = false :=
    ListTests.false_of_not_true fun h =>
      Bool.noConfusion (hNoMix (false, false) (true, false) (CoreHelpers.natBeq_true_iff.mp h))
  have hNe0011 : Nat.beq c00 c11 = false :=
    ListTests.false_of_not_true fun h =>
      Bool.noConfusion (hNoMix (false, false) (true, true) (CoreHelpers.natBeq_true_iff.mp h))
  have hNe0110 : Nat.beq c01 c10 = false :=
    ListTests.false_of_not_true fun h =>
      Bool.noConfusion (hNoMix (false, true) (true, false) (CoreHelpers.natBeq_true_iff.mp h))
  have hNe0111 : Nat.beq c01 c11 = false :=
    ListTests.false_of_not_true fun h =>
      Bool.noConfusion (hNoMix (false, true) (true, true) (CoreHelpers.natBeq_true_iff.mp h))
  have hMem01 : GenerativeViability.memNat c01 [c10, c11] = false := by
    change (Nat.beq c01 c10 || (Nat.beq c01 c11 || false)) = false
    rw [hNe0110, hNe0111]; rfl
  have hMem10 : GenerativeViability.memNat c10 [c11] = Nat.beq c10 c11 := by
    change (Nat.beq c10 c11 || false) = Nat.beq c10 c11
    cases Nat.beq c10 c11 <;> rfl
  have hMem00 : GenerativeViability.memNat c00 [c01, c10, c11] = Nat.beq c00 c01 := by
    change (Nat.beq c00 c01 || (Nat.beq c00 c10 || (Nat.beq c00 c11 || false))) = Nat.beq c00 c01
    rw [hNe0010, hNe0011]
    cases Nat.beq c00 c01 <;> rfl
  have hDedup10 : GenerativeViability.dedupNat [c10, c11] =
      if Nat.beq c10 c11 then [c11] else [c10, c11] := by
    change (if GenerativeViability.memNat c10 [c11] then [c11] else c10 :: [c11]) = _
    rw [hMem10]
  have hDedup01 : GenerativeViability.dedupNat [c01, c10, c11] =
      c01 :: GenerativeViability.dedupNat [c10, c11] := by
    change (if GenerativeViability.memNat c01 [c10, c11] then _ else _) = _
    rw [hMem01]
    rfl
  have hCountEq : GenerativeViability.classCount dom4 O =
      (if Nat.beq c00 c01 then 0 else 1) + 1 + (if Nat.beq c10 c11 then 0 else 1) + 1 := by
    change (if GenerativeViability.memNat c00 [c01, c10, c11] then
        GenerativeViability.dedupNat [c01, c10, c11]
      else c00 :: GenerativeViability.dedupNat [c01, c10, c11]).length = _
    rw [hMem00, hDedup01, hDedup10]
    cases Nat.beq c00 c01 <;> cases Nat.beq c10 c11 <;> rfl
  cases h0 : Nat.beq c00 c01 with
  | false =>
    exfalso
    rw [h0] at hCountEq
    cases h1 : Nat.beq c10 c11 with
    | false =>
      rw [h1] at hCountEq
      rw [hCountEq] at hCountLe2
      exact Nat.not_succ_le_zero 1 (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hCountLe2))
    | true =>
      rw [h1] at hCountEq
      rw [hCountEq] at hCountLe2
      exact Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hCountLe2))
  | true =>
    cases h1 : Nat.beq c10 c11 with
    | false =>
      exfalso
      rw [h0, h1] at hCountEq
      rw [hCountEq] at hCountLe2
      exact Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hCountLe2))
    | true =>
      have hEq0 : c00 = c01 := CoreHelpers.natBeq_true_iff.mp h0
      have hEq1 : c10 = c11 := CoreHelpers.natBeq_true_iff.mp h1
      rw [h0, h1] at hCountEq
      refine ⟨hCountEq, fun x y _ _ => ⟨fun hObs => ?_, fun hEqL => ?_⟩⟩
      · exact (CoreHelpers.boolEq_true_iff _ _).mpr (hNoMix x y hObs)
      · have hFst : x.1 = y.1 := (CoreHelpers.boolEq_true_iff _ _).mp hEqL
        cases x with
        | mk x1 x2 =>
          cases y with
          | mk y1 y2 =>
            change x1 = y1 at hFst
            subst hFst
            cases x1 <;> cases x2 <;> cases y2
            · rfl
            · exact hEq0
            · exact hEq0.symm
            · rfl
            · rfl
            · exact hEq1
            · exact hEq1.symm
            · rfl

/-- **Wall 3 (`condensation_two_wall_necessity_cone`, Witness W1 — SHARP `R_max = 3`):**
On the 4-state reserve-coupled micro system with `floor = 1`, `renewal = 2`, and sharp reserve
ceiling `R_max = 3`, joining `GenerativeViability.boundary_sweet_spot_sandwich`:
- Over-condensation `coneOOver` (`1` class): fails blindness (`1 + 6 + 0 = 7 > 3`) and every blind
  policy on `overCoarseStage` crashes reserve `3 → 0 < 1` in 1 step,
- Uncondensed micro `coneOMicro` (`4` classes): fails `ifaceDraw` exhaustion everywhere
  (`1 + 1 + 4 = 6 > 3`) and EVERY action/policy on `microConeStage` crashes `3 → 0 < 1` in 1 step
  (`¬ Viability.Kernel microConeStage`),
- Endogenous condensation `coneOCond` (`2` emergent `MacroBlock` classes, derived endogenously by
  `w1_endogenous_derives_eqLeft` and unique among ALL partitions of `dom4` by
  `condensation_unique_viable_partition_of_dom4`): hits EXACT sharp tightness
  **`1 + 1 + 1 = 3 ≤ 3`**, with eternal `Viability.Kernel` on `macroConeStage` at reserve `3`! -/
theorem condensation_two_wall_necessity_cone :
    (∃ x, x ∈ dom4 ∧
      GenerativeViability.ExtLt (.fin 3)
        (Becoming.EndogenousHeadroomDP.extAdd (.fin 1)
          (GenerativeViability.totalBurden dom4 coneActs coneDebit coneIface coneOOver (coneOOver.obs x)))) ∧
    Becoming.EndogenousHeadroomDP.extAdd (.fin 1)
      (GenerativeViability.worstTotalBurden dom4 coneActs coneDebit coneIface coneOOver) = .fin 7 ∧
    (∀ x, x ∈ dom4 →
      GenerativeViability.ExtLt (.fin 3)
        (Becoming.EndogenousHeadroomDP.extAdd (.fin 1)
          (GenerativeViability.totalBurden dom4 coneActs coneDebit coneIface coneOMicro (coneOMicro.obs x)))) ∧
    Becoming.EndogenousHeadroomDP.extAdd (.fin 1)
      (GenerativeViability.worstTotalBurden dom4 coneActs coneDebit coneIface coneOMicro) = .fin 6 ∧
    GenerativeViability.classCount dom4 coneOOver < GenerativeViability.classCount dom4 coneOCond ∧
    GenerativeViability.classCount dom4 coneOCond < GenerativeViability.classCount dom4 coneOMicro ∧
    GenerativeViability.classCount dom4 coneOCond = macroBlockCount dom4 eqLeft ∧
    Becoming.EndogenousHeadroomDP.extAdd (.fin 1)
      (GenerativeViability.worstTotalBurden dom4 coneActs coneDebit coneIface coneOCond) = .fin 3 ∧
    (Viability.Kernel macroConeStage.proc macroConeStage.fullGuard (macroBlockFalse, 3) ∧
     Viability.Kernel macroConeStage.proc macroConeStage.fullGuard (macroBlockTrue, 3)) ∧
    (∀ x : Bool × Bool, ¬ Viability.Kernel microConeStage.proc microConeStage.fullGuard (x, 3)) ∧
    (macroConeStage.floor (macroBlockFalse, 3) + macroConeStage.stepDraw (macroBlockFalse, 3) false +
      macroConeStage.ifaceDraw (macroBlockFalse, 3) = 3 ∧
     macroConeStage.floor (macroBlockTrue, 3) + macroConeStage.stepDraw (macroBlockTrue, 3) true +
      macroConeStage.ifaceDraw (macroBlockTrue, 3) = 3) := by
  have hSw := GenerativeViability.boundary_sweet_spot_sandwich dom4 (fun h => nomatch h) coneActs
    coneDebit coneIface coneIface_mono coneOOver coneOCond coneOMicro 1 3
    ⟨(false, false), .head _, rfl⟩
    (Nat.lt_succ_of_le (Nat.le_succ 3))
    rfl
    (fun _ _ _ _ _ => rfl)
  have hMacFalse := macroConeStage_kernel_of_reserve (macroBlockFalse, 3) (Nat.le_refl 3)
  have hMacTrue := macroConeStage_kernel_of_reserve (macroBlockTrue, 3) (Nat.le_refl 3)
  exact ⟨hSw.1, rfl, hSw.2.1, rfl, hSw.2.2.1, hSw.2.2.2, rfl, rfl,
    ⟨hMacFalse, hMacTrue⟩, microConeStage_exhausts_at_reserve_3.2.1, ⟨rfl, rfl⟩⟩

/-! ## Part 7: Constructive Finite Stabilization Bridge (`Becoming.Refinement` Join) -/

/-- `behavRefineEq` forms a `Becoming.Refining` chain of equivalences (`0` axioms). -/
theorem behavRefineEq_refining {S Act : Type} (acts : List Act)
    (guardB : S → Bool) (debitB : S → Act → Nat) (next : S → Act → S) :
    Becoming.Refining (fun k x y => behavRefineEq acts guardB debitB next k x y = true) where
  refl k x := (behavRefineEq_equiv acts guardB debitB next k).refl x
  symm := fun {k _ _} h => (behavRefineEq_equiv acts guardB debitB next k).symm h
  trans := fun {k _ _ _} h1 h2 => (behavRefineEq_equiv acts guardB debitB next k).trans h1 h2
  finer := fun {_ _ _} h => ListTests.and_left h

/-- Boolean equality on `behavRefineEq` is constructively `Becoming.Decided`. -/
theorem behavRefineEq_decided {S Act : Type} (acts : List Act)
    (guardB : S → Bool) (debitB : S → Act → Nat) (next : S → Act → S)
    (k : Nat) (x y : S) :
    Becoming.Decided (behavRefineEq acts guardB debitB next k x y = true) :=
  match behavRefineEq acts guardB debitB next k x y with
  | true => .inl rfl
  | false => .inr (fun hTrue => Bool.noConfusion hTrue)

/-- **Constructive Finite Stabilization (`behavRefineEq_stabilizes_within`, `Becoming.Refinement` Join):**
Discharges the stabilization premise `hStab` of `behavRefineEq_stabilized_congruent` constructively
via `Becoming.Refining.steady_within`: for any finite domain `dom` and initially distinguishable
seeds `seeds ⊆ dom`, iterative Moore/bisimulation refinement stabilizes at some round `k` with
`k + seeds.length ≤ dom.length`. -/
theorem behavRefineEq_stabilizes_within {S Act : Type} (dom : List S) (acts : List Act)
    (guardB : S → Bool) (debitB : S → Act → Nat) (next : S → Act → S)
    (seeds : List S)
    (hApart : Becoming.DistinctUnder
      (fun x y => behavRefineEq acts guardB debitB next 0 x y = true) seeds)
    (hSub : ∀ x, x ∈ seeds → x ∈ dom) :
    ∃ k : Nat, k + seeds.length ≤ dom.length ∧
      ∀ x y, x ∈ dom → y ∈ dom →
        behavRefineEq acts guardB debitB next k x y = true →
        behavRefineEq acts guardB debitB next (k + 1) x y = true :=
  (behavRefineEq_refining acts guardB debitB next).steady_within
    (fun k x y _ _ => behavRefineEq_decided acts guardB debitB next k x y)
    hApart hSub

/-- **Unconditional Finite-Domain Endogenous Congruence Synthesis (`behavRefineEq_exists_congruent`):**
Eliminates the assumed `hStab` hypothesis of `behavRefineEq_stabilized_congruent`: given any finite
domain `dom` and initially pairwise-apart `seeds ⊆ dom`, there constructively exists a round
`k` with `k + seeds.length ≤ dom.length` at which `behavRefineEq ... k` is an equivalence,
congruent on `dom × acts` (and globally `MicroCongruent` when `dom` and `acts` cover), and
invariant on guards and debits (`0` axioms). -/
theorem behavRefineEq_exists_congruent {S Act : Type} (dom : List S) (acts : List Act)
    (guardB : S → Bool) (debitB : S → Act → Nat) (next : S → Act → S)
    (seeds : List S)
    (hApart : Becoming.DistinctUnder
      (fun x y => behavRefineEq acts guardB debitB next 0 x y = true) seeds)
    (hSub : ∀ x, x ∈ seeds → x ∈ dom) :
    ∃ k : Nat, k + seeds.length ≤ dom.length ∧
      let eqB := behavRefineEq acts guardB debitB next k
      BoolEquiv eqB ∧
      (∀ x y, x ∈ dom → y ∈ dom → eqB x y = true →
        ∀ a, a ∈ acts → eqB (next x a) (next y a) = true) ∧
      (∀ x y, eqB x y = true →
        guardB x = guardB y ∧ ∀ a, a ∈ acts → debitB x a = debitB y a) ∧
      ((∀ x, x ∈ dom) → (∀ a, a ∈ acts) → MicroCongruent next eqB) :=
  match behavRefineEq_stabilizes_within dom acts guardB debitB next seeds hApart hSub with
  | ⟨k, hBound, hStab⟩ =>
    ⟨k, hBound, behavRefineEq_stabilized_congruent dom acts guardB debitB next k hStab⟩

/-- Nonempty-domain corollary: any `x₀ ∈ dom` yields constructive stabilization within
`k ≤ dom.length - 1` rounds (`Becoming.DistinctUnder.single` + `le_pred_of_succ_le`). -/
theorem behavRefineEq_exists_congruent_nonempty {S Act : Type} (dom : List S) (acts : List Act)
    (guardB : S → Bool) (debitB : S → Act → Nat) (next : S → Act → S)
    {x₀ : S} (hx₀ : x₀ ∈ dom) :
    ∃ k : Nat, k ≤ dom.length - 1 ∧
      let eqB := behavRefineEq acts guardB debitB next k
      BoolEquiv eqB ∧
      (∀ x y, x ∈ dom → y ∈ dom → eqB x y = true →
        ∀ a, a ∈ acts → eqB (next x a) (next y a) = true) ∧
      (∀ x y, eqB x y = true →
        guardB x = guardB y ∧ ∀ a, a ∈ acts → debitB x a = debitB y a) ∧
      ((∀ x, x ∈ dom) → (∀ a, a ∈ acts) → MicroCongruent next eqB) :=
  match behavRefineEq_exists_congruent dom acts guardB debitB next [x₀]
      (Becoming.DistinctUnder.single x₀)
      (fun _ hMem => match ListTests.mem_cons_iff.mp hMem with
        | .inl hEq => hEq ▸ hx₀
        | .inr hNil => nomatch hNil) with
  | ⟨k, hBound, hRes⟩ => ⟨k, Becoming.le_pred_of_succ_le hBound, hRes⟩

end OpenOntology.ScaleCondensation
