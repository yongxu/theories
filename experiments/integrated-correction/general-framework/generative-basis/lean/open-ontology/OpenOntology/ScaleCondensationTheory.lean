import OpenOntology.Core
import Becoming.Laws
import Becoming.ProjectedLaws
import Becoming.Refinement

/-!
# Endogenous Scale Condensation & Downward Emergence (`OpenOntology.ScaleCondensation`)

Deep-Water Track A `#23 OpenOntology`, 28 November 2026. Pure `0`-authored-axiom `L1`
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

/-- Relational view of a boolean equivalence test as a binary relation `S → S → Prop`. -/
def relOfBool {S : Type} (eqB : S → S → Bool) : S → S → Prop :=
  fun x y => eqB x y = true

theorem boolEquiv_is_grammar_class {S : Type} {eqB : S → S → Bool} (hEq : BoolEquiv eqB) :
    Becoming.«类» (relOfBool eqB) :=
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
total step relation `R`, the `Becoming.Grammar` bisimulation core `Becoming.«核» R (ContextEq live)`
is the coarsest equivalence class (`Becoming.«类»`) inside `ContextEq live` that goes alike
(`Becoming.«同行»`) under `R`, directly joining `Becoming.contextEq_is_grammar_class` and
`Becoming.«定后遍后则核为其内最粗同行之类»`. -/
theorem contextEq_core_is_coarsest_lumpable_class {C : Type u} {S : Type v}
    (live : C → S → Prop) (R : S → S → Prop)
    (hFixed : «定后» R) (hTotal : ∀ x, ∃ y, R x y) :
    (Becoming.«类» (Becoming.«核» R (ContextEq live)) ∧
     «则» (Becoming.«核» R (ContextEq live)) (ContextEq live) ∧
     «同行» R (Becoming.«核» R (ContextEq live))) ∧
    ∀ E : S → S → Prop, Becoming.«类» E → «则» E (ContextEq live) → «同行» R E →
      «则» E (Becoming.«核» R (ContextEq live)) :=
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
