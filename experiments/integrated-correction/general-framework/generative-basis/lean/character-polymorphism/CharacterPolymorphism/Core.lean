import Becoming.Kernel.Modal
import Becoming.Kernel.FiniteCounting
import Becoming.PremiseRecognition
import Becoming.EvaluativeIndependence
import GenerativeViability.Core

/-!
# Character Polymorphism Core (`CharacterPolymorphism.Core`)

Pure `0`-axiom, `Init` + `Becoming.*` + `GenerativeViability.Core` formalization of the
structural laws and failure boundaries of polysemy and polymorphism (`0` Mathlib imports,
`0` authored axioms, `0` `propext`, `0` `Classical.choice`, `0` `Quot.sound`, `0` `sorry`,
`0` warnings).

Proves three structural pillars directly joined to the formal kernel:
1. **Law 1A — Contextual Side-Information Decoding & Confusability Lower Bounds:**
   - `FiberContextDisjoint`, `ContextualDecodeExact`, and `exactSummary_sense_join`
     (joining directly to `Becoming.Kernel.Modal.exactSummary_iff_fibers`).
   - Constructive executable decoder `decodeList` and exact biconditional
     `decodeList_exact_iff_fiber_disjoint`.
   - Confusability graph coloring (`PolysemyConf`, `ProperPolysemyColoring`,
     `PairwiseConfusable`, `confusability_coloring_iff_disjoint`) and clique inventory
     lower bound `confusable_clique_inventory_lower_bound` (calling
     `Becoming.Kernel.FiniteCounting.card_lower_bound_of_pairwise_sep`).
2. **Law 2A — Operator Orthogonal to Domain Factorization, Compression, Transfer, & Pareto Sweet Spot:**
   - `OpDomSense`, `HomonymTable`, `polyDescLen`, `homonymDescLen`, and strict
     `O(k) -> O(1)` compression saving `poly_compression_strict_saving`.
   - `OperatorAction`, `FactorsThroughOp`, `decodePoly`, `CrossDomainTransfer`, and
     `operator_transfer_sound`.
   - `CharSystem`, `polysemy_pareto_sweet_spot_sandwich` (directly calling
     `GenerativeViability.boundary_sweet_spot_sandwich`), and constructive witness
     `polysemy_sweet_spot_witness` (4 senses = 2 operators × 2 domains).
3. **Failure Boundaries & Both Firewalls:**
   - Fiber collision refutation (`collision_refutes_deterministic_decoder`,
     `collision_refutes_closed_cert` via `Becoming.Kernel.Modal.agree_refutes_closed_cert`).
   - Context under-determination (`context_underdetermination_breaks_decoding`,
     `finite_context_prefix_cannot_certify_disambiguation`, and Firewall 1 join
     `context_underdetermination_firewall1_join` via
     `Becoming.PremiseRecognition.passing_finite_monitors_never_entails_eternal_premise`).
   - False isomorphism / accidental homonym mis-transfer (`RespectsTransfer`,
     `false_isomorphism_breaks_transfer`, `accidental_homonym_decodable_yet_breaks_transfer`)
     and Firewall 2 joins (`lexical_law_not_entails_normative_target` via
     `Becoming.Kernel.Modal.ParamIndep.cannot_entail` and
     `polysemy_firewall2_not_entails_evaluative_order` via `Becoming.EvaluativeIndependence`).
   - Controlled high-dimensional superposition vs accidental collision separation
     (`MultiSenseUtility`, `collision_loses_utility`,
     `controlled_superposition_vs_accidental_collision_separation`).

Rule 2 note: Whether any empirical linguistic corpus, classical text, or trained model
satisfies these structural premises is an empirical correspondence question outside this
formal module.
-/

namespace CharacterPolymorphism.Core

open Becoming
open Becoming.Kernel.Modal
open Becoming.Kernel.FiniteCounting
open Becoming.PremiseRecognition
open Becoming.EvaluativeIndependence
open GenerativeViability

universe u v w x y

/-! ## Section 1: Law 1A — Contextual Side-Information Decoding & Confusability Bounds -/

/-- Two senses co-mapped to the same surface character never share a valid context. -/
def FiberContextDisjoint {M : Type u} {S : Type v} {C : Type w}
    (q : M → S) (Valid : M → C → Prop) : Prop :=
  ∀ m₁ m₂ c, q m₁ = q m₂ → Valid m₁ c → Valid m₂ c → m₁ = m₂

/-- A deterministic contextual decoder `D` recovers every valid sense from `(q m, c)`. -/
def ContextualDecodeExact {M : Type u} {S : Type v} {C : Type w}
    (D : S → C → Option M) (q : M → S) (Valid : M → C → Prop) : Prop :=
  ∀ m c, Valid m c → D (q m) c = some m

/-- Sense-query liveness predicate on `(M × C)` for the `Becoming.Kernel.Modal.ExactSummary` join. -/
def senseLive {M : Type u} {C : Type w} (Valid : M → C → Prop) : M → (M × C) → Prop :=
  fun m' mc => Valid mc.1 mc.2 ∧ mc.1 = m'

/-- Surface-character and context summary map `(m, c) ↦ (q m, c)`. -/
def charContextSummary {M : Type u} {S : Type v} {C : Type w} (q : M → S) :
    (M × C) → (S × C) :=
  fun mc => (q mc.1, mc.2)

/-- **Law 1A Kernel Join (`exactSummary_sense_join`):**
Instantiating `Becoming.Kernel.Modal.exactSummary_iff_fibers` with query index `C' := M`,
summarized state `S' := M × C`, `live := senseLive Valid`, and summary `charContextSummary q`:
`ExactSummary (senseLive Valid) (charContextSummary q)` holds iff every pair of co-mapped
senses at a shared context satisfies `ContextEq (senseLive Valid) (m₁, c) (m₂, c)`,
equivalently `(Valid m₁ c ↔ Valid m₂ c) ∧ (Valid m₁ c → m₁ = m₂)`. -/
theorem exactSummary_sense_join {M : Type u} {S : Type v} {C : Type w}
    (q : M → S) (Valid : M → C → Prop) :
    Becoming.Kernel.Modal.ExactSummary (senseLive Valid) (charContextSummary q) ↔
      ∀ m₁ m₂ c, q m₁ = q m₂ →
        Becoming.Kernel.Modal.ContextEq (senseLive Valid) (m₁, c) (m₂, c) ∧
          ((Valid m₁ c ↔ Valid m₂ c) ∧ (Valid m₁ c → m₁ = m₂)) := by
  have hKernel := Becoming.Kernel.Modal.exactSummary_iff_fibers (senseLive Valid) (charContextSummary q)
  refine hKernel.trans ⟨?_, ?_⟩
  · intro hFib m₁ m₂ c hqEq
    have hCtx : Becoming.Kernel.Modal.ContextEq (senseLive Valid) (m₁, c) (m₂, c) :=
      hFib (m₁, c) (m₂, c) (congrArg (fun s => (s, c)) hqEq)
    have h12 : Valid m₁ c → Valid m₂ c ∧ m₂ = m₁ := fun hv₁ =>
      (hCtx m₁).mp ⟨hv₁, rfl⟩
    have h21 : Valid m₂ c → Valid m₁ c := fun hv₂ =>
      ((hCtx m₂).mpr ⟨hv₂, rfl⟩).1
    exact ⟨hCtx, ⟨fun hv₁ => (h12 hv₁).1, h21⟩, fun hv₁ => (h12 hv₁).2.symm⟩
  · intro hAll mc₁ mc₂ hSumEq
    cases mc₁ with
    | mk m₁ c₁ =>
      cases mc₂ with
      | mk m₂ c₂ =>
        have hqEq : q m₁ = q m₂ := congrArg Prod.fst hSumEq
        have hcEq : c₁ = c₂ := congrArg Prod.snd hSumEq
        subst hcEq
        exact (hAll m₁ m₂ c₁ hqEq).1

/-- Any exact `senseLive` summary under `charContextSummary q` implies `FiberContextDisjoint`. -/
theorem exactSummary_implies_fiberContextDisjoint {M : Type u} {S : Type v} {C : Type w}
    (q : M → S) (Valid : M → C → Prop)
    (hExact : Becoming.Kernel.Modal.ExactSummary (senseLive Valid) (charContextSummary q)) :
    FiberContextDisjoint q Valid :=
  fun m₁ m₂ c hqEq hv₁ _ => ((exactSummary_sense_join q Valid).mp hExact m₁ m₂ c hqEq).2.2 hv₁

/-- Any exact contextual decoder forces `FiberContextDisjoint` via `Kernel.Modal.judge_alike_on`. -/
theorem contextualDecodeExact_implies_fiberContextDisjoint {M : Type u} {S : Type v} {C : Type w}
    {D : S → C → Option M} {q : M → S} {Valid : M → C → Prop}
    (hExact : ContextualDecodeExact D q Valid) :
    FiberContextDisjoint q Valid := by
  intro m₁ m₂ c hqEq hv₁ hv₂
  exact judge_alike_on
    (S := M × C) (Q := S × C) (W := Option M) (V := M)
    (reads := fun o a => o = some a) (same := Eq)
    (fun _ _ _ ha hb => Option.some.inj (ha.symm.trans hb))
    (D := fun mc => Valid mc.1 mc.2)
    (q := charContextSummary q)
    (f := Prod.fst)
    (judge := fun sc => D sc.1 sc.2)
    (fun mc hmc => hExact mc.1 mc.2 hmc)
    (m₁, c) (m₂, c) hv₁ hv₂ (congrArg (fun s => (s, c)) hqEq)

/-- Explicit executable finite-inventory contextual decoder using `List.find?`. -/
def decodeList {M : Type u} {S : Type v} {C : Type w}
    (ms : List M) (q : M → S) (eqS : S → S → Bool) (validB : M → C → Bool)
    (s : S) (c : C) : Option M :=
  ms.find? (fun m => eqS (q m) s && validB m c)

/-- **Law 1A Executable Biconditional (`decodeList_exact_iff_fiber_disjoint`):**
Over any listed sense inventory `ms` with sound-and-complete character equality `eqS` and
boolean validity `validB`, `decodeList` decodes every valid sense in `ms` losslessly iff
co-mapped valid senses in `ms` never share a context. -/
theorem decodeList_exact_iff_fiber_disjoint {M : Type u} {S : Type v} {C : Type w}
    (ms : List M) (q : M → S) (eqS : S → S → Bool)
    (hEqS : ∀ s₁ s₂, eqS s₁ s₂ = true ↔ s₁ = s₂)
    (validB : M → C → Bool) :
    (∀ m c, m ∈ ms → validB m c = true → decodeList ms q eqS validB (q m) c = some m) ↔
      (∀ m₁ m₂ c, m₁ ∈ ms → m₂ ∈ ms → q m₁ = q m₂ →
        validB m₁ c = true → validB m₂ c = true → m₁ = m₂) := by
  constructor
  · intro hDec m₁ m₂ c hm₁ hm₂ hqEq hv₁ hv₂
    have h1 : decodeList ms q eqS validB (q m₁) c = some m₁ := hDec m₁ c hm₁ hv₁
    have h2 : decodeList ms q eqS validB (q m₁) c = some m₂ := hqEq ▸ hDec m₂ c hm₂ hv₂
    exact Option.some.inj (h1.symm.trans h2)
  · intro hDisj m c hm hvm
    unfold decodeList
    cases hFind : ms.find? (fun m' => eqS (q m') (q m) && validB m' c) with
    | none =>
      have hFalse : (eqS (q m) (q m) && validB m c) = false :=
        ListTests.find_none_iff.mp hFind m hm
      have hTrue : (eqS (q m) (q m) && validB m c) = true :=
        ListTests.and_true_iff.mpr ⟨(hEqS (q m) (q m)).mpr rfl, hvm⟩
      exact Bool.noConfusion (hTrue.symm.trans hFalse)
    | some m' =>
      have hm' : m' ∈ ms := ListTests.mem_of_find_some hFind
      have hPred : (eqS (q m') (q m) && validB m' c) = true :=
        ListTests.find_some (p := fun z => eqS (q z) (q m) && validB z c) hFind
      have hBoth := ListTests.and_true_iff.mp hPred
      have hqEq : q m' = q m := (hEqS (q m') (q m)).mp hBoth.1
      have hEqM : m' = m := hDisj m' m c hm' hm hqEq hBoth.2 hvm
      exact congrArg some hEqM

/-- Contextual confusability relation on senses: equal or sharing at least one valid context. -/
def PolysemyConf {M : Type u} {C : Type w} (Valid : M → C → Prop) (m₁ m₂ : M) : Prop :=
  m₁ = m₂ ∨ ∃ c, Valid m₁ c ∧ Valid m₂ c

/-- A character map `q` properly colors `PolysemyConf Valid` when co-mapped confusable senses agree. -/
def ProperPolysemyColoring {M : Type u} {S : Type v} {C : Type w}
    (q : M → S) (Valid : M → C → Prop) : Prop :=
  ∀ m₁ m₂, PolysemyConf Valid m₁ m₂ → q m₁ = q m₂ → m₁ = m₂

/-- A sense list `clique` is pairwise confusable when every two distinct members share a valid context. -/
def PairwiseConfusable {M : Type u} {C : Type w} (Valid : M → C → Prop) (clique : List M) : Prop :=
  ∀ m₁ m₂, m₁ ∈ clique → m₂ ∈ clique → m₁ ≠ m₂ → ∃ c, Valid m₁ c ∧ Valid m₂ c

/-- **Confusability Coloring Equivalence (`confusability_coloring_iff_disjoint`):**
`q` properly colors the contextual confusability graph iff `q` is fiber-context disjoint. -/
theorem confusability_coloring_iff_disjoint {M : Type u} {S : Type v} {C : Type w}
    (q : M → S) (Valid : M → C → Prop) :
    ProperPolysemyColoring q Valid ↔ FiberContextDisjoint q Valid :=
  ⟨fun hCol m₁ m₂ c hqEq hv₁ hv₂ => hCol m₁ m₂ (.inr ⟨c, hv₁, hv₂⟩) hqEq,
   fun hDisj m₁ m₂ hConf hqEq =>
     match hConf with
     | .inl hEq => hEq
     | .inr ⟨c, hv₁, hv₂⟩ => hDisj m₁ m₂ c hqEq hv₁ hv₂⟩

/-- Helper converting `Distinct` into `DistinctUnder (fun a b => ¬ (a ≠ b))` with zero axioms. -/
theorem distinctUnder_not_ne_of_distinct {α : Type u} :
    ∀ {xs : List α}, Distinct xs → DistinctUnder (fun a b => ¬ (a ≠ b)) xs
  | [], _ => trivial
  | _ :: _, ⟨hFresh, hRest⟩ =>
    ⟨fun _ hy hNotNe => hNotNe (fun hEq => hFresh (hEq ▸ hy)),
     distinctUnder_not_ne_of_distinct hRest⟩

/-- **Law 1A Confusable Clique Lower Bound (`confusable_clique_inventory_lower_bound`):**
Every duplicate-free pairwise-confusable sense clique mapped into `charAlphabet` under
`FiberContextDisjoint q Valid` forces `clique.length ≤ charAlphabet.length`, proved directly
by `Becoming.Kernel.FiniteCounting.card_lower_bound_of_pairwise_sep` with `0` axioms and
no decidable-equality premise on `M`. -/
theorem confusable_clique_inventory_lower_bound {M : Type u} {S : Type v} {C : Type w}
    (q : M → S) (Valid : M → C → Prop)
    (clique : List M) (charAlphabet : List S)
    (hDist : Distinct clique)
    (hClique : PairwiseConfusable Valid clique)
    (hDisj : FiberContextDisjoint q Valid)
    (hCover : ∀ m, m ∈ clique → q m ∈ charAlphabet) :
    clique.length ≤ charAlphabet.length :=
  card_lower_bound_of_pairwise_sep
    (R := fun a b : M => ¬ (a ≠ b))
    (fun _ hNe => hNe rfl)
    (fun h hNe => h hNe.symm)
    (distinctUnder_not_ne_of_distinct hDist)
    q
    hCover
    (fun m₁ m₂ hm₁ hm₂ hqEq hNe =>
      match hClique m₁ m₂ hm₁ hm₂ hNe with
      | ⟨c, hv₁, hv₂⟩ => hNe (hDisj m₁ m₂ c hqEq hv₁ hv₂))

/-! ## Section 2: Law 2A — Operator ⊥ Domain Factorization, Compression, Transfer, & Pareto Sweet Spot -/

/-- Structured sense factored into an invariant operator axis and a carrier/domain axis. -/
abbrev OpDomSense (Op : Type u) (Dom : Type v) := Op × Dom

/-- Unstructured homonym table assigning surface codes independently across `(op, dom)` pairs. -/
structure HomonymTable (Op : Type u) (Dom : Type v) (S : Type w) where
  encode : OpDomSense Op Dom → S

/-- Description length of a polymorphic encoding sharing `O(1)` operator specification across domains. -/
def polyDescLen (opCost domCost : Nat) : Nat := opCost + domCost

/-- Description length of an unfactored homonym table storing `k` independent operator entries. -/
def homonymDescLen (k opCost domCost : Nat) : Nat := k * opCost + domCost

/-- **Law 2A Strict Compression Saving (`poly_compression_strict_saving`):**
Whenever an operator recurs across `k ≥ 2` domains with positive operator description length
`0 < opCost`, polymorphic factorization strictly compresses description length (`O(k) → O(1)`). -/
theorem poly_compression_strict_saving (k opCost domCost : Nat)
    (hk : 2 ≤ k) (hOp : 0 < opCost) :
    polyDescLen opCost domCost < homonymDescLen k opCost domCost := by
  have hMulLe : 2 * opCost ≤ k * opCost := Nat.mul_le_mul_right opCost hk
  have hTwo : 2 * opCost = opCost + opCost := Naturals.two_mul opCost
  have hOpLtTwo : opCost < 2 * opCost := hTwo.symm ▸ Nat.lt_add_of_pos_right hOp
  have hOpLtK : opCost < k * opCost := Nat.lt_of_lt_of_le hOpLtTwo hMulLe
  exact Nat.add_lt_add_right hOpLtK domCost

/-- Domain-indexed operational semantics of an operator across carrier domains. -/
structure OperatorAction (Op : Type u) (Dom : Type v) (Out : Type w) where
  apply : Op → Dom → Out

/-- A character encoding `q` factors orthogonally through the operator axis. -/
def FactorsThroughOp {Op : Type u} {Dom : Type v} {S : Type w}
    (q : OpDomSense Op Dom → S) (encodeOp : Op → S) : Prop :=
  ∀ o d, q (o, d) = encodeOp o

/-- Factored polymorphic decoder reading the operator from surface `s` and domain from context `c`. -/
def decodePoly {Op : Type u} {Dom : Type v} {S : Type w} {C : Type x}
    (decodeOp : S → Option Op) (domOf : C → Dom)
    (s : S) (c : C) : Option (OpDomSense Op Dom) :=
  match decodeOp s with
  | none => none
  | some o => some (o, domOf c)

/-- Cross-domain transfer property: a character observed on domain `d₁` transfers losslessly
to any context `c₂` carrying domain `domOf c₂`, preserving `OperatorAction`. -/
def CrossDomainTransfer {Op : Type u} {Dom : Type v} {S : Type w} {C : Type x} {Out : Type y}
    (q : OpDomSense Op Dom → S) (act : OperatorAction Op Dom Out)
    (D_poly : S → C → Option (OpDomSense Op Dom)) (domOf : C → Dom) : Prop :=
  ∀ o d₁ c₂,
    D_poly (q (o, d₁)) c₂ = some (o, domOf c₂) ∧
    (D_poly (q (o, d₁)) c₂).map (fun od => act.apply od.1 od.2) = some (act.apply o (domOf c₂))

/-- **Law 2A Sound Cross-Domain Operator Transfer (`operator_transfer_sound`):**
If `q (o, d) = encodeOp o` and `decodeOp (encodeOp o) = some o`, then `decodePoly decodeOp domOf`
satisfies `CrossDomainTransfer` (and in particular on direct domain contexts,
`decodePoly decodeOp id (q (o, d₁)) d₂ = some (o, d₂)`). -/
theorem operator_transfer_sound {Op : Type u} {Dom : Type v} {S : Type w} {C : Type x} {Out : Type y}
    (q : OpDomSense Op Dom → S) (encodeOp : Op → S) (decodeOp : S → Option Op)
    (domOf : C → Dom) (act : OperatorAction Op Dom Out)
    (hFactor : FactorsThroughOp q encodeOp)
    (hInv : ∀ o, decodeOp (encodeOp o) = some o) :
    CrossDomainTransfer q act (decodePoly decodeOp domOf) domOf ∧
      (∀ (o : Op) (d₁ d₂ : Dom), decodePoly decodeOp (@id Dom) (q (o, d₁)) d₂ = some (o, d₂)) := by
  constructor
  · intro o d₁ c₂
    have hDec : decodePoly decodeOp domOf (q (o, d₁)) c₂ = some (o, domOf c₂) := by
      unfold decodePoly
      rw [hFactor o d₁, hInv o]
    refine ⟨hDec, ?_⟩
    rw [hDec]
    rfl
  · intro o d₁ d₂
    unfold decodePoly
    rw [hFactor o d₁, hInv o]
    rfl

/-! ### Pareto Sweet-Spot Sandwich (`GenerativeViability.Core` Join) -/

/-- Finite character-inventory system balancing contextual disambiguation debit against
monotone character-inventory upkeep draw. -/
structure CharSystem (M Act : Type) where
  xs : List M
  hNe : xs ≠ []
  acts : List Act
  disambigDebit : M → Act → Becoming.EndogenousHeadroomDP.ExtNat
  inventoryDraw : Partition M → Nat
  hInventoryMono : ∀ O₁ O₂,
    classCount xs O₁ ≤ classCount xs O₂ → inventoryDraw O₁ ≤ inventoryDraw O₂

/-- **Law 2A Pareto Sweet-Spot Sandwich (`polysemy_pareto_sweet_spot_sandwich`):**
Directly invokes `GenerativeViability.boundary_sweet_spot_sandwich`: when an overly coarse
encoding `O_coarse` breaks disambiguation headroom and an overly fine 1-to-1 encoding `O_fine`
breaks inventory upkeep headroom (`R_max < floor + inventoryDraw O_fine`), any viable
polymorphic encoding `O_star` refining `O_coarse` lies strictly in the interior:
`classCount sys.xs O_coarse < classCount sys.xs O_star < classCount sys.xs O_fine`. -/
theorem polysemy_pareto_sweet_spot_sandwich {M Act : Type}
    (sys : CharSystem M Act)
    (O_coarse O_star O_fine : Partition M) (floor R_max : Nat)
    (hCoarseFail : ∃ x, x ∈ sys.xs ∧
      ExtLt (.fin R_max)
        (Becoming.EndogenousHeadroomDP.extAdd (.fin floor)
          (fiberHeadroom sys.xs sys.acts sys.disambigDebit O_coarse (O_coarse.obs x))))
    (hFineFail : R_max < floor + sys.inventoryDraw O_fine)
    (hViable : Becoming.EndogenousHeadroomDP.ExtLe
      (Becoming.EndogenousHeadroomDP.extAdd (.fin floor)
        (worstTotalBurden sys.xs sys.acts sys.disambigDebit sys.inventoryDraw O_star))
      (.fin R_max))
    (hRefCoarse : Refines sys.xs O_star O_coarse) :
    (∃ x, x ∈ sys.xs ∧
      ExtLt (.fin R_max)
        (Becoming.EndogenousHeadroomDP.extAdd (.fin floor)
          (totalBurden sys.xs sys.acts sys.disambigDebit sys.inventoryDraw O_coarse (O_coarse.obs x)))) ∧
    (∀ x, x ∈ sys.xs →
      ExtLt (.fin R_max)
        (Becoming.EndogenousHeadroomDP.extAdd (.fin floor)
          (totalBurden sys.xs sys.acts sys.disambigDebit sys.inventoryDraw O_fine (O_fine.obs x)))) ∧
    classCount sys.xs O_coarse < classCount sys.xs O_star ∧
    classCount sys.xs O_star < classCount sys.xs O_fine := by
  have hSand := boundary_sweet_spot_sandwich sys.xs sys.hNe sys.acts sys.disambigDebit
    sys.inventoryDraw sys.hInventoryMono O_coarse O_star O_fine floor R_max
    hCoarseFail hFineFail hViable hRefCoarse
  exact hSand

/-- Four-sense benchmark (`2` operators × `2` domains) for the constructive sweet-spot witness. -/
def fourSenseList : List (OpDomSense Bool Bool) :=
  [(false, false), (false, true), (true, false), (true, true)]

/-- Disambiguation debit: matching operator action draws `1`, mismatched operator draws `7`. -/
def fourSenseDebit (od : OpDomSense Bool Bool) (a : Bool) : Becoming.EndogenousHeadroomDP.ExtNat :=
  if CoreHelpers.boolEq od.1 a then .fin 1 else .fin 7

/-- Linear inventory upkeep draw `2 * classCount`. -/
def fourSenseInventoryDraw (O : Partition (OpDomSense Bool Bool)) : Nat :=
  2 * classCount fourSenseList O

/-- Concrete `CharSystem` over `fourSenseList`. -/
def fourSenseCharSystem : CharSystem (OpDomSense Bool Bool) Bool where
  xs := fourSenseList
  hNe := fun h => nomatch h
  acts := [false, true]
  disambigDebit := fourSenseDebit
  inventoryDraw := fourSenseInventoryDraw
  hInventoryMono := fun _ _ hLe => Nat.mul_le_mul_left 2 hLe

/-- Overly coarse partition collapsing all 4 senses onto 1 character. -/
def partCoarse : Partition (OpDomSense Bool Bool) :=
  ⟨fun _ => 0, 1⟩

/-- Polymorphic sweet-spot partition factoring 4 senses onto 2 operator-indexed characters. -/
def partPolyStar : Partition (OpDomSense Bool Bool) :=
  ⟨fun od => if od.1 then 1 else 0, 2⟩

/-- Overly fine 1-to-1 partition assigning 4 distinct characters (zero polymorphism). -/
def partFine : Partition (OpDomSense Bool Bool) :=
  ⟨fun od => (if od.1 then 2 else 0) + (if od.2 then 1 else 0), 4⟩

/-- Named summary structure for the constructive sweet-spot witness. -/
structure SweetSpotWitnessSummary where
  coarseCount : classCount fourSenseList partCoarse = 1
  starCount : classCount fourSenseList partPolyStar = 2
  fineCount : classCount fourSenseList partFine = 4
  coarseFails : ∃ x, x ∈ fourSenseList ∧
    ExtLt (.fin 6)
      (Becoming.EndogenousHeadroomDP.extAdd (.fin 0)
        (totalBurden fourSenseList [false, true] fourSenseDebit fourSenseInventoryDraw partCoarse (partCoarse.obs x)))
  fineFails : ∀ x, x ∈ fourSenseList →
    ExtLt (.fin 6)
      (Becoming.EndogenousHeadroomDP.extAdd (.fin 0)
        (totalBurden fourSenseList [false, true] fourSenseDebit fourSenseInventoryDraw partFine (partFine.obs x)))
  starViable : Becoming.EndogenousHeadroomDP.ExtLe
    (Becoming.EndogenousHeadroomDP.extAdd (.fin 0)
      (worstTotalBurden fourSenseList [false, true] fourSenseDebit fourSenseInventoryDraw partPolyStar))
    (.fin 6)
  strictInterior :
    classCount fourSenseList partCoarse < classCount fourSenseList partPolyStar ∧
    classCount fourSenseList partPolyStar < classCount fourSenseList partFine

/-- **Constructive Non-Vacuity Witness (`polysemy_sweet_spot_witness`):**
Over 4 senses (`2` operators × `2` domains) at `floor = 0, R_max = 6`, `partCoarse` (1 char)
fails disambiguation (`7 > 6`), `partFine` (4 chars) fails upkeep (`8 > 6`), and polymorphic
`partPolyStar` (2 chars) is viable (`5 ≤ 6`) strictly inside `1 < 2 < 4`. -/
theorem polysemy_sweet_spot_witness : SweetSpotWitnessSummary := by
  have hCoarseEval :
      ExtLt (.fin 6)
        (Becoming.EndogenousHeadroomDP.extAdd (.fin 0)
          (fiberHeadroom fourSenseCharSystem.xs fourSenseCharSystem.acts
            fourSenseCharSystem.disambigDebit partCoarse (partCoarse.obs (false, false)))) :=
    Eq.refl true
  have hCoarseFail : ∃ x, x ∈ fourSenseCharSystem.xs ∧
      ExtLt (.fin 6)
        (Becoming.EndogenousHeadroomDP.extAdd (.fin 0)
          (fiberHeadroom fourSenseCharSystem.xs fourSenseCharSystem.acts
            fourSenseCharSystem.disambigDebit partCoarse (partCoarse.obs x))) :=
    ⟨(false, false), .head _, hCoarseEval⟩
  have hFineFail : 6 < 0 + fourSenseCharSystem.inventoryDraw partFine :=
    Nat.lt_succ_of_le (Nat.le_succ 6)
  have hViable : Becoming.EndogenousHeadroomDP.ExtLe
      (Becoming.EndogenousHeadroomDP.extAdd (.fin 0)
        (worstTotalBurden fourSenseCharSystem.xs fourSenseCharSystem.acts
          fourSenseCharSystem.disambigDebit fourSenseCharSystem.inventoryDraw partPolyStar))
      (.fin 6) := rfl
  have hRef : Refines fourSenseCharSystem.xs partPolyStar partCoarse :=
    fun _ _ _ _ _ => rfl
  have hSand := polysemy_pareto_sweet_spot_sandwich fourSenseCharSystem
    partCoarse partPolyStar partFine 0 6 hCoarseFail hFineFail hViable hRef
  exact {
    coarseCount := rfl
    starCount := rfl
    fineCount := rfl
    coarseFails := hSand.1
    fineFails := hSand.2.1
    starViable := hViable
    strictInterior := ⟨hSand.2.2.1, hSand.2.2.2⟩
  }

/-! ## Section 3: Failure Boundaries & Firewalls 1 and 2 -/

/-- **Failure Boundary 1A — Fiber Collision Refutes Every Deterministic Decoder
(`collision_refutes_deterministic_decoder`):**
If two distinct senses share both character surface and a valid context, NO deterministic
decoder `D : S → C → Option M` satisfies `ContextualDecodeExact D q Valid`. -/
theorem collision_refutes_deterministic_decoder {M : Type u} {S : Type v} {C : Type w}
    (q : M → S) (Valid : M → C → Prop)
    (hColl : ∃ m₁ m₂ c, m₁ ≠ m₂ ∧ q m₁ = q m₂ ∧ Valid m₁ c ∧ Valid m₂ c) :
    ¬ ∃ D : S → C → Option M, ContextualDecodeExact D q Valid := by
  obtain ⟨m₁, m₂, c, hNe, hqEq, hv₁, hv₂⟩ := hColl
  intro ⟨D, hExact⟩
  exact merged_refutes_judge
    (S := M × C) (Q := S × C) (W := Option M) (V := M)
    (reads := fun o a => o = some a) (same := Eq)
    (fun _ _ _ ha hb => Option.some.inj (ha.symm.trans hb))
    (D := fun mc => Valid mc.1 mc.2)
    (q := charContextSummary q) (f := Prod.fst)
    (s := (m₁, c)) (t := (m₂, c))
    hv₁ hv₂ (congrArg (fun s => (s, c)) hqEq) hNe
    ⟨fun sc => D sc.1 sc.2, fun mc hmc => hExact mc.1 mc.2 hmc⟩

/-- **Failure Boundary 1B — `agree_refutes_closed_cert` Kernel Join (`collision_refutes_closed_cert`):**
At any fiber collision `(m₁, c)` vs `(m₂, c)` with `m₁ ≠ m₂` and `q m₁ = q m₂`, every
`(q, c)`-summary-closed certificate `cert` for sense `m₁` fails soundness, fails completeness,
or cannot satisfy both, directly via `Becoming.Kernel.Modal.agree_refutes_closed_cert`. -/
theorem collision_refutes_closed_cert {M : Type u} {S : Type v} {C : Type w}
    (q : M → S) {m₁ m₂ : M} {c : C}
    (hNe : m₁ ≠ m₂) (hqEq : q m₁ = q m₂)
    (cert : (M × C) → Prop)
    (hClosed : Closed (fun mc₁ mc₂ : M × C => charContextSummary q mc₁ = charContextSummary q mc₂) cert) :
    ((∀ mc, cert mc → mc.1 = m₁) → ¬ cert (m₁, c)) ∧
    ((∀ mc, mc.1 = m₁ → cert mc) → cert (m₂, c)) ∧
    ¬ ((∀ mc, mc.1 = m₁ → cert mc) ∧ (∀ mc, cert mc → mc.1 = m₁)) :=
  agree_refutes_closed_cert
    (Agree := fun mc₁ mc₂ : M × C => charContextSummary q mc₁ = charContextSummary q mc₂)
    (PropU := fun mc : M × C => mc.1 = m₁)
    (u₁ := (m₁, c)) (u₂ := (m₂, c))
    (congrArg (fun s => (s, c)) hqEq)
    rfl
    (fun h => hNe h.symm)
    cert
    hClosed

/-- **Failure Boundary 2A — Context Under-Determination (`context_underdetermination_breaks_decoding`):**
When an observable context projection `π_C : C_full → C_obs` merges two full contexts `c₁, c₂`
separating distinct co-mapped senses `m₁ ≠ m₂`, no `π_C`-measurable decoder `D_obs` succeeds. -/
theorem context_underdetermination_breaks_decoding
    {M : Type u} {S : Type v} {C_full : Type w} {C_obs : Type x}
    (q : M → S) (π_C : C_full → C_obs) (ValidFull : M → C_full → Prop)
    {m₁ m₂ : M} {c₁ c₂ : C_full}
    (hNe : m₁ ≠ m₂) (hqEq : q m₁ = q m₂)
    (hv₁ : ValidFull m₁ c₁) (hv₂ : ValidFull m₂ c₂)
    (hMerge : π_C c₁ = π_C c₂) :
    ¬ ∃ D_obs : S → C_obs → Option M,
        ∀ m c, ValidFull m c → D_obs (q m) (π_C c) = some m := by
  intro ⟨D_obs, hDec⟩
  have hPairEq : (q m₁, π_C c₁) = (q m₂, π_C c₂) :=
    (congrArg (fun s => (s, π_C c₁)) hqEq).trans (congrArg (fun o => (q m₂, o)) hMerge)
  exact merged_refutes_judge
    (S := M × C_full) (Q := S × C_obs) (W := Option M) (V := M)
    (reads := fun o a => o = some a) (same := Eq)
    (fun _ _ _ ha hb => Option.some.inj (ha.symm.trans hb))
    (D := fun mc => ValidFull mc.1 mc.2)
    (q := fun mc => (q mc.1, π_C mc.2)) (f := Prod.fst)
    (s := (m₁, c₁)) (t := (m₂, c₂))
    hv₁ hv₂ hPairEq hNe
    ⟨fun so => D_obs so.1 so.2, fun mc hmc => hDec mc.1 mc.2 hmc⟩

/-- Stream-level eternal disambiguation premise: every time step stays inside the unambiguous subset. -/
def StreamDisambiguated {M S C : Type} (q : M → S) (Valid : M → C → Prop)
    (tr : Nat → M × C) : Prop :=
  ∀ t, Valid (tr t).1 (tr t).2 ∧
    ∀ m', q m' = q (tr t).1 → Valid m' (tr t).2 → m' = (tr t).1

/-- **Failure Boundary 2B — Finite Context Prefix Indistinguishability (`finite_context_prefix_cannot_certify_disambiguation`):**
For any finite horizon `T`, if a clean sense-context stream `trGood` satisfies `StreamDisambiguated`
forever and `trBad` agrees with `trGood` on `0..T` under observation `obs` (even if `trBad`
collides after `T`), every sound `PremiseMonitor` passes `trBad` throughout `0..T` with
`Undecided.Value.u` verdict (never `.t`), directly via `PremiseRecognition.no_green_light_from_agreement`. -/
theorem finite_context_prefix_cannot_certify_disambiguation
    {M S C Obs : Type} (q : M → S) (Valid : M → C → Prop)
    (obs : (M × C) → Obs) (T : Nat)
    (trGood trBad : Nat → M × C)
    (hGood : StreamDisambiguated q Valid trGood)
    (hAgree : ∀ t, t ≤ T → obs (trGood t) = obs (trBad t))
    (m : PremiseMonitor Obs)
    (hSound : MonitorSound (StreamDisambiguated q Valid) obs m) :
    ∀ t, t ≤ T →
      m.refutes (tracePrefix (upStreamOf obs trBad) t) = false ∧
      monitorVerdict m (tracePrefix (upStreamOf obs trBad) t) = .u ∧
      monitorVerdict m (tracePrefix (upStreamOf obs trBad) t) ≠ .t :=
  no_green_light_from_agreement (StreamDisambiguated q Valid) obs T trGood trBad hGood hAgree m hSound

/-- **Failure Boundary 2C — Firewall 1 Join (`context_underdetermination_firewall1_join`):**
Joins context under-determination and finite-prefix non-certification directly to the kernel's
No-Green-Light anti-theorem `Becoming.PremiseRecognition.passing_finite_monitors_never_entails_eternal_premise`:
passing sound finite monitors through horizon `T` never certifies eternal premise satisfaction. -/
theorem context_underdetermination_firewall1_join
    (upStream : Nat → Nat) (drainMax T : Nat) :
    (∃ trGood trBad : Nat → ConePlantState,
      (∀ t, t ≤ T → trGood t = trBad t) ∧
      conePlantPremise drainMax trGood ∧
      (∀ k, ¬ (0 < (trBad (T + 1 + k)).downReserve ∧ (trBad (T + 1 + k)).downBreach = false ∧
        (trBad (T + 1 + k)).downReserve - (trBad (T + 1 + k + 1)).downReserve ≤ drainMax)) ∧
      (∀ m : PremiseMonitor Nat, MonitorSound (conePlantPremise drainMax) conePlantUpObs m →
        ∀ t, t ≤ T → m.refutes (tracePrefix (upStreamOf conePlantUpObs trBad) t) = false ∧
          monitorVerdict m (tracePrefix (upStreamOf conePlantUpObs trBad) t) = .u)) ∧
    (∀ (M S C_full C_obs : Type) (q : M → S) (π_C : C_full → C_obs)
      (ValidFull : M → C_full → Prop) (m₁ m₂ : M) (c₁ c₂ : C_full),
      m₁ ≠ m₂ → q m₁ = q m₂ → ValidFull m₁ c₁ → ValidFull m₂ c₂ → π_C c₁ = π_C c₂ →
      ¬ ∃ D_obs : S → C_obs → Option M,
        ∀ m c, ValidFull m c → D_obs (q m) (π_C c) = some m) := by
  have hPrem := passing_finite_monitors_never_entails_eternal_premise upStream drainMax T
  obtain ⟨trGood, trBad, hAgree, hGood, hBad, hUp, _⟩ := hPrem.1
  refine ⟨⟨trGood, trBad, hAgree, hGood, hBad, hUp⟩, ?_⟩
  intro M S C_full C_obs q π_C ValidFull m₁ m₂ c₁ c₂ hNe hqEq hv₁ hv₂ hMerge
  exact context_underdetermination_breaks_decoding q π_C ValidFull hNe hqEq hv₁ hv₂ hMerge

/-- Cross-domain transfer consistency predicate for a decoder on `OpDomSense Op Dom`. -/
def RespectsTransfer {Op : Type u} {Dom : Type v} {S : Type w}
    (q : OpDomSense Op Dom → S) (D : S → Dom → Option (OpDomSense Op Dom)) : Prop :=
  ∀ o d₁ d₂, D (q (o, d₁)) d₂ = some (o, d₂)

/-- **Failure Boundary 3A — False Isomorphism Refutes Transfer (`false_isomorphism_breaks_transfer`):**
Whenever an accidental homonym co-maps two distinct operators across domains
(`q (o₁, d₁) = q (o₂, d₂)` with `o₁ ≠ o₂`), NO decoder `D` satisfies `RespectsTransfer q D`. -/
theorem false_isomorphism_breaks_transfer {Op : Type u} {Dom : Type v} {S : Type w}
    (q : OpDomSense Op Dom → S) {o₁ o₂ : Op} {d₁ d₂ : Dom}
    (hNe : o₁ ≠ o₂) (hCollideOp : q (o₁, d₁) = q (o₂, d₂)) :
    ¬ ∃ D : S → Dom → Option (OpDomSense Op Dom), RespectsTransfer q D := by
  intro ⟨D, hTrans⟩
  have h1 : D (q (o₁, d₁)) d₂ = some (o₁, d₂) := hTrans o₁ d₁ d₂
  have h2 : D (q (o₁, d₁)) d₂ = some (o₂, d₂) := hCollideOp ▸ hTrans o₂ d₂ d₂
  have hPair : (o₁, d₂) = (o₂, d₂) := Option.some.inj (h1.symm.trans h2)
  exact hNe (congrArg Prod.fst hPair)

/-- Accidental homonym table merging `(false, false)` and `(true, true)` onto character `true`
while assigning off-diagonal pairs to `false`. -/
def accidentalHomonymTable : HomonymTable Bool Bool Bool :=
  ⟨fun od => CoreHelpers.boolEq od.1 od.2⟩

/-- Domain-disjoint contextual validity for the accidental homonym witness:
in domain `false` only operator `false` is valid; in domain `true` only operator `true` is valid. -/
def accidentalHomonymValid (od : OpDomSense Bool Bool) (c : Bool) : Prop :=
  od.1 = od.2 ∧ od.2 = c

/-- **Law 1 vs Law 2 Separation Witness (`accidental_homonym_decodable_yet_breaks_transfer`):**
The accidental homonym `accidentalHomonymTable` satisfies Law 1 (`FiberContextDisjoint` holds
because contexts cleanly separate the two domains), YET refutes Law 2 cross-domain transfer
(`¬ ∃ D, RespectsTransfer`). -/
theorem accidental_homonym_decodable_yet_breaks_transfer :
    FiberContextDisjoint accidentalHomonymTable.encode accidentalHomonymValid ∧
    ¬ ∃ D : Bool → Bool → Option (OpDomSense Bool Bool),
        RespectsTransfer accidentalHomonymTable.encode D := by
  constructor
  · intro od₁ od₂ c _ hv₁ hv₂
    cases od₁ with
    | mk o₁ d₁ =>
      cases od₂ with
      | mk o₂ d₂ =>
        have hd₁ : d₁ = c := hv₁.2
        have hd₂ : d₂ = c := hv₂.2
        have ho₁ : o₁ = c := hv₁.1.trans hd₁
        have ho₂ : o₂ = c := hv₂.1.trans hd₂
        have ho : o₁ = o₂ := ho₁.trans ho₂.symm
        have hd : d₁ = d₂ := hd₁.trans hd₂.symm
        rw [ho, hd]
  · exact false_isomorphism_breaks_transfer accidentalHomonymTable.encode
      (o₁ := false) (o₂ := true) (d₁ := false) (d₂ := true)
      Bool.noConfusion rfl

/-- Bundled lexical encoding dynamics for Stratum-1 structural laws (independent of Stratum-3 norms). -/
structure LexicalEncodingDynamics (M : Type u) (S : Type v) (C : Type w) where
  encode : M → S
  valid : M → C → Prop

/-- Structural lexical property asserting fiber-context disjointness on `LexicalEncodingDynamics`. -/
def LexicalDisjointLaw {M : Type u} {S : Type v} {C : Type w}
    (d : LexicalEncodingDynamics M S C) : Prop :=
  FiberContextDisjoint d.encode d.valid

/-- **Failure Boundary 3B — Firewall 2 General Schema (`lexical_law_not_entails_normative_target`):**
Any parameter-independent lexical law (`ParamIndep law`) over `LexicalEncodingDynamics` that
holds on a witness `(d, v)` can NEVER entail a normative target `Target : V → Prop` admitting
a counter-parameter `v₀` with `¬ Target v₀` (directly calling `Becoming.Kernel.Modal.ParamIndep.cannot_entail`). -/
theorem lexical_law_not_entails_normative_target
    {M : Type u} {S : Type v} {C : Type w} {V : Type x}
    {law : LexicalEncodingDynamics M S C → V → Prop}
    (hInd : ParamIndep law) {Target : V → Prop}
    {d : LexicalEncodingDynamics M S C} {v : V} (hHolds : law d v)
    {v₀ : V} (hFails : ¬ Target v₀) :
    ¬ (∀ d' v', law d' v' → Target v') :=
  ParamIndep.cannot_entail hInd hHolds hFails

/-- Concrete lexical encoding witness satisfying `LexicalDisjointLaw`. -/
def polysemyLexicalWitness : LexicalEncodingDynamics (OpDomSense Bool Bool) Bool Bool where
  encode := Prod.fst
  valid := fun od c => od.2 = c

theorem polysemyLexicalWitness_disjoint : LexicalDisjointLaw polysemyLexicalWitness := by
  intro od₁ od₂ c hq hv₁ hv₂
  cases od₁ with
  | mk o₁ d₁ =>
    cases od₂ with
    | mk o₂ d₂ =>
      have ho : o₁ = o₂ := hq
      have hd : d₁ = d₂ := hv₁.trans hv₂.symm
      rw [ho, hd]

/-- **Failure Boundary 3C — Firewall 2 Concrete Join (`polysemy_firewall2_not_entails_evaluative_order`):**
Even when `LexicalDisjointLaw` holds on `LexicalEncodingDynamics`, purely lexical-structural
regularity together with `StrictOrder` and `StrictParetoMonotone` NEVER entails preferring
`BothSupported` profiles over collapsed profiles (directly joining `LexicalDisjointLaw` to
`Becoming.EvaluativeIndependence.bothSupported_preference_not_entails`). -/
theorem polysemy_firewall2_not_entails_evaluative_order :
    LexicalDisjointLaw polysemyLexicalWitness ∧
    ¬ (∀ (d : LexicalEncodingDynamics (OpDomSense Bool Bool) Bool Bool)
         (ord : TwoPartyProfile → TwoPartyProfile → Prop),
        LexicalDisjointLaw d → StrictOrder ord → StrictParetoMonotone ord →
        ∀ a b, BothSupported b → ¬ BothSupported a → ord b a) := by
  have hDisj : LexicalDisjointLaw polysemyLexicalWitness := polysemyLexicalWitness_disjoint
  have hInd := bothSupported_preference_not_entails
    (D := LexicalEncodingDynamics (OpDomSense Bool Bool) Bool Bool)
    (law := LexicalDisjointLaw) hDisj
  exact ⟨hDisj, hInd.2⟩

/-! ### Failure Boundary 4: Controlled High-Dimensional Superposition vs Accidental Collision -/

/-- Utility structure comparing single-sense decoding against controlled multi-sense superposition
and destructive accidental collision on co-mapped senses. -/
structure MultiSenseUtility (M : Type u) (C : Type w) where
  singleUtility : M → C → Nat
  jointSuperposedUtility : M → M → C → Nat
  collisionUtility : M → M → C → Nat

/-- Accidental collision strictly degrades utility relative to both single-sense readings. -/
def CollisionLosesUtility {M : Type u} {S : Type v} {C : Type w}
    (q : M → S) (u : MultiSenseUtility M C) (m₁ m₂ : M) (c_ops : C) : Prop :=
  m₁ ≠ m₂ ∧ q m₁ = q m₂ ∧
    u.collisionUtility m₁ m₂ c_ops < u.singleUtility m₁ c_ops ∧
    u.collisionUtility m₁ m₂ c_ops < u.singleUtility m₂ c_ops

/-- Controlled high-dimensional superposition strictly exceeds every single-sense reading. -/
def ControlledSuperpositionGain {M : Type u} {S : Type v} {C : Type w}
    (q : M → S) (u : MultiSenseUtility M C) (m₁ m₂ : M) (c_poem : C) : Prop :=
  m₁ ≠ m₂ ∧ q m₁ = q m₂ ∧
    u.singleUtility m₁ c_poem < u.jointSuperposedUtility m₁ m₂ c_poem ∧
    u.singleUtility m₂ c_poem < u.jointSuperposedUtility m₁ m₂ c_poem

/-- **Destructive Collision Utility Loss (`collision_loses_utility`):**
Whenever an operational context degrades co-mapped distinct senses below both individual readings,
any deterministic single-sense utility bound exceeds the collision outcome while deterministic
decoding is simultaneously impossible on shared valid contexts. -/
theorem collision_loses_utility {M : Type u} {S : Type v} {C : Type w}
    (q : M → S) (Valid : M → C → Prop) (u : MultiSenseUtility M C)
    {m₁ m₂ : M} {c_ops : C}
    (hCollLoss : CollisionLosesUtility q u m₁ m₂ c_ops)
    (hv₁ : Valid m₁ c_ops) (hv₂ : Valid m₂ c_ops) :
    u.collisionUtility m₁ m₂ c_ops < u.singleUtility m₁ c_ops ∧
    u.collisionUtility m₁ m₂ c_ops < u.singleUtility m₂ c_ops ∧
    ¬ ∃ D : S → C → Option M, ContextualDecodeExact D q Valid := by
  have hNoDec := collision_refutes_deterministic_decoder q Valid
    ⟨m₁, m₂, c_ops, hCollLoss.1, hCollLoss.2.1, hv₁, hv₂⟩
  exact ⟨hCollLoss.2.2.1, hCollLoss.2.2.2, hNoDec⟩

/-- Constructive utility model separating poetic/classical superposition (`c = true`) from
operational collision (`c = false`) on two co-mapped senses of a single glyph. -/
def classicalSuperpositionModel : MultiSenseUtility Bool Bool where
  singleUtility := fun _ _ => 4
  jointSuperposedUtility := fun m₁ m₂ c =>
    if c && !(CoreHelpers.boolEq m₁ m₂) then 7 else 4
  collisionUtility := fun m₁ m₂ c =>
    if !c && !(CoreHelpers.boolEq m₁ m₂) then 1 else 4

/-- **Failure Boundary 4 Separation (`controlled_superposition_vs_accidental_collision_separation`):**
On a single shared character (`q := fun _ => ()`), intentional poetic/classical superposition
at `c_poem = true` strictly outperforms both single-sense readings (`4 < 7`), whereas
accidental operational collision at `c_ops = false` strictly degrades utility (`1 < 4`) and
refutes deterministic single-sense decoding. -/
theorem controlled_superposition_vs_accidental_collision_separation :
    let q : Bool → Unit := fun _ => ()
    let Valid : Bool → Bool → Prop := fun _ _ => True
    ControlledSuperpositionGain q classicalSuperpositionModel false true true ∧
    CollisionLosesUtility q classicalSuperpositionModel false true false ∧
    (classicalSuperpositionModel.collisionUtility false true false <
      classicalSuperpositionModel.jointSuperposedUtility false true true) ∧
    (¬ ∃ D : Unit → Bool → Option Bool, ContextualDecodeExact D q Valid) := by
  intro q Valid
  have h4lt7 : 4 < 7 := Nat.lt_succ_of_le (Nat.le_trans (Nat.le_succ 4) (Nat.le_succ 5))
  have h1lt4 : 1 < 4 := Nat.lt_succ_of_le (Nat.le_trans (Nat.le_succ 1) (Nat.le_succ 2))
  have hSup : ControlledSuperpositionGain q classicalSuperpositionModel false true true :=
    ⟨Bool.noConfusion, rfl, h4lt7, h4lt7⟩
  have hLoss : CollisionLosesUtility q classicalSuperpositionModel false true false :=
    ⟨Bool.noConfusion, rfl, h1lt4, h1lt4⟩
  have hGap : classicalSuperpositionModel.collisionUtility false true false <
      classicalSuperpositionModel.jointSuperposedUtility false true true :=
    Nat.lt_trans hLoss.2.2.1 hSup.2.2.1
  have hNoDec := (collision_loses_utility q Valid classicalSuperpositionModel hLoss trivial trivial).2.2
  exact ⟨hSup, hLoss, hGap, hNoDec⟩

/-! ## Section 4: `CP1` Four-Glyph Disambiguation Hooks (`用`, `读`, `引`, `假`) -/

/-- The four `CP1` cross-fiber glyphs requiring explicit `(glyph, fiber)` disjointness
(`用`, `读`, `引`, `假`). -/
inductive CP1Glyph where
  | yong -- 用
  | du   -- 读
  | yin  -- 引
  | jia  -- 假

/-- Numeric tag for `CP1Glyph` avoiding wildcard match helpers (`0` axioms). -/
def cp1GlyphCode : CP1Glyph → Nat
  | .yong => 0
  | .du   => 1
  | .yin  => 2
  | .jia  => 3

/-- Constructive boolean equality on `CP1Glyph` (`0` axioms). -/
def cp1GlyphEq (a b : CP1Glyph) : Bool :=
  Nat.beq (cp1GlyphCode a) (cp1GlyphCode b)

theorem cp1GlyphEq_true_iff : ∀ a b : CP1Glyph, cp1GlyphEq a b = true ↔ a = b := by
  intro a b
  cases a <;> cases b <;> first
    | exact ⟨fun _ => rfl, fun _ => rfl⟩
    | exact ⟨(fun h => Bool.noConfusion h), (fun h => nomatch h)⟩

/-- Disjoint syntactic/stratum fibers separating the senses of `用`, `读`, `引`, `假`. -/
inductive CP1Fiber where
  | registerTag        -- S2 empirical contact tag (`用` in `unified_wen.py`)
  | tierB0ProcessOp    -- S1 Tier-B0 action projection (`用` in `ThreeTierBoundary`)
  | declHeadU          -- U untrusted reading declaration head (`读 [U]`)
  | domainRootExpr     -- S1 coordinate readout root (`读` in `daoli-glyph-dag`)
  | tacticHead         -- S1 intro tactic head (`引`)
  | domainDerivedExpr  -- S1 derived nuclear-attractor sense (`引`)
  | declHeadMeta       -- META import declaration head (`引`)
  | exprHeadSuppose    -- S1 supposition frame (`假 ∘ 如`)
  | logicalValueLegacy -- S1 legacy falsity `⊥` (`假`)

/-- Numeric tag for `CP1Fiber` avoiding sparse wildcard match helpers (`0` axioms). -/
def cp1FiberCode : CP1Fiber → Nat
  | .registerTag => 0
  | .tierB0ProcessOp => 1
  | .declHeadU => 2
  | .domainRootExpr => 3
  | .tacticHead => 4
  | .domainDerivedExpr => 5
  | .declHeadMeta => 6
  | .exprHeadSuppose => 7
  | .logicalValueLegacy => 8

/-- Constructive boolean equality on `CP1Fiber` (`0` axioms). -/
def cp1FiberEq (a b : CP1Fiber) : Bool :=
  Nat.beq (cp1FiberCode a) (cp1FiberCode b)

/-- The 9 disambiguated `(CP1Glyph, CP1Fiber)` senses across `用`, `读`, `引`, `假`. -/
inductive CP1Sense where
  | yongRegister
  | yongTierB0
  | duDeclU
  | duRoot
  | yinTactic
  | yinDerived
  | yinDeclMeta
  | jiaSuppose
  | jiaLogical

/-- Exhaustive list of all 9 `CP1` disambiguated senses. -/
def cp1AllSenses : List CP1Sense :=
  [.yongRegister, .yongTierB0, .duDeclU, .duRoot,
   .yinTactic, .yinDerived, .yinDeclMeta, .jiaSuppose, .jiaLogical]

/-- Surface glyph assignment for each `CP1` sense. -/
def cp1GlyphOf : CP1Sense → CP1Glyph
  | .yongRegister => .yong
  | .yongTierB0 => .yong
  | .duDeclU => .du
  | .duRoot => .du
  | .yinTactic => .yin
  | .yinDerived => .yin
  | .yinDeclMeta => .yin
  | .jiaSuppose => .jia
  | .jiaLogical => .jia

/-- Canonical fiber coordinate for each `CP1` sense. -/
def cp1FiberOf : CP1Sense → CP1Fiber
  | .yongRegister => .registerTag
  | .yongTierB0 => .tierB0ProcessOp
  | .duDeclU => .declHeadU
  | .duRoot => .domainRootExpr
  | .yinTactic => .tacticHead
  | .yinDerived => .domainDerivedExpr
  | .yinDeclMeta => .declHeadMeta
  | .jiaSuppose => .exprHeadSuppose
  | .jiaLogical => .logicalValueLegacy

/-- Context validity predicate matching each `CP1Sense` strictly to its fiber. -/
def cp1Valid (s : CP1Sense) (f : CP1Fiber) : Prop :=
  cp1FiberOf s = f

/-- Boolean context validity matching `cp1Valid`. -/
def cp1ValidBool (s : CP1Sense) (f : CP1Fiber) : Bool :=
  cp1FiberEq (cp1FiberOf s) f

/-- **CP1 Four-Glyph Fiber Disjointness (`cp1_four_glyphs_fiberContextDisjoint`, `0` axioms):**
Every pair of `CP1` senses sharing a surface glyph (`用`, `读`, `引`, or `假`) occupies strictly
disjoint fibers, proving `FiberContextDisjoint cp1GlyphOf cp1Valid`, `ProperPolysemyColoring`,
and exact contextual decoding via `decodeList` (`ContextualDecodeExact`). -/
theorem cp1_four_glyphs_fiberContextDisjoint :
    FiberContextDisjoint cp1GlyphOf cp1Valid ∧
    ProperPolysemyColoring cp1GlyphOf cp1Valid ∧
    ContextualDecodeExact (decodeList cp1AllSenses cp1GlyphOf cp1GlyphEq cp1ValidBool)
      cp1GlyphOf cp1Valid := by
  have hDisj : FiberContextDisjoint cp1GlyphOf cp1Valid := by
    intro m₁ m₂ c _ hv₁ hv₂
    have hf : cp1FiberOf m₁ = cp1FiberOf m₂ := hv₁.trans hv₂.symm
    cases m₁ <;> cases m₂ <;> first | rfl | exact False.elim (nomatch hf)
  have hCol : ProperPolysemyColoring cp1GlyphOf cp1Valid :=
    (confusability_coloring_iff_disjoint cp1GlyphOf cp1Valid).mpr hDisj
  have hDecList :
      ∀ m c, m ∈ cp1AllSenses → cp1ValidBool m c = true →
        decodeList cp1AllSenses cp1GlyphOf cp1GlyphEq cp1ValidBool (cp1GlyphOf m) c = some m := by
    refine (decodeList_exact_iff_fiber_disjoint cp1AllSenses cp1GlyphOf cp1GlyphEq
      cp1GlyphEq_true_iff cp1ValidBool).mpr ?_
    intro m₁ m₂ c _ _ _ hv₁ hv₂
    cases m₁ <;> cases m₂ <;> cases c <;>
      first | rfl | exact False.elim (Bool.noConfusion hv₁) | exact False.elim (Bool.noConfusion hv₂)
  have hExact :
      ContextualDecodeExact (decodeList cp1AllSenses cp1GlyphOf cp1GlyphEq cp1ValidBool)
        cp1GlyphOf cp1Valid := by
    intro m c hv
    have hm : m ∈ cp1AllSenses := by
      cases m
      · exact .head _
      · exact .tail _ (.head _)
      · exact .tail _ (.tail _ (.head _))
      · exact .tail _ (.tail _ (.tail _ (.head _)))
      · exact .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
      · exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
      · exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
      · exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
      · exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    have hb : cp1ValidBool m c = true := by
      cases hv
      cases m <;> rfl
    exact hDecList m c hm hb
  exact ⟨hDisj, hCol, hExact⟩

end CharacterPolymorphism.Core
