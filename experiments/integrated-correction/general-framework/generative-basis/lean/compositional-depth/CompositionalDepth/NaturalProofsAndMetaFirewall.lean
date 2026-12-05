import CompositionalDepth.NegationSeamsAndPhaseTransition
import Becoming.Kernel.Modal
import Becoming.Kernel.FiniteCounting
import Becoming.DescriptionComplexity
import Becoming.FinitePrefixFirewall
import OperationalSpace.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! # Natural proofs, bounded descriptions and extended resolution

Three finite comparisons. Each specifies the resource that the competing observer or
proof system may use. The cryptographic statements quantify over explicit budgets.
-/

namespace CompositionalDepth

/-! ## Razborov–Rudich (1997): a truth-table test against a keyed family -/

abbrev BoolFn (n : Nat) := (Fin n → Bool) → Bool
def TruthTableProp (n : Nat) := BoolFn n → Bool

theorem boolFn_card (n : Nat) : Fintype.card (BoolFn n) = 2 ^ (2 ^ n) := by
  simp [BoolFn]

def IsUsefulAgainst (C : BoolFn n → Prop) (P : TruthTableProp n) : Prop :=
  ∀ f, C f → P f = false

noncomputable def uniformAcceptProb (P : TruthTableProp n) : ℝ :=
  ((Finset.univ.filter (fun f => P f = true)).card : ℝ) / Fintype.card (BoolFn n)

def IsLarge (P : TruthTableProp n) (δ : ℝ) : Prop := δ ≤ uniformAcceptProb P

noncomputable def familyAcceptProb {κ : Type} [Fintype κ] [Nonempty κ] (F : κ → BoolFn n)
    (P : TruthTableProp n) : ℝ :=
  ((Finset.univ.filter (fun k => P (F k) = true)).card : ℝ) / Fintype.card κ

noncomputable def distinguishAdvantage {κ : Type} [Fintype κ] [Nonempty κ] (F : κ → BoolFn n)
    (P : TruthTableProp n) : ℝ := |uniformAcceptProb P - familyAcceptProb F P|

def IsPRFSecure {κ : Type} [Fintype κ] [Nonempty κ] (F : κ → BoolFn n)
    (Dist : TruthTableProp n → Prop) (ε : ℝ) : Prop :=
  ∀ D, Dist D → distinguishAdvantage F D ≤ ε

/-- Usefulness kills the keyed mass. Largeness supplies the distinguishing gap. -/
theorem razborov_rudich_breaks_prf {κ : Type} [Fintype κ] [Nonempty κ] {C : BoolFn n → Prop}
    {F : κ → BoolFn n} {P : TruthTableProp n} {Dist : TruthTableProp n → Prop}
    {δ : ℝ} (inside : ∀ k, C (F k)) (test : Dist P)
    (useful : IsUsefulAgainst C P) (large : IsLarge P δ) (nonneg : 0 ≤ δ) :
    familyAcceptProb F P = 0 ∧ δ ≤ distinguishAdvantage F P ∧
      ∀ ε < δ, ¬ IsPRFSecure F Dist ε := by
  have zero : familyAcceptProb F P = 0 := by
    unfold familyAcceptProb
    apply (div_eq_iff (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)).2
    simp [useful _ (inside _)]
  have gap : δ ≤ distinguishAdvantage F P := by
    rwa [distinguishAdvantage, zero, sub_zero, abs_of_nonneg (nonneg.trans large)]
  exact ⟨zero, gap, fun ε h secure => (h.trans_le gap).not_ge (secure P test)⟩

/-- A world specifies which Boolean functions the lower bound must exclude. -/
def NaturalLowerBound (Dist : TruthTableProp n → Prop) (δ : ℝ)
    (C : BoolFn n → Prop) : Prop :=
  ∃ P, Dist P ∧ IsUsefulAgainst C P ∧ IsLarge P δ

theorem natural_proofs_paramIndep_firewall {κ : Type} [Fintype κ] [Nonempty κ]
    {Budget : Type*} {law : Budget → (BoolFn n → Prop) → Prop}
    (indep : Becoming.Kernel.Modal.ParamIndep law) {budget : Budget}
    {prf_world no_prf_world : BoolFn n → Prop} (holds : law budget no_prf_world)
    {F : κ → BoolFn n} {Dist : Budget → TruthTableProp n → Prop} {δ ε : ℝ}
    (inside : ∀ k, prf_world (F k)) (secure : IsPRFSecure F (Dist budget) ε)
    (gap : ε < δ) (nonneg : 0 ≤ δ) :
    ¬ ∀ b world, law b world → NaturalLowerBound (Dist b) δ world := by
  have fixed : Becoming.Kernel.Modal.ParamIndep (fun _ : Unit => law budget) :=
    fun _ => indep budget
  have fails : ¬ NaturalLowerBound (Dist budget) δ prf_world := by
    rintro ⟨P, test, useful, large⟩
    exact (razborov_rudich_breaks_prf inside test useful large nonneg).2.2 ε gap secure
  intro entails
  exact Becoming.Kernel.Modal.ParamIndep.cannot_entail fixed (d := ()) holds fails
    (fun _ world => entails budget world)

/-- Extremal witnessing pair at the same test budget. With every truth table as a
key, the keyed law is exactly uniform. The empty circuit collection admits the
constant accepting test at density one. -/
theorem natural_proofs_witness_pair (n : Nat) :
    let Dist : TruthTableProp n → Prop := fun _ => True
    NaturalLowerBound Dist 1 (fun _ => False) ∧
      IsPRFSecure (id : BoolFn n → BoolFn n) Dist 0 ∧
      ¬ NaturalLowerBound Dist 1 (fun _ => True) := by
  dsimp only
  have secure : IsPRFSecure (id : BoolFn n → BoolFn n) (fun _ => True) 0 := by
    intro D _
    simp [distinguishAdvantage, familyAcceptProb, uniformAcceptProb]
  refine ⟨⟨fun _ => true, trivial, fun _ hf => hf.elim, ?_⟩, secure, ?_⟩
  · simp [IsLarge, uniformAcceptProb]
  · rintro ⟨P, test, useful, large⟩
    exact (razborov_rudich_breaks_prf (F := (id : BoolFn n → BoolFn n))
      (fun _ => trivial) test useful large zero_le_one).2.2 0 zero_lt_one secure

def chainDistinguisher (n r : Nat) : TruthTableProp n :=
  fun f => decide (2 ^ r - 1 < chainDecreases f (canonChain n))

noncomputable def vacuumGap (n r : Nat) : ℝ :=
  ((n : ℝ) - 4 * ((2 ^ r - 1 : Nat) : ℝ)) / (2 * ((n + 1 : Nat) : ℝ))

theorem vacuum_window_vs_prf_ceiling_dichotomy (n : Nat) (hn : 1 ≤ n) :
    (∀ r, 4 * (2 ^ r - 1) < n → 0 < vacuumGap n r ∧
      ∀ {κ : Type} [Fintype κ] [Nonempty κ] (C : κ → NegCircuit n),
        (∀ k, (C k).negCount ≤ r) →
        vacuumGap n r ≤ distinguishAdvantage (fun k => (C k).eval) (chainDistinguisher n r) ∧
        ∀ (Dist : TruthTableProp n → Prop), Dist (chainDistinguisher n r) →
          ∀ ε < vacuumGap n r, ¬ IsPRFSecure (fun k => (C k).eval) Dist ε) ∧
    (∀ x i, (fischerInverter n).eval x i = !(x i)) ∧
    (fischerInverter n).negCount = Nat.clog 2 (n + 1) ∧
    (fischerInverter n).size ≤ 24 * (n + 1) ^ 3 := by
  refine ⟨?_, fischer_poly_inverter_exists n⟩
  intro r window
  have pos : 0 < vacuumGap n r := by
    exact div_pos (sub_pos.mpr (by exact_mod_cast window)) (by positivity)
  refine ⟨pos, ?_⟩
  intro κ inst inhabitedKeys C bounded
  have lower : vacuumGap n r ≤ distinguishAdvantage (fun k => (C k).eval)
      (chainDistinguisher n r) := by
    apply le_of_forall_lt
    intro ε hε
    apply lt_of_lt_of_le ?_ (le_abs_self _)
    simpa only [uniformAcceptProb, familyAcceptProb, chainDistinguisher, decide_eq_true_eq]
      using keyed_chain_advantage C r hn bounded ε hε
  exact ⟨lower, fun _ test _ h secure => (h.trans_le lower).not_ge (secure _ test)⟩

/-! ## Shannon symmetry and the directional cost of fuel-bounded descriptions

The Liu–Pass / HILNO connection here is a finite, pointwise question about
descriptions on a specified machine. A failed finite inverse search yields an input
whose forward and reverse description costs differ at the same decoder deadline.
-/

noncomputable def shannonTerm (p : ℝ) : ℝ := if p = 0 then 0 else -p * Real.log p

noncomputable def jointEnt {α β : Type*} [Fintype α] [Fintype β] (P : α × β → ℝ) : ℝ :=
  ∑ z, shannonTerm (P z)

noncomputable def margA {α β : Type*} [Fintype β] (P : α × β → ℝ) (a : α) : ℝ :=
  ∑ b, P (a, b)

noncomputable def margB {α β : Type*} [Fintype α] (P : α × β → ℝ) (b : β) : ℝ :=
  ∑ a, P (a, b)

section Entropy
variable {α β : Type*} [Fintype α] [Fintype β]

noncomputable def entA (P : α × β → ℝ) : ℝ := ∑ a, shannonTerm (margA P a)
noncomputable def entB (P : α × β → ℝ) : ℝ := ∑ b, shannonTerm (margB P b)
noncomputable def condEntBGivenA (P : α × β → ℝ) : ℝ := jointEnt P - entA P
noncomputable def condEntAGivenB (P : α × β → ℝ) : ℝ := jointEnt P - entB P
noncomputable def explicitCondEntBGivenA (P : α × β → ℝ) : ℝ :=
  ∑ a, margA P a * ∑ b, shannonTerm (P (a, b) / margA P a)
noncomputable def explicitCondEntAGivenB (P : α × β → ℝ) : ℝ :=
  ∑ b, margB P b * ∑ a, shannonTerm (P (a, b) / margB P b)

/-- The zero-mass row contributes zero because every summand is nonnegative. -/
theorem shannon_row (p : β → ℝ) (hp : ∀ b, 0 ≤ p b) :
    shannonTerm (∑ b, p b) + (∑ b, p b) * ∑ b, shannonTerm (p b / ∑ i, p i) =
      ∑ b, shannonTerm (p b) := by
  let m := ∑ b, p b
  change shannonTerm m + m * ∑ b, shannonTerm (p b / m) = _
  by_cases hm : m = 0
  · have hz : ∀ b, p b = 0 := fun b => le_antisymm
          ((Finset.single_le_sum (f := p) (fun i _ => hp i) (Finset.mem_univ b)).trans_eq hm) (hp b)
    simp [hm, hz, shannonTerm]
  · have split (b : β) : m * shannonTerm (p b / m) =
        shannonTerm (p b) + p b * Real.log m := by
      by_cases hb : p b = 0
      · simp [hb, shannonTerm]
      · simp only [shannonTerm, hb, div_ne_zero hb hm, if_false, Real.log_div hb hm]
        field_simp
        ring
    rw [Finset.mul_sum, Finset.sum_congr rfl (fun b _ => split b),
      Finset.sum_add_distrib, ← Finset.sum_mul]
    change shannonTerm m + (_ + m * _) = _
    simp [shannonTerm, hm]

theorem shannon_chain_rule_symmetry (P : α × β → ℝ) (hp : ∀ z, 0 ≤ P z) :
    entA P + explicitCondEntBGivenA P = jointEnt P ∧
    entB P + explicitCondEntAGivenB P = jointEnt P := by
  unfold entA entB explicitCondEntBGivenA explicitCondEntAGivenB jointEnt margA margB
  rw [Fintype.sum_prod_type]
  constructor
  · rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => shannon_row _ (fun b => hp (a,b))
  · rw [← Finset.sum_add_distrib, Finset.sum_comm (f := fun a b => shannonTerm (P (a,b)))]
    exact Finset.sum_congr rfl fun b _ => shannon_row _ (fun a => hp (a,b))

theorem conditional_entropy_eq_explicit (P : α × β → ℝ) (hp : ∀ z, 0 ≤ P z) :
    condEntBGivenA P = explicitCondEntBGivenA P ∧
    condEntAGivenB P = explicitCondEntAGivenB P := by
  obtain ⟨a,b⟩ := shannon_chain_rule_symmetry P hp
  exact ⟨sub_eq_iff_eq_add.mpr (by rw [← a, add_comm]),
         sub_eq_iff_eq_add.mpr (by rw [← b, add_comm])⟩

noncomputable def graphDist (p : α → ℝ) (f : α → β) (z : α × β) : ℝ := by
  classical exact if z.2 = f z.1 then p z.1 else 0

theorem shannon_bijection_zero_asymmetry (p : α → ℝ) (hp : ∀ x, 0 ≤ p x)
    (f : α → β) (hf : Function.Bijective f) :
    explicitCondEntBGivenA (graphDist p f) = 0 ∧
    explicitCondEntAGivenB (graphDist p f) = 0 := by
  classical
  have pos (z : α × β) : 0 ≤ graphDist p f z := by unfold graphDist; split <;> first | exact hp _ | exact le_rfl
  obtain ⟨ha,hb⟩ := shannon_chain_rule_symmetry _ pos
  have row (a : α) : margA (graphDist p f) a = p a := by simp [margA, graphDist]
  have col (a : α) : margB (graphDist p f) (f a) = p a := by
    simp [margB, graphDist, hf.injective.eq_iff]
  have joint : jointEnt (graphDist p f) = ∑ a, shannonTerm (p a) := by
    have zero : shannonTerm 0 = 0 := by simp [shannonTerm]
    simp [jointEnt, Fintype.sum_prod_type, graphDist, apply_ite shannonTerm, zero]
  have ea : entA (graphDist p f) = ∑ a, shannonTerm (p a) := by simp [entA, row]
  have eb : entB (graphDist p f) = ∑ a, shannonTerm (p a) := by
    unfold entB
    rw [← (Equiv.ofBijective f hf).sum_comp]
    exact Finset.sum_congr rfl fun a _ => congrArg shannonTerm (col a)
  rw [ea, joint] at ha
  rw [eb, joint] at hb
  exact ⟨by linarith, by linarith⟩

end Entropy

open Becoming.DescriptionComplexity

def BoundedDescribed (run : Family) (U t k x : Nat) : Prop :=
  ∃ w, size w ≤ k ∧ run U w t = some x

def CondBoundedDescribed (run : Family) (U : Nat) (pair : Nat → Nat → Nat)
    (t k y x : Nat) : Prop := ∃ w, size w ≤ k ∧ run U (pair y w) t = some x

/-- Universality supplies eventual simulation. A finite deadline additionally
requires a compiler with a fuel bound. Here the conditional input puts the
datum first and the program seed second. -/
theorem kt_forward_low_conditional {run : Family} {U e_f t_f c_f : Nat}
    {pair : Nat → Nat → Nat} {f : Nat → Nat} (small : size e_f ≤ c_f)
    (compute : ∀ x, run e_f x t_f = some (f x))
    (simulate : ∀ x, run U (pair x e_f) t_f = run e_f x t_f) :
    ∀ x, CondBoundedDescribed run U pair t_f c_f x (f x) :=
  fun x => ⟨e_f, small, (simulate x).trans (compute x)⟩

theorem bounded_description_compiles {run : Family} {U e t k x : Nat}
    {pair : Nat → Nat → Nat} {o : Nat → Nat} (univ : Universal run U pair)
    (overhead : Overhead pair o) (h : BoundedDescribed run e t k x) :
    ∃ fuel, BoundedDescribed run U fuel (k + o e) x := by
  obtain ⟨w, small, ran⟩ := h
  obtain ⟨fuel, sim⟩ := (univ e w x).2 ⟨t, ran⟩
  exact ⟨fuel, pair e w, (overhead e w).trans (Nat.add_le_add_right small _), sim⟩

theorem bounded_description_word' {run : Family} {U e t k x : Nat}
    (univ : Universal run U word') (h : BoundedDescribed run e t k x) :
    ∃ fuel, BoundedDescribed run U fuel (k + (2 * size e + 1)) x :=
  bounded_description_compiles (o := fun e => 2 * size e + 1) univ word'_overhead h

theorem bounded_description_next_fuel {run : Family} (mono : FuelMonotone run)
    {U t k x : Nat} (h : BoundedDescribed run U t k x) : BoundedDescribed run U (t+1) k x := by
  obtain ⟨w, small, ran⟩ := h
  exact ⟨w, small, mono _ _ _ _ ran⟩

/-- A single bounded program computes the injective map on every input. -/
structure ForwardBoundedInjection (run : Family) (U : Nat) (pair : Nat → Nat → Nat)
    (f : Nat → Nat) (t_f c_f : Nat) : Prop where
  injective : Function.Injective f
  forward_code : ∃ w_f, size w_f ≤ c_f ∧ ∀ x, run U (pair x w_f) t_f = some (f x)

theorem ForwardBoundedInjection.forward_at {run : Family} {U t_f c_f t' : Nat}
    {pair : Nat → Nat → Nat} {f : Nat → Nat}
    (h : ForwardBoundedInjection run U pair f t_f c_f) (fuel_ge : t_f ≤ t')
    (mono : FuelMonotone run) (x : Nat) : CondBoundedDescribed run U pair t' c_f x (f x) := by
  obtain ⟨w, small, ran⟩ := h.forward_code
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le fuel_ge
  exact ⟨w, small, more_fuel mono (ran x) d⟩

/-- Search the finite seed space given only the output. The fuel bound applies
to each decoder call. Enumeration can cost exponentially many such calls. -/
def boundedInverse (run : Family) (U : Nat) (pair : Nat → Nat → Nat) (t Δ : Nat)
    (f : Nat → Nat) (y : Nat) : Option Nat :=
  ((List.range (2 ^ Δ)).filterMap fun w => run U (pair y w) t).find? fun x => f x == y

def BoundedInverseFails (run : Family) (U : Nat) (pair : Nat → Nat → Nat)
    (f : Nat → Nat) (t' Δ : Nat) : Prop :=
  ∃ x, boundedInverse run U pair t' Δ f (f x) ≠ some x

/-- If every preimage has a short reverse description, testing at most `2 ^ Δ`
seeds at fuel `t'` recovers each input. Injectivity identifies the first valid hit. -/
theorem kt_symmetry_of_information_implies_boundedInverse {run : Family} {U t' Δ : Nat}
    {pair : Nat → Nat → Nat} {f : Nat → Nat} (injective : Function.Injective f)
    (symmetry : ∀ x, CondBoundedDescribed run U pair t' Δ (f x) x) :
    ∀ x, boundedInverse run U pair t' Δ f (f x) = some x := by
  intro x
  obtain ⟨w, small, ran⟩ := symmetry x
  let candidates := (List.range (2^Δ)).filterMap fun w => run U (pair (f x) w) t'
  have mem : x ∈ candidates := List.mem_filterMap.mpr ⟨w, List.mem_range.mpr
    (Becoming.DescriptionComplexity.size_le_iff.mp small), ran⟩
  change candidates.find? _ = _
  cases h : candidates.find? (fun z => f z == f x) with
  | none => exact False.elim (by simpa using List.find?_eq_none.mp h x mem)
  | some z =>
    have valid := List.find?_some h
    exact congrArg some (injective (beq_iff_eq.mp valid))

theorem no_fast_inverter_forces_kt_asymmetry {run : Family} {U t_f c_f t' Δ : Nat}
    {pair : Nat → Nat → Nat} {f : Nat → Nat}
    (h : ForwardBoundedInjection run U pair f t_f c_f) (fuel_ge : t_f ≤ t')
    (mono : FuelMonotone run) (margin : c_f < Δ)
    (fails : BoundedInverseFails run U pair f t' Δ) :
    ∃ x, CondBoundedDescribed run U pair t' c_f x (f x) ∧
      ¬ CondBoundedDescribed run U pair t' Δ (f x) x := by
  -- On a fixed point or a two-cycle the forward code also fits the reverse budget.
  have outside : ∃ x, f (f x) ≠ x ∧ ¬ CondBoundedDescribed run U pair t' Δ (f x) x := by
    by_contra! symmetric
    obtain ⟨x, failure⟩ := fails
    apply failure (kt_symmetry_of_information_implies_boundedInverse h.injective (fun y => ?_) x)
    by_cases cycle : f (f y) = y
    · obtain ⟨w, small, ran⟩ := h.forward_at fuel_ge mono (f y)
      exact ⟨w, Nat.le_trans small (Nat.le_of_lt margin), by simpa only [cycle] using ran⟩
    · exact symmetric y cycle
  obtain ⟨x, _, hard⟩ := outside
  exact ⟨x, h.forward_at fuel_ge mono x, hard⟩

theorem identity_inverted_at_same_fuel {run : Family} {U t_f c_id t' Δ : Nat}
    {pair : Nat → Nat → Nat} (h : ForwardBoundedInjection run U pair id t_f c_id)
    (fuel_ge : t_f ≤ t') (budget : c_id ≤ Δ) (mono : FuelMonotone run) :
    ¬ BoundedInverseFails run U pair id t' Δ := by
  rintro ⟨x, failure⟩
  apply failure (kt_symmetry_of_information_implies_boundedInverse h.injective (fun y => ?_) x)
  obtain ⟨w, small, ran⟩ := h.forward_at fuel_ge mono y
  exact ⟨w, Nat.le_trans small budget, ran⟩

/-! ## Cook's level reduction in binary extended resolution

Public CNFs use lists. The proof ledger identifies clauses up to permutation
and duplicate literals, exactly as a set-based resolution checker does.
-/

abbrev Lit := Nat × Bool
abbrev Clause := List Lit
abbrev CNF := List Clause
abbrev Assign := Nat → Bool

def pos (v : Nat) : Lit := (v, true)
def neg (v : Nat) : Lit := (v, false)
def flipLit (a : Lit) : Lit := (a.1, !a.2)
def evalLit (α : Assign) (a : Lit) : Bool := α a.1 == a.2
def evalClause (α : Assign) (c : Clause) : Bool := c.any (evalLit α)
def evalCNF (α : Assign) (Γ : CNF) : Prop := ∀ c ∈ Γ, evalClause α c = true

abbrev ERClause := Finset Lit
abbrev Ledger := Set ERClause

def initialLedger (Γ : CNF) : Ledger := {s | ∃ c ∈ Γ, c.toFinset = s}
def LedgerBound (Γ : Ledger) (w : Nat) : Prop := ∀ c ∈ Γ, ∀ l ∈ c, l.1 < w
def LedgerSat (α : Assign) (Γ : Ledger) : Prop := ∀ c ∈ Γ, ∃ l ∈ c, evalLit α l = true

def andClauses (q : Nat) (a b : Lit) : Ledger :=
  { {neg q, a}, {neg q, b}, {pos q, flipLit a, flipLit b} }
def orClauses (q : Nat) (a b : Lit) : Ledger :=
  { {neg q, a, b}, {pos q, flipLit a}, {pos q, flipLit b} }

inductive ExtResStep : Ledger → Nat → Ledger → Nat → Prop
  | resolve {Γ w c d v} (left : c ∈ Γ) (right : d ∈ Γ)
      (positive : pos v ∈ c) (negative : neg v ∈ d) :
      ExtResStep Γ w (insert (c.erase (pos v) ∪ d.erase (neg v)) Γ) w
  | extAnd {Γ w q a b} (fresh : w ≤ q) (ha : a.1 < w) (hb : b.1 < w) :
      ExtResStep Γ w (andClauses q a b ∪ Γ) (q+1)
  | extOr {Γ w q a b} (fresh : w ≤ q) (ha : a.1 < w) (hb : b.1 < w) :
      ExtResStep Γ w (orClauses q a b ∪ Γ) (q+1)

/-- The index counts primitive steps. Each constructor records its actual parents
or gate inputs, so clauses can be shared across later steps. -/
inductive ExtResProof : Ledger → Nat → Ledger → Nat → Nat → Prop
  | start (Γ w) : ExtResProof Γ w Γ w 0
  | cons {Γ w Λ v Θ u k} : ExtResStep Γ w Λ v → ExtResProof Λ v Θ u k →
      ExtResProof Γ w Θ u (k+1)

theorem ExtResProof.append (p : ExtResProof Γ w Λ v k) (s : ExtResProof Λ v Θ u j) :
    ExtResProof Γ w Θ u (k+j) := by
  induction p with
  | start => simpa using s
  | cons step tail ih => simpa [Nat.succ_add] using ExtResProof.cons step (ih s)

theorem ExtResStep.keeps (step : ExtResStep Γ w Λ v) : Γ ⊆ Λ := by
  cases step <;> intro c hc <;> exact Or.inr hc

theorem ExtResProof.keeps (p : ExtResProof Γ w Λ v k) : Γ ⊆ Λ := by
  induction p with
  | start => exact fun _ h => h
  | cons s _ ih => exact s.keeps.trans ih

theorem eval_flip (α : Assign) (l : Lit) : evalLit α (flipLit l) = !evalLit α l := by
  rcases l with ⟨v,s⟩
  cases h : α v <;> cases s <;> simp [evalLit, flipLit, h]

def setVar (α : Assign) (q : Nat) (b : Bool) : Assign :=
  fun v => if v = q then b else α v

theorem eval_set_old (α : Assign) (h : l.1 < q) (b : Bool) :
    evalLit (setVar α q b) l = evalLit α l := by simp [evalLit, setVar, h.ne]

theorem extension_preserves_old (bd : LedgerBound Γ w) (sat : LedgerSat α Γ)
    (fresh : w ≤ q) (b : Bool) : LedgerSat (setVar α q b) Γ := by
  intro c hc
  obtain ⟨l, hl, e⟩ := sat c hc
  exact ⟨l, hl, (eval_set_old α ((bd c hc l hl).trans_le fresh) b).trans e⟩

theorem ExtResStep.preserve (step : ExtResStep Γ w Λ v) (bd : LedgerBound Γ w)
    (sat : LedgerSat α Γ) : LedgerBound Λ v ∧ ∃ β, LedgerSat β Λ := by
  cases step with
  | @resolve c d x hc hd px nx =>
    constructor
    · rintro e (rfl | he) l hl
      · rcases Finset.mem_union.mp hl with h | h
        · exact bd c hc l (Finset.mem_of_mem_erase h)
        · exact bd d hd l (Finset.mem_of_mem_erase h)
      · exact bd e he l hl
    · refine ⟨α, ?_⟩
      rintro e (rfl | he)
      · cases h : α x with
        | false =>
          obtain ⟨l,hl,ev⟩ := sat c hc
          have ne : l ≠ pos x := by rintro rfl; simp [evalLit, pos, h] at ev
          exact ⟨l, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨ne,hl⟩), ev⟩
        | true =>
          obtain ⟨l,hl,ev⟩ := sat d hd
          have ne : l ≠ neg x := by rintro rfl; simp [evalLit, neg, h] at ev
          exact ⟨l, Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨ne,hl⟩), ev⟩
      · exact sat e he
  | @extAnd q a b fresh ha hb =>
    let val := evalLit α a && evalLit α b
    constructor
    · rintro c (hc | hc) l hl
      · simp only [andClauses, Set.mem_insert_iff, Set.mem_singleton_iff] at hc
        rcases hc with rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hl
          <;> grind [pos, neg, flipLit]
      · exact (bd c hc l hl).trans_le (by omega)
    · refine ⟨setVar α q val, ?_⟩
      rintro c (hc | hc)
      · simp only [andClauses, Set.mem_insert_iff, Set.mem_singleton_iff] at hc
        have hp : evalLit (setVar α q val) (pos q) = val := by simp [evalLit,pos,setVar]
        have hn : evalLit (setVar α q val) (neg q) = !val := by simp [evalLit,neg,setVar]
        rcases hc with rfl | rfl | rfl <;>
          simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left,
            hp, hn, eval_flip, eval_set_old α (ha.trans_le fresh), eval_set_old α (hb.trans_le fresh)] <;>
          cases ea : evalLit α a <;> cases eb : evalLit α b <;> simp_all [val]
      · exact extension_preserves_old bd sat fresh val c hc
  | @extOr q a b fresh ha hb =>
    let val := evalLit α a || evalLit α b
    constructor
    · rintro c (hc | hc) l hl
      · simp only [orClauses, Set.mem_insert_iff, Set.mem_singleton_iff] at hc
        rcases hc with rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hl
          <;> grind [pos, neg, flipLit]
      · exact (bd c hc l hl).trans_le (by omega)
    · refine ⟨setVar α q val, ?_⟩
      rintro c (hc | hc)
      · simp only [orClauses, Set.mem_insert_iff, Set.mem_singleton_iff] at hc
        have hp : evalLit (setVar α q val) (pos q) = val := by simp [evalLit,pos,setVar]
        have hn : evalLit (setVar α q val) (neg q) = !val := by simp [evalLit,neg,setVar]
        rcases hc with rfl | rfl | rfl <;>
          simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left,
            hp, hn, eval_flip, eval_set_old α (ha.trans_le fresh), eval_set_old α (hb.trans_le fresh)] <;>
          cases ea : evalLit α a <;> cases eb : evalLit α b <;> simp_all [val]
      · exact extension_preserves_old bd sat fresh val c hc

theorem extRes_sound {Γ : CNF} (bd : LedgerBound (initialLedger Γ) w)
    (p : ExtResProof (initialLedger Γ) w Λ v k) (empty : ∅ ∈ Λ) :
    ∀ α, ¬ evalCNF α Γ := by
  have transport {S w T v k} (path : ExtResProof S w T v k) :
      LedgerBound S w → ∀ α, LedgerSat α S → ∃ β, LedgerSat β T := by
    induction path with
    | start => exact fun _ α h => ⟨α,h⟩
    | cons step _ ih =>
      intro bound α h
      obtain ⟨bound', β, hβ⟩ := step.preserve bound h
      exact ih bound' β hβ
  intro α sat
  have initial : LedgerSat α (initialLedger Γ) := by
    rintro c ⟨d,hd,rfl⟩
    simpa [evalClause] using sat d hd
  obtain ⟨β,hβ⟩ := transport p bd α initial
  simpa using hβ ∅ empty

/-- A template is available if an actual derived clause subsumes it. This lets
the construction present rows and hole clauses in set notation. Weakening is
never a primitive step: a missing pivot simply reuses its parent clause. -/
def Covers (Γ : Ledger) (c : ERClause) : Prop := ∃ d ∈ Γ, d ⊆ c

theorem Covers.mono (h : Covers Γ c) (incl : Γ ⊆ Λ) : Covers Λ c := by
  obtain ⟨d,hd,sub⟩ := h
  exact ⟨d,incl hd,sub⟩

inductive ResTree (Γ : Ledger) : ERClause → Nat → Prop
  | known {c} : Covers Γ c → ResTree Γ c 0
  | widen {c d k} : ResTree Γ c k → c ⊆ d → ResTree Γ d k
  | cut {a b c i j} (v : Nat) : ResTree Γ a i → ResTree Γ b j →
      a ⊆ insert (pos v) c → b ⊆ insert (neg v) c → ResTree Γ c (i+j+1)

/-- A bounded block ends at a prescribed watermark; the existential step
index is the actual length of the primitive derivation. -/
def ERBlock (Γ : Ledger) (w v budget : Nat) (post : Ledger → Prop) : Prop :=
  ∃ Λ k, ExtResProof Γ w Λ v k ∧ k ≤ budget ∧ post Λ

theorem ERBlock.bind (p : ERBlock Γ w v i P)
    (next : ∀ Λ, Γ ⊆ Λ → P Λ → ERBlock Λ v u j Q) : ERBlock Γ w u (i+j) Q := by
  obtain ⟨Λ,k,path,hk,hP⟩ := p
  obtain ⟨Θ,s,rest,hs,hQ⟩ := next Λ path.keeps hP
  exact ⟨Θ,k+s,path.append rest,Nat.add_le_add hk hs,hQ⟩

theorem ERBlock.weaken (p : ERBlock Γ w v i P) (cost : i ≤ j)
    (post : ∀ Λ, P Λ → Q Λ) : ERBlock Γ w v j Q := by
  obtain ⟨Λ,k,path,hk,hP⟩ := p
  exact ⟨Λ,k,path,hk.trans cost,post Λ hP⟩

theorem ERBlock.pure (h : P Γ) : ERBlock Γ w w 0 P := ⟨Γ,0,.start Γ w,le_rfl,h⟩

theorem ResTree.compile (tree : ResTree Γ c k) (incl : Γ ⊆ Λ) (w : Nat) :
    ERBlock Λ w w k (fun Θ => Covers Θ c) := by
  induction tree generalizing Λ with
  | known h => exact ERBlock.pure (h.mono incl)
  | widen _ sub ih =>
    exact (ih incl).weaken le_rfl fun _ ⟨d,hd,h⟩ => ⟨d,hd,h.trans sub⟩
  | @cut a b c i j x _ _ sa sb ia ib =>
    have both := (ia incl).bind (Q := fun Θ => Covers Θ a ∧ Covers Θ b)
      fun Θ inc ha => (ib (incl.trans inc)).bind (j := 0) fun Ξ inc' hb =>
        ERBlock.pure ⟨ha.mono inc', hb⟩
    apply both.bind
    rintro Θ _ ⟨⟨d,hd,da⟩, e,he,eb⟩
    by_cases hp : pos x ∈ d
    · by_cases hn : neg x ∈ e
      · let res := d.erase (pos x) ∪ e.erase (neg x)
        refine ⟨insert res Θ, 1, .cons (.resolve hd he hp hn) (.start _ _), le_rfl,
          res, Set.mem_insert _ _, ?_⟩
        intro l hl
        rcases Finset.mem_union.mp hl with h | h
        · exact (Finset.mem_insert.mp (sa (da (Finset.mem_of_mem_erase h)))).resolve_left
            (Finset.ne_of_mem_erase h)
        · exact (Finset.mem_insert.mp (sb (eb (Finset.mem_of_mem_erase h)))).resolve_left
            (Finset.ne_of_mem_erase h)
      · refine ⟨Θ,0,.start _ _,by decide,e,he,?_⟩
        intro l hl
        exact (Finset.mem_insert.mp (sb (eb hl))).resolve_left (fun eq => hn (eq ▸ hl))
    · refine ⟨Θ,0,.start _ _,by decide,d,hd,?_⟩
      intro l hl
      exact (Finset.mem_insert.mp (sa (da hl))).resolve_left (fun eq => hp (eq ▸ hl))


abbrev PHPGrid := Nat → Nat → Nat

def pigeonClause (p : PHPGrid) (m i : Nat) : Clause :=
  (List.range m).map fun j => pos (p i j)

def holeClause (p : PHPGrid) (i k j : Nat) : ERClause := {neg (p i j), neg (p k j)}

def phpCNF (n : Nat) : CNF :=
  let p i j := i*n+j
  ((List.range (n+1)).map (pigeonClause p n)) ++
    ((List.range n).flatMap fun j => (List.range (n+1)).flatMap fun k =>
      (List.range k).map fun i => [neg (p i j), neg (p k j)])

def PHPAvailable (Γ : Ledger) (p : PHPGrid) (m : Nat) : Prop :=
  (∀ i ≤ m, Covers Γ (pigeonClause p m i).toFinset) ∧
  ∀ i k j, i < k → k ≤ m → j < m → Covers Γ (holeClause p i k j)

theorem php_initial_available (n : Nat) :
    PHPAvailable (initialLedger (phpCNF n)) (fun i j => i*n+j) n := by
  constructor
  · intro i hi
    refine ⟨_, ⟨_, List.mem_append_left _ (List.mem_map.mpr
      ⟨i,List.mem_range.mpr (by omega), rfl⟩), rfl⟩, Finset.Subset.rfl⟩
  · intro i k j hik hk hj
    let c := [neg (i*n+j), neg (k*n+j)]
    have mem : c ∈ phpCNF n := List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨j,List.mem_range.mpr hj,List.mem_flatMap.mpr
        ⟨k,List.mem_range.mpr (by omega),List.mem_map.mpr ⟨i,List.mem_range.mpr hik,rfl⟩⟩⟩)
    exact ⟨c.toFinset, ⟨c,mem,rfl⟩, by simp [c,holeClause]⟩

theorem php_var_lt {i j n : Nat} (hi : i ≤ n) (hj : j < n) : i*n+j < (n+1)*n := by
  have h := Nat.mul_le_mul_right n hi
  rw [Nat.add_mul]
  omega

theorem php_initial_bound (n : Nat) : LedgerBound (initialLedger (phpCNF n)) ((n+1)*n) := by
  rintro _ ⟨c,hc,rfl⟩ l hl
  simp only [List.mem_toFinset] at hl
  rcases List.mem_append.mp hc with h | h
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hl
    exact php_var_lt (Nat.le_of_lt_succ (List.mem_range.mp hi)) (List.mem_range.mp hj)
  · obtain ⟨j,hj,h⟩ := List.mem_flatMap.mp h
    obtain ⟨k,hk,h⟩ := List.mem_flatMap.mp h
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    have hk' := Nat.le_of_lt_succ (List.mem_range.mp hk)
    rcases hl with rfl | rfl
    · exact php_var_lt ((List.mem_range.mp hi).le.trans hk') (List.mem_range.mp hj)
    · exact php_var_lt hk' (List.mem_range.mp hj)

def cookT (w m i j : Nat) := w + 2*(i*m+j)
def cookQ (w m i j : Nat) := cookT w m i j + 1

def CookGates (Γ : Ledger) (p : PHPGrid) (w m i j : Nat) : Prop :=
  andClauses (cookT w m i j) (pos (p i m)) (pos (p (m+1) j)) ⊆ Γ ∧
  orClauses (cookQ w m i j) (pos (p i j)) (pos (cookT w m i j)) ⊆ Γ

/-- Allocate two consecutive wire numbers per cell in row-major order. -/
theorem cook_allocate (Γ : Ledger) (w m : Nat) (p : PHPGrid)
    (bound : ∀ i ≤ m+1, ∀ j < m+1, p i j < w) (s : Nat) (hs : s ≤ (m+1)*m) :
    ERBlock Γ w (w+2*s) (2*s)
      (fun Λ => ∀ i ≤ m, ∀ j < m, i*m+j < s → CookGates Λ p w m i j) := by
  induction s with
  | zero =>
    simpa using (ERBlock.pure (Γ := Γ) (w := w)
      (P := fun Λ => ∀ i ≤ m, ∀ j < m, i*m+j < 0 → CookGates Λ p w m i j)
      (fun _ _ _ _ h => (Nat.not_lt_zero _ h).elim))
  | succ s ih =>
    have hm : 0 < m := by by_contra! hz; have := Nat.eq_zero_of_le_zero hz; simp_all
    let i := s / m
    let j := s % m
    have hi : i ≤ m := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hm).mpr hs)
    have hj : j < m := Nat.mod_lt _ hm
    have idx : i*m+j = s := Nat.div_add_mod' s m
    let t := w+2*s
    let A := andClauses t (pos (p i m)) (pos (p (m+1) j))
    let O := orClauses (t+1) (pos (p i j)) (pos t)
    have old := ih (by omega)
    rw [show w+2*(s+1) = t+1+1 by dsimp [t]; omega, show 2*(s+1) = 2*s+2 by omega]
    apply old.bind
    intro Λ _ previous
    have stepA : ExtResStep Λ t (A ∪ Λ) (t+1) :=
      .extAnd le_rfl ((bound i (by omega) m (by omega)).trans_le (by dsimp [t]; omega))
        ((bound (m+1) le_rfl j (by omega)).trans_le (by dsimp [t]; omega))
    have stepO : ExtResStep (A ∪ Λ) (t+1) (O ∪ (A ∪ Λ)) (t+1+1) :=
      .extOr le_rfl ((bound i (by omega) j (by omega)).trans_le (by dsimp [t]; omega))
        (Nat.lt_succ_self t)
    refine ⟨_,2,.cons stepA (.cons stepO (.start _ _)),le_rfl,?_⟩
    intro a ha b hb hab
    by_cases eq : a*m+b = s
    · have ea : a = i := by simp [i, ← eq, Nat.mul_comm a m, Nat.mul_add_div hm, Nat.div_eq_of_lt hb]
      have eb : b = j := by simp [j, ← eq, Nat.mod_eq_of_lt hb]
      subst a; subst b
      have et : cookT w m i j = t := by simp [cookT,t,idx]
      simpa only [CookGates, cookQ, et] using
        (show A ⊆ O ∪ (A ∪ Λ) ∧ O ⊆ O ∪ (A ∪ Λ) from
          ⟨fun _ h => Or.inr (Or.inl h), fun _ h => Or.inl h⟩)
    · obtain ⟨andOld,orOld⟩ := previous a ha b hb (by omega)
      exact ⟨fun _ h => Or.inr (Or.inr (andOld h)), fun _ h => Or.inr (Or.inr (orOld h))⟩

theorem ResTree.of_mem (h : c ∈ Γ) : ResTree Γ c 0 := .known ⟨c,h,Finset.Subset.rfl⟩

/-- Resolving the two binary definitions on the auxiliary AND wire recovers
the three nontrivial clauses for q ↔ a ∨ (b ∧ c). -/
theorem cook_helpers {Γ : Ledger} {t q a b c : Nat}
    (ha : andClauses t (pos b) (pos c) ⊆ Γ)
    (ho : orClauses q (pos a) (pos t) ⊆ Γ) :
    ResTree Γ {neg q, pos a, pos b} 1 ∧ ResTree Γ {neg q, pos a, pos c} 1 ∧
    ResTree Γ {pos q, neg b, neg c} 1 ∧ ResTree Γ {pos q, neg a} 0 := by
  have o : ResTree Γ {neg q, pos a, pos t} 0 := .of_mem (ho (by simp [orClauses]))
  have ab : ResTree Γ {neg t, pos b} 0 := .of_mem (ha (by simp [andClauses]))
  have ac : ResTree Γ {neg t, pos c} 0 := .of_mem (ha (by simp [andClauses]))
  have abc : ResTree Γ {pos t, neg b, neg c} 0 := .of_mem (ha (by simp [andClauses,flipLit,pos,neg]))
  have ot : ResTree Γ {pos q, neg t} 0 := .of_mem (ho (by simp [orClauses,flipLit,pos,neg]))
  refine ⟨.cut t o ab ?_ ?_, .cut t o ac ?_ ?_, .cut t abc ot ?_ ?_,
    .of_mem (ho (by simp [orClauses,flipLit,pos,neg]))⟩ <;> simp [Finset.insert_subset_iff]

/-- Replace all positive literals in a list using clauses available for each
negative pivot. A common residual clause is shared throughout the scan. -/
theorem resolve_pigeon_list {Γ : Ledger} (xs : List Nat) (target : ERClause)
    (main : ResTree Γ ((xs.map pos).toFinset ∪ target) k)
    (rules : ∀ x ∈ xs, ResTree Γ (insert (neg x) target) s) :
    ResTree Γ target (k + xs.length*(s+1)) := by
  induction xs generalizing k with
  | nil => simpa using main
  | cons x xs ih =>
    let rest := (xs.map pos).toFinset ∪ target
    have next : ResTree Γ rest (k+s+1) :=
      .cut x main (rules x (by simp))
        (by simp [rest, Finset.insert_union]) (Finset.insert_subset_insert _ Finset.subset_union_right)
    have fin : ResTree Γ target ((k+s+1) + xs.length*(s+1)) := by
      apply ih <;> first | exact next | exact fun y hy => rules y (List.mem_cons_of_mem _ hy)
    convert fin using 1
    simp [Nat.succ_mul]
    omega


theorem cook_pigeon_tree {Γ : Ledger} {m w i : Nat} {p : PHPGrid}
    (php : PHPAvailable Γ p (m+1)) (hi : i ≤ m)
    (gates : ∀ j < m, CookGates Γ p w m i j) :
    ResTree Γ (pigeonClause (cookQ w m) m i).toFinset (3*m+2) := by
  let q := cookQ w m
  let row := (pigeonClause q m i).toFinset
  let v := p i m
  let last := p (m+1) m
  let xs (a : Nat) := (List.range m).map (p a)
  have rowEq (a : Nat) : (pigeonClause p (m+1) a).toFinset =
      insert (pos (p a m)) (((xs a).map pos).toFinset) := by
    simp [pigeonClause, xs, List.range_succ, Function.comp_def]
  have qr (j : Nat) (hj : j < m) : pos (q i j) ∈ row := by
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩)
  have mainI : ResTree Γ (((xs i).map pos).toFinset ∪ insert (pos v) row) 0 :=
    .widen (.known (php.1 i (by omega))) (by
      rw [rowEq]
      intro l hl
      rcases Finset.mem_insert.mp hl with rfl | h
      · exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
      · exact Finset.mem_union_left _ h)
  have first := resolve_pigeon_list (s := 0) (xs i) (insert (pos v) row) mainI (by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    obtain ⟨a,b⟩ := gates j (List.mem_range.mp hj)
    exact .widen (cook_helpers a b).2.2.2 (by
      have := qr j (List.mem_range.mp hj)
      simp_all [q, Finset.insert_subset_iff]))
  have mainLast : ResTree Γ (((xs (m+1)).map pos).toFinset ∪ insert (neg v) row) 1 :=
    .cut last (.known (php.1 (m+1) le_rfl))
      (.known (php.2 i (m+1) m (by omega) le_rfl (by omega)))
      (by rw [rowEq]; exact Finset.insert_subset_insert _ Finset.subset_union_left)
      (by simp [holeClause,v,last, Finset.insert_subset_iff])
  have second := resolve_pigeon_list (s := 1) (xs (m+1)) (insert (neg v) row) mainLast (by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    obtain ⟨a,b⟩ := gates j (List.mem_range.mp hj)
    exact .widen (cook_helpers a b).2.2.1 (by
      have := qr j (List.mem_range.mp hj)
      simp_all [q,v, Finset.insert_subset_iff]))
  have combined := ResTree.cut (c := row) v first second Finset.Subset.rfl Finset.Subset.rfl
  convert combined using 1
  simp [xs]
  omega

theorem cook_hole_tree {Γ : Ledger} {m w i k j : Nat} {p : PHPGrid}
    (php : PHPAvailable Γ p (m+1)) (hik : i < k) (hk : k ≤ m) (hj : j < m)
    (gi : CookGates Γ p w m i j) (gk : CookGates Γ p w m k j) :
    ResTree Γ (holeClause (cookQ w m) i k j) 12 := by
  let a := p i j
  let b := p k j
  let c := p (m+1) j
  let u := p i m
  let v := p k m
  let x := neg (cookQ w m i j)
  let y := neg (cookQ w m k j)
  obtain ⟨iu,ic,_⟩ := cook_helpers gi.1 gi.2
  obtain ⟨kv,kc,_⟩ := cook_helpers gk.1 gk.2
  have ab : ResTree Γ {neg a, neg b} 0 := .known (php.2 i k j hik (by omega) (by omega))
  have uv : ResTree Γ {neg u, neg v} 0 := .known (php.2 i k m hik (by omega) (by omega))
  have ac : ResTree Γ {neg a, neg c} 0 := .known (php.2 i (m+1) j (by omega) le_rfl (by omega))
  have bc : ResTree Γ {neg b, neg c} 0 := .known (php.2 k (m+1) j (by omega) le_rfl (by omega))
  have s1 : ResTree Γ {x, pos a, neg b} 2 := .cut c ic bc (by simp [Finset.insert_subset_iff,x,a,c]) (by simp [Finset.insert_subset_iff])
  have s2 : ResTree Γ {x, neg b} 3 := .cut a s1 ab (by simp [Finset.insert_subset_iff]) (by simp [Finset.insert_subset_iff])
  have s3 : ResTree Γ {x,y,pos v} 5 := .cut b kv s2 (by simp [Finset.insert_subset_iff,y,b,v]) (by simp [Finset.insert_subset_iff])
  have s4 : ResTree Γ {y, pos b, neg a} 2 := .cut c kc ac (by simp [Finset.insert_subset_iff,y,b,c]) (by simp [Finset.insert_subset_iff])
  have s5 : ResTree Γ {y, neg a} 3 := .cut b s4 ab (by simp [Finset.insert_subset_iff]) (by simp [Finset.insert_subset_iff])
  have s6 : ResTree Γ {x,y,pos u} 5 := .cut a iu s5 (by simp [Finset.insert_subset_iff,x,a,u]) (by simp [Finset.insert_subset_iff])
  have s7 : ResTree Γ {x,y,neg u} 6 := .cut v s3 uv (by simp [Finset.insert_subset_iff]) (by simp [Finset.insert_subset_iff])
  exact .cut u s6 s7 (by simp [Finset.insert_subset_iff,holeClause,x,y]) (by simp [Finset.insert_subset_iff,holeClause,x,y])

/-- Store a family of derived clauses once. Subsequent levels may use any of
them as leaves, without charging for the earlier proof again. -/
theorem ERBlock.collect {Γ : Ledger} {w unitCost : Nat} {P : Nat → Ledger → Prop}
    (mono : ∀ i {S T : Ledger}, S ⊆ T → P i S → P i T)
    (n : Nat) (each : ∀ i < n, ∀ Λ, Γ ⊆ Λ → ERBlock Λ w w unitCost (P i)) :
    ERBlock Γ w w (n*unitCost) (fun Λ => ∀ i < n, P i Λ) := by
  induction n with
  | zero => simpa using (ERBlock.pure (Γ := Γ) (w := w)
      (P := fun Λ => ∀ i < 0, P i Λ) (fun _ h => (Nat.not_lt_zero _ h).elim))
  | succ n ih =>
    rw [Nat.succ_mul]
    apply (ih (fun i hi => each i (by omega))).bind
    intro Λ inc previous
    obtain ⟨Θ,k,path,hk,hp⟩ := each n (by omega) Λ inc
    refine ⟨Θ,k,path,hk,?_⟩
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
    · exact mono i path.keeps (previous i h)
    · exact hp

def cookEnd (w m : Nat) := w + 2*((m+1)*m)

theorem cook_level {Γ : Ledger} {p : PHPGrid} {m w : Nat}
    (php : PHPAvailable Γ p (m+1)) (bound : ∀ i ≤ m+1, ∀ j < m+1, p i j < w) :
    ERBlock Γ w (cookEnd w m) (2*((m+1)*m) + (m+1)*(3*m+2) + (m+1)*((m+1)*(m*12)))
      (fun Λ => PHPAvailable Λ (cookQ w m) m) := by
  rw [Nat.add_assoc]
  apply (cook_allocate Γ w m p bound _ le_rfl).bind
  intro S base gates
  have phpS : PHPAvailable S p (m+1) :=
    ⟨fun i hi => (php.1 i hi).mono base, fun i k j h hk hj => (php.2 i k j h hk hj).mono base⟩
  have gate (i k : Nat) (hi : i ≤ m) (hk : k < m) :=
    gates i hi k hk (php_var_lt hi hk)
  let q := cookQ w m
  have rows := ERBlock.collect (Γ := S) (w := cookEnd w m) (unitCost := 3*m+2)
    (P := fun i T => Covers T (pigeonClause q m i).toFinset)
    (fun _ _ _ inc h => h.mono inc) (m+1) (by
      intro i hi Λ inc
      exact (cook_pigeon_tree phpS (Nat.le_of_lt_succ hi) (fun j hj => gate i j (by omega) hj)).compile inc _)
  apply rows.bind
  intro T st rowsT
  let H (i k j : Nat) (Λ : Ledger) := i < k → Covers Λ (holeClause q i k j)
  have holes : ERBlock T (cookEnd w m) (cookEnd w m) ((m+1)*((m+1)*(m*12)))
      (fun Λ => ∀ i < m+1, ∀ k < m+1, ∀ j < m, H i k j Λ) := by
    apply ERBlock.collect (fun _ _ _ inc h k hk j hj lt => (h k hk j hj lt).mono inc)
    intro i hi T₁ a
    apply ERBlock.collect (fun _ _ _ inc h j hj lt => (h j hj lt).mono inc)
    intro k hk T₂ b
    apply ERBlock.collect (fun _ _ _ inc h lt => (h lt).mono inc)
    intro j hj T₃ d
    by_cases lt : i < k
    · have tree := cook_hole_tree phpS lt (Nat.le_of_lt_succ hk) hj
          (gate i j (by omega) hj) (gate k j (by omega) hj)
      exact (tree.compile (st.trans (a.trans (b.trans d))) _).weaken le_rfl (fun _ hh _ => hh)
    · exact ⟨T₃,0,.start _ _,by decide,fun bad => (lt bad).elim⟩
  obtain ⟨Λ,k,path,hk,hΛ⟩ := holes
  exact ⟨Λ,k,path,hk,fun i hi => (rowsT i (by omega)).mono path.keeps,
    fun i b j lt hb hj => hΛ i (by omega) b (by omega) j hj lt⟩

theorem cook_refute {Γ : Ledger} (n w : Nat) (p : PHPGrid)
    (php : PHPAvailable Γ p n) (bound : ∀ i ≤ n, ∀ j < n, p i j < w) :
    ∃ Λ v k, ExtResProof Γ w Λ v k ∧ k ≤ 20*n^4 ∧ ∅ ∈ Λ := by
  induction n generalizing Γ w p with
  | zero =>
    obtain ⟨d,hd,sub⟩ := php.1 0 le_rfl
    have eq : d = ∅ := Finset.subset_empty.mp (by simpa [pigeonClause] using sub)
    exact ⟨Γ,w,0,.start _ _,by simp,eq ▸ hd⟩
  | succ m ih =>
    obtain ⟨S,k,path,hk,php'⟩ := cook_level php bound
    have small (i : Nat) (hi : i ≤ m) (j : Nat) (hj : j < m) :
        cookQ w m i j < cookEnd w m := by
      have h := php_var_lt hi hj
      unfold cookQ cookT cookEnd
      omega
    obtain ⟨T,v,s,tail,hs,empty⟩ := ih (cookEnd w m) (cookQ w m) php' small
    refine ⟨T,v,k+s,path.append tail,?_,empty⟩
    nlinarith only [hk, hs, Nat.zero_le m, Nat.zero_le (m^2), Nat.zero_le (m^3)]

/-- Cook (1976). A level shares its row and hole clauses across all users at
the next level. There are two binary definitions per cell. A reduced row costs
at most three resolutions per surviving hole plus two; a reduced hole clause
costs at most twelve, including four uses of the binary-gate helpers. -/
theorem php_extRes_poly_refutation (n : Nat) :
    ∃ Λ v steps, ExtResProof (initialLedger (phpCNF n)) ((n+1)*n) Λ v steps ∧
      steps ≤ 20*n^4 ∧ ∅ ∈ Λ :=
  cook_refute n _ _ (php_initial_available n) (fun _ hi _ hj => php_var_lt hi hj)

theorem phpCNF_unsat_via_extRes (n : Nat) : ∀ α, ¬ evalCNF α (phpCNF n) := by
  obtain ⟨_,_,_,proof,_,empty⟩ := php_extRes_poly_refutation n
  exact extRes_sound (php_initial_bound n) proof empty

end CompositionalDepth
