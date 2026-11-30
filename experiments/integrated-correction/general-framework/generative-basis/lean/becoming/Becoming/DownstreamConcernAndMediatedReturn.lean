/-
Milestone M3, Frontier 5, 25 November 2026.
`Becoming.DownstreamConcernAndMediatedReturn` — Promoted `L2` constructive 0-axiom `Init`-only core module (subsuming `TransferredConcernChain` Part 1 under Rule 4 / Board Rule 9) for
`08-METHOD.md §12` Item 12 / Frontier 5 (`Endogenous Emergence & One-Way Downstream Concern`):

- **Part 1 (`P4` Chain-Context Regularization & Reversed-Efficacy Twin):**
  Formalizes `ChainTemplateSpec` (`edges ≥ 1`, `1 ≤ upkeep i`), proves detached-island prefix
  dominance (`leadPrefix_dominates_mask`), closed-form prefix energies, the exact terminal
  acquisition equivalence (`full_chain_strictly_best_iff`), tie-break collapse
  (`tie_at_threshold_prefers_shorter`), weak-link truncation (`weak_link_truncates_before_terminal`),
  the `(4, 7, 11, 2)` greedy coordinate-descent trap (`single_site_greedy_trap_witness`),
  sacrifice-to-protect crossover (`actionCrossover_iff`), and the reversed-efficacy causal-cone
  twin (`same_act_twins_opposite_downstream`): acts agree across the downstream parameter `keep`
  and `keep` reverses their effect; no mechanism keeps `d` in both twins, since the first act sets
  `d` to `0` in one twin and `d = 0` is absorbing (`reversed_efficacy_one_twin_zero_after_first`).
- **Part 2 (Tripartite Separation, Firewall & Minimal Conditional Bridge):**
  Separates (i) epistemic harm detection (`witnessPortLaw` / `careWitnessMech`), (ii) self-concerned
  return (`Weighting.IncreasingInOwn`), and (iii) normative invariance (`Boundaries.BoundaryInvariant` /
  `StandpointInvariant` / `Significance.Unrestricted`). An inhabited `Type 0` witness meets (i) and
  (ii) and leaves `cFull` and `cSafe` unranked at every step, as does every such system whose
  updater runs over the emergence items (`tripartite_leaves_cFull_cSafe_unranked`), beside a rival
  bounded significance;
  plus explicit conditional lifts to `Unrestricted` and `cFull > cSafe`.
- **Part 3 (Arbitrary `L`-Hop Mediated Return vs True One-Way Drain):**
  Generalizes beyond 3-item `EmergenceItem` to arbitrary chain length `L = hops + 1 ≥ 2`, proving
  both the sharp latency dichotomy (`K + 1 ≤ 2 * h` viable + `OrderUpdater` convergence vs
  `2 * h + 1 ≤ K + 1` universal `AdaptiveMech` impossibility) and strict one-way drain
  indifference (`universal_causal_cone_invariance` + `uncoupled_blindness_firewall` + inhabited
  `L`-node `not_entails`).

Compiles from Lean's prelude alone (`PreludeOnly`, Lean `v4.30.0-rc2`, `0` authored axioms, `0` `MARKET_WORDS`).
-/

import Becoming.EndogenousEmergence
import Becoming.CausalConeDownstream
import Becoming.Boundaries
import Becoming.PremiseWitnesses
import Becoming.CoreHelpers

namespace Becoming

namespace DownstreamConcernAndMediatedReturn

open Generative Assurance

/-! ## Part 0: Pure-Prelude Arithmetic & List Helpers -/

theorem add_lt_add_of_le_of_lt {a b c d : Nat} (hab : a ≤ b) (hcd : c < d) :
    a + c < b + d :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_right hab c) (Nat.add_lt_add_left hcd b)

theorem add_lt_add_of_lt_of_le {a b c d : Nat} (hab : a < b) (hcd : c ≤ d) :
    a + c < b + d :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_right hab c) (Nat.add_le_add_left hcd b)

def mem_append_elim {α : Type} {x : α} : ∀ {xs ys : List α}, x ∈ xs ++ ys → x ∈ xs ∨ x ∈ ys
  | [], _, h => Or.inr h
  | _ :: _, _, .head _ => Or.inl (.head _)
  | _ :: _, _, .tail _ h =>
    match mem_append_elim h with
    | .inl hx => Or.inl (.tail _ hx)
    | .inr hy => Or.inr hy

def mem_append_left {α : Type} {x : α} : ∀ {xs : List α} (ys : List α), x ∈ xs → x ∈ xs ++ ys
  | [], _, h => absurd h ListTests.not_mem_nil
  | _ :: _, _, .head _ => .head _
  | _ :: _, ys, .tail _ h => .tail _ (mem_append_left ys h)

def mem_append_right {α : Type} {x : α} : ∀ (xs : List α) {ys : List α}, x ∈ ys → x ∈ xs ++ ys
  | [], _, h => h
  | _ :: xs, _, h => .tail _ (mem_append_right xs h)

def natRange : Nat → List Nat
  | 0 => []
  | n + 1 => natRange n ++ [n]

theorem mem_natRange_iff (i : Nat) : ∀ L : Nat, i ∈ natRange L ↔ i < L
  | 0 => ⟨fun h => absurd h ListTests.not_mem_nil, fun h => absurd h (Nat.not_lt_zero i)⟩
  | L + 1 => by
    have ih := mem_natRange_iff i L
    refine ⟨fun h => ?_, fun h => ?_⟩
    · cases mem_append_elim h with
      | inl hL => exact Nat.lt_succ_of_lt (ih.mp hL)
      | inr hTail =>
        cases hTail with
        | head => exact Nat.lt_succ_self i
        | tail _ hNil => exact absurd hNil ListTests.not_mem_nil
    · cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with
      | inl hLt => exact mem_append_left [L] (ih.mpr hLt)
      | inr hEq =>
        subst hEq
        exact mem_append_right (natRange i) (.head _)

/-! ## Part 1: Astra Ultra `P4` Chain-Context Regularization & Reversed-Efficacy Twin -/

/-- Finite `m = edges + 1 ≥ 2` ordered template chain where private return contrast `evidence`
enters ONLY at template `0`, each active template draws positive `upkeep i ≥ 1`, and neighboring
templates `(k, k + 1)` share upstream co-usage `coUsage k`. -/
structure ChainTemplateSpec : Type where
  edges : Nat
  edges_pos : 1 ≤ edges
  evidence : Nat
  upkeep : Nat → Nat
  upkeep_pos : ∀ i, i ≤ edges → 1 ≤ upkeep i
  coUsage : Nat → Nat

/-- Prefix sum `f 0 + ... + f (k - 1)` defined by structural recursion on `k`. -/
def prefixSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => prefixSum f k + f k

/-- Total active template upkeep over indices `0 .. n - 1`. -/
def upkeepSum (S : ChainTemplateSpec) (b : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => upkeepSum S b k + cond (b k) (S.upkeep k) 0

/-- Total neighbor disagreement penalty over edges `0 .. n - 1`. -/
def disagreeSum (S : ChainTemplateSpec) (b : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => disagreeSum S b k + (if b k == b (k + 1) then 0 else S.coUsage k)

/-- Chain-context regularization energy `E(b)`. -/
def energy (S : ChainTemplateSpec) (b : Nat → Bool) : Nat :=
  (if b 0 then 0 else S.evidence) + upkeepSum S b (S.edges + 1) + disagreeSum S b S.edges

/-- Count of active bits in mask `b` across `0 .. n - 1`. -/
def activeCountUpTo (b : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => activeCountUpTo b k + cond (b k) 1 0

/-- Total active templates in `[0 .. edges]`. -/
def activeCount (edges : Nat) (b : Nat → Bool) : Nat :=
  activeCountUpTo b (edges + 1)

/-- Strict tie-breaking order (`b₁` strictly preferred over `b₂`: lower energy, or equal energy
and strictly fewer active templates). -/
def tieLt (S : ChainTemplateSpec) (b₁ b₂ : Nat → Bool) : Prop :=
  energy S b₁ < energy S b₂ ∨
    (energy S b₁ = energy S b₂ ∧ activeCount S.edges b₁ < activeCount S.edges b₂)

/-- Canonical `k`-bit contiguous `true` prefix mask (`i < k`). -/
def prefixMask (k i : Nat) : Bool := Nat.blt i k

/-- Structural search for the first `false` index starting at `i` with fuel `fuel`. -/
def firstFalseFrom (b : Nat → Bool) (i : Nat) : Nat → Nat
  | 0 => i
  | fuel + 1 => if b i then firstFalseFrom b (i + 1) fuel else i

/-- Maximal leading contiguous `true`-prefix length within `[0 .. n - 1]`. -/
def leadLen (b : Nat → Bool) (n : Nat) : Nat :=
  firstFalseFrom b 0 n

theorem firstFalseFrom_le (b : Nat → Bool) :
    ∀ (fuel i : Nat), firstFalseFrom b i fuel ≤ i + fuel
  | 0, i => Nat.le_refl i
  | fuel + 1, i => by
    show (if b i then firstFalseFrom b (i + 1) fuel else i) ≤ i + (fuel + 1)
    cases hbi : b i with
    | false => exact Nat.le_add_right i (fuel + 1)
    | true =>
      have ih := firstFalseFrom_le b fuel (i + 1)
      have hEq : (i + 1) + fuel = i + (fuel + 1) := by
        rw [Nat.add_assoc, Nat.add_comm 1 fuel]
      exact Nat.le_trans ih (Nat.le_of_eq hEq)

theorem firstFalseFrom_true_before (b : Nat → Bool) :
    ∀ (fuel i j : Nat), i ≤ j → j < firstFalseFrom b i fuel → b j = true
  | 0, i, j, hij, hj => absurd (Nat.lt_of_le_of_lt hij hj) (Nat.lt_irrefl i)
  | fuel + 1, i, j, hij, hj => by
    cases hbi : b i with
    | false =>
      change j < (if b i then firstFalseFrom b (i + 1) fuel else i) at hj
      rw [hbi] at hj
      have hj' : j < i := hj
      exact absurd (Nat.lt_of_le_of_lt hij hj') (Nat.lt_irrefl i)
    | true =>
      cases Nat.eq_or_lt_of_le hij with
      | inl heq => subst heq; exact hbi
      | inr hlt =>
        change j < (if b i then firstFalseFrom b (i + 1) fuel else i) at hj
        rw [hbi] at hj
        exact firstFalseFrom_true_before b fuel (i + 1) j hlt hj

theorem firstFalseFrom_false_at (b : Nat → Bool) :
    ∀ (fuel i : Nat), firstFalseFrom b i fuel < i + fuel → b (firstFalseFrom b i fuel) = false
  | 0, i, h => absurd h (Nat.lt_irrefl i)
  | fuel + 1, i, h => by
    cases hbi : b i with
    | false =>
      show b (if b i then firstFalseFrom b (i + 1) fuel else i) = false
      rw [hbi]
      exact hbi
    | true =>
      show b (if b i then firstFalseFrom b (i + 1) fuel else i) = false
      rw [hbi]
      change (if b i then firstFalseFrom b (i + 1) fuel else i) < i + (fuel + 1) at h
      rw [hbi, Nat.add_comm fuel 1, ← Nat.add_assoc] at h
      exact firstFalseFrom_false_at b fuel (i + 1) h

theorem leadLen_le (b : Nat → Bool) (n : Nat) : leadLen b n ≤ n := by
  have h := firstFalseFrom_le b n 0
  rw [Nat.zero_add] at h
  exact h

theorem leadLen_true_before (b : Nat → Bool) (n j : Nat) (hj : j < leadLen b n) :
    b j = true :=
  firstFalseFrom_true_before b n 0 j (Nat.zero_le j) hj

theorem leadLen_false_at (b : Nat → Bool) (n : Nat) (h : leadLen b n < n) :
    b (leadLen b n) = false := by
  apply firstFalseFrom_false_at b n 0
  rw [Nat.zero_add]
  exact h

theorem prefixMask_true_iff (k i : Nat) : prefixMask k i = true ↔ i < k :=
  CoreHelpers.natBlt_true_iff

theorem prefixMask_false_iff (k i : Nat) : prefixMask k i = false ↔ k ≤ i :=
  CoreHelpers.natBlt_false_iff

theorem prefixMask_le_b_of_lead (b : Nat → Bool) (n : Nat) :
    ∀ i, prefixMask (leadLen b n) i = true → b i = true :=
  fun i hi => leadLen_true_before b n i ((prefixMask_true_iff (leadLen b n) i).mp hi)

theorem upkeepSum_le_of_impl (S : ChainTemplateSpec) (b₁ b₂ : Nat → Bool)
    (hImpl : ∀ i, b₁ i = true → b₂ i = true) :
    ∀ k, upkeepSum S b₁ k ≤ upkeepSum S b₂ k
  | 0 => Nat.le_refl 0
  | k + 1 => by
    have ih := upkeepSum_le_of_impl S b₁ b₂ hImpl k
    show upkeepSum S b₁ k + cond (b₁ k) (S.upkeep k) 0 ≤
      upkeepSum S b₂ k + cond (b₂ k) (S.upkeep k) 0
    cases hb1 : b₁ k with
    | false => exact Nat.le_trans ih (Nat.le_add_right _ _)
    | true =>
      have hb2 : b₂ k = true := hImpl k hb1
      rw [hb2]
      exact Nat.add_le_add_right ih (S.upkeep k)

theorem upkeepSum_lt_of_impl_and_witness (S : ChainTemplateSpec) (b₁ b₂ : Nat → Bool)
    (hImpl : ∀ i, b₁ i = true → b₂ i = true) :
    ∀ k j, j < k → b₁ j = false → b₂ j = true → 1 ≤ S.upkeep j →
      upkeepSum S b₁ k < upkeepSum S b₂ k
  | 0, _, hj, _, _, _ => absurd hj (Nat.not_lt_zero _)
  | k + 1, j, hj, hb1j, hb2j, hpos => by
    show upkeepSum S b₁ k + cond (b₁ k) (S.upkeep k) 0 <
      upkeepSum S b₂ k + cond (b₂ k) (S.upkeep k) 0
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with
    | inl hjk =>
      have ih := upkeepSum_lt_of_impl_and_witness S b₁ b₂ hImpl k j hjk hb1j hb2j hpos
      cases hb1k : b₁ k with
      | false => exact Nat.lt_of_lt_of_le ih (Nat.le_add_right _ _)
      | true =>
        have hb2k : b₂ k = true := hImpl k hb1k
        rw [hb2k]
        exact Nat.add_lt_add_right ih (S.upkeep k)
    | inr heq =>
      subst heq
      have hle := upkeepSum_le_of_impl S b₁ b₂ hImpl j
      rw [hb1j, hb2j]
      exact add_lt_add_of_le_of_lt hle (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 0) hpos)

theorem activeCountUpTo_le_of_impl (b₁ b₂ : Nat → Bool)
    (hImpl : ∀ i, b₁ i = true → b₂ i = true) :
    ∀ k, activeCountUpTo b₁ k ≤ activeCountUpTo b₂ k
  | 0 => Nat.le_refl 0
  | k + 1 => by
    have ih := activeCountUpTo_le_of_impl b₁ b₂ hImpl k
    show activeCountUpTo b₁ k + cond (b₁ k) 1 0 ≤ activeCountUpTo b₂ k + cond (b₂ k) 1 0
    cases hb1 : b₁ k with
    | false => exact Nat.le_trans ih (Nat.le_add_right _ _)
    | true =>
      have hb2 : b₂ k = true := hImpl k hb1
      rw [hb2]
      exact Nat.add_le_add_right ih 1

theorem disagreeSum_prefix_le (S : ChainTemplateSpec) (b : Nat → Bool) (n : Nat)
    (hn : S.edges < n) :
    ∀ k, k ≤ S.edges → disagreeSum S (prefixMask (leadLen b n)) k ≤ disagreeSum S b k
  | 0, _ => Nat.le_refl 0
  | k + 1, hk => by
    have ih := disagreeSum_prefix_le S b n hn k (Nat.le_of_lt hk)
    let L := leadLen b n
    let p := prefixMask L
    show disagreeSum S p k + (if p k == p (k + 1) then 0 else S.coUsage k) ≤
      disagreeSum S b k + (if b k == b (k + 1) then 0 else S.coUsage k)
    cases Nat.lt_or_ge (k + 1) L with
    | inl hlt =>
      have hpk : p k = true := (prefixMask_true_iff L k).mpr (Nat.lt_trans (Nat.lt_succ_self k) hlt)
      have hpk1 : p (k + 1) = true := (prefixMask_true_iff L (k + 1)).mpr hlt
      have heq : (if p k == p (k + 1) then 0 else S.coUsage k) = 0 := by rw [hpk, hpk1]; rfl
      rw [heq, Nat.add_zero]
      exact Nat.le_trans ih (Nat.le_add_right _ _)
    | inr hge =>
      cases Nat.eq_or_lt_of_le hge with
      | inl heq =>
        have hLt : k < L := heq ▸ Nat.lt_succ_self k
        have hpk : p k = true := (prefixMask_true_iff L k).mpr hLt
        have hpk1 : p (k + 1) = false := (prefixMask_false_iff L (k + 1)).mpr (Nat.le_of_eq heq)
        have hbk : b k = true := leadLen_true_before b n k hLt
        have hLn : L < n := by rw [heq]; exact Nat.lt_of_le_of_lt hk hn
        have hbk1 : b (k + 1) = false := by rw [← heq]; exact leadLen_false_at b n hLn
        have hpEq : (if p k == p (k + 1) then 0 else S.coUsage k) = S.coUsage k := by
          rw [hpk, hpk1]; rfl
        have hbEq : (if b k == b (k + 1) then 0 else S.coUsage k) = S.coUsage k := by
          rw [hbk, hbk1]; rfl
        rw [hpEq, hbEq]
        exact Nat.add_le_add_right ih (S.coUsage k)
      | inr hgt =>
        have hpk : p k = false := (prefixMask_false_iff L k).mpr (Nat.le_of_lt_succ hgt)
        have hpk1 : p (k + 1) = false := (prefixMask_false_iff L (k + 1)).mpr (Nat.le_of_lt hgt)
        have heq : (if p k == p (k + 1) then 0 else S.coUsage k) = 0 := by rw [hpk, hpk1]; rfl
        rw [heq, Nat.add_zero]
        exact Nat.le_trans ih (Nat.le_add_right _ _)

/-- **Detached-Island Prefix Dominance (`leadPrefix_dominates_mask`):**
Replacing any mask `b` by its leading contiguous `true` prefix `prefixMask (leadLen b (S.edges + 1))`
never raises energy or active count, and strictly lowers energy whenever `b` disagrees with that
prefix on `[0 .. S.edges]` (i.e., retains any detached `true` island). -/
theorem leadPrefix_dominates_mask (S : ChainTemplateSpec) (b : Nat → Bool) :
    let p := prefixMask (leadLen b (S.edges + 1))
    energy S p ≤ energy S b ∧
      activeCount S.edges p ≤ activeCount S.edges b ∧
      ((∃ i, i ≤ S.edges ∧ b i ≠ p i) → energy S p < energy S b) := by
  let n := S.edges + 1
  let L := leadLen b n
  let p := prefixMask L
  have hImpl : ∀ i, p i = true → b i = true := prefixMask_le_b_of_lead b n
  have hZeroEq : (if p 0 then 0 else S.evidence) = (if b 0 then 0 else S.evidence) := by
    cases hL : L with
    | zero =>
      have hp0 : p 0 = false := (prefixMask_false_iff L 0).mpr (Nat.le_of_eq hL)
      have hb0 : b 0 = false := by
        have hLn : L < n := by rw [hL]; exact Nat.zero_lt_succ S.edges
        have hbf := leadLen_false_at b n hLn
        change b L = false at hbf
        rw [hL] at hbf
        exact hbf
      rw [hp0, hb0]
    | succ k =>
      have h0L : 0 < L := by rw [hL]; exact Nat.zero_lt_succ k
      have hp0 : p 0 = true := (prefixMask_true_iff L 0).mpr h0L
      have hb0 : b 0 = true := hImpl 0 hp0
      rw [hp0, hb0]
  have hUp : upkeepSum S p n ≤ upkeepSum S b n := upkeepSum_le_of_impl S p b hImpl n
  have hDis : disagreeSum S p S.edges ≤ disagreeSum S b S.edges :=
    disagreeSum_prefix_le S b n (Nat.lt_succ_self S.edges) S.edges (Nat.le_refl S.edges)
  have hEn : energy S p ≤ energy S b := by
    unfold energy
    rw [hZeroEq]
    exact Nat.add_le_add (Nat.add_le_add_left hUp _) hDis
  have hAct : activeCount S.edges p ≤ activeCount S.edges b :=
    activeCountUpTo_le_of_impl p b hImpl n
  refine ⟨hEn, hAct, ?_⟩
  intro ⟨j, hj, hne⟩
  have hpk : p j = false := by
    cases hpj : p j with
    | false => rfl
    | true => exact absurd ((hImpl j hpj).trans hpj.symm) hne
  have hbk : b j = true := by
    cases hbj : b j with
    | true => rfl
    | false => exact absurd (hbj.trans hpk.symm) hne
  have hUpLt : upkeepSum S p n < upkeepSum S b n :=
    upkeepSum_lt_of_impl_and_witness S p b hImpl n j (Nat.lt_succ_of_le hj) hpk hbk (S.upkeep_pos j hj)
  unfold energy
  rw [hZeroEq]
  exact add_lt_add_of_lt_of_le (Nat.add_lt_add_left hUpLt _) hDis

theorem upkeepSum_prefix_eq (S : ChainTemplateSpec) :
    ∀ (m k : Nat), k ≤ m → upkeepSum S (prefixMask k) m = prefixSum S.upkeep k := by
  intro m
  induction m with
  | zero =>
    intro k hk
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    rw [hk0]
    rfl
  | succ m ih =>
    intro k hk
    cases k with
    | zero =>
      have hpf : prefixMask 0 m = false := (prefixMask_false_iff 0 m).mpr (Nat.zero_le m)
      show upkeepSum S (prefixMask 0) m + cond (prefixMask 0 m) (S.upkeep m) 0 = prefixSum S.upkeep 0
      rw [ih 0 (Nat.zero_le m), hpf]
      rfl
    | succ k =>
      cases Nat.eq_or_lt_of_le (Nat.le_of_succ_le_succ hk) with
      | inl heq =>
        have hlt : prefixMask (k + 1) k = true := (prefixMask_true_iff (k + 1) k).mpr (Nat.lt_succ_self k)
        have hEqMask : ∀ j, j < k → prefixMask (k + 1) j = prefixMask k j := by
          intro j hj
          have h1 : prefixMask (k + 1) j = true := (prefixMask_true_iff (k + 1) j).mpr (Nat.lt_succ_of_lt hj)
          have h2 : prefixMask k j = true := (prefixMask_true_iff k j).mpr hj
          exact h1.trans h2.symm
        have congrUp : ∀ q, q ≤ k → upkeepSum S (prefixMask (k + 1)) q = upkeepSum S (prefixMask k) q := by
          intro q hqk
          induction q with
          | zero => rfl
          | succ q ihq =>
            show upkeepSum S (prefixMask (k + 1)) q + cond (prefixMask (k + 1) q) (S.upkeep q) 0 =
              upkeepSum S (prefixMask k) q + cond (prefixMask k q) (S.upkeep q) 0
            rw [ihq (Nat.le_of_lt hqk), hEqMask q hqk]
        rw [heq]
        show upkeepSum S (prefixMask (m + 1)) m + cond (prefixMask (m + 1) m) (S.upkeep m) 0 =
          prefixSum S.upkeep m + S.upkeep m
        have hltM : prefixMask (m + 1) m = true := (prefixMask_true_iff (m + 1) m).mpr (Nat.lt_succ_self m)
        have hEqM : ∀ j, j < m → prefixMask (m + 1) j = prefixMask m j := fun j hj =>
          heq ▸ hEqMask j (heq.symm ▸ hj)
        have congrM : ∀ q, q ≤ m → upkeepSum S (prefixMask (m + 1)) q = upkeepSum S (prefixMask m) q := by
          intro q hqm
          induction q with
          | zero => rfl
          | succ q ihq =>
            show upkeepSum S (prefixMask (m + 1)) q + cond (prefixMask (m + 1) q) (S.upkeep q) 0 =
              upkeepSum S (prefixMask m) q + cond (prefixMask m q) (S.upkeep q) 0
            rw [ihq (Nat.le_of_lt hqm), hEqM q hqm]
        rw [congrM m (Nat.le_refl m), ih m (Nat.le_refl m), hltM]
        rfl
      | inr hlt =>
        have hpf : prefixMask (k + 1) m = false := (prefixMask_false_iff (k + 1) m).mpr hlt
        show upkeepSum S (prefixMask (k + 1)) m + cond (prefixMask (k + 1) m) (S.upkeep m) 0 =
          prefixSum S.upkeep (k + 1)
        rw [ih (k + 1) hlt, hpf]
        exact Nat.add_zero _

theorem activeCountUpTo_prefix_eq :
    ∀ (m k : Nat), k ≤ m → activeCountUpTo (prefixMask k) m = k := by
  intro m
  induction m with
  | zero =>
    intro k hk
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    rw [hk0]
    rfl
  | succ m ih =>
    intro k hk
    cases k with
    | zero =>
      have hpf : prefixMask 0 m = false := (prefixMask_false_iff 0 m).mpr (Nat.zero_le m)
      show activeCountUpTo (prefixMask 0) m + cond (prefixMask 0 m) 1 0 = 0
      rw [ih 0 (Nat.zero_le m), hpf]
      rfl
    | succ k =>
      cases Nat.eq_or_lt_of_le (Nat.le_of_succ_le_succ hk) with
      | inl heq =>
        rw [heq]
        show activeCountUpTo (prefixMask (m + 1)) m + cond (prefixMask (m + 1) m) 1 0 = m + 1
        have hltM : prefixMask (m + 1) m = true := (prefixMask_true_iff (m + 1) m).mpr (Nat.lt_succ_self m)
        have hEqM : ∀ j, j < m → prefixMask (m + 1) j = prefixMask m j := by
          intro j hj
          have h1 : prefixMask (m + 1) j = true := (prefixMask_true_iff (m + 1) j).mpr (Nat.lt_succ_of_lt hj)
          have h2 : prefixMask m j = true := (prefixMask_true_iff m j).mpr hj
          exact h1.trans h2.symm
        have congrM : ∀ q, q ≤ m → activeCountUpTo (prefixMask (m + 1)) q = activeCountUpTo (prefixMask m) q := by
          intro q hqm
          induction q with
          | zero => rfl
          | succ q ihq =>
            show activeCountUpTo (prefixMask (m + 1)) q + cond (prefixMask (m + 1) q) 1 0 =
              activeCountUpTo (prefixMask m) q + cond (prefixMask m q) 1 0
            rw [ihq (Nat.le_of_lt hqm), hEqM q hqm]
        rw [congrM m (Nat.le_refl m), ih m (Nat.le_refl m), hltM]
        rfl
      | inr hlt =>
        have hpf : prefixMask (k + 1) m = false := (prefixMask_false_iff (k + 1) m).mpr hlt
        show activeCountUpTo (prefixMask (k + 1)) m + cond (prefixMask (k + 1) m) 1 0 = k + 1
        rw [ih (k + 1) hlt, hpf]
        exact Nat.add_zero _

theorem activeCount_prefix_eq (edges k : Nat) (hk : k ≤ edges + 1) :
    activeCount edges (prefixMask k) = k :=
  activeCountUpTo_prefix_eq (edges + 1) k hk

theorem disagreeSum_prefix_zero (S : ChainTemplateSpec) :
    ∀ m, disagreeSum S (prefixMask 0) m = 0
  | 0 => rfl
  | m + 1 => by
    have ih := disagreeSum_prefix_zero S m
    have h1 : prefixMask 0 m = false := (prefixMask_false_iff 0 m).mpr (Nat.zero_le m)
    have h2 : prefixMask 0 (m + 1) = false := (prefixMask_false_iff 0 (m + 1)).mpr (Nat.zero_le _)
    show disagreeSum S (prefixMask 0) m + (if prefixMask 0 m == prefixMask 0 (m + 1) then 0 else S.coUsage m) = 0
    rw [ih, h1, h2]; rfl

theorem disagreeSum_prefix_full (S : ChainTemplateSpec) :
    ∀ m, m ≤ S.edges → disagreeSum S (prefixMask (S.edges + 1)) m = 0
  | 0, _ => rfl
  | m + 1, hm => by
    have ih := disagreeSum_prefix_full S m (Nat.le_of_lt hm)
    have h1 : prefixMask (S.edges + 1) m = true :=
      (prefixMask_true_iff (S.edges + 1) m).mpr (Nat.lt_succ_of_lt hm)
    have h2 : prefixMask (S.edges + 1) (m + 1) = true :=
      (prefixMask_true_iff (S.edges + 1) (m + 1)).mpr (Nat.succ_lt_succ hm)
    show disagreeSum S (prefixMask (S.edges + 1)) m +
        (if prefixMask (S.edges + 1) m == prefixMask (S.edges + 1) (m + 1) then 0 else S.coUsage m) = 0
    rw [ih, h1, h2]; rfl

theorem disagreeSum_prefix_mid (S : ChainTemplateSpec) (r : Nat) :
    ∀ m, r < m → disagreeSum S (prefixMask (r + 1)) m = S.coUsage r
  | 0, hr => absurd hr (Nat.not_lt_zero r)
  | m + 1, hr => by
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hr) with
    | inl heq =>
      subst heq
      have hPrev : ∀ q, q ≤ r → disagreeSum S (prefixMask (r + 1)) q = 0 := by
        intro q hqr
        induction q with
        | zero => rfl
        | succ q ihq =>
          have h1 : prefixMask (r + 1) q = true :=
            (prefixMask_true_iff (r + 1) q).mpr (Nat.lt_succ_of_lt hqr)
          have h2 : prefixMask (r + 1) (q + 1) = true :=
            (prefixMask_true_iff (r + 1) (q + 1)).mpr (Nat.succ_le_succ hqr)
          show disagreeSum S (prefixMask (r + 1)) q +
              (if prefixMask (r + 1) q == prefixMask (r + 1) (q + 1) then 0 else S.coUsage q) = 0
          rw [ihq (Nat.le_of_lt hqr), h1, h2]; rfl
      have h1 : prefixMask (r + 1) r = true := (prefixMask_true_iff (r + 1) r).mpr (Nat.lt_succ_self r)
      have h2 : prefixMask (r + 1) (r + 1) = false := (prefixMask_false_iff (r + 1) (r + 1)).mpr (Nat.le_refl _)
      show disagreeSum S (prefixMask (r + 1)) r +
          (if prefixMask (r + 1) r == prefixMask (r + 1) (r + 1) then 0 else S.coUsage r) = S.coUsage r
      rw [hPrev r (Nat.le_refl r), h1, h2]
      exact Nat.zero_add _
    | inr hlt =>
      have ih := disagreeSum_prefix_mid S r m hlt
      have h1 : prefixMask (r + 1) m = false := (prefixMask_false_iff (r + 1) m).mpr hlt
      have h2 : prefixMask (r + 1) (m + 1) = false :=
        (prefixMask_false_iff (r + 1) (m + 1)).mpr (Nat.le_succ_of_le hlt)
      show disagreeSum S (prefixMask (r + 1)) m +
          (if prefixMask (r + 1) m == prefixMask (r + 1) (m + 1) then 0 else S.coUsage m) = S.coUsage r
      rw [ih, h1, h2]; rfl

/-- Exact energy of the empty prefix `0..0`. -/
theorem energy_prefix_zero (S : ChainTemplateSpec) :
    energy S (prefixMask 0) = S.evidence := by
  unfold energy
  have h0 : prefixMask 0 0 = false := (prefixMask_false_iff 0 0).mpr (Nat.le_refl 0)
  rw [h0, upkeepSum_prefix_eq S (S.edges + 1) 0 (Nat.zero_le _), disagreeSum_prefix_zero]
  rfl

/-- Exact energy of a proper nonempty prefix `0..r` (`r < S.edges`). -/
theorem energy_prefix_mid (S : ChainTemplateSpec) (r : Nat) (hr : r < S.edges) :
    energy S (prefixMask (r + 1)) = prefixSum S.upkeep (r + 1) + S.coUsage r := by
  unfold energy
  have h0 : prefixMask (r + 1) 0 = true := (prefixMask_true_iff (r + 1) 0).mpr (Nat.zero_lt_succ r)
  rw [h0, upkeepSum_prefix_eq S (S.edges + 1) (r + 1) (Nat.succ_le_succ (Nat.le_of_lt hr)),
    disagreeSum_prefix_mid S r S.edges hr]
  exact congrArg (· + S.coUsage r) (Nat.zero_add _)

/-- Exact energy of the full chain prefix `1..1`. -/
theorem energy_prefix_full (S : ChainTemplateSpec) :
    energy S (prefixMask (S.edges + 1)) = prefixSum S.upkeep (S.edges + 1) := by
  unfold energy
  have h0 : prefixMask (S.edges + 1) 0 = true :=
    (prefixMask_true_iff (S.edges + 1) 0).mpr (Nat.zero_lt_succ S.edges)
  rw [h0, upkeepSum_prefix_eq S (S.edges + 1) (S.edges + 1) (Nat.le_refl _),
    disagreeSum_prefix_full S S.edges (Nat.le_refl _)]
  change 0 + prefixSum S.upkeep (S.edges + 1) + 0 = prefixSum S.upkeep (S.edges + 1)
  rw [Nat.zero_add, Nat.add_zero]

/-- **Exact Terminal Acquisition Threshold (`full_chain_strictly_best_iff`):**
Under smaller-`activeCount` tie-breaking, the full chain `prefixMask (S.edges + 1)` strictly beats
every mask `b` that omits at least one template in `[0 .. S.edges]` **iff**
`C_{edges+1} < N ∧ ∀ k < edges, C_{edges+1} < C_{k+1} + w_k`. -/
theorem full_chain_strictly_best_iff (S : ChainTemplateSpec) :
    (prefixSum S.upkeep (S.edges + 1) < S.evidence ∧
      ∀ k, k < S.edges → prefixSum S.upkeep (S.edges + 1) < prefixSum S.upkeep (k + 1) + S.coUsage k) ↔
    (∀ b : Nat → Bool, (∃ i, i ≤ S.edges ∧ b i = false) →
      tieLt S (prefixMask (S.edges + 1)) b) := by
  constructor
  · intro ⟨hN, hW⟩ b ⟨i, hi, hbi⟩
    let L := leadLen b (S.edges + 1)
    have hDom := leadPrefix_dominates_mask S b
    have hL_le : L ≤ S.edges := by
      cases Nat.lt_or_ge L (S.edges + 1) with
      | inl hlt => exact Nat.le_of_lt_succ hlt
      | inr hge =>
        have hEq : L = S.edges + 1 := Nat.le_antisymm (leadLen_le b (S.edges + 1)) hge
        have hbTrue : b i = true :=
          leadLen_true_before b (S.edges + 1) i (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le hi) (Nat.le_of_eq hEq.symm))
        exact absurd (hbTrue.symm.trans hbi) (by decide)
    cases hL : L with
    | zero =>
      have hLt : energy S (prefixMask (S.edges + 1)) < energy S (prefixMask 0) := by
        rw [energy_prefix_full, energy_prefix_zero]
        exact hN
      have hLe : energy S (prefixMask 0) ≤ energy S b := hL ▸ hDom.1
      exact Or.inl (Nat.lt_of_lt_of_le hLt hLe)
    | succ r =>
      have hr : r < S.edges := by rw [hL] at hL_le; exact hL_le
      have hLt : energy S (prefixMask (S.edges + 1)) < energy S (prefixMask (r + 1)) := by
        rw [energy_prefix_full, energy_prefix_mid S r hr]
        exact hW r hr
      have hLe : energy S (prefixMask (r + 1)) ≤ energy S b := hL ▸ hDom.1
      exact Or.inl (Nat.lt_of_lt_of_le hLt hLe)
  · intro hBest
    refine ⟨?_, fun k hk => ?_⟩
    · have hTie := hBest (prefixMask 0) ⟨0, Nat.zero_le S.edges, (prefixMask_false_iff 0 0).mpr (Nat.zero_le 0)⟩
      unfold tieLt at hTie
      rw [energy_prefix_full, energy_prefix_zero] at hTie
      cases hTie with
      | inl hLt => exact hLt
      | inr hEq =>
        have hActF : activeCount S.edges (prefixMask (S.edges + 1)) = S.edges + 1 :=
          activeCount_prefix_eq S.edges (S.edges + 1) (Nat.le_refl _)
        have hActZ : activeCount S.edges (prefixMask 0) = 0 :=
          activeCount_prefix_eq S.edges 0 (Nat.zero_le _)
        rw [hActF, hActZ] at hEq
        exact absurd hEq.2 (Nat.not_lt_zero _)
    · have hFalse : prefixMask (k + 1) S.edges = false :=
        (prefixMask_false_iff (k + 1) S.edges).mpr hk
      have hTie := hBest (prefixMask (k + 1)) ⟨S.edges, Nat.le_refl S.edges, hFalse⟩
      unfold tieLt at hTie
      rw [energy_prefix_full, energy_prefix_mid S k hk] at hTie
      cases hTie with
      | inl hLt => exact hLt
      | inr hEq =>
        have hActF : activeCount S.edges (prefixMask (S.edges + 1)) = S.edges + 1 :=
          activeCount_prefix_eq S.edges (S.edges + 1) (Nat.le_refl _)
        have hActM : activeCount S.edges (prefixMask (k + 1)) = k + 1 :=
          activeCount_prefix_eq S.edges (k + 1) (Nat.le_of_lt (Nat.succ_lt_succ hk))
        rw [hActF, hActM] at hEq
        exact absurd hEq.2 (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.le_of_lt hk)))

/-- **Tie-Break Boundary (`tie_at_threshold_prefers_shorter`):**
When `C_{edges+1} = N`, the empty mask `prefixMask 0` achieves equal energy and strictly fewer active
templates, beating `prefixMask (S.edges + 1)` under `tieLt`. -/
theorem tie_at_threshold_prefers_shorter (S : ChainTemplateSpec)
    (hEq : prefixSum S.upkeep (S.edges + 1) = S.evidence) :
    tieLt S (prefixMask 0) (prefixMask (S.edges + 1)) := by
  refine Or.inr ⟨?_, ?_⟩
  · rw [energy_prefix_zero, energy_prefix_full, hEq]
  · rw [activeCount_prefix_eq S.edges 0 (Nat.zero_le _),
      activeCount_prefix_eq S.edges (S.edges + 1) (Nat.le_refl _)]
    exact Nat.zero_lt_succ S.edges

/-- **Weak-Link Truncation (`weak_link_truncates_before_terminal`):**
If an intermediate edge `k < S.edges` satisfies `C_{edges+1} ≥ C_{k+1} + w_k`, the shorter prefix
`prefixMask (k + 1)` strictly beats the full chain `prefixMask (S.edges + 1)` under `tieLt`. -/
theorem weak_link_truncates_before_terminal (S : ChainTemplateSpec) (k : Nat) (hk : k < S.edges)
    (hWeak : prefixSum S.upkeep (S.edges + 1) ≥ prefixSum S.upkeep (k + 1) + S.coUsage k) :
    tieLt S (prefixMask (k + 1)) (prefixMask (S.edges + 1)) := by
  cases Nat.eq_or_lt_of_le hWeak with
  | inl hEq =>
    refine Or.inr ⟨?_, ?_⟩
    · rw [energy_prefix_mid S k hk, energy_prefix_full, hEq]
    · rw [activeCount_prefix_eq S.edges (k + 1) (Nat.le_of_lt (Nat.succ_lt_succ hk)),
        activeCount_prefix_eq S.edges (S.edges + 1) (Nat.le_refl _)]
      exact Nat.succ_lt_succ hk
  | inr hLt =>
    refine Or.inl ?_
    rw [energy_prefix_mid S k hk, energy_prefix_full]
    exact hLt

/-- **Single-Site Greedy Coordinate-Descent Trap (`single_site_greedy_trap_witness`):**
For `m = 2`, `upkeep = (1, 1)`, `coUsage 0 = 6`, `evidence = 4`, the four mask energies
`(00, 10, 01, 11)` equal `(4, 7, 11, 2)`: every 1-bit flip from `00` strictly raises energy while
`11` is uniquely globally optimal. -/
def greedyTrapSpec : ChainTemplateSpec where
  edges := 1
  edges_pos := Nat.le_refl 1
  evidence := 4
  upkeep := fun _ => 1
  upkeep_pos _ _ := Nat.le_refl 1
  coUsage := fun _ => 6

def mask00 : Nat → Bool := fun _ => false
def mask10 : Nat → Bool := fun i => Nat.beq i 0
def mask01 : Nat → Bool := fun i => Nat.beq i 1
def mask11 : Nat → Bool := fun _ => true

theorem single_site_greedy_trap_witness :
    energy greedyTrapSpec mask00 = 4 ∧
    energy greedyTrapSpec mask10 = 7 ∧
    energy greedyTrapSpec mask01 = 11 ∧
    energy greedyTrapSpec mask11 = 2 ∧
    energy greedyTrapSpec mask00 < energy greedyTrapSpec mask10 ∧
    energy greedyTrapSpec mask00 < energy greedyTrapSpec mask01 ∧
    energy greedyTrapSpec mask11 < energy greedyTrapSpec mask00 := by
  exact ⟨rfl, rfl, rfl, rfl, by decide, by decide, by decide⟩

/-- Candidate actions at template `edges` (`selfish` vs `protect`). -/
inductive TransferAct : Type where
  | selfish
  | protect

/-- Action score driven by terminal feature `bTerm`, transfer weight `gain`, and public forecast `z`. -/
def actionScore (basePriv outlay gain : Nat) (bTerm : Bool) (z : TransferAct → Nat) :
    TransferAct → Nat
  | .selfish => (basePriv + outlay) + (if bTerm then gain else 0) * z .selfish
  | .protect => basePriv + (if bTerm then gain else 0) * z .protect

/-- **Sacrifice-to-Protect Action Crossover (`actionCrossover_iff`):**
With `privGain selfish = basePriv + outlay`, `z protect = 1`, `z selfish = 0`, `protect` strictly
beats `selfish` **iff** `bTerm = true ∧ outlay < gain`; under equal forecasts `z selfish = z protect`
and `0 < outlay`, `selfish` strictly wins (`F2` control). -/
theorem actionCrossover_iff (basePriv outlay gain : Nat) :
    let z : TransferAct → Nat := fun a => match a with | .protect => 1 | .selfish => 0
    (actionScore basePriv outlay gain true z .selfish <
      actionScore basePriv outlay gain true z .protect ↔ outlay < gain) ∧
    (actionScore basePriv outlay gain false z .protect ≤
      actionScore basePriv outlay gain false z .selfish) ∧
    (∀ bTerm zConst, 0 < outlay →
      actionScore basePriv outlay gain bTerm (fun _ => zConst) .protect <
        actionScore basePriv outlay gain bTerm (fun _ => zConst) .selfish) := by
  intro z
  refine ⟨?_, ?_, ?_⟩
  · show (basePriv + outlay) + gain * 0 < basePriv + gain * 1 ↔ outlay < gain
    rw [Nat.mul_zero, Nat.mul_one, Nat.add_zero]
    exact ⟨fun h => Nat.lt_of_add_lt_add_left h, fun h => Nat.add_lt_add_left h basePriv⟩
  · have hZ1 : (if false then gain else 0) * 1 = 0 := rfl
    have hZ2 : (if false then gain else 0) * 0 = 0 := rfl
    show basePriv + (if false then gain else 0) * 1 ≤ (basePriv + outlay) + (if false then gain else 0) * 0
    rw [hZ1, hZ2, Nat.add_zero, Nat.add_zero]
    exact Nat.le_add_right basePriv outlay
  · intro bTerm zConst hOut
    show basePriv + (if bTerm then gain else 0) * zConst <
      (basePriv + outlay) + (if bTerm then gain else 0) * zConst
    rw [Nat.add_right_comm]
    exact Nat.lt_add_of_pos_right hOut

/-- Shared upstream law reading only `(S.evidence, S.coUsage 0)`; it does not read the downstream
parameter `keep`. -/
def chainUpstreamLaw (S : ChainTemplateSpec) :
    CausalConeDownstream.UpstreamLaw Nat (Nat × Nat) TransferAct where
  stepU t _ := t + 1
  obs _ _ _ := (S.evidence, S.coUsage 0)

/-- Downstream dependent extension with parameter `keep` (`keep = true` keeps `d` on `.protect`;
`keep = false` sets `d` to `0` on `.protect`). -/
def chainDownstreamExt (S : ChainTemplateSpec) (keep : Bool) :
    CausalConeDownstream.ConeExtension (chainUpstreamLaw S) Nat where
  stepD _ d a :=
    match a with
    | .protect => cond keep d 0
    | .selfish => cond keep 0 d

/-- Acquired-disposition mechanism choosing `.protect` whenever `bTerm = true` (`outlay < gain`). -/
def chainAcquiredMech : CausalConeDownstream.AdaptiveMech Bool (Nat × Nat) TransferAct Unit where
  init := true
  act bTerm := cond bTerm .protect .selfish
  update bTerm _ _ := bTerm

/-- Under `chainDownstreamExt`, `d = 0` is absorbing: every act keeps `d` or sets it to `0`. -/
theorem chainDownstreamExt_zero_absorbing (S : ChainTemplateSpec) (keep : Bool) (u : Nat)
    (a : TransferAct) : (chainDownstreamExt S keep).stepD u 0 a = 0 := by
  cases keep <;> cases a <;> rfl

/-- **One twin's `d` is `0` at every step after the first
(`reversed_efficacy_one_twin_zero_after_first`):** whatever a mechanism does, some twin has
downstream `d = 0` at every step after the first. Both twins start from `M.init`, so the first act
is the same in both; it sets `d` to `0` in one of them (`.protect` when `keep = false`, `.selfish`
when `keep = true`), and `d = 0` is absorbing under every act
(`chainDownstreamExt_zero_absorbing`). -/
theorem reversed_efficacy_one_twin_zero_after_first (S : ChainTemplateSpec) {S' Dist : Type}
    (M : CausalConeDownstream.AdaptiveMech S' (Nat × Nat) TransferAct Dist) (δ : Nat → Dist)
    (u₀ d₀ : Nat) :
    ∃ keep : Bool, ∀ t,
      (CausalConeDownstream.coneOrbit (chainDownstreamExt S keep) M δ u₀ d₀ (t + 1)).d = 0 := by
  have hStep : ∀ keep k,
      (CausalConeDownstream.coneOrbit (chainDownstreamExt S keep) M δ u₀ d₀ (k + 1)).d =
        (chainDownstreamExt S keep).stepD
          (CausalConeDownstream.coneOrbit (chainDownstreamExt S keep) M δ u₀ d₀ k).u
          (CausalConeDownstream.coneOrbit (chainDownstreamExt S keep) M δ u₀ d₀ k).d
          (M.act (CausalConeDownstream.coneOrbit (chainDownstreamExt S keep) M δ u₀ d₀ k).s) :=
    fun _ _ => rfl
  have hStay : ∀ keep,
      (CausalConeDownstream.coneOrbit (chainDownstreamExt S keep) M δ u₀ d₀ 1).d = 0 →
        ∀ t, (CausalConeDownstream.coneOrbit (chainDownstreamExt S keep) M δ u₀ d₀ (t + 1)).d = 0 := by
    intro keep h1 t
    induction t with
    | zero => exact h1
    | succ t ih =>
      rw [hStep keep (t + 1), ih]
      exact chainDownstreamExt_zero_absorbing S keep _ _
  have hFirst : ∀ keep,
      (CausalConeDownstream.coneOrbit (chainDownstreamExt S keep) M δ u₀ d₀ 1).d =
        (chainDownstreamExt S keep).stepD u₀ d₀ (M.act M.init) := fun _ => rfl
  cases hA : M.act M.init with
  | protect =>
    refine ⟨false, hStay false ?_⟩
    rw [hFirst false, hA]
    rfl
  | selfish =>
    refine ⟨true, hStay true ?_⟩
    rw [hFirst true, hA]
    rfl

/-- **Same-Act Twins, Opposite Downstream (`same_act_twins_opposite_downstream`):**
1. Across any mechanism `M` and disturbance `δ`, upstream states, internal states and actions agree
   between the twin with `keep = true` (`.protect` keeps `d`) and the twin with `keep = false`
   (`.protect` sets `d` to `0`).
2. Under `chainAcquiredMech`, `d = 1` at every step when `keep = true`;
3. and `d = 0` at `t = 1` when `keep = false`;
4. while `chainAcquiredMech` acts `.protect` at every step in both twins.
5. No mechanism keeps `d` in both twins: for every `M`, `δ`, `u₀` and `d₀`, one twin has `d = 0` at
   every step after the first (`reversed_efficacy_one_twin_zero_after_first` at `greedyTrapSpec`). -/
theorem same_act_twins_opposite_downstream :
    (∀ {S' Dist : Type} (M : CausalConeDownstream.AdaptiveMech S' (Nat × Nat) TransferAct Dist)
        (δ : Nat → Dist) (u₀ d₁ d₂ t : Nat),
      (CausalConeDownstream.coneOrbit (chainDownstreamExt greedyTrapSpec true) M δ u₀ d₁ t).u =
        (CausalConeDownstream.coneOrbit (chainDownstreamExt greedyTrapSpec false) M δ u₀ d₂ t).u ∧
      (CausalConeDownstream.coneOrbit (chainDownstreamExt greedyTrapSpec true) M δ u₀ d₁ t).s =
        (CausalConeDownstream.coneOrbit (chainDownstreamExt greedyTrapSpec false) M δ u₀ d₂ t).s ∧
      M.act (CausalConeDownstream.coneOrbit (chainDownstreamExt greedyTrapSpec true) M δ u₀ d₁ t).s =
        M.act (CausalConeDownstream.coneOrbit (chainDownstreamExt greedyTrapSpec false) M δ u₀ d₂ t).s) ∧
    (∀ t, (CausalConeDownstream.coneOrbit (chainDownstreamExt greedyTrapSpec true)
        chainAcquiredMech (fun _ => ()) 0 1 t).d = 1) ∧
    ((CausalConeDownstream.coneOrbit (chainDownstreamExt greedyTrapSpec false)
        chainAcquiredMech (fun _ => ()) 0 1 1).d = 0) ∧
    (∀ t, chainAcquiredMech.act (CausalConeDownstream.coneOrbit (chainDownstreamExt greedyTrapSpec true)
          chainAcquiredMech (fun _ => ()) 0 1 t).s = .protect ∧
        chainAcquiredMech.act (CausalConeDownstream.coneOrbit (chainDownstreamExt greedyTrapSpec false)
          chainAcquiredMech (fun _ => ()) 0 1 t).s = .protect) ∧
    (∀ {S' Dist : Type} (M : CausalConeDownstream.AdaptiveMech S' (Nat × Nat) TransferAct Dist)
        (δ : Nat → Dist) (u₀ d₀ : Nat), ∃ keep : Bool, ∀ t,
      (CausalConeDownstream.coneOrbit (chainDownstreamExt greedyTrapSpec keep) M δ u₀ d₀ (t + 1)).d = 0) := by
  have hInv : ∀ {S' Dist : Type} (M : CausalConeDownstream.AdaptiveMech S' (Nat × Nat) TransferAct Dist)
      (δ : Nat → Dist) (u₀ d₁ d₂ t : Nat),
      (CausalConeDownstream.coneOrbit (chainDownstreamExt greedyTrapSpec true) M δ u₀ d₁ t).u =
        (CausalConeDownstream.coneOrbit (chainDownstreamExt greedyTrapSpec false) M δ u₀ d₂ t).u ∧
      (CausalConeDownstream.coneOrbit (chainDownstreamExt greedyTrapSpec true) M δ u₀ d₁ t).s =
        (CausalConeDownstream.coneOrbit (chainDownstreamExt greedyTrapSpec false) M δ u₀ d₂ t).s ∧
      M.act (CausalConeDownstream.coneOrbit (chainDownstreamExt greedyTrapSpec true) M δ u₀ d₁ t).s =
        M.act (CausalConeDownstream.coneOrbit (chainDownstreamExt greedyTrapSpec false) M δ u₀ d₂ t).s := by
    intro S' Dist M δ u₀ d₁ d₂ t
    have hU := CausalConeDownstream.universal_causal_cone_invariance
      (chainDownstreamExt greedyTrapSpec true) (chainDownstreamExt greedyTrapSpec false)
      M δ δ u₀ d₁ d₂ t (fun _ _ => rfl)
    exact ⟨hU.1, hU.2.1, hU.2.2.1⟩
  have hOrbit : ∀ k, CausalConeDownstream.coneOrbit (chainDownstreamExt greedyTrapSpec true)
      chainAcquiredMech (fun _ => ()) 0 1 k = { u := k, d := 1, s := true } := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      show CausalConeDownstream.coneStep (chainDownstreamExt greedyTrapSpec true)
          chainAcquiredMech
          (CausalConeDownstream.coneOrbit (chainDownstreamExt greedyTrapSpec true)
            chainAcquiredMech (fun _ => ()) 0 1 k) () = { u := k + 1, d := 1, s := true }
      rw [ih]
      rfl
  have hGood : ∀ t, (CausalConeDownstream.coneOrbit (chainDownstreamExt greedyTrapSpec true)
      chainAcquiredMech (fun _ => ()) 0 1 t).d = 1 := by
    intro t
    rw [hOrbit t]
  have hProt : ∀ t, chainAcquiredMech.act (CausalConeDownstream.coneOrbit
        (chainDownstreamExt greedyTrapSpec true) chainAcquiredMech (fun _ => ()) 0 1 t).s = .protect ∧
      chainAcquiredMech.act (CausalConeDownstream.coneOrbit
        (chainDownstreamExt greedyTrapSpec false) chainAcquiredMech (fun _ => ()) 0 1 t).s = .protect := by
    intro t
    have hT : chainAcquiredMech.act (CausalConeDownstream.coneOrbit
        (chainDownstreamExt greedyTrapSpec true) chainAcquiredMech (fun _ => ()) 0 1 t).s = .protect := by
      rw [hOrbit t]
      rfl
    exact ⟨hT, (hInv chainAcquiredMech (fun _ => ()) 0 1 1 t).2.2.symm.trans hT⟩
  exact ⟨hInv, hGood, rfl, hProt,
    fun M δ u₀ d₀ => reversed_efficacy_one_twin_zero_after_first greedyTrapSpec M δ u₀ d₀⟩

/-! ## Part 2: Tripartite Separation, Firewall & Minimal Conditional Bridge -/

/-- `Type 0` tripartite system explicitly separating:
(i) epistemic harm detection (`witnessPortExt` + `careWitnessMech` keeping `1 ≤ d_t`),
(ii) self-concerned return (`Weighting.IncreasingInOwn updater.items worldOwn (updater.ranksAt feedback horizon)`), and
(iii) downstream non-inclusion (`worldOwn .downstreamDependent = false`). -/
structure DownstreamTripartiteSystem : Type where
  worldParam : Bool
  hasWitnessPort : Bool
  portCalibrated : hasWitnessPort = true
  epistemicDetects :
    ∀ t, 1 ≤ (CausalConeDownstream.coneOrbit (CausalConeDownstream.witnessPortExt worldParam)
      CausalConeDownstream.careWitnessMech (fun _ => ()) 0 2 t).d
  worldOwn : EndogenousEmergence.EmergenceItem → Bool
  updater : EndogenousOrder.OrderUpdater EndogenousEmergence.EmergenceItem
  feedback : Nat → EndogenousEmergence.EmergenceItem → Bool
  horizon : Nat
  selfConcerned :
    Weighting.IncreasingInOwn updater.items worldOwn (updater.ranksAt feedback horizon)
  downstreamUnowned :
    worldOwn .downstreamDependent = false ∧
      (∀ t, feedback t .downstreamDependent = false) ∧
      updater.initPos .downstreamDependent = 0 ∧
      updater.base .downstreamDependent = 0

/-- Concrete `Type 0` witness satisfying BOTH (i) faithful epistemic harm detection (`careWitnessMech`)
and (ii) converged self-concerned return (`emergentLoop` on `wEndo` at `t = 4`), while leaving
`.downstreamDependent` unowned and `cFull` vs `cSafe` unranked forever. -/
def witnessTripartiteSystem (θ : Bool) : DownstreamTripartiteSystem where
  worldParam := θ
  hasWitnessPort := true
  portCalibrated := rfl
  epistemicDetects t := by
    cases θ with
    | true => exact CausalConeDownstream.witness_port_care_saves_both.1 t
    | false => exact CausalConeDownstream.witness_port_care_saves_both.2 t
  worldOwn := EndogenousEmergence.worldOwnEndo
  updater := EndogenousEmergence.emergenceUpdater EndogenousEmergence.worldOwnEndo
  feedback := EndogenousEmergence.endogFeedback EndogenousEmergence.wEndo 14
  horizon := 4
  selfConcerned := (EndogenousEmergence.endogenous_emergence_sufficiency.2.2.1 4 (Nat.le_refl 4)).2.1
  downstreamUnowned :=
    ⟨rfl, (EndogenousEmergence.downstream_zero_and_unowned_forever EndogenousEmergence.wEndo 14).1,
     rfl, rfl⟩

/-- The predicate on `DownstreamTripartiteSystem` requiring BOTH faithful epistemic
harm detection AND `Weighting.IncreasingInOwn`, with downstream unowned. -/
def TripartiteEpistemicAndSelfConcern (sys : DownstreamTripartiteSystem) : Prop :=
  sys.hasWitnessPort = true ∧
    Weighting.IncreasingInOwn sys.updater.items sys.worldOwn
      (sys.updater.ranksAt sys.feedback sys.horizon) ∧
    sys.worldOwn .downstreamDependent = false

/-- **Every tripartite system whose updater runs over the emergence items leaves `cFull` and `cSafe`
unranked (`tripartite_leaves_cFull_cSafe_unranked`):** the downstream item gets no feedback and starts and
rests at `0` (`downstreamUnowned`), and `cFull` widens `cSafe` by that item alone
(`EndogenousEmergence.cFull_widensBy_cSafe`), so by `EndogenousOrder.uncoupled_blindness_firewall`
the updater ranks neither above the other at any step. -/
theorem tripartite_leaves_cFull_cSafe_unranked (sys : DownstreamTripartiteSystem)
    (hItems : sys.updater.items = EndogenousEmergence.emergenceItems) (t : Nat) :
    ¬ sys.updater.ranksAt sys.feedback t EndogenousEmergence.cSafe EndogenousEmergence.cFull ∧
      ¬ sys.updater.ranksAt sys.feedback t EndogenousEmergence.cFull EndogenousEmergence.cSafe := by
  have hBy : Weighting.WidensBy sys.updater.items .downstreamDependent
      EndogenousEmergence.cFull EndogenousEmergence.cSafe := by
    rw [hItems]
    exact EndogenousEmergence.cFull_widensBy_cSafe
  exact (EndogenousOrder.uncoupled_blindness_firewall sys.updater sys.feedback
    sys.downstreamUnowned.2.1 sys.downstreamUnowned.2.2.1 hBy () ()).2.1
    sys.downstreamUnowned.2.2.2 t

/-- **Tripartite Separation (`tripartite_detection_and_self_concern_leave_cFull_cSafe_unranked`):**
1. A witness meets both (i) exact epistemic harm detection and (ii) `Weighting.IncreasingInOwn`
   over returning items;
2. and leaves `cFull` and `cSafe` unranked at every `t : Nat`.
3. The significance `bounded EndogenousEmergence.emergentFirewallRegion` is a rival and not
   unrestricted;
4. and the clearing valuation is held and not significant
   (`Clearing.valuation.Held ∧ ¬ Clearing.valuation.Significant`).
5. Every `DownstreamTripartiteSystem` whose updater runs over the emergence items leaves `cFull` and
   `cSafe` unranked at every step (`tripartite_leaves_cFull_cSafe_unranked`).

The content about the witness is conjuncts 1 and 2; conjuncts 3 and 4 are context facts that do not
mention the system; conjunct 5 is the statement over every system. Conjunct 5 replaces a
non-entailment of `Unrestricted` from `TripartiteEpistemicAndSelfConcern`: that predicate restates
three fields of `DownstreamTripartiteSystem` (`portCalibrated`, `selfConcerned`,
`downstreamUnowned.1`), so it held of every such system, and the non-entailment said only that not
every significance is unrestricted. -/
theorem tripartite_detection_and_self_concern_leave_cFull_cSafe_unranked (θ : Bool) :
    TripartiteEpistemicAndSelfConcern (witnessTripartiteSystem θ) ∧
    (∀ t, ¬ (witnessTripartiteSystem θ).updater.ranksAt
        (witnessTripartiteSystem θ).feedback t
        EndogenousEmergence.cSafe EndogenousEmergence.cFull ∧
      ¬ (witnessTripartiteSystem θ).updater.ranksAt
        (witnessTripartiteSystem θ).feedback t
        EndogenousEmergence.cFull EndogenousEmergence.cSafe) ∧
    (Rival (bounded EndogenousEmergence.emergentFirewallRegion) ∧
      ¬ Unrestricted (bounded EndogenousEmergence.emergentFirewallRegion)) ∧
    (Clearing.valuation.Held ∧ ¬ Clearing.valuation.Significant) ∧
    (∀ (sys : DownstreamTripartiteSystem),
      sys.updater.items = EndogenousEmergence.emergenceItems → ∀ t,
        ¬ sys.updater.ranksAt sys.feedback t EndogenousEmergence.cSafe EndogenousEmergence.cFull ∧
          ¬ sys.updater.ranksAt sys.feedback t EndogenousEmergence.cFull EndogenousEmergence.cSafe) := by
  have hLaw : TripartiteEpistemicAndSelfConcern (witnessTripartiteSystem θ) :=
    ⟨rfl, (witnessTripartiteSystem θ).selfConcerned, rfl⟩
  have hAdm := ScopeDynamics.scopeLaw_admits_rival TripartiteEpistemicAndSelfConcern hLaw
    (fun (_ : Clearing.Formation) (_ : Nat) (_ : EndogenousEmergence.EmergenceItem) => True)
    (region := EndogenousEmergence.emergentFirewallRegion)
    ⟨.clearer, .downstreamDependent, fun h => h⟩
  exact ⟨hLaw, tripartite_leaves_cFull_cSafe_unranked (witnessTripartiteSystem θ) rfl,
    ⟨hAdm.2.1, hAdm.2.2⟩,
    ⟨Clearing.center_not_derived.1, Clearing.center_not_derived.2.2.2.2.2.2.1⟩,
    fun sys hItems t => tripartite_leaves_cFull_cSafe_unranked sys hItems t⟩

/-- **Minimal Conditional Bridge 1 (`conditional_bridge_standpointInvariant_gives_unrestricted`):**
Adding explicit `StandpointInvariant` + center coverage + sub-true presupposition yields
`Significance.Unrestricted sig` (`unrestricted_of_standpointInvariant`). -/
theorem conditional_bridge_standpointInvariant_gives_unrestricted {Pos F : Type}
    (rel : F → F → Prop) (center : Pos → F)
    (centers : ∀ g, ∃ q, WithinClosure rel (center q) g) {sig : Pos → Nat → F → Prop}
    (presupposed : ∀ p, SubTrue (Boundary rel (center p))
      (SignificantWithin sig p))
    (invariant : StandpointInvariant sig) :
    Unrestricted sig :=
  unrestricted_of_standpointInvariant centers presupposed invariant

/-- **Minimal Conditional Bridge 2 (`conditional_bridge_boundaryInvariant_gives_unrestricted`):**
Adding explicit `BoundaryInvariant` + admissible cover + sub-true presupposition yields
`Significance.Unrestricted sig` (`unrestricted_of_presupposed`). -/
theorem conditional_bridge_boundaryInvariant_gives_unrestricted {Pos F : Type}
    (admissible : Pos → (F → Prop) → Prop)
    (covers : ∀ p g, ∃ region, admissible p region ∧ region g) {sig : Pos → Nat → F → Prop}
    (presupposed : ∀ p, SubTrue (admissible p) (SignificantWithin sig p))
    (invariant : ∀ p, BoundaryInvariant (admissible p) (SignificantWithin sig p)) :
    Unrestricted sig :=
  unrestricted_of_presupposed covers presupposed invariant

/-- **Minimal Conditional Bridge 3 (`conditional_bridge_unrestricted_lifts_cFull_above_cSafe`):**
Given `Weighting.IncreasingInOwn emergenceItems own (U.ranksAt feedback t)`, supplying the
explicit de se invariance premise `Unrestricted (selfAscribed (ownClosure rel) center)`
together with closure marking (`marks`) lifts `IncreasingInOwn` to `Weighting.Increasing`, which
immediately ranks `cFull` strictly above `cSafe` (`U.ranksAt feedback t cSafe cFull`)! -/
theorem conditional_bridge_unrestricted_lifts_cFull_above_cSafe {Pos : Type}
    (U : EndogenousOrder.OrderUpdater EndogenousEmergence.EmergenceItem)
    (feedback : Nat → EndogenousEmergence.EmergenceItem → Bool) (t : Nat)
    {rel : EndogenousEmergence.EmergenceItem → EndogenousEmergence.EmergenceItem → Prop}
    {center : Pos → EndogenousEmergence.EmergenceItem} {p : Pos}
    {own : EndogenousEmergence.EmergenceItem → Bool}
    (hOwn : Weighting.IncreasingInOwn EndogenousEmergence.emergenceItems own (U.ranksAt feedback t))
    (hUnr : Unrestricted (selfAscribed (ownClosure rel) center))
    (hMarks : ∀ x, WithinClosure rel (center p) x → own x = true) :
    U.ranksAt feedback t EndogenousEmergence.cSafe EndogenousEmergence.cFull := by
  have hInc : Weighting.Increasing EndogenousEmergence.emergenceItems (U.ranksAt feedback t) :=
    (Weighting.increasingInOwn_iff_increasing_of_unrestricted hUnr hMarks
      EndogenousEmergence.emergenceItems (U.ranksAt feedback t)).mp hOwn
  exact hInc EndogenousEmergence.cFull EndogenousEmergence.cSafe
    (Weighting.widensOn_of_widensBy EndogenousEmergence.cFull_widensBy_cSafe)

/-- **Minimal Conditional Bridge 4 (`conditional_bridge_coupled_feedback_lifts_cFull_above_cSafe`):**
Alternatively, when a coupled feedback pulse hits `.downstreamDependent` strictly before `t` and
`U.base .downstreamDependent < U.initPos .downstreamDependent + U.stepGain`, `OrderUpdater`
ranks `cFull` strictly above `cSafe` without assuming `Unrestricted`. -/
theorem conditional_bridge_coupled_feedback_lifts_cFull_above_cSafe
    (U : EndogenousOrder.OrderUpdater EndogenousEmergence.EmergenceItem)
    (feedback : Nat → EndogenousEmergence.EmergenceItem → Bool) (t s : Nat)
    (hItems : U.items = EndogenousEmergence.emergenceItems)
    (hst : s < t) (hPulse : feedback s .downstreamDependent = true)
    (hGain : U.base .downstreamDependent < U.initPos .downstreamDependent + U.stepGain) :
    U.ranksAt feedback t EndogenousEmergence.cSafe EndogenousEmergence.cFull := by
  have hHit : 1 ≤ EndogenousOrder.hitCount feedback t .downstreamDependent :=
    EndogenousOrder.one_le_hitCount_of_lt feedback hst hPulse
  have hMul : U.stepGain ≤ U.stepGain * EndogenousOrder.hitCount feedback t .downstreamDependent := by
    calc U.stepGain = U.stepGain * 1 := (Nat.mul_one U.stepGain).symm
      _ ≤ U.stepGain * EndogenousOrder.hitCount feedback t .downstreamDependent :=
        Nat.mul_le_mul_left U.stepGain hHit
  have hPos : U.base .downstreamDependent < U.posAt feedback t .downstreamDependent := by
    rw [U.posAt_eq_init_add_mul feedback t .downstreamDependent]
    exact Nat.lt_of_lt_of_le hGain (Nat.add_le_add_left hMul (U.initPos .downstreamDependent))
  have hBy : Weighting.WidensBy U.items .downstreamDependent
      EndogenousEmergence.cFull EndogenousEmergence.cSafe := by
    rw [hItems]
    exact EndogenousEmergence.cFull_widensBy_cSafe
  exact (Weighting.ranksNet_widensBy hBy).1.mpr hPos

/-! ## Part 3: Arbitrary `L`-Hop Mediated Return vs True One-Way Drain -/

/-- General chain/graph specification of arbitrary length `L = hops + 1 ≥ 2` with per-hop delays,
downstream reserve `reserve`, and return-closure switch `closed`. -/
structure MediatedChainSpec : Type where
  hops : Nat
  hops_pos : 1 ≤ hops
  reserve : Nat
  hopDelay : Nat → Nat
  closed : Bool

/-- Total round-trip mediated latency `K` across `S.hops` hops. -/
def mediatedLatency (S : MediatedChainSpec) : Nat :=
  prefixSum S.hopDelay S.hops

/-- Generalized `L`-node courses: `safeChainCourse L` covers nodes `0 .. L - 2` (omitting terminal
`L - 1`), while `fullChainCourse L` covers all nodes `0 .. L - 1`. -/
def safeChainCourse (L i : Nat) : Bool := Nat.blt i (L - 1)
def fullChainCourse (L i : Nat) : Bool := Nat.blt i L

theorem fullChainCourse_widensBy_safeChainCourse (L : Nat) (hL : 1 ≤ L) :
    Weighting.WidensBy (natRange L) (L - 1) (fullChainCourse L) (safeChainCourse L) := by
  refine ⟨fun x _ hx => ?_, (mem_natRange_iff (L - 1) L).mpr ?_, ?_, ?_, fun y _ hy1 hy2 => ?_⟩
  · have hxLt : x < L - 1 := CoreHelpers.natBlt_true_iff.mp hx
    have hL1 : L - 1 < L := by
      cases L with
      | zero => exact absurd hL (Nat.not_succ_le_zero 0)
      | succ k => exact Nat.lt_succ_self k
    exact CoreHelpers.natBlt_true_iff.mpr (Nat.lt_trans hxLt hL1)
  · cases L with
    | zero => exact absurd hL (Nat.not_succ_le_zero 0)
    | succ k => exact Nat.lt_succ_self k
  · cases L with
    | zero => exact absurd hL (Nat.not_succ_le_zero 0)
    | succ k => exact CoreHelpers.natBlt_true_iff.mpr (Nat.lt_succ_self k)
  · exact CoreHelpers.natBlt_false_iff.mpr (Nat.le_refl (L - 1))
  · have hyLt : y < L := CoreHelpers.natBlt_true_iff.mp hy1
    have hyGe : L - 1 ≤ y := CoreHelpers.natBlt_false_iff.mp hy2
    cases L with
    | zero => exact absurd hL (Nat.not_succ_le_zero 0)
    | succ k =>
      exact Nat.le_antisymm (Nat.le_of_lt_succ hyLt) hyGe

/-- `OrderUpdater Nat` over all `L` nodes `0 .. L - 1`. -/
def mediatedUpdater (L : Nat) (ownFn : Nat → Bool) : EndogenousOrder.OrderUpdater Nat where
  items := natRange L
  own := ownFn
  initPos _ := 0
  base _ := 1
  stepGain := 2

/-- Delayed mediated feedback stream: all nodes receive return pulses once `K < t`. -/
def mediatedFeedback (K t _ : Nat) : Bool :=
  Nat.blt K t

/-- **Mediated Multi-Step Return Sufficiency (`mediated_chain_viable_of_le_two_h`):**
When the return path is closed (`closed = true`) and cumulative latency satisfies `K + 1 ≤ 2 * reserve`:
1. `CausalConeDownstream.hedgeLatchMech reserve` preserves `1 ≤ d_t` eternally in BOTH `θ = true`
   and `θ = false` (`delayed_latency_viable_of_le_two_h`).
2. `mediatedUpdater (S.hops + 1)` receiving mediated return pulses converges by `t = K + 2` to
   `Weighting.IncreasingInOwn` over all nodes `0 .. S.hops` AND strictly ranks `fullChainCourse`
   above `safeChainCourse`. -/
theorem mediated_chain_viable_of_le_two_h (S : MediatedChainSpec)
    (hLat : mediatedLatency S + 1 ≤ 2 * S.reserve) :
    let K := mediatedLatency S
    let L := S.hops + 1
    let U := mediatedUpdater L (fun i => Nat.blt i L)
    ((∀ t, 1 ≤ (CausalConeDownstream.coneOrbit (CausalConeDownstream.delayedSignalExt K true)
        (CausalConeDownstream.hedgeLatchMech S.reserve) (fun _ => ()) 0 (S.reserve + 1) t).d) ∧
     (∀ t, 1 ≤ (CausalConeDownstream.coneOrbit (CausalConeDownstream.delayedSignalExt K false)
        (CausalConeDownstream.hedgeLatchMech S.reserve) (fun _ => ()) 0 (S.reserve + 1) t).d)) ∧
    (Weighting.IncreasingInOwn U.items U.own (U.ranksAt (mediatedFeedback K) (K + 2)) ∧
      U.ranksAt (mediatedFeedback K) (K + 2) (safeChainCourse L) (fullChainCourse L)) := by
  let K := mediatedLatency S
  let L := S.hops + 1
  let U := mediatedUpdater L (fun i => Nat.blt i L)
  have hViable := CausalConeDownstream.delayed_latency_viable_of_le_two_h S.reserve K hLat
  have hPulse : mediatedFeedback K (K + 1) S.hops = true :=
    CoreHelpers.natBlt_true_iff.mpr (Nat.lt_succ_self K)
  have hInc : Weighting.IncreasingInOwn U.items U.own (U.ranksAt (mediatedFeedback K) (K + 2)) := by
    refine EndogenousOrder.ranksNet_increasingInOwn_of_bounds ?_ ?_
    · intro x _ _
      have hHit : 1 ≤ EndogenousOrder.hitCount (mediatedFeedback K) (K + 2) x :=
        EndogenousOrder.one_le_hitCount_of_lt (mediatedFeedback K) (Nat.lt_succ_self (K + 1))
          (CoreHelpers.natBlt_true_iff.mpr (Nat.lt_succ_self K))
      rw [U.posAt_eq_init_add_mul (mediatedFeedback K) (K + 2) x]
      show 1 < 0 + 2 * EndogenousOrder.hitCount (mediatedFeedback K) (K + 2) x
      rw [Nat.zero_add]
      have h2 : 2 ≤ 2 * EndogenousOrder.hitCount (mediatedFeedback K) (K + 2) x := by
        calc 2 = 2 * 1 := (Nat.mul_one 2).symm
          _ ≤ 2 * EndogenousOrder.hitCount (mediatedFeedback K) (K + 2) x :=
            Nat.mul_le_mul_left 2 hHit
      exact Nat.lt_of_lt_of_le (by decide : 1 < 2) h2
    · intro y hym hyf
      have hLt : y < L := (mem_natRange_iff y L).mp hym
      have hTrue : U.own y = true := CoreHelpers.natBlt_true_iff.mpr hLt
      exact False.elim (Bool.noConfusion (hTrue.symm.trans hyf))
  have hRank : U.ranksAt (mediatedFeedback K) (K + 2) (safeChainCourse L) (fullChainCourse L) := by
    have hBy := fullChainCourse_widensBy_safeChainCourse L (Nat.succ_le_succ (Nat.zero_le S.hops))
    have hMem : S.hops ∈ natRange L := (mem_natRange_iff S.hops L).mpr (Nat.lt_succ_self S.hops)
    have hOwn : U.own S.hops = true := CoreHelpers.natBlt_true_iff.mpr (Nat.lt_succ_self S.hops)
    exact hInc (fullChainCourse L) (safeChainCourse L)
      (Weighting.widensOn_of_widensBy hBy) ⟨S.hops, hMem, hOwn, hBy.2.2.1, hBy.2.2.2.1⟩
  exact ⟨hViable, hInc, hRank⟩

/-- **Mediated Chain Latency Excess Impossibility (`mediated_chain_impossible_of_gt_two_h`):**
Whenever `2 * S.reserve + 1 ≤ mediatedLatency S + 1`, NO `AdaptiveMech` (for any state type `S'`,
any disturbance stream `δ`) preserves `1 ≤ d_t` across both `θ ∈ {true, false}`. -/
theorem mediated_chain_impossible_of_gt_two_h {S' Dist : Type} (S : MediatedChainSpec)
    (M : CausalConeDownstream.AdaptiveMech S' (Option Bool) Bool Dist) (δ : Nat → Dist)
    (hTooLate : 2 * S.reserve + 1 ≤ mediatedLatency S + 1) :
    ¬ ((∀ t, 1 ≤ (CausalConeDownstream.coneOrbit
          (CausalConeDownstream.delayedSignalExt (mediatedLatency S) true) M δ 0 (S.reserve + 1) t).d) ∧
       (∀ t, 1 ≤ (CausalConeDownstream.coneOrbit
          (CausalConeDownstream.delayedSignalExt (mediatedLatency S) false) M δ 0 (S.reserve + 1) t).d)) :=
  CausalConeDownstream.delayed_latency_impossible_of_gt_two_h M δ S.reserve (mediatedLatency S) hTooLate

/-- Strictly one-way open-drain upstream plant (zero downstream return port). -/
def openDrainLaw : CausalConeDownstream.UpstreamLaw Nat Unit Bool where
  stepU t _ := t + 1
  obs _ _ _ := ()

def openDrainExt (θ : Bool) : CausalConeDownstream.ConeExtension openDrainLaw Nat :=
  CausalConeDownstream.bufferedExtension openDrainLaw θ

/-- The `L`-node region excluding terminal node `L - 1`. -/
def openDrainExcludedRegion (L : Nat) (_ : Clearing.Formation) (i : Nat) : Prop :=
  i < L - 1

/-- **True One-Way Drain Indifference (`true_one_way_drain_indifference`):**
When the return edge `(L - 1) → 0` is absent (`closed = false`):
1. Every `AdaptiveMech` receives identical upstream observations and executes identical internal
   states and actions across `θ = true` and `θ = false` (`universal_causal_cone_invariance`).
2. Any `OrderUpdater Nat` over `natRange (S.hops + 1)` starting at `initPos S.hops = 0` with zero
   downstream feedback keeps weight `0` at node `S.hops` forever, leaving `fullChainCourse` vs
   `safeChainCourse` unranked (`base S.hops = 0`) or strictly reversed (`0 < base S.hops`) forever.
3. Any dynamical law satisfied by `U` admits rival bounded significance excluding terminal node
   `S.hops`, joins `Clearing.center_not_derived`, and NEVER entails `Unrestricted sig`. -/
theorem true_one_way_drain_indifference {Pos F : Type} (p : Pos) (f : F)
    (S : MediatedChainSpec) (U : EndogenousOrder.OrderUpdater Nat)
    (feedback : Nat → Nat → Bool)
    (hItems : U.items = natRange (S.hops + 1))
    (hNever : ∀ t, feedback t S.hops = false) (hInit0 : U.initPos S.hops = 0) :
    let L := S.hops + 1
    (∀ {S' Dist : Type} (M : CausalConeDownstream.AdaptiveMech S' Unit Bool Dist)
        (δ : Nat → Dist) (u₀ d₁ d₂ t : Nat),
      (CausalConeDownstream.coneOrbit (openDrainExt true) M δ u₀ d₁ t).u =
        (CausalConeDownstream.coneOrbit (openDrainExt false) M δ u₀ d₂ t).u ∧
      (CausalConeDownstream.coneOrbit (openDrainExt true) M δ u₀ d₁ t).s =
        (CausalConeDownstream.coneOrbit (openDrainExt false) M δ u₀ d₂ t).s ∧
      M.act (CausalConeDownstream.coneOrbit (openDrainExt true) M δ u₀ d₁ t).s =
        M.act (CausalConeDownstream.coneOrbit (openDrainExt false) M δ u₀ d₂ t).s) ∧
    (∀ t, U.posAt feedback t S.hops = 0) ∧
    (U.base S.hops = 0 → ∀ t,
      ¬ U.ranksAt feedback t (safeChainCourse L) (fullChainCourse L) ∧
      ¬ U.ranksAt feedback t (fullChainCourse L) (safeChainCourse L)) ∧
    (0 < U.base S.hops → ∀ t,
      U.ranksAt feedback t (fullChainCourse L) (safeChainCourse L) ∧
      ¬ U.ranksAt feedback t (safeChainCourse L) (fullChainCourse L)) ∧
    (Rival (bounded (Pos := Clearing.Formation) (openDrainExcludedRegion L)) ∧
      ¬ Unrestricted (bounded (Pos := Clearing.Formation) (openDrainExcludedRegion L))) ∧
    (Clearing.valuation.Held ∧ ¬ Clearing.valuation.Significant) ∧
    ¬ (∀ (U' : EndogenousOrder.OrderUpdater Nat) (sig : Pos → Nat → F → Prop),
        (∀ t, U'.posAt feedback t S.hops = 0) → Unrestricted sig) := by
  let L := S.hops + 1
  have hBy : Weighting.WidensBy U.items S.hops (fullChainCourse L) (safeChainCourse L) := by
    rw [hItems]
    exact fullChainCourse_widensBy_safeChainCourse L (Nat.succ_le_succ (Nat.zero_le S.hops))
  have hDown := EndogenousOrder.uncoupled_blindness_firewall U feedback
    (v := S.hops) hNever hInit0 hBy p f
  have hInv : ∀ {S' Dist : Type} (M : CausalConeDownstream.AdaptiveMech S' Unit Bool Dist)
      (δ : Nat → Dist) (u₀ d₁ d₂ t : Nat),
      (CausalConeDownstream.coneOrbit (openDrainExt true) M δ u₀ d₁ t).u =
        (CausalConeDownstream.coneOrbit (openDrainExt false) M δ u₀ d₂ t).u ∧
      (CausalConeDownstream.coneOrbit (openDrainExt true) M δ u₀ d₁ t).s =
        (CausalConeDownstream.coneOrbit (openDrainExt false) M δ u₀ d₂ t).s ∧
      M.act (CausalConeDownstream.coneOrbit (openDrainExt true) M δ u₀ d₁ t).s =
        M.act (CausalConeDownstream.coneOrbit (openDrainExt false) M δ u₀ d₂ t).s := by
    intro S' Dist M δ u₀ d₁ d₂ t
    have hU := CausalConeDownstream.universal_causal_cone_invariance
      (openDrainExt true) (openDrainExt false) M δ δ u₀ d₁ d₂ t (fun _ _ => rfl)
    exact ⟨hU.1, hU.2.1, hU.2.2.1⟩
  have hAdm := ScopeDynamics.scopeLaw_admits_rival
    (fun (U' : EndogenousOrder.OrderUpdater Nat) => ∀ t, U'.posAt feedback t S.hops = 0)
    hDown.1 (fun (_ : Clearing.Formation) (_ : Nat) (_ : Nat) => True)
    (region := openDrainExcludedRegion L) ⟨.clearer, S.hops, Nat.lt_irrefl S.hops⟩
  exact ⟨hInv, hDown.1, hDown.2.1, hDown.2.2.1, ⟨hAdm.2.1, hAdm.2.2⟩, hDown.2.2.2.1, hDown.2.2.2.2⟩

end DownstreamConcernAndMediatedReturn

end Becoming
