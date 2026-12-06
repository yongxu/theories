import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
import ProbabilityCore.RelativeEntropyDPI
import InfoTheoryClosure.FanoSlepianWolf
import CharacterPolymorphism.Core

/-!
# Character Polymorphism Information Bounds (`CharacterPolymorphism.InformationBounds`)

L2 finite information-theoretic formalization joining `CharacterPolymorphism.Core` with
`ProbabilityCore.RelativeEntropyDPI` and `ProbabilityCore.klDiv` (standard Mathlib axioms
`[propext, Classical.choice, Quot.sound]` only; `0` `sorry`, `0` custom axioms, `0` warnings).

Proves:
1. **Discrete Entropy, Conditional Entropy, and Mutual Information:**
   - `shannonEntropy`, `condEntropy`, `condEntropyGivenChar`, `mutualInfo`, `activeFiber`,
     `maxFiberCard`.
2. **Slepian–Wolf Conditioning & Relative-Entropy DPI Bounds:**
   - `condEntropy_nonneg`: `0 ≤ condEntropyGivenChar MS CS q p`.
   - `condEntropy_le_marginal`: `condEntropy MS CS p ≤ shannonEntropy MS (marginalM CS p)`
     (via `ProbabilityCore.klDiv_nonneg`).
   - `condEntropy_given_char_le`: `condEntropyGivenChar MS CS q p ≤ condEntropy MS CS p`.
   - `mutualInfo_char_le_sense`: `mutualInfo (MS.image q) CS (charContextPush MS q p) ≤ mutualInfo MS CS p`
     (directly invoking `ProbabilityCore.RelativeEntropyDPI.divergence_push_le`).
   - `slepian_wolf_zero_rate_iff_fiber_disjoint` and `slepian_wolf_zero_rate_iff_core_fiber_disjoint`
     (exact biconditional joining `H(M | S, C) = 0` to `Core.FiberContextDisjoint`).
   - `slepian_wolf_fiber_rate_bound`:
     `condEntropyGivenChar MS CS q p ≤ Real.log (maxFiberCard MS CS q p)` and
     `shannonEntropy MS (marginalM CS p) - condEntropy MS CS p = mutualInfo MS CS p` with
     `0 ≤ mutualInfo MS CS p`.
3. **Collision Positivity & Orthogonal Factorization Additivity:**
   - `collision_implies_pos_condEntropy` and concrete `binary_collision_pos_entropy_witness`
     (`H(M | S, C) = log 2 > 0`).
   - `orthogonal_factorization_entropy_additivity`: for independent `(op, dom)` product distributions,
     `shannonEntropy (OS ×ˢ DS) (fun od => pO od.1 * pD od.2) = shannonEntropy OS pO + shannonEntropy DS pD`
     and `condEntropyGivenChar (OS ×ˢ DS) DS Prod.fst pJoint = 0`.

Rule 2 note: Empirical entropy estimates on finite text corpora do not automatically establish
the discrete simplex stationarity or exact support assumptions stated here.
-/

namespace CharacterPolymorphism.InformationBounds

open ProbabilityCore.DonskerVaradhan
open ProbabilityCore.RelativeEntropyDPI
open ProbabilityCore

/-! ## Section 1: Marginals, Pushforwards, Entropies, and Mutual Information -/

/-- Sense marginal distribution `p_M(m) = ∑_{c ∈ CS} p(m, c)`. -/
noncomputable def marginalM {M C : Type*} (CS : Finset C) (p : M × C → ℝ) (m : M) : ℝ :=
  ∑ c ∈ CS, p (m, c)

/-- Context marginal distribution `p_C(c) = ∑_{m ∈ MS} p(m, c)`. -/
noncomputable def marginalC {M C : Type*} (MS : Finset M) (p : M × C → ℝ) (c : C) : ℝ :=
  ∑ m ∈ MS, p (m, c)

/-- Character-context pushforward `p_{S,C}(s, c) = ∑_{m ∈ MS, q m = s} p(m, c)`. -/
noncomputable def charContextPush {M S C : Type*} [DecidableEq S]
    (MS : Finset M) (q : M → S) (p : M × C → ℝ) (sc : S × C) : ℝ :=
  ∑ m ∈ MS.filter (fun m => q m = sc.1), p (m, sc.2)

/-- Discrete Shannon entropy `H(X) = - ∑_{x ∈ U_supp} p(x) log p(x)` (natural logarithm),
folded onto `InfoTheoryClosure.FanoSlepianWolf.shannonEntropy`. -/
noncomputable abbrev shannonEntropy {U : Type*} (U_supp : Finset U) (p : U → ℝ) : ℝ :=
  InfoTheoryClosure.FanoSlepianWolf.shannonEntropy U_supp p

/-- Conditional entropy `H(M | C) = ∑_{(m,c) ∈ MS ×ˢ CS} p(m, c) (log p_C(c) - log p(m, c))`. -/
noncomputable def condEntropy {M C : Type*} (MS : Finset M) (CS : Finset C)
    (p : M × C → ℝ) : ℝ :=
  ∑ mc ∈ MS ×ˢ CS, p mc * (Real.log (marginalC MS p mc.2) - Real.log (p mc))

/-- Residual conditional entropy given surface character and context:
`H(M | S, C) = ∑_{(m,c) ∈ MS ×ˢ CS} p(m, c) (log p_{S,C}(q m, c) - log p(m, c))`. -/
noncomputable def condEntropyGivenChar {M S C : Type*} [DecidableEq S]
    (MS : Finset M) (CS : Finset C) (q : M → S) (p : M × C → ℝ) : ℝ :=
  ∑ mc ∈ MS ×ˢ CS,
    p mc * (Real.log (charContextPush MS q p (q mc.1, mc.2)) - Real.log (p mc))

/-- Mutual information `I(M; C) = D_KL(p ‖ p_M ⊗ p_C)`. -/
noncomputable def mutualInfo {M C : Type*} (MS : Finset M) (CS : Finset C)
    (p : M × C → ℝ) : ℝ :=
  ProbabilityCore.klDiv (MS ×ˢ CS) p (fun mc => marginalM CS p mc.1 * marginalC MS p mc.2)

/-- Active sense fiber carrying positive joint mass at character-context pair `(s, c)`. -/
noncomputable def activeFiber {M S C : Type*} [DecidableEq S]
    (MS : Finset M) (q : M → S) (p : M × C → ℝ) (s : S) (c : C) : Finset M :=
  @Finset.filter M (fun m => q m = s ∧ 0 < p (m, c)) (Classical.decPred _) MS

/-- Maximum active fiber cardinality `max_{(s,c)} |{m ∈ MS | q m = s ∧ p(m, c) > 0}|`. -/
noncomputable def maxFiberCard {M S C : Type*} [DecidableEq S]
    (MS : Finset M) (CS : Finset C) (q : M → S) (p : M × C → ℝ) : Nat :=
  ((MS.image q) ×ˢ CS).sup (fun sc => (activeFiber MS q p sc.1 sc.2).card)

theorem mem_activeFiber_iff {M S C : Type*} [DecidableEq S]
    {MS : Finset M} {q : M → S} {p : M × C → ℝ} {s : S} {c : C} {m : M} :
    m ∈ activeFiber MS q p s c ↔ m ∈ MS ∧ q m = s ∧ 0 < p (m, c) := by
  unfold activeFiber
  exact @Finset.mem_filter M (fun m => q m = s ∧ 0 < p (m, c)) (Classical.decPred _) MS m

/-! ## Section 2: Simplex & Pushforward Support Lemmas -/

theorem marginalM_nonneg {M C : Type*} {MS : Finset M} {CS : Finset C} {p : M × C → ℝ}
    (hp : IsSimplexDist (MS ×ˢ CS) p) {m : M} (hm : m ∈ MS) :
    0 ≤ marginalM CS p m :=
  Finset.sum_nonneg fun c hc => hp.1 (m, c) (Finset.mem_product.mpr ⟨hm, hc⟩)

theorem marginalC_nonneg {M C : Type*} {MS : Finset M} {CS : Finset C} {p : M × C → ℝ}
    (hp : IsSimplexDist (MS ×ˢ CS) p) {c : C} (hc : c ∈ CS) :
    0 ≤ marginalC MS p c :=
  Finset.sum_nonneg fun m hm => hp.1 (m, c) (Finset.mem_product.mpr ⟨hm, hc⟩)

theorem sum_marginalM {M C : Type*} {MS : Finset M} {CS : Finset C} {p : M × C → ℝ}
    (hp : IsSimplexDist (MS ×ˢ CS) p) :
    ∑ m ∈ MS, marginalM CS p m = 1 := by
  unfold marginalM
  rw [← Finset.sum_product]
  exact hp.2

theorem sum_marginalC {M C : Type*} {MS : Finset M} {CS : Finset C} {p : M × C → ℝ}
    (hp : IsSimplexDist (MS ×ˢ CS) p) :
    ∑ c ∈ CS, marginalC MS p c = 1 := by
  unfold marginalC
  rw [Finset.sum_comm, ← Finset.sum_product]
  exact hp.2

theorem le_marginalM {M C : Type*} {MS : Finset M} {CS : Finset C} {p : M × C → ℝ}
    (hp : IsSimplexDist (MS ×ˢ CS) p) {m : M} {c : C} (hm : m ∈ MS) (hc : c ∈ CS) :
    p (m, c) ≤ marginalM CS p m :=
  Finset.single_le_sum (f := fun c' => p (m, c'))
    (fun c' hc' => hp.1 (m, c') (Finset.mem_product.mpr ⟨hm, hc'⟩)) hc

theorem le_marginalC {M C : Type*} {MS : Finset M} {CS : Finset C} {p : M × C → ℝ}
    (hp : IsSimplexDist (MS ×ˢ CS) p) {m : M} {c : C} (hm : m ∈ MS) (hc : c ∈ CS) :
    p (m, c) ≤ marginalC MS p c :=
  Finset.single_le_sum (f := fun m' => p (m', c))
    (fun m' hm' => hp.1 (m', c) (Finset.mem_product.mpr ⟨hm', hc⟩)) hm

theorem charContextPush_nonneg {M S C : Type*} [DecidableEq S]
    {MS : Finset M} {CS : Finset C} {q : M → S} {p : M × C → ℝ}
    (hp : IsSimplexDist (MS ×ˢ CS) p) {s : S} {c : C} (hc : c ∈ CS) :
    0 ≤ charContextPush MS q p (s, c) :=
  Finset.sum_nonneg fun m hm =>
    hp.1 (m, c) (Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hm).1, hc⟩)

theorem le_charContextPush {M S C : Type*} [DecidableEq S]
    {MS : Finset M} {CS : Finset C} {q : M → S} {p : M × C → ℝ}
    (hp : IsSimplexDist (MS ×ˢ CS) p) {m : M} {c : C} (hm : m ∈ MS) (hc : c ∈ CS) :
    p (m, c) ≤ charContextPush MS q p (q m, c) :=
  Finset.single_le_sum (f := fun m' => p (m', c))
    (fun m' hm' => hp.1 (m', c) (Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hm').1, hc⟩))
    (Finset.mem_filter.mpr ⟨hm, rfl⟩)

theorem charContextPush_le_marginalC {M S C : Type*} [DecidableEq S]
    {MS : Finset M} {CS : Finset C} {q : M → S} {p : M × C → ℝ}
    (hp : IsSimplexDist (MS ×ˢ CS) p) {s : S} {c : C} (hc : c ∈ CS) :
    charContextPush MS q p (s, c) ≤ marginalC MS p c :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset _ MS)
    (fun m hm _ => hp.1 (m, c) (Finset.mem_product.mpr ⟨hm, hc⟩))

theorem sum_charContextPush_over_image {M S C : Type*} [DecidableEq S]
    (MS : Finset M) (q : M → S) (p : M × C → ℝ) (c : C) :
    ∑ s ∈ MS.image q, charContextPush MS q p (s, c) = marginalC MS p c := by
  unfold charContextPush marginalC
  exact Finset.sum_fiberwise_of_maps_to (fun m hm => Finset.mem_image_of_mem q hm) (fun m => p (m, c))

theorem charContextPush_isSimplexDist {M S C : Type*} [DecidableEq S]
    {MS : Finset M} {CS : Finset C} {q : M → S} {p : M × C → ℝ}
    (hp : IsSimplexDist (MS ×ˢ CS) p) :
    IsSimplexDist ((MS.image q) ×ˢ CS) (charContextPush MS q p) := by
  refine ⟨fun sc hsc => ?_, ?_⟩
  · exact charContextPush_nonneg hp (Finset.mem_product.mp hsc).2
  · rw [Finset.sum_product, Finset.sum_comm]
    have hEach : ∀ c ∈ CS, ∑ s ∈ MS.image q, charContextPush MS q p (s, c) = marginalC MS p c :=
      fun c _ => sum_charContextPush_over_image MS q p c
    rw [Finset.sum_congr rfl hEach]
    exact sum_marginalC hp

theorem push_encodePair_eq_charContextPush {M S C : Type*} [DecidableEq S] [DecidableEq C]
    (MS : Finset M) (CS : Finset C) (q : M → S) (a : M × C → ℝ)
    (s : S) {c : C} (hc : c ∈ CS) :
    push (MS ×ˢ CS) (fun mc => (q mc.1, mc.2)) a (s, c) = charContextPush MS q a (s, c) := by
  unfold push charContextPush
  have hFilt : (MS ×ˢ CS).filter (fun mc => (q mc.1, mc.2) = (s, c)) =
      (MS.filter (fun m => q m = s)) ×ˢ ({c} : Finset C) := by
    ext ⟨m, c'⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hm, _⟩, hqm, hcc⟩
      exact ⟨⟨hm, hqm⟩, hcc⟩
    · rintro ⟨⟨hm, hqm⟩, hcc⟩
      exact ⟨⟨hm, hcc ▸ hc⟩, hqm, hcc⟩
  rw [hFilt, Finset.sum_product]
  simp only [Finset.sum_singleton]

/-! ## Section 3: Nonnegativity, Conditioning Bounds, and Relative-Entropy DPI -/

/-- Conditional entropy `H(M | C)` is nonnegative on every simplex distribution. -/
theorem condEntropy_raw_nonneg {M C : Type*}
    (MS : Finset M) (CS : Finset C) (p : M × C → ℝ)
    (hp : IsSimplexDist (MS ×ˢ CS) p) :
    0 ≤ condEntropy MS CS p := by
  unfold condEntropy
  refine Finset.sum_nonneg fun mc hmc => ?_
  obtain ⟨hm, hc⟩ := Finset.mem_product.mp hmc
  rcases (hp.1 mc hmc).eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul]
  · have hLe : p mc ≤ marginalC MS p mc.2 := le_marginalC hp hm hc
    have hLog : Real.log (p mc) ≤ Real.log (marginalC MS p mc.2) := Real.log_le_log hpos hLe
    exact mul_nonneg hpos.le (sub_nonneg.mpr hLog)

/-- **Residual Conditional Entropy Nonnegativity (`condEntropy_nonneg`):**
`0 ≤ H(M | S, C)` for every character encoding `q : M → S` and joint simplex distribution `p`. -/
theorem condEntropy_nonneg {M S C : Type*} [DecidableEq S]
    (MS : Finset M) (CS : Finset C) (q : M → S) (p : M × C → ℝ)
    (hp : IsSimplexDist (MS ×ˢ CS) p) :
    0 ≤ condEntropyGivenChar MS CS q p := by
  unfold condEntropyGivenChar
  refine Finset.sum_nonneg fun mc hmc => ?_
  obtain ⟨hm, hc⟩ := Finset.mem_product.mp hmc
  rcases (hp.1 mc hmc).eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul]
  · have hLe : p mc ≤ charContextPush MS q p (q mc.1, mc.2) := le_charContextPush hp hm hc
    have hLog : Real.log (p mc) ≤ Real.log (charContextPush MS q p (q mc.1, mc.2)) :=
      Real.log_le_log hpos hLe
    exact mul_nonneg hpos.le (sub_nonneg.mpr hLog)

/-- Exact identity `H(M) - H(M | C) = I(M; C)`. -/
theorem shannonEntropy_sub_condEntropy_eq_mutualInfo {M C : Type*}
    (MS : Finset M) (CS : Finset C) (p : M × C → ℝ)
    (hp : IsSimplexDist (MS ×ˢ CS) p) :
    shannonEntropy MS (marginalM CS p) - condEntropy MS CS p = mutualInfo MS CS p := by
  have hMarg : shannonEntropy MS (marginalM CS p) =
      - ∑ mc ∈ MS ×ˢ CS, p mc * Real.log (marginalM CS p mc.1) := by
    unfold shannonEntropy InfoTheoryClosure.FanoSlepianWolf.shannonEntropy
    congr 1
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun m _ => ?_
    unfold marginalM
    rw [Finset.sum_mul]
  rw [hMarg]
  unfold condEntropy mutualInfo ProbabilityCore.klDiv
  rw [sub_eq_add_neg, ← neg_add, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun mc hmc => ?_
  obtain ⟨hm, hc⟩ := Finset.mem_product.mp hmc
  rcases (hp.1 mc hmc).eq_or_lt with h0 | hpos
  · rw [← h0]
    ring
  · have hMpos : 0 < marginalM CS p mc.1 := lt_of_lt_of_le hpos (le_marginalM hp hm hc)
    have hCpos : 0 < marginalC MS p mc.2 := lt_of_lt_of_le hpos (le_marginalC hp hm hc)
    rw [Real.log_mul hMpos.ne' hCpos.ne']
    ring

/-- Mutual information `I(M; C)` is nonnegative via `ProbabilityCore.klDiv_nonneg`. -/
theorem mutualInfo_nonneg {M C : Type*}
    (MS : Finset M) (CS : Finset C) (p : M × C → ℝ)
    (hp : IsSimplexDist (MS ×ˢ CS) p) :
    0 ≤ mutualInfo MS CS p := by
  unfold mutualInfo
  have hProdNonneg : ∀ mc ∈ MS ×ˢ CS, 0 ≤ marginalM CS p mc.1 * marginalC MS p mc.2 := by
    intro mc hmc
    obtain ⟨hm, hc⟩ := Finset.mem_product.mp hmc
    exact mul_nonneg (marginalM_nonneg hp hm) (marginalC_nonneg hp hc)
  have hProdSum : ∑ mc ∈ MS ×ˢ CS, marginalM CS p mc.1 * marginalC MS p mc.2 = 1 := by
    rw [Finset.sum_product]
    have hInner : ∀ m ∈ MS, ∑ c ∈ CS, marginalM CS p m * marginalC MS p c = marginalM CS p m := by
      intro m _
      rw [← Finset.mul_sum, sum_marginalC hp, mul_one]
    rw [Finset.sum_congr rfl hInner]
    exact sum_marginalM hp
  have hSupp : ∀ mc ∈ MS ×ˢ CS, marginalM CS p mc.1 * marginalC MS p mc.2 = 0 → p mc = 0 := by
    intro mc hmc hZero
    obtain ⟨hm, hc⟩ := Finset.mem_product.mp hmc
    rcases mul_eq_zero.mp hZero with hM0 | hC0
    · exact le_antisymm (hM0 ▸ le_marginalM hp hm hc) (hp.1 mc hmc)
    · exact le_antisymm (hC0 ▸ le_marginalC hp hm hc) (hp.1 mc hmc)
  exact ProbabilityCore.klDiv_nonneg (MS ×ˢ CS) p
    (fun mc => marginalM CS p mc.1 * marginalC MS p mc.2)
    hp.1 hp.2 hProdNonneg hProdSum hSupp

/-- **Conditioning Reduces Entropy (`condEntropy_le_marginal`):**
`H(M | C) ≤ H(M)` via `ProbabilityCore.klDiv_nonneg`. -/
theorem condEntropy_le_marginal {M C : Type*}
    (MS : Finset M) (CS : Finset C) (p : M × C → ℝ)
    (hp : IsSimplexDist (MS ×ˢ CS) p) :
    condEntropy MS CS p ≤ shannonEntropy MS (marginalM CS p) := by
  have hEq := shannonEntropy_sub_condEntropy_eq_mutualInfo MS CS p hp
  have hNonneg := mutualInfo_nonneg MS CS p hp
  linarith

/-- **Character Conditioning Further Reduces Entropy (`condEntropy_given_char_le`):**
`H(M | S, C) ≤ H(M | C)` for every character encoding `q : M → S`. -/
theorem condEntropy_given_char_le {M S C : Type*} [DecidableEq S]
    (MS : Finset M) (CS : Finset C) (q : M → S) (p : M × C → ℝ)
    (hp : IsSimplexDist (MS ×ˢ CS) p) :
    condEntropyGivenChar MS CS q p ≤ condEntropy MS CS p := by
  have hDiff : condEntropy MS CS p - condEntropyGivenChar MS CS q p =
      ∑ mc ∈ MS ×ˢ CS,
        p mc * (Real.log (marginalC MS p mc.2) - Real.log (charContextPush MS q p (q mc.1, mc.2))) := by
    unfold condEntropy condEntropyGivenChar
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun mc _ => ?_
    ring
  have hNonneg : 0 ≤ ∑ mc ∈ MS ×ˢ CS,
      p mc * (Real.log (marginalC MS p mc.2) - Real.log (charContextPush MS q p (q mc.1, mc.2))) := by
    refine Finset.sum_nonneg fun mc hmc => ?_
    obtain ⟨hm, hc⟩ := Finset.mem_product.mp hmc
    rcases (hp.1 mc hmc).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul]
    · have hPushPos : 0 < charContextPush MS q p (q mc.1, mc.2) :=
        lt_of_lt_of_le hpos (le_charContextPush hp hm hc)
      have hPushLe : charContextPush MS q p (q mc.1, mc.2) ≤ marginalC MS p mc.2 :=
        charContextPush_le_marginalC hp hc
      exact mul_nonneg hpos.le (sub_nonneg.mpr (Real.log_le_log hPushPos hPushLe))
  linarith

/-- **Relative-Entropy Data Processing Join (`mutualInfo_char_le_sense`):**
Coarsening sense `M` to surface character `S = q(M)` cannot increase mutual information with
context `C`: `I(S; C) ≤ I(M; C)`, directly invoking
`ProbabilityCore.RelativeEntropyDPI.divergence_push_le`. -/
theorem mutualInfo_char_le_sense {M S C : Type*} [DecidableEq S] [DecidableEq C]
    (MS : Finset M) (CS : Finset C) (q : M → S) (p : M × C → ℝ)
    (hp : IsSimplexDist (MS ×ˢ CS) p) :
    mutualInfo (MS.image q) CS (charContextPush MS q p) ≤ mutualInfo MS CS p := by
  classical
  let MS' := MS.filter (fun m => marginalM CS p m ≠ 0)
  let CS' := CS.filter (fun c => marginalC MS p c ≠ 0)
  let π : M × C → ℝ := fun mc => marginalM CS p mc.1 * marginalC MS p mc.2
  let f : M × C → S × C := fun mc => (q mc.1, mc.2)
  have hMS'sum : ∑ m ∈ MS', marginalM CS p m = 1 :=
    (Finset.sum_filter_ne_zero MS).trans (sum_marginalM hp)
  have hCS'sum : ∑ c ∈ CS', marginalC MS p c = 1 :=
    (Finset.sum_filter_ne_zero CS).trans (sum_marginalC hp)
  have hπ : IsFullSupportPrior (MS' ×ˢ CS') π := by
    refine ⟨fun mc hmc => ?_, ?_⟩
    · obtain ⟨hm, hc⟩ := Finset.mem_product.mp hmc
      obtain ⟨hmMS, hmNe⟩ := Finset.mem_filter.mp hm
      obtain ⟨hcCS, hcNe⟩ := Finset.mem_filter.mp hc
      have hmPos : 0 < marginalM CS p mc.1 :=
        lt_of_le_of_ne (marginalM_nonneg hp hmMS) (Ne.symm hmNe)
      have hcPos : 0 < marginalC MS p mc.2 :=
        lt_of_le_of_ne (marginalC_nonneg hp hcCS) (Ne.symm hcNe)
      exact mul_pos hmPos hcPos
    · rw [Finset.sum_product]
      have hInner : ∀ m ∈ MS', ∑ c ∈ CS', marginalM CS p m * marginalC MS p c = marginalM CS p m := by
        intro m _
        rw [← Finset.mul_sum, hCS'sum, mul_one]
      rw [Finset.sum_congr rfl hInner]
      exact hMS'sum
  have hpOff : ∀ mc ∈ MS ×ˢ CS, p mc ≠ 0 → mc ∈ MS' ×ˢ CS' := by
    intro mc hmc hNe
    obtain ⟨hm, hc⟩ := Finset.mem_product.mp hmc
    have hpos : 0 < p mc := lt_of_le_of_ne (hp.1 mc hmc) (Ne.symm hNe)
    have hmPos : 0 < marginalM CS p mc.1 := lt_of_lt_of_le hpos (le_marginalM hp hm hc)
    have hcPos : 0 < marginalC MS p mc.2 := lt_of_lt_of_le hpos (le_marginalC hp hm hc)
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hm, hmPos.ne'⟩,
      Finset.mem_filter.mpr ⟨hc, hcPos.ne'⟩⟩
  have hSub : MS' ×ˢ CS' ⊆ MS ×ˢ CS :=
    Finset.product_subset_product (Finset.filter_subset _ MS) (Finset.filter_subset _ CS)
  have hp' : IsSimplexDist (MS' ×ˢ CS') p := by
    refine ⟨fun mc hmc => hp.1 mc (hSub hmc), ?_⟩
    have hSumEq : ∑ mc ∈ MS' ×ˢ CS', p mc = ∑ mc ∈ MS ×ˢ CS, p mc := by
      refine Finset.sum_subset hSub fun mc hmc hNot => ?_
      by_contra hNe
      exact hNot (hpOff mc hmc hNe)
    exact hSumEq.trans hp.2
  have hfMaps : ∀ mc ∈ MS' ×ˢ CS', f mc ∈ (MS.image q) ×ˢ CS := by
    intro mc hmc
    obtain ⟨hm, hc⟩ := Finset.mem_product.mp (hSub hmc)
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem q hm, hc⟩
  have hDPI := ProbabilityCore.RelativeEntropyDPI.divergence_push_le
    (MS' ×ˢ CS') ((MS.image q) ×ˢ CS) f hfMaps π p hπ hp'
  have hRight : ProbabilityCore.klDiv (MS' ×ˢ CS') p π = mutualInfo MS CS p := by
    unfold ProbabilityCore.klDiv mutualInfo
    refine Finset.sum_subset hSub fun mc hmc hNot => ?_
    have h0 : p mc = 0 := by
      by_contra hNe
      exact hNot (hpOff mc hmc hNe)
    rw [h0, zero_mul]
  have hPushP : ∀ sc ∈ (MS.image q) ×ˢ CS,
      push (MS' ×ˢ CS') f p sc = charContextPush MS q p sc := by
    intro sc hsc
    obtain ⟨_, hcCS⟩ := Finset.mem_product.mp hsc
    by_cases hc' : sc.2 ∈ CS'
    · rw [push_encodePair_eq_charContextPush MS' CS' q p sc.1 hc']
      unfold charContextPush
      refine Finset.sum_subset (Finset.filter_subset_filter _ (Finset.filter_subset _ MS)) ?_
      intro m hm hNot
      obtain ⟨hmMS, hqm⟩ := Finset.mem_filter.mp hm
      have hmNot' : m ∉ MS' := fun hm' => hNot (Finset.mem_filter.mpr ⟨hm', hqm⟩)
      have hmZero : marginalM CS p m = 0 := by
        by_contra hNe
        exact hmNot' (Finset.mem_filter.mpr ⟨hmMS, hNe⟩)
      exact le_antisymm (hmZero ▸ le_marginalM hp hmMS hcCS)
        (hp.1 (m, sc.2) (Finset.mem_product.mpr ⟨hmMS, hcCS⟩))
    · have hcZero : marginalC MS p sc.2 = 0 := by
        by_contra hNe
        exact hc' (Finset.mem_filter.mpr ⟨hcCS, hNe⟩)
      have hL0 : push (MS' ×ˢ CS') f p sc = 0 := by
        unfold push
        refine Finset.sum_eq_zero fun mc hmc => ?_
        obtain ⟨hmcProd, hEq⟩ := Finset.mem_filter.mp hmc
        have hEqC : mc.2 = sc.2 := congrArg Prod.snd hEq
        exact absurd (hEqC ▸ (Finset.mem_product.mp hmcProd).2) hc'
      have hR0 : charContextPush MS q p sc = 0 := by
        unfold charContextPush
        refine Finset.sum_eq_zero fun m hm => ?_
        have hmMS := (Finset.mem_filter.mp hm).1
        exact le_antisymm (hcZero ▸ le_marginalC hp hmMS hcCS)
          (hp.1 (m, sc.2) (Finset.mem_product.mpr ⟨hmMS, hcCS⟩))
      rw [hL0, hR0]
  have hLeft : ProbabilityCore.klDiv ((MS.image q) ×ˢ CS)
        (push (MS' ×ˢ CS') f p) (push (MS' ×ˢ CS') f π) =
      mutualInfo (MS.image q) CS (charContextPush MS q p) := by
    unfold ProbabilityCore.klDiv mutualInfo
    refine Finset.sum_congr rfl fun sc hsc => ?_
    obtain ⟨_, hcCS⟩ := Finset.mem_product.mp hsc
    rw [hPushP sc hsc]
    by_cases hZero : charContextPush MS q p sc = 0
    · rw [hZero, zero_mul, zero_mul]
    · have hcPos : 0 < marginalC MS p sc.2 := by
        have hPpos : 0 < charContextPush MS q p sc :=
          lt_of_le_of_ne (charContextPush_nonneg hp hcCS) (Ne.symm hZero)
        exact lt_of_lt_of_le hPpos (charContextPush_le_marginalC hp hcCS)
      have hc' : sc.2 ∈ CS' := Finset.mem_filter.mpr ⟨hcCS, hcPos.ne'⟩
      have hPiEq : push (MS' ×ˢ CS') f π sc =
          marginalM CS (charContextPush MS q p) sc.1 *
            marginalC (MS.image q) (charContextPush MS q p) sc.2 := by
        rw [push_encodePair_eq_charContextPush MS' CS' q π sc.1 hc']
        have hLhs : charContextPush MS' q π (sc.1, sc.2) =
            (∑ m ∈ MS'.filter (fun m => q m = sc.1), marginalM CS p m) * marginalC MS p sc.2 := by
          unfold charContextPush
          dsimp only [π]
          rw [← Finset.sum_mul]
        rw [hLhs]
        have hMargC : marginalC (MS.image q) (charContextPush MS q p) sc.2 = marginalC MS p sc.2 :=
          sum_charContextPush_over_image MS q p sc.2
        have hMargM : ∑ m ∈ MS'.filter (fun m => q m = sc.1), marginalM CS p m =
            marginalM CS (charContextPush MS q p) sc.1 := by
          have hSubMS : ∑ m ∈ MS'.filter (fun m => q m = sc.1), marginalM CS p m =
              ∑ m ∈ MS.filter (fun m => q m = sc.1), marginalM CS p m := by
            refine Finset.sum_subset (Finset.filter_subset_filter _ (Finset.filter_subset _ MS)) ?_
            intro m hm hNot
            obtain ⟨hmMS, hqm⟩ := Finset.mem_filter.mp hm
            by_contra hNe
            exact hNot (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hmMS, hNe⟩, hqm⟩)
          rw [hSubMS]
          unfold marginalM charContextPush
          rw [Finset.sum_comm]
        rw [hMargM, hMargC]
      rw [hPiEq]
  rw [hLeft, hRight] at hDPI
  exact hDPI

/-! ## Section 4: Slepian–Wolf Zero-Rate Biconditional & Fiber-Cardinality Rate Bound -/

/-- **Law 1B Slepian–Wolf Zero-Rate Biconditional (`slepian_wolf_zero_rate_iff_fiber_disjoint`):**
`H(M | S, C) = 0` iff co-mapped senses never both carry positive mass in the same context `c`. -/
theorem slepian_wolf_zero_rate_iff_fiber_disjoint {M S C : Type*} [DecidableEq S]
    (MS : Finset M) (CS : Finset C) (q : M → S) (p : M × C → ℝ)
    (hp : IsSimplexDist (MS ×ˢ CS) p) :
    condEntropyGivenChar MS CS q p = 0 ↔
      ∀ s ∈ MS.image q, ∀ c ∈ CS, ∀ m₁ ∈ MS, ∀ m₂ ∈ MS,
        q m₁ = s → q m₂ = s → 0 < p (m₁, c) → 0 < p (m₂, c) → m₁ = m₂ := by
  classical
  have hTermNonneg : ∀ mc ∈ MS ×ˢ CS,
      0 ≤ p mc * (Real.log (charContextPush MS q p (q mc.1, mc.2)) - Real.log (p mc)) := by
    intro mc hmc
    obtain ⟨hm, hc⟩ := Finset.mem_product.mp hmc
    rcases (hp.1 mc hmc).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul]
    · exact mul_nonneg hpos.le
        (sub_nonneg.mpr (Real.log_le_log hpos (le_charContextPush hp hm hc)))
  unfold condEntropyGivenChar
  rw [Finset.sum_eq_zero_iff_of_nonneg hTermNonneg]
  constructor
  · intro hAll s _ c hc m₁ hm₁ m₂ hm₂ hq₁ hq₂ hp₁ hp₂
    have hTerm0 := hAll (m₁, c) (Finset.mem_product.mpr ⟨hm₁, hc⟩)
    have hLogSub0 : Real.log (charContextPush MS q p (q m₁, c)) - Real.log (p (m₁, c)) = 0 :=
      (mul_eq_zero.mp hTerm0).resolve_left hp₁.ne'
    have hPushPos : 0 < charContextPush MS q p (q m₁, c) :=
      lt_of_lt_of_le hp₁ (le_charContextPush hp hm₁ hc)
    have hPushEq : charContextPush MS q p (q m₁, c) = p (m₁, c) :=
      Real.log_injOn_pos hPushPos hp₁ (sub_eq_zero.mp hLogSub0)
    by_contra hNe
    have hm₁F : m₁ ∈ MS.filter (fun m => q m = q m₁) := Finset.mem_filter.mpr ⟨hm₁, rfl⟩
    have hm₂F : m₂ ∈ (MS.filter (fun m => q m = q m₁)).erase m₁ :=
      Finset.mem_erase.mpr ⟨Ne.symm hNe, Finset.mem_filter.mpr ⟨hm₂, hq₂.trans hq₁.symm⟩⟩
    have hSplit : p (m₁, c) + ∑ m ∈ (MS.filter (fun m => q m = q m₁)).erase m₁, p (m, c) =
        charContextPush MS q p (q m₁, c) :=
      Finset.add_sum_erase (MS.filter (fun m => q m = q m₁)) (fun m => p (m, c)) hm₁F
    have hEraseGe : p (m₂, c) ≤ ∑ m ∈ (MS.filter (fun m => q m = q m₁)).erase m₁, p (m, c) :=
      Finset.single_le_sum (f := fun m => p (m, c))
        (fun m hm => hp.1 (m, c) (Finset.mem_product.mpr
          ⟨(Finset.mem_filter.mp (Finset.mem_of_mem_erase hm)).1, hc⟩))
        hm₂F
    linarith
  · intro hDisj mc hmc
    obtain ⟨hm, hc⟩ := Finset.mem_product.mp hmc
    rcases (hp.1 mc hmc).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul]
    · have hPushEq : charContextPush MS q p (q mc.1, mc.2) = p mc := by
        unfold charContextPush
        have hmF : mc.1 ∈ MS.filter (fun m => q m = q mc.1) := Finset.mem_filter.mpr ⟨hm, rfl⟩
        rw [← Finset.add_sum_erase _ _ hmF]
        have hErase0 : ∑ m ∈ (MS.filter (fun m => q m = q mc.1)).erase mc.1, p (m, mc.2) = 0 := by
          refine Finset.sum_eq_zero fun m hmE => ?_
          obtain ⟨hNe, hmFilt⟩ := Finset.mem_erase.mp hmE
          obtain ⟨hmMS, hqm⟩ := Finset.mem_filter.mp hmFilt
          rcases (hp.1 (m, mc.2) (Finset.mem_product.mpr ⟨hmMS, hc⟩)).eq_or_lt with h0' | hpos'
          · exact h0'.symm
          · exact absurd
              (hDisj (q mc.1) (Finset.mem_image_of_mem q hm) mc.2 hc m hmMS mc.1 hm hqm rfl hpos' hpos)
              hNe
        rw [hErase0, add_zero]
      rw [hPushEq, sub_self, mul_zero]

/-- Direct join linking `slepian_wolf_zero_rate_iff_fiber_disjoint` to `Core.FiberContextDisjoint`. -/
theorem slepian_wolf_zero_rate_iff_core_fiber_disjoint {M S C : Type*} [DecidableEq S]
    (MS : Finset M) (CS : Finset C) (q : M → S) (p : M × C → ℝ)
    (hp : IsSimplexDist (MS ×ˢ CS) p) :
    condEntropyGivenChar MS CS q p = 0 ↔
      CharacterPolymorphism.Core.FiberContextDisjoint q
        (fun m c => m ∈ MS ∧ c ∈ CS ∧ 0 < p (m, c)) := by
  rw [slepian_wolf_zero_rate_iff_fiber_disjoint MS CS q p hp]
  constructor
  · intro hDisj m₁ m₂ c hqEq ⟨hm₁, hc, hp₁⟩ ⟨hm₂, _, hp₂⟩
    exact hDisj (q m₁) (Finset.mem_image_of_mem q hm₁) c hc m₁ hm₁ m₂ hm₂ rfl hqEq.symm hp₁ hp₂
  · intro hCore s _ c hc m₁ hm₁ m₂ hm₂ hq₁ hq₂ hp₁ hp₂
    exact hCore m₁ m₂ c (hq₁.trans hq₂.symm) ⟨hm₁, hc, hp₁⟩ ⟨hm₂, hc, hp₂⟩

/-- **Law 1B Slepian–Wolf Fiber Rate Bound & Mutual Information Identity (`slepian_wolf_fiber_rate_bound`):**
Residual conditional entropy is bounded above by the logarithm of the maximum active fiber
cardinality `H(M | S, C) ≤ log (maxFiberCard MS CS q p)`, while
`H(M) - H(M | C) = I(M; C) ≥ 0`. -/
theorem slepian_wolf_fiber_rate_bound {M S C : Type*} [DecidableEq S]
    (MS : Finset M) (CS : Finset C) (q : M → S) (p : M × C → ℝ)
    (hp : IsSimplexDist (MS ×ˢ CS) p) :
    condEntropyGivenChar MS CS q p ≤ Real.log (maxFiberCard MS CS q p : ℝ) ∧
    shannonEntropy MS (marginalM CS p) - condEntropy MS CS p = mutualInfo MS CS p ∧
    0 ≤ mutualInfo MS CS p := by
  have hEntDecomp : condEntropyGivenChar MS CS q p =
      ∑ sc ∈ (MS.image q) ×ˢ CS,
        ∑ m ∈ MS.filter (fun m => q m = sc.1),
          p (m, sc.2) * (Real.log (charContextPush MS q p sc) - Real.log (p (m, sc.2))) := by
    unfold condEntropyGivenChar
    rw [Finset.sum_product, Finset.sum_product, Finset.sum_comm]
    rw [Finset.sum_comm (s := MS.image q)]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.sum_fiberwise_of_maps_to (g := q) (fun m hm => Finset.mem_image_of_mem q hm)]
    refine Finset.sum_congr rfl fun s _ => ?_
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [(Finset.mem_filter.mp hm).2]
  have hEachFiber : ∀ sc ∈ (MS.image q) ×ˢ CS,
      ∑ m ∈ MS.filter (fun m => q m = sc.1),
        p (m, sc.2) * (Real.log (charContextPush MS q p sc) - Real.log (p (m, sc.2))) ≤
      charContextPush MS q p sc * Real.log (maxFiberCard MS CS q p : ℝ) := by
    intro sc hsc
    obtain ⟨_, hc⟩ := Finset.mem_product.mp hsc
    set Psc := charContextPush MS q p sc with hPsc
    have hPnonneg : 0 ≤ Psc := charContextPush_nonneg hp hc
    rcases hPnonneg.eq_or_lt with hP0 | hPpos
    · have hAll0 : ∀ m ∈ MS.filter (fun m => q m = sc.1), p (m, sc.2) = 0 := by
        intro m hm
        have hmMS := (Finset.mem_filter.mp hm).1
        have hqm := (Finset.mem_filter.mp hm).2
        have hLe : p (m, sc.2) ≤ Psc := by
          have hSc : (q m, sc.2) = sc := Prod.ext hqm rfl
          rw [hPsc, ← hSc]
          exact le_charContextPush hp hmMS hc
        exact le_antisymm (hP0 ▸ hLe) (hp.1 (m, sc.2) (Finset.mem_product.mpr ⟨hmMS, hc⟩))
      have hL0 : ∑ m ∈ MS.filter (fun m => q m = sc.1),
          p (m, sc.2) * (Real.log Psc - Real.log (p (m, sc.2))) = 0 :=
        Finset.sum_eq_zero fun m hm => by rw [hAll0 m hm, zero_mul]
      rw [hL0, ← hP0, zero_mul]
    · let F := activeFiber MS q p sc.1 sc.2
      have hFsub : F ⊆ MS.filter (fun m => q m = sc.1) := by
        intro m hm
        obtain ⟨hmMS, hqm, _⟩ := mem_activeFiber_iff.mp hm
        exact Finset.mem_filter.mpr ⟨hmMS, hqm⟩
      have hSumF : ∑ m ∈ F, p (m, sc.2) = Psc := by
        rw [hPsc]
        unfold charContextPush
        refine Finset.sum_subset hFsub fun m hm hNot => ?_
        obtain ⟨hmMS, hqm⟩ := Finset.mem_filter.mp hm
        rcases (hp.1 (m, sc.2) (Finset.mem_product.mpr ⟨hmMS, hc⟩)).eq_or_lt with h0 | hpos
        · exact h0.symm
        · exact absurd (mem_activeFiber_iff.mpr ⟨hmMS, hqm, hpos⟩) hNot
      have hFne : F.Nonempty := Finset.nonempty_of_sum_ne_zero (hSumF.symm ▸ hPpos.ne')
      have hFcardPos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr hFne.card_pos
      have hCardLe : F.card ≤ maxFiberCard MS CS q p :=
        Finset.le_sup (f := fun sc' => (activeFiber MS q p sc'.1 sc'.2).card) hsc
      have hCardLeR : (F.card : ℝ) ≤ (maxFiberCard MS CS q p : ℝ) := Nat.cast_le.mpr hCardLe
      let r : M → ℝ := fun m => p (m, sc.2) / Psc
      let u : M → ℝ := fun _ => 1 / (F.card : ℝ)
      have hrNonneg : ∀ m ∈ F, 0 ≤ r m := fun m hm =>
        div_nonneg (mem_activeFiber_iff.mp hm).2.2.le hPpos.le
      have hrSum : ∑ m ∈ F, r m = 1 := by
        dsimp only [r]
        rw [← Finset.sum_div, hSumF, div_self hPpos.ne']
      have huPos : ∀ m ∈ F, 0 < u m := fun _ _ => div_pos one_pos hFcardPos
      have huSum : ∑ m ∈ F, u m = 1 := by
        dsimp only [u]
        rw [Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel hFcardPos.ne']
      have hKL := ProbabilityCore.klDiv_nonneg F r u hrNonneg hrSum
        (fun m hm => (huPos m hm).le) huSum (fun m hm h0 => absurd h0 (huPos m hm).ne')
      have hExpand : ProbabilityCore.klDiv F r u =
          (-(∑ m ∈ F, p (m, sc.2) * (Real.log Psc - Real.log (p (m, sc.2)))) +
            Psc * Real.log (F.card : ℝ)) / Psc := by
        unfold ProbabilityCore.klDiv
        have hTerm : ∀ m ∈ F,
            r m * (Real.log (r m) - Real.log (u m)) =
              (-(p (m, sc.2) * (Real.log Psc - Real.log (p (m, sc.2)))) +
                p (m, sc.2) * Real.log (F.card : ℝ)) / Psc := by
          intro m hm
          have hmPos : 0 < p (m, sc.2) := (mem_activeFiber_iff.mp hm).2.2
          dsimp only [r, u]
          rw [Real.log_div hmPos.ne' hPpos.ne', Real.log_div one_ne_zero hFcardPos.ne', Real.log_one]
          ring
        rw [Finset.sum_congr rfl hTerm, ← Finset.sum_div, Finset.sum_add_distrib,
          Finset.sum_neg_distrib, ← Finset.sum_mul, hSumF]
      rw [hExpand, div_nonneg_iff] at hKL
      have hFiberBound : ∑ m ∈ F, p (m, sc.2) * (Real.log Psc - Real.log (p (m, sc.2))) ≤
          Psc * Real.log (F.card : ℝ) := by
        rcases hKL with ⟨hNum, _⟩ | ⟨_, hDen⟩
        · linarith
        · linarith
      have hRestrictEq : ∑ m ∈ MS.filter (fun m => q m = sc.1),
            p (m, sc.2) * (Real.log Psc - Real.log (p (m, sc.2))) =
          ∑ m ∈ F, p (m, sc.2) * (Real.log Psc - Real.log (p (m, sc.2))) := by
        symm
        refine Finset.sum_subset hFsub fun m hm hNot => ?_
        obtain ⟨hmMS, hqm⟩ := Finset.mem_filter.mp hm
        rcases (hp.1 (m, sc.2) (Finset.mem_product.mpr ⟨hmMS, hc⟩)).eq_or_lt with h0 | hpos
        · rw [← h0, zero_mul]
        · exact absurd (mem_activeFiber_iff.mpr ⟨hmMS, hqm, hpos⟩) hNot
      rw [hRestrictEq]
      exact le_trans hFiberBound
        (mul_le_mul_of_nonneg_left (Real.log_le_log hFcardPos hCardLeR) hPpos.le)
  have hRateBound : condEntropyGivenChar MS CS q p ≤ Real.log (maxFiberCard MS CS q p : ℝ) := by
    rw [hEntDecomp]
    calc
      ∑ sc ∈ (MS.image q) ×ˢ CS,
          ∑ m ∈ MS.filter (fun m => q m = sc.1),
            p (m, sc.2) * (Real.log (charContextPush MS q p sc) - Real.log (p (m, sc.2)))
        ≤ ∑ sc ∈ (MS.image q) ×ˢ CS,
            charContextPush MS q p sc * Real.log (maxFiberCard MS CS q p : ℝ) :=
          Finset.sum_le_sum hEachFiber
      _ = (∑ sc ∈ (MS.image q) ×ˢ CS, charContextPush MS q p sc) *
            Real.log (maxFiberCard MS CS q p : ℝ) := (Finset.sum_mul _ _ _).symm
      _ = Real.log (maxFiberCard MS CS q p : ℝ) := by
          rw [(charContextPush_isSimplexDist hp).2, one_mul]
  exact ⟨hRateBound,
    shannonEntropy_sub_condEntropy_eq_mutualInfo MS CS p hp,
    mutualInfo_nonneg MS CS p hp⟩

/-! ## Section 5: Fiber Collision Entropy Positivity & Orthogonal Additivity -/

/-- **Failure Boundary (Information-Theoretic Collision Positivity, `collision_implies_pos_condEntropy`):**
Any fiber collision (`m₁ ≠ m₂`, `q m₁ = q m₂`, `0 < p(m₁, c)`, `0 < p(m₂, c)`) forces strictly
positive residual conditional entropy `0 < H(M | S, C)`. -/
theorem collision_implies_pos_condEntropy {M S C : Type*} [DecidableEq S]
    (MS : Finset M) (CS : Finset C) (q : M → S) (p : M × C → ℝ)
    (hp : IsSimplexDist (MS ×ˢ CS) p)
    {m₁ m₂ : M} {c : C}
    (hm₁ : m₁ ∈ MS) (hm₂ : m₂ ∈ MS) (hc : c ∈ CS)
    (hNe : m₁ ≠ m₂) (hqEq : q m₁ = q m₂)
    (hp₁ : 0 < p (m₁, c)) (hp₂ : 0 < p (m₂, c)) :
    0 < condEntropyGivenChar MS CS q p := by
  have hNonneg := condEntropy_nonneg MS CS q p hp
  have hNe0 : condEntropyGivenChar MS CS q p ≠ 0 := by
    intro h0
    have hDisj := (slepian_wolf_zero_rate_iff_fiber_disjoint MS CS q p hp).mp h0
    exact hNe (hDisj (q m₁) (Finset.mem_image_of_mem q hm₁) c hc m₁ hm₁ m₂ hm₂ rfl hqEq.symm hp₁ hp₂)
  exact lt_of_le_of_ne hNonneg (Ne.symm hNe0)

/-- **Concrete Binary Collision Witness (`binary_collision_pos_entropy_witness`):**
Two equiprobable senses `false, true` colliding on a single character `()` in one context `()`
yield `H(M | S, C) = log 2 > 0`. -/
theorem binary_collision_pos_entropy_witness :
    let MS : Finset Bool := Finset.univ
    let CS : Finset Unit := {()}
    let q : Bool → Unit := fun _ => ()
    let p : Bool × Unit → ℝ := fun _ => (1 / 2 : ℝ)
    IsSimplexDist (MS ×ˢ CS) p ∧
    condEntropyGivenChar MS CS q p = Real.log 2 ∧
    0 < condEntropyGivenChar MS CS q p := by
  intro MS CS q p
  have hp : IsSimplexDist (MS ×ˢ CS) p := by
    refine ⟨fun _ _ => by norm_num [p], ?_⟩
    rw [Finset.sum_product]
    simp [MS, CS, p]
  have hPush : charContextPush MS q p ((), ()) = 1 := by
    unfold charContextPush
    simp [MS, q, p]
  have hEnt : condEntropyGivenChar MS CS q p = Real.log 2 := by
    unfold condEntropyGivenChar
    rw [Finset.sum_product]
    have hInner : ∀ m ∈ MS,
        ∑ c ∈ CS, p (m, c) * (Real.log (charContextPush MS q p (q m, c)) - Real.log (p (m, c))) =
          (1 / 2 : ℝ) * Real.log 2 := by
      intro m _
      have hqm : q m = () := rfl
      rw [hqm]
      simp only [CS, Finset.sum_singleton, hPush, Real.log_one, zero_sub]
      dsimp only [p]
      rw [one_div, Real.log_inv]
      ring
    have hCard : MS.card = 2 := rfl
    rw [Finset.sum_congr rfl hInner, Finset.sum_const, hCard, nsmul_eq_mul]
    push_cast
    ring
  have hPos : 0 < condEntropyGivenChar MS CS q p := by
    rw [hEnt]
    exact Real.log_pos (by norm_num)
  exact ⟨hp, hEnt, hPos⟩

/-- **Law 2B Orthogonal Factorization Entropy Additivity (`orthogonal_factorization_entropy_additivity`):**
For independent `(op, dom)` product distributions `p(o, d) = p_O(o) * p_D(d)` on `OS ×ˢ DS`:
1. Joint Shannon entropy splits additively: `H(Op, Dom) = H(Op) + H(Dom)`.
2. When the character encodes the operator `q (o, d) = o` and the context carries the domain `d`,
   the joint distribution `pJoint ((o, d), c) = if d = c then p_O(o) * p_D(d) else 0` is a
   simplex distribution with strictly zero conditional entropy `H(M | S, C) = 0`. -/
theorem orthogonal_factorization_entropy_additivity {Op Dom : Type*}
    [DecidableEq Op] [DecidableEq Dom]
    (OS : Finset Op) (DS : Finset Dom) (pO : Op → ℝ) (pD : Dom → ℝ)
    (hO : IsSimplexDist OS pO) (hD : IsSimplexDist DS pD) :
    let pOD : Op × Dom → ℝ := fun od => pO od.1 * pD od.2
    let pJoint : (Op × Dom) × Dom → ℝ := fun odc =>
      if odc.1.2 = odc.2 then pO odc.1.1 * pD odc.1.2 else 0
    shannonEntropy (OS ×ˢ DS) pOD = shannonEntropy OS pO + shannonEntropy DS pD ∧
    IsSimplexDist ((OS ×ˢ DS) ×ˢ DS) pJoint ∧
    condEntropyGivenChar (OS ×ˢ DS) DS Prod.fst pJoint = 0 := by
  intro pOD pJoint
  have hAdd : shannonEntropy (OS ×ˢ DS) pOD = shannonEntropy OS pO + shannonEntropy DS pD := by
    unfold shannonEntropy InfoTheoryClosure.FanoSlepianWolf.shannonEntropy
    have hTerm : ∀ od ∈ OS ×ˢ DS,
        pOD od * Real.log (pOD od) =
          (pO od.1 * Real.log (pO od.1)) * pD od.2 +
            pO od.1 * (pD od.2 * Real.log (pD od.2)) := by
      intro od _
      dsimp only [pOD]
      by_cases ho0 : pO od.1 = 0
      · rw [ho0]; ring
      · by_cases hd0 : pD od.2 = 0
        · rw [hd0]; ring
        · rw [Real.log_mul ho0 hd0]; ring
    rw [Finset.sum_congr rfl hTerm, Finset.sum_add_distrib, Finset.sum_product, Finset.sum_product]
    have h1 : ∑ o ∈ OS, ∑ d ∈ DS, (pO o * Real.log (pO o)) * pD d =
        ∑ o ∈ OS, pO o * Real.log (pO o) := by
      refine Finset.sum_congr rfl fun o _ => ?_
      rw [← Finset.mul_sum, hD.2, mul_one]
    have h2 : ∑ o ∈ OS, ∑ d ∈ DS, pO o * (pD d * Real.log (pD d)) =
        ∑ d ∈ DS, pD d * Real.log (pD d) := by
      have hPull : ∀ o ∈ OS, ∑ d ∈ DS, pO o * (pD d * Real.log (pD d)) =
          pO o * ∑ d ∈ DS, pD d * Real.log (pD d) := fun o _ => (Finset.mul_sum _ _ _).symm
      rw [Finset.sum_congr rfl hPull, ← Finset.sum_mul, hO.2, one_mul]
    rw [h1, h2]
    ring
  have hJointSimplex : IsSimplexDist ((OS ×ˢ DS) ×ˢ DS) pJoint := by
    refine ⟨fun odc hodc => ?_, ?_⟩
    · obtain ⟨hod, _⟩ := Finset.mem_product.mp hodc
      obtain ⟨ho, hd⟩ := Finset.mem_product.mp hod
      dsimp only [pJoint]
      split_ifs
      · exact mul_nonneg (hO.1 _ ho) (hD.1 _ hd)
      · exact le_refl 0
    · rw [Finset.sum_product]
      have hInner : ∀ od ∈ OS ×ˢ DS, ∑ c ∈ DS, pJoint (od, c) = pO od.1 * pD od.2 := by
        intro od hod
        obtain ⟨_, hd⟩ := Finset.mem_product.mp hod
        dsimp only [pJoint]
        rw [Finset.sum_ite_eq DS od.2 (fun _ => pO od.1 * pD od.2), if_pos hd]
      rw [Finset.sum_congr rfl hInner, Finset.sum_product]
      have hOuter : ∀ o ∈ OS, ∑ d ∈ DS, pO o * pD d = pO o := by
        intro o _
        rw [← Finset.mul_sum, hD.2, mul_one]
      rw [Finset.sum_congr rfl hOuter]
      exact hO.2
  have hZeroCond : condEntropyGivenChar (OS ×ˢ DS) DS Prod.fst pJoint = 0 := by
    rw [slepian_wolf_zero_rate_iff_fiber_disjoint (OS ×ˢ DS) DS Prod.fst pJoint hJointSimplex]
    intro s _ c _ od₁ _ od₂ _ hq₁ hq₂ hp₁ hp₂
    have hoEq : od₁.1 = od₂.1 := hq₁.trans hq₂.symm
    have hd₁ : od₁.2 = c := by
      by_contra hNe
      dsimp only [pJoint] at hp₁
      rw [if_neg hNe] at hp₁
      exact lt_irrefl 0 hp₁
    have hd₂ : od₂.2 = c := by
      by_contra hNe
      dsimp only [pJoint] at hp₂
      rw [if_neg hNe] at hp₂
      exact lt_irrefl 0 hp₂
    exact Prod.ext hoEq (hd₁.trans hd₂.symm)
  exact ⟨hAdd, hJointSimplex, hZeroCond⟩

end CharacterPolymorphism.InformationBounds
