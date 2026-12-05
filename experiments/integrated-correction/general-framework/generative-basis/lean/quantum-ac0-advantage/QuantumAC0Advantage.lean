import QuantumAC0Advantage.QuantitativeLeakageBGK
import QuantumAC0Advantage.AC0SwitchingWall
import QuantumAC0Advantage.WKSTSeparation

/-!
# `QuantumAC0Advantage` (WKST1, Track A of GU0)

**Phase-1 status: pure text, not yet compiled (no Lean run has touched these files).**

Three modules and one join:

1. `QuantumAC0Advantage.QuantitativeLeakageBGK` (Pillar A1, `BGK1 × KRW1.SC5`): `BGK1`'s light-cone
   dichotomy becomes a curve in the leakage `B` (mutual information between a classical strategy's
   hidden variable and the input): `c · win ≤ B + log (ω e^c + 1 - ω)`; certainty needs
   `B ≥ log (1/ω)` (through `KRWComposition.kl_support_density_lower_bound`); for Mermin–GHZ the
   threshold `log (4/3)` is attained exactly (`leaky_ghz_threshold_tight`).
2. `QuantumAC0Advantage.AC0SwitchingWall` (Pillar A2, classical, no quantum import): decision trees,
   their locality, the sensitivity depth wall, parity never collapses (`parity_not_collapses`),
   trees are narrow DNFs/CNFs, and the parity width wall.
3. `QuantumAC0Advantage.WKSTSeparation` (Pillar A2, quantum and local sides): cat-state and poor man's
   cat exactness for `PHP`/`RPHP`, the separated-set bias wall, greedy separated sets, the local
   (`NC^0`) ceiling, the `RPHP → PHP` reduction, and the pair-gate sharpness wall.
4. This root joins 2 and 3: an output family that has *collapsed* to decision trees of depth `≤ t`
   on a restriction (the form Håstad's switching lemma yields for `AC^0`) is local with locality
   `2^t`, so it obeys the WKST ceiling (`collapsed_php_success_le`), and on a large enough alive set
   it loses some even-weight input (`collapsed_php_loses_somewhere`), whereas every outcome of the
   cat-state circuit with nonzero amplitude wins (`php_cat_exact`).

What is not proved here (Rule 2): the switching lemma (that a random restriction collapses every
output of a size-`s`, depth-`d` circuit with positive probability while leaving many variables
alive), hence the unconditional `QNC^0 ⊄ AC^0` and `Parity ∉ AC^0` size bounds; the gate-level
layout of the poor man's cat circuit on a 2D grid and its routing instance; that any physical
device realizes a given leakage `B`. These are open premises of Phase 2, named in
`drafts/2026-12-06-grand-unification/wkst-ac0-blueprint.md`.
-/

namespace QuantumAC0Advantage

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The two modules' restrictions are the same set: `AC0SwitchingWall.subcube` is
`WKSTSeparation.slice`. -/
theorem subcube_eq_slice (A : Finset V) (z : V → Bool) : subcube A z = slice A z := by
  ext x
  rw [mem_subcube, mem_slice]

/-- A family of outputs that agrees on the slice with decision trees reads, output by output, only
the variables its tree queries. -/
theorem dtree_family_readsOnly {ι : Type*} (F : (V → Bool) → ι → Bool) (T : ι → DTree V)
    (A : Finset V) (z : V → Bool) (hagree : ∀ j, ∀ x ∈ slice A z, F x j = (T j).eval x) :
    ReadsOnlyOn F (fun j => (T j).vars) (slice A z) := by
  intro j x hx x' hx' hag
  rw [hagree j x hx, hagree j x' hx']
  exact DTree.eval_congr (T j) x x' hag

/-- **Collapsed solvers obey the WKST ceiling (`collapsed_php_success_le`):** if on the slice `A z`
every output `j` of `F` agrees with a decision tree of depth at most `t`, then for some separated
`S ⊆ A` with `|A| ≤ 2 |S| (2^t ⌊2 m 2^t / |A|⌋ + 1)` the `PHP` success on the slice is at most
`1/2 + 1/(√2)^{|S|}`. -/
theorem collapsed_php_success_le {ι : Type*} [Fintype ι] [DecidableEq ι] (F : (V → Bool) → ι → Bool)
    (T : ι → DTree V) (t : ℕ) (hdepth : ∀ j, (T j).depth ≤ t) (A : Finset V) (hA : A.Nonempty)
    (z : V → Bool) (hagree : ∀ j, ∀ x ∈ slice A z, F x j = (T j).eval x) :
    ∃ S ⊆ A, A.card ≤ 2 * S.card * (2 ^ t * (2 * Fintype.card ι * 2 ^ t / A.card) + 1) ∧
      (winCount F (slice A z) : ℝ) / 2 ^ (A.card - 1) ≤ 1 / 2 + 1 / Real.sqrt 2 ^ S.card := by
  have hℓ : ∀ j, ((T j).vars).card ≤ 2 ^ t := fun j =>
    le_trans (Nat.le_of_succ_le (DTree.card_vars_lt (T j)))
      (Nat.pow_le_pow_right (by norm_num) (hdepth j))
  exact php_local_success_le F (fun j => (T j).vars) (2 ^ t) hℓ A hA z
    (dtree_family_readsOnly F T A z hagree)

/-- **Collapsed solvers lose somewhere (`collapsed_php_loses_somewhere`):** when the alive set is
large against the collapsed locality, `4 (2^t ⌊2 m 2^t / |A|⌋ + 1) < |A|`, some even-weight input of
the slice is lost; the cat-state circuit wins on every such input (`php_cat_exact`). -/
theorem collapsed_php_loses_somewhere {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : (V → Bool) → ι → Bool) (T : ι → DTree V) (t : ℕ) (hdepth : ∀ j, (T j).depth ≤ t)
    (A : Finset V) (z : V → Bool) (hagree : ∀ j, ∀ x ∈ slice A z, F x j = (T j).eval x)
    (hlarge : 4 * (2 ^ t * (2 * Fintype.card ι * 2 ^ t / A.card) + 1) < A.card) :
    ∃ x ∈ slice A z, hw x % 2 = 0 ∧ ¬ PHPWins x (F x) := by
  have hApos : 0 < A.card := by omega
  have hA : A.Nonempty := Finset.card_pos.mp hApos
  obtain ⟨S, _, hsize, hsucc⟩ := collapsed_php_success_le F T t hdepth A hA z hagree
  set K := 2 ^ t * (2 * Fintype.card ι * 2 ^ t / A.card) + 1
  have hmul : 2 * K * 2 < 2 * K * S.card := by
    calc 2 * K * 2 = 4 * K := by ring
      _ < A.card := hlarge
      _ ≤ 2 * S.card * K := hsize
      _ = 2 * K * S.card := by ring
  have hS3 : 2 < S.card := Nat.lt_of_mul_lt_mul_left hmul
  have hs1 : (1 : ℝ) < Real.sqrt 2 := by
    have h := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) < 2)
    rwa [Real.sqrt_one] at h
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hcube : (2 : ℝ) < Real.sqrt 2 ^ 3 := by
    have h : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
      rw [pow_succ, pow_two, hsq]
    rw [h]
    linarith
  have hbig : (2 : ℝ) < Real.sqrt 2 ^ S.card :=
    lt_of_lt_of_le hcube (pow_le_pow_right₀ hs1.le hS3)
  have hceil : 1 / 2 + 1 / Real.sqrt 2 ^ S.card < 1 := by
    have h : 1 / Real.sqrt 2 ^ S.card < 1 / 2 :=
      one_div_lt_one_div_of_lt (by norm_num) hbig
    linarith
  have hM : (0 : ℝ) < 2 ^ (A.card - 1) := by positivity
  have hwin : winCount F (slice A z) < 2 ^ (A.card - 1) := by
    have hlt : (winCount F (slice A z) : ℝ) / 2 ^ (A.card - 1) < 1 := lt_of_le_of_lt hsucc hceil
    rw [div_lt_one₀ hM] at hlt
    exact_mod_cast hlt
  have heven := slice_even_count A hA z
  have hsum := win_add_lose F (slice A z)
  have hA1 : 2 ^ A.card = 2 * 2 ^ (A.card - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have hlose : 0 < loseCount F (slice A z) := by
    generalize 2 ^ (A.card - 1) = M at hwin hA1
    generalize 2 ^ A.card = N at heven hA1
    omega
  unfold loseCount at hlose
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hlose
  obtain ⟨hxs, hx0, hxl⟩ := Finset.mem_filter.mp hx
  exact ⟨x, hxs, hx0, hxl⟩

end

end QuantumAC0Advantage
