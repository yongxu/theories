import QuantumAC0Advantage.QuantitativeLeakageBGK
import QuantumAC0Advantage.AC0SwitchingWall
import QuantumAC0Advantage.WKSTSeparation

/-!
# `QuantumAC0Advantage` (WKST1, Track A of GU0)

**Phase-1 status: pure text, not yet compiled (no Lean run has touched these files).**

Three modules and one join:

1. `QuantumAC0Advantage.QuantitativeLeakageBGK` (Pillar A1, `BGK1 × KRW1.SC5`): a
   **measurement-dependence ceiling** for leaky classical strategies (`LeakyStrategy`: a hidden
   variable carrying mutual information `B` about the input). For every finite game whose
   deterministic responses each win at most a fraction `ω` of the inputs,
   `c · win ≤ B + log (ω e^c + 1 - ω)`; certainty needs `B ≥ log (1/ω)` (through
   `KRWComposition.kl_support_density_lower_bound`). On the `4`-input Mermin–GHZ relation, `B = 0` is
   `BGK1`'s isolated local ceiling `≤ 3/4`, and the threshold `log (4/3)` is attained exactly
   (`leaky_ghz_threshold_tight`). This is a ceiling for `LeakyStrategy` on the game; that a classical
   circuit with overlapping light cones on a general grid induces a `LeakyStrategy` with bounded `B`
   is the bridging premise, not proved here, so `BGK1`'s dichotomy is not yet a curve across grids.
2. `QuantumAC0Advantage.AC0SwitchingWall` (Pillar A2, classical, no quantum import): decision trees,
   their locality, the sensitivity depth wall, parity never collapses (`parity_not_collapses`),
   trees are narrow DNFs/CNFs, and the parity width wall.
3. `QuantumAC0Advantage.WKSTSeparation` (Pillar A2, quantum and local sides): cat-state and poor man's
   cat exactness for `PHP`/`RPHP`, the separated-set bias wall, greedy separated sets, the local
   (`NC^0`) ceiling, the `RPHP → PHP` reduction, and the pair-gate sharpness wall.
4. This root joins 2 and 3 on both problems. An output family that has *collapsed* to decision trees
   of depth `≤ t` on a restriction (the form Håstad's switching lemma yields for `AC^0`) is local
   with locality `2^t`, so it obeys the WKST ceiling and, on a large enough alive set, loses some
   even-weight input of the slice.
   - **`RPHP`, the constant-depth side (`collapsed_rphp_success_le`,
     `collapsed_rphp_loses_somewhere`):** collapse is applied to an `RPHP` solver `(Y, Dd)` and its
     parity-lifted family `reductionOutput R (Y x) x (Dd x)` (`|V| + ∑_v |walk v|` outputs, each
     reading at most `2^t + 1` coordinates). The contrast is `rphp_quantum_exact`: the poor man's cat
     state (`|+⟩^V`, one round of edge-parity measurements, one layer of `S^{x_v}`, one of `H`) wins
     `RPHP` on every outcome with nonzero amplitude, on every graph; on a bounded-degree graph such
     as the 2D grid that sequence has a number of layers independent of `|V|` (its gate-level layout
     is a Phase-2 premise, below).
   - **`PHP` (`collapsed_php_success_le`, `collapsed_php_loses_somewhere`):** the same wall for a
     `PHP` solver. Its contrast `php_cat_exact` uses the cat state, which is *not* prepared in
     constant depth; the `PHP` pair is kept as the plain case of the wall, and the `RPHP` pair is the
     one that contrasts with a constant-depth circuit.

What is not proved here (Rule 2): the switching lemma (that a random restriction collapses every
output of a size-`s`, depth-`d` circuit with positive probability while leaving many variables
alive), hence the unconditional `QNC^0 ⊄ AC^0` and `Parity ∉ AC^0` size bounds; the gate-level
layout of the poor man's cat circuit on a 2D grid and its low-diameter routing instance (which keeps
`∑_v |walk v|` small enough for `hlarge`); the bridging premise of Pillar A1 (overlapping light cones
on a grid induce a bounded-`B` `LeakyStrategy`); that any physical device realizes a given leakage
`B`. These are open premises of Phase 2, named in
`drafts/2026-12-06-grand-unification/wkst-ac0-blueprint.md`.
-/

namespace QuantumAC0Advantage

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {E : Type*} [Fintype E] [DecidableEq E]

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

omit [Fintype V] in
/-- A decision tree of depth at most `t` queries at most `2^t` variables. -/
theorem DTree.card_vars_le_pow (T : DTree V) {t : ℕ} (hdepth : T.depth ≤ t) :
    T.vars.card ≤ 2 ^ t :=
  le_trans (Nat.le_of_succ_le (DTree.card_vars_lt T)) (Nat.pow_le_pow_right (by norm_num) hdepth)

/-- The numeric step of both `loses_somewhere` theorems: `4 K < a ≤ 2 s K` forces `s ≥ 3`, so the
WKST ceiling `1/2 + 1/(√2)^s` is strictly below `1`. -/
theorem ceiling_lt_one_of_large {K a s : ℕ} (hsize : a ≤ 2 * s * K) (hlarge : 4 * K < a) :
    1 / 2 + 1 / Real.sqrt 2 ^ s < 1 := by
  have hS3 : 3 ≤ s := by
    by_contra hs
    have hle : 2 * s * K ≤ 2 * 2 * K :=
      Nat.mul_le_mul (Nat.mul_le_mul (le_refl 2) (by omega)) (le_refl K)
    exact absurd (lt_of_lt_of_le hlarge (le_trans hsize hle)) (by omega)
  have hs1 : (1 : ℝ) < Real.sqrt 2 := by
    have h := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) < 2)
    rwa [Real.sqrt_one] at h
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hcube : (2 : ℝ) < Real.sqrt 2 ^ 3 := by
    have h : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
      rw [pow_succ, pow_two, hsq]
    rw [h]
    linarith
  have hbig : (2 : ℝ) < Real.sqrt 2 ^ s :=
    lt_of_lt_of_le hcube (pow_le_pow_right₀ hs1.le hS3)
  have h : 1 / Real.sqrt 2 ^ s < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num) hbig
  linarith

/-! ## `PHP`: the plain case of the wall -/

/-- **Collapsed solvers obey the WKST ceiling (`collapsed_php_success_le`):** if on the slice `A z`
every output `j` of `F` agrees with a decision tree of depth at most `t`, then for some separated
`S ⊆ A` with `|A| ≤ 2 |S| (2^t ⌊2 m 2^t / |A|⌋ + 1)` the `PHP` success on the slice is at most
`1/2 + 1/(√2)^{|S|}`. -/
theorem collapsed_php_success_le {ι : Type*} [Fintype ι] [DecidableEq ι] (F : (V → Bool) → ι → Bool)
    (T : ι → DTree V) (t : ℕ) (hdepth : ∀ j, (T j).depth ≤ t) (A : Finset V) (hA : A.Nonempty)
    (z : V → Bool) (hagree : ∀ j, ∀ x ∈ slice A z, F x j = (T j).eval x) :
    ∃ S ⊆ A, A.card ≤ 2 * S.card * (2 ^ t * (2 * Fintype.card ι * 2 ^ t / A.card) + 1) ∧
      (winCount F (slice A z) : ℝ) / 2 ^ (A.card - 1) ≤ 1 / 2 + 1 / Real.sqrt 2 ^ S.card :=
  php_local_success_le F (fun j => (T j).vars) (2 ^ t) (fun j => (T j).card_vars_le_pow (hdepth j))
    A hA z (dtree_family_readsOnly F T A z hagree)

/-- **Collapsed solvers lose somewhere (`collapsed_php_loses_somewhere`):** when the alive set is
large against the collapsed locality, `4 (2^t ⌊2 m 2^t / |A|⌋ + 1) < |A|`, some even-weight input of
the slice is lost. The cat-state circuit wins on every such input (`php_cat_exact`), but the cat
state is not prepared in constant depth; the constant-depth contrast is the `RPHP` pair below. -/
theorem collapsed_php_loses_somewhere {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : (V → Bool) → ι → Bool) (T : ι → DTree V) (t : ℕ) (hdepth : ∀ j, (T j).depth ≤ t)
    (A : Finset V) (z : V → Bool) (hagree : ∀ j, ∀ x ∈ slice A z, F x j = (T j).eval x)
    (hlarge : 4 * (2 ^ t * (2 * Fintype.card ι * 2 ^ t / A.card) + 1) < A.card) :
    ∃ x ∈ slice A z, hw x % 2 = 0 ∧ ¬ PHPWins x (F x) := by
  have hApos : 0 < A.card := lt_of_le_of_lt (Nat.zero_le _) hlarge
  have hA : A.Nonempty := Finset.card_pos.mp hApos
  obtain ⟨S, _, hsize, hsucc⟩ := collapsed_php_success_le F T t hdepth A hA z hagree
  have hM : (0 : ℝ) < 2 ^ (A.card - 1) := by positivity
  have hwin : winCount F (slice A z) < 2 ^ (A.card - 1) := by
    have hlt : (winCount F (slice A z) : ℝ) / 2 ^ (A.card - 1) < 1 :=
      lt_of_le_of_lt hsucc (ceiling_lt_one_of_large hsize hlarge)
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

/-! ## `RPHP`: the wall against the constant-depth quantum side -/

/-- `RPHP` wins of a solver `(Y, Dd)` on the even-weight inputs of `T` (`rphpWinCount` is the case
`T = univ`). -/
def rphpWinCountOn (ends : E → V × V) (Y : (V → Bool) → V → Bool) (Dd : (V → Bool) → E → Bool)
    (T : Finset (V → Bool)) : ℕ :=
  (T.filter fun x => hw x % 2 = 0 ∧ RPHPWins ends x (Dd x) (Y x)).card

omit [DecidableEq E] in
/-- **Collapsed `RPHP` solvers obey the WKST ceiling (`collapsed_rphp_success_le`):** if on the slice
`A z` every vertex output `Y_v` and every edge output `Dd_e` of an `RPHP` solver agrees with a
decision tree of depth at most `t`, then the parity-lifted family `reductionOutput R (Y x) x (Dd x)`
has `m' = |V| + ∑_v |walk v|` outputs, each reading at most `2^t + 1` coordinates on the slice, and
for some separated `S ⊆ A` with `|A| ≤ 2 |S| ((2^t + 1) ⌊2 m' (2^t + 1) / |A|⌋ + 1)` the `RPHP`
success on the slice is at most `1/2 + 1/(√2)^{|S|}`. -/
theorem collapsed_rphp_success_le {ends : E → V × V} (R : Routing ends)
    (Y : (V → Bool) → V → Bool) (Dd : (V → Bool) → E → Bool) (TY : V → DTree V) (TD : E → DTree V)
    (t : ℕ) (hdepthY : ∀ v, (TY v).depth ≤ t) (hdepthD : ∀ e, (TD e).depth ≤ t)
    (A : Finset V) (hA : A.Nonempty) (z : V → Bool)
    (hagreeY : ∀ v, ∀ x ∈ slice A z, Y x v = (TY v).eval x)
    (hagreeD : ∀ e, ∀ x ∈ slice A z, Dd x e = (TD e).eval x) :
    ∃ S ⊆ A, A.card ≤ 2 * S.card *
        ((2 ^ t + 1) * (2 * (Fintype.card V + ∑ v, (R.path v).length) * (2 ^ t + 1) / A.card) + 1) ∧
      (rphpWinCountOn ends Y Dd (slice A z) : ℝ) / 2 ^ (A.card - 1) ≤
        1 / 2 + 1 / Real.sqrt 2 ^ S.card := by
  have hread := reduction_readsOnly R Y Dd (fun v => (TY v).vars) (fun e => (TD e).vars)
    (slice A z) (dtree_family_readsOnly Y TY A z hagreeY) (dtree_family_readsOnly Dd TD A z hagreeD)
  have hloc := reduction_locality R (fun v => (TY v).vars) (fun e => (TD e).vars) (2 ^ t)
    (fun v => (TY v).card_vars_le_pow (hdepthY v)) (fun e => (TD e).card_vars_le_pow (hdepthD e))
  obtain ⟨S, hSA, hsize, hsucc⟩ := php_local_success_le (fun x => reductionOutput R (Y x) x (Dd x))
    (reductionReads R (fun v => (TY v).vars) (fun e => (TD e).vars)) (2 ^ t + 1) hloc A hA z hread
  rw [card_reduction_outputs] at hsize
  refine ⟨S, hSA, hsize, le_trans ?_ hsucc⟩
  have hle : rphpWinCountOn ends Y Dd (slice A z) ≤
      winCount (fun x => reductionOutput R (Y x) x (Dd x)) (slice A z) := by
    refine Finset.card_le_card fun x hx => ?_
    obtain ⟨hxs, hx0, hwin⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hxs, hx0, rphp_reduction_correct R x (Y x) (Dd x) hx0 hwin⟩
  have hpos : (0 : ℝ) < 2 ^ (A.card - 1) := by positivity
  exact div_le_div_of_nonneg_right (by exact_mod_cast hle) hpos.le

omit [DecidableEq E] in
/-- **Collapsed `RPHP` solvers lose somewhere (`collapsed_rphp_loses_somewhere`):** when the alive
set is large against the parity-lifted locality,
`4 ((2^t + 1) ⌊2 m' (2^t + 1) / |A|⌋ + 1) < |A|` with `m' = |V| + ∑_v |walk v|`, some even-weight
input of the slice is lost by the collapsed `RPHP` solver. The poor man's cat circuit (constant depth
on bounded-degree graphs such as the grid) wins `RPHP` on every outcome with nonzero amplitude, for
every edge outcome `d` (`rphp_quantum_exact`). -/
theorem collapsed_rphp_loses_somewhere {ends : E → V × V} (R : Routing ends)
    (Y : (V → Bool) → V → Bool) (Dd : (V → Bool) → E → Bool) (TY : V → DTree V) (TD : E → DTree V)
    (t : ℕ) (hdepthY : ∀ v, (TY v).depth ≤ t) (hdepthD : ∀ e, (TD e).depth ≤ t)
    (A : Finset V) (z : V → Bool)
    (hagreeY : ∀ v, ∀ x ∈ slice A z, Y x v = (TY v).eval x)
    (hagreeD : ∀ e, ∀ x ∈ slice A z, Dd x e = (TD e).eval x)
    (hlarge : 4 * ((2 ^ t + 1) *
        (2 * (Fintype.card V + ∑ v, (R.path v).length) * (2 ^ t + 1) / A.card) + 1) < A.card) :
    ∃ x ∈ slice A z, hw x % 2 = 0 ∧ ¬ RPHPWins ends x (Dd x) (Y x) := by
  have hApos : 0 < A.card := lt_of_le_of_lt (Nat.zero_le _) hlarge
  have hA : A.Nonempty := Finset.card_pos.mp hApos
  obtain ⟨S, _, hsize, hsucc⟩ :=
    collapsed_rphp_success_le R Y Dd TY TD t hdepthY hdepthD A hA z hagreeY hagreeD
  have hM : (0 : ℝ) < 2 ^ (A.card - 1) := by positivity
  have hwin : rphpWinCountOn ends Y Dd (slice A z) < 2 ^ (A.card - 1) := by
    have hlt : (rphpWinCountOn ends Y Dd (slice A z) : ℝ) / 2 ^ (A.card - 1) < 1 :=
      lt_of_le_of_lt hsucc (ceiling_lt_one_of_large hsize hlarge)
    rw [div_lt_one₀ hM] at hlt
    exact_mod_cast hlt
  have heven := slice_even_count A hA z
  have hA1 : 2 ^ A.card = 2 * 2 ^ (A.card - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  -- if every even input of the slice won, the wins would number all `2^{|A|-1}` of them
  by_contra hno
  have hall : ((slice A z).filter fun x => hw x % 2 = 0).card ≤
      rphpWinCountOn ends Y Dd (slice A z) := by
    refine Finset.card_le_card fun x hx => ?_
    obtain ⟨hxs, hx0⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨hxs, hx0, ?_⟩
    by_contra hlose
    exact hno ⟨x, hxs, hx0, hlose⟩
  generalize 2 ^ (A.card - 1) = M at hwin hA1
  generalize 2 ^ A.card = N at heven hA1
  omega

end

end QuantumAC0Advantage
