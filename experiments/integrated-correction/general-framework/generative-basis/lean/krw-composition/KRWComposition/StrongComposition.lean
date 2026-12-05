import KRWComposition.TwoStageUniversal
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic

/-!
Or Meir (FOCS 2023) / Chukhin–Kulikov–Mihajlin (STACS 2025) Strong Composition
(`StrongComposeKW f g`, denoted `KW_f ⊛ KW_g`), joined downward to
`KRWComposition.TwoStageUniversal` and `CompositionalDepth.KarchmerWigderson`.

Main results:
1. **SC1 (`solves_composedKW_of_strong`, `strong_compose_formula_upper`,
   `strong_compose_protocol_upper`):** Every protocol solving `KW_f ⊛ KW_g` solves
   standard `KW_{f ⋄ g}`, and formula/protocol composition achieves `depth ≤ d_f + d_g`
   and `leaves ≤ L_f * L_g` while satisfying the stronger block-aligned acceptance condition.
2. **SC2 (`strong_vs_std_compose_gap_witness`):** Exact minimal separation witness on
   `XOR_2 ⋄ AND_2` (`X = ((1,1),(0,0))`, `Y = ((0,0),(0,1))`) where `.leaf (1, 1)` solves
   `ComposedKW` while failing `StrongComposeKW` because `g (X 1) = g (Y 1)`.
3. **SC3 (`strong_compose_kappa_lower_bound`, `strong_compose_unconditional_khrap_product`,
   `strong_compose_xor_and_breaks_cb4_gap`):** Unconditional fiber-normalized multiplicative
   lower bound for EVERY non-constant `f` and `g` (no `BalancedWitness` needed!):
   `|E_1(f)|^2 * κ^2 ≤ p.leaves * |f⁻¹(1)| * |f⁻¹(0)|`, and in particular
   `Khrap(f) * Khrap(g) ≤ p.leaves`. On `XOR_2 ⊛ AND_2`, this yields `16 / 3 ≤ p.leaves`
   (`6 ≤ p.leaves`), strictly breaking CB4's `64 / 15` unbalanced Khrapchenko wall.
4. **SC4 (`kappaHalf_triv_le_k`):** Sharp quadratic ceiling `kappaHalf g (trivKWProtocol k) ≤ k`
   for every non-constant `g : Word k → Bool`, proving why single-phase `κ_{1/2}` cannot
   exceed `k^2` on an inner function of `k` bits.
-/

namespace KRWComposition

open CompositionalDepth
open scoped BigOperators

/-! ## 1. Block Words, Standard vs. Strong Composition, and SC1/SC2 -/

abbrev BlockWord (m k : Nat) := Fin m → Word k

def evalBlocks {m k : Nat} (g : Word k → Bool) (X : BlockWord m k) : Word m :=
  fun i => g (X i)

def blockComposeFn {m k : Nat} (f : Word m → Bool) (g : Word k → Bool)
    (X : BlockWord m k) : Bool :=
  f (evalBlocks g X)

/-- Or Meir (FOCS 2023) / CKM (STACS 2025) Strong Composition `KW_f ⊛ KW_g`:
given `X ∈ (f ⋄ g)⁻¹(1)` and `Y ∈ (f ⋄ g)⁻¹(0)`, output `(i, j)` such that
BOTH the outer block outputs differ (`g (X i) ≠ g (Y i)`) AND the inner bit differs
(`X i j ≠ Y i j`). -/
def StrongComposeKW {m k : Nat} (f : Word m → Bool) (g : Word k → Bool) :
    SearchRel (BlockWord m k) (BlockWord m k) (Fin m × Fin k) where
  valid X Y := blockComposeFn f g X = true ∧ blockComposeFn f g Y = false
  accepts X Y out := g (X out.1) ≠ g (Y out.1) ∧ X out.1 out.2 ≠ Y out.1 out.2

/-- SC1(a): Every strong composition protocol automatically solves standard `KW_{f ⋄ g}`. -/
theorem solves_composedKW_of_strong {m k : Nat} {f : Word m → Bool} {g : Word k → Bool}
    {p : RelProtocol (BlockWord m k) (BlockWord m k) (Fin m × Fin k)}
    (hp : SolvesRel (StrongComposeKW f g) p) :
    SolvesRel (ComposedKW f g) p :=
  fun X Y hvalid => (hp X Y hvalid).2

/-- Direct recursive compilation of two De Morgan formulas into a strong-composition protocol. -/
def formulaStrongCompose {m k : Nat} :
    DeMorganFormula m → DeMorganFormula k →
    RelProtocol (BlockWord m k) (BlockWord m k) (Fin m × Fin k)
  | .var j, φg =>
      ((kwToRel φg.toProtocol).mapInput (fun X => X j) (fun Y => Y j)).mapOutput (fun i => (j, i))
  | .negVar j, φg =>
      ((kwToRel φg.toProtocol.swap).mapInput (fun X => X j) (fun Y => Y j)).mapOutput (fun i => (j, i))
  | .andF l r, φg =>
      .bob (fun Y => l.eval (evalBlocks φg.eval Y))
        (formulaStrongCompose l φg) (formulaStrongCompose r φg)
  | .orF l r, φg =>
      .alice (fun X => !(l.eval (evalBlocks φg.eval X)))
        (formulaStrongCompose l φg) (formulaStrongCompose r φg)

theorem formulaStrongCompose_depth {m k : Nat} (φf : DeMorganFormula m) (φg : DeMorganFormula k) :
    (formulaStrongCompose φf φg).depth ≤ φf.depth + φg.depth := by
  induction φf with
  | var j =>
    simp [formulaStrongCompose, RelProtocol.depth_mapOutput, RelProtocol.depth_mapInput,
      kwToRel_depth, DeMorganFormula.toProtocol_depth, DeMorganFormula.depth]
  | negVar j =>
    simp [formulaStrongCompose, RelProtocol.depth_mapOutput, RelProtocol.depth_mapInput,
      kwToRel_depth, KWProtocol.depth_swap, DeMorganFormula.toProtocol_depth, DeMorganFormula.depth]
  | andF l r hl hr | orF l r hl hr =>
    simp only [formulaStrongCompose, RelProtocol.depth, DeMorganFormula.depth]
    omega

theorem formulaStrongCompose_leaves {m k : Nat} (φf : DeMorganFormula m) (φg : DeMorganFormula k) :
    (formulaStrongCompose φf φg).leaves ≤ φf.leaves * φg.leaves := by
  induction φf with
  | var j =>
    simp [formulaStrongCompose, RelProtocol.leaves_mapOutput, RelProtocol.leaves_mapInput,
      kwToRel_leaves, DeMorganFormula.toProtocol_leaves, DeMorganFormula.leaves]
  | negVar j =>
    simp [formulaStrongCompose, RelProtocol.leaves_mapOutput, RelProtocol.leaves_mapInput,
      kwToRel_leaves, KWProtocol.leaves_swap, DeMorganFormula.toProtocol_leaves, DeMorganFormula.leaves]
  | andF l r hl hr | orF l r hl hr =>
    simp only [formulaStrongCompose, RelProtocol.leaves, DeMorganFormula.leaves, Nat.add_mul]
    exact Nat.add_le_add hl hr

theorem formulaStrongCompose_solves {m k : Nat} (φf : DeMorganFormula m) (φg : DeMorganFormula k) :
    SolvesRel (StrongComposeKW φf.eval φg.eval) (formulaStrongCompose φf φg) := by
  induction φf with
  | var j =>
    intro X Y ⟨hX, hY⟩
    have hx : φg.eval (X j) = true := hX
    have hy : φg.eval (Y j) = false := hY
    have hbit := φg.toProtocol_solves (X j) (Y j) hx hy
    simp only [formulaStrongCompose, RelProtocol.run_mapOutput, RelProtocol.run_mapInput,
      kwToRel_run, StrongComposeKW]
    exact ⟨by rw [hx, hy]; decide, hbit⟩
  | negVar j =>
    intro X Y ⟨hX, hY⟩
    change (!(φg.eval (X j))) = true at hX
    change (!(φg.eval (Y j))) = false at hY
    have hx : φg.eval (X j) = false := by cases h : φg.eval (X j) <;> simp_all
    have hy : φg.eval (Y j) = true := by cases h : φg.eval (Y j) <;> simp_all
    have hbit := φg.toProtocol_solves (Y j) (X j) hy hx
    simp only [formulaStrongCompose, RelProtocol.run_mapOutput, RelProtocol.run_mapInput,
      kwToRel_run, KWProtocol.run_swap, StrongComposeKW]
    exact ⟨by rw [hx, hy]; decide, fun heq => hbit heq.symm⟩
  | andF l r hl hr =>
    intro X Y ⟨hX, hY⟩
    obtain ⟨hXl, hXr⟩ := bool_and_true hX
    simp only [formulaStrongCompose, RelProtocol.run]
    cases hYl : l.eval (evalBlocks φg.eval Y) with
    | false => exact hl X Y ⟨hXl, hYl⟩
    | true =>
      have hYr : r.eval (evalBlocks φg.eval Y) = false := by
        change (l.eval (evalBlocks φg.eval Y) && r.eval (evalBlocks φg.eval Y)) = false at hY
        rw [hYl] at hY
        exact hY
      exact hr X Y ⟨hXr, hYr⟩
  | orF l r hl hr =>
    intro X Y ⟨hX, hY⟩
    obtain ⟨hYl, hYr⟩ := bool_or_false hY
    simp only [formulaStrongCompose, RelProtocol.run]
    cases hXl : l.eval (evalBlocks φg.eval X) with
    | false =>
      have hXr : r.eval (evalBlocks φg.eval X) = true := by
        change (l.eval (evalBlocks φg.eval X) || r.eval (evalBlocks φg.eval X)) = true at hX
        rw [hXl] at hX
        exact hX
      exact hr X Y ⟨hXr, hYr⟩
    | true => exact hl X Y ⟨hXl, hYl⟩

/-- SC1(b): Formula upper bound for Strong Composition `KW_f ⊛ KW_g`. -/
theorem strong_compose_formula_upper {m k : Nat} {f : Word m → Bool} {g : Word k → Bool}
    (φf : DeMorganFormula m) (φg : DeMorganFormula k)
    (hf : ∀ a, φf.eval a = f a) (hg : ∀ u, φg.eval u = g u) :
    let p := formulaStrongCompose φf φg
    SolvesRel (StrongComposeKW f g) p ∧
      p.depth ≤ φf.depth + φg.depth ∧ p.leaves ≤ φf.leaves * φg.leaves := by
  refine ⟨?_, formulaStrongCompose_depth φf φg, formulaStrongCompose_leaves φf φg⟩
  intro X Y ⟨hX, hY⟩
  have heval : ∀ Z : BlockWord m k, evalBlocks φg.eval Z = evalBlocks g Z := by
    intro Z; funext j; exact hg (Z j)
  have hX' : blockComposeFn φf.eval φg.eval X = true := by
    simpa [blockComposeFn, heval, hf] using hX
  have hY' : blockComposeFn φf.eval φg.eval Y = false := by
    simpa [blockComposeFn, heval, hf] using hY
  obtain ⟨hblock, hbit⟩ := formulaStrongCompose_solves φf φg X Y ⟨hX', hY'⟩
  refine ⟨?_, hbit⟩
  rwa [← hg, ← hg]

/-- SC1(c): Protocol upper bound for Strong Composition `KW_f ⊛ KW_g` on non-constant `f, g`. -/
theorem strong_compose_protocol_upper {m k : Nat} {f : Word m → Bool} {g : Word k → Bool}
    (pf : KWProtocol m) (pg : KWProtocol k)
    (hf : SolvesKW f pf) (hg : SolvesKW g pg)
    {a1 a0 : Word m} (ha1 : f a1 = true) (ha0 : f a0 = false)
    {u1 u0 : Word k} (hu1 : g u1 = true) (hu0 : g u0 = false) :
    ∃ p : RelProtocol (BlockWord m k) (BlockWord m k) (Fin m × Fin k),
      SolvesRel (StrongComposeKW f g) p ∧
      p.depth ≤ pf.depth + pg.depth ∧ p.leaves ≤ pf.leaves * pg.leaves := by
  obtain ⟨φf, hφf, hdf, hlf⟩ := formula_of_kw_total f pf hf (solves_ext hf) ha1 ha0
  obtain ⟨φg, hφg, hdg, hlg⟩ := formula_of_kw_total g pg hg (solves_ext hg) hu1 hu0
  obtain ⟨hsol, hd, hl⟩ := strong_compose_formula_upper φf φg hφf hφg
  exact ⟨formulaStrongCompose φf φg, hsol,
    Nat.le_trans hd (Nat.add_le_add hdf hdg),
    Nat.le_trans hl (Nat.mul_le_mul hlf hlg)⟩

/-- SC2: Strict gap witness between standard `KW_{f ⋄ g}` and strong `KW_f ⊛ KW_g`
on `f = XOR_2`, `g = AND_2`: `X = ((1,1),(0,0))`, `Y = ((0,0),(0,1))`.
Coordinate `(1, 1)` separates `X` and `Y` in `ComposedKW` yet fails `StrongComposeKW`
because both inner blocks evaluate to `false` under `AND_2`. -/
theorem strong_vs_std_compose_gap_witness :
    let f : Word 2 → Bool := parity 2
    let g : Word 2 → Bool := andTwo
    let X : BlockWord 2 2 := fun i _ => i.val == 0
    let Y : BlockWord 2 2 := fun i j => i.val == 1 && j.val == 1
    let out : Fin 2 × Fin 2 := (⟨1, by decide⟩, ⟨1, by decide⟩)
    (ComposedKW f g).valid X Y ∧
    (StrongComposeKW f g).valid X Y ∧
    (ComposedKW f g).accepts X Y out ∧
    ¬ (StrongComposeKW f g).accepts X Y out := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · dsimp [ComposedKW, blockComposeFn, evalBlocks]; decide
  · dsimp [ComposedKW, blockComposeFn, evalBlocks]; decide
  · dsimp [StrongComposeKW, blockComposeFn, evalBlocks]; decide
  · dsimp [StrongComposeKW, blockComposeFn, evalBlocks]; decide
  · dsimp [ComposedKW]; decide
  · intro h
    have h1 : andTwo (fun _ => false) ≠ andTwo (fun j => true && (j.val == 1)) := by
      simpa [StrongComposeKW] using h.1
    exact h1 (by decide)

/-! ## 2. Leaf-Pair Decomposition & Fiber Algebra for SC3 -/

noncomputable section

def flipBit {n : Nat} (i : Fin n) (x : Word n) : Word n :=
  fun j => if j = i then !(x j) else x j

theorem flipBit_involutive {n : Nat} (i : Fin n) (x : Word n) :
    flipBit i (flipBit i x) = x := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [flipBit]
  · simp [flipBit, hj]

theorem flipBit_injective {n : Nat} (i : Fin n) : Function.Injective (flipBit i) :=
  fun x y h => by
    have hx := congrArg (flipBit i) h
    rwa [flipBit_involutive, flipBit_involutive] at hx

theorem eq_flipBit_of_hammingOne {n : Nat} {x y : Word n} {i : Fin n}
    (h : HammingOne x y i) : y = flipBit i x := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp only [flipBit, ↓reduceIte]
    cases hx : x j <;> cases hy : y j <;> simp_all [HammingOne]
  · simp [flipBit, hj, (h.2 j hj).symm]

theorem unique_coord_of_hammingOne {n : Nat} {x y : Word n} {i j : Fin n}
    (h : HammingOne x y i) (hne : x j ≠ y j) : j = i := by
  by_contra hji
  exact hne (h.2 j hji)

def onesFinset {n : Nat} (f : Word n → Bool) : Finset (Word n) :=
  Finset.univ.filter fun x => f x = true

def zerosFinset {n : Nat} (f : Word n → Bool) : Finset (Word n) :=
  Finset.univ.filter fun x => f x = false

def sideFinset {n : Nat} (g : Word n → Bool) (b : Bool) : Finset (Word n) :=
  Finset.univ.filter fun u => g u = b

def hammingOnePairs {n : Nat} (A B : Finset (Word n)) : Finset (Word n × Word n) :=
  (A ×ˢ B).filter fun z => wordDist z.1 z.2 = 1

theorem mem_hammingOnePairs {n : Nat} {A B : Finset (Word n)} {z : Word n × Word n} :
    z ∈ hammingOnePairs A B ↔ z.1 ∈ A ∧ z.2 ∈ B ∧ ∃ i : Fin n, HammingOne z.1 z.2 i := by
  simp only [hammingOnePairs, Finset.mem_filter, Finset.mem_product, wordDist_one_iff, and_assoc]

def relLeafPairs {α β γ : Type} [DecidableEq α] [DecidableEq β] :
    RelProtocol α β γ → Finset α → Finset β → List (Finset α × Finset β × γ)
  | .leaf out, A, B => [(A, B, out)]
  | .alice ask p0 p1, A, B =>
      relLeafPairs p0 (A.filter fun x => ask x = false) B ++
      relLeafPairs p1 (A.filter fun x => ask x = true) B
  | .bob ask p0 p1, A, B =>
      relLeafPairs p0 A (B.filter fun y => ask y = false) ++
      relLeafPairs p1 A (B.filter fun y => ask y = true)

theorem relLeafPairs_length {α β γ : Type} [DecidableEq α] [DecidableEq β]
    (p : RelProtocol α β γ) (A : Finset α) (B : Finset β) :
    (relLeafPairs p A B).length = p.leaves := by
  induction p generalizing A B with
  | leaf _ => rfl
  | alice _ p0 p1 h0 h1 | bob _ p0 p1 h0 h1 =>
    simp [relLeafPairs, RelProtocol.leaves, h0, h1]

theorem relLeafPairs_spec {α β γ : Type} [DecidableEq α] [DecidableEq β]
    (p : RelProtocol α β γ) (A : Finset α) (B : Finset β)
    {U : Finset α} {V : Finset β} {out : γ}
    (hmem : (U, V, out) ∈ relLeafPairs p A B) :
    U ⊆ A ∧ V ⊆ B ∧ ∀ x ∈ U, ∀ y ∈ V, p.run x y = out := by
  induction p generalizing A B with
  | leaf c =>
    simp only [relLeafPairs, List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    exact ⟨Finset.Subset.refl _, Finset.Subset.refl _, fun _ _ _ _ => rfl⟩
  | alice ask p0 p1 h0 h1 =>
    rcases List.mem_append.mp hmem with hl | hr
    · obtain ⟨hU, hV, hrun⟩ := h0 _ _ hl
      refine ⟨hU.trans (Finset.filter_subset ..), hV, fun x hx y hy => ?_⟩
      simpa [RelProtocol.run, (Finset.mem_filter.mp (hU hx)).2] using hrun x hx y hy
    · obtain ⟨hU, hV, hrun⟩ := h1 _ _ hr
      refine ⟨hU.trans (Finset.filter_subset ..), hV, fun x hx y hy => ?_⟩
      simpa [RelProtocol.run, (Finset.mem_filter.mp (hU hx)).2] using hrun x hx y hy
  | bob ask p0 p1 h0 h1 =>
    rcases List.mem_append.mp hmem with hl | hr
    · obtain ⟨hU, hV, hrun⟩ := h0 _ _ hl
      refine ⟨hU, hV.trans (Finset.filter_subset ..), fun x hx y hy => ?_⟩
      simpa [RelProtocol.run, (Finset.mem_filter.mp (hV hy)).2] using hrun x hx y hy
    · obtain ⟨hU, hV, hrun⟩ := h1 _ _ hr
      refine ⟨hU, hV.trans (Finset.filter_subset ..), fun x hx y hy => ?_⟩
      simpa [RelProtocol.run, (Finset.mem_filter.mp (hV hy)).2] using hrun x hx y hy

theorem finset_card_filter_bit {α : Type} [DecidableEq α] (S : Finset α) (ask : α → Bool) :
    (S.filter fun x => ask x = false).card + (S.filter fun x => ask x = true).card = S.card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext x
    cases h : ask x <;> simp [h]
  · exact Finset.disjoint_left.mpr fun x h0 h1 =>
      Bool.noConfusion ((Finset.mem_filter.mp h0).2.symm.trans (Finset.mem_filter.mp h1).2)

/-- Exact leaf-partition conservation on any sub-rectangle `S × T ⊆ A × B`. -/
theorem relLeafPairs_rect_conservation {α β γ : Type} [DecidableEq α] [DecidableEq β]
    (p : RelProtocol α β γ) (A : Finset α) (B : Finset β)
    (S : Finset α) (T : Finset β) (hS : S ⊆ A) (hT : T ⊆ B) :
    ((relLeafPairs p A B).map fun ℓ => ((ℓ.1 ∩ S).card : ℝ) * ((ℓ.2.1 ∩ T).card : ℝ)).sum =
      (S.card : ℝ) * (T.card : ℝ) := by
  induction p generalizing A B S T with
  | leaf _ =>
    simp only [relLeafPairs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [Finset.inter_eq_right.mpr hS, Finset.inter_eq_right.mpr hT]
  | alice ask p0 p1 h0 h1 =>
    let A0 := A.filter fun x => ask x = false
    let A1 := A.filter fun x => ask x = true
    let S0 := S.filter fun x => ask x = false
    let S1 := S.filter fun x => ask x = true
    have hS0 : S0 ⊆ A0 := Finset.filter_subset_filter _ hS
    have hS1 : S1 ⊆ A1 := Finset.filter_subset_filter _ hS
    have hmap0 : ∀ ℓ ∈ relLeafPairs p0 A0 B, ℓ.1 ∩ S = ℓ.1 ∩ S0 := by
      intro ℓ hℓ
      have hsub := (relLeafPairs_spec p0 A0 B hℓ).1
      ext x
      simp only [Finset.mem_inter, S0, Finset.mem_filter]
      exact ⟨fun ⟨hx1, hx2⟩ => ⟨hx1, hx2, (Finset.mem_filter.mp (hsub hx1)).2⟩,
             fun ⟨hx1, hx2, _⟩ => ⟨hx1, hx2⟩⟩
    have hmap1 : ∀ ℓ ∈ relLeafPairs p1 A1 B, ℓ.1 ∩ S = ℓ.1 ∩ S1 := by
      intro ℓ hℓ
      have hsub := (relLeafPairs_spec p1 A1 B hℓ).1
      ext x
      simp only [Finset.mem_inter, S1, Finset.mem_filter]
      exact ⟨fun ⟨hx1, hx2⟩ => ⟨hx1, hx2, (Finset.mem_filter.mp (hsub hx1)).2⟩,
             fun ⟨hx1, hx2, _⟩ => ⟨hx1, hx2⟩⟩
    have he0 : (relLeafPairs p0 A0 B).map (fun ℓ => ((ℓ.1 ∩ S).card : ℝ) * ((ℓ.2.1 ∩ T).card : ℝ)) =
        (relLeafPairs p0 A0 B).map (fun ℓ => ((ℓ.1 ∩ S0).card : ℝ) * ((ℓ.2.1 ∩ T).card : ℝ)) :=
      List.map_congr_left fun ℓ hℓ => by rw [hmap0 ℓ hℓ]
    have he1 : (relLeafPairs p1 A1 B).map (fun ℓ => ((ℓ.1 ∩ S).card : ℝ) * ((ℓ.2.1 ∩ T).card : ℝ)) =
        (relLeafPairs p1 A1 B).map (fun ℓ => ((ℓ.1 ∩ S1).card : ℝ) * ((ℓ.2.1 ∩ T).card : ℝ)) :=
      List.map_congr_left fun ℓ hℓ => by rw [hmap1 ℓ hℓ]
    simp only [relLeafPairs, List.map_append, List.sum_append]
    change ((relLeafPairs p0 A0 B).map _).sum + ((relLeafPairs p1 A1 B).map _).sum = _
    rw [he0, he1, h0 A0 B S0 T hS0 hT, h1 A1 B S1 T hS1 hT, ← add_mul]
    have hcard : (S0.card : ℝ) + (S1.card : ℝ) = (S.card : ℝ) := by
      exact_mod_cast finset_card_filter_bit S ask
    rw [hcard]
  | bob ask p0 p1 h0 h1 =>
    let B0 := B.filter fun y => ask y = false
    let B1 := B.filter fun y => ask y = true
    let T0 := T.filter fun y => ask y = false
    let T1 := T.filter fun y => ask y = true
    have hT0 : T0 ⊆ B0 := Finset.filter_subset_filter _ hT
    have hT1 : T1 ⊆ B1 := Finset.filter_subset_filter _ hT
    have hmap0 : ∀ ℓ ∈ relLeafPairs p0 A B0, ℓ.2.1 ∩ T = ℓ.2.1 ∩ T0 := by
      intro ℓ hℓ
      have hsub := (relLeafPairs_spec p0 A B0 hℓ).2.1
      ext y
      simp only [Finset.mem_inter, T0, Finset.mem_filter]
      exact ⟨fun ⟨hy1, hy2⟩ => ⟨hy1, hy2, (Finset.mem_filter.mp (hsub hy1)).2⟩,
             fun ⟨hy1, hy2, _⟩ => ⟨hy1, hy2⟩⟩
    have hmap1 : ∀ ℓ ∈ relLeafPairs p1 A B1, ℓ.2.1 ∩ T = ℓ.2.1 ∩ T1 := by
      intro ℓ hℓ
      have hsub := (relLeafPairs_spec p1 A B1 hℓ).2.1
      ext y
      simp only [Finset.mem_inter, T1, Finset.mem_filter]
      exact ⟨fun ⟨hy1, hy2⟩ => ⟨hy1, hy2, (Finset.mem_filter.mp (hsub hy1)).2⟩,
             fun ⟨hy1, hy2, _⟩ => ⟨hy1, hy2⟩⟩
    have he0 : (relLeafPairs p0 A B0).map (fun ℓ => ((ℓ.1 ∩ S).card : ℝ) * ((ℓ.2.1 ∩ T).card : ℝ)) =
        (relLeafPairs p0 A B0).map (fun ℓ => ((ℓ.1 ∩ S).card : ℝ) * ((ℓ.2.1 ∩ T0).card : ℝ)) :=
      List.map_congr_left fun ℓ hℓ => by rw [hmap0 ℓ hℓ]
    have he1 : (relLeafPairs p1 A B1).map (fun ℓ => ((ℓ.1 ∩ S).card : ℝ) * ((ℓ.2.1 ∩ T).card : ℝ)) =
        (relLeafPairs p1 A B1).map (fun ℓ => ((ℓ.1 ∩ S).card : ℝ) * ((ℓ.2.1 ∩ T1).card : ℝ)) :=
      List.map_congr_left fun ℓ hℓ => by rw [hmap1 ℓ hℓ]
    simp only [relLeafPairs, List.map_append, List.sum_append]
    change ((relLeafPairs p0 A B0).map _).sum + ((relLeafPairs p1 A B1).map _).sum = _
    rw [he0, he1, h0 A B0 S T0 hS hT0, h1 A B1 S T1 hS hT1, ← mul_add]
    have hcard : (T0.card : ℝ) + (T1.card : ℝ) = (T.card : ℝ) := by
      exact_mod_cast finset_card_filter_bit T ask
    rw [hcard]

theorem relLeafPairs_mapInput_map {α α' β β' γ : Type}
    [DecidableEq α] [DecidableEq α'] [DecidableEq β] [DecidableEq β']
    (fa : α' → α) (fb : β' → β) (p : RelProtocol α β γ)
    (A' : Finset α') (B' : Finset β') (A : Finset α) (B : Finset β)
    (hA : ∀ x ∈ A', fa x ∈ A) (hB : ∀ y ∈ B', fb y ∈ B) :
    relLeafPairs (p.mapInput fa fb) A' B' =
      (relLeafPairs p A B).map fun ℓ =>
        (A'.filter fun x => fa x ∈ ℓ.1, B'.filter fun y => fb y ∈ ℓ.2.1, ℓ.2.2) := by
  induction p generalizing A' B' A B with
  | leaf out =>
    simp only [RelProtocol.mapInput, relLeafPairs, List.map_cons, List.map_nil]
    congr 1
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · ext x; simp only [Finset.mem_filter]; exact ⟨fun h => ⟨h, hA x h⟩, fun h => h.1⟩
    · ext y; simp only [Finset.mem_filter]; exact ⟨fun h => ⟨h, hB y h⟩, fun h => h.1⟩
  | alice ask p0 p1 h0 h1 =>
    simp only [RelProtocol.mapInput, relLeafPairs, List.map_append]
    have hA0 : ∀ x ∈ A'.filter (fun x => ask (fa x) = false), fa x ∈ A.filter (fun x => ask x = false) := by
      intro x hx
      obtain ⟨hxA, hax⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hA x hxA, hax⟩
    have hA1 : ∀ x ∈ A'.filter (fun x => ask (fa x) = true), fa x ∈ A.filter (fun x => ask x = true) := by
      intro x hx
      obtain ⟨hxA, hax⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hA x hxA, hax⟩
    rw [h0 _ B' _ B hA0 hB, h1 _ B' _ B hA1 hB]
    congr 1
    · refine List.map_congr_left fun ℓ hℓ => ?_
      have hsub := (relLeafPairs_spec p0 _ B hℓ).1
      refine Prod.ext ?_ rfl
      ext x
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨⟨hx, _⟩, hm⟩ => ⟨hx, hm⟩,
             fun ⟨hx, hm⟩ => ⟨⟨hx, (Finset.mem_filter.mp (hsub hm)).2⟩, hm⟩⟩
    · refine List.map_congr_left fun ℓ hℓ => ?_
      have hsub := (relLeafPairs_spec p1 _ B hℓ).1
      refine Prod.ext ?_ rfl
      ext x
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨⟨hx, _⟩, hm⟩ => ⟨hx, hm⟩,
             fun ⟨hx, hm⟩ => ⟨⟨hx, (Finset.mem_filter.mp (hsub hm)).2⟩, hm⟩⟩
  | bob ask p0 p1 h0 h1 =>
    simp only [RelProtocol.mapInput, relLeafPairs, List.map_append]
    have hB0 : ∀ y ∈ B'.filter (fun y => ask (fb y) = false), fb y ∈ B.filter (fun y => ask y = false) := by
      intro y hy
      obtain ⟨hyB, hby⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr ⟨hB y hyB, hby⟩
    have hB1 : ∀ y ∈ B'.filter (fun y => ask (fb y) = true), fb y ∈ B.filter (fun y => ask y = true) := by
      intro y hy
      obtain ⟨hyB, hby⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr ⟨hB y hyB, hby⟩
    rw [h0 A' _ A _ hA hB0, h1 A' _ A _ hA hB1]
    congr 1
    · refine List.map_congr_left fun ℓ hℓ => ?_
      have hsub := (relLeafPairs_spec p0 A _ hℓ).2.1
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      ext y
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨⟨hy, _⟩, hm⟩ => ⟨hy, hm⟩,
             fun ⟨hy, hm⟩ => ⟨⟨hy, (Finset.mem_filter.mp (hsub hm)).2⟩, hm⟩⟩
    · refine List.map_congr_left fun ℓ hℓ => ?_
      have hsub := (relLeafPairs_spec p1 A _ hℓ).2.1
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      ext y
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨⟨hy, _⟩, hm⟩ => ⟨hy, hm⟩,
             fun ⟨hy, hm⟩ => ⟨⟨hy, (Finset.mem_filter.mp (hsub hm)).2⟩, hm⟩⟩

theorem relLeafPairs_mapOutput_map {α β γ γ' : Type} [DecidableEq α] [DecidableEq β]
    (g : γ → γ') (p : RelProtocol α β γ) (A : Finset α) (B : Finset β) :
    relLeafPairs (p.mapOutput g) A B =
      (relLeafPairs p A B).map fun ℓ => (ℓ.1, ℓ.2.1, g ℓ.2.2) := by
  induction p generalizing A B with
  | leaf _ => rfl
  | alice _ p0 p1 h0 h1 | bob _ p0 p1 h0 h1 =>
    simp [RelProtocol.mapOutput, relLeafPairs, List.map_append, h0, h1]

def RelProtocol.swapSides {α β γ : Type} : RelProtocol α β γ → RelProtocol β α γ
  | .leaf out => .leaf out
  | .alice ask p0 p1 => .bob ask p0.swapSides p1.swapSides
  | .bob ask p0 p1 => .alice ask p0.swapSides p1.swapSides

theorem RelProtocol.run_swapSides {α β γ : Type} (p : RelProtocol α β γ) (x : β) (y : α) :
    p.swapSides.run x y = p.run y x := by
  induction p with
  | leaf _ => rfl
  | alice _ _ _ h0 h1 | bob _ _ _ h0 h1 =>
    simp only [RelProtocol.swapSides, RelProtocol.run]
    split <;> assumption

theorem relLeafPairs_swapSides {α β γ : Type} [DecidableEq α] [DecidableEq β]
    (p : RelProtocol α β γ) (A : Finset β) (B : Finset α) :
    relLeafPairs p.swapSides A B =
      (relLeafPairs p B A).map fun ℓ => (ℓ.2.1, ℓ.1, ℓ.2.2) := by
  induction p generalizing A B with
  | leaf _ => rfl
  | alice _ p0 p1 h0 h1 | bob _ p0 p1 h0 h1 =>
    simp [RelProtocol.swapSides, relLeafPairs, List.map_append, h0, h1]

/-! ## 3. Square-Root Leaf Potential `kappaHalf` & Khrapchenko Domination -/

/-- The `κ_{1/2}` leaf potential of a `KW_g` protocol `q`:
`∑_{ℓ ∈ leaves(q)} √(|U_ℓ| * |V_ℓ| / (|g⁻¹(1)| * |g⁻¹(0)|))`. -/
def kappaHalf {k : Nat} (g : Word k → Bool)
    (q : RelProtocol (Word k) (Word k) (Fin k)) : ℝ :=
  ((relLeafPairs q (onesFinset g) (zerosFinset g)).map fun ℓ =>
    Real.sqrt (((ℓ.1.card : ℝ) * (ℓ.2.1.card : ℝ)) /
      (((onesFinset g).card : ℝ) * ((zerosFinset g).card : ℝ)))).sum

theorem kappaHalf_eq_swap {k : Nat} (g : Word k → Bool)
    (q : RelProtocol (Word k) (Word k) (Fin k)) :
    kappaHalf g q.swapSides =
      ((relLeafPairs q (zerosFinset g) (onesFinset g)).map fun ℓ =>
        Real.sqrt (((ℓ.1.card : ℝ) * (ℓ.2.1.card : ℝ)) /
          (((onesFinset g).card : ℝ) * ((zerosFinset g).card : ℝ)))).sum := by
  unfold kappaHalf
  rw [relLeafPairs_swapSides, List.map_map]
  congr 1
  refine List.map_congr_left fun ℓ _ => ?_
  dsimp [Function.comp]
  rw [mul_comm (ℓ.2.1.card : ℝ) (ℓ.1.card : ℝ)]

theorem hammingOnePairs_leaf_bound {k : Nat} (U V : Finset (Word k)) (i : Fin k)
    (hdiff : ∀ u ∈ U, ∀ v ∈ V, u i ≠ v i) :
    ((hammingOnePairs U V).card : ℝ) ≤ Real.sqrt ((U.card : ℝ) * (V.card : ℝ)) := by
  have hleU : (hammingOnePairs U V).card ≤ U.card := by
    refine Finset.card_le_card_of_injOn Prod.fst (fun z hz => (mem_hammingOnePairs.mp hz).1) ?_
    intro z1 hz1 z2 hz2 heq
    obtain ⟨hu1, hv1, ⟨j1, hj1⟩⟩ := mem_hammingOnePairs.mp hz1
    obtain ⟨hu2, hv2, ⟨j2, hj2⟩⟩ := mem_hammingOnePairs.mp hz2
    have hi1 : i = j1 := unique_coord_of_hammingOne hj1 (hdiff z1.1 hu1 z1.2 hv1)
    have hi2 : i = j2 := unique_coord_of_hammingOne hj2 (hdiff z2.1 hu2 z2.2 hv2)
    subst hi1; subst hi2
    have h1 := eq_flipBit_of_hammingOne hj1
    have h2 := eq_flipBit_of_hammingOne hj2
    exact Prod.ext heq (by rw [h1, h2, heq])
  have hleV : (hammingOnePairs U V).card ≤ V.card := by
    refine Finset.card_le_card_of_injOn Prod.snd (fun z hz => (mem_hammingOnePairs.mp hz).2.1) ?_
    intro z1 hz1 z2 hz2 heq
    obtain ⟨hu1, hv1, ⟨j1, hj1⟩⟩ := mem_hammingOnePairs.mp hz1
    obtain ⟨hu2, hv2, ⟨j2, hj2⟩⟩ := mem_hammingOnePairs.mp hz2
    have hi1 : i = j1 := unique_coord_of_hammingOne hj1 (hdiff z1.1 hu1 z1.2 hv1)
    have hi2 : i = j2 := unique_coord_of_hammingOne hj2 (hdiff z2.1 hu2 z2.2 hv2)
    subst hi1; subst hi2
    have h1 := eq_flipBit_of_hammingOne hj1
    have h2 := eq_flipBit_of_hammingOne hj2
    have hx : z1.1 = z2.1 := flipBit_injective i (by rw [← h1, ← h2, heq])
    exact Prod.ext hx heq
  have hleUr : ((hammingOnePairs U V).card : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast hleU
  have hleVr : ((hammingOnePairs U V).card : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast hleV
  have hsq : ((hammingOnePairs U V).card : ℝ) ^ 2 ≤ (U.card : ℝ) * (V.card : ℝ) := by
    rw [sq]
    exact mul_le_mul hleUr hleVr (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  exact Real.le_sqrt_of_sq_le hsq

theorem hammingOnePairs_sum_leaves {k : Nat} (q : RelProtocol (Word k) (Word k) (Fin k))
    (A B : Finset (Word k)) :
    ((relLeafPairs q A B).map fun ℓ => ((hammingOnePairs ℓ.1 ℓ.2.1).card : ℝ)).sum =
      ((hammingOnePairs A B).card : ℝ) := by
  induction q generalizing A B with
  | leaf _ => simp [relLeafPairs]
  | alice ask p0 p1 h0 h1 =>
    simp only [relLeafPairs, List.map_append, List.sum_append, h0, h1]
    have hnat : (hammingOnePairs (A.filter fun x => ask x = false) B).card +
        (hammingOnePairs (A.filter fun x => ask x = true) B).card = (hammingOnePairs A B).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext ⟨x, y⟩
        cases ha : ask x <;> simp [hammingOnePairs, ha]
      · refine Finset.disjoint_left.mpr fun ⟨x, y⟩ h1 h2 => ?_
        have b1 := (Finset.mem_filter.mp (mem_hammingOnePairs.mp h1).1).2
        have b2 := (Finset.mem_filter.mp (mem_hammingOnePairs.mp h2).1).2
        exact Bool.noConfusion (b1.symm.trans b2)
    exact_mod_cast hnat
  | bob ask p0 p1 h0 h1 =>
    simp only [relLeafPairs, List.map_append, List.sum_append, h0, h1]
    have hnat : (hammingOnePairs A (B.filter fun y => ask y = false)).card +
        (hammingOnePairs A (B.filter fun y => ask y = true)).card = (hammingOnePairs A B).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext ⟨x, y⟩
        cases hb : ask y <;> simp [hammingOnePairs, hb]
      · refine Finset.disjoint_left.mpr fun ⟨x, y⟩ h1 h2 => ?_
        have b1 := (Finset.mem_filter.mp (mem_hammingOnePairs.mp h1).2.1).2
        have b2 := (Finset.mem_filter.mp (mem_hammingOnePairs.mp h2).2.1).2
        exact Bool.noConfusion (b1.symm.trans b2)
    exact_mod_cast hnat

/-- Every protocol `q` solving `kwRel g` has `√(Khrap(g)) ≤ kappaHalf g q`. -/
theorem sqrt_khrap_le_kappaHalf {k : Nat} (g : Word k → Bool)
    (q : RelProtocol (Word k) (Word k) (Fin k)) (hq : SolvesRel (kwRel g) q) :
    ((hammingOnePairs (onesFinset g) (zerosFinset g)).card : ℝ) /
      Real.sqrt (((onesFinset g).card : ℝ) * ((zerosFinset g).card : ℝ)) ≤ kappaHalf g q := by
  let G := onesFinset g
  let H := zerosFinset g
  let D := Real.sqrt ((G.card : ℝ) * (H.card : ℝ))
  have hDnonneg : 0 ≤ D := Real.sqrt_nonneg _
  have hsum : ((hammingOnePairs G H).card : ℝ) ≤
      ((relLeafPairs q G H).map fun ℓ => Real.sqrt ((ℓ.1.card : ℝ) * (ℓ.2.1.card : ℝ))).sum := by
    rw [← hammingOnePairs_sum_leaves q G H]
    exact List.sum_le_sum fun ℓ hℓ => by
      obtain ⟨hU, hV, hrun⟩ := relLeafPairs_spec q G H hℓ
      exact hammingOnePairs_leaf_bound ℓ.1 ℓ.2.1 ℓ.2.2 fun u hu v hv => by
        have hu' := (Finset.mem_filter.mp (hU hu)).2
        have hv' := (Finset.mem_filter.mp (hV hv)).2
        simpa [hrun u hu v hv] using hq u v ⟨hu', hv'⟩
  unfold kappaHalf
  have hdiv : ((relLeafPairs q G H).map fun ℓ =>
      Real.sqrt (((ℓ.1.card : ℝ) * (ℓ.2.1.card : ℝ)) / ((G.card : ℝ) * (H.card : ℝ)))).sum =
      ((relLeafPairs q G H).map fun ℓ => Real.sqrt ((ℓ.1.card : ℝ) * (ℓ.2.1.card : ℝ))).sum / D := by
    have hmap : ∀ ℓ ∈ relLeafPairs q G H,
        Real.sqrt (((ℓ.1.card : ℝ) * (ℓ.2.1.card : ℝ)) / ((G.card : ℝ) * (H.card : ℝ))) =
        Real.sqrt ((ℓ.1.card : ℝ) * (ℓ.2.1.card : ℝ)) / D := fun ℓ _ =>
      Real.sqrt_div (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _
    rw [List.map_congr_left hmap]
    clear hmap hsum
    induction (relLeafPairs q G H) with
    | nil => simp
    | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, add_div]
  rw [hdiv]
  exact div_le_div_of_nonneg_right hsum hDnonneg

/-! ## 4. Cauchy–Schwarz Helpers & Fiber Decomposition -/

theorem finset_sum_sqrt_le {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ x ∈ s, 0 ≤ f x) :
    (∑ x ∈ s, Real.sqrt (f x)) ≤ Real.sqrt ((s.card : ℝ) * ∑ x ∈ s, f x) := by
  apply Real.le_sqrt_of_sq_le
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun x => Real.sqrt (f x))
  have hsq : ∑ x ∈ s, Real.sqrt (f x) ^ 2 = ∑ x ∈ s, f x :=
    Finset.sum_congr rfl fun x hx => Real.sq_sqrt (hf x hx)
  simpa [hsq] using hcs

theorem list_sum_sqrt_le (xs : List ℝ) (hxs : ∀ x ∈ xs, 0 ≤ x) :
    (xs.map Real.sqrt).sum ^ 2 ≤ (xs.length : ℝ) * xs.sum := by
  have hidx : (xs.map Real.sqrt).sum = ∑ i : Fin xs.length, Real.sqrt (xs[i]) := by
    rw [Fin.sum_univ_def]
    have hfin : (List.finRange xs.length).map (fun i => Real.sqrt xs[i]) = xs.map Real.sqrt := by
      refine List.ext_getElem (by simp) fun n h1 h2 => by simp
    exact congrArg List.sum hfin.symm
  have hsum : xs.sum = ∑ i : Fin xs.length, xs[i] := by
    rw [Fin.sum_univ_def]
    have hfin : (List.finRange xs.length).map (fun i => xs[i]) = xs := by
      refine List.ext_getElem (by simp) fun n h1 h2 => by simp
    exact congrArg List.sum hfin.symm
  rw [hidx, hsum]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin xs.length))
    (fun _ => (1 : ℝ)) (fun i => Real.sqrt xs[i])
  have hsq : ∑ i : Fin xs.length, Real.sqrt xs[i] ^ 2 = ∑ i : Fin xs.length, xs[i] :=
    Finset.sum_congr rfl fun i _ => Real.sq_sqrt (hxs xs[i] (List.getElem_mem _))
  rw [hsq] at hcs
  simpa using hcs

def fiberFinset {m k : Nat} (g : Word k → Bool) (a : Word m) : Finset (BlockWord m k) :=
  Finset.univ.filter fun X => ∀ j : Fin m, g (X j) = a j

def offFiber {m k : Nat} (g : Word k → Bool) (a : Word m) (j : Fin m) : Finset (BlockWord m k) :=
  Finset.univ.filter fun Z => (∀ r : Fin m, r ≠ j → g (Z r) = a r) ∧ Z j = (fun _ => false)

def updateBlock {m k : Nat} (Z : BlockWord m k) (j : Fin m) (u : Word k) : BlockWord m k :=
  fun r => if r = j then u else Z r

theorem fiberFinset_card_nonempty {m k : Nat} (g : Word k → Bool) (a : Word m)
    (h1 : (onesFinset g).Nonempty) (h0 : (zerosFinset g).Nonempty) :
    0 < (fiberFinset g a).card := by
  obtain ⟨u1, hu1⟩ := h1
  obtain ⟨u0, hu0⟩ := h0
  have h1' : g u1 = true := (Finset.mem_filter.mp hu1).2
  have h0' : g u0 = false := (Finset.mem_filter.mp hu0).2
  refine Finset.card_pos.mpr ⟨fun j => if a j then u1 else u0, ?_⟩
  simp only [fiberFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  intro j
  cases ha : a j <;> simp [h1', h0']

theorem offFiber_card_mul_side {m k : Nat} (g : Word k → Bool) (a : Word m) (j : Fin m) :
    (fiberFinset g a).card = (offFiber g a j).card * (sideFinset g (a j)).card := by
  rw [← Finset.card_product]
  refine Finset.card_bij (fun X _ => (updateBlock X j (fun _ => false), X j)) ?_ ?_ ?_
  · intro X hX
    have hgX := (Finset.mem_filter.mp hX).2
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · simp only [offFiber, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun r hr => by simp [updateBlock, hr, hgX r], by simp [updateBlock]⟩
    · simp [sideFinset, hgX j]
  · intro X1 _ X2 _ heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    funext r
    by_cases hr : r = j
    · subst hr; exact h2
    · have := congrFun h1 r
      simpa [updateBlock, hr] using this
  · intro ⟨Z, u⟩ hZu
    obtain ⟨hZ, hu⟩ := Finset.mem_product.mp hZu
    obtain ⟨hZoff, hZj⟩ := (Finset.mem_filter.mp hZ).2
    have hgu := (Finset.mem_filter.mp hu).2
    refine ⟨updateBlock Z j u, ?_, ?_⟩
    · simp only [fiberFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      intro r
      by_cases hr : r = j
      · subst hr; simp [updateBlock, hgu]
      · simp [updateBlock, hr, hZoff r hr]
    · refine Prod.ext ?_ (by simp [updateBlock])
      funext r
      by_cases hr : r = j
      · subst hr; simp only [updateBlock, ↓reduceIte]; exact hZj.symm
      · simp [updateBlock, hr]

theorem card_inter_fiber_sum_offFiber {m k : Nat} (g : Word k → Bool) (a : Word m) (j : Fin m)
    (U : Finset (BlockWord m k)) :
    (U ∩ fiberFinset g a).card =
      ∑ Z ∈ offFiber g a j, ((sideFinset g (a j)).filter fun u => updateBlock Z j u ∈ U).card := by
  let P : Finset (BlockWord m k × Word k) :=
    ((offFiber g a j) ×ˢ (sideFinset g (a j))).filter fun p => updateBlock p.1 j p.2 ∈ U
  have h1 : (U ∩ fiberFinset g a).card = P.card := by
    refine Finset.card_bij (fun X _ => (updateBlock X j (fun _ => false), X j)) ?_ ?_ ?_
    · intro X hX
      obtain ⟨hXU, hXF⟩ := Finset.mem_inter.mp hX
      have hgX := (Finset.mem_filter.mp hXF).2
      have hrec : updateBlock (updateBlock X j (fun _ => false)) j (X j) = X := by
        funext r; by_cases hr : r = j <;> simp [updateBlock, hr]
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, by simpa [hrec] using hXU⟩
      · simp only [offFiber, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun r hr => by simp [updateBlock, hr, hgX r], by simp [updateBlock]⟩
      · simp [sideFinset, hgX j]
    · intro X1 _ X2 _ heq
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      funext r
      by_cases hr : r = j
      · subst hr; exact h2
      · have := congrFun h1 r
        simpa [updateBlock, hr] using this
    · intro ⟨Z, u⟩ hZu
      obtain ⟨hprod, hmemU⟩ := Finset.mem_filter.mp hZu
      obtain ⟨hZ, hu⟩ := Finset.mem_product.mp hprod
      obtain ⟨hZoff, hZj⟩ := (Finset.mem_filter.mp hZ).2
      have hgu := (Finset.mem_filter.mp hu).2
      refine ⟨updateBlock Z j u, Finset.mem_inter.mpr ⟨hmemU, ?_⟩, ?_⟩
      · simp only [fiberFinset, Finset.mem_filter, Finset.mem_univ, true_and]
        intro r
        by_cases hr : r = j
        · subst hr; simp [updateBlock, hgu]
        · simp [updateBlock, hr, hZoff r hr]
      · refine Prod.ext ?_ (by simp [updateBlock])
        funext r
        by_cases hr : r = j
        · subst hr; simp only [updateBlock, ↓reduceIte]; exact hZj.symm
        · simp [updateBlock, hr]
  rw [h1]
  have h2 : P = (offFiber g a j).biUnion fun Z =>
      ((sideFinset g (a j)).filter fun u => updateBlock Z j u ∈ U).map
        ⟨fun u => (Z, u), fun _ _ h => (Prod.mk.inj h).2⟩ := by
    ext ⟨Z, u⟩
    simp [P, and_assoc]
  rw [h2, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun Z _ => Finset.card_map _
  · intro Z1 _ Z2 _ hne
    refine Finset.disjoint_left.mpr fun ⟨Z, u⟩ h1 h2 => ?_
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Prod.mk.injEq] at h1 h2
    obtain ⟨_, _, rfl, _⟩ := h1
    obtain ⟨_, _, hEq, _⟩ := h2
    exact hne hEq.symm

/-! ## 5. SC3: Unconditional Fiber-Normalized Multiplicative Lower Bound -/

/-- **SC3 Main Theorem (Meir / CKM Fiber-Normalized Strong Composition Lower Bound):**
For EVERY non-constant `f : Word m → Bool` and EVERY non-constant `g : Word k → Bool`
(without any `BalancedWitness` restriction!), if `κ ≥ 0` bounds `kappaHalf g q` from below
for every protocol `q` solving `kwRel g`, then every protocol `p` solving `StrongComposeKW f g`
satisfies:
`|E_1(f)|^2 * κ^2 ≤ p.leaves * |f⁻¹(1)| * |f⁻¹(0)|`. -/
theorem strong_compose_kappa_lower_bound {m k : Nat}
    (f : Word m → Bool) (g : Word k → Bool)
    (hg1 : (onesFinset g).Nonempty) (hg0 : (zerosFinset g).Nonempty)
    {κ : ℝ} (hκnonneg : 0 ≤ κ)
    (hκ : ∀ q : RelProtocol (Word k) (Word k) (Fin k), SolvesRel (kwRel g) q → κ ≤ kappaHalf g q)
    (p : RelProtocol (BlockWord m k) (BlockWord m k) (Fin m × Fin k))
    (hp : SolvesRel (StrongComposeKW f g) p) :
    ((hammingOnePairs (onesFinset f) (zerosFinset f)).card : ℝ) ^ 2 * κ ^ 2 ≤
      (p.leaves : ℝ) * ((onesFinset f).card : ℝ) * ((zerosFinset f).card : ℝ) := by
  let Af := onesFinset f
  let Bf := zerosFinset f
  let G := onesFinset g
  let H := zerosFinset g
  let Xdom : Finset (BlockWord m k) := Finset.univ.filter fun X => blockComposeFn f g X = true
  let Ydom : Finset (BlockWord m k) := Finset.univ.filter fun Y => blockComposeFn f g Y = false
  let L := relLeafPairs p Xdom Ydom
  have hGpos : (0 : ℝ) < (G.card : ℝ) := by exact_mod_cast hg1.card_pos
  have hHpos : (0 : ℝ) < (H.card : ℝ) := by exact_mod_cast hg0.card_pos
  have hGHpos : (0 : ℝ) < (G.card : ℝ) * (H.card : ℝ) := mul_pos hGpos hHpos
  let α : (Finset (BlockWord m k) × Finset (BlockWord m k) × (Fin m × Fin k)) → Word m → ℝ :=
    fun ℓ a => ((ℓ.1 ∩ fiberFinset g a).card : ℝ) / ((fiberFinset g a).card : ℝ)
  let β : (Finset (BlockWord m k) × Finset (BlockWord m k) × (Fin m × Fin k)) → Word m → ℝ :=
    fun ℓ b => ((ℓ.2.1 ∩ fiberFinset g b).card : ℝ) / ((fiberFinset g b).card : ℝ)
  -- Step 1 & 2: For every Hamming-1 outer edge (a, b), κ ≤ ∑_ℓ √(α_ℓ(a) * β_ℓ(b)).
  have hedge : ∀ z ∈ hammingOnePairs Af Bf,
      κ ≤ (L.map fun ℓ => Real.sqrt (α ℓ z.1 * β ℓ z.2)).sum := by
    intro ⟨a, b⟩ hz
    obtain ⟨haAf, hbBf, ⟨j, hj⟩⟩ := mem_hammingOnePairs.mp hz
    have hfa : f a = true := (Finset.mem_filter.mp haAf).2
    have hfb : f b = false := (Finset.mem_filter.mp hbBf).2
    let ZA := offFiber g a j
    let ZB := offFiber g b j
    have hFapos : 0 < (fiberFinset g a).card := fiberFinset_card_nonempty g a hg1 hg0
    have hFbpos : 0 < (fiberFinset g b).card := fiberFinset_card_nonempty g b hg1 hg0
    have hZApos : (0 : ℝ) < (ZA.card : ℝ) := by
      have hm := offFiber_card_mul_side g a j
      have : 0 < ZA.card := by
        by_contra h0
        have h0' : ZA.card = 0 := Nat.eq_zero_of_not_pos h0
        rw [h0', zero_mul] at hm
        omega
      exact_mod_cast this
    have hZBpos : (0 : ℝ) < (ZB.card : ℝ) := by
      have hm := offFiber_card_mul_side g b j
      have : 0 < ZB.card := by
        by_contra h0
        have h0' : ZB.card = 0 := Nat.eq_zero_of_not_pos h0
        rw [h0', zero_mul] at hm
        omega
      exact_mod_cast this
    have hZprodPos : (0 : ℝ) < ((ZA ×ˢ ZB).card : ℝ) := by
      rw [Finset.card_product, Nat.cast_mul]
      exact mul_pos hZApos hZBpos
    -- Side product equals |G| * |H| since a j ≠ b j.
    have hSideProd : ((sideFinset g (a j)).card : ℝ) * ((sideFinset g (b j)).card : ℝ) =
        (G.card : ℝ) * (H.card : ℝ) := by
      cases haj : a j <;> cases hbj : b j
      · exact absurd (haj.trans hbj.symm) hj.1
      · simp [sideFinset, G, H, onesFinset, zerosFinset, mul_comm]
      · simp [sideFinset, G, H, onesFinset, zerosFinset]
      · exact absurd (haj.trans hbj.symm) hj.1
    -- For every pair (zA, zB) ∈ ZA × ZB, slicing p yields a valid KW_g (or swapped) protocol.
    have hslice : ∀ w ∈ ZA ×ˢ ZB,
        κ ≤ (L.map fun ℓ =>
          Real.sqrt ((((sideFinset g (a j)).filter fun u => updateBlock w.1 j u ∈ ℓ.1).card : ℝ) *
                     (((sideFinset g (b j)).filter fun v => updateBlock w.2 j v ∈ ℓ.2.1).card : ℝ) /
                     ((G.card : ℝ) * (H.card : ℝ)))).sum := by
      intro ⟨zA, zB⟩ hw
      obtain ⟨hzA, hzB⟩ := Finset.mem_product.mp hw
      obtain ⟨hzAoff, _⟩ := (Finset.mem_filter.mp hzA).2
      obtain ⟨hzBoff, _⟩ := (Finset.mem_filter.mp hzB).2
      let qRaw : RelProtocol (Word k) (Word k) (Fin k) :=
        (p.mapInput (updateBlock zA j) (updateBlock zB j)).mapOutput Prod.snd
      have hEvalA : ∀ u ∈ sideFinset g (a j), evalBlocks g (updateBlock zA j u) = a := by
        intro u hu
        have hgu := (Finset.mem_filter.mp hu).2
        funext r
        by_cases hr : r = j
        · subst hr; simp [evalBlocks, updateBlock, hgu]
        · simp [evalBlocks, updateBlock, hr, hzAoff r hr]
      have hEvalB : ∀ v ∈ sideFinset g (b j), evalBlocks g (updateBlock zB j v) = b := by
        intro v hv
        have hgv := (Finset.mem_filter.mp hv).2
        funext r
        by_cases hr : r = j
        · subst hr; simp [evalBlocks, updateBlock, hgv]
        · simp [evalBlocks, updateBlock, hr, hzBoff r hr]
      have hMemX : ∀ u ∈ sideFinset g (a j), updateBlock zA j u ∈ Xdom := by
        intro u hu
        simp [Xdom, blockComposeFn, hEvalA u hu, hfa]
      have hMemY : ∀ v ∈ sideFinset g (b j), updateBlock zB j v ∈ Ydom := by
        intro v hv
        simp [Ydom, blockComposeFn, hEvalB v hv, hfb]
      have hOutDiff : ∀ u ∈ sideFinset g (a j), ∀ v ∈ sideFinset g (b j),
          u (qRaw.run u v) ≠ v (qRaw.run u v) := by
        intro u hu v hv
        have hval : (StrongComposeKW f g).valid (updateBlock zA j u) (updateBlock zB j v) :=
          ⟨by simp [blockComposeFn, hEvalA u hu, hfa], by simp [blockComposeFn, hEvalB v hv, hfb]⟩
        obtain ⟨hgb, hbit⟩ := hp (updateBlock zA j u) (updateBlock zB j v) hval
        set out := p.run (updateBlock zA j u) (updateBlock zB j v)
        have hga : g (updateBlock zA j u out.1) = a out.1 := congrFun (hEvalA u hu) out.1
        have hgb' : g (updateBlock zB j v out.1) = b out.1 := congrFun (hEvalB v hv) out.1
        rw [hga, hgb'] at hgb
        have hout1 : out.1 = j := unique_coord_of_hammingOne hj hgb
        have hrun : qRaw.run u v = out.2 := by
          simp [qRaw, RelProtocol.run_mapOutput, RelProtocol.run_mapInput, out]
        rw [hrun]
        simpa [hout1, updateBlock] using hbit
      have hleavesEq :
          ((relLeafPairs qRaw (sideFinset g (a j)) (sideFinset g (b j))).map fun ℓ =>
            Real.sqrt (((ℓ.1.card : ℝ) * (ℓ.2.1.card : ℝ)) / ((G.card : ℝ) * (H.card : ℝ)))).sum =
          (L.map fun ℓ =>
            Real.sqrt ((((sideFinset g (a j)).filter fun u => updateBlock zA j u ∈ ℓ.1).card : ℝ) *
                       (((sideFinset g (b j)).filter fun v => updateBlock zB j v ∈ ℓ.2.1).card : ℝ) /
                       ((G.card : ℝ) * (H.card : ℝ)))).sum := by
        simp only [qRaw, relLeafPairs_mapOutput_map,
          relLeafPairs_mapInput_map (updateBlock zA j) (updateBlock zB j) p
            (sideFinset g (a j)) (sideFinset g (b j)) Xdom Ydom hMemX hMemY,
          List.map_map]
        rfl
      rw [← hleavesEq]
      cases haj : a j <;> cases hbj : b j
      · exact absurd (haj.trans hbj.symm) hj.1
      · have hsol : SolvesRel (kwRel g) qRaw.swapSides := by
          intro x y ⟨hx, hy⟩
          rw [RelProtocol.run_swapSides]
          have hx' : x ∈ sideFinset g (b j) := by simp [sideFinset, hbj, hx]
          have hy' : y ∈ sideFinset g (a j) := by simp [sideFinset, haj, hy]
          exact fun heq => hOutDiff y hy' x hx' heq.symm
        have hbound := hκ qRaw.swapSides hsol
        rw [kappaHalf_eq_swap] at hbound
        simpa [sideFinset, onesFinset, zerosFinset, haj, hbj] using hbound
      · have hsol : SolvesRel (kwRel g) qRaw := by
          intro x y ⟨hx, hy⟩
          exact hOutDiff x (by simp [sideFinset, haj, hx]) y (by simp [sideFinset, hbj, hy])
        simpa [kappaHalf, sideFinset, onesFinset, zerosFinset, haj, hbj] using hκ qRaw hsol
      · exact absurd (haj.trans hbj.symm) hj.1
    -- Sum hslice over all w ∈ ZA × ZB, swap sums, apply Cauchy-Schwarz on √.
    have hsumSlice : ((ZA ×ˢ ZB).card : ℝ) * κ ≤
        ∑ w ∈ ZA ×ˢ ZB, (L.map fun ℓ =>
          Real.sqrt ((((sideFinset g (a j)).filter fun u => updateBlock w.1 j u ∈ ℓ.1).card : ℝ) *
                     (((sideFinset g (b j)).filter fun v => updateBlock w.2 j v ∈ ℓ.2.1).card : ℝ) /
                     ((G.card : ℝ) * (H.card : ℝ)))).sum := by
      calc
        ((ZA ×ˢ ZB).card : ℝ) * κ = ∑ _w ∈ ZA ×ˢ ZB, κ := by simp
        _ ≤ _ := Finset.sum_le_sum hslice
    have hswap : ∀ (ls : List (Finset (BlockWord m k) × Finset (BlockWord m k) × (Fin m × Fin k)))
        (gfn : (Finset (BlockWord m k) × Finset (BlockWord m k) × (Fin m × Fin k)) →
          (BlockWord m k × BlockWord m k) → ℝ),
        (∑ w ∈ ZA ×ˢ ZB, (ls.map fun ℓ => gfn ℓ w).sum) =
          (ls.map fun ℓ => ∑ w ∈ ZA ×ˢ ZB, gfn ℓ w).sum := by
      intro ls gfn
      induction ls with
      | nil => simp
      | cons hd tl ih => simp [Finset.sum_add_distrib, ih]
    have hswapEq := hswap L (fun ℓ w =>
      Real.sqrt ((((sideFinset g (a j)).filter fun u => updateBlock w.1 j u ∈ ℓ.1).card : ℝ) *
                 (((sideFinset g (b j)).filter fun v => updateBlock w.2 j v ∈ ℓ.2.1).card : ℝ) /
                 ((G.card : ℝ) * (H.card : ℝ))))
    rw [hswapEq] at hsumSlice
    have hterm : ∀ ℓ ∈ L,
        (∑ w ∈ ZA ×ˢ ZB,
          Real.sqrt ((((sideFinset g (a j)).filter fun u => updateBlock w.1 j u ∈ ℓ.1).card : ℝ) *
                     (((sideFinset g (b j)).filter fun v => updateBlock w.2 j v ∈ ℓ.2.1).card : ℝ) /
                     ((G.card : ℝ) * (H.card : ℝ)))) ≤
        ((ZA ×ˢ ZB).card : ℝ) * Real.sqrt (α ℓ a * β ℓ b) := by
      intro ℓ _
      have hcs := finset_sum_sqrt_le (ZA ×ˢ ZB)
        (fun w => ((((sideFinset g (a j)).filter fun u => updateBlock w.1 j u ∈ ℓ.1).card : ℝ) *
                   (((sideFinset g (b j)).filter fun v => updateBlock w.2 j v ∈ ℓ.2.1).card : ℝ)) /
                  ((G.card : ℝ) * (H.card : ℝ)))
        (fun _ _ => div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hGHpos.le)
      refine hcs.trans ?_
      have hinner :
          (∑ w ∈ ZA ×ˢ ZB,
            ((((sideFinset g (a j)).filter fun u => updateBlock w.1 j u ∈ ℓ.1).card : ℝ) *
             (((sideFinset g (b j)).filter fun v => updateBlock w.2 j v ∈ ℓ.2.1).card : ℝ)) /
            ((G.card : ℝ) * (H.card : ℝ))) =
          ((ZA ×ˢ ZB).card : ℝ) * (α ℓ a * β ℓ b) := by
        rw [← Finset.sum_div, Finset.sum_product]
        have hfact : (∑ x ∈ ZA, ∑ y ∈ ZB,
            (((sideFinset g (a j)).filter fun u => updateBlock (x, y).1 j u ∈ ℓ.1).card : ℝ) *
            (((sideFinset g (b j)).filter fun v => updateBlock (x, y).2 j v ∈ ℓ.2.1).card : ℝ)) =
            (∑ x ∈ ZA, (((sideFinset g (a j)).filter fun u => updateBlock x j u ∈ ℓ.1).card : ℝ)) *
            (∑ y ∈ ZB, (((sideFinset g (b j)).filter fun v => updateBlock y j v ∈ ℓ.2.1).card : ℝ)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => by dsimp only; rw [Finset.mul_sum]
        rw [hfact]
        have hsumA : (∑ zA ∈ ZA, (((sideFinset g (a j)).filter fun u => updateBlock zA j u ∈ ℓ.1).card : ℝ)) =
            ((ℓ.1 ∩ fiberFinset g a).card : ℝ) := by
          exact_mod_cast (card_inter_fiber_sum_offFiber g a j ℓ.1).symm
        have hsumB : (∑ zB ∈ ZB, (((sideFinset g (b j)).filter fun v => updateBlock zB j v ∈ ℓ.2.1).card : ℝ)) =
            ((ℓ.2.1 ∩ fiberFinset g b).card : ℝ) := by
          exact_mod_cast (card_inter_fiber_sum_offFiber g b j ℓ.2.1).symm
        rw [hsumA, hsumB]
        have hFa : ((fiberFinset g a).card : ℝ) = (ZA.card : ℝ) * ((sideFinset g (a j)).card : ℝ) := by
          exact_mod_cast offFiber_card_mul_side g a j
        have hFb : ((fiberFinset g b).card : ℝ) = (ZB.card : ℝ) * ((sideFinset g (b j)).card : ℝ) := by
          exact_mod_cast offFiber_card_mul_side g b j
        have hFa0 : ((fiberFinset g a).card : ℝ) ≠ 0 := by exact_mod_cast hFapos.ne'
        have hFb0 : ((fiberFinset g b).card : ℝ) ≠ 0 := by exact_mod_cast hFbpos.ne'
        simp only [α, β, Finset.card_product, Nat.cast_mul]
        rw [← hSideProd]
        have hSpos : ((sideFinset g (a j)).card : ℝ) * ((sideFinset g (b j)).card : ℝ) ≠ 0 := by
          rw [hSideProd]; exact hGHpos.ne'
        field_simp [hFa0, hFb0, hSpos]
        rw [div_eq_iff hSpos, hFa, hFb]
        ring
      rw [hinner, ← mul_assoc, Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)),
        Real.sqrt_mul_self (Nat.cast_nonneg _)]
    have htotal : ((ZA ×ˢ ZB).card : ℝ) * κ ≤
        ((ZA ×ˢ ZB).card : ℝ) * (L.map fun ℓ => Real.sqrt (α ℓ a * β ℓ b)).sum := by
      refine hsumSlice.trans ?_
      have hle := List.sum_le_sum hterm
      have hfactor : ∀ (ls : List (Finset (BlockWord m k) × Finset (BlockWord m k) × (Fin m × Fin k)))
          (c : ℝ) (fn : _ → ℝ),
          (ls.map fun ℓ => c * fn ℓ).sum = c * (ls.map fn).sum := by
        intro ls c fn
        induction ls with
        | nil => simp
        | cons hd tl ih => simp [ih, mul_add]
      rwa [hfactor] at hle
    exact le_of_mul_le_mul_left htotal hZprodPos
  -- Step 3: Sum over all Hamming-1 outer edges (a, b) ∈ hammingOnePairs Af Bf.
  have hStep3 : ((hammingOnePairs Af Bf).card : ℝ) * κ ≤
      (L.map fun ℓ => ∑ z ∈ hammingOnePairs Af Bf, Real.sqrt (α ℓ z.1 * β ℓ z.2)).sum := by
    have hsumE : ((hammingOnePairs Af Bf).card : ℝ) * κ ≤
        ∑ z ∈ hammingOnePairs Af Bf, (L.map fun ℓ => Real.sqrt (α ℓ z.1 * β ℓ z.2)).sum := by
      calc
        ((hammingOnePairs Af Bf).card : ℝ) * κ = ∑ _z ∈ hammingOnePairs Af Bf, κ := by simp
        _ ≤ _ := Finset.sum_le_sum hedge
    have hswap : ∀ (ls : List (Finset (BlockWord m k) × Finset (BlockWord m k) × (Fin m × Fin k))),
        (∑ z ∈ hammingOnePairs Af Bf, (ls.map fun ℓ => Real.sqrt (α ℓ z.1 * β ℓ z.2)).sum) =
          (ls.map fun ℓ => ∑ z ∈ hammingOnePairs Af Bf, Real.sqrt (α ℓ z.1 * β ℓ z.2)).sum := by
      intro ls
      induction ls with
      | nil => simp
      | cons hd tl ih => simp [Finset.sum_add_distrib, ih]
    rwa [hswap] at hsumE
  -- Step 4: At each leaf ℓ with output (j_ℓ, i_ℓ), active Hamming-1 edges form a matching b = flipBit j_ℓ a.
  let Atilde : (Finset (BlockWord m k) × Finset (BlockWord m k) × (Fin m × Fin k)) → ℝ :=
    fun ℓ => ∑ a ∈ Af, α ℓ a
  let Btilde : (Finset (BlockWord m k) × Finset (BlockWord m k) × (Fin m × Fin k)) → ℝ :=
    fun ℓ => ∑ b ∈ Bf, β ℓ b
  have hStep4 : ∀ ℓ ∈ L,
      (∑ z ∈ hammingOnePairs Af Bf, Real.sqrt (α ℓ z.1 * β ℓ z.2)) ≤
        Real.sqrt (Atilde ℓ * Btilde ℓ) := by
    intro ℓ hℓ
    obtain ⟨hU, hV, hrun⟩ := relLeafPairs_spec p Xdom Ydom hℓ
    let jℓ := ℓ.2.2.1
    let activeA : Finset (Word m) := Af.filter fun a => flipBit jℓ a ∈ Bf
    have hleMatch : (∑ z ∈ hammingOnePairs Af Bf, Real.sqrt (α ℓ z.1 * β ℓ z.2)) ≤
        ∑ a ∈ activeA, Real.sqrt (α ℓ a) * Real.sqrt (β ℓ (flipBit jℓ a)) := by
      let S := (hammingOnePairs Af Bf).filter fun z => z.2 = flipBit jℓ z.1
      have hSsum : (∑ z ∈ hammingOnePairs Af Bf, Real.sqrt (α ℓ z.1 * β ℓ z.2)) =
          ∑ z ∈ S, Real.sqrt (α ℓ z.1 * β ℓ z.2) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun z hz => ?_
        by_cases h : z.2 = flipBit jℓ z.1
        · simp [h]
        · have hzero : α ℓ z.1 * β ℓ z.2 = 0 := by
            by_contra hnz
            have ha0 : (ℓ.1 ∩ fiberFinset g z.1).card ≠ 0 := by
              intro hc; apply hnz; simp [α, hc]
            have hb0 : (ℓ.2.1 ∩ fiberFinset g z.2).card ≠ 0 := by
              intro hc; apply hnz; simp [β, hc]
            obtain ⟨X, hX⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero ha0)
            obtain ⟨Y, hY⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hb0)
            obtain ⟨hXU, hXFa⟩ := Finset.mem_inter.mp hX
            obtain ⟨hYV, hYFb⟩ := Finset.mem_inter.mp hY
            have hval : (StrongComposeKW f g).valid X Y :=
              ⟨(Finset.mem_filter.mp (hU hXU)).2, (Finset.mem_filter.mp (hV hYV)).2⟩
            have hacc := (hp X Y hval).1
            rw [hrun X hXU Y hYV] at hacc
            have hga : g (X jℓ) = z.1 jℓ := (Finset.mem_filter.mp hXFa).2 jℓ
            have hgb : g (Y jℓ) = z.2 jℓ := (Finset.mem_filter.mp hYFb).2 jℓ
            rw [hga, hgb] at hacc
            obtain ⟨_, _, ⟨j, hj⟩⟩ := mem_hammingOnePairs.mp hz
            have heqj : jℓ = j := unique_coord_of_hammingOne hj hacc
            subst heqj
            exact h (eq_flipBit_of_hammingOne hj)
          simp [h, hzero]
      rw [hSsum]
      have hbij : (∑ z ∈ S, Real.sqrt (α ℓ z.1 * β ℓ z.2)) =
          ∑ a ∈ activeA, Real.sqrt (α ℓ a) * Real.sqrt (β ℓ (flipBit jℓ a)) := by
        refine Finset.sum_nbij Prod.fst ?_ ?_ ?_ ?_
        · intro ⟨a, b⟩ hz
          obtain ⟨hH, hbf⟩ := Finset.mem_filter.mp hz
          obtain ⟨ha, hb, _⟩ := mem_hammingOnePairs.mp hH
          exact Finset.mem_filter.mpr ⟨ha, hbf ▸ hb⟩
        · intro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 heq
          dsimp at heq
          have hb1 := (Finset.mem_filter.mp h1).2
          have hb2 := (Finset.mem_filter.mp h2).2
          exact Prod.ext heq (by rw [hb1, hb2, heq])
        · intro a ha
          obtain ⟨haAf, hflipB⟩ := Finset.mem_filter.mp ha
          refine ⟨(a, flipBit jℓ a), ?_, rfl⟩
          refine Finset.mem_filter.mpr ⟨mem_hammingOnePairs.mpr ⟨haAf, hflipB, ?_⟩, rfl⟩
          refine ⟨jℓ, ?_, fun r hr => by simp [flipBit, hr]⟩
          simp only [flipBit, ↓reduceIte]
          cases a jℓ <;> decide
        · intro ⟨a, b⟩ hz
          have hbf : b = flipBit jℓ a := (Finset.mem_filter.mp hz).2
          dsimp
          rw [hbf, Real.sqrt_mul (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
      exact hbij.le
    refine hleMatch.trans ?_
    apply Real.le_sqrt_of_sq_le
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq activeA
      (fun a => Real.sqrt (α ℓ a)) (fun a => Real.sqrt (β ℓ (flipBit jℓ a)))
    have hsqA : ∑ a ∈ activeA, Real.sqrt (α ℓ a) ^ 2 ≤ Atilde ℓ := by
      have hrew : ∑ a ∈ activeA, Real.sqrt (α ℓ a) ^ 2 = ∑ a ∈ activeA, α ℓ a :=
        Finset.sum_congr rfl fun a _ => Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      rw [hrew]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..)
        (fun a _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    have hsqB : ∑ a ∈ activeA, Real.sqrt (β ℓ (flipBit jℓ a)) ^ 2 ≤ Btilde ℓ := by
      have hrew : ∑ a ∈ activeA, Real.sqrt (β ℓ (flipBit jℓ a)) ^ 2 = ∑ a ∈ activeA, β ℓ (flipBit jℓ a) :=
        Finset.sum_congr rfl fun a _ => Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      rw [hrew]
      have himg : ∑ a ∈ activeA, β ℓ (flipBit jℓ a) = ∑ b ∈ activeA.image (flipBit jℓ), β ℓ b :=
        (Finset.sum_image (fun x _ y _ h => flipBit_injective jℓ h)).symm
      rw [himg]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_
        (fun b _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      intro b hb
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
      exact (Finset.mem_filter.mp ha).2
    exact hcs.trans (mul_le_mul hsqA hsqB
      (Finset.sum_nonneg fun a _ => sq_nonneg _)
      (Finset.sum_nonneg fun a _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
  -- Step 5: Exact fiber conservation ∑_ℓ (Atilde ℓ * Btilde ℓ) = |Af| * |Bf|.
  have hStep5 : (L.map fun ℓ => Atilde ℓ * Btilde ℓ).sum = (Af.card : ℝ) * (Bf.card : ℝ) := by
    have hpair : ∀ a ∈ Af, ∀ b ∈ Bf, (L.map fun ℓ => α ℓ a * β ℓ b).sum = 1 := by
      intro a ha b hb
      have hFaSub : fiberFinset g a ⊆ Xdom := by
        intro X hX
        have hgX := (Finset.mem_filter.mp hX).2
        have hfa : f a = true := (Finset.mem_filter.mp ha).2
        have hev : evalBlocks g X = a := funext hgX
        simp [Xdom, blockComposeFn, hev, hfa]
      have hFbSub : fiberFinset g b ⊆ Ydom := by
        intro Y hY
        have hgY := (Finset.mem_filter.mp hY).2
        have hfb : f b = false := (Finset.mem_filter.mp hb).2
        have hev : evalBlocks g Y = b := funext hgY
        simp [Ydom, blockComposeFn, hev, hfb]
      have hcons := relLeafPairs_rect_conservation p Xdom Ydom
        (fiberFinset g a) (fiberFinset g b) hFaSub hFbSub
      have hFa0 : ((fiberFinset g a).card : ℝ) ≠ 0 := by
        exact_mod_cast (fiberFinset_card_nonempty g a hg1 hg0).ne'
      have hFb0 : ((fiberFinset g b).card : ℝ) ≠ 0 := by
        exact_mod_cast (fiberFinset_card_nonempty g b hg1 hg0).ne'
      have hmap : ∀ ℓ ∈ L, α ℓ a * β ℓ b =
          (((ℓ.1 ∩ fiberFinset g a).card : ℝ) * ((ℓ.2.1 ∩ fiberFinset g b).card : ℝ)) /
          (((fiberFinset g a).card : ℝ) * ((fiberFinset g b).card : ℝ)) := by
        intro ℓ _; simp only [α, β]; ring
      rw [List.map_congr_left hmap]
      have hdivList : ∀ (ls : List (Finset (BlockWord m k) × Finset (BlockWord m k) × (Fin m × Fin k)))
          (fn : _ → ℝ) (d : ℝ), (ls.map fun ℓ => fn ℓ / d).sum = (ls.map fn).sum / d := by
        intro ls fn d
        induction ls with
        | nil => simp
        | cons hd tl ih => simp [ih, add_div]
      rw [hdivList, hcons]
      exact div_self (mul_ne_zero hFa0 hFb0)
    have hexpand : ∀ ℓ ∈ L, Atilde ℓ * Btilde ℓ = ∑ z ∈ Af ×ˢ Bf, α ℓ z.1 * β ℓ z.2 := by
      intro ℓ _
      simp only [Atilde, Btilde, Finset.sum_mul_sum, Finset.sum_product]
    rw [List.map_congr_left hexpand]
    have hswap : ∀ (ls : List (Finset (BlockWord m k) × Finset (BlockWord m k) × (Fin m × Fin k))),
        (ls.map fun ℓ => ∑ z ∈ Af ×ˢ Bf, α ℓ z.1 * β ℓ z.2).sum =
          ∑ z ∈ Af ×ˢ Bf, (ls.map fun ℓ => α ℓ z.1 * β ℓ z.2).sum := by
      intro ls
      induction ls with
      | nil => simp
      | cons hd tl ih => simp [Finset.sum_add_distrib, ih]
    rw [hswap]
    have hones : ∑ z ∈ Af ×ˢ Bf, (L.map fun ℓ => α ℓ z.1 * β ℓ z.2).sum =
        ∑ _z ∈ Af ×ˢ Bf, (1 : ℝ) :=
      Finset.sum_congr rfl fun z hz => hpair z.1 (Finset.mem_product.mp hz).1 z.2 (Finset.mem_product.mp hz).2
    rw [hones, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_product, Nat.cast_mul]
  -- Step 6: Cauchy-Schwarz across all leaves ℓ ∈ L and square!
  have hStep4Sum : ((hammingOnePairs Af Bf).card : ℝ) * κ ≤
      (L.map fun ℓ => Real.sqrt (Atilde ℓ * Btilde ℓ)).sum :=
    hStep3.trans (List.sum_le_sum hStep4)
  have hLnonneg : ∀ x ∈ L.map (fun ℓ => Atilde ℓ * Btilde ℓ), 0 ≤ x := by
    intro x hx
    obtain ⟨ℓ, _, rfl⟩ := List.mem_map.mp hx
    exact mul_nonneg
      (Finset.sum_nonneg fun a _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun b _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hcsL := list_sum_sqrt_le (L.map fun ℓ => Atilde ℓ * Btilde ℓ) hLnonneg
  rw [List.map_map, List.length_map, relLeafPairs_length, hStep5] at hcsL
  have hnonnegLHS : 0 ≤ ((hammingOnePairs Af Bf).card : ℝ) * κ :=
    mul_nonneg (Nat.cast_nonneg _) hκnonneg
  have hsq : (((hammingOnePairs Af Bf).card : ℝ) * κ) ^ 2 ≤
      ((L.map fun ℓ => Real.sqrt (Atilde ℓ * Btilde ℓ)).sum) ^ 2 :=
    pow_le_pow_left₀ hnonnegLHS hStep4Sum 2
  have hfinal := hsq.trans (by simpa [Function.comp] using hcsL)
  rw [mul_pow] at hfinal
  linarith

/-- **SC3 Unconditional Khrapchenko Product for Strong Composition** (NO `BalancedWitness`!):
for EVERY `f : Word m → Bool` and EVERY non-constant `g : Word k → Bool`,
`|E_1(f)|^2 * |E_1(g)|^2 ≤ p.leaves * |f⁻¹(1)| * |f⁻¹(0)| * |g⁻¹(1)| * |g⁻¹(0)|`. -/
theorem strong_compose_unconditional_khrap_product {m k : Nat}
    (f : Word m → Bool) (g : Word k → Bool)
    (hg1 : (onesFinset g).Nonempty) (hg0 : (zerosFinset g).Nonempty)
    (p : RelProtocol (BlockWord m k) (BlockWord m k) (Fin m × Fin k))
    (hp : SolvesRel (StrongComposeKW f g) p) :
    ((hammingOnePairs (onesFinset f) (zerosFinset f)).card : ℝ) ^ 2 *
    ((hammingOnePairs (onesFinset g) (zerosFinset g)).card : ℝ) ^ 2 ≤
      (p.leaves : ℝ) *
      ((onesFinset f).card : ℝ) * ((zerosFinset f).card : ℝ) *
      ((onesFinset g).card : ℝ) * ((zerosFinset g).card : ℝ) := by
  let κ : ℝ := ((hammingOnePairs (onesFinset g) (zerosFinset g)).card : ℝ) /
    Real.sqrt (((onesFinset g).card : ℝ) * ((zerosFinset g).card : ℝ))
  have hGHpos : (0 : ℝ) < ((onesFinset g).card : ℝ) * ((zerosFinset g).card : ℝ) :=
    mul_pos (by exact_mod_cast hg1.card_pos) (by exact_mod_cast hg0.card_pos)
  have hbound := strong_compose_kappa_lower_bound f g hg1 hg0
    (div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
    (fun q hq => sqrt_khrap_le_kappaHalf g q hq) p hp
  have hκsq : κ ^ 2 = ((hammingOnePairs (onesFinset g) (zerosFinset g)).card : ℝ) ^ 2 /
      (((onesFinset g).card : ℝ) * ((zerosFinset g).card : ℝ)) := by
    simp only [κ, div_pow, Real.sq_sqrt hGHpos.le]
  rw [hκsq] at hbound
  have hmul := mul_le_mul_of_nonneg_right hbound hGHpos.le
  have hcancel : ((hammingOnePairs (onesFinset f) (zerosFinset f)).card : ℝ) ^ 2 *
      (((hammingOnePairs (onesFinset g) (zerosFinset g)).card : ℝ) ^ 2 /
        (((onesFinset g).card : ℝ) * ((zerosFinset g).card : ℝ))) *
      (((onesFinset g).card : ℝ) * ((zerosFinset g).card : ℝ)) =
      ((hammingOnePairs (onesFinset f) (zerosFinset f)).card : ℝ) ^ 2 *
      ((hammingOnePairs (onesFinset g) (zerosFinset g)).card : ℝ) ^ 2 := by
    field_simp [hGHpos.ne']
  rw [hcancel] at hmul
  linarith

/-- Concrete payoff breaking CB4's `unbalanced_xor_and_khrap_gap`:
on unbalanced `XOR_2 ⊛ AND_2`, full-set standard Khrapchenko dropped to `64 / 15` (`< 5`),
whereas `strong_compose_unconditional_khrap_product` yields `16 / 3 ≤ p.leaves` (`6 ≤ p.leaves`
and `3 ≤ p.depth`). -/
theorem strong_compose_xor_and_breaks_cb4_gap
    (p : RelProtocol (BlockWord 2 2) (BlockWord 2 2) (Fin 2 × Fin 2))
    (hp : SolvesRel (StrongComposeKW (parity 2) andTwo) p) :
    (16 : ℝ) / 3 ≤ (p.leaves : ℝ) ∧ 6 ≤ p.leaves ∧ 3 ≤ p.depth := by
  have hg1 : (onesFinset andTwo).Nonempty :=
    ⟨fun _ => true, by decide⟩
  have hg0 : (zerosFinset andTwo).Nonempty :=
    ⟨fun _ => false, by decide⟩
  have hprod := strong_compose_unconditional_khrap_product (parity 2) andTwo hg1 hg0 p hp
  have hEf : (hammingOnePairs (onesFinset (parity 2)) (zerosFinset (parity 2))).card = 4 := by decide
  have hEg : (hammingOnePairs (onesFinset andTwo) (zerosFinset andTwo)).card = 2 := by decide
  have hAf : (onesFinset (parity 2)).card = 2 := by decide
  have hBf : (zerosFinset (parity 2)).card = 2 := by decide
  have hAg : (onesFinset andTwo).card = 1 := by decide
  have hBg : (zerosFinset andTwo).card = 3 := by decide
  rw [hEf, hEg, hAf, hBf, hAg, hBg] at hprod
  norm_num at hprod
  have hreal : (16 : ℝ) / 3 ≤ (p.leaves : ℝ) := by linarith
  have hnat : 6 ≤ p.leaves := by
    by_contra hlt
    have h5 : (p.leaves : ℝ) ≤ 5 := by exact_mod_cast Nat.le_of_lt_succ (Nat.lt_of_not_ge hlt)
    linarith
  have hdepth : 3 ≤ p.depth := by
    by_contra hlt
    have h2 : p.depth ≤ 2 := Nat.le_of_lt_succ (Nat.lt_of_not_ge hlt)
    have hpow := Nat.le_trans p.leaves_le_pow_depth (Nat.pow_le_pow_right (by decide : 0 < 2) h2)
    omega
  exact ⟨hreal, hnat, hdepth⟩

/-! ## 6. SC4: Sharp Quadratic Ceiling `kappaHalf g (trivKWProtocol k) ≤ k` -/

/-- Coordinate-by-coordinate protocol inspecting bits `t, t+1, ..., k-1` sequentially,
stopping as soon as `x t ≠ y t`. -/
def trivKWFrom {k : Nat} (hk : 1 ≤ k) : (rem : Nat) → RelProtocol (Word k) (Word k) (Fin k)
  | 0 => .leaf ⟨0, hk⟩
  | rem + 1 =>
      if h : k - (rem + 1) < k then
        let idx : Fin k := ⟨k - (rem + 1), h⟩
        .alice (fun x => x idx)
          (.bob (fun y => y idx) (trivKWFrom hk rem) (.leaf idx))
          (.bob (fun y => y idx) (.leaf idx) (trivKWFrom hk rem))
      else
        .leaf ⟨0, hk⟩

def trivKWProtocol (k : Nat) (hk : 1 ≤ k) : RelProtocol (Word k) (Word k) (Fin k) :=
  trivKWFrom hk k

theorem trivKWFrom_run_diff {k : Nat} (hk : 1 ≤ k) (rem : Nat) (hrem : rem ≤ k)
    (x y : Word k) (hdiff : ∃ i : Fin k, k - rem ≤ i.val ∧ x i ≠ y i) :
    x ((trivKWFrom hk rem).run x y) ≠ y ((trivKWFrom hk rem).run x y) := by
  induction rem with
  | zero =>
    obtain ⟨i, hi, _⟩ := hdiff
    omega
  | succ rem ih =>
    have hlt : k - (rem + 1) < k := by omega
    let idx : Fin k := ⟨k - (rem + 1), hlt⟩
    simp only [trivKWFrom, dif_pos hlt, RelProtocol.run]
    cases hx : x idx <;> cases hy : y idx
    · apply ih (by omega)
      obtain ⟨i, hi, hne⟩ := hdiff
      refine ⟨i, ?_, hne⟩
      have hneq : i.val ≠ k - (rem + 1) := by
        intro heq
        have hiidx : i = idx := Fin.eq_of_val_eq heq
        subst hiidx
        exact hne (hx.trans hy.symm)
      omega
    · simp [idx, hx, hy]
    · simp [idx, hx, hy]
    · apply ih (by omega)
      obtain ⟨i, hi, hne⟩ := hdiff
      refine ⟨i, ?_, hne⟩
      have hneq : i.val ≠ k - (rem + 1) := by
        intro heq
        have hiidx : i = idx := Fin.eq_of_val_eq heq
        subst hiidx
        exact hne (hx.trans hy.symm)
      omega

theorem sqrt_add_sqrt_le_sqrt_mul {a0 a1 b0 b1 : ℝ}
    (ha0 : 0 ≤ a0) (ha1 : 0 ≤ a1) (hb0 : 0 ≤ b0) (hb1 : 0 ≤ b1) :
    Real.sqrt (a0 * b0) + Real.sqrt (a1 * b1) ≤ Real.sqrt ((a0 + a1) * (b0 + b1)) := by
  apply Real.le_sqrt_of_sq_le
  have hcross : 2 * (Real.sqrt (a0 * b0) * Real.sqrt (a1 * b1)) ≤ a0 * b1 + a1 * b0 := by
    have hsq : 0 ≤ (Real.sqrt (a0 * b1) - Real.sqrt (a1 * b0)) ^ 2 := sq_nonneg _
    have h1 : Real.sqrt (a0 * b1) ^ 2 = a0 * b1 := Real.sq_sqrt (mul_nonneg ha0 hb1)
    have h2 : Real.sqrt (a1 * b0) ^ 2 = a1 * b0 := Real.sq_sqrt (mul_nonneg ha1 hb0)
    have hprod : Real.sqrt (a0 * b0) * Real.sqrt (a1 * b1) =
        Real.sqrt (a0 * b1) * Real.sqrt (a1 * b0) := by
      rw [← Real.sqrt_mul (mul_nonneg ha0 hb0), ← Real.sqrt_mul (mul_nonneg ha0 hb1)]
      congr 1; ring
    nlinarith
  have h1 : Real.sqrt (a0 * b0) ^ 2 = a0 * b0 := Real.sq_sqrt (mul_nonneg ha0 hb0)
  have h2 : Real.sqrt (a1 * b1) ^ 2 = a1 * b1 := Real.sq_sqrt (mul_nonneg ha1 hb1)
  nlinarith

theorem trivKWFrom_sqrt_sum_le {k : Nat} (hk : 1 ≤ k) (rem : Nat) (hrem : rem ≤ k)
    (A B : Finset (Word k))
    (hdisj : ∀ x ∈ A, ∀ y ∈ B, ∃ i : Fin k, k - rem ≤ i.val ∧ x i ≠ y i) :
    ((relLeafPairs (trivKWFrom hk rem) A B).map fun ℓ =>
      Real.sqrt ((ℓ.1.card : ℝ) * (ℓ.2.1.card : ℝ))).sum ≤
      (rem : ℝ) * Real.sqrt ((A.card : ℝ) * (B.card : ℝ)) := by
  induction rem generalizing A B with
  | zero =>
    have hempty : A.card = 0 ∨ B.card = 0 := by
      by_cases hA : A.Nonempty
      · right
        obtain ⟨x, hx⟩ := hA
        refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun y hy => ?_)
        obtain ⟨i, hi, _⟩ := hdisj x hx y hy
        omega
      · left; exact Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hA)
    simp only [trivKWFrom, relLeafPairs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, Nat.cast_zero, zero_mul]
    rcases hempty with hA0 | hB0
    · simp [hA0]
    · simp [hB0]
  | succ rem ih =>
    have hlt : k - (rem + 1) < k := by omega
    let idx : Fin k := ⟨k - (rem + 1), hlt⟩
    let A0 := A.filter fun x => x idx = false
    let A1 := A.filter fun x => x idx = true
    let B0 := B.filter fun y => y idx = false
    let B1 := B.filter fun y => y idx = true
    have hAcard : (A0.card : ℝ) + (A1.card : ℝ) = (A.card : ℝ) := by
      exact_mod_cast finset_card_filter_bit A (fun x => x idx)
    have hBcard : (B0.card : ℝ) + (B1.card : ℝ) = (B.card : ℝ) := by
      exact_mod_cast finset_card_filter_bit B (fun y => y idx)
    have hd0 : ∀ x ∈ A0, ∀ y ∈ B0, ∃ i : Fin k, k - rem ≤ i.val ∧ x i ≠ y i := by
      intro x hx y hy
      obtain ⟨hxA, hx0⟩ := Finset.mem_filter.mp hx
      obtain ⟨hyB, hy0⟩ := Finset.mem_filter.mp hy
      obtain ⟨i, hi, hne⟩ := hdisj x hxA y hyB
      refine ⟨i, ?_, hne⟩
      have hneq : i.val ≠ k - (rem + 1) := by
        intro heq
        have hiidx : i = idx := Fin.eq_of_val_eq heq
        subst hiidx
        exact hne (hx0.trans hy0.symm)
      omega
    have hd1 : ∀ x ∈ A1, ∀ y ∈ B1, ∃ i : Fin k, k - rem ≤ i.val ∧ x i ≠ y i := by
      intro x hx y hy
      obtain ⟨hxA, hx1⟩ := Finset.mem_filter.mp hx
      obtain ⟨hyB, hy1⟩ := Finset.mem_filter.mp hy
      obtain ⟨i, hi, hne⟩ := hdisj x hxA y hyB
      refine ⟨i, ?_, hne⟩
      have hneq : i.val ≠ k - (rem + 1) := by
        intro heq
        have hiidx : i = idx := Fin.eq_of_val_eq heq
        subst hiidx
        exact hne (hx1.trans hy1.symm)
      omega
    have h0 := ih (by omega) A0 B0 hd0
    have h1 := ih (by omega) A1 B1 hd1
    have hcross : Real.sqrt ((A0.card : ℝ) * (B1.card : ℝ)) +
        Real.sqrt ((A1.card : ℝ) * (B0.card : ℝ)) ≤
        Real.sqrt ((A.card : ℝ) * (B.card : ℝ)) := by
      have h := sqrt_add_sqrt_le_sqrt_mul
        (Nat.cast_nonneg A0.card) (Nat.cast_nonneg A1.card)
        (Nat.cast_nonneg B1.card) (Nat.cast_nonneg B0.card)
      rwa [hAcard, add_comm (B1.card : ℝ), hBcard] at h
    have hdiag : Real.sqrt ((A0.card : ℝ) * (B0.card : ℝ)) +
        Real.sqrt ((A1.card : ℝ) * (B1.card : ℝ)) ≤
        Real.sqrt ((A.card : ℝ) * (B.card : ℝ)) := by
      have h := sqrt_add_sqrt_le_sqrt_mul
        (Nat.cast_nonneg A0.card) (Nat.cast_nonneg A1.card)
        (Nat.cast_nonneg B0.card) (Nat.cast_nonneg B1.card)
      rwa [hAcard, hBcard] at h
    simp only [trivKWFrom, dif_pos hlt, relLeafPairs, List.map_append, List.sum_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    push_cast
    have hremNonneg : (0 : ℝ) ≤ (rem : ℝ) := Nat.cast_nonneg rem
    have hrec : (rem : ℝ) * Real.sqrt ((A0.card : ℝ) * (B0.card : ℝ)) +
        (rem : ℝ) * Real.sqrt ((A1.card : ℝ) * (B1.card : ℝ)) ≤
        (rem : ℝ) * Real.sqrt ((A.card : ℝ) * (B.card : ℝ)) := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left hdiag hremNonneg
    linarith

/-- **SC4 (Sharp Quadratic Ceiling of `kappaHalf`):** For EVERY `k ≥ 1` and EVERY Boolean
function `g : Word k → Bool`, the trivial coordinate-by-coordinate protocol solves `kwRel g`
and satisfies `kappaHalf g (trivKWProtocol k hk) ≤ k`. -/
theorem kappaHalf_triv_le_k {k : Nat} (hk : 1 ≤ k) (g : Word k → Bool) :
    SolvesRel (kwRel g) (trivKWProtocol k hk) ∧ kappaHalf g (trivKWProtocol k hk) ≤ (k : ℝ) := by
  have hdisj : ∀ x ∈ onesFinset g, ∀ y ∈ zerosFinset g, ∃ i : Fin k, k - k ≤ i.val ∧ x i ≠ y i := by
    intro x hx y hy
    have hne : x ≠ y := by
      intro heq
      have hx' := (Finset.mem_filter.mp hx).2
      have hy' := (Finset.mem_filter.mp hy).2
      rw [heq] at hx'
      exact Bool.noConfusion (hx'.symm.trans hy')
    have hex : ∃ i : Fin k, x i ≠ y i := by
      by_contra hall
      exact hne (funext fun i => Classical.byContradiction fun h => hall ⟨i, h⟩)
    obtain ⟨i, hi⟩ := hex
    exact ⟨i, by omega, hi⟩
  refine ⟨?_, ?_⟩
  · intro x y ⟨hx, hy⟩
    exact trivKWFrom_run_diff hk k (Nat.le_refl k) x y
      (hdisj x (by simp [onesFinset, hx]) y (by simp [zerosFinset, hy]))
  · let G := onesFinset g
    let H := zerosFinset g
    let D := Real.sqrt ((G.card : ℝ) * (H.card : ℝ))
    have hsum := trivKWFrom_sqrt_sum_le hk k (Nat.le_refl k) G H hdisj
    unfold kappaHalf
    have hmap : ∀ ℓ ∈ relLeafPairs (trivKWProtocol k hk) G H,
        Real.sqrt (((ℓ.1.card : ℝ) * (ℓ.2.1.card : ℝ)) / ((G.card : ℝ) * (H.card : ℝ))) =
        Real.sqrt ((ℓ.1.card : ℝ) * (ℓ.2.1.card : ℝ)) / D := fun ℓ _ =>
      Real.sqrt_div (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _
    rw [List.map_congr_left hmap]
    have hdivList : ∀ (ls : List (Finset (Word k) × Finset (Word k) × Fin k)) (fn : _ → ℝ),
        (ls.map fun ℓ => fn ℓ / D).sum = (ls.map fn).sum / D := by
      intro ls fn
      induction ls with
      | nil => simp
      | cons hd tl ih => simp [ih, add_div]
    rw [hdivList]
    by_cases hD : D = 0
    · rw [hD, div_zero]
      exact Nat.cast_nonneg k
    · have hDpos : 0 < D := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hD)
      exact (div_le_iff₀ hDpos).mpr hsum

end

end KRWComposition
