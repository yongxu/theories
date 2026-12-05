import CompositionalDepth

/-! These standalone statement contracts are reviewed inputs to the checker. -/

open CompositionalDepth Becoming Becoming.DescriptionComplexity ProbabilityCore.DonskerVaradhan
open scoped BigOperators

/-! ## CompositionalDepth.KarchmerWigderson -/

example : ∀ {n : Nat} (f : Word n → Bool)
    (_ : ∀ x y, WordEq x y → f x = f y) {x y : Word n}
    (_ : f x = true) (_ : f y = false), ∃ i : Fin n, x i ≠ y i :=
  @CompositionalDepth.macro_split_witnesses_micro_coord

example : ∀ {n : Nat} (φ : DeMorganFormula n) (f : Word n → Bool)
    (_ : ∀ x, φ.eval x = f x),
    ∃ p : KWProtocol n, SolvesKW f p ∧ p.depth = φ.depth ∧ p.leaves = φ.leaves :=
  @CompositionalDepth.kw_of_formula

example : ∀ {n : Nat} (A B : List (Word n)) (p : KWProtocol n) (hA : A ≠ []) (hB : B ≠ [])
    (_ : SolvesKWList A B p),
    let φ := formulaOfKW A B p hA hB
    Separates φ A B ∧ φ.depth ≤ p.depth ∧ φ.leaves ≤ p.leaves :=
  @CompositionalDepth.formula_of_kw

example : ∀ {n : Nat} (f : Word n → Bool) (p : KWProtocol n) (_ : SolvesKW f p)
    (_ : ∀ x y, WordEq x y → f x = f y) {x₁ x₀ : Word n} (_ : f x₁ = true) (_ : f x₀ = false),
    ∃ φ : DeMorganFormula n, (∀ x, φ.eval x = f x) ∧ φ.depth ≤ p.depth ∧ φ.leaves ≤ p.leaves :=
  @CompositionalDepth.formula_of_kw_total

example :
    SolvesKWList (allWords 1) [] (.leaf ⟨0, by decide⟩) ∧
    ¬ ∃ φ : DeMorganFormula 1, Separates φ (allWords 1) [] ∧ φ.depth = 0 :=
  @CompositionalDepth.empty_B_counterexample

example : ∀ {n : Nat} {f : Word n → Bool} {p : KWProtocol n}
    (_ : SolvesKW f p),
    SolvesKW (fun x => !(f x)) p.swap ∧
      p.swap.depth = p.depth ∧ p.swap.leaves = p.leaves :=
  @CompositionalDepth.kw_swap_dissolves_not

example : ∀ {n : Nat} (A B : List (Word n)) (p : KWProtocol n)
    (_ : WordNodup A) (_ : WordNodup B) (_ : SolvesKWList A B p),
    crossEdges A B * crossEdges A B ≤ p.leaves * (A.length * B.length) :=
  @CompositionalDepth.khrapchenko_leaves_bound

example : ∀ {n : Nat} {A B : List (Word n)} (φ : DeMorganFormula n)
    (_ : WordNodup A) (_ : WordNodup B) (_ : Separates φ A B),
    crossEdges A B * crossEdges A B ≤ φ.leaves * (A.length * B.length) :=
  @CompositionalDepth.khrapchenko_formula_leaves_bound

example : ∀ {n : Nat} {A B : List (Word n)} (φ : DeMorganFormula n)
    (_ : WordNodup A) (_ : WordNodup B) (_ : Separates φ A B),
    crossEdges A B * crossEdges A B ≤ 2^φ.depth * (A.length * B.length) :=
  @CompositionalDepth.khrapchenko_depth_bound

example : ∀ {n : Nat} (_ : 1 ≤ n) (φ : DeMorganFormula n)
    (_ : ∀ x, φ.eval x = parity n x), n*n ≤ φ.leaves ∧ n*n ≤ 2^φ.depth :=
  @CompositionalDepth.parity_formula_leaves_quadratic

example : ∀ {m k : Nat} {f : Word m → Bool} {g : Word k → Bool} {pf : KWProtocol m} {pg : KWProtocol k}
    (_ : SolvesKW f pf) (_ : SolvesKW g pg),
    let p := kwCompose f g pf pg
    SolvesKW (composeFn f g) p ∧ p.depth ≤ pf.depth + pg.depth ∧ p.leaves ≤ pf.leaves * pg.leaves :=
  @CompositionalDepth.kw_compose_upper

example : ∀ {m k : Nat} {A B : List (Word m)} {G H : List (Word k)}
    (_ : WordNodup A) (_ : WordNodup B) (_ : DisjointWords A B) (_ : BalancedWitness G H),
    let X := liftList G H A
    let Y := liftList G H B
    WordNodup X ∧ WordNodup Y ∧
      crossEdges X Y = crossEdges A B * G.length^(m-1) * crossEdges G H ∧
      X.length = A.length * G.length^m ∧ Y.length = B.length * H.length^m :=
  @CompositionalDepth.khrapchenko_balanced_compose_exact

example : ∀ {m k : Nat} {A B : List (Word m)} {G H : List (Word k)}
    (_ : 1 ≤ m) (_ : DisjointWords A B) (_ : BalancedWitness G H),
    let X := liftList G H A
    let Y := liftList G H B
    (crossEdges X Y)^2 * (A.length*B.length*(G.length*H.length)) =
      (crossEdges A B * crossEdges G H)^2 * (X.length*Y.length) :=
  @CompositionalDepth.balanced_khrapchenko_product

example : ∀ {m k : Nat} {A B : List (Word m)} {G H : List (Word k)}
    (_ : 1 ≤ m) (_ : WordNodup A) (_ : WordNodup B) (_ : DisjointWords A B)
    (_ : BalancedWitness G H) (φ : DeMorganFormula (k*m))
    (_ : Separates φ (liftList G H A) (liftList G H B))
    (_ : 0 < (liftList G H A).length * (liftList G H B).length),
    (crossEdges A B * crossEdges G H)^2 ≤ φ.leaves * (A.length * B.length * (G.length * H.length)) :=
  @CompositionalDepth.balanced_composed_formula_bound

example :
    let f := parity 2
    let g := andTwo
    let X := onesList (composeFn f g)
    let Y := zerosList (composeFn f g)
    let A := onesList f
    let B := zerosList f
    let G := onesList g
    let H := zerosList g
    (crossEdges X Y = 16 ∧ X.length = 6 ∧ Y.length = 10) ∧
    (crossEdges A B = 4 ∧ A.length = 2 ∧ B.length = 2) ∧
    (crossEdges G H = 2 ∧ G.length = 1 ∧ H.length = 3) ∧
    (crossEdges X Y)^2 * (A.length*B.length*(G.length*H.length)) <
      (crossEdges A B * crossEdges G H)^2 * (X.length*Y.length) :=
  @CompositionalDepth.unbalanced_xor_and_khrap_gap

example : ∀ {k : Nat} (_ : 1 ≤ k) (t : Nat) (φ : DeMorganFormula (k^t))
    (_ : ∀ x, φ.eval x = iterParity k t x),
    (k^t)*(k^t) ≤ φ.leaves ∧ (k^t)*(k^t) ≤ 2^φ.depth :=
  @CompositionalDepth.parity_iter_compose

example : ∀ {n : Nat} {p : KWProtocol n} (_ : SolvesUniv n p), 2^n ≤ 2*p.leaves :=
  @CompositionalDepth.univ_leaves_lower_bound

example : ∀ {n : Nat} {p : KWProtocol n} (_ : SolvesUniv n p), n ≤ p.depth+1 :=
  @CompositionalDepth.univ_depth_lower_bound

example : ∀ {m k : Nat} {p : KWProtocol ((m+1)*(k+1))}
    (_ : SolvesUniv ((m+1)*(k+1)) p), m+k ≤ p.depth :=
  @CompositionalDepth.universal_relation_compose_depth

/-! ## CompositionalDepth.KRWPotentialAndTilting -/

example : ∀ {U : Type*} [DecidableEq U] {S T₀ T₁ : Finset U}
    (π ℓ : U → ℝ) (θ : ℝ) (_ : S = T₀ ∪ T₁) (_ : Disjoint T₀ T₁),
    partitionFn S π ℓ θ = partitionFn T₀ π ℓ θ + partitionFn T₁ π ℓ θ :=
  @CompositionalDepth.partitionFn_split_conservation

example : ∀ {U : Type*} {S T : Finset U} {π : U → ℝ} (ℓ : U → ℝ) {θ : ℝ}
    (_ : T ⊆ S) (_ : T.Nonempty) (_ : IsFullSupportPrior S π) (_ : 0 < θ),
    riskSensitiveValue T (condPrior T π) ℓ θ ≤
      riskSensitiveValue S π ℓ θ + (1 / θ) * Real.log (1 / subMass T π) :=
  @CompositionalDepth.dv_conditional_drift_bound

example : ∀ {U : Type*} [DecidableEq U] {S T₀ T₁ : Finset U} {π : U → ℝ}
    (ℓ : U → ℝ) {θ : ℝ} (_ : S = T₀ ∪ T₁) (_ : Disjoint T₀ T₁)
    (_ : T₀.Nonempty) (_ : T₁.Nonempty) (_ : IsFullSupportPrior S π) (_ : 0 < θ),
    ∃ T, (T = T₀ ∨ T = T₁) ∧ 1 / 2 ≤ subMass T π ∧
      riskSensitiveValue T (condPrior T π) ℓ θ ≤
        riskSensitiveValue S π ℓ θ + (1 / θ) * Real.log 2 :=
  @CompositionalDepth.dv_one_bit_branch_drift

example : ∀ {n : Nat} (p : KWProtocol n) (S : Finset (WordPair n))
    (π ℓ : WordPair n → ℝ) (θ : ℝ),
    ((leafRects p S).map (fun R => partitionFn R π ℓ θ)).sum = partitionFn S π ℓ θ :=
  @CompositionalDepth.partitionFn_sum_leafRects_eq

example : ∀ {n : Nat} (p : KWProtocol n) (S : Finset (WordPair n))
    (π ℓ : WordPair n → ℝ) (θ : ℝ) {τ : ℝ} (_ : 0 < τ)
    (_ : IsCombRect S)
    (_ : ∀ z ∈ S, z.1 (p.run z.1 z.2) ≠ z.2 (p.run z.1 z.2))
    (_ : ∀ R ⊆ S, IsMonoRect R → partitionFn R π ℓ θ ≤ τ),
    partitionFn S π ℓ θ ≤ (p.leaves : ℝ) * τ :=
  @CompositionalDepth.kw_protocol_dv_leaves_lower_bound

example : ∀ {n : Nat} (p : KWProtocol n) (S : Finset (WordPair n))
    (π ℓ : WordPair n → ℝ) (θ : ℝ) {τ : ℝ} (_ : 0 < τ)
    (_ : IsCombRect S)
    (_ : ∀ z ∈ S, z.1 (p.run z.1 z.2) ≠ z.2 (p.run z.1 z.2))
    (_ : ∀ R ⊆ S, IsMonoRect R → partitionFn R π ℓ θ ≤ τ),
    partitionFn S π ℓ θ ≤ (2 : ℝ) ^ p.depth * τ :=
  @CompositionalDepth.kw_protocol_dv_depth_lower_bound

example : ∀ {n : Nat} (p : KWProtocol n) (S : Finset (WordPair n))
    (π ℓ : WordPair n → ℝ) (θ : ℝ) {τ : ℝ} (_ : 0 < τ)
    (_ : 0 < partitionFn S π ℓ θ)
    (_ : IsCombRect S)
    (_ : ∀ z ∈ S, z.1 (p.run z.1 z.2) ≠ z.2 (p.run z.1 z.2))
    (_ : ∀ R ⊆ S, IsMonoRect R → partitionFn R π ℓ θ ≤ τ),
    Real.log (partitionFn S π ℓ θ / τ) ≤ (p.depth : ℝ) * Real.log 2 :=
  @CompositionalDepth.kw_protocol_dv_log_depth_lower_bound

example :
    (∑ u, skewPrior u * skewLoss u) = 55 / 100 ∧
    (∑ u, skewPrior u * skewLoss u) < riskSensitiveValue Finset.univ skewPrior skewLoss 1 ∧
    riskSensitiveValue Finset.univ skewPrior skewLoss 1 ≤
      riskSensitiveValue Finset.univ skewPrior skewLoss 2 ∧
    riskSensitiveValue Finset.univ skewPrior skewLoss 2 < 4 :=
  @CompositionalDepth.kw_dv_monotone_theta_witness

example : ∀ {D : Nat → Nat → ℝ} {arity : Nat} {δ : ℝ} (_ : KRWAdditiveLaw D arity δ) (k : Nat),
    D 1 arity + (k : ℝ) * (D 1 arity - δ) ≤ D (k + 1) (arity ^ (k + 1)) :=
  @CompositionalDepth.krw_iterated_depth_linear

example : ∀ {D : Nat → Nat → ℝ} {arity : Nat} {δ : ℝ} (_ : KRWAdditiveLaw D arity δ)
    (_ : 2 ≤ arity) (c : ℝ)
    (_ : c * Real.log (arity : ℝ) / Real.log 2 < D 1 arity - δ),
    ∃ k₀ : Nat, ∀ k ≥ k₀, c * (Real.log ((arity ^ (k + 1) : Nat) : ℝ) / Real.log 2) <
      D (k + 1) (arity ^ (k + 1)) :=
  @CompositionalDepth.krw_conditional_escapes_nc1

example : ∀ (F : Nat → ℝ), (∀ c : ℝ, 0 < c →
    ∃ (arity : Nat) (D : Nat → Nat → ℝ) (δ : ℝ),
      2 ≤ arity ∧ KRWAdditiveLaw D arity δ ∧
      c * (Real.log (arity : ℝ) / Real.log 2) < D 1 arity - δ ∧
      ∀ k, D (k + 1) (arity ^ (k + 1)) ≤ F (arity ^ (k + 1))) →
    ¬ ∃ (c : ℝ) (N₀ : Nat), 0 < c ∧
      ∀ N, N₀ ≤ N → F N ≤ c * (Real.log (N : ℝ) / Real.log 2) :=
  @CompositionalDepth.krw_superlog_escapes_every_nc1_constant

example :
    IsLeast {d : Nat | ∃ φ : DeMorganFormula 2, φ.depth = d ∧ ∀ x, φ.eval x = parity 2 x} 2 ∧
      2 * (Real.log 2 / Real.log 2) = 2 :=
  @CompositionalDepth.krw_parity_two_threshold

example :
    compatiblePairs.card = 32 ∧
    (∀ z, conditionedBlocks z = if majorityXor z then 1 / 32 else 0) ∧
    (∀ x, leftBlockMarginal x = 1 / 8) ∧ (∀ y, rightBlockMarginal y = 1 / 8) ∧
    (1 / 32 : ℝ) ≠ (1 / 8) * (1 / 8) ∧
    ProbabilityCore.klDiv Finset.univ conditionedBlocks
      (fun z => leftBlockMarginal z.1 * rightBlockMarginal z.2) = Real.log 2 ∧
    0 < Real.log 2 :=
  @CompositionalDepth.krw_cross_block_correlation_wall

/-! ## CompositionalDepth.NegationSeamsAndPhaseTransition -/

example : ∀ {n : Nat} (C : NegCircuit n) (_ : C.negCount = 0),
    IsMonotoneBool C.eval ∧ ∀ c, IsMonotoneChain c → chainDecreases C.eval c = 0 :=
  @CompositionalDepth.monotone_zero_decreases

example : ∀ {n : Nat} (C : NegCircuit n),
    ∃ s : (Fin n → Bool) → List Bool, (∀ x, (s x).length = C.negCount) ∧
      ∀ x y, WireLE x y → binaryRank (s y) < binaryRank (s x) ∨
        s y = s x ∧ (C.eval x = true → C.eval y = true) :=
  @CompositionalDepth.neg_circuit_seam_partition

example : ∀ {n : Nat} (C : NegCircuit n) (c : List (Fin n → Bool))
    (_ : IsMonotoneChain c),
    chainDecreases C.eval c ≤ 2 ^ C.negCount - 1 ∧
      chainDecreases C.eval c + 1 ≤ 2 ^ C.negCount :=
  @CompositionalDepth.markov_negation_lower_bound

example : ∀ (n : Nat),
    (∀ x i, (fischerInverter n).eval x i = !(x i)) ∧
    (fischerInverter n).negCount = Nat.clog 2 (n + 1) ∧
    (fischerInverter n).size ≤ 24 * (n + 1) ^ 3 :=
  @CompositionalDepth.fischer_poly_inverter_exists

example : ∀ {n : Nat} {F : (Fin n → Bool) → (Fin n → Bool)}
    (_ : Function.Bijective F) (_ : ∀ i, IsMonotoneBool (fun x => F x i)),
    ∃ σ : Equiv.Perm (Fin n), (∀ x i, F x i = x (σ i)) ∧
      (∀ x, hammingWeight (F x) = hammingWeight x) ∧
      ∀ i, F (basisBit (σ i)) = basisBit i :=
  @CompositionalDepth.monotone_bijection_is_coord_perm

example : ∀ (n : Nat) (_ : 1 ≤ n),
    (∑ b : Fin (n+1) → Bool, (bitChainDecreases b : ℝ)) = (n : ℝ) * 2 ^ (n-1) ∧
      (∑ b : Fin (n+1) → Bool, (bitChainDecreases b : ℝ)) / 2 ^ (n+1) = n / 4 :=
  @CompositionalDepth.uniform_chain_expected_decreases

example : ∀ (n r : Nat) (_ : 1 ≤ n),
    (∀ C : NegCircuit n, C.negCount ≤ r →
      ¬ (2 ^ r - 1 < chainDecreases C.eval (canonChain n))) ∧
    ∀ ε : ℝ, ε < ((n : ℝ) - 4 * ((2 ^ r - 1 : Nat) : ℝ)) / (2 * ((n+1 : Nat) : ℝ)) →
      ε < chainTestProbability n r :=
  @CompositionalDepth.no_prf_below_log_negations

example : ∀ {n : Nat} {κ : Type} [Fintype κ] [Nonempty κ] (C : κ → NegCircuit n)
    (r : Nat) (_ : 1 ≤ n) (_ : ∀ k, (C k).negCount ≤ r) (ε : ℝ)
    (_ : ε < ((n : ℝ) - 4 * ((2 ^ r - 1 : Nat) : ℝ)) / (2 * ((n+1 : Nat) : ℝ))),
    ε < ((Finset.univ.filter (fun f : (Fin n → Bool) → Bool =>
      2 ^ r - 1 < chainDecreases f (canonChain n))).card : ℝ) /
      Fintype.card ((Fin n → Bool) → Bool) -
      ((Finset.univ.filter (fun k => 2 ^ r - 1 < chainDecreases (C k).eval (canonChain n))).card : ℝ) /
        Fintype.card κ :=
  @CompositionalDepth.keyed_chain_advantage

example : ∀ {n : Nat} (f : (Fin n → Bool) → Bool),
    (OperationalSpace.SimplexBase.classicalBaseNormSpace (Fin n)).baseSeminorm
      (stepDiffVec f (canonChain n)) =
      2 * (chainDecreases f (canonChain n) : ℝ) +
        (bitReal (f (allOnes n)) - bitReal (f (allZeros n))) :=
  @CompositionalDepth.chain_step_baseNorm_eq_variation

/-! ## CompositionalDepth.NaturalProofsAndMetaFirewall -/

example : ∀ {n : Nat} {κ : Type} [Fintype κ] [Nonempty κ] {C : BoolFn n → Prop}
    {F : κ → BoolFn n} {P : TruthTableProp n} {Dist : TruthTableProp n → Prop}
    {δ : ℝ} (_ : ∀ k, C (F k)) (_ : Dist P)
    (_ : IsUsefulAgainst C P) (_ : IsLarge P δ) (_ : 0 ≤ δ),
    familyAcceptProb F P = 0 ∧ δ ≤ distinguishAdvantage F P ∧
      ∀ ε < δ, ¬ IsPRFSecure F Dist ε :=
  @CompositionalDepth.razborov_rudich_breaks_prf

example : ∀ {n : Nat} {κ : Type} [Fintype κ] [Nonempty κ]
    {Budget : Type*} {law : Budget → (BoolFn n → Prop) → Prop}
    (_ : Becoming.Kernel.Modal.ParamIndep law) {budget : Budget}
    {prf_world no_prf_world : BoolFn n → Prop} (_ : law budget no_prf_world)
    {F : κ → BoolFn n} {Dist : Budget → TruthTableProp n → Prop} {δ ε : ℝ}
    (_ : ∀ k, prf_world (F k)) (_ : IsPRFSecure F (Dist budget) ε)
    (_ : ε < δ) (_ : 0 ≤ δ),
    ¬ ∀ b world, law b world → NaturalLowerBound (Dist b) δ world :=
  @CompositionalDepth.natural_proofs_paramIndep_firewall

example : ∀ (n : Nat),
    let Dist : TruthTableProp n → Prop := fun _ => True
    NaturalLowerBound Dist 1 (fun _ => False) ∧
      IsPRFSecure (id : BoolFn n → BoolFn n) Dist 0 ∧
      ¬ NaturalLowerBound Dist 1 (fun _ => True) :=
  @CompositionalDepth.natural_proofs_witness_pair

example : ∀ (n : Nat) (_ : 1 ≤ n),
    (∀ r, 4 * (2 ^ r - 1) < n → 0 < vacuumGap n r ∧
      ∀ {κ : Type} [Fintype κ] [Nonempty κ] (C : κ → NegCircuit n),
        (∀ k, (C k).negCount ≤ r) →
        vacuumGap n r ≤ distinguishAdvantage (fun k => (C k).eval) (chainDistinguisher n r) ∧
        ∀ (Dist : TruthTableProp n → Prop), Dist (chainDistinguisher n r) →
          ∀ ε < vacuumGap n r, ¬ IsPRFSecure (fun k => (C k).eval) Dist ε) ∧
    (∀ x i, (fischerInverter n).eval x i = !(x i)) ∧
    (fischerInverter n).negCount = Nat.clog 2 (n + 1) ∧
    (fischerInverter n).size ≤ 24 * (n + 1) ^ 3 :=
  @CompositionalDepth.vacuum_window_vs_prf_ceiling_dichotomy

example : ∀ {α β : Type*} [Fintype α] [Fintype β] (P : α × β → ℝ) (_ : ∀ z, 0 ≤ P z),
    entA P + explicitCondEntBGivenA P = jointEnt P ∧
    entB P + explicitCondEntAGivenB P = jointEnt P :=
  @CompositionalDepth.shannon_chain_rule_symmetry

example : ∀ {α β : Type*} [Fintype α] [Fintype β] (p : α → ℝ) (_ : ∀ x, 0 ≤ p x)
    (f : α → β) (_ : Function.Bijective f),
    explicitCondEntBGivenA (graphDist p f) = 0 ∧
    explicitCondEntAGivenB (graphDist p f) = 0 :=
  @CompositionalDepth.shannon_bijection_zero_asymmetry

example : ∀ {run : Family} {U e_f t_f c_f : Nat}
    {pair : Nat → Nat → Nat} {f : Nat → Nat} (_ : size e_f ≤ c_f)
    (_ : ∀ x, run e_f x t_f = some (f x))
    (_ : ∀ x, run U (pair x e_f) t_f = run e_f x t_f),
    ∀ x, CondBoundedDescribed run U pair t_f c_f x (f x) :=
  @CompositionalDepth.kt_forward_low_conditional

example : ∀ {run : Family} {U t' Δ : Nat}
    {pair : Nat → Nat → Nat} {f : Nat → Nat} (_ : Function.Injective f)
    (_ : ∀ x, CondBoundedDescribed run U pair t' Δ (f x) x),
    ∀ x, boundedInverse run U pair t' Δ f (f x) = some x :=
  @CompositionalDepth.kt_symmetry_of_information_implies_boundedInverse

example : ∀ {run : Family} {U t_f c_f t' Δ : Nat}
    {pair : Nat → Nat → Nat} {f : Nat → Nat}
    (_ : ForwardBoundedInjection run U pair f t_f c_f) (_ : t_f ≤ t')
    (_ : FuelMonotone run) (_ : c_f < Δ) (_ : BoundedInverseFails run U pair f t' Δ),
    ∃ x, CondBoundedDescribed run U pair t' c_f x (f x) ∧
      ¬ CondBoundedDescribed run U pair t' Δ (f x) x :=
  @CompositionalDepth.no_fast_inverter_forces_kt_asymmetry

example : ∀ {run : Family} {U t_f c_id t' Δ : Nat}
    {pair : Nat → Nat → Nat} (_ : ForwardBoundedInjection run U pair id t_f c_id)
    (_ : t_f ≤ t') (_ : c_id ≤ Δ) (_ : FuelMonotone run),
    ¬ BoundedInverseFails run U pair id t' Δ :=
  @CompositionalDepth.identity_inverted_at_same_fuel

example : ∀ {w : Nat} {Λ : Ledger} {v k : Nat} {Γ : CNF} (_ : LedgerBound (initialLedger Γ) w)
    (_ : ExtResProof (initialLedger Γ) w Λ v k) (_ : ∅ ∈ Λ),
    ∀ α, ¬ evalCNF α Γ :=
  @CompositionalDepth.extRes_sound

example : ∀ (n : Nat),
    ∃ Λ v steps, ExtResProof (initialLedger (phpCNF n)) ((n+1)*n) Λ v steps ∧
      steps ≤ 20*n^4 ∧ ∅ ∈ Λ :=
  @CompositionalDepth.php_extRes_poly_refutation

example : ∀ (n : Nat), ∀ α, ¬ evalCNF α (phpCNF n) :=
  @CompositionalDepth.phpCNF_unsat_via_extRes

/-! ## CompositionalDepth -/

example : ∀ (T : Nat) (c : ℝ)
    (cert : (Nat → ℝ) → Prop)
    (_ : Becoming.Kernel.Modal.Closed (fun a b => prefixOf T a = prefixOf T b) cert),
    ¬ ((∀ tr, (∀ t, c < tr t) → cert tr) ∧ (∀ tr, cert tr → ∀ t, c < tr t)) :=
  @CompositionalDepth.finite_depth_prefix_cannot_certify_asymptotic_krw

example : ∀ (T : Nat) (c : ℝ)
    (refutes : List ℝ → Bool)
    (_ : ∀ tr, (∀ t, c < tr t) → refutes (prefixOf T tr) = false),
    refutes (prefixOf T (switchAfter T (c + 1) c)) = false ∧
      switchAfter T (c + 1) c (T + 1) = c :=
  @CompositionalDepth.sound_prefix_monitor_passes_asymptotic_collapse

example : ∀ (T : Nat) (ε : ℝ)
    (_ : 0 ≤ ε) (_ : ε < 1) (cert : (Nat → Advantage) → Prop)
    (_ : Becoming.Kernel.Modal.Closed (fun a b => prefixOf T a = prefixOf T b) cert),
    ¬ ((∀ tr, (∀ n, (tr n : ℝ) ≤ ε) → cert tr) ∧ (∀ tr, cert tr → ∀ n, (tr n : ℝ) ≤ ε)) :=
  @CompositionalDepth.finite_prf_audit_prefix_cannot_certify_asymptotic_security

example : ∀ {n r : Nat} (_ : 1 ≤ n)
    (_ : 4 * (2 ^ r - 1) < n) {κ : Type} [Fintype κ] [Nonempty κ]
    (C : κ → NegCircuit n) (_ : ∀ k, (C k).negCount ≤ r)
    (Dist : TruthTableProp n → Prop) (_ : Dist (chainDistinguisher n r)),
    0 < vacuumGap n r ∧ familyAcceptProb (fun k => (C k).eval) (chainDistinguisher n r) = 0 ∧
      vacuumGap n r ≤ distinguishAdvantage (fun k => (C k).eval) (chainDistinguisher n r) ∧
      ∀ ε < vacuumGap n r, ¬ IsPRFSecure (fun k => (C k).eval) Dist ε :=
  @CompositionalDepth.chain_test_natural_proofs_gap

example : ∀ {Pos F : Type} (p : Pos) (f : F),
    let w := compositionalDepthWitness p f
    ¬ (∀ d' (sig : Pos → Nat → F → Prop), w.Law d' → Becoming.Unrestricted sig) ∧
      ¬ Becoming.Unrestricted w.adverseEval :=
  @CompositionalDepth.compositional_depth_firewall_not_entails

example : ∀ {V : Type*} (target : V → Prop)
    (v₀ : V) (_ : ¬ target v₀), ¬ (∀ d v, CompositionalDepthLaw d → target v) :=
  @CompositionalDepth.compositional_depth_cannot_entail_target
